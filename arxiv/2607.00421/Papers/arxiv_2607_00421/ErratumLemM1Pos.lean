module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, "When Self-Protection
   Backfires: Adaptive Contact Behavior Expands the Endemic Basin in an Addiction Model with
   Nonlinear Relapse", arXiv:2607.00421v1, https://arxiv.org/abs/2607.00421v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00421.Model
public import Papers.arxiv_2607_00421.DynamicProgram
public import Papers.arxiv_2607_00421.AdaptiveSystem
public import Papers.arxiv_2607_00421.BifurcationComparison

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Source Erratum and Repaired Bounds for Lemma `lem:m1pos` (`arXiv:2607.00421v1`)

This module formalizes an exact counterexample and sharp repaired statements for Sentence 2 of
Lemma `\ref{lem:m1pos}` in Fabio Sanchez, *"When Self-Protection Backfires: Adaptive Contact
Behavior Expands the Endemic Basin in an Addiction Model with Nonlinear Relapse"*
(`arXiv:2607.00421v1`, lines 424–427 of `adaptive_sar_model.tex`).

## Summary of findings

1. **First sentence holds**: whenever `2 K_max L_p / κ_u ≤ c₀ a (1 - ρ) / (a + s̃*(a))`, the
   behavioral mixing factor satisfies `M(a) ≥ 1` (and `M(a) > 1` when `b^a < b^s` and `a > 0`),
   already established in `one_le_adaptiveBranchModifier_of_sufficient` and
   `one_lt_adaptiveBranchModifier_of_sufficient`.
2. **Second sentence (`τ ≤ 24`, `β ≤ 0.045`) fails**: at the Table 1 baseline parameters of
   `arXiv:2607.00421v1` (`γ = 0.0027`, `φ = 0.0044`, `μ = 0.00015`, `ν = 0.8`, `b^s = b^r = 10`,
   `b^a = 6.67`, `γ_u = 0.25`, `δ = 0.9999`) with `τ = 24 ≤ 24`, `β = 0.045 ≤ 0.045`, and
   `a = 0.13 ∈ (0, ā)`, we prove that the stated inequality
   `2 K_max L_p / κ_u ≤ c₀ a (1 - ρ) / (a + s̃*(a))` fails both for the global Lipschitz bound
   `L_p^sup = β g(s̃) a / (a C^a + s̃ C^r)` and for the tighter interval Lipschitz constant
   `L_p(C^{s*}) ≥ L_p(c₀)`, both at `κ = 1` and at the Table 1 baseline `κ = 1/3` (where the
   baseline rate `β₀ = 0.009` gives `β₀ κ = 0.003 day⁻¹`).
3. **Sharp repaired statements**:
   - `repaired_lem_m1pos_uniform_regime`: whenever
     `2 K_max(τ) β κ / κ_u ≤ c₀² ρ (1 - ρ)` and `b^a < b^s`, the sufficient condition holds
     uniformly for all `a ∈ (0, ā)`, yielding `M(a) > 1` on `(0, ā)` and `R_c^b < R_c^cl`.
   - `repaired_lem_m1pos_small_prevalence`: whenever
     `2 K_max(τ) β κ (1 + γ/μ) / κ_u < c₀² (1 - ρ)(ρ + γ/μ)` and `b^a < b^s`, the sufficient
     condition holds on a neighborhood `(0, a₀) ⊆ (0, ā)` of `a = 0⁺`.

## Main declarations

- `Papers.arxiv_2607_00421.valueDiffUpperBound_eq_geomSum`
- `Papers.arxiv_2607_00421.two_mul_susceptibleStaticUtility_div_strongConcavity`
- `Papers.arxiv_2607_00421.lem_m1pos_counterexample_kappa_one`
- `Papers.arxiv_2607_00421.lem_m1pos_counterexample_baseline_kappa`
- `Papers.arxiv_2607_00421.repaired_lem_m1pos_uniform_regime`
- `Papers.arxiv_2607_00421.repaired_lem_m1pos_small_prevalence`

## Source correspondence

- `adaptive_sar_model.tex`, lines 424–427 (`Lemma \ref{lem:m1pos}`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset Set Topology

noncomputable section

namespace Papers.arxiv_2607_00421

/-! ### Exact algebraic identities for `K_max(τ)` and `2 u^s(c₀) / κ_u` -/

/-- Exact geometric-sum formula for `K_max(τ)`:
`K_max(τ) = δ u^s(c₀) ∑_{j < τ} (δ (1 - P^r))^j`. -/
theorem valueDiffUpperBound_eq_geomSum {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) (τ : ℕ) :
    valueDiffUpperBound p q τ =
      q.δ * susceptibleStaticUtility q *
        ∑ j ∈ Finset.range τ, (q.δ * (1 - recoveryProb p)) ^ j := by
  set r := q.δ * (1 - recoveryProb p)
  have hr_pos : 0 < r := mul_pos hq.delta_pos (sub_pos.mpr (recoveryProb_lt_one p))
  have hr_lt : r < 1 := by
    have hle : q.δ * (1 - recoveryProb p) ≤ q.δ * 1 :=
      mul_le_mul_of_nonneg_left (sub_le_self 1 (recoveryProb_pos hp).le) hq.delta_pos.le
    linarith [hq.delta_lt_one]
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt.ne'
  rw [valueDiffUpperBound_def, addictedValue_eq_closedForm hp hq τ,
    reformedStaticUtility_eq_susceptible hq]
  have hgeom : (1 - r ^ τ) / (1 - r) = ∑ j ∈ Finset.range τ, r ^ j := by
    rw [div_eq_iff h1r]
    have hg := geom_sum_mul r τ
    linear_combination hg
  calc
    q.δ * (susceptibleStaticUtility q * ((1 - q.δ ^ τ) / (1 - q.δ)) -
        susceptibleStaticUtility q * ((1 - q.δ ^ τ) / (1 - q.δ) - (1 - r ^ τ) / (1 - r)))
        = q.δ * susceptibleStaticUtility q * ((1 - r ^ τ) / (1 - r)) := by ring
    _ = q.δ * susceptibleStaticUtility q * ∑ j ∈ Finset.range τ, r ^ j := by rw [hgeom]

/-- Exact rational identity `2 u^s(c₀) / κ_u = c₀² / γ_u` for any admissible behavioral
parameter choice `q`. -/
theorem two_mul_susceptibleStaticUtility_div_strongConcavity {q : BehavioralParams}
    (hq : q.IsAdmissible) :
    2 * susceptibleStaticUtility q / flowUtilityStrongConcavity q =
      (staticSusceptibleContact q) ^ 2 / q.γu := by
  set c0 := staticSusceptibleContact q
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hus_eq : susceptibleStaticUtility q = c0 ^ (2 * q.γu) := by
    rw [susceptibleStaticUtility_def, flowUtility_def, sub_zero]
    have hkern : q.bs * staticSusceptibleContact q - staticSusceptibleContact q ^ 2 = c0 ^ 2 := by
      change q.bs * c0 - c0 ^ 2 = c0 ^ 2
      dsimp [c0]
      rw [staticSusceptibleContact_def]
      ring
    rw [hkern, ← Real.rpow_natCast c0 2, ← Real.rpow_mul hc0_pos.le]
    congr 1
  have hrpow_split : c0 ^ (2 * q.γu) = c0 ^ (2 * q.γu - 2) * c0 ^ (2 : ℕ) := by
    have hadd : (2 * q.γu - 2) + (2 : ℕ) = 2 * q.γu := by norm_num
    rw [← Real.rpow_natCast c0 2, ← Real.rpow_add hc0_pos, hadd]
  rw [hus_eq, hrpow_split, flowUtilityStrongConcavity_def]
  change 2 * (c0 ^ (2 * q.γu - 2) * c0 ^ 2) / (2 * q.γu * c0 ^ (2 * q.γu - 2)) = c0 ^ 2 / q.γu
  have hrpow_ne : c0 ^ (2 * q.γu - 2) ≠ 0 := (Real.rpow_pos_of_pos hc0_pos _).ne'
  have hγ_ne : q.γu ≠ 0 := hq.gammau_pos.ne'
  field_simp [hrpow_ne, hγ_ne]

/-- Elementary Bernoulli lower bound on `2 K_max(τ) / κ_u` using `1 - γ ≤ exp(-γ)`:
`2 K_max(τ) / κ_u ≥ (δ c₀² / γ_u) * (τ - (τ * (τ - 1) / 2) * (1 - δ (1 - γ)))`. -/
lemma two_mul_valueDiffUpperBound_div_strongConcavity_ge
    {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) (τ : ℕ) :
    (q.δ * (staticSusceptibleContact q) ^ 2 / q.γu) *
        ((τ : ℝ) - ((τ * (τ - 1) : ℕ) : ℝ) / 2 * (1 - q.δ * (1 - p.γ))) ≤
      2 * valueDiffUpperBound p q τ / flowUtilityStrongConcavity q := by
  have hku_pos := flowUtilityStrongConcavity_pos hq
  have hr_eq : q.δ * (1 - recoveryProb p) = q.δ * Real.exp (-p.γ) := by
    rw [recoveryProb_def]; ring
  set r := q.δ * (1 - recoveryProb p)
  have hr_nn : 0 ≤ r := mul_nonneg hq.delta_pos.le (sub_nonneg.mpr (recoveryProb_lt_one p).le)
  have hr_le1 : r ≤ 1 := by
    have h1 : q.δ * (1 - recoveryProb p) ≤ q.δ * 1 :=
      mul_le_mul_of_nonneg_left (sub_le_self 1 (recoveryProb_pos hp).le) hq.delta_pos.le
    linarith [hq.delta_lt_one]
  have hr_ge : q.δ * (1 - p.γ) ≤ r := by
    rw [hr_eq]
    have h1 : 1 - p.γ ≤ Real.exp (-p.γ) := by linarith [Real.add_one_le_exp (-p.γ)]
    exact mul_le_mul_of_nonneg_left h1 hq.delta_pos.le
  have hbern : ∀ j : ℕ, 1 - (j : ℝ) * (1 - r) ≤ r ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ m ih =>
      have h1 : (1 - (m : ℝ) * (1 - r)) * r ≤ r ^ m * r :=
        mul_le_mul_of_nonneg_right ih hr_nn
      have h2 : 1 - ((m + 1 : ℕ) : ℝ) * (1 - r) ≤ (1 - (m : ℝ) * (1 - r)) * r := by
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        push_cast
        nlinarith [sq_nonneg (1 - r), hm]
      exact h2.trans (h1.trans_eq (pow_succ r m).symm)
  have hterm : ∀ j : ℕ, 1 - (j : ℝ) * (1 - q.δ * (1 - p.γ)) ≤ r ^ j := by
    intro j
    have h1r_le : 1 - r ≤ 1 - q.δ * (1 - p.γ) := by linarith
    have hj_mul : (j : ℝ) * (1 - r) ≤ (j : ℝ) * (1 - q.δ * (1 - p.γ)) :=
      mul_le_mul_of_nonneg_left h1r_le (Nat.cast_nonneg j)
    linarith [hbern j]
  have hsum_ge : (τ : ℝ) - ((τ * (τ - 1) : ℕ) : ℝ) / 2 * (1 - q.δ * (1 - p.γ)) ≤
      ∑ j ∈ Finset.range τ, r ^ j := by
    have hsum1 : ∑ j ∈ Finset.range τ, (1 - (j : ℝ) * (1 - q.δ * (1 - p.γ))) ≤
        ∑ j ∈ Finset.range τ, r ^ j :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    have harith : ∑ j ∈ Finset.range τ, (1 - (j : ℝ) * (1 - q.δ * (1 - p.γ))) =
        (τ : ℝ) - ((τ * (τ - 1) : ℕ) : ℝ) / 2 * (1 - q.δ * (1 - p.γ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ← Finset.sum_mul, ← Nat.cast_sum, Finset.sum_range_id,
        Nat.cast_div (Nat.even_mul_pred_self τ).two_dvd (by norm_num)]
      norm_num
    linarith
  have hcoef_nn : 0 ≤ q.δ * (staticSusceptibleContact q) ^ 2 / q.γu := by
    have h1 := hq.delta_pos.le
    have h2 := hq.gammau_pos.le
    positivity
  calc
    (q.δ * (staticSusceptibleContact q) ^ 2 / q.γu) *
        ((τ : ℝ) - ((τ * (τ - 1) : ℕ) : ℝ) / 2 * (1 - q.δ * (1 - p.γ)))
        ≤ (q.δ * (staticSusceptibleContact q) ^ 2 / q.γu) * ∑ j ∈ Finset.range τ, r ^ j :=
          mul_le_mul_of_nonneg_left hsum_ge hcoef_nn
    _ = q.δ * (2 * susceptibleStaticUtility q / flowUtilityStrongConcavity q) *
          ∑ j ∈ Finset.range τ, r ^ j := by
          rw [two_mul_susceptibleStaticUtility_div_strongConcavity hq]; ring
    _ = 2 * (q.δ * susceptibleStaticUtility q * ∑ j ∈ Finset.range τ, r ^ j) /
          flowUtilityStrongConcavity q := by ring
    _ = 2 * valueDiffUpperBound p q τ / flowUtilityStrongConcavity q := by
          rw [← valueDiffUpperBound_eq_geomSum hp hq τ]

/-! ### Explicit counterexamples to Sentence 2 of Lemma `lem:m1pos` -/

private lemma table1_counterexample_core {p : EpidemiologicalParams}
    {q : BehavioralParams} {κ : ℝ} (hκ_ge : (1 : ℝ) / 3 ≤ κ) (hκ_le : κ ≤ 1)
    (hp_eq : p = ⟨45 / 1000, κ, 27 / 10000, 44 / 10000, 15 / 100000, 8 / 10⟩)
    (hq_eq : q = ⟨10, 667 / 100, 10, 1 / 4, 9999 / 10000, 24⟩) :
    p.IsAdmissible ∧ q.IsAdmissible ∧ q.τ ≤ 24 ∧ p.β ≤ 45 / 1000 ∧
      ((13 : ℝ) / 100) ∈ Set.Ioo 0 (maxAddictedPrevalence p) ∧
      staticSusceptibleContact q * ((13 : ℝ) / 100) * (1 - activityRatio q) /
          ((13 : ℝ) / 100 + reformedBranch p (13 / 100)) <
        2 * valueDiffUpperBound p q q.τ *
            addictionProbLipschitzBound p q (13 / 100) (reformedBranch p (13 / 100)) /
          flowUtilityStrongConcavity q ∧
      staticSusceptibleContact q * ((13 : ℝ) / 100) * (1 - activityRatio q) /
          ((13 : ℝ) / 100 + reformedBranch p (13 / 100)) <
        2 * valueDiffUpperBound p q q.τ *
            addictionProbIntervalLipschitz p q (adaptiveBranchContact p q (13 / 100))
              (susceptibleBranch p (13 / 100)) (13 / 100) (reformedBranch p (13 / 100)) /
          flowUtilityStrongConcavity q := by
  subst hp_eq hq_eq
  have hκ_pos : 0 < κ := by linarith
  have hp : EpidemiologicalParams.IsAdmissible
      ⟨45 / 1000, κ, 27 / 10000, 44 / 10000, 15 / 100000, 8 / 10⟩ :=
    ⟨by norm_num, hκ_pos, hκ_le, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hq : BehavioralParams.IsAdmissible ⟨10, 667 / 100, 10, 1 / 4, 9999 / 10000, 24⟩ :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  set p : EpidemiologicalParams := ⟨45 / 1000, κ, 27 / 10000, 44 / 10000, 15 / 100000, 8 / 10⟩
  set q : BehavioralParams := ⟨10, 667 / 100, 10, 1 / 4, 9999 / 10000, 24⟩
  set a : ℝ := 13 / 100
  set st : ℝ := reformedBranch p a
  have ha_pos : 0 < a := by norm_num [a]
  have hst_eq : st = 351 / 722 := by
    dsimp [st, a, p]
    rw [reformedBranch_def]
    norm_num
  have hs_eq : susceptibleBranch p a = 27714 / 72200 := by
    rw [susceptibleBranch_def, ← show st = reformedBranch p a from rfl, hst_eq]
    dsimp [a]
    norm_num
  have ha_mem : a ∈ Set.Ioo 0 (maxAddictedPrevalence p) := by
    refine ⟨ha_pos, (susceptibleBranch_pos_iff hp ha_pos.le).mp ?_⟩
    rw [hs_eq]
    norm_num
  have hc0_eq : staticSusceptibleContact q = 5 := by
    rw [staticSusceptibleContact_def]; dsimp [q]; norm_num
  have hca_eq : staticAddictedContact q = 667 / 200 := by
    rw [staticAddictedContact_def]; dsimp [q]; norm_num
  have hcr_eq : staticReformedContact q = 5 := by
    rw [staticReformedContact_def]; dsimp [q]; norm_num
  have hrho_eq : activityRatio q = 667 / 1000 := by
    rw [activityRatio_def]; dsimp [q]; norm_num
  have hgap_eq : staticSusceptibleContact q * a * (1 - activityRatio q) / (a + st) =
      120213 / 342200 := by
    rw [hc0_eq, hrho_eq, hst_eq]
    dsimp [a]
    norm_num
  have hK_lower : (2322 : ℝ) ≤ 2 * valueDiffUpperBound p q q.τ / flowUtilityStrongConcavity q := by
    have hge := two_mul_valueDiffUpperBound_div_strongConcavity_ge hp hq q.τ
    have hval : (q.δ * (staticSusceptibleContact q) ^ 2 / q.γu) *
        ((q.τ : ℝ) - ((q.τ * (q.τ - 1) : ℕ) : ℝ) / 2 * (1 - q.δ * (1 - p.γ))) =
        (9999 / 100) * (24 - 276 * (1 - (9999 : ℝ) / 10000 * (1 - 27 / 10000))) := by
      rw [hc0_eq]
      dsimp [p, q]
      norm_num
    have hnum : (2322 : ℝ) ≤
        (9999 / 100) * (24 - 276 * (1 - (9999 : ℝ) / 10000 * (1 - 27 / 10000))) := by
      norm_num
    linarith
  have hK_nn : 0 ≤ 2 * valueDiffUpperBound p q q.τ / flowUtilityStrongConcavity q :=
    div_nonneg (mul_nonneg two_pos.le (valueDiffUpperBound_nonneg hp hq q.τ))
      (flowUtilityStrongConcavity_pos hq).le
  have hg_eq : reducingFn p st = κ * (7220 / 10028) := by
    rw [reducingFn_def, hst_eq]
    dsimp [p]
    ring
  have hLp_sup_ge : (1 : ℝ) / 3 * (45 / 1000 * (7220 / 10028) * (13 / 100)) /
      ((13 / 100) * (667 / 200) + (351 / 722) * 5) ≤
      addictionProbLipschitzBound p q a st := by
    rw [addictionProbLipschitzBound_def, hg_eq, hca_eq, hcr_eq, hst_eq]
    have hβ : p.β = 45 / 1000 := rfl
    have ha' : a = 13 / 100 := rfl
    rw [hβ, ha']
    have hden_pos : (0 : ℝ) < (13 / 100) * (667 / 200) + (351 / 722) * 5 := by norm_num
    have hnum : (1 : ℝ) / 3 * (45 / 1000 * (7220 / 10028) * (13 / 100)) ≤
        45 / 1000 * (κ * (7220 / 10028)) * (13 / 100) := by linarith
    exact div_le_div_of_nonneg_right hnum hden_pos.le
  have h_sup_counter : staticSusceptibleContact q * a * (1 - activityRatio q) / (a + st) <
      2 * valueDiffUpperBound p q q.τ * addictionProbLipschitzBound p q a st /
        flowUtilityStrongConcavity q := by
    have hdiv_eq : 2 * valueDiffUpperBound p q q.τ * addictionProbLipschitzBound p q a st /
        flowUtilityStrongConcavity q =
        (2 * valueDiffUpperBound p q q.τ / flowUtilityStrongConcavity q) *
          addictionProbLipschitzBound p q a st := by ring
    rw [hdiv_eq, hgap_eq]
    have h1 : (2322 : ℝ) * ((1 : ℝ) / 3 * (45 / 1000 * (7220 / 10028) * (13 / 100)) /
        ((13 / 100) * (667 / 200) + (351 / 722) * 5)) ≤
        (2 * valueDiffUpperBound p q q.τ / flowUtilityStrongConcavity q) *
          addictionProbLipschitzBound p q a st :=
      mul_le_mul hK_lower hLp_sup_ge (by norm_num) hK_nn
    have h2 : (120213 : ℝ) / 342200 <
        (2322 : ℝ) * ((1 : ℝ) / 3 * (45 / 1000 * (7220 / 10028) * (13 / 100)) /
          ((13 / 100) * (667 / 200) + (351 / 722) * 5)) := by
      norm_num
    linarith
  have h_int_counter : staticSusceptibleContact q * a * (1 - activityRatio q) / (a + st) <
      2 * valueDiffUpperBound p q q.τ *
        addictionProbIntervalLipschitz p q (adaptiveBranchContact p q a)
          (susceptibleBranch p a) a st /
        flowUtilityStrongConcavity q := by
    set s := susceptibleBranch p a
    have hs_nn : 0 ≤ s := (susceptibleBranch_nonneg_iff hp ha_pos.le).mpr ha_mem.2.le
    have hst_nn : 0 ≤ st := reformedBranch_nonneg hp ha_pos.le
    have hsum : s + a + st = 1 := by dsimp [s, st]; rw [susceptibleBranch_def]; ring
    have hA0 : 0 < a * staticAddictedContact q + st * staticReformedContact q := by
      rw [hca_eq, hcr_eq, hst_eq]; dsimp [a]; norm_num
    have hcs_mem : adaptiveBranchContact p q a ∈ Set.Icc 0 (staticSusceptibleContact q) := by
      rw [adaptiveBranchContact_def]
      exact optimalContact_mem_Icc p hq hs_nn ha_pos.le hst_nn hsum q.τ
    have hanti : addictionProbIntervalLipschitz p q (staticSusceptibleContact q) s a st ≤
        addictionProbIntervalLipschitz p q (adaptiveBranchContact p q a) s a st :=
      addictionProbIntervalLipschitz_antitone_cLow hp hq hs_nn ha_pos.le hst_nn hA0
        hcs_mem.1 hcs_mem.2
    have hmean_c0 : meanContact q s a st (staticSusceptibleContact q) =
        (27714 / 72200) * 5 + (13 / 100) * (667 / 200) + (351 / 722) * 5 := by
      rw [meanContact_def, hc0_eq, hca_eq, hcr_eq, hs_eq, hst_eq]
    have hlam_le : forceOfAddiction p q (staticSusceptibleContact q) s a st ≤ 6 / 1000 := by
      rw [forceOfAddiction_eq_classical_mul_mixingFactor p hq _ s a st, mixingFactor_def,
        hmean_c0, hg_eq, hc0_eq]
      have hβ : p.β = 45 / 1000 := rfl
      have ha' : a = 13 / 100 := rfl
      rw [hβ, ha']
      have h1 : 45 / 1000 * (κ * (7220 / 10028)) * (13 / 100) *
          (5 / ((27714 / 72200) * 5 + (13 / 100) * (667 / 200) + (351 / 722) * 5)) ≤
          45 / 1000 * (1 * (7220 / 10028)) * (13 / 100) *
          (5 / ((27714 / 72200) * 5 + (13 / 100) * (667 / 200) + (351 / 722) * 5)) := by
        gcongr
      have h2 : (45 : ℝ) / 1000 * (1 * (7220 / 10028)) * (13 / 100) *
          (5 / ((27714 / 72200) * 5 + (13 / 100) * (667 / 200) + (351 / 722) * 5)) ≤
          6 / 1000 := by
        norm_num
      exact h1.trans h2
    have hexp_c0 : (994 : ℝ) / 1000 ≤
        Real.exp (-forceOfAddiction p q (staticSusceptibleContact q) s a st) := by
      have h1 : 1 - forceOfAddiction p q (staticSusceptibleContact q) s a st ≤
          Real.exp (-forceOfAddiction p q (staticSusceptibleContact q) s a st) := by
        linarith [Real.add_one_le_exp (-forceOfAddiction p q (staticSusceptibleContact q) s a st)]
      linarith
    have hfactor_ge : (1 : ℝ) / 3 * (45 / 1000 * (7220 / 10028) * (13 / 100) *
        ((13 / 100) * (667 / 200) + (351 / 722) * 5)) /
        ((27714 / 72200) * 5 + (13 / 100) * (667 / 200) + (351 / 722) * 5) ^ 2 ≤
        p.β * reducingFn p st * a * (a * staticAddictedContact q + st * staticReformedContact q) /
          (meanContact q s a st (staticSusceptibleContact q)) ^ 2 := by
      rw [hg_eq, hca_eq, hcr_eq, hmean_c0, hst_eq]
      have hβ : p.β = 45 / 1000 := rfl
      have ha' : a = 13 / 100 := rfl
      rw [hβ, ha']
      have hden_pos : (0 : ℝ) <
          ((27714 / 72200) * 5 + (13 / 100) * (667 / 200) + (351 / 722) * 5) ^ 2 := by norm_num
      have hnum_le : (1 : ℝ) / 3 * (45 / 1000 * (7220 / 10028) * (13 / 100) *
          ((13 / 100) * (667 / 200) + (351 / 722) * 5)) ≤
          45 / 1000 * (κ * (7220 / 10028)) * (13 / 100) *
          ((13 / 100) * (667 / 200) + (351 / 722) * 5) := by
        linarith
      exact div_le_div_of_nonneg_right hnum_le hden_pos.le
    have hLp_c0_ge : (994 : ℝ) / 1000 *
        ((1 : ℝ) / 3 * (45 / 1000 * (7220 / 10028) * (13 / 100) *
          ((13 / 100) * (667 / 200) + (351 / 722) * 5)) /
          ((27714 / 72200) * 5 + (13 / 100) * (667 / 200) + (351 / 722) * 5) ^ 2) ≤
        addictionProbIntervalLipschitz p q (staticSusceptibleContact q) s a st := by
      rw [addictionProbIntervalLipschitz_def]
      exact mul_le_mul hexp_c0 hfactor_ge (by norm_num) (Real.exp_pos _).le
    have hLp_cs_ge : (994 : ℝ) / 1000 *
        ((1 : ℝ) / 3 * (45 / 1000 * (7220 / 10028) * (13 / 100) *
          ((13 / 100) * (667 / 200) + (351 / 722) * 5)) /
          ((27714 / 72200) * 5 + (13 / 100) * (667 / 200) + (351 / 722) * 5) ^ 2) ≤
        addictionProbIntervalLipschitz p q (adaptiveBranchContact p q a) s a st :=
      hLp_c0_ge.trans hanti
    have hdiv_eq : 2 * valueDiffUpperBound p q q.τ *
        addictionProbIntervalLipschitz p q (adaptiveBranchContact p q a) s a st /
        flowUtilityStrongConcavity q =
        (2 * valueDiffUpperBound p q q.τ / flowUtilityStrongConcavity q) *
          addictionProbIntervalLipschitz p q (adaptiveBranchContact p q a) s a st := by ring
    rw [hdiv_eq, hgap_eq]
    have h1 : (2322 : ℝ) * ((994 : ℝ) / 1000 *
        ((1 : ℝ) / 3 * (45 / 1000 * (7220 / 10028) * (13 / 100) *
          ((13 / 100) * (667 / 200) + (351 / 722) * 5)) /
          ((27714 / 72200) * 5 + (13 / 100) * (667 / 200) + (351 / 722) * 5) ^ 2)) ≤
        (2 * valueDiffUpperBound p q q.τ / flowUtilityStrongConcavity q) *
          addictionProbIntervalLipschitz p q (adaptiveBranchContact p q a) s a st :=
      mul_le_mul hK_lower hLp_cs_ge (by norm_num) hK_nn
    have h2 : (120213 : ℝ) / 342200 <
        (2322 : ℝ) * ((994 : ℝ) / 1000 *
          ((1 : ℝ) / 3 * (45 / 1000 * (7220 / 10028) * (13 / 100) *
            ((13 / 100) * (667 / 200) + (351 / 722) * 5)) /
            ((27714 / 72200) * 5 + (13 / 100) * (667 / 200) + (351 / 722) * 5) ^ 2)) := by
      norm_num
    linarith
  exact ⟨hp, hq, le_rfl, le_rfl, ha_mem, h_sup_counter, h_int_counter⟩

/-- **Counterexample to the `τ ≤ 24`, `β ≤ 0.045` sufficient-condition box (`κ = 1`)**: for
admissible parameters `γ = 0.0027`, `φ = 0.0044`, `μ = 0.00015`, `ν = 0.8`, `b^s = b^r = 10`,
`b^a = 6.67`, `γ_u = 0.25`, `δ = 0.9999` with `κ = 1 ∈ (0, 1]`, `τ = 24 ≤ 24`, `β = 0.045 ≤ 0.045`,
and `a = 0.13 ∈ (0, ā)`, the inequality `2 K_max L_p / κ_u ≤ c₀ a (1 - ρ) / (a + s̃*(a))` fails
both for `L_p = L_p^sup` and for the tighter interval Lipschitz constant `L_p = L_p(C^{s*})`. -/
theorem lem_m1pos_counterexample_kappa_one :
    let p : EpidemiologicalParams := ⟨45 / 1000, 1, 27 / 10000, 44 / 10000, 15 / 100000, 8 / 10⟩
    let q : BehavioralParams := ⟨10, 667 / 100, 10, 1 / 4, 9999 / 10000, 24⟩
    let a : ℝ := 13 / 100
    let st : ℝ := reformedBranch p a
    p.IsAdmissible ∧ q.IsAdmissible ∧ q.τ ≤ 24 ∧ p.β ≤ 45 / 1000 ∧
      a ∈ Set.Ioo 0 (maxAddictedPrevalence p) ∧
      staticSusceptibleContact q * a * (1 - activityRatio q) / (a + st) <
        2 * valueDiffUpperBound p q q.τ * addictionProbLipschitzBound p q a st /
          flowUtilityStrongConcavity q ∧
      staticSusceptibleContact q * a * (1 - activityRatio q) / (a + st) <
        2 * valueDiffUpperBound p q q.τ *
          addictionProbIntervalLipschitz p q (adaptiveBranchContact p q a)
            (susceptibleBranch p a) a st /
          flowUtilityStrongConcavity q :=
  table1_counterexample_core (by norm_num) (le_refl 1) rfl rfl

/-- **Counterexample to the `τ ≤ 24`, `β ≤ 0.045` sufficient-condition box (`κ = 1/3`)**: for
admissible parameters `γ = 0.0027`, `φ = 0.0044`, `μ = 0.00015`, `ν = 0.8`, `b^s = b^r = 10`,
`b^a = 6.67`, `γ_u = 0.25`, `δ = 0.9999` with `κ = 1/3` (where `β₀ = 0.009` gives
`β₀ κ = 0.003`), setting `β = 0.045 ≤ 0.045`, `τ = 24 ≤ 24`, and `a = 0.13 ∈ (0, ā)` violates
`2 K_max L_p / κ_u ≤ c₀ a (1 - ρ) / (a + s̃*(a))` for both `L_p^sup` and `L_p(C^{s*})`. -/
theorem lem_m1pos_counterexample_baseline_kappa :
    let p : EpidemiologicalParams :=
      ⟨45 / 1000, 1 / 3, 27 / 10000, 44 / 10000, 15 / 100000, 8 / 10⟩
    let q : BehavioralParams := ⟨10, 667 / 100, 10, 1 / 4, 9999 / 10000, 24⟩
    let a : ℝ := 13 / 100
    let st : ℝ := reformedBranch p a
    p.IsAdmissible ∧ q.IsAdmissible ∧ q.τ ≤ 24 ∧ p.β ≤ 45 / 1000 ∧
      a ∈ Set.Ioo 0 (maxAddictedPrevalence p) ∧
      staticSusceptibleContact q * a * (1 - activityRatio q) / (a + st) <
        2 * valueDiffUpperBound p q q.τ * addictionProbLipschitzBound p q a st /
          flowUtilityStrongConcavity q ∧
      staticSusceptibleContact q * a * (1 - activityRatio q) / (a + st) <
        2 * valueDiffUpperBound p q q.τ *
          addictionProbIntervalLipschitz p q (adaptiveBranchContact p q a)
            (susceptibleBranch p a) a st /
          flowUtilityStrongConcavity q :=
  table1_counterexample_core (le_refl _) (by norm_num) rfl rfl

/-! ### Sharp repaired theorems for Lemma `lem:m1pos` -/

/-- **Uniform parameter regime for mixing-factor dominance**: whenever `b^a < b^s` and
`2 K_max(τ) β κ / κ_u ≤ c₀² ρ (1 - ρ)` (equivalently
`δ β κ (1 - ρ)⁻¹ ∑_{j < τ} (δ (1 - P^r))^j ≤ γ_u ρ`), the sufficient condition
`2 K_max L_p / κ_u ≤ c₀ a (1 - ρ) / (a + s̃*(a))` holds uniformly across the entire endemic
branch `a ∈ (0, ā)`, implying `M(a) > 1` for every `a ∈ (0, ā)` and `R_c^b < R_c^cl`. -/
theorem repaired_lem_m1pos_uniform_regime {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) (hba : q.ba < q.bs)
    (hreg : 2 * valueDiffUpperBound p q q.τ * p.β * p.κ / flowUtilityStrongConcavity q ≤
      (staticSusceptibleContact q) ^ 2 * activityRatio q * (1 - activityRatio q)) :
    (∀ a ∈ Set.Ioo 0 (maxAddictedPrevalence p),
      2 * valueDiffUpperBound p q q.τ *
        addictionProbLipschitzBound p q a (reformedBranch p a) /
        flowUtilityStrongConcavity q ≤
        staticSusceptibleContact q * a * (1 - activityRatio q) / (a + reformedBranch p a)) ∧
    (∀ a ∈ Set.Ioo 0 (maxAddictedPrevalence p), 1 < adaptiveBranchModifier p q a) ∧
    (∀ {aStar : ℝ}, aStar ∈ Set.Ioo 0 (maxAddictedPrevalence p) →
      IsMinOn (classicalBranchCurve p) (Set.Ioo 0 (maxAddictedPrevalence p)) aStar →
      foldThreshold p (adaptiveBranchModifier p q) < classicalFoldThreshold p) := by
  set c0 := staticSusceptibleContact q
  set ρ := activityRatio q
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hrho_pos : 0 < ρ := activityRatio_pos hq
  have h1rho_pos : 0 < 1 - ρ := sub_pos.mpr ((activityRatio_lt_one_iff hq).mpr hba)
  have hku_pos := flowUtilityStrongConcavity_pos hq
  have hK_nn := valueDiffUpperBound_nonneg hp hq q.τ
  have hca_eq : staticAddictedContact q = ρ * c0 := by
    rw [staticAddictedContact_def, show ρ = q.ba / q.bs from activityRatio_def q,
      show c0 = q.bs / 2 from staticSusceptibleContact_def q]
    field_simp [hq.bs_pos.ne']
  have hcr_eq : staticReformedContact q = c0 := staticReformedContact_eq hq
  have hsuff_all : ∀ a ∈ Set.Ioo 0 (maxAddictedPrevalence p),
      2 * valueDiffUpperBound p q q.τ *
        addictionProbLipschitzBound p q a (reformedBranch p a) /
        flowUtilityStrongConcavity q ≤
        c0 * a * (1 - ρ) / (a + reformedBranch p a) := by
    intro a ha
    set st := reformedBranch p a
    have hst_nn : 0 ≤ st := reformedBranch_nonneg hp ha.1.le
    have hast_pos : 0 < a + st := add_pos_of_pos_of_nonneg ha.1 hst_nn
    have hden_ge : (a + st) * (ρ * c0) ≤
        a * staticAddictedContact q + st * staticReformedContact q := by
      rw [hca_eq, hcr_eq]
      have hrho_c0 : ρ * c0 ≤ c0 := by
        have h1 : ρ * c0 ≤ 1 * c0 :=
          mul_le_mul_of_nonneg_right (activityRatio_le_one hq) hc0_pos.le
        linarith
      have hst_mul : st * (ρ * c0) ≤ st * c0 := mul_le_mul_of_nonneg_left hrho_c0 hst_nn
      linarith
    have hden_pos : 0 < (a + st) * (ρ * c0) := mul_pos hast_pos (mul_pos hrho_pos hc0_pos)
    have hnum_le : p.β * reducingFn p st * a ≤ p.β * p.κ * a :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (reducingFn_le_kappa hp hst_nn) hp.beta_pos.le) ha.1.le
    have hLp_le : addictionProbLipschitzBound p q a st ≤ p.β * p.κ * a / ((a + st) * (ρ * c0)) := by
      rw [addictionProbLipschitzBound_def]
      exact div_le_div₀
        (mul_nonneg (mul_nonneg hp.beta_pos.le hp.kappa_pos.le) ha.1.le)
        hnum_le hden_pos hden_ge
    have hKcoef_nn : 0 ≤ 2 * valueDiffUpperBound p q q.τ / flowUtilityStrongConcavity q :=
      div_nonneg (mul_nonneg two_pos.le hK_nn) hku_pos.le
    calc
      2 * valueDiffUpperBound p q q.τ * addictionProbLipschitzBound p q a st /
          flowUtilityStrongConcavity q
          = (2 * valueDiffUpperBound p q q.τ / flowUtilityStrongConcavity q) *
              addictionProbLipschitzBound p q a st := by ring
      _ ≤ (2 * valueDiffUpperBound p q q.τ / flowUtilityStrongConcavity q) *
            (p.β * p.κ * a / ((a + st) * (ρ * c0))) :=
          mul_le_mul_of_nonneg_left hLp_le hKcoef_nn
      _ = (2 * valueDiffUpperBound p q q.τ * p.β * p.κ / flowUtilityStrongConcavity q) *
            (a / ((a + st) * (ρ * c0))) := by ring
      _ ≤ (c0 ^ 2 * ρ * (1 - ρ)) * (a / ((a + st) * (ρ * c0))) :=
          mul_le_mul_of_nonneg_right hreg
            (div_nonneg ha.1.le hden_pos.le)
      _ = c0 * a * (1 - ρ) / (a + st) := by
          field_simp [hc0_pos.ne', hrho_pos.ne', hast_pos.ne']
  have hM_gt : ∀ a ∈ Set.Ioo 0 (maxAddictedPrevalence p), 1 < adaptiveBranchModifier p q a :=
    fun a ha ↦ one_lt_adaptiveBranchModifier_of_sufficient hp hq hba ha (hsuff_all a ha)
  refine ⟨hsuff_all, hM_gt, fun {aStar} haStar hmin ↦ ?_⟩
  refine foldThreshold_lt_classical hp (fun a ha ↦ (hM_gt a ha).le) haStar hmin ?_
  exact ⟨Set.Ioo 0 (maxAddictedPrevalence p), isOpen_Ioo.mem_nhds haStar, fun a ha ↦ hM_gt a ha⟩

/-- **Small-prevalence parameter regime for mixing-factor dominance**: whenever `b^a < b^s` and
`2 K_max(τ) β κ (1 + γ/μ) / κ_u < c₀² (1 - ρ) (ρ + γ/μ)`, the sufficient condition
`2 K_max L_p / κ_u ≤ c₀ a (1 - ρ) / (a + s̃*(a))` holds on a non-empty neighborhood
`(0, a₀) ⊆ (0, ā)` of `a = 0⁺`. -/
theorem repaired_lem_m1pos_small_prevalence {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) (hba : q.ba < q.bs)
    (hsmall : 2 * valueDiffUpperBound p q q.τ * p.β * p.κ * (1 + p.γ / p.μ) /
        flowUtilityStrongConcavity q <
      (staticSusceptibleContact q) ^ 2 * (1 - activityRatio q) *
        (activityRatio q + p.γ / p.μ)) :
    ∃ a₀ ∈ Set.Ioo 0 (maxAddictedPrevalence p),
      ∀ a ∈ Set.Ioo 0 a₀,
        2 * valueDiffUpperBound p q q.τ *
          addictionProbLipschitzBound p q a (reformedBranch p a) /
          flowUtilityStrongConcavity q ≤
          staticSusceptibleContact q * a * (1 - activityRatio q) / (a + reformedBranch p a) := by
  set c0 := staticSusceptibleContact q
  set ρ := activityRatio q
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hrho_pos : 0 < ρ := activityRatio_pos hq
  have h1rho_pos : 0 < 1 - ρ := sub_pos.mpr ((activityRatio_lt_one_iff hq).mpr hba)
  have hku_pos := flowUtilityStrongConcavity_pos hq
  have hK_nn := valueDiffUpperBound_nonneg hp hq q.τ
  have hca_eq : staticAddictedContact q = ρ * c0 := by
    rw [staticAddictedContact_def, show ρ = q.ba / q.bs from activityRatio_def q,
      show c0 = q.bs / 2 from staticSusceptibleContact_def q]
    field_simp [hq.bs_pos.ne']
  have hcr_eq : staticReformedContact q = c0 := staticReformedContact_eq hq
  set ratio : ℝ → ℝ := fun a ↦
    (2 * valueDiffUpperBound p q q.τ / flowUtilityStrongConcavity q) *
      (p.β * p.κ / (c0 * (ρ + p.γ / (p.φ * a + p.μ))))
  set rhs0 : ℝ → ℝ := fun a ↦
    c0 * (1 - ρ) / (1 + p.γ / (p.φ * a + p.μ))
  have hden0_pos : 0 < c0 * (ρ + p.γ / (p.φ * 0 + p.μ)) := by
    have h1 : 0 < p.γ / (p.φ * 0 + p.μ) := div_pos hp.gamma_pos (by simpa using hp.mu_pos)
    positivity
  have hden1_pos : 0 < 1 + p.γ / (p.φ * 0 + p.μ) := by
    have h1 : 0 < p.γ / (p.φ * 0 + p.μ) := div_pos hp.gamma_pos (by simpa using hp.mu_pos)
    linarith
  have hratio_cont : ContinuousAt ratio 0 := by
    refine ContinuousAt.const_mul ?_ _
    refine ContinuousAt.div continuousAt_const ?_ hden0_pos.ne'
    refine ContinuousAt.const_mul ?_ _
    refine ContinuousAt.add continuousAt_const ?_
    refine ContinuousAt.div continuousAt_const ?_ (by simpa using hp.mu_pos.ne')
    exact (continuousAt_const.mul continuousAt_id).add continuousAt_const
  have hrhs0_cont : ContinuousAt rhs0 0 := by
    refine ContinuousAt.div continuousAt_const ?_ hden1_pos.ne'
    refine ContinuousAt.add continuousAt_const ?_
    refine ContinuousAt.div continuousAt_const ?_ (by simpa using hp.mu_pos.ne')
    exact (continuousAt_const.mul continuousAt_id).add continuousAt_const
  have hlt0 : ratio 0 < rhs0 0 := by
    dsimp [ratio, rhs0]
    simp only [mul_zero, zero_add]
    have h1 : 0 < ρ + p.γ / p.μ := by positivity [hp.gamma_pos, hp.mu_pos]
    have h2 : 0 < 1 + p.γ / p.μ := by positivity [hp.gamma_pos, hp.mu_pos]
    have hdiv_lt : (2 * valueDiffUpperBound p q q.τ * p.β * p.κ / flowUtilityStrongConcavity q) /
        (c0 * (ρ + p.γ / p.μ)) <
        c0 * (1 - ρ) / (1 + p.γ / p.μ) := by
      rw [div_lt_div_iff₀ (mul_pos hc0_pos h1) h2]
      have hmul : (2 * valueDiffUpperBound p q q.τ * p.β * p.κ / flowUtilityStrongConcavity q) *
          (1 + p.γ / p.μ) <
          c0 ^ 2 * (1 - ρ) * (ρ + p.γ / p.μ) := by
        rw [div_mul_eq_mul_div]
        exact hsmall
      have hrhs_eq : (c0 * (1 - ρ)) * (c0 * (ρ + p.γ / p.μ)) =
          c0 ^ 2 * (1 - ρ) * (ρ + p.γ / p.μ) := by ring
      linarith
    have hle_lhs : 2 * valueDiffUpperBound p q q.τ / flowUtilityStrongConcavity q *
        (p.β * p.κ / (c0 * (ρ + p.γ / p.μ))) =
        (2 * valueDiffUpperBound p q q.τ * p.β * p.κ / flowUtilityStrongConcavity q) /
          (c0 * (ρ + p.γ / p.μ)) := by ring
    rw [hle_lhs]
    exact hdiv_lt
  have hev_lt : ∀ᶠ a in 𝓝 (0 : ℝ), ratio a < rhs0 a := by
    have hdiff := (hrhs0_cont.sub hratio_cont).tendsto.eventually (lt_mem_nhds (sub_pos.mpr hlt0))
    exact hdiff.mono fun _ ha ↦ sub_pos.mp ha
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev_lt
  set aBar := maxAddictedPrevalence p
  have haBar_pos : 0 < aBar := maxAddictedPrevalence_pos hp
  set a₀ := min (aBar / 2) (δ / 2)
  have ha0_pos : 0 < a₀ := lt_min (half_pos haBar_pos) (half_pos hδ_pos)
  have ha0_bar : a₀ < aBar := (min_le_left _ _).trans_lt (half_lt_self haBar_pos)
  refine ⟨a₀, ⟨ha0_pos, ha0_bar⟩, fun a ha ↦ ?_⟩
  have ha_dist : dist a 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ha.1]
    exact ha.2.trans_le ((min_le_right _ _).trans_lt (half_lt_self hδ_pos)).le
  have hpt : ratio a < rhs0 a := hδ ha_dist
  set st := reformedBranch p a
  have hst_nn : 0 ≤ st := reformedBranch_nonneg hp ha.1.le
  have hst_eq : st = a * (p.γ / (p.φ * a + p.μ)) := by
    dsimp [st]
    rw [reformedBranch_def]
    ring
  have hden_eq : a * staticAddictedContact q + st * staticReformedContact q =
      a * (c0 * (ρ + p.γ / (p.φ * a + p.μ))) := by
    rw [hca_eq, hcr_eq, hst_eq]
    ring
  have hast_eq : a + st = a * (1 + p.γ / (p.φ * a + p.μ)) := by
    rw [hst_eq]
    ring
  have hq_pos : 0 < p.γ / (p.φ * a + p.μ) :=
    div_pos hp.gamma_pos (add_pos_of_nonneg_of_pos (mul_nonneg hp.phi_pos.le ha.1.le) hp.mu_pos)
  have hden_pos : 0 < a * staticAddictedContact q + st * staticReformedContact q := by
    rw [hden_eq]
    exact mul_pos ha.1 (mul_pos hc0_pos (add_pos hrho_pos hq_pos))
  have hLp_le : addictionProbLipschitzBound p q a st ≤
      p.β * p.κ / (c0 * (ρ + p.γ / (p.φ * a + p.μ))) := by
    rw [addictionProbLipschitzBound_def, hden_eq]
    have hg_le : reducingFn p st ≤ p.κ := reducingFn_le_kappa hp hst_nn
    have hnum_le : p.β * reducingFn p st * a ≤ p.β * p.κ * a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_le hp.beta_pos.le) ha.1.le
    have h1 : p.β * reducingFn p st * a / (a * (c0 * (ρ + p.γ / (p.φ * a + p.μ)))) ≤
        p.β * p.κ * a / (a * (c0 * (ρ + p.γ / (p.φ * a + p.μ)))) :=
      div_le_div_of_nonneg_right hnum_le (by rw [← hden_eq]; exact hden_pos.le)
    have hcancel : p.β * p.κ * a / (a * (c0 * (ρ + p.γ / (p.φ * a + p.μ)))) =
        p.β * p.κ / (c0 * (ρ + p.γ / (p.φ * a + p.μ))) := by
      field_simp [ha.1.ne']
    linarith
  have hrhs_eq : c0 * a * (1 - ρ) / (a + st) = rhs0 a := by
    rw [hast_eq]
    dsimp [rhs0]
    field_simp [ha.1.ne']
  have hKcoef_nn : 0 ≤ 2 * valueDiffUpperBound p q q.τ / flowUtilityStrongConcavity q :=
    div_nonneg (mul_nonneg two_pos.le hK_nn) hku_pos.le
  calc
    2 * valueDiffUpperBound p q q.τ * addictionProbLipschitzBound p q a st /
        flowUtilityStrongConcavity q
        = (2 * valueDiffUpperBound p q q.τ / flowUtilityStrongConcavity q) *
            addictionProbLipschitzBound p q a st := by ring
    _ ≤ ratio a := mul_le_mul_of_nonneg_left hLp_le hKcoef_nn
    _ ≤ rhs0 a := hpt.le
    _ = c0 * a * (1 - ρ) / (a + st) := hrhs_eq.symm

end Papers.arxiv_2607_00421

end
