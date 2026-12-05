module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fauss, H. Vincent Poor, and
   Abdelhak M. Zoubir, "The Nonparametric Kiefer--Weiss Problem", arXiv:2605.31465 (v1),
   https://arxiv.org/abs/2605.31465. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_31465.OptimalPolicy
public import Papers.arxiv_2605_31465.ExamplesModels

import PaperLib.Probability.GaussianTail.MillsRatio

/-!
# The Nonparametric Kiefer–Weiss Problem: Section 5 Equalization Counterexamples

This module formalizes counterexamples to the universal sample-budget equalization claims in
Section 5, bullet 1 (`manuscript.tex:414`) of Michael Fauss, H. Vincent Poor, and Abdelhak M.
Zoubir, *The Nonparametric Kiefer–Weiss Problem* (`arXiv:2605.31465v1`), under standard Lean axioms.

Section 5 bullet 1 asserts that:
1. the optimal stopping policy `optStoppingPolicy` (`ψ*`) satisfies
   `condExpectedSampleSize ψ* x = ENNReal.ofReal c₀` for all trajectories `x : ℕ → X`; and
2. this equalization property holds not only for `mStar`, but for every function
   `m : ℝ → ℕ` with `1 ≤ m z`.

By `condExpectedSampleSize_budgetStoppingPolicy_eq_iff` (proved in `OptimalPolicy.lean`),
equalization along trajectory `x` is equivalent to `S_N(x) * c_N(x) → 0` as `N → ∞`. Along
trajectories where `1 / m(z_t)` is summable (`∑' t, 1 / m(z_t) < ∞`), the product remainder
`S_N(x) * c_N(x)` remains bounded strictly away from `0`, causing strict inequality
`condExpectedSampleSize ψ x < ENNReal.ofReal c₀`.

## Main declarations

* `survivalProb_mul_budget_ge_of_le`, `condExpectedSampleSize_budgetStoppingPolicy_le_sub`,
  `condExpectedSampleSize_budgetStoppingPolicy_lt_of_le`: general trajectory product-remainder
  lower bound and strict sub-equalization criteria for `budgetStoppingPolicy`.
* `fastGrowthBudget`, `exists_budgetStoppingPolicy_condExpectedSampleSize_lt`,
  `not_forall_budgetStoppingPolicy_equalization`: explicit Bernoulli(`1/3` vs `2/3`)
  counterexample for `m(z) = max 1 ⌈4 z⌉` at `z₀ = 1`, `c₀ = 1`, `x = fun _ ↦ true`
  (`condExpectedSampleSize ≤ ENNReal.ofReal (1 / 2) < ENNReal.ofReal 1`).
* `tendsto_mStar_stdGaussian_atTop`, `exists_gt_and_stepLR_stdGaussian_eq`: divergence
  `m*(z) → ∞` as `z → ∞` in the Gaussian `N(0, 1)` vs `N(1, 1)` model.
* `exists_optStoppingPolicy_condExpectedSampleSize_lt_two`,
  `exists_optStoppingPolicy_condExpectedSampleSize_lt_one`,
  `not_forall_optStoppingPolicy_equalization_gaussian`,
  `not_forall_optStoppingPolicy_equalization`: genuine-carrier counterexamples proving that
  `optStoppingPolicy` (`ψ*`) can fail equalization (`≤ 5/4 < 2` at `z₀ = 1, c₀ = 2`, and
  `≤ 1/2 < 1` at `c₀ = 1` for sufficiently large `z₀ ≥ 1`).

## Source correspondence

* Section 5, bullet 1 (`manuscript.tex:414`):
  - Failure for arbitrary `m : ℝ → ℕ≥1`: `fastGrowthBudget`,
    `condExpectedSampleSize_fastGrowthBudget_lt`,
    `exists_budgetStoppingPolicy_condExpectedSampleSize_lt`,
    `not_forall_budgetStoppingPolicy_equalization`.
  - Failure for `optStoppingPolicy` (`ψ*`): `tendsto_mStar_stdGaussian_atTop`,
    `exists_optStoppingPolicy_condExpectedSampleSize_lt_two`,
    `exists_optStoppingPolicy_condExpectedSampleSize_lt_one`,
    `not_forall_optStoppingPolicy_equalization_gaussian`,
    `not_forall_optStoppingPolicy_equalization`.

## Formalization notes

In `manuscript.tex:414`, both universal equalization claims fail along trajectories where the
continuation budget `m(z_t)` grows fast enough that `∑_t 1 / m(z_t) < ∞`. Equalization holds if
and only if `S_N(x) c_N(x) → 0` (`condExpectedSampleSize_budgetStoppingPolicy_eq_iff`), e.g. when
`m(z_t)` stays bounded (`condExpectedSampleSize_budgetStoppingPolicy_eq_of_bounded`). Notice that
strict sub-equalization preserves feasibility (`condExpectedSampleSize ψ x ≤ ENNReal.ofReal c₀`),
so Theorem 4.9 (`stoppingCost_optStoppingPolicy`) remains completely valid.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2605_31465

/-! ### 1. Product-Remainder Lower Bound for `budgetStoppingPolicy` -/

section ProductRemainderBound

variable {X : Type*} [MeasurableSpace X]

private lemma one_sub_sum_le_prod_one_sub {s : Finset ℕ} {a : ℕ → ℝ}
    (ha : ∀ t ∈ s, a t ∈ Set.Icc (0 : ℝ) 1) :
    1 - ∑ t ∈ s, a t ≤ ∏ t ∈ s, (1 - a t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hai := ha i (Finset.mem_insert_self i s)
    have has : ∀ t ∈ s, a t ∈ Set.Icc (0 : ℝ) 1 :=
      fun t ht ↦ ha t (Finset.mem_insert_of_mem ht)
    have hsum : 0 ≤ ∑ t ∈ s, a t := Finset.sum_nonneg fun t ht ↦ (has t ht).1
    rw [Finset.sum_insert his, Finset.prod_insert his]
    have h1 := mul_le_mul_of_nonneg_left (ih has) (sub_nonneg.mpr hai.2)
    have hmul : 0 ≤ a i * ∑ t ∈ s, a t := mul_nonneg hai.1 hsum
    linarith

/-- Product-remainder lower bound for `budgetStoppingPolicy`: if along trajectory `x` starting at
`t₀` we have `c_t ≤ m(z_t)` and `1 / m(z_t) ≤ a_t` with `a_t ∈ [0, 1]` for all `t ≥ t₀`, then
for every `N ≥ t₀`,
`S_N(x) * c_N(x) ≥ (S_{t₀}(x) * c_{t₀}(x)) * (1 - ∑ t ∈ Finset.Ico t₀ N, a t)`. -/
theorem survivalProb_mul_budget_ge_of_le {P₀ P₁ : Measure X} {m : ℝ → ℕ}
    (hm_meas : Measurable m) (hm_pos : ∀ z, 1 ≤ m z) {z₀ c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (x : ℕ → X) (t₀ : ℕ) (a : ℕ → ℝ) (ha : ∀ t, t₀ ≤ t → a t ∈ Set.Icc (0 : ℝ) 1)
    (hc_le : ∀ t, t₀ ≤ t →
      (budgetState P₀ P₁ m z₀ c₀ t (seqPrefix t x)).2 ≤
        (m (budgetState P₀ P₁ m z₀ c₀ t (seqPrefix t x)).1 : ℝ))
    (hm_ge : ∀ t, t₀ ≤ t →
      1 / (m (budgetState P₀ P₁ m z₀ c₀ t (seqPrefix t x)).1 : ℝ) ≤ a t)
    {N : ℕ} (hN : t₀ ≤ N) :
    survivalProb (budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀) t₀ x *
        (budgetState P₀ P₁ m z₀ c₀ t₀ (seqPrefix t₀ x)).2 *
        (1 - ∑ t ∈ Finset.Ico t₀ N, a t) ≤
      survivalProb (budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀) N x *
        (budgetState P₀ P₁ m z₀ c₀ N (seqPrefix N x)).2 := by
  let ψ := budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀
  let z : ℕ → ℝ := fun t ↦ (budgetState P₀ P₁ m z₀ c₀ t (seqPrefix t x)).1
  let c : ℕ → ℝ := fun t ↦ (budgetState P₀ P₁ m z₀ c₀ t (seqPrefix t x)).2
  let R : ℕ → ℝ := fun t ↦ survivalProb ψ t x * c t
  have hR_nn : ∀ t, 0 ≤ R t := fun t ↦ mul_nonneg (survivalProb_nonneg ψ t x)
    (budgetState_snd_nonneg P₀ P₁ hm_pos z₀ hc₀ t (seqPrefix t x))
  have hprod : ∀ k ≥ t₀, R t₀ * ∏ t ∈ Finset.Ico t₀ k, (1 - a t) ≤ R k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | @succ k hk ih =>
      have hstep := survivalProb_succ_mul_budget_add_eq (P₀ := P₀) (P₁ := P₁) hm_meas hm_pos
        z₀ c₀ hc₀ k x
      change survivalProb ψ (k + 1) x + R (k + 1) = R k at hstep
      have hm1 : (1 : ℝ) ≤ (m (z k) : ℝ) := by exact_mod_cast hm_pos (z k)
      have hm_pos_r : (0 : ℝ) < (m (z k) : ℝ) := zero_lt_one.trans_le hm1
      have hmax : max (c k) (m (z k) : ℝ) = (m (z k) : ℝ) := max_eq_right (hc_le k hk)
      have hSk1 : survivalProb ψ (k + 1) x = R k / (m (z k) : ℝ) := by
        rw [survivalProb_succ, budgetStoppingPolicy_prob]
        dsimp only [R, z, c] at hmax ⊢
        rw [hmax]
        ring
      have hRk1 : R (k + 1) = R k * (1 - 1 / (m (z k) : ℝ)) := by
        calc R (k + 1) = R k - survivalProb ψ (k + 1) x := by linarith
          _ = R k - R k / (m (z k) : ℝ) := by rw [hSk1]
          _ = R k * (1 - 1 / (m (z k) : ℝ)) := by ring
      have h1a : 1 - a k ≤ 1 - 1 / (m (z k) : ℝ) := sub_le_sub_left (hm_ge k hk) 1
      have h0a : 0 ≤ 1 - a k := sub_nonneg.mpr (ha k hk).2
      rw [Finset.prod_Ico_succ_top hk]
      calc R t₀ * ((∏ t ∈ Finset.Ico t₀ k, (1 - a t)) * (1 - a k))
          = (R t₀ * ∏ t ∈ Finset.Ico t₀ k, (1 - a t)) * (1 - a k) := by ring
        _ ≤ R k * (1 - a k) := mul_le_mul_of_nonneg_right ih h0a
        _ ≤ R k * (1 - 1 / (m (z k) : ℝ)) := mul_le_mul_of_nonneg_left h1a (hR_nn k)
        _ = R (k + 1) := hRk1.symm
  have hbernoulli : 1 - ∑ t ∈ Finset.Ico t₀ N, a t ≤ ∏ t ∈ Finset.Ico t₀ N, (1 - a t) :=
    one_sub_sum_le_prod_one_sub fun t ht ↦ ha t (Finset.mem_Ico.mp ht).1
  exact (mul_le_mul_of_nonneg_left hbernoulli (hR_nn t₀)).trans (hprod N hN)

/-- Upper bound `condExpectedSampleSize ψ x ≤ ENNReal.ofReal (c₀ - L)` whenever the product
remainder satisfies `L ≤ S_N(x) * c_N(x)` for all `N ≥ t₀`. -/
theorem condExpectedSampleSize_budgetStoppingPolicy_le_sub
    {P₀ P₁ : Measure X} {m : ℝ → ℕ} (hm_meas : Measurable m) (hm_pos : ∀ z, 1 ≤ m z)
    {z₀ c₀ : ℝ} (hc₀ : 0 ≤ c₀) (x : ℕ → X) (t₀ : ℕ) {L : ℝ}
    (hL : ∀ N, t₀ ≤ N →
      L ≤ survivalProb (budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀) N x *
        (budgetState P₀ P₁ m z₀ c₀ N (seqPrefix N x)).2) :
    condExpectedSampleSize (budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀) x ≤
      ENNReal.ofReal (c₀ - L) := by
  let ψ := budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀
  rw [condExpectedSampleSize_def,
    ENNReal.tsum_eq_iSup_nat (f := fun t ↦ ENNReal.ofReal (survivalProb ψ (t + 1) x))]
  refine iSup_le fun N ↦ ?_
  let M := max N t₀
  have hsub : ∑ t ∈ Finset.range N, ENNReal.ofReal (survivalProb ψ (t + 1) x) ≤
      ∑ t ∈ Finset.range M, ENNReal.ofReal (survivalProb ψ (t + 1) x) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left N t₀))
  have hsum : ∑ t ∈ Finset.range M, ENNReal.ofReal (survivalProb ψ (t + 1) x) =
      ENNReal.ofReal (∑ t ∈ Finset.range M, survivalProb ψ (t + 1) x) :=
    (ENNReal.ofReal_sum_of_nonneg fun t _ ↦ survivalProb_nonneg ψ (t + 1) x).symm
  refine hsub.trans ?_
  rw [hsum, sum_survivalProb_budgetStoppingPolicy hm_meas hm_pos z₀ c₀ hc₀ M x]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hL M (le_max_right N t₀)) c₀)

/-- Strict sub-equalization criterion: whenever `0 < c₀`, `0 < L`, and `L ≤ S_N(x) * c_N(x)` for
all `N ≥ t₀`, `condExpectedSampleSize ψ x < ENNReal.ofReal c₀`. -/
theorem condExpectedSampleSize_budgetStoppingPolicy_lt_of_le
    {P₀ P₁ : Measure X} {m : ℝ → ℕ} (hm_meas : Measurable m) (hm_pos : ∀ z, 1 ≤ m z)
    {z₀ c₀ : ℝ} (hc₀ : 0 < c₀) (x : ℕ → X) (t₀ : ℕ) {L : ℝ} (hLpos : 0 < L)
    (hL : ∀ N, t₀ ≤ N →
      L ≤ survivalProb (budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀.le) N x *
        (budgetState P₀ P₁ m z₀ c₀ N (seqPrefix N x)).2) :
    condExpectedSampleSize (budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀.le) x <
      ENNReal.ofReal c₀ :=
  (condExpectedSampleSize_budgetStoppingPolicy_le_sub hm_meas hm_pos hc₀.le x t₀ hL).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hc₀).mpr (by linarith))

end ProductRemainderBound

/-! ### 2. Counterexample to Universal Equalization for Arbitrary `m : ℝ → ℕ≥1` -/

section ArbitraryBudgetCounterexample

/-- Fast-growing budget function `m(z) = max 1 ⌈4 z⌉` on `ℝ` (`m(2^t) = 2^{t+2}`). -/
noncomputable def fastGrowthBudget (z : ℝ) : ℕ := max 1 (Nat.ceil (4 * z))

/-- Definitional unfolding of `fastGrowthBudget`. -/
theorem fastGrowthBudget_def : fastGrowthBudget = fun z : ℝ ↦ max 1 (Nat.ceil (4 * z)) := by rfl

/-- Pointwise evaluation of `fastGrowthBudget`. -/
@[simp, grind =]
theorem fastGrowthBudget_apply (z : ℝ) : fastGrowthBudget z = max 1 (Nat.ceil (4 * z)) := by rfl

/-- Monotonicity of `fastGrowthBudget` on `ℝ`. -/
theorem monotone_fastGrowthBudget : Monotone fastGrowthBudget := fun z₁ z₂ h ↦
  max_le_max_left 1 (Nat.ceil_mono (by linarith))

/-- Measurability of `fastGrowthBudget : ℝ → ℕ`. -/
@[fun_prop]
theorem measurable_fastGrowthBudget : Measurable fastGrowthBudget :=
  monotone_fastGrowthBudget.measurable

/-- Positivity `1 ≤ fastGrowthBudget z` for all `z : ℝ`. -/
theorem one_le_fastGrowthBudget (z : ℝ) : 1 ≤ fastGrowthBudget z := le_max_left 1 _

/-- Along the all-`true` Bernoulli(`1/3` vs `2/3`) trajectory `x = fun _ ↦ true`, the likelihood
ratio state at step `t` from `z₀ = 1` equals `2 ^ t`. -/
theorem budgetState_fastGrowthBudget_fst (t : ℕ) :
    (budgetState bernoulliThirdMeasure bernoulliTwoThirdsMeasure fastGrowthBudget 1 1 t
      (seqPrefix t (fun _ : ℕ ↦ true))).1 = (2 : ℝ) ^ t := by
  induction t with
  | zero => simp [budgetState_zero]
  | succ t ih =>
    have hpre : Fin.init (seqPrefix (t + 1) (fun _ : ℕ ↦ true)) =
        seqPrefix t (fun _ : ℕ ↦ true) := by
      ext i; simp [Fin.init_def, seqPrefix_apply]
    rw [budgetState_succ, hpre, budgetStepState_apply]
    dsimp only
    rw [ih, seqPrefix_apply, stepLR_bernoulliThird_apply]
    simp [pow_succ]

/-- Evaluation `fastGrowthBudget (2 ^ t) = 2 ^ (t + 2)`. -/
theorem fastGrowthBudget_two_pow (t : ℕ) : fastGrowthBudget ((2 : ℝ) ^ t) = 2 ^ (t + 2) := by
  rw [fastGrowthBudget_apply]
  have hmul : (4 : ℝ) * (2 : ℝ) ^ t = ((2 ^ (t + 2) : ℕ) : ℝ) := by
    push_cast; rw [pow_add]; ring
  rw [hmul, Nat.ceil_natCast]
  exact max_eq_right (Nat.one_le_pow (t + 2) 2 (by norm_num))

/-- Along `x = fun _ ↦ true`, the sample budget `c_t` never exceeds `fastGrowthBudget (z_t)`. -/
theorem budgetState_fastGrowthBudget_snd_le (t : ℕ) :
    (budgetState bernoulliThirdMeasure bernoulliTwoThirdsMeasure fastGrowthBudget 1 1 t
        (seqPrefix t (fun _ : ℕ ↦ true))).2 ≤
      (fastGrowthBudget (budgetState bernoulliThirdMeasure bernoulliTwoThirdsMeasure
        fastGrowthBudget 1 1 t (seqPrefix t (fun _ : ℕ ↦ true))).1 : ℝ) := by
  have hct : ∀ k : ℕ,
      (budgetState bernoulliThirdMeasure bernoulliTwoThirdsMeasure fastGrowthBudget 1 1 k
        (seqPrefix k (fun _ : ℕ ↦ true))).2 ≤ (2 : ℝ) ^ (k + 2) := by
    intro k
    induction k with
    | zero => simp [budgetState_zero]
    | succ k ih =>
      have hpre : Fin.init (seqPrefix (k + 1) (fun _ : ℕ ↦ true)) =
          seqPrefix k (fun _ : ℕ ↦ true) := by
        ext i; simp [Fin.init_def, seqPrefix_apply]
      rw [budgetState_succ, hpre, budgetStepState_apply]
      dsimp only
      rw [budgetState_fastGrowthBudget_fst k, fastGrowthBudget_two_pow k]
      have hc_le : max (budgetState bernoulliThirdMeasure bernoulliTwoThirdsMeasure
          fastGrowthBudget 1 1 k (seqPrefix k (fun _ : ℕ ↦ true))).2
          ((2 : ℝ) ^ (k + 2)) ≤ (2 : ℝ) ^ (k + 2) := max_le ih le_rfl
      have hk : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ (k + 3) := by
        calc (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ (k + 2) * 2 := by
              linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (k + 2)]
          _ = (2 : ℝ) ^ ((k + 2) + 1) := (pow_succ 2 (k + 2)).symm
      rw [show k + 1 + 2 = k + 3 by omega]
      push_cast
      linarith
  rw [budgetState_fastGrowthBudget_fst t, fastGrowthBudget_two_pow t]
  push_cast
  exact hct t

private lemma sum_neg_two_pow_sub_two (N : ℕ) :
    ∑ t ∈ Finset.range N, (2 : ℝ) ^ (-(t + 2 : ℤ)) = 1 / 2 - (2 : ℝ) ^ (-(N + 1 : ℤ)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : (2 : ℝ) ^ (-(N + 1 : ℤ)) = 2 * (2 : ℝ) ^ (-(N + 2 : ℤ)) := by
      have hz : (-(N + 1 : ℤ)) = 1 + (-(N + 2 : ℤ)) := by omega
      rw [hz, zpow_add₀ (by norm_num), zpow_one]
    have hcast : (-((N + 1 : ℕ) + 1 : ℤ)) = (-(N + 2 : ℤ)) := by omega
    rw [hcast]
    linarith

/-- Along `x = fun _ ↦ true` in the Bernoulli(`1/3` vs `2/3`) model, `fastGrowthBudget` yields
conditional expected sample size at most `1 / 2 < 1` starting from `z₀ = 1`, `c₀ = 1`. -/
theorem condExpectedSampleSize_fastGrowthBudget_le :
    condExpectedSampleSize
        (budgetStoppingPolicy bernoulliThirdMeasure bernoulliTwoThirdsMeasure fastGrowthBudget
          measurable_fastGrowthBudget one_le_fastGrowthBudget 1 1 zero_le_one)
        (fun _ : ℕ ↦ true) ≤ ENNReal.ofReal (1 / 2) := by
  let x : ℕ → Bool := fun _ ↦ true
  let a : ℕ → ℝ := fun t ↦ (2 : ℝ) ^ (-(t + 2 : ℤ))
  have ha : ∀ t, 0 ≤ t → a t ∈ Set.Icc (0 : ℝ) 1 := fun t _ ↦ by
    refine ⟨by positivity, ?_⟩
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hm_ge : ∀ t, 0 ≤ t →
      1 / (fastGrowthBudget (budgetState bernoulliThirdMeasure bernoulliTwoThirdsMeasure
        fastGrowthBudget 1 1 t (seqPrefix t x)).1 : ℝ) ≤ a t := fun t _ ↦ by
    rw [budgetState_fastGrowthBudget_fst t, fastGrowthBudget_two_pow t]
    dsimp only [a]
    push_cast
    rw [one_div, ← zpow_natCast, ← zpow_neg]; exact le_rfl
  refine condExpectedSampleSize_budgetStoppingPolicy_le_sub measurable_fastGrowthBudget
    one_le_fastGrowthBudget zero_le_one x 0 (L := 1 / 2) ?_ |>.trans_eq (by norm_num)
  intro N _
  have hrem := survivalProb_mul_budget_ge_of_le (P₀ := bernoulliThirdMeasure)
    (P₁ := bernoulliTwoThirdsMeasure) measurable_fastGrowthBudget one_le_fastGrowthBudget
    zero_le_one x 0 a ha (fun t _ ↦ budgetState_fastGrowthBudget_snd_le t) hm_ge (Nat.zero_le N)
  have h0 : survivalProb (budgetStoppingPolicy bernoulliThirdMeasure bernoulliTwoThirdsMeasure
      fastGrowthBudget measurable_fastGrowthBudget one_le_fastGrowthBudget 1 1 zero_le_one) 0 x *
      (budgetState bernoulliThirdMeasure bernoulliTwoThirdsMeasure fastGrowthBudget 1 1 0
        (seqPrefix 0 x)).2 = 1 := by
    simp [survivalProb_zero, budgetState_zero]
  rw [h0, one_mul, Nat.Ico_zero_eq_range, sum_neg_two_pow_sub_two N] at hrem
  have hpos : 0 ≤ (2 : ℝ) ^ (-(N + 1 : ℤ)) := by positivity
  linarith

/-- Strict sub-equalization `< ENNReal.ofReal 1` for `fastGrowthBudget` in the Bernoulli model. -/
theorem condExpectedSampleSize_fastGrowthBudget_lt :
    condExpectedSampleSize
        (budgetStoppingPolicy bernoulliThirdMeasure bernoulliTwoThirdsMeasure fastGrowthBudget
          measurable_fastGrowthBudget one_le_fastGrowthBudget 1 1 zero_le_one)
        (fun _ : ℕ ↦ true) < ENNReal.ofReal 1 :=
  condExpectedSampleSize_fastGrowthBudget_le.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num))

/-- Counterexample refuting Section 5 (`manuscript.tex:414`) universal equalization for arbitrary
positive integer budget selectors `m : ℝ → ℕ≥1`. -/
theorem exists_budgetStoppingPolicy_condExpectedSampleSize_lt :
    ∃ (m : ℝ → ℕ) (hm_meas : Measurable m) (hm_pos : ∀ z, 1 ≤ m z) (x : ℕ → Bool),
      condExpectedSampleSize
        (budgetStoppingPolicy bernoulliThirdMeasure bernoulliTwoThirdsMeasure m hm_meas hm_pos
          1 1 zero_le_one) x < ENNReal.ofReal 1 :=
  ⟨fastGrowthBudget, measurable_fastGrowthBudget, one_le_fastGrowthBudget, fun _ ↦ true,
    condExpectedSampleSize_fastGrowthBudget_lt⟩

/-- Explicit negation of the universal equalization statement for arbitrary `m : ℝ → ℕ≥1` even on
standing-assumption models (`bernoulliThirdMeasure`, `bernoulliTwoThirdsMeasure`, `z₀ = 1`,
`c₀ = 1`). -/
theorem not_forall_budgetStoppingPolicy_equalization :
    ¬ ∀ (m : ℝ → ℕ) (hm_meas : Measurable m) (hm_pos : ∀ z, 1 ≤ m z) (x : ℕ → Bool),
      condExpectedSampleSize
        (budgetStoppingPolicy bernoulliThirdMeasure bernoulliTwoThirdsMeasure m hm_meas hm_pos
          1 1 zero_le_one) x = ENNReal.ofReal 1 := by
  intro hall
  exact condExpectedSampleSize_fastGrowthBudget_lt.ne
    (hall fastGrowthBudget measurable_fastGrowthBudget one_le_fastGrowthBudget (fun _ ↦ true))

end ArbitraryBudgetCounterexample

/-! ### 3. Divergence `m*(z) → ∞` on Gaussian `N(0, 1)` vs `N(1, 1)` -/

section GaussianMStarDivergence

private lemma integrable_stoppingCost_fixedSample_stepLR (P₀ P₁ : Measure ℝ)
    [IsProbabilityMeasure P₀] {z : ℝ} (hz : 0 ≤ z) (k : ℕ) :
    Integrable (fun x₀ : ℝ ↦ stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀)
      (fixedSampleStoppingPolicy ℝ k)) P₀ ∧
    ∫ x₀ : ℝ, stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (fixedSampleStoppingPolicy ℝ k) ∂P₀ =
      stoppingCost P₀ P₁ z (fixedSampleStoppingPolicy ℝ (k + 1)) := by
  let F : (ℕ → ℝ) → ℝ := fun w ↦ kwCap (z * seqLR P₀ P₁ (k + 1) w)
  have hF_meas : Measurable F :=
    measurable_kwCap.comp (measurable_const.mul (measurable_seqLR P₀ P₁ (k + 1)))
  have hF_icc : ∀ w, F w ∈ Set.Icc (0 : ℝ) 1 := fun w ↦
    ⟨kwCap_nonneg (mul_nonneg hz (seqLR_nonneg P₀ P₁ (k + 1) w)), kwCap_le_one _⟩
  have hF_int : Integrable F (iidSeqMeasure P₀) :=
    Integrable.of_mem_Icc 0 1 hF_meas.aemeasurable (Eventually.of_forall hF_icc)
  have hG_int : Integrable (fun p : ℝ × (ℕ → ℝ) ↦ F (consSeq p.1 p.2))
      (P₀.prod (iidSeqMeasure P₀)) :=
    Integrable.of_mem_Icc 0 1 (hF_meas.comp measurable_consSeq_uncurry).aemeasurable
      (Eventually.of_forall fun p ↦ hF_icc (consSeq p.1 p.2))
  have hinner : ∀ x₀ : ℝ, ∫ y : ℕ → ℝ, F (consSeq x₀ y) ∂(iidSeqMeasure P₀) =
      stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (fixedSampleStoppingPolicy ℝ k) := fun x₀ ↦ by
    rw [stoppingCost_fixedSampleStoppingPolicy_eq_integral]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [F]
    rw [seqLR_succ_consSeq, mul_assoc]
  refine ⟨?_, ?_⟩
  · simpa only [hinner] using hG_int.integral_prod_left
  · rw [stoppingCost_fixedSampleStoppingPolicy_eq_integral]
    have hcon := integral_iidSeqMeasure_cons P₀ hF_int
    simpa only [hinner] using hcon.symm

private lemma iidSeqMeasure_stdGaussian_real_seqLR_lt {lam : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    (iidSeqMeasure stdGaussianMeasure).real
        {w | Real.exp lam * seqLR stdGaussianMeasure unitMeanGaussianMeasure k w < 1} ≤
      gaussianQ ((lam - (k : ℝ) / 2) / Real.sqrt k) := by
  let P₀ := stdGaussianMeasure
  let P₁ := unitMeanGaussianMeasure
  let z := Real.exp lam
  let S : Set (Fin k → ℝ) := {u | z * prefixLR P₀ P₁ k u < 1}
  have hS : MeasurableSet S := measurableSet_lt
    (measurable_const.mul (measurable_prefixLR P₀ P₁ k)) measurable_const
  have hST : S =ᵐ[Measure.pi fun _ : Fin k ↦ P₀]
      (fun u : Fin k → ℝ ↦ (∑ i : Fin k, u i) - (k : ℝ) / 2) ⁻¹' Iio (-lam) := by
    filter_upwards [prefixLR_stdGaussian_ae k] with u hu
    simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
    rw [hu]
    dsimp only [z]
    rw [← Real.exp_add, Real.exp_lt_one_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hpre : {w | z * seqLR P₀ P₁ k w < 1} = {w | seqPrefix k w ∈ S} := by
    ext w; simp [S, seqLR_apply]
  have hmap_eq : (iidSeqMeasure P₀).real {w | seqPrefix k w ∈ S} =
      (Measure.pi fun _ : Fin k ↦ P₀).real S := by
    simp only [measureReal_def]
    rw [show {w : ℕ → ℝ | seqPrefix k w ∈ S} = (seqPrefix k) ⁻¹' S from rfl,
      ← Measure.map_apply (measurable_seqPrefix k) hS, iidSeqMeasure_map_seqPrefix]
  have hsum : Measurable (fun u : Fin k → ℝ ↦ (∑ i : Fin k, u i) - (k : ℝ) / 2) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).sub measurable_const
  have hlaw := stdGaussianMeasure_def ▸ hasLaw_sum_llr_pi_gaussianReal 0 k
  have hreal_eq : (iidSeqMeasure P₀).real {w | z * seqLR P₀ P₁ k w < 1} =
      (gaussianReal ((k : ℝ) * (0 - 1 / 2)) k).real (Iio (-lam)) := by
    rw [hpre, hmap_eq, measureReal_congr hST]
    simp only [measureReal_def]
    rw [← Measure.map_apply hsum measurableSet_Iio, hlaw.map_eq]
  rw [hreal_eq]
  have hmono : (gaussianReal ((k : ℝ) * (0 - 1 / 2)) k).real (Iio (-lam)) ≤
      (gaussianReal ((k : ℝ) * (0 - 1 / 2)) k).real (Iic (-lam)) :=
    measureReal_mono Set.Iio_subset_Iic_self
  refine hmono.trans_eq ?_
  rw [← cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ (Nat.cast_ne_zero.mpr (by omega)),
    gaussianQ_eq_cdf_neg]
  simp only [NNReal.coe_natCast]
  congr 1; ring

private lemma minimalStoppingCost_stdGaussian_lower_bound {lam δ : ℝ} (hδ : 0 < δ)
    (hlam : 0 < lam) {T₀ m : ℕ} (hm1 : 1 ≤ m) (hmT : m ≤ T₀) (hT₀_pos : 1 ≤ T₀)
    (hT₀_hi : (T₀ : ℝ) ≤ (2 - δ) * lam) :
    (1 - ((m : ℝ) - 1) / (T₀ : ℝ)) * (1 - lam * Real.exp (-(δ ^ 2 / 16) * lam)) ≤
      ∫ x₀, minimalStoppingCost stdGaussianMeasure unitMeanGaussianMeasure
        (Real.exp lam * stepLR stdGaussianMeasure unitMeanGaussianMeasure x₀)
        ((m : ℝ) - 1) ∂stdGaussianMeasure := by
  let P₀ := stdGaussianMeasure
  let P₁ := unitMeanGaussianMeasure
  let z := Real.exp lam
  let bad : ℕ → ℝ → ℝ := fun t x₀ ↦
    (iidSeqMeasure P₀).real {y | z * stepLR P₀ P₁ x₀ * seqLR P₀ P₁ t y < 1}
  have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hT₀posr : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast hT₀_pos
  have hmTr : (m : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hmT
  have hcoeff_nn : 0 ≤ 1 - ((m : ℝ) - 1) / (T₀ : ℝ) :=
    sub_nonneg.mpr ((div_le_one hT₀posr).mpr (by linarith))
  have hpt : ∀ x₀ : ℝ,
      (1 - ((m : ℝ) - 1) / (T₀ : ℝ)) * (1 - ∑ t ∈ Finset.range T₀, bad t x₀) ≤
        minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) ((m : ℝ) - 1) := by
    intro x₀
    let B : Set (ℕ → ℝ) :=
      ⋃ t ∈ Finset.range T₀, {y | z * stepLR P₀ P₁ x₀ * seqLR P₀ P₁ t y < 1}
    have hB_meas : MeasurableSet B := Finset.measurableSet_biUnion (Finset.range T₀) fun t _ ↦
      measurableSet_lt ((measurable_const.mul (measurable_seqLR P₀ P₁ t))) measurable_const
    have hB_sub : (iidSeqMeasure P₀).real B ≤ ∑ t ∈ Finset.range T₀, bad t x₀ := by
      refine (measureReal_biUnion_finset_le (Finset.range T₀) fun t ↦
        {y | z * stepLR P₀ P₁ x₀ * seqLR P₀ P₁ t y < 1}).trans (Finset.sum_le_sum fun t _ ↦ le_rfl)
    have hBc : 1 - ∑ t ∈ Finset.range T₀, bad t x₀ ≤ (iidSeqMeasure P₀).real Bᶜ := by
      rw [probReal_compl_eq_one_sub hB_meas]; linarith
    have hlow : (1 - ((m : ℝ) - 1) / (T₀ : ℝ)) * (1 - ∑ t ∈ Finset.range T₀, bad t x₀) ≤
        (1 - ((m : ℝ) - 1) / (T₀ : ℝ)) * (iidSeqMeasure P₀).real Bᶜ :=
      mul_le_mul_of_nonneg_left hBc hcoeff_nn
    refine hlow.trans ?_
    rw [minimalStoppingCost_def]
    refine le_csInf ((nonempty_feasibleStoppingPolicies (sub_nonneg.mpr hm1r)).image _) ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    have hz₀ : 0 ≤ z * stepLR P₀ P₁ x₀ := mul_nonneg (Real.exp_pos lam).le (stepLR_nonneg P₀ P₁ x₀)
    have hsumm : ∀ y, Summable fun t : ℕ ↦
        kwCap (z * stepLR P₀ P₁ x₀ * seqLR P₀ P₁ t y) * stopMass ψ t y := fun y ↦
      Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (kwCap_nonneg (mul_nonneg hz₀
        (seqLR_nonneg P₀ P₁ t y))) (stopMass_nonneg ψ t y))
        (fun t ↦ mul_le_of_le_one_left (stopMass_nonneg ψ t y) (kwCap_le_one _))
        (summable_stopMass ψ y)
    have hind_int : Integrable (Bᶜ.indicator (fun _ : ℕ → ℝ ↦ 1 - ((m : ℝ) - 1) / (T₀ : ℝ)))
        (iidSeqMeasure P₀) := (integrable_const _).indicator hB_meas.compl
    have hcost_int : Integrable (fun y : ℕ → ℝ ↦
        ∑' t : ℕ, kwCap (z * stepLR P₀ P₁ x₀ * seqLR P₀ P₁ t y) * stopMass ψ t y)
        (iidSeqMeasure P₀) := by
      refine Integrable.of_mem_Icc 0 1 (Measurable.tsum fun t ↦
        (measurable_kwCap.comp (measurable_const.mul (measurable_seqLR P₀ P₁ t))).mul
          (measurable_stopMass ψ t)).aemeasurable (Eventually.of_forall fun y ↦ ⟨tsum_nonneg fun t ↦
        mul_nonneg (kwCap_nonneg (mul_nonneg hz₀ (seqLR_nonneg P₀ P₁ t y)))
          (stopMass_nonneg ψ t y), ((hsumm y).tsum_le_tsum (fun t ↦ mul_le_of_le_one_left
            (stopMass_nonneg ψ t y) (kwCap_le_one _)) (summable_stopMass ψ y)).trans
          (tsum_stopMass_le_one ψ y)⟩)
    have hmono : ∀ y : ℕ → ℝ,
        Bᶜ.indicator (fun _ ↦ 1 - ((m : ℝ) - 1) / (T₀ : ℝ)) y ≤
          ∑' t : ℕ, kwCap (z * stepLR P₀ P₁ x₀ * seqLR P₀ P₁ t y) * stopMass ψ t y := fun y ↦ by
      by_cases hy : y ∈ Bᶜ
      · rw [Set.indicator_of_mem hy]
        have hy_not : ∀ t ∈ Finset.range T₀, 1 ≤ z * stepLR P₀ P₁ x₀ * seqLR P₀ P₁ t y := by
          intro t ht
          by_contra hlt
          exact hy (Set.mem_biUnion ht (not_le.mp hlt))
        have hsum_le : ∑ t ∈ Finset.range T₀,
            kwCap (z * stepLR P₀ P₁ x₀ * seqLR P₀ P₁ t y) * stopMass ψ t y ≤
            ∑' t : ℕ, kwCap (z * stepLR P₀ P₁ x₀ * seqLR P₀ P₁ t y) * stopMass ψ t y :=
          (hsumm y).sum_le_tsum (Finset.range T₀) fun t _ ↦
            mul_nonneg (kwCap_nonneg (mul_nonneg hz₀ (seqLR_nonneg P₀ P₁ t y)))
              (stopMass_nonneg ψ t y)
        have hsum_eq : ∑ t ∈ Finset.range T₀,
            kwCap (z * stepLR P₀ P₁ x₀ * seqLR P₀ P₁ t y) * stopMass ψ t y =
            1 - survivalProb ψ T₀ y := by
          rw [← sum_stopMass_range ψ T₀ y]
          exact Finset.sum_congr rfl fun t ht ↦ by rw [kwCap_of_one_le (hy_not t ht), one_mul]
        have hsurv := survivalProb_le_div_of_condExpectedSampleSize_le (sub_nonneg.mpr hm1r)
          hT₀_pos (mem_feasibleStoppingPolicies_iff.mp hψ y)
        linarith
      · rw [Set.indicator_of_notMem hy]
        exact tsum_nonneg fun t ↦ mul_nonneg (kwCap_nonneg (mul_nonneg hz₀
          (seqLR_nonneg P₀ P₁ t y))) (stopMass_nonneg ψ t y)
    have hint_le := integral_mono hind_int hcost_int hmono
    rw [integral_indicator hB_meas.compl, setIntegral_const, smul_eq_mul, mul_comm,
      ← stoppingCost_def] at hint_le
    exact hint_le
  have hbad_int : ∀ t : ℕ, Integrable (bad t) P₀ ∧
      ∫ x₀ : ℝ, bad t x₀ ∂P₀ = (iidSeqMeasure P₀).real {w | z * seqLR P₀ P₁ (t + 1) w < 1} := by
    intro t
    let W : Set (ℕ → ℝ) := {w | z * seqLR P₀ P₁ (t + 1) w < 1}
    have hW : MeasurableSet W :=
      measurableSet_lt (measurable_const.mul (measurable_seqLR P₀ P₁ (t + 1))) measurable_const
    let g : (ℕ → ℝ) → ℝ := W.indicator (fun _ ↦ 1)
    have hg_int : Integrable g (iidSeqMeasure P₀) := (integrable_const (1 : ℝ)).indicator hW
    have hG_int : Integrable (fun p : ℝ × (ℕ → ℝ) ↦ g (consSeq p.1 p.2))
        (P₀.prod (iidSeqMeasure P₀)) :=
      Integrable.of_mem_Icc 0 1
        ((measurable_const.indicator hW).comp measurable_consSeq_uncurry).aemeasurable
        (Eventually.of_forall fun p ↦ by
          dsimp only [g]; rw [Set.indicator_apply]; split_ifs <;> norm_num)
    have hinner : ∀ x₀ : ℝ, ∫ y : ℕ → ℝ, g (consSeq x₀ y) ∂(iidSeqMeasure P₀) = bad t x₀ := by
      intro x₀
      let Sx : Set (ℕ → ℝ) := {y | z * stepLR P₀ P₁ x₀ * seqLR P₀ P₁ t y < 1}
      have hSx : MeasurableSet Sx :=
        measurableSet_lt (measurable_const.mul (measurable_seqLR P₀ P₁ t)) measurable_const
      have hfg : (fun y ↦ g (consSeq x₀ y)) = Sx.indicator (fun _ ↦ (1 : ℝ)) := by
        ext y; simp only [g, W, Sx, Set.indicator_apply, Set.mem_ofPred_eq, seqLR_succ_consSeq,
          mul_assoc]
      rw [hfg, integral_indicator hSx, setIntegral_const, smul_eq_mul, mul_one]
    refine ⟨by simpa only [hinner] using hG_int.integral_prod_left, ?_⟩
    have hcon := integral_iidSeqMeasure_cons P₀ hg_int
    simp only [hinner] at hcon
    rw [← hcon, integral_indicator hW, setIntegral_const, smul_eq_mul, mul_one]
  have hbad_bound : ∀ t ∈ Finset.range T₀,
      ∫ x₀ : ℝ, bad t x₀ ∂P₀ ≤ (1 / 2) * Real.exp (-(δ ^ 2 / 16) * lam) := by
    intro t ht
    rw [(hbad_int t).2]
    have hkt : 1 ≤ t + 1 := Nat.succ_pos t
    have hk_le : ((t + 1 : ℕ) : ℝ) ≤ (2 - δ) * lam :=
      (Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp ht))).trans hT₀_hi
    have hq := iidSeqMeasure_stdGaussian_real_seqLR_lt (lam := lam) hkt
    let k := t + 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkt
    have hk_hi2 : (k : ℝ) ≤ 2 * lam := hk_le.trans (by nlinarith [hδ, hlam])
    have hnum : (δ / 2) * lam ≤ lam - (k : ℝ) / 2 := by linarith
    have harg_pos : 0 ≤ (lam - (k : ℝ) / 2) / Real.sqrt k :=
      div_nonneg (le_trans (mul_nonneg (half_pos hδ).le hlam.le) hnum) (Real.sqrt_nonneg k)
    have hchernoff := gaussianQ_le_half_mul_exp_neg_sq_div_two harg_pos
    have hsq : (δ ^ 2 / 16) * lam ≤ ((lam - (k : ℝ) / 2) / Real.sqrt k) ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt hk_pos.le, div_div, mul_comm _ 2]
      have hnum_sq : ((δ / 2) * lam) ^ 2 ≤ (lam - (k : ℝ) / 2) ^ 2 :=
        sq_le_sq' (by linarith [mul_pos (half_pos hδ) hlam]) hnum
      have hden_le : 2 * (k : ℝ) ≤ 4 * lam := by linarith
      calc (δ ^ 2 / 16) * lam = ((δ / 2) * lam) ^ 2 / (4 * lam) := by
            field_simp [hlam.ne']; ring
        _ ≤ ((δ / 2) * lam) ^ 2 / (2 * (k : ℝ)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
        _ ≤ (lam - (k : ℝ) / 2) ^ 2 / (2 * (k : ℝ)) :=
            div_le_div_of_nonneg_right hnum_sq (by positivity)
    refine hq.trans (hchernoff.trans ?_)
    rw [show -((lam - (k : ℝ) / 2) / Real.sqrt k) ^ 2 / 2 =
        -(((lam - (k : ℝ) / 2) / Real.sqrt k) ^ 2 / 2) by ring,
      show -(δ ^ 2 / 16) * lam = -((δ ^ 2 / 16) * lam) by ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hsq)) (by norm_num)
  have hsum_bad : ∑ t ∈ Finset.range T₀, ∫ x₀ : ℝ, bad t x₀ ∂P₀ ≤
      lam * Real.exp (-(δ ^ 2 / 16) * lam) := by
    calc ∑ t ∈ Finset.range T₀, ∫ x₀ : ℝ, bad t x₀ ∂P₀
        ≤ ∑ _t ∈ Finset.range T₀, ((1 / 2) * Real.exp (-(δ ^ 2 / 16) * lam)) :=
          Finset.sum_le_sum hbad_bound
      _ = (T₀ : ℝ) * ((1 / 2) * Real.exp (-(δ ^ 2 / 16) * lam)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * lam) * ((1 / 2) * Real.exp (-(δ ^ 2 / 16) * lam)) :=
          mul_le_mul_of_nonneg_right (hT₀_hi.trans (by nlinarith [hδ, hlam])) (by positivity)
      _ = lam * Real.exp (-(δ ^ 2 / 16) * lam) := by ring
  have hint_lhs : Integrable (fun x₀ : ℝ ↦
      (1 - ((m : ℝ) - 1) / (T₀ : ℝ)) * (1 - ∑ t ∈ Finset.range T₀, bad t x₀)) P₀ :=
    ((integrable_const (1 : ℝ)).sub
      (integrable_finsetSum (Finset.range T₀) fun t _ ↦ (hbad_int t).1)).const_mul _
  have hint_rhs := integrable_minimalStoppingCost_stepLR
    unitMeanGaussianMeasure_ac_stdGaussianMeasure (Real.exp_pos lam).le ((m : ℝ) - 1)
  have hint_eq : ∫ x₀ : ℝ,
      (1 - ((m : ℝ) - 1) / (T₀ : ℝ)) * (1 - ∑ t ∈ Finset.range T₀, bad t x₀) ∂P₀ =
      (1 - ((m : ℝ) - 1) / (T₀ : ℝ)) * (1 - ∑ t ∈ Finset.range T₀, ∫ x₀ : ℝ, bad t x₀ ∂P₀) := by
    rw [integral_const_mul,
      integral_sub (integrable_const 1)
        (integrable_finsetSum (Finset.range T₀) fun t _ ↦ (hbad_int t).1),
      integral_const, probReal_univ, smul_eq_mul, mul_one,
      integral_finsetSum (Finset.range T₀) fun t _ ↦ (hbad_int t).1]
  have hmono_int := integral_mono hint_lhs hint_rhs hpt
  rw [hint_eq] at hmono_int
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hsum_bad 1) hcoeff_nn).trans hmono_int

private lemma unlimitedRandGain_stdGaussian_le {lam δ : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    {M' T₀ m : ℕ} (hm1 : 1 ≤ m) (hmM' : m ≤ M') (hM'T : M' ≤ T₀) (hT₀_pos : 1 ≤ T₀)
    (hT₀_hi : (T₀ : ℝ) ≤ (2 - δ) * lam) :
    unlimitedRandGain stdGaussianMeasure unitMeanGaussianMeasure (Real.exp lam) (m : ℝ) ≤
      (1 - 1 / (M' : ℝ)) / (T₀ : ℝ) + lam * Real.exp (-(δ ^ 2 / 16) * lam) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hM'r : (1 : ℝ) ≤ (M' : ℝ) := hm1r.trans (by exact_mod_cast hmM')
  have hmM'r : (m : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hmM'
  have hT₀posr : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast hT₀_pos
  have hkw : kwCap (Real.exp lam) = 1 := kwCap_of_one_le (Real.one_le_exp hlam.le)
  have hlow := minimalStoppingCost_stdGaussian_lower_bound hδ hlam hm1 (hmM'.trans hM'T)
    hT₀_pos hT₀_hi
  have ha0 : 0 ≤ ((m : ℝ) - 1) / (T₀ : ℝ) := div_nonneg (sub_nonneg.mpr hm1r) hT₀posr.le
  have hb0 : 0 ≤ lam * Real.exp (-(δ ^ 2 / 16) * lam) := by positivity
  have hab : 1 - (1 - ((m : ℝ) - 1) / (T₀ : ℝ)) * (1 - lam * Real.exp (-(δ ^ 2 / 16) * lam)) ≤
      ((m : ℝ) - 1) / (T₀ : ℝ) + lam * Real.exp (-(δ ^ 2 / 16) * lam) := by
    nlinarith
  rw [unlimitedRandGain_apply, hkw]
  have hnum : 1 - ∫ x₀, minimalStoppingCost stdGaussianMeasure unitMeanGaussianMeasure
      (Real.exp lam * stepLR stdGaussianMeasure unitMeanGaussianMeasure x₀)
      ((m : ℝ) - 1) ∂stdGaussianMeasure ≤
      ((m : ℝ) - 1) / (T₀ : ℝ) + lam * Real.exp (-(δ ^ 2 / 16) * lam) := by linarith
  refine (div_le_div_of_nonneg_right hnum hm_pos.le).trans ?_
  rw [add_div, show (((m : ℝ) - 1) / (T₀ : ℝ)) / (m : ℝ) = (1 - 1 / (m : ℝ)) / (T₀ : ℝ) by
    field_simp [hm_pos.ne', hT₀posr.ne']]
  have h1m : 1 - 1 / (m : ℝ) ≤ 1 - 1 / (M' : ℝ) :=
    sub_le_sub_left (one_div_le_one_div_of_le hm_pos hmM'r) 1
  have hdiv1 : (1 - 1 / (m : ℝ)) / (T₀ : ℝ) ≤ (1 - 1 / (M' : ℝ)) / (T₀ : ℝ) :=
    div_le_div_of_nonneg_right h1m hT₀posr.le
  have hdiv2 : lam * Real.exp (-(δ ^ 2 / 16) * lam) / (m : ℝ) ≤
      lam * Real.exp (-(δ ^ 2 / 16) * lam) := div_le_self hb0 hm1r
  linarith

private lemma supUnlimitedRandGain_stdGaussian_ge {lam δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 8)
    (hlam : 3 ≤ lam) :
    let N : ℕ := Nat.ceil ((2 + δ) * lam) + 1
    (1 - Real.exp (-(δ ^ 2 / 24) * lam)) / (N : ℝ) ≤
      supUnlimitedRandGain stdGaussianMeasure unitMeanGaussianMeasure (Real.exp lam) 1 := by
  intro N
  have hlam0 : 0 < lam := by linarith
  have hN_lo : (2 + δ) * lam + 1 ≤ (N : ℝ) := by
    have := Nat.le_ceil ((2 + δ) * lam)
    dsimp only [N]; push_cast; linarith
  have hN_hi : (N : ℝ) ≤ 3 * lam := by
    have hceil := Nat.ceil_lt_add_one (a := (2 + δ) * lam) (mul_nonneg (by linarith) hlam0.le)
    dsimp only [N]; push_cast; nlinarith
  have hN2 : 2 ≤ N := by
    have : (1 : ℝ) < ((Nat.ceil ((2 + δ) * lam) + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith [Nat.le_ceil ((2 + δ) * lam), hδ, hlam]
    have h1 : 1 < N := by exact_mod_cast this
    omega
  have hN1 : 1 ≤ N := by omega
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  refine le_trans ?_ (unlimitedRandGain_le_supUnlimitedRandGain stdGaussianMeasure
    unitMeanGaussianMeasure (Real.exp_pos lam).le le_rfl (Set.mem_Ici.mpr hN1r))
  have hz_pos : 0 < Real.exp lam := Real.exp_pos lam
  have hkw : kwCap (Real.exp lam) = 1 := kwCap_of_one_le (Real.one_le_exp hlam0.le)
  have hN_sub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN1, Nat.cast_one]
  have hint_le : ∫ x₀, minimalStoppingCost stdGaussianMeasure unitMeanGaussianMeasure
      (Real.exp lam * stepLR stdGaussianMeasure unitMeanGaussianMeasure x₀) ((N : ℝ) - 1)
      ∂stdGaussianMeasure ≤
      stoppingCost stdGaussianMeasure unitMeanGaussianMeasure (Real.exp lam)
        (fixedSampleStoppingPolicy ℝ N) := by
    have hfix := integrable_stoppingCost_fixedSample_stepLR stdGaussianMeasure
      unitMeanGaussianMeasure hz_pos.le (N - 1)
    rw [show N - 1 + 1 = N by omega] at hfix
    rw [← hfix.2]
    refine integral_mono (integrable_minimalStoppingCost_stepLR
      unitMeanGaussianMeasure_ac_stdGaussianMeasure hz_pos.le ((N : ℝ) - 1)) hfix.1 fun x₀ ↦ ?_
    rw [← hN_sub]
    exact minimalStoppingCost_le_stoppingCost stdGaussianMeasure unitMeanGaussianMeasure
      (mul_nonneg hz_pos.le (stepLR_nonneg _ _ x₀))
      (fixedSampleStoppingPolicy_mem_feasibleStoppingPolicies le_rfl)
  rw [stoppingCost_stdGaussian_fixedSampleStoppingPolicy hz_pos hN1,
    normalFSSTCostApprox_apply, Real.log_exp] at hint_le
  let u₁ : ℝ := ((N : ℝ) / 2 - lam) / Real.sqrt N
  let u₂ : ℝ := (lam + (N : ℝ) / 2) / Real.sqrt N
  have hu₁_num : (δ / 2) * lam ≤ (N : ℝ) / 2 - lam := by linarith
  have hu₁_pos : 0 ≤ u₁ :=
    div_nonneg (le_trans (mul_nonneg (half_pos hδ).le hlam0.le) hu₁_num) (Real.sqrt_nonneg N)
  have hu₂_pos : 0 ≤ u₂ := div_nonneg (by positivity) (Real.sqrt_nonneg N)
  have hsq₁ : (δ ^ 2 / 24) * lam ≤ u₁ ^ 2 / 2 := by
    dsimp only [u₁]
    rw [div_pow, Real.sq_sqrt hNpos.le, div_div, mul_comm _ 2]
    have hnum_sq : ((δ / 2) * lam) ^ 2 ≤ ((N : ℝ) / 2 - lam) ^ 2 :=
      sq_le_sq' (by linarith [mul_pos (half_pos hδ) hlam0]) hu₁_num
    have hden : 2 * (N : ℝ) ≤ 6 * lam := by linarith
    calc (δ ^ 2 / 24) * lam = ((δ / 2) * lam) ^ 2 / (6 * lam) := by
          field_simp [hlam0.ne']; ring
      _ ≤ ((δ / 2) * lam) ^ 2 / (2 * (N : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
      _ ≤ ((N : ℝ) / 2 - lam) ^ 2 / (2 * (N : ℝ)) :=
          div_le_div_of_nonneg_right hnum_sq (by positivity)
  have hsq₂ : -u₂ ^ 2 / 2 + lam = -(u₁ ^ 2 / 2) := by
    dsimp only [u₁, u₂]
    rw [div_pow, div_pow, Real.sq_sqrt hNpos.le]
    field_simp [hNpos.ne']
    ring
  have hterm1 : cdf (gaussianReal 0 1) ((-1 / 2 * (N : ℝ) + lam) / (1 * Real.sqrt N)) ≤
      (1 / 2) * Real.exp (-(δ ^ 2 / 24) * lam) := by
    rw [show (-1 / 2 * (N : ℝ) + lam) / (1 * Real.sqrt N) = -u₁ by dsimp only [u₁]; ring,
      ← gaussianQ_eq_cdf_neg]
    refine (gaussianQ_le_half_mul_exp_neg_sq_div_two hu₁_pos).trans ?_
    rw [show -u₁ ^ 2 / 2 = -(u₁ ^ 2 / 2) by ring,
      show -(δ ^ 2 / 24) * lam = -((δ ^ 2 / 24) * lam) by ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hsq₁)) (by norm_num)
  have hterm2 : Real.exp lam *
      cdf (gaussianReal 0 1) (-(lam + 1 / 2 * (N : ℝ)) / (1 * Real.sqrt N)) ≤
      (1 / 2) * Real.exp (-(δ ^ 2 / 24) * lam) := by
    rw [show -(lam + 1 / 2 * (N : ℝ)) / (1 * Real.sqrt N) = -u₂ by dsimp only [u₂]; ring,
      ← gaussianQ_eq_cdf_neg]
    calc Real.exp lam * gaussianQ u₂
        ≤ Real.exp lam * ((1 / 2) * Real.exp (-u₂ ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (gaussianQ_le_half_mul_exp_neg_sq_div_two hu₂_pos) hz_pos.le
      _ = (1 / 2) * Real.exp (-u₂ ^ 2 / 2 + lam) := by rw [mul_left_comm, ← Real.exp_add]; ring_nf
      _ = (1 / 2) * Real.exp (-(u₁ ^ 2 / 2)) := by rw [hsq₂]
      _ ≤ (1 / 2) * Real.exp (-(δ ^ 2 / 24) * lam) := by
          rw [show -(δ ^ 2 / 24) * lam = -((δ ^ 2 / 24) * lam) by ring]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hsq₁)) (by norm_num)
  rw [show (lam + (-1 / 2 : ℝ) * (N : ℝ)) / (1 * Real.sqrt N) =
      (-1 / 2 * (N : ℝ) + lam) / (1 * Real.sqrt N) by ring] at hint_le
  have hcost_ub : ∫ x₀, minimalStoppingCost stdGaussianMeasure unitMeanGaussianMeasure
      (Real.exp lam * stepLR stdGaussianMeasure unitMeanGaussianMeasure x₀) ((N : ℝ) - 1)
      ∂stdGaussianMeasure ≤ Real.exp (-(δ ^ 2 / 24) * lam) := by
    linarith [hint_le, hterm1, hterm2]
  rw [unlimitedRandGain_apply, hkw]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hcost_ub 1) hNpos.le

private lemma tendsto_sq_mul_exp_neg_mul_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun lam : ℝ ↦ lam ^ 2 * Real.exp (-c * lam)) atTop (𝓝 0) := by
  have hbound : ∀ lam : ℝ, 0 < lam → lam ^ 2 * Real.exp (-c * lam) ≤ (27 / c ^ 3) / lam := by
    intro lam hlam
    have hy : 0 < c * lam := mul_pos hc hlam
    have hexp1 : c * lam / 3 ≤ Real.exp (c * lam / 3) := by
      linarith [Real.add_one_le_exp (c * lam / 3)]
    have hcube : (c * lam / 3) ^ 3 ≤ Real.exp (c * lam) := by
      calc (c * lam / 3) ^ 3 ≤ Real.exp (c * lam / 3) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hexp1 3
        _ = Real.exp (3 * (c * lam / 3)) := (Real.exp_nat_mul _ 3).symm
        _ = Real.exp (c * lam) := by ring_nf
    have hexp_inv : Real.exp (-c * lam) ≤ 27 / (c ^ 3 * lam ^ 3) := by
      rw [show -c * lam = -(c * lam) by ring, Real.exp_neg]
      rw [← one_div]
      calc 1 / Real.exp (c * lam) ≤ 1 / (c * lam / 3) ^ 3 :=
            one_div_le_one_div_of_le (by positivity) hcube
        _ = 27 / (c ^ 3 * lam ^ 3) := by field_simp [hc.ne', hlam.ne']; ring
    calc lam ^ 2 * Real.exp (-c * lam)
        ≤ lam ^ 2 * (27 / (c ^ 3 * lam ^ 3)) := mul_le_mul_of_nonneg_left hexp_inv (sq_nonneg _)
      _ = (27 / c ^ 3) / lam := by field_simp [hc.ne', hlam.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := 27 / c ^ 3)).div_atTop tendsto_id)
    (Eventually.of_forall fun lam ↦ by positivity)
    ((eventually_gt_atTop (0 : ℝ)).mono hbound)

/-- Divergence `m*(z) → ∞` as `z → ∞` in the Gaussian `N(0, 1)` vs `N(1, 1)` model. -/
theorem tendsto_mStar_stdGaussian_atTop (M : ℕ) :
    ∃ Z : ℝ, 0 < Z ∧
      ∀ z ≥ Z, M < mStar stdGaussianMeasure unitMeanGaussianMeasure z := by
  let M' : ℕ := max M 2
  have hMM' : M ≤ M' := le_max_left M 2
  have hM'2 : 2 ≤ M' := le_max_right M 2
  have hM'r : (2 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM'2
  let δ : ℝ := 1 / (4 * (M' : ℝ))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδhi : δ ≤ 1 / 8 := by
    dsimp only [δ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2δ_pos : 0 < 2 - δ := by linarith
  have hgap : (1 - 1 / (M' : ℝ)) / (2 - δ) < 1 / (2 + δ) := by
    rw [div_lt_div_iff₀ h2δ_pos (by linarith)]
    have hM'pos : (0 : ℝ) < (M' : ℝ) := by linarith
    have hcalc : (1 - 1 / (M' : ℝ)) * (2 + δ) = 2 + δ - 2 / (M' : ℝ) - δ / (M' : ℝ) := by ring
    have hδM : 2 * δ = 1 / (2 * (M' : ℝ)) := by dsimp only [δ]; field_simp [hM'pos.ne']; ring
    have hlt1 : 1 / (2 * (M' : ℝ)) < 2 / (M' : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hM'pos]; nlinarith
    have hpos2 : 0 < δ / (M' : ℝ) := div_pos hδ hM'pos
    linarith
  let mid : ℝ := ((1 - 1 / (M' : ℝ)) / (2 - δ) + 1 / (2 + δ)) / 2
  have hmid_lo : (1 - 1 / (M' : ℝ)) / (2 - δ) < mid := by dsimp only [mid]; linarith
  have hmid_hi : mid < 1 / (2 + δ) := by dsimp only [mid]; linarith
  let upperExpr : ℝ → ℝ := fun lam ↦
    (1 - 1 / (M' : ℝ)) * (lam / ((2 - δ) * lam - 1)) + lam ^ 2 * Real.exp (-(δ ^ 2 / 16) * lam)
  let lowerExpr : ℝ → ℝ := fun lam ↦
    (1 - Real.exp (-(δ ^ 2 / 24) * lam)) * (lam / ((2 + δ) * lam + 2))
  have hinv_tend : Tendsto (fun lam : ℝ ↦ (1 : ℝ) / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hratio_lo : Tendsto (fun lam : ℝ ↦ lam / ((2 - δ) * lam - 1)) atTop (𝓝 (1 / (2 - δ))) := by
    have hden : Tendsto (fun lam : ℝ ↦ (2 - δ) - 1 / lam) atTop (𝓝 (2 - δ)) := by
      simpa only [sub_zero] using
        ((tendsto_const_nhds (x := 2 - δ)).sub hinv_tend).congr fun _ ↦ rfl
    have hinv : Tendsto (fun lam : ℝ ↦ ((2 - δ) - 1 / lam)⁻¹) atTop (𝓝 (1 / (2 - δ))) := by
      simpa only [one_div] using hden.inv₀ h2δ_pos.ne'
    have heq : ∀ᶠ lam : ℝ in atTop,
        ((2 - δ) - 1 / lam)⁻¹ = lam / ((2 - δ) * lam - 1) :=
      (eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ by field_simp [hlam.ne']
    exact hinv.congr' heq
  have hratio_hi : Tendsto (fun lam : ℝ ↦ lam / ((2 + δ) * lam + 2)) atTop (𝓝 (1 / (2 + δ))) := by
    have hden : Tendsto (fun lam : ℝ ↦ (2 + δ) + 2 * (1 / lam)) atTop (𝓝 (2 + δ)) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_const_nhds (x := 2 + δ)).add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv_tend)).congr fun _ ↦ rfl
    have hinv : Tendsto (fun lam : ℝ ↦ ((2 + δ) + 2 * (1 / lam))⁻¹) atTop (𝓝 (1 / (2 + δ))) := by
      simpa only [one_div] using hden.inv₀ (by linarith)
    have heq : ∀ᶠ lam : ℝ in atTop,
        ((2 + δ) + 2 * (1 / lam))⁻¹ = lam / ((2 + δ) * lam + 2) :=
      (eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ by field_simp [hlam.ne']
    exact hinv.congr' heq
  have hupper_tend : Tendsto upperExpr atTop (𝓝 ((1 - 1 / (M' : ℝ)) / (2 - δ))) := by
    have hmul := (tendsto_const_nhds (x := 1 - 1 / (M' : ℝ))).mul hratio_lo
    have hadd := hmul.add (tendsto_sq_mul_exp_neg_mul_zero (c := δ ^ 2 / 16) (by positivity))
    simpa only [mul_one_div, add_zero] using hadd
  have hlower_tend : Tendsto lowerExpr atTop (𝓝 (1 / (2 + δ))) := by
    have hexp_tend : Tendsto (fun lam : ℝ ↦ Real.exp (-(δ ^ 2 / 24) * lam)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_neg_atTop_atBot.comp
          (tendsto_id.const_mul_atTop (by positivity : 0 < δ ^ 2 / 24))).congr fun lam ↦ by
            simp only [Function.comp_apply, id_eq]; ring)
    have h1 : Tendsto (fun lam : ℝ ↦ 1 - Real.exp (-(δ ^ 2 / 24) * lam)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hexp_tend
    simpa only [one_mul] using h1.mul hratio_hi
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp (hupper_tend.eventually (gt_mem_nhds hmid_lo))
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.mp (hlower_tend.eventually (lt_mem_nhds hmid_hi))
  let L₀ : ℝ := max (max L₁ L₂) (max (4 * (M' : ℝ)) 3)
  refine ⟨Real.exp L₀, Real.exp_pos L₀, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z := (Real.exp_pos L₀).trans_le hz
  let lam : ℝ := Real.log z
  have hlam_ge : L₀ ≤ lam := by rw [← Real.log_exp L₀]; exact Real.log_le_log (Real.exp_pos _) hz
  have hz_exp : Real.exp lam = z := Real.exp_log hz_pos
  have hlam3 : 3 ≤ lam := ((le_max_right _ 3).trans (le_max_right _ _)).trans hlam_ge
  have hlamM' : 4 * (M' : ℝ) ≤ lam := ((le_max_left _ 3).trans (le_max_right _ _)).trans hlam_ge
  have hlam0 : 0 < lam := by linarith
  have hlamL₁ : L₁ ≤ lam := ((le_max_left _ _).trans (le_max_left _ _)).trans hlam_ge
  have hlamL₂ : L₂ ≤ lam := ((le_max_right _ _).trans (le_max_left _ _)).trans hlam_ge
  let T₀ : ℕ := Nat.floor ((2 - δ) * lam)
  have hT₀_hi : (T₀ : ℝ) ≤ (2 - δ) * lam := Nat.floor_le (mul_nonneg h2δ_pos.le hlam0.le)
  have hT₀_lo : (2 - δ) * lam - 1 < (T₀ : ℝ) := Nat.sub_one_lt_floor _
  have h2M'T : 2 * M' ≤ T₀ := by
    have h1 : (2 * M' : ℝ) ≤ (2 - δ) * lam - 1 := by nlinarith
    exact Nat.le_floor (by push_cast at h1 ⊢; linarith)
  have hM'T : M' ≤ T₀ := by omega
  have hT₀_pos : 1 ≤ T₀ := by omega
  have hupper_lt : upperExpr lam < mid := hL₁ lam hlamL₁
  have hlower_gt : mid < lowerExpr lam := hL₂ lam hlamL₂
  let N : ℕ := Nat.ceil ((2 + δ) * lam) + 1
  have hN_le : (N : ℝ) ≤ (2 + δ) * lam + 2 := by
    have hceil := Nat.ceil_lt_add_one (a := (2 + δ) * lam) (mul_nonneg (by linarith) hlam0.le)
    dsimp only [N]; push_cast; linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsup_ge : lowerExpr lam ≤
      lam * supUnlimitedRandGain stdGaussianMeasure unitMeanGaussianMeasure z 1 := by
    have h1 := supUnlimitedRandGain_stdGaussian_ge hδ hδhi hlam3
    dsimp only at h1
    rw [hz_exp] at h1
    have hexp_nonneg : 0 ≤ 1 - Real.exp (-(δ ^ 2 / 24) * lam) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg δ]))
    have hdiv_le : 1 / ((2 + δ) * lam + 2) ≤ 1 / (N : ℝ) :=
      one_div_le_one_div_of_le hN_pos hN_le
    calc lowerExpr lam
        = lam * ((1 - Real.exp (-(δ ^ 2 / 24) * lam)) * (1 / ((2 + δ) * lam + 2))) := by
          dsimp only [lowerExpr]; ring
      _ ≤ lam * ((1 - Real.exp (-(δ ^ 2 / 24) * lam)) / (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hlam0.le
          simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hdiv_le hexp_nonneg
      _ ≤ lam * supUnlimitedRandGain stdGaussianMeasure unitMeanGaussianMeasure z 1 :=
          mul_le_mul_of_nonneg_left h1 hlam0.le
  have hmStar_gt_M' : M' < mStar stdGaussianMeasure unitMeanGaussianMeasure z := by
    by_contra hle
    have hm_le : mStar stdGaussianMeasure unitMeanGaussianMeasure z ≤ M' := not_lt.mp hle
    have hm1 := one_le_mStar stdGaussianMeasure unitMeanGaussianMeasure z
    have hgain_ub := unlimitedRandGain_stdGaussian_le hδ hlam0 hm1 hm_le hM'T hT₀_pos hT₀_hi
    rw [hz_exp] at hgain_ub
    have hT₀_den_pos : 0 < (2 - δ) * lam - 1 := by nlinarith
    have hinv_T₀ : 1 / (T₀ : ℝ) ≤ 1 / ((2 - δ) * lam - 1) :=
      one_div_le_one_div_of_le hT₀_den_pos hT₀_lo.le
    have h1M' : 0 ≤ 1 - 1 / (M' : ℝ) :=
      sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    have hmul_ub : lam * unlimitedRandGain stdGaussianMeasure unitMeanGaussianMeasure z
        (mStar stdGaussianMeasure unitMeanGaussianMeasure z : ℝ) ≤ upperExpr lam := by
      calc lam * unlimitedRandGain stdGaussianMeasure unitMeanGaussianMeasure z
            (mStar stdGaussianMeasure unitMeanGaussianMeasure z : ℝ)
          ≤ lam * ((1 - 1 / (M' : ℝ)) / (T₀ : ℝ) + lam * Real.exp (-(δ ^ 2 / 16) * lam)) :=
            mul_le_mul_of_nonneg_left hgain_ub hlam0.le
        _ = (1 - 1 / (M' : ℝ)) * (lam * (1 / (T₀ : ℝ))) +
              lam ^ 2 * Real.exp (-(δ ^ 2 / 16) * lam) := by ring
        _ ≤ (1 - 1 / (M' : ℝ)) * (lam * (1 / ((2 - δ) * lam - 1))) +
              lam ^ 2 * Real.exp (-(δ ^ 2 / 16) * lam) := by
            gcongr
        _ = upperExpr lam := by dsimp only [upperExpr]; ring
    rw [unlimitedRandGain_mStar_eq_supUnlimitedRandGain
      unitMeanGaussianMeasure_ac_stdGaussianMeasure hz_pos.le] at hmul_ub
    linarith
  exact lt_of_le_of_lt hMM' hmStar_gt_M'

/-- Existence of arbitrarily large observations where `stepLR stdGaussianMeasure
unitMeanGaussianMeasure` equals `Real.exp (y - 1 / 2)`. -/
theorem exists_gt_and_stepLR_stdGaussian_eq (B : ℝ) :
    ∃ y > B, stepLR stdGaussianMeasure unitMeanGaussianMeasure y = Real.exp (y - 1 / 2) := by
  have hae := stepLR_stdGaussian_ae_volume
  by_contra hnone
  push Not at hnone
  have hsub : Set.Ioi B ⊆ {y : ℝ |
      stepLR stdGaussianMeasure unitMeanGaussianMeasure y ≠ Real.exp (y - 1 / 2)} :=
    fun y hy ↦ hnone y hy
  have hzero : volume (Set.Ioi B) = 0 := measure_mono_null hsub (ae_iff.mp hae)
  rw [Real.volume_Ioi] at hzero
  exact ENNReal.top_ne_zero hzero

end GaussianMStarDivergence

/-! ### 4. Counterexamples to Universal Equalization for `optStoppingPolicy` -/

section OptStoppingPolicyCounterexample

private lemma exists_nextGaussianObs (M : ℕ) {z : ℝ} (hz : 0 < z) :
    ∃ y : ℝ,
      stepLR stdGaussianMeasure unitMeanGaussianMeasure y = Real.exp (y - 1 / 2) ∧
        M < mStar stdGaussianMeasure unitMeanGaussianMeasure
          (z * stepLR stdGaussianMeasure unitMeanGaussianMeasure y) := by
  obtain ⟨Z, hZpos, hZ⟩ := tendsto_mStar_stdGaussian_atTop M
  obtain ⟨y, hyB, hyeq⟩ :=
    exists_gt_and_stepLR_stdGaussian_eq (Real.log (Z / z) + 1 / 2)
  refine ⟨y, hyeq, hZ _ ?_⟩
  rw [hyeq]
  have hexp : Z / z < Real.exp (y - 1 / 2) := by
    rw [← Real.exp_log (div_pos hZpos hz)]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hmul : Z < z * Real.exp (y - 1 / 2) := by
    calc Z = z * (Z / z) := by field_simp [hz.ne']
      _ < z * Real.exp (y - 1 / 2) := mul_lt_mul_of_pos_left hexp hz
  exact hmul.le

private noncomputable def chooseNextGaussianObs (M : ℕ) (z : ℝ) : ℝ :=
  if hz : 0 < z then Classical.choose (exists_nextGaussianObs M hz) else 0

private lemma chooseNextGaussianObs_spec {M : ℕ} {z : ℝ} (hz : 0 < z) :
    stepLR stdGaussianMeasure unitMeanGaussianMeasure (chooseNextGaussianObs M z) =
      Real.exp (chooseNextGaussianObs M z - 1 / 2) ∧
      M < mStar stdGaussianMeasure unitMeanGaussianMeasure
        (z * stepLR stdGaussianMeasure unitMeanGaussianMeasure (chooseNextGaussianObs M z)) := by
  simp only [chooseNextGaussianObs, hz, ↓reduceDIte]
  exact Classical.choose_spec (exists_nextGaussianObs M hz)

private noncomputable def nextObsForBudget (t : ℕ) (z c : ℝ) : ℝ :=
  chooseNextGaussianObs
    (max (Nat.ceil (max c (mStar stdGaussianMeasure unitMeanGaussianMeasure z : ℝ) - 1))
      (2 ^ (t + 3))) z

private noncomputable def fastGrowthGaussianStateTraj (z₀ c₀ : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (z₀, c₀, nextObsForBudget 0 z₀ c₀)
  | t + 1 =>
    let prev := fastGrowthGaussianStateTraj z₀ c₀ t
    let s := budgetStepState (mStar stdGaussianMeasure unitMeanGaussianMeasure)
      stdGaussianMeasure unitMeanGaussianMeasure prev.1 prev.2.1 prev.2.2
    (s.1, s.2, nextObsForBudget (t + 1) s.1 s.2)

private lemma fastGrowthGaussianStateTraj_snd_snd (z₀ c₀ : ℝ) (t : ℕ) :
    (fastGrowthGaussianStateTraj z₀ c₀ t).2.2 =
      nextObsForBudget t (fastGrowthGaussianStateTraj z₀ c₀ t).1
        (fastGrowthGaussianStateTraj z₀ c₀ t).2.1 := by
  cases t <;> rfl

private lemma fastGrowthGaussianStateTraj_pos {z₀ c₀ : ℝ} (hz₀ : 0 < z₀) (t : ℕ) :
    0 < (fastGrowthGaussianStateTraj z₀ c₀ t).1 := by
  induction t with
  | zero => exact hz₀
  | succ t ih =>
    dsimp only [fastGrowthGaussianStateTraj]
    rw [budgetStepState_apply, fastGrowthGaussianStateTraj_snd_snd]
    dsimp only [nextObsForBudget]
    have hspec := chooseNextGaussianObs_spec
      (M := max (Nat.ceil (max (fastGrowthGaussianStateTraj z₀ c₀ t).2.1
        (mStar stdGaussianMeasure unitMeanGaussianMeasure
          (fastGrowthGaussianStateTraj z₀ c₀ t).1 : ℝ) - 1)) (2 ^ (t + 3))) ih
    rw [hspec.1]
    exact mul_pos ih (Real.exp_pos _)

private lemma budgetState_fastGrowthGaussian_eq (z₀ c₀ : ℝ) (t : ℕ) :
    let x : ℕ → ℝ := fun k ↦ (fastGrowthGaussianStateTraj z₀ c₀ k).2.2
    budgetState stdGaussianMeasure unitMeanGaussianMeasure
      (mStar stdGaussianMeasure unitMeanGaussianMeasure) z₀ c₀ t (seqPrefix t x) =
      ((fastGrowthGaussianStateTraj z₀ c₀ t).1, (fastGrowthGaussianStateTraj z₀ c₀ t).2.1) := by
  intro x
  induction t with
  | zero => simp [budgetState_zero, fastGrowthGaussianStateTraj]
  | succ t ih =>
    have hpre : Fin.init (seqPrefix (t + 1) x) = seqPrefix t x := by
      ext i; simp [Fin.init_def, seqPrefix_apply]
    rw [budgetState_succ, hpre, ih, seqPrefix_apply]
    rfl

private lemma fastGrowthGaussianStateTraj_succ_bound (z₀ c₀ : ℝ) (hz₀ : 0 < z₀) (t : ℕ) :
    let x : ℕ → ℝ := fun k ↦ (fastGrowthGaussianStateTraj z₀ c₀ k).2.2
    let s := budgetState stdGaussianMeasure unitMeanGaussianMeasure
      (mStar stdGaussianMeasure unitMeanGaussianMeasure) z₀ c₀ (t + 1) (seqPrefix (t + 1) x)
    s.2 ≤ (mStar stdGaussianMeasure unitMeanGaussianMeasure s.1 : ℝ) ∧
      2 ^ (t + 3) ≤ mStar stdGaussianMeasure unitMeanGaussianMeasure s.1 := by
  intro x s
  have hs := budgetState_fastGrowthGaussian_eq z₀ c₀ (t + 1)
  change s = _ at hs
  rw [hs]
  dsimp only [fastGrowthGaussianStateTraj]
  rw [budgetStepState_apply, fastGrowthGaussianStateTraj_snd_snd]
  dsimp only [nextObsForBudget]
  set prev := fastGrowthGaussianStateTraj z₀ c₀ t
  set req := max (Nat.ceil (max prev.2.1 (mStar stdGaussianMeasure unitMeanGaussianMeasure
    prev.1 : ℝ) - 1)) (2 ^ (t + 3))
  have hpos : 0 < prev.1 := fastGrowthGaussianStateTraj_pos hz₀ t
  have hspec := chooseNextGaussianObs_spec (M := req) hpos
  have hm_gt := hspec.2
  have hceil : max prev.2.1 (mStar stdGaussianMeasure unitMeanGaussianMeasure prev.1 : ℝ) - 1 ≤
      (mStar stdGaussianMeasure unitMeanGaussianMeasure
        (prev.1 * stepLR stdGaussianMeasure unitMeanGaussianMeasure
          (chooseNextGaussianObs req prev.1)) : ℝ) := by
    have h1 : Nat.ceil (max prev.2.1 (mStar stdGaussianMeasure unitMeanGaussianMeasure
        prev.1 : ℝ) - 1) ≤
        mStar stdGaussianMeasure unitMeanGaussianMeasure
          (prev.1 * stepLR stdGaussianMeasure unitMeanGaussianMeasure
            (chooseNextGaussianObs req prev.1)) :=
      (le_max_left _ _).trans hm_gt.le
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  exact ⟨hceil, (le_max_right _ _).trans hm_gt.le⟩

private lemma sum_neg_two_pow_sub_two_Ico (t₀ N : ℕ) (hN : t₀ ≤ N) :
    ∑ t ∈ Finset.Ico t₀ N, (2 : ℝ) ^ (-(t + 2 : ℤ)) ≤ (2 : ℝ) ^ (-(t₀ + 1 : ℤ)) := by
  induction N, hN using Nat.le_induction with
  | base => rw [Finset.Ico_self, Finset.sum_empty]; positivity
  | @succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN]
    have hrem : ∑ t ∈ Finset.Ico t₀ N, (2 : ℝ) ^ (-(t + 2 : ℤ)) =
        (2 : ℝ) ^ (-(t₀ + 1 : ℤ)) - (2 : ℝ) ^ (-(N + 1 : ℤ)) := by
      clear ih
      induction N, hN using Nat.le_induction with
      | base => simp
      | @succ k hk ihk =>
        rw [Finset.sum_Ico_succ_top hk, ihk]
        have hpow : (2 : ℝ) ^ (-(k + 1 : ℤ)) = 2 * (2 : ℝ) ^ (-(k + 2 : ℤ)) := by
          have hz : (-(k + 1 : ℤ)) = 1 + (-(k + 2 : ℤ)) := by omega
          rw [hz, zpow_add₀ (by norm_num), zpow_one]
        have hcast : (-((k + 1 : ℕ) + 1 : ℤ)) = (-(k + 2 : ℤ)) := by omega
        rw [hcast]; linarith
    rw [hrem]
    have hpow : (2 : ℝ) ^ (-(N + 1 : ℤ)) = 2 * (2 : ℝ) ^ (-(N + 2 : ℤ)) := by
      have hz : (-(N + 1 : ℤ)) = 1 + (-(N + 2 : ℤ)) := by omega
      rw [hz, zpow_add₀ (by norm_num), zpow_one]
    have hpos : 0 ≤ (2 : ℝ) ^ (-(N + 2 : ℤ)) := by positivity
    linarith

/-- Counterexample refuting Section 5 (`manuscript.tex:414`) universal equalization of
`optStoppingPolicy` (`ψ*`) in the Gaussian `N(0, 1)` vs `N(1, 1)` model at `z₀ = 1`, `c₀ = 2`. -/
theorem exists_optStoppingPolicy_condExpectedSampleSize_lt_two :
    ∃ x : ℕ → ℝ,
      condExpectedSampleSize
          (optStoppingPolicy stdGaussianMeasure unitMeanGaussianMeasure
            unitMeanGaussianMeasure_ac_stdGaussianMeasure 1 2 (by norm_num)) x ≤
          ENNReal.ofReal (5 / 4) ∧
        condExpectedSampleSize
          (optStoppingPolicy stdGaussianMeasure unitMeanGaussianMeasure
            unitMeanGaussianMeasure_ac_stdGaussianMeasure 1 2 (by norm_num)) x <
          ENNReal.ofReal 2 := by
  let P₀ := stdGaussianMeasure
  let P₁ := unitMeanGaussianMeasure
  let hP := unitMeanGaussianMeasure_ac_stdGaussianMeasure
  let x : ℕ → ℝ := fun k ↦ (fastGrowthGaussianStateTraj 1 2 k).2.2
  let ψ := optStoppingPolicy P₀ P₁ hP 1 2 (by norm_num)
  let a : ℕ → ℝ := fun t ↦ (2 : ℝ) ^ (-(t + 2 : ℤ))
  have ha : ∀ t, 1 ≤ t → a t ∈ Set.Icc (0 : ℝ) 1 := fun t _ ↦
    ⟨by positivity, zpow_le_one_of_nonpos₀ (by norm_num) (by omega)⟩
  have hcb : ∀ t, 1 ≤ t →
      (budgetState P₀ P₁ (mStar P₀ P₁) 1 2 t (seqPrefix t x)).2 ≤
        (mStar P₀ P₁ (budgetState P₀ P₁ (mStar P₀ P₁) 1 2 t (seqPrefix t x)).1 : ℝ) := by
    intro t ht
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    exact (fastGrowthGaussianStateTraj_succ_bound 1 2 zero_lt_one k).1
  have hm_ge : ∀ t, 1 ≤ t →
      1 / (mStar P₀ P₁ (budgetState P₀ P₁ (mStar P₀ P₁) 1 2 t (seqPrefix t x)).1 : ℝ) ≤
        a t := by
    intro t ht
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    have hpow := (fastGrowthGaussianStateTraj_succ_bound 1 2 zero_lt_one k).2
    have hpow_r : (2 : ℝ) ^ (k + 3) ≤
        (mStar P₀ P₁ (budgetState P₀ P₁ (mStar P₀ P₁) 1 2 (k + 1)
          (seqPrefix (k + 1) x)).1 : ℝ) := by
      exact_mod_cast hpow
    dsimp only [a]
    rw [show -((k + 1 : ℕ) + 2 : ℤ) = -((k + 3 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hpow_r
  have hL : ∀ N, 1 ≤ N →
      (3 / 4 : ℝ) ≤ survivalProb ψ N x *
        (budgetState P₀ P₁ (mStar P₀ P₁) 1 2 N (seqPrefix N x)).2 := by
    intro N hN
    have hrem := survivalProb_mul_budget_ge_of_le (P₀ := P₀) (P₁ := P₁) (measurable_mStar hP)
      (one_le_mStar P₀ P₁) (by norm_num : (0 : ℝ) ≤ 2) x 1 a ha hcb hm_ge hN
    have h1_eq : survivalProb ψ 1 x +
        survivalProb ψ 1 x * (budgetState P₀ P₁ (mStar P₀ P₁) 1 2 1 (seqPrefix 1 x)).2 =
        survivalProb ψ 0 x * (budgetState P₀ P₁ (mStar P₀ P₁) 1 2 0 (seqPrefix 0 x)).2 := by
      dsimp only [ψ]
      rw [optStoppingPolicy_def]
      exact survivalProb_succ_mul_budget_add_eq (P₀ := P₀) (P₁ := P₁) (measurable_mStar hP)
        (one_le_mStar P₀ P₁) 1 2 (by norm_num) 0 x
    have h0_eq : survivalProb ψ 0 x *
        (budgetState P₀ P₁ (mStar P₀ P₁) 1 2 0 (seqPrefix 0 x)).2 = 2 := by
      simp [survivalProb_zero, budgetState_zero]
    have h1_ge : (1 : ℝ) ≤ survivalProb ψ 1 x *
        (budgetState P₀ P₁ (mStar P₀ P₁) 1 2 1 (seqPrefix 1 x)).2 := by
      linarith [survivalProb_le_one ψ 1 x]
    have hsum_le : ∑ t ∈ Finset.Ico 1 N, a t ≤ 1 / 4 := by
      refine (sum_neg_two_pow_sub_two_Ico 1 N hN).trans_eq ?_
      norm_num
    have hmul : (3 / 4 : ℝ) ≤ survivalProb ψ 1 x *
        (budgetState P₀ P₁ (mStar P₀ P₁) 1 2 1 (seqPrefix 1 x)).2 *
        (1 - ∑ t ∈ Finset.Ico 1 N, a t) := by
      nlinarith
    dsimp only [ψ] at hmul ⊢
    rw [optStoppingPolicy_def] at hmul ⊢
    exact hmul.trans hrem
  have hle : condExpectedSampleSize ψ x ≤ ENNReal.ofReal (5 / 4) := by
    dsimp only [ψ] at hL ⊢
    rw [optStoppingPolicy_def] at hL ⊢
    refine (condExpectedSampleSize_budgetStoppingPolicy_le_sub (measurable_mStar hP)
      (one_le_mStar P₀ P₁) (by norm_num : (0 : ℝ) ≤ 2) x 1 hL).trans_eq ?_
    norm_num
  exact ⟨x, hle, hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))⟩

/-- Counterexample refuting Section 5 (`manuscript.tex:414`) universal equalization of
`optStoppingPolicy` (`ψ*`) even at initial budget `c₀ = 1` in the Gaussian `N(0, 1)` vs `N(1, 1)`
model (for sufficiently large initial likelihood ratio `z₀ ≥ 1`). -/
theorem exists_optStoppingPolicy_condExpectedSampleSize_lt_one :
    ∃ z₀ ≥ (1 : ℝ), ∃ x : ℕ → ℝ,
      condExpectedSampleSize
          (optStoppingPolicy stdGaussianMeasure unitMeanGaussianMeasure
            unitMeanGaussianMeasure_ac_stdGaussianMeasure z₀ 1 zero_le_one) x ≤
          ENNReal.ofReal (1 / 2) ∧
        condExpectedSampleSize
          (optStoppingPolicy stdGaussianMeasure unitMeanGaussianMeasure
            unitMeanGaussianMeasure_ac_stdGaussianMeasure z₀ 1 zero_le_one) x <
          ENNReal.ofReal 1 := by
  let P₀ := stdGaussianMeasure
  let P₁ := unitMeanGaussianMeasure
  let hP := unitMeanGaussianMeasure_ac_stdGaussianMeasure
  obtain ⟨Z, hZpos, hZ⟩ := tendsto_mStar_stdGaussian_atTop 4
  let z₀ : ℝ := max Z 1
  have hz₀_ge1 : (1 : ℝ) ≤ z₀ := le_max_right Z 1
  have hz₀_pos : 0 < z₀ := zero_lt_one.trans_le hz₀_ge1
  have hm_z₀ : 5 ≤ mStar P₀ P₁ z₀ := hZ z₀ (le_max_left Z 1)
  let x : ℕ → ℝ := fun k ↦ (fastGrowthGaussianStateTraj z₀ 1 k).2.2
  let ψ := optStoppingPolicy P₀ P₁ hP z₀ 1 zero_le_one
  let a : ℕ → ℝ := fun t ↦ (2 : ℝ) ^ (-(t + 2 : ℤ))
  have ha : ∀ t, 0 ≤ t → a t ∈ Set.Icc (0 : ℝ) 1 := fun t _ ↦
    ⟨by positivity, zpow_le_one_of_nonpos₀ (by norm_num) (by omega)⟩
  have hcb : ∀ t, 0 ≤ t →
      (budgetState P₀ P₁ (mStar P₀ P₁) z₀ 1 t (seqPrefix t x)).2 ≤
        (mStar P₀ P₁ (budgetState P₀ P₁ (mStar P₀ P₁) z₀ 1 t (seqPrefix t x)).1 : ℝ) := by
    intro t _
    cases t with
    | zero =>
      simp only [budgetState_zero]
      exact_mod_cast (show 1 ≤ 5 by norm_num).trans hm_z₀
    | succ k =>
      exact (fastGrowthGaussianStateTraj_succ_bound z₀ 1 hz₀_pos k).1
  have hm_ge : ∀ t, 0 ≤ t →
      1 / (mStar P₀ P₁ (budgetState P₀ P₁ (mStar P₀ P₁) z₀ 1 t (seqPrefix t x)).1 : ℝ) ≤
        a t := by
    intro t _
    cases t with
    | zero =>
      simp only [budgetState_zero]
      dsimp only [a]
      rw [show -((0 : ℕ) + 2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
        ← one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (by exact_mod_cast (show 4 ≤ 5 by norm_num).trans hm_z₀)
    | succ k =>
      have hpow := (fastGrowthGaussianStateTraj_succ_bound z₀ 1 hz₀_pos k).2
      have hpow_r : (2 : ℝ) ^ (k + 3) ≤
          (mStar P₀ P₁ (budgetState P₀ P₁ (mStar P₀ P₁) z₀ 1 (k + 1)
            (seqPrefix (k + 1) x)).1 : ℝ) := by
        exact_mod_cast hpow
      dsimp only [a]
      rw [show -((k + 1 : ℕ) + 2 : ℤ) = -((k + 3 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
        ← one_div]
      exact one_div_le_one_div_of_le (by positivity) hpow_r
  have hL : ∀ N, 0 ≤ N →
      (1 / 2 : ℝ) ≤ survivalProb ψ N x *
        (budgetState P₀ P₁ (mStar P₀ P₁) z₀ 1 N (seqPrefix N x)).2 := by
    intro N hN
    have hrem := survivalProb_mul_budget_ge_of_le (P₀ := P₀) (P₁ := P₁) (measurable_mStar hP)
      (one_le_mStar P₀ P₁) zero_le_one x 0 a ha hcb hm_ge hN
    have h0_eq : survivalProb ψ 0 x *
        (budgetState P₀ P₁ (mStar P₀ P₁) z₀ 1 0 (seqPrefix 0 x)).2 = 1 := by
      simp [survivalProb_zero, budgetState_zero]
    have hsum_le : ∑ t ∈ Finset.Ico 0 N, a t ≤ 1 / 2 := by
      refine (sum_neg_two_pow_sub_two_Ico 0 N hN).trans_eq ?_
      norm_num
    dsimp only [ψ] at h0_eq ⊢
    rw [optStoppingPolicy_def] at h0_eq ⊢
    rw [h0_eq, one_mul] at hrem
    linarith
  have hle : condExpectedSampleSize ψ x ≤ ENNReal.ofReal (1 / 2) := by
    dsimp only [ψ] at hL ⊢
    rw [optStoppingPolicy_def] at hL ⊢
    refine (condExpectedSampleSize_budgetStoppingPolicy_le_sub (measurable_mStar hP)
      (one_le_mStar P₀ P₁) zero_le_one x 0 hL).trans_eq ?_
    norm_num
  exact ⟨z₀, hz₀_ge1, x, hle,
    hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num))⟩

/-- Direct refutation of universal equalization for `optStoppingPolicy` in the Gaussian
`N(0, 1)` vs `N(1, 1)` model at `z₀ = 1`, `c₀ = 2`. -/
theorem not_forall_optStoppingPolicy_equalization_gaussian :
    ¬ ∀ x : ℕ → ℝ,
      condExpectedSampleSize
        (optStoppingPolicy stdGaussianMeasure unitMeanGaussianMeasure
          unitMeanGaussianMeasure_ac_stdGaussianMeasure 1 2 (by norm_num)) x =
        ENNReal.ofReal 2 := by
  intro hall
  obtain ⟨x, _, hlt⟩ := exists_optStoppingPolicy_condExpectedSampleSize_lt_two
  exact hlt.ne (hall x)

/-- Refutation of the universal equalization claim in Section 5 (`manuscript.tex:414`) across all
models satisfying the standing Section 2 assumptions. -/
theorem not_forall_optStoppingPolicy_equalization :
    ¬ ∀ (X : Type) [MeasurableSpace X] (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
        [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀),
      0 < klDiv P₀ P₁ → klDiv P₀ P₁ ≠ ⊤ →
        ∀ (z₀ c₀ : ℝ) (hc₀ : 0 ≤ c₀) (x : ℕ → X),
          condExpectedSampleSize (optStoppingPolicy P₀ P₁ hP z₀ c₀ hc₀) x =
            ENNReal.ofReal c₀ := by
  intro hall
  obtain ⟨_, _, _, hkl_pos, hkl_top⟩ := standingAssumptions_gaussian
  exact not_forall_optStoppingPolicy_equalization_gaussian
    (hall ℝ stdGaussianMeasure unitMeanGaussianMeasure
      unitMeanGaussianMeasure_ac_stdGaussianMeasure hkl_pos hkl_top 1 2 (by norm_num))

end OptStoppingPolicyCounterexample

end Papers.arxiv_2605_31465
