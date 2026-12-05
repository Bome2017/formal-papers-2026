module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-En Tsai, Ilyas Fatkhullin, Liang
   Zhang, Niao He, "Lower Bounds for Anytime Acceleration of Gradient Descent",
   arXiv:2607.02053, https://arxiv.org/abs/2607.02053. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02053.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Operations

import Papers.arxiv_2607_02053.AsymmetricHuber
import Papers.arxiv_2607_02053.Quadratic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Main Anytime Lower Bounds for Gradient Descent

Formalization under standard Lean axioms of Sections 1.3 and 4
(`{introduction.tex,main_results.tex}`) of arXiv:2607.02053:

1. **Record-stepsize index set (`recordStepSet`)**:
   the set $\mathcal{N} = \{n \ge 1 : \eta_n = \max_{k \in [n]} \eta_k\}$ of indices attaining
   the running maximum stepsize, together with its infinitude whenever $\eta$ is unbounded above
   (in particular whenever $Q_n(\eta) = o(n^{-1})$).
2. **Comparison of last-step Asymmetric Huber bounds**:
   for $n \ge 2$ and $\eta_n > 1$, the last-step gradient-norm lower bound
   $(\eta_n - 1)^2 / (1 + 2\eta_{1:n-1})$ strictly dominates the function-value lower bound
   $(\eta_n - 1)^2 / (1 + \eta_{1:n-1})^2$.
3. **Impossibility of $o(n^{-4/3})$ anytime function-value rate**:
   both the univariate strengthening (`not_fnRateDim_one_isLittleO_rpow_neg_four_div_three`)
   and the full impossibility result (`not_fnRate_isLittleO_rpow_neg_four_div_three`), along with
   existential and explicit ratio-limit forms.
4. **Impossibility of $o(n^{-1})$ anytime gradient-norm rate**:
   both the univariate strengthening (`not_gradRateDim_one_isLittleO_inv`) and the full
   impossibility result (`not_gradRate_isLittleO_inv`), along with `rpow`, existential, and
   explicit ratio-limit forms.
5. **Intended-domain non-vacuity witness (`const_one_schedule_nonvacuity_witness`)**:
   instantiation on the constant stepsize schedule $\eta_k = 1$, establishing positivity of
   `fnRate` and `gradRate` with explicit $\Omega(n^{-1})$ lower bounds.

## Main declarations

- **Record-stepsize set**: `recordStepSet`, `recordStepSet_def`, `mem_recordStepSet_iff`,
  `one_mem_recordStepSet`, `not_isBoundedUnder_of_limsup_ereal_eq_top`,
  `frequently_mem_recordStepSet_of_not_isBoundedUnder`,
  `infinite_recordStepSet_of_not_isBoundedUnder`,
  `infinite_recordStepSet_of_quadRate_isLittleO_inv`.
- **Last-step Asymmetric Huber comparison**: `lastStep_asymHuber_le_fnRateDim_one`,
  `lastStep_asymHuber_le_fnRate`, `lastStep_asymHuber_le_gradRateDim_one`,
  `lastStep_asymHuber_le_gradRate`, `lastStep_fn_bound_lt_grad_bound`.
- **Function-value impossibility**: `not_fnRateDim_one_isLittleO_rpow_neg_four_div_three`,
  `not_fnRate_isLittleO_rpow_neg_four_div_three`, `not_exists_posSchedule_fnRate_isLittleO`,
  `not_tendsto_fnRateDim_one_div_rpow_zero`, `not_tendsto_fnRate_div_rpow_zero`.
- **Impossibility of $o(n^{-1})$ anytime gradient-norm rate**:
  `not_gradRateDim_one_isLittleO_inv`, `not_gradRate_isLittleO_inv`,
  `not_gradRateDim_one_isLittleO_rpow_neg_one`, `not_gradRate_isLittleO_rpow_neg_one`,
  `not_exists_posSchedule_gradRate_isLittleO`, `not_tendsto_gradRateDim_one_div_inv_zero`,
  `not_tendsto_gradRate_div_inv_zero`.
- **Non-vacuity**: `const_one_schedule_nonvacuity_witness`.

## Source correspondence

Read against `introduction.tex` (Sections 1.3 and Notation) and
`main_results.tex` (Section 4):

- `main_results.tex` (lines 16--25): `lastStep_asymHuber_le_fnRate`,
  `lastStep_asymHuber_le_gradRate`, `lastStep_fn_bound_lt_grad_bound`.
- `main_results.tex` (lines 31--36): `recordStepSet`,
  `infinite_recordStepSet_of_not_isBoundedUnder`,
  `infinite_recordStepSet_of_quadRate_isLittleO_inv`.
- `\label{thm:function_value_impossibility}`,
  and univariate remark (`introduction.tex` line 117):
  `not_fnRateDim_one_isLittleO_rpow_neg_four_div_three`,
  `not_fnRate_isLittleO_rpow_neg_four_div_three`, `not_exists_posSchedule_fnRate_isLittleO`,
  `not_tendsto_fnRate_div_rpow_zero`.
- `\label{thm:gradient_norm_impossibility}`,
  and univariate remark (`introduction.tex` line 117):
  `not_gradRateDim_one_isLittleO_inv`, `not_gradRate_isLittleO_inv`,
  `not_gradRate_isLittleO_rpow_neg_one`, `not_exists_posSchedule_gradRate_isLittleO`,
  `not_tendsto_gradRate_div_inv_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped BigOperators Topology

namespace Papers.arxiv_2607_02053

/-! ### 1. Record-stepsize index set -/

section RecordSteps

/-- Set of record-stepsize indices `n ≥ 1` at which `η n` attains the running maximum
`stepMax η n`. -/
def recordStepSet (η : ℕ → ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ η n = stepMax η n}

/-- Defining formula for `recordStepSet`. -/
theorem recordStepSet_def (η : ℕ → ℝ) :
    recordStepSet η = {n : ℕ | 1 ≤ n ∧ η n = stepMax η n} := rfl

/-- Membership characterization for `recordStepSet`. -/
@[simp, grind =]
theorem mem_recordStepSet_iff {η : ℕ → ℝ} {n : ℕ} :
    n ∈ recordStepSet η ↔ 1 ≤ n ∧ η n = stepMax η n := Iff.rfl

/-- Index `1` always belongs to `recordStepSet η`. -/
theorem one_mem_recordStepSet (η : ℕ → ℝ) : 1 ∈ recordStepSet η := by
  rw [mem_recordStepSet_iff]
  refine ⟨le_rfl, le_antisymm (le_stepMax (Finset.mem_Icc.2 ⟨le_rfl, le_rfl⟩)) ?_⟩
  exact (stepMax_le_iff η le_rfl (η 1)).2 fun k hk ↦ by
    have hk1 : k = 1 := by
      have := Finset.mem_Icc.1 hk
      omega
    subst hk1; rfl

/-- If the extended-real limit superior of `η` at `Filter.atTop` is `⊤`, then `η` is not
bounded above at `Filter.atTop`. -/
theorem not_isBoundedUnder_of_limsup_ereal_eq_top {η : ℕ → ℝ}
    (hlim : Filter.limsup (fun n : ℕ ↦ (η n : EReal)) Filter.atTop = ⊤) :
    ¬ Filter.IsBoundedUnder (· ≤ ·) Filter.atTop η := by
  rintro ⟨M, hM⟩
  rw [Filter.eventually_map] at hM
  have hle : Filter.limsup (fun n : ℕ ↦ (η n : EReal)) Filter.atTop ≤ (M : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault)
      (hM.mono fun _ hn ↦ EReal.coe_le_coe_iff.2 hn)
  rw [hlim] at hle
  simp at hle

/-- If `η` is not bounded above at `Filter.atTop`, then indices in `recordStepSet η` occur
frequently along `Filter.atTop`. -/
theorem frequently_mem_recordStepSet_of_not_isBoundedUnder {η : ℕ → ℝ}
    (hunb : ¬ Filter.IsBoundedUnder (· ≤ ·) Filter.atTop η) :
    ∃ᶠ n : ℕ in Filter.atTop, n ∈ recordStepSet η := by
  rw [Filter.frequently_atTop]
  intro N₀
  let M₀ : ℕ := max 1 N₀
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left 1 N₀
  have hM₀_geN : N₀ ≤ M₀ := le_max_right 1 N₀
  have hex : ∃ m : ℕ, M₀ + 1 ≤ m ∧ stepMax η M₀ < η m := by
    by_contra! hle
    exact hunb ⟨stepMax η M₀, Filter.eventually_map.2 (Filter.eventually_atTop.2 ⟨M₀ + 1, hle⟩)⟩
  obtain ⟨m, hm_ge, hm_gt⟩ := hex
  have hm1 : 1 ≤ m := by omega
  obtain ⟨n, hn_mem, hn_eq⟩ := exists_eq_stepMax η hm1
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn_mem).1
  have hnm : n ≤ m := (Finset.mem_Icc.1 hn_mem).2
  have hn_rec : n ∈ recordStepSet η := by
    rw [mem_recordStepSet_iff]
    refine ⟨hn1, le_antisymm (le_stepMax (Finset.mem_Icc.2 ⟨hn1, le_rfl⟩)) ?_⟩
    exact (stepMax_mono η hn1 hnm).trans hn_eq.symm.le
  have hm_le_n : η m ≤ η n := (le_stepMax (Finset.mem_Icc.2 ⟨hm1, le_rfl⟩)).trans hn_eq.symm.le
  have hlt : stepMax η M₀ < η n := hm_gt.trans_le hm_le_n
  have hn_gt_M₀ : M₀ < n := by
    by_contra! hn_le
    have := le_stepMax (η := η) (Finset.mem_Icc.2 ⟨hn1, hn_le⟩)
    linarith
  exact ⟨n, by omega, hn_rec⟩

/-- If `η` is not bounded above at `Filter.atTop`, then `recordStepSet η` is infinite. -/
theorem infinite_recordStepSet_of_not_isBoundedUnder {η : ℕ → ℝ}
    (hunb : ¬ Filter.IsBoundedUnder (· ≤ ·) Filter.atTop η) :
    (recordStepSet η).Infinite := by
  intro hfin
  obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
  obtain ⟨n, hn_ge, hn_rec⟩ :=
    Filter.frequently_atTop.1 (frequently_mem_recordStepSet_of_not_isBoundedUnder hunb) (N₀ + 1)
  have hle : n ≤ N₀ := hN₀ hn_rec
  omega

/-- If `η` is a positive stepsize schedule with `quadRate η n = o(n⁻¹)`, then
`recordStepSet η` is infinite. -/
theorem infinite_recordStepSet_of_quadRate_isLittleO_inv {η : ℕ → ℝ} (hη : IsPosSchedule η)
    (ho : (fun n : ℕ ↦ quadRate η n) =o[Filter.atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹))) :
    (recordStepSet η).Infinite :=
  infinite_recordStepSet_of_not_isBoundedUnder
    (not_isBoundedUnder_of_quadRate_isLittleO_inv hη ho)

end RecordSteps

/-! ### 2. Comparison of last-step Asymmetric Huber bounds -/

section LastStepComparison

/-- Last-step Asymmetric Huber lower bound on `fnRateDim 1`: for `n ≥ 1` with `1 < η n`,
`(η n - 1) ^ 2 / (1 + stepSum η 1 (n - 1)) ^ 2 ≤ fnRateDim 1 η n`. -/
theorem lastStep_asymHuber_le_fnRateDim_one {η : ℕ → ℝ} (hη : IsPosSchedule η) {n : ℕ}
    (hn : 1 ≤ n) (hηn : 1 < η n) :
    (η n - 1) ^ 2 / (1 + stepSum η 1 (n - 1)) ^ 2 ≤ fnRateDim 1 η n := by
  have h := asymHuber_le_fnRateDim_one hη (Finset.mem_Icc.2 ⟨hn, le_rfl⟩) hηn
  rwa [stepSum_of_gt η (Nat.lt_succ_self n), mul_zero, add_zero, mul_one] at h

/-- Last-step Asymmetric Huber lower bound on `fnRate`: for `n ≥ 1` with `1 < η n`,
`(η n - 1) ^ 2 / (1 + stepSum η 1 (n - 1)) ^ 2 ≤ fnRate η n`. -/
theorem lastStep_asymHuber_le_fnRate {η : ℕ → ℝ} (hη : IsPosSchedule η) {n : ℕ}
    (hn : 1 ≤ n) (hηn : 1 < η n) :
    (η n - 1) ^ 2 / (1 + stepSum η 1 (n - 1)) ^ 2 ≤ fnRate η n :=
  (lastStep_asymHuber_le_fnRateDim_one hη hn hηn).trans (fnRateDim_le_fnRate (le_refl 1) η n)

/-- Last-step Asymmetric Huber lower bound on `gradRateDim 1`: for `n ≥ 1` with `1 < η n`,
`(η n - 1) ^ 2 / (1 + 2 * stepSum η 1 (n - 1)) ≤ gradRateDim 1 η n`. -/
theorem lastStep_asymHuber_le_gradRateDim_one {η : ℕ → ℝ} (hη : IsPosSchedule η) {n : ℕ}
    (hn : 1 ≤ n) (hηn : 1 < η n) :
    (η n - 1) ^ 2 / (1 + 2 * stepSum η 1 (n - 1)) ≤ gradRateDim 1 η n := by
  have h := asymHuber_le_gradRateDim_one hη (Finset.mem_Icc.2 ⟨hn, le_rfl⟩) hηn
  rwa [stepSum_of_gt η (Nat.lt_succ_self n), add_zero, one_pow, mul_one] at h

/-- Last-step Asymmetric Huber lower bound on `gradRate`: for `n ≥ 1` with `1 < η n`,
`(η n - 1) ^ 2 / (1 + 2 * stepSum η 1 (n - 1)) ≤ gradRate η n`. -/
theorem lastStep_asymHuber_le_gradRate {η : ℕ → ℝ} (hη : IsPosSchedule η) {n : ℕ}
    (hn : 1 ≤ n) (hηn : 1 < η n) :
    (η n - 1) ^ 2 / (1 + 2 * stepSum η 1 (n - 1)) ≤ gradRate η n :=
  (lastStep_asymHuber_le_gradRateDim_one hη hn hηn).trans (gradRateDim_le_gradRate (le_refl 1) η n)

/-- For `n ≥ 2` and `1 < η n`, the last-step Asymmetric Huber gradient-norm lower bound
strictly exceeds the corresponding function-value lower bound. -/
theorem lastStep_fn_bound_lt_grad_bound {η : ℕ → ℝ} (hη : IsPosSchedule η) {n : ℕ}
    (hn : 2 ≤ n) (hηn : 1 < η n) :
    (η n - 1) ^ 2 / (1 + stepSum η 1 (n - 1)) ^ 2 <
      (η n - 1) ^ 2 / (1 + 2 * stepSum η 1 (n - 1)) := by
  have hS_pos : 0 < stepSum η 1 (n - 1) := stepSum_pos hη le_rfl (by omega)
  have hnum_pos : 0 < (η n - 1) ^ 2 := sq_pos_of_pos (sub_pos.2 hηn)
  have hden_pos : 0 < 1 + 2 * stepSum η 1 (n - 1) := by linarith
  have hden_lt : 1 + 2 * stepSum η 1 (n - 1) < (1 + stepSum η 1 (n - 1)) ^ 2 := by
    have hsq : 0 < stepSum η 1 (n - 1) ^ 2 := sq_pos_of_pos hS_pos
    linarith [show (1 + stepSum η 1 (n - 1)) ^ 2 =
      1 + 2 * stepSum η 1 (n - 1) + stepSum η 1 (n - 1) ^ 2 by ring]
  exact div_lt_div_of_pos_left hnum_pos hden_pos hden_lt

end LastStepComparison

/-! ### 3. Impossibility of `o(n^{-4/3})` anytime function-value rate -/

section FunctionValueImpossibility

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have h2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma fnRate_asymp_rhs_eventually_lt_one {R : ℕ → ℝ}
    (ho : R =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 3 : ℝ)))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      48 * ((2 * (n : ℝ) + Real.log (n : ℝ)) * (16 * R n) +
        4 * Real.sqrt 3 * ((n : ℝ) * (R n) ^ (3 / 4 : ℝ)) +
        3 * (Real.sqrt (R n) * Real.log (n : ℝ))) < 1 := by
  let t₁ : ℕ → ℝ := fun n ↦ (2 * (n : ℝ) + Real.log (n : ℝ)) * (16 * R n)
  let t₂ : ℕ → ℝ := fun n ↦ (n : ℝ) * (R n) ^ (3 / 4 : ℝ)
  let t₃ : ℕ → ℝ := fun n ↦ Real.sqrt (R n) * Real.log (n : ℝ)
  have ht₁_o : t₁ =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    have hnum_O : (fun n : ℕ ↦ 2 * (n : ℝ) + Real.log (n : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 3 ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1n
      have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h1n)]
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg n)]
      linarith
    have hr_o : (fun n : ℕ ↦ 16 * R n) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 3 : ℝ))) := ho.const_mul_left 16
    have hmul : t₁ =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ))) :=
      hnum_O.mul_isLittleO hr_o
    have hpow_O : (fun n : ℕ ↦ (n : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ))) =O[Filter.atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le h1n
      have heq : (n : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ)) = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
        nth_rw 1 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]
        norm_num
      have hle : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1n (by norm_num)
      rw [heq, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), norm_one, one_mul]
      exact hle
    exact hmul.trans_isBigO hpow_O
  have ht₂_o : t₂ =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    have hrpow_o : (fun n : ℕ ↦ (R n) ^ (3 / 4 : ℝ)) =o[Filter.atTop]
        (fun n : ℕ ↦ ((n : ℝ) ^ (-(4 / 3 : ℝ))) ^ (3 / 4 : ℝ)) :=
      ho.rpow (by norm_num : (0 : ℝ) < 3 / 4)
        (Filter.Eventually.of_forall fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hmul : t₂ =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) ^ (-(4 / 3 : ℝ))) ^ (3 / 4 : ℝ)) :=
      (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)) Filter.atTop).mul_isLittleO hrpow_o
    have hpow_O : (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) ^ (-(4 / 3 : ℝ))) ^ (3 / 4 : ℝ)) =O[Filter.atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le h1n
      have heq : (n : ℝ) * ((n : ℝ) ^ (-(4 / 3 : ℝ))) ^ (3 / 4 : ℝ) = 1 := by
        rw [← Real.rpow_mul hn_pos.le, show -(4 / 3 : ℝ) * (3 / 4 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one, mul_inv_cancel₀ hn_pos.ne']
      rw [heq, norm_one, one_mul]
    exact hmul.trans_isBigO hpow_O
  have ht₃_o : t₃ =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    have hsqrt_o : (fun n : ℕ ↦ Real.sqrt (R n)) =o[Filter.atTop]
        (fun n : ℕ ↦ Real.sqrt ((n : ℝ) ^ (-(4 / 3 : ℝ)))) :=
      ho.sqrt (Filter.Eventually.of_forall fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hlog_o : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (2 / 3 : ℝ)) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp_tendsto
        tendsto_natCast_atTop_atTop
    have hmul : t₃ =o[Filter.atTop]
        (fun n : ℕ ↦ Real.sqrt ((n : ℝ) ^ (-(4 / 3 : ℝ))) * (n : ℝ) ^ (2 / 3 : ℝ)) :=
      hsqrt_o.mul hlog_o
    have hpow_O : (fun n : ℕ ↦ Real.sqrt ((n : ℝ) ^ (-(4 / 3 : ℝ))) * (n : ℝ) ^ (2 / 3 : ℝ))
        =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le h1n
      have heq : Real.sqrt ((n : ℝ) ^ (-(4 / 3 : ℝ))) * (n : ℝ) ^ (2 / 3 : ℝ) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le,
          show -(4 / 3 : ℝ) * (1 / 2 : ℝ) = -(2 / 3 : ℝ) by norm_num,
          ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
      rw [heq, norm_one, one_mul]
    exact hmul.trans_isBigO hpow_O
  have hrhs_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ 48 * (t₁ n + 4 * Real.sqrt 3 * t₂ n + 3 * t₃ n))
        Filter.atTop (𝓝 0) := by
    have h1 := (Asymptotics.isLittleO_one_iff ℝ).1 ht₁_o
    have h2 := (Asymptotics.isLittleO_one_iff ℝ).1 ht₂_o
    have h3 := (Asymptotics.isLittleO_one_iff ℝ).1 ht₃_o
    simpa using ((h1.add (h2.const_mul (4 * Real.sqrt 3))).add (h3.const_mul 3)).const_mul 48
  exact hrhs_tendsto.eventually (Iio_mem_nhds zero_lt_one)

private lemma recordStep_fnRate_ineq {η : ℕ → ℝ} (hη : IsPosSchedule η) {n : ℕ}
    (hn1 : 1 ≤ n) (hη_max : η n = stepMax η n) (hR_small : fnRateDim 1 η n ≤ 1 / 8)
    (hS_ub : stepSum η 1 n ≤
      48 * ((n : ℝ) * Real.sqrt (stepMax η n) + stepMax η n * Real.log (n : ℝ) + (n : ℝ))) :
    1 ≤ 48 * ((2 * (n : ℝ) + Real.log (n : ℝ)) * (16 * fnRateDim 1 η n) +
      4 * Real.sqrt 3 * ((n : ℝ) * (fnRateDim 1 η n) ^ (3 / 4 : ℝ)) +
      3 * (Real.sqrt (fnRateDim 1 η n) * Real.log (n : ℝ))) := by
  let R : ℕ → ℝ := fun k ↦ fnRateDim 1 η k
  let S : ℝ := stepSum η 1 n
  have hR_pos_n : 0 < R n := (quadRate_pos η n).trans_le (quadRate_le_fnRateDim_one η n)
  have hS_pos_from_Q : 1 / (4 * (1 + 2 * S)) ≤ R n :=
    (one_div_four_mul_stepSum_le_quadRate hη n).trans (quadRate_le_fnRateDim_one η n)
  have hS_nn : 0 ≤ S := stepSum_nonneg hη le_rfl n
  have h12S_pos : 0 < 1 + 2 * S := by linarith
  have h12S_ge : 1 / (4 * R n) ≤ 1 + 2 * S := by
    rw [div_le_iff₀ (by positivity)] at hS_pos_from_Q ⊢
    linarith
  have hinv8 : 1 ≤ 1 / (8 * R n) := by
    rw [one_le_div (by positivity)]
    linarith
  have h2S_ge : 1 / (8 * R n) ≤ 2 * S := by
    have hdiff : 1 / (4 * R n) = 1 / (8 * R n) + 1 / (8 * R n) := by ring
    linarith
  have heq16 : 1 / (8 * R n) = 2 * (1 / (16 * R n)) := by ring
  have hS_ge : 1 / (16 * R n) ≤ S := by linarith
  have hS_ge_half : 1 / 2 ≤ S := by linarith
  have hS_pos : 0 < S := by linarith
  have h1S_le : 1 + S ≤ 3 * S := by linarith
  have hηn_le : η n ≤ 1 + (1 + stepSum η 1 (n - 1)) * Real.sqrt (R n) :=
    step_le_one_add_mul_sqrt_fnRateDim_one hη hn1
  have hS_prev_le : stepSum η 1 (n - 1) ≤ S := stepSum_mono_right hη le_rfl (Nat.sub_le n 1)
  have hηn_le' : η n ≤ 1 + 3 * S * Real.sqrt (R n) := by
    have hmul : (1 + stepSum η 1 (n - 1)) * Real.sqrt (R n) ≤ 3 * S * Real.sqrt (R n) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    linarith
  have hsqrt_η : Real.sqrt (η n) ≤ 1 + Real.sqrt 3 * Real.sqrt S * (R n) ^ (1 / 4 : ℝ) := by
    have h1 : Real.sqrt (η n) ≤ Real.sqrt (1 + 3 * S * Real.sqrt (R n)) := Real.sqrt_le_sqrt hηn_le'
    have h2 : Real.sqrt (1 + 3 * S * Real.sqrt (R n)) ≤
        Real.sqrt 1 + Real.sqrt (3 * S * Real.sqrt (R n)) :=
      sqrt_add_le_sqrt_add_sqrt zero_le_one (by positivity)
    have h3 : Real.sqrt (3 * S * Real.sqrt (R n)) =
        Real.sqrt 3 * Real.sqrt S * (R n) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      congr 1
      rw [Real.sqrt_eq_rpow (Real.sqrt (R n)), Real.sqrt_eq_rpow (R n),
        ← Real.rpow_mul hR_pos_n.le]
      norm_num
    rw [Real.sqrt_one, h3] at h2
    exact h1.trans h2
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hη_log : η n * Real.log (n : ℝ) ≤
      Real.log (n : ℝ) + 3 * S * Real.sqrt (R n) * Real.log (n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hηn_le' hlog_nn
    linarith
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hS_ub' : S ≤ 48 * ((2 * (n : ℝ) + Real.log (n : ℝ)) +
      Real.sqrt 3 * (n : ℝ) * Real.sqrt S * (R n) ^ (1 / 4 : ℝ) +
      3 * S * Real.sqrt (R n) * Real.log (n : ℝ)) := by
    rw [← hη_max] at hS_ub
    have hn_sqrt : (n : ℝ) * Real.sqrt (η n) ≤
        (n : ℝ) + Real.sqrt 3 * (n : ℝ) * Real.sqrt S * (R n) ^ (1 / 4 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsqrt_η hn_nn
      linarith
    linarith
  have hinvS_le : S⁻¹ ≤ 16 * R n := by
    rw [inv_le_iff_one_le_mul₀ hS_pos]
    have hmul := mul_le_mul_of_nonneg_right hS_ge (by positivity : 0 ≤ 16 * R n)
    have hid : 1 / (16 * R n) * (16 * R n) = 1 := by field_simp
    linarith
  have hinv_sqrtS : (Real.sqrt S)⁻¹ ≤ 4 * Real.sqrt (R n) := by
    have hsq : ((Real.sqrt S)⁻¹) ^ 2 ≤ (4 * Real.sqrt (R n)) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt hS_pos.le, mul_pow, Real.sq_sqrt hR_pos_n.le]
      linarith
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hle
  have hmul := mul_le_mul_of_nonneg_right hS_ub' (inv_nonneg.2 hS_pos.le)
  rw [mul_inv_cancel₀ hS_pos.ne'] at hmul
  have hterm1 : (2 * (n : ℝ) + Real.log (n : ℝ)) * S⁻¹ ≤
      (2 * (n : ℝ) + Real.log (n : ℝ)) * (16 * R n) :=
    mul_le_mul_of_nonneg_left hinvS_le (by positivity)
  have hterm2 : Real.sqrt 3 * (n : ℝ) * Real.sqrt S * (R n) ^ (1 / 4 : ℝ) * S⁻¹ ≤
      4 * Real.sqrt 3 * ((n : ℝ) * (R n) ^ (3 / 4 : ℝ)) := by
    have hsqrt_id : Real.sqrt S * S⁻¹ = (Real.sqrt S)⁻¹ := by
      have hs_ne : Real.sqrt S ≠ 0 := (Real.sqrt_pos.2 hS_pos).ne'
      field_simp
      rw [Real.sq_sqrt hS_pos.le]
    have hr_id : (R n) ^ (1 / 4 : ℝ) * Real.sqrt (R n) = (R n) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hR_pos_n]
      norm_num
    have hmul2 : (Real.sqrt S)⁻¹ * (R n) ^ (1 / 4 : ℝ) ≤ 4 * (R n) ^ (3 / 4 : ℝ) := by
      calc (Real.sqrt S)⁻¹ * (R n) ^ (1 / 4 : ℝ)
          ≤ 4 * Real.sqrt (R n) * (R n) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hinv_sqrtS (Real.rpow_nonneg hR_pos_n.le _)
        _ = 4 * ((R n) ^ (1 / 4 : ℝ) * Real.sqrt (R n)) := by ring
        _ = 4 * (R n) ^ (3 / 4 : ℝ) := by rw [hr_id]
    have hmul3 := mul_le_mul_of_nonneg_left hmul2
      (by positivity : 0 ≤ Real.sqrt 3 * (n : ℝ))
    calc Real.sqrt 3 * (n : ℝ) * Real.sqrt S * (R n) ^ (1 / 4 : ℝ) * S⁻¹
        = Real.sqrt 3 * (n : ℝ) * ((Real.sqrt S * S⁻¹) * (R n) ^ (1 / 4 : ℝ)) := by ring
      _ = Real.sqrt 3 * (n : ℝ) * ((Real.sqrt S)⁻¹ * (R n) ^ (1 / 4 : ℝ)) := by rw [hsqrt_id]
      _ ≤ Real.sqrt 3 * (n : ℝ) * (4 * (R n) ^ (3 / 4 : ℝ)) := hmul3
      _ = 4 * Real.sqrt 3 * ((n : ℝ) * (R n) ^ (3 / 4 : ℝ)) := by ring
  have hterm3 : 3 * S * Real.sqrt (R n) * Real.log (n : ℝ) * S⁻¹ =
      3 * (Real.sqrt (R n) * Real.log (n : ℝ)) := by
    field_simp [hS_pos.ne']
  linarith

/-- Univariate strengthening of the function-value impossibility theorem: no positive stepsize
schedule `η` achieves `fnRateDim 1 η n = o(n ^ (-4 / 3))`. -/
theorem not_fnRateDim_one_isLittleO_rpow_neg_four_div_three {η : ℕ → ℝ}
    (hη : IsPosSchedule η) :
    ¬ ((fun n : ℕ ↦ fnRateDim 1 η n) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 3 : ℝ)))) := by
  intro ho
  let R : ℕ → ℝ := fun n ↦ fnRateDim 1 η n
  have hR_pos : ∀ n : ℕ, 0 < R n := fun n ↦
    (quadRate_pos η n).trans_le (quadRate_le_fnRateDim_one η n)
  have hrpow_O_inv :
      (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 3 : ℝ))) =O[Filter.atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle : (n : ℝ) ^ (-(4 / 3 : ℝ)) ≤ (n : ℝ)⁻¹ := by
      calc (n : ℝ) ^ (-(4 / 3 : ℝ))
          ≤ (n : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1n (by norm_num)
        _ = (n : ℝ)⁻¹ := Real.rpow_neg_one (n : ℝ)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)), one_mul]
    exact hle
  have hinv_O_one : (fun n : ℕ ↦ ((n : ℝ)⁻¹)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)), norm_one, one_mul]
    exact inv_le_one_of_one_le₀ h1n
  have hR_o_inv : R =o[Filter.atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹)) := ho.trans_isBigO hrpow_O_inv
  have hR_o_one : R =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := hR_o_inv.trans_isBigO hinv_O_one
  have hQ_O_R : (fun n : ℕ ↦ quadRate η n) =O[Filter.atTop] R := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards with n
    rw [Real.norm_of_nonneg (quadRate_pos η n).le, Real.norm_of_nonneg (hR_pos n).le, one_mul]
    exact quadRate_le_fnRateDim_one η n
  have hQ_o_inv : (fun n : ℕ ↦ quadRate η n) =o[Filter.atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹)) :=
    hQ_O_R.trans_isLittleO hR_o_inv
  have hQ_O_one : (fun n : ℕ ↦ quadRate η n) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    (hQ_O_R.trans_isLittleO hR_o_one).isBigO
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop, n ∈ recordStepSet η :=
    frequently_mem_recordStepSet_of_not_isBoundedUnder
      (not_isBoundedUnder_of_quadRate_isLittleO_inv hη hQ_o_inv)
  have hR_tendsto : Filter.Tendsto R Filter.atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).1 hR_o_one
  have hev_R_small : ∀ᶠ n : ℕ in Filter.atTop, R n ≤ 1 / 8 :=
    hR_tendsto.eventually (Iic_mem_nhds (by norm_num))
  have hev_S_ub : ∀ᶠ n : ℕ in Filter.atTop,
      stepSum η 1 n ≤
        48 * ((n : ℝ) * Real.sqrt (stepMax η n) + stepMax η n * Real.log (n : ℝ) + (n : ℝ)) :=
    stepSum_eventually_le_universal_of_quadRate_isBigO hη hQ_O_one
  have hev_rhs_lt := fnRate_asymp_rhs_eventually_lt_one ho
  obtain ⟨n, hn_rec, hn1, hR_small, hS_ub, hrhs_lt⟩ :=
    (hfreq.and_eventually ((Filter.eventually_ge_atTop 1).and
      (hev_R_small.and (hev_S_ub.and hev_rhs_lt)))).exists
  have hdiv := recordStep_fnRate_ineq hη hn1 (mem_recordStepSet_iff.1 hn_rec).2 hR_small hS_ub
  linarith

/-- Function-value anytime impossibility theorem: no positive stepsize schedule `η` satisfies
`fnRate η n = o(n ^ (-4 / 3))`. -/
theorem not_fnRate_isLittleO_rpow_neg_four_div_three {η : ℕ → ℝ} (hη : IsPosSchedule η) :
    ¬ ((fun n : ℕ ↦ fnRate η n) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 3 : ℝ)))) := by
  intro ho
  apply not_fnRateDim_one_isLittleO_rpow_neg_four_div_three hη
  have hle : (fun n : ℕ ↦ fnRateDim 1 η n) =O[Filter.atTop] (fun n : ℕ ↦ fnRate η n) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards with n
    rw [Real.norm_of_nonneg (fnRateDim_nonneg 1 η n), Real.norm_of_nonneg (fnRate_nonneg η n),
      one_mul]
    exact fnRateDim_le_fnRate (le_refl 1) η n
  exact hle.trans_isLittleO ho

/-- Existential form of the function-value anytime impossibility theorem: no positive stepsize
schedule achieves an `o(n ^ (-4 / 3))` function-value rate. -/
theorem not_exists_posSchedule_fnRate_isLittleO :
    ¬ ∃ η : ℕ → ℝ, IsPosSchedule η ∧
      ((fun n : ℕ ↦ fnRate η n) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 3 : ℝ)))) := by
  rintro ⟨η, hη, ho⟩
  exact not_fnRate_isLittleO_rpow_neg_four_div_three hη ho

/-- Explicit ratio-limit form of the univariate function-value impossibility theorem. -/
theorem not_tendsto_fnRateDim_one_div_rpow_zero {η : ℕ → ℝ} (hη : IsPosSchedule η) :
    ¬ Filter.Tendsto (fun n : ℕ ↦ fnRateDim 1 η n / (n : ℝ) ^ (-(4 / 3 : ℝ)))
        Filter.atTop (𝓝 0) := by
  intro hlim
  apply not_fnRateDim_one_isLittleO_rpow_neg_four_div_three hη
  refine Asymptotics.isLittleO_of_tendsto' ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn hzero
  have hpos : (0 : ℝ) < (n : ℝ) ^ (-(4 / 3 : ℝ)) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  exact False.elim (hpos.ne' hzero)

/-- Explicit ratio-limit form of the function-value anytime impossibility theorem:
`fnRate η n / n ^ (-4 / 3)` does not tend to `0`. -/
theorem not_tendsto_fnRate_div_rpow_zero {η : ℕ → ℝ} (hη : IsPosSchedule η) :
    ¬ Filter.Tendsto (fun n : ℕ ↦ fnRate η n / (n : ℝ) ^ (-(4 / 3 : ℝ)))
        Filter.atTop (𝓝 0) := by
  intro hlim
  apply not_fnRate_isLittleO_rpow_neg_four_div_three hη
  refine Asymptotics.isLittleO_of_tendsto' ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn hzero
  have hpos : (0 : ℝ) < (n : ℝ) ^ (-(4 / 3 : ℝ)) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  exact False.elim (hpos.ne' hzero)

end FunctionValueImpossibility

/-! ### 4. Impossibility of `o(n^{-1})` anytime gradient-norm rate -/

section GradientNormImpossibility

private lemma sum_Icc_one_inv_sqrt_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 / Real.sqrt (k : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
    rw [hsplit, Finset.sum_insert hnot]
    let x : ℝ := Real.sqrt ((m + 1 : ℕ) : ℝ)
    let y : ℝ := Real.sqrt (m : ℝ)
    have hx_pos : 0 < x := Real.sqrt_pos.2 (by exact_mod_cast Nat.succ_pos m)
    have hy_nn : 0 ≤ y := Real.sqrt_nonneg _
    have hx_sq : x ^ 2 = (m : ℝ) + 1 := by
      dsimp only [x]; rw [Nat.cast_succ, Real.sq_sqrt (by positivity)]
    have hy_sq : y ^ 2 = (m : ℝ) := by
      dsimp only [y]; rw [Real.sq_sqrt (Nat.cast_nonneg m)]
    have hstep : 1 / x ≤ 2 * (x - y) := by
      rw [div_le_iff₀ hx_pos]
      have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg _
      nlinarith [hx_sq, hy_sq]
    change 1 / x + ∑ k ∈ Finset.Icc 1 m, (1 / Real.sqrt (k : ℝ)) ≤ 2 * x
    linarith

/-- Univariate strengthening of the gradient-norm impossibility theorem: no positive stepsize
schedule `η` achieves `gradRateDim 1 η n = o(n⁻¹)`. -/
theorem not_gradRateDim_one_isLittleO_inv {η : ℕ → ℝ} (hη : IsPosSchedule η) :
    ¬ ((fun n : ℕ ↦ gradRateDim 1 η n) =o[Filter.atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹))) := by
  intro ho
  let G : ℕ → ℝ := fun n ↦ gradRateDim 1 η n
  let S : ℕ → ℝ := fun n ↦ stepSum η 1 n
  have hG_pos : ∀ n : ℕ, 0 < G n := fun n ↦
    (quadRate_pos η n).trans_le (quadRate_le_gradRateDim_one η n)
  have hev_omega : ∀ A : ℝ, 0 < A → ∀ᶠ n : ℕ in Filter.atTop, A * (n : ℝ) ≤ S n := by
    intro A hA
    let c : ℝ := 1 / (8 * (A + 1))
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    have hev_G := ho.bound hc_pos
    filter_upwards [hev_G, Filter.eventually_ge_atTop 1] with n hGn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    rw [Real.norm_of_nonneg (hG_pos n).le,
      Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)] at hGn
    have hQ_le : 1 / (4 * (1 + 2 * S n)) ≤ G n :=
      (one_div_four_mul_stepSum_le_quadRate hη n).trans (quadRate_le_gradRateDim_one η n)
    have hS_nn : 0 ≤ S n := stepSum_nonneg hη le_rfl n
    have hden_pos : 0 < 4 * (1 + 2 * S n) := by linarith
    have hc_eq : c * (n : ℝ)⁻¹ = 1 / (8 * (A + 1) * (n : ℝ)) := by
      dsimp only [c]; field_simp
    have hinv_le : 1 / (4 * (1 + 2 * S n)) ≤ 1 / (8 * (A + 1) * (n : ℝ)) := by
      linarith [hQ_le, hGn, hc_eq]
    have hmul : 8 * (A + 1) * (n : ℝ) ≤ 4 * (1 + 2 * S n) := by
      rw [div_le_div_iff₀ hden_pos (by positivity), one_mul, one_mul] at hinv_le
      exact hinv_le
    linarith
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 (ho.bound zero_lt_one)
  let C₀ : ℝ := ∑ j ∈ Finset.Icc 1 N₂, Real.sqrt (G j)
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hsum_sqrt_ub : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, Real.sqrt (G k) ≤ (C₀ + 2) * Real.sqrt (n : ℝ) := by
    intro n hn1
    let s₁ : Finset ℕ := (Finset.Icc 1 n).filter (fun k ↦ k ≤ N₂)
    let s₂ : Finset ℕ := (Finset.Icc 1 n).filter (fun k ↦ N₂ < k)
    have hsplit : s₁ ∪ s₂ = Finset.Icc 1 n := by
      ext k; simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (hk | hk) <;> exact hk.1
      · intro hk; rcases le_or_gt k N₂ with h | h <;> [exact Or.inl ⟨hk, h⟩; exact Or.inr ⟨hk, h⟩]
    have hdisj : Disjoint s₁ s₂ := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [s₁, s₂, Finset.mem_filter] at hk1 hk2; omega
    have hsum_eq : ∑ k ∈ Finset.Icc 1 n, Real.sqrt (G k) =
        ∑ k ∈ s₁, Real.sqrt (G k) + ∑ k ∈ s₂, Real.sqrt (G k) := by
      rw [← hsplit, Finset.sum_union hdisj]
    have hs₁_le : ∑ k ∈ s₁, Real.sqrt (G k) ≤ C₀ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
        (fun _ _ _ ↦ Real.sqrt_nonneg _)
      simp only [s₁, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨hk.1.1, hk.2⟩
    have hs₂_le : ∑ k ∈ s₂, Real.sqrt (G k) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hpw : ∀ k ∈ s₂, Real.sqrt (G k) ≤ 1 / Real.sqrt (k : ℝ) := by
        intro k hk
        simp only [s₂, Finset.mem_filter, Finset.mem_Icc] at hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1.1
        have hGk := hN₂ k hk.2.le
        rw [Real.norm_of_nonneg (hG_pos k).le,
          Real.norm_of_nonneg (inv_nonneg.2 hk_pos.le), one_mul] at hGk
        have hsq := Real.sqrt_le_sqrt hGk
        rwa [Real.sqrt_inv, ← one_div] at hsq
      have hsub : ∑ k ∈ s₂, (1 / Real.sqrt (k : ℝ)) ≤
          ∑ k ∈ Finset.Icc 1 n, (1 / Real.sqrt (k : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ by positivity)
      exact (Finset.sum_le_sum hpw).trans (hsub.trans (sum_Icc_one_inv_sqrt_le n))
    have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
    have hC₀_le : C₀ ≤ C₀ * Real.sqrt (n : ℝ) := by nlinarith
    linarith
  let B : ℝ := 2 * Real.sqrt 3 * (C₀ + 2)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  let A : ℝ := max 2 ((B + 1) ^ 2)
  have hA_pos : 0 < A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨N, hN1, hSN_ge⟩ :=
    ((Filter.eventually_ge_atTop 1).and (hev_omega A hA_pos)).exists
  have hS_step : ∀ k ∈ Finset.Icc 1 N,
      η k ≤ 1 + Real.sqrt (1 + 2 * S N) * Real.sqrt (G k) := by
    intro k hk
    have hk_mem := Finset.mem_Icc.1 hk
    have hk_bound := step_le_one_add_sqrt_mul_sqrt_gradRateDim_one hη hk_mem.1
    have hS_mono : stepSum η 1 (k - 1) ≤ S N :=
      stepSum_mono_right hη le_rfl (by omega)
    have hsqrt_mono : Real.sqrt (1 + 2 * stepSum η 1 (k - 1)) ≤ Real.sqrt (1 + 2 * S N) :=
      Real.sqrt_le_sqrt (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hsqrt_mono (Real.sqrt_nonneg (G k))
    linarith
  have hsum_step : S N ≤ (N : ℝ) + Real.sqrt (1 + 2 * S N) *
      ∑ k ∈ Finset.Icc 1 N, Real.sqrt (G k) := by
    have hsum := Finset.sum_le_sum hS_step
    rw [← stepSum_def, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      show N + 1 - 1 = N by omega, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hsum
    exact hsum
  have h2_le_A : 2 ≤ A := le_max_left _ _
  have hB1_le_A : (B + 1) ^ 2 ≤ A := le_max_right _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have h2N_le_S : 2 * (N : ℝ) ≤ S N := (mul_le_mul_of_nonneg_right h2_le_A hN_pos.le).trans hSN_ge
  have h1_le_S : 1 ≤ S N := by
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  have hS_pos : 0 < S N := zero_lt_one.trans_le h1_le_S
  have h12S_le : 1 + 2 * S N ≤ 3 * S N := by linarith
  have hsqrt_12S : Real.sqrt (1 + 2 * S N) ≤ Real.sqrt 3 * Real.sqrt (S N) := by
    calc Real.sqrt (1 + 2 * S N) ≤ Real.sqrt (3 * S N) := Real.sqrt_le_sqrt h12S_le
      _ = Real.sqrt 3 * Real.sqrt (S N) := Real.sqrt_mul (by norm_num) (S N)
  have hSN_sub : (1 / 2 : ℝ) * S N ≤ S N - (N : ℝ) := by linarith
  have hsqrt_S_pos : 0 < Real.sqrt (S N) := Real.sqrt_pos.2 hS_pos
  have hsum_G_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, Real.sqrt (G k) :=
    Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hcomb : (1 / 2 : ℝ) * S N ≤
      (Real.sqrt 3 * Real.sqrt (S N)) * ((C₀ + 2) * Real.sqrt (N : ℝ)) := by
    have hmul1 : Real.sqrt (1 + 2 * S N) * ∑ k ∈ Finset.Icc 1 N, Real.sqrt (G k) ≤
        (Real.sqrt 3 * Real.sqrt (S N)) * ((C₀ + 2) * Real.sqrt (N : ℝ)) :=
      mul_le_mul hsqrt_12S (hsum_sqrt_ub N hN1) hsum_G_nn (by positivity)
    linarith
  have hsqrt_S_ub : Real.sqrt (S N) ≤ B * Real.sqrt (N : ℝ) := by
    have hS_eq : S N = Real.sqrt (S N) * Real.sqrt (S N) := (Real.mul_self_sqrt hS_pos.le).symm
    have hmul_cancel : Real.sqrt (S N) * Real.sqrt (S N) ≤
        Real.sqrt (S N) * (B * Real.sqrt (N : ℝ)) := by
      dsimp only [B]
      nlinarith [hS_eq, hcomb]
    exact le_of_mul_le_mul_left hmul_cancel hsqrt_S_pos
  have hsqrt_S_lb : (B + 1) * Real.sqrt (N : ℝ) ≤ Real.sqrt (S N) := by
    have hsq : ((B + 1) * Real.sqrt (N : ℝ)) ^ 2 ≤ S N := by
      rw [mul_pow, Real.sq_sqrt hN_pos.le]
      exact (mul_le_mul_of_nonneg_right hB1_le_A hN_pos.le).trans hSN_ge
    exact Real.le_sqrt_of_sq_le hsq
  have hsqrt_N_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hN_pos
  linarith

/-- Gradient-norm anytime impossibility theorem: no positive stepsize schedule `η` satisfies
`gradRate η n = o(n⁻¹)`. -/
theorem not_gradRate_isLittleO_inv {η : ℕ → ℝ} (hη : IsPosSchedule η) :
    ¬ ((fun n : ℕ ↦ gradRate η n) =o[Filter.atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹))) := by
  intro ho
  apply not_gradRateDim_one_isLittleO_inv hη
  have hle : (fun n : ℕ ↦ gradRateDim 1 η n) =O[Filter.atTop] (fun n : ℕ ↦ gradRate η n) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards with n
    rw [Real.norm_of_nonneg (gradRateDim_nonneg 1 η n), Real.norm_of_nonneg (gradRate_nonneg η n),
      one_mul]
    exact gradRateDim_le_gradRate (le_refl 1) η n
  exact hle.trans_isLittleO ho

/-- `rpow` variant of the univariate gradient-norm impossibility theorem (`n ^ (-1)`). -/
theorem not_gradRateDim_one_isLittleO_rpow_neg_one {η : ℕ → ℝ} (hη : IsPosSchedule η) :
    ¬ ((fun n : ℕ ↦ gradRateDim 1 η n) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ))) := by
  intro ho
  apply not_gradRateDim_one_isLittleO_inv hη
  refine ho.congr_right fun n ↦ Real.rpow_neg_one (n : ℝ)

/-- `rpow` variant of the gradient-norm anytime impossibility theorem (`n ^ (-1)`). -/
theorem not_gradRate_isLittleO_rpow_neg_one {η : ℕ → ℝ} (hη : IsPosSchedule η) :
    ¬ ((fun n : ℕ ↦ gradRate η n) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ))) := by
  intro ho
  apply not_gradRate_isLittleO_inv hη
  refine ho.congr_right fun n ↦ Real.rpow_neg_one (n : ℝ)

/-- Existential form of the gradient-norm anytime impossibility theorem: no positive stepsize
schedule achieves an `o(n⁻¹)` gradient-norm rate. -/
theorem not_exists_posSchedule_gradRate_isLittleO :
    ¬ ∃ η : ℕ → ℝ, IsPosSchedule η ∧
      ((fun n : ℕ ↦ gradRate η n) =o[Filter.atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹))) := by
  rintro ⟨η, hη, ho⟩
  exact not_gradRate_isLittleO_inv hη ho

/-- Explicit ratio-limit form of the univariate gradient-norm impossibility theorem. -/
theorem not_tendsto_gradRateDim_one_div_inv_zero {η : ℕ → ℝ} (hη : IsPosSchedule η) :
    ¬ Filter.Tendsto (fun n : ℕ ↦ gradRateDim 1 η n / ((n : ℝ)⁻¹)) Filter.atTop (𝓝 0) := by
  intro hlim
  apply not_gradRateDim_one_isLittleO_inv hη
  refine Asymptotics.isLittleO_of_tendsto' ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn hzero
  have hpos : (0 : ℝ) < ((n : ℝ)⁻¹) := inv_pos.2 (by exact_mod_cast hn)
  exact False.elim (hpos.ne' hzero)

/-- Explicit ratio-limit form of the gradient-norm anytime impossibility theorem:
`gradRate η n / n⁻¹` does not tend to `0`. -/
theorem not_tendsto_gradRate_div_inv_zero {η : ℕ → ℝ} (hη : IsPosSchedule η) :
    ¬ Filter.Tendsto (fun n : ℕ ↦ gradRate η n / ((n : ℝ)⁻¹)) Filter.atTop (𝓝 0) := by
  intro hlim
  apply not_gradRate_isLittleO_inv hη
  refine Asymptotics.isLittleO_of_tendsto' ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn hzero
  have hpos : (0 : ℝ) < ((n : ℝ)⁻¹) := inv_pos.2 (by exact_mod_cast hn)
  exact False.elim (hpos.ne' hzero)

end GradientNormImpossibility

/-! ### 5. Intended-domain non-vacuity witness -/

section NonVacuity

/-- Intended-domain non-vacuity witness on the constant unit stepsize schedule `η k = 1`:
the hypothesis `IsPosSchedule` is inhabited, both `fnRate` and `gradRate` are strictly positive
(bounded below by `1 / (4 * (1 + 2 * n))`), and neither satisfies `o(n ^ (-4 / 3))` or
`o(n⁻¹)`. -/
theorem const_one_schedule_nonvacuity_witness :
    let η : ℕ → ℝ := fun _ ↦ (1 : ℝ)
    IsPosSchedule η ∧
      (∀ n : ℕ, 0 < fnRate η n ∧ 0 < gradRate η n) ∧
      (∀ n : ℕ, 1 / (4 * (1 + 2 * (n : ℝ))) ≤ fnRate η n ∧
        1 / (4 * (1 + 2 * (n : ℝ))) ≤ gradRate η n) ∧
      ¬ ((fun n : ℕ ↦ fnRate η n) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 3 : ℝ)))) ∧
      ¬ ((fun n : ℕ ↦ gradRate η n) =o[Filter.atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹))) := by
  intro η
  have hη : IsPosSchedule η := fun _ _ ↦ zero_lt_one
  have hsum : ∀ n : ℕ, stepSum η 1 n = (n : ℝ) := fun n ↦ by
    rw [stepSum_def]
    simp [η, Nat.card_Icc]
  have hpos : ∀ n : ℕ, 0 < fnRate η n ∧ 0 < gradRate η n := fun n ↦
    ⟨(quadRate_pos η n).trans_le (quadRate_le_fnRate η n),
      (quadRate_pos η n).trans_le (quadRate_le_gradRate η n)⟩
  have hlb : ∀ n : ℕ, 1 / (4 * (1 + 2 * (n : ℝ))) ≤ fnRate η n ∧
      1 / (4 * (1 + 2 * (n : ℝ))) ≤ gradRate η n := fun n ↦ by
    have hq_fn := (one_div_four_mul_stepSum_le_quadRate hη n).trans (quadRate_le_fnRate η n)
    have hq_gr := (one_div_four_mul_stepSum_le_quadRate hη n).trans (quadRate_le_gradRate η n)
    rw [hsum n] at hq_fn hq_gr
    exact ⟨hq_fn, hq_gr⟩
  exact ⟨hη, hpos, hlb, not_fnRate_isLittleO_rpow_neg_four_div_three hη,
    not_gradRate_isLittleO_inv hη⟩

end NonVacuity

end Papers.arxiv_2607_02053
