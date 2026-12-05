module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Gałązka and Hanna Wdowicka, "Robust and Learned Online Matching in Growing Trees",
arXiv:2609.40077 (v1), https://arxiv.org/abs/2609.40077v1. Original paper copyright (c) 2026
Marek Gałązka and Hanna Wdowicka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_40077.PlaneTrees

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
# Rooted Plane-Oriented Bellman Structure and Stability Under Misspecification

Formalizes the rooted plane-oriented tree-growth convention of Gałązka
and Wdowicka, *Robust and Learned Online Matching in Growing Trees* (`arXiv:2609.40077v1`), proved
under standard Lean axioms. Starting from a single root at `t = 1` with attachment weight
`w_t(v) = 1 + d_t^+(v)` summing to `2 * t - 1`, deterministic affine weight forecasts
`q_t(w) = a_t + β_t w` induce a separable backward Bellman recursion down to `t = 1` with initial
value `c_1 + b_1(1)`, unit-span continuation scores, and the global regret bound
`0 ≤ planeOnlineRegret n P Q ≤ 2 * planeCumTVError n P Q.toPlaneGrowthLaw`.

## Main declarations

* `PlaneAffineForecast`, `PlaneAffineForecast.kernel`, `PlaneAffineForecast.toPlaneGrowthLaw`:
  deterministic affine weight forecasts and their induced `PlaneGrowthLaw`.
* `planeBellmanB`, `planeBellmanC`, `planeBellmanValue`, `planeBellmanInitValue`,
  `planeThresholdPolicy`, `planeOnlineRegret`: backward Bellman representation, threshold policy,
  and online regret against `planeOptOn`.
* `planeContIncrement`, `planeContBase`, `planeContScore`, `planeSuffixTVError`,
  `planeOnlineRegret_le_two_mul_planeCumTVError`: unit-span continuation scores, conditional suffix
  error, and two-sided model-error regret bounds.

## Source correspondence

* `\label{sec:stability}` (rooted plane-oriented convention): `PlaneAffineForecast`,
  `planeBellmanB`, `planeBellmanC`, `planeBellmanValue`, `planeBellmanInitValue`,
  `planeThresholdPolicy`, `planeContScore`, `planeSuffixTVError`,
  `planeOnlineRegret_le_two_mul_planeCumTVError`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_40077

/-! ### 1. Deterministic affine weight forecasts in the rooted plane-oriented convention -/

/-- A deterministic affine attachment-weight forecast on horizon `n` in the rooted plane-oriented
convention, with `q_t(w) = a_t + β_t w ∈ [0, 1]` on `1 ≤ w ≤ t`, `β_t ≥ 0`, and
`t a_t + (2t - 1) β_t = 1` for `1 ≤ t < n`. -/
structure PlaneAffineForecast (n : ℕ) where
  /-- Intercept schedule `a_t`. -/
  a : ℕ → ℝ
  /-- Weight-reinforcement slope schedule `β_t`. -/
  β : ℕ → ℝ
  /-- Nonnegative weight reinforcement `0 ≤ β_t` for `1 ≤ t < n`. -/
  β_nonneg : ∀ t, 1 ≤ t → t < n → 0 ≤ β t
  /-- Normalization identity `t a_t + (2t - 1) β_t = 1` for `1 ≤ t < n`. -/
  norm_eq : ∀ t, 1 ≤ t → t < n → (t : ℝ) * a t + (2 * (t : ℝ) - 1) * β t = 1
  /-- Kernel nonnegativity `0 ≤ a_t + β_t w` on legal weights `1 ≤ w ≤ t`. -/
  prob_nonneg : ∀ t w, 1 ≤ t → t < n → 1 ≤ w → w ≤ t → 0 ≤ a t + β t * (w : ℝ)
  /-- Kernel upper bound `a_t + β_t w ≤ 1` on legal weights `1 ≤ w ≤ t`. -/
  prob_le_one : ∀ t w, 1 ≤ t → t < n → 1 ≤ w → w ≤ t → a t + β t * (w : ℝ) ≤ 1

/-- The affine attachment-weight kernel `q_t(w) = a_t + β_t w`. -/
def PlaneAffineForecast.kernel {n : ℕ} (Q : PlaneAffineForecast n) (t w : ℕ) : ℝ :=
  Q.a t + Q.β t * (w : ℝ)

theorem PlaneAffineForecast.kernel_def {n : ℕ} (Q : PlaneAffineForecast n) (t w : ℕ) :
    Q.kernel t w = Q.a t + Q.β t * (w : ℝ) := by rfl

theorem PlaneAffineForecast.kernel_nonneg {n : ℕ} (Q : PlaneAffineForecast n) {t w : ℕ}
    (ht1 : 1 ≤ t) (htn : t < n) (hw1 : 1 ≤ w) (hwt : w ≤ t) : 0 ≤ Q.kernel t w := by
  rw [PlaneAffineForecast.kernel_def]; exact Q.prob_nonneg t w ht1 htn hw1 hwt

theorem PlaneAffineForecast.kernel_le_one {n : ℕ} (Q : PlaneAffineForecast n) {t w : ℕ}
    (ht1 : 1 ≤ t) (htn : t < n) (hw1 : 1 ≤ w) (hwt : w ≤ t) : Q.kernel t w ≤ 1 := by
  rw [PlaneAffineForecast.kernel_def]; exact Q.prob_le_one t w ht1 htn hw1 hwt

theorem PlaneAffineForecast.kernel_mono {n : ℕ} (Q : PlaneAffineForecast n) {t w₁ w₂ : ℕ}
    (ht1 : 1 ≤ t) (htn : t < n) (hww : w₁ ≤ w₂) : Q.kernel t w₁ ≤ Q.kernel t w₂ := by
  rw [PlaneAffineForecast.kernel_def, PlaneAffineForecast.kernel_def]
  have hβ : 0 ≤ Q.β t := Q.β_nonneg t ht1 htn
  have hw : (w₁ : ℝ) ≤ (w₂ : ℝ) := Nat.cast_le.mpr hww
  linarith [mul_le_mul_of_nonneg_left hw hβ]

/-- For every `h : PlaneTreeHistory t` (`1 ≤ t < n`), the affine weight kernel probabilities
`Q.kernel t (planeWeight h v)` sum over `v : Fin t` to `1`. -/
theorem PlaneAffineForecast.sum_kernel_planeWeight {n : ℕ} (Q : PlaneAffineForecast n)
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t < n) (h : PlaneTreeHistory t) :
    ∑ v : Fin t, Q.kernel t (planeWeight h v) = 1 := by
  simp only [PlaneAffineForecast.kernel_def]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← Nat.cast_sum, sum_planeWeight ht1 h]
  have hcast : ((2 * t - 1 : ℕ) : ℝ) = 2 * (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_two, Nat.cast_one]
  rw [hcast]; linarith [Q.norm_eq t ht1 htn]

/-- Exogenous `PlaneGrowthLaw` induced by a deterministic affine weight forecast `Q`. -/
noncomputable def PlaneAffineForecast.toPlaneGrowthLaw {n : ℕ} (Q : PlaneAffineForecast n) :
    PlaneGrowthLaw where
  parentProb t h v := if 1 ≤ t ∧ t < n then Q.kernel t (planeWeight h v) else 1 / (t : ℝ)
  parentProb_nonneg {t} ht1 h v := by
    split_ifs with hcond
    · exact Q.kernel_nonneg ht1 hcond.2 (planeWeight_pos ht1 h v) (planeWeight_le ht1 h v)
    · positivity
  sum_parentProb {t} ht1 h := by
    split_ifs with hcond
    · exact Q.sum_kernel_planeWeight ht1 hcond.2 h
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel (by positivity)

@[simp]
theorem PlaneAffineForecast.toPlaneGrowthLaw_parentProb {n : ℕ} (Q : PlaneAffineForecast n)
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t < n) (h : PlaneTreeHistory t) (v : Fin t) :
    Q.toPlaneGrowthLaw.parentProb t h v = Q.kernel t (planeWeight h v) := by
  change (if 1 ≤ t ∧ t < n then Q.kernel t (planeWeight h v) else 1 / (t : ℝ)) =
    Q.kernel t (planeWeight h v)
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨ht1, htn⟩).elim

/-- The canonical uniform attachment forecast (`β_t = 0`, `a_t = 1 / t`). -/
noncomputable def planeUniformForecast (n : ℕ) : PlaneAffineForecast n where
  a t := 1 / (t : ℝ)
  β _ := 0
  β_nonneg _ _ _ := le_rfl
  norm_eq t ht1 _ := by
    have ht : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
    rw [mul_one_div_cancel ht, mul_zero, add_zero]
  prob_nonneg _ _ _ _ _ _ := by positivity
  prob_le_one t _ ht1 _ _ _ := by
    rw [zero_mul, add_zero]; exact div_le_one_of_le₀ (by exact_mod_cast ht1) (by positivity)

/-! ### 2. Separable Bellman representation and threshold policy optimality -/

/-- Backward Bellman vertex price `b_t^Q(w)` under an affine weight forecast `Q`. -/
noncomputable def planeBellmanB {n : ℕ} (Q : PlaneAffineForecast n) (t w : ℕ) : ℝ :=
  if t < n then
    (1 - Q.kernel t w) * planeBellmanB Q (t + 1) w +
      Q.kernel t w * max (planeBellmanB Q (t + 1) (w + 1)) (1 - planeBellmanB Q (t + 1) 1)
  else 0
termination_by n - t

/-- Backward Bellman base constant `c_t^Q` under an affine weight forecast `Q`. -/
noncomputable def planeBellmanC {n : ℕ} (Q : PlaneAffineForecast n) (t : ℕ) : ℝ :=
  if t < n then planeBellmanC Q (t + 1) + planeBellmanB Q (t + 1) 1 else 0
termination_by n - t

@[simp]
theorem planeBellmanB_of_le {n : ℕ} (Q : PlaneAffineForecast n) {t : ℕ} (hnt : n ≤ t) (w : ℕ) :
    planeBellmanB Q t w = 0 := by
  rw [planeBellmanB, ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_ge hnt hlt).elim]

theorem planeBellmanB_self {n : ℕ} (Q : PlaneAffineForecast n) (w : ℕ) :
    planeBellmanB Q n w = 0 := planeBellmanB_of_le Q le_rfl w

theorem planeBellmanB_of_lt {n : ℕ} (Q : PlaneAffineForecast n) {t : ℕ} (htn : t < n) (w : ℕ) :
    planeBellmanB Q t w =
      (1 - Q.kernel t w) * planeBellmanB Q (t + 1) w +
        Q.kernel t w * max (planeBellmanB Q (t + 1) (w + 1)) (1 - planeBellmanB Q (t + 1) 1) := by
  conv_lhs => rw [planeBellmanB]
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot htn).elim

@[simp]
theorem planeBellmanC_of_le {n : ℕ} (Q : PlaneAffineForecast n) {t : ℕ} (hnt : n ≤ t) :
    planeBellmanC Q t = 0 := by
  rw [planeBellmanC, ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_ge hnt hlt).elim]

theorem planeBellmanC_self {n : ℕ} (Q : PlaneAffineForecast n) :
    planeBellmanC Q n = 0 := planeBellmanC_of_le Q le_rfl

theorem planeBellmanC_of_lt {n : ℕ} (Q : PlaneAffineForecast n) {t : ℕ} (htn : t < n) :
    planeBellmanC Q t = planeBellmanC Q (t + 1) + planeBellmanB Q (t + 1) 1 := by
  conv_lhs => rw [planeBellmanC]
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot htn).elim

/-- Separable plane Bellman continuation value `V_t^Q(h, U) = c_t + ∑_{v ∈ U} b_t(w_t(v))`. -/
noncomputable def planeBellmanValue {n : ℕ} (Q : PlaneAffineForecast n) (t : ℕ)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) : ℝ :=
  planeBellmanC Q t + ∑ v ∈ U, planeBellmanB Q t (planeWeight h v)

theorem planeBellmanValue_def {n : ℕ} (Q : PlaneAffineForecast n) (t : ℕ)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) :
    planeBellmanValue Q t h U =
      planeBellmanC Q t + ∑ v ∈ U, planeBellmanB Q t (planeWeight h v) := by rfl

@[simp]
theorem planeBellmanValue_of_le {n : ℕ} (Q : PlaneAffineForecast n) {t : ℕ} (hnt : n ≤ t)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) : planeBellmanValue Q t h U = 0 := by
  simp [planeBellmanValue_def, hnt]

theorem planeBellmanValue_self {n : ℕ} (Q : PlaneAffineForecast n)
    (h : PlaneTreeHistory n) (U : Finset (Fin n)) : planeBellmanValue Q n h U = 0 :=
  planeBellmanValue_of_le Q le_rfl h U

/-- Initial plane Bellman value `c_1 + b_1(1)` at time `t = 1`. -/
noncomputable def planeBellmanInitValue {n : ℕ} (Q : PlaneAffineForecast n) : ℝ :=
  planeBellmanC Q 1 + planeBellmanB Q 1 1

theorem planeBellmanInitValue_def {n : ℕ} (Q : PlaneAffineForecast n) :
    planeBellmanInitValue Q = planeBellmanC Q 1 + planeBellmanB Q 1 1 := by rfl

theorem planeBellmanValue_one_univ {n : ℕ} (Q : PlaneAffineForecast n) :
    planeBellmanValue Q 1 initPlaneHistory Finset.univ = planeBellmanInitValue Q := by
  rw [planeBellmanValue_def, planeBellmanInitValue_def, Fin.sum_univ_one,
    planeWeight_initPlaneHistory]

/-- Canonical plane threshold policy `π_Q`, accepting a feasible arrival at `(t, h, U, v)` iff
`b_{t+1}(w_t(v) + 1) + b_{t+1}(1) ≤ 1`. -/
noncomputable def planeThresholdPolicy {n : ℕ} (Q : PlaneAffineForecast n) :
    PlaneOnlinePolicy where
  acceptProb t h _ v :=
    if planeBellmanB Q (t + 1) (planeWeight h v + 1) + planeBellmanB Q (t + 1) 1 ≤ 1
    then 1 else 0
  acceptProb_nonneg _ _ _ _ := by split_ifs <;> norm_num
  acceptProb_le_one _ _ _ _ := by split_ifs <;> norm_num

@[simp]
theorem planeThresholdPolicy_acceptProb {n : ℕ} (Q : PlaneAffineForecast n) (t : ℕ)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) (v : Fin t) :
    (planeThresholdPolicy Q).acceptProb t h U v =
      if planeBellmanB Q (t + 1) (planeWeight h v + 1) + planeBellmanB Q (t + 1) 1 ≤ 1
      then 1 else 0 := by rfl

/-- Expected online regret `planeOptOn P n - planeExpectedMatchingCard P (planeThresholdPolicy Q) n`
in the rooted plane-oriented convention. -/
noncomputable def planeOnlineRegret (n : ℕ) (P : PlaneGrowthLaw)
    (Q : PlaneAffineForecast n) : ℝ :=
  planeOptOn P n - planeExpectedMatchingCard P (planeThresholdPolicy Q) n

theorem planeOnlineRegret_def (n : ℕ) (P : PlaneGrowthLaw) (Q : PlaneAffineForecast n) :
    planeOnlineRegret n P Q =
      planeOptOn P n - planeExpectedMatchingCard P (planeThresholdPolicy Q) n := by rfl

theorem planeOnlineRegret_nonneg (n : ℕ) (P : PlaneGrowthLaw) (Q : PlaneAffineForecast n) :
    0 ≤ planeOnlineRegret n P Q := by
  rw [planeOnlineRegret_def]
  exact sub_nonneg.mpr (planeExpectedMatchingCard_le_planeOptOn P (planeThresholdPolicy Q) n)

section PlaneBellmanProperties

variable {n : ℕ} (Q : PlaneAffineForecast n)

private lemma planeBellmanB_bounds_aux (t : ℕ) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (w : ℕ) (hw1 : 1 ≤ w) (hwt : w ≤ t) :
    0 ≤ planeBellmanB Q t w ∧ planeBellmanB Q t w ≤ 1 := by
  rcases eq_or_lt_of_le htn with rfl | hlt
  · simp
  · have ht1' : 1 ≤ t + 1 := Nat.le_succ_of_le ht1
    have htn' : t + 1 ≤ n := Nat.succ_le_of_lt hlt
    have hbd := planeBellmanB_bounds_aux (t + 1) ht1' htn' w hw1 (Nat.le_succ_of_le hwt)
    have hbd1 := planeBellmanB_bounds_aux (t + 1) ht1' htn' (w + 1) (by omega)
      (Nat.succ_le_succ hwt)
    have hb1 := planeBellmanB_bounds_aux (t + 1) ht1' htn' 1 le_rfl (by omega)
    have hq0 := Q.kernel_nonneg ht1 hlt hw1 hwt
    have hq1 := Q.kernel_le_one ht1 hlt hw1 hwt
    have hmax0 : 0 ≤ max (planeBellmanB Q (t + 1) (w + 1)) (1 - planeBellmanB Q (t + 1) 1) :=
      le_trans hbd1.1 (le_max_left _ _)
    have hmax1 : max (planeBellmanB Q (t + 1) (w + 1)) (1 - planeBellmanB Q (t + 1) 1) ≤ 1 :=
      max_le hbd1.2 (by linarith)
    rw [planeBellmanB_of_lt Q hlt]
    constructor <;> nlinarith
termination_by n - t

theorem planeBellmanB_nonneg {t w : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hw1 : 1 ≤ w) (hwt : w ≤ t) : 0 ≤ planeBellmanB Q t w :=
  (planeBellmanB_bounds_aux Q t ht1 htn w hw1 hwt).1

theorem planeBellmanB_le_one {t w : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hw1 : 1 ≤ w) (hwt : w ≤ t) : planeBellmanB Q t w ≤ 1 :=
  (planeBellmanB_bounds_aux Q t ht1 htn w hw1 hwt).2

/-- Monotonicity of `planeBellmanB Q t w` in the attachment weight `w`. -/
theorem planeBellmanB_mono {t w₁ w₂ : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hw1 : 1 ≤ w₁) (hww : w₁ ≤ w₂) (hwt : w₂ ≤ t) :
    planeBellmanB Q t w₁ ≤ planeBellmanB Q t w₂ := by
  rcases eq_or_lt_of_le htn with rfl | hlt
  · simp
  · rw [planeBellmanB_of_lt Q hlt w₁, planeBellmanB_of_lt Q hlt w₂]
    have ht1' : 1 ≤ t + 1 := Nat.le_succ_of_le ht1
    have htn' : t + 1 ≤ n := Nat.succ_le_of_lt hlt
    have hA := planeBellmanB_mono ht1' htn' hw1 hww (Nat.le_succ_of_le hwt)
    have hA_succ := planeBellmanB_mono ht1' htn' (by omega) (Nat.succ_le_succ hww)
      (Nat.succ_le_succ hwt)
    have hB : max (planeBellmanB Q (t + 1) (w₁ + 1)) (1 - planeBellmanB Q (t + 1) 1) ≤
        max (planeBellmanB Q (t + 1) (w₂ + 1)) (1 - planeBellmanB Q (t + 1) 1) :=
      max_le_max hA_succ le_rfl
    have hAB : planeBellmanB Q (t + 1) w₁ ≤
        max (planeBellmanB Q (t + 1) (w₁ + 1)) (1 - planeBellmanB Q (t + 1) 1) :=
      le_trans (planeBellmanB_mono ht1' htn' hw1 (Nat.le_succ w₁)
        (Nat.succ_le_succ (le_trans hww hwt))) (le_max_left _ _)
    have hq_mono := Q.kernel_mono ht1 hlt hww
    have hq2_nonneg := Q.kernel_nonneg ht1 hlt (le_trans hw1 hww) hwt
    have hq2_le := Q.kernel_le_one ht1 hlt (le_trans hw1 hww) hwt
    nlinarith
termination_by n - t

theorem planeBellmanValue_extendPlaneHistory_reject_of_notMem {t : ℕ} (ht1 : 1 ≤ t)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) {v : Fin t} (hv : v ∉ U) :
    planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (rejectUnmatched U) =
      planeBellmanC Q (t + 1) + planeBellmanB Q (t + 1) 1 +
        ∑ u ∈ U, planeBellmanB Q (t + 1) (planeWeight h u) := by
  rw [planeBellmanValue_def, sum_rejectUnmatched, planeWeight_extendPlaneHistory_last ht1]
  have hsum : ∑ u ∈ U, planeBellmanB Q (t + 1) (planeWeight (extendPlaneHistory h v) u.castSucc) =
      ∑ u ∈ U, planeBellmanB Q (t + 1) (planeWeight h u) :=
    Finset.sum_congr rfl fun u hu ↦ by
      simp [planeWeight_extendPlaneHistory_castSucc ht1, show u ≠ v from fun hEq ↦ hv (hEq ▸ hu)]
  rw [hsum]; ring

theorem planeBellmanValue_extendPlaneHistory_reject_of_mem {t : ℕ} (ht1 : 1 ≤ t)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) {v : Fin t} (hv : v ∈ U) :
    planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (rejectUnmatched U) =
      planeBellmanC Q (t + 1) + planeBellmanB Q (t + 1) 1 +
        (∑ u ∈ U, planeBellmanB Q (t + 1) (planeWeight h u)) +
        planeBellmanB Q (t + 1) (planeWeight h v + 1) -
        planeBellmanB Q (t + 1) (planeWeight h v) := by
  rw [planeBellmanValue_def, sum_rejectUnmatched, planeWeight_extendPlaneHistory_last ht1]
  have hpoint : ∀ u ∈ U,
      planeBellmanB Q (t + 1) (planeWeight (extendPlaneHistory h v) u.castSucc) =
        planeBellmanB Q (t + 1) (planeWeight h u) + if u = v then
          planeBellmanB Q (t + 1) (planeWeight h v + 1) - planeBellmanB Q (t + 1) (planeWeight h v)
        else 0 := fun u _ ↦ by
    rw [planeWeight_extendPlaneHistory_castSucc ht1]; by_cases huv : u = v <;> simp [huv]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq' U v,
    ite_eq_left_iff.mpr fun hnot ↦ (hnot hv).elim]
  ring

theorem one_add_planeBellmanValue_extendPlaneHistory_accept_of_mem {t : ℕ} (ht1 : 1 ≤ t)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) {v : Fin t} (hv : v ∈ U) :
    1 + planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (acceptUnmatched U v) =
      planeBellmanC Q (t + 1) + planeBellmanB Q (t + 1) 1 +
        (∑ u ∈ U, planeBellmanB Q (t + 1) (planeWeight h u)) +
        1 - planeBellmanB Q (t + 1) 1 - planeBellmanB Q (t + 1) (planeWeight h v) := by
  rw [planeBellmanValue_def, ← Finset.sum_erase_add U _ hv, acceptUnmatched_def, Finset.sum_map]
  have hsum : ∑ u ∈ U.erase v,
        planeBellmanB Q (t + 1) (planeWeight (extendPlaneHistory h v) (Fin.castSuccEmb u)) =
      ∑ u ∈ U.erase v, planeBellmanB Q (t + 1) (planeWeight h u) :=
    Finset.sum_congr rfl fun u hu ↦ by
      simp [planeWeight_extendPlaneHistory_castSucc ht1, (Finset.mem_erase.mp hu).1]
  rw [hsum]; ring

theorem planeThresholdPolicy_action_eq_max {t : ℕ} (ht1 : 1 ≤ t)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) {v : Fin t} (hv : v ∈ U) :
    (planeThresholdPolicy Q).acceptProb t h U v *
        (1 + planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (acceptUnmatched U v)) +
      (1 - (planeThresholdPolicy Q).acceptProb t h U v) *
        planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (rejectUnmatched U) =
      max (1 + planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (acceptUnmatched U v))
        (planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (rejectUnmatched U)) := by
  rw [planeThresholdPolicy_acceptProb,
    one_add_planeBellmanValue_extendPlaneHistory_accept_of_mem Q ht1 h U hv,
    planeBellmanValue_extendPlaneHistory_reject_of_mem Q ht1 h U hv]
  by_cases hcond : planeBellmanB Q (t + 1) (planeWeight h v + 1) + planeBellmanB Q (t + 1) 1 ≤ 1
  · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hcond).elim, one_mul, sub_self, zero_mul, add_zero,
      max_eq_left]
    linarith
  · rw [ite_eq_right_iff.mpr fun hmem ↦ (hcond hmem).elim, zero_mul, sub_zero, one_mul, zero_add,
      max_eq_right]
    linarith

theorem sum_kernel_max_planeBellmanValue {t : ℕ} (ht1 : 1 ≤ t) (htn : t < n)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) :
    ∑ v : Fin t, Q.kernel t (planeWeight h v) *
      (if v ∈ U then
        max (1 + planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (acceptUnmatched U v))
          (planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (rejectUnmatched U))
      else planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (rejectUnmatched U)) =
      planeBellmanValue Q t h U := by
  have hpoint : ∀ v : Fin t,
      (if v ∈ U then
        max (1 + planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (acceptUnmatched U v))
          (planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (rejectUnmatched U))
      else planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (rejectUnmatched U)) =
      (planeBellmanC Q (t + 1) + planeBellmanB Q (t + 1) 1 +
          ∑ u ∈ U, planeBellmanB Q (t + 1) (planeWeight h u)) +
        if v ∈ U then
          max (planeBellmanB Q (t + 1) (planeWeight h v + 1)) (1 - planeBellmanB Q (t + 1) 1) -
            planeBellmanB Q (t + 1) (planeWeight h v)
        else 0 := by
    intro v; by_cases hv : v ∈ U
    · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hv).elim,
        ite_eq_left_iff.mpr fun hnot ↦ (hnot hv).elim,
        one_add_planeBellmanValue_extendPlaneHistory_accept_of_mem Q ht1 h U hv,
        planeBellmanValue_extendPlaneHistory_reject_of_mem Q ht1 h U hv]
      rcases le_total (1 - planeBellmanB Q (t + 1) 1)
          (planeBellmanB Q (t + 1) (planeWeight h v + 1)) with hle | hle
      · rw [max_eq_right (by linarith), max_eq_left hle]; ring
      · rw [max_eq_left (by linarith), max_eq_right hle]; ring
    · rw [ite_eq_right_iff.mpr fun hmem ↦ (hv hmem).elim,
        ite_eq_right_iff.mpr fun hmem ↦ (hv hmem).elim,
        planeBellmanValue_extendPlaneHistory_reject_of_notMem Q ht1 h U hv, add_zero]
  simp_rw [hpoint, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    Q.sum_kernel_planeWeight ht1 htn h, one_mul, mul_ite, mul_zero, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [planeBellmanValue_def, planeBellmanC_of_lt Q htn]
  have hUsum : (∑ u ∈ U, planeBellmanB Q (t + 1) (planeWeight h u)) +
        ∑ v ∈ U, Q.kernel t (planeWeight h v) *
          (max (planeBellmanB Q (t + 1) (planeWeight h v + 1)) (1 - planeBellmanB Q (t + 1) 1) -
            planeBellmanB Q (t + 1) (planeWeight h v)) =
      ∑ v ∈ U, planeBellmanB Q t (planeWeight h v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [planeBellmanB_of_lt Q htn (planeWeight h v)]; ring
  linarith

/-- Under `Q.toPlaneGrowthLaw`, `planeOptContValue` equals `planeBellmanValue Q t h U`. -/
theorem planeOptContValue_toPlaneGrowthLaw_eq_planeBellmanValue {t : ℕ} (ht1 : 1 ≤ t)
    (htn : t ≤ n) (h : PlaneTreeHistory t) (U : Finset (Fin t)) :
    planeOptContValue Q.toPlaneGrowthLaw n t h U = planeBellmanValue Q t h U := by
  rcases eq_or_lt_of_le htn with rfl | hlt
  · simp
  · rw [planeOptContValue_of_lt Q.toPlaneGrowthLaw hlt]
    have hcongr : ∀ v : Fin t,
        Q.toPlaneGrowthLaw.parentProb t h v *
          (if v ∈ U then
            max (1 + planeOptContValue Q.toPlaneGrowthLaw n (t + 1)
                (extendPlaneHistory h v) (acceptUnmatched U v))
              (planeOptContValue Q.toPlaneGrowthLaw n (t + 1)
                (extendPlaneHistory h v) (rejectUnmatched U))
          else planeOptContValue Q.toPlaneGrowthLaw n (t + 1)
            (extendPlaneHistory h v) (rejectUnmatched U)) =
        Q.kernel t (planeWeight h v) *
          (if v ∈ U then
            max (1 + planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (acceptUnmatched U v))
              (planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (rejectUnmatched U))
          else planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (rejectUnmatched U)) := by
      intro v; rw [Q.toPlaneGrowthLaw_parentProb ht1 hlt]
      have ht1' : 1 ≤ t + 1 := Nat.le_succ_of_le ht1
      have htn' : t + 1 ≤ n := Nat.succ_le_of_lt hlt
      rw [planeOptContValue_toPlaneGrowthLaw_eq_planeBellmanValue ht1' htn'
          (extendPlaneHistory h v) (acceptUnmatched U v),
        planeOptContValue_toPlaneGrowthLaw_eq_planeBellmanValue ht1' htn'
          (extendPlaneHistory h v) (rejectUnmatched U)]
    simp_rw [hcongr]; exact sum_kernel_max_planeBellmanValue Q ht1 hlt h U
termination_by n - t

/-- Under `Q.toPlaneGrowthLaw`, `planeThresholdPolicy Q` achieves `planeBellmanValue Q t h U`. -/
theorem planePolicyContValue_planeThresholdPolicy_eq_planeBellmanValue {t : ℕ} (ht1 : 1 ≤ t)
    (htn : t ≤ n) (h : PlaneTreeHistory t) (U : Finset (Fin t)) :
    planePolicyContValue Q.toPlaneGrowthLaw (planeThresholdPolicy Q) n t h U =
      planeBellmanValue Q t h U := by
  rcases eq_or_lt_of_le htn with rfl | hlt
  · simp
  · rw [planePolicyContValue_of_lt Q.toPlaneGrowthLaw (planeThresholdPolicy Q) hlt]
    have hcongr : ∀ v : Fin t,
        Q.toPlaneGrowthLaw.parentProb t h v *
          (if v ∈ U then
            (planeThresholdPolicy Q).acceptProb t h U v *
                (1 + planePolicyContValue Q.toPlaneGrowthLaw (planeThresholdPolicy Q) n (t + 1)
                  (extendPlaneHistory h v) (acceptUnmatched U v)) +
              (1 - (planeThresholdPolicy Q).acceptProb t h U v) *
                planePolicyContValue Q.toPlaneGrowthLaw (planeThresholdPolicy Q) n (t + 1)
                  (extendPlaneHistory h v) (rejectUnmatched U)
          else planePolicyContValue Q.toPlaneGrowthLaw (planeThresholdPolicy Q) n (t + 1)
            (extendPlaneHistory h v) (rejectUnmatched U)) =
        Q.kernel t (planeWeight h v) *
          (if v ∈ U then
            max (1 + planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (acceptUnmatched U v))
              (planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (rejectUnmatched U))
          else planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (rejectUnmatched U)) := by
      intro v; rw [Q.toPlaneGrowthLaw_parentProb ht1 hlt]
      have ht1' : 1 ≤ t + 1 := Nat.le_succ_of_le ht1
      have htn' : t + 1 ≤ n := Nat.succ_le_of_lt hlt
      rw [planePolicyContValue_planeThresholdPolicy_eq_planeBellmanValue ht1' htn'
          (extendPlaneHistory h v) (acceptUnmatched U v),
        planePolicyContValue_planeThresholdPolicy_eq_planeBellmanValue ht1' htn'
          (extendPlaneHistory h v) (rejectUnmatched U)]
      congr 1; split_ifs with hv
      · exact planeThresholdPolicy_action_eq_max Q ht1 h U hv
      · rfl
    simp_rw [hcongr]; exact sum_kernel_max_planeBellmanValue Q ht1 hlt h U
termination_by n - t

/-- Under `Q.toPlaneGrowthLaw`, `planeThresholdPolicy Q` has expected matching size
`planeBellmanInitValue Q`. -/
theorem planeExpectedMatchingCard_planeThresholdPolicy_eq_planeBellmanInitValue :
    planeExpectedMatchingCard Q.toPlaneGrowthLaw (planeThresholdPolicy Q) n =
      planeBellmanInitValue Q := by
  rw [planeExpectedMatchingCard_def]
  by_cases hn : 1 ≤ n
  · rw [planePolicyContValue_planeThresholdPolicy_eq_planeBellmanValue Q le_rfl hn
      initPlaneHistory Finset.univ, planeBellmanValue_one_univ]
  · have hn1 : n ≤ 1 := by omega
    rw [planePolicyContValue_of_le _ _ hn1, planeBellmanInitValue_def,
      planeBellmanC_of_le Q hn1, planeBellmanB_of_le Q hn1, add_zero]

/-- Under `Q.toPlaneGrowthLaw`, `planeOptOn Q.toPlaneGrowthLaw n` equals
`planeBellmanInitValue Q`. -/
theorem planeOptOn_toPlaneGrowthLaw_eq_planeBellmanInitValue :
    planeOptOn Q.toPlaneGrowthLaw n = planeBellmanInitValue Q := by
  rw [planeOptOn_eq_planeOptContValue]
  by_cases hn : 1 ≤ n
  · rw [planeOptContValue_toPlaneGrowthLaw_eq_planeBellmanValue Q le_rfl hn
      initPlaneHistory Finset.univ, planeBellmanValue_one_univ]
  · have hn1 : n ≤ 1 := by omega
    rw [planeOptContValue_of_le _ hn1, planeBellmanInitValue_def,
      planeBellmanC_of_le Q hn1, planeBellmanB_of_le Q hn1, add_zero]

end PlaneBellmanProperties

/-! ### 3. Unit-span continuation decomposition, suffix TV error, and stability -/

/-- Post-arrival plane Bellman increment `max {b_{t+1}(w+1), 1 - b_{t+1}(1)} - b_{t+1}(w)`. -/
noncomputable def planeContIncrement {n : ℕ} (Q : PlaneAffineForecast n) (t w : ℕ) : ℝ :=
  max (planeBellmanB Q (t + 1) (w + 1)) (1 - planeBellmanB Q (t + 1) 1) -
    planeBellmanB Q (t + 1) w

theorem planeContIncrement_def {n : ℕ} (Q : PlaneAffineForecast n) (t w : ℕ) :
    planeContIncrement Q t w =
      max (planeBellmanB Q (t + 1) (w + 1)) (1 - planeBellmanB Q (t + 1) 1) -
        planeBellmanB Q (t + 1) w := by rfl

theorem planeContIncrement_nonneg {n : ℕ} (Q : PlaneAffineForecast n) {t w : ℕ}
    (ht1 : 1 ≤ t) (htn : t < n) (hw1 : 1 ≤ w) (hwt : w ≤ t) :
    0 ≤ planeContIncrement Q t w := by
  rw [planeContIncrement_def]
  have hmono := planeBellmanB_mono Q (Nat.le_succ_of_le ht1) (Nat.succ_le_of_lt htn)
    hw1 (Nat.le_succ w) (Nat.succ_le_succ hwt)
  linarith [le_trans hmono (le_max_left (planeBellmanB Q (t + 1) (w + 1))
    (1 - planeBellmanB Q (t + 1) 1))]

theorem planeContIncrement_le_one {n : ℕ} (Q : PlaneAffineForecast n) {t w : ℕ}
    (ht1 : 1 ≤ t) (htn : t < n) (hw1 : 1 ≤ w) (hwt : w ≤ t) :
    planeContIncrement Q t w ≤ 1 := by
  rw [planeContIncrement_def]
  have ht1' : 1 ≤ t + 1 := Nat.le_succ_of_le ht1
  have htn' : t + 1 ≤ n := Nat.succ_le_of_lt htn
  have hbw0 := planeBellmanB_nonneg Q ht1' htn' hw1 (Nat.le_succ_of_le hwt)
  have hbw1 := planeBellmanB_le_one Q ht1' htn' (by omega) (Nat.succ_le_succ hwt)
  have hb1 := planeBellmanB_nonneg Q ht1' htn' le_rfl (by omega)
  have hmax : max (planeBellmanB Q (t + 1) (w + 1)) (1 - planeBellmanB Q (t + 1) 1) ≤ 1 :=
    max_le hbw1 (by linarith)
  linarith

/-- Parent-independent base term `c_{t+1} + b_{t+1}(1) + ∑_{u ∈ U} b_{t+1}(w_t(u))`. -/
noncomputable def planeContBase {n : ℕ} (Q : PlaneAffineForecast n) (t : ℕ)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) : ℝ :=
  planeBellmanC Q (t + 1) + planeBellmanB Q (t + 1) 1 +
    ∑ u ∈ U, planeBellmanB Q (t + 1) (planeWeight h u)

theorem planeContBase_def {n : ℕ} (Q : PlaneAffineForecast n) (t : ℕ)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) :
    planeContBase Q t h U =
      planeBellmanC Q (t + 1) + planeBellmanB Q (t + 1) 1 +
        ∑ u ∈ U, planeBellmanB Q (t + 1) (planeWeight h u) := by rfl

/-- Post-arrival plane Bellman continuation score after parent `v : Fin t` is revealed. -/
noncomputable def planeContScore {n : ℕ} (Q : PlaneAffineForecast n) (t : ℕ)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) (v : Fin t) : ℝ :=
  if v ∈ U then
    max (1 + planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (acceptUnmatched U v))
      (planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (rejectUnmatched U))
  else planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (rejectUnmatched U)

theorem planeContScore_def {n : ℕ} (Q : PlaneAffineForecast n) (t : ℕ)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) (v : Fin t) :
    planeContScore Q t h U v =
      if v ∈ U then
        max (1 + planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (acceptUnmatched U v))
          (planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (rejectUnmatched U))
      else planeBellmanValue Q (t + 1) (extendPlaneHistory h v) (rejectUnmatched U) := by rfl

/-- Decomposition of `planeContScore Q t h U v` into `planeContBase Q t h U` plus the indicator of
`v ∈ U` times `planeContIncrement Q t (planeWeight h v)`. -/
theorem planeContScore_eq {n : ℕ} (Q : PlaneAffineForecast n) {t : ℕ} (ht1 : 1 ≤ t)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) (v : Fin t) :
    planeContScore Q t h U v =
      planeContBase Q t h U + if v ∈ U then planeContIncrement Q t (planeWeight h v) else 0 := by
  rw [planeContScore_def, planeContBase_def, planeContIncrement_def]
  by_cases hv : v ∈ U
  · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hv).elim,
      ite_eq_left_iff.mpr fun hnot ↦ (hnot hv).elim,
      one_add_planeBellmanValue_extendPlaneHistory_accept_of_mem Q ht1 h U hv,
      planeBellmanValue_extendPlaneHistory_reject_of_mem Q ht1 h U hv]
    rcases le_total (1 - planeBellmanB Q (t + 1) 1)
        (planeBellmanB Q (t + 1) (planeWeight h v + 1)) with hle | hle
    · rw [max_eq_right (by linarith), max_eq_left hle]; ring
    · rw [max_eq_left (by linarith), max_eq_right hle]; ring
  · rw [ite_eq_right_iff.mpr fun hmem ↦ (hv hmem).elim,
      ite_eq_right_iff.mpr fun hmem ↦ (hv hmem).elim,
      planeBellmanValue_extendPlaneHistory_reject_of_notMem Q ht1 h U hv, add_zero]

theorem planeContBase_le_planeContScore {n : ℕ} (Q : PlaneAffineForecast n) {t : ℕ}
    (ht1 : 1 ≤ t) (htn : t < n) (h : PlaneTreeHistory t) (U : Finset (Fin t)) (v : Fin t) :
    planeContBase Q t h U ≤ planeContScore Q t h U v := by
  rw [planeContScore_eq Q ht1 h U v]; split_ifs
  · linarith [planeContIncrement_nonneg Q ht1 htn (planeWeight_pos ht1 h v)
      (planeWeight_le ht1 h v)]
  · linarith

theorem planeContScore_le_planeContBase_add_one {n : ℕ} (Q : PlaneAffineForecast n) {t : ℕ}
    (ht1 : 1 ≤ t) (htn : t < n) (h : PlaneTreeHistory t) (U : Finset (Fin t)) (v : Fin t) :
    planeContScore Q t h U v ≤ planeContBase Q t h U + 1 := by
  rw [planeContScore_eq Q ht1 h U v]; split_ifs
  · linarith [planeContIncrement_le_one Q ht1 htn (planeWeight_pos ht1 h v)
      (planeWeight_le ht1 h v)]
  · linarith

theorem planeContScore_sub_le_one {n : ℕ} (Q : PlaneAffineForecast n) {t : ℕ}
    (ht1 : 1 ≤ t) (htn : t < n) (h : PlaneTreeHistory t) (U : Finset (Fin t)) (u v : Fin t) :
    planeContScore Q t h U u - planeContScore Q t h U v ≤ 1 := by
  linarith [planeContScore_le_planeContBase_add_one Q ht1 htn h U u,
    planeContBase_le_planeContScore Q ht1 htn h U v]

theorem abs_planeContScore_sub_le_one {n : ℕ} (Q : PlaneAffineForecast n) {t : ℕ}
    (ht1 : 1 ≤ t) (htn : t < n) (h : PlaneTreeHistory t) (U : Finset (Fin t)) (u v : Fin t) :
    |planeContScore Q t h U u - planeContScore Q t h U v| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith [planeContScore_sub_le_one Q ht1 htn h U v u],
    planeContScore_sub_le_one Q ht1 htn h U u v⟩

/-- Conditional expected future total-variation error from time-`t` history `h` through `n`. -/
noncomputable def planeSuffixTVError (P Q : PlaneGrowthLaw) (n : ℕ) :
    ∀ (t : ℕ), PlaneTreeHistory t → ℝ
  | t, h =>
    if t < n then
      ProbabilityTheory.finTvDist (P.parentProb t h) (Q.parentProb t h) +
        ∑ v : Fin t, P.parentProb t h v *
          planeSuffixTVError P Q n (t + 1) (extendPlaneHistory h v)
    else 0
termination_by t => n - t

theorem planeSuffixTVError_def (P Q : PlaneGrowthLaw) (n t : ℕ) (h : PlaneTreeHistory t) :
    planeSuffixTVError P Q n t h =
      if t < n then
        ProbabilityTheory.finTvDist (P.parentProb t h) (Q.parentProb t h) +
          ∑ v : Fin t, P.parentProb t h v *
            planeSuffixTVError P Q n (t + 1) (extendPlaneHistory h v)
      else 0 := by rw [planeSuffixTVError]

@[simp]
theorem planeSuffixTVError_of_le (P Q : PlaneGrowthLaw) {n t : ℕ} (hnt : n ≤ t)
    (h : PlaneTreeHistory t) : planeSuffixTVError P Q n t h = 0 := by
  rw [planeSuffixTVError_def, ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_ge hnt hlt).elim]

theorem planeSuffixTVError_self (P Q : PlaneGrowthLaw) (n : ℕ) (h : PlaneTreeHistory n) :
    planeSuffixTVError P Q n n h = 0 := planeSuffixTVError_of_le P Q le_rfl h

theorem planeSuffixTVError_of_lt (P Q : PlaneGrowthLaw) {n t : ℕ} (htn : t < n)
    (h : PlaneTreeHistory t) :
    planeSuffixTVError P Q n t h =
      ProbabilityTheory.finTvDist (P.parentProb t h) (Q.parentProb t h) +
        ∑ v : Fin t, P.parentProb t h v *
          planeSuffixTVError P Q n (t + 1) (extendPlaneHistory h v) := by
  rw [planeSuffixTVError_def]; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot htn).elim

theorem planeSuffixTVError_nonneg (P Q : PlaneGrowthLaw) (n : ℕ) {t : ℕ} (ht1 : 1 ≤ t)
    (h : PlaneTreeHistory t) : 0 ≤ planeSuffixTVError P Q n t h := by
  by_cases htn : t < n
  · rw [planeSuffixTVError_of_lt P Q htn]
    exact add_nonneg (ProbabilityTheory.finTvDist_nonneg _ _) (Finset.sum_nonneg fun v _ ↦
      mul_nonneg (P.parentProb_nonneg ht1 h v)
        (planeSuffixTVError_nonneg P Q n (Nat.le_succ_of_le ht1) (extendPlaneHistory h v)))
  · simp [le_of_not_gt htn]
termination_by n - t

/-- Tower identity for `planeSuffixTVError` at time `1 ≤ k ≤ n`. -/
theorem expect_planeSuffixTVError {P Q : PlaneGrowthLaw} {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    P.expect (planeSuffixTVError P Q n k) =
      ∑ t ∈ Finset.Ico k n, P.expect (fun h : PlaneTreeHistory t ↦
        ProbabilityTheory.finTvDist (P.parentProb t h) (Q.parentProb t h)) := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · have h0 : planeSuffixTVError P Q k k = fun _ ↦ 0 :=
      funext (planeSuffixTVError_of_le P Q le_rfl)
    rw [h0, PlaneGrowthLaw.expect_zero, Finset.Ico_self, Finset.sum_empty]
  · have hfun : planeSuffixTVError P Q n k = fun h : PlaneTreeHistory k ↦
        ProbabilityTheory.finTvDist (P.parentProb k h) (Q.parentProb k h) +
          ∑ v : Fin k, P.parentProb k h v *
            planeSuffixTVError P Q n (k + 1) (extendPlaneHistory h v) :=
      funext (planeSuffixTVError_of_lt P Q hlt)
    have hIco : Finset.Ico k n = insert k (Finset.Ico (k + 1) n) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hfun, PlaneGrowthLaw.expect_add,
      ← PlaneGrowthLaw.expect_succ hk1 P (planeSuffixTVError P Q n (k + 1)),
      expect_planeSuffixTVError (Nat.le_succ_of_le hk1) (Nat.succ_le_of_lt hlt),
      hIco, Finset.sum_insert (by simp)]
termination_by n - k

theorem planeSuffixTVError_one_eq_planeCumTVError (P Q : PlaneGrowthLaw) (n : ℕ) :
    planeSuffixTVError P Q n 1 initPlaneHistory = planeCumTVError n P Q := by
  by_cases hn : 1 ≤ n
  · rw [← P.expect_one (planeSuffixTVError P Q n 1), expect_planeSuffixTVError le_rfl hn,
      planeCumTVError_def]
  · have hle : n ≤ 1 := le_of_not_ge hn
    rw [planeSuffixTVError_of_le P Q hle, planeCumTVError_def, Finset.Ico_eq_empty (by omega),
      Finset.sum_empty]

/-- One-step Bellman expectation difference bound in the rooted plane-oriented convention. -/
theorem abs_sum_parentProb_planeContScore_sub_planeBellmanValue_le {n : ℕ}
    (P : PlaneGrowthLaw) (Q : PlaneAffineForecast n) {t : ℕ} (ht1 : 1 ≤ t) (htn : t < n)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) :
    |∑ v : Fin t, P.parentProb t h v * planeContScore Q t h U v - planeBellmanValue Q t h U| ≤
      ProbabilityTheory.finTvDist (P.parentProb t h) (Q.toPlaneGrowthLaw.parentProb t h) := by
  have hQ : planeBellmanValue Q t h U =
      ∑ v : Fin t, Q.toPlaneGrowthLaw.parentProb t h v * planeContScore Q t h U v := by
    rw [← sum_kernel_max_planeBellmanValue Q ht1 htn h U]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [Q.toPlaneGrowthLaw_parentProb ht1 htn h v, planeContScore_def]
  rw [hQ]
  exact abs_sum_mul_sub_le_finTvDist (P.sum_parentProb ht1 h)
    (Q.toPlaneGrowthLaw.sum_parentProb ht1 h)
    (planeContBase_le_planeContScore Q ht1 htn h U)
    (planeContScore_le_planeContBase_add_one Q ht1 htn h U)

/-- Conditional upper bound on `planeOptContValue P n k h U` from `(h, U)` at `1 ≤ k ≤ n`. -/
theorem planeOptContValue_le_planeBellmanValue_add_planeSuffixTVError {n : ℕ}
    (P : PlaneGrowthLaw) (Q : PlaneAffineForecast n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (h : PlaneTreeHistory k) (U : Finset (Fin k)) :
    planeOptContValue P n k h U ≤
      planeBellmanValue Q k h U + planeSuffixTVError P Q.toPlaneGrowthLaw n k h := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · simp
  · rw [planeOptContValue_of_lt P hlt, planeSuffixTVError_of_lt P Q.toPlaneGrowthLaw hlt]
    have hk1' : 1 ≤ k + 1 := Nat.le_succ_of_le hk1
    have hkn' : k + 1 ≤ n := Nat.succ_le_of_lt hlt
    have hsum :
        ∑ v : Fin k, P.parentProb k h v *
          (if v ∈ U then
            max (1 + planeOptContValue P n (k + 1)
                (extendPlaneHistory h v) (acceptUnmatched U v))
              (planeOptContValue P n (k + 1) (extendPlaneHistory h v) (rejectUnmatched U))
          else planeOptContValue P n (k + 1) (extendPlaneHistory h v) (rejectUnmatched U)) ≤
        (∑ v : Fin k, P.parentProb k h v * planeContScore Q k h U v) +
          ∑ v : Fin k, P.parentProb k h v *
            planeSuffixTVError P Q.toPlaneGrowthLaw n (k + 1) (extendPlaneHistory h v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (P.parentProb_nonneg hk1 h v)
      have hrej := planeOptContValue_le_planeBellmanValue_add_planeSuffixTVError P Q hk1' hkn'
        (extendPlaneHistory h v) (rejectUnmatched U)
      rw [planeContScore_def]; split_ifs with hv
      · have hacc := planeOptContValue_le_planeBellmanValue_add_planeSuffixTVError P Q hk1' hkn'
          (extendPlaneHistory h v) (acceptUnmatched U v)
        exact max_le (le_trans (by linarith) (add_le_add_left (le_max_left _ _) _))
          (le_trans hrej (add_le_add_left (le_max_right _ _) _))
      · exact hrej
    have hdrift := (abs_le.mp
      (abs_sum_parentProb_planeContScore_sub_planeBellmanValue_le P Q hk1 hlt h U)).2
    linarith
termination_by n - k

/-- Conditional lower bound on `planePolicyContValue P (planeThresholdPolicy Q) n k h U` from
`(h, U)` at `1 ≤ k ≤ n`. -/
theorem planeBellmanValue_sub_planeSuffixTVError_le_planePolicyContValue_planeThresholdPolicy
    {n : ℕ} (P : PlaneGrowthLaw) (Q : PlaneAffineForecast n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (h : PlaneTreeHistory k) (U : Finset (Fin k)) :
    planeBellmanValue Q k h U - planeSuffixTVError P Q.toPlaneGrowthLaw n k h ≤
      planePolicyContValue P (planeThresholdPolicy Q) n k h U := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · simp
  · rw [planePolicyContValue_of_lt P (planeThresholdPolicy Q) hlt,
      planeSuffixTVError_of_lt P Q.toPlaneGrowthLaw hlt]
    have hk1' : 1 ≤ k + 1 := Nat.le_succ_of_le hk1
    have hkn' : k + 1 ≤ n := Nat.succ_le_of_lt hlt
    have hsum :
        (∑ v : Fin k, P.parentProb k h v * planeContScore Q k h U v) -
          ∑ v : Fin k, P.parentProb k h v *
            planeSuffixTVError P Q.toPlaneGrowthLaw n (k + 1) (extendPlaneHistory h v) ≤
        ∑ v : Fin k, P.parentProb k h v *
          (if v ∈ U then
            (planeThresholdPolicy Q).acceptProb k h U v *
                (1 + planePolicyContValue P (planeThresholdPolicy Q) n (k + 1)
                  (extendPlaneHistory h v) (acceptUnmatched U v)) +
              (1 - (planeThresholdPolicy Q).acceptProb k h U v) *
                planePolicyContValue P (planeThresholdPolicy Q) n (k + 1)
                  (extendPlaneHistory h v) (rejectUnmatched U)
          else planePolicyContValue P (planeThresholdPolicy Q) n (k + 1)
            (extendPlaneHistory h v) (rejectUnmatched U)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (P.parentProb_nonneg hk1 h v)
      have hrej :=
        planeBellmanValue_sub_planeSuffixTVError_le_planePolicyContValue_planeThresholdPolicy
          P Q hk1' hkn' (extendPlaneHistory h v) (rejectUnmatched U)
      rw [planeContScore_def]; split_ifs with hv
      · have hacc :=
          planeBellmanValue_sub_planeSuffixTVError_le_planePolicyContValue_planeThresholdPolicy
            P Q hk1' hkn' (extendPlaneHistory h v) (acceptUnmatched U v)
        have hmax := planeThresholdPolicy_action_eq_max Q hk1 h U hv
        have ha0 := (planeThresholdPolicy Q).acceptProb_nonneg k h U v
        have ha1 := (planeThresholdPolicy Q).acceptProb_le_one k h U v
        have h1 := mul_le_mul_of_nonneg_left (by linarith :
          1 + planeBellmanValue Q (k + 1) (extendPlaneHistory h v) (acceptUnmatched U v) -
            planeSuffixTVError P Q.toPlaneGrowthLaw n (k + 1) (extendPlaneHistory h v) ≤
          1 + planePolicyContValue P (planeThresholdPolicy Q) n (k + 1)
            (extendPlaneHistory h v) (acceptUnmatched U v)) ha0
        have h2 := mul_le_mul_of_nonneg_left hrej
          (by linarith : 0 ≤ 1 - (planeThresholdPolicy Q).acceptProb k h U v)
        linarith
      · exact hrej
    have hdrift := (abs_le.mp
      (abs_sum_parentProb_planeContScore_sub_planeBellmanValue_le P Q hk1 hlt h U)).1
    linarith
termination_by n - k

/-- Conditional suffix regret bound in the rooted plane-oriented convention. -/
theorem
    planeOptContValue_sub_planePolicyContValue_planeThresholdPolicy_le_two_mul_planeSuffixTVError
    {n : ℕ} (P : PlaneGrowthLaw) (Q : PlaneAffineForecast n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (h : PlaneTreeHistory k) (U : Finset (Fin k)) :
    planeOptContValue P n k h U - planePolicyContValue P (planeThresholdPolicy Q) n k h U ≤
      2 * planeSuffixTVError P Q.toPlaneGrowthLaw n k h := by
  have h1 := planeOptContValue_le_planeBellmanValue_add_planeSuffixTVError P Q hk1 hkn h U
  have h2 :=
    planeBellmanValue_sub_planeSuffixTVError_le_planePolicyContValue_planeThresholdPolicy
      P Q hk1 hkn h U
  linarith

/-- Upper model-error bound on the plane online oracle benchmark `planeOptOn P n`. -/
theorem planeOptOn_le_planeBellmanInitValue_add_planeCumTVError {n : ℕ}
    (P : PlaneGrowthLaw) (Q : PlaneAffineForecast n) :
    planeOptOn P n ≤ planeBellmanInitValue Q + planeCumTVError n P Q.toPlaneGrowthLaw := by
  rw [planeOptOn_eq_planeOptContValue, ← planeSuffixTVError_one_eq_planeCumTVError]
  by_cases hn : 1 ≤ n
  · have h := planeOptContValue_le_planeBellmanValue_add_planeSuffixTVError
      P Q le_rfl hn initPlaneHistory Finset.univ
    rwa [planeBellmanValue_one_univ] at h
  · have hn1 : n ≤ 1 := by omega
    rw [planeOptContValue_of_le _ hn1, planeSuffixTVError_of_le _ _ hn1,
      planeBellmanInitValue_def, planeBellmanC_of_le Q hn1, planeBellmanB_of_le Q hn1]
    norm_num

/-- Lower model-error bound on the expected matching cardinality of `planeThresholdPolicy Q`. -/
theorem planeBellmanInitValue_sub_planeCumTVError_le_planeExpectedMatchingCard_planeThresholdPolicy
    {n : ℕ} (P : PlaneGrowthLaw) (Q : PlaneAffineForecast n) :
    planeBellmanInitValue Q - planeCumTVError n P Q.toPlaneGrowthLaw ≤
      planeExpectedMatchingCard P (planeThresholdPolicy Q) n := by
  rw [planeExpectedMatchingCard_def, ← planeSuffixTVError_one_eq_planeCumTVError]
  by_cases hn : 1 ≤ n
  · have h :=
      planeBellmanValue_sub_planeSuffixTVError_le_planePolicyContValue_planeThresholdPolicy
        P Q le_rfl hn initPlaneHistory Finset.univ
    rwa [planeBellmanValue_one_univ] at h
  · have hn1 : n ≤ 1 := by omega
    rw [planePolicyContValue_of_le _ _ hn1, planeSuffixTVError_of_le _ _ hn1,
      planeBellmanInitValue_def, planeBellmanC_of_le Q hn1, planeBellmanB_of_le Q hn1]
    norm_num

/-- Global model-error regret bound in the rooted plane-oriented convention:
`planeOnlineRegret n P Q ≤ 2 * planeCumTVError n P Q.toPlaneGrowthLaw`. -/
theorem planeOnlineRegret_le_two_mul_planeCumTVError {n : ℕ} (P : PlaneGrowthLaw)
    (Q : PlaneAffineForecast n) :
    planeOnlineRegret n P Q ≤ 2 * planeCumTVError n P Q.toPlaneGrowthLaw := by
  rw [planeOnlineRegret_def, planeOptOn_eq_planeOptContValue, planeExpectedMatchingCard_def,
    ← planeSuffixTVError_one_eq_planeCumTVError]
  by_cases hn : 1 ≤ n
  · exact
      planeOptContValue_sub_planePolicyContValue_planeThresholdPolicy_le_two_mul_planeSuffixTVError
        P Q le_rfl hn initPlaneHistory Finset.univ
  · have hn1 : n ≤ 1 := by omega
    rw [planeOptContValue_of_le _ hn1, planePolicyContValue_of_le _ _ hn1,
      planeSuffixTVError_of_le _ _ hn1]
    norm_num

end Papers.arxiv_2609_40077

end
