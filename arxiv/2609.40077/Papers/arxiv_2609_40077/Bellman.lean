module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Gałązka and Hanna Wdowicka, "Robust and Learned Online Matching in Growing Trees",
arXiv:2609.40077 (v1), https://arxiv.org/abs/2609.40077v1. Original paper copyright (c) 2026
Marek Gałązka and Hanna Wdowicka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_40077.RandPolicies

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
# Separable Bellman Representation and Threshold Policy Optimality

This module formalizes the separable backward Bellman representation, monotonicity and prefix
threshold properties, and optimal oracle-policy realization for deterministic affine attachment
forecasts from Section 2 (`prop:bellman`, `eq:value`--`eq:initial`) of Gałązka and Wdowicka,
*Robust and Learned Online Matching in Growing Trees* (`arXiv:2609.40077v1`).

## Main declarations

* `Papers.arxiv_2609_40077.bellmanB`, `Papers.arxiv_2609_40077.bellmanC`,
  `Papers.arxiv_2609_40077.bellmanValue`, `Papers.arxiv_2609_40077.bellmanInitValue`:
  backward Bellman vertex prices `b_t^Q(d)`, base constants `c_t^Q`, separable continuation values
  `V_t^Q(T_t, U)`, and initial value `V_{\mathrm{init}}^Q`.
* `Papers.arxiv_2609_40077.bellmanB_nonneg`, `Papers.arxiv_2609_40077.bellmanB_le_one`,
  `Papers.arxiv_2609_40077.bellmanB_mono`: unit-interval bounds and degree monotonicity of
  `b_t^Q`.
* `Papers.arxiv_2609_40077.thresholdPolicy`, `Papers.arxiv_2609_40077.acceptThreshold`,
  `Papers.arxiv_2609_40077.thresholdPolicy_accept_prefix`,
  `Papers.arxiv_2609_40077.le_acceptThreshold_iff`: canonical threshold policy `\pi_Q` and its
  stored downward-closed degree prefix threshold.
* `Papers.arxiv_2609_40077.onlineRegret`: expected online regret `\mathrm{Reg}_n(P, Q)` against
  the randomized oracle benchmark `optOn P n`.
* `Papers.arxiv_2609_40077.optContValue_toGrowthLaw_eq_bellmanValue`,
  `Papers.arxiv_2609_40077.policyContValue_thresholdPolicy_eq_bellmanValue`,
  `Papers.arxiv_2609_40077.expectedMatchingCard_thresholdPolicy_eq_bellmanInitValue`,
  `Papers.arxiv_2609_40077.optOn_toGrowthLaw_eq_bellmanInitValue`: exact Bellman representation
  and optimality of `thresholdPolicy Q` under `Q.toGrowthLaw`.

## Source correspondence

* `\label{prop:bellman}` (Proposition 2.2), `\label{eq:value}`--`\label{eq:initial}`:
  `bellmanB`, `bellmanC`, `bellmanValue`, `bellmanInitValue`, `thresholdPolicy`,
  `acceptThreshold`, `thresholdPolicy_accept_prefix`, `optContValue_toGrowthLaw_eq_bellmanValue`,
  `policyContValue_thresholdPolicy_eq_bellmanValue`,
  `expectedMatchingCard_thresholdPolicy_eq_bellmanInitValue`,
  `optOn_toGrowthLaw_eq_bellmanInitValue`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_40077

/-! ### 1. Separable Bellman coefficients, continuation values, and threshold policy -/

/-- Backward Bellman vertex price `b_t^Q(d)` under an affine forecast `Q : AffineForecast n`. -/
noncomputable def bellmanB {n : ℕ} (Q : AffineForecast n) (t d : ℕ) : ℝ :=
  if t < n then
    (1 - Q.kernel t d) * bellmanB Q (t + 1) d +
      Q.kernel t d * max (bellmanB Q (t + 1) (d + 1)) (1 - bellmanB Q (t + 1) 1)
  else 0
termination_by n - t

/-- Backward Bellman base constant `c_t^Q` under an affine forecast `Q : AffineForecast n`. -/
noncomputable def bellmanC {n : ℕ} (Q : AffineForecast n) (t : ℕ) : ℝ :=
  if t < n then bellmanC Q (t + 1) + bellmanB Q (t + 1) 1 else 0
termination_by n - t

@[simp]
theorem bellmanB_of_le {n : ℕ} (Q : AffineForecast n) {t : ℕ} (hnt : n ≤ t) (d : ℕ) :
    bellmanB Q t d = 0 := by
  rw [bellmanB, ite_eq_right_iff.mpr (fun hlt ↦ (not_lt_of_ge hnt hlt).elim)]

/-- The Bellman vertex price `bellmanB Q n d` at the terminal horizon `n` is `0`. -/
theorem bellmanB_self {n : ℕ} (Q : AffineForecast n) (d : ℕ) :
    bellmanB Q n d = 0 :=
  bellmanB_of_le Q le_rfl d

theorem bellmanB_of_lt {n : ℕ} (Q : AffineForecast n) {t : ℕ} (htn : t < n) (d : ℕ) :
    bellmanB Q t d =
      (1 - Q.kernel t d) * bellmanB Q (t + 1) d +
        Q.kernel t d * max (bellmanB Q (t + 1) (d + 1)) (1 - bellmanB Q (t + 1) 1) := by
  conv_lhs => rw [bellmanB]
  exact ite_eq_left_iff.mpr (fun hnot ↦ (hnot htn).elim)

@[simp]
theorem bellmanC_of_le {n : ℕ} (Q : AffineForecast n) {t : ℕ} (hnt : n ≤ t) :
    bellmanC Q t = 0 := by
  rw [bellmanC, ite_eq_right_iff.mpr (fun hlt ↦ (not_lt_of_ge hnt hlt).elim)]

/-- The Bellman base constant `bellmanC Q n` at the terminal horizon `n` is `0`. -/
theorem bellmanC_self {n : ℕ} (Q : AffineForecast n) :
    bellmanC Q n = 0 :=
  bellmanC_of_le Q le_rfl

theorem bellmanC_of_lt {n : ℕ} (Q : AffineForecast n) {t : ℕ} (htn : t < n) :
    bellmanC Q t = bellmanC Q (t + 1) + bellmanB Q (t + 1) 1 := by
  conv_lhs => rw [bellmanC]
  exact ite_eq_left_iff.mpr (fun hnot ↦ (hnot htn).elim)

/-- Separable Bellman continuation value `V_t^Q(T_t, U) = c_t + ∑_{v ∈ U} b_t(d_t(v))`. -/
noncomputable def bellmanValue {n : ℕ} (Q : AffineForecast n) (t : ℕ) (h : TreeHistory t)
    (U : Finset (Fin t)) : ℝ :=
  bellmanC Q t + ∑ v ∈ U, bellmanB Q t (deg h v)

theorem bellmanValue_def {n : ℕ} (Q : AffineForecast n) (t : ℕ) (h : TreeHistory t)
    (U : Finset (Fin t)) :
    bellmanValue Q t h U = bellmanC Q t + ∑ v ∈ U, bellmanB Q t (deg h v) := by
  unfold bellmanValue; rfl

@[simp]
theorem bellmanValue_of_le {n : ℕ} (Q : AffineForecast n) {t : ℕ} (hnt : n ≤ t)
    (h : TreeHistory t) (U : Finset (Fin t)) :
    bellmanValue Q t h U = 0 := by
  simp [bellmanValue_def, hnt]

/-- The separable Bellman continuation value at the terminal horizon `n` is `0`. -/
theorem bellmanValue_self {n : ℕ} (Q : AffineForecast n)
    (h : TreeHistory n) (U : Finset (Fin n)) :
    bellmanValue Q n h U = 0 :=
  bellmanValue_of_le Q le_rfl h U

/-- Initial Bellman value `V_{\mathrm{init}}^Q = c_2 + \max\{1, 2 b_2(1)\}` at time `2`. -/
noncomputable def bellmanInitValue {n : ℕ} (Q : AffineForecast n) : ℝ :=
  bellmanC Q 2 + max 1 (2 * bellmanB Q 2 1)

theorem bellmanInitValue_def {n : ℕ} (Q : AffineForecast n) :
    bellmanInitValue Q = bellmanC Q 2 + max 1 (2 * bellmanB Q 2 1) := by
  unfold bellmanInitValue; rfl

/-- Canonical threshold policy `π_Q` for an affine forecast `Q : AffineForecast n`, accepting a
feasible arrival at step `t` iff `b_{t+1}(d_t(v) + 1) + b_{t+1}(1) ≤ 1` and accepting the seed edge
iff `2 b_2(1) ≤ 1`. -/
noncomputable def thresholdPolicy {n : ℕ} (Q : AffineForecast n) : OnlinePolicy where
  seedProb := if 2 * bellmanB Q 2 1 ≤ 1 then 1 else 0
  seedProb_nonneg := by split_ifs <;> norm_num
  seedProb_le_one := by split_ifs <;> norm_num
  acceptProb t h _ v :=
    if bellmanB Q (t + 1) (deg h v + 1) + bellmanB Q (t + 1) 1 ≤ 1 then 1 else 0
  acceptProb_nonneg _ _ _ _ := by split_ifs <;> norm_num
  acceptProb_le_one _ _ _ _ := by split_ifs <;> norm_num

@[simp]
theorem thresholdPolicy_seedProb {n : ℕ} (Q : AffineForecast n) :
    (thresholdPolicy Q).seedProb = if 2 * bellmanB Q 2 1 ≤ 1 then 1 else 0 := by
  unfold thresholdPolicy; rfl

@[simp]
theorem thresholdPolicy_acceptProb {n : ℕ} (Q : AffineForecast n) (t : ℕ)
    (h : TreeHistory t) (U : Finset (Fin t)) (v : Fin t) :
    (thresholdPolicy Q).acceptProb t h U v =
      if bellmanB Q (t + 1) (deg h v + 1) + bellmanB Q (t + 1) 1 ≤ 1 then 1 else 0 := by
  unfold thresholdPolicy; rfl

/-- Stored degree acceptance threshold at step `t`: the count of legal degrees `1 ≤ d < t`
satisfying the acceptance inequality `b_{t+1}(d + 1) + b_{t+1}(1) ≤ 1` (equivalently, the largest
accepted legal degree, or `0` if none is accepted). -/
noncomputable def acceptThreshold {n : ℕ} (Q : AffineForecast n) (t : ℕ) : ℕ := by
  classical
  exact ((Finset.Ico 1 t).filter
    (fun d ↦ bellmanB Q (t + 1) (d + 1) + bellmanB Q (t + 1) 1 ≤ 1)).card

theorem acceptThreshold_def {n : ℕ} (Q : AffineForecast n) (t : ℕ) :
    acceptThreshold Q t =
      by classical exact ((Finset.Ico 1 t).filter
        (fun d ↦ bellmanB Q (t + 1) (d + 1) + bellmanB Q (t + 1) 1 ≤ 1)).card := by
  unfold acceptThreshold; rfl

/-- Expected online regret
`\mathrm{Reg}_n(P, Q) = \mathrm{OPT}_{\mathrm{on}}(P) - \mathbb{E}_P |M_n^{\pi_Q}|`
of `thresholdPolicy Q` under the true growth law `P`. -/
noncomputable def onlineRegret (n : ℕ) (P : GrowthLaw) (Q : AffineForecast n) : ℝ :=
  optOn P n - expectedMatchingCard P (thresholdPolicy Q) n

theorem onlineRegret_def (n : ℕ) (P : GrowthLaw) (Q : AffineForecast n) :
    onlineRegret n P Q = optOn P n - expectedMatchingCard P (thresholdPolicy Q) n := by
  unfold onlineRegret; rfl

/-! ### 2. Bounds, monotonicity, and degree-prefix threshold structure -/

section BellmanProperties

variable {n : ℕ} (Q : AffineForecast n)

private lemma bellmanB_bounds_aux (t : ℕ) (ht2 : 2 ≤ t) (htn : t ≤ n)
    (d : ℕ) (hd1 : 1 ≤ d) (hdt : d < t) :
    0 ≤ bellmanB Q t d ∧ bellmanB Q t d ≤ 1 := by
  rcases eq_or_lt_of_le htn with rfl | hlt
  · simp
  · have hbd := bellmanB_bounds_aux (t + 1) (Nat.le_succ_of_le ht2)
      (Nat.succ_le_of_lt hlt) d hd1 (Nat.lt_succ_of_lt hdt)
    have hbd1 := bellmanB_bounds_aux (t + 1) (Nat.le_succ_of_le ht2)
      (Nat.succ_le_of_lt hlt) (d + 1) (by omega) (Nat.succ_lt_succ hdt)
    have hb1 := bellmanB_bounds_aux (t + 1) (Nat.le_succ_of_le ht2)
      (Nat.succ_le_of_lt hlt) 1 le_rfl (by omega)
    have hq0 := Q.kernel_nonneg ht2 hlt hd1 hdt
    have hq1 := Q.kernel_le_one ht2 hlt hd1 hdt
    have hmax0 : 0 ≤ max (bellmanB Q (t + 1) (d + 1)) (1 - bellmanB Q (t + 1) 1) :=
      le_trans hbd1.1 (le_max_left _ _)
    have hmax1 : max (bellmanB Q (t + 1) (d + 1)) (1 - bellmanB Q (t + 1) 1) ≤ 1 :=
      max_le hbd1.2 (by linarith)
    rw [bellmanB_of_lt Q hlt]
    constructor <;> nlinarith
termination_by n - t

/-- Every Bellman vertex price `bellmanB Q t d` on legal degree `1 ≤ d < t` is nonnegative. -/
theorem bellmanB_nonneg {t d : ℕ} (ht2 : 2 ≤ t) (htn : t ≤ n) (hd1 : 1 ≤ d) (hdt : d < t) :
    0 ≤ bellmanB Q t d :=
  (bellmanB_bounds_aux Q t ht2 htn d hd1 hdt).1

/-- Every Bellman vertex price `bellmanB Q t d` on legal degree `1 ≤ d < t` is at most `1`. -/
theorem bellmanB_le_one {t d : ℕ} (ht2 : 2 ≤ t) (htn : t ≤ n) (hd1 : 1 ≤ d) (hdt : d < t) :
    bellmanB Q t d ≤ 1 :=
  (bellmanB_bounds_aux Q t ht2 htn d hd1 hdt).2

/-- The Bellman vertex price `bellmanB Q t d` is nondecreasing in the degree `d`. -/
theorem bellmanB_mono {t d₁ d₂ : ℕ} (ht2 : 2 ≤ t) (htn : t ≤ n)
    (hd1 : 1 ≤ d₁) (hdd : d₁ ≤ d₂) (hd2 : d₂ < t) :
    bellmanB Q t d₁ ≤ bellmanB Q t d₂ := by
  rcases eq_or_lt_of_le htn with rfl | hlt
  · simp
  · rw [bellmanB_of_lt Q hlt d₁, bellmanB_of_lt Q hlt d₂]
    have ht2' : 2 ≤ t + 1 := Nat.le_succ_of_le ht2
    have htn' : t + 1 ≤ n := Nat.succ_le_of_lt hlt
    have hA : bellmanB Q (t + 1) d₁ ≤ bellmanB Q (t + 1) d₂ :=
      bellmanB_mono ht2' htn' hd1 hdd (Nat.lt_succ_of_lt hd2)
    have hA_succ : bellmanB Q (t + 1) (d₁ + 1) ≤ bellmanB Q (t + 1) (d₂ + 1) :=
      bellmanB_mono ht2' htn' (by omega) (Nat.succ_le_succ hdd) (Nat.succ_lt_succ hd2)
    have hB : max (bellmanB Q (t + 1) (d₁ + 1)) (1 - bellmanB Q (t + 1) 1) ≤
        max (bellmanB Q (t + 1) (d₂ + 1)) (1 - bellmanB Q (t + 1) 1) :=
      max_le_max hA_succ le_rfl
    have hAB : bellmanB Q (t + 1) d₁ ≤
        max (bellmanB Q (t + 1) (d₁ + 1)) (1 - bellmanB Q (t + 1) 1) := by
      refine le_trans ?_ (le_max_left _ _)
      exact bellmanB_mono ht2' htn' hd1 (Nat.le_succ d₁)
        (Nat.succ_lt_succ (lt_of_le_of_lt hdd hd2))
    have hq_mono : Q.kernel t d₁ ≤ Q.kernel t d₂ := Q.kernel_mono ht2 hlt hdd
    have hq2_nonneg : 0 ≤ Q.kernel t d₂ := Q.kernel_nonneg ht2 hlt (le_trans hd1 hdd) hd2
    have hq2_le : Q.kernel t d₂ ≤ 1 := Q.kernel_le_one ht2 hlt (le_trans hd1 hdd) hd2
    nlinarith
termination_by n - t

/-- Prefix property of the acceptance set: if `thresholdPolicy Q` accepts a parent of legal degree
`d₂ < t` at step `t < n`, then it accepts every parent of smaller degree `1 ≤ d₁ ≤ d₂`. -/
theorem thresholdPolicy_accept_prefix {t d₁ d₂ : ℕ} (htn : t + 1 ≤ n)
    (hd₁ : 1 ≤ d₁) (hdd : d₁ ≤ d₂) (hd₂ : d₂ < t)
    (hacc : bellmanB Q (t + 1) (d₂ + 1) + bellmanB Q (t + 1) 1 ≤ 1) :
    bellmanB Q (t + 1) (d₁ + 1) + bellmanB Q (t + 1) 1 ≤ 1 := by
  have hmono : bellmanB Q (t + 1) (d₁ + 1) ≤ bellmanB Q (t + 1) (d₂ + 1) :=
    bellmanB_mono Q (by omega) htn (by omega) (Nat.succ_le_succ hdd) (by omega)
  linarith

theorem acceptThreshold_le {t : ℕ} : acceptThreshold Q t ≤ t - 1 := by
  classical
  rw [acceptThreshold_def]
  calc
    ((Finset.Ico 1 t).filter _).card ≤ (Finset.Ico 1 t).card := Finset.card_filter_le _ _
    _ = t - 1 := Nat.card_Ico 1 t

/-- A legal parent degree `1 ≤ d < t` satisfies the Bellman acceptance criterion at step `t < n`
if and only if `d ≤ acceptThreshold Q t`. -/
theorem le_acceptThreshold_iff {t d : ℕ} (htn : t + 1 ≤ n) (hd1 : 1 ≤ d) (hdt : d < t) :
    d ≤ acceptThreshold Q t ↔
      bellmanB Q (t + 1) (d + 1) + bellmanB Q (t + 1) 1 ≤ 1 := by
  classical
  rw [acceptThreshold_def]
  constructor
  · intro hdle
    by_contra hnot
    have hsub : (Finset.Ico 1 t).filter
        (fun x ↦ bellmanB Q (t + 1) (x + 1) + bellmanB Q (t + 1) 1 ≤ 1) ⊆ Finset.Ico 1 d := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
      refine ⟨hx.1.1, ?_⟩
      by_contra hxd
      have hdx : d ≤ x := le_of_not_gt hxd
      exact hnot (thresholdPolicy_accept_prefix Q htn hd1 hdx hx.1.2 hx.2)
    have hcard :
        ((Finset.Ico 1 t).filter
          (fun x ↦ bellmanB Q (t + 1) (x + 1) + bellmanB Q (t + 1) 1 ≤ 1)).card ≤ d - 1 := by
      calc
        ((Finset.Ico 1 t).filter _).card ≤ (Finset.Ico 1 d).card := Finset.card_le_card hsub
        _ = d - 1 := Nat.card_Ico 1 d
    omega
  · intro hacc
    have hsub : Finset.Ico 1 (d + 1) ⊆ (Finset.Ico 1 t).filter
        (fun x ↦ bellmanB Q (t + 1) (x + 1) + bellmanB Q (t + 1) 1 ≤ 1) := by
      intro x hx
      simp only [Finset.mem_Ico, Finset.mem_filter] at hx ⊢
      exact ⟨⟨hx.1, by omega⟩,
        thresholdPolicy_accept_prefix Q htn hx.1 (Nat.lt_succ_iff.mp hx.2) hdt hacc⟩
    have hcard : d ≤
        ((Finset.Ico 1 t).filter
          (fun x ↦ bellmanB Q (t + 1) (x + 1) + bellmanB Q (t + 1) 1 ≤ 1)).card := by
      calc
        d = (Finset.Ico 1 (d + 1)).card := by rw [Nat.card_Ico]; omega
        _ ≤ ((Finset.Ico 1 t).filter _).card := Finset.card_le_card hsub
    exact hcard

/-- The threshold policy `thresholdPolicy Q` accepts a feasible arrival at `(t, h, U, v)` for
`2 ≤ t < n` if and only if `deg h v ≤ acceptThreshold Q t`. -/
theorem thresholdPolicy_acceptProb_eq_ite_le_acceptThreshold {t : ℕ} (ht2 : 2 ≤ t) (htn : t < n)
    (h : TreeHistory t) (U : Finset (Fin t)) (v : Fin t) :
    (thresholdPolicy Q).acceptProb t h U v = if deg h v ≤ acceptThreshold Q t then 1 else 0 := by
  rw [thresholdPolicy_acceptProb]
  exact ite_congr
    (propext (le_acceptThreshold_iff Q htn (deg_pos ht2 h v) (deg_lt ht2 h v)).symm)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-! ### 3. Exact Bellman representation and optimality of `thresholdPolicy` -/

/-- Next-step Bellman value when the selected parent `v` is already matched (`v ∉ U`). -/
theorem bellmanValue_extendHistory_reject_of_notMem {t : ℕ} (ht2 : 2 ≤ t)
    (h : TreeHistory t) (U : Finset (Fin t)) {v : Fin t} (hv : v ∉ U) :
    bellmanValue Q (t + 1) (extendHistory h v) (rejectUnmatched U) =
      bellmanC Q (t + 1) + bellmanB Q (t + 1) 1 + ∑ u ∈ U, bellmanB Q (t + 1) (deg h u) := by
  rw [bellmanValue_def, sum_rejectUnmatched, deg_extendHistory_last ht2]
  have hsum : ∑ u ∈ U, bellmanB Q (t + 1) (deg (extendHistory h v) u.castSucc) =
      ∑ u ∈ U, bellmanB Q (t + 1) (deg h u) := by
    refine Finset.sum_congr rfl (fun u hu ↦ ?_)
    have huv : u ≠ v := fun hEq ↦ hv (hEq ▸ hu)
    simp [deg_extendHistory_castSucc ht2, huv]
  rw [hsum]; ring

/-- Next-step Bellman value when the arrival at an unmatched parent `v ∈ U` is rejected. -/
theorem bellmanValue_extendHistory_reject_of_mem {t : ℕ} (ht2 : 2 ≤ t)
    (h : TreeHistory t) (U : Finset (Fin t)) {v : Fin t} (hv : v ∈ U) :
    bellmanValue Q (t + 1) (extendHistory h v) (rejectUnmatched U) =
      bellmanC Q (t + 1) + bellmanB Q (t + 1) 1 +
        (∑ u ∈ U, bellmanB Q (t + 1) (deg h u)) +
        bellmanB Q (t + 1) (deg h v + 1) - bellmanB Q (t + 1) (deg h v) := by
  rw [bellmanValue_def, sum_rejectUnmatched, deg_extendHistory_last ht2]
  have hpoint : ∀ u ∈ U,
      bellmanB Q (t + 1) (deg (extendHistory h v) u.castSucc) =
        bellmanB Q (t + 1) (deg h u) +
          if u = v then bellmanB Q (t + 1) (deg h v + 1) - bellmanB Q (t + 1) (deg h v)
          else 0 := by
    intro u _; rw [deg_extendHistory_castSucc ht2]
    by_cases huv : u = v <;> simp [huv]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq' U v,
    ite_eq_left_iff.mpr (fun hnot ↦ (hnot hv).elim)]
  ring

/-- Immediate reward plus next-step Bellman value when the arrival at `v ∈ U` is accepted. -/
theorem one_add_bellmanValue_extendHistory_accept_of_mem {t : ℕ} (ht2 : 2 ≤ t)
    (h : TreeHistory t) (U : Finset (Fin t)) {v : Fin t} (hv : v ∈ U) :
    1 + bellmanValue Q (t + 1) (extendHistory h v) (acceptUnmatched U v) =
      bellmanC Q (t + 1) + bellmanB Q (t + 1) 1 +
        (∑ u ∈ U, bellmanB Q (t + 1) (deg h u)) +
        1 - bellmanB Q (t + 1) 1 - bellmanB Q (t + 1) (deg h v) := by
  rw [bellmanValue_def, ← Finset.sum_erase_add U _ hv, acceptUnmatched_def, Finset.sum_map]
  have hsum :
      ∑ u ∈ U.erase v, bellmanB Q (t + 1) (deg (extendHistory h v) (Fin.castSuccEmb u)) =
      ∑ u ∈ U.erase v, bellmanB Q (t + 1) (deg h u) := by
    refine Finset.sum_congr rfl (fun u hu ↦ ?_)
    have huv : u ≠ v := (Finset.mem_erase.mp hu).1
    simp [deg_extendHistory_castSucc ht2, huv]
  rw [hsum]; ring

/-- On every unmatched parent `v ∈ U`, the action chosen by `thresholdPolicy Q` attains the maximum
of immediate reward plus next-step `bellmanValue`. -/
theorem thresholdPolicy_action_eq_max {t : ℕ} (ht2 : 2 ≤ t)
    (h : TreeHistory t) (U : Finset (Fin t)) {v : Fin t} (hv : v ∈ U) :
    (thresholdPolicy Q).acceptProb t h U v *
        (1 + bellmanValue Q (t + 1) (extendHistory h v) (acceptUnmatched U v)) +
      (1 - (thresholdPolicy Q).acceptProb t h U v) *
        bellmanValue Q (t + 1) (extendHistory h v) (rejectUnmatched U) =
      max (1 + bellmanValue Q (t + 1) (extendHistory h v) (acceptUnmatched U v))
        (bellmanValue Q (t + 1) (extendHistory h v) (rejectUnmatched U)) := by
  rw [thresholdPolicy_acceptProb,
    one_add_bellmanValue_extendHistory_accept_of_mem Q ht2 h U hv,
    bellmanValue_extendHistory_reject_of_mem Q ht2 h U hv]
  by_cases hcond : bellmanB Q (t + 1) (deg h v + 1) + bellmanB Q (t + 1) 1 ≤ 1
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hcond).elim), one_mul, sub_self, zero_mul, add_zero,
      max_eq_left]; linarith
  · rw [ite_eq_right_iff.mpr (fun hmem ↦ (hcond hmem).elim), zero_mul, sub_zero, one_mul, zero_add,
      max_eq_right]; linarith

/-- One-step Bellman expectation identity under `Q.kernel t (deg h v)`. -/
theorem sum_kernel_max_bellmanValue {t : ℕ} (ht2 : 2 ≤ t) (htn : t < n)
    (h : TreeHistory t) (U : Finset (Fin t)) :
    ∑ v : Fin t, Q.kernel t (deg h v) *
      (if v ∈ U then
        max (1 + bellmanValue Q (t + 1) (extendHistory h v) (acceptUnmatched U v))
          (bellmanValue Q (t + 1) (extendHistory h v) (rejectUnmatched U))
      else
        bellmanValue Q (t + 1) (extendHistory h v) (rejectUnmatched U)) =
      bellmanValue Q t h U := by
  have hpoint : ∀ v : Fin t,
      (if v ∈ U then
        max (1 + bellmanValue Q (t + 1) (extendHistory h v) (acceptUnmatched U v))
          (bellmanValue Q (t + 1) (extendHistory h v) (rejectUnmatched U))
      else
        bellmanValue Q (t + 1) (extendHistory h v) (rejectUnmatched U)) =
      (bellmanC Q (t + 1) + bellmanB Q (t + 1) 1 + ∑ u ∈ U, bellmanB Q (t + 1) (deg h u)) +
        if v ∈ U then
          max (bellmanB Q (t + 1) (deg h v + 1)) (1 - bellmanB Q (t + 1) 1) -
            bellmanB Q (t + 1) (deg h v)
        else 0 := by
    intro v
    by_cases hv : v ∈ U
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hv).elim),
        ite_eq_left_iff.mpr (fun hnot ↦ (hnot hv).elim),
        one_add_bellmanValue_extendHistory_accept_of_mem Q ht2 h U hv,
        bellmanValue_extendHistory_reject_of_mem Q ht2 h U hv]
      rcases le_total (1 - bellmanB Q (t + 1) 1) (bellmanB Q (t + 1) (deg h v + 1)) with hle | hle
      · rw [max_eq_right (by linarith), max_eq_left hle]; ring
      · rw [max_eq_left (by linarith), max_eq_right hle]; ring
    · rw [ite_eq_right_iff.mpr (fun hmem ↦ (hv hmem).elim),
        ite_eq_right_iff.mpr (fun hmem ↦ (hv hmem).elim),
        bellmanValue_extendHistory_reject_of_notMem Q ht2 h U hv, add_zero]
  simp_rw [hpoint, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    Q.sum_kernel_deg ht2 htn h, one_mul, mul_ite, mul_zero, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [bellmanValue_def, bellmanC_of_lt Q htn]
  have hUsum :
      (∑ u ∈ U, bellmanB Q (t + 1) (deg h u)) +
        ∑ v ∈ U, Q.kernel t (deg h v) *
          (max (bellmanB Q (t + 1) (deg h v + 1)) (1 - bellmanB Q (t + 1) 1) -
            bellmanB Q (t + 1) (deg h v)) =
      ∑ v ∈ U, bellmanB Q t (deg h v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ ↦ ?_)
    rw [bellmanB_of_lt Q htn (deg h v)]; ring
  linarith

/-- Under `Q.toGrowthLaw`, the optimal continuation value `optContValue` admits the separable
Bellman representation `bellmanValue Q t h U`. -/
theorem optContValue_toGrowthLaw_eq_bellmanValue {t : ℕ} (ht2 : 2 ≤ t) (htn : t ≤ n)
    (h : TreeHistory t) (U : Finset (Fin t)) :
    optContValue Q.toGrowthLaw n t h U = bellmanValue Q t h U := by
  rcases eq_or_lt_of_le htn with rfl | hlt
  · simp
  · rw [optContValue_of_lt Q.toGrowthLaw hlt]
    have hcongr : ∀ v : Fin t,
        Q.toGrowthLaw.parentProb t h v *
          (if v ∈ U then
            max (1 + optContValue Q.toGrowthLaw n (t + 1) (extendHistory h v) (acceptUnmatched U v))
              (optContValue Q.toGrowthLaw n (t + 1) (extendHistory h v) (rejectUnmatched U))
          else optContValue Q.toGrowthLaw n (t + 1) (extendHistory h v) (rejectUnmatched U)) =
        Q.kernel t (deg h v) *
          (if v ∈ U then
            max (1 + bellmanValue Q (t + 1) (extendHistory h v) (acceptUnmatched U v))
              (bellmanValue Q (t + 1) (extendHistory h v) (rejectUnmatched U))
          else bellmanValue Q (t + 1) (extendHistory h v) (rejectUnmatched U)) := by
      intro v; rw [Q.toGrowthLaw_parentProb ht2 hlt]
      have ht2' : 2 ≤ t + 1 := Nat.le_succ_of_le ht2
      have htn' : t + 1 ≤ n := Nat.succ_le_of_lt hlt
      rw [optContValue_toGrowthLaw_eq_bellmanValue ht2' htn'
          (extendHistory h v) (acceptUnmatched U v),
        optContValue_toGrowthLaw_eq_bellmanValue ht2' htn'
          (extendHistory h v) (rejectUnmatched U)]
    simp_rw [hcongr]; exact sum_kernel_max_bellmanValue Q ht2 hlt h U
termination_by n - t

/-- Under `Q.toGrowthLaw`, the threshold policy `thresholdPolicy Q` achieves the optimal Bellman
continuation value `bellmanValue Q t h U` from every legal state. -/
theorem policyContValue_thresholdPolicy_eq_bellmanValue {t : ℕ} (ht2 : 2 ≤ t) (htn : t ≤ n)
    (h : TreeHistory t) (U : Finset (Fin t)) :
    policyContValue Q.toGrowthLaw (thresholdPolicy Q) n t h U = bellmanValue Q t h U := by
  rcases eq_or_lt_of_le htn with rfl | hlt
  · simp
  · rw [policyContValue_of_lt Q.toGrowthLaw (thresholdPolicy Q) hlt]
    have hcongr : ∀ v : Fin t,
        Q.toGrowthLaw.parentProb t h v *
          (if v ∈ U then
            (thresholdPolicy Q).acceptProb t h U v *
                (1 + policyContValue Q.toGrowthLaw (thresholdPolicy Q) n (t + 1)
                  (extendHistory h v) (acceptUnmatched U v)) +
              (1 - (thresholdPolicy Q).acceptProb t h U v) *
                policyContValue Q.toGrowthLaw (thresholdPolicy Q) n (t + 1)
                  (extendHistory h v) (rejectUnmatched U)
          else policyContValue Q.toGrowthLaw (thresholdPolicy Q) n (t + 1)
            (extendHistory h v) (rejectUnmatched U)) =
        Q.kernel t (deg h v) *
          (if v ∈ U then
            max (1 + bellmanValue Q (t + 1) (extendHistory h v) (acceptUnmatched U v))
              (bellmanValue Q (t + 1) (extendHistory h v) (rejectUnmatched U))
          else bellmanValue Q (t + 1) (extendHistory h v) (rejectUnmatched U)) := by
      intro v; rw [Q.toGrowthLaw_parentProb ht2 hlt]
      have ht2' : 2 ≤ t + 1 := Nat.le_succ_of_le ht2
      have htn' : t + 1 ≤ n := Nat.succ_le_of_lt hlt
      rw [policyContValue_thresholdPolicy_eq_bellmanValue ht2' htn'
          (extendHistory h v) (acceptUnmatched U v),
        policyContValue_thresholdPolicy_eq_bellmanValue ht2' htn'
          (extendHistory h v) (rejectUnmatched U)]
      congr 1; split_ifs with hv
      · exact thresholdPolicy_action_eq_max Q ht2 h U hv
      · rfl
    simp_rw [hcongr]; exact sum_kernel_max_bellmanValue Q ht2 hlt h U
termination_by n - t

@[simp]
theorem bellmanValue_two_empty :
    bellmanValue Q 2 initHistory ∅ = bellmanC Q 2 := by
  simp [bellmanValue_def]

@[simp]
theorem bellmanValue_two_univ :
    bellmanValue Q 2 initHistory Finset.univ = bellmanC Q 2 + 2 * bellmanB Q 2 1 := by
  simp only [bellmanValue_def, Fin.sum_univ_two, deg_initHistory]
  ring

/-- Under `Q.toGrowthLaw`, the expected matching cardinality of `thresholdPolicy Q` equals
`bellmanInitValue Q`. -/
theorem expectedMatchingCard_thresholdPolicy_eq_bellmanInitValue (hn : 2 ≤ n) :
    expectedMatchingCard Q.toGrowthLaw (thresholdPolicy Q) n = bellmanInitValue Q := by
  rw [expectedMatchingCard_def _ _ hn, bellmanInitValue_def]
  rw [policyContValue_thresholdPolicy_eq_bellmanValue Q le_rfl hn initHistory ∅,
    policyContValue_thresholdPolicy_eq_bellmanValue Q le_rfl hn initHistory Finset.univ,
    bellmanValue_two_empty, bellmanValue_two_univ, thresholdPolicy_seedProb]
  by_cases hcond : 2 * bellmanB Q 2 1 ≤ 1
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hcond).elim), max_eq_left hcond]; ring
  · rw [ite_eq_right_iff.mpr (fun hmem ↦ (hcond hmem).elim), max_eq_right (le_of_not_ge hcond)]
    ring

/-- Under `Q.toGrowthLaw`, the online oracle benchmark `optOn Q.toGrowthLaw n` equals
`bellmanInitValue Q`. -/
theorem optOn_toGrowthLaw_eq_bellmanInitValue (hn : 2 ≤ n) :
    optOn Q.toGrowthLaw n = bellmanInitValue Q := by
  rw [optOn_eq_optInitValue hn, optInitValue_def _ hn, bellmanInitValue_def]
  rw [optContValue_toGrowthLaw_eq_bellmanValue Q le_rfl hn initHistory ∅,
    optContValue_toGrowthLaw_eq_bellmanValue Q le_rfl hn initHistory Finset.univ,
    bellmanValue_two_empty, bellmanValue_two_univ]
  rcases le_total (1 : ℝ) (2 * bellmanB Q 2 1) with hle | hle
  · rw [max_eq_right hle, max_eq_right (by linarith)]
  · rw [max_eq_left hle, max_eq_left (by linarith)]; ring

end BellmanProperties

end Papers.arxiv_2609_40077

end
