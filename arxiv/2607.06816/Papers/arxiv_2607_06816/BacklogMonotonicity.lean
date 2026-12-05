module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pedro Cesar Lopes Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins, and Matteo
Giaretti, "Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a Partially
Observed Markov Decision Process", arXiv:2607.06816 (arXiv:2607.06816v1),
https://arxiv.org/abs/2607.06816. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_06816.Bellman
public import Papers.arxiv_2607_06816.ContinuationThreshold

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Action-Backlog Translation Identity and Backlog Monotonicity

Formalization of the `(s + v, a + 1)` action-value translation identities (unpriced and
Lagrangian-augmented) and the finite-horizon backlog monotonicity theorem for the quick-commerce
staffing POMDP of Pedro Cesar Lopes Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins,
and Matteo Giaretti, *Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a
Partially Observed Markov Decision Process* (`main.tex`,
`arXiv:2607.06816v1`, Section 3.3 and Appendix A).

By establishing a three-regime step-difference argument (pinned floor `a*(s + v) = aMin`, interior
translation `aMin < a*(s + v) ∧ a*(s) < aMax`, and pinned cap `a*(s) = aMax`), the backward
induction invariant `IsAntitoneStepDiff m.v (fun s ↦ valueFunPrice m lam t s b)` and all three
conclusions of backlog monotonicity hold for every action interval `aMin ≤ aMax` and every shadow
price `lam : ℝ`, without requiring an external non-binding upper-bound hypothesis on `aMax`. When
`0 ≤ lam` (so the augmented driver wage `cₐ + lam` is strictly positive), we also prove the
explicit demand-clearing ceiling bound showing that `optimalActionPrice` never exceeds
`max m.aMin ((m.xMax + s + m.v - 1) / m.v)`. All declarations reside in
`namespace Papers.arxiv_2607_06816`.

## Main declarations

- **Translation identities**:
  `Papers.arxiv_2607_06816.qFunPrice_translation`,
  `Papers.arxiv_2607_06816.qFunPrice_kappa_neg`,
  `Papers.arxiv_2607_06816.qFunPrice_translation_with_neg`,
  `Papers.arxiv_2607_06816.qFun_translation`,
  `Papers.arxiv_2607_06816.qFun_translation_with_neg`.
- **Demand-clearing upper bound on optimal staffing**:
  `Papers.arxiv_2607_06816.qFunPrice_add_one_eq_sub_of_capacity_ge`,
  `Papers.arxiv_2607_06816.qFunPrice_add_one_lt_of_capacity_ge`,
  `Papers.arxiv_2607_06816.optimalActionPrice_le_ceil`,
  `Papers.arxiv_2607_06816.optimalAction_le_ceil`.
- **Price-parameterized backward-induction invariant and policy regularity**:
  `Papers.arxiv_2607_06816.isAntitoneStepDiff_valueFunPrice`,
  `Papers.arxiv_2607_06816.strictAnti_valueFunPrice`,
  `Papers.arxiv_2607_06816.qFunPrice_hasIncreasingDifferences`,
  `Papers.arxiv_2607_06816.monotone_optimalActionPrice`,
  `Papers.arxiv_2607_06816.optimalActionPrice_step_le_add_one`,
  `Papers.arxiv_2607_06816.optimalActionPrice_succ_le_add_one`.
- **Unpriced Backlog Monotonicity and SuperGlovo witness**:
  `Papers.arxiv_2607_06816.isAntitoneStepDiff_valueFun`,
  `Papers.arxiv_2607_06816.valueFun_strictAnti`,
  `Papers.arxiv_2607_06816.qFun_hasIncreasingDifferences`,
  `Papers.arxiv_2607_06816.optimalAction_mono`,
  `Papers.arxiv_2607_06816.optimalAction_bounded_step`,
  `Papers.arxiv_2607_06816.optimalAction_succ_le_add_one`,
  `Papers.arxiv_2607_06816.backlog_monotonicity`,
  `Papers.arxiv_2607_06816.superGlovo_backlog_monotonicity`,
  `Papers.arxiv_2607_06816.superGlovo_optimalAction_le_ceil`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2607.06816v1`):

- Appendix A, `\label{lem:translation}` and `\label{eq:translation}` (lines 940–960):
  `qFunPrice_translation`, `qFun_translation`, `qFun_translation_with_neg`.
- Appendix A, `\label{lem:translation_aug}` (lines 1050–1053):
  `qFunPrice_kappa_neg`, `qFunPrice_translation_with_neg`.
- Section 3.3, `\label{prop:backlog_monotone}` (lines 316–324) and Appendix A proof
  (`\label{eq:Vtsv_max}`, lines 973–1035): `isAntitoneStepDiff_valueFunPrice`,
  `strictAnti_valueFunPrice`, `qFunPrice_hasIncreasingDifferences`, `monotone_optimalActionPrice`,
  `optimalActionPrice_step_le_add_one`, `optimalActionPrice_le_ceil`, `valueFun_strictAnti`,
  `optimalAction_mono`, `optimalAction_bounded_step`, `backlog_monotonicity`.
-/

@[expose] public section

namespace Papers.arxiv_2607_06816

/-! ### Expectation normalization helpers -/

section ExpectationHelpers

private lemma sum_weights_mul_sum_emission_const {K : ℕ} (m : StaffingModel K) {t : ℕ}
    (ht : t < m.T) (b : Convexity.StdSimplex ℝ (Fin K)) (c : ℝ) :
    (∑ k : Fin K, b.weights k * ∑ x ∈ (Finset.Iic m.xMax).attach, c * m.emission t k x.1) = c := by
  have hinner : ∀ k : Fin K,
      (∑ x ∈ (Finset.Iic m.xMax).attach, c * m.emission t k x.1) = c := fun k ↦ by
    rw [← Finset.mul_sum, Finset.sum_attach (Finset.Iic m.xMax), m.hemission_sum t ht k, mul_one]
  simp_rw [hinner, ← Finset.sum_mul, b.total_of_fintype, one_mul]

private lemma qFunPrice_sub_eq_sum_attach {K : ℕ} (m : StaffingModel K) (lam : ℝ) {t : ℕ}
    (ht : t < m.T) (s₁ s₂ : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) (a₁ a₂ : ℕ) :
    qFunPrice m lam t s₁ b a₁ - qFunPrice m lam t s₂ b a₂ =
      ∑ k : Fin K, b.weights k *
        ∑ x ∈ (Finset.Iic m.xMax).attach,
          ((periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s₁ a₁ x.1 -
              periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s₂ a₂ x.1) +
            (valueFunPrice m lam (t + 1) (nextBacklog m.v s₁ x.1 a₁)
                (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2)) -
              valueFunPrice m lam (t + 1) (nextBacklog m.v s₂ x.1 a₂)
                (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2)))) *
            m.emission t k x.1 := by
  rw [qFunPrice_eq_sum_attach m lam ht s₁ b a₁, qFunPrice_eq_sum_attach m lam ht s₂ b a₂,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg (b.weights k * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

end ExpectationHelpers

/-! ### Action-backlog translation identities (`lem:translation`, `lem:translation_aug`) -/

section Translation

variable {K : ℕ} (m : StaffingModel K)

/-- Price-parameterized action-backlog translation identity: for any active period `t < m.T`,
backlog `s : ℕ`, belief `b`, shadow price `lam : ℝ`, and staffing level `a : ℕ`, simultaneously
adding `m.v` units of backlog and `1` driver shifts `qFunPrice` by `m.kappa - lam`. -/
theorem qFunPrice_translation (lam : ℝ) {t : ℕ} (ht : t < m.T) (s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ) :
    qFunPrice m lam t (s + m.v) b (a + 1) = qFunPrice m lam t s b a + (m.kappa - lam) := by
  have hdiff : qFunPrice m lam t (s + m.v) b (a + 1) - qFunPrice m lam t s b a =
      m.kappa - lam := by
    rw [qFunPrice_sub_eq_sum_attach m lam ht (s + m.v) s b (a + 1) a,
      ← sum_weights_mul_sum_emission_const m ht b (m.kappa - lam)]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (b.weights k * ·) ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [periodRewardRaw_add_v, nextBacklog_add_v, sub_self, add_zero,
      StaffingModel.kappa_def, StaffingModel.netMargin_def]
    ring
  linarith

/-- For every nonnegative shadow price `0 ≤ lam`, the augmented translation constant
`m.kappa - lam` is strictly negative. -/
theorem qFunPrice_kappa_neg {lam : ℝ} (hlam : 0 ≤ lam) : m.kappa - lam < 0 := by
  linarith [m.kappa_neg]

/-- Lagrangian-augmented action-backlog translation identity: for
`0 ≤ lam`, `t < m.T`, and `a ∈ Finset.Ico m.aMin m.aMax`, both `a` and `a + 1` belong to
`m.actionSet`, `qFunPrice` shifts by `m.kappa - lam`, and `m.kappa - lam < 0`. -/
theorem qFunPrice_translation_with_neg {lam : ℝ} (hlam : 0 ≤ lam) {t : ℕ} (ht : t < m.T)
    (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) {a : ℕ} (ha : a ∈ Finset.Ico m.aMin m.aMax) :
    a ∈ m.actionSet ∧ a + 1 ∈ m.actionSet ∧
      qFunPrice m lam t (s + m.v) b (a + 1) = qFunPrice m lam t s b a + (m.kappa - lam) ∧
      m.kappa - lam < 0 := by
  obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ico.mp ha
  refine ⟨m.mem_actionSet_iff.mpr ⟨ha_lo, ha_hi.le⟩, m.mem_actionSet_iff.mpr ⟨by omega, by omega⟩,
    qFunPrice_translation m lam ht s b a, qFunPrice_kappa_neg m hlam⟩

/-- Unpriced action-backlog translation identity: for any active period `t < m.T`, backlog `s`,
belief `b`, and staffing
level `a`, simultaneously adding `m.v` units of backlog and `1` driver shifts `qFun` by `m.kappa`.
-/
theorem qFun_translation {t : ℕ} (ht : t < m.T) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K))
    (a : ℕ) :
    qFun m t (s + m.v) b (a + 1) = qFun m t s b a + m.kappa := by
  simpa only [qFun_def, sub_zero] using qFunPrice_translation m 0 ht s b a

/-- Full statement of the unpriced translation lemma on
`Finset.Ico m.aMin m.aMax`: both `a` and `a + 1` are feasible actions, `qFun` shifts by `m.kappa`,
and `m.kappa < 0`. -/
theorem qFun_translation_with_neg {t : ℕ} (ht : t < m.T) (s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) {a : ℕ} (ha : a ∈ Finset.Ico m.aMin m.aMax) :
    a ∈ m.actionSet ∧ a + 1 ∈ m.actionSet ∧
      qFun m t (s + m.v) b (a + 1) = qFun m t s b a + m.kappa ∧ m.kappa < 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := qFunPrice_translation_with_neg m (le_refl (0 : ℝ)) ht s b ha
  exact ⟨h1, h2, by simpa only [qFun_def, sub_zero] using h3, by simpa using h4⟩

end Translation

/-! ### Demand-clearing ceiling bound on optimal staffing -/

section CeilingBound

variable {K : ℕ} (m : StaffingModel K)

/-- Once `m.v * a` already covers the maximum possible effective demand `m.xMax + s`, adding an
extra driver reduces `qFunPrice` by exactly `m.cₐ + lam` at every active period `t < m.T`. -/
theorem qFunPrice_add_one_eq_sub_of_capacity_ge (lam : ℝ) {t : ℕ} (ht : t < m.T) {s a : ℕ}
    (hcap : m.xMax + s ≤ m.v * a) (b : Convexity.StdSimplex ℝ (Fin K)) :
    qFunPrice m lam t s b (a + 1) = qFunPrice m lam t s b a - (m.cₐ + lam) := by
  have hdiff : qFunPrice m lam t s b (a + 1) - qFunPrice m lam t s b a = -(m.cₐ + lam) := by
    rw [qFunPrice_sub_eq_sum_attach m lam ht s s b (a + 1) a,
      ← sum_weights_mul_sum_emission_const m ht b (-(m.cₐ + lam))]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (b.weights k * ·) ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx : x.1 ≤ m.xMax := Finset.mem_Iic.mp x.2
    have hxs_le_va : x.1 + s ≤ m.v * a := by omega
    have hxs_le_va1 : x.1 + s ≤ m.v * (a + 1) := by
      have hva : m.v * a ≤ m.v * (a + 1) := Nat.mul_le_mul_left m.v (Nat.le_succ a)
      omega
    have hnb0 : nextBacklog m.v s x.1 a = 0 := by rw [nextBacklog_def]; omega
    have hnb1 : nextBacklog m.v s x.1 (a + 1) = 0 := by rw [nextBacklog_def]; omega
    have hxs_le_va_r : (x.1 : ℝ) + (s : ℝ) ≤ (m.v : ℝ) * (a : ℝ) := by exact_mod_cast hxs_le_va
    have hxs_le_va1_r : (x.1 : ℝ) + (s : ℝ) ≤ (m.v : ℝ) * ((a + 1 : ℕ) : ℝ) := by
      exact_mod_cast hxs_le_va1
    rw [hnb0, hnb1, sub_self, add_zero, periodRewardRaw_eq_netMargin,
      periodRewardRaw_eq_netMargin, min_eq_left hxs_le_va1_r, min_eq_left hxs_le_va_r]
    push_cast
    ring
  linarith

/-- For `0 ≤ lam` and `t < m.T`, if `m.xMax + s ≤ m.v * a`, then `a + 1` yields strictly smaller
`qFunPrice` than `a`. -/
theorem qFunPrice_add_one_lt_of_capacity_ge {lam : ℝ} (hlam : 0 ≤ lam) {t : ℕ} (ht : t < m.T)
    {s a : ℕ} (hcap : m.xMax + s ≤ m.v * a) (b : Convexity.StdSimplex ℝ (Fin K)) :
    qFunPrice m lam t s b (a + 1) < qFunPrice m lam t s b a := by
  rw [qFunPrice_add_one_eq_sub_of_capacity_ge m lam ht hcap b]
  linarith [m.hca]

/-- Explicit demand-clearing ceiling bound on the smallest optimal staffing level: for `0 ≤ lam`
and `t < m.T`, `optimalActionPrice m lam t s b` never exceeds
`max m.aMin ((m.xMax + s + m.v - 1) / m.v)`. Consequently, whenever `m.aMax` exceeds that ceiling,
the upper bound `m.aMax` is automatically non-binding. -/
theorem optimalActionPrice_le_ceil {lam : ℝ} (hlam : 0 ≤ lam) {t : ℕ} (ht : t < m.T)
    (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    optimalActionPrice m lam t s b ≤ max m.aMin ((m.xMax + s + m.v - 1) / m.v) := by
  set aStar := optimalActionPrice m lam t s b
  by_contra hgt
  push Not at hgt
  have haMin_lt : m.aMin < aStar := lt_of_le_of_lt (le_max_left _ _) hgt
  have hceil_lt : (m.xMax + s + m.v - 1) / m.v < aStar := lt_of_le_of_lt (le_max_right _ _) hgt
  set a := aStar - 1
  have ha_succ : a + 1 = aStar := by omega
  have ha_mem : a ∈ m.actionSet := by
    have haStar_le : aStar ≤ m.aMax := optimalActionPrice_le_aMax m lam t s b
    exact m.mem_actionSet_iff.mpr ⟨by omega, by omega⟩
  have hcap : m.xMax + s ≤ m.v * a := by
    have hv_pos : 0 < m.v := m.hv
    by_cases hzero : m.xMax + s = 0
    · omega
    · have heq : m.xMax + s + m.v - 1 = (m.xMax + s - 1) + m.v := by omega
      have hle_div : (m.xMax + s - 1) / m.v + 1 ≤ a := by
        rw [heq, Nat.add_div_right _ hv_pos] at hceil_lt
        omega
      have hlt_mul : m.xMax + s - 1 < m.v * a := by
        have hmod := Nat.div_add_mod (m.xMax + s - 1) m.v
        have hlt_v : (m.xMax + s - 1) % m.v < m.v := Nat.mod_lt _ hv_pos
        have hmul : m.v * ((m.xMax + s - 1) / m.v + 1) ≤ m.v * a :=
          Nat.mul_le_mul_left m.v hle_div
        nlinarith
      omega
  have hlt_q : qFunPrice m lam t s b aStar < qFunPrice m lam t s b a := by
    rw [← ha_succ]
    exact qFunPrice_add_one_lt_of_capacity_ge m hlam ht hcap b
  exact not_lt_of_ge (le_qFunPrice_optimalActionPrice m lam t s b ha_mem) hlt_q

/-- Unpriced demand-clearing ceiling bound: for `t < m.T`, `optimalAction m t s b` never exceeds
`max m.aMin ((m.xMax + s + m.v - 1) / m.v)`. -/
theorem optimalAction_le_ceil {t : ℕ} (ht : t < m.T) (s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    optimalAction m t s b ≤ max m.aMin ((m.xMax + s + m.v - 1) / m.v) :=
  optimalActionPrice_le_ceil m (le_refl (0 : ℝ)) ht s b

end CeilingBound

/-! ### Inductive step helpers for `qFunPrice`, `optimalActionPrice`, and `valueFunPrice` -/

section InductiveStepHelpers

variable {K : ℕ} (m : StaffingModel K) (lam : ℝ)

private lemma hasIncreasingDifferences_qFunPrice_of_succ {t : ℕ} (ht : t < m.T)
    (hV : ∀ b' : Convexity.StdSimplex ℝ (Fin K),
      IsAntitoneStepDiff m.v (fun s ↦ valueFunPrice m lam (t + 1) s b'))
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    PaperLib.Optimization.ComparativeStatics.HasIncreasingDifferences
      (fun s a ↦ qFunPrice m lam t s b a) := by
  refine PaperLib.Optimization.ComparativeStatics.hasIncreasingDifferences_of_unit_step_nat
    fun s a ↦ ?_
  rw [qFunPrice_sub_eq_sum_attach m lam ht s s b (a + 1) a,
    qFunPrice_sub_eq_sum_attach m lam ht (s + 1) (s + 1) b (a + 1) a]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (b.weights_nonneg k)
  have hx : x.1 ≤ m.xMax := Finset.mem_Iic.mp x.2
  refine mul_le_mul_of_nonneg_right ?_ (m.hemission_nonneg t ht k x.1 hx)
  have hr := periodRewardRaw_cross_diff_nonneg (cₐ := m.cₐ + lam) (cb := m.cb) m.hq.le m.v s a x.1
  have hcont := clampedContinuation_nat_cross (hV (bayesUpdate m t ht b x.1 hx)) (x.1 + s) a
  have he1 : x.1 + (s + 1) = x.1 + s + 1 := by omega
  simp only [nextBacklog_def, he1]
  linarith

private lemma optimalActionPrice_step_le_add_one_of_mono {t : ℕ} (ht : t < m.T)
    (b : Convexity.StdSimplex ℝ (Fin K))
    (hmono : Monotone (fun s ↦ optimalActionPrice m lam t s b)) (s : ℕ) :
    optimalActionPrice m lam t s b ≤ optimalActionPrice m lam t (s + m.v) b ∧
      optimalActionPrice m lam t (s + m.v) b ≤ optimalActionPrice m lam t s b + 1 := by
  refine ⟨hmono (Nat.le_add_right s m.v), ?_⟩
  set a₀ := optimalActionPrice m lam t s b
  set a₁ := optimalActionPrice m lam t (s + m.v) b
  by_contra hgt
  push Not at hgt
  have ha₀_ge : m.aMin ≤ a₀ := aMin_le_optimalActionPrice m lam t s b
  have ha₁_le : a₁ ≤ m.aMax := optimalActionPrice_le_aMax m lam t (s + m.v) b
  have ha₀1_mem : a₀ + 1 ∈ m.actionSet := m.mem_actionSet_iff.mpr ⟨by omega, by omega⟩
  have ha₁_pred_mem : a₁ - 1 ∈ m.actionSet := m.mem_actionSet_iff.mpr ⟨by omega, by omega⟩
  have ha₁_eq : (a₁ - 1) + 1 = a₁ := by omega
  have hle_val : qFunPrice m lam t (s + m.v) b a₁ ≤ qFunPrice m lam t (s + m.v) b (a₀ + 1) := by
    rw [← ha₁_eq, qFunPrice_translation m lam ht s b (a₁ - 1),
      qFunPrice_translation m lam ht s b a₀]
    linarith [le_qFunPrice_optimalActionPrice m lam t s b ha₁_pred_mem]
  exact not_lt_of_ge hle_val
    (Optimization.ComparativeStatics.lt_apply_smallestArgmax_of_lt ha₀1_mem hgt)

private lemma strictAnti_valueFunPrice_of_succ {t : ℕ} (ht : t < m.T)
    (hV : ∀ b' : Convexity.StdSimplex ℝ (Fin K),
      Antitone (fun s ↦ valueFunPrice m lam (t + 1) s b'))
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    StrictAnti (fun s ↦ valueFunPrice m lam t s b) := by
  refine strictAnti_nat_of_succ_lt fun s ↦ ?_
  set a₁ := optimalActionPrice m lam t (s + 1) b
  have ha₁_mem : a₁ ∈ m.actionSet := optimalActionPrice_mem m lam t (s + 1) b
  have hVs1 : valueFunPrice m lam t (s + 1) b = qFunPrice m lam t (s + 1) b a₁ :=
    (qFunPrice_optimalActionPrice m lam ht (s + 1) b).symm
  have hVs_ge : qFunPrice m lam t s b a₁ ≤ valueFunPrice m lam t s b := by
    rw [← qFunPrice_optimalActionPrice m lam ht s b]
    exact le_qFunPrice_optimalActionPrice m lam t s b ha₁_mem
  have hdiff_le : qFunPrice m lam t (s + 1) b a₁ - qFunPrice m lam t s b a₁ ≤
      (m.p - m.cₚ) - m.cb := by
    rw [qFunPrice_sub_eq_sum_attach m lam ht (s + 1) s b a₁ a₁,
      ← sum_weights_mul_sum_emission_const m ht b ((m.p - m.cₚ) - m.cb)]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (b.weights_nonneg k)
    have hx : x.1 ≤ m.xMax := Finset.mem_Iic.mp x.2
    refine mul_le_mul_of_nonneg_right ?_ (m.hemission_nonneg t ht k x.1 hx)
    have hr := periodRewardRaw_sub_s_le (cₐ := m.cₐ + lam) (cb := m.cb) m.hq.le m.v s a₁ x.1
    have hcont : valueFunPrice m lam (t + 1) (nextBacklog m.v (s + 1) x.1 a₁)
        (bayesUpdate m t ht b x.1 hx) ≤
        valueFunPrice m lam (t + 1) (nextBacklog m.v s x.1 a₁)
          (bayesUpdate m t ht b x.1 hx) :=
      hV _ (nextBacklog_mono_s m.v x.1 a₁ (Nat.le_succ s))
    linarith
  linarith [m.hcb_gt]

private lemma antitone_qFunPrice_vstep_fixed_action {t : ℕ} (ht : t < m.T)
    (hV : ∀ b' : Convexity.StdSimplex ℝ (Fin K),
      IsAntitoneStepDiff m.v (fun s ↦ valueFunPrice m lam (t + 1) s b'))
    (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ) :
    Antitone (fun s ↦ qFunPrice m lam t (s + m.v) b a - qFunPrice m lam t s b a) := by
  refine antitone_nat_of_succ_le fun s ↦ ?_
  rw [qFunPrice_sub_eq_sum_attach m lam ht (s + 1 + m.v) (s + 1) b a a,
    qFunPrice_sub_eq_sum_attach m lam ht (s + m.v) s b a a]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (b.weights_nonneg k)
  have hx : x.1 ≤ m.xMax := Finset.mem_Iic.mp x.2
  refine mul_le_mul_of_nonneg_right ?_ (m.hemission_nonneg t ht k x.1 hx)
  have hr :
      periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v (s + 1 + m.v) a x.1 -
        periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v (s + 1) a x.1 ≤
      periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v (s + m.v) a x.1 -
        periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x.1 := by
    have hmin := clampedContinuation_min_add_vstep x.1 m.v (m.v * a) (Nat.le_succ s)
    dsimp only at hmin
    push_cast at hmin
    have hmul := mul_le_mul_of_nonneg_left hmin m.hq.le
    rw [periodRewardRaw_eq_netMargin, periodRewardRaw_eq_netMargin,
      periodRewardRaw_eq_netMargin, periodRewardRaw_eq_netMargin]
    push_cast
    rw [show (x.1 : ℝ) + ((s : ℝ) + 1 + (m.v : ℝ)) = (x.1 : ℝ) + ((s : ℝ) + 1) + (m.v : ℝ) by ring,
      show (x.1 : ℝ) + ((s : ℝ) + (m.v : ℝ)) = (x.1 : ℝ) + (s : ℝ) + (m.v : ℝ) by ring]
    linarith
  have hcont_raw := clampedContinuation_vstep_antitone (hV (bayesUpdate m t ht b x.1 hx))
    ((x.1 : ℤ) + (s : ℤ) - (m.v : ℤ) * (a : ℤ))
  have hz1 : (x.1 : ℤ) + (s : ℤ) - (m.v : ℤ) * (a : ℤ) + 1 + (m.v : ℤ) =
      ((x.1 + (s + 1 + m.v) : ℕ) : ℤ) - ((m.v * a : ℕ) : ℤ) := by push_cast; ring
  have hz2 : (x.1 : ℤ) + (s : ℤ) - (m.v : ℤ) * (a : ℤ) + 1 =
      ((x.1 + (s + 1) : ℕ) : ℤ) - ((m.v * a : ℕ) : ℤ) := by push_cast; ring
  have hz3 : (x.1 : ℤ) + (s : ℤ) - (m.v : ℤ) * (a : ℤ) + (m.v : ℤ) =
      ((x.1 + (s + m.v) : ℕ) : ℤ) - ((m.v * a : ℕ) : ℤ) := by push_cast; ring
  have hz4 : (x.1 : ℤ) + (s : ℤ) - (m.v : ℤ) * (a : ℤ) =
      ((x.1 + s : ℕ) : ℤ) - ((m.v * a : ℕ) : ℤ) := by push_cast; ring
  rw [hz1, hz2, hz3, hz4] at hcont_raw
  simp only [clampedContinuation_sub_natCast, ← nextBacklog_def] at hcont_raw
  linarith

private lemma antitone_valueFunPrice_vstep_of_succ {t : ℕ} (ht : t < m.T)
    (hV : ∀ b' : Convexity.StdSimplex ℝ (Fin K),
      IsAntitoneStepDiff m.v (fun s ↦ valueFunPrice m lam (t + 1) s b'))
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    Antitone (fun s ↦ valueFunPrice m lam t (s + m.v) b - valueFunPrice m lam t s b) := by
  have hinc := hasIncreasingDifferences_qFunPrice_of_succ m lam ht hV b
  have hmono : Monotone (fun s ↦ optimalActionPrice m lam t s b) :=
    Optimization.ComparativeStatics.monotone_smallestArgmax_of_hasIncreasingDifferences
      m.actionSet m.nonempty_actionSet hinc
  let N : ℕ → ℝ := fun s ↦ qFunPrice m lam t (s + m.v) b m.aMin - qFunPrice m lam t s b m.aMin
  let Kcap : ℕ → ℝ := fun s ↦ qFunPrice m lam t (s + m.v) b m.aMax - qFunPrice m lam t s b m.aMax
  have hN_anti : Antitone N := antitone_qFunPrice_vstep_fixed_action m lam ht hV b m.aMin
  have hK_anti : Antitone Kcap := antitone_qFunPrice_vstep_fixed_action m lam ht hV b m.aMax
  by_cases heq_bounds : m.aMin = m.aMax
  · have hpin : ∀ u, optimalActionPrice m lam t u b = m.aMin := fun u ↦ by
      have hlo := aMin_le_optimalActionPrice m lam t u b
      have hhi := optimalActionPrice_le_aMax m lam t u b
      omega
    have hM_eq_N : ∀ s, valueFunPrice m lam t (s + m.v) b - valueFunPrice m lam t s b = N s :=
      fun s ↦ by
        rw [← qFunPrice_optimalActionPrice m lam ht (s + m.v) b,
          ← qFunPrice_optimalActionPrice m lam ht s b, hpin (s + m.v), hpin s]
    exact fun s₁ s₂ hs ↦ by simpa only [hM_eq_N] using hN_anti hs
  · have hlt_bounds : m.aMin < m.aMax := lt_of_le_of_ne m.ha heq_bounds
    have haMin1_mem : m.aMin + 1 ∈ m.actionSet := m.mem_actionSet_iff.mpr ⟨by omega, by omega⟩
    have haMax_pred_mem : m.aMax - 1 ∈ m.actionSet := m.mem_actionSet_iff.mpr ⟨by omega, by omega⟩
    have haMax_eq : (m.aMax - 1) + 1 = m.aMax := by omega
    have hfloor_val : ∀ s, optimalActionPrice m lam t (s + m.v) b = m.aMin →
        valueFunPrice m lam t (s + m.v) b - valueFunPrice m lam t s b = N s ∧
          m.kappa - lam ≤ N s := fun s hsv ↦ by
      have hs0 : optimalActionPrice m lam t s b = m.aMin := by
        have hle : optimalActionPrice m lam t s b ≤ optimalActionPrice m lam t (s + m.v) b :=
          hmono (Nat.le_add_right s m.v)
        have hlo := aMin_le_optimalActionPrice m lam t s b
        omega
      have hM : valueFunPrice m lam t (s + m.v) b - valueFunPrice m lam t s b = N s := by
        rw [← qFunPrice_optimalActionPrice m lam ht (s + m.v) b,
          ← qFunPrice_optimalActionPrice m lam ht s b, hsv, hs0]
      have hbeat : qFunPrice m lam t (s + m.v) b (m.aMin + 1) ≤
          qFunPrice m lam t (s + m.v) b m.aMin := by
        simpa only [hsv] using le_qFunPrice_optimalActionPrice m lam t (s + m.v) b haMin1_mem
      rw [qFunPrice_translation m lam ht s b m.aMin] at hbeat
      exact ⟨hM, by dsimp [N]; linarith⟩
    have hcap_val : ∀ s, optimalActionPrice m lam t s b = m.aMax →
        valueFunPrice m lam t (s + m.v) b - valueFunPrice m lam t s b = Kcap s ∧
          Kcap s ≤ m.kappa - lam := fun s hs0 ↦ by
      have hsv : optimalActionPrice m lam t (s + m.v) b = m.aMax := by
        have hle : optimalActionPrice m lam t s b ≤ optimalActionPrice m lam t (s + m.v) b :=
          hmono (Nat.le_add_right s m.v)
        have hhi := optimalActionPrice_le_aMax m lam t (s + m.v) b
        omega
      have hM : valueFunPrice m lam t (s + m.v) b - valueFunPrice m lam t s b = Kcap s := by
        rw [← qFunPrice_optimalActionPrice m lam ht (s + m.v) b,
          ← qFunPrice_optimalActionPrice m lam ht s b, hsv, hs0]
      have hbeat : qFunPrice m lam t s b (m.aMax - 1) ≤ qFunPrice m lam t s b m.aMax := by
        simpa only [hs0] using le_qFunPrice_optimalActionPrice m lam t s b haMax_pred_mem
      have htrans : qFunPrice m lam t (s + m.v) b m.aMax =
          qFunPrice m lam t s b (m.aMax - 1) + (m.kappa - lam) := by
        rw [← haMax_eq]
        exact qFunPrice_translation m lam ht s b (m.aMax - 1)
      exact ⟨hM, by dsimp [Kcap]; linarith⟩
    have hmid_val : ∀ s, m.aMin < optimalActionPrice m lam t (s + m.v) b →
        optimalActionPrice m lam t s b < m.aMax →
        valueFunPrice m lam t (s + m.v) b - valueFunPrice m lam t s b = m.kappa - lam :=
      fun s hsv_gt hs0_lt ↦ by
        set a₀ := optimalActionPrice m lam t s b
        set a₁ := optimalActionPrice m lam t (s + m.v) b
        have hlo := aMin_le_optimalActionPrice m lam t s b
        have hhi := optimalActionPrice_le_aMax m lam t (s + m.v) b
        have ha₀1_mem : a₀ + 1 ∈ m.actionSet := m.mem_actionSet_iff.mpr ⟨by omega, by omega⟩
        have ha₁_pred_mem : a₁ - 1 ∈ m.actionSet := m.mem_actionSet_iff.mpr ⟨by omega, by omega⟩
        have ha₁_eq : (a₁ - 1) + 1 = a₁ := by omega
        have hub : valueFunPrice m lam t (s + m.v) b ≤
            valueFunPrice m lam t s b + (m.kappa - lam) := by
          rw [← qFunPrice_optimalActionPrice m lam ht (s + m.v) b,
            ← qFunPrice_optimalActionPrice m lam ht s b]
          change qFunPrice m lam t (s + m.v) b a₁ ≤ qFunPrice m lam t s b a₀ + (m.kappa - lam)
          rw [← ha₁_eq, qFunPrice_translation m lam ht s b (a₁ - 1)]
          linarith [le_qFunPrice_optimalActionPrice m lam t s b ha₁_pred_mem]
        have hlb : valueFunPrice m lam t s b + (m.kappa - lam) ≤
            valueFunPrice m lam t (s + m.v) b := by
          rw [← qFunPrice_optimalActionPrice m lam ht (s + m.v) b,
            ← qFunPrice_optimalActionPrice m lam ht s b]
          change qFunPrice m lam t s b a₀ + (m.kappa - lam) ≤ qFunPrice m lam t (s + m.v) b a₁
          rw [← qFunPrice_translation m lam ht s b a₀]
          exact le_qFunPrice_optimalActionPrice m lam t (s + m.v) b ha₀1_mem
        linarith
    let L : ℕ → ℝ := fun s ↦
      if optimalActionPrice m lam t s b < m.aMax then m.kappa - lam else Kcap s
    have hL_le : ∀ u, L u ≤ m.kappa - lam := fun u ↦ by
      dsimp [L]
      split_ifs with hu_lt
      · exact le_rfl
      · have hhi := optimalActionPrice_le_aMax m lam t u b
        exact (hcap_val u (by omega)).2
    have hL_anti : Antitone L := antitone_nat_of_succ_le fun s ↦ by
      dsimp [L]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso
        have hle : optimalActionPrice m lam t s b ≤ optimalActionPrice m lam t (s + 1) b :=
          hmono (Nat.le_succ s)
        omega
      · have hhi := optimalActionPrice_le_aMax m lam t (s + 1) b
        exact (hcap_val (s + 1) (by omega)).2
      · exact hK_anti (Nat.le_succ s)
    have hM_piece : ∀ u, valueFunPrice m lam t (u + m.v) b - valueFunPrice m lam t u b =
        if optimalActionPrice m lam t (u + m.v) b = m.aMin then N u else L u := fun u ↦ by
      split_ifs with hu_min
      · exact (hfloor_val u hu_min).1
      · have hlo := aMin_le_optimalActionPrice m lam t (u + m.v) b
        dsimp [L]
        split_ifs with hu_lt
        · exact hmid_val u (by omega) hu_lt
        · have hhi := optimalActionPrice_le_aMax m lam t u b
          exact (hcap_val u (by omega)).1
    refine antitone_nat_of_succ_le fun s ↦ ?_
    rw [hM_piece (s + 1), hM_piece s]
    split_ifs with hs1_min hs_min hs_min
    · exact hN_anti (Nat.le_succ s)
    · exfalso
      have hle : optimalActionPrice m lam t (s + m.v) b ≤
          optimalActionPrice m lam t (s + 1 + m.v) b :=
        hmono (by omega)
      have hlo := aMin_le_optimalActionPrice m lam t (s + m.v) b
      omega
    · exact (hL_le (s + 1)).trans (hfloor_val s hs_min).2
    · exact hL_anti (Nat.le_succ s)

end InductiveStepHelpers

/-! ### Price-parameterized backward-induction invariant and policy regularity -/

section PriceParameterizedMonotonicity

variable {K : ℕ} (m : StaffingModel K) (lam : ℝ)

private lemma isAntitoneStepDiff_valueFunPrice_aux :
    ∀ (rem : ℕ), rem ≤ m.T → ∀ (b : Convexity.StdSimplex ℝ (Fin K)),
      IsAntitoneStepDiff m.v (fun s ↦ valueFunPrice m lam (m.T - rem) s b)
  | 0, _, b =>
    (isAntitoneStepDiff_neg_mul (v := m.v) m.hclost.le).congr fun s ↦ by
      simp [valueFunPrice_terminal]
  | rem + 1, hrem, b => by
    have ht : m.T - (rem + 1) < m.T := Nat.sub_lt m.hT (Nat.succ_pos rem)
    have hrem_le : rem ≤ m.T := by omega
    have hsucc_eq : m.T - (rem + 1) + 1 = m.T - rem := by omega
    have hV_succ : ∀ b' : Convexity.StdSimplex ℝ (Fin K),
        IsAntitoneStepDiff m.v (fun s ↦ valueFunPrice m lam (m.T - (rem + 1) + 1) s b') :=
      fun b' ↦ hsucc_eq.symm ▸ isAntitoneStepDiff_valueFunPrice_aux rem hrem_le b'
    exact ⟨(strictAnti_valueFunPrice_of_succ m lam ht (fun b' ↦ (hV_succ b').1) b).antitone,
      antitone_valueFunPrice_vstep_of_succ m lam ht hV_succ b⟩

/-- Backward-induction invariant `(H_t)`: for every shadow price `lam : ℝ`, period `t : ℕ`, and
belief `b`, the value function `s ↦ valueFunPrice m lam t s b` is antitone with antitone `m.v`-step
differences. -/
theorem isAntitoneStepDiff_valueFunPrice (t : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    IsAntitoneStepDiff m.v (fun s ↦ valueFunPrice m lam t s b) := by
  by_cases ht : t ≤ m.T
  · simpa only [Nat.sub_sub_self ht] using
      isAntitoneStepDiff_valueFunPrice_aux m lam (m.T - t) (Nat.sub_le m.T t) b
  · refine (isAntitoneStepDiff_neg_mul (v := m.v) m.hclost.le).congr fun s ↦ ?_
    rw [valueFunPrice_of_le m lam (le_of_not_ge ht) s b, neg_mul]

/-- Strict decrease of the price-parameterized value function `s ↦ valueFunPrice m lam t s b` at
every period `t : ℕ`, shadow price `lam : ℝ`, and belief `b`. -/
theorem strictAnti_valueFunPrice (t : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    StrictAnti (fun s ↦ valueFunPrice m lam t s b) := by
  by_cases ht : t < m.T
  · exact strictAnti_valueFunPrice_of_succ m lam ht
      (fun b' ↦ (isAntitoneStepDiff_valueFunPrice m lam (t + 1) b').1) b
  · have hge : m.T ≤ t := not_lt.mp ht
    refine strictAnti_nat_of_succ_lt fun s ↦ ?_
    rw [valueFunPrice_of_le m lam hge (s + 1) b, valueFunPrice_of_le m lam hge s b]
    push_cast
    nlinarith [m.hclost]

/-- At every active period `t < m.T`, shadow price `lam : ℝ`, and belief `b`, the action-value
function `(s, a) ↦ qFunPrice m lam t s b a` has increasing differences. -/
theorem qFunPrice_hasIncreasingDifferences {t : ℕ} (ht : t < m.T)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    PaperLib.Optimization.ComparativeStatics.HasIncreasingDifferences
      (fun s a ↦ qFunPrice m lam t s b a) :=
  hasIncreasingDifferences_qFunPrice_of_succ m lam ht
    (fun b' ↦ isAntitoneStepDiff_valueFunPrice m lam (t + 1) b') b

/-- Monotonicity of the smallest optimal staffing policy `s ↦ optimalActionPrice m lam t s b` at
every active period `t < m.T`, shadow price `lam : ℝ`, and belief `b`. -/
theorem monotone_optimalActionPrice {t : ℕ} (ht : t < m.T)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    Monotone (fun s ↦ optimalActionPrice m lam t s b) :=
  Optimization.ComparativeStatics.monotone_smallestArgmax_of_hasIncreasingDifferences
    m.actionSet m.nonempty_actionSet (qFunPrice_hasIncreasingDifferences m lam ht b)

/-- Bounded `v`-step increase of the smallest optimal staffing policy under shadow price `lam`:
for `t < m.T`, `optimalActionPrice m lam t s b ≤ optimalActionPrice m lam t (s + m.v) b ≤
optimalActionPrice m lam t s b + 1`. -/
theorem optimalActionPrice_step_le_add_one {t : ℕ} (ht : t < m.T)
    (b : Convexity.StdSimplex ℝ (Fin K)) (s : ℕ) :
    optimalActionPrice m lam t s b ≤ optimalActionPrice m lam t (s + m.v) b ∧
      optimalActionPrice m lam t (s + m.v) b ≤ optimalActionPrice m lam t s b + 1 :=
  optimalActionPrice_step_le_add_one_of_mono m lam ht b
    (monotone_optimalActionPrice m lam ht b) s

/-- Bounded unit-step increase of `optimalActionPrice`: for `t < m.T`, adding `1` unit of backlog
raises `optimalActionPrice` by at most `1` driver. -/
theorem optimalActionPrice_succ_le_add_one {t : ℕ} (ht : t < m.T)
    (b : Convexity.StdSimplex ℝ (Fin K)) (s : ℕ) :
    optimalActionPrice m lam t s b ≤ optimalActionPrice m lam t (s + 1) b ∧
      optimalActionPrice m lam t (s + 1) b ≤ optimalActionPrice m lam t s b + 1 := by
  have hmono := monotone_optimalActionPrice m lam ht b
  have hstep := (optimalActionPrice_step_le_add_one m lam ht b s).2
  exact ⟨hmono (Nat.le_succ s), (hmono (Nat.add_le_add_left m.hv s)).trans hstep⟩

end PriceParameterizedMonotonicity

/-! ### Unpriced Backlog Monotonicity (`prop:backlog_monotone`) -/

section UnpricedBacklogMonotonicity

variable {K : ℕ} (m : StaffingModel K)

/-- Unpriced backward-induction invariant `(H_t)`: `s ↦ valueFun m t s b` is antitone with antitone
`m.v`-step differences for every period `t : ℕ` and belief `b`. -/
theorem isAntitoneStepDiff_valueFun (t : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    IsAntitoneStepDiff m.v (fun s ↦ valueFun m t s b) :=
  isAntitoneStepDiff_valueFunPrice m 0 t b

/-- Part (i) of Backlog Monotonicity: for every period `t : ℕ`
(including all active periods `t < m.T` and the terminal boundary `t = m.T`) and belief `b`, the
value function `s ↦ valueFun m t s b` is strictly decreasing. -/
theorem valueFun_strictAnti (t : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    StrictAnti (fun s ↦ valueFun m t s b) :=
  strictAnti_valueFunPrice m 0 t b

/-- Increasing differences of the unpriced action-value function `(s, a) ↦ qFun m t s b a` for
every active period `t < m.T` and belief `b`. -/
theorem qFun_hasIncreasingDifferences {t : ℕ} (ht : t < m.T)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    PaperLib.Optimization.ComparativeStatics.HasIncreasingDifferences
      (fun s a ↦ qFun m t s b a) :=
  qFunPrice_hasIncreasingDifferences m 0 ht b

/-- Part (ii) of Backlog Monotonicity: for every active period
`t < m.T` and belief `b`, the smallest optimal staffing allocation `s ↦ optimalAction m t s b` is
non-decreasing in `s`. -/
theorem optimalAction_mono {t : ℕ} (ht : t < m.T) (b : Convexity.StdSimplex ℝ (Fin K)) :
    Monotone (fun s ↦ optimalAction m t s b) :=
  monotone_optimalActionPrice m 0 ht b

/-- Part (iii) of Backlog Monotonicity: for every active period
`t < m.T`, belief `b`, and backlog `s`, the smallest optimal staffing policy satisfies
`optimalAction m t s b ≤ optimalAction m t (s + m.v) b ≤ optimalAction m t s b + 1`. -/
theorem optimalAction_bounded_step {t : ℕ} (ht : t < m.T) (b : Convexity.StdSimplex ℝ (Fin K))
    (s : ℕ) :
    optimalAction m t s b ≤ optimalAction m t (s + m.v) b ∧
      optimalAction m t (s + m.v) b ≤ optimalAction m t s b + 1 :=
  optimalActionPrice_step_le_add_one m 0 ht b s

/-- Unit-step corollary for the unpriced optimal staffing policy: for `t < m.T`,
`optimalAction m t s b ≤ optimalAction m t (s + 1) b ≤ optimalAction m t s b + 1`. -/
theorem optimalAction_succ_le_add_one {t : ℕ} (ht : t < m.T) (b : Convexity.StdSimplex ℝ (Fin K))
    (s : ℕ) :
    optimalAction m t s b ≤ optimalAction m t (s + 1) b ∧
      optimalAction m t (s + 1) b ≤ optimalAction m t s b + 1 :=
  optimalActionPrice_succ_le_add_one m 0 ht b s

/-- **Backlog Monotonicity**: for every active decision period
`t < m.T` and belief `b ∈ Convexity.StdSimplex ℝ (Fin K)`:
1. `s ↦ valueFun m t s b` is strictly decreasing;
2. `s ↦ optimalAction m t s b` is non-decreasing; and
3. `optimalAction m t s b ≤ optimalAction m t (s + m.v) b ≤ optimalAction m t s b + 1` for every
   backlog `s : ℕ`. -/
theorem backlog_monotonicity {t : ℕ} (ht : t < m.T) (b : Convexity.StdSimplex ℝ (Fin K)) :
    StrictAnti (fun s ↦ valueFun m t s b) ∧
      Monotone (fun s ↦ optimalAction m t s b) ∧
      ∀ s : ℕ, optimalAction m t s b ≤ optimalAction m t (s + m.v) b ∧
        optimalAction m t (s + m.v) b ≤ optimalAction m t s b + 1 :=
  ⟨valueFun_strictAnti m t b, optimalAction_mono m ht b, optimalAction_bounded_step m ht b⟩

end UnpricedBacklogMonotonicity

/-! ### Concrete SuperGlovo intended-domain instantiations -/

section ConcreteSuperGlovo

/-- Concrete instantiation of Backlog Monotonicity on the
3-regime `superGlovoBaseModel` at both active periods `t = 0` and `t = 1` under `superGlovoPrior`.
-/
theorem superGlovo_backlog_monotonicity :
    (StrictAnti (fun s ↦ valueFun superGlovoBaseModel 0 s superGlovoPrior) ∧
      Monotone (fun s ↦ optimalAction superGlovoBaseModel 0 s superGlovoPrior) ∧
      ∀ s : ℕ,
        optimalAction superGlovoBaseModel 0 s superGlovoPrior ≤
          optimalAction superGlovoBaseModel 0 (s + 2) superGlovoPrior ∧
        optimalAction superGlovoBaseModel 0 (s + 2) superGlovoPrior ≤
          optimalAction superGlovoBaseModel 0 s superGlovoPrior + 1) ∧
    (StrictAnti (fun s ↦ valueFun superGlovoBaseModel 1 s superGlovoPrior) ∧
      Monotone (fun s ↦ optimalAction superGlovoBaseModel 1 s superGlovoPrior) ∧
      ∀ s : ℕ,
        optimalAction superGlovoBaseModel 1 s superGlovoPrior ≤
          optimalAction superGlovoBaseModel 1 (s + 2) superGlovoPrior ∧
        optimalAction superGlovoBaseModel 1 (s + 2) superGlovoPrior ≤
          optimalAction superGlovoBaseModel 1 s superGlovoPrior + 1) :=
  ⟨backlog_monotonicity superGlovoBaseModel (by decide) superGlovoPrior,
    backlog_monotonicity superGlovoBaseModel (by decide) superGlovoPrior⟩

/-- Concrete verification that the action cap `aMax = 50` on `superGlovoBaseModel` is strictly
non-binding across all backlogs `s ≤ 95` (`optimalAction < 50`). -/
theorem superGlovo_optimalAction_le_ceil {t s : ℕ} (ht : t < superGlovoBaseModel.T) (hs : s ≤ 95) :
    optimalAction superGlovoBaseModel t s superGlovoPrior < superGlovoBaseModel.aMax := by
  have hceil := optimalAction_le_ceil superGlovoBaseModel ht s superGlovoPrior
  change optimalAction superGlovoBaseModel t s superGlovoPrior ≤
    max 0 ((2 + s + 2 - 1) / 2) at hceil
  change optimalAction superGlovoBaseModel t s superGlovoPrior < 50
  omega

end ConcreteSuperGlovo

end Papers.arxiv_2607_06816
