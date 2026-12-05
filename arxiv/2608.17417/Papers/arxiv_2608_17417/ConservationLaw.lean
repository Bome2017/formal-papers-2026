module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pahan Dewasurendra, Subhashini
   Jayawardhana, "Self-Bounding Regret Matching+ in Potential Games and Product-Simplex
   Optimization", arXiv:2608.17417, https://arxiv.org/abs/2608.17417. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17417.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Exact Conservation Law, Sharp Charge, Centered Variation, and Gain Dominance

This module formalizes Section 2 (`sec:identity`), Appendix A (`app:identity`), and
Appendix F (`app:robust`) of `arXiv:2608.17417`:

* Lemma 1 (`lem:identity`, `eq:identity`, `eq:stepgain`): exact one-step RM+ accounting
  `2 s_t D_t = R_t^2 - R_{t-1}^2 + ‖q_t‖₂^2`, monotonicity `R_t ≥ R_{t-1}`, `D_t ≥ 0`, and
  `D_t ≥ ‖q_t‖₂^2 / s_t`.
* Theorem 2 (`thm:charge`, `eq:sharpcharge`, `eq:pathgain`): sharp forward-gain charge
  `R_t - R_{t-1} ≤ √(m - 1) D_t`, pathwise regret bound, and sharpness of `√(m - 1)`.
* Corollary 3 (`cor:variation`, `eq:variationbound`): centered temporal variation bound,
  simultaneous standard adversarial `O(√T)` bound, and sharpness at `T = 1`.
* Proposition 10 (`prop:robust`): approximate gain dominance for perturbed potential paths.
-/

public section

namespace Papers.arxiv_2608_17417

open Finset Cslib.GameTheory

section ExactAccounting

variable {ι : Type*} [Fintype ι]

/-- Coordinatewise identity `r'[a] * g[a] = r'[a] * q[a]` for an RM+ update. -/
private theorem rmPlus_mul_gain_eq_mul_inc (r x u : ι → ℝ) (a : ι) :
    rmPlusNextState r x u a * rmPlusGain x u a =
      rmPlusNextState r x u a * rmPlusStepIncrement r x u a := by
  by_cases hpos : 0 < rmPlusNextState r x u a
  · have heq := rmPlusNextState_eq_of_pos hpos
    rw [rmPlusStepIncrement_apply, heq, add_sub_cancel_left]
  · have h0 : rmPlusNextState r x u a = 0 :=
      le_antisymm (not_lt.1 hpos) (rmPlusNextState_nonneg r x u a)
    simp [h0]

/-- `s_t D_t = ⟨r_t, q_t⟩` for every consistent RM+ step. -/
theorem rmPlus_l1Norm_mul_forwardGain {r x : ι → ℝ} (h : IsConsistentRegretState r x)
    (u : ι → ℝ) :
    l1Norm (rmPlusNextState r x u) * rmPlusForwardGain r x u =
      ∑ a, rmPlusNextState r x u a * rmPlusStepIncrement r x u a := by
  have hr' : ∀ a, 0 ≤ rmPlusNextState r x u a := rmPlusNextState_nonneg r x u
  rw [l1Norm_of_nonneg hr', rmPlusForwardGain_eq_sum_mul_gain r h.isMixedStrategy u]
  by_cases hne : rmPlusNextState r x u = 0
  · simp [hne]
  · have hpos : 0 < ∑ a, rmPlusNextState r x u a := (sum_pos_iff_ne_zero_of_nonneg hr').2 hne
    have hx' := rmPlusNextStrategy_of_ne_zero hne
    rw [hx', mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    exact rmPlus_mul_gain_eq_mul_inc r x u a

/-- Monotonicity of squared norm with squared increment margin:
`‖q_t‖₂^2 ≤ R_t^2 - R_{t-1}^2`. -/
theorem rmPlus_sq_stepIncrement_le_sq_norm_sub {r x : ι → ℝ} (h : IsConsistentRegretState r x)
    (u : ι → ℝ) :
    l2Norm (rmPlusStepIncrement r x u) ^ 2 ≤
      l2Norm (rmPlusNextState r x u) ^ 2 - l2Norm r ^ 2 := by
  have hinner : 0 ≤ ∑ a, r a * rmPlusStepIncrement r x u a := by
    rw [← sum_mul_rmPlusGain_eq_zero_of_consistent h u]
    refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (h.nonneg a)
    have hle := add_rmPlusGain_le_rmPlusNextState r x u a
    rw [rmPlusStepIncrement_apply]
    linarith
  have hexpand : l2Norm (rmPlusNextState r x u) ^ 2 - l2Norm r ^ 2 =
      2 * (∑ a, r a * rmPlusStepIncrement r x u a) + l2Norm (rmPlusStepIncrement r x u) ^ 2 := by
    rw [l2Norm_sq, l2Norm_sq, l2Norm_sq, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [rmPlusStepIncrement_apply]
    ring
  linarith

/-- A nonzero RM+ state never transitions back to the origin (Appendix A). -/
theorem rmPlus_nextState_ne_zero_of_ne_zero {r x : ι → ℝ} (h : IsConsistentRegretState r x)
    (u : ι → ℝ) (hr : r ≠ 0) : rmPlusNextState r x u ≠ 0 := by
  intro h0
  have hle := rmPlus_sq_stepIncrement_le_sq_norm_sub h u
  rw [h0, l2Norm_zero, zero_pow two_ne_zero] at hle
  have hpos : 0 < l2Norm r := l2Norm_pos_iff.2 hr
  nlinarith [sq_nonneg (l2Norm (rmPlusStepIncrement r x u))]

/-- **Lemma 1 (Exact accounting, Equation `eq:identity`)**:
`2 s_t D_t = R_t^2 - R_{t-1}^2 + ‖q_t‖₂^2`. -/
theorem rmPlus_exact_accounting_eq {r x : ι → ℝ} (h : IsConsistentRegretState r x) (u : ι → ℝ) :
    2 * l1Norm (rmPlusNextState r x u) * rmPlusForwardGain r x u =
      l2Norm (rmPlusNextState r x u) ^ 2 - l2Norm r ^ 2 +
        l2Norm (rmPlusStepIncrement r x u) ^ 2 := by
  by_cases hne : rmPlusNextState r x u = 0
  · have hr0 : r = 0 := by
      by_contra hr
      exact rmPlus_nextState_ne_zero_of_ne_zero h u hr hne
    have hq0 : rmPlusStepIncrement r x u = 0 := by
      funext a
      rw [rmPlusStepIncrement_apply, hne, hr0]
      simp
    rw [hq0, hne, hr0]
    simp
  · rw [mul_assoc, rmPlus_l1Norm_mul_forwardGain h u, l2Norm_sq, l2Norm_sq, l2Norm_sq, mul_sum,
      ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [rmPlusStepIncrement_apply]
    ring

/-- Monotonicity of the Euclidean state norm `R_{t-1} ≤ R_t`. -/
theorem rmPlus_l2Norm_le_next {r x : ι → ℝ} (h : IsConsistentRegretState r x) (u : ι → ℝ) :
    l2Norm r ≤ l2Norm (rmPlusNextState r x u) := by
  have hle := rmPlus_sq_stepIncrement_le_sq_norm_sub h u
  have hsq : l2Norm r ^ 2 ≤ l2Norm (rmPlusNextState r x u) ^ 2 := by
    nlinarith [sq_nonneg (l2Norm (rmPlusStepIncrement r x u))]
  exact (sq_le_sq₀ (l2Norm_nonneg r) (l2Norm_nonneg _)).1 hsq

/-- `‖q_t‖₂^2 ≤ s_t D_t` for every consistent RM+ step (holds even when `s_t = 0`). -/
theorem rmPlus_sq_stepIncrement_le_l1Norm_mul_forwardGain {r x : ι → ℝ}
    (h : IsConsistentRegretState r x) (u : ι → ℝ) :
    l2Norm (rmPlusStepIncrement r x u) ^ 2 ≤
      l1Norm (rmPlusNextState r x u) * rmPlusForwardGain r x u := by
  have hid := rmPlus_exact_accounting_eq h u
  have hsub := rmPlus_sq_stepIncrement_le_sq_norm_sub h u
  linarith

/-- Nonnegativity of forward gain `0 ≤ D_t`. -/
theorem rmPlus_forwardGain_nonneg {r x : ι → ℝ} (h : IsConsistentRegretState r x) (u : ι → ℝ) :
    0 ≤ rmPlusForwardGain r x u := by
  by_cases hne : rmPlusNextState r x u = 0
  · rw [rmPlusForwardGain_of_nextState_eq_zero hne]
  · have hs : 0 < l1Norm (rmPlusNextState r x u) := by
      rw [l1Norm_of_nonneg (rmPlusNextState_nonneg r x u)]
      exact (sum_pos_iff_ne_zero_of_nonneg (rmPlusNextState_nonneg r x u)).2 hne
    have hmul := rmPlus_sq_stepIncrement_le_l1Norm_mul_forwardGain h u
    have hsq : 0 ≤ l2Norm (rmPlusStepIncrement r x u) ^ 2 := sq_nonneg _
    exact nonneg_of_mul_nonneg_right (hsq.trans hmul) hs

/-- Step-gain lower bound (`eq:stepgain`): `‖q_t‖₂^2 / s_t ≤ D_t` whenever `s_t > 0`. -/
theorem rmPlus_stepgain {r x : ι → ℝ} (h : IsConsistentRegretState r x) (u : ι → ℝ)
    (hs : 0 < l1Norm (rmPlusNextState r x u)) :
    l2Norm (rmPlusStepIncrement r x u) ^ 2 / l1Norm (rmPlusNextState r x u) ≤
      rmPlusForwardGain r x u := by
  rw [div_le_iff₀ hs, mul_comm]
  exact rmPlus_sq_stepIncrement_le_l1Norm_mul_forwardGain h u

/-- **Lemma 1 (Exact accounting, `lem:identity`)**: bundled statement of all four assertions
(`eq:identity`, `R_t ≥ R_{t-1}`, `D_t ≥ 0`, and `eq:stepgain`). -/
theorem rmPlus_exact_accounting {r x : ι → ℝ} (h : IsConsistentRegretState r x) (u : ι → ℝ) :
    2 * l1Norm (rmPlusNextState r x u) * rmPlusForwardGain r x u =
        l2Norm (rmPlusNextState r x u) ^ 2 - l2Norm r ^ 2 +
          l2Norm (rmPlusStepIncrement r x u) ^ 2 ∧
      l2Norm r ≤ l2Norm (rmPlusNextState r x u) ∧
      0 ≤ rmPlusForwardGain r x u ∧
      (0 < l1Norm (rmPlusNextState r x u) →
        l2Norm (rmPlusStepIncrement r x u) ^ 2 / l1Norm (rmPlusNextState r x u) ≤
          rmPlusForwardGain r x u) :=
  ⟨rmPlus_exact_accounting_eq h u, rmPlus_l2Norm_le_next h u,
    rmPlus_forwardGain_nonneg h u, rmPlus_stepgain h u⟩

end ExactAccounting

section SharpCharge

variable {ι : Type*} [Fintype ι]

/-- Elementary Cauchy–Schwarz inequality on a nonnegative unit vector with a coordinate attaining
`a`: `∑_j y[j] ≤ a + √(m - 1) * √(1 - a^2)` (Appendix A). -/
private theorem sum_le_min_add_sqrt_card_sub_one {y : ι → ℝ} (hy0 : ∀ j, 0 ≤ y j)
    (hy2 : ∑ j, y j ^ 2 = 1) (j₀ : ι) :
    ∑ j, y j ≤ y j₀ + Real.sqrt (Fintype.card ι - 1 : ℕ) * Real.sqrt (1 - y j₀ ^ 2) := by
  classical
  have hsplit : ∑ j, y j = y j₀ + ∑ j ∈ univ.erase j₀, y j := by
    rw [add_sum_erase _ _ (mem_univ j₀)]
  have hsqsplit : ∑ j ∈ univ.erase j₀, y j ^ 2 = 1 - y j₀ ^ 2 := by
    have := add_sum_erase univ (fun j ↦ y j ^ 2) (mem_univ j₀)
    linarith
  have hcs := sum_mul_sq_le_sq_mul_sq (univ.erase j₀) (fun _ ↦ (1 : ℝ)) y
  simp only [one_mul, one_pow, sum_const, card_erase_of_mem (mem_univ j₀), card_univ,
    nsmul_eq_mul, mul_one, hsqsplit] at hcs
  have hnonneg : 0 ≤ ∑ j ∈ univ.erase j₀, y j := sum_nonneg fun j _ ↦ hy0 j
  have h1a : 0 ≤ 1 - y j₀ ^ 2 := by
    rw [← hsqsplit]
    exact sum_nonneg fun j _ ↦ sq_nonneg (y j)
  have hrhs : 0 ≤ Real.sqrt (Fintype.card ι - 1 : ℕ) * Real.sqrt (1 - y j₀ ^ 2) := by positivity
  have hrem : ∑ j ∈ univ.erase j₀, y j ≤
      Real.sqrt (Fintype.card ι - 1 : ℕ) * Real.sqrt (1 - y j₀ ^ 2) := by
    rw [← sq_le_sq₀ hnonneg hrhs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt h1a]
    exact hcs
  linarith

/-- **Theorem 2, part 1 (Sharp forward-gain charge, Equation `eq:sharpcharge`)**:
for every RM+ update, `R_t - R_{t-1} ≤ √(m - 1) * D_t`. -/
theorem rmPlus_sharp_charge {r x : ι → ℝ} (h : IsConsistentRegretState r x) (u : ι → ℝ) :
    l2Norm (rmPlusNextState r x u) - l2Norm r ≤
      Real.sqrt (Fintype.card ι - 1 : ℕ) * rmPlusForwardGain r x u := by
  classical
  set r' := rmPlusNextState r x u
  set R := l2Norm r
  set R' := l2Norm r'
  set D := rmPlusForwardGain r x u
  set m := Fintype.card ι
  have hmono : R ≤ R' := rmPlus_l2Norm_le_next h u
  have hD0 : 0 ≤ D := rmPlus_forwardGain_nonneg h u
  rcases hmono.eq_or_lt with heq | hlt
  · rw [heq, sub_self]
    positivity
  have hR'pos : 0 < R' := lt_of_le_of_lt (l2Norm_nonneg r) hlt
  have hr'0 : ∀ a, 0 ≤ r' a := rmPlusNextState_nonneg r x u
  have hs'pos : 0 < l1Norm r' := lt_of_lt_of_le hR'pos (l2Norm_le_l1Norm r')
  -- Normalize `y = r' / R'` and `z = r / R'`.
  set y : ι → ℝ := R'⁻¹ • r'
  set z : ι → ℝ := R'⁻¹ • r
  set ρ : ℝ := R / R'
  have hy0 : ∀ a, 0 ≤ y a := fun a ↦ mul_nonneg (inv_nonneg.2 hR'pos.le) (hr'0 a)
  have hz0 : ∀ a, 0 ≤ z a := fun a ↦ mul_nonneg (inv_nonneg.2 hR'pos.le) (h.nonneg a)
  have hy2 : l2Norm y = 1 := by
    rw [l2Norm_smul, abs_of_pos (inv_pos.2 hR'pos), inv_mul_cancel₀ hR'pos.ne']
  have hy2sq : ∑ a, y a ^ 2 = 1 := by rw [← l2Norm_sq, hy2, one_pow]
  have hz2 : l2Norm z = ρ := by
    rw [l2Norm_smul, abs_of_pos (inv_pos.2 hR'pos), mul_comm, ← div_eq_mul_inv]
  have hρ_lt : ρ < 1 := (div_lt_one hR'pos).2 hlt
  have hy1 : l1Norm y = l1Norm r' / R' := by
    rw [l1Norm_smul, abs_of_pos (inv_pos.2 hR'pos), mul_comm, ← div_eq_mul_inv]
  -- Exact identity in normalized coordinates: `‖y‖₁ * (D / R') = 1 - ⟨y, z⟩`.
  have hnorm_id : l1Norm y * (D / R') = 1 - ∑ a, y a * z a := by
    have hmul := rmPlus_l1Norm_mul_forwardGain h u
    have hinner_eq : ∑ a, r' a * rmPlusStepIncrement r x u a = R' ^ 2 - ∑ a, r' a * r a := by
      rw [l2Norm_sq, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [rmPlusStepIncrement_apply]
      ring
    rw [hinner_eq] at hmul
    have hyz : ∑ a, y a * z a = (∑ a, r' a * r a) / R' ^ 2 := by
      rw [sum_div]
      refine sum_congr rfl fun a _ ↦ ?_
      simp only [y, z, Pi.smul_apply, smul_eq_mul]
      field_simp [hR'pos.ne']
    rw [hy1, hyz]
    field_simp [hR'pos.ne']
    linarith
  -- It suffices to prove `(1 - ρ) * ‖y‖₁ ≤ √(m - 1) * (1 - ⟨y, z⟩)`.
  suffices hmain : (1 - ρ) * l1Norm y ≤ Real.sqrt (m - 1 : ℕ) * (1 - ∑ a, y a * z a) by
    rw [← hnorm_id] at hmain
    have hy1pos : 0 < l1Norm y := by
      rw [hy1]
      exact div_pos hs'pos hR'pos
    have hdiv : 1 - ρ ≤ Real.sqrt (m - 1 : ℕ) * (D / R') := by
      have h' : (1 - ρ) * l1Norm y ≤ (Real.sqrt (m - 1 : ℕ) * (D / R')) * l1Norm y := by
        linarith
      exact le_of_mul_le_mul_right h' hy1pos
    have hR'sub : R' - R = R' * (1 - ρ) := by
      simp only [ρ]
      field_simp [hR'pos.ne']
    calc R' - R = R' * (1 - ρ) := hR'sub
      _ ≤ R' * (Real.sqrt (m - 1 : ℕ) * (D / R')) := mul_le_mul_of_nonneg_left hdiv hR'pos.le
      _ = Real.sqrt (m - 1 : ℕ) * D := by field_simp [hR'pos.ne']
  -- Split on whether `y` has a zero coordinate or is strictly positive everywhere.
  by_cases hzero : ∃ a₀ : ι, y a₀ = 0
  · obtain ⟨a₀, ha₀⟩ := hzero
    have hyz_le : ∑ a, y a * z a ≤ ρ := by
      calc ∑ a, y a * z a
          ≤ |∑ a, y a * z a| := le_abs_self _
        _ ≤ l2Norm y * l2Norm z := abs_sum_mul_le_l2Norm_mul y z
        _ = ρ := by rw [hy2, hz2, one_mul]
    have hy1_le : l1Norm y ≤ Real.sqrt (m - 1 : ℕ) := by
      rw [l1Norm_of_nonneg hy0]
      have hsum := sum_le_min_add_sqrt_card_sub_one hy0 hy2sq a₀
      simpa [ha₀] using hsum
    calc (1 - ρ) * l1Norm y
        ≤ (1 - ρ) * Real.sqrt (m - 1 : ℕ) :=
          mul_le_mul_of_nonneg_left hy1_le (sub_nonneg.2 hρ_lt.le)
      _ = Real.sqrt (m - 1 : ℕ) * (1 - ρ) := mul_comm _ _
      _ ≤ Real.sqrt (m - 1 : ℕ) * (1 - ∑ a, y a * z a) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  · push Not at hzero
    have hy_pos : ∀ a, 0 < y a := fun a ↦ lt_of_le_of_ne (hy0 a) (Ne.symm (hzero a))
    have hr'_pos : ∀ a, 0 < r' a := fun a ↦ by
      have := hy_pos a
      simp only [y, Pi.smul_apply, smul_eq_mul] at this
      exact pos_of_mul_pos_right this (inv_nonneg.2 hR'pos.le)
    -- No coordinate is clipped, so `q = g`.
    have hq_eq_g : rmPlusStepIncrement r x u = rmPlusGain x u := by
      funext a
      have heq := rmPlusNextState_eq_of_pos (hr'_pos a)
      rw [rmPlusStepIncrement_apply]
      linarith
    -- Full support implies `r ≠ 0` (otherwise `g > 0` contradicts `⟨x, g⟩ = 0`).
    have hr_ne : r ≠ 0 := by
      intro hr0
      have hg_pos : ∀ a, 0 < rmPlusGain x u a := fun a ↦ by
        have h1 : 0 < rmPlusNextState r x u a := hr'_pos a
        have h2 := rmPlusNextState_eq_of_pos h1
        rw [hr0, Pi.zero_apply, zero_add] at h2
        rw [hr0] at h1
        linarith
      have hpos_dot : 0 < ∑ a, x a * rmPlusGain x u a := h.isMixedStrategy.dotProduct_pos hg_pos
      linarith [sum_mul_rmPlusGain_eq_zero h.isMixedStrategy u]
    have hρ_pos : 0 < ρ := div_pos (l2Norm_pos_iff.2 hr_ne) hR'pos
    -- Since `⟨r, q⟩ = ⟨r, g⟩ = 0`, we have `⟨y, z⟩ = ρ^2`.
    have hyz_eq : ∑ a, y a * z a = ρ ^ 2 := by
      have hrz : ∑ a, r a * r' a = ∑ a, r a ^ 2 := by
        have h0 : ∑ a, r a * rmPlusStepIncrement r x u a = 0 := by
          rw [hq_eq_g]
          exact sum_mul_rmPlusGain_eq_zero_of_consistent h u
        have hdiff : ∑ a, r a * r' a - ∑ a, r a ^ 2 = ∑ a, r a * rmPlusStepIncrement r x u a := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun a _ ↦ ?_
          rw [rmPlusStepIncrement_apply]
          ring
        linarith
      calc ∑ a, y a * z a
          = R'⁻¹ ^ 2 * ∑ a, r a * r' a := by
            rw [mul_sum]
            refine sum_congr rfl fun a _ ↦ ?_
            simp only [y, z, Pi.smul_apply, smul_eq_mul]
            ring
        _ = R'⁻¹ ^ 2 * R ^ 2 := by rw [hrz, l2Norm_sq]
        _ = ρ ^ 2 := by simp only [ρ]; ring
    -- `m ≥ 2` holds because `ρ < 1`, whereas `m = 1` forces `g = 0` and `R' = R`.
    have hm_ge2 : 2 ≤ m := by
      have hne_i : Nonempty ι := let ⟨a, _⟩ := h.isMixedStrategy.exists_pos; ⟨a⟩
      have hm1 : 1 ≤ m := Fintype.card_pos
      by_contra hlt2
      have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 (by omega)
      obtain ⟨a₀⟩ := hne_i
      have hx1 : x a₀ = 1 := by
        have hsum := h.isMixedStrategy.sum_eq_one
        rw [Fintype.sum_subsingleton _ a₀] at hsum
        exact hsum
      have hg0 : rmPlusGain x u a₀ = 0 := by
        rw [rmPlusGain_apply, Fintype.sum_subsingleton _ a₀, hx1, one_mul, sub_self]
      have hr'_eq : r' = r := by
        funext a
        have hqa := congrFun hq_eq_g a
        rw [rmPlusStepIncrement_apply, Subsingleton.elim a a₀, hg0] at hqa
        rw [Subsingleton.elim a a₀]
        exact sub_eq_zero.1 hqa
      exact hlt.ne (congrArg l2Norm hr'_eq).symm
    -- Pick `j₀` minimizing `y`.
    have hne_u : (univ : Finset ι).Nonempty :=
      let ⟨a, _⟩ := h.isMixedStrategy.exists_pos; ⟨a, mem_univ a⟩
    obtain ⟨j₀, -, hj₀⟩ := exists_min_image univ y hne_u
    set a := y j₀
    have ha0 : 0 ≤ a := hy0 j₀
    -- `ρ ≥ a` since `ρ^2 = ⟨y, z⟩ ≥ a ‖z‖₁ ≥ a ρ`.
    have hρ_ge_a : a ≤ ρ := by
      have h1 : a * l1Norm z ≤ ∑ j, y j * z j := by
        rw [l1Norm_of_nonneg hz0, mul_sum]
        exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hj₀ j (mem_univ j)) (hz0 j)
      have h2 : a * ρ ≤ a * l1Norm z := by
        rw [← hz2]
        exact mul_le_mul_of_nonneg_left (l2Norm_le_l1Norm z) ha0
      nlinarith [hyz_eq, hρ_pos]
    -- `‖y‖₁ ≤ √(m - 1) * (1 + a)` using `1 ≤ √(m - 1)` for `m ≥ 2`.
    have hsqrt_ge1 : 1 ≤ Real.sqrt (m - 1 : ℕ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
      have : (1 : ℕ) ≤ m - 1 := by omega
      exact_mod_cast this
    have hy1_le : l1Norm y ≤ Real.sqrt (m - 1 : ℕ) * (1 + a) := by
      rw [l1Norm_of_nonneg hy0]
      have hsum := sum_le_min_add_sqrt_card_sub_one hy0 hy2sq j₀
      have hrt : Real.sqrt (1 - a ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_one]
        nlinarith
      have hmul : Real.sqrt (m - 1 : ℕ) * Real.sqrt (1 - a ^ 2) ≤ Real.sqrt (m - 1 : ℕ) := by
        calc Real.sqrt (m - 1 : ℕ) * Real.sqrt (1 - a ^ 2)
            ≤ Real.sqrt (m - 1 : ℕ) * 1 :=
              mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _)
          _ = Real.sqrt (m - 1 : ℕ) := mul_one _
      nlinarith
    calc (1 - ρ) * l1Norm y
        ≤ (1 - ρ) * (Real.sqrt (m - 1 : ℕ) * (1 + a)) :=
          mul_le_mul_of_nonneg_left hy1_le (sub_nonneg.2 hρ_lt.le)
      _ ≤ (1 - ρ) * (Real.sqrt (m - 1 : ℕ) * (1 + ρ)) := by
          gcongr
      _ = Real.sqrt (m - 1 : ℕ) * (1 - ρ ^ 2) := by ring
      _ = Real.sqrt (m - 1 : ℕ) * (1 - ∑ a, y a * z a) := by rw [hyz_eq]

/-- Inductive lower bound on the regret state: `r_0[a] + ∑_{t < T} g_t[a] ≤ r_T[a]`. -/
theorem rmPlusState_ge_init_add_sum_gain (u : ℕ → ι → ℝ) (r₀ x₀ : ι → ℝ) (T : ℕ) (a : ι) :
    r₀ a + ∑ t ∈ range T, rmPlusGainAt u r₀ x₀ t a ≤ rmPlusState u r₀ x₀ T a := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, ← add_assoc, rmPlusState_succ]
    have hclip := add_rmPlusGain_le_rmPlusNextState
      (rmPlusState u r₀ x₀ T) (rmPlusStrategy u r₀ x₀ T) (u T) a
    rw [← rmPlusGainAt_eq] at hclip
    linarith

/-- **Theorem 2, part 2 (Pathwise regret bound, Equation `eq:pathgain`)**:
`Reg_T ≤ ‖r_T‖_∞ ≤ R_T ≤ R_0 + √(m - 1) ∑_{t < T} D_t`. -/
theorem rmPlus_path_regret_bound (u : ℕ → ι → ℝ) {r₀ x₀ : ι → ℝ}
    (h₀ : IsConsistentRegretState r₀ x₀) (T : ℕ) :
    rmPlusRegret u r₀ x₀ T ≤ linfNorm (rmPlusState u r₀ x₀ T) ∧
      linfNorm (rmPlusState u r₀ x₀ T) ≤ l2Norm (rmPlusState u r₀ x₀ T) ∧
      l2Norm (rmPlusState u r₀ x₀ T) ≤
        l2Norm r₀ + Real.sqrt (Fintype.card ι - 1 : ℕ) *
          ∑ t ∈ range T, rmPlusForwardGainAt u r₀ x₀ t := by
  have hreg : rmPlusRegret u r₀ x₀ T ≤ linfNorm (rmPlusState u r₀ x₀ T) := by
    refine rmPlusRegret_le_of_forall_le (linfNorm_nonneg _) fun a ↦ ?_
    have hge := rmPlusState_ge_init_add_sum_gain u r₀ x₀ T a
    have hr0a : 0 ≤ r₀ a := h₀.nonneg a
    have hrTa : 0 ≤ rmPlusState u r₀ x₀ T a := (isConsistentRegretState_rmPlusIter u h₀ T).nonneg a
    calc ∑ t ∈ range T, rmPlusGainAt u r₀ x₀ t a
        ≤ rmPlusState u r₀ x₀ T a := by linarith
      _ = |rmPlusState u r₀ x₀ T a| := (abs_of_nonneg hrTa).symm
      _ ≤ linfNorm (rmPlusState u r₀ x₀ T) := abs_le_linfNorm _ a
  have hnorm : l2Norm (rmPlusState u r₀ x₀ T) ≤
      l2Norm r₀ + Real.sqrt (Fintype.card ι - 1 : ℕ) *
        ∑ t ∈ range T, rmPlusForwardGainAt u r₀ x₀ t := by
    clear hreg
    induction T with
    | zero => simp
    | succ T ih =>
      rw [sum_range_succ, mul_add, rmPlusState_succ]
      have hstep := rmPlus_sharp_charge (isConsistentRegretState_rmPlusIter u h₀ T) (u T)
      rw [← rmPlusForwardGainAt_eq] at hstep
      linarith
  exact ⟨hreg, linfNorm_le_l2Norm _, hnorm⟩

/-- **Theorem 2, part 3 (Sharpness of `√(m - 1)`)**: for any `ι` with `2 ≤ card ι`, the one-step
example `r_0 = 0`, `x_1 = e_{a_0}`, `u_1 = 1 - e_{a_0}` attains `D_1 = 1` and
`R_1 - R_0 = √(m - 1) * D_1`. -/
theorem rmPlus_sharp_charge_optimal (hcard : 2 ≤ Fintype.card ι) :
    ∃ (r x u : ι → ℝ), IsConsistentRegretState r x ∧ r = 0 ∧
      rmPlusForwardGain r x u = 1 ∧
      l2Norm (rmPlusNextState r x u) - l2Norm r =
        Real.sqrt (Fintype.card ι - 1 : ℕ) * rmPlusForwardGain r x u := by
  classical
  have hpos : 0 < Fintype.card ι := by omega
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.1 hpos
  let x : ι → ℝ := Pi.single a₀ 1
  let u : ι → ℝ := fun a ↦ if a = a₀ then 0 else 1
  have hx : IsMixedStrategy x := isMixedStrategy_single a₀
  have hcons : IsConsistentRegretState (0 : ι → ℝ) x := isConsistentRegretState_zero hx
  have hdot : ∑ b, x b * u b = 0 := by
    rw [sum_eq_single a₀]
    · simp [x, u]
    · intro b _ hb
      simp [x, Pi.single_eq_of_ne hb]
    · intro h
      exact absurd (mem_univ a₀) h
  have hg : rmPlusGain x u = u := by
    funext a
    rw [rmPlusGain_apply, hdot, sub_zero]
  have hr' : rmPlusNextState (0 : ι → ℝ) x u = u := by
    funext a
    rw [rmPlusNextState_apply, Pi.zero_apply, zero_add, hg]
    simp only [u]
    split_ifs <;> norm_num
  have hsum_u : ∑ a, u a = (Fintype.card ι - 1 : ℕ) := by
    have hsplit := add_sum_erase univ u (mem_univ a₀)
    have h1 : u a₀ = 0 := by simp [u]
    have h2 : ∑ a ∈ univ.erase a₀, u a = ∑ _a ∈ univ.erase a₀, (1 : ℝ) :=
      sum_congr rfl fun a ha ↦ by simp [u, ne_of_mem_erase ha]
    rw [h1, zero_add, h2, sum_const, card_erase_of_mem (mem_univ a₀), card_univ,
      nsmul_eq_mul, mul_one] at hsplit
    exact hsplit.symm
  have hsum_pos : (0 : ℝ) < ∑ a, u a := by
    rw [hsum_u]
    have : 0 < Fintype.card ι - 1 := by omega
    exact_mod_cast this
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0] at hsum_pos
    simp at hsum_pos
  have hx' : rmPlusNextStrategy (0 : ι → ℝ) x u = (∑ a, u a)⁻¹ • u := by
    have hne : rmPlusNextState (0 : ι → ℝ) x u ≠ 0 := by rwa [hr']
    rw [rmPlusNextStrategy_of_ne_zero hne, hr']
  have hD : rmPlusForwardGain (0 : ι → ℝ) x u = 1 := by
    rw [rmPlusForwardGain_eq_sum_mul_gain 0 hx u, hx', hg]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
    have husq : ∑ a, u a * u a = ∑ a, u a :=
      sum_congr rfl fun a _ ↦ by simp only [u]; split_ifs <;> ring
    rw [husq, inv_mul_cancel₀ hsum_pos.ne']
  have hR' : l2Norm (rmPlusNextState (0 : ι → ℝ) x u) = Real.sqrt (Fintype.card ι - 1 : ℕ) := by
    rw [hr', l2Norm_eq_sqrt]
    congr 1
    have husq : ∑ a, u a ^ 2 = ∑ a, u a :=
      sum_congr rfl fun a _ ↦ by simp only [u]; split_ifs <;> ring
    rw [husq, hsum_u]
  refine ⟨0, x, u, hcons, rfl, hD, ?_⟩
  rw [hR', l2Norm_zero, sub_zero, hD, mul_one]

/-- No constant strictly smaller than `√(m - 1)` satisfies the forward-gain charge inequality. -/
theorem rmPlus_sharp_charge_no_smaller_const (hcard : 2 ≤ Fintype.card ι) {c : ℝ}
    (hc : c < Real.sqrt (Fintype.card ι - 1 : ℕ)) :
    ¬ ∀ (r x u : ι → ℝ), IsConsistentRegretState r x →
        l2Norm (rmPlusNextState r x u) - l2Norm r ≤ c * rmPlusForwardGain r x u := by
  intro hall
  obtain ⟨r, x, u, hcons, -, hD, heq⟩ := rmPlus_sharp_charge_optimal (ι := ι) hcard
  have hle := hall r x u hcons
  rw [heq, hD, mul_one, mul_one] at hle
  linarith

end SharpCharge

section CenteredVariation

variable {ι : Type*} [Fintype ι]

/-- The midpoint `c = (max_a u[a] + min_a u[a]) / 2` of a utility vector `u` (defined as `0`
when `ι` is empty). -/
noncomputable def utilityMidpoint (u : ι → ℝ) : ℝ :=
  if h : (univ : Finset ι).Nonempty then
    (univ.sup' h u + univ.inf' h u) / 2
  else 0

/-- Centered utility vector `v = u - c • 1` from Corollary 3 (`cor:variation`). -/
noncomputable def centeredUtility (u : ι → ℝ) (a : ι) : ℝ :=
  u a - utilityMidpoint u

/-- Centered temporal variation `V_T = ‖v_1‖_∞ + ‖v_T‖_∞ + ∑_{t=2}^T ‖v_t - v_{t-1}‖_∞`
(Equation `eq:variation`, 0-indexed: `v 0` is `v_1`, `v (T - 1)` is `v_T`; `0` for `T = 0`). -/
noncomputable def centeredVariation (u : ℕ → ι → ℝ) (T : ℕ) : ℝ :=
  if T = 0 then 0
  else
    linfNorm (centeredUtility (u 0)) +
      linfNorm (centeredUtility (u (T - 1))) +
      ∑ t ∈ range (T - 1), linfNorm (centeredUtility (u (t + 1)) - centeredUtility (u t))

/-- Shift invariance of forward gain: replacing `u` by `centeredUtility u` leaves `D_t`
unchanged. -/
theorem rmPlusForwardGain_eq_centered {r x : ι → ℝ} (hx : IsMixedStrategy x) (u : ι → ℝ) :
    rmPlusForwardGain r x u =
      ∑ a, (rmPlusNextStrategy r x u a - x a) * centeredUtility u a := by
  have hx' := isMixedStrategy_rmPlusNextStrategy r hx u
  rw [rmPlusForwardGain_eq_sum]
  simp only [centeredUtility, mul_sub, sum_sub_distrib, sub_mul, ← sum_mul,
    hx.sum_eq_one, hx'.sum_eq_one, one_mul, sub_self, sub_zero]

/-- Summation by parts (Equation `eq:abel`): for `1 ≤ T`, expresses
`∑_{t < T} ⟨x_{t+1} - x_t, v_t⟩` via boundary terms and backward differences `v_t - v_{t+1}`. -/
private theorem sum_by_parts_inner (x v : ℕ → ι → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ range T, ∑ a, (x (t + 1) a - x t a) * v t a =
      (∑ a, x T a * v (T - 1) a) - (∑ a, x 0 a * v 0 a) +
        ∑ t ∈ range (T - 1), ∑ a, x (t + 1) a * (v t a - v (t + 1) a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hT
  clear hT
  induction k with
  | zero =>
    simp [sub_mul, sum_sub_distrib]
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, sum_range_succ, ih]
    simp only [Nat.add_sub_cancel]
    rw [sum_range_succ]
    have hsplit : ∑ a, (x (k + 1 + 1) a - x (k + 1) a) * v (k + 1) a =
        (∑ a, x (k + 1 + 1) a * v (k + 1) a) - ∑ a, x (k + 1) a * v (k + 1) a := by
      simp only [sub_mul, sum_sub_distrib]
    have hdiff : ∑ a, x (k + 1) a * (v k a - v (k + 1) a) =
        (∑ a, x (k + 1) a * v k a) - ∑ a, x (k + 1) a * v (k + 1) a := by
      simp only [mul_sub, sum_sub_distrib]
    rw [hsplit, hdiff]
    ring

/-- **Corollary 3, part 1 (Centered temporal variation bound, Equation `eq:variationbound`)**:
with `r_0 = 0` and `1 ≤ T`, vanilla RM+ satisfies `Reg_T ≤ R_T ≤ √(m - 1) * V_T`. -/
theorem rmPlus_centered_variation_bound (u : ℕ → ι → ℝ) {x₀ : ι → ℝ} (hx₀ : IsMixedStrategy x₀)
    {T : ℕ} (hT : 1 ≤ T) :
    rmPlusRegret u 0 x₀ T ≤ l2Norm (rmPlusState u 0 x₀ T) ∧
      l2Norm (rmPlusState u 0 x₀ T) ≤
        Real.sqrt (Fintype.card ι - 1 : ℕ) * centeredVariation u T := by
  have h₀ : IsConsistentRegretState (0 : ι → ℝ) x₀ := isConsistentRegretState_zero hx₀
  have hpath := rmPlus_path_regret_bound u h₀ T
  have hreg_le_R : rmPlusRegret u 0 x₀ T ≤ l2Norm (rmPlusState u 0 x₀ T) :=
    hpath.1.trans hpath.2.1
  set x : ℕ → ι → ℝ := rmPlusStrategy u 0 x₀
  set v : ℕ → ι → ℝ := fun t ↦ centeredUtility (u t)
  have hx : ∀ t, IsMixedStrategy (x t) :=
    fun t ↦ (isConsistentRegretState_rmPlusIter u h₀ t).isMixedStrategy
  have hD_sum : ∑ t ∈ range T, rmPlusForwardGainAt u 0 x₀ t ≤ centeredVariation u T := by
    have heq : ∑ t ∈ range T, rmPlusForwardGainAt u 0 x₀ t =
        ∑ t ∈ range T, ∑ a, (x (t + 1) a - x t a) * v t a :=
      sum_congr rfl fun t _ ↦ by
        rw [rmPlusForwardGainAt_eq, rmPlusForwardGain_eq_centered (hx t) (u t)]
        exact sum_congr rfl fun a _ ↦ by simp only [x, v, rmPlusStrategy_succ]
    rw [heq, sum_by_parts_inner x v hT]
    have hTne : T ≠ 0 := by omega
    simp only [centeredVariation, ite_eq_right hTne]
    have h1 : ∑ a, x T a * v (T - 1) a ≤ linfNorm (v (T - 1)) :=
      (le_abs_self _).trans (abs_sum_mul_le_linfNorm_of_isMixedStrategy (hx T) (v (T - 1)))
    have h2 : -(∑ a, x 0 a * v 0 a) ≤ linfNorm (v 0) :=
      (neg_le_abs _).trans (abs_sum_mul_le_linfNorm_of_isMixedStrategy (hx 0) (v 0))
    have h3 : ∑ t ∈ range (T - 1), ∑ a, x (t + 1) a * (v t a - v (t + 1) a) ≤
        ∑ t ∈ range (T - 1), linfNorm (v (t + 1) - v t) := by
      refine sum_le_sum fun t _ ↦ ?_
      rw [← linfNorm_sub_comm (v t) (v (t + 1))]
      exact (le_abs_self _).trans
        (abs_sum_mul_le_linfNorm_of_isMixedStrategy (hx (t + 1)) (v t - v (t + 1)))
    linarith
  refine ⟨hreg_le_R, ?_⟩
  have hR := hpath.2.2
  rw [l2Norm_zero, zero_add] at hR
  exact hR.trans (mul_le_mul_of_nonneg_left hD_sum (Real.sqrt_nonneg _))

/-- **Corollary 3, part 2 (Standard adversarial `O(√T)` bound, Appendix A)**:
with `r_0 = 0`, `Reg_T ≤ R_T ≤ (∑_{t < T} ‖g_t‖₂^2)^{1/2}`. -/
theorem rmPlus_adversarial_regret_bound (u : ℕ → ι → ℝ) {x₀ : ι → ℝ} (hx₀ : IsMixedStrategy x₀)
    (T : ℕ) :
    rmPlusRegret u 0 x₀ T ≤ l2Norm (rmPlusState u 0 x₀ T) ∧
      l2Norm (rmPlusState u 0 x₀ T) ≤
        Real.sqrt (∑ t ∈ range T, l2Norm (rmPlusGainAt u 0 x₀ t) ^ 2) := by
  have h₀ : IsConsistentRegretState (0 : ι → ℝ) x₀ := isConsistentRegretState_zero hx₀
  have hpath := rmPlus_path_regret_bound u h₀ T
  refine ⟨hpath.1.trans hpath.2.1, ?_⟩
  have hsq : l2Norm (rmPlusState u 0 x₀ T) ^ 2 ≤
      ∑ t ∈ range T, l2Norm (rmPlusGainAt u 0 x₀ t) ^ 2 := by
    clear hpath
    induction T with
    | zero => simp
    | succ T ih =>
      rw [sum_range_succ, rmPlusState_succ]
      have hcons := isConsistentRegretState_rmPlusIter u h₀ T
      have hstep : l2Norm (rmPlusNextState (rmPlusState u 0 x₀ T)
          (rmPlusStrategy u 0 x₀ T) (u T)) ^ 2 ≤
          l2Norm (rmPlusState u 0 x₀ T) ^ 2 + l2Norm (rmPlusGainAt u 0 x₀ T) ^ 2 := by
        rw [l2Norm_sq, l2Norm_sq, l2Norm_sq]
        have horth := sum_mul_rmPlusGain_eq_zero_of_consistent hcons (u T)
        have hpos_le : ∑ a, rmPlusNextState (rmPlusState u 0 x₀ T)
            (rmPlusStrategy u 0 x₀ T) (u T) a ^ 2 ≤
            ∑ a, (rmPlusState u 0 x₀ T a + rmPlusGainAt u 0 x₀ T a) ^ 2 := by
          refine sum_le_sum fun a _ ↦ ?_
          rw [rmPlusGainAt_eq]
          exact rmPlusNextState_sq_le _ _ _ a
        have hexp : ∑ a, (rmPlusState u 0 x₀ T a + rmPlusGainAt u 0 x₀ T a) ^ 2 =
            (∑ a, rmPlusState u 0 x₀ T a ^ 2) +
              2 * (∑ a, rmPlusState u 0 x₀ T a * rmPlusGainAt u 0 x₀ T a) +
              ∑ a, rmPlusGainAt u 0 x₀ T a ^ 2 := by
          rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun a _ ↦ by ring
        rw [hexp] at hpos_le
        have horth' : ∑ a, rmPlusState u 0 x₀ T a * rmPlusGainAt u 0 x₀ T a = 0 := by
          simpa [rmPlusGainAt_eq] using horth
        rw [horth', mul_zero, add_zero] at hpos_le
        exact hpos_le
      linarith
  rw [← Real.sqrt_sq (l2Norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- **Corollary 3, part 3 (Sharpness at `T = 1`)**: for `2 ≤ card ι`, there is a zero-initialized
RM+ run with `V_1 = 1` and `R_1 = √(m - 1) * V_1`. -/
theorem rmPlus_centered_variation_sharp (hcard : 2 ≤ Fintype.card ι) :
    ∃ (x₀ : ι → ℝ) (u : ℕ → ι → ℝ), IsMixedStrategy x₀ ∧
      centeredVariation u 1 = 1 ∧
      l2Norm (rmPlusState u 0 x₀ 1) =
        Real.sqrt (Fintype.card ι - 1 : ℕ) * centeredVariation u 1 := by
  classical
  have hpos : 0 < Fintype.card ι := by omega
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.1 hpos
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ι, a₁ ≠ a₀ := by
    have : 1 < Fintype.card ι := by omega
    obtain ⟨b, c, hbc⟩ := Fintype.one_lt_card_iff.1 this
    by_cases hba : b = a₀
    · exact ⟨c, fun h ↦ hbc (hba.trans h.symm)⟩
    · exact ⟨b, hba⟩
  let x₀ : ι → ℝ := Pi.single a₀ 1
  let u₀ : ι → ℝ := fun a ↦ if a = a₀ then 0 else 1
  let u : ℕ → ι → ℝ := fun _ ↦ u₀
  have hx₀ : IsMixedStrategy x₀ := isMixedStrategy_single a₀
  have hne : (univ : Finset ι).Nonempty := ⟨a₀, mem_univ a₀⟩
  have hsup : univ.sup' hne u₀ = 1 := by
    refine le_antisymm (sup'_le hne u₀ fun a _ ↦ by simp only [u₀]; split_ifs <;> norm_num) ?_
    have : u₀ a₁ = 1 := by simp [u₀, ha₁]
    rw [← this]
    exact le_sup' u₀ (mem_univ a₁)
  have hinf : univ.inf' hne u₀ = 0 := by
    refine le_antisymm ?_ (le_inf' hne u₀ fun a _ ↦ by simp only [u₀]; split_ifs <;> norm_num)
    have : u₀ a₀ = 0 := by simp [u₀]
    rw [← this]
    exact inf'_le u₀ (mem_univ a₀)
  have hmid : utilityMidpoint u₀ = 1 / 2 := by
    unfold utilityMidpoint
    rw [dite_eq_left hne, hsup, hinf]
    norm_num
  have hlinf : linfNorm (centeredUtility u₀) = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine linfNorm_le_of_forall_abs_le (by norm_num) fun a ↦ ?_
      simp only [centeredUtility, hmid, u₀]
      split_ifs <;> norm_num
    · have h0 := abs_le_linfNorm (centeredUtility u₀) a₀
      simp only [centeredUtility, hmid, u₀, ite_true] at h0
      norm_num at h0
      exact h0
  have hV1 : centeredVariation u 1 = 1 := by
    simp only [centeredVariation, one_ne_zero, ite_false, Nat.sub_self, range_zero, sum_empty,
      add_zero, u, hlinf]
    norm_num
  have hdot : ∑ b, x₀ b * u₀ b = 0 := by
    rw [sum_eq_single a₀]
    · simp [x₀, u₀]
    · intro b _ hb; simp [x₀, Pi.single_eq_of_ne hb]
    · intro h; exact absurd (mem_univ a₀) h
  have hr1 : rmPlusState u 0 x₀ 1 = u₀ := by
    funext a
    rw [rmPlusState_succ, rmPlusState_zero, rmPlusStrategy_zero, rmPlusNextState_apply,
      Pi.zero_apply, zero_add, rmPlusGain_apply]
    change max 0 (u₀ a - ∑ b, x₀ b * u₀ b) = u₀ a
    rw [hdot, sub_zero]
    simp only [u₀]
    split_ifs <;> norm_num
  have hR1 : l2Norm (rmPlusState u 0 x₀ 1) = Real.sqrt (Fintype.card ι - 1 : ℕ) := by
    rw [hr1, l2Norm_eq_sqrt]
    congr 1
    have hsplit := add_sum_erase univ (fun a ↦ u₀ a ^ 2) (mem_univ a₀)
    have h1 : u₀ a₀ ^ 2 = 0 := by simp [u₀]
    have h2 : ∑ a ∈ univ.erase a₀, u₀ a ^ 2 = ∑ _a ∈ univ.erase a₀, (1 : ℝ) :=
      sum_congr rfl fun a ha ↦ by simp [u₀, ne_of_mem_erase ha]
    rw [h1, zero_add, h2, sum_const, card_erase_of_mem (mem_univ a₀), card_univ,
      nsmul_eq_mul, mul_one] at hsplit
    exact hsplit.symm
  exact ⟨x₀, u, hx₀, hV1, by rw [hR1, hV1, mul_one]⟩

end CenteredVariation

section ApproximateGainDominance

variable {ι : Type*} [Fintype ι]

/-- **Proposition 10 (Approximate gain dominance, `prop:robust`, Appendix F)**:
if `D_t ≤ Ψ_{t+1} - Ψ_t + e_t` for every `t < T`, then
`Reg_T ≤ R_0 + √(m - 1) * (Ψ_T - Ψ_0 + ∑_{t < T} e_t)`.
Note: this holds even without assuming `e_t ≥ 0`. -/
theorem rmPlus_approx_gain_dominance (u : ℕ → ι → ℝ) {r₀ x₀ : ι → ℝ}
    (h₀ : IsConsistentRegretState r₀ x₀) (Ψ e : ℕ → ℝ) {T : ℕ}
    (hdom : ∀ t < T, rmPlusForwardGainAt u r₀ x₀ t ≤ Ψ (t + 1) - Ψ t + e t) :
    rmPlusRegret u r₀ x₀ T ≤
      l2Norm r₀ + Real.sqrt (Fintype.card ι - 1 : ℕ) * (Ψ T - Ψ 0 + ∑ t ∈ range T, e t) := by
  have hpath := rmPlus_path_regret_bound u h₀ T
  have hsum : ∑ t ∈ range T, rmPlusForwardGainAt u r₀ x₀ t ≤
      Ψ T - Ψ 0 + ∑ t ∈ range T, e t := by
    calc ∑ t ∈ range T, rmPlusForwardGainAt u r₀ x₀ t
        ≤ ∑ t ∈ range T, (Ψ (t + 1) - Ψ t + e t) :=
          sum_le_sum fun t ht ↦ hdom t (mem_range.1 ht)
      _ = (∑ t ∈ range T, (Ψ (t + 1) - Ψ t)) + ∑ t ∈ range T, e t := sum_add_distrib
      _ = Ψ T - Ψ 0 + ∑ t ∈ range T, e t := by rw [sum_range_sub]
  calc rmPlusRegret u r₀ x₀ T
      ≤ l2Norm (rmPlusState u r₀ x₀ T) := hpath.1.trans hpath.2.1
    _ ≤ l2Norm r₀ + Real.sqrt (Fintype.card ι - 1 : ℕ) *
          ∑ t ∈ range T, rmPlusForwardGainAt u r₀ x₀ t := hpath.2.2
    _ ≤ l2Norm r₀ + Real.sqrt (Fintype.card ι - 1 : ℕ) *
          (Ψ T - Ψ 0 + ∑ t ∈ range T, e t) := by
        gcongr

end ApproximateGainDominance

end Papers.arxiv_2608_17417
