module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Soleymani, Georgios Piliouras,
   "Multiplicative Optimism for Constant Regret in Games", arXiv:2609.21976 (v1),
   https://arxiv.org/abs/2609.21976v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21976.Taylor

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Safeguarded Learning Rate and Adversarial External Regret Bound for MORM

This module establishes the adaptive learning-rate safeguard properties and the finite-horizon
adversarial external regret guarantee for **Multiplicatively Optimistic Regret Matching** (`MORM`)
under standard Lean axioms:

- **Safeguarded learning-rate monotonicity and support bounds**:
  `Papers.arxiv_2609_21976.safeguardExcess_nonneg`,
  `Papers.arxiv_2609_21976.safeguardEta_pos`,
  `Papers.arxiv_2609_21976.safeguardEta_succ_le`,
  `Papers.arxiv_2609_21976.safeguardEta_antitone`,
  `Papers.arxiv_2609_21976.safeguardEta_le_init`,
  `Papers.arxiv_2609_21976.safeguard_optimisticCorrection_mem_Icc`,
  `Papers.arxiv_2609_21976.weights_safeguardStrategy_eq`, and
  `Papers.arxiv_2609_21976.weights_safeguardStrategy_pos`.
- **Potential threshold invariant**:
  `Papers.arxiv_2609_21976.potential_safeguard_le_four_mul` proving
  $\Psi(\eta^{(t)} \vec{U}^{(t)}) \le 4c$ for all $t \ge 1$.
- **One-round excess and reciprocal squared learning-rate telescope**:
  `Papers.arxiv_2609_21976.potential_safeguard_step_sub_le`,
  `Papers.arxiv_2609_21976.safeguardExcess_le` ($\delta^{(t)} \le 24 (\eta^{(t)})^2$),
  `Papers.arxiv_2609_21976.inv_safeguardEta_sq_sub_eq`,
  `Papers.arxiv_2609_21976.inv_safeguardEta_sq_sub_le`
  ($1 / (\eta^{(t+1)})^2 - 1 / (\eta^{(t)})^2 \le 49 / c$), and
  `Papers.arxiv_2609_21976.inv_safeguardEta_sq_le`
  ($1 / (\eta^{(T+1)})^2 \le 1024 n + 49 T / c$).
- **Adversarial regret theorem**:
  `Papers.arxiv_2609_21976.adversarial_regret_bound` and
  `Papers.arxiv_2609_21976.sum_inner_sub_safeguardStrategy_adv_le` against any causal
  history-dependent adaptive adversary, together with
  `Papers.arxiv_2609_21976.adversarial_regret_bound_seq` and
  `Papers.arxiv_2609_21976.sum_inner_sub_safeguardStrategy_le` against any arbitrary utility
  sequence $\vec{\nu}^{(t)} \in [0, 1]^A$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.21976v1`):
- Section 2.2: Remark 2.2 (safeguarded optimistic correction bounds $[7/8, 9/8]$ and full
  support).
- Appendix E.1: equations `\eqref{eq:safeguard-rule}` and
  `\eqref{eq:safeguard-rate}`.
- Appendix E.2: Theorem `\label{thm:adversarial}` and invariant
  `\eqref{eq:safeguard-cap}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21976

open Finset Real

/-! ### Learning-Rate Positivity, Monotonicity, and Safeguarded Support Bounds -/

section LearningRateAndSupport

/-- Nonnegativity of the potential excess
$\delta^{(t)} = [\Psi(\eta^{(t)} \vec{U}^{(t+1)}) - 4c]_+$ on every round $t$. -/
theorem safeguardExcess_nonneg (c η₁ : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) (t : ℕ) :
    0 ≤ safeguardExcess c η₁ adv t := by
  rw [safeguardExcess_def]
  exact le_max_right _ _

/-- Strict positivity $0 < \eta^{(t)}$ of the safeguarded learning rate on every round $t \ge 1$
when $c > 0$ and $\eta_1 > 0$. -/
theorem safeguardEta_pos {c η₁ : ℝ} (hc : 0 < c) (hη₁ : 0 < η₁)
    {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    0 < safeguardEta c η₁ adv t := by
  refine Nat.le_induction ?_ ?_ t ht
  · simpa using hη₁
  · intro k hk ih
    rw [(safeguard_step_eq c η₁ adv hk).2.2]
    have hδ := safeguardExcess_nonneg c η₁ adv k
    positivity

/-- One-step non-increasing property $\eta^{(t+1)} \le \eta^{(t)}$ of the safeguarded learning
rate for $t \ge 1$ when $c > 0$ and $\eta_1 > 0$. -/
theorem safeguardEta_succ_le {c η₁ : ℝ} (hc : 0 < c) (hη₁ : 0 < η₁)
    {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    safeguardEta c η₁ adv (t + 1) ≤ safeguardEta c η₁ adv t := by
  rw [(safeguard_step_eq c η₁ adv ht).2.2]
  have hη : 0 ≤ safeguardEta c η₁ adv t := (safeguardEta_pos hc hη₁ adv ht).le
  have hden : 1 ≤ 1 + safeguardExcess c η₁ adv t / c := by
    have hδ := safeguardExcess_nonneg c η₁ adv t
    linarith [div_nonneg hδ hc.le]
  exact div_le_self hη hden

/-- Monotonicity $\eta^{(t)} \le \eta^{(s)}$ across arbitrary rounds $1 \le s \le t$ when $c > 0$
and $\eta_1 > 0$. -/
theorem safeguardEta_antitone {c η₁ : ℝ} (hc : 0 < c) (hη₁ : 0 < η₁)
    {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    safeguardEta c η₁ adv t ≤ safeguardEta c η₁ adv s := by
  refine Nat.le_induction le_rfl ?_ t hst
  intro k hk ih
  exact (safeguardEta_succ_le hc hη₁ adv (hs.trans hk)).trans ih

/-- Upper bound $\eta^{(t)} \le \eta_1$ on every round $t \ge 1$ when $c > 0$ and $\eta_1 > 0$. -/
theorem safeguardEta_le_init {c η₁ : ℝ} (hc : 0 < c) (hη₁ : 0 < η₁)
    {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    safeguardEta c η₁ adv t ≤ η₁ := by
  simpa using safeguardEta_antitone hc hη₁ adv le_rfl ht

/-- Under MORM parameters $c = 2 + \log d$ ($d \ge 2$) and $\eta_1 = 1 / (32 \sqrt{n})$
($n \ge 1$), the safeguarded learning rate satisfies $\eta^{(t)} \le 1 / 32$ for all $t \ge 1$. -/
theorem safeguardEta_morm_le {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    safeguardEta (mormScale d) (mormEta n) adv t ≤ 1 / 32 := by
  have hc : 0 < mormScale d := by linarith [two_lt_mormScale hd]
  exact (safeguardEta_le_init hc (mormEta_pos hn) adv ht).trans (mormEta_le hn)

/-- Under the learning-rate safeguard with $n \ge 1$, $d \ge 2$, and utilities in $[0, 1]^A$,
every coordinate of the optimistic correction factor $1 + 4 \eta^{(t)} \vec{u}^{(t-1)}[a]$ lies
in $[7/8, 9/8]$ for all $t \ge 1$. -/
theorem safeguard_optimisticCorrection_mem_Icc {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A]
    {adv : List (Convexity.StdSimplex ℝ A) → A → ℝ}
    (hadv : ∀ hist, hist ≠ [] → ∀ a, adv hist a ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (ht : 1 ≤ t) (a : A) :
    1 + 4 * safeguardEta (mormScale d) (mormEta n) adv t *
        safeguardCenteredUtil (mormScale d) (mormEta n) adv (t - 1) a ∈
      Set.Icc (7 / 8 : ℝ) (9 / 8) := by
  have hc : 0 < mormScale d := by linarith [two_lt_mormScale hd]
  have hη0 : 0 ≤ safeguardEta (mormScale d) (mormEta n) adv t :=
    (safeguardEta_pos hc (mormEta_pos hn) adv ht).le
  have hη32 : safeguardEta (mormScale d) (mormEta n) adv t ≤ 1 / 32 :=
    safeguardEta_morm_le hn hd adv ht
  have hu : ‖safeguardCenteredUtil (mormScale d) (mormEta n) adv (t - 1)‖ ≤ 1 :=
    norm_safeguardCenteredUtil_le_one (mormScale d) (mormEta n) hadv (t - 1)
  exact optimisticCorrection_mem_Icc hη0 hη32 hu a

/-- Explicit normalized weight formula for `safeguardStrategy` on every round $t \ge 1$ under
$n \ge 1$, $d \ge 2$, and utilities in $[0, 1]^A$. -/
theorem weights_safeguardStrategy_eq {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A]
    {adv : List (Convexity.StdSimplex ℝ A) → A → ℝ}
    (hadv : ∀ hist, hist ≠ [] → ∀ a, adv hist a ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (ht : 1 ≤ t) (a : A) :
    let c := mormScale d
    let η₁ := mormEta n
    let η := safeguardEta c η₁ adv t
    let U := safeguardCumUtil c η₁ adv t
    let uPrev := safeguardCenteredUtil c η₁ adv (t - 1)
    (safeguardStrategy c η₁ adv t).weights a =
      weightFn c (η * U a) * (1 + 4 * η * uPrev a) /
        ∑ b, weightFn c (η * U b) * (1 + 4 * η * uPrev b) := by
  intro c η₁ η U uPrev
  have hc : 0 < c := by linarith [two_lt_mormScale hd]
  have hη0 : 0 ≤ η := (safeguardEta_pos hc (mormEta_pos hn) adv ht).le
  have hη8 : η ≤ 1 / 8 := by linarith [safeguardEta_morm_le hn hd adv ht]
  have hu : ‖uPrev‖ ≤ 1 := norm_safeguardCenteredUtil_le_one c η₁ hadv (t - 1)
  rw [safeguardStrategy_def]
  exact weights_mormResponse_eq hc hη0 hη8 hu a

/-- Full support $0 < \vec{x}^{(t)}[a]$ of the safeguarded strategy on every round $t \ge 1$ under
$n \ge 1$, $d \ge 2$, and utilities in $[0, 1]^A$. -/
theorem weights_safeguardStrategy_pos {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A]
    {adv : List (Convexity.StdSimplex ℝ A) → A → ℝ}
    (hadv : ∀ hist, hist ≠ [] → ∀ a, adv hist a ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (ht : 1 ≤ t) (a : A) :
    0 < (safeguardStrategy (mormScale d) (mormEta n) adv t).weights a := by
  have hc : 0 < mormScale d := by linarith [two_lt_mormScale hd]
  have hη0 : 0 ≤ safeguardEta (mormScale d) (mormEta n) adv t :=
    (safeguardEta_pos hc (mormEta_pos hn) adv ht).le
  have hη8 : safeguardEta (mormScale d) (mormEta n) adv t ≤ 1 / 8 := by
    linarith [safeguardEta_morm_le hn hd adv ht]
  have hu : ‖safeguardCenteredUtil (mormScale d) (mormEta n) adv (t - 1)‖ ≤ 1 :=
    norm_safeguardCenteredUtil_le_one (mormScale d) (mormEta n) hadv (t - 1)
  rw [safeguardStrategy_def]
  exact weights_mormResponse_pos hc hη0 hη8 hu a

end LearningRateAndSupport

/-! ### Potential Threshold Invariant -/

section PotentialThreshold

/-- Safeguarded potential cap: for $d \ge 2$, $|\mathcal{A}| \le d$, any initial learning rate
$\eta_1 \in \mathbb{R}$, and any adversary `adv`, the adaptive rate adjustment maintains
$\Psi(\eta^{(t)} \vec{U}^{(t)}) \le 4c$ on every round $t \ge 1$. -/
theorem potential_safeguard_le_four_mul {d : ℕ} (hd : 2 ≤ d) (η₁ : ℝ)
    {A : Type*} [Fintype A] [Nonempty A] (hcard : Fintype.card A ≤ d)
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    let c := mormScale d
    potential c (safeguardEta c η₁ adv t • safeguardCumUtil c η₁ adv t) ≤ 4 * c := by
  intro c
  have hc_gt : 2 < c := two_lt_mormScale hd
  have hc0 : 0 < c := by linarith
  have hc2 : 2 ≤ c := hc_gt.le
  have hzero : potential c (0 : A → ℝ) < 3 * c := potential_zero_lt_three_mul hd hcard
  rcases eq_or_lt_of_le ht with rfl | ht1
  · rw [safeguardCumUtil_one, smul_zero]
    linarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have hk : 1 ≤ k := by omega
    let δ := safeguardExcess c η₁ adv k
    let η := safeguardEta c η₁ adv k
    let U := safeguardCumUtil c η₁ adv (k + 1)
    have hrate : safeguardEta c η₁ adv (k + 1) = η / (1 + δ / c) :=
      (safeguard_step_eq c η₁ adv hk).2.2
    have hδ_nn : 0 ≤ δ := safeguardExcess_nonneg c η₁ adv k
    rcases hδ_nn.eq_or_lt with hδ0 | hδ_pos
    · have hη_eq : safeguardEta c η₁ adv (k + 1) = η := by
        rw [hrate, ← hδ0, zero_div, add_zero, div_one]
      have hmax : potential c (η • U) - 4 * c ≤ δ := by
        dsimp [δ, U, η]
        rw [safeguardExcess_def]
        exact le_max_left _ _
      rw [hη_eq]
      linarith
    · have hpot_eq : potential c (η • U) = 4 * c + δ := by
        have hdef : max (potential c (η • U) - 4 * c) 0 = δ := by
          dsimp [δ, U, η]
          rw [safeguardExcess_def]
        rcases le_or_gt (potential c (η • U) - 4 * c) 0 with hle | hgt
        · rw [max_eq_right hle] at hdef
          linarith
        · rw [max_eq_left hgt.le] at hdef
          linarith
      have hcδ_pos : 0 < c + δ := by linarith
      have hseg : safeguardEta c η₁ adv (k + 1) • U =
          (c / (c + δ)) • (η • U) + (δ / (c + δ)) • (0 : A → ℝ) := by
        rw [hrate, smul_zero, add_zero, smul_smul]
        congr 1
        field_simp [hc0.ne', hcδ_pos.ne']
      have hw1 : 0 ≤ c / (c + δ) := div_nonneg hc0.le hcδ_pos.le
      have hw2 : 0 ≤ δ / (c + δ) := div_nonneg hδ_pos.le hcδ_pos.le
      have hw12 : c / (c + δ) + δ / (c + δ) = 1 := by
        rw [← add_div, div_self hcδ_pos.ne']
      have hconv := (convexOn_potential hc2).2 (Set.mem_univ (η • U))
        (Set.mem_univ (0 : A → ℝ)) hw1 hw2 hw12
      rw [hseg]
      calc
        potential c ((c / (c + δ)) • (η • U) + (δ / (c + δ)) • (0 : A → ℝ))
          ≤ (c / (c + δ)) * potential c (η • U) + (δ / (c + δ)) * potential c (0 : A → ℝ) := by
              simpa only [smul_eq_mul] using hconv
        _ ≤ (c / (c + δ)) * (4 * c + δ) + (δ / (c + δ)) * (3 * c) := by
              rw [hpot_eq]
              gcongr
        _ = 4 * c := by
              field_simp [hcδ_pos.ne']
              ring

end PotentialThreshold

/-! ### Excess Bound and Reciprocal Squared Learning-Rate Telescope -/

section ExcessAndRateTelescope

/-- Single-round safeguarded potential increment bound:
$\Psi(\eta^{(t)} \vec{U}^{(t+1)}) - \Psi(\eta^{(t)} \vec{U}^{(t)}) \le 24 (\eta^{(t)})^2$ for
every round $t \ge 1$. -/
theorem potential_safeguard_step_sub_le {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A] (hcard : Fintype.card A ≤ d)
    {adv : List (Convexity.StdSimplex ℝ A) → A → ℝ}
    (hadv : ∀ hist, hist ≠ [] → ∀ a, adv hist a ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (ht : 1 ≤ t) :
    let c := mormScale d
    let η₁ := mormEta n
    let η := safeguardEta c η₁ adv t
    potential c (η • safeguardCumUtil c η₁ adv (t + 1)) -
      potential c (η • safeguardCumUtil c η₁ adv t) ≤ 24 * η ^ 2 := by
  intro c η₁ η
  have hc2 : 2 ≤ c := (two_lt_mormScale hd).le
  have hc1 : 1 < c := by linarith
  have hc0 : 0 < c := by linarith
  have hη0 : 0 < η := safeguardEta_pos hc0 (mormEta_pos hn) adv ht
  have hη16 : η ≤ 1 / 16 := by linarith [safeguardEta_morm_le hn hd adv ht]
  let U := safeguardCumUtil c η₁ adv t
  let uPrev := safeguardCenteredUtil c η₁ adv (t - 1)
  let uCurr := safeguardCenteredUtil c η₁ adv t
  let hist' := (safeguardTrace c η₁ adv (t - 1)).2.2.2 ++ [safeguardStrategy c η₁ adv t]
  have hstep := safeguard_step_eq c η₁ adv ht
  have huPrev : ‖uPrev‖ ≤ 1 := norm_safeguardCenteredUtil_le_one c η₁ hadv (t - 1)
  have huCurr : ‖uCurr‖ ≤ 1 := norm_safeguardCenteredUtil_le_one c η₁ hadv t
  have hν : ∀ a, adv hist' a ∈ Set.Icc (0 : ℝ) 1 :=
    hadv hist' (List.append_ne_nil_of_right_ne_nil _ (by simp))
  have huCurr_eq : uCurr = centeredUtility (mormResponse c η U uPrev) (adv hist') := by
    dsimp [uCurr, hist', η, U, uPrev]
    rw [hstep.2.1, ← safeguardStrategy_def]
  have hone := one_round_potential_change hc2 hη0 hη16 U huPrev hν
  dsimp only at hone
  rw [← huCurr_eq] at hone
  have hdrop : 0 ≤ ∑ a, gradPotential c (η • U) a * uCurr a ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (gradPotential_pos hc1 (η • U) a).le (sq_nonneg _)
  have hdiff_norm : ‖uCurr - uPrev‖ ≤ 2 :=
    (norm_sub_le uCurr uPrev).trans (by linarith)
  have hmass : ∑ a, gradPotential c (η • U) a * (uCurr a - uPrev a) ^ 2 ≤ 12 := by
    calc
      ∑ a, gradPotential c (η • U) a * (uCurr a - uPrev a) ^ 2
        ≤ ∑ a, gradPotential c (η • U) a * 4 := by
            refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_
              (gradPotential_pos hc1 (η • U) a).le
            have ha : |uCurr a - uPrev a| ≤ 2 := by
              have h1 : |uCurr a - uPrev a| ≤ ‖uCurr - uPrev‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm (uCurr - uPrev) a
              exact h1.trans hdiff_norm
            nlinarith [abs_nonneg (uCurr a - uPrev a), sq_abs (uCurr a - uPrev a)]
      _ = (∑ a, gradPotential c (η • U) a) * 4 := by rw [← Finset.sum_mul]
      _ ≤ 3 * 4 := mul_le_mul_of_nonneg_right (sum_gradPotential_le_three hd hcard (η • U))
            (by positivity)
      _ = 12 := by norm_num
  rw [hstep.1]
  change potential c (η • (U + uCurr)) - potential c (η • U) ≤ 24 * η ^ 2
  nlinarith

/-- Per-round excess bound $\delta^{(t)} \le 24 (\eta^{(t)})^2$ for $t \ge 1$ under $n \ge 1$,
$d \ge 2$, $|\mathcal{A}| \le d$, and utilities in $[0, 1]^A$. -/
theorem safeguardExcess_le {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A] (hcard : Fintype.card A ≤ d)
    {adv : List (Convexity.StdSimplex ℝ A) → A → ℝ}
    (hadv : ∀ hist, hist ≠ [] → ∀ a, adv hist a ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (ht : 1 ≤ t) :
    let c := mormScale d
    let η₁ := mormEta n
    safeguardExcess c η₁ adv t ≤ 24 * (safeguardEta c η₁ adv t) ^ 2 := by
  intro c η₁
  have hinc := potential_safeguard_step_sub_le hn hd hcard hadv ht
  have hcap := potential_safeguard_le_four_mul hd η₁ hcard adv ht
  rw [safeguardExcess_def]
  exact max_le (by linarith) (by positivity)

/-- Exact algebraic identity for the one-round increase in the reciprocal squared safeguarded
learning rate:
$\frac{1}{(\eta^{(t+1)})^2} - \frac{1}{(\eta^{(t)})^2} = \frac{2\delta^{(t)}}{c(\eta^{(t)})^2} +
\frac{(\delta^{(t)})^2}{c^2(\eta^{(t)})^2}$. -/
theorem inv_safeguardEta_sq_sub_eq {c η₁ : ℝ} (hc : 0 < c) (hη₁ : 0 < η₁)
    {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    let η := safeguardEta c η₁ adv t
    let δ := safeguardExcess c η₁ adv t
    1 / (safeguardEta c η₁ adv (t + 1)) ^ 2 - 1 / η ^ 2 =
      2 * δ / (c * η ^ 2) + δ ^ 2 / (c ^ 2 * η ^ 2) := by
  intro η δ
  have hη : 0 < η := safeguardEta_pos hc hη₁ adv ht
  have hδ : 0 ≤ δ := safeguardExcess_nonneg c η₁ adv t
  have hden : 0 < 1 + δ / c := by positivity
  rw [(safeguard_step_eq c η₁ adv ht).2.2]
  change 1 / (η / (1 + δ / c)) ^ 2 - 1 / η ^ 2 = 2 * δ / (c * η ^ 2) + δ ^ 2 / (c ^ 2 * η ^ 2)
  field_simp [hc.ne', hη.ne', hden.ne']
  ring

/-- Per-round reciprocal squared learning-rate increment bound:
$\frac{1}{(\eta^{(t+1)})^2} - \frac{1}{(\eta^{(t)})^2} \le \frac{49}{c}$ for every $t \ge 1$. -/
theorem inv_safeguardEta_sq_sub_le {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A] (hcard : Fintype.card A ≤ d)
    {adv : List (Convexity.StdSimplex ℝ A) → A → ℝ}
    (hadv : ∀ hist, hist ≠ [] → ∀ a, adv hist a ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (ht : 1 ≤ t) :
    let c := mormScale d
    let η₁ := mormEta n
    1 / (safeguardEta c η₁ adv (t + 1)) ^ 2 - 1 / (safeguardEta c η₁ adv t) ^ 2 ≤ 49 / c := by
  intro c η₁
  let η := safeguardEta c η₁ adv t
  let δ := safeguardExcess c η₁ adv t
  have hc2 : 2 < c := two_lt_mormScale hd
  have hc0 : 0 < c := by linarith
  have hη0 : 0 < η := safeguardEta_pos hc0 (mormEta_pos hn) adv ht
  have hη32 : η ≤ 1 / 32 := safeguardEta_morm_le hn hd adv ht
  have hδ0 : 0 ≤ δ := safeguardExcess_nonneg c η₁ adv t
  have hδ_le : δ ≤ 24 * η ^ 2 := safeguardExcess_le hn hd hcard hadv ht
  rw [inv_safeguardEta_sq_sub_eq hc0 (mormEta_pos hn) adv ht]
  change 2 * δ / (c * η ^ 2) + δ ^ 2 / (c ^ 2 * η ^ 2) ≤ 49 / c
  have hterm1 : 2 * δ / (c * η ^ 2) ≤ 48 / c := by
    rw [div_le_div_iff₀ (by positivity) hc0]
    nlinarith
  have hη_sq : 576 * η ^ 2 ≤ c := by
    have h1 : η ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := pow_le_pow_left₀ hη0.le hη32 2
    linarith
  have hterm2 : δ ^ 2 / (c ^ 2 * η ^ 2) ≤ 1 / c := by
    rw [div_le_div_iff₀ (by positivity) hc0]
    have hδ_c : δ ^ 2 ≤ c * η ^ 2 := calc
      δ ^ 2 ≤ (24 * η ^ 2) ^ 2 := pow_le_pow_left₀ hδ0 hδ_le 2
      _ = (576 * η ^ 2) * η ^ 2 := by ring
      _ ≤ c * η ^ 2 := mul_le_mul_of_nonneg_right hη_sq (sq_nonneg η)
    calc
      δ ^ 2 * c ≤ (c * η ^ 2) * c := mul_le_mul_of_nonneg_right hδ_c hc0.le
      _ = 1 * (c ^ 2 * η ^ 2) := by ring
  calc
    2 * δ / (c * η ^ 2) + δ ^ 2 / (c ^ 2 * η ^ 2)
      ≤ 48 / c + 1 / c := add_le_add hterm1 hterm2
    _ = 49 / c := by ring

/-- Telescoped reciprocal squared learning-rate bound:
$\frac{1}{(\eta^{(T+1)})^2} \le 1024 n + \frac{49 T}{c}$ for every horizon $T \in \mathbb{N}$. -/
theorem inv_safeguardEta_sq_le {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A] (hcard : Fintype.card A ≤ d)
    {adv : List (Convexity.StdSimplex ℝ A) → A → ℝ}
    (hadv : ∀ hist, hist ≠ [] → ∀ a, adv hist a ∈ Set.Icc (0 : ℝ) 1)
    (T : ℕ) :
    let c := mormScale d
    let η₁ := mormEta n
    1 / (safeguardEta c η₁ adv (T + 1)) ^ 2 ≤ 1024 * (n : ℝ) + 49 * (T : ℝ) / c := by
  intro c η₁
  induction T with
  | zero =>
      rw [Nat.zero_add, safeguardEta_one, Nat.cast_zero, mul_zero, zero_div, add_zero]
      have hη₁_pos : 0 < η₁ := mormEta_pos hn
      have hmul : (n : ℝ) * η₁ ^ 2 = 1 / 1024 := mul_mormEta_sq hn
      have hinv : 1 / η₁ ^ 2 = 1024 * (n : ℝ) := by
        field_simp [hη₁_pos.ne'] at hmul ⊢
        linarith
      exact hinv.le
  | succ T ih =>
      have hstep := inv_safeguardEta_sq_sub_le hn hd hcard hadv (by omega : 1 ≤ T + 1)
      have hadd :
          49 * (T : ℝ) / c + 49 / c = 49 * ((T + 1 : ℕ) : ℝ) / c := by
        push_cast
        ring
      linarith

end ExcessAndRateTelescope

/-! ### Adversarial Regret Theorem -/

section AdversarialRegret

/-- Conversion from the safeguarded potential cap to external regret:
$\mathrm{Reg}^{(T)} \le \frac{3c}{\eta^{(T+1)}}$ after any horizon $T \ge 1$. -/
theorem externalRegret_safeguard_le_three_mul_div {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A] (hcard : Fintype.card A ≤ d)
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    let c := mormScale d
    let η₁ := mormEta n
    externalRegret (safeguardCumUtil c η₁ adv (T + 1)) ≤
      3 * c / safeguardEta c η₁ adv (T + 1) := by
  intro c η₁
  let η := safeguardEta c η₁ adv (T + 1)
  let U := safeguardCumUtil c η₁ adv (T + 1)
  have hc2 : 2 < c := two_lt_mormScale hd
  have hc1 : 1 < c := by linarith
  have hc0 : 0 < c := by linarith
  have hT1 : 1 ≤ T + 1 := Nat.le_succ_of_le hT
  have hη_pos : 0 < η := safeguardEta_pos hc0 (mormEta_pos hn) adv hT1
  have hcap : potential c (η • U) ≤ 4 * c :=
    potential_safeguard_le_four_mul hd η₁ hcard adv hT1
  have hcert : c + η * externalRegret U ≤ potential c (η • U) := by
    rw [← externalRegret_smul_of_nonneg hη_pos.le U]
    exact add_externalRegret_le_potential hc1 (η • U)
  rw [le_div_iff₀ hη_pos, mul_comm]
  linarith

/-- Adversarial external regret bound for safeguarded MORM against any causal history-dependent
adaptive adversary outputting utilities in $[0, 1]^A$:
$\mathrm{Reg}^{(T)} \le 96 \sqrt{n} (2 + \log d) + 21 \sqrt{T (2 + \log d)}$ for all $T \ge 1$. -/
theorem adversarial_regret_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A] (hcard : Fintype.card A ≤ d)
    {adv : List (Convexity.StdSimplex ℝ A) → A → ℝ}
    (hadv : ∀ hist, hist ≠ [] → ∀ a, adv hist a ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (hT : 1 ≤ T) :
    externalRegret (safeguardCumUtil (mormScale d) (mormEta n) adv (T + 1)) ≤
      96 * Real.sqrt n * (2 + Real.log d) + 21 * Real.sqrt ((T : ℝ) * (2 + Real.log d)) := by
  let c := mormScale d
  let η₁ := mormEta n
  let η := safeguardEta c η₁ adv (T + 1)
  have hc0 : 0 < c := by linarith [two_lt_mormScale hd]
  have hT1 : 1 ≤ T + 1 := Nat.le_succ_of_le hT
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hη_pos : 0 < η := safeguardEta_pos hc0 (mormEta_pos hn) adv hT1
  have hreg : externalRegret (safeguardCumUtil c η₁ adv (T + 1)) ≤ 3 * c / η :=
    externalRegret_safeguard_le_three_mul_div hn hd hcard adv hT
  have hinv_sq : 1 / η ^ 2 ≤ 1024 * (n : ℝ) + 49 * (T : ℝ) / c :=
    inv_safeguardEta_sq_le hn hd hcard hadv T
  let R : ℝ := 96 * Real.sqrt n * c + 21 * Real.sqrt ((T : ℝ) * c)
  have hR_nn : 0 ≤ R := by
    dsimp [R]
    positivity
  have hsq_le : (3 * c / η) ^ 2 ≤ R ^ 2 := by
    have hlhs : (3 * c / η) ^ 2 = 9 * c ^ 2 * (1 / η ^ 2) := by ring
    have hn_sq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hTc_sq : (Real.sqrt ((T : ℝ) * c)) ^ 2 = (T : ℝ) * c :=
      Real.sq_sqrt (mul_nonneg hT_pos.le hc0.le)
    have hcross : 0 ≤ 2 * (96 * Real.sqrt n * c) * (21 * Real.sqrt ((T : ℝ) * c)) := by
      positivity
    have hrhs_eq :
        (96 * Real.sqrt n * c) ^ 2 + (21 * Real.sqrt ((T : ℝ) * c)) ^ 2 =
          9 * c ^ 2 * (1024 * (n : ℝ) + 49 * (T : ℝ) / c) := by
      calc
        (96 * Real.sqrt n * c) ^ 2 + (21 * Real.sqrt ((T : ℝ) * c)) ^ 2
          = 9216 * (Real.sqrt n) ^ 2 * c ^ 2 + 441 * (Real.sqrt ((T : ℝ) * c)) ^ 2 := by ring
        _ = 9216 * (n : ℝ) * c ^ 2 + 441 * ((T : ℝ) * c) := by rw [hn_sq, hTc_sq]
        _ = 9 * c ^ 2 * (1024 * (n : ℝ) + 49 * (T : ℝ) / c) := by
              field_simp [hc0.ne']
              ring
    have hrhs_le : 9 * c ^ 2 * (1024 * (n : ℝ) + 49 * (T : ℝ) / c) ≤ R ^ 2 := by
      have hexp : R ^ 2 = (96 * Real.sqrt n * c) ^ 2 +
          2 * (96 * Real.sqrt n * c) * (21 * Real.sqrt ((T : ℝ) * c)) +
          (21 * Real.sqrt ((T : ℝ) * c)) ^ 2 := by
        dsimp [R]; ring
      linarith
    rw [hlhs]
    exact (mul_le_mul_of_nonneg_left hinv_sq (by positivity)).trans hrhs_le
  have hbound : 3 * c / η ≤ R :=
    le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hR_nn hsq_le
  simpa only [R, c, mormScale_def] using hreg.trans hbound

/-- Cumulative realized payoff gap of safeguarded MORM against any mixed comparator strategy
$\vec{y} \in \Delta(A)$ under any causal adaptive adversary `adv` outputting utilities in
$[0, 1]^A$. -/
theorem sum_inner_sub_safeguardStrategy_adv_le {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A] (hcard : Fintype.card A ≤ d)
    {adv : List (Convexity.StdSimplex ℝ A) → A → ℝ}
    (hadv : ∀ hist, hist ≠ [] → ∀ a, adv hist a ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (hT : 1 ≤ T) (y : Convexity.StdSimplex ℝ A) :
    let c := mormScale d
    let η₁ := mormEta n
    let x : ℕ → Convexity.StdSimplex ℝ A := safeguardStrategy c η₁ adv
    let ν : ℕ → A → ℝ := fun t ↦ adv ((safeguardTrace c η₁ adv (t - 1)).2.2.2 ++ [x t])
    ∑ t ∈ Finset.Ico 1 (T + 1), (∑ a, y.weights a * ν t a - ∑ a, (x t).weights a * ν t a) ≤
      96 * Real.sqrt n * (2 + Real.log d) + 21 * Real.sqrt ((T : ℝ) * (2 + Real.log d)) := by
  intro c η₁ x ν
  have hsum : safeguardCumUtil c η₁ adv (T + 1) =
      ∑ t ∈ Finset.Ico 1 (T + 1), centeredUtility (x t) (ν t) := by
    rw [safeguardCumUtil_eq_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    exact (safeguard_step_eq c η₁ adv (Finset.mem_Ico.mp ht).1).2.1
  calc
    ∑ t ∈ Finset.Ico 1 (T + 1), (∑ a, y.weights a * ν t a - ∑ a, (x t).weights a * ν t a)
      ≤ externalRegret (∑ t ∈ Finset.Ico 1 (T + 1), centeredUtility (x t) (ν t)) :=
        sum_inner_sub_le_externalRegret x ν T y
    _ = externalRegret (safeguardCumUtil c η₁ adv (T + 1)) := by rw [← hsum]
    _ ≤ 96 * Real.sqrt n * (2 + Real.log d) + 21 * Real.sqrt ((T : ℝ) * (2 + Real.log d)) :=
        adversarial_regret_bound hn hd hcard hadv hT

/-- Under the sequence-induced causal adversary `fun hist ↦ ν hist.length`, the centered utility
recorded on round $t \ge 1$ equals `centeredUtility (safeguardStrategy ...) (ν t)`. -/
theorem safeguardCenteredUtil_seq_eq (c η₁ : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (ν : ℕ → A → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    let adv : List (Convexity.StdSimplex ℝ A) → A → ℝ := fun hist ↦ ν hist.length
    safeguardCenteredUtil c η₁ adv t =
      centeredUtility (safeguardStrategy c η₁ adv t) (ν t) := by
  intro adv
  rw [(safeguard_step_eq c η₁ adv ht).2.1]
  congr 1
  dsimp [adv]
  rw [List.length_append, safeguardTrace_hist_length, List.length_singleton,
    Nat.sub_add_cancel ht]

/-- Under `fun hist ↦ ν hist.length`, the cumulative safeguarded utility vector after $T$ rounds
equals $\sum_{t=1}^T \mathrm{centeredUtility}(\vec{x}^{(t)}, \vec{\nu}^{(t)})$. -/
theorem safeguardCumUtil_seq_eq_sum (c η₁ : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (ν : ℕ → A → ℝ) (T : ℕ) :
    let adv : List (Convexity.StdSimplex ℝ A) → A → ℝ := fun hist ↦ ν hist.length
    safeguardCumUtil c η₁ adv (T + 1) =
      ∑ t ∈ Finset.Ico 1 (T + 1), centeredUtility (safeguardStrategy c η₁ adv t) (ν t) := by
  intro adv
  rw [safeguardCumUtil_eq_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  exact safeguardCenteredUtil_seq_eq c η₁ ν (Finset.mem_Ico.mp ht).1

/-- Adversarial external regret bound for safeguarded MORM against any arbitrary sequence of
utility vectors $\vec{\nu}^{(t)} \in [0, 1]^A$ ($t \ge 1$) and horizon $T \ge 1$. -/
theorem adversarial_regret_bound_seq {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A] (hcard : Fintype.card A ≤ d)
    {ν : ℕ → A → ℝ} (hν : ∀ t, 1 ≤ t → ∀ a, ν t a ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (hT : 1 ≤ T) :
    let adv : List (Convexity.StdSimplex ℝ A) → A → ℝ := fun hist ↦ ν hist.length
    let x : ℕ → Convexity.StdSimplex ℝ A := safeguardStrategy (mormScale d) (mormEta n) adv
    externalRegret (∑ t ∈ Finset.Ico 1 (T + 1), centeredUtility (x t) (ν t)) ≤
      96 * Real.sqrt n * (2 + Real.log d) + 21 * Real.sqrt ((T : ℝ) * (2 + Real.log d)) := by
  intro adv x
  have hadv : ∀ hist : List (Convexity.StdSimplex ℝ A),
      hist ≠ [] → ∀ a, adv hist a ∈ Set.Icc (0 : ℝ) 1 := by
    intro hist hne a
    cases hist with
    | nil => contradiction
    | cons _ _ => exact hν _ (by simp) a
  rw [← safeguardCumUtil_seq_eq_sum (mormScale d) (mormEta n) ν T]
  exact adversarial_regret_bound hn hd hcard hadv hT

/-- Cumulative payoff gap of safeguarded MORM against any mixed comparator strategy
$\vec{y} \in \Delta(A)$ under an arbitrary utility sequence $\vec{\nu}^{(t)} \in [0, 1]^A$. -/
theorem sum_inner_sub_safeguardStrategy_le {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A] (hcard : Fintype.card A ≤ d)
    {ν : ℕ → A → ℝ} (hν : ∀ t, 1 ≤ t → ∀ a, ν t a ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (hT : 1 ≤ T) (y : Convexity.StdSimplex ℝ A) :
    let adv : List (Convexity.StdSimplex ℝ A) → A → ℝ := fun hist ↦ ν hist.length
    let x : ℕ → Convexity.StdSimplex ℝ A := safeguardStrategy (mormScale d) (mormEta n) adv
    ∑ t ∈ Finset.Ico 1 (T + 1), (∑ a, y.weights a * ν t a - ∑ a, (x t).weights a * ν t a) ≤
      96 * Real.sqrt n * (2 + Real.log d) + 21 * Real.sqrt ((T : ℝ) * (2 + Real.log d)) :=
  (sum_inner_sub_le_externalRegret _ ν T y).trans (adversarial_regret_bound_seq hn hd hcard hν hT)

end AdversarialRegret

end Papers.arxiv_2609_21976
