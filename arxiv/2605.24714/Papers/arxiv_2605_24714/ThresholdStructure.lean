module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Zanni, Mohamad Assaad, Touraj
   Soleymani, "Age of Information Optimization for Status Updates in Integrated Sensing and
   Communication Systems", arXiv:2605.24714 (v1), https://arxiv.org/abs/2605.24714v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24714.MarginalIncrements

/-!
# Action-Difference Monotonicity and Optimal Switching-Threshold Policy (Lemmas 9–10, Theorem 1)

This module formalizes Sections 3.2.2–3.2.3, Theorem 1, and Appendices F–G of the single
process-monitor analysis: the action-difference functions `delta01`, `delta02`, and `delta21`
(eq. `\eqref{eq:deltas}`), their coordinatewise monotonicity in `α^m` (Lemma 9) and
antitonicity in `α^b` (Lemma 10), the switching regions `senseRegion` and `commRegion`, the
monotone switching boundaries `threshold1, threshold2 : ℕ → WithTop ℕ`, the two-threshold
characterization of the optimal stationary policy `optPolicy` (Theorem 1), and instantiation on
the Section 5.1 parameter witness `sec51Params`.

## Main declarations

* `Papers.arxiv_2605_24714.delta01`, `Papers.arxiv_2605_24714.delta02`,
  `Papers.arxiv_2605_24714.delta21`: action-difference functions `Δ^*_{01}`, `Δ^*_{02}`, and
  `Δ^*_{21}` with explicit forms (`delta01_eq`, `delta02_eq`, `delta21_eq`) and policy
  equivalences (`optPolicy_eq_sense_iff_delta`, `optPolicy_eq_comm_iff_delta`,
  `optPolicy_eq_joint_iff_delta`).
* `Papers.arxiv_2605_24714.delta01_nondecreasing_am`,
  `Papers.arxiv_2605_24714.delta21_nondecreasing_am`,
  `Papers.arxiv_2605_24714.delta02_nondecreasing_am`,
  `Papers.arxiv_2605_24714.deltas_nondecreasing_am`: monotonicity in `α^m` (Lemma 9).
* `Papers.arxiv_2605_24714.delta01_nonincreasing_ab`,
  `Papers.arxiv_2605_24714.delta02_nonincreasing_ab`: antitonicity in `α^b` (Lemma 10).
* `Papers.arxiv_2605_24714.senseRegion`, `Papers.arxiv_2605_24714.commRegion`,
  `Papers.arxiv_2605_24714.threshold1`, `Papers.arxiv_2605_24714.threshold2`:
  initial/terminal switching segments and monotone switching boundaries `τ₁ ≤ τ₂`.
* `Papers.arxiv_2605_24714.policy_threshold_structure`,
  `Papers.arxiv_2605_24714.sec51Params_threshold_structure`: switching-threshold structure of
  the optimal stationary policy (Theorem 1) and Section 5.1 intended-domain witness.

## Source correspondence

* `Journal.tex` (`arXiv:2605.24714v1`):
  * Section 3.2.2, eq. (`\eqref{eq:deltas}`): `delta01`, `delta02`, `delta21`, `delta01_eq`,
    `delta02_eq`, `delta21_eq`.
  * Lemma 9 (`\label{lemma:delta-non-decreasing-in-a_s}`, Appendix F):
    `delta01_nondecreasing_am`, `delta21_nondecreasing_am`, `delta02_nondecreasing_am`,
    `deltas_nondecreasing_am`.
  * Lemma 10 (`\label{lemma:delta-non-increasing-in-a_b}`, Appendix G):
    `delta01_nonincreasing_ab`, `delta02_nonincreasing_ab`.
  * Section 3.2.3 & Theorem 1: `senseRegion`, `commRegion`,
    `threshold1`, `threshold2`, `optPolicy_eq_threshold`, `policy_threshold_structure`.
  * Section 5.1 witness: `sec51Params_threshold_structure`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2605_24714

/-! ### Action-Difference Functions and Optimal Policy Characterizations -/

/-- Action-difference function `Δ^*_{01}(s) = Q^*_0(s) - Q^*_1(s)`. -/
noncomputable def delta01 (p : ISACParams) (s : ReachableState) : ℝ :=
  optQ p s .sense - optQ p s .comm

/-- Equational unfolding of `delta01`. -/
theorem delta01_def (p : ISACParams) (s : ReachableState) :
    delta01 p s = optQ p s .sense - optQ p s .comm := rfl

@[simp, grind =]
theorem delta01_apply (p : ISACParams) (s : ReachableState) :
    delta01 p s = optQ p s .sense - optQ p s .comm := rfl

/-- Action-difference function `Δ^*_{02}(s) = Q^*_0(s) - Q^*_2(s)`. -/
noncomputable def delta02 (p : ISACParams) (s : ReachableState) : ℝ :=
  optQ p s .sense - optQ p s .joint

/-- Equational unfolding of `delta02`. -/
theorem delta02_def (p : ISACParams) (s : ReachableState) :
    delta02 p s = optQ p s .sense - optQ p s .joint := rfl

@[simp, grind =]
theorem delta02_apply (p : ISACParams) (s : ReachableState) :
    delta02 p s = optQ p s .sense - optQ p s .joint := rfl

/-- Action-difference function `Δ^*_{21}(s) = Q^*_2(s) - Q^*_1(s)`. -/
noncomputable def delta21 (p : ISACParams) (s : ReachableState) : ℝ :=
  optQ p s .joint - optQ p s .comm

/-- Equational unfolding of `delta21`. -/
theorem delta21_def (p : ISACParams) (s : ReachableState) :
    delta21 p s = optQ p s .joint - optQ p s .comm := rfl

@[simp, grind =]
theorem delta21_apply (p : ISACParams) (s : ReachableState) :
    delta21 p s = optQ p s .joint - optQ p s .comm := rfl

/-- Explicit expansion (`\eqref{eq:deltas}`) of `delta01 p s`. -/
theorem delta01_eq (p : ISACParams) (s : ReachableState) :
    delta01 p s =
      (p.c₀ - p.c₁) + p.γ * p.lam₀ * optVal p (succState s .sense) -
        p.γ * p.lam₁ * optVal p (succState s .comm) +
        p.γ * (p.lam₁ - p.lam₀) * optVal p (failState s) := by
  rw [delta01_apply, optQ_sense, optQ_comm]
  ring

/-- Explicit expansion (`\eqref{eq:deltas}`) of `delta02 p s`. -/
theorem delta02_eq (p : ISACParams) (s : ReachableState) :
    delta02 p s =
      (p.c₀ - p.c₂) + p.γ * p.lam₀ * optVal p (succState s .sense) -
        p.γ * p.lam₂ * optVal p (succState s .joint) +
        p.γ * (p.lam₂ - p.lam₀) * optVal p (failState s) := by
  rw [delta02_apply, optQ_sense, optQ_joint]
  ring

/-- Explicit expansion (`\eqref{eq:deltas}`) of `delta21 p s`. -/
theorem delta21_eq (p : ISACParams) (s : ReachableState) :
    delta21 p s =
      (p.c₂ - p.c₁) + p.γ * p.lam₂ * optVal p (succState s .joint) -
        p.γ * p.lam₁ * optVal p (succState s .comm) +
        p.γ * (p.lam₁ - p.lam₂) * optVal p (failState s) := by
  rw [delta21_apply, optQ_joint, optQ_comm]
  ring

/-- Equivalence `optPolicy p s = .sense ↔ delta01 p s ≤ 0 ∧ delta02 p s ≤ 0`. -/
theorem optPolicy_eq_sense_iff_delta (p : ISACParams) (s : ReachableState) :
    optPolicy p s = .sense ↔ delta01 p s ≤ 0 ∧ delta02 p s ≤ 0 := by
  rw [optPolicy_eq_sense_iff, delta01_apply, delta02_apply, sub_nonpos, sub_nonpos]

/-- Equivalence `optPolicy p s = .comm ↔ 0 < delta01 p s ∧ 0 ≤ delta21 p s`. -/
theorem optPolicy_eq_comm_iff_delta (p : ISACParams) (s : ReachableState) :
    optPolicy p s = .comm ↔ 0 < delta01 p s ∧ 0 ≤ delta21 p s := by
  rw [optPolicy_eq_comm_iff, delta01_apply, delta21_apply, sub_pos, sub_nonneg]

/-- Characterization of `optPolicy p s = .joint` in terms of `delta01`, `delta02`, `delta21`. -/
theorem optPolicy_eq_joint_iff_delta (p : ISACParams) (s : ReachableState) :
    optPolicy p s = .joint ↔
      ¬ (delta01 p s ≤ 0 ∧ delta02 p s ≤ 0) ∧ ¬ (0 < delta01 p s ∧ 0 ≤ delta21 p s) := by
  rw [optPolicy_eq_joint_iff, delta01_apply, delta02_apply, delta21_apply]
  simp only [sub_nonpos, sub_pos, sub_nonneg]

private lemma succState_mkState_sense' (m b : ℕ) (hb : 1 ≤ b) (hbm : b ≤ m) :
    succState (ReachableState.mkState m b hb hbm) .sense =
      ReachableState.mkState (m + 1) 1 le_rfl (by omega) := by
  ext <;> rfl

private lemma succState_mkState_comm' (m b : ℕ) (hb : 1 ≤ b) (hbm : b ≤ m) :
    succState (ReachableState.mkState m b hb hbm) .comm =
      ReachableState.mkState (b + 1) (b + 1) (by omega) le_rfl := by
  ext <;> rfl

private lemma succState_mkState_joint' (m b : ℕ) (hb : 1 ≤ b) (hbm : b ≤ m) :
    succState (ReachableState.mkState m b hb hbm) .joint =
      ReachableState.mkState (b + 1) 1 le_rfl (by omega) := by
  ext <;> rfl

private lemma failState_mkState' (m b : ℕ) (hb : 1 ≤ b) (hbm : b ≤ m) :
    failState (ReachableState.mkState m b hb hbm) =
      ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega) := by
  ext <;> rfl

/-! ### Monotonicity in `α^m` and Antitonicity in `α^b` (Lemmas 9 and 10) -/

/-- One-step monotonicity of `delta01` in `α^m` for `1 ≤ b ≤ m`. -/
theorem delta01_succ_am {p : ISACParams} (hp : IsOrderedISAC p) (m b : ℕ) (hb : 1 ≤ b)
    (hbm : b ≤ m) :
    delta01 p (ReachableState.mkState m b hb hbm) ≤
      delta01 p (ReachableState.mkState (m + 1) b hb (by omega)) := by
  rw [delta01_eq, delta01_eq, succState_mkState_sense', succState_mkState_sense',
    succState_mkState_comm', succState_mkState_comm', failState_mkState', failState_mkState']
  set d1 := optVal p (ReachableState.mkState (m + 2) 1 le_rfl (by omega)) -
    optVal p (ReachableState.mkState (m + 1) 1 le_rfl (by omega))
  set d2 := optVal p (ReachableState.mkState (m + 2) (b + 1) (by omega) (by omega)) -
    optVal p (ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega))
  have hd1 : 0 ≤ d1 := sub_nonneg.mpr
    ((optVal_inClassF hp).1 (ReachableState.le_def.mpr ⟨by simp, le_rfl⟩))
  have hd2 : 0 ≤ d2 := sub_nonneg.mpr
    ((optVal_inClassF hp).1 (ReachableState.le_def.mpr ⟨by simp, le_rfl⟩))
  have h1 : 0 ≤ p.γ * p.lam₀ * d1 :=
    mul_nonneg (mul_nonneg hp.γ_pos.le hp.lam₀_pos.le) hd1
  have h2 : 0 ≤ p.γ * (p.lam₁ - p.lam₀) * d2 :=
    mul_nonneg (mul_nonneg hp.γ_pos.le (sub_nonneg.mpr hp.lam₀_le_lam₁)) hd2
  have hid :
      ((p.c₀ - p.c₁) +
        p.γ * p.lam₀ * optVal p (ReachableState.mkState (m + 1 + 1) 1 le_rfl (by omega)) -
        p.γ * p.lam₁ * optVal p (ReachableState.mkState (b + 1) (b + 1) (by omega) le_rfl) +
        p.γ * (p.lam₁ - p.lam₀) *
          optVal p (ReachableState.mkState (m + 1 + 1) (b + 1) (by omega) (by omega))) -
      ((p.c₀ - p.c₁) +
        p.γ * p.lam₀ * optVal p (ReachableState.mkState (m + 1) 1 le_rfl (by omega)) -
        p.γ * p.lam₁ * optVal p (ReachableState.mkState (b + 1) (b + 1) (by omega) le_rfl) +
        p.γ * (p.lam₁ - p.lam₀) *
          optVal p (ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega))) =
        p.γ * p.lam₀ * d1 + p.γ * (p.lam₁ - p.lam₀) * d2 := by
    dsimp only [d1, d2]
    ring
  linarith

/-- One-step monotonicity of `delta21` in `α^m` for `1 ≤ b ≤ m`. -/
theorem delta21_succ_am {p : ISACParams} (hp : IsOrderedISAC p) (m b : ℕ) (hb : 1 ≤ b)
    (hbm : b ≤ m) :
    delta21 p (ReachableState.mkState m b hb hbm) ≤
      delta21 p (ReachableState.mkState (m + 1) b hb (by omega)) := by
  rw [delta21_eq, delta21_eq, succState_mkState_joint', succState_mkState_joint',
    succState_mkState_comm', succState_mkState_comm', failState_mkState', failState_mkState']
  set d2 := optVal p (ReachableState.mkState (m + 2) (b + 1) (by omega) (by omega)) -
    optVal p (ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega))
  have hd2 : 0 ≤ d2 := sub_nonneg.mpr
    ((optVal_inClassF hp).1 (ReachableState.le_def.mpr ⟨by simp, le_rfl⟩))
  have h2 : 0 ≤ p.γ * (p.lam₁ - p.lam₂) * d2 :=
    mul_nonneg (mul_nonneg hp.γ_pos.le (sub_nonneg.mpr hp.lam₂_le_lam₁)) hd2
  have hid :
      ((p.c₂ - p.c₁) +
        p.γ * p.lam₂ * optVal p (ReachableState.mkState (b + 1) 1 le_rfl (by omega)) -
        p.γ * p.lam₁ * optVal p (ReachableState.mkState (b + 1) (b + 1) (by omega) le_rfl) +
        p.γ * (p.lam₁ - p.lam₂) *
          optVal p (ReachableState.mkState (m + 1 + 1) (b + 1) (by omega) (by omega))) -
      ((p.c₂ - p.c₁) +
        p.γ * p.lam₂ * optVal p (ReachableState.mkState (b + 1) 1 le_rfl (by omega)) -
        p.γ * p.lam₁ * optVal p (ReachableState.mkState (b + 1) (b + 1) (by omega) le_rfl) +
        p.γ * (p.lam₁ - p.lam₂) *
          optVal p (ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega))) =
        p.γ * (p.lam₁ - p.lam₂) * d2 := by
    dsimp only [d2]
    ring
  linarith

/-- One-step monotonicity of `delta02` in `α^m` under `IsAdmissibleGamma p`. -/
theorem delta02_succ_am {p : ISACParams} (hp : IsOrderedISAC p) (hγ : IsAdmissibleGamma p)
    (m b : ℕ) (hb : 1 ≤ b) (hbm : b ≤ m) :
    delta02 p (ReachableState.mkState m b hb hbm) ≤
      delta02 p (ReachableState.mkState (m + 1) b hb (by omega)) := by
  rw [delta02_eq, delta02_eq, succState_mkState_sense', succState_mkState_sense',
    succState_mkState_joint', succState_mkState_joint', failState_mkState', failState_mkState']
  set d1 := optVal p (ReachableState.mkState (m + 2) 1 le_rfl (by omega)) -
    optVal p (ReachableState.mkState (m + 1) 1 le_rfl (by omega))
  set d2 := optVal p (ReachableState.mkState (m + 2) (b + 1) (by omega) (by omega)) -
    optVal p (ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega))
  have hd1 : 1 / (1 - p.γ + p.γ * p.lam₁) ≤ d1 := by
    simpa only [d1, Nat.add_assoc] using
      optVal_horizontal_lower_bound hp (m + 1) 1 le_rfl (by omega)
  have hd2 : d2 ≤ 1 / (1 - p.γ) :=
    (optVal_local_upper_bound hp (by simp) (by simp) (by simp) (by simp)).2
  have hadm : (p.lam₀ - p.lam₂) / (1 - p.γ) ≤ p.lam₀ / (1 - p.γ + p.γ * p.lam₁) :=
    hγ.div_le_div hp
  have hmul1 : p.lam₀ / (1 - p.γ + p.γ * p.lam₁) ≤ p.lam₀ * d1 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hd1 hp.lam₀_pos.le
  have hmul2 : (p.lam₀ - p.lam₂) * d2 ≤ (p.lam₀ - p.lam₂) / (1 - p.γ) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hd2 (sub_nonneg.mpr hp.lam₂_le_lam₀)
  have hcomb : 0 ≤ p.lam₀ * d1 - (p.lam₀ - p.lam₂) * d2 := by linarith
  have hγcomb : 0 ≤ p.γ * (p.lam₀ * d1 - (p.lam₀ - p.lam₂) * d2) :=
    mul_nonneg hp.γ_pos.le hcomb
  have hid :
      ((p.c₀ - p.c₂) +
        p.γ * p.lam₀ * optVal p (ReachableState.mkState (m + 1 + 1) 1 le_rfl (by omega)) -
        p.γ * p.lam₂ * optVal p (ReachableState.mkState (b + 1) 1 le_rfl (by omega)) +
        p.γ * (p.lam₂ - p.lam₀) *
          optVal p (ReachableState.mkState (m + 1 + 1) (b + 1) (by omega) (by omega))) -
      ((p.c₀ - p.c₂) +
        p.γ * p.lam₀ * optVal p (ReachableState.mkState (m + 1) 1 le_rfl (by omega)) -
        p.γ * p.lam₂ * optVal p (ReachableState.mkState (b + 1) 1 le_rfl (by omega)) +
        p.γ * (p.lam₂ - p.lam₀) *
          optVal p (ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega))) =
        p.γ * (p.lam₀ * d1 - (p.lam₀ - p.lam₂) * d2) := by
    dsimp only [d1, d2]
    ring
  linarith

/-- Lemma 9 (`\label{lemma:delta-non-decreasing-in-a_s}`, part 1):
`delta01` is nondecreasing in `α^m` for fixed `α^b`. -/
theorem delta01_nondecreasing_am {p : ISACParams} (hp : IsOrderedISAC p) {m₁ m₂ b : ℕ}
    (hb : 1 ≤ b) (hbm₁ : b ≤ m₁) (h12 : m₁ ≤ m₂) :
    delta01 p (ReachableState.mkState m₁ b hb hbm₁) ≤
      delta01 p (ReachableState.mkState m₂ b hb (by omega)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep := delta01_succ_am hp (m₁ + k) b hb (by omega)
    simpa only [Nat.add_assoc] using hprev.trans hstep

/-- Lemma 9 (`\label{lemma:delta-non-decreasing-in-a_s}`, part 2):
`delta21` is nondecreasing in `α^m` for fixed `α^b`. -/
theorem delta21_nondecreasing_am {p : ISACParams} (hp : IsOrderedISAC p) {m₁ m₂ b : ℕ}
    (hb : 1 ≤ b) (hbm₁ : b ≤ m₁) (h12 : m₁ ≤ m₂) :
    delta21 p (ReachableState.mkState m₁ b hb hbm₁) ≤
      delta21 p (ReachableState.mkState m₂ b hb (by omega)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep := delta21_succ_am hp (m₁ + k) b hb (by omega)
    simpa only [Nat.add_assoc] using hprev.trans hstep

/-- Lemma 9 (`\label{lemma:delta-non-decreasing-in-a_s}`, part 3):
under `IsAdmissibleGamma p`, `delta02` is nondecreasing in `α^m` for fixed `α^b`. -/
theorem delta02_nondecreasing_am {p : ISACParams} (hp : IsOrderedISAC p)
    (hγ : IsAdmissibleGamma p) {m₁ m₂ b : ℕ} (hb : 1 ≤ b) (hbm₁ : b ≤ m₁) (h12 : m₁ ≤ m₂) :
    delta02 p (ReachableState.mkState m₁ b hb hbm₁) ≤
      delta02 p (ReachableState.mkState m₂ b hb (by omega)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep := delta02_succ_am hp hγ (m₁ + k) b hb (by omega)
    simpa only [Nat.add_assoc] using hprev.trans hstep

/-- Lemma 9: for fixed `α^b`, all three
action-difference functions `delta01`, `delta02`, and `delta21` are nondecreasing in `α^m`. -/
theorem deltas_nondecreasing_am {p : ISACParams} (hp : IsOrderedISAC p) (hγ : IsAdmissibleGamma p)
    {m₁ m₂ b : ℕ} (hb : 1 ≤ b) (hbm₁ : b ≤ m₁) (h12 : m₁ ≤ m₂) :
    delta01 p (ReachableState.mkState m₁ b hb hbm₁) ≤
        delta01 p (ReachableState.mkState m₂ b hb (by omega)) ∧
      delta02 p (ReachableState.mkState m₁ b hb hbm₁) ≤
        delta02 p (ReachableState.mkState m₂ b hb (by omega)) ∧
      delta21 p (ReachableState.mkState m₁ b hb hbm₁) ≤
        delta21 p (ReachableState.mkState m₂ b hb (by omega)) :=
  ⟨delta01_nondecreasing_am hp hb hbm₁ h12,
    delta02_nondecreasing_am hp hγ hb hbm₁ h12,
    delta21_nondecreasing_am hp hb hbm₁ h12⟩

/-- One-step antitonicity of `delta01` in `α^b` for `1 ≤ b` and `b + 1 ≤ m`. -/
theorem delta01_succ_ab {p : ISACParams} (hp : IsOrderedISAC p) (m b : ℕ) (hb : 1 ≤ b)
    (hbm : b + 1 ≤ m) :
    delta01 p (ReachableState.mkState m (b + 1) (by omega) hbm) ≤
      delta01 p (ReachableState.mkState m b hb (by omega)) := by
  rw [delta01_eq, delta01_eq, succState_mkState_sense', succState_mkState_sense',
    succState_mkState_comm', succState_mkState_comm', failState_mkState', failState_mkState']
  have hC_le : vertIncC p m b hb hbm ≤ diagIncB p (b + 1) (by omega) :=
    vertIncC_le_diagIncB hp m b hb hbm
  have hB_nn : 0 ≤ diagIncB p (b + 1) (by omega) := diagIncB_nonneg hp (b + 1) (by omega)
  have hid :
      ((p.c₀ - p.c₁) +
        p.γ * p.lam₀ * optVal p (ReachableState.mkState (m + 1) 1 le_rfl (by omega)) -
        p.γ * p.lam₁ *
          optVal p (ReachableState.mkState (b + 1 + 1) (b + 1 + 1) (by omega) le_rfl) +
        p.γ * (p.lam₁ - p.lam₀) *
          optVal p (ReachableState.mkState (m + 1) (b + 1 + 1) (by omega) (by omega))) -
      ((p.c₀ - p.c₁) +
        p.γ * p.lam₀ * optVal p (ReachableState.mkState (m + 1) 1 le_rfl (by omega)) -
        p.γ * p.lam₁ * optVal p (ReachableState.mkState (b + 1) (b + 1) (by omega) le_rfl) +
        p.γ * (p.lam₁ - p.lam₀) *
          optVal p (ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega))) =
        p.γ * ((p.lam₁ - p.lam₀) * vertIncC p m b hb hbm -
          p.lam₁ * diagIncB p (b + 1) (by omega)) := by
    rw [vertIncC_apply, diagIncB_apply]
    simp only [Nat.add_assoc]
    ring
  have h1 : (p.lam₁ - p.lam₀) * vertIncC p m b hb hbm ≤
      (p.lam₁ - p.lam₀) * diagIncB p (b + 1) (by omega) :=
    mul_le_mul_of_nonneg_left hC_le (sub_nonneg.mpr hp.lam₀_le_lam₁)
  have h2 : (p.lam₁ - p.lam₀) * diagIncB p (b + 1) (by omega) -
      p.lam₁ * diagIncB p (b + 1) (by omega) =
      -(p.lam₀ * diagIncB p (b + 1) (by omega)) := by ring
  have h3 : 0 ≤ p.lam₀ * diagIncB p (b + 1) (by omega) :=
    mul_nonneg hp.lam₀_pos.le hB_nn
  have hbr : (p.lam₁ - p.lam₀) * vertIncC p m b hb hbm -
      p.lam₁ * diagIncB p (b + 1) (by omega) ≤ 0 := by linarith
  have hγbr : p.γ * ((p.lam₁ - p.lam₀) * vertIncC p m b hb hbm -
      p.lam₁ * diagIncB p (b + 1) (by omega)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hp.γ_pos.le hbr
  linarith

/-- One-step antitonicity of `delta02` in `α^b` for `1 ≤ b` and `b + 1 ≤ m`. -/
theorem delta02_succ_ab {p : ISACParams} (hp : IsOrderedISAC p) (m b : ℕ) (hb : 1 ≤ b)
    (hbm : b + 1 ≤ m) :
    delta02 p (ReachableState.mkState m (b + 1) (by omega) hbm) ≤
      delta02 p (ReachableState.mkState m b hb (by omega)) := by
  rw [delta02_eq, delta02_eq, succState_mkState_sense', succState_mkState_sense',
    succState_mkState_joint', succState_mkState_joint', failState_mkState', failState_mkState']
  have hid :
      ((p.c₀ - p.c₂) +
        p.γ * p.lam₀ * optVal p (ReachableState.mkState (m + 1) 1 le_rfl (by omega)) -
        p.γ * p.lam₂ * optVal p (ReachableState.mkState (b + 1 + 1) 1 le_rfl (by omega)) +
        p.γ * (p.lam₂ - p.lam₀) *
          optVal p (ReachableState.mkState (m + 1) (b + 1 + 1) (by omega) (by omega))) -
      ((p.c₀ - p.c₂) +
        p.γ * p.lam₀ * optVal p (ReachableState.mkState (m + 1) 1 le_rfl (by omega)) -
        p.γ * p.lam₂ * optVal p (ReachableState.mkState (b + 1) 1 le_rfl (by omega)) +
        p.γ * (p.lam₂ - p.lam₀) *
          optVal p (ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega))) =
        -(p.γ * (p.lam₂ * horizIncA p b + (p.lam₀ - p.lam₂) * vertIncC p m b hb hbm)) := by
    rw [horizIncA_apply, vertIncC_apply]
    simp only [Nat.add_assoc]
    ring
  have h1 : 0 ≤ p.lam₂ * horizIncA p b :=
    mul_nonneg hp.lam₂_pos.le (horizIncA_nonneg hp b)
  have h2 : 0 ≤ (p.lam₀ - p.lam₂) * vertIncC p m b hb hbm :=
    mul_nonneg (sub_nonneg.mpr hp.lam₂_le_lam₀) (vertIncC_nonneg hp m b hb hbm)
  have h3 : 0 ≤ p.γ * (p.lam₂ * horizIncA p b + (p.lam₀ - p.lam₂) * vertIncC p m b hb hbm) :=
    mul_nonneg hp.γ_pos.le (add_nonneg h1 h2)
  linarith

/-- Lemma 10 (`\label{lemma:delta-non-increasing-in-a_b}`, part 1):
`delta01` is nonincreasing in `α^b` for fixed `α^m`. -/
theorem delta01_nonincreasing_ab {p : ISACParams} (hp : IsOrderedISAC p) {m b₁ b₂ : ℕ}
    (hb₁ : 1 ≤ b₁) (h12 : b₁ ≤ b₂) (hb₂m : b₂ ≤ m) :
    delta01 p (ReachableState.mkState m b₂ (by omega) hb₂m) ≤
      delta01 p (ReachableState.mkState m b₁ hb₁ (by omega)) := by
  have hrec : ∀ (k : ℕ) (hk : b₁ + k ≤ m),
      delta01 p (ReachableState.mkState m (b₁ + k) (by omega) hk) ≤
        delta01 p (ReachableState.mkState m b₁ hb₁ (by omega)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hstep := delta01_succ_ab hp m (b₁ + k) (by omega) (by omega)
      have hstep' : delta01 p (ReachableState.mkState m (b₁ + (k + 1)) (by omega) hk) ≤
          delta01 p (ReachableState.mkState m (b₁ + k) (by omega) (by omega)) := by
        simpa only [Nat.add_assoc] using hstep
      exact hstep'.trans hprev
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
  exact hrec k hb₂m

/-- Lemma 10 (`\label{lemma:delta-non-increasing-in-a_b}`, part 2):
`delta02` is nonincreasing in `α^b` for fixed `α^m`. -/
theorem delta02_nonincreasing_ab {p : ISACParams} (hp : IsOrderedISAC p) {m b₁ b₂ : ℕ}
    (hb₁ : 1 ≤ b₁) (h12 : b₁ ≤ b₂) (hb₂m : b₂ ≤ m) :
    delta02 p (ReachableState.mkState m b₂ (by omega) hb₂m) ≤
      delta02 p (ReachableState.mkState m b₁ hb₁ (by omega)) := by
  have hrec : ∀ (k : ℕ) (hk : b₁ + k ≤ m),
      delta02 p (ReachableState.mkState m (b₁ + k) (by omega) hk) ≤
        delta02 p (ReachableState.mkState m b₁ hb₁ (by omega)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hstep := delta02_succ_ab hp m (b₁ + k) (by omega) (by omega)
      have hstep' : delta02 p (ReachableState.mkState m (b₁ + (k + 1)) (by omega) hk) ≤
          delta02 p (ReachableState.mkState m (b₁ + k) (by omega) (by omega)) := by
        simpa only [Nat.add_assoc] using hstep
      exact hstep'.trans hprev
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
  exact hrec k hb₂m

/-! ### Switching Regions, Thresholds `τ₁, τ₂`, and Theorem 1 -/

/-- Sensing region `𝒜₀(b)` along row `b`: states `(m, b)` with `1 ≤ b ≤ m` where
`delta01 ≤ 0` and `delta02 ≤ 0`. -/
def senseRegion (p : ISACParams) (b : ℕ) : Set ℕ :=
  {m : ℕ | ∃ (hb : 1 ≤ b) (hbm : b ≤ m),
    let s := ReachableState.mkState m b hb hbm
    delta01 p s ≤ 0 ∧ delta02 p s ≤ 0}

/-- Communication region `𝒜₁(b)` along row `b`: states `(m, b)` with `1 ≤ b ≤ m` where
`0 < delta01` and `0 ≤ delta21`. -/
def commRegion (p : ISACParams) (b : ℕ) : Set ℕ :=
  {m : ℕ | ∃ (hb : 1 ≤ b) (hbm : b ≤ m),
    let s := ReachableState.mkState m b hb hbm
    0 < delta01 p s ∧ 0 ≤ delta21 p s}

/-- Lower switching threshold `τ₁(b) = sup 𝒜₀(b) ∈ ℕ ∪ {⊤}`. -/
noncomputable def threshold1 (p : ISACParams) (b : ℕ) : WithTop ℕ := by
  classical
  exact if BddAbove (senseRegion p b) then (sSup (senseRegion p b) : ℕ) else ⊤

/-- Upper switching threshold `τ₂(b) = inf 𝒜₁(b) - 1` if `𝒜₁(b) ≠ ∅`, else `⊤`. -/
noncomputable def threshold2 (p : ISACParams) (b : ℕ) : WithTop ℕ := by
  classical
  exact if h : ∃ n, n ∈ commRegion p b then ((Nat.find h - 1 : ℕ) : WithTop ℕ) else ⊤

private lemma diag_mem_senseRegion {p : ISACParams} (hp : IsOrderedISAC p) {b : ℕ}
    (hb : 1 ≤ b) :
    b ∈ senseRegion p b := by
  refine ⟨hb, le_rfl, ?_⟩
  have hq := optQ_diagonal_le hp b hb
  dsimp only at hq ⊢
  rw [delta01_apply, delta02_apply]
  exact ⟨sub_nonpos.mpr hq.1, sub_nonpos.mpr hq.2⟩

private lemma senseRegion_downward {p : ISACParams} (hp : IsOrderedISAC p)
    (hγ : IsAdmissibleGamma p) {b m₁ m₂ : ℕ} (hbm₁ : b ≤ m₁) (h12 : m₁ ≤ m₂)
    (hm₂ : m₂ ∈ senseRegion p b) :
    m₁ ∈ senseRegion p b := by
  rcases hm₂ with ⟨hb, _, h01, h02⟩
  refine ⟨hb, hbm₁, ?_, ?_⟩
  · exact (delta01_nondecreasing_am hp hb hbm₁ h12).trans h01
  · exact (delta02_nondecreasing_am hp hγ hb hbm₁ h12).trans h02

private lemma commRegion_upward {p : ISACParams} (hp : IsOrderedISAC p) {b m₁ m₂ : ℕ}
    (h12 : m₁ ≤ m₂) (hm₁ : m₁ ∈ commRegion p b) :
    m₂ ∈ commRegion p b := by
  rcases hm₁ with ⟨hb, hbm₁, h01, h21⟩
  refine ⟨hb, hbm₁.trans h12, ?_, ?_⟩
  · exact h01.trans_le (delta01_nondecreasing_am hp hb hbm₁ h12)
  · exact h21.trans (delta21_nondecreasing_am hp hb hbm₁ h12)

private lemma senseRegion_disjoint_commRegion (p : ISACParams) (b m : ℕ) :
    m ∈ senseRegion p b → m ∉ commRegion p b := by
  rintro ⟨_, _, h01, _⟩ ⟨_, _, h01', _⟩
  linarith

/-- Initial-segment characterization of `senseRegion`: for `1 ≤ b ≤ m`,
`m ∈ senseRegion p b ↔ (m : WithTop ℕ) ≤ threshold1 p b`. -/
theorem mem_senseRegion_iff_le_threshold1 {p : ISACParams} (hp : IsOrderedISAC p)
    (hγ : IsAdmissibleGamma p) {b m : ℕ} (hb : 1 ≤ b) (hbm : b ≤ m) :
    m ∈ senseRegion p b ↔ (m : WithTop ℕ) ≤ threshold1 p b := by
  classical
  rw [threshold1]
  split_ifs with hB
  · rw [Nat.cast_le]
    constructor
    · intro hm
      exact le_csSup hB hm
    · intro hm
      have hne : (senseRegion p b).Nonempty := ⟨b, diag_mem_senseRegion hp hb⟩
      have hsup : sSup (senseRegion p b) ∈ senseRegion p b := Nat.sSup_mem hne hB
      exact senseRegion_downward hp hγ hbm hm hsup
  · constructor
    · intro _
      exact le_top
    · intro _
      have hex : ∃ m' ∈ senseRegion p b, m < m' := by
        by_contra hnot
        exact hB ⟨m, fun x hx ↦ not_lt.mp fun hlt ↦ hnot ⟨x, hx, hlt⟩⟩
      rcases hex with ⟨m', hm', hmm'⟩
      exact senseRegion_downward hp hγ hbm hmm'.le hm'

/-- Terminal-segment characterization of `commRegion`:
`m ∈ commRegion p b ↔ threshold2 p b < (m : WithTop ℕ)`. -/
theorem mem_commRegion_iff_threshold2_lt {p : ISACParams} (hp : IsOrderedISAC p) (b m : ℕ) :
    m ∈ commRegion p b ↔ threshold2 p b < (m : WithTop ℕ) := by
  classical
  rw [threshold2]
  split_ifs with h
  · rw [Nat.cast_lt]
    have hm₀_mem : Nat.find h ∈ commRegion p b := Nat.find_spec h
    rcases hm₀_mem with ⟨hb, hbm₀, _⟩
    have hm₀_pos : 1 ≤ Nat.find h := hb.trans hbm₀
    constructor
    · intro hm
      have hle : Nat.find h ≤ m := Nat.find_min' h hm
      omega
    · intro hlt
      have hle : Nat.find h ≤ m := by omega
      exact commRegion_upward hp hle (Nat.find_spec h)
  · constructor
    · intro hm
      exact absurd ⟨m, hm⟩ h
    · intro hlt
      exact absurd hlt not_top_lt

/-- Lower bound `(b : WithTop ℕ) ≤ threshold1 p b` for every `1 ≤ b`. -/
theorem le_threshold1 {p : ISACParams} (hp : IsOrderedISAC p) (b : ℕ) (hb : 1 ≤ b) :
    (b : WithTop ℕ) ≤ threshold1 p b := by
  classical
  rw [threshold1]
  split_ifs with hB
  · exact Nat.cast_le.mpr (le_csSup hB (diag_mem_senseRegion hp hb))
  · exact le_top

/-- Ordering of switching thresholds: `threshold1 p b ≤ threshold2 p b` for every `1 ≤ b`. -/
theorem threshold1_le_threshold2 {p : ISACParams} (hp : IsOrderedISAC p) (b : ℕ) (hb : 1 ≤ b) :
    threshold1 p b ≤ threshold2 p b := by
  classical
  rw [threshold1, threshold2]
  split_ifs with hB hne1 hne2
  · rw [Nat.cast_le]
    have hm₀ : Nat.find hne1 ∈ commRegion p b := Nat.find_spec hne1
    rcases hm₀ with ⟨_, hbm₀, _⟩
    have hm₀_pos : 1 ≤ Nat.find hne1 := hb.trans hbm₀
    refine csSup_le ⟨b, diag_mem_senseRegion hp hb⟩ fun m hm ↦ ?_
    by_contra hnot
    have hle : Nat.find hne1 ≤ m := by omega
    exact senseRegion_disjoint_commRegion p b m hm
      (commRegion_upward hp hle (Nat.find_spec hne1))
  · exact le_top
  · exfalso
    have hm₀ : Nat.find hne2 ∈ commRegion p b := Nat.find_spec hne2
    refine hB ⟨Nat.find hne2, fun m hm ↦ ?_⟩
    by_contra hnot
    have hle : Nat.find hne2 ≤ m := by omega
    exact senseRegion_disjoint_commRegion p b m hm (commRegion_upward hp hle hm₀)
  · exact le_top

private lemma threshold1_succ {p : ISACParams} (hp : IsOrderedISAC p) (b : ℕ) (hb : 1 ≤ b) :
    threshold1 p b ≤ threshold1 p (b + 1) := by
  classical
  rw [threshold1, threshold1]
  split_ifs with hB0 hB1 hB1'
  · rw [Nat.cast_le]
    refine csSup_le ⟨b, diag_mem_senseRegion hp hb⟩ fun m hm ↦ ?_
    rcases hm with ⟨_, hbm, h01, h02⟩
    rcases eq_or_lt_of_le hbm with rfl | hlt
    · have hdiag1 : b + 1 ∈ senseRegion p (b + 1) := diag_mem_senseRegion hp (by omega)
      exact (Nat.le_succ b).trans (le_csSup hB1 hdiag1)
    · have hb1m : b + 1 ≤ m := hlt
      have hm1 : m ∈ senseRegion p (b + 1) := by
        refine ⟨by omega, hb1m, ?_, ?_⟩
        · exact (delta01_nonincreasing_ab hp hb (Nat.le_succ b) hb1m).trans h01
        · exact (delta02_nonincreasing_ab hp hb (Nat.le_succ b) hb1m).trans h02
      exact le_csSup hB1 hm1
  · exact le_top
  · exfalso
    refine hB0 ⟨sSup (senseRegion p (b + 1)) + b, fun m hm ↦ ?_⟩
    rcases hm with ⟨_, hbm, h01, h02⟩
    rcases eq_or_lt_of_le hbm with rfl | hlt
    · omega
    · have hb1m : b + 1 ≤ m := hlt
      have hm1 : m ∈ senseRegion p (b + 1) := by
        refine ⟨by omega, hb1m, ?_, ?_⟩
        · exact (delta01_nonincreasing_ab hp hb (Nat.le_succ b) hb1m).trans h01
        · exact (delta02_nonincreasing_ab hp hb (Nat.le_succ b) hb1m).trans h02
      exact (le_csSup hB1' hm1).trans (Nat.le_add_right _ _)
  · exact le_top

/-- Monotonicity of the lower switching threshold `threshold1 p`:
`1 ≤ b₁ → b₁ ≤ b₂ → threshold1 p b₁ ≤ threshold1 p b₂`. -/
theorem threshold1_monotone {p : ISACParams} (hp : IsOrderedISAC p) {b₁ b₂ : ℕ}
    (hb₁ : 1 ≤ b₁) (h12 : b₁ ≤ b₂) :
    threshold1 p b₁ ≤ threshold1 p b₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep := threshold1_succ hp (b₁ + k) (by omega)
    simpa only [Nat.add_assoc] using hprev.trans hstep

/-- Optimal sensing region characterization: if `(s.αm : WithTop ℕ) ≤ threshold1 p s.αb`, then
`optPolicy p s = .sense`. -/
theorem optPolicy_eq_sense_of_le_threshold1 {p : ISACParams} (hp : IsOrderedISAC p)
    (hγ : IsAdmissibleGamma p) (s : ReachableState)
    (hs : (s.αm : WithTop ℕ) ≤ threshold1 p s.αb) :
    optPolicy p s = .sense := by
  have hm := (mem_senseRegion_iff_le_threshold1 hp hγ s.one_le_αb s.αb_le_αm).mpr hs
  rcases hm with ⟨hb, hbm, h01, h02⟩
  have hs_eq : ReachableState.mkState s.αm s.αb hb hbm = s := by ext <;> rfl
  rw [hs_eq] at h01 h02
  exact (optPolicy_eq_sense_iff_delta p s).mpr ⟨h01, h02⟩

/-- Optimal communication region characterization: if `threshold2 p s.αb < (s.αm : WithTop ℕ)`,
then `optPolicy p s = .comm`. -/
theorem optPolicy_eq_comm_of_threshold2_lt {p : ISACParams} (hp : IsOrderedISAC p)
    (s : ReachableState) (hs : threshold2 p s.αb < (s.αm : WithTop ℕ)) :
    optPolicy p s = .comm := by
  have hm := (mem_commRegion_iff_threshold2_lt hp s.αb s.αm).mpr hs
  rcases hm with ⟨hb, hbm, h01, h21⟩
  have hs_eq : ReachableState.mkState s.αm s.αb hb hbm = s := by ext <;> rfl
  rw [hs_eq] at h01 h21
  exact (optPolicy_eq_comm_iff_delta p s).mpr ⟨h01, h21⟩

/-- Optimal joint region characterization: if `threshold1 p s.αb < (s.αm : WithTop ℕ)` and
`(s.αm : WithTop ℕ) ≤ threshold2 p s.αb`, then `optPolicy p s = .joint`. -/
theorem optPolicy_eq_joint_of_between_thresholds {p : ISACParams} (hp : IsOrderedISAC p)
    (hγ : IsAdmissibleGamma p) (s : ReachableState)
    (hs1 : threshold1 p s.αb < (s.αm : WithTop ℕ))
    (hs2 : (s.αm : WithTop ℕ) ≤ threshold2 p s.αb) :
    optPolicy p s = .joint := by
  have hnot_sense : s.αm ∉ senseRegion p s.αb := by
    rw [mem_senseRegion_iff_le_threshold1 hp hγ s.one_le_αb s.αb_le_αm]
    exact not_le.mpr hs1
  have hnot_comm : s.αm ∉ commRegion p s.αb := by
    rw [mem_commRegion_iff_threshold2_lt hp s.αb s.αm]
    exact not_lt.mpr hs2
  have hs_eq : ReachableState.mkState s.αm s.αb s.one_le_αb s.αb_le_αm = s := by ext <;> rfl
  rw [optPolicy_eq_joint_iff_delta]
  refine ⟨?_, ?_⟩
  · intro h
    rw [← hs_eq] at h
    exact hnot_sense ⟨s.one_le_αb, s.αb_le_αm, h⟩
  · intro h
    rw [← hs_eq] at h
    exact hnot_comm ⟨s.one_le_αb, s.αb_le_αm, h⟩

/-- Unified switching-threshold formula for `optPolicy p s` on every reachable state `s`. -/
theorem optPolicy_eq_threshold {p : ISACParams} (hp : IsOrderedISAC p)
    (hγ : IsAdmissibleGamma p) (s : ReachableState) :
    optPolicy p s =
      if (s.αm : WithTop ℕ) ≤ threshold1 p s.αb then .sense
      else if (s.αm : WithTop ℕ) ≤ threshold2 p s.αb then .joint
      else .comm := by
  split_ifs with h1 h2
  · exact optPolicy_eq_sense_of_le_threshold1 hp hγ s h1
  · exact optPolicy_eq_joint_of_between_thresholds hp hγ s (lt_of_not_ge h1) h2
  · exact optPolicy_eq_comm_of_threshold2_lt hp s (lt_of_not_ge h2)

/-- Theorem 1: under `IsOrderedISAC p` and
`IsAdmissibleGamma p`, the MDP admits an optimal stationary deterministic policy `πStar` with
monotone switching boundaries `τ₁ ≤ τ₂ : ℕ → WithTop ℕ` ordering the optimal actions along each
fixed `α^b` as `sense → joint → comm`. -/
theorem policy_threshold_structure {p : ISACParams} (hp : IsOrderedISAC p)
    (hγ : IsAdmissibleGamma p) :
    ∃ (πStar : StationaryPolicy) (τ₁ τ₂ : ℕ → WithTop ℕ),
      (∀ (π : CausalPolicy) (s : ReachableState),
        stationaryExpectedCost p πStar s ≤ expectedDiscountedCost p π s) ∧
      (∀ b : ℕ, 1 ≤ b → τ₁ b ≤ τ₂ b) ∧
      (∀ b₁ b₂ : ℕ, 1 ≤ b₁ → b₁ ≤ b₂ → τ₁ b₁ ≤ τ₁ b₂) ∧
      (∀ s : ReachableState,
        (if (s.αm : WithTop ℕ) ≤ τ₁ s.αb then πStar s = .sense
         else if (s.αm : WithTop ℕ) ≤ τ₂ s.αb then πStar s = .joint
         else πStar s = .comm)) := by
  refine ⟨optPolicy p, threshold1 p, threshold2 p, ?_, ?_, ?_, ?_⟩
  · intro π s
    exact optPolicy_isOptimal hp π s
  · intro b hb
    exact threshold1_le_threshold2 hp b hb
  · intro b₁ b₂ hb₁ h12
    exact threshold1_monotone hp hb₁ h12
  · intro s
    have h := optPolicy_eq_threshold hp hγ s
    split_ifs at h ⊢ <;> exact h

/-- Intended-domain non-vacuity witness: Theorem 1 instantiated on the Section 5.1 numerical
parameter tuple `sec51Params`. -/
theorem sec51Params_threshold_structure :
    ∃ (πStar : StationaryPolicy) (τ₁ τ₂ : ℕ → WithTop ℕ),
      (∀ (π : CausalPolicy) (s : ReachableState),
        stationaryExpectedCost sec51Params πStar s ≤
          expectedDiscountedCost sec51Params π s) ∧
      (∀ b : ℕ, 1 ≤ b → τ₁ b ≤ τ₂ b) ∧
      (∀ b₁ b₂ : ℕ, 1 ≤ b₁ → b₁ ≤ b₂ → τ₁ b₁ ≤ τ₁ b₂) ∧
      (∀ s : ReachableState,
        (if (s.αm : WithTop ℕ) ≤ τ₁ s.αb then πStar s = .sense
         else if (s.αm : WithTop ℕ) ≤ τ₂ s.αb then πStar s = .joint
         else πStar s = .comm)) :=
  policy_threshold_structure isOrderedISAC_sec51Params isAdmissibleGamma_sec51Params

end Papers.arxiv_2605_24714
