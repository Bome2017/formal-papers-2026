module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipika Sarkar, S. N. Fathima, M. P.
   Thejitha, "Generalization of Ramanujan's Continued Fractions for Even Order",
   arXiv:2607.13600, https://arxiv.org/abs/2607.13600. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13600.ThetaIdentities
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Auxiliary $q$-Series $\Phi(\lambda)$ and $S(\lambda)$ for Entry 12

This module sets up the analytic $q$-series $\Phi(\lambda)$ and $S(\lambda)$ used in the
Pincherle-method proof of Ramanujan's Entry 12 (`\eqref{a1.2}` of `arXiv:2607.13600`, Section 1):
uniform geometric bounds for `‖q‖ < 1` and `‖a^2 * q‖ < 1`, continuity in `\lambda`, and the three
explicit evaluations at `\lambda = q^2`, `\lambda = 1`, and `\lambda = 0`.

## Main declarations

* `Papers.arxiv_2607_13600.e12Term`, `e12Phi`, `e12S`: the auxiliary series terms and sums.
* `Papers.arxiv_2607_13600.continuousAt_e12Phi`: continuity of `\lambda \mapsto \Phi(\lambda)`.
* `Papers.arxiv_2607_13600.e12Phi_q_sq`, `e12Phi_one_sub`, `e12Phi_zero`: closed-form product
  evaluations at `\lambda = q^2`, `\lambda = 1`, and `\lambda = 0`.

## Source correspondence

* Section 1: auxiliary series infrastructure for Entry 12.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13600

open scoped BigOperators Topology
open Filter TauCeti

/-- $n$-th summand of the auxiliary $q$-series `e12Phi a b q lam`. -/
noncomputable def e12Term (a b q lam : ℂ) (n : ℕ) : ℂ :=
  (∏ k ∈ Finset.range n, (a + b * q ^ (2 * k + 1)) * (a * q - b * lam * q ^ (2 * k))) /
    (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (-lam) (q ^ 2) n)

/-- Auxiliary $q$-series $\Phi(\lambda) = \sum_{n=0}^\infty \mathrm{term}_n(\lambda)$ for the
Pincherle recurrence of `entry12CF`. -/
noncomputable def e12Phi (a b q lam : ℂ) : ℂ :=
  ∑' n : ℕ, e12Term a b q lam n

/-- Weighted auxiliary $q$-series $S(\lambda) = \sum_{n=0}^\infty q^{2n} \text{term}_n(\lambda)$. -/
noncomputable def e12S (a b q lam : ℂ) : ℂ :=
  ∑' n : ℕ, (q ^ 2) ^ n * e12Term a b q lam n

/-- Defining formula for `e12Term`. -/
theorem e12Term_def (a b q lam : ℂ) (n : ℕ) :
    e12Term a b q lam n =
      (∏ k ∈ Finset.range n, (a + b * q ^ (2 * k + 1)) * (a * q - b * lam * q ^ (2 * k))) /
        (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (-lam) (q ^ 2) n) := by
  rfl

/-- Defining series for `e12Phi`. -/
theorem e12Phi_def (a b q lam : ℂ) :
    e12Phi a b q lam = ∑' n : ℕ, e12Term a b q lam n := by
  rfl

/-- Defining series for `e12S`. -/
theorem e12S_def (a b q lam : ℂ) :
    e12S a b q lam = ∑' n : ℕ, (q ^ 2) ^ n * e12Term a b q lam n := by
  rfl

/-- Zeroth term of `e12Term` equals `1`. -/
theorem e12Term_zero (a b q lam : ℂ) : e12Term a b q lam 0 = 1 := by
  simp [e12Term]

/-- Inductive step for `e12Term`. -/
theorem e12Term_succ (a b q lam : ℂ) (n : ℕ) :
    e12Term a b q lam (n + 1) = e12Term a b q lam n *
      (((a + b * q ^ (2 * n + 1)) * (a * q - b * lam * q ^ (2 * n))) /
        ((1 - (q ^ 2) ^ (n + 1)) * (1 + lam * (q ^ 2) ^ n))) := by
  simp only [e12Term, Finset.prod_range_succ, qPochhammer_succ]
  have h1 : 1 - (-lam) * (q ^ 2) ^ n = 1 + lam * (q ^ 2) ^ n := by ring
  have h2 : 1 - (q ^ 2) * (q ^ 2) ^ n = 1 - (q ^ 2) ^ (n + 1) := by ring
  rw [h1, h2]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Nonvanishing of `(r; r)_n` when `‖r‖ < 1`. -/
theorem qPochhammer_self_ne_zero_of_norm_lt_one {r : ℂ} (hr : ‖r‖ < 1) (n : ℕ) :
    qPochhammer r r n ≠ 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [qPochhammer_succ]
    refine mul_ne_zero ih ?_
    intro h
    have h1 : r ^ (m + 1) = 1 := by
      have hmul : r * r ^ m = r ^ (m + 1) := by ring
      linear_combination -h + hmul
    have hnorm : ‖r ^ (m + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr (Nat.succ_ne_zero m)
    rw [h1, norm_one] at hnorm
    linarith

/-- Nonvanishing of `(-lam; q^2)_n` when all factors `1 + lam * q^{2k}` are nonzero. -/
theorem qPochhammer_neg_of_nz {q lam : ℂ}
    (hlam : ∀ k : ℕ, 1 + lam * (q ^ 2) ^ k ≠ 0) (n : ℕ) :
    qPochhammer (-lam) (q ^ 2) n ≠ 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [qPochhammer_succ, neg_mul, sub_neg_eq_add]
    exact mul_ne_zero ih (hlam m)

private lemma e12Term_bound_uniform {a b q : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ (C : ℝ) (ρ : ℝ), 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (lam : ℂ), ‖lam‖ ≤ R → (∀ n : ℕ, δ ≤ ‖1 + lam * (q ^ 2) ^ n‖) →
        ∀ n : ℕ, ‖e12Term a b q lam n‖ ≤ C * ρ ^ n := by
  set ρ : ℝ := (‖a ^ 2 * q‖ + 1) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg (a ^ 2 * q)]
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  have hlim_q : Tendsto (fun k : ℕ ↦ ‖q‖ ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  have hq2k : Tendsto (fun k : ℕ ↦ ‖q‖ ^ (2 * k)) atTop (nhds 0) :=
    hlim_q.comp (tendsto_atTop_mono (fun k : ℕ ↦ Nat.le_mul_of_pos_left k two_pos) tendsto_id)
  have hq2k1 : Tendsto (fun k : ℕ ↦ ‖q‖ ^ (2 * k + 1)) atTop (nhds 0) :=
    hlim_q.comp (tendsto_atTop_mono (fun k : ℕ ↦ by change k ≤ 2 * k + 1; omega) tendsto_id)
  have hq2k2 : Tendsto (fun k : ℕ ↦ ‖q‖ ^ (2 * (k + 1))) atTop (nhds 0) :=
    hlim_q.comp (tendsto_atTop_mono (fun k : ℕ ↦ by change k ≤ 2 * (k + 1); omega) tendsto_id)
  have hlim_num' : Tendsto (fun k : ℕ ↦
      (‖a‖ + ‖b‖ * ‖q‖ ^ (2 * k + 1)) * (‖a * q‖ + ‖b‖ * R * ‖q‖ ^ (2 * k))) atTop
      (nhds ‖a ^ 2 * q‖) := by
    have h0 := ((tendsto_const_nhds (x := ‖a‖)).add ((tendsto_const_nhds (x := ‖b‖)).mul hq2k1)).mul
      ((tendsto_const_nhds (x := ‖a * q‖)).add ((tendsto_const_nhds (x := ‖b‖ * R)).mul hq2k))
    simpa [mul_zero, add_zero, sq, norm_mul, mul_assoc] using h0
  have hlim_den : Tendsto (fun k : ℕ ↦
      (1 - ‖q‖ ^ (2 * (k + 1))) * (1 - R * ‖q‖ ^ (2 * k))) atTop (nhds 1) := by
    have h0 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hq2k2).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := R)).mul hq2k))
    simpa [mul_zero, sub_zero, mul_one] using h0
  have hevent_num : ∀ᶠ k in atTop,
      (‖a‖ + ‖b‖ * ‖q‖ ^ (2 * k + 1)) * (‖a * q‖ + ‖b‖ * R * ‖q‖ ^ (2 * k)) ≤
        ‖a ^ 2 * q‖ + (ρ - ‖a ^ 2 * q‖) / 2 :=
    (Metric.tendsto_nhds.mp hlim_num' ((ρ - ‖a ^ 2 * q‖) / 2) (by dsimp [ρ]; linarith)).mono
      fun k hk ↦ by rw [Real.dist_eq] at hk; linarith [(abs_lt.mp hk).2]
  have hevent_den : ∀ᶠ k in atTop,
      (‖a ^ 2 * q‖ + ρ) / (2 * ρ) ≤ (1 - ‖q‖ ^ (2 * (k + 1))) * (1 - R * ‖q‖ ^ (2 * k)) := by
    have hlt1 : (‖a ^ 2 * q‖ + ρ) / (2 * ρ) < 1 := by
      rw [div_lt_one (by positivity)]; dsimp [ρ]; linarith
    exact (Metric.tendsto_nhds.mp hlim_den (1 - (‖a ^ 2 * q‖ + ρ) / (2 * ρ))
      (by linarith)).mono fun k hk ↦ by rw [Real.dist_eq] at hk; linarith [(abs_lt.mp hk).1]
  have hevent_pos : ∀ᶠ k in atTop, R * ‖q‖ ^ (2 * k) < 1 / 2 := by
    have hlimR : Tendsto (fun k : ℕ ↦ R * ‖q‖ ^ (2 * k)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := R)).mul hq2k
    exact (Metric.tendsto_nhds.mp hlimR (1 / 2) (by norm_num)).mono fun k hk ↦ by
      rw [Real.dist_eq, sub_zero] at hk
      linarith [(abs_lt.mp hk).2]
  obtain ⟨K, hK⟩ := ((hevent_num.and hevent_den).and hevent_pos).exists_forall_of_atTop
  have h1q2 : 0 < 1 - ‖q‖ ^ 2 := by
    have : ‖q‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    linarith
  set M : ℝ := ((‖a‖ + ‖b‖) * (‖a * q‖ + ‖b‖ * R)) / ((1 - ‖q‖ ^ 2) * δ)
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    exact div_nonneg (mul_nonneg (by positivity) (by positivity)) (mul_nonneg h1q2.le hδ.le)
  set C : ℝ := (max (M / ρ) 1) ^ K
  refine ⟨C, ρ, by positivity, hρ_pos.le, hρ_lt, fun lam hlamR hlamδ n ↦ ?_⟩
  have hstep_all : ∀ k : ℕ, ‖e12Term a b q lam (k + 1)‖ ≤
      ‖e12Term a b q lam k‖ *
        (((‖a‖ + ‖b‖ * ‖q‖ ^ (2 * k + 1)) * (‖a * q‖ + ‖b‖ * R * ‖q‖ ^ (2 * k))) /
          ((1 - ‖q‖ ^ (2 * (k + 1))) * ‖1 + lam * (q ^ 2) ^ k‖)) := fun k ↦ by
    rw [e12Term_succ, norm_mul, norm_div, norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hnum_le : ‖a + b * q ^ (2 * k + 1)‖ * ‖a * q - b * lam * q ^ (2 * k)‖ ≤
        (‖a‖ + ‖b‖ * ‖q‖ ^ (2 * k + 1)) * (‖a * q‖ + ‖b‖ * R * ‖q‖ ^ (2 * k)) := by
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
      · exact (norm_add_le _ _).trans (by rw [norm_mul, norm_pow])
      · refine (norm_sub_le _ _).trans ?_
        simp only [norm_mul, norm_pow]
        have hbl : ‖b‖ * ‖lam‖ ≤ ‖b‖ * R := mul_le_mul_of_nonneg_left hlamR (norm_nonneg b)
        linarith [mul_le_mul_of_nonneg_right hbl (pow_nonneg (norm_nonneg q) (2 * k))]
    have hden_ge : (1 - ‖q‖ ^ (2 * (k + 1))) * ‖1 + lam * (q ^ 2) ^ k‖ ≤
        ‖1 - (q ^ 2) ^ (k + 1)‖ * ‖1 + lam * (q ^ 2) ^ k‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 : 1 - ‖(q ^ 2) ^ (k + 1)‖ ≤ ‖1 - (q ^ 2) ^ (k + 1)‖ := by
        linarith [norm_sub_norm_le (1 : ℂ) ((q ^ 2) ^ (k + 1)), norm_one (α := ℂ)]
      rwa [norm_pow, norm_pow, ← pow_mul] at h1
    have hden_pos : 0 < (1 - ‖q‖ ^ (2 * (k + 1))) * ‖1 + lam * (q ^ 2) ^ k‖ := by
      refine mul_pos ?_ (lt_of_lt_of_le hδ (hlamδ k))
      have : ‖q‖ ^ (2 * (k + 1)) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
      linarith
    exact div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
  have hstep_M : ∀ k : ℕ, ‖e12Term a b q lam (k + 1)‖ ≤ M * ‖e12Term a b q lam k‖ := fun k ↦ by
    refine (hstep_all k).trans ?_
    rw [mul_comm M]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hq_le1 : ‖q‖ ^ (2 * k + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have hq_le2 : ‖q‖ ^ (2 * k) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have hq_pow : ‖q‖ ^ (2 * (k + 1)) ≤ ‖q‖ ^ 2 :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
    have h1 : ‖b‖ * ‖q‖ ^ (2 * k + 1) ≤ ‖b‖ := mul_le_of_le_one_right (norm_nonneg b) hq_le1
    have h2 : ‖b‖ * R * ‖q‖ ^ (2 * k) ≤ ‖b‖ * R := mul_le_of_le_one_right (by positivity) hq_le2
    have hnum : (‖a‖ + ‖b‖ * ‖q‖ ^ (2 * k + 1)) * (‖a * q‖ + ‖b‖ * R * ‖q‖ ^ (2 * k)) ≤
        (‖a‖ + ‖b‖) * (‖a * q‖ + ‖b‖ * R) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have hden : (1 - ‖q‖ ^ 2) * δ ≤ (1 - ‖q‖ ^ (2 * (k + 1))) * ‖1 + lam * (q ^ 2) ^ k‖ := by
      refine mul_le_mul (by linarith) (hlamδ k) hδ.le ?_
      have : ‖q‖ ^ (2 * (k + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      linarith
    exact div_le_div₀ (by positivity) hnum (mul_pos h1q2 hδ) hden
  have hstep_tail : ∀ k ≥ K, ‖e12Term a b q lam (k + 1)‖ ≤ ρ * ‖e12Term a b q lam k‖ :=
    fun k hk ↦ by
    obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hK k hk
    refine (hstep_all k).trans ?_
    rw [mul_comm ρ]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1lam : 1 - R * ‖q‖ ^ (2 * k) ≤ ‖1 + lam * (q ^ 2) ^ k‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖-(lam * (q ^ 2) ^ k)‖ ≤ ‖1 - -(lam * (q ^ 2) ^ k)‖ :=
        norm_sub_norm_le (1 : ℂ) (-(lam * (q ^ 2) ^ k))
      rw [norm_one, norm_neg, sub_neg_eq_add, norm_mul, norm_pow, norm_pow, ← pow_mul] at htri
      have hle : ‖lam‖ * ‖q‖ ^ (2 * k) ≤ R * ‖q‖ ^ (2 * k) :=
        mul_le_mul_of_nonneg_right hlamR (by positivity)
      linarith
    have hpos1 : 0 < 1 - ‖q‖ ^ (2 * (k + 1)) := by
      have : ‖q‖ ^ (2 * (k + 1)) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
      linarith
    have hpos2 : 0 < 1 - R * ‖q‖ ^ (2 * k) := by linarith
    have hden_ge : (1 - ‖q‖ ^ (2 * (k + 1))) * (1 - R * ‖q‖ ^ (2 * k)) ≤
        (1 - ‖q‖ ^ (2 * (k + 1))) * ‖1 + lam * (q ^ 2) ^ k‖ :=
      mul_le_mul_of_nonneg_left h1lam hpos1.le
    have hnn : 0 ≤ ‖a ^ 2 * q‖ + (ρ - ‖a ^ 2 * q‖) / 2 := by
      dsimp [ρ]; linarith [norm_nonneg (a ^ 2 * q)]
    refine (div_le_div₀ hnn hk1 (mul_pos hpos1 hpos2) hden_ge).trans ?_
    rw [div_le_iff₀ (mul_pos hpos1 hpos2)]
    have hmul : ρ * ((‖a ^ 2 * q‖ + ρ) / (2 * ρ)) = (‖a ^ 2 * q‖ + ρ) / 2 := by
      field_simp [hρ_pos.ne']
    have hgoal : (‖a ^ 2 * q‖ + ρ) / 2 ≤
        ρ * ((1 - ‖q‖ ^ (2 * (k + 1))) * (1 - R * ‖q‖ ^ (2 * k))) := by
      linarith [mul_le_mul_of_nonneg_left hk2 hρ_pos.le]
    dsimp [ρ] at hk1 hgoal ⊢
    linarith
  have hprefix : ∀ j ≤ K, ‖e12Term a b q lam j‖ ≤ M ^ j := fun j _ ↦ by
    induction j with
    | zero => simp [e12Term_zero]
    | succ m ih =>
      rw [pow_succ']
      exact (hstep_M m).trans (mul_le_mul_of_nonneg_left (ih (by omega)) hM_nonneg)
  have hC_ge : ∀ j ≤ K, M ^ j ≤ C * ρ ^ j := fun j hj ↦ by
    have hdiv_pow : (M / ρ) ^ j ≤ (max (M / ρ) 1) ^ K := by
      have h1 : (M / ρ) ^ j ≤ (max (M / ρ) 1) ^ j :=
        pow_le_pow_left₀ (div_nonneg hM_nonneg hρ_pos.le) (le_max_left _ _) _
      exact h1.trans (pow_le_pow_right₀ (le_max_right _ _) hj)
    calc M ^ j = ((M / ρ) * ρ) ^ j := by rw [div_mul_cancel₀ _ hρ_pos.ne']
      _ = (M / ρ) ^ j * ρ ^ j := mul_pow _ _ _
      _ ≤ C * ρ ^ j := mul_le_mul_of_nonneg_right hdiv_pow (pow_nonneg hρ_pos.le _)
  rcases le_or_gt n K with hnK | hKn
  · exact (hprefix n hnK).trans (hC_ge n hnK)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hKn
    have hd' : n = K + (d + 1) := by omega
    rw [hd']
    clear hd hd' hKn
    induction d with
    | zero =>
      calc ‖e12Term a b q lam (K + 1)‖
          ≤ ρ * ‖e12Term a b q lam K‖ := hstep_tail K le_rfl
        _ ≤ ρ * (C * ρ ^ K) := mul_le_mul_of_nonneg_left
            ((hprefix K le_rfl).trans (hC_ge K le_rfl)) hρ_pos.le
        _ = C * ρ ^ (K + (0 + 1)) := by rw [Nat.zero_add, pow_succ']; ring
    | succ m ih =>
      have hk1 : K ≤ K + (m + 1) := by omega
      calc ‖e12Term a b q lam (K + (m + 1 + 1))‖
          = ‖e12Term a b q lam ((K + (m + 1)) + 1)‖ := by ring_nf
        _ ≤ ρ * ‖e12Term a b q lam (K + (m + 1))‖ := hstep_tail _ hk1
        _ ≤ ρ * (C * ρ ^ (K + (m + 1))) := mul_le_mul_of_nonneg_left ih hρ_pos.le
        _ = C * ρ ^ (K + (m + 1 + 1)) := by
            rw [show K + (m + 1 + 1) = (K + (m + 1)) + 1 by omega, pow_succ']
            ring

/-- Uniform local geometric bound for `e12Term` on a closed disk around `lam₀`. -/
theorem exists_ball_bound_e12 {a b q lam₀ : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1)
    (hlam₀ : ∀ n : ℕ, 1 + lam₀ * (q ^ 2) ^ n ≠ 0) :
    ∃ r > 0, ∃ (C ρ : ℝ), 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (lam : ℂ), ‖lam - lam₀‖ ≤ r →
        (∀ n : ℕ, 1 + lam * (q ^ 2) ^ n ≠ 0) ∧
        ∀ n : ℕ, ‖e12Term a b q lam n‖ ≤ C * ρ ^ n := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hlim : Tendsto (fun n : ℕ ↦ (‖lam₀‖ + 1) * ‖q ^ 2‖ ^ n) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq2)
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp hlim (1 / 2) (by norm_num)).exists_forall_of_atTop
  have hN_half : ∀ n ≥ N, (‖lam₀‖ + 1) * ‖q ^ 2‖ ^ n < 1 / 2 := fun n hn ↦ by
    have h := hN n hn
    rw [Real.dist_eq, sub_zero] at h
    exact (abs_lt.mp h).2
  have hpos_min : ∀ n ∈ Finset.range N, 0 < ‖1 + lam₀ * (q ^ 2) ^ n‖ := fun n _ ↦
    norm_pos_iff.mpr (hlam₀ n)
  let δ₀ : ℝ := if h : N = 0 then 1 / 2 else
    min (1 / 2) ((Finset.range N).inf' (Finset.nonempty_range_iff.mpr h)
      fun n ↦ ‖1 + lam₀ * (q ^ 2) ^ n‖ / 2)
  have hδ₀_pos : 0 < δ₀ := by
    by_cases h : N = 0
    · simp [δ₀, h]
    · simp only [δ₀, h, ↓reduceDIte, lt_min_iff]
      refine ⟨by norm_num, (Finset.lt_inf'_iff _).mpr fun n hn ↦ ?_⟩
      exact half_pos (hpos_min n hn)
  have hr_pos : 0 < min 1 δ₀ := lt_min zero_lt_one hδ₀_pos
  obtain ⟨C, ρ, hC, hρ0, hρ1, hbound⟩ :=
    e12Term_bound_uniform hq ha2q (R := ‖lam₀‖ + 1) (δ := δ₀) (by positivity) hδ₀_pos
  refine ⟨min 1 δ₀, hr_pos, C, ρ, hC, hρ0, hρ1, fun lam hlam ↦ ?_⟩
  have hlamR : ‖lam‖ ≤ ‖lam₀‖ + 1 := by
    calc ‖lam‖ = ‖lam₀ + (lam - lam₀)‖ := by ring_nf
      _ ≤ ‖lam₀‖ + ‖lam - lam₀‖ := norm_add_le _ _
      _ ≤ ‖lam₀‖ + 1 := by linarith [hlam.trans (min_le_left 1 δ₀)]
  have hlamδ : ∀ n : ℕ, δ₀ ≤ ‖1 + lam * (q ^ 2) ^ n‖ := fun n ↦ by
    rcases lt_or_ge n N with hn | hn
    · have hneq : N ≠ 0 := by omega
      have hle_inf : δ₀ ≤ ‖1 + lam₀ * (q ^ 2) ^ n‖ / 2 := by
        have := Finset.inf'_le (fun k ↦ ‖1 + lam₀ * (q ^ 2) ^ k‖ / 2) (Finset.mem_range.mpr hn)
        simp only [δ₀, hneq, ↓reduceDIte]
        exact (min_le_right _ _).trans this
      have hdiff : ‖(lam - lam₀) * (q ^ 2) ^ n‖ ≤ δ₀ := by
        rw [norm_mul, norm_pow]
        have hqle : ‖q ^ 2‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hq2.le
        exact (mul_le_of_le_one_right (norm_nonneg _) hqle).trans
          (hlam.trans (min_le_right _ _))
      have hrev : ‖1 + lam₀ * (q ^ 2) ^ n‖ - ‖(lam - lam₀) * (q ^ 2) ^ n‖ ≤
          ‖1 + lam * (q ^ 2) ^ n‖ := by
        have h1 : 1 + lam * (q ^ 2) ^ n = (1 + lam₀ * (q ^ 2) ^ n) - -((lam - lam₀) * (q ^ 2) ^ n)
            := by ring
        rw [h1, ← norm_neg ((lam - lam₀) * (q ^ 2) ^ n)]
        exact norm_sub_norm_le _ _
      linarith
    · have h1 : 1 / 2 ≤ ‖1 + lam * (q ^ 2) ^ n‖ := by
        have hrev : ‖(1 : ℂ)‖ - ‖-(lam * (q ^ 2) ^ n)‖ ≤ ‖1 - -(lam * (q ^ 2) ^ n)‖ :=
          norm_sub_norm_le _ _
        rw [norm_one, norm_neg, sub_neg_eq_add] at hrev
        have hsmall : ‖lam * (q ^ 2) ^ n‖ < 1 / 2 := by
          rw [norm_mul, norm_pow]
          exact (mul_le_mul_of_nonneg_right hlamR (pow_nonneg (norm_nonneg _) _)).trans_lt
            (hN_half n hn)
        linarith
      have hδle : δ₀ ≤ 1 / 2 := by
        by_cases h : N = 0
        · simp [δ₀, h]
        · simp [δ₀, h]
      exact hδle.trans h1
  refine ⟨fun n ↦ norm_pos_iff.mp (lt_of_lt_of_le hδ₀_pos (hlamδ n)), hbound lam hlamR hlamδ⟩

/-- Absolute summability of `e12Term a b q lam`. -/
theorem summable_norm_e12Term {a b q lam : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1)
    (hlam : ∀ n : ℕ, 1 + lam * (q ^ 2) ^ n ≠ 0) :
    Summable fun n : ℕ ↦ ‖e12Term a b q lam n‖ := by
  obtain ⟨r, hr, C, ρ, _, hρ0, hρ1, hbound⟩ := exists_ball_bound_e12 (b := b) hq ha2q hlam
  have hsum_geom : Summable fun n : ℕ ↦ C * ρ ^ n :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left C
  exact hsum_geom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbound lam (by simp [hr.le])).2

/-- Summability of `e12Term a b q lam`. -/
theorem summable_e12Term {a b q lam : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1)
    (hlam : ∀ n : ℕ, 1 + lam * (q ^ 2) ^ n ≠ 0) :
    Summable fun n : ℕ ↦ e12Term a b q lam n :=
  (summable_norm_e12Term hq ha2q hlam).of_norm

/-- Absolute summability of `(q^2)^n * e12Term a b q lam n`. -/
theorem summable_norm_e12S {a b q lam : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1)
    (hlam : ∀ n : ℕ, 1 + lam * (q ^ 2) ^ n ≠ 0) :
    Summable fun n : ℕ ↦ ‖(q ^ 2) ^ n * e12Term a b q lam n‖ := by
  refine (summable_norm_e12Term (b := b) hq ha2q hlam).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_pow, norm_pow]
  have hq2n : (‖q‖ ^ 2) ^ n ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hq.le)
  exact mul_le_of_le_one_left (norm_nonneg _) hq2n

/-- Summability of `(q^2)^n * e12Term a b q lam n`. -/
theorem summable_e12S {a b q lam : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1)
    (hlam : ∀ n : ℕ, 1 + lam * (q ^ 2) ^ n ≠ 0) :
    Summable fun n : ℕ ↦ (q ^ 2) ^ n * e12Term a b q lam n :=
  (summable_norm_e12S hq ha2q hlam).of_norm

/-- Continuity of `\lambda \mapsto \Phi(\lambda)` away from the poles `-q^{-2n}`. -/
theorem continuousAt_e12Phi {a b q lam₀ : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1)
    (hlam₀ : ∀ n : ℕ, 1 + lam₀ * (q ^ 2) ^ n ≠ 0) :
    ContinuousAt (e12Phi a b q) lam₀ := by
  obtain ⟨r, hr, C, ρ, _, hρ0, hρ1, hbound⟩ := exists_ball_bound_e12 (b := b) hq ha2q hlam₀
  have hsum_geom : Summable fun n : ℕ ↦ C * ρ ^ n :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left C
  refine tendsto_tsum_of_dominated_convergence hsum_geom (fun k ↦ ?_) ?_
  · have hcont_num : Continuous fun lam : ℂ ↦
        ∏ j ∈ Finset.range k, (a + b * q ^ (2 * j + 1)) * (a * q - b * lam * q ^ (2 * j)) := by
      induction k with
      | zero => simp [continuous_const]
      | succ m ih =>
        simp only [Finset.prod_range_succ]
        exact ih.mul (continuous_const.mul
          (continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const)))
    have hcont_den : Continuous fun lam : ℂ ↦
        qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (-lam) (q ^ 2) k := by
      refine continuous_const.mul ?_
      change Continuous fun lam : ℂ ↦ ∏ j ∈ Finset.range k, (1 - (-lam) * (q ^ 2) ^ j)
      clear hcont_num
      induction k with
      | zero => simp [continuous_const]
      | succ m ih2 =>
        simp only [Finset.prod_range_succ]
        exact ih2.mul (continuous_const.sub (continuous_neg.mul continuous_const))
    have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    have hden_nz : qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (-lam₀) (q ^ 2) k ≠ 0 := by
      refine mul_ne_zero (qPochhammer_self_ne_zero_of_norm_lt_one hq2 k) ?_
      change ∏ j ∈ Finset.range k, (1 - (-lam₀) * (q ^ 2) ^ j) ≠ 0
      rw [Finset.prod_ne_zero_iff]
      intro j _
      rw [neg_mul, sub_neg_eq_add]
      exact hlam₀ j
    exact hcont_num.continuousAt.div hcont_den.continuousAt hden_nz
  · rw [Metric.eventually_nhds_iff]
    refine ⟨r, hr, fun lam hlam k ↦ ?_⟩
    exact (hbound lam (by rw [dist_eq_norm] at hlam; exact hlam.le)).2 k

/-- Limit `\lim_{k \to \infty} \Phi(q^{2k}) = \Phi(0)`. -/
theorem tendsto_e12Phi_pow_atTop {a b q : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1) :
    Tendsto (fun k : ℕ ↦ e12Phi a b q ((q ^ 2) ^ k)) atTop (nhds (e12Phi a b q 0)) := by
  have h0 : ∀ n : ℕ, 1 + (0 : ℂ) * (q ^ 2) ^ n ≠ 0 := fun _ ↦ by norm_num
  have hcont := continuousAt_e12Phi (a := a) (b := b) hq ha2q h0
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖(q ^ 2) ^ k‖) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq2).congr fun k ↦ (norm_pow _ k).symm
  exact hcont.tendsto.comp (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim)

private lemma e12_q4_choose_two (z q : ℂ) (n : ℕ) :
    (∏ k ∈ Finset.range n, (-z) * (q ^ 4) ^ k) = (-1 : ℂ) ^ n * (q ^ 4) ^ (n.choose 2) * z ^ n := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    Finset.prod_pow_eq_pow_sum, Finset.sum_range_id, Nat.choose_two_right,
    neg_eq_neg_one_mul z, mul_pow]
  ring

/-- Evaluation `\Phi(q^2) = (b^2 q^3; q^4)_\infty / (a^2 q; q^4)_\infty`. -/
theorem e12Phi_q_sq {a b q : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1) :
    e12Phi a b q (q ^ 2) =
      qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4) / qPochhammerInf (a ^ 2 * q) (q ^ 4) := by
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hden_eq : ∀ n : ℕ,
      qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (-(q ^ 2)) (q ^ 2) n =
        qPochhammer (q ^ 4) (q ^ 4) n := fun n ↦ by
    have hs := QCalculus.qPochhammer_sq_sq (q ^ 2) (q ^ 2) n
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hs
    exact hs.symm
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_pow two_ne_zero, zero_mul, qPochhammerInf_zero_left, div_one]
    have hterm : ∀ n : ℕ, e12Term 0 b q (q ^ 2) n =
        (-1 : ℂ) ^ n * (q ^ 4) ^ (n.choose 2) * (b ^ 2 * q ^ 3) ^ n /
          qPochhammer (q ^ 4) (q ^ 4) n := fun n ↦ by
      rw [e12Term, hden_eq]
      congr 1
      have hprod : (∏ k ∈ Finset.range n,
          (0 + b * q ^ (2 * k + 1)) * (0 * q - b * q ^ 2 * q ^ (2 * k))) =
          ∏ k ∈ Finset.range n, (-(b ^ 2 * q ^ 3)) * (q ^ 4) ^ k :=
        Finset.prod_congr rfl fun k _ ↦ by ring
      rw [hprod, e12_q4_choose_two]
    rw [e12Phi]
    simpa only [hterm] using QCalculus.tsum_euler_qPochhammerInf hq4 (b ^ 2 * q ^ 3)
  · have hterm : ∀ n : ℕ, e12Term a b q (q ^ 2) n =
        qPochhammer (b ^ 2 * q ^ 2 / a ^ 2) (q ^ 4) n / qPochhammer (q ^ 4) (q ^ 4) n *
          (a ^ 2 * q) ^ n := fun n ↦ by
      rw [e12Term, hden_eq]
      have hnum : ∏ k ∈ Finset.range n,
          (a + b * q ^ (2 * k + 1)) * (a * q - b * q ^ 2 * q ^ (2 * k)) =
          qPochhammer (b ^ 2 * q ^ 2 / a ^ 2) (q ^ 4) n * (a ^ 2 * q) ^ n := by
        rw [qPochhammer_def]
        conv_rhs => rhs; rw [← Finset.card_range n, ← Finset.prod_const]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hq4k : (q ^ 4) ^ k = q ^ (4 * k) := by rw [← pow_mul]
        rw [hq4k]
        have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
        field_simp [ha2]
        ring
      rw [hnum]
      ring
    have hqb := QCalculus.tsum_qBinomial (b ^ 2 * q ^ 2 / a ^ 2) hq4 ha2q
    have harg : (b ^ 2 * q ^ 2 / a ^ 2) * (a ^ 2 * q) = b ^ 2 * q ^ 3 := by
      have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
      field_simp [ha2]
    rw [harg] at hqb
    rw [e12Phi]
    simpa only [hterm] using hqb

private noncomputable def e12T3 (a b q : ℂ) (n : ℕ) : ℂ :=
  (∏ k ∈ Finset.range n, (a ^ 2 * q ^ 3 - b ^ 2 * q ^ (4 * k + 1))) /
    qPochhammer (q ^ 4) (q ^ 4) n

private lemma e12T3_eq_euler (b q : ℂ) (n : ℕ) :
    e12T3 0 b q n =
      (-1 : ℂ) ^ n * (q ^ 4) ^ (n.choose 2) * (b ^ 2 * q) ^ n / qPochhammer (q ^ 4) (q ^ 4) n := by
  rw [e12T3]
  congr 1
  have hprod : (∏ k ∈ Finset.range n, (0 ^ 2 * q ^ 3 - b ^ 2 * q ^ (4 * k + 1))) =
      ∏ k ∈ Finset.range n, (-(b ^ 2 * q)) * (q ^ 4) ^ k :=
    Finset.prod_congr rfl fun k _ ↦ by ring
  rw [hprod, e12_q4_choose_two]

private lemma e12T3_eq_qBinom {a : ℂ} (ha0 : a ≠ 0) (b : ℂ) {q : ℂ} (hq0 : q ≠ 0) (n : ℕ) :
    e12T3 a b q n =
      qPochhammer (b ^ 2 / (a ^ 2 * q ^ 2)) (q ^ 4) n / qPochhammer (q ^ 4) (q ^ 4) n *
        (a ^ 2 * q ^ 3) ^ n := by
  rw [e12T3]
  have hnum : ∏ k ∈ Finset.range n, (a ^ 2 * q ^ 3 - b ^ 2 * q ^ (4 * k + 1)) =
      qPochhammer (b ^ 2 / (a ^ 2 * q ^ 2)) (q ^ 4) n * (a ^ 2 * q ^ 3) ^ n := by
    rw [qPochhammer_def]
    conv_rhs => rhs; rw [← Finset.card_range n, ← Finset.prod_const]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
    have hq2nz : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    have hq4k : (q ^ 4) ^ k = q ^ (4 * k) := by rw [← pow_mul]
    rw [hq4k]
    field_simp [ha2, hq2nz]
    ring
  rw [hnum]
  ring

/-- Evaluation `2 \Phi(1) - (1 - ab)\Phi(q^2) = (b^2 q; q^4)_\infty / (a^2 q^3; q^4)_\infty`. -/
theorem e12Phi_one_sub {a b q : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1) :
    2 * e12Phi a b q 1 - (1 - a * b) * e12Phi a b q (q ^ 2) =
      qPochhammerInf (b ^ 2 * q) (q ^ 4) / qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have ha2q3 : ‖a ^ 2 * q ^ 3‖ < 1 := by
    calc ‖a ^ 2 * q ^ 3‖ = ‖a ^ 2 * q‖ * ‖q‖ ^ 2 := by
          rw [show a ^ 2 * q ^ 3 = (a ^ 2 * q) * q ^ 2 by ring, norm_mul, norm_pow]
      _ ≤ ‖a ^ 2 * q‖ * 1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg _)
      _ < 1 := by linarith
  have ht3_sum_val : (∑' n : ℕ, e12T3 a b q n) =
      qPochhammerInf (b ^ 2 * q) (q ^ 4) / qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) := by
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [zero_pow two_ne_zero, zero_mul, qPochhammerInf_zero_left, div_one]
      simpa only [e12T3_eq_euler] using QCalculus.tsum_euler_qPochhammerInf hq4 (b ^ 2 * q)
    · rcases eq_or_ne q 0 with rfl | hq0
      · have h0 : ∀ n : ℕ, e12T3 a b 0 (n + 1) = 0 := fun n ↦ by simp [e12T3]
        have hs0 : Summable (e12T3 a b 0) :=
          summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hn)
            exact h0 m
        rw [← hs0.sum_add_tsum_nat_add 1]
        simp [e12T3]
      · have hqb := QCalculus.tsum_qBinomial (b ^ 2 / (a ^ 2 * q ^ 2)) hq4 ha2q3
        have harg : (b ^ 2 / (a ^ 2 * q ^ 2)) * (a ^ 2 * q ^ 3) = b ^ 2 * q := by
          have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
          have hq2nz : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
          field_simp [ha2, hq2nz]
        rw [harg] at hqb
        simpa only [e12T3_eq_qBinom ha0 b hq0] using hqb
  have ht3_sum : Summable (e12T3 a b q) := by
    rcases eq_or_ne a 0 with rfl | ha0
    · exact ((QCalculus.summable_norm_euler_qPochhammerInf hq4 (b ^ 2 * q)).of_norm).congr
        fun n ↦ (e12T3_eq_euler b q n).symm
    · rcases eq_or_ne q 0 with rfl | hq0
      · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hn)
        simp [e12T3]
      · exact (QCalculus.summable_qBinomial_term (b ^ 2 / (a ^ 2 * q ^ 2)) hq4 ha2q3).congr
          fun n ↦ (e12T3_eq_qBinom ha0 b hq0 n).symm
  have hterm_id : ∀ n : ℕ, 2 * e12Term a b q 1 n - e12Term a b q (q ^ 2) n - e12T3 a b q n =
      if n = 0 then 0 else (-a * b) * e12Term a b q (q ^ 2) (n - 1) := fun n ↦ by
    cases n with
    | zero => simp [e12Term_zero, e12T3]; ring
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      set P : ℂ := ∏ j ∈ Finset.range m,
        (a + b * q ^ (2 * j + 1)) * (a * q - b * q ^ 2 * q ^ (2 * j))
      have hP1 : ∏ k ∈ Finset.range (m + 1),
          (a + b * q ^ (2 * k + 1)) * (a * q - b * 1 * q ^ (2 * k)) =
          (a * q - b) * (a + b * q ^ (2 * m + 1)) * P := by
        rw [Finset.prod_mul_distrib, Finset.prod_range_succ _ m, Finset.prod_range_succ' _ m,
          mul_one, pow_zero, mul_one]
        have hshift : ∏ k ∈ Finset.range m, (a * q - b * q ^ (2 * (k + 1))) =
            ∏ j ∈ Finset.range m, (a * q - b * q ^ 2 * q ^ (2 * j)) :=
          Finset.prod_congr rfl fun j _ ↦ by ring
        rw [hshift]
        calc (∏ x ∈ Finset.range m, (a + b * q ^ (2 * x + 1))) * (a + b * q ^ (2 * m + 1)) *
              ((∏ j ∈ Finset.range m, (a * q - b * q ^ 2 * q ^ (2 * j))) * (a * q - b))
            = (a * q - b) * (a + b * q ^ (2 * m + 1)) *
                ((∏ x ∈ Finset.range m, (a + b * q ^ (2 * x + 1))) *
                  (∏ j ∈ Finset.range m, (a * q - b * q ^ 2 * q ^ (2 * j)))) := by ring
          _ = (a * q - b) * (a + b * q ^ (2 * m + 1)) * P := by
              rw [← Finset.prod_mul_distrib]
      have hPQ : ∏ k ∈ Finset.range (m + 1),
          (a + b * q ^ (2 * k + 1)) * (a * q - b * q ^ 2 * q ^ (2 * k)) =
          (a ^ 2 * q - b ^ 2 * q ^ (4 * m + 3)) * P := by
        rw [Finset.prod_range_succ]
        dsimp [P]
        ring
      have hPt3 : ∏ k ∈ Finset.range (m + 1), (a ^ 2 * q ^ 3 - b ^ 2 * q ^ (4 * k + 1)) =
          q ^ (2 * m) * (a ^ 2 * q ^ 3 - b ^ 2 * q) * P := by
        rw [Finset.prod_range_succ' _ m]
        simp only [mul_zero, zero_add, pow_one]
        have hprod : ∏ k ∈ Finset.range m, (a ^ 2 * q ^ 3 - b ^ 2 * q ^ (4 * (k + 1) + 1)) =
            q ^ (2 * m) * P := by
          have hstep : ∏ k ∈ Finset.range m, (a ^ 2 * q ^ 3 - b ^ 2 * q ^ (4 * (k + 1) + 1)) =
              ∏ j ∈ Finset.range m,
                (q ^ 2 * ((a + b * q ^ (2 * j + 1)) * (a * q - b * q ^ 2 * q ^ (2 * j)))) :=
            Finset.prod_congr rfl fun j _ ↦ by ring
          rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]
        rw [hprod]
        ring
      have hneg1 : qPochhammer (-1 : ℂ) (q ^ 2) (m + 1) = 2 * qPochhammer (-(q ^ 2)) (q ^ 2) m := by
        rw [qPochhammer_succ_left]
        norm_num
      have hden_sq : qPochhammer (q ^ 2) (q ^ 2) m * qPochhammer (-(q ^ 2)) (q ^ 2) m =
          qPochhammer (q ^ 4) (q ^ 4) m := by
        have hs := QCalculus.qPochhammer_sq_sq (q ^ 2) (q ^ 2) m
        rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hs
        exact hs.symm
      have hden_sq1 : qPochhammer (q ^ 2) (q ^ 2) (m + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) (m + 1) =
          qPochhammer (q ^ 4) (q ^ 4) (m + 1) := by
        have hs := QCalculus.qPochhammer_sq_sq (q ^ 2) (q ^ 2) (m + 1)
        rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hs
        exact hs.symm
      have hq4m_nz : qPochhammer (q ^ 4) (q ^ 4) m ≠ 0 :=
        qPochhammer_self_ne_zero_of_norm_lt_one hq4 m
      have h1q2_nz : (1 - (q ^ 2) ^ (m + 1) : ℂ) ≠ 0 := by
        intro h
        have hpow : (q ^ 2) ^ (m + 1) = 1 := by linear_combination -h
        have hlt : ‖(q ^ 2) ^ (m + 1)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq2 (Nat.succ_ne_zero m)
        rw [hpow, norm_one] at hlt
        linarith
      have h1q2p_nz : (1 + (q ^ 2) ^ (m + 1) : ℂ) ≠ 0 := by
        intro h
        have hpow : (q ^ 2) ^ (m + 1) = -1 := by linear_combination h
        have hlt : ‖(q ^ 2) ^ (m + 1)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq2 (Nat.succ_ne_zero m)
        rw [hpow, norm_neg, norm_one] at hlt
        linarith
      have hq4succ : qPochhammer (q ^ 4) (q ^ 4) (m + 1) =
          qPochhammer (q ^ 4) (q ^ 4) m * (1 - (q ^ 2) ^ (m + 1)) * (1 + (q ^ 2) ^ (m + 1)) := by
        rw [qPochhammer_succ, show q ^ 4 * (q ^ 4) ^ m = (q ^ 2) ^ (2 * (m + 1)) by ring]
        ring
      have hd1 : qPochhammer (q ^ 2) (q ^ 2) (m + 1) * qPochhammer (-1 : ℂ) (q ^ 2) (m + 1) =
          2 * qPochhammer (q ^ 4) (q ^ 4) m * (1 - (q ^ 2) ^ (m + 1)) := by
        rw [hneg1, qPochhammer_succ, show (q ^ 2) * (q ^ 2) ^ m = (q ^ 2) ^ (m + 1) by ring]
        calc qPochhammer (q ^ 2) (q ^ 2) m * (1 - (q ^ 2) ^ (m + 1)) *
              (2 * qPochhammer (-(q ^ 2)) (q ^ 2) m)
            = 2 * (qPochhammer (q ^ 2) (q ^ 2) m * qPochhammer (-(q ^ 2)) (q ^ 2) m) *
                (1 - (q ^ 2) ^ (m + 1)) := by ring
          _ = 2 * qPochhammer (q ^ 4) (q ^ 4) m * (1 - (q ^ 2) ^ (m + 1)) := by rw [hden_sq]
      rw [e12Term, e12Term, e12T3, e12Term, hP1, hPQ, hPt3, hd1, hden_sq1, hden_sq, hq4succ]
      change 2 * ((a * q - b) * (a + b * q ^ (2 * m + 1)) * P /
          (2 * qPochhammer (q ^ 4) (q ^ 4) m * (1 - (q ^ 2) ^ (m + 1)))) -
          (a ^ 2 * q - b ^ 2 * q ^ (4 * m + 3)) * P /
            (qPochhammer (q ^ 4) (q ^ 4) m * (1 - (q ^ 2) ^ (m + 1)) * (1 + (q ^ 2) ^ (m + 1))) -
          q ^ (2 * m) * (a ^ 2 * q ^ 3 - b ^ 2 * q) * P /
            (qPochhammer (q ^ 4) (q ^ 4) m * (1 - (q ^ 2) ^ (m + 1)) * (1 + (q ^ 2) ^ (m + 1))) =
        (-a * b) * (P / qPochhammer (q ^ 4) (q ^ 4) m)
      have hpow_rel : (q ^ 2) ^ (m + 1) = q ^ (2 * m + 2) := by rw [← pow_mul]; ring
      field_simp [hq4m_nz, h1q2_nz, h1q2p_nz]
      rw [hpow_rel]
      ring
  have h1_sum : Summable (e12Term a b q 1) :=
    summable_e12Term hq ha2q (fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · norm_num
      · intro h
        have hlt : ‖(q ^ 2) ^ n‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq2 hn
        have heq : (q ^ 2) ^ n = -1 := by linear_combination h
        rw [heq, norm_neg, norm_one] at hlt
        linarith)
  have hq_sum : Summable (e12Term a b q (q ^ 2)) :=
    summable_e12Term hq ha2q (fun n ↦ by
      intro h
      have hpow : (q ^ 2) ^ (n + 1) = -1 := by
        have : q ^ 2 * (q ^ 2) ^ n = (q ^ 2) ^ (n + 1) := by ring
        linear_combination h + this
      have hlt : ‖(q ^ 2) ^ (n + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq2 (Nat.succ_ne_zero n)
      rw [hpow, norm_neg, norm_one] at hlt
      linarith)
  have hrhs_sum : (∑' n : ℕ, if n = 0 then (0 : ℂ) else (-a * b) * e12Term a b q (q ^ 2) (n - 1)) =
      (-a * b) * e12Phi a b q (q ^ 2) := by
    have hs : Summable fun n : ℕ ↦
        if n = 0 then (0 : ℂ) else (-a * b) * e12Term a b q (q ^ 2) (n - 1) := by
      rw [← summable_nat_add_iff 1]
      simpa using hq_sum.mul_left (-a * b)
    have hshift : (∑' n : ℕ, if n = 0 then (0 : ℂ) else (-a * b) * e12Term a b q (q ^ 2) (n - 1)) =
        ∑' m : ℕ, (-a * b) * e12Term a b q (q ^ 2) m := by
      rw [← hs.sum_add_tsum_nat_add 1]
      simp
    rw [hshift, tsum_mul_left, e12Phi]
  have hlhs_sum : (∑' n : ℕ, (2 * e12Term a b q 1 n - e12Term a b q (q ^ 2) n - e12T3 a b q n)) =
      2 * e12Phi a b q 1 - e12Phi a b q (q ^ 2) - ∑' n : ℕ, e12T3 a b q n := by
    have hcomb1 := (h1_sum.mul_left 2).sub hq_sum
    rw [hcomb1.tsum_sub ht3_sum, (h1_sum.mul_left 2).tsum_sub hq_sum, tsum_mul_left]
    rfl
  have heq : (∑' n : ℕ, (2 * e12Term a b q 1 n - e12Term a b q (q ^ 2) n - e12T3 a b q n)) =
      ∑' n : ℕ, if n = 0 then (0 : ℂ) else (-a * b) * e12Term a b q (q ^ 2) (n - 1) :=
    tsum_congr hterm_id
  rw [hlhs_sum, hrhs_sum, ht3_sum_val] at heq
  linear_combination heq

/-- Evaluation `\Phi(0) = (-ab q^2; q^2)_\infty / (a^2 q; q^2)_\infty`. -/
theorem e12Phi_zero {a b q : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1) :
    e12Phi a b q 0 =
      qPochhammerInf (-a * b * q ^ 2) (q ^ 2) / qPochhammerInf (a ^ 2 * q) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [neg_zero, zero_mul, zero_mul, zero_pow two_ne_zero, zero_mul,
      qPochhammerInf_zero_left, div_one]
    have hzero : ∀ n : ℕ, e12Term 0 b q 0 (n + 1) = 0 := fun n ↦ by simp [e12Term]
    rw [e12Phi, ← (summable_e12Term hq ha2q (fun _ ↦ by norm_num)).sum_add_tsum_nat_add 1]
    simp [hzero, e12Term_zero]
  · have hterm : ∀ n : ℕ, e12Term a b q 0 n =
        qPochhammer (-b * q / a) (q ^ 2) n / qPochhammer (q ^ 2) (q ^ 2) n * (a ^ 2 * q) ^ n :=
      fun n ↦ by
      rw [e12Term, neg_zero, qPochhammer_zero_left, mul_one]
      have hnum : ∏ k ∈ Finset.range n, (a + b * q ^ (2 * k + 1)) * (a * q - b * 0 * q ^ (2 * k)) =
          qPochhammer (-b * q / a) (q ^ 2) n * (a ^ 2 * q) ^ n := by
        rw [qPochhammer_def]
        conv_rhs => rhs; rw [← Finset.card_range n, ← Finset.prod_const]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hq2k : (q ^ 2) ^ k = q ^ (2 * k) := by rw [← pow_mul]
        rw [hq2k]
        field_simp [ha0]
        ring
      rw [hnum]
      ring
    have hqb := QCalculus.tsum_qBinomial (-b * q / a) hq2 ha2q
    have harg : (-b * q / a) * (a ^ 2 * q) = -a * b * q ^ 2 := by
      field_simp [ha0]
    rw [harg] at hqb
    rw [e12Phi]
    simpa only [hterm] using hqb

/-- Nonvanishing of `\Phi(0)` when `‖q‖ < 1`, `‖a * b‖ < 1`, and `‖a^2 * q‖ < 1`. -/
theorem e12Phi_zero_ne_zero {a b q : ℂ} (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1)
    (ha2q : ‖a ^ 2 * q‖ < 1) : e12Phi a b q 0 ≠ 0 := by
  rw [e12Phi_zero hq ha2q]
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have habq2 : ‖-a * b * q ^ 2‖ < 1 := by
    rw [show -a * b * q ^ 2 = -(a * b) * q ^ 2 by ring, norm_mul, norm_neg, norm_pow]
    have hq2le : ‖q‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    calc ‖a * b‖ * ‖q‖ ^ 2 ≤ ‖a * b‖ * 1 := mul_le_mul_of_nonneg_left hq2le (norm_nonneg _)
      _ < 1 := by linarith
  exact div_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq2 habq2)
    (qPochhammerInf_ne_zero_of_norm_lt_one hq2 ha2q)

end Papers.arxiv_2607_13600
