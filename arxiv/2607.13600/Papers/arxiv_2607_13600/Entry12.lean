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

public import Papers.arxiv_2607_13600.Entry12Recurrence
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Convergence of Ramanujan's Entry 12 General Continued Fraction

This module completes the proof of Ramanujan's Entry 12 (`\eqref{a1.2}` of `arXiv:2607.13600`,
Section 1), establishing convergence of `entry12CF a b q` to
$$\frac{(a^2 q^3; q^4)_\infty (b^2 q^3; q^4)_\infty}{(a^2 q; q^4)_\infty (b^2 q; q^4)_\infty}$$
for `‖q‖ < 1` both when `‖a * b‖ < 1` and in the terminating case `a = b * q ^ (2 * m + 1)`
(`m : ℤ`, assuming denominator nonvanishing when `‖a * b‖ = 1`).

## Main declarations

* `Papers.arxiv_2607_13600.entry12_tendsto_of_norm_lt_one`: convergence when `‖a * b‖ < 1`.
* `Papers.arxiv_2607_13600.entry12_tendsto_of_eq_mul_zpow`: convergence when
  `a = b * q ^ (2 * m + 1)`.
* `Papers.arxiv_2607_13600.entry12_tendsto`: combined convergence theorem for `\eqref{a1.2}`.
* `Papers.arxiv_2607_13600.entry12_nonvacuous_witness`: non-vacuous witnesses in both regimes.

## Source correspondence

* Section 1: `entry12_tendsto_of_norm_lt_one`,
  `entry12_tendsto_of_eq_mul_zpow`, `entry12_tendsto`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13600

open scoped BigOperators Topology
open Filter TauCeti

/-! ### Linear contraction lemma for Pincherle invariants -/

private lemma tendsto_linear_contraction {c : ℕ → ℂ} {c₀ L : ℂ} {u : ℕ → ℂ}
    (hc₀ : ‖c₀‖ < 1) (hc : Tendsto c atTop (nhds c₀))
    (hrec : ∀ n : ℕ, u (n + 1) = c n * u n + L) :
    Tendsto u atTop (nhds (L / (1 - c₀))) := by
  have h1c₀ : 1 - c₀ ≠ 0 := by
    intro h
    have heq : c₀ = 1 := by linear_combination -h
    rw [heq, norm_one] at hc₀
    linarith
  set uInf : ℂ := L / (1 - c₀)
  have huInf : uInf = c₀ * uInf + L := by
    dsimp [uInf]
    field_simp [h1c₀]
    ring
  set ρ : ℝ := (‖c₀‖ + 1) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg c₀]
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have hc_bound : ∀ᶠ n in atTop, ‖c n‖ ≤ ρ := by
    have hrad : Tendsto (fun n : ℕ ↦ ‖c n - c₀‖) atTop (nhds 0) := by
      simpa only [sub_self, norm_zero] using (hc.sub_const c₀).norm
    refine (Metric.tendsto_nhds.mp hrad (ρ - ‖c₀‖) (by dsimp [ρ]; linarith)).mono fun n hn ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn
    calc ‖c n‖ = ‖c₀ + (c n - c₀)‖ := by ring_nf
      _ ≤ ‖c₀‖ + ‖c n - c₀‖ := norm_add_le _ _
      _ ≤ ρ := by linarith
  have hr_lim : Tendsto (fun n : ℕ ↦ (c n - c₀) * uInf) atTop (nhds 0) := by
    simpa using (hc.sub_const c₀).mul_const uInf
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hrem_ev : ∀ᶠ n in atTop, ‖(c n - c₀) * uInf‖ ≤ ε * (1 - ρ) / 2 := by
    refine (Metric.tendsto_nhds.mp hr_lim (ε * (1 - ρ) / 2) (by positivity)).mono fun n hn ↦ ?_
    rw [dist_zero_right] at hn
    exact hn.le
  obtain ⟨N, hN⟩ := (hc_bound.and hrem_ev).exists_forall_of_atTop
  have hpow : Tendsto (fun k : ℕ ↦ ρ ^ k * ‖u N - uInf‖) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt).mul_const ‖u N - uInf‖
  obtain ⟨K, hK⟩ := (Metric.tendsto_nhds.mp hpow (ε / 2) (half_pos hε)).exists_forall_of_atTop
  have hind : ∀ k : ℕ, ‖u (N + k) - uInf‖ ≤ ρ ^ k * ‖u N - uInf‖ + ε / 2 := fun k ↦ by
    induction k with
    | zero => simp; linarith
    | succ m ih =>
      obtain ⟨hcN, hrN⟩ := hN (N + m) (by omega)
      have hdiff : u (N + (m + 1)) - uInf =
          c (N + m) * (u (N + m) - uInf) + (c (N + m) - c₀) * uInf := by
        rw [show N + (m + 1) = (N + m) + 1 by omega, hrec (N + m)]
        conv_lhs => rhs; rw [huInf]
        ring
      calc ‖u (N + (m + 1)) - uInf‖
          ≤ ‖c (N + m) * (u (N + m) - uInf)‖ + ‖(c (N + m) - c₀) * uInf‖ := by
            rw [hdiff]; exact norm_add_le _ _
        _ ≤ ρ * ‖u (N + m) - uInf‖ + ε * (1 - ρ) / 2 := by
            rw [norm_mul]
            exact add_le_add (mul_le_mul hcN (le_refl _) (norm_nonneg _) hρ_pos.le) hrN
        _ ≤ ρ * (ρ ^ m * ‖u N - uInf‖ + ε / 2) + ε * (1 - ρ) / 2 := by
            gcongr
        _ = ρ ^ (m + 1) * ‖u N - uInf‖ + ε / 2 := by rw [pow_succ']; ring
  refine eventually_atTop.mpr ⟨N + K, fun n hn ↦ ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  have hkK : K ≤ k := by omega
  have hkpow := hK k hkK
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hρ_pos.le k)
    (norm_nonneg _))] at hkpow
  rw [dist_eq_norm, hk]
  exact (hind k).trans_lt (by linarith)

/-! ### Convergence when `‖a * b‖ < 1` -/

private lemma entry12_lhs_eq_F_ratio {a b q : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1) :
    e12F a b q 1 / e12F a b q 0 =
      (qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) * qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
        (qPochhammerInf (a ^ 2 * q) (q ^ 4) * qPochhammerInf (b ^ 2 * q) (q ^ 4)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hneg_q2 : ‖-(q ^ 2)‖ < 1 := by simpa [norm_neg] using hq2
  have hinf_neg : qPochhammerInf (-(q ^ 2)) (q ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq2 hneg_q2
  have ha2q3 : ‖a ^ 2 * q ^ 3‖ < 1 := by
    rw [show a ^ 2 * q ^ 3 = (a ^ 2 * q) * q ^ 2 by ring, norm_mul, norm_pow]
    calc ‖a ^ 2 * q‖ * ‖q‖ ^ 2 ≤ ‖a ^ 2 * q‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg _)
      _ < 1 := by linarith
  have ha1_nz : qPochhammerInf (a ^ 2 * q) (q ^ 4) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq4 ha2q
  have ha3_nz : qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq4 ha2q3
  rw [e12F_succ, zero_add, pow_one, e12F_zero, e12Phi_one_sub hq ha2q, e12Phi_q_sq hq ha2q]
  by_cases hb1 : qPochhammerInf (b ^ 2 * q) (q ^ 4) = 0
  · simp [hb1]
  · field_simp [hinf_neg, ha1_nz, ha3_nz, hb1]

private lemma entry12_tendsto_of_norm_lt_one_left {a b q : ℂ} (hq : ‖q‖ < 1)
    (hab : ‖a * b‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1)
    (hb : qPochhammerInf (b ^ 2 * q) (q ^ 4) ≠ 0) :
    Tendsto (entry12CF a b q).convs atTop
      (nhds ((qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) * qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
        (qPochhammerInf (a ^ 2 * q) (q ^ 4) * qPochhammerInf (b ^ 2 * q) (q ^ 4)))) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hb2q : 1 - b ^ 2 * q ≠ 0 := by
    intro h
    apply hb
    rw [qPochhammerInf_eq_mul_shift hq4 (b ^ 2 * q), h, zero_mul]
  have hF_lim : Tendsto (e12F a b q) atTop (nhds (e12Phi a b q 0)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hqpow_zero : Tendsto (fun k : ℕ ↦ -((q ^ 2) ^ (k + 1))) atTop (nhds 0) := by
      rw [← neg_zero]
      refine Tendsto.neg ?_
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa only [Function.comp_def, norm_pow, norm_neg] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq2).comp
            (tendsto_add_atTop_nat 1))
    have hinf_lim : Tendsto (fun k : ℕ ↦ qPochhammerInf (-((q ^ 2) ^ (k + 1))) (q ^ 2))
        atTop (nhds 1) :=
      tendsto_qPochhammerInf_of_tendsto_zero hq2 hqpow_zero
    have hphi_lim : Tendsto (fun k : ℕ ↦ e12Phi a b q ((q ^ 2) ^ (k + 1))) atTop
        (nhds (e12Phi a b q 0)) :=
      (tendsto_e12Phi_pow_atTop hq ha2q).comp (tendsto_add_atTop_nat 1)
    have hmul := hinf_lim.mul hphi_lim
    rw [one_mul] at hmul
    exact hmul.congr fun k ↦ (e12F_succ a b q k).symm
  have hL_nz : e12Phi a b q 0 ≠ 0 := e12Phi_zero_ne_zero hq hab ha2q
  have hF_ev : ∀ᶠ n in atTop, e12F a b q n ≠ 0 := by
    have hne : ∀ᶠ x in nhds (e12Phi a b q 0), x ≠ 0 :=
      (continuousAt_id.tendsto).eventually_ne hL_nz
    exact hF_lim.eventually hne
  obtain ⟨N, hN⟩ := hF_ev.exists_forall_of_atTop
  have ha_lim : Tendsto (fun n : ℕ ↦ (entry12Pair a b q n).a) atTop (nhds (a * b)) := by
    have hq_odd : Tendsto (fun n : ℕ ↦ q ^ (2 * n + 1)) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa only [Function.comp_def, norm_pow] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
            (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun _ hn ↦ by omega⟩))
    have h1 := (tendsto_const_nhds (x := a)).sub ((tendsto_const_nhds (x := b)).mul hq_odd)
    have h2 := (tendsto_const_nhds (x := b)).sub ((tendsto_const_nhds (x := a)).mul hq_odd)
    simpa [entry12Pair_a, mul_zero, sub_zero] using h1.mul h2
  have hc_lim : Tendsto
      (fun n : ℕ ↦ -((entry12Pair a b q (N + n)).a * e12F a b q (N + n + 2) /
        e12F a b q (N + n))) atTop (nhds (-(a * b))) := by
    have ha' : Tendsto (fun n : ℕ ↦ (entry12Pair a b q (N + n)).a) atTop (nhds (a * b)) :=
      ha_lim.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun _ hn ↦ by omega⟩)
    have hF2 : Tendsto (fun n : ℕ ↦ e12F a b q (N + n + 2)) atTop (nhds (e12Phi a b q 0)) :=
      hF_lim.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun _ hn ↦ by omega⟩)
    have hF0 : Tendsto (fun n : ℕ ↦ e12F a b q (N + n)) atTop (nhds (e12Phi a b q 0)) :=
      hF_lim.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun _ hn ↦ by omega⟩)
    have hdiv := (ha'.mul hF2).div hF0 hL_nz
    rw [mul_div_cancel_right₀ _ hL_nz] at hdiv
    exact hdiv.neg
  have hc0 : ‖-(a * b)‖ < 1 := by simpa [norm_neg] using hab
  have hdens_prod : Tendsto (fun n : ℕ ↦
      (entry12CF a b q).dens (N + n) * e12F a b q (N + n)) atTop
      (nhds (e12F a b q 0 / (1 - -(a * b)))) := by
    refine tendsto_linear_contraction hc0 hc_lim fun n ↦ ?_
    have hinv := entry12_dens_inv hq ha2q hb2q (N + n) (a := a) (b := b)
    have hFnz : e12F a b q (N + n) ≠ 0 := hN (N + n) (by omega)
    have heq : (entry12CF a b q).dens (N + (n + 1)) * e12F a b q (N + (n + 1)) =
        -((entry12Pair a b q (N + n)).a * e12F a b q (N + n + 2) / e12F a b q (N + n)) *
          ((entry12CF a b q).dens (N + n) * e12F a b q (N + n)) + e12F a b q 0 := by
      rw [show N + (n + 1) = N + n + 1 by omega]
      field_simp [hFnz]
      linear_combination hinv
    exact heq
  have hnums_prod : Tendsto (fun n : ℕ ↦
      (entry12CF a b q).nums (N + n) * e12F a b q (N + n)) atTop
      (nhds (e12F a b q 1 / (1 - -(a * b)))) := by
    refine tendsto_linear_contraction hc0 hc_lim fun n ↦ ?_
    have hinv := entry12_nums_inv hq ha2q hb2q (N + n) (a := a) (b := b)
    have hFnz : e12F a b q (N + n) ≠ 0 := hN (N + n) (by omega)
    have heq : (entry12CF a b q).nums (N + (n + 1)) * e12F a b q (N + (n + 1)) =
        -((entry12Pair a b q (N + n)).a * e12F a b q (N + n + 2) / e12F a b q (N + n)) *
          ((entry12CF a b q).nums (N + n) * e12F a b q (N + n)) + e12F a b q 1 := by
      rw [show N + (n + 1) = N + n + 1 by omega]
      field_simp [hFnz]
      linear_combination hinv
    exact heq
  have h1ab : 1 - -(a * b) ≠ 0 := by
    intro h
    have heq : a * b = -1 := by linear_combination h
    rw [heq, norm_neg, norm_one] at hab
    linarith
  have hF0_nz : e12F a b q 0 ≠ 0 := by
    have hneg_q2 : ‖-(q ^ 2)‖ < 1 := by simpa [norm_neg] using hq2
    have ha2q3 : ‖a ^ 2 * q ^ 3‖ < 1 := by
      rw [show a ^ 2 * q ^ 3 = (a ^ 2 * q) * q ^ 2 by ring, norm_mul, norm_pow]
      calc ‖a ^ 2 * q‖ * ‖q‖ ^ 2 ≤ ‖a ^ 2 * q‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg _)
        _ < 1 := by linarith
    rw [e12F_zero, e12Phi_one_sub hq ha2q]
    exact mul_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hneg_q2)
      (div_ne_zero hb (qPochhammerInf_ne_zero_of_norm_lt_one hq4 ha2q3))
  have hden_lim_nz : e12F a b q 0 / (1 - -(a * b)) ≠ 0 := div_ne_zero hF0_nz h1ab
  have hdiv_shift : Tendsto (fun n : ℕ ↦
      ((entry12CF a b q).nums (N + n) * e12F a b q (N + n)) /
        ((entry12CF a b q).dens (N + n) * e12F a b q (N + n))) atTop
      (nhds ((e12F a b q 1 / (1 - -(a * b))) / (e12F a b q 0 / (1 - -(a * b))))) :=
    hnums_prod.div hdens_prod hden_lim_nz
  have hlim_eq : (e12F a b q 1 / (1 - -(a * b))) / (e12F a b q 0 / (1 - -(a * b))) =
      (qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) * qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
        (qPochhammerInf (a ^ 2 * q) (q ^ 4) * qPochhammerInf (b ^ 2 * q) (q ^ 4)) := by
    rw [div_div_div_cancel_right₀ h1ab, entry12_lhs_eq_F_ratio hq ha2q]
  rw [hlim_eq] at hdiv_shift
  have hcongr : Tendsto (fun n : ℕ ↦ (entry12CF a b q).convs (n + N)) atTop
      (nhds ((qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) * qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
        (qPochhammerInf (a ^ 2 * q) (q ^ 4) * qPochhammerInf (b ^ 2 * q) (q ^ 4)))) := by
    refine hdiv_shift.congr fun n ↦ ?_
    rw [add_comm n N, GenContFract.conv_eq_num_div_den,
      mul_div_mul_right _ _ (hN (N + n) (by omega))]
  change Tendsto (fun n : ℕ ↦ (entry12CF a b q).convs n) atTop _
  exact (tendsto_add_atTop_iff_nat N).mp hcongr

/-- Convergence of `entry12CF a b q` whenever `‖q‖ < 1`, `‖a * b‖ < 1`, and the denominator
infinite products `(a^2 q; q^4)_\infty`, `(b^2 q; q^4)_\infty` are nonzero. -/
theorem entry12_tendsto_of_norm_lt_one {a b q : ℂ} (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1)
    (ha : qPochhammerInf (a ^ 2 * q) (q ^ 4) ≠ 0)
    (hb : qPochhammerInf (b ^ 2 * q) (q ^ 4) ≠ 0) :
    Tendsto (entry12CF a b q).convs atTop
      (nhds ((qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) * qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
        (qPochhammerInf (a ^ 2 * q) (q ^ 4) * qPochhammerInf (b ^ 2 * q) (q ^ 4)))) := by
  have hprod : ‖a ^ 2 * q‖ * ‖b ^ 2 * q‖ < 1 := by
    calc ‖a ^ 2 * q‖ * ‖b ^ 2 * q‖
        = ‖a * b‖ ^ 2 * ‖q‖ ^ 2 := by
          rw [← norm_mul, show (a ^ 2 * q) * (b ^ 2 * q) = (a * b) ^ 2 * q ^ 2 by ring,
            norm_mul, norm_pow, norm_pow]
      _ ≤ ‖a * b‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ (norm_nonneg q) hq.le) (by positivity)
      _ < 1 := by
          rw [mul_one]
          exact pow_lt_one₀ (norm_nonneg _) hab two_ne_zero
  by_cases ha2q : ‖a ^ 2 * q‖ < 1
  · exact entry12_tendsto_of_norm_lt_one_left hq hab ha2q hb
  · have hb2q : ‖b ^ 2 * q‖ < 1 := by
      have ha1 : 1 ≤ ‖a ^ 2 * q‖ := le_of_not_gt ha2q
      by_contra hbnot
      have hb1 : 1 ≤ ‖b ^ 2 * q‖ := le_of_not_gt hbnot
      linarith [one_le_mul_of_one_le_of_one_le ha1 hb1]
    have hsym := entry12_tendsto_of_norm_lt_one_left (a := b) (b := a) hq
      (by simpa [mul_comm] using hab) hb2q ha
    simpa only [entry12CF_comm b a q, mul_comm (qPochhammerInf (b ^ 2 * q ^ 3) _),
      mul_comm (qPochhammerInf (b ^ 2 * q) _)] using hsym

/-! ### Terminating case `a = b * q ^ (2 * m + 1)` -/

private lemma e12Phi_terminating_eval (b q : ℂ) (k : ℕ) :
    e12Phi (b * q ^ (2 * k + 1)) b q ((q ^ 2) ^ (k + 1)) = 1 := by
  have hzero : ∀ m : ℕ, e12Term (b * q ^ (2 * k + 1)) b q ((q ^ 2) ^ (k + 1)) (m + 1) = 0 :=
    fun m ↦ by
      rw [e12Term_def]
      have hprod : ∏ j ∈ Finset.range (m + 1),
          (b * q ^ (2 * k + 1) + b * q ^ (2 * j + 1)) *
            (b * q ^ (2 * k + 1) * q - b * (q ^ 2) ^ (k + 1) * q ^ (2 * j)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos m)) ?_
        ring
      rw [hprod, zero_div]
  have hsum : Summable (e12Term (b * q ^ (2 * k + 1)) b q ((q ^ 2) ^ (k + 1))) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hn)
    exact hzero m
  rw [e12Phi_def, ← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one, e12Term_zero]
  simp [hzero]

private lemma entry12_term_pair_eq_zero (b q : ℂ) (k : ℕ) :
    (entry12Pair (b * q ^ (2 * k + 1)) b q k).a = 0 := by
  rw [entry12Pair_a]
  ring

private lemma poly_eq_zero_of_eval_inv_eq_zero {P : Polynomial ℂ}
    (hP : ∀ t : ℕ, P.eval (((t + 3 : ℕ) : ℂ)⁻¹) = 0) : P = 0 := by
  by_contra hnz
  let f : ℕ → ℂ := fun t ↦ ((t + 3 : ℕ) : ℂ)⁻¹
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have hinv : ((x + 3 : ℕ) : ℂ) = ((y + 3 : ℕ) : ℂ) := inv_injective hxy
    exact_mod_cast Nat.add_right_cancel (by exact_mod_cast hinv)
  let S : Finset ℂ := (Finset.range (P.natDegree + 1)).image f
  have hsub : S ⊆ P.roots.toFinset := fun z hz ↦ by
    rw [Finset.mem_image] at hz
    obtain ⟨t, _, rfl⟩ := hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hnz, Polynomial.IsRoot.def]
    exact hP t
  have hcard1 : S.card = P.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hcard2 : S.card ≤ P.natDegree :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  omega

private noncomputable def e12NumPoly (k : ℕ) (q : ℂ) : ℕ → Polynomial ℂ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    let aP := Polynomial.X * Polynomial.C (q ^ (2 * k + 1))
    let bP := Polynomial.X
    ((1 - aP * bP) * Polynomial.C (q ^ (2 * (n + 1)) + 1)) * e12NumPoly k q (n + 1) +
      ((aP - bP * Polynomial.C (q ^ (2 * n + 1))) *
        (bP - aP * Polynomial.C (q ^ (2 * n + 1)))) * e12NumPoly k q n

private noncomputable def e12DenPoly (k : ℕ) (q : ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | 1 => 1 - (Polynomial.X * Polynomial.C (q ^ (2 * k + 1))) * Polynomial.X
  | n + 2 =>
    let aP := Polynomial.X * Polynomial.C (q ^ (2 * k + 1))
    let bP := Polynomial.X
    ((1 - aP * bP) * Polynomial.C (q ^ (2 * (n + 1)) + 1)) * e12DenPoly k q (n + 1) +
      ((aP - bP * Polynomial.C (q ^ (2 * n + 1))) *
        (bP - aP * Polynomial.C (q ^ (2 * n + 1)))) * e12DenPoly k q n

private lemma eval_prod_range_poly (f : ℕ → Polynomial ℂ) (x : ℂ) (n : ℕ) :
    (∏ j ∈ Finset.range n, f j).eval x = ∏ j ∈ Finset.range n, (f j).eval x := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, Finset.prod_range_succ, Polynomial.eval_mul, ih]

private lemma entry12_continuants_terminating {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) (b : ℂ) :
    (entry12CF (b * q ^ (2 * k + 1)) b q).nums (k + 1) =
        qPochhammer (-(q ^ 2)) (q ^ 2) k * qPochhammer (b ^ 2 * q ^ 3) (q ^ 4) k ∧
      (entry12CF (b * q ^ (2 * k + 1)) b q).dens (k + 1) =
        qPochhammer (-(q ^ 2)) (q ^ 2) k * qPochhammer (b ^ 2 * q) (q ^ 4) (k + 1) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  let rhsNumP : Polynomial ℂ :=
    Polynomial.C (qPochhammer (-(q ^ 2)) (q ^ 2) k) *
      ∏ j ∈ Finset.range k, (1 - Polynomial.X ^ 2 * Polynomial.C (q ^ 3 * (q ^ 4) ^ j))
  let rhsDenP : Polynomial ℂ :=
    Polynomial.C (qPochhammer (-(q ^ 2)) (q ^ 2) k) *
      ∏ j ∈ Finset.range (k + 1), (1 - Polynomial.X ^ 2 * Polynomial.C (q * (q ^ 4) ^ j))
  have heval_nums : ∀ (x : ℂ) (n : ℕ),
      (e12NumPoly k q n).eval x = (entry12CF (x * q ^ (2 * k + 1)) x q).nums n := fun x n ↦ by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 => rw [e12NumPoly, entry12_nums_zero, Polynomial.eval_zero]
      | 1 => rw [e12NumPoly, entry12_nums_one, Polynomial.eval_one]
      | m + 2 =>
        rw [entry12_nums_succ_succ]
        dsimp only [e12NumPoly]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, entry12Pair_a, entry12Pair_b]
        rw [ih (m + 1) (by omega), ih m (by omega)]
  have heval_dens : ∀ (x : ℂ) (n : ℕ),
      (e12DenPoly k q n).eval x = (entry12CF (x * q ^ (2 * k + 1)) x q).dens n := fun x n ↦ by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 => rw [e12DenPoly, entry12_dens_zero, Polynomial.eval_one]
      | 1 =>
        rw [e12DenPoly, entry12_dens_one]
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_X, Polynomial.eval_C]
      | m + 2 =>
        rw [entry12_dens_succ_succ]
        dsimp only [e12DenPoly]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, entry12Pair_a, entry12Pair_b]
        rw [ih (m + 1) (by omega), ih m (by omega)]
  have heval_rhsNum : ∀ x : ℂ, rhsNumP.eval x =
      qPochhammer (-(q ^ 2)) (q ^ 2) k * qPochhammer (x ^ 2 * q ^ 3) (q ^ 4) k := fun x ↦ by
    dsimp only [rhsNumP]
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_prod_range_poly, qPochhammer_def]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  have heval_rhsDen : ∀ x : ℂ, rhsDenP.eval x =
      qPochhammer (-(q ^ 2)) (q ^ 2) k * qPochhammer (x ^ 2 * q) (q ^ 4) (k + 1) := fun x ↦ by
    dsimp only [rhsDenP]
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_prod_range_poly, qPochhammer_def]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hsmall : ∀ t : ℕ,
      let x : ℂ := ((t + 3 : ℕ) : ℂ)⁻¹
      (entry12CF (x * q ^ (2 * k + 1)) x q).nums (k + 1) =
          qPochhammer (-(q ^ 2)) (q ^ 2) k * qPochhammer (x ^ 2 * q ^ 3) (q ^ 4) k ∧
        (entry12CF (x * q ^ (2 * k + 1)) x q).dens (k + 1) =
          qPochhammer (-(q ^ 2)) (q ^ 2) k * qPochhammer (x ^ 2 * q) (q ^ 4) (k + 1) := by
    intro t
    dsimp only
    set x : ℂ := ((t + 3 : ℕ) : ℂ)⁻¹
    set a₀ : ℂ := x * q ^ (2 * k + 1)
    have hx_norm : ‖x‖ < 1 / 2 := by
      dsimp [x]
      rw [norm_inv, Complex.norm_natCast]
      have hpos : (0 : ℝ) < (t + 3 : ℕ) := by positivity
      rw [inv_lt_comm₀ hpos (by norm_num)]
      have h3 : (3 : ℝ) ≤ (t + 3 : ℕ) := by exact_mod_cast (by omega : 3 ≤ t + 3)
      linarith
    have hx2q : ‖x ^ 2 * q‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖x‖ ^ 2 * ‖q‖ ≤ (1 / 2) ^ 2 * 1 :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx_norm.le 2) hq.le (norm_nonneg _)
              (by norm_num)
        _ < 1 := by norm_num
    have ha2q : ‖a₀ ^ 2 * q‖ < 1 := by
      rw [show a₀ ^ 2 * q = (x ^ 2 * q) * (q ^ (2 * k + 1)) ^ 2 by dsimp [a₀]; ring,
        norm_mul, norm_pow]
      have hq_pow : ‖q ^ (2 * k + 1)‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
      calc ‖x ^ 2 * q‖ * ‖q ^ (2 * k + 1)‖ ^ 2
          ≤ ‖x ^ 2 * q‖ * 1 := mul_le_mul_of_nonneg_left
              (pow_le_one₀ (norm_nonneg _) hq_pow) (norm_nonneg _)
        _ < 1 := by linarith
    have hx2q3 : ‖x ^ 2 * q ^ 3‖ < 1 := by
      rw [show x ^ 2 * q ^ 3 = (x ^ 2 * q) * q ^ 2 by ring, norm_mul, norm_pow]
      calc ‖x ^ 2 * q‖ * ‖q‖ ^ 2 ≤ ‖x ^ 2 * q‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg _)
        _ < 1 := by linarith
    have ha2q3 : ‖a₀ ^ 2 * q ^ 3‖ < 1 := by
      rw [show a₀ ^ 2 * q ^ 3 = (a₀ ^ 2 * q) * q ^ 2 by ring, norm_mul, norm_pow]
      calc ‖a₀ ^ 2 * q‖ * ‖q‖ ^ 2 ≤ ‖a₀ ^ 2 * q‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg _)
        _ < 1 := by linarith
    have hbx_nz : 1 - x ^ 2 * q ≠ 0 := by
      intro h
      have heq : x ^ 2 * q = 1 := by linear_combination -h
      rw [heq, norm_one] at hx2q
      linarith
    have hFk : e12F a₀ x q (k + 1) = qPochhammerInf (-((q ^ 2) ^ (k + 1))) (q ^ 2) := by
      rw [e12F_succ, e12Phi_terminating_eval, mul_one]
    have hFk_nz : e12F a₀ x q (k + 1) ≠ 0 := by
      rw [hFk]
      refine qPochhammerInf_ne_zero_of_norm_lt_one hq2 ?_
      rw [norm_neg, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq2 (Nat.succ_ne_zero k)
    have hinf_neg_split : qPochhammerInf (-(q ^ 2)) (q ^ 2) =
        qPochhammer (-(q ^ 2)) (q ^ 2) k * qPochhammerInf (-((q ^ 2) ^ (k + 1))) (q ^ 2) := by
      have hs := qPochhammerInf_eq_qPochhammer_mul hq2 (-(q ^ 2)) k
      simpa only [show -(q ^ 2) * (q ^ 2) ^ k = -((q ^ 2) ^ (k + 1)) by ring] using hs
    have hinf_b3_split : qPochhammerInf (x ^ 2 * q ^ 3) (q ^ 4) =
        qPochhammer (x ^ 2 * q ^ 3) (q ^ 4) k * qPochhammerInf (a₀ ^ 2 * q) (q ^ 4) := by
      have hs := qPochhammerInf_eq_qPochhammer_mul hq4 (x ^ 2 * q ^ 3) k
      have harg : (x ^ 2 * q ^ 3) * (q ^ 4) ^ k = a₀ ^ 2 * q := by dsimp [a₀]; ring
      rwa [harg] at hs
    have hinf_b1_split : qPochhammerInf (x ^ 2 * q) (q ^ 4) =
        qPochhammer (x ^ 2 * q) (q ^ 4) (k + 1) * qPochhammerInf (a₀ ^ 2 * q ^ 3) (q ^ 4) := by
      have hs := qPochhammerInf_eq_qPochhammer_mul hq4 (x ^ 2 * q) (k + 1)
      have harg : (x ^ 2 * q) * (q ^ 4) ^ (k + 1) = a₀ ^ 2 * q ^ 3 := by dsimp [a₀]; ring
      rwa [harg] at hs
    have hF1 : e12F a₀ x q 1 = e12F a₀ x q (k + 1) *
        (qPochhammer (-(q ^ 2)) (q ^ 2) k * qPochhammer (x ^ 2 * q ^ 3) (q ^ 4) k) := by
      rw [e12F_succ, zero_add, pow_one, e12Phi_q_sq hq ha2q, hFk, hinf_neg_split, hinf_b3_split]
      have ha1_nz : qPochhammerInf (a₀ ^ 2 * q) (q ^ 4) ≠ 0 :=
        qPochhammerInf_ne_zero_of_norm_lt_one hq4 ha2q
      rw [← mul_div_assoc, eq_comm, eq_div_iff ha1_nz]
      ring
    have hF0 : e12F a₀ x q 0 = e12F a₀ x q (k + 1) *
        (qPochhammer (-(q ^ 2)) (q ^ 2) k * qPochhammer (x ^ 2 * q) (q ^ 4) (k + 1)) := by
      rw [e12F_zero, e12Phi_one_sub hq ha2q, hFk, hinf_neg_split, hinf_b1_split]
      have ha3_nz : qPochhammerInf (a₀ ^ 2 * q ^ 3) (q ^ 4) ≠ 0 :=
        qPochhammerInf_ne_zero_of_norm_lt_one hq4 ha2q3
      rw [← mul_div_assoc, eq_comm, eq_div_iff ha3_nz]
      ring
    have hd_inv := entry12_dens_inv hq ha2q hbx_nz k (a := a₀) (b := x)
    have hn_inv := entry12_nums_inv hq ha2q hbx_nz k (a := a₀) (b := x)
    rw [entry12_term_pair_eq_zero, zero_mul, zero_mul, add_zero] at hd_inv hn_inv
    rw [hF1] at hn_inv
    rw [hF0] at hd_inv
    exact ⟨mul_right_cancel₀ hFk_nz (by linear_combination hn_inv),
      mul_right_cancel₀ hFk_nz (by linear_combination hd_inv)⟩
  have hP_num : e12NumPoly k q (k + 1) - rhsNumP = 0 := by
    refine poly_eq_zero_of_eval_inv_eq_zero fun t ↦ ?_
    simp only [Polynomial.eval_sub, heval_nums, heval_rhsNum, sub_eq_zero]
    exact (hsmall t).1
  have hP_den : e12DenPoly k q (k + 1) - rhsDenP = 0 := by
    refine poly_eq_zero_of_eval_inv_eq_zero fun t ↦ ?_
    simp only [Polynomial.eval_sub, heval_dens, heval_rhsDen, sub_eq_zero]
    exact (hsmall t).2
  have hnums_eq : e12NumPoly k q (k + 1) = rhsNumP := sub_eq_zero.mp hP_num
  have hdens_eq : e12DenPoly k q (k + 1) = rhsDenP := sub_eq_zero.mp hP_den
  constructor
  · rw [← heval_nums b (k + 1), hnums_eq, heval_rhsNum]
  · rw [← heval_dens b (k + 1), hdens_eq, heval_rhsDen]

private def e12TailDen (k : ℕ) (q x : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => (1 - x) * (q ^ (2 * (k + 1)) + 1)
  | t + 2 => (1 - x) * (q ^ (2 * (k + t + 2)) + 1) * e12TailDen k q x (t + 1) +
      x * (1 - q ^ (2 * (t + 1))) * (1 - q ^ (4 * k + 2 * t + 4)) * e12TailDen k q x t

private lemma entry12_tail_factorization {b q : ℂ} (k t : ℕ) :
    (entry12CF (b * q ^ (2 * k + 1)) b q).nums (k + 1 + t) =
        e12TailDen k q (b * q ^ (2 * k + 1) * b) t *
          (entry12CF (b * q ^ (2 * k + 1)) b q).nums (k + 1) ∧
      (entry12CF (b * q ^ (2 * k + 1)) b q).dens (k + 1 + t) =
        e12TailDen k q (b * q ^ (2 * k + 1) * b) t *
          (entry12CF (b * q ^ (2 * k + 1)) b q).dens (k + 1) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 => simp [e12TailDen]
    | 1 =>
      rw [show k + 1 + 1 = k + 2 by omega, entry12_nums_succ_succ, entry12_dens_succ_succ,
        entry12_term_pair_eq_zero, zero_mul, add_zero, zero_mul, add_zero]
      dsimp only [e12TailDen]
      rw [entry12Pair_b]
      constructor <;> ring
    | m + 2 =>
      rw [show k + 1 + (m + 2) = (k + 1 + m) + 2 by omega, entry12_nums_succ_succ,
        entry12_dens_succ_succ]
      obtain ⟨ih1n, ih1d⟩ := ih (m + 1) (by omega)
      obtain ⟨ih0n, ih0d⟩ := ih m (by omega)
      rw [show k + 1 + m + 1 = k + 1 + (m + 1) by omega, ih1n, ih0n, ih1d, ih0d]
      have ha_eq : (entry12Pair (b * q ^ (2 * k + 1)) b q (k + 1 + m)).a =
          (b * q ^ (2 * k + 1) * b) * (1 - q ^ (2 * (m + 1))) *
            (1 - q ^ (4 * k + 2 * m + 4)) := by
        rw [entry12Pair_a]
        have hp1 : q ^ (2 * (k + 1 + m) + 1) = q ^ (2 * k + 1) * q ^ (2 * (m + 1)) := by
          rw [← pow_add]; congr 1; omega
        have hp2 : q ^ (2 * k + 1) * (q ^ (2 * k + 1) * q ^ (2 * (m + 1))) =
            q ^ (4 * k + 2 * m + 4) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hp1]
        calc (b * q ^ (2 * k + 1) - b * (q ^ (2 * k + 1) * q ^ (2 * (m + 1)))) *
              (b - b * q ^ (2 * k + 1) * (q ^ (2 * k + 1) * q ^ (2 * (m + 1))))
            = (b * q ^ (2 * k + 1) * b) * (1 - q ^ (2 * (m + 1))) *
                (1 - q ^ (2 * k + 1) * (q ^ (2 * k + 1) * q ^ (2 * (m + 1)))) := by ring
          _ = (b * q ^ (2 * k + 1) * b) * (1 - q ^ (2 * (m + 1))) *
                (1 - q ^ (4 * k + 2 * m + 4)) := by rw [hp2]
      have hb_eq : (entry12Pair (b * q ^ (2 * k + 1)) b q (k + 1 + m)).b =
          (1 - b * q ^ (2 * k + 1) * b) * (q ^ (2 * (k + m + 2)) + 1) := by
        rw [entry12Pair_b, show 2 * (k + 1 + m + 1) = 2 * (k + m + 2) by omega]
      rw [ha_eq, hb_eq]
      dsimp only [e12TailDen]
      constructor <;> ring

private lemma e12TailDen_palindrome {k : ℕ} {q x : ℂ} (hx : x ≠ 0) (t : ℕ) :
    e12TailDen k q x t = (-x) ^ t * e12TailDen k q x⁻¹ t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 => simp [e12TailDen]
    | 1 =>
      simp only [e12TailDen, pow_one]
      field_simp [hx]
      ring
    | m + 2 =>
      dsimp only [e12TailDen]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      field_simp [hx]
      ring

private noncomputable def gBaseTerm (k : ℕ) (q μ : ℂ) (n : ℕ) : ℂ :=
  (∏ j ∈ Finset.range n, (q ^ (2 * k + 2) + q ^ (2 * j + 2)) * (1 - μ * q ^ (2 * j))) /
    (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (-(q ^ (2 * k + 2) * μ)) (q ^ 2) n)

private noncomputable def gPhi (k : ℕ) (q y μ : ℂ) : ℂ :=
  ∑' n : ℕ, y ^ n * gBaseTerm k q μ n

private noncomputable def gF (k : ℕ) (q y : ℂ) (t : ℕ) : ℂ :=
  qPochhammerInf (-((q ^ 2) ^ (k + 1 + t))) (q ^ 2) * gPhi k q y ((q ^ 2) ^ t)

private lemma exists_sq_eq (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, by simp⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]

private lemma e12Term_eq_gBaseTerm (b q : ℂ) (k : ℕ) (μ : ℂ) (n : ℕ) :
    e12Term (b * q ^ (2 * k + 1)) b q (q ^ (2 * k + 2) * μ) n =
      (b ^ 2 * q ^ (2 * k + 1)) ^ n * gBaseTerm k q μ n := by
  rw [e12Term_def, gBaseTerm]
  have hnum : ∏ j ∈ Finset.range n,
      (b * q ^ (2 * k + 1) + b * q ^ (2 * j + 1)) *
        (b * q ^ (2 * k + 1) * q - b * (q ^ (2 * k + 2) * μ) * q ^ (2 * j)) =
      (b ^ 2 * q ^ (2 * k + 1)) ^ n *
        ∏ j ∈ Finset.range n, (q ^ (2 * k + 2) + q ^ (2 * j + 2)) * (1 - μ * q ^ (2 * j)) := by
    calc ∏ j ∈ Finset.range n,
          (b * q ^ (2 * k + 1) + b * q ^ (2 * j + 1)) *
            (b * q ^ (2 * k + 1) * q - b * (q ^ (2 * k + 2) * μ) * q ^ (2 * j))
        = ∏ j ∈ Finset.range n, (b ^ 2 * q ^ (2 * k + 1)) *
            ((q ^ (2 * k + 2) + q ^ (2 * j + 2)) * (1 - μ * q ^ (2 * j))) :=
          Finset.prod_congr rfl fun j _ ↦ by ring
      _ = (∏ _j ∈ Finset.range n, b ^ 2 * q ^ (2 * k + 1)) *
            ∏ j ∈ Finset.range n, (q ^ (2 * k + 2) + q ^ (2 * j + 2)) * (1 - μ * q ^ (2 * j)) :=
          Finset.prod_mul_distrib
      _ = (b ^ 2 * q ^ (2 * k + 1)) ^ n *
            ∏ j ∈ Finset.range n, (q ^ (2 * k + 2) + q ^ (2 * j + 2)) * (1 - μ * q ^ (2 * j)) := by
          rw [Finset.prod_const, Finset.card_range]
  rw [hnum]
  ring

private lemma continuousAt_gPhi_pow {k t : ℕ} {q y₀ : ℂ} (hq : ‖q‖ < 1) (hy₀ : ‖y₀‖ < 1) :
    ContinuousAt (fun y : ℂ ↦ gPhi k q y ((q ^ 2) ^ t)) y₀ := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  set μ : ℂ := (q ^ 2) ^ t
  have hratio : Tendsto (fun n : ℕ ↦
      ((q ^ (2 * k + 2) + q ^ (2 * n + 2)) * (1 - μ * q ^ (2 * n))) /
        ((1 - (q ^ 2) ^ (n + 1)) * (1 + (q ^ (2 * k + 2) * μ) * (q ^ 2) ^ n)))
      atTop (nhds (q ^ (2 * k + 2))) := by
    have hqpow : Tendsto (fun n : ℕ ↦ q ^ n) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (by simpa [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
    have hq2n : Tendsto (fun n : ℕ ↦ q ^ (2 * n)) atTop (nhds 0) :=
      hqpow.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun _ hn ↦ by omega⟩)
    have hq2n2 : Tendsto (fun n : ℕ ↦ q ^ (2 * n + 2)) atTop (nhds 0) :=
      hqpow.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun _ hn ↦ by omega⟩)
    have hq2_n : Tendsto (fun n : ℕ ↦ (q ^ 2) ^ n) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (by simpa [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq2)
    have hq2_n1 : Tendsto (fun n : ℕ ↦ (q ^ 2) ^ (n + 1)) atTop (nhds 0) :=
      hq2_n.comp (tendsto_add_atTop_nat 1)
    have hnum := ((tendsto_const_nhds (x := q ^ (2 * k + 2))).add hq2n2).mul
      ((tendsto_const_nhds (x := (1 : ℂ))).sub ((tendsto_const_nhds (x := μ)).mul hq2n))
    have hden := ((tendsto_const_nhds (x := (1 : ℂ))).sub hq2_n1).mul
      ((tendsto_const_nhds (x := (1 : ℂ))).add
        ((tendsto_const_nhds (x := q ^ (2 * k + 2) * μ)).mul hq2_n))
    have hden0 : ((1 : ℂ) - 0) * ((1 : ℂ) + (q ^ (2 * k + 2) * μ) * 0) ≠ 0 := by norm_num
    have hdiv : Tendsto (fun n : ℕ ↦
        ((q ^ (2 * k + 2) + q ^ (2 * n + 2)) * (1 - μ * q ^ (2 * n))) /
          ((1 - (q ^ 2) ^ (n + 1)) * (1 + (q ^ (2 * k + 2) * μ) * (q ^ 2) ^ n)))
        atTop (nhds (((q ^ (2 * k + 2) + 0) * (1 - μ * 0)) /
          ((1 - 0) * (1 + (q ^ (2 * k + 2) * μ) * 0)))) :=
      hnum.div hden hden0
    simpa only [add_zero, mul_zero, sub_zero, mul_one, div_one] using hdiv
  have hnorm_lim : Tendsto (fun n : ℕ ↦
      ‖((q ^ (2 * k + 2) + q ^ (2 * n + 2)) * (1 - μ * q ^ (2 * n))) /
        ((1 - (q ^ 2) ^ (n + 1)) * (1 + (q ^ (2 * k + 2) * μ) * (q ^ 2) ^ n))‖)
      atTop (nhds ‖q ^ (2 * k + 2)‖) :=
    continuous_norm.continuousAt.tendsto.comp hratio
  have hlt1 : ‖q ^ (2 * k + 2)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hev_step : ∀ᶠ n in atTop, ‖gBaseTerm k q μ (n + 1)‖ ≤ ‖gBaseTerm k q μ n‖ := by
    refine (Metric.tendsto_nhds.mp hnorm_lim (1 - ‖q ^ (2 * k + 2)‖)
      (by linarith)).mono fun n hn ↦ ?_
    rw [Real.dist_eq] at hn
    have hle1 : ‖((q ^ (2 * k + 2) + q ^ (2 * n + 2)) * (1 - μ * q ^ (2 * n))) /
        ((1 - (q ^ 2) ^ (n + 1)) * (1 + (q ^ (2 * k + 2) * μ) * (q ^ 2) ^ n))‖ ≤ 1 := by
      linarith [(abs_lt.mp hn).2]
    have hrec : gBaseTerm k q μ (n + 1) = gBaseTerm k q μ n *
        (((q ^ (2 * k + 2) + q ^ (2 * n + 2)) * (1 - μ * q ^ (2 * n))) /
          ((1 - (q ^ 2) ^ (n + 1)) * (1 + (q ^ (2 * k + 2) * μ) * (q ^ 2) ^ n))) := by
      simp only [gBaseTerm, Finset.prod_range_succ, qPochhammer_succ, neg_mul, sub_neg_eq_add]
      have hqpow : q ^ 2 * (q ^ 2) ^ n = (q ^ 2) ^ (n + 1) := by ring
      have hqpow2 : q ^ (2 * (n + 1)) = (q ^ 2) ^ (n + 1) := by rw [← pow_mul]
      rw [hqpow, ← hqpow2, show q ^ (2 * n + 2) = q ^ (2 * (n + 1)) by ring]
      have hqpow3 : q ^ (2 * k + 2) * μ * (q ^ 2) ^ n = q ^ (2 * k + 2) * μ * q ^ (2 * n) := by
        rw [← pow_mul]
      rw [hqpow3]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hrec, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hle1
  obtain ⟨N, hN⟩ := hev_step.exists_forall_of_atTop
  let norms : Finset ℝ := (Finset.range (N + 1)).image (fun n ↦ ‖gBaseTerm k q μ n‖)
  have hM_mem0 : ‖gBaseTerm k q μ 0‖ ∈ norms :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos N), rfl⟩
  set M : ℝ := norms.max' ⟨‖gBaseTerm k q μ 0‖, hM_mem0⟩
  have hM_bound : ∀ n : ℕ, ‖gBaseTerm k q μ n‖ ≤ M := fun n ↦ by
    rcases le_or_gt n N with hnN | hNn
    · exact Finset.le_max' norms _ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNn.le
      have hind : ∀ j : ℕ, ‖gBaseTerm k q μ (N + j)‖ ≤ ‖gBaseTerm k q μ N‖ := fun j ↦ by
        induction j with
        | zero => simp
        | succ m ih => exact (hN (N + m) (by omega)).trans ih
      exact (hind d).trans (Finset.le_max' norms _
        (Finset.mem_image.mpr ⟨N, Finset.mem_range.mpr (Nat.lt_succ_self N), rfl⟩))
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM_bound 0)
  set r : ℝ := (‖y₀‖ + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg y₀]
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hsum : Summable fun n : ℕ ↦ M * r ^ n :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left M
  refine tendsto_tsum_of_dominated_convergence hsum
    (fun n ↦ ((continuous_pow n).mul continuous_const).continuousAt) ?_
  rw [Metric.eventually_nhds_iff]
  refine ⟨(1 - ‖y₀‖) / 2, by linarith, fun y hy n ↦ ?_⟩
  have hy_le : ‖y‖ ≤ r := by
    rw [dist_eq_norm] at hy
    calc ‖y‖ = ‖y₀ + (y - y₀)‖ := by ring_nf
      _ ≤ ‖y₀‖ + ‖y - y₀‖ := norm_add_le _ _
      _ ≤ r := by dsimp [r]; linarith
  rw [norm_mul, norm_pow]
  calc ‖y‖ ^ n * ‖gBaseTerm k q μ n‖
      ≤ r ^ n * M := mul_le_mul (pow_le_pow_left₀ (norm_nonneg y) hy_le n) (hM_bound n)
          (norm_nonneg _) (pow_nonneg hr_pos.le n)
    _ = M * r ^ n := mul_comm _ _

private lemma gF_zero {k : ℕ} {q y : ℂ} :
    gF k q y 0 = qPochhammerInf (-((q ^ 2) ^ (k + 1))) (q ^ 2) := by
  have hzero : ∀ m : ℕ, y ^ (m + 1) * gBaseTerm k q ((q ^ 2) ^ 0) (m + 1) = 0 := fun m ↦ by
    simp only [pow_zero, gBaseTerm]
    have hprod : ∏ j ∈ Finset.range (m + 1),
        (q ^ (2 * k + 2) + q ^ (2 * j + 2)) * (1 - 1 * q ^ (2 * j)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos m)) ?_
      simp
    rw [hprod, zero_div, mul_zero]
  have hsum : Summable fun n : ℕ ↦ y ^ n * gBaseTerm k q ((q ^ 2) ^ 0) n := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hn)
    exact hzero m
  rw [gF, add_zero, gPhi, ← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  simp only [hzero, tsum_zero, add_zero]
  simp [gBaseTerm]

private lemma gPhi_zero_eq {k : ℕ} {q y : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hy : ‖y‖ < 1) :
    gPhi k q y 0 =
      qPochhammerInf (-y * q ^ 2) (q ^ 2) / qPochhammerInf (y * q ^ (2 * k + 2)) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hyq : ‖y * q ^ (2 * k + 2)‖ < 1 := by
    rw [norm_mul, norm_pow]
    have hle : ‖q‖ ^ (2 * k + 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    calc ‖y‖ * ‖q‖ ^ (2 * k + 2) ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ < 1 := by linarith
  have hterm : ∀ n : ℕ, y ^ n * gBaseTerm k q 0 n =
      qPochhammer (-((q ^ (2 * k))⁻¹)) (q ^ 2) n / qPochhammer (q ^ 2) (q ^ 2) n *
        (y * q ^ (2 * k + 2)) ^ n := fun n ↦ by
    rw [gBaseTerm, mul_zero, neg_zero, qPochhammer_zero_left, mul_one]
    have hnum : y ^ n * ∏ j ∈ Finset.range n,
          (q ^ (2 * k + 2) + q ^ (2 * j + 2)) * (1 - 0 * q ^ (2 * j)) =
        qPochhammer (-((q ^ (2 * k))⁻¹)) (q ^ 2) n * (y * q ^ (2 * k + 2)) ^ n := by
      calc y ^ n * ∏ j ∈ Finset.range n,
              (q ^ (2 * k + 2) + q ^ (2 * j + 2)) * (1 - 0 * q ^ (2 * j))
          = (∏ _j ∈ Finset.range n, y) * ∏ j ∈ Finset.range n,
              (q ^ (2 * k + 2) + q ^ (2 * j + 2)) * (1 - 0 * q ^ (2 * j)) := by
            rw [Finset.prod_const, Finset.card_range]
        _ = ∏ j ∈ Finset.range n,
              y * ((q ^ (2 * k + 2) + q ^ (2 * j + 2)) * (1 - 0 * q ^ (2 * j))) := by
            rw [← Finset.prod_mul_distrib]
        _ = ∏ j ∈ Finset.range n,
              (1 - -((q ^ (2 * k))⁻¹) * (q ^ 2) ^ j) * (y * q ^ (2 * k + 2)) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            have hqk : q ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) hq0
            have hq2j : (q ^ 2) ^ j = q ^ (2 * j) := by rw [← pow_mul]
            rw [hq2j]
            field_simp [hqk]
            ring
        _ = (∏ j ∈ Finset.range n, (1 - -((q ^ (2 * k))⁻¹) * (q ^ 2) ^ j)) *
              (∏ _j ∈ Finset.range n, y * q ^ (2 * k + 2)) := Finset.prod_mul_distrib
        _ = qPochhammer (-((q ^ (2 * k))⁻¹)) (q ^ 2) n * (y * q ^ (2 * k + 2)) ^ n := by
            rw [qPochhammer_def, Finset.prod_const, Finset.card_range]
    rw [← mul_div_assoc, hnum]
    ring
  have hqb := QCalculus.tsum_qBinomial (-((q ^ (2 * k))⁻¹)) hq2 hyq
  have harg : -((q ^ (2 * k))⁻¹) * (y * q ^ (2 * k + 2)) = -y * q ^ 2 := by
    have hqk : q ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) hq0
    field_simp [hqk]
    ring
  rw [harg] at hqb
  rw [gPhi]
  simpa only [hterm] using hqb

private lemma e12F_rec_succ {a b q : ℂ} (hq : ‖q‖ < 1) (ha2q : ‖a ^ 2 * q‖ < 1)
    (hb2q : 1 - b ^ 2 * q ≠ 0) (m : ℕ) :
    e12F a b q (m + 1) =
      (entry12Pair a b q m).b * e12F a b q (m + 2) +
        (entry12Pair a b q (m + 1)).a * e12F a b q (m + 3) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hlam : ∀ n : ℕ, 1 + (q ^ 2) ^ (m + 1) * (q ^ 2) ^ n ≠ 0 := fun n ↦ by
    intro h
    have hpow : (q ^ 2) ^ (m + 1 + n) = -1 := by
      have hm : (q ^ 2) ^ (m + 1) * (q ^ 2) ^ n = (q ^ 2) ^ (m + 1 + n) := by rw [← pow_add]
      linear_combination h + hm
    have hlt : ‖(q ^ 2) ^ (m + 1 + n)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq2 (by omega)
    rw [hpow, norm_neg, norm_one] at hlt
    linarith
  have hrec := e12Phi_three_term (a := a) (b := b) hq ha2q hb2q hlam
  have hinf1 : qPochhammerInf (-((q ^ 2) ^ (m + 1))) (q ^ 2) =
      (1 + (q ^ 2) ^ (m + 1)) * qPochhammerInf (-((q ^ 2) ^ (m + 2))) (q ^ 2) := by
    have hs := qPochhammerInf_eq_mul_shift hq2 (-((q ^ 2) ^ (m + 1)))
    simpa only [sub_neg_eq_add, show -((q ^ 2) ^ (m + 1)) * q ^ 2 = -((q ^ 2) ^ (m + 2)) by ring]
      using hs
  have hinf2 : qPochhammerInf (-((q ^ 2) ^ (m + 2))) (q ^ 2) =
      (1 + (q ^ 2) ^ (m + 2)) * qPochhammerInf (-((q ^ 2) ^ (m + 3))) (q ^ 2) := by
    have hs := qPochhammerInf_eq_mul_shift hq2 (-((q ^ 2) ^ (m + 2)))
    simpa only [sub_neg_eq_add, show -((q ^ 2) ^ (m + 2)) * q ^ 2 = -((q ^ 2) ^ (m + 3)) by ring]
      using hs
  have hpow1 : (q ^ 2) ^ (m + 1) * q ^ 2 = (q ^ 2) ^ (m + 2) := by ring
  have hpow2 : (q ^ 2) ^ (m + 1) * q ^ 4 = (q ^ 2) ^ (m + 3) := by ring
  have hq2m : (q ^ 2) ^ (m + 1) = q ^ (2 * (m + 1)) := by ring
  have hq2m1 : (q ^ 2) ^ (m + 1) * q = q ^ (2 * (m + 1) + 1) := by ring
  rw [hpow1, hpow2] at hrec
  have hmul := congrArg (fun x ↦ qPochhammerInf (-((q ^ 2) ^ (m + 3))) (q ^ 2) * x) hrec
  rw [e12F_succ, e12F_succ, e12F_succ, entry12Pair_b, entry12Pair_a, hinf1, hinf2, ← hq2m,
    ← hq2m1]
  linear_combination hmul

private lemma gF_recurrence {k : ℕ} {q y : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hy : ‖y‖ < 1)
    (t : ℕ) :
    gF k q y t = (1 - y) * (q ^ (2 * (k + t + 1)) + 1) * gF k q y (t + 1) +
      y * (1 - q ^ (2 * (t + 1))) * (1 - q ^ (4 * k + 2 * t + 4)) * gF k q y (t + 2) := by
  have hrec_ne : ∀ z : ℂ, ‖z‖ < 1 → z ≠ q ^ (2 * k) →
      gF k q z t = (1 - z) * (q ^ (2 * (k + t + 1)) + 1) * gF k q z (t + 1) +
        z * (1 - q ^ (2 * (t + 1))) * (1 - q ^ (4 * k + 2 * t + 4)) * gF k q z (t + 2) := by
    intro z hz hzq
    obtain ⟨b₀, hb₀⟩ := exists_sq_eq (z / q ^ (2 * k + 1))
    set a₀ : ℂ := b₀ * q ^ (2 * k + 1)
    have hqk1 : q ^ (2 * k + 1) ≠ 0 := pow_ne_zero (2 * k + 1) hq0
    have hab₀ : a₀ * b₀ = z := by
      dsimp [a₀]
      calc b₀ * q ^ (2 * k + 1) * b₀ = b₀ ^ 2 * q ^ (2 * k + 1) := by ring
        _ = (z / q ^ (2 * k + 1)) * q ^ (2 * k + 1) := by rw [hb₀]
        _ = z := div_mul_cancel₀ _ hqk1
    have hba₀ : b₀ ^ 2 * q ^ (2 * k + 1) = z := by rw [hb₀]; exact div_mul_cancel₀ _ hqk1
    have ha2q : ‖a₀ ^ 2 * q‖ < 1 := by
      have ha2q_eq : a₀ ^ 2 * q = z * q ^ (2 * k + 2) := by
        calc a₀ ^ 2 * q = (b₀ ^ 2 * q ^ (2 * k + 1)) * q ^ (2 * k + 2) := by dsimp [a₀]; ring
          _ = z * q ^ (2 * k + 2) := by rw [hba₀]
      rw [ha2q_eq, norm_mul, norm_pow]
      have hqle : ‖q‖ ^ (2 * k + 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      calc ‖z‖ * ‖q‖ ^ (2 * k + 2) ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hqle (norm_nonneg _)
        _ < 1 := by linarith
    have hb2q : 1 - b₀ ^ 2 * q ≠ 0 := by
      have hq2k : q ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) hq0
      have hbeq : b₀ ^ 2 * q = z / q ^ (2 * k) := by
        rw [hb₀]
        field_simp [hqk1, hq2k]
        ring
      rw [hbeq]
      intro h
      apply hzq
      have h1 : (q ^ (2 * k) - z) / q ^ (2 * k) = 0 := by
        rw [sub_div, div_self hq2k]
        exact h
      have h2 : q ^ (2 * k) - z = 0 := (div_eq_zero_iff.mp h1).resolve_right hq2k
      exact (sub_eq_zero.mp h2).symm
    have hg_eq : ∀ s : ℕ, gF k q z s = e12F a₀ b₀ q (k + 1 + s) := fun s ↦ by
      rw [gF, show k + 1 + s = (k + s) + 1 by omega, e12F_succ, gPhi]
      congr 1
      rw [e12Phi_def]
      refine tsum_congr fun n ↦ ?_
      have hpow : (q ^ 2) ^ (k + s + 1) = q ^ (2 * k + 2) * (q ^ 2) ^ s := by ring
      rw [hpow, e12Term_eq_gBaseTerm b₀ q k ((q ^ 2) ^ s) n, hba₀]
    have hrec := e12F_rec_succ hq ha2q hb2q (k + t) (a := a₀) (b := b₀)
    have hb_pair : (entry12Pair a₀ b₀ q (k + t)).b = (1 - z) * (q ^ (2 * (k + t + 1)) + 1) := by
      simp only [entry12Pair_b, hab₀]
    have ha_pair : (entry12Pair a₀ b₀ q (k + t + 1)).a =
        z * (1 - q ^ (2 * (t + 1))) * (1 - q ^ (4 * k + 2 * t + 4)) := by
      simp only [entry12Pair_a]
      have hp1 : q ^ (2 * (k + t + 1) + 1) = q ^ (2 * k + 1) * q ^ (2 * (t + 1)) := by
        rw [← pow_add]; congr 1; omega
      have hp2 : q ^ (2 * k + 1) * q ^ (2 * (k + t + 1) + 1) = q ^ (4 * k + 2 * t + 4) := by
        rw [← pow_add]; congr 1; omega
      have ha_sub : a₀ - b₀ * q ^ (2 * (k + t + 1) + 1) =
          b₀ * q ^ (2 * k + 1) * (1 - q ^ (2 * (t + 1))) := by
        dsimp [a₀]; rw [hp1]; ring
      have hb_sub : b₀ - a₀ * q ^ (2 * (k + t + 1) + 1) =
          b₀ * (1 - q ^ (4 * k + 2 * t + 4)) := by
        dsimp [a₀]; rw [mul_assoc, hp2]; ring
      rw [ha_sub, hb_sub]
      linear_combination (1 - q ^ (2 * (t + 1))) * (1 - q ^ (4 * k + 2 * t + 4)) * hba₀
    rw [hb_pair, ha_pair, show k + t + 1 = k + 1 + t by omega,
      show k + t + 2 = k + 1 + (t + 1) by omega, show k + t + 3 = k + 1 + (t + 2) by omega,
      ← hg_eq t, ← hg_eq (t + 1), ← hg_eq (t + 2)] at hrec
    simpa only [show k + 1 + t = k + t + 1 by omega] using hrec
  by_cases hyq : y ≠ q ^ (2 * k)
  · exact hrec_ne y hy hyq
  rw [not_ne_iff] at hyq
  let seq : ℕ → ℂ := fun s ↦ y + (((s + 1 : ℕ) : ℝ)⁻¹ : ℂ)
  have hseq_lim : Tendsto seq atTop (nhds y) := by
    have hinv_r : Tendsto (fun s : ℕ ↦ ((s + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hinv_c : Tendsto (fun s : ℕ ↦ (((s + 1 : ℕ) : ℝ)⁻¹ : ℂ)) atTop (nhds 0) := by
      have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hinv_r
      simpa only [Function.comp_def, Complex.ofReal_zero, Complex.ofReal_inv] using hc
    simpa [seq] using tendsto_const_nhds.add hinv_c
  have hseq_ball : ∀ᶠ s in atTop, ‖seq s‖ < 1 := by
    refine (Metric.tendsto_nhds.mp hseq_lim (1 - ‖y‖) (by linarith)).mono fun s hs ↦ ?_
    rw [dist_eq_norm] at hs
    calc ‖seq s‖ = ‖y + (seq s - y)‖ := by ring_nf
      _ ≤ ‖y‖ + ‖seq s - y‖ := norm_add_le _ _
      _ < 1 := by linarith
  have hevent : ∀ᶠ s in atTop,
      gF k q (seq s) t = (1 - seq s) * (q ^ (2 * (k + t + 1)) + 1) * gF k q (seq s) (t + 1) +
        seq s * (1 - q ^ (2 * (t + 1))) * (1 - q ^ (4 * k + 2 * t + 4)) *
          gF k q (seq s) (t + 2) := by
    filter_upwards [hseq_ball] with s hs
    have hne : seq s ≠ q ^ (2 * k) := by
      rw [← hyq]
      intro h
      have h0 : (((s + 1 : ℕ) : ℝ)⁻¹ : ℂ) = 0 := by dsimp [seq] at h; linear_combination h
      have hnz : (((s + 1 : ℕ) : ℝ)⁻¹ : ℂ) ≠ 0 := by
        norm_cast; exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s))
      exact hnz h0
    exact hrec_ne (seq s) hs hne
  have hc0 : ContinuousAt (fun z : ℂ ↦ gF k q z t) y :=
    continuous_const.continuousAt.mul (continuousAt_gPhi_pow hq hy)
  have hc1 : ContinuousAt (fun z : ℂ ↦
      (1 - z) * (q ^ (2 * (k + t + 1)) + 1) * gF k q z (t + 1) +
        z * (1 - q ^ (2 * (t + 1))) * (1 - q ^ (4 * k + 2 * t + 4)) * gF k q z (t + 2)) y := by
    have ha : ContinuousAt (fun z : ℂ ↦ gF k q z (t + 1)) y :=
      continuous_const.continuousAt.mul (continuousAt_gPhi_pow hq hy)
    have hb : ContinuousAt (fun z : ℂ ↦ gF k q z (t + 2)) y :=
      continuous_const.continuousAt.mul (continuousAt_gPhi_pow hq hy)
    exact (((continuous_const.sub continuous_id).mul continuous_const).continuousAt.mul ha).add
      (((continuous_id.mul continuous_const).mul continuous_const).continuousAt.mul hb)
  exact tendsto_nhds_unique
    ((hc0.tendsto.comp hseq_lim).congr' hevent)
    (hc1.tendsto.comp hseq_lim)

private lemma e12TailDen_inv {k : ℕ} {q y : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hy : ‖y‖ < 1)
    (t : ℕ) :
    e12TailDen k q y (t + 1) * gF k q y (t + 1) +
      y * (1 - q ^ (2 * (t + 1))) * (1 - q ^ (4 * k + 2 * t + 4)) * e12TailDen k q y t *
        gF k q y (t + 2) =
      gF k q y 0 := by
  induction t with
  | zero =>
    have hrec := gF_recurrence hq0 hq hy (k := k) 0
    simp only [e12TailDen, add_zero, mul_zero, mul_one] at hrec ⊢
    exact hrec.symm
  | succ m ih =>
    have hrec := gF_recurrence hq0 hq hy (k := k) (m + 1)
    have hden : e12TailDen k q y (m + 2) =
        (1 - y) * (q ^ (2 * (k + m + 2)) + 1) * e12TailDen k q y (m + 1) +
          y * (1 - q ^ (2 * (m + 1))) * (1 - q ^ (4 * k + 2 * m + 4)) * e12TailDen k q y m := rfl
    rw [show m + 1 + 1 = m + 2 by omega, hden]
    have hrec' : gF k q y (m + 1) =
        (1 - y) * (q ^ (2 * (k + m + 2)) + 1) * gF k q y (m + 2) +
          y * (1 - q ^ (2 * (m + 2))) * (1 - q ^ (4 * k + 2 * (m + 1) + 4)) *
            gF k q y (m + 3) := by
      simpa only [show k + (m + 1) + 1 = k + m + 2 by omega,
        show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega] using hrec
    linear_combination ih - e12TailDen k q y (m + 1) * hrec'

private lemma e12TailDen_eventually_ne_zero_of_norm_lt_one {k : ℕ} {q y : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (hy : ‖y‖ < 1) :
    ∀ᶠ t in atTop, e12TailDen k q y t ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  obtain ⟨b₀, hb₀⟩ := exists_sq_eq (y / q ^ (2 * k + 1))
  set a₀ : ℂ := b₀ * q ^ (2 * k + 1)
  have hqk1 : q ^ (2 * k + 1) ≠ 0 := pow_ne_zero (2 * k + 1) hq0
  have hba₀ : b₀ ^ 2 * q ^ (2 * k + 1) = y := by rw [hb₀]; exact div_mul_cancel₀ _ hqk1
  have ha2q : ‖a₀ ^ 2 * q‖ < 1 := by
    have ha2q_eq : a₀ ^ 2 * q = y * q ^ (2 * k + 2) := by
      calc a₀ ^ 2 * q = (b₀ ^ 2 * q ^ (2 * k + 1)) * q ^ (2 * k + 2) := by dsimp [a₀]; ring
        _ = y * q ^ (2 * k + 2) := by rw [hba₀]
    rw [ha2q_eq, norm_mul, norm_pow]
    have hqle : ‖q‖ ^ (2 * k + 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    calc ‖y‖ * ‖q‖ ^ (2 * k + 2) ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left hqle (norm_nonneg _)
      _ < 1 := by linarith
  have hG_lim : Tendsto (gF k q y) atTop (nhds (gPhi k q y 0)) := by
    have hqpow_zero : Tendsto (fun t : ℕ ↦ -((q ^ 2) ^ (k + 1 + t))) atTop (nhds 0) := by
      rw [← neg_zero]
      refine Tendsto.neg ?_
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa only [Function.comp_def, norm_pow, norm_neg] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq2).comp
            (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun _ hn ↦ by omega⟩))
    have hinf_lim : Tendsto (fun t : ℕ ↦ qPochhammerInf (-((q ^ 2) ^ (k + 1 + t))) (q ^ 2))
        atTop (nhds 1) :=
      tendsto_qPochhammerInf_of_tendsto_zero hq2 hqpow_zero
    have hphi_eq : (fun t : ℕ ↦ gPhi k q y ((q ^ 2) ^ t)) =
        fun t : ℕ ↦ e12Phi a₀ b₀ q ((q ^ 2) ^ (k + 1 + t)) := by
      funext t
      rw [gPhi, e12Phi_def]
      refine tsum_congr fun n ↦ ?_
      have hpow : (q ^ 2) ^ (k + 1 + t) = q ^ (2 * k + 2) * (q ^ 2) ^ t := by ring
      rw [hpow, e12Term_eq_gBaseTerm b₀ q k ((q ^ 2) ^ t) n, hba₀]
    have hphi0_eq : gPhi k q y 0 = e12Phi a₀ b₀ q 0 := by
      rw [gPhi, e12Phi_def]
      refine tsum_congr fun n ↦ ?_
      have hz : (0 : ℂ) = q ^ (2 * k + 2) * 0 := (mul_zero _).symm
      rw [hz, e12Term_eq_gBaseTerm b₀ q k 0 n, hba₀, mul_zero]
    have hphi_lim : Tendsto (fun t : ℕ ↦ gPhi k q y ((q ^ 2) ^ t)) atTop (nhds (gPhi k q y 0)) := by
      rw [hphi_eq, hphi0_eq]
      exact (tendsto_e12Phi_pow_atTop hq ha2q).comp
        (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun _ hn ↦ by omega⟩)
    have hmul := hinf_lim.mul hphi_lim
    rw [one_mul] at hmul
    exact hmul.congr fun t ↦ rfl
  have hL_nz : gPhi k q y 0 ≠ 0 := by
    rw [gPhi_zero_eq hq0 hq hy]
    have hyq2 : ‖-y * q ^ 2‖ < 1 := by
      rw [norm_mul, norm_neg, norm_pow]
      calc ‖y‖ * ‖q‖ ^ 2 ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left
            (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg _)
        _ < 1 := by linarith
    have hyq2k : ‖y * q ^ (2 * k + 2)‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖y‖ * ‖q‖ ^ (2 * k + 2) ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left
            (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg _)
        _ < 1 := by linarith
    exact div_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hyq2)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hyq2k)
  have hG_ev : ∀ᶠ t in atTop, gF k q y t ≠ 0 :=
    hG_lim.eventually ((continuousAt_id.tendsto).eventually_ne hL_nz)
  obtain ⟨N, hN⟩ := hG_ev.exists_forall_of_atTop
  have hqpow0 : Tendsto (fun n : ℕ ↦ q ^ n) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
  have hc_lim : Tendsto (fun t : ℕ ↦
      -(y * (1 - q ^ (2 * (N + t + 1))) * (1 - q ^ (4 * k + 2 * (N + t) + 4)) *
        gF k q y (N + t + 2) / gF k q y (N + t))) atTop (nhds (-y)) := by
    have hq1 : Tendsto (fun t : ℕ ↦ 1 - q ^ (2 * (N + t + 1))) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub
        (hqpow0.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun _ hn ↦ by omega⟩))
    have hq2' : Tendsto (fun t : ℕ ↦ 1 - q ^ (4 * k + 2 * (N + t) + 4)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub
        (hqpow0.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun _ hn ↦ by omega⟩))
    have hG2 : Tendsto (fun t : ℕ ↦ gF k q y (N + t + 2)) atTop (nhds (gPhi k q y 0)) :=
      hG_lim.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun _ hn ↦ by omega⟩)
    have hG0 : Tendsto (fun t : ℕ ↦ gF k q y (N + t)) atTop (nhds (gPhi k q y 0)) :=
      hG_lim.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun _ hn ↦ by omega⟩)
    have hnum := (((tendsto_const_nhds (x := y)).mul hq1).mul hq2').mul hG2
    have hdiv := hnum.div hG0 hL_nz
    simp only [mul_one, mul_div_cancel_right₀ _ hL_nz] at hdiv
    exact hdiv.neg
  have hprod_lim : Tendsto (fun t : ℕ ↦ e12TailDen k q y (N + t) * gF k q y (N + t)) atTop
      (nhds (gF k q y 0 / (1 - -y))) := by
    refine tendsto_linear_contraction (by simpa [norm_neg] using hy) hc_lim fun t ↦ ?_
    have hinv := e12TailDen_inv hq0 hq hy (k := k) (N + t)
    have hGnz : gF k q y (N + t) ≠ 0 := hN (N + t) (by omega)
    rw [show N + (t + 1) = N + t + 1 by omega]
    field_simp [hGnz]
    linear_combination hinv
  have hG0_nz : gF k q y 0 ≠ 0 := by
    rw [gF_zero]
    refine qPochhammerInf_ne_zero_of_norm_lt_one hq2 ?_
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq2 (Nat.succ_ne_zero k)
  have h1y_nz : 1 - -y ≠ 0 := by
    intro h
    have heq : y = -1 := by linear_combination h
    rw [heq, norm_neg, norm_one] at hy
    linarith
  have hlim_nz : gF k q y 0 / (1 - -y) ≠ 0 := div_ne_zero hG0_nz h1y_nz
  have hev_prod : ∀ᶠ t in atTop, e12TailDen k q y (N + t) * gF k q y (N + t) ≠ 0 :=
    hprod_lim.eventually ((continuousAt_id.tendsto).eventually_ne hlim_nz)
  obtain ⟨M, hM⟩ := hev_prod.exists_forall_of_atTop
  rw [eventually_atTop]
  refine ⟨N + M, fun t ht ↦ ?_⟩
  exact left_ne_zero_of_mul (by
    simpa only [show N + (t - N) = t by omega] using hM (t - N) (by omega))

private lemma entry12_tendsto_of_eq_mul_nat_pow {b q : ℂ} (hq : ‖q‖ < 1) (k : ℕ)
    (ha : qPochhammerInf ((b * q ^ (2 * k + 1)) ^ 2 * q) (q ^ 4) ≠ 0)
    (hb : qPochhammerInf (b ^ 2 * q) (q ^ 4) ≠ 0)
    (hdens : ‖(b * q ^ (2 * k + 1)) * b‖ ≠ 1 ∨
      ∀ᶠ n in atTop, (entry12CF (b * q ^ (2 * k + 1)) b q).dens n ≠ 0) :
    Tendsto (entry12CF (b * q ^ (2 * k + 1)) b q).convs atTop
      (nhds ((qPochhammerInf ((b * q ^ (2 * k + 1)) ^ 2 * q ^ 3) (q ^ 4) *
          qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
        (qPochhammerInf ((b * q ^ (2 * k + 1)) ^ 2 * q) (q ^ 4) *
          qPochhammerInf (b ^ 2 * q) (q ^ 4)))) := by
  set a : ℂ := b * q ^ (2 * k + 1)
  by_cases hab_lt : ‖a * b‖ < 1
  · exact entry12_tendsto_of_norm_lt_one hq hab_lt ha hb
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hlhs_eq :
      (qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) * qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
        (qPochhammerInf (a ^ 2 * q) (q ^ 4) * qPochhammerInf (b ^ 2 * q) (q ^ 4)) =
      (entry12CF a b q).nums (k + 1) / (entry12CF a b q).dens (k + 1) := by
    obtain ⟨hn_eq, hd_eq⟩ := entry12_continuants_terminating hq k b
    have hinf_b3 : qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4) =
        qPochhammer (b ^ 2 * q ^ 3) (q ^ 4) k * qPochhammerInf (a ^ 2 * q) (q ^ 4) := by
      have hs := qPochhammerInf_eq_qPochhammer_mul hq4 (b ^ 2 * q ^ 3) k
      have harg : (b ^ 2 * q ^ 3) * (q ^ 4) ^ k = a ^ 2 * q := by dsimp [a]; ring
      rwa [harg] at hs
    have hinf_b1 : qPochhammerInf (b ^ 2 * q) (q ^ 4) =
        qPochhammer (b ^ 2 * q) (q ^ 4) (k + 1) * qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) := by
      have hs := qPochhammerInf_eq_qPochhammer_mul hq4 (b ^ 2 * q) (k + 1)
      have harg : (b ^ 2 * q) * (q ^ 4) ^ (k + 1) = a ^ 2 * q ^ 3 := by dsimp [a]; ring
      rwa [harg] at hs
    have hneg_k : qPochhammer (-(q ^ 2)) (q ^ 2) k ≠ 0 :=
      qPochhammer_neg_of_nz (fun j ↦ by
        intro h
        have hpow : (q ^ 2) ^ (j + 1) = -1 := by
          have hm : q ^ 2 * (q ^ 2) ^ j = (q ^ 2) ^ (j + 1) := by ring
          linear_combination h + hm
        have hlt : ‖(q ^ 2) ^ (j + 1)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq2 (Nat.succ_ne_zero j)
        rw [hpow, norm_neg, norm_one] at hlt
        linarith) k
    have hb1_k : qPochhammer (b ^ 2 * q) (q ^ 4) (k + 1) ≠ 0 := by
      intro h
      apply hb
      rw [hinf_b1, h, zero_mul]
    have ha3_nz : qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) ≠ 0 := by
      intro h
      apply hb
      rw [hinf_b1, h, mul_zero]
    rw [hn_eq, hd_eq, mul_div_mul_left _ _ hneg_k, hinf_b3, hinf_b1]
    field_simp [ha, ha3_nz, hb1_k]
  have hdens_k1 : (entry12CF a b q).dens (k + 1) ≠ 0 := by
    obtain ⟨_, hd_eq⟩ := entry12_continuants_terminating hq k b
    have hneg_k : qPochhammer (-(q ^ 2)) (q ^ 2) k ≠ 0 :=
      qPochhammer_neg_of_nz (fun j ↦ by
        intro h
        have hpow : (q ^ 2) ^ (j + 1) = -1 := by
          have hm : q ^ 2 * (q ^ 2) ^ j = (q ^ 2) ^ (j + 1) := by ring
          linear_combination h + hm
        have hlt : ‖(q ^ 2) ^ (j + 1)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq2 (Nat.succ_ne_zero j)
        rw [hpow, norm_neg, norm_one] at hlt
        linarith) k
    have hinf_b1 : qPochhammerInf (b ^ 2 * q) (q ^ 4) =
        qPochhammer (b ^ 2 * q) (q ^ 4) (k + 1) * qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) := by
      have hs := qPochhammerInf_eq_qPochhammer_mul hq4 (b ^ 2 * q) (k + 1)
      have harg : (b ^ 2 * q) * (q ^ 4) ^ (k + 1) = a ^ 2 * q ^ 3 := by dsimp [a]; ring
      rwa [harg] at hs
    have hb1_k : qPochhammer (b ^ 2 * q) (q ^ 4) (k + 1) ≠ 0 := by
      intro h
      apply hb
      rw [hinf_b1, h, zero_mul]
    rw [hd_eq]
    exact mul_ne_zero hneg_k hb1_k
  have hev_dens : ∀ᶠ n in atTop, (entry12CF a b q).dens n ≠ 0 := by
    rcases hdens with hne1 | hdens_ev
    · have hgt : 1 < ‖a * b‖ := lt_of_le_of_ne (le_of_not_gt hab_lt) hne1.symm
      have hq0 : q ≠ 0 := by
        intro hq0
        have ha0 : a = 0 := by dsimp [a]; rw [hq0, zero_pow (by omega), mul_zero]
        rw [ha0, zero_mul, norm_zero] at hgt
        linarith
      have hinv_lt : ‖(a * b)⁻¹‖ < 1 := by
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ hgt
      have hax_nz : a * b ≠ 0 := by
        intro h
        rw [h, norm_zero] at hgt
        linarith
      have htail_y := e12TailDen_eventually_ne_zero_of_norm_lt_one hq0 hq hinv_lt (k := k)
      have htail_x : ∀ᶠ t in atTop, e12TailDen k q (a * b) t ≠ 0 := by
        refine htail_y.mono fun t ht ↦ ?_
        rw [e12TailDen_palindrome hax_nz t]
        exact mul_ne_zero (pow_ne_zero t (neg_ne_zero.mpr hax_nz)) ht
      obtain ⟨T, hT⟩ := htail_x.exists_forall_of_atTop
      rw [eventually_atTop]
      refine ⟨k + 1 + T, fun n hn ↦ ?_⟩
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show k + 1 + T ≤ n by omega)
      rw [show n = k + 1 + (T + t) by omega, (entry12_tail_factorization k (T + t)).2]
      exact mul_ne_zero (hT (T + t) (by omega)) hdens_k1
    · exact hdens_ev
  rw [hlhs_eq]
  change Tendsto (fun n : ℕ ↦ (entry12CF a b q).convs n) atTop
    (nhds ((entry12CF a b q).nums (k + 1) / (entry12CF a b q).dens (k + 1)))
  rw [← tendsto_add_atTop_iff_nat (k + 1)]
  have hev_tail : ∀ᶠ t in atTop, (entry12CF a b q).convs (t + (k + 1)) =
      (entry12CF a b q).nums (k + 1) / (entry12CF a b q).dens (k + 1) := by
    obtain ⟨N, hN⟩ := hev_dens.exists_forall_of_atTop
    rw [eventually_atTop]
    refine ⟨N, fun t ht ↦ ?_⟩
    have hdt : (entry12CF a b q).dens (k + 1 + t) ≠ 0 := hN (k + 1 + t) (by omega)
    obtain ⟨hn_fac, hd_fac⟩ := entry12_tail_factorization (b := b) (q := q) k t
    have hdt_nz : e12TailDen k q (a * b) t ≠ 0 := by
      rw [hd_fac] at hdt
      exact left_ne_zero_of_mul hdt
    rw [add_comm t (k + 1), GenContFract.conv_eq_num_div_den, hn_fac, hd_fac]
    exact mul_div_mul_left _ _ hdt_nz
  exact tendsto_const_nhds.congr' (hev_tail.mono fun _ h ↦ h.symm)

/-- Convergence of `entry12CF a b q` in the terminating case `a = b * q ^ (2 * m + 1)`
(`m : ℤ`) when `‖q‖ < 1`, assuming nonzero denominator infinite products (and eventually
nonzero continuant denominators if `‖a * b‖ = 1`). -/
theorem entry12_tendsto_of_eq_mul_zpow {a b q : ℂ} (hq : ‖q‖ < 1) {m : ℤ}
    (hm : a = b * q ^ (2 * m + 1))
    (ha : qPochhammerInf (a ^ 2 * q) (q ^ 4) ≠ 0)
    (hb : qPochhammerInf (b ^ 2 * q) (q ^ 4) ≠ 0)
    (hdens : ‖a * b‖ ≠ 1 ∨ ∀ᶠ n in atTop, (entry12CF a b q).dens n ≠ 0) :
    Tendsto (entry12CF a b q).convs atTop
      (nhds ((qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) * qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
        (qPochhammerInf (a ^ 2 * q) (q ^ 4) * qPochhammerInf (b ^ 2 * q) (q ^ 4)))) := by
  rcases le_or_gt 0 m with hm0 | hm0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    have ha_nat : a = b * q ^ (2 * k + 1) := by simpa [← zpow_natCast] using hm
    subst ha_nat
    exact entry12_tendsto_of_eq_mul_nat_pow hq k ha hb hdens
  · rcases eq_or_ne q 0 with rfl | hq0
    · have hzpow : (0 : ℂ) ^ (2 * m + 1) = 0 := zero_zpow _ (by omega)
      have ha0 : a = 0 := by rw [hm, hzpow, mul_zero]
      exact entry12_tendsto_of_norm_lt_one hq (by rw [ha0, zero_mul, norm_zero]; norm_num) ha hb
    · let k : ℕ := (-m - 1).toNat
      have hk : (k : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
      have hb_nat : b = a * q ^ (2 * k + 1) := by
        have hexp : (2 * m + 1) + ((2 * k + 1 : ℕ) : ℤ) = 0 := by omega
        calc b = b * (q ^ (2 * m + 1) * q ^ ((2 * k + 1 : ℕ) : ℤ)) := by
              rw [← zpow_add₀ hq0, hexp, zpow_zero, mul_one]
          _ = a * q ^ (2 * k + 1) := by rw [hm, zpow_natCast]; ring
      have ha' : qPochhammerInf ((a * q ^ (2 * k + 1)) ^ 2 * q) (q ^ 4) ≠ 0 := by
        simpa only [← hb_nat] using hb
      have hdens' : ‖(a * q ^ (2 * k + 1)) * a‖ ≠ 1 ∨
          ∀ᶠ n in atTop, (entry12CF (a * q ^ (2 * k + 1)) a q).dens n ≠ 0 := by
        simpa only [← hb_nat, mul_comm b a, entry12CF_comm a b q] using hdens
      have hsym := entry12_tendsto_of_eq_mul_nat_pow (b := a) hq k ha' ha hdens'
      simpa only [← hb_nat, entry12CF_comm a b q,
        mul_comm (qPochhammerInf (b ^ 2 * q ^ 3) _),
        mul_comm (qPochhammerInf (b ^ 2 * q) _)] using hsym

/-- Convergence of `entry12CF a b q` whenever `‖q‖ < 1` and either `‖a * b‖ < 1` or
`a = b * q ^ (2 * m + 1)` for some `m : ℤ`, assuming nonzero denominator infinite products (and
eventually nonzero continuant denominators when `‖a * b‖ = 1`). -/
theorem entry12_tendsto {a b q : ℂ} (hq : ‖q‖ < 1)
    (hcond : ‖a * b‖ < 1 ∨ ∃ m : ℤ, a = b * q ^ (2 * m + 1))
    (ha : qPochhammerInf (a ^ 2 * q) (q ^ 4) ≠ 0)
    (hb : qPochhammerInf (b ^ 2 * q) (q ^ 4) ≠ 0)
    (hdens : ‖a * b‖ ≠ 1 ∨ ∀ᶠ n in atTop, (entry12CF a b q).dens n ≠ 0) :
    Tendsto (entry12CF a b q).convs atTop
      (nhds ((qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) * qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
        (qPochhammerInf (a ^ 2 * q) (q ^ 4) * qPochhammerInf (b ^ 2 * q) (q ^ 4)))) := by
  rcases hcond with hab | ⟨m, hm⟩
  · exact entry12_tendsto_of_norm_lt_one hq hab ha hb
  · exact entry12_tendsto_of_eq_mul_zpow hq hm ha hb hdens

/-- Non-vacuous witnesses for `entry12_tendsto` in both the `‖a * b‖ < 1` regime
`(1 / 2, 1 / 3, 1 / 4)` and the terminating `‖a * b‖ > 1` regime `(1, 2, 1 / 2)`. -/
theorem entry12_nonvacuous_witness :
    (Tendsto (entry12CF (1 / 2) (1 / 3) (1 / 4)).convs atTop
      (nhds ((qPochhammerInf ((1 / 2 : ℂ) ^ 2 * (1 / 4) ^ 3) ((1 / 4) ^ 4) *
          qPochhammerInf ((1 / 3 : ℂ) ^ 2 * (1 / 4) ^ 3) ((1 / 4) ^ 4)) /
        (qPochhammerInf ((1 / 2 : ℂ) ^ 2 * (1 / 4)) ((1 / 4) ^ 4) *
          qPochhammerInf ((1 / 3 : ℂ) ^ 2 * (1 / 4)) ((1 / 4) ^ 4))))) ∧
    (Tendsto (entry12CF 1 2 (1 / 2)).convs atTop
      (nhds ((qPochhammerInf ((1 : ℂ) ^ 2 * (1 / 2) ^ 3) ((1 / 2) ^ 4) *
          qPochhammerInf ((2 : ℂ) ^ 2 * (1 / 2) ^ 3) ((1 / 2) ^ 4)) /
        (qPochhammerInf ((1 : ℂ) ^ 2 * (1 / 2)) ((1 / 2) ^ 4) *
          qPochhammerInf ((2 : ℂ) ^ 2 * (1 / 2)) ((1 / 2) ^ 4))))) := by
  have hq4_1 : ‖((1 / 4 : ℂ) ^ 4)‖ < 1 := by norm_num
  have h1 : Tendsto (entry12CF (1 / 2) (1 / 3) (1 / 4)).convs atTop _ :=
    entry12_tendsto (a := 1 / 2) (b := 1 / 3) (q := 1 / 4) (by norm_num)
      (Or.inl (by norm_num))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq4_1 (by norm_num))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq4_1 (by norm_num))
      (Or.inl (by norm_num))
  have hq4_2 : ‖((1 / 2 : ℂ) ^ 4)‖ < 1 := by norm_num
  have hb2 : qPochhammerInf ((2 : ℂ) ^ 2 * (1 / 2)) ((1 / 2) ^ 4) ≠ 0 := by
    refine qPochhammerInf_ne_zero hq4_2 fun j ↦ ?_
    cases j with
    | zero => norm_num
    | succ s =>
      intro h
      have hnorm : ‖((2 : ℂ) ^ 2 * (1 / 2)) * ((1 / 2 : ℂ) ^ 4) ^ (s + 1)‖ = 1 := by
        rw [h, norm_one]
      have hlt : ‖((2 : ℂ) ^ 2 * (1 / 2)) * ((1 / 2 : ℂ) ^ 4) ^ (s + 1)‖ ≤ 2 * (1 / 16 : ℝ) := by
        rw [norm_mul, norm_pow]
        have hpow : ‖((1 / 2 : ℂ) ^ 4)‖ ^ (s + 1) ≤ (1 / 16 : ℝ) := by
          calc ‖((1 / 2 : ℂ) ^ 4)‖ ^ (s + 1)
              = (1 / 16 : ℝ) ^ (s + 1) := by norm_num
            _ ≤ (1 / 16 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ = 1 / 16 := pow_one _
        have h2 : ‖((2 : ℂ) ^ 2 * (1 / 2))‖ = 2 := by norm_num
        rw [h2]
        exact mul_le_mul_of_nonneg_left hpow (by norm_num)
      linarith
  have h2 : Tendsto (entry12CF 1 2 (1 / 2)).convs atTop _ :=
    entry12_tendsto (a := 1) (b := 2) (q := 1 / 2) (by norm_num)
      (Or.inr ⟨0, by norm_num⟩)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq4_2 (by norm_num))
      hb2
      (Or.inl (by norm_num))
  exact ⟨h1, h2⟩

end Papers.arxiv_2607_13600
