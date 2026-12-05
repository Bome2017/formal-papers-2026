/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "The logistic-normal integral
   and the moments of the logistic-normal distribution", arXiv:2607.07889 (v2),
   https://arxiv.org/abs/2607.07889. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2607_07889.AppellLerch
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Pole Lattice and Modular Transformation of the Appell--Lerch Sum

This module characterizes the pole lattice of $v \mapsto A_1(v + w, v; \tau)$ for
$\mathrm{Im}(\tau) > 0$ (Section 3, Eq. (11)), proves holomorphicity away from the poles and
residue cancellation at $v = -w$, establishes uniqueness of entire quasi-periodic functions with
vanishing zero-th Fourier mode, and proves the anchor-conditional modular transformation identity
relating $A_1(v + w, v; \tau)$, $A_1((v + w)/\tau, v/\tau; -1/\tau)$, and
`ModularForm.mordellIntegral` ($h(w; \tau)$ on `UpperHalfPlane`; Section 3, `\label{A1mod}`,
Eq. (13), Zwegers Proposition 1.5, used in Proposition 3.2 `\label{prop:gen}`, `\label{vgeneral}`,
Eq. (12)).

## Main declarations

- `Papers.arxiv_2607_07889.isAppellPole`: Pole lattice predicate
  $\exists k \in \mathbb{Z},\, e^{2\pi i (k\tau + v + w)} = 1$.
- `Papers.arxiv_2607_07889.isAppellPole_inv_tau_iff`: Modular invariance of the pole lattice
  under $(w, \tau, v) \mapsto (w/\tau, -1/\tau, v/\tau)$.
- `Papers.arxiv_2607_07889.isClosed_isAppellPole`: Closedness of the pole lattice for
  $\mathrm{Im}(\tau) > 0$.
- `Papers.arxiv_2607_07889.differentiableAt_appellLerchA1_shift`: Complex differentiability of
  $v \mapsto A_1(v + w, v; \tau)$ away from the pole lattice.
- `Papers.arxiv_2607_07889.entire_quasi_periodic_eq_zero`: Vanishing of entire functions
  satisfying $g(v + 1) = g(v)$, $g(v + \tau) = -e^{-2\pi i v} g(v)$, and
  $\int_0^1 g(t)\,dt = 0$.
- `Papers.arxiv_2607_07889.appellLerch_mordell_identity_of_anchor`: Zwegers's modular
  transformation identity (`\label{A1mod}`, Eq. (13)) with `ModularForm.mordellIntegral`,
  propagated from a non-pole anchor $v_0$ with $\vartheta_1(v_0\pi; \tau) \ne 0$.

## Source correspondence

- `paperR1.tex` (`arXiv:2607.07889v2`), Section 3 (Eq. (11),
  lines 318–326; Proposition 3.2 `\label{prop:gen}`, `\label{vgeneral}`, Eq. (12), lines 340–350;
  `\label{A1mod}`, Eq. (13), lines 356–360; `\label{g2hp}`, Eq. (14), lines 364–366).

## Source notes

- Section 3, `\label{A1mod}` (Eq. (13), `paperR1.tex`, lines 356–360) prints
  $-\frac{i}{2}\vartheta_1(v\pi; \tau) h(u - v; \tau)$ on the right-hand side; under the paper's
  Whittaker--Watson $\vartheta_1(v\pi; \tau)$ convention used in `\label{vgeneral}` (Eq. (12),
  lines 342–348) and `\label{g2hp}` (Eq. (14), lines 364–366), the consistent sign is
  $+\frac{i}{2}\vartheta_1(v\pi; \tau) h(u - v; \tau)$ (`README.md`, `## Formalization Notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_07889

open MeasureTheory ProbabilityTheory Real Complex Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### Pole Lattice and Modular Transformation of $A_1(v + w, v; \tau)$ -/

private lemma norm_cexp_appell_den (u τ : ℂ) (k : ℤ) :
    ‖Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u)‖ =
      Real.exp (-2 * Real.pi * ((k : ℝ) * τ.im + u.im)) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]; ring

private lemma appell_den_bounds {u τ : ℂ} {U : ℝ} (hu : |u.im| ≤ U) {k : ℤ}
    (hk : 1 ≤ 2 * Real.pi * (|(k : ℝ)| * τ.im - U)) :
    ‖Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u) /
        (1 - Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u))‖ ≤ 2 ∧
      (1 - Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u)) ≠ 0 ∧
      (0 ≤ k → 1 / 2 ≤ ‖1 - Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u)‖) ∧
      (k ≤ 0 → (1 / 2) * ‖Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u)‖ ≤
        ‖1 - Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u)‖) := by
  have hU0 : 0 ≤ U := le_trans (abs_nonneg _) hu
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp1_le : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact h2_le_exp1)
  rcases le_total 0 k with hk0 | hk0
  · have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (by exact_mod_cast hk0)
    have hu_lower : -U ≤ u.im := (abs_le.mp hu).1
    have hden_exp : 1 ≤ 2 * Real.pi * ((k : ℝ) * τ.im + u.im) := by
      have : |(k : ℝ)| * τ.im - U ≤ (k : ℝ) * τ.im + u.im := by rw [hk_abs]; linarith
      nlinarith [Real.pi_pos]
    have hw_le : ‖Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u)‖ ≤ 1 / 2 := by
      rw [norm_cexp_appell_den]; exact (Real.exp_le_exp.mpr (by linarith)).trans hexp1_le
    have hden_ge :
        1 / 2 ≤ ‖1 - Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ)
        (Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u))
      rw [norm_one] at htri; linarith
    refine ⟨?_, fun h0 ↦ by rw [h0, norm_zero] at hden_ge; linarith,
      fun _ ↦ hden_ge, fun hk_le ↦ ?_⟩
    · rw [norm_div]
      exact (div_le_div₀ (by positivity) hw_le (by positivity) hden_ge).trans (by norm_num)
    · have : k = 0 := le_antisymm hk_le hk0
      subst this; simp at hk; nlinarith [Real.pi_pos]
  · have hk_abs : |(k : ℝ)| = -(k : ℝ) := abs_of_nonpos (by exact_mod_cast hk0)
    have hu_upper : u.im ≤ U := (abs_le.mp hu).2
    have hden_exp : 1 ≤ -2 * Real.pi * ((k : ℝ) * τ.im + u.im) := by
      have : |(k : ℝ)| * τ.im - U ≤ -((k : ℝ) * τ.im + u.im) := by rw [hk_abs]; linarith
      nlinarith [Real.pi_pos]
    have hw_ge : 2 ≤ ‖Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u)‖ := by
      rw [norm_cexp_appell_den]; exact h2_le_exp1.trans (Real.exp_le_exp.mpr (by linarith))
    have hden_ge :
        (1 / 2) * ‖Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u)‖ ≤
          ‖1 - Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u)‖ := by
      have htri := norm_sub_norm_le
        (Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u)) (1 : ℂ)
      rw [norm_one, norm_sub_rev] at htri; linarith
    have hw_pos : 0 < ‖Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u)‖ := by
      linarith
    refine ⟨?_, fun h0 ↦ by rw [h0, norm_zero] at hden_ge; linarith,
      fun hk_ge ↦ ?_, fun _ ↦ hden_ge⟩
    · rw [norm_div]
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge).trans ?_
      rw [mul_comm (1 / 2 : ℝ), div_mul_eq_div_div, div_self hw_pos.ne']; norm_num
    · have : k = 0 := le_antisymm hk0 hk_ge
      subst this; simp at hk; nlinarith [Real.pi_pos]

private lemma norm_appellLerchA1Term_le {u v τ : ℂ} (hτ : 0 < τ.im) {U S : ℝ}
    (hu : |u.im| ≤ U) (hv : |v.im| ≤ S) {k : ℤ}
    (hk : 1 ≤ 2 * Real.pi * (|(k : ℝ)| * τ.im - U)) :
    ‖appellLerchA1Term u v τ k‖ ≤
      2 * Real.exp (2 * Real.pi * U) *
        Real.exp (-Real.pi * (τ.im * |(k : ℝ)| ^ 2 - 2 * (τ.im + S) * |(k : ℝ)|)) := by
  have hU0 : 0 ≤ U := le_trans (abs_nonneg _) hu
  obtain ⟨_, _, hpos_d, hneg_d⟩ := appell_den_bounds hu hk
  have hsign : ‖(-1 : ℂ) ^ k‖ = 1 := by rw [norm_zpow, norm_neg, norm_one, one_zpow]
  have hnum_norm :
      ‖Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) +
        2 * Real.pi * I * (k : ℂ) * v)‖ =
      Real.exp (-Real.pi * τ.im * ((k : ℝ) ^ 2 + (k : ℝ)) - 2 * Real.pi * (k : ℝ) * v.im) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, sq]; ring
  unfold appellLerchA1Term; rw [norm_mul, hsign, one_mul, norm_div, hnum_norm]
  rcases le_total 0 k with hk0 | hk0
  · have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (by exact_mod_cast hk0)
    have hv_lower : -S ≤ v.im := (abs_le.mp hv).1
    have hnum_le :
        Real.exp (-Real.pi * τ.im * ((k : ℝ) ^ 2 + (k : ℝ)) - 2 * Real.pi * (k : ℝ) * v.im) ≤
          Real.exp (-Real.pi * (τ.im * |(k : ℝ)| ^ 2 - 2 * (τ.im + S) * |(k : ℝ)|)) := by
      apply Real.exp_le_exp.mpr; rw [hk_abs]
      have hk_r : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      have h1 : -((k : ℝ) * v.im) ≤ (k : ℝ) * S := by nlinarith
      have h2 : 0 ≤ Real.pi * τ.im * (k : ℝ) := by positivity
      nlinarith [Real.pi_pos]
    calc _ ≤ Real.exp (-Real.pi * (τ.im * |(k : ℝ)| ^ 2 - 2 * (τ.im + S) * |(k : ℝ)|)) / (1 / 2) :=
          div_le_div₀ (Real.exp_pos _).le hnum_le (by positivity) (hpos_d hk0)
      _ = 2 * 1 * Real.exp (-Real.pi * (τ.im * |(k : ℝ)| ^ 2 - 2 * (τ.im + S) * |(k : ℝ)|)) := by
          ring
      _ ≤ _ := by gcongr; exact Real.one_le_exp (by positivity)
  · have hk_abs : |(k : ℝ)| = -(k : ℝ) := abs_of_nonpos (by exact_mod_cast hk0)
    have hv_upper : v.im ≤ S := (abs_le.mp hv).2
    have hden_ge := hneg_d hk0
    have hw_pos : 0 < ‖Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u)‖ := by
      rw [norm_cexp_appell_den]; positivity
    have hdiv_eq :
        Real.exp (-Real.pi * τ.im * ((k : ℝ) ^ 2 + (k : ℝ)) - 2 * Real.pi * (k : ℝ) * v.im) /
          ((1 / 2) * Real.exp (-2 * Real.pi * ((k : ℝ) * τ.im + u.im))) =
        (2 * Real.exp (2 * Real.pi * u.im)) *
          Real.exp (-Real.pi * τ.im * ((k : ℝ) ^ 2 - (k : ℝ)) - 2 * Real.pi * (k : ℝ) * v.im) := by
      rw [div_eq_iff (by positivity)]
      calc Real.exp (-Real.pi * τ.im * ((k : ℝ) ^ 2 + (k : ℝ)) - 2 * Real.pi * (k : ℝ) * v.im)
          = Real.exp ((2 * Real.pi * u.im) +
              (-Real.pi * τ.im * ((k : ℝ) ^ 2 - (k : ℝ)) - 2 * Real.pi * (k : ℝ) * v.im) +
              (-2 * Real.pi * ((k : ℝ) * τ.im + u.im))) := by congr 1; ring
        _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
    calc _ ≤ Real.exp (-Real.pi * τ.im * ((k : ℝ) ^ 2 + (k : ℝ)) - 2 * Real.pi * (k : ℝ) * v.im) /
            ((1 / 2) * ‖Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u)‖) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden_ge
      _ = (2 * Real.exp (2 * Real.pi * u.im)) *
          Real.exp (-Real.pi * τ.im * ((k : ℝ) ^ 2 - (k : ℝ)) - 2 * Real.pi * (k : ℝ) * v.im) := by
          rw [norm_cexp_appell_den, hdiv_eq]
      _ ≤ _ := by
          have hu_le : u.im ≤ U := (abs_le.mp hu).2
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) (by positivity))
            (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
          rw [hk_abs]
          have hk_r : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
          have h1 : -((k : ℝ) * v.im) ≤ -(k : ℝ) * S := by nlinarith
          have h2 : 0 ≤ Real.pi * τ.im * (-(k : ℝ)) := by
            have : 0 ≤ -(k : ℝ) := by linarith
            positivity
          nlinarith [Real.pi_pos]

/-- Pole predicate for $v \mapsto A_1(v + w, v; \tau)$: there exists $k \in \mathbb{Z}$ such
that $e^{2\pi i (k\tau + v + w)} = 1$, i.e., $v \in -w + \mathbb{Z} + \mathbb{Z}\tau$
(Section 3, Eq. (11), `paperR1.tex`, lines 318–326; `arXiv:2607.07889v2`). -/
def isAppellPole (w τ v : ℂ) : Prop :=
  ∃ k : ℤ, Complex.exp (2 * Real.pi * I * ((k : ℂ) * τ + (v + w))) = 1

private lemma isAppellPole_iff_exists_int (w τ v : ℂ) :
    isAppellPole w τ v ↔ ∃ k m : ℤ, v = -w + (m : ℂ) - (k : ℂ) * τ := by
  have h2pi0 : 2 * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  unfold isAppellPole; constructor
  · rintro ⟨k, hk⟩; obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hk; refine ⟨k, m, ?_⟩
    have h1 : (k : ℂ) * τ + (v + w) = (m : ℂ) := mul_left_cancel₀ h2pi0 (by
      calc 2 * (Real.pi : ℂ) * I * ((k : ℂ) * τ + (v + w)) = (m : ℂ) * (2 * Real.pi * I) := hm
        _ = 2 * (Real.pi : ℂ) * I * (m : ℂ) := by ring)
    linear_combination h1
  · rintro ⟨k, m, hv⟩; exact ⟨k, Complex.exp_eq_one_iff.mpr ⟨m, by rw [hv]; ring⟩⟩

/-- Modular invariance of the Appell--Lerch pole lattice under
$(w, \tau, v) \mapsto (w/\tau, -1/\tau, v/\tau)$ for $\tau \ne 0$
(supporting `\label{A1mod}`, Eq. (13), `paperR1.tex`, lines 356–360; `arXiv:2607.07889v2`). -/
theorem isAppellPole_inv_tau_iff {w τ v : ℂ} (hτ : τ ≠ 0) :
    isAppellPole (w / τ) (-1 / τ) (v / τ) ↔ isAppellPole w τ v := by
  rw [isAppellPole_iff_exists_int, isAppellPole_iff_exists_int]; constructor
  · rintro ⟨k, m, hv⟩; refine ⟨-m, k, ?_⟩
    have hmul := congrArg (fun x ↦ x * τ) hv; rw [div_mul_cancel₀ _ hτ] at hmul; push_cast
    calc v = (-(w / τ) + (m : ℂ) - (k : ℂ) * (-1 / τ)) * τ := hmul
      _ = -(w / τ * τ) + (m : ℂ) * τ + (k : ℂ) * (1 / τ * τ) := by ring
      _ = -w + (k : ℂ) - -(m : ℂ) * τ := by
          rw [div_mul_cancel₀ w hτ, one_div_mul_cancel hτ]; ring
  · rintro ⟨k, m, hv⟩; refine ⟨m, -k, ?_⟩; rw [hv]; push_cast
    calc (-w + (m : ℂ) - (k : ℂ) * τ) / τ =
          -(w / τ) + -(k : ℂ) * (τ / τ) - (m : ℂ) * (-1 / τ) := by ring
      _ = -(w / τ) + -(k : ℂ) - (m : ℂ) * (-1 / τ) := by rw [div_self hτ, mul_one]

private lemma isAppellPole_add_int_sub_int_mul (w τ v : ℂ) (m n : ℤ) :
    isAppellPole w τ (v + (m : ℂ) - (n : ℂ) * τ) ↔ isAppellPole w τ v := by
  rw [isAppellPole_iff_exists_int, isAppellPole_iff_exists_int]
  exact ⟨fun ⟨k, r, hv⟩ ↦ ⟨k - n, r - m, by push_cast; linear_combination hv⟩,
    fun ⟨k, r, hv⟩ ↦ ⟨k + n, r + m, by push_cast; linear_combination hv⟩⟩

/-- The pole lattice $\{v \in \mathbb{C} \mid \mathrm{isAppellPole}\; w\; \tau\; v\}$ is closed
whenever $\mathrm{Im}(\tau) > 0$ (Section 3, Eq. (11), `paperR1.tex`, lines 318–326;
`arXiv:2607.07889v2`). -/
theorem isClosed_isAppellPole {w τ : ℂ} (hτ : 0 < τ.im) :
    IsClosed {v : ℂ | isAppellPole w τ v} := by
  refine isSeqClosed_iff_isClosed.mp fun u v₀ hu hlim ↦ ?_
  choose k m hkm using fun n ↦ (isAppellPole_iff_exists_int w τ (u n)).mp (hu n)
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto u hlim).subset_ball 0
  let K : ℕ := Nat.ceil ((B + ‖w‖) / τ.im) + 1
  have hk_bound : ∀ n : ℕ, (k n).natAbs ≤ K := by
    intro n
    have hun : ‖u n‖ < B := by simpa [dist_zero_right] using hB (mem_range_self n)
    have him := congrArg Complex.im (hkm n)
    simp only [Complex.sub_im, Complex.add_im, Complex.neg_im, Complex.intCast_im,
      Complex.mul_im, Complex.intCast_re, zero_mul] at him
    have habs_k : |(k n : ℝ)| * τ.im ≤ B + ‖w‖ := by
      have h1 : |(u n).im| ≤ ‖u n‖ := Complex.abs_im_le_norm (u n)
      have h2 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
      have h3 : |(k n : ℝ)| * τ.im = |w.im + (u n).im| := by
        have : (k n : ℝ) * τ.im = -(w.im + (u n).im) := by linarith
        rw [← abs_of_pos hτ, ← abs_mul, this, abs_neg]
      linarith [abs_add_le w.im (u n).im]
    have h1 : ((k n).natAbs : ℝ) ≤ (B + ‖w‖) / τ.im := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact (le_div_iff₀ hτ).mpr habs_k
    have h2 : (B + ‖w‖) / τ.im ≤ (Nat.ceil ((B + ‖w‖) / τ.im) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil ((B + ‖w‖) / τ.im) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil ((B + ‖w‖) / τ.im) ≤ K)
    exact Nat.cast_le.mp (h1.trans (h2.trans h3))
  let M : ℕ := Nat.ceil (B + ‖w‖ + (K : ℝ) * ‖τ‖) + 1
  have hm_bound : ∀ n : ℕ, (m n).natAbs ≤ M := by
    intro n
    have hun : ‖u n‖ < B := by simpa [dist_zero_right] using hB (mem_range_self n)
    have hmeq : ((m n : ℤ) : ℂ) = u n + w + ((k n : ℤ) : ℂ) * τ := by linear_combination -(hkm n)
    have hk_r : ‖((k n : ℤ) : ℂ)‖ ≤ (K : ℝ) := by
      rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
      exact Nat.cast_le.mpr (hk_bound n)
    have h1 : ((m n).natAbs : ℝ) ≤ B + ‖w‖ + (K : ℝ) * ‖τ‖ := by
      calc ((m n).natAbs : ℝ) = ‖((m n : ℤ) : ℂ)‖ := by
            rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
        _ = ‖u n + w + ((k n : ℤ) : ℂ) * τ‖ := congrArg norm hmeq
        _ ≤ ‖u n + w‖ + ‖((k n : ℤ) : ℂ) * τ‖ := norm_add_le _ _
        _ ≤ ‖u n‖ + ‖w‖ + ‖((k n : ℤ) : ℂ)‖ * ‖τ‖ := by
            rw [norm_mul]; gcongr; exact norm_add_le _ _
        _ ≤ B + ‖w‖ + (K : ℝ) * ‖τ‖ := by gcongr
    have h2 : B + ‖w‖ + (K : ℝ) * ‖τ‖ ≤ (Nat.ceil (B + ‖w‖ + (K : ℝ) * ‖τ‖) : ℝ) :=
      Nat.le_ceil _
    have h3 : (Nat.ceil (B + ‖w‖ + (K : ℝ) * ‖τ‖) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (B + ‖w‖ + (K : ℝ) * ‖τ‖) ≤ M)
    exact Nat.cast_le.mp (h1.trans (h2.trans h3))
  let S : Finset (ℤ × ℤ) := Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  let f : ℕ → S := fun n ↦ ⟨(k n, m n), by
    simp only [S, Finset.mem_product, Finset.mem_Icc]
    have hk1 := hk_bound n; have hm1 := hm_bound n; omega⟩
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  have hfreq : ∃ᶠ n in atTop, (k n, m n) = y.1 :=
    (Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hy)).mono
      fun n hn ↦ congrArg Subtype.val hn
  have hv₀ : v₀ = -w + (y.1.2 : ℂ) - (y.1.1 : ℂ) * τ :=
    tendsto_nhds_unique_of_frequently_eq hlim tendsto_const_nhds
      (hfreq.mono fun n hn ↦ by rw [hkm n, (Prod.mk.inj hn).1, (Prod.mk.inj hn).2])
  exact (isAppellPole_iff_exists_int w τ v₀).mpr ⟨y.1.1, y.1.2, hv₀⟩

private lemma exists_ball_punctured_not_isAppellPole {w τ : ℂ} (hτ : 0 < τ.im) (v₀ : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ v ∈ Metric.ball v₀ r \ {v₀}, ¬ isAppellPole w τ v := by
  by_cases hp0 : isAppellPole w τ v₀
  · refine ⟨min (1 / 2) (τ.im / 2), by positivity, fun v hv hp ↦ ?_⟩
    rw [Set.mem_sdiff, Metric.mem_ball, dist_eq_norm, Set.mem_singleton_iff] at hv
    obtain ⟨hball, hv_ne⟩ := hv
    have hv_lt_half : ‖v - v₀‖ < 1 / 2 := lt_of_lt_of_le hball (min_le_left _ _)
    have hv_lt_tau : ‖v - v₀‖ < τ.im / 2 := lt_of_lt_of_le hball (min_le_right _ _)
    rw [isAppellPole_iff_exists_int] at hp hp0
    obtain ⟨k, m, hvm⟩ := hp; obtain ⟨k₀, m₀, hv₀⟩ := hp0
    have hdiff : v - v₀ = ((m - m₀ : ℤ) : ℂ) - ((k - k₀ : ℤ) : ℂ) * τ := by
      push_cast; linear_combination hvm - hv₀
    have him := congrArg Complex.im hdiff
    simp only [Complex.sub_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
      zero_mul, zero_sub] at him
    have hk_eq : k = k₀ := by
      by_contra hkne
      have h1 : (1 : ℝ) ≤ |((k - k₀ : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hkne)
      have habs_im : |(v - v₀).im| ≤ ‖v - v₀‖ := Complex.abs_im_le_norm (v - v₀)
      have him_abs : |(v - v₀).im| = |((k - k₀ : ℤ) : ℝ)| * τ.im := by
        rw [Complex.sub_im, him, add_zero, abs_neg, abs_mul, abs_of_pos hτ]
      nlinarith
    subst hk_eq; simp only [sub_self, Int.cast_zero, zero_mul, sub_zero] at hdiff
    have hm_eq : m = m₀ := by
      by_contra hmne
      have h1 : (1 : ℝ) ≤ |((m - m₀ : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmne)
      have hnorm_m : ‖v - v₀‖ = |((m - m₀ : ℤ) : ℝ)| := by rw [hdiff, Complex.norm_intCast]
      linarith
    subst hm_eq; simp only [sub_self, Int.cast_zero] at hdiff; exact hv_ne (sub_eq_zero.mp hdiff)
  · obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp (isClosed_isAppellPole hτ).isOpen_compl v₀ hp0
    exact ⟨r, hr0, fun v hv ↦ hr hv.1⟩

private lemma exists_tendsto_of_tendsto_sub_mul {f : ℂ → ℂ} {c : ℂ}
    (hd : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ f z)
    (hlim : Tendsto (fun z ↦ (z - c) * f z) (𝓝[≠] c) (𝓝 0)) :
    ∃ L : ℂ, Tendsto f (𝓝[≠] c) (𝓝 L) := by
  let g : ℂ → ℂ := fun z ↦ if z = c then 0 else (z - c) * f z
  have hg_diff : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ g z := by
    filter_upwards [hd, self_mem_nhdsWithin] with z hz hzc
    have heq : g =ᶠ[𝓝 z] fun w ↦ (w - c) * f w := by
      filter_upwards [isOpen_ne.mem_nhds hzc] with w hwc
      simp only [g, ite_eq_right_iff.mpr (fun h ↦ False.elim (hwc h))]
    exact ((differentiableAt_id.sub (differentiableAt_const c)).mul hz).congr_of_eventuallyEq heq
  have hg_cont : ContinuousAt g c := by
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    refine ⟨δ, hδ0, fun {z} hz ↦ ?_⟩
    by_cases hzc : z = c
    · subst hzc; simp [g, hε]
    · simp only [g, ite_eq_right_iff.mpr (fun h ↦ False.elim (hzc h))]
      exact hδ hzc hz
  have hp := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hg_diff hg_cont
  obtain ⟨r, hr0, hr⟩ := Metric.nhds_basis_ball.eventually_iff.mp hp.eventually_analyticAt
  have hdslope : DifferentiableOn ℂ (dslope g c) (Metric.ball c r) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds c hr0)).mpr
      fun z hz ↦ (hr hz).differentiableAt.differentiableWithinAt
  have hdslope_cont : ContinuousAt (dslope g c) c :=
    (hdslope.differentiableAt (Metric.ball_mem_nhds c hr0)).continuousAt
  refine ⟨dslope g c c, (hdslope_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hzc
  have hzc' : z ≠ c := hzc
  rw [dslope_of_ne _ hzc', slope_def_field]
  simp only [g, ↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ False.elim (hzc' h)), sub_zero]
  exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hzc')

private lemma differentiableAt_tsum_appellLerchA1Term_shift
    {w τ v₀ : ℂ} (hτ : 0 < τ.im) (P : ℤ → Prop) [DecidablePred P]
    (hno_pole : ∀ k : ℤ, P k →
      Complex.exp (2 * Real.pi * I * ((k : ℂ) * τ + (v₀ + w))) ≠ 1) :
    DifferentiableAt ℂ
      (fun v : ℂ ↦ ∑' k : ℤ, if P k then appellLerchA1Term (v + w) v τ k else 0) v₀ := by
  let U₀ : ℝ := |v₀.im + w.im| + 1
  let K : ℕ := Nat.ceil ((U₀ + 1) / τ.im) + 1
  have hK_tail : ∀ k : ℤ, K < k.natAbs → ∀ v ∈ Metric.closedBall v₀ (1 / 2),
      Complex.exp (2 * Real.pi * I * ((k : ℂ) * τ + (v + w))) ≠ 1 := by
    intro k hk v hv h1; rw [Metric.mem_closedBall, dist_eq_norm] at hv
    have hv_im : |(v + w).im| ≤ U₀ := by
      have h1' : |(v - v₀).im| ≤ 1 / 2 := le_trans (Complex.abs_im_le_norm (v - v₀)) hv
      have h2' : (v + w).im = (v - v₀).im + (v₀.im + w.im) := by simp; ring
      rw [h2']; dsimp only [U₀]; linarith [abs_add_le (v - v₀).im (v₀.im + w.im)]
    have hK_le : (U₀ + 1) / τ.im ≤ (K : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil ((U₀ + 1) / τ.im) ≤ K))
    have hk_abs : (K : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact Nat.cast_le.mpr hk.le
    have hge1 : 1 ≤ |(k : ℝ)| * τ.im - U₀ := by
      have : U₀ + 1 ≤ (K : ℝ) * τ.im := (div_le_iff₀ hτ).mp hK_le
      have : (K : ℝ) * τ.im ≤ |(k : ℝ)| * τ.im := mul_le_mul_of_nonneg_right hk_abs hτ.le
      linarith
    have hnorm_ne : ‖Complex.exp (2 * Real.pi * I * ((k : ℂ) * τ + (v + w)))‖ ≠ 1 := by
      have heq : Complex.exp (2 * Real.pi * I * ((k : ℂ) * τ + (v + w))) =
          Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (v + w)) := by
        congr 1; ring
      rw [heq, norm_cexp_appell_den]
      rcases le_total 0 k with hk0 | hk0
      · have hka : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (by exact_mod_cast hk0)
        have hu_l : -U₀ ≤ (v + w).im := (abs_le.mp hv_im).1
        have hneg : -2 * Real.pi * ((k : ℝ) * τ.im + (v + w).im) < 0 := by
          have : 1 ≤ (k : ℝ) * τ.im + (v + w).im := by rw [hka] at hge1; linarith
          nlinarith [Real.pi_pos]
        exact (Real.exp_lt_one_iff.mpr hneg).ne
      · have hka : |(k : ℝ)| = -(k : ℝ) := abs_of_nonpos (by exact_mod_cast hk0)
        have hu_u : (v + w).im ≤ U₀ := (abs_le.mp hv_im).2
        have hpos : 0 < -2 * Real.pi * ((k : ℝ) * τ.im + (v + w).im) := by
          have : 1 ≤ -((k : ℝ) * τ.im + (v + w).im) := by rw [hka] at hge1; linarith
          nlinarith [Real.pi_pos]
        exact (Real.one_lt_exp_iff.mpr hpos).ne'
    rw [h1, norm_one] at hnorm_ne; exact hnorm_ne rfl
  let S_fin : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hS_ne : S_fin.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hhead_open : ∀ k ∈ S_fin, ∃ r_k : ℝ, 0 < r_k ∧
      ∀ v ∈ Metric.ball v₀ r_k, P k →
        Complex.exp (2 * Real.pi * I * ((k : ℂ) * τ + (v + w))) ≠ 1 := by
    intro k _
    by_cases hPk : P k
    · obtain ⟨rk, hrk0, hrk⟩ := Metric.isOpen_iff.mp
        (isOpen_ne.preimage (by fun_prop : Continuous fun v : ℂ ↦
          Complex.exp (2 * Real.pi * I * ((k : ℂ) * τ + (v + w))))) v₀ (hno_pole k hPk)
      exact ⟨rk, hrk0, fun v hv _ ↦ hrk hv⟩
    · exact ⟨1, zero_lt_one, fun _ _ h ↦ False.elim (hPk h)⟩
  choose rk hrk0 hrk using hhead_open
  let r : ℝ :=
    min (1 / 4) ((S_fin.inf' hS_ne fun k ↦ if hk : k ∈ S_fin then rk k hk else 1) / 2)
  have hr0 : 0 < r := by
    refine lt_min (by norm_num) (div_pos ((Finset.lt_inf'_iff hS_ne).mpr fun k hk ↦ ?_) two_pos)
    simp only [hk, ↓reduceDIte]; exact hrk0 k hk
  have hno_pole_ball : ∀ k : ℤ, P k → ∀ v ∈ Metric.closedBall v₀ r,
      Complex.exp (2 * Real.pi * I * ((k : ℂ) * τ + (v + w))) ≠ 1 := by
    intro k hPk v hv
    by_cases hkS : k ∈ S_fin
    · have hv_lt : dist v v₀ < rk k hkS := by
        have h1 : dist v v₀ ≤ r := Metric.mem_closedBall.mp hv
        have h2 : r ≤ rk k hkS / 2 := (min_le_right _ _).trans
          (div_le_div_of_nonneg_right
            ((Finset.inf'_le _ hkS).trans_eq (by simp [hkS])) (by norm_num))
        linarith [hrk0 k hkS]
      exact hrk k hkS v hv_lt hPk
    · refine hK_tail k (by simp only [S_fin, Finset.mem_Icc] at hkS; omega) v
        (Metric.closedBall_subset_closedBall (le_trans (min_le_left _ _) (by norm_num)) hv)
  let U : ℝ := |v₀.im + w.im| + r
  let S : ℝ := |v₀.im| + r
  have him_bound : ∀ v ∈ Metric.closedBall v₀ r, |(v + w).im| ≤ U ∧ |v.im| ≤ S := by
    intro v hv; rw [Metric.mem_closedBall, dist_eq_norm] at hv
    have hv_im : |v.im - v₀.im| ≤ r := le_trans (Complex.abs_im_le_norm (v - v₀)) hv
    refine ⟨?_, ?_⟩
    · have : (v + w).im = (v.im - v₀.im) + (v₀.im + w.im) := by simp; ring
      rw [this]; exact (abs_add_le _ _).trans (by linarith [abs_nonneg (v₀.im + w.im)])
    · have : v.im = (v.im - v₀.im) + v₀.im := by ring
      rw [this]; exact (abs_add_le _ _).trans (by linarith [abs_nonneg v₀.im])
  let g : ℤ → ℂ → ℂ := fun k v ↦ if P k then appellLerchA1Term (v + w) v τ k else 0
  let g' : ℤ → ℂ → ℂ := fun k v ↦ if P k then
    (-1 : ℂ) ^ k * (2 * Real.pi * I *
      (Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) + 2 * Real.pi * I * (k : ℂ) * v) /
        (1 - Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (v + w)))) *
      ((k : ℂ) + Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (v + w)) /
        (1 - Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (v + w)))))
    else 0
  have hg_deriv : ∀ k : ℤ, ∀ v ∈ Metric.closedBall v₀ r, HasDerivAt (g k) (g' k v) v := by
    intro k v hv
    by_cases hPk : P k
    · simp only [g, g', hPk, ↓reduceIte]
      have hden0 :
          1 - Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (v + w)) ≠ 0 := by
        intro h0; apply hno_pole_ball k hPk v hv
        convert (sub_eq_zero.mp h0).symm using 2; ring
      have hnum_d : HasDerivAt
          (fun x : ℂ ↦ Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) +
            2 * Real.pi * I * (k : ℂ) * x))
          (Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) +
            2 * Real.pi * I * (k : ℂ) * v) * (2 * Real.pi * I * (k : ℂ))) v := by
        simpa using (((hasDerivAt_id v).const_mul (2 * Real.pi * I * (k : ℂ))).const_add
          (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)))).cexp
      have hden_d : HasDerivAt
          (fun x : ℂ ↦
            1 - Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (x + w)))
          (-Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (v + w)) *
            (2 * Real.pi * I)) v := by
        have h1 : HasDerivAt
            (fun x : ℂ ↦ 2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (x + w))
            (2 * Real.pi * I) v := by
          simpa using (((hasDerivAt_id v).add_const w).const_mul (2 * Real.pi * I)).const_add
            (2 * Real.pi * I * (k : ℂ) * τ)
        simpa using (h1.cexp).const_sub 1
      refine ((hnum_d.div hden_d hden0).const_mul ((-1 : ℂ) ^ k)).congr_deriv ?_
      set N :=
        Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) + 2 * Real.pi * I * (k : ℂ) * v)
      set Z := Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (v + w))
      field_simp [hden0]; ring
    · simp only [g, g', hPk, ↓reduceIte, hasDerivAt_const]
  let K₁ : ℕ := Nat.ceil ((U + 1) / τ.im) + 1
  have hU0 : 0 ≤ U := by dsimp only [U]; positivity
  have hS0 : 0 ≤ S := by dsimp only [S]; positivity
  have htail_bound : ∀ k : ℤ, K₁ < k.natAbs → ∀ v ∈ Metric.closedBall v₀ r,
      ‖g' k v‖ ≤ 2 * Real.pi * (|(k : ℝ)| + 2) *
        (2 * Real.exp (2 * Real.pi * U) *
          Real.exp (-Real.pi * (τ.im * |(k : ℝ)| ^ 2 - 2 * (τ.im + S) * |(k : ℝ)|))) := by
    intro k hk v hv
    by_cases hPk : P k
    · simp only [g', hPk, ↓reduceIte]
      have hk_cond : 1 ≤ 2 * Real.pi * (|(k : ℝ)| * τ.im - U) := by
        have hK_le : (U + 1) / τ.im ≤ (K₁ : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil ((U + 1) / τ.im) ≤ K₁))
        have hk_abs : (K₁ : ℝ) ≤ |(k : ℝ)| := by
          rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact Nat.cast_le.mpr hk.le
        have : U + 1 ≤ (K₁ : ℝ) * τ.im := (div_le_iff₀ hτ).mp hK_le
        have : (K₁ : ℝ) * τ.im ≤ |(k : ℝ)| * τ.im := mul_le_mul_of_nonneg_right hk_abs hτ.le
        nlinarith [Real.two_le_pi]
      have hterm_le := norm_appellLerchA1Term_le hτ (him_bound v hv).1 (him_bound v hv).2 hk_cond
      have hratio_le := (appell_den_bounds (him_bound v hv).1 hk_cond).1
      have hfac_le :
          ‖(k : ℂ) + Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (v + w)) /
            (1 - Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (v + w)))‖ ≤
          |(k : ℝ)| + 2 :=
        (norm_add_le _ _).trans (by rw [Complex.norm_intCast]; linarith)
      have h2pi_norm : ‖2 * (Real.pi : ℂ) * I‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hsign : ‖(-1 : ℂ) ^ k‖ = 1 := by rw [norm_zpow, norm_neg, norm_one, one_zpow]
      have hterm_norm : ‖appellLerchA1Term (v + w) v τ k‖ =
          ‖Complex.exp
              (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) + 2 * Real.pi * I * (k : ℂ) * v) /
            (1 - Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (v + w)))‖ := by
        unfold appellLerchA1Term; rw [norm_mul, hsign, one_mul]
      have hg'_eq : ‖(-1 : ℂ) ^ k * (2 * Real.pi * I *
          (Complex.exp
              (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) + 2 * Real.pi * I * (k : ℂ) * v) /
            (1 - Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (v + w)))) *
          ((k : ℂ) + Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (v + w)) /
            (1 - Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (v + w)))))‖ =
          2 * Real.pi * ‖appellLerchA1Term (v + w) v τ k‖ *
            ‖(k : ℂ) + Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (v + w)) /
              (1 - Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (v + w)))‖ := by
        rw [hterm_norm, norm_mul, norm_mul, norm_mul, hsign, one_mul, h2pi_norm]
      rw [hg'_eq]
      calc _ ≤ 2 * Real.pi * (2 * Real.exp (2 * Real.pi * U) *
              Real.exp (-Real.pi * (τ.im * |(k : ℝ)| ^ 2 - 2 * (τ.im + S) * |(k : ℝ)|))) *
            (|(k : ℝ)| + 2) := by gcongr
        _ = _ := by ring
    · simp only [g', hPk, ↓reduceIte, norm_zero]; positivity
  have hhead_bound : ∀ k : ℤ, k.natAbs ≤ K₁ → ∃ M : ℝ, 0 ≤ M ∧
      ∀ v ∈ Metric.closedBall v₀ r, ‖g' k v‖ ≤ M := by
    intro k _
    have hcont : ContinuousOn (fun v ↦ ‖g' k v‖) (Metric.closedBall v₀ r) := by
      by_cases hPk : P k
      · simp only [g', hPk, ↓reduceIte]
        have hden : ∀ v ∈ Metric.closedBall v₀ r,
            1 - Complex.exp
              (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (v + w)) ≠ 0 := by
          intro v hv h0; apply hno_pole_ball k hPk v hv
          convert (sub_eq_zero.mp h0).symm using 2; ring
        fun_prop (disch := exact fun v hv ↦ hden v hv)
      · simp only [g', hPk, ↓reduceIte]; exact continuousOn_const
    obtain ⟨M, hM⟩ := (isCompact_closedBall v₀ r).bddAbove_image (f := fun v ↦ ‖g' k v‖) hcont
    exact ⟨max M 0, le_max_right _ _,
      fun v hv ↦ (hM (mem_image_of_mem (fun x ↦ ‖g' k x‖) hv)).trans (le_max_left _ _)⟩
  choose M hM0 hM using hhead_bound
  let tailU : ℤ → ℝ := fun k ↦ 2 * Real.pi * (|(k : ℝ)| + 2) *
    (2 * Real.exp (2 * Real.pi * U) *
      Real.exp (-Real.pi * (τ.im * |(k : ℝ)| ^ 2 - 2 * (τ.im + S) * |(k : ℝ)|)))
  let u : ℤ → ℝ := fun k ↦ if h : k.natAbs ≤ K₁ then M k h else tailU k
  have hu_summ : Summable u := by
    have htail_summ : Summable tailU := by
      have hs0 := (summable_pow_mul_jacobiTheta₂_term_bound (τ.im + S) hτ 0).mul_left
        (4 * Real.pi * 2 * Real.exp (2 * Real.pi * U))
      have hs1 := (summable_pow_mul_jacobiTheta₂_term_bound (τ.im + S) hτ 1).mul_left
        (2 * Real.pi * 2 * Real.exp (2 * Real.pi * U))
      refine (hs1.add hs0).congr fun k ↦ ?_
      dsimp only [tailU]
      simp only [pow_zero, pow_one, one_mul, Int.cast_abs, sq_abs]
      ring
    have hfin : ({k : ℤ | k.natAbs ≤ K₁} : Set ℤ).Finite :=
      (Set.finite_Icc (-(K₁ : ℤ)) (K₁ : ℤ)).subset fun k hk ↦ by
        change k.natAbs ≤ K₁ at hk; simp only [mem_Icc]; omega
    have hcompl : ({k : ℤ | K₁ < k.natAbs} : Set ℤ)ᶜ = {k : ℤ | k.natAbs ≤ K₁} := by ext k; simp
    refine Summable.of_norm_bounded_eventually htail_summ ?_
    filter_upwards [Filter.mem_cofinite.mpr (by rw [hcompl]; exact hfin)] with k hk
    change K₁ < k.natAbs at hk; have hnot : ¬ k.natAbs ≤ K₁ := not_le.mpr hk
    have hpi : 0 < Real.pi := Real.pi_pos
    simp only [u, dite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), Real.norm_eq_abs]
    rw [abs_of_nonneg (by dsimp only [tailU]; positivity)]
  have hg0_summ : Summable (fun k : ℤ ↦ g k v₀) :=
    Summable.of_norm_bounded (summable_appellLerchA1Term_of_im_pos hτ).norm fun k ↦ by
      dsimp only [g]; split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
  exact (hasDerivAt_tsum_of_isPreconnected hu_summ Metric.isOpen_ball
    (convex_ball v₀ r).isPreconnected
    (fun k v hv ↦ hg_deriv k v (Metric.ball_subset_closedBall hv))
    (fun k v hv ↦ by
      have hv' := Metric.ball_subset_closedBall hv; dsimp only [u]; split_ifs with hk
      · exact hM k hk v hv'
      · exact htail_bound k (not_le.mp hk) v hv')
    (Metric.mem_ball_self hr0) hg0_summ (Metric.mem_ball_self hr0)).differentiableAt

/-- Complex differentiability of $v \mapsto A_1(v + w, v; \tau)$ at every point $v_0$ outside
the pole lattice when $\mathrm{Im}(\tau) > 0$ (Section 3, Eq. (11), `paperR1.tex`, lines 318–326;
`arXiv:2607.07889v2`). -/
theorem differentiableAt_appellLerchA1_shift {w τ : ℂ} (hτ : 0 < τ.im) {v₀ : ℂ}
    (hv₀ : ¬ isAppellPole w τ v₀) :
    DifferentiableAt ℂ (fun v : ℂ ↦ appellLerchA1 (v + w) v τ) v₀ := by
  have hd := differentiableAt_tsum_appellLerchA1Term_shift hτ (fun _ ↦ True) fun k _ h1 ↦
    hv₀ ⟨k, by convert h1 using 2⟩
  simp only [↓reduceIte] at hd
  exact (by fun_prop :
    DifferentiableAt ℂ (fun v : ℂ ↦ Complex.exp (Real.pi * I * (v + w))) v₀).mul hd

private lemma int_mul_im_pos_exp_ne_one {τ : ℂ} (hτ : 0 < τ.im) {k : ℤ} (hk : k ≠ 0) :
    Complex.exp (2 * Real.pi * I * ((k : ℂ) * τ)) ≠ 1 := by
  have h2pi0 : 2 * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  intro h1; obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
  have hkm : (k : ℂ) * τ = (m : ℂ) := mul_left_cancel₀ h2pi0 (by
    calc 2 * (Real.pi : ℂ) * I * ((k : ℂ) * τ) = (m : ℂ) * (2 * Real.pi * I) := hm
      _ = 2 * (Real.pi : ℂ) * I * (m : ℂ) := by ring)
  have him := congrArg Complex.im hkm
  simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero] at him
  exact hk (Int.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right hτ.ne'))

private lemma exists_tendsto_appell_sum_at_neg_w {w τ : ℂ} (hτ : 0 < τ.im) :
    ∃ L : ℂ, Tendsto (fun v : ℂ ↦
      appellLerchA1 (v + w) v τ -
        (1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - v ^ 2)) *
          appellLerchA1 ((v + w) / τ) (v / τ) (-1 / τ)) (𝓝[≠] (-w)) (𝓝 L) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hinv_im : 0 < (-1 / τ).im := by
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hτ (Complex.normSq_pos.mpr hτ0)
  have h2pi0 : 2 * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  obtain ⟨r₁, hr₁0, hr₁⟩ := exists_ball_punctured_not_isAppellPole hτ (-w)
  let tail₁ : ℂ → ℂ := fun v ↦ Complex.exp (Real.pi * I * (v + w)) *
    ∑' k : ℤ, if k = 0 then 0 else appellLerchA1Term (v + w) v τ k
  let tail₂ : ℂ → ℂ := fun v ↦ (1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - v ^ 2)) *
    (Complex.exp (Real.pi * I * ((v + w) / τ)) *
      ∑' k : ℤ, if k = 0 then 0 else appellLerchA1Term ((v + w) / τ) (v / τ) (-1 / τ) k)
  have htail₁_diff : DifferentiableAt ℂ tail₁ (-w) := by
    have hd := differentiableAt_tsum_appellLerchA1Term_shift (w := w) (τ := τ) (v₀ := -w) hτ
      (fun k : ℤ ↦ k ≠ 0) fun k hk h1 ↦ by
        rw [neg_add_cancel w, add_zero] at h1; exact int_mul_im_pos_exp_ne_one hτ hk h1
    have heq' : tail₁ = fun v : ℂ ↦ Complex.exp (Real.pi * I * (v + w)) *
        ∑' k : ℤ, if k ≠ 0 then appellLerchA1Term (v + w) v τ k else 0 := by
      ext v; dsimp only [tail₁]; congr 2 with k; by_cases hk : k = 0 <;> simp [hk]
    rw [heq']
    exact (by fun_prop :
      DifferentiableAt ℂ (fun v : ℂ ↦ Complex.exp (Real.pi * I * (v + w))) (-w)).mul hd
  have htail₂_diff : DifferentiableAt ℂ tail₂ (-w) := by
    have hd_base := differentiableAt_tsum_appellLerchA1Term_shift (w := w / τ) (τ := -1 / τ)
      (v₀ := (-w) / τ) hinv_im (fun k : ℤ ↦ k ≠ 0) fun k hk h1 ↦ by
        have hsum0 : (-w) / τ + w / τ = 0 := by rw [← add_div, neg_add_cancel, zero_div]
        rw [hsum0, add_zero] at h1; exact int_mul_im_pos_exp_ne_one hinv_im hk h1
    have hd_comp : DifferentiableAt ℂ (fun v : ℂ ↦
        ∑' k : ℤ, if k = 0 then 0 else appellLerchA1Term ((v + w) / τ) (v / τ) (-1 / τ) k)
        (-w) := by
      have heq : (fun v : ℂ ↦
          ∑' k : ℤ, if k = 0 then 0 else appellLerchA1Term ((v + w) / τ) (v / τ) (-1 / τ) k) =
          (fun u : ℂ ↦
            ∑' k : ℤ, if k ≠ 0 then appellLerchA1Term (u + w / τ) u (-1 / τ) k else 0) ∘
            (fun v : ℂ ↦ v / τ) := by
        ext v; simp only [Function.comp_apply]; congr 1 with k
        by_cases hk : k = 0 <;> simp [hk, add_div]
      rw [heq]; exact hd_base.comp (-w) ((differentiableAt_id).div_const τ)
    have hpref_diff : DifferentiableAt ℂ (fun v : ℂ ↦
        (1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - v ^ 2)) *
          Complex.exp (Real.pi * I * ((v + w) / τ))) (-w) := by fun_prop
    have heq' : tail₂ = fun v : ℂ ↦
        ((1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - v ^ 2)) *
          Complex.exp (Real.pi * I * ((v + w) / τ))) *
        ∑' k : ℤ, if k = 0 then 0 else appellLerchA1Term ((v + w) / τ) (v / τ) (-1 / τ) k := by
      ext v; dsimp only [tail₂]; ring
    rw [heq']
    exact hpref_diff.mul hd_comp
  have hdiff_punct : ∀ᶠ v in 𝓝[≠] (-w), DifferentiableAt ℂ (fun v : ℂ ↦
      appellLerchA1 (v + w) v τ -
        (1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - v ^ 2)) *
          appellLerchA1 ((v + w) / τ) (v / τ) (-1 / τ)) v := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (-w) hr₁0), self_mem_nhdsWithin] with
      v hv hvne
    have hp1 : ¬ isAppellPole w τ v := hr₁ v ⟨hv, hvne⟩
    have hd2_base :=
      differentiableAt_appellLerchA1_shift hinv_im (mt (isAppellPole_inv_tau_iff hτ0).mp hp1)
    have hd2 : DifferentiableAt ℂ (fun x : ℂ ↦
        (1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - x ^ 2)) *
          appellLerchA1 ((x + w) / τ) (x / τ) (-1 / τ)) v := by
      have heq : (fun x : ℂ ↦ appellLerchA1 ((x + w) / τ) (x / τ) (-1 / τ)) =
          (fun u : ℂ ↦ appellLerchA1 (u + w / τ) u (-1 / τ)) ∘ (fun x : ℂ ↦ x / τ) := by
        ext x; simp [add_div]
      refine (by fun_prop : DifferentiableAt ℂ (fun x : ℂ ↦
        (1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - x ^ 2))) v).mul ?_
      rw [heq]; exact hd2_base.comp v ((differentiableAt_id).div_const τ)
    exact (differentiableAt_appellLerchA1_shift hτ hp1).sub hd2
  have hlim_res₁ : Tendsto (fun v : ℂ ↦
      (v - (-w)) * (Complex.exp (Real.pi * I * (v + w)) * appellLerchA1Term (v + w) v τ 0))
      (𝓝[≠] (-w)) (𝓝 (-(2 * Real.pi * I)⁻¹)) := by
    have hd_den : HasDerivAt (fun v : ℂ ↦ 1 - Complex.exp (2 * Real.pi * I * (v + w)))
        (-(2 * Real.pi * I)) (-w) := by
      have h1 : HasDerivAt (fun v : ℂ ↦ 2 * Real.pi * I * (v + w)) (2 * Real.pi * I) (-w) := by
        simpa using ((hasDerivAt_id (-w)).add_const w).const_mul (2 * Real.pi * I)
      simpa [neg_add_cancel w] using (h1.cexp).const_sub 1
    have hslope := hasDerivAt_iff_tendsto_slope.mp hd_den
    have hnum_lim : Tendsto (fun v : ℂ ↦ Complex.exp (Real.pi * I * (v + w)))
        (𝓝[≠] (-w)) (𝓝 1) := by
      have hc : ContinuousAt (fun v : ℂ ↦ Complex.exp (Real.pi * I * (v + w))) (-w) := by fun_prop
      have hval : Complex.exp (Real.pi * I * (-w + w)) = 1 := by simp
      rw [← hval]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hprod := hnum_lim.mul (hslope.inv₀ (neg_ne_zero.mpr h2pi0))
    rw [one_mul, inv_neg] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v _
    unfold appellLerchA1Term
    rw [slope_def_field]
    simp only [neg_add_cancel, mul_zero, zero_mul, Complex.exp_zero, sub_self, sub_zero,
      sub_neg_eq_add, Int.cast_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, zpow_zero, one_mul, inv_div]
    ring
  have hlim_res₂ : Tendsto (fun v : ℂ ↦
      (v - (-w)) * ((1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - v ^ 2)) *
        (Complex.exp (Real.pi * I * ((v + w) / τ)) *
          appellLerchA1Term ((v + w) / τ) (v / τ) (-1 / τ) 0)))
      (𝓝[≠] (-w)) (𝓝 (-(2 * Real.pi * I)⁻¹)) := by
    have hd_den : HasDerivAt (fun v : ℂ ↦ 1 - Complex.exp (2 * Real.pi * I * ((v + w) / τ)))
        (-(2 * Real.pi * I) / τ) (-w) := by
      have h1 : HasDerivAt (fun v : ℂ ↦ 2 * Real.pi * I * ((v + w) / τ))
          (2 * Real.pi * I / τ) (-w) := by
        refine (((hasDerivAt_id (-w)).add_const w).div_const τ).const_mul
          (2 * Real.pi * I) |>.congr_deriv ?_
        ring
      simpa [show (-w + w) / τ = 0 by simp, neg_div] using (h1.cexp).const_sub 1
    have hslope := hasDerivAt_iff_tendsto_slope.mp hd_den
    have hpref_lim : Tendsto (fun v : ℂ ↦
        (1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - v ^ 2)) *
          Complex.exp (Real.pi * I * ((v + w) / τ))) (𝓝[≠] (-w)) (𝓝 (1 / τ)) := by
      have hc : ContinuousAt (fun v : ℂ ↦
          (1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - v ^ 2)) *
            Complex.exp (Real.pi * I * ((v + w) / τ))) (-w) := by fun_prop
      have hval : (1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - (-w) ^ 2)) *
          Complex.exp (Real.pi * I * ((-w + w) / τ)) = 1 / τ := by simp
      convert hc.tendsto.mono_left nhdsWithin_le_nhds
      exact hval.symm
    have hprod := hpref_lim.mul (hslope.inv₀ (div_ne_zero (neg_ne_zero.mpr h2pi0) hτ0))
    have hlim_eq : (1 / τ) * (-(2 * Real.pi * I) / τ)⁻¹ = -(2 * Real.pi * I)⁻¹ := by
      field_simp [hτ0, h2pi0]
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v _
    unfold appellLerchA1Term
    rw [slope_def_field]
    simp only [neg_add_cancel, zero_div, mul_zero, zero_mul, Complex.exp_zero, sub_self, sub_zero,
      sub_neg_eq_add, Int.cast_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, zpow_zero, one_mul, inv_div]
    ring
  have hlim_tails :
      Tendsto (fun v : ℂ ↦ (v - (-w)) * (tail₁ v - tail₂ v)) (𝓝[≠] (-w)) (𝓝 0) := by
    have hc : ContinuousAt (fun v : ℂ ↦ (v - (-w)) * (tail₁ v - tail₂ v)) (-w) :=
      (continuousAt_id.sub continuousAt_const).mul
        (htail₁_diff.continuousAt.sub htail₂_diff.continuousAt)
    have hval : (-w - (-w)) * (tail₁ (-w) - tail₂ (-w)) = 0 := by simp
    rw [← hval]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_zero : Tendsto (fun v : ℂ ↦
      (v - (-w)) * (appellLerchA1 (v + w) v τ -
        (1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - v ^ 2)) *
          appellLerchA1 ((v + w) / τ) (v / τ) (-1 / τ))) (𝓝[≠] (-w)) (𝓝 0) := by
    have hadd_lim := (hlim_res₁.sub hlim_res₂).add hlim_tails
    have hzero' : -(2 * Real.pi * I)⁻¹ - -(2 * Real.pi * I)⁻¹ + 0 = 0 := by ring
    rw [hzero'] at hadd_lim
    refine hadd_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v _
    have hs1 := summable_appellLerchA1Term_of_im_pos (u := v + w) (v := v) hτ
    have hs2 := summable_appellLerchA1Term_of_im_pos (u := (v + w) / τ) (v := v / τ) hinv_im
    unfold appellLerchA1; dsimp only [tail₁, tail₂]
    rw [hs1.tsum_eq_add_tsum_ite 0, hs2.tsum_eq_add_tsum_ite 0]; ring
  exact exists_tendsto_of_tendsto_sub_mul hdiff_punct hlim_zero

private lemma jacobiTheta1_pi_mul_add_one (v τ : ℂ) :
    jacobiTheta1 ((v + 1) * Real.pi) τ = -jacobiTheta1 (v * Real.pi) τ := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold jacobiTheta1
  have harg : (v + 1) * Real.pi / Real.pi + τ / 2 + 1 / 2 =
      (v * Real.pi / Real.pi + τ / 2 + 1 / 2) + 1 := by
    rw [mul_div_cancel_right₀ (v + 1) hpi0, mul_div_cancel_right₀ v hpi0]; ring
  rw [harg, jacobiTheta₂_add_left]
  have hexp :
      -I * Complex.exp (Real.pi * I * τ / 4 + I * ((v + 1) * Real.pi)) =
        -(-I * Complex.exp (Real.pi * I * τ / 4 + I * (v * Real.pi))) := by
    have hsplit : Real.pi * I * τ / 4 + I * ((v + 1) * Real.pi) =
        (Real.pi * I * τ / 4 + I * (v * Real.pi)) + Real.pi * I := by ring
    rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [hexp, neg_mul]

private lemma jacobiTheta1_pi_mul_add_tau (v τ : ℂ) :
    jacobiTheta1 ((v + τ) * Real.pi) τ =
      -Complex.exp (-Real.pi * I * τ - 2 * Real.pi * I * v) * jacobiTheta1 (v * Real.pi) τ := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold jacobiTheta1
  have harg : (v + τ) * Real.pi / Real.pi + τ / 2 + 1 / 2 =
      (v * Real.pi / Real.pi + τ / 2 + 1 / 2) + τ := by
    rw [mul_div_cancel_right₀ (v + τ) hpi0, mul_div_cancel_right₀ v hpi0]; ring
  rw [harg, jacobiTheta₂_add_left']
  have hexp :
      -I * Complex.exp (Real.pi * I * τ / 4 + I * ((v + τ) * Real.pi)) *
          Complex.exp (-Real.pi * I * (τ + 2 * (v * Real.pi / Real.pi + τ / 2 + 1 / 2))) =
        -Complex.exp (-Real.pi * I * τ - 2 * Real.pi * I * v) *
          (-I * Complex.exp (Real.pi * I * τ / 4 + I * (v * Real.pi))) := by
    rw [mul_div_cancel_right₀ v hpi0]
    have hsplit : Real.pi * I * τ / 4 + I * ((v + τ) * Real.pi) +
        -Real.pi * I * (τ + 2 * (v + τ / 2 + 1 / 2)) =
        (-Real.pi * I * τ - 2 * Real.pi * I * v +
          (Real.pi * I * τ / 4 + I * (v * Real.pi))) - Real.pi * I := by ring
    calc -I * Complex.exp (Real.pi * I * τ / 4 + I * ((v + τ) * Real.pi)) *
            Complex.exp (-Real.pi * I * (τ + 2 * (v + τ / 2 + 1 / 2)))
        = -I * (Complex.exp (Real.pi * I * τ / 4 + I * ((v + τ) * Real.pi)) *
            Complex.exp (-Real.pi * I * (τ + 2 * (v + τ / 2 + 1 / 2)))) := by ring
      _ = -I * Complex.exp (Real.pi * I * τ / 4 + I * ((v + τ) * Real.pi) +
            -Real.pi * I * (τ + 2 * (v + τ / 2 + 1 / 2))) := by rw [← Complex.exp_add]
      _ = -I * Complex.exp ((-Real.pi * I * τ - 2 * Real.pi * I * v +
            (Real.pi * I * τ / 4 + I * (v * Real.pi))) - Real.pi * I) := by rw [hsplit]
      _ = _ := by rw [Complex.exp_sub, Complex.exp_pi_mul_I, Complex.exp_add]; ring
  rw [← mul_assoc, hexp]; ring

private lemma iter_shift_eq_mul {f : ℂ → ℂ} {step : ℂ} {c : ℂ → ℂ}
    (hc_cont : Continuous c) (hc : ∀ v, c v ≠ 0) (hf : ∀ v, f (v + step) = c v * f v) (k : ℤ) :
    ∃ m : ℂ → ℂ, Continuous m ∧ (∀ v, m v ≠ 0) ∧ ∀ v, f (v + (k : ℂ) * step) = m v * f v := by
  induction k using Int.induction_on with
  | zero => exact ⟨fun _ ↦ 1, continuous_const, fun _ ↦ one_ne_zero, fun _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨m, hm_cont, hm0, hm⟩ := ih
    refine ⟨fun v ↦ c (v + (k : ℂ) * step) * m v,
      (hc_cont.comp (by fun_prop)).mul hm_cont,
      fun v ↦ mul_ne_zero (hc _) (hm0 v), fun v ↦ ?_⟩
    have hmv := hm v
    push_cast at hmv
    have h1 : v + (((k : ℤ) + 1 : ℤ) : ℂ) * step = (v + (k : ℂ) * step) + step := by
      push_cast; ring
    rw [h1, hf, hmv]; ring
  | pred k ih =>
    obtain ⟨m, hm_cont, hm0, hm⟩ := ih
    refine ⟨fun v ↦ (c (v + (-(k : ℤ) - 1 : ℤ) * step))⁻¹ * m v,
      ((hc_cont.comp (by fun_prop)).inv₀ fun v ↦ hc _).mul hm_cont,
      fun v ↦ mul_ne_zero (inv_ne_zero (hc _)) (hm0 v), fun v ↦ ?_⟩
    have hmv := hm v
    have h1 :
        v + ((-(k : ℤ) : ℤ) : ℂ) * step = (v + ((-(k : ℤ) - 1 : ℤ) : ℂ) * step) + step := by
      push_cast; ring
    have h2 := hf (v + ((-(k : ℤ) - 1 : ℤ) : ℂ) * step)
    rw [← h1, hmv] at h2
    rw [mul_assoc, h2, inv_mul_cancel_left₀ (hc _)]

/-- Uniqueness of entire quasi-periodic functions: if $g : \mathbb{C} \to \mathbb{C}$ is entire,
satisfies $g(v + 1) = g(v)$ and $g(v + \tau) = -e^{-2\pi i v} g(v)$, and has
$\int_0^1 g(t)\,dt = 0$, then $g \equiv 0$ (supporting `\label{A1mod}`, Eq. (13), `paperR1.tex`,
lines 356–360; `arXiv:2607.07889v2`). -/
theorem entire_quasi_periodic_eq_zero {τ : ℂ} {g : ℂ → ℂ}
    (hg_diff : Differentiable ℂ g)
    (hg_one : ∀ v : ℂ, g (v + 1) = g v)
    (hg_tau : ∀ v : ℂ, g (v + τ) = -Complex.exp (-2 * Real.pi * I * v) * g v)
    (hc0 : (∫ t in (0 : ℝ)..1, g (t : ℂ)) = 0) :
    ∀ v : ℂ, g v = 0 := by
  let U : ℤ → ℂ → ℂ := fun n u ↦ g u * Complex.exp (-2 * Real.pi * I * (n : ℂ) * u)
  have hU_diff : ∀ n : ℤ, Differentiable ℂ (U n) := fun _ ↦ hg_diff.mul (by fun_prop)
  have hU_cont_d : ∀ n : ℤ, Continuous (deriv (U n)) := fun n ↦
    ((hU_diff n).contDiff (n := 1)).continuous_deriv le_rfl
  have hU_one : ∀ (n : ℤ) (u : ℂ), U n (u + 1) = U n u := by
    intro n u; dsimp only [U]; rw [hg_one]
    have hexp : Complex.exp (-2 * Real.pi * I * (n : ℂ) * (u + 1)) =
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * u) *
          Complex.exp ((-n : ℤ) * (2 * Real.pi * I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  let c : ℤ → ℂ → ℂ := fun n y ↦ ∫ t in (0 : ℝ)..1, U n ((t : ℂ) + y)
  have hc_const_tau : ∀ n : ℤ, c n τ = c n 0 := by
    intro n
    have hc_deriv : ∀ y : ℂ, HasDerivAt (c n) 0 y := by
      intro y
      have hK : IsCompact ((Icc (0 : ℝ) 1) ×ˢ Metric.closedBall y 1) :=
        isCompact_Icc.prod (isCompact_closedBall y 1)
      have hcn : Continuous (fun p : ℝ × ℂ ↦ ‖deriv (U n) ((p.1 : ℂ) + p.2)‖) :=
        ((hU_cont_d n).comp
          (by fun_prop : Continuous fun p : ℝ × ℂ ↦ (p.1 : ℂ) + p.2)).norm
      obtain ⟨M, hM⟩ := hK.bddAbove_image hcn.continuousOn
      have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume.restrict (Ioc (0 : ℝ) 1))
        (F := fun z (t : ℝ) ↦ U n ((t : ℂ) + z))
        (F' := fun z (t : ℝ) ↦ deriv (U n) ((t : ℂ) + z))
        (Metric.ball_mem_nhds y zero_lt_one)
        (Filter.Eventually.of_forall fun z ↦
          ((hU_diff n).continuous.comp
            (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) + z)).aestronglyMeasurable)
        (((hU_diff n).continuous.comp
          (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) + y)).integrableOn_Ioc)
        (((hU_cont_d n).comp
          (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) + y)).aestronglyMeasurable)
        (bound := fun _ ↦ max M 0)
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht z hz ↦ by
          have hmem : ‖deriv (U n) ((t : ℂ) + z)‖ ∈
              (fun p : ℝ × ℂ ↦ ‖deriv (U n) ((p.1 : ℂ) + p.2)‖) ''
                ((Icc (0 : ℝ) 1) ×ˢ Metric.closedBall y 1) :=
            ⟨(t, z), ⟨Ioc_subset_Icc_self ht, Metric.ball_subset_closedBall hz⟩, rfl⟩
          exact (hM hmem).trans (le_max_left _ _))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := by simp))
        (Filter.Eventually.of_forall fun t z _ ↦
          ((hU_diff n ((t : ℂ) + z)).hasDerivAt.comp z
            ((hasDerivAt_id z).const_add (t : ℂ))).congr_deriv (mul_one _))).2
      have hftc : ∫ t in (0 : ℝ)..1, deriv (U n) ((t : ℂ) + y) = 0 := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ ↦ U n ((t : ℂ) + y)) (f' := fun t : ℝ ↦ deriv (U n) ((t : ℂ) + y))
          (fun t _ ↦ by
            simpa [Function.comp_def] using ((hU_diff n ((t : ℂ) + y)).hasDerivAt.comp t
              (Complex.ofRealCLM.hasDerivAt.add_const y)))
          (((hU_cont_d n).comp
            (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) + y)).intervalIntegrable 0 1)
        rw [h]; simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_add]
        have : (1 : ℂ) + y = y + 1 := add_comm 1 y
        rw [this, hU_one, sub_self]
      have hceq : (fun z ↦ ∫ t in Ioc (0 : ℝ) 1, U n ((t : ℂ) + z)) = c n := by
        ext z; exact (intervalIntegral.integral_of_le zero_le_one).symm
      rw [hceq, ← intervalIntegral.integral_of_le zero_le_one, hftc] at hd_int
      exact hd_int
    have hline := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (1 : ℝ))
      (f := fun s : ℝ ↦ c n ((s : ℂ) * τ)) (f' := fun _ : ℝ ↦ (0 : ℂ))
      (fun s _ ↦ by
        simpa [Function.comp_def] using
          (hc_deriv ((s : ℂ) * τ)).comp s (Complex.ofRealCLM.hasDerivAt.mul_const τ))
      intervalIntegrable_const
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
      intervalIntegral.integral_zero] at hline
    exact sub_eq_zero.mp hline.symm
  have hc_step : ∀ n : ℤ,
      c n 0 = -Complex.exp (-2 * Real.pi * I * (n : ℂ) * τ) * c (n + 1) 0 := by
    intro n; rw [← hc_const_tau n]; dsimp only [c, U]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hg_tau]; push_cast; simp only [add_zero]
    have hexp : (-Complex.exp (-2 * Real.pi * I * (t : ℂ)) * g (t : ℂ)) *
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((t : ℂ) + τ)) =
        -Complex.exp (-2 * Real.pi * I * (n : ℂ) * τ) *
          (g (t : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℂ) + 1) * (t : ℂ))) := by
      have he1 : Complex.exp (-2 * Real.pi * I * (t : ℂ)) *
          Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((t : ℂ) + τ)) =
          Complex.exp (-2 * Real.pi * I * (n : ℂ) * τ) *
            Complex.exp (-2 * Real.pi * I * ((n : ℂ) + 1) * (t : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      linear_combination -g (t : ℂ) * he1
    exact hexp
  have hc_zero_all : ∀ n : ℤ, c n 0 = 0 := by
    have hc0' : c 0 0 = 0 := by
      dsimp only [c, U]; simpa using hc0
    intro n; induction n using Int.induction_on with
    | zero => exact hc0'
    | succ k ih =>
      have h := hc_step k; rw [ih] at h
      have hne : -Complex.exp (-2 * Real.pi * I * (k : ℂ) * τ) ≠ 0 :=
        neg_ne_zero.mpr (Complex.exp_ne_zero _)
      exact (mul_eq_zero.mp h.symm).resolve_left hne
    | pred k ih =>
      have h := hc_step (-k - 1)
      have hk1 : (-k - 1 : ℤ) + 1 = -k := by ring
      rw [hk1, ih, mul_zero] at h; exact h
  have hg_real : ∀ t : ℝ, g (t : ℂ) = 0 := by
    have hper : Function.Periodic (fun t : ℝ ↦ g (t : ℂ)) 1 := fun t ↦ by
      simpa using hg_one (t : ℂ)
    let g_circ : C(AddCircle (1 : ℝ), ℂ) :=
      ⟨hper.lift, continuous_coinduced_dom.mpr (hg_diff.continuous.comp Complex.continuous_ofReal)⟩
    have hfc : fourierCoeff g_circ = 0 := by
      ext n; rw [fourierCoeff_eq_intervalIntegral g_circ n 0]; simp only [Pi.zero_apply]
      have hcoe : (∫ x in (0 : ℝ)..0 + 1, @fourier 1 (-n) x • g_circ x) = c n 0 := by
        rw [zero_add]; dsimp only [c, U]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp only [g_circ, ContinuousMap.coe_mk, Function.Periodic.lift_coe, fourier_coe_apply,
          Int.cast_neg, smul_eq_mul, add_zero]
        rw [mul_comm]; congr 2; push_cast; ring
      rw [hcoe, hc_zero_all n, smul_zero]
    intro t
    have hsum := has_pointwise_sum_fourier_series_of_summable
      (hfc ▸ summable_zero : Summable (fourierCoeff g_circ)) (t : AddCircle (1 : ℝ))
    simp only [hfc, Pi.zero_apply, zero_smul] at hsum
    have h0 := hsum.unique (hasSum_zero)
    simpa [g_circ, Function.Periodic.lift_coe] using h0
  intro v
  have hana0 : ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0 := by
    rcases (hg_diff.analyticAt 0).eventually_eq_zero_or_eventually_ne_zero with hz | hne
    · exact hz
    · obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hne)
      have hmem : ((δ / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
        simp [abs_of_pos hδ0]; linarith
      have hne0 : ((δ / 2 : ℝ) : ℂ) ≠ 0 := by simp [hδ0.ne']
      exact False.elim (hδ hmem hne0 (hg_real (δ / 2)))
  exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun z _ ↦ hg_diff.analyticAt z) isPreconnected_univ (mem_univ 0) hana0 (mem_univ v)

/-- Zwegers's modular transformation identity for $A_1(v + w, v; \tau)$ with
`ModularForm.mordellIntegral` (repaired `\label{A1mod}`, Eq. (13), `paperR1.tex`, lines 356–360,
consistent with `\label{vgeneral}`, Eq. (12), lines 342–348, and `\label{g2hp}`, Eq. (14),
lines 364–366; `arXiv:2607.07889v2`, Zwegers Proposition 1.5): if it holds at a single non-pole
anchor $v_0$ where $\vartheta_1(v_0\pi; \tau) \ne 0$, then it holds for all $v \in \mathbb{C}$
away from the pole lattice. -/
theorem appellLerch_mordell_identity_of_anchor {w τ v₀ : ℂ} (hτ : 0 < τ.im)
    (hv₀_np : ¬ isAppellPole w τ v₀)
    (h0 : appellLerchA1 (v₀ + w) v₀ τ -
      (1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - v₀ ^ 2)) *
        appellLerchA1 ((v₀ + w) / τ) (v₀ / τ) (-1 / τ) -
      (I / 2) * jacobiTheta1 (v₀ * Real.pi) τ * ModularForm.mordellIntegral w ⟨τ, hτ⟩ = 0)
    (hth_v₀ : jacobiTheta1 (v₀ * Real.pi) τ ≠ 0) :
    ∀ v : ℂ, ¬ isAppellPole w τ v →
      appellLerchA1 (v + w) v τ -
        (1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - v ^ 2)) *
          appellLerchA1 ((v + w) / τ) (v / τ) (-1 / τ) -
        (I / 2) * jacobiTheta1 (v * Real.pi) τ * ModularForm.mordellIntegral w ⟨τ, hτ⟩ = 0 := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hinv_im : 0 < (-1 / τ).im := by
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hτ (Complex.normSq_pos.mpr hτ0)
  let Φ : ℂ → ℂ := fun v ↦
    appellLerchA1 (v + w) v τ -
      (1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - v ^ 2)) *
        appellLerchA1 ((v + w) / τ) (v / τ) (-1 / τ) -
      (I / 2) * jacobiTheta1 (v * Real.pi) τ * ModularForm.mordellIntegral w ⟨τ, hτ⟩
  have hΦ_add_one : ∀ v : ℂ, Φ (v + 1) = -Φ v := by
    intro v; dsimp only [Φ]
    have ha1 : v + 1 + w = (v + w) + 1 := by ring
    have ha2 : (v + 1 + w) / τ = (v + w) / τ - (-1 / τ) := by field_simp [hτ0]; ring
    have ha3 : (v + 1) / τ = v / τ - (-1 / τ) := by field_simp [hτ0]; ring
    have hshift2 :
        appellLerchA1 ((v + w) / τ - (-1 / τ)) (v / τ - (-1 / τ)) (-1 / τ) =
          -Complex.exp (-Real.pi * I * (-1 / τ) + 2 * Real.pi * I * (v / τ)) *
            appellLerchA1 ((v + w) / τ) (v / τ) (-1 / τ) := by
      have h := appellLerchA1_add_tau_both ((v + w) / τ - (-1 / τ)) (v / τ - (-1 / τ)) (-1 / τ)
      simp only [sub_add_cancel] at h
      have hexp_c : Complex.exp (-Real.pi * I * (-1 / τ) + 2 * Real.pi * I * (v / τ)) *
          Complex.exp (-Real.pi * I * (-1 / τ) - 2 * Real.pi * I * (v / τ - (-1 / τ))) = 1 := by
        rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
      calc appellLerchA1 ((v + w) / τ - (-1 / τ)) (v / τ - (-1 / τ)) (-1 / τ)
          = (Complex.exp (-Real.pi * I * (-1 / τ) + 2 * Real.pi * I * (v / τ)) *
              Complex.exp (-Real.pi * I * (-1 / τ) - 2 * Real.pi * I * (v / τ - (-1 / τ)))) *
              appellLerchA1 ((v + w) / τ - (-1 / τ)) (v / τ - (-1 / τ)) (-1 / τ) := by
              rw [hexp_c, one_mul]
        _ = -Complex.exp (-Real.pi * I * (-1 / τ) + 2 * Real.pi * I * (v / τ)) *
              (-Complex.exp (-Real.pi * I * (-1 / τ) - 2 * Real.pi * I * (v / τ - (-1 / τ))) *
                appellLerchA1 ((v + w) / τ - (-1 / τ)) (v / τ - (-1 / τ)) (-1 / τ)) := by ring
        _ = _ := by rw [← h]
    have hexp2_comb : Complex.exp (Real.pi * I / τ * (w ^ 2 - (v + 1) ^ 2)) *
        Complex.exp (-Real.pi * I * (-1 / τ) + 2 * Real.pi * I * (v / τ)) =
        Complex.exp (Real.pi * I / τ * (w ^ 2 - v ^ 2)) := by
      rw [← Complex.exp_add]; congr 1; field_simp [hτ0]; ring
    rw [ha2, ha3, ha1, appellLerchA1_add_one_both (v + w) v τ, hshift2,
      jacobiTheta1_pi_mul_add_one]
    calc -appellLerchA1 (v + w) v τ -
          1 / τ * Complex.exp (Real.pi * I / τ * (w ^ 2 - (v + 1) ^ 2)) *
            (-Complex.exp (-Real.pi * I * (-1 / τ) + 2 * Real.pi * I * (v / τ)) *
              appellLerchA1 ((v + w) / τ) (v / τ) (-1 / τ)) -
          I / 2 * -jacobiTheta1 (v * Real.pi) τ * ModularForm.mordellIntegral w ⟨τ, hτ⟩
        = -appellLerchA1 (v + w) v τ +
            1 / τ * (Complex.exp (Real.pi * I / τ * (w ^ 2 - (v + 1) ^ 2)) *
              Complex.exp (-Real.pi * I * (-1 / τ) + 2 * Real.pi * I * (v / τ))) *
              appellLerchA1 ((v + w) / τ) (v / τ) (-1 / τ) +
            I / 2 * jacobiTheta1 (v * Real.pi) τ *
              ModularForm.mordellIntegral w ⟨τ, hτ⟩ := by ring
      _ = _ := by rw [hexp2_comb]; ring
  have hΦ_add_tau : ∀ v : ℂ,
      Φ (v + τ) = -Complex.exp (-Real.pi * I * τ - 2 * Real.pi * I * v) * Φ v := by
    intro v; dsimp only [Φ]
    have ha1 : v + τ + w = (v + w) + τ := by ring
    have ha2 : (v + τ + w) / τ = (v + w) / τ + 1 := by
      calc (v + τ + w) / τ = (v + w) / τ + τ / τ := by ring
        _ = _ := by rw [div_self hτ0]
    have ha3 : (v + τ) / τ = v / τ + 1 := by
      calc (v + τ) / τ = v / τ + τ / τ := by ring
        _ = _ := by rw [div_self hτ0]
    have hexp2_comb : Complex.exp (Real.pi * I / τ * (w ^ 2 - (v + τ) ^ 2)) =
        Complex.exp (-Real.pi * I * τ - 2 * Real.pi * I * v) *
          Complex.exp (Real.pi * I / τ * (w ^ 2 - v ^ 2)) := by
      rw [← Complex.exp_add]; congr 1; field_simp [hτ0]; ring
    rw [ha2, ha3, ha1, appellLerchA1_add_tau_both (v + w) v τ,
      appellLerchA1_add_one_both ((v + w) / τ) (v / τ) (-1 / τ),
      hexp2_comb, jacobiTheta1_pi_mul_add_tau]
    ring
  have hΦ_shift : ∀ (m k : ℤ),
      ∃ c : ℂ → ℂ, Continuous c ∧ (∀ v, c v ≠ 0) ∧
        ∀ v : ℂ, Φ (v + (m : ℂ) - (k : ℂ) * τ) = c v * Φ v := by
    intro m k
    obtain ⟨c₁, hc₁_cont, hc₁0, hc₁⟩ := iter_shift_eq_mul (f := Φ) (step := 1) (c := fun _ ↦ -1)
      continuous_const (fun _ ↦ by norm_num) (fun u ↦ by rw [hΦ_add_one]; ring) m
    obtain ⟨c₂, hc₂_cont, hc₂0, hc₂⟩ := iter_shift_eq_mul (f := Φ) (step := τ)
      (c := fun u ↦ -Complex.exp (-Real.pi * I * τ - 2 * Real.pi * I * u))
      (by fun_prop) (fun _ ↦ neg_ne_zero.mpr (Complex.exp_ne_zero _)) hΦ_add_tau k
    refine ⟨fun v ↦ (c₂ (v + (m : ℂ) - (k : ℂ) * τ))⁻¹ * c₁ v,
      ((hc₂_cont.comp (by fun_prop)).inv₀ fun v ↦ hc₂0 _).mul hc₁_cont,
      fun v ↦ mul_ne_zero (inv_ne_zero (hc₂0 _)) (hc₁0 v), fun v ↦ ?_⟩
    have h2 := hc₂ (v + (m : ℂ) - (k : ℂ) * τ)
    have harg : (v + (m : ℂ) - (k : ℂ) * τ) + (k : ℂ) * τ = v + (m : ℂ) := by ring
    have h1 := hc₁ v; rw [mul_one] at h1
    rw [harg, h1] at h2
    calc Φ (v + (m : ℂ) - (k : ℂ) * τ)
        = (c₂ (v + (m : ℂ) - (k : ℂ) * τ))⁻¹ *
            (c₂ (v + (m : ℂ) - (k : ℂ) * τ) * Φ (v + (m : ℂ) - (k : ℂ) * τ)) := by
          rw [inv_mul_cancel_left₀ (hc₂0 _)]
      _ = (c₂ (v + (m : ℂ) - (k : ℂ) * τ))⁻¹ * (c₁ v * Φ v) := by rw [← h2]
      _ = (c₂ (v + (m : ℂ) - (k : ℂ) * τ))⁻¹ * c₁ v * Φ v := by rw [mul_assoc]
  have hΦ_diff : ∀ v₁ : ℂ, ¬ isAppellPole w τ v₁ → DifferentiableAt ℂ Φ v₁ := by
    intro v₁ hv₁
    have hd1 := differentiableAt_appellLerchA1_shift hτ hv₁
    have hv₁' : ¬ isAppellPole (w / τ) (-1 / τ) (v₁ / τ) :=
      mt (isAppellPole_inv_tau_iff hτ0).mp hv₁
    have hd2_base := differentiableAt_appellLerchA1_shift hinv_im hv₁'
    have hd2 : DifferentiableAt ℂ (fun v : ℂ ↦
        (1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - v ^ 2)) *
          appellLerchA1 ((v + w) / τ) (v / τ) (-1 / τ)) v₁ := by
      have heq : (fun v : ℂ ↦ appellLerchA1 ((v + w) / τ) (v / τ) (-1 / τ)) =
          (fun u : ℂ ↦ appellLerchA1 (u + w / τ) u (-1 / τ)) ∘ (fun v : ℂ ↦ v / τ) := by
        ext v; simp [add_div]
      refine (by fun_prop : DifferentiableAt ℂ (fun v : ℂ ↦
        (1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - v ^ 2))) v₁).mul ?_
      rw [heq]; exact hd2_base.comp v₁ ((differentiableAt_id).div_const τ)
    have hd3 : DifferentiableAt ℂ (fun v : ℂ ↦
        (I / 2) * jacobiTheta1 (v * Real.pi) τ *
          ModularForm.mordellIntegral w ⟨τ, hτ⟩) v₁ := by
      unfold jacobiTheta1
      have hth : DifferentiableAt ℂ
          (fun v : ℂ ↦ jacobiTheta₂ (v * Real.pi / Real.pi + τ / 2 + 1 / 2) τ) v₁ :=
        DifferentiableAt.comp (g := fun u : ℂ ↦ jacobiTheta₂ u τ)
          (f := fun v : ℂ ↦ v * Real.pi / Real.pi + τ / 2 + 1 / 2) v₁
          (differentiableAt_jacobiTheta₂_fst _ hτ) (by fun_prop)
      have h1 : DifferentiableAt ℂ (fun v : ℂ ↦
          -I * Complex.exp (Real.pi * I * τ / 4 + I * (v * Real.pi)) *
            jacobiTheta₂ (v * Real.pi / Real.pi + τ / 2 + 1 / 2) τ) v₁ :=
        (by fun_prop : DifferentiableAt ℂ (fun v : ℂ ↦
          -I * Complex.exp (Real.pi * I * τ / 4 + I * (v * Real.pi))) v₁).mul hth
      exact ((differentiableAt_const (I / 2)).mul h1).mul (differentiableAt_const _)
    exact (hd1.sub hd2).sub hd3
  obtain ⟨L_neg_w, hlim_neg_w⟩ := exists_tendsto_appell_sum_at_neg_w (w := w) hτ
  have hΦ_lim_neg_w : ∃ L : ℂ, Tendsto Φ (𝓝[≠] (-w)) (𝓝 L) := by
    have hd3_cont : ContinuousAt (fun v : ℂ ↦
        (I / 2) * jacobiTheta1 (v * Real.pi) τ *
          ModularForm.mordellIntegral w ⟨τ, hτ⟩) (-w) := by
      unfold jacobiTheta1
      have hth : ContinuousAt
          (fun v : ℂ ↦ jacobiTheta₂ (v * Real.pi / Real.pi + τ / 2 + 1 / 2) τ) (-w) :=
        ContinuousAt.comp (g := fun u : ℂ ↦ jacobiTheta₂ u τ)
          (f := fun v : ℂ ↦ v * Real.pi / Real.pi + τ / 2 + 1 / 2)
          (differentiableAt_jacobiTheta₂_fst _ hτ).continuousAt (by fun_prop)
      have hpref : ContinuousAt (fun v : ℂ ↦
          -I * Complex.exp (Real.pi * I * τ / 4 + I * (v * Real.pi))) (-w) := by fun_prop
      exact (continuousAt_const.mul (hpref.mul hth)).mul continuousAt_const
    exact ⟨_, hlim_neg_w.sub (hd3_cont.tendsto.mono_left nhdsWithin_le_nhds)⟩
  have hΦ_has_lim : ∀ v₁ : ℂ, ∃ L : ℂ, Tendsto Φ (𝓝[≠] v₁) (𝓝 L) := by
    intro v₁
    by_cases hp0 : isAppellPole w τ v₁
    · rw [isAppellPole_iff_exists_int] at hp0
      obtain ⟨k, m, hv₁⟩ := hp0; obtain ⟨L₀, hL₀⟩ := hΦ_lim_neg_w
      obtain ⟨c, hc_cont, _, hc⟩ := hΦ_shift m k
      have hval : v₁ - (m : ℂ) + (k : ℂ) * τ = -w := by linear_combination hv₁
      have hmap : Tendsto (fun v : ℂ ↦ v - (m : ℂ) + (k : ℂ) * τ) (𝓝[≠] v₁) (𝓝[≠] (-w)) := by
        rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
        · have hc_sub : Continuous (fun v : ℂ ↦ v - (m : ℂ) + (k : ℂ) * τ) := by fun_prop
          rw [← hval]; exact hc_sub.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with v hv
          simp only [mem_compl_iff, mem_singleton_iff] at hv ⊢
          intro heq; apply hv; linear_combination heq - hv₁
      have hc_lim :
          Tendsto (fun v : ℂ ↦ c (v - (m : ℂ) + (k : ℂ) * τ)) (𝓝[≠] v₁) (𝓝 (c (-w))) := by
        have hcomp : ContinuousAt (fun v : ℂ ↦ c (v - (m : ℂ) + (k : ℂ) * τ)) v₁ :=
          hc_cont.continuousAt.comp (by fun_prop)
        rw [← hval]; exact hcomp.tendsto.mono_left nhdsWithin_le_nhds
      refine ⟨c (-w) * L₀, (hc_lim.mul (hL₀.comp hmap)).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with v _
      simp only [Function.comp_apply]
      have harg : (v - (m : ℂ) + (k : ℂ) * τ) + (m : ℂ) - (k : ℂ) * τ = v := by ring
      calc c (v - (m : ℂ) + (k : ℂ) * τ) * Φ (v - (m : ℂ) + (k : ℂ) * τ)
          = Φ ((v - (m : ℂ) + (k : ℂ) * τ) + (m : ℂ) - (k : ℂ) * τ) :=
            (hc (v - (m : ℂ) + (k : ℂ) * τ)).symm
        _ = Φ v := congrArg Φ harg
    · exact ⟨Φ v₁, (hΦ_diff v₁ hp0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  let Φ_ext : ℂ → ℂ := fun v ↦ limUnder (𝓝[≠] v) Φ
  have hΦ_ext_tendsto : ∀ v₁ : ℂ, Tendsto Φ (𝓝[≠] v₁) (𝓝 (Φ_ext v₁)) := by
    intro v₁; obtain ⟨L, hL⟩ := hΦ_has_lim v₁; dsimp only [Φ_ext]; rwa [hL.limUnder_eq]
  have hΦ_ext_eq_of_not_pole : ∀ {v : ℂ}, ¬ isAppellPole w τ v → Φ_ext v = Φ v := fun hv ↦
    tendsto_nhds_unique (hΦ_ext_tendsto _)
      ((hΦ_diff _ hv).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hΦ_ext_diff : Differentiable ℂ Φ_ext := by
    intro v₁
    obtain ⟨r, hr0, hr⟩ := exists_ball_punctured_not_isAppellPole (w := w) hτ v₁
    have hball_mem : ∀ᶠ v in 𝓝[≠] v₁, v ∈ Metric.ball v₁ r \ {v₁} := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds v₁ hr0), self_mem_nhdsWithin] with
        v hv hvne
      exact ⟨hv, hvne⟩
    have heq_punct : Φ_ext =ᶠ[𝓝[≠] v₁] Φ :=
      hball_mem.mono fun v hv ↦ hΦ_ext_eq_of_not_pole (hr v hv)
    have hcont : ContinuousAt Φ_ext v₁ := by
      rw [Metric.continuousAt_iff]; intro ε hε
      obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        ((hΦ_ext_tendsto v₁).congr' heq_punct.symm) ε hε
      refine ⟨δ, hδ0, fun {v} hv ↦ ?_⟩
      by_cases hv1 : v = v₁
      · subst hv1; simp [hε]
      · exact hδ hv1 hv
    have hdiff_punct : ∀ᶠ v in 𝓝[≠] v₁, DifferentiableAt ℂ Φ_ext v := by
      filter_upwards [hball_mem] with v hv
      have hopen : Metric.ball v₁ r \ {v₁} ∈ 𝓝 v :=
        (Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hv
      have hloc : Φ_ext =ᶠ[𝓝 v] Φ :=
        Filter.eventually_of_mem hopen fun u hu ↦ hΦ_ext_eq_of_not_pole (hr u hu)
      exact (hΦ_diff v (hr v hv)).congr_of_eventuallyEq hloc
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      hdiff_punct hcont).differentiableAt
  have hΦ_ext_add_one : ∀ v : ℂ, Φ_ext (v + 1) = -Φ_ext v := by
    intro v
    have hlim1 : Tendsto (fun u : ℂ ↦ Φ_ext (u + 1)) (𝓝[≠] v) (𝓝 (Φ_ext (v + 1))) :=
      (hΦ_ext_diff.continuous.continuousAt.comp
        (by fun_prop : ContinuousAt (fun u : ℂ ↦ u + 1) v)).tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun u : ℂ ↦ -Φ_ext u) (𝓝[≠] v) (𝓝 (-Φ_ext v)) :=
      hΦ_ext_diff.continuous.continuousAt.neg.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨r, hr0, hr⟩ := exists_ball_punctured_not_isAppellPole (w := w) hτ v
    refine tendsto_nhds_unique_of_frequently_eq hlim1 hlim2 (Filter.Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds v hr0), self_mem_nhdsWithin] with
      u hu hune
    have hnp1 : ¬ isAppellPole w τ (u + 1) := by
      have : u + 1 = u + (1 : ℤ) - (0 : ℤ) * τ := by simp
      rw [this, isAppellPole_add_int_sub_int_mul]; exact hr u ⟨hu, hune⟩
    rw [hΦ_ext_eq_of_not_pole hnp1, hΦ_ext_eq_of_not_pole (hr u ⟨hu, hune⟩), hΦ_add_one]
  have hΦ_ext_add_tau : ∀ v : ℂ,
      Φ_ext (v + τ) = -Complex.exp (-Real.pi * I * τ - 2 * Real.pi * I * v) * Φ_ext v := by
    intro v
    have hlim1 : Tendsto (fun u : ℂ ↦ Φ_ext (u + τ)) (𝓝[≠] v) (𝓝 (Φ_ext (v + τ))) :=
      (hΦ_ext_diff.continuous.continuousAt.comp
        (by fun_prop : ContinuousAt (fun u : ℂ ↦ u + τ) v)).tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun u : ℂ ↦
        -Complex.exp (-Real.pi * I * τ - 2 * Real.pi * I * u) * Φ_ext u)
        (𝓝[≠] v) (𝓝 (-Complex.exp (-Real.pi * I * τ - 2 * Real.pi * I * v) * Φ_ext v)) := by
      have hc : Continuous (fun u : ℂ ↦
          -Complex.exp (-Real.pi * I * τ - 2 * Real.pi * I * u) * Φ_ext u) :=
        (by fun_prop : Continuous fun u : ℂ ↦
          -Complex.exp (-Real.pi * I * τ - 2 * Real.pi * I * u)).mul hΦ_ext_diff.continuous
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨r, hr0, hr⟩ := exists_ball_punctured_not_isAppellPole (w := w) hτ v
    refine tendsto_nhds_unique_of_frequently_eq hlim1 hlim2 (Filter.Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds v hr0), self_mem_nhdsWithin] with
      u hu hune
    have hnpt : ¬ isAppellPole w τ (u + τ) := by
      have : u + τ = u + (0 : ℤ) - (-1 : ℤ) * τ := by simp
      rw [this, isAppellPole_add_int_sub_int_mul]; exact hr u ⟨hu, hune⟩
    rw [hΦ_ext_eq_of_not_pole hnpt, hΦ_ext_eq_of_not_pole (hr u ⟨hu, hune⟩), hΦ_add_tau]
  let g₁ : ℂ → ℂ := fun v ↦ Complex.exp (Real.pi * I * v) * Φ_ext v
  let g₂ : ℂ → ℂ := fun v ↦ Complex.exp (Real.pi * I * v) * jacobiTheta1 (v * Real.pi) τ
  have hg₁_diff : Differentiable ℂ g₁ :=
    (by fun_prop : Differentiable ℂ (fun v : ℂ ↦ Complex.exp (Real.pi * I * v))).mul hΦ_ext_diff
  have hg₂_diff : Differentiable ℂ g₂ := by
    intro v; unfold g₂ jacobiTheta1
    have hth : DifferentiableAt ℂ
        (fun u : ℂ ↦ jacobiTheta₂ (u * Real.pi / Real.pi + τ / 2 + 1 / 2) τ) v :=
      DifferentiableAt.comp (g := fun u : ℂ ↦ jacobiTheta₂ u τ)
        (f := fun u : ℂ ↦ u * Real.pi / Real.pi + τ / 2 + 1 / 2) v
        (differentiableAt_jacobiTheta₂_fst _ hτ) (by fun_prop)
    exact (by fun_prop : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.exp (Real.pi * I * u)) v).mul
      ((by fun_prop : DifferentiableAt ℂ (fun u : ℂ ↦
        -I * Complex.exp (Real.pi * I * τ / 4 + I * (u * Real.pi))) v).mul hth)
  have hg₁_one : ∀ v : ℂ, g₁ (v + 1) = g₁ v := by
    intro v; dsimp only [g₁]
    have hexp : Complex.exp (Real.pi * I * (v + 1)) = -Complex.exp (Real.pi * I * v) := by
      have : Real.pi * I * (v + 1) = Real.pi * I * v + Real.pi * I := by ring
      rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [hexp, hΦ_ext_add_one]; ring
  have hg₂_one : ∀ v : ℂ, g₂ (v + 1) = g₂ v := by
    intro v; dsimp only [g₂]
    have hexp : Complex.exp (Real.pi * I * (v + 1)) = -Complex.exp (Real.pi * I * v) := by
      have : Real.pi * I * (v + 1) = Real.pi * I * v + Real.pi * I := by ring
      rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [hexp, jacobiTheta1_pi_mul_add_one]; ring
  have hg₁_tau : ∀ v : ℂ, g₁ (v + τ) = -Complex.exp (-2 * Real.pi * I * v) * g₁ v := by
    intro v; dsimp only [g₁]; rw [hΦ_ext_add_tau]
    have hexp : Complex.exp (Real.pi * I * (v + τ)) *
        (-Complex.exp (-Real.pi * I * τ - 2 * Real.pi * I * v)) =
        -Complex.exp (-2 * Real.pi * I * v) * Complex.exp (Real.pi * I * v) := by
      have h1 : Complex.exp (Real.pi * I * (v + τ)) *
          Complex.exp (-Real.pi * I * τ - 2 * Real.pi * I * v) =
          Complex.exp (-2 * Real.pi * I * v) * Complex.exp (Real.pi * I * v) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      linear_combination -h1
    linear_combination Φ_ext v * hexp
  have hg₂_tau : ∀ v : ℂ, g₂ (v + τ) = -Complex.exp (-2 * Real.pi * I * v) * g₂ v := by
    intro v; dsimp only [g₂]; rw [jacobiTheta1_pi_mul_add_tau]
    have hexp : Complex.exp (Real.pi * I * (v + τ)) *
        (-Complex.exp (-Real.pi * I * τ - 2 * Real.pi * I * v)) =
        -Complex.exp (-2 * Real.pi * I * v) * Complex.exp (Real.pi * I * v) := by
      have h1 : Complex.exp (Real.pi * I * (v + τ)) *
          Complex.exp (-Real.pi * I * τ - 2 * Real.pi * I * v) =
          Complex.exp (-2 * Real.pi * I * v) * Complex.exp (Real.pi * I * v) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      linear_combination -h1
    linear_combination jacobiTheta1 (v * Real.pi) τ * hexp
  let a₁ : ℂ := ∫ t in (0 : ℝ)..1, g₁ (t : ℂ)
  let a₂ : ℂ := ∫ t in (0 : ℝ)..1, g₂ (t : ℂ)
  have ha₂_ne : a₂ ≠ 0 := by
    intro ha₂0
    have hzero := entire_quasi_periodic_eq_zero hg₂_diff hg₂_one hg₂_tau ha₂0 v₀
    dsimp only [g₂] at hzero
    exact absurd hzero (mul_ne_zero (Complex.exp_ne_zero _) hth_v₀)
  let H : ℂ → ℂ := fun v ↦ a₂ * g₁ v - a₁ * g₂ v
  have hH_zero : ∀ v : ℂ, H v = 0 := entire_quasi_periodic_eq_zero
    ((hg₁_diff.const_mul a₂).sub (hg₂_diff.const_mul a₁))
    (fun v ↦ by dsimp only [H]; rw [hg₁_one, hg₂_one])
    (fun v ↦ by dsimp only [H]; rw [hg₁_tau, hg₂_tau]; ring)
    (by
      dsimp only [H]
      have hi₁ : IntervalIntegrable (fun t : ℝ ↦ a₂ * g₁ (t : ℂ)) volume 0 1 :=
        ((hg₁_diff.continuous.comp Complex.continuous_ofReal).const_mul a₂).intervalIntegrable
          0 1
      have hi₂ : IntervalIntegrable (fun t : ℝ ↦ a₁ * g₂ (t : ℂ)) volume 0 1 :=
        ((hg₂_diff.continuous.comp Complex.continuous_ofReal).const_mul a₁).intervalIntegrable
          0 1
      rw [intervalIntegral.integral_sub hi₁ hi₂,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp only [a₁, a₂]; ring)
  have hHv₀ := hH_zero v₀
  dsimp only [H, g₁, g₂] at hHv₀
  rw [hΦ_ext_eq_of_not_pole hv₀_np] at hHv₀
  dsimp only [Φ] at hHv₀
  rw [h0, mul_zero, mul_zero, zero_sub, neg_eq_zero] at hHv₀
  have ha₁_zero : a₁ = 0 :=
    (mul_eq_zero.mp hHv₀).resolve_right (mul_ne_zero (Complex.exp_ne_zero _) hth_v₀)
  intro v hv
  have hHv := hH_zero v
  dsimp only [H, g₁] at hHv
  rw [ha₁_zero, zero_mul, sub_zero] at hHv
  have hΦv := (mul_eq_zero.mp ((mul_eq_zero.mp hHv).resolve_left ha₂_ne)).resolve_left
    (Complex.exp_ne_zero _)
  rwa [hΦ_ext_eq_of_not_pole hv] at hΦv

end Papers.arxiv_2607_07889
