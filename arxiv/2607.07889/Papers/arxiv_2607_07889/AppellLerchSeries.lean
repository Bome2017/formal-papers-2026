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

public import «Papers».arxiv_2607_07889.AppellLerchModular
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# General Appell--Lerch Series Representation and Specializations for $g(z, t)$

This module proves Proposition 3.2 (`\label{prop:gen}`, `\label{vgeneral}`, Eq. (12)) of
Pirjol (2026), expressing $\frac{i}{2}\vartheta_1(v\pi; \frac{it}{2\pi}) g(z, t)$ as a linear
combination of two level-one Appell--Lerch sums $A_1$, and derives the four specializations of
Remark 3.1 (`\label{choice1}`, Eq. (15); `\label{choice2}`, Eq. (16), Eqs. (17)–(18)) directly
from Proposition 3.2. (The unconditional general-$\tau$ modular transformation identity
`\label{A1mod}`, Eq. (13), is proved in `AppellLerchZwegers.lean`.)

## Main declarations

- `Papers.arxiv_2607_07889.coshGaussianIntegral_appellLerch_general`: General Appell--Lerch
  series expansion for $g(z, t)$ (Proposition 3.2, `\label{prop:gen}`, `\label{vgeneral}`,
  Eq. (12)).
- `Papers.arxiv_2607_07889.appellLerch_choice1_pi`,
  `Papers.arxiv_2607_07889.appellLerch_choice1_half_t`,
  `Papers.arxiv_2607_07889.appellLerch_choice2_pi`, and
  `Papers.arxiv_2607_07889.appellLerch_choice2_half_t`: Specializations of Remark 3.1
  (`\label{choice1}`, `\label{choice2}`, Eqs. (15)–(18)).

## Source correspondence

- `paperR1.tex` (`arXiv:2607.07889v2`), Section 3
  (`\label{prop:gen}`, `\label{vgeneral}`, Eq. (12), lines 338–350; `\label{choice1}`,
  `\label{choice2}`, Eqs. (15)–(18), lines 372–445).

## Source notes

- Section 3, Eq. (17) (`paperR1.tex`, lines 399–406, Remark 3.1(ii) specialization at
  $C = i\pi$, $v = 1/2$): prints without $(-1)^k$ and uses $+$ in the denominator of the second
  sum, whereas substituting $v = 1/2$ into Eq. (12) (`\label{vgeneral}`) produces $(-1)^k$ and
  $1 - q_1^{2k - 1} e^{\frac{2\pi i}{t}z}$ (`appellLerch_choice2_pi`; see `README.md`,
  `## Formalization Notes`, and `Errata`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_07889

open MeasureTheory ProbabilityTheory Real Complex Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### General Appell--Lerch Series Expansion (Proposition 3.2, `\label{vgeneral}`) -/

private lemma exp_int_pi_I (k : ℤ) : Complex.exp ((k : ℂ) * (Real.pi * I)) = (-1 : ℂ) ^ k := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma mul_neg_one_zpow_div (k : ℤ) (c a b : ℂ) :
    c * ((-1 : ℂ) ^ k * (a / b)) = (-1 : ℂ) ^ k * (c * a / b) := by ring

private lemma appellLerch_neg_one_div_add (k : ℤ) (a b : ℂ) :
    (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * a / (1 - -b)) = a / (1 + b) := by
  have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show k + k = 2 * k by ring, zpow_mul, zpow_two]
    norm_num
  calc (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * a / (1 - -b))
      = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (a / (1 + b)) := by ring
    _ = _ := by rw [hsq, one_mul]

private lemma im_I_mul_div_two_pi_pos {t : ℝ} (ht : 0 < t) :
    0 < (I * (t : ℂ) / (2 * Real.pi)).im := by
  have hcast : I * (t : ℂ) / (2 * Real.pi) = ((t / (2 * Real.pi) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hcast, Complex.mul_I_im, Complex.ofReal_re]
  positivity

private lemma coshGaussianIntegral_appellLerch_at_choice1_pi {t : ℝ} (ht : 0 < t) (z : ℂ) :
    let τ : ℂ := I * (t : ℂ) / (2 * Real.pi)
    let w : ℂ := I * z / (2 * Real.pi)
    let v₀ : ℂ := -I * z / (2 * Real.pi) + 1 / 2
    ¬ isAppellPole w τ v₀ ∧
      appellLerchA1 (v₀ + w) v₀ τ -
        (1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - v₀ ^ 2)) *
          appellLerchA1 ((v₀ + w) / τ) (v₀ / τ) (-1 / τ) -
        (I / 2) * jacobiTheta1 (v₀ * Real.pi) τ *
          ModularForm.mordellIntegral w ⟨τ, im_I_mul_div_two_pi_pos ht⟩ = 0 := by
  intro τ w v₀
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hv₀_w : v₀ + w = 1 / 2 := by dsimp only [v₀, w]; ring
  have hnp : ¬ isAppellPole w τ v₀ := by
    rintro ⟨k, hk⟩; rw [hv₀_w] at hk
    have hexp_eq : Complex.exp (2 * Real.pi * I * ((k : ℂ) * τ + 1 / 2)) =
        -((Real.exp (-(k : ℝ) * t) : ℝ) : ℂ) := by
      have hsplit : 2 * Real.pi * I * ((k : ℂ) * τ + 1 / 2) =
          ((-(k : ℝ) * t : ℝ) : ℂ) + Real.pi * I := by
        dsimp only [τ]; push_cast; field_simp [hpi0]; ring_nf; simp; ring
      rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_exp]; ring
    rw [hexp_eq] at hk
    have hre := congrArg Complex.re hk
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.one_re] at hre
    linarith [Real.exp_pos (-(k : ℝ) * t)]
  refine ⟨hnp, ?_⟩
  have hm : ModularForm.mordellIntegral w ⟨τ, im_I_mul_div_two_pi_pos ht⟩ =
      coshGaussianIntegral z t :=
    (coshGaussianIntegral_eq_mordellIntegral_imag_half ht z).symm
  rw [hm]
  have hth2 := coshGaussianIntegral_theta2_series ht z
  have htheta_lhs : jacobiTheta1 (v₀ * Real.pi) τ = jacobiTheta2 (I * z / 2) τ := by
    have harg : v₀ * Real.pi = -(I * z / 2) + Real.pi / 2 := by dsimp only [v₀]; field_simp [hpi0]
    rw [harg, jacobiTheta1_add_pi_div_two, jacobiTheta2_neg_left]
  have hterm1 : appellLerchA1 (v₀ + w) v₀ τ = I * ∑' n : ℤ, Complex.exp ((n : ℂ) * z) *
      (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ))) /
        (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ))))) := by
    rw [hv₀_w]; unfold appellLerchA1
    have hexp_half : Complex.exp (Real.pi * I * (1 / 2 : ℂ)) = I := by
      have : Real.pi * I * (1 / 2 : ℂ) = Real.pi / 2 * I := by ring
      rw [this, Complex.exp_pi_div_two_mul_I]
    rw [hexp_half]; congr 1; refine tsum_congr fun k ↦ ?_; unfold appellLerchA1Term
    have hnum_exp : Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) +
        2 * Real.pi * I * (k : ℂ) * v₀) = (-1 : ℂ) ^ k * Complex.exp ((k : ℂ) * z) *
          Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((k : ℂ) ^ 2 + (k : ℂ))) := by
      rw [← exp_int_pi_I, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; dsimp only [τ, v₀]; field_simp [hpi0, Complex.I_ne_zero]; ring_nf; simp; ring
    have hden_exp :
        Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (1 / 2 : ℂ)) =
          -Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (k : ℂ))) := by
      have hsplit : 2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (1 / 2 : ℂ) =
          -(1 / 2 : ℂ) * (t : ℂ) * (2 * (k : ℂ)) + Real.pi * I := by
        dsimp only [τ]; field_simp [hpi0]; ring_nf; simp; ring
      rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [hnum_exp, hden_exp, mul_assoc ((-1 : ℂ) ^ k), appellLerch_neg_one_div_add, mul_div_assoc]
  have hterm2 : -(1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - v₀ ^ 2)) *
      appellLerchA1 ((v₀ + w) / τ) (v₀ / τ) (-1 / τ) =
      I * ((2 * Real.pi / (t : ℂ)) * ∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * z) *
        (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 - 1 / 4)) /
          (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ) - 1))))) := by
    unfold appellLerchA1
    have hpref : -(1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - v₀ ^ 2)) *
        Complex.exp (Real.pi * I * ((v₀ + w) / τ)) = I * (2 * Real.pi / (t : ℂ)) *
          Complex.exp (Real.pi * I * z / (t : ℂ) + Real.pi ^ 2 / (2 * (t : ℂ))) := by
      have h1 : -(1 / τ) = I * (2 * Real.pi / (t : ℂ)) := by
        dsimp only [τ]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring_nf; simp
      rw [h1, mul_assoc (I * (2 * Real.pi / (t : ℂ))), ← Complex.exp_add]
      congr 2; dsimp only [τ, w, v₀]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring_nf
    rw [← mul_assoc, hpref, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_; unfold appellLerchA1Term
    have hnum_exp : Complex.exp (Real.pi * I * z / (t : ℂ) + Real.pi ^ 2 / (2 * (t : ℂ))) *
        Complex.exp (Real.pi * I * (-1 / τ) * ((k : ℂ) ^ 2 + (k : ℂ)) +
          2 * Real.pi * I * (k : ℂ) * (v₀ / τ)) =
        Complex.exp (-2 * Real.pi * I / (t : ℂ) * ((k : ℂ) - 1 / 2) * z) *
          Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((k : ℂ) ^ 2 - 1 / 4)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; dsimp only [τ, v₀]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring_nf
    have hden_exp : Complex.exp (2 * Real.pi * I * (k : ℂ) * (-1 / τ) +
        2 * Real.pi * I * ((v₀ + w) / τ)) =
        Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (k : ℂ) - 1)) := by
      congr 1; dsimp only [τ, v₀, w]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring_nf
    calc (I * (2 * Real.pi / (t : ℂ)) *
          Complex.exp (Real.pi * I * z / (t : ℂ) + Real.pi ^ 2 / (2 * (t : ℂ)))) *
          ((-1 : ℂ) ^ k * (Complex.exp (Real.pi * I * (-1 / τ) * ((k : ℂ) ^ 2 + (k : ℂ)) +
            2 * Real.pi * I * (k : ℂ) * (v₀ / τ)) /
            (1 - Complex.exp (2 * Real.pi * I * (k : ℂ) * (-1 / τ) +
              2 * Real.pi * I * ((v₀ + w) / τ)))))
        = I * (2 * Real.pi / (t : ℂ) * ((-1 : ℂ) ^ k *
            ((Complex.exp (Real.pi * I * z / (t : ℂ) + Real.pi ^ 2 / (2 * (t : ℂ))) *
              Complex.exp (Real.pi * I * (-1 / τ) * ((k : ℂ) ^ 2 + (k : ℂ)) +
                2 * Real.pi * I * (k : ℂ) * (v₀ / τ))) /
              (1 - Complex.exp (2 * Real.pi * I * (k : ℂ) * (-1 / τ) +
                2 * Real.pi * I * ((v₀ + w) / τ)))))) := by ring
      _ = _ := by rw [hnum_exp, hden_exp]; ring
  have hsplit_lhs : appellLerchA1 (v₀ + w) v₀ τ -
      (1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - v₀ ^ 2)) *
        appellLerchA1 ((v₀ + w) / τ) (v₀ / τ) (-1 / τ) -
      (I / 2) * jacobiTheta1 (v₀ * Real.pi) τ * coshGaussianIntegral z t =
      appellLerchA1 (v₀ + w) v₀ τ +
        (-(1 / τ) * Complex.exp (Real.pi * I / τ * (w ^ 2 - v₀ ^ 2)) *
          appellLerchA1 ((v₀ + w) / τ) (v₀ / τ) (-1 / τ)) -
        (I / 2) * (jacobiTheta2 (I * z / 2) τ * coshGaussianIntegral z t) := by
    rw [htheta_lhs]; ring
  rw [hsplit_lhs, hterm1, hterm2, hth2]; ring

private lemma differentiableAt_appellLerchA1_fst {v τ : ℂ} (hτ : 0 < τ.im) {u₀ : ℂ}
    (hu₀ : ¬ isAppellPole v τ u₀) :
    DifferentiableAt ℂ (fun u : ℂ ↦ appellLerchA1 (u + v) v τ) u₀ := by
  let Z : ℤ → ℂ → ℂ := fun k u ↦
    Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (u + v))
  let g : ℤ → ℂ → ℂ := fun k u ↦ appellLerchA1Term (u + v) v τ k
  let g' : ℤ → ℂ → ℂ := fun k u ↦ (-1 : ℂ) ^ k *
    (Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) + 2 * Real.pi * I * (k : ℂ) * v) *
      (2 * Real.pi * I * Z k u) / (1 - Z k u) ^ 2)
  have hZ_norm : ∀ (k : ℤ) (u : ℂ),
      ‖Z k u‖ = Real.exp (-2 * Real.pi * ((k : ℝ) * τ.im + (u + v).im)) := by
    intro k u; dsimp only [Z]; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]; ring
  let U₀ : ℝ := |u₀.im + v.im| + 1
  let K : ℕ := Nat.ceil ((U₀ + 1) / τ.im) + 1
  have hU₀0 : 0 ≤ U₀ := by dsimp only [U₀]; positivity
  have him_u : ∀ u ∈ Metric.closedBall u₀ (1 / 2), |(u + v).im| ≤ U₀ := by
    intro u hu; rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have him : |(u - u₀).im| ≤ 1 / 2 := (Complex.abs_im_le_norm (u - u₀)).trans hu
    have heq : (u + v).im = (u - u₀).im + (u₀.im + v.im) := by simp; ring
    rw [heq]; linarith [(abs_add_le (u - u₀).im (u₀.im + v.im)), abs_le.mp him]
  have htail_den : ∀ k : ℤ, K < k.natAbs → ∀ u ∈ Metric.closedBall u₀ (1 / 2),
      (1 - Z k u) ≠ 0 ∧ ‖Z k u / (1 - Z k u)‖ ≤ 2 ∧
        ‖g k u‖ ≤ 2 * Real.exp (2 * Real.pi * U₀) *
          Real.exp (-Real.pi * (τ.im * |(k : ℝ)| ^ 2 - 2 * (τ.im + |v.im|) * |(k : ℝ)|)) := by
    intro k hk u hu
    have hK_le : (U₀ + 1) / τ.im ≤ (K : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil ((U₀ + 1) / τ.im) ≤ K))
    have hk_abs : (K : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact Nat.cast_le.mpr hk.le
    have h1 : 1 ≤ 2 * Real.pi * (|(k : ℝ)| * τ.im - U₀) := by
      have : U₀ + 1 ≤ (K : ℝ) * τ.im := (div_le_iff₀ hτ).mp hK_le
      have : (K : ℝ) * τ.im ≤ |(k : ℝ)| * τ.im := mul_le_mul_of_nonneg_right hk_abs hτ.le
      nlinarith [Real.two_le_pi]
    have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hsign : ‖(-1 : ℂ) ^ k‖ = 1 := by rw [norm_zpow, norm_neg, norm_one, one_zpow]
    have hnum_norm :
        ‖Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) +
          2 * Real.pi * I * (k : ℂ) * v)‖ =
        Real.exp (-Real.pi * τ.im * ((k : ℝ) ^ 2 + (k : ℝ)) - 2 * Real.pi * (k : ℝ) * v.im) := by
      rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, sq]; ring
    rcases le_total 0 k with hk0 | hk0
    · have hka : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (by exact_mod_cast hk0)
      have hu_lo : -U₀ ≤ (u + v).im := (abs_le.mp (him_u u hu)).1
      have hde : 1 ≤ 2 * Real.pi * ((k : ℝ) * τ.im + (u + v).im) := by
        have : |(k : ℝ)| * τ.im - U₀ ≤ (k : ℝ) * τ.im + (u + v).im := by rw [hka]; linarith
        nlinarith [Real.pi_pos]
      have hZl : ‖Z k u‖ ≤ 1 / 2 := by
        rw [hZ_norm]
        have hex1 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact h2_le_exp1)
        exact (Real.exp_le_exp.mpr (by linarith)).trans hex1
      have hdg : 1 / 2 ≤ ‖1 - Z k u‖ := by
        have ht := norm_sub_norm_le (1 : ℂ) (Z k u); rw [norm_one] at ht; linarith
      have hd0 : 1 - Z k u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hdg; linarith
      refine ⟨hd0, ?_, ?_⟩
      · rw [norm_div]
        exact (div_le_div₀ (by positivity) hZl (by positivity) hdg).trans (by norm_num)
      · change ‖appellLerchA1Term (u + v) v τ k‖ ≤ _
        unfold appellLerchA1Term; rw [norm_mul, hsign, one_mul, norm_div, hnum_norm]
        have hnl :
            Real.exp (-Real.pi * τ.im * ((k : ℝ) ^ 2 + (k : ℝ)) - 2 * Real.pi * (k : ℝ) * v.im) ≤
              Real.exp (-Real.pi * (τ.im * |(k : ℝ)| ^ 2 - 2 * (τ.im + |v.im|) * |(k : ℝ)|)) := by
          apply Real.exp_le_exp.mpr; rw [hka]
          have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
          have hv1 : -((k : ℝ) * v.im) ≤ (k : ℝ) * |v.im| := by
            nlinarith [neg_abs_le v.im]
          have hpi_t : 0 ≤ Real.pi * τ.im * (k : ℝ) := by positivity
          nlinarith [Real.pi_pos]
        calc _ ≤ Real.exp (-Real.pi * (τ.im * |(k : ℝ)| ^ 2 -
                2 * (τ.im + |v.im|) * |(k : ℝ)|)) / (1 / 2) :=
              div_le_div₀ (Real.exp_pos _).le hnl (by positivity) hdg
          _ = 2 * 1 * Real.exp (-Real.pi * (τ.im * |(k : ℝ)| ^ 2 -
                2 * (τ.im + |v.im|) * |(k : ℝ)|)) := by ring
          _ ≤ _ := by gcongr; exact Real.one_le_exp (by positivity)
    · have hka : |(k : ℝ)| = -(k : ℝ) := abs_of_nonpos (by exact_mod_cast hk0)
      have hu_hi : (u + v).im ≤ U₀ := (abs_le.mp (him_u u hu)).2
      have hde : 1 ≤ -2 * Real.pi * ((k : ℝ) * τ.im + (u + v).im) := by
        have : |(k : ℝ)| * τ.im - U₀ ≤ -((k : ℝ) * τ.im + (u + v).im) := by rw [hka]; linarith
        nlinarith [Real.pi_pos]
      have hZg : 2 ≤ ‖Z k u‖ := by
        rw [hZ_norm]; exact h2_le_exp1.trans (Real.exp_le_exp.mpr (by linarith))
      have hdg : (1 / 2) * ‖Z k u‖ ≤ ‖1 - Z k u‖ := by
        have ht := norm_sub_norm_le (Z k u) (1 : ℂ); rw [norm_one, norm_sub_rev] at ht; linarith
      have hd0 : 1 - Z k u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hdg; linarith
      refine ⟨hd0, ?_, ?_⟩
      · rw [norm_div]
        refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hdg).trans ?_
        rw [mul_comm (1 / 2 : ℝ), div_mul_eq_div_div, div_self (by linarith : ‖Z k u‖ ≠ 0)]
        norm_num
      · change ‖appellLerchA1Term (u + v) v τ k‖ ≤ _
        unfold appellLerchA1Term; rw [norm_mul, hsign, one_mul, norm_div, hnum_norm]
        have hdiv_eq :
            Real.exp (-Real.pi * τ.im * ((k : ℝ) ^ 2 + (k : ℝ)) - 2 * Real.pi * (k : ℝ) * v.im) /
              ((1 / 2) * Real.exp (-2 * Real.pi * ((k : ℝ) * τ.im + (u + v).im))) =
            (2 * Real.exp (2 * Real.pi * (u + v).im)) *
              Real.exp (-Real.pi * τ.im * ((k : ℝ) ^ 2 - (k : ℝ)) -
                2 * Real.pi * (k : ℝ) * v.im) := by
          rw [div_eq_iff (by positivity)]
          calc Real.exp (-Real.pi * τ.im * ((k : ℝ) ^ 2 + (k : ℝ)) -
                  2 * Real.pi * (k : ℝ) * v.im)
              = Real.exp ((2 * Real.pi * (u + v).im) +
                  (-Real.pi * τ.im * ((k : ℝ) ^ 2 - (k : ℝ)) - 2 * Real.pi * (k : ℝ) * v.im) +
                  (-2 * Real.pi * ((k : ℝ) * τ.im + (u + v).im))) := by congr 1; ring
            _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
        calc _ ≤ Real.exp (-Real.pi * τ.im * ((k : ℝ) ^ 2 + (k : ℝ)) -
                2 * Real.pi * (k : ℝ) * v.im) / ((1 / 2) * ‖Z k u‖) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hdg
          _ = (2 * Real.exp (2 * Real.pi * (u + v).im)) *
                Real.exp (-Real.pi * τ.im * ((k : ℝ) ^ 2 - (k : ℝ)) -
                  2 * Real.pi * (k : ℝ) * v.im) := by rw [hZ_norm, hdiv_eq]
          _ ≤ _ := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
                  (by positivity))
                (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
              rw [hka]
              have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
              have hv1 : -((k : ℝ) * v.im) ≤ -(k : ℝ) * |v.im| := by
                nlinarith [le_abs_self v.im]
              have hpi_t : 0 ≤ Real.pi * τ.im * (-(k : ℝ)) := by
                have : 0 ≤ -(k : ℝ) := by linarith
                positivity
              nlinarith [Real.pi_pos]
  have hhead_nhds : ∀ᶠ u in 𝓝 u₀, ∀ k : ℤ, k.natAbs ≤ K → 1 - Z k u ≠ 0 := by
    have hfin : ∀ᶠ u in 𝓝 u₀, ∀ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), 1 - Z k u ≠ 0 := by
      refine (Filter.eventually_all_finset (Finset.Icc (-(K : ℤ)) (K : ℤ))).mpr fun k _ ↦ ?_
      have hc : ContinuousAt (fun u : ℂ ↦ 1 - Z k u) u₀ := by dsimp only [Z]; fun_prop
      refine hc.eventually_ne fun h0 ↦ hu₀ ⟨k, ?_⟩
      have h1 := (sub_eq_zero.mp h0).symm
      convert h1 using 2; ring
    filter_upwards [hfin] with u hu k hk
    have hmem : k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      rw [Finset.mem_Icc]; omega
    exact hu k hmem
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.nhds_basis_ball.eventually_iff.mp hhead_nhds
  let r : ℝ := min (r₀ / 2) (1 / 2)
  have hr : 0 < r := lt_min (half_pos hr₀) (by norm_num)
  have hr_half : Metric.closedBall u₀ r ⊆ Metric.closedBall u₀ (1 / 2) :=
    Metric.closedBall_subset_closedBall (min_le_right _ _)
  have hno_den : ∀ (k : ℤ), ∀ u ∈ Metric.closedBall u₀ r, 1 - Z k u ≠ 0 := by
    intro k u hu
    by_cases hk : k.natAbs ≤ K
    · refine hr₀_sub ?_ k hk
      exact Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)) hu
    · exact (htail_den k (not_le.mp hk) u (hr_half hu)).1
  have hg_deriv : ∀ (k : ℤ), ∀ u ∈ Metric.closedBall u₀ r, HasDerivAt (g k) (g' k u) u := by
    intro k u hu
    have hden : HasDerivAt (fun x : ℂ ↦ 1 - Z k x) (-(2 * Real.pi * I * Z k u)) u := by
      have h1 : HasDerivAt (fun x : ℂ ↦ 2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (x + v))
          (2 * Real.pi * I) u := by
        simpa using ((hasDerivAt_id u).add_const v).const_mul (2 * Real.pi * I) |>.const_add
          (2 * Real.pi * I * (k : ℂ) * τ)
      simpa [Z, mul_comm (2 * Real.pi * I)] using (h1.cexp).const_sub 1
    have hd0 := hno_den k u hu
    refine (((hasDerivAt_const u _).div hden hd0).const_mul ((-1 : ℂ) ^ k)).congr_deriv ?_
    dsimp only [g']; simp only [zero_mul, zero_sub, mul_neg, neg_neg]
  let tailU : ℤ → ℝ := fun k ↦ (8 * Real.pi * Real.exp (2 * Real.pi * U₀)) *
    Real.exp (-Real.pi * (τ.im * |(k : ℝ)| ^ 2 - 2 * (τ.im + |v.im|) * |(k : ℝ)|))
  have htail_bound : ∀ k : ℤ, K < k.natAbs → ∀ u ∈ Metric.closedBall u₀ r, ‖g' k u‖ ≤ tailU k := by
    intro k hk u hu
    obtain ⟨hden0, hrat, hgl⟩ := htail_den k hk u (hr_half hu)
    have hgeq : g' k u = 2 * Real.pi * I * g k u * (Z k u / (1 - Z k u)) := by
      dsimp only [g', g, appellLerchA1Term, Z]; field_simp [hden0]
    have h2pi_norm : ‖2 * (Real.pi : ℂ) * I‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [hgeq, norm_mul, norm_mul, h2pi_norm]
    calc _ ≤ 2 * Real.pi * (2 * Real.exp (2 * Real.pi * U₀) *
            Real.exp (-Real.pi * (τ.im * |(k : ℝ)| ^ 2 - 2 * (τ.im + |v.im|) * |(k : ℝ)|))) *
          2 := by gcongr
      _ = tailU k := by dsimp only [tailU]; ring
  have hhead_bound : ∀ k : ℤ, k.natAbs ≤ K → ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ Metric.closedBall u₀ r, ‖g' k u‖ ≤ M := by
    intro k _
    have hcont : ContinuousOn (fun u ↦ ‖g' k u‖) (Metric.closedBall u₀ r) := by
      dsimp only [g', Z]
      exact ContinuousOn.norm (ContinuousOn.mul continuousOn_const
        (ContinuousOn.div (by fun_prop) (by fun_prop)
          fun u hu ↦ pow_ne_zero 2 (hno_den k u hu)))
    obtain ⟨M, hM⟩ := (isCompact_closedBall u₀ r).bddAbove_image (f := fun u ↦ ‖g' k u‖) hcont
    exact ⟨max M 0, le_max_right _ _,
      fun u hu ↦ (hM (mem_image_of_mem (fun x ↦ ‖g' k x‖) hu)).trans (le_max_left _ _)⟩
  choose M hM0 hM using hhead_bound
  let bound : ℤ → ℝ := fun k ↦ if h : k.natAbs ≤ K then M k h else tailU k
  have hbound_summ : Summable bound := by
    have htail_summ : Summable tailU := by
      have hs0 := (summable_pow_mul_jacobiTheta₂_term_bound (τ.im + |v.im|) hτ 0).mul_left
        (8 * Real.pi * Real.exp (2 * Real.pi * U₀))
      refine hs0.congr fun k ↦ ?_
      dsimp only [tailU]; simp only [pow_zero, one_mul, Int.cast_abs, sq_abs]
    have hfin : ({k : ℤ | k.natAbs ≤ K} : Set ℤ).Finite :=
      (Set.finite_Icc (-(K : ℤ)) (K : ℤ)).subset fun k hk ↦ by
        change k.natAbs ≤ K at hk; simp only [mem_Icc]; omega
    have hcompl : ({k : ℤ | K < k.natAbs} : Set ℤ)ᶜ = {k : ℤ | k.natAbs ≤ K} := by ext k; simp
    refine Summable.of_norm_bounded_eventually htail_summ ?_
    filter_upwards [Filter.mem_cofinite.mpr (by rw [hcompl]; exact hfin)] with k hk
    change K < k.natAbs at hk; have hnot : ¬ k.natAbs ≤ K := not_le.mpr hk
    have hpi : 0 < Real.pi := Real.pi_pos
    simp only [bound, dite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), Real.norm_eq_abs]
    rw [abs_of_nonneg (by dsimp only [tailU]; positivity)]
  have hg0_summ : Summable (fun k : ℤ ↦ g k u₀) :=
    summable_appellLerchA1Term_of_im_pos hτ
  have htsum_diff : DifferentiableAt ℂ (fun u : ℂ ↦ ∑' k : ℤ, g k u) u₀ :=
    (hasDerivAt_tsum_of_isPreconnected hbound_summ Metric.isOpen_ball
      (convex_ball u₀ r).isPreconnected
      (fun k u hu ↦ hg_deriv k u (Metric.ball_subset_closedBall hu))
      (fun k u hu ↦ by
        have hu' := Metric.ball_subset_closedBall hu; dsimp only [bound]; split_ifs with hk
        · exact hM k hk u hu'
        · exact htail_bound k (not_le.mp hk) u hu')
      (Metric.mem_ball_self hr) hg0_summ (Metric.mem_ball_self hr)).differentiableAt
  exact (by fun_prop :
    DifferentiableAt ℂ (fun u : ℂ ↦ Complex.exp (Real.pi * I * (u + v))) u₀).mul htsum_diff

/-- Proposition 3.2 (`\label{prop:gen}`, `\label{vgeneral}`, Eq. (12), `paperR1.tex`,
lines 340–350; `arXiv:2607.07889v2`): for $t > 0$ and $z, v \in \mathbb{C}$ away from the
Appell--Lerch pole lattices,
$$\frac{i}{2} \vartheta_1\left(v\pi; \frac{it}{2\pi}\right) g(z, t) =
A_1\left(v + \frac{iz}{2\pi}, v; \frac{it}{2\pi}\right) +
\frac{2\pi i}{t} e^{-\frac{z^2}{2t} - \frac{2\pi^2 v^2}{t}}
A_1\left(\frac{z}{t} + \frac{2\pi v}{it}, \frac{2\pi v}{it}; \frac{2\pi i}{t}\right).$$ -/
theorem coshGaussianIntegral_appellLerch_general {t : ℝ} (ht : 0 < t) (z v : ℂ)
    (hv₁ : ∀ k : ℤ,
      Complex.exp (2 * Real.pi * I *
        ((k : ℂ) * (I * (t : ℂ) / (2 * Real.pi)) + (v + I * z / (2 * Real.pi)))) ≠ 1) :
    (I / 2) * jacobiTheta1 (v * Real.pi) (I * (t : ℂ) / (2 * Real.pi)) *
        coshGaussianIntegral z t =
      appellLerchA1 (v + I * z / (2 * Real.pi)) v (I * (t : ℂ) / (2 * Real.pi)) +
      (2 * Real.pi * I / (t : ℂ)) *
        Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - 2 * Real.pi ^ 2 * v ^ 2 / (t : ℂ)) *
        appellLerchA1 (z / (t : ℂ) + 2 * Real.pi * v / (I * (t : ℂ)))
          (2 * Real.pi * v / (I * (t : ℂ))) (2 * Real.pi * I / (t : ℂ)) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let τ : ℂ := I * (t : ℂ) / (2 * Real.pi)
  have hτ : 0 < τ.im := by
    have : τ = ((t / (2 * Real.pi) : ℝ) : ℂ) * I := by dsimp only [τ]; push_cast; ring
    rw [this, Complex.mul_I_im, Complex.ofReal_re]; positivity
  have hinv_im : 0 < (-1 / τ).im := by
    have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hτ (Complex.normSq_pos.mpr hτ0)
  let ψ : ℂ → ℂ := fun ζ ↦
    appellLerchA1 (v + I * ζ / (2 * Real.pi)) v τ -
      (1 / τ) * Complex.exp (Real.pi * I / τ * ((I * ζ / (2 * Real.pi)) ^ 2 - v ^ 2)) *
        appellLerchA1 ((v + I * ζ / (2 * Real.pi)) / τ) (v / τ) (-1 / τ) -
      (I / 2) * jacobiTheta1 (v * Real.pi) τ *
        ModularForm.mordellIntegral (I * ζ / (2 * Real.pi)) ⟨τ, hτ⟩
  have hψ_at_ne : ∀ ζ : ℂ,
      (∀ k : ℤ,
        Complex.exp (2 * Real.pi * I * ((k : ℂ) * τ + (v + I * ζ / (2 * Real.pi)))) ≠ 1) →
      jacobiTheta2 (I * ζ / 2) τ ≠ 0 → ψ ζ = 0 := by
    intro ζ hζ_np hth2
    obtain ⟨hv₀_np, h0⟩ := coshGaussianIntegral_appellLerch_at_choice1_pi ht ζ
    have hth_v₀ : jacobiTheta1 ((-I * ζ / (2 * Real.pi) + 1 / 2) * Real.pi) τ ≠ 0 := by
      have harg : (-I * ζ / (2 * Real.pi) + 1 / 2) * Real.pi = -(I * ζ / 2) + Real.pi / 2 := by
        field_simp [hpi0]
      rw [harg, jacobiTheta1_add_pi_div_two, jacobiTheta2_neg_left]; exact hth2
    exact appellLerch_mordell_identity_of_anchor hτ hv₀_np h0 hth_v₀ v fun ⟨k, hk⟩ ↦ hζ_np k hk
  have hψ_zero : ψ z = 0 := by
    let w₀ : ℂ := I * z / (2 * Real.pi)
    have hnp_w₀ : ¬ isAppellPole v τ w₀ := fun ⟨k, hk⟩ ↦
      hv₁ k (by convert hk using 3; ring)
    obtain ⟨r_w, hrw0, hrw⟩ := Metric.isOpen_iff.mp
      (isClosed_isAppellPole (w := v) hτ).isOpen_compl w₀ hnp_w₀
    have hcont_ψ : ContinuousAt ψ z := by
      have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
      have hd1 : DifferentiableAt ℂ (fun ζ : ℂ ↦
          appellLerchA1 (v + I * ζ / (2 * Real.pi)) v τ) z := by
        have heq : (fun ζ : ℂ ↦ appellLerchA1 (v + I * ζ / (2 * Real.pi)) v τ) =
            (fun u : ℂ ↦ appellLerchA1 (u + v) v τ) ∘ (fun ζ : ℂ ↦ I * ζ / (2 * Real.pi)) := by
          ext ζ; simp [add_comm]
        rw [heq]; exact (differentiableAt_appellLerchA1_fst hτ hnp_w₀).comp z (by fun_prop)
      have hd2 : DifferentiableAt ℂ (fun ζ : ℂ ↦
          (1 / τ) * Complex.exp (Real.pi * I / τ * ((I * ζ / (2 * Real.pi)) ^ 2 - v ^ 2)) *
            appellLerchA1 ((v + I * ζ / (2 * Real.pi)) / τ) (v / τ) (-1 / τ)) z := by
        have hnp_w₀' : ¬ isAppellPole (v / τ) (-1 / τ) (w₀ / τ) :=
          mt (isAppellPole_inv_tau_iff hτ0).mp hnp_w₀
        have heq :
            (fun ζ : ℂ ↦ appellLerchA1 ((v + I * ζ / (2 * Real.pi)) / τ) (v / τ) (-1 / τ)) =
            (fun u : ℂ ↦ appellLerchA1 (u + v / τ) (v / τ) (-1 / τ)) ∘
              (fun ζ : ℂ ↦ (I * ζ / (2 * Real.pi)) / τ) := by
          ext ζ; simp [add_div, add_comm]
        refine (by fun_prop : DifferentiableAt ℂ (fun ζ : ℂ ↦
          (1 / τ) * Complex.exp (Real.pi * I / τ * ((I * ζ / (2 * Real.pi)) ^ 2 - v ^ 2))) z).mul ?_
        rw [heq]; exact (differentiableAt_appellLerchA1_fst hinv_im hnp_w₀').comp z (by fun_prop)
      have hc3 : ContinuousAt (fun ζ : ℂ ↦
          (I / 2) * jacobiTheta1 (v * Real.pi) τ *
            ModularForm.mordellIntegral (I * ζ / (2 * Real.pi)) ⟨τ, hτ⟩) z := by
        have heq : (fun ζ : ℂ ↦ (I / 2) * jacobiTheta1 (v * Real.pi) τ *
            ModularForm.mordellIntegral (I * ζ / (2 * Real.pi)) ⟨τ, hτ⟩) =
            fun ζ : ℂ ↦ (I / 2) * jacobiTheta1 (v * Real.pi) τ *
              coshGaussianIntegral ζ t := by
          ext ζ
          exact congrArg ((I / 2) * jacobiTheta1 (v * Real.pi) τ * ·)
            (coshGaussianIntegral_eq_mordellIntegral_imag_half ht ζ).symm
        rw [heq]
        have hcont_g : ContinuousAt (fun ζ : ℂ ↦ coshGaussianIntegral ζ t) z := by
          have heq_int : (fun ζ : ℂ ↦ coshGaussianIntegral ζ t) =
              fun ζ : ℂ ↦ ∫ ω : ℝ, Complex.exp (-(1 / 2 : ℂ) * (ω : ℂ) ^ 2 * t +
                I * (ω : ℂ) * ζ) * (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹ := by
            ext ζ; exact coshGaussianIntegral_eq_integral_inv_cosh_pi ht ζ
          rw [heq_int]
          let B : ℝ := (|z.im| + 1) ^ 2 / (2 * t)
          refine continuousAt_of_dominated
            (bound := fun ω : ℝ ↦ (2 * Real.exp B) * Real.exp (-Real.pi * |ω|))
            (eventually_of_mem (Metric.ball_mem_nhds z zero_lt_one) fun _ _ ↦ by fun_prop)
            (eventually_of_mem (Metric.ball_mem_nhds z zero_lt_one) fun ζ hζ ↦
              ae_of_all _ fun ω ↦ ?_)
            ((integrable_exp_neg_mul_abs Real.pi_pos).const_mul _)
            (ae_of_all _ fun ω ↦ by fun_prop)
          rw [Metric.mem_ball, dist_eq_norm] at hζ
          have hzim : |ζ.im| ≤ |z.im| + 1 := by
            have h1 : |(ζ - z).im| ≤ 1 := (Complex.abs_im_le_norm (ζ - z)).trans hζ.le
            have h2 : ζ.im = (ζ - z).im + z.im := by simp
            rw [h2]; linarith [abs_add_le (ζ - z).im z.im, abs_le.mp h1]
          have hnorm_e : ‖Complex.exp (-(1 / 2 : ℂ) * (ω : ℂ) ^ 2 * t + I * (ω : ℂ) * ζ)‖ =
              Real.exp (-(1 / 2) * ω ^ 2 * t - ω * ζ.im) := by
            rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, sq]; ring
          rw [norm_mul, hnorm_e]
          have hexp_le : -(1 / 2) * ω ^ 2 * t - ω * ζ.im ≤ B := by
            have hsq : 0 ≤ (|ω| * t - (|z.im| + 1)) ^ 2 / (2 * t) := by positivity
            have hprod : -ω * ζ.im ≤ |ω| * (|z.im| + 1) := by
              calc -ω * ζ.im ≤ |-ω * ζ.im| := le_abs_self _
                _ = |ω| * |ζ.im| := by rw [abs_mul, abs_neg]
                _ ≤ |ω| * (|z.im| + 1) := mul_le_mul_of_nonneg_left hzim (abs_nonneg ω)
            have hid : |ω| * (|z.im| + 1) - (1 / 2) * ω ^ 2 * t =
                B - (|ω| * t - (|z.im| + 1)) ^ 2 / (2 * t) := by
              dsimp only [B]; rw [← sq_abs ω]; field_simp [ht.ne']; ring
            linarith
          calc Real.exp (-(1 / 2) * ω ^ 2 * t - ω * ζ.im) *
                ‖(Complex.cosh (Real.pi * (ω : ℂ)))⁻¹‖
              ≤ Real.exp B * (2 * Real.exp (-Real.pi * |ω|)) :=
                mul_le_mul (Real.exp_le_exp.mpr hexp_le) (norm_inv_cosh_pi_le ω)
                  (norm_nonneg _) (by positivity)
            _ = (2 * Real.exp B) * Real.exp (-Real.pi * |ω|) := by ring
        exact continuousAt_const.mul hcont_g
      exact (hd1.continuousAt.sub hd2.continuousAt).sub hc3
    have hth2_ana : AnalyticAt ℂ (fun ζ : ℂ ↦ jacobiTheta2 (I * ζ / 2) τ) z := by
      have hd : Differentiable ℂ (fun ζ : ℂ ↦ jacobiTheta2 (I * ζ / 2) τ) := by
        intro ζ; unfold jacobiTheta2
        have hth : DifferentiableAt ℂ
            (fun u : ℂ ↦ jacobiTheta₂ (I * u / 2 / Real.pi + τ / 2) τ) ζ :=
          DifferentiableAt.comp (g := fun u : ℂ ↦ jacobiTheta₂ u τ)
            (f := fun u : ℂ ↦ I * u / 2 / Real.pi + τ / 2) ζ
            (differentiableAt_jacobiTheta₂_fst _ hτ) (by fun_prop)
        exact (by fun_prop : DifferentiableAt ℂ (fun u : ℂ ↦
          Complex.exp (Real.pi * I * τ / 4 + I * (I * u / 2))) ζ).mul hth
      exact Differentiable.analyticAt hd z
    have hth2_ne_punct : ∀ᶠ ζ in 𝓝[≠] z, jacobiTheta2 (I * ζ / 2) τ ≠ 0 := by
      rcases AnalyticAt.eventually_eq_zero_or_eventually_ne_zero hth2_ana with hz | hne
      · have h0_eq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (fun ζ _ ↦ by
            unfold jacobiTheta2
            have hth : AnalyticAt ℂ
                (fun u : ℂ ↦ jacobiTheta₂ (I * u / 2 / Real.pi + τ / 2) τ) ζ :=
              Differentiable.analyticAt
                (fun w : ℂ ↦ DifferentiableAt.comp (g := fun u : ℂ ↦ jacobiTheta₂ u τ)
                  (f := fun u : ℂ ↦ I * u / 2 / Real.pi + τ / 2) w
                  (differentiableAt_jacobiTheta₂_fst _ hτ) (by fun_prop)) ζ
            exact (by fun_prop : AnalyticAt ℂ (fun u : ℂ ↦
              Complex.exp (Real.pi * I * τ / 4 + I * (I * u / 2))) ζ).mul hth)
          isPreconnected_univ (mem_univ z) hz (mem_univ 0)
        simp only [mul_zero, zero_div, Pi.zero_apply] at h0_eq
        exact False.elim (jacobiTheta2_imag_half_ne_zero ht 0 (by simpa [τ] using h0_eq))
      · exact hne
    have hmap_w : Tendsto (fun ζ : ℂ ↦ I * ζ / (2 * Real.pi)) (𝓝[≠] z) (𝓝 w₀) :=
      (by fun_prop : ContinuousAt (fun ζ : ℂ ↦ I * ζ / (2 * Real.pi)) z).tendsto.mono_left
        nhdsWithin_le_nhds
    have hev_zero : ψ =ᶠ[𝓝[≠] z] 0 := by
      filter_upwards [hth2_ne_punct, hmap_w (Metric.ball_mem_nhds w₀ hrw0)] with ζ hth2 hw_ball
      refine hψ_at_ne ζ (fun k hk ↦ hrw hw_ball ⟨k, ?_⟩) hth2
      convert hk using 3; ring
    exact tendsto_nhds_unique (hcont_ψ.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' hev_zero.symm)
  dsimp only [ψ] at hψ_zero
  have hm : ModularForm.mordellIntegral (I * z / (2 * Real.pi)) ⟨τ, hτ⟩ =
      coshGaussianIntegral z t :=
    (coshGaussianIntegral_eq_mordellIntegral_imag_half ht z).symm
  rw [hm] at hψ_zero
  have htau_inv : -1 / τ = 2 * Real.pi * I / (t : ℂ) := by
    dsimp only [τ]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring_nf; simp
  have hpref_inv : -(1 / τ) = 2 * Real.pi * I / (t : ℂ) := by
    dsimp only [τ]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring_nf; simp
  have hexp_inv :
      Complex.exp (Real.pi * I / τ * ((I * z / (2 * Real.pi)) ^ 2 - v ^ 2)) =
      Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - 2 * Real.pi ^ 2 * v ^ 2 / (t : ℂ)) := by
    congr 1; dsimp only [τ]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring_nf; simp
  have harg_u' : (v + I * z / (2 * Real.pi)) / τ =
      z / (t : ℂ) + 2 * Real.pi * v / (I * (t : ℂ)) := by
    dsimp only [τ]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring
  have harg_v' : v / τ = 2 * Real.pi * v / (I * (t : ℂ)) := by
    dsimp only [τ]; field_simp [ht0, hpi0, Complex.I_ne_zero]
  rw [htau_inv, hexp_inv, harg_u', harg_v'] at hψ_zero
  have hid' : appellLerchA1 (v + I * z / (2 * Real.pi)) v τ +
      (-(1 / τ)) * Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - 2 * Real.pi ^ 2 * v ^ 2 / (t : ℂ)) *
        appellLerchA1 (z / (t : ℂ) + 2 * Real.pi * v / (I * (t : ℂ)))
          (2 * Real.pi * v / (I * (t : ℂ))) (2 * Real.pi * I / (t : ℂ)) =
      (I / 2) * jacobiTheta1 (v * Real.pi) τ * coshGaussianIntegral z t := by
    linear_combination hψ_zero
  rw [hpref_inv] at hid'; exact hid'.symm

/-! ### Specializations of Remark 3.1 (`\label{choice1}`, `\label{choice2}`) -/

/-- Remark 3.1(i), first specialization (`\label{choice1}`, Eq. (15) with $C = i\pi$, i.e.
$v = -\frac{i}{2\pi}(z + i\pi) = -\frac{iz}{2\pi} + \frac{1}{2}$; `paperR1.tex`, lines 389,
393–396, 437–442; `arXiv:2607.07889v2`): substituting $v = -\frac{iz}{2\pi} + \frac{1}{2}$ into
Eq. (12) (`\label{vgeneral}`) reproduces Proposition 3.1(ii) (`\label{PoissonTheta2}`, Eq. (10)). -/
theorem appellLerch_choice1_pi {t : ℝ} (ht : 0 < t) (z : ℂ) :
    jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) * coshGaussianIntegral z t =
      (4 * Real.pi / (t : ℂ)) * (∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * z) *
        (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 - 1 / 4)) /
          (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ) - 1))))) +
      2 * (∑' n : ℤ, Complex.exp ((n : ℂ) * z) *
        (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ))) /
          (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ)))))) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let τ : ℂ := I * (t : ℂ) / (2 * Real.pi)
  let v : ℂ := -I * z / (2 * Real.pi) + 1 / 2
  have hv_sum : v + I * z / (2 * Real.pi) = 1 / 2 := by dsimp only [v]; ring
  have hz₁ : ∀ k : ℤ,
      Complex.exp (2 * Real.pi * I *
        ((k : ℂ) * (I * (t : ℂ) / (2 * Real.pi)) + (v + I * z / (2 * Real.pi)))) ≠ 1 := by
    intro k hk
    rw [hv_sum] at hk
    have hsplit : 2 * Real.pi * I * ((k : ℂ) * (I * (t : ℂ) / (2 * Real.pi)) + 1 / 2) =
        ((-(k : ℝ) * t : ℝ) : ℂ) + Real.pi * I := by
      push_cast; field_simp [hpi0]; ring_nf; simp [Complex.I_sq]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp] at hk
    have hre := congrArg Complex.re hk
    simp only [mul_neg_one, Complex.neg_re, Complex.ofReal_re, Complex.one_re] at hre
    linarith [Real.exp_pos (-(k : ℝ) * t)]
  have hgen := coshGaussianIntegral_appellLerch_general ht z v hz₁
  have htheta : jacobiTheta1 (v * Real.pi) τ = jacobiTheta2 (I * z / 2) τ := by
    have harg : v * Real.pi = -(I * z / 2) + Real.pi / 2 := by dsimp only [v]; field_simp [hpi0]
    rw [harg, jacobiTheta1_add_pi_div_two, jacobiTheta2_neg_left]
  dsimp only [τ] at htheta
  rw [htheta] at hgen
  have hmul := congrArg (fun x : ℂ ↦ (-2 * I) * x) hgen
  have hlhs : (-2 * I) * ((I / 2) * jacobiTheta2 (I * z / 2) τ * coshGaussianIntegral z t) =
      jacobiTheta2 (I * z / 2) τ * coshGaussianIntegral z t := by
    calc _ = -(I * I) * (jacobiTheta2 (I * z / 2) τ * coshGaussianIntegral z t) := by ring
      _ = _ := by simp [Complex.I_mul_I]
  have hrhs1 : (-2 * I) * appellLerchA1 (v + I * z / (2 * Real.pi)) v τ =
      2 * (∑' n : ℤ, Complex.exp ((n : ℂ) * z) *
        (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ))) /
          (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ)))))) := by
    rw [hv_sum]; unfold appellLerchA1
    have hpref : (-2 * I) * Complex.exp (Real.pi * I * (1 / 2 : ℂ)) = 2 := by
      have : Real.pi * I * (1 / 2 : ℂ) = Real.pi / 2 * I := by ring
      rw [this, Complex.exp_pi_div_two_mul_I]
      calc (-2 * I) * I = -(I * I) * 2 := by ring
        _ = 2 := by simp [Complex.I_mul_I]
    rw [← mul_assoc, hpref]; congr 1; refine tsum_congr fun k ↦ ?_; unfold appellLerchA1Term
    have hnum_exp : Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) +
        2 * Real.pi * I * (k : ℂ) * v) = (-1 : ℂ) ^ k * Complex.exp ((k : ℂ) * z) *
          Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((k : ℂ) ^ 2 + (k : ℂ))) := by
      rw [← exp_int_pi_I, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; dsimp only [τ, v]; field_simp [hpi0, Complex.I_ne_zero]; ring_nf; simp; ring
    have hden_exp :
        Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (1 / 2 : ℂ)) =
          -Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (k : ℂ))) := by
      have hsplit : 2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (1 / 2 : ℂ) =
          -(1 / 2 : ℂ) * (t : ℂ) * (2 * (k : ℂ)) + Real.pi * I := by
        dsimp only [τ]; field_simp [hpi0]; ring_nf; simp; ring
      rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [hnum_exp, hden_exp, mul_assoc ((-1 : ℂ) ^ k), appellLerch_neg_one_div_add, mul_div_assoc]
  have hrhs2 : (-2 * I) * ((2 * Real.pi * I / (t : ℂ)) *
      Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - 2 * Real.pi ^ 2 * v ^ 2 / (t : ℂ)) *
      appellLerchA1 (z / (t : ℂ) + 2 * Real.pi * v / (I * (t : ℂ)))
        (2 * Real.pi * v / (I * (t : ℂ))) (2 * Real.pi * I / (t : ℂ))) =
      (4 * Real.pi / (t : ℂ)) * (∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * z) *
        (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 - 1 / 4)) /
          (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ) - 1))))) := by
    unfold appellLerchA1
    have hpref : (-2 * I) * ((2 * Real.pi * I / (t : ℂ)) *
        Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - 2 * Real.pi ^ 2 * v ^ 2 / (t : ℂ)) *
        Complex.exp (Real.pi * I * (z / (t : ℂ) + 2 * Real.pi * v / (I * (t : ℂ))))) =
        (4 * Real.pi / (t : ℂ)) *
          Complex.exp (Real.pi * I * z / (t : ℂ) + Real.pi ^ 2 / (2 * (t : ℂ))) := by
      have hi : (-2 * I) * (2 * Real.pi * I / (t : ℂ)) = 4 * Real.pi / (t : ℂ) := by
        calc _ = -(I * I) * (4 * Real.pi / (t : ℂ)) := by ring
          _ = 4 * Real.pi / (t : ℂ) := by simp [Complex.I_mul_I]
      rw [← mul_assoc, ← mul_assoc, hi, mul_assoc (4 * Real.pi / (t : ℂ)), ← Complex.exp_add]
      congr 2; dsimp only [v]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring_nf; simp
    have hassoc : ∀ a b c d : ℂ, a * (b * (c * d)) = (a * (b * c)) * d := fun _ _ _ _ ↦ by ring
    rw [hassoc, hpref, mul_assoc (4 * Real.pi / (t : ℂ)), ← tsum_mul_left]
    congr 1; refine tsum_congr fun k ↦ ?_; unfold appellLerchA1Term
    have hnum_exp : Complex.exp (Real.pi * I * z / (t : ℂ) + Real.pi ^ 2 / (2 * (t : ℂ))) *
        Complex.exp (Real.pi * I * (2 * Real.pi * I / (t : ℂ)) * ((k : ℂ) ^ 2 + (k : ℂ)) +
          2 * Real.pi * I * (k : ℂ) * (2 * Real.pi * v / (I * (t : ℂ)))) =
        Complex.exp (-2 * Real.pi * I / (t : ℂ) * ((k : ℂ) - 1 / 2) * z) *
          Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((k : ℂ) ^ 2 - 1 / 4)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; dsimp only [v]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring_nf; simp; ring
    have hden_exp : Complex.exp (2 * Real.pi * I * (k : ℂ) * (2 * Real.pi * I / (t : ℂ)) +
        2 * Real.pi * I * (z / (t : ℂ) + 2 * Real.pi * v / (I * (t : ℂ)))) =
        Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (k : ℂ) - 1)) := by
      congr 1; dsimp only [v]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring_nf; simp; ring
    rw [hden_exp, mul_neg_one_zpow_div, hnum_exp]; ring
  dsimp only [τ] at hlhs hrhs1
  rw [hlhs, mul_add, hrhs1, hrhs2] at hmul
  rw [hmul, add_comm]

/-- Remark 3.1(i), second specialization (`\label{choice1}`, Eq. (15) with $C = \frac{1}{2}t$,
i.e. $v = -\frac{i}{2\pi}(z + \frac{1}{2}t)$; `paperR1.tex`, lines 389, 393–396;
`arXiv:2607.07889v2`): substituting $v = -\frac{i}{2\pi}(z + \frac{1}{2}t)$ into Eq. (12)
(`\label{vgeneral}`) reproduces Proposition 3.1(i) (`\label{PoissonTheta4}`, Eq. (9)). -/
theorem appellLerch_choice1_half_t {t : ℝ} (ht : 0 < t) (z : ℂ) :
    jacobiTheta4 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) * coshGaussianIntegral z t =
      2 * (∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (((n : ℂ) - 1 / 2) * z) *
        (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 - 1 / 4)) /
          (1 - Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ) - 1))))) +
      (4 * Real.pi / (t : ℂ)) * (∑' n : ℤ,
        Complex.exp (2 * Real.pi * I * (n : ℂ) * z / t) *
          (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 + (n : ℂ))) /
            (1 + Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ)))))) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let τ : ℂ := I * (t : ℂ) / (2 * Real.pi)
  let v : ℂ := -I * (z + (t : ℂ) / 2) / (2 * Real.pi)
  have hv_sum : v + I * z / (2 * Real.pi) = -I * (t : ℂ) / (4 * Real.pi) := by
    dsimp only [v]; ring
  have hz₁ : ∀ k : ℤ,
      Complex.exp (2 * Real.pi * I *
        ((k : ℂ) * (I * (t : ℂ) / (2 * Real.pi)) + (v + I * z / (2 * Real.pi)))) ≠ 1 := by
    intro k hk
    rw [hv_sum] at hk
    have hsplit : 2 * Real.pi * I *
        ((k : ℂ) * (I * (t : ℂ) / (2 * Real.pi)) + (-I * (t : ℂ) / (4 * Real.pi))) =
        (((-((k : ℝ) - 1 / 2) * t : ℝ) : ℂ)) := by
      push_cast; field_simp [hpi0]; ring_nf; simp [Complex.I_sq]; ring
    rw [hsplit, ← Complex.ofReal_exp] at hk
    have hre := Complex.ofReal_injective (hk.trans Complex.ofReal_one.symm)
    rw [Real.exp_eq_one_iff] at hre
    have hkh : (k : ℝ) - 1 / 2 = 0 := by
      rcases mul_eq_zero.mp hre with h | h
      · linarith
      · exact absurd h ht.ne'
    have h2k : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : 2 * (k : ℝ) = 1)
    omega
  have hgen := coshGaussianIntegral_appellLerch_general ht z v hz₁
  have htheta : (I / 2) * jacobiTheta1 (v * Real.pi) τ =
      (1 / 2 : ℂ) * Complex.exp (z / 2 + (t : ℂ) / 8) * jacobiTheta4 (I * z / 2) τ := by
    rw [← jacobiTheta4_neg_left (I * z / 2) τ]
    unfold jacobiTheta1 jacobiTheta4
    have harg : v * Real.pi / Real.pi + τ / 2 + 1 / 2 = -(I * z / 2) / Real.pi + 1 / 2 := by
      dsimp only [v, τ]; field_simp [hpi0]; ring
    rw [harg]
    have hexp : (I / 2) * (-I * Complex.exp (Real.pi * I * τ / 4 + I * (v * Real.pi))) =
        (1 / 2 : ℂ) * Complex.exp (z / 2 + (t : ℂ) / 8) := by
      have hi : (I / 2) * (-I) = 1 / 2 := by
        calc (I / 2) * (-I) = -(I * I) / 2 := by ring
          _ = 1 / 2 := by simp [Complex.I_mul_I]
      have harg_e : Real.pi * I * τ / 4 + I * (v * Real.pi) = z / 2 + (t : ℂ) / 8 := by
        dsimp only [v, τ]; field_simp [hpi0]; ring_nf; simp [Complex.I_sq]
      rw [← mul_assoc, hi, harg_e]
    rw [← mul_assoc, hexp]
  dsimp only [τ] at htheta
  rw [htheta] at hgen
  have hmul := congrArg (fun x : ℂ ↦ 2 * Complex.exp (-z / 2 - (t : ℂ) / 8) * x) hgen
  have hlhs : 2 * Complex.exp (-z / 2 - (t : ℂ) / 8) *
      ((1 / 2 : ℂ) * Complex.exp (z / 2 + (t : ℂ) / 8) * jacobiTheta4 (I * z / 2) τ *
        coshGaussianIntegral z t) =
      jacobiTheta4 (I * z / 2) τ * coshGaussianIntegral z t := by
    have hexp_c : Complex.exp (-z / 2 - (t : ℂ) / 8) *
        Complex.exp (z / 2 + (t : ℂ) / 8) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
    calc _ = (Complex.exp (-z / 2 - (t : ℂ) / 8) * Complex.exp (z / 2 + (t : ℂ) / 8)) *
          (jacobiTheta4 (I * z / 2) τ * coshGaussianIntegral z t) := by ring
      _ = _ := by rw [hexp_c, one_mul]
  have hrhs1 : 2 * Complex.exp (-z / 2 - (t : ℂ) / 8) *
      appellLerchA1 (v + I * z / (2 * Real.pi)) v τ =
      2 * (∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (((n : ℂ) - 1 / 2) * z) *
        (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 - 1 / 4)) /
          (1 - Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ) - 1))))) := by
    rw [hv_sum]; unfold appellLerchA1
    have hpref : 2 * Complex.exp (-z / 2 - (t : ℂ) / 8) *
        Complex.exp (Real.pi * I * (-I * (t : ℂ) / (4 * Real.pi))) =
        2 * Complex.exp (-z / 2 + (t : ℂ) / 8) := by
      rw [mul_assoc 2, ← Complex.exp_add]
      congr 2; field_simp [hpi0]; ring_nf; simp [Complex.I_sq]; ring
    rw [← mul_assoc, hpref, mul_assoc 2, ← tsum_mul_left]
    congr 1; refine tsum_congr fun k ↦ ?_; unfold appellLerchA1Term
    have hnum_exp : Complex.exp (-z / 2 + (t : ℂ) / 8) *
        Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) +
          2 * Real.pi * I * (k : ℂ) * v) =
        Complex.exp (((k : ℂ) - 1 / 2) * z) *
          Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((k : ℂ) ^ 2 - 1 / 4)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; dsimp only [τ, v]; field_simp [hpi0]; ring_nf; simp [Complex.I_sq]; ring
    have hden_exp : Complex.exp (2 * Real.pi * I * (k : ℂ) * τ +
        2 * Real.pi * I * (-I * (t : ℂ) / (4 * Real.pi))) =
        Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (k : ℂ) - 1)) := by
      congr 1; dsimp only [τ]; field_simp [hpi0]; ring_nf; simp [Complex.I_sq]; ring
    rw [hden_exp, mul_neg_one_zpow_div, hnum_exp]; ring
  have hrhs2 : 2 * Complex.exp (-z / 2 - (t : ℂ) / 8) * ((2 * Real.pi * I / (t : ℂ)) *
      Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - 2 * Real.pi ^ 2 * v ^ 2 / (t : ℂ)) *
      appellLerchA1 (z / (t : ℂ) + 2 * Real.pi * v / (I * (t : ℂ)))
        (2 * Real.pi * v / (I * (t : ℂ))) (2 * Real.pi * I / (t : ℂ))) =
      (4 * Real.pi / (t : ℂ)) * (∑' n : ℤ,
        Complex.exp (2 * Real.pi * I * (n : ℂ) * z / t) *
          (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 + (n : ℂ))) /
            (1 + Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ)))))) := by
    have harg_u : z / (t : ℂ) + 2 * Real.pi * v / (I * (t : ℂ)) = -(1 / 2 : ℂ) := by
      dsimp only [v]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring
    have harg_v : 2 * Real.pi * v / (I * (t : ℂ)) = -z / (t : ℂ) - 1 / 2 := by
      dsimp only [v]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring
    rw [harg_u, harg_v]; unfold appellLerchA1
    have hpref : (2 * Complex.exp (-z / 2 - (t : ℂ) / 8)) * ((2 * Real.pi * I / (t : ℂ)) *
        Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - 2 * Real.pi ^ 2 * v ^ 2 / (t : ℂ)) *
        Complex.exp (Real.pi * I * -(1 / 2 : ℂ))) = 4 * Real.pi / (t : ℂ) := by
      have hexp_c : Complex.exp (-z / 2 - (t : ℂ) / 8) *
          Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - 2 * Real.pi ^ 2 * v ^ 2 / (t : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        have hzero : (-z / 2 - (t : ℂ) / 8) +
            (-z ^ 2 / (2 * (t : ℂ)) - 2 * Real.pi ^ 2 * v ^ 2 / (t : ℂ)) = 0 := by
          dsimp only [v]; field_simp [ht0, hpi0]; ring_nf; simp [Complex.I_sq]
        rw [hzero, Complex.exp_zero]
      have hexp_half : Complex.exp (Real.pi * I * -(1 / 2 : ℂ)) = -I := by
        have : Real.pi * I * -(1 / 2 : ℂ) = -(Real.pi / 2 * I) := by ring
        rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
      rw [hexp_half]
      calc (2 * Complex.exp (-z / 2 - (t : ℂ) / 8)) * ((2 * Real.pi * I / (t : ℂ)) *
            Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - 2 * Real.pi ^ 2 * v ^ 2 / (t : ℂ)) * (-I))
          = (4 * Real.pi / (t : ℂ)) * (-(I * I)) *
              (Complex.exp (-z / 2 - (t : ℂ) / 8) *
                Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - 2 * Real.pi ^ 2 * v ^ 2 / (t : ℂ))) := by
            ring
        _ = 4 * Real.pi / (t : ℂ) := by rw [hexp_c]; simp [Complex.I_mul_I]
    have hassoc : ∀ a b c d : ℂ, a * (b * (c * d)) = (a * (b * c)) * d := fun _ _ _ _ ↦ by ring
    rw [hassoc, hpref, ← (Equiv.neg ℤ).tsum_eq]
    congr 1; refine tsum_congr fun n ↦ ?_; unfold appellLerchA1Term
    simp only [Equiv.neg_apply, Int.cast_neg]
    have hneg_one_neg : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    have hexp_factor : Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ))) ≠ 0 :=
      Complex.exp_ne_zero _
    have hpiI2 : (Real.pi : ℂ) * I * (2 * Real.pi * I / (t : ℂ)) =
        -(2 * Real.pi ^ 2 / (t : ℂ)) := by
      calc _ = (I * I) * (2 * Real.pi ^ 2 / (t : ℂ)) := by ring
        _ = _ := by simp [Complex.I_mul_I]
    have hnum_exp :
        Complex.exp (Real.pi * I * (2 * Real.pi * I / (t : ℂ)) * ((-(n : ℂ)) ^ 2 + -(n : ℂ)) +
            2 * Real.pi * I * -(n : ℂ) * (-z / (t : ℂ) - 1 / 2)) *
          Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ))) =
        (-1 : ℂ) ^ n * Complex.exp (2 * Real.pi * I * (n : ℂ) * z / t) *
          Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 + (n : ℂ))) := by
      rw [hpiI2, ← exp_int_pi_I, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    have hden_exp :
        Complex.exp (2 * Real.pi * I * -(n : ℂ) * (2 * Real.pi * I / (t : ℂ)) +
          2 * Real.pi * I * -(1 / 2 : ℂ)) =
          -(Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ))))⁻¹ := by
      have hsplit : 2 * Real.pi * I * -(n : ℂ) * (2 * Real.pi * I / (t : ℂ)) +
          2 * Real.pi * I * -(1 / 2 : ℂ) =
          -(-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ))) - Real.pi * I := by
        calc 2 * Real.pi * I * -(n : ℂ) * (2 * Real.pi * I / (t : ℂ)) +
              2 * Real.pi * I * -(1 / 2 : ℂ)
            = -(2 * (n : ℂ)) * (Real.pi * I * (2 * Real.pi * I / (t : ℂ))) - Real.pi * I := by ring
          _ = _ := by rw [hpiI2]; ring
      rw [hsplit, Complex.exp_sub, Complex.exp_pi_mul_I, Complex.exp_neg]; ring
    have hfrac :
        Complex.exp (Real.pi * I * (2 * Real.pi * I / (t : ℂ)) * ((-(n : ℂ)) ^ 2 + -(n : ℂ)) +
            2 * Real.pi * I * -(n : ℂ) * (-z / (t : ℂ) - 1 / 2)) /
          (1 - Complex.exp (2 * Real.pi * I * -(n : ℂ) * (2 * Real.pi * I / (t : ℂ)) +
            2 * Real.pi * I * -(1 / 2 : ℂ))) =
        ((-1 : ℂ) ^ n * Complex.exp (2 * Real.pi * I * (n : ℂ) * z / t) *
            Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 + (n : ℂ)))) /
          (1 + Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ)))) := by
      rw [hden_exp, sub_neg_eq_add]
      have hmul_den :
          (1 + (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ))))⁻¹) *
            Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ))) =
          1 + Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ))) := by
        rw [add_mul, one_mul, inv_mul_cancel₀ hexp_factor, add_comm]
      rw [← mul_div_mul_right _ _ hexp_factor, hnum_exp, hmul_den]
    rw [hneg_one_neg, hfrac]
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show n + n = 2 * n by ring, zpow_mul, zpow_two]
      norm_num
    calc (-1 : ℂ) ^ n *
          (((-1 : ℂ) ^ n * Complex.exp (2 * Real.pi * I * (n : ℂ) * z / t) *
            Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 + (n : ℂ)))) /
            (1 + Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ)))))
        = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
            (Complex.exp (2 * Real.pi * I * (n : ℂ) * z / t) *
              (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 + (n : ℂ))) /
                (1 + Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ)))))) := by ring
      _ = _ := by rw [hsq, one_mul]
  dsimp only [τ] at hlhs hrhs1
  rw [hlhs, mul_add, hrhs1, hrhs2] at hmul
  exact hmul

/-- Remark 3.1(ii), first specialization (`\label{choice2}`, Eq. (16) with $C = i\pi$, i.e.
$v = -\frac{i}{2\pi}(i\pi) = \frac{1}{2}$; Eq. (17), `paperR1.tex`, lines 391, 399–406;
`arXiv:2607.07889v2`):
$$\vartheta_2\left(0, \frac{it}{2\pi}\right) g(z, t) =
2 e^{-\frac{1}{2}z} \sum_{k=-\infty}^\infty \frac{q^{k^2 + k}}{1 + q^{2k} e^{-z}} +
\frac{4\pi}{t} e^{\frac{\pi i z}{t} - \frac{z^2}{2t}}
\sum_{k=-\infty}^\infty (-1)^k
\frac{q_1^{k^2 - \frac{1}{4}}}{1 - q_1^{2k - 1} e^{\frac{2\pi i}{t}z}}$$
with $q = e^{-\frac{1}{2}t}$ and $q_1 = e^{-\frac{2\pi^2}{t}}$. (Restores the alternating sign
$(-1)^k$ and denominator sign $1 - q_1^{2k - 1} e^{2\pi i z / t}$ in the second sum; see
`README.md`, `## Formalization Notes`, and `Errata`.) -/
theorem appellLerch_choice2_pi {t : ℝ} (ht : 0 < t) (z : ℂ)
    (hz₁ : ∀ k : ℤ,
      Complex.exp (2 * Real.pi * I *
        ((k : ℂ) * (I * (t : ℂ) / (2 * Real.pi)) + (1 / 2 + I * z / (2 * Real.pi)))) ≠ 1) :
    jacobiTheta2 0 (I * (t : ℂ) / (2 * Real.pi)) * coshGaussianIntegral z t =
      2 * Complex.exp (-(1 / 2 : ℂ) * z) *
        (∑' k : ℤ, Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((k : ℂ) ^ 2 + (k : ℂ))) /
          (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (k : ℂ))) * Complex.exp (-z))) +
      (4 * Real.pi / (t : ℂ)) * Complex.exp (Real.pi * I * z / (t : ℂ) - z ^ 2 / (2 * (t : ℂ))) *
        (∑' k : ℤ, (-1 : ℂ) ^ k *
          (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((k : ℂ) ^ 2 - 1 / 4)) /
            (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (k : ℂ) - 1)) *
              Complex.exp (2 * Real.pi * I / (t : ℂ) * z)))) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hassoc : ∀ a b c d : ℂ, a * (b * (c * d)) = (a * (b * c)) * d := fun _ _ _ _ ↦ by ring
  have hgen := coshGaussianIntegral_appellLerch_general ht z (1 / 2) hz₁
  have htheta : jacobiTheta1 ((1 / 2 : ℂ) * Real.pi) (I * (t : ℂ) / (2 * Real.pi)) =
      jacobiTheta2 0 (I * (t : ℂ) / (2 * Real.pi)) := by
    have : (1 / 2 : ℂ) * Real.pi = 0 + Real.pi / 2 := by ring
    rw [this, jacobiTheta1_add_pi_div_two]
  rw [htheta] at hgen
  have hmul := congrArg (fun x : ℂ ↦ (-2 * I) * x) hgen
  have hlhs : (-2 * I) * ((I / 2) * jacobiTheta2 0 (I * (t : ℂ) / (2 * Real.pi)) *
      coshGaussianIntegral z t) =
      jacobiTheta2 0 (I * (t : ℂ) / (2 * Real.pi)) * coshGaussianIntegral z t := by
    calc _ = -(I * I) *
          (jacobiTheta2 0 (I * (t : ℂ) / (2 * Real.pi)) * coshGaussianIntegral z t) := by ring
      _ = _ := by simp
  have hrhs1 : (-2 * I) * appellLerchA1 (1 / 2 + I * z / (2 * Real.pi)) (1 / 2)
      (I * (t : ℂ) / (2 * Real.pi)) = 2 * Complex.exp (-(1 / 2 : ℂ) * z) *
        (∑' k : ℤ, Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((k : ℂ) ^ 2 + (k : ℂ))) /
          (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (k : ℂ))) * Complex.exp (-z))) := by
    unfold appellLerchA1
    have hpref : (-2 * I) * Complex.exp (Real.pi * I * (1 / 2 + I * z / (2 * Real.pi))) =
        2 * Complex.exp (-(1 / 2 : ℂ) * z) := by
      have hsplit : Real.pi * I * (1 / 2 + I * z / (2 * Real.pi)) =
          -(1 / 2 : ℂ) * z + Real.pi / 2 * I := by field_simp [hpi0]; ring_nf; simp; ring
      rw [hsplit, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
      calc (-2 * I) * (Complex.exp (-(1 / 2 : ℂ) * z) * I) =
            -(I * I) * (2 * Complex.exp (-(1 / 2 : ℂ) * z)) := by ring
        _ = 2 * Complex.exp (-(1 / 2 : ℂ) * z) := by simp
    rw [← mul_assoc, hpref]; congr 1; refine tsum_congr fun k ↦ ?_; unfold appellLerchA1Term
    have hnum_exp :
        Complex.exp (Real.pi * I * (I * (t : ℂ) / (2 * Real.pi)) * ((k : ℂ) ^ 2 + (k : ℂ)) +
          2 * Real.pi * I * (k : ℂ) * (1 / 2 : ℂ)) =
        (-1 : ℂ) ^ k * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((k : ℂ) ^ 2 + (k : ℂ))) := by
      rw [← exp_int_pi_I, ← Complex.exp_add]; congr 1; field_simp [hpi0]; ring_nf; simp; ring
    have hden_exp : Complex.exp (2 * Real.pi * I * (k : ℂ) * (I * (t : ℂ) / (2 * Real.pi)) +
        2 * Real.pi * I * (1 / 2 + I * z / (2 * Real.pi))) =
        -(Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (k : ℂ))) * Complex.exp (-z)) := by
      rw [← Complex.exp_add]
      have hsplit : 2 * Real.pi * I * (k : ℂ) * (I * (t : ℂ) / (2 * Real.pi)) +
          2 * Real.pi * I * (1 / 2 + I * z / (2 * Real.pi)) =
          (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (k : ℂ)) + -z) + Real.pi * I := by
        field_simp [hpi0]; ring_nf; simp; ring
      rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [hnum_exp, hden_exp, appellLerch_neg_one_div_add]
  have hrhs2 : (-2 * I) * ((2 * Real.pi * I / (t : ℂ)) *
      Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - 2 * Real.pi ^ 2 * (1 / 2 : ℂ) ^ 2 / (t : ℂ)) *
      appellLerchA1 (z / (t : ℂ) + 2 * Real.pi * (1 / 2 : ℂ) / (I * (t : ℂ)))
        (2 * Real.pi * (1 / 2 : ℂ) / (I * (t : ℂ))) (2 * Real.pi * I / (t : ℂ))) =
      (4 * Real.pi / (t : ℂ)) * Complex.exp (Real.pi * I * z / (t : ℂ) - z ^ 2 / (2 * (t : ℂ))) *
        (∑' k : ℤ, (-1 : ℂ) ^ k *
          (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((k : ℂ) ^ 2 - 1 / 4)) /
            (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (k : ℂ) - 1)) *
              Complex.exp (2 * Real.pi * I / (t : ℂ) * z)))) := by
    unfold appellLerchA1
    have hpref : (-2 * I) * ((2 * Real.pi * I / (t : ℂ)) *
        Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - 2 * Real.pi ^ 2 * (1 / 2 : ℂ) ^ 2 / (t : ℂ)) *
        Complex.exp (Real.pi * I * (z / (t : ℂ) + 2 * Real.pi * (1 / 2 : ℂ) / (I * (t : ℂ))))) =
        (4 * Real.pi / (t : ℂ)) * Complex.exp (Real.pi * I * z / (t : ℂ) - z ^ 2 / (2 * (t : ℂ))) *
          Complex.exp (Real.pi ^ 2 / (2 * (t : ℂ))) := by
      have hi : (-2 * I) * (2 * Real.pi * I / (t : ℂ)) = 4 * Real.pi / (t : ℂ) := by
        calc _ = -(I * I) * (4 * Real.pi / (t : ℂ)) := by ring
          _ = 4 * Real.pi / (t : ℂ) := by simp
      rw [← mul_assoc, ← mul_assoc, hi, mul_assoc (4 * Real.pi / (t : ℂ)),
        mul_assoc (4 * Real.pi / (t : ℂ)), ← Complex.exp_add, ← Complex.exp_add]
      congr 2; field_simp [ht0, Complex.I_ne_zero]; ring_nf
    rw [hassoc, hpref, mul_assoc ((4 * Real.pi / (t : ℂ)) * _), ← tsum_mul_left]
    congr 1; refine tsum_congr fun k ↦ ?_; unfold appellLerchA1Term
    have hnum_exp : Complex.exp (Real.pi ^ 2 / (2 * (t : ℂ))) *
        Complex.exp (Real.pi * I * (2 * Real.pi * I / (t : ℂ)) * ((k : ℂ) ^ 2 + (k : ℂ)) +
          2 * Real.pi * I * (k : ℂ) * (2 * Real.pi * (1 / 2 : ℂ) / (I * (t : ℂ)))) =
        Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((k : ℂ) ^ 2 - 1 / 4)) := by
      rw [← Complex.exp_add]; congr 1; field_simp [ht0, Complex.I_ne_zero]; ring_nf; simp; ring
    have hden_exp : Complex.exp (2 * Real.pi * I * (k : ℂ) * (2 * Real.pi * I / (t : ℂ)) +
        2 * Real.pi * I * (z / (t : ℂ) + 2 * Real.pi * (1 / 2 : ℂ) / (I * (t : ℂ)))) =
        Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (k : ℂ) - 1)) *
          Complex.exp (2 * Real.pi * I / (t : ℂ) * z) := by
      rw [← Complex.exp_add]; congr 1; field_simp [ht0, Complex.I_ne_zero]; ring_nf; simp; ring
    rw [hden_exp, mul_neg_one_zpow_div, hnum_exp]
  rw [hlhs, mul_add, hrhs1, hrhs2] at hmul; exact hmul

/-- Remark 3.1(ii), second specialization (`\label{choice2}`, Eq. (16) with $C = \frac{1}{2}t$,
i.e. $v = -\frac{i}{2\pi}(\frac{1}{2}t) = -\frac{it}{4\pi}$; Eq. (18), `paperR1.tex`, lines 391,
407–414; `arXiv:2607.07889v2`):
$$\vartheta_4\left(0, \frac{it}{2\pi}\right) g(z, t) =
2 e^{-\frac{1}{2}z} \sum_{k=-\infty}^\infty (-1)^k
\frac{q^{k^2 - \frac{1}{4}}}{1 - q^{2k - 1} e^{-z}} +
\frac{4\pi}{t} e^{\frac{\pi i z}{t} - \frac{z^2}{2t}}
\sum_{k=-\infty}^\infty \frac{q_1^{k^2 + k}}{1 + q_1^{2k} e^{\frac{2\pi i}{t}z}}$$
with $q = e^{-\frac{1}{2}t}$ and $q_1 = e^{-\frac{2\pi^2}{t}}$. -/
theorem appellLerch_choice2_half_t {t : ℝ} (ht : 0 < t) (z : ℂ)
    (hz₁ : ∀ k : ℤ,
      Complex.exp (2 * Real.pi * I *
        ((k : ℂ) * (I * (t : ℂ) / (2 * Real.pi)) +
          (-I * (t : ℂ) / (4 * Real.pi) + I * z / (2 * Real.pi)))) ≠ 1) :
    jacobiTheta4 0 (I * (t : ℂ) / (2 * Real.pi)) * coshGaussianIntegral z t =
      2 * Complex.exp (-(1 / 2 : ℂ) * z) *
        (∑' k : ℤ, (-1 : ℂ) ^ k *
          (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((k : ℂ) ^ 2 - 1 / 4)) /
            (1 - Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (k : ℂ) - 1)) * Complex.exp (-z)))) +
      (4 * Real.pi / (t : ℂ)) * Complex.exp (Real.pi * I * z / (t : ℂ) - z ^ 2 / (2 * (t : ℂ))) *
        (∑' k : ℤ, Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((k : ℂ) ^ 2 + (k : ℂ))) /
          (1 + Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (k : ℂ))) *
            Complex.exp (2 * Real.pi * I / (t : ℂ) * z))) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hassoc : ∀ a b c d : ℂ, a * (b * (c * d)) = (a * (b * c)) * d := fun _ _ _ _ ↦ by ring
  let v : ℂ := -I * (t : ℂ) / (4 * Real.pi)
  let τ : ℂ := I * (t : ℂ) / (2 * Real.pi)
  have hgen := coshGaussianIntegral_appellLerch_general ht z v hz₁
  have htheta : (I / 2) * jacobiTheta1 (v * Real.pi) τ =
      (1 / 2 : ℂ) * Complex.exp ((t : ℂ) / 8) * jacobiTheta4 0 τ := by
    unfold jacobiTheta1 jacobiTheta4
    have harg : v * Real.pi / Real.pi + τ / 2 + 1 / 2 = 0 / Real.pi + 1 / 2 := by
      dsimp only [v, τ]; field_simp [hpi0]; ring
    rw [harg]
    have hexp : (I / 2) * (-I * Complex.exp (Real.pi * I * τ / 4 + I * (v * Real.pi))) =
        (1 / 2 : ℂ) * Complex.exp ((t : ℂ) / 8) := by
      have hi : (I / 2) * (-I) = 1 / 2 := by
        calc (I / 2) * (-I) = -(I * I) / 2 := by ring
          _ = 1 / 2 := by simp
      have harg_e : Real.pi * I * τ / 4 + I * (v * Real.pi) = (t : ℂ) / 8 := by
        dsimp only [v, τ]; field_simp [hpi0]; ring_nf; simp
      rw [← mul_assoc, hi, harg_e]
    rw [← mul_assoc, hexp]
  rw [htheta] at hgen
  have hmul := congrArg (fun x : ℂ ↦ 2 * Complex.exp (-(t : ℂ) / 8) * x) hgen
  have hlhs : 2 * Complex.exp (-(t : ℂ) / 8) * ((1 / 2 : ℂ) * Complex.exp ((t : ℂ) / 8) *
      jacobiTheta4 0 τ * coshGaussianIntegral z t) =
      jacobiTheta4 0 τ * coshGaussianIntegral z t := by
    have hexp_c : Complex.exp (-(t : ℂ) / 8) * Complex.exp ((t : ℂ) / 8) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
    calc _ = (Complex.exp (-(t : ℂ) / 8) * Complex.exp ((t : ℂ) / 8)) *
          (jacobiTheta4 0 τ * coshGaussianIntegral z t) := by ring
      _ = _ := by rw [hexp_c, one_mul]
  have hrhs1 : 2 * Complex.exp (-(t : ℂ) / 8) * appellLerchA1 (v + I * z / (2 * Real.pi)) v τ =
      2 * Complex.exp (-(1 / 2 : ℂ) * z) *
        (∑' k : ℤ, (-1 : ℂ) ^ k *
          (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((k : ℂ) ^ 2 - 1 / 4)) /
            (1 - Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (k : ℂ) - 1)) *
              Complex.exp (-z)))) := by
    unfold appellLerchA1
    have hpref : 2 * Complex.exp (-(t : ℂ) / 8) *
        Complex.exp (Real.pi * I * (v + I * z / (2 * Real.pi))) =
        2 * Complex.exp (-(1 / 2 : ℂ) * z) * Complex.exp ((t : ℂ) / 8) := by
      rw [mul_assoc 2, mul_assoc 2, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; dsimp only [v]; field_simp [hpi0]; ring_nf; simp; ring
    rw [← mul_assoc, hpref, mul_assoc (2 * Complex.exp (-(1 / 2 : ℂ) * z)), ← tsum_mul_left]
    congr 1; refine tsum_congr fun k ↦ ?_; unfold appellLerchA1Term
    have hnum_exp : Complex.exp ((t : ℂ) / 8) *
        Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) + 2 * Real.pi * I * (k : ℂ) * v) =
        Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((k : ℂ) ^ 2 - 1 / 4)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [v, τ]; field_simp [hpi0]; ring_nf; simp; ring
    have hden_exp : Complex.exp (2 * Real.pi * I * (k : ℂ) * τ +
        2 * Real.pi * I * (v + I * z / (2 * Real.pi))) =
        Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (k : ℂ) - 1)) * Complex.exp (-z) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [v, τ]; field_simp [hpi0]; ring_nf; simp; ring
    rw [hden_exp, mul_neg_one_zpow_div, hnum_exp]
  have hrhs2 : 2 * Complex.exp (-(t : ℂ) / 8) * ((2 * Real.pi * I / (t : ℂ)) *
      Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - 2 * Real.pi ^ 2 * v ^ 2 / (t : ℂ)) *
      appellLerchA1 (z / (t : ℂ) + 2 * Real.pi * v / (I * (t : ℂ)))
        (2 * Real.pi * v / (I * (t : ℂ))) (2 * Real.pi * I / (t : ℂ))) =
      (4 * Real.pi / (t : ℂ)) * Complex.exp (Real.pi * I * z / (t : ℂ) - z ^ 2 / (2 * (t : ℂ))) *
        (∑' k : ℤ, Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((k : ℂ) ^ 2 + (k : ℂ))) /
          (1 + Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (k : ℂ))) *
            Complex.exp (2 * Real.pi * I / (t : ℂ) * z))) := by
    unfold appellLerchA1
    have hpref : 2 * Complex.exp (-(t : ℂ) / 8) * ((2 * Real.pi * I / (t : ℂ)) *
        Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - 2 * Real.pi ^ 2 * v ^ 2 / (t : ℂ)) *
        Complex.exp (Real.pi * I * (z / (t : ℂ) + 2 * Real.pi * v / (I * (t : ℂ))))) =
        (4 * Real.pi / (t : ℂ)) *
          Complex.exp (Real.pi * I * z / (t : ℂ) - z ^ 2 / (2 * (t : ℂ))) := by
      have harg_v : 2 * Real.pi * v / (I * (t : ℂ)) = -(1 / 2 : ℂ) := by
        dsimp only [v]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring
      rw [harg_v]
      have hsplit : Real.pi * I * (z / (t : ℂ) + -(1 / 2 : ℂ)) =
          Real.pi * I * z / (t : ℂ) - Real.pi / 2 * I := by ring
      rw [hsplit, Complex.exp_sub (Real.pi * I * z / (t : ℂ)), Complex.exp_pi_div_two_mul_I]
      have h1 : Complex.exp (-(t : ℂ) / 8) *
          Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - 2 * Real.pi ^ 2 * v ^ 2 / (t : ℂ)) =
          Complex.exp (-z ^ 2 / (2 * (t : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; dsimp only [v]; field_simp [ht0, hpi0]; ring_nf; simp
      have h2 : Complex.exp (-z ^ 2 / (2 * (t : ℂ))) *
          (Complex.exp (Real.pi * I * z / (t : ℂ)) / I) =
          -I * Complex.exp (Real.pi * I * z / (t : ℂ) - z ^ 2 / (2 * (t : ℂ))) := by
        rw [mul_div_assoc', ← Complex.exp_add, div_I]
        have : -z ^ 2 / (2 * (t : ℂ)) + Real.pi * I * z / (t : ℂ) =
            Real.pi * I * z / (t : ℂ) - z ^ 2 / (2 * (t : ℂ)) := by ring
        rw [this]; ring
      calc 2 * Complex.exp (-(t : ℂ) / 8) * ((2 * Real.pi * I / (t : ℂ)) *
            Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - 2 * Real.pi ^ 2 * v ^ 2 / (t : ℂ)) *
            (Complex.exp (Real.pi * I * z / (t : ℂ)) / I))
          = (4 * Real.pi * I / (t : ℂ)) * ((Complex.exp (-(t : ℂ) / 8) *
              Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - 2 * Real.pi ^ 2 * v ^ 2 / (t : ℂ))) *
              (Complex.exp (Real.pi * I * z / (t : ℂ)) / I)) := by ring
        _ = (4 * Real.pi * I / (t : ℂ)) *
              (-I * Complex.exp (Real.pi * I * z / (t : ℂ) - z ^ 2 / (2 * (t : ℂ)))) := by
            rw [h1, h2]
        _ = -(I * I) * (4 * Real.pi / (t : ℂ)) *
              Complex.exp (Real.pi * I * z / (t : ℂ) - z ^ 2 / (2 * (t : ℂ))) := by ring
        _ = _ := by simp
    rw [hassoc, hpref]; congr 1; refine tsum_congr fun k ↦ ?_; unfold appellLerchA1Term
    have hnum_exp :
        Complex.exp (Real.pi * I * (2 * Real.pi * I / (t : ℂ)) * ((k : ℂ) ^ 2 + (k : ℂ)) +
          2 * Real.pi * I * (k : ℂ) * (2 * Real.pi * v / (I * (t : ℂ)))) =
        (-1 : ℂ) ^ k * Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((k : ℂ) ^ 2 + (k : ℂ))) := by
      have hneg1 : (-1 : ℂ) ^ k = Complex.exp (-(k : ℂ) * Real.pi * I) := by
        have h1 : -(k : ℂ) * Real.pi * I = -((k : ℂ) * (Real.pi * I)) := by ring
        rw [h1, Complex.exp_neg, exp_int_pi_I, ← inv_zpow, inv_neg, inv_one]
      rw [hneg1, ← Complex.exp_add]
      congr 1; dsimp only [v]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring_nf; simp; ring
    have hden_exp : Complex.exp (2 * Real.pi * I * (k : ℂ) * (2 * Real.pi * I / (t : ℂ)) +
        2 * Real.pi * I * (z / (t : ℂ) + 2 * Real.pi * v / (I * (t : ℂ)))) =
        -(Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (k : ℂ))) *
          Complex.exp (2 * Real.pi * I / (t : ℂ) * z)) := by
      rw [← Complex.exp_add]
      have hsplit : 2 * Real.pi * I * (k : ℂ) * (2 * Real.pi * I / (t : ℂ)) +
          2 * Real.pi * I * (z / (t : ℂ) + 2 * Real.pi * v / (I * (t : ℂ))) =
          (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (k : ℂ)) +
            2 * Real.pi * I / (t : ℂ) * z) - Real.pi * I := by
        dsimp only [v]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring_nf; simp; ring
      rw [hsplit, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
    rw [hnum_exp, hden_exp, appellLerch_neg_one_div_add]
  rw [hlhs, mul_add, hrhs1, hrhs2] at hmul; exact hmul

end Papers.arxiv_2607_07889
