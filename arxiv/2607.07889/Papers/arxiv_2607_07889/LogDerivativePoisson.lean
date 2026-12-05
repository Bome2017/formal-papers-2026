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

public import «Papers».arxiv_2607_07889.LogDerivativeSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Whittaker–Watson Logarithmic Derivative Identity and Poisson Series for $g_1(z, t)$

This module completes the proof of Proposition 4.2 (`\label{prop:g1Poisson}`, `\label{g1Poisson}`,
`\label{R2def}`) of Pirjol (`arXiv:2607.07889v2`, `paperR1.tex`): convergence and
quasi-periodicity of the logarithmic derivative series $R_2(z, t)$ (`\label{R2def}`, Eq. (33)),
Liouville residue cancellation proving
$$\frac{i}{2}\frac{\vartheta'_2(\frac{i}{2}z; \frac{it}{2\pi})}
{\vartheta_2(\frac{i}{2}z; \frac{it}{2\pi})} = R_2(z, t),$$
and $z$-differentiation of Proposition 3.1(ii) (`\label{PoissonTheta2}`, Eq. (10), written
compactly via $S_1, S_2$ in `\label{PoissonTheta2a}`, Eqs. (29)–(31)) to obtain the bilateral
theta-series expansion for $g_1(z, t)$ (`\label{g1Poisson}`, Eq. (32), via `\label{dzg}`,
Eq. (34), and Eq. (35)).

## Main declarations

- `Papers.«arxiv-2607.07889».theta2LogDerivR2_eq_div` and
  `Papers.«arxiv-2607.07889».theta2LogDerivR2_eq_div_ofReal`: Repaired Whittaker–Watson
  logarithmic derivative identity (`\label{R2def}`, Eq. (33)).
- `Papers.«arxiv-2607.07889».genCoshGaussianIntegral_one_theta2_series` and
  `Papers.«arxiv-2607.07889».genCoshGaussianIntegral_one_theta2_series_ofReal`: Repaired
  Proposition 4.2 (`\label{prop:g1Poisson}`, `\label{g1Poisson}`, Eq. (32)) for complex and real
  $z$.

## Source correspondence

- `paperR1.tex`, Section 4 (`\label{sec:4}`,
  `\label{PoissonTheta2a}`, `\label{prop:g1Poisson}`, `\label{g1Poisson}`, `\label{R2def}`,
  `\label{dzg}`, Proposition 4.2, Eqs. (29)–(35), lines 556–623).

## Source notes

- In `paperR1.tex` line 595 (Eq. (33), `\label{R2def}`), the printed right-hand side retains
  $\frac{1}{2}\tanh z$ in place of $\frac{1}{2}\tanh(z/2)$, which propagates into
  `\label{g1Poisson}` (Eq. (32), lines 587–590). Here `theta2LogDerivR2_eq_div` and
  `genCoshGaussianIntegral_one_theta2_series` formalize the exact identities using
  `theta2LogDerivR2` (with $\frac{1}{2}\tanh(z/2)$); see `Papers/arxiv-2607.07889/README.md` and
  `Papers.«arxiv-2607.07889».Errata`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_07889

open MeasureTheory ProbabilityTheory Real Complex Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### Convergence, Quasi-Periodicity, and Residue Cancellation for $R_2(z, t)$ -/

private lemma hasDerivAt_complex_cosh (z : ℂ) : HasDerivAt Complex.cosh (Complex.sinh z) z := by
  have hd := (((hasDerivAt_id z).cexp.add (hasDerivAt_id z).neg.cexp).div_const (2 : ℂ))
  convert hd using 1
  · ext w; simp [Complex.cosh]
  · simp [Complex.sinh]; ring

private lemma hasDerivAt_complex_sinh (z : ℂ) : HasDerivAt Complex.sinh (Complex.cosh z) z := by
  have hd := (((hasDerivAt_id z).cexp.sub (hasDerivAt_id z).neg.cexp).div_const (2 : ℂ))
  convert hd using 1
  · ext w; simp [Complex.sinh]
  · simp [Complex.cosh]

private lemma complex_cosh_add_cosh (u v : ℂ) :
    Complex.cosh u + Complex.cosh v =
      2 * Complex.cosh ((u + v) / 2) * Complex.cosh ((u - v) / 2) := by
  rw [Complex.cosh, Complex.cosh, Complex.cosh, Complex.cosh]
  have e1 : Complex.exp ((u + v) / 2) * Complex.exp ((u - v) / 2) = Complex.exp u := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : Complex.exp (-((u + v) / 2)) * Complex.exp (-((u - v) / 2)) = Complex.exp (-u) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e3 : Complex.exp ((u + v) / 2) * Complex.exp (-((u - v) / 2)) = Complex.exp v := by
    rw [← Complex.exp_add]; congr 1; ring
  have e4 : Complex.exp (-((u + v) / 2)) * Complex.exp ((u - v) / 2) = Complex.exp (-v) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc (Complex.exp u + Complex.exp (-u)) / 2 + (Complex.exp v + Complex.exp (-v)) / 2
      = (1 / 2 : ℂ) * (Complex.exp u + Complex.exp v + Complex.exp (-v) + Complex.exp (-u)) := by
        ring
    _ = (1 / 2 : ℂ) * (Complex.exp ((u + v) / 2) * Complex.exp ((u - v) / 2) +
          Complex.exp ((u + v) / 2) * Complex.exp (-((u - v) / 2)) +
          Complex.exp (-((u + v) / 2)) * Complex.exp ((u - v) / 2) +
          Complex.exp (-((u + v) / 2)) * Complex.exp (-((u - v) / 2))) := by
        rw [e1, e2, e3, e4]
    _ = _ := by ring

private lemma complex_cosh_eq_zero (w : ℂ) :
    Complex.cosh w = 0 ↔ ∃ k : ℤ, w = (2 * (k : ℂ) + 1) * Real.pi * I / 2 := by
  have hexp_ne : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
  constructor
  · intro h
    rw [Complex.cosh, div_eq_zero_iff] at h
    have hsum : Complex.exp w + Complex.exp (-w) = 0 := h.resolve_right two_ne_zero
    have he2 : Complex.exp (2 * w) = -1 := by
      have h2w : 2 * w = w + w := by ring
      rw [h2w, Complex.exp_add]
      have hneg : Complex.exp (-w) = (Complex.exp w)⁻¹ := Complex.exp_neg w
      rw [hneg] at hsum
      have hmul := congrArg (· * Complex.exp w) hsum
      rw [add_mul, inv_mul_cancel₀ hexp_ne, zero_mul] at hmul
      linear_combination hmul
    have he2' : Complex.exp (2 * w) = Complex.exp (Real.pi * I) := by
      rw [he2, Complex.exp_pi_mul_I]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he2'
    refine ⟨k, ?_⟩
    linear_combination (1 / 2 : ℂ) * hk
  · rintro ⟨k, rfl⟩
    rw [Complex.cosh, div_eq_zero_iff]
    left
    have h2 : 2 * ((2 * (k : ℂ) + 1) * Real.pi * I / 2) = (2 * (k : ℂ) + 1) * Real.pi * I := by
      ring
    have he2 : Complex.exp ((2 * (k : ℂ) + 1) * Real.pi * I) = -1 := by
      have harg : (2 * (k : ℂ) + 1) * Real.pi * I =
          Real.pi * I + (k : ℂ) * (2 * Real.pi * I) := by ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow,
        mul_one, Complex.exp_pi_mul_I]
    rw [← h2, show 2 * ((2 * (k : ℂ) + 1) * Real.pi * I / 2) =
      (2 * (k : ℂ) + 1) * Real.pi * I / 2 + (2 * (k : ℂ) + 1) * Real.pi * I / 2 by ring,
      Complex.exp_add] at he2
    rw [Complex.exp_neg]
    have hexp_ne' : Complex.exp ((2 * (k : ℂ) + 1) * Real.pi * I / 2) ≠ 0 :=
      Complex.exp_ne_zero _
    field_simp [hexp_ne']
    linear_combination he2

private lemma norm_cosh_add_cosh_ge {t : ℝ} (ht : 0 < t) (w : ℂ) {n : ℕ}
    (hn : |w.re| + t ≤ (n : ℝ) * t) :
    (1 / 2 : ℝ) * (1 - Real.exp (-t)) ^ 2 * Real.exp ((n : ℝ) * t) ≤
      ‖Complex.cosh ((n : ℂ) * t) + Complex.cosh w‖ := by
  have hcosh_w : ‖Complex.cosh w‖ ≤ Real.cosh |w.re| := by
    rw [Complex.cosh, norm_div, Complex.norm_ofNat, Real.cosh_eq]
    have h1 := norm_add_le (Complex.exp w) (Complex.exp (-w))
    rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at h1
    rcases le_or_gt 0 w.re with hge | hlt
    · rw [abs_of_nonneg hge]; linarith
    · rw [abs_of_neg hlt, neg_neg]; linarith
  have htri := norm_sub_norm_le (Complex.cosh ((n : ℂ) * t)) (-Complex.cosh w)
  rw [sub_neg_eq_add, norm_neg] at htri
  have hcosh_re : ‖Complex.cosh ((n : ℂ) * t)‖ = Real.cosh ((n : ℝ) * t) := by
    have hcast : Complex.cosh ((n : ℂ) * t) = ((Real.cosh ((n : ℝ) * t) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
  rw [hcosh_re] at htri
  let u : ℝ := (n : ℝ) * t
  have h1 : 1 - Real.exp (-t) ≤ 1 - Real.exp (-(u - |w.re|)) := by gcongr; linarith
  have h2 : 1 - Real.exp (-t) ≤ 1 - Real.exp (-(u + |w.re|)) := by
    gcongr; linarith [abs_nonneg w.re]
  have hnonneg : 0 ≤ 1 - Real.exp (-t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_lt_zero.mpr ht).le)
  have hprod : (1 - Real.exp (-t)) ^ 2 ≤
      (1 - Real.exp (-(u - |w.re|))) * (1 - Real.exp (-(u + |w.re|))) := by
    rw [sq]; exact mul_le_mul h1 h2 hnonneg (hnonneg.trans h1)
  have hiden : Real.cosh u - Real.cosh |w.re| =
      (1 / 2 : ℝ) * ((1 - Real.exp (-(u - |w.re|))) *
        (1 - Real.exp (-(u + |w.re|)))) * Real.exp u := by
    rw [Real.cosh_eq, Real.cosh_eq]
    have he1 : Real.exp (-(u - |w.re|)) * Real.exp u = Real.exp |w.re| := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(u + |w.re|)) * Real.exp u = Real.exp (-|w.re|) := by
      rw [← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (-(u - |w.re|)) * (Real.exp (-(u + |w.re|)) * Real.exp u) =
        Real.exp (-u) := by rw [he2, ← Real.exp_add]; congr 1; ring
    calc (Real.exp u + Real.exp (-u)) / 2 - (Real.exp |w.re| + Real.exp (-|w.re|)) / 2
        = (1 / 2 : ℝ) * (Real.exp u - Real.exp |w.re| - Real.exp (-|w.re|) + Real.exp (-u)) := by
          ring
      _ = (1 / 2 : ℝ) * (Real.exp u - Real.exp (-(u - |w.re|)) * Real.exp u -
            Real.exp (-(u + |w.re|)) * Real.exp u +
            Real.exp (-(u - |w.re|)) * (Real.exp (-(u + |w.re|)) * Real.exp u)) := by
          rw [he3, he1, he2]
      _ = _ := by ring
  have hlow : (1 / 2 : ℝ) * (1 - Real.exp (-t)) ^ 2 * Real.exp u ≤
      Real.cosh u - Real.cosh |w.re| := by
    rw [hiden]; nlinarith [Real.exp_pos u]
  linarith

private lemma differentiableOn_theta2LogDerivR2_tail {t : ℝ} (ht : 0 < t) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑' k : ℕ, (Complex.cosh (((k + 1 : ℕ) : ℂ) * t) + Complex.cosh z)⁻¹)
      {z : ℂ | |z.re| < t} := by
  have hopen : IsOpen {z : ℂ | |z.re| < t} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hconv : Convex ℝ {z : ℂ | |z.re| < t} := by
    intro x hx y hy a b ha hb hab
    change |(a • x + b • y).re| < t
    rw [add_re, real_smul, real_smul, mul_re, mul_re, ofReal_re, ofReal_im, ofReal_re, ofReal_im]
    have h1 : a * x.re - 0 * x.im + (b * y.re - 0 * y.im) = a * x.re + b * y.re := by ring
    rw [h1]
    have htri := abs_add_le (a * x.re) (b * y.re)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
    change |x.re| < t at hx; change |y.re| < t at hy
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simpa using hy
    · have h1' : a * |x.re| < a * t := mul_lt_mul_of_pos_left hx ha'
      have h2' : b * |y.re| ≤ b * t := mul_le_mul_of_nonneg_left hy.le hb
      nlinarith
  have h0_ne : ∀ z ∈ {z : ℂ | |z.re| < t}, Complex.cosh (t : ℂ) + Complex.cosh z ≠ 0 := by
    intro z hz h0
    have habs := abs_lt.mp (show |z.re| < t from hz)
    rw [complex_cosh_add_cosh] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · rcases mul_eq_zero.mp h1 with htwo | hc1
      · exact two_ne_zero htwo
      · obtain ⟨k, hk⟩ := (complex_cosh_eq_zero _).mp hc1
        have hre := congrArg Complex.re hk; simp at hre; linarith
    · obtain ⟨k, hk⟩ := (complex_cosh_eq_zero _).mp h2
      have hre := congrArg Complex.re hk; simp at hre; linarith
  let c₀ : ℝ := (1 / 2 : ℝ) * (1 - Real.exp (-t)) ^ 2
  have hc₀ : 0 < c₀ := by
    have : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    positivity
  let u : ℕ → ℝ := fun k ↦ (Real.cosh t / c₀ ^ 2) * Real.exp (-(((k + 2 : ℕ) : ℝ) * t))
  have hu : Summable u := by
    refine (((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).comp_injective
      (add_left_injective 2)).mul_left (Real.cosh t / c₀ ^ 2)).congr fun k ↦ ?_
    simp [u, ← Real.exp_nat_mul]
  have htail_diff : ∀ z ∈ {z : ℂ | |z.re| < t},
      HasDerivAt (fun w : ℂ ↦ ∑' k : ℕ,
        (Complex.cosh (((k + 2 : ℕ) : ℂ) * t) + Complex.cosh w)⁻¹)
        (∑' k : ℕ, -(Complex.sinh z /
          (Complex.cosh (((k + 2 : ℕ) : ℂ) * t) + Complex.cosh z) ^ 2)) z := by
    intro z hz
    have hterm_d : ∀ (k : ℕ) (w : ℂ), w ∈ {z : ℂ | |z.re| < t} →
        HasDerivAt (fun x : ℂ ↦ (Complex.cosh (((k + 2 : ℕ) : ℂ) * t) + Complex.cosh x)⁻¹)
          (-(Complex.sinh w / (Complex.cosh (((k + 2 : ℕ) : ℂ) * t) + Complex.cosh w) ^ 2)) w := by
      intro k w hw
      have hden0 : Complex.cosh (((k + 2 : ℕ) : ℂ) * t) + Complex.cosh w ≠ 0 := by
        intro h0
        have hb := norm_cosh_add_cosh_ge ht w (n := k + 2)
          (by push_cast; nlinarith [show |w.re| < t from hw, Nat.cast_nonneg (α := ℝ) k])
        rw [h0, norm_zero] at hb
        have hpos : 0 < (1 / 2 : ℝ) * (1 - Real.exp (-t)) ^ 2 *
            Real.exp (((k + 2 : ℕ) : ℝ) * t) := by positivity
        linarith
      have hd : HasDerivAt (fun x : ℂ ↦ Complex.cosh (((k + 2 : ℕ) : ℂ) * t) + Complex.cosh x)
          (Complex.sinh w) w := (hasDerivAt_complex_cosh w).const_add _
      convert hd.inv hden0 using 1; field_simp [hden0]
    have hbound : ∀ (k : ℕ) (w : ℂ), w ∈ {z : ℂ | |z.re| < t} →
        ‖-(Complex.sinh w /
          (Complex.cosh (((k + 2 : ℕ) : ℂ) * t) + Complex.cosh w) ^ 2)‖ ≤ u k := by
      intro k w hw
      rw [norm_neg, norm_div, norm_pow]
      have hsinh_w : ‖Complex.sinh w‖ ≤ Real.cosh t := by
        calc ‖Complex.sinh w‖ ≤ Real.cosh |w.re| := by
              rw [Complex.sinh, norm_div, Complex.norm_ofNat, Real.cosh_eq]
              have h1 := norm_sub_le (Complex.exp w) (Complex.exp (-w))
              rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at h1
              rcases le_or_gt 0 w.re with hge | hlt
              · rw [abs_of_nonneg hge]; linarith
              · rw [abs_of_neg hlt, neg_neg]; linarith
          _ ≤ Real.cosh t := by
              rw [Real.cosh_eq, Real.cosh_eq]
              have hdiff : 0 ≤ t - |w.re| := sub_nonneg.mpr (le_of_lt hw)
              have h1 : Real.exp |w.re| + Real.exp (-|w.re|) ≤ Real.exp t + Real.exp (-t) := by
                have e1 : Real.exp t = Real.exp |w.re| * Real.exp (t - |w.re|) := by
                  rw [← Real.exp_add]; congr 1; ring
                have e2 : Real.exp (-|w.re|) = Real.exp (-t) * Real.exp (t - |w.re|) := by
                  rw [← Real.exp_add]; congr 1; ring
                have hge1 : 1 ≤ Real.exp (t - |w.re|) := Real.one_le_exp hdiff
                have hle_exp : Real.exp (-t) ≤ Real.exp |w.re| :=
                  Real.exp_le_exp.mpr (by linarith [abs_nonneg w.re, ht])
                nlinarith
              linarith
      have hden_ge := norm_cosh_add_cosh_ge ht w (n := k + 2)
        (by push_cast; nlinarith [show |w.re| < t from hw, Nat.cast_nonneg (α := ℝ) k])
      have hden_pos : 0 < c₀ * Real.exp (((k + 2 : ℕ) : ℝ) * t) := by positivity
      have hcosh_pos : 0 < Real.cosh t := Real.cosh_pos t
      calc ‖Complex.sinh w‖ / ‖Complex.cosh (((k + 2 : ℕ) : ℂ) * t) + Complex.cosh w‖ ^ 2
          ≤ Real.cosh t / (c₀ * Real.exp (((k + 2 : ℕ) : ℝ) * t)) ^ 2 :=
            div_le_div₀ hcosh_pos.le hsinh_w (sq_pos_of_pos hden_pos)
              (pow_le_pow_left₀ hden_pos.le hden_ge 2)
        _ ≤ u k := by
            dsimp only [u]; rw [mul_pow, Real.exp_neg, ← div_eq_mul_inv]
            have hexp1 : (1 : ℝ) ≤ Real.exp (((k + 2 : ℕ) : ℝ) * t) :=
              Real.one_le_exp (by positivity)
            have hexp_sq : Real.exp (((k + 2 : ℕ) : ℝ) * t) ≤
                Real.exp (((k + 2 : ℕ) : ℝ) * t) * Real.exp (((k + 2 : ℕ) : ℝ) * t) := by
              nlinarith [Real.exp_pos (((k + 2 : ℕ) : ℝ) * t)]
            have h1 : Real.cosh t / (c₀ ^ 2 * Real.exp (((k + 2 : ℕ) : ℝ) * t) ^ 2) ≤
                Real.cosh t / (c₀ ^ 2 * Real.exp (((k + 2 : ℕ) : ℝ) * t)) :=
              div_le_div_of_nonneg_left hcosh_pos.le (by positivity)
                (by rw [sq (Real.exp _)]; nlinarith [sq_pos_of_pos hc₀])
            simpa [div_div] using h1
    have hcosh_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    have hsum0 : Summable (fun k : ℕ ↦
        (Complex.cosh (((k + 2 : ℕ) : ℂ) * t) + Complex.cosh z)⁻¹) := by
      refine Summable.of_norm_bounded (hu.mul_left (c₀ / Real.cosh t)) fun k ↦ ?_
      rw [norm_inv]
      have hden_ge := norm_cosh_add_cosh_ge ht z (n := k + 2)
        (by push_cast; nlinarith [show |z.re| < t from hz, Nat.cast_nonneg (α := ℝ) k])
      have hden_pos : 0 < c₀ * Real.exp (((k + 2 : ℕ) : ℝ) * t) := by positivity
      calc ‖Complex.cosh (((k + 2 : ℕ) : ℂ) * t) + Complex.cosh z‖⁻¹
          ≤ (c₀ * Real.exp (((k + 2 : ℕ) : ℝ) * t))⁻¹ := inv_anti₀ hden_pos hden_ge
        _ = (c₀ / Real.cosh t) * u k := by
            dsimp only [u]; rw [Real.exp_neg]
            field_simp [hc₀.ne', hcosh_ne]
    exact hasDerivAt_tsum_of_isPreconnected hu hopen hconv.isPreconnected hterm_d hbound hz hsum0 hz
  have hsplit : EqOn
      (fun z : ℂ ↦ ∑' k : ℕ, (Complex.cosh (((k + 1 : ℕ) : ℂ) * t) + Complex.cosh z)⁻¹)
      (fun z : ℂ ↦ (Complex.cosh (t : ℂ) + Complex.cosh z)⁻¹ +
        ∑' k : ℕ, (Complex.cosh (((k + 2 : ℕ) : ℂ) * t) + Complex.cosh z)⁻¹)
      {z : ℂ | |z.re| < t} := by
    intro z hz
    have hcosh_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    have hsumm : Summable (fun k : ℕ ↦
        (Complex.cosh (((k + 1 : ℕ) : ℂ) * t) + Complex.cosh z)⁻¹) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_norm_bounded (hu.mul_left (c₀ / Real.cosh t)) fun k ↦ ?_
      rw [norm_inv]
      have hden_ge := norm_cosh_add_cosh_ge ht z (n := k + 2)
        (by push_cast; nlinarith [show |z.re| < t from hz, Nat.cast_nonneg (α := ℝ) k])
      have hden_pos : 0 < c₀ * Real.exp (((k + 2 : ℕ) : ℝ) * t) := by positivity
      calc ‖Complex.cosh (((k + 1 + 1 : ℕ) : ℂ) * t) + Complex.cosh z‖⁻¹
          ≤ (c₀ * Real.exp (((k + 2 : ℕ) : ℝ) * t))⁻¹ := by
            simpa [Nat.add_assoc] using inv_anti₀ hden_pos hden_ge
        _ = (c₀ / Real.cosh t) * u k := by
            dsimp only [u]; rw [Real.exp_neg]
            field_simp [hc₀.ne', hcosh_ne]
    dsimp only
    rw [hsumm.tsum_eq_zero_add]
    simp [Nat.add_assoc]
  refine DifferentiableOn.congr ?_ hsplit
  intro z hz
  have hd0 : DifferentiableAt ℂ (fun w : ℂ ↦ (Complex.cosh (t : ℂ) + Complex.cosh w)⁻¹) z :=
    (((hasDerivAt_complex_cosh z).differentiableAt.const_add _)).inv (h0_ne z hz)
  exact (hd0.add (htail_diff z hz).differentiableAt).differentiableWithinAt

private lemma theta2LogDerivR2_add_two_pi_I (z : ℂ) (t : ℝ) :
    theta2LogDerivR2 (z + 2 * Real.pi * I) t = theta2LogDerivR2 z t := by
  dsimp only [theta2LogDerivR2]
  have hexp_pos : Complex.exp (z + 2 * Real.pi * I) = Complex.exp z := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hexp_neg : Complex.exp (-(z + 2 * Real.pi * I)) = Complex.exp (-z) := by
    have : -(z + 2 * Real.pi * I) = -z - 2 * Real.pi * I := by ring
    rw [this, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hsinh : Complex.sinh (z + 2 * Real.pi * I) = Complex.sinh z := by
    rw [Complex.sinh, Complex.sinh, hexp_pos, hexp_neg]
  have hcosh : Complex.cosh (z + 2 * Real.pi * I) = Complex.cosh z := by
    rw [Complex.cosh, Complex.cosh, hexp_pos, hexp_neg]
  have htanh : Complex.tanh ((z + 2 * Real.pi * I) / 2) = Complex.tanh (z / 2) := by
    have harg : (z + 2 * Real.pi * I) / 2 = z / 2 + Real.pi * I := by ring
    have he1 : Complex.exp (z / 2 + Real.pi * I) = -Complex.exp (z / 2) := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    have he2 : Complex.exp (-(z / 2 + Real.pi * I)) = -Complex.exp (-(z / 2)) := by
      have : -(z / 2 + Real.pi * I) = -(z / 2) - Real.pi * I := by ring
      rw [this, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
    rw [harg, Complex.tanh, Complex.tanh, Complex.sinh, Complex.sinh, Complex.cosh, Complex.cosh,
      he1, he2]
    have hden_neg : (-Complex.exp (z / 2) + -Complex.exp (-(z / 2))) / 2 =
        -((Complex.exp (z / 2) + Complex.exp (-(z / 2))) / 2) := by ring
    rw [hden_neg, div_neg]; ring
  simp only [htanh, hsinh, hcosh]

private lemma sinh_mul_inv_cosh_add_cosh (u v : ℂ)
    (hden : Complex.cosh v + Complex.cosh u ≠ 0)
    (hc1 : Complex.cosh ((u + v) / 2) ≠ 0)
    (hc2 : Complex.cosh ((u - v) / 2) ≠ 0) :
    Complex.sinh u * (Complex.cosh v + Complex.cosh u)⁻¹ =
      (1 / 2 : ℂ) * (Complex.tanh ((u + v) / 2) + Complex.tanh ((u - v) / 2)) := by
  simp only [Complex.tanh, Complex.sinh, Complex.cosh] at *
  have he1 : Complex.exp ((u + v) / 2) * Complex.exp ((u - v) / 2) = Complex.exp u := by
    rw [← Complex.exp_add]; congr 1; ring
  have he2 : Complex.exp (-((u + v) / 2)) * Complex.exp (-((u - v) / 2)) = Complex.exp (-u) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he3 : Complex.exp ((u + v) / 2) * Complex.exp (-((u - v) / 2)) = Complex.exp v := by
    rw [← Complex.exp_add]; congr 1; ring
  have he4 : Complex.exp (-((u + v) / 2)) * Complex.exp ((u - v) / 2) = Complex.exp (-v) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hc1' : Complex.exp ((u + v) / 2) + Complex.exp (-((u + v) / 2)) ≠ 0 := by
    intro h0; apply hc1; rw [h0, zero_div]
  have hc2' : Complex.exp ((u - v) / 2) + Complex.exp (-((u - v) / 2)) ≠ 0 := by
    intro h0; apply hc2; rw [h0, zero_div]
  have hden' : Complex.exp v + Complex.exp (-v) + (Complex.exp u + Complex.exp (-u)) ≠ 0 := by
    intro h0; apply hden; linear_combination (1 / 2 : ℂ) * h0
  rw [← he1, ← he2, ← he3, ← he4] at hden' ⊢
  set E1 := Complex.exp ((u + v) / 2)
  set E2 := Complex.exp (-((u + v) / 2))
  set E3 := Complex.exp ((u - v) / 2)
  set E4 := Complex.exp (-((u - v) / 2))
  have hprod_ne : (E1 + E2) * (E3 + E4) ≠ 0 := mul_ne_zero hc1' hc2'
  rw [show (E1 * E4 + E2 * E3) / 2 + (E1 * E3 + E2 * E4) / 2 =
    (E1 + E2) * (E3 + E4) / 2 by ring]
  field_simp [hc1', hc2', hprod_ne]; ring

private lemma theta2LogDerivR2_add_right {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : theta2HalfImag t z ≠ 0) :
    theta2LogDerivR2 (z + t) t = 1 + theta2LogDerivR2 z t := by
  have hcosh_half_ne : ∀ m : ℤ, Complex.cosh ((z + (m : ℂ) * t) / 2) ≠ 0 := by
    intro m h0
    obtain ⟨k, hk⟩ := (complex_cosh_eq_zero _).mp h0
    have hz_grid :
        z = -I * Real.pi + 2 * Real.pi * I * ((k + 1 : ℤ) : ℂ) + ((-m : ℤ) : ℂ) * t := by
      have hk2 : z + (m : ℂ) * t = (2 * (k : ℂ) + 1) * Real.pi * I := by linear_combination 2 * hk
      push_cast; linear_combination hk2
    apply hz; rw [theta2HalfImag_apply, hz_grid]; exact jacobiTheta2_eq_zero_of_grid ht (k + 1) (-m)
  have hden_ne : ∀ (k : ℕ) (m : ℤ),
      Complex.cosh (((k + 1 : ℕ) : ℂ) * t) + Complex.cosh (z + (m : ℂ) * t) ≠ 0 := by
    intro k m h0
    rw [complex_cosh_add_cosh] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · rcases mul_eq_zero.mp h1 with htwo | hc1
      · exact two_ne_zero htwo
      · apply hcosh_half_ne (m + (k + 1 : ℕ)); convert hc1 using 2; push_cast; ring
    · apply hcosh_half_ne (m - (k + 1 : ℕ)); rw [← Complex.cosh_neg]
      convert h2 using 2; push_cast; ring
  let term : ℂ → ℕ → ℂ := fun w k ↦
    Complex.sinh w * (Complex.cosh (((k + 1 : ℕ) : ℂ) * t) + Complex.cosh w)⁻¹
  have hterm_split : ∀ (m : ℤ) (k : ℕ),
      term (z + (m : ℂ) * t) k =
        (1 / 2 : ℂ) * (Complex.tanh ((z + ((m + (k + 1 : ℕ) : ℤ) : ℂ) * t) / 2) +
          Complex.tanh ((z + ((m - (k + 1 : ℕ) : ℤ) : ℂ) * t) / 2)) := by
    intro m k; dsimp only [term]
    rw [sinh_mul_inv_cosh_add_cosh _ _ (hden_ne k m)
      (by convert hcosh_half_ne (m + (k + 1 : ℕ)) using 2; push_cast; ring)
      (by convert hcosh_half_ne (m - (k + 1 : ℕ)) using 2; push_cast; ring)]
    congr 2 <;> (congr 2; push_cast; ring)
  have hpartial : ∀ N : ℕ,
      ((1 / 2 : ℂ) * Complex.tanh ((z + t) / 2) + ∑ k ∈ Finset.range N, term (z + t) k) -
      ((1 / 2 : ℂ) * Complex.tanh (z / 2) + ∑ k ∈ Finset.range N, term z k) =
      (1 / 2 : ℂ) * Complex.tanh ((z + ((N + 1 : ℕ) : ℂ) * t) / 2) -
        (1 / 2 : ℂ) * Complex.tanh ((z - (N : ℂ) * t) / 2) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero,
        zero_add, Nat.cast_one, one_mul, zero_mul, sub_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have ht1 : term (z + t) N =
          (1 / 2 : ℂ) * (Complex.tanh ((z + ((N + 2 : ℕ) : ℂ) * t) / 2) +
            Complex.tanh ((z - (N : ℂ) * t) / 2)) := by
        have h1 := hterm_split 1 N; simp only [Int.cast_one, one_mul] at h1; rw [h1]
        congr 2 <;> (congr 2; push_cast; ring)
      have ht0 : term z N =
          (1 / 2 : ℂ) * (Complex.tanh ((z + ((N + 1 : ℕ) : ℂ) * t) / 2) +
            Complex.tanh ((z - ((N + 1 : ℕ) : ℂ) * t) / 2)) := by
        have h0 := hterm_split 0 N; simp only [Int.cast_zero, zero_mul, add_zero] at h0; rw [h0]
        congr 2 <;> (congr 2; push_cast; ring)
      rw [ht1, ht0]; linear_combination ih
  have hsumm_any : ∀ w : ℂ, Summable (term w) := by
    intro w; dsimp only [term]; refine Summable.mul_left _ ?_
    let K : ℕ := Nat.floor (|w.re| / t) + 2
    have hK_bound : |w.re| + t ≤ (K : ℝ) * t := by
      dsimp only [K]; have hdiv := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (|w.re| / t))
      push_cast; linarith
    let c₀ : ℝ := (1 / 2 : ℝ) * (1 - Real.exp (-t)) ^ 2
    have hc₀ : 0 < c₀ := by
      have : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
      positivity
    rw [← summable_nat_add_iff K]
    refine Summable.of_norm_bounded
      (((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).comp_injective
          (add_left_injective (K + 1))).mul_left c₀⁻¹) fun k ↦ ?_
    rw [norm_inv]
    have hden_ge := norm_cosh_add_cosh_ge ht w (n := k + K + 1)
      (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k])
    have hden_pos : 0 < c₀ * Real.exp (((k + K + 1 : ℕ) : ℝ) * t) := by positivity
    calc ‖Complex.cosh (((k + K + 1 : ℕ) : ℂ) * t) + Complex.cosh w‖⁻¹
        ≤ (c₀ * Real.exp (((k + K + 1 : ℕ) : ℝ) * t))⁻¹ := inv_anti₀ hden_pos hden_ge
      _ = c₀⁻¹ * (Real.exp (-t)) ^ (k + (K + 1)) := by
          rw [← Real.exp_nat_mul, mul_inv, ← Real.exp_neg]; congr 2; push_cast; ring
  have htanh_pos : Tendsto
      (fun N : ℕ ↦ Complex.tanh ((z + ((N + 1 : ℕ) : ℂ) * t) / 2)) atTop (𝓝 1) := by
    have hexp0 : Tendsto
        (fun N : ℕ ↦ Complex.exp (-(z + ((N + 1 : ℕ) : ℂ) * t))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun N : ℕ ↦ ‖Complex.exp (-(z + ((N + 1 : ℕ) : ℂ) * t))‖) =
          fun N : ℕ ↦ Real.exp (-z.re - t) * (Real.exp (-t)) ^ N := by
        ext N; rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; simp; ring
      rw [hnorm]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).const_mul (Real.exp (-z.re - t))
    have hrepr : ∀ᶠ N : ℕ in atTop,
        Complex.tanh ((z + ((N + 1 : ℕ) : ℂ) * t) / 2) =
          (1 - Complex.exp (-(z + ((N + 1 : ℕ) : ℂ) * t))) /
            (1 + Complex.exp (-(z + ((N + 1 : ℕ) : ℂ) * t))) := by
      refine Filter.Eventually.of_forall fun N ↦ ?_
      let a : ℂ := (z + ((N + 1 : ℕ) : ℂ) * t) / 2
      have ha2 : -(z + ((N + 1 : ℕ) : ℂ) * t) = -a - a := by dsimp only [a]; ring
      have ha_arg : (z + ((N + 1 : ℕ) : ℂ) * t) / 2 = a := rfl
      rw [ha_arg, ha2, Complex.tanh, Complex.sinh, Complex.cosh, Complex.exp_sub, Complex.exp_neg]
      field_simp [Complex.exp_ne_zero a]
    rw [tendsto_congr' hrepr]
    convert ((tendsto_const_nhds (x := (1 : ℂ))).sub hexp0).div
      ((tendsto_const_nhds (x := (1 : ℂ))).add hexp0) (by norm_num) using 1
    norm_num
  have htanh_neg : Tendsto
      (fun N : ℕ ↦ Complex.tanh ((z - (N : ℂ) * t) / 2)) atTop (𝓝 (-1)) := by
    have hexp0 : Tendsto
        (fun N : ℕ ↦ Complex.exp (z - (N : ℂ) * t)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun N : ℕ ↦ ‖Complex.exp (z - (N : ℂ) * t)‖) =
          fun N : ℕ ↦ Real.exp z.re * (Real.exp (-t)) ^ N := by
        ext N; rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; simp; ring
      rw [hnorm]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).const_mul (Real.exp z.re)
    have hrepr : ∀ᶠ N : ℕ in atTop,
        Complex.tanh ((z - (N : ℂ) * t) / 2) =
          (Complex.exp (z - (N : ℂ) * t) - 1) / (Complex.exp (z - (N : ℂ) * t) + 1) := by
      refine Filter.Eventually.of_forall fun N ↦ ?_
      let b : ℂ := (z - (N : ℂ) * t) / 2
      have hb2 : z - (N : ℂ) * t = b + b := by dsimp only [b]; ring
      have hb_arg : (z - (N : ℂ) * t) / 2 = b := rfl
      rw [hb_arg, hb2, Complex.tanh, Complex.sinh, Complex.cosh, Complex.exp_add, Complex.exp_neg]
      field_simp [Complex.exp_ne_zero b]
    rw [tendsto_congr' hrepr]
    convert (hexp0.sub (tendsto_const_nhds (x := (1 : ℂ)))).div
      (hexp0.add (tendsto_const_nhds (x := (1 : ℂ)))) (by norm_num) using 1
    norm_num
  have hlim1 : Tendsto
      (fun N : ℕ ↦ ((1 / 2 : ℂ) * Complex.tanh ((z + t) / 2) +
        ∑ k ∈ Finset.range N, term (z + t) k) -
        ((1 / 2 : ℂ) * Complex.tanh (z / 2) + ∑ k ∈ Finset.range N, term z k))
      atTop (𝓝 (theta2LogDerivR2 (z + t) t - theta2LogDerivR2 z t)) := by
    have h1 := ((hsumm_any (z + t)).hasSum.tendsto_sum_nat).const_add
      ((1 / 2 : ℂ) * Complex.tanh ((z + t) / 2))
    have h2 := ((hsumm_any z).hasSum.tendsto_sum_nat).const_add
      ((1 / 2 : ℂ) * Complex.tanh (z / 2))
    simpa [theta2LogDerivR2, term, tsum_mul_left] using h1.sub h2
  have hlim2 : Tendsto
      (fun N : ℕ ↦ (1 / 2 : ℂ) * Complex.tanh ((z + ((N + 1 : ℕ) : ℂ) * t) / 2) -
        (1 / 2 : ℂ) * Complex.tanh ((z - (N : ℂ) * t) / 2)) atTop (𝓝 1) := by
    convert (htanh_pos.const_mul (1 / 2 : ℂ)).sub (htanh_neg.const_mul (1 / 2 : ℂ)) using 2
    ring
  simp_rw [hpartial] at hlim1
  have heq1 := tendsto_nhds_unique hlim1 hlim2
  linear_combination heq1

private lemma iter_add_one_of_step {t : ℝ} {P : ℂ → Prop}
    (w : ℂ) (hP : ∀ m : ℤ, P (w + (m : ℤ) * t)) (f : ℂ → ℂ)
    (hf : ∀ u : ℂ, P u → f (u + t) = 1 + f u) (m : ℤ) :
    f (w + (m : ℂ) * t) = (m : ℂ) + f w := by
  induction m with
  | zero => rw [Int.cast_zero, zero_mul, add_zero, zero_add]
  | succ m ih =>
    have harg : w + (((m : ℤ) + 1 : ℤ) : ℂ) * t = (w + ((m : ℤ) : ℂ) * t) + t := by
      push_cast; ring
    rw [harg, hf _ (hP (m : ℤ)), ih]; push_cast; ring
  | pred m ih =>
    have harg : (w + ((-(m : ℤ) - 1 : ℤ) : ℂ) * t) + t = w + ((-(m : ℤ) : ℤ) : ℂ) * t := by
      push_cast; ring
    have hstep := hf _ (hP (-(m : ℤ) - 1))
    rw [harg, ih] at hstep; push_cast at hstep ⊢; linear_combination -hstep

private lemma iter_periodic_of_step (step : ℂ) (f : ℂ → ℂ)
    (hf : ∀ u : ℂ, f (u + step) = f u) (u : ℂ) (m : ℤ) :
    f (u + (m : ℂ) * step) = f u := by
  induction m with
  | zero => simp
  | succ m ih =>
    have harg : u + (((m : ℤ) + 1 : ℤ) : ℂ) * step = (u + ((m : ℤ) : ℂ) * step) + step := by
      push_cast; ring
    rw [harg, hf, ih]
  | pred m ih =>
    have harg : (u + ((-(m : ℤ) - 1 : ℤ) : ℂ) * step) + step = u + ((-(m : ℤ) : ℤ) : ℂ) * step := by
      push_cast; ring
    have hstep := hf (u + ((-(m : ℤ) - 1 : ℤ) : ℂ) * step)
    rw [harg, ih] at hstep; exact hstep.symm

private lemma theta2HalfImag_add_int_mul_two_pi_I_ne_zero (t : ℝ) (u : ℂ) (m : ℤ) :
    theta2HalfImag t (u + (m : ℂ) * (2 * Real.pi * I)) ≠ 0 ↔ theta2HalfImag t u ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have harg : u + (((m : ℤ) + 1 : ℤ) : ℂ) * (2 * Real.pi * I) =
        (u + ((m : ℤ) : ℂ) * (2 * Real.pi * I)) + 2 * Real.pi * I := by push_cast; ring
    rw [harg, theta2HalfImag_add_two_pi_I, ne_eq, neg_eq_zero, ← ne_eq]; exact ih
  | pred m ih =>
    have harg : (u + ((-(m : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * I)) + 2 * Real.pi * I =
        u + ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) := by push_cast; ring
    rw [← ih, ← harg, theta2HalfImag_add_two_pi_I]; exact neg_ne_zero.symm

private lemma theta2HalfImag_add_int_mul_ne_zero (t : ℝ) (u : ℂ) (m : ℤ) :
    theta2HalfImag t (u + (m : ℂ) * t) ≠ 0 ↔ theta2HalfImag t u ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have harg : u + (((m : ℤ) + 1 : ℤ) : ℂ) * t = (u + ((m : ℤ) : ℂ) * t) + t := by
      push_cast; ring
    rw [harg, theta2HalfImag_add_right t, mul_ne_zero_iff, and_iff_right (Complex.exp_ne_zero _)]
    exact ih
  | pred m ih =>
    have harg : (u + ((-(m : ℤ) - 1 : ℤ) : ℤ) * t) + t = u + ((-(m : ℤ) : ℤ) : ℂ) * t := by
      push_cast; ring
    rw [← ih, ← harg, theta2HalfImag_add_right t, mul_ne_zero_iff,
      and_iff_right (Complex.exp_ne_zero _)]

private lemma isBounded_range_of_norm_le (f : ℂ → ℂ) (C : ℝ) (hC : ∀ v : ℂ, ‖f v‖ ≤ C) :
    Bornology.IsBounded (Set.range f) :=
  (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := max C 0)).subset
    (Set.range_subset_iff.mpr fun v ↦
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hC v).trans (le_max_left _ _)))

private lemma exists_periodic_diff_theta2LogDerivR2 {t : ℝ} (ht : 0 < t) :
    ∃ (G H D₀ : ℂ → ℂ),
      IsOpen ({w : ℂ | |w.re| < t} ∩ {w : ℂ | G w ≠ 0} ∩ {w : ℂ | H w ≠ 0}) ∧
      Rectangle (-(t : ℂ) / 2) ((t : ℂ) / 2 + 2 * Real.pi * I) ⊆
        {w : ℂ | |w.re| < t} ∩ {w : ℂ | G w ≠ 0} ∩ {w : ℂ | H w ≠ 0} ∧
      DifferentiableOn ℂ D₀ ({w : ℂ | |w.re| < t} ∩ {w : ℂ | G w ≠ 0} ∩ {w : ℂ | H w ≠ 0}) ∧
      (∀ w ∈ {w : ℂ | |w.re| < t} ∩ {w : ℂ | G w ≠ 0} ∩ {w : ℂ | H w ≠ 0},
        w ≠ I * Real.pi → D₀ w = logDeriv (theta2HalfImag t) w - theta2LogDerivR2 w t) ∧
      (∀ w ∈ {w : ℂ | |w.re| < t} ∩ {w : ℂ | G w ≠ 0} ∩ {w : ℂ | H w ≠ 0},
        w + 2 * Real.pi * I ∈ {w : ℂ | |w.re| < t} ∩ {w : ℂ | G w ≠ 0} ∩ {w : ℂ | H w ≠ 0} →
        D₀ (w + 2 * Real.pi * I) = D₀ w) ∧
      (∀ w : ℂ, w.re = -t / 2 → 0 ≤ w.im → w.im ≤ 2 * Real.pi → D₀ (w + t) = D₀ w) ∧
      (∀ u : ℂ, (u - I * Real.pi) * G u = theta2HalfImag t u) ∧
      (∀ u : ℂ, (u - I * Real.pi) * H u = Complex.cosh (u / 2)) := by
  let R : Set ℂ := Rectangle (-(t : ℂ) / 2) ((t : ℂ) / 2 + 2 * Real.pi * I)
  have hmem_R : ∀ u : ℂ, -t / 2 ≤ u.re → u.re ≤ t / 2 → 0 ≤ u.im → u.im ≤ 2 * Real.pi → u ∈ R := by
    intro u hx1 hx2 hy1 hy2
    have hz0_re : (-(t : ℂ) / 2).re = -t / 2 := by simp
    have hz0_im : (-(t : ℂ) / 2).im = 0 := by simp
    have hw0_re : ((t : ℂ) / 2 + 2 * Real.pi * I).re = t / 2 := by simp
    have hw0_im : ((t : ℂ) / 2 + 2 * Real.pi * I).im = 2 * Real.pi := by simp
    simp only [R, Rectangle, reProdIm, hz0_re, hz0_im, hw0_re, hw0_im,
      Set.uIcc_of_le (show -t / 2 ≤ t / 2 by linarith),
      Set.uIcc_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
    exact ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have hR_parts : ∀ {u : ℂ}, u ∈ R →
      (-t / 2 ≤ u.re ∧ u.re ≤ t / 2) ∧ (0 ≤ u.im ∧ u.im ≤ 2 * Real.pi) := by
    intro u hu
    have hz0_re : (-(t : ℂ) / 2).re = -t / 2 := by simp
    have hz0_im : (-(t : ℂ) / 2).im = 0 := by simp
    have hw0_re : ((t : ℂ) / 2 + 2 * Real.pi * I).re = t / 2 := by simp
    have hw0_im : ((t : ℂ) / 2 + 2 * Real.pi * I).im = 2 * Real.pi := by simp
    simp only [R, Rectangle, reProdIm, hz0_re, hz0_im, hw0_re, hw0_im,
      Set.uIcc_of_le (show -t / 2 ≤ t / 2 by linarith),
      Set.uIcc_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)] at hu
    exact hu
  have hexp_pos : Complex.exp (I * Real.pi / 2) = I := by
    have : I * Real.pi / 2 = Real.pi / 2 * I := by ring
    rw [this, Complex.exp_pi_div_two_mul_I]
  have hexp_neg : Complex.exp (-(I * Real.pi / 2)) = -I := by
    rw [Complex.exp_neg, hexp_pos, inv_I]
  let F : ℂ → ℂ := theta2HalfImag t
  have hF_entire : Differentiable ℂ F := fun w ↦ (hasDerivAt_theta2HalfImag ht w).differentiableAt
  have hF_ana : AnalyticOnNhd ℂ F univ := fun w _ ↦ hF_entire.analyticAt w
  have hF_ipi : F (I * Real.pi) = 0 := by
    dsimp only [F]; rw [theta2HalfImag_apply]
    have h0 := jacobiTheta2_eq_zero_of_grid ht 1 0
    convert h0 using 2; push_cast; ring
  obtain ⟨huniq_zero, hder_ipi⟩ := theta2HalfImag_unique_simple_zero ht
  let G : ℂ → ℂ := dslope F (I * Real.pi)
  have hG_entire : Differentiable ℂ G :=
    differentiableOn_univ.mp (hF_ana.dslope (I * Real.pi)).differentiableOn
  have hG_fac : ∀ u : ℂ, (u - I * Real.pi) * G u = F u := fun u ↦ by
    have := sub_smul_dslope F (I * Real.pi) u
    rw [hF_ipi, sub_zero, smul_eq_mul] at this; exact this
  have hG_rect : ∀ w ∈ R, G w ≠ 0 := by
    intro w hw hGw
    by_cases hwpi : w = I * Real.pi
    · subst hwpi; dsimp only [G] at hGw; rw [dslope_same] at hGw; exact hder_ipi hGw
    · have hFw : F w = 0 := by rw [← hG_fac w, hGw, mul_zero]
      exact hwpi (huniq_zero w hw hFw)
  let H : ℂ → ℂ := dslope (fun u : ℂ ↦ Complex.cosh (u / 2)) (I * Real.pi)
  have hcosh_diff : Differentiable ℂ (fun u : ℂ ↦ Complex.cosh (u / 2)) := fun u ↦ by
    convert ((hasDerivAt_complex_cosh (u / 2)).comp u
      ((hasDerivAt_id' u).div_const (2 : ℂ))).differentiableAt using 1
    rfl
  have hcosh_ana : AnalyticOnNhd ℂ (fun u : ℂ ↦ Complex.cosh (u / 2)) univ := fun u _ ↦
    hcosh_diff.analyticAt u
  have hH_entire : Differentiable ℂ H :=
    differentiableOn_univ.mp (hcosh_ana.dslope (I * Real.pi)).differentiableOn
  have hcosh_ipi : Complex.cosh (I * Real.pi / 2) = 0 := by
    rw [Complex.cosh, hexp_pos, hexp_neg]; ring
  have hH_fac : ∀ u : ℂ, (u - I * Real.pi) * H u = Complex.cosh (u / 2) := fun u ↦ by
    have := sub_smul_dslope (fun z : ℂ ↦ Complex.cosh (z / 2)) (I * Real.pi) u
    rw [hcosh_ipi, sub_zero, smul_eq_mul] at this; exact this
  have hH_ipi : H (I * Real.pi) = I / 2 := by
    dsimp only [H]; rw [dslope_same]
    have hd : HasDerivAt (fun u : ℂ ↦ Complex.cosh (u / 2))
        (Complex.sinh (I * Real.pi / 2) * (1 / 2)) (I * Real.pi) :=
      (hasDerivAt_complex_cosh _).comp (I * Real.pi) ((hasDerivAt_id' _).div_const (2 : ℂ))
    rw [hd.deriv, Complex.sinh, hexp_pos, hexp_neg]; ring
  have hH_rect : ∀ w ∈ R, H w ≠ 0 := by
    intro w hw hHw
    by_cases hwpi : w = I * Real.pi
    · subst hwpi; rw [hH_ipi] at hHw; simp [Complex.I_ne_zero] at hHw
    · have hcw : Complex.cosh (w / 2) = 0 := by rw [← hH_fac w, hHw, mul_zero]
      obtain ⟨k, hk⟩ := (complex_cosh_eq_zero _).mp hcw
      have him_eq : w.im = (2 * (k : ℝ) + 1) * Real.pi := by
        have := congrArg Complex.im hk; simp at this; linarith
      have hw_im := (hR_parts hw).2
      have hk0 : k = 0 := by
        have hk_lo : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 :=
          nonneg_of_mul_nonneg_left (by linarith [hw_im.1]) Real.pi_pos
        have hk_hi : 2 * (k : ℝ) + 1 ≤ 2 :=
          (mul_le_mul_iff_of_pos_right Real.pi_pos).mp (by linarith [hw_im.2])
        have : (0 : ℤ) ≤ 2 * k + 1 := by exact_mod_cast hk_lo
        have : 2 * k + 1 ≤ 2 := by exact_mod_cast hk_hi
        omega
      subst hk0; apply hwpi
      simpa [mul_comm] using hk
  let K : ℂ → ℂ := dslope (fun u : ℂ ↦ (1 / 2 : ℂ) * Complex.sinh (u / 2) - H u) (I * Real.pi)
  have hsinh_diff : Differentiable ℂ (fun u : ℂ ↦ Complex.sinh (u / 2)) := fun u ↦ by
    convert ((hasDerivAt_complex_sinh (u / 2)).comp u
      ((hasDerivAt_id' u).div_const (2 : ℂ))).differentiableAt using 1
    rfl
  have hK_diff : Differentiable ℂ (fun u : ℂ ↦ (1 / 2 : ℂ) * Complex.sinh (u / 2) - H u) :=
    (hsinh_diff.const_mul (1 / 2 : ℂ)).sub hH_entire
  have hK_ana : AnalyticOnNhd ℂ (fun u : ℂ ↦ (1 / 2 : ℂ) * Complex.sinh (u / 2) - H u) univ :=
    fun u _ ↦ hK_diff.analyticAt u
  have hK_entire : Differentiable ℂ K :=
    differentiableOn_univ.mp (hK_ana.dslope (I * Real.pi)).differentiableOn
  have hK_at_ipi : (1 / 2 : ℂ) * Complex.sinh (I * Real.pi / 2) - H (I * Real.pi) = 0 := by
    rw [hH_ipi, Complex.sinh, hexp_pos, hexp_neg]; ring
  let D₀ : ℂ → ℂ := fun w ↦
    logDeriv G w - K w / H w -
      Complex.sinh w * ∑' k : ℕ, (Complex.cosh (((k + 1 : ℕ) : ℂ) * t) + Complex.cosh w)⁻¹
  let V : Set ℂ := {w : ℂ | |w.re| < t} ∩ {w : ℂ | G w ≠ 0} ∩ {w : ℂ | H w ≠ 0}
  have hV_open : IsOpen V :=
    ((isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (hG_entire.continuous.isOpen_preimage _ isOpen_ne)).inter
      (hH_entire.continuous.isOpen_preimage _ isOpen_ne)
  have hR_sub_V : R ⊆ V := by
    intro w hw
    obtain ⟨⟨hw1, hw2⟩, _⟩ := hR_parts hw
    have hdiv_neg : -t / 2 = -(t / 2) := by ring
    rw [hdiv_neg] at hw1
    exact ⟨⟨abs_lt.mpr ⟨lt_of_lt_of_le (neg_lt_neg (half_lt_self ht)) hw1,
      lt_of_le_of_lt hw2 (half_lt_self ht)⟩, hG_rect w hw⟩, hH_rect w hw⟩
  have hD₀_diff : DifferentiableOn ℂ D₀ V := by
    intro w hw
    have hd1 : DifferentiableAt ℂ (logDeriv G) w :=
      ((hG_entire.analyticAt w).deriv.differentiableAt).div (hG_entire w) hw.1.2
    have hd2 : DifferentiableAt ℂ (fun u ↦ K u / H u) w := (hK_entire w).div (hH_entire w) hw.2
    have hd3 : DifferentiableAt ℂ (fun u ↦ Complex.sinh u *
        ∑' k : ℕ, (Complex.cosh (((k + 1 : ℕ) : ℂ) * t) + Complex.cosh u)⁻¹) w := by
      refine (hasDerivAt_complex_sinh w).differentiableAt.mul ?_
      exact (differentiableOn_theta2LogDerivR2_tail ht).differentiableAt
        ((isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).mem_nhds hw.1.1)
    exact ((hd1.sub hd2).sub hd3).differentiableWithinAt
  have hD₀_eq_diff : ∀ w ∈ V, w ≠ I * Real.pi → D₀ w = logDeriv F w - theta2LogDerivR2 w t := by
    intro w hw hwpi
    have hsub_ne : w - I * Real.pi ≠ 0 := sub_ne_zero.mpr hwpi
    have hF_fac : F w = (w - I * Real.pi) * G w := (hG_fac w).symm
    have hF_der : deriv F w = G w + (w - I * Real.pi) * deriv G w := by
      have hd : HasDerivAt (fun u ↦ (u - I * Real.pi) * G u)
          (1 * G w + (w - I * Real.pi) * deriv G w) w :=
        ((hasDerivAt_id w).sub_const _).mul (hG_entire w).hasDerivAt
      have hfun : (fun u ↦ (u - I * Real.pi) * G u) = F := funext hG_fac
      rw [hfun] at hd; simpa using hd.deriv
    have hlogG : logDeriv G w = logDeriv F w - (w - I * Real.pi)⁻¹ := by
      have hGw : G w ≠ 0 := hw.1.2
      simp only [logDeriv_apply, hF_fac, hF_der]
      field_simp [hsub_ne, hGw]; ring
    have hK_fac : (1 / 2 : ℂ) * Complex.sinh (w / 2) - H w = (w - I * Real.pi) * K w := by
      have := sub_smul_dslope (fun u : ℂ ↦ (1 / 2 : ℂ) * Complex.sinh (u / 2) - H u)
        (I * Real.pi) w
      rw [hK_at_ipi, sub_zero, smul_eq_mul] at this; exact this.symm
    have hKH : K w / H w = (1 / 2 : ℂ) * Complex.tanh (w / 2) - (w - I * Real.pi)⁻¹ := by
      have hHw : H w ≠ 0 := hw.2
      rw [Complex.tanh_eq_sinh_div_cosh, ← hH_fac w]
      have hK_val : K w = ((1 / 2 : ℂ) * Complex.sinh (w / 2) - H w) * (w - I * Real.pi)⁻¹ := by
        rw [hK_fac]; field_simp [hsub_ne]
      rw [hK_val]; field_simp [hsub_ne, hHw]
    dsimp only [D₀, theta2LogDerivR2]; rw [hlogG, hKH]; ring
  have hper_im : ∀ w ∈ V, w + 2 * Real.pi * I ∈ V → D₀ (w + 2 * Real.pi * I) = D₀ w := by
    intro w hw hw'
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (hV_open.inter (hV_open.preimage (continuous_id.add continuous_const))) w ⟨hw, hw'⟩
    let δ : ℝ := if w.re = 0 then r / 4 else 0
    let c : ℂ := w + (δ : ℂ)
    have hc_mem : c ∈ Metric.ball w r := by
      rw [mem_ball_iff_norm, show c - w = (δ : ℂ) by dsimp only [c]; ring,
        Complex.norm_real, Real.norm_eq_abs]
      dsimp only [δ]; split_ifs
      · rw [abs_of_pos (by positivity)]; linarith
      · simpa using hr
    have hc_re : c.re ≠ 0 := by
      dsimp only [c, δ]; split_ifs with h0
      · simp [h0, hr.ne']
      · simpa using h0
    have hev_c : (fun u ↦ D₀ (u + 2 * Real.pi * I)) =ᶠ[𝓝 c] D₀ := by
      have hopen_ne : IsOpen ({u : ℂ | u.re ≠ 0} ∩ Metric.ball w r) :=
        (isOpen_ne.preimage Complex.continuous_re).inter Metric.isOpen_ball
      filter_upwards [hopen_ne.mem_nhds ⟨hc_re, hc_mem⟩] with u hu
      obtain ⟨huV, huV'⟩ := hball hu.2
      have huV'' : u + 2 * Real.pi * I ∈ V := by simpa using huV'
      have hne1 : u ≠ I * Real.pi := fun h ↦ hu.1 (by simp [h])
      have hne2 : u + 2 * Real.pi * I ≠ I * Real.pi := fun h ↦ hu.1 (by
        calc u.re = (u + 2 * Real.pi * I).re := by simp
          _ = (I * Real.pi).re := congrArg Complex.re h
          _ = 0 := by simp)
      rw [hD₀_eq_diff _ huV'' hne2, hD₀_eq_diff _ huV hne1,
        logDeriv_theta2HalfImag_add_two_pi_I ht, theta2LogDerivR2_add_two_pi_I]
    have hana1 : AnalyticOnNhd ℂ (fun u ↦ D₀ (u + 2 * Real.pi * I)) (Metric.ball w r) :=
      fun u hu ↦ ((hD₀_diff.analyticOnNhd hV_open) _ (hball hu).2).comp
        (analyticAt_id.add analyticAt_const)
    have hana2 : AnalyticOnNhd ℂ D₀ (Metric.ball w r) :=
      fun u hu ↦ (hD₀_diff.analyticOnNhd hV_open) _ (hball hu).1
    exact hana1.eqOn_of_preconnected_of_eventuallyEq hana2 (convex_ball w r).isPreconnected
      hc_mem hev_c (Metric.mem_ball_self hr)
  have hper_re : ∀ w : ℂ, w.re = -t / 2 → 0 ≤ w.im → w.im ≤ 2 * Real.pi → D₀ (w + t) = D₀ w := by
    intro w hw_re hw_im0 hw_im2
    have hw_rect : w ∈ R := hmem_R w (by linarith) (by linarith) hw_im0 hw_im2
    have hwt_rect : w + t ∈ R := hmem_R (w + t) (by simp [hw_re]; linarith)
      (by simp [hw_re]; linarith) (by simp [hw_im0]) (by simp [hw_im2])
    have hw_ne : w ≠ I * Real.pi := fun h ↦ by
      have := congrArg Complex.re h; simp [hw_re] at this; linarith
    have hwt_ne : w + t ≠ I * Real.pi := fun h ↦ by
      have := congrArg Complex.re h; simp [hw_re] at this; linarith
    have hFw : F w ≠ 0 := fun hF0 ↦ hw_ne (huniq_zero w hw_rect hF0)
    rw [hD₀_eq_diff _ (hR_sub_V hwt_rect) hwt_ne, hD₀_eq_diff _ (hR_sub_V hw_rect) hw_ne,
      logDeriv_theta2HalfImag_add_right ht hFw, theta2LogDerivR2_add_right ht hFw]; ring
  exact ⟨G, H, D₀, hV_open, hR_sub_V, hD₀_diff, hD₀_eq_diff, hper_im, hper_re, hG_fac, hH_fac⟩

private lemma theta2LogDerivR2_eq_div_on_rect {t : ℝ} (ht : 0 < t) :
    ∀ w ∈ Rectangle (-(t : ℂ) / 2) ((t : ℂ) / 2 + 2 * Real.pi * I),
      theta2HalfImag t w ≠ 0 → logDeriv (theta2HalfImag t) w = theta2LogDerivR2 w t := by
  intro w hw_R hFw
  let R : Set ℂ := Rectangle (-(t : ℂ) / 2) ((t : ℂ) / 2 + 2 * Real.pi * I)
  have hmem_R : ∀ u : ℂ, -t / 2 ≤ u.re → u.re ≤ t / 2 → 0 ≤ u.im → u.im ≤ 2 * Real.pi → u ∈ R := by
    intro u hx1 hx2 hy1 hy2
    have hz0_re : (-(t : ℂ) / 2).re = -t / 2 := by simp
    have hz0_im : (-(t : ℂ) / 2).im = 0 := by simp
    have hw0_re : ((t : ℂ) / 2 + 2 * Real.pi * I).re = t / 2 := by simp
    have hw0_im : ((t : ℂ) / 2 + 2 * Real.pi * I).im = 2 * Real.pi := by simp
    simp only [R, Rectangle, reProdIm, hz0_re, hz0_im, hw0_re, hw0_im,
      Set.uIcc_of_le (show -t / 2 ≤ t / 2 by linarith),
      Set.uIcc_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
    exact ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have hR_parts : ∀ {u : ℂ}, u ∈ R →
      (-t / 2 ≤ u.re ∧ u.re ≤ t / 2) ∧ (0 ≤ u.im ∧ u.im ≤ 2 * Real.pi) := by
    intro u hu
    have hz0_re : (-(t : ℂ) / 2).re = -t / 2 := by simp
    have hz0_im : (-(t : ℂ) / 2).im = 0 := by simp
    have hw0_re : ((t : ℂ) / 2 + 2 * Real.pi * I).re = t / 2 := by simp
    have hw0_im : ((t : ℂ) / 2 + 2 * Real.pi * I).im = 2 * Real.pi := by simp
    simp only [R, Rectangle, reProdIm, hz0_re, hz0_im, hw0_re, hw0_im,
      Set.uIcc_of_le (show -t / 2 ≤ t / 2 by linarith),
      Set.uIcc_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)] at hu
    exact hu
  let F : ℂ → ℂ := theta2HalfImag t
  have hF_ipi : F (I * Real.pi) = 0 := by
    dsimp only [F]; rw [theta2HalfImag_apply]
    have h0 := jacobiTheta2_eq_zero_of_grid ht 1 0
    convert h0 using 2; push_cast; ring
  obtain ⟨G, H, D₀, hV_open, hR_sub_V, hD₀_diff, hD₀_eq_diff, hper_im, hper_re, hG_fac, hH_fac⟩ :=
    exists_periodic_diff_theta2LogDerivR2 ht
  let V : Set ℂ := {w : ℂ | |w.re| < t} ∩ {w : ℂ | G w ≠ 0} ∩ {w : ℂ | H w ≠ 0}
  let fold : ℂ → ℂ := fun u ↦
    u - (⌊(u.re + t / 2) / t⌋ : ℂ) * t - (⌊u.im / (2 * Real.pi)⌋ : ℂ) * (2 * Real.pi * I)
  have hfold_mem : ∀ u : ℂ, fold u ∈ R := by
    intro u
    have hx1 : (⌊(u.re + t / 2) / t⌋ : ℝ) * t ≤ u.re + t / 2 := (le_div_iff₀ ht).mp (Int.floor_le _)
    have hx2 : u.re + t / 2 < ((⌊(u.re + t / 2) / t⌋ : ℝ) + 1) * t := by
      exact_mod_cast (div_lt_iff₀ ht).mp (Int.lt_floor_add_one ((u.re + t / 2) / t))
    have hy1 : (⌊u.im / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ u.im :=
      (le_div_iff₀ (by positivity)).mp (Int.floor_le _)
    have hy2 : u.im < ((⌊u.im / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) := by
      exact_mod_cast (div_lt_iff₀ (by positivity)).mp (Int.lt_floor_add_one (u.im / (2 * Real.pi)))
    refine hmem_R (fold u) ?_ ?_ ?_ ?_ <;> (dsimp only [fold]; simp; linarith)
  have hfold_eq_on_R : ∀ u ∈ R, D₀ (fold u) = D₀ u := by
    intro u hu
    obtain ⟨⟨hu_re1, hu_re2⟩, ⟨hu_im1, hu_im2⟩⟩ := hR_parts hu
    have hkx : ⌊(u.re + t / 2) / t⌋ = if u.re = t / 2 then 1 else 0 := by
      split_ifs with htop
      · have : (u.re + t / 2) / t = 1 := by rw [htop]; field_simp [ht.ne']; ring
        rw [this]; norm_num
      · apply Int.floor_eq_iff.mpr
        have hlt : u.re < t / 2 := lt_of_le_of_ne hu_re2 htop
        exact ⟨by norm_num; exact div_nonneg (by linarith) ht.le,
          by norm_num; exact (div_lt_one ht).mpr (by linarith)⟩
    have hky : ⌊u.im / (2 * Real.pi)⌋ = if u.im = 2 * Real.pi then 1 else 0 := by
      split_ifs with htop
      · have : u.im / (2 * Real.pi) = 1 := by rw [htop]; field_simp [Real.pi_ne_zero]
        rw [this]; norm_num
      · apply Int.floor_eq_iff.mpr
        have hlt : u.im < 2 * Real.pi := lt_of_le_of_ne hu_im2 htop
        exact ⟨by norm_num; exact div_nonneg hu_im1 (by positivity),
          by norm_num; exact (div_lt_one (by positivity)).mpr hlt⟩
    dsimp only [fold]; rw [hkx, hky]
    split_ifs with hx hy
    · simp only [Int.cast_one, one_mul]
      have h1 : u - t - 2 * Real.pi * I + 2 * Real.pi * I = u - t := by ring
      have h2 : u - t + t = u := by ring
      have hu_sub_t : u - t ∈ R := hmem_R (u - t) (by simp; linarith) (by simp; linarith)
        (by simp [hu_im1]) (by simp [hu_im2])
      have hu_sub_both : u - t - 2 * Real.pi * I ∈ R := hmem_R (u - t - 2 * Real.pi * I)
        (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      have hp1 := hper_im (u - t - 2 * Real.pi * I) (hR_sub_V hu_sub_both)
        (by rw [h1]; exact hR_sub_V hu_sub_t)
      rw [h1] at hp1
      have hp2 := hper_re (u - t) (by simp [hx]; ring) (by simp [hu_im1]) (by simp [hu_im2])
      rw [h2] at hp2; exact hp1.symm.trans hp2.symm
    · simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, sub_zero]
      have h2 : u - t + t = u := by ring
      have hp2 := hper_re (u - t) (by simp [hx]; ring) (by simp [hu_im1]) (by simp [hu_im2])
      rw [h2] at hp2; exact hp2.symm
    · simp only [Int.cast_zero, zero_mul, sub_zero, Int.cast_one, one_mul]
      have h1 : u - 2 * Real.pi * I + 2 * Real.pi * I = u := by ring
      have hu_sub_im : u - 2 * Real.pi * I ∈ R := hmem_R (u - 2 * Real.pi * I)
        (by simp [hu_re1]) (by simp [hu_re2]) (by simp; linarith) (by simp; linarith)
      have hp1 := hper_im (u - 2 * Real.pi * I) (hR_sub_V hu_sub_im) (by rw [h1]; exact hR_sub_V hu)
      rw [h1] at hp1; exact hp1.symm
    · simp
  let D : ℂ → ℂ := fun u ↦ D₀ (fold u)
  have hD_diff : Differentiable ℂ D := by
    intro u₀
    let kx₀ : ℤ := ⌊(u₀.re + t / 2) / t⌋
    let ky₀ : ℤ := ⌊u₀.im / (2 * Real.pi)⌋
    let w₀ : ℂ := fold u₀
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_open w₀ (hR_sub_V (hfold_mem u₀))
    let r' : ℝ := min r (min (t / 4) (Real.pi / 2))
    have hr' : 0 < r' := by dsimp only [r']; positivity
    have hshift0_diff : DifferentiableAt ℂ
        (fun u ↦ D₀ (u - (kx₀ : ℂ) * t - (ky₀ : ℂ) * (2 * Real.pi * I))) u₀ :=
      DifferentiableAt.comp u₀
        (((hD₀_diff.analyticOnNhd hV_open) w₀ (hR_sub_V (hfold_mem u₀))).differentiableAt)
        ((differentiableAt_id.sub (differentiableAt_const _)).sub (differentiableAt_const _))
    refine hshift0_diff.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds u₀ hr'] with u hu
    rw [mem_ball_iff_norm] at hu
    let u' : ℂ := u - (kx₀ : ℂ) * t - (ky₀ : ℂ) * (2 * Real.pi * I)
    have hu'_w₀ : ‖u' - w₀‖ < r' := by
      have : u' - w₀ = u - u₀ := by dsimp only [u', w₀, fold, kx₀, ky₀]; ring
      rw [this]; exact hu
    have hu'_V : u' ∈ V := hball (mem_ball_iff_norm.mpr (hu'_w₀.trans_le (min_le_left _ _)))
    obtain ⟨⟨hw₀_re1, _⟩, ⟨hw₀_im1, _⟩⟩ := hR_parts (hfold_mem u₀)
    have hre_diff : |u'.re - w₀.re| < t / 4 := by
      calc |u'.re - w₀.re| = |(u' - w₀).re| := by simp
        _ ≤ ‖u' - w₀‖ := Complex.abs_re_le_norm _
        _ < r' := hu'_w₀
        _ ≤ t / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have him_diff : |u'.im - w₀.im| < Real.pi / 2 := by
      calc |u'.im - w₀.im| = |(u' - w₀).im| := by simp
        _ ≤ ‖u' - w₀‖ := Complex.abs_im_le_norm _
        _ < r' := hu'_w₀
        _ ≤ Real.pi / 2 := (min_le_right _ _).trans (min_le_right _ _)
    rw [abs_lt] at hre_diff him_diff
    have hw₀_re_hi : w₀.re < t / 2 := by
      have := (div_lt_iff₀ ht).mp (Int.lt_floor_add_one ((u₀.re + t / 2) / t))
      dsimp only [w₀, fold, kx₀]; simp; linarith
    have hw₀_im_hi : w₀.im < 2 * Real.pi := by
      have := (div_lt_iff₀ (by positivity)).mp (Int.lt_floor_add_one (u₀.im / (2 * Real.pi)))
      dsimp only [w₀, fold, ky₀]; simp; linarith
    have hkx_cases : ⌊(u.re + t / 2) / t⌋ =
        if u'.re < -t / 2 then kx₀ - 1 else if u'.re < t / 2 then kx₀ else kx₀ + 1 := by
      rw [show u.re = u'.re + (kx₀ : ℝ) * t by dsimp only [u']; simp]
      split_ifs with hlt1 hlt2
      · apply Int.floor_eq_iff.mpr; push_cast
        exact ⟨(le_div_iff₀ ht).mpr (by nlinarith), (div_lt_iff₀ ht).mpr (by nlinarith)⟩
      · apply Int.floor_eq_iff.mpr
        exact ⟨(le_div_iff₀ ht).mpr (by nlinarith), (div_lt_iff₀ ht).mpr (by nlinarith)⟩
      · apply Int.floor_eq_iff.mpr; push_cast
        exact ⟨(le_div_iff₀ ht).mpr (by nlinarith), (div_lt_iff₀ ht).mpr (by nlinarith)⟩
    have hky_cases : ⌊u.im / (2 * Real.pi)⌋ =
        if u'.im < 0 then ky₀ - 1 else if u'.im < 2 * Real.pi then ky₀ else ky₀ + 1 := by
      rw [show u.im = u'.im + (ky₀ : ℝ) * (2 * Real.pi) by dsimp only [u']; simp]
      split_ifs with hlt1 hlt2
      · apply Int.floor_eq_iff.mpr; push_cast
        exact ⟨(le_div_iff₀ (by positivity)).mpr (by nlinarith),
          (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩
      · apply Int.floor_eq_iff.mpr
        exact ⟨(le_div_iff₀ (by positivity)).mpr (by nlinarith),
          (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩
      · apply Int.floor_eq_iff.mpr; push_cast
        exact ⟨(le_div_iff₀ (by positivity)).mpr (by nlinarith),
          (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩
    have hshift_y : ∀ v : ℂ, |v.re| < t → G v ≠ 0 → H v ≠ 0 →
        (v.im < 0 → v + 2 * Real.pi * I ∈ V → D₀ (v + 2 * Real.pi * I) = D₀ v) ∧
        (2 * Real.pi ≤ v.im → v - 2 * Real.pi * I ∈ V → D₀ (v - 2 * Real.pi * I) = D₀ v) := by
      intro v hv_re hGv hHv
      refine ⟨fun _ hvV ↦ hper_im v ⟨⟨hv_re, hGv⟩, hHv⟩ hvV, fun _ hvV ↦ ?_⟩
      have h1 : v - 2 * Real.pi * I + 2 * Real.pi * I = v := by ring
      have hp := hper_im (v - 2 * Real.pi * I) hvV (by rw [h1]; exact ⟨⟨hv_re, hGv⟩, hHv⟩)
      rw [h1] at hp; exact hp.symm
    have hV_shift_y : ∀ (s : ℝ), s = 1 ∨ s = -1 →
        u'.im ≠ Real.pi →
        (u' + (s : ℂ) * (2 * Real.pi * I)).im ≠ Real.pi →
        u' + (s : ℂ) * (2 * Real.pi * I) ∈ V := by
      intro s hs hu'_im_ne him_ne
      let w' : ℂ := u' + (s : ℂ) * (2 * Real.pi * I)
      have hw'_ne : w' ≠ I * Real.pi := fun h ↦ him_ne (by change w'.im = Real.pi; rw [h]; simp)
      have hu'_ne : u' ≠ I * Real.pi := fun h ↦ hu'_im_ne (by rw [h]; simp)
      have hFu' : F u' ≠ 0 := by
        intro hF0
        have := hG_fac u'; dsimp only [F] at hF0; rw [hF0] at this
        exact hu'_V.1.2 ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hu'_ne))
      have hFw' : F w' ≠ 0 := by
        rcases hs with rfl | rfl
        · have hw'_eq : w' = u' + 2 * Real.pi * I := by dsimp only [w']; push_cast; ring
          rw [hw'_eq]; dsimp only [F]; rw [theta2HalfImag_add_two_pi_I]; exact neg_ne_zero.mpr hFu'
        · have hu'_eq : u' = w' + 2 * Real.pi * I := by dsimp only [w']; push_cast; ring
          intro hF0; apply hFu'; rw [hu'_eq]; dsimp only [F] at hF0 ⊢
          rw [theta2HalfImag_add_two_pi_I, hF0, neg_zero]
      have hGw' : G w' ≠ 0 := by
        intro hG0
        have := hG_fac w'; rw [hG0, mul_zero] at this; exact hFw' this.symm
      have hcu' : Complex.cosh (u' / 2) ≠ 0 := by
        intro hc0
        have := hH_fac u'; rw [hc0] at this
        exact hu'_V.2 ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hu'_ne))
      have hcw' : Complex.cosh (w' / 2) ≠ 0 := by
        have harg : w' / 2 = u' / 2 + Real.pi * I * (s : ℂ) := by dsimp only [w']; ring
        rw [harg, Complex.cosh_add]
        rcases hs with rfl | rfl
        · push_cast
          rw [mul_one, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi, Complex.sin_pi]
          simpa using hcu'
        · push_cast
          rw [mul_neg_one, Complex.cosh_neg, Complex.sinh_neg, Complex.cosh_mul_I,
            Complex.sinh_mul_I, Complex.cos_pi, Complex.sin_pi]
          simpa using hcu'
      have hHw' : H w' ≠ 0 := by
        intro hH0
        have := hH_fac w'; rw [hH0, mul_zero] at this; exact hcw' this.symm
      have hre_lt : |w'.re| < t := by
        have h1 : w'.re = u'.re := by dsimp only [w']; simp
        rw [h1]; exact hu'_V.1.1
      simp only [V, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨⟨hre_lt, hGw'⟩, hHw'⟩
    have hshift_x : ∀ v : ℂ, v.re ∈ Set.Ioo (-3 * t / 4) (-t / 4) →
        v + t ∈ V → D₀ (v + t) = D₀ v := by
      intro v hv_re hvt_V
      have hv_lo4 : -3 * t < 4 * v.re := by
        have h := mul_lt_mul_of_pos_left hv_re.1 (by norm_num : (0 : ℝ) < 4)
        linarith only [h]
      have hv_hi4 : 4 * v.re < -t := by
        have h := mul_lt_mul_of_pos_left hv_re.2 (by norm_num : (0 : ℝ) < 4)
        linarith only [h]
      have hv_ne : v ≠ I * Real.pi := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith only [hv_hi4, ht, this]
      have hvt_ne : v + t ≠ I * Real.pi := fun h ↦ by
        have := congrArg Complex.re h
        rw [Complex.add_re, Complex.ofReal_re, Complex.I_mul_re,
          Complex.ofReal_im, neg_zero] at this
        linarith only [hv_lo4, ht, this]
      have hGvt : G (v + t) ≠ 0 := hvt_V.1.2
      have hFvt : F (v + t) ≠ 0 := by
        intro hF0
        have := hG_fac (v + t); dsimp only [F] at hF0; rw [hF0] at this
        rcases mul_eq_zero.mp this with h0 | hG0
        · exact sub_ne_zero.mpr hvt_ne h0
        · exact hGvt hG0
      have hFv : F v ≠ 0 := fun hF0 ↦ hFvt (by
        dsimp only [F] at hF0 ⊢; rw [theta2HalfImag_add_right t, hF0, mul_zero])
      have hGv : G v ≠ 0 := fun hG0 ↦ hFv (by
        have := hG_fac v; rw [hG0, mul_zero] at this; exact this.symm)
      have hHv : H v ≠ 0 := by
        intro hH0
        have hcv : Complex.cosh (v / 2) = 0 := by
          have := hH_fac v; rw [hH0, mul_zero] at this; exact this.symm
        obtain ⟨k, hk⟩ := (complex_cosh_eq_zero _).mp hcv
        have := congrArg Complex.re hk; simp at this; linarith only [hv_hi4, ht, this]
      have hv_V : v ∈ V := by
        simp only [V, Set.mem_inter_iff, Set.mem_ofPred_eq, abs_lt]
        exact ⟨⟨⟨by linarith only [hv_lo4, ht], by linarith only [hv_hi4, ht]⟩, hGv⟩, hHv⟩
      rw [hD₀_eq_diff _ hvt_V hvt_ne, hD₀_eq_diff _ hv_V hv_ne,
        logDeriv_theta2HalfImag_add_right ht hFv, theta2LogDerivR2_add_right ht hFv]; ring
    let u₁ : ℂ := u' - ((⌊u.im / (2 * Real.pi)⌋ - ky₀ : ℤ) : ℂ) * (2 * Real.pi * I)
    have hfold_eq : fold u = u₁ - ((⌊(u.re + t / 2) / t⌋ - kx₀ : ℤ) : ℂ) * t := by
      dsimp only [fold, u₁, u']; push_cast; ring
    have hu₁_eq_V : D₀ u₁ = D₀ u' ∧ u₁ ∈ V := by
      dsimp only [u₁]; rw [hky_cases]
      split_ifs with hy1 hy2
      · have harg : u' - ((ky₀ - 1 - ky₀ : ℤ) : ℂ) * (2 * Real.pi * I) = u' + 2 * Real.pi * I := by
          push_cast; ring
        rw [harg]
        have hw_V : u' + 2 * Real.pi * I ∈ V := by
          convert hV_shift_y 1 (Or.inl rfl) (by linarith [Real.pi_pos]) (by simp; linarith) using 1
          push_cast; ring
        exact ⟨(hshift_y u' hu'_V.1.1 hu'_V.1.2 hu'_V.2).1 hy1 hw_V, hw_V⟩
      · have harg : u' - ((ky₀ - ky₀ : ℤ) : ℂ) * (2 * Real.pi * I) = u' := by push_cast; ring
        rw [harg]
        exact ⟨rfl, hu'_V⟩
      · have harg : u' - ((ky₀ + 1 - ky₀ : ℤ) : ℂ) * (2 * Real.pi * I) = u' - 2 * Real.pi * I := by
          push_cast; ring
        rw [harg]
        have hw_V : u' - 2 * Real.pi * I ∈ V := by
          convert hV_shift_y (-1) (Or.inr rfl) (by linarith [not_lt.mp hy2, Real.pi_pos])
            (by simp; linarith [not_lt.mp hy2]) using 1
          push_cast; ring
        exact ⟨(hshift_y u' hu'_V.1.1 hu'_V.1.2 hu'_V.2).2 (not_lt.mp hy2) hw_V, hw_V⟩
    have hu₁_eq : D₀ u₁ = D₀ u' := hu₁_eq_V.1
    have hu₁_V : u₁ ∈ V := hu₁_eq_V.2
    have hu₁_im : 0 ≤ u₁.im ∧ u₁.im ≤ 2 * Real.pi := by
      have h1 : u₁.im = (fold u).im := by rw [hfold_eq]; simp
      rw [h1]; exact (hR_parts (hfold_mem u)).2
    have hu₁_re : u₁.re = u'.re := by dsimp only [u₁]; simp
    dsimp only [D]; rw [hfold_eq, hkx_cases]
    split_ifs with hx1 hx2
    · have harg : u₁ - ((kx₀ - 1 - kx₀ : ℤ) : ℂ) * t = u₁ + t := by push_cast; ring
      rw [harg]
      have hu₁t_R : u₁ + t ∈ R := hmem_R (u₁ + t)
        (by rw [Complex.add_re, Complex.ofReal_re]; linarith [hu₁_re, hre_diff.1, hw₀_re1])
        (by rw [Complex.add_re, Complex.ofReal_re]; linarith [hu₁_re, hx1])
        (by simp [hu₁_im.1]) (by simp [hu₁_im.2])
      rw [hshift_x u₁ ⟨by linarith [hu₁_re], by linarith [hu₁_re]⟩ (hR_sub_V hu₁t_R), hu₁_eq]
    · have harg : u₁ - ((kx₀ - kx₀ : ℤ) : ℂ) * t = u₁ := by push_cast; ring
      rw [harg, hu₁_eq]
    · have harg : u₁ - ((kx₀ + 1 - kx₀ : ℤ) : ℂ) * t = u₁ - t := by push_cast; ring
      rw [harg]
      have h1 : (u₁ - t) + t = u₁ := by ring
      have hp := hshift_x (u₁ - t) ⟨by simp [hu₁_re]; linarith [not_lt.mp hx2],
        by simp [hu₁_re]; linarith⟩ (by rwa [h1])
      rw [h1] at hp; rw [← hp, hu₁_eq]
  obtain ⟨M, hM⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    (hD₀_diff.continuousOn.mono hR_sub_V)
  have hD_const : ∀ u : ℂ, D u = D 0 := fun u ↦
    hD_diff.apply_eq_apply_of_bounded
      (isBounded_range_of_norm_le D M fun v ↦ hM (fold v) (hfold_mem v)) u 0
  have hD_zero : D 0 = 0 := by
    have h0_R : (0 : ℂ) ∈ R := hmem_R 0
      (by rw [Complex.zero_re]; linarith)
      (by rw [Complex.zero_re]; linarith)
      (by rw [Complex.zero_im])
      (by rw [Complex.zero_im]; positivity)
    have h0_ne : (0 : ℂ) ≠ I * Real.pi := fun h ↦ by
      have := congrArg Complex.im h
      rw [Complex.zero_im, Complex.I_mul_im, Complex.ofReal_re] at this
      linarith [Real.pi_pos]
    calc D 0
        = D₀ (fold 0) := rfl
      _ = D₀ 0 := hfold_eq_on_R 0 h0_R
      _ = logDeriv F 0 - theta2LogDerivR2 0 t := hD₀_eq_diff 0 (hR_sub_V h0_R) h0_ne
      _ = 0 - theta2LogDerivR2 0 t :=
          congrArg (· - theta2LogDerivR2 0 t) (logDeriv_theta2HalfImag_zero ht)
      _ = 0 := by
          dsimp only [theta2LogDerivR2]
          rw [zero_div, Complex.tanh_zero, Complex.sinh_zero,
            mul_zero, zero_mul, zero_add, sub_zero]
  have hDw0 : D w = 0 := (hD_const w).trans hD_zero
  have hw_ne : w ≠ I * Real.pi := fun h ↦ hFw ((congrArg F h).trans hF_ipi)
  have hD₀_w : D₀ w = logDeriv F w - theta2LogDerivR2 w t :=
    hD₀_eq_diff w (hR_sub_V hw_R) hw_ne
  have hDw_eq : D w = D₀ w := by dsimp only [D]; rw [hfold_eq_on_R w hw_R]
  exact sub_eq_zero.mp (hD₀_w.symm.trans (hDw_eq.symm.trans hDw0))

/-! ### Whittaker–Watson Logarithmic Derivative Identity (`\label{R2def}`, Eq. (33)) -/

/-- Repaired quotient-form logarithmic derivative identity (`\label{R2def}`, `paperR1.tex`
lines 593–596, Eq. (33)) for $\vartheta_2(\frac{i}{2}z; \frac{it}{2\pi})$ on all of
$\mathbb{C}$ away from its zeros:
$$\frac{i}{2}\frac{\vartheta'_2(\frac{i}{2}z; \frac{it}{2\pi})}
{\vartheta_2(\frac{i}{2}z; \frac{it}{2\pi})} = R_2(z, t),$$
where `theta2LogDerivR2 z t` carries the exact leading term $\frac{1}{2}\tanh(z/2)$ in place of
the printed $\frac{1}{2}\tanh z$. -/
theorem theta2LogDerivR2_eq_div {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) ≠ 0) :
    (I / 2) * (jacobiTheta2Deriv (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) /
      jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi))) =
    theta2LogDerivR2 z t := by
  let F : ℂ → ℂ := theta2HalfImag t
  let kx : ℤ := ⌊(z.re + t / 2) / t⌋
  let ky : ℤ := ⌊z.im / (2 * Real.pi)⌋
  let w : ℂ := z - (kx : ℂ) * t - (ky : ℂ) * (2 * Real.pi * I)
  have hz_eq : z = w + (kx : ℂ) * t + (ky : ℂ) * (2 * Real.pi * I) := by
    dsimp only [w]; ring
  have hw_R : w ∈ Rectangle (-(t : ℂ) / 2) ((t : ℂ) / 2 + 2 * Real.pi * I) := by
    have hz0_re : (-(t : ℂ) / 2).re = -t / 2 := by simp
    have hz0_im : (-(t : ℂ) / 2).im = 0 := by simp
    have hw0_re : ((t : ℂ) / 2 + 2 * Real.pi * I).re = t / 2 := by simp
    have hw0_im : ((t : ℂ) / 2 + 2 * Real.pi * I).im = 2 * Real.pi := by simp
    simp only [Rectangle, reProdIm, hz0_re, hz0_im, hw0_re, hw0_im,
      Set.uIcc_of_le (show -t / 2 ≤ t / 2 by linarith),
      Set.uIcc_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have h1 := Int.floor_le ((z.re + t / 2) / t)
      have h2 := (mul_le_mul_iff_of_pos_right ht).mpr h1
      rw [div_mul_cancel₀ _ ht.ne'] at h2
      have h3 : w.re = z.re - (kx : ℝ) * t := by dsimp only [w, kx]; simp
      linarith
    · have h1 := Int.lt_floor_add_one ((z.re + t / 2) / t)
      have h2 := (mul_lt_mul_iff_of_pos_right ht).mpr h1
      rw [div_mul_cancel₀ _ ht.ne'] at h2
      have h3 : w.re = z.re - (kx : ℝ) * t := by dsimp only [w, kx]; simp
      linarith
    · have h2pi : 0 < 2 * Real.pi := by positivity
      have h1 := Int.floor_le (z.im / (2 * Real.pi))
      have h2 := (mul_le_mul_iff_of_pos_right h2pi).mpr h1
      rw [div_mul_cancel₀ _ h2pi.ne'] at h2
      have h3 : w.im = z.im - (ky : ℝ) * (2 * Real.pi) := by dsimp only [w, ky]; simp
      linarith
    · have h2pi : 0 < 2 * Real.pi := by positivity
      have h1 := Int.lt_floor_add_one (z.im / (2 * Real.pi))
      have h2 := (mul_lt_mul_iff_of_pos_right h2pi).mpr h1
      rw [div_mul_cancel₀ _ h2pi.ne'] at h2
      have h3 : w.im = z.im - (ky : ℝ) * (2 * Real.pi) := by dsimp only [w, ky]; simp
      linarith
  have hFw : F w ≠ 0 :=
    (theta2HalfImag_add_int_mul_ne_zero t w kx).mp
      ((theta2HalfImag_add_int_mul_two_pi_I_ne_zero t (w + (kx : ℂ) * t) ky).mp (hz_eq ▸ hz))
  have hw_eq : logDeriv F w = theta2LogDerivR2 w t :=
    theta2LogDerivR2_eq_div_on_rect ht w hw_R hFw
  have hshift_x_gen := iter_add_one_of_step (P := fun u ↦ theta2HalfImag t u ≠ 0) w
    (fun m ↦ (theta2HalfImag_add_int_mul_ne_zero t w m).mpr hFw)
  have hshift_y_gen := iter_periodic_of_step (2 * Real.pi * I)
  have hlog_eq : logDeriv F z = theta2LogDerivR2 z t := by
    calc logDeriv F z
        = logDeriv F (w + (kx : ℂ) * t + (ky : ℂ) * (2 * Real.pi * I)) :=
          congrArg (logDeriv F) hz_eq
      _ = logDeriv F (w + (kx : ℂ) * t) :=
          hshift_y_gen (logDeriv F) (logDeriv_theta2HalfImag_add_two_pi_I ht) _ ky
      _ = (kx : ℂ) + logDeriv F w :=
          hshift_x_gen (logDeriv F) (fun _ hu ↦ logDeriv_theta2HalfImag_add_right ht hu) kx
      _ = (kx : ℂ) + theta2LogDerivR2 w t := congrArg ((kx : ℂ) + ·) hw_eq
      _ = theta2LogDerivR2 (w + (kx : ℂ) * t) t :=
          (hshift_x_gen (fun u ↦ theta2LogDerivR2 u t)
            (fun _ hu ↦ theta2LogDerivR2_add_right ht hu) kx).symm
      _ = theta2LogDerivR2 (w + (kx : ℂ) * t + (ky : ℂ) * (2 * Real.pi * I)) t :=
          (hshift_y_gen (fun u ↦ theta2LogDerivR2 u t)
            (fun u ↦ theta2LogDerivR2_add_two_pi_I u t) _ ky).symm
      _ = theta2LogDerivR2 z t := congrArg (fun u ↦ theta2LogDerivR2 u t) hz_eq.symm
  rw [logDeriv_apply, (hasDerivAt_theta2HalfImag ht z).deriv] at hlog_eq
  calc (I / 2) * (jacobiTheta2Deriv (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) /
        jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)))
      = ((I / 2) * jacobiTheta2Deriv (I * z / 2) (I * (t : ℂ) / (2 * Real.pi))) / F z := by
        dsimp only [F]; rw [theta2HalfImag_apply]; ring
    _ = theta2LogDerivR2 z t := hlog_eq

/-- Real-argument specialization of `theta2LogDerivR2_eq_div` (`\label{R2def}`, `paperR1.tex`
lines 593–596, Eq. (33)), valid for all $x \in \mathbb{R}$ and $t > 0$. -/
theorem theta2LogDerivR2_eq_div_ofReal {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (I / 2) * (jacobiTheta2Deriv (I * (x : ℂ) / 2) (I * (t : ℂ) / (2 * Real.pi)) /
      jacobiTheta2 (I * (x : ℂ) / 2) (I * (t : ℂ) / (2 * Real.pi))) =
    theta2LogDerivR2 (x : ℂ) t :=
  theta2LogDerivR2_eq_div ht (jacobiTheta2_imag_half_ne_zero ht x)

/-! ### Proposition 4.2: Poisson Series for $g_1(z, t)$ (`\label{prop:g1Poisson}`, Eq. (32)) -/

/-- Proposition 4.2 (`\label{prop:g1Poisson}`, `\label{g1Poisson}`, `paperR1.tex` lines 584–597,
Eq. (32); using `\label{PoissonTheta2a}` Eq. (29), Eqs. (30)–(31), `\label{R2def}` Eq. (33),
`\label{dzg}` Eq. (34), and Eq. (35)): Poisson-resummed bilateral theta-series expansion for
$g_1(z, t)$ for all $t > 0$ and all $z \in \mathbb{C}$ away from the zeros of
$\vartheta_2(\frac{i}{2}z; \frac{it}{2\pi})$ (with the repaired leading term
$\frac{1}{2}\tanh(z/2)$ in `theta2LogDerivR2`):
$$\vartheta_2\left(\frac{i}{2}z; \frac{it}{2\pi}\right) g_1(z, t) =
4\pi \left(S'_1(z, t) - R_2(z, t) S_1(z, t) + \frac{z}{t} S_1(z, t)\right) +
2t \left(S'_2(z, t) - R_2(z, t) S_2(z, t) + \frac{z}{t} S_2(z, t)\right).$$ -/
theorem genCoshGaussianIntegral_one_theta2_series {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) ≠ 0) :
    jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) * genCoshGaussianIntegral 1 z t =
      4 * Real.pi * (theta2SeriesS1Deriv z t - theta2LogDerivR2 z t * theta2SeriesS1 z t +
        (z / (t : ℂ)) * theta2SeriesS1 z t) +
      2 * (t : ℂ) * (theta2SeriesS2Deriv z t - theta2LogDerivR2 z t * theta2SeriesS2 z t +
        (z / (t : ℂ)) * theta2SeriesS2 z t) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hbase_fun :
      (fun w ↦ jacobiTheta2 (I * w / 2) (I * (t : ℂ) / (2 * Real.pi)) * coshGaussianIntegral w t) =
      fun w ↦ (4 * Real.pi / (t : ℂ)) * theta2SeriesS1 w t + 2 * theta2SeriesS2 w t := by
    ext w
    exact coshGaussianIntegral_theta2_series ht w
  have hd_lhs : HasDerivAt
      (fun w ↦ jacobiTheta2 (I * w / 2) (I * (t : ℂ) / (2 * Real.pi)) * coshGaussianIntegral w t)
      (((I / 2) * jacobiTheta2Deriv (I * z / 2) (I * (t : ℂ) / (2 * Real.pi))) *
          coshGaussianIntegral z t +
        jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) *
          ((1 / (t : ℂ)) * genCoshGaussianIntegral 1 z t -
            (z / (t : ℂ)) * coshGaussianIntegral z t)) z :=
    (hasDerivAt_theta2HalfImag ht z).mul (hasDerivAt_coshGaussianIntegral_left ht z)
  have hd_rhs : HasDerivAt
      (fun w ↦ (4 * Real.pi / (t : ℂ)) * theta2SeriesS1 w t + 2 * theta2SeriesS2 w t)
      ((4 * Real.pi / (t : ℂ)) * theta2SeriesS1Deriv z t + 2 * theta2SeriesS2Deriv z t) z :=
    ((hasDerivAt_theta2SeriesS1 ht z).const_mul _).add
      ((hasDerivAt_theta2SeriesS2 ht z).const_mul 2)
  rw [hbase_fun] at hd_lhs
  have heq_deriv := hd_lhs.unique hd_rhs
  have hr2 : (I / 2) * jacobiTheta2Deriv (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) =
      theta2LogDerivR2 z t * jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) := by
    have h := theta2LogDerivR2_eq_div ht hz
    rw [← h]
    field_simp [hz]
  have hprod := coshGaussianIntegral_theta2_series ht z
  change jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) * coshGaussianIntegral z t =
    (4 * Real.pi / (t : ℂ)) * theta2SeriesS1 z t + 2 * theta2SeriesS2 z t at hprod
  rw [hr2] at heq_deriv
  have hmul_t := congrArg (fun w : ℂ ↦ (t : ℂ) * w) heq_deriv
  have hlhs_alg :
      (t : ℂ) * (theta2LogDerivR2 z t *
          jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) * coshGaussianIntegral z t +
        jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) *
          ((1 / (t : ℂ)) * genCoshGaussianIntegral 1 z t -
            (z / (t : ℂ)) * coshGaussianIntegral z t)) =
      jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) * genCoshGaussianIntegral 1 z t +
        ((t : ℂ) * theta2LogDerivR2 z t - z) *
          (jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) * coshGaussianIntegral z t) := by
    field_simp [ht0]; ring
  rw [hlhs_alg, hprod] at hmul_t
  have hsol : jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) *
      genCoshGaussianIntegral 1 z t =
      (t : ℂ) * ((4 * Real.pi / (t : ℂ)) * theta2SeriesS1Deriv z t +
          2 * theta2SeriesS2Deriv z t) -
        ((t : ℂ) * theta2LogDerivR2 z t - z) *
          ((4 * Real.pi / (t : ℂ)) * theta2SeriesS1 z t + 2 * theta2SeriesS2 z t) := by
    linear_combination hmul_t
  rw [hsol]
  field_simp [ht0]
  ring

/-- Real-argument specialization of Proposition 4.2 (`\label{prop:g1Poisson}`,
`\label{g1Poisson}`, `paperR1.tex` lines 584–597, Eq. (32)), valid for every $x \in \mathbb{R}$
and $t > 0$. -/
theorem genCoshGaussianIntegral_one_theta2_series_ofReal {t : ℝ} (ht : 0 < t) (x : ℝ) :
    jacobiTheta2 (I * (x : ℂ) / 2) (I * (t : ℂ) / (2 * Real.pi)) *
      genCoshGaussianIntegral 1 (x : ℂ) t =
      4 * Real.pi * (theta2SeriesS1Deriv (x : ℂ) t -
        theta2LogDerivR2 (x : ℂ) t * theta2SeriesS1 (x : ℂ) t +
        ((x : ℂ) / (t : ℂ)) * theta2SeriesS1 (x : ℂ) t) +
      2 * (t : ℂ) * (theta2SeriesS2Deriv (x : ℂ) t -
        theta2LogDerivR2 (x : ℂ) t * theta2SeriesS2 (x : ℂ) t +
        ((x : ℂ) / (t : ℂ)) * theta2SeriesS2 (x : ℂ) t) :=
  genCoshGaussianIntegral_one_theta2_series ht (jacobiTheta2_imag_half_ne_zero ht x)

end Papers.arxiv_2607_07889
