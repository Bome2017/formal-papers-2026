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

public import «Papers».arxiv_2607_07889.ThetaSeries

/-!
# Level-One Appell--Lerch Sum and Zwegers's $\mu$-Function

This module defines the level-one Appell--Lerch sum $A_1(u, v; \tau)$ and Zwegers's
$\mu$-function $\mu(u, v; \tau)$ (Section 3, Eq. (11)), proves unconditional summability of the
defining bilateral series on the upper half-plane (with totalized division at any pole index),
establishes quasi-periodicity under shifts by $1$ and $\tau$, and records the bridge
$g(z, t) = h(iz/(2\pi), it/(2\pi))$ (`\label{g2hp}`, Eq. (14)) using
`ModularForm.mordellIntegral` on `UpperHalfPlane`.

## Main declarations

- `Papers.arxiv_2607_07889.appellLerchA1Term`, `Papers.arxiv_2607_07889.appellLerchA1`, and
  `Papers.arxiv_2607_07889.appellLerchA1_eq_tsum_nome`: Level-one Appell--Lerch sum
  $A_1(u, v; \tau)$ and its nome expansion (Section 3, Eq. (11)).
- `Papers.arxiv_2607_07889.summable_appellLerchA1Term_of_im_pos`: Unconditional summability of
  $A_1(u, v; \tau)$ on the upper half-plane $\mathrm{Im}(\tau) > 0$.
- `Papers.arxiv_2607_07889.appellLerchA1_add_one_right`,
  `Papers.arxiv_2607_07889.appellLerchA1_add_tau_right`,
  `Papers.arxiv_2607_07889.appellLerchA1_add_one_both`, and
  `Papers.arxiv_2607_07889.appellLerchA1_add_tau_both`: Periodicity and quasi-periodicity of
  $A_1(u, v; \tau)$.
- `Papers.arxiv_2607_07889.zwegersMu` and
  `Papers.arxiv_2607_07889.appellLerchA1_eq_zwegersMu_mul_jacobiTheta1`: Relation
  $A_1(u, v; \tau) = \mu(u, v; \tau)\vartheta_1(v\pi; \tau)$.
- `Papers.arxiv_2607_07889.coshGaussianIntegral_eq_mordellIntegral_imag_half`: Bridge
  $g(z, t) = h(iz/(2\pi), it/(2\pi))$ to `ModularForm.mordellIntegral` (`\label{g2hp}`, Eq. (14)).

## Source correspondence

- `paperR1.tex` (`arXiv:2607.07889v2`), Section 3 (Eq. (11),
  `\label{g2hp}`, Eq. (14), lines 315–370).

## Source notes

- Section 3 (`paperR1.tex`, line 333) prints
  $A_1(u, v; \tau) = \mu(u, v; \tau)\vartheta_1(v; \tau)$, omitting the factor $\pi$ in the first
  argument of Whittaker--Watson's $\vartheta_1(v\pi; \tau)$ used in `\label{vgeneral}` (Eq. (12))
  and `\label{A1mod}` (Eq. (13)); `zwegersMu` follows the consistent $\vartheta_1(v\pi; \tau)$
  scaling (`README.md`, `## Formalization Notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_07889

open MeasureTheory ProbabilityTheory Real Complex Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### Level-One Appell--Lerch Sum and Zwegers's $\mu$-Function (Eq. (11)) -/

/-- The $k$-th summand of the level-one Appell--Lerch sum $A_1(u, v; \tau)$
(Section 3, Eq. (11), `paperR1.tex`, lines 318–326; `arXiv:2607.07889v2`):
$$(-1)^k \frac{e^{\pi i \tau (k^2 + k)} e^{2\pi i k v}}{1 - e^{2\pi i k \tau + 2\pi i u}}.$$ -/
def appellLerchA1Term (u v τ : ℂ) (k : ℤ) : ℂ :=
  (-1 : ℂ) ^ k *
    (Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) + 2 * Real.pi * I * (k : ℂ) * v) /
      (1 - Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u)))

/-- The level-one Appell--Lerch sum $A_1(u, v; \tau)$
(Section 3, Eq. (11), `paperR1.tex`, lines 318–326; `arXiv:2607.07889v2`):
$$A_1(u, v; \tau) = e^{\pi i u} \sum_{k=-\infty}^\infty (-1)^k
\frac{e^{\pi i \tau (k^2 + k)} e^{2\pi i k v}}{1 - e^{2\pi i k \tau + 2\pi i u}}.$$ -/
def appellLerchA1 (u v τ : ℂ) : ℂ :=
  Complex.exp (Real.pi * I * u) * ∑' k : ℤ, appellLerchA1Term u v τ k

/-- Nome-parameterized form of $A_1(u, v; \tau)$ (Section 3, second equality in Eq. (11),
`paperR1.tex`, lines 322–326; `arXiv:2607.07889v2`): with $z = e^{2\pi i u}$,
$z^{1/2} = e^{\pi i u}$, $y = e^{2\pi i v}$, and $q = e^{\pi i \tau}$,
$$A_1(u, v; \tau) = z^{1/2} \sum_{k=-\infty}^\infty (-1)^k
\frac{q^{k(k + 1)}}{1 - z q^{2k}} y^k.$$ -/
theorem appellLerchA1_eq_tsum_nome (u v τ : ℂ) :
    let zHalf : ℂ := Complex.exp (Real.pi * I * u)
    let z : ℂ := Complex.exp (2 * Real.pi * I * u)
    let y : ℂ := Complex.exp (2 * Real.pi * I * v)
    let q : ℂ := Complex.exp (Real.pi * I * τ)
    appellLerchA1 u v τ =
      zHalf * ∑' k : ℤ, (-1 : ℂ) ^ k *
        (q ^ (k * (k + 1)) / (1 - z * q ^ (2 * k))) * y ^ k := by
  intro zHalf z y q
  unfold appellLerchA1 appellLerchA1Term
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hq_num : q ^ (k * (k + 1)) =
      Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ))) := by
    dsimp only [q]
    rw [← Complex.exp_int_mul]
    congr 1; push_cast; ring
  have hy_pow : y ^ k = Complex.exp (2 * Real.pi * I * (k : ℂ) * v) := by
    dsimp only [y]
    rw [← Complex.exp_int_mul]
    congr 1; ring
  have hq_den : z * q ^ (2 * k) =
      Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u) := by
    dsimp only [z, q]
    rw [← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hq_num, hy_pow, hq_den, Complex.exp_add]
  ring

private lemma exp_int_pi_I (k : ℤ) : Complex.exp ((k : ℂ) * (Real.pi * I)) = (-1 : ℂ) ^ k := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma neg_one_zpow_sq (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show k + k = 2 * k by ring, zpow_mul, zpow_two]
  norm_num

private lemma norm_cexp_appell_num (v τ : ℂ) (k : ℤ) :
    ‖Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) +
      2 * Real.pi * I * (k : ℂ) * v)‖ =
      Real.exp (-Real.pi * τ.im * ((k : ℝ) ^ 2 + (k : ℝ)) - 2 * Real.pi * (k : ℝ) * v.im) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, sq]; ring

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
  unfold appellLerchA1Term; rw [norm_mul, hsign, one_mul, norm_div, norm_cexp_appell_num]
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
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
              (by positivity))
            (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
          rw [hk_abs]
          have hk_r : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
          have h1 : -((k : ℝ) * v.im) ≤ -(k : ℝ) * S := by nlinarith
          have h2 : 0 ≤ Real.pi * τ.im * (-(k : ℝ)) := by
            have : 0 ≤ -(k : ℝ) := by linarith
            positivity
          nlinarith [Real.pi_pos]

private lemma summable_appell_tail {τ : ℂ} (hτ : 0 < τ.im) (C S : ℝ) :
    Summable (fun k : ℤ ↦
      C * Real.exp (-Real.pi * (τ.im * |(k : ℝ)| ^ 2 - 2 * (τ.im + S) * |(k : ℝ)|))) := by
  have hs := summable_pow_mul_jacobiTheta₂_term_bound (τ.im + S) hτ 0
  simp only [pow_zero, one_mul, Int.cast_abs] at hs
  exact (hs.congr fun k ↦ by rw [sq_abs]).mul_left C

/-- Unconditional summability of the level-one Appell--Lerch summands (with totalized division
at any pole index) whenever $\mathrm{Im}(\tau) > 0$ (`paperR1.tex`, lines 318–326;
`arXiv:2607.07889v2`). -/
theorem summable_appellLerchA1Term_of_im_pos {u v τ : ℂ} (hτ : 0 < τ.im) :
    Summable (appellLerchA1Term u v τ) := by
  refine Summable.of_norm_bounded_eventually
    (summable_appell_tail hτ (2 * Real.exp (2 * Real.pi * |u.im|)) |v.im|) ?_
  let K : ℕ := Nat.ceil ((|u.im| + 1) / τ.im) + 1
  have hfin : ({k : ℤ | k.natAbs ≤ K} : Set ℤ).Finite :=
    (Set.finite_Icc (-(K : ℤ)) (K : ℤ)).subset fun k hk ↦ by
      change k.natAbs ≤ K at hk; simp only [mem_Icc]; omega
  have hcompl : ({k : ℤ | K < k.natAbs} : Set ℤ)ᶜ = {k : ℤ | k.natAbs ≤ K} := by ext k; simp
  filter_upwards [Filter.mem_cofinite.mpr (by rw [hcompl]; exact hfin)] with k hk
  change K < k.natAbs at hk
  refine norm_appellLerchA1Term_le hτ (le_refl _) (le_refl _) ?_
  have hK_le : (|u.im| + 1) / τ.im ≤ (K : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil ((|u.im| + 1) / τ.im) ≤ K))
  have hk_abs : (K : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact Nat.cast_le.mpr hk.le
  have h1 : 1 ≤ |(k : ℝ)| * τ.im - |u.im| := by
    have : |u.im| + 1 ≤ (K : ℝ) * τ.im := (div_le_iff₀ hτ).mp hK_le
    have : (K : ℝ) * τ.im ≤ |(k : ℝ)| * τ.im := mul_le_mul_of_nonneg_right hk_abs hτ.le
    linarith
  nlinarith [Real.two_le_pi]

/-- Periodicity of $A_1(u, v; \tau)$ in $v$: $A_1(u, v + 1; \tau) = A_1(u, v; \tau)$
(Section 3, `paperR1.tex`, lines 329–330; Zwegers Proposition 1.4). -/
theorem appellLerchA1_add_one_right (u v τ : ℂ) :
    appellLerchA1 u (v + 1) τ = appellLerchA1 u v τ := by
  unfold appellLerchA1 appellLerchA1Term; congr 1; refine tsum_congr fun k ↦ ?_; congr 2
  have hexp : Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) +
      2 * Real.pi * I * (k : ℂ) * (v + 1)) =
      Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) + 2 * Real.pi * I * (k : ℂ) * v) *
        Complex.exp ((k : ℂ) * (2 * Real.pi * I)) := by rw [← Complex.exp_add]; congr 1; ring
  rw [hexp, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

/-- Quasi-periodicity of $A_1(u, v; \tau)$ under $v \mapsto v + \tau$
(Section 3, `paperR1.tex`, lines 329–330; Zwegers Proposition 1.4):
$$A_1(u, v + \tau; \tau) = e^{-2\pi i u} A_1(u, v; \tau) -
i e^{-\pi i u - \frac{\pi i \tau}{4} - i \pi v} \vartheta_1(v\pi; \tau).$$ -/
theorem appellLerchA1_add_tau_right {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ k : ℤ, Complex.exp (2 * Real.pi * I * ((k : ℂ) * τ + u)) ≠ 1) :
    appellLerchA1 u (v + τ) τ =
      Complex.exp (-2 * Real.pi * I * u) * appellLerchA1 u v τ -
        I * Complex.exp (-Real.pi * I * u - Real.pi * I * τ / 4 - I * Real.pi * v) *
          jacobiTheta1 (v * Real.pi) τ := by
  have hs1 := summable_appellLerchA1Term_of_im_pos (u := u) (v := v) hτ
  have hs_theta : Summable (fun k : ℤ ↦ (-1 : ℂ) ^ k *
      Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) + 2 * Real.pi * I * (k : ℂ) * v)) := by
    refine ((summable_jacobiTheta₂_term_iff (v + τ / 2 + 1 / 2) τ).mpr hτ).congr fun k ↦ ?_
    unfold jacobiTheta₂_term; rw [← exp_int_pi_I, ← Complex.exp_add]; congr 1; ring
  have hterm_split : ∀ k : ℤ, appellLerchA1Term u (v + τ) τ k =
      Complex.exp (-2 * Real.pi * I * u) * appellLerchA1Term u v τ k -
      Complex.exp (-2 * Real.pi * I * u) * ((-1 : ℂ) ^ k *
        Complex.exp
          (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) + 2 * Real.pi * I * (k : ℂ) * v)) := by
    intro k
    have hden0 : 1 - Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u) ≠ 0 := by
      intro h0; apply hu k; convert (sub_eq_zero.mp h0).symm using 2; ring
    unfold appellLerchA1Term
    have hexp_num : Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) +
        2 * Real.pi * I * (k : ℂ) * (v + τ)) = Complex.exp (-2 * Real.pi * I * u) *
        (Complex.exp
            (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) + 2 * Real.pi * I * (k : ℂ) * v) *
          Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [hexp_num]
    set N :=
      Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) + 2 * Real.pi * I * (k : ℂ) * v)
    set Z := Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u)
    field_simp [hden0]; ring
  unfold appellLerchA1; simp_rw [hterm_split]
  rw [((hs1.mul_left _).tsum_sub (hs_theta.mul_left _)), tsum_mul_left, tsum_mul_left]
  have htheta1 : (∑' k : ℤ, (-1 : ℂ) ^ k *
      Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) + 2 * Real.pi * I * (k : ℂ) * v)) =
      I * Complex.exp (-Real.pi * I * τ / 4 - I * Real.pi * v) * jacobiTheta1 (v * Real.pi) τ := by
    rw [jacobiTheta1_eq_tsum_int, ← mul_assoc, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    have hi : I * Complex.exp (-Real.pi * I * τ / 4 - I * Real.pi * v) * -I =
        Complex.exp (-Real.pi * I * τ / 4 - I * Real.pi * v) := by
      calc _ = -(I * I) * Complex.exp (-Real.pi * I * τ / 4 - I * Real.pi * v) := by ring
        _ = _ := by simp
    rw [hi, mul_left_comm, ← Complex.exp_add]; congr 2; ring
  rw [htheta1]
  have hexp_u : Complex.exp (Real.pi * I * u) * Complex.exp (-2 * Real.pi * I * u) =
      Complex.exp (-Real.pi * I * u) := by rw [← Complex.exp_add]; congr 1; ring
  calc Complex.exp (Real.pi * I * u) *
        (Complex.exp (-2 * Real.pi * I * u) * ∑' k : ℤ, appellLerchA1Term u v τ k -
          Complex.exp (-2 * Real.pi * I * u) *
            (I * Complex.exp (-Real.pi * I * τ / 4 - I * Real.pi * v) *
              jacobiTheta1 (v * Real.pi) τ))
      = Complex.exp (-2 * Real.pi * I * u) *
          (Complex.exp (Real.pi * I * u) * ∑' k : ℤ, appellLerchA1Term u v τ k) -
        I * ((Complex.exp (Real.pi * I * u) * Complex.exp (-2 * Real.pi * I * u)) *
          Complex.exp (-Real.pi * I * τ / 4 - I * Real.pi * v)) *
          jacobiTheta1 (v * Real.pi) τ := by ring
    _ = _ := by rw [hexp_u, ← Complex.exp_add]; congr 2; congr 2; ring

/-- Anti-periodicity of $A_1(u, v; \tau)$ under simultaneous unit shift:
$A_1(u + 1, v + 1; \tau) = -A_1(u, v; \tau)$
(Section 3, `paperR1.tex`, lines 329–330; Zwegers Proposition 1.4). -/
theorem appellLerchA1_add_one_both (u v τ : ℂ) :
    appellLerchA1 (u + 1) (v + 1) τ = -appellLerchA1 u v τ := by
  unfold appellLerchA1 appellLerchA1Term
  have hexp_u : Complex.exp (Real.pi * I * (u + 1)) = -Complex.exp (Real.pi * I * u) := by
    have : Real.pi * I * (u + 1) = Real.pi * I * u + Real.pi * I := by ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [hexp_u, neg_mul]; congr 2; refine tsum_congr fun k ↦ ?_
  have hnum : Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) +
      2 * Real.pi * I * (k : ℂ) * (v + 1)) =
      Complex.exp (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) + 2 * Real.pi * I * (k : ℂ) * v) := by
    have : Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) + 2 * Real.pi * I * (k : ℂ) * (v + 1) =
        (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) + 2 * Real.pi * I * (k : ℂ) * v) +
          (k : ℂ) * (2 * Real.pi * I) := by ring
    rw [this, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  have hden : Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (u + 1)) =
      Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u) := by
    have : 2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * (u + 1) =
        (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u) + 2 * Real.pi * I := by ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hnum, hden]

/-- Quasi-periodicity of $A_1(u, v; \tau)$ under simultaneous $\tau$-shift:
$A_1(u + \tau, v + \tau; \tau) = -e^{-\pi i \tau - 2\pi i v} A_1(u, v; \tau)$
(Section 3, `paperR1.tex`, lines 329–330; Zwegers Proposition 1.4). -/
theorem appellLerchA1_add_tau_both (u v τ : ℂ) :
    appellLerchA1 (u + τ) (v + τ) τ =
      -Complex.exp (-Real.pi * I * τ - 2 * Real.pi * I * v) * appellLerchA1 u v τ := by
  unfold appellLerchA1; rw [← (Equiv.subRight (1 : ℤ)).tsum_eq]
  have hterm : ∀ k : ℤ, appellLerchA1Term (u + τ) (v + τ) τ (Equiv.subRight (1 : ℤ) k) =
      -Complex.exp (-2 * Real.pi * I * τ - 2 * Real.pi * I * v) * appellLerchA1Term u v τ k := by
    intro k; simp only [Equiv.subRight_apply]; unfold appellLerchA1Term
    have hsign : (-1 : ℂ) ^ (k - 1) = -((-1 : ℂ) ^ k) := by
      rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]; ring
    have hnum :
        Complex.exp (Real.pi * I * τ * (((k - 1 : ℤ) : ℂ) ^ 2 + ((k - 1 : ℤ) : ℂ)) +
          2 * Real.pi * I * ((k - 1 : ℤ) : ℂ) * (v + τ)) =
        Complex.exp (-2 * Real.pi * I * τ - 2 * Real.pi * I * v) *
          Complex.exp
            (Real.pi * I * τ * ((k : ℂ) ^ 2 + (k : ℂ)) + 2 * Real.pi * I * (k : ℂ) * v) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hden :
        Complex.exp (2 * Real.pi * I * ((k - 1 : ℤ) : ℂ) * τ + 2 * Real.pi * I * (u + τ)) =
          Complex.exp (2 * Real.pi * I * (k : ℂ) * τ + 2 * Real.pi * I * u) := by
      congr 1; push_cast; ring
    rw [hsign, hnum, hden]; ring
  simp_rw [hterm]; rw [tsum_mul_left, ← mul_assoc, ← mul_assoc]; congr 1
  have hexp_u : Complex.exp (Real.pi * I * (u + τ)) *
      Complex.exp (-2 * Real.pi * I * τ - 2 * Real.pi * I * v) =
      Complex.exp (-Real.pi * I * τ - 2 * Real.pi * I * v) * Complex.exp (Real.pi * I * u) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  linear_combination -hexp_u

/-- Zwegers's $\mu$-function $\mu(u, v; \tau) = A_1(u, v; \tau) / \vartheta_1(v\pi; \tau)$
(Section 3, `paperR1.tex`, lines 331–333, `arXiv:2607.07889v2`, using the
$\vartheta_1(v\pi; \tau)$ scaling of `\label{vgeneral}` and `\label{A1mod}`; Zwegers
Proposition 1.4). -/
def zwegersMu (u v τ : ℂ) : ℂ :=
  appellLerchA1 u v τ / jacobiTheta1 (v * Real.pi) τ

/-- Factorization $A_1(u, v; \tau) = \mu(u, v; \tau) \vartheta_1(v\pi; \tau)$ away from the
zeros of $\vartheta_1(v\pi; \tau)$ (Section 3, `paperR1.tex`, lines 331–333;
`arXiv:2607.07889v2`). -/
theorem appellLerchA1_eq_zwegersMu_mul_jacobiTheta1 {u v τ : ℂ}
    (hv : jacobiTheta1 (v * Real.pi) τ ≠ 0) :
    appellLerchA1 u v τ = zwegersMu u v τ * jacobiTheta1 (v * Real.pi) τ := by
  unfold zwegersMu; exact (div_mul_cancel₀ _ hv).symm

/-- Bridge between $g(z, t)$ and the canonical Mordell integral `ModularForm.mordellIntegral` at
$\tau = \frac{i t}{2\pi}$ (`\label{g2hp}`, Eq. (14), `paperR1.tex`, lines 364–366;
`arXiv:2607.07889v2`):
$$g(z, t) = h\left(\frac{i z}{2\pi}, \frac{i t}{2\pi}\right).$$ -/
theorem coshGaussianIntegral_eq_mordellIntegral_imag_half {t : ℝ} (ht : 0 < t) (z : ℂ) :
    coshGaussianIntegral z t =
      ModularForm.mordellIntegral (I * z / (2 * Real.pi))
        ⟨I * (t : ℂ) / (2 * Real.pi), by
          rw [show I * (t : ℂ) / (2 * Real.pi) = I * ((t / (2 * Real.pi) : ℝ) : ℂ) by
              push_cast; ring,
            Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, one_mul, zero_add]
          positivity⟩ :=
  coshGaussianIntegral_eq_mordellIntegral_imag ht z

end Papers.arxiv_2607_07889
