module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, "A note on the parameter
   $\ell$ in Buchbinder--Feldman's deterministic submodular matroid algorithm",
   arXiv:2604.27362, https://arxiv.org/abs/2604.27362. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27362.Defs
public import Papers.arxiv_2604_27362.PolyaSzego
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotically Sharp Bound and Threshold Asymptotics (`arXiv:2604.27362`, §§4--6)

This module formalizes Section 4, the constructive certificate and Table 1
values from Section 5, and the sharp inequalities from Section 6
(`main.tex:576-593`) of Shisheng Li's note (`arXiv:2604.27362`).

## Main definitions

- `Papers.arxiv_2604_27362.logAltSum`: the $m$-term alternating Maclaurin partial sum
  $\sum_{j=0}^{m-1} (-1)^j t^{j+1} / (j+1)$ of $\log(1+t)$.
- `Papers.arxiv_2604_27362.ellStar`: the minimal integer $\ell_\star(\varepsilon) \ge 1$
  such that $(1 + 1/\ell)^{-\ell} \le e^{-1} + \varepsilon$ (`main.tex:398-401`).
- `Papers.arxiv_2604_27362.ellTilde`: the unique real threshold $\tilde\ell(\varepsilon) \ge 1$
  solving $(1 + 1/\tilde\ell)^{-\tilde\ell} = e^{-1} + \varepsilon$ for
  $\varepsilon \in (0, 1/2 - e^{-1}]$ (`main.tex:424-427`).

## Main results

- `Papers.arxiv_2604_27362.log_one_add_ge_logAltSum_even` & `log_tail4`:
  the general even alternating tail (`main.tex:470-472`) and **Lemma 3** (`\label{lem:tail4}`,
  `\eqref{eq:tail4}`): $\log(1+t) \ge t - t^2/2 + t^3/3 - t^4/4$ for all $t \ge 0$.
- `Papers.arxiv_2604_27362.sharp_bound` (`bf24_sharp_inv`, `bf24_sharp`),
  `sharpBound_asymptotic`, `phi_asymptotic`, `sharpBound_sub_phi_isBigO`:
  both parts of **Theorem 4** (`\label{thm:sharp}`, `\eqref{eq:sharp}`): the global upper bound
  $(1+1/\ell)^{-\ell} \le e^{-1}\exp(1/(2\ell) - 1/(3\ell^2) + 1/(4\ell^3))$ and its
  $O(\ell^{-4})$ asymptotic agreement with $(1+1/\ell)^{-\ell}$ through order $\ell^{-3}$.
- `Papers.arxiv_2604_27362.strictAntiOn_phi`, `tendsto_phi_atTop`, `bijOn_phi`,
  `ellStar_eq_ceil_ellTilde`, `ellStar_le_ellPS`, `ellPS_sub_one_le_ellStar`:
  strict bijectivity of $\phi$ on $[1, \infty)$, exact rounding identity
  $\ell_\star(\varepsilon) = \lceil \tilde\ell(\varepsilon) \rceil$, and the uniform comparison
  $\ell_{\mathrm{PS}}(\varepsilon) - 1 \le \ell_\star(\varepsilon) \le
  \ell_{\mathrm{PS}}(\varepsilon)$.
- `Papers.arxiv_2604_27362.ellTilde_asymptotic`,
  `Papers.arxiv_2604_27362.prop_sharp_integer_not_isBigO`,
  `Papers.arxiv_2604_27362.prop_sharp_integer_asymptotic`:
  the real-valued asymptotic $\tilde\ell(\varepsilon) = 1/(2e\varepsilon) - 5/12 + O(\varepsilon)$,
  a disproof of the unrounded integer $O(\varepsilon)$ literal reading of Proposition 5
  (`main.tex:409-410`), and the repaired integer asymptotic
  $\ell_\star(\varepsilon) = \lceil 1/(2e\varepsilon) - 5/12 + O(\varepsilon) \rceil$.
- `Papers.arxiv_2604_27362.sharp_certificate` and Table 1 exact verifications.
-/

public section

namespace Papers.arxiv_2604_27362

open Asymptotics Filter Set Topology

/-! ## Alternating tail of $\log(1 + t)$ (Lemma 3 & Remark) -/

/-- The $m$-term alternating Maclaurin partial sum
$\sum_{j=0}^{m-1} (-1)^j \frac{t^{j+1}}{j+1}$ of $\log(1+t)$ (`main.tex:471`). -/
noncomputable def logAltSum (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * t ^ (j + 1) / (j + 1 : ℝ)

/-- At `t = 0`, `logAltSum m 0 = 0`. -/
@[simp]
theorem logAltSum_zero (m : ℕ) : logAltSum m 0 = 0 := by
  simp [logAltSum]

/-- Explicit expansion of `logAltSum 4 t`. -/
theorem logAltSum_four (t : ℝ) :
    logAltSum 4 t = t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 := by
  simp [logAltSum, Finset.sum_range_succ]
  ring

/-- Explicit expansion of `logAltSum 3 t`. -/
theorem logAltSum_three (t : ℝ) :
    logAltSum 3 t = t - t ^ 2 / 2 + t ^ 3 / 3 := by
  simp [logAltSum, Finset.sum_range_succ]
  ring

/-- Explicit expansion of `logAltSum 5 t`. -/
theorem logAltSum_five (t : ℝ) :
    logAltSum 5 t = t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 := by
  simp [logAltSum, Finset.sum_range_succ]
  ring

private lemma hasDerivAt_logAltSum (m : ℕ) (t : ℝ) :
    HasDerivAt (logAltSum m) (∑ j ∈ Finset.range m, (-t) ^ j) t := by
  unfold logAltSum
  have hterm : ∀ j ∈ Finset.range m,
      HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) ^ j * x ^ (j + 1) / (j + 1 : ℝ)) ((-t) ^ j) t := by
    intro j _
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * t ^ j) t := by
      simpa using hasDerivAt_pow (j + 1) t
    have h1 := (hpow.const_mul ((-1 : ℝ) ^ j)).div_const ((j : ℝ) + 1)
    have hval : (-1 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ) * t ^ j) / ((j : ℝ) + 1) = (-t) ^ j := by
      have hne : (j : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      rw [neg_eq_neg_one_mul, mul_pow]
      field_simp
      ring
    rwa [hval] at h1
  simpa using HasDerivAt.fun_sum hterm

private lemma one_add_mul_geom_neg (m : ℕ) (t : ℝ) :
    (1 + t) * (∑ j ∈ Finset.range m, (-t) ^ j) = 1 - (-t) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Exact derivative of $h_m(t) = \log(1+t) - \sum_{j=0}^{m-1} (-1)^j t^{j+1}/(j+1)$ for $t > -1$:
$h_m'(t) = (-t)^m / (1 + t)$ (`main.tex:340-343`). -/
theorem hasDerivAt_log_sub_logAltSum (m : ℕ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun x ↦ Real.log (1 + x) - logAltSum m x) ((-t) ^ m / (1 + t)) t := by
  have h1t : 1 + t ≠ 0 := by linarith
  have hlog : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
    have ha : HasDerivAt (fun x ↦ 1 + x) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    simpa using ha.log h1t
  have hsub := hlog.sub (hasDerivAt_logAltSum m t)
  have hval : 1 / (1 + t) - ∑ j ∈ Finset.range m, (-t) ^ j = (-t) ^ m / (1 + t) := by
    have hgeom := one_add_mul_geom_neg m t
    field_simp
    linarith
  rwa [hval] at hsub

/-- General even alternating lower bound (`main.tex:470-472`): for all $k \in \mathbb{N}$ and
$t \ge 0$, $\log(1 + t) \ge \sum_{j=0}^{2k-1} (-1)^j t^{j+1} / (j+1)$. -/
theorem log_one_add_ge_logAltSum_even (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    logAltSum (2 * k) t ≤ Real.log (1 + t) := by
  let h : ℝ → ℝ := fun x ↦ Real.log (1 + x) - logAltSum (2 * k) x
  have hdiff : ∀ x ∈ Ici (0 : ℝ), HasDerivAt h ((-x) ^ (2 * k) / (1 + x)) x :=
    fun x hx ↦ hasDerivAt_log_sub_logAltSum (2 * k) (by linarith [mem_Ici.mp hx])
  have hcont : ContinuousOn h (Ici (0 : ℝ)) :=
    fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn h (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont ?_ ?_
    · intro x hx
      exact (hdiff x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := mem_Ici.mp (interior_subset hx)
      rw [(hdiff x (interior_subset hx)).deriv, pow_mul, neg_sq]
      positivity
  have h0 : h 0 ≤ h t := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  have hz : h 0 = 0 := by simp [h]
  linarith [hz ▸ h0]

/-- General odd alternating upper bound: for all $k \in \mathbb{N}$ and $t \ge 0$,
$\log(1 + t) \le \sum_{j=0}^{2k} (-1)^j t^{j+1} / (j+1)$. -/
theorem log_one_add_le_logAltSum_odd (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ logAltSum (2 * k + 1) t := by
  let h : ℝ → ℝ := fun x ↦ Real.log (1 + x) - logAltSum (2 * k + 1) x
  have hdiff : ∀ x ∈ Ici (0 : ℝ), HasDerivAt h ((-x) ^ (2 * k + 1) / (1 + x)) x :=
    fun x hx ↦ hasDerivAt_log_sub_logAltSum (2 * k + 1) (by linarith [mem_Ici.mp hx])
  have hcont : ContinuousOn h (Ici (0 : ℝ)) :=
    fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt
  have hanti : AntitoneOn h (Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont ?_ ?_
    · intro x hx
      exact (hdiff x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := mem_Ici.mp (interior_subset hx)
      rw [(hdiff x (interior_subset hx)).deriv, pow_succ, pow_mul, neg_sq]
      have hnum : (x ^ 2) ^ k * (-x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      exact div_nonpos_of_nonpos_of_nonneg hnum (by linarith)
  have h0 : h t ≤ h 0 := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  have hz : h 0 = 0 := by simp [h]
  linarith [hz ▸ h0]

/-- **Lemma 3** (`\label{lem:tail4}`, `\eqref{eq:tail4}`, `log_tail4`, `main.tex:327-334, 576`):
for every $t \ge 0$, $\log(1 + t) \ge t - t^2/2 + t^3/3 - t^4/4$. -/
theorem log_tail4 {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 ≤ Real.log (1 + t) := by
  simpa [logAltSum_four] using log_one_add_ge_logAltSum_even 2 ht

/-- Degree-3 upper companion to Lemma 3: for every $t \ge 0$,
$\log(1 + t) \le t - t^2/2 + t^3/3$. -/
theorem log_tail3_upper {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  simpa [logAltSum_three] using log_one_add_le_logAltSum_odd 1 ht

/-- Degree-5 upper companion to Lemma 3: for every $t \ge 0$,
$\log(1 + t) \le t - t^2/2 + t^3/3 - t^4/4 + t^5/5$. -/
theorem log_tail5_upper {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 := by
  simpa [logAltSum_five] using log_one_add_le_logAltSum_odd 2 ht

/-! ## Theorem 4: Sharp Upper Bound and $O(\ell^{-4})$ Asymptotic Agreement -/

/-- Real-valued form of **Theorem 4, Part 1** (`\eqref{eq:sharp}`): for every real $x > 0$,
$(1 + 1/x)^{-x} \le \frac{1}{e}\exp(\frac{1}{2x} - \frac{1}{3x^2} + \frac{1}{4x^3})$. -/
theorem sharp_bound_real {x : ℝ} (hx : 0 < x) :
    phi x ≤ sharpBound x := by
  have ht : 0 ≤ 1 / x := by positivity
  have hlog := log_tail4 ht
  have hmul :
      x * (1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3 - (1 / x) ^ 4 / 4) ≤
        x * Real.log (1 + 1 / x) :=
    mul_le_mul_of_nonneg_left hlog (le_of_lt hx)
  have halg :
      x * (1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3 - (1 / x) ^ 4 / 4) =
        1 - sharpExpArg x := by
    rw [sharpExpArg_eq]
    have hx0 : x ≠ 0 := ne_of_gt hx
    field_simp
    ring
  rw [halg] at hmul
  have hneg : -x * Real.log (1 + 1 / x) ≤ -1 + sharpExpArg x := by linarith
  rw [phi_eq_exp_neg_mul_log hx, sharpBound_eq, ← Real.exp_neg, ← Real.exp_add]
  exact Real.exp_le_exp.mpr hneg

/-- **Theorem 4, Part 1** (`\label{thm:sharp}`, `\eqref{eq:sharp}`, `main.tex:348-355`):
for every integer $\ell \ge 1$,
$(1 + 1/\ell)^{-\ell} \le \frac{1}{e}\exp(\frac{1}{2\ell} - \frac{1}{3\ell^2} +
\frac{1}{4\ell^3})$. -/
theorem sharp_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    phi ℓ ≤ sharpBound ℓ :=
  sharp_bound_real (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hℓ)

/-- Reciprocal `zpow` form of Theorem 4 (`bf24_sharp_inv`, `main.tex:353-354, 592`). -/
theorem bf24_sharp_inv {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (1 + 1 / (ℓ : ℝ)) ^ (-(ℓ : ℤ)) ≤
      (Real.exp 1)⁻¹ * Real.exp (1 / (2 * (ℓ : ℝ)) - 1 / (3 * (ℓ : ℝ) ^ 2) +
        1 / (4 * (ℓ : ℝ) ^ 3)) := by
  rw [← phi_nat_eq_zpow, ← sharpExpArg_eq, ← sharpBound_eq]
  exact sharp_bound hℓ

/-- Multiplicative form of Theorem 4 (`bf24_sharp`, `main.tex:586-589`):
for every integer $\ell \ge 1$,
$e \le (1 + 1/\ell)^\ell \cdot \exp(1/(2\ell) - 1/(3\ell^2) + 1/(4\ell^3))$. -/
theorem bf24_sharp {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Real.exp 1 ≤ (1 + 1 / (ℓ : ℝ)) ^ ℓ *
      Real.exp (1 / (2 * (ℓ : ℝ)) - 1 / (3 * (ℓ : ℝ) ^ 2) + 1 / (4 * (ℓ : ℝ) ^ 3)) := by
  have h := sharp_bound hℓ
  rw [phi_nat_eq_inv_pow, sharpBound_eq, sharpExpArg_eq] at h
  have hpow : 0 < (1 + 1 / (ℓ : ℝ)) ^ ℓ := by positivity
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hmul := mul_le_mul_of_nonneg_left h (le_of_lt (mul_pos he hpow))
  have hlhs : Real.exp 1 * (1 + 1 / (ℓ : ℝ)) ^ ℓ * ((1 + 1 / (ℓ : ℝ)) ^ ℓ)⁻¹ = Real.exp 1 := by
    rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hpow), mul_one]
  have hrhs :
      Real.exp 1 * (1 + 1 / (ℓ : ℝ)) ^ ℓ *
          ((Real.exp 1)⁻¹ * Real.exp (1 / (2 * (ℓ : ℝ)) - 1 / (3 * (ℓ : ℝ) ^ 2) +
            1 / (4 * (ℓ : ℝ) ^ 3))) =
        (1 + 1 / (ℓ : ℝ)) ^ ℓ * Real.exp (1 / (2 * (ℓ : ℝ)) - 1 / (3 * (ℓ : ℝ) ^ 2) +
          1 / (4 * (ℓ : ℝ) ^ 3)) := by
    field_simp
  linarith

private lemma exp_cubic_bounds {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y ∧
      Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 8 := by
  constructor
  · have h := Real.sum_le_exp_of_nonneg hy0 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  · have h3 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ 1 + 3 * x - Real.exp x := by
      have hmono : MonotoneOn (fun x ↦ 1 + 3 * x - Real.exp x) (Icc (0 : ℝ) 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) ?_
        intro x hx
        have hderiv : HasDerivAt (fun t ↦ 1 + 3 * t - Real.exp t) (3 - Real.exp x) x := by
          have h1 : HasDerivAt (fun t ↦ 1 + 3 * t) 3 x := by
            simpa using ((hasDerivAt_id x).const_mul 3).const_add 1
          exact h1.sub (Real.hasDerivAt_exp x)
        rw [hderiv.deriv]
        have hx1 : x ≤ 1 := (interior_subset hx).2
        linarith [Real.exp_le_exp.mpr hx1, Real.exp_one_lt_three]
      intro x hx
      have h0 := hmono ⟨le_rfl, zero_le_one⟩ hx hx.1
      simp only [mul_zero, add_zero, Real.exp_zero, sub_self] at h0
      exact h0
    have h2 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ 1 + x + 3 * x ^ 2 / 2 - Real.exp x := by
      have hmono : MonotoneOn (fun x ↦ 1 + x + 3 * x ^ 2 / 2 - Real.exp x) (Icc (0 : ℝ) 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) ?_
        intro x hx
        have hderiv :
            HasDerivAt (fun t ↦ 1 + t + 3 * t ^ 2 / 2 - Real.exp t) (1 + 3 * x - Real.exp x) x := by
          have ha : HasDerivAt (fun t ↦ 1 + t) 1 x := by simpa using (hasDerivAt_id x).const_add 1
          have hb : HasDerivAt (fun t ↦ 3 * t ^ 2 / 2) (3 * x) x := by
            have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
            convert (hp.const_mul 3).div_const 2 using 1; ring
          exact (ha.add hb).sub (Real.hasDerivAt_exp x)
        rw [hderiv.deriv]
        exact h3 x (interior_subset hx)
      intro x hx
      have h0 := hmono ⟨le_rfl, zero_le_one⟩ hx hx.1
      norm_num at h0
      linarith
    have h1 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 2 - Real.exp x := by
      have hmono :
          MonotoneOn (fun x ↦ 1 + x + x ^ 2 / 2 + x ^ 3 / 2 - Real.exp x) (Icc (0 : ℝ) 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) ?_
        intro x hx
        have hderiv :
            HasDerivAt (fun t ↦ 1 + t + t ^ 2 / 2 + t ^ 3 / 2 - Real.exp t)
              (1 + x + 3 * x ^ 2 / 2 - Real.exp x) x := by
          have ha : HasDerivAt (fun t ↦ 1 + t) 1 x := by simpa using (hasDerivAt_id x).const_add 1
          have hb : HasDerivAt (fun t ↦ t ^ 2 / 2) x x := by
            have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
            convert hp.div_const 2 using 1; ring
          have hc : HasDerivAt (fun t ↦ t ^ 3 / 2) (3 * x ^ 2 / 2) x := by
            have hp : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
              simpa using hasDerivAt_pow 3 x
            convert hp.div_const 2 using 1
          exact ((ha.add hb).add hc).sub (Real.hasDerivAt_exp x)
        rw [hderiv.deriv]
        exact h2 x (interior_subset hx)
      intro x hx
      have h0 := hmono ⟨le_rfl, zero_le_one⟩ hx hx.1
      norm_num at h0
      linarith
    have h0 :
        MonotoneOn (fun x ↦ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 8 - Real.exp x)
          (Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) ?_
      intro x hx
      have hderiv :
          HasDerivAt (fun t ↦ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 8 - Real.exp t)
            (1 + x + x ^ 2 / 2 + x ^ 3 / 2 - Real.exp x) x := by
        have ha : HasDerivAt (fun t ↦ 1 + t) 1 x := by simpa using (hasDerivAt_id x).const_add 1
        have hb : HasDerivAt (fun t ↦ t ^ 2 / 2) x x := by
          have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
          convert hp.div_const 2 using 1; ring
        have hc : HasDerivAt (fun t ↦ t ^ 3 / 6) (x ^ 2 / 2) x := by
          have hp : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
            simpa using hasDerivAt_pow 3 x
          convert hp.div_const 6 using 1; ring
        have hd : HasDerivAt (fun t ↦ t ^ 4 / 8) (x ^ 3 / 2) x := by
          have hp : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by
            simpa using hasDerivAt_pow 4 x
          convert hp.div_const 8 using 1; ring
        exact (((ha.add hb).add hc).add hd).sub (Real.hasDerivAt_exp x)
      rw [hderiv.deriv]
      exact h1 x (interior_subset hx)
    have hval := h0 ⟨le_rfl, zero_le_one⟩ ⟨hy0, hy1⟩ hy0
    norm_num at hval
    linarith

private lemma sharpExpArg_bounds {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ sharpExpArg x ∧ sharpExpArg x ≤ 1 / (2 * x) := by
  set t : ℝ := 1 / x
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    simpa [t] using div_le_one_of_le₀ hx (by linarith)
  have hrew : sharpExpArg x = t / 2 - t ^ 2 / 3 + t ^ 3 / 4 := by
    rw [sharpExpArg_eq]
    have hx0 : x ≠ 0 := by linarith
    simp only [t]
    field_simp
  rw [hrew]
  constructor
  · have hquad : 0 ≤ (t - 2 / 3) ^ 2 / 4 + 7 / 18 := by positivity
    nlinarith
  · have : 0 ≤ t ^ 2 * (1 / 3 - t / 4) := mul_nonneg (sq_nonneg t) (by linarith)
    have hdiv : 1 / (2 * x) = t / 2 := by simp only [t]; ring
    rw [hdiv]
    linarith

private lemma abs_exp_sharpExpArg_sub_poly_le {x : ℝ} (hx : 1 ≤ x) :
    |Real.exp (sharpExpArg x) - (1 + 1 / (2 * x) - 5 / (24 * x ^ 2) + 5 / (48 * x ^ 3))| ≤
      2 * (x ^ 4)⁻¹ := by
  set t : ℝ := 1 / x
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by simpa [t] using div_le_one_of_le₀ hx (by linarith)
  have hη := sharpExpArg_bounds hx
  have hη1 : sharpExpArg x ≤ 1 / 2 := by
    have : 1 / (2 * x) ≤ 1 / 2 := by
      have : (1 : ℝ) / (2 * x) = t / 2 := by simp only [t]; ring
      linarith
    linarith [hη.2]
  have hexp := exp_cubic_bounds hη.1 (by linarith)
  set η : ℝ := sharpExpArg x
  have hη_eq : η = t / 2 - t ^ 2 / 3 + t ^ 3 / 4 := by
    simp only [η, sharpExpArg_eq, t]
    have hx0 : x ≠ 0 := by linarith
    field_simp
  have hpoly_id :
      (1 + η + η ^ 2 / 2 + η ^ 3 / 6) - (1 + t / 2 - 5 * t ^ 2 / 24 + 5 * t ^ 3 / 48) =
        t ^ 4 * (5 / 36 - 7 * t / 288 - 43 * t ^ 2 / 2592 +
          17 * t ^ 3 / 576 - t ^ 4 / 96 + t ^ 5 / 384) := by
    rw [hη_eq]
    ring
  have hrem_abs :
      |5 / 36 - 7 * t / 288 - 43 * t ^ 2 / 2592 +
          17 * t ^ 3 / 576 - t ^ 4 / 96 + t ^ 5 / 384| ≤ 1 := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have ht3 : t ^ 3 ≤ 1 := by nlinarith
    have ht4 : t ^ 4 ≤ 1 := by nlinarith
    have ht5 : t ^ 5 ≤ 1 := by nlinarith
    have ht2_0 : 0 ≤ t ^ 2 := by positivity
    have ht3_0 : 0 ≤ t ^ 3 := by positivity
    have ht4_0 : 0 ≤ t ^ 4 := by positivity
    have ht5_0 : 0 ≤ t ^ 5 := by positivity
    rw [abs_le]
    constructor <;> linarith
  have hpoly_err :
      |(1 + η + η ^ 2 / 2 + η ^ 3 / 6) - (1 + t / 2 - 5 * t ^ 2 / 24 + 5 * t ^ 3 / 48)| ≤
        t ^ 4 := by
    rw [hpoly_id, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 4)]
    nlinarith [pow_nonneg ht0 4]
  have hexp_err : |Real.exp η - (1 + η + η ^ 2 / 2 + η ^ 3 / 6)| ≤ t ^ 4 := by
    rw [abs_le]
    have hη4 : η ^ 4 ≤ t ^ 4 := by
      have hη_le_t : η ≤ t := by
        have : 1 / (2 * x) = t / 2 := by simp only [t]; ring
        linarith [hη.2]
      exact pow_le_pow_left₀ hη.1 hη_le_t 4
    constructor <;> linarith
  have htarget :
      1 + 1 / (2 * x) - 5 / (24 * x ^ 2) + 5 / (48 * x ^ 3) =
        1 + t / 2 - 5 * t ^ 2 / 24 + 5 * t ^ 3 / 48 := by
    simp only [t]
    have hx0 : x ≠ 0 := by linarith
    field_simp
  have ht4_eq : t ^ 4 = (x ^ 4)⁻¹ := by
    simp only [t, one_div, inv_pow]
  rw [htarget, ← ht4_eq]
  have htri :
      |Real.exp η - (1 + t / 2 - 5 * t ^ 2 / 24 + 5 * t ^ 3 / 48)| ≤
        |Real.exp η - (1 + η + η ^ 2 / 2 + η ^ 3 / 6)| +
          |(1 + η + η ^ 2 / 2 + η ^ 3 / 6) - (1 + t / 2 - 5 * t ^ 2 / 24 + 5 * t ^ 3 / 48)| := by
    have hsplit :
        Real.exp η - (1 + t / 2 - 5 * t ^ 2 / 24 + 5 * t ^ 3 / 48) =
          (Real.exp η - (1 + η + η ^ 2 / 2 + η ^ 3 / 6)) +
            ((1 + η + η ^ 2 / 2 + η ^ 3 / 6) - (1 + t / 2 - 5 * t ^ 2 / 24 + 5 * t ^ 3 / 48)) := by
      ring
    rw [hsplit]
    exact abs_add_le _ _
  linarith

private lemma abs_exp_one_mul_phi_sub_exp_sharpExpArg_le {x : ℝ} (hx : 1 ≤ x) :
    |Real.exp 1 * phi x - Real.exp (sharpExpArg x)| ≤ (x ^ 4)⁻¹ := by
  have hxpos : 0 < x := by linarith
  have ht0 : 0 ≤ 1 / x := by positivity
  have hlow := log_tail4 ht0
  have hhigh := log_tail5_upper ht0
  set α : ℝ := 1 - x * Real.log (1 + 1 / x)
  have hα_le : α ≤ sharpExpArg x := by
    have h1 := mul_le_mul_of_nonneg_left hlow (le_of_lt hxpos)
    have halg :
        x * (1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3 - (1 / x) ^ 4 / 4) =
          1 - sharpExpArg x := by
      rw [sharpExpArg_eq]
      have hx0 : x ≠ 0 := ne_of_gt hxpos
      field_simp
      ring
    linarith [halg ▸ h1]
  have hα_ge : sharpExpArg x - (5 * x ^ 4)⁻¹ ≤ α := by
    have h1 := mul_le_mul_of_nonneg_left hhigh (le_of_lt hxpos)
    have halg :
        x * (1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3 - (1 / x) ^ 4 / 4 + (1 / x) ^ 5 / 5) =
          1 - sharpExpArg x + (5 * x ^ 4)⁻¹ := by
      rw [sharpExpArg_eq]
      have hx0 : x ≠ 0 := ne_of_gt hxpos
      field_simp
      ring
    linarith [halg ▸ h1]
  have hφ : Real.exp 1 * phi x = Real.exp α := by
    rw [phi_eq_exp_neg_mul_log hxpos, ← Real.exp_add]
    congr 1
    simp only [α]
    ring
  rw [hφ]
  have hdiff_nonneg : 0 ≤ sharpExpArg x - α := sub_nonneg.mpr hα_le
  have hdiff_le : sharpExpArg x - α ≤ (5 * x ^ 4)⁻¹ := by linarith
  have hdiff_le_one : sharpExpArg x - α ≤ 1 := by
    have hx4 : (1 : ℝ) ≤ x ^ 4 := one_le_pow₀ hx
    have : (5 * x ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hη_le : sharpExpArg x ≤ 1 / 2 := by
    have h1 : 1 / (2 * x) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith [(sharpExpArg_bounds hx).2]
  have hα_le_half : α ≤ 1 / 2 := le_trans hα_le hη_le
  have hexp_α_le : Real.exp α ≤ 2 := by
    have hsq : Real.exp α ^ 2 ≤ Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by push_cast; linarith)
    nlinarith [Real.exp_one_lt_three, Real.exp_pos α]
  have hfactor : Real.exp (sharpExpArg x) - Real.exp α =
      Real.exp α * (Real.exp (sharpExpArg x - α) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
  have hstep : Real.exp (sharpExpArg x - α) - 1 ≤ 2 * (sharpExpArg x - α) := by
    have habs := Real.abs_exp_sub_one_le (x := sharpExpArg x - α)
      (by rw [abs_of_nonneg hdiff_nonneg]; exact hdiff_le_one)
    rw [abs_of_nonneg hdiff_nonneg] at habs
    exact le_trans (le_abs_self _) habs
  have hbound : Real.exp (sharpExpArg x) - Real.exp α ≤ 4 * (sharpExpArg x - α) := by
    rw [hfactor]
    have hnonneg : 0 ≤ Real.exp (sharpExpArg x - α) - 1 := by
      linarith [Real.one_le_exp hdiff_nonneg]
    nlinarith [Real.exp_pos α]
  have h0 : 0 ≤ Real.exp (sharpExpArg x) - Real.exp α :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr hα_le)
  rw [abs_sub_comm, abs_of_nonneg h0]
  have h45 : 4 * (5 * x ^ 4)⁻¹ ≤ (x ^ 4)⁻¹ := by
    have hx4 : 0 < x ^ 4 := by positivity
    rw [mul_inv, ← mul_assoc]
    nlinarith [inv_pos.mpr hx4]
  linarith

/-- Explicit non-asymptotic $O(x^{-4})$ bound for `e * phi x` (`main.tex:320-321, 357-363`). -/
theorem abs_exp_one_mul_phi_sub_poly_le {x : ℝ} (hx : 1 ≤ x) :
    |Real.exp 1 * phi x - (1 + 1 / (2 * x) - 5 / (24 * x ^ 2) + 5 / (48 * x ^ 3))| ≤
      3 * (x ^ 4)⁻¹ := by
  have h1 := abs_exp_one_mul_phi_sub_exp_sharpExpArg_le hx
  have h2 := abs_exp_sharpExpArg_sub_poly_le hx
  have hsplit :
      Real.exp 1 * phi x - (1 + 1 / (2 * x) - 5 / (24 * x ^ 2) + 5 / (48 * x ^ 3)) =
        (Real.exp 1 * phi x - Real.exp (sharpExpArg x)) +
          (Real.exp (sharpExpArg x) - (1 + 1 / (2 * x) - 5 / (24 * x ^ 2) + 5 / (48 * x ^ 3))) := by
    ring
  rw [hsplit]
  linarith [abs_add_le (Real.exp 1 * phi x - Real.exp (sharpExpArg x))
    (Real.exp (sharpExpArg x) - (1 + 1 / (2 * x) - 5 / (24 * x ^ 2) + 5 / (48 * x ^ 3)))]

/-- Real-variable asymptotic expansion of `sharpBound x` through order $x^{-3}$
(**Theorem 4, Part 2**, `main.tex:356-364`). -/
theorem sharpBound_asymptotic_real :
    (fun x : ℝ ↦ sharpBound x -
        (Real.exp 1)⁻¹ * (1 + 1 / (2 * x) - 5 / (24 * x ^ 2) + 5 / (48 * x ^ 3)))
      =O[atTop] (fun x : ℝ ↦ (x ^ 4)⁻¹) := by
  rw [isBigO_iff]
  refine ⟨2 * (Real.exp 1)⁻¹, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hfac :
      sharpBound x - (Real.exp 1)⁻¹ * (1 + 1 / (2 * x) - 5 / (24 * x ^ 2) + 5 / (48 * x ^ 3)) =
        (Real.exp 1)⁻¹ *
          (Real.exp (sharpExpArg x) - (1 + 1 / (2 * x) - 5 / (24 * x ^ 2) + 5 / (48 * x ^ 3))) := by
    rw [sharpBound_eq, mul_sub]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hfac, abs_mul,
    abs_of_pos (inv_pos.mpr he), abs_of_pos (by positivity : 0 < (x ^ 4)⁻¹)]
  have h := abs_exp_sharpExpArg_sub_poly_le hx
  nlinarith [inv_pos.mpr he]

/-- Real-variable asymptotic expansion of `phi x` through order $x^{-3}$
(`main.tex:320-321, 357-363, 419-420`). -/
theorem phi_asymptotic_real :
    (fun x : ℝ ↦ phi x -
        (Real.exp 1)⁻¹ * (1 + 1 / (2 * x) - 5 / (24 * x ^ 2) + 5 / (48 * x ^ 3)))
      =O[atTop] (fun x : ℝ ↦ (x ^ 4)⁻¹) := by
  rw [isBigO_iff]
  refine ⟨3 * (Real.exp 1)⁻¹, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hfac :
      phi x - (Real.exp 1)⁻¹ * (1 + 1 / (2 * x) - 5 / (24 * x ^ 2) + 5 / (48 * x ^ 3)) =
        (Real.exp 1)⁻¹ *
          (Real.exp 1 * phi x - (1 + 1 / (2 * x) - 5 / (24 * x ^ 2) + 5 / (48 * x ^ 3))) := by
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt he), one_mul]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hfac, abs_mul,
    abs_of_pos (inv_pos.mpr he), abs_of_pos (by positivity : 0 < (x ^ 4)⁻¹)]
  have h := abs_exp_one_mul_phi_sub_poly_le hx
  nlinarith [inv_pos.mpr he]

/-- **Theorem 4, Part 2** (`\label{thm:sharp}`, `main.tex:356-364`):
as $\ell \to \infty$ over $\mathbb{N}$, the sharp upper bound agrees with
$\frac{1}{e}(1 + \frac{1}{2\ell} - \frac{5}{24\ell^2} + \frac{5}{48\ell^3})$
up to $O(\ell^{-4})$. -/
theorem sharpBound_asymptotic :
    (fun ℓ : ℕ ↦ sharpBound ℓ -
        (Real.exp 1)⁻¹ * (1 + 1 / (2 * (ℓ : ℝ)) - 5 / (24 * (ℓ : ℝ) ^ 2) +
          5 / (48 * (ℓ : ℝ) ^ 3)))
      =O[atTop] (fun ℓ : ℕ ↦ ((ℓ : ℝ) ^ 4)⁻¹) :=
  sharpBound_asymptotic_real.comp_tendsto tendsto_natCast_atTop_atTop

/-- **Theorem 4, Part 2** (`\label{thm:sharp}`, `main.tex:320-321, 357-364`):
as $\ell \to \infty$ over $\mathbb{N}$, $(1 + 1/\ell)^{-\ell}$ agrees with
$\frac{1}{e}(1 + \frac{1}{2\ell} - \frac{5}{24\ell^2} + \frac{5}{48\ell^3})$
up to $O(\ell^{-4})$. -/
theorem phi_asymptotic :
    (fun ℓ : ℕ ↦ phi ℓ -
        (Real.exp 1)⁻¹ * (1 + 1 / (2 * (ℓ : ℝ)) - 5 / (24 * (ℓ : ℝ) ^ 2) +
          5 / (48 * (ℓ : ℝ) ^ 3)))
      =O[atTop] (fun ℓ : ℕ ↦ ((ℓ : ℝ) ^ 4)⁻¹) :=
  phi_asymptotic_real.comp_tendsto tendsto_natCast_atTop_atTop

/-- Direct $O(\ell^{-4})$ agreement between `sharpBound ℓ` and `phi ℓ` (`main.tex:356-364`). -/
theorem sharpBound_sub_phi_isBigO :
    (fun ℓ : ℕ ↦ sharpBound ℓ - phi ℓ) =O[atTop] (fun ℓ : ℕ ↦ ((ℓ : ℝ) ^ 4)⁻¹) := by
  have h := sharpBound_asymptotic.sub phi_asymptotic
  convert h using 1
  ext ℓ
  ring

/-- Normalized `e⁻¹`-divided form of Theorem 4, Part 2 (`main.tex:357`):
$\exp(\eta(\ell)) - (1 + 1/\ell)^{-\ell}/e^{-1} = O(\ell^{-4})$. -/
theorem exp_sharpExpArg_sub_phi_div_exp_inv_isBigO :
    (fun ℓ : ℕ ↦ Real.exp (sharpExpArg ℓ) - phi ℓ / (Real.exp 1)⁻¹)
      =O[atTop] (fun ℓ : ℕ ↦ ((ℓ : ℝ) ^ 4)⁻¹) := by
  have h := sharpBound_sub_phi_isBigO.const_mul_left (Real.exp 1)
  convert h using 1
  ext ℓ
  rw [sharpBound_eq, div_inv_eq_mul, mul_sub, ← mul_assoc,
    mul_inv_cancel₀ (ne_of_gt (Real.exp_pos 1)), one_mul, mul_comm (phi ℓ)]

/-! ## Monotonicity and bijectivity of $\phi$, $\ell_\star$, and $\tilde\ell$ -/

/-- Exact derivative of $\phi(x) = (1 + 1/x)^{-x}$ on $x > 0$:
$\phi'(x) = \phi(x) \cdot (\frac{1}{x + 1} - \log(1 + 1/x)) < 0$ (`main.tex:422`). -/
theorem hasDerivAt_phi {x : ℝ} (hx : 0 < x) :
    HasDerivAt phi (phi x * ((x + 1)⁻¹ - Real.log (1 + 1 / x))) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have h1x : 0 < 1 + 1 / x := by positivity
  have h1x0 : 1 + 1 / x ≠ 0 := ne_of_gt h1x
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 + 1 / t) (-(x ^ 2)⁻¹) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0
    simpa [one_div] using h1.const_add 1
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + 1 / t)) (-(x ^ 2)⁻¹ / (1 + 1 / x)) x :=
    hinv.log h1x0
  have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
  have hprod : HasDerivAt (fun t : ℝ ↦ -t * Real.log (1 + 1 / t))
      ((-1) * Real.log (1 + 1 / x) + (-x) * (-(x ^ 2)⁻¹ / (1 + 1 / x))) x :=
    hneg.mul hlog
  have hval :
      (-1) * Real.log (1 + 1 / x) + (-x) * (-(x ^ 2)⁻¹ / (1 + 1 / x)) =
        (x + 1)⁻¹ - Real.log (1 + 1 / x) := by
    have hx1 : x + 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hval] at hprod
  have hexp := hprod.exp
  have hloc : (fun t ↦ Real.exp (-t * Real.log (1 + 1 / t))) =ᶠ[𝓝 x] phi := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact (phi_eq_exp_neg_mul_log ht).symm
  rw [← phi_eq_exp_neg_mul_log hx] at hexp
  exact hexp.congr_of_eventuallyEq hloc.symm

/-- For every $x > 0$, the derivative factor $(x + 1)^{-1} - \log(1 + 1/x)$ is strictly negative. -/
theorem inv_add_one_sub_log_neg {x : ℝ} (hx : 0 < x) :
    (x + 1)⁻¹ - Real.log (1 + 1 / x) < 0 := by
  have hy_pos : 0 < (1 + 1 / x)⁻¹ := by positivity
  have hy_ne : (1 + 1 / x)⁻¹ ≠ 1 := by
    intro heq
    have h1 : 1 + 1 / x = 1 := inv_eq_one.mp heq
    have : 1 / x = 0 := by linarith
    exact ne_of_gt (one_div_pos.mpr hx) this
  have hlt := Real.log_lt_sub_one_of_pos hy_pos hy_ne
  rw [Real.log_inv] at hlt
  have halg : (1 + 1 / x)⁻¹ - 1 = -(x + 1)⁻¹ := by
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hx1 : x + 1 ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-- $\phi(x) = (1 + 1/x)^{-x}$ is strictly decreasing on $(0, \infty)$ (`main.tex:422-423`). -/
theorem strictAntiOn_phi : StrictAntiOn phi (Ioi (0 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (hasDerivAt_phi hx).continuousAt.continuousWithinAt
  · intro x hx
    have hxpos : 0 < x := by simpa [interior_Ioi] using hx
    rw [(hasDerivAt_phi hxpos).deriv]
    exact mul_neg_of_pos_of_neg (phi_pos hxpos) (inv_add_one_sub_log_neg hxpos)

/-- $\phi(x) = (1 + 1/x)^{-x}$ is continuous on $(0, \infty)$. -/
theorem continuousOn_phi : ContinuousOn phi (Ioi (0 : ℝ)) :=
  fun _ hx ↦ (hasDerivAt_phi hx).continuousAt.continuousWithinAt

/-- $\phi(x) \to e^{-1}$ as $x \to \infty$ (`main.tex:193, 400`). -/
theorem tendsto_phi_atTop : Tendsto phi atTop (𝓝 (Real.exp 1)⁻¹) := by
  have h1 : Tendsto (fun x : ℝ ↦ x * Real.log (1 + 1 / x)) atTop (𝓝 1) :=
    Real.tendsto_mul_log_one_add_div_atTop 1
  have h2 :
      Tendsto (fun x : ℝ ↦ Real.exp (-x * Real.log (1 + 1 / x))) atTop (𝓝 (Real.exp (-1))) := by
    have hneg : Tendsto (fun x : ℝ ↦ -x * Real.log (1 + 1 / x)) atTop (𝓝 (-1)) := by
      simpa [neg_mul] using h1.neg
    exact (Real.continuous_exp.tendsto (-1)).comp hneg
  rw [Real.exp_neg] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (phi_eq_exp_neg_mul_log hx).symm

/-- For every $x > 0$, $e^{-1} < \phi(x)$. -/
theorem exp_neg_one_lt_phi {x : ℝ} (hx : 0 < x) : (Real.exp 1)⁻¹ < phi x := by
  have hlog : Real.log (1 + 1 / x) < 1 / x := by
    have h := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + 1 / x)
      (by linarith [one_div_pos.mpr hx])
    linarith
  have hmul : x * Real.log (1 + 1 / x) < 1 := by
    have := mul_lt_mul_of_pos_left hlog hx
    rwa [mul_one_div_cancel (ne_of_gt hx)] at this
  rw [phi_eq_exp_neg_mul_log hx, ← Real.exp_neg]
  exact Real.exp_lt_exp.mpr (by linarith)

/-- $\phi$ maps $[1, \infty)$ bijectively onto $(e^{-1}, 1/2]$ (`main.tex:423`). -/
theorem bijOn_phi : BijOn phi (Ici (1 : ℝ)) (Ioc (Real.exp 1)⁻¹ (1 / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hxpos : 0 < x := by linarith [mem_Ici.mp hx]
    refine ⟨exp_neg_one_lt_phi hxpos, ?_⟩
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hlt
    · simp
    · rw [← phi_one]
      exact le_of_lt (strictAntiOn_phi (by norm_num : (0 : ℝ) < 1) hxpos hlt)
  · exact (strictAntiOn_phi.mono (fun _ hx ↦ show (0 : ℝ) < _ by linarith [mem_Ici.mp hx])).injOn
  · intro y hy
    have hlt_ev : ∀ᶠ x in atTop, phi x < y :=
      tendsto_phi_atTop.eventually (gt_mem_nhds hy.1)
    rcases (hlt_ev.and (eventually_ge_atTop (1 : ℝ))).exists with ⟨N, hN_lt, hN_ge⟩
    have hcont : ContinuousOn phi (Icc 1 N) :=
      continuousOn_phi.mono (fun x hx ↦ show (0 : ℝ) < x by linarith [hx.1])
    have hivt := intermediate_value_Icc' hN_ge hcont
    have hy_mem : y ∈ Icc (phi N) (phi 1) := ⟨le_of_lt hN_lt, by simpa using hy.2⟩
    rcases hivt hy_mem with ⟨x, hxIcc, rfl⟩
    exact ⟨x, hxIcc.1, rfl⟩

/-- Existence of a positive integer $\ell \ge 1$ with
$(1 + 1/\ell)^{-\ell} \le e^{-1} + \varepsilon$ for every $\varepsilon > 0$
(`main.tex:399-400`). -/
theorem exists_ell_phi_le {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ phi ℓ ≤ (Real.exp 1)⁻¹ + ε :=
  ⟨ellPS ε, one_le_ellPS hε, phi_ellPS_le hε⟩

/-- The smallest integer $\ell_\star(\varepsilon) \ge 1$ such that
$(1 + 1/\ell)^{-\ell} \le e^{-1} + \varepsilon$ (`main.tex:398-401`, Proposition 5). -/
noncomputable def ellStar (ε : ℝ) : ℕ := by
  classical
  exact if h : 0 < ε then Nat.find (exists_ell_phi_le h) else 1

/-- For $\varepsilon > 0$, $1 \le \ell_\star(\varepsilon)$. -/
theorem one_le_ellStar {ε : ℝ} (hε : 0 < ε) : 1 ≤ ellStar ε := by
  classical
  simp only [ellStar, hε, ↓reduceDIte]
  exact (Nat.find_spec (exists_ell_phi_le hε)).1

/-- For $\varepsilon > 0$, $(1 + 1/\ell_\star(\varepsilon))^{-\ell_\star(\varepsilon)} \le
e^{-1} + \varepsilon$. -/
theorem phi_ellStar_le {ε : ℝ} (hε : 0 < ε) :
    phi (ellStar ε) ≤ (Real.exp 1)⁻¹ + ε := by
  classical
  simp only [ellStar, hε, ↓reduceDIte]
  exact (Nat.find_spec (exists_ell_phi_le hε)).2

/-- Minimality of $\ell_\star(\varepsilon)$: any integer $\ell \ge 1$ with
$\phi(\ell) \le e^{-1} + \varepsilon$ satisfies $\ell_\star(\varepsilon) \le \ell$. -/
theorem ellStar_le_of_phi_le {ε : ℝ} (hε : 0 < ε) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (h : phi ℓ ≤ (Real.exp 1)⁻¹ + ε) : ellStar ε ≤ ℓ := by
  classical
  simp only [ellStar, hε, ↓reduceDIte]
  exact Nat.find_min' (exists_ell_phi_le hε) ⟨hℓ, h⟩

/-- Any integer `1 ≤ m < ellStar ε` violates the threshold: `e⁻¹ + ε < phi m`. -/
theorem lt_phi_of_lt_ellStar {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm1 : 1 ≤ m) (hm : m < ellStar ε) :
    (Real.exp 1)⁻¹ + ε < phi m := by
  by_contra hle
  push Not at hle
  exact Nat.not_le_of_lt hm (ellStar_le_of_phi_le hε hm1 hle)

/-- For $\varepsilon \ge 1/2 - e^{-1}$, $\ell_\star(\varepsilon) = 1$ (`main.tex:400-401`). -/
theorem ellStar_eq_one_of_le {ε : ℝ} (hε : (1 : ℝ) / 2 - (Real.exp 1)⁻¹ ≤ ε) :
    ellStar ε = 1 := by
  have hpos : 0 < ε := by
    have hlt : (Real.exp 1)⁻¹ < 1 / 2 := by
      simpa [Real.exp_neg] using Real.exp_neg_one_lt_half
    linarith
  apply le_antisymm
  · apply ellStar_le_of_phi_le hpos le_rfl
    simpa using (by linarith : (1 : ℝ) / 2 ≤ (Real.exp 1)⁻¹ + ε)
  · exact one_le_ellStar hpos

/-- For every $\varepsilon > 0$, $\ell_\star(\varepsilon) \le \ell_{\mathrm{PS}}(\varepsilon)$. -/
theorem ellStar_le_ellPS {ε : ℝ} (hε : 0 < ε) : ellStar ε ≤ ellPS ε :=
  ellStar_le_of_phi_le hε (one_le_ellPS hε) (phi_ellPS_le hε)

/-- Lower bound matching the Remark and Table 1 caption (`main.tex:149, 464, 543-544`):
for every integer $\ell \ge 1$, $\phi(\ell) > e^{-1} + \frac{1}{2e(\ell + 1)}$. -/
theorem exp_inv_add_inv_two_exp_succ_lt_phi {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (Real.exp 1)⁻¹ + 1 / (2 * Real.exp 1 * ((ℓ : ℝ) + 1)) < phi ℓ := by
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    simp only [Nat.cast_one, phi_one]
    have hrew :
        (Real.exp 1)⁻¹ + 1 / (2 * Real.exp 1 * (1 + 1)) = 5 / (4 * Real.exp 1) := by
      field_simp
      ring
    rw [hrew, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · have hℓ2' : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
    have ht0 : 0 ≤ 1 / (ℓ : ℝ) := by positivity
    have hlog3 := log_tail3_upper ht0
    have hmul :
        (ℓ : ℝ) * Real.log (1 + 1 / (ℓ : ℝ)) ≤
          1 - 1 / (2 * (ℓ : ℝ)) + 1 / (3 * (ℓ : ℝ) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hlog3 (le_of_lt hℓpos)
      have halg :
          (ℓ : ℝ) * (1 / (ℓ : ℝ) - (1 / (ℓ : ℝ)) ^ 2 / 2 + (1 / (ℓ : ℝ)) ^ 3 / 3) =
            1 - 1 / (2 * (ℓ : ℝ)) + 1 / (3 * (ℓ : ℝ) ^ 2) := by
        have hℓ0 : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓpos
        field_simp
      rwa [halg] at h1
    have hdiff : 1 / (2 * ((ℓ : ℝ) + 1)) ≤ 1 - (ℓ : ℝ) * Real.log (1 + 1 / (ℓ : ℝ)) := by
      have hgap :
          (1 / (2 * (ℓ : ℝ)) - 1 / (3 * (ℓ : ℝ) ^ 2)) - 1 / (2 * ((ℓ : ℝ) + 1)) =
            ((ℓ : ℝ) - 2) / (6 * (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) + 1)) := by
        have hℓ0 : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓpos
        have hℓ1 : (ℓ : ℝ) + 1 ≠ 0 := by linarith
        field_simp
        ring
      have hnonneg : 0 ≤ ((ℓ : ℝ) - 2) / (6 * (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) + 1)) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    have hpos_arg : 0 < 1 / (2 * ((ℓ : ℝ) + 1)) := by positivity
    have hlog_lt : Real.log (1 + 1 / (2 * ((ℓ : ℝ) + 1))) < 1 / (2 * ((ℓ : ℝ) + 1)) := by
      have h := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + 1 / (2 * ((ℓ : ℝ) + 1)))
        (by linarith)
      linarith
    have hexp_lt :
        1 + 1 / (2 * ((ℓ : ℝ) + 1)) < Real.exp (1 - (ℓ : ℝ) * Real.log (1 + 1 / (ℓ : ℝ))) := by
      have h1 := Real.exp_lt_exp.mpr (lt_of_lt_of_le hlog_lt hdiff)
      rwa [Real.exp_log (by positivity)] at h1
    rw [sub_eq_add_neg, Real.exp_add, ← neg_mul, ← phi_eq_exp_neg_mul_log hℓpos] at hexp_lt
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    have hmul' := mul_lt_mul_of_pos_left hexp_lt (inv_pos.mpr he)
    have hrhs : (Real.exp 1)⁻¹ * (Real.exp 1 * phi (ℓ : ℝ)) = phi (ℓ : ℝ) := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt he), one_mul]
    have hlhs :
        (Real.exp 1)⁻¹ * (1 + 1 / (2 * ((ℓ : ℝ) + 1))) =
          (Real.exp 1)⁻¹ + 1 / (2 * Real.exp 1 * ((ℓ : ℝ) + 1)) := by
      have he0 : Real.exp 1 ≠ 0 := ne_of_gt he
      have hℓ1 : (ℓ : ℝ) + 1 ≠ 0 := by linarith
      field_simp
    linarith

/-- Uniform saving bound (`main.tex:149, 464, 543-544`):
for every $\varepsilon > 0$, the sharp integer threshold $\ell_\star(\varepsilon)$ saves at most
one unit over $\ell_{\mathrm{PS}}(\varepsilon)$:
$\ell_{\mathrm{PS}}(\varepsilon) - 1 \le \ell_\star(\varepsilon) \le
\ell_{\mathrm{PS}}(\varepsilon)$. -/
theorem ellPS_sub_one_le_ellStar {ε : ℝ} (hε : 0 < ε) :
    ellPS ε - 1 ≤ ellStar ε := by
  by_contra hlt
  have hle : ellStar ε + 1 < ellPS ε := by omega
  have hceil_lt : (ellStar ε + 1 : ℝ) < 1 / (2 * Real.exp 1 * ε) := by
    have hlt' : (ellStar ε + 1 : ℕ) < ⌈1 / (2 * Real.exp 1 * ε)⌉₊ := by
      rwa [← ellPS_eq_ceil]
    exact_mod_cast (Nat.lt_ceil.mp hlt')
  have hε_lt : ε < 1 / (2 * Real.exp 1 * ((ellStar ε : ℝ) + 1)) := by
    have hpos1 : 0 < 2 * Real.exp 1 * ε := by positivity
    have hpos2 : 0 < 2 * Real.exp 1 * ((ellStar ε : ℝ) + 1) := by positivity
    rw [lt_div_iff₀ hpos1] at hceil_lt
    rw [lt_div_iff₀ hpos2]
    linarith
  have hphi_gt := exp_inv_add_inv_two_exp_succ_lt_phi (one_le_ellStar hε)
  have hphi_le := phi_ellStar_le hε
  linarith

/-- The unique real solution $\tilde\ell(\varepsilon) \ge 1$ of
$\phi(\tilde\ell(\varepsilon)) = e^{-1} + \varepsilon$ for $\varepsilon \in (0, 1/2 - e^{-1}]$
(`main.tex:424-427`). Outside that interval it defaults to `1`. -/
noncomputable def ellTilde (ε : ℝ) : ℝ := by
  classical
  exact if h : 0 < ε ∧ ε ≤ 1 / 2 - (Real.exp 1)⁻¹ then
    (bijOn_phi.surjOn
      (show (Real.exp 1)⁻¹ + ε ∈ Ioc (Real.exp 1)⁻¹ (1 / 2) from
        ⟨by linarith [h.1], by linarith [h.2]⟩)).choose
  else 1

/-- For $\varepsilon \in (0, 1/2 - e^{-1}]$, $1 \le \tilde\ell(\varepsilon)$. -/
theorem one_le_ellTilde {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2 - (Real.exp 1)⁻¹) :
    1 ≤ ellTilde ε := by
  classical
  have h : 0 < ε ∧ ε ≤ 1 / 2 - (Real.exp 1)⁻¹ := ⟨hε0, hε1⟩
  simp only [ellTilde, h]
  exact (bijOn_phi.surjOn
    (show (Real.exp 1)⁻¹ + ε ∈ Ioc (Real.exp 1)⁻¹ (1 / 2) from
      ⟨by linarith, by linarith⟩)).choose_spec.1

/-- For $\varepsilon \in (0, 1/2 - e^{-1}]$,
$\phi(\tilde\ell(\varepsilon)) = e^{-1} + \varepsilon$. -/
theorem phi_ellTilde {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2 - (Real.exp 1)⁻¹) :
    phi (ellTilde ε) = (Real.exp 1)⁻¹ + ε := by
  classical
  have h : 0 < ε ∧ ε ≤ 1 / 2 - (Real.exp 1)⁻¹ := ⟨hε0, hε1⟩
  simp only [ellTilde, h]
  exact (bijOn_phi.surjOn
    (show (Real.exp 1)⁻¹ + ε ∈ Ioc (Real.exp 1)⁻¹ (1 / 2) from
      ⟨by linarith, by linarith⟩)).choose_spec.2

/-- Uniqueness of $\tilde\ell(\varepsilon)$ (`main.tex:425`). -/
theorem ellTilde_unique {ε x : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2 - (Real.exp 1)⁻¹)
    (hx : 1 ≤ x) (hphi : phi x = (Real.exp 1)⁻¹ + ε) :
    x = ellTilde ε := by
  exact bijOn_phi.injOn hx (one_le_ellTilde hε0 hε1) (hphi.trans (phi_ellTilde hε0 hε1).symm)

/-- Exact ceiling relation (`main.tex:427`): for $\varepsilon \in (0, 1/2 - e^{-1}]$,
$\ell_\star(\varepsilon) = \lceil \tilde\ell(\varepsilon) \rceil$. -/
theorem ellStar_eq_ceil_ellTilde {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2 - (Real.exp 1)⁻¹) :
    ellStar ε = ⌈ellTilde ε⌉₊ := by
  have ht1 : 1 ≤ ellTilde ε := one_le_ellTilde hε0 hε1
  have hceil_pos : 1 ≤ ⌈ellTilde ε⌉₊ := by
    have : (1 : ℕ) ≤ ⌈ellTilde ε⌉₊ := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have h1 := Nat.le_ceil (ellTilde ε)
      have h2 : ((⌈ellTilde ε⌉₊ : ℕ) : ℝ) = 0 := by exact_mod_cast h0
      linarith
    exact this
  apply le_antisymm
  · apply ellStar_le_of_phi_le hε0 hceil_pos
    rw [← phi_ellTilde hε0 hε1]
    have hle : ellTilde ε ≤ (⌈ellTilde ε⌉₊ : ℝ) := Nat.le_ceil _
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq]
    · have hpos1 : (0 : ℝ) < ellTilde ε := by linarith
      have hpos2 : (0 : ℝ) < (⌈ellTilde ε⌉₊ : ℝ) := by linarith
      exact le_of_lt (strictAntiOn_phi hpos1 hpos2 hlt)
  · rw [Nat.ceil_le]
    by_contra hlt
    push Not at hlt
    have hstar_pos : (0 : ℝ) < (ellStar ε : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (one_le_ellStar hε0)
    have hpos_t : (0 : ℝ) < ellTilde ε := by linarith
    have hphi_gt : phi (ellTilde ε) < phi (ellStar ε) :=
      strictAntiOn_phi hstar_pos hpos_t hlt
    rw [phi_ellTilde hε0 hε1] at hphi_gt
    linarith [phi_ellStar_le hε0]

/-! ## Proposition 5: Real Asymptotic, Integer Disproof, Repair & Certificate -/

/-- **Proposition 5 (real-valued threshold)** (`\label{prop:sharp}`, `main.tex:147, 450`):
$\tilde\ell(\varepsilon) = \frac{1}{2e\varepsilon} - \frac{5}{12} + O(\varepsilon)$ as
$\varepsilon \to 0^+$. -/
theorem ellTilde_asymptotic :
    (fun ε : ℝ ↦ ellTilde ε - (1 / (2 * Real.exp 1 * ε) - 5 / 12)) =O[𝓝[>] 0] id := by
  rw [isBigO_iff]
  refine ⟨140 * Real.exp 1, ?_⟩
  have hδ : (0 : ℝ) < min (1 / 2 - (Real.exp 1)⁻¹) (1 / (12 * Real.exp 1)) := by
    have hlt : (Real.exp 1)⁻¹ < 1 / 2 := by
      simpa [Real.exp_neg] using Real.exp_neg_one_lt_half
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    exact lt_min (by linarith) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε_half : ε ≤ 1 / 2 - (Real.exp 1)⁻¹ := le_trans (le_of_lt hε.2) (min_le_left _ _)
  have hε_small : ε < 1 / (12 * Real.exp 1) := lt_of_lt_of_le hε.2 (min_le_right _ _)
  set x : ℝ := ellTilde ε
  set u : ℝ := 2 * Real.exp 1 * ε
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hu_pos : 0 < u := by positivity
  have hu_small : u < 1 / 6 := by
    have h1 : ε * (12 * Real.exp 1) < 1 := (lt_div_iff₀ (by positivity)).mp hε_small
    dsimp only [u]
    linarith
  have hx1 : 1 ≤ x := one_le_ellTilde hε0 hε_half
  have hxpos : 0 < x := by linarith
  have hphi_eq : Real.exp 1 * phi x = 1 + u / 2 := by
    rw [phi_ellTilde hε0 hε_half, mul_add, mul_inv_cancel₀ (ne_of_gt he)]
    dsimp only [u]
    ring
  -- Step 1: Upper bound x ≤ 1 / u from Lemma 1
  have hps := polya_szego_bound_real hxpos
  have hmul_ps : Real.exp 1 * phi x ≤ 1 + 1 / (2 * x) := by
    have h := mul_le_mul_of_nonneg_left hps (le_of_lt he)
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt he), one_mul] at h
  have hux_le_one : u * x ≤ 1 := by
    have : u / 2 ≤ 1 / (2 * x) := by linarith
    have h1 : u ≤ 1 / x := by
      have : 1 / (2 * x) = (1 / x) / 2 := by ring
      linarith
    rwa [le_div_iff₀ hxpos] at h1
  -- Step 2: Explicit O(x⁻³) expansion of e * phi x = 1 + u / 2
  have h4 := abs_exp_one_mul_phi_sub_poly_le hx1
  rw [hphi_eq] at h4
  have h3 : |(1 / x - 5 / (12 * x ^ 2)) - u| ≤ 7 / x ^ 3 := by
    have hrew :
        (1 + u / 2) - (1 + 1 / (2 * x) - 5 / (24 * x ^ 2) + 5 / (48 * x ^ 3)) =
          (u - (1 / x - 5 / (12 * x ^ 2))) / 2 - 5 / (48 * x ^ 3) := by
      have hx0 : x ≠ 0 := ne_of_gt hxpos
      field_simp
      ring
    rw [hrew] at h4
    have hx4_le : (x ^ 4)⁻¹ ≤ 1 / x ^ 3 := by
      have h1 : x ^ 3 ≤ x ^ 4 := by
        calc x ^ 3 = x ^ 3 * 1 := (mul_one _).symm
          _ ≤ x ^ 3 * x := mul_le_mul_of_nonneg_left hx1 (by positivity)
          _ = x ^ 4 := by ring
      simpa [one_div] using inv_anti₀ (by positivity : 0 < x ^ 3) h1
    have h548 : 5 / (48 * x ^ 3) = (5 / 48) * (1 / x ^ 3) := by ring
    have h7eq : 7 / x ^ 3 = 7 * (1 / x ^ 3) := by ring
    have hx3_pos : 0 < 1 / x ^ 3 := by positivity
    rw [abs_le] at h4 ⊢
    constructor <;> linarith
  -- Step 3: Lower bound x ≥ 2 and 1 / x ≤ 2 * u
  have hx_ge_two : 2 ≤ x := by
    by_contra hxlt
    push Not at hxlt
    have hphi_gt : phi 2 < phi x := strictAntiOn_phi hxpos (by norm_num) hxlt
    have hphi2 : phi 2 = 4 / 9 := by
      have h2 := phi_nat_eq_inv_pow 2
      norm_num at h2
      exact h2
    have h49 : (Real.exp 1)⁻¹ + ε < 4 / 9 := by
      have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have he_inv : (Real.exp 1)⁻¹ < 0.3679 := by
        rw [inv_lt_comm₀ he (by norm_num)]
        linarith
      have hε_num : ε < 1 / 24 := by
        have : 1 / (12 * Real.exp 1) < 1 / 24 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      linarith
    rw [phi_ellTilde hε0 hε_half, hphi2] at hphi_gt
    linarith
  have hlog3 := log_tail3_upper (by positivity : 0 ≤ 1 / x)
  have hexp_ge : 1 + 1 / (2 * x) - 1 / (3 * x ^ 2) ≤ Real.exp 1 * phi x := by
    have hmul :
        x * Real.log (1 + 1 / x) ≤ 1 - 1 / (2 * x) + 1 / (3 * x ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hlog3 (le_of_lt hxpos)
      have halg :
          x * (1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3) =
            1 - 1 / (2 * x) + 1 / (3 * x ^ 2) := by
        have hx0 : x ≠ 0 := ne_of_gt hxpos
        field_simp
      rwa [halg] at h1
    have hadd := Real.add_one_le_exp (1 - x * Real.log (1 + 1 / x))
    have hφ : Real.exp 1 * phi x = Real.exp (1 - x * Real.log (1 + 1 / x)) := by
      rw [phi_eq_exp_neg_mul_log hxpos, ← Real.exp_add]
      congr 1; ring
    linarith
  have hinv_le_two_u : 1 / x ≤ 2 * u := by
    have hsq : 1 / (3 * x ^ 2) ≤ 1 / (6 * x) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hu_ge : 1 / (3 * x) ≤ u / 2 := by
      have : 1 / (2 * x) - 1 / (6 * x) = 1 / (3 * x) := by
        have hx0 : x ≠ 0 := ne_of_gt hxpos
        field_simp
        ring
      linarith
    have h23 : 2 / (3 * x) ≤ u := by
      have : 2 / (3 * x) = 2 * (1 / (3 * x)) := by ring
      linarith
    have : 1 / x ≤ (3 / 2) * u := by
      have h1 : 2 / (3 * x) = (2 / 3) * (1 / x) := by ring
      linarith
    linarith
  -- Step 4: Bound |u - 1 / x| ≤ 8 / x^2 ≤ 32 * u^2 and conclude
  have hu_sub_inv : |1 / x - u| ≤ 8 / x ^ 2 := by
    have hx3_le : 7 / x ^ 3 ≤ 7 / x ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_nonneg (le_of_lt hxpos) 2]
    have h512 : 5 / (12 * x ^ 2) ≤ 1 / x ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h512_0 : 0 ≤ 5 / (12 * x ^ 2) := by positivity
    have h8eq : 8 / x ^ 2 = 7 / x ^ 2 + 1 / x ^ 2 := by ring
    rw [abs_le] at h3 ⊢
    constructor <;> linarith
  have h1_sub_invux : |1 - 1 / (u * x)| ≤ 32 * u := by
    have hrew : 1 - 1 / (u * x) = (u - 1 / x) / u := by
      have hu0 : u ≠ 0 := ne_of_gt hu_pos
      have hx0 : x ≠ 0 := ne_of_gt hxpos
      field_simp
    rw [hrew, abs_div, abs_of_pos hu_pos, abs_sub_comm]
    rw [div_le_iff₀ hu_pos]
    have hsq : 1 / x ^ 2 ≤ 4 * u ^ 2 := by
      have : (1 / x) ^ 2 ≤ (2 * u) ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le_two_u 2
      have heq : (1 / x) ^ 2 = 1 / x ^ 2 := by ring
      linarith
    have h8 : 8 / x ^ 2 = 8 * (1 / x ^ 2) := by ring
    linarith
  have hmain_id :
      (1 / u - 5 / 12) - x =
        (x / u) * ((1 / x - 5 / (12 * x ^ 2)) - u) - (5 / 12) * (1 - 1 / (u * x)) := by
    have hu0 : u ≠ 0 := ne_of_gt hu_pos
    have hx0 : x ≠ 0 := ne_of_gt hxpos
    field_simp
    ring
  have hterm1 : |(x / u) * ((1 / x - 5 / (12 * x ^ 2)) - u)| ≤ 28 * u := by
    rw [abs_mul, abs_of_pos (div_pos hxpos hu_pos)]
    have h1 : (x / u) * |(1 / x - 5 / (12 * x ^ 2)) - u| ≤ (x / u) * (7 / x ^ 3) :=
      mul_le_mul_of_nonneg_left h3 (le_of_lt (div_pos hxpos hu_pos))
    have h2 : (x / u) * (7 / x ^ 3) = (7 / u) * (1 / x ^ 2) := by
      have hx0 : x ≠ 0 := ne_of_gt hxpos
      field_simp
    have hsq : 1 / x ^ 2 ≤ 4 * u ^ 2 := by
      have : (1 / x) ^ 2 ≤ (2 * u) ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le_two_u 2
      have heq : (1 / x) ^ 2 = 1 / x ^ 2 := by ring
      linarith
    have h3' : (7 / u) * (1 / x ^ 2) ≤ (7 / u) * (4 * u ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h4' : (7 / u) * (4 * u ^ 2) = 28 * u := by
      have hu0 : u ≠ 0 := ne_of_gt hu_pos
      field_simp
      ring
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos hε0, abs_sub_comm]
  have hrew_u : 1 / (2 * Real.exp 1 * ε) - 5 / 12 - ellTilde ε = (1 / u - 5 / 12) - x := rfl
  rw [hrew_u, hmain_id]
  have htri' :
      |(x / u) * ((1 / x - 5 / (12 * x ^ 2)) - u) - (5 / 12) * (1 - 1 / (u * x))| ≤
        |(x / u) * ((1 / x - 5 / (12 * x ^ 2)) - u)| +
          (5 / 12) * |1 - 1 / (u * x)| := by
    have ha := abs_sub ((x / u) * ((1 / x - 5 / (12 * x ^ 2)) - u))
      ((5 / 12) * (1 - 1 / (u * x)))
    have hb : |(5 / 12 : ℝ) * (1 - 1 / (u * x))| = (5 / 12) * |1 - 1 / (u * x)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 12)]
    linarith
  have hfinal : 28 * u + (5 / 12) * (32 * u) ≤ 140 * Real.exp 1 * ε := by
    dsimp only [u]
    linarith [mul_pos he hε0]
  linarith

/-- **Formalization Note / Counterexample to the literal integer $O(\varepsilon)$ reading of
Proposition 5** (`main.tex:409-410`):
Because $\ell_\star(\varepsilon) = \lceil \tilde\ell(\varepsilon) \rceil$ takes integer values
while $\tilde\ell(\varepsilon)$ ranges continuously over $[1, \infty)$ as $\varepsilon \to 0^+$,
the difference $\ell_\star(\varepsilon) - (1/(2e\varepsilon) - 5/12)$ does not converge to $0$
(it equals $1/2 + O(\varepsilon)$ along $\varepsilon_m = \phi(m + 3/2) - e^{-1} \to 0^+$) and
therefore is **not** $O(\varepsilon)$ as $\varepsilon \to 0^+$. -/
theorem prop_sharp_integer_not_isBigO :
    ¬ ((fun ε : ℝ ↦ (ellStar ε : ℝ) - (1 / (2 * Real.exp 1 * ε) - 5 / 12)) =O[𝓝[>] 0] id) := by
  intro hO
  have hdiff : (fun ε : ℝ ↦ (ellStar ε : ℝ) - ellTilde ε) =O[𝓝[>] 0] id := by
    have hsub := hO.sub ellTilde_asymptotic
    convert hsub using 1
    ext ε
    ring
  have htend : Tendsto (fun ε : ℝ ↦ (ellStar ε : ℝ) - ellTilde ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    exact hdiff.trans_tendsto h1
  let seq : ℕ → ℝ := fun m ↦ phi ((m : ℝ) + 3 / 2) - (Real.exp 1)⁻¹
  have hseq_gt : ∀ m : ℕ, 0 < seq m := fun m ↦
    sub_pos.mpr (exp_neg_one_lt_phi (by positivity))
  have hseq_le : ∀ m : ℕ, seq m ≤ 1 / 2 - (Real.exp 1)⁻¹ := fun m ↦ by
    have hle : phi ((m : ℝ) + 3 / 2) ≤ phi 1 := by
      have hlt : (1 : ℝ) < (m : ℝ) + 3 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hpos : (0 : ℝ) < (m : ℝ) + 3 / 2 := by linarith
      exact le_of_lt (strictAntiOn_phi (by norm_num) hpos hlt)
    rw [phi_one] at hle
    dsimp only [seq]
    linarith
  have hseq_tendsto : Tendsto seq atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hseq_gt⟩
    have hshift : Tendsto (fun m : ℕ ↦ (m : ℝ) + 3 / 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (3 / 2 : ℝ) tendsto_natCast_atTop_atTop
    have hphi_t := tendsto_phi_atTop.comp hshift
    have hsub := hphi_t.sub (tendsto_const_nhds (x := (Real.exp 1)⁻¹))
    simpa [seq, sub_self] using hsub
  have hval : ∀ m : ℕ, (ellStar (seq m) : ℝ) - ellTilde (seq m) = 1 / 2 := by
    intro m
    have ht_eq : ellTilde (seq m) = (m : ℝ) + 3 / 2 := by
      refine (ellTilde_unique (hseq_gt m) (hseq_le m)
        (by linarith [Nat.cast_nonneg (α := ℝ) m]) ?_).symm
      dsimp only [seq]
      ring
    have hs_eq : ellStar (seq m) = m + 2 := by
      rw [ellStar_eq_ceil_ellTilde (hseq_gt m) (hseq_le m), ht_eq]
      apply le_antisymm
      · rw [Nat.ceil_le]
        push_cast
        linarith
      · by_contra hlt
        have hle : ⌈(m : ℝ) + 3 / 2⌉₊ ≤ m + 1 := by omega
        have h1 : (m : ℝ) + 3 / 2 ≤ ((m + 1 : ℕ) : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
        push_cast at h1
        linarith
    rw [hs_eq, ht_eq]
    push_cast
    ring
  have hconst : Tendsto (fun m : ℕ ↦ (ellStar (seq m) : ℝ) - ellTilde (seq m)) atTop (𝓝 0) :=
    htend.comp hseq_tendsto
  have hhalf : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    rwa [show (fun m : ℕ ↦ (ellStar (seq m) : ℝ) - ellTilde (seq m)) = fun _ ↦ (1 / 2 : ℝ)
      from funext hval] at hconst
  have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hhalf
  norm_num at heq

/-- **Proposition 5 (repaired integer estimate)** (`\label{prop:sharp}`,
`main.tex:147-148, 450-451`): there exists $r(\varepsilon) = O(\varepsilon)$ as
$\varepsilon \to 0^+$ such that for all sufficiently small $\varepsilon > 0$,
$\ell_\star(\varepsilon) = \lceil \frac{1}{2e\varepsilon} - \frac{5}{12} + r(\varepsilon) \rceil$.
-/
theorem prop_sharp_integer_asymptotic :
    ∃ r : ℝ → ℝ, r =O[𝓝[>] 0] id ∧
      ∀ᶠ ε in 𝓝[>] 0, ellStar ε = ⌈1 / (2 * Real.exp 1 * ε) - 5 / 12 + r ε⌉₊ := by
  refine ⟨fun ε ↦ ellTilde ε - (1 / (2 * Real.exp 1 * ε) - 5 / 12), ellTilde_asymptotic, ?_⟩
  have hδ : (0 : ℝ) < 1 / 2 - (Real.exp 1)⁻¹ := by
    have hlt : (Real.exp 1)⁻¹ < 1 / 2 := by
      simpa [Real.exp_neg] using Real.exp_neg_one_lt_half
    linarith
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  rw [ellStar_eq_ceil_ellTilde hε.1 (le_of_lt hε.2)]
  congr 1
  ring

/-- Coarse $O(1)$ error bound for the integer threshold $\ell_\star(\varepsilon)$ as
$\varepsilon \to 0^+$. -/
theorem ellStar_sub_asymptotic_isBigO_one :
    (fun ε : ℝ ↦ (ellStar ε : ℝ) - (1 / (2 * Real.exp 1 * ε) - 5 / 12))
      =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
  have hround : (fun ε : ℝ ↦ (ellStar ε : ℝ) - ellTilde ε) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    have hδ : (0 : ℝ) < 1 / 2 - (Real.exp 1)⁻¹ := by
      have hlt : (Real.exp 1)⁻¹ < 1 / 2 := by
        simpa [Real.exp_neg] using Real.exp_neg_one_lt_half
      linarith
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    rw [ellStar_eq_ceil_ellTilde hε.1 (le_of_lt hε.2), Real.norm_eq_abs, norm_one, mul_one]
    have hge : 0 ≤ (⌈ellTilde ε⌉₊ : ℝ) - ellTilde ε := sub_nonneg.mpr (Nat.le_ceil _)
    have hlt : (⌈ellTilde ε⌉₊ : ℝ) - ellTilde ε < 1 := by
      have ht0 : 0 ≤ ellTilde ε := by linarith [one_le_ellTilde hε.1 (le_of_lt hε.2)]
      have h1 := Nat.ceil_lt_add_one ht0
      linarith
    rw [abs_of_nonneg hge]
    exact le_of_lt hlt
  have hreal_one :
      (fun ε : ℝ ↦ ellTilde ε - (1 / (2 * Real.exp 1 * ε) - 5 / 12))
        =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
    refine ellTilde_asymptotic.trans ?_
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    rw [Real.norm_eq_abs, norm_one, mul_one, id, abs_of_pos hε.1]
    exact le_of_lt hε.2
  have hadd := hround.add hreal_one
  convert hadd using 1
  ext ε
  ring

/-- Constructive certificate from Theorem 4 (`main.tex:453-456`):
for any candidate $\ell \ge 1$ and $\varepsilon > 0$, if
$\exp(1/(2\ell) - 1/(3\ell^2) + 1/(4\ell^3)) \le 1 + e\varepsilon$, then
$(1 + 1/\ell)^{-\ell} \le e^{-1} + \varepsilon$ and hence $\ell_\star(\varepsilon) \le \ell$. -/
theorem sharp_certificate {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ε : ℝ} (hε : 0 < ε)
    (hcert : Real.exp (sharpExpArg ℓ) ≤ 1 + Real.exp 1 * ε) :
    phi ℓ ≤ (Real.exp 1)⁻¹ + ε ∧ ellStar ε ≤ ℓ := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : sharpBound ℓ ≤ (Real.exp 1)⁻¹ + ε := by
    rw [sharpBound_eq]
    have hmul := mul_le_mul_of_nonneg_left hcert (inv_nonneg.mpr (le_of_lt he))
    have hrhs : (Real.exp 1)⁻¹ * (1 + Real.exp 1 * ε) = (Real.exp 1)⁻¹ + ε := by
      rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt he), one_mul]
    linarith
  have hphi : phi ℓ ≤ (Real.exp 1)⁻¹ + ε := le_trans (sharp_bound hℓ) h1
  exact ⟨hphi, ellStar_le_of_phi_le hε hℓ hphi⟩

/-! ## Concrete Table 1 verifications (`main.tex:527-531`) -/

private lemma ellPS_eq_of_bounds {ε : ℝ} {k : ℕ} (hlo : (k - 1 : ℝ) < 1 / (2 * Real.exp 1 * ε))
    (hhi : 1 / (2 * Real.exp 1 * ε) ≤ (k : ℝ)) : ellPS ε = k := by
  rw [ellPS_eq_ceil]
  apply le_antisymm
  · exact Nat.ceil_le.mpr hhi
  · by_contra hlt
    have hle : ⌈1 / (2 * Real.exp 1 * ε)⌉₊ ≤ k - 1 := by omega
    have h1 : 1 / (2 * Real.exp 1 * ε) ≤ ((k - 1 : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.cast_zero] at hhi
      have : (0 : ℝ) < 1 / (2 * Real.exp 1 * ε) := by
        by_contra hnp
        push Not at hnp
        have hzero : ⌈1 / (2 * Real.exp 1 * ε)⌉₊ = 0 := Nat.ceil_eq_zero.mpr hnp
        omega
      linarith
    · have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk
      linarith

/-- Table 1, row 1 ($\varepsilon = 10^{-1}$, `main.tex:527`):
$\ell_{\mathrm{BF}} = 11$, $\ell_{\mathrm{PS}} = 2$, $\ell_\star = 2$. -/
theorem table1_eps_one_tenth :
    ellBF (1 / 10) = 11 ∧ ellPS (1 / 10) = 2 ∧ ellStar (1 / 10) = 2 := by
  have he_lo := Real.exp_one_gt_d9
  have he_hi := Real.exp_one_lt_d9
  have hden : (0 : ℝ) < 2 * Real.exp 1 * (1 / 10) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simpa using ellBF_inv_nat (k := 10) (by decide)
  · apply ellPS_eq_of_bounds
    · rw [lt_div_iff₀ hden]; norm_num; linarith
    · rw [div_le_iff₀ hden]; norm_num; linarith
  · have hle2 : ellStar (1 / 10) ≤ 2 := by
      apply ellStar_le_of_phi_le (by norm_num) (by decide)
      rw [phi_nat_eq_inv_pow 2]
      have hinv : (0.36787944116 : ℝ) < (Real.exp 1)⁻¹ := by
        simpa [Real.exp_neg] using Real.exp_neg_one_gt_d9
      norm_num
      linarith
    have hgt1 : 1 < ellStar (1 / 10) := by
      by_contra hle1
      have heq1 : ellStar (1 / 10) = 1 :=
        le_antisymm (by omega) (one_le_ellStar (by norm_num))
      have hphi1 := phi_ellStar_le (by norm_num : (0 : ℝ) < 1 / 10)
      rw [heq1, Nat.cast_one, phi_one] at hphi1
      have hinv : (Real.exp 1)⁻¹ < (0.3678794412 : ℝ) := by
        simpa [Real.exp_neg] using Real.exp_neg_one_lt_d9
      linarith
    omega

/-- Table 1, row 2 ($\varepsilon = 5 \cdot 10^{-2}$, `main.tex:528`):
$\ell_{\mathrm{BF}} = 21$, $\ell_{\mathrm{PS}} = 4$, $\ell_\star = 4$. -/
theorem table1_eps_one_twentieth :
    ellBF (1 / 20) = 21 ∧ ellPS (1 / 20) = 4 ∧ ellStar (1 / 20) = 4 := by
  have he_lo := Real.exp_one_gt_d9
  have he_hi := Real.exp_one_lt_d9
  have hden : (0 : ℝ) < 2 * Real.exp 1 * (1 / 20) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simpa using ellBF_inv_nat (k := 20) (by decide)
  · apply ellPS_eq_of_bounds
    · rw [lt_div_iff₀ hden]; norm_num; linarith
    · rw [div_le_iff₀ hden]; norm_num; linarith
  · have hle4 : ellStar (1 / 20) ≤ 4 := by
      apply ellStar_le_of_phi_le (by norm_num) (by decide)
      rw [phi_nat_eq_inv_pow 4]
      have hinv : (0.36787944116 : ℝ) < (Real.exp 1)⁻¹ := by
        simpa [Real.exp_neg] using Real.exp_neg_one_gt_d9
      norm_num
      linarith
    have hgt3 : 3 < ellStar (1 / 20) := by
      by_contra hle3
      have hle_phi : phi 3 ≤ (Real.exp 1)⁻¹ + 1 / 20 := by
        have h1 := phi_ellStar_le (by norm_num : (0 : ℝ) < 1 / 20)
        have hpos : (0 : ℝ) < (ellStar (1 / 20) : ℝ) := by
          exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (one_le_ellStar (by norm_num))
        rcases eq_or_lt_of_le (show ellStar (1 / 20) ≤ 3 by omega) with heq | hlt
        · have hcast : (ellStar (1 / 20) : ℝ) = 3 := by exact_mod_cast heq
          rwa [hcast] at h1
        · have hanti := strictAntiOn_phi hpos (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hlt)
          linarith
      have hphi3 : phi 3 = 27 / 64 := by
        have h3 := phi_nat_eq_inv_pow 3
        norm_num at h3
        exact h3
      have hinv : (Real.exp 1)⁻¹ < (0.3678794412 : ℝ) := by
        simpa [Real.exp_neg] using Real.exp_neg_one_lt_d9
      linarith
    omega

/-- Table 1, row 3 ($\varepsilon = 10^{-2}$, `main.tex:529`):
$\ell_{\mathrm{BF}} = 101$, $\ell_{\mathrm{PS}} = 19$, $\ell_\star = 18$,
witnessing a strict 1-unit saving $\ell_\star < \ell_{\mathrm{PS}}$. -/
theorem table1_eps_one_hundredth :
    ellBF (1 / 100) = 101 ∧ ellPS (1 / 100) = 19 ∧ ellStar (1 / 100) = 18 := by
  have he_lo := Real.exp_one_gt_d9
  have he_hi := Real.exp_one_lt_d9
  have hden : (0 : ℝ) < 2 * Real.exp 1 * (1 / 100) := by positivity
  have hps19 : ellPS (1 / 100) = 19 := by
    apply ellPS_eq_of_bounds
    · rw [lt_div_iff₀ hden]; norm_num; linarith
    · rw [div_le_iff₀ hden]; norm_num; linarith
  refine ⟨?_, hps19, ?_⟩
  · simpa using ellBF_inv_nat (k := 100) (by decide)
  · have hge18 : 18 ≤ ellStar (1 / 100) := by
      have h := ellPS_sub_one_le_ellStar (by norm_num : (0 : ℝ) < 1 / 100)
      omega
    have hle18 : ellStar (1 / 100) ≤ 18 := by
      apply (sharp_certificate (ℓ := 18) (by decide) (by norm_num : (0 : ℝ) < 1 / 100) ?_).2
      have hη_le : sharpExpArg 18 ≤ 0.0268 := by
        rw [sharpExpArg_eq]; norm_num
      have hη_nonneg : 0 ≤ sharpExpArg 18 := (sharpExpArg_bounds (by norm_num)).1
      have hexp := (exp_cubic_bounds hη_nonneg (by linarith)).2
      have hpoly :
          1 + sharpExpArg 18 + sharpExpArg 18 ^ 2 / 2 + sharpExpArg 18 ^ 3 / 6 +
            sharpExpArg 18 ^ 4 / 8 ≤ 1.02718 := by
        have hsq : sharpExpArg 18 ^ 2 ≤ 0.0268 ^ 2 :=
          pow_le_pow_left₀ hη_nonneg hη_le 2
        have hcu : sharpExpArg 18 ^ 3 ≤ 0.0268 ^ 3 :=
          pow_le_pow_left₀ hη_nonneg hη_le 3
        have hqu : sharpExpArg 18 ^ 4 ≤ 0.0268 ^ 4 :=
          pow_le_pow_left₀ hη_nonneg hη_le 4
        linarith
      linarith
    omega

/-- Table 1, row 4 ($\varepsilon = 10^{-3}$, `main.tex:530, 542`):
$\ell_{\mathrm{BF}} = 1001$, $\ell_{\mathrm{PS}} = 184$, $\ell_\star = 184$, witnessing that
integer rounding can swallow the saving and leave $\ell_\star = \ell_{\mathrm{PS}}$. -/
theorem table1_eps_one_thousandth :
    ellBF (1 / 1000) = 1001 ∧ ellPS (1 / 1000) = 184 ∧ ellStar (1 / 1000) = 184 := by
  have he_lo := Real.exp_one_gt_d9
  have he_hi := Real.exp_one_lt_d9
  have hden : (0 : ℝ) < 2 * Real.exp 1 * (1 / 1000) := by positivity
  have hps184 : ellPS (1 / 1000) = 184 := by
    apply ellPS_eq_of_bounds
    · rw [lt_div_iff₀ hden]; norm_num; linarith
    · rw [div_le_iff₀ hden]; norm_num; linarith
  refine ⟨?_, hps184, ?_⟩
  · simpa using ellBF_inv_nat (k := 1000) (by decide)
  · have hle184 : ellStar (1 / 1000) ≤ 184 := hps184 ▸ ellStar_le_ellPS (by norm_num)
    have hgt183 : 183 < ellStar (1 / 1000) := by
      by_contra hle183
      have hphi183_le : phi 183 ≤ (Real.exp 1)⁻¹ + 1 / 1000 := by
        have h1 := phi_ellStar_le (by norm_num : (0 : ℝ) < 1 / 1000)
        have hpos : (0 : ℝ) < (ellStar (1 / 1000) : ℝ) := by
          exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (one_le_ellStar (by norm_num))
        rcases eq_or_lt_of_le (show ellStar (1 / 1000) ≤ 183 by omega) with heq | hlt
        · have hcast : (ellStar (1 / 1000) : ℝ) = 183 := by exact_mod_cast heq
          rwa [hcast] at h1
        · have hanti := strictAntiOn_phi hpos (by norm_num : (0 : ℝ) < 183) (by exact_mod_cast hlt)
          linarith
      have hbound := abs_exp_one_mul_phi_sub_poly_le (x := (183 : ℝ)) (by norm_num)
      rw [abs_le] at hbound
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hmul : Real.exp 1 * phi 183 ≤ 1 + Real.exp 1 / 1000 := by
        have h := mul_le_mul_of_nonneg_left hphi183_le (le_of_lt he_pos)
        rw [mul_add, mul_inv_cancel₀ (ne_of_gt he_pos)] at h
        linarith
      norm_num at hbound
      linarith
    omega

/-- Table 1, row 5 ($\varepsilon = 10^{-4}$, `main.tex:531`):
$\ell_{\mathrm{BF}} = 10001$, $\ell_{\mathrm{PS}} = 1840$, $\ell_\star = 1839$. -/
theorem table1_eps_one_ten_thousandth :
    ellBF (1 / 10000) = 10001 ∧ ellPS (1 / 10000) = 1840 ∧ ellStar (1 / 10000) = 1839 := by
  have he_lo := Real.exp_one_gt_d9
  have he_hi := Real.exp_one_lt_d9
  have hden : (0 : ℝ) < 2 * Real.exp 1 * (1 / 10000) := by positivity
  have hps1840 : ellPS (1 / 10000) = 1840 := by
    apply ellPS_eq_of_bounds
    · rw [lt_div_iff₀ hden]; norm_num; linarith
    · rw [div_le_iff₀ hden]; norm_num; linarith
  refine ⟨?_, hps1840, ?_⟩
  · simpa using ellBF_inv_nat (k := 10000) (by decide)
  · have hge1839 : 1839 ≤ ellStar (1 / 10000) := by
      have h := ellPS_sub_one_le_ellStar (by norm_num : (0 : ℝ) < 1 / 10000)
      omega
    have hle1839 : ellStar (1 / 10000) ≤ 1839 := by
      apply (sharp_certificate (ℓ := 1839) (by decide) (by norm_num : (0 : ℝ) < 1 / 10000) ?_).2
      have hη_le : sharpExpArg 1839 ≤ 0.00027179 := by
        rw [sharpExpArg_eq]; norm_num
      have hη_nonneg : 0 ≤ sharpExpArg 1839 := (sharpExpArg_bounds (by norm_num)).1
      have hexp := (exp_cubic_bounds hη_nonneg (by linarith)).2
      have hpoly :
          1 + sharpExpArg 1839 + sharpExpArg 1839 ^ 2 / 2 + sharpExpArg 1839 ^ 3 / 6 +
            sharpExpArg 1839 ^ 4 / 8 ≤ 1.000271828 := by
        have hsq : sharpExpArg 1839 ^ 2 ≤ 0.00027179 ^ 2 :=
          pow_le_pow_left₀ hη_nonneg hη_le 2
        have hcu : sharpExpArg 1839 ^ 3 ≤ 0.00027179 ^ 3 :=
          pow_le_pow_left₀ hη_nonneg hη_le 3
        have hqu : sharpExpArg 1839 ^ 4 ≤ 0.00027179 ^ 4 :=
          pow_le_pow_left₀ hη_nonneg hη_le 4
        linarith
      linarith
    omega

end Papers.arxiv_2604_27362
