module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Ioffredi, Stefano Marmi, Matteo
   Tanzi, "Chaos and Synchronization in Financial Leverages Dynamics: Modeling Systemic Risk
   with Coupled Unimodal Maps", arXiv:2601.01505 (v2), https://arxiv.org/abs/2601.01505.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.Schwarzian
public import Papers.arxiv_2601_01505.Model

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unimodality, Negative Schwarzian Derivative, and Homogeneous Synchronization

This module formalizes the unimodal geometry, unique interior fixed point, and negative Schwarzian
derivative of the single-bank leverage map (Section 2 and Section 3.3.1) and the asymptotic
synchronization theorem in the homogeneous-memory regime (Section 3.2)
of Ioffredi, Marmi, and Tanzi (`arXiv:2601.01505v2`):

1. **Unimodality, fixed point, boundary limits, and negative Schwarzian derivative of `singleMap`
   (Section 2, `main.tex`, lines 188, 193, 224; Section 3.3.1, `main.tex`, line 547)**:
   `singleMap_pos` establishes positivity on $(0, 1 + \gamma)$; `singleMapPeak` defines the
   unique interior critical point
   $x_* = (1 + \gamma) / (1 + ((1 - \omega)\alpha^2\gamma^2\Sigma_\varepsilon / \omega)^{1/3})
   \in (0, 1 + \gamma)$; `singleMap_strictMonoOn_left` and `singleMap_strictAntiOn_right` prove
   that `singleMap p ω` is strictly increasing on $(0, x_*]$ and strictly decreasing on
   $[x_*, 1 + \gamma)$; `tendsto_singleMap_nhdsGT_zero` and `tendsto_singleMap_nhdsLT_one_add_gamma`
   prove $\lim_{x \to 0^+} T(x) = \lim_{x \to (1 + \gamma)^-} T(x) = 0$;
   `singleMapFixedPt`, `singleMapFixedPt_mem_Ioo`, `singleMap_fixedPt_eq`, and
   `singleMap_eq_self_iff` identify the unique interior fixed point
   $x_{\mathrm{fix}} = (1 + \gamma) / (1 + \alpha\gamma\sqrt{\Sigma_\varepsilon}) \in
   (0, 1 + \gamma)$ for $\omega < 1$; `stdParams_nonconjugate_witness` shows
   `singleMap stdParams 1` is not conjugate on $(0, 1 + \gamma)$ to `singleMap stdParams (1 / 2)`;
   `stdParams_outside_Icc_at_zero_and_small_omega` witnesses escape from $[1, 1 + \gamma]$ at
   $\omega = 0$ and $\omega = 1/10$ (illustrating line 224); and
   `singleMap_hasNegSchwarzianOn` proves analytically for all parameters
   $\alpha, \gamma, \Sigma_\varepsilon > 0$ and $\omega \in (0, 1)$ that $T$ has strictly negative
   Schwarzian derivative $S(T)(x) < 0$ on $(0, 1 + \gamma)$.
2. **Projective contraction and homogeneous synchronization (`\label{Sec:EqMemories}`,
   `main.tex`, lines 463–472)**:
   `projectiveDist` defines $V(x, y) = |x - y| / (x + y)$. `projectiveDist_step_le` and
   `projectiveDist_step_strict_lt` establish the exact algebraic contraction identity
   $V(x', y') \le \frac{\omega}{\omega + B \min(x, y)^2} V(x, y)$, proving strict decrease along
   non-synchronized orbits when $\omega \in (0, 1)$. `homogeneous_synchronization_twoBank` and
   `homogeneous_synchronization_multiBank` prove asymptotic synchronization
   $\lim_{n \to \infty} |\lambda_{i,n} - \lambda_{j,n}| = 0$ for all $\omega \in [0, 1)$ and
   all initial conditions in the viability domain $\mathcal{V}$, while
   `not_homogeneous_synchronization_at_one` records the boundary case $\omega = 1$.

## Main declarations

- `singleMapPeak`, `singleMap_pos`, `singleMapPeak_mem_Ioo`, `singleMap_strictMonoOn_left`,
  `singleMap_strictAntiOn_right`: unimodality of the single-bank map.
- `tendsto_singleMap_nhdsGT_zero`, `tendsto_singleMap_nhdsLT_one_add_gamma`: endpoint limits
  at $0^+$ and $(1 + \gamma)^-$.
- `singleMapFixedPt`, `singleMapFixedPt_def`, `singleMapFixedPt_mem_Ioo`, `singleMap_fixedPt_eq`,
  `singleMap_eq_self_iff`, `stdParams_nonconjugate_witness`,
  `stdParams_outside_Icc_at_zero_and_small_omega`: unique interior fixed point and boundary
  behavior at $\omega = 0, 1/10, 1$.
- `singleMap_hasNegSchwarzianOn`: strictly negative Schwarzian derivative on $(0, 1 + \gamma)$.
- `projectiveDist`, `projectiveDist_step_le`, `projectiveDist_step_strict_lt`: projective ratio
  Lyapunov contraction.
- `homogeneous_synchronization_twoBank`, `homogeneous_synchronization_multiBank`,
  `not_homogeneous_synchronization_at_one`: Theorem 1 (Synchronization in the Homogeneous Case)
  and its $N$-bank generalization.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.01505v2`), Section 2
(lines 188, 193, 224), Section 3.2 (`\label{Sec:EqMemories}`, lines 463–472), and
Section 3.3.1 (`\label{Sec:Skew}`, line 547).

## Formalization notes

- None. Note that the synchronization theorem requires $\omega \in [0, 1)$ (when $\omega = 1$,
  banks place zero weight on current risk observations and $T_i(\lambda) = \lambda_i$ is the
  identity, so distinct initial leverages remain separated, as also witnessed on $(0, 1 + \gamma)$
  by `stdParams_nonconjugate_witness`).
-/

namespace Papers.arxiv_2601_01505

open Filter Topology

@[expose] public section

/-! ### Section 2: Unimodality of `singleMap` on $(0, 1 + \gamma)$ -/

/-- For $\omega \in [0, 1]$, `singleMap p ω x` is strictly positive for all
$x \in (0, 1 + \gamma)$. -/
lemma singleMap_pos (p : ModelParams) {ω x : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hx0 : 0 < x) (hxγ : x < 1 + p.γ) :
    0 < singleMap p ω x := by
  rw [singleMap_def]
  refine Real.rpow_pos_of_pos ?_ _
  have h1 : 0 ≤ ω / x ^ 2 := div_nonneg hω0 (sq_nonneg x)
  have h2 : 0 ≤ (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - x) ^ 2 := by
    positivity [sub_nonneg.mpr hω1, p.hα, p.hγ, p.hSigma, sub_pos.mpr hxγ]
  by_cases hω_eq : ω = 1
  · subst hω_eq
    have : 0 < 1 / x ^ 2 := one_div_pos.mpr (sq_pos_of_pos hx0)
    linarith
  · have hω_lt : ω < 1 := lt_of_le_of_ne hω1 hω_eq
    have h2_pos : 0 < (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - x) ^ 2 := by
      positivity [sub_pos.mpr hω_lt, p.hα, p.hγ, p.hSigma, sub_pos.mpr hxγ]
    linarith

/-- Unique interior critical point (peak) of `singleMap p ω` for $\omega \in (0, 1)$:
$$x_* = \frac{1 + \gamma}{1 + \left(\frac{(1 - \omega)\alpha^2\gamma^2\Sigma_\varepsilon}
{\omega}\right)^{1/3}} \in (0, 1 + \gamma).$$ -/
noncomputable def singleMapPeak (p : ModelParams) (ω : ℝ) : ℝ :=
  (1 + p.γ) / (1 + (((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps) / ω) ^ (1 / 3 : ℝ))

/-- Definitional unfolding for `singleMapPeak`. -/
lemma singleMapPeak_def (p : ModelParams) (ω : ℝ) :
    singleMapPeak p ω =
      (1 + p.γ) / (1 + (((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps) / ω) ^ (1 / 3 : ℝ)) :=
  rfl

/-- For $\omega \in (0, 1)$, `singleMapPeak p ω` lies strictly inside $(0, 1 + \gamma)$. -/
lemma singleMapPeak_mem_Ioo (p : ModelParams) {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) :
    singleMapPeak p ω ∈ Set.Ioo 0 (1 + p.γ) := by
  have hγ1 : 0 < 1 + p.γ := by linarith [p.hγ]
  have hratio_pos : 0 < ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps) / ω := by
    positivity [sub_pos.mpr hω1, p.hα, p.hγ, p.hSigma, hω0]
  have hr_pos : 0 < (((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps) / ω) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos hratio_pos _
  refine ⟨div_pos hγ1 (by linarith), ?_⟩
  rw [singleMapPeak_def, div_lt_iff₀ (by linarith)]
  nlinarith

private noncomputable def singleMapDenom (p : ModelParams) (ω x : ℝ) : ℝ :=
  ω / x ^ 2 + (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - x) ^ 2

private lemma hasDerivAt_singleMapDenom (p : ModelParams) {ω x : ℝ} (hx0 : x ≠ 0)
    (hxγ : 1 + p.γ - x ≠ 0) :
    HasDerivAt (singleMapDenom p ω)
      (-2 * ω / x ^ 3 +
        2 * ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps) / (1 + p.γ - x) ^ 3) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ω / t ^ 2) (-2 * ω / x ^ 3) x := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    have hinv := hp.inv (pow_ne_zero 2 hx0)
    convert hinv.const_mul ω using 1
    · ext t; simp [div_eq_mul_inv]
    · norm_num; field_simp [hx0]
  have h2 : HasDerivAt
      (fun t : ℝ ↦ ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps) / (1 + p.γ - t) ^ 2)
      (2 * ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps) / (1 + p.γ - x) ^ 3) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 + p.γ - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 + p.γ)
    have hp : HasDerivAt (fun t : ℝ ↦ (1 + p.γ - t) ^ 2)
        ((2 : ℕ) * (1 + p.γ - x) ^ (2 - 1) * (-1)) x :=
      hsub.pow 2
    have hinv := hp.inv (pow_ne_zero 2 hxγ)
    convert hinv.const_mul ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps) using 1
    · ext t; simp [div_eq_mul_inv]
    · norm_num; field_simp [hxγ]
  convert h1.add h2 using 1
  ext t
  rfl

private lemma singleMapDenom_deriv_neg_of_lt_peak (p : ModelParams) {ω x : ℝ}
    (hω0 : 0 < ω) (hω1 : ω < 1) (hx0 : 0 < x) (hx_lt : x < singleMapPeak p ω) :
    -2 * ω / x ^ 3 +
      2 * ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps) / (1 + p.γ - x) ^ 3 < 0 := by
  set C : ℝ := (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps
  have hC_pos : 0 < C := by
    dsimp [C]; positivity [sub_pos.mpr hω1, p.hα, p.hγ, p.hSigma]
  set r : ℝ := (C / ω) ^ (1 / 3 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hC_pos hω0) _
  have hr_cube : r ^ 3 = C / ω := by
    dsimp [r]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (div_pos hC_pos hω0).le]
    norm_num
  have hpeak_eq : singleMapPeak p ω = (1 + p.γ) / (1 + r) := rfl
  rw [hpeak_eq, lt_div_iff₀ (by linarith)] at hx_lt
  have hquot : r < (1 + p.γ - x) / x := by
    rw [lt_div_iff₀ hx0]
    linarith
  have hdenom_pos : 0 < 1 + p.γ - x := by
    have : 0 < r * x := mul_pos hr_pos hx0
    linarith
  have hcube_lt : C / ω < ((1 + p.γ - x) / x) ^ 3 := by
    rw [← hr_cube]
    exact pow_lt_pow_left₀ hquot hr_pos.le (by decide)
  rw [div_pow, div_lt_div_iff₀ hω0 (pow_pos hx0 3)] at hcube_lt
  have hcross : C / (1 + p.γ - x) ^ 3 < ω / x ^ 3 := by
    rw [div_lt_div_iff₀ (pow_pos hdenom_pos 3) (pow_pos hx0 3)]
    linarith
  have h2 : 2 * C / (1 + p.γ - x) ^ 3 < 2 * ω / x ^ 3 := by
    calc
      2 * C / (1 + p.γ - x) ^ 3 = 2 * (C / (1 + p.γ - x) ^ 3) := by ring
      _ < 2 * (ω / x ^ 3) := mul_lt_mul_of_pos_left hcross zero_lt_two
      _ = 2 * ω / x ^ 3 := by ring
  have hneg : -2 * ω / x ^ 3 = -(2 * ω / x ^ 3) := by ring
  linarith

private lemma singleMapDenom_deriv_pos_of_gt_peak (p : ModelParams) {ω x : ℝ}
    (hω0 : 0 < ω) (hω1 : ω < 1) (hx_gt : singleMapPeak p ω < x) (hxγ : x < 1 + p.γ) :
    0 < -2 * ω / x ^ 3 +
      2 * ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps) / (1 + p.γ - x) ^ 3 := by
  set C : ℝ := (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps
  have hC_pos : 0 < C := by
    dsimp [C]; positivity [sub_pos.mpr hω1, p.hα, p.hγ, p.hSigma]
  set r : ℝ := (C / ω) ^ (1 / 3 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hC_pos hω0) _
  have hr_cube : r ^ 3 = C / ω := by
    dsimp [r]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (div_pos hC_pos hω0).le]
    norm_num
  have hpeak_eq : singleMapPeak p ω = (1 + p.γ) / (1 + r) := rfl
  rw [hpeak_eq, div_lt_iff₀ (by linarith)] at hx_gt
  have hdenom_pos : 0 < 1 + p.γ - x := sub_pos.mpr hxγ
  have hx0 : 0 < x := lt_trans (singleMapPeak_mem_Ioo p hω0 hω1).1 (by
    rw [hpeak_eq, div_lt_iff₀ (by linarith)] at *; exact hx_gt)
  have hquot : (1 + p.γ - x) / x < r := by
    rw [div_lt_iff₀ hx0]
    linarith
  have hcube_lt : ((1 + p.γ - x) / x) ^ 3 < C / ω := by
    rw [← hr_cube]
    exact pow_lt_pow_left₀ hquot (div_nonneg hdenom_pos.le hx0.le) (by decide)
  rw [div_pow, div_lt_div_iff₀ (pow_pos hx0 3) hω0] at hcube_lt
  have hcross : ω / x ^ 3 < C / (1 + p.γ - x) ^ 3 := by
    rw [div_lt_div_iff₀ (pow_pos hx0 3) (pow_pos hdenom_pos 3)]
    linarith
  have h2 : 2 * ω / x ^ 3 < 2 * C / (1 + p.γ - x) ^ 3 := by
    calc
      2 * ω / x ^ 3 = 2 * (ω / x ^ 3) := by ring
      _ < 2 * (C / (1 + p.γ - x) ^ 3) := mul_lt_mul_of_pos_left hcross zero_lt_two
      _ = 2 * C / (1 + p.γ - x) ^ 3 := by ring
  have hneg : -2 * ω / x ^ 3 = -(2 * ω / x ^ 3) := by ring
  linarith

/-- Unimodality (left increasing branch, `main.tex`, lines 188, 193): for $\omega \in (0, 1)$,
`singleMap p ω` is strictly increasing on $(0, x_*]$. -/
theorem singleMap_strictMonoOn_left (p : ModelParams) {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) :
    StrictMonoOn (singleMap p ω) (Set.Ioc 0 (singleMapPeak p ω)) := by
  have hpeak := singleMapPeak_mem_Ioo p hω0 hω1
  have hanti : StrictAntiOn (singleMapDenom p ω) (Set.Ioc 0 (singleMapPeak p ω)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (singleMapPeak p ω)) ?_ ?_
    · intro x hx
      have hx0 : x ≠ 0 := hx.1.ne'
      have hxγ : 1 + p.γ - x ≠ 0 := by linarith [hx.2, hpeak.2]
      exact (hasDerivAt_singleMapDenom p hx0 hxγ).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hx0 : x ≠ 0 := hx.1.ne'
      have hxγ : 1 + p.γ - x ≠ 0 := by linarith [hx.2, hpeak.2]
      rw [(hasDerivAt_singleMapDenom p hx0 hxγ).deriv]
      exact singleMapDenom_deriv_neg_of_lt_peak p hω0 hω1 hx.1 hx.2
  intro x hx y hy hxy
  have hD_pos : 0 < singleMapDenom p ω y := by
    dsimp [singleMapDenom]
    have h1 : 0 < ω / y ^ 2 := div_pos hω0 (sq_pos_of_pos hy.1)
    have h2 : 0 ≤ (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - y) ^ 2 := by
      positivity [sub_nonneg.mpr hω1.le, p.hα, p.hγ, p.hSigma]
    linarith
  have hlt := hanti hx hy hxy
  simpa [singleMap_def, singleMapDenom] using
    Real.rpow_lt_rpow_of_neg hD_pos hlt (by norm_num : -(1 / 2 : ℝ) < 0)

/-- Unimodality (right decreasing branch, `main.tex`, lines 188, 193): for $\omega \in (0, 1)$,
`singleMap p ω` is strictly decreasing on $[x_*, 1 + \gamma)$. -/
theorem singleMap_strictAntiOn_right (p : ModelParams) {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) :
    StrictAntiOn (singleMap p ω) (Set.Ico (singleMapPeak p ω) (1 + p.γ)) := by
  have hpeak := singleMapPeak_mem_Ioo p hω0 hω1
  have hmono : StrictMonoOn (singleMapDenom p ω) (Set.Ico (singleMapPeak p ω) (1 + p.γ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico (singleMapPeak p ω) (1 + p.γ)) ?_ ?_
    · intro x hx
      have hx0 : x ≠ 0 := (lt_of_lt_of_le hpeak.1 hx.1).ne'
      have hxγ : 1 + p.γ - x ≠ 0 := (sub_pos.mpr hx.2).ne'
      exact (hasDerivAt_singleMapDenom p hx0 hxγ).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have hx0 : x ≠ 0 := (lt_trans hpeak.1 hx.1).ne'
      have hxγ : 1 + p.γ - x ≠ 0 := (sub_pos.mpr hx.2).ne'
      rw [(hasDerivAt_singleMapDenom p hx0 hxγ).deriv]
      exact singleMapDenom_deriv_pos_of_gt_peak p hω0 hω1 hx.1 hx.2
  intro x hx y hy hxy
  have hD_pos : 0 < singleMapDenom p ω x := by
    dsimp [singleMapDenom]
    have hx_pos : 0 < x := lt_of_lt_of_le hpeak.1 hx.1
    have h1 : 0 < ω / x ^ 2 := div_pos hω0 (sq_pos_of_pos hx_pos)
    have h2 : 0 ≤ (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - x) ^ 2 := by
      positivity [sub_nonneg.mpr hω1.le, p.hα, p.hγ, p.hSigma]
    linarith
  have hlt := hmono hx hy hxy
  simpa [singleMap_def, singleMapDenom] using
    Real.rpow_lt_rpow_of_neg hD_pos hlt (by norm_num : -(1 / 2 : ℝ) < 0)

private lemma rpow_neg_half_div_sq {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    (c / t ^ 2) ^ (-(1 / 2 : ℝ)) = t / Real.sqrt c := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  rw [Real.div_rpow hc.le ht2.le, Real.sqrt_eq_rpow, Real.rpow_neg hc.le,
    ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
  norm_num
  rw [Real.rpow_neg_one, div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]

/-- Right-hand boundary limit at $0$ (`main.tex`, lines 188, 193): for $\omega \in (0, 1)$,
$\lim_{x \to 0^+} T(x) = 0$. -/
theorem tendsto_singleMap_nhdsGT_zero (p : ModelParams) {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) :
    Tendsto (singleMap p ω) (𝓝[>] 0) (𝓝 0) := by
  have hγ1 : 0 < 1 + p.γ := by linarith [p.hγ]
  have hmem : Set.Ioo 0 (1 + p.γ) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hγ1
  have hlim : Tendsto (fun x : ℝ ↦ x / Real.sqrt ω) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x / Real.sqrt ω) (𝓝 0) (𝓝 (0 / Real.sqrt ω)) :=
      (continuous_id.div_const (Real.sqrt ω)).continuousAt
    rw [zero_div] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hmem] with x hx
    exact (singleMap_pos p hω0.le hω1.le hx.1 hx.2).le
  · filter_upwards [hmem] with x hx
    have hbase : 0 < ω / x ^ 2 := div_pos hω0 (sq_pos_of_pos hx.1)
    have hle : ω / x ^ 2 ≤ singleMapDenom p ω x := by
      dsimp [singleMapDenom]
      have h2 : 0 ≤ (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - x) ^ 2 := by
        positivity [sub_pos.mpr hω1, p.hα, p.hγ, p.hSigma, sub_pos.mpr hx.2]
      linarith
    calc
      singleMap p ω x = (singleMapDenom p ω x) ^ (-(1 / 2 : ℝ)) := rfl
      _ ≤ (ω / x ^ 2) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hbase hle (by norm_num)
      _ = x / Real.sqrt ω := rpow_neg_half_div_sq hω0 hx.1

/-- Left-hand boundary limit at $1 + \gamma$ (`main.tex`, lines 188, 193): for $\omega \in (0, 1)$,
$\lim_{x \to (1 + \gamma)^-} T(x) = 0$. -/
theorem tendsto_singleMap_nhdsLT_one_add_gamma (p : ModelParams) {ω : ℝ} (hω0 : 0 < ω)
    (hω1 : ω < 1) :
    Tendsto (singleMap p ω) (𝓝[<] (1 + p.γ)) (𝓝 0) := by
  have hγ1 : 0 < 1 + p.γ := by linarith [p.hγ]
  have hmem : Set.Ioo 0 (1 + p.γ) ∈ 𝓝[<] (1 + p.γ) := Ioo_mem_nhdsLT hγ1
  set b : ℝ := (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps
  have hb : 0 < b := by dsimp [b]; positivity [sub_pos.mpr hω1, p.hα, p.hγ, p.hSigma]
  have hlim : Tendsto (fun x : ℝ ↦ (1 + p.γ - x) / Real.sqrt b) (𝓝[<] (1 + p.γ)) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ (1 + p.γ - x) / Real.sqrt b) (𝓝 (1 + p.γ))
        (𝓝 ((1 + p.γ - (1 + p.γ)) / Real.sqrt b)) :=
      ((continuous_const.sub continuous_id).div_const (Real.sqrt b)).continuousAt
    rw [sub_self, zero_div] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hmem] with x hx
    exact (singleMap_pos p hω0.le hω1.le hx.1 hx.2).le
  · filter_upwards [hmem] with x hx
    have hy : 0 < 1 + p.γ - x := sub_pos.mpr hx.2
    have hbase : 0 < b / (1 + p.γ - x) ^ 2 := div_pos hb (sq_pos_of_pos hy)
    have hle : b / (1 + p.γ - x) ^ 2 ≤ singleMapDenom p ω x := by
      dsimp [singleMapDenom, b]
      have h1 : 0 ≤ ω / x ^ 2 := div_nonneg hω0.le (sq_nonneg x)
      linarith
    calc
      singleMap p ω x = (singleMapDenom p ω x) ^ (-(1 / 2 : ℝ)) := rfl
      _ ≤ (b / (1 + p.γ - x) ^ 2) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hbase hle (by norm_num)
      _ = (1 + p.γ - x) / Real.sqrt b := rpow_neg_half_div_sq hb hy

private lemma deriv_rpow_neg_half {u : ℝ} (hu : 0 < u) :
    deriv (fun z : ℝ ↦ z ^ (-(1 / 2 : ℝ))) u = -(1 / 2 : ℝ) * u ^ (-(3 / 2 : ℝ)) := by
  rw [(Real.hasDerivAt_rpow_const (Or.inl hu.ne')).deriv]
  norm_num

private lemma schwarzian_rpow_neg_half {u : ℝ} (hu : 0 < u) :
    Dynamics.schwarzian (fun z : ℝ ↦ z ^ (-(1 / 2 : ℝ))) u = 3 / (8 * u ^ 2) := by
  let φ : ℝ → ℝ := fun z ↦ z ^ (-(1 / 2 : ℝ))
  have hopen : ∀ᶠ t in 𝓝 u, 0 < t := Ioi_mem_nhds hu
  have hd1 : deriv φ =ᶠ[𝓝 u] fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) :=
    hopen.mono fun t ht ↦ deriv_rpow_neg_half ht
  have hd2 : deriv (deriv φ) =ᶠ[𝓝 u] fun t : ℝ ↦ (3 / 4 : ℝ) * t ^ (-(5 / 2 : ℝ)) := by
    refine hd1.deriv.trans (hopen.mono fun t ht ↦ ?_)
    rw [((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul (-(1 / 2 : ℝ))).deriv]
    norm_num
    ring
  have hd3 : deriv (deriv (deriv φ)) u = -(15 / 8 : ℝ) * u ^ (-(7 / 2 : ℝ)) := by
    rw [hd2.deriv_eq,
      ((Real.hasDerivAt_rpow_const (Or.inl hu.ne')).const_mul (3 / 4 : ℝ)).deriv]
    norm_num
    ring
  have h2 : iteratedDeriv 2 φ u = (3 / 4 : ℝ) * u ^ (-(5 / 2 : ℝ)) := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    exact hd2.eq_of_nhds
  have h3 : iteratedDeriv 3 φ u = -(15 / 8 : ℝ) * u ^ (-(7 / 2 : ℝ)) := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    exact hd3
  have hr5 : u ^ (-(5 / 2 : ℝ)) = u ^ (-(3 / 2 : ℝ)) * u⁻¹ := by
    rw [← Real.rpow_neg_one u, ← Real.rpow_add hu]
    norm_num
  have hr7 : u ^ (-(7 / 2 : ℝ)) = u ^ (-(3 / 2 : ℝ)) * (u ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_neg hu.le, ← Real.rpow_add hu]
    norm_num
  set r : ℝ := u ^ (-(3 / 2 : ℝ))
  have hr : r ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
  have hu_ne : u ≠ 0 := hu.ne'
  change Dynamics.schwarzian φ u = 3 / (8 * u ^ 2)
  rw [Dynamics.schwarzian_def, hd1.eq_of_nhds, h2, h3, hr5, hr7]
  field_simp [hr, hu_ne]
  ring

private lemma hasDerivAt_const_div_pow (c : ℝ) (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun z : ℝ ↦ c / z ^ n) (-(n : ℝ) * c / t ^ (n + 1)) t := by
  have hp : HasDerivAt (fun z : ℝ ↦ z ^ n) ((n : ℝ) * t ^ (n - 1)) t := by
    simpa using hasDerivAt_pow n t
  have hinv := (hp.inv (pow_ne_zero n ht)).const_mul c
  convert hinv using 1
  · ext z; simp [div_eq_mul_inv]
  · cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [ht]

private lemma hasDerivAt_const_div_sub_pow (c s : ℝ) (n : ℕ) {t : ℝ} (hst : s - t ≠ 0) :
    HasDerivAt (fun z : ℝ ↦ c / (s - z) ^ n) ((n : ℝ) * c / (s - t) ^ (n + 1)) t := by
  have hsub : HasDerivAt (fun z : ℝ ↦ s - z) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub s
  have hp : HasDerivAt (fun z : ℝ ↦ (s - z) ^ n) ((n : ℝ) * (s - t) ^ (n - 1) * (-1)) t := by
    simpa using HasDerivAt.fun_pow hsub n
  have hinv := (hp.inv (pow_ne_zero n hst)).const_mul c
  convert hinv using 1
  · ext z; simp [div_eq_mul_inv]
  · cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hst]

private lemma contDiffAt_singleMapDenom (p : ModelParams) {ω x : ℝ} (hx0 : x ≠ 0)
    (hxγ : 1 + p.γ - x ≠ 0) :
    ContDiffAt ℝ 3 (singleMapDenom p ω) x := by
  have h1 : ContDiffAt ℝ 3 (fun t : ℝ ↦ ω / t ^ 2) x :=
    contDiffAt_const.div (contDiffAt_id.pow 2) (pow_ne_zero 2 hx0)
  have h2 : ContDiffAt ℝ 3
      (fun t : ℝ ↦ ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps) / (1 + p.γ - t) ^ 2) x :=
    contDiffAt_const.div ((contDiffAt_const.sub contDiffAt_id).pow 2) (pow_ne_zero 2 hxγ)
  exact h1.add h2

private lemma iteratedDeriv2_singleMapDenom (p : ModelParams) {ω x : ℝ} (hx0 : x ≠ 0)
    (hxγ : 1 + p.γ - x ≠ 0) :
    iteratedDeriv 2 (singleMapDenom p ω) x =
      6 * ω / x ^ 4 +
        6 * ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps) / (1 + p.γ - x) ^ 4 := by
  have hopen : ∀ᶠ t in 𝓝 x, t ≠ 0 ∧ 1 + p.γ - t ≠ 0 :=
    (continuousAt_id.eventually_ne hx0).and
      ((continuousAt_const.sub continuousAt_id).eventually_ne hxγ)
  have hd1 : deriv (singleMapDenom p ω) =ᶠ[𝓝 x]
      fun t : ℝ ↦
        -2 * ω / t ^ 3 +
          2 * ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps) / (1 + p.γ - t) ^ 3 :=
    hopen.mono fun t ht ↦ (hasDerivAt_singleMapDenom p ht.1 ht.2).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq]
  have h1 := hasDerivAt_const_div_pow (-2 * ω) 3 hx0
  have h2 := hasDerivAt_const_div_sub_pow
    (2 * ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps)) (1 + p.γ) 3 hxγ
  rw [(h1.fun_add h2).deriv]
  norm_num
  ring

private lemma iteratedDeriv3_singleMapDenom (p : ModelParams) {ω x : ℝ} (hx0 : x ≠ 0)
    (hxγ : 1 + p.γ - x ≠ 0) :
    iteratedDeriv 3 (singleMapDenom p ω) x =
      -24 * ω / x ^ 5 +
        24 * ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps) / (1 + p.γ - x) ^ 5 := by
  have hopen : ∀ᶠ t in 𝓝 x, t ≠ 0 ∧ 1 + p.γ - t ≠ 0 :=
    (continuousAt_id.eventually_ne hx0).and
      ((continuousAt_const.sub continuousAt_id).eventually_ne hxγ)
  have hd1 : deriv (singleMapDenom p ω) =ᶠ[𝓝 x]
      fun t : ℝ ↦
        -2 * ω / t ^ 3 +
          2 * ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps) / (1 + p.γ - t) ^ 3 :=
    hopen.mono fun t ht ↦ (hasDerivAt_singleMapDenom p ht.1 ht.2).deriv
  have hd2 : deriv (deriv (singleMapDenom p ω)) =ᶠ[𝓝 x]
      fun t : ℝ ↦
        6 * ω / t ^ 4 +
          6 * ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps) / (1 + p.γ - t) ^ 4 := by
    refine hd1.deriv.trans (hopen.mono fun t ht ↦ ?_)
    have h1 := hasDerivAt_const_div_pow (-2 * ω) 3 ht.1
    have h2 := hasDerivAt_const_div_sub_pow
      (2 * ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps)) (1 + p.γ) 3 ht.2
    dsimp only
    rw [(h1.fun_add h2).deriv]
    norm_num
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv_eq]
  have h1 := hasDerivAt_const_div_pow (6 * ω) 4 hx0
  have h2 := hasDerivAt_const_div_sub_pow
    (6 * ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps)) (1 + p.γ) 4 hxγ
  rw [(h1.fun_add h2).deriv]
  norm_num
  ring

/-- Negative Schwarzian derivative (`main.tex`, line 547): for all parameters
$\alpha, \gamma, \Sigma_\varepsilon > 0$ and $\omega \in (0, 1)$, `singleMap p ω` has strictly
negative Schwarzian derivative $S(T)(x) < 0$ on $(0, 1 + \gamma)$. -/
theorem singleMap_hasNegSchwarzianOn (p : ModelParams) {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) :
    Dynamics.HasNegSchwarzianOn (singleMap p ω) (Set.Ioo 0 (1 + p.γ)) := by
  let φ : ℝ → ℝ := fun u ↦ u ^ (-(1 / 2 : ℝ))
  have hcomp_eq : singleMap p ω = φ ∘ singleMapDenom p ω := rfl
  refine ⟨fun x hx ↦ ?_, fun x hx hderiv ↦ ?_⟩
  · have hx0 : 0 < x := hx.1
    have hy : 0 < 1 + p.γ - x := sub_pos.mpr hx.2
    have hD_pos : 0 < singleMapDenom p ω x := by
      dsimp [singleMapDenom]
      positivity [sub_pos.mpr hω1, p.hα, p.hγ, p.hSigma]
    rw [hcomp_eq]
    exact (Real.contDiffAt_rpow_const_of_ne hD_pos.ne').comp x
      (contDiffAt_singleMapDenom p hx0.ne' hy.ne')
  · set a : ℝ := ω
    set b : ℝ := (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps
    set y : ℝ := 1 + p.γ - x
    have hx0 : 0 < x := hx.1
    have hy : 0 < y := sub_pos.mpr hx.2
    have ha : 0 < a := hω0
    have hb : 0 < b := by dsimp [b]; positivity [sub_pos.mpr hω1, p.hα, p.hγ, p.hSigma]
    set u : ℝ := singleMapDenom p ω x
    have hu_eq : u = a / x ^ 2 + b / y ^ 2 := rfl
    have hu : 0 < u := by rw [hu_eq]; positivity
    have hD3 : ContDiffAt ℝ 3 (singleMapDenom p ω) x := contDiffAt_singleMapDenom p hx0.ne' hy.ne'
    have hφ3 : ContDiffAt ℝ 3 φ u := Real.contDiffAt_rpow_const_of_ne hu.ne'
    have hφ' : deriv φ u ≠ 0 := by
      rw [deriv_rpow_neg_half hu]
      exact mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos hu _).ne'
    have hderiv_comp : deriv (φ ∘ singleMapDenom p ω) x ≠ 0 := hcomp_eq ▸ hderiv
    rw [deriv_comp x (hφ3.differentiableAt (by norm_num))
      (hD3.differentiableAt (by norm_num))] at hderiv_comp
    have hD' : deriv (singleMapDenom p ω) x ≠ 0 := right_ne_zero_of_mul hderiv_comp
    rw [hcomp_eq, Dynamics.schwarzian_comp hD3 hφ3 hφ', schwarzian_rpow_neg_half hu,
      Dynamics.schwarzian_eq_common_denom (singleMapDenom p ω) x]
    have hcomb :
        3 / (8 * u ^ 2) * deriv (singleMapDenom p ω) x ^ 2 +
          (2 * iteratedDeriv 3 (singleMapDenom p ω) x * deriv (singleMapDenom p ω) x -
            3 * iteratedDeriv 2 (singleMapDenom p ω) x ^ 2) /
          (2 * deriv (singleMapDenom p ω) x ^ 2) =
        (3 * deriv (singleMapDenom p ω) x ^ 4 +
          4 * u ^ 2 * (2 * iteratedDeriv 3 (singleMapDenom p ω) x * deriv (singleMapDenom p ω) x -
            3 * iteratedDeriv 2 (singleMapDenom p ω) x ^ 2)) /
        (8 * u ^ 2 * deriv (singleMapDenom p ω) x ^ 2) := by
      field_simp [hu.ne', hD']
      ring
    rw [hcomb]
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    have hd1 : deriv (singleMapDenom p ω) x = -2 * a / x ^ 3 + 2 * b / y ^ 3 :=
      (hasDerivAt_singleMapDenom p hx0.ne' hy.ne').deriv
    have hd2 : iteratedDeriv 2 (singleMapDenom p ω) x = 6 * a / x ^ 4 + 6 * b / y ^ 4 :=
      iteratedDeriv2_singleMapDenom p hx0.ne' hy.ne'
    have hd3 : iteratedDeriv 3 (singleMapDenom p ω) x = -24 * a / x ^ 5 + 24 * b / y ^ 5 :=
      iteratedDeriv3_singleMapDenom p hx0.ne' hy.ne'
    rw [hu_eq, hd1, hd2, hd3]
    have hnum_id :
        3 * (-2 * a / x ^ 3 + 2 * b / y ^ 3) ^ 4 +
          4 * (a / x ^ 2 + b / y ^ 2) ^ 2 *
            (2 * (-24 * a / x ^ 5 + 24 * b / y ^ 5) * (-2 * a / x ^ 3 + 2 * b / y ^ 3) -
              3 * (6 * a / x ^ 4 + 6 * b / y ^ 4) ^ 2) =
        -(48 * a * b * x ^ 2 * y ^ 2 * (x + y) ^ 2 *
          (8 * a ^ 2 * x * y ^ 5 + 2 * a ^ 2 * y ^ 6 + a * b * x ^ 4 * y ^ 2 +
            14 * a * b * x ^ 3 * y ^ 3 + a * b * x ^ 2 * y ^ 4 + 2 * b ^ 2 * x ^ 6 +
            8 * b ^ 2 * x ^ 5 * y)) / (x ^ 12 * y ^ 12) := by
      field_simp [hx0.ne', hy.ne']
      ring
    rw [hnum_id]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)

/-- Unique interior fixed point of `singleMap p ω` for $\omega \in [0, 1)$
(`main.tex`, lines 188, 193):
$$x_{\mathrm{fix}} = \frac{1 + \gamma}{1 + \alpha\gamma\sqrt{\Sigma_\varepsilon}}
  \in (0, 1 + \gamma).$$ -/
noncomputable def singleMapFixedPt (p : ModelParams) : ℝ :=
  (1 + p.γ) / (1 + p.α * p.γ * Real.sqrt p.sigmaEps)

/-- Definitional unfolding for `singleMapFixedPt`. -/
lemma singleMapFixedPt_def (p : ModelParams) :
    singleMapFixedPt p = (1 + p.γ) / (1 + p.α * p.γ * Real.sqrt p.sigmaEps) :=
  rfl

/-- `singleMapFixedPt p` lies strictly inside $(0, 1 + \gamma)$. -/
lemma singleMapFixedPt_mem_Ioo (p : ModelParams) :
    singleMapFixedPt p ∈ Set.Ioo 0 (1 + p.γ) := by
  have hγ1 : 0 < 1 + p.γ := by linarith [p.hγ]
  have hsqrt : 0 < Real.sqrt p.sigmaEps := Real.sqrt_pos.mpr p.hSigma
  have hc : 0 < p.α * p.γ * Real.sqrt p.sigmaEps := by
    positivity [p.hα, p.hγ, hsqrt]
  refine ⟨div_pos hγ1 (by linarith), ?_⟩
  rw [singleMapFixedPt_def, div_lt_iff₀ (by linarith)]
  nlinarith

/-- For every $\omega \le 1$, `singleMapFixedPt p` is a fixed point of `singleMap p ω`. -/
theorem singleMap_fixedPt_eq (p : ModelParams) {ω : ℝ} (hω1 : ω ≤ 1) :
    singleMap p ω (singleMapFixedPt p) = singleMapFixedPt p := by
  set x : ℝ := singleMapFixedPt p
  have hx_mem := singleMapFixedPt_mem_Ioo p
  have hx0 : 0 < x := hx_mem.1
  rcases eq_or_lt_of_le hω1 with rfl | _
  · rw [singleMap_def]
    simp only [sub_self, zero_mul, zero_div, add_zero]
    simpa using rpow_neg_half_div_sq zero_lt_one hx0
  · have hsqrt : 0 < Real.sqrt p.sigmaEps := Real.sqrt_pos.mpr p.hSigma
    have hden_pos : 0 < 1 + p.α * p.γ * Real.sqrt p.sigmaEps := by
      positivity [p.hα, p.hγ, hsqrt]
    have hmul : x * (1 + p.α * p.γ * Real.sqrt p.sigmaEps) = 1 + p.γ :=
      div_mul_cancel₀ _ hden_pos.ne'
    have hsub : 1 + p.γ - x = p.α * p.γ * Real.sqrt p.sigmaEps * x := by linarith
    have hsub_sq : (1 + p.γ - x) ^ 2 = p.α ^ 2 * p.γ ^ 2 * p.sigmaEps * x ^ 2 := by
      calc
        (1 + p.γ - x) ^ 2 = (p.α * p.γ * Real.sqrt p.sigmaEps * x) ^ 2 := by rw [hsub]
        _ = p.α ^ 2 * p.γ ^ 2 * (Real.sqrt p.sigmaEps) ^ 2 * x ^ 2 := by ring
        _ = p.α ^ 2 * p.γ ^ 2 * p.sigmaEps * x ^ 2 := by rw [Real.sq_sqrt p.hSigma.le]
    have hterm2 : p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - x) ^ 2 = 1 / x ^ 2 := by
      rw [hsub_sq]
      have hα : p.α ≠ 0 := p.hα.ne'
      have hγ : p.γ ≠ 0 := p.hγ.ne'
      have hS : p.sigmaEps ≠ 0 := p.hSigma.ne'
      field_simp [hα, hγ, hS, hx0.ne']
    have hbase :
        ω / x ^ 2 + (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - x) ^ 2 =
          1 / x ^ 2 := by
      have hsplit : (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - x) ^ 2 =
          (1 - ω) * (p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - x) ^ 2) := by ring
      rw [hsplit, hterm2]
      ring
    rw [singleMap_def, hbase]
    simpa using rpow_neg_half_div_sq zero_lt_one hx0

/-- Uniqueness of the interior fixed point (`main.tex`, lines 188, 193): for $\omega < 1$ and
$x \in (0, 1 + \gamma)$, $T(x) = x$ if and only if $x = x_{\mathrm{fix}}$. -/
theorem singleMap_eq_self_iff (p : ModelParams) {ω : ℝ} (hω1 : ω < 1) {x : ℝ}
    (hx0 : 0 < x) (hxγ : x < 1 + p.γ) :
    singleMap p ω x = x ↔ x = singleMapFixedPt p := by
  constructor
  · intro hfix
    rw [singleMap_def] at hfix
    set D : ℝ := ω / x ^ 2 + (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - x) ^ 2
    have hD_pos : 0 < D := by
      by_contra! hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · rw [Real.rpow_def_of_neg hlt, show -(1 / 2 : ℝ) * Real.pi = -(Real.pi / 2) by ring,
          Real.cos_neg, Real.cos_pi_div_two, mul_zero] at hfix
        linarith
      · rw [heq, Real.zero_rpow (by norm_num)] at hfix
        linarith
    have hDeq : D = 1 / x ^ 2 := by
      calc
        D = D ^ (1 : ℝ) := (Real.rpow_one D).symm
        _ = D ^ (-(1 / 2 : ℝ) * (-2 : ℝ)) := by norm_num
        _ = (D ^ (-(1 / 2 : ℝ))) ^ (-2 : ℝ) := Real.rpow_mul hD_pos.le _ _
        _ = x ^ (-2 : ℝ) := by rw [hfix]
        _ = (x ^ (2 : ℕ))⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
            Real.rpow_natCast]
        _ = 1 / x ^ 2 := by rw [one_div]
    have h1w : 1 - ω ≠ 0 := sub_ne_zero.mpr hω1.ne'
    have hdiff :
        (1 - ω) * (p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - x) ^ 2 - 1 / x ^ 2) = 0 := by
      have hDeq' :
          ω / x ^ 2 + (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - x) ^ 2 =
            1 / x ^ 2 := hDeq
      linear_combination hDeq'
    have hquot : p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - x) ^ 2 = 1 / x ^ 2 := by
      rcases mul_eq_zero.mp hdiff with h0 | h0
      · exact absurd h0 h1w
      · linarith
    have hden_pos : 0 < 1 + p.γ - x := sub_pos.mpr hxγ
    have hsq : (p.α * p.γ * Real.sqrt p.sigmaEps * x) ^ 2 = (1 + p.γ - x) ^ 2 := by
      calc
        (p.α * p.γ * Real.sqrt p.sigmaEps * x) ^ 2
            = p.α ^ 2 * p.γ ^ 2 * (Real.sqrt p.sigmaEps) ^ 2 * x ^ 2 := by ring
        _ = (p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - x) ^ 2) *
              ((1 + p.γ - x) ^ 2 * x ^ 2) := by
            rw [Real.sq_sqrt p.hSigma.le]
            field_simp [hden_pos.ne']
        _ = (1 / x ^ 2) * ((1 + p.γ - x) ^ 2 * x ^ 2) := by rw [hquot]
        _ = (1 + p.γ - x) ^ 2 := by field_simp [hx0.ne']
    have hsqrt : 0 < Real.sqrt p.sigmaEps := Real.sqrt_pos.mpr p.hSigma
    have hlhs_pos : 0 < p.α * p.γ * Real.sqrt p.sigmaEps * x := by
      positivity [p.hα, p.hγ, hsqrt, hx0]
    have hlin : p.α * p.γ * Real.sqrt p.sigmaEps * x = 1 + p.γ - x := by
      have hprod :
          (p.α * p.γ * Real.sqrt p.sigmaEps * x - (1 + p.γ - x)) *
            (p.α * p.γ * Real.sqrt p.sigmaEps * x + (1 + p.γ - x)) = 0 := by
        linarith
      rcases mul_eq_zero.mp hprod with h0 | h0
      · linarith
      · linarith
    have hfac_pos : 0 < 1 + p.α * p.γ * Real.sqrt p.sigmaEps := by
      positivity [p.hα, p.hγ, hsqrt]
    rw [singleMapFixedPt_def]
    exact eq_div_of_mul_eq hfac_pos.ne' (by linarith)
  · rintro rfl
    exact singleMap_fixedPt_eq p hω1.le

/-- Non-conjugacy witness on $(0, 1 + \gamma)$: at `stdParams`, `singleMap stdParams 1` fixes
every point of $(0, 1 + \gamma)$ whereas `singleMap stdParams (1 / 2)` has a unique fixed point,
so no self-bijection of $(0, 1 + \gamma)$ conjugates one to the other. -/
theorem stdParams_nonconjugate_witness :
    ¬ ∃ e : ℝ ≃ ℝ,
      Set.MapsTo e (Set.Ioo 0 (1 + stdParams.γ)) (Set.Ioo 0 (1 + stdParams.γ)) ∧
      Set.MapsTo e.symm (Set.Ioo 0 (1 + stdParams.γ)) (Set.Ioo 0 (1 + stdParams.γ)) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) (1 + stdParams.γ),
        e (singleMap stdParams 1 x) = singleMap stdParams (1 / 2) (e x) := by
  rintro ⟨e, he, _, hconj⟩
  have h1mem : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 + stdParams.γ) := by
    exact ⟨by norm_num, by rw [stdParams_γ]; norm_num⟩
  have h2mem : (2 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 + stdParams.γ) := by
    exact ⟨by norm_num, by rw [stdParams_γ]; norm_num⟩
  have h_one : ∀ {y : ℝ}, 0 < y → singleMap stdParams 1 y = y := by
    intro y hy
    rw [singleMap_def]
    simp only [sub_self, zero_mul, zero_div, add_zero]
    simpa using rpow_neg_half_div_sq zero_lt_one hy
  have hfix1 : e 1 = singleMapFixedPt stdParams := by
    have he1 := he h1mem
    have hEq := hconj 1 h1mem
    rw [h_one (by norm_num)] at hEq
    exact (singleMap_eq_self_iff stdParams (by norm_num) he1.1 he1.2).mp hEq.symm
  have hfix2 : e 2 = singleMapFixedPt stdParams := by
    have he2 := he h2mem
    have hEq := hconj 2 h2mem
    rw [h_one (by norm_num)] at hEq
    exact (singleMap_eq_self_iff stdParams (by norm_num) he2.1 he2.2).mp hEq.symm
  have hinj : (1 : ℝ) = 2 := e.injective (hfix1.trans hfix2.symm)
  norm_num at hinj

/-- Escape from $[1, 1 + \gamma]$ for small $\omega$ (`main.tex`, line 224): at `stdParams`,
`singleMap stdParams 0 1 > 1 + γ` and `singleMap stdParams (1 / 10) 55 > 1 + γ` with
$55 \in (0, 1 + \gamma)$, so $[1, 1 + \gamma]$ is forward invariant only on a subinterval of
$\omega \in [0, 1]$. -/
theorem stdParams_outside_Icc_at_zero_and_small_omega :
    1 + stdParams.γ < singleMap stdParams 0 1 ∧
      (55 : ℝ) ∈ Set.Ioo 0 (1 + stdParams.γ) ∧
      1 + stdParams.γ < singleMap stdParams (1 / 10) 55 := by
  have h101 : 1 + stdParams.γ = 101 := by rw [stdParams_γ]; norm_num
  have h_gt_101 : ∀ {D : ℝ}, 0 < D → D < 1 / (101 : ℝ) ^ 2 →
      (101 : ℝ) < D ^ (-(1 / 2 : ℝ)) := by
    intro D hD0 hDlt
    calc
      (101 : ℝ) = (1 / (101 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := by
        symm
        simpa using rpow_neg_half_div_sq zero_lt_one (by norm_num : (0 : ℝ) < 101)
      _ < D ^ (-(1 / 2 : ℝ)) := Real.rpow_lt_rpow_of_neg hD0 hDlt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [h101, singleMap_def, stdParams_α, stdParams_γ, stdParams_sigmaEps]
    exact h_gt_101 (by norm_num) (by norm_num)
  · exact ⟨by norm_num, by rw [stdParams_γ]; norm_num⟩
  · rw [h101, singleMap_def, stdParams_α, stdParams_γ, stdParams_sigmaEps]
    exact h_gt_101 (by norm_num) (by norm_num)

/-! ### Section 3.2: Synchronization in the Homogeneous Case -/

/-- Projective ratio $V(x, y) = \frac{|x - y|}{x + y}$ used as a strict Lyapunov function for
synchronization in Section 3.2 (`main.tex`, line 470). -/
noncomputable def projectiveDist (x y : ℝ) : ℝ :=
  |x - y| / (x + y)

/-- Definitional unfolding for `projectiveDist`. -/
lemma projectiveDist_def (x y : ℝ) :
    projectiveDist x y = |x - y| / (x + y) :=
  rfl

/-- Expressing $|x - y|$ in terms of $(x + y) \cdot V(x, y)$ whenever $x + y \ne 0$. -/
lemma abs_sub_eq_add_mul_projectiveDist {x y : ℝ} (hxy : x + y ≠ 0) :
    |x - y| = (x + y) * projectiveDist x y := by
  rw [projectiveDist_def, mul_div_cancel₀ _ hxy]

/-- Nonnegativity of `projectiveDist` on positive reals. -/
lemma projectiveDist_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ projectiveDist x y :=
  div_nonneg (abs_nonneg _) (by linarith)

/-- Exact algebraic step identity for $u \mapsto (\omega / u^2 + B)^{-1/2}$:
$(\omega / u^2 + B)^{-1/2} = u / \sqrt{\omega + B u^2}$ for $u > 0$, $\omega \ge 0$, $B > 0$. -/
lemma rpow_neg_half_inv_sq_add {ω B u : ℝ} (hω : 0 ≤ ω) (hB : 0 < B) (hu : 0 < u) :
    (ω / u ^ 2 + B) ^ (-(1 / 2 : ℝ)) = u / Real.sqrt (ω + B * u ^ 2) := by
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
  have hrad : 0 < ω + B * u ^ 2 := by positivity
  have hsum : ω / u ^ 2 + B = (ω + B * u ^ 2) / u ^ 2 := by
    field_simp [hu.ne']
  rw [hsum, Real.div_rpow hrad.le hu2.le]
  have hnum : (ω + B * u ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (ω + B * u ^ 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hrad.le]
  have hden : (u ^ 2) ^ (-(1 / 2 : ℝ)) = u⁻¹ := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le]
    norm_num
    rw [Real.rpow_neg_one]
  rw [hnum, hden, div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]

/-- Projective contraction lemma (`main.tex`, line 470): under $u \mapsto (\omega / u^2 + B)^{-1/2}$
with $\omega \ge 0$, $B > 0$, and $x, y > 0$,
$$V(x', y') \le \frac{\omega}{\omega + B \min(x, y)^2} V(x, y),$$
and the inequality is strict whenever $0 < \omega$ and $x \ne y$. -/
lemma projectiveDist_step_le {ω B x y : ℝ} (hω : 0 ≤ ω) (hB : 0 < B) (hx : 0 < x) (hy : 0 < y) :
    projectiveDist ((ω / x ^ 2 + B) ^ (-(1 / 2 : ℝ))) ((ω / y ^ 2 + B) ^ (-(1 / 2 : ℝ))) ≤
      (ω / (ω + B * min x y ^ 2)) * projectiveDist x y := by
  rw [rpow_neg_half_inv_sq_add hω hB hx, rpow_neg_half_inv_sq_add hω hB hy]
  set sx := Real.sqrt (ω + B * x ^ 2)
  set sy := Real.sqrt (ω + B * y ^ 2)
  have hsx : 0 < sx := Real.sqrt_pos.mpr (by positivity)
  have hsy : 0 < sy := Real.sqrt_pos.mpr (by positivity)
  have hsx_sq : sx ^ 2 = ω + B * x ^ 2 := Real.sq_sqrt (by positivity)
  have hsy_sq : sy ^ 2 = ω + B * y ^ 2 := Real.sq_sqrt (by positivity)
  have hdiff_eq : x / sx - y / sy = (x * sy - y * sx) / (sx * sy) := by
    field_simp [hsx.ne', hsy.ne']
  have hsum_eq : x / sx + y / sy = (x * sy + y * sx) / (sx * sy) := by
    field_simp [hsx.ne', hsy.ne']
  have hproj : projectiveDist (x / sx) (y / sy) = |x * sy - y * sx| / (x * sy + y * sx) := by
    rw [projectiveDist_def, hdiff_eq, hsum_eq, abs_div, abs_of_pos (mul_pos hsx hsy)]
    exact div_div_div_cancel_right₀ (mul_pos hsx hsy).ne' _ _
  rw [hproj, projectiveDist_def]
  have hsq_id : (x * sy - y * sx) * (x * sy + y * sx) = ω * (x - y) * (x + y) := by
    calc
      (x * sy - y * sx) * (x * sy + y * sx) = x ^ 2 * sy ^ 2 - y ^ 2 * sx ^ 2 := by ring
      _ = x ^ 2 * (ω + B * y ^ 2) - y ^ 2 * (ω + B * x ^ 2) := by rw [hsx_sq, hsy_sq]
      _ = ω * (x - y) * (x + y) := by ring
  have hden_pos : 0 < x * sy + y * sx := by positivity
  have habs_prod : |x * sy - y * sx| * (x * sy + y * sx) = ω * |x - y| * (x + y) := by
    have h1 := congrArg abs hsq_id
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hden_pos, abs_of_nonneg hω,
      abs_of_pos (by linarith : 0 < x + y)] at h1
    exact h1
  have hfrac : |x * sy - y * sx| / (x * sy + y * sx) =
      (ω * (x + y) ^ 2 / (x * sy + y * sx) ^ 2) * (|x - y| / (x + y)) := by
    have hxy : x + y ≠ 0 := by linarith
    calc
      |x * sy - y * sx| / (x * sy + y * sx)
          = (|x * sy - y * sx| * (x * sy + y * sx)) / (x * sy + y * sx) ^ 2 := by
              rw [sq, mul_div_mul_right _ _ hden_pos.ne']
      _ = (ω * |x - y| * (x + y)) / (x * sy + y * sx) ^ 2 := by rw [habs_prod]
      _ = (ω * (x + y) ^ 2 / (x * sy + y * sx) ^ 2) * (|x - y| / (x + y)) := by
            field_simp [hden_pos.ne', hxy]
  rw [hfrac]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (abs_nonneg _) (by linarith))
  set m := min x y
  have hm_pos : 0 < m := lt_min hx hy
  have hsm : Real.sqrt (ω + B * m ^ 2) ≤ sx ∧ Real.sqrt (ω + B * m ^ 2) ≤ sy := by
    refine ⟨Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_⟩
    · gcongr; exact min_le_left x y
    · gcongr; exact min_le_right x y
  have hlow : (x + y) * Real.sqrt (ω + B * m ^ 2) ≤ x * sy + y * sx := by
    nlinarith [hsm.1, hsm.2]
  have hlow_sq : (x + y) ^ 2 * (ω + B * m ^ 2) ≤ (x * sy + y * sx) ^ 2 := by
    calc
      (x + y) ^ 2 * (ω + B * m ^ 2) = ((x + y) * Real.sqrt (ω + B * m ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ (x * sy + y * sx) ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2
  rw [div_le_div_iff₀ (pow_pos hden_pos 2) (by positivity)]
  nlinarith [sq_nonneg (x + y)]

/-- Strict decrease of `projectiveDist` when $\omega \in (0, 1)$, $B > 0$, and $x \ne y$
(`main.tex`, line 470). -/
theorem projectiveDist_step_strict_lt {ω B x y : ℝ} (hω0 : 0 < ω) (hB : 0 < B)
    (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    projectiveDist ((ω / x ^ 2 + B) ^ (-(1 / 2 : ℝ))) ((ω / y ^ 2 + B) ^ (-(1 / 2 : ℝ))) <
      projectiveDist x y := by
  have hle := projectiveDist_step_le hω0.le hB hx hy
  have hm_pos : 0 < min x y := lt_min hx hy
  have hq_lt : ω / (ω + B * min x y ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [sq_pos_of_pos hm_pos]
  have hproj_pos : 0 < projectiveDist x y :=
    div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by linarith)
  exact lt_of_le_of_lt hle (mul_lt_of_lt_one_left hproj_pos hq_lt)

/-- **Theorem 1 (Synchronization in the Homogeneous Case, `main.tex`, lines 465–469)**:
if $\omega_1 = \omega_2 = \omega \in [0, 1)$, $\pi_1, \pi_2 \ge 0$ with $\pi_1 + \pi_2 = 1$, and
$(\lambda_{1,0}, \lambda_{2,0}) \in \mathcal{V}$, then
$$\lim_{n \to \infty} |T_1^n(\lambda_{1,0}, \lambda_{2,0}) - T_2^n(\lambda_{1,0}, \lambda_{2,0})| =
0.$$ -/
theorem homogeneous_synchronization_twoBank (p : ModelParams) {ω π₁ π₂ : ℝ}
    (hω0 : 0 ≤ ω) (hω1 : ω < 1) (hπ₁ : 0 ≤ π₁) (hπ₂ : 0 ≤ π₂) (hπ_sum : π₁ + π₂ = 1)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ ViableSet p ω ω π₁ π₂) :
    Tendsto
      (fun n : ℕ ↦ |((twoBankStep p ω ω π₁ π₂)^[n] x₀).1 - ((twoBankStep p ω ω π₁ π₂)^[n] x₀).2|)
      atTop (nhds 0) := by
  set F := twoBankStep p ω ω π₁ π₂
  set Bmin : ℝ := (1 - ω) * p.α ^ 2 * p.sigmaEps
  have hBmin_pos : 0 < Bmin := by
    dsimp [Bmin]; positivity [sub_pos.mpr hω1, p.hα, p.hSigma]
  set q : ℝ := ω / (ω + Bmin)
  have hq0 : 0 ≤ q := div_nonneg hω0 (by positivity)
  have hq1 : q < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hstep_B : ∀ t : ℕ,
      let z := F^[t] x₀
      let B := (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - (π₁ * z.1 + π₂ * z.2)) ^ 2
      Bmin ≤ B := by
    intro t z B
    have ht := hx₀ t
    have hconv_lo : 1 ≤ π₁ * z.1 + π₂ * z.2 := by nlinarith [ht.1, ht.2.1]
    have hdenom_pos : 0 < 1 + p.γ - (π₁ * z.1 + π₂ * z.2) := by linarith [ht.2.2]
    have hdenom_le : 1 + p.γ - (π₁ * z.1 + π₂ * z.2) ≤ p.γ := by linarith
    have hγ_ne : p.γ ≠ 0 := p.hγ.ne'
    calc
      Bmin = (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / p.γ ^ 2 := by
        dsimp [Bmin]; field_simp [hγ_ne]
      _ ≤ B := by
        dsimp [B]
        gcongr
        positivity [sub_pos.mpr hω1, p.hα, p.hγ, p.hSigma]
  have hproj_decay : ∀ n : ℕ,
      projectiveDist ((F^[n] x₀).1) ((F^[n] x₀).2) ≤
        q ^ n * projectiveDist x₀.1 x₀.2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set z := F^[n] x₀
      have hzt := hx₀ n
      have hz1 : 0 < z.1 := lt_of_lt_of_le zero_lt_one hzt.1
      have hz2 : 0 < z.2 := lt_of_lt_of_le zero_lt_one hzt.2.1
      set B := (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - (π₁ * z.1 + π₂ * z.2)) ^ 2
      have hB_ge : Bmin ≤ B := hstep_B n
      have hB_pos : 0 < B := lt_of_lt_of_le hBmin_pos hB_ge
      have h1 : projectiveDist (F z).1 (F z).2 ≤
          (ω / (ω + B * min z.1 z.2 ^ 2)) * projectiveDist z.1 z.2 :=
        projectiveDist_step_le hω0 hB_pos hz1 hz2
      have hm1 : 1 ≤ min z.1 z.2 := le_min hzt.1 hzt.2.1
      have hm_sq : 1 ≤ min z.1 z.2 ^ 2 := by nlinarith
      have hq_step : ω / (ω + B * min z.1 z.2 ^ 2) ≤ q := by
        dsimp [q]
        gcongr
        nlinarith
      calc
        projectiveDist (F z).1 (F z).2
            ≤ (ω / (ω + B * min z.1 z.2 ^ 2)) * projectiveDist z.1 z.2 := h1
        _ ≤ q * projectiveDist z.1 z.2 :=
              mul_le_mul_of_nonneg_right hq_step (projectiveDist_nonneg hz1 hz2)
        _ ≤ q * (q ^ n * projectiveDist x₀.1 x₀.2) :=
              mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (n + 1) * projectiveDist x₀.1 x₀.2 := by ring
  have hsum_bdd : ∀ n : ℕ, (F^[n + 1] x₀).1 + (F^[n + 1] x₀).2 ≤ 2 * Bmin ^ (-(1 / 2 : ℝ)) := by
    intro n
    rw [Function.iterate_succ_apply']
    set z := F^[n] x₀
    set B := (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - (π₁ * z.1 + π₂ * z.2)) ^ 2
    have hB_ge : Bmin ≤ B := hstep_B n
    have hcomp : ∀ u : ℝ, (ω / u ^ 2 + B) ^ (-(1 / 2 : ℝ)) ≤ Bmin ^ (-(1 / 2 : ℝ)) := by
      intro u
      have hu0 : 0 ≤ ω / u ^ 2 := div_nonneg hω0 (sq_nonneg u)
      exact Real.rpow_le_rpow_of_nonpos hBmin_pos (by linarith) (by norm_num)
    have h1 := hcomp z.1
    have h2 := hcomp z.2
    simp only [F, twoBankStep_def]
    linarith
  set M : ℝ := max (x₀.1 + x₀.2) (2 * Bmin ^ (-(1 / 2 : ℝ)))
  have h0 := hx₀ 0
  simp only [Function.iterate_zero_apply] at h0
  have hM_nonneg : 0 ≤ M := le_trans (by linarith [h0.1, h0.2.1]) (le_max_left _ _)
  have hdiff_bdd : ∀ n : ℕ,
      |(F^[n] x₀).1 - (F^[n] x₀).2| ≤ M * projectiveDist x₀.1 x₀.2 * q ^ n := by
    intro n
    have hnt := hx₀ n
    have hpos : 0 < (F^[n] x₀).1 + (F^[n] x₀).2 := by linarith [hnt.1, hnt.2.1]
    have hsum_le : (F^[n] x₀).1 + (F^[n] x₀).2 ≤ M := by
      cases n with
      | zero => exact le_max_left _ _
      | succ k => exact le_trans (hsum_bdd k) (le_max_right _ _)
    rw [abs_sub_eq_add_mul_projectiveDist hpos.ne']
    have hpd_nonneg : 0 ≤ projectiveDist ((F^[n] x₀).1) ((F^[n] x₀).2) :=
      projectiveDist_nonneg (lt_of_lt_of_le zero_lt_one hnt.1) (lt_of_lt_of_le zero_lt_one hnt.2.1)
    calc
      ((F^[n] x₀).1 + (F^[n] x₀).2) * projectiveDist ((F^[n] x₀).1) ((F^[n] x₀).2)
          ≤ M * projectiveDist ((F^[n] x₀).1) ((F^[n] x₀).2) :=
            mul_le_mul_of_nonneg_right hsum_le hpd_nonneg
      _ ≤ M * (q ^ n * projectiveDist x₀.1 x₀.2) :=
            mul_le_mul_of_nonneg_left (hproj_decay n) hM_nonneg
      _ = M * projectiveDist x₀.1 x₀.2 * q ^ n := by ring
  have hlim_zero : Tendsto (fun n : ℕ ↦ M * projectiveDist x₀.1 x₀.2 * q ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul
      (M * projectiveDist x₀.1 x₀.2)
  exact squeeze_zero (fun _ ↦ abs_nonneg _) hdiff_bdd hlim_zero

/-- **$N$-bank generalization of Theorem 1 (`main.tex`, line 472)**:
if all $N$ banks share the same memory $\omega_i \equiv \omega \in [0, 1)$, weights $\pi_i \ge 0$
sum to $1$, and $\lambda_0 \in \mathcal{V}$, then all pairs of leverages synchronize
asymptotically: $\lim_{n \to \infty} |(T^n(\lambda_0))_i - (T^n(\lambda_0))_j| = 0$. -/
theorem homogeneous_synchronization_multiBank (p : ModelParams) {N : ℕ} {ω : ℝ} {π : Fin N → ℝ}
    (hω0 : 0 ≤ ω) (hω1 : ω < 1) (hπ_nonneg : ∀ k, 0 ≤ π k) (hπ_sum : ∑ k : Fin N, π k = 1)
    {x₀ : Fin N → ℝ} (hx₀ : x₀ ∈ ViableSetN p (fun _ ↦ ω) π) (i j : Fin N) :
    Tendsto
      (fun n : ℕ ↦
        |(coupledStep p (fun _ ↦ ω) π)^[n] x₀ i - (coupledStep p (fun _ ↦ ω) π)^[n] x₀ j|)
      atTop (nhds 0) := by
  set F := coupledStep p (fun _ ↦ ω) π
  set Bmin : ℝ := (1 - ω) * p.α ^ 2 * p.sigmaEps
  have hBmin_pos : 0 < Bmin := by
    dsimp [Bmin]; positivity [sub_pos.mpr hω1, p.hα, p.hSigma]
  set q : ℝ := ω / (ω + Bmin)
  have hq0 : 0 ≤ q := div_nonneg hω0 (by positivity)
  have hq1 : q < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hstep_B : ∀ t : ℕ,
      let z := F^[t] x₀
      let B := (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - ∑ k : Fin N, π k * z k) ^ 2
      Bmin ≤ B := by
    intro t z B
    have ht := hx₀ t
    have hconv_lo : 1 ≤ ∑ k : Fin N, π k * z k := by
      calc
        (1 : ℝ) = ∑ k : Fin N, π k * 1 := by simp [hπ_sum]
        _ ≤ ∑ k : Fin N, π k * z k :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (ht.1 k) (hπ_nonneg k)
    have hdenom_pos : 0 < 1 + p.γ - ∑ k : Fin N, π k * z k := by linarith [ht.2]
    have hdenom_le : 1 + p.γ - ∑ k : Fin N, π k * z k ≤ p.γ := by linarith
    have hγ_ne : p.γ ≠ 0 := p.hγ.ne'
    calc
      Bmin = (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / p.γ ^ 2 := by
        dsimp [Bmin]; field_simp [hγ_ne]
      _ ≤ B := by
        dsimp [B]
        gcongr
        positivity [sub_pos.mpr hω1, p.hα, p.hγ, p.hSigma]
  have hproj_decay : ∀ n : ℕ,
      projectiveDist (F^[n] x₀ i) (F^[n] x₀ j) ≤ q ^ n * projectiveDist (x₀ i) (x₀ j) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set z := F^[n] x₀
      have hzt := hx₀ n
      have hzi : 0 < z i := lt_of_lt_of_le zero_lt_one (hzt.1 i)
      have hzj : 0 < z j := lt_of_lt_of_le zero_lt_one (hzt.1 j)
      set B := (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - ∑ k : Fin N, π k * z k) ^ 2
      have hB_ge : Bmin ≤ B := hstep_B n
      have hB_pos : 0 < B := lt_of_lt_of_le hBmin_pos hB_ge
      have h1 : projectiveDist (F z i) (F z j) ≤
          (ω / (ω + B * min (z i) (z j) ^ 2)) * projectiveDist (z i) (z j) :=
        projectiveDist_step_le hω0 hB_pos hzi hzj
      have hm1 : 1 ≤ min (z i) (z j) := le_min (hzt.1 i) (hzt.1 j)
      have hm_sq : 1 ≤ min (z i) (z j) ^ 2 := by nlinarith
      have hq_step : ω / (ω + B * min (z i) (z j) ^ 2) ≤ q := by
        dsimp [q]; gcongr; nlinarith
      calc
        projectiveDist (F z i) (F z j)
            ≤ (ω / (ω + B * min (z i) (z j) ^ 2)) * projectiveDist (z i) (z j) := h1
        _ ≤ q * projectiveDist (z i) (z j) :=
              mul_le_mul_of_nonneg_right hq_step (projectiveDist_nonneg hzi hzj)
        _ ≤ q * (q ^ n * projectiveDist (x₀ i) (x₀ j)) :=
              mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (n + 1) * projectiveDist (x₀ i) (x₀ j) := by ring
  have hsum_bdd : ∀ n : ℕ, F^[n + 1] x₀ i + F^[n + 1] x₀ j ≤ 2 * Bmin ^ (-(1 / 2 : ℝ)) := by
    intro n
    rw [Function.iterate_succ_apply']
    set z := F^[n] x₀
    set B := (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - ∑ k : Fin N, π k * z k) ^ 2
    have hB_ge : Bmin ≤ B := hstep_B n
    have hcomp : ∀ u : ℝ, (ω / u ^ 2 + B) ^ (-(1 / 2 : ℝ)) ≤ Bmin ^ (-(1 / 2 : ℝ)) := by
      intro u
      have hu0 : 0 ≤ ω / u ^ 2 := div_nonneg hω0 (sq_nonneg u)
      exact Real.rpow_le_rpow_of_nonpos hBmin_pos (by linarith) (by norm_num)
    have h1 := hcomp (z i)
    have h2 := hcomp (z j)
    simp only [F, coupledStep_def, coupledMap_def]
    linarith
  set M : ℝ := max (x₀ i + x₀ j) (2 * Bmin ^ (-(1 / 2 : ℝ)))
  have h0 := hx₀ 0
  simp only [Function.iterate_zero_apply] at h0
  have hM_nonneg : 0 ≤ M := le_trans (by linarith [h0.1 i, h0.1 j]) (le_max_left _ _)
  have hdiff_bdd : ∀ n : ℕ,
      |F^[n] x₀ i - F^[n] x₀ j| ≤ M * projectiveDist (x₀ i) (x₀ j) * q ^ n := by
    intro n
    have hnt := hx₀ n
    have hpos : 0 < F^[n] x₀ i + F^[n] x₀ j := by linarith [hnt.1 i, hnt.1 j]
    have hsum_le : F^[n] x₀ i + F^[n] x₀ j ≤ M := by
      cases n with
      | zero => exact le_max_left _ _
      | succ k => exact le_trans (hsum_bdd k) (le_max_right _ _)
    rw [abs_sub_eq_add_mul_projectiveDist hpos.ne']
    have hpd_nonneg : 0 ≤ projectiveDist (F^[n] x₀ i) (F^[n] x₀ j) :=
      projectiveDist_nonneg (lt_of_lt_of_le zero_lt_one (hnt.1 i))
        (lt_of_lt_of_le zero_lt_one (hnt.1 j))
    calc
      (F^[n] x₀ i + F^[n] x₀ j) * projectiveDist (F^[n] x₀ i) (F^[n] x₀ j)
          ≤ M * projectiveDist (F^[n] x₀ i) (F^[n] x₀ j) :=
            mul_le_mul_of_nonneg_right hsum_le hpd_nonneg
      _ ≤ M * (q ^ n * projectiveDist (x₀ i) (x₀ j)) :=
            mul_le_mul_of_nonneg_left (hproj_decay n) hM_nonneg
      _ = M * projectiveDist (x₀ i) (x₀ j) * q ^ n := by ring
  have hlim_zero :
      Tendsto (fun n : ℕ ↦ M * projectiveDist (x₀ i) (x₀ j) * q ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul
      (M * projectiveDist (x₀ i) (x₀ j))
  exact squeeze_zero (fun _ ↦ abs_nonneg _) hdiff_bdd hlim_zero

/-- Sharpness at the boundary $\omega = 1$: when $\omega_1 = \omega_2 = 1$, `twoBankStep` fixes
every point in $(0, \infty) \times (0, \infty)$, so distinct viable leverages do not
synchronize. -/
theorem not_homogeneous_synchronization_at_one (p : ModelParams) {π₁ π₂ : ℝ}
    {x : ℝ × ℝ} (hx1 : 0 < x.1) (hx2 : 0 < x.2) :
    twoBankStep p 1 1 π₁ π₂ x = x := by
  have h1 : (1 / x.1 ^ 2) ^ (-(1 / 2 : ℝ)) = x.1 := by
    rw [one_div, Real.inv_rpow (sq_nonneg x.1), ← Real.rpow_neg (sq_nonneg x.1),
      ← Real.rpow_natCast x.1 2, ← Real.rpow_mul hx1.le]
    norm_num
  have h2 : (1 / x.2 ^ 2) ^ (-(1 / 2 : ℝ)) = x.2 := by
    rw [one_div, Real.inv_rpow (sq_nonneg x.2), ← Real.rpow_neg (sq_nonneg x.2),
      ← Real.rpow_natCast x.2 2, ← Real.rpow_mul hx2.le]
    norm_num
  ext <;> simp only [twoBankStep_def, sub_self, zero_mul, zero_div, add_zero] <;>
    first | exact h1 | exact h2

end

end Papers.arxiv_2601_01505
