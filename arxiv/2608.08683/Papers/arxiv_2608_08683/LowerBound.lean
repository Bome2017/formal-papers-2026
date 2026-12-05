module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chu-hee Cho, Jin Bong Lee, Chan Woo Yang,
   "Sharp $L^2$ Estimates for $(2+1)$-dimensional oscillatory integral operators with
   homogeneous binomial phases", arXiv:2608.08683, https://arxiv.org/abs/2608.08683. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2608_08683.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Knapp-Type Lower Bound for Binomial Oscillatory Integral Operators

This module formalizes Section 4 (`\label{sec:lower}`) and Theorem 1.5 (`\label{thm:lbound}`) of
Cho--Lee--Yang (`arXiv:2608.08683`), establishing the sharp power-decay lower bound
\[
  \|T_\lambda\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R}^2)} \ge c\,\lambda^{-\rho_*}
\]
for all $\lambda \ge 2$ whenever $a(0, 0, 0) \neq 0$, via a scale-adapted Knapp test family
$f_\lambda = \mathbf{1}_{[-r_1 \lambda^{-\delta},\, r_1 \lambda^{-\delta}]}$ and spatial rectangle
$\Omega_\lambda(\delta) = [-c X_\lambda(\delta), c X_\lambda(\delta)] \times
[-c Y_\lambda(\delta), c Y_\lambda(\delta)]$.

## Main declarations

* `Papers.arxiv_2608_08683.knappTestFn`, `Papers.arxiv_2608_08683.norm_knappTestFn`:
  Knapp $L^2(\mathbb{R})$ test function $f_\lambda$ and its exact norm
  $\sqrt{2 r_1}\,\lambda^{-\delta / 2}$.
* `Papers.arxiv_2608_08683.knappX`, `Papers.arxiv_2608_08683.knappY`,
  `Papers.arxiv_2608_08683.knappOmega`, `Papers.arxiv_2608_08683.volume_knappOmega`:
  spatial scale factors $X_\lambda(\delta), Y_\lambda(\delta)$, Knapp rectangle
  $\Omega_\lambda(\delta)$, and its Lebesgue measure $(2c)^2 X_\lambda(\delta) Y_\lambda(\delta)$.
* `Papers.arxiv_2608_08683.knapp_phase_term1`, `Papers.arxiv_2608_08683.knapp_phase_term2`,
  `Papers.arxiv_2608_08683.knapp_phase_bound`, `Papers.arxiv_2608_08683.exists_knapp_radii`:
  phase oscillation bounds on $\Omega_\lambda(\delta) \times [-r_1 \lambda^{-\delta},
  r_1 \lambda^{-\delta}]$.
* `Papers.arxiv_2608_08683.knapp_pointwise_lower`,
  `Papers.arxiv_2608_08683.knapp_opNorm_lower_of_delta`:
  pointwise oscillatory lower bound on $\Omega_\lambda(\delta)$ and general $\delta \ge 0$
  operator-norm lower bound.
* `Papers.arxiv_2608_08683.knapp_factor_case1`, `Papers.arxiv_2608_08683.knapp_factor_case2`,
  `Papers.arxiv_2608_08683.knapp_factor_case3`:
  regime exponent identities in Cases 1, 2, and 3, evaluated at $\delta \in \{0, 1/k_Q, 1/k_P\}$.
* `Papers.arxiv_2608_08683.lowerBound_main`,
  `Papers.arxiv_2608_08683.lowerBound_exists_lam1`:
  Theorem 1.5 (`\label{thm:lbound}`).

## Source correspondence

* `L2-estimate.tex`:
  * `\label{thm:lbound}`, `\label{eq:lowerbound_main}` (lines 341--352):
    `lowerBound_main`, `lowerBound_exists_lam1`.
  * `\label{eq:amp_sector}` (lines 873--883): `exists_amp_sector`.
  * `\label{eq:test_L2_norm}`, `\label{eq:Omega_def}`, `\label{eq:XY_def}` (lines 886--903):
    `knappTestFn`, `norm_knappTestFn`, `knappX`, `knappY`, `knappOmega`.
  * `\label{eq:phase_term1}`, `\label{eq:phase_term2}` (lines 915--957):
    `knapp_phase_term1`, `knapp_phase_term2`, `knapp_phase_bound`, `exists_knapp_radii`.
  * `\label{T:lbound}`, `\label{eq:pointwise_lower}` (lines 910--912, 960--990):
    `knapp_pointwise_lower`.
  * `\label{eq:L2_lower_raw}`, `\label{eq:op_lower_ratio}`, `\label{eq:Omega_measure}`
    (lines 992--1008): `volume_knappOmega`, `knapp_opNorm_lower_of_delta`.
  * `\label{eq:case1_bound}`, `\label{eq:case2_bound}`, and Case 3 / endpoint synthesis
    (lines 1013--1108): `knapp_factor_case1`, `knapp_factor_case2`, `knapp_factor_case3`,
    `knapp_factor_at_zero`, `knapp_factor_at_inv_kQ`, `knapp_factor_at_inv_kP`,
    `lowerBound_main`.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2608_08683

/-! ### Knapp Test Function and Spatial Rectangle -/

private lemma memLp_knappIndicator (r1 lam delta : ℝ) :
    MemLp ((Set.Icc (-r1 * lam ^ (-delta)) (r1 * lam ^ (-delta))).indicator
      (fun _ : ℝ ↦ (1 : ℂ))) 2 (volume : Measure ℝ) :=
  memLp_indicator_const 2 (μ := (volume : Measure ℝ)) measurableSet_Icc.nullMeasurableSet (1 : ℂ)
    (Or.inr measure_Icc_lt_top.ne)

/-- Knapp $L^2(\mathbb{R}; \mathbb{C})$ test function
$f_\lambda(t) = \mathbf{1}_{[-r_1 \lambda^{-\delta},\, r_1 \lambda^{-\delta}]}(t)$. -/
def knappTestFn (r1 lam delta : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_knappIndicator r1 lam delta).toLp
    ((Set.Icc (-r1 * lam ^ (-delta)) (r1 * lam ^ (-delta))).indicator (fun _ : ℝ ↦ (1 : ℂ)))

/-- Almost-everywhere representative of `knappTestFn` as the indicator of
$[-r_1 \lambda^{-\delta}, r_1 \lambda^{-\delta}]$. -/
lemma coeFn_knappTestFn (r1 lam delta : ℝ) :
    (knappTestFn r1 lam delta : ℝ → ℂ) =ᵐ[volume]
      (Set.Icc (-r1 * lam ^ (-delta)) (r1 * lam ^ (-delta))).indicator (fun _ ↦ (1 : ℂ)) :=
  MemLp.coeFn_toLp (memLp_knappIndicator r1 lam delta)

/-- Exact $L^2(\mathbb{R})$ norm
$\|f_\lambda\|_{L^2(\mathbb{R})} = \sqrt{2 r_1}\,\lambda^{-\delta/2}$. -/
theorem norm_knappTestFn {r1 lam : ℝ} (hr1 : 0 < r1) (hlam : 0 < lam) (delta : ℝ) :
    ‖knappTestFn r1 lam delta‖ = Real.sqrt (2 * r1) * lam ^ (-delta / 2) := by
  set R : ℝ := r1 * lam ^ (-delta)
  have hR_pos : 0 < R := mul_pos hr1 (Real.rpow_pos_of_pos hlam (-delta))
  have hI_eq : Set.Icc (-r1 * lam ^ (-delta)) (r1 * lam ^ (-delta)) = Set.Icc (-R) R := by
    rw [neg_mul]
  rw [knappTestFn, Lp.norm_toLp]
  have he : eLpNorm ((Set.Icc (-r1 * lam ^ (-delta)) (r1 * lam ^ (-delta))).indicator
      (fun _ : ℝ ↦ (1 : ℂ))) 2 (volume : Measure ℝ) =
      volume (Set.Icc (-R) R) ^ (1 / 2 : ℝ) := by
    rw [hI_eq, eLpNorm_indicator_const (p := 2) (μ := (volume : Measure ℝ))
      measurableSet_Icc.nullMeasurableSet (by norm_num) (by norm_num)]
    simp
  rw [he, ← ENNReal.toReal_rpow]
  have hvol : (volume (Set.Icc (-R) R)).toReal = 2 * R := by
    change volume.real (Set.Icc (-R) R) = 2 * R
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [hvol]
  have hmul : 2 * R = (2 * r1) * lam ^ (-delta) := by dsimp [R]; ring
  rw [hmul, Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow,
    ← Real.rpow_mul hlam.le]
  congr 2
  ring

/-- Horizontal Knapp scale $X_\lambda(\delta) = \min\{\lambda^{(k_P \delta - 1)/(k - k_P)}, 1\}$. -/
def knappX (k kP : ℕ) (lam delta : ℝ) : ℝ :=
  min (lam ^ (((kP : ℝ) * delta - 1) / ((k : ℝ) - kP))) 1

lemma knappX_def (k kP : ℕ) (lam delta : ℝ) :
    knappX k kP lam delta = min (lam ^ (((kP : ℝ) * delta - 1) / ((k : ℝ) - kP))) 1 := by
  rw [knappX]

/-- Vertical Knapp scale $Y_\lambda(\delta) = \min\{\lambda^{(k_Q \delta - 1)/(k - k_Q)}, 1\}$. -/
def knappY (k kQ : ℕ) (lam delta : ℝ) : ℝ :=
  min (lam ^ (((kQ : ℝ) * delta - 1) / ((k : ℝ) - kQ))) 1

lemma knappY_def (k kQ : ℕ) (lam delta : ℝ) :
    knappY k kQ lam delta = min (lam ^ (((kQ : ℝ) * delta - 1) / ((k : ℝ) - kQ))) 1 := by
  rw [knappY]

/-- Knapp spatial rectangle
$\Omega_\lambda(\delta) = [-c X_\lambda(\delta), c X_\lambda(\delta)] \times
[-c Y_\lambda(\delta), c Y_\lambda(\delta)]$. -/
def knappOmega (c : ℝ) (k kP kQ : ℕ) (lam delta : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (-c * knappX k kP lam delta) (c * knappX k kP lam delta) ×ˢ
    Set.Icc (-c * knappY k kQ lam delta) (c * knappY k kQ lam delta)

lemma knappOmega_def (c : ℝ) (k kP kQ : ℕ) (lam delta : ℝ) :
    knappOmega c k kP kQ lam delta =
      Set.Icc (-c * knappX k kP lam delta) (c * knappX k kP lam delta) ×ˢ
        Set.Icc (-c * knappY k kQ lam delta) (c * knappY k kQ lam delta) := by
  rw [knappOmega]

private lemma knappX_pos (k kP : ℕ) {lam : ℝ} (hlam : 0 < lam) (delta : ℝ) :
    0 < knappX k kP lam delta := by
  rw [knappX_def]
  exact lt_min (Real.rpow_pos_of_pos hlam _) one_pos

private lemma knappY_pos (k kQ : ℕ) {lam : ℝ} (hlam : 0 < lam) (delta : ℝ) :
    0 < knappY k kQ lam delta := by
  rw [knappY_def]
  exact lt_min (Real.rpow_pos_of_pos hlam _) one_pos

private lemma knappX_le_one (k kP : ℕ) (lam delta : ℝ) : knappX k kP lam delta ≤ 1 := by
  rw [knappX_def]
  exact min_le_right _ _

private lemma knappY_le_one (k kQ : ℕ) (lam delta : ℝ) : knappY k kQ lam delta ≤ 1 := by
  rw [knappY_def]
  exact min_le_right _ _

/-- Lebesgue measure of the Knapp rectangle
$|\Omega_\lambda(\delta)| = (2c)^2 X_\lambda(\delta) Y_\lambda(\delta)$. -/
theorem volume_knappOmega {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (k kP kQ : ℕ) (delta : ℝ) :
    (volume (knappOmega c k kP kQ lam delta)).toReal =
      (2 * c) ^ 2 * (knappX k kP lam delta * knappY k kQ lam delta) := by
  rw [knappOmega_def]
  have hX : 0 < c * knappX k kP lam delta := mul_pos hc (knappX_pos k kP hlam delta)
  have hY : 0 < c * knappY k kQ lam delta := mul_pos hc (knappY_pos k kQ hlam delta)
  have hprod : (volume : Measure (ℝ × ℝ))
      (Set.Icc (-c * knappX k kP lam delta) (c * knappX k kP lam delta) ×ˢ
        Set.Icc (-c * knappY k kQ lam delta) (c * knappY k kQ lam delta)) =
      volume (Set.Icc (-c * knappX k kP lam delta) (c * knappX k kP lam delta)) *
        volume (Set.Icc (-c * knappY k kQ lam delta) (c * knappY k kQ lam delta)) :=
    Measure.prod_prod _ _
  rw [hprod, ENNReal.toReal_mul]
  change volume.real (Set.Icc (-c * knappX k kP lam delta) (c * knappX k kP lam delta)) *
      volume.real (Set.Icc (-c * knappY k kQ lam delta) (c * knappY k kQ lam delta)) = _
  rw [Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le (by linarith)]
  ring

/-! ### Phase Oscillation Control on the Knapp Region -/

private lemma monomial_phase_bound {k m : ℕ} {r1 c lam delta u t : ℝ}
    (hmk : m < k) (hc : 0 ≤ c) (hlam : 0 < lam)
    (hu : |u| ≤ c * min (lam ^ (((m : ℝ) * delta - 1) / ((k : ℝ) - m))) 1)
    (ht : |t| ≤ r1 * lam ^ (-delta)) :
    lam * |u ^ (k - m) * t ^ m| ≤ c ^ (k - m) * r1 ^ m := by
  have hksub_pos : (0 : ℝ) < (k : ℝ) - m := sub_pos.mpr (by exact_mod_cast hmk)
  have hksub_cast : ((k - m : ℕ) : ℝ) = (k : ℝ) - m := Nat.cast_sub hmk.le
  have hu_le : |u| ≤ c * lam ^ (((m : ℝ) * delta - 1) / ((k : ℝ) - m)) :=
    hu.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hc)
  have hu_pow : |u ^ (k - m)| ≤ c ^ (k - m) * lam ^ ((m : ℝ) * delta - 1) := by
    rw [abs_pow]
    calc |u| ^ (k - m)
        ≤ (c * lam ^ (((m : ℝ) * delta - 1) / ((k : ℝ) - m))) ^ (k - m) :=
          pow_le_pow_left₀ (abs_nonneg u) hu_le (k - m)
      _ = c ^ (k - m) * (lam ^ (((m : ℝ) * delta - 1) / ((k : ℝ) - m))) ^ (k - m) :=
          mul_pow _ _ _
      _ = c ^ (k - m) * lam ^ ((m : ℝ) * delta - 1) := by
          rw [← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam.le, hksub_cast,
            div_mul_cancel₀ _ hksub_pos.ne']
  have ht_pow : |t ^ m| ≤ r1 ^ m * lam ^ (-delta * (m : ℝ)) := by
    rw [abs_pow]
    calc |t| ^ m
        ≤ (r1 * lam ^ (-delta)) ^ m := pow_le_pow_left₀ (abs_nonneg t) ht m
      _ = r1 ^ m * (lam ^ (-delta)) ^ m := mul_pow _ _ _
      _ = r1 ^ m * lam ^ (-delta * (m : ℝ)) := by
          rw [← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam.le]
  rw [abs_mul, ← mul_assoc]
  have hprod : |u ^ (k - m)| * |t ^ m| ≤
      (c ^ (k - m) * lam ^ ((m : ℝ) * delta - 1)) * (r1 ^ m * lam ^ (-delta * (m : ℝ))) :=
    mul_le_mul hu_pow ht_pow (abs_nonneg _) (by positivity)
  calc lam * |u ^ (k - m)| * |t ^ m|
      = lam * (|u ^ (k - m)| * |t ^ m|) := mul_assoc _ _ _
    _ ≤ lam * ((c ^ (k - m) * lam ^ ((m : ℝ) * delta - 1)) *
          (r1 ^ m * lam ^ (-delta * (m : ℝ)))) :=
        mul_le_mul_of_nonneg_left hprod hlam.le
    _ = (c ^ (k - m) * r1 ^ m) *
          (lam ^ (1 : ℝ) * lam ^ ((m : ℝ) * delta - 1) * lam ^ (-delta * (m : ℝ))) := by
        rw [Real.rpow_one]
        ring
    _ = c ^ (k - m) * r1 ^ m := by
        rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]
        have hexp : (1 : ℝ) + ((m : ℝ) * delta - 1) + -delta * (m : ℝ) = 0 := by ring
        rw [hexp, Real.rpow_zero, mul_one]

/-- First monomial phase bound $\lambda |x^{k - k_P} t^{k_P}| \le c^{k - k_P} r_1^{k_P}$ on
$\Omega_\lambda(\delta)$. -/
theorem knapp_phase_term1 {k kP kQ : ℕ} {r1 c lam delta x y t : ℝ}
    (hPk : kP < k) (hc : 0 ≤ c) (hlam : 0 < lam)
    (hxy : (x, y) ∈ knappOmega c k kP kQ lam delta)
    (ht : |t| ≤ r1 * lam ^ (-delta)) :
    lam * |x ^ (k - kP) * t ^ kP| ≤ c ^ (k - kP) * r1 ^ kP := by
  rw [knappOmega_def] at hxy
  have hx : |x| ≤ c * min (lam ^ (((kP : ℝ) * delta - 1) / ((k : ℝ) - kP))) 1 := by
    rw [← knappX_def]
    exact abs_le.mpr ⟨by linarith [hxy.1.1], hxy.1.2⟩
  exact monomial_phase_bound hPk hc hlam hx ht

/-- Second monomial phase bound $\lambda |y^{k - k_Q} t^{k_Q}| \le c^{k - k_Q} r_1^{k_Q}$ on
$\Omega_\lambda(\delta)$. -/
theorem knapp_phase_term2 {k kP kQ : ℕ} {r1 c lam delta x y t : ℝ}
    (hQk : kQ < k) (hc : 0 ≤ c) (hlam : 0 < lam)
    (hxy : (x, y) ∈ knappOmega c k kP kQ lam delta)
    (ht : |t| ≤ r1 * lam ^ (-delta)) :
    lam * |y ^ (k - kQ) * t ^ kQ| ≤ c ^ (k - kQ) * r1 ^ kQ := by
  rw [knappOmega_def] at hxy
  have hy : |y| ≤ c * min (lam ^ (((kQ : ℝ) * delta - 1) / ((k : ℝ) - kQ))) 1 := by
    rw [← knappY_def]
    exact abs_le.mpr ⟨by linarith [hxy.2.1], hxy.2.2⟩
  exact monomial_phase_bound hQk hc hlam hy ht

/-- Combined binomial phase bound
$\lambda |\Phi(x, y, t)| \le c^{k - k_P} r_1^{k_P} + c^{k - k_Q} r_1^{k_Q}$ on
$\Omega_\lambda(\delta) \times [-r_1 \lambda^{-\delta}, r_1 \lambda^{-\delta}]$. -/
theorem knapp_phase_bound {k kP kQ : ℕ} {r1 c lam delta x y t : ℝ}
    (hPQ : kP < kQ) (hQk : kQ < k) (hc : 0 ≤ c) (hlam : 0 < lam)
    (hxy : (x, y) ∈ knappOmega c k kP kQ lam delta)
    (ht : |t| ≤ r1 * lam ^ (-delta)) :
    lam * |binomialPhase k kP kQ x y t| ≤
      c ^ (k - kP) * r1 ^ kP + c ^ (k - kQ) * r1 ^ kQ := by
  rw [binomialPhase_def]
  calc lam * |x ^ (k - kP) * t ^ kP + y ^ (k - kQ) * t ^ kQ|
      ≤ lam * (|x ^ (k - kP) * t ^ kP| + |y ^ (k - kQ) * t ^ kQ|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hlam.le
    _ = lam * |x ^ (k - kP) * t ^ kP| + lam * |y ^ (k - kQ) * t ^ kQ| := mul_add _ _ _
    _ ≤ c ^ (k - kP) * r1 ^ kP + c ^ (k - kQ) * r1 ^ kQ :=
        add_le_add (knapp_phase_term1 (hPQ.trans hQk) hc hlam hxy ht)
          (knapp_phase_term2 hQk hc hlam hxy ht)

/-- Choice of small scales $r_1, c \in (0, r_0]$ making
$c^{k - k_P} r_1^{k_P} + c^{k - k_Q} r_1^{k_Q} \le \pi / 20$. -/
theorem exists_knapp_radii {k kP kQ : ℕ} {r0 : ℝ}
    (hk : 3 ≤ k) (hPQ : kP < kQ) (hQk : kQ < k) (hr0 : 0 < r0) (hr0_le : r0 ≤ 1) :
    ∃ r1 ∈ Set.Ioc (0 : ℝ) r0, ∃ c ∈ Set.Ioc (0 : ℝ) r0,
      c ^ (k - kP) * r1 ^ kP + c ^ (k - kQ) * r1 ^ kQ ≤ Real.pi / 20 := by
  refine ⟨r0 / 4, ⟨by linarith, by linarith⟩, r0 / 4, ⟨by linarith, by linarith⟩, ?_⟩
  have h1 : (r0 / 4) ^ (k - kP) * (r0 / 4) ^ kP = (r0 / 4) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel (hPQ.trans hQk).le]
  have h2 : (r0 / 4) ^ (k - kQ) * (r0 / 4) ^ kQ = (r0 / 4) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hQk.le]
  rw [h1, h2]
  have hle_quarter : r0 / 4 ≤ 1 / 4 := by linarith
  have hpow_k : (r0 / 4) ^ k ≤ (1 / 4 : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) hle_quarter k
  have hpow_3 : (1 / 4 : ℝ) ^ k ≤ (1 / 4 : ℝ) ^ 3 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hk
  linarith [Real.two_le_pi]

/-! ### Amplitude Normalization and Pointwise Oscillatory Lower Bound -/

/-- Unit complex phase normalizer $\overline{z} / |z|$ aligning $z \neq 0$ with the positive real
axis. -/
def ampUnitScalar (z : ℂ) : ℂ :=
  starRingEnd ℂ z / (‖z‖ : ℂ)

lemma ampUnitScalar_def (z : ℂ) : ampUnitScalar z = starRingEnd ℂ z / (‖z‖ : ℂ) := by
  rw [ampUnitScalar]

private lemma norm_ampUnitScalar {z : ℂ} (hz : z ≠ 0) : ‖ampUnitScalar z‖ = 1 := by
  rw [ampUnitScalar_def, norm_div, RingHomIsometric.norm_map, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.mpr hz)]

private lemma ampUnitScalar_mul_self {z : ℂ} (hz : z ≠ 0) :
    ampUnitScalar z * z = (‖z‖ : ℂ) := by
  have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  calc ampUnitScalar z * z
      = (z * starRingEnd ℂ z) / (‖z‖ : ℂ) := by rw [ampUnitScalar_def]; ring
    _ = (Complex.normSq z : ℂ) / (‖z‖ : ℂ) := by rw [Complex.mul_conj]
    _ = ((‖z‖ ^ 2 : ℝ) : ℂ) / (‖z‖ : ℂ) := by rw [Complex.normSq_eq_norm_sq]
    _ = (‖z‖ : ℂ) := by push_cast; field_simp

private lemma cos_pi_div_twenty_ge_half : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / 20) := by
  have hpi := Real.pi_pos
  have hanti : Real.cos (Real.pi / 3) ≤ Real.cos (Real.pi / 20) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ (by linarith)
  rwa [Real.cos_pi_div_three] at hanti

/-- Continuity sector around the origin: for continuous $a$ with $a(0, 0, 0) \neq 0$, there
exists $r_0 \in (0, 1]$ on $[-r_0, r_0]^3$ where $\mathrm{Re}(\overline{a(0)}/|a(0)| \cdot
a(x,y,t)) \ge |a(0)| / 2$ and every phase rotation $|\theta| \le \pi / 20$ keeps real part at
least $\cos(\pi / 20)\,|a(0)| / 2$. -/
theorem exists_amp_sector {a : ℝ × ℝ × ℝ → ℂ} (ha : Continuous a) (ha0 : a (0, 0, 0) ≠ 0) :
    ∃ r0 ∈ Set.Ioc (0 : ℝ) 1, ∀ x y t : ℝ, |x| ≤ r0 → |y| ≤ r0 → |t| ≤ r0 →
      ‖a (0, 0, 0)‖ / 2 ≤ (ampUnitScalar (a (0, 0, 0)) * a (x, y, t)).re ∧
      ∀ θ : ℝ, |θ| ≤ Real.pi / 20 →
        Real.cos (Real.pi / 20) * (‖a (0, 0, 0)‖ / 2) ≤
          (Complex.exp ((θ : ℂ) * Complex.I) *
            (ampUnitScalar (a (0, 0, 0)) * a (x, y, t))).re := by
  set M : ℝ := ‖a (0, 0, 0)‖
  have hM : 0 < M := norm_pos_iff.mpr ha0
  set u0 : ℂ := ampUnitScalar (a (0, 0, 0))
  have hcont : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ u0 * a p) (0, 0, 0) :=
    (continuous_const.mul ha).continuousAt
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont (M / 8) (by positivity)
  refine ⟨min (δ₀ / 2) 1, ⟨lt_min (by positivity) one_pos, min_le_right _ _⟩, ?_⟩
  intro x y t hx hy ht
  have hr0_lt : min (δ₀ / 2) 1 < δ₀ := (min_le_left _ _).trans_lt (by linarith)
  have hdist : dist (x, y, t) (0, 0, 0) < δ₀ := by
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact (max_le hx (max_le hy ht)).trans_lt hr0_lt
  have hclose : ‖u0 * a (x, y, t) - (M : ℂ)‖ < M / 8 := by
    have h1 := hδ₀ hdist
    rwa [Complex.dist_eq, ampUnitScalar_mul_self ha0] at h1
  set w : ℂ := u0 * a (x, y, t)
  have hu : (7 / 8) * M ≤ w.re := by
    have hre : |w.re - M| < M / 8 := by
      calc |w.re - M|
          = |(w - (M : ℂ)).re| := by simp
        _ ≤ ‖w - (M : ℂ)‖ := Complex.abs_re_le_norm _
        _ < M / 8 := hclose
    linarith [(abs_lt.mp hre).1]
  have hv : |w.im| ≤ M / 8 := by
    calc |w.im|
        = |(w - (M : ℂ)).im| := by simp
      _ ≤ ‖w - (M : ℂ)‖ := Complex.abs_im_le_norm _
      _ ≤ M / 8 := hclose.le
  refine ⟨by linarith, fun θ hθ ↦ ?_⟩
  have hexp_re : (Complex.exp ((θ : ℂ) * Complex.I) * w).re =
      Real.cos θ * w.re - Real.sin θ * w.im := by
    rw [Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_add]
  rw [hexp_re]
  have hpi := Real.pi_pos
  have hθ_le_pi : |θ| ≤ Real.pi := hθ.trans (by linarith)
  have hcos_ge : Real.cos (Real.pi / 20) ≤ Real.cos θ := by
    rw [← Real.cos_abs θ]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg θ, hθ_le_pi⟩ ⟨by positivity, by linarith⟩ hθ
  have hcos_half := cos_pi_div_twenty_ge_half
  have hsin_le : |Real.sin θ| ≤ 1 / 5 := by
    calc |Real.sin θ|
        ≤ |θ| := Real.abs_sin_le_abs
      _ ≤ Real.pi / 20 := hθ
      _ ≤ 1 / 5 := by linarith [Real.pi_le_four]
  have hsinv : Real.sin θ * w.im ≤ (1 / 40) * M := by
    calc Real.sin θ * w.im
        ≤ |Real.sin θ * w.im| := le_abs_self _
      _ = |Real.sin θ| * |w.im| := abs_mul _ _
      _ ≤ (1 / 5) * (M / 8) := mul_le_mul hsin_le hv (abs_nonneg _) (by positivity)
      _ = (1 / 40) * M := by ring
  have hcosu : Real.cos (Real.pi / 20) * ((7 / 8) * M) ≤ Real.cos θ * w.re :=
    mul_le_mul hcos_ge hu (by positivity) (by linarith)
  have hmargin : (1 / 2) * ((3 / 8) * M) ≤ Real.cos (Real.pi / 20) * ((3 / 8) * M) :=
    mul_le_mul_of_nonneg_right hcos_half (by positivity)
  linarith

/-- Pointwise oscillatory lower bound on $\Omega_\lambda(\delta)$: when phase oscillation is at
most $\pi / 20$ and the normalized amplitude satisfies the sector bound on $[-r_0, r_0]^3$, the
oscillatory integral of `knappTestFn` has norm at least
$\cos(\pi / 20) (|a(0, 0, 0)| / 2) (2 r_1) \lambda^{-\delta}$. -/
theorem knapp_pointwise_lower {k kP kQ : ℕ} {a : ℝ × ℝ × ℝ → ℂ} {r0 r1 c lam delta x y : ℝ}
    (hPQ : kP < kQ) (hQk : kQ < k) (ha : Continuous a) (ha0 : a (0, 0, 0) ≠ 0)
    (hr1 : 0 < r1) (hr1_r0 : r1 ≤ r0) (hc : 0 < c) (hc_r0 : c ≤ r0)
    (hdelta : 0 ≤ delta) (hlam : 2 ≤ lam)
    (hphase_rad : c ^ (k - kP) * r1 ^ kP + c ^ (k - kQ) * r1 ^ kQ ≤ Real.pi / 20)
    (hsector : ∀ u v t : ℝ, |u| ≤ r0 → |v| ≤ r0 → |t| ≤ r0 →
      ∀ θ : ℝ, |θ| ≤ Real.pi / 20 →
        Real.cos (Real.pi / 20) * (‖a (0, 0, 0)‖ / 2) ≤
          (Complex.exp ((θ : ℂ) * Complex.I) *
            (ampUnitScalar (a (0, 0, 0)) * a (u, v, t))).re)
    (hxy : (x, y) ∈ knappOmega c k kP kQ lam delta) :
    Real.cos (Real.pi / 20) * (‖a (0, 0, 0)‖ / 2) * (2 * r1) * lam ^ (-delta) ≤
      ‖binomialOscIntegral k kP kQ a lam (knappTestFn r1 lam delta) x y‖ := by
  have hlam_pos : 0 < lam := by linarith
  have hlam_ge_one : 1 ≤ lam := by linarith
  set R : ℝ := r1 * lam ^ (-delta)
  have hR_pos : 0 < R := mul_pos hr1 (Real.rpow_pos_of_pos hlam_pos (-delta))
  set I : Set ℝ := Set.Icc (-r1 * lam ^ (-delta)) (r1 * lam ^ (-delta))
  have hI_eq : I = Set.Icc (-R) R := by dsimp [I, R]; rw [neg_mul]
  set u0 : ℂ := ampUnitScalar (a (0, 0, 0))
  let g : ℝ → ℂ := fun t ↦
    Complex.exp (((lam * binomialPhase k kP kQ x y t : ℝ) : ℂ) * Complex.I) * a (x, y, t)
  have hg_cont : Continuous g := by
    have hph : Continuous (fun t : ℝ ↦ binomialPhase k kP kQ x y t) :=
      (continuous_binomialPhase k kP kQ).comp
        ((continuous_const : Continuous fun _ : ℝ ↦ (x, y)).prodMk continuous_id)
    have ha_t : Continuous (fun t : ℝ ↦ a (x, y, t)) :=
      ha.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul hph)).mul continuous_const)).mul ha_t
  have hg_int : IntegrableOn g I volume := hg_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hop_eq : binomialOscIntegral k kP kQ a lam (knappTestFn r1 lam delta) x y =
      ∫ t in I, g t := by
    rw [binomialOscIntegral_def]
    have hae : (fun t : ℝ ↦ g t * (knappTestFn r1 lam delta : ℝ → ℂ) t) =ᵐ[volume]
        I.indicator g := by
      filter_upwards [coeFn_knappTestFn r1 lam delta] with t ht
      rw [ht]
      change g t * I.indicator (fun _ ↦ (1 : ℂ)) t = I.indicator g t
      by_cases hmem : t ∈ I
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, mul_one]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Icc]
  have hnorm_eq : ‖binomialOscIntegral k kP kQ a lam (knappTestFn r1 lam delta) x y‖ =
      ‖u0 * binomialOscIntegral k kP kQ a lam (knappTestFn r1 lam delta) x y‖ := by
    rw [norm_mul, norm_ampUnitScalar ha0, one_mul]
  have hre_le : (∫ t in I, (u0 * g t).re) ≤
      ‖binomialOscIntegral k kP kQ a lam (knappTestFn r1 lam delta) x y‖ := by
    rw [hnorm_eq, hop_eq, ← integral_const_mul]
    have h1 := Complex.re_le_norm (∫ t in I, u0 * g t)
    rwa [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hg_int.const_mul u0)] at h1
  have hx_r0 : |x| ≤ r0 := by
    rw [knappOmega_def] at hxy
    have hx1 : |x| ≤ c * knappX k kP lam delta := abs_le.mpr ⟨by linarith [hxy.1.1], hxy.1.2⟩
    exact hx1.trans ((mul_le_of_le_one_right hc.le (knappX_le_one k kP lam delta)).trans hc_r0)
  have hy_r0 : |y| ≤ r0 := by
    rw [knappOmega_def] at hxy
    have hy1 : |y| ≤ c * knappY k kQ lam delta := abs_le.mpr ⟨by linarith [hxy.2.1], hxy.2.2⟩
    exact hy1.trans ((mul_le_of_le_one_right hc.le (knappY_le_one k kQ lam delta)).trans hc_r0)
  have hpt_lower : ∀ t ∈ I,
      Real.cos (Real.pi / 20) * (‖a (0, 0, 0)‖ / 2) ≤ (u0 * g t).re := by
    intro t ht
    rw [hI_eq] at ht
    have ht_R : |t| ≤ R := abs_le.mpr ht
    have ht_r0 : |t| ≤ r0 := by
      have hrpow_le : lam ^ (-delta) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hlam_ge_one (by linarith)
      exact ht_R.trans ((mul_le_of_le_one_right hr1.le hrpow_le).trans hr1_r0)
    have hθ : |lam * binomialPhase k kP kQ x y t| ≤ Real.pi / 20 := by
      rw [abs_mul, abs_of_pos hlam_pos]
      exact (knapp_phase_bound hPQ hQk hc.le hlam_pos hxy ht_R).trans hphase_rad
    have hmul_comm : u0 * g t =
        Complex.exp (((lam * binomialPhase k kP kQ x y t : ℝ) : ℂ) * Complex.I) *
          (u0 * a (x, y, t)) := by
      dsimp [g]; ring
    rw [hmul_comm]
    exact hsector x y t hx_r0 hy_r0 ht_r0 (lam * binomialPhase k kP kQ x y t) hθ
  have hint_re : IntegrableOn (fun t : ℝ ↦ (u0 * g t).re) I volume :=
    Complex.reCLM.integrable_comp (hg_int.const_mul u0)
  have hmono : (∫ _ in I, Real.cos (Real.pi / 20) * (‖a (0, 0, 0)‖ / 2)) ≤
      ∫ t in I, (u0 * g t).re :=
    setIntegral_mono_on (integrableOn_const (by rw [hI_eq]; exact measure_Icc_lt_top.ne))
      hint_re measurableSet_Icc hpt_lower
  have hconst_val : (∫ _ in I, Real.cos (Real.pi / 20) * (‖a (0, 0, 0)‖ / 2)) =
      Real.cos (Real.pi / 20) * (‖a (0, 0, 0)‖ / 2) * (2 * r1) * lam ^ (-delta) := by
    rw [setIntegral_const, hI_eq, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    dsimp [R]
    ring
  linarith

/-! ### Spatial Integration and Operator-Norm Lower Bound -/

/-- General $\delta \ge 0$ operator-norm lower bound: there exists $c' > 0$ independent of
$\delta$ and $\lambda$ such that
$c' \lambda^{-\delta / 2} \sqrt{X_\lambda(\delta) Y_\lambda(\delta)} \le \|T_\lambda\|_{2 \to 2}$
for all $\delta \ge 0$ and $\lambda \ge 2$. -/
theorem knapp_opNorm_lower_of_delta {k kP kQ : ℕ} {a : ℝ × ℝ × ℝ → ℂ}
    (hk : 3 ≤ k) (hPQ : kP < kQ) (hQk : kQ < k)
    (ha : Continuous a) (hsupp : HasCompactSupport a) (ha0 : a (0, 0, 0) ≠ 0) :
    ∃ c' > 0, ∀ delta ≥ 0, ∀ lam ≥ 2,
      c' * lam ^ (-delta / 2) * Real.sqrt (knappX k kP lam delta * knappY k kQ lam delta) ≤
        ‖binomialOscOp k kP kQ a lam ha hsupp‖ := by
  obtain ⟨r0, ⟨hr0_pos, hr0_le⟩, hamp⟩ := exists_amp_sector ha ha0
  obtain ⟨r1, ⟨hr1_pos, hr1_r0⟩, c, ⟨hc_pos, hc_r0⟩, hphase_rad⟩ :=
    exists_knapp_radii hk hPQ hQk hr0_pos hr0_le
  set c0 : ℝ := ‖a (0, 0, 0)‖ / 2
  have hc0_pos : 0 < c0 := div_pos (norm_pos_iff.mpr ha0) two_pos
  have hcos_pos : 0 < Real.cos (Real.pi / 20) :=
    lt_of_lt_of_le (by norm_num) cos_pi_div_twenty_ge_half
  set c' : ℝ := Real.cos (Real.pi / 20) * c0 * (2 * c) * Real.sqrt (2 * r1)
  refine ⟨c', by positivity, fun delta hdelta lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := by linarith
  let T := binomialOscOp k kP kQ a lam ha hsupp
  let f := knappTestFn r1 lam delta
  let Ω : Set (ℝ × ℝ) := knappOmega c k kP kQ lam delta
  have hΩ_meas : MeasurableSet Ω := by
    dsimp only [Ω]
    rw [knappOmega_def]
    exact measurableSet_Icc.prod measurableSet_Icc
  have hΩ_lt_top : volume Ω < ⊤ := by
    dsimp only [Ω]
    rw [knappOmega_def]
    exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hTf_sq : ‖T f‖ ^ 2 =
      ∫ p : ℝ × ℝ, ‖binomialOscIntegral k kP kQ a lam f p.1 p.2‖ ^ 2 ∂volume := by
    have h1 : (‖T f‖ ^ 2 : ℂ) = inner (𝕜 := ℂ) (T f) (T f) :=
      (inner_self_eq_norm_sq_to_K (T f)).symm
    rw [L2.inner_def] at h1
    have h2 : (fun p : ℝ × ℝ ↦
        inner (𝕜 := ℂ) ((T f : ℝ × ℝ → ℂ) p) ((T f : ℝ × ℝ → ℂ) p)) =ᵐ[volume]
        fun p : ℝ × ℝ ↦ ((‖binomialOscIntegral k kP kQ a lam f p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [coeFn_binomialOscOp k kP kQ a lam ha hsupp f] with p hp
      rw [hp, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have h3 : (∫ p : ℝ × ℝ, ((‖binomialOscIntegral k kP kQ a lam f p.1 p.2‖ ^ 2 : ℝ) : ℂ)) =
        ((∫ p : ℝ × ℝ, ‖binomialOscIntegral k kP kQ a lam f p.1 p.2‖ ^ 2 : ℝ) : ℂ) :=
      integral_ofReal
    rw [integral_congr_ae h2, h3, ← Complex.ofReal_pow] at h1
    exact Complex.ofReal_injective h1
  have hint_sq : Integrable
      (fun p : ℝ × ℝ ↦ ‖binomialOscIntegral k kP kQ a lam f p.1 p.2‖ ^ 2) volume := by
    have hmem_T : MemLp (fun p : ℝ × ℝ ↦ ‖(T f : ℝ × ℝ → ℂ) p‖) 2 volume := (Lp.memLp (T f)).norm
    have hint_T : Integrable (fun p : ℝ × ℝ ↦ ‖(T f : ℝ × ℝ → ℂ) p‖ ^ 2) volume := by
      simpa using hmem_T.integrable_sq
    refine hint_T.congr ?_
    filter_upwards [coeFn_binomialOscOp k kP kQ a lam ha hsupp f] with p hp
    rw [hp]
  set B : ℝ := Real.cos (Real.pi / 20) * c0 * (2 * r1) * lam ^ (-delta)
  have hB_nonneg : 0 ≤ B := by positivity
  have hpt_sq : ∀ p ∈ Ω, B ^ 2 ≤ ‖binomialOscIntegral k kP kQ a lam f p.1 p.2‖ ^ 2 := by
    intro p hp
    have hpt := knapp_pointwise_lower hPQ hQk ha ha0 hr1_pos hr1_r0 hc_pos hc_r0 hdelta hlam
      hphase_rad (fun u v t hu hv ht ↦ (hamp u v t hu hv ht).2) hp
    exact pow_le_pow_left₀ hB_nonneg hpt 2
  have hvol_B : (volume Ω).toReal * B ^ 2 ≤ ‖T f‖ ^ 2 := by
    have h1 : (∫ _ in Ω, B ^ 2 ∂volume) ≤
        ∫ p in Ω, ‖binomialOscIntegral k kP kQ a lam f p.1 p.2‖ ^ 2 ∂volume :=
      setIntegral_mono_on (integrableOn_const hΩ_lt_top.ne) hint_sq.integrableOn hΩ_meas hpt_sq
    have h2 : (∫ p in Ω, ‖binomialOscIntegral k kP kQ a lam f p.1 p.2‖ ^ 2 ∂volume) ≤
        ∫ p : ℝ × ℝ, ‖binomialOscIntegral k kP kQ a lam f p.1 p.2‖ ^ 2 ∂volume :=
      setIntegral_le_integral hint_sq (.of_forall fun _ ↦ sq_nonneg _)
    rw [setIntegral_const, Measure.real_def, smul_eq_mul] at h1
    linarith [hTf_sq]
  set X : ℝ := knappX k kP lam delta
  set Y : ℝ := knappY k kQ lam delta
  have hXY_nonneg : 0 ≤ X * Y :=
    mul_nonneg (knappX_pos k kP hlam_pos delta).le (knappY_pos k kQ hlam_pos delta).le
  set A : ℝ := (2 * c) * Real.sqrt (X * Y) * B
  have hA_nonneg : 0 ≤ A := by positivity
  have hA_sq : A ^ 2 = (volume Ω).toReal * B ^ 2 := by
    have hvol := volume_knappOmega hc_pos hlam_pos k kP kQ delta
    calc A ^ 2
        = (2 * c) ^ 2 * (Real.sqrt (X * Y)) ^ 2 * B ^ 2 := by dsimp [A]; ring
      _ = ((2 * c) ^ 2 * (X * Y)) * B ^ 2 := by rw [Real.sq_sqrt hXY_nonneg, mul_assoc]
      _ = (volume Ω).toReal * B ^ 2 := by rw [← hvol]
  have hA_le_Tf : A ≤ ‖T f‖ := by
    have hsq : A ^ 2 ≤ ‖T f‖ ^ 2 := hA_sq ▸ hvol_B
    nlinarith [norm_nonneg (T f)]
  have hf_norm : ‖f‖ = Real.sqrt (2 * r1) * lam ^ (-delta / 2) :=
    norm_knappTestFn hr1_pos hlam_pos delta
  have hf_pos : 0 < ‖f‖ := by rw [hf_norm]; positivity
  have hA_fac : A = (c' * lam ^ (-delta / 2) * Real.sqrt (X * Y)) * ‖f‖ := by
    rw [hf_norm]
    have hsqrt_sq : Real.sqrt (2 * r1) * Real.sqrt (2 * r1) = 2 * r1 :=
      Real.mul_self_sqrt (by positivity)
    have hrpow_sq : lam ^ (-delta / 2) * lam ^ (-delta / 2) = lam ^ (-delta) := by
      rw [← Real.rpow_add hlam_pos]
      congr 1
      ring
    calc A
        = (2 * c) * Real.sqrt (X * Y) *
            (Real.cos (Real.pi / 20) * c0 * (Real.sqrt (2 * r1) * Real.sqrt (2 * r1)) *
              (lam ^ (-delta / 2) * lam ^ (-delta / 2))) := by
          dsimp [A, B]
          rw [hsqrt_sq, hrpow_sq]
      _ = (c' * lam ^ (-delta / 2) * Real.sqrt (X * Y)) *
            (Real.sqrt (2 * r1) * lam ^ (-delta / 2)) := by
          dsimp [c']
          ring
  have hmul_le : (c' * lam ^ (-delta / 2) * Real.sqrt (X * Y)) * ‖f‖ ≤ ‖T‖ * ‖f‖ :=
    (hA_fac ▸ hA_le_Tf).trans (T.le_opNorm f)
  exact le_of_mul_le_mul_right hmul_le hf_pos

/-! ### Scaling Regime Evaluations and Sharp Power-Decay Lower Bound -/

private lemma sqrt_rpow_eq {lam : ℝ} (hlam : 0 < lam) (u : ℝ) :
    Real.sqrt (lam ^ u) = lam ^ (u / 2) := by
  have heq : lam ^ u = (lam ^ (u / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    congr 1
    ring
  rw [heq, Real.sqrt_sq (Real.rpow_pos_of_pos hlam _).le]

/-- Small-$\delta$ Knapp scale identity: for $0 \le \delta \le 1 / k_Q$ and $\lambda \ge 1$,
$\lambda^{-\delta / 2} \sqrt{X_\lambda(\delta) Y_\lambda(\delta)} =
\lambda^{-\rho_1 - (\delta / 2)(1 - k_P / (k - k_P) - k_Q / (k - k_Q))}$. -/
theorem knapp_factor_case1 {k kP kQ : ℕ} {lam delta : ℝ}
    (hPQ : kP < kQ) (hQk : kQ < k) (hlam : 1 ≤ lam)
    (hdelta_lo : 0 ≤ delta) (hdelta_hi : delta ≤ 1 / (kQ : ℝ)) :
    lam ^ (-delta / 2) * Real.sqrt (knappX k kP lam delta * knappY k kQ lam delta) =
      lam ^ (-rho1 k kP kQ -
        (delta / 2) * (1 - (kP : ℝ) / ((k : ℝ) - kP) - (kQ : ℝ) / ((k : ℝ) - kQ))) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hkQ_pos : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  have hkP_sub : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ.trans hQk)
  have hkQ_sub : (0 : ℝ) < (k : ℝ) - kQ := sub_pos.mpr (by exact_mod_cast hQk)
  have hkQ_mul : (kQ : ℝ) * delta ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hdelta_hi hkQ_pos.le
    rwa [mul_one_div_cancel hkQ_pos.ne'] at this
  have hkP_mul : (kP : ℝ) * delta ≤ 1 := by
    have hPQ_r : (kP : ℝ) ≤ kQ := by exact_mod_cast hPQ.le
    exact (mul_le_mul_of_nonneg_right hPQ_r hdelta_lo).trans hkQ_mul
  have heX : ((kP : ℝ) * delta - 1) / ((k : ℝ) - kP) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hkP_sub.le
  have heY : ((kQ : ℝ) * delta - 1) / ((k : ℝ) - kQ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hkQ_sub.le
  have hX : knappX k kP lam delta = lam ^ (((kP : ℝ) * delta - 1) / ((k : ℝ) - kP)) := by
    rw [knappX_def]
    exact min_eq_left (Real.rpow_le_one_of_one_le_of_nonpos hlam heX)
  have hY : knappY k kQ lam delta = lam ^ (((kQ : ℝ) * delta - 1) / ((k : ℝ) - kQ)) := by
    rw [knappY_def]
    exact min_eq_left (Real.rpow_le_one_of_one_le_of_nonpos hlam heY)
  rw [hX, hY, ← Real.rpow_add hlam_pos, sqrt_rpow_eq hlam_pos, ← Real.rpow_add hlam_pos, rho1_def]
  congr 1
  field_simp
  ring

/-- Intermediate-$\delta$ Knapp scale identity: for $1 / k_Q \le \delta \le 1 / k_P$ and
$\lambda \ge 1$,
$\lambda^{-\delta / 2} \sqrt{X_\lambda(\delta) Y_\lambda(\delta)} =
\lambda^{-1 / (2(k - k_P)) - (\delta / 2)(1 - k_P / (k - k_P))}$. -/
theorem knapp_factor_case2 {k kP kQ : ℕ} {lam delta : ℝ}
    (hkP : 1 ≤ kP) (hPQ : kP < kQ) (hQk : kQ < k) (hlam : 1 ≤ lam)
    (hdelta_lo : 1 / (kQ : ℝ) ≤ delta) (hdelta_hi : delta ≤ 1 / (kP : ℝ)) :
    lam ^ (-delta / 2) * Real.sqrt (knappX k kP lam delta * knappY k kQ lam delta) =
      lam ^ (-1 / (2 * ((k : ℝ) - kP)) - (delta / 2) * (1 - (kP : ℝ) / ((k : ℝ) - kP))) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hkP_pos : (0 : ℝ) < kP := by exact_mod_cast hkP
  have hkQ_pos : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  have hkP_sub : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ.trans hQk)
  have hkQ_sub : (0 : ℝ) < (k : ℝ) - kQ := sub_pos.mpr (by exact_mod_cast hQk)
  have hkP_mul : (kP : ℝ) * delta ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hdelta_hi hkP_pos.le
    rwa [mul_one_div_cancel hkP_pos.ne'] at this
  have hkQ_mul : 1 ≤ (kQ : ℝ) * delta := by
    have := mul_le_mul_of_nonneg_left hdelta_lo hkQ_pos.le
    rwa [mul_one_div_cancel hkQ_pos.ne'] at this
  have heX : ((kP : ℝ) * delta - 1) / ((k : ℝ) - kP) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hkP_sub.le
  have heY : 0 ≤ ((kQ : ℝ) * delta - 1) / ((k : ℝ) - kQ) :=
    div_nonneg (by linarith) hkQ_sub.le
  have hX : knappX k kP lam delta = lam ^ (((kP : ℝ) * delta - 1) / ((k : ℝ) - kP)) := by
    rw [knappX_def]
    exact min_eq_left (Real.rpow_le_one_of_one_le_of_nonpos hlam heX)
  have hY : knappY k kQ lam delta = 1 := by
    rw [knappY_def]
    exact min_eq_right (Real.one_le_rpow hlam heY)
  rw [hX, hY, mul_one, sqrt_rpow_eq hlam_pos, ← Real.rpow_add hlam_pos]
  congr 1
  field_simp
  ring

/-- Large-$\delta$ Knapp scale identity: for $\delta \ge 1 / k_P$ and $\lambda \ge 1$,
$X_\lambda(\delta) = Y_\lambda(\delta) = 1$ and
$\lambda^{-\delta / 2} \sqrt{X_\lambda(\delta) Y_\lambda(\delta)} = \lambda^{-\delta / 2}$. -/
theorem knapp_factor_case3 {k kP kQ : ℕ} {lam delta : ℝ}
    (hkP : 1 ≤ kP) (hPQ : kP < kQ) (hQk : kQ < k) (hlam : 1 ≤ lam)
    (hdelta_lo : 1 / (kP : ℝ) ≤ delta) :
    lam ^ (-delta / 2) * Real.sqrt (knappX k kP lam delta * knappY k kQ lam delta) =
      lam ^ (-delta / 2) := by
  have hkP_pos : (0 : ℝ) < kP := by exact_mod_cast hkP
  have hkP_sub : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ.trans hQk)
  have hkQ_sub : (0 : ℝ) < (k : ℝ) - kQ := sub_pos.mpr (by exact_mod_cast hQk)
  have hdelta_nonneg : 0 ≤ delta := (by positivity : (0 : ℝ) ≤ 1 / kP).trans hdelta_lo
  have hkP_mul : 1 ≤ (kP : ℝ) * delta := by
    have := mul_le_mul_of_nonneg_left hdelta_lo hkP_pos.le
    rwa [mul_one_div_cancel hkP_pos.ne'] at this
  have hkQ_mul : 1 ≤ (kQ : ℝ) * delta := by
    have hPQ_r : (kP : ℝ) ≤ kQ := by exact_mod_cast hPQ.le
    exact hkP_mul.trans (mul_le_mul_of_nonneg_right hPQ_r hdelta_nonneg)
  have heX : 0 ≤ ((kP : ℝ) * delta - 1) / ((k : ℝ) - kP) :=
    div_nonneg (by linarith) hkP_sub.le
  have heY : 0 ≤ ((kQ : ℝ) * delta - 1) / ((k : ℝ) - kQ) :=
    div_nonneg (by linarith) hkQ_sub.le
  have hX : knappX k kP lam delta = 1 := by
    rw [knappX_def]
    exact min_eq_right (Real.one_le_rpow hlam heX)
  have hY : knappY k kQ lam delta = 1 := by
    rw [knappY_def]
    exact min_eq_right (Real.one_le_rpow hlam heY)
  rw [hX, hY, mul_one, Real.sqrt_one, mul_one]

/-- Endpoint $\delta = 0$ scale identity giving exponent $-\rho_1$. -/
theorem knapp_factor_at_zero {k kP kQ : ℕ} {lam : ℝ}
    (hPQ : kP < kQ) (hQk : kQ < k) (hlam : 1 ≤ lam) :
    lam ^ (-(0 : ℝ) / 2) * Real.sqrt (knappX k kP lam 0 * knappY k kQ lam 0) =
      lam ^ (-rho1 k kP kQ) := by
  rw [knapp_factor_case1 hPQ hQk hlam le_rfl (by positivity)]
  congr 1
  ring

/-- Endpoint $\delta = 1 / k_Q$ scale identity giving exponent $-\rho_2$. -/
theorem knapp_factor_at_inv_kQ {k kP kQ : ℕ} {lam : ℝ}
    (hkP : 1 ≤ kP) (hPQ : kP < kQ) (hQk : kQ < k) (hlam : 1 ≤ lam) :
    lam ^ (-(1 / (kQ : ℝ)) / 2) *
        Real.sqrt (knappX k kP lam (1 / (kQ : ℝ)) * knappY k kQ lam (1 / (kQ : ℝ))) =
      lam ^ (-rho2 k kP kQ) := by
  have hle : 1 / (kQ : ℝ) ≤ 1 / (kP : ℝ) := by
    have hkP_pos : (0 : ℝ) < kP := by exact_mod_cast hkP
    have hPQ_r : (kP : ℝ) ≤ kQ := by exact_mod_cast hPQ.le
    exact one_div_le_one_div_of_le hkP_pos hPQ_r
  rw [knapp_factor_case2 hkP hPQ hQk hlam le_rfl hle, rho2_def]
  congr 1
  ring

/-- Endpoint $\delta = 1 / k_P$ scale identity giving exponent $-\rho_3$. -/
theorem knapp_factor_at_inv_kP {k kP kQ : ℕ} {lam : ℝ}
    (hkP : 1 ≤ kP) (hPQ : kP < kQ) (hQk : kQ < k) (hlam : 1 ≤ lam) :
    lam ^ (-(1 / (kP : ℝ)) / 2) *
        Real.sqrt (knappX k kP lam (1 / (kP : ℝ)) * knappY k kQ lam (1 / (kP : ℝ))) =
      lam ^ (-rho3 kP) := by
  rw [knapp_factor_case3 hkP hPQ hQk hlam le_rfl, rho3_def]
  congr 1
  ring

/-- Sharp power-decay lower bound: for $k \ge 3$, $1 \le k_P < k_Q < k$, and continuous compactly
supported amplitude $a$ satisfying $a(0, 0, 0) \neq 0$, there exists $c > 0$ such that
$c\,\lambda^{-\rho_*} \le \|T_\lambda\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R}^2)}$ for all
$\lambda \ge 2$. -/
theorem lowerBound_main {k kP kQ : ℕ} {a : ℝ × ℝ × ℝ → ℂ}
    (hk : 3 ≤ k) (hkP : 1 ≤ kP) (hPQ : kP < kQ) (hQk : kQ < k)
    (ha : Continuous a) (hsupp : HasCompactSupport a) (ha0 : a (0, 0, 0) ≠ 0) :
    ∃ c > 0, ∀ lam ≥ 2,
      c * lam ^ (-rhoStar k kP kQ) ≤ ‖binomialOscOp k kP kQ a lam ha hsupp‖ := by
  obtain ⟨c', hc'_pos, hop⟩ := knapp_opNorm_lower_of_delta hk hPQ hQk ha hsupp ha0
  refine ⟨c', hc'_pos, fun lam hlam ↦ ?_⟩
  have hlam1 : 1 ≤ lam := by linarith
  have h1 : c' * lam ^ (-rho1 k kP kQ) ≤ ‖binomialOscOp k kP kQ a lam ha hsupp‖ := by
    have h := hop 0 le_rfl lam hlam
    rwa [mul_assoc, knapp_factor_at_zero hPQ hQk hlam1] at h
  have h2 : c' * lam ^ (-rho2 k kP kQ) ≤ ‖binomialOscOp k kP kQ a lam ha hsupp‖ := by
    have h := hop (1 / (kQ : ℝ)) (by positivity) lam hlam
    rwa [mul_assoc, knapp_factor_at_inv_kQ hkP hPQ hQk hlam1] at h
  have h3 : c' * lam ^ (-rho3 kP) ≤ ‖binomialOscOp k kP kQ a lam ha hsupp‖ := by
    have h := hop (1 / (kP : ℝ)) (by positivity) lam hlam
    rwa [mul_assoc, knapp_factor_at_inv_kP hkP hPQ hQk hlam1] at h
  rw [rhoStar_def]
  rcases min_choice (rho1 k kP kQ) (min (rho2 k kP kQ) (rho3 kP)) with hr1 | hr23
  · rwa [hr1]
  · rw [hr23]
    rcases min_choice (rho2 k kP kQ) (rho3 kP) with hr2 | hr3
    · rwa [hr2]
    · rwa [hr3]

/-- Existential threshold form of the sharp power-decay lower bound, witnessing $\lambda_1 = 2$
such that $c\,\lambda^{-\rho_*} \le \|T_\lambda\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R}^2)}$ for all
$\lambda \ge \lambda_1$. -/
theorem lowerBound_exists_lam1 {k kP kQ : ℕ} {a : ℝ × ℝ × ℝ → ℂ}
    (hk : 3 ≤ k) (hkP : 1 ≤ kP) (hPQ : kP < kQ) (hQk : kQ < k)
    (ha : Continuous a) (hsupp : HasCompactSupport a) (ha0 : a (0, 0, 0) ≠ 0) :
    ∃ c > 0, ∃ lam1 ≥ 2, ∀ lam ≥ lam1,
      c * lam ^ (-rhoStar k kP kQ) ≤ ‖binomialOscOp k kP kQ a lam ha hsupp‖ := by
  obtain ⟨c, hc_pos, hbound⟩ := lowerBound_main hk hkP hPQ hQk ha hsupp ha0
  exact ⟨c, hc_pos, 2, le_rfl, fun lam hlam ↦ hbound lam hlam⟩

end Papers.arxiv_2608_08683
