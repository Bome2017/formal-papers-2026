module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Dou, Yunyun Hu, and Keqing Peng,
   "Classification of solutions to the Liouville equation with a nonlinear Robin boundary
   condition on the unit disk", arXiv:2609.12847, https://arxiv.org/abs/2609.12847. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Fourier.Decay

/-!
# Scalar Outer Factor on the Unit Disk

Given a smooth positive function $F : \mathbb{S}^1 \to (0, \infty)$ represented by the restriction
of $F : \mathbb{C} \to \mathbb{R}$ to the unit circle `Metric.sphere (0 : ℂ) 1`, this module
constructs the canonical scalar outer logarithm $h$ (`Papers.arxiv_2609_12847.outerLog`) and
scalar outer factor $g = e^h$ (`Papers.arxiv_2609_12847.outerFactor`) on the closed unit disk,
proves their boundary and regularity properties in $A^\infty(\mathbb{D}) =
\mathcal{O}(\mathbb{D}) \cap C^\infty(\overline{\mathbb{D}})$, establishes uniqueness of $g$, and
derives the Taylor and boundary Euler-derivative identities needed for the projective outer-factor
ODE analysis.

## Main declarations

- `Papers.arxiv_2609_12847.outerLogFourierCoeff`,
  `Papers.arxiv_2609_12847.conj_outerLogFourierCoeff`:
  Fourier coefficients $\ell_k = \frac{1}{2\pi}\int_0^{2\pi} \log F(e^{it})\,e^{-ikt}\,dt$ of
  $\log F(e^{it})$ and their conjugate symmetry $\overline{\ell_k} = \ell_{-k}$.
- `Papers.arxiv_2609_12847.outerLogIntegral`: Herglotz--Schwarz integral representation
  $\frac{1}{4\pi}\int_0^{2\pi} \frac{e^{it}+z}{e^{it}-z}\log F(e^{it})\,dt$.
- `Papers.arxiv_2609_12847.outerLog`: power-series outer logarithm
  $h(z) = \frac{\ell_0}{2} + \sum_{n=0}^\infty \ell_{n+1} z^{n+1}$.
- `Papers.arxiv_2609_12847.outerFactor`: scalar outer factor $g(z) = \exp(h(z))$.
- `Papers.arxiv_2609_12847.exists_abs_pow_mul_norm_outerLogFourierCoeff_le`,
  `Papers.arxiv_2609_12847.summable_norm_outerLogFourierCoeff_mul_pow`,
  `Papers.arxiv_2609_12847.summable_outerLogFourierCoeff`: rapid decay $|k|^m \|\ell_k\| \le C$
  and summability of the Fourier coefficients.
- `Papers.arxiv_2609_12847.outerLog_eq_outerLogIntegral`: agreement of the power-series and
  Herglotz--Schwarz integral formulas on `Metric.ball (0 : ℂ) 1`.
- `Papers.arxiv_2609_12847.contDiffOn_complex_outerLog`,
  `Papers.arxiv_2609_12847.differentiableOn_outerLog`,
  `Papers.arxiv_2609_12847.contDiffOn_outerLog`,
  `Papers.arxiv_2609_12847.differentiableOn_outerFactor`,
  `Papers.arxiv_2609_12847.contDiffOn_outerFactor`: membership $h, g \in A^\infty(\mathbb{D})$.
- `Papers.arxiv_2609_12847.re_outerLog_on_sphere`,
  `Papers.arxiv_2609_12847.norm_sq_outerFactor_on_sphere`: boundary identities
  $\mathrm{Re}\,h = \frac{1}{2}\log F$ and $|g|^2 = F$ on `Metric.sphere (0 : ℂ) 1`.
- `Papers.arxiv_2609_12847.outerFactor_unique`,
  `Papers.arxiv_2609_12847.outer_factor_exists_unique`,
  `Papers.arxiv_2609_12847.outerFactor_const`: existence, uniqueness, and constant-weight
  specialization of the smooth positive-at-$0$ nonvanishing outer factor on $\overline{\mathbb{D}}$.
- `Papers.arxiv_2609_12847.fderivWithin_real_outerLog_apply_one`,
  `Papers.arxiv_2609_12847.fderivWithin_real_outerLog_eq_deriv_on_ball`,
  `Papers.arxiv_2609_12847.diffContOnCl_eulerDeriv_outerLog`,
  `Papers.arxiv_2609_12847.im_eulerDeriv_outerLog_on_sphere`: Euler-derivative regularity and
  boundary identity $\mathrm{Im}(e^{i\theta}\,\partial_z h(e^{i\theta})) =
  -\frac{1}{2}\frac{\dot{F}}{F}$.
- `Papers.arxiv_2609_12847.outerLog_hasSum_ball`,
  `Papers.arxiv_2609_12847.deriv_outerLog_zero`,
  `Papers.arxiv_2609_12847.deriv_outerFactor_eq`: Taylor expansion and complex derivative formulas
  for $h$ and $g$ on `Metric.ball (0 : ℂ) 1`.

## Source correspondence

- `arXiv:2609.12847`, Section 2.2 ("The outer factor and Hardy equation"):
  - Equation `\eqref{g-def}`: `Papers.arxiv_2609_12847.outerLogIntegral`,
    `Papers.arxiv_2609_12847.outerLog`, `Papers.arxiv_2609_12847.outerFactor`, and
    `Papers.arxiv_2609_12847.outerLog_eq_outerLogIntegral`.
  - Lemma 2.6 (`\label{outer-factor}`, `\eqref{h-g-propertity}`, `\eqref{Re-h-Fourier}`):
    `Papers.arxiv_2609_12847.differentiableOn_outerLog`,
    `Papers.arxiv_2609_12847.contDiffOn_outerLog`,
    `Papers.arxiv_2609_12847.differentiableOn_outerFactor`,
    `Papers.arxiv_2609_12847.contDiffOn_outerFactor`,
    `Papers.arxiv_2609_12847.outerLog_zero_im`,
    `Papers.arxiv_2609_12847.outerFactor_zero_im`,
    `Papers.arxiv_2609_12847.outerFactor_zero_re_pos`,
    `Papers.arxiv_2609_12847.outerFactor_ne_zero`,
    `Papers.arxiv_2609_12847.re_outerLog_on_sphere`,
    `Papers.arxiv_2609_12847.norm_sq_outerFactor_on_sphere`,
    `Papers.arxiv_2609_12847.outerFactor_unique`, and
    `Papers.arxiv_2609_12847.outer_factor_exists_unique`.
  - Proposition 2.7 boundary and Taylor preparation:
    `Papers.arxiv_2609_12847.im_eulerDeriv_outerLog_on_sphere`,
    `Papers.arxiv_2609_12847.outerLog_hasSum_ball`,
    `Papers.arxiv_2609_12847.deriv_outerLog_zero`, and
    `Papers.arxiv_2609_12847.deriv_outerFactor_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval Real

namespace Papers.arxiv_2609_12847

/-! ### Definitions and basic algebraic properties -/

/-- The $k$-th Fourier coefficient
$\ell_k = (2\pi)^{-1} \int_0^{2\pi} \log F(e^{it})\,e^{-ikt}\,dt$ of $\log F$ along the unit
circle. -/
def outerLogFourierCoeff (F : ℂ → ℝ) (k : ℤ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
    (Real.log (F (Complex.exp (Complex.I * t))) : ℂ) * Complex.exp (-(k : ℂ) * Complex.I * t)

theorem outerLogFourierCoeff_def (F : ℂ → ℝ) (k : ℤ) :
    outerLogFourierCoeff F k =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.log (F (Complex.exp (Complex.I * t))) : ℂ) *
          Complex.exp (-(k : ℂ) * Complex.I * t) := by rfl

/-- The Herglotz--Schwarz integral
$(4\pi)^{-1} \int_0^{2\pi} \frac{e^{it}+z}{e^{it}-z} \log F(e^{it})\,dt$ defining the outer
logarithm on the open unit disk. -/
def outerLogIntegral (F : ℂ → ℝ) (z : ℂ) : ℂ :=
  (4 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
    ((Complex.exp (Complex.I * t) + z) / (Complex.exp (Complex.I * t) - z)) *
      (Real.log (F (Complex.exp (Complex.I * t))) : ℂ)

theorem outerLogIntegral_def (F : ℂ → ℝ) (z : ℂ) :
    outerLogIntegral F z =
      (4 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((Complex.exp (Complex.I * t) + z) / (Complex.exp (Complex.I * t) - z)) *
          (Real.log (F (Complex.exp (Complex.I * t))) : ℂ) := by rfl

/-- The scalar outer logarithm $h(z) = \frac{\ell_0}{2} + \sum_{n=0}^\infty \ell_{n+1} z^{n+1}$
associated with a boundary weight $F : \mathbb{C} \to \mathbb{R}$. -/
def outerLog (F : ℂ → ℝ) (z : ℂ) : ℂ :=
  outerLogFourierCoeff F 0 / 2 + ∑' n : ℕ, outerLogFourierCoeff F (n + 1 : ℕ) * z ^ (n + 1)

theorem outerLog_def (F : ℂ → ℝ) (z : ℂ) :
    outerLog F z = outerLogFourierCoeff F 0 / 2 +
      ∑' n : ℕ, outerLogFourierCoeff F (n + 1 : ℕ) * z ^ (n + 1) := by rfl

/-- The scalar outer factor $g(z) = \exp(h(z))$ associated with $F : \mathbb{C} \to \mathbb{R}$. -/
def outerFactor (F : ℂ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp (outerLog F z)

theorem outerFactor_def (F : ℂ → ℝ) (z : ℂ) :
    outerFactor F z = Complex.exp (outerLog F z) := by rfl

@[simp]
theorem outerLog_zero (F : ℂ → ℝ) : outerLog F 0 = outerLogFourierCoeff F 0 / 2 := by
  simp [outerLog]

/-- Conjugate symmetry $\overline{\ell_k} = \ell_{-k}$ of the Fourier coefficients of the
real-valued function $t \mapsto \log F(e^{it})$. -/
theorem conj_outerLogFourierCoeff (F : ℂ → ℝ) (k : ℤ) :
    starRingEnd ℂ (outerLogFourierCoeff F k) = outerLogFourierCoeff F (-k) := by
  rw [outerLogFourierCoeff_def, outerLogFourierCoeff_def, map_mul,
    ← intervalIntegral.intervalIntegral_conj]
  congr 1
  · rw [map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp [mul_assoc]

@[simp]
theorem im_outerLogFourierCoeff_zero (F : ℂ → ℝ) : (outerLogFourierCoeff F 0).im = 0 := by
  have h := congr_arg Complex.im (conj_outerLogFourierCoeff F 0)
  simp only [Complex.conj_im, neg_zero] at h
  linarith

/-- The imaginary part of the outer logarithm vanishes at the origin. -/
theorem outerLog_zero_im (F : ℂ → ℝ) : (outerLog F 0).im = 0 := by
  simp [outerLog_zero]

/-- The imaginary part of the outer factor vanishes at the origin. -/
@[simp]
theorem outerFactor_zero_im (F : ℂ → ℝ) : (outerFactor F 0).im = 0 := by
  rw [outerFactor_def, Complex.exp_im, outerLog_zero_im, Real.sin_zero, mul_zero]

/-- The real part of the outer factor at the origin is strictly positive. -/
theorem outerFactor_zero_re_pos (F : ℂ → ℝ) : 0 < (outerFactor F 0).re := by
  rw [outerFactor_def, Complex.exp_re, outerLog_zero_im, Real.cos_zero, mul_one]
  exact Real.exp_pos _

/-- The outer factor is everywhere nonvanishing on the closed unit disk. -/
theorem outerFactor_ne_zero (F : ℂ → ℝ) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, outerFactor F z ≠ 0 :=
  fun _ _ ↦ Complex.exp_ne_zero _

/-! ### Rapidly decaying power series on the closed unit disk -/

/-- Rapid (super-polynomial) decay of a sequence of complex Taylor coefficients. -/
def RapidDecay (c : ℕ → ℂ) : Prop :=
  ∀ k : ℕ, Summable fun n : ℕ ↦ ‖c n‖ * (n : ℝ) ^ k

/-- Definitional unfolding of `RapidDecay`. -/
theorem rapidDecay_def (c : ℕ → ℂ) :
    RapidDecay c ↔ ∀ k : ℕ, Summable fun n : ℕ ↦ ‖c n‖ * (n : ℝ) ^ k := by rfl

/-- Characterization of `RapidDecay`. -/
@[simp]
theorem rapidDecay_iff {c : ℕ → ℂ} :
    RapidDecay c ↔ ∀ k : ℕ, Summable fun n : ℕ ↦ ‖c n‖ * (n : ℝ) ^ k := by rfl

/-- Sum of the complex power series `∑' n, c n * z ^ n`. -/
def powerSeriesSum (c : ℕ → ℂ) (z : ℂ) : ℂ := ∑' n : ℕ, c n * z ^ n

/-- Definitional unfolding of `powerSeriesSum`. -/
theorem powerSeriesSum_def (c : ℕ → ℂ) (z : ℂ) :
    powerSeriesSum c z = ∑' n : ℕ, c n * z ^ n := by rfl

/-- Evaluation of `powerSeriesSum` at `0`. -/
@[simp]
theorem powerSeriesSum_zero (c : ℕ → ℂ) : powerSeriesSum c 0 = c 0 := by
  rw [powerSeriesSum_def, tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
  simp

private def derivCoeff (c : ℕ → ℂ) (n : ℕ) : ℂ := ((n + 1 : ℕ) : ℂ) * c (n + 1)

private lemma uniqueDiffOn_real_closedUnitBall :
    UniqueDiffOn ℝ (Metric.closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)⟩

private lemma uniqueDiffOn_complex_closedUnitBall :
    UniqueDiffOn ℂ (Metric.closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_real_closedUnitBall.mono_field

private lemma RapidDecay.of_derivCoeff {c : ℕ → ℂ} (hc : RapidDecay c) :
    RapidDecay (derivCoeff c) := by
  intro k
  have hshift : Summable fun n : ℕ ↦ ‖c (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ (k + 1) :=
    (summable_nat_add_iff 1).2 (hc (k + 1))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hshift
  simp only [derivCoeff, norm_mul, Complex.norm_natCast]
  have hpow : (n : ℝ) ^ k ≤ ((n + 1 : ℕ) : ℝ) ^ k := by gcongr; exact_mod_cast Nat.le_succ n
  calc ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ * (n : ℝ) ^ k
      ≤ ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ k := by gcongr
    _ = ‖c (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ (k + 1) := by rw [pow_succ']; ring

private lemma RapidDecay.summable_mul_pow {c : ℕ → ℂ} (hc : RapidDecay c) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : Summable fun n : ℕ ↦ c n * z ^ n := by
  have hzca : ‖z‖ ≤ 1 := by simpa using hz
  refine Summable.of_norm_bounded (hc 0) fun n ↦ ?_
  simpa only [norm_mul, norm_pow, pow_zero, mul_one] using
    mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hzca) (norm_nonneg (c n))

private lemma norm_pow_sub_linear_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (m : ℕ) :
    ‖w ^ (m + 1) - z ^ (m + 1) - ((m + 1 : ℕ) : ℂ) * z ^ m * (w - z)‖ ≤
      (m : ℝ) ^ 2 * ‖w - z‖ ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hid : w ^ (m + 2) - z ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * z ^ (m + 1) * (w - z) =
        w * (w ^ (m + 1) - z ^ (m + 1) - ((m + 1 : ℕ) : ℂ) * z ^ m * (w - z)) +
          ((m + 1 : ℕ) : ℂ) * z ^ m * (w - z) ^ 2 := by push_cast; ring
    rw [hid]
    have h1 : ‖w * (w ^ (m + 1) - z ^ (m + 1) - ((m + 1 : ℕ) : ℂ) * z ^ m * (w - z))‖ ≤
        (m : ℝ) ^ 2 * ‖w - z‖ ^ 2 := by
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul hw ih (norm_nonneg _) zero_le_one
    have h2 : ‖((m + 1 : ℕ) : ℂ) * z ^ m * (w - z) ^ 2‖ ≤
        ((m + 1 : ℕ) : ℝ) * ‖w - z‖ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
      have hzm : ‖z‖ ^ m ≤ (1 : ℝ) := pow_le_one₀ (norm_nonneg z) hz
      calc ((m + 1 : ℕ) : ℝ) * ‖z‖ ^ m * ‖w - z‖ ^ 2
          ≤ ((m + 1 : ℕ) : ℝ) * (1 : ℝ) * ‖w - z‖ ^ 2 := by gcongr
        _ = ((m + 1 : ℕ) : ℝ) * ‖w - z‖ ^ 2 := by ring
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    push_cast
    nlinarith [sq_nonneg ‖w - z‖]

private lemma RapidDecay.hasDerivWithinAt_powerSeriesSum {c : ℕ → ℂ} (hc : RapidDecay c)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    HasDerivWithinAt (powerSeriesSum c) (powerSeriesSum (derivCoeff c) z)
      (Metric.closedBall (0 : ℂ) 1) z := by
  have hz1 : ‖z‖ ≤ 1 := by simpa using hz
  have hB_sum : Summable fun m : ℕ ↦ ‖c (m + 1)‖ * (m : ℝ) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((summable_nat_add_iff 1).2 (hc 2))
    gcongr
    exact_mod_cast Nat.le_succ m
  set K : ℝ := ∑' m : ℕ, ‖c (m + 1)‖ * (m : ℝ) ^ 2
  have hK_nonneg : 0 ≤ K := tsum_nonneg fun _ ↦ by positivity
  have hquad : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      ‖powerSeriesSum c w - powerSeriesSum c z -
          (w - z) * powerSeriesSum (derivCoeff c) z‖ ≤ K * ‖w - z‖ ^ 2 := by
    intro w hw
    have hw1 : ‖w‖ ≤ 1 := by simpa using hw
    have hsw := (summable_nat_add_iff 1).2 (hc.summable_mul_pow hw)
    have hsz := (summable_nat_add_iff 1).2 (hc.summable_mul_pow hz)
    have hsd : Summable fun m : ℕ ↦ derivCoeff c m * z ^ m * (w - z) :=
      (hc.of_derivCoeff.summable_mul_pow hz).mul_right (w - z)
    have hpw : powerSeriesSum c w = c 0 + ∑' m : ℕ, c (m + 1) * w ^ (m + 1) := by
      rw [powerSeriesSum, (hc.summable_mul_pow hw).tsum_eq_zero_add]; simp
    have hpz : powerSeriesSum c z = c 0 + ∑' m : ℕ, c (m + 1) * z ^ (m + 1) := by
      rw [powerSeriesSum, (hc.summable_mul_pow hz).tsum_eq_zero_add]; simp
    have hpd : (w - z) * powerSeriesSum (derivCoeff c) z =
        ∑' m : ℕ, derivCoeff c m * z ^ m * (w - z) := by
      rw [powerSeriesSum, mul_comm, ← tsum_mul_right]
    have hrem_eq : powerSeriesSum c w - powerSeriesSum c z -
          (w - z) * powerSeriesSum (derivCoeff c) z =
        ∑' m : ℕ, c (m + 1) *
          (w ^ (m + 1) - z ^ (m + 1) - ((m + 1 : ℕ) : ℂ) * z ^ m * (w - z)) := by
      rw [hpw, hpz, hpd, add_sub_add_left_eq_sub, ← hsw.tsum_sub hsz, ← (hsw.sub hsz).tsum_sub hsd]
      congr 1 with m
      simp only [derivCoeff]
      ring
    have hterm_le : ∀ m : ℕ,
        ‖c (m + 1) * (w ^ (m + 1) - z ^ (m + 1) - ((m + 1 : ℕ) : ℂ) * z ^ m * (w - z))‖ ≤
          ‖c (m + 1)‖ * (m : ℝ) ^ 2 * ‖w - z‖ ^ 2 := fun m ↦ by
      rw [norm_mul]
      calc ‖c (m + 1)‖ * ‖w ^ (m + 1) - z ^ (m + 1) - ((m + 1 : ℕ) : ℂ) * z ^ m * (w - z)‖
          ≤ ‖c (m + 1)‖ * ((m : ℝ) ^ 2 * ‖w - z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (norm_pow_sub_linear_le hz1 hw1 m) (norm_nonneg (c (m + 1)))
        _ = ‖c (m + 1)‖ * (m : ℝ) ^ 2 * ‖w - z‖ ^ 2 := by ring
    have hrem_sum : Summable fun m : ℕ ↦
        ‖c (m + 1) * (w ^ (m + 1) - z ^ (m + 1) - ((m + 1 : ℕ) : ℂ) * z ^ m * (w - z))‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hB_sum.mul_right (‖w - z‖ ^ 2))
    rw [hrem_eq]
    exact (norm_tsum_le_tsum_norm hrem_sum).trans
      ((hrem_sum.tsum_le_tsum hterm_le (hB_sum.mul_right (‖w - z‖ ^ 2))).trans_eq tsum_mul_right)
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hδ : 0 < ε / (K + 1) := div_pos hε (by linarith)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z hδ), self_mem_nhdsWithin]
    with w hw_ball hw_mem
  have hwz_lt : ‖w - z‖ < ε / (K + 1) := by simpa [dist_eq_norm] using hw_ball
  calc ‖powerSeriesSum c w - powerSeriesSum c z - (w - z) • powerSeriesSum (derivCoeff c) z‖
      ≤ K * ‖w - z‖ ^ 2 := by simpa [smul_eq_mul] using hquad w hw_mem
    _ = (K * ‖w - z‖) * ‖w - z‖ := by ring
    _ ≤ (K * (ε / (K + 1))) * ‖w - z‖ := by gcongr
    _ ≤ ε * ‖w - z‖ := by gcongr; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith

private lemma RapidDecay.contDiffOn_nat_powerSeriesSum (N : ℕ) {c : ℕ → ℂ} (hc : RapidDecay c) :
    ContDiffOn ℂ N (powerSeriesSum c) (Metric.closedBall (0 : ℂ) 1) := by
  induction N generalizing c with
  | zero =>
    push_cast; rw [contDiffOn_zero]
    exact DifferentiableOn.continuousOn
      fun z hz ↦ (hc.hasDerivWithinAt_powerSeriesSum hz).differentiableWithinAt
  | succ N ih =>
    push_cast; rw [contDiffOn_succ_iff_derivWithin uniqueDiffOn_complex_closedUnitBall]
    refine ⟨fun z hz ↦ (hc.hasDerivWithinAt_powerSeriesSum hz).differentiableWithinAt,
      fun hω ↦ by simp at hω, (ih hc.of_derivCoeff).congr fun z hz ↦ ?_⟩
    exact (hc.hasDerivWithinAt_powerSeriesSum hz).derivWithin
      (uniqueDiffOn_complex_closedUnitBall z hz)

/-- A power series with rapidly decaying coefficients is complex-smooth (`C^∞`) on the closed
unit disk. -/
theorem RapidDecay.contDiffOn_powerSeriesSum {c : ℕ → ℂ} (hc : RapidDecay c) :
    ContDiffOn ℂ ∞ (powerSeriesSum c) (Metric.closedBall (0 : ℂ) 1) :=
  contDiffOn_infty.2 fun N ↦ hc.contDiffOn_nat_powerSeriesSum N

/-! ### Smoothness and Fourier analysis of $\log F(e^{it})$ -/

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma exp_I_mul_mem_sphere (t : ℝ) :
    Complex.exp (Complex.I * t) ∈ Metric.sphere (0 : ℂ) 1 := by
  simp [mul_comm Complex.I]

private lemma periodic_logBoundary (F : ℂ → ℝ) :
    Function.Periodic
      (fun t : ℝ ↦ (Real.log (F (Complex.exp (Complex.I * t))) : ℂ)) (2 * Real.pi) := fun t ↦ by
  have hexp : Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * t) := by
    rw [show Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * t + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [hexp]

private lemma outerLogFourierCoeff_eq_fourierCoeff (F : ℂ → ℝ) (k : ℤ) :
    outerLogFourierCoeff F k = fourierCoeff (periodic_logBoundary F).lift k := by
  rw [fourierCoeff_eq_intervalIntegral _ k 0, zero_add, outerLogFourierCoeff_def, Complex.real_smul]
  congr 1
  · push_cast; rw [one_div]
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Function.Periodic.lift_coe, fourier_coe_apply, smul_eq_mul, mul_comm]
    congr 2
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    push_cast; field_simp [hpi]

section SmoothPositive

variable {F : ℂ → ℝ}

private lemma contDiff_logBoundary
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ (Real.log (F (Complex.exp (Complex.I * t))) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp
    (hF_smooth.log fun t ↦ (hF_pos _ (exp_I_mul_mem_sphere t)).ne')

/-- For a smooth positive function $F$ on the unit circle, the Fourier coefficients $\ell_n$ of
$\log F(e^{it})$ decay faster than every polynomial power $|n|^{-k}$. -/
theorem exists_abs_pow_mul_norm_outerLogFourierCoeff_le
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) (k : ℕ) :
    ∃ C : ℝ, ∀ n : ℤ, |(n : ℝ)| ^ k * ‖outerLogFourierCoeff F n‖ ≤ C := by
  have hcd : ContDiff ℝ k (fun x : ℝ ↦ (periodic_logBoundary F).lift (x : AddCircle (2 * π))) := by
    have heq : (fun x : ℝ ↦ (periodic_logBoundary F).lift (x : AddCircle (2 * π))) =
        fun t : ℝ ↦ (Real.log (F (Complex.exp (Complex.I * t))) : ℂ) :=
      funext fun x ↦ Function.Periodic.lift_coe _ x
    rw [heq]
    exact (contDiff_logBoundary hF_smooth hF_pos).of_le (by simp)
  obtain ⟨C, hC⟩ := TauCeti.exists_abs_pow_mul_norm_fourierCoeff_le (T := 2 * Real.pi) hcd
  exact ⟨C, fun n ↦ (outerLogFourierCoeff_eq_fourierCoeff F n).symm ▸ hC n⟩

/-- Polynomial-weighted summability of the nonnegative-frequency Fourier coefficients of
$\log F(e^{it})$. -/
theorem summable_norm_outerLogFourierCoeff_mul_pow
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) (k : ℕ) :
    Summable fun n : ℕ ↦ ‖outerLogFourierCoeff F n‖ * (n : ℝ) ^ k := by
  obtain ⟨C, hC⟩ := exists_abs_pow_mul_norm_outerLogFourierCoeff_le hF_smooth hF_pos (k + 2)
  have hC0 : 0 ≤ C := by
    have h1 := hC 1
    rw [Int.cast_one, abs_one, one_pow, one_mul] at h1
    exact (norm_nonneg _).trans h1
  rw [← summable_nat_add_iff 1]
  have hinv : Summable fun n : ℕ ↦ C * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hinv
  have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hn := hC (n + 1 : ℕ)
  rw [Int.cast_natCast, abs_of_pos hpos] at hn
  rw [le_mul_inv_iff₀ (sq_pos_of_pos hpos)]
  exact (by ring : ‖outerLogFourierCoeff F (n + 1 : ℕ)‖ * ((n + 1 : ℕ) : ℝ) ^ k *
    ((n + 1 : ℕ) : ℝ) ^ 2 =
      ((n + 1 : ℕ) : ℝ) ^ (k + 2) * ‖outerLogFourierCoeff F (n + 1 : ℕ)‖).trans_le hn

/-- Summability over $\mathbb{Z}$ of the Fourier coefficients of $\log F(e^{it})$. -/
theorem summable_outerLogFourierCoeff
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) :
    Summable (outerLogFourierCoeff F) := by
  have hnat : Summable fun n : ℕ ↦ outerLogFourierCoeff F n :=
    Summable.of_norm (by simpa using summable_norm_outerLogFourierCoeff_mul_pow hF_smooth hF_pos 0)
  have hneg : Summable fun n : ℕ ↦ outerLogFourierCoeff F (-(n + 1)) := by
    refine Summable.of_norm (((summable_nat_add_iff 1).2 hnat.norm).congr fun n ↦ ?_)
    rw [show (-(n + 1) : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
      ← conj_outerLogFourierCoeff, Complex.norm_conj]
  exact Summable.of_nat_of_neg_add_one hnat hneg

private def outerLogCoeff (F : ℂ → ℝ) (n : ℕ) : ℂ :=
  if n = 0 then outerLogFourierCoeff F 0 / 2 else outerLogFourierCoeff F n

private lemma rapidDecay_outerLogCoeff
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) :
    RapidDecay (outerLogCoeff F) := fun k ↦ by
  rw [← summable_nat_add_iff 1]
  refine ((summable_nat_add_iff 1).2
    (summable_norm_outerLogFourierCoeff_mul_pow hF_smooth hF_pos k)).congr fun n ↦ ?_
  simp [outerLogCoeff]

private lemma outerLog_eq_powerSeriesSum
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    outerLog F z = powerSeriesSum (outerLogCoeff F) z := by
  rw [powerSeriesSum,
    ((rapidDecay_outerLogCoeff hF_smooth hF_pos).summable_mul_pow hz).tsum_eq_zero_add,
    outerLog_def]
  simp [outerLogCoeff]

/-! ### Integral representation, regularity, and Taylor expansion -/

private lemma herglotz_kernel_eq_tsum {z : ℂ} (hz_lt : ‖z‖ < 1) (t : ℝ) :
    (Complex.exp (Complex.I * t) + z) / (Complex.exp (Complex.I * t) - z) =
      1 + (2 : ℂ) * ∑' n : ℕ, Complex.exp (-((n + 1 : ℕ) : ℂ) * Complex.I * t) * z ^ (n + 1) := by
  generalize hu_def : Complex.exp (Complex.I * t) = u
  generalize hv_def : Complex.exp (-Complex.I * t) = v
  have huv : u * v = 1 := by rw [← hu_def, ← hv_def, ← Complex.exp_add]; simp
  have hv_norm : ‖v‖ = 1 := by
    rw [← hv_def, show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hu_ne : u ≠ 0 := hu_def ▸ Complex.exp_ne_zero _
  have hw_norm : ‖z * v‖ < 1 := by rw [norm_mul, hv_norm, mul_one]; exact hz_lt
  have hw_ne : 1 - z * v ≠ 0 := fun h0 ↦
    lt_irrefl (1 : ℝ) (by rw [(sub_eq_zero.1 h0).symm, norm_one] at hw_norm; exact hw_norm)
  have hgeom : HasSum (fun n : ℕ ↦ (z * v) ^ (n + 1)) ((z * v) * (1 - z * v)⁻¹) := by
    simp_rw [pow_succ']
    exact (hasSum_geometric_of_norm_lt_one hw_norm).mul_left (z * v)
  have hterm : ∀ n : ℕ,
      Complex.exp (-((n + 1 : ℕ) : ℂ) * Complex.I * t) * z ^ (n + 1) = (z * v) ^ (n + 1) := by
    intro n
    have hv_pow : Complex.exp (-((n + 1 : ℕ) : ℂ) * Complex.I * t) = v ^ (n + 1) := by
      rw [← hv_def, ← Complex.exp_nat_mul]; congr 1; ring
    rw [hv_pow, mul_pow, mul_comm]
  simp_rw [hterm]
  rw [hgeom.tsum_eq]
  have hz_eq : z = u * (z * v) := by
    calc z = z * (u * v) := by rw [huv, mul_one]
      _ = u * (z * v) := by ring
  have hden_ne : u - z ≠ 0 := by
    rw [show u - z = u * (1 - z * v) by linear_combination -hz_eq]
    exact mul_ne_zero hu_ne hw_ne
  rw [div_eq_iff hden_ne]
  generalize hw_def : z * v = w at hw_ne hz_eq
  have hinv : (1 - w)⁻¹ * (1 - w) = 1 := inv_mul_cancel₀ hw_ne
  calc u + z = u + u * w := by rw [hz_eq]
    _ = u * ((1 - w) + 2 * w * ((1 - w)⁻¹ * (1 - w))) := by rw [hinv]; ring
    _ = (1 + 2 * (w * (1 - w)⁻¹)) * (u - u * w) := by ring
    _ = (1 + 2 * (w * (1 - w)⁻¹)) * (u - z) := by rw [← hz_eq]

/-- On the open unit disk, the power-series outer logarithm agrees with the Herglotz--Schwarz
integral representation. -/
theorem outerLog_eq_outerLogIntegral
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    outerLog F z = outerLogIntegral F z := by
  have hz_lt : ‖z‖ < 1 := by simpa using hz
  let φ : ℝ → ℂ := fun t ↦ (Real.log (F (Complex.exp (Complex.I * t))) : ℂ)
  have hφ_cont : Continuous φ := (contDiff_logBoundary hF_smooth hF_pos).continuous
  let g : ℕ → C(ℝ, ℂ) := fun n ↦
    ⟨fun t ↦ φ t * (Complex.exp (-((n + 1 : ℕ) : ℂ) * Complex.I * t) * z ^ (n + 1)), by fun_prop⟩
  let K : TopologicalSpace.Compacts ℝ := ⟨uIcc 0 (2 * Real.pi), isCompact_uIcc⟩
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (hφ_cont.continuousOn : ContinuousOn φ (uIcc 0 (2 * Real.pi)))
  have hM0 : 0 ≤ M := (norm_nonneg (φ 0)).trans (hM 0 left_mem_uIcc)
  have hg_sum : Summable fun n : ℕ ↦ ‖(g n).restrict K‖ := by
    have hgeom : Summable fun n : ℕ ↦ M * ‖z‖ ^ (n + 1) :=
      ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (norm_nonneg z) hz_lt)).mul_left M
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
    rw [ContinuousMap.norm_le _ (by positivity)]
    rintro ⟨t, ht⟩
    simp only [ContinuousMap.restrict_apply, K, TopologicalSpace.Compacts.coe_mk, g,
      ContinuousMap.coe_mk, norm_mul, norm_pow]
    have hexp1 : ‖Complex.exp (-((n + 1 : ℕ) : ℂ) * Complex.I * t)‖ = 1 := by
      rw [show -((n + 1 : ℕ) : ℂ) * Complex.I * t =
          (((-((n + 1 : ℕ) : ℝ) * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp1, one_mul]
    exact mul_le_mul_of_nonneg_right (hM t ht) (by positivity)
  have hkernel : ∀ t : ℝ,
      ((Complex.exp (Complex.I * t) + z) / (Complex.exp (Complex.I * t) - z)) * φ t =
        φ t + (2 : ℂ) * ∑' n : ℕ, g n t := fun t ↦ by
    have hg_eq : (∑' n : ℕ, g n t) =
        φ t * ∑' n : ℕ, Complex.exp (-((n + 1 : ℕ) : ℂ) * Complex.I * t) * z ^ (n + 1) := by
      simp only [g, ContinuousMap.coe_mk, tsum_mul_left]
    rw [herglotz_kernel_eq_tsum hz_lt t, hg_eq]; ring
  have hsum_contOn : ContinuousOn (fun t : ℝ ↦ ∑' n : ℕ, g n t) (uIcc 0 (2 * Real.pi)) :=
    continuousOn_tsum (fun n ↦ (g n).continuous.continuousOn) hg_sum fun n t ht ↦ by
      simpa only [ContinuousMap.restrict_apply] using
        ContinuousMap.norm_coe_le_norm ((g n).restrict K) ⟨t, ht⟩
  have hint_congr : (∫ t in (0 : ℝ)..(2 * Real.pi),
        ((Complex.exp (Complex.I * t) + z) / (Complex.exp (Complex.I * t) - z)) * φ t) =
      (∫ t in (0 : ℝ)..(2 * Real.pi), φ t) +
        (2 : ℂ) * ∫ t in (0 : ℝ)..(2 * Real.pi), ∑' n : ℕ, g n t := by
    rw [intervalIntegral.integral_congr fun t _ ↦ hkernel t,
      intervalIntegral.integral_add (hφ_cont.intervalIntegrable _ _)
        ((hsum_contOn.const_mul _).intervalIntegrable),
      intervalIntegral.integral_const_mul]
  rw [outerLogIntegral_def]
  change outerLog F z = (4 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
    ((Complex.exp (Complex.I * t) + z) / (Complex.exp (Complex.I * t) - z)) * φ t
  rw [hint_congr, ← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hg_sum, outerLog_def]
  have hterm_int : ∀ n : ℕ, ∫ t in (0 : ℝ)..(2 * Real.pi), g n t =
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        φ t * Complex.exp (-((n + 1 : ℕ) : ℂ) * Complex.I * t)) * z ^ (n + 1) := fun n ↦ by
    simp only [g, ContinuousMap.coe_mk, ← mul_assoc, intervalIntegral.integral_mul_const]
  simp_rw [hterm_int]
  have h4pi : (4 * Real.pi : ℂ)⁻¹ = (2 : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹ := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hpi]; ring
  rw [h4pi, mul_add, ← mul_assoc, ← tsum_mul_left]
  congr 1
  · rw [outerLogFourierCoeff_def]
    simp only [φ, Int.cast_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]; ring
  · refine tsum_congr fun n ↦ ?_
    rw [outerLogFourierCoeff_def]; simp only [φ, Int.cast_natCast]; ring

/-- The outer logarithm $h$ is complex-$C^\infty$ on the closed unit disk. -/
theorem contDiffOn_complex_outerLog
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) :
    ContDiffOn ℂ ∞ (outerLog F) (Metric.closedBall (0 : ℂ) 1) :=
  (rapidDecay_outerLogCoeff hF_smooth hF_pos).contDiffOn_powerSeriesSum.congr fun _ hz ↦
    outerLog_eq_powerSeriesSum hF_smooth hF_pos hz

/-- The outer logarithm $h$ is holomorphic on the open unit disk. -/
theorem differentiableOn_outerLog
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) :
    DifferentiableOn ℂ (outerLog F) (Metric.ball (0 : ℂ) 1) :=
  ((contDiffOn_complex_outerLog hF_smooth hF_pos).differentiableOn (by simp)).mono
    Metric.ball_subset_closedBall

/-- The outer logarithm $h$ is smooth up to the boundary on the closed unit disk. -/
theorem contDiffOn_outerLog
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) :
    ContDiffOn ℝ ∞ (outerLog F) (Metric.closedBall (0 : ℂ) 1) :=
  (contDiffOn_complex_outerLog hF_smooth hF_pos).restrict_scalars ℝ

/-- The outer factor $g = \exp(h)$ is holomorphic on the open unit disk. -/
theorem differentiableOn_outerFactor
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) :
    DifferentiableOn ℂ (outerFactor F) (Metric.ball (0 : ℂ) 1) :=
  Complex.differentiable_exp.comp_differentiableOn (differentiableOn_outerLog hF_smooth hF_pos)

/-- The outer factor $g = \exp(h)$ is smooth up to the boundary on the closed unit disk. -/
theorem contDiffOn_outerFactor
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) :
    ContDiffOn ℝ ∞ (outerFactor F) (Metric.closedBall (0 : ℂ) 1) :=
  (Complex.contDiff_exp.comp_contDiffOn
    (contDiffOn_complex_outerLog hF_smooth hF_pos)).restrict_scalars ℝ

/-- Taylor series convergence of the outer logarithm on the open unit disk. -/
theorem outerLog_hasSum_ball
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum
      (fun n : ℕ ↦
        (if n = 0 then outerLogFourierCoeff F 0 / 2 else outerLogFourierCoeff F n) * z ^ n)
      (outerLog F z) := by
  have hz_cl : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hz
  rw [outerLog_eq_powerSeriesSum hF_smooth hF_pos hz_cl, powerSeriesSum]
  exact ((rapidDecay_outerLogCoeff hF_smooth hF_pos).summable_mul_pow hz_cl).hasSum

private lemma hasDerivWithinAt_outerLog_closedBall
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    HasDerivWithinAt (outerLog F)
      (powerSeriesSum (derivCoeff (outerLogCoeff F)) z) (Metric.closedBall (0 : ℂ) 1) z :=
  ((rapidDecay_outerLogCoeff hF_smooth hF_pos).hasDerivWithinAt_powerSeriesSum hz).congr
    (fun _ hw ↦ outerLog_eq_powerSeriesSum hF_smooth hF_pos hw)
    (outerLog_eq_powerSeriesSum hF_smooth hF_pos hz)

/-- Complex derivative of the outer logarithm at the origin: $h'(0) = \ell_1$. -/
theorem deriv_outerLog_zero
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) :
    deriv (outerLog F) 0 = outerLogFourierCoeff F 1 := by
  have hd : HasDerivAt (outerLog F) (powerSeriesSum (derivCoeff (outerLogCoeff F)) 0) 0 :=
    (hasDerivWithinAt_outerLog_closedBall hF_smooth hF_pos
      (Metric.mem_closedBall_self zero_le_one)).hasDerivAt
      (Metric.closedBall_mem_nhds 0 zero_lt_one)
  rw [hd.deriv, powerSeriesSum, tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
  simp [derivCoeff, outerLogCoeff]

/-- Logarithmic derivative relation $g'(z) = g(z) h'(z)$ for the outer factor on the open unit
disk. -/
theorem deriv_outerFactor_eq
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (outerFactor F) z = outerFactor F z * deriv (outerLog F) z :=
  ((Complex.hasDerivAt_exp (outerLog F z)).comp z
    ((differentiableOn_outerLog hF_smooth hF_pos).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt).deriv

/-! ### Boundary values on the unit circle -/

private def logBoundaryCircleMap
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) : C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨(periodic_logBoundary F).lift,
    continuous_coinduced_dom.2 (contDiff_logBoundary hF_smooth hF_pos).continuous⟩

private lemma fourier_series_tsum_logBoundary
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) (θ : ℝ) :
    (∑' k : ℤ, outerLogFourierCoeff F k * Complex.exp ((k : ℂ) * (Complex.I * θ))) =
      (Real.log (F (Complex.exp (Complex.I * θ))) : ℂ) := by
  have hfc_eq : fourierCoeff (logBoundaryCircleMap hF_smooth hF_pos) = outerLogFourierCoeff F :=
    funext fun k ↦ (outerLogFourierCoeff_eq_fourierCoeff F k).symm
  have hsum_fc : Summable (fourierCoeff (logBoundaryCircleMap hF_smooth hF_pos)) :=
    hfc_eq.symm ▸ summable_outerLogFourierCoeff hF_smooth hF_pos
  have hpt := (has_pointwise_sum_fourier_series_of_summable hsum_fc
    (θ : AddCircle (2 * Real.pi))).tsum_eq
  simp only [hfc_eq, smul_eq_mul] at hpt
  have hfour_exp : ∀ k : ℤ,
      fourier k (θ : AddCircle (2 * Real.pi)) = Complex.exp ((k : ℂ) * (Complex.I * θ)) := by
    intro k; rw [fourier_coe_apply]; congr 1
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    push_cast; field_simp [hpi]
  simp_rw [← hfour_exp]
  rw [hpt]
  exact Function.Periodic.lift_coe (periodic_logBoundary F) θ

private lemma re_outerLog_exp_I_mul
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) (θ : ℝ) :
    (outerLog F (Complex.exp (Complex.I * θ))).re =
      (1 / 2) * Real.log (F (Complex.exp (Complex.I * θ))) := by
  generalize hz_def : Complex.exp (Complex.I * θ) = z
  have hz : z ∈ Metric.sphere (0 : ℂ) 1 := hz_def ▸ exp_I_mul_mem_sphere θ
  have htsum_eq :
      (∑' k : ℤ, outerLogFourierCoeff F k * Complex.exp ((k : ℂ) * (Complex.I * θ))) =
        (Real.log (F z) : ℂ) := by
    rw [fourier_series_tsum_logBoundary hF_smooth hF_pos θ, hz_def]
  have hexp_pos : ∀ n : ℕ,
      Complex.exp ((((n : ℤ) + 1 : ℤ) : ℂ) * (Complex.I * θ)) = z ^ (n + 1) := fun n ↦ by
    rw [← hz_def, ← Complex.exp_nat_mul]; congr 1
  have hexp_neg : ∀ n : ℕ,
      outerLogFourierCoeff F (-(n + 1)) * Complex.exp ((-(n + 1) : ℤ) * (Complex.I * θ)) =
        starRingEnd ℂ (outerLogFourierCoeff F (n + 1 : ℕ) * z ^ (n + 1)) := fun n ↦ by
    have hneg_cast : (-(n + 1) : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have hexp_conj : Complex.exp ((-(n + 1) : ℤ) * (Complex.I * θ)) =
        starRingEnd ℂ (z ^ (n + 1)) := by
      rw [← hz_def, ← Complex.exp_nat_mul, ← Complex.exp_conj]; congr 1
      simp only [map_mul, map_natCast, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
    rw [hexp_conj, hneg_cast, ← conj_outerLogFourierCoeff, map_mul]
  have hsum_pos : Summable fun n : ℕ ↦ outerLogFourierCoeff F (n + 1 : ℕ) * z ^ (n + 1) := by
    refine ((summable_nat_add_iff 1).2 ((rapidDecay_outerLogCoeff hF_smooth hF_pos).summable_mul_pow
      (Metric.sphere_subset_closedBall hz))).congr fun n ↦ ?_
    simp [outerLogCoeff]
  have hsum_pos' : Summable fun n : ℕ ↦
      outerLogFourierCoeff F ((n : ℤ) + 1) *
        Complex.exp ((((n : ℤ) + 1 : ℤ) : ℂ) * (Complex.I * θ)) :=
    hsum_pos.congr fun n ↦ by
      rw [hexp_pos, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl]
  have hsum_neg' : Summable fun n : ℕ ↦
      outerLogFourierCoeff F (-(n + 1)) * Complex.exp ((-(n + 1) : ℤ) * (Complex.I * θ)) :=
    Summable.of_norm (hsum_pos.norm.congr fun n ↦ by rw [hexp_neg n, Complex.norm_conj])
  rw [tsum_of_add_one_of_neg_add_one hsum_pos' hsum_neg'] at htsum_eq
  have hpos_tsum :
      (∑' n : ℕ, outerLogFourierCoeff F ((n : ℤ) + 1) *
          Complex.exp ((((n : ℤ) + 1 : ℤ) : ℂ) * (Complex.I * θ))) =
        ∑' n : ℕ, outerLogFourierCoeff F (n + 1 : ℕ) * z ^ (n + 1) :=
    tsum_congr fun n ↦ by rw [hexp_pos, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl]
  have hneg_tsum :
      (∑' n : ℕ, outerLogFourierCoeff F (-(n + 1)) *
          Complex.exp ((-(n + 1) : ℤ) * (Complex.I * θ))) =
        starRingEnd ℂ (∑' n : ℕ, outerLogFourierCoeff F (n + 1 : ℕ) * z ^ (n + 1)) := by
    rw [tsum_congr hexp_neg, ← Complex.conj_tsum]
  rw [hpos_tsum, hneg_tsum] at htsum_eq
  simp only [Int.cast_zero, zero_mul, Complex.exp_zero, mul_one] at htsum_eq
  have hre := congr_arg Complex.re htsum_eq
  simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re] at hre
  have hre_outer : (outerLog F z).re = (outerLogFourierCoeff F 0).re / 2 +
      (∑' n : ℕ, outerLogFourierCoeff F (n + 1 : ℕ) * z ^ (n + 1)).re := by simp [outerLog_def]
  linear_combination hre_outer + (1 / 2) * hre

/-- On the unit circle, the real part of the outer logarithm satisfies
$\mathrm{Re}\,h(z) = \frac{1}{2}\log F(z)$. -/
theorem re_outerLog_on_sphere
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    (outerLog F z).re = (1 / 2) * Real.log (F z) := by
  have hznorm : ‖z‖ = 1 := by simpa using hz
  have hz_exp : Complex.exp (Complex.I * Complex.arg z) = z := by
    have harg := Complex.norm_mul_exp_arg_mul_I z
    rw [hznorm, Complex.ofReal_one, one_mul, mul_comm] at harg
    exact harg
  rw [← hz_exp]
  exact re_outerLog_exp_I_mul hF_smooth hF_pos (Complex.arg z)

/-- On the unit circle, the squared modulus of the outer factor equals $F$:
$\|g(z)\|^2 = F(z)$. -/
theorem norm_sq_outerFactor_on_sphere
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ‖outerFactor F z‖ ^ 2 = F z := by
  rw [outerFactor_def, Complex.norm_exp, sq, ← Real.exp_add,
    re_outerLog_on_sphere hF_smooth hF_pos hz,
    show 1 / 2 * Real.log (F z) + 1 / 2 * Real.log (F z) = Real.log (F z) by ring]
  exact Real.exp_log (hF_pos z hz)

/-! ### Uniqueness and combined existence-uniqueness theorem -/

/-- Uniqueness of the scalar outer factor: any two functions holomorphic on the open unit disk,
continuous and nonvanishing on the closed unit disk, real and positive at $0$, with squared modulus
$F$ on the unit circle must coincide on the entire closed unit disk. -/
theorem outerFactor_unique {g₁ g₂ : ℂ → ℂ}
    (hg₁_holo : DifferentiableOn ℂ g₁ (Metric.ball (0 : ℂ) 1))
    (hg₁_cont : ContinuousOn g₁ (Metric.closedBall (0 : ℂ) 1))
    (hg₁_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g₁ z ≠ 0)
    (hg₁_im : (g₁ 0).im = 0) (hg₁_re : 0 < (g₁ 0).re)
    (hg₂_holo : DifferentiableOn ℂ g₂ (Metric.ball (0 : ℂ) 1))
    (hg₂_cont : ContinuousOn g₂ (Metric.closedBall (0 : ℂ) 1))
    (hg₂_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g₂ z ≠ 0)
    (hg₂_im : (g₂ 0).im = 0) (hg₂_re : 0 < (g₂ 0).re)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖g₁ z‖ ^ 2 = F z ∧ ‖g₂ z‖ ^ 2 = F z)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    g₁ z = g₂ z := by
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall (0 : ℂ) 1 :=
    closure_ball (0 : ℂ) one_ne_zero
  have hfr : frontier (Metric.ball (0 : ℂ) 1) = Metric.sphere (0 : ℂ) 1 :=
    frontier_ball (0 : ℂ) one_ne_zero
  let φ : ℂ → ℂ := fun w ↦ g₁ w / g₂ w
  let ψ : ℂ → ℂ := fun w ↦ g₂ w / g₁ w
  have hφ_dc : DiffContOnCl ℂ φ (Metric.ball (0 : ℂ) 1) :=
    ⟨hg₁_holo.div hg₂_holo fun w hw ↦ hg₂_ne w (Metric.ball_subset_closedBall hw),
      hcl.symm ▸ hg₁_cont.div hg₂_cont hg₂_ne⟩
  have hψ_dc : DiffContOnCl ℂ ψ (Metric.ball (0 : ℂ) 1) :=
    ⟨hg₂_holo.div hg₁_holo fun w hw ↦ hg₁_ne w (Metric.ball_subset_closedBall hw),
      hcl.symm ▸ hg₂_cont.div hg₁_cont hg₁_ne⟩
  have hnorm_eq_sphere : ∀ w ∈ Metric.sphere (0 : ℂ) 1, ‖g₁ w‖ = ‖g₂ w‖ := fun w hw ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ((hbdry w hw).1.trans (hbdry w hw).2.symm)
  have hφ_le : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, ‖φ w‖ ≤ 1 := fun w hw ↦
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hφ_dc
      (fun ζ hζ ↦ by
        rw [hfr] at hζ; dsimp only [φ]
        rw [norm_div, hnorm_eq_sphere ζ hζ,
          div_self (norm_ne_zero_iff.2 (hg₂_ne ζ (Metric.sphere_subset_closedBall hζ)))])
      (hcl.symm ▸ hw)
  have hψ_le : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, ‖ψ w‖ ≤ 1 := fun w hw ↦
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hψ_dc
      (fun ζ hζ ↦ by
        rw [hfr] at hζ; dsimp only [ψ]
        rw [norm_div, (hnorm_eq_sphere ζ hζ).symm,
          div_self (norm_ne_zero_iff.2 (hg₁_ne ζ (Metric.sphere_subset_closedBall hζ)))])
      (hcl.symm ▸ hw)
  have hφ_norm_one : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, ‖φ w‖ = 1 := fun w hw ↦ by
    refine le_antisymm (hφ_le w hw) ?_
    have hmul : ‖φ w‖ * ‖ψ w‖ = 1 := by
      rw [← norm_mul]; dsimp only [φ, ψ]
      rw [div_mul_div_cancel₀ (hg₂_ne w hw), div_self (hg₁_ne w hw), norm_one]
    nlinarith [hψ_le w hw, norm_nonneg (φ w)]
  have h0_cl : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := Metric.mem_closedBall_self zero_le_one
  have hmax : IsMaxOn (norm ∘ φ) (Metric.ball (0 : ℂ) 1) 0 := fun w hw ↦ by
    change ‖φ w‖ ≤ ‖φ 0‖
    rw [hφ_norm_one w (Metric.ball_subset_closedBall hw), hφ_norm_one 0 h0_cl]
  have hφ_const : EqOn φ (Function.const ℂ (φ 0)) (Metric.closedBall (0 : ℂ) 1) :=
    Complex.eqOn_closedBall_of_isMaxOn_norm hφ_dc hmax
  have hg₁_zero_eq : g₁ 0 = (‖g₁ 0‖ : ℂ) := by
    have hre_eq : g₁ 0 = ((g₁ 0).re : ℂ) := by apply Complex.ext <;> simp [hg₁_im]
    rw [hre_eq, Complex.norm_real, Real.norm_of_nonneg hg₁_re.le]
  have hg₂_zero_eq : g₂ 0 = (‖g₂ 0‖ : ℂ) := by
    have hre_eq : g₂ 0 = ((g₂ 0).re : ℂ) := by apply Complex.ext <;> simp [hg₂_im]
    rw [hre_eq, Complex.norm_real, Real.norm_of_nonneg hg₂_re.le]
  have hφ_zero : φ 0 = 1 := by
    have hn0 : ‖φ 0‖ = 1 := hφ_norm_one 0 h0_cl
    rw [show ‖φ 0‖ = ‖g₁ 0‖ / ‖g₂ 0‖ from norm_div _ _,
      div_eq_one_iff_eq (norm_ne_zero_iff.2 (hg₂_ne 0 h0_cl))] at hn0
    dsimp only [φ]
    rw [hg₁_zero_eq, hg₂_zero_eq, hn0,
      div_self (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hg₂_ne 0 h0_cl)))]
  exact (div_eq_one_iff_eq (hg₂_ne z hz)).1 ((hφ_const hz).trans hφ_zero)

/-- Existence and uniqueness of the smooth scalar outer factor $g = e^h \in A^\infty(\mathbb{D})$
associated with a smooth positive function $F$ on the unit circle. -/
theorem outer_factor_exists_unique
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) :
    DifferentiableOn ℂ (outerLog F) (Metric.ball (0 : ℂ) 1) ∧
      ContDiffOn ℝ ∞ (outerLog F) (Metric.closedBall (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, outerLog F z = outerLogIntegral F z) ∧
      DifferentiableOn ℂ (outerFactor F) (Metric.ball (0 : ℂ) 1) ∧
      ContDiffOn ℝ ∞ (outerFactor F) (Metric.closedBall (0 : ℂ) 1) ∧
      (outerFactor F 0).im = 0 ∧
      0 < (outerFactor F 0).re ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, outerFactor F z ≠ 0) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖outerFactor F z‖ ^ 2 = F z) ∧
      ∀ g : ℂ → ℂ,
        DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) →
        ContinuousOn g (Metric.closedBall (0 : ℂ) 1) →
        (∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z ≠ 0) →
        (g 0).im = 0 →
        0 < (g 0).re →
        (∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖g z‖ ^ 2 = F z) →
        ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z = outerFactor F z :=
  ⟨differentiableOn_outerLog hF_smooth hF_pos,
    contDiffOn_outerLog hF_smooth hF_pos,
    fun _ hz ↦ outerLog_eq_outerLogIntegral hF_smooth hF_pos hz,
    differentiableOn_outerFactor hF_smooth hF_pos,
    contDiffOn_outerFactor hF_smooth hF_pos,
    outerFactor_zero_im F,
    outerFactor_zero_re_pos F,
    outerFactor_ne_zero F,
    fun _ hz ↦ norm_sq_outerFactor_on_sphere hF_smooth hF_pos hz,
    fun _ hg_holo hg_cont hg_ne hg_im hg_re hg_bdry _ hz ↦
      outerFactor_unique hg_holo hg_cont hg_ne hg_im hg_re
        (differentiableOn_outerFactor hF_smooth hF_pos)
        (contDiffOn_outerFactor hF_smooth hF_pos).continuousOn
        (outerFactor_ne_zero F) (outerFactor_zero_im F) (outerFactor_zero_re_pos F)
        (fun w hw ↦ ⟨hg_bdry w hw, norm_sq_outerFactor_on_sphere hF_smooth hF_pos hw⟩) hz⟩

/-! ### Boundary Euler derivative of the outer logarithm -/

/-- On the closed unit disk, the real Fréchet derivative of the outer logarithm evaluated in the
direction $1 \in \mathbb{C}$ agrees with its complex derivative within the closed unit disk. -/
theorem fderivWithin_real_outerLog_apply_one
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    fderivWithin ℝ (outerLog F) (Metric.closedBall (0 : ℂ) 1) z 1 =
      derivWithin (outerLog F) (Metric.closedBall (0 : ℂ) 1) z := by
  have hd := hasDerivWithinAt_outerLog_closedBall hF_smooth hF_pos hz
  rw [(hd.hasFDerivWithinAt.restrictScalars ℝ).fderivWithin (uniqueDiffOn_real_closedUnitBall z hz),
    hd.derivWithin (uniqueDiffOn_complex_closedUnitBall z hz)]
  simp

/-- On the open unit disk, the real Fréchet derivative of the outer logarithm within the closed
unit disk evaluated at $1 \in \mathbb{C}$ equals the interior complex derivative $h'(z)$. -/
theorem fderivWithin_real_outerLog_eq_deriv_on_ball
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    fderivWithin ℝ (outerLog F) (Metric.closedBall (0 : ℂ) 1) z 1 =
      deriv (outerLog F) z := by
  have hz_cl : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hz
  have hnhds : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 z :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
  rw [fderivWithin_real_outerLog_apply_one hF_smooth hF_pos hz_cl]
  exact ((hasDerivWithinAt_outerLog_closedBall hF_smooth hF_pos hz_cl).derivWithin
    (uniqueDiffOn_complex_closedUnitBall z hz_cl)).trans
    ((hasDerivWithinAt_outerLog_closedBall hF_smooth hF_pos hz_cl).hasDerivAt hnhds).deriv.symm

/-- The Euler derivative $z \mapsto z\,h'(z)$ extended to the closed unit disk via
`fderivWithin ℝ (outerLog F) (Metric.closedBall (0 : ℂ) 1) z 1` is holomorphic on the open unit
disk and continuous on its closure. -/
theorem diffContOnCl_eulerDeriv_outerLog
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) :
    DiffContOnCl ℂ
      (fun z : ℂ ↦ z * fderivWithin ℝ (outerLog F) (Metric.closedBall (0 : ℂ) 1) z 1)
      (Metric.ball (0 : ℂ) 1) := by
  have hderiv_cd : ContDiffOn ℂ ∞ (derivWithin (outerLog F) (Metric.closedBall (0 : ℂ) 1))
      (Metric.closedBall (0 : ℂ) 1) :=
    (contDiffOn_complex_outerLog hF_smooth hF_pos).derivWithin
      uniqueDiffOn_complex_closedUnitBall (by simp)
  have heq : EqOn
      (fun z : ℂ ↦ z * fderivWithin ℝ (outerLog F) (Metric.closedBall (0 : ℂ) 1) z 1)
      (fun z : ℂ ↦ z * derivWithin (outerLog F) (Metric.closedBall (0 : ℂ) 1) z)
      (Metric.closedBall (0 : ℂ) 1) := fun z hz ↦ by
    dsimp only; rw [fderivWithin_real_outerLog_apply_one hF_smooth hF_pos hz]
  refine ⟨(differentiableOn_id.mul ((hderiv_cd.differentiableOn (by simp)).mono
    Metric.ball_subset_closedBall)).congr fun z hz ↦ heq (Metric.ball_subset_closedBall hz), ?_⟩
  rw [closure_ball (0 : ℂ) one_ne_zero]
  exact (continuousOn_id.mul hderiv_cd.continuousOn).congr heq

/-- Boundary Euler-derivative identity on the unit circle: for every angle $\theta \in \mathbb{R}$,
$\mathrm{Im}(e^{i\theta}\,\partial_z h(e^{i\theta})) =
-\frac{1}{2}\frac{\partial_\theta F(e^{i\theta})}{F(e^{i\theta})}$. -/
theorem im_eulerDeriv_outerLog_on_sphere
    (hF_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))))
    (hF_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < F z) (θ : ℝ) :
    (Complex.exp (Complex.I * θ) *
        fderivWithin ℝ (outerLog F) (Metric.closedBall (0 : ℂ) 1)
          (Complex.exp (Complex.I * θ)) 1).im =
      -(1 / 2) * deriv (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))) θ /
        F (Complex.exp (Complex.I * θ)) := by
  set z : ℂ := Complex.exp (Complex.I * θ)
  have hz_sp : z ∈ Metric.sphere (0 : ℂ) 1 := exp_I_mul_mem_sphere θ
  have hz_cl : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hz_sp
  set L : ℂ := powerSeriesSum (derivCoeff (outerLogCoeff F)) z
  have hd_C : HasDerivWithinAt (outerLog F) L (Metric.closedBall (0 : ℂ) 1) z :=
    hasDerivWithinAt_outerLog_closedBall hF_smooth hF_pos hz_cl
  have hfd_R := hd_C.hasFDerivWithinAt.restrictScalars ℝ
  have hfderiv_one : fderivWithin ℝ (outerLog F) (Metric.closedBall (0 : ℂ) 1) z 1 = L := by
    rw [hfd_R.fderivWithin (uniqueDiffOn_real_closedUnitBall z hz_cl)]; simp
  have hγ_deriv : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * t)) (Complex.I * z) θ := by
    have hinner : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasFDerivAt (x := θ)).hasDerivAt.const_mul Complex.I
    simpa [Function.comp_def, z] using
      ((Complex.hasDerivAt_exp (Complex.I * θ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
        θ hinner
  have hcomp : HasDerivAt (fun t : ℝ ↦ outerLog F (Complex.exp (Complex.I * t)))
      (Complex.I * (z * L)) θ := by
    simpa [Function.comp_def, mul_assoc] using hfd_R.comp_hasDerivAt θ hγ_deriv
      (Filter.Eventually.of_forall fun t ↦
        Metric.sphere_subset_closedBall (exp_I_mul_mem_sphere t))
  have hre_lhs : HasDerivAt (fun t : ℝ ↦ (outerLog F (Complex.exp (Complex.I * t))).re)
      (-(z * L).im) θ := by
    simpa [Function.comp_def, Complex.mul_re] using
      (Complex.reCLM.hasFDerivAt (x := outerLog F z)).comp_hasDerivAt θ hcomp
  have hre_eq : (fun t : ℝ ↦ (outerLog F (Complex.exp (Complex.I * t))).re) =
      fun t : ℝ ↦ (1 / 2) * Real.log (F (Complex.exp (Complex.I * t))) :=
    funext fun t ↦ re_outerLog_on_sphere hF_smooth hF_pos (exp_I_mul_mem_sphere t)
  have hF_diff : DifferentiableAt ℝ (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))) θ :=
    (hF_smooth.differentiable (by simp)) θ
  have hre_rhs : HasDerivAt (fun t : ℝ ↦ (1 / 2) * Real.log (F (Complex.exp (Complex.I * t))))
      ((1 / 2) * (deriv (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))) θ / F z)) θ :=
    (hF_diff.hasDerivAt.log (hF_pos z hz_sp).ne').const_mul (1 / 2)
  rw [hre_eq] at hre_lhs
  have heq := hre_lhs.unique hre_rhs
  rw [hfderiv_one]
  change (z * L).im = -(1 / 2) * deriv (fun t : ℝ ↦ F (Complex.exp (Complex.I * t))) θ / F z
  linear_combination -heq

/-- Concrete evaluation on any positive constant boundary weight $F \equiv c > 0$: the unique
outer factor on the closed unit disk is the constant $\sqrt{c}$. -/
theorem outerFactor_const {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    outerFactor (fun _ ↦ c) z = (Real.sqrt c : ℂ) := by
  symm
  refine outerFactor_unique
    (differentiableOn_const _) continuousOn_const
    (fun _ _ ↦ Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hc).ne')
    (Complex.ofReal_im _) (by simpa using Real.sqrt_pos.2 hc)
    (differentiableOn_outerFactor contDiff_const fun _ _ ↦ hc)
    (contDiffOn_outerFactor contDiff_const fun _ _ ↦ hc).continuousOn
    (outerFactor_ne_zero _) (outerFactor_zero_im _) (outerFactor_zero_re_pos _)
    (fun w hw ↦ ⟨?_, norm_sq_outerFactor_on_sphere contDiff_const (fun _ _ ↦ hc) hw⟩) hz
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg c), Real.sq_sqrt hc.le]

end SmoothPositive

end Papers.arxiv_2609_12847

end

end
