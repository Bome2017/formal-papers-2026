module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Ramsès Talla Waffo, "Asymptotic zero
   distribution of the polynomials $\widetildeΞ_n$", arXiv:2602.20192 (v1),
   https://arxiv.org/abs/2602.20192. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Odd Power Series and Ratio Asymptotics

This module formalizes the odd-power generating series
$$S_m(x) = \sum_{k=0}^{\infty} (2k + 1)^m x^k$$
for $m \in \mathbb{N}$ and $|x| < 1$, its contour integral representation via the generating
function $g(z) = e^z / (1 - x e^{2z})$, residue extraction at the dominant simple pole
$z_0 = -\frac{1}{2}\log x$, and the asymptotic ratio limit
$$\lim_{m \to \infty} \frac{1}{m}\,\frac{S_{m+1}(x)}{S_m(x)} = \frac{2}{-\log x}$$
for $x \in (0, 1)$, under standard Lean axioms.

## Main declarations

- `oddPowerSeries`: the generating series $S_m(x) = \sum_{k=0}^{\infty} (2k + 1)^m x^k$.
- `summable_oddPowerSeries`, `oddPowerSeries_pos`: summability on $|x| < 1$ and positivity on
  $[0, 1)$.
- `oddPowerSeries_zero`, `oddPowerSeries_one`: closed forms $S_0(x) = (1 - x)^{-1}$ and
  $S_1(x) = (1 + x)/(1 - x)^2$, with specializations at $x = 1/2$.
- `oddPowerGenFun`, `oddPowerSeries_eq_circleIntegral`: Cauchy contour integral representation
  of $S_m(x)$ on small circles $|z| = r$.
- `exists_differentiableOn_add_pole`, `oddPowerSeries_asymptotic_remainder`: holomorphic
  extension of $g(z) + e^{z_0}/(2(z - z_0))$ across $z_0$ and exponential remainder bound.
- `tendsto_oddPowerSeries_ratio`: proof that $\frac{1}{m}\frac{S_{m+1}(x)}{S_m(x)} \to
  \frac{2}{-\log x}$ as $m \to \infty$ for $x \in (0, 1)$.

## Source correspondence

- `article3.tex` (`\label{lemma:Sm-ratio}`, lines 89–242,
  `arXiv:2602.20192v1`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2602_20192

/-- The odd-power generating series $S_m(x) = \sum_{k=0}^{\infty} (2k + 1)^m x^k$ for
$m \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
@[expose] noncomputable def oddPowerSeries (m : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, ((2 * k + 1 : ℝ) ^ m) * x ^ k

/-- Unfolding identity for `oddPowerSeries`. -/
theorem oddPowerSeries_def (m : ℕ) (x : ℝ) :
    oddPowerSeries m x = ∑' k : ℕ, ((2 * k + 1 : ℝ) ^ m) * x ^ k := rfl

/-- The series $\sum_{k=0}^{\infty} (2k + 1)^m x^k$ converges whenever $|x| < 1$. -/
theorem summable_oddPowerSeries {m : ℕ} {x : ℝ} (hx : |x| < 1) :
    Summable fun k : ℕ ↦ ((2 * k + 1 : ℝ) ^ m) * x ^ k := by
  rcases eq_or_ne x 0 with rfl | hx0
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [hk0]
  · have hgeom : Summable fun k : ℕ ↦ (k : ℝ) ^ m * |x| ^ k :=
      summable_pow_mul_geometric_of_norm_lt_one m (by simpa using hx)
    have hshift : Summable fun k : ℕ ↦ (k + 1 : ℝ) ^ m * |x| ^ (k + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hgeom
    have hbound : Summable fun k : ℕ ↦ (3 ^ m * |x|⁻¹) * ((k + 1 : ℝ) ^ m * |x| ^ (k + 1)) :=
      hshift.mul_left _
    refine Summable.of_norm_bounded hbound fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * k + 1),
      abs_pow]
    have h1 : (2 * (k : ℝ) + 1) ^ m ≤ (3 * ((k : ℝ) + 1)) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]) m
    calc
      (2 * (k : ℝ) + 1) ^ m * |x| ^ k
        ≤ (3 ^ m * (k + 1 : ℝ) ^ m) * |x| ^ k := by
          rw [← mul_pow]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (3 ^ m * |x|⁻¹) * ((k + 1 : ℝ) ^ m * |x| ^ (k + 1)) := by
          rw [pow_succ]
          have hax : |x| ≠ 0 := abs_ne_zero.mpr hx0
          field_simp [hax]

/-- For every $m \in \mathbb{N}$ and $x \in [0, 1)$, $S_m(x) > 0$. -/
theorem oddPowerSeries_pos {m : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < oddPowerSeries m x := by
  have hx : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  rw [oddPowerSeries_def]
  exact (summable_oddPowerSeries hx).tsum_pos
    (fun k ↦ mul_nonneg (by positivity) (pow_nonneg hx0 k)) 0 (by simp)

/-- At $m = 0$, $S_0(x) = (1 - x)^{-1}$ for $|x| < 1$. -/
theorem oddPowerSeries_zero {x : ℝ} (hx : |x| < 1) :
    oddPowerSeries 0 x = (1 - x)⁻¹ := by
  simp [oddPowerSeries_def, tsum_geometric_of_abs_lt_one hx]

/-- At $m = 1$, $S_1(x) = (1 + x)/(1 - x)^2$ for $|x| < 1$. -/
theorem oddPowerSeries_one {x : ℝ} (hx : |x| < 1) :
    oddPowerSeries 1 x = (1 + x) / (1 - x) ^ 2 := by
  have h1 : Summable fun k : ℕ ↦ (k : ℝ) * x ^ k := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa using hx)
  have h2 : Summable fun k : ℕ ↦ x ^ k := summable_geometric_of_abs_lt_one hx
  have hsplit : (fun k : ℕ ↦ ((2 * k + 1 : ℝ) ^ 1) * x ^ k) =
      fun k : ℕ ↦ 2 * ((k : ℝ) * x ^ k) + x ^ k := by
    ext k
    ring
  rw [oddPowerSeries_def, hsplit, Summable.tsum_add (h1.mul_left 2) h2, tsum_mul_left,
    tsum_coe_mul_geometric_of_norm_lt_one (by simpa using hx),
    tsum_geometric_of_abs_lt_one hx]
  have hne : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt (abs_lt.mp hx).2)
  field_simp [hne]
  ring

/-- The exponential generating function $g(z) = e^z / (1 - x e^{2z})$ associated with the
odd-power series $S_m(x)$. -/
@[expose] noncomputable def oddPowerGenFun (x : ℝ) (z : ℂ) : ℂ :=
  Complex.exp z / (1 - (x : ℂ) * Complex.exp (2 * z))

/-- Unfolding identity for `oddPowerGenFun`. -/
theorem oddPowerGenFun_def (x : ℝ) (z : ℂ) :
    oddPowerGenFun x z = Complex.exp z / (1 - (x : ℂ) * Complex.exp (2 * z)) := rfl

private lemma iteratedDeriv_exp_const_mul (a : ℂ) (m : ℕ) (w : ℂ) :
    iteratedDeriv m (fun z : ℂ ↦ Complex.exp (a * z)) w = a ^ m * Complex.exp (a * w) := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    have hfun : iteratedDeriv m (fun z : ℂ ↦ Complex.exp (a * z)) =
        fun z : ℂ ↦ a ^ m * Complex.exp (a * z) := funext ih
    rw [iteratedDeriv_succ, hfun]
    have hd : HasDerivAt (fun z : ℂ ↦ a ^ m * Complex.exp (a * z))
        (a ^ (m + 1) * Complex.exp (a * w)) w := by
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
        ((Complex.hasDerivAt_exp (a * w)).comp w
          ((hasDerivAt_id w).const_mul a)).const_mul (a ^ m)
    exact hd.deriv

private lemma odd_pow_eq_circleIntegral (m k : ℕ) {r : ℝ} (hr : 0 < r) :
    ((2 * k + 1 : ℂ) ^ m) =
      (m.factorial : ℂ) / (2 * Real.pi * Complex.I) *
        ∮ z in C(0, r), Complex.exp ((2 * k + 1 : ℕ) * z) / z ^ (m + 1) := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp ((2 * k + 1 : ℕ) * z))
      (closedBall 0 r) :=
    (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).differentiableOn
  have hcauchy := hdiff.circleIntegral_one_div_sub_center_pow_smul hr m
  simp only [sub_zero, smul_eq_mul, div_eq_inv_mul, mul_one] at hcauchy
  rw [iteratedDeriv_exp_const_mul] at hcauchy
  simp only [mul_zero, Complex.exp_zero, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one] at hcauchy
  push_cast at hcauchy ⊢
  have hcongr : (∮ z in C(0, r), Complex.exp ((2 * ↑k + 1) * z) * (z ^ (m + 1))⁻¹) =
      ∮ z in C(0, r), (z ^ (m + 1))⁻¹ * Complex.exp ((2 * ↑k + 1) * z) :=
    circleIntegral.integral_congr hr.le fun z _ ↦ mul_comm _ _
  simp only [div_eq_mul_inv]
  rw [hcongr, hcauchy]
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hpi, hfac]

/-- Cauchy contour integral representation of $S_m(x)$ on any circle $|z| = r$ with
$0 < r < -\frac{1}{2}\log x$. -/
theorem oddPowerSeries_eq_circleIntegral {m : ℕ} {x r : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hr0 : 0 < r) (hr : r < -(1 / 2 : ℝ) * Real.log x) :
    ((oddPowerSeries m x : ℝ) : ℂ) =
      (m.factorial : ℂ) / (2 * Real.pi * Complex.I) *
        ∮ z in C(0, r), oddPowerGenFun x z / z ^ (m + 1) := by
  have hxabs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  have hcast : ((oddPowerSeries m x : ℝ) : ℂ) =
      ∑' k : ℕ, ((2 * k + 1 : ℂ) ^ m) * (x : ℂ) ^ k := by
    rw [oddPowerSeries_def, Complex.ofReal_tsum]
    congr 1
    ext k
    push_cast
    ring
  rw [hcast]
  have hterm : (fun k : ℕ ↦ ((2 * k + 1 : ℂ) ^ m) * (x : ℂ) ^ k) =
      fun k : ℕ ↦ (m.factorial : ℂ) / (2 * Real.pi * Complex.I) *
        ∮ z in C(0, r),
          (x : ℂ) ^ k * Complex.exp ((2 * k + 1 : ℕ) * z) / z ^ (m + 1) := by
    ext k
    have h1 := odd_pow_eq_circleIntegral m k hr0
    calc
      ((2 * k + 1 : ℂ) ^ m) * (x : ℂ) ^ k
        = (m.factorial : ℂ) / (2 * Real.pi * Complex.I) *
            ((x : ℂ) ^ k * ∮ z in C(0, r), Complex.exp ((2 * k + 1 : ℕ) * z) / z ^ (m + 1)) := by
          rw [h1]
          ring
      _ = (m.factorial : ℂ) / (2 * Real.pi * Complex.I) *
            ∮ z in C(0, r),
              (x : ℂ) ^ k * Complex.exp ((2 * k + 1 : ℕ) * z) / z ^ (m + 1) := by
          rw [← circleIntegral.integral_const_mul]
          congr 1
          refine circleIntegral.integral_congr hr0.le fun z _ ↦ ?_
          ring
  have h2r : 2 * r < -Real.log x := by linarith
  have hexp_lt : Real.exp (2 * r) < x⁻¹ := by
    calc
      Real.exp (2 * r) < Real.exp (-Real.log x) := Real.exp_lt_exp.mpr h2r
      _ = x⁻¹ := by rw [Real.exp_neg, Real.exp_log hx0]
  have hq0 : 0 ≤ x * Real.exp (2 * r) := by positivity
  have hq1 : x * Real.exp (2 * r) < 1 := by
    calc
      x * Real.exp (2 * r) < x * x⁻¹ := mul_lt_mul_of_pos_left hexp_lt hx0
      _ = 1 := mul_inv_cancel₀ hx0.ne'
  let bound : ℕ → ℝ → ℝ := fun k _ ↦ (Real.exp r / r ^ m) * (x * Real.exp (2 * r)) ^ k
  have hsum : HasSum
      (fun k : ℕ ↦ ∮ z in C(0, r),
        (x : ℂ) ^ k * Complex.exp ((2 * k + 1 : ℕ) * z) / z ^ (m + 1))
      (∮ z in C(0, r), oddPowerGenFun x z / z ^ (m + 1)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
    · intro k
      have hcont : Continuous fun θ : ℝ ↦
          deriv (circleMap 0 r) θ •
            ((x : ℂ) ^ k * Complex.exp ((2 * k + 1 : ℕ) * circleMap 0 r θ) /
              (circleMap 0 r θ) ^ (m + 1)) := by
        rw [funext (deriv_circleMap 0 r)]
        refine (by fun_prop : Continuous fun θ : ℝ ↦ circleMap 0 r θ * Complex.I).smul ?_
        refine Continuous.div (by fun_prop) (by fun_prop) fun θ ↦ ?_
        exact pow_ne_zero _ (circleMap_ne_center hr0.ne')
      exact hcont.aestronglyMeasurable
    · intro k
      refine Filter.Eventually.of_forall fun θ _ ↦ ?_
      dsimp only [bound]
      have hre : ((2 * k + 1 : ℕ) * circleMap 0 r θ).re ≤ (2 * k + 1 : ℕ) * r := by
        have h1 : (circleMap 0 r θ).re ≤ ‖circleMap 0 r θ‖ := Complex.re_le_norm _
        have h2 : ‖circleMap 0 r θ‖ = r := by simp [abs_of_pos hr0]
        rw [h2] at h1
        have h3 : ((2 * k + 1 : ℕ) : ℂ) = ((2 * k + 1 : ℕ) : ℝ) := by norm_cast
        rw [h3, Complex.re_ofReal_mul]
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      rw [norm_smul, deriv_circleMap, norm_mul, Complex.norm_I, norm_circleMap_zero,
        abs_of_pos hr0, mul_one, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hx0.le, Complex.norm_exp, norm_circleMap_zero, abs_of_pos hr0]
      have hexp_le : Real.exp (((2 * k + 1 : ℕ) * circleMap 0 r θ).re) ≤
          Real.exp r * (Real.exp (2 * r)) ^ k := by
        calc
          Real.exp (((2 * k + 1 : ℕ) * circleMap 0 r θ).re)
            ≤ Real.exp ((2 * k + 1 : ℕ) * r) := Real.exp_le_exp.mpr hre
          _ = Real.exp (r + 2 * r * k) := by
              congr 1
              push_cast
              ring
          _ = Real.exp r * (Real.exp (2 * r)) ^ k := by
              rw [Real.exp_add, ← Real.exp_nat_mul]
              ring_nf
      calc
        r * (x ^ k * Real.exp (((2 * k + 1 : ℕ) * circleMap 0 r θ).re) / r ^ (m + 1))
          ≤ r * (x ^ k * (Real.exp r * (Real.exp (2 * r)) ^ k) / r ^ (m + 1)) := by
            gcongr
        _ = (Real.exp r / r ^ m) * (x * Real.exp (2 * r)) ^ k := by
            rw [pow_succ', mul_pow]
            field_simp [hr0.ne']
    · refine Filter.Eventually.of_forall fun _ _ ↦ ?_
      exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
    · exact intervalIntegrable_const (c := ∑' k : ℕ, bound k 0)
    · refine Filter.Eventually.of_forall fun θ _ ↦ ?_
      refine HasSum.const_smul _ ?_
      have hnorm_w : ‖(x : ℂ) * Complex.exp (2 * circleMap 0 r θ)‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le, Complex.norm_exp]
        have hre2 : (2 * circleMap 0 r θ).re ≤ 2 * r := by
          have h1 : (circleMap 0 r θ).re ≤ ‖circleMap 0 r θ‖ := Complex.re_le_norm _
          have h2 : ‖circleMap 0 r θ‖ = r := by simp [abs_of_pos hr0]
          rw [h2] at h1
          have h3 : (2 : ℂ) = (2 : ℝ) := by norm_cast
          rw [h3, Complex.re_ofReal_mul]
          linarith
        calc
          x * Real.exp ((2 * circleMap 0 r θ).re)
            ≤ x * Real.exp (2 * r) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre2) hx0.le
          _ < 1 := hq1
      have hgeom_c : HasSum (fun k : ℕ ↦ ((x : ℂ) * Complex.exp (2 * circleMap 0 r θ)) ^ k)
          (1 - (x : ℂ) * Complex.exp (2 * circleMap 0 r θ))⁻¹ :=
        hasSum_geometric_of_norm_lt_one hnorm_w
      have hmul := (hgeom_c.mul_left (Complex.exp (circleMap 0 r θ))).div_const
        ((circleMap 0 r θ) ^ (m + 1))
      convert hmul using 2 with k
      · dsimp only
        rw [mul_pow, ← Complex.exp_nat_mul]
        have hexp_eq : Complex.exp (circleMap 0 r θ) * Complex.exp (k * (2 * circleMap 0 r θ)) =
            Complex.exp ((2 * k + 1 : ℕ) * circleMap 0 r θ) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        congr 1
        rw [← hexp_eq]
        ring
      · rw [oddPowerGenFun_def, div_eq_mul_inv]
  rw [hterm, hsum.summable.tsum_mul_left ((m.factorial : ℂ) / (2 * Real.pi * Complex.I)),
    hsum.tsum_eq]

private lemma exp_two_mul_pole {x : ℝ} (hx0 : 0 < x) :
    (x : ℂ) * Complex.exp (2 * ((-(1 / 2 : ℝ) * Real.log x : ℝ) : ℂ)) = 1 := by
  have h2 : (2 : ℂ) * ((-(1 / 2 : ℝ) * Real.log x : ℝ) : ℂ) = ((-Real.log x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h2, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hx0, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hx0.ne', Complex.ofReal_one]

private lemma eq_pole_of_exp_eq_one {x R : ℝ} (hx0 : 0 < x)
    (hR : R < Real.sqrt ((-(1 / 2 : ℝ) * Real.log x) ^ 2 + Real.pi ^ 2))
    {z : ℂ} (hzR : z ∈ ball 0 R) (hz1 : (x : ℂ) * Complex.exp (2 * z) = 1) :
    z = ((-(1 / 2 : ℝ) * Real.log x : ℝ) : ℂ) := by
  set z₀ : ℝ := -(1 / 2 : ℝ) * Real.log x
  have hnorm : ‖(x : ℂ) * Complex.exp (2 * z)‖ = 1 := by rw [hz1, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le, Complex.norm_exp] at hnorm
  have h2re : (2 * z).re = 2 * z.re := by simp
  rw [h2re] at hnorm
  have hexp_re : Real.exp (2 * z.re) = Real.exp (2 * z₀) := by
    have h2z₀ : 2 * z₀ = -Real.log x := by dsimp [z₀]; ring
    rw [h2z₀, Real.exp_neg, Real.exp_log hx0]
    exact eq_inv_of_mul_eq_one_right hnorm
  have hre : z.re = z₀ := by
    have := Real.exp_injective hexp_re
    linarith
  have hnorm_lt : ‖z‖ < Real.sqrt (z₀ ^ 2 + Real.pi ^ 2) := by
    simpa [mem_ball, dist_zero_right] using hzR.trans hR
  have hsq : ‖z‖ ^ 2 < z₀ ^ 2 + Real.pi ^ 2 := by
    calc
      ‖z‖ ^ 2 < Real.sqrt (z₀ ^ 2 + Real.pi ^ 2) ^ 2 :=
        pow_lt_pow_left₀ hnorm_lt (norm_nonneg z) (by decide)
      _ = z₀ ^ 2 + Real.pi ^ 2 := Real.sq_sqrt (by positivity)
  have hnormSq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [hnormSq, hre] at hsq
  have him_sq : z.im ^ 2 < Real.pi ^ 2 := by linarith
  have him_abs : |z.im| < Real.pi := by
    have h1 : |z.im| ^ 2 < |Real.pi| ^ 2 := by
      simpa [sq_abs] using him_sq
    have h2 := lt_of_pow_lt_pow_left₀ 2 (abs_nonneg Real.pi) h1
    rwa [abs_of_pos Real.pi_pos] at h2
  have hexp_im : Complex.exp ((2 * z.im : ℝ) * Complex.I) = 1 := by
    have hsplit : 2 * z = (2 * (z₀ : ℂ)) + ((2 * z.im : ℝ) * Complex.I) := by
      apply Complex.ext <;> simp [hre]
    rw [hsplit, Complex.exp_add, ← mul_assoc, exp_two_mul_pole hx0, one_mul] at hz1
    exact hz1
  rcases Complex.exp_eq_one_iff.mp hexp_im with ⟨k, hk⟩
  have hkim : (2 * z.im : ℝ) = 2 * Real.pi * k := by
    have h1 := congrArg Complex.im hk
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1
  have hk_abs : |(k : ℝ)| < 1 := by
    have h1 : |2 * Real.pi * (k : ℝ)| < 2 * Real.pi * 1 := by
      rw [← hkim, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      linarith
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h1
    exact lt_of_mul_lt_mul_left h1 Real.two_pi_pos.le
  have hk_int : k = 0 := by
    rw [← Int.cast_abs] at hk_abs
    have h1 : |k| < (1 : ℤ) := by exact_mod_cast hk_abs
    rcases abs_lt.mp h1 with ⟨_, _⟩
    omega
  have him0 : z.im = 0 := by
    rw [hk_int, Int.cast_zero, mul_zero] at hkim
    linarith
  apply Complex.ext <;> simp [hre, him0]

/-- On the open disk of radius $R < \sqrt{z_0^2 + \pi^2}$ around $0$, the function
$g(z) + e^{z_0}/(2(z - z_0))$ extends holomorphically across the simple pole
$z_0 = -\frac{1}{2}\log x$. -/
theorem exists_differentiableOn_add_pole {x R : ℝ} (hx0 : 0 < x)
    (hR : R < Real.sqrt ((-(1 / 2 : ℝ) * Real.log x) ^ 2 + Real.pi ^ 2)) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧
      ∀ z ∈ ball 0 R, z ≠ ((-(1 / 2 : ℝ) * Real.log x : ℝ) : ℂ) →
        oddPowerGenFun x z = h z -
          Complex.exp ((-(1 / 2 : ℝ) * Real.log x : ℝ) : ℂ) /
            (2 * (z - ((-(1 / 2 : ℝ) * Real.log x : ℝ) : ℂ))) := by
  set z₀ : ℝ := -(1 / 2 : ℝ) * Real.log x
  set w₀ : ℂ := (z₀ : ℂ)
  let g₁ : ℂ → ℂ := fun w ↦ (x : ℂ) * Complex.exp (2 * w)
  have hg₁_diff : Differentiable ℂ g₁ :=
    (Complex.differentiable_exp.comp (differentiable_id.const_mul 2)).const_mul _
  have hg₁_w₀ : g₁ w₀ = 1 := exp_two_mul_pole hx0
  have hg₁_deriv : deriv g₁ w₀ = 2 := by
    have hd : HasDerivAt g₁ 2 w₀ := by
      refine HasDerivAt.congr_deriv
        (((Complex.hasDerivAt_exp (2 * w₀)).comp w₀
          ((hasDerivAt_id w₀).const_mul 2)).const_mul (x : ℂ)) ?_
      have h2 : (x : ℂ) * (Complex.exp (2 * w₀) * (2 * 1)) =
          2 * ((x : ℂ) * Complex.exp (2 * w₀)) := by ring
      rw [h2, exp_two_mul_pole hx0, mul_one]
    exact hd.deriv
  let q : ℂ → ℂ := dslope g₁ w₀
  have hq_diff : Differentiable ℂ q :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope univ_mem).mpr hg₁_diff.differentiableOn)
  have hq_ne : ∀ z ∈ ball 0 R, q z ≠ 0 := by
    intro z hz
    rcases eq_or_ne z w₀ with rfl | hne
    · dsimp [q]
      rw [dslope_same, hg₁_deriv]
      norm_num
    · intro hqz
      have hslope : (z - w₀) • q z = g₁ z - g₁ w₀ := sub_smul_dslope g₁ w₀ z
      rw [hqz, smul_zero, hg₁_w₀, eq_comm] at hslope
      exact hne (eq_pole_of_exp_eq_one hx0 hR hz (sub_eq_zero.mp hslope))
  let num : ℂ → ℂ := fun z ↦ Complex.exp w₀ * q z - 2 * Complex.exp z
  have hnum_diff : Differentiable ℂ num :=
    (hq_diff.const_mul _).sub (Complex.differentiable_exp.const_mul 2)
  have hnum_w₀ : num w₀ = 0 := by
    dsimp [num, q]
    rw [dslope_same, hg₁_deriv]
    ring
  refine ⟨fun z ↦ dslope num w₀ z / (2 * q z), ?_, ?_⟩
  · have hnum_q_diff : Differentiable ℂ (dslope num w₀) :=
      differentiableOn_univ.mp
        ((Complex.differentiableOn_dslope univ_mem).mpr hnum_diff.differentiableOn)
    intro z hz
    exact (hnum_q_diff.differentiableAt.div (hq_diff.differentiableAt.const_mul 2)
      (mul_ne_zero two_ne_zero (hq_ne z hz))).differentiableWithinAt
  · intro z hz hne
    dsimp only
    have hq_sub : 1 - (x : ℂ) * Complex.exp (2 * z) = -(z - w₀) * q z := by
      have h1 : (z - w₀) • q z = g₁ z - g₁ w₀ := sub_smul_dslope g₁ w₀ z
      rw [hg₁_w₀, smul_eq_mul] at h1
      dsimp [g₁] at h1
      linear_combination h1
    have hdsl : dslope num w₀ z = (z - w₀)⁻¹ * num z := by
      rw [dslope_of_ne num hne, slope_def_field, hnum_w₀, sub_zero, div_eq_inv_mul]
    have hq0 : q z ≠ 0 := hq_ne z hz
    have hzw0 : z - w₀ ≠ 0 := sub_ne_zero.mpr hne
    rw [oddPowerGenFun_def, hdsl, hq_sub]
    dsimp [num]
    field_simp [hq0, hzw0]
    ring

private lemma iteratedDeriv_sub_const_inv (w₀ : ℂ) (m : ℕ) (z : ℂ) (hz : z ≠ w₀) :
    iteratedDeriv m (fun w : ℂ ↦ (w - w₀)⁻¹) z =
      (-1 : ℂ) ^ m * (m.factorial : ℂ) * ((z - w₀) ^ (m + 1))⁻¹ := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    have hEq : iteratedDeriv m (fun w : ℂ ↦ (w - w₀)⁻¹) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (-1 : ℂ) ^ m * (m.factorial : ℂ) * ((w - w₀) ^ (m + 1))⁻¹ :=
      (isOpen_ne.eventually_mem hz).mono fun w hw ↦ ih w hw
    rw [iteratedDeriv_succ, hEq.deriv_eq]
    have hsub : z - w₀ ≠ 0 := sub_ne_zero.mpr hz
    have hpow : (z - w₀) ^ (m + 1) ≠ 0 := pow_ne_zero _ hsub
    have hd : HasDerivAt (fun w : ℂ ↦ (-1 : ℂ) ^ m * (m.factorial : ℂ) * ((w - w₀) ^ (m + 1))⁻¹)
        ((-1 : ℂ) ^ (m + 1) * ((m + 1).factorial : ℂ) * ((z - w₀) ^ (m + 2))⁻¹) z := by
      have h1_raw : HasDerivAt (fun w : ℂ ↦ (w - w₀) ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * (z - w₀) ^ (m + 1 - 1) * 1) z :=
        ((hasDerivAt_id z).sub_const w₀).pow (m + 1)
      have h1 : HasDerivAt (fun w : ℂ ↦ (w - w₀) ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * (z - w₀) ^ m) z := by
        convert h1_raw using 1
        simp
      have h2 := (h1.inv hpow).const_mul ((-1 : ℂ) ^ m * (m.factorial : ℂ))
      convert h2 using 1
      rw [Nat.factorial_succ]
      push_cast
      rw [pow_succ _ m, pow_succ _ (m + 1), pow_succ _ m]
      field_simp [hsub]
    exact hd.deriv

/-- Exponential remainder estimate for $S_m(x)$: with $z_0 = -\frac{1}{2}\log x$ and
$R = \sqrt{z_0^2 + 1} > z_0$, there exists $M \ge 0$ independent of $m$ such that
$\left|S_m(x) - \frac{m!\,e^{z_0}}{2 z_0^{m+1}}\right| \le \frac{m!\,M}{R^m}$ for all $m$. -/
theorem oddPowerSeries_asymptotic_remainder {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ,
      |oddPowerSeries m x -
        (m.factorial : ℝ) * Real.exp (-(1 / 2 : ℝ) * Real.log x) /
          (2 * (-(1 / 2 : ℝ) * Real.log x) ^ (m + 1))| ≤
      (m.factorial : ℝ) * M /
        (Real.sqrt ((-(1 / 2 : ℝ) * Real.log x) ^ 2 + 1)) ^ m := by
  set z₀ : ℝ := -(1 / 2 : ℝ) * Real.log x
  set w₀ : ℂ := (z₀ : ℂ)
  have hlog_neg : Real.log x < 0 := Real.log_neg hx0 hx1
  have hz₀_pos : 0 < z₀ := by dsimp [z₀]; linarith
  set R : ℝ := Real.sqrt (z₀ ^ 2 + 1)
  set R' : ℝ := Real.sqrt (z₀ ^ 2 + 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hz₀_lt_R : z₀ < R := by
    calc
      z₀ = Real.sqrt (z₀ ^ 2) := (Real.sqrt_sq hz₀_pos.le).symm
      _ < Real.sqrt (z₀ ^ 2 + 1) := Real.sqrt_lt_sqrt (sq_nonneg z₀) (by linarith)
  have hR_lt_R' : R < R' := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hpi_gt : (2 : ℝ) < Real.pi ^ 2 := by
    have h2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    nlinarith
  have hR'_lt : R' < Real.sqrt (z₀ ^ 2 + Real.pi ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  rcases exists_differentiableOn_add_pole hx0 hR'_lt with ⟨h, hh_diff, hh_eq⟩
  have hcl_sub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) R' :=
    closedBall_subset_ball hR_lt_R'
  have hh_cont : ContinuousOn h (closedBall (0 : ℂ) R) :=
    (hh_diff.mono hcl_sub).continuousOn
  obtain ⟨M₀, hM₀⟩ := isCompact_closedBall (0 : ℂ) R |>.exists_bound_of_continuousOn hh_cont
  refine ⟨max M₀ 0, le_max_right M₀ 0, fun m ↦ ?_⟩
  set r : ℝ := z₀ / 2
  have hr_pos : 0 < r := half_pos hz₀_pos
  have hr_lt_z₀ : r < z₀ := half_lt_self hz₀_pos
  have hr_lt_R : r < R := hr_lt_z₀.trans hz₀_lt_R
  have hS := oddPowerSeries_eq_circleIntegral (m := m) hx0 hx1 hr_pos hr_lt_z₀
  have h_decomp : (∮ z in C(0, r), oddPowerGenFun x z / z ^ (m + 1)) =
      (∮ z in C(0, r), h z / z ^ (m + 1)) -
        (Complex.exp w₀ / 2) * (∮ z in C(0, r), (z - w₀)⁻¹ / z ^ (m + 1)) := by
    have hcongr : (∮ z in C(0, r), oddPowerGenFun x z / z ^ (m + 1)) =
        ∮ z in C(0, r),
          (h z / z ^ (m + 1) - (Complex.exp w₀ / 2) * ((z - w₀)⁻¹ / z ^ (m + 1))) := by
      refine circleIntegral.integral_congr hr_pos.le fun z hz ↦ ?_
      have hz_norm : ‖z‖ = r := by simpa [mem_sphere_iff_norm] using hz
      have hz_ne : z ≠ w₀ := by
        intro hzw
        rw [hzw] at hz_norm
        have hw₀_norm : ‖w₀‖ = z₀ := by simp [w₀, abs_of_pos hz₀_pos]
        linarith
      have hz_ball : z ∈ ball (0 : ℂ) R' := by
        rw [mem_ball, dist_zero_right, hz_norm]
        exact hr_lt_R.trans hR_lt_R'
      have hh_z := hh_eq z hz_ball hz_ne
      change oddPowerGenFun x z = h z - Complex.exp w₀ / (2 * (z - w₀)) at hh_z
      rw [hh_z]
      field_simp [sub_ne_zero.mpr hz_ne]
    have hi1 : CircleIntegrable (fun z : ℂ ↦ h z / z ^ (m + 1)) 0 r := by
      refine ContinuousOn.circleIntegrable hr_pos.le ?_
      refine (hh_cont.mono (sphere_subset_closedBall.trans
        (closedBall_subset_closedBall hr_lt_R.le))).div (by fun_prop) fun z hz h0 ↦ ?_
      have hz_norm : ‖z‖ = r := by simpa [mem_sphere_iff_norm] using hz
      have hz0 : z ≠ 0 := by
        intro h0'
        rw [h0', norm_zero] at hz_norm
        linarith
      exact pow_ne_zero _ hz0 h0
    have hi2 : CircleIntegrable (fun z : ℂ ↦ (Complex.exp w₀ / 2) * ((z - w₀)⁻¹ / z ^ (m + 1)))
        0 r := by
      refine ContinuousOn.circleIntegrable hr_pos.le ?_
      refine continuousOn_const.mul (ContinuousOn.div ?_ (by fun_prop) fun z hz h0 ↦ ?_)
      · refine (continuous_id.sub continuous_const).continuousOn.inv₀ fun z hz hzw ↦ ?_
        have hz_norm : ‖z‖ = r := by simpa [mem_sphere_iff_norm] using hz
        have hzw' : z = w₀ := sub_eq_zero.mp hzw
        rw [hzw'] at hz_norm
        have hw₀_norm : ‖w₀‖ = z₀ := by simp [w₀, abs_of_pos hz₀_pos]
        linarith
      · have hz_norm : ‖z‖ = r := by simpa [mem_sphere_iff_norm] using hz
        have hz0 : z ≠ 0 := by
          intro h0'
          rw [h0', norm_zero] at hz_norm
          linarith
        exact pow_ne_zero _ hz0 h0
    rw [hcongr, circleIntegral.integral_sub hi1 hi2, circleIntegral.integral_const_mul]
  have hh_shift : (∮ z in C(0, r), h z / z ^ (m + 1)) = ∮ z in C(0, R), h z / z ^ (m + 1) := by
    have hdr : DifferentiableOn ℂ h (closedBall 0 r) :=
      hh_diff.mono (hcl_sub.trans' (closedBall_subset_closedBall hr_lt_R.le))
    have hdR : DifferentiableOn ℂ h (closedBall 0 R) := hh_diff.mono hcl_sub
    have hcr := hdr.circleIntegral_one_div_sub_center_pow_smul hr_pos m
    have hcR := hdR.circleIntegral_one_div_sub_center_pow_smul hR_pos m
    simp only [sub_zero, smul_eq_mul, div_eq_inv_mul, mul_one] at hcr hcR
    have h1 : (∮ z in C(0, r), h z * (z ^ (m + 1))⁻¹) =
        ∮ z in C(0, r), (z ^ (m + 1))⁻¹ * h z :=
      circleIntegral.integral_congr hr_pos.le fun z _ ↦ mul_comm _ _
    have h2 : (∮ z in C(0, R), h z * (z ^ (m + 1))⁻¹) =
        ∮ z in C(0, R), (z ^ (m + 1))⁻¹ * h z :=
      circleIntegral.integral_congr hR_pos.le fun z _ ↦ mul_comm _ _
    simp only [div_eq_mul_inv]
    rw [h1, h2, hcr, hcR]
  have hpole_int : (∮ z in C(0, r), (z - w₀)⁻¹ / z ^ (m + 1)) =
      (2 * Real.pi * Complex.I / m.factorial) *
        (-((m.factorial : ℂ) / w₀ ^ (m + 1))) := by
    have hd_inv : DifferentiableOn ℂ (fun z : ℂ ↦ (z - w₀)⁻¹) (closedBall 0 r) := by
      intro z hz
      have hz_le : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hz
      have hzw : z - w₀ ≠ 0 := by
        intro h0
        have hzw' : z = w₀ := sub_eq_zero.mp h0
        rw [hzw'] at hz_le
        have hw₀_norm : ‖w₀‖ = z₀ := by simp [w₀, abs_of_pos hz₀_pos]
        linarith
      exact ((differentiableAt_id.sub_const w₀).inv hzw).differentiableWithinAt
    have hc := hd_inv.circleIntegral_one_div_sub_center_pow_smul hr_pos m
    simp only [sub_zero, smul_eq_mul, div_eq_inv_mul, mul_one] at hc
    have h0_ne : (0 : ℂ) ≠ w₀ := by
      intro h0
      have : (0 : ℝ) = z₀ := by simpa [w₀] using congrArg Complex.re h0
      linarith
    rw [iteratedDeriv_sub_const_inv w₀ m 0 h0_ne, zero_sub] at hc
    have h1 : (∮ z in C(0, r), (z - w₀)⁻¹ * (z ^ (m + 1))⁻¹) =
        ∮ z in C(0, r), (z ^ (m + 1))⁻¹ * (z - w₀)⁻¹ :=
      circleIntegral.integral_congr hr_pos.le fun z _ ↦ mul_comm _ _
    simp only [div_eq_mul_inv]
    rw [h1, hc, mul_comm ((m.factorial : ℂ)⁻¹)]
    congr 1
    have hw₀ : w₀ ≠ 0 := by
      intro h0
      have : z₀ = 0 := by simpa [w₀] using congrArg Complex.re h0
      linarith
    have hpow : w₀ ^ (m + 1) ≠ 0 := pow_ne_zero _ hw₀
    have hneg : (-w₀) ^ (m + 1) = (-1 : ℂ) ^ (m + 1) * w₀ ^ (m + 1) := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hneg, pow_succ (-1 : ℂ) m]
    field_simp [hpow]
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hw₀ : w₀ ≠ 0 := by
    intro h0
    have : z₀ = 0 := by simpa [w₀] using congrArg Complex.re h0
    linarith
  have hpow : w₀ ^ (m + 1) ≠ 0 := pow_ne_zero _ hw₀
  have hdiff_eq : ((oddPowerSeries m x : ℝ) : ℂ) -
      ((m.factorial : ℂ) * Complex.exp w₀ / (2 * w₀ ^ (m + 1))) =
      (m.factorial : ℂ) * ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C(0, R), h z / z ^ (m + 1)) := by
    rw [hS, h_decomp, hh_shift, hpole_int, smul_eq_mul]
    field_simp [hpi, hfac, hpow]
    ring
  have hlead_cast : (((m.factorial : ℝ) * Real.exp z₀ / (2 * z₀ ^ (m + 1)) : ℝ) : ℂ) =
      (m.factorial : ℂ) * Complex.exp w₀ / (2 * w₀ ^ (m + 1)) := by
    dsimp [w₀]
    push_cast
    rfl
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hlead_cast, hdiff_eq, norm_mul,
    Complex.norm_natCast]
  have hcircle_bound := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f := fun z : ℂ ↦ h z / z ^ (m + 1)) (c := 0) (R := R) (C := max M₀ 0 / R ^ (m + 1))
    hR_pos.le fun z hz ↦ by
      have hz_norm : ‖z‖ = R := by simpa [mem_sphere_iff_norm] using hz
      rw [norm_div, norm_pow, hz_norm]
      exact div_le_div_of_nonneg_right
        ((hM₀ z (sphere_subset_closedBall hz)).trans (le_max_left M₀ 0)) (by positivity)
  calc
    (m.factorial : ℝ) *
        ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, R), h z / z ^ (m + 1)‖
      ≤ (m.factorial : ℝ) * (R * (max M₀ 0 / R ^ (m + 1))) := by gcongr
    _ = (m.factorial : ℝ) * max M₀ 0 / R ^ m := by
        rw [pow_succ']
        field_simp [hR_pos.ne']

/-- Asymptotic ratio of consecutive odd-power series: for every $x \in (0, 1)$,
$$\lim_{m \to \infty} \frac{1}{m}\,\frac{S_{m+1}(x)}{S_m(x)} = \frac{2}{-\log x}.$$ -/
theorem tendsto_oddPowerSeries_ratio {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun m : ℕ ↦ (1 / (m : ℝ)) * (oddPowerSeries (m + 1) x / oddPowerSeries m x))
      atTop (𝓝 (2 / (-Real.log x))) := by
  set z₀ : ℝ := -(1 / 2 : ℝ) * Real.log x
  set R : ℝ := Real.sqrt (z₀ ^ 2 + 1)
  have hlog_neg : Real.log x < 0 := Real.log_neg hx0 hx1
  have hz₀_pos : 0 < z₀ := by dsimp [z₀]; linarith
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hz₀_lt_R : z₀ < R := by
    calc
      z₀ = Real.sqrt (z₀ ^ 2) := (Real.sqrt_sq hz₀_pos.le).symm
      _ < Real.sqrt (z₀ ^ 2 + 1) := Real.sqrt_lt_sqrt (sq_nonneg z₀) (by linarith)
  rcases oddPowerSeries_asymptotic_remainder hx0 hx1 with ⟨M, hM0, hrem⟩
  let A : ℕ → ℝ := fun m ↦ (m.factorial : ℝ) * Real.exp z₀ / (2 * z₀ ^ (m + 1))
  have hA_pos : ∀ m : ℕ, 0 < A m := fun m ↦ by
    dsimp [A]
    positivity
  let err : ℕ → ℝ := fun m ↦ (oddPowerSeries m x - A m) / A m
  have herr_bound : ∀ m : ℕ, |err m| ≤ (2 * z₀ * M / Real.exp z₀) * (z₀ / R) ^ m := by
    intro m
    dsimp [err]
    rw [abs_div, abs_of_pos (hA_pos m)]
    have h1 := hrem m
    calc
      |oddPowerSeries m x - A m| / A m
        ≤ ((m.factorial : ℝ) * M / R ^ m) / A m :=
          div_le_div_of_nonneg_right h1 (hA_pos m).le
      _ = (2 * z₀ * M / Real.exp z₀) * (z₀ / R) ^ m := by
          dsimp [A]
          rw [div_pow, pow_succ' z₀ m]
          have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          have hexp : Real.exp z₀ ≠ 0 := Real.exp_ne_zero z₀
          field_simp [hfac, hexp, hz₀_pos.ne', hR_pos.ne']
  have hq0 : 0 ≤ z₀ / R := div_nonneg hz₀_pos.le hR_pos.le
  have hq1 : z₀ / R < 1 := (div_lt_one hR_pos).mpr hz₀_lt_R
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ by simpa using herr_bound m) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul
      (2 * z₀ * M / Real.exp z₀)
  have h1_err : Tendsto (fun m : ℕ ↦ 1 + err m) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add herr_tendsto
  have h1_err_succ : Tendsto (fun m : ℕ ↦ 1 + err (m + 1)) atTop (𝓝 1) :=
    h1_err.comp (tendsto_add_atTop_nat 1)
  have hratio_err : Tendsto (fun m : ℕ ↦ (1 + err (m + 1)) / (1 + err m)) atTop (𝓝 1) := by
    have hdiv := h1_err_succ.div h1_err one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  have hm_ratio : Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ) / (m : ℝ)) * (1 / z₀)) atTop (𝓝 (1 / z₀)) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + 1 / (m : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h2 : Tendsto (fun m : ℕ ↦ (m + 1 : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm0]
    simpa using h2.mul_const (1 / z₀)
  have hprod : Tendsto (fun m : ℕ ↦
      (((m + 1 : ℝ) / (m : ℝ)) * (1 / z₀)) * ((1 + err (m + 1)) / (1 + err m)))
      atTop (𝓝 (1 / z₀)) := by
    simpa using hm_ratio.mul hratio_err
  have hlim_eq : 1 / z₀ = 2 / (-Real.log x) := by
    dsimp [z₀]
    field_simp [hlog_neg.ne]
  rw [← hlim_eq]
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hAm_ne : A m ≠ 0 := (hA_pos m).ne'
  have hSm : oddPowerSeries m x = A m * (1 + err m) := by
    dsimp [err]
    field_simp [hAm_ne]
    ring
  have hSm1 : oddPowerSeries (m + 1) x = A (m + 1) * (1 + err (m + 1)) := by
    dsimp [err]
    have hAm1_ne : A (m + 1) ≠ 0 := (hA_pos (m + 1)).ne'
    field_simp [hAm1_ne]
    ring
  have hA_ratio : A (m + 1) / A m = (m + 1 : ℝ) / z₀ := by
    dsimp [A]
    rw [Nat.factorial_succ, pow_succ' z₀ (m + 1), Nat.cast_mul, Nat.cast_add_one]
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hexp : Real.exp z₀ ≠ 0 := Real.exp_ne_zero z₀
    field_simp [hfac, hexp, hz₀_pos.ne']
  rw [hSm1, hSm]
  calc
    (((m + 1 : ℝ) / (m : ℝ)) * (1 / z₀)) * ((1 + err (m + 1)) / (1 + err m))
      = (1 / (m : ℝ)) * ((A (m + 1) / A m) * ((1 + err (m + 1)) / (1 + err m))) := by
        rw [hA_ratio]
        ring
    _ = (1 / (m : ℝ)) * ((A (m + 1) * (1 + err (m + 1))) / (A m * (1 + err m))) := by
        rw [div_mul_div_comm]

/-- Concrete evaluation $S_0(1/2) = 2$. -/
theorem oddPowerSeries_zero_half : oddPowerSeries 0 (1 / 2) = 2 := by
  rw [oddPowerSeries_zero (by norm_num)]
  norm_num

/-- Concrete evaluation $S_1(1/2) = 6$. -/
theorem oddPowerSeries_one_half : oddPowerSeries 1 (1 / 2) = 6 := by
  rw [oddPowerSeries_one (by norm_num)]
  norm_num

/-- Concrete specialization of the ratio limit at $x = 1/2$:
$$\lim_{m \to \infty} \frac{1}{m}\,\frac{S_{m+1}(1/2)}{S_m(1/2)} = \frac{2}{\log 2}.$$ -/
theorem tendsto_oddPowerSeries_ratio_half :
    Tendsto
      (fun m : ℕ ↦ (1 / (m : ℝ)) * (oddPowerSeries (m + 1) (1 / 2) / oddPowerSeries m (1 / 2)))
      atTop (𝓝 (2 / Real.log 2)) := by
  have h := tendsto_oddPowerSeries_ratio (x := 1 / 2) (by norm_num) (by norm_num)
  have hlog : -Real.log (1 / 2 : ℝ) = Real.log 2 := by
    rw [one_div, Real.log_inv, neg_neg]
  rwa [hlog] at h

end Papers.arxiv_2602_20192
