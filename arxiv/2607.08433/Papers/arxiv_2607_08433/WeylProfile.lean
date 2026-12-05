/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization by Google DeepMind / The Formal Papers
   contributors) from: Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš, "A note on
   the convergence of the eigenvalues in a subdomain to the continuous spectrum",
   arXiv:2607.08433v1, https://arxiv.org/abs/2607.08433. Original paper copyright (c) 2026
   Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# One-Dimensional Oscillatory Profiles and Riemann--Lebesgue Asymptotics

This module formalizes the one-dimensional profile functions and integral asymptotics used in
Section 3 (`sec:proof` and `sec:appendix`) of `arXiv:2607.08433`:

* `f_n(t) = \sin(nt)(1 - n t^2)_+`, supported on `[-1/\sqrt{n}, 1/\sqrt{n}]`;
* the smooth interior polynomial-trigonometric factor `\widetilde{f}_n(t) = \sin(nt)(1 - n t^2)`
  and its derivative `\widetilde{f}_n'(t) = n\cos(nt)(1 - n t^2) - 2nt\sin(nt)`;
* the rescaled `L^2` asymptotics
  `\sqrt{n}\int_{-1/\sqrt{n}}^{1/\sqrt{n}} |f_n(t)|^2\,dt \to \frac{8}{15}` and
  `n^{-3/2}\int_{-1/\sqrt{n}}^{1/\sqrt{n}} |\widetilde{f}_n'(t)|^2\,dt \to \frac{8}{15}`,
  proved via the substitution `t = s/\sqrt{n}` and integration by parts for
  `\int_{-1}^1 (1 - s^2)^2 \cos(2\sqrt{n}\,s)\,ds \to 0`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2607.08433v1`):
  Equations `\eqref{eq:midterm}` and the asymptotic derivations on lines 352--400 and 641--711.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_08433

open Filter MeasureTheory Set Topology
open scoped Real Topology

/-- The compactly supported 1D oscillatory profile `f_n(t) = \sin(nt)(1 - n t^2)_+`. -/
def weylProfile1D (n : ℕ) (t : ℝ) : ℝ :=
  Real.sin (n * t) * max (1 - n * t ^ 2) 0

theorem weylProfile1D_def (n : ℕ) (t : ℝ) :
    weylProfile1D n t = Real.sin (n * t) * max (1 - n * t ^ 2) 0 := rfl

/-- The smooth (`C^\infty`) interior factor `\widetilde{f}_n(t) = \sin(nt)(1 - n t^2)`. -/
def weylSmooth1D (n : ℕ) (t : ℝ) : ℝ :=
  Real.sin (n * t) * (1 - n * t ^ 2)

theorem weylSmooth1D_def (n : ℕ) (t : ℝ) :
    weylSmooth1D n t = Real.sin (n * t) * (1 - n * t ^ 2) := rfl

/-- Exact derivative `\widetilde{f}_n'(t) = n\cos(nt)(1 - n t^2) - 2nt\sin(nt)`. -/
def weylSmooth1DDeriv (n : ℕ) (t : ℝ) : ℝ :=
  n * Real.cos (n * t) * (1 - n * t ^ 2) - 2 * n * t * Real.sin (n * t)

theorem weylSmooth1DDeriv_def (n : ℕ) (t : ℝ) :
    weylSmooth1DDeriv n t =
      n * Real.cos (n * t) * (1 - n * t ^ 2) - 2 * n * t * Real.sin (n * t) := rfl

/-- `weylSmooth1D n` is smooth (`C^\infty`) on `\mathbb{R}`. -/
theorem contDiff_weylSmooth1D (n : ℕ) : ContDiff ℝ ⊤ (weylSmooth1D n) := by
  unfold weylSmooth1D
  fun_prop

/-- `weylSmooth1DDeriv n` is smooth (`C^\infty`) on `\mathbb{R}`. -/
theorem contDiff_weylSmooth1DDeriv (n : ℕ) : ContDiff ℝ ⊤ (weylSmooth1DDeriv n) := by
  unfold weylSmooth1DDeriv
  fun_prop

/-- Pointwise derivative of `weylSmooth1D n`. -/
theorem hasDerivAt_weylSmooth1D (n : ℕ) (t : ℝ) :
    HasDerivAt (weylSmooth1D n) (weylSmooth1DDeriv n t) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.sin (n * x)) (n * Real.cos (n * t)) t := by
    have hmul : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * x) n t := by
      simpa using (hasDerivAt_id t).const_mul (n : ℝ)
    simpa [mul_comm] using hmul.sin
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - (n : ℝ) * x ^ 2) (-2 * (n : ℝ) * t) t := by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
      convert (hasDerivAt_id t).mul (hasDerivAt_id t) using 1
      · ext x; dsimp only [Pi.mul_apply, id_eq]; ring
      · dsimp only [id_eq]; ring
    convert (hsq.const_mul (n : ℝ)).const_sub 1 using 1
    ring
  convert h1.mul h2 using 1
  · ext x; rfl
  · unfold weylSmooth1DDeriv; ring

/-- For `|t| \le 1/\sqrt{n}`, `weylProfile1D n t = weylSmooth1D n t`. -/
theorem weylProfile1D_eq_weylSmooth1D_of_abs_le {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : |t| ≤ 1 / Real.sqrt n) :
    weylProfile1D n t = weylSmooth1D n t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq : t ^ 2 ≤ 1 / (n : ℝ) := by
    have h1 : |t| ^ 2 ≤ (1 / Real.sqrt n) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs, one_div_pow, Real.sq_sqrt hn_pos.le] at h1
    exact h1
  have hnonneg : 0 ≤ 1 - (n : ℝ) * t ^ 2 := by
    have : (n : ℝ) * t ^ 2 ≤ 1 := (le_div_iff₀' hn_pos).mp hsq
    linarith
  simp [weylProfile1D, weylSmooth1D, max_eq_left hnonneg]

/-- Outside `(-1/\sqrt{n}, 1/\sqrt{n})`, `weylProfile1D n t = 0`. -/
theorem weylProfile1D_eq_zero_of_abs_ge {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : 1 / Real.sqrt n ≤ |t|) :
    weylProfile1D n t = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq : 1 / (n : ℝ) ≤ t ^ 2 := by
    have h1 : (1 / Real.sqrt n) ^ 2 ≤ |t| ^ 2 :=
      pow_le_pow_left₀ (by positivity) ht 2
    rw [sq_abs, one_div_pow, Real.sq_sqrt hn_pos.le] at h1
    exact h1
  have hnonpos : 1 - (n : ℝ) * t ^ 2 ≤ 0 := by
    have : 1 ≤ (n : ℝ) * t ^ 2 := (div_le_iff₀' hn_pos).mp hsq
    linarith
  simp [weylProfile1D, max_eq_right hnonpos]

/-- `weylSmooth1D n` vanishes at `t = 1 / \sqrt{n}` for `n \ge 1`. -/
theorem weylSmooth1D_at_inv_sqrt {n : ℕ} (hn : 1 ≤ n) :
    weylSmooth1D n (1 / Real.sqrt n) = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  unfold weylSmooth1D
  rw [one_div_pow, Real.sq_sqrt hn_pos.le, mul_one_div_cancel hn_pos.ne', sub_self, mul_zero]

/-- `weylSmooth1D n` vanishes at `t = -1 / \sqrt{n}` for `n \ge 1`. -/
theorem weylSmooth1D_at_neg_inv_sqrt {n : ℕ} (hn : 1 ≤ n) :
    weylSmooth1D n (-(1 / Real.sqrt n)) = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  unfold weylSmooth1D
  rw [neg_sq, one_div_pow, Real.sq_sqrt hn_pos.le, mul_one_div_cancel hn_pos.ne',
    sub_self, mul_zero]

/-- Trigonometric half-angle identity `\sin^2\theta = (1 - \cos(2\theta))/2`. -/
theorem sin_sq_eq_half_sub_cos (θ : ℝ) :
    Real.sin θ ^ 2 = 1 / 2 - 1 / 2 * Real.cos (2 * θ) := by
  have hcos := Real.cos_two_mul θ
  have hpyth := Real.sin_sq_add_cos_sq θ
  linarith

/-- Trigonometric half-angle identity `\cos^2\theta = (1 + \cos(2\theta))/2`. -/
theorem cos_sq_eq_half_add_cos (θ : ℝ) :
    Real.cos θ ^ 2 = 1 / 2 + 1 / 2 * Real.cos (2 * θ) := by
  have hcos := Real.cos_two_mul θ
  linarith

/-- Exact polynomial integral `\int_{-1}^{1} (1 - s^2)^2\,ds = 16/15`. -/
theorem integral_one_sub_sq_sq :
    ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ 2 = 16 / 15 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (-1 : ℝ)) (b := 1)
    (f := fun s : ℝ ↦ s - 2 * s ^ 3 / 3 + s ^ 5 / 5)
    (f' := fun s : ℝ ↦ (1 - s ^ 2) ^ 2)
    (fun s _ ↦ by
      have hid := hasDerivAt_id s
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
        convert hid.mul hid using 1
        · ext x; dsimp only [Pi.mul_apply, id_eq]; ring
        · dsimp only [id_eq]; ring
      have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * s ^ 2) s := by
        convert hid.mul h2 using 1
        · ext x; dsimp only [Pi.mul_apply, id_eq]; ring
        · dsimp only [id_eq]; ring
      have h5 : HasDerivAt (fun x : ℝ ↦ x ^ 5) (5 * s ^ 4) s := by
        convert h2.mul h3 using 1
        · ext x; dsimp only [Pi.mul_apply]; ring
        · ring
      have hsum : HasDerivAt (fun x : ℝ ↦ x - 2 * x ^ 3 / 3 + x ^ 5 / 5)
          (1 - 2 * (3 * s ^ 2) / 3 + 5 * s ^ 4 / 5) s :=
        (hid.sub ((h3.const_mul 2).div_const 3)).add (h5.div_const 5)
      convert hsum using 1
      ring)
    ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s ^ 2) ^ 2).intervalIntegrable _ _)
  rw [hftc]
  norm_num

/-- Integration-by-parts Riemann--Lebesgue limit:
`\lim_{n \to \infty} \int_{-1}^{1} (1 - s^2)^2 \cos(2\sqrt{n}\,s)\,ds = 0`. -/
theorem tendsto_integral_one_sub_sq_sq_mul_cos :
    Tendsto (fun n : ℕ ↦ ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ 2 * Real.cos (2 * Real.sqrt n * s))
      atTop (𝓝 0) := by
  have hbound : ∀ n : ℕ, 1 ≤ n →
      |∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ 2 * Real.cos (2 * Real.sqrt n * s)| ≤
        8 / Real.sqrt n := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (-1 : ℝ)) (b := 1)
      (u := fun s : ℝ ↦ (1 - s ^ 2) ^ 2)
      (v := fun s : ℝ ↦ Real.sin (2 * Real.sqrt n * s) / (2 * Real.sqrt n))
      (u' := fun s : ℝ ↦ -4 * s * (1 - s ^ 2))
      (v' := fun s : ℝ ↦ Real.cos (2 * Real.sqrt n * s))
      (fun s _ ↦ by
        have hid := hasDerivAt_id s
        have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
          convert hid.mul hid using 1
          · ext x; dsimp only [Pi.mul_apply, id_eq]; ring
          · dsimp only [id_eq]; ring
        have h1s := hsq.const_sub 1
        convert h1s.mul h1s using 1
        · ext x; dsimp only [Pi.mul_apply]; ring
        · ring)
      (fun s _ ↦ by
        have hmul : HasDerivAt (fun x : ℝ ↦ 2 * Real.sqrt n * x) (2 * Real.sqrt n) s := by
          simpa using (hasDerivAt_id s).const_mul (2 * Real.sqrt n)
        convert (hmul.sin).div_const (2 * Real.sqrt n) using 1
        field_simp)
      ((by fun_prop : Continuous fun s : ℝ ↦ -4 * s * (1 - s ^ 2)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.cos (2 * Real.sqrt n * s)).intervalIntegrable _ _)
    have hu1 : (1 - (1 : ℝ) ^ 2) ^ 2 = 0 := by norm_num
    have hum1 : (1 - (-1 : ℝ) ^ 2) ^ 2 = 0 := by norm_num
    rw [hu1, hum1, zero_mul, zero_mul, sub_zero] at hibp
    rw [hibp, zero_sub, abs_neg]
    calc |∫ s in (-1 : ℝ)..1,
            (-4 * s * (1 - s ^ 2)) * (Real.sin (2 * Real.sqrt n * s) / (2 * Real.sqrt n))|
        ≤ ∫ s in (-1 : ℝ)..1,
            |(-4 * s * (1 - s ^ 2)) * (Real.sin (2 * Real.sqrt n * s) / (2 * Real.sqrt n))| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _s in (-1 : ℝ)..1, 4 / Real.sqrt n := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            ((by fun_prop : Continuous fun s : ℝ ↦
              |(-4 * s * (1 - s ^ 2)) *
                (Real.sin (2 * Real.sqrt n * s) / (2 * Real.sqrt n))|).intervalIntegrable _ _)
            intervalIntegrable_const fun s hs ↦ ?_
          rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt n)]
          have hs_abs : |s| ≤ 1 := abs_le.mpr hs
          have h1s_nonneg : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
          have h1s_le : |1 - s ^ 2| ≤ 1 := by
            rw [abs_of_nonneg h1s_nonneg]
            nlinarith [sq_nonneg s]
          have h4s : |-4 * s * (1 - s ^ 2)| ≤ 4 := by
            rw [abs_mul, abs_mul, show |-4| = (4 : ℝ) by norm_num]
            nlinarith [abs_nonneg s, abs_nonneg (1 - s ^ 2)]
          have hsin : |Real.sin (2 * Real.sqrt n * s)| ≤ 1 := Real.abs_sin_le_one _
          calc |-4 * s * (1 - s ^ 2)| * (|Real.sin (2 * Real.sqrt n * s)| / (2 * Real.sqrt n))
              ≤ 4 * (1 / (2 * Real.sqrt n)) := by gcongr
            _ ≤ 4 / Real.sqrt n := by
                rw [mul_one_div, div_le_div_iff₀ (by positivity) hsn_pos]
                nlinarith
      _ = 8 / Real.sqrt n := by
          rw [intervalIntegral.integral_const]
          norm_num
          ring
  have hlim_rhs : Tendsto (fun n : ℕ ↦ 8 / Real.sqrt n) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.div_atTop hsqrt
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hlim_rhs
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hbound n hn

/-- Change of variables `t = s / \sqrt{n}` on `[-1/\sqrt{n}, 1/\sqrt{n}]`:
`\int_{-1/\sqrt{n}}^{1/\sqrt{n}} g(t)\,dt = \frac{1}{\sqrt{n}} \int_{-1}^{1} g(s/\sqrt{n})\,ds`. -/
theorem integral_rescale_inv_sqrt {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) :
    ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), g t =
      (1 / Real.sqrt n) * ∫ s in (-1 : ℝ)..1, g (s / Real.sqrt n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsub := intervalIntegral.integral_comp_div g hsn_pos.ne' (a := (-1 : ℝ)) (b := 1)
  have ha : (-1 : ℝ) / Real.sqrt n = -(1 / Real.sqrt n) := by ring
  have hb : (1 : ℝ) / Real.sqrt n = 1 / Real.sqrt n := rfl
  rw [ha, hb, smul_eq_mul] at hsub
  rw [hsub, one_div, ← mul_assoc, inv_mul_cancel₀ hsn_pos.ne', one_mul]

/-- Exact rescaled `L^2` formula for `weylProfile1D n` (`n \ge 1`). -/
theorem integral_weylProfile1D_sq {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylProfile1D n t ^ 2 =
      (1 / Real.sqrt n) * ∫ s in (-1 : ℝ)..1, Real.sin (Real.sqrt n * s) ^ 2 * (1 - s ^ 2) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  rw [integral_rescale_inv_sqrt hn]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
  have habs : |s / Real.sqrt n| ≤ 1 / Real.sqrt n := by
    rw [abs_div, abs_of_pos hsn_pos, div_le_div_iff_of_pos_right hsn_pos]
    exact abs_le.mpr hs
  rw [weylProfile1D_eq_weylSmooth1D_of_abs_le hn habs]
  unfold weylSmooth1D
  have harg1 : (n : ℝ) * (s / Real.sqrt n) = Real.sqrt n * s := by
    calc (n : ℝ) * (s / Real.sqrt n)
        = (Real.sqrt n * Real.sqrt n) * (s / Real.sqrt n) := by rw [Real.mul_self_sqrt hn_pos.le]
      _ = Real.sqrt n * s := by field_simp
  have harg2 : (n : ℝ) * (s / Real.sqrt n) ^ 2 = s ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn_pos.le]
    field_simp
  rw [harg1, harg2, mul_pow]

/-- Exact rescaled `L^2` formula for `weylSmooth1DDeriv n` (`n \ge 1`). -/
theorem integral_weylSmooth1DDeriv_sq {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylSmooth1DDeriv n t ^ 2 =
      (n : ℝ) * Real.sqrt n *
        ∫ s in (-1 : ℝ)..1,
          (Real.cos (Real.sqrt n * s) * (1 - s ^ 2) -
            (2 / Real.sqrt n) * s * Real.sin (Real.sqrt n * s)) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  rw [integral_rescale_inv_sqrt hn]
  have hcongr :
      ∫ s in (-1 : ℝ)..1, weylSmooth1DDeriv n (s / Real.sqrt n) ^ 2 =
      (n : ℝ) ^ 2 * ∫ s in (-1 : ℝ)..1,
        (Real.cos (Real.sqrt n * s) * (1 - s ^ 2) -
          (2 / Real.sqrt n) * s * Real.sin (Real.sqrt n * s)) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    unfold weylSmooth1DDeriv
    have harg1 : (n : ℝ) * (s / Real.sqrt n) = Real.sqrt n * s := by
      calc (n : ℝ) * (s / Real.sqrt n)
          = (Real.sqrt n * Real.sqrt n) * (s / Real.sqrt n) := by rw [Real.mul_self_sqrt hn_pos.le]
        _ = Real.sqrt n * s := by field_simp
    have harg2 : (n : ℝ) * (s / Real.sqrt n) ^ 2 = s ^ 2 := by
      rw [div_pow, Real.sq_sqrt hn_pos.le]
      field_simp
    rw [harg1, harg2]
    have h2n : 2 * (n : ℝ) * (s / Real.sqrt n) =
        (n : ℝ) * ((2 / Real.sqrt n) * s) := by ring
    rw [h2n]
    ring
  rw [hcongr]
  have hpref : (1 / Real.sqrt n) * (n : ℝ) ^ 2 = (n : ℝ) * Real.sqrt n := by
    calc (1 / Real.sqrt n) * (n : ℝ) ^ 2
        = (1 / Real.sqrt n) * ((Real.sqrt n * Real.sqrt n) * (n : ℝ)) := by
            rw [Real.mul_self_sqrt hn_pos.le]; ring
      _ = (n : ℝ) * Real.sqrt n := by field_simp
  rw [← mul_assoc, hpref]

/-- Asymptotic limit of the normalized 1D `L^2` norm:
`\lim_{n \to \infty} \sqrt{n}\int_{-1/\sqrt{n}}^{1/\sqrt{n}} |f_n(t)|^2\,dt = \frac{8}{15}`. -/
theorem tendsto_sqrt_mul_integral_weylProfile1D_sq :
    Tendsto
      (fun n : ℕ ↦ Real.sqrt n *
        ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylProfile1D n t ^ 2)
      atTop (𝓝 ((8 / 15 : ℝ))) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      Real.sqrt n *
          ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylProfile1D n t ^ 2 =
        (8 / 15 : ℝ) - (1 / 2) *
          ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ 2 * Real.cos (2 * Real.sqrt n * s) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    rw [integral_weylProfile1D_sq hn, ← mul_assoc, mul_one_div_cancel hsn_pos.ne', one_mul]
    have hrew : (fun s : ℝ ↦ Real.sin (Real.sqrt n * s) ^ 2 * (1 - s ^ 2) ^ 2) =
        fun s : ℝ ↦ (1 / 2) * (1 - s ^ 2) ^ 2 -
          (1 / 2) * ((1 - s ^ 2) ^ 2 * Real.cos (2 * Real.sqrt n * s)) := by
      funext s
      rw [sin_sq_eq_half_sub_cos]
      simp only [mul_assoc]
      ring
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 - s ^ 2) ^ 2) volume (-1) 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦ (1 / 2 : ℝ) * (1 - s ^ 2) ^ 2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun s : ℝ ↦ (1 / 2 : ℝ) * ((1 - s ^ 2) ^ 2 * Real.cos (2 * Real.sqrt n * s)))
        volume (-1) 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦
        (1 / 2 : ℝ) * ((1 - s ^ 2) ^ 2 * Real.cos (2 * Real.sqrt n * s))).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_one_sub_sq_sq]
    ring
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have hlim : Tendsto
      (fun n : ℕ ↦ (8 / 15 : ℝ) - (1 / 2) *
        ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ 2 * Real.cos (2 * Real.sqrt n * s))
      atTop (𝓝 ((8 / 15 : ℝ) - (1 / 2) * 0)) :=
    tendsto_const_nhds.sub (tendsto_integral_one_sub_sq_sq_mul_cos.const_mul (1 / 2 : ℝ))
  simpa using hlim

/-- Asymptotic limit of the normalized 1D `H^1` semi-norm:
`\lim_{n \to \infty} \frac{1}{n\sqrt{n}}\int_{-1/\sqrt{n}}^{1/\sqrt{n}} |\widetilde{f}_n'(t)|^2\,dt
= \frac{8}{15}`. -/
theorem tendsto_inv_n_pow_integral_weylSmooth1DDeriv_sq :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * Real.sqrt n)⁻¹ *
        ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylSmooth1DDeriv n t ^ 2)
      atTop (𝓝 ((8 / 15 : ℝ))) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) * Real.sqrt n)⁻¹ *
          (∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylSmooth1DDeriv n t ^ 2) =
        (8 / 15 : ℝ) +
          (1 / 2) * (∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ 2 * Real.cos (2 * Real.sqrt n * s)) -
          (4 / Real.sqrt n) *
            (∫ s in (-1 : ℝ)..1,
              s * (1 - s ^ 2) * Real.cos (Real.sqrt n * s) * Real.sin (Real.sqrt n * s)) +
          (4 / (n : ℝ)) * (∫ s in (-1 : ℝ)..1, s ^ 2 * Real.sin (Real.sqrt n * s) ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    rw [integral_weylSmooth1DDeriv_sq hn, ← mul_assoc,
      inv_mul_cancel₀ (mul_pos hn_pos hsn_pos).ne', one_mul]
    have hrew :
        (fun s : ℝ ↦
          (Real.cos (Real.sqrt n * s) * (1 - s ^ 2) -
            (2 / Real.sqrt n) * s * Real.sin (Real.sqrt n * s)) ^ 2) =
        fun s : ℝ ↦
          ((1 / 2) * (1 - s ^ 2) ^ 2 +
            (1 / 2) * ((1 - s ^ 2) ^ 2 * Real.cos (2 * Real.sqrt n * s))) -
          (4 / Real.sqrt n) *
            (s * (1 - s ^ 2) * Real.cos (Real.sqrt n * s) * Real.sin (Real.sqrt n * s)) +
          (4 / (n : ℝ)) * (s ^ 2 * Real.sin (Real.sqrt n * s) ^ 2) := by
      funext s
      have hsq_sn : (2 / Real.sqrt n) ^ 2 = 4 / (n : ℝ) := by
        rw [div_pow, Real.sq_sqrt hn_pos.le]
        norm_num
      calc (Real.cos (Real.sqrt n * s) * (1 - s ^ 2) -
              (2 / Real.sqrt n) * s * Real.sin (Real.sqrt n * s)) ^ 2
          = Real.cos (Real.sqrt n * s) ^ 2 * (1 - s ^ 2) ^ 2 -
              (4 / Real.sqrt n) *
                (s * (1 - s ^ 2) * Real.cos (Real.sqrt n * s) * Real.sin (Real.sqrt n * s)) +
              (2 / Real.sqrt n) ^ 2 * (s ^ 2 * Real.sin (Real.sqrt n * s) ^ 2) := by ring
        _ = ((1 / 2) * (1 - s ^ 2) ^ 2 +
              (1 / 2) * ((1 - s ^ 2) ^ 2 * Real.cos (2 * Real.sqrt n * s))) -
            (4 / Real.sqrt n) *
              (s * (1 - s ^ 2) * Real.cos (Real.sqrt n * s) * Real.sin (Real.sqrt n * s)) +
            (4 / (n : ℝ)) * (s ^ 2 * Real.sin (Real.sqrt n * s) ^ 2) := by
            rw [cos_sq_eq_half_add_cos, hsq_sn]
            simp only [mul_assoc]
            ring
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 - s ^ 2) ^ 2) volume (-1) 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦ (1 / 2 : ℝ) * (1 - s ^ 2) ^ 2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun s : ℝ ↦ (1 / 2 : ℝ) * ((1 - s ^ 2) ^ 2 * Real.cos (2 * Real.sqrt n * s)))
        volume (-1) 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦
        (1 / 2 : ℝ) * ((1 - s ^ 2) ^ 2 * Real.cos (2 * Real.sqrt n * s))).intervalIntegrable _ _
    have hi3 : IntervalIntegrable
        (fun s : ℝ ↦ (4 / Real.sqrt n) *
          (s * (1 - s ^ 2) * Real.cos (Real.sqrt n * s) * Real.sin (Real.sqrt n * s)))
        volume (-1) 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦
        (4 / Real.sqrt n) *
          (s * (1 - s ^ 2) * Real.cos (Real.sqrt n * s) *
            Real.sin (Real.sqrt n * s))).intervalIntegrable _ _
    have hi4 : IntervalIntegrable
        (fun s : ℝ ↦ (4 / (n : ℝ)) * (s ^ 2 * Real.sin (Real.sqrt n * s) ^ 2))
        volume (-1) 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦
        (4 / (n : ℝ)) * (s ^ 2 * Real.sin (Real.sqrt n * s) ^ 2)).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_add ((hi1.add hi2).sub hi3) hi4,
      intervalIntegral.integral_sub (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul (1 / 2 : ℝ),
      intervalIntegral.integral_const_mul (1 / 2 : ℝ),
      intervalIntegral.integral_const_mul (4 / Real.sqrt n),
      intervalIntegral.integral_const_mul (4 / (n : ℝ)),
      integral_one_sub_sq_sq]
    norm_num
  have hcross_bound : Tendsto (fun n : ℕ ↦
      (4 / Real.sqrt n) *
        ∫ s in (-1 : ℝ)..1,
          s * (1 - s ^ 2) * Real.cos (Real.sqrt n * s) * Real.sin (Real.sqrt n * s))
      atTop (𝓝 0) := by
    have hlim4 : Tendsto (fun n : ℕ ↦ 8 / Real.sqrt n) atTop (𝓝 0) := by
      have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.div_atTop hsqrt
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hlim4
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 4 / Real.sqrt n)]
    have hint_le : |∫ s in (-1 : ℝ)..1,
        s * (1 - s ^ 2) * Real.cos (Real.sqrt n * s) * Real.sin (Real.sqrt n * s)| ≤ 2 := by
      calc |∫ s in (-1 : ℝ)..1,
              s * (1 - s ^ 2) * Real.cos (Real.sqrt n * s) * Real.sin (Real.sqrt n * s)|
          ≤ ∫ s in (-1 : ℝ)..1,
              |s * (1 - s ^ 2) * Real.cos (Real.sqrt n * s) * Real.sin (Real.sqrt n * s)| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ _s in (-1 : ℝ)..1, (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              ((by fun_prop : Continuous fun s : ℝ ↦
                |s * (1 - s ^ 2) * Real.cos (Real.sqrt n * s) *
                  Real.sin (Real.sqrt n * s)|).intervalIntegrable _ _)
              intervalIntegrable_const fun s hs ↦ ?_
            have hs_abs : |s| ≤ 1 := abs_le.mpr hs
            have h1s_nonneg : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
            have h1s_le : |1 - s ^ 2| ≤ 1 := by
              rw [abs_of_nonneg h1s_nonneg]
              nlinarith [sq_nonneg s]
            rw [abs_mul, abs_mul, abs_mul]
            calc |s| * |1 - s ^ 2| * |Real.cos (Real.sqrt n * s)| * |Real.sin (Real.sqrt n * s)|
                ≤ 1 * 1 * 1 * 1 := by
                  gcongr
                  · exact Real.abs_cos_le_one _
                  · exact Real.abs_sin_le_one _
              _ = 1 := by norm_num
        _ = 2 := by rw [intervalIntegral.integral_const]; norm_num
    calc (4 / Real.sqrt n) * |∫ s in (-1 : ℝ)..1,
            s * (1 - s ^ 2) * Real.cos (Real.sqrt n * s) * Real.sin (Real.sqrt n * s)|
        ≤ (4 / Real.sqrt n) * 2 := by gcongr
      _ = 8 / Real.sqrt n := by ring
  have htail_bound : Tendsto (fun n : ℕ ↦
      (4 / (n : ℝ)) * ∫ s in (-1 : ℝ)..1, s ^ 2 * Real.sin (Real.sqrt n * s) ^ 2)
      atTop (𝓝 0) := by
    have hlim4 : Tendsto (fun n : ℕ ↦ 8 / (n : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hlim4
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 4 / (n : ℝ))]
    have hint_le : |∫ s in (-1 : ℝ)..1, s ^ 2 * Real.sin (Real.sqrt n * s) ^ 2| ≤ 2 := by
      calc |∫ s in (-1 : ℝ)..1, s ^ 2 * Real.sin (Real.sqrt n * s) ^ 2|
          ≤ ∫ s in (-1 : ℝ)..1, |s ^ 2 * Real.sin (Real.sqrt n * s) ^ 2| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ _s in (-1 : ℝ)..1, (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              ((by fun_prop : Continuous fun s : ℝ ↦
                |s ^ 2 * Real.sin (Real.sqrt n * s) ^ 2|).intervalIntegrable _ _)
              intervalIntegrable_const fun s hs ↦ ?_
            have hs_sq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
            have hsin_sq : Real.sin (Real.sqrt n * s) ^ 2 ≤ 1 := Real.sin_sq_le_one _
            rw [abs_of_nonneg (mul_nonneg (sq_nonneg s) (sq_nonneg _))]
            nlinarith [sq_nonneg s, sq_nonneg (Real.sin (Real.sqrt n * s))]
        _ = 2 := by rw [intervalIntegral.integral_const]; norm_num
    calc (4 / (n : ℝ)) * |∫ s in (-1 : ℝ)..1, s ^ 2 * Real.sin (Real.sqrt n * s) ^ 2|
        ≤ (4 / (n : ℝ)) * 2 := by gcongr
      _ = 8 / (n : ℝ) := by ring
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have hlim : Tendsto
      (fun n : ℕ ↦
        (8 / 15 : ℝ) +
          (1 / 2) * (∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ 2 * Real.cos (2 * Real.sqrt n * s)) -
          (4 / Real.sqrt n) *
            (∫ s in (-1 : ℝ)..1,
              s * (1 - s ^ 2) * Real.cos (Real.sqrt n * s) * Real.sin (Real.sqrt n * s)) +
          (4 / (n : ℝ)) * (∫ s in (-1 : ℝ)..1, s ^ 2 * Real.sin (Real.sqrt n * s) ^ 2))
      atTop (𝓝 ((8 / 15 : ℝ) + (1 / 2) * 0 - 0 + 0)) :=
    (((tendsto_const_nhds (x := (8 / 15 : ℝ))).add
      (tendsto_integral_one_sub_sq_sq_mul_cos.const_mul (1 / 2 : ℝ))).sub hcross_bound).add
      htail_bound
  simpa using hlim

/-- Uniform upper bound
`\sqrt{n}\int_{-1/\sqrt{n}}^{1/\sqrt{n}} |f_n(t)|^2\,dt \le 2` (`n \ge 1`). -/
theorem sqrt_mul_integral_weylProfile1D_sq_le {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt n * ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylProfile1D n t ^ 2 ≤ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  rw [integral_weylProfile1D_sq hn, ← mul_assoc, mul_one_div_cancel hsn_pos.ne', one_mul]
  calc ∫ s in (-1 : ℝ)..1, Real.sin (Real.sqrt n * s) ^ 2 * (1 - s ^ 2) ^ 2
      ≤ ∫ _s in (-1 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((by fun_prop : Continuous fun s : ℝ ↦
            Real.sin (Real.sqrt n * s) ^ 2 * (1 - s ^ 2) ^ 2).intervalIntegrable _ _)
          intervalIntegrable_const fun s hs ↦ ?_
        have h1s_nonneg : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
        have h1s_le : (1 - s ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
        nlinarith [Real.sin_sq_le_one (Real.sqrt n * s), sq_nonneg (Real.sin (Real.sqrt n * s)),
          sq_nonneg (1 - s ^ 2)]
    _ = 2 := by rw [intervalIntegral.integral_const]; norm_num

/-- Uniform upper bound
`n\sqrt{n}\int_{-1/\sqrt{n}}^{1/\sqrt{n}} t^2\sin^2(nt)\,dt \le 2` (`n \ge 1`). -/
theorem n_sqrt_mul_integral_t_sq_sin_sq_le {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.sqrt n *
      ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), (t * Real.sin (n * t)) ^ 2 ≤ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  rw [integral_rescale_inv_sqrt hn]
  have hcongr :
      ∫ s in (-1 : ℝ)..1, ((s / Real.sqrt n) * Real.sin ((n : ℝ) * (s / Real.sqrt n))) ^ 2 =
      (n : ℝ)⁻¹ * ∫ s in (-1 : ℝ)..1, (s * Real.sin (Real.sqrt n * s)) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have harg1 : (n : ℝ) * (s / Real.sqrt n) = Real.sqrt n * s := by
      calc (n : ℝ) * (s / Real.sqrt n)
          = (Real.sqrt n * Real.sqrt n) * (s / Real.sqrt n) := by rw [Real.mul_self_sqrt hn_pos.le]
        _ = Real.sqrt n * s := by field_simp
    rw [harg1, mul_pow, div_pow, Real.sq_sqrt hn_pos.le]
    ring
  rw [hcongr]
  have hpref : (n : ℝ) * Real.sqrt n * ((1 / Real.sqrt n) * (n : ℝ)⁻¹) = 1 := by
    field_simp
  rw [← mul_assoc, ← mul_assoc, mul_assoc ((n : ℝ) * Real.sqrt n), hpref, one_mul]
  calc ∫ s in (-1 : ℝ)..1, (s * Real.sin (Real.sqrt n * s)) ^ 2
      ≤ ∫ _s in (-1 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((by fun_prop : Continuous fun s : ℝ ↦
            (s * Real.sin (Real.sqrt n * s)) ^ 2).intervalIntegrable _ _)
          intervalIntegrable_const fun s hs ↦ ?_
        rw [mul_pow]
        have hs_sq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
        nlinarith [Real.sin_sq_le_one (Real.sqrt n * s), sq_nonneg s,
          sq_nonneg (Real.sin (Real.sqrt n * s))]
    _ = 2 := by rw [intervalIntegral.integral_const]; norm_num

end Papers.arxiv_2607_08433
