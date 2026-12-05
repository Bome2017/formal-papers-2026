module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Fradelizi, Auttawich Manui,
   Cheikh Saliou Ndiaye, and Artem Zvavitch, "Volume and Projection Inequalities II: Determinants
   and $L_p$-Sums", arXiv:2608.24081, https://arxiv.org/abs/2608.24081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First-Order $L_p$ Taylor Remainder Estimate

This module formalizes Lemma `lem:p-taylor-remainder` and auxiliary scalar power estimates from
Section 2.1 of *Volume and Projection Inequalities II: Determinants and $L_p$-Sums*
(`arXiv:2608.24081`):

1. **`pTaylorRemainder_bound`**: for $1 < p < 2$ and $r, s \in \mathbb{R}$,
   $\bigl||r + s|^p - |r|^p - p |r|^{p - 1} \mathrm{sign}(r) s\bigr| \le 2^{2 - p} |s|^p$.
2. **`second_deriv_bound_abs_rpow`**: local quadratic remainder bound for $s \mapsto |s|^p$ away
   from $0$.
3. **`rpow_sub_rpow_le_one_div_mul`**: concavity increment bound
   $b - a \le \frac{1}{p}(b^p - a^p)$ for $1 \le p$ and $1 \le a \le b$.

## Main declarations

- `Papers.arxiv_2608_24081.pTaylorRemainder_bound`
- `Papers.arxiv_2608_24081.second_deriv_bound_abs_rpow`
- `Papers.arxiv_2608_24081.rpow_sub_rpow_le_one_div_mul`

## Source correspondence

- Section 2.1 (L295–361): `pTaylorRemainder_bound` (`lem:p-taylor-remainder`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2608_24081

private def signedPower (p x : ℝ) : ℝ :=
  |x| ^ (p - 1) * Real.sign x

private lemma rpow_midpoint_le {α x y : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : 0 < x) (hy : 0 < y) :
    (1 / 2 : ℝ) * x ^ α + (1 / 2 : ℝ) * y ^ α ≤ ((1 / 2 : ℝ) * (x + y)) ^ α := by
  wlog hxy : x ≤ y with H
  · simpa [add_comm] using H hα0 hα1 hy hx (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with h_eq | hlt
  · subst h_eq; ring_nf; exact le_rfl
  set m : ℝ := (1 / 2 : ℝ) * (x + y)
  have hxm : x < m := by dsimp [m]; linarith
  have hmy : m < y := by dsimp [m]; linarith
  have hderiv : ∀ s : ℝ, 0 < s → HasDerivAt (fun t : ℝ ↦ t ^ α) (α * s ^ (α - 1)) s :=
    fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  obtain ⟨c₁, hc₁, hm₁⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ α)
    (fun s ↦ α * s ^ (α - 1)) hxm
    (fun s hs ↦ (hderiv s (hx.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hderiv s (hx.trans hs.1))
  obtain ⟨c₂, hc₂, hm₂⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ α)
    (fun s ↦ α * s ^ (α - 1)) hmy
    (fun s hs ↦ (hderiv s ((hx.trans hxm).trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hderiv s ((hx.trans hxm).trans hs.1))
  have hc_le : c₂ ^ (α - 1) ≤ c₁ ^ (α - 1) :=
    Real.rpow_le_rpow_of_nonpos (hx.trans hc₁.1) (hc₁.2.le.trans hc₂.1.le) (by linarith)
  have hs₁ : m ^ α - x ^ α = α * c₁ ^ (α - 1) * (m - x) := by
    have := (div_eq_iff (sub_pos.mpr hxm).ne').mp hm₁.symm; linarith
  have hs₂ : y ^ α - m ^ α = α * c₂ ^ (α - 1) * (y - m) := by
    have := (div_eq_iff (sub_pos.mpr hmy).ne').mp hm₂.symm; linarith
  have hstep : y ^ α - m ^ α ≤ m ^ α - x ^ α := by
    rw [hs₁, hs₂, show y - m = m - x by dsimp [m]; ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc_le hα0.le) (sub_nonneg.mpr hxm.le)
  linarith

private lemma abs_signedPower_sub_le_of_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ α - b ^ α| ≤ |a - b| ^ α := by
  wlog hab : a ≤ b with H
  · rw [abs_sub_comm, abs_sub_comm a b]; exact H hα0 hα1 hb ha (le_of_not_ge hab)
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow ha hab hα0.le)),
    abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub, sub_le_iff_le_add]
  calc b ^ α = (a + (b - a)) ^ α := by ring_nf
    _ ≤ a ^ α + (b - a) ^ α := Real.rpow_add_le_add_rpow ha (sub_nonneg.mpr hab) hα0.le hα1
    _ = (b - a) ^ α + a ^ α := add_comm _ _

private lemma abs_signedPower_sub_le {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (a b : ℝ) :
    |signedPower p a - signedPower p b| ≤ 2 ^ (2 - p) * |a - b| ^ (p - 1) := by
  have hα0 : 0 < p - 1 := by linarith
  have hα1 : p - 1 ≤ 1 := by linarith
  have h2ge1 : (1 : ℝ) ≤ 2 ^ (2 - p) := Real.one_le_rpow one_le_two (by linarith)
  have hzero : ∀ x : ℝ, |signedPower p x| ≤ 2 ^ (2 - p) * |x| ^ (p - 1) := fun x ↦ by
    simp only [signedPower, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hs : |Real.sign x| ≤ 1 := by
      rcases lt_trichotomy x 0 with h | rfl | h <;>
        simp [Real.sign_of_neg, Real.sign_of_pos, *]
    calc |x| ^ (p - 1) * |Real.sign x| ≤ |x| ^ (p - 1) * 1 :=
          mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ 2 ^ (2 - p) * |x| ^ (p - 1) := by
          rw [mul_one]; exact le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) h2ge1
  have hopp : ∀ x y : ℝ, 0 < x → y < 0 →
      |signedPower p x - signedPower p y| ≤ 2 ^ (2 - p) * |x - y| ^ (p - 1) := by
    intro x y hx hy
    have hy' : 0 < -y := neg_pos.mpr hy
    have h1 : signedPower p x = x ^ (p - 1) := by
      simp [signedPower, abs_of_pos hx, Real.sign_of_pos hx]
    have h2 : signedPower p y = -((-y) ^ (p - 1)) := by
      simp [signedPower, abs_of_neg hy, Real.sign_of_neg hy]
    have hconc := rpow_midpoint_le hα0 hα1 hx hy'
    rw [Real.mul_rpow (by norm_num) (by linarith)] at hconc
    have hcoeff : 2 * ((1 / 2 : ℝ) ^ (p - 1)) = 2 ^ (2 - p) := by
      rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
        ← Real.rpow_one_add' (by norm_num : (0 : ℝ) ≤ 2) (by linarith)]
      ring_nf
    rw [h1, h2, sub_neg_eq_add,
      abs_of_pos (add_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy' _)),
      show |x - y| = x + (-y) by rw [abs_of_pos (by linarith)]; ring]
    calc x ^ (p - 1) + (-y) ^ (p - 1)
        = 2 * ((1 / 2 : ℝ) * x ^ (p - 1) + (1 / 2 : ℝ) * (-y) ^ (p - 1)) := by ring
      _ ≤ 2 * ((1 / 2 : ℝ) ^ (p - 1) * (x + (-y)) ^ (p - 1)) :=
          mul_le_mul_of_nonneg_left hconc zero_le_two
      _ = 2 ^ (2 - p) * (x + (-y)) ^ (p - 1) := by rw [← mul_assoc, hcoeff]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have hpa : signedPower p a = -((-a) ^ (p - 1)) := by
        simp [signedPower, abs_of_neg ha, Real.sign_of_neg ha]
      have hpb : signedPower p b = -((-b) ^ (p - 1)) := by
        simp [signedPower, abs_of_neg hb, Real.sign_of_neg hb]
      rw [hpa, hpb, show -((-a) ^ (p - 1)) - -((-b) ^ (p - 1)) =
        (-b) ^ (p - 1) - (-a) ^ (p - 1) by ring, show a - b = (-b) - (-a) by ring]
      exact (abs_signedPower_sub_le_of_nonneg hα0 hα1 (neg_pos.mpr hb).le
        (neg_pos.mpr ha).le).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) h2ge1)
    · simpa [signedPower, Real.zero_rpow hα0.ne'] using hzero a
    · rw [abs_sub_comm, abs_sub_comm a b]; exact hopp b a hb ha
  · simpa [signedPower, Real.zero_rpow hα0.ne'] using hzero b
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · exact hopp a b ha hb
    · simpa [signedPower, Real.zero_rpow hα0.ne'] using hzero a
    · have hpa : signedPower p a = a ^ (p - 1) := by
        simp [signedPower, abs_of_pos ha, Real.sign_of_pos ha]
      have hpb : signedPower p b = b ^ (p - 1) := by
        simp [signedPower, abs_of_pos hb, Real.sign_of_pos hb]
      rw [hpa, hpb]
      exact (abs_signedPower_sub_le_of_nonneg hα0 hα1 ha.le hb.le).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) h2ge1)

private lemma hasDerivAt_abs_rpow_sign {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ |u| ^ p) (p * signedPower p x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < -x := neg_pos.mpr hx
    have hd : HasDerivAt (fun u : ℝ ↦ (-u) ^ p) (p * (-x) ^ (p - 1) * (-1)) x := by
      change HasDerivAt ((fun t : ℝ ↦ t ^ p) ∘ Neg.neg) (p * (-x) ^ (p - 1) * (-1)) x
      exact (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp x (hasDerivAt_neg x)
    have hev : (fun u : ℝ ↦ |u| ^ p) =ᶠ[𝓝 x] fun u : ℝ ↦ (-u) ^ p :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hx) fun u hu ↦ by simp [abs_of_neg hu]
    convert hd.congr_of_eventuallyEq hev using 1
    simp [signedPower, abs_of_neg hx, Real.sign_of_neg hx]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [signedPower, abs_zero, Real.zero_rpow (by linarith : p ≠ 0),
      Real.zero_rpow (by linarith : p - 1 ≠ 0), Real.sign_zero, mul_zero, sub_zero, smul_eq_mul]
    have hcont : ContinuousAt (fun t : ℝ ↦ |t| ^ (p - 1)) 0 :=
      (Real.continuousAt_rpow_const (|(0 : ℝ)|) (p - 1) (Or.inr (by linarith : 0 ≤ p - 1))).comp
        continuous_abs.continuousAt
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    rw [Real.norm_eq_abs, abs_mul, abs_inv, zero_add,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_neg_one,
      ← Real.rpow_add (abs_pos.mpr ht), neg_add_eq_sub]
  · have hd : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * x ^ (p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hev : (fun u : ℝ ↦ |u| ^ p) =ᶠ[𝓝 x] fun u : ℝ ↦ u ^ p :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun u hu ↦ by simp [abs_of_pos hu]
    convert hd.congr_of_eventuallyEq hev using 1
    simp [signedPower, abs_of_pos hx, Real.sign_of_pos hx]

/-- **First-order $L_p$ Taylor remainder bound**: for $1 < p < 2$ and all $r, s \in \mathbb{R}$,
$\bigl||r + s|^p - |r|^p - p |r|^{p - 1} \mathrm{sign}(r) s\bigr| \le 2^{2 - p} |s|^p$. -/
theorem pTaylorRemainder_bound {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (r s : ℝ) :
    |(|r + s| ^ p - |r| ^ p - p * |r| ^ (p - 1) * Real.sign r * s)| ≤ 2 ^ (2 - p) * |s| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ |r + u * s| ^ p)
      (p * s * signedPower p (r + t * s)) t := fun t ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ r + u * s) (1 * s) t :=
      ((hasDerivAt_id t).mul_const s).const_add r
    have hcomp := (hasDerivAt_abs_rpow_sign hp1 (r + t * s)).comp t hlin
    rw [show p * s * signedPower p (r + t * s) = p * signedPower p (r + t * s) * (1 * s) by ring]
    exact hcomp
  have hcont_deriv : Continuous fun t : ℝ ↦ p * s * signedPower p (r + t * s) := by
    refine continuous_const.mul (Metric.continuous_iff.mpr fun t ε hε ↦ ?_)
    let C : ℝ := 2 ^ (2 - p) * |s| ^ (p - 1) + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨(ε / C) ^ ((p - 1)⁻¹), Real.rpow_pos_of_pos (div_pos hε hC_pos) _, fun u hu ↦ ?_⟩
    rw [Real.dist_eq] at hu ⊢
    calc |signedPower p (r + u * s) - signedPower p (r + t * s)|
        ≤ 2 ^ (2 - p) * |(r + u * s) - (r + t * s)| ^ (p - 1) :=
          abs_signedPower_sub_le hp1 hp2 _ _
      _ = 2 ^ (2 - p) * |s| ^ (p - 1) * |u - t| ^ (p - 1) := by
          rw [show (r + u * s) - (r + t * s) = (u - t) * s by ring, abs_mul,
            Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]; ring
      _ ≤ C * |u - t| ^ (p - 1) :=
          mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_nonneg (abs_nonneg _) _)
      _ < C * ((ε / C) ^ ((p - 1)⁻¹)) ^ (p - 1) :=
          mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (abs_nonneg _) hu (by linarith)) hC_pos
      _ = ε := by
          rw [← Real.rpow_mul (div_nonneg hε.le hC_pos.le),
            inv_mul_cancel₀ (by linarith : p - 1 ≠ 0), Real.rpow_one, mul_div_cancel₀ _ hC_pos.ne']
  have hftc : ∫ t in (0 : ℝ)..1, p * s * signedPower p (r + t * s) = |r + s| ^ p - |r| ^ p := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont_deriv.intervalIntegrable 0 1)
  have hconst : ∫ _ in (0 : ℝ)..1, p * s * signedPower p r =
      p * |r| ^ (p - 1) * Real.sign r * s := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    dsimp only [signedPower]; ring
  have hdiff_int : |r + s| ^ p - |r| ^ p - p * |r| ^ (p - 1) * Real.sign r * s =
      ∫ t in (0 : ℝ)..1, p * s * (signedPower p (r + t * s) - signedPower p r) := by
    rw [← hftc, ← hconst, ← intervalIntegral.integral_sub (hcont_deriv.intervalIntegrable 0 1)
      intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hdiff_int, ← Real.norm_eq_abs]
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖p * s * (signedPower p (r + t * s) - signedPower p r)‖ ≤
        (p * 2 ^ (2 - p) * |s| ^ p) * t ^ (p - 1) := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp0]
    have hstep := abs_signedPower_sub_le hp1 hp2 (r + t * s) r
    rw [add_sub_cancel_left, abs_mul, abs_of_pos ht.1,
      Real.mul_rpow ht.1.le (abs_nonneg s)] at hstep
    calc p * |s| * |signedPower p (r + t * s) - signedPower p r|
        ≤ p * |s| * (2 ^ (2 - p) * (t ^ (p - 1) * |s| ^ (p - 1))) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 2 ^ (2 - p) * (p * (|s| * |s| ^ (p - 1))) * t ^ (p - 1) := by ring
      _ = (p * 2 ^ (2 - p) * |s| ^ p) * t ^ (p - 1) := by
          rcases eq_or_ne s 0 with rfl | hs0
          · simp [Real.zero_rpow hp0.ne']
          · rw [← Real.rpow_one_add' (abs_nonneg s) (by linarith : 1 + (p - 1) ≠ 0),
              add_sub_cancel]; ring
  calc ‖∫ t in (0 : ℝ)..1, p * s * (signedPower p (r + t * s) - signedPower p r)‖
      ≤ ∫ t in (0 : ℝ)..1, (p * 2 ^ (2 - p) * |s| ^ p) * t ^ (p - 1) :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Filter.Eventually.of_forall fun t ht ↦ hbound t ht)
          (((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ p - 1)).const_mul
            (p * 2 ^ (2 - p) * |s| ^ p)).intervalIntegrable 0 1)
    _ = (p * 2 ^ (2 - p) * |s| ^ p) * ∫ t in (0 : ℝ)..1, t ^ (p - 1) :=
        intervalIntegral.integral_const_mul _ _
    _ = 2 ^ (2 - p) * |s| ^ p := by
        rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 1)), sub_add_cancel,
          Real.one_rpow, Real.zero_rpow hp0.ne', sub_zero]
        field_simp [hp0.ne']

/-- **Concavity increment bound for $p$-th roots**: for $1 \le p$ and $1 \le a \le b$,
$b - a \le \frac{1}{p}(b^p - a^p)$. -/
theorem rpow_sub_rpow_le_one_div_mul {p a b : ℝ} (hp1 : 1 ≤ p) (ha : 1 ≤ a) (hab : a ≤ b) :
    b - a ≤ (1 / p) * (b ^ p - a ^ p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  rcases hab.eq_or_lt with h_eq | hlt
  · subst h_eq; simp
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hb_pos : 0 < b := ha_pos.trans hlt
  obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ (1 / p))
    (fun x ↦ (1 / p) * x ^ (1 / p - 1)) (Real.rpow_lt_rpow ha_pos.le hlt hp_pos)
    (fun x hx ↦ (Real.hasDerivAt_rpow_const
      (Or.inl (lt_of_lt_of_le (Real.rpow_pos_of_pos ha_pos p) hx.1).ne')).continuousAt
      |>.continuousWithinAt)
    (fun x hx ↦ Real.hasDerivAt_rpow_const
      (Or.inl (lt_of_lt_of_le (Real.rpow_pos_of_pos ha_pos p) hx.1.le).ne'))
  have hc_ge1 : 1 ≤ c :=
    (by simpa using Real.rpow_le_rpow zero_le_one ha hp_pos.le : 1 ≤ a ^ p).trans hc.1.le
  have hc_pow_le1 : c ^ (1 / p - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hc_ge1
      (by rw [div_sub_one hp_pos.ne', div_nonpos_iff]; exact Or.inr ⟨by linarith, hp_pos.le⟩)
  have hslope : ((b ^ p) ^ (1 / p) - (a ^ p) ^ (1 / p)) / (b ^ p - a ^ p) ≤ 1 / p := by
    rw [← hmc]; exact mul_le_of_le_one_right (by positivity) hc_pow_le1
  have hb_inv : (b ^ p) ^ (1 / p) = b := by
    rw [← Real.rpow_mul hb_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have ha_inv : (a ^ p) ^ (1 / p) = a := by
    rw [← Real.rpow_mul ha_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rw [hb_inv, ha_inv, div_le_iff₀ (sub_pos.mpr (Real.rpow_lt_rpow ha_pos.le hlt hp_pos))] at hslope
  exact hslope

/-- **Local quadratic remainder bound for $s \mapsto |s|^p$ away from $0$**: for any $x \ne 0$,
there exist $\delta > 0$ and $M \ge 0$ such that for all $|h| \le \delta$,
$\bigl||x + h|^p - |x|^p - f'(x) h\bigr| \le M h^2$. -/
theorem second_deriv_bound_abs_rpow {p : ℝ} {x : ℝ} (hx : x ≠ 0) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ h : ℝ, |h| ≤ δ →
      |(|x + h| ^ p - |x| ^ p - deriv (fun s : ℝ ↦ |s| ^ p) x * h)| ≤ M * h ^ 2 := by
  let δ : ℝ := |x| / 2
  have hδ : 0 < δ := half_pos (abs_pos.mpr hx)
  let K₂ : ℝ := max (δ ^ (p - 2)) ((3 * δ) ^ (p - 2))
  have hK₂ : 0 ≤ K₂ := le_max_of_le_left (Real.rpow_nonneg hδ.le _)
  let M : ℝ := |p| * (|p - 1| * K₂)
  have hM0 : 0 ≤ M := by positivity
  have hf_deriv : ∀ s ≠ 0, HasDerivAt (fun u : ℝ ↦ |u| ^ p) (p * signedPower p s) s := by
    intro s hs
    rcases lt_trichotomy s 0 with hneg | rfl | hpos
    · have hd : HasDerivAt (fun u : ℝ ↦ (-u) ^ p) (p * (-s) ^ (p - 1) * (-1)) s := by
        change HasDerivAt ((fun t : ℝ ↦ t ^ p) ∘ Neg.neg) (p * (-s) ^ (p - 1) * (-1)) s
        exact (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hneg).ne')).comp s (hasDerivAt_neg s)
      have hev : (fun u : ℝ ↦ |u| ^ p) =ᶠ[𝓝 s] fun u : ℝ ↦ (-u) ^ p :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hneg) fun u hu ↦ by simp [abs_of_neg hu]
      convert hd.congr_of_eventuallyEq hev using 1
      simp [signedPower, abs_of_neg hneg, Real.sign_of_neg hneg]
    · exact absurd rfl hs
    · have hd : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * s ^ (p - 1)) s :=
        Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
      have hev : (fun u : ℝ ↦ |u| ^ p) =ᶠ[𝓝 s] fun u : ℝ ↦ u ^ p :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hpos) fun u hu ↦ by simp [abs_of_pos hu]
      convert hd.congr_of_eventuallyEq hev using 1
      simp [signedPower, abs_of_pos hpos, Real.sign_of_pos hpos]
  have hsp_lip : ∀ c ∈ Metric.closedBall x δ,
      |signedPower p c - signedPower p x| ≤ (|p - 1| * K₂) * |c - x| := by
    intro c hc
    rcases eq_or_ne c x with rfl | hcx
    · simp
    have hball_ge : ∀ s ∈ Metric.closedBall x δ, δ ≤ |s| := by
      intro s hs
      rw [mem_closedBall, Real.dist_eq] at hs
      have htri : |x| ≤ |s| + |x - s| := by
        simpa [sub_add_cancel] using abs_add_le s (x - s)
      rw [abs_sub_comm x s] at htri
      dsimp [δ] at hs ⊢; linarith
    have hball_ne : ∀ s ∈ Metric.closedBall x δ, s ≠ 0 := fun s hs h0 ↦ by
      have := hball_ge s hs; rw [h0, abs_zero] at this; linarith
    have hsp_deriv : ∀ s ∈ Metric.closedBall x δ,
        HasDerivAt (signedPower p) ((p - 1) * |s| ^ (p - 2)) s := by
      intro s hs
      rcases lt_trichotomy s 0 with hneg | rfl | hpos
      · have hd : HasDerivAt (fun u : ℝ ↦ -((-u) ^ (p - 1)))
            (-((p - 1) * (-s) ^ (p - 1 - 1) * (-1))) s :=
          ((Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hneg).ne')).comp s
            (hasDerivAt_neg s)).neg
        have hev : signedPower p =ᶠ[𝓝 s] fun u : ℝ ↦ -((-u) ^ (p - 1)) :=
          Filter.eventuallyEq_of_mem (Iio_mem_nhds hneg) fun u hu ↦ by
            simp [signedPower, abs_of_neg hu, Real.sign_of_neg hu]
        convert hd.congr_of_eventuallyEq hev using 1
        rw [abs_of_neg hneg]; ring_nf
      · exact absurd rfl (hball_ne 0 hs)
      · have hd : HasDerivAt (fun u : ℝ ↦ u ^ (p - 1)) ((p - 1) * s ^ (p - 1 - 1)) s :=
          Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
        have hev : signedPower p =ᶠ[𝓝 s] fun u : ℝ ↦ u ^ (p - 1) :=
          Filter.eventuallyEq_of_mem (Ioi_mem_nhds hpos) fun u hu ↦ by
            simp [signedPower, abs_of_pos hu, Real.sign_of_pos hu]
        convert hd.congr_of_eventuallyEq hev using 1
        rw [abs_of_pos hpos]; ring_nf
    let u : ℝ := min c x
    let v : ℝ := max c x
    have huv : u < v := min_lt_max.mpr hcx
    have hsub : Set.Icc u v ⊆ Metric.closedBall x δ := by
      intro s ⟨hs1, hs2⟩
      rw [mem_closedBall, Real.dist_eq] at hc ⊢
      rw [abs_le] at hc ⊢
      have hu_ge : x - δ ≤ u := le_min (by linarith) (by linarith)
      have hv_le : v ≤ x + δ := max_le (by linarith) (by linarith)
      constructor <;> linarith
    obtain ⟨d, hd, hmd⟩ := exists_hasDerivAt_eq_slope (signedPower p)
      (fun s ↦ (p - 1) * |s| ^ (p - 2)) huv
      (fun s hs ↦ (hsp_deriv s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hsp_deriv s (hsub ⟨hs.1.le, hs.2.le⟩))
    have hd_mem : d ∈ Metric.closedBall x δ := hsub ⟨hd.1.le, hd.2.le⟩
    have hd_pow : |d| ^ (p - 2) ≤ K₂ := by
      by_cases hp2 : p - 2 ≤ 0
      · exact (Real.rpow_le_rpow_of_nonpos hδ (hball_ge d hd_mem) hp2).trans (le_max_left _ _)
      · push Not at hp2
        have hd_le : |d| ≤ 3 * δ := by
          have := mem_closedBall.mp hd_mem
          rw [Real.dist_eq] at this
          have htri : |d| ≤ |d - x| + |x| := by simpa [sub_add_cancel] using abs_add_le (d - x) x
          dsimp [δ] at this ⊢; linarith
        exact (Real.rpow_le_rpow (abs_nonneg d) hd_le hp2.le).trans (le_max_right _ _)
    have hdiff_sp : |signedPower p c - signedPower p x| = |(p - 1) * |d| ^ (p - 2)| * |c - x| := by
      rcases lt_or_gt_of_ne hcx with hlt | hgt
      · have hu_eq : u = c := min_eq_left hlt.le
        have hv_eq : v = x := max_eq_right hlt.le
        rw [hu_eq, hv_eq] at hmd
        have heq := (div_eq_iff (sub_pos.mpr hlt).ne').mp hmd.symm
        rw [← abs_neg (signedPower p c - signedPower p x), neg_sub, heq, abs_mul, abs_sub_comm x c]
      · have hu_eq : u = x := min_eq_right hgt.le
        have hv_eq : v = c := max_eq_left hgt.le
        rw [hu_eq, hv_eq] at hmd
        have heq := (div_eq_iff (sub_pos.mpr hgt).ne').mp hmd.symm
        rw [heq, abs_mul]
    rw [hdiff_sp, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg d) _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd_pow (abs_nonneg _)) (abs_nonneg _)
  refine ⟨δ, hδ, M, hM0, fun h hh ↦ ?_⟩
  rcases eq_or_ne h 0 with rfl | hh0
  · simp
  let u : ℝ := min (x + h) x
  let v : ℝ := max (x + h) x
  have huv : u < v := min_lt_max.mpr (by intro h'; exact hh0 (by linarith))
  have hh' := abs_le.mp hh
  have hsub : Set.Icc u v ⊆ Metric.closedBall x δ := by
    intro s ⟨hs1, hs2⟩
    rw [mem_closedBall, Real.dist_eq, abs_le]
    have hu_ge : x - δ ≤ u := le_min (by linarith) (by linarith)
    have hv_le : v ≤ x + δ := max_le (by linarith) (by linarith)
    constructor <;> linarith
  have hne_ball : ∀ s ∈ Metric.closedBall x δ, s ≠ 0 := fun s hs h0 ↦ by
    rw [mem_closedBall, Real.dist_eq, h0, zero_sub, abs_neg] at hs
    dsimp [δ] at hs; linarith [abs_pos.mpr hx]
  obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ |s| ^ p)
    (fun s ↦ p * signedPower p s) huv
    (fun s hs ↦ (hf_deriv s (hne_ball s (hsub hs))).continuousAt.continuousWithinAt)
    (fun s hs ↦ hf_deriv s (hne_ball s (hsub ⟨hs.1.le, hs.2.le⟩)))
  have h1 : |x + h| ^ p - |x| ^ p = p * signedPower p c * h := by
    rcases lt_or_gt_of_ne hh0 with hneg | hpos
    · have hu_eq : u = x + h := min_eq_left (by linarith)
      have hv_eq : v = x := max_eq_right (by linarith)
      rw [hu_eq, hv_eq] at hmc
      have := (div_eq_iff (by linarith : x - (x + h) ≠ 0)).mp hmc.symm; linarith
    · have hu_eq : u = x := min_eq_right (by linarith)
      have hv_eq : v = x + h := max_eq_left (by linarith)
      rw [hu_eq, hv_eq] at hmc
      have := (div_eq_iff (by linarith : (x + h) - x ≠ 0)).mp hmc.symm; linarith
  have hcx_le : |c - x| ≤ |h| := by
    rw [abs_le]
    have hlo : x - |h| ≤ c :=
      (le_min (by linarith [neg_le_abs h]) (by linarith [abs_nonneg h])).trans hc.1.le
    have hhi : c ≤ x + |h| :=
      hc.2.le.trans (max_le (by linarith [le_abs_self h]) (by linarith [abs_nonneg h]))
    constructor <;> linarith
  rw [(hf_deriv x hx).deriv, h1,
    show p * signedPower p c * h - p * signedPower p x * h =
      p * (signedPower p c - signedPower p x) * h by ring, abs_mul, abs_mul]
  calc |p| * |signedPower p c - signedPower p x| * |h|
      ≤ |p| * ((|p - 1| * K₂) * |c - x|) * |h| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hsp_lip c (hsub ⟨hc.1.le, hc.2.le⟩)) (abs_nonneg _))
          (abs_nonneg _)
    _ ≤ |p| * ((|p - 1| * K₂) * |h|) * |h| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcx_le (by positivity)) (abs_nonneg _))
          (abs_nonneg _)
    _ = M * h ^ 2 := by
        dsimp [M]
        rw [show |p| * (|p - 1| * K₂ * |h|) * |h| = |p| * (|p - 1| * K₂) * (|h| * |h|) by ring,
          ← sq, sq_abs]

end Papers.arxiv_2608_24081
