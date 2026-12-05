module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedat Levi Alev, Uriya A. First,
   "Hypergraph Samplers: Typical and Worst Case Behavior", arXiv:2601.20039,
   https://arxiv.org/abs/2601.20039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20039.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Properties of the Confinement Profile `f_{k,r}` and Its Inverse

Formalization of §6.2 and the §4 inverse-profile properties from Vedat Levi Alev and
Uriya A. First, *Hypergraph Samplers: Typical and Worst Case Behavior* (`arXiv:2601.20039`):

1. Continuity, exact derivative, two-sided derivative bounds `1 / (r k) ≤ f'_{k,r}(x) ≤ k`,
   strict monotonicity on `[0, 1]`, and Lipschitz increment bounds for `f_kr`.
2. Auxiliary one-variable monotonicity and quadratic lower-bound inequalities (`auxP_le_at_one`,
   `one_sub_rpow_mul_ge`).
3. Monotonicity of `f_kr k r x` in the sparsity parameter `r` (`f_kr_strictAnti_in_r`,
   `f_kr_antitone_in_r`) and the quantitative lower bound above `x ^ k`
   (`distToPowerConst`, `f_kr_ge_rpow_add`).
4. The limit `lim_{r → ∞} f_{k,r}(x) = x ^ k` (`tendsto_f_kr_atTop`) and the inverse function
   `f_kr_inv` on `[0, 1]` with its order-isomorphism and two-sided Lipschitz properties.

## Main declarations

- `f_kr_eq_self_of_mul_eq_one`, `continuous_f_kr`, `continuousOn_f_kr`, `f_kr_mem_Icc`,
  `f_kr_mem_Ioo`
- `hasDerivAt_f_kr`, `deriv_f_kr_bounds`, `deriv_f_kr_gt_of_mul_gt_one`, `f_kr_sub_f_kr_bounds`,
  `strictMonoOn_f_kr`, `abs_f_kr_sub_f_kr_le`, `le_abs_f_kr_sub_f_kr`
- `auxP_le_at_one`, `one_sub_rpow_mul_ge`, `f_kr_strictAnti_in_r`, `f_kr_antitone_in_r`
- `distToPowerConst`, `distToPowerConst_pos`, `f_kr_ge_rpow_add`, `rpow_le_f_kr`
- `tendsto_f_kr_atTop`, `f_kr_image_Icc`, `f_kr_inv`, `f_kr_inv_mem_Icc`, `f_kr_inv_mem_Ioo`,
  `f_kr_f_kr_inv`, `f_kr_inv_f_kr`, `f_kr_inv_zero`, `f_kr_inv_one`, `strictMonoOn_f_kr_inv`,
  `f_kr_inv_le_iff`, `le_f_kr_inv_iff`, `f_kr_inv_lt_iff`, `lt_f_kr_inv_iff`,
  `f_kr_inv_sub_bounds`, `abs_f_kr_inv_sub_le`, `le_abs_f_kr_inv_sub`, `continuousOn_f_kr_inv`,
  `f_kr_inv_mono_in_r`, `f_kr_inv_le_rpow`

## Source correspondence

`main.tex` (`arXiv:2601.20039`):
- `\label{PR:derivative}` (§6.2): `hasDerivAt_f_kr`, `deriv_f_kr_bounds`,
  `deriv_f_kr_gt_of_mul_gt_one`, `strictMonoOn_f_kr`.
- `\label{LM:delta-change}` (§5.2, §6.2): `abs_f_kr_sub_f_kr_le`, `f_kr_sub_f_kr_bounds`.
- `\label{LM:g-prime-decreasing}` (§6.2): `auxP_le_at_one`.
- `\label{LM:ineq-for-distance-bound}` (§6.2): `one_sub_rpow_mul_ge`.
- `\label{LM:f-k-r-decrease-in-r}` (§6.2): `f_kr_strictAnti_in_r`, `f_kr_antitone_in_r`.
- `\label{TH:distance-to-delta-to-k}` (§6.2): `distToPowerConst`, `f_kr_ge_rpow_add`.
- §4 (`\label{EQ:f-k-r-delta-dfn}` summary & `\label{CR:all_lower_bounds_dual}`):
  `tendsto_f_kr_atTop`, `f_kr_inv`, and its inverse/Lipschitz API.

## Formalization notes

- In `\label{PR:derivative}` and `\label{LM:delta-change}`, the derivative and Lipschitz bounds
  require `k ≥ 1` (not `k > 0`), and at the boundary `r * k = 1` where `f_{k, 1/k}(x) = x`, the
  lower derivative bound is non-strict (`1 / (r * k) ≤ f'_{k,r}(x)`), with strict inequality when
  `r * k > 1` (`deriv_f_kr_gt_of_mul_gt_one`).
- In `\label{LM:f-k-r-decrease-in-r}`, the displayed inequality reverses the direction proved in its
  own proof and used in §4: for `k > 1`, `1 / k ≤ r < r'`, and `x ∈ (0, 1)`, one has
  `f_{k,r'}(x) < f_{k,r}(x)` (`f_kr_strictAnti_in_r`), and `f_{k,r'}(x) ≤ f_{k,r}(x)` for `k ≥ 1`,
  `1 / k ≤ r ≤ r'`, and `x ∈ [0, 1]` (`f_kr_antitone_in_r`).
-/

public section

namespace Papers.arxiv_2601_20039

noncomputable section

private lemma sub_le_mul_of_deriv_le {f : ℝ → ℝ} {x y B : ℝ} (hxy : x ≤ y)
    (hcont : ContinuousOn f (Set.Icc x y)) (hdiff : DifferentiableOn ℝ f (Set.Ioo x y))
    (hB : ∀ t ∈ Set.Ioo x y, deriv f t ≤ B) : f y - f x ≤ B * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hcont hdiff
    exact (div_le_iff₀ (sub_pos.mpr hlt)).mp (hslope ▸ hB c hc)

private lemma mul_le_sub_of_le_deriv {f : ℝ → ℝ} {x y A : ℝ} (hxy : x ≤ y)
    (hcont : ContinuousOn f (Set.Icc x y)) (hdiff : DifferentiableOn ℝ f (Set.Ioo x y))
    (hA : ∀ t ∈ Set.Ioo x y, A ≤ deriv f t) : A * (y - x) ≤ f y - f x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hcont hdiff
    exact (le_div_iff₀ (sub_pos.mpr hlt)).mp (hslope ▸ hA c hc)

private lemma abs_sub_bounds_of_le {f : ℝ → ℝ} {s : Set ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → A * (y - x) ≤ f y - f x ∧ f y - f x ≤ B * (y - x))
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    A * |x - y| ≤ |f x - f y| ∧ |f x - f y| ≤ B * |x - y| := by
  rcases le_total x y with hle | hle
  · have hb := h x hx y hy hle
    have hn : 0 ≤ f y - f x := (mul_nonneg hA (sub_nonneg.mpr hle)).trans hb.1
    rwa [abs_sub_comm x y, abs_sub_comm (f x) (f y), abs_of_nonneg (sub_nonneg.mpr hle),
      abs_of_nonneg hn]
  · have hb := h y hy x hx hle
    have hn : 0 ≤ f x - f y := (mul_nonneg hA (sub_nonneg.mpr hle)).trans hb.1
    rwa [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hn]

/-! ### Section 1: Continuity, derivative, and Lipschitz bounds for `f_kr` -/

section DerivativeAndLipschitz

/-- When `r * k = 1` and `k ≠ 0`, `f_kr k r` reduces to the identity function. -/
theorem f_kr_eq_self_of_mul_eq_one {k r x : ℝ} (hk : k ≠ 0) (hrk : r * k = 1) :
    f_kr k r x = x := by
  rw [f_kr_def, hrk]
  simp [Real.zero_rpow hk]

/-- For `k > 0` and `r ≥ 1 / k`, `f_kr k r` is continuous on `ℝ`. -/
theorem continuous_f_kr {k r : ℝ} (hk : 0 < k) (hr : 1 / k ≤ r) : Continuous (f_kr k r) := by
  have hrk_ge : 1 ≤ r * k := (div_le_iff₀ hk).mp hr
  have hrk_pos : 0 < r * k := by linarith
  rcases eq_or_lt_of_le hrk_ge with hrk_eq | hrk_gt
  · have heq : f_kr k r = id := funext fun x ↦ f_kr_eq_self_of_mul_eq_one hk.ne' hrk_eq.symm
    rw [heq]; exact continuous_id
  · have h1 : Continuous fun x : ℝ ↦ (1 - x) ^ (1 / (r * k)) :=
      (Real.continuous_rpow_const (by positivity)).comp (continuous_const.sub continuous_id)
    have h2 : Continuous fun x : ℝ ↦ (1 - (1 - x) ^ ((r * k - 1) / (r * k))) ^ k :=
      (Real.continuous_rpow_const hk.le).comp
        (continuous_const.sub ((Real.continuous_rpow_const
          (div_nonneg (by linarith) hrk_pos.le)).comp (continuous_const.sub continuous_id)))
    have hfun : f_kr k r = fun x : ℝ ↦
        1 - (1 - x) ^ (1 / (r * k)) +
          (1 - x) ^ (1 / (r * k)) * (1 - (1 - x) ^ ((r * k - 1) / (r * k))) ^ k :=
      funext fun x ↦ f_kr_def k r x
    rw [hfun]
    exact (continuous_const.sub h1).add (h1.mul h2)

/-- For `k > 0` and `r ≥ 1 / k`, `f_kr k r` is continuous on `[0, 1]`. -/
theorem continuousOn_f_kr {k r : ℝ} (hk : 0 < k) (hr : 1 / k ≤ r) :
    ContinuousOn (f_kr k r) (Set.Icc 0 1) :=
  (continuous_f_kr hk hr).continuousOn

/-- For `k > 0` and `r ≥ 1 / k`, `f_kr k r` maps `[0, 1]` into `[0, 1]`. -/
theorem f_kr_mem_Icc {k r x : ℝ} (hk : 0 < k) (hr : 1 / k ≤ r) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    f_kr k r x ∈ Set.Icc (0 : ℝ) 1 := by
  have hrk_ge : 1 ≤ r * k := (div_le_iff₀ hk).mp hr
  have hrk_pos : 0 < r * k := by linarith
  have ht0 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have ht1 : 1 - x ≤ 1 := by linarith [hx.1]
  have hta0 : 0 ≤ (1 - x) ^ (1 / (r * k)) := Real.rpow_nonneg ht0 _
  have hta1 : (1 - x) ^ (1 / (r * k)) ≤ 1 := Real.rpow_le_one ht0 ht1 (by positivity)
  have htb0 : 0 ≤ (1 - x) ^ ((r * k - 1) / (r * k)) := Real.rpow_nonneg ht0 _
  have htb1 : (1 - x) ^ ((r * k - 1) / (r * k)) ≤ 1 :=
    Real.rpow_le_one ht0 ht1 (div_nonneg (by linarith) hrk_pos.le)
  have huk0 : 0 ≤ (1 - (1 - x) ^ ((r * k - 1) / (r * k))) ^ k :=
    Real.rpow_nonneg (sub_nonneg.mpr htb1) _
  have huk1 : (1 - (1 - x) ^ ((r * k - 1) / (r * k))) ^ k ≤ 1 :=
    Real.rpow_le_one (sub_nonneg.mpr htb1) (by linarith) hk.le
  rw [f_kr_def]
  exact ⟨by nlinarith, by nlinarith⟩

/-- For `k > 0` and `r ≥ 1 / k`, `f_kr k r` maps `(0, 1)` into `(0, 1)`. -/
theorem f_kr_mem_Ioo {k r x : ℝ} (hk : 0 < k) (hr : 1 / k ≤ r) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    f_kr k r x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hrk_ge : 1 ≤ r * k := (div_le_iff₀ hk).mp hr
  have hrk_pos : 0 < r * k := by linarith
  have ht0 : 0 < 1 - x := sub_pos.mpr hx.2
  have ht1 : 1 - x < 1 := by linarith [hx.1]
  have hta_pos : 0 < (1 - x) ^ (1 / (r * k)) := Real.rpow_pos_of_pos ht0 _
  have hta_lt : (1 - x) ^ (1 / (r * k)) < 1 := Real.rpow_lt_one ht0.le ht1 (by positivity)
  have htb_pos : 0 < (1 - x) ^ ((r * k - 1) / (r * k)) := Real.rpow_pos_of_pos ht0 _
  have htb_le : (1 - x) ^ ((r * k - 1) / (r * k)) ≤ 1 :=
    Real.rpow_le_one ht0.le ht1.le (div_nonneg (by linarith) hrk_pos.le)
  have huk0 : 0 ≤ (1 - (1 - x) ^ ((r * k - 1) / (r * k))) ^ k :=
    Real.rpow_nonneg (sub_nonneg.mpr htb_le) _
  have huk_lt : (1 - (1 - x) ^ ((r * k - 1) / (r * k))) ^ k < 1 :=
    Real.rpow_lt_one (sub_nonneg.mpr htb_le) (by linarith) hk
  rw [f_kr_def]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Exact derivative of `f_kr k r` at `x ∈ (0, 1)` for `k > 0` and `r > 0`. -/
theorem hasDerivAt_f_kr {k r x : ℝ} (hk : 0 < k) (hr : 0 < r) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (f_kr k r)
      ((1 / (r * k)) * (1 - x) ^ (1 / (r * k) - 1) *
          (1 - (1 - (1 - x) ^ (1 - 1 / (r * k))) ^ k) +
        (k - 1 / r) * (1 - (1 - x) ^ (1 - 1 / (r * k))) ^ (k - 1)) x := by
  have hrk_pos : 0 < r * k := mul_pos hr hk
  have hexp_eq : (r * k - 1) / (r * k) = 1 - 1 / (r * k) := by field_simp [hrk_pos.ne']
  rcases eq_or_ne (r * k) 1 with hrk_eq | hrk_ne
  · have hfun : f_kr k r = id := funext fun y ↦ f_kr_eq_self_of_mul_eq_one hk.ne' hrk_eq
    have hkr : k - 1 / r = 0 := by
      have : 1 / r = k := (div_eq_iff hr.ne').mpr (by linarith)
      linarith
    rw [hfun]
    convert hasDerivAt_id x using 1
    rw [hrk_eq, hkr]
    simp [Real.zero_rpow hk.ne']
  · have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
    have h1x_lt : 1 - x < 1 := by linarith [hx.1]
    set a : ℝ := 1 / (r * k)
    have ha_ne : 1 - a ≠ 0 := by
      intro h0
      exact hrk_ne ((div_eq_one_iff_eq hrk_pos.ne').mp (by linarith : 1 / (r * k) = 1)).symm
    have hpow_ne_one : (1 - x) ^ (1 - a) ≠ 1 := by
      rw [Real.rpow_def_of_pos h1x_pos]
      intro heq
      have hlog0 : Real.log (1 - x) * (1 - a) = 0 :=
        Real.exp_injective (heq.trans Real.exp_zero.symm)
      exact mul_ne_zero (Real.log_neg h1x_pos h1x_lt).ne ha_ne hlog0
    have hu_ne : 1 - (1 - x) ^ (1 - a) ≠ 0 := sub_ne_zero.mpr hpow_ne_one.symm
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hpow_a := hlin.rpow_const (p := a) (Or.inl h1x_pos.ne')
    have hpow_b := hlin.rpow_const (p := 1 - a) (Or.inl h1x_pos.ne')
    have huk := (hpow_b.const_sub 1).rpow_const (p := k) (Or.inl hu_ne)
    have htot := (hpow_a.const_sub 1).fun_add (hpow_a.fun_mul huk)
    have hfun : f_kr k r = fun y : ℝ ↦
        1 - (1 - y) ^ a + (1 - y) ^ a * (1 - (1 - y) ^ (1 - a)) ^ k := by
      ext y; rw [f_kr_def, hexp_eq]
    rw [hfun]
    convert htot using 1
    have hcancel : (1 - x) ^ a * (1 - x) ^ (1 - a - 1) = 1 := by
      rw [← Real.rpow_add h1x_pos, show a + (1 - a - 1) = 0 by ring, Real.rpow_zero]
    have hcoef : k * (1 - a) = k - 1 / r := by dsimp only [a]; field_simp [hr.ne', hk.ne']
    calc a * (1 - x) ^ (a - 1) * (1 - (1 - (1 - x) ^ (1 - a)) ^ k) +
          (k - 1 / r) * (1 - (1 - x) ^ (1 - a)) ^ (k - 1)
        = a * (1 - x) ^ (a - 1) * (1 - (1 - (1 - x) ^ (1 - a)) ^ k) +
          k * (1 - a) * ((1 - x) ^ a * (1 - x) ^ (1 - a - 1)) *
            (1 - (1 - x) ^ (1 - a)) ^ (k - 1) := by rw [hcancel, mul_one, hcoef]
      _ = -(-1 * a * (1 - x) ^ (a - 1)) +
          (-1 * a * (1 - x) ^ (a - 1) * (1 - (1 - x) ^ (1 - a)) ^ k +
            (1 - x) ^ a * (-(-1 * (1 - a) * (1 - x) ^ (1 - a - 1)) * k *
              (1 - (1 - x) ^ (1 - a)) ^ (k - 1))) := by ring

private lemma deriv_f_kr_first_term_bounds {k r x : ℝ} (hk : 1 ≤ k) (hrk : 1 < r * k)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    1 / (r * k) ≤
      (1 / (r * k)) * (1 - x) ^ (1 / (r * k) - 1) *
        (1 - (1 - (1 - x) ^ (1 - 1 / (r * k))) ^ k) ∧
    (1 / (r * k)) * (1 - x) ^ (1 / (r * k) - 1) *
        (1 - (1 - (1 - x) ^ (1 - 1 / (r * k))) ^ k) ≤ 1 / r := by
  have hk_pos : 0 < k := by linarith
  have hrk_pos : 0 < r * k := by linarith
  have hr_pos : 0 < r := pos_of_mul_pos_left hrk_pos hk_pos.le
  have ha_lt : 1 / (r * k) < 1 := (div_lt_one hrk_pos).mpr hrk
  have ht0 : 0 < 1 - x := sub_pos.mpr hx.2
  have ht1 : 1 - x < 1 := by linarith [hx.1]
  set v : ℝ := (1 - x) ^ (1 - 1 / (r * k))
  have hv_pos : 0 < v := Real.rpow_pos_of_pos ht0 _
  have hv_lt : v < 1 := Real.rpow_lt_one ht0.le ht1 (sub_pos.mpr ha_lt)
  have hinv : (1 - x) ^ (1 / (r * k) - 1) = v⁻¹ := by
    rw [show 1 / (r * k) - 1 = -(1 - 1 / (r * k)) by ring, Real.rpow_neg ht0.le]
  have hlow : v ≤ 1 - (1 - v) ^ k := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hv_lt) (by linarith) hk
    rw [Real.rpow_one] at h1; linarith
  have hhigh : 1 - (1 - v) ^ k ≤ k * v := by
    have h1 := rpow_sub_rpow_le_mul_of_mem_Icc (x := 1 - v) (y := 1) (k := k)
      (by linarith) (by linarith) le_rfl (Or.inl hk)
    rw [Real.one_rpow] at h1; linarith
  rw [hinv]
  constructor
  · calc 1 / (r * k) = 1 / (r * k) * v⁻¹ * v := by field_simp [hr_pos.ne', hk_pos.ne', hv_pos.ne']
      _ ≤ 1 / (r * k) * v⁻¹ * (1 - (1 - v) ^ k) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
  · calc 1 / (r * k) * v⁻¹ * (1 - (1 - v) ^ k)
        ≤ 1 / (r * k) * v⁻¹ * (k * v) := mul_le_mul_of_nonneg_left hhigh (by positivity)
      _ = 1 / r := by field_simp [hr_pos.ne', hk_pos.ne', hv_pos.ne']

/-- Strict lower derivative bound: for `k ≥ 1`, `r * k > 1`, and `x ∈ (0, 1)`,
`1 / (r * k) < deriv (f_kr k r) x`. -/
theorem deriv_f_kr_gt_of_mul_gt_one {k r x : ℝ} (hk : 1 ≤ k) (hrk : 1 < r * k)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    1 / (r * k) < deriv (f_kr k r) x := by
  have hk_pos : 0 < k := by linarith
  have hrk_pos : 0 < r * k := by linarith
  have hr_pos : 0 < r := pos_of_mul_pos_left hrk_pos hk_pos.le
  rw [(hasDerivAt_f_kr hk_pos hr_pos hx).deriv]
  have hfirst := (deriv_f_kr_first_term_bounds hk hrk hx).1
  have hv_lt : (1 - x) ^ (1 - 1 / (r * k)) < 1 :=
    Real.rpow_lt_one (sub_pos.mpr hx.2).le (by linarith [hx.1])
      (sub_pos.mpr ((div_lt_one hrk_pos).mpr hrk))
  have hkr_pos : 0 < k - 1 / r := by rw [sub_pos, div_lt_iff₀ hr_pos]; linarith
  have hsec_pos : 0 < (k - 1 / r) * (1 - (1 - x) ^ (1 - 1 / (r * k))) ^ (k - 1) :=
    mul_pos hkr_pos (Real.rpow_pos_of_pos (sub_pos.mpr hv_lt) _)
  linarith

/-- Two-sided derivative bounds for `f_kr`: for `k ≥ 1`, `r ≥ 1 / k`, and `x ∈ (0, 1)`,
`1 / (r * k) ≤ deriv (f_kr k r) x ≤ k`. -/
theorem deriv_f_kr_bounds {k r x : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    1 / (r * k) ≤ deriv (f_kr k r) x ∧ deriv (f_kr k r) x ≤ k := by
  have hk_pos : 0 < k := by linarith
  have hrk_ge : 1 ≤ r * k := (div_le_iff₀ hk_pos).mp hr
  have hr_pos : 0 < r := pos_of_mul_pos_left (by linarith) hk_pos.le
  rcases eq_or_lt_of_le hrk_ge with hrk_eq | hrk_gt
  · have hfun : f_kr k r = id := funext fun y ↦ f_kr_eq_self_of_mul_eq_one hk_pos.ne' hrk_eq.symm
    rw [hfun, deriv_id', ← hrk_eq, div_one]
    exact ⟨le_rfl, hk⟩
  · refine ⟨(deriv_f_kr_gt_of_mul_gt_one hk hrk_gt hx).le, ?_⟩
    rw [(hasDerivAt_f_kr hk_pos hr_pos hx).deriv]
    have hfirst := (deriv_f_kr_first_term_bounds hk hrk_gt hx).2
    have ht0 : 0 < 1 - x := sub_pos.mpr hx.2
    have hv_pos : 0 < (1 - x) ^ (1 - 1 / (r * k)) := Real.rpow_pos_of_pos ht0 _
    have hv_lt : (1 - x) ^ (1 - 1 / (r * k)) < 1 :=
      Real.rpow_lt_one ht0.le (by linarith [hx.1])
        (sub_pos.mpr ((div_lt_one (by linarith)).mpr hrk_gt))
    have hpow_le : (1 - (1 - x) ^ (1 - 1 / (r * k))) ^ (k - 1) ≤ 1 :=
      Real.rpow_le_one (sub_nonneg.mpr hv_lt.le) (by linarith) (by linarith)
    have hkr_nonneg : 0 ≤ k - 1 / r := by rw [sub_nonneg, div_le_iff₀ hr_pos]; linarith
    have hsec_le : (k - 1 / r) * (1 - (1 - x) ^ (1 - 1 / (r * k))) ^ (k - 1) ≤ k - 1 / r := by
      nlinarith
    linarith

/-- Two-sided increment bounds for `f_kr`: for `k ≥ 1`, `r ≥ 1 / k`, and `0 ≤ x ≤ y ≤ 1`,
`(1 / (r * k)) * (y - x) ≤ f_kr k r y - f_kr k r x ≤ k * (y - x)`. -/
theorem f_kr_sub_f_kr_bounds {k r x y : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hxy : x ≤ y) :
    (1 / (r * k)) * (y - x) ≤ f_kr k r y - f_kr k r x ∧
      f_kr k r y - f_kr k r x ≤ k * (y - x) := by
  have hk_pos : 0 < k := by linarith
  have hrk_ge : 1 ≤ r * k := (div_le_iff₀ hk_pos).mp hr
  have hr_pos : 0 < r := pos_of_mul_pos_left (by linarith) hk_pos.le
  have hsub : Set.Ioo x y ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun t ht ↦ ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩
  exact diff_trick hxy (continuous_f_kr hk_pos hr).continuousOn
    (fun t ht ↦
      (hasDerivAt_f_kr hk_pos hr_pos (hsub ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (deriv_f_kr_bounds hk hr (hsub ht)).1)
    (fun t ht ↦ (deriv_f_kr_bounds hk hr (hsub ht)).2)

/-- For `k ≥ 1` and `r ≥ 1 / k`, `f_kr k r` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_f_kr {k r : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r) :
    StrictMonoOn (f_kr k r) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hrk_pos : 0 < r * k := lt_of_lt_of_le zero_lt_one ((div_le_iff₀ (by linarith)).mp hr)
  have hlow := (f_kr_sub_f_kr_bounds hk hr hx hy hxy.le).1
  have hpos : 0 < (1 / (r * k)) * (y - x) := mul_pos (by positivity) (sub_pos.mpr hxy)
  linarith

/-- Upper Lipschitz bound for `f_kr`: for `k ≥ 1`, `r ≥ 1 / k`, and `x, x' ∈ [0, 1]`,
`|f_kr k r x - f_kr k r x'| ≤ k * |x - x'|`. -/
theorem abs_f_kr_sub_f_kr_le {k r x x' : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx' : x' ∈ Set.Icc (0 : ℝ) 1) :
    |f_kr k r x - f_kr k r x'| ≤ k * |x - x'| := by
  have hrk_pos : 0 < r * k := lt_of_lt_of_le zero_lt_one ((div_le_iff₀ (by linarith)).mp hr)
  exact (abs_sub_bounds_of_le (by positivity)
    (fun a ha b hb hle ↦ f_kr_sub_f_kr_bounds hk hr ha hb hle) hx hx').2

/-- Lower bi-Lipschitz bound: for `k ≥ 1`, `r ≥ 1 / k`, and `x, x' ∈ [0, 1]`,
`(1 / (r * k)) * |x - x'| ≤ |f_kr k r x - f_kr k r x'|`. -/
theorem le_abs_f_kr_sub_f_kr {k r x x' : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx' : x' ∈ Set.Icc (0 : ℝ) 1) :
    (1 / (r * k)) * |x - x'| ≤ |f_kr k r x - f_kr k r x'| := by
  have hrk_pos : 0 < r * k := lt_of_lt_of_le zero_lt_one ((div_le_iff₀ (by linarith)).mp hr)
  exact (abs_sub_bounds_of_le (by positivity)
    (fun a ha b hb hle ↦ f_kr_sub_f_kr_bounds hk hr ha hb hle) hx hx').1

end DerivativeAndLipschitz

/-! ### Section 2: Auxiliary inequalities, monotonicity in `r`, and distance to `x ^ k` -/

section MonotonicityAndDistance

private lemma rpow_pred_mul_self {t k : ℝ} (ht : 0 ≤ t) (hk : 1 < k) :
    t ^ (k - 1) * t = t ^ k := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow (by linarith)]
  · rw [show t ^ (k - 1) * t = t ^ (k - 1) * t ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add ht_pos, sub_add_cancel]

private lemma rpow_sub_one_expand {t k : ℝ} (ht : 0 ≤ t) (hk : 1 < k) :
    t ^ (k - 1) * (1 + (k - 1) * (1 - t)) = k * t ^ (k - 1) - (k - 1) * t ^ k := by
  calc t ^ (k - 1) * (1 + (k - 1) * (1 - t))
      = k * t ^ (k - 1) - (k - 1) * (t ^ (k - 1) * t) := by ring
    _ = k * t ^ (k - 1) - (k - 1) * t ^ k := by rw [rpow_pred_mul_self ht hk]

/-- For `x ∈ (0, 1)`, `k > 1`, and `u ∈ [1 - x, 1]`, the auxiliary derivative expression
`-1 + (1 - (1 - x) / u) ^ (k - 1) * (1 + (k - 1) * ((1 - x) / u))` attains its maximum on
`[1 - x, 1]` at `u = 1`. -/
theorem auxP_le_at_one {x k u : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hk : 1 < k)
    (hu : u ∈ Set.Icc (1 - x) 1) :
    -1 + (1 - (1 - x) / u) ^ (k - 1) * (1 + (k - 1) * ((1 - x) / u)) ≤
      -1 + x ^ (k - 1) * (1 + (k - 1) * (1 - x)) := by
  set t : ℝ := 1 - (1 - x) / u
  have hu_pos : 0 < u := lt_of_lt_of_le (sub_pos.mpr hx.2) hu.1
  have ht0 : 0 ≤ t := sub_nonneg.mpr ((div_le_one hu_pos).mpr hu.1)
  have htx : t ≤ x := by
    have : 1 - x ≤ (1 - x) / u := by rw [le_div_iff₀ hu_pos]; nlinarith [hu.2, hx.2]
    dsimp only [t]; linarith
  have h1t : 1 - t = (1 - x) / u := by dsimp only [t]; ring
  rw [← h1t, rpow_sub_one_expand ht0 hk, rpow_sub_one_expand hx.1.le hk]
  let h : ℝ → ℝ := fun s ↦ k * s ^ (k - 1) - (k - 1) * s ^ k
  have hcont : ContinuousOn h (Set.Icc t x) :=
    ((continuous_const.mul (Real.continuous_rpow_const (by linarith))).sub
      (continuous_const.mul (Real.continuous_rpow_const (by linarith)))).continuousOn
  have hderiv : ∀ s ∈ Set.Ioo t x, HasDerivAt h (k * (k - 1) * s ^ (k - 2) * (1 - s)) s := by
    intro s hs
    have hs_pos : 0 < s := lt_of_le_of_lt ht0 hs.1
    have h1 := ((hasDerivAt_id' s).rpow_const (p := k - 1) (Or.inl hs_pos.ne')).const_mul k
    have h2 := ((hasDerivAt_id' s).rpow_const (p := k) (Or.inl hs_pos.ne')).const_mul (k - 1)
    convert h1.fun_sub h2 using 1
    have hpow : s ^ (k - 1) = s ^ (k - 2) * s := by
      rw [show s ^ (k - 2) * s = s ^ (k - 2) * s ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hs_pos]; congr 1; ring
    rw [show k - 1 - 1 = k - 2 by ring, hpow]; ring
  have hmono : 0 * (x - t) ≤ h x - h t := mul_le_sub_of_le_deriv htx hcont
    (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hderiv s hs).deriv]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (Real.rpow_nonneg (lt_of_le_of_lt ht0 hs.1).le _)) (by linarith [hs.2, hx.2]))
  dsimp only [h] at hmono
  linarith

/-- Quadratic lower-bound inequality: for `x ∈ [0, 1]` and `k > 1`,
`(1 - x) ^ 2 * min 1 (k * (k - 1) / 2) ≤ 1 - x ^ (k - 1) * (1 + (k - 1) * (1 - x))`. -/
theorem one_sub_rpow_mul_ge {x k : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hk : 1 < k) :
    (1 - x) ^ 2 * min 1 (k * (k - 1) / 2) ≤ 1 - x ^ (k - 1) * (1 + (k - 1) * (1 - x)) := by
  rw [rpow_sub_one_expand hx.1 hk]
  have hkk_pos : 0 < k * (k - 1) := mul_pos (by linarith) (by linarith)
  have hderiv_core : ∀ (c s : ℝ), 0 < s →
      HasDerivAt (fun y : ℝ ↦ 1 - k * y ^ (k - 1) + (k - 1) * y ^ k - c * (1 - y) ^ 2)
        ((1 - s) * (2 * c - k * (k - 1) * s ^ (k - 2))) s := by
    intro c s hs
    have h1 := ((hasDerivAt_id' s).rpow_const (p := k - 1) (Or.inl hs.ne')).const_mul k
    have h2 := ((hasDerivAt_id' s).rpow_const (p := k) (Or.inl hs.ne')).const_mul (k - 1)
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub (1 : ℝ)
    have hsq := (hlin.pow 2).const_mul c
    convert ((h1.const_sub 1).fun_add h2).fun_sub hsq using 1
    have hpow : s ^ (k - 1) = s ^ (k - 2) * s := by
      rw [show s ^ (k - 2) * s = s ^ (k - 2) * s ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hs]; congr 1; ring
    rw [show k - 1 - 1 = k - 2 by ring, hpow]; ring
  have hcont_core : ∀ c : ℝ,
      Continuous (fun y : ℝ ↦ 1 - k * y ^ (k - 1) + (k - 1) * y ^ k - c * (1 - y) ^ 2) :=
    fun c ↦ ((continuous_const.sub (continuous_const.mul
      (Real.continuous_rpow_const (by linarith)))).add
      (continuous_const.mul (Real.continuous_rpow_const (by linarith)))).sub
      (continuous_const.mul ((continuous_const.sub continuous_id).pow 2))
  by_cases hk2 : k ≤ 2
  · rw [min_eq_right (by nlinarith)]
    set c : ℝ := k * (k - 1) / 2
    let φ : ℝ → ℝ := fun y ↦ 1 - k * y ^ (k - 1) + (k - 1) * y ^ k - c * (1 - y) ^ 2
    have hφ1 : φ 1 = 0 := by simp [φ]
    have hstep := sub_le_mul_of_deriv_le (B := 0) hx.2 (hcont_core c).continuousOn
      (fun s hs ↦
        (hderiv_core c s (lt_of_le_of_lt hx.1 hs.1)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hs0 : 0 < s := lt_of_le_of_lt hx.1 hs.1
        rw [(hderiv_core c s hs0).deriv]
        have hpow_ge : 1 ≤ s ^ (k - 2) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs0 hs.2.le (by linarith)
        have hfac : 2 * c - k * (k - 1) * s ^ (k - 2) ≤ 0 := by
          dsimp only [c]; nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.2]) hfac)
    have hφx : 0 ≤ φ x := by linarith
    dsimp only [φ, c] at hφx; linarith
  · push Not at hk2
    rw [min_eq_left (by nlinarith), mul_one]
    let ψ : ℝ → ℝ := fun y ↦ 1 - k * y ^ (k - 1) + (k - 1) * y ^ k - 1 * (1 - y) ^ 2
    have hψ0 : ψ 0 = 0 := by
      simp [ψ, Real.zero_rpow (by linarith : k - 1 ≠ 0), Real.zero_rpow (by linarith : k ≠ 0)]
    have hψ1 : ψ 1 = 0 := by simp [ψ]
    have hrat_pos : 0 < 2 / (k * (k - 1)) := by positivity
    set x₀ : ℝ := (2 / (k * (k - 1))) ^ (1 / (k - 2))
    have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos hrat_pos _
    have hx₀_pow : x₀ ^ (k - 2) = 2 / (k * (k - 1)) := by
      dsimp only [x₀]
      rw [← Real.rpow_mul hrat_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one]
    have hψx : 0 ≤ ψ x := by
      rcases le_total x x₀ with hle | hle
      · have hinc := mul_le_sub_of_le_deriv (A := 0) hx.1 (hcont_core 1).continuousOn
          (fun s hs ↦ (hderiv_core 1 s hs.1).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [(hderiv_core 1 s hs.1).deriv]
            have hspow : s ^ (k - 2) ≤ 2 / (k * (k - 1)) :=
              hx₀_pow ▸ Real.rpow_le_rpow hs.1.le (hs.2.le.trans hle) (by linarith)
            have hmul := mul_le_mul_of_nonneg_left hspow hkk_pos.le
            rw [mul_div_cancel₀ _ hkk_pos.ne'] at hmul
            exact mul_nonneg (by linarith [hs.2, hx.2]) (by linarith))
        linarith
      · have hdec := sub_le_mul_of_deriv_le (B := 0) hx.2 (hcont_core 1).continuousOn
          (fun s hs ↦
            (hderiv_core 1 s
              (lt_of_lt_of_le hx₀_pos (hle.trans hs.1.le))).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            have hs0 : 0 < s := lt_of_lt_of_le hx₀_pos (hle.trans hs.1.le)
            rw [(hderiv_core 1 s hs0).deriv]
            have hspow : 2 / (k * (k - 1)) ≤ s ^ (k - 2) :=
              hx₀_pow ▸ Real.rpow_le_rpow hx₀_pos.le (hle.trans hs.1.le) (by linarith)
            have hmul := mul_le_mul_of_nonneg_left hspow hkk_pos.le
            rw [mul_div_cancel₀ _ hkk_pos.ne'] at hmul
            exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.2]) (by linarith))
        linarith
    dsimp only [ψ] at hψx; linarith

private def auxG (k x u : ℝ) : ℝ :=
  1 - u + u * (1 - (1 - x) / u) ^ k

private lemma auxG_of_rpow {k r x : ℝ} (hk : 0 < k) (hr : 1 / k ≤ r) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    auxG k x ((1 - x) ^ (1 / (r * k))) = f_kr k r x := by
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have ht0 : 0 < 1 - x := sub_pos.mpr hx.2
  have hdiv : (1 - x) / (1 - x) ^ (1 / (r * k)) = (1 - x) ^ ((r * k - 1) / (r * k)) := by
    rw [show (1 - x) / (1 - x) ^ (1 / (r * k)) =
      (1 - x) ^ (1 : ℝ) / (1 - x) ^ (1 / (r * k)) by rw [Real.rpow_one], ← Real.rpow_sub ht0]
    congr 1; field_simp [hr_pos.ne', hk.ne']
  rw [auxG, hdiv, f_kr_def]

private lemma hasDerivAt_auxG {k x u : ℝ} (hk : 1 < k) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hu : u ∈ Set.Ioo (1 - x) 1) :
    HasDerivAt (auxG k x)
      (-1 + (1 - (1 - x) / u) ^ (k - 1) * (1 + (k - 1) * ((1 - x) / u))) u := by
  have hu_pos : 0 < u := lt_trans (sub_pos.mpr hx.2) hu.1
  have hv_pos : 0 < 1 - (1 - x) / u := sub_pos.mpr ((div_lt_one hu_pos).mpr hu.1)
  have hdiv : HasDerivAt (fun s : ℝ ↦ (1 - x) / s) (-(1 - x) / u ^ 2) u := by
    convert (hasDerivAt_inv hu_pos.ne').const_mul (1 - x) using 1
    · ext s; rw [div_eq_mul_inv]
    · ring
  have hvk := (hdiv.const_sub 1).rpow_const (p := k) (Or.inl hv_pos.ne')
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) u := by
    simpa using (hasDerivAt_id' u).const_sub (1 : ℝ)
  have htot := hlin.fun_add ((hasDerivAt_id' u).fun_mul hvk)
  change HasDerivAt (fun s : ℝ ↦ 1 - s + s * (1 - (1 - x) / s) ^ k) _ u
  convert htot using 1
  have hpow : (1 - (1 - x) / u) ^ k = (1 - (1 - x) / u) ^ (k - 1) * (1 - (1 - x) / u) :=
    (rpow_pred_mul_self hv_pos.le hk).symm
  rw [hpow]
  field_simp [hu_pos.ne']
  ring

private lemma auxG_sub_le {k x u₁ u₂ : ℝ} (hk : 1 < k) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (1 - x) 1) (hu₂ : u₂ ∈ Set.Icc (1 - x) 1) (hle : u₁ ≤ u₂) :
    auxG k x u₂ - auxG k x u₁ ≤
      -((1 - x) ^ 2 * min 1 (k * (k - 1) / 2)) * (u₂ - u₁) := by
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hcont : ContinuousOn (auxG k x) (Set.Icc u₁ u₂) := by
    have hne : ∀ s ∈ Set.Icc u₁ u₂, s ≠ 0 :=
      fun s hs ↦ (lt_of_lt_of_le h1x_pos (hu₁.1.trans hs.1)).ne'
    exact (continuous_const.sub continuous_id).continuousOn.add
      (continuous_id.continuousOn.mul
        ((Real.continuous_rpow_const (by linarith)).comp_continuousOn
          (continuousOn_const.sub (continuousOn_const.div continuousOn_id hne))))
  have hsub : Set.Ioo u₁ u₂ ⊆ Set.Ioo (1 - x) 1 :=
    fun s hs ↦ ⟨lt_of_le_of_lt hu₁.1 hs.1, lt_of_lt_of_le hs.2 hu₂.2⟩
  exact sub_le_mul_of_deriv_le hle hcont
    (fun s hs ↦ (hasDerivAt_auxG hk hx (hsub hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hasDerivAt_auxG hk hx (hsub hs)).deriv]
      have hp := auxP_le_at_one hx hk ⟨(hsub hs).1.le, (hsub hs).2.le⟩
      have hq := one_sub_rpow_mul_ge ⟨hx.1.le, hx.2.le⟩ hk
      linarith)

/-- Strict antitonicity of `f_kr` in the sparsity parameter `r`: for `k > 1`, `1 / k ≤ r < r'`,
and `x ∈ (0, 1)`, `f_kr k r' x < f_kr k r x`. -/
theorem f_kr_strictAnti_in_r {k r r' x : ℝ} (hk : 1 < k) (hr : 1 / k ≤ r) (hrr' : r < r')
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    f_kr k r' x < f_kr k r x := by
  have hk_pos : 0 < k := by linarith
  have hrk_ge : 1 ≤ r * k := (div_le_iff₀ hk_pos).mp hr
  have hr_pos : 0 < r := pos_of_mul_pos_left (by linarith) hk_pos.le
  have hr'_pos : 0 < r' := hr_pos.trans hrr'
  have hr' : 1 / k ≤ r' := hr.trans hrr'.le
  have ht0 : 0 < 1 - x := sub_pos.mpr hx.2
  have ht1 : 1 - x < 1 := by linarith [hx.1]
  have hexp_lt : 1 / (r' * k) < 1 / (r * k) :=
    one_div_lt_one_div_of_lt (by linarith) (mul_lt_mul_of_pos_right hrr' hk_pos)
  set u₁ : ℝ := (1 - x) ^ (1 / (r * k))
  set u₂ : ℝ := (1 - x) ^ (1 / (r' * k))
  have hu_lt : u₁ < u₂ := Real.rpow_lt_rpow_of_exponent_gt ht0 ht1 hexp_lt
  have hu₁ : u₁ ∈ Set.Icc (1 - x) 1 := by
    refine ⟨?_, Real.rpow_le_one ht0.le ht1.le (by positivity)⟩
    conv_lhs => rw [← Real.rpow_one (1 - x)]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le ((div_le_one (by linarith)).mpr hrk_ge)
  have hu₂ : u₂ ∈ Set.Icc (1 - x) 1 :=
    ⟨hu₁.1.trans hu_lt.le, Real.rpow_le_one ht0.le ht1.le (by positivity)⟩
  have hdec := auxG_sub_le hk hx hu₁ hu₂ hu_lt.le
  rw [auxG_of_rpow hk_pos hr hx, auxG_of_rpow hk_pos hr' hx] at hdec
  have hmin_pos : 0 < min 1 (k * (k - 1) / 2) := lt_min zero_lt_one (by nlinarith)
  have hpos : 0 < (1 - x) ^ 2 * min 1 (k * (k - 1) / 2) * (u₂ - u₁) :=
    mul_pos (mul_pos (sq_pos_of_pos ht0) hmin_pos) (sub_pos.mpr hu_lt)
  linarith

/-- Non-strict antitonicity of `f_kr` in `r`: for `k ≥ 1`, `1 / k ≤ r ≤ r'`, and `x ∈ [0, 1]`,
`f_kr k r' x ≤ f_kr k r x`. -/
theorem f_kr_antitone_in_r {k r r' x : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r) (hrr' : r ≤ r')
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    f_kr k r' x ≤ f_kr k r x := by
  have hk_pos : 0 < k := by linarith
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hr'_pos : 0 < r' := lt_of_lt_of_le hr_pos hrr'
  rcases eq_or_lt_of_le hk with rfl | hk_gt
  · rw [f_kr_one_k hr'_pos hx, f_kr_one_k hr_pos hx]
  · rcases eq_or_lt_of_le hrr' with rfl | hrr'_lt
    · exact le_rfl
    · rcases eq_or_lt_of_le hx.1 with rfl | hx0
      · rw [f_kr_zero hk_pos.ne', f_kr_zero hk_pos.ne']
      · rcases eq_or_lt_of_le hx.2 with rfl | hx1
        · rw [f_kr_one hk_pos.ne' hr'_pos.ne', f_kr_one hk_pos.ne' hr_pos.ne']
        · exact (f_kr_strictAnti_in_r hk_gt hr hrr'_lt ⟨hx0, hx1⟩).le

/-- The constant `min (1 / k) ((k - 1) / 2)` appearing in the quantitative lower bound
of `f_kr k r x` above `x ^ k`. -/
def distToPowerConst (k : ℝ) : ℝ :=
  min (1 / k) ((k - 1) / 2)

lemma distToPowerConst_def (k : ℝ) :
    distToPowerConst k = min (1 / k) ((k - 1) / 2) := by rfl

/-- For `k > 1`, `distToPowerConst k` is strictly positive. -/
lemma distToPowerConst_pos {k : ℝ} (hk : 1 < k) : 0 < distToPowerConst k :=
  lt_min (by positivity) (by linarith)

/-- Quantitative lower bound of `f_kr k r x` above `x ^ k`: for `x ∈ [0, 1]`, `k > 1`, and
`r ≥ 1 / k`, `x ^ k + distToPowerConst k * (x * (1 - x) ^ 2 / r) ≤ f_kr k r x`. -/
theorem f_kr_ge_rpow_add {x k r : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hk : 1 < k) (hr : 1 / k ≤ r) :
    x ^ k + distToPowerConst k * (x * (1 - x) ^ 2 / r) ≤ f_kr k r x := by
  have hk_pos : 0 < k := by linarith
  have hrk_ge : 1 ≤ r * k := (div_le_iff₀ hk_pos).mp hr
  have hr_pos : 0 < r := pos_of_mul_pos_left (by linarith) hk_pos.le
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [f_kr_zero hk_pos.ne', Real.zero_rpow hk_pos.ne']; simp
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [f_kr_one hk_pos.ne' hr_pos.ne', Real.one_rpow]; simp
    · have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
      have ht0 : 0 < 1 - x := sub_pos.mpr hx1
      have ht1 : 1 - x < 1 := by linarith
      set u : ℝ := (1 - x) ^ (1 / (r * k))
      have hu : u ∈ Set.Icc (1 - x) 1 := by
        refine ⟨?_, Real.rpow_le_one ht0.le ht1.le (by positivity)⟩
        conv_lhs => rw [← Real.rpow_one (1 - x)]
        exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le ((div_le_one (by linarith)).mpr hrk_ge)
      have hdec := auxG_sub_le hk hx_oo hu ⟨ht1.le, le_rfl⟩ hu.2
      rw [auxG_of_rpow hk_pos hr hx_oo, show auxG k x 1 = x ^ k by simp [auxG]] at hdec
      have hmin_eq : min 1 (k * (k - 1) / 2) = k * distToPowerConst k := by
        rw [distToPowerConst_def, mul_min_of_nonneg _ _ hk_pos.le, mul_one_div_cancel hk_pos.ne',
          mul_div_assoc']
      have h1u : x / (r * k) ≤ 1 - u := by
        rcases eq_or_lt_of_le hrk_ge with hrk_eq | hrk_gt
        · dsimp only [u]; rw [← hrk_eq, div_one, div_one, Real.rpow_one]; linarith
        · have hlt := mul_lt_one_sub_rpow (x := 1 / (r * k)) (t := x)
            (by positivity) ((div_lt_one (by linarith)).mpr hrk_gt) hx0 hx1
          dsimp only [u]; linarith [show x * (1 / (r * k)) = x / (r * k) by ring]
      have hC_nonneg : 0 ≤ (1 - x) ^ 2 * (k * distToPowerConst k) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg hk_pos.le (distToPowerConst_pos hk).le)
      have hstep := mul_le_mul_of_nonneg_left h1u hC_nonneg
      have hsimp : (1 - x) ^ 2 * (k * distToPowerConst k) * (x / (r * k)) =
          distToPowerConst k * (x * (1 - x) ^ 2 / r) := by field_simp [hk_pos.ne', hr_pos.ne']
      rw [hmin_eq] at hdec; linarith

/-- For `k ≥ 1`, `r ≥ 1 / k`, and `x ∈ [0, 1]`, `x ^ k ≤ f_kr k r x`. -/
theorem rpow_le_f_kr {x k r : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hk : 1 ≤ k) (hr : 1 / k ≤ r) :
    x ^ k ≤ f_kr k r x := by
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  rcases eq_or_lt_of_le hk with rfl | hk_gt
  · rw [Real.rpow_one, f_kr_one_k hr_pos hx]
  · have hge := f_kr_ge_rpow_add hx hk_gt hr
    have hnonneg : 0 ≤ distToPowerConst k * (x * (1 - x) ^ 2 / r) :=
      mul_nonneg (distToPowerConst_pos hk_gt).le
        (div_nonneg (mul_nonneg hx.1 (sq_nonneg _)) hr_pos.le)
    linarith

end MonotonicityAndDistance

/-! ### Section 3: Limit as `r → ∞` and the inverse function `f_kr_inv` -/

section LimitAndInverse

/-- Pointwise limit as `r → ∞`: for `k > 0` and `x ∈ [0, 1]`,
`lim_{r → ∞} f_kr k r x = x ^ k`. -/
theorem tendsto_f_kr_atTop {k x : ℝ} (hk : 0 < k) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun r : ℝ ↦ f_kr k r x) Filter.atTop (nhds (x ^ k)) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp_rw [f_kr_zero hk.ne', Real.zero_rpow hk.ne']
    exact tendsto_const_nhds
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [Real.one_rpow]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
      exact (f_kr_one hk.ne' hr.ne').symm
    · have ht0 : 0 < 1 - x := sub_pos.mpr hx1
      have hmul : Filter.Tendsto (fun r : ℝ ↦ r * k) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_mul_const hk Filter.tendsto_id
      have hinv : Filter.Tendsto (fun r : ℝ ↦ 1 / (r * k)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hmul
      have hb : Filter.Tendsto (fun r : ℝ ↦ (r * k - 1) / (r * k)) Filter.atTop (nhds 1) := by
        have hsub : Filter.Tendsto (fun r : ℝ ↦ 1 - 1 / (r * k)) Filter.atTop (nhds (1 - 0)) :=
          tendsto_const_nhds.sub hinv
        rw [sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
        have hrk : r * k ≠ 0 := (mul_pos hr hk).ne'
        field_simp [hrk]
      have hpa : Filter.Tendsto (fun r : ℝ ↦ (1 - x) ^ (1 / (r * k))) Filter.atTop (nhds 1) := by
        simpa only [Function.comp_def, Real.rpow_zero] using
          (Real.continuousAt_const_rpow ht0.ne').tendsto.comp hinv
      have hpb : Filter.Tendsto (fun r : ℝ ↦ (1 - x) ^ ((r * k - 1) / (r * k)))
          Filter.atTop (nhds (1 - x)) := by
        simpa only [Function.comp_def, Real.rpow_one] using
          (Real.continuousAt_const_rpow ht0.ne').tendsto.comp hb
      have hu : Filter.Tendsto (fun r : ℝ ↦ 1 - (1 - x) ^ ((r * k - 1) / (r * k)))
          Filter.atTop (nhds x) := by
        simpa [sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hpb
      have huk : Filter.Tendsto (fun r : ℝ ↦ (1 - (1 - x) ^ ((r * k - 1) / (r * k))) ^ k)
          Filter.atTop (nhds (x ^ k)) :=
        (Real.continuous_rpow_const hk.le).continuousAt.tendsto.comp hu
      have hcomb := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpa).add (hpa.mul huk)
      rw [show (1 : ℝ) - 1 + 1 * x ^ k = x ^ k by ring] at hcomb
      simpa only [f_kr_def] using hcomb

/-- For `k > 0` and `r ≥ 1 / k`, the image of `[0, 1]` under `f_kr k r` is `[0, 1]`. -/
theorem f_kr_image_Icc {k r : ℝ} (hk : 0 < k) (hr : 1 / k ≤ r) :
    f_kr k r '' Set.Icc 0 1 = Set.Icc 0 1 := by
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  refine Set.Subset.antisymm (fun y hy ↦ ?_) ?_
  · rcases hy with ⟨x, hx, rfl⟩
    exact f_kr_mem_Icc hk hr hx
  · have hivt := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) (continuousOn_f_kr hk hr)
    rwa [f_kr_zero hk.ne', f_kr_one hk.ne' hr_pos.ne'] at hivt

/-- The inverse function `f_{k,r}⁻¹ : [0, 1] → [0, 1]` of `f_kr k r` on `[0, 1]`. -/
def f_kr_inv (k r y : ℝ) : ℝ :=
  Function.invFunOn (f_kr k r) (Set.Icc (0 : ℝ) 1) y

lemma f_kr_inv_def (k r y : ℝ) :
    f_kr_inv k r y = Function.invFunOn (f_kr k r) (Set.Icc (0 : ℝ) 1) y := by rfl

/-- For `k > 0`, `r ≥ 1 / k`, and `y ∈ [0, 1]`, `f_kr_inv k r y ∈ [0, 1]`. -/
theorem f_kr_inv_mem_Icc {k r y : ℝ} (hk : 0 < k) (hr : 1 / k ≤ r) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    f_kr_inv k r y ∈ Set.Icc (0 : ℝ) 1 := by
  have hy' : y ∈ f_kr k r '' Set.Icc 0 1 := by rwa [f_kr_image_Icc hk hr]
  rw [f_kr_inv_def]
  exact Function.invFunOn_mem hy'

/-- Right-inverse identity: for `k > 0`, `r ≥ 1 / k`, and `y ∈ [0, 1]`,
`f_kr k r (f_kr_inv k r y) = y`. -/
theorem f_kr_f_kr_inv {k r y : ℝ} (hk : 0 < k) (hr : 1 / k ≤ r) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    f_kr k r (f_kr_inv k r y) = y := by
  have hy' : y ∈ f_kr k r '' Set.Icc 0 1 := by rwa [f_kr_image_Icc hk hr]
  rw [f_kr_inv_def]
  exact Function.invFunOn_eq hy'

/-- Left-inverse identity: for `k ≥ 1`, `r ≥ 1 / k`, and `x ∈ [0, 1]`,
`f_kr_inv k r (f_kr k r x) = x`. -/
theorem f_kr_inv_f_kr {k r x : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    f_kr_inv k r (f_kr k r x) = x := by
  rw [f_kr_inv_def]
  exact (strictMonoOn_f_kr hk hr).injOn.leftInvOn_invFunOn hx

/-- At `y = 0`, `f_kr_inv k r 0 = 0` for `k ≥ 1` and `r ≥ 1 / k`. -/
theorem f_kr_inv_zero {k r : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r) : f_kr_inv k r 0 = 0 := by
  have hk_pos : 0 < k := by linarith
  simpa [f_kr_zero hk_pos.ne'] using f_kr_inv_f_kr hk hr (Set.left_mem_Icc.mpr zero_le_one)

/-- At `y = 1`, `f_kr_inv k r 1 = 1` for `k ≥ 1` and `r ≥ 1 / k`. -/
theorem f_kr_inv_one {k r : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r) : f_kr_inv k r 1 = 1 := by
  have hk_pos : 0 < k := by linarith
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  simpa [f_kr_one hk_pos.ne' hr_pos.ne'] using
    f_kr_inv_f_kr hk hr (Set.right_mem_Icc.mpr zero_le_one)

/-- For `k ≥ 1` and `r ≥ 1 / k`, `f_kr_inv k r` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_f_kr_inv {k r : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r) :
    StrictMonoOn (f_kr_inv k r) (Set.Icc 0 1) := by
  have hk_pos : 0 < k := by linarith
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hge
  push Not at hge
  have hle := (strictMonoOn_f_kr hk hr).monotoneOn
    (f_kr_inv_mem_Icc hk_pos hr hy₂) (f_kr_inv_mem_Icc hk_pos hr hy₁) hge
  rw [f_kr_f_kr_inv hk_pos hr hy₂, f_kr_f_kr_inv hk_pos hr hy₁] at hle
  linarith

/-- For `k ≥ 1`, `r ≥ 1 / k`, and `y ∈ (0, 1)`, `f_kr_inv k r y ∈ (0, 1)`. -/
theorem f_kr_inv_mem_Ioo {k r y : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    f_kr_inv k r y ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmono := strictMonoOn_f_kr_inv hk hr
  refine ⟨?_, ?_⟩
  · simpa [f_kr_inv_zero hk hr] using
      hmono (Set.left_mem_Icc.mpr zero_le_one) ⟨hy.1.le, hy.2.le⟩ hy.1
  · simpa [f_kr_inv_one hk hr] using
      hmono ⟨hy.1.le, hy.2.le⟩ (Set.right_mem_Icc.mpr zero_le_one) hy.2

/-- Order Galois equivalence: `f_kr_inv k r y ≤ x ↔ y ≤ f_kr k r x` on `[0, 1]`. -/
theorem f_kr_inv_le_iff {k r x y : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    f_kr_inv k r y ≤ x ↔ y ≤ f_kr k r x := by
  have hk_pos : 0 < k := by linarith
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have := (strictMonoOn_f_kr hk hr).monotoneOn (f_kr_inv_mem_Icc hk_pos hr hy) hx hle
    rwa [f_kr_f_kr_inv hk_pos hr hy] at this
  · have := (strictMonoOn_f_kr_inv hk hr).monotoneOn hy (f_kr_mem_Icc hk_pos hr hx) hle
    rwa [f_kr_inv_f_kr hk hr hx] at this

/-- Order Galois equivalence: `x ≤ f_kr_inv k r y ↔ f_kr k r x ≤ y` on `[0, 1]`. -/
theorem le_f_kr_inv_iff {k r x y : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    x ≤ f_kr_inv k r y ↔ f_kr k r x ≤ y := by
  have hk_pos : 0 < k := by linarith
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have := (strictMonoOn_f_kr hk hr).monotoneOn hx (f_kr_inv_mem_Icc hk_pos hr hy) hle
    rwa [f_kr_f_kr_inv hk_pos hr hy] at this
  · have := (strictMonoOn_f_kr_inv hk hr).monotoneOn (f_kr_mem_Icc hk_pos hr hx) hy hle
    rwa [f_kr_inv_f_kr hk hr hx] at this

/-- Strict order equivalence: `f_kr_inv k r y < x ↔ y < f_kr k r x` on `[0, 1]`. -/
theorem f_kr_inv_lt_iff {k r x y : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    f_kr_inv k r y < x ↔ y < f_kr k r x := by
  rw [← not_le, ← not_le, le_f_kr_inv_iff hk hr hx hy]

/-- Strict order equivalence: `x < f_kr_inv k r y ↔ f_kr k r x < y` on `[0, 1]`. -/
theorem lt_f_kr_inv_iff {k r x y : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    x < f_kr_inv k r y ↔ f_kr k r x < y := by
  rw [← not_le, ← not_le, f_kr_inv_le_iff hk hr hx hy]

/-- Two-sided increment bounds for `f_kr_inv`: for `k ≥ 1`, `r ≥ 1 / k`, and `0 ≤ y₁ ≤ y₂ ≤ 1`,
`(1 / k) * (y₂ - y₁) ≤ f_kr_inv k r y₂ - f_kr_inv k r y₁ ≤ (r * k) * (y₂ - y₁)`. -/
theorem f_kr_inv_sub_bounds {k r y₁ y₂ : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r)
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) (hle : y₁ ≤ y₂) :
    (1 / k) * (y₂ - y₁) ≤ f_kr_inv k r y₂ - f_kr_inv k r y₁ ∧
      f_kr_inv k r y₂ - f_kr_inv k r y₁ ≤ (r * k) * (y₂ - y₁) := by
  have hk_pos : 0 < k := by linarith
  have hrk_pos : 0 < r * k := lt_of_lt_of_le zero_lt_one ((div_le_iff₀ hk_pos).mp hr)
  have hb := f_kr_sub_f_kr_bounds hk hr (f_kr_inv_mem_Icc hk_pos hr hy₁)
    (f_kr_inv_mem_Icc hk_pos hr hy₂) ((strictMonoOn_f_kr_inv hk hr).monotoneOn hy₁ hy₂ hle)
  rw [f_kr_f_kr_inv hk_pos hr hy₁, f_kr_f_kr_inv hk_pos hr hy₂] at hb
  constructor
  · rw [one_div_mul_eq_div, div_le_iff₀ hk_pos]; linarith [hb.2]
  · have hmul := mul_le_mul_of_nonneg_left hb.1 hrk_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hrk_pos.ne', one_mul] at hmul

/-- Upper Lipschitz bound for `f_kr_inv`: for `k ≥ 1`, `r ≥ 1 / k`, and `y, y' ∈ [0, 1]`,
`|f_kr_inv k r y - f_kr_inv k r y'| ≤ r * k * |y - y'|`. -/
theorem abs_f_kr_inv_sub_le {k r y y' : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hy' : y' ∈ Set.Icc (0 : ℝ) 1) :
    |f_kr_inv k r y - f_kr_inv k r y'| ≤ r * k * |y - y'| :=
  (abs_sub_bounds_of_le (by positivity : 0 ≤ 1 / k)
    (fun a ha b hb hle ↦ f_kr_inv_sub_bounds hk hr ha hb hle) hy hy').2

/-- Lower bi-Lipschitz bound for `f_kr_inv`: for `k ≥ 1`, `r ≥ 1 / k`, and `y, y' ∈ [0, 1]`,
`(1 / k) * |y - y'| ≤ |f_kr_inv k r y - f_kr_inv k r y'|`. -/
theorem le_abs_f_kr_inv_sub {k r y y' : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hy' : y' ∈ Set.Icc (0 : ℝ) 1) :
    (1 / k) * |y - y'| ≤ |f_kr_inv k r y - f_kr_inv k r y'| :=
  (abs_sub_bounds_of_le (by positivity : 0 ≤ 1 / k)
    (fun a ha b hb hle ↦ f_kr_inv_sub_bounds hk hr ha hb hle) hy hy').1

/-- For `k ≥ 1` and `r ≥ 1 / k`, `f_kr_inv k r` is continuous on `[0, 1]`. -/
theorem continuousOn_f_kr_inv {k r : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r) :
    ContinuousOn (f_kr_inv k r) (Set.Icc 0 1) := by
  have hrk_pos : 0 < r * k := lt_of_lt_of_le zero_lt_one ((div_le_iff₀ (by linarith)).mp hr)
  refine Metric.continuousOn_iff.mpr fun y hy ε hε ↦
    ⟨ε / (r * k), by positivity, fun y' hy' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |f_kr_inv k r y' - f_kr_inv k r y|
      ≤ r * k * |y' - y| := abs_f_kr_inv_sub_le hk hr hy' hy
    _ < r * k * (ε / (r * k)) := mul_lt_mul_of_pos_left hdist hrk_pos
    _ = ε := mul_div_cancel₀ ε hrk_pos.ne'

/-- Monotonicity of `f_kr_inv` in `r`: for `k ≥ 1`, `1 / k ≤ r ≤ r'`, and `y ∈ [0, 1]`,
`f_kr_inv k r y ≤ f_kr_inv k r' y`. -/
theorem f_kr_inv_mono_in_r {k r r' y : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r) (hrr' : r ≤ r')
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    f_kr_inv k r y ≤ f_kr_inv k r' y := by
  have hk_pos : 0 < k := by linarith
  have hr' : 1 / k ≤ r' := hr.trans hrr'
  rw [le_f_kr_inv_iff hk hr' (f_kr_inv_mem_Icc hk_pos hr hy) hy]
  calc f_kr k r' (f_kr_inv k r y)
      ≤ f_kr k r (f_kr_inv k r y) := f_kr_antitone_in_r hk hr hrr' (f_kr_inv_mem_Icc hk_pos hr hy)
    _ = y := f_kr_f_kr_inv hk_pos hr hy

/-- Upper power bound on `f_kr_inv`: for `k ≥ 1`, `r ≥ 1 / k`, and `y ∈ [0, 1]`,
`f_kr_inv k r y ≤ y ^ (1 / k)`. -/
theorem f_kr_inv_le_rpow {k r y : ℝ} (hk : 1 ≤ k) (hr : 1 / k ≤ r) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    f_kr_inv k r y ≤ y ^ (1 / k) := by
  have hk_pos : 0 < k := by linarith
  have hx := f_kr_inv_mem_Icc hk_pos hr hy
  have hpow : (f_kr_inv k r y) ^ k ≤ y :=
    (rpow_le_f_kr hx hk hr).trans_eq (f_kr_f_kr_inv hk_pos hr hy)
  calc f_kr_inv k r y
      = ((f_kr_inv k r y) ^ k) ^ (1 / k) := by
        rw [← Real.rpow_mul hx.1, mul_one_div_cancel hk_pos.ne', Real.rpow_one]
    _ ≤ y ^ (1 / k) := Real.rpow_le_rpow (Real.rpow_nonneg hx.1 _) hpow (by positivity)

end LimitAndInverse

end

end Papers.arxiv_2601_20039
