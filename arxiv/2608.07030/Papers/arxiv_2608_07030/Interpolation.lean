module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Perelmuter, "A short note on Meyers'
   theorem", arXiv:2608.07030, https://arxiv.org/abs/2608.07030. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.RieszTensorReflection
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Riesz--Thorin Interpolation Estimates for the Riesz Reflection Operator

This module formalizes the calculus and Riesz--Thorin interpolation arguments in M. A. Perelmuter,
"A short note on Meyers' theorem" (`arXiv:2608.07030`):

* **Lemma 1**: Given $\|\mathbf{T}_{\mathbb{C}}\|_{p,p} \le 2p^* - 1$,
  interpolating between $L^2$ ($\|\mathbf{T}\|_{2,2} = 1$) and $L^6$ ($\|\mathbf{T}\|_{6,6} \le 11$)
  yields $\|\mathbf{T}\|_{p,p} \le \frac{13}{5}(p^* - 2) + 1$ for all $1 < p < \infty$.
  The proof follows the paper's exact concavity/convexity split of
  $G(\theta) = 3 + \frac{42}{5}\theta - (3 - 2\theta) 11^\theta$ at the unique inflection point
  $\theta_0 = \frac{3}{2} - \frac{2}{\log 11}$ and tangent-line lower bound at $\theta_1 = 0.86$.
* **Remark 1**: Pure $L^2$--$L^7$ Riesz--Thorin gap inequality (`remark1_gap_nonneg`) underlying
  the Iwaniec--Sbordone constant $7$, together with `remark1_literal_bound_false` disproving the
  literal formula $\|\mathbf{T}\|_{p,p} \le 7p - 13$ (`MeyersImprove.tex`, line 81) for
  $1 < p < 2$ (witnessed at $p = 3/2$; see `Papers/arxiv_2608_07030/README.md`).
* **Remark 2**: Refining the upper interpolation endpoint to $L^{13/2}$ improves the constant
  $2.6 = \frac{13}{5}$ to $2.55 = \frac{51}{20}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_07030

open scoped ENNReal

/-! ### Private calculus, numerical, and interpolation helpers -/

private theorem hasDerivAt_gap (a b c m : ℝ) (hm : 0 < m) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c + a * t - (c - b * t) * m ^ t)
      (a + m ^ θ * (b - (c - b * θ) * Real.log m)) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c + a * t) a θ := by
    convert (hasDerivAt_const θ c).fun_add ((hasDerivAt_id' θ).const_mul a) using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ c - b * t) (-b) θ := by
    convert (hasDerivAt_const θ c).fun_sub ((hasDerivAt_id' θ).const_mul b) using 1
    ring
  have h3 : HasDerivAt (fun t : ℝ ↦ m ^ t) (m ^ θ * Real.log m) θ := by
    simpa [mul_comm] using (hasDerivAt_id' θ).const_rpow hm
  have hprod := h2.mul h3
  convert h1.fun_sub hprod using 1
  ring

private theorem hasDerivAt_gapDeriv (a b c m : ℝ) (hm : 0 < m) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a + m ^ t * (b - (c - b * t) * Real.log m))
      (m ^ θ * Real.log m * (2 * b - (c - b * θ) * Real.log m)) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ m ^ t) (m ^ θ * Real.log m) θ := by
    simpa [mul_comm] using (hasDerivAt_id' θ).const_rpow hm
  have h2 : HasDerivAt (fun t : ℝ ↦ b - (c - b * t) * Real.log m) (b * Real.log m) θ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ c - b * t) (-b) θ := by
      convert (hasDerivAt_const θ c).fun_sub ((hasDerivAt_id' θ).const_mul b) using 1
      ring
    convert (hasDerivAt_const θ b).fun_sub (hlin.mul_const (Real.log m)) using 1
    ring
  have hprod := (hasDerivAt_const θ a).fun_add (h1.mul h2)
  convert hprod using 1
  ring

private theorem concaveOn_gap (a b c m : ℝ) (hm : 1 < m) (hb : 0 < b) :
    ConcaveOn ℝ (Set.Icc 0 (c / b - 2 / Real.log m))
      (fun t : ℝ ↦ c + a * t - (c - b * t) * m ^ t) := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hlog : 0 < Real.log m := Real.log_pos hm
  have hderiv : deriv (fun t : ℝ ↦ c + a * t - (c - b * t) * m ^ t) =
      fun t ↦ a + m ^ t * (b - (c - b * t) * Real.log m) :=
    funext fun t ↦ (hasDerivAt_gap a b c m hm0 t).deriv
  refine concaveOn_of_deriv2_nonpos' (convex_Icc _ _)
    (fun t _ ↦ (hasDerivAt_gap a b c m hm0 t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ by
      rw [hderiv]
      exact (hasDerivAt_gapDeriv a b c m hm0 t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  change deriv (deriv (fun t : ℝ ↦ c + a * t - (c - b * t) * m ^ t)) t ≤ 0
  rw [hderiv, (hasDerivAt_gapDeriv a b c m hm0 t).deriv]
  have hfac : 2 * b - (c - b * t) * Real.log m ≤ 0 := by
    have ht' : t ≤ c / b - 2 / Real.log m := ht.2
    have hmul : b * t ≤ c - 2 * b / Real.log m := by
      have := mul_le_mul_of_nonneg_left ht' hb.le
      have hcalc : b * (c / b - 2 / Real.log m) = c - 2 * b / Real.log m := by
        field_simp [hb.ne']
      linarith
    have hsub : 2 * b / Real.log m ≤ c - b * t := by linarith
    have := mul_le_mul_of_nonneg_right hsub hlog.le
    rw [div_mul_cancel₀ _ hlog.ne'] at this
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.rpow_nonneg hm0.le _) hlog.le) hfac

private theorem convexOn_gap (a b c m : ℝ) (hm : 1 < m) (hb : 0 < b) :
    ConvexOn ℝ (Set.Icc (c / b - 2 / Real.log m) 1)
      (fun t : ℝ ↦ c + a * t - (c - b * t) * m ^ t) := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hlog : 0 < Real.log m := Real.log_pos hm
  have hderiv : deriv (fun t : ℝ ↦ c + a * t - (c - b * t) * m ^ t) =
      fun t ↦ a + m ^ t * (b - (c - b * t) * Real.log m) :=
    funext fun t ↦ (hasDerivAt_gap a b c m hm0 t).deriv
  refine convexOn_of_deriv2_nonneg' (convex_Icc _ _)
    (fun t _ ↦ (hasDerivAt_gap a b c m hm0 t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ by
      rw [hderiv]
      exact (hasDerivAt_gapDeriv a b c m hm0 t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  change 0 ≤ deriv (deriv (fun t : ℝ ↦ c + a * t - (c - b * t) * m ^ t)) t
  rw [hderiv, (hasDerivAt_gapDeriv a b c m hm0 t).deriv]
  have hfac : 0 ≤ 2 * b - (c - b * t) * Real.log m := by
    have ht' : c / b - 2 / Real.log m ≤ t := ht.1
    have hmul : c - 2 * b / Real.log m ≤ b * t := by
      have := mul_le_mul_of_nonneg_left ht' hb.le
      have hcalc : b * (c / b - 2 / Real.log m) = c - 2 * b / Real.log m := by
        field_simp [hb.ne']
      linarith
    have hsub : c - b * t ≤ 2 * b / Real.log m := by linarith
    have := mul_le_mul_of_nonneg_right hsub hlog.le
    rw [div_mul_cancel₀ _ hlog.ne'] at this
    linarith
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hm0.le _) hlog.le) hfac

private theorem nonneg_of_concaveOn_Icc {f : ℝ → ℝ} {a b x : ℝ}
    (hfc : ConcaveOn ℝ (Set.Icc a b) f) (hab : a < b)
    (ha : 0 ≤ f a) (hb : 0 ≤ f b) (hx : x ∈ Set.Icc a b) : 0 ≤ f x := by
  have hba : 0 < b - a := sub_pos.2 hab
  let t : ℝ := (x - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hx.1) hba.le
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one hba).2 (by linarith [hx.2])
    linarith
  have hcomb : (1 - t) • a + t • b = x := by
    simp only [smul_eq_mul, t]
    field_simp [hba.ne']
    ring
  have hineq := hfc.2 (Set.left_mem_Icc.2 hab.le) (Set.right_mem_Icc.2 hab.le) ht1 ht0 (by ring)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hineq
  exact le_trans (add_nonneg (mul_nonneg ht1 ha) (mul_nonneg ht0 hb)) hineq

private theorem tangent_le_of_convexOn_Icc {f : ℝ → ℝ} {a b x₀ x : ℝ}
    (hfc : ConvexOn ℝ (Set.Icc a b) f) (hfd : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    f x₀ + deriv f x₀ * (x - x₀) ≤ f x := by
  have hmono : MonotoneOn (deriv f) (Set.Icc a b) := hfc.monotoneOn_deriv hfd
  rcases lt_trichotomy x₀ x with hlt | rfl | hgt
  · have hsub : Set.Icc x₀ x ⊆ Set.Icc a b := fun t ht ↦ ⟨hx₀.1.trans ht.1, ht.2.trans hx.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt
      (fun t ht ↦ (hfd t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hfd t (hsub ⟨ht.1.le, ht.2.le⟩)).differentiableWithinAt)
    have hdc : deriv f x₀ ≤ deriv f c := hmono hx₀ (hsub ⟨hc.1.le, hc.2.le⟩) hc.1.le
    rw [hslope] at hdc
    have hpos : 0 < x - x₀ := sub_pos.2 hlt
    have hmul := mul_le_mul_of_nonneg_right hdc hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul
    linarith
  · simp
  · have hsub : Set.Icc x x₀ ⊆ Set.Icc a b := fun t ht ↦ ⟨hx.1.trans ht.1, ht.2.trans hx₀.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hgt
      (fun t ht ↦ (hfd t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hfd t (hsub ⟨ht.1.le, ht.2.le⟩)).differentiableWithinAt)
    have hdc : deriv f c ≤ deriv f x₀ := hmono (hsub ⟨hc.1.le, hc.2.le⟩) hx₀ hc.2.le
    rw [hslope] at hdc
    have hpos : 0 < x₀ - x := sub_pos.2 hgt
    have hmul := mul_le_mul_of_nonneg_right hdc hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul
    linarith

private theorem linear_nonneg_on_Icc {c₀ c₁ a b x : ℝ}
    (ha : 0 ≤ c₀ + c₁ * a) (hb : 0 ≤ c₀ + c₁ * b) (hx : x ∈ Set.Icc a b) :
    0 ≤ c₀ + c₁ * x := by
  by_cases h : 0 ≤ c₁
  · nlinarith [hx.1]
  · nlinarith [hx.2]

private theorem log_one_add_ge_sub_sq {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hg_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t ^ 2 / (1 + t)) t := by
    intro t ht
    have hpos : (0 : ℝ) < 1 + t := by linarith [Set.mem_Ici.1 ht]
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      convert ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).log hpos.ne' using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert ((hasDerivAt_pow 2 t).div_const 2) using 1
        ring
      exact (hasDerivAt_id' t).fun_sub hsq
    convert h1.fun_sub h2 using 1
    field_simp [hpos.ne']
    ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hg_deriv t (interior_subset ht)).deriv]
        have hpos : (0 : ℝ) < 1 + t := by linarith [Set.mem_Ici.1 (interior_subset ht)]
        exact div_nonneg (sq_nonneg t) hpos.le)
  have h0x := hmono Set.self_mem_Ici hx hx
  simp only [g, add_zero, Real.log_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0x
  linarith

private theorem log_one_add_le_add_cube {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let g : ℝ → ℝ := fun t ↦ (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)
  have hg_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t ^ 3 / (1 + t)) t := by
    intro t ht
    have hpos : (0 : ℝ) < 1 + t := by linarith [Set.mem_Ici.1 ht]
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      convert ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).log hpos.ne' using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2 + s ^ 3 / 3) (1 - t + t ^ 2) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert ((hasDerivAt_pow 2 t).div_const 2) using 1
        ring
      have hcu : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
        convert ((hasDerivAt_pow 3 t).div_const 3) using 1
        ring
      exact ((hasDerivAt_id' t).fun_sub hsq).fun_add hcu
    convert h2.fun_sub h1 using 1
    field_simp [hpos.ne']
    ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hg_deriv t (interior_subset ht)).deriv]
        have hpos : (0 : ℝ) < 1 + t := by linarith [Set.mem_Ici.1 (interior_subset ht)]
        have ht0 : 0 ≤ t := Set.mem_Ici.1 (interior_subset ht)
        exact div_nonneg (pow_nonneg ht0 3) hpos.le)
  have h0x := hmono Set.self_mem_Ici hx hx
  simp only [g, add_zero, Real.log_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0x
  linarith

private theorem log_three_bounds :
    (10983 / 10000 : ℝ) < Real.log 3 ∧ Real.log 3 < 109865 / 100000 := by
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h98_lo := log_one_add_ge_sub_sq (x := (1 / 8 : ℝ)) (by norm_num)
  have h98_hi := log_one_add_le_add_cube (x := (1 / 8 : ℝ)) (by norm_num)
  have hrel : 2 * Real.log 3 = 3 * Real.log 2 + Real.log (1 + (1 / 8 : ℝ)) := by
    have h1 : (3 : ℝ) ^ (2 : ℕ) = (2 : ℝ) ^ (3 : ℕ) * (1 + (1 / 8 : ℝ)) := by norm_num
    have h2 := congrArg Real.log h1
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    push_cast at h2
    exact h2
  constructor <;> linarith

private theorem log_eleven_bounds :
    (23978 / 10000 : ℝ) < Real.log 11 ∧ Real.log 11 < 23983 / 10000 := by
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have ⟨h3lo, h3hi⟩ := log_three_bounds
  have h33_lo := log_one_add_ge_sub_sq (x := (1 / 32 : ℝ)) (by norm_num)
  have h33_hi := log_one_add_le_add_cube (x := (1 / 32 : ℝ)) (by norm_num)
  have hrel : Real.log 11 + Real.log 3 = 5 * Real.log 2 + Real.log (1 + (1 / 32 : ℝ)) := by
    have h1 : (11 : ℝ) * 3 = (2 : ℝ) ^ (5 : ℕ) * (1 + (1 / 32 : ℝ)) := by norm_num
    have h2 := congrArg Real.log h1
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at h2
    push_cast at h2
    exact h2
  constructor <;> linarith

private theorem log_twelve_bounds :
    (24845 / 10000 : ℝ) < Real.log 12 ∧ Real.log 12 < 24851 / 10000 := by
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have ⟨h3lo, h3hi⟩ := log_three_bounds
  have hrel : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    have h1 : (12 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * 3 := by norm_num
    have h2 := congrArg Real.log h1
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h2
    push_cast at h2
    exact h2
  constructor <;> linarith

private theorem log_thirtySix_bounds :
    (7 / 2 : ℝ) < Real.log 36 ∧ Real.log 36 < 4 := by
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have ⟨h3lo, h3hi⟩ := log_three_bounds
  have hrel : Real.log 36 = 2 * Real.log 2 + 2 * Real.log 3 := by
    have h1 : (36 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (3 : ℝ) ^ (2 : ℕ) := by norm_num
    have h2 := congrArg Real.log h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h2
    push_cast at h2
    exact h2
  constructor <;> linarith

private theorem lt_rpow_div_of_pow_lt {a m : ℝ} {k n : ℕ} (hm : 0 ≤ m)
    (hn : 0 < n) (h : a ^ n < m ^ k) : a < m ^ ((k : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : a ^ n < (m ^ ((k : ℝ) / (n : ℝ))) ^ n := by
    rw [← Real.rpow_natCast (m ^ _), ← Real.rpow_mul hm, div_mul_cancel₀ _ hn_pos.ne',
      Real.rpow_natCast]
    exact h
  exact lt_of_pow_lt_pow_left₀ n (Real.rpow_nonneg hm _) h1

private theorem rpow_div_lt_of_lt_pow {b m : ℝ} {k n : ℕ} (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hn : 0 < n) (h : m ^ k < b ^ n) : m ^ ((k : ℝ) / (n : ℝ)) < b := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : (m ^ ((k : ℝ) / (n : ℝ))) ^ n < b ^ n := by
    rw [← Real.rpow_natCast (m ^ _), ← Real.rpow_mul hm, div_mul_cancel₀ _ hn_pos.ne',
      Real.rpow_natCast]
    exact h
  exact lt_of_pow_lt_pow_left₀ n hb h1

private theorem rieszReflection_interpol_of_ge_two (d : ℕ) (hd : 2 ≤ d)
    {A p₁ M₁ : ℝ} (hp₁ : 2 < p₁)
    (hupper : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞),
      p₁ ≤ p.toReal →
      ‖MeasureTheory.rieszReflectionLp d hd p hp hp_top‖ ≤ A * (p.toReal - 2) + 1)
    (hM₁_bound : ∀ [Fact (1 ≤ ENNReal.ofReal p₁)] (hp₁_gt : 1 < ENNReal.ofReal p₁),
      ‖MeasureTheory.rieszReflectionComplexLp d hd (ENNReal.ofReal p₁) hp₁_gt
        ENNReal.ofReal_ne_top‖ ≤ M₁)
    (hgap : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (p₁ - (p₁ - 2) * θ) * M₁ ^ θ ≤ p₁ + (2 * A - 1) * (p₁ - 2) * θ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) (hp2 : 2 ≤ p) :
    ‖MeasureTheory.rieszReflectionLp d hd p hp hp_top‖ ≤
      A * (MeasureTheory.conjugateMax p.toReal - 2) + 1 := by
  have hp_ge2 : (2 : ℝ) ≤ p.toReal := by
    have := ENNReal.toReal_mono hp_top hp2
    simpa using this
  rw [MeasureTheory.conjugateMax_of_ge_two hp_ge2]
  by_cases hp_eq2 : p = 2
  · subst hp_eq2
    rw [MeasureTheory.opNorm_rieszReflectionLp_two]
    norm_num
  · have hp_gt2 : (2 : ℝ) < p.toReal := by
      refine lt_of_le_of_ne hp_ge2 fun h ↦ hp_eq2 ?_
      have h2 : ENNReal.ofReal p.toReal = ENNReal.ofReal 2 := by rw [← h]
      rw [ENNReal.ofReal_toReal hp_top] at h2
      simpa using h2
    by_cases hp_ge : p₁ ≤ p.toReal
    · exact hupper p hp hp_top hp_ge
    · push Not at hp_ge
      set θ : ℝ := p₁ * (p.toReal - 2) / ((p₁ - 2) * p.toReal)
      have hden_pos : 0 < (p₁ - 2) * p.toReal := mul_pos (by linarith) (by linarith)
      have hθ_pos : 0 < θ := div_pos (mul_pos (by linarith) (by linarith)) hden_pos
      have hθ_lt1 : θ < 1 := by
        rw [div_lt_one hden_pos]
        nlinarith
      have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ_pos, hθ_lt1⟩
      have hp₁_gt1 : (1 : ℝ≥0∞) < ENNReal.ofReal p₁ := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      have : Fact (1 ≤ ENNReal.ofReal p₁) := ⟨hp₁_gt1.le⟩
      have hp_interp : p⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ +
          ENNReal.ofReal θ * (ENNReal.ofReal p₁)⁻¹ := by
        have hreal : p.toReal⁻¹ = (1 - θ) * (2 : ℝ)⁻¹ + θ * p₁⁻¹ := by
          simp only [θ]
          field_simp [show p.toReal ≠ 0 by linarith, show p₁ ≠ 0 by linarith,
            show p₁ - 2 ≠ 0 by linarith]
          ring
        have h1 : p⁻¹ = ENNReal.ofReal p.toReal⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_toReal hp_top]
        rw [h1, hreal, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul hθ_pos.le,
          ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_inv_of_pos (by linarith),
          ENNReal.ofReal_ofNat]
      have hrt := MeasureTheory.opNorm_rieszReflectionComplexLp_le_rpow_mul_rpow d hd
        (p₀ := 2) (p₁ := ENNReal.ofReal p₁) (p := p)
        (by norm_num) ENNReal.ofNat_ne_top hp₁_gt1 ENNReal.ofReal_ne_top hp hp_top hθ_mem hp_interp
      rw [MeasureTheory.opNorm_rieszReflectionComplexLp_two, Real.one_rpow, one_mul] at hrt
      have hnorm_le : ‖MeasureTheory.rieszReflectionLp d hd p hp hp_top‖ ≤ M₁ ^ θ :=
        (MeasureTheory.opNorm_rieszReflectionLp_le_complex d hd p hp hp_top).trans
          (hrt.trans (Real.rpow_le_rpow (norm_nonneg _) (hM₁_bound hp₁_gt1) hθ_pos.le))
      have hlin : p₁ - (p₁ - 2) * θ > 0 := by
        have hcalc : p₁ - (p₁ - 2) * θ = 2 * p₁ / p.toReal := by
          simp only [θ]
          field_simp [show p.toReal ≠ 0 by linarith, show p₁ - 2 ≠ 0 by linarith]
          ring
        rw [hcalc]
        positivity
      have hgapθ := hgap θ ⟨hθ_pos.le, hθ_lt1.le⟩
      have hrhs : (p₁ + (2 * A - 1) * (p₁ - 2) * θ) / (p₁ - (p₁ - 2) * θ) =
          A * (p.toReal - 2) + 1 := by
        have hcalc1 : p₁ - (p₁ - 2) * θ = 2 * p₁ / p.toReal := by
          simp only [θ]
          field_simp [show p.toReal ≠ 0 by linarith, show p₁ - 2 ≠ 0 by linarith]
          ring
        have hcalc2 : (p₁ - 2) * θ = p₁ * (p.toReal - 2) / p.toReal := by
          simp only [θ]
          field_simp [show p.toReal ≠ 0 by linarith, show p₁ - 2 ≠ 0 by linarith]
        rw [hcalc1, mul_assoc, hcalc2]
        field_simp [show p.toReal ≠ 0 by linarith, show p₁ ≠ 0 by linarith]
        ring
      have hM_le : M₁ ^ θ ≤ A * (p.toReal - 2) + 1 := by
        rw [← hrhs, le_div_iff₀ hlin, mul_comm]
        exact hgapθ
      exact hnorm_le.trans hM_le

private theorem rieszReflection_interpol_all (d : ℕ) (hd : 2 ≤ d)
    {A p₁ M₁ : ℝ} (hp₁ : 2 < p₁)
    (hupper : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞),
      p₁ ≤ p.toReal →
      ‖MeasureTheory.rieszReflectionLp d hd p hp hp_top‖ ≤ A * (p.toReal - 2) + 1)
    (hM₁_bound : ∀ [Fact (1 ≤ ENNReal.ofReal p₁)] (hp₁_gt : 1 < ENNReal.ofReal p₁),
      ‖MeasureTheory.rieszReflectionComplexLp d hd (ENNReal.ofReal p₁) hp₁_gt
        ENNReal.ofReal_ne_top‖ ≤ M₁)
    (hgap : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (p₁ - (p₁ - 2) * θ) * M₁ ^ θ ≤ p₁ + (2 * A - 1) * (p₁ - 2) * θ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    ‖MeasureTheory.rieszReflectionLp d hd p hp hp_top‖ ≤
      A * (MeasureTheory.conjugateMax p.toReal - 2) + 1 := by
  by_cases hp2 : 2 ≤ p
  · exact rieszReflection_interpol_of_ge_two d hd hp₁ hupper hM₁_bound hgap p hp hp_top hp2
  · push Not at hp2
    set q : ℝ≥0∞ := p.conjExponent
    have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp.le
    have hq_gt1 : 1 < q := hpq.lt_top_iff_one_lt.1 hp_top.lt_top
    have hq_top : q ≠ ∞ := fun hqinf ↦ hp.ne' (hpq.symm.eq_top_iff_eq_one.1 hqinf)
    have : Fact (1 ≤ q) := ⟨hq_gt1.le⟩
    have hq2 : 2 ≤ q := by
      by_contra hlt
      push Not at hlt
      have h1 : (2 : ℝ≥0∞)⁻¹ < p⁻¹ := ENNReal.inv_lt_inv.2 hp2
      have h2 : (2 : ℝ≥0∞)⁻¹ < q⁻¹ := ENNReal.inv_lt_inv.2 hlt
      have hsum : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ < p⁻¹ + q⁻¹ := ENNReal.add_lt_add h1 h2
      rw [hpq.inv_add_inv_eq_one, ENNReal.inv_two_add_inv_two] at hsum
      exact lt_irrefl _ hsum
    rw [MeasureTheory.opNorm_rieszReflectionLp_eq_conj d hd hp hp_top hq_gt1 hq_top,
      MeasureTheory.conjugateMax_eq_conj (p := p) (q := q) hp hp_top]
    exact rieszReflection_interpol_of_ge_two d hd hp₁ hupper hM₁_bound hgap q hq_gt1 hq_top hq2

/-! ### Part 1: Calculus proof of Lemma 1 -/

/-- The interpolation gap function $G(\theta) = 3 + \frac{42}{5}\theta - (3 - 2\theta) 11^\theta$
from the proof of Lemma 1 in `arXiv:2608.07030`. -/
def lemma1Gap (θ : ℝ) : ℝ :=
  3 + (42 / 5 : ℝ) * θ - (3 - 2 * θ) * (11 : ℝ) ^ θ

/-- Definitional expansion of `lemma1Gap`. -/
theorem lemma1Gap_def (θ : ℝ) :
    lemma1Gap θ = 3 + (42 / 5 : ℝ) * θ - (3 - 2 * θ) * (11 : ℝ) ^ θ := by
  rfl

/-- `lemma1Gap` vanishes at $\theta = 0$. -/
theorem lemma1Gap_zero : lemma1Gap 0 = 0 := by
  rw [lemma1Gap_def]
  norm_num

/-- First derivative $G'(\theta) = \frac{42}{5} + 11^\theta (2 - (3 - 2\theta) \log 11)$ of
`lemma1Gap`. -/
theorem hasDerivAt_lemma1Gap (θ : ℝ) :
    HasDerivAt lemma1Gap ((42 / 5 : ℝ) + (11 : ℝ) ^ θ * (2 - (3 - 2 * θ) * Real.log 11)) θ :=
  hasDerivAt_gap (42 / 5) 2 3 11 (by norm_num) θ

/-- Second derivative $G''(\theta) = 11^\theta \log 11 (4 - (3 - 2\theta) \log 11)$ of
`lemma1Gap`. -/
theorem hasDerivAt_lemma1GapDeriv (θ : ℝ) :
    HasDerivAt (fun t ↦ (42 / 5 : ℝ) + (11 : ℝ) ^ t * (2 - (3 - 2 * t) * Real.log 11))
      ((11 : ℝ) ^ θ * Real.log 11 * (4 - (3 - 2 * θ) * Real.log 11)) θ := by
  convert hasDerivAt_gapDeriv (42 / 5) 2 3 11 (by norm_num) θ using 1
  ring

/-- The unique inflection point $\theta_0 = \frac{3}{2} - \frac{2}{\log 11} \approx 0.666$ of
`lemma1Gap`. -/
def lemma1Inflection : ℝ :=
  3 / 2 - 2 / Real.log 11

/-- Definitional expansion of `lemma1Inflection`. -/
theorem lemma1Inflection_def : lemma1Inflection = 3 / 2 - 2 / Real.log 11 := by
  rfl

/-- The inflection point $\theta_0$ lies in $(0, 43/50)$ (and hence in $(0, 1)$). -/
theorem lemma1Inflection_mem : lemma1Inflection ∈ Set.Ioo (0 : ℝ) (43 / 50) := by
  rw [lemma1Inflection_def]
  have ⟨hlo, hhi⟩ := log_eleven_bounds
  have hlog_pos : 0 < Real.log 11 := by linarith only [hlo]
  constructor
  · have : 2 / Real.log 11 < 3 / 2 := by
      rw [div_lt_iff₀ hlog_pos]
      linarith only [hlo]
    linarith
  · have : 16 / 25 < 2 / Real.log 11 := by
      rw [lt_div_iff₀ hlog_pos]
      linarith only [hhi]
    linarith

/-- The inflection point $\theta_0$ lies in $(0, 1)$. -/
theorem lemma1Inflection_mem_Ioo : lemma1Inflection ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨lemma1Inflection_mem.1, lemma1Inflection_mem.2.trans (by norm_num)⟩

/-- `lemma1Gap` is concave on $[0, \theta_0]$. -/
theorem concaveOn_lemma1Gap : ConcaveOn ℝ (Set.Icc 0 lemma1Inflection) lemma1Gap :=
  concaveOn_gap (42 / 5) 2 3 11 (by norm_num) (by norm_num)

/-- `lemma1Gap` is convex on $[\theta_0, 1]$. -/
theorem convexOn_lemma1Gap : ConvexOn ℝ (Set.Icc lemma1Inflection 1) lemma1Gap :=
  convexOn_gap (42 / 5) 2 3 11 (by norm_num) (by norm_num)

/-- At the inflection point $\theta_0$, $G(\theta_0) > 0$. -/
theorem lemma1Gap_inflection_pos : 0 < lemma1Gap lemma1Inflection := by
  rw [lemma1Gap_def, lemma1Inflection_def]
  have ⟨hlo, hhi⟩ := log_eleven_bounds
  have hlog_pos : 0 < Real.log 11 := by linarith only [hlo]
  have hθ_lo : (33 / 50 : ℝ) < 3 / 2 - 2 / Real.log 11 := by
    have : 2 / Real.log 11 < 21 / 25 := by
      rw [div_lt_iff₀ hlog_pos]
      linarith only [hlo]
    linarith
  have hθ_hi : 3 / 2 - 2 / Real.log 11 < (2 / 3 : ℝ) := by
    have : 5 / 6 < 2 / Real.log 11 := by
      rw [lt_div_iff₀ hlog_pos]
      linarith only [hhi]
    linarith
  have h11_23 : (11 : ℝ) ^ ((2 : ℝ) / (3 : ℝ)) < 5 :=
    rpow_div_lt_of_lt_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11_θ : (11 : ℝ) ^ (3 / 2 - 2 / Real.log 11) < 5 :=
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hθ_hi).trans h11_23
  have h11_nonneg : 0 ≤ (11 : ℝ) ^ (3 / 2 - 2 / Real.log 11) := Real.rpow_nonneg (by norm_num) _
  nlinarith only [hθ_lo, hθ_hi, h11_θ, h11_nonneg]

private theorem eleven_rpow_43_50_bounds :
    (39 / 5 : ℝ) < (11 : ℝ) ^ (43 / 50 : ℝ) ∧ (11 : ℝ) ^ (43 / 50 : ℝ) < 79 / 10 := by
  constructor
  · exact lt_rpow_div_of_pow_lt (by norm_num) (by norm_num) (by norm_num)
  · exact rpow_div_lt_of_lt_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The tangent line to `lemma1Gap` at $\theta_1 = 43/50$ is strictly positive at $\theta_0$. -/
theorem lemma1Tangent_inflection_pos :
    0 < lemma1Gap (43 / 50) + deriv lemma1Gap (43 / 50) * (lemma1Inflection - 43 / 50) := by
  rw [lemma1Gap_def, (hasDerivAt_lemma1Gap (43 / 50)).deriv, lemma1Inflection_def]
  have ⟨hlo, hhi⟩ := log_eleven_bounds
  have ⟨hylo, hyhi⟩ := eleven_rpow_43_50_bounds
  have hlog_pos : 0 < Real.log 11 := by linarith only [hlo]
  have hθ_lo : (33 / 50 : ℝ) < 3 / 2 - 2 / Real.log 11 := by
    have : 2 / Real.log 11 < 21 / 25 := by
      rw [div_lt_iff₀ hlog_pos]
      linarith only [hlo]
    linarith
  have hθ_hi : 3 / 2 - 2 / Real.log 11 < (2 / 3 : ℝ) := by
    have : 5 / 6 < 2 / Real.log 11 := by
      rw [lt_div_iff₀ hlog_pos]
      linarith only [hhi]
    linarith
  set y := (11 : ℝ) ^ (43 / 50 : ℝ)
  set l := Real.log 11
  have hG : (11 / 100 : ℝ) < 3 + (42 / 5 : ℝ) * (43 / 50) - (3 - 2 * (43 / 50)) * y := by
    linarith only [hyhi]
  have hGp_hi : (42 / 5 : ℝ) + y * (2 - (3 - 2 * (43 / 50)) * l) < 1 / 10 := by
    have hneg : 2 - (3 - 2 * (43 / 50)) * l < -1069 / 1000 := by linarith only [hlo]
    nlinarith only [hylo, hneg]
  nlinarith only [hG, hGp_hi, hθ_lo, hθ_hi]

/-- The tangent line to `lemma1Gap` at $\theta_1 = 43/50$ is strictly positive at $\theta = 1$. -/
theorem lemma1Tangent_one_pos :
    0 < lemma1Gap (43 / 50) + deriv lemma1Gap (43 / 50) * (1 - 43 / 50) := by
  rw [lemma1Gap_def, (hasDerivAt_lemma1Gap (43 / 50)).deriv]
  have ⟨_, hhi⟩ := log_eleven_bounds
  have ⟨hylo, hyhi⟩ := eleven_rpow_43_50_bounds
  set y := (11 : ℝ) ^ (43 / 50 : ℝ)
  set l := Real.log 11
  have hG : (11 / 100 : ℝ) < 3 + (42 / 5 : ℝ) * (43 / 50) - (3 - 2 * (43 / 50)) * y := by
    linarith only [hyhi]
  have hGp_lo : -(1 / 5 : ℝ) < (42 / 5 : ℝ) + y * (2 - (3 - 2 * (43 / 50)) * l) := by
    have hbd : -107 / 100 < 2 - (3 - 2 * (43 / 50)) * l := by linarith only [hhi]
    nlinarith only [hylo, hyhi, hbd]
  linarith only [hG, hGp_lo]

/-- Nonnegativity of the Lemma 1 interpolation gap function $G(\theta) \ge 0$ on $[0, 1]$, proved
via concavity on $[0, \theta_0]$ and the tangent line at $\theta_1 = 43/50$ on $[\theta_0, 1]$. -/
theorem lemma1Gap_nonneg {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ lemma1Gap θ := by
  by_cases hle : θ ≤ lemma1Inflection
  · exact nonneg_of_concaveOn_Icc concaveOn_lemma1Gap lemma1Inflection_mem.1
      (by rw [lemma1Gap_zero]) lemma1Gap_inflection_pos.le ⟨hθ.1, hle⟩
  · push Not at hle
    have hθ_mem : θ ∈ Set.Icc lemma1Inflection 1 := ⟨hle.le, hθ.2⟩
    have h43_mem : (43 / 50 : ℝ) ∈ Set.Icc lemma1Inflection 1 :=
      ⟨lemma1Inflection_mem.2.le, by norm_num⟩
    have htan := tangent_le_of_convexOn_Icc convexOn_lemma1Gap
      (fun t _ ↦ (hasDerivAt_lemma1Gap t).differentiableAt) h43_mem hθ_mem
    have hlin : 0 ≤ (lemma1Gap (43 / 50) - deriv lemma1Gap (43 / 50) * (43 / 50)) +
        deriv lemma1Gap (43 / 50) * θ :=
      linear_nonneg_on_Icc
        (by linarith [lemma1Tangent_inflection_pos])
        (by linarith [lemma1Tangent_one_pos])
        hθ_mem
    linarith

/-- **Lemma 1** (`\label{InterpolLemma}` in `arXiv:2608.07030`): Assuming the triangle-inequality
bound $\|\mathbf{T}_{\mathbb{C}}\|_{p,p} \le 2 p^* - 1$ for all $1 < p < \infty$, the real Riesz
reflection operator satisfies $\|\mathbf{T}\|_{p,p} \le \frac{13}{5}(p^* - 2) + 1$ for every
$1 < p < \infty$. -/
theorem rieszReflection_interpol_26_of_complex_bound (d : ℕ) (hd : 2 ≤ d)
    (hbound : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞),
      ‖MeasureTheory.rieszReflectionComplexLp d hd p hp hp_top‖ ≤
        2 * MeasureTheory.conjugateMax p.toReal - 1)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    ‖MeasureTheory.rieszReflectionLp d hd p hp hp_top‖ ≤
      (13 / 5 : ℝ) * (MeasureTheory.conjugateMax p.toReal - 2) + 1 := by
  refine rieszReflection_interpol_all d hd (A := 13 / 5) (p₁ := 6) (M₁ := 11)
    (by norm_num) ?_ ?_ ?_ p hp hp_top
  · intro r _ hr hr_top hr6
    have hr2 : 2 ≤ r.toReal := by linarith
    have h1 := (MeasureTheory.opNorm_rieszReflectionLp_le_complex d hd r hr hr_top).trans
      (hbound r hr hr_top)
    rw [MeasureTheory.conjugateMax_of_ge_two hr2] at h1
    linarith
  · intro _ h6_gt
    have h6 := hbound (ENNReal.ofReal 6) h6_gt ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by norm_num), MeasureTheory.conjugateMax_of_ge_two (by norm_num)]
      at h6
    linarith
  · intro θ hθ
    have hg := lemma1Gap_nonneg hθ
    rw [lemma1Gap_def] at hg
    linarith

/-! ### Part 2: Remark 1 (Iwaniec--Sbordone interpolation gap and counterexample to $7p - 13$) -/

/-- **Remark 1 interpolation gap inequality** (`MeyersImprove.tex`, lines 79--83): the
nonnegativity of the $L^2$--$L^7$ Riesz--Thorin gap function
$H(\theta) = 7 + 65\theta - (7 - 5\theta) 36^\theta \ge 0$ on $[0, 1]$ underlying the constant
$7$ in the Iwaniec--Sbordone linear interpolation bound. -/
theorem remark1_gap_nonneg {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ 7 + 65 * θ - (7 - 5 * θ) * (36 : ℝ) ^ θ := by
  let H : ℝ → ℝ := fun t ↦ 7 + 65 * t - (7 - 5 * t) * (36 : ℝ) ^ t
  let θ₀ : ℝ := 7 / 5 - 2 / Real.log 36
  have ⟨hlo, hhi⟩ := log_thirtySix_bounds
  have hlog_pos : 0 < Real.log 36 := by linarith only [hlo]
  have hθ₀_pos : 0 < θ₀ := by
    have : 2 / Real.log 36 < 7 / 5 := by
      rw [div_lt_iff₀ hlog_pos]
      linarith only [hlo]
    dsimp only [θ₀]
    linarith
  have hθ₀_lt1 : θ₀ < 1 := by
    have : 2 / 5 < 2 / Real.log 36 := by
      rw [lt_div_iff₀ hlog_pos]
      linarith only [hhi]
    dsimp only [θ₀]
    linarith
  have hH0 : H 0 = 0 := by simp [H]
  have hH1 : H 1 = 0 := by norm_num [H]
  have hconv : ConvexOn ℝ (Set.Icc θ₀ 1) H :=
    convexOn_gap 65 5 7 36 (by norm_num) (by norm_num)
  have hconc : ConcaveOn ℝ (Set.Icc 0 θ₀) H :=
    concaveOn_gap 65 5 7 36 (by norm_num) (by norm_num)
  have hH'_mono : MonotoneOn (deriv H) (Set.Icc θ₀ 1) :=
    hconv.monotoneOn_deriv fun t _ ↦ (hasDerivAt_gap 65 5 7 36 (by norm_num) t).differentiableAt
  have hH'1 : deriv H 1 ≤ 0 := by
    rw [(hasDerivAt_gap 65 5 7 36 (by norm_num) 1).deriv]
    norm_num
    linarith only [hlo]
  have hH_anti : AntitoneOn H (Set.Icc θ₀ 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc θ₀ 1)
      (fun t _ ↦ (hasDerivAt_gap 65 5 7 36 (by norm_num) t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_gap 65 5 7 36 (by norm_num) t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hH'_mono (interior_subset ht) (Set.right_mem_Icc.2 hθ₀_lt1.le)
        (interior_subset ht).2).trans hH'1)
  have hHθ₀ : 0 ≤ H θ₀ := by
    rw [← hH1]
    exact hH_anti (Set.left_mem_Icc.2 hθ₀_lt1.le) (Set.right_mem_Icc.2 hθ₀_lt1.le) hθ₀_lt1.le
  change 0 ≤ H θ
  by_cases hle : θ ≤ θ₀
  · exact nonneg_of_concaveOn_Icc hconc hθ₀_pos (by rw [hH0]) hHθ₀ ⟨hθ.1, hle⟩
  · push Not at hle
    rw [← hH1]
    exact hH_anti ⟨hle.le, hθ.2⟩ (Set.right_mem_Icc.2 hθ₀_lt1.le) hθ.2

/-- **Counterexample to the literal inequality in Remark 1** (`MeyersImprove.tex`, line 81,
`arXiv:2608.07030`): the literal formula $\|\mathbf{T}\|_{p,p} \le 7p - 13$ fails for
$1 < p < 2$, witnessed at $p = 3/2$ where $7(3/2) - 13 = -5/2 < 0 \le \|\mathbf{T}\|_{3/2,3/2}$.
The intended duality-symmetric estimate uses $p^* = \max(p, p/(p - 1))$ (or restricts to
$p \ge 2$). -/
theorem remark1_literal_bound_false (d : ℕ) (hd : 2 ≤ d) :
    ¬ (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞),
      ‖MeasureTheory.rieszReflectionLp d hd p hp hp_top‖ ≤ 7 * p.toReal - 13) := by
  intro h
  let p : ℝ≥0∞ := ENNReal.ofReal (3 / 2 : ℝ)
  have hp : 1 < p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have h32 := h p hp ENNReal.ofReal_ne_top
  have hp_toReal : p.toReal = 3 / 2 := ENNReal.toReal_ofReal (by norm_num)
  rw [hp_toReal] at h32
  linarith [norm_nonneg (MeasureTheory.rieszReflectionLp d hd p hp ENNReal.ofReal_ne_top)]

/-! ### Part 3: Remark 2 (Refined interpolation constant $2.55 = 51/20$) -/

private theorem twelve_rpow_5_6_bounds :
    (793 / 100 : ℝ) < (12 : ℝ) ^ (5 / 6 : ℝ) ∧ (12 : ℝ) ^ (5 / 6 : ℝ) < 397 / 50 := by
  constructor
  · exact lt_rpow_div_of_pow_lt (by norm_num) (by norm_num) (by norm_num)
  · exact rpow_div_lt_of_lt_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem remark2Gap_nonneg {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ 13 + (369 / 10 : ℝ) * θ - (13 - 9 * θ) * (12 : ℝ) ^ θ := by
  let G₂ : ℝ → ℝ := fun t ↦ 13 + (369 / 10 : ℝ) * t - (13 - 9 * t) * (12 : ℝ) ^ t
  let θ₀ : ℝ := 13 / 9 - 2 / Real.log 12
  have ⟨hlo, hhi⟩ := log_twelve_bounds
  have hlog_pos : 0 < Real.log 12 := by linarith only [hlo]
  have hθ₀_lo : (637 / 1000 : ℝ) < θ₀ := by
    have : 2 / Real.log 12 < 13 / 9 - 637 / 1000 := by
      rw [div_lt_iff₀ hlog_pos]
      linarith only [hlo]
    dsimp only [θ₀]
    linarith
  have hθ₀_hi : θ₀ < (9 / 14 : ℝ) := by
    have : 13 / 9 - 9 / 14 < 2 / Real.log 12 := by
      rw [lt_div_iff₀ hlog_pos]
      linarith only [hhi]
    dsimp only [θ₀]
    linarith
  have hθ₀_pos : 0 < θ₀ := by linarith only [hθ₀_lo]
  have hθ₀_lt56 : θ₀ < 5 / 6 := by linarith only [hθ₀_hi]
  have hG₂0 : G₂ 0 = 0 := by norm_num [G₂]
  have hG₂θ₀ : 0 < G₂ θ₀ := by
    have h12_914 : (12 : ℝ) ^ ((9 : ℝ) / (14 : ℝ)) < 5 :=
      rpow_div_lt_of_lt_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h12_θ : (12 : ℝ) ^ θ₀ < 5 :=
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hθ₀_hi).trans h12_914
    have hpow_nn : 0 ≤ (12 : ℝ) ^ θ₀ := Real.rpow_nonneg (by norm_num) _
    change 0 < 13 + (369 / 10 : ℝ) * θ₀ - (13 - 9 * θ₀) * (12 : ℝ) ^ θ₀
    nlinarith only [hθ₀_lo, hθ₀_hi, h12_θ, hpow_nn]
  change 0 ≤ G₂ θ
  by_cases hle : θ ≤ θ₀
  · exact nonneg_of_concaveOn_Icc (concaveOn_gap (369 / 10) 9 13 12 (by norm_num) (by norm_num))
      hθ₀_pos (by rw [hG₂0]) hG₂θ₀.le ⟨hθ.1, hle⟩
  · push Not at hle
    have hθ_mem : θ ∈ Set.Icc θ₀ 1 := ⟨hle.le, hθ.2⟩
    have h56_mem : (5 / 6 : ℝ) ∈ Set.Icc θ₀ 1 := ⟨hθ₀_lt56.le, by norm_num⟩
    have htan : G₂ (5 / 6) + deriv G₂ (5 / 6) * (θ - 5 / 6) ≤ G₂ θ :=
      tangent_le_of_convexOn_Icc
        (convexOn_gap (369 / 10) 9 13 12 (by norm_num) (by norm_num))
        (fun t _ ↦ (hasDerivAt_gap (369 / 10) 9 13 12 (by norm_num) t).differentiableAt)
        h56_mem hθ_mem
    have ⟨hzlo, hzhi⟩ := twelve_rpow_5_6_bounds
    set z := (12 : ℝ) ^ (5 / 6 : ℝ)
    set l := Real.log 12
    have hG56 : (8 / 100 : ℝ) < G₂ (5 / 6) := by
      change (8 / 100 : ℝ) < 13 + (369 / 10 : ℝ) * (5 / 6) - (13 - 9 * (5 / 6)) * z
      linarith only [hzhi]
    have hGp56_eq : deriv G₂ (5 / 6) = (369 / 10 : ℝ) + z * (9 - (13 - 9 * (5 / 6)) * l) :=
      (hasDerivAt_gap (369 / 10) 9 13 12 (by norm_num) (5 / 6)).deriv
    have hGp56_lo : -(1 / 5 : ℝ) < deriv G₂ (5 / 6) := by
      rw [hGp56_eq]
      have hbd : -46681 / 10000 < 9 - (13 - 9 * (5 / 6)) * l := by linarith only [hhi]
      nlinarith only [hzlo, hzhi, hbd]
    have hGp56_hi : deriv G₂ (5 / 6) < -(8 / 100 : ℝ) := by
      rw [hGp56_eq]
      have hbd : 9 - (13 - 9 * (5 / 6)) * l < -4664 / 1000 := by linarith only [hlo]
      nlinarith only [hzlo, hbd]
    have htan_θ₀ : 0 ≤ G₂ (5 / 6) + deriv G₂ (5 / 6) * (θ₀ - 5 / 6) := by
      nlinarith only [hG56, hGp56_hi, hθ₀_lt56]
    have htan_1 : 0 ≤ G₂ (5 / 6) + deriv G₂ (5 / 6) * (1 - 5 / 6) := by
      linarith only [hG56, hGp56_lo]
    have hlin : 0 ≤ (G₂ (5 / 6) - deriv G₂ (5 / 6) * (5 / 6)) + deriv G₂ (5 / 6) * θ :=
      linear_nonneg_on_Icc (by linarith only [htan_θ₀]) (by linarith only [htan_1]) hθ_mem
    linarith only [htan, hlin]

/-- **Remark 2** (`arXiv:2608.07030`, lines 155--157): Refining the upper interpolation endpoint
from $p_1 = 6$ to $p_1 = 13/2$ improves the constant $2.6 = \frac{13}{5}$ in Lemma 1 to
$2.55 = \frac{51}{20}$: $\|\mathbf{T}\|_{p,p} \le \frac{51}{20}(p^* - 2) + 1$ for every
$1 < p < \infty$. -/
theorem remark2_rieszReflection_interpol_255_of_complex_bound (d : ℕ) (hd : 2 ≤ d)
    (hbound : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞),
      ‖MeasureTheory.rieszReflectionComplexLp d hd p hp hp_top‖ ≤
        2 * MeasureTheory.conjugateMax p.toReal - 1)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    ‖MeasureTheory.rieszReflectionLp d hd p hp hp_top‖ ≤
      (51 / 20 : ℝ) * (MeasureTheory.conjugateMax p.toReal - 2) + 1 := by
  refine rieszReflection_interpol_all d hd (A := 51 / 20) (p₁ := 13 / 2) (M₁ := 12)
    (by norm_num) ?_ ?_ ?_ p hp hp_top
  · intro r _ hr hr_top hr13
    have hr2 : 2 ≤ r.toReal := by linarith
    have h1 := (MeasureTheory.opNorm_rieszReflectionLp_le_complex d hd r hr hr_top).trans
      (hbound r hr hr_top)
    rw [MeasureTheory.conjugateMax_of_ge_two hr2] at h1
    linarith
  · intro _ h13_gt
    have h13 := hbound (ENNReal.ofReal (13 / 2)) h13_gt ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by norm_num), MeasureTheory.conjugateMax_of_ge_two (by norm_num)]
      at h13
    linarith
  · intro θ hθ
    have hg := remark2Gap_nonneg hθ
    linarith

end Papers.arxiv_2608_07030

end
