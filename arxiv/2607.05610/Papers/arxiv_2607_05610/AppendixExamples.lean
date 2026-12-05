/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Edoardo Proietti Lippi,
   Caterina Sportelli, Enrico Valdinoci, "A free boundary analysis of tumor invasion driven by
   angiogenesis", arXiv:2607.05610, https://arxiv.org/abs/2607.05610, DOI:
   https://doi.org/10.1016/j.nonrwa.2026.104782. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05610.Invasion
public import Papers.arxiv_2607_05610.ExponentialGrowth
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Admissible Initial Cell Distributions (Appendix A)

Explicit constructions of smooth initial radial cell density distributions satisfying all
hypotheses for unbounded exponential tumor expansion in Appendix A.

## Main declarations

* `Papers.arxiv_2607_05610.chebyshev_integral_le`: one-dimensional Chebyshev integral inequality
  `(\int_a^b f) (\int_a^b g) \le (b - a) \int_a^b f g` for continuous monotone functions on
  `[a, b]`.
* `Papers.arxiv_2607_05610.linearInitialDensity`,
  `Papers.arxiv_2607_05610.example_A_1`,
  `Papers.arxiv_2607_05610.theorem_1_5_linearInitialDensity`: affine initial cell density
  interpolating `\underline u` and `\overline u` across `[\varepsilon, s_0]` and satisfying the
  survival lower bound, positive weighted second moment, and concave exponential upper bound.
* `Papers.arxiv_2607_05610.dippedLayerWidth`,
  `Papers.arxiv_2607_05610.example_A_2`,
  `Papers.arxiv_2607_05610.dippedInitialDensity`,
  `Papers.arxiv_2607_05610.example_A_2_smooth_witness`,
  `Papers.arxiv_2607_05610.theorem_1_5_dippedInitialDensity`: smooth initial cell densities that
  dip strictly below `\underline u` near the necrotic core `(\varepsilon, \varepsilon + \alpha)`
  while preserving all exponential-expansion hypotheses, together with an explicit `C^\infty`
  witness built from `Real.smoothTransition`.

## Source correspondence

* **Section 1.3 (`JULY_31.tex`, `arXiv:2607.05610v2`)**: Theorem `\label{main2}` (Theorem 1.5).
* **Appendix A (`JULY_31.tex`, `arXiv:2607.05610v2`)**: Example `\label{Exc1}` (Example A.1) and
  Example A.2 (`\eqref{xfgyucvghjcvhj1}`, `\eqref{xfgyucvghjcvhj2}`, `\eqref{xfgyucvghjcvhj3}`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff

namespace Papers.arxiv_2607_05610

/-! ### Chebyshev integral inequality -/

/-- One-dimensional Chebyshev integral inequality: for continuous monotone functions `f` and `g` on
`[a, b]`, `(\int_a^b f) (\int_a^b g) \le (b - a) \int_a^b (f g)`. -/
theorem chebyshev_integral_le {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hf_mono : MonotoneOn f (Icc a b)) (hg_mono : MonotoneOn g (Icc a b)) :
    (∫ x in a..b, f x) * (∫ x in a..b, g x) ≤ (b - a) * ∫ x in a..b, f x * g x := by
  have hi_f : IntervalIntegrable f volume a b := (uIcc_of_le hab ▸ hf_cont).intervalIntegrable
  have hi_g : IntervalIntegrable g volume a b := (uIcc_of_le hab ▸ hg_cont).intervalIntegrable
  have hi_fg : IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
    (uIcc_of_le hab ▸ (hf_cont.mul hg_cont)).intervalIntegrable
  have hi_1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume a b :=
    continuous_const.intervalIntegrable a b
  set If := ∫ x in a..b, f x; set Ig := ∫ x in a..b, g x; set Ifg := ∫ x in a..b, f x * g x
  have hinner : ∀ y ∈ Icc a b, 0 ≤ Ifg - f y * Ig - g y * If + (b - a) * (f y * g y) := by
    intro y hy
    have hnn := intervalIntegral.integral_nonneg (μ := volume) hab
      (f := fun x ↦ (f x - f y) * (g x - g y)) fun x hx ↦ by
        rcases le_total x y with h | h <;>
          [nlinarith [hf_mono hx hy h, hg_mono hx hy h];
            nlinarith [hf_mono hy hx h, hg_mono hy hx h]]
    simp_rw [show ∀ x, (f x - f y) * (g x - g y) =
      (f x * g x - f y * g x) - g y * f x + (f y * g y) * 1 from fun x ↦ by ring] at hnn
    rw [intervalIntegral.integral_add ((hi_fg.sub (hi_g.const_mul _)).sub (hi_f.const_mul _))
        (hi_1.const_mul _),
      intervalIntegral.integral_sub (hi_fg.sub (hi_g.const_mul _)) (hi_f.const_mul _),
      intervalIntegral.integral_sub hi_fg (hi_g.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hnn
    dsimp only [If, Ig, Ifg] at hnn ⊢; linarith
  have houter := intervalIntegral.integral_nonneg (μ := volume) hab hinner
  simp_rw [show ∀ y, Ifg - f y * Ig - g y * If + (b - a) * (f y * g y) =
    (Ifg * 1 - Ig * f y) - If * g y + (b - a) * (f y * g y) from fun y ↦ by ring] at houter
  rw [intervalIntegral.integral_add (((hi_1.const_mul Ifg).sub (hi_f.const_mul Ig)).sub
      (hi_g.const_mul If)) (hi_fg.const_mul (b - a)),
    intervalIntegral.integral_sub ((hi_1.const_mul Ifg).sub (hi_f.const_mul Ig))
      (hi_g.const_mul If), intervalIntegral.integral_sub (hi_1.const_mul Ifg) (hi_f.const_mul Ig),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, smul_eq_mul] at houter
  dsimp only [If, Ig, Ifg] at houter ⊢; linarith

private theorem integral_affine (a b c₀ c₁ : ℝ) :
    (∫ r in a..b, (c₀ + c₁ * r)) = (c₀ + c₁ * ((a + b) / 2)) * (b - a) := by
  have h1 := intervalIntegral.integral_add (μ := volume) (f := fun _ : ℝ ↦ c₀)
    (g := fun r ↦ c₁ * r) (continuous_const.intervalIntegrable a b)
    ((continuous_const.mul continuous_id).intervalIntegrable a b)
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    show (∫ r in a..b, r) = ∫ r in a..b, r ^ 1 from by simp, integral_pow] at h1
  rw [h1]; ring

/-! ### Linear initial cell density -/

/-- Affine initial radial cell density interpolating `\underline u` at `r = \varepsilon` and
`\overline u` at `r = s_0`:
`u_0(r) = \underline u + ((\overline u - \underline u) / (s_0 - \varepsilon))(r - \varepsilon)`. -/
def linearInitialDensity (P : AngiogenesisParams) (s₀ r : ℝ) : ℝ :=
  P.uUnder + ((P.uOver - P.uUnder) / (s₀ - P.ε)) * (r - P.ε)

/-- Explicit formula for `linearInitialDensity`. -/
theorem linearInitialDensity_def (P : AngiogenesisParams) (s₀ : ℝ) :
    linearInitialDensity P s₀ =
      fun r ↦ P.uUnder + ((P.uOver - P.uUnder) / (s₀ - P.ε)) * (r - P.ε) := by
  unfold linearInitialDensity; rfl

/-- Pointwise evaluation of `linearInitialDensity`. -/
@[simp]
theorem linearInitialDensity_apply (P : AngiogenesisParams) (s₀ r : ℝ) :
    linearInitialDensity P s₀ r =
      P.uUnder + ((P.uOver - P.uUnder) / (s₀ - P.ε)) * (r - P.ε) := by
  unfold linearInitialDensity; rfl

private theorem linear_le_one_sub_exp_mul {t L : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t * (1 - Real.exp (-L)) ≤ 1 - Real.exp (-(t * L)) := by
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-L))
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg] at hconv; linarith

/-- In the survival parameter regime with `\varepsilon < s_0`, `linearInitialDensity P s₀` is
`C^\infty`, matches the boundary values `\underline u` and `\overline u`, satisfies the two-sided
initial bounds and strict survival threshold on `[\varepsilon, s_0]`, has strictly positive
weighted proliferation excess, and lies below the concave exponential upper barrier. -/
theorem example_A_1 {P : AngiogenesisParams} {s₀ : ℝ}
    (hsurv : P.HasSurvivalRegime) (hs₀ : P.ε < s₀) :
    ContDiff ℝ ∞ (linearInitialDensity P s₀) ∧
      (linearInitialDensity P s₀ P.ε = P.uUnder ∧ linearInitialDensity P s₀ s₀ = P.uOver) ∧
      P.HasInitialBounds s₀ (linearInitialDensity P s₀) ∧
      (∀ r ∈ Icc P.ε s₀, P.equilDensity < linearInitialDensity P s₀ r) ∧
      (0 < ∫ r in P.ε..s₀, (2 * linearInitialDensity P s₀ r - P.uOver - P.uTilde) * r ^ 2) ∧
      (∀ r ∈ Icc P.ε s₀,
        linearInitialDensity P s₀ r ≤
          P.uUnder +
            ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s₀ - P.ε)))) *
              (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε)))) := by
  have hgap : 0 < s₀ - P.ε := sub_pos.mpr hs₀
  have hslope : 0 < (P.uOver - P.uUnder) / (s₀ - P.ε) := div_pos hsurv.uOver_sub_uUnder_pos hgap
  have hcd : ContDiff ℝ ∞ (linearInitialDensity P s₀) := by
    rw [linearInitialDensity_def]
    exact contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hbc : linearInitialDensity P s₀ P.ε = P.uUnder ∧ linearInitialDensity P s₀ s₀ = P.uOver :=
    ⟨by simp, by rw [linearInitialDensity_apply, div_mul_cancel₀ _ hgap.ne', add_sub_cancel]⟩
  have hgt : ∀ r ∈ Icc P.ε s₀, P.equilDensity < linearInitialDensity P s₀ r := fun r hr ↦ by
    rw [linearInitialDensity_apply]
    linarith [hsurv.1, hsurv.2.1, mul_nonneg hslope.le (sub_nonneg.mpr hr.1)]
  have hbounds : P.HasInitialBounds s₀ (linearInitialDensity P s₀) := fun r hr ↦ by
    refine ⟨(hgt r hr).le, ?_⟩; rw [linearInitialDensity_apply]
    have hle := mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 P.ε) hslope.le
    rw [div_mul_cancel₀ _ hgap.ne'] at hle; linarith
  have hmom :
      0 < ∫ r in P.ε..s₀, (2 * linearInitialDensity P s₀ r - P.uOver - P.uTilde) * r ^ 2 := by
    have hint_u : (∫ r in P.ε..s₀, linearInitialDensity P s₀ r) =
        ((P.uOver + P.uUnder) / 2) * (s₀ - P.ε) := by
      have hcongr : (∫ r in P.ε..s₀, linearInitialDensity P s₀ r) =
          ∫ r in P.ε..s₀, ((P.uUnder - ((P.uOver - P.uUnder) / (s₀ - P.ε)) * P.ε) +
            ((P.uOver - P.uUnder) / (s₀ - P.ε)) * r) :=
        intervalIntegral.integral_congr fun r _ ↦ by rw [linearInitialDensity_apply]; ring
      rw [hcongr, integral_affine]; field_simp [hgap.ne']; ring
    have hcheb := chebyshev_integral_le hs₀.le hcd.continuous.continuousOn
      (continuous_pow 2).continuousOn
      (fun x _ y _ _ ↦ by simp only [linearInitialDensity_apply]; nlinarith)
      (fun x hx y _ _ ↦ by nlinarith [P.ε_pos, hx.1])
    rw [hint_u] at hcheb
    have hcheb' : ((P.uOver + P.uUnder) / 2) * (∫ r in P.ε..s₀, r ^ 2) ≤
        ∫ r in P.ε..s₀, linearInitialDensity P s₀ r * r ^ 2 :=
      le_of_mul_le_mul_left (a := s₀ - P.ε) (by linarith) hgap
    have hcongr2 :
        (∫ r in P.ε..s₀, (2 * linearInitialDensity P s₀ r - P.uOver - P.uTilde) * r ^ 2) =
        ∫ r in P.ε..s₀,
          (2 * (linearInitialDensity P s₀ r * r ^ 2) - (P.uOver + P.uTilde) * r ^ 2) :=
      intervalIntegral.integral_congr fun r _ ↦ by ring
    have hsub := intervalIntegral.integral_sub (μ := volume)
      (f := fun r ↦ 2 * (linearInitialDensity P s₀ r * r ^ 2))
      (g := fun r ↦ (P.uOver + P.uTilde) * r ^ 2)
      ((continuous_const.mul (hcd.continuous.mul (continuous_pow 2))).intervalIntegrable P.ε s₀)
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable P.ε s₀)
    rw [hcongr2, hsub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hr2_pos : 0 < ∫ r in P.ε..s₀, r ^ 2 := by
      rw [integral_pow]; linarith [pow_lt_pow_left₀ hs₀ P.ε_pos.le (by norm_num : 3 ≠ 0)]
    linarith [mul_pos hsurv.uUnder_sub_uTilde_pos hr2_pos]
  have hexp_le : ∀ r ∈ Icc P.ε s₀, linearInitialDensity P s₀ r ≤ P.uUnder +
      ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s₀ - P.ε)))) *
        (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε))) := fun r hr ↦ by
    set t := (r - P.ε) / (s₀ - P.ε); set L := Real.sqrt P.lam * (s₀ - P.ε)
    have hden_pos : 0 < 1 - Real.exp (-L) := sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (neg_neg_of_pos (mul_pos (Real.sqrt_pos.mpr P.lam_pos) hgap)))
    have hmul := mul_le_mul_of_nonneg_left ((le_div_iff₀ hden_pos).mpr
      ((by dsimp only [t, L]; field_simp [hgap.ne'] : -(t * L) = -Real.sqrt P.lam * (r - P.ε)) ▸
        linear_le_one_sub_exp_mul (L := L)
          ⟨div_nonneg (sub_nonneg.mpr hr.1) hgap.le,
            (div_le_one hgap).mpr (sub_le_sub_right hr.2 P.ε)⟩))
      hsurv.uOver_sub_uUnder_pos.le
    rw [linearInitialDensity_apply]
    linarith [show (P.uOver - P.uUnder) * t =
        ((P.uOver - P.uUnder) / (s₀ - P.ε)) * (r - P.ε) by dsimp only [t]; ring,
      show (P.uOver - P.uUnder) *
          ((1 - Real.exp (-Real.sqrt P.lam * (r - P.ε))) / (1 - Real.exp (-L))) =
        ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s₀ - P.ε)))) *
          (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε))) by dsimp only [L]; ring_nf]
  exact ⟨hcd, hbc, hbounds, hgt, hmom, hexp_le⟩

/-- Unbounded exponential tumor expansion for classical radial solutions starting from the affine
initial cell density `linearInitialDensity P s₀` whenever `\kappa` meets or exceeds the threshold
`\kappa_\star`. -/
theorem theorem_1_5_linearInitialDensity {P : AngiogenesisParams} {s₀ : ℝ}
    (hsurv : P.HasSurvivalRegime) (hs₀ : P.ε < s₀) :
    ∃ κStar > 0, ∀ {κ : ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ},
      s 0 = s₀ → κStar ≤ κ →
        IsClassicalRadialSolution P κ (linearInitialDensity P s₀) u s →
          Filter.limsup (fun t ↦ (s t : EReal)) atTop = ⊤ ∧ Tendsto s atTop atTop := by
  obtain ⟨_, _, _, hgt, hmom, hle⟩ := example_A_1 hsurv hs₀
  exact theorem_1_5 hsurv hs₀ (fun r hr ↦ hgt r (Ioo_subset_Icc_self hr)) hmom hle

/-! ### Smooth dipped initial cell densities -/

/-- Admissible inner-layer width `\alpha` within which an initial cell density may dip below
`\underline u` while retaining a strictly positive weighted second-moment proliferation excess. -/
def dippedLayerWidth (P : AngiogenesisParams) (s₀ : ℝ) : ℝ :=
  min (min (s₀ / 2) (1 / 2))
    ((P.uUnder - P.uTilde) * (s₀ ^ 3 - P.ε ^ 3) /
      ((3 * P.ε ^ 2 + 3 * P.ε + 1) * (P.uOver + P.uUnder - 2 * P.equilDensity)))

/-- Explicit formula for `dippedLayerWidth`. -/
theorem dippedLayerWidth_def (P : AngiogenesisParams) (s₀ : ℝ) :
    dippedLayerWidth P s₀ =
      min (min (s₀ / 2) (1 / 2))
        ((P.uUnder - P.uTilde) * (s₀ ^ 3 - P.ε ^ 3) /
          ((3 * P.ε ^ 2 + 3 * P.ε + 1) * (P.uOver + P.uUnder - 2 * P.equilDensity))) := by
  unfold dippedLayerWidth; rfl

/-- Strict positivity of `dippedLayerWidth P s₀` in the survival regime when `\varepsilon < s_0`. -/
theorem dippedLayerWidth_pos {P : AngiogenesisParams} {s₀ : ℝ}
    (hsurv : P.HasSurvivalRegime) (hs₀ : P.ε < s₀) : 0 < dippedLayerWidth P s₀ := by
  rw [dippedLayerWidth_def]
  have hcube : 0 < s₀ ^ 3 - P.ε ^ 3 :=
    sub_pos.mpr (pow_lt_pow_left₀ hs₀ P.ε_pos.le (by norm_num : 3 ≠ 0))
  have hpoly : 0 < 3 * P.ε ^ 2 + 3 * P.ε + 1 := by positivity [P.ε_pos]
  have hden : 0 < P.uOver + P.uUnder - 2 * P.equilDensity := by
    linarith [hsurv.uOver_sub_equilDensity_pos, hsurv.uUnder_sub_equilDensity_pos]
  exact lt_min (lt_min (half_pos (P.ε_pos.trans hs₀)) (by norm_num))
    (div_pos (mul_pos hsurv.uUnder_sub_uTilde_pos hcube) (mul_pos hpoly hden))

/-- For every `\varepsilon < s_0` in the survival regime, `dippedLayerWidth P s₀` is strictly less
than half the initial shell thickness `(s_0 - \varepsilon) / 2`. -/
theorem dippedLayerWidth_lt_half_gap {P : AngiogenesisParams} {s₀ : ℝ}
    (hsurv : P.HasSurvivalRegime) (hs₀ : P.ε < s₀) :
    dippedLayerWidth P s₀ < (s₀ - P.ε) / 2 := by
  set δ := s₀ - P.ε; have hδ : 0 < δ := sub_pos.mpr hs₀; rw [dippedLayerWidth_def]
  rcases lt_or_ge 1 δ with hgt1 | hle1
  · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  · refine lt_of_le_of_lt (min_le_right _ _) ?_
    have hpoly : 0 < 3 * P.ε ^ 2 + 3 * P.ε + 1 := by positivity [P.ε_pos]
    have hden_gt : 2 * (P.uUnder - P.uTilde) < P.uOver + P.uUnder - 2 * P.equilDensity := by
      linarith [hsurv.2.2, hsurv.1]
    have hden : 0 < P.uOver + P.uUnder - 2 * P.equilDensity := by
      linarith [hsurv.uUnder_sub_uTilde_pos]
    have hcube : s₀ ^ 3 - P.ε ^ 3 ≤ δ * (3 * P.ε ^ 2 + 3 * P.ε + 1) := by
      rw [show s₀ ^ 3 - P.ε ^ 3 = δ * (3 * P.ε ^ 2 + 3 * P.ε * δ + δ ^ 2) by dsimp only [δ]; ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith [P.ε_pos]) hδ.le
    rw [div_lt_iff₀ (mul_pos hpoly hden)]
    have h1 := mul_le_mul_of_nonneg_left hcube hsurv.uUnder_sub_uTilde_pos.le
    have hm := mul_lt_mul_of_pos_left hden_gt (mul_pos (half_pos hδ) hpoly)
    nlinarith

/-- Any smooth radial profile `u_0` on `[\varepsilon, s_0]` that equals `\underline u` at
`r = \varepsilon`, stays strictly above `\Gamma u_B / \lambda` and below `linearInitialDensity`
across `[\varepsilon, \varepsilon + \alpha]` (with `\alpha := dippedLayerWidth P s₀`), and
interpolates affinely from `\underline u` to `\overline u` across `[\varepsilon + \alpha, s_0]`
satisfies all hypotheses required for exponential tumor expansion. -/
theorem example_A_2 {P : AngiogenesisParams} {s₀ : ℝ} {u₀ : ℝ → ℝ}
    (hsurv : P.HasSurvivalRegime) (hs₀ : P.ε < s₀) (hcd : ContDiffOn ℝ ∞ u₀ (Icc P.ε s₀))
    (hu₀_ε : u₀ P.ε = P.uUnder)
    (hu₀_dip_gt : ∀ r ∈ Icc P.ε (P.ε + dippedLayerWidth P s₀), P.equilDensity < u₀ r)
    (hu₀_dip_le : ∀ r ∈ Icc P.ε (P.ε + dippedLayerWidth P s₀), u₀ r ≤ linearInitialDensity P s₀ r)
    (hu₀_aff : ∀ r ∈ Icc (P.ε + dippedLayerWidth P s₀) s₀,
      u₀ r = P.uUnder +
        ((P.uOver - P.uUnder) / (s₀ - P.ε - dippedLayerWidth P s₀)) *
          (r - P.ε - dippedLayerWidth P s₀)) :
    u₀ s₀ = P.uOver ∧ P.HasInitialBounds s₀ u₀ ∧
      (∀ r ∈ Icc P.ε s₀, P.equilDensity < u₀ r) ∧
      (0 < ∫ r in P.ε..s₀, (2 * u₀ r - P.uOver - P.uTilde) * r ^ 2) ∧
      (∀ r ∈ Icc P.ε s₀, u₀ r ≤ P.uUnder +
        ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s₀ - P.ε)))) *
          (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε)))) := by
  have _ := hu₀_ε
  set α := dippedLayerWidth P s₀; have hα_pos : 0 < α := dippedLayerWidth_pos hsurv hs₀
  have hα_lt_half : α < (s₀ - P.ε) / 2 := dippedLayerWidth_lt_half_gap hsurv hs₀
  have hrem_pos : 0 < s₀ - P.ε - α := by linarith
  have hgap_pos : 0 < s₀ - P.ε := sub_pos.mpr hs₀
  have hα_le_half : α ≤ 1 / 2 := by
    dsimp only [α]; rw [dippedLayerWidth_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hs₀_val : u₀ s₀ = P.uOver := by
    rw [hu₀_aff s₀ ⟨by linarith, le_rfl⟩, div_mul_cancel₀ _ hrem_pos.ne', add_sub_cancel]
  have hle_lin : ∀ r ∈ Icc P.ε s₀, u₀ r ≤ linearInitialDensity P s₀ r := fun r hr ↦ by
    by_cases hrα : r ≤ P.ε + α
    · exact hu₀_dip_le r ⟨hr.1, hrα⟩
    · push Not at hrα; rw [hu₀_aff r ⟨hrα.le, hr.2⟩, linearInitialDensity_apply]
      have hdiff_eq : ((P.uOver - P.uUnder) / (s₀ - P.ε)) * (r - P.ε) -
            ((P.uOver - P.uUnder) / (s₀ - P.ε - α)) * (r - P.ε - α) =
            (P.uOver - P.uUnder) * α * (s₀ - r) / ((s₀ - P.ε) * (s₀ - P.ε - α)) := by
        field_simp [hgap_pos.ne', hrem_pos.ne']; ring
      linarith [div_nonneg (mul_nonneg (mul_nonneg hsurv.uOver_sub_uUnder_pos.le hα_pos.le)
        (sub_nonneg.mpr hr.2)) (mul_pos hgap_pos hrem_pos).le]
  have hgt_all : ∀ r ∈ Icc P.ε s₀, P.equilDensity < u₀ r := fun r hr ↦ by
    by_cases hrα : r ≤ P.ε + α
    · exact hu₀_dip_gt r ⟨hr.1, hrα⟩
    · push Not at hrα; rw [hu₀_aff r ⟨hrα.le, hr.2⟩]
      linarith [hsurv.1, hsurv.2.1, mul_nonneg (div_nonneg hsurv.uOver_sub_uUnder_pos.le
        hrem_pos.le) (by linarith : 0 ≤ r - P.ε - α)]
  obtain ⟨_, _, hlin_bounds, _, _, hlin_exp⟩ := example_A_1 hsurv hs₀
  have hmom : 0 < ∫ r in P.ε..s₀, (2 * u₀ r - P.uOver - P.uTilde) * r ^ 2 := by
    set g : ℝ → ℝ := fun r ↦ (2 * u₀ r - P.uOver - P.uTilde) * r ^ 2
    have hg_cont : ContinuousOn g (Icc P.ε s₀) :=
      (((continuousOn_const.mul hcd.continuousOn).sub continuousOn_const).sub
        continuousOn_const).mul (continuous_pow 2).continuousOn
    have hi_left : IntervalIntegrable g volume P.ε (P.ε + α) :=
      (uIcc_of_le (by linarith : P.ε ≤ P.ε + α) ▸
        hg_cont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable
    have hi_right : IntervalIntegrable g volume (P.ε + α) s₀ :=
      (uIcc_of_le (by linarith : P.ε + α ≤ s₀) ▸
        hg_cont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals hi_left hi_right).symm
    have hcube_diff_lt : (P.ε + α) ^ 3 - P.ε ^ 3 < α * (3 * P.ε ^ 2 + 3 * P.ε + 1) := by
      rw [show (P.ε + α) ^ 3 - P.ε ^ 3 = α * (3 * P.ε ^ 2 + 3 * P.ε * α + α ^ 2) by ring]
      exact mul_lt_mul_of_pos_left (by nlinarith [P.ε_pos]) hα_pos
    have hleft_gt : -(α / 3) * (P.uOver + P.uTilde - 2 * P.equilDensity) *
          (3 * P.ε ^ 2 + 3 * P.ε + 1) < ∫ r in P.ε..(P.ε + α), g r := by
      have hmono_int :
          -(P.uOver + P.uTilde - 2 * P.equilDensity) * (((P.ε + α) ^ 3 - P.ε ^ 3) / 3) ≤
          ∫ r in P.ε..(P.ε + α), g r :=
        (by rw [intervalIntegral.integral_const_mul, integral_pow]; ring :
            -(P.uOver + P.uTilde - 2 * P.equilDensity) * (((P.ε + α) ^ 3 - P.ε ^ 3) / 3) =
              ∫ r in P.ε..(P.ε + α), -(P.uOver + P.uTilde - 2 * P.equilDensity) * r ^ 2).trans_le
          (intervalIntegral.integral_mono_on (by linarith)
            ((continuous_const.mul (continuous_pow 2)).intervalIntegrable P.ε (P.ε + α))
            hi_left fun r hr ↦
              mul_le_mul_of_nonneg_right (by linarith [hu₀_dip_gt r hr]) (sq_nonneg r))
      have hc_pos : 0 < P.uOver + P.uTilde - 2 * P.equilDensity := by
        linarith [hsurv.uOver_sub_equilDensity_pos, hsurv.uTilde_sub_equilDensity_pos]
      nlinarith [mul_lt_mul_of_pos_left hcube_diff_lt (div_pos hc_pos (by norm_num : (0 : ℝ) < 3))]
    let fAff : ℝ → ℝ := fun r ↦
      2 * (P.uUnder + ((P.uOver - P.uUnder) / (s₀ - P.ε - α)) * (r - P.ε - α)) - P.uOver - P.uTilde
    have hg_eq_aff : (∫ r in (P.ε + α)..s₀, g r) = ∫ r in (P.ε + α)..s₀, fAff r * r ^ 2 :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le (by linarith : P.ε + α ≤ s₀)] at hr; dsimp only [g, fAff]; rw [hu₀_aff r hr]
    have hfAff_cont : Continuous fAff := by dsimp only [fAff]; fun_prop
    have hfAff_int : (∫ r in (P.ε + α)..s₀, fAff r) = (P.uUnder - P.uTilde) * (s₀ - P.ε - α) := by
      have hcongr : (∫ r in (P.ε + α)..s₀, fAff r) = ∫ r in (P.ε + α)..s₀,
          ((2 * P.uUnder - P.uOver - P.uTilde -
            2 * ((P.uOver - P.uUnder) / (s₀ - P.ε - α)) * (P.ε + α)) +
            2 * ((P.uOver - P.uUnder) / (s₀ - P.ε - α)) * r) :=
        intervalIntegral.integral_congr fun r _ ↦ by dsimp only [fAff]; ring
      rw [hcongr, integral_affine]; field_simp [hrem_pos.ne']; ring
    have hcheb := chebyshev_integral_le (f := fAff) (g := fun r ↦ r ^ 2)
      (by linarith : P.ε + α ≤ s₀) hfAff_cont.continuousOn (continuous_pow 2).continuousOn
      (fun x _ y _ _ ↦ by
        dsimp only [fAff]; nlinarith [div_pos hsurv.uOver_sub_uUnder_pos hrem_pos])
      (fun x hx y _ _ ↦ by nlinarith [P.ε_pos, hα_pos, hx.1])
    rw [hfAff_int, integral_pow] at hcheb
    have hright_ge : (P.uUnder - P.uTilde) * ((s₀ ^ 3 - (P.ε + α) ^ 3) / 3) ≤
        ∫ r in (P.ε + α)..s₀, g r := by
      rw [hg_eq_aff]; exact le_of_mul_le_mul_left (a := s₀ - (P.ε + α)) (by linarith) (by linarith)
    have hright_gt : (P.uUnder - P.uTilde) * (s₀ ^ 3 - P.ε ^ 3 - α * (3 * P.ε ^ 2 + 3 * P.ε + 1)) /
        3 < ∫ r in (P.ε + α)..s₀, g r := by
      nlinarith [mul_lt_mul_of_pos_left (by linarith :
        s₀ ^ 3 - P.ε ^ 3 - α * (3 * P.ε ^ 2 + 3 * P.ε + 1) < s₀ ^ 3 - (P.ε + α) ^ 3)
        hsurv.uUnder_sub_uTilde_pos]
    have hα_le_third : α ≤ (P.uUnder - P.uTilde) * (s₀ ^ 3 - P.ε ^ 3) /
        ((3 * P.ε ^ 2 + 3 * P.ε + 1) * (P.uOver + P.uUnder - 2 * P.equilDensity)) := by
      dsimp only [α]; rw [dippedLayerWidth_def]; exact min_le_right _ _
    have hm := (le_div_iff₀ (mul_pos (by positivity [P.ε_pos] : 0 < 3 * P.ε ^ 2 + 3 * P.ε + 1)
      (by linarith [hsurv.uOver_sub_equilDensity_pos, hsurv.uUnder_sub_equilDensity_pos] :
        0 < P.uOver + P.uUnder - 2 * P.equilDensity))).mp hα_le_third
    rw [hsplit]; nlinarith
  exact ⟨hs₀_val, fun r hr ↦ ⟨(hgt_all r hr).le, (hle_lin r hr).trans (hlin_bounds r hr).2⟩,
    hgt_all, hmom, fun r hr ↦ (hle_lin r hr).trans (hlin_exp r hr)⟩

/-- Explicit `C^\infty` initial radial cell density on `\mathbb{R}` that equals `\underline u` near
`r = \varepsilon`, dips strictly below `\underline u` while staying above `\Gamma u_B / \lambda`
inside `(\varepsilon, \varepsilon + \alpha)`, and coincides with the exact affine interpolant across
`[\varepsilon + \alpha, s_0]`. -/
def dippedInitialDensity (P : AngiogenesisParams) (s₀ r : ℝ) : ℝ :=
  let α := dippedLayerWidth P s₀
  let m := (P.uOver - P.uUnder) / (s₀ - P.ε - α)
  let δ := min (α / 2) ((P.uUnder - P.equilDensity) / (2 * m))
  P.uUnder + m * (r - (P.ε + α)) * Real.smoothTransition ((r - (P.ε + α - δ)) / δ)

/-- Explicit formula for `dippedInitialDensity`. -/
theorem dippedInitialDensity_def (P : AngiogenesisParams) (s₀ : ℝ) :
    dippedInitialDensity P s₀ = fun r ↦
      let α := dippedLayerWidth P s₀
      let m := (P.uOver - P.uUnder) / (s₀ - P.ε - α)
      let δ := min (α / 2) ((P.uUnder - P.equilDensity) / (2 * m))
      P.uUnder + m * (r - (P.ε + α)) * Real.smoothTransition ((r - (P.ε + α - δ)) / δ) := by
  unfold dippedInitialDensity; rfl

/-- Pointwise evaluation of `dippedInitialDensity`. -/
@[simp]
theorem dippedInitialDensity_apply (P : AngiogenesisParams) (s₀ r : ℝ) :
    dippedInitialDensity P s₀ r =
      let α := dippedLayerWidth P s₀
      let m := (P.uOver - P.uUnder) / (s₀ - P.ε - α)
      let δ := min (α / 2) ((P.uUnder - P.equilDensity) / (2 * m))
      P.uUnder + m * (r - (P.ε + α)) * Real.smoothTransition ((r - (P.ε + α - δ)) / δ) := by
  unfold dippedInitialDensity; rfl

/-- Verification that `dippedInitialDensity P s₀` is globally `C^\infty`, satisfies
`dippedInitialDensity P s₀ P.ε = P.uUnder`, attains values strictly below `\underline u` inside
`(\varepsilon, \varepsilon + \alpha)`, remains in `(\Gamma u_B / \lambda, \underline u]` across
`[\varepsilon, \varepsilon + \alpha]`, agrees with the affine interpolant on
`[\varepsilon + \alpha, s_0]`, and fulfills all exponential-expansion hypotheses. -/
theorem example_A_2_smooth_witness {P : AngiogenesisParams} {s₀ : ℝ}
    (hsurv : P.HasSurvivalRegime) (hs₀ : P.ε < s₀) :
    ContDiff ℝ ∞ (dippedInitialDensity P s₀) ∧
      dippedInitialDensity P s₀ P.ε = P.uUnder ∧
      (∃ r ∈ Ioo P.ε (P.ε + dippedLayerWidth P s₀), dippedInitialDensity P s₀ r < P.uUnder) ∧
      (∀ r ∈ Icc P.ε (P.ε + dippedLayerWidth P s₀),
        P.equilDensity < dippedInitialDensity P s₀ r ∧ dippedInitialDensity P s₀ r ≤ P.uUnder) ∧
      (∀ r ∈ Icc (P.ε + dippedLayerWidth P s₀) s₀,
        dippedInitialDensity P s₀ r = P.uUnder +
          ((P.uOver - P.uUnder) / (s₀ - P.ε - dippedLayerWidth P s₀)) *
            (r - P.ε - dippedLayerWidth P s₀)) ∧
      dippedInitialDensity P s₀ s₀ = P.uOver ∧
      P.HasInitialBounds s₀ (dippedInitialDensity P s₀) ∧
      (∀ r ∈ Icc P.ε s₀, P.equilDensity < dippedInitialDensity P s₀ r) ∧
      (0 < ∫ r in P.ε..s₀, (2 * dippedInitialDensity P s₀ r - P.uOver - P.uTilde) * r ^ 2) ∧
      (∀ r ∈ Icc P.ε s₀, dippedInitialDensity P s₀ r ≤ P.uUnder +
        ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s₀ - P.ε)))) *
          (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε)))) := by
  set α := dippedLayerWidth P s₀; have hα_pos : 0 < α := dippedLayerWidth_pos hsurv hs₀
  have hα_lt_half : α < (s₀ - P.ε) / 2 := dippedLayerWidth_lt_half_gap hsurv hs₀
  have hrem_pos : 0 < s₀ - P.ε - α := by linarith
  set m := (P.uOver - P.uUnder) / (s₀ - P.ε - α)
  have hm_pos : 0 < m := div_pos hsurv.uOver_sub_uUnder_pos hrem_pos
  set δ := min (α / 2) ((P.uUnder - P.equilDensity) / (2 * m))
  have hδ_pos : 0 < δ := lt_min (half_pos hα_pos)
    (div_pos hsurv.uUnder_sub_equilDensity_pos (mul_pos zero_lt_two hm_pos))
  have hδ_le_half : δ ≤ α / 2 := min_le_left _ _
  have hmδ_le : m * δ ≤ (P.uUnder - P.equilDensity) / 2 := by
    have hm := mul_le_mul_of_nonneg_left (min_le_right _ _ :
      δ ≤ (P.uUnder - P.equilDensity) / (2 * m)) hm_pos.le
    have hmul : m * ((P.uUnder - P.equilDensity) / (2 * m)) = (P.uUnder - P.equilDensity) / 2 := by
      field_simp [hm_pos.ne']
    linarith
  have hcd : ContDiff ℝ ∞ (dippedInitialDensity P s₀) := by
    rw [dippedInitialDensity_def]
    exact contDiff_const.add ((contDiff_const.mul (contDiff_id.sub contDiff_const)).mul
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
        ((contDiff_id.sub contDiff_const).div_const _)))
  have h_at_ε : dippedInitialDensity P s₀ P.ε = P.uUnder := by
    rw [dippedInitialDensity_apply]; dsimp only
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (show P.ε - (P.ε + α - δ) ≤ 0 by linarith) hδ_pos.le),
      mul_zero, add_zero]
  have h_dip_witness : ∃ r ∈ Ioo P.ε (P.ε + α), dippedInitialDensity P s₀ r < P.uUnder := by
    refine ⟨P.ε + α - δ / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [dippedInitialDensity_apply]; dsimp only
    rw [show (P.ε + α - δ / 2 - (P.ε + α - δ)) / δ = 1 / 2 by field_simp [hδ_pos.ne']; ring]
    have hneg := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm_pos (by linarith : -(δ / 2) < 0))
      (Real.smoothTransition.pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2))
    linarith [show P.ε + α - δ / 2 - (P.ε + α) = -(δ / 2) by ring]
  have h_layer_bounds : ∀ r ∈ Icc P.ε (P.ε + α),
      P.equilDensity < dippedInitialDensity P s₀ r ∧ dippedInitialDensity P s₀ r ≤ P.uUnder := by
    intro r hr; rw [dippedInitialDensity_apply]; dsimp only
    set y := (r - (P.ε + α - δ)) / δ
    have hst_nn := Real.smoothTransition.nonneg y
    have hst_le1 := Real.smoothTransition.le_one y
    have hnonpos : m * (r - (P.ε + α)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hm_pos.le (sub_nonpos.mpr hr.2)
    refine ⟨?_, by nlinarith⟩
    by_cases hy : r ≤ P.ε + α - δ
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le), mul_zero, add_zero]
      exact hsurv.1.trans hsurv.2.1
    · push Not at hy
      have h1 : -(m * δ) ≤ m * (r - (P.ε + α)) := by nlinarith
      have h2 : -(m * δ) ≤ m * (r - (P.ε + α)) * Real.smoothTransition y := by nlinarith
      linarith [hsurv.uUnder_sub_equilDensity_pos]
  have h_aff : ∀ r ∈ Icc (P.ε + α) s₀,
      dippedInitialDensity P s₀ r =
        P.uUnder + ((P.uOver - P.uUnder) / (s₀ - P.ε - α)) * (r - P.ε - α) := fun r hr ↦ by
    rw [dippedInitialDensity_apply]; dsimp only
    rw [Real.smoothTransition.one_of_one_le
      ((one_le_div hδ_pos).mpr (show δ ≤ r - (P.ε + α - δ) by linarith [hr.1])), mul_one]; ring
  have hle_lin_dip : ∀ r ∈ Icc P.ε (P.ε + α),
      dippedInitialDensity P s₀ r ≤ linearInitialDensity P s₀ r := fun r hr ↦ by
    rw [linearInitialDensity_apply]
    linarith [(h_layer_bounds r hr).2, mul_nonneg
      (div_nonneg hsurv.uOver_sub_uUnder_pos.le (sub_pos.mpr hs₀).le) (sub_nonneg.mpr hr.1)]
  obtain ⟨hs₀_val, hbounds, hgt_all, hmom, hexp_le⟩ := example_A_2 hsurv hs₀ hcd.contDiffOn h_at_ε
    (fun r hr ↦ (h_layer_bounds r hr).1) hle_lin_dip h_aff
  exact ⟨hcd, h_at_ε, h_dip_witness, h_layer_bounds, h_aff, hs₀_val, hbounds, hgt_all,
    hmom, hexp_le⟩

/-- Unbounded exponential tumor expansion for classical radial solutions starting from the smooth
dipped initial cell density `dippedInitialDensity P s₀` whenever `\kappa` meets or exceeds the
threshold `\kappa_\star`. -/
theorem theorem_1_5_dippedInitialDensity {P : AngiogenesisParams} {s₀ : ℝ}
    (hsurv : P.HasSurvivalRegime) (hs₀ : P.ε < s₀) :
    ∃ κStar > 0, ∀ {κ : ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ},
      s 0 = s₀ → κStar ≤ κ →
        IsClassicalRadialSolution P κ (dippedInitialDensity P s₀) u s →
          Filter.limsup (fun t ↦ (s t : EReal)) atTop = ⊤ ∧ Tendsto s atTop atTop := by
  obtain ⟨_, _, _, _, _, _, _, hgt_all, hmom, hexp_le⟩ := example_A_2_smooth_witness hsurv hs₀
  exact theorem_1_5 hsurv hs₀ (fun r hr ↦ hgt_all r (Ioo_subset_Icc_self hr)) hmom hexp_le


end Papers.arxiv_2607_05610
