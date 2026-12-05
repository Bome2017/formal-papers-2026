module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jieming Kong, Karthyek Murthy, "Multiunit
   I.I.D. Prophet Inequalities via Extreme Value Asymptotics", arXiv:2602.18756,
   https://arxiv.org/abs/2602.18756. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18756.Defs

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Uniform Stirling Gamma-Ratio and CE Large-`k` Expansions

Elementary Taylor, harmonic, and uniform Stirling Gamma-ratio expansions, together with uniform
large-`k` asymptotic expansions for the CE competitive ratio (`lem:Gamma-ratio-exp`,
`lem:ce-prefactor`, `lem:ce-summand-expansion`, `lem:ce-sum-expansion`, `prop:ce-large-k`)
for `arXiv:2602.18756`.

## Main declarations

- `Papers.arxiv_2602_18756.gamma_ratio_expansion_uniform`: uniform Stirling expansion for
  `Γ(k + a) / Γ(k + b)`.
- `Papers.arxiv_2602_18756.gamma_ratio_B_expansion`,
  `Papers.arxiv_2602_18756.gamma_ratio_B_sub_one_le`: uniform expansion of `B_k`
  (`lem:Gamma-ratio-exp`).
- `Papers.arxiv_2602_18756.cePrefactor_expansion`,
  `Papers.arxiv_2602_18756.ceSummand_expansion`,
  `Papers.arxiv_2602_18756.ceSum_expansion`,
  `Papers.arxiv_2602_18756.ceFormula_large_k`: uniform CE expansions (`lem:ce-prefactor`,
  `lem:ce-summand-expansion`, `lem:ce-sum-expansion`, `prop:ce-large-k`).
-/

public section

namespace Papers.arxiv_2602_18756

open Filter Topology Real

/-! ### 1. Elementary Taylor and Harmonic Bounds -/

private lemma convex_mvt_abs {f f' : ℝ → ℝ} {C x : ℝ}
    (hf : ∀ t ∈ Set.Icc (-|x|) |x|, HasDerivAt f (f' t) t)
    (hbd : ∀ t ∈ Set.Icc (-|x|) |x|, |f' t| ≤ C) : |f x - f 0| ≤ C * |x| := by
  simpa only [Real.norm_eq_abs, sub_zero] using
    (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (hf t ht).differentiableAt)
      (fun t ht ↦ by rw [Real.norm_eq_abs, (hf t ht).deriv]; exact hbd t ht)
      ⟨neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩ (abs_le.mp le_rfl)

private lemma nonneg_mvt_abs {f f' : ℝ → ℝ} {C x : ℝ} (hx : 0 ≤ x)
    (hf : ∀ t ∈ Set.Icc 0 x, HasDerivAt f (f' t) t)
    (hbd : ∀ t ∈ Set.Icc 0 x, |f' t| ≤ C) : |f x - f 0| ≤ C * x := by
  simpa only [Real.norm_eq_abs, abs_of_nonneg hx, sub_zero] using
    (convex_Icc 0 x).norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (hf t ht).differentiableAt)
      (fun t ht ↦ by rw [Real.norm_eq_abs, (hf t ht).deriv]; exact hbd t ht)
      ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩

private lemma abs_log_one_add_sub_quad_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ 2 * |x| ^ 3 := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hsub : ∀ t ∈ Set.Icc (-|x|) |x|, |t| ≤ |x| ∧ 1 / 2 ≤ 1 + t := fun t ht ↦
    ⟨abs_le.mpr ht, by linarith [abs_le.mp ((abs_le.mpr ht).trans hx)]⟩
  have hf : ∀ t ∈ Set.Icc (-|x|) |x|, HasDerivAt f ((1 + t)⁻¹ - (1 - t)) t := fun t ht ↦
    (((hasDerivAt_id' t).const_add 1).log (by linarith [(hsub t ht).2])).fun_sub
      ((hasDerivAt_id' t).fun_sub (((hasDerivAt_pow 2 t).div_const 2).congr_deriv
        (by norm_num; ring))) |>.congr_deriv (by simp)
  have hbd : ∀ t ∈ Set.Icc (-|x|) |x|, |(1 + t)⁻¹ - (1 - t)| ≤ 2 * x ^ 2 := fun t ht ↦ by
    obtain ⟨htx, h1t⟩ := hsub t ht
    rw [show (1 + t)⁻¹ - (1 - t) = t ^ 2 / (1 + t) by
        field_simp [(by linarith : 1 + t ≠ 0)]; ring,
      abs_div, abs_of_nonneg (sq_nonneg t), abs_of_pos (by linarith : 0 < 1 + t)]
    have htsq : t ^ 2 ≤ x ^ 2 := by nlinarith [abs_le.mp htx, sq_abs t, sq_abs x]
    exact ((div_le_div_of_nonneg_left (sq_nonneg t) (by norm_num) h1t).trans_eq
      (by ring : t ^ 2 / (1 / 2 : ℝ) = 2 * t ^ 2)).trans (by linarith)
  have hm : |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ 2 * x ^ 2 * |x| := by
    simpa only [f, show f 0 = 0 by simp [f], sub_zero] using convex_mvt_abs hf hbd
  exact hm.trans_eq (by rw [← sq_abs x]; ring)

/-- Quadratic Taylor bound `|log (1 + x) - x| ≤ 2 * x^2` on `|x| ≤ 1/2`. -/
theorem abs_log_one_add_sub_self_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have h3 : |x| ^ 3 ≤ (1 / 2 : ℝ) * x ^ 2 := by nlinarith [abs_nonneg x, sq_abs x, sq_nonneg x]
  have htri := abs_add_le (Real.log (1 + x) - (x - x ^ 2 / 2)) (-(x ^ 2 / 2))
  rw [show Real.log (1 + x) - (x - x ^ 2 / 2) + -(x ^ 2 / 2) = Real.log (1 + x) - x by ring,
    abs_neg, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)] at htri
  linarith [abs_log_one_add_sub_quad_le hx, sq_nonneg x]

private lemma abs_exp_sub_one_sub_id_le_of_le {M x : ℝ} (hM : 0 ≤ M) (hx : |x| ≤ M) :
    |Real.exp x - (1 + x)| ≤ Real.exp M * x ^ 2 := by
  have hexp_lip : ∀ t ∈ Set.Icc (-M) M, |Real.exp t - 1| ≤ Real.exp M * |t| := fun t ht ↦ by
    simpa only [Real.norm_eq_abs, exp_zero, sub_zero] using
      (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le (fun _ _ ↦ differentiableAt_exp)
        (fun u hu ↦ by
          rw [Real.norm_eq_abs, Real.deriv_exp, abs_of_pos (exp_pos u)]
          exact exp_le_exp.mpr hu.2) ⟨neg_nonpos.mpr hM, hM⟩ ht
  simpa only [exp_zero, add_zero, sub_self, sub_zero, mul_assoc, ← sq, sq_abs] using
    convex_mvt_abs (fun t _ ↦ (hasDerivAt_exp t).fun_sub ((hasDerivAt_id' t).const_add 1))
      fun t ht ↦ (hexp_lip t ⟨by linarith [ht.1, neg_le_neg hx],
        by linarith [ht.2, hx]⟩).trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (exp_pos M).le)

private lemma one_add_rpow_le_const (q : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 / 2 → (1 + t) ^ q ≤ K := by
  refine ⟨max ((1 / 2 : ℝ) ^ q) ((3 / 2 : ℝ) ^ q),
    le_max_of_le_left (by positivity), fun t ht ↦ ?_⟩
  by_cases hq : 0 ≤ q
  · exact (rpow_le_rpow (by linarith [abs_le.mp ht]) (by linarith [abs_le.mp ht]) hq).trans
      (le_max_right _ _)
  · exact (rpow_le_rpow_of_nonpos (by linarith [abs_le.mp ht]) (by linarith [abs_le.mp ht])
      (le_of_not_ge hq)).trans (le_max_left _ _)

private lemma abs_one_add_rpow_sub_one_le (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ≤ 1 / 2 → |(1 + x) ^ p - 1| ≤ C * |x| := by
  obtain ⟨K, hK0, hK⟩ := one_add_rpow_le_const (p - 1)
  refine ⟨|p| * K, mul_nonneg (abs_nonneg p) hK0, fun x hx ↦ ?_⟩
  have hsub : ∀ t ∈ Set.Icc (-|x|) |x|, |t| ≤ 1 / 2 ∧ 0 < 1 + t := fun t ht ↦
    ⟨(abs_le.mpr ht).trans hx, by linarith [abs_le.mp ((abs_le.mpr ht).trans hx)]⟩
  simpa only [add_zero, one_rpow] using convex_mvt_abs (f' := fun t ↦ p * (1 + t) ^ (p - 1))
    (fun t ht ↦ (((hasDerivAt_id' t).const_add 1).rpow_const (p := p)
      (Or.inl (hsub t ht).2.ne')).congr_deriv (by simp)) fun t ht ↦ by
      rw [abs_mul, abs_of_pos (rpow_pos_of_pos (hsub t ht).2 _)]
      exact mul_le_mul_of_nonneg_left (hK t (hsub t ht).1) (abs_nonneg p)

/-- Linear Taylor error bound for `(1 + x)^p` on `|x| ≤ 1/2`. -/
theorem abs_one_add_rpow_sub_lin_le (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ≤ 1 / 2 → |(1 + x) ^ p - (1 + p * x)| ≤ C * x ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := abs_one_add_rpow_sub_one_le (p - 1)
  refine ⟨|p| * K, mul_nonneg (abs_nonneg p) hK0, fun x hx ↦ ?_⟩
  let f : ℝ → ℝ := fun t ↦ (1 + t) ^ p - (1 + p * t)
  have hf : ∀ t ∈ Set.Icc (-|x|) |x|, HasDerivAt f (p * ((1 + t) ^ (p - 1) - 1)) t :=
    fun t ht ↦ ((((hasDerivAt_id' t).const_add 1).rpow_const (p := p)
      (Or.inl (by linarith [abs_le.mp ((abs_le.mpr ht).trans hx)]))).fun_sub
      (((hasDerivAt_id' t).const_mul p).const_add 1)).congr_deriv (by ring)
  have hbd : ∀ t ∈ Set.Icc (-|x|) |x|, |p * ((1 + t) ^ (p - 1) - 1)| ≤ (|p| * K) * |x| :=
    fun t ht ↦ by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hK t ((abs_le.mpr ht).trans hx)).trans
        (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hK0)) (abs_nonneg p)
  simpa only [f, add_zero, one_rpow, mul_zero, sub_self, sub_zero] using
    (convex_mvt_abs hf hbd).trans_eq (by rw [mul_assoc, ← sq, sq_abs])

/-- Quadratic Taylor error bound for `(1 - u)^p` on `|u| ≤ 1/2`. -/
theorem abs_one_sub_rpow_sub_quad_le (p : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |u| ≤ 1 / 2 →
    |(1 - u) ^ p - (1 - p * u + p * (p - 1) / 2 * u ^ 2)| ≤ C * |u| ^ 3 := by
  obtain ⟨K, hK0, hK⟩ := abs_one_add_rpow_sub_lin_le (p - 1)
  refine ⟨|p| * K, mul_nonneg (abs_nonneg p) hK0, fun u hu ↦ ?_⟩
  let f : ℝ → ℝ := fun t ↦ (1 - t) ^ p - (1 - p * t + p * (p - 1) / 2 * t ^ 2)
  have hf : ∀ t ∈ Set.Icc (-|u|) |u|,
      HasDerivAt f (-p * ((1 - t) ^ (p - 1) - (1 + (p - 1) * (-t)))) t := fun t ht ↦
    ((((hasDerivAt_id' t).const_sub 1).rpow_const (p := p)
      (Or.inl (by linarith [abs_le.mp ((abs_le.mpr ht).trans hu)]))).fun_sub
      ((((hasDerivAt_id' t).const_mul p).const_sub 1).fun_add
        ((hasDerivAt_pow 2 t).const_mul (p * (p - 1) / 2)))).congr_deriv (by norm_num; ring)
  have hbd : ∀ t ∈ Set.Icc (-|u|) |u|,
      |-p * ((1 - t) ^ (p - 1) - (1 + (p - 1) * (-t)))| ≤ (|p| * K) * u ^ 2 := fun t ht ↦ by
    have ht_abs : |t| ≤ |u| := abs_le.mpr ht
    have h1 := hK (-t) (by simpa only [abs_neg] using ht_abs.trans hu)
    rw [← sub_eq_add_neg] at h1
    have htsq : t ^ 2 ≤ u ^ 2 := by nlinarith [abs_le.mp ht_abs, sq_abs t, sq_abs u]
    rw [abs_mul, abs_neg, mul_assoc]; exact mul_le_mul_of_nonneg_left
      (h1.trans (by rw [neg_sq]; exact mul_le_mul_of_nonneg_left htsq hK0)) (abs_nonneg p)
  simpa only [f, sub_zero, one_rpow, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, sub_self] using
    (convex_mvt_abs hf hbd).trans_eq (by rw [← sq_abs u]; ring)

/-- Bernoulli lower bound `1 - p * u ≤ (1 - u) ^ p` for `1 ≤ p` and `0 ≤ u < 1`. -/
theorem one_sub_mul_le_one_sub_rpow {p u : ℝ} (hp : 1 ≤ p) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    1 - p * u ≤ (1 - u) ^ p := by
  let f : ℝ → ℝ := fun t ↦ (1 - t) ^ p - (1 - p * t)
  have hf : ∀ t ∈ Set.Icc 0 u, HasDerivAt f (p * (1 - (1 - t) ^ (p - 1))) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hd := (((hasDerivAt_id' t).const_sub 1).rpow_const (p := p) (Or.inl h1t.ne')).fun_sub
      ((hasDerivAt_id' t).const_mul p |>.const_sub 1)
    exact hd.congr_deriv (by simp; ring)
  have hmono : MonotoneOn f (Set.Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' := interior_subset ht
        rw [(hf t ht').deriv]
        have h1t : 0 ≤ 1 - t := by linarith [ht'.2]
        have h1t_le : 1 - t ≤ 1 := by linarith [ht'.1]
        have hpow_le : (1 - t) ^ (p - 1) ≤ 1 := Real.rpow_le_one h1t h1t_le (by linarith)
        exact mul_nonneg (by positivity) (sub_nonneg.mpr hpow_le)
  have h0u := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have hf0 : f 0 = 0 := by simp [f]
  dsimp [f] at h0u
  linarith

/-- Uniform quadratic Taylor bound for `(1 - u)^p` over all `1 < p` and `0 ≤ u ≤ 1/2`. -/
theorem abs_one_sub_rpow_sub_quad_uniform_le {p u : ℝ} (hp : 1 < p) (hu0 : 0 ≤ u)
    (hu : u ≤ 1 / 2) :
    |(1 - u) ^ p - (1 - p * u + p * (p - 1) / 2 * u ^ 2)| ≤
      4 * |p * (p - 1) * (p - 2)| * u ^ 3 := by
  let C : ℝ := 4 * |p * (p - 1) * (p - 2)|
  let g₂ : ℝ → ℝ := fun t ↦ p * (p - 1) * ((1 - t) ^ (p - 2) - 1)
  let g₁ : ℝ → ℝ := fun t ↦ -p * (1 - t) ^ (p - 1) + p - p * (p - 1) * t
  let g₀ : ℝ → ℝ := fun t ↦ (1 - t) ^ p - (1 - p * t + p * (p - 1) / 2 * t ^ 2)
  have hg₂_deriv : ∀ t ∈ Set.Icc 0 u,
      HasDerivAt g₂ (-p * (p - 1) * (p - 2) * (1 - t) ^ (p - 3)) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hd := ((((hasDerivAt_id' t).const_sub 1).rpow_const (p := p - 2)
      (Or.inl h1t.ne')).sub_const 1).const_mul (p * (p - 1))
    exact hd.congr_deriv (by simp [sub_sub]; ring)
  have hg₂_bd : ∀ t ∈ Set.Icc 0 u, |-p * (p - 1) * (p - 2) * (1 - t) ^ (p - 3)| ≤ C :=
    fun t ht ↦ by
      have h1t_lo : 1 / 2 ≤ 1 - t := by linarith [ht.2]
      have h1t_hi : 1 - t ≤ 1 := by linarith [ht.1]
      have hpow_pos : 0 < (1 - t) ^ (p - 3) := Real.rpow_pos_of_pos (by linarith) _
      have hpow_le : (1 - t) ^ (p - 3) ≤ 4 := by
        rcases le_or_gt 3 p with hp3 | hp3
        · exact (Real.rpow_le_one (by linarith) h1t_hi (by linarith)).trans (by norm_num)
        · have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) h1t_lo
            (by linarith : p - 3 ≤ 0)
          have h2 : (1 / 2 : ℝ) ^ (p - 3) ≤ (1 / 2 : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
          exact h1.trans (h2.trans_eq (by norm_num))
      rw [show -p * (p - 1) * (p - 2) * (1 - t) ^ (p - 3) =
          -(p * (p - 1) * (p - 2)) * (1 - t) ^ (p - 3) by ring,
        abs_mul, abs_neg, abs_of_pos hpow_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
  have hg₂_val : ∀ v ∈ Set.Icc 0 u, |g₂ v| ≤ C * u := fun v hv ↦ by
    have hm := nonneg_mvt_abs hv.1 (fun t ht ↦ hg₂_deriv t ⟨ht.1, ht.2.trans hv.2⟩)
      (fun t ht ↦ hg₂_bd t ⟨ht.1, ht.2.trans hv.2⟩)
    rw [show g₂ 0 = 0 by simp [g₂], sub_zero] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hv.2 (by dsimp [C]; positivity))
  have hg₁_deriv : ∀ t ∈ Set.Icc 0 u, HasDerivAt g₁ (g₂ t) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hd := (((((hasDerivAt_id' t).const_sub 1).rpow_const (p := p - 1)
      (Or.inl h1t.ne')).const_mul (-p)).add_const p).sub
      ((hasDerivAt_id' t).const_mul (p * (p - 1)))
    exact hd.congr_deriv (by dsimp [g₂]; simp [sub_sub]; ring)
  have hg₁_val : ∀ w ∈ Set.Icc 0 u, |g₁ w| ≤ C * u ^ 2 := fun w hw ↦ by
    have hm := nonneg_mvt_abs hw.1 (fun t ht ↦ hg₁_deriv t ⟨ht.1, ht.2.trans hw.2⟩)
      (fun t ht ↦ hg₂_val t ⟨ht.1, ht.2.trans hw.2⟩)
    rw [show g₁ 0 = 0 by simp [g₁], sub_zero] at hm
    exact (hm.trans (mul_le_mul_of_nonneg_left hw.2
      (by dsimp [C]; positivity))).trans_eq (by ring)
  have hg₀_deriv : ∀ t ∈ Set.Icc 0 u, HasDerivAt g₀ (g₁ t) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hd := (((hasDerivAt_id' t).const_sub 1).rpow_const (p := p) (Or.inl h1t.ne')).sub
      (((hasDerivAt_id' t).const_mul p |>.const_sub 1).add
        ((hasDerivAt_pow 2 t).const_mul (p * (p - 1) / 2)))
    exact hd.congr_deriv (by dsimp [g₁]; simp; ring)
  have hm := nonneg_mvt_abs hu0 hg₀_deriv hg₁_val
  simpa only [g₀, sub_zero, one_rpow, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, sub_self, show (C * u ^ 2) * u = C * u ^ 3 by ring] using hm

/-- Uniform linear Taylor bound `|(1 + x)^η - (1 + η * x)| ≤ 4 * η * x^2` over `η ∈ (0, 1)`
and `|x| ≤ 1/2`. -/
theorem abs_one_add_rpow_sub_lin_uniform_le {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hx : |x| ≤ 1 / 2) :
    |(1 + x) ^ η - (1 + η * x)| ≤ 4 * η * x ^ 2 := by
  let h₁ : ℝ → ℝ := fun t ↦ η * ((1 + t) ^ (η - 1) - 1)
  let h₀ : ℝ → ℝ := fun t ↦ (1 + t) ^ η - (1 + η * t)
  have hsub : ∀ t ∈ Set.Icc (-|x|) |x|, |t| ≤ 1 / 2 ∧ 1 / 2 ≤ 1 + t := fun t ht ↦
    ⟨(abs_le.mpr ht).trans hx, by linarith [abs_le.mp ((abs_le.mpr ht).trans hx)]⟩
  have hh₁_deriv : ∀ t ∈ Set.Icc (-|x|) |x|,
      HasDerivAt h₁ (η * (η - 1) * (1 + t) ^ (η - 2)) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith [(hsub t ht).2]
    have hd := ((((hasDerivAt_id' t).const_add 1).rpow_const (p := η - 1)
      (Or.inl h1t.ne')).sub_const 1).const_mul η
    exact hd.congr_deriv (by simp [sub_sub]; ring)
  have hh₁_bd : ∀ t ∈ Set.Icc (-|x|) |x|, |η * (η - 1) * (1 + t) ^ (η - 2)| ≤ 4 * η :=
    fun t ht ↦ by
      have h1t := (hsub t ht).2
      have hpow_pos : 0 < (1 + t) ^ (η - 2) := Real.rpow_pos_of_pos (by linarith) _
      have hpow_le : (1 + t) ^ (η - 2) ≤ 4 :=
        (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) h1t (by linarith)).trans
          ((Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
            (by linarith : (-2 : ℝ) ≤ η - 2)).trans_eq (by norm_num))
      rw [abs_mul, abs_mul, abs_of_pos hη0, abs_of_pos hpow_pos,
        abs_of_neg (sub_neg.mpr hη1), neg_sub]
      calc η * (1 - η) * (1 + t) ^ (η - 2)
          ≤ η * 1 * 4 := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hη0.le)
            hpow_le hpow_pos.le (mul_nonneg hη0.le zero_le_one)
        _ = 4 * η := by ring
  have hh₁_val : ∀ t ∈ Set.Icc (-|x|) |x|, |h₁ t| ≤ 4 * η * |x| := fun t ht ↦ by
    have ht_abs : |t| ≤ |x| := abs_le.mpr ht
    have hm := convex_mvt_abs
      (fun u hu ↦ hh₁_deriv u ⟨by linarith [hu.1, ht_abs], by linarith [hu.2, ht_abs]⟩)
      (fun u hu ↦ hh₁_bd u ⟨by linarith [hu.1, ht_abs], by linarith [hu.2, ht_abs]⟩)
    rw [show h₁ 0 = 0 by simp [h₁], sub_zero] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left ht_abs (by positivity))
  have hh₀_deriv : ∀ t ∈ Set.Icc (-|x|) |x|, HasDerivAt h₀ (h₁ t) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith [(hsub t ht).2]
    have hd := (((hasDerivAt_id' t).const_add 1).rpow_const (p := η) (Or.inl h1t.ne')).sub
      (((hasDerivAt_id' t).const_mul η).const_add 1)
    exact hd.congr_deriv (by dsimp [h₁]; simp; ring)
  simpa only [h₀, add_zero, one_rpow, mul_zero, sub_self, sub_zero, mul_assoc, ← sq, sq_abs]
    using convex_mvt_abs hh₀_deriv hh₁_val

theorem sum_Icc_one_div_eq_harmonic (k : ℕ) :
    ∑ r ∈ Finset.Icc 1 k, (1 : ℝ) / (r : ℝ) = (harmonic k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, one_div]

theorem harmonic_sub_log_bounds {k : ℕ} (hk : 1 ≤ k) :
    0 < ∑ r ∈ Finset.Icc 1 k, (1 : ℝ) / (r : ℝ) - Real.log k ∧
      ∑ r ∈ Finset.Icc 1 k, (1 : ℝ) / (r : ℝ) - Real.log k ≤ 1 := by
  rw [sum_Icc_one_div_eq_harmonic, show (harmonic k : ℝ) - Real.log k = Real.eulerMascheroniSeq' k
    by rw [Real.eulerMascheroniSeq', ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]]
  refine ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans (Real.one_half_lt_eulerMascheroniConstant.trans
      (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' k)), ?_⟩
  simpa only [Real.eulerMascheroniSeq'_one] using Real.strictAnti_eulerMascheroniSeq'.antitone hk

theorem sum_Icc_inv_sq_le_two (k : ℕ) :
    ∑ r ∈ Finset.Icc 1 k, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 2 := by
  have hsub : ∀ n : ℕ, 1 ≤ n →
      ∑ r ∈ Finset.Icc 1 n, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := fun n hn ↦ by
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · norm_num
      · have hstep := ih (by omega)
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        have : 0 ≤ 1 / ((m : ℝ) * ((m : ℝ) + 1) ^ 2) := by positivity
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos m)]; push_cast
        linarith [show 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1) ^ 2 =
          1 / ((m : ℝ) * ((m : ℝ) + 1) ^ 2) by field_simp; ring]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · exact (hsub k (Nat.one_le_iff_ne_zero.mpr hk0)).trans (sub_le_self 2 (by positivity))

/-! ### 2. Uniform Stirling Gamma-Ratio and CE Large-k Expansions -/

private lemma abs_sub_le_div_pow (N p : ℕ) {a b M₁ M₂ : ℝ} {k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (ha : |a| ≤ M₁) (hb : |b| ≤ M₂) :
    |a - b| ≤ (N : ℝ) ^ p * (M₁ + M₂) / (k : ℝ) ^ p := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hkp : (k : ℝ) ^ p ≤ (N : ℝ) ^ p := pow_le_pow_left₀ hk_pos.le (by exact_mod_cast hkN) p
  have hM : 0 ≤ M₁ + M₂ := add_nonneg ((abs_nonneg a).trans ha) ((abs_nonneg b).trans hb)
  refine (abs_sub a b).trans ((add_le_add ha hb).trans ?_)
  rw [le_div_iff₀ (pow_pos hk_pos p), mul_comm (M₁ + M₂)]; exact mul_le_mul_of_nonneg_right hkp hM

private lemma log_Gamma_rem_one_le {w : ℝ} (hw : 1 ≤ w) :
    |Real.log (Real.Gamma w) -
        ((w - 1 / 2) * Real.log w - w + Real.log (2 * Real.pi) / 2 + 1 / (12 * w))| ≤
      1 / w ^ 3 := by
  have hst := Real.abs_log_Gamma_sub_stirling_sum_le (by positivity : 0 < w) 1
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  rw [Finset.sum_range_one] at hst; norm_num [bernoulli_two, hb4] at hst
  rw [show (1 / 6 : ℝ) / (2 * w) = 1 / (12 * w) by ring] at hst
  exact hst.trans ((div_le_div_of_nonneg_right (by norm_num) (by positivity) :
    (1 / 360 : ℝ) / w ^ 3 ≤ 1 / w ^ 3).trans_eq' (by ring))

private lemma log_Gamma_shift_err {R x : ℝ} (hx : |x| ≤ R) {k : ℕ} (hk : 2 * R + 2 ≤ (k : ℝ)) :
    |(k + x - 1 / 2) * Real.log (k + x) - (k + x) -
        (((k : ℝ) - 1 / 2) * Real.log k - k) - (x * Real.log k + (x ^ 2 - x) / (2 * k))| ≤
      (R ^ 2 + 6 * R ^ 3) / (k : ℝ) ^ 2 := by
  have hR0 : 0 ≤ R := (abs_nonneg x).trans hx; have hk_pos : (0 : ℝ) < k := by linarith
  have hxk_abs : |x / k| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hk_pos, div_le_iff₀ hk_pos]; linarith
  have hlog : Real.log ((k : ℝ) + x) = Real.log k + Real.log (1 + x / k) := by
    rw [show (k : ℝ) + x = (k : ℝ) * (1 + x / k) by field_simp,
      Real.log_mul hk_pos.ne' (by linarith [abs_le.mp hxk_abs] : (0 : ℝ) < 1 + x / k).ne']
  let rem := Real.log (1 + x / k) - (x / k - (x / k) ^ 2 / 2)
  have hrem : |rem| ≤ 2 * R ^ 3 / (k : ℝ) ^ 3 := by
    have h3 : |x / k| ^ 3 ≤ R ^ 3 / (k : ℝ) ^ 3 := by
      rw [abs_div, abs_of_pos hk_pos, div_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx 3) (by positivity)
    exact (abs_log_one_add_sub_quad_le hxk_abs).trans
      ((mul_le_mul_of_nonneg_left h3 zero_le_two).trans_eq (by ring))
  rw [hlog, show Real.log (1 + x / k) = x / k - (x / k) ^ 2 / 2 + rem by simp [rem],
    show ((k : ℝ) + x - 1 / 2) * (Real.log k + (x / k - (x / k) ^ 2 / 2 + rem)) - ((k : ℝ) + x) -
      (((k : ℝ) - 1 / 2) * Real.log k - k) - (x * Real.log k + (x ^ 2 - x) / (2 * k)) =
      (x ^ 2 - 2 * x ^ 3) / (4 * (k : ℝ) ^ 2) + ((k : ℝ) + x - 1 / 2) * rem by
      field_simp [hk_pos.ne']; ring]
  have hb1 : |(x ^ 2 - 2 * x ^ 3) / (4 * (k : ℝ) ^ 2)| ≤ (R ^ 2 + 2 * R ^ 3) / (k : ℝ) ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (k : ℝ) ^ 2)]
    have hnum : |x ^ 2 - 2 * x ^ 3| ≤ R ^ 2 + 2 * R ^ 3 := (abs_sub _ _).trans (by
      rw [abs_of_nonneg (sq_nonneg x), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
      have : x ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp hx, sq_abs x]
      linarith [pow_le_pow_left₀ (abs_nonneg x) hx 3])
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith))
  have hb2 : |((k : ℝ) + x - 1 / 2) * rem| ≤ 4 * R ^ 3 / (k : ℝ) ^ 2 := by
    have hk_bd : |(k : ℝ) + x - 1 / 2| ≤ 2 * (k : ℝ) :=
      abs_le.mpr ⟨by linarith [abs_le.mp hx], by linarith [abs_le.mp hx]⟩
    rw [abs_mul]; exact (mul_le_mul hk_bd hrem (abs_nonneg _) (by positivity)).trans_eq
      (by field_simp [hk_pos.ne']; ring)
  exact ((abs_add_le _ _).trans (add_le_add hb1 hb2)).trans_eq (by ring)

private lemma log_gamma_ratio_expansion_uniform {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → ∀ k : ℕ, 2 * R + 2 ≤ (k : ℝ) →
      |Real.log (Real.Gamma (k + a) / Real.Gamma (k + b)) -
          ((a - b) * Real.log k + (a - b) * (a + b - 1) / (2 * (k : ℝ)))| ≤
        C / (k : ℝ) ^ 2 := by
  let C : ℝ := 2 * (R ^ 2 + 6 * R ^ 3) + 8 + R
  refine ⟨C, by positivity, fun a b ha hb k hk ↦ ?_⟩; have hk_pos : (0 : ℝ) < k := by linarith
  have hka : 0 < (k : ℝ) + a := by linarith [abs_le.mp ha]
  have hkb : 0 < (k : ℝ) + b := by linarith [abs_le.mp hb]
  rw [Real.log_div (Real.Gamma_pos_of_pos hka).ne' (Real.Gamma_pos_of_pos hkb).ne']
  have h12 : |1 / (12 * ((k : ℝ) + a)) - 1 / (12 * ((k : ℝ) + b))| ≤ R / (k : ℝ) ^ 2 := by
    rw [show 1 / (12 * ((k : ℝ) + a)) - 1 / (12 * ((k : ℝ) + b)) =
        (b - a) / (12 * ((k : ℝ) + a) * ((k : ℝ) + b)) by field_simp [hka.ne', hkb.ne']; ring,
      abs_div, abs_of_pos (by positivity : 0 < 12 * ((k : ℝ) + a) * ((k : ℝ) + b))]
    exact ((div_le_div₀ (by positivity) ((abs_sub _ _).trans (add_le_add hb ha)) (by positivity)
      (by have := abs_le.mp ha; have := abs_le.mp hb; nlinarith)).trans_eq
      (by ring : (R + R) / (3 * (k : ℝ) ^ 2) = (2 / 3 * R) / (k : ℝ) ^ 2)).trans
      (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  let E : ℝ → ℝ := fun x ↦ Real.log (Real.Gamma (k + x)) -
    (((k + x - 1 / 2) * Real.log (k + x) - (k + x)) + Real.log (2 * Real.pi) / 2 +
      1 / (12 * (k + x)))
  let S : ℝ → ℝ := fun x ↦ (k + x - 1 / 2) * Real.log (k + x) - (k + x) -
    (((k : ℝ) - 1 / 2) * Real.log k - k) - (x * Real.log k + (x ^ 2 - x) / (2 * k))
  have hrem : ∀ x : ℝ, |x| ≤ R → |E x| ≤ 4 / (k : ℝ) ^ 2 := fun x hx ↦
    (log_Gamma_rem_one_le (by linarith [abs_le.mp hx])).trans (by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ) / 2)
        (by linarith [abs_le.mp hx] : (k : ℝ) / 2 ≤ k + x) 3
      have hk2 : (2 : ℝ) ≤ k := by linarith
      exact (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by nlinarith [sq_nonneg (k : ℝ)] : (k : ℝ) ^ 2 / 4 ≤ ((k : ℝ) + x) ^ 3)).trans_eq
        (by ring))
  rw [show Real.log (Real.Gamma (k + a)) - Real.log (Real.Gamma (k + b)) -
      ((a - b) * Real.log k + (a - b) * (a + b - 1) / (2 * k)) =
      (E a - E b) + (S a - S b) + (1 / (12 * (k + a)) - 1 / (12 * (k + b))) by
      dsimp [E, S]; ring]
  have htri : |(E a - E b) + (S a - S b) + (1 / (12 * (k + a)) - 1 / (12 * (k + b)))| ≤
      (|E a| + |E b|) + (|S a| + |S b|) + |1 / (12 * (k + a)) - 1 / (12 * (k + b))| := by
    linarith [abs_add_le (E a - E b + (S a - S b)) (1 / (12 * (k + a)) - 1 / (12 * (k + b))),
      abs_add_le (E a - E b) (S a - S b), abs_sub (E a) (E b), abs_sub (S a) (S b)]
  linarith [hrem a ha, hrem b hb, log_Gamma_shift_err ha hk, log_Gamma_shift_err hb hk, h12,
    show (4 / (k : ℝ) ^ 2 + 4 / (k : ℝ) ^ 2) + ((R ^ 2 + 6 * R ^ 3) / (k : ℝ) ^ 2 +
      (R ^ 2 + 6 * R ^ 3) / (k : ℝ) ^ 2) + R / (k : ℝ) ^ 2 = C / (k : ℝ) ^ 2 by dsimp [C]; ring]

/-- Uniform Stirling expansion for Gamma ratios `Γ(k + a) / Γ(k + b)` with `|a|, |b| ≤ R`
and `k ≥ 2 * R + 2`. -/
theorem gamma_ratio_expansion_uniform {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → ∀ k : ℕ, 2 * R + 2 ≤ (k : ℝ) →
      |(Real.Gamma (k + a) / Real.Gamma (k + b)) / (k : ℝ) ^ (a - b) -
          (1 + (a - b) * (a + b - 1) / (2 * (k : ℝ)))| ≤ C / (k : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁, hlog⟩ := log_gamma_ratio_expansion_uniform hR
  let M : ℝ := R * (2 * R + 1) + C₁
  refine ⟨Real.exp M * M ^ 2 + C₁, by positivity, fun a b ha hb k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by linarith
  let u : ℝ := Real.log (Real.Gamma (k + a) / Real.Gamma (k + b)) - (a - b) * Real.log k
  let lin : ℝ := (a - b) * (a + b - 1) / (2 * k)
  have h_err : |u - lin| ≤ C₁ / (k : ℝ) ^ 2 := by
    simpa only [u, lin, sub_sub] using hlog a b ha hb k hk
  have h_lin : |lin| ≤ R * (2 * R + 1) / k := by
    dsimp [lin]; rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
    have h1 : |a - b| ≤ 2 * R := (abs_sub _ _).trans (by linarith)
    have h2 : |a + b - 1| ≤ 2 * R + 1 :=
      (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (by linarith)) (by norm_num))
    exact (div_le_div_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
      (by positivity)).trans_eq (by ring)
  have hu_le : |u| ≤ M / k := by
    have hc1 := h_err.trans
      (div_le_div_of_nonneg_left hC₁.le hk_pos (by nlinarith : (k : ℝ) ≤ k ^ 2))
    rw [show u = (u - lin) + lin by ring]
    exact (abs_add_le _ _).trans ((add_le_add hc1 h_lin).trans_eq (by dsimp [M]; ring))
  have hexp_u : Real.exp u = (Real.Gamma (k + a) / Real.Gamma (k + b)) / (k : ℝ) ^ (a - b) := by
    dsimp [u]
    rw [Real.exp_sub, Real.exp_log (div_pos (Real.Gamma_pos_of_pos (by linarith [abs_le.mp ha]))
      (Real.Gamma_pos_of_pos (by linarith [abs_le.mp hb]))), Real.rpow_def_of_pos hk_pos,
      mul_comm]
  have hexp_bd : |Real.exp u - (1 + u)| ≤ Real.exp M * M ^ 2 / (k : ℝ) ^ 2 := by
    have h1 := abs_exp_sub_one_sub_id_le_of_le (by positivity)
      (hu_le.trans (div_le_self (by positivity) (by linarith)))
    have hu2 : u ^ 2 ≤ M ^ 2 / (k : ℝ) ^ 2 := by
      simpa only [sq_abs, div_pow] using pow_le_pow_left₀ (abs_nonneg u) hu_le 2
    exact h1.trans ((mul_le_mul_of_nonneg_left hu2 (exp_pos M).le).trans_eq (by ring))
  rw [← hexp_u, show Real.exp u - (1 + lin) = (Real.exp u - (1 + u)) + (u - lin) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hexp_bd h_err).trans_eq (by ring))

private lemma exists_gamma_bounds_Icc :
    ∃ G > 0, ∀ w : ℝ, 1 ≤ w → w ≤ 7 → G⁻¹ ≤ Real.Gamma w ∧ Real.Gamma w ≤ G := by
  let L := 57 + |Real.log (2 * Real.pi)| / 2
  refine ⟨Real.exp L, Real.exp_pos L, fun w hw1 hw7 ↦ ?_⟩
  have hst := Real.abs_log_Gamma_sub_stirling_sum_le (by linarith : 0 < w) 0
  simp only [Finset.range_zero, Finset.sum_empty, add_zero, mul_zero, zero_add, mul_one,
    bernoulli_two] at hst; norm_num at hst
  have h12 : (1 / 6 : ℝ) / (2 * w) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hlogw : 0 ≤ Real.log w ∧ Real.log w ≤ 7 :=
    ⟨Real.log_nonneg hw1, (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)⟩
  have hmul : |(w - 1 / 2) * Real.log w| ≤ 49 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith) hlogw.1)]; nlinarith
  have hlogg : |Real.log (Real.Gamma w)| ≤ L := by
    have h2 : |Real.log (2 * Real.pi) / 2| = |Real.log (2 * Real.pi)| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_add_le
      (Real.log (Real.Gamma w) - ((w - 1 / 2) * Real.log w - w + Real.log (2 * Real.pi) / 2))
      ((w - 1 / 2) * Real.log w - w + Real.log (2 * Real.pi) / 2)
    rw [sub_add_cancel] at htri; dsimp [L]
    linarith [hst.trans h12,
      abs_add_le ((w - 1 / 2) * Real.log w - w) (Real.log (2 * Real.pi) / 2),
      abs_sub ((w - 1 / 2) * Real.log w) w, (abs_le.mpr ⟨by linarith, hw7⟩ : |w| ≤ 7)]
  rw [← Real.exp_log (Real.Gamma_pos_of_pos (by linarith)), ← Real.exp_neg]
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp hlogg).1, Real.exp_le_exp.mpr (abs_le.mp hlogg).2⟩

private lemma gamma_div_le_sq {G a b : ℝ} (hG : 0 < G)
    (ha : G⁻¹ ≤ Real.Gamma a ∧ Real.Gamma a ≤ G)
    (hb : G⁻¹ ≤ Real.Gamma b ∧ Real.Gamma b ≤ G) : Real.Gamma a / Real.Gamma b ≤ G ^ 2 :=
  (div_le_div₀ (by positivity) ha.2 (inv_pos.mpr hG) hb.1).trans_eq (by rw [div_inv_eq_mul, sq])

/-- Uniform Stirling expansion for `B_k = k^{1-γ} Γ(k) / Γ(k + 1 - γ)` (`lem:Gamma-ratio-exp`). -/
theorem gamma_ratio_B_expansion : ∃ C > 0, ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k →
    |(k : ℝ) ^ (1 - γ) * Real.Gamma k / Real.Gamma (k + 1 - γ) -
        (1 + γ * (1 - γ) / (2 * (k : ℝ)))| ≤ C / (k : ℝ) ^ 2 := by
  obtain ⟨C₀, hC₀, hunif⟩ := gamma_ratio_expansion_uniform (by norm_num : (0 : ℝ) < 1)
  obtain ⟨G, hG, hGb⟩ := exists_gamma_bounds_Icc
  refine ⟨max C₀ ((3 : ℝ) ^ 2 * (3 * G ^ 2 + 2)), lt_max_of_lt_left hC₀, fun γ hγ k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk; rcases le_or_gt 4 k with hk4 | hk4
  · have hstep := hunif 0 (1 - γ) (by norm_num)
      (abs_le.mpr ⟨by linarith [hγ.2], by linarith [hγ.1]⟩) k (by exact_mod_cast hk4)
    rw [show (Real.Gamma (k + 0) / Real.Gamma (k + (1 - γ))) / (k : ℝ) ^ (0 - (1 - γ)) =
        (k : ℝ) ^ (1 - γ) * Real.Gamma k / Real.Gamma (k + 1 - γ) by
        rw [add_zero, zero_sub, Real.rpow_neg hk_pos.le, div_inv_eq_mul, add_sub_assoc,
          mul_comm, mul_div_assoc], show (0 - (1 - γ)) * (0 + (1 - γ) - 1) / (2 * (k : ℝ)) =
        γ * (1 - γ) / (2 * (k : ℝ)) by ring] at hstep
    exact hstep.trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hk_le3 : (k : ℝ) ≤ 3 := by exact_mod_cast (by omega : k ≤ 3)
    have hpow : (k : ℝ) ^ (1 - γ) ≤ 3 := (Real.rpow_le_rpow_of_exponent_le hk_ge1
      (by linarith [hγ.1] : 1 - γ ≤ 1)).trans (by rw [Real.rpow_one]; exact hk_le3)
    have hdiv := gamma_div_le_sq hG (hGb k hk_ge1 (by linarith))
      (hGb (k + 1 - γ) (by linarith [hγ.2]) (by linarith [hγ.1]))
    have hterm : |(k : ℝ) ^ (1 - γ) * Real.Gamma k / Real.Gamma (k + 1 - γ)| ≤ 3 * G ^ 2 := by
      rw [abs_of_pos (div_pos (mul_pos (Real.rpow_pos_of_pos hk_pos _)
        (Real.Gamma_pos_of_pos hk_pos)) (Real.Gamma_pos_of_pos (by linarith [hγ.2]))),
        mul_div_assoc]
      exact mul_le_mul hpow hdiv (div_pos (Real.Gamma_pos_of_pos hk_pos)
        (Real.Gamma_pos_of_pos (by linarith [hγ.2]))).le (by positivity)
    have hlin : |1 + γ * (1 - γ) / (2 * (k : ℝ))| ≤ 2 := abs_le.mpr
      ⟨by linarith [div_nonneg (mul_nonneg hγ.1.le (sub_nonneg.mpr hγ.2.le))
            (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))],
       by have h2 := (div_le_one (by positivity : (0 : ℝ) < 2 * k)).mpr
            (by nlinarith [hγ.1, hγ.2] : γ * (1 - γ) ≤ 2 * k); linarith⟩
    exact (abs_sub_le_div_pow 3 2 hk (by omega) hterm hlin).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- Uniform `O(1 / k)` bound for `B_k - 1` (`lem:Gamma-ratio-exp`). -/
theorem gamma_ratio_B_sub_one_le : ∃ C > 0, ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k →
    |(k : ℝ) ^ (1 - γ) * Real.Gamma k / Real.Gamma (k + 1 - γ) - 1| ≤ C / (k : ℝ) := by
  obtain ⟨C₀, hC₀, hB⟩ := gamma_ratio_B_expansion
  refine ⟨C₀ + 1 / 8, by positivity, fun γ hγ k hk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have h1 := (hB γ hγ k hk).trans
    (div_le_div_of_nonneg_left hC₀.le (by positivity) (by nlinarith : (k : ℝ) ≤ (k : ℝ) ^ 2))
  have h2 : |γ * (1 - γ) / (2 * (k : ℝ))| ≤ (1 / 8 : ℝ) / k := by
    rw [abs_of_nonneg (by have := hγ.1; have := hγ.2; positivity)]
    exact (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (γ - 1 / 2)] : γ * (1 - γ) ≤ 1 / 4)
      (by positivity)).trans_eq (by ring)
  rw [show (k : ℝ) ^ (1 - γ) * Real.Gamma k / Real.Gamma (k + 1 - γ) - 1 =
    ((k : ℝ) ^ (1 - γ) * Real.Gamma k / Real.Gamma (k + 1 - γ) -
      (1 + γ * (1 - γ) / (2 * (k : ℝ)))) + γ * (1 - γ) / (2 * (k : ℝ)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Uniform CE prefactor expansion `P_k(γ) = (1 / k) * (1 - γ^2 / k + O(1 / k^2))`
(`lem:ce-prefactor`). -/
theorem cePrefactor_expansion : ∃ C > 0, ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k →
    |(Real.Gamma k * Real.Gamma (k + 1)) / (Real.Gamma (k + 1 - γ) * Real.Gamma (k + 1 + γ)) -
        (1 / (k : ℝ)) * (1 - γ ^ 2 / (k : ℝ))| ≤ C / (k : ℝ) ^ 3 := by
  obtain ⟨C₀, hC₀, hunif⟩ := gamma_ratio_expansion_uniform (by norm_num : (0 : ℝ) < 2)
  obtain ⟨G, hG, hGb⟩ := exists_gamma_bounds_Icc
  let C_asym : ℝ := C₀ * (2 + C₀) + 2 * C₀ + 1
  refine ⟨max C_asym ((5 : ℝ) ^ 3 * (G ^ 4 + 2)), lt_max_of_lt_left (by positivity),
    fun γ hγ k hk ↦ ?_⟩
  have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; have hk_pos : (0 : ℝ) < k := by positivity
  rcases le_or_gt 6 k with hk6 | hk6
  · have hr1 := hunif 0 (1 - γ) (by norm_num)
      (abs_le.mpr ⟨by linarith [hγ.2], by linarith [hγ.1]⟩) k (by exact_mod_cast hk6)
    have hr2 := hunif 1 (1 + γ) (by norm_num)
      (abs_le.mpr ⟨by linarith [hγ.1], by linarith [hγ.2]⟩) k (by exact_mod_cast hk6)
    let u₁ := (Real.Gamma (k + 0) / Real.Gamma (k + (1 - γ))) / (k : ℝ) ^ (0 - (1 - γ))
    let u₂ := (Real.Gamma (k + 1) / Real.Gamma (k + (1 + γ))) / (k : ℝ) ^ (1 - (1 + γ))
    let l₁ := γ * (1 - γ) / (2 * (k : ℝ)); let l₂ := -(γ * (1 + γ) / (2 * (k : ℝ)))
    let e₁ := u₁ - (1 + l₁); let e₂ := u₂ - (1 + l₂)
    have hu1 : |e₁| ≤ C₀ / (k : ℝ) ^ 2 := by dsimp [e₁, u₁, l₁]; convert hr1 using 3; ring
    have hu2 : |e₂| ≤ C₀ / (k : ℝ) ^ 2 := by dsimp [e₂, u₂, l₂]; convert hr2 using 3; ring
    have hprod_eq : (Real.Gamma k * Real.Gamma (k + 1)) /
        (Real.Gamma (k + 1 - γ) * Real.Gamma (k + 1 + γ)) = (1 / (k : ℝ)) * (u₁ * u₂) := by
      have hpow : (k : ℝ) ^ (0 - (1 - γ)) * (k : ℝ) ^ (1 - (1 + γ)) = (k : ℝ)⁻¹ := by
        rw [← Real.rpow_add hk_pos, show (0 - (1 - γ)) + (1 - (1 + γ)) = -1 by ring,
          Real.rpow_neg_one]
      dsimp [u₁, u₂]; rw [add_zero, show (k : ℝ) + (1 - γ) = k + 1 - γ by ring,
        show (k : ℝ) + (1 + γ) = k + 1 + γ by ring]
      field_simp [(Real.rpow_pos_of_pos hk_pos _).ne', hk_pos.ne']
      rw [mul_assoc, hpow]; field_simp [hk_pos.ne']
    have hl1_bd : |l₁| ≤ 1 / (k : ℝ) := by
      rw [abs_of_nonneg (by dsimp [l₁]; have := hγ.1; have := hγ.2; positivity)]
      exact (div_le_div_of_nonneg_right (by nlinarith [hγ.1, hγ.2] : γ * (1 - γ) ≤ 2)
        (by positivity)).trans_eq (by ring)
    have hl2_bd : |l₂| ≤ 1 / (k : ℝ) := by
      rw [show |l₂| = γ * (1 + γ) / (2 * (k : ℝ)) by
        dsimp [l₂]; rw [abs_neg, abs_of_nonneg (by have := hγ.1; have := hγ.2; positivity)]]
      exact (div_le_div_of_nonneg_right (by nlinarith [hγ.1, hγ.2] : γ * (1 + γ) ≤ 2)
        (by positivity)).trans_eq (by ring)
    have h1l : ∀ l : ℝ, |l| ≤ 1 / (k : ℝ) → |1 + l| ≤ 2 := fun l hl ↦ (abs_add_le 1 l).trans
      (by rw [abs_one]; linarith [hl.trans ((div_le_one hk_pos).mpr hk_ge1)])
    have hu2_bd : |u₂| ≤ 2 + C₀ := by
      rw [show u₂ = 1 + l₂ + e₂ by dsimp [e₂]; ring]
      exact (abs_add_le _ _).trans
        (add_le_add (h1l l₂ hl2_bd) (hu2.trans (div_le_self hC₀.le (by nlinarith))))
    have hbd_prod : |u₁ * u₂ - (1 - γ ^ 2 / (k : ℝ))| ≤ C_asym / (k : ℝ) ^ 2 := by
      rw [show u₁ * u₂ - (1 - γ ^ 2 / (k : ℝ)) = e₁ * u₂ + (1 + l₁) * e₂ + l₁ * l₂ by
        rw [show u₁ = 1 + l₁ + e₁ by dsimp [e₁]; ring,
          show u₂ = 1 + l₂ + e₂ by dsimp [e₂]; ring]; dsimp [l₁, l₂]; ring]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      exact (add_le_add (add_le_add (mul_le_mul hu1 hu2_bd (abs_nonneg _) (by positivity))
        (mul_le_mul (h1l l₁ hl1_bd) hu2 (abs_nonneg _) zero_le_two))
        (mul_le_mul hl1_bd hl2_bd (abs_nonneg _) (by positivity))).trans_eq
        (by dsimp [C_asym]; ring)
    rw [hprod_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (k : ℝ))]
    exact (mul_le_mul_of_nonneg_left hbd_prod (by positivity)).trans
      ((by ring : (1 / (k : ℝ)) * (C_asym / (k : ℝ) ^ 2) = C_asym / (k : ℝ) ^ 3) ▸
        div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hk_le5 : (k : ℝ) ≤ 5 := by exact_mod_cast (by omega : k ≤ 5)
    have hP_bd : |(Real.Gamma k * Real.Gamma (k + 1)) /
        (Real.Gamma (k + 1 - γ) * Real.Gamma (k + 1 + γ))| ≤ G ^ 4 := by
      have h1 := gamma_div_le_sq hG (hGb k hk_ge1 (by linarith))
        (hGb (k + 1 - γ) (by linarith [hγ.2]) (by linarith [hγ.1]))
      have h2 := gamma_div_le_sq hG (hGb (k + 1) (by linarith) (by linarith))
        (hGb (k + 1 + γ) (by linarith [hγ.1]) (by linarith [hγ.2]))
      rw [abs_of_pos (div_pos (mul_pos (Real.Gamma_pos_of_pos hk_pos)
          (Real.Gamma_pos_of_pos (by linarith))) (mul_pos
          (Real.Gamma_pos_of_pos (by linarith [hγ.2]))
          (Real.Gamma_pos_of_pos (by linarith [hγ.1])))), ← div_mul_div_comm]
      exact (mul_le_mul h1 h2 (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        (Real.Gamma_pos_of_pos (by linarith [hγ.1])).le) (by positivity)).trans_eq (by ring)
    have hlin_bd : |(1 / (k : ℝ)) * (1 - γ ^ 2 / (k : ℝ))| ≤ 2 := by
      have h1 : 0 ≤ 1 - γ ^ 2 / (k : ℝ) :=
        sub_nonneg.mpr ((div_le_one hk_pos).mpr (by nlinarith [hγ.1, hγ.2]))
      rw [abs_of_nonneg (mul_nonneg (by positivity) h1)]
      nlinarith [(div_le_one hk_pos).mpr hk_ge1, sub_le_self 1 (by positivity : 0 ≤ γ ^ 2 / k)]
    exact (abs_sub_le_div_pow 5 3 hk (by omega) hP_bd hlin_bd).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Uniform CE summand expansion on `|γ'| ≤ 1` and `k ≥ 4`. -/
theorem ceSummand_expansion_large : ∃ C > 0, ∀ γ' : ℝ, |γ'| ≤ 1 → ∀ k : ℕ, 4 ≤ k →
    |(Real.Gamma (k + γ') / Real.Gamma (k + 1)) * (k : ℝ) ^ (1 - γ') -
        (1 - γ' * (1 - γ') / (2 * (k : ℝ)))| ≤ C / (k : ℝ) ^ 2 := by
  obtain ⟨C₀, hC₀, hunif⟩ := gamma_ratio_expansion_uniform (by norm_num : (0 : ℝ) < 1)
  refine ⟨C₀, hC₀, fun γ' hγ' k hk ↦ ?_⟩
  have hstep := hunif γ' 1 hγ' (by norm_num) k (by exact_mod_cast hk)
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [show (Real.Gamma (k + γ') / Real.Gamma (k + 1)) / (k : ℝ) ^ (γ' - 1) =
      (Real.Gamma (k + γ') / Real.Gamma (k + 1)) * (k : ℝ) ^ (1 - γ') by
      rw [show γ' - 1 = -(1 - γ') by ring, Real.rpow_neg hk_pos.le, div_inv_eq_mul],
    show (γ' - 1) * (γ' + 1 - 1) / (2 * (k : ℝ)) = -(γ' * (1 - γ') / (2 * (k : ℝ))) by ring,
    ← sub_eq_add_neg] at hstep
  exact hstep

/-- Uniform CE summand expansion `a_r(γ) = 1 - γ(1-γ)/(2r) + O(1/r^2)`
(`lem:ce-summand-expansion`). -/
theorem ceSummand_expansion : ∃ C > 0, ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ r : ℕ, 1 ≤ r →
    |(Real.Gamma (r + γ) / Real.Gamma (r + 1)) * (r : ℝ) ^ (1 - γ) -
        (1 - γ * (1 - γ) / (2 * (r : ℝ)))| ≤ C / (r : ℝ) ^ 2 := by
  obtain ⟨C₀, hC₀, hunif⟩ := ceSummand_expansion_large
  obtain ⟨G, hG, hGb⟩ := exists_gamma_bounds_Icc
  refine ⟨max C₀ ((3 : ℝ) ^ 2 * (3 * G ^ 2 + 1)), lt_max_of_lt_left hC₀, fun γ hγ r hr ↦ ?_⟩
  rcases le_or_gt 4 r with hr4 | hr4
  · exact (hunif γ (abs_le.mpr ⟨by linarith [hγ.1], by linarith [hγ.2]⟩) r hr4).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have hr_ge1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
    have hr_le3 : (r : ℝ) ≤ 3 := by exact_mod_cast (by omega : r ≤ 3)
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hpow : (r : ℝ) ^ (1 - γ) ≤ 3 :=
      (Real.rpow_le_rpow_of_exponent_le hr_ge1 (by linarith [hγ.1] : 1 - γ ≤ 1)).trans
        (by rw [Real.rpow_one]; exact hr_le3)
    have ha_bd : |(Real.Gamma (r + γ) / Real.Gamma (r + 1)) * (r : ℝ) ^ (1 - γ)| ≤ 3 * G ^ 2 := by
      rw [abs_of_pos (mul_pos (div_pos (Real.Gamma_pos_of_pos (by linarith [hγ.1]))
        (Real.Gamma_pos_of_pos (by linarith))) (Real.rpow_pos_of_pos hr_pos _))]
      have hdiv := gamma_div_le_sq hG (hGb (r + γ) (by linarith [hγ.1]) (by linarith [hγ.2]))
        (hGb (r + 1) (by linarith) (by linarith))
      nlinarith [Real.rpow_pos_of_pos hr_pos (1 - γ)]
    have hlin : |1 - γ * (1 - γ) / (2 * (r : ℝ))| ≤ 1 := abs_le.mpr
      ⟨by have h2 := (div_le_one (by positivity : (0 : ℝ) < 2 * r)).mpr
            (by nlinarith [hγ.1, hγ.2] : γ * (1 - γ) ≤ 2 * r); linarith,
       sub_le_self 1 (by have := hγ.1; have := hγ.2; positivity)⟩
    exact (abs_sub_le_div_pow 3 2 hr (by omega) ha_bd hlin).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- Uniform expansion of the CE partial sum `S_k(γ) = k - (γ(1-γ)/2) log k + O(1)`
(`lem:ce-sum-expansion`). -/
theorem ceSum_expansion : ∃ C > 0, ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k →
    |∑ r ∈ Finset.Icc 1 k, (Real.Gamma (r + γ) / Real.Gamma (r + 1)) * (r : ℝ) ^ (1 - γ) -
        ((k : ℝ) - (γ * (1 - γ) / 2) * Real.log k)| ≤ C := by
  obtain ⟨C₀, hC₀, hsum⟩ := ceSummand_expansion
  refine ⟨2 * C₀ + 1 / 8, by positivity, fun γ hγ k hk ↦ ?_⟩
  let a : ℕ → ℝ := fun r ↦ (Real.Gamma (r + γ) / Real.Gamma (r + 1)) * (r : ℝ) ^ (1 - γ)
  let b : ℕ → ℝ := fun r ↦ a r - (1 - γ * (1 - γ) / (2 * (r : ℝ)))
  have hrew : ∑ r ∈ Finset.Icc 1 k, a r - ((k : ℝ) - (γ * (1 - γ) / 2) * Real.log k) =
      ∑ r ∈ Finset.Icc 1 k, b r -
        (γ * (1 - γ) / 2) * (∑ r ∈ Finset.Icc 1 k, (1 : ℝ) / (r : ℝ) - Real.log k) := by
    have hharm : ∑ r ∈ Finset.Icc 1 k, γ * (1 - γ) / (2 * (r : ℝ)) =
        (γ * (1 - γ) / 2) * ∑ r ∈ Finset.Icc 1 k, (1 : ℝ) / (r : ℝ) := by
      simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    simp only [b, Finset.sum_sub_distrib,
      show ∑ _r ∈ Finset.Icc 1 k, (1 : ℝ) = k by simp [Nat.card_Icc], hharm]; ring
  have hb_sum : |∑ r ∈ Finset.Icc 1 k, b r| ≤ 2 * C₀ := (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun r hr ↦ hsum γ hγ r (Finset.mem_Icc.mp hr).1).trans (by
        rw [show ∑ r ∈ Finset.Icc 1 k, C₀ / (r : ℝ) ^ 2 =
          C₀ * ∑ r ∈ Finset.Icc 1 k, (1 : ℝ) / (r : ℝ) ^ 2 by
          simp only [Finset.mul_sum, mul_one_div]]
        exact (mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_two k) hC₀.le).trans_eq (by ring)))
  have hh_bd : |(γ * (1 - γ) / 2) * (∑ r ∈ Finset.Icc 1 k, (1 : ℝ) / (r : ℝ) - Real.log k)| ≤
      1 / 8 := by
    have hh := harmonic_sub_log_bounds hk
    have hq : 0 ≤ γ * (1 - γ) / 2 ∧ γ * (1 - γ) / 2 ≤ 1 / 8 :=
      ⟨by have := hγ.1; have := hγ.2; positivity, by nlinarith [sq_nonneg (γ - 1 / 2)]⟩
    rw [abs_of_nonneg (mul_nonneg hq.1 hh.1.le)]; nlinarith
  rw [hrew]; exact (abs_sub _ _).trans (add_le_add hb_sum hh_bd)

/-- Uniform large-`k` asymptotic expansion of the CE competitive ratio (`prop:ce-large-k`). -/
theorem ceFormula_large_k : ∃ M' : ℝ, ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k →
    |ceFormula γ k - (1 - γ * (1 - γ) / 2 * (Real.log k / k))| ≤ M' / k := by
  obtain ⟨C_P, hCP, hP⟩ := cePrefactor_expansion; obtain ⟨C_S, hCS, hS⟩ := ceSum_expansion
  let C₁ : ℝ := C_P + 1; let M' : ℝ := C_S + C₁ * (9 / 8 + C_S); refine ⟨M', fun γ hγ k hk ↦ ?_⟩
  have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; have hk_pos : (0 : ℝ) < k := by positivity
  let P : ℝ := (Real.Gamma k * Real.Gamma (k + 1)) /
    (Real.Gamma (k + 1 - γ) * Real.Gamma (k + 1 + γ))
  let S : ℝ := ∑ r ∈ Finset.Icc 1 k, (Real.Gamma (r + γ) / Real.Gamma (r + 1)) * (r : ℝ) ^ (1 - γ)
  let c : ℝ := γ * (1 - γ) / 2; have hP_bd : |P - 1 / (k : ℝ)| ≤ C₁ / (k : ℝ) ^ 2 := by
    have h1 := (hP γ hγ k hk).trans (div_le_div_of_nonneg_left hCP.le (by positivity)
      (by nlinarith [sq_nonneg (k : ℝ)] : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3))
    have h2 : |-(γ ^ 2 / (k : ℝ) ^ 2)| ≤ 1 / (k : ℝ) ^ 2 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (by nlinarith [hγ.1, hγ.2]) (sq_nonneg _)
    rw [show P - 1 / (k : ℝ) =
      (P - (1 / (k : ℝ)) * (1 - γ ^ 2 / (k : ℝ))) + -(γ ^ 2 / (k : ℝ) ^ 2) by ring]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [C₁]; ring))
  have hS_bd : |S| ≤ (9 / 8 + C_S) * k := by
    have hlog_bd : Real.log k ≤ k := (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
    have hc_bd : 0 ≤ c ∧ c ≤ 1 / 8 := ⟨by dsimp [c]; have := hγ.1; have := hγ.2; positivity,
       by dsimp [c]; nlinarith [sq_nonneg (γ - 1 / 2)]⟩
    have htri := abs_add_le (S - ((k : ℝ) - c * Real.log k)) ((k : ℝ) - c * Real.log k)
    rw [sub_add_cancel] at htri
    nlinarith [hS γ hγ k hk, hCS.le, Real.log_nonneg hk_ge1,
      show |(k : ℝ) - c * Real.log k| ≤ (9 / 8 : ℝ) * k from
        abs_le.mpr ⟨by nlinarith [Real.log_nonneg hk_ge1], by nlinarith [Real.log_nonneg hk_ge1]⟩]
  rw [show ceFormula γ k - (1 - γ * (1 - γ) / 2 * (Real.log k / k)) =
      (P - 1 / (k : ℝ)) * S + (1 / (k : ℝ)) * (S - ((k : ℝ) - c * Real.log k)) by
      rw [ceFormula_def]; dsimp [P, S, c]; field_simp [hk_pos.ne']; ring]
  have htri : |(P - 1 / (k : ℝ)) * S + (1 / (k : ℝ)) * (S - ((k : ℝ) - c * Real.log k))| ≤
      |P - 1 / (k : ℝ)| * |S| + (1 / (k : ℝ)) * |S - ((k : ℝ) - c * Real.log k)| := by
    simpa only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (k : ℝ))] using
      abs_add_le ((P - 1 / (k : ℝ)) * S) ((1 / (k : ℝ)) * (S - ((k : ℝ) - c * Real.log k)))
  exact (htri.trans (add_le_add (mul_le_mul hP_bd hS_bd (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left (hS γ hγ k hk) (by positivity)))).trans_eq
    (by dsimp [M']; field_simp [hk_pos.ne']; ring)

end Papers.arxiv_2602_18756
