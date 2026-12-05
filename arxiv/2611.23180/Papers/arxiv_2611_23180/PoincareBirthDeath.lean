module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blachar, Jonathan Hermon, Justin Salez,
   "Cutoff on abelian groups", arXiv:2611.23180, https://arxiv.org/abs/2611.23180. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Birth-Death Poincaré Inequality and Logarithmic Weight Function

This module defines the logarithmic weight function $\phi$, its perspective `phiWeight`, the
Poisson Poincaré rate $\psi$, and establishes the weighted Poincaré inequality for attractive
birth–death chains on intervals of `ℤ`.

## Main declarations

* `ProbabilityTheory.phi`, `ProbabilityTheory.phiWeight`, `ProbabilityTheory.psiPoincare`:
  the logarithmic weight function $\phi(u) = (u - 1 - \log u)/\log^2 u$, its perspective
  $w(u, v) = u\phi(v/u)$, and the Poisson Poincaré rate $\psi(t) = 550 t \max(1, \log(1/t))$.
* `ProbabilityTheory.bdMinRate`, `ProbabilityTheory.birthDeath_poincare_ennreal`,
  `ProbabilityTheory.birthDeath_poincare_real`: Poincaré inequality for irreducible attractive
  birth–death chains on intervals of `ℤ`.

## Source correspondence

* `draft.tex` (`arXiv:2611.23180v1`):
  * Weight definitions (`\label{def:weight}`, `\label{superadd}`): `ProbabilityTheory.phi`,
    `ProbabilityTheory.phiWeight`, `ProbabilityTheory.phiWeight_sum_le`,
    `ProbabilityTheory.phiWeight_tsum_le`, `ProbabilityTheory.psiPoincare`.
  * Lemma 1 (`\label{pr:BDC}`): `ProbabilityTheory.bdMinRate`,
    `ProbabilityTheory.birthDeath_poincare_ennreal`,
    `ProbabilityTheory.birthDeath_poincare_real`.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators

open ProbabilityTheory

namespace Papers.arxiv_2611_23180

/-! ### 1. The Weight Function `phi`, Perspective `phiWeight`, and Rate `psiPoincare` -/

section Phi

/-- The logarithmic weight function $\phi(u) = \frac{u - 1 - \log u}{(\log u)^2}$ for $u \neq 1$,
extended continuously by $\phi(1) = 1/2$. -/
noncomputable def phi (u : ℝ) : ℝ :=
  if u = 1 then 1 / 2 else (u - 1 - Real.log u) / (Real.log u) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.phi`. -/
lemma phi_def (u : ℝ) :
    phi u = if u = 1 then 1 / 2 else (u - 1 - Real.log u) / (Real.log u) ^ 2 := rfl

/-- Evaluation of `ProbabilityTheory.phi` at `1`. -/
@[simp, grind =]
lemma phi_one : phi 1 = 1 / 2 := by simp [phi]

/-- Evaluation of `ProbabilityTheory.phi` at `0`. -/
@[simp, grind =]
lemma phi_zero : phi 0 = 0 := by simp [phi]

/-- Integral representation $\phi(u) = \int_0^1 (1 - s) u^s \, \mathrm{d}s$ for $u > 0$. -/
theorem phi_eq_integral_one_sub_mul_rpow {u : ℝ} (hu : 0 < u) :
    phi u = ∫ s in (0 : ℝ)..1, (1 - s) * u ^ s := by
  by_cases hu1 : u = 1
  · subst hu1
    simp only [phi_one, Real.one_rpow, mul_one]
    have h1 : ∫ s in (0 : ℝ)..1, (1 - s) = (1 : ℝ) - (1 ^ 2 - 0 ^ 2) / 2 := by
      rw [intervalIntegral.integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun s ↦ s)
          intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
        intervalIntegral.integral_const, integral_id]
      norm_num
    linarith
  · have hL : Real.log u ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hu hu1
    set L := Real.log u
    let F : ℝ → ℝ := fun s ↦ ((1 - s) / L + 1 / L ^ 2) * u ^ s
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F ((1 - s) * u ^ s) s := by
      intro s _
      have h1 : HasDerivAt (fun s ↦ (1 - s) / L + 1 / L ^ 2) (-1 / L) s := by
        simpa using ((((hasDerivAt_id s).const_sub 1).div_const L).add_const (1 / L ^ 2))
      have h2 : HasDerivAt (fun s ↦ u ^ s) (u ^ s * L) s := by
        have hexp := ((hasDerivAt_id s).mul_const L).exp
        simpa [Real.rpow_def_of_pos hu, L, mul_comm] using hexp
      have hmul := h1.mul h2
      convert hmul using 1
      field_simp
      ring
    have hint : IntervalIntegrable (fun s ↦ (1 - s) * u ^ s) volume 0 1 :=
      (Continuous.mul (continuous_const.sub continuous_id)
        (Real.continuous_const_rpow hu.ne')).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, sub_self, zero_div, zero_add, Real.rpow_one, sub_zero, Real.rpow_zero, mul_one]
    simp only [phi, hu1, ↓reduceIte]
    change (u - 1 - L) / L ^ 2 = (1 / L ^ 2) * u - (1 / L + 1 / L ^ 2)
    field_simp
    ring

/-- Positivity of `ProbabilityTheory.phi` on `(0, ∞)`. -/
theorem phi_pos {u : ℝ} (hu : 0 < u) : 0 < phi u := by
  rw [phi_eq_integral_one_sub_mul_rpow hu]
  refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨1 / 2, by norm_num, ?_⟩
  · exact (Continuous.mul (continuous_const.sub continuous_id)
      (Real.continuous_const_rpow hu.ne')).continuousOn
  · intro s hs
    exact mul_nonneg (sub_nonneg.mpr hs.2) (Real.rpow_nonneg hu.le s)
  · exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hu _)

/-- Strict monotonicity of `ProbabilityTheory.phi` on `(0, ∞)`. -/
theorem strictMonoOn_phi : StrictMonoOn phi (Set.Ioi 0) := by
  intro u hu v hv huv
  rw [phi_eq_integral_one_sub_mul_rpow hu, phi_eq_integral_one_sub_mul_rpow hv]
  have hcu : ContinuousOn (fun s ↦ (1 - s) * u ^ s) (Set.Icc 0 1) :=
    (Continuous.mul (continuous_const.sub continuous_id)
      (Real.continuous_const_rpow hu.ne')).continuousOn
  have hcv : ContinuousOn (fun s ↦ (1 - s) * v ^ s) (Set.Icc 0 1) :=
    (Continuous.mul (continuous_const.sub continuous_id)
      (Real.continuous_const_rpow hv.ne')).continuousOn
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one hcu hcv ?_ ⟨1 / 2, ?_, ?_⟩
  · intro s hs
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hu.le huv.le hs.1.le) (sub_nonneg.mpr hs.2)
  · constructor <;> norm_num
  · exact mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow hu.le huv (by norm_num)) (by norm_num)

/-- Concavity of `ProbabilityTheory.phi` on `(0, ∞)`. -/
theorem concaveOn_phi : ConcaveOn ℝ (Set.Ioi 0) phi := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : 0 < a * x + b * y := by
    rcases (eq_or_lt_of_le ha) with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simpa using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  simp only [smul_eq_mul]
  rw [phi_eq_integral_one_sub_mul_rpow hx, phi_eq_integral_one_sub_mul_rpow hy,
    phi_eq_integral_one_sub_mul_rpow hxy]
  have hintx : IntervalIntegrable (fun s ↦ (1 - s) * x ^ s) volume 0 1 :=
    (Continuous.mul (continuous_const.sub continuous_id)
      (Real.continuous_const_rpow hx.ne')).intervalIntegrable 0 1
  have hinty : IntervalIntegrable (fun s ↦ (1 - s) * y ^ s) volume 0 1 :=
    (Continuous.mul (continuous_const.sub continuous_id)
      (Real.continuous_const_rpow hy.ne')).intervalIntegrable 0 1
  have hintxy : IntervalIntegrable (fun s ↦ (1 - s) * (a * x + b * y) ^ s) volume 0 1 :=
    (Continuous.mul (continuous_const.sub continuous_id)
      (Real.continuous_const_rpow hxy.ne')).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hintx.const_mul a) (hinty.const_mul b)]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((hintx.const_mul a).add (hinty.const_mul b)) hintxy fun s hs ↦ ?_
  have hconc := (Real.concaveOn_rpow hs.1 hs.2).2 hx.le hy.le ha hb hab
  simp only [smul_eq_mul] at hconc ⊢
  calc a * ((1 - s) * x ^ s) + b * ((1 - s) * y ^ s)
      = (1 - s) * (a * x ^ s + b * y ^ s) := by ring
    _ ≤ (1 - s) * (a * x + b * y) ^ s :=
        mul_le_mul_of_nonneg_left hconc (sub_nonneg.mpr hs.2)

/-- Antitonicity of `u ↦ phi u / u` on `(0, ∞)`. -/
theorem antitoneOn_phi_div : AntitoneOn (fun u ↦ phi u / u) (Set.Ioi 0) := by
  intro u hu v hv huv
  simp only
  rw [phi_eq_integral_one_sub_mul_rpow hu, phi_eq_integral_one_sub_mul_rpow hv,
    div_eq_inv_mul, div_eq_inv_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  have hintu : IntervalIntegrable (fun s ↦ u⁻¹ * ((1 - s) * u ^ s)) volume 0 1 :=
    ((Continuous.mul (continuous_const.sub continuous_id)
      (Real.continuous_const_rpow hu.ne')).const_mul u⁻¹).intervalIntegrable 0 1
  have hintv : IntervalIntegrable (fun s ↦ v⁻¹ * ((1 - s) * v ^ s)) volume 0 1 :=
    ((Continuous.mul (continuous_const.sub continuous_id)
      (Real.continuous_const_rpow hv.ne')).const_mul v⁻¹).intervalIntegrable 0 1
  refine intervalIntegral.integral_mono_on zero_le_one hintv hintu fun s hs ↦ ?_
  have hpu : u⁻¹ * ((1 - s) * u ^ s) = (1 - s) * u ^ (s - 1) := by
    rw [Real.rpow_sub hu, Real.rpow_one]
    ring
  have hpv : v⁻¹ * ((1 - s) * v ^ s) = (1 - s) * v ^ (s - 1) := by
    rw [Real.rpow_sub hv, Real.rpow_one]
    ring
  rw [hpu, hpv]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hu huv (sub_nonpos.mpr hs.2)) (sub_nonneg.mpr hs.2)

/-- Right limit $\lim_{u \to 0^+} \phi(u) = 0$. -/
theorem tendsto_phi_zero_right : Tendsto phi (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0 : ℝ))
    (h := fun u ↦ -1 / Real.log u) tendsto_const_nhds ?_ ?_ ?_
  · have hlog : Tendsto (fun u : ℝ ↦ Real.log u) (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
    simpa using tendsto_const_nhds.div_atBot hlog
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (phi_pos hu).le
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with u hu
    have hu1 : u ≠ 1 := hu.2.ne
    have hlog_neg : Real.log u < 0 := Real.log_neg hu.1 hu.2
    simp only [phi, hu1, ↓reduceIte]
    rw [show (-1 : ℝ) / Real.log u = 1 / (-Real.log u) by ring,
      div_le_div_iff₀ (sq_pos_of_neg hlog_neg) (neg_pos.mpr hlog_neg)]
    nlinarith [hu.1, hu.2]

/-- Continuity of `ProbabilityTheory.phi` on `(0, ∞)`. -/
theorem continuousOn_phi : ContinuousOn phi (Set.Ioi 0) :=
  concaveOn_phi.continuousOn isOpen_Ioi

/-- Continuity of `ProbabilityTheory.phi` on `[0, ∞)`. -/
theorem continuousOn_phi_Ici : ContinuousOn phi (Set.Ici 0) := by
  intro u hu
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have h1 : 𝓝[Set.Ici (0 : ℝ)] 0 = pure (0 : ℝ) ⊔ 𝓝[>] 0 := by
      rw [← Set.insert_Ioi, nhdsWithin_insert]
    rw [ContinuousWithinAt, h1, tendsto_sup]
    exact ⟨by simpa [phi_zero] using tendsto_pure_nhds phi 0,
      by simpa [phi_zero] using tendsto_phi_zero_right⟩
  · exact (continuousOn_phi.continuousAt (isOpen_Ioi.mem_nhds hu_pos)).continuousWithinAt

/-- Concavity of `ProbabilityTheory.phi` on `[0, ∞)`. -/
theorem concaveOn_phi_Ici : ConcaveOn ℝ (Set.Ici 0) phi := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [smul_eq_mul, phi_zero, mul_zero, zero_add]
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [zero_mul, phi_zero, le_rfl]
    · rcases eq_or_lt_of_le hy with rfl | hy_pos
      · simp
      · have hy' : b * y ∈ Set.Ioi 0 := mul_pos hb_pos hy_pos
        have hanti := antitoneOn_phi_div hy' hy_pos (by nlinarith)
        dsimp only at hanti
        rw [div_le_div_iff₀ hy_pos hy'] at hanti
        nlinarith [hy_pos]
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp only [smul_eq_mul, phi_zero, mul_zero, add_zero]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp
      · have hx' : a * x ∈ Set.Ioi 0 := mul_pos ha_pos hx_pos
        have hanti := antitoneOn_phi_div hx' hx_pos (by nlinarith)
        dsimp only at hanti
        rw [div_le_div_iff₀ hx_pos hx'] at hanti
        nlinarith [hx_pos]
    · exact concaveOn_phi.2 hx_pos hy_pos ha hb hab

/-- Monotonicity of `ProbabilityTheory.phi` on `[0, ∞)`. -/
theorem monotoneOn_phi_Ici : MonotoneOn phi (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · rfl
    · simpa [phi_zero] using (phi_pos hy_pos).le
  · exact strictMonoOn_phi.monotoneOn hx_pos (hx_pos.trans_le hxy) hxy

/-- Evaluation of `ProbabilityTheory.phi` at `exp (-1)`. -/
@[simp, grind =]
lemma phi_exp_neg_one : phi (Real.exp (-1)) = Real.exp (-1) := by
  have hne : Real.exp (-1) ≠ 1 := (Real.exp_lt_one_iff.mpr (by norm_num)).ne
  simp only [phi, hne, ↓reduceIte, Real.log_exp]
  ring

/-- Lower bound $\phi(u) \ge \frac{1}{3 \log(1/u)}$ for $0 < u \le e^{-1}$. -/
theorem phi_ge_one_div_three_log {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ Real.exp (-1)) :
    1 / (3 * Real.log (1 / u)) ≤ phi u := by
  have hue : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hu_lt : u < 1 := hu1.trans_lt hue
  have hne : u ≠ 1 := hu_lt.ne
  have hlog_neg : Real.log u < 0 := Real.log_neg hu0 hu_lt
  have hlog_inv : Real.log (1 / u) = -Real.log u := by simp
  have hpos : 0 < -Real.log u := neg_pos.mpr hlog_neg
  have hg_anti : AntitoneOn (fun t : ℝ ↦ -2 * Real.log t + 3 * t) (Set.Ioc 0 (Real.exp (-1))) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 (Real.exp (-1))) ?_ ?_ ?_
    · refine ContinuousOn.add ?_ (continuous_const.mul continuous_id).continuousOn
      exact continuousOn_const.mul (Real.continuousOn_log.mono fun t (ht : t ∈ Set.Ioc 0 _) ↦
        ht.1.ne')
    · refine DifferentiableOn.add ?_
        ((differentiable_const _ |>.mul differentiable_id).differentiableOn)
      exact (differentiableOn_const _).mul (Real.differentiableOn_log.mono fun t ht ↦
        (Set.mem_Ioc.mp (interior_subset ht)).1.ne')
    · intro t ht
      rw [interior_Ioc] at ht
      have ht_pos : 0 < t := ht.1
      have hd : HasDerivAt (fun x : ℝ ↦ -2 * Real.log x + 3 * x) (-2 / t + 3) t := by
        have h1 := (Real.hasDerivAt_log ht_pos.ne').const_mul (-2)
        have h2 := (hasDerivAt_id t).const_mul (3 : ℝ)
        simpa [div_eq_mul_inv, Pi.add_def] using h1.add h2
      rw [hd.deriv]
      have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have ht_bound : t < 2 / 3 := by
        have h1 : Real.exp (-1) < 1 / 2 := by
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
          linarith
        linarith [ht.2]
      rw [div_add', div_nonpos_iff]
      · right; exact ⟨by linarith, ht_pos.le⟩
      · exact ht_pos.ne'
  have hg_val : (3 : ℝ) ≤ -2 * Real.log u + 3 * u := by
    have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h_exp_neg : 1 / 3 < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos 1) he3
    have h_at_exp : (3 : ℝ) ≤ -2 * Real.log (Real.exp (-1)) + 3 * Real.exp (-1) := by
      rw [Real.log_exp]
      linarith
    exact h_at_exp.trans (hg_anti ⟨hu0, hu1⟩ ⟨Real.exp_pos (-1), le_rfl⟩ hu1)
  simp only [phi, hne, ↓reduceIte]
  rw [hlog_inv, div_le_div_iff₀ (mul_pos (by norm_num) hpos) (sq_pos_of_neg hlog_neg)]
  have hsq : (Real.log u) ^ 2 = (-Real.log u) * (-Real.log u) := by ring
  rw [hsq]
  nlinarith [hpos]

/-- Lower bound $\phi(u) \ge e^{-1}$ for $e^{-1} \le u < 1$. -/
theorem phi_ge_exp_neg_one {u : ℝ} (hu : Real.exp (-1) ≤ u) :
    Real.exp (-1) ≤ phi u := by
  rw [← phi_exp_neg_one]
  exact strictMonoOn_phi.monotoneOn (Real.exp_pos (-1)) ((Real.exp_pos (-1)).trans_le hu) hu

end Phi

section PhiWeight

/-- The perspective weight $w(u, v) = u \, \phi(v / u)$ for $u \neq 0$, and $0$ when $u = 0$. -/
noncomputable def phiWeight (u v : ℝ) : ℝ :=
  if u = 0 then 0 else u * phi (v / u)

/-- Definitional unfolding of `ProbabilityTheory.phiWeight`. -/
lemma phiWeight_def (u v : ℝ) :
    phiWeight u v = if u = 0 then 0 else u * phi (v / u) := rfl

/-- Evaluation of `ProbabilityTheory.phiWeight` when the first argument is zero. -/
@[simp, grind =]
lemma phiWeight_zero_left (v : ℝ) : phiWeight 0 v = 0 := by simp [phiWeight]

/-- Evaluation of `ProbabilityTheory.phiWeight` when the second argument is zero. -/
@[simp, grind =]
lemma phiWeight_zero_right (u : ℝ) : phiWeight u 0 = 0 := by
  by_cases hu : u = 0 <;> simp [phiWeight, hu]

/-- Evaluation of `ProbabilityTheory.phiWeight` when the first argument is nonzero. -/
lemma phiWeight_apply {u : ℝ} (hu : u ≠ 0) (v : ℝ) :
    phiWeight u v = u * phi (v / u) := by
  simp [phiWeight, hu]

/-- Nonnegativity of `ProbabilityTheory.phiWeight` on $[0, \infty)^2$. -/
lemma phiWeight_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ phiWeight u v := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · rw [phiWeight_apply hu_pos.ne']
    rcases eq_or_lt_of_le hv with rfl | hv_pos
    · simp
    · exact mul_nonneg hu_pos.le (phi_pos (div_pos hv_pos hu_pos)).le

/-- Positive homogeneity `phiWeight (c * u) (c * v) = c * phiWeight u v` for `0 ≤ c`. -/
lemma phiWeight_mul_left {c : ℝ} (hc : 0 ≤ c) (u v : ℝ) :
    phiWeight (c * u) (c * v) = c * phiWeight u v := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · by_cases hu : u = 0
    · subst hu; simp
    · rw [phiWeight_apply (mul_ne_zero hc_pos.ne' hu), phiWeight_apply hu,
        mul_div_mul_left _ _ hc_pos.ne']
      ring

/-- Monotonicity of `ProbabilityTheory.phiWeight` in its second argument. -/
lemma phiWeight_mono_right {u v₁ v₂ : ℝ} (hu : 0 ≤ u) (hv₁ : 0 ≤ v₁) (hv : v₁ ≤ v₂) :
    phiWeight u v₁ ≤ phiWeight u v₂ := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · rw [phiWeight_apply hu_pos.ne', phiWeight_apply hu_pos.ne']
    exact mul_le_mul_of_nonneg_left
      (monotoneOn_phi_Ici (div_nonneg hv₁ hu_pos.le) (div_nonneg (hv₁.trans hv) hu_pos.le)
        (div_le_div_of_nonneg_right hv hu_pos.le)) hu_pos.le

/-- Algebraic identity $w(u, v) (\log(v/u))^2 = v - u - u \log(v/u)$ for $u, v > 0$. -/
lemma phiWeight_mul_log_sq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    phiWeight u v * (Real.log (v / u)) ^ 2 = v - u - u * Real.log (v / u) := by
  rw [phiWeight_apply hu.ne']
  by_cases huv : v / u = 1
  · have heq : v = u := (div_eq_one_iff_eq hu.ne').mp huv
    subst heq
    simp
  · simp only [phi, huv, ↓reduceIte]
    have hlog : Real.log (v / u) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (div_pos hv hu) huv
    field_simp

/-- Finite-sum super-additivity of `ProbabilityTheory.phiWeight`. -/
theorem phiWeight_sum_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    ∑ i ∈ s, phiWeight (u i) (v i) ≤ phiWeight (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  classical
  set s₀ := s.filter (fun i ↦ 0 < u i)
  have hsum_eq : ∑ i ∈ s, phiWeight (u i) (v i) = ∑ i ∈ s₀, u i * phi (v i / u i) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ 0 < u i)]
    have hzero : ∑ i ∈ s.filter (fun i ↦ ¬ 0 < u i), phiWeight (u i) (v i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_filter, not_lt] at hi
        have hui : u i = 0 := le_antisymm hi.2 (hu i hi.1)
        simp [hui]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [s₀, Finset.mem_filter] at hi
    exact phiWeight_apply hi.2.ne' (v i)
  have hU_eq : ∑ i ∈ s, u i = ∑ i ∈ s₀, u i := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ 0 < u i)]
    have hzero : ∑ i ∈ s.filter (fun i ↦ ¬ 0 < u i), u i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_filter, not_lt] at hi
        exact le_antisymm hi.2 (hu i hi.1)
    rw [hzero, add_zero]
  rw [hsum_eq, hU_eq]
  by_cases hs₀ : s₀.Nonempty
  · set U := ∑ i ∈ s₀, u i
    have hU : 0 < U := Finset.sum_pos (fun i hi ↦ (Finset.mem_filter.mp hi).2) hs₀
    have hjensen := concaveOn_phi_Ici.le_map_sum
      (t := s₀) (w := fun i ↦ u i / U) (p := fun i ↦ v i / u i)
      (fun i hi ↦ div_nonneg (hu i (Finset.mem_filter.mp hi).1) hU.le)
      (by rw [← Finset.sum_div, div_self hU.ne'])
      (fun i hi ↦ div_nonneg (hv i (Finset.mem_filter.mp hi).1)
        (Finset.mem_filter.mp hi).2.le)
    simp only [smul_eq_mul] at hjensen
    have h1 : ∑ i ∈ s₀, u i / U * phi (v i / u i) =
        (∑ i ∈ s₀, u i * phi (v i / u i)) / U := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : ∑ i ∈ s₀, u i / U * (v i / u i) = (∑ i ∈ s₀, v i) / U := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hui : u i ≠ 0 := (Finset.mem_filter.mp hi).2.ne'
      field_simp
    rw [h1, h2, div_le_iff₀ hU] at hjensen
    have hV : ∑ i ∈ s₀, v i ≤ ∑ i ∈ s, v i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ ↦ hv i hi
    calc ∑ i ∈ s₀, u i * phi (v i / u i)
        ≤ phi ((∑ i ∈ s₀, v i) / U) * U := hjensen
      _ = phiWeight U (∑ i ∈ s₀, v i) := by rw [phiWeight_apply hU.ne', mul_comm]
      _ ≤ phiWeight U (∑ i ∈ s, v i) :=
          phiWeight_mono_right hU.le (Finset.sum_nonneg fun i hi ↦
            hv i (Finset.mem_filter.mp hi).1) hV
  · rw [Finset.not_nonempty_iff_eq_empty] at hs₀
    simp [hs₀]

private lemma phiWeight_sum_le_tsum {ι : Type*} {u v : ι → ℝ} (hsu : Summable u) (hsv : Summable v)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (s : Finset ι) :
    ∑ i ∈ s, phiWeight (u i) (v i) ≤ phiWeight (∑' i, u i) (∑' i, v i) := by
  have h1 := phiWeight_sum_le s u v (fun i _ ↦ hu i) (fun i _ ↦ hv i)
  have hU_le : ∑ i ∈ s, u i ≤ ∑' i, u i := hsu.sum_le_tsum s (fun i _ ↦ hu i)
  have hV_le : ∑ i ∈ s, v i ≤ ∑' i, v i := hsv.sum_le_tsum s (fun i _ ↦ hv i)
  have hU_nn : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg fun i _ ↦ hu i
  have hV_nn : 0 ≤ ∑ i ∈ s, v i := Finset.sum_nonneg fun i _ ↦ hv i
  have hUt_nn : 0 ≤ ∑' i, u i := tsum_nonneg hu
  have hVt_nn : 0 ≤ ∑' i, v i := tsum_nonneg hv
  rcases eq_or_lt_of_le hU_nn with hU0 | hU_pos
  · simp [hU0.symm] at h1
    exact h1.trans (phiWeight_nonneg hUt_nn hVt_nn)
  · have hUt_pos : 0 < ∑' i, u i := hU_pos.trans_le hU_le
    refine h1.trans ?_
    calc phiWeight (∑ i ∈ s, u i) (∑ i ∈ s, v i)
        ≤ phiWeight (∑ i ∈ s, u i) (∑' i, v i) := phiWeight_mono_right hU_nn hV_nn hV_le
      _ = (∑ i ∈ s, u i) * phi ((∑' i, v i) / (∑ i ∈ s, u i)) :=
          phiWeight_apply hU_pos.ne' _
      _ ≤ (∑' i, u i) * phi ((∑' i, v i) / (∑' i, u i)) := ?_
      _ = phiWeight (∑' i, u i) (∑' i, v i) := (phiWeight_apply hUt_pos.ne' _).symm
    rcases eq_or_lt_of_le hVt_nn with hVt0 | hVt_pos
    · simp [← hVt0]
    · have ha := antitoneOn_phi_div (div_pos hVt_pos hUt_pos) (div_pos hVt_pos hU_pos)
        (div_le_div_of_nonneg_left hVt_nn hU_pos hU_le)
      dsimp only at ha
      have h_eq1 : phi ((∑' i, v i) / (∑' i, u i)) / ((∑' i, v i) / (∑' i, u i)) =
          (∑' i, u i) * phi ((∑' i, v i) / (∑' i, u i)) / (∑' i, v i) := by
        field_simp
      have h_eq2 : phi ((∑' i, v i) / (∑ i ∈ s, u i)) / ((∑' i, v i) / (∑ i ∈ s, u i)) =
          (∑ i ∈ s, u i) * phi ((∑' i, v i) / (∑ i ∈ s, u i)) / (∑' i, v i) := by
        field_simp
      rw [h_eq1, h_eq2, div_le_div_iff_of_pos_right hVt_pos] at ha
      exact ha

/-- Summability of `i ↦ phiWeight (u i) (v i)` when `u` and `v` are nonnegative and summable. -/
lemma summable_phiWeight {ι : Type*} {u v : ι → ℝ} (hsu : Summable u) (hsv : Summable v)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    Summable fun i ↦ phiWeight (u i) (v i) :=
  summable_of_sum_le (c := phiWeight (∑' i, u i) (∑' i, v i))
    (fun i ↦ phiWeight_nonneg (hu i) (hv i)) (phiWeight_sum_le_tsum hsu hsv hu hv)

/-- Countable/infinite-sum super-additivity of `ProbabilityTheory.phiWeight`. -/
theorem phiWeight_tsum_le {ι : Type*} {u v : ι → ℝ} (hsu : Summable u) (hsv : Summable v)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    (∑' i, phiWeight (u i) (v i)) ≤ phiWeight (∑' i, u i) (∑' i, v i) :=
  (summable_phiWeight hsu hsv hu hv).tsum_le_of_sum_le (phiWeight_sum_le_tsum hsu hsv hu hv)

end PhiWeight

section PsiPoincare

/-- The Poisson Poincaré rate function $\psi(t) = 550 \, t \max\{1, \log(1/t)\}$. -/
noncomputable def psiPoincare (t : ℝ) : ℝ :=
  550 * t * max 1 (Real.log (1 / t))

/-- Definitional unfolding of `ProbabilityTheory.psiPoincare`. -/
lemma psiPoincare_def (t : ℝ) :
    psiPoincare t = 550 * t * max 1 (Real.log (1 / t)) := rfl

/-- Positivity of `ProbabilityTheory.psiPoincare` on `(0, ∞)`. -/
lemma psiPoincare_pos {t : ℝ} (ht : 0 < t) : 0 < psiPoincare t := by
  rw [psiPoincare_def]
  exact mul_pos (mul_pos (by norm_num) ht) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

/-- Strict monotonicity of `ProbabilityTheory.psiPoincare` on `[0, ∞)`. -/
theorem strictMonoOn_psiPoincare : StrictMonoOn psiPoincare (Set.Ici 0) := by
  have hleft : StrictMonoOn (fun t : ℝ ↦ -t * Real.log t) (Set.Ioc 0 (Real.exp (-1))) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (Real.exp (-1))) ?_ ?_
    · refine continuousOn_id.neg.mul ?_
      exact Real.continuousOn_log.mono fun t (ht : t ∈ Set.Ioc 0 _) ↦ ht.1.ne'
    · intro t ht
      rw [interior_Ioc] at ht
      have hd : HasDerivAt (fun x : ℝ ↦ -x * Real.log x) (-Real.log t - 1) t := by
        have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) t := (hasDerivAt_id t).neg
        have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.1.ne'
        convert h1.mul h2 using 1
        field_simp [ht.1.ne']
        ring
      rw [hd.deriv]
      have hlog : Real.log t < -1 := by
        simpa using Real.log_lt_log ht.1 ht.2
      linarith
  have hIoc_eq : ∀ {t : ℝ}, 0 < t → t ≤ Real.exp (-1) →
      psiPoincare t = 550 * (-t * Real.log t) := by
    intro t ht0 ht1
    have hlog : 1 ≤ Real.log (1 / t) := by
      rw [one_div, Real.log_inv]
      have hle : Real.log t ≤ -1 := by simpa using Real.log_le_log ht0 ht1
      linarith
    rw [psiPoincare_def, max_eq_right hlog, one_div, Real.log_inv]
    ring
  have hIci_eq : ∀ {t : ℝ}, Real.exp (-1) ≤ t → psiPoincare t = 550 * t := by
    intro t ht1
    have hlog : Real.log (1 / t) ≤ 1 := by
      rw [one_div, Real.log_inv]
      have hle : -1 ≤ Real.log t := by simpa using Real.log_le_log (Real.exp_pos (-1)) ht1
      linarith
    rw [psiPoincare_def, max_eq_left hlog, mul_one]
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa [psiPoincare_def] using psiPoincare_pos hab
  · have hb_pos : 0 < b := ha_pos.trans hab
    rcases le_total a (Real.exp (-1)) with ha_le | ha_ge
    · rcases le_total b (Real.exp (-1)) with hb_le | hb_ge
      · rw [hIoc_eq ha_pos ha_le, hIoc_eq hb_pos hb_le]
        exact mul_lt_mul_of_pos_left (hleft ⟨ha_pos, ha_le⟩ ⟨hb_pos, hb_le⟩ hab) (by norm_num)
      · rcases lt_or_eq_of_le hb_ge with hb_lt | rfl
        · have h1 : psiPoincare a ≤ psiPoincare (Real.exp (-1)) := by
            rcases eq_or_lt_of_le ha_le with rfl | ha_lt
            · rfl
            · rw [hIoc_eq ha_pos ha_le, hIoc_eq (Real.exp_pos (-1)) le_rfl]
              exact (mul_lt_mul_of_pos_left
                (hleft ⟨ha_pos, ha_le⟩ ⟨Real.exp_pos (-1), le_rfl⟩ ha_lt) (by norm_num)).le
          have h2 : psiPoincare (Real.exp (-1)) < psiPoincare b := by
            rw [hIci_eq le_rfl, hIci_eq hb_ge]
            exact mul_lt_mul_of_pos_left hb_lt (by norm_num)
          exact h1.trans_lt h2
        · rw [hIoc_eq ha_pos ha_le, hIoc_eq (Real.exp_pos (-1)) le_rfl]
          exact mul_lt_mul_of_pos_left
            (hleft ⟨ha_pos, ha_le⟩ ⟨Real.exp_pos (-1), le_rfl⟩ hab) (by norm_num)
    · rw [hIci_eq ha_ge, hIci_eq (ha_ge.trans hab.le)]
      exact mul_lt_mul_of_pos_left hab (by norm_num)

/-- Sub-multiplicative rate bound used when projecting tensorized Poisson Poincaré onto an abelian
group: for `0 < t`, `0 < μ_star ≤ p ≤ 1`,
`psiPoincare (t * p) ≤ 550 * t * max 1 (Real.log (1 / (μ_star * t))) * p`. -/
lemma psiPoincare_mul_le {t μ_star p : ℝ} (ht : 0 < t) (hμ : 0 < μ_star) (hμp : μ_star ≤ p) :
    psiPoincare (t * p) ≤ 550 * t * max 1 (Real.log (1 / (μ_star * t))) * p := by
  have hp : 0 < p := hμ.trans_le hμp
  rw [psiPoincare_def]
  have hlog : Real.log (1 / (t * p)) ≤ Real.log (1 / (μ_star * t)) := by
    apply Real.log_le_log (one_div_pos.mpr (mul_pos ht hp))
    exact one_div_le_one_div_of_le (mul_pos hμ ht) (by nlinarith)
  have hmax : max 1 (Real.log (1 / (t * p))) ≤ max 1 (Real.log (1 / (μ_star * t))) :=
    max_le_max_left 1 hlog
  calc 550 * (t * p) * max 1 (Real.log (1 / (t * p)))
      = (550 * t * max 1 (Real.log (1 / (t * p)))) * p := by ring
    _ ≤ (550 * t * max 1 (Real.log (1 / (μ_star * t)))) * p :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmax (mul_nonneg (by norm_num) ht.le)) hp.le

end PsiPoincare

/-! ### 2. Poincaré Inequality for Attractive Birth–Death Chains (`\label{pr:BDC}`) -/

section BirthDeath

/-- Smallest non-zero jump rate into state `o` on an interval `I ⊆ ℤ`. -/
noncomputable def bdMinRate (qPlus qMinus : ℤ → ℝ) (I : Set ℤ) (o : ℤ) : ℝ :=
  sInf {r : ℝ | (o - 1 ∈ I ∧ 0 < qPlus (o - 1) ∧ r = qPlus (o - 1)) ∨
    (o + 1 ∈ I ∧ 0 < qMinus (o + 1) ∧ r = qMinus (o + 1))}

/-- Definitional unfolding of `ProbabilityTheory.bdMinRate`. -/
lemma bdMinRate_def (qPlus qMinus : ℤ → ℝ) (I : Set ℤ) (o : ℤ) :
    bdMinRate qPlus qMinus I o =
      sInf {r : ℝ | (o - 1 ∈ I ∧ 0 < qPlus (o - 1) ∧ r = qPlus (o - 1)) ∨
        (o + 1 ∈ I ∧ 0 < qMinus (o + 1) ∧ r = qMinus (o + 1))} := rfl

private lemma bdMinRate_set_finite (qPlus qMinus : ℤ → ℝ) (I : Set ℤ) (o : ℤ) :
    {r : ℝ | (o - 1 ∈ I ∧ 0 < qPlus (o - 1) ∧ r = qPlus (o - 1)) ∨
      (o + 1 ∈ I ∧ 0 < qMinus (o + 1) ∧ r = qMinus (o + 1))}.Finite := by
  refine (Set.toFinite {qPlus (o - 1), qMinus (o + 1)}).subset ?_
  intro r hr
  rcases hr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

/-- Positivity of `ProbabilityTheory.bdMinRate` at any state `o ∈ I` of a non-singleton
irreducible birth–death chain on an interval `I ⊆ ℤ`. -/
lemma bdMinRate_pos {I : Set ℤ} (hI : I.OrdConnected) (hne : ∃ a ∈ I, ∃ b ∈ I, a ≠ b)
    {qPlus qMinus : ℤ → ℝ} (h_edge : ∀ x ∈ I, x + 1 ∈ I → 0 < qPlus x ∧ 0 < qMinus (x + 1))
    {o : ℤ} (ho : o ∈ I) :
    0 < bdMinRate qPlus qMinus I o := by
  have hnb : o - 1 ∈ I ∨ o + 1 ∈ I := by
    obtain ⟨a, ha, b, hb, hab⟩ := hne
    have hne_o : ∃ c ∈ I, c ≠ o := by
      by_cases hao : a = o
      · exact ⟨b, hb, fun hbo ↦ hab (hao.trans hbo.symm)⟩
      · exact ⟨a, ha, hao⟩
    obtain ⟨c, hc, hco⟩ := hne_o
    rcases lt_or_gt_of_ne hco with hlt | hgt
    · left
      exact hI.out hc ho ⟨by omega, by omega⟩
    · right
      exact hI.out ho hc ⟨by omega, by omega⟩
  have hS_ne : {r : ℝ | (o - 1 ∈ I ∧ 0 < qPlus (o - 1) ∧ r = qPlus (o - 1)) ∨
      (o + 1 ∈ I ∧ 0 < qMinus (o + 1) ∧ r = qMinus (o + 1))}.Nonempty := by
    rcases hnb with h1 | h2
    · have hq := (h_edge (o - 1) h1 (by simpa using ho)).1
      exact ⟨qPlus (o - 1), Or.inl ⟨h1, hq, rfl⟩⟩
    · have hq := (h_edge o ho h2).2
      exact ⟨qMinus (o + 1), Or.inr ⟨h2, hq, rfl⟩⟩
  classical
  let m : ℝ := min (if o - 1 ∈ I then qPlus (o - 1) else 1)
    (if o + 1 ∈ I then qMinus (o + 1) else 1)
  have hm_pos : 0 < m := by
    refine lt_min ?_ ?_
    · split_ifs with h1
      · exact (h_edge (o - 1) h1 (by simpa using ho)).1
      · exact zero_lt_one
    · split_ifs with h2
      · exact (h_edge o ho h2).2
      · exact zero_lt_one
  refine lt_of_lt_of_le hm_pos (le_csInf hS_ne fun r hr ↦ ?_)
  rcases hr with ⟨h1, _, rfl⟩ | ⟨h2, _, rfl⟩
  · exact (min_le_left _ _).trans (by simp [h1])
  · exact (min_le_right _ _).trans (by simp [h2])

/-- `bdMinRate` is at most `qPlus (o - 1)` when `o - 1 ∈ I` and `0 < qPlus (o - 1)`. -/
lemma bdMinRate_le_qPlus {I : Set ℤ} {qPlus qMinus : ℤ → ℝ} {o : ℤ}
    (ho1 : o - 1 ∈ I) (hq : 0 < qPlus (o - 1)) :
    bdMinRate qPlus qMinus I o ≤ qPlus (o - 1) :=
  csInf_le (bdMinRate_set_finite qPlus qMinus I o).bddBelow (Or.inl ⟨ho1, hq, rfl⟩)

/-- `bdMinRate` is at most `qMinus (o + 1)` when `o + 1 ∈ I` and `0 < qMinus (o + 1)`. -/
lemma bdMinRate_le_qMinus {I : Set ℤ} {qPlus qMinus : ℤ → ℝ} {o : ℤ}
    (ho1 : o + 1 ∈ I) (hq : 0 < qMinus (o + 1)) :
    bdMinRate qPlus qMinus I o ≤ qMinus (o + 1) :=
  csInf_le (bdMinRate_set_finite qPlus qMinus I o).bddBelow (Or.inr ⟨ho1, hq, rfl⟩)

/-- Finite-sum discrete Hardy inequality (Miclo 1999, Proposition 3). -/
private lemma hardy_finset_sum_sq_le (N : ℕ) (p μ x : ℕ → ℝ) (B : ℝ)
    (hp : ∀ k < N, 0 < p k) (hμ : ∀ k < N, 0 < μ k) (hB : 0 ≤ B)
    (hBH : ∀ m < N, (∑ j ∈ Finset.Ico m N, p j) * (∑ j ∈ Finset.range (m + 1), (μ j)⁻¹) ≤ B) :
    ∑ m ∈ Finset.range N, p m * (∑ k ∈ Finset.range (m + 1), x k) ^ 2 ≤
      4 * B * ∑ k ∈ Finset.range N, μ k * x k ^ 2 := by
  let T : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.Ico m N, p j
  let H : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, (μ j)⁻¹
  let d : ℕ → ℝ := fun k ↦ Real.sqrt (H (k + 1)) - Real.sqrt (H k)
  have hH_nn : ∀ {k}, k ≤ N → 0 ≤ H k := fun hk ↦
    Finset.sum_nonneg fun j hj ↦
      inv_nonneg.mpr (hμ j (Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hk)).le
  have hH_step : ∀ {k}, k < N → H (k + 1) = H k + (μ k)⁻¹ := fun _ ↦
    Finset.sum_range_succ (fun j ↦ (μ j)⁻¹) _
  have hH_lt : ∀ {k}, k < N → H k < H (k + 1) := fun hk ↦ by
    rw [hH_step hk]
    exact lt_add_of_pos_right _ (inv_pos.mpr (hμ _ hk))
  have hd_pos : ∀ {k}, k < N → 0 < d k := fun hk ↦
    sub_pos.mpr (Real.sqrt_lt_sqrt (hH_nn hk.le) (hH_lt hk))
  have hT_nn : ∀ {m}, m ≤ N → 0 ≤ T m := fun _ ↦
    Finset.sum_nonneg fun j hj ↦ (hp j (Finset.mem_Ico.mp hj).2).le
  have hT_step : ∀ {m}, m < N → T m - T (m + 1) = p m := fun hm ↦ by
    dsimp [T]
    rw [Finset.sum_eq_sum_Ico_succ_bot hm]
    ring
  have hT_N : T N = 0 := by simp [T]
  have hsum_d : ∀ {m}, m < N → ∑ k ∈ Finset.range (m + 1), d k = Real.sqrt (H (m + 1)) := by
    intro m _
    dsimp [d]
    rw [Finset.sum_range_sub (fun k ↦ Real.sqrt (H k)) (m + 1)]
    simp [H]
  have hCS : ∀ m ∈ Finset.range N,
      (∑ k ∈ Finset.range (m + 1), x k) ^ 2 ≤
        (∑ k ∈ Finset.range (m + 1), x k ^ 2 / d k) * Real.sqrt (H (m + 1)) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have h_eq : ∑ k ∈ Finset.range (m + 1), x k =
        ∑ k ∈ Finset.range (m + 1), (x k / Real.sqrt (d k)) * Real.sqrt (d k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hdk : d k ≠ 0 := (hd_pos (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hk)) hm)).ne'
      have hsq : Real.sqrt (d k) ≠ 0 := (Real.sqrt_pos.mpr (hd_pos (Nat.lt_of_le_of_lt
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hm))).ne'
      field_simp
    rw [h_eq]
    have hle := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (m + 1))
      (fun k ↦ x k / Real.sqrt (d k)) (fun k ↦ Real.sqrt (d k))
    have h_sq1 : ∑ k ∈ Finset.range (m + 1), (x k / Real.sqrt (d k)) ^ 2 =
        ∑ k ∈ Finset.range (m + 1), x k ^ 2 / d k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hdk := (hd_pos (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hk)) hm)).le
      rw [div_pow, Real.sq_sqrt hdk]
    have h_sq2 : ∑ k ∈ Finset.range (m + 1), Real.sqrt (d k) ^ 2 = Real.sqrt (H (m + 1)) := by
      rw [← hsum_d hm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact Real.sq_sqrt (hd_pos (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hk)) hm)).le
    rw [h_sq1, h_sq2] at hle
    exact hle
  have h1 : ∑ m ∈ Finset.range N, p m * (∑ k ∈ Finset.range (m + 1), x k) ^ 2 ≤
      ∑ m ∈ Finset.range N, (p m * Real.sqrt (H (m + 1))) *
        ∑ k ∈ Finset.range (m + 1), x k ^ 2 / d k := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hpm : 0 ≤ p m := (hp m (Finset.mem_range.mp hm)).le
    calc p m * (∑ k ∈ Finset.range (m + 1), x k) ^ 2
        ≤ p m * ((∑ k ∈ Finset.range (m + 1), x k ^ 2 / d k) * Real.sqrt (H (m + 1))) :=
          mul_le_mul_of_nonneg_left (hCS m hm) hpm
      _ = (p m * Real.sqrt (H (m + 1))) * ∑ k ∈ Finset.range (m + 1), x k ^ 2 / d k := by ring
  have h_swap : ∑ m ∈ Finset.range N, (p m * Real.sqrt (H (m + 1))) *
        ∑ k ∈ Finset.range (m + 1), x k ^ 2 / d k =
      ∑ k ∈ Finset.range N, (x k ^ 2 / d k) *
        ∑ m ∈ Finset.Ico k N, p m * Real.sqrt (H (m + 1)) := by
    have hL : ∀ m ∈ Finset.range N,
        (p m * Real.sqrt (H (m + 1))) * ∑ k ∈ Finset.range (m + 1), x k ^ 2 / d k =
          ∑ k ∈ Finset.range N, if k ≤ m then
            (p m * Real.sqrt (H (m + 1))) * (x k ^ 2 / d k) else 0 := by
      intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hR : ∀ k ∈ Finset.range N,
        (x k ^ 2 / d k) * ∑ m ∈ Finset.Ico k N, p m * Real.sqrt (H (m + 1)) =
          ∑ m ∈ Finset.range N, if k ≤ m then
            (p m * Real.sqrt (H (m + 1))) * (x k ^ 2 / d k) else 0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ fun _ _ ↦ mul_comm _ _
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [Finset.sum_congr rfl hL, Finset.sum_comm, Finset.sum_congr rfl hR]
  have hm_bound : ∀ m < N,
      p m * Real.sqrt (H (m + 1)) ≤
        2 * Real.sqrt B * (Real.sqrt (T m) - Real.sqrt (T (m + 1))) := by
    intro m hm
    have hTm : 0 ≤ T m := hT_nn hm.le
    have hTm1 : 0 ≤ T (m + 1) := hT_nn hm
    have hle : T (m + 1) ≤ T m := by linarith [hT_step hm, hp m hm]
    have hp_eq : p m = (Real.sqrt (T m) - Real.sqrt (T (m + 1))) *
        (Real.sqrt (T m) + Real.sqrt (T (m + 1))) := by
      rw [← hT_step hm]
      calc T m - T (m + 1) = Real.sqrt (T m) ^ 2 - Real.sqrt (T (m + 1)) ^ 2 := by
            rw [Real.sq_sqrt hTm, Real.sq_sqrt hTm1]
        _ = (Real.sqrt (T m) - Real.sqrt (T (m + 1))) *
              (Real.sqrt (T m) + Real.sqrt (T (m + 1))) := by ring
    have h_sum_le : Real.sqrt (T m) + Real.sqrt (T (m + 1)) ≤ 2 * Real.sqrt (T m) := by
      linarith [Real.sqrt_le_sqrt hle]
    have h_diff_nn : 0 ≤ Real.sqrt (T m) - Real.sqrt (T (m + 1)) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt hle)
    have h_sqrt_prod : Real.sqrt (T m) * Real.sqrt (H (m + 1)) ≤ Real.sqrt B := by
      rw [← Real.sqrt_mul hTm]
      exact Real.sqrt_le_sqrt (hBH m hm)
    calc p m * Real.sqrt (H (m + 1))
        = (Real.sqrt (T m) - Real.sqrt (T (m + 1))) *
            (Real.sqrt (T m) + Real.sqrt (T (m + 1))) * Real.sqrt (H (m + 1)) := by rw [hp_eq]
      _ ≤ (Real.sqrt (T m) - Real.sqrt (T (m + 1))) * (2 * Real.sqrt (T m)) *
            Real.sqrt (H (m + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_left h_sum_le h_diff_nn
      _ = 2 * (Real.sqrt (T m) * Real.sqrt (H (m + 1))) *
            (Real.sqrt (T m) - Real.sqrt (T (m + 1))) := by ring
      _ ≤ 2 * Real.sqrt B * (Real.sqrt (T m) - Real.sqrt (T (m + 1))) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_sqrt_prod (by norm_num))
            h_diff_nn
  have hk_tail : ∀ k < N,
      ∑ m ∈ Finset.Ico k N, p m * Real.sqrt (H (m + 1)) ≤ 2 * Real.sqrt B * Real.sqrt (T k) := by
    intro k hk
    calc ∑ m ∈ Finset.Ico k N, p m * Real.sqrt (H (m + 1))
        ≤ ∑ m ∈ Finset.Ico k N, 2 * Real.sqrt B * (Real.sqrt (T m) - Real.sqrt (T (m + 1))) :=
          Finset.sum_le_sum fun m hm ↦ hm_bound m (Finset.mem_Ico.mp hm).2
      _ = 2 * Real.sqrt B * ∑ m ∈ Finset.Ico k N, (Real.sqrt (T m) - Real.sqrt (T (m + 1))) :=
          (Finset.mul_sum _ _ _).symm
      _ = 2 * Real.sqrt B * Real.sqrt (T k) := by
          rw [Finset.sum_Ico_eq_sum_range]
          have htel := Finset.sum_range_sub' (fun j ↦ Real.sqrt (T (k + j))) (N - k)
          simp only [add_zero, Nat.add_sub_cancel' hk.le, hT_N, Real.sqrt_zero, sub_zero] at htel
          have h_congr : ∑ j ∈ Finset.range (N - k),
                (Real.sqrt (T (k + j)) - Real.sqrt (T (k + j + 1))) =
              ∑ j ∈ Finset.range (N - k),
                (Real.sqrt (T (k + j)) - Real.sqrt (T (k + (j + 1)))) :=
            Finset.sum_congr rfl fun j _ ↦ by simp only [add_assoc]
          rw [h_congr, htel]
  have hk_term : ∀ k ∈ Finset.range N,
      (x k ^ 2 / d k) * ∑ m ∈ Finset.Ico k N, p m * Real.sqrt (H (m + 1)) ≤
        4 * B * (μ k * x k ^ 2) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hdk : 0 < d k := hd_pos hk
    have hμk : 0 < μ k := hμ k hk
    have hHk_nn : 0 ≤ H k := hH_nn hk.le
    have hHk1_nn : 0 ≤ H (k + 1) := hH_nn hk
    have hd_inv : (d k)⁻¹ ≤ 2 * Real.sqrt (H (k + 1)) * μ k := by
      have h_mul : d k * (Real.sqrt (H (k + 1)) + Real.sqrt (H k)) = (μ k)⁻¹ := by
        dsimp [d]
        calc (Real.sqrt (H (k + 1)) - Real.sqrt (H k)) * (Real.sqrt (H (k + 1)) + Real.sqrt (H k))
            = Real.sqrt (H (k + 1)) ^ 2 - Real.sqrt (H k) ^ 2 := by ring
          _ = H (k + 1) - H k := by rw [Real.sq_sqrt hHk1_nn, Real.sq_sqrt hHk_nn]
          _ = (μ k)⁻¹ := by rw [hH_step hk]; ring
      have h_eq : (d k)⁻¹ = (Real.sqrt (H (k + 1)) + Real.sqrt (H k)) * μ k := by
        have : (d k)⁻¹ * (d k * (Real.sqrt (H (k + 1)) + Real.sqrt (H k))) = (d k)⁻¹ * (μ k)⁻¹ :=
          congrArg ((d k)⁻¹ * ·) h_mul
        rw [← mul_assoc, inv_mul_cancel₀ hdk.ne', one_mul] at this
        have := congrArg (· * μ k) this
        simpa [mul_assoc, inv_mul_cancel₀ hμk.ne'] using this.symm
      rw [h_eq]
      have h_le : Real.sqrt (H (k + 1)) + Real.sqrt (H k) ≤ 2 * Real.sqrt (H (k + 1)) := by
        linarith [Real.sqrt_le_sqrt (hH_lt hk).le]
      exact mul_le_mul_of_nonneg_right h_le hμk.le
    have h_sqrt_prod : Real.sqrt (T k) * Real.sqrt (H (k + 1)) ≤ Real.sqrt B := by
      rw [← Real.sqrt_mul (hT_nn hk.le)]
      exact Real.sqrt_le_sqrt (hBH k hk)
    calc (x k ^ 2 / d k) * ∑ m ∈ Finset.Ico k N, p m * Real.sqrt (H (m + 1))
        ≤ (x k ^ 2 / d k) * (2 * Real.sqrt B * Real.sqrt (T k)) :=
          mul_le_mul_of_nonneg_left (hk_tail k hk) (div_nonneg (sq_nonneg _) hdk.le)
      _ = (d k)⁻¹ * (2 * Real.sqrt B * Real.sqrt (T k)) * x k ^ 2 := by ring
      _ ≤ (2 * Real.sqrt (H (k + 1)) * μ k) * (2 * Real.sqrt B * Real.sqrt (T k)) * x k ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right hd_inv (by positivity)
      _ = 4 * Real.sqrt B * (Real.sqrt (T k) * Real.sqrt (H (k + 1))) * (μ k * x k ^ 2) := by ring
      _ ≤ 4 * Real.sqrt B * Real.sqrt B * (μ k * x k ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hμk.le (sq_nonneg _))
          exact mul_le_mul_of_nonneg_left h_sqrt_prod (by positivity)
      _ = 4 * B * (μ k * x k ^ 2) := by
          rw [mul_assoc (4 : ℝ) (Real.sqrt B) (Real.sqrt B), Real.mul_self_sqrt hB]
  calc ∑ m ∈ Finset.range N, p m * (∑ k ∈ Finset.range (m + 1), x k) ^ 2
      ≤ ∑ m ∈ Finset.range N, (p m * Real.sqrt (H (m + 1))) *
          ∑ k ∈ Finset.range (m + 1), x k ^ 2 / d k := h1
    _ = ∑ k ∈ Finset.range N, (x k ^ 2 / d k) *
          ∑ m ∈ Finset.Ico k N, p m * Real.sqrt (H (m + 1)) := h_swap
    _ ≤ ∑ k ∈ Finset.range N, 4 * B * (μ k * x k ^ 2) := Finset.sum_le_sum hk_term
    _ = 4 * B * ∑ k ∈ Finset.range N, μ k * x k ^ 2 := (Finset.mul_sum _ _ _).symm

/-- Log-concavity ratio comparison on an interval `I ⊆ ℤ`. -/
private lemma birthDeath_pi_ratio_le {I : Set ℤ} (hI : I.OrdConnected)
    {π qPlus qMinus : ℤ → ℝ} (hπ_out : ∀ x ∉ I, π x = 0) (hπ_pos : ∀ x ∈ I, 0 < π x)
    (h_edge : ∀ x ∈ I, x + 1 ∈ I → 0 < qPlus x ∧ 0 < qMinus (x + 1))
    (hqPlus_anti : AntitoneOn qPlus I) (hqMinus_mono : MonotoneOn qMinus I)
    (h_db : ∀ x ∈ I, x + 1 ∈ I → π x * qPlus x = π (x + 1) * qMinus (x + 1))
    {a b : ℤ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    ∀ d : ℕ, π (b + d) / π b ≤ π (a + d) / π a := by
  intro d
  induction d with
  | zero => simp [div_self (hπ_pos a ha).ne', div_self (hπ_pos b hb).ne']
  | succ d ih =>
    by_cases hbd : b + (d + 1 : ℕ) ∈ I
    · have hbd' : b + (d : ℕ) ∈ I := hI.out hb hbd ⟨by omega, by omega⟩
      have had' : a + (d : ℕ) ∈ I := hI.out ha hbd ⟨by omega, by omega⟩
      have had : a + (d + 1 : ℕ) ∈ I := hI.out ha hbd ⟨by omega, by omega⟩
      have h_step : π (b + (d + 1 : ℕ)) / π (b + (d : ℕ)) ≤
          π (a + (d + 1 : ℕ)) / π (a + (d : ℕ)) := by
        have hdb_b : π (b + (d : ℕ)) * qPlus (b + (d : ℕ)) =
            π (b + (d + 1 : ℕ)) * qMinus (b + (d + 1 : ℕ)) := by
          simpa [add_assoc] using h_db (b + d) hbd' (by simpa [add_assoc] using hbd)
        have hdb_a : π (a + (d : ℕ)) * qPlus (a + (d : ℕ)) =
            π (a + (d + 1 : ℕ)) * qMinus (a + (d + 1 : ℕ)) := by
          simpa [add_assoc] using h_db (a + d) had' (by simpa [add_assoc] using had)
        have hqb := h_edge (b + d) hbd' (by simpa [add_assoc] using hbd)
        have hqa := h_edge (a + d) had' (by simpa [add_assoc] using had)
        have hr_b : π (b + (d + 1 : ℕ)) / π (b + (d : ℕ)) =
            qPlus (b + (d : ℕ)) / qMinus (b + (d + 1 : ℕ)) := by
          rw [div_eq_div_iff (hπ_pos _ hbd').ne' (by simpa [add_assoc] using hqb.2.ne')]
          linarith
        have hr_a : π (a + (d + 1 : ℕ)) / π (a + (d : ℕ)) =
            qPlus (a + (d : ℕ)) / qMinus (a + (d + 1 : ℕ)) := by
          rw [div_eq_div_iff (hπ_pos _ had').ne' (by simpa [add_assoc] using hqa.2.ne')]
          linarith
        rw [hr_b, hr_a]
        exact div_le_div₀ hqa.1.le
          (hqPlus_anti had' hbd' (by omega))
          (by simpa [add_assoc] using hqa.2)
          (hqMinus_mono had hbd (by omega))
      have h_eq_b : π (b + (d + 1 : ℕ)) / π b =
          (π (b + (d + 1 : ℕ)) / π (b + (d : ℕ))) * (π (b + (d : ℕ)) / π b) := by
        have hb0 := (hπ_pos _ hbd').ne'
        field_simp
      have h_eq_a : π (a + (d + 1 : ℕ)) / π a =
          (π (a + (d + 1 : ℕ)) / π (a + (d : ℕ))) * (π (a + (d : ℕ)) / π a) := by
        have ha0 := (hπ_pos _ had').ne'
        field_simp
      rw [h_eq_b, h_eq_a]
      exact mul_le_mul h_step ih
        (div_nonneg (hπ_pos _ hbd').le (hπ_pos _ hb).le)
        (div_nonneg (hπ_pos _ had).le (hπ_pos _ had').le)
    · rw [hπ_out _ hbd, zero_div]
      by_cases had : a + (d + 1 : ℕ) ∈ I
      · exact div_nonneg (hπ_pos _ had).le (hπ_pos _ ha).le
      · rw [hπ_out _ had, zero_div]

/-- One-sided tail bound for an attractive birth–death chain to the right of `o ∈ I`. -/
private lemma birthDeath_right_tail_ennreal {I : Set ℤ} (hI : I.OrdConnected)
    (hne : ∃ a ∈ I, ∃ b ∈ I, a ≠ b) {π qPlus qMinus : ℤ → ℝ}
    (hπ_out : ∀ x ∉ I, π x = 0) (hπ_pos : ∀ x ∈ I, 0 < π x) (hπ_sum : ∑' x : ℤ, π x = 1)
    (h_edge : ∀ x ∈ I, x + 1 ∈ I → 0 < qPlus x ∧ 0 < qMinus (x + 1))
    (hqPlus_anti : AntitoneOn qPlus I) (hqMinus_mono : MonotoneOn qMinus I)
    (h_db : ∀ x ∈ I, x + 1 ∈ I → π x * qPlus x = π (x + 1) * qMinus (x + 1))
    {o : ℤ} (ho : o ∈ I) (f : ℤ → ℝ) :
    (∑' n : ℕ, ENNReal.ofReal (π (o + (n + 1 : ℕ)) * (f (o + (n + 1 : ℕ)) - f o) ^ 2)) ≤
      ENNReal.ofReal (4 / (π o ^ 2 * bdMinRate qPlus qMinus I o)) *
        ∑' n : ℕ, Set.indicator {n : ℕ | o + (n : ℕ) ∈ I ∧ o + (n + 1 : ℕ) ∈ I}
          (fun n ↦ ENNReal.ofReal (π (o + (n : ℕ)) * qPlus (o + (n : ℕ)) *
            (f (o + (n + 1 : ℕ)) - f (o + (n : ℕ))) ^ 2)) n := by
  classical
  have hπ_nn : ∀ x : ℤ, 0 ≤ π x := fun x ↦ by
    by_cases hx : x ∈ I
    · exact (hπ_pos x hx).le
    · simp [hπ_out x hx]
  have hπ_summable : Summable π := not_not.mp fun h ↦
    one_ne_zero (hπ_sum.symm.trans (tsum_eq_zero_of_not_summable h))
  have hqstar : 0 < bdMinRate qPlus qMinus I o := bdMinRate_pos hI hne h_edge ho
  set C := 4 / (π o ^ 2 * bdMinRate qPlus qMinus I o)
  have hC_nn : 0 ≤ C := by positivity
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun M ↦ ?_
  have h_finite_bound : ∀ N : ℕ, o + (N : ℕ) ∈ I →
      ∑ m ∈ Finset.range N,
        ENNReal.ofReal (π (o + (m + 1 : ℕ)) * (f (o + (m + 1 : ℕ)) - f o) ^ 2) ≤
      ENNReal.ofReal C * ∑' n : ℕ,
        Set.indicator {n : ℕ | o + (n : ℕ) ∈ I ∧ o + (n + 1 : ℕ) ∈ I}
          (fun n ↦ ENNReal.ofReal (π (o + (n : ℕ)) * qPlus (o + (n : ℕ)) *
            (f (o + (n + 1 : ℕ)) - f (o + (n : ℕ))) ^ 2)) n := by
    intro N hN
    rcases Nat.eq_zero_or_pos N with rfl | _
    · simp
    · have ho_mem : ∀ k ≤ N, o + (k : ℤ) ∈ I := fun k hk ↦
        hI.out ho hN ⟨by omega, by omega⟩
      let p : ℕ → ℝ := fun k ↦ π (o + (k + 1 : ℕ))
      let μ : ℕ → ℝ := fun k ↦ π (o + (k + 1 : ℕ)) * qMinus (o + (k + 1 : ℕ))
      let x : ℕ → ℝ := fun k ↦ |f (o + (k + 1 : ℕ)) - f (o + (k : ℕ))|
      have hp : ∀ k < N, 0 < p k := fun k hk ↦ hπ_pos _ (ho_mem (k + 1) hk)
      have hμ : ∀ k < N, 0 < μ k := fun k hk ↦ by
        have hk0 : o + (k : ℤ) ∈ I := ho_mem k hk.le
        have hk1 : o + (k : ℤ) + 1 ∈ I := by simpa [add_assoc] using ho_mem (k + 1) hk
        have he := h_edge (o + k) hk0 hk1
        exact mul_pos (hp k hk) (by simpa [add_assoc] using he.2)
      have hx : ∀ k < N, 0 ≤ x k := fun _ _ ↦ abs_nonneg _
      have hB : 0 ≤ 1 / (π o ^ 2 * bdMinRate qPlus qMinus I o) := by positivity
      have hBH : ∀ m < N, (∑ j ∈ Finset.Ico m N, p j) *
          (∑ j ∈ Finset.range (m + 1), (μ j)⁻¹) ≤
          1 / (π o ^ 2 * bdMinRate qPlus qMinus I o) := by
        intro m hm
        set xm := o + ((m + 1 : ℕ) : ℤ)
        have hxm : xm ∈ I := ho_mem (m + 1) hm
        have hxm_pos : 0 < π xm := hπ_pos xm hxm
        have hπo_pos : 0 < π o := hπ_pos o ho
        have h_tail : ∑ j ∈ Finset.Ico m N, p j ≤ π xm / π o := by
          have h1 : ∀ j ∈ Finset.Ico m N, p j ≤ (π xm / π o) * π (o + (j - m : ℕ)) := by
            intro j hj
            have hjm : m ≤ j := (Finset.mem_Ico.mp hj).1
            have hr := birthDeath_pi_ratio_le hI hπ_out hπ_pos h_edge hqPlus_anti hqMinus_mono
              h_db ho hxm (by omega) (j - m)
            have h_eq1 : xm + ((j - m : ℕ) : ℤ) = o + ((j + 1 : ℕ) : ℤ) := by omega
            rw [h_eq1] at hr
            calc p j = (π (o + (j + 1 : ℕ)) / π xm) * π xm := by
                  dsimp [p]; field_simp [hxm_pos.ne']
              _ ≤ (π (o + (j - m : ℕ)) / π o) * π xm :=
                  mul_le_mul_of_nonneg_right hr hxm_pos.le
              _ = (π xm / π o) * π (o + (j - m : ℕ)) := by ring
          calc ∑ j ∈ Finset.Ico m N, p j
              ≤ ∑ j ∈ Finset.Ico m N, (π xm / π o) * π (o + (j - m : ℕ)) :=
                Finset.sum_le_sum h1
            _ = (π xm / π o) * ∑ j ∈ Finset.Ico m N, π (o + (j - m : ℕ)) :=
                (Finset.mul_sum _ _ _).symm
            _ = (π xm / π o) * ∑ d ∈ Finset.range (N - m), π (o + (d : ℕ)) := by
                congr 1
                rw [Finset.sum_Ico_eq_sum_range]
                refine Finset.sum_congr rfl fun d _ ↦ by congr 2; omega
            _ ≤ (π xm / π o) * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hxm_pos.le hπo_pos.le)
                have h_inj : Function.Injective (fun d : ℕ ↦ o + (d : ℤ)) :=
                  fun a b h ↦ Int.ofNat.inj (add_left_cancel h)
                have h_sub_sum : ∑ d ∈ Finset.range (N - m), π (o + (d : ℕ)) =
                    ∑ z ∈ (Finset.range (N - m)).image (fun d : ℕ ↦ o + (d : ℤ)), π z :=
                  (Finset.sum_image (fun a _ b _ h ↦ h_inj h)).symm
                rw [h_sub_sum, ← hπ_sum]
                exact hπ_summable.sum_le_tsum _ (fun z _ ↦ hπ_nn z)
            _ = π xm / π o := mul_one _
        have h_head : ∑ j ∈ Finset.range (m + 1), (μ j)⁻¹ ≤
            1 / (bdMinRate qPlus qMinus I o * π o * π xm) := by
          have h1 : ∀ j ∈ Finset.range (m + 1), (μ j)⁻¹ ≤
              (1 / (bdMinRate qPlus qMinus I o * π o * π xm)) * π (o + (m - j : ℕ)) := by
            intro j hj
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hj1_mem : o + ((j + 1 : ℕ) : ℤ) ∈ I := ho_mem (j + 1) (by omega)
            have ho1_mem : o + 1 ∈ I := by simpa using ho_mem 1 (by omega)
            have hq1 := (h_edge o ho ho1_mem).2
            have hq_le : bdMinRate qPlus qMinus I o ≤ qMinus (o + (j + 1 : ℕ)) :=
              (bdMinRate_le_qMinus ho1_mem hq1).trans
                (hqMinus_mono ho1_mem hj1_mem (by omega))
            have hπj_pos : 0 < π (o + (j + 1 : ℕ)) := hπ_pos _ hj1_mem
            have hr := birthDeath_pi_ratio_le hI hπ_out hπ_pos h_edge hqPlus_anti hqMinus_mono
              h_db ho hj1_mem (by omega) (m - j)
            have h_eq1 : o + ((j + 1 : ℕ) : ℤ) + ((m - j : ℕ) : ℤ) = xm := by omega
            rw [h_eq1] at hr
            have hπ_inv : (π (o + (j + 1 : ℕ)))⁻¹ ≤ π (o + (m - j : ℕ)) / (π o * π xm) := by
              have h_mul : π xm / π (o + (j + 1 : ℕ)) ≤ π (o + (m - j : ℕ)) / π o := hr
              rw [div_le_div_iff₀ hπj_pos hπo_pos] at h_mul
              rw [inv_eq_one_div, div_le_div_iff₀ hπj_pos (mul_pos hπo_pos hxm_pos)]
              linarith
            calc (μ j)⁻¹ = (π (o + (j + 1 : ℕ)))⁻¹ * (qMinus (o + (j + 1 : ℕ)))⁻¹ := by
                  dsimp [μ]; rw [mul_inv, mul_comm]
              _ ≤ (π (o + (m - j : ℕ)) / (π o * π xm)) * (bdMinRate qPlus qMinus I o)⁻¹ :=
                  mul_le_mul hπ_inv (inv_anti₀ hqstar hq_le)
                    (inv_nonneg.mpr (hqstar.trans_le hq_le).le)
                    (div_nonneg (hπ_nn _) (mul_pos hπo_pos hxm_pos).le)
              _ = (1 / (bdMinRate qPlus qMinus I o * π o * π xm)) * π (o + (m - j : ℕ)) := by
                  ring
          calc ∑ j ∈ Finset.range (m + 1), (μ j)⁻¹
              ≤ ∑ j ∈ Finset.range (m + 1),
                  (1 / (bdMinRate qPlus qMinus I o * π o * π xm)) * π (o + (m - j : ℕ)) :=
                Finset.sum_le_sum h1
            _ = (1 / (bdMinRate qPlus qMinus I o * π o * π xm)) *
                  ∑ j ∈ Finset.range (m + 1), π (o + (m - j : ℕ)) :=
                (Finset.mul_sum _ _ _).symm
            _ = (1 / (bdMinRate qPlus qMinus I o * π o * π xm)) *
                  ∑ k ∈ Finset.range (m + 1), π (o + (k : ℕ)) := by
                congr 1
                exact Finset.sum_range_reflect (fun k ↦ π (o + (k : ℤ))) (m + 1)
            _ ≤ (1 / (bdMinRate qPlus qMinus I o * π o * π xm)) * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have h_inj : Function.Injective (fun k : ℕ ↦ o + (k : ℤ)) :=
                  fun a b h ↦ Int.ofNat.inj (add_left_cancel h)
                have h_sub_sum : ∑ k ∈ Finset.range (m + 1), π (o + (k : ℕ)) =
                    ∑ z ∈ (Finset.range (m + 1)).image (fun k : ℕ ↦ o + (k : ℤ)), π z :=
                  (Finset.sum_image (fun a _ b _ h ↦ h_inj h)).symm
                rw [h_sub_sum, ← hπ_sum]
                exact hπ_summable.sum_le_tsum _ (fun z _ ↦ hπ_nn z)
            _ = 1 / (bdMinRate qPlus qMinus I o * π o * π xm) := mul_one _
        calc (∑ j ∈ Finset.Ico m N, p j) * (∑ j ∈ Finset.range (m + 1), (μ j)⁻¹)
            ≤ (π xm / π o) * (1 / (bdMinRate qPlus qMinus I o * π o * π xm)) :=
              mul_le_mul h_tail h_head
                (Finset.sum_nonneg fun j hj ↦ inv_nonneg.mpr (hμ j (Nat.lt_of_lt_of_le
                  (Finset.mem_range.mp hj) hm)).le)
                (div_nonneg hxm_pos.le hπo_pos.le)
          _ = 1 / (π o ^ 2 * bdMinRate qPlus qMinus I o) := by
              field_simp [hxm_pos.ne', hπo_pos.ne', hqstar.ne']
      have h_hardy := hardy_finset_sum_sq_le N p μ x _ hp hμ hB hBH
      have h_lhs : ∑ m ∈ Finset.range N, π (o + (m + 1 : ℕ)) * (f (o + (m + 1 : ℕ)) - f o) ^ 2 ≤
          ∑ m ∈ Finset.range N, p m * (∑ k ∈ Finset.range (m + 1), x k) ^ 2 := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (hπ_nn _)
        have htel : f (o + (m + 1 : ℕ)) - f o =
            ∑ k ∈ Finset.range (m + 1), (f (o + (k + 1 : ℕ)) - f (o + (k : ℕ))) := by
          have h := Finset.sum_range_sub (fun k ↦ f (o + (k : ℤ))) (m + 1)
          simpa using h.symm
        have habs : |f (o + (m + 1 : ℕ)) - f o| ≤ ∑ k ∈ Finset.range (m + 1), x k := by
          rw [htel]
          exact Finset.abs_sum_le_sum_abs _ _
        rw [← sq_abs (f (o + (m + 1 : ℕ)) - f o)]
        exact sq_le_sq' (by linarith [abs_nonneg (f (o + (m + 1 : ℕ)) - f o)]) habs
      have h_rhs : ∑ k ∈ Finset.range N, μ k * x k ^ 2 =
          ∑ k ∈ Finset.range N, π (o + (k : ℕ)) * qPlus (o + (k : ℕ)) *
            (f (o + (k + 1 : ℕ)) - f (o + (k : ℕ))) ^ 2 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hdb_k := h_db (o + k) (ho_mem k hk.le) (by simpa [add_assoc] using ho_mem (k + 1) hk)
        dsimp [μ, x]
        rw [sq_abs, ← add_assoc, ← hdb_k]
      have h_real_le : ∑ m ∈ Finset.range N,
            π (o + (m + 1 : ℕ)) * (f (o + (m + 1 : ℕ)) - f o) ^ 2 ≤
          C * ∑ k ∈ Finset.range N,
            π (o + (k : ℕ)) * qPlus (o + (k : ℕ)) *
              (f (o + (k + 1 : ℕ)) - f (o + (k : ℕ))) ^ 2 := by
        calc _ ≤ ∑ m ∈ Finset.range N, p m * (∑ k ∈ Finset.range (m + 1), x k) ^ 2 := h_lhs
          _ ≤ 4 * (1 / (π o ^ 2 * bdMinRate qPlus qMinus I o)) *
                ∑ k ∈ Finset.range N, μ k * x k ^ 2 := h_hardy
          _ = C * ∑ k ∈ Finset.range N, π (o + (k : ℕ)) * qPlus (o + (k : ℕ)) *
                (f (o + (k + 1 : ℕ)) - f (o + (k : ℕ))) ^ 2 := by
              rw [h_rhs]; dsimp [C]; ring
      rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ mul_nonneg (hπ_nn _) (sq_nonneg _))]
      refine (ENNReal.ofReal_le_ofReal h_real_le).trans ?_
      rw [ENNReal.ofReal_mul hC_nn, ENNReal.ofReal_sum_of_nonneg (fun k hk ↦ ?_)]
      · refine mul_le_mul_of_nonneg_left ?_ (zero_le)
        calc ∑ k ∈ Finset.range N, ENNReal.ofReal (π (o + (k : ℕ)) * qPlus (o + (k : ℕ)) *
              (f (o + (k + 1 : ℕ)) - f (o + (k : ℕ))) ^ 2)
            = ∑ k ∈ Finset.range N,
                Set.indicator {n : ℕ | o + (n : ℕ) ∈ I ∧ o + (n + 1 : ℕ) ∈ I}
                  (fun n ↦ ENNReal.ofReal (π (o + (n : ℕ)) * qPlus (o + (n : ℕ)) *
                    (f (o + (n + 1 : ℕ)) - f (o + (n : ℕ))) ^ 2)) k := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [Finset.mem_range] at hk
              have hmem : k ∈ {n : ℕ | o + (n : ℕ) ∈ I ∧ o + (n + 1 : ℕ) ∈ I} :=
                ⟨ho_mem k hk.le, ho_mem (k + 1) hk⟩
              rw [Set.indicator_of_mem hmem]
          _ ≤ ∑' n : ℕ, Set.indicator {n : ℕ | o + (n : ℕ) ∈ I ∧ o + (n + 1 : ℕ) ∈ I}
                (fun n ↦ ENNReal.ofReal (π (o + (n : ℕ)) * qPlus (o + (n : ℕ)) *
                  (f (o + (n + 1 : ℕ)) - f (o + (n : ℕ))) ^ 2)) n :=
              sum_le_tsum _
      · rw [Finset.mem_range] at hk
        exact mul_nonneg (mul_nonneg (hπ_nn _)
          (h_edge _ (ho_mem k hk.le) (by simpa [add_assoc] using ho_mem (k + 1) hk)).1.le)
          (sq_nonneg _)
  -- Reduce `Finset.range M` to `Finset.range N` where `N` is the active prefix inside `I`.
  by_cases hM_all : ∀ m < M, o + (m + 1 : ℕ) ∈ I
  · rcases Nat.eq_zero_or_pos M with rfl | hM_pos
    · simp
    · have hM_mem : o + (M : ℕ) ∈ I := by
        have h := hM_all (M - 1) (Nat.sub_lt hM_pos zero_lt_one)
        have hsub : M - 1 + 1 = M := Nat.sub_add_cancel hM_pos
        rwa [hsub] at h
      exact h_finite_bound M hM_mem
  · push Not at hM_all
    let N := Nat.find hM_all
    have hN_spec : N < M ∧ o + (N + 1 : ℕ) ∉ I := Nat.find_spec hM_all
    have hN_mem : o + (N : ℕ) ∈ I := by
      rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
      · simpa [hN0] using ho
      · have hmin := Nat.find_min hM_all (Nat.sub_lt hN_pos zero_lt_one)
        push Not at hmin
        have hmem := hmin (Nat.lt_of_le_of_lt (Nat.sub_le N 1) hN_spec.1)
        have hsub : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
        rwa [hsub] at hmem
    have h_range_eq : ∑ m ∈ Finset.range M,
          ENNReal.ofReal (π (o + (m + 1 : ℕ)) * (f (o + (m + 1 : ℕ)) - f o) ^ 2) =
        ∑ m ∈ Finset.range N,
          ENNReal.ofReal (π (o + (m + 1 : ℕ)) * (f (o + (m + 1 : ℕ)) - f o) ^ 2) := by
      rw [← Finset.sum_sdiff (Finset.range_mono hN_spec.1.le)]
      have h_out : ∑ m ∈ Finset.range M \ Finset.range N,
          ENNReal.ofReal (π (o + (m + 1 : ℕ)) * (f (o + (m + 1 : ℕ)) - f o) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hm
        have hm_not : o + (m + 1 : ℕ) ∉ I := fun hm_mem ↦
          hN_spec.2 (hI.out ho hm_mem ⟨by omega, by omega⟩)
        rw [show o + ((m + 1 : ℕ) : ℤ) = o + ((m + 1 : ℕ) : ℤ) from rfl, hπ_out _ hm_not,
          zero_mul, ENNReal.ofReal_zero]
      rw [h_out, zero_add]
    rw [h_range_eq]
    exact h_finite_bound N hN_mem

/-- **Lemma 1 (`\label{pr:BDC}`): Poincaré inequality for attractive birth–death chains
(`ℝ≥0∞` form).** -/
theorem birthDeath_poincare_ennreal {I : Set ℤ} (hI : I.OrdConnected)
    (hne : ∃ a ∈ I, ∃ b ∈ I, a ≠ b) {π qPlus qMinus : ℤ → ℝ}
    (hπ_out : ∀ x ∉ I, π x = 0) (hπ_pos : ∀ x ∈ I, 0 < π x) (hπ_sum : ∑' x : ℤ, π x = 1)
    (h_edge : ∀ x ∈ I, x + 1 ∈ I → 0 < qPlus x ∧ 0 < qMinus (x + 1))
    (hqPlus_anti : AntitoneOn qPlus I) (hqMinus_mono : MonotoneOn qMinus I)
    (h_db : ∀ x ∈ I, x + 1 ∈ I → π x * qPlus x = π (x + 1) * qMinus (x + 1))
    {μπ : Measure ℤ} (hμπ : ∀ x : ℤ, μπ {x} = ENNReal.ofReal (π x))
    {o : ℤ} (ho : o ∈ I) {f : ℤ → ℝ} (hf : MemLp f 2 μπ) :
    ENNReal.ofReal Var[f; μπ] ≤
      ENNReal.ofReal (4 / (π o ^ 2 * bdMinRate qPlus qMinus I o)) *
        ∑' x : ℤ, ENNReal.ofReal (π x * qPlus x * (f (x + 1) - f x) ^ 2) := by
  have hπ_nn : ∀ x : ℤ, 0 ≤ π x := fun x ↦ by
    by_cases hx : x ∈ I
    · exact (hπ_pos x hx).le
    · simp [hπ_out x hx]
  have hπ_summable : Summable π := not_not.mp fun h ↦
    one_ne_zero (hπ_sum.symm.trans (tsum_eq_zero_of_not_summable h))
  have hprob : IsProbabilityMeasure μπ := by
    refine ⟨?_⟩
    have huniv : (Set.univ : Set ℤ) = ⋃ x : ℤ, {x} := (Set.iUnion_of_singleton ℤ).symm
    rw [huniv, measure_iUnion (fun x y hxy ↦ by simp [hxy]) (fun x ↦ measurableSet_singleton x)]
    simp_rw [hμπ]
    rw [← ENNReal.ofReal_tsum_of_nonneg hπ_nn hπ_summable, hπ_sum, ENNReal.ofReal_one]
  -- Bound variance by second moment centered at `f o`.
  have hvar_le : ENNReal.ofReal Var[f; μπ] ≤
      ∑' x : ℤ, ENNReal.ofReal (π x * (f x - f o) ^ 2) := by
    have hsub : MemLp (fun x ↦ f x - f o) 2 μπ := hf.sub (memLp_const (f o))
    have hsq_int : Integrable (fun x ↦ (f x - f o) ^ 2) μπ := hsub.integrable_sq
    have hle_real : Var[f; μπ] ≤ ∫ x, (f x - f o) ^ 2 ∂μπ := by
      rw [← variance_sub_const hf.aestronglyMeasurable (f o)]
      exact variance_le_expectation_sq hsub.aestronglyMeasurable
    calc ENNReal.ofReal Var[f; μπ]
        ≤ ENNReal.ofReal (∫ x, (f x - f o) ^ 2 ∂μπ) := ENNReal.ofReal_le_ofReal hle_real
      _ = ∫⁻ x, ENNReal.ofReal ((f x - f o) ^ 2) ∂μπ :=
          ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)
      _ = ∑' x : ℤ, ENNReal.ofReal ((f x - f o) ^ 2) * μπ {x} :=
          lintegral_countable' _
      _ = ∑' x : ℤ, ENNReal.ofReal (π x * (f x - f o) ^ 2) := by
          refine tsum_congr fun x ↦ ?_
          rw [hμπ x, mul_comm, ← ENNReal.ofReal_mul (hπ_nn x)]
  -- Partition `ℤ` around `o` via `e : ℕ ⊕ ℕ ≃ ℤ`.
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun n ↦ o + n) (fun n ↦ o - (n + 1 : ℕ))
      invFun := fun x ↦ if o ≤ x then Sum.inl (x - o).toNat else Sum.inr (o - x - 1).toNat
      left_inv := fun s ↦ by
        rcases s with n | n <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
        · split_ifs with h
          · congr 1; omega
          · omega
        · split_ifs with h
          · omega
          · congr 1; omega
      right_inv := fun x ↦ by
        dsimp only
        split_ifs with h
        · simp only [Sum.elim_inl]; omega
        · simp only [Sum.elim_inr]; omega }
  have h_split_lhs : ∑' x : ℤ, ENNReal.ofReal (π x * (f x - f o) ^ 2) =
      (∑' n : ℕ, ENNReal.ofReal (π (o + (n + 1 : ℕ)) * (f (o + (n + 1 : ℕ)) - f o) ^ 2)) +
      (∑' n : ℕ, ENNReal.ofReal (π (o - (n + 1 : ℕ)) * (f (o - (n + 1 : ℕ)) - f o) ^ 2)) := by
    rw [← e.tsum_eq, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
    simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
    congr 1
    rw [tsum_eq_zero_add' (f := fun n : ℕ ↦
      ENNReal.ofReal (π (o + (n : ℕ)) * (f (o + (n : ℕ)) - f o) ^ 2)) CompleteLattice.summable]
    rw [Nat.cast_zero, add_zero, sub_self, sq, mul_zero, mul_zero, ENNReal.ofReal_zero, zero_add]
  -- Apply the right-tail bound directly and via reflection `z ↦ -z`.
  have h_right := birthDeath_right_tail_ennreal hI hne hπ_out hπ_pos hπ_sum h_edge
    hqPlus_anti hqMinus_mono h_db ho f
  let I' : Set ℤ := {z | -z ∈ I}
  have hI' : I'.OrdConnected := ⟨fun _ hx _ hy _ hz ↦ by
    change -_ ∈ I
    exact hI.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
  have hne' : ∃ a ∈ I', ∃ b ∈ I', a ≠ b := by
    obtain ⟨a, ha, b, hb, hab⟩ := hne
    exact ⟨-a, by simpa [I'] using ha, -b, by simpa [I'] using hb, fun h ↦ hab (neg_inj.mp h)⟩
  let π' : ℤ → ℝ := fun z ↦ π (-z)
  let qPlus' : ℤ → ℝ := fun z ↦ qMinus (-z)
  let qMinus' : ℤ → ℝ := fun z ↦ qPlus (-z)
  let f' : ℤ → ℝ := fun z ↦ f (-z)
  have hπ'_out : ∀ x ∉ I', π' x = 0 := fun x hx ↦ hπ_out (-x) hx
  have hπ'_pos : ∀ x ∈ I', 0 < π' x := fun x hx ↦ hπ_pos (-x) hx
  have hπ'_sum : ∑' x : ℤ, π' x = 1 :=
    ((Equiv.neg ℤ).tsum_eq π).trans hπ_sum
  have h_edge' : ∀ x ∈ I', x + 1 ∈ I' → 0 < qPlus' x ∧ 0 < qMinus' (x + 1) := by
    intro x hx hx1
    have h1 : -(x + 1) ∈ I := hx1
    have h2 : -(x + 1) + 1 ∈ I := by
      have h_eq : -(x + 1) + 1 = -x := by omega
      rw [h_eq]
      exact hx
    have he := h_edge (-(x + 1)) h1 h2
    refine ⟨?_, he.1⟩
    have h_eq : -(x + 1) + 1 = -x := by omega
    rw [h_eq] at he
    exact he.2
  have hqPlus'_anti : AntitoneOn qPlus' I' := fun x hx y hy hxy ↦
    hqMinus_mono hy hx (neg_le_neg hxy)
  have hqMinus'_mono : MonotoneOn qMinus' I' := fun x hx y hy hxy ↦
    hqPlus_anti hy hx (neg_le_neg hxy)
  have h_db' : ∀ x ∈ I', x + 1 ∈ I' → π' x * qPlus' x = π' (x + 1) * qMinus' (x + 1) := by
    intro x hx hx1
    have h1 : -(x + 1) ∈ I := hx1
    have h2 : -(x + 1) + 1 ∈ I := by
      have h_eq : -(x + 1) + 1 = -x := by omega
      rw [h_eq]
      exact hx
    have hdb := h_db (-(x + 1)) h1 h2
    have h_eq : -(x + 1) + 1 = -x := by omega
    rw [h_eq] at hdb
    dsimp [π', qPlus', qMinus']
    linarith [hdb]
  have ho' : -o ∈ I' := by simpa [I'] using ho
  have hmin_eq : bdMinRate qPlus' qMinus' I' (-o) = bdMinRate qPlus qMinus I o := by
    rw [bdMinRate_def, bdMinRate_def]
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq, I', qPlus', qMinus',
      show -(-o - 1) = o + 1 by omega, show -(-o + 1) = o - 1 by omega]
    tauto
  have h_left_raw := birthDeath_right_tail_ennreal hI' hne' hπ'_out hπ'_pos hπ'_sum h_edge'
    hqPlus'_anti hqMinus'_mono h_db' ho' f'
  have h_left : (∑' n : ℕ, ENNReal.ofReal (π (o - (n + 1 : ℕ)) * (f (o - (n + 1 : ℕ)) - f o) ^ 2)) ≤
      ENNReal.ofReal (4 / (π o ^ 2 * bdMinRate qPlus qMinus I o)) *
        ∑' n : ℕ, ENNReal.ofReal (π (o - (n + 1 : ℕ)) * qPlus (o - (n + 1 : ℕ)) *
          (f (o - (n + 1 : ℕ) + 1) - f (o - (n + 1 : ℕ))) ^ 2) := by
    have h_lhs_eq : (fun n : ℕ ↦ ENNReal.ofReal
          (π' (-o + (n + 1 : ℕ)) * (f' (-o + (n + 1 : ℕ)) - f' (-o)) ^ 2)) =
        fun n : ℕ ↦ ENNReal.ofReal
          (π (o - (n + 1 : ℕ)) * (f (o - (n + 1 : ℕ)) - f o) ^ 2) := by
      ext n
      simp only [π', f', show -(-o + (n + 1 : ℕ)) = o - (n + 1 : ℕ) by omega, neg_neg]
    have h_const_eq : 4 / (π' (-o) ^ 2 * bdMinRate qPlus' qMinus' I' (-o)) =
        4 / (π o ^ 2 * bdMinRate qPlus qMinus I o) := by
      simp [π', hmin_eq]
    rw [h_lhs_eq, h_const_eq] at h_left_raw
    refine h_left_raw.trans (mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun n ↦ ?_) zero_le)
    by_cases hn : n ∈ {n : ℕ | -o + (n : ℕ) ∈ I' ∧ -o + (n + 1 : ℕ) ∈ I'}
    · rw [Set.indicator_of_mem hn]
      have hn1 : -o + (n : ℕ) ∈ I' := hn.1
      have hn2 : -o + (n + 1 : ℕ) ∈ I' := hn.2
      have h1 : o - (n + 1 : ℕ) ∈ I := by
        have h_eq : -(-o + (n + 1 : ℕ)) = o - (n + 1 : ℕ) := by omega
        rw [← h_eq]
        exact hn2
      have h2 : o - (n + 1 : ℕ) + 1 ∈ I := by
        have h_eq : -(-o + (n : ℕ)) = o - (n + 1 : ℕ) + 1 := by omega
        rw [← h_eq]
        exact hn1
      have hdb := h_db (o - (n + 1 : ℕ)) h1 h2
      have h_eq1 : -(-o + (n : ℕ)) = o - (n + 1 : ℕ) + 1 := by omega
      have h_eq2 : -(-o + (n + 1 : ℕ)) = o - (n + 1 : ℕ) := by omega
      have h_sq : (f' (-o + (n + 1 : ℕ)) - f' (-o + (n : ℕ))) ^ 2 =
          (f (o - (n + 1 : ℕ) + 1) - f (o - (n + 1 : ℕ))) ^ 2 := by
        simp only [f', h_eq1, h_eq2]
        ring
      have h_wt : π' (-o + (n : ℕ)) * qPlus' (-o + (n : ℕ)) =
          π (o - (n + 1 : ℕ)) * qPlus (o - (n + 1 : ℕ)) := by
        simp only [π', qPlus', h_eq1]
        exact hdb.symm
      rw [h_wt, h_sq]
    · rw [Set.indicator_of_notMem hn]
      exact zero_le
  have h_right' : (∑' n : ℕ, ENNReal.ofReal
        (π (o + (n + 1 : ℕ)) * (f (o + (n + 1 : ℕ)) - f o) ^ 2)) ≤
      ENNReal.ofReal (4 / (π o ^ 2 * bdMinRate qPlus qMinus I o)) *
        ∑' n : ℕ, ENNReal.ofReal (π (o + (n : ℕ)) * qPlus (o + (n : ℕ)) *
          (f (o + (n : ℕ) + 1) - f (o + (n : ℕ))) ^ 2) := by
    refine h_right.trans (mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun n ↦ ?_) zero_le)
    by_cases hn : n ∈ {n : ℕ | o + (n : ℕ) ∈ I ∧ o + (n + 1 : ℕ) ∈ I}
    · rw [Set.indicator_of_mem hn, Nat.cast_add, Nat.cast_one, ← add_assoc]
    · rw [Set.indicator_of_notMem hn]
      exact zero_le
  have h_split_rhs : ∑' x : ℤ, ENNReal.ofReal (π x * qPlus x * (f (x + 1) - f x) ^ 2) =
      (∑' n : ℕ, ENNReal.ofReal (π (o + (n : ℕ)) * qPlus (o + (n : ℕ)) *
        (f (o + (n : ℕ) + 1) - f (o + (n : ℕ))) ^ 2)) +
      (∑' n : ℕ, ENNReal.ofReal (π (o - (n + 1 : ℕ)) * qPlus (o - (n + 1 : ℕ)) *
        (f (o - (n + 1 : ℕ) + 1) - f (o - (n + 1 : ℕ))) ^ 2)) := by
    rw [← e.tsum_eq, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
    rfl
  calc ENNReal.ofReal Var[f; μπ]
      ≤ ∑' x : ℤ, ENNReal.ofReal (π x * (f x - f o) ^ 2) := hvar_le
    _ = (∑' n : ℕ, ENNReal.ofReal (π (o + (n + 1 : ℕ)) * (f (o + (n + 1 : ℕ)) - f o) ^ 2)) +
        (∑' n : ℕ, ENNReal.ofReal (π (o - (n + 1 : ℕ)) * (f (o - (n + 1 : ℕ)) - f o) ^ 2)) :=
        h_split_lhs
    _ ≤ ENNReal.ofReal (4 / (π o ^ 2 * bdMinRate qPlus qMinus I o)) *
          (∑' n : ℕ, ENNReal.ofReal (π (o + (n : ℕ)) * qPlus (o + (n : ℕ)) *
            (f (o + (n : ℕ) + 1) - f (o + (n : ℕ))) ^ 2)) +
        ENNReal.ofReal (4 / (π o ^ 2 * bdMinRate qPlus qMinus I o)) *
          (∑' n : ℕ, ENNReal.ofReal (π (o - (n + 1 : ℕ)) * qPlus (o - (n + 1 : ℕ)) *
            (f (o - (n + 1 : ℕ) + 1) - f (o - (n + 1 : ℕ))) ^ 2)) :=
        add_le_add h_right' h_left
    _ = ENNReal.ofReal (4 / (π o ^ 2 * bdMinRate qPlus qMinus I o)) *
        ∑' x : ℤ, ENNReal.ofReal (π x * qPlus x * (f (x + 1) - f x) ^ 2) := by
        rw [← mul_add, ← h_split_rhs]

/-- **Lemma 1 (`\label{pr:BDC}`): Poincaré inequality for attractive birth–death chains
(`ℝ` form, guarded by summability of the Dirichlet form).** -/
theorem birthDeath_poincare_real {I : Set ℤ} (hI : I.OrdConnected)
    (hne : ∃ a ∈ I, ∃ b ∈ I, a ≠ b) {π qPlus qMinus : ℤ → ℝ}
    (hπ_out : ∀ x ∉ I, π x = 0) (hπ_pos : ∀ x ∈ I, 0 < π x) (hπ_sum : ∑' x : ℤ, π x = 1)
    (hqPlus_nonneg : ∀ x, 0 ≤ qPlus x)
    (h_edge : ∀ x ∈ I, x + 1 ∈ I → 0 < qPlus x ∧ 0 < qMinus (x + 1))
    (hqPlus_anti : AntitoneOn qPlus I) (hqMinus_mono : MonotoneOn qMinus I)
    (h_db : ∀ x ∈ I, x + 1 ∈ I → π x * qPlus x = π (x + 1) * qMinus (x + 1))
    {μπ : Measure ℤ} (hμπ : ∀ x : ℤ, μπ {x} = ENNReal.ofReal (π x))
    {o : ℤ} (ho : o ∈ I) {f : ℤ → ℝ} (hf : MemLp f 2 μπ)
    (hsum : Summable fun x : ℤ ↦ π x * qPlus x * (f (x + 1) - f x) ^ 2) :
    Var[f; μπ] ≤ (4 / (π o ^ 2 * bdMinRate qPlus qMinus I o)) *
      ∑' x : ℤ, π x * qPlus x * (f (x + 1) - f x) ^ 2 := by
  have hπ_nn : ∀ x : ℤ, 0 ≤ π x := fun x ↦ by
    by_cases hx : x ∈ I
    · exact (hπ_pos x hx).le
    · simp [hπ_out x hx]
  have h_enn := birthDeath_poincare_ennreal hI hne hπ_out hπ_pos hπ_sum
    h_edge hqPlus_anti hqMinus_mono h_db hμπ ho hf
  have hC_nn : 0 ≤ 4 / (π o ^ 2 * bdMinRate qPlus qMinus I o) := by
    have := bdMinRate_pos hI hne h_edge ho
    positivity
  have hterm_nn : ∀ x : ℤ, 0 ≤ π x * qPlus x * (f (x + 1) - f x) ^ 2 := fun x ↦
    mul_nonneg (mul_nonneg (hπ_nn x) (hqPlus_nonneg x)) (sq_nonneg _)
  rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum, ← ENNReal.ofReal_mul hC_nn] at h_enn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nn (tsum_nonneg hterm_nn))).mp h_enn

end BirthDeath

end Papers.arxiv_2611_23180
