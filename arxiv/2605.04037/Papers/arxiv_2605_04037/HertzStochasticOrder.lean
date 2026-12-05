module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sambataro, Virginie Ehrlacher,
   "Model order reduction for parametrized variational inequalities: application to crowd
   motion", arXiv:2605.04037, https://arxiv.org/abs/2605.04037. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04037.HertzGreedyStep2

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Hertz Overlap Integral Derivatives and Single-Crossing Stochastic Dominance

This module formalizes the analytic differentiation and likelihood-ratio stochastic dominance
machinery in Subsection A.2 (`paper.tex:1487-1593`) of `arXiv:2605.04037v1`:

1. **Integral derivatives**: logarithmic radial derivative kernel
   $\eta_a(r) = \frac{r^2}{a(a^2 - r^2)}$, strict monotonicity of $r \mapsto \eta_a(r)$ on
   $[0, a)$, pointwise parameter derivative $\partial_a \varphi_a(r) = \varphi_a(r)\,\eta_a(r)$,
   and exact integral differentiation formulas for $\mathcal{X}'(a)$ and $\mathcal{Y}'(a)$.
2. **Single-crossing probability densities and stochastic dominance**: normalized overlap densities
   $p_a(r)$ and $q_a(r)$ on $[0, a]$, existence and uniqueness of the crossing radius
   $c \in (0, \underline{a})$ with $p_a < q_a$ on $(0, c)$ and $p_a > q_a$ on $(c, a)$, strict
   expectation inequality $\int_0^a \phi(r)\,p_a(r)\,\mathrm{d}r >
   \int_0^a \phi(r)\,q_a(r)\,\mathrm{d}r$ for strictly increasing $\phi$, and positivity of the
   Wronskian $\mathcal{X}'(a)\mathcal{Y}(a) - \mathcal{X}(a)\mathcal{Y}'(a) > 0$.

## Main declarations

* `Papers.arxiv_2605_04037.hertzEta`, `Papers.arxiv_2605_04037.strictMonoOn_hertzEta`,
  `Papers.arxiv_2605_04037.hasDerivAt_hertzShape_param`,
  `Papers.arxiv_2605_04037.hasDerivAt_hertzScalarX`,
  `Papers.arxiv_2605_04037.hasDerivAt_hertzScalarY`.
* `Papers.arxiv_2605_04037.hertzDensityP`, `Papers.arxiv_2605_04037.hertzDensityQ`,
  `Papers.arxiv_2605_04037.integral_hertzDensityP_and_Q_eq_one`,
  `Papers.arxiv_2605_04037.existsUnique_hertzDensity_crossing`,
  `Papers.arxiv_2605_04037.hertz_stochastic_order_Ico`,
  `Papers.arxiv_2605_04037.hertz_stochastic_order`.

## Source correspondence

* `paper.tex`, lines 1487-1593.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped BigOperators Topology

namespace Papers.arxiv_2605_04037

/-! ### Radial derivative kernel $\eta_a$ and integral derivatives (`lem:derivatives`) -/

/-- Logarithmic radial derivative kernel $\eta_a(r) := \frac{r^2}{a(a^2 - r^2)}$. -/
noncomputable def hertzEta (a r : ℝ) : ℝ :=
  r ^ 2 / (a * (a ^ 2 - r ^ 2))

lemma hertzEta_def (a r : ℝ) :
    hertzEta a r = r ^ 2 / (a * (a ^ 2 - r ^ 2)) := by rfl

/-- Strict monotonicity of $r \mapsto \eta_a(r)$ on $[0, a)$ for $a > 0$. -/
theorem strictMonoOn_hertzEta {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (hertzEta a) (Set.Ico 0 a) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [hertzEta_def, hertzEta_def]
  have hd₁ : 0 < a * (a ^ 2 - r₁ ^ 2) := by
    have hr₁_sq : r₁ ^ 2 < a ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg hr₁.1, abs_of_pos ha]; exact hr₁.2)
    exact mul_pos ha (by linarith)
  have hd₂ : 0 < a * (a ^ 2 - r₂ ^ 2) := by
    have hr₂_sq : r₂ ^ 2 < a ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg hr₂.1, abs_of_pos ha]; exact hr₂.2)
    exact mul_pos ha (by linarith)
  rw [div_lt_div_iff₀ hd₁ hd₂]
  have hr_sq : r₁ ^ 2 < r₂ ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg hr₁.1, abs_of_nonneg hr₂.1]; exact hlt)
  have ha3 : 0 < a ^ 3 := pow_pos ha 3
  nlinarith

/-- Pointwise parameter derivative $\partial_a \varphi_a(r) = \varphi_a(r)\,\eta_a(r)$ for
$0 \le r < a$. -/
theorem hasDerivAt_hertzShape_param {a r : ℝ} (hr_nn : 0 ≤ r) (hr_lt : r < a) :
    HasDerivAt (fun u ↦ hertzShape u r) (hertzShape a r * hertzEta a r) a := by
  have ha : 0 < a := hr_nn.trans_lt hr_lt
  have hw_pos : 0 < 1 - r ^ 2 / a ^ 2 := by
    have hsq : r ^ 2 < a ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg hr_nn, abs_of_pos ha]; exact hr_lt)
    have hdiv : r ^ 2 / a ^ 2 < 1 := (div_lt_one (sq_pos_of_pos ha)).mpr hsq
    linarith
  have hd_u2 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * a) a :=
    (hasDerivAt_pow 2 a).congr_deriv (by norm_num)
  have hd_inv : HasDerivAt (fun u : ℝ ↦ (u ^ 2)⁻¹) (-(2 * a) / (a ^ 2) ^ 2) a :=
    hd_u2.inv (pow_ne_zero 2 ha.ne')
  have hd_inner : HasDerivAt (fun u : ℝ ↦ 1 - r ^ 2 / u ^ 2) (2 * r ^ 2 / a ^ 3) a := by
    have hmul : HasDerivAt (fun u : ℝ ↦ r ^ 2 * (u ^ 2)⁻¹)
        (r ^ 2 * (-(2 * a) / (a ^ 2) ^ 2)) a := hd_inv.const_mul (r ^ 2)
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - r ^ 2 * (u ^ 2)⁻¹)
        (0 - r ^ 2 * (-(2 * a) / (a ^ 2) ^ 2)) a := (hasDerivAt_const a (1 : ℝ)).sub hmul
    simp_rw [← div_eq_mul_inv] at hsub
    exact hsub.congr_deriv (by field_simp [ha.ne']; ring)
  have hd_sqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - r ^ 2 / u ^ 2))
      ((1 / (2 * Real.sqrt (1 - r ^ 2 / a ^ 2))) * (2 * r ^ 2 / a ^ 3)) a :=
    (Real.hasDerivAt_sqrt hw_pos.ne').comp a hd_inner
  have hev : (fun u : ℝ ↦ Real.sqrt (1 - r ^ 2 / u ^ 2)) =ᶠ[nhds a] fun u ↦ hertzShape u r := by
    have hmid_lt : (r + a) / 2 < a := by linarith
    filter_upwards [Ioo_mem_nhds hmid_lt (lt_add_one a)] with u hu
    have hr_le_u : |r| ≤ u := by rw [abs_of_nonneg hr_nn]; linarith [hu.1]
    exact (hertzShape_of_abs_le hr_le_u).symm
  refine (hd_sqrt.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [hertzShape_of_abs_le (by rw [abs_of_nonneg hr_nn]; exact hr_lt.le), hertzEta_def]
  set S := Real.sqrt (1 - r ^ 2 / a ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hw_pos
  have hS2 : S ^ 2 = 1 - r ^ 2 / a ^ 2 := Real.sq_sqrt hw_pos.le
  have ha_sub : a ^ 2 - r ^ 2 ≠ 0 := by
    have hsq : r ^ 2 < a ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg hr_nn, abs_of_pos ha]; exact hr_lt)
    linarith
  field_simp [hS_pos.ne', ha.ne', ha_sub]
  rw [hS2]
  field_simp [ha.ne']

private lemma sin_mul_image_Ioo {a : ℝ} (ha : 0 < a) :
    (fun θ : ℝ ↦ a * Real.sin θ) '' Set.Ioo 0 (Real.pi / 2) = Set.Ioo 0 a := by
  ext r
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hsin_lt : Real.sin θ < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.strictMonoOn_sin
        ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2
    exact ⟨mul_pos ha hsin_pos, by nlinarith⟩
  · intro hr
    let θ : ℝ := Real.arcsin (r / a)
    have hdiv_pos : 0 < r / a := div_pos hr.1 ha
    have hdiv_lt : r / a < 1 := (div_lt_one ha).mpr hr.2
    refine ⟨θ, ⟨?_, ?_⟩, ?_⟩
    · rw [← Real.arcsin_zero]
      exact Real.strictMonoOn_arcsin (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1)
        ⟨by linarith, hdiv_lt.le⟩ hdiv_pos
    · rw [← Real.arcsin_one]
      exact Real.strictMonoOn_arcsin ⟨by linarith, hdiv_lt.le⟩
        (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1) hdiv_lt
    · dsimp [θ]
      rw [Real.sin_arcsin (by linarith) hdiv_lt.le, mul_div_cancel₀ _ ha.ne']

/-- Integrability of $\varphi_{\overline{a}}(r)\,\partial_a \varphi_a(r)$ on $[0, a]$ and exact
differentiation formula $\mathcal{X}'(a) = 2 \int_0^a \varphi_{\overline{a}}(r)\,
\partial_a \varphi_a(r)\,\mathrm{d}r$ for $a \in (\underline{a}, \overline{a})$. -/
theorem hasDerivAt_hertzScalarX {aMin aMax a : ℝ}
    (haMin : 0 < aMin) (ha : a ∈ Set.Ioo aMin aMax) :
    IntervalIntegrable (fun r ↦ hertzShape aMax r * (hertzShape a r * hertzEta a r))
        volume 0 a ∧
      HasDerivAt (hertzScalarX aMax)
        (2 * ∫ r in (0 : ℝ)..a, hertzShape aMax r * (hertzShape a r * hertzEta a r)) a ∧
      (2 * ∫ r in (0 : ℝ)..a, hertzShape aMax r * deriv (fun u ↦ hertzShape u r) a) =
        2 * ∫ r in (0 : ℝ)..a, hertzShape aMax r * (hertzShape a r * hertzEta a r) := by
  have ha_pos : 0 < a := haMin.trans ha.1
  have haMax_pos : 0 < aMax := ha_pos.trans ha.2
  let s : Set ℝ := Set.Ioo 0 (Real.pi / 2)
  let f : ℝ → ℝ := fun θ ↦ a * Real.sin θ
  let f' : ℝ → ℝ := fun θ ↦ a * Real.cos θ
  let g : ℝ → ℝ := fun r ↦ hertzShape aMax r * (hertzShape a r * hertzEta a r)
  have hf_deriv : ∀ θ ∈ s, HasDerivWithinAt f (f' θ) s θ :=
    fun θ _ ↦ ((Real.hasDerivAt_sin θ).const_mul a).hasDerivWithinAt
  have hf_inj : InjOn f s := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hsin_eq : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ ha_pos.ne' heq
    exact Real.strictMonoOn_sin.injOn
      ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2.le⟩
      ⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2.le⟩ hsin_eq
  have himg : f '' s = Set.Ioo 0 a := sin_mul_image_Ioo ha_pos
  have hpull_eq : ∀ θ ∈ s,
      |f' θ| • g (f θ) =
        Real.sin θ ^ 2 * Real.sqrt (1 - (a / aMax) ^ 2 * Real.sin θ ^ 2) := by
    intro θ hθ
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hfθ_mem : f θ ∈ Set.Ioo 0 a := himg ▸ Set.mem_image_of_mem f hθ
    have habs_f' : |f' θ| = a * Real.cos θ := abs_of_pos (mul_pos ha_pos hcos_pos)
    have hshape_a : hertzShape a (f θ) = Real.cos θ := by
      rw [hertzShape_of_abs_le (by rw [abs_of_pos hfθ_mem.1]; exact hfθ_mem.2.le)]
      have hdiv : (a * Real.sin θ) ^ 2 / a ^ 2 = Real.sin θ ^ 2 := by field_simp [ha_pos.ne']
      dsimp [f]
      rw [hdiv, ← Real.cos_sq', Real.sqrt_sq hcos_pos.le]
    have hshape_max : hertzShape aMax (f θ) =
        Real.sqrt (1 - (a / aMax) ^ 2 * Real.sin θ ^ 2) := by
      rw [hertzShape_of_abs_le (by rw [abs_of_pos hfθ_mem.1]; exact (hfθ_mem.2.trans ha.2).le)]
      dsimp [f]
      congr 2
      ring
    have heta : hertzEta a (f θ) = Real.sin θ ^ 2 / (a * Real.cos θ ^ 2) := by
      rw [hertzEta_def]
      dsimp [f]
      have hsub : a ^ 2 - (a * Real.sin θ) ^ 2 = a ^ 2 * Real.cos θ ^ 2 := by
        rw [Real.cos_sq']; ring
      rw [hsub]
      field_simp [ha_pos.ne', hcos_pos.ne']
    dsimp [g]
    rw [habs_f', hshape_max, hshape_a, heta]
    field_simp [ha_pos.ne', hcos_pos.ne']
  have hpull_cont : Continuous fun θ : ℝ ↦
      Real.sin θ ^ 2 * Real.sqrt (1 - (a / aMax) ^ 2 * Real.sin θ ^ 2) := by fun_prop
  have hpull_int_s : IntegrableOn (fun θ ↦ |f' θ| • g (f θ)) s volume := by
    refine (hpull_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun ?_
      measurableSet_Ioo
    intro θ hθ
    exact (hpull_eq θ hθ).symm
  have hg_int_ioo : IntegrableOn g (Set.Ioo 0 a) volume := by
    rw [← himg]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo hf_deriv hf_inj g).mpr hpull_int_s
  have hg_int_ioc : IntegrableOn g (Set.Ioc 0 a) volume :=
    hg_int_ioo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hg_ivl : IntervalIntegrable g volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha_pos.le).mpr hg_int_ioc
  have hint_eq : 2 * (∫ r in (0 : ℝ)..a, g r) = hertzUnitJDeriv (a / aMax) := by
    rw [intervalIntegral.integral_of_le ha_pos.le, integral_Ioc_eq_integral_Ioo, ← himg,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hf_deriv hf_inj g]
    have hcongr : (∫ θ in s, |f' θ| • g (f θ)) =
        ∫ θ in s, Real.sin θ ^ 2 * Real.sqrt (1 - (a / aMax) ^ 2 * Real.sin θ ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioo hpull_eq
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity),
      hertzUnitJDeriv_def]
  have hX_scale : ∀ᶠ x in nhds a, hertzScalarX aMax x = aMax * hertzUnitJ (x / aMax) := by
    filter_upwards [Ioo_mem_nhds ha_pos ha.2] with x hx
    rw [hertzScalarX_def, hertzOverlapJ_eq_trigIntegral hx.1 hx.2.le, hertzUnitJ_def]
    have hx_eq : 2 * x = aMax * (2 * (x / aMax)) := by field_simp [haMax_pos.ne']
    rw [hx_eq, mul_assoc]
  have hρ_ioo : a / aMax ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos ha_pos haMax_pos, (div_lt_one haMax_pos).mpr ha.2⟩
  have hd_scale : HasDerivAt (fun x : ℝ ↦ aMax * hertzUnitJ (x / aMax))
      (hertzUnitJDeriv (a / aMax)) a := by
    have hd_div : HasDerivAt (fun x : ℝ ↦ x / aMax) (1 / aMax) a :=
      ((hasDerivAt_id a).div_const aMax).congr_deriv (by ring)
    exact (((hasDerivAt_hertzUnitJ hρ_ioo).comp a hd_div).const_mul aMax).congr_deriv
      (by field_simp [haMax_pos.ne'])
  have hd_X : HasDerivAt (hertzScalarX aMax) (2 * ∫ r in (0 : ℝ)..a, g r) a := by
    rw [hint_eq]
    exact hd_scale.congr_of_eventuallyEq hX_scale
  have hderiv_congr :
      (2 * ∫ r in (0 : ℝ)..a, hertzShape aMax r * deriv (fun u ↦ hertzShape u r) a) =
        2 * ∫ r in (0 : ℝ)..a, g r := by
    congr 1
    rw [intervalIntegral.integral_of_le ha_pos.le, intervalIntegral.integral_of_le ha_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [(hasDerivAt_hertzShape_param hr.1.le hr.2).deriv]
  exact ⟨hg_ivl, hd_X, hderiv_congr⟩

/-- Exact differentiation formula $\mathcal{Y}'(a) = 2 \int_0^{\underline{a}}
\varphi_{\underline{a}}(r)\,\partial_a \varphi_a(r)\,\mathrm{d}r$ for
$a \in (\underline{a}, \overline{a})$. -/
theorem hasDerivAt_hertzScalarY {aMin aMax a : ℝ}
    (haMin : 0 < aMin) (ha : a ∈ Set.Ioo aMin aMax) :
    HasDerivAt (hertzScalarY aMin)
        (2 * ∫ r in (0 : ℝ)..aMin, hertzShape aMin r * (hertzShape a r * hertzEta a r)) a ∧
      (2 * ∫ r in (0 : ℝ)..aMin, hertzShape aMin r * deriv (fun u ↦ hertzShape u r) a) =
        2 * ∫ r in (0 : ℝ)..aMin, hertzShape aMin r * (hertzShape a r * hertzEta a r) := by
  let l : ℝ := (aMin + a) / 2
  let u : ℝ := a + 1
  have hlu : a ∈ Set.Ioo l u := ⟨by dsimp [l]; linarith [ha.1], by dsimp [u]; linarith⟩
  have hl_gt : aMin < l := by dsimp [l]; linarith [ha.1]
  let F : ℝ → ℝ → ℝ := fun x r ↦
    2 * hertzShape aMin r * Real.sqrt (1 - r ^ 2 / x ^ 2)
  let F' : ℝ → ℝ → ℝ := fun x r ↦
    2 * hertzShape aMin r * (Real.sqrt (1 - r ^ 2 / x ^ 2) * hertzEta x r)
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc l u ×ˢ Set.Icc 0 aMin) := by
    have h1 : Continuous fun p : ℝ × ℝ ↦ 2 * hertzShape aMin p.2 :=
      continuous_const.mul ((continuous_hertzShape haMin).comp continuous_snd)
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (1 - p.2 ^ 2 / p.1 ^ 2))
        (Set.Icc l u ×ˢ Set.Icc 0 aMin) := by
      refine Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub ?_)
      refine ContinuousOn.div (continuousOn_snd.pow 2) (continuousOn_fst.pow 2) ?_
      rintro ⟨x, _⟩ ⟨hx, _⟩
      exact pow_ne_zero 2 (haMin.trans (hl_gt.trans_le hx.1)).ne'
    exact h1.continuousOn.mul h2
  have hF'_cont : ContinuousOn (Function.uncurry F') (Set.Icc l u ×ˢ Set.Icc 0 aMin) := by
    have h1 : Continuous fun p : ℝ × ℝ ↦ 2 * hertzShape aMin p.2 :=
      continuous_const.mul ((continuous_hertzShape haMin).comp continuous_snd)
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (1 - p.2 ^ 2 / p.1 ^ 2))
        (Set.Icc l u ×ˢ Set.Icc 0 aMin) := by
      refine Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub ?_)
      refine ContinuousOn.div (continuousOn_snd.pow 2) (continuousOn_fst.pow 2) ?_
      rintro ⟨x, _⟩ ⟨hx, _⟩
      exact pow_ne_zero 2 (haMin.trans (hl_gt.trans_le hx.1)).ne'
    have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ hertzEta p.1 p.2)
        (Set.Icc l u ×ˢ Set.Icc 0 aMin) := by
      dsimp [hertzEta]
      refine ContinuousOn.div (continuousOn_snd.pow 2)
        (continuousOn_fst.mul ((continuousOn_fst.pow 2).sub (continuousOn_snd.pow 2))) ?_
      rintro ⟨x, r⟩ ⟨hx, hr⟩
      have hx_pos : 0 < x := haMin.trans (hl_gt.trans_le hx.1)
      have hr_lt_x : r < x := hr.2.trans_lt (hl_gt.trans_le hx.1)
      have hsq : r ^ 2 < x ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_nonneg hr.1, abs_of_pos hx_pos]; exact hr_lt_x)
      exact mul_ne_zero hx_pos.ne' (by linarith)
    exact h1.continuousOn.mul (h2.mul h3)
  have hderiv_pt : ∀ x ∈ Set.Ioo l u, ∀ r ∈ Set.Icc (0 : ℝ) aMin,
      HasDerivAt (fun y ↦ F y r) (F' x r) x := by
    intro x hx r hr
    have hr_lt_x : r < x := hr.2.trans_lt (hl_gt.trans hx.1)
    have hd := (hasDerivAt_hertzShape_param hr.1 hr_lt_x).const_mul (2 * hertzShape aMin r)
    have hev : (fun y : ℝ ↦ 2 * hertzShape aMin r * hertzShape y r) =ᶠ[nhds x] fun y ↦ F y r := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      have hr_le_y : |r| ≤ y := by
        rw [abs_of_nonneg hr.1]
        exact (hr.2.trans_lt (hl_gt.trans hy.1)).le
      dsimp [F]
      rw [hertzShape_of_abs_le (u := y) hr_le_y]
    refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    dsimp [F']
    rw [hertzShape_of_abs_le (u := x) (by rw [abs_of_nonneg hr.1]; exact hr_lt_x.le)]
  have hint := hasDerivAt_intervalIntegral_of_continuousOn haMin.le hlu hF_cont hF'_cont hderiv_pt
  have hY_ev : (fun x ↦ ∫ r in (0 : ℝ)..aMin, F x r) =ᶠ[nhds a] hertzScalarY aMin := by
    filter_upwards [Ioo_mem_nhds hlu.1 hlu.2] with x hx
    rw [hertzScalarY_def, hertzOverlapJ_eq_two_mul_integral_Icc haMin (hl_gt.trans hx.1).le,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le haMin.le, Set.mem_Icc] at hr
    dsimp [F]
    rw [hertzShape_of_abs_le (u := aMin) (by rw [abs_of_nonneg hr.1]; exact hr.2)]
    ring
  have hrhs_eq : (∫ r in (0 : ℝ)..aMin, F' a r) =
      2 * ∫ r in (0 : ℝ)..aMin, hertzShape aMin r * (hertzShape a r * hertzEta a r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le haMin.le, Set.mem_Icc] at hr
    dsimp [F']
    rw [hertzShape_of_abs_le (u := a) (by rw [abs_of_nonneg hr.1]; exact (hr.2.trans_lt ha.1).le)]
    ring
  have hderiv_congr :
      (2 * ∫ r in (0 : ℝ)..aMin, hertzShape aMin r * deriv (fun u ↦ hertzShape u r) a) =
        2 * ∫ r in (0 : ℝ)..aMin, hertzShape aMin r * (hertzShape a r * hertzEta a r) := by
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le haMin.le, Set.mem_Icc] at hr
    rw [(hasDerivAt_hertzShape_param hr.1 (hr.2.trans_lt ha.1)).deriv]
  exact ⟨(hint.congr_of_eventuallyEq hY_ev.symm).congr_deriv hrhs_eq, hderiv_congr⟩

/-! ### Single-crossing densities and stochastic dominance (`lem:stochastic-order`) -/

/-- Upper-overlap probability density
$p_a(r) := \frac{2\,\varphi_{\overline{a}}(r)\,\varphi_a(r)\,\mathbf{1}_{[0, a]}(r)}
{\mathcal{X}(a)}$. -/
noncomputable def hertzDensityP (aMax a r : ℝ) : ℝ :=
  if r ∈ Set.Icc 0 a then 2 * hertzShape aMax r * hertzShape a r / hertzScalarX aMax a else 0

/-- Lower-overlap probability density
$q_a(r) := \frac{2\,\varphi_{\underline{a}}(r)\,\varphi_a(r)\,\mathbf{1}_{[0, \underline{a}]}(r)}
{\mathcal{Y}(a)}$. -/
noncomputable def hertzDensityQ (aMin a r : ℝ) : ℝ :=
  if r ∈ Set.Icc 0 aMin then 2 * hertzShape aMin r * hertzShape a r / hertzScalarY aMin a else 0

lemma hertzScalarY_pos {aMin a : ℝ} (haMin : 0 < aMin) (ha_le : aMin ≤ a) :
    0 < hertzScalarY aMin a := by
  rw [hertzScalarY_def, hertzOverlapJ_eq_two_mul_integral_Icc haMin ha_le]
  have hcont : Continuous fun r : ℝ ↦
      Real.sqrt (1 - r ^ 2 / aMin ^ 2) * Real.sqrt (1 - r ^ 2 / a ^ 2) := by fun_prop
  rw [intervalIntegral.integral_of_le haMin.le]
  refine mul_pos (by norm_num) ?_
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg
    (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self),
    Measure.restrict_apply' measurableSet_Ioc]
  let r₀ : ℝ := aMin / 2
  have hr₀_pos : 0 < Real.sqrt (1 - r₀ ^ 2 / aMin ^ 2) * Real.sqrt (1 - r₀ ^ 2 / a ^ 2) := by
    have ha_pos : 0 < a := haMin.trans_le ha_le
    have h1 : r₀ ^ 2 / aMin ^ 2 < 1 := by
      rw [div_lt_one (sq_pos_of_pos haMin)]
      dsimp [r₀]; nlinarith
    have h2 : r₀ ^ 2 / a ^ 2 < 1 := by
      rw [div_lt_one (sq_pos_of_pos ha_pos)]
      dsimp [r₀]; nlinarith
    exact mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
  exact ((hcont.isOpen_support.inter isOpen_Ioo).measure_pos volume
    ⟨r₀, ne_of_gt hr₀_pos, by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩).trans_le
    (measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self))

lemma hertzScalarY_lt_hertzScalarX {aMin aMax a : ℝ}
    (haMin : 0 < aMin) (ha : a ∈ Set.Ioo aMin aMax) :
    hertzScalarY aMin a < hertzScalarX aMax a := by
  have ha_pos : 0 < a := haMin.trans ha.1
  have haMax_pos : 0 < aMax := ha_pos.trans ha.2
  rw [hertzScalarY_def, hertzScalarX_def,
    hertzOverlapJ_eq_two_mul_integral_Icc haMin ha.1.le,
    hertzOverlapJ_eq_two_mul_integral_Icc ha_pos ha.2.le]
  let fY : ℝ → ℝ := fun r ↦ Real.sqrt (1 - r ^ 2 / aMin ^ 2) * Real.sqrt (1 - r ^ 2 / a ^ 2)
  let fX : ℝ → ℝ := fun r ↦ Real.sqrt (1 - r ^ 2 / a ^ 2) * Real.sqrt (1 - r ^ 2 / aMax ^ 2)
  have hfY_cont : Continuous fY := by dsimp [fY]; fun_prop
  have hfX_cont : Continuous fX := by dsimp [fX]; fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hfX_cont.intervalIntegrable (μ := volume) 0 aMin)
    (hfX_cont.intervalIntegrable (μ := volume) aMin a)
  have hle_left : (∫ r in (0 : ℝ)..aMin, fY r) ≤ ∫ r in (0 : ℝ)..aMin, fX r := by
    refine intervalIntegral.integral_mono_on haMin.le
      (hfY_cont.intervalIntegrable 0 aMin) (hfX_cont.intervalIntegrable 0 aMin) fun r hr ↦ ?_
    dsimp [fY, fX]
    rw [mul_comm (Real.sqrt (1 - r ^ 2 / a ^ 2))]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    have hsq : aMin ^ 2 ≤ aMax ^ 2 :=
      sq_le_sq' (by linarith) (ha.1.trans ha.2).le
    have hdiv : r ^ 2 / aMax ^ 2 ≤ r ^ 2 / aMin ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg r) (sq_pos_of_pos haMin) hsq
    linarith
  have hpos_right : 0 < ∫ r in aMin..a, fX r := by
    rw [intervalIntegral.integral_of_le ha.1.le,
      MeasureTheory.integral_pos_iff_support_of_nonneg
        (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (hfX_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self),
      Measure.restrict_apply' measurableSet_Ioc]
    let m : ℝ := (aMin + a) / 2
    have hm_pos : 0 < fX m := by
      have hm1 : m ^ 2 < a ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos (by dsimp [m]; linarith), abs_of_pos ha_pos]
        dsimp [m]; linarith [ha.1])
      have hm2 : m ^ 2 < aMax ^ 2 := hm1.trans (sq_lt_sq.mpr (by
        rw [abs_of_pos ha_pos, abs_of_pos haMax_pos]; exact ha.2))
      exact mul_pos (Real.sqrt_pos.mpr (by linarith [(div_lt_one (sq_pos_of_pos ha_pos)).mpr hm1]))
        (Real.sqrt_pos.mpr (by linarith [(div_lt_one (sq_pos_of_pos haMax_pos)).mpr hm2]))
    exact ((hfX_cont.isOpen_support.inter isOpen_Ioo).measure_pos volume
      ⟨m, ne_of_gt hm_pos, by dsimp [m]; linarith [ha.1], by dsimp [m]; linarith [ha.1]⟩).trans_le
      (measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self))
  change 2 * ∫ r in (0 : ℝ)..aMin, fY r < 2 * ∫ r in (0 : ℝ)..a, fX r
  linarith

lemma hertzScalarX_pos {aMax a : ℝ} (ha : 0 < a) (ha_le : a ≤ aMax) :
    0 < hertzScalarX aMax a := by
  rcases eq_or_lt_of_le ha_le with rfl | hlt
  · rw [hertzScalarX_def, hertzOverlapJ_self ha]
    positivity
  · exact (hertzScalarY_pos (aMin := a / 2) (a := a) (by linarith) (by linarith)).trans
      (hertzScalarY_lt_hertzScalarX (by linarith) ⟨by linarith, hlt⟩)

private lemma continuousOn_hertzDensityP_and_Q {aMin aMax a : ℝ}
    (haMin : 0 < aMin) (ha : a ∈ Set.Ioo aMin aMax) :
    ContinuousOn (hertzDensityP aMax a) (Set.Icc 0 a) ∧
      ContinuousOn (hertzDensityQ aMin a) (Set.Icc 0 a) := by
  have ha_pos : 0 < a := haMin.trans ha.1
  refine ⟨?_, ?_⟩
  · have heq : Set.EqOn (hertzDensityP aMax a)
        (fun r ↦ 2 * hertzShape aMax r * hertzShape a r / hertzScalarX aMax a)
        (Set.Icc 0 a) := fun r hr ↦ by simp [hertzDensityP, hr]
    exact (((continuous_const.mul (continuous_hertzShape (ha_pos.trans ha.2))).mul
      (continuous_hertzShape ha_pos)).div_const _).continuousOn.congr heq
  · have heq : Set.EqOn (hertzDensityQ aMin a)
        (fun r ↦ 2 * hertzShape aMin r * hertzShape a r / hertzScalarY aMin a)
        (Set.Icc 0 a) := by
      intro r hr
      simp only [hertzDensityQ]
      split_ifs with hmem
      · rfl
      · have hr_gt : aMin < r := not_le.mp fun hle ↦ hmem ⟨hr.1, hle⟩
        rw [hertzShape_of_lt_abs (u := aMin) (by rw [abs_of_nonneg hr.1]; exact hr_gt)]
        simp
    exact (((continuous_const.mul (continuous_hertzShape haMin)).mul
      (continuous_hertzShape ha_pos)).div_const _).continuousOn.congr heq

/-- Unit normalization $\int_0^a p_a(r)\,\mathrm{d}r = 1$ and $\int_0^a q_a(r)\,\mathrm{d}r = 1$
of the probability densities $p_a$ and $q_a$. -/
theorem integral_hertzDensityP_and_Q_eq_one {aMin aMax a : ℝ}
    (haMin : 0 < aMin) (ha : a ∈ Set.Ioo aMin aMax) :
    (∫ r in (0 : ℝ)..a, hertzDensityP aMax a r) = 1 ∧
      (∫ r in (0 : ℝ)..a, hertzDensityQ aMin a r) = 1 := by
  have ha_pos : 0 < a := haMin.trans ha.1
  have hY_pos := hertzScalarY_pos haMin ha.1.le
  have hX_pos := hY_pos.trans (hertzScalarY_lt_hertzScalarX haMin ha)
  refine ⟨?_, ?_⟩
  · have hcongr : (∫ r in (0 : ℝ)..a, hertzDensityP aMax a r) =
        ∫ r in (0 : ℝ)..a, (2 / hertzScalarX aMax a) *
          (Real.sqrt (1 - r ^ 2 / a ^ 2) * Real.sqrt (1 - r ^ 2 / aMax ^ 2)) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le ha_pos.le] at hr
      simp only [hertzDensityP, hr, ↓reduceIte]
      rw [hertzShape_of_abs_le (u := aMax)
          (by rw [abs_of_nonneg hr.1]; exact (hr.2.trans_lt ha.2).le),
        hertzShape_of_abs_le (u := a) (by rw [abs_of_nonneg hr.1]; exact hr.2)]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, div_mul_eq_mul_div,
      div_eq_one_iff_eq hX_pos.ne']
    simpa [hertzScalarX_def] using (hertzOverlapJ_eq_two_mul_integral_Icc ha_pos ha.2.le).symm
  · have hq_cont : ContinuousOn (fun r ↦ 2 * hertzShape aMin r * hertzShape a r /
        hertzScalarY aMin a) (Set.Icc 0 a) :=
      (((continuous_const.mul (continuous_hertzShape haMin)).mul
        (continuous_hertzShape ha_pos)).div_const _).continuousOn
    have hq_eq : ∀ r ∈ Set.uIcc (0 : ℝ) a,
        hertzDensityQ aMin a r =
          2 * hertzShape aMin r * hertzShape a r / hertzScalarY aMin a := by
      intro r hr
      rw [Set.uIcc_of_le ha_pos.le] at hr
      simp only [hertzDensityQ]
      split_ifs with hmem
      · rfl
      · have hr_gt : aMin < r := not_le.mp fun hle ↦ hmem ⟨hr.1, hle⟩
        rw [hertzShape_of_lt_abs (u := aMin) (by rw [abs_of_nonneg hr.1]; exact hr_gt)]
        simp
    rw [intervalIntegral.integral_congr hq_eq]
    have hsub_left : Set.uIcc (0 : ℝ) aMin ⊆ Set.Icc 0 a := by
      rw [Set.uIcc_of_le haMin.le]
      exact Set.Icc_subset_Icc_right ha.1.le
    have hsub_right : Set.uIcc aMin a ⊆ Set.Icc 0 a := by
      rw [Set.uIcc_of_le ha.1.le]
      exact Set.Icc_subset_Icc_left haMin.le
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hq_cont.mono hsub_left).intervalIntegrable (μ := volume))
      ((hq_cont.mono hsub_right).intervalIntegrable (μ := volume))
    have htail_zero : (∫ r in aMin..a,
        2 * hertzShape aMin r * hertzShape a r / hertzScalarY aMin a) = 0 := by
      have h0 : ∀ r ∈ Set.uIoc aMin a,
          2 * hertzShape aMin r * hertzShape a r / hertzScalarY aMin a = 0 := by
        intro r hr
        rw [Set.uIoc_of_le ha.1.le, Set.mem_Ioc] at hr
        rw [hertzShape_of_lt_abs (u := aMin) (by rw [abs_of_pos (haMin.trans hr.1)]; exact hr.1)]
        simp
      rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall h0)]
      simp
    have hhead : (∫ r in (0 : ℝ)..aMin,
        2 * hertzShape aMin r * hertzShape a r / hertzScalarY aMin a) = 1 := by
      have hc : (∫ r in (0 : ℝ)..aMin,
          2 * hertzShape aMin r * hertzShape a r / hertzScalarY aMin a) =
          (1 / hertzScalarY aMin a) *
            (2 * ∫ r in (0 : ℝ)..aMin,
              Real.sqrt (1 - r ^ 2 / aMin ^ 2) * Real.sqrt (1 - r ^ 2 / a ^ 2)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [Set.uIcc_of_le haMin.le, Set.mem_Icc] at hr
        rw [hertzShape_of_abs_le (u := aMin) (by rw [abs_of_nonneg hr.1]; exact hr.2),
          hertzShape_of_abs_le (u := a) (by rw [abs_of_nonneg hr.1]; exact (hr.2.trans_lt ha.1).le)]
        ring
      rw [hc, ← hertzOverlapJ_eq_two_mul_integral_Icc haMin ha.1.le, ← hertzScalarY_def,
        one_div_mul_cancel hY_pos.ne']
    linarith [hsplit, hhead, htail_zero]

private lemma sq_sign_iff_of_nonneg {fac A₁ A₂ den r c : ℝ}
    (hfac : 0 < fac) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hden : 0 < den)
    (hr : 0 < r) (hc : 0 < c) (hsq : A₁ ^ 2 - A₂ ^ 2 = den * (r ^ 2 - c ^ 2)) :
    (fac * (A₁ - A₂) < 0 ↔ r < c) ∧ (0 < fac * (A₁ - A₂) ↔ c < r) := by
  refine ⟨⟨fun hneg ↦ ?_, fun hr_lt ↦ ?_⟩, ⟨fun hpos ↦ ?_, fun hr_gt ↦ ?_⟩⟩
  · have hA_lt : A₁ < A₂ := by nlinarith
    have hsq_lt : A₁ ^ 2 < A₂ ^ 2 := by nlinarith
    have hr2_lt : r ^ 2 < c ^ 2 := by nlinarith
    nlinarith
  · have hr2_lt : r ^ 2 < c ^ 2 := by nlinarith
    have hsq_lt : A₁ ^ 2 < A₂ ^ 2 := by nlinarith
    have hA_lt : A₁ < A₂ := by nlinarith
    exact mul_neg_of_pos_of_neg hfac (sub_neg.mpr hA_lt)
  · have hA_gt : A₂ < A₁ := by nlinarith
    have hsq_gt : A₂ ^ 2 < A₁ ^ 2 := by nlinarith
    have hr2_gt : c ^ 2 < r ^ 2 := by nlinarith
    nlinarith
  · have hr2_gt : c ^ 2 < r ^ 2 := by nlinarith
    have hsq_gt : A₂ ^ 2 < A₁ ^ 2 := by nlinarith
    have hA_gt : A₂ < A₁ := by nlinarith
    exact mul_pos hfac (sub_pos.mpr hA_gt)

/-- Existence and uniqueness of the single-crossing radius $c \in (0, \underline{a})$ for the
probability densities $p_a$ and $q_a$ when $a \in (\underline{a}, \overline{a})$. -/
theorem existsUnique_hertzDensity_crossing {aMin aMax a : ℝ}
    (haMin : 0 < aMin) (ha : a ∈ Set.Ioo aMin aMax) :
    ∃! c : ℝ, c ∈ Set.Ioo 0 aMin ∧
      (∀ r ∈ Set.Ioo 0 c, hertzDensityP aMax a r - hertzDensityQ aMin a r < 0) ∧
      (∀ r ∈ Set.Ioo c a, 0 < hertzDensityP aMax a r - hertzDensityQ aMin a r) := by
  have ha_pos : 0 < a := haMin.trans ha.1
  have haMax_pos : 0 < aMax := ha_pos.trans ha.2
  set X := hertzScalarX aMax a with hX_def
  set Y := hertzScalarY aMin a with hY_def
  have hY_pos : 0 < Y := hertzScalarY_pos haMin ha.1.le
  have hYX : Y < X := hertzScalarY_lt_hertzScalarX haMin ha
  have hX_pos : 0 < X := hY_pos.trans hYX
  let num : ℝ := X ^ 2 - Y ^ 2
  let den : ℝ := X ^ 2 / aMin ^ 2 - Y ^ 2 / aMax ^ 2
  have hnum_pos : 0 < num := by
    dsimp [num]
    nlinarith
  have hden_sub : den - num / aMin ^ 2 =
      Y ^ 2 * (1 / aMin ^ 2 - 1 / aMax ^ 2) := by
    dsimp [den, num]; ring
  have hinv_diff : 0 < 1 / aMin ^ 2 - 1 / aMax ^ 2 := by
    have hfg : 1 / aMin ^ 2 - 1 / aMax ^ 2 =
        (aMax ^ 2 - aMin ^ 2) / (aMin ^ 2 * aMax ^ 2) := by
      field_simp [haMin.ne', haMax_pos.ne']
    rw [hfg]
    have haLt : aMin < aMax := ha.1.trans ha.2
    exact div_pos (by nlinarith) (mul_pos (sq_pos_of_pos haMin) (sq_pos_of_pos haMax_pos))
  have hden_gt : num / aMin ^ 2 < den := by
    have : 0 < den - num / aMin ^ 2 := by
      rw [hden_sub]
      exact mul_pos (sq_pos_of_pos hY_pos) hinv_diff
    linarith
  have hden_pos : 0 < den := (div_pos hnum_pos (sq_pos_of_pos haMin)).trans hden_gt
  set c : ℝ := Real.sqrt (num / den)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hnum_pos hden_pos)
  have hc_sq : c ^ 2 = num / den := Real.sq_sqrt (div_pos hnum_pos hden_pos).le
  have hc_lt : c < aMin := by
    have hc2_lt : c ^ 2 < aMin ^ 2 := by
      rw [hc_sq, div_lt_iff₀ hden_pos]
      have hmul := (div_lt_iff₀ (sq_pos_of_pos haMin)).mp hden_gt
      linarith
    nlinarith [hc_pos, haMin]
  have hsign_on_min : ∀ r ∈ Set.Ioo (0 : ℝ) aMin,
      (hertzDensityP aMax a r - hertzDensityQ aMin a r < 0 ↔ r < c) ∧
        (0 < hertzDensityP aMax a r - hertzDensityQ aMin a r ↔ c < r) := by
    intro r hr
    have hr_Icc_a : r ∈ Set.Icc 0 a := ⟨hr.1.le, (hr.2.trans ha.1).le⟩
    have hr_Icc_min : r ∈ Set.Icc 0 aMin := ⟨hr.1.le, hr.2.le⟩
    have hphi_a_pos : 0 < hertzShape a r :=
      hertzShape_pos_of_abs_lt (by rw [abs_of_pos hr.1]; exact hr.2.trans ha.1)
    have hdiff_eq : hertzDensityP aMax a r - hertzDensityQ aMin a r =
        (2 * hertzShape a r / (X * Y)) *
          (Y * Real.sqrt (1 - r ^ 2 / aMax ^ 2) - X * Real.sqrt (1 - r ^ 2 / aMin ^ 2)) := by
      simp only [hertzDensityP, hertzDensityQ, hr_Icc_a, hr_Icc_min, ↓reduceIte,
        ← hX_def, ← hY_def]
      rw [hertzShape_of_abs_le (u := aMax)
          (by rw [abs_of_pos hr.1]; exact (hr.2.trans (ha.1.trans ha.2)).le),
        hertzShape_of_abs_le (u := aMin) (by rw [abs_of_pos hr.1]; exact hr.2.le)]
      field_simp [hX_pos.ne', hY_pos.ne']
    have hfac_pos : 0 < 2 * hertzShape a r / (X * Y) := by positivity
    let A₁ : ℝ := Y * Real.sqrt (1 - r ^ 2 / aMax ^ 2)
    let A₂ : ℝ := X * Real.sqrt (1 - r ^ 2 / aMin ^ 2)
    have hA₁_nn : 0 ≤ A₁ := mul_nonneg hY_pos.le (Real.sqrt_nonneg _)
    have hA₂_nn : 0 ≤ A₂ := mul_nonneg hX_pos.le (Real.sqrt_nonneg _)
    have hA_sq_diff : A₁ ^ 2 - A₂ ^ 2 = den * (r ^ 2 - c ^ 2) := by
      have hw1 : 0 ≤ 1 - r ^ 2 / aMax ^ 2 := by
        have hlt1 : r ^ 2 < aMax ^ 2 := by nlinarith [hr.1, hr.2, ha.1, ha.2]
        linarith [(div_lt_one (sq_pos_of_pos haMax_pos)).mpr hlt1]
      have hw2 : 0 ≤ 1 - r ^ 2 / aMin ^ 2 := by
        have hlt2 : r ^ 2 < aMin ^ 2 := by nlinarith [hr.1, hr.2]
        linarith [(div_lt_one (sq_pos_of_pos haMin)).mpr hlt2]
      dsimp [A₁, A₂]
      rw [mul_pow, mul_pow, Real.sq_sqrt hw1, Real.sq_sqrt hw2, hc_sq]
      have hden_mul : den * (num / den) = num := mul_div_cancel₀ num hden_pos.ne'
      calc
        Y ^ 2 * (1 - r ^ 2 / aMax ^ 2) - X ^ 2 * (1 - r ^ 2 / aMin ^ 2) =
            den * r ^ 2 - num := by dsimp [den, num]; ring
        _ = den * r ^ 2 - den * (num / den) := by rw [hden_mul]
        _ = den * (r ^ 2 - num / den) := by ring
    rw [hdiff_eq]
    exact sq_sign_iff_of_nonneg hfac_pos hA₁_nn hA₂_nn hden_pos hr.1 hc_pos hA_sq_diff
  refine ⟨c, ⟨⟨hc_pos, hc_lt⟩, fun r hr ↦ (hsign_on_min r ⟨hr.1, hr.2.trans hc_lt⟩).1.mpr hr.2,
    fun r hr ↦ ?_⟩, ?_⟩
  · by_cases hr_lt_min : r < aMin
    · exact (hsign_on_min r ⟨hc_pos.trans hr.1, hr_lt_min⟩).2.mpr hr.1
    · push Not at hr_lt_min
      have hr_pos : 0 < r := hc_pos.trans hr.1
      have hq0 : hertzDensityQ aMin a r = 0 := by
        simp only [hertzDensityQ]
        split_ifs with hmem
        · have hreq : r = aMin := le_antisymm hmem.2 hr_lt_min
          simp [hreq, hertzShape_self haMin]
        · rfl
      have hp_pos : 0 < hertzDensityP aMax a r := by
        have hmem : r ∈ Set.Icc 0 a := ⟨hr_pos.le, hr.2.le⟩
        simp only [hertzDensityP, hmem, ↓reduceIte]
        have h1 : 0 < hertzShape aMax r :=
          hertzShape_pos_of_abs_lt (by rw [abs_of_pos hr_pos]; exact hr.2.trans ha.2)
        have h2 : 0 < hertzShape a r :=
          hertzShape_pos_of_abs_lt (by rw [abs_of_pos hr_pos]; exact hr.2)
        positivity
      linarith
  · rintro c' ⟨hc'_mem, hneg', hpos'⟩
    rcases lt_trichotomy c' c with hlt | rfl | hgt
    · let m : ℝ := (c' + c) / 2
      have hm_pos' := hpos' m ⟨by dsimp [m]; linarith, by dsimp [m]; linarith [hc_lt, ha.1]⟩
      have hm_neg := (hsign_on_min m ⟨by dsimp [m]; linarith [hc'_mem.1],
        by dsimp [m]; linarith [hc_lt]⟩).1.mpr (by dsimp [m]; linarith)
      linarith
    · rfl
    · let m : ℝ := (c + c') / 2
      have hm_neg' := hneg' m ⟨by dsimp [m]; linarith [hc_pos], by dsimp [m]; linarith⟩
      have hm_pos := (hsign_on_min m ⟨by dsimp [m]; linarith [hc_pos],
        by dsimp [m]; linarith [hc'_mem.2]⟩).2.mpr (by dsimp [m]; linarith)
      linarith

/-- Open-right-endpoint stochastic dominance: for every $\phi : \mathbb{R} \to \mathbb{R}$ strictly
increasing on $[0, a)$ such that $\phi \cdot p_a$ is integrable on $[0, a]$,
$$\int_0^a \phi(r)\,p_a(r)\,\mathrm{d}r > \int_0^a \phi(r)\,q_a(r)\,\mathrm{d}r.$$ -/
theorem hertz_stochastic_order_Ico {aMin aMax a : ℝ}
    (haMin : 0 < aMin) (ha : a ∈ Set.Ioo aMin aMax) {phi : ℝ → ℝ}
    (hphi : StrictMonoOn phi (Set.Ico 0 a))
    (hintP : IntervalIntegrable (fun r ↦ phi r * hertzDensityP aMax a r) volume 0 a) :
    (∫ r in (0 : ℝ)..a, phi r * hertzDensityQ aMin a r) <
      ∫ r in (0 : ℝ)..a, phi r * hertzDensityP aMax a r := by
  have ha_pos : 0 < a := haMin.trans ha.1
  have hY_pos := hertzScalarY_pos haMin ha.1.le
  have hX_pos := hY_pos.trans (hertzScalarY_lt_hertzScalarX haMin ha)
  obtain ⟨c, ⟨hc_mem, hc_neg, hc_pos⟩, _⟩ := existsUnique_hertzDensity_crossing haMin ha
  obtain ⟨hP_one, hQ_one⟩ := integral_hertzDensityP_and_Q_eq_one haMin ha
  obtain ⟨hp_cont, hq_cont⟩ := continuousOn_hertzDensityP_and_Q haMin ha
  have hintQ_min : IntervalIntegrable (fun r ↦ phi r * hertzDensityQ aMin a r) volume 0 aMin := by
    have hmono : MonotoneOn phi (Set.uIcc 0 aMin) := by
      rw [Set.uIcc_of_le haMin.le]
      exact hphi.monotoneOn.mono (fun r hr ↦ ⟨hr.1, hr.2.trans_lt ha.1⟩)
    exact hmono.intervalIntegrable.mul_continuousOn
      (hq_cont.mono (by rw [Set.uIcc_of_le haMin.le]; exact Set.Icc_subset_Icc_right ha.1.le))
  have hintQ_tail : IntervalIntegrable (fun r ↦ phi r * hertzDensityQ aMin a r) volume aMin a := by
    have h0 : ∀ r ∈ Set.uIoc aMin a, phi r * hertzDensityQ aMin a r = 0 := by
      intro r hr
      rw [Set.uIoc_of_le ha.1.le, Set.mem_Ioc] at hr
      have hnot : r ∉ Set.Icc 0 aMin := fun h ↦ not_lt_of_ge h.2 hr.1
      simp [hertzDensityQ, hnot]
    exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
      ((ae_restrict_mem measurableSet_uIoc).mono fun r hr ↦ (h0 r hr).symm)
  have hintQ : IntervalIntegrable (fun r ↦ phi r * hertzDensityQ aMin a r) volume 0 a :=
    hintQ_min.trans hintQ_tail
  let d : ℝ → ℝ := fun r ↦ hertzDensityP aMax a r - hertzDensityQ aMin a r
  let g : ℝ → ℝ := fun r ↦ (phi r - phi c) * d r
  have hd_int : IntervalIntegrable d volume 0 a :=
    (hp_cont.mono (by rw [Set.uIcc_of_le ha_pos.le])).intervalIntegrable.sub
      (hq_cont.mono (by rw [Set.uIcc_of_le ha_pos.le])).intervalIntegrable
  have hg_eq : g = fun r ↦ phi r * hertzDensityP aMax a r - phi r * hertzDensityQ aMin a r -
      phi c * d r := by
    ext r; dsimp [g, d]; ring
  have hg_int : IntervalIntegrable g volume 0 a := by
    rw [hg_eq]
    exact (hintP.sub hintQ).sub (hd_int.const_mul (phi c))
  have hd_zero : (∫ r in (0 : ℝ)..a, d r) = 0 := by
    dsimp [d]
    rw [intervalIntegral.integral_sub
      (hp_cont.mono (by rw [Set.uIcc_of_le ha_pos.le])).intervalIntegrable
      (hq_cont.mono (by rw [Set.uIcc_of_le ha_pos.le])).intervalIntegrable,
      hP_one, hQ_one, sub_self]
  have hdiff_eq : (∫ r in (0 : ℝ)..a, phi r * hertzDensityP aMax a r) -
      (∫ r in (0 : ℝ)..a, phi r * hertzDensityQ aMin a r) = ∫ r in (0 : ℝ)..a, g r := by
    rw [hg_eq, intervalIntegral.integral_sub (hintP.sub hintQ) (hd_int.const_mul (phi c)),
      intervalIntegral.integral_sub hintP hintQ, intervalIntegral.integral_const_mul,
      hd_zero, mul_zero, sub_zero]
  have hg_nonneg_ioo : ∀ r ∈ Set.Ioo 0 a, 0 ≤ g r := by
    intro r hr
    dsimp [g, d]
    rcases lt_trichotomy r c with hlt | rfl | hgt
    · have hphi_lt := hphi ⟨hr.1.le, hr.2⟩ ⟨hc_mem.1.le, hc_mem.2.trans ha.1⟩ hlt
      have hd_lt := hc_neg r ⟨hr.1, hlt⟩
      nlinarith
    · simp
    · have hphi_gt := hphi ⟨hc_mem.1.le, hc_mem.2.trans ha.1⟩ ⟨hr.1.le, hr.2⟩ hgt
      have hd_gt := hc_pos r ⟨hgt, hr.2⟩
      nlinarith
  let m : ℝ := (aMin + a) / 2
  have hm_gt : aMin < m := by dsimp [m]; linarith [ha.1]
  have hm_lt : m < a := by dsimp [m]; linarith [ha.1]
  have hg_int_left : IntervalIntegrable g volume 0 aMin := by
    refine hg_int.mono_set ?_
    rw [Set.uIcc_of_le haMin.le, Set.uIcc_of_le ha_pos.le]
    exact Set.Icc_subset_Icc_right ha.1.le
  have hg_int_mid : IntervalIntegrable g volume aMin m := by
    refine hg_int.mono_set ?_
    rw [Set.uIcc_of_le hm_gt.le, Set.uIcc_of_le ha_pos.le]
    exact Set.Icc_subset_Icc haMin.le hm_lt.le
  have hg_int_right : IntervalIntegrable g volume m a := by
    refine hg_int.mono_set ?_
    rw [Set.uIcc_of_le hm_lt.le, Set.uIcc_of_le ha_pos.le]
    exact Set.Icc_subset_Icc (haMin.le.trans hm_gt.le) le_rfl
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hg_int_left
    (hg_int_mid.trans hg_int_right)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hg_int_mid hg_int_right
  have hleft_nn : 0 ≤ ∫ r in (0 : ℝ)..aMin, g r := by
    rw [intervalIntegral.integral_of_le haMin.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun r hr ↦ hg_nonneg_ioo r ⟨hr.1, hr.2.trans ha.1⟩
  have hright_nn : 0 ≤ ∫ r in m..a, g r := by
    rw [intervalIntegral.integral_of_le hm_lt.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun r hr ↦
      hg_nonneg_ioo r ⟨(haMin.trans hm_gt).trans hr.1, hr.2⟩
  have hmid_pos : 0 < ∫ r in aMin..m, g r := by
    let pm : ℝ := hertzDensityP aMax a m
    have hpm_pos : 0 < pm := by
      have hm_pos : 0 < m := haMin.trans hm_gt
      have hm_icc : m ∈ Set.Icc 0 a := ⟨hm_pos.le, hm_lt.le⟩
      simp only [pm, hertzDensityP, hm_icc, ↓reduceIte]
      have h1 : 0 < hertzShape aMax m :=
        hertzShape_pos_of_abs_lt (by rw [abs_of_pos hm_pos]; exact hm_lt.trans ha.2)
      have h2 : 0 < hertzShape a m :=
        hertzShape_pos_of_abs_lt (by rw [abs_of_pos hm_pos]; exact hm_lt)
      positivity
    have hphi_gap : 0 < phi aMin - phi c :=
      sub_pos.mpr (hphi ⟨hc_mem.1.le, hc_mem.2.trans ha.1⟩ ⟨haMin.le, ha.1⟩ hc_mem.2)
    let L : ℝ := (phi aMin - phi c) * pm
    have hL_pos : 0 < L := mul_pos hphi_gap hpm_pos
    have hg_ge_L : ∀ r ∈ Set.Ioc aMin m, L ≤ g r := by
      intro r hr
      have hr_pos : 0 < r := haMin.trans hr.1
      have hq0 : hertzDensityQ aMin a r = 0 := by
        have hnot : r ∉ Set.Icc 0 aMin := fun h ↦ not_lt_of_ge h.2 hr.1
        simp [hertzDensityQ, hnot]
      have hp_ge : pm ≤ hertzDensityP aMax a r := by
        have hr_icc : r ∈ Set.Icc 0 a := ⟨hr_pos.le, hr.2.trans hm_lt.le⟩
        have hm_icc : m ∈ Set.Icc 0 a := ⟨(haMin.trans hm_gt).le, hm_lt.le⟩
        simp only [pm, hertzDensityP, hr_icc, hm_icc, ↓reduceIte]
        refine div_le_div_of_nonneg_right ?_ hX_pos.le
        have hs1 : hertzShape aMax m ≤ hertzShape aMax r := by
          have hm_abs : |m| ≤ aMax := by
            rw [abs_of_pos (haMin.trans hm_gt)]
            exact (hm_lt.trans ha.2).le
          have hr_abs : |r| ≤ aMax := by
            rw [abs_of_pos hr_pos]
            exact (hr.2.trans_lt (hm_lt.trans ha.2)).le
          rw [hertzShape_of_abs_le hm_abs, hertzShape_of_abs_le hr_abs]
          refine Real.sqrt_le_sqrt ?_
          have hsq : r ^ 2 ≤ m ^ 2 := sq_le_sq' (by linarith) hr.2
          have hdiv := div_le_div_of_nonneg_right hsq (sq_nonneg aMax)
          linarith
        have hs2 : hertzShape a m ≤ hertzShape a r := by
          rw [hertzShape_of_abs_le (by rw [abs_of_pos (haMin.trans hm_gt)]; exact hm_lt.le),
            hertzShape_of_abs_le (by rw [abs_of_pos hr_pos]; exact hr.2.trans hm_lt.le)]
          refine Real.sqrt_le_sqrt ?_
          have hsq : r ^ 2 ≤ m ^ 2 := sq_le_sq' (by linarith) hr.2
          have hdiv := div_le_div_of_nonneg_right hsq (sq_nonneg a)
          linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left hs1 (by norm_num)) hs2
          (hertzShape_nonneg _ _) (mul_nonneg (by norm_num) (hertzShape_nonneg _ _))
      have hphi_ge : phi aMin - phi c ≤ phi r - phi c :=
        sub_le_sub_right (hphi.monotoneOn ⟨haMin.le, ha.1⟩ ⟨hr_pos.le, hr.2.trans_lt hm_lt⟩
          hr.1.le) _
      dsimp [g, d, L]
      rw [hq0, sub_zero]
      exact mul_le_mul hphi_ge hp_ge hpm_pos.le (hphi_gap.le.trans hphi_ge)
    have hconst_int : (∫ _ in aMin..m, L) = (m - aMin) * L := by simp
    have hsub_nn : 0 ≤ ∫ r in aMin..m, (g r - L) := by
      rw [intervalIntegral.integral_of_le hm_gt.le]
      exact setIntegral_nonneg measurableSet_Ioc fun r hr ↦ sub_nonneg.mpr (hg_ge_L r hr)
    have hsub_eq := intervalIntegral.integral_sub hg_int_mid (intervalIntegrable_const (c := L))
    have hpos_prod : 0 < (m - aMin) * L := mul_pos (by linarith) hL_pos
    linarith
  linarith [hdiff_eq, hsplit1, hsplit2, hleft_nn, hmid_pos, hright_nn]

/-- Closed-interval stochastic dominance: for every function $\phi : \mathbb{R} \to \mathbb{R}$
strictly increasing on $[0, a]$,
$$\int_0^a \phi(r)\,p_a(r)\,\mathrm{d}r > \int_0^a \phi(r)\,q_a(r)\,\mathrm{d}r.$$ -/
theorem hertz_stochastic_order {aMin aMax a : ℝ}
    (haMin : 0 < aMin) (ha : a ∈ Set.Ioo aMin aMax) {phi : ℝ → ℝ}
    (hphi : StrictMonoOn phi (Set.Icc 0 a)) :
    (∫ r in (0 : ℝ)..a, phi r * hertzDensityQ aMin a r) <
      ∫ r in (0 : ℝ)..a, phi r * hertzDensityP aMax a r := by
  have ha_pos : 0 < a := haMin.trans ha.1
  obtain ⟨hp_cont, _⟩ := continuousOn_hertzDensityP_and_Q haMin ha
  have hmono : MonotoneOn phi (Set.uIcc 0 a) := by
    rw [Set.uIcc_of_le ha_pos.le]
    exact hphi.monotoneOn
  exact hertz_stochastic_order_Ico haMin ha (hphi.mono Set.Ico_subset_Icc_self)
    (hmono.intervalIntegrable.mul_continuousOn (by rwa [Set.uIcc_of_le ha_pos.le]))

/-! ### Wronskian positivity and ratio monotonicity of $\mathcal{X}/\mathcal{Y}$ -/

lemma wronskian_hertzScalarXY_pos {aMin aMax a : ℝ}
    (haMin : 0 < aMin) (ha : a ∈ Set.Ioo aMin aMax) :
    0 < deriv (hertzScalarX aMax) a * hertzScalarY aMin a -
      hertzScalarX aMax a * deriv (hertzScalarY aMin) a := by
  have ha_pos : 0 < a := haMin.trans ha.1
  have hY_pos := hertzScalarY_pos haMin ha.1.le
  have hX_pos := hY_pos.trans (hertzScalarY_lt_hertzScalarX haMin ha)
  obtain ⟨hg_ivl, hdX, _⟩ := hasDerivAt_hertzScalarX haMin ha
  obtain ⟨hdY, _⟩ := hasDerivAt_hertzScalarY haMin ha
  have hint_eta_P : IntervalIntegrable (fun r ↦ hertzEta a r * hertzDensityP aMax a r)
      volume 0 a := by
    have heq : ∀ r ∈ Set.uIoc 0 a,
        hertzEta a r * hertzDensityP aMax a r =
          (2 / hertzScalarX aMax a) * (hertzShape aMax r * (hertzShape a r * hertzEta a r)) := by
      intro r hr
      rw [Set.uIoc_of_le ha_pos.le, Set.mem_Ioc] at hr
      have hr_icc : r ∈ Set.Icc 0 a := ⟨hr.1.le, hr.2⟩
      simp only [hertzDensityP, hr_icc, ↓reduceIte]
      ring
    exact (hg_ivl.const_mul (2 / hertzScalarX aMax a)).congr_ae
      ((ae_restrict_mem measurableSet_uIoc).mono fun r hr ↦ (heq r hr).symm)
  have hdom := hertz_stochastic_order_Ico haMin ha (strictMonoOn_hertzEta ha_pos) hint_eta_P
  have hP_eq : (∫ r in (0 : ℝ)..a, hertzEta a r * hertzDensityP aMax a r) =
      deriv (hertzScalarX aMax) a / hertzScalarX aMax a := by
    rw [hdX.deriv]
    have hcongr : (∫ r in (0 : ℝ)..a, hertzEta a r * hertzDensityP aMax a r) =
        (1 / hertzScalarX aMax a) *
          (2 * ∫ r in (0 : ℝ)..a, hertzShape aMax r * (hertzShape a r * hertzEta a r)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le ha_pos.le] at hr
      simp only [hertzDensityP, hr, ↓reduceIte]
      ring
    rw [hcongr]
    ring
  have hQ_eq : (∫ r in (0 : ℝ)..a, hertzEta a r * hertzDensityQ aMin a r) =
      deriv (hertzScalarY aMin) a / hertzScalarY aMin a := by
    rw [hdY.deriv]
    have hq_cont : ContinuousOn (fun r ↦ hertzEta a r *
        (2 * hertzShape aMin r * hertzShape a r / hertzScalarY aMin a)) (Set.Icc 0 aMin) := by
      refine ContinuousOn.mul ?_ ?_
      · have heta_eq : hertzEta a = fun r ↦ r ^ 2 / (a * (a ^ 2 - r ^ 2)) :=
          funext (hertzEta_def a)
        rw [heta_eq]
        refine ContinuousOn.div (continuousOn_id.pow 2)
          (continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow 2))) fun r hr ↦ ?_
        have hsq : r ^ 2 < a ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_nonneg hr.1, abs_of_pos ha_pos]; exact hr.2.trans_lt ha.1)
        exact mul_ne_zero ha_pos.ne' (by linarith)
      · exact (((continuous_const.mul (continuous_hertzShape haMin)).mul
          (continuous_hertzShape ha_pos)).div_const _).continuousOn
    have hint_tail : IntervalIntegrable (fun r ↦ hertzEta a r * hertzDensityQ aMin a r)
        volume aMin a := by
      have h0 : ∀ r ∈ Set.uIoc aMin a, hertzEta a r * hertzDensityQ aMin a r = 0 := by
        intro r hr
        rw [Set.uIoc_of_le ha.1.le, Set.mem_Ioc] at hr
        have hnot : r ∉ Set.Icc 0 aMin := fun h ↦ not_lt_of_ge h.2 hr.1
        simp [hertzDensityQ, hnot]
      exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
        ((ae_restrict_mem measurableSet_uIoc).mono fun r hr ↦ (h0 r hr).symm)
    have hint_head : IntervalIntegrable (fun r ↦ hertzEta a r * hertzDensityQ aMin a r)
        volume 0 aMin := by
      have hq_ivl : IntervalIntegrable
          (fun r ↦ hertzEta a r * (2 * hertzShape aMin r * hertzShape a r / hertzScalarY aMin a))
          volume 0 aMin :=
        (hq_cont.mono (by rw [Set.uIcc_of_le haMin.le])).intervalIntegrable
      refine hq_ivl.congr_ae ((ae_restrict_mem measurableSet_uIoc).mono fun r hr ↦ ?_)
      rw [Set.uIoc_of_le haMin.le, Set.mem_Ioc] at hr
      have hmem : r ∈ Set.Icc 0 aMin := ⟨hr.1.le, hr.2⟩
      simp [hertzDensityQ, hmem]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_head hint_tail]
    have htail0 : (∫ r in aMin..a, hertzEta a r * hertzDensityQ aMin a r) = 0 := by
      have h0 : ∀ r ∈ Set.uIoc aMin a, hertzEta a r * hertzDensityQ aMin a r = 0 := by
        intro r hr
        rw [Set.uIoc_of_le ha.1.le, Set.mem_Ioc] at hr
        have hnot : r ∉ Set.Icc 0 aMin := fun h ↦ not_lt_of_ge h.2 hr.1
        simp [hertzDensityQ, hnot]
      rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall h0)]
      simp
    rw [htail0, add_zero]
    have hhead_eq : (∫ r in (0 : ℝ)..aMin, hertzEta a r * hertzDensityQ aMin a r) =
        (1 / hertzScalarY aMin a) *
          (2 * ∫ r in (0 : ℝ)..aMin, hertzShape aMin r * (hertzShape a r * hertzEta a r)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le haMin.le] at hr
      simp only [hertzDensityQ, hr, ↓reduceIte]
      ring
    rw [hhead_eq]
    ring
  rw [hP_eq, hQ_eq, div_lt_div_iff₀ hY_pos hX_pos] at hdom
  linarith

lemma continuousOn_hertzScalarX {aMin aMax : ℝ} (haMin : 0 < aMin) (haLt : aMin < aMax) :
    ContinuousOn (hertzScalarX aMax) (Set.Icc aMin aMax) := by
  have haMax : 0 < aMax := haMin.trans haLt
  have heq : Set.EqOn (hertzScalarX aMax) (fun a ↦ aMax * hertzUnitJ (a / aMax))
      (Set.Icc aMin aMax) := by
    intro a ha
    have ha_pos : 0 < a := haMin.trans_le ha.1
    dsimp only
    rw [hertzScalarX_def, hertzOverlapJ_eq_trigIntegral ha_pos ha.2, hertzUnitJ_def]
    have hx : 2 * a = aMax * (2 * (a / aMax)) := by field_simp [haMax.ne']
    rw [hx, mul_assoc]
  refine (continuousOn_const.mul (continuousOn_hertzUnitJ.comp
    (continuousOn_id.div_const aMax) ?_)).congr heq
  intro a ha
  exact ⟨div_nonneg (haMin.le.trans ha.1) haMax.le, (div_le_one haMax).mpr ha.2⟩

lemma continuousOn_hertzScalarY {aMin aMax : ℝ} (haMin : 0 < aMin) :
    ContinuousOn (hertzScalarY aMin) (Set.Icc aMin aMax) := by
  have heq : Set.EqOn (hertzScalarY aMin) (fun a ↦ a * hertzUnitJ (aMin / a))
      (Set.Icc aMin aMax) := by
    intro a ha
    have ha_pos : 0 < a := haMin.trans_le ha.1
    dsimp only
    rw [hertzScalarY_def, hertzOverlapJ_eq_trigIntegral haMin ha.1, hertzUnitJ_def]
    have hx : 2 * aMin = a * (2 * (aMin / a)) := by field_simp [ha_pos.ne']
    rw [hx, mul_assoc]
  have hcont_div : ContinuousOn (fun a ↦ aMin / a) (Set.Icc aMin aMax) :=
    continuousOn_const.div continuousOn_id fun a ha ↦ (haMin.trans_le ha.1).ne'
  refine (continuousOn_id.mul (continuousOn_hertzUnitJ.comp hcont_div ?_)).congr heq
  intro a ha
  have ha_pos : 0 < a := haMin.trans_le ha.1
  exact ⟨div_nonneg haMin.le ha_pos.le, (div_le_one ha_pos).mpr ha.1⟩

lemma strictMonoOn_hertzScalarX_div_Y {aMin aMax : ℝ}
    (haMin : 0 < aMin) (haLt : aMin < aMax) :
    StrictMonoOn (fun a ↦ hertzScalarX aMax a / hertzScalarY aMin a) (Set.Icc aMin aMax) := by
  have hcont : ContinuousOn (fun a ↦ hertzScalarX aMax a / hertzScalarY aMin a)
      (Set.Icc aMin aMax) :=
    (continuousOn_hertzScalarX haMin haLt).div (continuousOn_hertzScalarY haMin) fun a ha ↦
      (hertzScalarY_pos haMin ha.1).ne'
  refine strictMonoOn_of_deriv_pos (convex_Icc aMin aMax) hcont fun a ha ↦ ?_
  rw [interior_Icc] at ha
  obtain ⟨_, hdX, _⟩ := hasDerivAt_hertzScalarX haMin ha
  obtain ⟨hdY, _⟩ := hasDerivAt_hertzScalarY haMin ha
  have hY_pos := hertzScalarY_pos haMin ha.1.le
  have hd_div : HasDerivAt (fun x ↦ hertzScalarX aMax x / hertzScalarY aMin x) _ a :=
    hdX.div hdY hY_pos.ne'
  rw [hd_div.deriv]
  have hw := wronskian_hertzScalarXY_pos haMin ha
  rw [← hdX.deriv, ← hdY.deriv]
  exact div_pos hw (sq_pos_of_pos hY_pos)

lemma hertz_numerator1_and_numerator2_pos {aMin aMax a : ℝ}
    (haMin : 0 < aMin) (ha : a ∈ Set.Ioo aMin aMax) :
    0 < hertzScalarB aMin * hertzScalarX aMax a -
        hertzScalarC aMin aMax * hertzScalarY aMin a ∧
      0 < hertzScalarA aMax * hertzScalarY aMin a -
        hertzScalarC aMin aMax * hertzScalarX aMax a := by
  have haLt : aMin < aMax := ha.1.trans ha.2
  have haMax : 0 < aMax := haMin.trans haLt
  have hmono := strictMonoOn_hertzScalarX_div_Y haMin haLt
  have hleft := hmono ⟨le_rfl, haLt.le⟩ ⟨ha.1.le, ha.2.le⟩ ha.1
  have hright := hmono ⟨ha.1.le, ha.2.le⟩ ⟨haLt.le, le_rfl⟩ ha.2
  dsimp only at hleft hright
  have hX_min : hertzScalarX aMax aMin = hertzScalarC aMin aMax := by
    rw [hertzScalarX_def, hertzScalarC_def]
  have hY_min : hertzScalarY aMin aMin = hertzScalarB aMin := by
    rw [hertzScalarY_def, hertzOverlapJ_self haMin, hertzScalarB_apply]
  have hX_max : hertzScalarX aMax aMax = hertzScalarA aMax := by
    rw [hertzScalarX_def, hertzOverlapJ_self haMax, hertzScalarA_apply]
  have hY_max : hertzScalarY aMin aMax = hertzScalarC aMin aMax := by
    rw [hertzScalarY_def, hertzScalarC_def]
  rw [hX_min, hY_min] at hleft
  rw [hX_max, hY_max] at hright
  have hB_pos : 0 < hertzScalarB aMin := by rw [hertzScalarB_apply]; positivity
  have hC_pos : 0 < hertzScalarC aMin aMax := by
    simpa [hertzScalarC_def, hertzScalarY_def] using hertzScalarY_pos haMin haLt.le
  have hY_pos := hertzScalarY_pos haMin ha.1.le
  rw [div_lt_div_iff₀ hB_pos hY_pos] at hleft
  rw [div_lt_div_iff₀ hY_pos hC_pos] at hright
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2605_04037
