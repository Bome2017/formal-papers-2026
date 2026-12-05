module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aiken Kazin and Shirali Kadyrov,
"Infinitely Many Off-Critical-Line Zeros of the Tempered Xi Function: A Disproof of Yang's
Conjecture", arXiv:2609.29898 (v1), https://arxiv.org/abs/2609.29898v1. Original paper copyright
(c) 2026 Aiken Kazin and Shirali Kadyrov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

/-!
# Complex-Shape Upper Incomplete Gamma Function

This module develops the complex-shape upper incomplete gamma function
`Complex.upperIncompleteGamma` ($\Gamma(s, x) = \int_{\max(x, 0)}^\infty t^{s - 1} e^{-t}\,dt$)
for complex shape parameter $s \in \mathbb{C}$ and real lower threshold $x \in \mathbb{R}$,
extending `Real.upperIncompleteGamma` and complementing `Complex.partialGamma`.

For every strictly positive threshold $x > 0$, the Euler tail integral converges absolutely for all
$s \in \mathbb{C}$ and defines an entire function of $s$ satisfying the recurrence
$\Gamma(s + 1, x) = s\,\Gamma(s, x) + x^s e^{-x}$, Schwarz reflection
$\overline{\Gamma(s, x)} = \Gamma(\overline{s}, x)$, the scaled Laplace tail identity
$\int_1^\infty t^{s - 1} e^{-c t}\,dt = c^{-s} \Gamma(s, c)$ ($c > 0$), and uniform
polynomial-exponential tail bounds on half-planes $\mathrm{Re}(s) \le B$ for $x \ge 1$.

## Main declarations

* `Complex.upperIncompleteGamma`, `Complex.upperIncompleteGamma_def`,
  `Complex.upperIncompleteGamma_eq_integral`: definition and tail-integral unfolding for $x \ge 0$.
* `Complex.integrableOn_cpow_mul_cexp_neg_Ioi`,
  `Complex.integrableOn_cpow_mul_cexp_neg_Ioi_of_re_pos`,
  `Complex.norm_upperIncompleteGamma_le_real`: integrability on $(x, \infty)$ and real majorant
  bound $\|\Gamma(s, x)\| \le \Gamma(\mathrm{Re}(s), x)$.
* `Complex.upperIncompleteGamma_ofReal_of_pos_right`,
  `Complex.upperIncompleteGamma_ofReal_of_pos_left`,
  `Complex.partialGamma_add_upperIncompleteGamma`, `Complex.upperIncompleteGamma_of_nonpos_right`,
  `Complex.upperIncompleteGamma_zero_right`, `Complex.upperIncompleteGamma_one_left`:
  compatibility with `Real.upperIncompleteGamma`, `Complex.partialGamma`, and `Complex.Gamma`.
* `Complex.hasDerivAt_upperIncompleteGamma_left`,
  `Complex.differentiable_upperIncompleteGamma_left`,
  `Complex.continuous_upperIncompleteGamma_left`, `Complex.conj_upperIncompleteGamma`,
  `Complex.upperIncompleteGamma_add_one_of_re_pos`,
  `Complex.upperIncompleteGamma_add_one`: entireness in $s$ for $x > 0$, conjugation symmetry,
  and shift-by-one recurrences.
* `Complex.integrableOn_cpow_mul_cexp_neg_mul_Ioi`,
  `Complex.integrableOn_cpow_mul_cexp_neg_mul_Ioi_one`,
  `Complex.integral_Ioi_cpow_mul_cexp_neg_mul`,
  `Complex.integral_Ioi_one_cpow_mul_cexp_neg_mul`: scaled Laplace tail integrals on $(a, \infty)$
  and $(1, \infty)$.
* `Complex.norm_upperIncompleteGamma_le_of_one_le`,
  `Complex.exists_norm_upperIncompleteGamma_le_pow_mul_exp`: uniform polynomial-exponential tail
  bounds for $x \ge 1$ and $\mathrm{Re}(s) \le B$.

## Source correspondence

* `arXiv:2609.29898v1`, Section 5 (`\label{sec:numerics}`):
  - `\label{eq:gamma-series}` and `\label{eq:Gn}`: incomplete-gamma expansion of the tempered xi
    function via scaled Laplace tail integrals $\int_1^\infty x^{\alpha - 1} e^{-a_n x}\,dx =
    a_n^{-\alpha}\Gamma(\alpha, a_n)$ at $a_n = \pi n^2 > 1$, locally uniform convergence via
    uniform half-plane tail bounds, entireness in the complex shape parameter, and conjugation
    symmetry.

-/

public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2609_29898

namespace Complex

open _root_.Complex

/-! ### Core definition and unfolding -/

/-- The complex-shape upper incomplete gamma function
`Γ(s, x) = ∫ t in Set.Ioi (max x 0), (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ))` for complex shape
parameter `s : ℂ` and real lower threshold `x : ℝ`. For `0 < x`, the integral converges for every
`s : ℂ` and defines an entire function of `s`; for `0 < s.re` and `0 ≤ x`, it satisfies
`Complex.partialGamma s x + Complex.upperIncompleteGamma s x = Complex.Gamma s`. -/
noncomputable def upperIncompleteGamma (s : ℂ) (x : ℝ) : ℂ :=
  ∫ t in Set.Ioi (max x 0), (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ))

/-- Unfolding lemma for `Complex.upperIncompleteGamma`. -/
theorem upperIncompleteGamma_def (s : ℂ) (x : ℝ) :
    upperIncompleteGamma s x =
      ∫ t in Set.Ioi (max x 0), (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ)) := by
  rfl

/-- For `0 ≤ x` and arbitrary `s : ℂ`, `Complex.upperIncompleteGamma s x` is the tail integral over
`Set.Ioi x`. -/
theorem upperIncompleteGamma_eq_integral (s : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    upperIncompleteGamma s x =
      ∫ t in Set.Ioi x, (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ)) := by
  rw [upperIncompleteGamma_def, max_eq_left hx]

/-! ### Integrability and norm majorants -/

private lemma continuousOn_cpow_mul_cexp_neg (s : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ))) (Set.Ioi 0) :=
  fun t ht ↦ ((continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (ne_of_gt ht))).mul
    (Complex.continuous_exp.comp continuous_ofReal.neg).continuousAt).continuousWithinAt

private lemma norm_cpow_mul_cexp_neg_of_pos (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ))‖ = t ^ (s.re - 1) * Real.exp (-t) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, Complex.norm_exp,
    neg_re, ofReal_re]

/-- For every `s : ℂ` and `0 < x`, `t ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ))` is integrable
on `Set.Ioi x`. -/
theorem integrableOn_cpow_mul_cexp_neg_Ioi (s : ℂ) {x : ℝ} (hx : 0 < x) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ))) (Set.Ioi x) := by
  refine (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := s.re) hx).mono'
    (((continuousOn_cpow_mul_cexp_neg s).mono
      (Set.Ioi_subset_Ioi hx.le)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (norm_cpow_mul_cexp_neg_of_pos s (hx.trans ht)).le

/-- For `0 < s.re` and `0 ≤ x`, `t ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ))` is integrable on
`Set.Ioi x`. -/
theorem integrableOn_cpow_mul_cexp_neg_Ioi_of_re_pos {s : ℂ} (hs : 0 < s.re) {x : ℝ}
    (hx : 0 ≤ x) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ))) (Set.Ioi x) := by
  refine (Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos hs hx).mono'
    (((continuousOn_cpow_mul_cexp_neg s).mono
      (Set.Ioi_subset_Ioi hx)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (norm_cpow_mul_cexp_neg_of_pos s (hx.trans_lt ht)).le

/-- Triangle-inequality bound: for every `s : ℂ` and `0 < x`,
`‖Complex.upperIncompleteGamma s x‖ ≤ Real.upperIncompleteGamma s.re x`. -/
theorem norm_upperIncompleteGamma_le_real (s : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖upperIncompleteGamma s x‖ ≤ Real.upperIncompleteGamma s.re x := by
  rw [upperIncompleteGamma_eq_integral s hx.le, Real.upperIncompleteGamma_eq_integral hx.le]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
    norm_cpow_mul_cexp_neg_of_pos s (hx.trans ht)

/-! ### Compatibility with `Real.upperIncompleteGamma`, `Complex.partialGamma`, and `Gamma` -/

private lemma ofReal_rpow_mul_exp_neg_of_pos (s : ℝ) {t : ℝ} (ht : 0 < t) :
    ((t ^ (s - 1) * Real.exp (-t) : ℝ) : ℂ) =
      (t : ℂ) ^ ((s : ℂ) - 1) * Complex.exp (-(t : ℂ)) := by
  rw [ofReal_mul, ofReal_cpow ht.le, ofReal_sub, ofReal_one, ofReal_exp, ofReal_neg]

/-- For real shape `s : ℝ` and positive threshold `0 < x`, `Complex.upperIncompleteGamma (s : ℂ) x`
coincides with `(Real.upperIncompleteGamma s x : ℂ)`. -/
theorem upperIncompleteGamma_ofReal_of_pos_right (s : ℝ) {x : ℝ} (hx : 0 < x) :
    upperIncompleteGamma (s : ℂ) x = (Real.upperIncompleteGamma s x : ℂ) := by
  rw [upperIncompleteGamma_eq_integral (s : ℂ) hx.le, Real.upperIncompleteGamma_eq_integral hx.le]
  have hcast : ((∫ t in Set.Ioi x, t ^ (s - 1) * Real.exp (-t) : ℝ) : ℂ) =
      ∫ t in Set.Ioi x, ((t ^ (s - 1) * Real.exp (-t) : ℝ) : ℂ) :=
    (integral_ofReal).symm
  rw [hcast]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
    (ofReal_rpow_mul_exp_neg_of_pos s (hx.trans ht)).symm

/-- Complement identity: for `0 < s.re` and `0 ≤ x`,
`Complex.partialGamma s x + Complex.upperIncompleteGamma s x = Complex.Gamma s`. -/
theorem partialGamma_add_upperIncompleteGamma {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    Complex.partialGamma s x + upperIncompleteGamma s x = Complex.Gamma s := by
  rw [Complex.partialGamma, intervalIntegral.integral_of_le hx,
    upperIncompleteGamma_eq_integral s hx, Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
  have hcongr : ∫ t in Set.Ioi x, (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ)) =
      ∫ t in Set.Ioi x, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (s - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [ofReal_exp, ofReal_neg, mul_comm]
  rw [hcongr]
  have hint := Complex.GammaIntegral_convergent hs
  rw [← Set.Ioc_union_Ioi_eq_Ioi hx, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx))]

/-- At threshold `x = 0` and `0 < s.re`, `Complex.upperIncompleteGamma s 0 = Complex.Gamma s`. -/
@[simp, grind =]
theorem upperIncompleteGamma_zero_right {s : ℂ} (hs : 0 < s.re) :
    upperIncompleteGamma s 0 = Complex.Gamma s := by
  have h := partialGamma_add_upperIncompleteGamma hs le_rfl
  rw [Complex.partialGamma, intervalIntegral.integral_same, zero_add] at h
  exact h

/-- For `0 < s.re` and `x ≤ 0`, `Complex.upperIncompleteGamma s x = Complex.Gamma s`. -/
@[grind =]
theorem upperIncompleteGamma_of_nonpos_right {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : x ≤ 0) :
    upperIncompleteGamma s x = Complex.Gamma s := by
  rw [upperIncompleteGamma_def, max_eq_right hx, ← upperIncompleteGamma_eq_integral s le_rfl,
    upperIncompleteGamma_zero_right hs]

/-- For positive real shape `0 < s` and arbitrary threshold `x : ℝ`,
`Complex.upperIncompleteGamma (s : ℂ) x` coincides with `(Real.upperIncompleteGamma s x : ℂ)`. -/
theorem upperIncompleteGamma_ofReal_of_pos_left {s : ℝ} (hs : 0 < s) (x : ℝ) :
    upperIncompleteGamma (s : ℂ) x = (Real.upperIncompleteGamma s x : ℂ) := by
  rcases le_or_gt x 0 with hx | hx
  · have hs_re : 0 < ((s : ℂ)).re := by simpa only [ofReal_re] using hs
    rw [upperIncompleteGamma_of_nonpos_right hs_re hx, Real.upperIncompleteGamma_of_nonpos hs hx,
      Complex.Gamma_ofReal]
  · exact upperIncompleteGamma_ofReal_of_pos_right s hx

/-- At unit shape `s = 1` and `0 ≤ x`, `Complex.upperIncompleteGamma 1 x = Complex.exp (-x)`. -/
@[simp, grind =]
theorem upperIncompleteGamma_one_left {x : ℝ} (hx : 0 ≤ x) :
    upperIncompleteGamma 1 x = Complex.exp (-(x : ℂ)) := by
  rw [← ofReal_one, upperIncompleteGamma_ofReal_of_pos_left zero_lt_one x,
    Real.upperIncompleteGamma_one_left hx, ofReal_exp, ofReal_neg]

/-! ### Holomorphy in `s`, conjugation symmetry, and shift recurrence -/

private lemma abs_log_le_inv_add_self {t : ℝ} (ht : 0 < t) : |Real.log t| ≤ t⁻¹ + t := by
  rcases le_or_gt 1 t with ht1 | ht1
  · rw [abs_of_nonneg (Real.log_nonneg ht1)]
    have hlog : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht
    have hinv : 0 ≤ t⁻¹ := inv_nonneg.2 ht.le
    linarith
  · rw [abs_of_nonpos (Real.log_nonpos ht.le ht1.le), ← Real.log_inv]
    have hlog : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 ht)
    linarith

private lemma rpow_sub_one_le_add_of_mem_ball {s₀ s : ℂ} (hs : s ∈ Metric.ball s₀ 1) {t : ℝ}
    (ht : 0 < t) :
    t ^ (s.re - 1) ≤ t ^ (s₀.re - 2) + t ^ s₀.re := by
  rw [Metric.mem_ball, dist_eq_norm] at hs
  have hre : |s.re - s₀.re| ≤ 1 := by
    calc |s.re - s₀.re| = |(s - s₀).re| := by rw [sub_re]
      _ ≤ ‖s - s₀‖ := abs_re_le_norm (s - s₀)
      _ ≤ 1 := hs.le
  obtain ⟨hlow, hhigh⟩ := abs_sub_le_iff.mp hre
  rcases le_or_gt 1 t with ht1 | ht1
  · refine le_add_of_nonneg_of_le (Real.rpow_nonneg ht.le _) ?_
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  · refine le_add_of_le_of_nonneg ?_ (Real.rpow_nonneg ht.le _)
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1.le (by linarith)

/-- Differentiation under the integral sign with respect to the complex shape parameter `s`: for
`0 < x` and every `s₀ : ℂ`, `s ↦ Complex.upperIncompleteGamma s x` has complex derivative
`∫ t in Set.Ioi x, (Real.log t : ℂ) * (t : ℂ) ^ (s₀ - 1) * Complex.exp (-(t : ℂ))` at `s₀`. -/
theorem hasDerivAt_upperIncompleteGamma_left (s₀ : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s : ℂ ↦ upperIncompleteGamma s x)
      (∫ t in Set.Ioi x, (Real.log t : ℂ) * (t : ℂ) ^ (s₀ - 1) * Complex.exp (-(t : ℂ))) s₀ := by
  let F : ℂ → ℝ → ℂ := fun s t ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun s t ↦
    (Real.log t : ℂ) * ((t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ)))
  let bound : ℝ → ℝ := fun t ↦
    t ^ (s₀.re - 3) * Real.exp (-t) + 2 * (t ^ (s₀.re - 1) * Real.exp (-t)) +
      t ^ (s₀.re + 1) * Real.exp (-t)
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi x)) :=
    Eventually.of_forall fun s ↦ (integrableOn_cpow_mul_cexp_neg_Ioi s hx).aestronglyMeasurable
  have hF_int : Integrable (F s₀) (volume.restrict (Set.Ioi x)) :=
    integrableOn_cpow_mul_cexp_neg_Ioi s₀ hx
  have hlog_cont : ContinuousOn (fun t : ℝ ↦ (Real.log t : ℂ)) (Set.Ioi x) :=
    continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun t ht ↦ (hx.trans ht).ne')
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi x)) :=
    (hlog_cont.mul ((continuousOn_cpow_mul_cexp_neg s₀).mono
      (Set.Ioi_subset_Ioi hx.le))).aestronglyMeasurable measurableSet_Ioi
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi x)) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (s₀.re - 3) * Real.exp (-t)) (Set.Ioi x) := by
      simpa only [show s₀.re - 2 - 1 = s₀.re - 3 by ring] using
        Real.integrableOn_rpow_mul_exp_neg_Ioi (s := s₀.re - 2) hx
    have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (s₀.re - 1) * Real.exp (-t)) (Set.Ioi x) :=
      Real.integrableOn_rpow_mul_exp_neg_Ioi (s := s₀.re) hx
    have h3 : IntegrableOn (fun t : ℝ ↦ t ^ (s₀.re + 1) * Real.exp (-t)) (Set.Ioi x) := by
      simpa only [show s₀.re + 2 - 1 = s₀.re + 1 by ring] using
        Real.integrableOn_rpow_mul_exp_neg_Ioi (s := s₀.re + 2) hx
    exact (h1.add (h2.const_mul 2)).add h3
  have h_bound : ∀ᵐ t ∂volume.restrict (Set.Ioi x),
      ∀ s ∈ Metric.ball s₀ 1, ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht_pos : 0 < t := hx.trans ht
    rw [show F' s t = (Real.log t : ℂ) * ((t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ))) from rfl,
      norm_mul, norm_real, Real.norm_eq_abs, norm_cpow_mul_cexp_neg_of_pos s ht_pos]
    have hprod : |Real.log t| * (t ^ (s.re - 1) * Real.exp (-t)) ≤
        (t⁻¹ + t) * (t ^ (s₀.re - 2) + t ^ s₀.re) * Real.exp (-t) := by
      calc |Real.log t| * (t ^ (s.re - 1) * Real.exp (-t))
          = (|Real.log t| * t ^ (s.re - 1)) * Real.exp (-t) := by ring
        _ ≤ ((t⁻¹ + t) * (t ^ (s₀.re - 2) + t ^ s₀.re)) * Real.exp (-t) := by
            gcongr
            · exact abs_log_le_inv_add_self ht_pos
            · exact rpow_sub_one_le_add_of_mem_ball hs ht_pos
    refine hprod.trans_eq ?_
    have hr1 : t⁻¹ * t ^ (s₀.re - 2) = t ^ (s₀.re - 3) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos]
      congr 1; ring
    have hr2 : t⁻¹ * t ^ s₀.re = t ^ (s₀.re - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos]
      congr 1; ring
    have hr3 : t * t ^ (s₀.re - 2) = t ^ (s₀.re - 1) := by
      nth_rw 1 [← Real.rpow_one t]
      rw [← Real.rpow_add ht_pos]
      congr 1; ring
    have hr4 : t * t ^ s₀.re = t ^ (s₀.re + 1) := by
      nth_rw 1 [← Real.rpow_one t]
      rw [← Real.rpow_add ht_pos]
      congr 1; ring
    dsimp only [bound]
    calc (t⁻¹ + t) * (t ^ (s₀.re - 2) + t ^ s₀.re) * Real.exp (-t)
        = (t⁻¹ * t ^ (s₀.re - 2) + t⁻¹ * t ^ s₀.re +
            t * t ^ (s₀.re - 2) + t * t ^ s₀.re) * Real.exp (-t) := by ring
      _ = t ^ (s₀.re - 3) * Real.exp (-t) + 2 * (t ^ (s₀.re - 1) * Real.exp (-t)) +
            t ^ (s₀.re + 1) * Real.exp (-t) := by
          rw [hr1, hr2, hr3, hr4]; ring
  have h_diff : ∀ᵐ t ∂volume.restrict (Set.Ioi x),
      ∀ s ∈ Metric.ball s₀ 1, HasDerivAt (fun z : ℂ ↦ F z t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
    have ht_pos : 0 < t := hx.trans ht
    have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht_pos.ne'
    have hd : HasDerivAt (fun z : ℂ ↦ (t : ℂ) ^ (z - 1))
        ((t : ℂ) ^ (s - 1) * Complex.log (t : ℂ) * 1) s :=
      ((hasDerivAt_id s).sub_const 1).const_cpow (Or.inl ht_ne)
    refine (hd.mul_const (Complex.exp (-(t : ℂ)))).congr_deriv ?_
    rw [← ofReal_log ht_pos.le]
    dsimp only [F']
    ring
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have heq : (fun s : ℂ ↦ ∫ t in Set.Ioi x, F s t) = fun s : ℂ ↦ upperIncompleteGamma s x :=
    funext fun s ↦ (upperIncompleteGamma_eq_integral s hx.le).symm
  rw [heq] at key
  refine key.congr_deriv ?_
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [F']; ring

/-- For every `0 < x`, `s ↦ Complex.upperIncompleteGamma s x` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_upperIncompleteGamma_left {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun s : ℂ ↦ upperIncompleteGamma s x) :=
  fun s ↦ (hasDerivAt_upperIncompleteGamma_left s hx).differentiableAt

/-- For every `0 < x`, `s ↦ Complex.upperIncompleteGamma s x` is continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_upperIncompleteGamma_left {x : ℝ} (hx : 0 < x) :
    Continuous (fun s : ℂ ↦ upperIncompleteGamma s x) :=
  (differentiable_upperIncompleteGamma_left hx).continuous

/-- Schwarz reflection for `Complex.upperIncompleteGamma`: for every `s : ℂ` and `x : ℝ`,
`starRingEnd ℂ (Complex.upperIncompleteGamma s x) =`
`Complex.upperIncompleteGamma (starRingEnd ℂ s) x`. -/
theorem conj_upperIncompleteGamma (s : ℂ) (x : ℝ) :
    starRingEnd ℂ (upperIncompleteGamma s x) = upperIncompleteGamma (starRingEnd ℂ s) x := by
  rw [upperIncompleteGamma_def, upperIncompleteGamma_def, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := lt_of_le_of_lt (le_max_right x 0) ht
  have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht_pos.ne'
  rw [map_mul, cpow_def_of_ne_zero ht_ne, cpow_def_of_ne_zero ht_ne, ← exp_conj, ← exp_conj,
    map_mul, ← ofReal_log ht_pos.le, conj_ofReal, map_sub, map_one, map_neg, conj_ofReal]

/-- Shift-by-one recurrence on the right half-plane `0 < s.re` and `0 ≤ x`:
`Γ(s + 1, x) = s * Γ(s, x) + x ^ s * exp (-x)`. -/
theorem upperIncompleteGamma_add_one_of_re_pos {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    upperIncompleteGamma (s + 1) x =
      s * upperIncompleteGamma s x + (x : ℂ) ^ s * Complex.exp (-(x : ℂ)) := by
  have hs1 : 0 < (s + 1).re := by rw [add_re, one_re]; linarith
  have hs_ne : s ≠ 0 := by
    rintro rfl
    rw [zero_re] at hs
    exact lt_irrefl 0 hs
  have h0 := partialGamma_add_upperIncompleteGamma hs hx
  have h1 := partialGamma_add_upperIncompleteGamma hs1 hx
  have hp := Complex.partialGamma_add_one hs hx
  have hG := Complex.Gamma_add_one s hs_ne
  rw [ofReal_exp, ofReal_neg] at hp
  linear_combination h1 - s * h0 - hp + hG

/-- Shift-by-one recurrence: for every `s : ℂ` and `0 < x`,
`Γ(s + 1, x) = s * Γ(s, x) + x ^ s * exp (-x)`. -/
theorem upperIncompleteGamma_add_one (s : ℂ) {x : ℝ} (hx : 0 < x) :
    upperIncompleteGamma (s + 1) x =
      s * upperIncompleteGamma s x + (x : ℂ) ^ s * Complex.exp (-(x : ℂ)) := by
  let f : ℂ → ℂ := fun z ↦ upperIncompleteGamma (z + 1) x
  let g : ℂ → ℂ := fun z ↦
    z * upperIncompleteGamma z x + (x : ℂ) ^ z * Complex.exp (-(x : ℂ))
  have hf_diff : Differentiable ℂ f :=
    (differentiable_upperIncompleteGamma_left hx).comp (differentiable_id.add_const 1)
  have hg_diff : Differentiable ℂ g :=
    (differentiable_id.mul (differentiable_upperIncompleteGamma_left hx)).add
      ((differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))).mul_const _)
  have hf_ana : AnalyticOnNhd ℂ f Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hf_diff
  have hg_ana : AnalyticOnNhd ℂ g Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hg_diff
  have hev : f =ᶠ[𝓝 (1 : ℂ)] g := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hre : 0 < z.re := by
      have h1 : |(z - 1).re| ≤ ‖z - 1‖ := abs_re_le_norm (z - 1)
      rw [sub_re, one_re] at h1
      linarith [(abs_le.mp (h1.trans hz.le)).1]
    exact upperIncompleteGamma_add_one_of_re_pos hre hx.le
  exact congr_fun (hf_ana.eq_of_eventuallyEq hg_ana hev) s

/-! ### Scaled Laplace tail integrals -/

private lemma scaled_cpow_integrand_eq (s : ℂ) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    (c : ℂ) ^ (1 - s) * (((c * t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-((c * t : ℝ) : ℂ))) =
      (t : ℂ) ^ (s - 1) * Complex.exp (-((c * t : ℝ) : ℂ)) := by
  have hc_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  rw [ofReal_mul, mul_cpow_ofReal_nonneg hc.le ht.le, ← mul_assoc, ← mul_assoc,
    ← cpow_add _ _ hc_ne, show (1 - s) + (s - 1) = (0 : ℂ) by ring, cpow_zero, one_mul]

/-- For every `s : ℂ`, `0 < c`, and `0 < a`,
`t ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-((c * t : ℝ) : ℂ))` is integrable on `Set.Ioi a`. -/
theorem integrableOn_cpow_mul_cexp_neg_mul_Ioi (s : ℂ) {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-((c * t : ℝ) : ℂ))) (Set.Ioi a) := by
  have hcomp : IntegrableOn
      (fun t : ℝ ↦ ((c * t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-((c * t : ℝ) : ℂ)))
      (Set.Ioi a) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * Complex.exp (-(u : ℂ))) a hc).2
      (integrableOn_cpow_mul_cexp_neg_Ioi s (mul_pos hc ha))
  exact IntegrableOn.congr_fun (hcomp.const_mul ((c : ℂ) ^ (1 - s)))
    (fun t (ht : a < t) ↦ scaled_cpow_integrand_eq s hc (ha.trans ht)) measurableSet_Ioi

/-- For every `s : ℂ` and `0 < c`,
`t ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-((c * t : ℝ) : ℂ))` is integrable on `Set.Ioi 1`. -/
theorem integrableOn_cpow_mul_cexp_neg_mul_Ioi_one (s : ℂ) {c : ℝ} (hc : 0 < c) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-((c * t : ℝ) : ℂ))) (Set.Ioi 1) :=
  integrableOn_cpow_mul_cexp_neg_mul_Ioi s hc zero_lt_one

/-- Scaled Laplace tail integral on `(a, ∞)`: for every `s : ℂ`, `0 < c`, and `0 ≤ a`,
`∫ t in Set.Ioi a, (t : ℂ) ^ (s - 1) * Complex.exp (-((c * t : ℝ) : ℂ)) =`
`(c : ℂ) ^ (-s) * Complex.upperIncompleteGamma s (c * a)`. -/
theorem integral_Ioi_cpow_mul_cexp_neg_mul (s : ℂ) {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    ∫ t in Set.Ioi a, (t : ℂ) ^ (s - 1) * Complex.exp (-((c * t : ℝ) : ℂ)) =
      (c : ℂ) ^ (-s) * upperIncompleteGamma s (c * a) := by
  have hc_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hcongr : ∫ t in Set.Ioi a, (t : ℂ) ^ (s - 1) * Complex.exp (-((c * t : ℝ) : ℂ)) =
      ∫ t in Set.Ioi a,
        (c : ℂ) ^ (1 - s) * (((c * t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-((c * t : ℝ) : ℂ))) :=
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : a < t) ↦
      (scaled_cpow_integrand_eq s hc (ha.trans_lt ht)).symm
  rw [hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * Complex.exp (-(u : ℂ))) a hc,
    real_smul, ← mul_assoc, ← upperIncompleteGamma_eq_integral s (mul_nonneg hc.le ha)]
  congr 1
  rw [ofReal_inv, ← cpow_neg_one, ← cpow_add _ _ hc_ne]
  congr 1
  ring

/-- Scaled Laplace tail integral on `(1, ∞)`: for every `s : ℂ` and `0 < c`,
`∫ t in Set.Ioi 1, (t : ℂ) ^ (s - 1) * Complex.exp (-((c * t : ℝ) : ℂ)) =`
`(c : ℂ) ^ (-s) * Complex.upperIncompleteGamma s c`. -/
theorem integral_Ioi_one_cpow_mul_cexp_neg_mul (s : ℂ) {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-((c * t : ℝ) : ℂ)) =
      (c : ℂ) ^ (-s) * upperIncompleteGamma s c := by
  rw [integral_Ioi_cpow_mul_cexp_neg_mul s hc zero_le_one, mul_one]

/-! ### Uniform polynomial-exponential tail bounds -/

/-- Monotonicity-in-exponent majorant for `1 ≤ x`: if `s.re ≤ k + 1` for `k : ℕ`, then
`‖Complex.upperIncompleteGamma s x‖ ≤ Real.upperIncompleteGamma (k + 1) x`. -/
theorem norm_upperIncompleteGamma_le_of_one_le {s : ℂ} {x : ℝ} {k : ℕ} (hx : 1 ≤ x)
    (hs : s.re ≤ (k : ℝ) + 1) :
    ‖upperIncompleteGamma s x‖ ≤ Real.upperIncompleteGamma ((k + 1 : ℕ) : ℝ) x := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  refine (norm_upperIncompleteGamma_le_real s hx_pos).trans ?_
  rw [Real.upperIncompleteGamma_eq_integral hx_pos.le,
    Real.upperIncompleteGamma_eq_integral hx_pos.le]
  refine setIntegral_mono_on (Real.integrableOn_rpow_mul_exp_neg_Ioi hx_pos)
    (Real.integrableOn_rpow_mul_exp_neg_Ioi hx_pos) measurableSet_Ioi fun t ht ↦ ?_
  have ht1 : 1 ≤ t := hx.trans ht.le
  have hexp_le : s.re - 1 ≤ ((k + 1 : ℕ) : ℝ) - 1 := by
    push_cast
    linarith
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht1 hexp_le)
    (Real.exp_nonneg _)

/-- Uniform polynomial-exponential tail bound on half-planes `s.re ≤ B`: for every `B : ℝ`, there
exist `C > 0` and `k : ℕ` such that `‖Complex.upperIncompleteGamma s x‖ ≤ C * x ^ k * Real.exp (-x)`
for all `s : ℂ` with `s.re ≤ B` and all `x : ℝ` with `1 ≤ x`. -/
theorem exists_norm_upperIncompleteGamma_le_pow_mul_exp (B : ℝ) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ {s : ℂ} {x : ℝ}, s.re ≤ B → 1 ≤ x →
      ‖upperIncompleteGamma s x‖ ≤ C * x ^ k * Real.exp (-x) := by
  let k : ℕ := ⌈max B 0⌉₊
  let C : ℝ := (k.factorial : ℝ) * ((k : ℝ) + 1)
  have hC_pos : 0 < C := by
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.2 (Nat.factorial_pos k)
    positivity
  refine ⟨C, k, hC_pos, fun {s x} hs hx ↦ ?_⟩
  have hs_k : s.re ≤ (k : ℝ) + 1 := by
    have hB : B ≤ (k : ℝ) := (le_max_left B 0).trans (Nat.le_ceil _)
    linarith
  have hx_nonneg : 0 ≤ x := zero_le_one.trans hx
  refine (norm_upperIncompleteGamma_le_of_one_le hx hs_k).trans ?_
  rw [Real.upperIncompleteGamma_nat_add_one k hx_nonneg]
  have hsum : ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ) ≤ ((k : ℝ) + 1) * x ^ k := by
    calc ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ)
        ≤ ∑ _j ∈ Finset.range (k + 1), x ^ k := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hdiv : x ^ j / (j.factorial : ℝ) ≤ x ^ j :=
            div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos j)
          exact hdiv.trans (pow_le_pow_right₀ hx hj_le)
      _ = ((k : ℝ) + 1) * x ^ k := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  calc (k.factorial : ℝ) * Real.exp (-x) * ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ)
      ≤ (k.factorial : ℝ) * Real.exp (-x) * (((k : ℝ) + 1) * x ^ k) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C * x ^ k * Real.exp (-x) := by dsimp only [C]; ring

end Complex

end Papers.arxiv_2609_29898

end
