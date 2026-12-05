module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Xin Xie, "Electromechanical Domain Wall
   Propagation in Dielectric Elastomers: An Exact Geometric Resolution via Conformal Mapping",
   arXiv:2609.03913 (v1), https://arxiv.org/abs/2609.03913. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.03913/README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2609_03913.ConformalElectrodynamics
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Mid-Plane Complex-Analytic Taylor Expansion of the Boundary Metric (Equation (7))

This module formalizes the mid-plane Taylor expansion of Equation (7) in Section IV.A of
Yu-Xin Xie, *Electromechanical Domain Wall Propagation in Dielectric Elastomers: An Exact
Geometric Resolution via Conformal Mapping* (`arXiv:2609.03913v1`).

## Main declarations

- `Papers.«arxiv-2609.03913».metricExpansionFactor`,
  `Papers.«arxiv-2609.03913».expandedBoundaryMetric`: The second-order boundary metric expansion
  $|f'| \approx h [1 - \frac{1}{12}(\partial_\xi^2 h / h) + \frac{1}{8}(\partial_\xi h / h)^2]$
  (Equation (7)).
- `Papers.«arxiv-2609.03913».conformalBoundaryThickness`,
  `Papers.«arxiv-2609.03913».longWaveConformalMap`: Physical thickness
  $h(\xi) = 2\,\mathrm{Im}\,f(\xi + \mathrm{i}/2)$ and long-wave rescaled conformal mapping
  $f_\epsilon(\zeta) = \epsilon^{-1} F(x_0 + \epsilon(\zeta - \xi))$.
- `Papers.«arxiv-2609.03913».midplaneTaylor_metricExpansion`: Complex-analytic derivation proving
  that for any real-on-$\mathbb{R}$ analytic map $F$ with $F'(x_0) > 0$, the conformal boundary
  metric $|f_\epsilon'(\xi + \mathrm{i}/2)|$ agrees with `expandedBoundaryMetric` through
  $O(\epsilon^2)$, with $o(\epsilon^2)$ remainder as $\epsilon \to 0^+$.
- `Papers.«arxiv-2609.03913».midplaneTaylor_metricExpansion_exp`: Concrete non-vacuity
  instantiation on $F(z) = \mathrm{e}^z$ at $x_0 = 0$.
-/

public section

namespace Papers.arxiv_2609_03913

open Complex Filter Real Set

/-- **Equation (7) Dimensionless Metric Correction Factor (`m0903a.tex:94–96`)**:
$$1 - \frac{1}{12} \frac{\partial_\xi^2 h}{h} + \frac{1}{8} \frac{(\partial_\xi h)^2}{h^2}.$$ -/
noncomputable def metricExpansionFactor (h dh d2h : ℝ) : ℝ :=
  1 - (1 / 12 : ℝ) * (d2h / h) + (1 / 8 : ℝ) * (dh / h) ^ 2

theorem metricExpansionFactor_def (h dh d2h : ℝ) :
    metricExpansionFactor h dh d2h =
      1 - (1 / 12 : ℝ) * (d2h / h) + (1 / 8 : ℝ) * (dh / h) ^ 2 := by
  rfl

/-- **Equation (7) Second-Order Boundary Metric Expansion (`m0903a.tex:94–96`)**:
$$|f'| \approx h \left[ 1 - \frac{1}{12}\frac{\partial_\xi^2 h}{h} +
\frac{1}{8}\frac{(\partial_\xi h)^2}{h^2} \right].$$ -/
noncomputable def expandedBoundaryMetric (h dh d2h : ℝ) : ℝ :=
  h * metricExpansionFactor h dh d2h

theorem expandedBoundaryMetric_def (h dh d2h : ℝ) :
    expandedBoundaryMetric h dh d2h =
      h * (1 - (1 / 12 : ℝ) * (d2h / h) + (1 / 8 : ℝ) * (dh / h) ^ 2) := by
  rfl

/-- Physical membrane thickness $h(\xi) = 2\,\mathrm{Im}\,f(\xi + \mathrm{i}/2)$ extracted from
a conformal mapping $z = f(\zeta)$ symmetric about the mid-plane $\eta = 0$, where the upper
and lower surfaces lie at $y = \pm h/2$ (`m0903a.tex:42, 93–96`). -/
noncomputable def conformalBoundaryThickness (f : ℂ → ℂ) (ξ : ℝ) : ℝ :=
  2 * (f (upperBoundary ξ)).im

theorem conformalBoundaryThickness_def (f : ℂ → ℂ) (ξ : ℝ) :
    conformalBoundaryThickness f ξ = 2 * (f (upperBoundary ξ)).im := by
  rfl

/-- Long-wave rescaled conformal mapping $f_\epsilon(\zeta) = \epsilon^{-1}
F(x_0 + \epsilon(\zeta - \xi))$ generated from an analytic profile $F : \mathbb{C} \to \mathbb{C}$
centered at a mid-plane point $x_0 \in \mathbb{R}$, producing slowly varying boundary geometry as
the aspect ratio $\epsilon \to 0^+$ (`m0903a.tex:93–96`). -/
noncomputable def longWaveConformalMap (F : ℂ → ℂ) (x₀ ξ ε : ℝ) (ζ : ℂ) : ℂ :=
  (ε : ℂ)⁻¹ * F ((x₀ : ℂ) + (ε : ℂ) * (ζ - (ξ : ℂ)))

theorem longWaveConformalMap_def (F : ℂ → ℂ) (x₀ ξ ε : ℝ) (ζ : ℂ) :
    longWaveConformalMap F x₀ ξ ε ζ =
      (ε : ℂ)⁻¹ * F ((x₀ : ℂ) + (ε : ℂ) * (ζ - (ξ : ℂ))) := by
  rfl

private lemma im_deriv_eq_zero_of_eventually_im_zero {G : ℂ → ℂ} {x : ℝ}
    (hG : DifferentiableAt ℂ G (x : ℂ))
    (hReal : ∀ᶠ t : ℝ in nhds x, (G (t : ℂ)).im = 0) :
    (deriv G (x : ℂ)).im = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => G (t : ℂ)) (deriv G (x : ℂ)) x := by
    have h := (hG.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x
      (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := x))
    simpa [Function.comp_def, smul_eq_mul] using h
  have h2 : HasDerivAt (fun t : ℝ => (G (t : ℂ)).im) (deriv G (x : ℂ)).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h1
  have h3 : HasDerivAt (fun t : ℝ => (G (t : ℂ)).im) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hReal
  exact h2.unique h3

private lemma hasDerivAt_imagRay_re {G : ℂ → ℂ} {x₀ ε : ℝ}
    (hG : DifferentiableAt ℂ G ((x₀ : ℂ) + ((ε / 2 : ℝ) : ℂ) * I)) :
    HasDerivAt (fun t : ℝ => (G ((x₀ : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re)
      (-(deriv G ((x₀ : ℂ) + ((ε / 2 : ℝ) : ℂ) * I)).im / 2) ε := by
  have hγ : HasDerivAt (fun t : ℝ => (x₀ : ℂ) + ((t / 2 : ℝ) : ℂ) * I) ((1 / 2 : ℂ) * I) ε := by
    have hhalf : HasDerivAt (fun t : ℝ => ((t / 2 : ℝ) : ℂ)) (1 / 2 : ℂ) ε := by
      have h := (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := ε)).div_const (2 : ℂ)
      convert h using 1
      · ext t; push_cast; rfl
      · simp
    simpa using (hhalf.mul_const I).const_add (x₀ : ℂ)
  have hcomp : HasDerivAt (fun t : ℝ => G ((x₀ : ℂ) + ((t / 2 : ℝ) : ℂ) * I))
      ((1 / 2 : ℂ) * I * deriv G ((x₀ : ℂ) + ((ε / 2 : ℝ) : ℂ) * I)) ε := by
    have h := (hG.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt ε hγ
    simpa [Function.comp_def, smul_eq_mul] using h
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt ε hcomp
  refine hre.congr_deriv ?_
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
  ring

private lemma hasDerivAt_imagRay_im {G : ℂ → ℂ} {x₀ ε : ℝ}
    (hG : DifferentiableAt ℂ G ((x₀ : ℂ) + ((ε / 2 : ℝ) : ℂ) * I)) :
    HasDerivAt (fun t : ℝ => (G ((x₀ : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).im)
      ((deriv G ((x₀ : ℂ) + ((ε / 2 : ℝ) : ℂ) * I)).re / 2) ε := by
  have hγ : HasDerivAt (fun t : ℝ => (x₀ : ℂ) + ((t / 2 : ℝ) : ℂ) * I) ((1 / 2 : ℂ) * I) ε := by
    have hhalf : HasDerivAt (fun t : ℝ => ((t / 2 : ℝ) : ℂ)) (1 / 2 : ℂ) ε := by
      have h := (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := ε)).div_const (2 : ℂ)
      convert h using 1
      · ext t; push_cast; rfl
      · simp
    simpa using (hhalf.mul_const I).const_add (x₀ : ℂ)
  have hcomp : HasDerivAt (fun t : ℝ => G ((x₀ : ℂ) + ((t / 2 : ℝ) : ℂ) * I))
      ((1 / 2 : ℂ) * I * deriv G ((x₀ : ℂ) + ((ε / 2 : ℝ) : ℂ) * I)) ε := by
    have h := (hG.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt ε hγ
    simpa [Function.comp_def, smul_eq_mul] using h
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt ε hcomp
  refine him.congr_deriv ?_
  simp only [Complex.imCLM_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
  ring

private lemma tendsto_div_id_of_hasDerivAt_zero {r : ℝ → ℝ}
    (hr0 : r 0 = 0) (hr : HasDerivAt r 0 0) :
    Tendsto (fun t : ℝ => r t / t) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hr
  have hsub : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhdsWithin (0 : ℝ) ({0}ᶜ) :=
    nhdsWithin_mono 0 (fun _ hx => ne_of_gt hx)
  refine (hslope.mono_left hsub).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [hr0, div_eq_inv_mul]

private lemma tendsto_div_pow_succ_of_hasDerivAt {r r' : ℝ → ℝ} {k : ℕ}
    (hr0 : r 0 = 0)
    (hderiv : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt r (r' t) t)
    (hr' : Tendsto (fun t : ℝ => r' t / t ^ k) (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    Tendsto (fun t : ℝ => r t / t ^ (k + 1)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds] at hr' ⊢
  intro η hη
  obtain ⟨δ₁, hδ₁, hbound⟩ := hr' (η / 2) (half_pos hη)
  obtain ⟨δ₂, hδ₂, hder⟩ := Metric.eventually_nhds_iff.mp hderiv
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro t ht hdist
  have ht_pos : 0 < t := ht
  have ht_lt₁ : t < δ₁ := by
    have : |t| < min δ₁ δ₂ := by simpa [Real.dist_eq] using hdist
    exact lt_of_lt_of_le (by rwa [abs_of_pos ht_pos] at this) (min_le_left _ _)
  have ht_lt₂ : t < δ₂ := by
    have : |t| < min δ₁ δ₂ := by simpa [Real.dist_eq] using hdist
    exact lt_of_lt_of_le (by rwa [abs_of_pos ht_pos] at this) (min_le_right _ _)
  have hcont : ContinuousOn r (Icc 0 t) := by
    intro s hs
    have hs_dist : dist s 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 ht_lt₂
    exact (hder hs_dist).continuousAt.continuousWithinAt
  have hdiff : ∀ s ∈ Ioo 0 t, HasDerivAt r (r' s) s := by
    intro s hs
    have hs_dist : dist s 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact lt_trans hs.2 ht_lt₂
    exact hder hs_dist
  obtain ⟨c, ⟨hc0, hct⟩, hslope⟩ := exists_hasDerivAt_eq_slope r r' ht_pos hcont hdiff
  have hc_dist : dist c 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc0]
    exact lt_trans hct ht_lt₁
  have hrc : |r' c| / |c| ^ k < η / 2 := by
    simpa [Real.dist_eq] using hbound hc0 hc_dist
  have hck_pos : 0 < c ^ k := pow_pos hc0 k
  have htk_pos : 0 < t ^ k := pow_pos ht_pos k
  have hrc_abs : |r' c| < (η / 2) * c ^ k := by
    rw [abs_of_pos hc0] at hrc
    exact (div_lt_iff₀ hck_pos).mp hrc
  have hck_le : c ^ k ≤ t ^ k := pow_le_pow_left₀ (le_of_lt hc0) (le_of_lt hct) k
  have hr_eq : r t / t ^ (k + 1) = r' c / t ^ k := by
    rw [hr0, sub_zero, sub_zero] at hslope
    rw [pow_succ', ← div_div, hslope]
  rw [Real.dist_eq, sub_zero, hr_eq, abs_div, abs_of_pos htk_pos]
  calc |r' c| / t ^ k
      < ((η / 2) * c ^ k) / t ^ k := div_lt_div_of_pos_right hrc_abs htk_pos
    _ ≤ ((η / 2) * t ^ k) / t ^ k := by
        apply div_le_div_of_nonneg_right _ (le_of_lt htk_pos)
        exact mul_le_mul_of_nonneg_left hck_le (le_of_lt (half_pos hη))
    _ = η / 2 := mul_div_cancel_right₀ (η / 2) (ne_of_gt htk_pos)
    _ < η := half_lt_self hη

private lemma taylor_order1_tendsto {g : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hg0 : g 0 = c₀) (hd : HasDerivAt g c₁ 0) :
    Tendsto (fun t : ℝ => (g t - (c₀ + c₁ * t)) / t) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  refine tendsto_div_id_of_hasDerivAt_zero (by simp [hg0]) ?_
  have hp : HasDerivAt (fun t : ℝ => c₀ + c₁ * t) c₁ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c₁ |>.const_add c₀
  simpa using hd.fun_sub hp

private lemma taylor_order2_tendsto {g g' : ℝ → ℝ} {c₀ c₁ c₂ : ℝ}
    (hg0 : g 0 = c₀) (hg'0 : g' 0 = c₁)
    (h1 : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt g (g' t) t)
    (h2 : HasDerivAt g' c₂ 0) :
    Tendsto (fun t : ℝ => (g t - (c₀ + c₁ * t + (c₂ / 2) * t ^ 2)) / t ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  refine tendsto_div_pow_succ_of_hasDerivAt (r' := fun t => g' t - (c₁ + c₂ * t)) (k := 1)
    (by simp [hg0]) ?_ ?_
  · filter_upwards [h1] with t ht
    have hp : HasDerivAt (fun s : ℝ => c₀ + c₁ * s + (c₂ / 2) * s ^ 2) (c₁ + c₂ * t) t := by
      have hlin : HasDerivAt (fun s : ℝ => c₀ + c₁ * s) c₁ t := by
        simpa using (hasDerivAt_id t).const_mul c₁ |>.const_add c₀
      have hquad : HasDerivAt (fun s : ℝ => (c₂ / 2) * s ^ 2) (c₂ * t) t := by
        have h := ((hasDerivAt_id t).pow 2).const_mul (c₂ / 2)
        refine h.congr_deriv ?_
        simp only [id_eq]
        ring
      exact hlin.fun_add hquad
    exact ht.fun_sub hp
  · simpa [pow_one] using taylor_order1_tendsto hg'0 h2

private lemma taylor_order3_tendsto {g g' g'' : ℝ → ℝ} {c₀ c₁ c₂ c₃ : ℝ}
    (hg0 : g 0 = c₀) (hg'0 : g' 0 = c₁) (hg''0 : g'' 0 = c₂)
    (h1 : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt g (g' t) t)
    (h2 : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt g' (g'' t) t)
    (h3 : HasDerivAt g'' c₃ 0) :
    Tendsto (fun t : ℝ => (g t - (c₀ + c₁ * t + (c₂ / 2) * t ^ 2 + (c₃ / 6) * t ^ 3)) / t ^ 3)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  refine tendsto_div_pow_succ_of_hasDerivAt
    (r' := fun t => g' t - (c₁ + c₂ * t + (c₃ / 2) * t ^ 2)) (k := 2) (by simp [hg0]) ?_ ?_
  · filter_upwards [h1] with t ht
    have hp :
        HasDerivAt (fun s : ℝ => c₀ + c₁ * s + (c₂ / 2) * s ^ 2 + (c₃ / 6) * s ^ 3)
          (c₁ + c₂ * t + (c₃ / 2) * t ^ 2) t := by
      have hlin : HasDerivAt (fun s : ℝ => c₀ + c₁ * s) c₁ t := by
        simpa using (hasDerivAt_id t).const_mul c₁ |>.const_add c₀
      have hquad : HasDerivAt (fun s : ℝ => (c₂ / 2) * s ^ 2) (c₂ * t) t := by
        have h := ((hasDerivAt_id t).pow 2).const_mul (c₂ / 2)
        refine h.congr_deriv ?_
        simp only [id_eq]
        ring
      have hcub : HasDerivAt (fun s : ℝ => (c₃ / 6) * s ^ 3) ((c₃ / 2) * t ^ 2) t := by
        have h := ((hasDerivAt_id t).pow 3).const_mul (c₃ / 6)
        refine h.congr_deriv ?_
        simp only [id_eq]
        ring
      exact (hlin.fun_add hquad).fun_add hcub
    exact ht.fun_sub hp
  · exact taylor_order2_tendsto hg'0 hg''0 h2 h3

/-- **Equation (7) Complex-Analytic Mid-Plane Taylor Expansion (`m0903a.tex:93–96`)**:
Let $F : \mathbb{C} \to \mathbb{C}$ be analytic at a mid-plane point $x_0 \in \mathbb{R}$,
symmetric about the real axis ($\mathrm{Im}\,F(x) = 0$ for real $x$ near $x_0$), with positive
orientation $F'(x_0) > 0$. For the long-wave rescaled conformal mapping
$f_\epsilon(\zeta) = \epsilon^{-1} F(x_0 + \epsilon(\zeta - \xi))$ and its upper-surface physical
thickness $h_\epsilon(t) = 2\,\mathrm{Im}\,f_\epsilon(t + \mathrm{i}/2)$, the true conformal
boundary metric $|f_\epsilon'(\xi + \mathrm{i}/2)|$ agrees with the Equation (7) second-order
expansion $h_\epsilon [1 - \frac{1}{12} h_\epsilon'' / h_\epsilon +
\frac{1}{8}(h_\epsilon' / h_\epsilon)^2]$ through $O(\epsilon^2)$, i.e., with $o(\epsilon^2)$
remainder as $\epsilon \to 0^+$:
$$\lim_{\epsilon \to 0^+} \frac{|f_\epsilon'(\xi + \mathrm{i}/2)| -
h_\epsilon(\xi)\left[1 - \frac{1}{12}\frac{h_\epsilon''(\xi)}{h_\epsilon(\xi)} +
\frac{1}{8}\left(\frac{h_\epsilon'(\xi)}{h_\epsilon(\xi)}\right)^2\right]}{\epsilon^2} = 0.$$ -/
theorem midplaneTaylor_metricExpansion {F : ℂ → ℂ} {x₀ ξ : ℝ}
    (hF : AnalyticAt ℂ F (x₀ : ℂ))
    (hReal : ∀ᶠ x : ℝ in nhds x₀, (F (x : ℂ)).im = 0)
    (hpos : 0 < (deriv F (x₀ : ℂ)).re) :
    Tendsto
      (fun ε : ℝ =>
        let f := longWaveConformalMap F x₀ ξ ε
        let h := conformalBoundaryThickness f
        (boundaryMetricUpper f ξ -
          expandedBoundaryMetric (h ξ) (deriv h ξ) (deriv (deriv h) ξ)) / ε ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hF₁ : AnalyticAt ℂ (deriv F) (x₀ : ℂ) := hF.deriv
  have hF₂ : AnalyticAt ℂ (deriv (deriv F)) (x₀ : ℂ) := hF₁.deriv
  have hEvF : ∀ᶠ z in nhds (x₀ : ℂ), DifferentiableAt ℂ F z :=
    hF.eventually_analyticAt.mono (fun _ hz => hz.differentiableAt)
  have hEvF₁ : ∀ᶠ z in nhds (x₀ : ℂ), DifferentiableAt ℂ (deriv F) z :=
    hF₁.eventually_analyticAt.mono (fun _ hz => hz.differentiableAt)
  have hEvF₂ : ∀ᶠ z in nhds (x₀ : ℂ), DifferentiableAt ℂ (deriv (deriv F)) z :=
    hF₂.eventually_analyticAt.mono (fun _ hz => hz.differentiableAt)
  have hEvF_real : ∀ᶠ x : ℝ in nhds x₀, DifferentiableAt ℂ F (x : ℂ) :=
    (Complex.continuous_ofReal.tendsto x₀).eventually hEvF
  have hEvF₁_real : ∀ᶠ x : ℝ in nhds x₀, DifferentiableAt ℂ (deriv F) (x : ℂ) :=
    (Complex.continuous_ofReal.tendsto x₀).eventually hEvF₁
  have hReal₁ : ∀ᶠ x : ℝ in nhds x₀, (deriv F (x : ℂ)).im = 0 := by
    filter_upwards [hEvF_real, hReal.eventually_nhds] with x hx hRx
    exact im_deriv_eq_zero_of_eventually_im_zero hx hRx
  have hReal₂ : ∀ᶠ x : ℝ in nhds x₀, (deriv (deriv F) (x : ℂ)).im = 0 := by
    filter_upwards [hEvF₁_real, hReal₁.eventually_nhds] with x hx hRx
    exact im_deriv_eq_zero_of_eventually_im_zero hx hRx
  have hIm0 : (F (x₀ : ℂ)).im = 0 := hReal.self_of_nhds
  have hIm1 : (deriv F (x₀ : ℂ)).im = 0 := hReal₁.self_of_nhds
  have hIm2 : (deriv (deriv F) (x₀ : ℂ)).im = 0 := hReal₂.self_of_nhds
  have hIm3 : (deriv (deriv (deriv F)) (x₀ : ℂ)).im = 0 :=
    im_deriv_eq_zero_of_eventually_im_zero hF₂.differentiableAt hReal₂
  set a₁ : ℝ := (deriv F (x₀ : ℂ)).re
  set a₂ : ℝ := (deriv (deriv F) (x₀ : ℂ)).re
  set a₃ : ℝ := (deriv (deriv (deriv F)) (x₀ : ℂ)).re
  let γ : ℝ → ℂ := fun ε => (x₀ : ℂ) + ((ε / 2 : ℝ) : ℂ) * I
  have hγ_tendsto : Tendsto γ (nhds (0 : ℝ)) (nhds (x₀ : ℂ)) := by
    have hcont : Continuous γ := by
      unfold γ
      fun_prop
    simpa [γ] using hcont.tendsto (0 : ℝ)
  have hEvγ : ∀ᶠ ε : ℝ in nhds 0, DifferentiableAt ℂ F (γ ε) :=
    hγ_tendsto.eventually hEvF
  have hEvγ₁ : ∀ᶠ ε : ℝ in nhds 0, DifferentiableAt ℂ (deriv F) (γ ε) :=
    hγ_tendsto.eventually hEvF₁
  have hF₂_0 : DifferentiableAt ℂ (deriv (deriv F)) ((x₀ : ℂ) + ((0 / 2 : ℝ) : ℂ) * I) := by
    simpa using hF₂.differentiableAt
  have hTaylor_F_im :
      Tendsto
        (fun ε : ℝ => ((F (γ ε)).im - ((a₁ / 2) * ε - (a₃ / 48) * ε ^ 3)) / ε ^ 3)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h := taylor_order3_tendsto
      (g := fun ε => (F (γ ε)).im)
      (g' := fun ε => (deriv F (γ ε)).re / 2)
      (g'' := fun ε => -(deriv (deriv F) (γ ε)).im / 4)
      (c₀ := 0) (c₁ := a₁ / 2) (c₂ := 0) (c₃ := -a₃ / 8)
      (by simp [γ, hIm0])
      (by simp [γ, a₁])
      (by simp [γ, hIm2])
      (hEvγ.mono (fun ε hε => hasDerivAt_imagRay_im hε))
      (hEvγ₁.mono (fun ε hε => by
        refine ((hasDerivAt_imagRay_re hε).div_const 2).congr_deriv ?_
        simp only [γ]
        ring))
      (by
        have h3 := (hasDerivAt_imagRay_im hF₂_0).neg.div_const 4
        refine h3.congr_deriv ?_
        simp only [zero_div, Complex.ofReal_zero, zero_mul, add_zero, a₃]
        ring)
    refine h.congr (fun ε => ?_)
    ring
  have hTaylor_F1_re :
      Tendsto
        (fun ε : ℝ => ((deriv F (γ ε)).re - (a₁ - (a₃ / 8) * ε ^ 2)) / ε ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h := taylor_order2_tendsto
      (g := fun ε => (deriv F (γ ε)).re)
      (g' := fun ε => -(deriv (deriv F) (γ ε)).im / 2)
      (c₀ := a₁) (c₁ := 0) (c₂ := -a₃ / 4)
      (by simp [γ, a₁])
      (by simp [γ, hIm2])
      (hEvγ₁.mono (fun ε hε => hasDerivAt_imagRay_re hε))
      (by
        have h2 := (hasDerivAt_imagRay_im hF₂_0).neg.div_const 2
        refine h2.congr_deriv ?_
        simp only [zero_div, Complex.ofReal_zero, zero_mul, add_zero, a₃]
        ring)
    refine h.congr (fun ε => ?_)
    ring
  have hTaylor_F1_im :
      Tendsto
        (fun ε : ℝ => ((deriv F (γ ε)).im - (a₂ / 2) * ε) / ε ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h := taylor_order2_tendsto
      (g := fun ε => (deriv F (γ ε)).im)
      (g' := fun ε => (deriv (deriv F) (γ ε)).re / 2)
      (c₀ := 0) (c₁ := a₂ / 2) (c₂ := 0)
      (by simp [γ, hIm1])
      (by simp [γ, a₂])
      (hEvγ₁.mono (fun ε hε => hasDerivAt_imagRay_im hε))
      (by
        have h2 := (hasDerivAt_imagRay_re hF₂_0).div_const 2
        refine h2.congr_deriv ?_
        simp only [zero_div, Complex.ofReal_zero, zero_mul, add_zero, hIm3]
        ring)
    refine h.congr (fun ε => ?_)
    ring
  have hTaylor_F2_im :
      Tendsto
        (fun ε : ℝ => ((deriv (deriv F) (γ ε)).im - (a₃ / 2) * ε) / ε)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h := taylor_order1_tendsto
      (g := fun ε => (deriv (deriv F) (γ ε)).im)
      (c₀ := 0) (c₁ := a₃ / 2)
      (by simp [γ, hIm2])
      (by
        have h1 := hasDerivAt_imagRay_im hF₂_0
        simpa [γ, a₃] using h1)
    refine h.congr (fun ε => ?_)
    ring
  have hEv_all : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      0 < ε ∧
      (∀ᶠ z in nhds (γ ε), DifferentiableAt ℂ F z) ∧
      (∀ᶠ z in nhds (γ ε), DifferentiableAt ℂ (deriv F) z) := by
    have h1 : ∀ᶠ ε : ℝ in nhds 0, ∀ᶠ z in nhds (γ ε), DifferentiableAt ℂ F z :=
      hγ_tendsto.eventually hEvF.eventually_nhds
    have h2 : ∀ᶠ ε : ℝ in nhds 0, ∀ᶠ z in nhds (γ ε), DifferentiableAt ℂ (deriv F) z :=
      hγ_tendsto.eventually hEvF₁.eventually_nhds
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2]
      with ε hε h1ε h2ε
    exact ⟨hε, h1ε, h2ε⟩
  let H_val : ℝ → ℝ := fun ε => 2 * ε⁻¹ * (F (γ ε)).im
  let dH_val : ℝ → ℝ := fun ε => 2 * (deriv F (γ ε)).im
  let d2H_val : ℝ → ℝ := fun ε => 2 * ε * (deriv (deriv F) (γ ε)).im
  let u_val : ℝ → ℝ := fun ε => (deriv F (γ ε)).re ^ 2 + (deriv F (γ ε)).im ^ 2
  let v_val : ℝ → ℝ := fun ε => expandedBoundaryMetric (H_val ε) (dH_val ε) (d2H_val ε)
  have hIdent :
      ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
        (let f := longWaveConformalMap F x₀ ξ ε
         let h := conformalBoundaryThickness f
         boundaryMetricUpper f ξ = Real.sqrt (u_val ε) ∧
         h ξ = H_val ε ∧
         deriv h ξ = dH_val ε ∧
         deriv (deriv h) ξ = d2H_val ε) := by
    filter_upwards [hEv_all] with ε ⟨hε_pos, hF_nhds, hF1_nhds⟩
    have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
    have hεc_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_ne
    let f : ℂ → ℂ := longWaveConformalMap F x₀ ξ ε
    let h : ℝ → ℝ := conformalBoundaryThickness f
    have harg_upper : (x₀ : ℂ) + (ε : ℂ) * (upperBoundary ξ - (ξ : ℂ)) = γ ε := by
      rw [upperBoundary_def]
      simp only [γ]
      push_cast
      ring
    have hderiv_f_at : ∀ z : ℂ, DifferentiableAt ℂ F ((x₀ : ℂ) + (ε : ℂ) * (z - (ξ : ℂ))) →
        HasDerivAt f (deriv F ((x₀ : ℂ) + (ε : ℂ) * (z - (ξ : ℂ)))) z := by
      intro z hz
      have hlin : HasDerivAt (fun w : ℂ => (x₀ : ℂ) + (ε : ℂ) * (w - (ξ : ℂ))) (ε : ℂ) z := by
        simpa using (((hasDerivAt_id z).sub_const (ξ : ℂ)).const_mul (ε : ℂ)).const_add (x₀ : ℂ)
      have hcomp := (hz.hasDerivAt.comp z hlin).const_mul (ε : ℂ)⁻¹
      refine hcomp.congr_deriv ?_
      field_simp [hεc_ne]
    have hderiv_f_upper : deriv f (upperBoundary ξ) = deriv F (γ ε) := by
      have hz := hF_nhds.self_of_nhds
      rw [← harg_upper] at hz
      rw [(hderiv_f_at (upperBoundary ξ) hz).deriv, harg_upper]
    have hupper_cont : Continuous upperBoundary := by
      have heq : upperBoundary = fun t : ℝ => (t : ℂ) + (1 / 2 : ℂ) * I :=
        funext upperBoundary_def
      rw [heq]
      fun_prop
    have harg_cont :
        Continuous (fun t : ℝ => (x₀ : ℂ) + (ε : ℂ) * (upperBoundary t - (ξ : ℂ))) := by
      fun_prop
    have harg_tendsto :
        Tendsto (fun t : ℝ => (x₀ : ℂ) + (ε : ℂ) * (upperBoundary t - (ξ : ℂ)))
          (nhds ξ) (nhds (γ ε)) := by
      simpa [harg_upper] using harg_cont.tendsto ξ
    have hup_at : ∀ t : ℝ, HasDerivAt upperBoundary 1 t := by
      intro t
      have heq : upperBoundary = fun s : ℝ => (s : ℂ) + (1 / 2 : ℂ) * I :=
        funext upperBoundary_def
      rw [heq]
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).add_const ((1 / 2 : ℂ) * I)
    have hderiv_h_ev :
        deriv h =ᶠ[nhds ξ]
          fun t => 2 * (deriv F ((x₀ : ℂ) + (ε : ℂ) * (upperBoundary t - (ξ : ℂ)))).im := by
      filter_upwards [harg_tendsto.eventually hF_nhds] with t ht
      have hf_t := hderiv_f_at (upperBoundary t) ht
      have hcomp_t : HasDerivAt (fun s : ℝ => f (upperBoundary s))
          (deriv F ((x₀ : ℂ) + (ε : ℂ) * (upperBoundary t - (ξ : ℂ)))) t := by
        have h := (hf_t.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hup_at t)
        simpa [Function.comp_def, smul_eq_mul] using h
      have him_t := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcomp_t).const_mul (2 : ℝ)
      exact him_t.deriv
    have hdh_ξ : deriv h ξ = dH_val ε := by
      simpa [dH_val, harg_upper] using hderiv_h_ev.self_of_nhds
    have hd2h_ξ : deriv (deriv h) ξ = d2H_val ε := by
      rw [hderiv_h_ev.deriv_eq]
      have harg_deriv : HasDerivAt
          (fun t : ℝ => (x₀ : ℂ) + (ε : ℂ) * (upperBoundary t - (ξ : ℂ))) (ε : ℂ) ξ := by
        simpa using (((hup_at ξ).sub_const (ξ : ℂ)).const_mul (ε : ℂ)).const_add (x₀ : ℂ)
      have hF1_at := hF1_nhds.self_of_nhds
      rw [← harg_upper] at hF1_at
      have hcomp : HasDerivAt
          (fun t : ℝ => deriv F ((x₀ : ℂ) + (ε : ℂ) * (upperBoundary t - (ξ : ℂ))))
          ((ε : ℂ) * deriv (deriv F) ((x₀ : ℂ) + (ε : ℂ) * (upperBoundary ξ - (ξ : ℂ)))) ξ := by
        have h :=
          (hF1_at.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt ξ harg_deriv
        simpa [Function.comp_def, smul_eq_mul] using h
      have him : HasDerivAt
          (fun t : ℝ => 2 * (deriv F ((x₀ : ℂ) + (ε : ℂ) * (upperBoundary t - (ξ : ℂ)))).im)
          (2 * ((ε : ℂ) *
            deriv (deriv F) ((x₀ : ℂ) + (ε : ℂ) * (upperBoundary ξ - (ξ : ℂ)))).im) ξ := by
        have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt ξ hcomp).const_mul (2 : ℝ)
        simpa [Function.comp_def, Complex.imCLM_apply] using h
      rw [him.deriv, harg_upper]
      simp only [d2H_val, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hnorm_eq : boundaryMetricUpper f ξ = Real.sqrt (u_val ε) := by
      rw [boundaryMetricUpper_apply, hderiv_f_upper, Complex.norm_def, Complex.normSq_apply]
      simp [u_val, sq]
    have hh_eq : h ξ = H_val ε := by
      simp only [h, conformalBoundaryThickness, f, longWaveConformalMap, harg_upper, H_val,
        Complex.mul_im, Complex.inv_im, Complex.inv_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.normSq_ofReal]
      field_simp [hε_ne]
      ring
    exact ⟨hnorm_eq, hh_eq, hdh_ξ, hd2h_ξ⟩
  have hH_rem :
      Tendsto (fun ε : ℝ => (H_val ε - (a₁ - (a₃ / 24) * ε ^ 2)) / ε ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h := hTaylor_F_im.const_mul 2
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_ne : ε ≠ 0 := ne_of_gt hε
    simp only [H_val]
    field_simp [hε_ne]
    ring
  have hdH_rem :
      Tendsto (fun ε : ℝ => (dH_val ε - a₂ * ε) / ε ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h := hTaylor_F1_im.const_mul 2
    rw [mul_zero] at h
    refine h.congr (fun ε => ?_)
    simp only [dH_val]
    ring
  have hd2H_rem :
      Tendsto (fun ε : ℝ => (d2H_val ε - a₃ * ε ^ 2) / ε ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h := hTaylor_F2_im.const_mul 2
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_ne : ε ≠ 0 := ne_of_gt hε
    simp only [d2H_val]
    field_simp [hε_ne]
  have hε_zero : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hε2_zero : Tendsto (fun ε : ℝ => ε ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using hε_zero.pow 2
  have hH_lim : Tendsto H_val (nhdsWithin 0 (Ioi 0)) (nhds a₁) := by
    have h1 : Tendsto (fun ε : ℝ =>
        (H_val ε - (a₁ - (a₃ / 24) * ε ^ 2)) / ε ^ 2 * ε ^ 2 + (a₁ - (a₃ / 24) * ε ^ 2))
        (nhdsWithin 0 (Ioi 0)) (nhds (0 * 0 + (a₁ - (a₃ / 24) * 0))) :=
      (hH_rem.mul hε2_zero).add (tendsto_const_nhds.sub (hε2_zero.const_mul (a₃ / 24)))
    simp only [mul_zero, zero_add, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hε)
    rw [div_mul_cancel₀ _ hε2]
    ring
  have hF1_re_lim : Tendsto (fun ε : ℝ => (deriv F (γ ε)).re)
      (nhdsWithin 0 (Ioi 0)) (nhds a₁) := by
    have h1 : Tendsto (fun ε : ℝ =>
        ((deriv F (γ ε)).re - (a₁ - (a₃ / 8) * ε ^ 2)) / ε ^ 2 * ε ^ 2 +
          (a₁ - (a₃ / 8) * ε ^ 2))
        (nhdsWithin 0 (Ioi 0)) (nhds (0 * 0 + (a₁ - (a₃ / 8) * 0))) :=
      (hTaylor_F1_re.mul hε2_zero).add (tendsto_const_nhds.sub (hε2_zero.const_mul (a₃ / 8)))
    simp only [mul_zero, zero_add, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hε)
    rw [div_mul_cancel₀ _ hε2]
    ring
  have hdH_div_ε : Tendsto (fun ε : ℝ => dH_val ε / ε) (nhdsWithin 0 (Ioi 0)) (nhds a₂) := by
    have h1 : Tendsto (fun ε : ℝ => (dH_val ε - a₂ * ε) / ε ^ 2 * ε + a₂)
        (nhdsWithin 0 (Ioi 0)) (nhds (0 * 0 + a₂)) :=
      (hdH_rem.mul hε_zero).add tendsto_const_nhds
    simp only [mul_zero, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_ne : ε ≠ 0 := ne_of_gt hε
    field_simp [hε_ne]
    ring
  have hF1_im_div_ε : Tendsto (fun ε : ℝ => (deriv F (γ ε)).im / ε)
      (nhdsWithin 0 (Ioi 0)) (nhds (a₂ / 2)) := by
    have h := hdH_div_ε.div_const 2
    refine h.congr (fun ε => ?_)
    simp only [dH_val]
    ring
  have hF1_im_lim : Tendsto (fun ε : ℝ => (deriv F (γ ε)).im)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h := hF1_im_div_ε.mul hε_zero
    simp only [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_mul_cancel₀ _ (ne_of_gt hε)
  have hv_rem :
      Tendsto (fun ε : ℝ => (v_val ε - (a₁ + (-(a₃ / 8) + a₂ ^ 2 / (8 * a₁)) * ε ^ 2)) / ε ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have ha₁_ne : a₁ ≠ 0 := ne_of_gt hpos
    have hfrac : Tendsto (fun ε : ℝ => (1 / 8 : ℝ) * (dH_val ε / ε) ^ 2 / H_val ε)
        (nhdsWithin 0 (Ioi 0)) (nhds ((1 / 8 : ℝ) * a₂ ^ 2 / a₁)) :=
      ((hdH_div_ε.pow 2).const_mul (1 / 8 : ℝ)).div hH_lim ha₁_ne
    have hcomb : Tendsto
        (fun ε : ℝ =>
          (H_val ε - (a₁ - (a₃ / 24) * ε ^ 2)) / ε ^ 2 -
            (1 / 12 : ℝ) * ((d2H_val ε - a₃ * ε ^ 2) / ε ^ 2) +
            ((1 / 8 : ℝ) * (dH_val ε / ε) ^ 2 / H_val ε - (1 / 8 : ℝ) * a₂ ^ 2 / a₁))
        (nhdsWithin 0 (Ioi 0))
        (nhds (0 - (1 / 12 : ℝ) * 0 + ((1 / 8 : ℝ) * a₂ ^ 2 / a₁ - (1 / 8 : ℝ) * a₂ ^ 2 / a₁))) :=
      (hH_rem.sub (hd2H_rem.const_mul (1 / 12 : ℝ))).add (hfrac.sub tendsto_const_nhds)
    have hzero :
        (0 : ℝ) - (1 / 12 : ℝ) * 0 +
          ((1 / 8 : ℝ) * a₂ ^ 2 / a₁ - (1 / 8 : ℝ) * a₂ ^ 2 / a₁) = 0 := by
      ring
    rw [hzero] at hcomb
    have hH_pos_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0), 0 < H_val ε :=
      hH_lim.eventually (Ioi_mem_nhds hpos)
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hH_pos_ev] with ε hε hHpos
    have hε_ne : ε ≠ 0 := ne_of_gt hε
    have hH_ne : H_val ε ≠ 0 := ne_of_gt hHpos
    simp only [v_val, expandedBoundaryMetric, metricExpansionFactor]
    field_simp [hε_ne, hH_ne, ha₁_ne]
    ring
  have hv_lim : Tendsto v_val (nhdsWithin 0 (Ioi 0)) (nhds a₁) := by
    have h1 : Tendsto (fun ε : ℝ =>
        (v_val ε - (a₁ + (-(a₃ / 8) + a₂ ^ 2 / (8 * a₁)) * ε ^ 2)) / ε ^ 2 * ε ^ 2 +
          (a₁ + (-(a₃ / 8) + a₂ ^ 2 / (8 * a₁)) * ε ^ 2))
        (nhdsWithin 0 (Ioi 0))
        (nhds (0 * 0 + (a₁ + (-(a₃ / 8) + a₂ ^ 2 / (8 * a₁)) * 0))) :=
      (hv_rem.mul hε2_zero).add
        (tendsto_const_nhds.add (hε2_zero.const_mul (-(a₃ / 8) + a₂ ^ 2 / (8 * a₁))))
    simp only [mul_zero, zero_add, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hε)
    rw [div_mul_cancel₀ _ hε2]
    ring
  have huv_rem :
      Tendsto (fun ε : ℝ => (u_val ε - v_val ε ^ 2) / ε ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have ha₁_ne : a₁ ≠ 0 := ne_of_gt hpos
    let c : ℝ := -(a₃ / 8) + a₂ ^ 2 / (8 * a₁)
    have hu_rem :
        Tendsto
          (fun ε : ℝ => (u_val ε - (a₁ ^ 2 + (-(a₁ * a₃ / 4) + a₂ ^ 2 / 4) * ε ^ 2)) / ε ^ 2)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hre_part : Tendsto
          (fun ε : ℝ =>
            ((deriv F (γ ε)).re - (a₁ - (a₃ / 8) * ε ^ 2)) / ε ^ 2 *
              ((deriv F (γ ε)).re + (a₁ - (a₃ / 8) * ε ^ 2)) +
              (a₃ / 8) ^ 2 * ε ^ 2 +
              (((deriv F (γ ε)).im / ε) ^ 2 - (a₂ / 2) ^ 2))
          (nhdsWithin 0 (Ioi 0))
          (nhds (0 * (a₁ + (a₁ - (a₃ / 8) * 0)) + (a₃ / 8) ^ 2 * 0 +
            ((a₂ / 2) ^ 2 - (a₂ / 2) ^ 2))) :=
        ((hTaylor_F1_re.mul
            (hF1_re_lim.add (tendsto_const_nhds.sub (hε2_zero.const_mul (a₃ / 8))))).add
          (hε2_zero.const_mul ((a₃ / 8) ^ 2))).add
          ((hF1_im_div_ε.pow 2).sub tendsto_const_nhds)
      have hzero :
          (0 : ℝ) * (a₁ + (a₁ - (a₃ / 8) * 0)) + (a₃ / 8) ^ 2 * 0 +
            ((a₂ / 2) ^ 2 - (a₂ / 2) ^ 2) = 0 := by
        ring
      rw [hzero] at hre_part
      refine hre_part.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_ne : ε ≠ 0 := ne_of_gt hε
      simp only [u_val]
      field_simp [hε_ne]
      ring
    have hv2_rem :
        Tendsto
          (fun ε : ℝ => (v_val ε ^ 2 - (a₁ ^ 2 + (-(a₁ * a₃ / 4) + a₂ ^ 2 / 4) * ε ^ 2)) / ε ^ 2)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h1 : Tendsto
          (fun ε : ℝ =>
            (v_val ε - (a₁ + c * ε ^ 2)) / ε ^ 2 * (v_val ε + (a₁ + c * ε ^ 2)) + c ^ 2 * ε ^ 2)
          (nhdsWithin 0 (Ioi 0))
          (nhds (0 * (a₁ + (a₁ + c * 0)) + c ^ 2 * 0)) :=
        (hv_rem.mul (hv_lim.add (tendsto_const_nhds.add (hε2_zero.const_mul c)))).add
          (hε2_zero.const_mul (c ^ 2))
      have hzero : (0 : ℝ) * (a₁ + (a₁ + c * 0)) + c ^ 2 * 0 = 0 := by ring
      rw [hzero] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_ne : ε ≠ 0 := ne_of_gt hε
      simp only [c]
      field_simp [hε_ne, ha₁_ne]
      ring
    have hdiff := hu_rem.sub hv2_rem
    rw [sub_zero] at hdiff
    refine hdiff.congr (fun ε => ?_)
    ring
  have hsqrt_lim : Tendsto (fun ε : ℝ => Real.sqrt (u_val ε))
      (nhdsWithin 0 (Ioi 0)) (nhds a₁) := by
    have hu_lim : Tendsto u_val (nhdsWithin 0 (Ioi 0)) (nhds (a₁ ^ 2)) := by
      have h := (hF1_re_lim.pow 2).add (hF1_im_lim.pow 2)
      simpa [u_val] using h
    have h := (Real.continuous_sqrt.tendsto (a₁ ^ 2)).comp hu_lim
    simpa [Function.comp_def, Real.sqrt_sq (le_of_lt hpos)] using h
  have hdenom_lim : Tendsto (fun ε : ℝ => Real.sqrt (u_val ε) + v_val ε)
      (nhdsWithin 0 (Ioi 0)) (nhds (2 * a₁)) := by
    have h := hsqrt_lim.add hv_lim
    simpa [two_mul] using h
  have hfinal :
      Tendsto (fun ε : ℝ => (u_val ε - v_val ε ^ 2) / ε ^ 2 / (Real.sqrt (u_val ε) + v_val ε))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h := huv_rem.div hdenom_lim (by linarith : (2 * a₁ : ℝ) ≠ 0)
    rw [zero_div] at h
    exact h.congr (fun _ => rfl)
  have hdenom_pos_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0), 0 < Real.sqrt (u_val ε) + v_val ε :=
    hdenom_lim.eventually (Ioi_mem_nhds (by linarith))
  refine hfinal.congr' ?_
  filter_upwards [hIdent, hdenom_pos_ev] with ε ⟨hnorm, hh, hdh, hd2h⟩ hden
  have hden_ne : Real.sqrt (u_val ε) + v_val ε ≠ 0 := ne_of_gt hden
  have hu_nonneg : 0 ≤ u_val ε := add_nonneg (sq_nonneg _) (sq_nonneg _)
  change ((u_val ε - v_val ε ^ 2) / ε ^ 2) / (Real.sqrt (u_val ε) + v_val ε) =
    (boundaryMetricUpper (longWaveConformalMap F x₀ ξ ε) ξ -
      expandedBoundaryMetric (conformalBoundaryThickness (longWaveConformalMap F x₀ ξ ε) ξ)
        (deriv (conformalBoundaryThickness (longWaveConformalMap F x₀ ξ ε)) ξ)
        (deriv (deriv (conformalBoundaryThickness (longWaveConformalMap F x₀ ξ ε))) ξ)) / ε ^ 2
  rw [hnorm, hh, hdh, hd2h]
  change ((u_val ε - v_val ε ^ 2) / ε ^ 2) / (Real.sqrt (u_val ε) + v_val ε) =
    (Real.sqrt (u_val ε) - v_val ε) / ε ^ 2
  have hdiff_sq : (Real.sqrt (u_val ε) - v_val ε) * (Real.sqrt (u_val ε) + v_val ε) =
      u_val ε - v_val ε ^ 2 := by
    calc (Real.sqrt (u_val ε) - v_val ε) * (Real.sqrt (u_val ε) + v_val ε)
        = Real.sqrt (u_val ε) ^ 2 - v_val ε ^ 2 := by ring
      _ = u_val ε - v_val ε ^ 2 := by rw [Real.sq_sqrt hu_nonneg]
  rw [div_right_comm, ← hdiff_sq, mul_div_cancel_right₀ _ hden_ne]

/-- Concrete non-vacuity instantiation of Equation (7) on the curved holomorphic map
$F(z) = z + z^2 + z^3$ at $x_0 = 0$, where $F'(0) = 1 > 0$, $F''(0) = 2 \ne 0$, and
$F'''(0) = 6 \ne 0$ (so both the $-\frac{1}{12} h''/h$ and $+\frac{1}{8}(h'/h)^2$ corrections
are simultaneously nontrivial). -/
theorem midplaneTaylor_metricExpansion_cubic (ξ : ℝ) :
    Tendsto
      (fun ε : ℝ =>
        let f := longWaveConformalMap (fun z : ℂ => z + z ^ 2 + z ^ 3) 0 ξ ε
        let h := conformalBoundaryThickness f
        (boundaryMetricUpper f ξ -
          expandedBoundaryMetric (h ξ) (deriv h ξ) (deriv (deriv h) ξ)) / ε ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  refine midplaneTaylor_metricExpansion ?_ ?_ ?_
  · have hid : AnalyticAt ℂ (fun z : ℂ => z) ((0 : ℝ) : ℂ) := analyticAt_id
    exact (hid.add (hid.pow 2)).add (hid.pow 3)
  · exact Filter.Eventually.of_forall (fun x => by
      have h : (x : ℂ) + (x : ℂ) ^ 2 + (x : ℂ) ^ 3 = ((x + x ^ 2 + x ^ 3 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [h, Complex.ofReal_im])
  · have hd : HasDerivAt (fun z : ℂ => z + z ^ 2 + z ^ 3) 1 0 := by
      have h1 : HasDerivAt (fun z : ℂ => z) (1 : ℂ) 0 := hasDerivAt_id (0 : ℂ)
      have h2 : HasDerivAt (fun z : ℂ => z ^ 2) (0 : ℂ) 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℂ)
      have h3 : HasDerivAt (fun z : ℂ => z ^ 3) (0 : ℂ) 0 := by
        simpa using hasDerivAt_pow 3 (0 : ℂ)
      simpa using (h1.fun_add h2).fun_add h3
    simp only [Complex.ofReal_zero]
    rw [hd.deriv]
    norm_num

end Papers.arxiv_2609_03913

end
