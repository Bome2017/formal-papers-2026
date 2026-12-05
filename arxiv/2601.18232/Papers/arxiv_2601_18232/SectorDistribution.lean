module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Zhou, Pascal O. Vontobel,
   "Complex-Valued-Matrix Permanents: SPA-based Approximations and Double-Cover Analysis",
   arXiv:2601.18232 (v1), https://arxiv.org/abs/2601.18232. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Sector Distributions and Complex Moments for arXiv:2601.18232

This module formalizes the one-parameter family of complex sector distributions
$\mathcal{D}_\alpha$ ($\alpha \in [0, \pi]$) supported on the unbounded sector
$S_\alpha = \{ r e^{\iota \phi} \mid r \ge 0,\ \phi \in [-\alpha, \alpha] \}$, proves that
each $\mathcal{D}_\alpha$ is a probability measure supported on $S_\alpha$, establishes the
exact complex moment formulas for $\mu_{1,0}, \mu_{1,1}, \mu_{2,0}, \mu_{2,1}, \mu_{2,2}$
(Appendix A), and provides the standard complex Gaussian ($\alpha = \pi$) and complex
Rademacher specialization witnesses for the zero-mean random matrix theorems.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_18232.sectorSet`: unbounded sector $S_\alpha \subseteq \mathbb{C}$.
* `Papers.arxiv_2601_18232.sectorDistribution`: probability distribution $\mathcal{D}_\alpha$.
* `Papers.arxiv_2601_18232.sectorDistribution_eq_polarDensity`: polar-density representation
  with $p_\alpha(r, \phi) = r e^{-r^2} / \alpha$ for $\alpha > 0$.
* `Papers.arxiv_2601_18232.sectorDistribution_isProbabilityMeasure`:
  $\mathcal{D}_\alpha$ is a probability measure for $\alpha \in [0, \pi]$.
* `Papers.arxiv_2601_18232.complexMoment`: complex moment
  $\mu_{p,q} = \mathbb{E}[\theta^p \overline{\theta}^q]$.
* `Papers.arxiv_2601_18232.sectorDistribution_moment_1_0`,
  `sectorDistribution_moment_1_1`, `sectorDistribution_moment_2_0`,
  `sectorDistribution_moment_2_1`, `sectorDistribution_moment_2_2`: exact Appendix A moments.
* `Papers.arxiv_2601_18232.rademacherComplex`: symmetric $\pm 1$ distribution on $\mathbb{C}$
  witnessing the constant-argument case $|\mu_{2,0}| = \mu_{1,1} > 0$.
-/

namespace Papers.arxiv_2601_18232

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

/-! ### Unbounded Sector and Polar Coordinate Measures -/

/-- Unbounded sector $S_\alpha = \{ r e^{\iota \phi} \mid r \ge 0, \phi \in [-\alpha, \alpha] \}$
in the complex plane. -/
def sectorSet (α : ℝ) : Set ℂ :=
  {z | ∃ r ≥ (0 : ℝ), ∃ φ ∈ Set.Icc (-α) α, z = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)}

lemma sectorSet_def (α : ℝ) :
    sectorSet α =
      {z | ∃ r ≥ (0 : ℝ), ∃ φ ∈ Set.Icc (-α) α,
        z = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)} := by rfl

@[simp]
lemma mem_sectorSet_iff {α : ℝ} {z : ℂ} :
    z ∈ sectorSet α ↔
      ∃ r ≥ (0 : ℝ), ∃ φ ∈ Set.Icc (-α) α,
        z = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by rfl

/-- Polar coordinate map $(r, \phi) \mapsto r e^{\iota \phi}$ from $\mathbb{R} \times \mathbb{R}$
to $\mathbb{C}$. -/
noncomputable def polarMap (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)

lemma polarMap_def :
    polarMap = fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by rfl

@[simp]
lemma polarMap_apply (r φ : ℝ) :
    polarMap (r, φ) = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by rfl

private lemma continuous_polarMap : Continuous polarMap := by
  unfold polarMap
  fun_prop

private lemma measurable_polarMap : Measurable polarMap :=
  continuous_polarMap.measurable

lemma isClosed_sectorSet (α : ℝ) : IsClosed (sectorSet α) := by
  refine IsSeqClosed.isClosed fun u z hu hlim => ?_
  have hex : ∀ n, ∃ r ≥ (0 : ℝ), ∃ φ ∈ Set.Icc (-α) α,
      u n = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := fun n => hu n
  choose r hr φ hφ hu_eq using hex
  have hnorm_eq : ∀ n, ‖u n‖ = r n := by
    intro n
    rw [hu_eq n, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr n),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  obtain ⟨φ₀, hφ₀, k, hk_mono, hk_lim⟩ := isCompact_Icc.tendsto_subseq hφ
  have hr_lim : Tendsto (fun n => r (k n)) atTop (𝓝 ‖z‖) := by
    have h1 : Tendsto (fun n => ‖u (k n)‖) atTop (𝓝 ‖z‖) :=
      (continuous_norm.tendsto z).comp (hlim.comp hk_mono.tendsto_atTop)
    simpa only [hnorm_eq] using h1
  have hp_lim : Tendsto (fun n => polarMap (r (k n), φ (k n))) atTop (𝓝 (polarMap (‖z‖, φ₀))) :=
    (continuous_polarMap.tendsto (‖z‖, φ₀)).comp (hr_lim.prodMk_nhds hk_lim)
  have hu_k_lim : Tendsto (fun n => u (k n)) atTop (𝓝 z) :=
    hlim.comp hk_mono.tendsto_atTop
  have hfun_eq : (fun n => polarMap (r (k n), φ (k n))) = fun n => u (k n) := by
    funext n
    exact (hu_eq (k n)).symm
  rw [hfun_eq] at hp_lim
  exact ⟨‖z‖, norm_nonneg z, φ₀, hφ₀, tendsto_nhds_unique hu_k_lim hp_lim⟩

lemma measurableSet_sectorSet (α : ℝ) : MeasurableSet (sectorSet α) :=
  (isClosed_sectorSet α).measurableSet

/-- Rayleigh density $2 r e^{-r^2}$ on $\mathbb{R}$. -/
noncomputable def rayleighDensity (r : ℝ) : ℝ :=
  2 * r * Real.exp (-(r ^ 2))

lemma rayleighDensity_def :
    rayleighDensity = fun r : ℝ => 2 * r * Real.exp (-(r ^ 2)) := by rfl

@[simp]
lemma rayleighDensity_apply (r : ℝ) :
    rayleighDensity r = 2 * r * Real.exp (-(r ^ 2)) := by rfl

/-- Rayleigh probability measure on $\mathbb{R}$ supported on $(0, \infty)$ with density
$2 r e^{-r^2}$ (scale $1 / \sqrt{2}$). -/
noncomputable def rayleighMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun r => ENNReal.ofReal (rayleighDensity r))

lemma rayleighMeasure_def :
    rayleighMeasure =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun r => ENNReal.ofReal (rayleighDensity r)) := by rfl

/-- Uniform angular measure on $[-\alpha, \alpha]$ with density $(2\alpha)^{-1}$. -/
noncomputable def uniformAngleMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc (-α) α)).withDensity (fun _ => ENNReal.ofReal ((2 * α)⁻¹))

lemma uniformAngleMeasure_def (α : ℝ) :
    uniformAngleMeasure α =
      (volume.restrict (Set.Icc (-α) α)).withDensity (fun _ => ENNReal.ofReal ((2 * α)⁻¹)) := by
  rfl

/-- Polar joint density $p_\alpha(r, \phi) = r e^{-r^2} / \alpha$ for $\alpha > 0$. -/
noncomputable def sectorPolarDensity (α : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * Real.exp (-(p.1 ^ 2)) / α

lemma sectorPolarDensity_def (α : ℝ) :
    sectorPolarDensity α = fun p : ℝ × ℝ => p.1 * Real.exp (-(p.1 ^ 2)) / α := by rfl

@[simp]
lemma sectorPolarDensity_apply (α r φ : ℝ) :
    sectorPolarDensity α (r, φ) = r * Real.exp (-(r ^ 2)) / α := by rfl

/-- Complex sector distribution $\mathcal{D}_\alpha$ on $\mathbb{C}$ for $\alpha \in [0, \pi]$.
For $\alpha = 0$ it is the pushforward of the Rayleigh distribution along $r \mapsto r \in
\mathbb{C}$; for $\alpha \ne 0$ it is the pushforward of the product of the Rayleigh radial
distribution and the uniform distribution on $[-\alpha, \alpha]$ along $(r, \phi) \mapsto
r e^{\iota \phi}$. -/
noncomputable def sectorDistribution (α : ℝ) : Measure ℂ :=
  if α = 0 then
    rayleighMeasure.map (fun r : ℝ => (r : ℂ))
  else
    (rayleighMeasure.prod (uniformAngleMeasure α)).map polarMap

lemma sectorDistribution_zero :
    sectorDistribution 0 = rayleighMeasure.map (fun r : ℝ => (r : ℂ)) := by
  simp [sectorDistribution]

lemma sectorDistribution_of_ne_zero {α : ℝ} (hα : α ≠ 0) :
    sectorDistribution α = (rayleighMeasure.prod (uniformAngleMeasure α)).map polarMap := by
  simp [sectorDistribution, hα]

/-! ### Elementary Radial Integrability and Antiderivative Integrals -/

private lemma measurable_rayleighDensity_ennreal :
    Measurable (fun r : ℝ => ENNReal.ofReal (rayleighDensity r)) := by
  unfold rayleighDensity
  fun_prop

private lemma integrableOn_pow_mul_exp_neg_sq (k : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-(r ^ 2))) (Set.Ioi (0 : ℝ)) volume := by
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hint : Integrable (fun r : ℝ => r ^ (k : ℝ) * Real.exp (-1 * r ^ 2)) volume :=
    integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos hk
  refine (hint.integrableOn (s := Set.Ioi (0 : ℝ))).congr_fun ?_ measurableSet_Ioi
  intro r hr
  simp only [Set.mem_Ioi] at hr
  dsimp only
  rw [Real.rpow_natCast, neg_one_mul]

private lemma integrableOn_two_mul_pow_mul_exp_neg_sq (k : ℕ) :
    IntegrableOn (fun r : ℝ => 2 * r ^ k * Real.exp (-(r ^ 2))) (Set.Ioi (0 : ℝ)) volume := by
  have h := (integrableOn_pow_mul_exp_neg_sq k).const_mul (2 : ℝ)
  refine h.congr (ae_of_all _ fun r => ?_)
  ring

private lemma tendsto_pow_mul_exp_neg_sq_atTop (k : ℕ) :
    Tendsto (fun r : ℝ => r ^ k * Real.exp (-(r ^ 2))) atTop (𝓝 0) := by
  have hsq : Tendsto (fun r : ℝ => r ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hexp : Tendsto (fun y : ℝ => y ^ k * Real.exp (-y)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hcomp : Tendsto (fun r : ℝ => (r ^ 2) ^ k * Real.exp (-(r ^ 2))) atTop (𝓝 0) :=
    hexp.comp hsq
  refine squeeze_zero_norm' (a := fun r : ℝ => (r ^ 2) ^ k * Real.exp (-(r ^ 2))) ?_ hcomp
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : 0 ≤ r := by linarith
  have hpow : r ^ k ≤ (r ^ 2) ^ k := by
    gcongr
    nlinarith
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr

private lemma hasDerivAt_exp_neg_sq (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2))) (Real.exp (-(r ^ 2)) * -(2 * r)) r := by
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2)) (-(2 * r)) r := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact hp.neg
  exact h1.exp

private lemma integral_rayleigh_zero :
    ∫ r in Set.Ioi (0 : ℝ), 2 * r * Real.exp (-(r ^ 2)) = 1 := by
  let F : ℝ → ℝ := fun r => -Real.exp (-(r ^ 2))
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (2 * r * Real.exp (-(r ^ 2))) r := by
    intro r _
    convert (hasDerivAt_exp_neg_sq r).neg using 1
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_sq_atTop 0).neg
    simpa [F] using h
  have hint : IntegrableOn (fun r : ℝ => 2 * r * Real.exp (-(r ^ 2))) (Set.Ioi (0 : ℝ)) := by
    simpa [pow_one] using integrableOn_two_mul_pow_mul_exp_neg_sq 1
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simpa [F] using h

private lemma integral_rayleigh_succ (n : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), 2 * r ^ (n + 2) * Real.exp (-(r ^ 2)) =
      ((n + 1 : ℝ) / 2) *
        ∫ r in Set.Ioi (0 : ℝ), 2 * r ^ n * Real.exp (-(r ^ 2)) := by
  let F : ℝ → ℝ := fun r => -(r ^ (n + 1)) * Real.exp (-(r ^ 2))
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivAt F
        ((2 * r ^ (n + 2) - (n + 1 : ℝ) * r ^ n) * Real.exp (-(r ^ 2))) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ (n + 1))) (-((n + 1 : ℝ) * r ^ n)) r := by
      have hp : HasDerivAt (fun x : ℝ => x ^ (n + 1)) ((n + 1 : ℝ) * r ^ n) r := by
        simpa using hasDerivAt_pow (n + 1) r
      exact hp.neg
    convert h1.mul (hasDerivAt_exp_neg_sq r) using 1
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_sq_atTop (n + 1)).neg
    simpa [F] using h
  have hint_hi := integrableOn_two_mul_pow_mul_exp_neg_sq (n + 2)
  have hint_lo :
      IntegrableOn (fun r : ℝ => (n + 1 : ℝ) * r ^ n * Real.exp (-(r ^ 2)))
        (Set.Ioi (0 : ℝ)) := by
    refine ((integrableOn_pow_mul_exp_neg_sq n).const_mul (n + 1 : ℝ)).congr
      (ae_of_all _ fun r => ?_)
    ring
  have hint_diff :
      IntegrableOn
        (fun r : ℝ => (2 * r ^ (n + 2) - (n + 1 : ℝ) * r ^ n) * Real.exp (-(r ^ 2)))
        (Set.Ioi (0 : ℝ)) := by
    refine (hint_hi.sub hint_lo).congr (ae_of_all _ fun r => ?_)
    simp only [Pi.sub_apply]
    ring
  have h0 := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_diff hlim
  have hsub :
      (∫ r in Set.Ioi (0 : ℝ), (2 * r ^ (n + 2) - (n + 1 : ℝ) * r ^ n) * Real.exp (-(r ^ 2))) =
        (∫ r in Set.Ioi (0 : ℝ), 2 * r ^ (n + 2) * Real.exp (-(r ^ 2))) -
          ((n + 1 : ℝ) / 2) * ∫ r in Set.Ioi (0 : ℝ), 2 * r ^ n * Real.exp (-(r ^ 2)) := by
    have hlo_eq :
        (∫ r in Set.Ioi (0 : ℝ), (n + 1 : ℝ) * r ^ n * Real.exp (-(r ^ 2))) =
          ((n + 1 : ℝ) / 2) * ∫ r in Set.Ioi (0 : ℝ), 2 * r ^ n * Real.exp (-(r ^ 2)) := by
      rw [← integral_const_mul]
      congr 1; ext r; ring
    rw [← hlo_eq, ← integral_sub hint_hi hint_lo]
    congr 1; ext r; ring
  simp only [F, zero_pow (Nat.succ_ne_zero n), neg_zero, zero_mul, sub_zero] at h0
  linarith

private lemma integral_rayleigh_one :
    ∫ r in Set.Ioi (0 : ℝ), 2 * r ^ 2 * Real.exp (-(r ^ 2)) = Real.sqrt Real.pi / 2 := by
  have h := integral_rayleigh_succ 0
  have hgauss : ∫ r in Set.Ioi (0 : ℝ), 2 * r ^ 0 * Real.exp (-(r ^ 2)) = Real.sqrt Real.pi := by
    have hg : ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 2)) = Real.sqrt Real.pi / 2 := by
      simpa using integral_gaussian_Ioi (1 : ℝ)
    have h2 : (∫ r in Set.Ioi (0 : ℝ), 2 * r ^ 0 * Real.exp (-(r ^ 2))) =
        2 * ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 2)) := by
      rw [← integral_const_mul]; congr 1; ext r; ring
    linarith
  linarith

private lemma integral_rayleigh_two :
    ∫ r in Set.Ioi (0 : ℝ), 2 * r ^ 3 * Real.exp (-(r ^ 2)) = 1 := by
  have h := integral_rayleigh_succ 1
  have h0 : ∫ r in Set.Ioi (0 : ℝ), 2 * r ^ 1 * Real.exp (-(r ^ 2)) = 1 := by
    simpa [pow_one] using integral_rayleigh_zero
  linarith

private lemma integral_rayleigh_three :
    ∫ r in Set.Ioi (0 : ℝ), 2 * r ^ 4 * Real.exp (-(r ^ 2)) = 3 * Real.sqrt Real.pi / 4 := by
  have h := integral_rayleigh_succ 2
  have h1 := integral_rayleigh_one
  linarith

private lemma integral_rayleigh_four :
    ∫ r in Set.Ioi (0 : ℝ), 2 * r ^ 5 * Real.exp (-(r ^ 2)) = 2 := by
  have h := integral_rayleigh_succ 3
  have h2 := integral_rayleigh_two
  linarith

/-! ### Probability Measure and Polar-Density Equivalence -/

lemma rayleighMeasure_isProbabilityMeasure : IsProbabilityMeasure rayleighMeasure := by
  refine ⟨?_⟩
  rw [rayleighMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] rayleighDensity := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    simp only [Set.mem_Ioi] at hr
    unfold rayleighDensity
    positivity
  have hint : Integrable rayleighDensity (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine (integrableOn_two_mul_pow_mul_exp_neg_sq 1).congr (ae_of_all _ fun r => ?_)
    simp [rayleighDensity]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  simp only [rayleighDensity_def, integral_rayleigh_zero, ENNReal.ofReal_one]

lemma uniformAngleMeasure_isProbabilityMeasure {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (uniformAngleMeasure α) := by
  refine ⟨?_⟩
  rw [uniformAngleMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
  have hpos : 0 < 2 * α := by linarith
  have hsub : α - -α = 2 * α := by ring
  rw [hsub, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (ne_of_gt hpos),
    ENNReal.ofReal_one]

/-- For $\alpha > 0$, $\mathcal{D}_\alpha$ equals the pushforward along $(r, \phi) \mapsto
r e^{\iota \phi}$ of the measure on $(0, \infty) \times [-\alpha, \alpha]$ with joint polar
density $p_\alpha(r, \phi) = r e^{-r^2} / \alpha$. -/
theorem sectorDistribution_eq_polarDensity {α : ℝ} (hα : 0 < α) :
    sectorDistribution α =
      (((volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (-α) α)).withDensity
        (fun p => ENNReal.ofReal (sectorPolarDensity α p))).map polarMap := by
  rw [sectorDistribution_of_ne_zero (ne_of_gt hα), rayleighMeasure_def, uniformAngleMeasure_def]
  rw [prod_withDensity measurable_rayleighDensity_ennreal measurable_const, Measure.prod_restrict]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Icc)] with p hp
  have hr : 0 < p.1 := hp.1
  have h1 : 0 ≤ rayleighDensity p.1 := by
    unfold rayleighDensity
    positivity
  rw [← ENNReal.ofReal_mul h1]
  congr 1
  rw [rayleighDensity_apply, sectorPolarDensity_apply]
  field_simp

/-- The sector distribution $\mathcal{D}_\alpha$ is a probability measure on $\mathbb{C}$ for
every $\alpha \in [0, \pi]$. -/
theorem sectorDistribution_isProbabilityMeasure {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) Real.pi) :
    IsProbabilityMeasure (sectorDistribution α) := by
  have : IsProbabilityMeasure rayleighMeasure := rayleighMeasure_isProbabilityMeasure
  by_cases h0 : α = 0
  · subst h0
    rw [sectorDistribution_zero]
    exact (Measure.isProbabilityMeasure_map_iff
      Complex.continuous_ofReal.measurable.aemeasurable).mpr this
  · have hpos : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm h0)
    have : IsProbabilityMeasure (uniformAngleMeasure α) :=
      uniformAngleMeasure_isProbabilityMeasure hpos
    rw [sectorDistribution_of_ne_zero h0]
    exact (Measure.isProbabilityMeasure_map_iff measurable_polarMap.aemeasurable).mpr inferInstance

/-- The sector distribution $\mathcal{D}_\alpha$ is supported on the sector $S_\alpha$. -/
theorem sectorDistribution_compl_sectorSet_eq_zero {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) Real.pi) :
    sectorDistribution α (sectorSet α)ᶜ = 0 := by
  have hms : MeasurableSet (sectorSet α)ᶜ := (measurableSet_sectorSet α).compl
  by_cases h0 : α = 0
  · subst h0
    have hpre : MeasurableSet (Complex.ofReal ⁻¹' (sectorSet 0)ᶜ) :=
      Complex.continuous_ofReal.measurable hms
    have hempty : (Complex.ofReal ⁻¹' (sectorSet 0)ᶜ) ∩ Set.Ioi (0 : ℝ) = ∅ := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_Ioi,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hnot hr
      exact hnot ⟨r, le_of_lt hr, 0, by simp, by simp⟩
    rw [sectorDistribution_zero, Measure.map_apply Complex.continuous_ofReal.measurable hms,
      rayleighMeasure_def, withDensity_apply _ hpre, Measure.restrict_restrict hpre, hempty]
    simp
  · have hpos : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm h0)
    have hpre : MeasurableSet (polarMap ⁻¹' (sectorSet α)ᶜ) := measurable_polarMap hms
    have hempty :
        (polarMap ⁻¹' (sectorSet α)ᶜ) ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (-α) α) = ∅ := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_prod,
        Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_and]
      intro hnot hp1 hp2
      exact hnot ⟨p.1, le_of_lt hp1, p.2, hp2, rfl⟩
    rw [sectorDistribution_eq_polarDensity hpos, Measure.map_apply measurable_polarMap hms,
      withDensity_apply _ hpre, Measure.restrict_restrict hpre, hempty]
    simp

/-! ### Complex Moments and Factorization for $\mathcal{D}_\alpha$ -/

/-- Complex moment $\mu_{p,q}(\mu) = \mathbb{E}_{\theta \sim \mu}[\theta^p \overline{\theta}^q]$
for $p, q \in \mathbb{N}$. -/
noncomputable def complexMoment (μ : Measure ℂ) (p q : ℕ) : ℂ :=
  ∫ θ, θ ^ p * (star θ) ^ q ∂μ

lemma complexMoment_def (μ : Measure ℂ) (p q : ℕ) :
    complexMoment μ p q = ∫ θ, θ ^ p * (star θ) ^ q ∂μ := by rfl

private lemma polarMap_pow_mul_star_pow (r φ : ℝ) (p q : ℕ) :
    (polarMap (r, φ)) ^ p * (star (polarMap (r, φ))) ^ q =
      ((r : ℂ) ^ (p + q)) *
        Complex.exp (((((p : ℤ) - (q : ℤ) : ℤ) : ℂ) * Complex.I) * (φ : ℂ)) := by
  have hstar : star (polarMap (r, φ)) = (r : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I)) := by
    rw [polarMap_apply, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  rw [hstar, polarMap_apply, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  calc ((r : ℂ) ^ p * Complex.exp ((p : ℂ) * ((φ : ℂ) * Complex.I))) *
        ((r : ℂ) ^ q * Complex.exp ((q : ℂ) * -((φ : ℂ) * Complex.I)))
      = ((r : ℂ) ^ p * (r : ℂ) ^ q) *
        (Complex.exp ((p : ℂ) * ((φ : ℂ) * Complex.I)) *
          Complex.exp ((q : ℂ) * -((φ : ℂ) * Complex.I))) := by ring
    _ = ((r : ℂ) ^ (p + q)) *
        Complex.exp (((((p : ℤ) - (q : ℤ) : ℤ) : ℂ) * Complex.I) * (φ : ℂ)) := by
      rw [← pow_add, ← Complex.exp_add]
      congr 2
      push_cast
      ring

private lemma integrable_pow_rayleigh (k : ℕ) :
    Integrable (fun r : ℝ => (r : ℂ) ^ k) rayleighMeasure := by
  have hreal_ray : Integrable (fun r : ℝ => r ^ k) rayleighMeasure := by
    rw [rayleighMeasure_def, integrable_withDensity_iff measurable_rayleighDensity_ennreal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (integrableOn_two_mul_pow_mul_exp_neg_sq (k + 1)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    simp only [Set.mem_Ioi] at hr
    have hnonneg : 0 ≤ rayleighDensity r := by
      unfold rayleighDensity; positivity
    rw [ENNReal.toReal_ofReal hnonneg, rayleighDensity_apply]
    ring
  have hc : Integrable (fun r : ℝ => Complex.ofRealCLM (r ^ k)) rayleighMeasure :=
    Complex.ofRealCLM.integrable_comp hreal_ray
  refine hc.congr (ae_of_all _ fun r => ?_)
  simp

private lemma integrable_exp_uniformAngle {α : ℝ} (hα : 0 < α) (m : ℤ) :
    Integrable (fun φ : ℝ => Complex.exp (((m : ℂ) * Complex.I) * (φ : ℂ)))
      (uniformAngleMeasure α) := by
  have : IsProbabilityMeasure (uniformAngleMeasure α) :=
    uniformAngleMeasure_isProbabilityMeasure hα
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
  filter_upwards with φ
  have harg : ((m : ℂ) * Complex.I) * (φ : ℂ) = (((m : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- All complex moments $\theta \mapsto \theta^p \overline{\theta}^q$ are integrable with respect
to $\mathcal{D}_\alpha$ for $\alpha \in [0, \pi]$. -/
theorem sectorDistribution_integrable_pow_mul_conj {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) Real.pi)
    (p q : ℕ) :
    Integrable (fun θ : ℂ => θ ^ p * (star θ) ^ q) (sectorDistribution α) := by
  have hmeas : AEStronglyMeasurable (fun θ : ℂ => θ ^ p * (star θ) ^ q) (sectorDistribution α) :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  by_cases h0 : α = 0
  · subst h0
    rw [sectorDistribution_zero] at hmeas ⊢
    rw [integrable_map_measure hmeas Complex.continuous_ofReal.measurable.aemeasurable]
    refine (integrable_pow_rayleigh (p + q)).congr (ae_of_all _ fun r => ?_)
    simp [Complex.conj_ofReal, pow_add]
  · have hpos : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm h0)
    rw [sectorDistribution_of_ne_zero h0] at hmeas ⊢
    rw [integrable_map_measure hmeas measurable_polarMap.aemeasurable]
    have hprod :
        Integrable (fun z : ℝ × ℝ =>
          ((z.1 : ℂ) ^ (p + q)) *
            Complex.exp (((((p : ℤ) - (q : ℤ) : ℤ) : ℂ) * Complex.I) * (z.2 : ℂ)))
          (rayleighMeasure.prod (uniformAngleMeasure α)) :=
      (integrable_pow_rayleigh (p + q)).mul_prod
        (integrable_exp_uniformAngle hpos ((p : ℤ) - (q : ℤ)))
    refine hprod.congr (ae_of_all _ fun z => ?_)
    exact (polarMap_pow_mul_star_pow z.1 z.2 p q).symm

private lemma integral_pow_rayleigh (k : ℕ) :
    ∫ r, (r : ℂ) ^ k ∂rayleighMeasure =
      ((∫ r in Set.Ioi (0 : ℝ), 2 * r ^ (k + 1) * Real.exp (-(r ^ 2)) : ℝ) : ℂ) := by
  rw [rayleighMeasure_def, integral_withDensity_eq_integral_toReal_smul
    measurable_rayleighDensity_ennreal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hclm := Complex.ofRealCLM.integral_comp_comm
    (integrableOn_two_mul_pow_mul_exp_neg_sq (k + 1))
  change _ = Complex.ofRealCLM _
  rw [← hclm]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  simp only [Set.mem_Ioi] at hr
  have hnonneg : 0 ≤ rayleighDensity r := by
    unfold rayleighDensity; positivity
  rw [ENNReal.toReal_ofReal hnonneg, Complex.real_smul, rayleighDensity_apply,
    Complex.ofRealCLM_apply]
  push_cast
  ring

private lemma integral_exp_uniformAngle_zero {α : ℝ} (hα : 0 < α) :
    ∫ φ, Complex.exp (((0 : ℤ) : ℂ) * Complex.I * (φ : ℂ)) ∂uniformAngleMeasure α = 1 := by
  have : IsProbabilityMeasure (uniformAngleMeasure α) :=
    uniformAngleMeasure_isProbabilityMeasure hα
  simp

private lemma integral_exp_uniformAngle_ne_zero {α : ℝ} (hα : 0 < α) {m : ℤ} (hm : m ≠ 0) :
    ∫ φ, Complex.exp (((m : ℂ) * Complex.I) * (φ : ℂ)) ∂uniformAngleMeasure α =
      ((Real.sin ((m : ℝ) * α) / ((m : ℝ) * α) : ℝ) : ℂ) := by
  rw [uniformAngleMeasure_def, integral_withDensity_eq_integral_toReal_smul
    measurable_const (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hinv_nonneg : 0 ≤ (2 * α)⁻¹ := by positivity
  simp only [ENNReal.toReal_ofReal hinv_nonneg, Complex.real_smul]
  have hle : -α ≤ α := by linarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_const_mul]
  have hc : (m : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc]
  have hsin : Complex.exp (((m : ℂ) * Complex.I) * (α : ℂ)) -
      Complex.exp (((m : ℂ) * Complex.I) * ((-α : ℝ) : ℂ)) =
      2 * Complex.I * Complex.sin (((m : ℝ) * α : ℝ) : ℂ) := by
    rw [Complex.sin]
    have h1 : (((m : ℝ) * α : ℝ) : ℂ) * Complex.I = ((m : ℂ) * Complex.I) * (α : ℂ) := by
      push_cast; ring
    have h2 : -(((m : ℝ) * α : ℝ) : ℂ) * Complex.I =
        ((m : ℂ) * Complex.I) * ((-α : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, h2]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsin, ← Complex.ofReal_sin]
  have hmR : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hα)
  push_cast
  field_simp [hmR, hαC, Complex.I_ne_zero]

private lemma complexMoment_sectorDistribution_zero (p q : ℕ) :
    complexMoment (sectorDistribution 0) p q =
      ((∫ r in Set.Ioi (0 : ℝ), 2 * r ^ (p + q + 1) * Real.exp (-(r ^ 2)) : ℝ) : ℂ) := by
  rw [complexMoment_def, sectorDistribution_zero,
    integral_map Complex.continuous_ofReal.measurable.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  have hcongr : (fun r : ℝ => (r : ℂ) ^ p * (star (r : ℂ)) ^ q) =
      fun r : ℝ => (r : ℂ) ^ (p + q) := by
    funext r
    simp [Complex.conj_ofReal, pow_add]
  rw [hcongr, integral_pow_rayleigh]

private lemma complexMoment_sectorDistribution_pos {α : ℝ} (hα : 0 < α) (p q : ℕ) :
    complexMoment (sectorDistribution α) p q =
      ((∫ r in Set.Ioi (0 : ℝ), 2 * r ^ (p + q + 1) * Real.exp (-(r ^ 2)) : ℝ) : ℂ) *
        ∫ φ, Complex.exp (((((p : ℤ) - (q : ℤ) : ℤ) : ℂ) * Complex.I) * (φ : ℂ))
          ∂uniformAngleMeasure α := by
  have : IsProbabilityMeasure rayleighMeasure := rayleighMeasure_isProbabilityMeasure
  have : IsProbabilityMeasure (uniformAngleMeasure α) :=
    uniformAngleMeasure_isProbabilityMeasure hα
  rw [complexMoment_def, sectorDistribution_of_ne_zero (ne_of_gt hα),
    integral_map measurable_polarMap.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  have hcongr :
      (fun z : ℝ × ℝ => polarMap z ^ p * (star (polarMap z)) ^ q) =
        fun z : ℝ × ℝ =>
          ((z.1 : ℂ) ^ (p + q)) *
            Complex.exp (((((p : ℤ) - (q : ℤ) : ℤ) : ℂ) * Complex.I) * (z.2 : ℂ)) := by
    funext z
    exact polarMap_pow_mul_star_pow z.1 z.2 p q
  rw [hcongr, integral_prod_mul (f := fun r : ℝ => (r : ℂ) ^ (p + q))
    (g := fun φ : ℝ => Complex.exp (((((p : ℤ) - (q : ℤ) : ℤ) : ℂ) * Complex.I) * (φ : ℂ))),
    integral_pow_rayleigh]

private lemma complexMoment_sectorDistribution_pos_of_eq {α : ℝ} (hα : 0 < α) (p : ℕ) :
    complexMoment (sectorDistribution α) p p =
      ((∫ r in Set.Ioi (0 : ℝ), 2 * r ^ (p + p + 1) * Real.exp (-(r ^ 2)) : ℝ) : ℂ) := by
  rw [complexMoment_sectorDistribution_pos hα p p, sub_self,
    integral_exp_uniformAngle_zero hα, mul_one]

private lemma complexMoment_sectorDistribution_pos_of_ne {α : ℝ} (hα : 0 < α) {p q : ℕ}
    (hne : (p : ℤ) - (q : ℤ) ≠ 0) :
    complexMoment (sectorDistribution α) p q =
      ((∫ r in Set.Ioi (0 : ℝ), 2 * r ^ (p + q + 1) * Real.exp (-(r ^ 2)) : ℝ) : ℂ) *
        ((Real.sin ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * α) /
          ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * α) : ℝ) : ℂ) := by
  rw [complexMoment_sectorDistribution_pos hα p q,
    integral_exp_uniformAngle_ne_zero hα hne]

/-! ### Exact Moment Formulas (Appendix A Proposition) -/

/-- Exact formula for the first moment $\mu_{1,0}(\alpha)$ of $\mathcal{D}_\alpha$. -/
theorem sectorDistribution_moment_1_0 {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) Real.pi) :
    complexMoment (sectorDistribution α) 1 0 =
      if α = 0 then ((Real.sqrt Real.pi / 2 : ℝ) : ℂ)
      else ((Real.sqrt Real.pi * Real.sin α / (2 * α) : ℝ) : ℂ) := by
  by_cases h0 : α = 0
  · subst h0
    simp only [↓reduceIte, complexMoment_sectorDistribution_zero]
    norm_num [integral_rayleigh_one]
  · have hpos : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm h0)
    simp only [h0, ↓reduceIte,
      complexMoment_sectorDistribution_pos_of_ne hpos (by norm_num : (1 : ℤ) - 0 ≠ 0)]
    have hrad : ∫ r in Set.Ioi (0 : ℝ), 2 * r ^ (1 + 0 + 1) * Real.exp (-(r ^ 2)) =
        Real.sqrt Real.pi / 2 := integral_rayleigh_one
    rw [hrad, ← Complex.ofReal_mul]
    congr 1
    norm_num
    ring

/-- Exact formula for the second absolute moment $\mu_{1,1}(\alpha) = 1$ of
$\mathcal{D}_\alpha$. -/
theorem sectorDistribution_moment_1_1 {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) Real.pi) :
    complexMoment (sectorDistribution α) 1 1 = 1 := by
  by_cases h0 : α = 0
  · subst h0
    rw [complexMoment_sectorDistribution_zero]
    norm_num [integral_rayleigh_two]
  · have hpos : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm h0)
    rw [complexMoment_sectorDistribution_pos_of_eq hpos 1]
    norm_num [integral_rayleigh_two]

/-- Exact formula for the pseudo-variance $\mu_{2,0}(\alpha)$ of $\mathcal{D}_\alpha$. -/
theorem sectorDistribution_moment_2_0 {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) Real.pi) :
    complexMoment (sectorDistribution α) 2 0 =
      if α = 0 then 1
      else ((Real.sin (2 * α) / (2 * α) : ℝ) : ℂ) := by
  by_cases h0 : α = 0
  · subst h0
    simp only [↓reduceIte, complexMoment_sectorDistribution_zero]
    norm_num [integral_rayleigh_two]
  · have hpos : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm h0)
    simp only [h0, ↓reduceIte,
      complexMoment_sectorDistribution_pos_of_ne hpos (by norm_num : (2 : ℤ) - 0 ≠ 0)]
    have hrad : ∫ r in Set.Ioi (0 : ℝ), 2 * r ^ (2 + 0 + 1) * Real.exp (-(r ^ 2)) = 1 :=
      integral_rayleigh_two
    rw [hrad]
    norm_num

/-- Exact formula for the third mixed moment $\mu_{2,1}(\alpha)$ of $\mathcal{D}_\alpha$. -/
theorem sectorDistribution_moment_2_1 {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) Real.pi) :
    complexMoment (sectorDistribution α) 2 1 =
      if α = 0 then ((3 * Real.sqrt Real.pi / 4 : ℝ) : ℂ)
      else ((3 * Real.sqrt Real.pi * Real.sin α / (4 * α) : ℝ) : ℂ) := by
  by_cases h0 : α = 0
  · subst h0
    simp only [↓reduceIte, complexMoment_sectorDistribution_zero]
    norm_num [integral_rayleigh_three]
  · have hpos : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm h0)
    simp only [h0, ↓reduceIte,
      complexMoment_sectorDistribution_pos_of_ne hpos (by norm_num : (2 : ℤ) - 1 ≠ 0)]
    have hrad : ∫ r in Set.Ioi (0 : ℝ), 2 * r ^ (2 + 1 + 1) * Real.exp (-(r ^ 2)) =
        3 * Real.sqrt Real.pi / 4 := integral_rayleigh_three
    rw [hrad, ← Complex.ofReal_mul]
    congr 1
    norm_num
    ring

/-- Exact formula for the fourth absolute moment $\mu_{2,2}(\alpha) = 2$ of
$\mathcal{D}_\alpha$. -/
theorem sectorDistribution_moment_2_2 {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) Real.pi) :
    complexMoment (sectorDistribution α) 2 2 = 2 := by
  by_cases h0 : α = 0
  · subst h0
    rw [complexMoment_sectorDistribution_zero]
    norm_num [integral_rayleigh_four]
  · have hpos : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm h0)
    rw [complexMoment_sectorDistribution_pos_of_eq hpos 2]
    norm_num [integral_rayleigh_four]

/-! ### Standard Complex Gaussian Specialization ($\alpha = \pi$) -/

private lemma pi_mem_Icc_zero_pi : Real.pi ∈ Set.Icc (0 : ℝ) Real.pi :=
  ⟨le_of_lt Real.pi_pos, le_rfl⟩

theorem sectorDistribution_pi_isProbabilityMeasure :
    IsProbabilityMeasure (sectorDistribution Real.pi) :=
  sectorDistribution_isProbabilityMeasure pi_mem_Icc_zero_pi

theorem sectorDistribution_pi_integrable_pow_mul_conj (p q : ℕ) :
    Integrable (fun θ : ℂ => θ ^ p * (star θ) ^ q) (sectorDistribution Real.pi) :=
  sectorDistribution_integrable_pow_mul_conj pi_mem_Icc_zero_pi p q

theorem sectorDistribution_pi_moment_1_0 :
    complexMoment (sectorDistribution Real.pi) 1 0 = 0 := by
  rw [sectorDistribution_moment_1_0 pi_mem_Icc_zero_pi,
    ite_eq_right_iff.mpr fun h => absurd h (ne_of_gt Real.pi_pos)]
  simp [Real.sin_pi]

theorem sectorDistribution_pi_moment_1_1 :
    complexMoment (sectorDistribution Real.pi) 1 1 = 1 :=
  sectorDistribution_moment_1_1 pi_mem_Icc_zero_pi

theorem sectorDistribution_pi_moment_2_0 :
    complexMoment (sectorDistribution Real.pi) 2 0 = 0 := by
  rw [sectorDistribution_moment_2_0 pi_mem_Icc_zero_pi,
    ite_eq_right_iff.mpr fun h => absurd h (ne_of_gt Real.pi_pos)]
  simp [Real.sin_two_mul, Real.sin_pi]

theorem sectorDistribution_pi_moment_2_2 :
    complexMoment (sectorDistribution Real.pi) 2 2 = 2 :=
  sectorDistribution_moment_2_2 pi_mem_Icc_zero_pi

theorem sectorDistribution_pi_norm_moment_2_0_lt_moment_1_1 :
    ‖complexMoment (sectorDistribution Real.pi) 2 0‖ <
      (complexMoment (sectorDistribution Real.pi) 1 1).re := by
  rw [sectorDistribution_pi_moment_2_0, sectorDistribution_pi_moment_1_1]
  simp

/-! ### Complex Rademacher Witness for the Constant-Argument Case -/

/-- Symmetric Rademacher probability measure $\frac{1}{2}\delta_{1} + \frac{1}{2}\delta_{-1}$
on $\mathbb{C}$, witnessing the zero-mean constant-argument regime
$|\mu_{2,0}| = \mu_{1,1} > 0$. -/
noncomputable def rademacherComplex : Measure ℂ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℂ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℂ)

lemma rademacherComplex_def :
    rademacherComplex =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℂ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℂ) := by rfl

theorem rademacherComplex_isProbabilityMeasure : IsProbabilityMeasure rademacherComplex := by
  refine ⟨?_⟩
  rw [rademacherComplex_def]
  simp [ENNReal.inv_two_add_inv_two]

theorem rademacherComplex_integrable_pow_mul_conj (p q : ℕ) :
    Integrable (fun θ : ℂ => θ ^ p * (star θ) ^ q) rademacherComplex := by
  rw [rademacherComplex_def]
  have h12 : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  exact ((integrable_dirac (a := (1 : ℂ)) (by simp)).smul_measure h12).add_measure
    ((integrable_dirac (a := (-1 : ℂ)) (by simp)).smul_measure h12)

private lemma complexMoment_rademacherComplex (p q : ℕ) :
    complexMoment rademacherComplex p q =
      (1 / 2 : ℂ) * (1 + ((-1 : ℂ) ^ p * (-1 : ℂ) ^ q)) := by
  rw [complexMoment_def, rademacherComplex_def]
  have h12 : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hi1 : Integrable (fun θ : ℂ => θ ^ p * (star θ) ^ q)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℂ)) :=
    (integrable_dirac (a := (1 : ℂ)) (by simp)).smul_measure h12
  have hi2 : Integrable (fun θ : ℂ => θ ^ p * (star θ) ^ q)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℂ)) :=
    (integrable_dirac (a := (-1 : ℂ)) (by simp)).smul_measure h12
  rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  have htoReal : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by simp
  rw [htoReal, Complex.real_smul, Complex.real_smul]
  simp only [one_pow, star_one, mul_one, star_neg]
  push_cast
  ring

theorem rademacherComplex_moment_1_0 :
    complexMoment rademacherComplex 1 0 = 0 := by
  rw [complexMoment_rademacherComplex]
  norm_num

theorem rademacherComplex_moment_1_1 :
    complexMoment rademacherComplex 1 1 = 1 := by
  rw [complexMoment_rademacherComplex]
  norm_num

theorem rademacherComplex_moment_2_0 :
    complexMoment rademacherComplex 2 0 = 1 := by
  rw [complexMoment_rademacherComplex]
  norm_num

theorem rademacherComplex_moment_2_2 :
    complexMoment rademacherComplex 2 2 = 1 := by
  rw [complexMoment_rademacherComplex]
  norm_num

theorem rademacherComplex_norm_moment_2_0_eq_moment_1_1 :
    ‖complexMoment rademacherComplex 2 0‖ = (complexMoment rademacherComplex 1 1).re ∧
      0 < (complexMoment rademacherComplex 1 1).re := by
  rw [rademacherComplex_moment_2_0, rademacherComplex_moment_1_1]
  norm_num

end

end Papers.arxiv_2601_18232
