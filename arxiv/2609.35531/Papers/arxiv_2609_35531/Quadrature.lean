module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Verma, Riley Chen, Matthias
   Chung, "Latent Twin Operator", arXiv:2609.35531 (v1), https://arxiv.org/abs/2609.35531.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35531.TorusCalculus

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Scattered-Data Quadrature Error Bounds (Proposition A.4)

This module establishes the Gaussian kernel doubling bound, pointwise kernel perturbation
estimate, density-channel quadrature bound, and sharp finite-context quadrature error bounds
corresponding to Proposition A.4 (`prop:quadrature`) of Verma, Chen, and Chung, *Latent Twin
Operator* (`arXiv:2609.35531v1`), using only standard Lean axioms.

## Main results

* `kernelIntegral_two_mul_le`: doubling bound $\bar{\kappa}_{2\ell}(0) \le 2^D \bar{\kappa}_\ell(0)$
  valid for all $\ell > 0$.
* `abs_gaussianKernel_sub_le`: pointwise cell-perturbation estimate
  $|\kappa_\ell(x, c) - \kappa_\ell(x, y)| \le 2 e^{1/4} (\delta / \ell) \kappa_{2\ell}(x, y)$
  whenever $d_\Omega(c, y) \le 2\delta$ and $\delta \le \ell / 2$.
* `abs_densityChannel_quadrature_sub_le`, `densityChannel_ge_half_kernelIntegral`: relative
  quadrature error bound and uniform lower bound for the SetConv density channel under
  Assumption 2.2(c).
* `quadrature_error_bound_zero_eps`, `quadrature_error_bound_regularized`,
  `prop_quadrature_bounded_bandwidth`: unconditional all-bandwidth quadrature error bounds and the
  repaired bounded-bandwidth form of Proposition A.4 (`prop:quadrature`).
-/

public section

open MeasureTheory Set
open scoped Topology BoundedContinuousFunction BigOperators

namespace Papers.arxiv_2609_35531

/-! ### Gaussian integral doubling and pointwise kernel perturbation -/

/-- Doubling bound for the torus Gaussian kernel integral: for all $\ell > 0$,
$\bar{\kappa}_{2\ell}(0) \le 2^D \bar{\kappa}_\ell(0)$. -/
theorem kernelIntegral_two_mul_le (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)]
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    kernelIntegral D L (2 * ℓ) 0 ≤ (2 : ℝ) ^ D * kernelIntegral D L ℓ 0 := by
  rw [kernelIntegral_zero_eq_prod, kernelIntegral_zero_eq_prod]
  have hpow : (2 : ℝ) ^ D *
      ∏ i : Fin D, ∫ t in (-L i / 2)..(L i / 2), Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) =
      ∏ i : Fin D, (2 * ∫ t in (-L i / 2)..(L i / 2), Real.exp (-t ^ 2 / (2 * ℓ ^ 2))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · have hLi : 0 < L i := Fact.out
    exact intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le
  · have hLi : 0 < L i := Fact.out
    have hsub : 2 * ∫ s in (-L i / 4)..(L i / 4), Real.exp (-(2 * s) ^ 2 / (2 * (2 * ℓ) ^ 2)) =
        ∫ t in (2 * (-L i / 4))..(2 * (L i / 4)), Real.exp (-t ^ 2 / (2 * (2 * ℓ) ^ 2)) :=
      intervalIntegral.mul_integral_comp_mul_left
        (f := fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * (2 * ℓ) ^ 2)))
        (a := -L i / 4) (b := L i / 4) 2
    have harg : ∀ s : ℝ, -(2 * s) ^ 2 / (2 * (2 * ℓ) ^ 2) = -s ^ 2 / (2 * ℓ ^ 2) := fun s ↦ by
      field_simp [hℓ.ne']
    simp_rw [harg] at hsub
    have ha : 2 * (-L i / 4) = -L i / 2 := by ring
    have hb : 2 * (L i / 4) = L i / 2 := by ring
    rw [ha, hb] at hsub
    rw [← hsub]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hcont : Continuous (fun s : ℝ ↦ Real.exp (-s ^ 2 / (2 * ℓ ^ 2))) := by fun_prop
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s ^ 2 / (2 * ℓ ^ 2)))
        volume a b := fun a b ↦ hcont.intervalIntegrable a b
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hint (-L i / 2) (-L i / 4)) (hint (-L i / 4) (L i / 2))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hint (-L i / 4) (L i / 4)) (hint (L i / 4) (L i / 2))
    have hnn1 : 0 ≤ ∫ s in (-L i / 2)..(-L i / 4), Real.exp (-s ^ 2 / (2 * ℓ ^ 2)) :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le
    have hnn2 : 0 ≤ ∫ s in (L i / 4)..(L i / 2), Real.exp (-s ^ 2 / (2 * ℓ ^ 2)) :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le
    linarith

/-- Pointwise perturbation estimate for the isotropic Gaussian kernel: if $d_\Omega(c, y) \le
2\delta$ and $0 \le \delta \le \ell / 2$ with $\ell > 0$, then
$|\kappa_\ell(x, c) - \kappa_\ell(x, y)| \le 2 e^{1/4} (\delta / \ell) \kappa_{2\ell}(x, y)$. -/
theorem abs_gaussianKernel_sub_le {Ω : Type*} [PseudoMetricSpace Ω]
    {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδℓ : δ ≤ ℓ / 2)
    (x y c : Ω) (hcy : dist c y ≤ 2 * δ) :
    |gaussianKernel ℓ x c - gaussianKernel ℓ x y| ≤
      (2 * Real.exp (1 / 4 : ℝ)) * (δ / ℓ) * gaussianKernel (2 * ℓ) x y := by
  set r₁ : ℝ := dist x c
  set r₂ : ℝ := dist x y
  have hr₁ : 0 ≤ r₁ := dist_nonneg
  have hr₂ : 0 ≤ r₂ := dist_nonneg
  have hr_diff : |r₁ - r₂| ≤ 2 * δ := by
    have h1 : |dist x c - dist x y| ≤ dist c y := by
      simpa [dist_comm] using abs_dist_sub_le c y x
    exact h1.trans hcy
  set a : ℝ := min r₁ r₂
  set b : ℝ := max r₁ r₂
  let φ : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2 / (2 * ℓ ^ 2))
  have hφ_deriv : ∀ r : ℝ,
      HasDerivAt φ (-(r / ℓ ^ 2) * Real.exp (-r ^ 2 / (2 * ℓ ^ 2))) r := fun r ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (2 * ℓ ^ 2)) (-r / ℓ ^ 2) r := by
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      have hneg := hpow.neg.div_const (2 * ℓ ^ 2)
      have heq : -(2 * r) / (2 * ℓ ^ 2) = -r / ℓ ^ 2 := by field_simp [hℓ.ne']
      rwa [heq] at hneg
    have h2 := h1.exp
    have heq : Real.exp (-r ^ 2 / (2 * ℓ ^ 2)) * (-r / ℓ ^ 2) =
        -(r / ℓ ^ 2) * Real.exp (-r ^ 2 / (2 * ℓ ^ 2)) := by ring
    rwa [heq] at h2
  have hbound : ∀ r ∈ Set.Icc a b,
      ‖deriv φ r‖ ≤ (Real.exp (1 / 4 : ℝ) / ℓ) * gaussianKernel (2 * ℓ) x y := by
    intro r hr
    rw [(hφ_deriv r).deriv, Real.norm_eq_abs]
    have hr_nn : 0 ≤ r := le_trans (le_min hr₁ hr₂) hr.1
    have hr_close : r₂ ≤ r + ℓ := by
      have hba : b - a = |r₁ - r₂| := by
        rcases le_total r₁ r₂ with hle | hle
        · simp [a, b, min_eq_left hle, max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]
        · simp [a, b, min_eq_right hle, max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      have hr₂_le_b : r₂ ≤ b := le_max_right r₁ r₂
      linarith [hr.1, hba, hr_diff, hδℓ]
    set s : ℝ := r / ℓ
    set s₂ : ℝ := r₂ / ℓ
    have hs_nn : 0 ≤ s := div_nonneg hr_nn hℓ.le
    have hs₂_nn : 0 ≤ s₂ := div_nonneg hr₂ hℓ.le
    have hs₂_le : s₂ ≤ s + 1 := by
      rw [show s + 1 = (r + ℓ) / ℓ by dsimp only [s]; field_simp [hℓ.ne']]
      exact div_le_div_of_nonneg_right hr_close hℓ.le
    have hstep1 : s * Real.exp (-s ^ 2 / 2) ≤ Real.exp (-s ^ 2 / 4) := by
      have hexp : s ≤ Real.exp (s ^ 2 / 4) := by
        have hlin : s ≤ 1 + s ^ 2 / 4 := by nlinarith [sq_nonneg (s - 2)]
        exact hlin.trans (by linarith [Real.add_one_le_exp (s ^ 2 / 4)])
      calc
        s * Real.exp (-s ^ 2 / 2)
            ≤ Real.exp (s ^ 2 / 4) * Real.exp (-s ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        _ = Real.exp (-s ^ 2 / 4) := by
          rw [← Real.exp_add]
          congr 1
          ring
    have hstep2 : Real.exp (-s ^ 2 / 4) ≤ Real.exp (1 / 4 : ℝ) * Real.exp (-s₂ ^ 2 / 8) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : s₂ ^ 2 ≤ 2 * s ^ 2 + 2 := by
        have h1 : s₂ ^ 2 ≤ (s + 1) ^ 2 := pow_le_pow_left₀ hs₂_nn hs₂_le 2
        nlinarith [sq_nonneg (s - 1)]
      linarith
    have habs : |-(r / ℓ ^ 2) * Real.exp (-r ^ 2 / (2 * ℓ ^ 2))| =
        (1 / ℓ) * (s * Real.exp (-s ^ 2 / 2)) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg hr_nn (sq_nonneg ℓ)),
        abs_of_pos (Real.exp_pos _)]
      have harg : -r ^ 2 / (2 * ℓ ^ 2) = -s ^ 2 / 2 := by
        dsimp only [s]
        field_simp [hℓ.ne']
      rw [harg]
      dsimp only [s]
      field_simp [hℓ.ne']
    have hgauss2 : Real.exp (-s₂ ^ 2 / 8) = gaussianKernel (2 * ℓ) x y := by
      rw [gaussianKernel_apply]
      congr 1
      dsimp only [s₂, r₂]
      field_simp [hℓ.ne']
      ring
    rw [habs, ← hgauss2]
    calc
      (1 / ℓ) * (s * Real.exp (-s ^ 2 / 2))
          ≤ (1 / ℓ) * (Real.exp (1 / 4 : ℝ) * Real.exp (-s₂ ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (by positivity)
      _ = (Real.exp (1 / 4 : ℝ) / ℓ) * Real.exp (-s₂ ^ 2 / 8) := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := φ) (s := Set.Icc a b)
    (C := (Real.exp (1 / 4 : ℝ) / ℓ) * gaussianKernel (2 * ℓ) x y)
    (fun r _ ↦ (hφ_deriv r).differentiableAt)
    hbound (convex_Icc a b)
    ⟨min_le_right r₁ r₂, le_max_right r₁ r₂⟩
    ⟨min_le_left r₁ r₂, le_max_left r₁ r₂⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc
    |gaussianKernel ℓ x c - gaussianKernel ℓ x y|
        = |φ r₁ - φ r₂| := by simp [gaussianKernel_apply, φ, r₁, r₂]
    _ ≤ ((Real.exp (1 / 4 : ℝ) / ℓ) * gaussianKernel (2 * ℓ) x y) * |r₁ - r₂| := hmvt
    _ ≤ ((Real.exp (1 / 4 : ℝ) / ℓ) * gaussianKernel (2 * ℓ) x y) * (2 * δ) :=
      mul_le_mul_of_nonneg_left hr_diff
        (mul_nonneg (by positivity) (gaussianKernel_nonneg _ _ _))
    _ = (2 * Real.exp (1 / 4 : ℝ)) * (δ / ℓ) * gaussianKernel (2 * ℓ) x y := by ring

/-! ### Partition integration and density-channel quadrature bound -/

/-- Integrating an integrable function over `PeriodicTorus D L` equals the sum of its integrals
over any finite measurable partition of `Set.univ`. -/
theorem integral_torusVolume_eq_sum_partition {D N : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Fin N → Set (PeriodicTorus D L)}
    (hmeas : ∀ j, MeasurableSet (V j))
    (hdisj : Pairwise (fun i j ↦ Disjoint (V i) (V j)))
    (hcover : (⋃ j, V j) = Set.univ)
    {f : PeriodicTorus D L → E} (hf : Integrable f (torusVolume D L)) :
    ∫ y, f y ∂(torusVolume D L) = ∑ j : Fin N, ∫ y in V j, f y ∂(torusVolume D L) := by
  have hunion : (⋃ j ∈ (Finset.univ : Finset (Fin N)), V j) = Set.univ := by
    simpa using hcover
  have hsum := MeasureTheory.integral_biUnion_finset (μ := torusVolume D L)
    (t := (Finset.univ : Finset (Fin N))) (s := V)
    (fun j _ ↦ hmeas j)
    (fun i _ j _ hij ↦ hdisj hij)
    (fun j _ ↦ hf.integrableOn)
  rw [hunion, setIntegral_univ] at hsum
  exact hsum

private theorem dist_le_two_fillDistance_of_partition {D N : ℕ} {L : Fin D → ℝ}
    [∀ i, Fact (0 < L i)] {c : Fin N → PeriodicTorus D L}
    {V : Fin N → Set (PeriodicTorus D L)} (hV : HasEqualVolumePartition D N L c V)
    (j : Fin N) {y : PeriodicTorus D L} (hy : y ∈ V j) :
    dist (c j) y ≤ 2 * Metric.fillDistance (Set.range c) Set.univ := by
  rw [hasEqualVolumePartition_def] at hV
  rcases hV with ⟨_, _, _, hc, hdiam, _⟩
  have hbdd : Bornology.IsBounded (V j) :=
    (isCompact_periodicTorus D L).isBounded.subset (Set.subset_univ _)
  exact (Metric.dist_le_diam_of_mem hbdd (hc j) hy).trans (hdiam j)

/-- Quadrature error bound for the SetConv density channel under Assumption 2.2(c):
if $\delta(c_{\mathrm{ctx}}) \le \ell / 2$, then
$\left|\frac{|\Omega|}{N}\rho_{c_{\mathrm{ctx}}}(x) - \bar{\kappa}_\ell(0)\right| \le
  2 e^{1/4} 2^D (\delta(c_{\mathrm{ctx}}) / \ell) \bar{\kappa}_\ell(0)$. -/
theorem abs_densityChannel_quadrature_sub_le {D N : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)]
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    {c : Fin N → PeriodicTorus D L} {V : Fin N → Set (PeriodicTorus D L)}
    (hV : HasEqualVolumePartition D N L c V)
    (hδℓ : Metric.fillDistance (Set.range c) Set.univ ≤ ℓ / 2)
    (x : PeriodicTorus D L) :
    |(torusTotalVolume D L / (N : ℝ)) * densityChannel ℓ c x - kernelIntegral D L ℓ 0| ≤
      (2 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D) *
        (Metric.fillDistance (Set.range c) Set.univ / ℓ) * kernelIntegral D L ℓ 0 := by
  have hV' := (hasEqualVolumePartition_def D N L c V).mp hV
  rcases hV' with ⟨hmeas, hdisj, hcover, _, _, hvol⟩
  have : IsFiniteMeasure (torusVolume D L) := isFiniteMeasure_torusVolume D L
  have hδ : 0 ≤ Metric.fillDistance (Set.range c) Set.univ :=
    Metric.fillDistance_nonneg _ _
  have hint_κ : Integrable (fun y ↦ gaussianKernel ℓ x y) (torusVolume D L) :=
    integrableOn_univ.mp
      ((continuous_gaussianKernel_right ℓ x).continuousOn.integrableOn_compact
        (isCompact_periodicTorus D L))
  have hint_κ2 : Integrable (fun y ↦ gaussianKernel (2 * ℓ) x y) (torusVolume D L) :=
    integrableOn_univ.mp
      ((continuous_gaussianKernel_right (2 * ℓ) x).continuousOn.integrableOn_compact
        (isCompact_periodicTorus D L))
  have hsum_rho : (torusTotalVolume D L / (N : ℝ)) * densityChannel ℓ c x =
      ∑ j : Fin N, ∫ _ in V j, gaussianKernel ℓ x (c j) ∂(torusVolume D L) := by
    rw [densityChannel_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [setIntegral_const, smul_eq_mul, hvol j]
  have hsum_κ : kernelIntegral D L ℓ 0 =
      ∑ j : Fin N, ∫ y in V j, gaussianKernel ℓ x y ∂(torusVolume D L) := by
    rw [← kernelIntegral_eq_zero D L ℓ x, kernelIntegral_apply]
    exact integral_torusVolume_eq_sum_partition hmeas hdisj hcover hint_κ
  have hdiff : (torusTotalVolume D L / (N : ℝ)) * densityChannel ℓ c x - kernelIntegral D L ℓ 0 =
      ∑ j : Fin N, ∫ y in V j,
        (gaussianKernel ℓ x (c j) - gaussianKernel ℓ x y) ∂(torusVolume D L) := by
    rw [hsum_rho, hsum_κ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (integral_sub (integrableOn_const (hs := measure_ne_top _ _)) hint_κ.integrableOn).symm
  rw [hdiff]
  calc
    |∑ j : Fin N, ∫ y in V j,
        (gaussianKernel ℓ x (c j) - gaussianKernel ℓ x y) ∂(torusVolume D L)|
        ≤ ∑ j : Fin N, |∫ y in V j,
            (gaussianKernel ℓ x (c j) - gaussianKernel ℓ x y) ∂(torusVolume D L)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin N, ∫ y in V j,
          |gaussianKernel ℓ x (c j) - gaussianKernel ℓ x y| ∂(torusVolume D L) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm
          (f := fun y ↦ gaussianKernel ℓ x (c j) - gaussianKernel ℓ x y)
          (μ := (torusVolume D L).restrict (V j))
    _ ≤ ∑ j : Fin N, ∫ y in V j,
          ((2 * Real.exp (1 / 4 : ℝ)) *
            (Metric.fillDistance (Set.range c) Set.univ / ℓ) *
            gaussianKernel (2 * ℓ) x y) ∂(torusVolume D L) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      refine setIntegral_mono_on ?_ (hint_κ2.integrableOn.const_mul _) (hmeas j) fun y hy ↦ ?_
      · exact ((integrableOn_const (hs := measure_ne_top _ _)).sub hint_κ.integrableOn).norm
      · exact abs_gaussianKernel_sub_le hℓ hδℓ x y (c j)
          (dist_le_two_fillDistance_of_partition hV j hy)
    _ = ((2 * Real.exp (1 / 4 : ℝ)) *
          (Metric.fillDistance (Set.range c) Set.univ / ℓ)) *
          ∑ j : Fin N, ∫ y in V j, gaussianKernel (2 * ℓ) x y ∂(torusVolume D L) := by
      simp_rw [integral_const_mul, ← Finset.mul_sum]
    _ = ((2 * Real.exp (1 / 4 : ℝ)) *
          (Metric.fillDistance (Set.range c) Set.univ / ℓ)) *
          kernelIntegral D L (2 * ℓ) 0 := by
      rw [← integral_torusVolume_eq_sum_partition hmeas hdisj hcover hint_κ2,
        ← kernelIntegral_apply, kernelIntegral_eq_zero]
    _ ≤ ((2 * Real.exp (1 / 4 : ℝ)) *
          (Metric.fillDistance (Set.range c) Set.univ / ℓ)) *
          ((2 : ℝ) ^ D * kernelIntegral D L ℓ 0) :=
      mul_le_mul_of_nonneg_left (kernelIntegral_two_mul_le D L hℓ) (by positivity)
    _ = (2 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D) *
          (Metric.fillDistance (Set.range c) Set.univ / ℓ) * kernelIntegral D L ℓ 0 := by
      ring

/-- Lower bound on the density channel in the small fill-distance regime: when
$\delta(c_{\mathrm{ctx}}) / \ell \le (4 e^{1/4} 2^D)^{-1}$, we have
$\frac{1}{2} \bar{\kappa}_\ell(0) \le \frac{|\Omega|}{N} \rho_{c_{\mathrm{ctx}}}(x)$. -/
theorem densityChannel_ge_half_kernelIntegral {D N : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)]
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    {c : Fin N → PeriodicTorus D L} {V : Fin N → Set (PeriodicTorus D L)}
    (hV : HasEqualVolumePartition D N L c V)
    (hsmall : Metric.fillDistance (Set.range c) Set.univ / ℓ ≤
      1 / (4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D))
    (x : PeriodicTorus D L) :
    (1 / 2 : ℝ) * kernelIntegral D L ℓ 0 ≤
      (torusTotalVolume D L / (N : ℝ)) * densityChannel ℓ c x := by
  have h1 : (1 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := Real.one_le_exp (by norm_num)
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
  have hden_ge : (2 : ℝ) ≤ 4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D := by nlinarith
  have hδℓ : Metric.fillDistance (Set.range c) Set.univ ≤ ℓ / 2 := by
    have hdiv : Metric.fillDistance (Set.range c) Set.univ / ℓ ≤ 1 / 2 :=
      hsmall.trans (one_div_le_one_div_of_le (by norm_num) hden_ge)
    exact (div_le_iff₀ hℓ).mp hdiv |>.trans_eq (by ring)
  have habs := abs_densityChannel_quadrature_sub_le hℓ hV hδℓ x
  have hhalf : (2 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D) *
      (Metric.fillDistance (Set.range c) Set.univ / ℓ) ≤ 1 / 2 := by
    calc
      (2 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D) *
          (Metric.fillDistance (Set.range c) Set.univ / ℓ)
          ≤ (2 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D) *
              (1 / (4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D)) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = 1 / 2 := by
        have hne : Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D ≠ 0 := by positivity
        field_simp [hne]
        ring
  have hκpos : 0 < kernelIntegral D L ℓ 0 := kernelIntegral_pos D L ℓ 0
  have hle : |(torusTotalVolume D L / (N : ℝ)) * densityChannel ℓ c x - kernelIntegral D L ℓ 0| ≤
      (1 / 2 : ℝ) * kernelIntegral D L ℓ 0 :=
    habs.trans (mul_le_mul_of_nonneg_right hhalf hκpos.le)
  linarith [(abs_le.mp hle).1]

/-! ### Explicit constants and oscillation bounds for `continuousSmooth` -/

/-- Explicit oscillation constant $\frac{1}{4}\left(\sum_{i=1}^D L_i^2\right) M$ for periodic
$C^2$ functions with Hessian bound $M$. -/
noncomputable def oscConst (D : ℕ) (L : Fin D → ℝ) (M : ℝ) : ℝ :=
  ((∑ i : Fin D, L i ^ 2) / 4) * M

/-- Definitional unfolding of `oscConst`. -/
theorem oscConst_def (D : ℕ) (L : Fin D → ℝ) (M : ℝ) :
    oscConst D L M = ((∑ i : Fin D, L i ^ 2) / 4) * M := by
  rfl

/-- Nonnegativity of `oscConst`. -/
theorem oscConst_nonneg (D : ℕ) (L : Fin D → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ oscConst D L M := by
  rw [oscConst_def]
  exact mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)) hM

/-- Explicit Lipschitz constant $\frac{1}{2}\sqrt{\sum_{i=1}^D L_i^2}\, M$ for periodic $C^2$
functions with Hessian bound $M$. -/
noncomputable def lipConst (D : ℕ) (L : Fin D → ℝ) (M : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt (∑ i : Fin D, L i ^ 2) * M

/-- Definitional unfolding of `lipConst`. -/
theorem lipConst_def (D : ℕ) (L : Fin D → ℝ) (M : ℝ) :
    lipConst D L M = (1 / 2 : ℝ) * Real.sqrt (∑ i : Fin D, L i ^ 2) * M := by
  rfl

/-- Nonnegativity of `lipConst`. -/
theorem lipConst_nonneg (D : ℕ) (L : Fin D → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ lipConst D L M := by
  rw [lipConst_def]
  positivity

/-- Explicit kernel-quadrature constant $4 e^{1/4} 2^D \, \mathrm{oscConst}(D, L, M)$ in the
$\delta / \ell$ term of the quadrature error bound. -/
noncomputable def quadKernelConst (D : ℕ) (L : Fin D → ℝ) (M : ℝ) : ℝ :=
  4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D * oscConst D L M

/-- Definitional unfolding of `quadKernelConst`. -/
theorem quadKernelConst_def (D : ℕ) (L : Fin D → ℝ) (M : ℝ) :
    quadKernelConst D L M = 4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D * oscConst D L M := by
  rfl

private theorem continuous_of_isC2WithHessianBound' {D p : ℕ} {L : Fin D → ℝ}
    [∀ i, Fact (0 < L i)] {M : ℝ} {u : PeriodicTorus D L → EuclideanSpace ℝ (Fin p)}
    (hu : IsC2WithHessianBound D p L M u) (hM : 0 ≤ M) :
    Continuous u := by
  let K : NNReal := ⟨lipConst D L M, lipConst_nonneg D L hM⟩
  have hlip : LipschitzWith K u := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm]
    exact norm_sub_le_lipschitz_of_isC2WithHessianBound hu hM x y
  exact hlip.continuous

/-- Every value $u(y)$ lies within `oscConst D L M` of the continuous kernel average
$\bar{u}_\ell(x)$. -/
theorem norm_sub_continuousSmooth_le_osc {D p : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)]
    {M ℓ : ℝ} {u : PeriodicTorus D L → EuclideanSpace ℝ (Fin p)}
    (hu : IsC2WithHessianBound D p L M u) (hM : 0 ≤ M)
    (x y : PeriodicTorus D L) :
    ‖u y - continuousSmooth D p L ℓ u x‖ ≤ oscConst D L M := by
  have : IsFiniteMeasure (torusVolume D L) := isFiniteMeasure_torusVolume D L
  have hκpos : 0 < kernelIntegral D L ℓ x := kernelIntegral_pos D L ℓ x
  have hu_cont : Continuous u := continuous_of_isC2WithHessianBound' hu hM
  have hint_c : Integrable (fun z ↦ gaussianKernel ℓ x z • u y) (torusVolume D L) :=
    integrableOn_univ.mp
      (((continuous_gaussianKernel_right ℓ x).smul continuous_const).continuousOn
        |>.integrableOn_compact (isCompact_periodicTorus D L))
  have hint_u : Integrable (fun z ↦ gaussianKernel ℓ x z • u z) (torusVolume D L) :=
    integrableOn_univ.mp
      (((continuous_gaussianKernel_right ℓ x).smul hu_cont).continuousOn.integrableOn_compact
        (isCompact_periodicTorus D L))
  have hint_κ : Integrable (fun z ↦ gaussianKernel ℓ x z) (torusVolume D L) :=
    integrableOn_univ.mp
      ((continuous_gaussianKernel_right ℓ x).continuousOn.integrableOn_compact
        (isCompact_periodicTorus D L))
  have huy : u y = (kernelIntegral D L ℓ x)⁻¹ •
      ∫ z, gaussianKernel ℓ x z • u y ∂(torusVolume D L) := by
    rw [integral_smul_const, ← kernelIntegral_apply, smul_smul, inv_mul_cancel₀ hκpos.ne', one_smul]
  have hdiff : u y - continuousSmooth D p L ℓ u x =
      (kernelIntegral D L ℓ x)⁻¹ •
        ∫ z, gaussianKernel ℓ x z • (u y - u z) ∂(torusVolume D L) := by
    conv_lhs => rw [huy, continuousSmooth_apply]
    rw [← smul_sub, ← integral_sub hint_c hint_u]
    congr 2
    ext z
    rw [smul_sub]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hκpos.le)]
  have hint_le : ‖∫ z, gaussianKernel ℓ x z • (u y - u z) ∂(torusVolume D L)‖ ≤
      oscConst D L M * kernelIntegral D L ℓ x := by
    calc
      ‖∫ z, gaussianKernel ℓ x z • (u y - u z) ∂(torusVolume D L)‖
          ≤ ∫ z, ‖gaussianKernel ℓ x z • (u y - u z)‖ ∂(torusVolume D L) :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ z, oscConst D L M * gaussianKernel ℓ x z ∂(torusVolume D L) := by
        refine integral_mono ?_ (hint_κ.const_mul _) fun z ↦ ?_
        · exact (hint_c.sub hint_u).norm.congr
            (Filter.Eventually.of_forall fun z ↦ by simp [smul_sub])
        · rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg _ _ _), mul_comm]
          exact mul_le_mul_of_nonneg_right
            (norm_sub_le_osc_of_isC2WithHessianBound hu hM y z)
            (gaussianKernel_nonneg _ _ _)
      _ = oscConst D L M * kernelIntegral D L ℓ x := by
        rw [integral_const_mul, ← kernelIntegral_apply]
  calc
    (kernelIntegral D L ℓ x)⁻¹ * ‖∫ z, gaussianKernel ℓ x z • (u y - u z) ∂(torusVolume D L)‖
        ≤ (kernelIntegral D L ℓ x)⁻¹ * (oscConst D L M * kernelIntegral D L ℓ x) :=
      mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hκpos.le)
    _ = oscConst D L M := by field_simp [hκpos.ne']

/-- The continuous kernel average satisfies $\|\bar{u}_\ell(x)\| \le \|u\|_\infty$. -/
theorem norm_continuousSmooth_le_norm {D p : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)]
    (ℓ : ℝ) (u : PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)) (x : PeriodicTorus D L) :
    ‖continuousSmooth D p L ℓ u x‖ ≤ ‖u‖ := by
  have : IsFiniteMeasure (torusVolume D L) := isFiniteMeasure_torusVolume D L
  have hκpos : 0 < kernelIntegral D L ℓ x := kernelIntegral_pos D L ℓ x
  have hint_u : Integrable (fun z ↦ gaussianKernel ℓ x z • u z) (torusVolume D L) :=
    integrableOn_univ.mp
      (((continuous_gaussianKernel_right ℓ x).smul u.continuous).continuousOn.integrableOn_compact
        (isCompact_periodicTorus D L))
  have hint_κ : Integrable (fun z ↦ gaussianKernel ℓ x z) (torusVolume D L) :=
    integrableOn_univ.mp
      ((continuous_gaussianKernel_right ℓ x).continuousOn.integrableOn_compact
        (isCompact_periodicTorus D L))
  rw [continuousSmooth_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hκpos.le)]
  have hint_le : ‖∫ z, gaussianKernel ℓ x z • u z ∂(torusVolume D L)‖ ≤
      ‖u‖ * kernelIntegral D L ℓ x := by
    calc
      ‖∫ z, gaussianKernel ℓ x z • u z ∂(torusVolume D L)‖
          ≤ ∫ z, ‖gaussianKernel ℓ x z • u z‖ ∂(torusVolume D L) :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ z, ‖u‖ * gaussianKernel ℓ x z ∂(torusVolume D L) := by
        refine integral_mono hint_u.norm (hint_κ.const_mul _) fun z ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg _ _ _), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (BoundedContinuousFunction.norm_coe_le_norm u z)
          (gaussianKernel_nonneg _ _ _)
      _ = ‖u‖ * kernelIntegral D L ℓ x := by
        rw [integral_const_mul, ← kernelIntegral_apply]
  calc
    (kernelIntegral D L ℓ x)⁻¹ * ‖∫ z, gaussianKernel ℓ x z • u z ∂(torusVolume D L)‖
        ≤ (kernelIntegral D L ℓ x)⁻¹ * (‖u‖ * kernelIntegral D L ℓ x) :=
      mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hκpos.le)
    _ = ‖u‖ := by field_simp [hκpos.ne']

/-- Unconditional worst-case oscillation bound for exact ($\varepsilon = 0$) SetConv
reconstruction against $\bar{u}_\ell(x)$. -/
theorem norm_normalizedSignalChannel_zero_sub_continuousSmooth_le_osc {D p N : ℕ}
    {L : Fin D → ℝ} [∀ i, Fact (0 < L i)] (hN : 0 < N) {M : ℝ} (ℓ : ℝ)
    {u : PeriodicTorus D L → EuclideanSpace ℝ (Fin p)}
    (hu : IsC2WithHessianBound D p L M u) (hM : 0 ≤ M)
    (c : Fin N → PeriodicTorus D L) (x : PeriodicTorus D L) :
    ‖normalizedSignalChannel ℓ 0 c u x - continuousSmooth D p L ℓ u x‖ ≤ oscConst D L M := by
  have hρ : 0 < densityChannel ℓ c x := densityChannel_pos hN ℓ c x
  have hsub : normalizedSignalChannel ℓ 0 c u x - continuousSmooth D p L ℓ u x =
      (densityChannel ℓ c x)⁻¹ •
        ∑ j : Fin N, gaussianKernel ℓ x (c j) • (u (c j) - continuousSmooth D p L ℓ u x) := by
    rw [normalizedSignalChannel_apply, add_zero, rawSignalChannel_apply]
    have hsum_sub :
        ∑ j : Fin N, gaussianKernel ℓ x (c j) • (u (c j) - continuousSmooth D p L ℓ u x) =
          (∑ j : Fin N, gaussianKernel ℓ x (c j) • u (c j)) -
            densityChannel ℓ c x • continuousSmooth D p L ℓ u x := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, densityChannel_apply]
    rw [hsum_sub, smul_sub, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
  have hsum_le :
      ‖∑ j : Fin N, gaussianKernel ℓ x (c j) • (u (c j) - continuousSmooth D p L ℓ u x)‖ ≤
        densityChannel ℓ c x * oscConst D L M := by
    calc
      ‖∑ j : Fin N, gaussianKernel ℓ x (c j) • (u (c j) - continuousSmooth D p L ℓ u x)‖
          ≤ ∑ j : Fin N,
              ‖gaussianKernel ℓ x (c j) • (u (c j) - continuousSmooth D p L ℓ u x)‖ :=
        norm_sum_le _ _
      _ = ∑ j : Fin N, gaussianKernel ℓ x (c j) * ‖u (c j) - continuousSmooth D p L ℓ u x‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg _ _ _)]
      _ ≤ ∑ j : Fin N, gaussianKernel ℓ x (c j) * oscConst D L M :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (norm_sub_continuousSmooth_le_osc hu hM x (c j))
            (gaussianKernel_nonneg _ _ _)
      _ = densityChannel ℓ c x * oscConst D L M := by
        rw [← Finset.sum_mul, densityChannel_apply]
  calc
    (densityChannel ℓ c x)⁻¹ *
        ‖∑ j : Fin N, gaussianKernel ℓ x (c j) • (u (c j) - continuousSmooth D p L ℓ u x)‖
        ≤ (densityChannel ℓ c x)⁻¹ * (densityChannel ℓ c x * oscConst D L M) :=
      mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hρ.le)
    _ = oscConst D L M := by field_simp [hρ.ne']

/-- Unconditional worst-case bound for regularized ($\varepsilon \ge 0$) SetConv reconstruction
against $\bar{u}_\ell(x)$. -/
theorem norm_normalizedSignalChannel_sub_continuousSmooth_le_osc_add_norm {D p N : ℕ}
    {L : Fin D → ℝ} [∀ i, Fact (0 < L i)] (hN : 0 < N) {M ε : ℝ} (ℓ : ℝ)
    {u : PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)}
    (hu : IsC2WithHessianBound D p L M u) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (c : Fin N → PeriodicTorus D L) (x : PeriodicTorus D L) :
    ‖normalizedSignalChannel ℓ ε c u x - continuousSmooth D p L ℓ u x‖ ≤
      oscConst D L M + ‖u‖ := by
  have hρ : 0 < densityChannel ℓ c x := densityChannel_pos hN ℓ c x
  have hden : 0 < densityChannel ℓ c x + ε := add_pos_of_pos_of_nonneg hρ hε
  have hsub : normalizedSignalChannel ℓ ε c u x - continuousSmooth D p L ℓ u x =
      (densityChannel ℓ c x + ε)⁻¹ •
        ((∑ j : Fin N, gaussianKernel ℓ x (c j) • (u (c j) - continuousSmooth D p L ℓ u x)) -
          ε • continuousSmooth D p L ℓ u x) := by
    rw [normalizedSignalChannel_apply, rawSignalChannel_apply]
    have hsum_sub :
        (∑ j : Fin N, gaussianKernel ℓ x (c j) • (u (c j) - continuousSmooth D p L ℓ u x)) -
            ε • continuousSmooth D p L ℓ u x =
          (∑ j : Fin N, gaussianKernel ℓ x (c j) • u (c j)) -
            (densityChannel ℓ c x + ε) • continuousSmooth D p L ℓ u x := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, densityChannel_apply, add_smul]
      abel
    rw [hsum_sub, smul_sub, smul_smul, inv_mul_cancel₀ hden.ne', one_smul]
  rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden.le)]
  have hterm1 :
      ‖∑ j : Fin N, gaussianKernel ℓ x (c j) • (u (c j) - continuousSmooth D p L ℓ u x)‖ ≤
        densityChannel ℓ c x * oscConst D L M := by
    calc
      ‖∑ j : Fin N, gaussianKernel ℓ x (c j) • (u (c j) - continuousSmooth D p L ℓ u x)‖
          ≤ ∑ j : Fin N,
              ‖gaussianKernel ℓ x (c j) • (u (c j) - continuousSmooth D p L ℓ u x)‖ :=
        norm_sum_le _ _
      _ = ∑ j : Fin N, gaussianKernel ℓ x (c j) * ‖u (c j) - continuousSmooth D p L ℓ u x‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg _ _ _)]
      _ ≤ ∑ j : Fin N, gaussianKernel ℓ x (c j) * oscConst D L M :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (norm_sub_continuousSmooth_le_osc hu hM x (c j))
            (gaussianKernel_nonneg _ _ _)
      _ = densityChannel ℓ c x * oscConst D L M := by
        rw [← Finset.sum_mul, densityChannel_apply]
  have hterm2 : ‖ε • continuousSmooth D p L ℓ u x‖ ≤ ε * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left (norm_continuousSmooth_le_norm ℓ u x) hε
  have hnum :
      ‖(∑ j : Fin N, gaussianKernel ℓ x (c j) • (u (c j) - continuousSmooth D p L ℓ u x)) -
          ε • continuousSmooth D p L ℓ u x‖ ≤
        (densityChannel ℓ c x + ε) * (oscConst D L M + ‖u‖) := by
    have htri := norm_sub_le
      (∑ j : Fin N, gaussianKernel ℓ x (c j) • (u (c j) - continuousSmooth D p L ℓ u x))
      (ε • continuousSmooth D p L ℓ u x)
    have hosc_nn : 0 ≤ oscConst D L M := oscConst_nonneg D L hM
    nlinarith [htri, hterm1, hterm2, norm_nonneg u]
  calc
    (densityChannel ℓ c x + ε)⁻¹ *
        ‖(∑ j : Fin N, gaussianKernel ℓ x (c j) • (u (c j) - continuousSmooth D p L ℓ u x)) -
            ε • continuousSmooth D p L ℓ u x‖
        ≤ (densityChannel ℓ c x + ε)⁻¹ *
            ((densityChannel ℓ c x + ε) * (oscConst D L M + ‖u‖)) :=
      mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hden.le)
    _ = oscConst D L M + ‖u‖ := by field_simp [hden.ne']

/-! ### Sharp all-bandwidth and repaired Proposition A.4 quadrature error bounds -/

private theorem quadrature_numerator_bound_small {D p N : ℕ} {L : Fin D → ℝ}
    [∀ i, Fact (0 < L i)] {M ℓ : ℝ} (hM : 0 ≤ M) (hℓ : 0 < ℓ)
    {u : PeriodicTorus D L → EuclideanSpace ℝ (Fin p)}
    (hu : IsC2WithHessianBound D p L M u)
    {c : Fin N → PeriodicTorus D L} {V : Fin N → Set (PeriodicTorus D L)}
    (hV : HasEqualVolumePartition D N L c V)
    (hδℓ : Metric.fillDistance (Set.range c) Set.univ ≤ ℓ / 2)
    (x : PeriodicTorus D L) :
    ‖(torusTotalVolume D L / (N : ℝ)) •
        (rawSignalChannel ℓ c u x - densityChannel ℓ c x • continuousSmooth D p L ℓ u x)‖ ≤
      (torusTotalVolume D L / (N : ℝ)) * densityChannel ℓ c x *
          (2 * lipConst D L M * Metric.fillDistance (Set.range c) Set.univ) +
        (2 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D * oscConst D L M) *
          (Metric.fillDistance (Set.range c) Set.univ / ℓ) * kernelIntegral D L ℓ 0 := by
  have hV' := (hasEqualVolumePartition_def D N L c V).mp hV
  rcases hV' with ⟨hmeas, hdisj, hcover, _, _, hvol⟩
  have : IsFiniteMeasure (torusVolume D L) := isFiniteMeasure_torusVolume D L
  have hδ : 0 ≤ Metric.fillDistance (Set.range c) Set.univ := Metric.fillDistance_nonneg _ _
  have hu_cont : Continuous u := continuous_of_isC2WithHessianBound' hu hM
  set ū : EuclideanSpace ℝ (Fin p) := continuousSmooth D p L ℓ u x
  have hint_diff : Integrable (fun y ↦ gaussianKernel ℓ x y • (u y - ū)) (torusVolume D L) :=
    integrableOn_univ.mp
      (((continuous_gaussianKernel_right ℓ x).smul (hu_cont.sub continuous_const)).continuousOn
        |>.integrableOn_compact (isCompact_periodicTorus D L))
  have hint_zero : ∫ y, gaussianKernel ℓ x y • (u y - ū) ∂(torusVolume D L) = 0 := by
    have h1 : Integrable (fun y ↦ gaussianKernel ℓ x y • u y) (torusVolume D L) :=
      integrableOn_univ.mp
        (((continuous_gaussianKernel_right ℓ x).smul hu_cont).continuousOn.integrableOn_compact
          (isCompact_periodicTorus D L))
    have h2 : Integrable (fun y ↦ gaussianKernel ℓ x y • ū) (torusVolume D L) :=
      integrableOn_univ.mp
        (((continuous_gaussianKernel_right ℓ x).smul continuous_const).continuousOn
          |>.integrableOn_compact (isCompact_periodicTorus D L))
    have hcongr : (fun y ↦ gaussianKernel ℓ x y • (u y - ū)) =
        fun y ↦ gaussianKernel ℓ x y • u y - gaussianKernel ℓ x y • ū := by
      funext y
      exact smul_sub (gaussianKernel ℓ x y) (u y) ū
    rw [hcongr, integral_sub h1 h2, integral_smul_const, ← kernelIntegral_apply]
    have hκpos : 0 < kernelIntegral D L ℓ x := kernelIntegral_pos D L ℓ x
    have hū_eq : kernelIntegral D L ℓ x • ū =
        ∫ y, gaussianKernel ℓ x y • u y ∂(torusVolume D L) := by
      dsimp only [ū]
      rw [continuousSmooth_apply, smul_smul, mul_inv_cancel₀ hκpos.ne', one_smul]
    rw [hū_eq, sub_self]
  have hsum_zero :
      ∑ j : Fin N, ∫ y in V j, gaussianKernel ℓ x y • (u y - ū) ∂(torusVolume D L) = 0 := by
    rw [← integral_torusVolume_eq_sum_partition hmeas hdisj hcover hint_diff, hint_zero]
  have hdecomp :
      (torusTotalVolume D L / (N : ℝ)) •
          (rawSignalChannel ℓ c u x - densityChannel ℓ c x • ū) =
        ∑ j : Fin N, ∫ y in V j,
          (gaussianKernel ℓ x (c j) • (u (c j) - u y) +
            (gaussianKernel ℓ x (c j) - gaussianKernel ℓ x y) • (u y - ū))
          ∂(torusVolume D L) := by
    have hsum1 : (torusTotalVolume D L / (N : ℝ)) •
        (rawSignalChannel ℓ c u x - densityChannel ℓ c x • ū) =
        ∑ j : Fin N, ∫ _ in V j,
          gaussianKernel ℓ x (c j) • (u (c j) - ū) ∂(torusVolume D L) := by
      rw [rawSignalChannel_apply, densityChannel_apply, Finset.sum_smul, ← Finset.sum_sub_distrib,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [setIntegral_const, hvol j, ← smul_sub]
    rw [hsum1, ← sub_zero (∑ j : Fin N, _), ← hsum_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_sub (integrableOn_const (hs := measure_ne_top _ _)) hint_diff.integrableOn]
    refine setIntegral_congr_fun (hmeas j) fun y _ ↦ ?_
    rw [smul_sub, sub_smul, smul_sub, smul_sub, smul_sub]
    abel
  have hint_κ2 : Integrable (fun y ↦ gaussianKernel (2 * ℓ) x y) (torusVolume D L) :=
    integrableOn_univ.mp
      ((continuous_gaussianKernel_right (2 * ℓ) x).continuousOn.integrableOn_compact
        (isCompact_periodicTorus D L))
  have hint_t1 : ∀ j : Fin N, IntegrableOn
      (fun y ↦ gaussianKernel ℓ x (c j) • (u (c j) - u y)) (V j) (torusVolume D L) := fun j ↦ by
    have hcont : Continuous (fun y ↦ gaussianKernel ℓ x (c j) • (u (c j) - u y)) :=
      (continuous_const.sub hu_cont).const_smul (gaussianKernel ℓ x (c j))
    exact (hcont.continuousOn.integrableOn_compact (isCompact_periodicTorus D L)).mono_set
      (Set.subset_univ _)
  have hint_t2 : ∀ j : Fin N, IntegrableOn
      (fun y ↦ (gaussianKernel ℓ x (c j) - gaussianKernel ℓ x y) • (u y - ū))
      (V j) (torusVolume D L) := fun j ↦ by
    have hcont : Continuous (fun y ↦
        (gaussianKernel ℓ x (c j) - gaussianKernel ℓ x y) • (u y - ū)) :=
      (continuous_const.sub (continuous_gaussianKernel_right ℓ x)).smul
        (hu_cont.sub continuous_const)
    exact (hcont.continuousOn.integrableOn_compact (isCompact_periodicTorus D L)).mono_set
      (Set.subset_univ _)
  rw [hdecomp]
  have hsplit :
      (∑ j : Fin N, ∫ y in V j,
          (gaussianKernel ℓ x (c j) • (u (c j) - u y) +
            (gaussianKernel ℓ x (c j) - gaussianKernel ℓ x y) • (u y - ū))
          ∂(torusVolume D L)) =
        (∑ j : Fin N, ∫ y in V j,
            gaussianKernel ℓ x (c j) • (u (c j) - u y) ∂(torusVolume D L)) +
          (∑ j : Fin N, ∫ y in V j,
            (gaussianKernel ℓ x (c j) - gaussianKernel ℓ x y) • (u y - ū) ∂(torusVolume D L)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ integral_add (hint_t1 j) (hint_t2 j)
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc
      ‖∑ j : Fin N, ∫ y in V j,
          gaussianKernel ℓ x (c j) • (u (c j) - u y) ∂(torusVolume D L)‖
          ≤ ∑ j : Fin N, ‖∫ y in V j,
              gaussianKernel ℓ x (c j) • (u (c j) - u y) ∂(torusVolume D L)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j : Fin N, ∫ y in V j,
            ‖gaussianKernel ℓ x (c j) • (u (c j) - u y)‖ ∂(torusVolume D L) :=
        Finset.sum_le_sum fun j _ ↦ norm_integral_le_integral_norm _
      _ ≤ ∑ j : Fin N, ∫ _ in V j,
            (gaussianKernel ℓ x (c j) *
              (2 * lipConst D L M * Metric.fillDistance (Set.range c) Set.univ))
            ∂(torusVolume D L) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine setIntegral_mono_on (hint_t1 j).norm
          (integrableOn_const (hs := measure_ne_top _ _)) (hmeas j) fun y hy ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg _ _ _)]
        refine mul_le_mul_of_nonneg_left ?_ (gaussianKernel_nonneg _ _ _)
        have hlip := norm_sub_le_lipschitz_of_isC2WithHessianBound hu hM (c j) y
        have hdy := dist_le_two_fillDistance_of_partition hV j hy
        have hlip_nn : 0 ≤ lipConst D L M := lipConst_nonneg D L hM
        rw [← lipConst_def] at hlip
        calc
          ‖u (c j) - u y‖ ≤ lipConst D L M * dist (c j) y := hlip
          _ ≤ lipConst D L M * (2 * Metric.fillDistance (Set.range c) Set.univ) :=
            mul_le_mul_of_nonneg_left hdy hlip_nn
          _ = 2 * lipConst D L M * Metric.fillDistance (Set.range c) Set.univ := by ring
      _ = (torusTotalVolume D L / (N : ℝ)) * densityChannel ℓ c x *
            (2 * lipConst D L M * Metric.fillDistance (Set.range c) Set.univ) := by
        simp_rw [setIntegral_const, smul_eq_mul, hvol]
        rw [densityChannel_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
  · calc
      ‖∑ j : Fin N, ∫ y in V j,
          (gaussianKernel ℓ x (c j) - gaussianKernel ℓ x y) • (u y - ū) ∂(torusVolume D L)‖
          ≤ ∑ j : Fin N, ‖∫ y in V j,
              (gaussianKernel ℓ x (c j) - gaussianKernel ℓ x y) • (u y - ū)
              ∂(torusVolume D L)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j : Fin N, ∫ y in V j,
            ‖(gaussianKernel ℓ x (c j) - gaussianKernel ℓ x y) • (u y - ū)‖
            ∂(torusVolume D L) :=
        Finset.sum_le_sum fun j _ ↦ norm_integral_le_integral_norm _
      _ ≤ ∑ j : Fin N, ∫ y in V j,
            ((2 * Real.exp (1 / 4 : ℝ)) *
              (Metric.fillDistance (Set.range c) Set.univ / ℓ) *
              oscConst D L M * gaussianKernel (2 * ℓ) x y)
            ∂(torusVolume D L) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine setIntegral_mono_on (hint_t2 j).norm (hint_κ2.integrableOn.const_mul _)
          (hmeas j) fun y hy ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        have hk := abs_gaussianKernel_sub_le hℓ hδℓ x y (c j)
          (dist_le_two_fillDistance_of_partition hV j hy)
        have hosc : ‖u y - ū‖ ≤ oscConst D L M :=
          norm_sub_continuousSmooth_le_osc (ℓ := ℓ) hu hM x y
        calc
          |gaussianKernel ℓ x (c j) - gaussianKernel ℓ x y| * ‖u y - ū‖
              ≤ ((2 * Real.exp (1 / 4 : ℝ)) *
                  (Metric.fillDistance (Set.range c) Set.univ / ℓ) *
                  gaussianKernel (2 * ℓ) x y) * oscConst D L M :=
            mul_le_mul hk hosc (norm_nonneg _)
              (mul_nonneg (by positivity) (gaussianKernel_nonneg _ _ _))
          _ = (2 * Real.exp (1 / 4 : ℝ)) *
                (Metric.fillDistance (Set.range c) Set.univ / ℓ) *
                oscConst D L M * gaussianKernel (2 * ℓ) x y := by ring
      _ = ((2 * Real.exp (1 / 4 : ℝ)) *
            (Metric.fillDistance (Set.range c) Set.univ / ℓ) * oscConst D L M) *
            ∑ j : Fin N, ∫ y in V j, gaussianKernel (2 * ℓ) x y ∂(torusVolume D L) := by
        simp_rw [integral_const_mul, ← Finset.mul_sum]
      _ = ((2 * Real.exp (1 / 4 : ℝ)) *
            (Metric.fillDistance (Set.range c) Set.univ / ℓ) * oscConst D L M) *
            kernelIntegral D L (2 * ℓ) 0 := by
        rw [← integral_torusVolume_eq_sum_partition hmeas hdisj hcover hint_κ2,
          ← kernelIntegral_apply, kernelIntegral_eq_zero]
      _ ≤ ((2 * Real.exp (1 / 4 : ℝ)) *
            (Metric.fillDistance (Set.range c) Set.univ / ℓ) * oscConst D L M) *
            ((2 : ℝ) ^ D * kernelIntegral D L ℓ 0) :=
        mul_le_mul_of_nonneg_left (kernelIntegral_two_mul_le D L hℓ)
          (mul_nonneg (by positivity) (oscConst_nonneg D L hM))
      _ = (2 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D * oscConst D L M) *
            (Metric.fillDistance (Set.range c) Set.univ / ℓ) * kernelIntegral D L ℓ 0 := by
        ring

/-- **All-bandwidth exact ($\varepsilon = 0$) quadrature error bound**: under Assumption 2.2,
for every bandwidth $\ell > 0$,
$$\|\hat{u}_{c_{\mathrm{ctx}}, 0}(x; u) - \bar{u}_\ell(x)\| \le
  \mathrm{quadKernelConst}(D, L, M) \cdot \frac{\delta(c_{\mathrm{ctx}})}{\ell} +
  2 \, \mathrm{lipConst}(D, L, M) \cdot \delta(c_{\mathrm{ctx}}).$$ -/
theorem quadrature_error_bound_zero_eps {D p N : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)]
    (hN : 0 < N) {M ℓ : ℝ} (hM : 0 ≤ M) (hℓ : 0 < ℓ)
    {u : PeriodicTorus D L → EuclideanSpace ℝ (Fin p)}
    (hu : IsC2WithHessianBound D p L M u)
    {c : Fin N → PeriodicTorus D L} {V : Fin N → Set (PeriodicTorus D L)}
    (hV : HasEqualVolumePartition D N L c V) (x : PeriodicTorus D L) :
    ‖normalizedSignalChannel ℓ 0 c u x - continuousSmooth D p L ℓ u x‖ ≤
      quadKernelConst D L M * (Metric.fillDistance (Set.range c) Set.univ / ℓ) +
        2 * lipConst D L M * Metric.fillDistance (Set.range c) Set.univ := by
  set δ : ℝ := Metric.fillDistance (Set.range c) Set.univ
  have hδ : 0 ≤ δ := Metric.fillDistance_nonneg _ _
  have hosc_nn : 0 ≤ oscConst D L M := oscConst_nonneg D L hM
  have hlip_nn : 0 ≤ lipConst D L M := lipConst_nonneg D L hM
  by_cases hsmall : δ / ℓ ≤ 1 / (4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D)
  · have h1 : (1 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := Real.one_le_exp (by norm_num)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
    have hden_ge : (2 : ℝ) ≤ 4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D := by nlinarith
    have hδℓ : δ ≤ ℓ / 2 := by
      have hdiv : δ / ℓ ≤ 1 / 2 := hsmall.trans (one_div_le_one_div_of_le (by norm_num) hden_ge)
      exact (div_le_iff₀ hℓ).mp hdiv |>.trans_eq (by ring)
    have hρ_lo := densityChannel_ge_half_kernelIntegral hℓ hV hsmall x
    have hnum := quadrature_numerator_bound_small hM hℓ hu hV hδℓ x
    have hvol_pos : 0 < torusTotalVolume D L / (N : ℝ) :=
      div_pos (torusTotalVolume_pos D L) (Nat.cast_pos.mpr hN)
    have hρ_pos : 0 < densityChannel ℓ c x := densityChannel_pos hN ℓ c x
    have hden_pos : 0 < (torusTotalVolume D L / (N : ℝ)) * densityChannel ℓ c x :=
      mul_pos hvol_pos hρ_pos
    have hκ_pos : 0 < kernelIntegral D L ℓ 0 := kernelIntegral_pos D L ℓ 0
    have heq : normalizedSignalChannel ℓ 0 c u x - continuousSmooth D p L ℓ u x =
        ((torusTotalVolume D L / (N : ℝ)) * densityChannel ℓ c x)⁻¹ •
          ((torusTotalVolume D L / (N : ℝ)) •
            (rawSignalChannel ℓ c u x -
              densityChannel ℓ c x • continuousSmooth D p L ℓ u x)) := by
      have hne1 : torusTotalVolume D L / (N : ℝ) ≠ 0 := hvol_pos.ne'
      have hne2 : densityChannel ℓ c x ≠ 0 := hρ_pos.ne'
      have hinv1 : ((torusTotalVolume D L / (N : ℝ)) * densityChannel ℓ c x)⁻¹ *
          (torusTotalVolume D L / (N : ℝ)) = (densityChannel ℓ c x)⁻¹ := by
        field_simp [hne1, hne2, (torusTotalVolume_pos D L).ne']
      rw [normalizedSignalChannel_apply, add_zero, smul_smul, hinv1, smul_sub, smul_smul,
        inv_mul_cancel₀ hne2, one_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le)]
    calc
      ((torusTotalVolume D L / (N : ℝ)) * densityChannel ℓ c x)⁻¹ *
          ‖(torusTotalVolume D L / (N : ℝ)) •
            (rawSignalChannel ℓ c u x -
              densityChannel ℓ c x • continuousSmooth D p L ℓ u x)‖
          ≤ ((torusTotalVolume D L / (N : ℝ)) * densityChannel ℓ c x)⁻¹ *
              ((torusTotalVolume D L / (N : ℝ)) * densityChannel ℓ c x *
                  (2 * lipConst D L M * δ) +
                (2 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D * oscConst D L M) *
                  (δ / ℓ) * kernelIntegral D L ℓ 0) :=
        mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hden_pos.le)
      _ = 2 * lipConst D L M * δ +
            ((torusTotalVolume D L / (N : ℝ)) * densityChannel ℓ c x)⁻¹ *
              ((2 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D * oscConst D L M) *
                (δ / ℓ) * kernelIntegral D L ℓ 0) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul]
      _ ≤ 2 * lipConst D L M * δ +
            ((1 / 2 : ℝ) * kernelIntegral D L ℓ 0)⁻¹ *
              ((2 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D * oscConst D L M) *
                (δ / ℓ) * kernelIntegral D L ℓ 0) := by
        refine add_le_add le_rfl ?_
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact inv_anti₀ (by positivity) hρ_lo
      _ = quadKernelConst D L M * (δ / ℓ) + 2 * lipConst D L M * δ := by
        rw [quadKernelConst_def]
        field_simp [hκ_pos.ne']
        ring
  · push Not at hsmall
    have htriv := norm_normalizedSignalChannel_zero_sub_continuousSmooth_le_osc hN ℓ hu hM c x
    have h1 : (1 : ℝ) ≤ (4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D) * (δ / ℓ) := by
      have hpos : (0 : ℝ) < 4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D := by positivity
      have hlt := (div_lt_iff₀ hpos).mp hsmall
      linarith
    have hmul : oscConst D L M ≤ quadKernelConst D L M * (δ / ℓ) := by
      rw [quadKernelConst_def]
      calc
        oscConst D L M = oscConst D L M * 1 := (mul_one _).symm
        _ ≤ oscConst D L M * ((4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D) * (δ / ℓ)) :=
          mul_le_mul_of_nonneg_left h1 hosc_nn
        _ = 4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D * oscConst D L M * (δ / ℓ) := by ring
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlip_nn) hδ]

/-- **All-bandwidth regularized ($\varepsilon \ge 0$) quadrature error bound**: under
Assumption 2.2, for every bandwidth $\ell > 0$ and regularization $\varepsilon \ge 0$,
$$\|\hat{u}_{c_{\mathrm{ctx}}, \varepsilon}(x; u) - \bar{u}_\ell(x)\| \le
  4 e^{1/4} 2^D (\mathrm{oscConst}(D, L, M) + U) \frac{\delta(c_{\mathrm{ctx}})}{\ell} +
  2 \, \mathrm{lipConst}(D, L, M) \, \delta(c_{\mathrm{ctx}}) +
  \frac{2 \varepsilon U}{(N / |\Omega|) \bar{\kappa}_\ell(0)}.$$ -/
theorem quadrature_error_bound_regularized {D p N : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)]
    (hN : 0 < N) {M U ℓ ε : ℝ} (hM : 0 ≤ M) (hU : 0 ≤ U) (hℓ : 0 < ℓ) (hε : 0 ≤ ε)
    {u : PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)}
    (hu : IsC2WithHessianBound D p L M u) (hu_norm : ‖u‖ ≤ U)
    {c : Fin N → PeriodicTorus D L} {V : Fin N → Set (PeriodicTorus D L)}
    (hV : HasEqualVolumePartition D N L c V) (x : PeriodicTorus D L) :
    ‖normalizedSignalChannel ℓ ε c u x - continuousSmooth D p L ℓ u x‖ ≤
      (4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D * (oscConst D L M + U)) *
          (Metric.fillDistance (Set.range c) Set.univ / ℓ) +
        2 * lipConst D L M * Metric.fillDistance (Set.range c) Set.univ +
        2 * ε * U / ((N : ℝ) / torusTotalVolume D L * kernelIntegral D L ℓ 0) := by
  set δ : ℝ := Metric.fillDistance (Set.range c) Set.univ
  have hδ : 0 ≤ δ := Metric.fillDistance_nonneg _ _
  have hosc_nn : 0 ≤ oscConst D L M := oscConst_nonneg D L hM
  have hlip_nn : 0 ≤ lipConst D L M := lipConst_nonneg D L hM
  have hκ_pos : 0 < kernelIntegral D L ℓ 0 := kernelIntegral_pos D L ℓ 0
  have hvol_pos : 0 < torusTotalVolume D L := torusTotalVolume_pos D L
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  by_cases hsmall : δ / ℓ ≤ 1 / (4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D)
  · have h1 : (1 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := Real.one_le_exp (by norm_num)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
    have hden_ge : (2 : ℝ) ≤ 4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D := by nlinarith
    have hδℓ : δ ≤ ℓ / 2 := by
      have hdiv : δ / ℓ ≤ 1 / 2 := hsmall.trans (one_div_le_one_div_of_le (by norm_num) hden_ge)
      exact (div_le_iff₀ hℓ).mp hdiv |>.trans_eq (by ring)
    have hρ_lo := densityChannel_ge_half_kernelIntegral hℓ hV hsmall x
    have hnum0 := quadrature_numerator_bound_small hM hℓ hu hV hδℓ x
    have hvolN_pos : 0 < torusTotalVolume D L / (N : ℝ) := div_pos hvol_pos hN_pos
    have hρ_pos : 0 < densityChannel ℓ c x := densityChannel_pos hN ℓ c x
    have hρe_pos : 0 < densityChannel ℓ c x + ε := add_pos_of_pos_of_nonneg hρ_pos hε
    have hden_pos : 0 < (torusTotalVolume D L / (N : ℝ)) * (densityChannel ℓ c x + ε) :=
      mul_pos hvolN_pos hρe_pos
    have hden_lo : (1 / 2 : ℝ) * kernelIntegral D L ℓ 0 ≤
        (torusTotalVolume D L / (N : ℝ)) * (densityChannel ℓ c x + ε) := by
      nlinarith [mul_nonneg hvolN_pos.le hε]
    have heq : normalizedSignalChannel ℓ ε c u x - continuousSmooth D p L ℓ u x =
        ((torusTotalVolume D L / (N : ℝ)) * (densityChannel ℓ c x + ε))⁻¹ •
          ((torusTotalVolume D L / (N : ℝ)) •
              (rawSignalChannel ℓ c u x -
                densityChannel ℓ c x • continuousSmooth D p L ℓ u x) -
            ((torusTotalVolume D L / (N : ℝ)) * ε) • continuousSmooth D p L ℓ u x) := by
      have hne1 : torusTotalVolume D L / (N : ℝ) ≠ 0 := hvolN_pos.ne'
      have hne2 : densityChannel ℓ c x + ε ≠ 0 := hρe_pos.ne'
      have hinv1 : ((torusTotalVolume D L / (N : ℝ)) * (densityChannel ℓ c x + ε))⁻¹ *
          (torusTotalVolume D L / (N : ℝ)) = (densityChannel ℓ c x + ε)⁻¹ := by
        field_simp [hne1, hne2]
      have hinv2 : ((torusTotalVolume D L / (N : ℝ)) * (densityChannel ℓ c x + ε))⁻¹ *
          ((torusTotalVolume D L / (N : ℝ)) * ε) = (densityChannel ℓ c x + ε)⁻¹ * ε := by
        rw [← mul_assoc, hinv1]
      rw [normalizedSignalChannel_apply, smul_sub, smul_smul, hinv1, smul_sub, smul_smul,
        smul_smul, hinv2, sub_sub, ← add_smul, ← mul_add, inv_mul_cancel₀ hne2, one_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le)]
    have heps_term : ‖((torusTotalVolume D L / (N : ℝ)) * ε) • continuousSmooth D p L ℓ u x‖ ≤
        (torusTotalVolume D L / (N : ℝ)) * ε * U := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hvolN_pos.le hε)]
      exact mul_le_mul_of_nonneg_left
        ((norm_continuousSmooth_le_norm ℓ u x).trans hu_norm) (mul_nonneg hvolN_pos.le hε)
    have htri := (norm_sub_le _ _).trans (add_le_add hnum0 heps_term)
    have hratio : ((torusTotalVolume D L / (N : ℝ)) * (densityChannel ℓ c x + ε))⁻¹ *
        ((torusTotalVolume D L / (N : ℝ)) * densityChannel ℓ c x) ≤ 1 := by
      rw [inv_mul_le_one₀ hden_pos]
      nlinarith [mul_nonneg hvolN_pos.le hε]
    calc
      ((torusTotalVolume D L / (N : ℝ)) * (densityChannel ℓ c x + ε))⁻¹ *
          ‖(torusTotalVolume D L / (N : ℝ)) •
              (rawSignalChannel ℓ c u x -
                densityChannel ℓ c x • continuousSmooth D p L ℓ u x) -
            ((torusTotalVolume D L / (N : ℝ)) * ε) • continuousSmooth D p L ℓ u x‖
          ≤ ((torusTotalVolume D L / (N : ℝ)) * (densityChannel ℓ c x + ε))⁻¹ *
              (((torusTotalVolume D L / (N : ℝ)) * densityChannel ℓ c x *
                    (2 * lipConst D L M * δ) +
                  (2 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D * oscConst D L M) *
                    (δ / ℓ) * kernelIntegral D L ℓ 0) +
                (torusTotalVolume D L / (N : ℝ)) * ε * U) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hden_pos.le)
      _ = (((torusTotalVolume D L / (N : ℝ)) * (densityChannel ℓ c x + ε))⁻¹ *
              ((torusTotalVolume D L / (N : ℝ)) * densityChannel ℓ c x)) *
              (2 * lipConst D L M * δ) +
            ((torusTotalVolume D L / (N : ℝ)) * (densityChannel ℓ c x + ε))⁻¹ *
              ((2 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D * oscConst D L M) *
                (δ / ℓ) * kernelIntegral D L ℓ 0) +
            ((torusTotalVolume D L / (N : ℝ)) * (densityChannel ℓ c x + ε))⁻¹ *
              ((torusTotalVolume D L / (N : ℝ)) * ε * U) := by ring
      _ ≤ 1 * (2 * lipConst D L M * δ) +
            ((1 / 2 : ℝ) * kernelIntegral D L ℓ 0)⁻¹ *
              ((2 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D * oscConst D L M) *
                (δ / ℓ) * kernelIntegral D L ℓ 0) +
            ((1 / 2 : ℝ) * kernelIntegral D L ℓ 0)⁻¹ *
              ((torusTotalVolume D L / (N : ℝ)) * ε * U) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_right hratio (by positivity)
        · exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hden_lo) (by positivity)
        · exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hden_lo) (by positivity)
      _ = (4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D * oscConst D L M) * (δ / ℓ) +
            2 * lipConst D L M * δ +
            2 * ε * U / ((N : ℝ) / torusTotalVolume D L * kernelIntegral D L ℓ 0) := by
        field_simp [hκ_pos.ne', hvol_pos.ne', hN_pos.ne']
        ring
      _ ≤ (4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D * (oscConst D L M + U)) * (δ / ℓ) +
            2 * lipConst D L M * δ +
            2 * ε * U / ((N : ℝ) / torusTotalVolume D L * kernelIntegral D L ℓ 0) := by
        have hextra : 0 ≤ (4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D * U) * (δ / ℓ) := by positivity
        linarith
  · push Not at hsmall
    have htriv :=
      (norm_normalizedSignalChannel_sub_continuousSmooth_le_osc_add_norm hN ℓ hu hM hε c x).trans
        (add_le_add le_rfl hu_norm)
    have h1 : (1 : ℝ) ≤ (4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D) * (δ / ℓ) := by
      have hpos : (0 : ℝ) < 4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D := by positivity
      have hlt := (div_lt_iff₀ hpos).mp hsmall
      linarith
    have hmul : oscConst D L M + U ≤
        (4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D * (oscConst D L M + U)) * (δ / ℓ) := by
      calc
        oscConst D L M + U = (oscConst D L M + U) * 1 := (mul_one _).symm
        _ ≤ (oscConst D L M + U) * ((4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D) * (δ / ℓ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D * (oscConst D L M + U)) * (δ / ℓ) := by ring
    have heps_nn : 0 ≤ 2 * ε * U / ((N : ℝ) / torusTotalVolume D L * kernelIntegral D L ℓ 0) := by
      positivity
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlip_nn) hδ]

/-- **Repaired Proposition A.4 (`prop:quadrature`)**: under Assumption 2.2, for any bounded
bandwidth $0 < \ell \le \ell_0$ and regularization $\varepsilon \ge 0$ satisfying
$\varepsilon \le (\delta(c_{\mathrm{ctx}}) / \ell) (N / |\Omega|) \bar{\kappa}_\ell(0)$,
$$\|\hat{u}_{c_{\mathrm{ctx}}, \varepsilon}(x; u) - \bar{u}_\ell(x)\| \le
  C(D, L, M, U, \ell_0) \cdot \frac{\delta(c_{\mathrm{ctx}})}{\ell},$$
with a constant independent of $N$, $\ell \in (0, \ell_0]$, and $c_{\mathrm{ctx}}$. -/
theorem prop_quadrature_bounded_bandwidth {D p N : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)]
    (hN : 0 < N) {M U ℓ₀ ℓ ε : ℝ} (hM : 0 ≤ M) (hU : 0 ≤ U) (hℓ : 0 < ℓ) (hℓle : ℓ ≤ ℓ₀)
    (hε : 0 ≤ ε)
    {c : Fin N → PeriodicTorus D L}
    (hε_small : ε ≤ (Metric.fillDistance (Set.range c) Set.univ / ℓ) *
      ((N : ℝ) / torusTotalVolume D L * kernelIntegral D L ℓ 0))
    {u : PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)}
    (hu : IsC2WithHessianBound D p L M u) (hu_norm : ‖u‖ ≤ U)
    {V : Fin N → Set (PeriodicTorus D L)}
    (hV : HasEqualVolumePartition D N L c V) (x : PeriodicTorus D L) :
    ‖normalizedSignalChannel ℓ ε c u x - continuousSmooth D p L ℓ u x‖ ≤
      (4 * Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ D * (oscConst D L M + U) +
          2 * ℓ₀ * lipConst D L M + 2 * U) *
        (Metric.fillDistance (Set.range c) Set.univ / ℓ) := by
  set δ : ℝ := Metric.fillDistance (Set.range c) Set.univ
  have hδ : 0 ≤ δ := Metric.fillDistance_nonneg _ _
  have hbase := quadrature_error_bound_regularized hN hM hU hℓ hε hu hu_norm hV x
  have hlip_nn : 0 ≤ lipConst D L M := lipConst_nonneg D L hM
  have hterm2 : 2 * lipConst D L M * δ ≤ (2 * ℓ₀ * lipConst D L M) * (δ / ℓ) := by
    have hδ_le : δ ≤ ℓ₀ * (δ / ℓ) := by
      have : δ = ℓ * (δ / ℓ) := by field_simp [hℓ.ne']
      conv_lhs => rw [this]
      exact mul_le_mul_of_nonneg_right hℓle (div_nonneg hδ hℓ.le)
    calc
      2 * lipConst D L M * δ
          ≤ 2 * lipConst D L M * (ℓ₀ * (δ / ℓ)) :=
        mul_le_mul_of_nonneg_left hδ_le (by positivity)
      _ = (2 * ℓ₀ * lipConst D L M) * (δ / ℓ) := by ring
  have hden_pos : 0 < (N : ℝ) / torusTotalVolume D L * kernelIntegral D L ℓ 0 :=
    mul_pos (div_pos (Nat.cast_pos.mpr hN) (torusTotalVolume_pos D L))
      (kernelIntegral_pos D L ℓ 0)
  have hterm3 : 2 * ε * U / ((N : ℝ) / torusTotalVolume D L * kernelIntegral D L ℓ 0) ≤
      (2 * U) * (δ / ℓ) := by
    rw [div_le_iff₀ hden_pos]
    calc
      2 * ε * U = (2 * U) * ε := by ring
      _ ≤ (2 * U) * ((δ / ℓ) * ((N : ℝ) / torusTotalVolume D L * kernelIntegral D L ℓ 0)) :=
        mul_le_mul_of_nonneg_left hε_small (by positivity)
      _ = 2 * U * (δ / ℓ) * ((N : ℝ) / torusTotalVolume D L * kernelIntegral D L ℓ 0) := by ring
  linarith

end Papers.arxiv_2609_35531
