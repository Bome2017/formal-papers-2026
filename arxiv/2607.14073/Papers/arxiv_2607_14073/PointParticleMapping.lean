module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Jangid, Soumyabrata Saha, Kapil
   Sharma, Jitendra Kethepalli, Benjamin Guiselin, Jacopo De Nardis, Tridib Sadhu, "An exactly
   solvable macroscopic fluctuation theory of single-file diffusion", arXiv:2607.14073 (v1),
   https://arxiv.org/abs/2607.14073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14073.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Point-Particle Canonical Mapping for Extended Brownian Hard Rods

Free-volume coordinate transformation, Jacobian and temporal velocity identities, fluctuating
hydrodynamics mapping, canonical transformation of the MSRJD action and initial free energy,
and observable correspondences mapping extended Brownian hard rods (BHR) to point particles.

## Main declarations

- `freeVolumeCoord`, `invFreeVolumeCoord`, `erratum_line120_inf_upper_limit_counterexample`:
  forward/inverse coordinate diffeomorphisms and divergence of the printed $\infty$ limit.
- `hasDerivAt_intervalIntegral_left_param`, `tracerRank_implies_flux_at_tracer`,
  `hasDerivAt_freeVolumeCoord_time`: velocity identity $\partial_s X = a J_\rho$.
- `hardRodCurrent`, `pointParticleCurrent`, `hardRodCurrent_eq_pointParticleCurrent_div`,
  `continuity_changeOfVar_hasDerivAt`: fluctuating current and continuity transformation.
- `canonicalResponseField`, `invResponseField`, `hamiltonianDensity_changeOfVar`,
  `integral_kineticIntegrand_changeOfVar`, `initialFreeEnergyIntegrand_changeOfVar`: canonical
  transformation of the MSRJD action and initial free energy.
- `integratedCurrent_pointParticle_eq_localHeight`, `isTracerPosition_pointParticle_iff`,
  `localHeight_pointParticle_eq`: observable correspondences under the mapping.

## Source correspondence

- `arXiv:2607.14073v1` (`letter.tex`, Eqs. (5)–(9), lines 120, 200; `supplement.tex`, Secs. 1, 3.a).

## Formalization notes

- `letter.tex` line 120 (`arXiv:2607.14073v1`): prints upper limit $\infty$ instead of $X$;
  see `erratum_line120_inf_upper_limit_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14073

open MeasureTheory Set Filter Topology Real
open scoped Interval

/-! ## Free-Volume Coordinate Map, Jacobians & Inverse -/

/-- Free-volume coordinate $X(x, s) = x - a \int_{\mathfrak{z}(s)}^x \rho(y, s)\,\mathrm{d}y$
centered on the tracer trajectory $\mathfrak{z}(s)$ (`letter.tex`, Eq. (9a)). -/
def freeVolumeCoord (a : ℝ) (ρ : ℝ → ℝ → ℝ) (z : ℝ → ℝ) (x s : ℝ) : ℝ :=
  x - a * ∫ y in z s..x, ρ y s

theorem freeVolumeCoord_def (a : ℝ) (ρ : ℝ → ℝ → ℝ) (z : ℝ → ℝ) (x s : ℝ) :
    freeVolumeCoord a ρ z x s = x - a * ∫ y in z s..x, ρ y s := by rw [freeVolumeCoord]

@[simp] theorem freeVolumeCoord_self (a : ℝ) (ρ : ℝ → ℝ → ℝ) (z : ℝ → ℝ) (s : ℝ) :
    freeVolumeCoord a ρ z (z s) s = z s := by simp [freeVolumeCoord_def]

@[simp] theorem freeVolumeCoord_zero_left (ρ : ℝ → ℝ → ℝ) (z : ℝ → ℝ) (x s : ℝ) :
    freeVolumeCoord 0 ρ z x s = x := by simp [freeVolumeCoord_def]

/-- Inverse free-volume coordinate $x(X, s) = X + a \int_{\mathfrak{z}(s)}^X r(Y, s)\,\mathrm{d}Y$
with finite upper limit $X$ (`letter.tex`, line 120 repaired). -/
def invFreeVolumeCoord (a : ℝ) (r : ℝ → ℝ → ℝ) (z : ℝ → ℝ) (X s : ℝ) : ℝ :=
  X + a * ∫ Y in z s..X, r Y s

theorem invFreeVolumeCoord_def (a : ℝ) (r : ℝ → ℝ → ℝ) (z : ℝ → ℝ) (X s : ℝ) :
    invFreeVolumeCoord a r z X s = X + a * ∫ Y in z s..X, r Y s := by rw [invFreeVolumeCoord]

@[simp] theorem invFreeVolumeCoord_self (a : ℝ) (r : ℝ → ℝ → ℝ) (z : ℝ → ℝ) (s : ℝ) :
    invFreeVolumeCoord a r z (z s) s = z s := by simp [invFreeVolumeCoord_def]

@[simp] theorem invFreeVolumeCoord_zero_left (r : ℝ → ℝ → ℝ) (z : ℝ → ℝ) (X s : ℝ) :
    invFreeVolumeCoord 0 r z X s = X := by simp [invFreeVolumeCoord_def]

/-- Spatial derivative $\partial_x X(x, s) = 1 - a \rho(x, s)$ (`supplement.tex`, Eq. (2)). -/
theorem hasDerivAt_freeVolumeCoord {a : ℝ} {ρ : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {x s : ℝ}
    (hρ : Continuous fun y => ρ y s) :
    HasDerivAt (fun y => freeVolumeCoord a ρ z y s) (1 - a * ρ x s) x := by
  have hint := intervalIntegral.integral_hasDerivAt_right
    (hρ.intervalIntegrable (z s) x) (hρ.stronglyMeasurableAtFilter volume (𝓝 x)) hρ.continuousAt
  exact ((hasDerivAt_id x).sub (hint.const_mul a)).congr_of_eventuallyEq
    (Eventually.of_forall fun y => freeVolumeCoord_def a ρ z y s)

/-- Spatial derivative $\partial_X x(X, s) = 1 + a r(X, s)$ (`supplement.tex`, Eq. (4)). -/
theorem hasDerivAt_invFreeVolumeCoord {a : ℝ} {r : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {X s : ℝ}
    (hr : Continuous fun Y => r Y s) :
    HasDerivAt (fun Y => invFreeVolumeCoord a r z Y s) (1 + a * r X s) X := by
  have hint := intervalIntegral.integral_hasDerivAt_right
    (hr.intervalIntegrable (z s) X) (hr.stronglyMeasurableAtFilter volume (𝓝 X)) hr.continuousAt
  exact ((hasDerivAt_id X).add (hint.const_mul a)).congr_of_eventuallyEq
    (Eventually.of_forall fun Y => invFreeVolumeCoord_def a r z Y s)

/-- Strict monotonicity of the free-volume coordinate when $1 - a \rho(y, s) > 0$. -/
theorem strictMono_freeVolumeCoord {a : ℝ} {ρ : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {s : ℝ}
    (hρ : Continuous fun y => ρ y s) (hpos : ∀ y, 0 < 1 - a * ρ y s) :
    StrictMono (fun x => freeVolumeCoord a ρ z x s) :=
  strictMono_of_deriv_pos fun x => (hasDerivAt_freeVolumeCoord hρ).deriv ▸ hpos x

/-- Strict monotonicity of the inverse free-volume coordinate when $1 + a r(Y, s) > 0$. -/
theorem strictMono_invFreeVolumeCoord {a : ℝ} {r : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {s : ℝ}
    (hr : Continuous fun Y => r Y s) (hpos : ∀ Y, 0 < 1 + a * r Y s) :
    StrictMono (fun X => invFreeVolumeCoord a r z X s) :=
  strictMono_of_deriv_pos fun X => (hasDerivAt_invFreeVolumeCoord hr).deriv ▸ hpos X

/-- Particle-number preservation $\int_{\mathfrak{z}(s)}^{X(x,s)} r(X',s)\,\mathrm{d}X' =
\int_{\mathfrak{z}(s)}^x \rho(y,s)\,\mathrm{d}y$ under $r(X(y,s), s) = \rho(y,s)/(1-a\rho(y,s))$.
-/
theorem integral_renormDensity_freeVolumeCoord {a : ℝ} {ρ r : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {x s : ℝ}
    (hρ : Continuous fun y => ρ y s) (hr : Continuous fun Y => r Y s)
    (hne : ∀ y, 1 - a * ρ y s ≠ 0)
    (hrel : ∀ y, r (freeVolumeCoord a ρ z y s) s = renormDensity a (ρ y s)) :
    (∫ X in z s..freeVolumeCoord a ρ z x s, r X s) = ∫ y in z s..x, ρ y s := by
  have hcov := intervalIntegral.integral_comp_mul_deriv
    (fun y _ => hasDerivAt_freeVolumeCoord (a := a) (z := z) (s := s) hρ)
    (continuous_const.sub (continuous_const.mul hρ)).continuousOn hr (a := z s) (b := x)
  rw [freeVolumeCoord_self] at hcov; rw [← hcov]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [Function.comp_apply, hrel y, renormDensity_def]; exact div_mul_cancel₀ _ (hne y)

/-- Left inverse property $x(X(x, s), s) = x$ of the free-volume coordinate maps. -/
theorem invFreeVolumeCoord_freeVolumeCoord {a : ℝ} {ρ r : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {x s : ℝ}
    (hρ : Continuous fun y => ρ y s) (hr : Continuous fun Y => r Y s)
    (hne : ∀ y, 1 - a * ρ y s ≠ 0)
    (hrel : ∀ y, r (freeVolumeCoord a ρ z y s) s = renormDensity a (ρ y s)) :
    invFreeVolumeCoord a r z (freeVolumeCoord a ρ z x s) s = x := by
  rw [invFreeVolumeCoord_def, integral_renormDensity_freeVolumeCoord hρ hr hne hrel,
    freeVolumeCoord_def]; ring

/-- Dual particle-number preservation $\int_{\mathfrak{z}(s)}^{x(X,s)} \rho(y,s)\,\mathrm{d}y =
\int_{\mathfrak{z}(s)}^X r(Y,s)\,\mathrm{d}Y$ under $\rho(x(Y,s), s) = r(Y,s)/(1+ar(Y,s))$. -/
theorem integral_invRenormDensity_invFreeVolumeCoord {a : ℝ} {ρ r : ℝ → ℝ → ℝ} {z : ℝ → ℝ}
    {X s : ℝ} (hr : Continuous fun Y => r Y s) (hρ : Continuous fun y => ρ y s)
    (hne : ∀ Y, 1 + a * r Y s ≠ 0)
    (hrel : ∀ Y, ρ (invFreeVolumeCoord a r z Y s) s = invRenormDensity a (r Y s)) :
    (∫ y in z s..invFreeVolumeCoord a r z X s, ρ y s) = ∫ Y in z s..X, r Y s := by
  have hcov := intervalIntegral.integral_comp_mul_deriv
    (fun Y _ => hasDerivAt_invFreeVolumeCoord (a := a) (z := z) (s := s) hr)
    (continuous_const.add (continuous_const.mul hr)).continuousOn hρ (a := z s) (b := X)
  rw [invFreeVolumeCoord_self] at hcov; rw [← hcov]
  refine intervalIntegral.integral_congr fun Y _ => ?_
  simp only [Function.comp_apply, hrel Y, invRenormDensity_def]; exact div_mul_cancel₀ _ (hne Y)

/-- Right inverse property $X(x(X, s), s) = X$ of the free-volume coordinate maps. -/
theorem freeVolumeCoord_invFreeVolumeCoord {a : ℝ} {ρ r : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {X s : ℝ}
    (hr : Continuous fun Y => r Y s) (hρ : Continuous fun y => ρ y s)
    (hne : ∀ Y, 1 + a * r Y s ≠ 0)
    (hrel : ∀ Y, ρ (invFreeVolumeCoord a r z Y s) s = invRenormDensity a (r Y s)) :
    freeVolumeCoord a ρ z (invFreeVolumeCoord a r z X s) s = X := by
  rw [freeVolumeCoord_def, integral_invRenormDensity_invFreeVolumeCoord hr hρ hne hrel,
    invFreeVolumeCoord_def]; ring

/-- Counterexample for `letter.tex` line 120 (`arXiv:2607.14073v1`): for $r(X', s) = 1/3$ and
$a = 1$ ($\rho = 1/4$), the printed formula with upper limit $\infty$ diverges to $+\infty$ and
fails to invert $X = 3$, whereas `invFreeVolumeCoord` yields $4$ with $X(4, 0) = 3$. -/
theorem erratum_line120_inf_upper_limit_counterexample :
    let a : ℝ := 1
    let r : ℝ → ℝ → ℝ := fun _ _ => 1 / 3
    let ρ : ℝ → ℝ → ℝ := fun _ _ => invRenormDensity 1 (1 / 3)
    let z : ℝ → ℝ := fun _ => 0
    ¬ IntegrableOn (fun X' => r X' 0) (Ioi (z 0)) ∧
      Tendsto (fun R => ∫ X' in z 0..R, r X' 0) atTop atTop ∧
      (3 : ℝ) + a * (∫ X' in Ioi (z 0), r X' 0) ≠ invFreeVolumeCoord a r z 3 0 ∧
      freeVolumeCoord a ρ z (invFreeVolumeCoord a r z 3 0) 0 = 3 := by
  intro a r ρ z
  have hnot : ¬ IntegrableOn (fun X' : ℝ => (1 / 3 : ℝ)) (Ioi (0 : ℝ)) := fun h => by
    rcases (integrableOn_const_iff (C := (1 / 3 : ℝ)) (s := Ioi (0 : ℝ))).mp h with h | h <;>
      simp [Real.volume_Ioi] at h
  have htend : Tendsto (fun R : ℝ => ∫ X' in (0 : ℝ)..R, (1 / 3 : ℝ)) atTop atTop :=
    (show (fun R : ℝ => ∫ X' in (0 : ℝ)..R, (1 / 3 : ℝ)) = fun R => (1 / 3 : ℝ) * R from
      funext fun R => by simp [mul_comm]) ▸ tendsto_id.const_mul_atTop (by positivity)
  have hinv : invFreeVolumeCoord a r z 3 0 = 4 := by
    rw [invFreeVolumeCoord_def]; simp [a, r, z]; norm_num
  have hprinted : (3 : ℝ) + a * (∫ X' in Ioi (z 0), r X' 0) = 3 := by
    dsimp [a, r, z]; rw [integral_undef hnot]; ring
  have hok : freeVolumeCoord a ρ z (invFreeVolumeCoord a r z 3 0) 0 = 3 := by
    rw [hinv, freeVolumeCoord_def]; simp [a, ρ, z, invRenormDensity_def]; norm_num
  refine ⟨hnot, htend, ?_, hok⟩; rw [hprinted, hinv]; norm_num

/-! ## Temporal Derivative Identity & Hydrodynamic Mapping -/

/-- Leibniz differentiation of an interval integral with a moving lower endpoint
$s \mapsto \int_{z(s)}^x \rho(y, s)\,\mathrm{d}y$. -/
theorem hasDerivAt_intervalIntegral_left_param {z : ℝ → ℝ} {ρ dtρ : ℝ → ℝ → ℝ}
    {x s₀ z' : ℝ} (hz : HasDerivAt z z' s₀)
    (hρ_cont : Continuous (fun p : ℝ × ℝ => ρ p.1 p.2))
    (hdt_cont : Continuous (fun p : ℝ × ℝ => dtρ p.1 p.2))
    (hdt : ∀ y t, HasDerivAt (fun s => ρ y s) (dtρ y t) t) :
    HasDerivAt (fun s => ∫ y in z s..x, ρ y s)
      (-z' * ρ (z s₀) s₀ + ∫ y in z s₀..x, dtρ y s₀) s₀ := by
  have hρ_y : ∀ s, Continuous fun y => ρ y s := fun _ =>
    hρ_cont.comp (continuous_id.prodMk continuous_const)
  have hdecomp : ∀ s, (∫ y in z s..x, ρ y s) = (∫ y in z s₀..x, ρ y s) -
      ((z s - z s₀) * ρ (z s₀) s₀ + ∫ y in z s₀..z s, (ρ y s - ρ (z s₀) s₀)) := fun s => by
    have ha := intervalIntegral.integral_add_adjacent_intervals
      ((hρ_y s).intervalIntegrable (μ := volume) (z s₀) (z s))
      ((hρ_y s).intervalIntegrable (μ := volume) (z s) x)
    have hsub := intervalIntegral.integral_sub
      ((hρ_y s).intervalIntegrable (μ := volume) (z s₀) (z s))
      (intervalIntegrable_const (c := ρ (z s₀) s₀))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hsub; linarith
  have hpart1 : HasDerivAt (fun s => ∫ y in z s₀..x, ρ y s) (∫ y in z s₀..x, dtρ y s₀) s₀ := by
    obtain ⟨p₀, _, hp₀⟩ :=
      (isCompact_uIcc.prod (isCompact_Icc (a := s₀ - 1) (b := s₀ + 1))).exists_isMaxOn
        ⟨(z s₀, s₀), left_mem_uIcc, ⟨by linarith, by linarith⟩⟩ hdt_cont.norm.continuousOn
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (uIoc (z s₀) x)) (F := fun s y => ρ y s) (F' := fun s y => dtρ y s)
      (Icc_mem_nhds (by linarith : s₀ - 1 < s₀) (by linarith : s₀ < s₀ + 1))
      (Eventually.of_forall fun s => (hρ_y s).aestronglyMeasurable) (hρ_y s₀).integrableOn_uIoc
      (hdt_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy s hs
          exact hp₀ (⟨uIoc_subset_uIcc hy, hs⟩ :
            (y, s) ∈ [[z s₀, x]] ×ˢ Icc (s₀ - 1) (s₀ + 1)))
      (integrableOn_const (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top))
      (Eventually.of_forall fun y s _ => hdt y s)
    rcases le_total (z s₀) x with hzx | hxz
    · rw [show (fun s => ∫ y in z s₀..x, ρ y s) = fun s => ∫ y in Ioc (z s₀) x, ρ y s from
          funext fun s => intervalIntegral.integral_of_le hzx,
        intervalIntegral.integral_of_le hzx, ← uIoc_of_le hzx]; exact hdom.2
    · have h1 : (fun s => ∫ y in z s₀..x, ρ y s) = fun s => -(∫ y in Ioc x (z s₀), ρ y s) :=
        funext fun s => by rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hxz]
      rw [h1, intervalIntegral.integral_symm, intervalIntegral.integral_of_le hxz,
        ← uIoc_of_ge hxz]
      exact hdom.2.neg
  have hlin : HasDerivAt (fun s => (z s - z s₀) * ρ (z s₀) s₀) (z' * ρ (z s₀) s₀) s₀ :=
    ((hz.sub_const (z s₀)).mul_const (ρ (z s₀) s₀)).congr_deriv (by ring)
  have hrem : HasDerivAt (fun s => ∫ y in z s₀..z s, (ρ y s - ρ (z s₀) s₀)) 0 s₀ := by
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro ε hε
    have hslope : Tendsto (fun t : ℝ => t⁻¹ * (z (s₀ + t) - z s₀)) (𝓝[≠] 0) (𝓝 z') := by
      simpa [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul] using hz
    set B : ℝ := |z'| + 1
    have hB : 0 < B := by positivity
    obtain ⟨δ₁, hδ₁, hspec₁⟩ := Metric.continuousAt_iff.mp
      (hρ_cont.continuousAt (x := (z s₀, s₀))) (ε / (2 * B)) (by positivity)
    have hzc : ContinuousAt (fun t : ℝ => z (s₀ + t)) 0 :=
      hz.continuousAt.comp_of_eq ((hasDerivAt_id' 0).const_add s₀).continuousAt (add_zero s₀)
    have hz_tend : Tendsto (fun t : ℝ => z (s₀ + t)) (𝓝[≠] 0) (𝓝 (z s₀)) := by
      simpa only [add_zero] using hzc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    have hz_bound : ∀ᶠ t in 𝓝[≠] 0, |t⁻¹ * (z (s₀ + t) - z s₀)| ≤ B := by
      filter_upwards [Metric.tendsto_nhds.mp hslope 1 one_pos] with t ht
      rw [Real.dist_eq] at ht
      rw [show t⁻¹ * (z (s₀ + t) - z s₀) = (t⁻¹ * (z (s₀ + t) - z s₀) - z') + z' by ring]
      exact (abs_add_le _ _).trans (by linarith)
    have ht_small : ∀ᶠ t in 𝓝[≠] 0, |t| < δ₁ := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp
        ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds) δ₁ hδ₁
    have hz_small : ∀ᶠ t in 𝓝[≠] 0, |z (s₀ + t) - z s₀| < δ₁ := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hz_tend δ₁ hδ₁
    filter_upwards [hz_bound, ht_small, hz_small] with t hzb htd hzd
    have hbd : ∀ y ∈ uIoc (z s₀) (z (s₀ + t)), ‖ρ y (s₀ + t) - ρ (z s₀) s₀‖ ≤ ε / (2 * B) := by
      intro y hy
      have hm := uIoc_subset_uIcc hy
      have hy_dist : dist y (z s₀) ≤ |z (s₀ + t) - z s₀| := by
        rw [Real.dist_eq]
        rcases le_total (z s₀) (z (s₀ + t)) with hle | hge
        · rw [uIcc_of_le hle] at hm
          rw [abs_of_nonneg (sub_nonneg.mpr hm.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hm.2]
        · rw [uIcc_of_ge hge] at hm
          rw [abs_of_nonpos (sub_nonpos.mpr hm.2), abs_of_nonpos (sub_nonpos.mpr hge)]
          linarith [hm.1]
      have hlt : dist (y, s₀ + t) (z s₀, s₀) < δ₁ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_le_of_lt hy_dist hzd, by simpa [Real.dist_eq] using htd⟩
      simpa [Real.dist_eq] using (hspec₁ hlt).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [intervalIntegral.integral_same, sub_zero, smul_eq_mul, Real.dist_eq, sub_zero, abs_mul,
      abs_inv]
    calc |t|⁻¹ * |∫ y in z s₀..z (s₀ + t), (ρ y (s₀ + t) - ρ (z s₀) s₀)|
        ≤ |t|⁻¹ * (ε / (2 * B) * |z (s₀ + t) - z s₀|) := by
          gcongr; simpa [Real.norm_eq_abs, abs_sub_comm] using hnorm
      _ = (ε / (2 * B)) * |t⁻¹ * (z (s₀ + t) - z s₀)| := by rw [abs_mul, abs_inv]; ring
      _ ≤ (ε / (2 * B)) * B := by gcongr
      _ = ε / 2 := by field_simp [hB.ne']
      _ < ε := by linarith
  exact ((hpart1.sub (hlin.add hrem)).congr_of_eventuallyEq
    (Eventually.of_forall hdecomp)).congr_deriv (by ring)

/-- Rank preservation $\dot{z}(s_0)\rho(z(s_0), s_0) = -\int_{-\infty}^{z(s_0)} \partial_s \rho$
with continuity $\partial_s \rho = -\partial_x J_\rho$ and $J_\rho(-\infty, s_0) = 0$ yields
$\dot{z}(s_0)\rho(z(s_0), s_0) = J_\rho(z(s_0), s_0)$ (`supplement.tex`, Eqs. (7)–(8)). -/
theorem tracerRank_implies_flux_at_tracer {z : ℝ → ℝ} {ρ dtρ Jρ dxJ : ℝ → ℝ → ℝ}
    {s₀ z' : ℝ} (hcont_eq : ∀ y, dtρ y s₀ = -dxJ y s₀)
    (hJ_deriv : ∀ y, HasDerivAt (fun u => Jρ u s₀) (dxJ y s₀) y)
    (hdxJ_cont : Continuous fun y => dxJ y s₀)
    (hdxJ_int : IntegrableOn (fun y => dxJ y s₀) (Iic (z s₀)))
    (hJ_bot : Tendsto (fun y => Jρ y s₀) atBot (𝓝 0))
    (hrank : z' * ρ (z s₀) s₀ = -∫ y in Iic (z s₀), dtρ y s₀) :
    z' * ρ (z s₀) s₀ = Jρ (z s₀) s₀ := by
  have hdt_int : IntegrableOn (fun y => dtρ y s₀) (Iic (z s₀)) :=
    (show (fun y => dtρ y s₀) = fun y => -dxJ y s₀ from funext hcont_eq) ▸ hdxJ_int.neg
  have ht1 := intervalIntegral_tendsto_integral_Iic (z s₀) hdt_int tendsto_id
  have ht2 : Tendsto (fun a => ∫ y in a..z s₀, dtρ y s₀) atBot (𝓝 (-Jρ (z s₀) s₀)) := by
    have heq : (fun a => ∫ y in a..z s₀, dtρ y s₀) = fun a => Jρ a s₀ - Jρ (z s₀) s₀ := funext
      fun a => by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y _ => hJ_deriv y) (hdxJ_cont.intervalIntegrable a (z s₀))
        simp_rw [hcont_eq, intervalIntegral.integral_neg, hftc]; ring
    rw [heq]; simpa using hJ_bot.sub_const (Jρ (z s₀) s₀)
  linarith [tendsto_nhds_unique ht1 ht2]

/-- Temporal derivative of the free-volume coordinate:
$\partial_s X(x, s) = a\,J_\rho(x, s)$ (`supplement.tex`, Eq. (9)). -/
theorem hasDerivAt_freeVolumeCoord_time {a : ℝ} {z : ℝ → ℝ} {ρ dtρ Jρ dxJ : ℝ → ℝ → ℝ}
    {x s₀ z' : ℝ} (hz : HasDerivAt z z' s₀)
    (hρ_cont : Continuous (fun p : ℝ × ℝ => ρ p.1 p.2))
    (hdt_cont : Continuous (fun p : ℝ × ℝ => dtρ p.1 p.2))
    (hdt : ∀ y t, HasDerivAt (fun s => ρ y s) (dtρ y t) t)
    (hcont_eq : ∀ y, dtρ y s₀ = -dxJ y s₀)
    (hJ_deriv : ∀ y, HasDerivAt (fun u => Jρ u s₀) (dxJ y s₀) y)
    (hdxJ_cont : Continuous fun y => dxJ y s₀)
    (hrank : z' * ρ (z s₀) s₀ = Jρ (z s₀) s₀) :
    HasDerivAt (fun s => freeVolumeCoord a ρ z x s) (a * Jρ x s₀) s₀ := by
  have hleib := hasDerivAt_intervalIntegral_left_param hz hρ_cont hdt_cont hdt (x := x)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => hJ_deriv y) (hdxJ_cont.intervalIntegrable (z s₀) x)
  have hint_dt : (∫ y in z s₀..x, dtρ y s₀) = Jρ (z s₀) s₀ - Jρ x s₀ := by
    simp_rw [hcont_eq, intervalIntegral.integral_neg, hftc]; ring
  refine (((hasDerivAt_const s₀ x).sub (hleib.const_mul a)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => freeVolumeCoord_def a ρ z x s)).congr_deriv ?_
  rw [hint_dt, neg_mul, hrank]; ring

/-- Hard-rod diffusivity $D_a(r / (1 + ar)) = (1 + ar)^2$ (`supplement.tex`, Eq. (11)). -/
theorem hardRodDiffusivity_invRenormDensity {a r : ℝ} (hr : 1 + a * r ≠ 0) :
    hardRodDiffusivity a (invRenormDensity a r) = (1 + a * r) ^ 2 := by
  rw [hardRodDiffusivity_def, one_sub_mul_invRenormDensity hr]; field_simp [hr]

/-- Hard-rod diffusivity $D_a(\rho) = (1 + a\,\mathrm{renormDensity}(a, \rho))^2$. -/
theorem hardRodDiffusivity_eq_one_add_renormDensity {a ρ : ℝ} (hρ : 1 - a * ρ ≠ 0) :
    hardRodDiffusivity a ρ = (1 + a * renormDensity a ρ) ^ 2 := by
  rw [hardRodDiffusivity_def, one_add_mul_renormDensity hρ]; field_simp [hρ]

/-- Hard-rod mobility $\sigma_a(r / (1 + ar)) = 2r / (1 + ar)$ (`supplement.tex`, Eq. (11)). -/
theorem hardRodMobility_invRenormDensity (a r : ℝ) :
    hardRodMobility (invRenormDensity a r) = 2 * r / (1 + a * r) := by
  rw [hardRodMobility_def, invRenormDensity_def]; ring

/-- Fluctuating hydrodynamic current of extended Brownian hard rods (`letter.tex`, Eq. (5)). -/
def hardRodCurrent (a ρ dxρ ηρ t : ℝ) : ℝ :=
  -hardRodDiffusivity a ρ * dxρ + √(hardRodMobility ρ) / t ^ (1 / 4 : ℝ) * ηρ

theorem hardRodCurrent_def (a ρ dxρ ηρ t : ℝ) : hardRodCurrent a ρ dxρ ηρ t =
    -hardRodDiffusivity a ρ * dxρ + √(hardRodMobility ρ) / t ^ (1 / 4 : ℝ) * ηρ := by
  rw [hardRodCurrent]

/-- Fluctuating hydrodynamic current of point particles (`supplement.tex`, Eq. (12)). -/
def pointParticleCurrent (r dXr ηr t : ℝ) : ℝ :=
  -dXr + √(pointParticleMobility r) / t ^ (1 / 4 : ℝ) * ηr

theorem pointParticleCurrent_def (r dXr ηr t : ℝ) : pointParticleCurrent r dXr ηr t =
    -dXr + √(pointParticleMobility r) / t ^ (1 / 4 : ℝ) * ηr := by rw [pointParticleCurrent]

private lemma hasDerivAt_invRenormDensity {a r : ℝ} (h1ar : 1 + a * r ≠ 0) :
    HasDerivAt (fun u : ℝ => invRenormDensity a u) (1 / (1 + a * r) ^ 2) r := by
  have hd := (hasDerivAt_id' r).div (((hasDerivAt_id' r).const_mul a).const_add 1) h1ar
  exact (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun u => invRenormDensity_def a u)).congr_deriv (by ring)

/-- Spatial derivative $\partial_x\rho(x,s) = \partial_X r / (1 + ar)^3$
(`supplement.tex`, Eq. (11)). -/
theorem hasDerivAt_invRenormDensity_comp_freeVolumeCoord {a : ℝ} {ρ r : ℝ → ℝ → ℝ}
    {z : ℝ → ℝ} {x s dXr : ℝ} (hρ : Continuous fun y => ρ y s) (hne : 1 - a * ρ x s ≠ 0)
    (hr : HasDerivAt (fun X => r X s) dXr (freeVolumeCoord a ρ z x s))
    (hrel : r (freeVolumeCoord a ρ z x s) s = renormDensity a (ρ x s)) :
    HasDerivAt (fun y => invRenormDensity a (r (freeVolumeCoord a ρ z y s) s))
      (dXr / (1 + a * r (freeVolumeCoord a ρ z x s) s) ^ 3) x := by
  have h1ar : 1 + a * r (freeVolumeCoord a ρ z x s) s = (1 - a * ρ x s)⁻¹ := by
    rw [hrel, one_add_mul_renormDensity hne]
  have h1ar_ne : 1 + a * r (freeVolumeCoord a ρ z x s) s ≠ 0 := h1ar ▸ inv_ne_zero hne
  refine ((hasDerivAt_invRenormDensity h1ar_ne).comp x
    (hr.comp x (hasDerivAt_freeVolumeCoord hρ))).congr_deriv ?_
  have hsub : 1 - a * ρ x s = (1 + a * r (freeVolumeCoord a ρ z x s) s)⁻¹ := by rw [h1ar, inv_inv]
  rw [hsub]; field_simp [h1ar_ne]

/-- Equivalence of fluctuating hydrodynamic currents $J_\rho = J_r / (1 + a r)$
(`supplement.tex`, Eq. (12)). -/
theorem hardRodCurrent_eq_pointParticleCurrent_div {a r dXr ηr t : ℝ} (hr0 : 0 ≤ r)
    (h1ar : 0 < 1 + a * r) :
    hardRodCurrent a (invRenormDensity a r) (dXr / (1 + a * r) ^ 3) (ηr / √(1 + a * r)) t =
      pointParticleCurrent r dXr ηr t / (1 + a * r) := by
  rw [hardRodCurrent_def, pointParticleCurrent_def, hardRodDiffusivity_invRenormDensity h1ar.ne',
    hardRodMobility_invRenormDensity, pointParticleMobility_def]
  have hsq : √(2 * r / (1 + a * r)) / √(1 + a * r) = √(2 * r) / (1 + a * r) := by
    rw [Real.sqrt_div (by positivity), div_div, Real.mul_self_sqrt h1ar.le]
  calc -((1 + a * r) ^ 2) * (dXr / (1 + a * r) ^ 3) +
        √(2 * r / (1 + a * r)) / t ^ (1 / 4 : ℝ) * (ηr / √(1 + a * r))
      = -(dXr / (1 + a * r)) + (√(2 * r / (1 + a * r)) / √(1 + a * r)) *
          (ηr / t ^ (1 / 4 : ℝ)) := by field_simp [h1ar.ne']
    _ = -(dXr / (1 + a * r)) + (√(2 * r) / (1 + a * r)) * (ηr / t ^ (1 / 4 : ℝ)) := by rw [hsq]
    _ = (-dXr + √(2 * r) / t ^ (1 / 4 : ℝ) * ηr) / (1 + a * r) := by ring

/-- Algebraic invariance of the continuity equation (`supplement.tex`, Eqs. (13)–(14)). -/
theorem continuity_changeOfVar_alg {a r dtr dXr Jr dxJr : ℝ} (h1ar : 1 + a * r ≠ 0) :
    (dtr + (a * Jr / (1 + a * r)) * dXr) / (1 + a * r) ^ 2 +
      (dxJr - a * Jr * dXr / (1 + a * r)) / (1 + a * r) ^ 2 =
      (dtr + dxJr) / (1 + a * r) ^ 2 := by field_simp [h1ar]; ring

/-- Calculus-level invariance of the continuity equation $\partial_s \rho + \partial_x J_\rho =
(1 + ar)^{-2}(\partial_s r + \partial_X J_r)$ (`supplement.tex`, Eqs. (13)–(14)). -/
theorem continuity_changeOfVar_hasDerivAt {a : ℝ} {X : ℝ → ℝ → ℝ} {r Jr : ℝ → ℝ → ℝ}
    {x s dtr dXr dxJr : ℝ} (h1ar : 1 + a * r (X x s) s ≠ 0)
    (hXt : HasDerivAt (fun t => X x t) (a * (Jr (X x s) s / (1 + a * r (X x s) s))) s)
    (hXx : HasDerivAt (fun y => X y s) (1 + a * r (X x s) s)⁻¹ x)
    (hr : HasFDerivAt (fun p : ℝ × ℝ => r p.1 p.2)
      (dXr • ContinuousLinearMap.fst ℝ ℝ ℝ + dtr • ContinuousLinearMap.snd ℝ ℝ ℝ) (X x s, s))
    (hJx : HasDerivAt (fun X' => Jr X' s) dxJr (X x s)) :
    HasDerivAt (fun t => invRenormDensity a (r (X x t) t))
        ((dtr + (a * Jr (X x s) s / (1 + a * r (X x s) s)) * dXr) /
          (1 + a * r (X x s) s) ^ 2) s ∧
      HasDerivAt (fun y => Jr (X y s) s / (1 + a * r (X y s) s))
        ((dxJr - a * Jr (X x s) s * dXr / (1 + a * r (X x s) s)) /
          (1 + a * r (X x s) s) ^ 2) x ∧
      ((dtr + (a * Jr (X x s) s / (1 + a * r (X x s) s)) * dXr) / (1 + a * r (X x s) s) ^ 2 +
        (dxJr - a * Jr (X x s) s * dXr / (1 + a * r (X x s) s)) / (1 + a * r (X x s) s) ^ 2 =
        (dtr + dxJr) / (1 + a * r (X x s) s) ^ 2) := by
  have hrt : HasDerivAt (fun t => r (X x t) t)
      (dXr * (a * (Jr (X x s) s / (1 + a * r (X x s) s))) + dtr) s :=
    (HasFDerivAt.comp (f := fun t : ℝ => (X x t, t)) s hr
      (hXt.hasFDerivAt.prodMk (hasDerivAt_id' s).hasFDerivAt)).hasDerivAt.congr_deriv (by simp)
  have hrx : HasDerivAt (fun y => r (X y s) s) (dXr * (1 + a * r (X x s) s)⁻¹) x :=
    (HasFDerivAt.comp (f := fun y : ℝ => (X y s, s)) x hr
      (hXx.hasFDerivAt.prodMk (hasDerivAt_const x s).hasFDerivAt)).hasDerivAt.congr_deriv (by simp)
  have hinv_t : HasDerivAt (fun t => invRenormDensity a (r (X x t) t)) _ s :=
    (hasDerivAt_invRenormDensity h1ar).comp (h := fun t => r (X x t) t) s hrt
  have hden_x := (hrx.const_mul a).const_add 1
  have hJr_x := hJx.comp (h := fun y => X y s) x hXx
  refine ⟨hinv_t.congr_deriv (by ring), (hJr_x.div hden_x h1ar).congr_deriv ?_,
    continuity_changeOfVar_alg h1ar⟩
  simp only [Function.comp_apply]; field_simp [h1ar]

/-! ## Canonical Transformation of MSRJD Action & Free Energy -/

/-- Canonical response field $\hat{r}(X, s) = \hat{\rho}(x, s) - a \int_{\mathfrak{z}(s)}^x
\rho(x', s)\partial_{x'}\hat{\rho}(x', s)\,\mathrm{d}x'$ (`letter.tex`, Eq. (9c)). -/
def canonicalResponseField (a : ℝ) (ρ dxρHat : ℝ → ℝ → ℝ) (z : ℝ → ℝ)
    (ρHat : ℝ → ℝ → ℝ) (x s : ℝ) : ℝ :=
  ρHat x s - a * ∫ y in z s..x, ρ y s * dxρHat y s

theorem canonicalResponseField_def (a : ℝ) (ρ dxρHat : ℝ → ℝ → ℝ) (z : ℝ → ℝ)
    (ρHat : ℝ → ℝ → ℝ) (x s : ℝ) : canonicalResponseField a ρ dxρHat z ρHat x s =
    ρHat x s - a * ∫ y in z s..x, ρ y s * dxρHat y s := by rw [canonicalResponseField]

/-- Inverse canonical response field $\hat{\rho}(x, s) = \hat{r}(X, s) + a \int_{\mathfrak{z}(s)}^X
r(X', s)\partial_{X'}\hat{r}(X', s)\,\mathrm{d}X'$ (`supplement.tex`, Eq. (43)). -/
def invResponseField (a : ℝ) (r dXrHat : ℝ → ℝ → ℝ) (z : ℝ → ℝ)
    (rHat : ℝ → ℝ → ℝ) (X s : ℝ) : ℝ :=
  rHat X s + a * ∫ Y in z s..X, r Y s * dXrHat Y s

theorem invResponseField_def (a : ℝ) (r dXrHat : ℝ → ℝ → ℝ) (z : ℝ → ℝ)
    (rHat : ℝ → ℝ → ℝ) (X s : ℝ) : invResponseField a r dXrHat z rHat X s =
    rHat X s + a * ∫ Y in z s..X, r Y s * dXrHat Y s := by rw [invResponseField]

/-- Spatial derivative $\partial_x \hat{r}(X(x, s), s) = (1 - a\rho(x,s))\partial_x\hat{\rho}(x,s)$
preserving the gradient $\partial_X \hat{r} = \partial_x \hat{\rho}$. -/
theorem hasDerivAt_canonicalResponseField_x {a : ℝ} {ρ dxρHat ρHat : ℝ → ℝ → ℝ}
    {z : ℝ → ℝ} {x s : ℝ} (hρ : Continuous fun y => ρ y s)
    (hdx : Continuous fun y => dxρHat y s)
    (hρHat : HasDerivAt (fun y => ρHat y s) (dxρHat x s) x) :
    HasDerivAt (fun y => canonicalResponseField a ρ dxρHat z ρHat y s)
      ((1 - a * ρ x s) * dxρHat x s) x := by
  have hprod : Continuous fun y => ρ y s * dxρHat y s := hρ.mul hdx
  have hint := intervalIntegral.integral_hasDerivAt_right (hprod.intervalIntegrable (z s) x)
    (hprod.stronglyMeasurableAtFilter volume (𝓝 x)) hprod.continuousAt
  exact ((hρHat.sub (hint.const_mul a)).congr_of_eventuallyEq
    (Eventually.of_forall fun y => canonicalResponseField_def a ρ dxρHat z ρHat y s)).congr_deriv
    (by ring)

/-- Spatial derivative $\partial_X \hat{\rho}(x(X, s), s) = (1 + ar(X,s))\partial_X\hat{r}(X,s)$
(`supplement.tex`, line 318 & Eq. (46)). -/
theorem hasDerivAt_invResponseField_X {a : ℝ} {r dXrHat rHat : ℝ → ℝ → ℝ}
    {z : ℝ → ℝ} {X s : ℝ} (hr : Continuous fun Y => r Y s)
    (hdX : Continuous fun Y => dXrHat Y s)
    (hrHat : HasDerivAt (fun Y => rHat Y s) (dXrHat X s) X) :
    HasDerivAt (fun Y => invResponseField a r dXrHat z rHat Y s)
      ((1 + a * r X s) * dXrHat X s) X := by
  have hprod : Continuous fun Y => r Y s * dXrHat Y s := hr.mul hdX
  have hint := intervalIntegral.integral_hasDerivAt_right (hprod.intervalIntegrable (z s) X)
    (hprod.stronglyMeasurableAtFilter volume (𝓝 X)) hprod.continuousAt
  exact ((hrHat.add (hint.const_mul a)).congr_of_eventuallyEq
    (Eventually.of_forall fun Y => invResponseField_def a r dXrHat z rHat Y s)).congr_deriv
    (by ring)

/-- Mutual inversion of the canonical response field under gradient preservation
$\partial_X \hat{r}(X(y,s), s) = \partial_y \hat{\rho}(y, s)$ (`supplement.tex`, Eq. (43)). -/
theorem invResponseField_canonicalResponseField {a : ℝ} {ρ r dxρHat dXrHat ρHat rHat : ℝ → ℝ → ℝ}
    {z : ℝ → ℝ} {x s : ℝ} (hρ : Continuous fun y => ρ y s)
    (hr : Continuous fun Y => r Y s) (hdX : Continuous fun Y => dXrHat Y s)
    (hne : ∀ y, 1 - a * ρ y s ≠ 0)
    (hrel_r : ∀ y, r (freeVolumeCoord a ρ z y s) s = renormDensity a (ρ y s))
    (hrel_hat : rHat (freeVolumeCoord a ρ z x s) s = canonicalResponseField a ρ dxρHat z ρHat x s)
    (hrel_d : ∀ y, dXrHat (freeVolumeCoord a ρ z y s) s = dxρHat y s) :
    invResponseField a r dXrHat z rHat (freeVolumeCoord a ρ z x s) s = ρHat x s := by
  rw [invResponseField_def, hrel_hat, canonicalResponseField_def]
  have hcov := intervalIntegral.integral_comp_mul_deriv
    (fun y _ => hasDerivAt_freeVolumeCoord (a := a) (z := z) (s := s) hρ)
    (continuous_const.sub (continuous_const.mul hρ)).continuousOn
    (show Continuous fun Y => r Y s * dXrHat Y s from hr.mul hdX) (a := z s) (b := x)
  rw [freeVolumeCoord_self] at hcov
  have heq : (∫ Y in z s..freeVolumeCoord a ρ z x s, r Y s * dXrHat Y s) =
      ∫ y in z s..x, ρ y s * dxρHat y s := by
    rw [← hcov]; refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [Function.comp_apply, hrel_r y, hrel_d y, renormDensity_def]
    rw [mul_assoc, mul_comm (dxρHat y s), ← mul_assoc, div_mul_cancel₀ _ (hne y)]
  rw [heq]; ring

/-- Dual mutual inversion recovering $\hat{r}(X, s)$ from $\hat{\rho}(x, s)$ under
$\partial_x \hat{\rho}(x(Y, s), s) = \partial_Y \hat{r}(Y, s)$. -/
theorem canonicalResponseField_invResponseField {a : ℝ} {ρ r dxρHat dXrHat ρHat rHat : ℝ → ℝ → ℝ}
    {z : ℝ → ℝ} {X s : ℝ} (hr : Continuous fun Y => r Y s)
    (hρ : Continuous fun y => ρ y s) (hdx : Continuous fun y => dxρHat y s)
    (hne : ∀ Y, 1 + a * r Y s ≠ 0)
    (hrel_ρ : ∀ Y, ρ (invFreeVolumeCoord a r z Y s) s = invRenormDensity a (r Y s))
    (hrel_hat : ρHat (invFreeVolumeCoord a r z X s) s = invResponseField a r dXrHat z rHat X s)
    (hrel_d : ∀ Y, dxρHat (invFreeVolumeCoord a r z Y s) s = dXrHat Y s) :
    canonicalResponseField a ρ dxρHat z ρHat (invFreeVolumeCoord a r z X s) s = rHat X s := by
  rw [canonicalResponseField_def, hrel_hat, invResponseField_def]
  have hcov := intervalIntegral.integral_comp_mul_deriv
    (fun Y _ => hasDerivAt_invFreeVolumeCoord (a := a) (z := z) (s := s) hr)
    (continuous_const.add (continuous_const.mul hr)).continuousOn
    (show Continuous fun y => ρ y s * dxρHat y s from hρ.mul hdx) (a := z s) (b := X)
  rw [invFreeVolumeCoord_self] at hcov
  have heq : (∫ y in z s..invFreeVolumeCoord a r z X s, ρ y s * dxρHat y s) =
      ∫ Y in z s..X, r Y s * dXrHat Y s := by
    rw [← hcov]; refine intervalIntegral.integral_congr fun Y _ => ?_
    simp only [Function.comp_apply, hrel_ρ Y, hrel_d Y, invRenormDensity_def]
    rw [mul_assoc, mul_comm (dXrHat Y s), ← mul_assoc, div_mul_cancel₀ _ (hne Y)]
  rw [heq]; ring

/-- Canonical invariance of the MSRJD Hamiltonian density (`supplement.tex`, Eq. (44)):
$(1 + ar)\,\mathcal{H}_a(\rho, \partial_x\rho, \partial_x\hat{\rho}) =
\mathcal{H}_0(r, \partial_X r, \partial_X\hat{r})$. -/
theorem hamiltonianDensity_changeOfVar {a r dXr dXrHat : ℝ} (h1ar : 1 + a * r ≠ 0) :
    (1 + a * r) * mftHamiltonianDensity (hardRodDiffusivity a (invRenormDensity a r))
        (hardRodMobility (invRenormDensity a r)) (invRenormDensity a r)
        (dXr / (1 + a * r) ^ 3) dXrHat =
      mftHamiltonianDensity (pointParticleDiffusivity r) (pointParticleMobility r)
        r dXr dXrHat := by
  rw [mftHamiltonianDensity_def, mftHamiltonianDensity_def,
    hardRodDiffusivity_invRenormDensity h1ar, hardRodMobility_invRenormDensity,
    pointParticleDiffusivity_apply, pointParticleMobility_def]
  field_simp [h1ar]

/-- Derivative of the response-field discrepancy $\partial_X(\hat{\rho}/(1+ar) - \hat{r}) =
-a\hat{\rho}\partial_X r / (1+ar)^2$ (`supplement.tex`, Eq. (46)). -/
theorem hasDerivAt_response_quotient_sub {a X dXr dXrHat : ℝ} {ρHat rHat r : ℝ → ℝ}
    (h1ar : 1 + a * r X ≠ 0) (hρHat : HasDerivAt ρHat ((1 + a * r X) * dXrHat) X)
    (hrHat : HasDerivAt rHat dXrHat X) (hr : HasDerivAt r dXr X) :
    HasDerivAt (fun Y => ρHat Y / (1 + a * r Y) - rHat Y)
      (-(a * ρHat X * dXr / (1 + a * r X) ^ 2)) X := by
  refine ((hρHat.div ((hr.const_mul a).const_add 1) h1ar).sub hrHat).congr_deriv ?_
  field_simp [h1ar]; ring

/-- Kinetic integrand divergence identity (`supplement.tex`, Eqs. (45)–(48)). -/
theorem kineticIntegrand_identity {a r ρHat rHat dtr dXr Jr dxJr : ℝ}
    (h1ar : 1 + a * r ≠ 0) (hcont : dtr = -dxJr) :
    (1 + a * r) * ρHat * (dtr / (1 + a * r) ^ 2 + a * Jr * dXr / (1 + a * r) ^ 3) - rHat * dtr =
      -(dxJr * (ρHat / (1 + a * r) - rHat) + Jr * (-(a * ρHat * dXr / (1 + a * r) ^ 2))) := by
  subst dtr; field_simp [h1ar]; ring

/-- Finite-interval integral reduction of the MSRJD kinetic term modulo boundary flux
(`supplement.tex`, Eqs. (45)–(48)). -/
theorem integral_kineticIntegrand_changeOfVar {a A B : ℝ}
    {r dXr ρHat rHat dXrHat Jr dxJr dtr : ℝ → ℝ}
    (h1ar : ∀ X ∈ [[A, B]], 1 + a * r X ≠ 0) (hcont_eq : ∀ X ∈ [[A, B]], dtr X = -dxJr X)
    (hr : ∀ X ∈ [[A, B]], HasDerivAt r (dXr X) X)
    (hρHat : ∀ X ∈ [[A, B]], HasDerivAt ρHat ((1 + a * r X) * dXrHat X) X)
    (hrHat : ∀ X ∈ [[A, B]], HasDerivAt rHat (dXrHat X) X)
    (hJr : ∀ X ∈ [[A, B]], HasDerivAt Jr (dxJr X) X)
    (hcont_r : ContinuousOn r [[A, B]]) (hcont_dXr : ContinuousOn dXr [[A, B]])
    (hcont_ρHat : ContinuousOn ρHat [[A, B]]) (hcont_rHat : ContinuousOn rHat [[A, B]])
    (hcont_Jr : ContinuousOn Jr [[A, B]]) (hcont_dxJr : ContinuousOn dxJr [[A, B]]) :
    (∫ X in A..B, (1 + a * r X) * ρHat X *
        (dtr X / (1 + a * r X) ^ 2 + a * Jr X * dXr X / (1 + a * r X) ^ 3)) =
      (∫ X in A..B, rHat X * dtr X) -
        (Jr B * (ρHat B / (1 + a * r B) - rHat B) -
          Jr A * (ρHat A / (1 + a * r A) - rHat A)) := by
  let f : ℝ → ℝ := fun X => dxJr X * (ρHat X / (1 + a * r X) - rHat X) +
    Jr X * (-(a * ρHat X * dXr X / (1 + a * r X) ^ 2))
  have hden : ContinuousOn (fun X => 1 + a * r X) [[A, B]] :=
    continuousOn_const.add (continuousOn_const.mul hcont_r)
  have hf_cont : ContinuousOn f [[A, B]] :=
    (hcont_dxJr.mul ((hcont_ρHat.div hden h1ar).sub hcont_rHat)).add
      (hcont_Jr.mul (((continuousOn_const.mul hcont_ρHat |>.mul hcont_dXr).div
        (hden.pow 2) fun X hX => pow_ne_zero 2 (h1ar X hX)).neg))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun X => Jr X * (ρHat X / (1 + a * r X) - rHat X))
    (fun X hX => (hJr X hX).mul
      (hasDerivAt_response_quotient_sub (h1ar X hX) (hρHat X hX) (hrHat X hX) (hr X hX)))
    hf_cont.intervalIntegrable
  have hdtr_cont : ContinuousOn dtr [[A, B]] := hcont_dxJr.neg.congr fun X hX => hcont_eq X hX
  have hi1 : IntervalIntegrable (fun X => (1 + a * r X) * ρHat X *
      (dtr X / (1 + a * r X) ^ 2 + a * Jr X * dXr X / (1 + a * r X) ^ 3)) volume A B :=
    ((hden.mul hcont_ρHat).mul
      ((hdtr_cont.div (hden.pow 2) fun X hX => pow_ne_zero 2 (h1ar X hX)).add
        (((continuousOn_const.mul hcont_Jr).mul hcont_dXr).div (hden.pow 3)
          fun X hX => pow_ne_zero 3 (h1ar X hX)))).intervalIntegrable
  have hi2 : IntervalIntegrable (fun X => rHat X * dtr X) volume A B :=
    (show ContinuousOn (fun X => rHat X * dtr X) [[A, B]] from
      hcont_rHat.mul hdtr_cont).intervalIntegrable
  have hdiff_eq : (∫ X in A..B, (1 + a * r X) * ρHat X *
        (dtr X / (1 + a * r X) ^ 2 + a * Jr X * dXr X / (1 + a * r X) ^ 3)) -
      (∫ X in A..B, rHat X * dtr X) = -(∫ X in A..B, f X) := by
    rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun X hX =>
      kineticIntegrand_identity (h1ar X hX) (hcont_eq X hX)
  change (∫ X in A..B, f X) = _ at hftc; linarith

/-- Change of variables for the initial free-energy integrand (`supplement.tex`, Eqs. (49)–(50)):
$(1 + a r_0)\,\mathcal{F}_a^{\mathrm{loc}}(\bar{\rho}, \rho_0) =
\mathcal{F}_0^{\mathrm{loc}}(\bar{r}, r_0)$. -/
theorem initialFreeEnergyIntegrand_changeOfVar {a rBar r₀ : ℝ}
    (hpos : ∀ u ∈ [[rBar, r₀]], u ≠ 0 ∧ 1 + a * u ≠ 0) :
    (1 + a * r₀) * initialFreeEnergyIntegrand (hardRodDiffusivity a) hardRodMobility
        (invRenormDensity a rBar) (invRenormDensity a r₀) =
      initialFreeEnergyIntegrand pointParticleDiffusivity pointParticleMobility rBar r₀ := by
  rw [initialFreeEnergyIntegrand_def, initialFreeEnergyIntegrand_def]
  have h1ar0 : 1 + a * r₀ ≠ 0 := (hpos r₀ right_mem_uIcc).2
  let φ : ℝ → ℝ := fun u => invRenormDensity a u
  let φ' : ℝ → ℝ := fun u => 1 / (1 + a * u) ^ 2
  let g : ℝ → ℝ := fun w =>
    (invRenormDensity a r₀ - w) * (2 * hardRodDiffusivity a w / hardRodMobility w)
  have hg_cont : ContinuousOn g (φ '' [[rBar, r₀]]) := by
    rintro _ ⟨u, hu, rfl⟩
    have hw_ne : φ u ≠ 0 := by
      dsimp only [φ]; rw [invRenormDensity_def]; exact div_ne_zero (hpos u hu).1 (hpos u hu).2
    have h1aw_ne : 1 - a * φ u ≠ 0 := by
      dsimp only [φ]; rw [one_sub_mul_invRenormDensity (hpos u hu).2]
      exact inv_ne_zero (hpos u hu).2
    have hd_cont : ContinuousAt (hardRodDiffusivity a) (φ u) := by
      rw [funext (hardRodDiffusivity_def a)]
      exact continuousAt_const.div
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).pow 2)
        (pow_ne_zero 2 h1aw_ne)
    have hm_cont : ContinuousAt hardRodMobility (φ u) := by
      rw [funext hardRodMobility_def]; exact continuousAt_const.mul continuousAt_id
    have hm_ne : hardRodMobility (φ u) ≠ 0 := by
      rw [hardRodMobility_def]; exact mul_ne_zero (by norm_num) hw_ne
    exact ((continuousAt_const.sub continuousAt_id).mul
      ((continuousAt_const.mul hd_cont).div hm_cont hm_ne)).continuousWithinAt
  have hcov := intervalIntegral.integral_comp_mul_deriv'
    (fun u hu => (hasDerivAt_invRenormDensity (hpos u hu).2 : HasDerivAt φ (φ' u) u))
    (continuousOn_const.div ((continuousOn_const.add (continuousOn_const.mul
      continuousOn_id)).pow 2) fun u hu => pow_ne_zero 2 (hpos u hu).2) hg_cont
  change (∫ u in rBar..r₀, g (φ u) * φ' u) =
      ∫ w in invRenormDensity a rBar..invRenormDensity a r₀, g w at hcov
  rw [← hcov, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu => ?_
  dsimp only [g, φ, φ']
  rw [hardRodDiffusivity_invRenormDensity (hpos u hu).2, hardRodMobility_invRenormDensity,
    pointParticleDiffusivity_apply, pointParticleMobility_def, invRenormDensity_def,
    invRenormDensity_def]
  field_simp [(hpos u hu).1, (hpos u hu).2, h1ar0]; ring

/-! ## Transformation of Macroscopic Observables -/

/-- At final rescaled time $s = 1$, the free-volume image of the origin is
$\mathcal{Z} = X(0, 1) = a \int_0^{z(1)} \rho(x, 1)\,\mathrm{d}x$ (`supplement.tex`, Eq. (17)).
-/
theorem freeVolumeCoord_zero_at_one (a : ℝ) (ρ : ℝ → ℝ → ℝ) (z : ℝ → ℝ) :
    freeVolumeCoord a ρ z 0 1 = a * ∫ y in (0 : ℝ)..z 1, ρ y 1 := by
  rw [freeVolumeCoord_def, intervalIntegral.integral_symm]; ring

private theorem current_and_tracer_of_coordMap {c z₁ : ℝ} {f g : ℝ → ℝ → ℝ} {X₁ X₀ : ℝ → ℝ}
    (hX₁ : ∀ M, X₁ M = M + c * ∫ y in z₁..M, f y 1)
    (hX₀ : ∀ M, X₀ M = M + c * ∫ y in (0 : ℝ)..M, f y 0)
    (hmass₁ : ∀ M, (∫ u in z₁..X₁ M, g u 1) = ∫ y in z₁..M, f y 1)
    (hmass₀ : ∀ M, (∫ u in (0 : ℝ)..X₀ M, g u 0) = ∫ y in (0 : ℝ)..M, f y 0)
    (hf1 : Continuous fun y => f y 1) (hf0 : Continuous fun y => f y 0)
    (hg1 : Continuous fun u => g u 1) (hg0 : Continuous fun u => g u 0)
    (hX1_top : Tendsto X₁ atTop atTop) (hg0_bdd : ∃ C : ℝ, ∀ u, |g u 0| ≤ C)
    (hint_f : IntegrableOn (fun y => f y 1 - f y 0) (Ioi 0))
    (hint_g : IntegrableOn (fun u => g u 1 - g u 0) (Ioi 0))
    (htr : IsTracerPosition f z₁) :
    integratedCurrent f = integratedCurrent g - ∫ u in (0 : ℝ)..X₁ 0, g u 1 ∧
      IsTracerPosition g z₁ := by
  have htr_eq := (isTracerPosition_def f z₁).mp htr
  have hlim_f : Tendsto (fun M => ∫ y in (0 : ℝ)..M, (f y 1 - f y 0)) atTop
      (𝓝 (integratedCurrent f)) := by
    rw [integratedCurrent_def]; exact intervalIntegral_tendsto_integral_Ioi 0 hint_f tendsto_id
  have hlim_g : Tendsto (fun M => ∫ u in (0 : ℝ)..X₁ M, (g u 1 - g u 0)) atTop
      (𝓝 (integratedCurrent g)) := by
    rw [integratedCurrent_def]; exact intervalIntegral_tendsto_integral_Ioi 0 hint_g hX1_top
  have hgap : Tendsto (fun M => X₁ M - X₀ M) atTop (𝓝 0) := by
    have hdiff : ∀ M, X₁ M - X₀ M =
        c * ((∫ y in (0 : ℝ)..M, (f y 1 - f y 0)) - ∫ y in (0 : ℝ)..z₁, f y 1) := fun M => by
      have hs := intervalIntegral.integral_add_adjacent_intervals
        (hf1.intervalIntegrable (μ := volume) 0 z₁) (hf1.intervalIntegrable (μ := volume) z₁ M)
      have hsub := intervalIntegral.integral_sub (hf1.intervalIntegrable (μ := volume) 0 M)
        (hf0.intervalIntegrable (μ := volume) 0 M)
      rw [hX₁, hX₀, hsub, show (∫ y in z₁..M, f y 1) = (∫ y in (0 : ℝ)..M, f y 1) -
        ∫ y in (0 : ℝ)..z₁, f y 1 by linarith]; ring
    have hz : c * (integratedCurrent f - ∫ y in (0 : ℝ)..z₁, f y 1) = 0 := by rw [htr_eq]; ring
    exact (hz ▸ (hlim_f.sub_const _).const_mul c).congr fun M => (hdiff M).symm
  obtain ⟨C, hC⟩ := hg0_bdd
  have herr : Tendsto (fun M => ∫ u in X₀ M..X₁ M, g u 0) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0 : ℝ))) (by simpa using hgap.abs.const_mul C)
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun M => ?_))
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := X₀ M) (b := X₁ M) (f := fun u => g u 0) (C := C) fun u _ =>
        by simpa [Real.norm_eq_abs] using hC u
  have hfun_eq : ∀ M, (∫ y in (0 : ℝ)..M, (f y 1 - f y 0)) =
      (∫ u in (0 : ℝ)..X₁ M, (g u 1 - g u 0)) + (∫ u in X₀ M..X₁ M, g u 0) -
        ∫ u in (0 : ℝ)..X₁ 0, g u 1 := fun M => by
    linarith [hmass₁ M, hmass₁ 0, hmass₀ M,
      intervalIntegral.integral_add_adjacent_intervals
        (hf1.intervalIntegrable (μ := volume) z₁ 0) (hf1.intervalIntegrable (μ := volume) 0 M),
      intervalIntegral.integral_add_adjacent_intervals
        (hg1.intervalIntegrable (μ := volume) z₁ (X₁ 0))
        (hg1.intervalIntegrable (μ := volume) (X₁ 0) (X₁ M)),
      intervalIntegral.integral_add_adjacent_intervals
        (hg1.intervalIntegrable (μ := volume) 0 (X₁ 0))
        (hg1.intervalIntegrable (μ := volume) (X₁ 0) (X₁ M)),
      intervalIntegral.integral_add_adjacent_intervals
        (hg0.intervalIntegrable (μ := volume) 0 (X₀ M))
        (hg0.intervalIntegrable (μ := volume) (X₀ M) (X₁ M)),
      intervalIntegral.integral_sub (hf1.intervalIntegrable (μ := volume) 0 M)
        (hf0.intervalIntegrable (μ := volume) 0 M),
      intervalIntegral.integral_sub (hg1.intervalIntegrable (μ := volume) 0 (X₁ M))
        (hg0.intervalIntegrable (μ := volume) 0 (X₁ M))]
  rw [funext hfun_eq] at hlim_f
  have hcur : integratedCurrent f = integratedCurrent g - ∫ u in (0 : ℝ)..X₁ 0, g u 1 := by
    linarith [tendsto_nhds_unique hlim_f ((hlim_g.add herr).sub_const _)]
  refine ⟨hcur, ?_⟩
  have h0 := hmass₁ 0
  rw [intervalIntegral.integral_symm (a := 0) (b := z₁),
    intervalIntegral.integral_symm (a := X₁ 0) (b := z₁)] at h0
  rw [isTracerPosition_def]; linarith [intervalIntegral.integral_add_adjacent_intervals
    (hg1.intervalIntegrable (μ := volume) 0 (X₁ 0))
    (hg1.intervalIntegrable (μ := volume) (X₁ 0) z₁)]

/-- Transformation of the integrated current (`letter.tex`, line 200; `supplement.tex`, Eq. (21)):
$j[\rho] = \kappa^{(a j[\rho])}[r]$. -/
theorem integratedCurrent_pointParticle_eq_localHeight {a : ℝ} {ρ r : ℝ → ℝ → ℝ}
    {z z0 : ℝ → ℝ} (hz0 : z0 0 = 0) (htracer : IsTracerPosition ρ (z 1))
    (hρ1 : Continuous fun y => ρ y 1) (hρ0 : Continuous fun y => ρ y 0)
    (hr1 : Continuous fun Y => r Y 1) (hr0 : Continuous fun Y => r Y 0)
    (hne1 : ∀ y, 1 - a * ρ y 1 ≠ 0) (hne0 : ∀ y, 1 - a * ρ y 0 ≠ 0)
    (hrel1 : ∀ y, r (freeVolumeCoord a ρ z y 1) 1 = renormDensity a (ρ y 1))
    (hrel0 : ∀ y, r (freeVolumeCoord a ρ z0 y 0) 0 = renormDensity a (ρ y 0))
    (hX1_top : Tendsto (fun M => freeVolumeCoord a ρ z M 1) atTop atTop)
    (hr0_bdd : ∃ C : ℝ, ∀ X : ℝ, |r X 0| ≤ C)
    (hint_ρ : IntegrableOn (fun y => ρ y 1 - ρ y 0) (Ioi 0))
    (hint_r : IntegrableOn (fun X => r X 1 - r X 0) (Ioi 0)) :
    integratedCurrent ρ = localHeight r (a * integratedCurrent ρ) := by
  have heq := (current_and_tracer_of_coordMap (c := -a) (z₁ := z 1) (f := ρ) (g := r)
    (X₁ := fun M => freeVolumeCoord a ρ z M 1) (X₀ := fun M => freeVolumeCoord a ρ z0 M 0)
    (fun M => by rw [freeVolumeCoord_def]; ring) (fun M => by rw [freeVolumeCoord_def, hz0]; ring)
    (fun M => integral_renormDensity_freeVolumeCoord hρ1 hr1 hne1 hrel1 (x := M) (s := 1))
    (fun M => by simpa [hz0] using
      integral_renormDensity_freeVolumeCoord hρ0 hr0 hne0 hrel0 (x := M) (s := 0))
    hρ1 hρ0 hr1 hr0 hX1_top hr0_bdd hint_ρ hint_r htracer).1
  rw [freeVolumeCoord_zero_at_one, (isTracerPosition_def ρ (z 1)).mp htracer] at heq
  rw [localHeight_def]; exact heq

/-- Invariance of the tracer-position predicate under the point-particle mapping
(`letter.tex`, line 200; `supplement.tex`, Eq. (19)):
`IsTracerPosition ρ (z 1) ↔ IsTracerPosition r (z 1)`. -/
theorem isTracerPosition_pointParticle_iff {a : ℝ} {ρ r : ℝ → ℝ → ℝ} {z z0 : ℝ → ℝ}
    (hz0 : z0 0 = 0) (hρ1 : Continuous fun y => ρ y 1) (hρ0 : Continuous fun y => ρ y 0)
    (hr1 : Continuous fun Y => r Y 1) (hr0 : Continuous fun Y => r Y 0)
    (hne_ρ1 : ∀ y, 1 - a * ρ y 1 ≠ 0) (hne_ρ0 : ∀ y, 1 - a * ρ y 0 ≠ 0)
    (hne_r1 : ∀ Y, 1 + a * r Y 1 ≠ 0) (hne_r0 : ∀ Y, 1 + a * r Y 0 ≠ 0)
    (hrel_r1 : ∀ y, r (freeVolumeCoord a ρ z y 1) 1 = renormDensity a (ρ y 1))
    (hrel_r0 : ∀ y, r (freeVolumeCoord a ρ z0 y 0) 0 = renormDensity a (ρ y 0))
    (hrel_ρ1 : ∀ Y, ρ (invFreeVolumeCoord a r z Y 1) 1 = invRenormDensity a (r Y 1))
    (hrel_ρ0 : ∀ Y, ρ (invFreeVolumeCoord a r z0 Y 0) 0 = invRenormDensity a (r Y 0))
    (hX1_top : Tendsto (fun M => freeVolumeCoord a ρ z M 1) atTop atTop)
    (hx1_top : Tendsto (fun M => invFreeVolumeCoord a r z M 1) atTop atTop)
    (hr0_bdd : ∃ C : ℝ, ∀ X : ℝ, |r X 0| ≤ C) (hρ0_bdd : ∃ C : ℝ, ∀ x : ℝ, |ρ x 0| ≤ C)
    (hint_ρ : IntegrableOn (fun y => ρ y 1 - ρ y 0) (Ioi 0))
    (hint_r : IntegrableOn (fun X => r X 1 - r X 0) (Ioi 0)) :
    IsTracerPosition ρ (z 1) ↔ IsTracerPosition r (z 1) := by
  refine ⟨fun h => (current_and_tracer_of_coordMap (c := -a) (z₁ := z 1) (f := ρ) (g := r)
      (X₁ := fun M => freeVolumeCoord a ρ z M 1) (X₀ := fun M => freeVolumeCoord a ρ z0 M 0)
      (fun M => by rw [freeVolumeCoord_def]; ring) (fun M => by rw [freeVolumeCoord_def, hz0]; ring)
      (fun M => integral_renormDensity_freeVolumeCoord hρ1 hr1 hne_ρ1 hrel_r1)
      (fun M => by simpa [hz0] using integral_renormDensity_freeVolumeCoord hρ0 hr0 hne_ρ0 hrel_r0)
      hρ1 hρ0 hr1 hr0 hX1_top hr0_bdd hint_ρ hint_r h).2,
    fun h => (current_and_tracer_of_coordMap (c := a) (z₁ := z 1) (f := r) (g := ρ)
      (X₁ := fun M => invFreeVolumeCoord a r z M 1) (X₀ := fun M => invFreeVolumeCoord a r z0 M 0)
      (fun M => invFreeVolumeCoord_def a r z M 1) (fun M => by rw [invFreeVolumeCoord_def, hz0])
      (fun M => integral_invRenormDensity_invFreeVolumeCoord hr1 hρ1 hne_r1 hrel_ρ1)
      (fun M => by simpa [hz0] using
        integral_invRenormDensity_invFreeVolumeCoord hr0 hρ0 hne_r0 hrel_ρ0)
      hr1 hr0 hρ1 hρ0 hx1_top hρ0_bdd hint_r hint_ρ h).2⟩

/-- Transformation of the local-height observable (`supplement.tex`, Eqs. (22)–(25)):
$\mathfrak{Z} = \zeta + a \kappa^{(\zeta)}[\rho]$ and
$\kappa^{(\zeta)}[\rho] = \kappa^{(\zeta + a\kappa^{(\zeta)}[\rho])}[r]$. -/
theorem localHeight_pointParticle_eq {a ζ : ℝ} {ρ r : ℝ → ℝ → ℝ} {z : ℝ → ℝ}
    (htracer : IsTracerPosition ρ (z 1))
    (hcur : integratedCurrent ρ = localHeight r (a * integratedCurrent ρ))
    (hρ1 : Continuous fun y => ρ y 1) (hr1 : Continuous fun Y => r Y 1)
    (hne1 : ∀ y, 1 - a * ρ y 1 ≠ 0)
    (hrel1 : ∀ y, r (freeVolumeCoord a ρ z y 1) 1 = renormDensity a (ρ y 1)) :
    freeVolumeCoord a ρ z ζ 1 = ζ + a * localHeight ρ ζ ∧
      localHeight ρ ζ = localHeight r (ζ + a * localHeight ρ ζ) := by
  have hZfrak : freeVolumeCoord a ρ z ζ 1 = ζ + a * localHeight ρ ζ := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hρ1.intervalIntegrable (μ := volume) 0 (z 1))
      (hρ1.intervalIntegrable (μ := volume) (z 1) ζ)
    rw [freeVolumeCoord_def, localHeight_def, ← (isTracerPosition_def ρ (z 1)).mp htracer,
      show (∫ y in z 1..ζ, ρ y 1) = (∫ y in (0 : ℝ)..ζ, ρ y 1) - ∫ y in (0 : ℝ)..z 1, ρ y 1 by
        linarith]; ring
  have hZcal : freeVolumeCoord a ρ z 0 1 = a * integratedCurrent ρ := by
    rw [freeVolumeCoord_zero_at_one, (isTracerPosition_def ρ (z 1)).mp htracer]
  have hκ : localHeight ρ ζ = localHeight r (freeVolumeCoord a ρ z ζ 1) := by
    rw [localHeight_def, localHeight_def]; rw [localHeight_def, ← hZcal] at hcur
    linarith [integral_renormDensity_freeVolumeCoord hρ1 hr1 hne1 hrel1 (x := ζ) (s := 1),
      integral_renormDensity_freeVolumeCoord hρ1 hr1 hne1 hrel1 (x := 0) (s := 1),
      intervalIntegral.integral_add_adjacent_intervals
        (hρ1.intervalIntegrable (μ := volume) (z 1) 0) (hρ1.intervalIntegrable (μ := volume) 0 ζ),
      intervalIntegral.integral_add_adjacent_intervals
        (hr1.intervalIntegrable (μ := volume) (z 1) (freeVolumeCoord a ρ z 0 1))
        (hr1.intervalIntegrable (μ := volume) (freeVolumeCoord a ρ z 0 1)
          (freeVolumeCoord a ρ z ζ 1)),
      intervalIntegral.integral_add_adjacent_intervals
        (hr1.intervalIntegrable (μ := volume) 0 (freeVolumeCoord a ρ z 0 1))
        (hr1.intervalIntegrable (μ := volume) (freeVolumeCoord a ρ z 0 1)
          (freeVolumeCoord a ρ z ζ 1))]
  exact ⟨hZfrak, hZfrak ▸ hκ⟩

/-- Joint non-vacuity of the point-particle mapping identities on an explicit smooth
hard-rod profile $a = 1$, $r(X, s) = \frac{1}{4} + \frac{1}{8}\mathrm{e}^{-X^2}$,
$\rho = r / (1 + ar)$ (`supplement.tex`, Sections 1 and 3.a). -/
theorem pointParticleMapping_nonvacuous :
    let a : ℝ := 1
    let r : ℝ → ℝ → ℝ := fun X _ => 1 / 4 + (1 / 8 : ℝ) * Real.exp (-X ^ 2)
    let z : ℝ → ℝ := fun _ => 0
    let xMap : ℝ → ℝ → ℝ := fun X s => invFreeVolumeCoord a r z X s
    let ρVal : ℝ → ℝ → ℝ := fun X s => invRenormDensity a (r X s)
    (∀ X s, 0 < 1 + a * r X s) ∧ StrictMono (fun X => xMap X 0) ∧
      hardRodDiffusivity a (ρVal 0 0) = (1 + a * r 0 0) ^ 2 ∧
      (1 + a * r 0 0) * mftHamiltonianDensity (hardRodDiffusivity a (ρVal 0 0))
          (hardRodMobility (ρVal 0 0)) (ρVal 0 0) (0 / (1 + a * r 0 0) ^ 3) 1 =
        mftHamiltonianDensity (pointParticleDiffusivity (r 0 0))
          (pointParticleMobility (r 0 0)) (r 0 0) 0 1 ∧
      (1 + a * r 0 0) * initialFreeEnergyIntegrand (hardRodDiffusivity a) hardRodMobility
          (invRenormDensity a (1 / 4)) (ρVal 0 0) =
        initialFreeEnergyIntegrand pointParticleDiffusivity pointParticleMobility
          (1 / 4) (r 0 0) := by
  intro a r z xMap ρVal
  have h1ar_pos : ∀ X s, 0 < 1 + a * r X s := fun X s => by dsimp [a, r]; positivity
  refine ⟨h1ar_pos, strictMono_invFreeVolumeCoord (by fun_prop) (fun Y => h1ar_pos Y 0),
    hardRodDiffusivity_invRenormDensity (h1ar_pos 0 0).ne',
    hamiltonianDensity_changeOfVar (h1ar_pos 0 0).ne',
    initialFreeEnergyIntegrand_changeOfVar fun u hu => ?_⟩
  have hlo : (1 / 4 : ℝ) ≤ r 0 0 := by dsimp [r]; exact le_add_of_nonneg_right (by positivity)
  rw [uIcc_of_le hlo] at hu
  exact ⟨(by linarith [hu.1] : 0 < u).ne', by dsimp [a]; linarith [hu.1]⟩

end Papers.arxiv_2607_14073
