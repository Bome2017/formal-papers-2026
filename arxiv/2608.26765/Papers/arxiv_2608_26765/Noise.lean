module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Ping Tang, Guan-Ju Peng, "Characterizing
   Client-Independent Stationary Bias for SCAFFOLD and FedAvg in Federated Learning",
   arXiv:2608.26765 (v1), https://arxiv.org/abs/2608.26765v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded Additive Gradient Noise Law and Coordinate-Replacement Estimates

This module formalizes Assumption 3 of `arXiv:2608.26765v1`: independent,
mean-zero, variance-$\sigma^2$, almost surely $B_\varepsilon$-bounded fresh gradient noises
without symmetry assumptions, together with the product measure over the $N \times H$ round
coordinates, Fubini single-coordinate disintegration, linear-combination moment formulas and
bounds up to fourth order (plus arbitrary-order envelope bounds), and the coordinate-replacement
covariance estimate.

## Main declarations

* `BoundedNoiseLaw`: single-coordinate centered, variance-$\sigma^2$, a.s. $B_\varepsilon$-bounded
  probability distribution on $\mathbb{R}$ without symmetry assumptions.
* `NoiseArray`, `noiseProductLaw`, `ae_bounded_noiseProductLaw`,
  `integrable_noiseProductLaw_of_continuous`: i.i.d. product noise measure on
  `Fin N × Fin H → ℝ` and automatic integrability of continuous observables.
* `integral_noiseProductLaw_update`, `integral_coord_mul_eq_zero`, `integral_coord_sq_mul_eq`:
  Fubini single-coordinate disintegration and conditional moment identities.
* `integral_linear_noiseProductLaw`, `integral_sq_linear_noiseProductLaw`,
  `abs_integral_cube_linear_noiseProductLaw_le`, `integral_pow_four_linear_noiseProductLaw_le`,
  `ae_abs_linear_noiseProductLaw_le`, `integral_abs_pow_linear_noiseProductLaw_le`: exact first
  and second moments and sharp third-, fourth-, and general-order moment bounds for linear forms
  $\sum_i \alpha_i \varepsilon_i$.
* `abs_integral_coord_mul_le_of_update`: coordinate-replacement covariance bound
  $|\mathbb{E}[\varepsilon_{i_0} G(\varepsilon)]| \le C \sigma^2$ from pathwise sensitivity
  $|G(\omega) - G(\omega^{(i_0, 0)})| \le C |\omega_{i_0}|$.

## Source correspondence

* `appendix/A_scope_and_inputs.tex`: Assumption `\label{ass:noise}` and Remark on higher-moment
  noise envelopes via $B_\varepsilon$.
* `appendix/E_mean_and_global_moments.tex`: linear-combination noise moments
  `\label{eq:eta-mean}`--`\label{eq:eta4}` without noise symmetry.
* `appendix/F_sharp_second_moment.tex`: coordinate-replacement identity `\label{eq:coord-replace}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2608_26765

/-- Probability law of i.i.d. fresh additive gradient noise $\varepsilon_{c,h}$ on $\mathbb{R}$,
with zero mean, variance $\sigma^2$, and almost-sure envelope
$|\varepsilon_{c,h}| \le B_\varepsilon$. No symmetry assumption is imposed. -/
@[ext]
structure BoundedNoiseLaw where
  /-- Single-coordinate noise law on $\mathbb{R}$. -/
  law : Measure ℝ
  /-- Probability measure property. -/
  isProb : IsProbabilityMeasure law
  /-- Standard deviation $\sigma \ge 0$ (so $\mathbb{E}[\varepsilon^2] = \sigma^2$). -/
  σ : ℝ
  /-- Almost-sure magnitude envelope $B_\varepsilon \ge 0$. -/
  Bε : ℝ
  /-- Nonnegativity of $\sigma$. -/
  σ_nonneg : 0 ≤ σ
  /-- Nonnegativity of $B_\varepsilon$. -/
  Bε_nonneg : 0 ≤ Bε
  /-- Centered noise $\mathbb{E}[\varepsilon] = 0$. -/
  mean_zero : ∫ z : ℝ, z ∂law = 0
  /-- Second moment $\mathbb{E}[\varepsilon^2] = \sigma^2$. -/
  second_moment : ∫ z : ℝ, z ^ 2 ∂law = σ ^ 2
  /-- Almost-sure boundedness $|\varepsilon| \le B_\varepsilon$. -/
  ae_bounded : ∀ᵐ z ∂law, |z| ≤ Bε

attribute [local instance] BoundedNoiseLaw.isProb

namespace BoundedNoiseLaw

variable (noise : BoundedNoiseLaw)

/-- Every continuous function on $\mathbb{R}$ is integrable under a bounded noise law. -/
theorem integrable_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g noise.law := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℝ) noise.Bε) :=
    isCompact_closedBall 0 noise.Bε
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [noise.ae_bounded] with z hz
  exact hC z (by simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hz)

/-- Expectation magnitude bound under an almost-sure envelope. -/
theorem abs_integral_le_of_ae_le {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hae : ∀ᵐ z ∂noise.law, |g z| ≤ C) :
    |∫ z : ℝ, g z ∂noise.law| ≤ C := by
  by_cases hg : AEStronglyMeasurable g noise.law
  · calc |∫ z : ℝ, g z ∂noise.law|
        ≤ ∫ z : ℝ, |g z| ∂noise.law := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g
      _ ≤ ∫ _ : ℝ, C ∂noise.law := by
            refine integral_mono_ae (Integrable.of_bound hg.norm C ?_) (integrable_const C) hae
            filter_upwards [hae] with z hz
            simpa only [Real.norm_eq_abs, abs_abs] using hz
      _ = C := by simp
  · rw [integral_undef (fun h ↦ hg h.aestronglyMeasurable), abs_zero]
    exact hC

/-- The standard deviation is bounded by the almost-sure envelope: $\sigma \le B_\varepsilon$. -/
theorem σ_le_Bε : noise.σ ≤ noise.Bε := by
  have hsq : noise.σ ^ 2 ≤ noise.Bε ^ 2 := by
    calc noise.σ ^ 2
        = ∫ z : ℝ, z ^ 2 ∂noise.law := noise.second_moment.symm
      _ ≤ ∫ _ : ℝ, noise.Bε ^ 2 ∂noise.law := by
          refine integral_mono_ae (noise.integrable_of_continuous (by fun_prop))
            (integrable_const _) ?_
          filter_upwards [noise.ae_bounded] with z hz
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) hz 2
      _ = noise.Bε ^ 2 := by simp
  nlinarith [noise.σ_nonneg, noise.Bε_nonneg]

/-- Signed third-moment bound $|\mathbb{E}[\varepsilon^3]| \le B_\varepsilon^3$. -/
theorem abs_third_moment_le : |∫ z : ℝ, z ^ 3 ∂noise.law| ≤ noise.Bε ^ 3 := by
  have hB3 : 0 ≤ noise.Bε ^ 3 := pow_nonneg noise.Bε_nonneg 3
  refine noise.abs_integral_le_of_ae_le hB3 ?_
  filter_upwards [noise.ae_bounded] with z hz
  simpa only [abs_pow] using pow_le_pow_left₀ (abs_nonneg z) hz 3

/-- Fourth-moment bound $\mathbb{E}[\varepsilon^4] \le B_\varepsilon^4$. -/
theorem fourth_moment_le : ∫ z : ℝ, z ^ 4 ∂noise.law ≤ noise.Bε ^ 4 := by
  calc ∫ z : ℝ, z ^ 4 ∂noise.law
      ≤ ∫ _ : ℝ, noise.Bε ^ 4 ∂noise.law := by
        refine integral_mono_ae (noise.integrable_of_continuous (by fun_prop))
          (integrable_const _) ?_
        filter_upwards [noise.ae_bounded] with z hz
        rw [← Even.pow_abs (by decide : Even 4)]
        exact pow_le_pow_left₀ (abs_nonneg z) hz 4
    _ = noise.Bε ^ 4 := by simp

end BoundedNoiseLaw

/-- Fresh noise array indexed by $c \in \mathrm{Fin}\,N$ and $h \in \mathrm{Fin}\,H$. -/
abbrev NoiseArray (N H : ℕ) : Type := Fin N × Fin H → ℝ

/-- Product probability measure on `NoiseArray N H` with i.i.d. marginals `noise.law`. -/
def noiseProductLaw (N H : ℕ) (noise : BoundedNoiseLaw) : Measure (NoiseArray N H) :=
  Measure.pi (fun _ : Fin N × Fin H ↦ noise.law)

/-- Unfolding equation for `noiseProductLaw`. -/
theorem noiseProductLaw_def (N H : ℕ) (noise : BoundedNoiseLaw) :
    noiseProductLaw N H noise = Measure.pi (fun _ : Fin N × Fin H ↦ noise.law) := by
  rfl

/-- `noiseProductLaw` is a probability measure. -/
instance instIsProbabilityMeasureNoiseProductLaw (N H : ℕ) (noise : BoundedNoiseLaw) :
    IsProbabilityMeasure (noiseProductLaw N H noise) := by
  dsimp only [noiseProductLaw]
  infer_instance

/-- Almost-sure coordinatewise bound $|\omega_i| \le B_\varepsilon$ under `noiseProductLaw`. -/
theorem ae_bounded_noiseProductLaw (N H : ℕ) (noise : BoundedNoiseLaw) :
    ∀ᵐ ω ∂(noiseProductLaw N H noise), ∀ i : Fin N × Fin H, |ω i| ≤ noise.Bε := by
  rw [ae_all_iff]
  intro i
  have hmp : MeasurePreserving (Function.eval i) (noiseProductLaw N H noise) noise.law :=
    measurePreserving_eval (fun _ : Fin N × Fin H ↦ noise.law) i
  exact hmp.quasiMeasurePreserving.ae noise.ae_bounded

/-- Every continuous observable on `NoiseArray N H` is integrable under `noiseProductLaw`. -/
theorem integrable_noiseProductLaw_of_continuous {N H : ℕ} (noise : BoundedNoiseLaw)
    {G : NoiseArray N H → ℝ} (hG : Continuous G) :
    Integrable G (noiseProductLaw N H noise) := by
  have hcomp : IsCompact (Metric.closedBall (0 : NoiseArray N H) noise.Bε) :=
    isCompact_closedBall 0 noise.Bε
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hG.continuousOn
  refine Integrable.of_bound hG.aestronglyMeasurable C ?_
  filter_upwards [ae_bounded_noiseProductLaw N H noise] with ω hω
  refine hC ω ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg noise.Bε_nonneg]
  intro i
  simpa only [Real.norm_eq_abs] using hω i

private theorem map_update_noiseProductLaw (N H : ℕ) (noise : BoundedNoiseLaw)
    (i₀ : Fin N × Fin H) :
    (noise.law.prod (noiseProductLaw N H noise)).map
        (fun p : ℝ × NoiseArray N H ↦ Function.update p.2 i₀ p.1) =
      noiseProductLaw N H noise := by
  classical
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas : Measurable (fun p : ℝ × NoiseArray N H ↦ Function.update p.2 i₀ p.1) := by
    rw [measurable_pi_iff]
    intro i
    by_cases hi : i = i₀
    · subst hi
      simpa only [Function.update_self] using measurable_fst
    · have h2 : Measurable (fun p : ℝ × NoiseArray N H ↦ p.2 i) :=
        (measurable_pi_apply i).comp measurable_snd
      simpa only [Function.update_of_ne hi] using h2
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre :
      (fun p : ℝ × NoiseArray N H ↦ Function.update p.2 i₀ p.1) ⁻¹' (Set.univ.pi s) =
        s i₀ ×ˢ Set.univ.pi (Function.update s i₀ Set.univ) := by
    ext ⟨t, ω⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨by simpa only [Function.update_self] using h i₀, fun i ↦ ?_⟩
      by_cases hi : i = i₀
      · subst hi; simp
      · simpa only [Function.update_of_ne hi] using h i
    · rintro ⟨ht, hω⟩ i
      by_cases hi : i = i₀
      · subst hi; simpa only [Function.update_self] using ht
      · simpa only [Function.update_of_ne hi] using hω i
  rw [hpre, Measure.prod_prod, noiseProductLaw, Measure.pi_pi]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i₀), Function.update_self, measure_univ,
    mul_one, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i₀), mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Single-coordinate Fubini disintegration for `noiseProductLaw`. -/
theorem integral_noiseProductLaw_update {N H : ℕ} (noise : BoundedNoiseLaw)
    (i₀ : Fin N × Fin H) {G : NoiseArray N H → ℝ}
    (hG : Integrable G (noiseProductLaw N H noise)) :
    ∫ ω : NoiseArray N H, G ω ∂(noiseProductLaw N H noise) =
      ∫ ω : NoiseArray N H, (∫ t : ℝ, G (Function.update ω i₀ t) ∂noise.law)
        ∂(noiseProductLaw N H noise) := by
  classical
  have hmeas : Measurable (fun p : ℝ × NoiseArray N H ↦ Function.update p.2 i₀ p.1) := by
    refine Continuous.measurable (continuous_pi fun i ↦ ?_)
    by_cases hi : i = i₀
    · subst hi; simp only [Function.update_self]; exact continuous_fst
    · simp only [Function.update_of_ne hi]; exact (continuous_apply i).comp continuous_snd
  have hmap : (noise.law.prod (noiseProductLaw N H noise)).map
      (fun p : ℝ × NoiseArray N H ↦ Function.update p.2 i₀ p.1) =
      noiseProductLaw N H noise :=
    map_update_noiseProductLaw N H noise i₀
  have hG_map : Integrable G
      ((noise.law.prod (noiseProductLaw N H noise)).map
        (fun p : ℝ × NoiseArray N H ↦ Function.update p.2 i₀ p.1)) := by
    rw [hmap]
    exact hG
  have hint_prod :
      Integrable (fun p : ℝ × NoiseArray N H ↦ G (Function.update p.2 i₀ p.1))
        (noise.law.prod (noiseProductLaw N H noise)) :=
    (integrable_map_measure hG_map.aestronglyMeasurable hmeas.aemeasurable).mp hG_map
  calc ∫ ω : NoiseArray N H, G ω ∂(noiseProductLaw N H noise)
      = ∫ ω : NoiseArray N H, G ω
          ∂((noise.law.prod (noiseProductLaw N H noise)).map
            (fun p : ℝ × NoiseArray N H ↦ Function.update p.2 i₀ p.1)) := by
          rw [hmap]
    _ = ∫ p : ℝ × NoiseArray N H, G (Function.update p.2 i₀ p.1)
          ∂(noise.law.prod (noiseProductLaw N H noise)) :=
          integral_map hmeas.aemeasurable hG_map.aestronglyMeasurable
    _ = ∫ ω : NoiseArray N H, (∫ t : ℝ, G (Function.update ω i₀ t) ∂noise.law)
          ∂(noiseProductLaw N H noise) :=
          integral_prod_symm _ hint_prod

/-- Vanishing expectation $\mathbb{E}[\omega_{i_0} g(\omega)] = 0$ whenever $g$ does not depend on
coordinate $i_0$. -/
theorem integral_coord_mul_eq_zero {N H : ℕ} (noise : BoundedNoiseLaw)
    (i₀ : Fin N × Fin H) {g : NoiseArray N H → ℝ}
    (hg_cont : Continuous g)
    (hg_indep : ∀ ω : NoiseArray N H, ∀ t : ℝ, g (Function.update ω i₀ t) = g ω) :
    ∫ ω : NoiseArray N H, ω i₀ * g ω ∂(noiseProductLaw N H noise) = 0 := by
  classical
  have hint : Integrable (fun ω : NoiseArray N H ↦ ω i₀ * g ω) (noiseProductLaw N H noise) :=
    integrable_noiseProductLaw_of_continuous noise ((continuous_apply i₀).mul hg_cont)
  rw [integral_noiseProductLaw_update noise i₀ hint]
  have hzero : ∀ ω : NoiseArray N H,
      ∫ t : ℝ, Function.update ω i₀ t i₀ * g (Function.update ω i₀ t) ∂noise.law = 0 := by
    intro ω
    simp_rw [Function.update_self, hg_indep ω, integral_mul_const, noise.mean_zero, zero_mul]
  simp only [hzero, integral_zero]

/-- Factored second moment $\mathbb{E}[\omega_{i_0}^2 g(\omega)] = \sigma^2 \mathbb{E}[g(\omega)]$
whenever $g$ does not depend on coordinate $i_0$. -/
theorem integral_coord_sq_mul_eq {N H : ℕ} (noise : BoundedNoiseLaw)
    (i₀ : Fin N × Fin H) {g : NoiseArray N H → ℝ}
    (hg_cont : Continuous g)
    (hg_indep : ∀ ω : NoiseArray N H, ∀ t : ℝ, g (Function.update ω i₀ t) = g ω) :
    ∫ ω : NoiseArray N H, ω i₀ ^ 2 * g ω ∂(noiseProductLaw N H noise) =
      noise.σ ^ 2 * ∫ ω : NoiseArray N H, g ω ∂(noiseProductLaw N H noise) := by
  classical
  have hint : Integrable (fun ω : NoiseArray N H ↦ ω i₀ ^ 2 * g ω) (noiseProductLaw N H noise) :=
    integrable_noiseProductLaw_of_continuous noise (((continuous_apply i₀).pow 2).mul hg_cont)
  rw [integral_noiseProductLaw_update noise i₀ hint]
  have hinner : ∀ ω : NoiseArray N H,
      ∫ t : ℝ, Function.update ω i₀ t i₀ ^ 2 * g (Function.update ω i₀ t) ∂noise.law =
        noise.σ ^ 2 * g ω := by
    intro ω
    simp_rw [Function.update_self, hg_indep ω, integral_mul_const, noise.second_moment]
  simp_rw [hinner, integral_const_mul]

/-- Exact mean of a linear combination of i.i.d. noise coordinates. -/
theorem integral_linear_noiseProductLaw {N H : ℕ} (noise : BoundedNoiseLaw)
    (α : Fin N × Fin H → ℝ) :
    ∫ ω : NoiseArray N H, (∑ i : Fin N × Fin H, α i * ω i) ∂(noiseProductLaw N H noise) = 0 := by
  rw [integral_finsetSum (f := fun i (ω : NoiseArray N H) ↦ α i * ω i) Finset.univ (fun i _ ↦
    integrable_noiseProductLaw_of_continuous noise (continuous_const.mul (continuous_apply i)))]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul]
  have h1 := integral_coord_mul_eq_zero noise i (g := fun _ ↦ (1 : ℝ)) continuous_const
    (fun _ _ ↦ rfl)
  simp only [mul_one] at h1
  rw [h1, mul_zero]

/-- Exact second moment
$\mathbb{E}[(\sum_i \alpha_i \varepsilon_i)^2] = \sigma^2 \sum_i \alpha_i^2$. -/
theorem integral_sq_linear_noiseProductLaw {N H : ℕ} (noise : BoundedNoiseLaw)
    (α : Fin N × Fin H → ℝ) :
    ∫ ω : NoiseArray N H, (∑ i : Fin N × Fin H, α i * ω i) ^ 2 ∂(noiseProductLaw N H noise) =
      noise.σ ^ 2 * ∑ i : Fin N × Fin H, α i ^ 2 := by
  classical
  have hexpand : ∀ ω : NoiseArray N H,
      (∑ i : Fin N × Fin H, α i * ω i) ^ 2 =
        ∑ i : Fin N × Fin H, ∑ j : Fin N × Fin H, (α i * α j) * (ω i * ω j) := by
    intro ω
    rw [sq]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ (fun i _ ↦
    integrable_noiseProductLaw_of_continuous noise (by fun_prop))]
  have hrow : ∀ i : Fin N × Fin H,
      ∫ ω : NoiseArray N H, ∑ j : Fin N × Fin H, (α i * α j) * (ω i * ω j)
          ∂(noiseProductLaw N H noise) =
        noise.σ ^ 2 * α i ^ 2 := by
    intro i
    rw [integral_finsetSum Finset.univ (fun j _ ↦
      integrable_noiseProductLaw_of_continuous noise (by fun_prop))]
    have hterm : ∀ j : Fin N × Fin H,
        ∫ ω : NoiseArray N H, (α i * α j) * (ω i * ω j) ∂(noiseProductLaw N H noise) =
          if j = i then noise.σ ^ 2 * α i ^ 2 else 0 := by
      intro j
      rw [integral_const_mul]
      by_cases hij : j = i
      · subst hij
        have hsq := integral_coord_sq_mul_eq noise j (g := fun _ ↦ (1 : ℝ)) continuous_const
          (fun _ _ ↦ rfl)
        simp only [mul_one, integral_const, probReal_univ, one_smul] at hsq
        rw [show (fun ω : NoiseArray N H ↦ ω j * ω j) = fun ω ↦ ω j ^ 2 by ext ω; ring, hsq]
        simp only [↓reduceIte]
        ring
      · have hzero := integral_coord_mul_eq_zero noise j (g := fun ω ↦ ω i) (continuous_apply i)
          (fun ω t ↦ Function.update_of_ne (Ne.symm hij) t ω)
        rw [show (fun ω : NoiseArray N H ↦ ω i * ω j) = fun ω ↦ ω j * ω i by ext ω; ring,
          hzero, mul_zero]
        simp [hij]
    simp_rw [hterm]
    simp
  simp_rw [hrow, ← Finset.mul_sum]

/-- Third-moment bound
$|\mathbb{E}[(\sum_i \alpha_i \varepsilon_i)^3]| \le B_\varepsilon^3 \sum_i |\alpha_i|^3$
without noise symmetry. -/
theorem abs_integral_cube_linear_noiseProductLaw_le {N H : ℕ} (noise : BoundedNoiseLaw)
    (α : Fin N × Fin H → ℝ) :
    |∫ ω : NoiseArray N H, (∑ i : Fin N × Fin H, α i * ω i) ^ 3 ∂(noiseProductLaw N H noise)| ≤
      noise.Bε ^ 3 * ∑ i : Fin N × Fin H, |α i| ^ 3 := by
  classical
  have hexpand : ∀ ω : NoiseArray N H,
      (∑ i : Fin N × Fin H, α i * ω i) ^ 3 =
        ∑ i : Fin N × Fin H, ∑ j : Fin N × Fin H, ∑ k : Fin N × Fin H,
          (α i * α j * α k) * (ω i * ω j * ω k) := by
    intro ω
    rw [pow_three]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  have htriple : ∀ i j k : Fin N × Fin H,
      ∫ ω : NoiseArray N H, (α i * α j * α k) * (ω i * ω j * ω k)
          ∂(noiseProductLaw N H noise) =
        if j = i ∧ k = i then α i ^ 3 * ∫ z : ℝ, z ^ 3 ∂noise.law else 0 := by
    intro i j k
    rw [integral_const_mul]
    by_cases hji : j = i
    · by_cases hki : k = i
      · have hid_fn : (fun ω : NoiseArray N H ↦ ω i * ω j * ω k) = fun ω ↦ ω i ^ 3 := by
          ext ω; rw [hji, hki]; ring
        rw [hid_fn, integral_noiseProductLaw_update noise i
          (integrable_noiseProductLaw_of_continuous noise (by fun_prop))]
        have hinner : ∀ ω : NoiseArray N H,
            ∫ t : ℝ, Function.update ω i t i ^ 3 ∂noise.law =
              ∫ z : ℝ, z ^ 3 ∂noise.law := by
          intro ω
          simp_rw [Function.update_self]
        simp_rw [hinner, integral_const, probReal_univ, one_smul]
        simp only [hji, hki, and_self, ↓reduceIte, mul_comm]
        ring
      · have hzero := integral_coord_mul_eq_zero noise k (g := fun ω ↦ ω i * ω j)
          ((continuous_apply i).mul (continuous_apply j))
          (fun ω t ↦ by
            rw [Function.update_of_ne (Ne.symm hki),
              Function.update_of_ne (by rw [hji]; exact Ne.symm hki)])
        rw [show (fun ω : NoiseArray N H ↦ ω i * ω j * ω k) =
          fun ω ↦ ω k * (ω i * ω j) by ext ω; ring, hzero, mul_zero]
        simp [hki]
    · by_cases hkj : k = j
      · have hzero := integral_coord_mul_eq_zero noise i (g := fun ω ↦ ω j * ω k)
          ((continuous_apply j).mul (continuous_apply k))
          (fun ω t ↦ by
            rw [Function.update_of_ne hji, Function.update_of_ne (by rw [hkj]; exact hji)])
        rw [show (fun ω : NoiseArray N H ↦ ω i * ω j * ω k) =
          fun ω ↦ ω i * (ω j * ω k) by ext ω; ring, hzero, mul_zero]
        simp [hji]
      · have hzero := integral_coord_mul_eq_zero noise j (g := fun ω ↦ ω i * ω k)
          ((continuous_apply i).mul (continuous_apply k))
          (fun ω t ↦ by
            rw [Function.update_of_ne (Ne.symm hji), Function.update_of_ne hkj])
        rw [show (fun ω : NoiseArray N H ↦ ω i * ω j * ω k) =
          fun ω ↦ ω j * (ω i * ω k) by ext ω; ring, hzero, mul_zero]
        simp [hji]
  have hid :
      ∫ ω : NoiseArray N H, (∑ i : Fin N × Fin H, α i * ω i) ^ 3 ∂(noiseProductLaw N H noise) =
        (∫ z : ℝ, z ^ 3 ∂noise.law) * ∑ i : Fin N × Fin H, α i ^ 3 := by
    simp_rw [hexpand]
    rw [integral_finsetSum Finset.univ (fun i _ ↦
      integrable_noiseProductLaw_of_continuous noise (by fun_prop))]
    have h1 : ∀ i : Fin N × Fin H,
        ∫ ω : NoiseArray N H, ∑ j : Fin N × Fin H, ∑ k : Fin N × Fin H,
            (α i * α j * α k) * (ω i * ω j * ω k) ∂(noiseProductLaw N H noise) =
          α i ^ 3 * ∫ z : ℝ, z ^ 3 ∂noise.law := by
      intro i
      rw [integral_finsetSum Finset.univ (fun j _ ↦
        integrable_noiseProductLaw_of_continuous noise (by fun_prop))]
      have h2 : ∀ j : Fin N × Fin H,
          ∫ ω : NoiseArray N H, ∑ k : Fin N × Fin H,
              (α i * α j * α k) * (ω i * ω j * ω k) ∂(noiseProductLaw N H noise) =
            if j = i then α i ^ 3 * ∫ z : ℝ, z ^ 3 ∂noise.law else 0 := by
        intro j
        rw [integral_finsetSum Finset.univ (fun k _ ↦
          integrable_noiseProductLaw_of_continuous noise (by fun_prop))]
        simp_rw [htriple]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      simp_rw [h2]
      simp
    simp_rw [h1, ← Finset.sum_mul, mul_comm]
  rw [hid, abs_mul]
  have hsum_abs : |∑ i : Fin N × Fin H, α i ^ 3| ≤ ∑ i : Fin N × Fin H, |α i| ^ 3 := by
    have h := Finset.abs_sum_le_sum_abs (fun i : Fin N × Fin H ↦ α i ^ 3) Finset.univ
    simpa only [abs_pow] using h
  have hB3 : 0 ≤ noise.Bε ^ 3 := pow_nonneg noise.Bε_nonneg 3
  calc |∫ z : ℝ, z ^ 3 ∂noise.law| * |∑ i : Fin N × Fin H, α i ^ 3|
      ≤ noise.Bε ^ 3 * |∑ i : Fin N × Fin H, α i ^ 3| :=
        mul_le_mul_of_nonneg_right noise.abs_third_moment_le (abs_nonneg _)
    _ ≤ noise.Bε ^ 3 * ∑ i : Fin N × Fin H, |α i| ^ 3 :=
        mul_le_mul_of_nonneg_left hsum_abs hB3

private lemma integral_quad_coord_isolated {N H : ℕ} (noise : BoundedNoiseLaw)
    {a b c d : Fin N × Fin H} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    ∫ ω : NoiseArray N H, ω a * ω b * ω c * ω d ∂(noiseProductLaw N H noise) = 0 := by
  have hzero := integral_coord_mul_eq_zero noise a (g := fun ω ↦ ω b * ω c * ω d) (by fun_prop)
    (fun ω t ↦ by
      rw [Function.update_of_ne hab.symm, Function.update_of_ne hac.symm,
        Function.update_of_ne had.symm])
  rw [show (fun ω : NoiseArray N H ↦ ω a * ω b * ω c * ω d) =
    fun ω ↦ ω a * (ω b * ω c * ω d) by ext ω; ring, hzero]

private theorem integral_quad_coord_le {N H : ℕ} (noise : BoundedNoiseLaw)
    (i j k l : Fin N × Fin H) :
    ∫ ω : NoiseArray N H, ω i * ω j * ω k * ω l ∂(noiseProductLaw N H noise) ≤
      ((if i = j ∧ k = l then 1 else 0) +
       (if i = k ∧ j = l then 1 else 0) +
       (if i = l ∧ j = k then 1 else 0)) * noise.Bε ^ 4 := by
  classical
  have hpair_sq : ∀ p q : Fin N × Fin H,
      ∫ ω : NoiseArray N H, ω p ^ 2 * ω q ^ 2 ∂(noiseProductLaw N H noise) ≤ noise.Bε ^ 4 := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      have hint : Integrable (fun ω : NoiseArray N H ↦ ω p ^ 2 * ω p ^ 2)
          (noiseProductLaw N H noise) :=
        integrable_noiseProductLaw_of_continuous noise (by fun_prop)
      rw [integral_noiseProductLaw_update noise p hint]
      have hinner : ∀ ω : NoiseArray N H,
          ∫ t : ℝ, Function.update ω p t p ^ 2 * Function.update ω p t p ^ 2 ∂noise.law =
            ∫ z : ℝ, z ^ 4 ∂noise.law := by
        intro ω
        simp_rw [Function.update_self, show ∀ t : ℝ, t ^ 2 * t ^ 2 = t ^ 4 by intro t; ring]
      simp_rw [hinner, integral_const, probReal_univ, one_smul]
      exact noise.fourth_moment_le
    · have h1 := integral_coord_sq_mul_eq noise p (g := fun ω ↦ ω q ^ 2)
        ((continuous_apply q).pow 2) (fun ω t ↦ by rw [Function.update_of_ne (Ne.symm hpq)])
      have h2 := integral_coord_sq_mul_eq noise q (g := fun _ ↦ (1 : ℝ)) continuous_const
        (fun _ _ ↦ rfl)
      simp only [mul_one, integral_const, probReal_univ, one_smul] at h2
      rw [h1, h2]
      have hsq : noise.σ ^ 2 ≤ noise.Bε ^ 2 :=
        pow_le_pow_left₀ noise.σ_nonneg noise.σ_le_Bε 2
      nlinarith [sq_nonneg noise.σ, sq_nonneg noise.Bε]
  have hB4 : 0 ≤ noise.Bε ^ 4 := by positivity
  by_cases hij : i = j
  · by_cases hkl : k = l
    · subst hij hkl
      have hval : ∫ ω : NoiseArray N H, ω i * ω i * ω k * ω k ∂(noiseProductLaw N H noise) ≤
          noise.Bε ^ 4 := by
        simpa only [show ∀ ω : NoiseArray N H, ω i * ω i * ω k * ω k = ω i ^ 2 * ω k ^ 2 by
          intro ω; ring] using hpair_sq i k
      have hcoeff : (1 : ℝ) ≤ (if i = i ∧ k = k then 1 else 0) +
          (if i = k ∧ i = k then 1 else 0) + (if i = k ∧ i = k then 1 else 0) := by
        simp only [and_self, ↓reduceIte]
        have h01 : (0 : ℝ) ≤ if i = k then 1 else 0 := by positivity
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcoeff hB4
      rw [one_mul] at hmul
      exact hval.trans hmul
    · have hzero :
          ∫ ω : NoiseArray N H, ω i * ω j * ω k * ω l ∂(noiseProductLaw N H noise) = 0 := by
        subst hij
        by_cases hik : i = k
        · subst hik
          rw [show (fun ω : NoiseArray N H ↦ ω i * ω i * ω i * ω l) =
            fun ω ↦ ω l * ω i * ω i * ω i by ext ω; ring]
          exact integral_quad_coord_isolated noise (Ne.symm hkl) (Ne.symm hkl) (Ne.symm hkl)
        · rw [show (fun ω : NoiseArray N H ↦ ω i * ω i * ω k * ω l) =
            fun ω ↦ ω k * ω i * ω i * ω l by ext ω; ring]
          exact integral_quad_coord_isolated noise (Ne.symm hik) (Ne.symm hik) hkl
      rw [hzero]
      positivity
  · by_cases hik : i = k
    · by_cases hjl : j = l
      · subst hik hjl
        have hval : ∫ ω : NoiseArray N H, ω i * ω j * ω i * ω j ∂(noiseProductLaw N H noise) ≤
            noise.Bε ^ 4 := by
          simpa only [show ∀ ω : NoiseArray N H, ω i * ω j * ω i * ω j = ω i ^ 2 * ω j ^ 2 by
            intro ω; ring] using hpair_sq i j
        have hcoeff : (1 : ℝ) ≤ (if i = j ∧ i = j then 1 else 0) +
            (if i = i ∧ j = j then 1 else 0) + (if i = j ∧ j = i then 1 else 0) := by
          simp only [and_self, ↓reduceIte]
          have h01 : (0 : ℝ) ≤ if i = j then 1 else 0 := by positivity
          have h02 : (0 : ℝ) ≤ if i = j ∧ j = i then 1 else 0 := by positivity
          linarith
        have hmul := mul_le_mul_of_nonneg_right hcoeff hB4
        rw [one_mul] at hmul
        exact hval.trans hmul
      · have hzero :
            ∫ ω : NoiseArray N H, ω i * ω j * ω k * ω l ∂(noiseProductLaw N H noise) = 0 := by
          subst hik
          rw [show (fun ω : NoiseArray N H ↦ ω i * ω j * ω i * ω l) =
            fun ω ↦ ω j * ω i * ω i * ω l by ext ω; ring]
          exact integral_quad_coord_isolated noise (Ne.symm hij) (Ne.symm hij) hjl
        rw [hzero]
        positivity
    · by_cases hil : i = l
      · by_cases hjk : j = k
        · subst hil hjk
          have hval : ∫ ω : NoiseArray N H, ω i * ω j * ω j * ω i ∂(noiseProductLaw N H noise) ≤
              noise.Bε ^ 4 := by
            simpa only [show ∀ ω : NoiseArray N H, ω i * ω j * ω j * ω i = ω i ^ 2 * ω j ^ 2 by
              intro ω; ring] using hpair_sq i j
          have hcoeff : (1 : ℝ) ≤ (if i = j ∧ j = i then 1 else 0) +
              (if i = j ∧ j = i then 1 else 0) + (if i = i ∧ j = j then 1 else 0) := by
            simp only [and_self, ↓reduceIte]
            have h01 : (0 : ℝ) ≤ if i = j ∧ j = i then 1 else 0 := by positivity
            linarith
          have hmul := mul_le_mul_of_nonneg_right hcoeff hB4
          rw [one_mul] at hmul
          exact hval.trans hmul
        · have hzero :
              ∫ ω : NoiseArray N H, ω i * ω j * ω k * ω l ∂(noiseProductLaw N H noise) = 0 := by
            subst hil
            rw [show (fun ω : NoiseArray N H ↦ ω i * ω j * ω k * ω i) =
              fun ω ↦ ω j * ω i * ω k * ω i by ext ω; ring]
            exact integral_quad_coord_isolated noise (Ne.symm hij) hjk (Ne.symm hij)
          rw [hzero]
          positivity
      · rw [integral_quad_coord_isolated noise hij hik hil]
        positivity

private lemma sum_delta_quad {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι → ι → ι → ℝ) :
    (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      (if i = j ∧ k = l then (1 : ℝ) else 0) * f i j k l) =
      ∑ i : ι, ∑ k : ι, f i i k k := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hj : ∀ j : ι,
      (∑ k : ι, ∑ l : ι, (if i = j ∧ k = l then (1 : ℝ) else 0) * f i j k l) =
        if j = i then ∑ k : ι, f i i k k else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [true_and, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hl : ∀ l : ι,
          (if k = l then (1 : ℝ) else 0) * f j j k l = if l = k then f j j k k else 0 := by
        intro l
        by_cases hlk : l = k
        · subst hlk; simp
        · simp [Ne.symm hlk, hlk]
      simp [hl]
    · have hzero : ∀ k l : ι, (if i = j ∧ k = l then (1 : ℝ) else 0) * f i j k l = 0 := by
        intro k l
        simp [Ne.symm hji]
      simp only [hji, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ hzero k l
  simp only [hj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Fourth-moment bound
$\mathbb{E}[(\sum_i \alpha_i \varepsilon_i)^4] \le 3 B_\varepsilon^4 (\sum_i \alpha_i^2)^2$
without noise symmetry. -/
theorem integral_pow_four_linear_noiseProductLaw_le {N H : ℕ} (noise : BoundedNoiseLaw)
    (α : Fin N × Fin H → ℝ) :
    ∫ ω : NoiseArray N H, (∑ i : Fin N × Fin H, α i * ω i) ^ 4 ∂(noiseProductLaw N H noise) ≤
      3 * noise.Bε ^ 4 * (∑ i : Fin N × Fin H, α i ^ 2) ^ 2 := by
  classical
  have hexpand : ∀ ω : NoiseArray N H,
      (∑ i : Fin N × Fin H, α i * ω i) ^ 4 =
        ∑ i : Fin N × Fin H, ∑ j : Fin N × Fin H, ∑ k : Fin N × Fin H, ∑ l : Fin N × Fin H,
          (α i * α j * α k * α l) * (ω i * ω j * ω k * ω l) := by
    intro ω
    have hsq2 : (∑ i : Fin N × Fin H, α i * ω i) ^ 2 =
        ∑ i : Fin N × Fin H, ∑ j : Fin N × Fin H, α i * ω i * (α j * ω j) := by
      rw [sq]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hsq2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hterm : ∀ i j k l : Fin N × Fin H,
      ∫ ω : NoiseArray N H, (α i * α j * α k * α l) * (ω i * ω j * ω k * ω l)
          ∂(noiseProductLaw N H noise) ≤
        ((if i = j ∧ k = l then 1 else 0) +
         (if i = k ∧ j = l then 1 else 0) +
         (if i = l ∧ j = k then 1 else 0)) * (α i * α j * α k * α l) * noise.Bε ^ 4 := by
    intro i j k l
    rw [integral_const_mul]
    by_cases h1 : i = j ∧ k = l
    · rcases h1 with ⟨rfl, rfl⟩
      have hpos : 0 ≤ α i * α i * α k * α k := by
        rw [show α i * α i * α k * α k = α i ^ 2 * α k ^ 2 by ring]
        positivity
      calc (α i * α i * α k * α k) *
            ∫ ω : NoiseArray N H, ω i * ω i * ω k * ω k ∂(noiseProductLaw N H noise)
          ≤ (α i * α i * α k * α k) *
              (((if i = i ∧ k = k then 1 else 0) + (if i = k ∧ i = k then 1 else 0) +
                (if i = k ∧ i = k then 1 else 0)) * noise.Bε ^ 4) :=
            mul_le_mul_of_nonneg_left (integral_quad_coord_le noise i i k k) hpos
        _ = _ := by ring
    · by_cases h2 : i = k ∧ j = l
      · rcases h2 with ⟨rfl, rfl⟩
        have hpos : 0 ≤ α i * α j * α i * α j := by
          rw [show α i * α j * α i * α j = α i ^ 2 * α j ^ 2 by ring]
          positivity
        calc (α i * α j * α i * α j) *
              ∫ ω : NoiseArray N H, ω i * ω j * ω i * ω j ∂(noiseProductLaw N H noise)
            ≤ (α i * α j * α i * α j) *
                (((if i = j ∧ i = j then 1 else 0) + (if i = i ∧ j = j then 1 else 0) +
                  (if i = j ∧ j = i then 1 else 0)) * noise.Bε ^ 4) :=
              mul_le_mul_of_nonneg_left (integral_quad_coord_le noise i j i j) hpos
          _ = _ := by ring
      · by_cases h3 : i = l ∧ j = k
        · rcases h3 with ⟨rfl, rfl⟩
          have hpos : 0 ≤ α i * α j * α j * α i := by
            rw [show α i * α j * α j * α i = α i ^ 2 * α j ^ 2 by ring]
            positivity
          calc (α i * α j * α j * α i) *
                ∫ ω : NoiseArray N H, ω i * ω j * ω j * ω i ∂(noiseProductLaw N H noise)
              ≤ (α i * α j * α j * α i) *
                  (((if i = j ∧ j = i then 1 else 0) + (if i = j ∧ j = i then 1 else 0) +
                    (if i = i ∧ j = j then 1 else 0)) * noise.Bε ^ 4) :=
                mul_le_mul_of_nonneg_left (integral_quad_coord_le noise i j j i) hpos
            _ = _ := by ring
        · have hzero_lhs :
              ∫ ω : NoiseArray N H, ω i * ω j * ω k * ω l ∂(noiseProductLaw N H noise) = 0 := by
            by_cases hij : i = j
            · by_cases hik : i = k
              · have hkl : k ≠ l := fun h ↦ h1 ⟨hij, h⟩
                subst hij hik
                rw [show (fun ω : NoiseArray N H ↦ ω i * ω i * ω i * ω l) =
                  fun ω ↦ ω l * ω i * ω i * ω i by ext ω; ring]
                exact integral_quad_coord_isolated noise (Ne.symm hkl) (Ne.symm hkl) (Ne.symm hkl)
              · have hkl : k ≠ l := fun h ↦ h1 ⟨hij, h⟩
                subst hij
                rw [show (fun ω : NoiseArray N H ↦ ω i * ω i * ω k * ω l) =
                  fun ω ↦ ω k * ω i * ω i * ω l by ext ω; ring]
                exact integral_quad_coord_isolated noise (Ne.symm hik) (Ne.symm hik) hkl
            · by_cases hik : i = k
              · have hjl : j ≠ l := fun h ↦ h2 ⟨hik, h⟩
                by_cases hil : i = l
                · subst hik hil
                  rw [show (fun ω : NoiseArray N H ↦ ω i * ω j * ω i * ω i) =
                    fun ω ↦ ω j * ω i * ω i * ω i by ext ω; ring]
                  exact integral_quad_coord_isolated noise
                    (Ne.symm hij) (Ne.symm hij) (Ne.symm hij)
                · subst hik
                  rw [show (fun ω : NoiseArray N H ↦ ω i * ω j * ω i * ω l) =
                    fun ω ↦ ω j * ω i * ω i * ω l by ext ω; ring]
                  exact integral_quad_coord_isolated noise (Ne.symm hij) (Ne.symm hij) hjl
              · by_cases hil : i = l
                · have hjk : j ≠ k := fun h ↦ h3 ⟨hil, h⟩
                  subst hil
                  rw [show (fun ω : NoiseArray N H ↦ ω i * ω j * ω k * ω i) =
                    fun ω ↦ ω j * ω i * ω k * ω i by ext ω; ring]
                  exact integral_quad_coord_isolated noise (Ne.symm hij) hjk (Ne.symm hij)
                · exact integral_quad_coord_isolated noise hij hik hil
          simp only [h1, ↓reduceIte, h2, h3, add_zero, zero_mul, hzero_lhs, mul_zero, le_refl]
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ (fun i _ ↦
    integrable_noiseProductLaw_of_continuous noise (by fun_prop))]
  have hsum1 :
      ∑ i : Fin N × Fin H, ∫ ω : NoiseArray N H,
          ∑ j : Fin N × Fin H, ∑ k : Fin N × Fin H, ∑ l : Fin N × Fin H,
            (α i * α j * α k * α l) * (ω i * ω j * ω k * ω l) ∂(noiseProductLaw N H noise) ≤
        ∑ i : Fin N × Fin H, ∑ j : Fin N × Fin H, ∑ k : Fin N × Fin H, ∑ l : Fin N × Fin H,
          ((if i = j ∧ k = l then 1 else 0) +
           (if i = k ∧ j = l then 1 else 0) +
           (if i = l ∧ j = k then 1 else 0)) * (α i * α j * α k * α l) * noise.Bε ^ 4 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ (fun j _ ↦
      integrable_noiseProductLaw_of_continuous noise (by fun_prop))]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ (fun k _ ↦
      integrable_noiseProductLaw_of_continuous noise (by fun_prop))]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [integral_finsetSum Finset.univ (fun l _ ↦
      integrable_noiseProductLaw_of_continuous noise (by fun_prop))]
    exact Finset.sum_le_sum fun l _ ↦ hterm i j k l
  refine hsum1.trans_eq ?_
  have hsq_sum :
      (∑ i : Fin N × Fin H, ∑ k : Fin N × Fin H, (α i * α i * α k * α k) * noise.Bε ^ 4) =
        noise.Bε ^ 4 * (∑ i : Fin N × Fin H, α i ^ 2) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib]
  have hs1 :
      (∑ i : Fin N × Fin H, ∑ j : Fin N × Fin H, ∑ k : Fin N × Fin H, ∑ l : Fin N × Fin H,
        (if i = j ∧ k = l then (1 : ℝ) else 0) * (α i * (α j * (α k * (α l * noise.Bε ^ 4))))) =
        noise.Bε ^ 4 * (∑ i : Fin N × Fin H, α i ^ 2) ^ 2 := by
    rw [sum_delta_quad (fun i j k l ↦ α i * (α j * (α k * (α l * noise.Bε ^ 4))))]
    simpa only [← mul_assoc] using hsq_sum
  have hs2 :
      (∑ i : Fin N × Fin H, ∑ j : Fin N × Fin H, ∑ k : Fin N × Fin H, ∑ l : Fin N × Fin H,
        (if i = k ∧ j = l then (1 : ℝ) else 0) * (α i * (α j * (α k * (α l * noise.Bε ^ 4))))) =
        noise.Bε ^ 4 * (∑ i : Fin N × Fin H, α i ^ 2) ^ 2 := by
    rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm),
      sum_delta_quad (fun i k j l ↦ α i * (α j * (α k * (α l * noise.Bε ^ 4))))]
    simpa only [show ∀ i k : Fin N × Fin H,
      α i * (α k * (α i * (α k * noise.Bε ^ 4))) = (α i * α i * α k * α k) * noise.Bε ^ 4 by
      intro i k; ring] using hsq_sum
  have hs3 :
      (∑ i : Fin N × Fin H, ∑ j : Fin N × Fin H, ∑ k : Fin N × Fin H, ∑ l : Fin N × Fin H,
        (if i = l ∧ j = k then (1 : ℝ) else 0) * (α i * (α j * (α k * (α l * noise.Bε ^ 4))))) =
        noise.Bε ^ 4 * (∑ i : Fin N × Fin H, α i ^ 2) ^ 2 := by
    rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm),
      Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm),
      sum_delta_quad (fun i l j k ↦ α i * (α j * (α k * (α l * noise.Bε ^ 4))))]
    simpa only [show ∀ i l : Fin N × Fin H,
      α i * (α l * (α l * (α i * noise.Bε ^ 4))) = (α i * α i * α l * α l) * noise.Bε ^ 4 by
      intro i l; ring] using hsq_sum
  rw [hs1, hs2, hs3]
  ring

/-- Almost-sure magnitude bound $|\sum_i \alpha_i \omega_i| \le B_\varepsilon \sum_i |\alpha_i|$
under `noiseProductLaw`. -/
theorem ae_abs_linear_noiseProductLaw_le {N H : ℕ} (noise : BoundedNoiseLaw)
    (α : Fin N × Fin H → ℝ) :
    ∀ᵐ ω ∂(noiseProductLaw N H noise),
      |∑ i : Fin N × Fin H, α i * ω i| ≤ noise.Bε * ∑ i : Fin N × Fin H, |α i| := by
  filter_upwards [ae_bounded_noiseProductLaw N H noise] with ω hω
  calc |∑ i : Fin N × Fin H, α i * ω i|
      ≤ ∑ i : Fin N × Fin H, |α i * ω i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N × Fin H, |α i| * noise.Bε := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hω i) (abs_nonneg _)
    _ = noise.Bε * ∑ i : Fin N × Fin H, |α i| := by
        rw [← Finset.sum_mul, mul_comm]

/-- Arbitrary-order envelope moment bound
$\mathbb{E}[|\sum_i \alpha_i \varepsilon_i|^k] \le (B_\varepsilon \sum_i |\alpha_i|)^k$. -/
theorem integral_abs_pow_linear_noiseProductLaw_le {N H : ℕ} (noise : BoundedNoiseLaw)
    (α : Fin N × Fin H → ℝ) (k : ℕ) :
    ∫ ω : NoiseArray N H, |∑ i : Fin N × Fin H, α i * ω i| ^ k ∂(noiseProductLaw N H noise) ≤
      (noise.Bε * ∑ i : Fin N × Fin H, |α i|) ^ k := by
  calc ∫ ω : NoiseArray N H, |∑ i : Fin N × Fin H, α i * ω i| ^ k ∂(noiseProductLaw N H noise)
      ≤ ∫ _ : NoiseArray N H, (noise.Bε * ∑ i : Fin N × Fin H, |α i|) ^ k
          ∂(noiseProductLaw N H noise) := by
        refine integral_mono_ae (integrable_noiseProductLaw_of_continuous noise (by fun_prop))
          (integrable_const _) ?_
        filter_upwards [ae_abs_linear_noiseProductLaw_le noise α] with ω hω
        exact pow_le_pow_left₀ (abs_nonneg _) hω k
    _ = (noise.Bε * ∑ i : Fin N × Fin H, |α i|) ^ k := by simp

/-- Coordinate-replacement expectation bound (Equation `eq:coord-replace`):
if $G$ is continuous and $|G(\omega) - G(\mathrm{update}\,\omega\,i_0\,0)| \le C |\omega_{i_0}|$,
then $|\mathbb{E}[\omega_{i_0} G(\omega)]| \le C \sigma^2$. -/
theorem abs_integral_coord_mul_le_of_update {N H : ℕ} (noise : BoundedNoiseLaw)
    (i₀ : Fin N × Fin H) {G : NoiseArray N H → ℝ} (hG_cont : Continuous G) {C : ℝ}
    (hdiff : ∀ ω : NoiseArray N H, |G ω - G (Function.update ω i₀ 0)| ≤ C * |ω i₀|) :
    |∫ ω : NoiseArray N H, ω i₀ * G ω ∂(noiseProductLaw N H noise)| ≤ C * noise.σ ^ 2 := by
  classical
  let G₀ : NoiseArray N H → ℝ := fun ω ↦ G (Function.update ω i₀ 0)
  have hG₀_cont : Continuous G₀ := by
    refine hG_cont.comp (continuous_pi fun i ↦ ?_)
    by_cases hi : i = i₀
    · subst hi; simp only [Function.update_self]; exact continuous_const
    · simp only [Function.update_of_ne hi]; exact continuous_apply i
  have hG₀_indep : ∀ ω : NoiseArray N H, ∀ t : ℝ, G₀ (Function.update ω i₀ t) = G₀ ω := by
    intro ω t
    dsimp only [G₀]
    rw [Function.update_idem]
  have h0 : ∫ ω : NoiseArray N H, ω i₀ * G₀ ω ∂(noiseProductLaw N H noise) = 0 :=
    integral_coord_mul_eq_zero noise i₀ hG₀_cont hG₀_indep
  have hint1 : Integrable (fun ω : NoiseArray N H ↦ ω i₀ * G ω) (noiseProductLaw N H noise) :=
    integrable_noiseProductLaw_of_continuous noise ((continuous_apply i₀).mul hG_cont)
  have hint2 : Integrable (fun ω : NoiseArray N H ↦ ω i₀ * G₀ ω) (noiseProductLaw N H noise) :=
    integrable_noiseProductLaw_of_continuous noise ((continuous_apply i₀).mul hG₀_cont)
  have hsub : ∫ ω : NoiseArray N H, ω i₀ * G ω ∂(noiseProductLaw N H noise) =
      ∫ ω : NoiseArray N H, ω i₀ * (G ω - G₀ ω) ∂(noiseProductLaw N H noise) := by
    simp_rw [mul_sub, integral_sub hint1 hint2, h0, sub_zero]
  rw [hsub]
  have hint_sq : Integrable (fun ω : NoiseArray N H ↦ C * ω i₀ ^ 2)
      (noiseProductLaw N H noise) :=
    integrable_noiseProductLaw_of_continuous noise
      (continuous_const.mul ((continuous_apply i₀).pow 2))
  calc |∫ ω : NoiseArray N H, ω i₀ * (G ω - G₀ ω) ∂(noiseProductLaw N H noise)|
      ≤ ∫ ω : NoiseArray N H, |ω i₀ * (G ω - G₀ ω)| ∂(noiseProductLaw N H noise) := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω ↦ ω i₀ * (G ω - G₀ ω))
    _ ≤ ∫ ω : NoiseArray N H, C * ω i₀ ^ 2 ∂(noiseProductLaw N H noise) := by
          refine integral_mono_ae
            (integrable_noiseProductLaw_of_continuous noise
              (((continuous_apply i₀).mul (hG_cont.sub hG₀_cont)).abs))
            hint_sq (.of_forall fun ω ↦ ?_)
          dsimp only
          rw [abs_mul]
          calc |ω i₀| * |G ω - G₀ ω|
              ≤ |ω i₀| * (C * |ω i₀|) :=
                mul_le_mul_of_nonneg_left (hdiff ω) (abs_nonneg _)
            _ = C * |ω i₀| ^ 2 := by ring
            _ = C * ω i₀ ^ 2 := by rw [sq_abs]
    _ = C * noise.σ ^ 2 := by
          rw [integral_const_mul]
          have hsq := integral_coord_sq_mul_eq noise i₀ (g := fun _ ↦ (1 : ℝ)) continuous_const
            (fun _ _ ↦ rfl)
          simp only [mul_one, integral_const, probReal_univ, one_smul] at hsq
          rw [hsq]

end Papers.arxiv_2608_26765
