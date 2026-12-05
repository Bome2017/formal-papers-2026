module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.LinearResponse
public import PaperLib.Probability.MarkovProcess.ErgodicAveraging

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Transient Relaxation to Equilibrium and Pushforward Distributions (§6.2)

This module formalizes the first part of Section 6.2 (`\label{sec:transient_subtraction}`,
lines 1649–1690) of `arXiv:2605.10507` under standard Lean axioms:

1. Perturbative Green–Kubo expansion and $\eta \to 0$ convergence for equilibrium reference
   dynamics started from a perturbed initial law $\widetilde{\pi}_\eta = (1 + \eta S)\pi +
   \mathrm{O}(\eta^2)$ (`transientRelaxation_expansion_and_tendsto`,
   `transientRelaxation_markovProcess_tendsto`).
2. Deterministic pushforward maps $\Phi_\eta(x) = x + \eta \varphi_1(x)$ (`transientPushforward`),
   change-of-variables integration (`integral_map_transientPushforward`), and the concrete
   underdamped Langevin momentum shift $\Phi_\eta(q, p) = (q, p + \eta F(q))$
   (`underdampedPushforward`), including Lebesgue measure preservation, exact Radon–Nikodym
   density with respect to `canonicalPhaseMeasure`, and uniform $L^2(\mu)$ second-order remainder
   bounds (`map_underdampedPushforward_canonicalPhaseMeasure`,
   `underdampedPushforward_density_expansion_L2`).

## Main declarations

* `Papers.«arxiv-2605.10507».transientRelaxation_expansion_and_tendsto`,
  `Papers.«arxiv-2605.10507».transientRelaxation_markovProcess_tendsto`: transient relaxation
  Green–Kubo asymptotic expansion and $\eta \to 0$ limit.
* `Papers.«arxiv-2605.10507».transientPushforward`,
  `Papers.«arxiv-2605.10507».integral_map_transientPushforward`,
  `Papers.«arxiv-2605.10507».isProbabilityMeasure_map_transientPushforward`: deterministic
  pushforward map and image-measure properties.
* `Papers.«arxiv-2605.10507».underdampedPushforward`,
  `Papers.«arxiv-2605.10507».measurePreserving_underdampedPushforward_volume`,
  `Papers.«arxiv-2605.10507».map_underdampedPushforward_canonicalPhaseMeasure`,
  `Papers.«arxiv-2605.10507».underdampedPushforward_density_expansion_L2`: underdamped Langevin
  momentum pushforward, exact density ratio, and uniform $L^2(\mu)$ remainder estimate.

## Source correspondence

* `noneq_review.tex` §6.2 (`\label{sec:transient_subtraction}`, L1649–1690, including
  `\label{eq:init_dist}`, `\label{eq:transient_def}`, `\label{eq:gk_equiv2}`,
  `\label{eq:deterministic_map}`, `\label{eq:Phi_map}`):
  `transientRelaxation_expansion_and_tendsto`, `transientRelaxation_markovProcess_tendsto`,
  `transientPushforward`, `integral_map_transientPushforward`,
  `isProbabilityMeasure_map_transientPushforward`, `underdampedPushforward`,
  `measurePreserving_underdampedPushforward_volume`,
  `map_underdampedPushforward_canonicalPhaseMeasure`,
  `underdampedPushforward_density_expansion_L2`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_10507

section TransientRelaxation

private lemma inner_lp_eq_integral_mul {X : Type*} [MeasurableSpace X] (π : Measure X)
    (f g : Lp ℝ 2 π) :
    ⟪f, g⟫_ℝ = ∫ x, (f : X → ℝ) x * (g : X → ℝ) x ∂π := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [RCLike.inner_apply, mul_comm])

private lemma integral_exp_neg_mul_Ioi_zero {κ : ℝ} (hκ : 0 < κ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-κ * t) = κ⁻¹ := by
  have hlim : Tendsto (fun t : ℝ ↦ -Real.exp (-κ * t) / κ) atTop (𝓝 (-0 / κ)) := by
    refine Tendsto.div_const (Tendsto.neg ?_) _
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hκ))
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0)
    (fun x _ ↦ by simpa [hκ.ne', neg_mul] using
      ((hasDerivAt_id x).const_mul κ).neg.exp.neg.div_const κ)
    (fun x _ ↦ (Real.exp_pos _).le) hlim
  simp_rw [neg_mul] at hint ⊢
  rw [hint]; simp [div_eq_mul_inv]

/-- **Transient relaxation Green–Kubo expansion**:
starting the reference semigroup $(e^{t\mathcal{L}_0})_{t \ge 0}$ on $L_0^2(\pi)$ from a
perturbed initial measure $\widetilde{\pi}_\eta = (1 + \eta S + \eta^2 \mathrm{rem}_\eta)\pi$
with uniform $L^2(\pi)$ remainder bound yields $\eta^{-1} \int_0^\infty
\int_{\mathcal{X}} (e^{t\mathcal{L}_0} R)\,\mathrm{d}\widetilde{\pi}_\eta\,\mathrm{d}t =
\int_0^\infty \langle S, e^{t\mathcal{L}_0} R\rangle_{L^2(\pi)}\,\mathrm{d}t + \mathrm{O}(\eta)$,
converging to the Green–Kubo transport coefficient as $\eta \to 0$. -/
theorem transientRelaxation_expansion_and_tendsto {X : Type*} [MeasurableSpace X] (π : Measure X)
    [IsProbabilityMeasure π]
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    {κ C : ℝ} (hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C)
    (s_lp : Lp ℝ 2 π) (r : zeroMeanL2 π)
    (πtilde : ℝ → Measure X) (rem : ℝ → X → ℝ) (C_rem : ℝ) (hC_rem : 0 ≤ C_rem)
    (h_dens : ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      πtilde η = π.withDensity
        (fun x ↦ ENNReal.ofReal (1 + η * (s_lp : X → ℝ) x + η ^ 2 * rem η x)))
    (h_meas : ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      Measurable (fun x ↦ 1 + η * (s_lp : X → ℝ) x + η ^ 2 * rem η x))
    (h_nn : ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      ∀ᵐ x ∂π, 0 ≤ 1 + η * (s_lp : X → ℝ) x + η ^ 2 * rem η x)
    (h_rem : ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      MemLp (rem η) 2 π ∧ ∫ x, (rem η x) ^ 2 ∂π ≤ C_rem ^ 2) :
    (∀ᶠ η in 𝓝[≠] (0 : ℝ),
      (∀ t : ℝ, 0 ≤ t →
        Integrable (fun x ↦ ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x)
          (πtilde η) ∧
        η⁻¹ * ∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x ∂(πtilde η) =
          ⟪s_lp, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ +
            η * ∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x *
              rem η x ∂π) ∧
      IntegrableOn (fun t : ℝ ↦
        ∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x ∂(πtilde η))
        (Set.Ioi 0) ∧
      |η⁻¹ * (∫ t in Set.Ioi (0 : ℝ),
            ∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x ∂(πtilde η)) -
          ∫ t in Set.Ioi (0 : ℝ),
            ⟪s_lp, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ| ≤
        |η| * (C * ‖(r : Lp ℝ 2 π)‖ * C_rem / κ)) ∧
    Tendsto (fun η ↦ η⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
        ∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x ∂(πtilde η))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ t in Set.Ioi (0 : ℝ),
        ⟪s_lp, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ)) ∧
    (∫ t in Set.Ioi (0 : ℝ),
        ⟪s_lp, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ =
      ⟪s_lp, ((T₀.resolvent hb 0 (neg_lt_zero.mpr hκ) r : zeroMeanL2 π) :
        Lp ℝ 2 π)⟫_ℝ) := by
  have hgk := greenKubo_semigroup_eq_resolvent π T₀ hκ hb s_lp r
  have hint_gk := hgk.2.1
  have hgk_res := hgk.2.2.1
  have hC0 : 0 ≤ C := zero_le_one.trans hb.one_le
  have hnorm_bound (t : ℝ) (ht : 0 ≤ t) :
      ‖((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)‖ ≤
        C * Real.exp (-κ * t) * ‖(r : Lp ℝ 2 π)‖ := by
    have hb1 := (T₀.realOperator t).le_opNorm r
    have hb2 := hb.bound t ht
    exact hb1.trans (mul_le_mul_of_nonneg_right hb2 (norm_nonneg _))
  have hev : ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      (∀ t : ℝ, 0 ≤ t →
        Integrable (fun x ↦ ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x)
          (πtilde η) ∧
        η⁻¹ * ∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x ∂(πtilde η) =
          ⟪s_lp, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ +
            η * ∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x *
              rem η x ∂π) ∧
      IntegrableOn (fun t : ℝ ↦
        ∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x ∂(πtilde η))
        (Set.Ioi 0) ∧
      |η⁻¹ * (∫ t in Set.Ioi (0 : ℝ),
            ∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x ∂(πtilde η)) -
          ∫ t in Set.Ioi (0 : ℝ),
            ⟪s_lp, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ| ≤
        |η| * (C * ‖(r : Lp ℝ 2 π)‖ * C_rem / κ) := by
    filter_upwards [eventually_mem_nhdsWithin, h_dens, h_meas, h_nn, h_rem] with
      η (hη : η ≠ 0) hdens hmeas hnn ⟨hrem_mem, hrem_sq⟩
    let w : X → ℝ := fun x ↦ 1 + η * (s_lp : X → ℝ) x + η ^ 2 * rem η x
    have hrem_lp : ‖hrem_mem.toLp (rem η)‖ ≤ C_rem := by
      rw [← sq_le_sq₀ (norm_nonneg _) hC_rem, ← real_inner_self_eq_norm_sq, L2.inner_def]
      have heq : ∫ x, inner ℝ ((hrem_mem.toLp (rem η) : X → ℝ) x)
          ((hrem_mem.toLp (rem η) : X → ℝ) x) ∂π = ∫ x, (rem η x) ^ 2 ∂π := by
        refine integral_congr_ae ?_
        filter_upwards [hrem_mem.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, sq]
      rw [heq]; exact hrem_sq
    have hint_t (t : ℝ) (ht : 0 ≤ t) :
        let rt : Lp ℝ 2 π := (T₀.realOperator t r : zeroMeanL2 π)
        Integrable (fun x ↦ rt x) (πtilde η) ∧
        η⁻¹ * ∫ x, rt x ∂(πtilde η) =
          ⟪s_lp, rt⟫_ℝ + η * ∫ x, rt x * rem η x ∂π := by
      intro rt
      have hrt_mem : MemLp (fun x ↦ rt x) 2 π := Lp.memLp rt
      have hrt_zero : ∫ x, rt x ∂π = 0 :=
        mem_zeroMeanL2_iff.mp (T₀.realOperator t r).property
      have hprod_S : Integrable (fun x ↦ rt x * (s_lp : X → ℝ) x) π :=
        hrt_mem.integrable_mul (Lp.memLp s_lp)
      have hprod_rem : Integrable (fun x ↦ rt x * rem η x) π :=
        hrt_mem.integrable_mul hrem_mem
      have hprod_w : Integrable (fun x ↦ w x * rt x) π := by
        have hrew : (fun x ↦ w x * rt x) = fun x ↦
            rt x + η * (rt x * (s_lp : X → ℝ) x) + η ^ 2 * (rt x * rem η x) := by
          ext x; dsimp only [w]; ring
        rw [hrew]
        exact ((hrt_mem.integrable one_le_two).add (hprod_S.const_mul η)).add
          (hprod_rem.const_mul (η ^ 2))
      have hint_pi : Integrable (fun x ↦ rt x) (πtilde η) := by
        rw [hdens, integrable_withDensity_iff hmeas.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine hprod_w.congr ?_
        filter_upwards [hnn] with x hx
        dsimp only [w]
        rw [ENNReal.toReal_ofReal hx, mul_comm]
      have heq_pi : ∫ x, rt x ∂(πtilde η) =
          η * ⟪s_lp, rt⟫_ℝ + η ^ 2 * ∫ x, rt x * rem η x ∂π := by
        rw [hdens, integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        have hcongr : ∫ x, (ENNReal.ofReal (w x)).toReal • rt x ∂π = ∫ x, w x * rt x ∂π := by
          refine integral_congr_ae ?_
          filter_upwards [hnn] with x hx
          dsimp only [w]
          rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
        have hrew : (fun x ↦ w x * rt x) = fun x ↦
            rt x + (η * (rt x * (s_lp : X → ℝ) x) + η ^ 2 * (rt x * rem η x)) := by
          ext x; dsimp only [w]; ring
        have hsum_int : Integrable
            (fun x ↦ η * (rt x * (s_lp : X → ℝ) x) + η ^ 2 * (rt x * rem η x)) π :=
          (hprod_S.const_mul η).add (hprod_rem.const_mul (η ^ 2))
        rw [hcongr, hrew, integral_add (hrt_mem.integrable one_le_two) hsum_int,
          hrt_zero, zero_add, integral_add (hprod_S.const_mul η) (hprod_rem.const_mul (η ^ 2)),
          integral_const_mul, integral_const_mul, inner_lp_eq_integral_mul]
        congr 2
        exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
      refine ⟨hint_pi, ?_⟩
      rw [heq_pi]
      field_simp [hη]
    have hrem_int_bound (t : ℝ) (ht : 0 ≤ t) :
        let rt : Lp ℝ 2 π := (T₀.realOperator t r : zeroMeanL2 π)
        |∫ x, rt x * rem η x ∂π| ≤ C * ‖(r : Lp ℝ 2 π)‖ * C_rem * Real.exp (-κ * t) := by
      intro rt
      have hinner : ∫ x, rt x * rem η x ∂π = ⟪rt, hrem_mem.toLp (rem η)⟫_ℝ := by
        rw [inner_lp_eq_integral_mul]
        refine integral_congr_ae ?_
        filter_upwards [hrem_mem.coeFn_toLp] with x hx
        rw [hx]
      rw [hinner]
      calc |⟪rt, hrem_mem.toLp (rem η)⟫_ℝ|
          ≤ ‖rt‖ * ‖hrem_mem.toLp (rem η)‖ := abs_real_inner_le_norm _ _
        _ ≤ (C * Real.exp (-κ * t) * ‖(r : Lp ℝ 2 π)‖) * C_rem :=
            mul_le_mul (hnorm_bound t ht) hrem_lp (norm_nonneg _) (by positivity)
        _ = C * ‖(r : Lp ℝ 2 π)‖ * C_rem * Real.exp (-κ * t) := by ring
    have hmeas_rem : AEStronglyMeasurable (fun t : ℝ ↦
        ∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x * rem η x ∂π)
        (volume.restrict (Set.Ioi 0)) := by
      let φr : zeroMeanL2 π →L[ℝ] ℝ :=
        (innerSL ℝ (hrem_mem.toLp (rem η))).comp (zeroMeanL2 π).subtypeL
      have hcont : Continuous fun t : ℝ ↦ φr (T₀.realOperator t r) :=
        φr.continuous.comp (T₀.continuous_realOperator_apply r)
      have heq : (fun t : ℝ ↦ φr (T₀.realOperator t r)) = fun t ↦
          ∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x * rem η x ∂π := by
        ext t
        dsimp only [φr, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
          Submodule.coe_subtype, innerSL_apply_apply]
        rw [real_inner_comm, inner_lp_eq_integral_mul]
        refine integral_congr_ae ?_
        filter_upwards [hrem_mem.coeFn_toLp] with x hx
        rw [hx]
      rw [← heq]
      exact hcont.aestronglyMeasurable
    have hint_rem : IntegrableOn (fun t : ℝ ↦
        ∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x * rem η x ∂π)
        (Set.Ioi 0) :=
      Integrable.mono'
        ((exp_neg_integrableOn_Ioi 0 hκ).integrable.const_mul (C * ‖(r : Lp ℝ 2 π)‖ * C_rem))
        hmeas_rem ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
          by simpa only [Real.norm_eq_abs] using hrem_int_bound t ht.le)
    have hint_comb : IntegrableOn (fun t : ℝ ↦
        η * (⟪s_lp, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ +
          η * ∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x *
            rem η x ∂π)) (Set.Ioi 0) :=
      (hint_gk.add (hint_rem.const_mul η)).const_mul η
    have hint_pi_Ioi : IntegrableOn (fun t : ℝ ↦
        ∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x ∂(πtilde η))
        (Set.Ioi 0) := by
      refine hint_comb.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
      have ht_eq := (hint_t t ht.le).2
      dsimp only
      rw [← ht_eq]
      field_simp [hη]
    have hsplit : η⁻¹ * (∫ t in Set.Ioi (0 : ℝ),
          ∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x ∂(πtilde η)) =
        (∫ t in Set.Ioi (0 : ℝ),
          ⟪s_lp, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ) +
        η * ∫ t in Set.Ioi (0 : ℝ),
          ∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x * rem η x ∂π := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add hint_gk (hint_rem.const_mul η)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      exact (hint_t t ht.le).2
    have hbd : |η⁻¹ * (∫ t in Set.Ioi (0 : ℝ),
          ∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x ∂(πtilde η)) -
        ∫ t in Set.Ioi (0 : ℝ),
          ⟪s_lp, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ| ≤
        |η| * (C * ‖(r : Lp ℝ 2 π)‖ * C_rem / κ) := by
      rw [hsplit, add_sub_cancel_left, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg η)
      have habs_int := norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioi (0 : ℝ)))
        (fun t : ℝ ↦ ∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x *
          rem η x ∂π)
      simp only [Real.norm_eq_abs] at habs_int
      calc |∫ t in Set.Ioi (0 : ℝ),
            ∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x * rem η x ∂π|
          ≤ ∫ t in Set.Ioi (0 : ℝ),
            |∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x * rem η x ∂π| :=
              habs_int
        _ ≤ ∫ t in Set.Ioi (0 : ℝ), (C * ‖(r : Lp ℝ 2 π)‖ * C_rem) * Real.exp (-κ * t) := by
            refine setIntegral_mono_on hint_rem.norm
              ((exp_neg_integrableOn_Ioi 0 hκ).integrable.const_mul _) measurableSet_Ioi
              fun t (ht : 0 < t) ↦ hrem_int_bound t ht.le
        _ = (C * ‖(r : Lp ℝ 2 π)‖ * C_rem) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-κ * t) :=
            integral_const_mul _ _
        _ = C * ‖(r : Lp ℝ 2 π)‖ * C_rem / κ := by
            rw [integral_exp_neg_mul_Ioi_zero hκ]; ring
    exact ⟨hint_t, hint_pi_Ioi, hbd⟩
  have hlim : Tendsto (fun η ↦ η⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
        ∫ x, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) x ∂(πtilde η))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ t in Set.Ioi (0 : ℝ),
        ⟪s_lp, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ)) := by
    let K_bd : ℝ := C * ‖(r : Lp ℝ 2 π)‖ * C_rem / κ
    have hzero : Tendsto (fun η : ℝ ↦ |η| * K_bd) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc : Tendsto (fun η : ℝ ↦ |η| * K_bd) (𝓝 (0 : ℝ)) (𝓝 (|0| * K_bd)) :=
        (continuous_abs.mul continuous_const).continuousAt
      simpa only [abs_zero, zero_mul] using hc.mono_left nhdsWithin_le_nhds
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    filter_upwards [hev] with η ⟨_, _, hbd⟩
    simpa only [Real.norm_eq_abs] using hbd
  exact ⟨hev, hlim, hgk_res⟩

/-- **Process-level transient relaxation theorem**:
for equilibrium-dynamics `IsMarkovTwoTimeProcess` families started from $\widetilde{\pi}_\eta =
(1 + \eta S + \eta^2 \mathrm{rem}_\eta)\pi$, the time-integrated response divided by $\eta$
converges to the equilibrium Green–Kubo transport coefficient as $\eta \to 0$. -/
theorem transientRelaxation_markovProcess_tendsto {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    {κ C : ℝ} (hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C)
    {P₀ : ℝ → Kernel X X}
    {P_η : ℝ → Measure Ω} {x_η : ℝ → ℝ → Ω → X}
    (hX : ∀ᶠ η in 𝓝[≠] (0 : ℝ), IsMarkovTwoTimeProcess (P_η η) P₀ (x_η η))
    {R : X → ℝ} (hR_meas : Measurable R) (hR_bdd : ∃ M_R, ∀ z, |R z| ≤ M_R)
    (r : zeroMeanL2 π) (s_lp : Lp ℝ 2 π)
    (hrep : ∀ s : ℝ, 0 ≤ s →
      (((T₀.realOperator s r : zeroMeanL2 π) : Lp ℝ 2 π) : X → ℝ) =ᵐ[π]
        (P₀ s).integralOp R)
    (πtilde : ℝ → Measure X) (rem : ℝ → X → ℝ) (C_rem : ℝ) (hC_rem : 0 ≤ C_rem)
    (hinit : ∀ᶠ η in 𝓝[≠] (0 : ℝ), (P_η η).map (x_η η 0) = πtilde η)
    (h_dens : ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      πtilde η = π.withDensity
        (fun x ↦ ENNReal.ofReal (1 + η * (s_lp : X → ℝ) x + η ^ 2 * rem η x)))
    (h_meas : ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      Measurable (fun x ↦ 1 + η * (s_lp : X → ℝ) x + η ^ 2 * rem η x))
    (h_nn : ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      ∀ᵐ x ∂π, 0 ≤ 1 + η * (s_lp : X → ℝ) x + η ^ 2 * rem η x)
    (h_rem : ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      MemLp (rem η) 2 π ∧ ∫ x, (rem η x) ^ 2 ∂π ≤ C_rem ^ 2) :
    Tendsto (fun η ↦ η⁻¹ * ∫ t in Set.Ioi (0 : ℝ), ∫ ω, R (x_η η t ω) ∂(P_η η))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ t in Set.Ioi (0 : ℝ),
        ⟪s_lp, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ)) := by
  have htr := transientRelaxation_expansion_and_tendsto π T₀ hκ hb s_lp r πtilde rem C_rem
    hC_rem h_dens h_meas h_nn h_rem
  have h1_bdd : ∃ M, ∀ z : X, |(1 : ℝ)| ≤ M := ⟨1, fun _ ↦ by norm_num⟩
  refine htr.2.1.congr' ?_
  filter_upwards [htr.1, hX, hinit, h_dens] with η ⟨_, _, _⟩ hXη hinitη hdensη
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have : IsProbabilityMeasure (P_η η) := hXη.isProbabilityMeasure
  have hx0m : Measurable (x_η η 0) := hXη.measurable_at 0
  have hdis := hXη.two_time_integral le_rfl ht.le measurable_const h1_bdd hR_meas hR_bdd
  simp only [one_mul, sub_zero] at hdis
  have hmap : ∫ ω, (P₀ t).integralOp R (x_η η 0 ω) ∂(P_η η) =
      ∫ x, (P₀ t).integralOp R x ∂(πtilde η) := by
    have hm := integral_map hx0m.aemeasurable
      ((P₀ t).measurable_integralOp hR_meas).aestronglyMeasurable (μ := P_η η)
    rw [hinitη] at hm
    exact hm.symm
  have hac : πtilde η ≪ π := by
    rw [hdensη]
    exact withDensity_absolutelyContinuous _ _
  have hae : (((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π) : X → ℝ) =ᵐ[πtilde η]
      (P₀ t).integralOp R :=
    hac.ae_eq (hrep t ht.le)
  symm
  rw [hdis]
  simp_rw [← Kernel.integralOp_apply]
  rw [hmap]
  exact integral_congr_ae hae.symm

/-- **Deterministic pushforward map**: $\Phi_\eta(x) = x + \eta \varphi_1(x)$. -/
def transientPushforward {E : Type*} [Add E] [SMul ℝ E] (φ₁ : E → E) (η : ℝ) (x : E) : E :=
  x + η • φ₁ x

/-- Function-level definitional equation for `transientPushforward`. -/
lemma transientPushforward_def {E : Type*} [Add E] [SMul ℝ E] (φ₁ : E → E) (η : ℝ) :
    transientPushforward φ₁ η = fun x ↦ x + η • φ₁ x := by rfl

/-- Pointwise evaluation equation for `transientPushforward`. -/
@[simp, grind =] lemma transientPushforward_apply {E : Type*} [Add E] [SMul ℝ E] (φ₁ : E → E)
    (η : ℝ) (x : E) :
    transientPushforward φ₁ η x = x + η • φ₁ x := by rfl

/-- **Pushforward change-of-variables formula**:
$\int_{\mathcal{X}} \varphi\,\mathrm{d}(\Phi_\eta \# \pi) =
\int_{\mathcal{X}} \varphi(\Phi_\eta(x))\,\mathrm{d}\pi(x)$. -/
theorem integral_map_transientPushforward {E : Type*} [MeasurableSpace E] (π : Measure E)
    [Add E] [SMul ℝ E] (φ₁ : E → E) (η : ℝ) {φ : E → ℝ}
    (hPhi : AEMeasurable (transientPushforward φ₁ η) π)
    (hφ : AEStronglyMeasurable φ (π.map (transientPushforward φ₁ η))) :
    ∫ x, φ x ∂(π.map (transientPushforward φ₁ η)) =
      ∫ x, φ (transientPushforward φ₁ η x) ∂π :=
  integral_map hPhi hφ

/-- Image of a probability measure under `transientPushforward` is a probability measure. -/
lemma isProbabilityMeasure_map_transientPushforward {E : Type*} [MeasurableSpace E]
    (π : Measure E) [IsProbabilityMeasure π] [Add E] [SMul ℝ E] (φ₁ : E → E) (η : ℝ)
    (hPhi : AEMeasurable (transientPushforward φ₁ η) π) :
    IsProbabilityMeasure (π.map (transientPushforward φ₁ η)) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hPhi MeasurableSet.univ]; simp⟩

/-- **Underdamped Langevin shear pushforward**:
$\Phi_\eta(q, p) = (q, p + \eta F(q))$, i.e. `transientPushforward (fun x ↦ (0, F x.1)) η`. -/
def underdampedPushforward {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (η : ℝ)
    (x : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  transientPushforward (fun y ↦ (0, F y.1)) η x

/-- Function-level definitional equation for `underdampedPushforward`. -/
lemma underdampedPushforward_def {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (η : ℝ) :
    underdampedPushforward F η = fun x ↦ (x.1, x.2 + η • F x.1) := by
  ext ⟨q, p⟩ i <;> simp [underdampedPushforward, transientPushforward_apply]

/-- Pointwise evaluation equation for `underdampedPushforward`. -/
@[simp, grind =] lemma underdampedPushforward_apply {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (η : ℝ) (q p : Fin d → ℝ) :
    underdampedPushforward F η (q, p) = (q, p + η • F q) := by
  ext i <;> simp [underdampedPushforward, transientPushforward_apply]

/-- Measurability of `underdampedPushforward` for measurable force field `F`. -/
@[fun_prop] lemma measurable_underdampedPushforward {d : ℕ}
    {F : (Fin d → ℝ) → (Fin d → ℝ)} (hF : Measurable F) (η : ℝ) :
    Measurable (underdampedPushforward F η) := by
  rw [underdampedPushforward_def]
  exact measurable_fst.prodMk (measurable_snd.add ((hF.comp measurable_fst).const_smul η))

/-- Phase-space Lebesgue volume is preserved by `underdampedPushforward`. -/
lemma measurePreserving_underdampedPushforward_volume {d : ℕ}
    {F : (Fin d → ℝ) → (Fin d → ℝ)} (hF : Measurable F) (η : ℝ) :
    MeasurePreserving (underdampedPushforward F η)
      (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
      (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))) := by
  have hm := measurable_underdampedPushforward hF η
  refine ⟨hm, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.map_apply hm (hs.prod ht)]
  have hpre : (underdampedPushforward F η) ⁻¹' (s ×ˢ t) =
      {x : (Fin d → ℝ) × (Fin d → ℝ) | x.1 ∈ s ∧ x.2 + η • F x.1 ∈ t} := by
    ext ⟨q, p⟩; simp [underdampedPushforward_apply]
  rw [show (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))) =
    (volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)) from rfl,
    Measure.prod_apply (hm (hs.prod ht))]
  have hinner (q : Fin d → ℝ) :
      (volume : Measure (Fin d → ℝ))
        (Prod.mk q ⁻¹' ((underdampedPushforward F η) ⁻¹' (s ×ˢ t))) =
      s.indicator (fun _ ↦ (volume : Measure (Fin d → ℝ)) t) q := by
    rw [hpre]
    by_cases hq : q ∈ s
    · simp only [Set.indicator_of_mem hq]
      have hset : Prod.mk q ⁻¹' {x | x.1 ∈ s ∧ x.2 + η • F x.1 ∈ t} =
          (fun p ↦ p + η • F q) ⁻¹' t := by
        ext p; simp [hq]
      rw [hset]
      have hmp := measurePreserving_add_right (volume : Measure (Fin d → ℝ)) (η • F q)
      rw [← hmp.map_eq, Measure.map_apply (measurable_add_const _) ht, hmp.map_eq]
    · simp only [Set.indicator_of_notMem hq]
      have hset : Prod.mk q ⁻¹' {x | x.1 ∈ s ∧ x.2 + η • F x.1 ∈ t} = ∅ := by
        ext p; simp [hq]
      rw [hset, measure_empty]
  simp_rw [hinner]
  rw [lintegral_indicator hs, setLIntegral_const, mul_comm]

/-- **Exact pushforward density for underdamped Langevin**:
with $\mu = \mathrm{canonicalPhaseMeasure}\,\beta\,m\,V\,\mathrm{volume}$ and
$\Phi_\eta(q, p) = (q, p + \eta F(q))$,
$\Phi_\eta \# \mu = \exp\!\bigl(\eta S(q, p) - \eta^2 \beta K(m, F(q))\bigr)\,\mu$,
where $S(q, p) = \beta F(q) \cdot M^{-1} p = \mathrm{underdampedForceConj}\,\beta\,m\,F\,q\,p$. -/
theorem map_underdampedPushforward_canonicalPhaseMeasure {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) {V : (Fin d → ℝ) → ℝ} (hV : Measurable V)
    (hV_int : Integrable (canonicalPositionDensity β V) volume)
    {F : (Fin d → ℝ) → (Fin d → ℝ)} (hF : Measurable F) (η : ℝ) :
    (canonicalPhaseMeasure β m V volume).map (underdampedPushforward F η) =
      (canonicalPhaseMeasure β m V volume).withDensity fun x ↦
        ENNReal.ofReal (Real.exp
          (η * underdampedForceConj β m F x.1 x.2 - η ^ 2 * (β * kineticEnergy m (F x.1)))) := by
  let μ := canonicalPhaseMeasure β m V volume
  let w : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun x ↦
    (phasePartitionFn β m V volume)⁻¹ * canonicalPhaseDensity β m V x
  let ratio : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun x ↦
    Real.exp (η * underdampedForceConj β m F x.1 x.2 - η ^ 2 * (β * kineticEnergy m (F x.1)))
  have hw_meas : Measurable fun x ↦ ENNReal.ofReal (w x) := by
    refine Measurable.ennreal_ofReal (measurable_const.mul (Real.measurable_exp.comp ?_))
    exact measurable_const.mul ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (((measurable_pi_apply i).comp measurable_snd).pow_const 2).div_const _)).add
      (hV.comp measurable_fst))
  have hr_meas : Measurable fun x ↦ ENNReal.ofReal (ratio x) := by
    refine Measurable.ennreal_ofReal (Real.measurable_exp.comp ?_)
    refine (measurable_const.mul (measurable_const.mul (Finset.measurable_sum Finset.univ
      fun i _ ↦ ((measurable_pi_apply i).comp (hF.comp measurable_fst)).mul
        (((measurable_pi_apply i).comp measurable_snd).div_const _)))).sub ?_
    exact measurable_const.mul (measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (((measurable_pi_apply i).comp (hF.comp measurable_fst)).pow_const 2).div_const _)))
  have hPhi_p : Measurable (underdampedPushforward F η) := measurable_underdampedPushforward hF η
  have hPhi_m : Measurable (underdampedPushforward F (-η)) :=
    measurable_underdampedPushforward hF (-η)
  have hcomp_lr : underdampedPushforward F (-η) ∘ underdampedPushforward F η = id := by
    ext ⟨q, p⟩ i <;> simp [underdampedPushforward_apply]
  have hratio_eq (q p : Fin d → ℝ) :
      w (underdampedPushforward F (-η) (q, p)) = w (q, p) * ratio (q, p) := by
    dsimp only [w, ratio]
    rw [underdampedPushforward_apply, canonicalPhaseDensity_apply, canonicalPhaseDensity_apply,
      hamiltonian_apply, hamiltonian_apply, neg_smul, ← sub_eq_add_neg, mul_assoc, ← Real.exp_add]
    congr 2
    simp only [kineticEnergy_apply, underdampedForceConj_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    have hdiff : ∑ i : Fin d, (p i - η * F q i) ^ 2 / m i =
        ∑ i : Fin d, p i ^ 2 / m i - 2 * η * ∑ i : Fin d, F q i * (p i / m i) +
          η ^ 2 * ∑ i : Fin d, (F q i) ^ 2 / m i := by
      have hsub : ∑ i : Fin d, (p i - η * F q i) ^ 2 / m i - ∑ i : Fin d, p i ^ 2 / m i =
          -2 * η * ∑ i : Fin d, F q i * (p i / m i) +
            η ^ 2 * ∑ i : Fin d, (F q i) ^ 2 / m i := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmi : m i ≠ 0 := (hm i).ne'
        field_simp; ring
      linarith
    rw [hdiff]
    ring
  ext A hA
  change ((volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))).withDensity
    (fun x ↦ ENNReal.ofReal (w x))).map (underdampedPushforward F η) A =
    (((volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))).withDensity
      (fun x ↦ ENNReal.ofReal (w x))).withDensity fun x ↦ ENNReal.ofReal (ratio x)) A
  rw [Measure.map_apply hPhi_p hA, withDensity_apply _ (hPhi_p hA),
    ← lintegral_indicator (hPhi_p hA)]
  have hind : (underdampedPushforward F η ⁻¹' A).indicator (fun x ↦ ENNReal.ofReal (w x)) =
      fun x ↦ (A.indicator (fun y ↦ ENNReal.ofReal (w (underdampedPushforward F (-η) y))))
        (underdampedPushforward F η x) := by
    ext x
    by_cases hx : underdampedPushforward F η x ∈ A
    · have hx' : underdampedPushforward F (-η) (underdampedPushforward F η x) = x :=
        congrFun hcomp_lr x
      simp [Set.mem_preimage, hx, hx']
    · simp [Set.mem_preimage, hx]
  have hind2 : (fun x ↦ A.indicator (fun y ↦ ENNReal.ofReal (w (underdampedPushforward F (-η) y)))
        x) =
      fun x ↦ A.indicator (fun y ↦ ENNReal.ofReal (w y) * ENNReal.ofReal (ratio y)) x := by
    ext ⟨q, p⟩
    by_cases hqp : (q, p) ∈ A
    · simp only [Set.indicator_of_mem hqp, hratio_eq]
      have hZpos : 0 < phasePartitionFn β m V volume :=
        phasePartitionFn_pos hβ hm (NeZero.ne (volume : Measure (Fin d → ℝ))) hV_int
      have hwnn : 0 ≤ w (q, p) :=
        mul_nonneg (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le
      rw [ENNReal.ofReal_mul hwnn]
    · simp [hqp]
  have hmp_pos : MeasurePreserving (underdampedPushforward F η)
      (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
      (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))) :=
    measurePreserving_underdampedPushforward_volume hF η
  have hmeas_ind : Measurable fun y ↦ A.indicator
      (fun y ↦ ENNReal.ofReal (w (underdampedPushforward F (-η) y))) y :=
    (hw_meas.comp hPhi_m).indicator hA
  rw [hind]
  dsimp only
  rw [hmp_pos.lintegral_comp hmeas_ind, hind2, lintegral_indicator hA,
    ← withDensity_apply (fun x ↦ ENNReal.ofReal (w x) * ENNReal.ofReal (ratio x)) hA,
    ← withDensity_mul _ hw_meas hr_meas]
  rfl

private lemma abs_exp_sub_one_sub_le (u : ℝ) :
    |Real.exp u - (1 + u)| ≤ u ^ 2 * Real.exp |u| := by
  have h1 (t : ℝ) (ht : |t| ≤ |u|) : |Real.exp t - 1| ≤ |u| * Real.exp |u| := by
    have heq : Real.exp t - 1 = ∫ s in (0 : ℝ)..t, Real.exp s := by
      rw [integral_exp, Real.exp_zero]
    rw [heq]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := Real.exp) (C := Real.exp |u|) fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        rw [Set.mem_uIoc] at hs
        rcases hs with ⟨_, hst⟩ | ⟨_, hs0⟩
        · exact Real.exp_le_exp.mpr (hst.trans ((le_abs_self t).trans ht))
        · exact Real.exp_le_exp.mpr (hs0.trans (abs_nonneg u))
    rw [Real.norm_eq_abs, sub_zero] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le |>.trans_eq (mul_comm _ _))
  have heq2 : Real.exp u - (1 + u) = ∫ t in (0 : ℝ)..u, (Real.exp t - 1) := by
    rw [intervalIntegral.integral_sub (Real.continuous_exp.intervalIntegrable 0 u)
      intervalIntegrable_const, integral_exp, Real.exp_zero, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_one]
    ring
  rw [heq2]
  have hbd2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u)
    (f := fun t ↦ Real.exp t - 1) (C := |u| * Real.exp |u|) fun t ht ↦ by
      rw [Real.norm_eq_abs]
      refine h1 t ?_
      rw [Set.mem_uIoc] at ht
      rcases ht with ⟨h0, htu⟩ | ⟨hu, ht0⟩
      · rw [abs_of_pos h0]; exact htu.trans (le_abs_self u)
      · rw [abs_of_nonpos ht0]; exact (neg_le_neg hu.le).trans (neg_le_abs u)
  rw [Real.norm_eq_abs, sub_zero] at hbd2
  calc |∫ t in (0 : ℝ)..u, (Real.exp t - 1)|
      ≤ |u| * Real.exp |u| * |u| := hbd2
    _ = u ^ 2 * Real.exp |u| := by rw [← sq_abs u]; ring

private lemma integrable_exp_mul_gaussianReal (v : ℝ≥0) (a : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (a * x)) (gaussianReal 0 v) := by
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var]
    exact integrable_dirac (by simp)
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv]
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have heq : (fun x : ℝ ↦ gaussianPDFReal 0 v x • Real.exp (a * x)) =
      fun x ↦ Real.exp (a ^ 2 * (v : ℝ) / 2) * gaussianPDFReal (a * (v : ℝ)) v x := by
    ext x
    simp only [smul_eq_mul, gaussianPDFReal, sub_zero]
    rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
    congr 2
    have hvne : (v : ℝ) ≠ 0 := hvpos.ne'
    field_simp; ring
  rw [heq]
  exact (integrable_gaussianPDFReal (a * (v : ℝ)) v).const_mul _

private lemma integrable_exp_abs_mul_gaussianReal (v : ℝ≥0) (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (c * |x|)) (gaussianReal 0 v) := by
  have hdom : Integrable (fun x : ℝ ↦ Real.exp (c * x) + Real.exp (-c * x)) (gaussianReal 0 v) :=
    (integrable_exp_mul_gaussianReal v c).add (integrable_exp_mul_gaussianReal v (-c))
  refine hdom.mono ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).measurable
    |>.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))]
  rcases abs_choice x with h | h
  · rw [h]; linarith [Real.exp_pos (-c * x)]
  · rw [h, mul_neg, neg_mul]; linarith [Real.exp_pos (c * x)]

/-- **Uniform $L^2(\mu)$ density expansion for the underdamped Langevin shear pushforward**:
when $F$ is bounded and measurable, $\Phi_\eta \# \mu = (1 + \eta S + \eta^2
\mathrm{rem}_\eta)\,\mu$ satisfies `MemLp (rem η) 2 μ` and `∫ (rem η)^2 dμ ≤ C_rem^2`
uniformly for `0 < |η| ≤ 1`, linking `underdampedPushforward` directly to
`transientRelaxation_expansion_and_tendsto`. -/
theorem underdampedPushforward_density_expansion_L2 {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) {V : (Fin d → ℝ) → ℝ}
    (hV_int : Integrable (canonicalPositionDensity β V) volume)
    {F : (Fin d → ℝ) → (Fin d → ℝ)} (hF : Measurable F) {M_F : ℝ} (hMF : 0 ≤ M_F)
    (hF_bdd : ∀ q i, |F q i| ≤ M_F) :
    let μ := canonicalPhaseMeasure β m V volume
    let S : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun x ↦ underdampedForceConj β m F x.1 x.2
    let rem : ℝ → (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun η x ↦
      (Real.exp (η * S x - η ^ 2 * (β * kineticEnergy m (F x.1))) - (1 + η * S x)) / η ^ 2
    ∃ C_rem : ℝ, 0 ≤ C_rem ∧ ∀ η : ℝ, η ≠ 0 → |η| ≤ 1 →
      (∀ x, 1 + η * S x + η ^ 2 * rem η x =
        Real.exp (η * S x - η ^ 2 * (β * kineticEnergy m (F x.1)))) ∧
      (∀ x, 0 ≤ 1 + η * S x + η ^ 2 * rem η x) ∧
      Measurable (fun x ↦ 1 + η * S x + η ^ 2 * rem η x) ∧
      MemLp (rem η) 2 μ ∧ ∫ x, (rem η x) ^ 2 ∂μ ≤ C_rem ^ 2 := by
  intro μ S rem
  obtain ⟨_, hprod⟩ :=
    canonicalPhaseMeasure_eq_prod_canonicalPosition hβ hm (NeZero.ne (volume : Measure (Fin d → ℝ)))
      hV_int
  let ν := canonicalPositionMeasure β V volume
  let G := momentumGaussianMeasure β m
  let c₀ : ℝ := ∑ i : Fin d, β * M_F / m i
  let K₀ : ℝ := β * (1 / 2 * ∑ i : Fin d, M_F ^ 2 / m i)
  have hc₀_nn : 0 ≤ c₀ := Finset.sum_nonneg fun i _ ↦ by have := hm i; positivity
  have hK₀_nn : 0 ≤ K₀ := mul_nonneg hβ.le (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ ↦ by have := hm i; positivity))
  have hS_meas : Measurable S := measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp (hF.comp measurable_fst)).mul
      (((measurable_pi_apply i).comp measurable_snd).div_const _))
  have hK_meas : Measurable (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦ β * kineticEnergy m (F x.1)) :=
    measurable_const.mul (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (((measurable_pi_apply i).comp (hF.comp measurable_fst)).pow_const 2).div_const _))
  let dom_p : (Fin d → ℝ) → ℝ := fun p ↦
    ∏ i : Fin d, Real.exp ((2 * (β * M_F / m i) + 4) * |p i|)
  have hdom_p_int : Integrable dom_p G := by
    dsimp only [G, dom_p]
    exact MeasureTheory.Integrable.fintype_prod fun i ↦
      integrable_exp_abs_mul_gaussianReal (Real.toNNReal (m i / β)) (2 * (β * M_F / m i) + 4)
  have hdom_sq_int : Integrable (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦ dom_p x.2) μ := by
    dsimp only [μ]
    rw [hprod]
    exact (integrable_const (1 : ℝ) (μ := ν)).mul_prod hdom_p_int |>.congr
      (.of_forall fun x ↦ by simp)
  let M_rem : ℝ := ((2 * c₀ ^ 2 + 2 * K₀ ^ 2) * Real.exp K₀ + K₀) ^ 2
  let C_rem : ℝ := Real.sqrt (∫ x, M_rem * dom_p x.2 ∂μ)
  have hK_bd (q : Fin d → ℝ) : 0 ≤ β * kineticEnergy m (F q) ∧
      β * kineticEnergy m (F q) ≤ K₀ := by
    refine ⟨mul_nonneg hβ.le (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hm i).le)), ?_⟩
    dsimp only [K₀, kineticEnergy_apply]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right ?_ (hm i).le) (by norm_num)) hβ.le
    rw [← sq_abs (F q i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hF_bdd q i) 2
  have hS_bd (q p : Fin d → ℝ) : |S (q, p)| ≤ ∑ i : Fin d, (β * M_F / m i) * |p i| := by
    dsimp only [S, underdampedForceConj_apply]
    rw [abs_mul, abs_of_pos hβ]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hβ.le).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_mul, abs_div, abs_of_pos (hm i)]
    have hmul : |F q i| * (|p i| / m i) ≤ M_F * (|p i| / m i) :=
      mul_le_mul_of_nonneg_right (hF_bdd q i) (div_nonneg (abs_nonneg _) (hm i).le)
    calc β * (|F q i| * (|p i| / m i)) ≤ β * (M_F * (|p i| / m i)) :=
          mul_le_mul_of_nonneg_left hmul hβ.le
      _ = β * M_F / m i * |p i| := by ring
  have hrem_dom (η : ℝ) (hη : η ≠ 0) (hη1 : |η| ≤ 1) (x : (Fin d → ℝ) × (Fin d → ℝ)) :
      (rem η x) ^ 2 ≤ M_rem * dom_p x.2 := by
    rcases x with ⟨q, p⟩
    have hK_nn := (hK_bd q).1
    have hK_le := (hK_bd q).2
    let u : ℝ := η * S (q, p) - η ^ 2 * (β * kineticEnergy m (F q))
    let E_p : ℝ := ∏ i : Fin d, Real.exp |p i|
    let W_p : ℝ := ∏ i : Fin d, Real.exp ((β * M_F / m i + 2) * |p i|)
    have hEp_ge1 : 1 ≤ E_p := by
      dsimp only [E_p]
      rw [← Real.exp_sum]
      exact Real.one_le_exp (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hWp_ge1 : 1 ≤ W_p := by
      dsimp only [W_p]
      rw [← Real.exp_sum]
      exact Real.one_le_exp (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (by have := hm j; positivity) (abs_nonneg _))
    have hWp_sq : W_p ^ 2 = dom_p p := by
      dsimp only [W_p, dom_p]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have hS_Ep : |S (q, p)| ≤ c₀ * E_p := by
      refine (hS_bd q p).trans ?_
      dsimp only [c₀]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (by have := hm i; positivity)
      have hp1 : |p i| ≤ Real.exp |p i| := by linarith [Real.add_one_le_exp |p i|]
      refine hp1.trans ?_
      dsimp only [E_p]
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr
        (Finset.single_le_sum (f := fun j : Fin d ↦ |p j|) (fun j _ ↦ abs_nonneg (p j))
          (Finset.mem_univ i))
    have hη2 : η ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg η) hη1
    have hu_abs : |u| ≤ (∑ i : Fin d, (β * M_F / m i) * |p i|) + K₀ := by
      calc |u| ≤ |η * S (q, p)| + |η ^ 2 * (β * kineticEnergy m (F q))| := abs_sub _ _
        _ = |η| * |S (q, p)| + η ^ 2 * (β * kineticEnergy m (F q)) := by
            rw [abs_mul, abs_mul, abs_sq, abs_of_nonneg hK_nn]
        _ ≤ 1 * (∑ i : Fin d, (β * M_F / m i) * |p i|) + 1 * K₀ :=
            add_le_add (mul_le_mul hη1 (hS_bd q p) (abs_nonneg _) zero_le_one)
              (mul_le_mul hη2 hK_le hK_nn zero_le_one)
        _ = (∑ i : Fin d, (β * M_F / m i) * |p i|) + K₀ := by ring
    have hexp_u : Real.exp |u| ≤ Real.exp K₀ * ∏ i : Fin d, Real.exp ((β * M_F / m i) * |p i|) := by
      calc Real.exp |u| ≤ Real.exp ((∑ i : Fin d, (β * M_F / m i) * |p i|) + K₀) :=
            Real.exp_le_exp.mpr hu_abs
        _ = Real.exp K₀ * Real.exp (∑ i : Fin d, (β * M_F / m i) * |p i|) := by
            rw [Real.exp_add, mul_comm]
        _ = Real.exp K₀ * ∏ i : Fin d, Real.exp ((β * M_F / m i) * |p i|) := by
            rw [Real.exp_sum]
    have hrem_eq : rem η (q, p) = (Real.exp u - (1 + u)) / η ^ 2 - β * kineticEnergy m (F q) := by
      dsimp only [rem, u]; field_simp [hη]; ring
    have hu_sq : u ^ 2 / η ^ 2 = (S (q, p) - η * (β * kineticEnergy m (F q))) ^ 2 := by
      dsimp only [u]; field_simp [hη]
    have h1 : |Real.exp u - (1 + u)| / η ^ 2 ≤
        (S (q, p) - η * (β * kineticEnergy m (F q))) ^ 2 * Real.exp |u| := by
      have hdiv := div_le_div_of_nonneg_right (abs_exp_sub_one_sub_le u) (sq_nonneg η)
      simpa only [mul_div_right_comm, hu_sq] using hdiv
    have hS_sq : (S (q, p) - η * (β * kineticEnergy m (F q))) ^ 2 ≤
        (2 * c₀ ^ 2 + 2 * K₀ ^ 2) * E_p ^ 2 := by
      have htri : (S (q, p) - η * (β * kineticEnergy m (F q))) ^ 2 ≤
          2 * (S (q, p)) ^ 2 + 2 * (η * (β * kineticEnergy m (F q))) ^ 2 := by
        nlinarith [sq_nonneg (S (q, p) + η * (β * kineticEnergy m (F q)))]
      have hS2 : (S (q, p)) ^ 2 ≤ c₀ ^ 2 * E_p ^ 2 := by
        rw [← sq_abs (S (q, p)), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hS_Ep 2
      have hK2 : (η * (β * kineticEnergy m (F q))) ^ 2 ≤ K₀ ^ 2 * E_p ^ 2 := by
        rw [mul_pow]
        have hKsq : (β * kineticEnergy m (F q)) ^ 2 ≤ K₀ ^ 2 := pow_le_pow_left₀ hK_nn hK_le 2
        have h1K : η ^ 2 * (β * kineticEnergy m (F q)) ^ 2 ≤ K₀ ^ 2 :=
          (mul_le_mul hη2 hKsq (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact h1K.trans (le_mul_of_one_le_right (sq_nonneg _)
          (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hEp_ge1 2))
      nlinarith
    have hEW : E_p ^ 2 * (∏ i : Fin d, Real.exp ((β * M_F / m i) * |p i|)) = W_p := by
      dsimp only [E_p, W_p]
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    have hrem_abs : |rem η (q, p)| ≤ ((2 * c₀ ^ 2 + 2 * K₀ ^ 2) * Real.exp K₀ + K₀) * W_p := by
      calc |rem η (q, p)|
          ≤ |(Real.exp u - (1 + u)) / η ^ 2| + |β * kineticEnergy m (F q)| := by
            rw [hrem_eq]; exact abs_sub _ _
        _ = |Real.exp u - (1 + u)| / η ^ 2 + β * kineticEnergy m (F q) := by
            rw [abs_div, abs_sq, abs_of_nonneg hK_nn]
        _ ≤ ((2 * c₀ ^ 2 + 2 * K₀ ^ 2) * E_p ^ 2) *
              (Real.exp K₀ * ∏ i : Fin d, Real.exp ((β * M_F / m i) * |p i|)) + K₀ :=
            add_le_add (h1.trans (mul_le_mul hS_sq hexp_u (Real.exp_pos _).le (by positivity)))
              hK_le
        _ = (2 * c₀ ^ 2 + 2 * K₀ ^ 2) * Real.exp K₀ * W_p + K₀ := by
            rw [← hEW]; ring
        _ ≤ (2 * c₀ ^ 2 + 2 * K₀ ^ 2) * Real.exp K₀ * W_p + K₀ * W_p :=
            add_le_add le_rfl (le_mul_of_one_le_right hK₀_nn hWp_ge1)
        _ = ((2 * c₀ ^ 2 + 2 * K₀ ^ 2) * Real.exp K₀ + K₀) * W_p := by ring
    rw [← sq_abs (rem η (q, p))]
    exact (pow_le_pow_left₀ (abs_nonneg _) hrem_abs 2).trans_eq (by rw [mul_pow, hWp_sq])
  refine ⟨C_rem, Real.sqrt_nonneg _, fun η hη hη1 ↦ ?_⟩
  have h1 : ∀ x, 1 + η * S x + η ^ 2 * rem η x =
      Real.exp (η * S x - η ^ 2 * (β * kineticEnergy m (F x.1))) := fun x ↦ by
    dsimp only [rem]; field_simp [hη]; ring
  have h2 : ∀ x, 0 ≤ 1 + η * S x + η ^ 2 * rem η x := fun x ↦ by
    rw [h1 x]; exact (Real.exp_pos _).le
  have h3 : Measurable fun x ↦ 1 + η * S x + η ^ 2 * rem η x := by
    have heq : (fun x ↦ 1 + η * S x + η ^ 2 * rem η x) =
        fun x ↦ Real.exp (η * S x - η ^ 2 * (β * kineticEnergy m (F x.1))) := funext h1
    rw [heq]; exact Real.measurable_exp.comp ((hS_meas.const_mul η).sub (hK_meas.const_mul _))
  have hrem_meas : Measurable (rem η) :=
    (((Real.measurable_exp.comp
      ((hS_meas.const_mul η).sub (hK_meas.const_mul _))).sub
        (measurable_const.add (hS_meas.const_mul η))).div_const _)
  have hrem_sq_int : Integrable (fun x ↦ (rem η x) ^ 2) μ := by
    refine (hdom_sq_int.const_mul M_rem).mono (hrem_meas.pow_const 2).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ ↦ (Real.exp_pos _).le))]
    exact hrem_dom η hη hη1 x
  have hrem_mem : MemLp (rem η) 2 μ := by
    rw [memLp_two_iff_integrable_sq hrem_meas.aestronglyMeasurable]
    exact hrem_sq_int
  have hsq_le : ∫ x, (rem η x) ^ 2 ∂μ ≤ C_rem ^ 2 := by
    calc ∫ x, (rem η x) ^ 2 ∂μ ≤ ∫ x, M_rem * dom_p x.2 ∂μ :=
          integral_mono hrem_sq_int (hdom_sq_int.const_mul M_rem) (hrem_dom η hη hη1)
      _ = C_rem ^ 2 :=
          (Real.sq_sqrt (integral_nonneg fun x ↦
            mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ ↦ (Real.exp_pos _).le))).symm
  exact ⟨h1, h2, h3, hrem_mem, hsq_le⟩

end TransientRelaxation

end Papers.arxiv_2605_10507
