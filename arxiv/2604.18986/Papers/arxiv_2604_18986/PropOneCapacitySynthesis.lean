module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Ntontin, Symeon Chatzinotas,
   "A Tight Channel-Capacity Lower Bound for the Simultaneous Wireless Information and Power
   Transfer Integrated Receiver", arXiv:2604.18986 (v1), https://arxiv.org/abs/2604.18986v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18986.CapacityLowerBound
public import Papers.arxiv_2604_18986.TransitionKernelApprox

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Proposition 1 Capacity Bounds, Marginal Densities, and Table I Synthesis (arXiv:2604.18986v1)

This module synthesizes the Proposition 1 Gaussian transition kernel (`propOneKernel`) from
`TransitionKernelApprox` with the Gamma, Rayleigh, and uniform input distributions and capacity
lower-bound functionals from `CapacityLowerBound`, completing the end-to-end mathematical pipeline
of Sections III–IV of *A Tight Channel-Capacity Lower Bound for the Simultaneous Wireless
Information and Power Transfer Integrated Receiver* (`arXiv:2604.18986v1`, Ntontin & Chatzinotas,
2026) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_18986.propOneGammaMarginalPDF`,
  `Papers.arxiv_2604_18986.propOneKernel_comp_gammaInputLaw`,
  `Papers.arxiv_2604_18986.propOneGammaMarginalPDF_pos`: marginal output density
  $p(y_{\mathrm{DC}}) = \int_0^\infty p(y_{\mathrm{DC}} \mid u) p(u)\,du$ under the Gamma input law
  of Eq. (11) and its strict positivity on $\mathbb{R}$.
* `Papers.arxiv_2604_18986.propOneConstrainedCapacityBits`,
  `Papers.arxiv_2604_18986.propOneGammaCapacityLowerBoundBits`,
  `Papers.arxiv_2604_18986.propOneRayleighCapacityLowerBoundBits`,
  `Papers.arxiv_2604_18986.propOneUniformCapacityLowerBoundBits`: Proposition 1 approximate
  channel capacity and Gamma, Rayleigh, and uniform lower bounds in bits per channel use.
* `Papers.arxiv_2604_18986.propOneGammaCapacityLowerBoundBits_le_capacity`,
  `Papers.arxiv_2604_18986.propOneRayleighCapacityLowerBoundBits_le_gamma`,
  `Papers.arxiv_2604_18986.propOneUniformCapacityLowerBoundBits_le_capacity`: ordering and
  capacity lower-bound inequalities for Proposition 1's Gaussian channel kernel.
* `Papers.arxiv_2604_18986.channelMutualInfoBits_gamma_propOneKernel_pos`,
  `Papers.arxiv_2604_18986.propOneGammaCapacityLowerBoundBits_pos`,
  `Papers.arxiv_2604_18986.propOneConstrainedCapacityBits_pos`: strict positivity of the Gamma
  mutual-information lower bound and Proposition 1 channel capacity under `p.Pos`.
* `Papers.arxiv_2604_18986.tableOne_endToEnd_synthesis`: joint non-vacuity and Table I benchmark
  synthesis theorem verifying positivity, feasibility, mean-power matching, capacity lower-bound
  ordering, and strict positivity on `tableOneParams gLna rAnt`.

## Source correspondence

* Compiled source `WPTCE_2026_Submission_without_ACK.tex`
  (`arXiv:2604.18986v1`), Section III (lines 419–430, combining Proposition 1 Eq. (8) with Eq. (7)
  and Eq. (11)) and Section IV (Table I and Fig. 6, lines 436–487).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_18986

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Marginal output density under Proposition 1 and Gamma input -/

/-- Marginal output density $p(y_{\mathrm{DC}}) = \int_0^\infty p(y_{\mathrm{DC}} \mid u) p(u)\,du$
induced by `propOneTransitionPDFReal p` and the Gamma input density `swiptGammaInputPDF p α`. -/
noncomputable def propOneGammaMarginalPDF (p : SwiptParams) (α y : ℝ) : ℝ :=
  ∫ u in Set.Ioi 0, propOneTransitionPDFReal p u y * swiptGammaInputPDF p α u

/-- Definitional unfolding of `propOneGammaMarginalPDF`. -/
theorem propOneGammaMarginalPDF_def (p : SwiptParams) (α y : ℝ) :
    propOneGammaMarginalPDF p α y =
      ∫ u in Set.Ioi 0, propOneTransitionPDFReal p u y * swiptGammaInputPDF p α u := by
  rfl

/-- Pushing `swiptGammaInputLaw p α` through `propOneKernel p` produces Lebesgue measure weighted
by `propOneGammaMarginalPDF p α` whenever `p.Pos` and `0 < α`. -/
theorem propOneKernel_comp_gammaInputLaw {p : SwiptParams} (hp : p.Pos) {α : ℝ} (hα : 0 < α) :
    propOneKernel p ∘ₘ swiptGammaInputLaw p α =
      volume.withDensity (fun y : ℝ ↦ ENNReal.ofReal (propOneGammaMarginalPDF p α y)) := by
  let _ : IsProbabilityMeasure (swiptGammaInputLaw p α) :=
    isProbabilityMeasure_swiptGammaInputLaw hp hα
  let pU : ℝ → ℝ := fun u ↦ if 0 < u then swiptGammaInputPDF p α u else 0
  have hpU_meas : Measurable pU :=
    Measurable.ite measurableSet_Ioi (measurable_swiptGammaInputPDF p α) measurable_const
  have hpU_nonneg : ∀ u, 0 ≤ pU u := fun u ↦ by
    dsimp [pU]
    split_ifs with hu
    · exact swiptGammaInputPDF_nonneg hp hα u
    · exact le_rfl
  have hpU_nonpos : ∀ u ≤ 0, pU u = 0 := fun u hu ↦
    ite_eq_right_iff.mpr fun hpos ↦ absurd hpos (not_lt.mpr hu)
  have hcomp := propOneKernel_comp_withDensity hp hpU_meas hpU_nonneg hpU_nonpos
    (swiptGammaInputLaw_eq_withDensity_pos p α)
  rw [hcomp]
  congr 1
  funext y
  congr 1
  rw [propOneGammaMarginalPDF_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  dsimp [pU]
  rw [ite_eq_left (Set.mem_Ioi.mp hu)]

/-- Strict positivity of `propOneGammaMarginalPDF p α y` for all $y \in \mathbb{R}$ when `p.Pos`
and `0 < α`. -/
theorem propOneGammaMarginalPDF_pos {p : SwiptParams} (hp : p.Pos) {α : ℝ} (hα : 0 < α)
    (y : ℝ) :
    0 < propOneGammaMarginalPDF p α y := by
  rw [propOneGammaMarginalPDF_def]
  have hpU_int : Integrable (swiptGammaInputPDF p α) volume := by
    have _ : IsProbabilityMeasure (swiptGammaInputLaw p α) :=
      isProbabilityMeasure_swiptGammaInputLaw hp hα
    refine ⟨(measurable_swiptGammaInputPDF p α).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (swiptGammaInputPDF_nonneg hp hα)),
      ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← swiptGammaInputLaw_eq_withDensity]
    exact measure_lt_top _ Set.univ
  have hint : IntegrableOn
      (fun u : ℝ ↦ propOneTransitionPDFReal p u y * swiptGammaInputPDF p α u) (Set.Ioi 0) := by
    refine (hpU_int.const_mul (1 / √(2 * Real.pi * p.recNoiseVar))).integrableOn.mono'
      ((measurable_uncurry_propOneTransitionPDFReal p).comp
        (measurable_id.prodMk measurable_const) |>.mul
          (measurable_swiptGammaInputPDF p α)).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_
    rw [Real.norm_of_nonneg
      (mul_nonneg (propOneTransitionPDFReal_pos hp u y).le (swiptGammaInputPDF_nonneg hp hα u))]
    exact mul_le_mul_of_nonneg_right (propOneTransitionPDFReal_le hp u y)
      (swiptGammaInputPDF_nonneg hp hα u)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦
      mul_nonneg (propOneTransitionPDFReal_pos hp u y).le (swiptGammaInputPDF_nonneg hp hα u))
    hint]
  have hsup : Set.Ioi (0 : ℝ) ⊆
      Function.support (fun u : ℝ ↦ propOneTransitionPDFReal p u y * swiptGammaInputPDF p α u) ∩
        Set.Ioi 0 := fun u hu ↦
    ⟨(mul_pos (propOneTransitionPDFReal_pos hp u y) (swiptGammaInputPDF_pos hp hα hu)).ne', hu⟩
  have hpos_Ioi : (0 : ℝ≥0∞) < volume (Set.Ioi (0 : ℝ)) := by simp
  exact hpos_Ioi.trans_le (measure_mono hsup)

/-! ### 2. Gaussian-approximation capacity and Gamma / Rayleigh / uniform lower bounds -/

/-- Mean-power-constrained channel capacity (in bits) under the Gaussian transition kernel
`propOneKernel p`. -/
noncomputable def propOneConstrainedCapacityBits (p : SwiptParams) : ℝ≥0∞ :=
  constrainedCapacityBitsFor p (propOneKernel p)

/-- Definitional unfolding of `propOneConstrainedCapacityBits`. -/
theorem propOneConstrainedCapacityBits_def (p : SwiptParams) :
    propOneConstrainedCapacityBits p = constrainedCapacityBitsFor p (propOneKernel p) := by
  rfl

/-- Shape-optimized Gamma channel-capacity lower bound (in bits) evaluated under the Gaussian
transition kernel `propOneKernel p`. -/
noncomputable def propOneGammaCapacityLowerBoundBits (p : SwiptParams) : ℝ≥0∞ :=
  gammaCapacityLowerBoundBitsFor p (propOneKernel p)

/-- Definitional unfolding of `propOneGammaCapacityLowerBoundBits`. -/
theorem propOneGammaCapacityLowerBoundBits_def (p : SwiptParams) :
    propOneGammaCapacityLowerBoundBits p = gammaCapacityLowerBoundBitsFor p (propOneKernel p) := by
  rfl

/-- Rayleigh-input lower bound (in bits) evaluated under the Gaussian transition kernel
`propOneKernel p`. -/
noncomputable def propOneRayleighCapacityLowerBoundBits (p : SwiptParams) : ℝ≥0∞ :=
  rayleighCapacityLowerBoundBitsFor p (propOneKernel p)

/-- Definitional unfolding of `propOneRayleighCapacityLowerBoundBits`. -/
theorem propOneRayleighCapacityLowerBoundBits_def (p : SwiptParams) :
    propOneRayleighCapacityLowerBoundBits p =
      rayleighCapacityLowerBoundBitsFor p (propOneKernel p) := by
  rfl

/-- Same-mean uniform-input lower bound (in bits) evaluated under the Gaussian transition kernel
`propOneKernel p`. -/
noncomputable def propOneUniformCapacityLowerBoundBits (p : SwiptParams) : ℝ≥0∞ :=
  uniformCapacityLowerBoundBitsFor p (propOneKernel p)

/-- Definitional unfolding of `propOneUniformCapacityLowerBoundBits`. -/
theorem propOneUniformCapacityLowerBoundBits_def (p : SwiptParams) :
    propOneUniformCapacityLowerBoundBits p =
      uniformCapacityLowerBoundBitsFor p (propOneKernel p) := by
  rfl

/-- Under `p.Pos`, the Gamma-optimized lower bound `propOneGammaCapacityLowerBoundBits p` is at
most `propOneConstrainedCapacityBits p`. -/
theorem propOneGammaCapacityLowerBoundBits_le_capacity {p : SwiptParams} (hp : p.Pos) :
    propOneGammaCapacityLowerBoundBits p ≤ propOneConstrainedCapacityBits p := by
  rw [propOneGammaCapacityLowerBoundBits_def, propOneConstrainedCapacityBits_def]
  exact gammaCapacityLowerBoundBitsFor_le_capacity hp (propOneKernel p)

/-- Under `propOneKernel p`, optimizing over Gamma shape $\alpha > 0$ dominates the Rayleigh
($\alpha = 1$) lower bound. -/
theorem propOneRayleighCapacityLowerBoundBits_le_gamma (p : SwiptParams) :
    propOneRayleighCapacityLowerBoundBits p ≤ propOneGammaCapacityLowerBoundBits p := by
  rw [propOneRayleighCapacityLowerBoundBits_def, propOneGammaCapacityLowerBoundBits_def]
  exact rayleighCapacityLowerBoundBitsFor_le_gamma p (propOneKernel p)

/-- Under `p.Pos`, the same-mean uniform lower bound is at most
`propOneConstrainedCapacityBits p`. -/
theorem propOneUniformCapacityLowerBoundBits_le_capacity {p : SwiptParams} (hp : p.Pos) :
    propOneUniformCapacityLowerBoundBits p ≤ propOneConstrainedCapacityBits p := by
  rw [propOneUniformCapacityLowerBoundBits_def, propOneConstrainedCapacityBits_def]
  exact uniformCapacityLowerBoundBitsFor_le_capacity hp (propOneKernel p)

/-- Strict positivity of the Gamma mutual information (in bits) under `propOneKernel p` for every
shape $\alpha > 0$ and positive physical parameters `p.Pos`. -/
theorem channelMutualInfoBits_gamma_propOneKernel_pos {p : SwiptParams} (hp : p.Pos) {α : ℝ}
    (hα : 0 < α) :
    0 < channelMutualInfoBits (swiptGammaInputLaw p α) (propOneKernel p) :=
  channelMutualInfoBits_gamma_pos_of_cdf_ne hp hα zero_lt_one zero_lt_two
    (continuous_cdf_propOneKernel hp (propOneMeanZ p 1)).continuousOn
    (cdf_propOneKernel_one_ne_two hp)

/-- Strict positivity of `propOneGammaCapacityLowerBoundBits p` under `p.Pos`. -/
theorem propOneGammaCapacityLowerBoundBits_pos {p : SwiptParams} (hp : p.Pos) :
    0 < propOneGammaCapacityLowerBoundBits p := by
  rw [propOneGammaCapacityLowerBoundBits_def]
  exact gammaCapacityLowerBoundBitsFor_pos_of_cdf_ne hp zero_lt_one zero_lt_two
    (continuous_cdf_propOneKernel hp (propOneMeanZ p 1)).continuousOn
    (cdf_propOneKernel_one_ne_two hp)

/-- Strict positivity of `propOneConstrainedCapacityBits p` under `p.Pos`. -/
theorem propOneConstrainedCapacityBits_pos {p : SwiptParams} (hp : p.Pos) :
    0 < propOneConstrainedCapacityBits p :=
  (propOneGammaCapacityLowerBoundBits_pos hp).trans_le
    (propOneGammaCapacityLowerBoundBits_le_capacity hp)

/-! ### 3. Joint benchmark synthesis and intended-domain non-vacuity witness -/

/-- End-to-end synthesis on the physical benchmark parameter family `tableOneParams gLna rAnt`
(`gLna > 0`, `rAnt > 0`): simultaneously verifies physical parameter positivity, amplitude-to-power
capacity equivalence, Gamma input admissibility and mean matching, exact SWIPT channel-capacity
lower bounds and Rayleigh dominance, Gaussian-kernel strict positivity, and Stage-2 noncentrality
SNR scaling. -/
theorem tableOne_endToEnd_synthesis {gLna rAnt α : ℝ} (hg : 0 < gLna) (hr : 0 < rAnt)
    (hα : 0 < α) :
    let p := tableOneParams gLna rAnt
    p.Pos ∧
      swiptAmpCapacityBits p = swiptChannelCapacityBits p ∧
      swiptGammaInputLaw p α ∈ swiptPowerInputSet p ∧
      (∫ u : ℝ, u ∂swiptGammaInputLaw p α = p.lnaGain * friisRxPower p) ∧
      swiptRayleighCapacityLowerBoundBits p ≤ swiptGammaCapacityLowerBoundBits p ∧
      swiptGammaCapacityLowerBoundBits p ≤ swiptChannelCapacityBits p ∧
      0 < propOneRayleighCapacityLowerBoundBits p ∧
      propOneRayleighCapacityLowerBoundBits p ≤ propOneGammaCapacityLowerBoundBits p ∧
      propOneGammaCapacityLowerBoundBits p ≤ propOneConstrainedCapacityBits p ∧
      1 / 4 + friisRxPower p / (2 * thermalNoisePower p) <
        ∫ u : ℝ, propOneNoncentrality p u ∂swiptGammaInputLaw p α := by
  intro p
  have hp : p.Pos := tableOneParams_pos hg hr
  have hmem : swiptGammaInputLaw p α ∈ swiptPowerInputSet p :=
    swiptGammaInputLaw_mem_powerInputSet hp hα
  have hray_pos : 0 < propOneRayleighCapacityLowerBoundBits p := by
    rw [propOneRayleighCapacityLowerBoundBits_def, rayleighCapacityLowerBoundBitsFor_def,
      swiptRayleighPowerLaw_eq_gamma_one]
    exact channelMutualInfoBits_gamma_propOneKernel_pos hp zero_lt_one
  exact ⟨hp,
    swiptAmpCapacityBits_eq_power p,
    hmem,
    integral_id_swiptGammaInputLaw hp hα,
    swiptRayleighCapacityLowerBoundBits_le_gamma p,
    swiptGammaCapacityLowerBoundBits_le_capacity hp,
    hray_pos,
    propOneRayleighCapacityLowerBoundBits_le_gamma p,
    propOneGammaCapacityLowerBoundBits_le_capacity hp,
    (integral_propOneNoncentrality_bounds hp hmem).1⟩

end Papers.arxiv_2604_18986
