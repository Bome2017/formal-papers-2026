module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mulyanto, Afif Jalu Pradipta, Ardian Nata
   Atmaja, Bobby Eka Gunara, "Heun Spectrum, Threshold Hierarchy, and One-Loop Quantum Mass of
   the Christ--Lee Kink", arXiv:2609.27178 (v1), https://arxiv.org/abs/2609.27178v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.JostSolution
public import Papers.arxiv_2609_27178.ZeroMode

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Imaginary-Frequency Functional Determinant, Riccati Equations, and Born-Subtracted Integral

Imaginary-frequency Euclidean Jost solution `J_s(X)` at dimensionless frequency
`s = √(1 + ζ²)`, Picone–SUSY global positivity via the exact zero-mode bracket, exact zero-mode
Wronskian slope identity, half-line functional determinant `D_ε(ζ)` with vacuum normalization and
Riccati/log-envelope ODEs, large-`ζ` `O(ζ⁻²)` Born cancellation, small-`ζ` `ζ²` zero-mode
asymptotics and logarithmic integrability of `oneLoopDetF`, and conversion to the
Alonso–Izquierdo–Mateos-Guilarte heat-kernel normalization, all under standard Lean axioms.

## Main declarations

* Imaginary-frequency Jost solution & Picone–SUSY positivity: `euclidFreq`, `jostDetSol`,
  `integrableOn_localizedWell`, `integrable_localizedWell`, `contDiff_jostDetSol`,
  `deriv_deriv_jostDetSol`, `tendsto_exp_mul_jostDetSol`, `tendsto_exp_mul_deriv_jostDetSol`,
  `volterra_jostDetSol`, `continuousAt_jostDetSol`, `continuousAt_deriv_jostDetSol`,
  `susyPiconeBracket`, `hasDerivAt_susyPiconeBracket`, `tendsto_susyPiconeBracket_atTop`,
  `susyPiconeBracket_lt_zero`, `jostDetSol_zero_freq_eq`, `jostDetSol_pos`,
  `deriv_jostDetSol_zero_neg`, `neg_deriv_jostDetSol_zero_eq`.
* Half-line determinant & Riccati formulation: `halfLineDet`, `halfLineDet_pos`,
  `continuous_halfLineDet`, `continuousOn_halfLineDet`, `halfLineDet_zero_well`, `riccatiR`,
  `logEnvelopeB`, `hasDerivAt_riccatiR`, `hasDerivAt_logEnvelopeB`, `tendsto_riccatiR_atTop`,
  `tendsto_logEnvelopeB_atTop`, `riccatiR_zero_div_lt_one`, `log_halfLineDet_eq_riccati`.
* Born subtraction & convergent `oneLoopDetF`: `wellBornIntegral`, `wellBornIntegral_pos`,
  `wellBornIntegral_eq_two_mul_Ici`, `oneLoopDetIntegrand`, `oneLoopDetF`,
  `exists_bound_oneLoopDetIntegrand_atTop`, `tendsto_halfLineDet_div_sq_nhdsGT_zero`,
  `exists_bounds_log_halfLineDet_near_zero`, `integrableOn_oneLoopDetIntegrand`.
* Alonso–Izquierdo–Mateos-Guilarte heat-kernel conversion: `alonsoVacMass`, `alonsoPotential`,
  `alonsoConvertedHK`, `vacuumMass_eq_alonsoVacMass`, `alonsoPotential_eq_potential`,
  `alonsoConvertedHK_eq_div`, `fluctOp_alonso_comp`.

## Source correspondence

- `main.tex` (`arXiv:2609.27178v1`):
  Section 5.4.2 (`\label{sec:det}`, Eq. `\label{eq:det}`), Section 5.4.4
  (Eq. `\label{eq:HK-conversion}`), and Appendix C (Riccati Eqs. C.4–C.5).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27178

open Filter MeasureTheory Set
open Real (exp log sqrt)
open scoped ContDiff Topology

/-! ### 0. Internal Calculus, Exponential, and Even-Integral Helpers -/

private lemma c2_props {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) :
    Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧ Continuous (deriv y) ∧
      ∀ x, HasDerivAt y (deriv y x) x ∧ HasDerivAt (deriv y) (deriv (deriv y) x) x := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv] at hy
  obtain ⟨hd, _, hc1⟩ := hy
  obtain ⟨hd', _⟩ := contDiff_one_iff_deriv.mp hc1
  exact ⟨hd, hd', hc1.continuous, fun x ↦ ⟨(hd x).hasDerivAt, (hd' x).hasDerivAt⟩⟩

private lemma tendsto_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ exp (-c * x)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop hc)).congr fun _ ↦ by dsimp; ring)

private lemma integrable_even_of_Ici {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hIci : IntegrableOn f (Ici 0)) :
    Integrable f ∧ ∫ x : ℝ, f x = 2 * ∫ x in Ici (0 : ℝ), f x := by
  have hIoi : IntegrableOn f (Ioi 0) := hIci.mono_set Ioi_subset_Ici_self
  have hneg : IntegrableOn f (Iio 0) := by
    have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hIoi
    simp only [neg_preimage, neg_Ioi, neg_zero] at h
    exact h.congr_fun (fun x _ ↦ heven x) measurableSet_Iio
  have hint : Integrable f := by
    rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
    exact hneg.union hIci
  have hsplit : ∫ x : ℝ, f x = (∫ x in Iio (0 : ℝ), f x) + ∫ x in Ici (0 : ℝ), f x := by
    rw [← setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1 h2)
      measurableSet_Ici hneg hIci, Iio_union_Ici, setIntegral_univ]
  have hneg_eq : ∫ x in Iio (0 : ℝ), f x = ∫ x in Ici (0 : ℝ), f x := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding f (Ioi 0)
    simp only [neg_preimage, neg_Ioi, neg_zero] at h
    rw [integral_Ici_eq_integral_Ioi, ← h]
    exact setIntegral_congr_fun measurableSet_Iio fun x _ ↦ (heven x).symm
  exact ⟨hint, by linarith⟩

private lemma bounded_of_tendsto {X L : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hlim : Tendsto f atTop (𝓝 L)) : ∃ B ≥ (0 : ℝ), ∀ x ≥ X, |f x| ≤ B := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (((tendsto_order.mp hlim).2 (|L| + 1)
    (by linarith [le_abs_self L])).and ((tendsto_order.mp hlim).1 (-(|L| + 1))
    (by linarith [neg_abs_le L])))
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc (a := X) (b := max R₀ X)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max (max M₀ 0) (|L| + 1), le_trans (by positivity) (le_max_right _ _), fun t ht ↦ ?_⟩
  by_cases htR : t ≤ max R₀ X
  · exact (by simpa [Real.norm_eq_abs] using hM₀ t ⟨ht, htR⟩ : |f t| ≤ M₀).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · push Not at htR
    obtain ⟨h1, h2⟩ := hR₀ t ((le_max_left R₀ X).trans htR.le)
    exact (abs_le.mpr ⟨h2.le, h1.le⟩).trans (le_max_right _ _)

private noncomputable def bcf_of_tendsto {X L : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hlim : Tendsto f atTop (𝓝 L)) : BoundedContinuousFunction (Ici X) ℝ :=
  let h := bounded_of_tendsto (X := X) hf hlim
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : Ici X ↦ f x.1)
    (hf.comp continuous_subtype_val) (Classical.choose h) fun x ↦ by
      rw [Real.norm_eq_abs]; exact (Classical.choose_spec h).2 x.1 x.2

private lemma cont_well (eps : ℝ) : Continuous (localizedWell eps) :=
  (contDiff_localizedWell eps).continuous

private lemma cont_dimlessZeroMode (eps : ℝ) : Continuous (dimlessZeroMode eps) :=
  ((contDiff_dimlessZeroMode eps).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).continuous

private lemma localizedWell_le_wellBound {eps : ℝ} (heps : eps ≠ 0) (X : ℝ) :
    localizedWell eps X ≤ 6 * (3 + eps ^ 2) / eps ^ 2 * exp (-|X|) := by
  have h : localizedWell eps X = localizedWell |eps| X := by
    simp only [localizedWell_def, dimlessKink_sq, sq_abs]
  rw [h]
  simpa only [sq_abs] using localizedWell_le_exp (abs_pos.mpr heps) X

private lemma localizedWell_le_const {eps : ℝ} (heps : eps ≠ 0) (X : ℝ) :
    localizedWell eps X ≤ 6 * (3 + eps ^ 2) / eps ^ 2 :=
  (localizedWell_le_wellBound heps X).trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg X])))

private lemma integrableOn_dimlessZeroMode_Ici {eps : ℝ} (heps : eps ≠ 0) :
    IntegrableOn (dimlessZeroMode eps) (Ici 0) := by
  set C := 4 * (1 + eps ^ 2) ^ ((3 : ℝ) / 2) / |eps| ^ 3
  have hexp : IntegrableOn (fun X : ℝ ↦ C * exp (-X)) (Ici 0) :=
    ((integrableOn_exp_neg_Ioi 0).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul C
  refine hexp.mono' ((cont_dimlessZeroMode eps).aestronglyMeasurable.mono_measure
    Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with X (hX : 0 ≤ X)
  rw [Real.norm_eq_abs, abs_of_pos (dimlessZeroMode_pos eps X)]
  simpa [abs_of_nonneg hX] using dimlessZeroMode_le_exp heps X

/-! ### 1. Imaginary-Frequency Jost Solution & Picone–SUSY Global Positivity -/

/-- Dimensionless Euclidean frequency `s = √(1 + ζ²)`. -/
noncomputable def euclidFreq (zeta : ℝ) : ℝ := sqrt (1 + zeta ^ 2)

/-- Function-level unfolding of `euclidFreq`. -/
theorem euclidFreq_def : euclidFreq = fun zeta ↦ sqrt (1 + zeta ^ 2) := by rfl

/-- Pointwise evaluation of `euclidFreq`. -/
@[simp] theorem euclidFreq_apply (zeta : ℝ) : euclidFreq zeta = sqrt (1 + zeta ^ 2) := by rfl

/-- Lower bound `1 ≤ euclidFreq zeta`. -/
theorem one_le_euclidFreq (zeta : ℝ) : 1 ≤ euclidFreq zeta :=
  Real.one_le_sqrt.mpr (by linarith [sq_nonneg zeta])

/-- Strict positivity `0 < euclidFreq zeta`. -/
theorem euclidFreq_pos (zeta : ℝ) : 0 < euclidFreq zeta := by linarith [one_le_euclidFreq zeta]

/-- Squared Euclidean frequency `euclidFreq zeta ^ 2 = 1 + zeta ^ 2`. -/
theorem euclidFreq_sq (zeta : ℝ) : euclidFreq zeta ^ 2 = 1 + zeta ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Continuity of `euclidFreq`. -/
theorem continuous_euclidFreq : Continuous euclidFreq := by rw [euclidFreq_def]; fun_prop

/-- Even symmetry `euclidFreq (-zeta) = euclidFreq zeta`. -/
theorem euclidFreq_neg (zeta : ℝ) : euclidFreq (-zeta) = euclidFreq zeta := by
  simp [euclidFreq_apply]

/-- Zero-frequency value `euclidFreq 0 = 1`. -/
theorem euclidFreq_zero : euclidFreq 0 = 1 := by simp [euclidFreq_apply]

/-- Imaginary-frequency decaying Jost solution `J_s(X) = ODE.jostDecay (euclidFreq zeta) u_ε X`.
-/
noncomputable def jostDetSol (eps zeta X : ℝ) : ℝ :=
  ODE.jostDecay (euclidFreq zeta) (localizedWell eps) X

/-- Function-level unfolding of `jostDetSol`. -/
theorem jostDetSol_def (eps zeta : ℝ) :
    jostDetSol eps zeta = ODE.jostDecay (euclidFreq zeta) (localizedWell eps) := by rfl

/-- Pointwise evaluation of `jostDetSol`. -/
theorem jostDetSol_apply (eps zeta X : ℝ) :
    jostDetSol eps zeta X = ODE.jostDecay (euclidFreq zeta) (localizedWell eps) X := by rfl

/-- Half-line integrability `u_ε ∈ L¹([0, ∞))` for `eps ≠ 0`. -/
theorem integrableOn_localizedWell {eps : ℝ} (heps : eps ≠ 0) :
    IntegrableOn (localizedWell eps) (Ici 0) := by
  set C := 6 * (3 + eps ^ 2) / eps ^ 2
  have hexp : IntegrableOn (fun X : ℝ ↦ C * exp (-X)) (Ici 0) :=
    ((integrableOn_exp_neg_Ioi 0).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul C
  refine hexp.mono' ((cont_well eps).aestronglyMeasurable.mono_measure
    Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with X (hX : 0 ≤ X)
  rw [Real.norm_eq_abs, abs_of_pos (localizedWell_pos eps X)]
  simpa [abs_of_nonneg hX] using localizedWell_le_wellBound heps X

/-- Full-line integrability `u_ε ∈ L¹(ℝ)` for `eps ≠ 0`. -/
theorem integrable_localizedWell {eps : ℝ} (heps : eps ≠ 0) : Integrable (localizedWell eps) :=
  (integrable_even_of_Ici (localizedWell_neg eps) (integrableOn_localizedWell heps)).1

/-- `C^2` regularity of `jostDetSol eps zeta` on `ℝ` (`eps ≠ 0`). -/
theorem contDiff_jostDetSol {eps : ℝ} (heps : eps ≠ 0) (zeta : ℝ) :
    ContDiff ℝ 2 (jostDetSol eps zeta) :=
  ODE.contDiff_jostDecay (euclidFreq_pos zeta) (cont_well eps) (integrableOn_localizedWell heps)

/-- Second-order Schrödinger ODE `J_s''(X) = (s² - u_ε(X)) J_s(X)` (`eps ≠ 0`). -/
theorem deriv_deriv_jostDetSol {eps : ℝ} (heps : eps ≠ 0) (zeta X : ℝ) :
    deriv (deriv (jostDetSol eps zeta)) X =
      (euclidFreq zeta ^ 2 - localizedWell eps X) * jostDetSol eps zeta X :=
  ODE.deriv_deriv_jostDecay (euclidFreq_pos zeta) (cont_well eps)
    (integrableOn_localizedWell heps) X

/-- Asymptotic normalization `exp (s * X) * J_s(X) → 1` as `X → +∞` (`eps ≠ 0`). -/
theorem tendsto_exp_mul_jostDetSol {eps : ℝ} (heps : eps ≠ 0) (zeta : ℝ) :
    Tendsto (fun X ↦ exp (euclidFreq zeta * X) * jostDetSol eps zeta X) atTop (𝓝 1) :=
  ODE.tendsto_exp_mul_jostDecay (euclidFreq_pos zeta) (cont_well eps)
    (integrableOn_localizedWell heps)

/-- Derivative asymptotic `exp (s * X) * J_s'(X) → -s` as `X → +∞` (`eps ≠ 0`). -/
theorem tendsto_exp_mul_deriv_jostDetSol {eps : ℝ} (heps : eps ≠ 0) (zeta : ℝ) :
    Tendsto (fun X ↦ exp (euclidFreq zeta * X) * deriv (jostDetSol eps zeta) X)
      atTop (𝓝 (-euclidFreq zeta)) :=
  ODE.tendsto_exp_mul_deriv_jostDecay (euclidFreq_pos zeta) (cont_well eps)
    (integrableOn_localizedWell heps)

/-- Volterra integral representation of `exp (s * X) * J_s(X)` on `[0, ∞)` (`eps ≠ 0`). -/
theorem volterra_jostDetSol {eps : ℝ} (heps : eps ≠ 0) (zeta : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    exp (euclidFreq zeta * X) * jostDetSol eps zeta X =
      1 - ∫ t in Ici X, (1 - exp (-2 * euclidFreq zeta * (t - X))) / (2 * euclidFreq zeta) *
        localizedWell eps t * (exp (euclidFreq zeta * t) * jostDetSol eps zeta t) :=
  ODE.volterra_jostDecay (euclidFreq_pos zeta) (cont_well eps)
    (integrableOn_localizedWell heps) hX

/-- Continuity of `zeta ↦ jostDetSol eps zeta X` on `ℝ` (`eps ≠ 0`). -/
theorem continuousAt_jostDetSol {eps : ℝ} (heps : eps ≠ 0) (zeta₀ X : ℝ) :
    ContinuousAt (fun zeta ↦ jostDetSol eps zeta X) zeta₀ :=
  (ODE.continuousAt_jostDecay_left (euclidFreq_pos zeta₀) (cont_well eps)
    (integrableOn_localizedWell heps) X).comp continuous_euclidFreq.continuousAt

/-- Continuity of `zeta ↦ deriv (jostDetSol eps zeta) X` on `ℝ` (`eps ≠ 0`). -/
theorem continuousAt_deriv_jostDetSol {eps : ℝ} (heps : eps ≠ 0) (zeta₀ X : ℝ) :
    ContinuousAt (fun zeta ↦ deriv (jostDetSol eps zeta) X) zeta₀ :=
  (ODE.continuousAt_deriv_jostDecay_left (euclidFreq_pos zeta₀) (cont_well eps)
    (integrableOn_localizedWell heps) X).comp continuous_euclidFreq.continuousAt

private lemma tendsto_jostDetSol_zero_atTop {eps : ℝ} (heps : eps ≠ 0) (zeta : ℝ) :
    Tendsto (jostDetSol eps zeta) atTop (𝓝 0) ∧
      Tendsto (deriv (jostDetSol eps zeta)) atTop (𝓝 0) := by
  have hexp := tendsto_exp_neg_mul (euclidFreq_pos zeta)
  have h1 := hexp.mul (tendsto_exp_mul_jostDetSol heps zeta)
  have h2 := hexp.mul (tendsto_exp_mul_deriv_jostDetSol heps zeta)
  rw [zero_mul] at h1 h2
  exact ⟨h1.congr fun X ↦ by rw [← mul_assoc, ← Real.exp_add]; simp,
    h2.congr fun X ↦ by rw [← mul_assoc, ← Real.exp_add]; simp⟩

/-- Picone–SUSY zero-mode bracket `J_s(X) (J_s'(X) - (g₀'(X) / g₀(X)) J_s(X))`. -/
noncomputable def susyPiconeBracket (eps zeta X : ℝ) : ℝ :=
  jostDetSol eps zeta X * (deriv (jostDetSol eps zeta) X -
    (deriv (dimlessZeroMode eps) X / dimlessZeroMode eps X) * jostDetSol eps zeta X)

/-- Function-level unfolding of `susyPiconeBracket`. -/
theorem susyPiconeBracket_def (eps zeta : ℝ) :
    susyPiconeBracket eps zeta = fun X ↦ jostDetSol eps zeta X * (deriv (jostDetSol eps zeta) X -
      (deriv (dimlessZeroMode eps) X / dimlessZeroMode eps X) * jostDetSol eps zeta X) := by rfl

/-- Pointwise evaluation of `susyPiconeBracket`. -/
theorem susyPiconeBracket_apply (eps zeta X : ℝ) :
    susyPiconeBracket eps zeta X = jostDetSol eps zeta X * (deriv (jostDetSol eps zeta) X -
      (deriv (dimlessZeroMode eps) X / dimlessZeroMode eps X) * jostDetSol eps zeta X) := by rfl

/-- Exact Picone–SUSY derivative identity:
`(susyPiconeBracket eps zeta)'(X) = (J_s'(X) - (g₀'(X) / g₀(X)) J_s(X))² + ζ² J_s(X)²`. -/
theorem hasDerivAt_susyPiconeBracket {eps : ℝ} (heps : eps ≠ 0) (zeta X : ℝ) :
    HasDerivAt (susyPiconeBracket eps zeta)
      ((deriv (jostDetSol eps zeta) X -
        (deriv (dimlessZeroMode eps) X / dimlessZeroMode eps X) * jostDetSol eps zeta X) ^ 2 +
        zeta ^ 2 * jostDetSol eps zeta X ^ 2) X := by
  let J := jostDetSol eps zeta
  let g₀ := dimlessZeroMode eps
  obtain ⟨_, _, _, hJd⟩ := c2_props (contDiff_jostDetSol heps zeta)
  obtain ⟨_, _, _, hg₀d⟩ := c2_props ((contDiff_dimlessZeroMode eps).of_le (by simp))
  have hg₀_ne : g₀ X ≠ 0 := dimlessZeroMode_ne_zero eps X
  have hg₀_ode : deriv (deriv g₀) X = (1 - localizedWell eps X) * g₀ X := by
    have h := dimlessFluctOp_dimlessZeroMode_eq_zero eps X
    rw [dimlessFluctOp_apply, hessianPotential_def] at h
    linarith
  have hJ_ode : deriv (deriv J) X = (1 + zeta ^ 2 - localizedWell eps X) * J X := by
    rw [deriv_deriv_jostDetSol heps zeta X, euclidFreq_sq]
  have hL : HasDerivAt (fun t ↦ deriv g₀ t / g₀ t)
      ((1 - localizedWell eps X) - (deriv g₀ X / g₀ X) ^ 2) X := by
    refine ((hg₀d X).2.fun_div (hg₀d X).1 hg₀_ne).congr_deriv ?_
    rw [hg₀_ode]; dsimp only [g₀]
    rw [sub_div, div_pow, mul_assoc, ← sq,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (dimlessZeroMode_ne_zero eps X))]; ring
  have hJ' : HasDerivAt (fun t ↦ deriv J t - (deriv g₀ t / g₀ t) * J t)
      (((1 + zeta ^ 2 - localizedWell eps X) * J X) -
        (((1 - localizedWell eps X) - (deriv g₀ X / g₀ X) ^ 2) * J X +
          (deriv g₀ X / g₀ X) * deriv J X)) X := by
    have hd2 := (hJd X).2
    rw [hJ_ode] at hd2
    exact hd2.sub (hL.fun_mul (hJd X).1)
  change HasDerivAt (susyPiconeBracket eps zeta) _ X
  exact ((hJd X).1.fun_mul hJ').congr_deriv (by ring)

/-- Asymptotic vanishing `susyPiconeBracket eps zeta X → 0` as `X → +∞` (`eps ≠ 0`). -/
theorem tendsto_susyPiconeBracket_atTop {eps : ℝ} (heps : eps ≠ 0) (zeta : ℝ) :
    Tendsto (susyPiconeBracket eps zeta) atTop (𝓝 0) := by
  obtain ⟨hJ, hJ'⟩ := tendsto_jostDetSol_zero_atTop heps zeta
  have hLJ : Tendsto (fun X ↦
      (deriv (dimlessZeroMode eps) X / dimlessZeroMode eps X) * jostDetSol eps zeta X)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun X ↦ ?_) (by simpa using hJ.abs)
    rw [Real.norm_eq_abs, abs_mul]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (dimlessZeroMode_logDeriv_bounded eps X) (abs_nonneg _)
  have hfac := hJ'.sub hLJ
  rw [sub_zero] at hfac
  simpa only [susyPiconeBracket_def, mul_zero] using hJ.mul hfac

/-- Global strict negativity `susyPiconeBracket eps zeta X < 0` (`eps ≠ 0`, `zeta ≠ 0`). -/
theorem susyPiconeBracket_lt_zero {eps zeta : ℝ} (heps : eps ≠ 0) (hzeta : zeta ≠ 0) (X : ℝ) :
    susyPiconeBracket eps zeta X < 0 := by
  let B := susyPiconeBracket eps zeta
  let B' : ℝ → ℝ := fun t ↦ (deriv (jostDetSol eps zeta) t -
    (deriv (dimlessZeroMode eps) t / dimlessZeroMode eps t) * jostDetSol eps zeta t) ^ 2 +
    zeta ^ 2 * jostDetSol eps zeta t ^ 2
  have hBd : ∀ t, HasDerivAt B (B' t) t := hasDerivAt_susyPiconeBracket heps zeta
  have hB_mono : Monotone B := monotone_of_deriv_nonneg (fun t ↦ (hBd t).differentiableAt)
    fun t ↦ by rw [(hBd t).deriv]; dsimp only [B']; positivity
  have hB'_cont : Continuous B' := by
    have hJ := (contDiff_jostDetSol heps zeta).continuous
    have hJ' := (c2_props (contDiff_jostDetSol heps zeta)).2.2.1
    have hg₀ := cont_dimlessZeroMode eps
    have hg₀' := (c2_props ((contDiff_dimlessZeroMode eps).of_le (by simp))).2.2.1
    exact Continuous.add ((hJ'.sub ((hg₀'.div hg₀ (dimlessZeroMode_ne_zero eps)).mul hJ)).pow 2)
      (continuous_const.mul (hJ.pow 2))
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp (tendsto_exp_mul_jostDetSol heps zeta)).1 (1 / 2) (by norm_num))
  set Y := max Y₀ (X + 1)
  have hXY : X < Y := by linarith [le_max_right Y₀ (X + 1)]
  have hJY_pos : 0 < jostDetSol eps zeta Y := by
    have h1 := hY₀ Y (le_max_left _ _)
    have hexp : 0 < exp (euclidFreq zeta * Y) := Real.exp_pos _
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos hexp.le hle]
  have hInt_pos : 0 < ∫ t in X..Y, B' t :=
    intervalIntegral.integral_pos hXY hB'_cont.continuousOn (fun t _ ↦ by dsimp [B']; positivity)
      ⟨Y, right_mem_Icc.mpr hXY.le, by
        have hz2 : 0 < zeta ^ 2 := sq_pos_of_ne_zero hzeta
        have hj2 : 0 < jostDetSol eps zeta Y ^ 2 := sq_pos_of_ne_zero hJY_pos.ne'
        dsimp only [B']; positivity⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hBd t)
    (hB'_cont.intervalIntegrable X Y)
  have hBY_le : B Y ≤ 0 :=
    ge_of_tendsto (tendsto_susyPiconeBracket_atTop heps zeta)
      ((eventually_ge_atTop Y).mono fun _ hs ↦ hB_mono hs)
  linarith

/-- Explicit formula at `zeta = 0`: `jostDetSol eps 0 X = c * dimlessZeroMode eps X`. -/
theorem jostDetSol_zero_freq_eq {eps : ℝ} (heps : eps ≠ 0) (X : ℝ) :
    jostDetSol eps 0 X =
      (|eps| ^ 3 / (4 * (1 + eps ^ 2) ^ ((3 : ℝ) / 2))) * dimlessZeroMode eps X := by
  set c : ℝ := |eps| ^ 3 / (4 * (1 + eps ^ 2) ^ ((3 : ℝ) / 2))
  have hlim_g0 : Tendsto (fun t : ℝ ↦ exp t * dimlessZeroMode eps t) atTop
      (𝓝 (4 * (1 + eps ^ 2) ^ ((3 : ℝ) / 2) / |eps| ^ 3)) := by
    have hexp_lim : Tendsto (fun t : ℝ ↦ exp (-t)) atTop (𝓝 0) := by
      simpa only [neg_one_mul] using tendsto_exp_neg_mul one_pos
    have hnum_lim : Tendsto (fun t : ℝ ↦
        (1 + eps ^ 2) ^ ((3 : ℝ) / 2) * ((1 + exp (-t)) / 2)) atTop
        (𝓝 ((1 + eps ^ 2) ^ ((3 : ℝ) / 2) * ((1 + 0) / 2))) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.add hexp_lim).div_const 2)
    have hden_lim : Tendsto (fun t : ℝ ↦
        (exp (-t) + eps ^ 2 * ((1 + exp (-t)) / 2) ^ 2) ^ ((3 : ℝ) / 2)) atTop
        (𝓝 ((0 + eps ^ 2 * ((1 + 0) / 2) ^ 2) ^ ((3 : ℝ) / 2))) :=
      (hexp_lim.add (tendsto_const_nhds.mul
        (((tendsto_const_nhds.add hexp_lim).div_const 2).pow 2))).rpow_const
        (Or.inl (by positivity : (0 : ℝ) + eps ^ 2 * ((1 + 0) / 2) ^ 2 ≠ 0))
    have hdiv := hnum_lim.div hden_lim (by
      have : (0 : ℝ) + eps ^ 2 * ((1 + 0) / 2) ^ 2 = (|eps| / 2) ^ 2 := by rw [← sq_abs eps]; ring
      rw [this]; positivity)
    have hlim_eq : (1 + eps ^ 2) ^ ((3 : ℝ) / 2) * ((1 + 0) / 2) /
        (0 + eps ^ 2 * ((1 + 0) / 2) ^ 2) ^ ((3 : ℝ) / 2) =
        4 * (1 + eps ^ 2) ^ ((3 : ℝ) / 2) / |eps| ^ 3 := by
      have hsq : ((0 : ℝ) + eps ^ 2 * ((1 + 0) / 2) ^ 2) ^ ((3 : ℝ) / 2) = (|eps| / 2) ^ 3 := by
        rw [show (0 : ℝ) + eps ^ 2 * ((1 + 0) / 2) ^ 2 = (|eps| / 2) ^ 2 by
            rw [← sq_abs eps]; ring,
          ← Real.rpow_natCast (|eps| / 2) 2, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hsq]
      field_simp [abs_ne_zero.mpr heps]; ring
    rw [hlim_eq] at hdiv
    refine hdiv.congr fun t ↦ ?_
    have hcosh : Real.cosh (t / 2) = exp (t / 2) * ((1 + exp (-t)) / 2) := by
      rw [Real.cosh_eq, show -(t / 2) = t / 2 + (-t) by ring, Real.exp_add]; ring
    have hD : 1 + eps ^ 2 * Real.cosh (t / 2) ^ 2 =
        exp t * (exp (-t) + eps ^ 2 * ((1 + exp (-t)) / 2) ^ 2) := by
      have hex : exp t * exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [hcosh, mul_pow, show exp (t / 2) ^ 2 = exp t by rw [← Real.exp_nat_mul]; congr 1; ring]
      linear_combination -hex
    have hrpow_D : (1 + eps ^ 2 * Real.cosh (t / 2) ^ 2) ^ ((3 : ℝ) / 2) =
        exp (3 / 2 * t) * (exp (-t) + eps ^ 2 * ((1 + exp (-t)) / 2) ^ 2) ^ ((3 : ℝ) / 2) := by
      rw [hD, Real.mul_rpow (Real.exp_pos t).le (by positivity), ← Real.exp_mul,
        show t * ((3 : ℝ) / 2) = 3 / 2 * t by ring]
    have hexp32 : exp (t / 2) * exp t = exp (3 / 2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [Pi.div_apply]
    rw [dimlessZeroMode_apply, hrpow_D, hcosh]
    have h32 : exp (3 / 2 * t) ≠ 0 := Real.exp_ne_zero _
    rw [show exp t * ((1 + eps ^ 2) ^ ((3 : ℝ) / 2) * (exp (t / 2) * ((1 + exp (-t)) / 2)) /
        (exp (3 / 2 * t) * (exp (-t) + eps ^ 2 * ((1 + exp (-t)) / 2) ^ 2) ^ ((3 : ℝ) / 2))) =
        ((1 + eps ^ 2) ^ ((3 : ℝ) / 2) * ((1 + exp (-t)) / 2) * (exp (t / 2) * exp t)) /
        (exp (3 / 2 * t) * (exp (-t) + eps ^ 2 * ((1 + exp (-t)) / 2) ^ 2) ^ ((3 : ℝ) / 2)) by
        ring,
      hexp32, mul_comm (exp (3 / 2 * t)), mul_div_mul_right _ _ h32]
  have hode_y : ∀ t, deriv (deriv (fun s ↦ c * dimlessZeroMode eps s)) t =
      (euclidFreq 0 ^ 2 - localizedWell eps t) * (c * dimlessZeroMode eps t) := fun t ↦ by
    have hd1 : deriv (fun s ↦ c * dimlessZeroMode eps s) =
        fun s ↦ c * deriv (dimlessZeroMode eps) s := by
      ext s; exact deriv_const_mul_field c
    have hd2 : deriv (deriv (fun s ↦ c * dimlessZeroMode eps s)) t =
        c * deriv (deriv (dimlessZeroMode eps)) t := by
      rw [hd1]; exact deriv_const_mul_field c
    have heq := dimlessFluctOp_dimlessZeroMode_eq_zero eps t
    rw [dimlessFluctOp_apply, hessianPotential_def] at heq
    rw [hd2, euclidFreq_zero, one_pow]
    linear_combination -c * heq
  have hlim_y : Tendsto (fun t ↦ exp (euclidFreq 0 * t) * (c * dimlessZeroMode eps t))
      atTop (𝓝 1) := by
    have hmul := hlim_g0.const_mul c
    have heq1 : c * (4 * (1 + eps ^ 2) ^ ((3 : ℝ) / 2) / |eps| ^ 3) = 1 := by
      dsimp only [c]
      have ha : |eps| ≠ 0 := abs_ne_zero.mpr heps
      have hp : (1 + eps ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
      field_simp [ha, hp]
    rw [heq1] at hmul
    refine hmul.congr fun t ↦ ?_
    rw [euclidFreq_zero, one_mul]; ring
  have heq := ODE.eq_jostDecay_of_tendsto_exp_mul (euclidFreq_pos 0) (cont_well eps)
    (integrableOn_localizedWell heps) (contDiff_const.mul ((contDiff_dimlessZeroMode eps).of_le
      (by simp))) hode_y hlim_y
  exact (congrFun heq X).symm

/-- Global strict positivity `0 < jostDetSol eps zeta X` for all `eps ≠ 0`, `zeta`, `X`. -/
theorem jostDetSol_pos {eps : ℝ} (heps : eps ≠ 0) (zeta X : ℝ) :
    0 < jostDetSol eps zeta X := by
  by_cases hzeta : zeta = 0
  · subst hzeta
    rw [jostDetSol_zero_freq_eq heps]
    exact mul_pos (div_pos (pow_pos (abs_pos.mpr heps) 3) (by positivity))
      (dimlessZeroMode_pos eps X)
  · have hne : ∀ t, jostDetSol eps zeta t ≠ 0 := fun t ht ↦ by
      have hlt := susyPiconeBracket_lt_zero heps hzeta t
      rw [susyPiconeBracket_apply, ht, zero_mul] at hlt
      exact lt_irrefl 0 hlt
    obtain ⟨Y, hY⟩ := eventually_atTop.mp
      ((tendsto_order.mp (tendsto_exp_mul_jostDetSol heps zeta)).1 (1 / 2) (by norm_num))
    have hJY_pos : 0 < jostDetSol eps zeta Y := by
      have h1 := hY Y le_rfl
      have hexp : 0 < exp (euclidFreq zeta * Y) := Real.exp_pos _
      by_contra hle; push Not at hle
      linarith [mul_nonpos_of_nonneg_of_nonpos hexp.le hle]
    by_contra hle; push Not at hle
    have hlt : jostDetSol eps zeta X < 0 := lt_of_le_of_ne hle (hne X)
    have hcont := (contDiff_jostDetSol heps zeta).continuous
    rcases le_or_gt X Y with hXY | hYX
    · obtain ⟨t, _, ht0⟩ := intermediate_value_Icc hXY hcont.continuousOn ⟨hlt.le, hJY_pos.le⟩
      exact hne t ht0
    · obtain ⟨t, _, ht0⟩ := intermediate_value_Icc' hYX.le hcont.continuousOn ⟨hlt.le, hJY_pos.le⟩
      exact hne t ht0

private lemma deriv_dimlessZeroMode_zero (eps : ℝ) : deriv (dimlessZeroMode eps) 0 = 0 := by
  rw [(hasDerivAt_dimlessZeroMode eps 0).deriv]; simp

/-- Strict negativity of the origin slope `J_s'(0) < 0` (`eps ≠ 0`, `zeta ≠ 0`). -/
theorem deriv_jostDetSol_zero_neg {eps zeta : ℝ} (heps : eps ≠ 0) (hzeta : zeta ≠ 0) :
    deriv (jostDetSol eps zeta) 0 < 0 := by
  have hlt := susyPiconeBracket_lt_zero heps hzeta 0
  rw [susyPiconeBracket_apply, deriv_dimlessZeroMode_zero, zero_div, zero_mul, sub_zero] at hlt
  have hpos := jostDetSol_pos heps zeta 0
  nlinarith

/-- Exact integrated zero-mode Wronskian slope identity:
`-J_s'(0) = ζ² ∫_{[0, ∞)} J_s(X) g₀(X) dX` (`eps ≠ 0`). -/
theorem neg_deriv_jostDetSol_zero_eq {eps : ℝ} (heps : eps ≠ 0) (zeta : ℝ) :
    -deriv (jostDetSol eps zeta) 0 =
      zeta ^ 2 * ∫ X in Ici (0 : ℝ), jostDetSol eps zeta X * dimlessZeroMode eps X := by
  let J := jostDetSol eps zeta; let g₀ := dimlessZeroMode eps
  obtain ⟨_, _, _, hJd⟩ := c2_props (contDiff_jostDetSol heps zeta)
  obtain ⟨_, _, _, hg₀d⟩ := c2_props ((contDiff_dimlessZeroMode eps).of_le (by simp))
  let W : ℝ → ℝ := fun X ↦ J X * deriv g₀ X - deriv J X * g₀ X
  have hW_deriv : ∀ X : ℝ, HasDerivAt W (-(zeta ^ 2 * (J X * g₀ X))) X := fun X ↦ by
    have hg₀_ode : deriv (deriv g₀) X = (1 - localizedWell eps X) * g₀ X := by
      have h := dimlessFluctOp_dimlessZeroMode_eq_zero eps X
      rw [dimlessFluctOp_apply, hessianPotential_def] at h; linarith
    have hJ_ode : deriv (deriv J) X = (1 + zeta ^ 2 - localizedWell eps X) * J X := by
      rw [deriv_deriv_jostDetSol heps zeta X, euclidFreq_sq]
    have h1 := (hJd X).1.mul ((hg₀d X).2.congr_deriv hg₀_ode)
    have h2 := ((hJd X).2.congr_deriv hJ_ode).mul (hg₀d X).1
    exact (h1.sub h2).congr_deriv (by ring)
  obtain ⟨hJ_lim, hJ'_lim⟩ := tendsto_jostDetSol_zero_atTop heps zeta
  have hg₀_lim : Tendsto g₀ atTop (𝓝 0) := by
    have hC : 0 ≤ 4 * (1 + eps ^ 2) ^ ((3 : ℝ) / 2) / |eps| ^ 3 := by positivity
    have hlim_c := (tendsto_exp_neg_mul one_pos).const_mul
      (4 * (1 + eps ^ 2) ^ ((3 : ℝ) / 2) / |eps| ^ 3)
    rw [mul_zero] at hlim_c
    refine squeeze_zero (fun X ↦ (dimlessZeroMode_pos eps X).le) (fun X ↦ ?_) hlim_c
    by_cases hX : 0 ≤ X
    · simpa [g₀, abs_of_nonneg hX, neg_one_mul] using dimlessZeroMode_le_exp heps X
    · push Not at hX
      exact (dimlessZeroMode_le_exp heps X).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [abs_of_neg hX])) hC)
  have hg₀'_lim : Tendsto (deriv g₀) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun X ↦ ?_) (by simpa only [abs_zero] using hg₀_lim.abs)
    rw [Real.norm_eq_abs, show deriv g₀ X = (deriv g₀ X / g₀ X) * g₀ X by
      dsimp only [g₀]
      exact (div_mul_cancel₀ _ (dimlessZeroMode_ne_zero eps X)).symm, abs_mul]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (dimlessZeroMode_logDeriv_bounded eps X) (abs_nonneg _)
  have hW_lim : Tendsto W atTop (𝓝 0) := by
    simpa [W] using (hJ_lim.mul hg₀'_lim).sub (hJ'_lim.mul hg₀_lim)
  obtain ⟨B, _, hJ_bd⟩ := bounded_of_tendsto (X := (0 : ℝ))
    (contDiff_jostDetSol heps zeta).continuous hJ_lim
  have hJg_int : IntegrableOn (fun X ↦ J X * g₀ X) (Ici 0) := by
    refine ((integrableOn_dimlessZeroMode_Ici heps).const_mul B).mono'
      (((contDiff_jostDetSol heps zeta).continuous.mul
        (cont_dimlessZeroMode eps)).aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with X (hX : 0 ≤ X)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dimlessZeroMode_pos eps X)]
    dsimp only [J]; exact mul_le_mul_of_nonneg_right (hJ_bd X hX) (dimlessZeroMode_pos eps X).le
  have hW'_int : IntegrableOn (fun X ↦ -(zeta ^ 2 * (J X * g₀ X))) (Ioi 0) :=
    IntegrableOn.mono_set ((hJg_int.const_mul (zeta ^ 2)).neg) Ioi_subset_Ici_self
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun X _ ↦ hW_deriv X) hW'_int hW_lim
  have hW0 : W 0 = -deriv J 0 := by
    dsimp only [W, g₀]; rw [dimlessZeroMode_zero, deriv_dimlessZeroMode_zero]; ring
  rw [integral_neg, integral_const_mul] at hftc; rw [integral_Ici_eq_integral_Ioi]
  dsimp only [J, g₀] at hftc hW0; linarith

/-! ### 2. Half-Line Determinant, Vacuum Normalization, & Riccati Equations -/

/-- Half-line imaginary-frequency determinant `D_ε(ζ) = J_s(0) (-J_s'(0)) / s`. -/
noncomputable def halfLineDet (eps zeta : ℝ) : ℝ :=
  jostDetSol eps zeta 0 * (-deriv (jostDetSol eps zeta) 0) / euclidFreq zeta

/-- Function-level unfolding of `halfLineDet`. -/
theorem halfLineDet_def (eps zeta : ℝ) : halfLineDet eps zeta =
    jostDetSol eps zeta 0 * (-deriv (jostDetSol eps zeta) 0) / euclidFreq zeta := by rfl

/-- Pointwise evaluation of `halfLineDet`. -/
theorem halfLineDet_apply (eps zeta : ℝ) : halfLineDet eps zeta =
    jostDetSol eps zeta 0 * (-deriv (jostDetSol eps zeta) 0) / euclidFreq zeta := by rfl

/-- Strict positivity `0 < D_ε(ζ)` (`eps ≠ 0`, `zeta ≠ 0`). -/
theorem halfLineDet_pos {eps zeta : ℝ} (heps : eps ≠ 0) (hzeta : zeta ≠ 0) :
    0 < halfLineDet eps zeta := by
  rw [halfLineDet_apply]
  exact div_pos (mul_pos (jostDetSol_pos heps zeta 0)
    (neg_pos.mpr (deriv_jostDetSol_zero_neg heps hzeta))) (euclidFreq_pos zeta)

/-- Continuity of `zeta ↦ halfLineDet eps zeta` on `ℝ` (`eps ≠ 0`). -/
theorem continuous_halfLineDet {eps : ℝ} (heps : eps ≠ 0) : Continuous (halfLineDet eps) :=
  continuous_iff_continuousAt.mpr fun zeta₀ ↦ ((continuousAt_jostDetSol heps zeta₀ 0).mul
    (continuousAt_deriv_jostDetSol heps zeta₀ 0).neg).div
    (continuous_euclidFreq.continuousAt (x := zeta₀)) (euclidFreq_pos zeta₀).ne'

/-- Continuity of `halfLineDet eps` on any subset `s : Set ℝ` (`eps ≠ 0`). -/
theorem continuousOn_halfLineDet {eps : ℝ} (heps : eps ≠ 0) (s : Set ℝ) :
    ContinuousOn (halfLineDet eps) s := (continuous_halfLineDet heps).continuousOn

/-- Vacuum normalization: for `q ≡ 0`, the half-line determinant equals `1`. -/
theorem halfLineDet_zero_well (zeta : ℝ) :
    ODE.jostDecay (euclidFreq zeta) 0 0 *
      (-deriv (ODE.jostDecay (euclidFreq zeta) 0) 0) / euclidFreq zeta = 1 := by
  have hs := euclidFreq_pos zeta
  have hfn : ODE.jostDecay (euclidFreq zeta) 0 = fun X ↦ exp (-euclidFreq zeta * X) := by
    ext X; exact ODE.jostDecay_zero_pot hs X
  have hd : HasDerivAt (fun X : ℝ ↦ exp (-euclidFreq zeta * X)) (-euclidFreq zeta) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul (-euclidFreq zeta)).exp using 1; simp
  rw [hfn]; dsimp only
  rw [mul_zero, Real.exp_zero, hd.deriv]
  field_simp [hs.ne']

/-- Riccati variable `r(X) = J_s'(X) / J_s(X) + s` (Appendix C). -/
noncomputable def riccatiR (eps zeta X : ℝ) : ℝ :=
  deriv (jostDetSol eps zeta) X / jostDetSol eps zeta X + euclidFreq zeta

/-- Function-level unfolding of `riccatiR`. -/
theorem riccatiR_def (eps zeta : ℝ) : riccatiR eps zeta =
    fun X ↦ deriv (jostDetSol eps zeta) X / jostDetSol eps zeta X + euclidFreq zeta := by rfl

/-- Pointwise evaluation of `riccatiR`. -/
theorem riccatiR_apply (eps zeta X : ℝ) : riccatiR eps zeta X =
    deriv (jostDetSol eps zeta) X / jostDetSol eps zeta X + euclidFreq zeta := by rfl

/-- Log-envelope variable `b(X) = log (J_s(X) e^{s X})` (Appendix C). -/
noncomputable def logEnvelopeB (eps zeta X : ℝ) : ℝ :=
  log (jostDetSol eps zeta X * exp (euclidFreq zeta * X))

/-- Function-level unfolding of `logEnvelopeB`. -/
theorem logEnvelopeB_def (eps zeta : ℝ) : logEnvelopeB eps zeta =
    fun X ↦ log (jostDetSol eps zeta X * exp (euclidFreq zeta * X)) := by rfl

/-- Pointwise evaluation of `logEnvelopeB`. -/
theorem logEnvelopeB_apply (eps zeta X : ℝ) : logEnvelopeB eps zeta X =
    log (jostDetSol eps zeta X * exp (euclidFreq zeta * X)) := by rfl

/-- Riccati differential equation `r'(X) = 2 s r(X) - r(X)² - u_ε(X)` (Eq. C.4, `eps ≠ 0`). -/
theorem hasDerivAt_riccatiR {eps : ℝ} (heps : eps ≠ 0) (zeta X : ℝ) :
    HasDerivAt (riccatiR eps zeta)
      (2 * euclidFreq zeta * riccatiR eps zeta X - riccatiR eps zeta X ^ 2 -
        localizedWell eps X) X := by
  let J := jostDetSol eps zeta
  obtain ⟨_, _, _, hJd⟩ := c2_props (contDiff_jostDetSol heps zeta)
  have hJ_ne : J X ≠ 0 := (jostDetSol_pos heps zeta X).ne'
  refine (((hJd X).2.fun_div (hJd X).1 hJ_ne).add_const (euclidFreq zeta)).congr_deriv ?_
  rw [deriv_deriv_jostDetSol heps zeta X, riccatiR_apply]
  field_simp [(jostDetSol_pos heps zeta X).ne']; ring

/-- Envelope differential equation `b'(X) = r(X)` (Eq. C.4, `eps ≠ 0`). -/
theorem hasDerivAt_logEnvelopeB {eps : ℝ} (heps : eps ≠ 0) (zeta X : ℝ) :
    HasDerivAt (logEnvelopeB eps zeta) (riccatiR eps zeta X) X := by
  let J := jostDetSol eps zeta
  let s := euclidFreq zeta
  obtain ⟨_, _, _, hJd⟩ := c2_props (contDiff_jostDetSol heps zeta)
  have hexp_d : HasDerivAt (fun t : ℝ ↦ exp (s * t)) (s * exp (s * X)) X :=
    (((hasDerivAt_id' X).const_mul s).exp).congr_deriv (by ring)
  have hpos : J X * exp (s * X) ≠ 0 :=
    mul_ne_zero (jostDetSol_pos heps zeta X).ne' (Real.exp_ne_zero _)
  refine ((hJd X).1.fun_mul hexp_d |>.log hpos).congr_deriv ?_
  rw [riccatiR_apply]
  field_simp [(jostDetSol_pos heps zeta X).ne', Real.exp_ne_zero (s * X)]; ring

/-- Asymptotic boundary condition `r(X) → 0` as `X → +∞` (`eps ≠ 0`). -/
theorem tendsto_riccatiR_atTop {eps : ℝ} (heps : eps ≠ 0) (zeta : ℝ) :
    Tendsto (riccatiR eps zeta) atTop (𝓝 0) := by
  have hdiv := (tendsto_exp_mul_deriv_jostDetSol heps zeta).div
    (tendsto_exp_mul_jostDetSol heps zeta) one_ne_zero
  have hlim := hdiv.add (tendsto_const_nhds (x := euclidFreq zeta))
  rw [div_one, neg_add_cancel] at hlim
  refine hlim.congr fun X ↦ ?_
  dsimp only [Pi.add_apply, Pi.div_apply]; rw [riccatiR_apply]
  field_simp [Real.exp_ne_zero (euclidFreq zeta * X)]

/-- Asymptotic boundary condition `b(X) → 0` as `X → +∞` (`eps ≠ 0`). -/
theorem tendsto_logEnvelopeB_atTop {eps : ℝ} (heps : eps ≠ 0) (zeta : ℝ) :
    Tendsto (logEnvelopeB eps zeta) atTop (𝓝 0) := by
  have hlim := (Real.continuousAt_log one_ne_zero).tendsto.comp
    (tendsto_exp_mul_jostDetSol heps zeta)
  rw [Real.log_one] at hlim
  exact hlim.congr fun X ↦ by dsimp only [Function.comp_apply]; rw [logEnvelopeB_apply, mul_comm]

/-- Riccati positivity condition `r(0) / s < 1` (`eps ≠ 0`, `zeta ≠ 0`). -/
theorem riccatiR_zero_div_lt_one {eps zeta : ℝ} (heps : eps ≠ 0) (hzeta : zeta ≠ 0) :
    riccatiR eps zeta 0 / euclidFreq zeta < 1 := by
  rw [riccatiR_apply, add_div, div_self (euclidFreq_pos zeta).ne']
  have hJ0 := jostDetSol_pos heps zeta 0
  have hJ'0 := deriv_jostDetSol_zero_neg heps hzeta
  have hs := euclidFreq_pos zeta
  linarith [div_neg_of_neg_of_pos hJ'0 (mul_pos hJ0 hs),
    show deriv (jostDetSol eps zeta) 0 / jostDetSol eps zeta 0 / euclidFreq zeta =
      deriv (jostDetSol eps zeta) 0 / (jostDetSol eps zeta 0 * euclidFreq zeta) by ring]

/-- Riccati determinant identity `log D_ε(ζ) = 2 b(0) + log(1 - r(0) / s)` (Eq. C.5). -/
theorem log_halfLineDet_eq_riccati {eps zeta : ℝ} (heps : eps ≠ 0) (hzeta : zeta ≠ 0) :
    log (halfLineDet eps zeta) =
      2 * logEnvelopeB eps zeta 0 + log (1 - riccatiR eps zeta 0 / euclidFreq zeta) := by
  have hJ0 := jostDetSol_pos heps zeta 0
  have hs := euclidFreq_pos zeta
  have hr1 : 0 < 1 - riccatiR eps zeta 0 / euclidFreq zeta :=
    sub_pos.mpr (riccatiR_zero_div_lt_one heps hzeta)
  have hD_eq : halfLineDet eps zeta =
      jostDetSol eps zeta 0 ^ 2 * (1 - riccatiR eps zeta 0 / euclidFreq zeta) := by
    rw [halfLineDet_apply, riccatiR_apply]
    field_simp [hJ0.ne', hs.ne']; ring
  rw [hD_eq, Real.log_mul (pow_ne_zero 2 hJ0.ne') hr1.ne', Real.log_pow, Nat.cast_ofNat,
    logEnvelopeB_apply, mul_zero, Real.exp_zero, mul_one]

/-! ### 3. Born Subtraction, Small-`ζ` Singularity, & Convergent `oneLoopDetF` -/

/-- Full-line Born integral `I_ε = ∫_ℝ u_ε(X) dX`. -/
noncomputable def wellBornIntegral (eps : ℝ) : ℝ := ∫ X : ℝ, localizedWell eps X

/-- Function-level unfolding of `wellBornIntegral`. -/
theorem wellBornIntegral_def (eps : ℝ) :
    wellBornIntegral eps = ∫ X : ℝ, localizedWell eps X := by rfl

/-- Half-line symmetry `I_ε = 2 ∫_{[0, ∞)} u_ε(X) dX` (`eps ≠ 0`). -/
theorem wellBornIntegral_eq_two_mul_Ici {eps : ℝ} (heps : eps ≠ 0) :
    wellBornIntegral eps = 2 * ∫ X in Ici (0 : ℝ), localizedWell eps X :=
  (integrable_even_of_Ici (localizedWell_neg eps) (integrableOn_localizedWell heps)).2

/-- Strict positivity `0 < I_ε` (`eps ≠ 0`). -/
theorem wellBornIntegral_pos {eps : ℝ} (heps : eps ≠ 0) : 0 < wellBornIntegral eps := by
  rw [wellBornIntegral_def]
  have hint := integrable_localizedWell heps
  have h0 : 0 < ∫ X in (-1 : ℝ)..1, localizedWell eps X :=
    intervalIntegral.integral_pos (by norm_num) (cont_well eps).continuousOn
      (fun _ _ ↦ localizedWell_nonneg eps _) ⟨0, by norm_num, localizedWell_pos eps 0⟩
  have hle : ∫ X in (-1 : ℝ)..1, localizedWell eps X ≤ ∫ X : ℝ, localizedWell eps X := by
    calc ∫ X in (-1 : ℝ)..1, localizedWell eps X
        = ∫ X in Ioc (-1 : ℝ) 1, localizedWell eps X :=
          intervalIntegral.integral_of_le (by norm_num)
      _ ≤ ∫ X in (univ : Set ℝ), localizedWell eps X :=
          setIntegral_mono_set hint.integrableOn
            (Eventually.of_forall fun _ ↦ localizedWell_nonneg eps _)
            (Eventually.of_forall fun _ _ ↦ mem_univ _)
      _ = ∫ X : ℝ, localizedWell eps X := setIntegral_univ
  linarith

/-- Born-subtracted integrand `log D_ε(ζ) + I_ε / (2 √(1 + ζ²))` of `Eq. (eq:det)`. -/
noncomputable def oneLoopDetIntegrand (eps zeta : ℝ) : ℝ :=
  log (halfLineDet eps zeta) + wellBornIntegral eps / (2 * euclidFreq zeta)

/-- Function-level unfolding of `oneLoopDetIntegrand`. -/
theorem oneLoopDetIntegrand_def (eps : ℝ) : oneLoopDetIntegrand eps =
    fun zeta ↦ log (halfLineDet eps zeta) + wellBornIntegral eps / (2 * euclidFreq zeta) := by rfl

/-- Pointwise evaluation of `oneLoopDetIntegrand`. -/
theorem oneLoopDetIntegrand_apply (eps zeta : ℝ) : oneLoopDetIntegrand eps zeta =
    log (halfLineDet eps zeta) + wellBornIntegral eps / (2 * euclidFreq zeta) := by rfl

/-- One-loop quantum correction via the Euclidean determinant integral `F(ε)` (`eq:det`). -/
noncomputable def oneLoopDetF (eps : ℝ) : ℝ :=
  1 / (2 * Real.pi) * ∫ zeta in Ioi (0 : ℝ), oneLoopDetIntegrand eps zeta

/-- Function-level unfolding of `oneLoopDetF`. -/
theorem oneLoopDetF_def (eps : ℝ) : oneLoopDetF eps =
    1 / (2 * Real.pi) * ∫ zeta in Ioi (0 : ℝ), oneLoopDetIntegrand eps zeta := by rfl

private lemma volterra_tail_abs_le {eps : ℝ} (heps : eps ≠ 0) {zeta X : ℝ} (hX : 0 ≤ X)
    {M : ℝ} (hZ : ∀ t ≥ X, |exp (euclidFreq zeta * t) * jostDetSol eps zeta t| ≤ M) :
    IntegrableOn (fun t ↦ (1 - exp (-2 * euclidFreq zeta * (t - X))) / (2 * euclidFreq zeta) *
        localizedWell eps t * (exp (euclidFreq zeta * t) * jostDetSol eps zeta t)) (Ici X) ∧
      |∫ t in Ici X, (1 - exp (-2 * euclidFreq zeta * (t - X))) / (2 * euclidFreq zeta) *
        localizedWell eps t * (exp (euclidFreq zeta * t) * jostDetSol eps zeta t)| ≤
        M / (2 * euclidFreq zeta) * ∫ t in Ici X, localizedWell eps t := by
  set s := euclidFreq zeta; have hs := euclidFreq_pos zeta
  have hcont : Continuous (fun t ↦ (1 - exp (-2 * s * (t - X))) / (2 * s) *
      localizedWell eps t * (exp (s * t) * jostDetSol eps zeta t)) :=
    (((continuous_const.sub (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).div_const _).mul
      (cont_well eps)).mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (contDiff_jostDetSol heps zeta).continuous)
  have hpt : ∀ t ≥ X, |(1 - exp (-2 * s * (t - X))) / (2 * s) *
      localizedWell eps t * (exp (s * t) * jostDetSol eps zeta t)| ≤
      M / (2 * s) * localizedWell eps t := fun t ht ↦ by
    have hk0 : 0 ≤ (1 - exp (-2 * s * (t - X))) / (2 * s) :=
      div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) (by positivity)
    have hk1 : (1 - exp (-2 * s * (t - X))) / (2 * s) ≤ 1 / (2 * s) :=
      div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-2 * s * (t - X))]) (by positivity)
    rw [abs_mul, abs_mul, abs_of_nonneg hk0, abs_of_pos (localizedWell_pos eps t)]
    exact (mul_le_mul (mul_le_mul hk1 le_rfl (localizedWell_nonneg eps t) (by positivity))
      (hZ t ht) (abs_nonneg _) (mul_nonneg (by positivity) (localizedWell_nonneg eps t))).trans_eq
      (by ring)
  have hi_u : IntegrableOn (localizedWell eps) (Ici X) :=
    (integrableOn_localizedWell heps).mono_set (Ici_subset_Ici.mpr hX)
  have hi : IntegrableOn (fun t ↦ (1 - exp (-2 * s * (t - X))) / (2 * s) *
      localizedWell eps t * (exp (s * t) * jostDetSol eps zeta t)) (Ici X) := by
    refine (hi_u.const_mul (M / (2 * s))).mono'
      (hcont.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_eq_abs]; exact hpt t ht
  refine ⟨hi, abs_integral_le_integral_abs.trans ?_⟩
  rw [← integral_const_mul]
  refine integral_mono_ae hi.abs (hi_u.const_mul (M / (2 * s))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht; exact hpt t ht

private lemma exp_mul_jostDetSol_abs_le_two {eps : ℝ} (heps : eps ≠ 0) {zeta X₀ : ℝ}
    (hX₀ : 0 ≤ X₀) (htail : ∫ t in Ici X₀, localizedWell eps t ≤ euclidFreq zeta) :
    ∀ X ≥ X₀, |exp (euclidFreq zeta * X) * jostDetSol eps zeta X| ≤ 2 := by
  set s := euclidFreq zeta; have hs := euclidFreq_pos zeta
  let Z : ℝ → ℝ := fun X ↦ exp (s * X) * jostDetSol eps zeta X
  have hZ_cont : Continuous Z :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (contDiff_jostDetSol heps zeta).continuous
  let hZ_bcf := bcf_of_tendsto (X := X₀) hZ_cont (tendsto_exp_mul_jostDetSol heps zeta)
  have hZ_bd : ∀ t ≥ X₀, |Z t| ≤ ‖hZ_bcf‖ := fun t ht ↦ by
    have hn := hZ_bcf.norm_coe_le_norm ⟨t, ht⟩; rwa [Real.norm_eq_abs] at hn
  have hnorm : ‖hZ_bcf‖ ≤ 1 + 1 / 2 * ‖hZ_bcf‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun X ↦ ?_
    have hvol := volterra_jostDetSol heps zeta (hX₀.trans X.2)
    have hvt := (volterra_tail_abs_le heps (hX₀.trans X.2) fun t ht ↦ hZ_bd t (X.2.trans ht)).2
    have hset : ∫ t in Ici X.1, localizedWell eps t ≤ ∫ t in Ici X₀, localizedWell eps t :=
      setIntegral_mono_set ((integrableOn_localizedWell heps).mono_set (Ici_subset_Ici.mpr hX₀))
        (ae_restrict_of_forall_mem measurableSet_Ici fun t _ ↦ localizedWell_nonneg eps t)
        (Eventually.of_forall (Ici_subset_Ici.mpr X.2))
    have hdiv : ‖hZ_bcf‖ / (2 * s) * ∫ t in Ici X.1, localizedWell eps t ≤ 1 / 2 * ‖hZ_bcf‖ := by
      have h1 : (∫ t in Ici X.1, localizedWell eps t) / (2 * s) ≤ 1 / 2 :=
        (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith [hset.trans htail])
      calc ‖hZ_bcf‖ / (2 * s) * ∫ t in Ici X.1, localizedWell eps t
          = (∫ t in Ici X.1, localizedWell eps t) / (2 * s) * ‖hZ_bcf‖ := by ring
        _ ≤ 1 / 2 * ‖hZ_bcf‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    rw [Real.norm_eq_abs]
    have hZX : hZ_bcf X = Z X.1 := rfl
    rw [hZX]; dsimp only [Z]; rw [hvol]
    exact (abs_sub _ _).trans (by rw [abs_one]; linarith)
  exact fun X hX ↦ (hZ_bd X hX).trans (by linarith)

private lemma integrableOn_exp_mul_localizedWell_Z {eps : ℝ} (heps : eps ≠ 0) (zeta : ℝ)
    {X : ℝ} (hX : 0 ≤ X) :
    IntegrableOn (fun t ↦ exp (-2 * euclidFreq zeta * (t - X)) * localizedWell eps t *
      (exp (euclidFreq zeta * t) * jostDetSol eps zeta t)) (Ici X) := by
  set s := euclidFreq zeta; have hs := euclidFreq_pos zeta
  have hZ_cont : Continuous (fun t ↦ exp (s * t) * jostDetSol eps zeta t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (contDiff_jostDetSol heps zeta).continuous
  obtain ⟨B, hB0, hB⟩ :=
    bounded_of_tendsto (X := X) hZ_cont (tendsto_exp_mul_jostDetSol heps zeta)
  refine ((integrableOn_localizedWell heps).mono_set (Ici_subset_Ici.mpr hX) |>.const_mul B).mono'
    (((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
      (cont_well eps) |>.mul hZ_cont).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : X ≤ t)
  have hexp : exp (-2 * s * (t - X)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (localizedWell_pos eps t)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hexp (localizedWell_nonneg eps t)) (hB t ht)
    (abs_nonneg _) (mul_nonneg zero_le_one (localizedWell_nonneg eps t))).trans_eq (by ring)

private lemma deriv_jostDetSol_add_mul_eq {eps : ℝ} (heps : eps ≠ 0) (zeta : ℝ) {X : ℝ}
    (hX : 0 ≤ X) :
    deriv (jostDetSol eps zeta) X + euclidFreq zeta * jostDetSol eps zeta X =
      exp (-euclidFreq zeta * X) * ∫ t in Ici X,
        exp (-2 * euclidFreq zeta * (t - X)) * localizedWell eps t *
          (exp (euclidFreq zeta * t) * jostDetSol eps zeta t) := by
  let J := jostDetSol eps zeta; set s := euclidFreq zeta; have hs := euclidFreq_pos zeta
  obtain ⟨_, _, _, hJd⟩ := c2_props (contDiff_jostDetSol heps zeta)
  let F : ℝ → ℝ := fun t ↦ -exp (-s * t) * (deriv J t + s * J t)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (exp (-s * t) * localizedWell eps t * J t) t := fun t ↦ by
    have he : HasDerivAt (fun r : ℝ ↦ -exp (-s * r)) (s * exp (-s * t)) t := by
      convert (((hasDerivAt_id' t).const_mul (-s)).exp).neg using 1; ring
    have hJ_lin : HasDerivAt (fun r : ℝ ↦ deriv J r + s * J r)
        ((s ^ 2 - localizedWell eps t) * J t + s * deriv J t) t := by
      rw [← deriv_deriv_jostDetSol heps zeta t]; exact (hJd t).2.add ((hJd t).1.const_mul s)
    convert he.mul hJ_lin using 1; ring
  obtain ⟨hJ_lim, hJ'_lim⟩ := tendsto_jostDetSol_zero_atTop heps zeta
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    simpa [F, J, s] using (tendsto_exp_neg_mul hs).neg.mul (hJ'_lim.add (hJ_lim.const_mul s))
  obtain ⟨B, hB0, hB⟩ := bounded_of_tendsto (X := (0 : ℝ))
    (contDiff_jostDetSol heps zeta).continuous hJ_lim
  have hi_ci : IntegrableOn (fun t ↦ exp (-s * t) * localizedWell eps t * J t) (Ici X) := by
    refine ((integrableOn_localizedWell heps).mono_set
      (Ici_subset_Ici.mpr hX) |>.const_mul B).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (cont_well eps)
        |>.mul (contDiff_jostDetSol heps zeta).continuous).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : X ≤ t)
    have hexp : exp (-s * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (localizedWell_pos eps t)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hexp (localizedWell_nonneg eps t))
      (hB t (hX.trans ht)) (abs_nonneg _)
      (mul_nonneg zero_le_one (localizedWell_nonneg eps t))).trans_eq (by ring)
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hF_deriv t) (hi_ci.mono_set Ioi_subset_Ici_self) hF_lim
  rw [← integral_Ici_eq_integral_Ioi] at hint
  have hmul : deriv J X + s * J X =
      exp (s * X) * ∫ t in Ici X, exp (-s * t) * localizedWell eps t * J t := by
    rw [hint]; dsimp [F]
    rw [show 0 - -exp (-s * X) * (deriv J X + s * J X) =
        exp (-s * X) * (deriv J X + s * J X) by ring, ← mul_assoc, ← Real.exp_add]; simp
  have hint_eq :
      ∫ t in Ici X, exp (-2 * s * (t - X)) * localizedWell eps t * (exp (s * t) * J t) =
      exp (2 * s * X) * ∫ t in Ici X, exp (-s * t) * localizedWell eps t * J t := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
    rw [show -2 * s * (t - X) = 2 * s * X + (-2 * s * t) by ring, Real.exp_add]
    have he : exp (-2 * s * t) * exp (s * t) = exp (-s * t) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination localizedWell eps t * J t * exp (2 * s * X) * he
  rw [hmul, hint_eq, ← mul_assoc, ← Real.exp_add]; congr 1; ring_nf

private lemma abs_log_one_add_sub_le {d : ℝ} (hd : |d| ≤ 1 / 2) : |log (1 + d) - d| ≤ d ^ 2 := by
  have h1d : 0 < 1 + d := by linarith [(abs_le.mp hd).1]
  have hup : log (1 + d) - d ≤ d ^ 2 := by
    linarith [Real.log_le_sub_one_of_pos h1d, sq_nonneg d]
  let g : ℝ → ℝ := fun t ↦ log (1 + t) - t + t ^ 2
  have hg_d : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt g (t * (1 + 2 * t) / (1 + t)) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith [ht.1]
    refine ((((hasDerivAt_id' t).const_add 1).log h1t.ne' |>.sub (hasDerivAt_id' t)).add
      ((hasDerivAt_id' t).pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [h1t.ne']; ring
  have hg_cont : ContinuousOn g (Icc (-1 / 2) (1 / 2)) :=
    ((Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
      fun t ht ↦ ne_of_gt (by linarith [ht.1] : 0 < 1 + t)).sub continuousOn_id).add
      (continuous_id.pow 2).continuousOn
  have hg_lo : 0 ≤ g d := by
    have hd_mem := abs_le.mp hd
    rcases le_or_gt 0 d with hd0 | hd0
    · have hmono : MonotoneOn g (Icc 0 (1 / 2)) := monotoneOn_of_deriv_nonneg (convex_Icc 0 _)
        (hg_cont.mono (Icc_subset_Icc (by norm_num) le_rfl))
        (fun t ht ↦ have htm := interior_subset ht
          (hg_d t ⟨by linarith [htm.1], htm.2⟩).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have htm := interior_subset ht
          rw [(hg_d t ⟨by linarith [htm.1], htm.2⟩).deriv]
          exact div_nonneg (mul_nonneg htm.1 (by linarith [htm.1])) (by linarith [htm.1])
      simpa [g] using hmono (left_mem_Icc.mpr (by norm_num)) ⟨hd0, hd_mem.2⟩ hd0
    · have hanti : AntitoneOn g (Icc (-1 / 2) 0) := antitoneOn_of_deriv_nonpos (convex_Icc _ 0)
        (hg_cont.mono (Icc_subset_Icc le_rfl (by norm_num)))
        (fun t ht ↦ have htm := interior_subset ht
          (hg_d t ⟨htm.1, by linarith [htm.2]⟩).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have htm := interior_subset ht
          rw [(hg_d t ⟨htm.1, by linarith [htm.2]⟩).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg htm.2
            (by linarith [htm.1])) (by linarith [htm.1])
      simpa [g] using hanti ⟨by linarith [hd_mem.1], hd0.le⟩
        (right_mem_Icc.mpr (by norm_num)) hd0.le
  exact abs_le.mpr ⟨by dsimp [g] at hg_lo; linarith, hup⟩

private lemma jostDetSol_largeFreq_asymptotics {eps : ℝ} (heps : eps ≠ 0) {zeta : ℝ}
    (hs_geI : ∫ t in Ici (0 : ℝ), localizedWell eps t ≤ euclidFreq zeta) :
    let Ipos := ∫ t in Ici (0 : ℝ), localizedWell eps t
    let M := 6 * (3 + eps ^ 2) / eps ^ 2
    let A1 := (Ipos ^ 2 + M) / 2
    let s := euclidFreq zeta
    |jostDetSol eps zeta 0 - (1 - Ipos / (2 * s))| ≤ A1 / s ^ 2 ∧
      |-deriv (jostDetSol eps zeta) 0 / s - (1 - Ipos / (2 * s))| ≤ (A1 + M) / s ^ 2 := by
  set Ipos : ℝ := ∫ t in Ici (0 : ℝ), localizedWell eps t
  set M : ℝ := 6 * (3 + eps ^ 2) / eps ^ 2; set A1 : ℝ := (Ipos ^ 2 + M) / 2
  set s := euclidFreq zeta; have hs_pos : 0 < s := euclidFreq_pos zeta
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hq_int := integrableOn_localizedWell heps
  let Z : ℝ → ℝ := fun X ↦ exp (s * X) * jostDetSol eps zeta X
  have hZ_cont : Continuous Z :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (contDiff_jostDetSol heps zeta).continuous
  have hZ_le2 : ∀ t ≥ (0 : ℝ), |Z t| ≤ 2 := exp_mul_jostDetSol_abs_le_two heps le_rfl hs_geI
  have hZ_sub1 : ∀ t ≥ (0 : ℝ), |Z t - 1| ≤ Ipos / s := fun t ht ↦ by
    have hvt := (volterra_tail_abs_le heps ht fun r hr ↦ hZ_le2 r (ht.trans hr)).2
    have hset : ∫ r in Ici t, localizedWell eps r ≤ Ipos :=
      setIntegral_mono_set hq_int (ae_restrict_of_forall_mem measurableSet_Ici
        fun r _ ↦ localizedWell_nonneg eps r) (Eventually.of_forall (Ici_subset_Ici.mpr ht))
    rw [show Z t - 1 = -(∫ r in Ici t, (1 - exp (-2 * s * (r - t))) / (2 * s) *
        localizedWell eps r * Z r) by dsimp only [Z]; rw [volterra_jostDetSol heps zeta ht]; ring,
      abs_neg]
    exact hvt.trans ((mul_le_mul_of_nonneg_left hset (by positivity)).trans_eq (by ring))
  have hexp2_int : IntegrableOn (fun t ↦ exp (-2 * s * t)) (Ici 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -2 * s < 0) 0).congr_set_ae Ioi_ae_eq_Ici.symm
  have hexp2_val : ∫ t in Ici (0 : ℝ), exp (-2 * s * t) = 1 / (2 * s) := by
    rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by linarith : -2 * s < 0) 0]
    simp only [mul_zero, Real.exp_zero]; ring
  let E_int := ∫ t in Ici (0 : ℝ), exp (-2 * s * t) * localizedWell eps t * Z t
  have hi_e : IntegrableOn (fun t ↦ exp (-2 * s * t) * localizedWell eps t * Z t) (Ici 0) := by
    simpa only [sub_zero] using integrableOn_exp_mul_localizedWell_Z heps zeta le_rfl
  have hE_bd : |E_int| ≤ M / s := by
    have hmono : ∫ t in Ici (0 : ℝ), |exp (-2 * s * t) * localizedWell eps t * Z t| ≤
        (2 * M) * ∫ t in Ici (0 : ℝ), exp (-2 * s * t) := by
      rw [← integral_const_mul]
      refine integral_mono_ae hi_e.abs (hexp2_int.const_mul (2 * M)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : 0 ≤ t)
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (localizedWell_pos eps t)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (localizedWell_le_const heps t)
        (Real.exp_pos _).le) (hZ_le2 t ht) (abs_nonneg _)
        (mul_nonneg (Real.exp_pos _).le hM_pos.le)).trans_eq (by ring)
    refine abs_integral_le_integral_abs.trans (hmono.trans ?_)
    rw [hexp2_val]; ring_nf; rfl
  let δ₁ := jostDetSol eps zeta 0 - (1 - Ipos / (2 * s))
  have hδ1_bd : |δ₁| ≤ A1 / s ^ 2 := by
    have hvol0 := volterra_jostDetSol heps zeta le_rfl
    rw [mul_zero, Real.exp_zero, one_mul] at hvol0
    have hvol0' : jostDetSol eps zeta 0 = 1 - ∫ t in Ici (0 : ℝ),
        (1 - exp (-2 * s * (t - 0))) / (2 * s) * localizedWell eps t * Z t := by
      simpa [s, Z] using hvol0
    have hi1 : IntegrableOn (fun t ↦ localizedWell eps t * (Z t - 1)) (Ici 0) := by
      refine (hq_int.const_mul (Ipos / s)).mono'
        (((cont_well eps).mul (hZ_cont.sub continuous_const)).aestronglyMeasurable.mono_measure
          Measure.restrict_le_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : 0 ≤ t)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (localizedWell_pos eps t)]
      exact (mul_le_mul_of_nonneg_left (hZ_sub1 t ht) (localizedWell_nonneg eps t)).trans_eq
        (by ring)
    have hfn : (fun t ↦ (1 - exp (-2 * s * (t - 0))) / (2 * s) * localizedWell eps t * Z t) =
        fun t ↦ (2 * s)⁻¹ * (localizedWell eps t + localizedWell eps t * (Z t - 1) -
          exp (-2 * s * t) * localizedWell eps t * Z t) := by ext t; simp only [sub_zero]; ring
    have hsub := integral_sub (hq_int.add hi1) hi_e
    have hadd := integral_add hq_int hi1
    dsimp only [Pi.add_apply, Pi.sub_apply] at hsub hadd
    have hsplit : ∫ t in Ici (0 : ℝ), (1 - exp (-2 * s * (t - 0))) / (2 * s) *
        localizedWell eps t * Z t =
        (2 * s)⁻¹ * (Ipos + (∫ t in Ici (0 : ℝ), localizedWell eps t * (Z t - 1)) - E_int) := by
      rw [hfn, integral_const_mul, hsub, hadd]
    have hδ1_eq : δ₁ = -(2 * s)⁻¹ * (∫ t in Ici (0 : ℝ), localizedWell eps t * (Z t - 1)) +
        (2 * s)⁻¹ * E_int := by dsimp [δ₁]; rw [hvol0', hsplit]; ring
    have ht1 : |∫ t in Ici (0 : ℝ), localizedWell eps t * (Z t - 1)| ≤ Ipos ^ 2 / s := by
      have hmono : ∫ t in Ici (0 : ℝ), |localizedWell eps t * (Z t - 1)| ≤ (Ipos / s) * Ipos := by
        rw [← integral_const_mul]
        refine integral_mono_ae hi1.abs (hq_int.const_mul (Ipos / s)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : 0 ≤ t)
        rw [abs_mul, abs_of_pos (localizedWell_pos eps t), mul_comm]
        exact mul_le_mul_of_nonneg_right (hZ_sub1 t ht) (localizedWell_nonneg eps t)
      exact abs_integral_le_integral_abs.trans (hmono.trans_eq (by ring))
    rw [hδ1_eq]
    have htri := abs_add_le (-(2 * s)⁻¹ * ∫ t in Ici (0 : ℝ), localizedWell eps t * (Z t - 1))
      ((2 * s)⁻¹ * E_int)
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < (2 * s)⁻¹)] at htri
    have h1 := mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ (2 * s)⁻¹)
    have h2 := mul_le_mul_of_nonneg_left hE_bd (by positivity : 0 ≤ (2 * s)⁻¹)
    have hA1_eq : (2 * s)⁻¹ * (Ipos ^ 2 / s) + (2 * s)⁻¹ * (M / s) = A1 / s ^ 2 := by
      dsimp [A1]; field_simp [hs_pos.ne']
    linarith
  have hδ2_bd :
      |-deriv (jostDetSol eps zeta) 0 / s - (1 - Ipos / (2 * s))| ≤ (A1 + M) / s ^ 2 := by
    have hder := deriv_jostDetSol_add_mul_eq heps zeta le_rfl
    simp only [mul_zero, Real.exp_zero, sub_zero, one_mul] at hder
    have hder' : deriv (jostDetSol eps zeta) 0 + s * jostDetSol eps zeta 0 = E_int := by
      simpa [s, Z, E_int] using hder
    have hd_sol : -deriv (jostDetSol eps zeta) 0 / s - (1 - Ipos / (2 * s)) = δ₁ - E_int / s := by
      have h0 : -deriv (jostDetSol eps zeta) 0 / s = jostDetSol eps zeta 0 - E_int / s := by
        field_simp [hs_pos.ne']; linarith [hder']
      dsimp [δ₁]; rw [h0]; ring
    rw [hd_sol]
    have hEd : |E_int / s| ≤ M / s ^ 2 := by
      rw [abs_div, abs_of_pos hs_pos]
      exact (div_le_div_of_nonneg_right hE_bd hs_pos.le).trans_eq (by ring)
    have hA2_eq : A1 / s ^ 2 + M / s ^ 2 = (A1 + M) / s ^ 2 := by ring
    exact (abs_sub _ _).trans (by linarith [hA2_eq])
  exact ⟨hδ1_bd, hδ2_bd⟩

/-- Large-`ζ` Born cancellation `|log D_ε(ζ) + I_ε / (2 √(1 + ζ²))| ≤ C / ζ²` (`eps ≠ 0`). -/
theorem exists_bound_oneLoopDetIntegrand_atTop {eps : ℝ} (heps : eps ≠ 0) :
    ∃ C > (0 : ℝ), ∃ ζ₀ ≥ (1 : ℝ),
      ∀ zeta ≥ ζ₀, |oneLoopDetIntegrand eps zeta| ≤ C / zeta ^ 2 := by
  set Ipos : ℝ := ∫ t in Ici (0 : ℝ), localizedWell eps t
  set M : ℝ := 6 * (3 + eps ^ 2) / eps ^ 2
  have hI_eq : wellBornIntegral eps = 2 * Ipos := wellBornIntegral_eq_two_mul_Ici heps
  have hI_pos : 0 < Ipos := by linarith [wellBornIntegral_pos heps]
  set A1 : ℝ := (Ipos ^ 2 + M) / 2; set A2 : ℝ := A1 + M
  set CD : ℝ := Ipos ^ 2 / 4 + (A1 + A2) * (Ipos / 2 + 1) + A1 * A2
  set C1 : ℝ := Ipos + CD; set C : ℝ := C1 ^ 2 + CD
  have hA1_pos : 0 < A1 := by dsimp [A1]; positivity
  have hA2_pos : 0 < A2 := by dsimp [A2]; positivity
  have hCD_pos : 0 < CD := by dsimp [CD]; positivity
  have hC_pos : 0 < C := by dsimp [C]; positivity
  set ζ₀ : ℝ := max 1 (max Ipos (max (2 * C1) (2 * CD)))
  refine ⟨C, hC_pos, ζ₀, le_max_left _ _, fun zeta hzeta ↦ ?_⟩
  have hζ1 : 1 ≤ zeta := (le_max_left _ _).trans hzeta
  have hζI : Ipos ≤ zeta := ((le_max_left _ _).trans (le_max_right _ _)).trans hzeta
  have hζC1 : 2 * C1 ≤ zeta :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hzeta
  set s := euclidFreq zeta; have hs_ge1 : 1 ≤ s := one_le_euclidFreq zeta
  have hs_ge_ζ : zeta ≤ s := by
    dsimp only [s]; rw [euclidFreq_apply]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hs_pos : 0 < s := by linarith
  obtain ⟨hδ1_bd, hδ2_bd⟩ := jostDetSol_largeFreq_asymptotics heps (hζI.trans hs_ge_ζ)
  let δ₁ := jostDetSol eps zeta 0 - (1 - Ipos / (2 * s))
  let δ₂ := -deriv (jostDetSol eps zeta) 0 / s - (1 - Ipos / (2 * s))
  have hD_eq : halfLineDet eps zeta = (1 - Ipos / (2 * s) + δ₁) * (1 - Ipos / (2 * s) + δ₂) := by
    have hs_ne : euclidFreq zeta ≠ 0 := (euclidFreq_pos zeta).ne'
    rw [halfLineDet_apply]; dsimp [δ₁, δ₂, s]; field_simp [hs_ne]; ring
  set y : ℝ := Ipos / s
  have hy_eq : wellBornIntegral eps / (2 * s) = y := by rw [hI_eq]; dsimp [y]; ring
  set r : ℝ := Ipos ^ 2 / 4 / s ^ 2 + (δ₁ + δ₂) * (1 - Ipos / (2 * s)) + δ₁ * δ₂
  have hD_sub : halfLineDet eps zeta - 1 = -y + r := by
    rw [hD_eq]; dsimp [y, r]; field_simp [hs_pos.ne']; ring
  have h1I_bd : |1 - Ipos / (2 * s)| ≤ Ipos / 2 + 1 := by
    have h1 : Ipos / (2 * s) ≤ Ipos / 2 :=
      div_le_div_of_nonneg_left hI_pos.le (by norm_num) (by linarith)
    exact abs_le.mpr ⟨by linarith [show (0 : ℝ) ≤ Ipos / (2 * s) by positivity],
      by linarith [show (0 : ℝ) ≤ Ipos / (2 * s) by positivity]⟩
  have hr_bd : |r| ≤ CD / s ^ 2 := by
    dsimp only [r]
    have ht1 : |Ipos ^ 2 / 4 / s ^ 2| ≤ (Ipos ^ 2 / 4) / s ^ 2 :=
      (abs_of_nonneg (by positivity)).le
    have ht2 : |(δ₁ + δ₂) * (1 - Ipos / (2 * s))| ≤ ((A1 + A2) * (Ipos / 2 + 1)) / s ^ 2 := by
      rw [abs_mul]; have hA12_eq : A1 / s ^ 2 + A2 / s ^ 2 = (A1 + A2) / s ^ 2 := by ring
      exact (mul_le_mul ((abs_add_le _ _).trans (by linarith [hA12_eq])) h1I_bd (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have ht3 : |δ₁ * δ₂| ≤ (A1 * A2) / s ^ 2 := by
      rw [abs_mul]; have hs2 : 1 ≤ s ^ 2 := by nlinarith [hs_ge1]
      have hpow : (s ^ 2 * s ^ 2)⁻¹ ≤ (s ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hs_pos) (by nlinarith [hs2])
      calc |δ₁| * |δ₂| ≤ (A1 / s ^ 2) * (A2 / s ^ 2) :=
            mul_le_mul hδ1_bd hδ2_bd (abs_nonneg _) (by positivity)
        _ = (A1 * A2) * (s ^ 2 * s ^ 2)⁻¹ := by ring
        _ ≤ (A1 * A2) * (s ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (A1 * A2) / s ^ 2 := by ring
    exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2))
      ht3).trans_eq (by dsimp [CD]; ring))
  set d := halfLineDet eps zeta - 1
  have hr_bd_s : |r| ≤ CD / s := hr_bd.trans (div_le_div_of_nonneg_left hCD_pos.le hs_pos
    (by nlinarith [hs_ge1]))
  have hd_bd_s : |d| ≤ C1 / s := by
    rw [show d = -y + r from hD_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, show |y| = Ipos / s by dsimp [y]; exact abs_of_nonneg (by positivity)]
    have hC1_eq : Ipos / s + CD / s = (Ipos + CD) / s := by ring
    dsimp [C1]; linarith [hC1_eq]
  have hd_half : |d| ≤ 1 / 2 := hd_bd_s.trans ((div_le_iff₀ hs_pos).mpr (by linarith))
  have hlog_err := abs_log_one_add_sub_le hd_half
  rw [show 1 + d = halfLineDet eps zeta by dsimp [d]; ring] at hlog_err
  have hd2_bd : d ^ 2 ≤ C1 ^ 2 / s ^ 2 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hd_bd_s 2).trans_eq (by ring)
  have hint_eq : oneLoopDetIntegrand eps zeta = (log (halfLineDet eps zeta) - d) + r := by
    rw [oneLoopDetIntegrand_apply, hy_eq, hD_sub]; ring
  rw [hint_eq]
  have hC_eq : C1 ^ 2 / s ^ 2 + CD / s ^ 2 = (C1 ^ 2 + CD) / s ^ 2 := by ring
  have hfin : |(log (halfLineDet eps zeta) - d) + r| ≤ C / s ^ 2 :=
    (abs_add_le _ _).trans (by dsimp [C]; linarith [hC_eq])
  exact hfin.trans (div_le_div_of_nonneg_left hC_pos.le (sq_pos_of_pos (by linarith : 0 < zeta))
    (pow_le_pow_left₀ (by linarith) hs_ge_ζ 2))

private lemma deriv_jostDetSol_at_cut_bd {eps : ℝ} (heps : eps ≠ 0) {X₀ : ℝ} (hX₀ : 0 ≤ X₀)
    (htail : ∫ t in Ici X₀, localizedWell eps t ≤ 1) :
    ∀ zeta : ℝ, |jostDetSol eps zeta X₀| ≤ 2 ∧
      |deriv (jostDetSol eps zeta) X₀| ≤ 2 * euclidFreq zeta + 2 := fun zeta ↦ by
  set s := euclidFreq zeta
  have hs1 : 1 ≤ s := one_le_euclidFreq zeta
  have hs0 : 0 < s := by linarith
  have hZ_le2 := exp_mul_jostDetSol_abs_le_two heps hX₀ (htail.trans hs1)
  have hexp_le1 : exp (-s * X₀) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hJX₀ : |jostDetSol eps zeta X₀| ≤ 2 := by
    rw [show jostDetSol eps zeta X₀ = exp (-s * X₀) * (exp (s * X₀) * jostDetSol eps zeta X₀)
        by rw [← mul_assoc, ← Real.exp_add]; simp, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul hexp_le1 (hZ_le2 X₀ le_rfl) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hJ'X₀ : |deriv (jostDetSol eps zeta) X₀| ≤ 2 * s + 2 := by
    have hder := deriv_jostDetSol_add_mul_eq heps zeta hX₀
    have hi := integrableOn_exp_mul_localizedWell_Z heps zeta hX₀
    have hmono : ∫ t in Ici X₀, |exp (-2 * s * (t - X₀)) * localizedWell eps t *
        (exp (s * t) * jostDetSol eps zeta t)| ≤ 2 * ∫ t in Ici X₀, localizedWell eps t := by
      rw [← integral_const_mul]
      refine integral_mono_ae hi.abs
        (((integrableOn_localizedWell heps).mono_set (Ici_subset_Ici.mpr hX₀)).const_mul 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : X₀ ≤ t)
      have hk : exp (-2 * s * (t - X₀)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (localizedWell_pos eps t)]
      exact (mul_le_mul (mul_le_mul hk le_rfl (localizedWell_nonneg eps t) zero_le_one)
        (hZ_le2 t ht) (abs_nonneg _)
        (mul_nonneg zero_le_one (localizedWell_nonneg eps t))).trans_eq (by ring)
    have hI_bd : |∫ t in Ici X₀, exp (-2 * s * (t - X₀)) * localizedWell eps t *
        (exp (s * t) * jostDetSol eps zeta t)| ≤ 2 :=
      abs_integral_le_integral_abs.trans (hmono.trans (by linarith [htail]))
    have hadd_bd : |deriv (jostDetSol eps zeta) X₀ + s * jostDetSol eps zeta X₀| ≤ 2 := by
      rw [hder, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul hexp_le1 hI_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have htri := abs_add_le (deriv (jostDetSol eps zeta) X₀ + s * jostDetSol eps zeta X₀)
      (-(s * jostDetSol eps zeta X₀))
    rw [add_neg_cancel_right] at htri
    have hsJ : |-(s * jostDetSol eps zeta X₀)| ≤ 2 * s := by
      rw [abs_neg, abs_mul, abs_of_pos hs0]; nlinarith
    linarith
  exact ⟨hJX₀, hJ'X₀⟩

private lemma exists_uniform_jostDetSol_bound_near_zero {eps : ℝ} (heps : eps ≠ 0) :
    ∃ B > (0 : ℝ), ∀ zeta ∈ Icc (-1 : ℝ) 1, ∀ X ≥ (0 : ℝ), |jostDetSol eps zeta X| ≤ B := by
  have hq_int := integrableOn_localizedWell heps
  obtain ⟨N, hN⟩ := (((tendsto_order.mp
    (tendsto_integral_Ici_zero (f := localizedWell eps) tendsto_natCast_atTop_atTop)).2
    1 zero_lt_one)).exists
  set X₀ : ℝ := (N : ℝ); have hX₀ : 0 ≤ X₀ := Nat.cast_nonneg N
  have htail : ∫ t in Ici X₀, localizedWell eps t ≤ 1 := hN.le
  set M : ℝ := 6 * (3 + eps ^ 2) / eps ^ 2; set K : ℝ := M + 5
  have hM_pos : 0 < M := by dsimp [M]; positivity
  set B : ℝ := max 2 (sqrt (40 * exp (K * X₀)))
  refine ⟨B, lt_of_lt_of_le zero_lt_two (le_max_left _ _), fun zeta hzeta X hX ↦ ?_⟩
  have hbd := deriv_jostDetSol_at_cut_bd heps hX₀ htail zeta
  have hs_le2 : euclidFreq zeta ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [hzeta.1, hzeta.2]⟩
  by_cases hXX₀ : X₀ ≤ X
  · have htailX : ∫ t in Ici X, localizedWell eps t ≤ 1 :=
      (setIntegral_mono_set (hq_int.mono_set (Ici_subset_Ici.mpr hX₀))
        (ae_restrict_of_forall_mem measurableSet_Ici fun t _ ↦ localizedWell_nonneg eps t)
        (Eventually.of_forall (Ici_subset_Ici.mpr hXX₀))).trans htail
    exact (deriv_jostDetSol_at_cut_bd heps hX htailX zeta).1.trans (le_max_left _ _)
  · push Not at hXX₀
    let J := jostDetSol eps zeta
    obtain ⟨_, _, _, hJd⟩ := c2_props (contDiff_jostDetSol heps zeta)
    let φ : ℝ → ℝ := fun r ↦ J (X₀ - r) ^ 2 + deriv J (X₀ - r) ^ 2
    have hφ_d : ∀ r : ℝ, HasDerivAt φ (2 * (localizedWell eps (X₀ - r) -
        euclidFreq zeta ^ 2 - 1) * J (X₀ - r) * deriv J (X₀ - r)) r := fun r ↦ by
      have hr : HasDerivAt (fun t : ℝ ↦ X₀ - t) (-1) r := by
        simpa using (hasDerivAt_id' r).const_sub X₀
      refine ((((hJd (X₀ - r)).1.comp r hr).fun_pow 2).fun_add
        (((hJd (X₀ - r)).2.comp r hr).fun_pow 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Function.comp_apply]
      dsimp only [J]; rw [deriv_deriv_jostDetSol heps zeta (X₀ - r)]; ring
    let ψ : ℝ → ℝ := fun r ↦ exp (-K * r) * φ r
    have hK_pos : 0 < K := by dsimp [K]; linarith
    have hψ_anti : Antitone ψ := antitone_of_hasDerivAt_nonpos (f' := fun r ↦
        exp (-K * r) * (2 * (localizedWell eps (X₀ - r) - euclidFreq zeta ^ 2 - 1) *
          J (X₀ - r) * deriv J (X₀ - r) - K * φ r))
      (fun r ↦ by
        have he : HasDerivAt (fun t : ℝ ↦ exp (-K * t)) (-K * exp (-K * r)) r :=
          (((hasDerivAt_id' r).const_mul (-K)).exp).congr_deriv (by ring)
        convert he.mul (hφ_d r) using 1; ring)
      fun r ↦ by
        refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
        have hq_bd : |localizedWell eps (X₀ - r) - euclidFreq zeta ^ 2 - 1| ≤ K := by
          have hs2 : euclidFreq zeta ^ 2 ≤ 4 := by nlinarith [euclidFreq_pos zeta, hs_le2]
          have hq0 := localizedWell_nonneg eps (X₀ - r)
          have hqM := localizedWell_le_const heps (X₀ - r)
          exact abs_le.mpr ⟨by dsimp [K]; linarith,
            by dsimp [K]; linarith [sq_nonneg (euclidFreq zeta)]⟩
        have h2ab : 2 * |J (X₀ - r)| * |deriv J (X₀ - r)| ≤
            J (X₀ - r) ^ 2 + deriv J (X₀ - r) ^ 2 := by
          rw [← sq_abs (J (X₀ - r)), ← sq_abs (deriv J (X₀ - r))]
          linarith [sq_nonneg (|J (X₀ - r)| - |deriv J (X₀ - r)|)]
        have h1 : |2 * (localizedWell eps (X₀ - r) - euclidFreq zeta ^ 2 - 1) *
            J (X₀ - r) * deriv J (X₀ - r)| ≤ K * (J (X₀ - r) ^ 2 + deriv J (X₀ - r) ^ 2) := by
          rw [abs_mul, abs_mul, abs_mul, abs_two, show 2 * |localizedWell eps (X₀ - r) -
            euclidFreq zeta ^ 2 - 1| * |J (X₀ - r)| * |deriv J (X₀ - r)| =
            |localizedWell eps (X₀ - r) - euclidFreq zeta ^ 2 - 1| *
              (2 * |J (X₀ - r)| * |deriv J (X₀ - r)|) by ring]
          exact mul_le_mul hq_bd h2ab (by positivity) hK_pos.le
        have hle := (le_abs_self _).trans h1
        dsimp only [φ]; linarith
    have hφ0 : φ 0 ≤ 40 := by
      dsimp [φ]; rw [sub_zero]
      have h1 : J X₀ ^ 2 ≤ 4 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hbd.1 2).trans_eq (by norm_num)
      have h2_le : |deriv J X₀| ≤ 6 := hbd.2.trans (by linarith)
      have h2 : deriv J X₀ ^ 2 ≤ 36 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h2_le 2).trans_eq (by norm_num)
      linarith
    have h0 := hψ_anti (sub_nonneg.mpr hXX₀.le)
    dsimp only [ψ] at h0; rw [mul_zero, Real.exp_zero, one_mul] at h0
    have hφr : φ (X₀ - X) ≤ 40 * exp (K * X₀) := by
      calc φ (X₀ - X) = exp (K * (X₀ - X)) * (exp (-K * (X₀ - X)) * φ (X₀ - X)) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ exp (K * (X₀ - X)) * φ 0 := mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
        _ ≤ exp (K * X₀) * 40 := mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) hφ0
            (by dsimp [φ]; positivity) (Real.exp_pos _).le
        _ = 40 * exp (K * X₀) := by ring
    have hJX2 : J X ^ 2 ≤ 40 * exp (K * X₀) := by
      rw [show J X = J (X₀ - (X₀ - X)) by ring_nf]
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans hφr
    refine (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_).trans (le_max_right _ _)
    rw [sq_abs, Real.sq_sqrt (by positivity)]; exact hJX2

/-- Exact small-`ζ` limit `D_ε(ζ) / ζ² → J₁(0)² (C₀_dimless² / 2) > 0` as `ζ → 0⁺` (`eps ≠ 0`). -/
theorem tendsto_halfLineDet_div_sq_nhdsGT_zero {eps : ℝ} (heps : eps ≠ 0) :
    Tendsto (fun zeta ↦ halfLineDet eps zeta / zeta ^ 2) (𝓝[>] 0)
      (𝓝 ((|eps| ^ 3 / (4 * (1 + eps ^ 2) ^ ((3 : ℝ) / 2))) ^ 2 *
        (zeroModeNormSq (1 / 2) 1 eps / 2))) := by
  obtain ⟨B, _, hJ_bd⟩ := exists_uniform_jostDetSol_bound_near_zero heps
  let g₀ := dimlessZeroMode eps
  have hg₀_int := integrableOn_dimlessZeroMode_Ici heps
  have hint_lim : Tendsto (fun zeta ↦ ∫ X in Ici (0 : ℝ), jostDetSol eps zeta X * g₀ X)
      (𝓝 0) (𝓝 (∫ X in Ici (0 : ℝ), jostDetSol eps 0 X * g₀ X)) := by
    refine tendsto_integral_filter_of_dominated_convergence (l := 𝓝 (0 : ℝ))
      (fun X ↦ B * g₀ X) ?_ ?_ (hg₀_int.const_mul B) ?_
    · filter_upwards with zeta
      exact ((contDiff_jostDetSol heps zeta).continuous.mul
        (cont_dimlessZeroMode eps)).aestronglyMeasurable.mono_measure Measure.restrict_le_self
    · filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
        with zeta hzeta
      filter_upwards [ae_restrict_mem measurableSet_Ici] with X (hX : 0 ≤ X)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dimlessZeroMode_pos eps X)]
      exact mul_le_mul_of_nonneg_right (hJ_bd zeta hzeta X hX) (dimlessZeroMode_pos eps X).le
    · filter_upwards with X
      exact (continuousAt_jostDetSol heps 0 X).tendsto.mul tendsto_const_nhds
  have hfac_lim : Tendsto (fun zeta ↦ jostDetSol eps zeta 0 / euclidFreq zeta)
      (𝓝 0) (𝓝 (jostDetSol eps 0 0 / 1)) :=
    (continuousAt_jostDetSol heps 0 0).tendsto.div
      (by simpa [euclidFreq_zero] using continuous_euclidFreq.continuousAt (x := (0 : ℝ)).tendsto)
      one_ne_zero
  rw [div_one] at hfac_lim
  have hprod_lim := (hfac_lim.mul hint_lim).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hzm_eq : zeroMode (1 / 2 : ℝ) 1 eps = g₀ := by
    ext X
    rw [zeroMode_def, vacuumMass_def, show sqrt (2 * (1 / 2 : ℝ)) * 1 = 1 by norm_num, one_mul]
  have hnorm_eq : zeroModeNormSq (1 / 2) 1 eps = 2 * ∫ X in Ici (0 : ℝ), g₀ X ^ 2 := by
    rw [zeroModeNormSq_def, hzm_eq]
    refine (integrable_even_of_Ici (fun X ↦ by dsimp [g₀]; rw [dimlessZeroMode_neg]) ?_).2
    have hzm_sq :=
      integrable_zeroMode_sq (lam := 1 / 2) (v := 1) (by norm_num) (by norm_num) heps
    rw [hzm_eq] at hzm_sq
    exact hzm_sq.integrableOn
  set c := |eps| ^ 3 / (4 * (1 + eps ^ 2) ^ ((3 : ℝ) / 2))
  have hJ00 : jostDetSol eps 0 0 = c := by
    rw [jostDetSol_zero_freq_eq heps, dimlessZeroMode_zero, mul_one]
  have hint0 :
      ∫ X in Ici (0 : ℝ), jostDetSol eps 0 X * g₀ X = c * ∫ X in Ici (0 : ℝ), g₀ X ^ 2 := by
    have hfn : (fun X ↦ jostDetSol eps 0 X * g₀ X) = fun X ↦ c * (g₀ X ^ 2) := by
      ext X; rw [jostDetSol_zero_freq_eq heps]; dsimp [c, g₀]; ring
    rw [hfn, integral_const_mul]
  rw [hJ00, hint0, show c * (c * ∫ X in Ici (0 : ℝ), g₀ X ^ 2) =
    c ^ 2 * (zeroModeNormSq (1 / 2) 1 eps / 2) by rw [hnorm_eq]; ring] at hprod_lim
  refine hprod_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with zeta (hzeta : 0 < zeta)
  rw [halfLineDet_apply, neg_deriv_jostDetSol_zero_eq heps]
  dsimp only [g₀]
  field_simp [pow_ne_zero 2 hzeta.ne']

/-- Two-sided logarithmic bounds `C₁ + 2 log ζ ≤ log D_ε(ζ) ≤ C₂ + 2 log ζ` on `(0, 1)`
(`eps ≠ 0`). -/
theorem exists_bounds_log_halfLineDet_near_zero {eps : ℝ} (heps : eps ≠ 0) :
    ∃ C₁ C₂ : ℝ, ∀ zeta ∈ Ioo (0 : ℝ) 1,
      C₁ + 2 * log zeta ≤ log (halfLineDet eps zeta) ∧
        log (halfLineDet eps zeta) ≤ C₂ + 2 * log zeta := by
  set c₀ := (|eps| ^ 3 / (4 * (1 + eps ^ 2) ^ ((3 : ℝ) / 2))) ^ 2 *
    (zeroModeNormSq (1 / 2) 1 eps / 2)
  have hc₀_pos : 0 < c₀ := by
    have ha : 0 < |eps| := abs_pos.mpr heps
    have h2 := zeroModeNormSq_pos (lam := 1 / 2) (v := 1) (by norm_num) (by norm_num) heps
    dsimp [c₀]; positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀_mem⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_halfLineDet_div_sq_nhdsGT_zero heps) (c₀ / 2) (by linarith)
  set δ := min (1 / 2 : ℝ) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  let q : ℝ → ℝ := fun zeta ↦ halfLineDet eps zeta / zeta ^ 2
  have hq_cont : ContinuousOn q (Icc δ 1) := (continuousOn_halfLineDet heps (Icc δ 1)).div
    (continuousOn_id.pow 2) fun z hz ↦ pow_ne_zero 2 (lt_of_lt_of_le hδ_pos hz.1).ne'
  have hδ_mem : δ ∈ Icc δ 1 := left_mem_Icc.mpr ((min_le_left _ _).trans (by norm_num))
  obtain ⟨zmin, hzmin, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨δ, hδ_mem⟩ hq_cont
  obtain ⟨zmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨δ, hδ_mem⟩ hq_cont
  have hq_min_pos : 0 < q zmin :=
    div_pos (halfLineDet_pos heps (lt_of_lt_of_le hδ_pos hzmin.1).ne')
      (sq_pos_of_pos (lt_of_lt_of_le hδ_pos hzmin.1))
  set m₁ := min (c₀ / 2) (q zmin)
  set M₁ := max (2 * c₀) (q zmax)
  have hm₁_pos : 0 < m₁ := lt_min (by linarith) hq_min_pos
  refine ⟨log m₁, log M₁, fun zeta hzeta ↦ ?_⟩
  have hq_pos : 0 < q zeta := div_pos (halfLineDet_pos heps hzeta.1.ne') (sq_pos_of_pos hzeta.1)
  have hq_bounds : m₁ ≤ q zeta ∧ q zeta ≤ M₁ := by
    by_cases hzd : zeta < δ
    · have hdist := hδ₀_mem hzeta.1 (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hzeta.1]
        exact hzd.trans_le ((min_le_right _ _).trans (by linarith)))
      change |q zeta - c₀| < c₀ / 2 at hdist; rw [abs_lt] at hdist
      exact ⟨(min_le_left _ _).trans (by linarith [hdist.1]),
        (by linarith [hdist.2] : q zeta ≤ 2 * c₀).trans (le_max_left _ _)⟩
    · push Not at hzd
      exact ⟨(min_le_right _ _).trans (hmin ⟨hzd, hzeta.2.le⟩),
        (hmax ⟨hzd, hzeta.2.le⟩).trans (le_max_right _ _)⟩
  have hlog_eq : log (halfLineDet eps zeta) = log (q zeta) + 2 * log zeta := by
    rw [show halfLineDet eps zeta = q zeta * zeta ^ 2 by dsimp [q]; field_simp [hzeta.1.ne'],
      Real.log_mul hq_pos.ne' (pow_ne_zero 2 hzeta.1.ne'), Real.log_pow, Nat.cast_ofNat]
  rw [hlog_eq]
  exact ⟨add_le_add_left (Real.log_le_log hm₁_pos hq_bounds.1) _,
    add_le_add_left (Real.log_le_log hq_pos hq_bounds.2) _⟩

/-- Global convergence / integrability of the Born-subtracted determinant integrand
`oneLoopDetIntegrand eps` on `(0, ∞)` (`eps ≠ 0`). -/
theorem integrableOn_oneLoopDetIntegrand {eps : ℝ} (heps : eps ≠ 0) :
    IntegrableOn (oneLoopDetIntegrand eps) (Ioi (0 : ℝ)) := by
  have hcont_oi : ContinuousOn (oneLoopDetIntegrand eps) (Ioi 0) :=
    (Real.continuousOn_log.comp (continuousOn_halfLineDet heps (Ioi 0))
      fun z (hz : 0 < z) ↦ (halfLineDet_pos heps hz.ne').ne').add
      (continuousOn_const.div (continuous_const.mul continuous_euclidFreq).continuousOn
        fun z _ ↦ mul_ne_zero two_ne_zero (euclidFreq_pos z).ne')
  obtain ⟨C₁, C₂, hnear⟩ := exists_bounds_log_halfLineDet_near_zero heps
  have hlog_oo : IntegrableOn log (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      intervalIntegral.intervalIntegrable_log'
  have h_oo : IntegrableOn (oneLoopDetIntegrand eps) (Ioo 0 1) := by
    set K := max |C₁| |C₂| + wellBornIntegral eps / 2
    have hdom : IntegrableOn (fun z : ℝ ↦ K + 2 * |log z|) (Ioo 0 1) :=
      (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self).add
        (hlog_oo.abs.const_mul 2)
    refine hdom.mono'
      ((hcont_oi.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    obtain ⟨hlo, hhi⟩ := hnear z hz
    have hb0 : 0 ≤ wellBornIntegral eps / (2 * euclidFreq z) :=
      div_nonneg (wellBornIntegral_pos heps).le (mul_pos two_pos (euclidFreq_pos z)).le
    have hb1 : wellBornIntegral eps / (2 * euclidFreq z) ≤ wellBornIntegral eps / 2 :=
      div_le_div_of_nonneg_left (wellBornIntegral_pos heps).le (by norm_num)
        (by linarith [one_le_euclidFreq z])
    have hC1 : -max |C₁| |C₂| ≤ C₁ := by linarith [neg_abs_le C₁, le_max_left |C₁| |C₂|]
    have hC2 : C₂ ≤ max |C₁| |C₂| := (le_abs_self C₂).trans (le_max_right |C₁| |C₂|)
    have hlog_neg : log z ≤ 0 := Real.log_nonpos hz.1.le hz.2.le
    rw [Real.norm_eq_abs, oneLoopDetIntegrand_apply, abs_of_nonpos hlog_neg]
    exact abs_le.mpr ⟨by dsimp [K]; linarith, by dsimp [K]; linarith⟩
  obtain ⟨C, _, ζ₀, hζ₀, htail⟩ := exists_bound_oneLoopDetIntegrand_atTop heps
  have h_icc : IntegrableOn (oneLoopDetIntegrand eps) (Icc 1 ζ₀) :=
    (hcont_oi.mono (t := Icc 1 ζ₀) fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1).integrableOn_Icc
  have h_tail : IntegrableOn (oneLoopDetIntegrand eps) (Ioi ζ₀) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
        (by linarith)).const_mul C).mono'
      ((hcont_oi.mono (Ioi_subset_Ioi (by linarith))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : ζ₀ < z)
    rw [Real.norm_eq_abs]
    refine (htail z hz.le).trans_eq ?_
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
      Real.rpow_natCast, div_eq_mul_inv]
  rw [show Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 from (Ioo_union_Ici_eq_Ioi zero_lt_one).symm]
  exact h_oo.union (by rw [show Ici (1 : ℝ) = Icc 1 ζ₀ ∪ Ioi ζ₀ from
    (Icc_union_Ioi_eq_Ici hζ₀).symm]; exact h_icc.union h_tail)

/-! ### 4. Alonso–Izquierdo–Mateos-Guilarte (2011) Heat-Kernel Conversion -/

/-- Alonso–Izquierdo–Mateos-Guilarte vacuum fluctuation mass `v_a = 2 √(1 + a²)`. -/
noncomputable def alonsoVacMass (a : ℝ) : ℝ := 2 * sqrt (1 + a ^ 2)

/-- Function-level unfolding of `alonsoVacMass`. -/
theorem alonsoVacMass_def (a : ℝ) : alonsoVacMass a = 2 * sqrt (1 + a ^ 2) := by rfl

/-- Pointwise evaluation of `alonsoVacMass`. -/
@[simp] theorem alonsoVacMass_apply (a : ℝ) : alonsoVacMass a = 2 * sqrt (1 + a ^ 2) := by rfl

/-- Alonso–Izquierdo–Mateos-Guilarte model potential `U_a(y) = (1/2) (y² + a²) (1 - y²)²`. -/
noncomputable def alonsoPotential (a y : ℝ) : ℝ := 1 / 2 * (y ^ 2 + a ^ 2) * (1 - y ^ 2) ^ 2

/-- Function-level unfolding of `alonsoPotential`. -/
theorem alonsoPotential_def (a y : ℝ) :
    alonsoPotential a y = 1 / 2 * (y ^ 2 + a ^ 2) * (1 - y ^ 2) ^ 2 := by rfl

/-- Pointwise evaluation of `alonsoPotential`. -/
theorem alonsoPotential_apply (a y : ℝ) :
    alonsoPotential a y = 1 / 2 * (y ^ 2 + a ^ 2) * (1 - y ^ 2) ^ 2 := by rfl

/-- Heat-kernel unit conversion `F_HK(ε, ΔE) = ΔE / (2 √(1 + ε²))` (`eq:HK-conversion`). -/
noncomputable def alonsoConvertedHK (eps dE : ℝ) : ℝ := 1 / (2 * sqrt (1 + eps ^ 2)) * dE

/-- Function-level unfolding of `alonsoConvertedHK`. -/
theorem alonsoConvertedHK_def (eps dE : ℝ) :
    alonsoConvertedHK eps dE = 1 / (2 * sqrt (1 + eps ^ 2)) * dE := by rfl

/-- Pointwise evaluation of `alonsoConvertedHK`. -/
theorem alonsoConvertedHK_apply (eps dE : ℝ) :
    alonsoConvertedHK eps dE = 1 / (2 * sqrt (1 + eps ^ 2)) * dE := by rfl

/-- Matching of the vacuum mass parameter `vacuumMass (2 * (1 + eps ^ 2)) 1 = alonsoVacMass eps`.
-/
theorem vacuumMass_eq_alonsoVacMass (eps : ℝ) :
    vacuumMass (2 * (1 + eps ^ 2)) 1 = alonsoVacMass eps := by
  rw [vacuumMass_def, alonsoVacMass_apply, mul_one,
    show 2 * (2 * (1 + eps ^ 2)) = 2 ^ 2 * (1 + eps ^ 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- Exact identification `U_ε(y) = potential (2 * (1 + eps ^ 2)) 1 eps y` (`eq:HK-conversion`). -/
theorem alonsoPotential_eq_potential (eps y : ℝ) :
    alonsoPotential eps y = potential (2 * (1 + eps ^ 2)) 1 eps y := by
  rw [alonsoPotential_apply, potential_def]
  have h1 : (1 + eps ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [h1]; ring

/-- Equivalent ratio expression `alonsoConvertedHK eps dE = dE / alonsoVacMass eps`. -/
theorem alonsoConvertedHK_eq_div (eps dE : ℝ) :
    alonsoConvertedHK eps dE = dE / alonsoVacMass eps := by
  rw [alonsoConvertedHK_apply, alonsoVacMass_apply]; ring

/-- Unit-threshold rescaling of `fluctOp (2 * (1 + eps ^ 2)) 1 eps` along `X = v_ε x`. -/
theorem fluctOp_alonso_comp (eps : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    fluctOp (2 * (1 + eps ^ 2)) 1 eps (fun t ↦ ψ (alonsoVacMass eps * t)) x =
      alonsoVacMass eps ^ 2 * dimlessFluctOp eps ψ (alonsoVacMass eps * x) := by
  rw [← vacuumMass_eq_alonsoVacMass]
  exact fluctOp_comp_vacuumMass (by positivity) one_ne_zero eps ψ x

end Papers.arxiv_2609_27178
