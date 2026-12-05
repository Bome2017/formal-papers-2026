module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Romana Crucinio, Sahani
   Pathiraja, "Preservation of Log-Concavity and Convergence of Wasserstein-Fisher-Rao Gradient
   Flows", arXiv:2609.18118 (v1), https://arxiv.org/abs/2609.18118v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18118.Defs
public import Papers.arxiv_2609_18118.RelativeFisherLSI

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Kullback--Leibler and Jeffreys' Divergences for Strongly Log-Concave Measures

This module establishes exact integral formulas for the Kullback--Leibler divergence
$\mathrm{KL}(\mu_U \| \mu_V)$ and Jeffreys' symmetrised divergence $J(\mu_U, \mu_V)$, together
with polynomial moment integrability, gradient/Laplacian growth bounds, and the static Fisher,
log-square, and integration-by-parts integrability bounds for $C^2$ strongly log-concave
smooth potentials (`StrongLogConcaveSmoothPotential`).

## Main declarations

- `Papers.arxiv_2609_18118.toReal_klDiv_logConcaveMeasure`: exact integral representation of
  $\mathrm{KL}(\mu_U \| \mu_V)$ for strongly log-concave probability measures.
- `Papers.arxiv_2609_18118.integrable_log_density_div_mul_logConcaveDensity`: integrability of
  $\log(\rho_U / \rho_V)\rho_U$ for $C^2$, strongly convex, smooth potentials $U, V$.
- `Papers.arxiv_2609_18118.klDiv_logConcaveMeasure_ne_top`,
  `Papers.arxiv_2609_18118.jeffreysDiv_logConcaveMeasure_ne_top`: finiteness of
  $\mathrm{KL}(\mu_U \| \mu_V)$ and $J(\mu_U, \mu_V)$ under quadratic potential upper bounds.
- `Papers.arxiv_2609_18118.jeffreysDiv_logConcaveMeasure`: exact integral representation of
  Jeffreys' divergence $J(\mu_U, \mu_V) = \int (\rho_U - \rho_V)\log(\rho_U / \rho_V)\,dx$.
- `Papers.arxiv_2609_18118.wassersteinFlowOp_logConcaveDensity`: explicit expansion of
  $f_{\mathrm{W}}(\rho_U)$ via gradient and Laplacian operators.
- Static integrability methods for `StrongLogConcaveSmoothPotential` (`hU`, `hV`):
  - `StrongLogConcaveSmoothPotential.integrable_norm_grad_log_density_div_sq`
  - `StrongLogConcaveSmoothPotential.integrable_log_density_div_sq_mul_density`
  - `StrongLogConcaveSmoothPotential.integrable_psi_mul_wassersteinFlowOp`
  - `StrongLogConcaveSmoothPotential.integrable_psi_mul_norm_wassersteinFlux`

## Source correspondence

- `arxiv_LogConcave.tex` (`arXiv:2609.18118v1`):
  - Section 1 (`Notation`, line 156): KL divergence for Lebesgue densities.
  - Section 4 (`\label{sec:convlogconc}`, lines 494–497 and 523–552): Jeffreys' divergence
    and static integrability along strongly log-concave smooth densities.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ContDiff ENNReal Gradient NNReal InnerProductSpace Laplacian

namespace Papers.arxiv_2609_18118

section LogConcaveDivergences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma logConcaveMeasure_eq_tilted (V : E → ℝ) :
    logConcaveMeasure V = (volume : Measure E).tilted (fun x ↦ -V x) := by
  rw [logConcaveMeasure_def, Measure.tilted]
  congr 1 with x
  rw [logConcaveDensity_apply, logConcavePartition_def, div_eq_inv_mul]

private lemma llr_logConcaveMeasure_ae {U V : E → ℝ} {κ_U κ_V : ℝ}
    (hκ_U : 0 < κ_U) (hU : StrongConvexOn Set.univ κ_U U)
    (hκ_V : 0 < κ_V) (hV : StrongConvexOn Set.univ κ_V V) :
    llr (logConcaveMeasure U) (logConcaveMeasure V) =ᵐ[volume]
      fun x ↦ Real.log (logConcaveDensity U x / logConcaveDensity V x) := by
  have _ := hV.isProbabilityMeasure_logConcaveMeasure hκ_V
  have hvol_V : volume ≪ logConcaveMeasure V :=
    hV.volume_absolutelyContinuous_logConcaveMeasure hκ_V
  have h_left := toReal_rnDeriv_tilted_left (volume : Measure E) (f := fun x ↦ -U x)
    (ν := logConcaveMeasure V) hU.continuous_of_univ.neg.aemeasurable
  have h_right := toReal_rnDeriv_tilted_right (volume : Measure E) (volume : Measure E)
    (f := fun x ↦ -V x) (hV.integrable_exp_neg hκ_V)
  have h_self := Measure.rnDeriv_self (volume : Measure E)
  filter_upwards [hvol_V.ae_le h_left, h_right, h_self] with x hxl hxr hxs
  rw [llr_def]
  dsimp only
  rw [logConcaveMeasure_eq_tilted U, hxl, logConcaveMeasure_eq_tilted V, hxr, hxs]
  simp only [ENNReal.toReal_one, mul_one, neg_neg]
  congr 1
  rw [logConcaveDensity_apply, logConcaveDensity_apply, logConcavePartition_def,
    logConcavePartition_def]
  have hZU_pos : 0 < ∫ y : E, Real.exp (-U y) ∂volume := by
    simpa [logConcavePartition_def] using hU.logConcavePartition_pos hκ_U
  have hZV_pos : 0 < ∫ y : E, Real.exp (-V y) ∂volume := by
    simpa [logConcavePartition_def] using hV.logConcavePartition_pos hκ_V
  have hZU := hZU_pos.ne'
  have hZV := hZV_pos.ne'
  rw [Real.exp_neg, Real.exp_neg]
  field_simp [hZU, hZV]

/-- Exact integral representation of the Kullback--Leibler divergence
$\mathrm{KL}(\mu_U \| \mu_V) = \int \log(\rho_U(x) / \rho_V(x)) \rho_U(x)\,dx$
between two strongly log-concave probability measures on a finite-dimensional inner product
space. -/
theorem toReal_klDiv_logConcaveMeasure {U V : E → ℝ} {κ_U κ_V : ℝ}
    (hκ_U : 0 < κ_U) (hU : StrongConvexOn Set.univ κ_U U)
    (hκ_V : 0 < κ_V) (hV : StrongConvexOn Set.univ κ_V V) :
    (InformationTheory.klDiv (logConcaveMeasure U) (logConcaveMeasure V)).toReal =
      ∫ x : E, Real.log (logConcaveDensity U x / logConcaveDensity V x) *
        logConcaveDensity U x ∂volume := by
  have _ := hU.isProbabilityMeasure_logConcaveMeasure hκ_U
  have _ := hV.isProbabilityMeasure_logConcaveMeasure hκ_V
  have h_ac : logConcaveMeasure U ≪ logConcaveMeasure V :=
    (logConcaveMeasure_absolutelyContinuous_volume U).trans
      (hV.volume_absolutelyContinuous_logConcaveMeasure hκ_V)
  rw [InformationTheory.toReal_klDiv_of_measure_eq h_ac (by simp), logConcaveMeasure_def U,
    integral_withDensity_eq_integral_toReal_smul
      hU.continuous_logConcaveDensity.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [llr_logConcaveMeasure_ae hκ_U hU hκ_V hV] with x hx
  rw [← logConcaveMeasure_def U, ENNReal.toReal_ofReal (hU.logConcaveDensity_pos hκ_U x).le,
    smul_eq_mul, hx, mul_comm]

private lemma abs_log_density_div_le_of_quad {U V : E → ℝ} {κ_U κ_V : ℝ}
    (hκ_U : 0 < κ_U) (hU : StrongConvexOn Set.univ κ_U U)
    (hκ_V : 0 < κ_V) (hV : StrongConvexOn Set.univ κ_V V)
    (hU_quad : ∃ C : ℝ, ∀ x : E, U x ≤ C * (1 + ‖x‖ ^ 2))
    (hV_quad : ∃ C : ℝ, ∀ x : E, V x ≤ C * (1 + ‖x‖ ^ 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E,
      |Real.log (logConcaveDensity U x / logConcaveDensity V x)| ≤ C * (1 + ‖x‖ ^ 2) := by
  obtain ⟨CU, hCU⟩ := hU_quad
  obtain ⟨CV, hCV⟩ := hV_quad
  obtain ⟨xU, hxU, _⟩ := hU.existsUnique_isMinOn_univ hκ_U
  obtain ⟨xV, hxV, _⟩ := hV.existsUnique_isMinOn_univ hκ_V
  have hU_low (x : E) : U xU ≤ U x := by
    linarith [hU.le_of_isMinOn_univ hxU x, mul_nonneg (half_pos hκ_U).le (sq_nonneg ‖x - xU‖)]
  have hV_low (x : E) : V xV ≤ V x := by
    linarith [hV.le_of_isMinOn_univ hxV x, mul_nonneg (half_pos hκ_V).le (sq_nonneg ‖x - xV‖)]
  have hZU : 0 < logConcavePartition U := hU.logConcavePartition_pos hκ_U
  have hZV : 0 < logConcavePartition V := hV.logConcavePartition_pos hκ_V
  let K : ℝ := max CU 0 + max CV 0 + |U xU| + |V xV| +
    |Real.log (logConcavePartition V / logConcavePartition U)|
  refine ⟨K, by positivity, fun x ↦ ?_⟩
  have hlog : Real.log (logConcaveDensity U x / logConcaveDensity V x) =
      (V x - U x) + Real.log (logConcavePartition V / logConcavePartition U) := by
    rw [logConcaveDensity_apply, logConcaveDensity_apply]
    have hdiv : ((logConcavePartition U)⁻¹ * Real.exp (-U x)) /
        ((logConcavePartition V)⁻¹ * Real.exp (-V x)) =
        Real.exp (V x - U x) * (logConcavePartition V / logConcavePartition U) := by
      rw [Real.exp_sub, Real.exp_neg, Real.exp_neg]; field_simp [hZU.ne', hZV.ne']
    rw [hdiv, Real.log_mul (Real.exp_pos _).ne' (div_pos hZV hZU).ne', Real.log_exp]
  have h_abs (W : E → ℝ) (CW : ℝ) (xW : E) (hCW : ∀ x, W x ≤ CW * (1 + ‖x‖ ^ 2))
      (hW_low : ∀ x, W xW ≤ W x) (x : E) : |W x| ≤ (max CW 0 + |W xW|) * (1 + ‖x‖ ^ 2) := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (max CW 0 + |W xW|) * ‖x‖ ^ 2 := by positivity
      linarith [hW_low x, neg_abs_le (W xW), le_max_right CW 0]
    · have : 0 ≤ |W xW| * (1 + ‖x‖ ^ 2) := by positivity
      linarith [hCW x, mul_le_mul_of_nonneg_right (le_max_left CW 0)
        (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)]
  rw [hlog]
  have htri : |(V x - U x) + Real.log (logConcavePartition V / logConcavePartition U)| ≤
      |V x| + |U x| + |Real.log (logConcavePartition V / logConcavePartition U)| :=
    (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hUx_abs := h_abs U CU xU hCU hU_low x
  have hVx_abs := h_abs V CV xV hCV hV_low x
  dsimp only [K]
  nlinarith [sq_nonneg ‖x‖, abs_nonneg (Real.log (logConcavePartition V / logConcavePartition U))]

private lemma integrable_norm_sq_mul_logConcaveDensity {U : E → ℝ} {κ_U : ℝ}
    (hκ_U : 0 < κ_U) (hU : StrongConvexOn Set.univ κ_U U) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2 * logConcaveDensity U x) volume := by
  have _ := hU.isProbabilityMeasure_logConcaveMeasure hκ_U
  have hint_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (logConcaveMeasure U) :=
    (hU.memLp_id_two_logConcaveMeasure hκ_U).norm.integrable_sq
  rw [logConcaveMeasure_def, integrable_withDensity_iff
    hU.continuous_logConcaveDensity.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint_sq
  refine hint_sq.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hU.logConcaveDensity_pos hκ_U x).le, mul_comm]

private lemma integrable_log_density_div_mul_density {U V : E → ℝ} {κ_U κ_V : ℝ}
    (hκ_U : 0 < κ_U) (hU : StrongConvexOn Set.univ κ_U U)
    (hκ_V : 0 < κ_V) (hV : StrongConvexOn Set.univ κ_V V)
    (hU_quad : ∃ C : ℝ, ∀ x : E, U x ≤ C * (1 + ‖x‖ ^ 2))
    (hV_quad : ∃ C : ℝ, ∀ x : E, V x ≤ C * (1 + ‖x‖ ^ 2)) :
    Integrable (fun x : E ↦
      Real.log (logConcaveDensity U x / logConcaveDensity V x) * logConcaveDensity U x) volume := by
  obtain ⟨C, _, hbound⟩ := abs_log_density_div_le_of_quad hκ_U hU hκ_V hV hU_quad hV_quad
  have hdom : Integrable (fun x : E ↦
      C * logConcaveDensity U x + C * (‖x‖ ^ 2 * logConcaveDensity U x)) volume :=
    Integrable.add ((hU.integrable_logConcaveDensity hκ_U).const_mul C)
      ((integrable_norm_sq_mul_logConcaveDensity hκ_U hU).const_mul C)
  have hmeas : AEStronglyMeasurable (fun x : E ↦
      Real.log (logConcaveDensity U x / logConcaveDensity V x) * logConcaveDensity U x) volume :=
    ((hU.continuous_logConcaveDensity.div hV.continuous_logConcaveDensity
      fun x ↦ (hV.logConcaveDensity_pos hκ_V x).ne').log
      fun x ↦ (div_pos (hU.logConcaveDensity_pos hκ_U x)
        (hV.logConcaveDensity_pos hκ_V x)).ne').mul
      hU.continuous_logConcaveDensity |>.aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hU.logConcaveDensity_pos hκ_U x)]
  calc |Real.log (logConcaveDensity U x / logConcaveDensity V x)| * logConcaveDensity U x
      ≤ C * (1 + ‖x‖ ^ 2) * logConcaveDensity U x :=
        mul_le_mul_of_nonneg_right (hbound x) (hU.logConcaveDensity_pos hκ_U x).le
    _ = C * logConcaveDensity U x + C * (‖x‖ ^ 2 * logConcaveDensity U x) := by ring

private lemma integrable_llr_logConcaveMeasure {U V : E → ℝ} {κ_U κ_V : ℝ}
    (hκ_U : 0 < κ_U) (hU : StrongConvexOn Set.univ κ_U U)
    (hκ_V : 0 < κ_V) (hV : StrongConvexOn Set.univ κ_V V)
    (hU_quad : ∃ C : ℝ, ∀ x : E, U x ≤ C * (1 + ‖x‖ ^ 2))
    (hV_quad : ∃ C : ℝ, ∀ x : E, V x ≤ C * (1 + ‖x‖ ^ 2)) :
    Integrable (llr (logConcaveMeasure U) (logConcaveMeasure V)) (logConcaveMeasure U) := by
  rw [logConcaveMeasure_def U, integrable_withDensity_iff
    hU.continuous_logConcaveDensity.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (integrable_log_density_div_mul_density hκ_U hU hκ_V hV hU_quad hV_quad).congr ?_
  filter_upwards [llr_logConcaveMeasure_ae hκ_U hU hκ_V hV] with x hx
  rw [← logConcaveMeasure_def U, ENNReal.toReal_ofReal (hU.logConcaveDensity_pos hκ_U x).le, hx,
    mul_comm]

/-- Integrability of $\log(\rho_U / \rho_V) \rho_U$ against Lebesgue measure for $C^2$,
strongly convex, smooth potentials $U$ and $V$. -/
theorem integrable_log_density_div_mul_logConcaveDensity {U V : E → ℝ} {κ_U L_U κ_V L_V : ℝ}
    (hU : StrongLogConcaveSmoothPotential U κ_U L_U)
    (hV : StrongLogConcaveSmoothPotential V κ_V L_V) :
    Integrable (fun x : E ↦
      Real.log (logConcaveDensity U x / logConcaveDensity V x) * logConcaveDensity U x) volume :=
  integrable_log_density_div_mul_density hU.1 hU.2.2.2.1 hV.1 hV.2.2.2.1
    hU.exists_quad_upper_bound hV.exists_quad_upper_bound

/-- Finiteness of the Kullback--Leibler divergence $\mathrm{KL}(\mu_U \| \mu_V) \ne \infty$ for
strongly log-concave probability measures with quadratically upper-bounded potentials. -/
theorem klDiv_logConcaveMeasure_ne_top {U V : E → ℝ} {κ_U κ_V : ℝ}
    (hκ_U : 0 < κ_U) (hU : StrongConvexOn Set.univ κ_U U)
    (hκ_V : 0 < κ_V) (hV : StrongConvexOn Set.univ κ_V V)
    (hU_quad : ∃ C : ℝ, ∀ x : E, U x ≤ C * (1 + ‖x‖ ^ 2))
    (hV_quad : ∃ C : ℝ, ∀ x : E, V x ≤ C * (1 + ‖x‖ ^ 2)) :
    InformationTheory.klDiv (logConcaveMeasure U) (logConcaveMeasure V) ≠ ⊤ :=
  InformationTheory.klDiv_ne_top
    ((logConcaveMeasure_absolutelyContinuous_volume U).trans
      (hV.volume_absolutelyContinuous_logConcaveMeasure hκ_V))
    (integrable_llr_logConcaveMeasure hκ_U hU hκ_V hV hU_quad hV_quad)

/-- Finiteness of Jeffreys' symmetrised divergence $J(\mu_U, \mu_V) \ne \infty$ for strongly
log-concave probability measures with quadratically upper-bounded potentials. -/
theorem jeffreysDiv_logConcaveMeasure_ne_top {U V : E → ℝ} {κ_U κ_V : ℝ}
    (hκ_U : 0 < κ_U) (hU : StrongConvexOn Set.univ κ_U U)
    (hκ_V : 0 < κ_V) (hV : StrongConvexOn Set.univ κ_V V)
    (hU_quad : ∃ C : ℝ, ∀ x : E, U x ≤ C * (1 + ‖x‖ ^ 2))
    (hV_quad : ∃ C : ℝ, ∀ x : E, V x ≤ C * (1 + ‖x‖ ^ 2)) :
    InformationTheory.jeffreysDiv (logConcaveMeasure U) (logConcaveMeasure V) ≠ ⊤ :=
  InformationTheory.jeffreysDiv_ne_top
    ((logConcaveMeasure_absolutelyContinuous_volume U).trans
      (hV.volume_absolutelyContinuous_logConcaveMeasure hκ_V))
    ((logConcaveMeasure_absolutelyContinuous_volume V).trans
      (hU.volume_absolutelyContinuous_logConcaveMeasure hκ_U))
    (integrable_llr_logConcaveMeasure hκ_U hU hκ_V hV hU_quad hV_quad)
    (integrable_llr_logConcaveMeasure hκ_V hV hκ_U hU hV_quad hU_quad)

/-- Exact integral representation of Jeffreys' symmetrised Kullback--Leibler divergence
$J(\mu_U, \mu_V) = \int (\rho_U(x) - \rho_V(x)) \log(\rho_U(x) / \rho_V(x))\,dx$
for strongly log-concave probability measures with quadratically upper-bounded potentials. -/
theorem jeffreysDiv_logConcaveMeasure {U V : E → ℝ} {κ_U κ_V : ℝ}
    (hκ_U : 0 < κ_U) (hU : StrongConvexOn Set.univ κ_U U)
    (hκ_V : 0 < κ_V) (hV : StrongConvexOn Set.univ κ_V V)
    (hU_quad : ∃ C : ℝ, ∀ x : E, U x ≤ C * (1 + ‖x‖ ^ 2))
    (hV_quad : ∃ C : ℝ, ∀ x : E, V x ≤ C * (1 + ‖x‖ ^ 2)) :
    (InformationTheory.jeffreysDiv (logConcaveMeasure U) (logConcaveMeasure V)).toReal =
      ∫ x : E, (logConcaveDensity U x - logConcaveDensity V x) *
        Real.log (logConcaveDensity U x / logConcaveDensity V x) ∂volume := by
  rw [InformationTheory.jeffreysDiv_def,
    ENNReal.toReal_add (klDiv_logConcaveMeasure_ne_top hκ_U hU hκ_V hV hU_quad hV_quad)
      (klDiv_logConcaveMeasure_ne_top hκ_V hV hκ_U hU hV_quad hU_quad),
    toReal_klDiv_logConcaveMeasure hκ_U hU hκ_V hV,
    toReal_klDiv_logConcaveMeasure hκ_V hV hκ_U hU,
    ← integral_add (integrable_log_density_div_mul_density hκ_U hU hκ_V hV hU_quad hV_quad)
      (integrable_log_density_div_mul_density hκ_V hV hκ_U hU hV_quad hU_quad)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [show logConcaveDensity V x / logConcaveDensity U x =
    (logConcaveDensity U x / logConcaveDensity V x)⁻¹ from (inv_div _ _).symm, Real.log_inv]
  ring

end LogConcaveDivergences

section GrowthAndStaticIntegrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Any polynomial moment `‖x‖ ^ k` is integrable against `logConcaveDensity W` for any
$\kappa$-strongly convex potential $W$ with $\kappa > 0$. -/
theorem integrable_norm_pow_mul_logConcaveDensity {W : E → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hW : StrongConvexOn Set.univ κ W) (k : ℕ) :
    Integrable (fun x : E ↦ ‖x‖ ^ k * logConcaveDensity W x) volume := by
  have _ : IsProbabilityMeasure (logConcaveMeasure W) :=
    hW.isProbabilityMeasure_logConcaveMeasure hκ
  let p : ℕ := max k 1
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right k 1)
  have hfin : TauCeti.HasFiniteMoment (p : ℝ≥0∞) (logConcaveMeasure W) :=
    hW.hasFiniteMoment_logConcaveMeasure hκ (ENNReal.natCast_ne_top p)
  have hlint :
      ∫⁻ x : E, edist (0 : E) x ^ (p : ℝ≥0∞).toReal ∂(logConcaveMeasure W) ≠ (⊤ : ℝ≥0∞) :=
    (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
      (Nat.cast_ne_zero.mpr hp_pos.ne') (ENNReal.natCast_ne_top p) (0 : E)
      (logConcaveMeasure W)).mp hfin
  have hpow_le (x : E) : ‖x‖ ^ k ≤ 1 + ‖x‖ ^ p := by
    rcases le_total ‖x‖ 1 with hx | hx
    · have hk1 : ‖x‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
      linarith [pow_nonneg (norm_nonneg x) p]
    · have hkp : ‖x‖ ^ k ≤ ‖x‖ ^ p := pow_le_pow_right₀ hx (le_max_left k 1)
      linarith
  have h_fin_int : HasFiniteIntegral (fun x : E ↦ ‖x‖ ^ k) (logConcaveMeasure W) := by
    rw [hasFiniteIntegral_iff_norm]
    have h_le : (∫⁻ x : E, ENNReal.ofReal ‖‖x‖ ^ k‖ ∂(logConcaveMeasure W)) ≤
        ∫⁻ x : E, (1 + edist (0 : E) x ^ (p : ℝ)) ∂(logConcaveMeasure W) := by
      refine lintegral_mono fun x ↦ ?_
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) k), edist_dist, dist_zero_left]
      have h_eq : ENNReal.ofReal ‖x‖ ^ (p : ℝ) = ENNReal.ofReal (‖x‖ ^ p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) (Nat.cast_nonneg p),
          Real.rpow_natCast]
      rw [h_eq, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (pow_nonneg (norm_nonneg x) p)]
      exact ENNReal.ofReal_le_ofReal (hpow_le x)
    have h_add_lt :
        (∫⁻ x : E, (1 + edist (0 : E) x ^ (p : ℝ)) ∂(logConcaveMeasure W)) < (⊤ : ℝ≥0∞) := by
      rw [lintegral_add_left measurable_const]
      refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
      · simp
      · simpa only [ENNReal.toReal_natCast, lt_top_iff_ne_top] using hlint
    exact lt_of_le_of_lt h_le h_add_lt
  have h_int_mu : Integrable (fun x : E ↦ ‖x‖ ^ k) (logConcaveMeasure W) :=
    ⟨(continuous_norm.pow k).aestronglyMeasurable, h_fin_int⟩
  rw [logConcaveMeasure_def, integrable_withDensity_iff
    hW.continuous_logConcaveDensity.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h_int_mu
  refine h_int_mu.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hW.logConcaveDensity_pos hκ x).le, mul_comm]

private lemma integrable_one_add_norm_pow_mul_logConcaveDensity {W : E → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hW : StrongConvexOn Set.univ κ W) (k : ℕ) :
    Integrable (fun x : E ↦ (1 + ‖x‖ ^ k) * logConcaveDensity W x) volume := by
  have hsum := (hW.integrable_logConcaveDensity hκ).add
    (integrable_norm_pow_mul_logConcaveDensity hκ hW k)
  refine hsum.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Symmetry of the second Fréchet derivative `hessianPotential W x` for any $C^2$ potential. -/
theorem hessianPotential_symm {W : E → ℝ} (hW : ContDiff ℝ 2 W) (x u v : E) :
    hessianPotential W x u v = hessianPotential W x v u := by
  have hsym : IsSymmSndFDerivAt ℝ W x := (hW.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  exact hsym.eq u v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Second-derivative lower bound $\alpha \|v\|^2 \le \nabla^2 W(x)[v, v]$ for any $C^2$
$\alpha$-strongly convex potential $W$. -/
theorem hessianPotential_ge_of_strongConvexOn {W : E → ℝ} {α : ℝ}
    (hW : ContDiff ℝ 2 W) (hsc : StrongConvexOn Set.univ α W) (x v : E) :
    α * ‖v‖ ^ 2 ≤ hessianPotential W x v v := by
  have hconv : ConvexOn ℝ Set.univ (fun y : E ↦ W y - (α / 2) * ‖y‖ ^ 2) :=
    strongConvexOn_univ_iff_convexOn_sub_norm_sq.mp hsc
  let γ : ℝ → E := fun s ↦ x + s • v
  let ψ : ℝ → ℝ := fun s ↦ W (γ s) - (α / 2) * ‖γ s‖ ^ 2
  let ψ' : ℝ → ℝ := fun s ↦ fderiv ℝ W (γ s) v - α * (⟪x, v⟫_ℝ + ‖v‖ ^ 2 * s)
  let ψ'' : ℝ → ℝ := fun s ↦ hessianPotential W (γ s) v v - α * ‖v‖ ^ 2
  have hγ (s : ℝ) : HasDerivAt γ v s :=
    (((hasDerivAt_id' s).smul_const v).const_add x).congr_deriv (one_smul ℝ v)
  have hW1 : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hW2 : Differentiable ℝ (fderiv ℝ W) :=
    (hW.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hnorm_sq (s : ℝ) : ‖γ s‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, v⟫_ℝ * s + ‖v‖ ^ 2 * s ^ 2 := by
    dsimp only [γ]
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hψ_deriv (s : ℝ) : HasDerivAt ψ (ψ' s) s := by
    have h2 : HasDerivAt (fun r ↦ (α / 2) * ‖γ r‖ ^ 2) (α * (⟪x, v⟫_ℝ + ‖v‖ ^ 2 * s)) s := by
      rw [show (fun r ↦ (α / 2) * ‖γ r‖ ^ 2) =
          fun r ↦ (α / 2) * (‖x‖ ^ 2 + 2 * ⟪x, v⟫_ℝ * r + ‖v‖ ^ 2 * r ^ 2) from
        funext fun r ↦ by rw [hnorm_sq r]]
      exact ((((hasDerivAt_id s).const_mul (2 * ⟪x, v⟫_ℝ)).const_add (‖x‖ ^ 2)).add
        (((hasDerivAt_id s).pow 2).const_mul (‖v‖ ^ 2)) |>.const_mul (α / 2)).congr_deriv
        (by simp; ring)
    exact ((hW1 (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)).sub h2
  have hψ'_deriv (s : ℝ) : HasDerivAt ψ' (ψ'' s) s := by
    have h1 : HasDerivAt (fun r ↦ fderiv ℝ W (γ r) v) (hessianPotential W (γ s) v v) s := by
      rw [hessianPotential_def]
      exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt s
        ((hW2 (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s))
    have h2 : HasDerivAt (fun r ↦ α * (⟪x, v⟫_ℝ + ‖v‖ ^ 2 * r)) (α * ‖v‖ ^ 2) s := by
      simpa using (((hasDerivAt_id s).const_mul (‖v‖ ^ 2)).const_add ⟪x, v⟫_ℝ).const_mul α
    exact h1.sub h2
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
    have haff : γ (a * s₁ + b * s₂) = a • γ s₁ + b • γ s₂ := by
      dsimp only [γ]
      have hx : x = a • x + b • x := by rw [← add_smul, hab, one_smul]
      conv_lhs => rw [hx]
      rw [add_smul, smul_add, smul_add, smul_smul, smul_smul]
      abel
    have hcv := hconv.2 (mem_univ (γ s₁)) (mem_univ (γ s₂)) ha hb hab
    simp only [smul_eq_mul] at hcv ⊢
    dsimp only [ψ]
    rw [haff]
    exact hcv
  have hex_pos : ∀ s > 0, ∃ η ∈ Ioo 0 s, 0 ≤ ψ'' η := by
    intro s hs
    let smid : ℝ := s / 2
    have hmid_eq : smid = (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • s := by
      simp only [smul_eq_mul, smid]; ring
    have hcv := hψ_conv.2 (mem_univ (0 : ℝ)) (mem_univ s)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← hmid_eq] at hcv
    simp only [smul_eq_mul] at hcv
    have hhalf : 0 < s / 2 := half_pos hs
    have hsmid_lt : smid < s := by dsimp [smid]; linarith
    obtain ⟨ξ₁, hξ₁, hslope1⟩ := exists_hasDerivAt_eq_slope ψ ψ' hhalf
      (fun r _ ↦ (hψ_deriv r).continuousAt.continuousWithinAt)
      (fun r _ ↦ hψ_deriv r)
    obtain ⟨ξ₂, hξ₂, hslope2⟩ := exists_hasDerivAt_eq_slope ψ ψ' hsmid_lt
      (fun r _ ↦ (hψ_deriv r).continuousAt.continuousWithinAt)
      (fun r _ ↦ hψ_deriv r)
    have hsub2 : s - smid = s / 2 := by dsimp [smid]; ring
    have h1 : ψ smid - ψ 0 = (s / 2) * ψ' ξ₁ := by
      change ψ (s / 2) - ψ 0 = (s / 2) * ψ' ξ₁
      rw [hslope1, sub_zero]; field_simp
    have h2 : ψ s - ψ smid = (s / 2) * ψ' ξ₂ := by
      rw [hslope2, hsub2]; field_simp
    have hmul : (s / 2) * ψ' ξ₁ ≤ (s / 2) * ψ' ξ₂ := by linarith
    have hξ'_le : ψ' ξ₁ ≤ ψ' ξ₂ := le_of_mul_le_mul_left hmul hhalf
    have hξ12 : ξ₁ < ξ₂ := lt_trans hξ₁.2 hξ₂.1
    obtain ⟨η, hη, hslope3⟩ := exists_hasDerivAt_eq_slope ψ' ψ'' hξ12
      (fun r _ ↦ (hψ'_deriv r).continuousAt.continuousWithinAt)
      (fun r _ ↦ hψ'_deriv r)
    refine ⟨η, ⟨lt_trans hξ₁.1 hη.1, lt_trans hη.2 hξ₂.2⟩, ?_⟩
    rw [hslope3]
    exact div_nonneg (sub_nonneg.mpr hξ'_le) (sub_pos.mpr hξ12).le
  by_contra hlt'
  push Not at hlt'
  have hψ0_neg : ψ'' 0 < 0 := by
    dsimp only [ψ'', γ]
    rw [zero_smul, add_zero]
    linarith
  have hψ''_cont : Continuous ψ'' := by
    have hd2 : Continuous (fderiv ℝ (fderiv ℝ W)) :=
      ((hW.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuous
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have h_eval : Continuous (fun r ↦ fderiv ℝ (fderiv ℝ W) (γ r) v v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).continuous.comp (hd2.comp hγ_cont))
    exact h_eval.sub continuous_const
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (hψ''_cont.continuousAt (x := 0)) (-(ψ'' 0) / 2) (by linarith))
  obtain ⟨η, hη_mem, hη_nn⟩ := hex_pos (δ / 2) (half_pos hδ_pos)
  have h_dist : dist η 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη_mem.1]
    linarith [hη_mem.2]
  have h_close := hδ h_dist
  rw [Real.dist_eq] at h_close
  have h1 := (abs_lt.mp h_close).2
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Operator norm bound `‖hessianPotential W x‖ ≤ L` for `StrongLogConcaveSmoothPotential`. -/
theorem StrongLogConcaveSmoothPotential.opNorm_hessianPotential_le {W : E → ℝ} {α L : ℝ}
    (hW : StrongLogConcaveSmoothPotential W α L) (x : E) :
    ‖hessianPotential W x‖ ≤ L := by
  obtain ⟨hα, hαL, hWc2, hsc, hupper⟩ := hW
  have hL_nn : 0 ≤ L := le_trans hα.le hαL
  have hlower : ∀ w : E, α * ‖w‖ ^ 2 ≤ hessianPotential W x w w :=
    hessianPotential_ge_of_strongConvexOn hWc2 hsc x
  have hB_nn : ∀ w : E, 0 ≤ hessianPotential W x w w := fun w ↦
    le_trans (mul_nonneg hα.le (sq_nonneg ‖w‖)) (hlower w)
  have hB_cs (u v : E) : |hessianPotential W x u v| ≤ L * ‖u‖ * ‖v‖ := by
    have hsq : hessianPotential W x u v ^ 2 ≤ (L * ‖u‖ * ‖v‖) ^ 2 := by
      rcases eq_or_lt_of_le (hB_nn v) with hv0 | hvpos
      · have hnv : ‖v‖ = 0 := by
          have h1 : α * ‖v‖ ^ 2 ≤ 0 := (hlower v).trans_eq hv0.symm
          have h2 : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hα
          have h3 : ‖v‖ ^ 2 = 0 := le_antisymm h2 (sq_nonneg ‖v‖)
          exact sq_eq_zero_iff.mp h3
        have hv : v = 0 := norm_eq_zero.mp hnv
        simp [hv]
      · set B := hessianPotential W x
        let z : E := (B v v) • u - (B u v) • v
        have hz_nn : 0 ≤ B z z := hB_nn z
        have hsym : B v u = B u v := hessianPotential_symm hWc2 x v u
        have h_exp : B z z = B v v * (B u u * B v v - B u v ^ 2) := by
          dsimp only [z]
          simp only [map_sub, map_smul, FunLike.coe_sub,
            FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hsym]
          ring
        have h_disc : B u v ^ 2 ≤ B u u * B v v := by
          rw [h_exp] at hz_nn
          have hz_div : 0 ≤ B u u * B v v - B u v ^ 2 :=
            nonneg_of_mul_nonneg_right hz_nn hvpos
          linarith
        have hprod : B u u * B v v ≤ (L * ‖u‖ ^ 2) * (L * ‖v‖ ^ 2) :=
          mul_le_mul (hupper x u) (hupper x v) (hB_nn v) (mul_nonneg hL_nn (sq_nonneg ‖u‖))
        nlinarith
    have h_abs_sq : |hessianPotential W x u v| ^ 2 ≤ (L * ‖u‖ * ‖v‖) ^ 2 := by
      simpa only [sq_abs] using hsq
    exact (abs_le_of_sq_le_sq' h_abs_sq (by positivity)).2
  refine ContinuousLinearMap.opNorm_le_bound _ hL_nn fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simpa only [Real.norm_eq_abs] using hB_cs u v

omit [MeasurableSpace E] [BorelSpace E] in
/-- Linear gradient growth bound `‖∇ W x‖ ≤ C * (1 + ‖x‖)` for
`StrongLogConcaveSmoothPotential`. -/
theorem StrongLogConcaveSmoothPotential.exists_gradient_linear_bound {W : E → ℝ} {α L : ℝ}
    (hW : StrongLogConcaveSmoothPotential W α L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖∇ W x‖ ≤ C * (1 + ‖x‖) := by
  have hop := hW.opNorm_hessianPotential_le
  obtain ⟨hα, hαL, hWc2, _, _⟩ := hW
  have hL_nn : 0 ≤ L := le_trans hα.le hαL
  have hdiff : Differentiable ℝ (fderiv ℝ W) :=
    (hWc2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  refine ⟨‖fderiv ℝ W 0‖ + L, by positivity, fun x ↦ ?_⟩
  have hmvt : ‖fderiv ℝ W x - fderiv ℝ W 0‖ ≤ L * ‖x - 0‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦ hdiff y)
      (fun y _ ↦ hop y) (mem_univ 0) (mem_univ x)
  rw [sub_zero] at hmvt
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  have htri : ‖fderiv ℝ W x‖ ≤ ‖fderiv ℝ W 0‖ + ‖fderiv ℝ W x - fderiv ℝ W 0‖ := by
    simpa only [add_sub_cancel] using norm_add_le (fderiv ℝ W 0) (fderiv ℝ W x - fderiv ℝ W 0)
  nlinarith [norm_nonneg x, norm_nonneg (fderiv ℝ W 0)]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Uniform Laplacian bound `|Δ W x| ≤ finrank ℝ E * L` for `StrongLogConcaveSmoothPotential`. -/
theorem StrongLogConcaveSmoothPotential.abs_laplacian_le {W : E → ℝ} {α L : ℝ}
    (hW : StrongLogConcaveSmoothPotential W α L) (x : E) :
    |Δ W x| ≤ (Module.finrank ℝ E : ℝ) * L := by
  have hnorm : ‖Δ W x‖ ≤ (Module.finrank ℝ E : ℝ) * ‖fderiv ℝ (fderiv ℝ W) x‖ :=
    TauCeti.norm_laplacian_le W x
  rw [Real.norm_eq_abs, ← hessianPotential_def] at hnorm
  exact hnorm.trans
    (mul_le_mul_of_nonneg_left (hW.opNorm_hessianPotential_le x) (Nat.cast_nonneg _))

/-- Gradient identity $\nabla (\log \rho_U + V_\pi) = \nabla V_\pi - \nabla U$ for $C^2$
strongly convex potentials $U$ and $V_\pi$. -/
theorem grad_log_density_add_eq {U V_π : E → ℝ} {κ_U α_π : ℝ}
    (hκ_U : 0 < κ_U) (hU : StrongConvexOn Set.univ κ_U U) (hUc2 : ContDiff ℝ 2 U)
    (_hα_π : 0 < α_π) (_hV_π : StrongConvexOn Set.univ α_π V_π) (hV_π_c2 : ContDiff ℝ 2 V_π)
    (x : E) :
    ∇ (fun z ↦ Real.log (logConcaveDensity U z) + V_π z) x = ∇ V_π x - ∇ U x := by
  have hZU : 0 < logConcavePartition U := hU.logConcavePartition_pos hκ_U
  have heq : (fun z : E ↦ Real.log (logConcaveDensity U z) + V_π z) =
      fun z : E ↦ (V_π z - U z) + (-Real.log (logConcavePartition U)) := by
    ext z
    rw [logConcaveDensity_apply, Real.log_mul (inv_ne_zero hZU.ne') (Real.exp_pos _).ne',
      Real.log_exp, Real.log_inv]
    ring
  rw [heq]
  have hfd : fderiv ℝ (fun z : E ↦ (V_π z - U z) + (-Real.log (logConcavePartition U))) x =
      fderiv ℝ (fun z : E ↦ V_π z - U z) x := fderiv_add_const _
  change (InnerProductSpace.toDual ℝ E).symm
    (fderiv ℝ (fun z : E ↦ (V_π z - U z) + (-Real.log (logConcavePartition U))) x) = _
  rw [hfd]
  exact TauCeti.gradient_sub (hV_π_c2.differentiable (by norm_num) x)
    (hUc2.differentiable (by norm_num) x)

/-- Twice continuous differentiability of the log-density ratio $\log(\rho_U / \rho_{V_\pi})$
for $C^2$ strongly convex potentials $U$ and $V_\pi$. -/
theorem contDiff_log_density_div {U V_π : E → ℝ} {κ_U α_π : ℝ}
    (hκ_U : 0 < κ_U) (hU : StrongConvexOn Set.univ κ_U U) (hUc2 : ContDiff ℝ 2 U)
    (hα_π : 0 < α_π) (hV_π : StrongConvexOn Set.univ α_π V_π) (hV_π_c2 : ContDiff ℝ 2 V_π) :
    ContDiff ℝ 2 (fun z : E ↦ Real.log (logConcaveDensity U z / logConcaveDensity V_π z)) := by
  have hZU : 0 < logConcavePartition U := hU.logConcavePartition_pos hκ_U
  have hZπ : 0 < logConcavePartition V_π := hV_π.logConcavePartition_pos hα_π
  have heq : (fun z : E ↦ Real.log (logConcaveDensity U z / logConcaveDensity V_π z)) =
      fun z : E ↦ (V_π z - U z) + Real.log (logConcavePartition V_π / logConcavePartition U) := by
    ext z
    rw [logConcaveDensity_apply, logConcaveDensity_apply]
    have hdiv : ((logConcavePartition U)⁻¹ * Real.exp (-U z)) /
        ((logConcavePartition V_π)⁻¹ * Real.exp (-V_π z)) =
        Real.exp (V_π z - U z) * (logConcavePartition V_π / logConcavePartition U) := by
      rw [Real.exp_sub, Real.exp_neg, Real.exp_neg]; field_simp [hZU.ne', hZπ.ne']
    rw [hdiv, Real.log_mul (Real.exp_pos _).ne' (div_pos hZπ hZU).ne', Real.log_exp]
  rw [heq]
  exact (hV_π_c2.sub hUc2).add contDiff_const

omit [MeasurableSpace E] [BorelSpace E] in
private lemma divVectorField_gradient_eq_laplacian {W : E → ℝ} (hW : ContDiff ℝ 2 W) (x : E) :
    divVectorField (∇ W) x = Δ W x := by
  let hb := stdOrthonormalBasis ℝ E
  rw [divVectorField_def, LinearMap.trace_eq_matrix_trace ℝ hb.toBasis, TauCeti.laplacian_eq_traceL,
    TauCeti.traceL_apply]
  have hd_W : HasFDerivAt (fderiv ℝ W) (fderiv ℝ (fderiv ℝ W) x) x :=
    ((hW.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
  have hd_grad : HasFDerivAt (∇ W)
      ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ W) x)) x := by
    let L := (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
    change HasFDerivAt (fun y : E ↦ L (fderiv ℝ W y)) _ x
    exact L.hasFDerivAt.comp x hd_W
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    hb.repr_apply_apply, hd_grad.fderiv, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

/-- Explicit expansion of the Wasserstein gradient-flow PDE operator on a strongly log-concave
smooth density $\rho_U$:
$$f_{\mathrm{W}}(\rho_U)(x) = \rho_U(x) \bigl(-\langle \nabla U(x), \nabla V_\pi(x) - \nabla U(x)
\rangle + \Delta V_\pi(x) - \Delta U(x)\bigr).$$ -/
theorem wassersteinFlowOp_logConcaveDensity {U V_π : E → ℝ} {κ_U α_π : ℝ}
    (hκ_U : 0 < κ_U) (hU : StrongConvexOn Set.univ κ_U U) (hUc2 : ContDiff ℝ 2 U)
    (hα_π : 0 < α_π) (hV_π : StrongConvexOn Set.univ α_π V_π) (hV_π_c2 : ContDiff ℝ 2 V_π)
    (x : E) :
    wassersteinFlowOp V_π (logConcaveDensity U) x =
      logConcaveDensity U x *
        (-⟪∇ U x, ∇ V_π x - ∇ U x⟫_ℝ + (Δ V_π x - Δ U x)) := by
  let ρ_U : E → ℝ := logConcaveDensity U
  let F₀ : E → E := fun y ↦ ∇ V_π y - ∇ U y
  have hflux_eq : (fun y : E ↦ ρ_U y • ∇ (fun z ↦ Real.log (ρ_U z) + V_π z) y) =
      ρ_U • F₀ := by
    ext y
    exact congrArg (ρ_U y • ·) (grad_log_density_add_eq hκ_U hU hUc2 hα_π hV_π hV_π_c2 y)
  rw [wassersteinFlowOp_def, hflux_eq]
  have hd_U : HasFDerivAt U (fderiv ℝ U x) x := (hUc2.differentiable (by norm_num) x).hasFDerivAt
  have hd_ρ : HasFDerivAt ρ_U (-(ρ_U x) • fderiv ℝ U x) x := by
    have hρ_fun : ρ_U = fun y ↦ (logConcavePartition U)⁻¹ * Real.exp (-U y) :=
      funext (logConcaveDensity_apply U)
    rw [hρ_fun]
    refine (hd_U.neg.exp.const_mul (logConcavePartition U)⁻¹).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, FunLike.coe_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hV_c1 : ContDiff ℝ 1 (∇ V_π) := hV_π_c2.gradient_right (by norm_num)
  have hU_c1 : ContDiff ℝ 1 (∇ U) := hUc2.gradient_right (by norm_num)
  have hd_gradV : HasFDerivAt (∇ V_π) (fderiv ℝ (∇ V_π) x) x :=
    (hV_c1.differentiable one_ne_zero x).hasFDerivAt
  have hd_gradU : HasFDerivAt (∇ U) (fderiv ℝ (∇ U) x) x :=
    (hU_c1.differentiable one_ne_zero x).hasFDerivAt
  have hd_F₀ : HasFDerivAt F₀ (fderiv ℝ (∇ V_π) x - fderiv ℝ (∇ U) x) x :=
    hd_gradV.sub hd_gradU
  have hd_prod := hd_ρ.smul hd_F₀
  have hb := stdOrthonormalBasis ℝ E
  rw [divVectorField_def, hd_prod.fderiv, LinearMap.trace_eq_matrix_trace ℝ hb.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    add_apply, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, smul_eq_mul]
  have hsum_eq :
      (∑ i : Fin (Module.finrank ℝ E),
        (hb.repr (ρ_U x • (fderiv ℝ (∇ V_π) x (hb i) - fderiv ℝ (∇ U) x (hb i)) +
          (-(ρ_U x) * fderiv ℝ U x (hb i)) • F₀ x)) i) =
      ∑ i : Fin (Module.finrank ℝ E),
        (-(ρ_U x) * (⟪∇ U x, hb i⟫_ℝ * ⟪hb i, F₀ x⟫_ℝ) +
          ρ_U x *
            (⟪hb i, fderiv ℝ (∇ V_π) x (hb i)⟫_ℝ - ⟪hb i, fderiv ℝ (∇ U) x (hb i)⟫_ℝ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hb.repr_apply_apply, inner_add_right, inner_smul_right, inner_smul_right, inner_sub_right]
    have hinnerU : fderiv ℝ U x (hb i) = ⟪∇ U x, hb i⟫_ℝ :=
      InnerProductSpace.toDual_symm_apply.symm
    rw [hinnerU]
    ring
  rw [hsum_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hinner_sum : ∑ i : Fin (Module.finrank ℝ E), ⟪∇ U x, hb i⟫_ℝ * ⟪hb i, F₀ x⟫_ℝ =
      ⟪∇ U x, F₀ x⟫_ℝ := hb.sum_inner_mul_inner (∇ U x) (F₀ x)
  have hlap_trace (W : E → ℝ) (hW : ContDiff ℝ 2 W) :
      ∑ i : Fin (Module.finrank ℝ E), ⟪hb i, fderiv ℝ (∇ W) x (hb i)⟫_ℝ = Δ W x := by
    have h1 := divVectorField_gradient_eq_laplacian hW x
    rw [divVectorField_def, LinearMap.trace_eq_matrix_trace ℝ hb.toBasis] at h1
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
      ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply] at h1
    simpa only [hb.repr_apply_apply] using h1
  rw [hinner_sum, hlap_trace V_π hV_π_c2, hlap_trace U hUc2]
  dsimp only [ρ_U, F₀]
  ring

/-- Quadratic growth of $\nabla \log(\rho_U / \rho_V)$ implies `logConcaveMeasure U`-integrability
of the relative Fisher integrand $\|\nabla \log(\rho_U / \rho_V)\|^2$. -/
theorem StrongLogConcaveSmoothPotential.integrable_norm_grad_log_density_div_sq
    {U V : E → ℝ} {κ_U L_U α_V L_V : ℝ}
    (hU : StrongLogConcaveSmoothPotential U κ_U L_U)
    (hV : StrongLogConcaveSmoothPotential V α_V L_V) :
    Integrable
      (fun x : E ↦ ‖∇ (fun y : E ↦ Real.log (logConcaveDensity U y / logConcaveDensity V y)) x‖ ^ 2)
      (logConcaveMeasure U) := by
  have _ := hU.2.2.2.1.isProbabilityMeasure_logConcaveMeasure hU.1
  have hZU : 0 < logConcavePartition U := hU.2.2.2.1.logConcavePartition_pos hU.1
  have hZV : 0 < logConcavePartition V := hV.2.2.2.1.logConcavePartition_pos hV.1
  obtain ⟨CU, hCU_nn, hCU⟩ := hU.exists_gradient_linear_bound
  obtain ⟨CV, hCV_nn, hCV⟩ := hV.exists_gradient_linear_bound
  have hgrad_eq :
      (fun y : E ↦
        ‖∇ (fun z : E ↦ Real.log (logConcaveDensity U z / logConcaveDensity V z)) y‖ ^ 2) =
      fun y : E ↦ ‖∇ V y - ∇ U y‖ ^ 2 := by
    ext y
    have hfun : (fun z : E ↦ Real.log (logConcaveDensity U z / logConcaveDensity V z)) =
        fun z : E ↦ (V z - U z) + Real.log (logConcavePartition V / logConcavePartition U) := by
      ext z
      rw [logConcaveDensity_apply, logConcaveDensity_apply]
      have hdiv : ((logConcavePartition U)⁻¹ * Real.exp (-U z)) /
          ((logConcavePartition V)⁻¹ * Real.exp (-V z)) =
          Real.exp (V z - U z) * (logConcavePartition V / logConcavePartition U) := by
        rw [Real.exp_sub, Real.exp_neg, Real.exp_neg]; field_simp [hZU.ne', hZV.ne']
      rw [hdiv, Real.log_mul (Real.exp_pos _).ne' (div_pos hZV hZU).ne', Real.log_exp]
    have hfd :
        fderiv ℝ (fun z : E ↦ Real.log (logConcaveDensity U z / logConcaveDensity V z)) y =
          fderiv ℝ (fun z : E ↦ V z - U z) y := by
      rw [hfun]; exact fderiv_add_const _
    have hgr : ∇ (fun z : E ↦ Real.log (logConcaveDensity U z / logConcaveDensity V z)) y =
        ∇ V y - ∇ U y := by
      change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ _ y) = _
      rw [hfd]
      exact TauCeti.gradient_sub (hV.2.2.1.differentiable (by norm_num) y)
        (hU.2.2.1.differentiable (by norm_num) y)
    rw [hgr]
  rw [hgrad_eq]
  let C : ℝ := 2 * (CU + CV) ^ 2
  have hdom : Integrable (fun x : E ↦ C * ((1 + ‖x‖ ^ 2) * logConcaveDensity U x)) volume :=
    (integrable_one_add_norm_pow_mul_logConcaveDensity hU.1 hU.2.2.2.1 2).const_mul C
  have hcont : Continuous (fun x : E ↦ ‖∇ V x - ∇ U x‖ ^ 2 * logConcaveDensity U x) :=
    (((hV.2.2.1.continuous_gradient (by norm_num)).sub
      (hU.2.2.1.continuous_gradient (by norm_num))).norm.pow 2).mul
      hU.2.2.2.1.continuous_logConcaveDensity
  have hint_vol : Integrable (fun x : E ↦ ‖∇ V x - ∇ U x‖ ^ 2 * logConcaveDensity U x) volume := by
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hρ_pos : 0 < logConcaveDensity U x := hU.2.2.2.1.logConcaveDensity_pos hU.1 x
    rw [Real.norm_of_nonneg (by positivity)]
    have hnorm : ‖∇ V x - ∇ U x‖ ≤ (CU + CV) * (1 + ‖x‖) := by
      have h1 := (norm_sub_le (∇ V x) (∇ U x)).trans (add_le_add (hCV x) (hCU x))
      linarith
    have hsq1 : ‖∇ V x - ∇ U x‖ ^ 2 ≤ (CU + CV) ^ 2 * (1 + ‖x‖) ^ 2 := by
      calc ‖∇ V x - ∇ U x‖ ^ 2 ≤ ((CU + CV) * (1 + ‖x‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = (CU + CV) ^ 2 * (1 + ‖x‖) ^ 2 := by ring
    have hsq2 : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by
      nlinarith [sq_nonneg (1 - ‖x‖)]
    have hle : ‖∇ V x - ∇ U x‖ ^ 2 ≤ C * (1 + ‖x‖ ^ 2) := by
      dsimp only [C]
      nlinarith [sq_nonneg (CU + CV)]
    calc ‖∇ V x - ∇ U x‖ ^ 2 * logConcaveDensity U x
        ≤ (C * (1 + ‖x‖ ^ 2)) * logConcaveDensity U x :=
          mul_le_mul_of_nonneg_right hle hρ_pos.le
      _ = C * ((1 + ‖x‖ ^ 2) * logConcaveDensity U x) := by ring
  rw [logConcaveMeasure_def U, integrable_withDensity_iff
    hU.2.2.2.1.continuous_logConcaveDensity.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hint_vol.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hU.2.2.2.1.logConcaveDensity_pos hU.1 x).le, mul_comm]

/-- Integrability of $\log(\rho_U / \rho_V)^2 \rho_U$ against Lebesgue measure for $C^2$,
strongly convex, smooth potentials $U$ and $V$. -/
theorem StrongLogConcaveSmoothPotential.integrable_log_density_div_sq_mul_density
    {U V : E → ℝ} {κ_U L_U α_V L_V : ℝ}
    (hU : StrongLogConcaveSmoothPotential U κ_U L_U)
    (hV : StrongLogConcaveSmoothPotential V α_V L_V) :
    Integrable
      (fun x : E ↦ Real.log (logConcaveDensity U x / logConcaveDensity V x) ^ 2 *
        logConcaveDensity U x) volume := by
  obtain ⟨C, hC_nn, hbound⟩ := abs_log_density_div_le_of_quad hU.1 hU.2.2.2.1 hV.1 hV.2.2.2.1
    hU.exists_quad_upper_bound hV.exists_quad_upper_bound
  have hdom : Integrable
      (fun x : E ↦ (2 * C ^ 2) * ((1 + ‖x‖ ^ 4) * logConcaveDensity U x)) volume :=
    (integrable_one_add_norm_pow_mul_logConcaveDensity hU.1 hU.2.2.2.1 4).const_mul (2 * C ^ 2)
  have hmeas : AEStronglyMeasurable (fun x : E ↦
      Real.log (logConcaveDensity U x / logConcaveDensity V x) ^ 2 *
        logConcaveDensity U x) volume :=
    (((hU.2.2.2.1.continuous_logConcaveDensity.div hV.2.2.2.1.continuous_logConcaveDensity
      fun x ↦ (hV.2.2.2.1.logConcaveDensity_pos hV.1 x).ne').log
      fun x ↦ (div_pos (hU.2.2.2.1.logConcaveDensity_pos hU.1 x)
        (hV.2.2.2.1.logConcaveDensity_pos hV.1 x)).ne').pow 2).mul
      hU.2.2.2.1.continuous_logConcaveDensity |>.aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hρ_pos : 0 < logConcaveDensity U x := hU.2.2.2.1.logConcaveDensity_pos hU.1 x
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hρ_pos.le)]
  have hsq1 : Real.log (logConcaveDensity U x / logConcaveDensity V x) ^ 2 ≤
      (C * (1 + ‖x‖ ^ 2)) ^ 2 := by
    rw [← sq_abs (Real.log _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbound x) 2
  have hsq2 : (1 + ‖x‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 4) := by
    nlinarith [sq_nonneg (1 - ‖x‖ ^ 2), show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring]
  have hsq3 : Real.log (logConcaveDensity U x / logConcaveDensity V x) ^ 2 ≤
      (2 * C ^ 2) * (1 + ‖x‖ ^ 4) := by
    nlinarith [sq_nonneg C]
  calc Real.log (logConcaveDensity U x / logConcaveDensity V x) ^ 2 * logConcaveDensity U x
      ≤ ((2 * C ^ 2) * (1 + ‖x‖ ^ 4)) * logConcaveDensity U x :=
        mul_le_mul_of_nonneg_right hsq3 hρ_pos.le
    _ = (2 * C ^ 2) * ((1 + ‖x‖ ^ 4) * logConcaveDensity U x) := by ring

omit [MeasurableSpace E] [BorelSpace E] in
private lemma abs_wassersteinFactor_le {U V_π : E → ℝ} {κ_U L_U α_π L_π : ℝ}
    (hU : StrongLogConcaveSmoothPotential U κ_U L_U)
    (hV_π : StrongLogConcaveSmoothPotential V_π α_π L_π) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : E,
      |-⟪∇ U x, ∇ V_π x - ∇ U x⟫_ℝ + (Δ V_π x - Δ U x)| ≤ K * (1 + ‖x‖ ^ 2) := by
  obtain ⟨CU, hCU_nn, hCU⟩ := hU.exists_gradient_linear_bound
  obtain ⟨Cπ, hCπ_nn, hCπ⟩ := hV_π.exists_gradient_linear_bound
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  let K : ℝ := 2 * CU * (CU + Cπ) + d * L_π + d * L_U
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  have hLU_nn : 0 ≤ L_U := le_trans hU.1.le hU.2.1
  have hLπ_nn : 0 ≤ L_π := le_trans hV_π.1.le hV_π.2.1
  refine ⟨K, by positivity, fun x ↦ ?_⟩
  have h1 : |-⟪∇ U x, ∇ V_π x - ∇ U x⟫_ℝ| ≤ ‖∇ U x‖ * ‖∇ V_π x - ∇ U x‖ := by
    rw [abs_neg]; exact abs_real_inner_le_norm _ _
  have h2 : ‖∇ V_π x - ∇ U x‖ ≤ (CU + Cπ) * (1 + ‖x‖) := by
    have h := (norm_sub_le (∇ V_π x) (∇ U x)).trans (add_le_add (hCπ x) (hCU x))
    linarith
  have h3 : ‖∇ U x‖ * ‖∇ V_π x - ∇ U x‖ ≤ CU * (CU + Cπ) * (1 + ‖x‖) ^ 2 := by
    calc ‖∇ U x‖ * ‖∇ V_π x - ∇ U x‖
        ≤ (CU * (1 + ‖x‖)) * ((CU + Cπ) * (1 + ‖x‖)) :=
          mul_le_mul (hCU x) h2 (norm_nonneg _) (by positivity)
      _ = CU * (CU + Cπ) * (1 + ‖x‖) ^ 2 := by ring
  have hsq : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖x‖)]
  have hlap : |Δ V_π x - Δ U x| ≤ d * L_π + d * L_U :=
    (abs_sub (Δ V_π x) (Δ U x)).trans (add_le_add (hV_π.abs_laplacian_le x) (hU.abs_laplacian_le x))
  have htri := abs_add_le (-⟪∇ U x, ∇ V_π x - ∇ U x⟫_ℝ) (Δ V_π x - Δ U x)
  have hinner_le : |-⟪∇ U x, ∇ V_π x - ∇ U x⟫_ℝ| ≤ (2 * CU * (CU + Cπ)) * (1 + ‖x‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ CU * (CU + Cπ))
    linarith
  have hlap_le : |Δ V_π x - Δ U x| ≤ (d * L_π + d * L_U) * (1 + ‖x‖ ^ 2) := by
    have h1x : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
    have hdL_nn : 0 ≤ d * L_π + d * L_U := by positivity
    nlinarith [hlap, mul_nonneg hdL_nn (sq_nonneg ‖x‖)]
  dsimp only [K]
  nlinarith

private lemma aesm_wassersteinFlowOp_logConcaveDensity {U V_π : E → ℝ} {κ_U α_π : ℝ}
    (hκ_U : 0 < κ_U) (hU : StrongConvexOn Set.univ κ_U U) (hUc2 : ContDiff ℝ 2 U)
    (hα_π : 0 < α_π) (hV_π : StrongConvexOn Set.univ α_π V_π) (hV_π_c2 : ContDiff ℝ 2 V_π) :
    AEStronglyMeasurable (wassersteinFlowOp V_π (logConcaveDensity U)) volume := by
  have heq : wassersteinFlowOp V_π (logConcaveDensity U) =
      fun x : E ↦ logConcaveDensity U x * (-⟪∇ U x, ∇ V_π x - ∇ U x⟫_ℝ + (Δ V_π x - Δ U x)) :=
    funext (wassersteinFlowOp_logConcaveDensity hκ_U hU hUc2 hα_π hV_π hV_π_c2)
  rw [heq]
  have hcont : Continuous (fun x : E ↦
      logConcaveDensity U x * (-⟪∇ U x, ∇ V_π x - ∇ U x⟫_ℝ + (Δ V_π x - Δ U x))) :=
    hU.continuous_logConcaveDensity.mul
      ((((hUc2.continuous_gradient (by norm_num)).inner
        ((hV_π_c2.continuous_gradient (by norm_num)).sub
          (hUc2.continuous_gradient (by norm_num)))).neg).add
        ((hV_π_c2.continuous_laplacian).sub (hUc2.continuous_laplacian)))
  exact hcont.aestronglyMeasurable

/-- Integrability of $\log(\rho_U / \rho_{V_\pi}) f_{\mathrm{W}}(\rho_U)$ against Lebesgue
measure for `StrongLogConcaveSmoothPotential`. -/
theorem StrongLogConcaveSmoothPotential.integrable_log_density_div_mul_wassersteinFlowOp
    {U V_π : E → ℝ} {κ_U L_U α_π L_π : ℝ}
    (hU : StrongLogConcaveSmoothPotential U κ_U L_U)
    (hV_π : StrongLogConcaveSmoothPotential V_π α_π L_π) :
    Integrable (fun x : E ↦
      Real.log (logConcaveDensity U x / logConcaveDensity V_π x) *
        wassersteinFlowOp V_π (logConcaveDensity U) x) volume := by
  obtain ⟨C, hC_nn, hbound⟩ := abs_log_density_div_le_of_quad hU.1 hU.2.2.2.1 hV_π.1 hV_π.2.2.2.1
    hU.exists_quad_upper_bound hV_π.exists_quad_upper_bound
  obtain ⟨K, hK_nn, hwf⟩ := abs_wassersteinFactor_le hU hV_π
  have hdom : Integrable
      (fun x : E ↦ (2 * C * K) * ((1 + ‖x‖ ^ 4) * logConcaveDensity U x)) volume :=
    (integrable_one_add_norm_pow_mul_logConcaveDensity hU.1 hU.2.2.2.1 4).const_mul (2 * C * K)
  have hmeas : AEStronglyMeasurable (fun x : E ↦
      Real.log (logConcaveDensity U x / logConcaveDensity V_π x) *
        wassersteinFlowOp V_π (logConcaveDensity U) x) volume :=
    ((hU.2.2.2.1.continuous_logConcaveDensity.div hV_π.2.2.2.1.continuous_logConcaveDensity
      fun x ↦ (hV_π.2.2.2.1.logConcaveDensity_pos hV_π.1 x).ne').log
      fun x ↦ (div_pos (hU.2.2.2.1.logConcaveDensity_pos hU.1 x)
        (hV_π.2.2.2.1.logConcaveDensity_pos hV_π.1 x)).ne').aestronglyMeasurable.mul
      (aesm_wassersteinFlowOp_logConcaveDensity hU.1 hU.2.2.2.1 hU.2.2.1
        hV_π.1 hV_π.2.2.2.1 hV_π.2.2.1)
  refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hρ_pos : 0 < logConcaveDensity U x := hU.2.2.2.1.logConcaveDensity_pos hU.1 x
  rw [Real.norm_eq_abs, abs_mul,
    wassersteinFlowOp_logConcaveDensity hU.1 hU.2.2.2.1 hU.2.2.1 hV_π.1 hV_π.2.2.2.1 hV_π.2.2.1 x,
    abs_mul, abs_of_pos hρ_pos]
  have hsq : (1 + ‖x‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 4) := by
    nlinarith [sq_nonneg (1 - ‖x‖ ^ 2), show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring]
  calc |Real.log (logConcaveDensity U x / logConcaveDensity V_π x)| *
          (logConcaveDensity U x * |-⟪∇ U x, ∇ V_π x - ∇ U x⟫_ℝ + (Δ V_π x - Δ U x)|)
      ≤ (C * (1 + ‖x‖ ^ 2)) * (logConcaveDensity U x * (K * (1 + ‖x‖ ^ 2))) :=
        mul_le_mul (hbound x)
          (mul_le_mul_of_nonneg_left (hwf x) hρ_pos.le) (by positivity) (by positivity)
    _ = C * K * (1 + ‖x‖ ^ 2) ^ 2 * logConcaveDensity U x := by ring
    _ ≤ C * K * (2 * (1 + ‖x‖ ^ 4)) * logConcaveDensity U x := by gcongr
    _ = (2 * C * K) * ((1 + ‖x‖ ^ 4) * logConcaveDensity U x) := by ring

/-- Integrability of $(\rho_{V_\pi} / \rho_U) f_{\mathrm{W}}(\rho_U)$ against Lebesgue measure
for `StrongLogConcaveSmoothPotential`. -/
theorem StrongLogConcaveSmoothPotential.integrable_density_div_mul_wassersteinFlowOp
    {U V_π : E → ℝ} {κ_U L_U α_π L_π : ℝ}
    (hU : StrongLogConcaveSmoothPotential U κ_U L_U)
    (hV_π : StrongLogConcaveSmoothPotential V_π α_π L_π) :
    Integrable (fun x : E ↦
      (logConcaveDensity V_π x / logConcaveDensity U x) *
        wassersteinFlowOp V_π (logConcaveDensity U) x) volume := by
  obtain ⟨K, hK_nn, hwf⟩ := abs_wassersteinFactor_le hU hV_π
  have hdom : Integrable (fun x : E ↦ K * ((1 + ‖x‖ ^ 2) * logConcaveDensity V_π x)) volume :=
    (integrable_one_add_norm_pow_mul_logConcaveDensity hV_π.1 hV_π.2.2.2.1 2).const_mul K
  have hmeas : AEStronglyMeasurable (fun x : E ↦
      (logConcaveDensity V_π x / logConcaveDensity U x) *
        wassersteinFlowOp V_π (logConcaveDensity U) x) volume :=
    (hV_π.2.2.2.1.continuous_logConcaveDensity.div hU.2.2.2.1.continuous_logConcaveDensity
      fun x ↦ (hU.2.2.2.1.logConcaveDensity_pos hU.1 x).ne').aestronglyMeasurable.mul
      (aesm_wassersteinFlowOp_logConcaveDensity hU.1 hU.2.2.2.1 hU.2.2.1
        hV_π.1 hV_π.2.2.2.1 hV_π.2.2.1)
  refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hρ_pos : 0 < logConcaveDensity U x := hU.2.2.2.1.logConcaveDensity_pos hU.1 x
  have hρπ_pos : 0 < logConcaveDensity V_π x := hV_π.2.2.2.1.logConcaveDensity_pos hV_π.1 x
  rw [wassersteinFlowOp_logConcaveDensity hU.1 hU.2.2.2.1 hU.2.2.1 hV_π.1 hV_π.2.2.2.1 hV_π.2.2.1 x]
  have hcancel :
      (logConcaveDensity V_π x / logConcaveDensity U x) *
          (logConcaveDensity U x * (-⟪∇ U x, ∇ V_π x - ∇ U x⟫_ℝ + (Δ V_π x - Δ U x))) =
        logConcaveDensity V_π x * (-⟪∇ U x, ∇ V_π x - ∇ U x⟫_ℝ + (Δ V_π x - Δ U x)) := by
    field_simp [hρ_pos.ne']
  rw [hcancel, Real.norm_eq_abs, abs_mul, abs_of_pos hρπ_pos]
  calc logConcaveDensity V_π x * |-⟪∇ U x, ∇ V_π x - ∇ U x⟫_ℝ + (Δ V_π x - Δ U x)|
      ≤ logConcaveDensity V_π x * (K * (1 + ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hwf x) hρπ_pos.le
    _ = K * ((1 + ‖x‖ ^ 2) * logConcaveDensity V_π x) := by ring

/-- Integrability of $(\log(\rho_U / \rho_{V_\pi}) - \rho_{V_\pi} / \rho_U)
f_{\mathrm{W}}(\rho_U)$ against Lebesgue measure for `StrongLogConcaveSmoothPotential`. -/
theorem StrongLogConcaveSmoothPotential.integrable_psi_mul_wassersteinFlowOp
    {U V_π : E → ℝ} {κ_U L_U α_π L_π : ℝ}
    (hU : StrongLogConcaveSmoothPotential U κ_U L_U)
    (hV_π : StrongLogConcaveSmoothPotential V_π α_π L_π) :
    Integrable (fun x : E ↦
      (Real.log (logConcaveDensity U x / logConcaveDensity V_π x) -
        logConcaveDensity V_π x / logConcaveDensity U x) *
        wassersteinFlowOp V_π (logConcaveDensity U) x) volume := by
  refine ((hU.integrable_log_density_div_mul_wassersteinFlowOp hV_π).sub
    (hU.integrable_density_div_mul_wassersteinFlowOp hV_π)).congr (ae_of_all _ fun _ ↦ ?_)
  dsimp only [Pi.sub_apply]
  ring

/-- Integrability of $\log(\rho_U / \rho_{V_\pi}) \|\rho_U \nabla (\log \rho_U + V_\pi)\|$
against Lebesgue measure for `StrongLogConcaveSmoothPotential`. -/
theorem StrongLogConcaveSmoothPotential.integrable_log_density_div_mul_norm_wassersteinFlux
    {U V_π : E → ℝ} {κ_U L_U α_π L_π : ℝ}
    (hU : StrongLogConcaveSmoothPotential U κ_U L_U)
    (hV_π : StrongLogConcaveSmoothPotential V_π α_π L_π) :
    Integrable (fun x : E ↦
      Real.log (logConcaveDensity U x / logConcaveDensity V_π x) *
        ‖logConcaveDensity U x •
          ∇ (fun z : E ↦ Real.log (logConcaveDensity U z) + V_π z) x‖) volume := by
  obtain ⟨C, hC_nn, hbound⟩ := abs_log_density_div_le_of_quad hU.1 hU.2.2.2.1 hV_π.1 hV_π.2.2.2.1
    hU.exists_quad_upper_bound hV_π.exists_quad_upper_bound
  obtain ⟨CU, hCU_nn, hCU⟩ := hU.exists_gradient_linear_bound
  obtain ⟨Cπ, hCπ_nn, hCπ⟩ := hV_π.exists_gradient_linear_bound
  have hdom : Integrable (fun x : E ↦
      (4 * C * (CU + Cπ)) * ((1 + ‖x‖ ^ 4) * logConcaveDensity U x)) volume :=
    (integrable_one_add_norm_pow_mul_logConcaveDensity hU.1 hU.2.2.2.1 4).const_mul
      (4 * C * (CU + Cπ))
  have hflux_eq : ∀ x : E, ‖logConcaveDensity U x •
      ∇ (fun z : E ↦ Real.log (logConcaveDensity U z) + V_π z) x‖ =
      logConcaveDensity U x * ‖∇ V_π x - ∇ U x‖ := by
    intro x
    rw [grad_log_density_add_eq hU.1 hU.2.2.2.1 hU.2.2.1 hV_π.1 hV_π.2.2.2.1 hV_π.2.2.1 x,
      norm_smul, Real.norm_of_nonneg (hU.2.2.2.1.logConcaveDensity_pos hU.1 x).le]
  have hmeas : AEStronglyMeasurable (fun x : E ↦
      Real.log (logConcaveDensity U x / logConcaveDensity V_π x) *
        ‖logConcaveDensity U x •
          ∇ (fun z : E ↦ Real.log (logConcaveDensity U z) + V_π z) x‖) volume := by
    simp_rw [hflux_eq]
    have hcont : Continuous (fun x : E ↦
        Real.log (logConcaveDensity U x / logConcaveDensity V_π x) *
          (logConcaveDensity U x * ‖∇ V_π x - ∇ U x‖)) :=
      ((hU.2.2.2.1.continuous_logConcaveDensity.div hV_π.2.2.2.1.continuous_logConcaveDensity
        fun x ↦ (hV_π.2.2.2.1.logConcaveDensity_pos hV_π.1 x).ne').log
        fun x ↦ (div_pos (hU.2.2.2.1.logConcaveDensity_pos hU.1 x)
          (hV_π.2.2.2.1.logConcaveDensity_pos hV_π.1 x)).ne').mul
        (hU.2.2.2.1.continuous_logConcaveDensity.mul
          (((hV_π.2.2.1.continuous_gradient (by norm_num)).sub
            (hU.2.2.1.continuous_gradient (by norm_num))).norm))
    exact hcont.aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hρ_pos : 0 < logConcaveDensity U x := hU.2.2.2.1.logConcaveDensity_pos hU.1 x
  rw [Real.norm_eq_abs, abs_mul, hflux_eq x,
    abs_of_nonneg (mul_nonneg hρ_pos.le (norm_nonneg _))]
  have hgrad_le : ‖∇ V_π x - ∇ U x‖ ≤ (CU + Cπ) * (1 + ‖x‖) := by
    have h := (norm_sub_le (∇ V_π x) (∇ U x)).trans (add_le_add (hCπ x) (hCU x))
    linarith
  have hpoly : (1 + ‖x‖ ^ 2) * (1 + ‖x‖) ≤ 4 * (1 + ‖x‖ ^ 4) := by
    have h1 : 1 + ‖x‖ ≤ 2 * (1 + ‖x‖ ^ 2) := by
      rcases le_total ‖x‖ 1 with hx | hx <;> nlinarith [sq_nonneg ‖x‖]
    have h2 : (1 + ‖x‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 4) := by
      nlinarith [sq_nonneg (1 - ‖x‖ ^ 2), show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring]
    nlinarith [sq_nonneg ‖x‖]
  calc |Real.log (logConcaveDensity U x / logConcaveDensity V_π x)| *
          (logConcaveDensity U x * ‖∇ V_π x - ∇ U x‖)
      ≤ (C * (1 + ‖x‖ ^ 2)) * (logConcaveDensity U x * ((CU + Cπ) * (1 + ‖x‖))) :=
        mul_le_mul (hbound x)
          (mul_le_mul_of_nonneg_left hgrad_le hρ_pos.le) (by positivity) (by positivity)
    _ = C * (CU + Cπ) * ((1 + ‖x‖ ^ 2) * (1 + ‖x‖)) * logConcaveDensity U x := by ring
    _ ≤ C * (CU + Cπ) * (4 * (1 + ‖x‖ ^ 4)) * logConcaveDensity U x := by gcongr
    _ = (4 * C * (CU + Cπ)) * ((1 + ‖x‖ ^ 4) * logConcaveDensity U x) := by ring

/-- Integrability of $(\log(\rho_U / \rho_{V_\pi}) - \rho_{V_\pi} / \rho_U)
\|\rho_U \nabla (\log \rho_U + V_\pi)\|$ against Lebesgue measure for
`StrongLogConcaveSmoothPotential`. -/
theorem StrongLogConcaveSmoothPotential.integrable_psi_mul_norm_wassersteinFlux
    {U V_π : E → ℝ} {κ_U L_U α_π L_π : ℝ}
    (hU : StrongLogConcaveSmoothPotential U κ_U L_U)
    (hV_π : StrongLogConcaveSmoothPotential V_π α_π L_π) :
    Integrable (fun x : E ↦
      (Real.log (logConcaveDensity U x / logConcaveDensity V_π x) -
        logConcaveDensity V_π x / logConcaveDensity U x) *
        ‖logConcaveDensity U x •
          ∇ (fun z : E ↦ Real.log (logConcaveDensity U z) + V_π z) x‖) volume := by
  obtain ⟨CU, hCU_nn, hCU⟩ := hU.exists_gradient_linear_bound
  obtain ⟨Cπ, hCπ_nn, hCπ⟩ := hV_π.exists_gradient_linear_bound
  have hflux_eq : ∀ x : E, ‖logConcaveDensity U x •
      ∇ (fun z : E ↦ Real.log (logConcaveDensity U z) + V_π z) x‖ =
      logConcaveDensity U x * ‖∇ V_π x - ∇ U x‖ := by
    intro x
    rw [grad_log_density_add_eq hU.1 hU.2.2.2.1 hU.2.2.1 hV_π.1 hV_π.2.2.2.1 hV_π.2.2.1 x,
      norm_smul, Real.norm_of_nonneg (hU.2.2.2.1.logConcaveDensity_pos hU.1 x).le]
  have h_part2 : Integrable (fun x : E ↦
      (logConcaveDensity V_π x / logConcaveDensity U x) *
        ‖logConcaveDensity U x •
          ∇ (fun z : E ↦ Real.log (logConcaveDensity U z) + V_π z) x‖) volume := by
    have hdom : Integrable (fun x : E ↦
        (2 * (CU + Cπ)) * ((1 + ‖x‖ ^ 2) * logConcaveDensity V_π x)) volume :=
      (integrable_one_add_norm_pow_mul_logConcaveDensity hV_π.1 hV_π.2.2.2.1 2).const_mul
        (2 * (CU + Cπ))
    have hmeas : AEStronglyMeasurable (fun x : E ↦
        (logConcaveDensity V_π x / logConcaveDensity U x) *
          ‖logConcaveDensity U x •
            ∇ (fun z : E ↦ Real.log (logConcaveDensity U z) + V_π z) x‖) volume := by
      simp_rw [hflux_eq]
      have hcont : Continuous (fun x : E ↦
          (logConcaveDensity V_π x / logConcaveDensity U x) *
            (logConcaveDensity U x * ‖∇ V_π x - ∇ U x‖)) :=
        (hV_π.2.2.2.1.continuous_logConcaveDensity.div hU.2.2.2.1.continuous_logConcaveDensity
          fun x ↦ (hU.2.2.2.1.logConcaveDensity_pos hU.1 x).ne').mul
          (hU.2.2.2.1.continuous_logConcaveDensity.mul
            (((hV_π.2.2.1.continuous_gradient (by norm_num)).sub
              (hU.2.2.1.continuous_gradient (by norm_num))).norm))
      exact hcont.aestronglyMeasurable
    refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
    have hρ_pos : 0 < logConcaveDensity U x := hU.2.2.2.1.logConcaveDensity_pos hU.1 x
    have hρπ_pos : 0 < logConcaveDensity V_π x := hV_π.2.2.2.1.logConcaveDensity_pos hV_π.1 x
    rw [hflux_eq x]
    have hcancel :
        (logConcaveDensity V_π x / logConcaveDensity U x) *
            (logConcaveDensity U x * ‖∇ V_π x - ∇ U x‖) =
          logConcaveDensity V_π x * ‖∇ V_π x - ∇ U x‖ := by
      field_simp [hρ_pos.ne']
    rw [hcancel, Real.norm_of_nonneg (mul_nonneg hρπ_pos.le (norm_nonneg _))]
    have hgrad_le : ‖∇ V_π x - ∇ U x‖ ≤ (CU + Cπ) * (1 + ‖x‖) := by
      have h := (norm_sub_le (∇ V_π x) (∇ U x)).trans (add_le_add (hCπ x) (hCU x))
      linarith
    have h1 : 1 + ‖x‖ ≤ 2 * (1 + ‖x‖ ^ 2) := by
      rcases le_total ‖x‖ 1 with hx | hx <;> nlinarith [sq_nonneg ‖x‖]
    calc logConcaveDensity V_π x * ‖∇ V_π x - ∇ U x‖
        ≤ logConcaveDensity V_π x * ((CU + Cπ) * (1 + ‖x‖)) :=
          mul_le_mul_of_nonneg_left hgrad_le hρπ_pos.le
      _ ≤ logConcaveDensity V_π x * ((CU + Cπ) * (2 * (1 + ‖x‖ ^ 2))) := by
          gcongr
      _ = (2 * (CU + Cπ)) * ((1 + ‖x‖ ^ 2) * logConcaveDensity V_π x) := by ring
  refine ((hU.integrable_log_density_div_mul_norm_wassersteinFlux hV_π).sub h_part2).congr
    (ae_of_all _ fun _ ↦ ?_)
  dsimp only [Pi.sub_apply]
  ring

/-- Finiteness of $\mathrm{KL}(\mu_U \| \mu_V) \ne \infty$ for `StrongLogConcaveSmoothPotential`. -/
theorem StrongLogConcaveSmoothPotential.klDiv_ne_top {U V : E → ℝ} {κ_U L_U α_V L_V : ℝ}
    (hU : StrongLogConcaveSmoothPotential U κ_U L_U)
    (hV : StrongLogConcaveSmoothPotential V α_V L_V) :
    InformationTheory.klDiv (logConcaveMeasure U) (logConcaveMeasure V) ≠ ⊤ :=
  klDiv_logConcaveMeasure_ne_top hU.1 hU.2.2.2.1 hV.1 hV.2.2.2.1
    hU.exists_quad_upper_bound hV.exists_quad_upper_bound

/-- Finiteness of $J(\mu_U, \mu_V) \ne \infty$ for `StrongLogConcaveSmoothPotential`. -/
theorem StrongLogConcaveSmoothPotential.jeffreysDiv_ne_top {U V : E → ℝ} {κ_U L_U α_V L_V : ℝ}
    (hU : StrongLogConcaveSmoothPotential U κ_U L_U)
    (hV : StrongLogConcaveSmoothPotential V α_V L_V) :
    InformationTheory.jeffreysDiv (logConcaveMeasure U) (logConcaveMeasure V) ≠ ⊤ :=
  jeffreysDiv_logConcaveMeasure_ne_top hU.1 hU.2.2.2.1 hV.1 hV.2.2.2.1
    hU.exists_quad_upper_bound hV.exists_quad_upper_bound

/-- Exact integral representation of $J(\mu_U, \mu_V)$ for `StrongLogConcaveSmoothPotential`. -/
theorem StrongLogConcaveSmoothPotential.toReal_jeffreysDiv {U V : E → ℝ} {κ_U L_U α_V L_V : ℝ}
    (hU : StrongLogConcaveSmoothPotential U κ_U L_U)
    (hV : StrongLogConcaveSmoothPotential V α_V L_V) :
    (InformationTheory.jeffreysDiv (logConcaveMeasure U) (logConcaveMeasure V)).toReal =
      ∫ x : E, (logConcaveDensity U x - logConcaveDensity V x) *
        Real.log (logConcaveDensity U x / logConcaveDensity V x) ∂volume :=
  jeffreysDiv_logConcaveMeasure hU.1 hU.2.2.2.1 hV.1 hV.2.2.2.1
    hU.exists_quad_upper_bound hV.exists_quad_upper_bound

end GrowthAndStaticIntegrability

end Papers.arxiv_2609_18118

end

end
