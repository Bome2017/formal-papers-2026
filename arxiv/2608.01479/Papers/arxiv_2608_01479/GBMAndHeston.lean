module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola F. Zaugg, Lech A. Grzelak, "The
   VIX-Derived Volatility Model: A VIX-first Joint SPX-VIX Framework", arXiv:2608.01479 (v1),
   https://arxiv.org/abs/2608.01479v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01479.Defs
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.StochasticFubini
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# GBM and Heston VDV Models

Formalizes the driftless GBM and Heston stochastic volatility realizations in the VIX-Derived
Volatility (VDV) framework (`arXiv:2608.01479v1`), including the repaired Heston formulas and
explicit compiling counterexamples at concrete parameters (`\kappa = 2, \theta = 0.04, \xi = 0.5,
\Theta = 30/365`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2608_01479.gbmCouplingConst`,
  `Papers.arxiv_2608_01479.gbm_unitAnsatz_inconsistency`,
  `Papers.arxiv_2608_01479.gbm_consistent_coupling`
* `Papers.arxiv_2608_01479.hestonB`, `Papers.arxiv_2608_01479.hestonCoupling`,
  `Papers.arxiv_2608_01479.heston_vix_sq_repaired`,
  `Papers.arxiv_2608_01479.heston_coupling_repaired`,
  `Papers.arxiv_2608_01479.heston_vix_ito_sde_repaired`
* `Papers.arxiv_2608_01479.erratum_heston_L612_Theta_sq`,
  `Papers.arxiv_2608_01479.erratum_heston_L614_coupling`,
  `Papers.arxiv_2608_01479.erratum_heston_L621_drift`,
  `Papers.arxiv_2608_01479.erratum_heston_L622_diffusion`

## Source correspondence

* `main_after_refactor.tex` (`arXiv:2608.01479v1`):
  Section 2.3 (`ex:gbm`, lines 400–426) and Section 2.7 (`sec:heston`, lines 602–623).

## Formalization Notes

* `sec:heston` (`L612`, `L614`, `L621`, `L622`): printed `Θ²(1-B)` vs `Θ θ (1-B)`, `Θ(1-1/B)`
  vs `θ(1-1/B)`, missing `B` factor in VIX drift and missing `√B` factor in VIX diffusion;
  disproved by `erratum_heston_L612_Theta_sq`, `erratum_heston_L614_coupling`,
  `erratum_heston_L621_drift`, and `erratum_heston_L622_diffusion`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace Papers.arxiv_2608_01479

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

section PrivateHelpers

private lemma integral_Ioc_nnvolume_eq_intervalIntegral {u t : ℝ≥0} (hut : u ≤ t) (f : ℝ → ℝ) :
    ∫ s in Ioc u t, f (s : ℝ) ∂nnvolume = ∫ s in (u : ℝ)..(t : ℝ), f s := by
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map
    (μ := nnvolume) f (Ioc (u : ℝ) (t : ℝ))
  rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr
    (by intro _ hx; exact u.coe_nonneg.trans hx.1.le), show ((↑) : ℝ≥0 → ℝ) ⁻¹'
      Ioc (u : ℝ) (t : ℝ) = Ioc u t by ext; simp] at hmap
  rw [← hmap, intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hut)]

private lemma intervalIntegral_exp_mul_sub {c a b : ℝ} (hc : c ≠ 0) :
    ∫ u in a..b, Real.exp (c * (u - a)) = (Real.exp (c * (b - a)) - 1) / c := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ c⁻¹ * Real.exp (c * (u - a)))
    (fun u _ ↦ ((by simpa using ((hasDerivAt_id u).sub_const a).const_mul c : HasDerivAt
      (fun x ↦ c * (x - a)) c u).exp.const_mul c⁻¹).congr_deriv (by field_simp))
    ((by fun_prop : Continuous _).intervalIntegrable a b), sub_self, mul_zero, Real.exp_zero]
  ring

private lemma integrable_prod_Ioc_of_norm_le [IsFiniteMeasure P] {a b : ℝ} {F : ℝ × Ω → ℝ}
    (hF : AEStronglyMeasurable F ((volume.restrict (Ioc a b)).prod P)) {C : ℝ}
    (hC : ∀ᵐ u ∂(volume.restrict (Ioc a b)), ∫⁻ ω, ‖F (u, ω)‖ₑ ∂P ≤ ENNReal.ofReal C) :
    Integrable F ((volume.restrict (Ioc a b)).prod P) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hF, ?_⟩; rw [HasFiniteIntegral, lintegral_prod _ hF.eNorm]
  refine (lintegral_mono_ae hC).trans_lt ?_
  rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private lemma condExp_forwardAvgVariance_affine [IsProbabilityMeasure P] {Θ : ℝ} (hΘ : 0 < Θ)
    (t : ℝ≥0) (v : ℝ≥0 → Ω → ℝ) (α β : ℝ → ℝ) (Z : Ω → ℝ)
    (hα : ContinuousOn α (Icc (t : ℝ) ((t : ℝ) + Θ)))
    (hβ : ContinuousOn β (Icc (t : ℝ) ((t : ℝ) + Θ))) (hZ_sm : StronglyMeasurable[ℱ t] Z)
    (hZ_int : Integrable Z P) (hv_int : Integrable (fun p : ℝ × Ω ↦ v p.1.toNNReal p.2)
      ((volume.restrict (Ioc (t : ℝ) ((t : ℝ) + Θ))).prod P))
    (hce : ∀ u ∈ Ioc (t : ℝ) ((t : ℝ) + Θ),
      P[v u.toNNReal | ℱ t] =ᵐ[P] fun ω ↦ α u + β u * Z ω) :
    P[forwardAvgVariance Θ v t | ℱ t] =ᵐ[P] fun ω ↦ Θ⁻¹ *
      ((∫ u in (t : ℝ)..((t : ℝ) + Θ), α u) + (∫ u in (t : ℝ)..((t : ℝ) + Θ), β u) * Z ω) := by
  let μt := volume.restrict (Ioc (t : ℝ) ((t : ℝ) + Θ))
  have : IsFiniteMeasure μt :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let F : ℝ × Ω → ℝ := fun p ↦ v p.1.toNNReal p.2
  have hle : (t : ℝ) ≤ (t : ℝ) + Θ := le_add_of_nonneg_right hΘ.le
  have hfav : forwardAvgVariance Θ v t = fun ω ↦ Θ⁻¹ * ∫ u, F (u, ω) ∂μt := by
    ext ω; rw [forwardAvgVariance_apply, intervalIntegral.integral_of_le hle]
  let Iα := ∫ u in (t : ℝ)..((t : ℝ) + Θ), α u; let Iβ := ∫ u in (t : ℝ)..((t : ℝ) + Θ), β u
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t)
    (hfav ▸ hv_int.integral_prod_right.const_mul Θ⁻¹) (fun _ _ _ ↦ (((integrable_const Iα).add
      (hZ_int.const_mul Iβ)).const_mul Θ⁻¹).integrableOn) (fun s hs _ ↦ ?_)
    ((stronglyMeasurable_const.add
      (hZ_sm.const_mul Iβ)).const_mul Θ⁻¹).aestronglyMeasurable).symm
  have hFA := hv_int.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := s)))
  have hslice : ∀ᵐ u ∂μt, ∫ ω in s, F (u, ω) ∂P = α u * P.real s + β u * ∫ ω in s, Z ω ∂P := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hv_int.prod_right_ae] with u hu hu_int
    rw [show ∫ ω in s, F (u, ω) ∂P = ∫ ω in s, v u.toNNReal ω ∂P from rfl, ← setIntegral_condExp
      (ℱ.le t) hu_int hs, setIntegral_congr_ae (ℱ.le t _ hs) ((hce u hu).mono fun _ h _ ↦ h),
      integral_add (integrable_const _).integrableOn (hZ_int.const_mul _).integrableOn,
      setIntegral_const, smul_eq_mul, integral_const_mul]; ring
  rw [hfav]; dsimp only [μt]; rw [integral_const_mul, integral_const_mul,
    (integral_prod_symm F hFA).symm.trans (integral_prod F hFA), integral_congr_ae hslice]
  congr 1; simp only [Pi.add_apply]; rw [integral_add (integrable_const _).integrableOn
    (hZ_int.const_mul _).integrableOn, setIntegral_const, smul_eq_mul, integral_const_mul]
  simp only [Iα, Iβ]; rw [← intervalIntegral.integral_of_le hle, intervalIntegral.integral_add
    ((hα.intervalIntegrable_of_Icc hle).mul_const _)
    ((hβ.intervalIntegrable_of_Icc hle).mul_const _), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const]; ring

private lemma isItoProcess_congr_drift_diff {X μ μ' σ σ' : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ σ) (hμ'_pred : IsStronglyPredictable ℱ μ')
    (hσ'_pred : IsStronglyPredictable ℱ σ') (hμ_eq : μ' ≡ᵐ[P] μ) (hσ_eq : σ' ≡ᵐ[P] σ) :
    IsItoProcess ℱ W P X μ' σ' := by
  have hW := hX.isFilteredPreBrownian
  refine ⟨hW, hX.ae_continuous_W, hX.isStronglyPredictable_X, hX.ae_continuous_X, hμ'_pred,
    hX.ae_integrableOn_drift.mp (hμ_eq.mono fun _ heq hi T ↦ (hi T).congr_fun
      (fun s _ ↦ (heq s).symm) measurableSet_Ioc), hX.locallyBrownianIntegrable_diff.congr
      hσ'_pred (hσ_eq.mono fun _ hω T ↦ .of_forall fun s ↦ (hω s).symm), ?_⟩
  filter_upwards [hX.eq_indist, hμ_eq, hW.localItoIntegral_congr_indist hX.ae_continuous_W
    hX.locallyBrownianIntegrable_diff hσ'_pred fun _ ↦ hσ_eq.mono fun _ hω ↦ .of_forall
      fun s ↦ (hω s).symm] with ω hXω hμω hlocω t
  rw [hXω t, setIntegral_congr_fun measurableSet_Ioc (fun s _ ↦ hμω s), hlocω t]

end PrivateHelpers

/-! ### 1. VIX as Geometric Brownian Motion (Section 2.3) -/

section GBMModel

/-- Scaling constant `c = \sigma^2 \Theta / (\exp(\sigma^2 \Theta) - 1)` for `\psi(x) = c x^2`. -/
def gbmCouplingConst (σ Θ : ℝ) : ℝ := σ ^ 2 * Θ / (Real.exp (σ ^ 2 * Θ) - 1)
/-- Function-level unfolding of `gbmCouplingConst`. -/
lemma gbmCouplingConst_def :
    gbmCouplingConst = fun σ Θ : ℝ ↦ σ ^ 2 * Θ / (Real.exp (σ ^ 2 * Θ) - 1) := by rfl
/-- Pointwise evaluation of `gbmCouplingConst`. -/
@[simp, grind =] lemma gbmCouplingConst_apply (σ Θ : ℝ) :
    gbmCouplingConst σ Θ = σ ^ 2 * Θ / (Real.exp (σ ^ 2 * Θ) - 1) := by rfl
/-- Positivity of `gbmCouplingConst` for `\sigma \ne 0` and `\Theta > 0`. -/
lemma gbmCouplingConst_pos {σ Θ : ℝ} (hσ : σ ≠ 0) (hΘ : 0 < Θ) : 0 < gbmCouplingConst σ Θ :=
  have hy := mul_pos (sq_pos_of_ne_zero hσ) hΘ
  div_pos hy (sub_pos.mpr (Real.one_lt_exp_iff.mpr hy))
/-- Strict upper bound `gbmCouplingConst \sigma \Theta < 1` for `\sigma \ne 0`, `\Theta > 0`. -/
lemma gbmCouplingConst_lt_one {σ Θ : ℝ} (hσ : σ ≠ 0) (hΘ : 0 < Θ) : gbmCouplingConst σ Θ < 1 := by
  have hy := mul_pos (sq_pos_of_ne_zero hσ) hΘ
  rw [gbmCouplingConst_apply, div_lt_one (sub_pos.mpr (Real.one_lt_exp_iff.mpr hy))]
  linarith [Real.add_one_lt_exp hy.ne']

/-- Conditional second moment of a driftless GBM for `t \le u`. -/
theorem gbm_condExp_sq_le (hW : IsFilteredPreBrownianReal ℱ W P) (X₀ σ : ℝ) {t u : ℝ≥0}
    (htu : t ≤ u) : P[fun ω ↦ geometricBrownianMotion X₀ 0 σ W u ω ^ 2 | ℱ t] =ᵐ[P] fun ω ↦
      Real.exp (σ ^ 2 * ((u : ℝ) - t)) * geometricBrownianMotion X₀ 0 σ W t ω ^ 2 := by
  simpa only [Real.rpow_two, mul_zero, zero_add, sub_self, mul_one, show (2 : ℝ) *
    ((2 : ℝ) - 1) * σ ^ 2 / 2 = σ ^ 2 by ring] using
    hW.condExp_rpow_geometricBrownianMotion X₀ 0 σ 2 htu

/-- Conditional second moment of a driftless GBM with increment `\Delta \ge 0`. -/
theorem gbm_condExp_sq (hW : IsFilteredPreBrownianReal ℱ W P) (X₀ σ : ℝ) (t Δ : ℝ≥0) :
    P[fun ω ↦ geometricBrownianMotion X₀ 0 σ W (t + Δ) ω ^ 2 | ℱ t] =ᵐ[P]
      fun ω ↦ Real.exp (σ ^ 2 * (Δ : ℝ)) * geometricBrownianMotion X₀ 0 σ W t ω ^ 2 := by
  simpa only [NNReal.coe_add, add_sub_cancel_left] using gbm_condExp_sq_le hW X₀ σ le_self_add

private lemma integrable_gbm_sq_prod (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (X₀ σ : ℝ) (t : ℝ≥0) (Θ : ℝ) :
    Integrable (fun p : ℝ × Ω ↦ geometricBrownianMotion X₀ 0 σ W p.1.toNNReal p.2 ^ 2)
      ((volume.restrict (Ioc (t : ℝ) ((t : ℝ) + Θ))).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨X', hX'_pred, hX'_ind⟩ := (hW.adapted.stronglyAdapted_geometricBrownianMotion X₀ 0 σ)
    |>.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous (hc.mono fun _ hcω ↦ by
      simp_rw [geometricBrownianMotion_def]; exact (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul NNReal.continuous_coe).add
          (continuous_const.mul hcω)))).isLeftContinuous)
  refine integrable_prod_Ioc_of_norm_le ((((hX'_pred.mono ℱ.predictable_le_prod).comp_measurable
    (continuous_real_toNNReal.measurable.prodMap measurable_id)).pow 2).aestronglyMeasurable.congr
    ((Measure.quasiMeasurePreserving_snd.ae hX'_ind).mono fun ⟨u, ω⟩ hω ↦
      congrArg (· ^ 2) (hω u.toNNReal))) (C := X₀ ^ 2 * Real.exp (σ ^ 2 * ((t : ℝ) + Θ))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have h1 := hW.toIsPreBrownianReal.integrable_rpow_geometricBrownianMotion X₀ 0 σ 2 u.toNNReal
  have h2 := hW.toIsPreBrownianReal.integral_rpow_geometricBrownianMotion X₀ 0 σ 2 u.toNNReal
  simp only [Real.rpow_two, mul_zero, zero_add,
    show (2 : ℝ) * ((2 : ℝ) - 1) * σ ^ 2 / 2 = σ ^ 2 by ring] at h1 h2
  simp_rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun _ ↦ sq_nonneg _), h2]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((Real.coe_toNNReal u (t.coe_nonneg.trans hu.1.le)).symm ▸ hu.2)
      (sq_nonneg σ))) (sq_nonneg X₀))

/-- Conditional expectation of the unit-ansatz forward average variance for GBM. -/
theorem gbm_unitAnsatz_inconsistency (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (X₀ : ℝ) {σ Θ : ℝ} (hσ : σ ≠ 0) (hΘ : 0 < Θ)
    (t : ℝ≥0) :
    P[forwardAvgVariance Θ (fun u ω ↦ geometricBrownianMotion X₀ 0 σ W u ω ^ 2) t | ℱ t] =ᵐ[P]
      fun ω ↦ ((Real.exp (σ ^ 2 * Θ) - 1) / (σ ^ 2 * Θ)) *
        geometricBrownianMotion X₀ 0 σ W t ω ^ 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X := geometricBrownianMotion X₀ 0 σ W; let β : ℝ → ℝ := fun u ↦ Real.exp (σ ^ 2 * (u - t))
  have hIβ : ∫ u in (t : ℝ)..((t : ℝ) + Θ), β u = (Real.exp (σ ^ 2 * Θ) - 1) / σ ^ 2 := by
    simpa only [β, add_sub_cancel_left] using
      intervalIntegral_exp_mul_sub (sq_pos_of_ne_zero hσ).ne' (a := (t : ℝ)) (b := (t : ℝ) + Θ)
  filter_upwards [condExp_forwardAvgVariance_affine hΘ t (fun u ω ↦ X u ω ^ 2) (fun _ ↦ 0) β
    (fun ω ↦ X t ω ^ 2) continuousOn_const (by fun_prop : Continuous β).continuousOn
    ((hW.adapted.stronglyAdapted_geometricBrownianMotion X₀ 0 σ t).pow 2)
    (by simpa only [Real.rpow_two] using
      hW.toIsPreBrownianReal.integrable_rpow_geometricBrownianMotion X₀ 0 σ 2 t)
    (integrable_gbm_sq_prod hW hc X₀ σ t Θ) fun u hu ↦ by
      have hu0 := t.coe_nonneg.trans hu.1.le
      filter_upwards [gbm_condExp_sq_le hW X₀ σ (NNReal.coe_le_coe.mp
        (by rw [Real.coe_toNNReal u hu0]; exact hu.1.le : (t : ℝ) ≤ u.toNNReal))] with ω hω
      simpa only [zero_add, β, Real.coe_toNNReal u hu0] using hω] with ω hω
  rw [hω, intervalIntegral.integral_zero, zero_add, hIβ]; ring

/-- Non-consistency of `\psi(x) = x^2` under a nondegenerate driftless GBM. -/
theorem gbm_unitAnsatz_not_consistent (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {X₀ σ Θ : ℝ} (hX₀ : X₀ ≠ 0) (hσ : σ ≠ 0)
    (hΘ : 0 < Θ) (t₀ : ℝ≥0) :
    ¬ IsConsistentVDV ℱ P t₀ Θ (geometricBrownianMotion X₀ 0 σ W) (fun _ x ↦ x ^ 2) := by
  intro hcon; have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨ω, hω⟩ := (((isConsistentVDV_iff.mp hcon).2 t₀ le_rfl).trans
    (gbm_unitAnsatz_inconsistency hW hc X₀ hσ hΘ t₀)).exists
  have hX_ne : geometricBrownianMotion X₀ 0 σ W t₀ ω ≠ 0 :=
    by rw [geometricBrownianMotion_def]; exact mul_ne_zero hX₀ (Real.exp_pos _).ne'
  have hy := mul_pos (sq_pos_of_ne_zero hσ) hΘ
  have hgt : 1 < (Real.exp (σ ^ 2 * Θ) - 1) / (σ ^ 2 * Θ) :=
    (one_lt_div hy).mpr (by linarith [Real.add_one_lt_exp hy.ne'])
  have h1 : (1 : ℝ) * geometricBrownianMotion X₀ 0 σ W t₀ ω ^ 2 = ((Real.exp (σ ^ 2 * Θ) - 1) /
      (σ ^ 2 * Θ)) * geometricBrownianMotion X₀ 0 σ W t₀ ω ^ 2 := by dsimp only at hω; linarith
  linarith [mul_right_cancel₀ (pow_ne_zero 2 hX_ne) h1]

/-- Backward consistency identity for `\psi(x) = gbmCouplingConst \sigma \Theta \cdot x^2`. -/
theorem gbm_backward_identity {σ Θ : ℝ} (hσ : σ ≠ 0) (hΘ : 0 < Θ) (x : ℝ) :
    gbmCouplingConst σ Θ * x ^ 2 =
      (gbmCouplingConst σ Θ * Real.exp (σ ^ 2 * Θ)) * x ^ 2 - Θ * (σ ^ 2 * x ^ 2) := by
  have hden : Real.exp (σ ^ 2 * Θ) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (sq_pos_of_ne_zero hσ) hΘ))).ne'
  rw [gbmCouplingConst_apply]; field_simp; ring

/-- Consistency and backward equation for `\psi(x) = gbmCouplingConst \sigma \Theta \cdot x^2`
on a driftless GBM. -/
theorem gbm_consistent_coupling (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (X₀ : ℝ) {σ Θ : ℝ} (hσ : σ ≠ 0) (hΘ : 0 < Θ)
    (t₀ : ℝ≥0) :
    IsConsistentVDV ℱ P t₀ Θ (geometricBrownianMotion X₀ 0 σ W)
      (fun _ x ↦ gbmCouplingConst σ Θ * x ^ 2) ∧
    ∀ x : ℝ, gbmCouplingConst σ Θ * x ^ 2 =
      (gbmCouplingConst σ Θ * Real.exp (σ ^ 2 * Θ)) * x ^ 2 - Θ * (σ ^ 2 * x ^ 2) := by
  refine ⟨isConsistentVDV_iff.mpr ⟨hΘ, fun t _ ↦ ?_⟩, fun x ↦ gbm_backward_identity hσ hΘ x⟩
  let c := gbmCouplingConst σ Θ
  rw [show forwardAvgVariance Θ (fun u ω ↦ c * geometricBrownianMotion X₀ 0 σ W u ω ^ 2) t =
      c • forwardAvgVariance Θ (fun u ω ↦ geometricBrownianMotion X₀ 0 σ W u ω ^ 2) t by
    ext ω; simp only [forwardAvgVariance_apply, Pi.smul_apply, smul_eq_mul,
      intervalIntegral.integral_const_mul]; ring]
  filter_upwards [condExp_smul (𝕜 := ℝ) c (forwardAvgVariance Θ
    (fun u ω ↦ geometricBrownianMotion X₀ 0 σ W u ω ^ 2) t) (ℱ t),
    gbm_unitAnsatz_inconsistency hW hc X₀ hσ hΘ t] with ω hsmul hce
  have hden : Real.exp (σ ^ 2 * Θ) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (sq_pos_of_ne_zero hσ) hΘ))).ne'
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hce]; dsimp only [c]; rw [gbmCouplingConst_apply]
  field_simp

end GBMModel

/-! ### 2. Heston Model in VDV Framework (Section 2.7, Repaired) -/

section HestonModel

/-- Heston average-variance factor `B = (1 - \exp(-\Theta \kappa)) / (\Theta \kappa)`. -/
def hestonB (κ Θ : ℝ) : ℝ := (1 - Real.exp (-(Θ * κ))) / (Θ * κ)
/-- Function-level unfolding of `hestonB`. -/
lemma hestonB_def : hestonB = fun κ Θ : ℝ ↦ (1 - Real.exp (-(Θ * κ))) / (Θ * κ) := by rfl
/-- Pointwise evaluation of `hestonB`. -/
@[simp, grind =] lemma hestonB_apply (κ Θ : ℝ) :
    hestonB κ Θ = (1 - Real.exp (-(Θ * κ))) / (Θ * κ) := by rfl
/-- Positivity of `hestonB` for `\kappa > 0` and `\Theta > 0`. -/
lemma hestonB_pos {κ Θ : ℝ} (hκ : 0 < κ) (hΘ : 0 < Θ) : 0 < hestonB κ Θ :=
  have hy := mul_pos hΘ hκ
  div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy))) hy
/-- Strict upper bound `hestonB \kappa \Theta < 1` for `\kappa > 0` and `\Theta > 0`. -/
lemma hestonB_lt_one {κ Θ : ℝ} (hκ : 0 < κ) (hΘ : 0 < Θ) : hestonB κ Θ < 1 := by
  have hy := mul_pos hΘ hκ; rw [hestonB_apply, div_lt_one hy]
  linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hy.ne')]

/-- Repaired Heston VDV coupling function `\psi(x) = x^2 / B + \theta (1 - 1 / B)`. -/
def hestonCoupling (κ θ Θ x : ℝ) : ℝ := x ^ 2 / hestonB κ Θ + θ * (1 - 1 / hestonB κ Θ)
/-- Function-level unfolding of `hestonCoupling`. -/
lemma hestonCoupling_def : hestonCoupling =
    fun κ θ Θ x : ℝ ↦ x ^ 2 / hestonB κ Θ + θ * (1 - 1 / hestonB κ Θ) := by rfl
/-- Pointwise evaluation of `hestonCoupling` in terms of `hestonB`. -/
lemma hestonCoupling_eq (κ θ Θ x : ℝ) :
    hestonCoupling κ θ Θ x = x ^ 2 / hestonB κ Θ + θ * (1 - 1 / hestonB κ Θ) := by rfl
/-- Expanded pointwise evaluation of `hestonCoupling`. -/
@[simp, grind =] lemma hestonCoupling_apply (κ θ Θ x : ℝ) :
    hestonCoupling κ θ Θ x = x ^ 2 / ((1 - Real.exp (-(Θ * κ))) / (Θ * κ)) +
      θ * (1 - Θ * κ / (1 - Real.exp (-(Θ * κ)))) := by
  rw [hestonCoupling, hestonB, one_div_div]

private lemma brownianIntegrable_of_exp_mul {κ : ℝ} {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H)
    (hH_exp : BrownianIntegrable ℱ P (fun s ω ↦ Real.exp (κ * (s : ℝ)) * H s ω)) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hH_pred, fun T ↦ ?_⟩; let C := max 1 (Real.exp (-κ * (T : ℝ)))
  have htime : ∀ᵐ s ∂(Measure.comap NNReal.toReal (volume.restrict (Ioc 0 (T : ℝ)))), s ≤ T :=
    NNReal.comap_volume_restrict_Ioc T ▸ (ae_restrict_mem measurableSet_Ioc).mono fun _ h ↦ h.2
  refine ((hH_exp.memLp T).norm.const_mul C).mono'
    (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (Measure.quasiMeasurePreserving_fst.ae htime |>.mono fun ⟨s, ω⟩ hs ↦ ?_)
  have hexp_le : Real.exp (-κ * (s : ℝ)) ≤ C := by
    by_cases hκ : 0 ≤ κ
    · exact (Real.exp_le_one_iff.mpr (by nlinarith [s.coe_nonneg])).trans (le_max_left _ _)
    · exact (Real.exp_le_exp.mpr
        (by nlinarith [NNReal.coe_le_coe.mpr hs])).trans (le_max_right _ _)
  change |H s ω| ≤ C * |Real.exp (κ * (s : ℝ)) * H s ω|
  conv_lhs => rw [show H s ω = Real.exp (-κ * (s : ℝ)) * (Real.exp (κ * (s : ℝ)) * H s ω) by
    rw [← mul_assoc, ← Real.exp_add]; simp]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)

private lemma heston_integratingFactor_ito {v : ℝ≥0 → Ω → ℝ} {κ θ ξ : ℝ}
    (hv : IsItoProcess ℱ W P v (fun s ω ↦ κ * (θ - v s ω)) (fun s ω ↦ ξ * Real.sqrt (v s ω)))
    (hH_exp : BrownianIntegrable ℱ P
      (fun s ω ↦ Real.exp (κ * (s : ℝ)) * (ξ * Real.sqrt (v s ω)))) (t : ℝ≥0) :
    (fun ω ↦ Real.exp (κ * (t : ℝ)) * (v t ω - θ)) =ᵐ[P] fun ω ↦ (v 0 ω - θ) +
      hv.isFilteredPreBrownian.itoIntegral
        (fun s ω' ↦ Real.exp (κ * (s : ℝ)) * (ξ * Real.sqrt (v s ω'))) t ω := by
  have hW := hv.isFilteredPreBrownian; have hcW := hv.ae_continuous_W
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ ξ * Real.sqrt (v s ω)
  let H_exp : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.exp (κ * (s : ℝ)) * H s ω
  let w : ℝ≥0 → ℝ := fun s ↦ κ * Real.exp (κ * (s : ℝ))
  have hH := brownianIntegrable_of_exp_mul
    hv.locallyBrownianIntegrable_diff.isStronglyPredictable hH_exp
  have hw_bd : ∃ C, ∀ s ∈ Ioc (0 : ℝ≥0) t, |w s| ≤ C :=
    ⟨|κ| * max 1 (Real.exp (κ * (t : ℝ))), fun s hs ↦ by
      dsimp only [w]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg κ)
      by_cases hκ : 0 ≤ κ
      · exact (Real.exp_le_exp.mpr
          (by nlinarith [NNReal.coe_le_coe.mpr hs.2])).trans (le_max_right _ _)
      · exact (Real.exp_le_one_iff.mpr (by nlinarith [s.coe_nonneg])).trans (le_max_left _ _)⟩
  have hfub := hW.weighted_stochastic_fubini_Ioc_ae_eq hcW hH (zero_le : (0 : ℝ≥0) ≤ t)
    (by fun_prop : Continuous w).aestronglyMeasurable hw_bd
  let K_uncut : ℝ≥0 → Ω → ℝ :=
    (fun u ω ↦ Real.exp (κ * (t : ℝ)) * H u ω) + (fun u ω ↦ (-1) * H_exp u ω)
  have hK_bi := (hH.const_mul (Real.exp (κ * (t : ℝ)))).add (hH_exp.const_mul (-1))
  let K_cut : ℝ≥0 → Ω → ℝ := fun u ω ↦ if u ≤ t then K_uncut u ω else 0
  have hsm := hK_bi.isStronglyPredictable.measurable.isStronglyPredictable_ite_zero
    (measurableSet_Iic (a := t))
  have hK_cut_bi : BrownianIntegrable ℱ P K_cut := ⟨hsm, fun T ↦ (hK_bi.memLp T).norm.mono'
    (hsm.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ by
      dsimp only [Function.uncurry, K_cut]; split_ifs <;> [exact le_rfl; simp])⟩
  let K_tail : ℝ≥0 → Ω → ℝ :=
    fun u ω ↦ (if u ∈ Ioc 0 t then ∫ s in Ioc u t, w s ∂nnvolume else 0) * H u ω
  have hK_tail_eq : K_tail = fun u ω ↦ if u ∈ Ioc 0 t then K_uncut u ω else 0 := by
    ext u ω; dsimp only [K_tail, K_uncut, Pi.add_apply, H_exp]; by_cases hu : u ∈ Ioc 0 t
    · have htail : ∫ s in Ioc u t, w s ∂nnvolume = Real.exp (κ * (t : ℝ)) - Real.exp (κ * u) :=
        (integral_Ioc_nnvolume_eq_intervalIntegral hu.2 (fun x ↦ κ * Real.exp (κ * x))).trans
          (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.exp (κ * s))
            (fun s _ ↦ by simpa [mul_comm] using ((hasDerivAt_id s).const_mul κ).exp)
            ((by fun_prop : Continuous _).intervalIntegrable u t))
      simp only [hu, ↓reduceIte, htail]; ring
    · simp only [hu, ↓reduceIte, zero_mul]
  have hcongr := hW.itoIntegral_congr_indist hcW hK_cut_bi (hK_tail_eq ▸
    hK_bi.isStronglyPredictable.measurable.isStronglyPredictable_ite_zero measurableSet_Ioc)
    fun T ↦ by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (timeMeasure_def T ▸ ae_restrict_mem measurableSet_Ioc)] with ⟨u, ω⟩ hu
      change K_cut u ω = K_tail u ω; rw [hK_tail_eq]; dsimp only [K_cut]
      simp [show u ∈ Ioc 0 t ↔ u ≤ t from ⟨(·.2), (⟨hu.1, ·⟩)⟩]
  have hcut_ae : hW.itoIntegral K_cut t =ᵐ[P]
      fun ω ↦ Real.exp (κ * (t : ℝ)) * hW.itoIntegral H t ω - hW.itoIntegral H_exp t ω := by
    filter_upwards [(hW.itoIntegral_indicator_Iic_indist hcW hK_bi t).ae_eq_eval t,
      (hW.itoIntegral_add_indist hcW (hH.const_mul _) (hH_exp.const_mul (-1))).ae_eq_eval t,
      (hW.itoIntegral_const_mul_indist hcW hH (Real.exp (κ * (t : ℝ)))).ae_eq_eval t,
      (hW.itoIntegral_const_mul_indist hcW hH_exp (-1)).ae_eq_eval t] with ω h1 h2 h3 h4
    have h1' : hW.itoIntegral K_cut t ω = hW.itoIntegral K_uncut (t ⊓ t) ω := h1
    rw [min_self] at h1'; rw [h1', h2, Pi.add_apply, Pi.add_apply, h3, h4]; ring
  filter_upwards [hfub, hcongr.ae_eq_eval t, hcut_ae, hW.itoIntegral_zero_ae_eq hcW hH,
    hv.ae_continuous_X, hW.ae_continuous_itoIntegral hcW hH,
    hW.localItoIntegral_eq_itoIntegral_indist hcW hH, hv.eq_indist]
    with ω hfubω hconω hcutω hM0 hc_v hc_M hlocω hvω
  let g : ℝ → ℝ := fun r ↦ κ * (θ - v r.toNNReal ω)
  let G : ℝ → ℝ := fun s ↦ v 0 ω - θ + ∫ r in (0 : ℝ)..s, g r
  let M : ℝ → ℝ := fun s ↦ hW.itoIntegral H s.toNNReal ω
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_const.sub (hc_v.comp continuous_real_toNNReal))
  have hA_eq (s : ℝ≥0) :
      ∫ r in Ioc 0 s, κ * (θ - v r ω) ∂nnvolume = ∫ r in (0 : ℝ)..(s : ℝ), g r := by
    simpa [g] using integral_Ioc_nnvolume_eq_intervalIntegral (zero_le : 0 ≤ s) g
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ Real.exp (κ * s) * G s) (f' := fun s ↦ -(κ * Real.exp (κ * s) * M s))
    (fun s hs ↦ by
      rw [uIcc_of_le t.coe_nonneg] at hs; have hvs := hvω s.toNNReal
      rw [hlocω s.toNNReal, hA_eq, Real.coe_toNNReal s hs.1] at hvs
      have hgs : g s = -κ * (G s + M s) := by dsimp only [g, G, M]; rw [hvs]; ring
      exact ((by simpa using ((hasDerivAt_id s).const_mul κ).exp : HasDerivAt
        (fun x ↦ Real.exp (κ * x)) (Real.exp (κ * s) * κ) s).mul
        ((intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
          (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).const_add _))
        |>.congr_deriv (by rw [hgs]; ring))
    ((by fun_prop : Continuous fun s ↦ -(κ * Real.exp (κ * s) * M s)).intervalIntegrable 0 t)
  simp only [intervalIntegral.integral_neg, mul_zero, Real.exp_zero, one_mul,
    intervalIntegral.integral_same, add_zero, G] at hibp
  have hvt := hvω t; rw [hlocω t, hA_eq] at hvt
  have hM_real : ∫ s in Ioc 0 t, w s * hW.itoIntegral H s ω ∂nnvolume =
      ∫ s in (0 : ℝ)..(t : ℝ), κ * Real.exp (κ * s) * M s := by
    simpa [w, M, Real.toNNReal_coe] using integral_Ioc_nnvolume_eq_intervalIntegral
      (zero_le : 0 ≤ t) (fun s ↦ κ * Real.exp (κ * s) * M s)
  rw [← hM_real, ← setIntegral_congr_fun measurableSet_Ioc (fun s _ ↦ show w s * (hW.itoIntegral
    H s ω - hW.itoIntegral H 0 ω) = w s * hW.itoIntegral H s ω by
      rw [show hW.itoIntegral H 0 ω = 0 from hM0, sub_zero]), hfubω, ← hconω, hcutω] at hibp
  linear_combination Real.exp (κ * (t : ℝ)) * hvt - hibp

/-- Conditional expectation of the Heston variance process. -/
theorem heston_variance_condExp {v : ℝ≥0 → Ω → ℝ} {κ θ ξ : ℝ}
    (hv : IsItoProcess ℱ W P v (fun s ω ↦ κ * (θ - v s ω)) (fun s ω ↦ ξ * Real.sqrt (v s ω)))
    (hv0 : Integrable (v 0) P) (hH_exp : BrownianIntegrable ℱ P
      (fun s ω ↦ Real.exp (κ * (s : ℝ)) * (ξ * Real.sqrt (v s ω)))) {t u : ℝ≥0} (htu : t ≤ u) :
    P[v u | ℱ t] =ᵐ[P] fun ω ↦ θ + (v t ω - θ) * Real.exp (-κ * ((u : ℝ) - t)) := by
  have hW := hv.isFilteredPreBrownian; have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H_exp : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.exp (κ * (s : ℝ)) * (ξ * Real.sqrt (v s ω))
  have hM := hW.martingale_itoIntegral hv.ae_continuous_W hH_exp
  have hv0_sm : StronglyMeasurable[ℱ t] (fun ω ↦ v 0 ω - θ) :=
    ((hv.isStronglyPredictable_X.stronglyAdapted 0).mono (ℱ.mono bot_le)).sub
      stronglyMeasurable_const
  have hv0_int : Integrable (fun ω ↦ v 0 ω - θ) P := hv0.sub (integrable_const θ)
  have he_u := heston_integratingFactor_ito hv hH_exp u
  have hce_factor : P[fun ω ↦ Real.exp (κ * (u : ℝ)) * (v u ω - θ) | ℱ t] =ᵐ[P]
      fun ω ↦ Real.exp (κ * (t : ℝ)) * (v t ω - θ) := by
    filter_upwards [condExp_congr_ae he_u, condExp_add hv0_int (hM.integrable u) (ℱ t),
      hM.condExp_ae_eq htu, heston_integratingFactor_ito hv hH_exp t] with ω h1 h2 h3 h4
    rw [condExp_of_stronglyMeasurable (ℱ.le t) hv0_sm hv0_int] at h2
    exact (h1.trans h2).trans (by dsimp only [Pi.add_apply]; rw [h3, ← h4])
  let f1 : Ω → ℝ := fun ω ↦ Real.exp (-κ * (u : ℝ)) * (Real.exp (κ * (u : ℝ)) * (v u ω - θ))
  have hf1_int : Integrable f1 P := ((hv0_int.add (hM.integrable u)).congr he_u.symm).const_mul _
  rw [show v u = f1 + (fun _ ↦ θ) by
    ext ω; dsimp only [Pi.add_apply, f1]; rw [← mul_assoc, ← Real.exp_add]; simp]
  filter_upwards [condExp_add hf1_int (integrable_const θ) (ℱ t), condExp_smul (𝕜 := ℝ)
    (Real.exp (-κ * (u : ℝ))) (fun ω ↦ Real.exp (κ * (u : ℝ)) * (v u ω - θ)) (ℱ t),
    hce_factor] with ω hadd hsmul hfac
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul
  rw [hadd, show f1 = Real.exp (-κ * (u : ℝ)) • fun ω ↦ Real.exp (κ * (u : ℝ)) * (v u ω - θ) from
    rfl, hsmul, hfac, congrFun (condExp_const (ℱ.le t) θ (μ := P)) ω, ← mul_assoc, ← Real.exp_add,
    show -κ * (u : ℝ) + κ * (t : ℝ) = -κ * ((u : ℝ) - t) by ring]; ring

private lemma integrable_heston_v_prod {v : ℝ≥0 → Ω → ℝ} {κ θ ξ Θ : ℝ} (hΘ : 0 < Θ) (t : ℝ≥0)
    (hv : IsItoProcess ℱ W P v (fun s ω ↦ κ * (θ - v s ω)) (fun s ω ↦ ξ * Real.sqrt (v s ω)))
    (hv0 : Integrable (v 0) P) (hH_exp : BrownianIntegrable ℱ P
      (fun s ω ↦ Real.exp (κ * (s : ℝ)) * (ξ * Real.sqrt (v s ω)))) :
    Integrable (fun p : ℝ × Ω ↦ v p.1.toNNReal p.2)
      ((volume.restrict (Ioc (t : ℝ) ((t : ℝ) + Θ))).prod P) := by
  have hW := hv.isFilteredPreBrownian; have hcW := hv.ae_continuous_W
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H_exp : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.exp (κ * (s : ℝ)) * (ξ * Real.sqrt (v s ω))
  let I := hW.itoIntegral H_exp; let T : ℝ≥0 := ((t : ℝ) + Θ).toNNReal
  have hT_coe : (T : ℝ) = (t : ℝ) + Θ := Real.coe_toNNReal _ (by linarith [t.coe_nonneg])
  let K_exp := max 1 (Real.exp (-κ * (T : ℝ))); have hK_exp : 0 ≤ K_exp := by positivity
  let M0 := ∫ ω, |v 0 ω - θ| ∂P; let MI := ∫ p, (H_exp p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)
  have hmem_exp_T : MemLp (Function.uncurry H_exp) 2 ((timeMeasure T).prod P) := by
    rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc]; exact hH_exp.memLp T
  refine integrable_prod_Ioc_of_norm_le ((hv.isStronglyPredictable_X.mono
    ℱ.predictable_le_prod).comp_measurable (continuous_real_toNNReal.measurable.prodMap
    measurable_id)).aestronglyMeasurable (C := |θ| + K_exp * (M0 + (1 + MI))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu0 := t.coe_nonneg.trans hu.1.le
  have hexp_le : Real.exp (-κ * u) ≤ K_exp := by
    by_cases hκ : 0 ≤ κ
    · exact (Real.exp_le_one_iff.mpr (by nlinarith)).trans (le_max_left _ _)
    · exact (Real.exp_le_exp.mpr (by nlinarith [hT_coe, hu.2])).trans (le_max_right _ _)
  have hI2_int := (hW.memLp_itoIntegral hcW hH_exp u.toNNReal).integrable_sq
  have hI2_le : ∫ ω, I u.toNNReal ω ^ 2 ∂P ≤ MI := by
    rw [hW.integral_sq_itoIntegral hcW hH_exp u.toNNReal]
    refine integral_mono_measure (Measure.prod_mono ?_ le_rfl) (.of_forall fun _ ↦ sq_nonneg _)
      hmem_exp_T.integrable_sq
    rw [timeMeasure_def, timeMeasure_def]; exact Measure.restrict_mono_set _ (Ioc_subset_Ioc_right
      (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu0, hT_coe]; exact hu.2))
  have hsub_int : Integrable (fun ω ↦ |v 0 ω - θ|) P := (hv0.sub (integrable_const θ)).norm
  have h12_int : Integrable (fun ω ↦ (1 : ℝ) + I u.toNNReal ω ^ 2) P :=
    (integrable_const (1 : ℝ)).add hI2_int
  have hsum_int : Integrable (fun ω ↦ |v 0 ω - θ| + (1 + I u.toNNReal ω ^ 2)) P :=
    hsub_int.add h12_int
  have hdom_int : Integrable (fun ω ↦ |θ| + K_exp * (|v 0 ω - θ| + (1 + I u.toNNReal ω ^ 2))) P :=
    (integrable_const |θ|).add (hsum_int.const_mul K_exp)
  refine (lintegral_mono_ae ((heston_integratingFactor_ito hv hH_exp u.toNNReal).mono
    fun ω hω ↦ ?_)).trans_eq (ofReal_integral_eq_lintegral_ofReal hdom_int
      (.of_forall fun _ ↦ by positivity)).symm |>.trans (ENNReal.ofReal_le_ofReal ?_)
  · dsimp only at hω; rw [Real.coe_toNNReal u hu0] at hω
    have hvu : v u.toNNReal ω = θ + Real.exp (-κ * u) * ((v 0 ω - θ) + I u.toNNReal ω) := by
      rw [← hω, ← mul_assoc, ← Real.exp_add]; simp
    rw [Real.eNorm_eq_ofReal_abs, hvu]
    refine ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans (add_le_add le_rfl ?_))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul hexp_le ((abs_add_le _ _).trans ?_) (abs_nonneg _) hK_exp
    nlinarith [sq_nonneg (1 - |I u.toNNReal ω|), sq_abs (I u.toNNReal ω)]
  · rw [integral_add (integrable_const |θ|) (hsum_int.const_mul K_exp), integral_const,
      smul_eq_mul, probReal_univ, one_mul, integral_const_mul, integral_add hsub_int h12_int,
      integral_add (integrable_const 1) hI2_int, integral_const, smul_eq_mul, probReal_univ,
      one_mul]; dsimp only [M0, Function.uncurry, H_exp] at hI2_le ⊢; gcongr

/-- Conditional expectation of the Heston forward average variance. -/
theorem heston_condExp_forwardAvgVariance {v : ℝ≥0 → Ω → ℝ} {κ θ ξ Θ : ℝ} (hκ : 0 < κ)
    (hΘ : 0 < Θ) (hv : IsItoProcess ℱ W P v (fun s ω ↦ κ * (θ - v s ω))
      (fun s ω ↦ ξ * Real.sqrt (v s ω))) (hv0 : Integrable (v 0) P)
    (hH_exp : BrownianIntegrable ℱ P
      (fun s ω ↦ Real.exp (κ * (s : ℝ)) * (ξ * Real.sqrt (v s ω)))) (t : ℝ≥0) :
    P[forwardAvgVariance Θ v t | ℱ t] =ᵐ[P]
      fun ω ↦ θ * (1 - hestonB κ Θ) + hestonB κ Θ * v t ω := by
  have hW := hv.isFilteredPreBrownian; have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let β : ℝ → ℝ := fun u ↦ Real.exp (-κ * (u - (t : ℝ))); let α : ℝ → ℝ := fun u ↦ θ * (1 - β u)
  have hβ_cont : ContinuousOn β (Icc (t : ℝ) ((t : ℝ) + Θ)) :=
    (by fun_prop : Continuous β).continuousOn
  have hvt_int : Integrable (v t) P :=
    (show (fun ω ↦ Real.exp (-κ * (t : ℝ)) * (Real.exp (κ * (t : ℝ)) * (v t ω - θ)) + θ) = v t by
      ext ω; rw [← mul_assoc, ← Real.exp_add]; simp) ▸ ((((hv0.sub (integrable_const θ)).add
      ((hW.martingale_itoIntegral hv.ae_continuous_W hH_exp).integrable t)).congr
      (heston_integratingFactor_ito hv hH_exp t).symm).const_mul _).add (integrable_const θ)
  filter_upwards [condExp_forwardAvgVariance_affine hΘ t v α β (v t)
    ((continuousOn_const.sub hβ_cont).const_mul θ) hβ_cont
    (hv.isStronglyPredictable_X.stronglyAdapted t) hvt_int
    (integrable_heston_v_prod hΘ t hv hv0 hH_exp) fun u hu ↦ by
      have hu0 := t.coe_nonneg.trans hu.1.le
      filter_upwards [heston_variance_condExp hv hv0 hH_exp (NNReal.coe_le_coe.mp
        (by rw [Real.coe_toNNReal u hu0]; exact hu.1.le : (t : ℝ) ≤ u.toNNReal))] with ω hω
      rw [Real.coe_toNNReal u hu0] at hω; rw [hω]; dsimp only [α, β]; ring] with ω hω
  have hIβ : ∫ u in (t : ℝ)..((t : ℝ) + Θ), β u = Θ * hestonB κ Θ := by
    have h0 := intervalIntegral_exp_mul_sub (neg_ne_zero.mpr hκ.ne') (a := (t : ℝ))
      (b := (t : ℝ) + Θ)
    simp only [β, add_sub_cancel_left] at h0 ⊢; rw [h0, hestonB_apply]; field_simp; ring
  have hIα : ∫ u in (t : ℝ)..((t : ℝ) + Θ), α u = θ * (Θ - Θ * hestonB κ Θ) := by
    dsimp only [α]; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegrable_const (hβ_cont.intervalIntegrable_of_Icc (le_add_of_nonneg_right hΘ.le)),
      intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_one, hIβ]
  rw [hω, hIα, hIβ]; field_simp

/-- Repaired Heston VIX variance formula: `\Theta X_t^2 = \Theta \theta (1 - B) + \Theta B v_t`
almost surely. -/
theorem heston_vix_sq_repaired {v : ℝ≥0 → Ω → ℝ} {κ θ ξ Θ : ℝ} (hκ : 0 < κ) (hθ : 0 ≤ θ)
    (hΘ : 0 < Θ) (hv : IsItoProcess ℱ W P v (fun s ω ↦ κ * (θ - v s ω))
      (fun s ω ↦ ξ * Real.sqrt (v s ω))) (hv0 : Integrable (v 0) P)
    (hH_exp : BrownianIntegrable ℱ P
      (fun s ω ↦ Real.exp (κ * (s : ℝ)) * (ξ * Real.sqrt (v s ω))))
    (t : ℝ≥0) (hv_nonneg : ∀ᵐ ω ∂P, 0 ≤ v t ω) :
    (fun ω ↦ Θ * vixFromVariance ℱ P Θ v t ω ^ 2) =ᵐ[P]
      fun ω ↦ Θ * θ * (1 - hestonB κ Θ) + Θ * hestonB κ Θ * v t ω := by
  have hB_pos := hestonB_pos hκ hΘ; have hB_lt := hestonB_lt_one hκ hΘ
  filter_upwards [heston_condExp_forwardAvgVariance hκ hΘ hv hv0 hH_exp t, hv_nonneg]
    with ω hce hvn; rw [vixFromVariance_apply, hce, Real.sq_sqrt (by nlinarith)]; ring

/-- Repaired Heston coupling `\psi(x) = x^2 / B + \theta (1 - 1 / B)` satisfies
`\psi(X_t) = v_t` almost surely and yields a consistent VDV model. -/
theorem heston_coupling_repaired {v : ℝ≥0 → Ω → ℝ} {κ θ ξ Θ : ℝ} (hκ : 0 < κ) (hθ : 0 ≤ θ)
    (hΘ : 0 < Θ) (hv : IsItoProcess ℱ W P v (fun s ω ↦ κ * (θ - v s ω))
      (fun s ω ↦ ξ * Real.sqrt (v s ω))) (hv0 : Integrable (v 0) P)
    (hH_exp : BrownianIntegrable ℱ P
      (fun s ω ↦ Real.exp (κ * (s : ℝ)) * (ξ * Real.sqrt (v s ω))))
    (hv_nonneg : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 ≤ v s ω) :
    (∀ t : ℝ≥0, (fun ω ↦ hestonCoupling κ θ Θ (vixFromVariance ℱ P Θ v t ω)) =ᵐ[P] v t) ∧
    IsConsistentVDV ℱ P 0 Θ (fun t ω ↦ Real.sqrt (θ * (1 - hestonB κ Θ) + hestonB κ Θ * v t ω))
      (fun _ x ↦ hestonCoupling κ θ Θ x) := by
  have hB_pos := hestonB_pos hκ hΘ; have hB_lt := hestonB_lt_one hκ hΘ; have hB_ne := hB_pos.ne'
  refine ⟨fun t ↦ ?_, isConsistentVDV_iff.mpr ⟨hΘ, fun t _ ↦ ?_⟩⟩
  · filter_upwards [heston_vix_sq_repaired hκ hθ hΘ hv hv0 hH_exp t
      (hv_nonneg.mono fun _ h ↦ h t)] with ω hsq
    have hX2 := mul_left_cancel₀ hΘ.ne' (by linarith :
      Θ * vixFromVariance ℱ P Θ v t ω ^ 2 = Θ * (θ * (1 - hestonB κ Θ) + hestonB κ Θ * v t ω))
    rw [hestonCoupling_eq, hX2]; field_simp; ring
  · have hfav_eq : forwardAvgVariance Θ (fun u ω ↦ hestonCoupling κ θ Θ
        (Real.sqrt (θ * (1 - hestonB κ Θ) + hestonB κ Θ * v u ω))) t =ᵐ[P]
        forwardAvgVariance Θ v t := by
      filter_upwards [hv_nonneg] with ω hω; simp only [forwardAvgVariance_apply]; congr 1
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have := hω u.toNNReal; rw [hestonCoupling_eq, Real.sq_sqrt (by nlinarith)]; field_simp; ring
    filter_upwards [condExp_congr_ae hfav_eq,
      heston_condExp_forwardAvgVariance hκ hΘ hv hv0 hH_exp t, hv_nonneg] with ω h1 h2 hω
    have := hω t; rw [Real.sq_sqrt (by nlinarith), h1, h2]

/-- Repaired Heston-implied VIX Itô SDE via `IsItoProcess.comp_contDiffOn` on
`X_t = \sqrt{\theta (1 - B) + B v_t}`. -/
theorem heston_vix_ito_sde_repaired {v : ℝ≥0 → Ω → ℝ} {κ θ ξ Θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ)
    (hΘ : 0 < Θ) (hv : IsItoProcess ℱ W P v (fun s ω ↦ κ * (θ - v s ω))
      (fun s ω ↦ ξ * Real.sqrt (v s ω))) (hv_nonneg : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ v t ω) :
    let B := hestonB κ Θ
    let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.sqrt (θ * (1 - B) + B * v t ω)
    IsItoProcess ℱ W P X
      (fun t ω ↦ (κ * (θ - X t ω ^ 2)) / (2 * X t ω) -
        B * ξ ^ 2 * (X t ω ^ 2 - θ * (1 - B)) / (8 * X t ω ^ 3))
      (fun t ω ↦ (ξ * Real.sqrt B / (2 * X t ω)) * Real.sqrt (X t ω ^ 2 - θ * (1 - B))) := by
  intro B X; have hB_pos := hestonB_pos hκ hΘ; have hB_lt := hestonB_lt_one hκ hΘ
  let g : ℝ → ℝ := fun u ↦ θ * (1 - B) + B * u; let f : ℝ → ℝ := fun u ↦ Real.sqrt (g u)
  let U : Set ℝ := {u : ℝ | 0 < g u}; have hg_cont : Continuous g := by fun_prop
  have hU : IsOpen U := isOpen_lt continuous_const hg_cont
  have hcomp := hv.comp_contDiffOn hU
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn.sqrt fun _ hu ↦ ne_of_gt hu)
    (Real.continuous_sqrt.measurable.comp hg_cont.measurable)
    (hv_nonneg.mono fun ω hω t ↦ by change 0 < θ * (1 - B) + B * v t ω; have := hω t; nlinarith)
  have hd_at : ∀ u ∈ U, HasDerivAt f (B / (2 * f u)) u := fun u hu ↦ by
    simpa only [f, Function.comp_def, one_div, mul_comm, div_eq_mul_inv, one_mul] using
      (Real.hasDerivAt_sqrt (ne_of_gt hu)).comp u
        ((((hasDerivAt_id u).const_mul B).const_add (θ * (1 - B))).congr_deriv (by ring))
  have hd1 : ∀ u ∈ U, deriv f u = B / (2 * f u) := fun u hu ↦ (hd_at u hu).deriv
  have hd2 : ∀ u ∈ U, deriv (deriv f) u = -B ^ 2 / (4 * f u ^ 3) := fun u hu ↦ by
    have hd_inv := ((((hd_at u hu).const_mul 2).inv
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hu).ne')).const_mul B).deriv
    dsimp only [Pi.inv_apply] at hd_inv
    rw [(Filter.eventuallyEq_of_mem (hU.mem_nhds hu) hd1).deriv_eq, show (fun y ↦ B / (2 * f y)) =
      fun y ↦ B * (2 * f y)⁻¹ by ext y; rw [div_eq_mul_inv], hd_inv]
    have hfn := (Real.sqrt_pos.mpr hu).ne'; field_simp; ring
  have hpt (ω) (hω : ∀ s, 0 ≤ v s ω) (t : ℝ≥0) :
      v t ω ∈ U ∧ v t ω = (X t ω ^ 2 - θ * (1 - B)) / B := by
    have hU' : v t ω ∈ U := by change 0 < g (v t ω); have := hω t; nlinarith
    have hX2 : X t ω ^ 2 = θ * (1 - B) + B * v t ω := Real.sq_sqrt hU'.le
    have hBn : B ≠ 0 := hB_pos.ne'; exact ⟨hU', by rw [hX2]; field_simp [hBn]; ring⟩
  let φμ : ℝ → ℝ := fun x ↦
    (κ * (θ - x ^ 2)) / (2 * x) - B * ξ ^ 2 * (x ^ 2 - θ * (1 - B)) / (8 * x ^ 3)
  let φσ : ℝ → ℝ := fun x ↦ (ξ * Real.sqrt B / (2 * x)) * Real.sqrt (x ^ 2 - θ * (1 - B))
  refine isItoProcess_congr_drift_diff hcomp
    ((by fun_prop : Measurable φμ).comp
      hcomp.isStronglyPredictable_X.measurable).stronglyMeasurable
    ((by fun_prop : Measurable φσ).comp
      hcomp.isStronglyPredictable_X.measurable).stronglyMeasurable
    (hv_nonneg.mono fun ω hω t ↦ ?_) (hv_nonneg.mono fun ω hω t ↦ ?_)
  · have ⟨hvt_U, hv_eq⟩ := hpt ω hω t; have hXn : X t ω ≠ 0 := (Real.sqrt_pos.mpr hvt_U).ne'
    have hBn : B ≠ 0 := hB_pos.ne'
    change φμ (X t ω) = deriv f (v t ω) * (κ * (θ - v t ω)) +
      (1 / 2) * deriv (deriv f) (v t ω) * (ξ * Real.sqrt (v t ω)) ^ 2
    dsimp only [φμ]; rw [hd1 _ hvt_U, hd2 _ hvt_U, show f (v t ω) = X t ω from rfl,
      mul_pow, Real.sq_sqrt (hω t), hv_eq]; field_simp; ring
  · have ⟨hvt_U, hv_eq⟩ := hpt ω hω t; have hXn : X t ω ≠ 0 := (Real.sqrt_pos.mpr hvt_U).ne'
    have hsBn : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
    have hdiff_nn : 0 ≤ X t ω ^ 2 - θ * (1 - B) := by
      have := Real.sq_sqrt hvt_U.le; change X t ω ^ 2 = _ at this; nlinarith [hω t]
    change φσ (X t ω) = deriv f (v t ω) * (ξ * Real.sqrt (v t ω))
    dsimp only [φσ]; rw [hd1 _ hvt_U, show f (v t ω) = X t ω from rfl, hv_eq,
      Real.sqrt_div hdiff_nn, show B / (2 * X t ω) = (Real.sqrt B * Real.sqrt B) / (2 * X t ω) by
        rw [Real.mul_self_sqrt hB_pos.le]]
    field_simp

end HestonModel

/-! ### 3. Compiling Counterexamples for Printed Heston Formulas -/

section HestonErrata

private lemma hestonB_004_bounds :
    let B := hestonB 2 vixHorizon; 0 < B ∧ B < 1 ∧ 0 < (0.25 : ℝ) ^ 2 - 0.04 * (1 - B) :=
  have hB_pos := hestonB_pos (by norm_num) vixHorizon_pos
  ⟨hB_pos, hestonB_lt_one (by norm_num) vixHorizon_pos, by linarith⟩

/-- Counterexample for printed variance-horizon formula `Θ²(1-B) + Θ B v` at
`\kappa = 2`, `\theta = 0.04`, `\Theta = 30 / 365`, `v = 0.04`. -/
theorem erratum_heston_L612_Theta_sq :
    let κ : ℝ := 2; let θ : ℝ := 0.04; let Θ : ℝ := vixHorizon; let v : ℝ := 0.04
    let B := hestonB κ Θ; Θ ^ 2 * (1 - B) + Θ * B * v ≠ Θ * θ * (1 - B) + Θ * B * v := by
  intro κ θ Θ v B heq; have hΘ_ne : Θ ≠ θ := by dsimp only [Θ, θ]; rw [vixHorizon_def]; norm_num
  exact hΘ_ne (mul_right_cancel₀ (sub_pos.mpr hestonB_004_bounds.2.1).ne'
    (mul_left_cancel₀ vixHorizon_pos.ne' (by linarith)))

/-- Counterexample for printed Heston coupling `x²/B + Θ(1 - 1/B)` at `\kappa = 2`,
`\theta = 0.04`, `\Theta = 30 / 365`, `x = 0.25`. -/
theorem erratum_heston_L614_coupling :
    let κ : ℝ := 2; let θ : ℝ := 0.04; let Θ : ℝ := vixHorizon; let x : ℝ := 0.25
    let B := hestonB κ Θ; x ^ 2 / B + Θ * (1 - 1 / B) ≠ hestonCoupling κ θ Θ x := by
  intro κ θ Θ x B heq; obtain ⟨hB_pos, hB_lt, _⟩ := hestonB_004_bounds
  have hΘ_ne : Θ ≠ θ := by dsimp only [Θ, θ]; rw [vixHorizon_def]; norm_num
  have hB' : 1 - 1 / B ≠ 0 := by dsimp only [B, κ, Θ]; linarith [(one_lt_div hB_pos).mpr hB_lt]
  rw [hestonCoupling_eq] at heq; change x ^ 2 / B + Θ * (1 - 1 / B) = x ^ 2 / B + θ * (1 - 1 / B)
    at heq; exact hΘ_ne (mul_right_cancel₀ hB' (by linarith))

/-- Counterexample for printed Heston-implied VIX drift at `\kappa = 2`,
`\theta = 0.04`, `\xi = 0.5`, `\Theta = 30 / 365`, `x = 0.25`. -/
theorem erratum_heston_L621_drift :
    let κ : ℝ := 2; let θ : ℝ := 0.04; let ξ : ℝ := 0.5; let Θ : ℝ := vixHorizon
    let x : ℝ := 0.25; let B := hestonB κ Θ
    (B * κ * θ - κ * (x ^ 2 + θ * (1 - B))) / (2 * x) -
        ξ ^ 2 * (x ^ 2 - θ * (1 - B)) / (8 * x ^ 3) ≠
      (κ * (θ - x ^ 2)) / (2 * x) - B * ξ ^ 2 * (x ^ 2 - θ * (1 - B)) / (8 * x ^ 3) := by
  intro κ θ ξ Θ x B; obtain ⟨_, hB_lt, hrad⟩ := hestonB_004_bounds
  have ht1 : (B * κ * θ - κ * (x ^ 2 + θ * (1 - B))) / (2 * x) < (κ * (θ - x ^ 2)) / (2 * x) :=
    div_lt_div_of_pos_right (by dsimp only [κ, θ]; nlinarith) (by dsimp only [x]; norm_num)
  have ht2 : B * ξ ^ 2 * (x ^ 2 - θ * (1 - B)) / (8 * x ^ 3) <
      ξ ^ 2 * (x ^ 2 - θ * (1 - B)) / (8 * x ^ 3) := by
    simpa only [mul_assoc] using div_lt_div_of_pos_right (mul_lt_of_lt_one_left
      (mul_pos (by dsimp only [ξ]; norm_num) hrad) hB_lt) (by dsimp only [x]; norm_num)
  linarith

/-- Counterexample for printed Heston-implied VIX diffusion at `\kappa = 2`,
`\theta = 0.04`, `\xi = 0.5`, `\Theta = 30 / 365`, `x = 0.25`. -/
theorem erratum_heston_L622_diffusion :
    let κ : ℝ := 2; let θ : ℝ := 0.04; let ξ : ℝ := 0.5; let Θ : ℝ := vixHorizon
    let x : ℝ := 0.25; let B := hestonB κ Θ
    (ξ / (2 * x)) * Real.sqrt (x ^ 2 - θ * (1 - B)) ≠
      (ξ * Real.sqrt B / (2 * x)) * Real.sqrt (x ^ 2 - θ * (1 - B)) := by
  intro κ θ ξ Θ x B; obtain ⟨_, hB_lt, hrad⟩ := hestonB_004_bounds
  have hlt : ξ * Real.sqrt B / (2 * x) < ξ / (2 * x) := div_lt_div_of_pos_right
    (mul_lt_of_lt_one_right (by dsimp only [ξ]; norm_num)
      ((Real.sqrt_lt' zero_lt_one).mpr (by linarith))) (by dsimp only [x]; norm_num)
  exact ne_of_gt (mul_lt_mul_of_pos_right hlt (Real.sqrt_pos.mpr hrad))

end HestonErrata

end Papers.arxiv_2608_01479

end
