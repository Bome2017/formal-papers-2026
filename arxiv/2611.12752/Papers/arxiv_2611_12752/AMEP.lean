module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Bertolace, Konstantinos Gatsis,
   Kostas Margellos, "Transport, Entropy, and the Cost of Dependence: Maximum Conditional
   Entropy under Transport Constraints", arXiv:2611.12752 (v1),
   https://arxiv.org/abs/2611.12752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2611_12752.AMEPRadial
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.CompProdEqIff
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Average Transport-Constrained Maximum Entropy Principle (A-MEP)

Formalization of `sections/mep.tex` (lines 1-55) and `appendices/proof_amep.tex` from
`arXiv:2611.12752v1`: A-MEP strong duality and KKT characterization, the closed-form
generalized Gaussian optimizer, and the `p = 2` (Gaussian) and `p = 1` (Laplace) corollaries
(building on `Papers.«arxiv-2611.12752».AMEPRadial`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real InformationTheory Set
open scoped ENNReal NNReal Topology Pointwise

namespace Papers.arxiv_2611_12752

section AMEPDuality

variable {d : ℕ}

/-- Dual objective `D(α) = α ζ^p + log ∫ exp(-α ‖v‖_p^p) dv` of A-MEP (`proposition:DRE`). -/
def amepDualObj (d : ℕ) (p ζ α : ℝ) : ℝ :=
  α * ζ ^ p + Real.log (∫ v : Fin d → ℝ, Real.exp (-α * lpVecNormPow p v))

theorem amepDualObj_def (d : ℕ) (p ζ α : ℝ) :
    amepDualObj d p ζ α =
      α * ζ ^ p + Real.log (∫ v : Fin d → ℝ, Real.exp (-α * lpVecNormPow p v)) := by
  rw [amepDualObj]

theorem amepDualObj_eq_expectation {p ζ α : ℝ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] :
    amepDualObj d p ζ α =
      α * ζ ^ p + ∫ x : Fin d → ℝ, Real.log (∫ v : Fin d → ℝ,
        Real.exp (-α * lpVecNormPow p (x - v))) ∂μ := by
  rw [amepDualObj_def]
  have hconst : ∀ x : Fin d → ℝ,
      ∫ v : Fin d → ℝ, Real.exp (-α * lpVecNormPow p (x - v)) =
        ∫ v : Fin d → ℝ, Real.exp (-α * lpVecNormPow p v) := fun x ↦
    integral_sub_left_eq_self (fun u : Fin d → ℝ ↦ Real.exp (-α * lpVecNormPow p u)) volume x
  simp_rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- The exponentially tilted Gibbs kernel `κ_α(x) ∝ exp(-α ‖x - v‖_p^p) dv`. -/
def gibbsKernel (d : ℕ) (p α : ℝ) : Kernel (Fin d → ℝ) (Fin d → ℝ) where
  toFun x :=
    let Z := ∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p u)
    volume.withDensity (fun v ↦ ENNReal.ofReal (Z⁻¹ * Real.exp (-α * lpVecNormPow p (x - v))))
  measurable' := by
    classical
    let Z := ∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p u)
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hfun : (fun x ↦ (volume.withDensity
          (fun v ↦ ENNReal.ofReal (Z⁻¹ * Real.exp (-α * lpVecNormPow p (x - v))))) s) =
        fun x ↦ ∫⁻ v, (fun p' : (Fin d → ℝ) × (Fin d → ℝ) ↦
          if p'.2 ∈ s then ENNReal.ofReal (Z⁻¹ * Real.exp (-α * lpVecNormPow p (p'.1 - p'.2)))
            else 0) (x, v) ∂volume := by
      funext x
      rw [withDensity_apply _ hs, ← lintegral_indicator hs]
      refine lintegral_congr fun v ↦ ?_
      by_cases hv : v ∈ s <;> simp [hv]
    rw [hfun]
    have hm : Measurable (fun p' : (Fin d → ℝ) × (Fin d → ℝ) ↦
        if p'.2 ∈ s then ENNReal.ofReal (Z⁻¹ * Real.exp (-α * lpVecNormPow p (p'.1 - p'.2)))
          else 0) := by
      refine Measurable.ite (measurable_snd hs) ?_ measurable_const
      exact ((measurable_const.mul ((measurable_const.mul
        ((measurable_lpVecNormPow p).comp
          (measurable_fst.sub measurable_snd))).exp)).ennreal_ofReal)
    exact hm.lintegral_prod_right'

@[simp] theorem gibbsKernel_apply (d : ℕ) (p α : ℝ) (x : Fin d → ℝ) :
    gibbsKernel d p α x =
      volume.withDensity (fun v ↦ ENNReal.ofReal
        ((∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p u))⁻¹ *
          Real.exp (-α * lpVecNormPow p (x - v)))) := by
  rw [gibbsKernel]; rfl

theorem gibbsKernel_apply_eq_tilted {p α : ℝ} (_hp : 0 < p) (_hα : 0 < α) (x : Fin d → ℝ) :
    gibbsKernel d p α x = volume.tilted (fun v ↦ -α * lpVecNormPow p (x - v)) := by
  have htr : ∫ v : Fin d → ℝ, Real.exp (-α * lpVecNormPow p (x - v)) =
      ∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p u) :=
    integral_sub_left_eq_self (fun u : Fin d → ℝ ↦ Real.exp (-α * lpVecNormPow p u)) volume x
  rw [Measure.tilted, gibbsKernel_apply]
  refine withDensity_congr_ae (ae_of_all _ fun v ↦ ?_)
  dsimp only
  rw [← htr, div_eq_inv_mul]

theorem isMarkovKernel_gibbsKernel {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    IsMarkovKernel (gibbsKernel d p α) :=
  ⟨fun x ↦ by
    rw [gibbsKernel_apply_eq_tilted hp hα x]
    exact isProbabilityMeasure_tilted (integrable_exp_neg_mul_lpVecNormPow hp hα x)⟩

theorem compProd_gibbsKernel_eq_tilted {p α : ℝ} (hp : 0 < p) (hα : 0 < α)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    μ ⊗ₘ (gibbsKernel d p α) =
      (μ.prod volume).tilted (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
        -α * lpVecNormPow p (z.1 - z.2)) := by
  have _ : IsMarkovKernel (gibbsKernel d p α) := isMarkovKernel_gibbsKernel hp hα
  have htr : ∀ x, ∫ v : Fin d → ℝ, Real.exp (-α * lpVecNormPow p (x - v)) =
      ∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p u) := fun x ↦
    integral_sub_left_eq_self (fun u : Fin d → ℝ ↦ Real.exp (-α * lpVecNormPow p u)) volume x
  have hprod_int : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      Real.exp (-α * lpVecNormPow p (z.1 - z.2))) (μ.prod volume) := by
    refine (integrable_prod_iff ?_).mpr ⟨ae_of_all _ fun x ↦
      integrable_exp_neg_mul_lpVecNormPow hp hα x, ?_⟩
    · exact ((measurable_const.mul ((measurable_lpVecNormPow p).comp
        (measurable_fst.sub measurable_snd))).exp).aestronglyMeasurable
    · simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le, htr]
      exact integrable_const _
  have hZ_eq : ∫ z : (Fin d → ℝ) × (Fin d → ℝ),
      Real.exp (-α * lpVecNormPow p (z.1 - z.2)) ∂(μ.prod volume) =
      ∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p u) := by
    rw [integral_prod _ hprod_int]
    simp_rw [htr, integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.compProd_apply hS, tilted_apply' _ _ hS, hZ_eq]
  have hm : Measurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      S.indicator (fun w ↦ ENNReal.ofReal
        (Real.exp (-α * lpVecNormPow p (w.1 - w.2)) /
          ∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p u))) z) := by
    refine Measurable.indicator ?_ hS
    exact (((measurable_const.mul ((measurable_lpVecNormPow p).comp
      (measurable_fst.sub measurable_snd))).exp).div_const _).ennreal_ofReal
  rw [← lintegral_indicator hS, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [gibbsKernel_apply, withDensity_apply _ (measurable_prodMk_left hS),
    ← lintegral_indicator (measurable_prodMk_left hS)]
  refine lintegral_congr fun v ↦ ?_
  by_cases hv : (x, v) ∈ S
  · have hv' : v ∈ Prod.mk x ⁻¹' S := hv
    simp only [Set.indicator_of_mem hv, Set.indicator_of_mem hv']
    congr 1
    ring
  · have hv' : v ∉ Prod.mk x ⁻¹' S := hv
    simp [hv, hv']

private theorem integral_exp_neg_mul_lpVecNormPow_pos {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    0 < ∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p u) := by
  have htr : ∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p u) =
      ∫ v : Fin d → ℝ, Real.exp (-α * lpVecNormPow p (0 - v)) :=
    (integral_sub_left_eq_self (fun u : Fin d → ℝ ↦ Real.exp (-α * lpVecNormPow p u)) volume 0).symm
  rw [htr, integral_exp_neg_mul_lpVecNormPow_prod hp hα 0]
  have hgam : 0 < Real.Gamma (1 + 1 / p) := Real.Gamma_pos_of_pos (by positivity)
  positivity

theorem avgTransportCost_gibbsKernel {p α : ℝ} (hp : 0 < p) (hα : 0 < α)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ lpVecNormPow p (z.1 - z.2))
        (μ ⊗ₘ gibbsKernel d p α) ∧
      avgTransportCost p μ (gibbsKernel d p α) = (d : ℝ) / (p * α) := by
  have _ : IsMarkovKernel (gibbsKernel d p α) := isMarkovKernel_gibbsKernel hp hα
  have hZ_pos : 0 < ∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p u) :=
    integral_exp_neg_mul_lpVecNormPow_pos hp hα
  have hcomp_eq := compProd_gibbsKernel_eq_tilted (d := d) hp hα μ
  have hprod_int : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      Real.exp (-α * lpVecNormPow p (z.1 - z.2))) (μ.prod volume) := by
    refine (integrable_prod_iff ?_).mpr ⟨ae_of_all _ fun x ↦
      integrable_exp_neg_mul_lpVecNormPow hp hα x, ?_⟩
    · exact ((measurable_const.mul ((measurable_lpVecNormPow p).comp
        (measurable_fst.sub measurable_snd))).exp).aestronglyMeasurable
    · simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le,
        fun x ↦ integral_sub_left_eq_self (fun u : Fin d → ℝ ↦ Real.exp (-α * lpVecNormPow p u))
          volume x]
      exact integrable_const _
  have hint_prod : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      Real.exp (-α * lpVecNormPow p (z.1 - z.2)) * lpVecNormPow p (z.1 - z.2))
      (μ.prod volume) := by
    refine (integrable_prod_iff ?_).mpr ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
    · exact (((measurable_const.mul ((measurable_lpVecNormPow p).comp
        (measurable_fst.sub measurable_snd))).exp).mul
        ((measurable_lpVecNormPow p).comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    · simpa only [mul_comm] using integrable_lpVecNormPow_mul_exp_neg_mul_lpVecNormPow hp hα x
    · have hnorm : ∀ x : Fin d → ℝ,
          ∫ v : Fin d → ℝ, ‖Real.exp (-α * lpVecNormPow p (x - v)) * lpVecNormPow p (x - v)‖ =
            ((d : ℝ) / (p * α)) * ∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p u) := by
        intro x
        have hnn : ∀ v : Fin d → ℝ,
            ‖Real.exp (-α * lpVecNormPow p (x - v)) * lpVecNormPow p (x - v)‖ =
              lpVecNormPow p (x - v) * Real.exp (-α * lpVecNormPow p (x - v)) := fun v ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (lpVecNormPow_nonneg p _)),
            mul_comm]
        simp_rw [hnn, integral_lpVecNormPow_mul_exp_neg_mul_lpVecNormPow hp hα x,
          integral_sub_left_eq_self (fun u : Fin d → ℝ ↦ Real.exp (-α * lpVecNormPow p u))
            volume x]
      simp_rw [hnorm]
      exact integrable_const _
  have hint_comp : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ lpVecNormPow p (z.1 - z.2))
      (μ ⊗ₘ gibbsKernel d p α) := by
    rw [hcomp_eq, integrable_tilted_iff hprod_int]
    simpa only [smul_eq_mul] using hint_prod
  refine ⟨hint_comp, ?_⟩
  rw [avgTransportCost_eq_integral_integral hint_comp]
  have hx_int : ∀ x, ∫ v : Fin d → ℝ, lpVecNormPow p (x - v) ∂(gibbsKernel d p α x) =
      (d : ℝ) / (p * α) := by
    intro x
    rw [gibbsKernel_apply (d := d), integral_withDensity_eq_integral_toReal_smul₀]
    · have hrew : (fun v : Fin d → ℝ ↦
          (ENNReal.ofReal ((∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p u))⁻¹ *
            Real.exp (-α * lpVecNormPow p (x - v)))).toReal • lpVecNormPow p (x - v)) =
          fun v ↦ (∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p u))⁻¹ *
            (lpVecNormPow p (x - v) * Real.exp (-α * lpVecNormPow p (x - v))) := by
        funext v
        rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hZ_pos.le) (Real.exp_pos _).le),
          smul_eq_mul]
        ring
      rw [hrew, integral_const_mul, integral_lpVecNormPow_mul_exp_neg_mul_lpVecNormPow hp hα x,
        integral_sub_left_eq_self (fun u : Fin d → ℝ ↦ Real.exp (-α * lpVecNormPow p u))
          volume x]
      have hZ_pos' : ∫ u : Fin d → ℝ, Real.exp (-(α * lpVecNormPow p u)) ≠ 0 := by
        simpa only [neg_mul] using hZ_pos.ne'
      simp_rw [neg_mul]
      field_simp [hZ_pos']
    · exact (Measurable.ennreal_ofReal (measurable_const.mul ((measurable_const.mul
        ((measurable_lpVecNormPow p).comp (measurable_const.sub measurable_id))).exp))).aemeasurable
    · exact ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  simp_rw [hx_int, integral_const, probReal_univ, smul_eq_mul, one_mul]

theorem condDiffEnt_eq_amepDual_sub_klDiv {p α : ℝ} (hp : 1 ≤ p) (hα : 0 < α)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ)
    {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)} (hκ : HasKernelLpMoment p μ κ) :
    condDiffEnt μ κ =
      ((α * avgTransportCost p μ κ +
          Real.log (∫ v : Fin d → ℝ, Real.exp (-α * lpVecNormPow p v)) : ℝ) : EReal) -
        (klDiv (μ ⊗ₘ κ) (μ ⊗ₘ gibbsKernel d p α) : EReal) := by
  have hp0 : 0 < p := by linarith
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hκM : IsMarkovKernel κ := hκ.isMarkovKernel
  have hne0_vol : NeZero (volume : Measure (Fin d → ℝ)) := inferInstance
  have hne0_prod : NeZero (μ.prod (volume : Measure (Fin d → ℝ))) := ⟨by
    intro h0
    have h1 := congrArg (fun m : Measure ((Fin d → ℝ) × (Fin d → ℝ)) ↦
      m (Set.univ ×ˢ Set.univ)) h0
    rw [Measure.prod_prod, measure_univ, one_mul] at h1
    change (volume : Measure (Fin d → ℝ)) Set.univ = 0 at h1
    exact absurd h1 (Measure.measure_univ_ne_zero.mpr hne0_vol.ne)⟩
  let F : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun z ↦ -α * lpVecNormPow p (z.1 - z.2)
  have htr : ∀ x, ∫ v : Fin d → ℝ, Real.exp (-α * lpVecNormPow p (x - v)) =
      ∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p u) := fun x ↦
    integral_sub_left_eq_self (fun u : Fin d → ℝ ↦ Real.exp (-α * lpVecNormPow p u)) volume x
  have hF_prod : Integrable (fun z ↦ Real.exp (F z)) (μ.prod volume) := by
    refine (integrable_prod_iff ?_).mpr ⟨ae_of_all _ fun x ↦
      integrable_exp_neg_mul_lpVecNormPow hp0 hα x, ?_⟩
    · exact ((measurable_const.mul ((measurable_lpVecNormPow p).comp
        (measurable_fst.sub measurable_snd))).exp).aestronglyMeasurable
    · simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le, F, htr]
      exact integrable_const _
  have hF_comp : Integrable F (μ ⊗ₘ κ) :=
    (integrable_lpVecNormPow_sub_of_hasKernelLpMoment hp0.le hμ hκ).const_mul (-α)
  have hI_F : -(∫ z, F z ∂(μ ⊗ₘ κ)) = α * avgTransportCost p μ κ := by
    dsimp only [F]
    rw [integral_const_mul, avgTransportCost_def]
    ring
  have hZ_F : ∫ z, Real.exp (F z) ∂(μ.prod volume) =
      ∫ v : Fin d → ℝ, Real.exp (-α * lpVecNormPow p v) := by
    rw [integral_prod _ hF_prod]
    simp_rw [F, htr, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [condDiffEnt_def, relDiffEntropy_eq_sub_klDiv_tilted hF_prod hF_comp, hI_F, hZ_F,
    compProd_gibbsKernel_eq_tilted hp0 hα μ]

/-- **A-MEP weak duality** (`proposition:DRE`, weak duality): for any `κ ∈ AvgFeasible μ p ζ`
and any `α > 0`, `condDiffEnt μ κ ≤ EReal.coe (amepDualObj d p ζ α)`. -/
theorem amep_dual_weak_duality {p ζ α : ℝ} (hp : 1 ≤ p) (hα : 0 < α)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ)
    {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)} (hκ : κ ∈ AvgFeasible μ p ζ) :
    condDiffEnt μ κ ≤ ((amepDualObj d p ζ α : ℝ) : EReal) := by
  have hκ' := mem_avgFeasible_iff.mp hκ
  rw [condDiffEnt_eq_amepDual_sub_klDiv hp hα hμ hκ'.1, amepDualObj_def]
  refine (EReal.sub_le_of_le_add (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))).trans ?_
  rw [EReal.coe_le_coe_iff]
  nlinarith [hκ'.2]

/-- **Slater's condition for A-MEP** (`proof_amep.tex`, strict feasibility): when `d ≥ 1`,
`1 ≤ p`, `0 < ζ`, and `μ ∈ 𝒫ₚ(ℝᵈ)`, there exists `κ ∈ AvgFeasible μ p ζ` with
`avgTransportCost p μ κ < ζ ^ p` and `condDiffEnt μ κ ≠ ⊥`. -/
theorem amep_slater_feasible [NeZero d] {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 < ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ) :
    ∃ κ ∈ AvgFeasible μ p ζ, avgTransportCost p μ κ < ζ ^ p ∧ condDiffEnt μ κ ≠ ⊥ := by
  have hp0 : 0 < p := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let δ : ℝ := ζ / (2 * (d : ℝ) ^ (1 / p))
  have hδ : 0 < δ := by positivity
  let κ := uniformBoxKernel d δ
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have _ : IsMarkovKernel κ := isMarkovKernel_uniformBoxKernel d hδ
  have hbox := mem_linftyFeasible_iff.mp (uniformBoxKernel_mem_linftyFeasible (μ := μ) hδ)
  have hcost_ae : ∀ᵐ z ∂(μ ⊗ₘ κ), lpVecNormPow p (z.1 - z.2) ≤ (d : ℝ) * δ ^ p := by
    filter_upwards [hbox.2] with z hz
    rw [lpVecNormPow_def]
    calc ∑ i : Fin d, |z.1 i - z.2 i| ^ p
        ≤ ∑ _ : Fin d, δ ^ p := Finset.sum_le_sum fun i _ ↦ by
            have hi : |z.1 i - z.2 i| ≤ δ := by
              simpa only [Real.norm_eq_abs, Pi.sub_apply] using
                (pi_norm_le_iff_of_nonneg hδ.le).mp hz i
            exact Real.rpow_le_rpow (abs_nonneg _) hi hp0.le
      _ = (d : ℝ) * δ ^ p := by simp
  have hint_cost : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ lpVecNormPow p (z.1 - z.2))
      (μ ⊗ₘ κ) :=
    (integrable_const ((d : ℝ) * δ ^ p)).mono'
      ((measurable_lpVecNormPow p).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      (hcost_ae.mono fun z hz ↦ by
        rw [Real.norm_of_nonneg (lpVecNormPow_nonneg p _)]
        exact hz)
  have hcost_lt : avgTransportCost p μ κ < ζ ^ p := by
    have hle : avgTransportCost p μ κ ≤ (d : ℝ) * δ ^ p := by
      rw [avgTransportCost_def]
      calc ∫ z, lpVecNormPow p (z.1 - z.2) ∂(μ ⊗ₘ κ)
          ≤ ∫ _, ((d : ℝ) * δ ^ p) ∂(μ ⊗ₘ κ) :=
            integral_mono_ae hint_cost (integrable_const _) hcost_ae
        _ = (d : ℝ) * δ ^ p := by simp
    have hval : (d : ℝ) * δ ^ p = ζ ^ p / 2 ^ p := by
      dsimp only [δ]
      rw [Real.div_rpow hζ.le (by positivity),
        Real.mul_rpow zero_le_two (Real.rpow_nonneg hd_pos.le _),
        ← Real.rpow_mul hd_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
      field_simp [hd_pos.ne']
    have h2p : (1 : ℝ) < 2 ^ p := by
      calc (1 : ℝ) < 2 := by norm_num
        _ = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
    have hlt : ζ ^ p / 2 ^ p < ζ ^ p := div_lt_self (Real.rpow_pos_of_pos hζ p) h2p
    linarith [hle, hval]
  have hklp : HasKernelLpMoment p μ κ :=
    hasKernelLpMoment_iff.mpr ⟨inferInstance,
      hasLpMoment_comp_of_integrable hp0.le hμ inferInstance hint_cost⟩
  have hfeas : κ ∈ AvgFeasible μ p ζ := mem_avgFeasible_iff.mpr ⟨hklp, hcost_lt.le⟩
  have hent := (amep_linfty_optimal (μ := μ) hδ).2.2.1
  refine ⟨κ, hfeas, hcost_lt, ?_⟩
  rw [hent]
  exact EReal.coe_ne_bot _

/-- **Radon-Nikodym derivative and KKT sufficiency** (`proposition:DRE`):
1. Against any dominating probability measure `ν = volume.withDensity (ofReal ∘ pV)` with `pV > 0`,
   `(gibbsKernel d p α x).rnDeriv ν =ᵐ[ν]
     fun v ↦ ofReal ((exp(-α‖x-v‖ₚᵖ)/pV v) / ∫ exp(-α‖x-u‖ₚᵖ)/pV u dν)`.
2. If `0 < α`, `avgTransportCost p μ (gibbsKernel d p α) ≤ ζ ^ p`, and complementary slackness
   `α * (avgTransportCost p μ (gibbsKernel d p α) - ζ ^ p) = 0` holds, then `gibbsKernel d p α`
   achieves `amapValue μ p ζ = EReal.coe (amepDualObj d p ζ α)`. -/
theorem amep_radonNikodym_kkt {p α : ℝ} (hp : 1 ≤ p) (hα : 0 < α) :
    (∀ {ν : Measure (Fin d → ℝ)} {pV : (Fin d → ℝ) → ℝ},
      Measurable pV → (∀ v, 0 < pV v) →
      ν = volume.withDensity (fun v ↦ ENNReal.ofReal (pV v)) →
      ∀ x : Fin d → ℝ,
        (gibbsKernel d p α x).rnDeriv ν =ᵐ[ν] fun v ↦ ENNReal.ofReal
          ((Real.exp (-α * lpVecNormPow p (x - v)) / pV v) /
            ∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p (x - u)) / pV u ∂ν)) ∧
    (∀ {ζ : ℝ} {μ : Measure (Fin d → ℝ)}, HasLpMoment p μ →
      avgTransportCost p μ (gibbsKernel d p α) ≤ ζ ^ p →
      α * (avgTransportCost p μ (gibbsKernel d p α) - ζ ^ p) = 0 →
      gibbsKernel d p α ∈ AvgFeasible μ p ζ ∧
        condDiffEnt μ (gibbsKernel d p α) = ((amepDualObj d p ζ α : ℝ) : EReal) ∧
        amapValue μ p ζ = ((amepDualObj d p ζ α : ℝ) : EReal)) := by
  have hp0 : 0 < p := by linarith
  refine ⟨?_, ?_⟩
  · intro ν pV hpV_meas hpV_pos hν x
    have _ : SigmaFinite ν := by
      rw [hν]
      infer_instance
    have hZ_int : ∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p (x - u)) / pV u ∂ν =
        ∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p u) := by
      rw [hν, integral_withDensity_eq_integral_toReal_smul₀
        hpV_meas.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hrew : (fun u : Fin d → ℝ ↦ (ENNReal.ofReal (pV u)).toReal •
            (Real.exp (-α * lpVecNormPow p (x - u)) / pV u)) =
          fun u ↦ Real.exp (-α * lpVecNormPow p (x - u)) := by
        funext u
        rw [ENNReal.toReal_ofReal (hpV_pos u).le, smul_eq_mul,
          mul_div_cancel₀ _ (hpV_pos u).ne']
      rw [hrew]
      exact integral_sub_left_eq_self (fun u : Fin d → ℝ ↦ Real.exp (-α * lpVecNormPow p u))
        volume x
    let g : (Fin d → ℝ) → ℝ≥0∞ := fun v ↦ ENNReal.ofReal
      ((Real.exp (-α * lpVecNormPow p (x - v)) / pV v) /
        ∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p u))
    have hg_meas : Measurable g :=
      ((((measurable_const.mul ((measurable_lpVecNormPow p).comp
        (measurable_const.sub measurable_id))).exp).div hpV_meas).div_const _).ennreal_ofReal
    have hwd : gibbsKernel d p α x = ν.withDensity g := by
      rw [hν, ← withDensity_mul volume hpV_meas.ennreal_ofReal hg_meas]
      rw [gibbsKernel_apply]
      refine withDensity_congr_ae (ae_of_all _ fun v ↦ ?_)
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hpV_pos v).le]
      have hpv : pV v ≠ 0 := (hpV_pos v).ne'
      field_simp [hpv]
    have hg_eq : g = fun v ↦ ENNReal.ofReal
        ((Real.exp (-α * lpVecNormPow p (x - v)) / pV v) /
          ∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p (x - u)) / pV u ∂ν) := by
      simp only [g, hZ_int]
    rw [← hg_eq, hwd]
    exact Measure.rnDeriv_withDensity ν hg_meas
  · intro ζ μ hμ hle hcomp
    have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    have _ : IsMarkovKernel (gibbsKernel d p α) := isMarkovKernel_gibbsKernel hp0 hα
    have hint := (avgTransportCost_gibbsKernel (d := d) hp0 hα μ).1
    have hklp : HasKernelLpMoment p μ (gibbsKernel d p α) :=
      hasKernelLpMoment_iff.mpr ⟨inferInstance,
        hasLpMoment_comp_of_integrable hp0.le hμ inferInstance hint⟩
    have hfeas : gibbsKernel d p α ∈ AvgFeasible μ p ζ :=
      mem_avgFeasible_iff.mpr ⟨hklp, hle⟩
    have hcost_eq : avgTransportCost p μ (gibbsKernel d p α) = ζ ^ p := by
      rcases mul_eq_zero.mp hcomp with hα0 | hsub0
      · exact absurd hα0 hα.ne'
      · linarith
    have hent : condDiffEnt μ (gibbsKernel d p α) = ((amepDualObj d p ζ α : ℝ) : EReal) := by
      rw [condDiffEnt_eq_amepDual_sub_klDiv hp hα hμ hklp, hcost_eq,
        klDiv_self (μ ⊗ₘ gibbsKernel d p α), EReal.coe_ennreal_zero, sub_zero, amepDualObj_def]
    refine ⟨hfeas, hent, le_antisymm ?_ ?_⟩
    · rw [amapValue_def]
      exact iSup₂_le fun κ hκ ↦ amep_dual_weak_duality hp hα hμ hκ
    · rw [← hent, amapValue_def]
      exact le_iSup₂_of_le (gibbsKernel d p α) hfeas le_rfl

private theorem amep_opt_kkt [NeZero d] {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 < ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ) :
    gibbsKernel d p ((d : ℝ) / (p * ζ ^ p)) ∈ AvgFeasible μ p ζ ∧
      condDiffEnt μ (gibbsKernel d p ((d : ℝ) / (p * ζ ^ p))) =
        ((amepDualObj d p ζ ((d : ℝ) / (p * ζ ^ p)) : ℝ) : EReal) ∧
      amapValue μ p ζ = ((amepDualObj d p ζ ((d : ℝ) / (p * ζ ^ p)) : ℝ) : EReal) := by
  have hp0 : 0 < p := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let α_opt : ℝ := (d : ℝ) / (p * ζ ^ p)
  have hα_opt : 0 < α_opt := by positivity
  have hcost : avgTransportCost p μ (gibbsKernel d p α_opt) = ζ ^ p := by
    have _ := hμ.isProbabilityMeasure
    rw [(avgTransportCost_gibbsKernel hp0 hα_opt μ).2]
    dsimp only [α_opt]
    field_simp [hp0.ne', hd_pos.ne', (Real.rpow_pos_of_pos hζ p).ne']
  exact (amep_radonNikodym_kkt (d := d) hp hα_opt).2 hμ hcost.le
    (by rw [hcost, sub_self, mul_zero])

/-- **A-MEP strong duality** (`proposition:DRE`, strong duality):
for `d ≥ 1`, `1 ≤ p`, `0 < ζ`, and `μ ∈ 𝒫ₚ(ℝᵈ)`,
`amapValue μ p ζ = ⨅ (α : ℝ) (_ : 0 < α), EReal.coe (amepDualObj d p ζ α)`. -/
theorem amep_dual_strong_duality [NeZero d] {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 < ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ) :
    amapValue μ p ζ =
      ⨅ (α : ℝ) (_ : 0 < α), ((amepDualObj d p ζ α : ℝ) : EReal) := by
  have hp0 : 0 < p := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hα_opt : 0 < (d : ℝ) / (p * ζ ^ p) := by positivity
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun α hα ↦ ?_
    rw [amapValue_def]
    exact iSup₂_le fun κ hκ ↦ amep_dual_weak_duality hp hα hμ hκ
  · rw [(amep_opt_kkt hp hζ hμ).2.2]
    exact iInf₂_le _ hα_opt

end AMEPDuality

section AMEPOptimal

variable {d : ℕ}

/-- Normalization constant `C_{d,p,ζ} = (d/p) vol(Bₚᵈ) Γ(d/p) (p/d)^{d/p} ζ^d`. -/
def amepOptConst (d : ℕ) (p ζ : ℝ) : ℝ :=
  ((d : ℝ) / p) * volLpBall d p * Real.Gamma ((d : ℝ) / p) *
    (p / d) ^ ((d : ℝ) / p) * ζ ^ d

theorem amepOptConst_def (d : ℕ) (p ζ : ℝ) :
    amepOptConst d p ζ = ((d : ℝ) / p) * volLpBall d p * Real.Gamma ((d : ℝ) / p) *
      (p / d) ^ ((d : ℝ) / p) * ζ ^ d := by
  rw [amepOptConst]

theorem amepOptConst_pos [NeZero d] {p ζ : ℝ} (hp : 0 < p) (hζ : 0 < ζ) :
    0 < amepOptConst d p ζ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hvol_pos : 0 < volLpBall d p := by
    rw [volLpBall_eq hp]
    have h1 : 0 < Real.Gamma (1 + 1 / p) := Real.Gamma_pos_of_pos (by positivity)
    have h2 : 0 < Real.Gamma (1 + (d : ℝ) / p) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hgam_pos : 0 < Real.Gamma ((d : ℝ) / p) := Real.Gamma_pos_of_pos (by positivity)
  rw [amepOptConst_def]
  positivity

/-- Closed-form optimal value `A_ζ = d/p + log(C_{d,p,ζ})`. -/
def amepOptVal (d : ℕ) (p ζ : ℝ) : ℝ :=
  (d : ℝ) / p + Real.log (amepOptConst d p ζ)

theorem amepOptVal_def (d : ℕ) (p ζ : ℝ) :
    amepOptVal d p ζ = (d : ℝ) / p + Real.log (amepOptConst d p ζ) := by
  rw [amepOptVal]

/-- Generalized Gaussian conditional density achieving A-MEP (`proposition:AMEP`). -/
def genGaussianDensity (d : ℕ) (p ζ : ℝ) (x v : Fin d → ℝ) : ℝ :=
  (amepOptConst d p ζ)⁻¹ *
    Real.exp (-((d : ℝ) / (p * ζ ^ p)) * lpVecNormPow p (x - v))

theorem genGaussianDensity_def (d : ℕ) (p ζ : ℝ) (x v : Fin d → ℝ) :
    genGaussianDensity d p ζ x v = (amepOptConst d p ζ)⁻¹ *
      Real.exp (-((d : ℝ) / (p * ζ ^ p)) * lpVecNormPow p (x - v)) := by
  rw [genGaussianDensity]

/-- Generalized Gaussian conditional kernel `κ⋆(x)` solving A-MEP. -/
def genGaussianKernel (d : ℕ) (p ζ : ℝ) : Kernel (Fin d → ℝ) (Fin d → ℝ) where
  toFun x := volume.withDensity (fun v ↦ ENNReal.ofReal (genGaussianDensity d p ζ x v))
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hfun : (fun x ↦ (volume.withDensity
          (fun v ↦ ENNReal.ofReal (genGaussianDensity d p ζ x v))) s) =
        fun x ↦ ∫⁻ v, (fun p' : (Fin d → ℝ) × (Fin d → ℝ) ↦
          if p'.2 ∈ s then ENNReal.ofReal (genGaussianDensity d p ζ p'.1 p'.2) else 0)
          (x, v) ∂volume := by
      funext x
      rw [withDensity_apply _ hs, ← lintegral_indicator hs]
      refine lintegral_congr fun v ↦ ?_
      by_cases hv : v ∈ s <;> simp [hv]
    rw [hfun]
    have hm : Measurable (fun p' : (Fin d → ℝ) × (Fin d → ℝ) ↦
        if p'.2 ∈ s then ENNReal.ofReal (genGaussianDensity d p ζ p'.1 p'.2) else 0) := by
      refine Measurable.ite (measurable_snd hs) ?_ measurable_const
      exact ((measurable_const.mul ((measurable_const.mul
        ((measurable_lpVecNormPow p).comp
          (measurable_fst.sub measurable_snd))).exp)).ennreal_ofReal)
    exact hm.lintegral_prod_right'

@[simp] theorem genGaussianKernel_apply (d : ℕ) (p ζ : ℝ) (x : Fin d → ℝ) :
    genGaussianKernel d p ζ x =
      volume.withDensity (fun v ↦ ENNReal.ofReal (genGaussianDensity d p ζ x v)) := by
  rw [genGaussianKernel]; rfl

private theorem integral_exp_neg_alpha_opt [NeZero d] {p ζ : ℝ} (hp : 0 < p) (hζ : 0 < ζ) :
    ∫ v : Fin d → ℝ, Real.exp (-((d : ℝ) / (p * ζ ^ p)) * lpVecNormPow p v) =
      amepOptConst d p ζ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let α : ℝ := (d : ℝ) / (p * ζ ^ p)
  have hα : 0 < α := by positivity
  have h0 := integral_exp_neg_mul_lpVecNormPow (d := d) hp hα 0
  simp only [zero_sub, lpVecNormPow_neg] at h0
  rw [h0, amepOptConst_def]
  have hinv : (α ^ ((d : ℝ) / p))⁻¹ = (p / d) ^ ((d : ℝ) / p) * ζ ^ d := by
    dsimp only [α]
    rw [← Real.inv_rpow hα.le, inv_div,
      show p * ζ ^ p / (d : ℝ) = (p / d) * ζ ^ p by ring,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hζ.le p),
      ← Real.rpow_mul hζ.le, mul_div_cancel₀ _ hp.ne', Real.rpow_natCast]
  rw [div_eq_mul_inv, mul_inv, mul_assoc, hinv]
  ring

theorem genGaussianKernel_eq_gibbsKernel [NeZero d] {p ζ : ℝ} (hp : 0 < p) (hζ : 0 < ζ) :
    genGaussianKernel d p ζ = gibbsKernel d p ((d : ℝ) / (p * ζ ^ p)) := by
  ext x s hs
  rw [genGaussianKernel_apply, gibbsKernel_apply, integral_exp_neg_alpha_opt hp hζ]
  rfl

theorem amepDualObj_alpha_opt [NeZero d] {p ζ : ℝ} (hp : 0 < p) (hζ : 0 < ζ) :
    amepDualObj d p ζ ((d : ℝ) / (p * ζ ^ p)) = amepOptVal d p ζ := by
  rw [amepDualObj_def, integral_exp_neg_alpha_opt hp hζ, amepOptVal_def]
  have hζp : ζ ^ p ≠ 0 := (Real.rpow_pos_of_pos hζ p).ne'
  field_simp [hp.ne', hζp]

/-- **Optimal value of A-MEP** (`proposition:AMEP`, value):
for `d ≥ 1`, `1 ≤ p`, `0 < ζ`, and `μ ∈ 𝒫ₚ(ℝᵈ)`,
`amapValue μ p ζ = EReal.coe (d/p + log(C_{d,p,ζ}))`. -/
theorem amep_optimal_value [NeZero d] {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 < ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ) :
    amapValue μ p ζ = ((amepOptVal d p ζ : ℝ) : EReal) := by
  have hp0 : 0 < p := by linarith
  rw [(amep_opt_kkt hp hζ hμ).2.2, amepDualObj_alpha_opt hp0 hζ]

/-- **Optimal kernel of A-MEP** (`proposition:AMEP`, optimizer):
`genGaussianKernel d p ζ` is feasible for A-MEP and attains `amapValue μ p ζ`. -/
theorem amep_optimal_kernel [NeZero d] {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 < ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ) :
    genGaussianKernel d p ζ ∈ AvgFeasible μ p ζ ∧
      condDiffEnt μ (genGaussianKernel d p ζ) = amapValue μ p ζ := by
  have hp0 : 0 < p := by linarith
  have hkkt := amep_opt_kkt hp hζ hμ
  rw [genGaussianKernel_eq_gibbsKernel hp0 hζ]
  exact ⟨hkkt.1, hkkt.2.1.trans hkkt.2.2.symm⟩

/-- **A.e. uniqueness of the A-MEP optimal kernel** (`proposition:AMEP`, uniqueness):
any kernel `κ ∈ AvgFeasible μ p ζ` achieving `amapValue μ p ζ` agrees `μ`-a.e. with
`genGaussianKernel d p ζ`. -/
theorem amep_optimal_kernel_unique [NeZero d] {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 < ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ)
    {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)} (hκ : κ ∈ AvgFeasible μ p ζ)
    (hopt : condDiffEnt μ κ = amapValue μ p ζ) :
    ∀ᵐ x ∂μ, κ x = genGaussianKernel d p ζ x := by
  have hp0 : 0 < p := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hκ' := mem_avgFeasible_iff.mp hκ
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hκM : IsMarkovKernel κ := hκ'.1.isMarkovKernel
  let α_opt : ℝ := (d : ℝ) / (p * ζ ^ p)
  have hα_opt : 0 < α_opt := by positivity
  have _ : IsMarkovKernel (gibbsKernel d p α_opt) := isMarkovKernel_gibbsKernel hp0 hα_opt
  have hdual := condDiffEnt_eq_amepDual_sub_klDiv hp hα_opt hμ hκ'.1
  rw [hopt, amep_optimal_value hp hζ hμ, ← amepDualObj_alpha_opt hp0 hζ, amepDualObj_def,
    integral_exp_neg_alpha_opt hp0 hζ] at hdual
  have hkl0 : klDiv (μ ⊗ₘ κ) (μ ⊗ₘ gibbsKernel d p α_opt) = 0 := by
    by_contra hne
    rcases eq_or_ne (klDiv (μ ⊗ₘ κ) (μ ⊗ₘ gibbsKernel d p α_opt)) ⊤ with htop | hfin
    · rw [htop, EReal.coe_ennreal_top, EReal.sub_top] at hdual
      exact absurd hdual (EReal.coe_ne_bot _)
    · have hpos : 0 < (klDiv (μ ⊗ₘ κ) (μ ⊗ₘ gibbsKernel d p α_opt)).toReal :=
        ENNReal.toReal_pos hne hfin
      rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hdual
      nlinarith [hκ'.2]
  have hcomp_eq : μ ⊗ₘ κ = μ ⊗ₘ gibbsKernel d p α_opt :=
    klDiv_eq_zero_iff.mp hkl0
  have hae := Kernel.ae_eq_of_compProd_eq hcomp_eq
  rw [← genGaussianKernel_eq_gibbsKernel hp0 hζ] at hae
  exact hae

end AMEPOptimal

section GaussianCorollary

variable {d : ℕ}

/-- Gaussian perturbation kernel `κ(x) = 𝒩(x, (ζ²/d) I_d)` on `ℝᵈ` via
`TauCeti.Probability.multivariateGaussian`. -/
def gaussianNoiseKernel (d : ℕ) (ζ : ℝ) : Kernel (Fin d → ℝ) (Fin d → ℝ) where
  toFun x :=
    (multivariateGaussian ((EuclideanSpace.equiv (Fin d) ℝ).symm x)
      ((ζ ^ 2 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))).map
      (EuclideanSpace.equiv (Fin d) ℝ)
  measurable' := by
    have hm1 : Measurable (fun x : Fin d → ℝ ↦
        ((EuclideanSpace.equiv (Fin d) ℝ).symm x,
          (ζ ^ 2 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.prodMk measurable_const
    have hm2 : Measurable (fun x : Fin d → ℝ ↦
        multivariateGaussian ((EuclideanSpace.equiv (Fin d) ℝ).symm x)
          ((ζ ^ 2 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
      measurable_multivariateGaussian.comp hm1
    exact (Measure.measurable_map _ (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable).comp hm2

@[simp] theorem gaussianNoiseKernel_apply (d : ℕ) (ζ : ℝ) (x : Fin d → ℝ) :
    gaussianNoiseKernel d ζ x =
      (multivariateGaussian ((EuclideanSpace.equiv (Fin d) ℝ).symm x)
        ((ζ ^ 2 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))).map
        (EuclideanSpace.equiv (Fin d) ℝ) := by
  rw [gaussianNoiseKernel]; rfl

theorem amepOptVal_two [NeZero d] {ζ : ℝ} (_hζ : 0 < ζ) :
    amepOptVal d 2 ζ = (d : ℝ) / 2 + (d : ℝ) * Real.log (Real.sqrt (2 * π / d) * ζ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rw [amepOptVal_def, amepOptConst_def, volLpBall_eq zero_lt_two]
  have hgam : Real.Gamma (1 + (d : ℝ) / 2) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) := by
    rw [add_comm, Real.Gamma_add_one (div_ne_zero hd_pos.ne' (by norm_num))]
  have hgam_half : Real.Gamma (1 + 1 / (2 : ℝ)) = Real.sqrt π / 2 := by
    rw [add_comm, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hgam_pos : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [hgam, hgam_half]
  have hconst_eq : ((d : ℝ) / 2 * ((2 * (Real.sqrt π / 2)) ^ d /
        ((d : ℝ) / 2 * Real.Gamma ((d : ℝ) / 2))) * Real.Gamma ((d : ℝ) / 2) *
      (2 / (d : ℝ)) ^ ((d : ℝ) / 2) * ζ ^ d) =
      (Real.sqrt (2 * π / d) * ζ) ^ d := by
    have hsqrt_pi : Real.sqrt π ^ d = π ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d, ← Real.rpow_mul Real.pi_pos.le,
        show (1 / 2 : ℝ) * d = (d : ℝ) / 2 by ring]
    have h2pi : (Real.sqrt (2 * π / d)) ^ d = Real.sqrt π ^ d * (2 / (d : ℝ)) ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * d = (d : ℝ) / 2 by ring,
        show (2 * π / d : ℝ) = π * (2 / d) by ring,
        Real.mul_rpow Real.pi_pos.le (by positivity), hsqrt_pi]
    have h2sq : (2 * (Real.sqrt π / 2)) ^ d = Real.sqrt π ^ d := by
      congr 1
      ring
    calc ((d : ℝ) / 2 * ((2 * (Real.sqrt π / 2)) ^ d /
          ((d : ℝ) / 2 * Real.Gamma ((d : ℝ) / 2))) * Real.Gamma ((d : ℝ) / 2) *
          (2 / (d : ℝ)) ^ ((d : ℝ) / 2) * ζ ^ d)
        = (Real.sqrt π ^ d * (2 / (d : ℝ)) ^ ((d : ℝ) / 2)) * ζ ^ d := by
            rw [h2sq]
            field_simp [hd_pos.ne', hgam_pos.ne']
      _ = (Real.sqrt (2 * π / d)) ^ d * ζ ^ d := by rw [← h2pi]
      _ = (Real.sqrt (2 * π / d) * ζ) ^ d := by rw [← mul_pow]
  rw [hconst_eq, Real.log_pow]

theorem gaussianNoiseKernel_eq_genGaussianKernel [NeZero d] {ζ : ℝ} (hζ : 0 < ζ) :
    gaussianNoiseKernel d ζ = genGaussianKernel d 2 ζ := by
  ext x s hs
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let S : Matrix (Fin d) (Fin d) ℝ := (ζ ^ 2 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS : S.PosDef := Matrix.PosDef.one.smul (by positivity)
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hm_dens := TauCeti.Probability.multivariateGaussian_eq_withDensity hS (e.symm x)
  rw [gaussianNoiseKernel_apply, hm_dens]
  have hvol_e : (volume : Measure (EuclideanSpace ℝ (Fin d))).map e = volume :=
    (PiLp.volume_preserving_ofLp (ι := Fin d)).map_eq
  have hmap_wd := e.toHomeomorph.toMeasurableEquiv.map_withDensity
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (TauCeti.Probability.multivariateGaussianPDF (e.symm x) S)
  have hmap_eq : ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
        (TauCeti.Probability.multivariateGaussianPDF (e.symm x) S)).map e =
      volume.withDensity (fun v ↦
        TauCeti.Probability.multivariateGaussianPDF (e.symm x) S (e.symm v)) := by
    change Measure.map (⇑e.toHomeomorph.toMeasurableEquiv)
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
          (TauCeti.Probability.multivariateGaussianPDF (e.symm x) S)) =
      volume.withDensity fun v ↦
        TauCeti.Probability.multivariateGaussianPDF (e.symm x) S
          (e.toHomeomorph.toMeasurableEquiv.symm v)
    rw [hmap_wd, ← hvol_e]
    rfl
  rw [hmap_eq, genGaussianKernel_apply]
  have hwd_eq : volume.withDensity (fun v ↦
        TauCeti.Probability.multivariateGaussianPDF (e.symm x) S (e.symm v)) =
      volume.withDensity (fun v ↦ ENNReal.ofReal (genGaussianDensity d 2 ζ x v)) := by
    refine withDensity_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    congr 1
    have hdet : S.det = (ζ ^ 2 / (d : ℝ)) ^ d := by
      simp [S, Fintype.card_fin]
    have hS_inv : S⁻¹ = ((d : ℝ) / ζ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      dsimp only [S]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Algebra.mul_smul_comm, one_mul, smul_smul]
      have h1 : (ζ ^ 2 / (d : ℝ)) * ((d : ℝ) / ζ ^ 2) = 1 := by
        field_simp [hd_pos.ne', hζ.ne']
      rw [h1, one_smul]
    have hquad : inner ℝ (e.symm v - e.symm x) (S⁻¹.toEuclideanLin (e.symm v - e.symm x)) / 2 =
        ((d : ℝ) / (2 * ζ ^ (2 : ℝ))) * lpVecNormPow 2 (x - v) := by
      have hnorm_sq : ‖e.symm (v - x)‖ ^ 2 = lpVecNormPow 2 (v - x) := by
        rw [EuclideanSpace.real_norm_sq_eq, lpVecNormPow_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have he_i : (e.symm (v - x)).ofLp i = (v - x) i := rfl
        rw [he_i, ← sq_abs ((v - x) i), Real.rpow_two]
      rw [hS_inv, map_smul, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one,
        LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right,
        real_inner_self_eq_norm_sq, ← map_sub, hnorm_sq, lpVecNormPow_sub_comm (p := 2) v x]
      norm_cast
      ring
    have hconst_dens : (2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) =
        (amepOptConst d 2 ζ)⁻¹ := by
      rw [Fintype.card_fin, hdet]
      have hopt_eq : amepOptConst d 2 ζ = (Real.sqrt (2 * π / d) * ζ) ^ d := by
        have h1 := amepOptVal_two (d := d) hζ
        rw [amepOptVal_def, ← Real.log_pow] at h1
        have hexp := congrArg Real.exp h1
        have ha : Real.exp ((d : ℝ) / 2 + Real.log (amepOptConst d 2 ζ)) =
            Real.exp ((d : ℝ) / 2) * amepOptConst d 2 ζ := by
          rw [Real.exp_add, Real.exp_log (amepOptConst_pos (d := d) zero_lt_two hζ)]
        have hb : Real.exp ((d : ℝ) / 2 + Real.log ((Real.sqrt (2 * π / d) * ζ) ^ d)) =
            Real.exp ((d : ℝ) / 2) * (Real.sqrt (2 * π / d) * ζ) ^ d := by
          rw [Real.exp_add, Real.exp_log (by positivity)]
        rw [ha, hb] at hexp
        exact mul_left_cancel₀ (Real.exp_ne_zero _) hexp
      rw [hopt_eq, ← Real.rpow_natCast (ζ ^ 2 / (d : ℝ)) d, ← Real.rpow_mul (by positivity),
        show (d : ℝ) * (-(1 : ℝ) / 2) = -(d : ℝ) / 2 by ring, ← inv_pow]
      have hpow : (2 * π) ^ (-(d : ℝ) / 2) * (ζ ^ 2 / (d : ℝ)) ^ (-(d : ℝ) / 2) =
          (Real.sqrt (2 * π / d) * ζ)⁻¹ ^ d := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          show (2 * π) * (ζ ^ 2 / (d : ℝ)) = (Real.sqrt (2 * π / d) * ζ) ^ 2 by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; ring,
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by norm_num; ring,
          Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
      exact hpow
    rw [hconst_dens, neg_div, hquad, genGaussianDensity_def]
    simp only [neg_mul]
  rw [hwd_eq]

/-- **Optimal Gaussian kernel for `p = 2` A-MEP** (`corollary:AMEP2`):
for `d ≥ 1`, `0 < ζ`, and `μ ∈ 𝒫₂(ℝᵈ)`, the optimal value is `d/2 + d log(√(2π/d) ζ)` and
`gaussianNoiseKernel d ζ` is the unique optimal perturbation kernel. -/
theorem amep_l2_optimal [NeZero d] {ζ : ℝ} (hζ : 0 < ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment 2 μ) :
    amapValue μ 2 ζ = (((d : ℝ) / 2 + (d : ℝ) * Real.log (Real.sqrt (2 * π / d) * ζ) : ℝ) :
        EReal) ∧
      gaussianNoiseKernel d ζ ∈ AvgFeasible μ 2 ζ ∧
      condDiffEnt μ (gaussianNoiseKernel d ζ) = amapValue μ 2 ζ ∧
      (∀ κ ∈ AvgFeasible μ 2 ζ, condDiffEnt μ κ = amapValue μ 2 ζ →
        ∀ᵐ x ∂μ, κ x = gaussianNoiseKernel d ζ x) := by
  have hval := amep_optimal_value (d := d) (by norm_num) hζ hμ
  rw [amepOptVal_two hζ] at hval
  have hopt := amep_optimal_kernel (d := d) (by norm_num) hζ hμ
  have huniq : ∀ κ ∈ AvgFeasible μ 2 ζ, condDiffEnt μ κ = amapValue μ 2 ζ →
      ∀ᵐ x ∂μ, κ x = genGaussianKernel d 2 ζ x := fun κ hκ hκo ↦
    amep_optimal_kernel_unique (d := d) (by norm_num) hζ hμ hκ hκo
  rw [← gaussianNoiseKernel_eq_genGaussianKernel hζ] at hopt huniq
  exact ⟨hval, hopt.1, hopt.2, huniq⟩

end GaussianCorollary

section LaplaceCorollary

/-- Product Laplace perturbation kernel `κ(x) = ⊗ᵢ Laplace(xᵢ, ζ/d)` on `ℝᵈ` via
`TauCeti.Probability.laplaceMeasure`. -/
def laplaceNoiseKernel (d : ℕ) (ζ : ℝ) : Kernel (Fin d → ℝ) (Fin d → ℝ) where
  toFun x := Measure.pi (fun i : Fin d ↦ TauCeti.Probability.laplaceMeasure (x i) (ζ / d))
  measurable' := by
    classical
    have hfun : (fun x : Fin d → ℝ ↦
        Measure.pi (fun i : Fin d ↦ TauCeti.Probability.laplaceMeasure (x i) (ζ / d))) =
        fun x ↦ volume.withDensity (fun v ↦ ENNReal.ofReal
          (∏ i : Fin d, TauCeti.Probability.laplacePDFReal (x i) (ζ / d) (v i))) := by
      funext x
      have hfam : (fun i : Fin d ↦ TauCeti.Probability.laplaceMeasure (x i) (ζ / d)) =
          fun i ↦ volume.withDensity (fun t ↦
            ENNReal.ofReal (TauCeti.Probability.laplacePDFReal (x i) (ζ / d) t)) := by
        funext i
        rw [TauCeti.Probability.laplaceMeasure_eq_withDensity]
        refine withDensity_congr_ae (ae_of_all _ fun t ↦ ?_)
        exact TauCeti.Probability.laplacePDF_eq_ofReal (x i) (ζ / d) t
      rw [hfam, TauCeti.pi_withDensity (fun _ : Fin d ↦ (volume : Measure ℝ))
        (fun i ↦ (TauCeti.Probability.measurable_laplacePDFReal (x i) (ζ / d)).ennreal_ofReal),
        ← volume_pi]
      refine withDensity_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only
      exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        TauCeti.Probability.laplacePDFReal_nonneg (x i) (ζ / d) (v i)).symm
    rw [hfun]
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hm : Measurable (fun p' : (Fin d → ℝ) × (Fin d → ℝ) ↦
        if p'.2 ∈ s then ENNReal.ofReal
          (∏ i : Fin d, TauCeti.Probability.laplacePDFReal (p'.1 i) (ζ / d) (p'.2 i))
          else 0) := by
      refine Measurable.ite (measurable_snd hs) ?_ measurable_const
      refine Measurable.ennreal_ofReal (Finset.measurable_prod _ fun i _ ↦ ?_)
      by_cases hb : 0 < ζ / (d : ℝ)
      · have heq : (fun p' : (Fin d → ℝ) × (Fin d → ℝ) ↦
            TauCeti.Probability.laplacePDFReal (p'.1 i) (ζ / d) (p'.2 i)) =
            fun p' ↦ (2 * (ζ / d))⁻¹ * Real.exp (-|p'.2 i - p'.1 i| / (ζ / d)) := by
          funext p'
          exact TauCeti.Probability.laplacePDFReal_of_pos hb _ _
        rw [heq]
        fun_prop
      · have heq : (fun p' : (Fin d → ℝ) × (Fin d → ℝ) ↦
            TauCeti.Probability.laplacePDFReal (p'.1 i) (ζ / d) (p'.2 i)) =
            fun _ ↦ 0 := by
          funext p'
          exact TauCeti.Probability.laplacePDFReal_of_nonpos (not_lt.mp hb) _ _
        rw [heq]
        exact measurable_const
    have heq : (fun x ↦ (volume.withDensity (fun v ↦ ENNReal.ofReal
          (∏ i : Fin d, TauCeti.Probability.laplacePDFReal (x i) (ζ / d) (v i)))) s) =
        fun x ↦ ∫⁻ v, (fun p' : (Fin d → ℝ) × (Fin d → ℝ) ↦
          if p'.2 ∈ s then ENNReal.ofReal
            (∏ i : Fin d, TauCeti.Probability.laplacePDFReal (p'.1 i) (ζ / d) (p'.2 i))
            else 0) (x, v) ∂volume := by
      funext x
      rw [withDensity_apply _ hs, ← lintegral_indicator hs]
      refine lintegral_congr fun v ↦ ?_
      by_cases hv : v ∈ s <;> simp [hv]
    rw [heq]
    exact hm.lintegral_prod_right'

@[simp] theorem laplaceNoiseKernel_apply (d : ℕ) (ζ : ℝ) (x : Fin d → ℝ) :
    laplaceNoiseKernel d ζ x =
      Measure.pi (fun i : Fin d ↦ TauCeti.Probability.laplaceMeasure (x i) (ζ / d)) := by
  rw [laplaceNoiseKernel]; rfl

theorem amepOptVal_one {d : ℕ} [NeZero d] {ζ : ℝ} (_hζ : 0 < ζ) :
    amepOptVal d 1 ζ = (d : ℝ) + (d : ℝ) * Real.log (2 * ζ / d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rw [amepOptVal_def, amepOptConst_def, volLpBall_eq zero_lt_one]
  have hgam : Real.Gamma (1 + (d : ℝ)) = (d : ℝ) * Real.Gamma d := by
    rw [add_comm, Real.Gamma_add_one hd_pos.ne']
  have hgam_pos : 0 < Real.Gamma d := Real.Gamma_pos_of_pos hd_pos
  have hgam2 : Real.Gamma (1 + 1 / (1 : ℝ)) = 1 := by
    rw [div_one, Real.Gamma_add_one (one_ne_zero : (1 : ℝ) ≠ 0), Real.Gamma_one, mul_one]
  rw [div_one, hgam, hgam2, mul_one, Real.rpow_natCast]
  have hconst_eq : ((d : ℝ) * ((2 : ℝ) ^ d / ((d : ℝ) * Real.Gamma d)) * Real.Gamma d *
      (1 / (d : ℝ)) ^ d * ζ ^ d) = (2 * ζ / d) ^ d := by
    field_simp [hd_pos.ne', hgam_pos.ne']
    ring
  rw [hconst_eq, Real.log_pow]

theorem laplaceNoiseKernel_eq_genGaussianKernel {d : ℕ} [NeZero d] {ζ : ℝ} (hζ : 0 < ζ) :
    laplaceNoiseKernel d ζ = genGaussianKernel d 1 ζ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hb : 0 < ζ / (d : ℝ) := by positivity
  ext x s hs
  rw [laplaceNoiseKernel_apply, genGaussianKernel_apply]
  have hfam : (fun i : Fin d ↦ TauCeti.Probability.laplaceMeasure (x i) (ζ / d)) =
      fun i ↦ volume.withDensity (fun t ↦
        ENNReal.ofReal (TauCeti.Probability.laplacePDFReal (x i) (ζ / d) t)) := by
    funext i
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity]
    refine withDensity_congr_ae (ae_of_all _ fun t ↦ ?_)
    exact TauCeti.Probability.laplacePDF_eq_ofReal (x i) (ζ / d) t
  rw [hfam, TauCeti.pi_withDensity (fun _ : Fin d ↦ (volume : Measure ℝ))
    (fun i ↦ (TauCeti.Probability.measurable_laplacePDFReal (x i) (ζ / d)).ennreal_ofReal),
    ← volume_pi]
  have hwd_eq : volume.withDensity (fun v ↦
        ∏ i : Fin d, ENNReal.ofReal (TauCeti.Probability.laplacePDFReal (x i) (ζ / d) (v i))) =
      volume.withDensity (fun v ↦ ENNReal.ofReal (genGaussianDensity d 1 ζ x v)) := by
    refine withDensity_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      TauCeti.Probability.laplacePDFReal_nonneg (x i) (ζ / d) (v i)]
    congr 1
    simp_rw [TauCeti.Probability.laplacePDFReal_of_pos hb, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
    have hopt_eq : amepOptConst d 1 ζ = (2 * ζ / d) ^ d := by
      have h1 := amepOptVal_one (d := d) hζ
      rw [amepOptVal_def, div_one, ← Real.log_pow] at h1
      have hexp := congrArg Real.exp h1
      have ha : Real.exp ((d : ℝ) + Real.log (amepOptConst d 1 ζ)) =
          Real.exp d * amepOptConst d 1 ζ := by
        rw [Real.exp_add, Real.exp_log (amepOptConst_pos (d := d) zero_lt_one hζ)]
      have hb' : Real.exp ((d : ℝ) + Real.log ((2 * ζ / d) ^ d)) =
          Real.exp d * (2 * ζ / d) ^ d := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
      rw [ha, hb'] at hexp
      exact mul_left_cancel₀ (Real.exp_ne_zero _) hexp
    rw [genGaussianDensity_def, hopt_eq, Real.rpow_one, one_mul]
    have hexp_eq : (∑ i : Fin d, -|v i - x i| / (ζ / d)) =
        -(d / ζ) * lpVecNormPow 1 (x - v) := by
      rw [lpVecNormPow_eq_sum_abs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.sub_apply, abs_sub_comm]
      field_simp [hζ.ne', hd_pos.ne']
    rw [hexp_eq]
    congr 1
    rw [show (2 * (ζ / (d : ℝ)))⁻¹ ^ d = (2 * ζ / d)⁻¹ ^ d by
      congr 2; ring]
    rw [inv_pow]
  rw [hwd_eq]

/-- **Optimal Laplace kernel for `p = 1` A-MEP** (`corollary:AMEP1`):
for `d ≥ 1`, `0 < ζ`, and `μ ∈ 𝒫₁(ℝᵈ)`, the optimal value is `d + d log(2ζ/d)` and
`laplaceNoiseKernel d ζ` is the unique optimal perturbation kernel. -/
theorem amep_l1_optimal {d : ℕ} [NeZero d] {ζ : ℝ} (hζ : 0 < ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment 1 μ) :
    amapValue μ 1 ζ = (((d : ℝ) + (d : ℝ) * Real.log (2 * ζ / d) : ℝ) : EReal) ∧
      laplaceNoiseKernel d ζ ∈ AvgFeasible μ 1 ζ ∧
      condDiffEnt μ (laplaceNoiseKernel d ζ) = amapValue μ 1 ζ ∧
      (∀ κ ∈ AvgFeasible μ 1 ζ, condDiffEnt μ κ = amapValue μ 1 ζ →
        ∀ᵐ x ∂μ, κ x = laplaceNoiseKernel d ζ x) := by
  have hval := amep_optimal_value (d := d) le_rfl hζ hμ
  rw [amepOptVal_one hζ] at hval
  have hopt := amep_optimal_kernel (d := d) le_rfl hζ hμ
  have huniq : ∀ κ ∈ AvgFeasible μ 1 ζ, condDiffEnt μ κ = amapValue μ 1 ζ →
      ∀ᵐ x ∂μ, κ x = genGaussianKernel d 1 ζ x := fun κ hκ hκo ↦
    amep_optimal_kernel_unique (d := d) le_rfl hζ hμ hκ hκo
  rw [← laplaceNoiseKernel_eq_genGaussianKernel hζ] at hopt huniq
  exact ⟨hval, hopt.1, hopt.2, huniq⟩

end LaplaceCorollary

end Papers.arxiv_2611_12752
