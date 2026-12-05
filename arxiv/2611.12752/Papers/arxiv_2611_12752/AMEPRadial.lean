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


public import Papers.arxiv_2611_12752.Defs

import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Gamma

/-!
# A-MEP Radial Integrals, Variational Identities, and `ℓ_∞` Case

Helper identities for `Papers.«arxiv-2611.12752».AMEP`: equivalent conditional entropy
representation, Donsker-Varadhan identities, radial `ℓₚ`-exponential integrals and unit ball
volumes, and the hard `ℓ_∞`-constrained maximum entropy principle (`corollary:AMEPinfty`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real InformationTheory Set
open scoped ENNReal NNReal Topology Pointwise

namespace Papers.arxiv_2611_12752

section EquivalentFormulation

variable {d : ℕ}

/-- **Equivalent representation of conditional differential entropy**
(`lemma:equivalent_formulation`): for a joint law `μ ⊗ₘ κ` whose `V`-marginal `κ ∘ₘ μ` has
Lebesgue density `pV`, under integrability of `-log ∘ pV` and finiteness of `jointMutualInfo μ κ`,
`condDiffEnt μ κ = EReal.coe (∫ x, (∫ v, -log (pV v) ∂(κ x)) -`
`(klDiv (κ x) (κ ∘ₘ μ)).toReal ∂μ)`. -/
theorem equivalent_formulation {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ]
    {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)} [IsMarkovKernel κ]
    {pV : (Fin d → ℝ) → ℝ} (hpV_meas : Measurable pV) (hpV_nonneg : ∀ v, 0 ≤ pV v)
    (hdens : κ ∘ₘ μ = volume.withDensity (fun v ↦ ENNReal.ofReal (pV v)))
    (hlog_int : Integrable (fun v ↦ -Real.log (pV v)) (κ ∘ₘ μ))
    (hkl_fin : jointMutualInfo μ κ ≠ ⊤) :
    condDiffEnt μ κ =
      ((∫ x, (∫ v, -Real.log (pV v) ∂(κ x)) - (klDiv (κ x) (κ ∘ₘ μ)).toReal ∂μ : ℝ) :
        EReal) := by
  have hkl_prod : klDiv (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) ≠ ⊤ := by
    rwa [← jointMutualInfo_eq_klDiv]
  have hac_joint : μ ⊗ₘ κ ≪ μ.prod (κ ∘ₘ μ) := by
    by_contra hnot
    exact hkl_prod (klDiv_of_not_ac hnot)
  have hllr_int : Integrable (llr (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ))) (μ ⊗ₘ κ) := by
    by_contra hnot
    exact hkl_prod (klDiv_of_not_integrable hnot)
  have hprod_dens : μ.prod (κ ∘ₘ μ) =
      (μ.prod (volume : Measure (Fin d → ℝ))).withDensity
        (fun z ↦ ENNReal.ofReal (pV z.2)) := by
    have h1 : μ = μ.withDensity (fun _ ↦ 1) := by simp
    conv_lhs =>
      rw [hdens]
      arg 1
      rw [h1]
    rw [MeasureTheory.prod_withDensity measurable_const hpV_meas.ennreal_ofReal]
    simp
  have hac_marg : μ.prod (κ ∘ₘ μ) ≪ μ.prod (volume : Measure (Fin d → ℝ)) := by
    rw [hprod_dens]
    exact withDensity_absolutelyContinuous _ _
  have hac_vol : μ ⊗ₘ κ ≪ μ.prod (volume : Measure (Fin d → ℝ)) :=
    hac_joint.trans hac_marg
  have hrn_marg :
      (μ.prod (κ ∘ₘ μ)).rnDeriv (μ.prod (volume : Measure (Fin d → ℝ))) =ᵐ[μ.prod volume]
        fun z ↦ ENNReal.ofReal (pV z.2) :=
    hprod_dens ▸ Measure.rnDeriv_withDensity (μ.prod volume)
      (hpV_meas.ennreal_ofReal.comp measurable_snd)
  have hrn_chain : (μ ⊗ₘ κ).rnDeriv (μ.prod (volume : Measure (Fin d → ℝ))) =ᵐ[μ.prod volume]
      fun z ↦ (μ ⊗ₘ κ).rnDeriv (μ.prod (κ ∘ₘ μ)) z *
        (μ.prod (κ ∘ₘ μ)).rnDeriv (μ.prod (volume : Measure (Fin d → ℝ))) z :=
    (Measure.rnDeriv_mul_rnDeriv hac_joint).symm
  have hlog_comp : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ -Real.log (pV z.2))
      (μ ⊗ₘ κ) := by
    rw [← Measure.snd_compProd (μ := μ) (κ := κ), Measure.snd] at hlog_int
    exact (integrable_map_measure hlog_int.aestronglyMeasurable
      measurable_snd.aemeasurable).mp hlog_int
  have hllr_eq : llr (μ ⊗ₘ κ) (μ.prod (volume : Measure (Fin d → ℝ))) =ᵐ[μ ⊗ₘ κ]
      fun z ↦ llr (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) z + Real.log (pV z.2) := by
    have hrn_pos1 : ∀ᵐ z ∂(μ ⊗ₘ κ), 0 < (μ ⊗ₘ κ).rnDeriv (μ.prod (κ ∘ₘ μ)) z :=
      Measure.rnDeriv_pos hac_joint
    have hrn_lt1 : ∀ᵐ z ∂(μ ⊗ₘ κ), (μ ⊗ₘ κ).rnDeriv (μ.prod (κ ∘ₘ μ)) z < ⊤ :=
      hac_joint.ae_le (Measure.rnDeriv_lt_top _ _)
    have hrn_pos2 : ∀ᵐ z ∂(μ ⊗ₘ κ), 0 < ENNReal.ofReal (pV z.2) := by
      have hm : ∀ᵐ v ∂(κ ∘ₘ μ), 0 < ENNReal.ofReal (pV v) := by
        have hp : ∀ᵐ v ∂(κ ∘ₘ μ), 0 < (κ ∘ₘ μ).rnDeriv volume v :=
          Measure.rnDeriv_pos (hdens ▸ withDensity_absolutelyContinuous _ _)
        have hr : (κ ∘ₘ μ).rnDeriv volume =ᵐ[volume] fun v ↦ ENNReal.ofReal (pV v) :=
          hdens ▸ Measure.rnDeriv_withDensity volume hpV_meas.ennreal_ofReal
        filter_upwards [hp, (hdens ▸ withDensity_absolutelyContinuous _ _).ae_le hr] with v h1 h2
        exact h2 ▸ h1
      rw [← Measure.snd_compProd (μ := μ) (κ := κ), Measure.snd] at hm
      exact ae_of_ae_map measurable_snd.aemeasurable hm
    filter_upwards [hac_vol.ae_le hrn_chain, hac_vol.ae_le hrn_marg,
      hrn_pos1, hrn_lt1, hrn_pos2] with z hch hmg hp1 hl1 hp2
    simp only [llr_def, hch, hmg, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hpV_nonneg z.2)]
    have hpos1 : 0 < ((μ ⊗ₘ κ).rnDeriv (μ.prod (κ ∘ₘ μ)) z).toReal :=
      ENNReal.toReal_pos hp1.ne' hl1.ne
    have hpos2 : 0 < pV z.2 := (ENNReal.ofReal_pos.mp hp2)
    exact Real.log_mul hpos1.ne' hpos2.ne'
  have hllr_vol_int : Integrable (llr (μ ⊗ₘ κ) (μ.prod (volume : Measure (Fin d → ℝ))))
      (μ ⊗ₘ κ) :=
    (hllr_int.add hlog_comp.neg).congr (hllr_eq.mono fun z hz ↦ by simp [hz])
  have hrn_log_int : Integrable
      (fun z ↦ ((μ ⊗ₘ κ).rnDeriv (μ.prod (volume : Measure (Fin d → ℝ))) z).toReal *
        Real.log ((μ ⊗ₘ κ).rnDeriv (μ.prod (volume : Measure (Fin d → ℝ))) z).toReal)
      (μ.prod (volume : Measure (Fin d → ℝ))) :=
    (integrable_rnDeriv_smul_iff hac_vol).mpr hllr_vol_int
  rw [condDiffEnt_def, relDiffEntropy_eq_neg_integral_llr hac_vol hrn_log_int]
  congr 1
  have hllr_eq' : llr (μ ⊗ₘ κ) (μ.prod (volume : Measure (Fin d → ℝ))) =ᵐ[μ ⊗ₘ κ]
      fun z ↦ llr (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) z - (-Real.log (pV z.2)) :=
    hllr_eq.mono fun z hz ↦ by simp [hz, sub_neg_eq_add]
  rw [integral_congr_ae hllr_eq', integral_sub hllr_int hlog_comp, neg_sub]
  have h1 : ∫ z : (Fin d → ℝ) × (Fin d → ℝ), -Real.log (pV z.2) ∂(μ ⊗ₘ κ) =
      ∫ x, ∫ v, -Real.log (pV v) ∂(κ x) ∂μ :=
    Measure.integral_compProd hlog_comp
  have hmeas_kl : Measurable (fun x ↦ klDiv (κ x) (κ ∘ₘ μ)) :=
    ProbabilityTheory.Kernel.measurable_klDiv κ (Kernel.const (Fin d → ℝ) (κ ∘ₘ μ))
  have hlint_kl : ∫⁻ x, klDiv (κ x) (κ ∘ₘ μ) ∂μ ≠ ⊤ := by
    rwa [← jointMutualInfo_eq_lintegral_klDiv]
  have hint_kl : Integrable (fun x ↦ (klDiv (κ x) (κ ∘ₘ μ)).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hmeas_kl.aemeasurable hlint_kl
  have h2 : ∫ z : (Fin d → ℝ) × (Fin d → ℝ), llr (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) z ∂(μ ⊗ₘ κ) =
      ∫ x, (klDiv (κ x) (κ ∘ₘ μ)).toReal ∂μ := by
    have hkl_eq : (jointMutualInfo μ κ).toReal =
        ∫ z, llr (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) z ∂(μ ⊗ₘ κ) := by
      rw [jointMutualInfo_eq_klDiv, klDiv_of_ac_of_integrable hac_joint hllr_int]
      simp only [probReal_univ, add_sub_cancel_right]
      have hnn : 0 ≤ ∫ z, llr (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) z ∂(μ ⊗ₘ κ) := by
        simpa using integral_llr_add_sub_measure_univ_nonneg hac_joint hllr_int
      exact ENNReal.toReal_ofReal hnn
    rw [← hkl_eq, jointMutualInfo_eq_lintegral_klDiv,
      integral_toReal hmeas_kl.aemeasurable (ae_lt_top hmeas_kl hlint_kl)]
  have hlog_x : Integrable (fun x ↦ ∫ v, -Real.log (pV v) ∂(κ x)) μ := by
    simpa using hlog_comp.integral_compProd
  rw [h1, h2, ← integral_sub hlog_x hint_kl]

end EquivalentFormulation

section DonskerVaradhan

variable {Θ : Type*} [MeasurableSpace Θ]

/-- **Donsker-Varadhan / Gibbs attainment** (`lemma:DV`, part 1 attainment): for a probability
measure `P` and potential `f` with `exp ∘ f ∈ L¹(P)` and `f ∈ L¹(P.tilted f)`, the tilted Gibbs
measure `P.tilted f` attains `log ∫ exp f dP = ∫ f d(P.tilted f) - KL(P.tilted f ‖ P)`. -/
theorem donsker_varadhan_log_mgf_attained {P : Measure Θ} [IsProbabilityMeasure P] {f : Θ → ℝ}
    (hf : AEMeasurable f P) (hef : Integrable (fun θ ↦ Real.exp (f θ)) P)
    (hft : Integrable f (P.tilted f)) :
    ((∫ θ, f θ ∂(P.tilted f) : ℝ) : EReal) - (klDiv (P.tilted f) P : EReal) =
      ((Real.log (∫ θ, Real.exp (f θ) ∂P) : ℝ) : EReal) := by
  have _ : IsProbabilityMeasure (P.tilted f) := isProbabilityMeasure_tilted hef
  have hac : P.tilted f ≪ P := tilted_absolutelyContinuous P f
  have hllr_ae : llr (P.tilted f) P =ᵐ[P.tilted f]
      fun θ ↦ f θ - Real.log (∫ y, Real.exp (f y) ∂P) := by
    have h1 := llr_tilted_left (μ := P) (ν := P) Measure.AbsolutelyContinuous.rfl hef hf
    have h2 : llr P P =ᵐ[P] 0 := llr_self P
    refine hac.ae_le ?_
    filter_upwards [h1, h2] with θ hθ1 hθ2
    simp only [hθ1, hθ2, Pi.zero_apply, add_zero]
  have hllr : Integrable (llr (P.tilted f) P) (P.tilted f) :=
    (hft.sub (integrable_const _)).congr hllr_ae.symm
  have hint_llr : ∫ θ, llr (P.tilted f) P θ ∂(P.tilted f) =
      ∫ θ, f θ ∂(P.tilted f) - Real.log (∫ θ, Real.exp (f θ) ∂P) := by
    rw [integral_congr_ae hllr_ae,
      integral_sub hft (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hnn : 0 ≤ ∫ θ, f θ ∂(P.tilted f) - Real.log (∫ θ, Real.exp (f θ) ∂P) := by
    rw [← hint_llr]
    simpa using integral_llr_add_sub_measure_univ_nonneg hac hllr
  rw [klDiv_of_ac_of_integrable hac hllr]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [hint_llr, EReal.coe_ennreal_ofReal, max_eq_left hnn, ← EReal.coe_sub]
  congr 1
  ring

/-- **Donsker-Varadhan / Gibbs variational formula for log-MGF** (`lemma:DV`, first identity):
`log ∫ exp f dP = sup_{Q ≪ P} (∫ f dQ - KL(Q ‖ P))`. -/
theorem donsker_varadhan_log_mgf_eq_sup {P : Measure Θ} [IsProbabilityMeasure P] {f : Θ → ℝ}
    (hf : AEMeasurable f P) (hef : Integrable (fun θ ↦ Real.exp (f θ)) P)
    (hft : Integrable f (P.tilted f)) :
    ((Real.log (∫ θ, Real.exp (f θ) ∂P) : ℝ) : EReal) =
      ⨆ (Q : Measure Θ) (_ : IsProbabilityMeasure Q) (_ : Q ≪ P) (_ : Integrable f Q),
        ((∫ θ, f θ ∂Q : ℝ) : EReal) - (klDiv Q P : EReal) := by
  refine le_antisymm ?_ ?_
  · have hP : IsProbabilityMeasure (P.tilted f) := isProbabilityMeasure_tilted hef
    have hac : P.tilted f ≪ P := tilted_absolutelyContinuous P f
    rw [← donsker_varadhan_log_mgf_attained hf hef hft]
    exact le_iSup₂_of_le (P.tilted f) hP
      (le_iSup₂_of_le hac hft le_rfl)
  · refine iSup₂_le fun Q hQ ↦ iSup₂_le fun _ hfQ ↦ ?_
    have hle := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hfQ hef
    rcases eq_or_ne (klDiv Q P) ⊤ with htop | hfin
    · simp [htop]
    · rw [ENNReal.ofReal_le_iff_le_toReal hfin] at hle
      rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith

/-- **Donsker-Varadhan variational formula for KL divergence** (`lemma:DV`, second identity):
`KL(Q ‖ P) = sup_f (∫ f dQ - log ∫ exp f dP)`. -/
theorem donsker_varadhan_kl_eq_sup (Q P : Measure Θ) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] :
    klDiv Q P =
      ⨆ (f : Θ → ℝ) (_ : Measurable f) (_ : Integrable f Q)
        (_ : Integrable (fun θ ↦ Real.exp (f θ)) P),
        ENNReal.ofReal (∫ θ, f θ ∂Q - Real.log (∫ θ, Real.exp (f θ) ∂P)) := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp]
    refine iSup₂_le fun f hf_meas ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
    have hfQ : Integrable f Q := Integrable.of_bound hf_meas.aestronglyMeasurable C
      (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hC θ)
    have heP : Integrable (fun θ ↦ Real.exp (f θ)) P :=
      Integrable.of_bound (hf_meas.exp).aestronglyMeasurable (Real.exp C)
        (ae_of_all _ fun θ ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hC θ)))
    exact le_iSup₂_of_le f hf_meas (le_iSup₂_of_le hfQ heP le_rfl)
  · refine iSup₂_le fun f _ ↦ iSup₂_le fun hfQ heP ↦ ?_
    exact TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hfQ heP

/-- **Attainment in the Donsker-Varadhan formula for KL divergence** (`lemma:DV`, second
identity attainment): when `Q ≪ P`, `P ≪ Q`, and `llr Q P ∈ L¹(Q)`, the supremum is attained at
`f⋆ = llr Q P`. -/
theorem donsker_varadhan_kl_attained {Q P : Measure Θ} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (hQP : Q ≪ P) (hPQ : P ≪ Q) (hint : Integrable (llr Q P) Q) :
    Integrable (fun θ ↦ Real.exp (llr Q P θ)) P ∧
      ENNReal.ofReal
        (∫ θ, llr Q P θ ∂Q - Real.log (∫ θ, Real.exp (llr Q P θ) ∂P)) = klDiv Q P := by
  have hexp_ae : (fun θ ↦ Real.exp (llr Q P θ)) =ᵐ[P] fun θ ↦ (Q.rnDeriv P θ).toReal :=
    exp_llr_of_ac' Q P hPQ
  have hexp_int : Integrable (fun θ ↦ Real.exp (llr Q P θ)) P :=
    (Measure.integrable_toReal_rnDeriv (μ := Q) (ν := P)).congr hexp_ae.symm
  refine ⟨hexp_int, ?_⟩
  have hZ : ∫ θ, Real.exp (llr Q P θ) ∂P = 1 := by
    rw [integral_congr_ae hexp_ae, Measure.integral_toReal_rnDeriv hQP, probReal_univ]
  rw [hZ, Real.log_one, sub_zero, klDiv_of_ac_of_integrable hQP hint]
  simp

end DonskerVaradhan

section RadialIntegral

variable {d : ℕ}

/-- Volume of the unit `ℓₚ` ball `Bₚᵈ = {u ∈ ℝᵈ | ‖u‖ₚ ≤ 1}` in `ℝᵈ`. -/
def volLpBall (d : ℕ) (p : ℝ) : ℝ :=
  (volume {u : Fin d → ℝ | lpVecNorm p u ≤ 1}).toReal

theorem volLpBall_def (d : ℕ) (p : ℝ) :
    volLpBall d p = (volume {u : Fin d → ℝ | lpVecNorm p u ≤ 1}).toReal := by
  rw [volLpBall]

private theorem integrable_exp_neg_abs_rpow {p : ℝ} (hp : 0 < p) :
    Integrable (fun t : ℝ ↦ Real.exp (-|t| ^ p)) volume := by
  have hg := (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff (p := p) (q := 0) hp).mpr
    (by norm_num)
  simpa using hg

private theorem integral_exp_neg_abs_rpow {p : ℝ} (hp : 0 < p) :
    ∫ t : ℝ, Real.exp (-|t| ^ p) = 2 * Real.Gamma (1 + 1 / p) := by
  have hg := TauCeti.integral_abs_rpow_mul_exp_neg_abs_rpow (p := p) (q := 0) hp (by norm_num)
  simp only [Real.rpow_zero, one_mul, zero_add] at hg
  rw [hg, add_comm, Real.Gamma_add_one (one_div_ne_zero hp.ne')]
  ring

private theorem exp_neg_mul_abs_rpow_eq_comp {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    (fun t : ℝ ↦ Real.exp (-α * |t| ^ p)) = fun t : ℝ ↦ Real.exp (-|α ^ (1 / p) * t| ^ p) := by
  have hc : 0 < α ^ (1 / p) := Real.rpow_pos_of_pos hα (1 / p)
  have hcp : (α ^ (1 / p)) ^ p = α := by
    rw [← Real.rpow_mul hα.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  funext t
  rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg t), hcp, neg_mul]

private theorem integrable_exp_neg_mul_abs_rpow {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    Integrable (fun t : ℝ ↦ Real.exp (-α * |t| ^ p)) volume := by
  rw [exp_neg_mul_abs_rpow_eq_comp hp hα]
  exact (integrable_exp_neg_abs_rpow hp).comp_mul_left' (Real.rpow_pos_of_pos hα (1 / p)).ne'

private theorem integral_exp_neg_mul_abs_rpow {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    ∫ t : ℝ, Real.exp (-α * |t| ^ p) = 2 * Real.Gamma (1 + 1 / p) / α ^ (1 / p) := by
  have hc : 0 < α ^ (1 / p) := Real.rpow_pos_of_pos hα (1 / p)
  rw [exp_neg_mul_abs_rpow_eq_comp hp hα,
    Measure.integral_comp_mul_left (fun s : ℝ ↦ Real.exp (-|s| ^ p)) (α ^ (1 / p)),
    abs_of_pos (inv_pos.mpr hc), integral_exp_neg_abs_rpow hp, smul_eq_mul, inv_mul_eq_div]

theorem integrable_exp_neg_mul_lpVecNormPow {p α : ℝ} (hp : 0 < p) (hα : 0 < α)
    (x : Fin d → ℝ) :
    Integrable (fun v : Fin d → ℝ ↦ Real.exp (-α * lpVecNormPow p (x - v))) volume := by
  have htr : Integrable (fun u : Fin d → ℝ ↦ Real.exp (-α * lpVecNormPow p u)) volume := by
    have hrew : (fun u : Fin d → ℝ ↦ Real.exp (-α * lpVecNormPow p u)) =
        fun u ↦ ∏ i : Fin d, Real.exp (-α * |u i| ^ p) := by
      funext u
      rw [lpVecNormPow_def, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [neg_mul]
    rw [hrew]
    exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_abs_rpow hp hα
  simpa only [sub_eq_add_neg, neg_add_rev] using htr.comp_sub_left x

theorem integral_exp_neg_mul_lpVecNormPow_prod {p α : ℝ} (hp : 0 < p) (hα : 0 < α)
    (x : Fin d → ℝ) :
    ∫ v : Fin d → ℝ, Real.exp (-α * lpVecNormPow p (x - v)) =
      (2 * Real.Gamma (1 + 1 / p)) ^ d / α ^ ((d : ℝ) / p) := by
  have htr : ∫ v : Fin d → ℝ, Real.exp (-α * lpVecNormPow p (x - v)) =
      ∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p u) :=
    integral_sub_left_eq_self (fun u : Fin d → ℝ ↦ Real.exp (-α * lpVecNormPow p u)) volume x
  have hrew : (fun u : Fin d → ℝ ↦ Real.exp (-α * lpVecNormPow p u)) =
      fun u ↦ ∏ i : Fin d, Real.exp (-α * |u i| ^ p) := by
    funext u
    rw [lpVecNormPow_def, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [neg_mul]
  rw [htr, hrew, integral_fintype_prod_volume_eq_pow (fun t : ℝ ↦ Real.exp (-α * |t| ^ p)),
    Fintype.card_fin, integral_exp_neg_mul_abs_rpow hp hα, div_pow,
    ← Real.rpow_natCast (α ^ (1 / p)) d, ← Real.rpow_mul hα.le, one_div_mul_eq_div]

private theorem integral_exp_neg_lpVecNormPow_eq_volLpBall_mul_Gamma {p : ℝ}
    (hp : 0 < p) :
    ∫ u : Fin d → ℝ, Real.exp (-lpVecNormPow p u) =
      volLpBall d p * Real.Gamma (1 + (d : ℝ) / p) := by
  have hint := integrable_exp_neg_mul_lpVecNormPow (d := d) hp zero_lt_one 0
  have hint' : Integrable (fun u : Fin d → ℝ ↦ Real.exp (-lpVecNormPow p u)) volume := by
    simpa using hint
  have hnn : ∀ u : Fin d → ℝ, 0 ≤ Real.exp (-lpVecNormPow p u) := fun _ ↦ (Real.exp_pos _).le
  have hlayer : ∫⁻ u : Fin d → ℝ, ENNReal.ofReal (Real.exp (-lpVecNormPow p u)) =
      ∫⁻ t in Ioi (0 : ℝ), volume {u : Fin d → ℝ | t ≤ Real.exp (-lpVecNormPow p u)} :=
    lintegral_eq_lintegral_meas_le volume (ae_of_all _ hnn)
      ((measurable_lpVecNormPow p).neg.exp).aemeasurable
  have hsub : ∀ t ∈ Ioi (1 : ℝ),
      {u : Fin d → ℝ | t ≤ Real.exp (-lpVecNormPow p u)} = ∅ := by
    intro t ht
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have h1 : Real.exp (-lpVecNormPow p u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (lpVecNormPow_nonneg p u))
    exact h1.trans_lt ht
  have hmeas_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      volume {u : Fin d → ℝ | t ≤ Real.exp (-lpVecNormPow p u)} =
        ENNReal.ofReal ((-Real.log t) ^ ((d : ℝ) / p)) *
          volume {u : Fin d → ℝ | lpVecNorm p u ≤ 1} := by
    intro t ht
    have hr_pos : 0 < (-Real.log t) ^ (1 / p) :=
      Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg ht.1 ht.2)) (1 / p)
    let r : ℝ := (-Real.log t) ^ (1 / p)
    have hset : {u : Fin d → ℝ | t ≤ Real.exp (-lpVecNormPow p u)} =
        r • {u : Fin d → ℝ | lpVecNorm p u ≤ 1} := by
      ext u
      rw [Set.mem_ofPred_eq, Set.mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne', Set.mem_ofPred_eq]
      rw [← Real.log_le_log_iff ht.1 (Real.exp_pos _), Real.log_exp, le_neg,
        ← lpVecNormPow_rpow_one_div p hp]
      have hscale : lpVecNorm p (r⁻¹ • u) = r⁻¹ * lpVecNorm p u := by
        have hterm : ∀ i : Fin d, |(r⁻¹ • u) i| ^ p = r⁻¹ ^ p * |u i| ^ p := fun i ↦ by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr_pos),
            Real.mul_rpow (inv_pos.mpr hr_pos).le (abs_nonneg _)]
        rw [lpVecNorm_def, lpVecNormPow_def, lpVecNorm_def, lpVecNormPow_def]
        simp_rw [hterm, ← Finset.mul_sum]
        rw [Real.mul_rpow (Real.rpow_nonneg (inv_pos.mpr hr_pos).le p)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
          ← Real.rpow_mul (inv_pos.mpr hr_pos).le, mul_one_div_cancel hp.ne', Real.rpow_one]
      rw [hscale, inv_mul_le_one₀ hr_pos]
      have hrp : r ^ p = -Real.log t := by
        dsimp only [r]
        rw [← Real.rpow_mul (neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)),
          one_div_mul_cancel hp.ne', Real.rpow_one]
      rw [← Real.rpow_le_rpow_iff (lpVecNorm_nonneg p u) hr_pos.le hp, hrp]
    rw [hset, Measure.addHaar_smul_of_nonneg volume hr_pos.le, Module.finrank_pi,
      Fintype.card_fin]
    congr 2
    rw [← Real.rpow_natCast ((-Real.log t) ^ (1 / p)) d,
      ← Real.rpow_mul (neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)),
      one_div_mul_eq_div]
  have hIoi_split : ∫⁻ t in Ioi (0 : ℝ),
      volume {u : Fin d → ℝ | t ≤ Real.exp (-lpVecNormPow p u)} =
      ∫⁻ t in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((-Real.log t) ^ ((d : ℝ) / p)) *
          volume {u : Fin d → ℝ | lpVecNorm p u ≤ 1} := by
    have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have h0 : ∫⁻ t in Ioi (1 : ℝ),
        volume {u : Fin d → ℝ | t ≤ Real.exp (-lpVecNormPow p u)} = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ by rw [hsub t ht, measure_empty])]
      simp
    rw [h0, add_zero, restrict_Ioo_eq_restrict_Ioc.symm]
    exact setLIntegral_congr_fun measurableSet_Ioo hmeas_eq
  have himg : (fun s : ℝ ↦ Real.exp (-s)) '' Ioi 0 = Ioo (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)⟩
    · rintro ⟨ht0, ht1⟩
      refine ⟨-Real.log t, neg_pos.mpr (Real.log_neg ht0 ht1), ?_⟩
      rw [neg_neg, Real.exp_log ht0]
  have hgam_lint : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log t) ^ ((d : ℝ) / p)) =
      ENNReal.ofReal (Real.Gamma (1 + (d : ℝ) / p)) := by
    rw [← himg]
    have hch := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ))
      (f := fun s : ℝ ↦ Real.exp (-s))
      (f' := fun s : ℝ ↦ -Real.exp (-s)) measurableSet_Ioi
      (fun s _ ↦ ((hasDerivAt_id s).neg.exp).congr_deriv (by simp) |>.hasDerivWithinAt)
      (fun x _ y _ h ↦ neg_injective (Real.exp_injective h))
      (fun t ↦ ENNReal.ofReal ((-Real.log t) ^ ((d : ℝ) / p)))
    rw [hch]
    have hcongr : ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (|-Real.exp (-s)|) *
          ENNReal.ofReal ((-Real.log (Real.exp (-s))) ^ ((d : ℝ) / p)) =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s) * s ^ (1 + (d : ℝ) / p - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [abs_neg, abs_of_pos (Real.exp_pos _), Real.log_exp, neg_neg, add_sub_cancel_left,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [hcongr]
    have hG := Real.Gamma_eq_integral (s := 1 + (d : ℝ) / p) (by positivity)
    have hint_G : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * s ^ (1 + (d : ℝ) / p - 1)) (Ioi 0) := by
      have h1 := integrableOn_rpow_mul_exp_neg_rpow (s := (d : ℝ) / p) (p := 1)
        (by linarith [show (0 : ℝ) ≤ (d : ℝ) / p by positivity]) zero_lt_one
      refine h1.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
      simp only [Real.rpow_one, add_sub_cancel_left, mul_comm]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_G
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hs) _)),
      ← hG]
  have hgam_pos : 0 < Real.Gamma (1 + (d : ℝ) / p) := Real.Gamma_pos_of_pos (by positivity)
  have hlhs_fin : ∫⁻ u : Fin d → ℝ, ENNReal.ofReal (Real.exp (-lpVecNormPow p u)) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint' (ae_of_all _ hnn)]
    exact ENNReal.ofReal_ne_top
  have hprod_eq : ∫⁻ u : Fin d → ℝ, ENNReal.ofReal (Real.exp (-lpVecNormPow p u)) =
      ENNReal.ofReal (Real.Gamma (1 + (d : ℝ) / p)) *
        volume {u : Fin d → ℝ | lpVecNorm p u ≤ 1} := by
    have hm : Measurable (fun t : ℝ ↦ ENNReal.ofReal ((-Real.log t) ^ ((d : ℝ) / p))) :=
      (Real.measurable_log.neg.pow_const _).ennreal_ofReal
    rw [hlayer, hIoi_split]
    rw [lintegral_mul_const (volume {u : Fin d → ℝ | lpVecNorm p u ≤ 1}) hm, hgam_lint]
  have hball_ne_top : volume {u : Fin d → ℝ | lpVecNorm p u ≤ 1} ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hgam_pos).ne'] at hprod_eq
    exact hlhs_fin hprod_eq
  rw [← ofReal_integral_eq_lintegral_ofReal hint' (ae_of_all _ hnn)] at hprod_eq
  have htoReal := congrArg ENNReal.toReal hprod_eq
  rw [ENNReal.toReal_ofReal (integral_nonneg hnn), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hgam_pos.le, ← volLpBall_def, mul_comm] at htoReal
  exact htoReal

/-- **Closed-form volume of the unit `ℓₚ` ball** (`proposition:lq_radial_integral`, part 1):
for `0 < p`, `vol(Bₚᵈ) = (2 Γ(1 + 1/p))^d / Γ(1 + d/p)`. -/
theorem volLpBall_eq {p : ℝ} (hp : 0 < p) :
    volLpBall d p = (2 * Real.Gamma (1 + 1 / p)) ^ d / Real.Gamma (1 + (d : ℝ) / p) := by
  have h1 := integral_exp_neg_lpVecNormPow_eq_volLpBall_mul_Gamma (d := d) hp
  have h2 := integral_exp_neg_mul_lpVecNormPow_prod (d := d) hp zero_lt_one (0 : Fin d → ℝ)
  simp only [neg_mul, one_mul, Real.one_rpow, div_one, zero_sub, lpVecNormPow_neg] at h2
  have hgam_pos : 0 < Real.Gamma (1 + (d : ℝ) / p) := Real.Gamma_pos_of_pos (by positivity)
  rw [h2] at h1
  exact (eq_div_iff hgam_pos.ne').mpr h1.symm

/-- **Radial `ℓₚ` exponential integral** (`proposition:lq_radial_integral`, part 2):
for `d ≥ 1`, `0 < p`, `0 < α`, and `x ∈ ℝᵈ`,
`∫ v, exp(-α ‖x - v‖ₚᵖ) dv = d * vol(Bₚᵈ) * Γ(d/p) / (p * α^(d/p))`. -/
theorem integral_exp_neg_mul_lpVecNormPow [NeZero d] {p α : ℝ} (hp : 0 < p) (hα : 0 < α)
    (x : Fin d → ℝ) :
    ∫ v : Fin d → ℝ, Real.exp (-α * lpVecNormPow p (x - v)) =
      (d : ℝ) * volLpBall d p * Real.Gamma ((d : ℝ) / p) / (p * α ^ ((d : ℝ) / p)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hdp_ne : (d : ℝ) / p ≠ 0 := div_ne_zero hd_pos.ne' hp.ne'
  rw [integral_exp_neg_mul_lpVecNormPow_prod hp hα x, volLpBall_eq hp]
  have hgam : Real.Gamma (1 + (d : ℝ) / p) = ((d : ℝ) / p) * Real.Gamma ((d : ℝ) / p) := by
    rw [add_comm, Real.Gamma_add_one hdp_ne]
  have hgam_pos : 0 < Real.Gamma ((d : ℝ) / p) := Real.Gamma_pos_of_pos (by positivity)
  rw [hgam]
  field_simp [hp.ne', hd_pos.ne', hgam_pos.ne', (Real.rpow_pos_of_pos hα _).ne']

private theorem abs_rpow_mul_exp_neg_mul_abs_rpow_eq_comp {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    (fun t : ℝ ↦ |t| ^ p * Real.exp (-α * |t| ^ p)) =
      fun t : ℝ ↦ α⁻¹ * (|α ^ (1 / p) * t| ^ p * Real.exp (-|α ^ (1 / p) * t| ^ p)) := by
  have hc : 0 < α ^ (1 / p) := Real.rpow_pos_of_pos hα (1 / p)
  have hcp : (α ^ (1 / p)) ^ p = α := by
    rw [← Real.rpow_mul hα.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  funext t
  rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg t), hcp, neg_mul]
  field_simp [hα.ne']

private theorem integrable_abs_rpow_mul_exp_neg_mul_abs_rpow {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    Integrable (fun t : ℝ ↦ |t| ^ p * Real.exp (-α * |t| ^ p)) volume := by
  have hc : 0 < α ^ (1 / p) := Real.rpow_pos_of_pos hα (1 / p)
  have hbase : Integrable (fun s : ℝ ↦ |s| ^ p * Real.exp (-|s| ^ p)) volume :=
    (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff (p := p) (q := p) hp).mpr (by linarith)
  rw [abs_rpow_mul_exp_neg_mul_abs_rpow_eq_comp hp hα]
  exact (hbase.comp_mul_left' hc.ne').const_mul α⁻¹

private theorem integral_abs_rpow_mul_exp_neg_mul_abs_rpow {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    ∫ t : ℝ, |t| ^ p * Real.exp (-α * |t| ^ p) =
      (1 / (p * α)) * ∫ t : ℝ, Real.exp (-α * |t| ^ p) := by
  have hc : 0 < α ^ (1 / p) := Real.rpow_pos_of_pos hα (1 / p)
  rw [abs_rpow_mul_exp_neg_mul_abs_rpow_eq_comp hp hα, integral_const_mul,
    Measure.integral_comp_mul_left (fun s : ℝ ↦ |s| ^ p * Real.exp (-|s| ^ p)) (α ^ (1 / p)),
    abs_of_pos (inv_pos.mpr hc),
    TauCeti.integral_abs_rpow_mul_exp_neg_abs_rpow (p := p) (q := p) hp (by linarith),
    show (p + 1) / p = 1 / p + 1 by rw [add_div, div_self hp.ne', add_comm],
    Real.Gamma_add_one (one_div_ne_zero hp.ne'), integral_exp_neg_mul_abs_rpow hp hα,
    add_comm 1 (1 / p), Real.Gamma_add_one (one_div_ne_zero hp.ne'), smul_eq_mul]
  field_simp [hp.ne', hα.ne', hc.ne']

theorem integrable_lpVecNormPow_mul_exp_neg_mul_lpVecNormPow {p α : ℝ} (hp : 0 < p) (hα : 0 < α)
    (x : Fin d → ℝ) :
    Integrable (fun v : Fin d → ℝ ↦
      lpVecNormPow p (x - v) * Real.exp (-α * lpVecNormPow p (x - v))) volume := by
  have htr : Integrable (fun u : Fin d → ℝ ↦
      lpVecNormPow p u * Real.exp (-α * lpVecNormPow p u)) volume := by
    let f : Fin d → Fin d → ℝ → ℝ := fun i j t ↦
      if j = i then |t| ^ p * Real.exp (-α * |t| ^ p) else Real.exp (-α * |t| ^ p)
    have hrew : (fun u : Fin d → ℝ ↦ lpVecNormPow p u * Real.exp (-α * lpVecNormPow p u)) =
        fun u ↦ ∑ i : Fin d, ∏ j : Fin d, f i j (u j) := by
      funext u
      rw [lpVecNormPow_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [f, ite_true]
      rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_assoc]
      congr 2
      · rw [neg_mul]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp only [(Finset.mem_erase.mp hj).1, ite_false, neg_mul]
    rw [hrew]
    refine integrable_finsetSum Finset.univ fun i _ ↦ Integrable.fintype_prod fun j ↦ ?_
    dsimp only [f]
    split_ifs
    · exact integrable_abs_rpow_mul_exp_neg_mul_abs_rpow hp hα
    · exact integrable_exp_neg_mul_abs_rpow hp hα
  simpa only [sub_eq_add_neg, neg_add_rev] using htr.comp_sub_left x

theorem integral_lpVecNormPow_mul_exp_neg_mul_lpVecNormPow {p α : ℝ} (hp : 0 < p) (hα : 0 < α)
    (x : Fin d → ℝ) :
    ∫ v : Fin d → ℝ, lpVecNormPow p (x - v) * Real.exp (-α * lpVecNormPow p (x - v)) =
      ((d : ℝ) / (p * α)) * ∫ v : Fin d → ℝ, Real.exp (-α * lpVecNormPow p (x - v)) := by
  have htr1 : ∫ v : Fin d → ℝ,
      lpVecNormPow p (x - v) * Real.exp (-α * lpVecNormPow p (x - v)) =
      ∫ u : Fin d → ℝ, lpVecNormPow p u * Real.exp (-α * lpVecNormPow p u) :=
    integral_sub_left_eq_self
      (fun u : Fin d → ℝ ↦ lpVecNormPow p u * Real.exp (-α * lpVecNormPow p u)) volume x
  have htr2 : ∫ v : Fin d → ℝ, Real.exp (-α * lpVecNormPow p (x - v)) =
      ∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p u) :=
    integral_sub_left_eq_self (fun u : Fin d → ℝ ↦ Real.exp (-α * lpVecNormPow p u)) volume x
  rw [htr1, htr2]
  let f : Fin d → Fin d → ℝ → ℝ := fun i j t ↦
    if j = i then |t| ^ p * Real.exp (-α * |t| ^ p) else Real.exp (-α * |t| ^ p)
  have hrew : (fun u : Fin d → ℝ ↦ lpVecNormPow p u * Real.exp (-α * lpVecNormPow p u)) =
      fun u ↦ ∑ i : Fin d, ∏ j : Fin d, f i j (u j) := by
    funext u
    rw [lpVecNormPow_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [f, ite_true]
    rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_assoc]
    congr 2
    · rw [neg_mul]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp only [(Finset.mem_erase.mp hj).1, ite_false, neg_mul]
  rw [hrew, integral_finsetSum Finset.univ fun i _ ↦ Integrable.fintype_prod fun j ↦ by
      dsimp only [f]
      split_ifs
      · exact integrable_abs_rpow_mul_exp_neg_mul_abs_rpow hp hα
      · exact integrable_exp_neg_mul_abs_rpow hp hα]
  have hterm : ∀ i : Fin d,
      ∫ u : Fin d → ℝ, ∏ j : Fin d, f i j (u j) =
        (1 / (p * α)) * ∫ u : Fin d → ℝ, Real.exp (-α * lpVecNormPow p u) := by
    intro i
    rw [integral_fintype_prod_volume_eq_prod]
    have hprod : ∏ j : Fin d, ∫ t : ℝ, f i j t =
        (∫ t : ℝ, |t| ^ p * Real.exp (-α * |t| ^ p)) *
          ∏ j ∈ Finset.univ.erase i, ∫ t : ℝ, Real.exp (-α * |t| ^ p) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [f, ite_true]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp only [(Finset.mem_erase.mp hj).1, ite_false]
    rw [hprod, integral_abs_rpow_mul_exp_neg_mul_abs_rpow hp hα, mul_assoc,
      Finset.mul_prod_erase Finset.univ (fun _ ↦ ∫ t : ℝ, Real.exp (-α * |t| ^ p))
        (Finset.mem_univ i),
      ← integral_fintype_prod_volume_eq_prod (fun _ : Fin d ↦ fun t : ℝ ↦
        Real.exp (-α * |t| ^ p))]
    congr 2
    funext u
    rw [lpVecNormPow_def, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [neg_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

end RadialIntegral

section UniformBoxAndLinfty

variable {d : ℕ}

/-- The `ℓ_∞` ball `x + [-ζ, ζ]^d` in `ℝᵈ`. -/
def uniformBoxSet (x : Fin d → ℝ) (ζ : ℝ) : Set (Fin d → ℝ) :=
  {v : Fin d → ℝ | ‖x - v‖ ≤ ζ}

theorem uniformBoxSet_def (x : Fin d → ℝ) (ζ : ℝ) :
    uniformBoxSet x ζ = {v : Fin d → ℝ | ‖x - v‖ ≤ ζ} := by
  rw [uniformBoxSet]

theorem mem_uniformBoxSet_iff {x v : Fin d → ℝ} {ζ : ℝ} (hζ : 0 ≤ ζ) :
    v ∈ uniformBoxSet x ζ ↔ ∀ i : Fin d, v i ∈ Set.Icc (x i - ζ) (x i + ζ) := by
  rw [uniformBoxSet_def, Set.mem_ofPred_eq, pi_norm_le_iff_of_nonneg hζ]
  refine forall_congr' fun i ↦ ?_
  rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm, abs_sub_le_iff, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

theorem uniformBoxSet_eq_pi_Icc {x : Fin d → ℝ} {ζ : ℝ} (hζ : 0 ≤ ζ) :
    uniformBoxSet x ζ = Set.univ.pi (fun i ↦ Set.Icc (x i - ζ) (x i + ζ)) := by
  ext v
  simp only [Set.mem_pi, Set.mem_univ, true_implies]
  exact mem_uniformBoxSet_iff hζ

theorem measurableSet_uniformBoxSet (x : Fin d → ℝ) (ζ : ℝ) :
    MeasurableSet (uniformBoxSet x ζ) :=
  measurableSet_le (measurable_const.sub measurable_id).norm measurable_const

theorem volume_uniformBoxSet (x : Fin d → ℝ) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    volume (uniformBoxSet x ζ) = ENNReal.ofReal ((2 * ζ) ^ d) := by
  have hset : uniformBoxSet x ζ = Set.Icc (fun i ↦ x i - ζ) (fun i ↦ x i + ζ) := by
    ext v
    rw [mem_uniformBoxSet_iff hζ, Set.mem_Icc, Pi.le_def, Pi.le_def]
    simp only [Set.mem_Icc]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩⟩
  rw [hset, volume_Icc_pi]
  have hsub : ∀ i : Fin d, x i + ζ - (x i - ζ) = 2 * ζ := fun _ ↦ by ring
  simp_rw [hsub, Finset.prod_const, Finset.card_fin]
  rw [ENNReal.ofReal_pow (by linarith)]

/-- Uniform probability measure on `x + [-ζ, ζ]^d`. -/
def uniformBoxMeasure (x : Fin d → ℝ) (ζ : ℝ) : Measure (Fin d → ℝ) :=
  volume.withDensity (fun v ↦
    if ‖x - v‖ ≤ ζ then ENNReal.ofReal (((2 * ζ) ^ d)⁻¹) else 0)

theorem uniformBoxMeasure_def (x : Fin d → ℝ) (ζ : ℝ) :
    uniformBoxMeasure x ζ = volume.withDensity (fun v ↦
      if ‖x - v‖ ≤ ζ then ENNReal.ofReal (((2 * ζ) ^ d)⁻¹) else 0) := by
  rw [uniformBoxMeasure]

theorem uniformBoxMeasure_eq_restrict (x : Fin d → ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    uniformBoxMeasure x ζ =
      (ENNReal.ofReal ((2 * ζ) ^ d))⁻¹ • volume.restrict (uniformBoxSet x ζ) := by
  rw [uniformBoxMeasure_def]
  have hdens : (fun v ↦ if ‖x - v‖ ≤ ζ then ENNReal.ofReal (((2 * ζ) ^ d)⁻¹) else 0) =
      (uniformBoxSet x ζ).indicator (fun _ ↦ ENNReal.ofReal (((2 * ζ) ^ d)⁻¹)) := by
    funext v
    by_cases hv : ‖x - v‖ ≤ ζ
    · have hv' : v ∈ uniformBoxSet x ζ := hv
      simp [hv, hv']
    · have hv' : v ∉ uniformBoxSet x ζ := hv
      simp [hv, hv']
  rw [hdens, withDensity_indicator (measurableSet_uniformBoxSet x ζ), withDensity_const,
    ENNReal.ofReal_inv_of_pos (by positivity)]

theorem isProbabilityMeasure_uniformBoxMeasure (x : Fin d → ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    IsProbabilityMeasure (uniformBoxMeasure x ζ) := by
  constructor
  rw [uniformBoxMeasure_eq_restrict x hζ, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, volume_uniformBoxSet x hζ.le]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

/-- Uniform box perturbation kernel `κ(x) = Unif(x + [-ζ, ζ]^d)`. -/
def uniformBoxKernel (d : ℕ) (ζ : ℝ) : Kernel (Fin d → ℝ) (Fin d → ℝ) where
  toFun x := uniformBoxMeasure x ζ
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hfun : (fun x ↦ uniformBoxMeasure x ζ s) =
        fun x ↦ ∫⁻ v, s.indicator
          (fun v ↦ if ‖x - v‖ ≤ ζ then ENNReal.ofReal (((2 * ζ) ^ d)⁻¹) else 0) v ∂volume := by
      funext x
      rw [uniformBoxMeasure_def, withDensity_apply _ hs, ← lintegral_indicator hs]
    rw [hfun]
    have hm : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        if p.2 ∈ s then (if ‖p.1 - p.2‖ ≤ ζ then ENNReal.ofReal (((2 * ζ) ^ d)⁻¹) else 0)
          else 0) := by
      refine Measurable.ite (measurable_snd hs) ?_ measurable_const
      exact Measurable.ite (measurableSet_le (measurable_fst.sub measurable_snd).norm
        measurable_const) measurable_const measurable_const
    have heq : (fun x ↦ ∫⁻ v, s.indicator
          (fun v ↦ if ‖x - v‖ ≤ ζ then ENNReal.ofReal (((2 * ζ) ^ d)⁻¹) else 0) v ∂volume) =
        fun x ↦ ∫⁻ v, (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
          if p.2 ∈ s then (if ‖p.1 - p.2‖ ≤ ζ then ENNReal.ofReal (((2 * ζ) ^ d)⁻¹) else 0)
            else 0) (x, v) ∂volume := by
      funext x; refine lintegral_congr fun v ↦ ?_; by_cases hv : v ∈ s <;> simp [hv]
    rw [heq]
    exact hm.lintegral_prod_right'

@[simp] theorem uniformBoxKernel_apply (d : ℕ) (ζ : ℝ) (x : Fin d → ℝ) :
    uniformBoxKernel d ζ x = uniformBoxMeasure x ζ := by
  rw [uniformBoxKernel]; rfl

theorem isMarkovKernel_uniformBoxKernel (d : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    IsMarkovKernel (uniformBoxKernel d ζ) :=
  ⟨fun x ↦ isProbabilityMeasure_uniformBoxMeasure x hζ⟩

/-- Feasible perturbation kernels for the `ℓ_∞` hard constraint `‖X - V‖_∞ ≤ ζ` a.s. -/
def LinftyFeasible (μ : Measure (Fin d → ℝ)) (ζ : ℝ) :
    Set (Kernel (Fin d → ℝ) (Fin d → ℝ)) :=
  {κ | IsMarkovKernel κ ∧ ∀ᵐ z ∂(μ ⊗ₘ κ), ‖z.1 - z.2‖ ≤ ζ}

theorem linftyFeasible_def (μ : Measure (Fin d → ℝ)) (ζ : ℝ) :
    LinftyFeasible μ ζ = {κ | IsMarkovKernel κ ∧ ∀ᵐ z ∂(μ ⊗ₘ κ), ‖z.1 - z.2‖ ≤ ζ} := by
  rw [LinftyFeasible]

@[simp] theorem mem_linftyFeasible_iff {μ : Measure (Fin d → ℝ)} {ζ : ℝ}
    {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)} :
    κ ∈ LinftyFeasible μ ζ ↔ IsMarkovKernel κ ∧ ∀ᵐ z ∂(μ ⊗ₘ κ), ‖z.1 - z.2‖ ≤ ζ := by
  rw [LinftyFeasible]; rfl

theorem uniformBoxKernel_mem_linftyFeasible {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ]
    {ζ : ℝ} (hζ : 0 < ζ) :
    uniformBoxKernel d ζ ∈ LinftyFeasible μ ζ := by
  have _ : IsMarkovKernel (uniformBoxKernel d ζ) := isMarkovKernel_uniformBoxKernel d hζ
  refine ⟨inferInstance, ?_⟩
  have hs : MeasurableSet {a : (Fin d → ℝ) × (Fin d → ℝ) | ¬‖a.1 - a.2‖ ≤ ζ} :=
    (measurableSet_le (measurable_fst.sub measurable_snd).norm measurable_const).compl
  rw [ae_iff, Measure.compProd_apply hs]
  have h0 : ∀ x : Fin d → ℝ,
      uniformBoxMeasure x ζ (Prod.mk x ⁻¹' {a : (Fin d → ℝ) × (Fin d → ℝ) | ¬‖a.1 - a.2‖ ≤ ζ}) =
        0 := by
    intro x
    rw [uniformBoxMeasure_eq_restrict x hζ, smul_apply, smul_eq_mul,
      Measure.restrict_apply' (measurableSet_uniformBoxSet x ζ)]
    have hempty : Prod.mk x ⁻¹' {a : (Fin d → ℝ) × (Fin d → ℝ) | ¬‖a.1 - a.2‖ ≤ ζ} ∩
        uniformBoxSet x ζ = ∅ := by
      ext v
      simp [uniformBoxSet_def]
    rw [hempty, measure_empty, mul_zero]
  simp_rw [uniformBoxKernel_apply, h0, lintegral_zero]

private theorem boltzmannEntropy_restrict_eq_of_ae_mem {X : Type*} [MeasurableSpace X]
    {m ρ : Measure X} [SigmaFinite m] [IsProbabilityMeasure ρ]
    {S : Set X} (hS : MeasurableSet S) (hρS : ∀ᵐ x ∂ρ, x ∈ S) :
    TauCeti.boltzmannEntropy (m.restrict S) ρ = TauCeti.boltzmannEntropy m ρ := by
  have hac_iff : ρ ≪ m.restrict S ↔ ρ ≪ m := by
    constructor
    · exact fun h ↦ h.trans (Measure.restrict_le_self).absolutelyContinuous
    · intro h t ht
      have htS : m (t ∩ S) = 0 := by
        rwa [Measure.restrict_apply' hS] at ht
      have hρtS : ρ (t ∩ S) = 0 := h htS
      have hρSc : ρ Sᶜ = 0 := ae_iff.mp hρS
      have hsub : t ⊆ (t ∩ S) ∪ Sᶜ := fun x hx ↦ by
        by_cases hxS : x ∈ S
        · exact Or.inl ⟨hx, hxS⟩
        · exact Or.inr hxS
      exact measure_mono_null hsub (measure_union_null hρtS hρSc)
  by_cases hρm : ρ ≪ m
  · have hρmS : ρ ≪ m.restrict S := hac_iff.mpr hρm
    rw [TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hρmS,
      TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hρm]
    have hwd_S : (m.restrict S).withDensity (ρ.rnDeriv (m.restrict S)) = ρ :=
      Measure.withDensity_rnDeriv_eq ρ (m.restrict S) hρmS
    have hwd_m : m.withDensity (ρ.rnDeriv m) = ρ :=
      Measure.withDensity_rnDeriv_eq ρ m hρm
    have hmS : m.restrict S = m.withDensity (S.indicator (1 : X → ℝ≥0∞)) := by
      rw [withDensity_indicator hS, withDensity_one]
    have hf : Measurable (S.indicator (1 : X → ℝ≥0∞)) := measurable_const.indicator hS
    have hm_mul : m.withDensity (S.indicator (1 : X → ℝ≥0∞) * ρ.rnDeriv (m.restrict S)) =
        m.withDensity (ρ.rnDeriv m) := by
      rw [withDensity_mul m hf (Measure.measurable_rnDeriv _ _), ← hmS, hwd_S, hwd_m]
    have hrn_eq_m : S.indicator (1 : X → ℝ≥0∞) * ρ.rnDeriv (m.restrict S) =ᵐ[m]
        ρ.rnDeriv m := by
      have h1 := Measure.rnDeriv_withDensity m
        (hf.mul (Measure.measurable_rnDeriv ρ (m.restrict S)))
      have h2 := Measure.rnDeriv_withDensity m (Measure.measurable_rnDeriv ρ m)
      rw [hm_mul] at h1
      exact h1.symm.trans h2
    have hllr_eq : llr ρ (m.restrict S) =ᵐ[ρ] llr ρ m := by
      filter_upwards [hρm.ae_le hrn_eq_m, hρS] with x hx hxS
      simp only [Pi.mul_apply, Set.indicator_of_mem hxS, Pi.one_apply, one_mul] at hx
      simp [llr_def, hx]
    exact TauCeti.potentialEnergy_congr_ae hllr_eq
  · have hnot : ¬ (ρ ≪ m.restrict S) := fun h ↦ hρm (hac_iff.mp h)
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hnot,
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hρm]

/-- **Optimal conditional entropy under `ℓ_∞` hard constraint** (`corollary:AMEPinfty`):
for `ζ > 0` and probability measure `μ`, maximizing `condDiffEnt μ κ` subject to
`‖X - V‖_∞ ≤ ζ` a.s. has optimal value `d * log(2ζ)` and unique optimal conditional
`uniformBoxMeasure x ζ`. -/
theorem amep_linfty_optimal {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ]
    {ζ : ℝ} (hζ : 0 < ζ) :
    uniformBoxKernel d ζ ∈ LinftyFeasible μ ζ ∧
      (∀ κ ∈ LinftyFeasible μ ζ, condDiffEnt μ κ ≤ (((d : ℝ) * Real.log (2 * ζ) : ℝ) : EReal)) ∧
      condDiffEnt μ (uniformBoxKernel d ζ) = (((d : ℝ) * Real.log (2 * ζ) : ℝ) : EReal) ∧
      (⨆ κ ∈ LinftyFeasible μ ζ, condDiffEnt μ κ) =
        (((d : ℝ) * Real.log (2 * ζ) : ℝ) : EReal) ∧
      (∀ κ ∈ LinftyFeasible μ ζ,
        condDiffEnt μ κ = (((d : ℝ) * Real.log (2 * ζ) : ℝ) : EReal) →
          ∀ᵐ x ∂μ, κ x = uniformBoxMeasure x ζ) := by
  let S : Set ((Fin d → ℝ) × (Fin d → ℝ)) := {z | ‖z.1 - z.2‖ ≤ ζ}
  have hS : MeasurableSet S := measurableSet_le (measurable_fst.sub measurable_snd).norm
    measurable_const
  let m : Measure ((Fin d → ℝ) × (Fin d → ℝ)) := (μ.prod volume).restrict S
  have hm_univ : m Set.univ = ENNReal.ofReal ((2 * ζ) ^ d) := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.prod_apply hS]
    have hsec : ∀ x : Fin d → ℝ, volume (Prod.mk x ⁻¹' S) = ENNReal.ofReal ((2 * ζ) ^ d) := by
      intro x
      exact volume_uniformBoxSet x hζ.le
    simp_rw [hsec, lintegral_const, measure_univ, mul_one]
  have hm_fin : IsFiniteMeasure m := ⟨by rw [hm_univ]; exact ENNReal.ofReal_lt_top⟩
  have hm_ne0 : NeZero m := ⟨by
    intro h0
    have := congrArg (fun ν : Measure ((Fin d → ℝ) × (Fin d → ℝ)) ↦ ν Set.univ) h0
    rw [hm_univ, FunLike.coe_zero, Pi.zero_apply] at this
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne' this⟩
  have hm_norm : (m Set.univ)⁻¹ • m = μ ⊗ₘ (uniformBoxKernel d ζ) := by
    have _ : IsMarkovKernel (uniformBoxKernel d ζ) := isMarkovKernel_uniformBoxKernel d hζ
    refine Measure.ext fun T hT ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hT,
      Measure.prod_apply (hT.inter hS), Measure.compProd_apply hT, hm_univ,
      ← lintegral_const_mul _ (measurable_measure_prodMk_left (hT.inter hS))]
    refine lintegral_congr fun x ↦ ?_
    have hset : Prod.mk x ⁻¹' (T ∩ S) = Prod.mk x ⁻¹' T ∩ uniformBoxSet x ζ := by
      ext v
      simp [S, uniformBoxSet_def]
    rw [uniformBoxKernel_apply, uniformBoxMeasure_eq_restrict x hζ, smul_apply, smul_eq_mul,
      Measure.restrict_apply' (measurableSet_uniformBoxSet x ζ),
      ← ENNReal.ofReal_inv_of_pos (by positivity), hset]
  have hm_log : Real.log (m.real Set.univ) = (d : ℝ) * Real.log (2 * ζ) := by
    rw [measureReal_def, hm_univ, ENNReal.toReal_ofReal (by positivity)]
    exact Real.log_pow (2 * ζ) d
  have hcond_eq : ∀ κ ∈ LinftyFeasible μ ζ,
      condDiffEnt μ κ = InformationTheory.relDiffEntropy m (μ ⊗ₘ κ) := by
    intro κ hκ
    have _ : IsMarkovKernel κ := hκ.1
    rw [condDiffEnt_def, InformationTheory.relDiffEntropy_def,
      InformationTheory.relDiffEntropy_def,
      boltzmannEntropy_restrict_eq_of_ae_mem hS hκ.2]
  have hbox_feas : uniformBoxKernel d ζ ∈ LinftyFeasible μ ζ :=
    uniformBoxKernel_mem_linftyFeasible hζ
  have hle : ∀ κ ∈ LinftyFeasible μ ζ,
      condDiffEnt μ κ ≤ (((d : ℝ) * Real.log (2 * ζ) : ℝ) : EReal) := by
    intro κ hκ
    have _ : IsMarkovKernel κ := hκ.1
    rw [hcond_eq κ hκ, ← hm_log]
    exact InformationTheory.relDiffEntropy_le_log_measureReal_univ m (μ ⊗ₘ κ)
  have hbox_val :
      condDiffEnt μ (uniformBoxKernel d ζ) = (((d : ℝ) * Real.log (2 * ζ) : ℝ) : EReal) := by
    have _ : IsMarkovKernel (uniformBoxKernel d ζ) := isMarkovKernel_uniformBoxKernel d hζ
    rw [hcond_eq _ hbox_feas, ← hm_log]
    exact (InformationTheory.relDiffEntropy_eq_log_measureReal_univ_iff m _).mpr hm_norm.symm
  have huniq : ∀ κ ∈ LinftyFeasible μ ζ,
      condDiffEnt μ κ = (((d : ℝ) * Real.log (2 * ζ) : ℝ) : EReal) →
        ∀ᵐ x ∂μ, κ x = uniformBoxMeasure x ζ := by
    intro κ hκ heq
    have _ : IsMarkovKernel κ := hκ.1
    have _ : IsMarkovKernel (uniformBoxKernel d ζ) := isMarkovKernel_uniformBoxKernel d hζ
    rw [hcond_eq κ hκ, ← hm_log] at heq
    have hcomp_eq := (InformationTheory.relDiffEntropy_eq_log_measureReal_univ_iff m
      (μ ⊗ₘ κ)).mp heq
    rw [hm_norm] at hcomp_eq
    exact Kernel.ae_eq_of_compProd_eq hcomp_eq
  refine ⟨hbox_feas, hle, hbox_val, ?_, huniq⟩
  refine le_antisymm (iSup₂_le hle) ?_
  exact le_iSup₂_of_le (uniformBoxKernel d ζ) hbox_feas hbox_val.ge

end UniformBoxAndLinfty


end Papers.arxiv_2611_12752
