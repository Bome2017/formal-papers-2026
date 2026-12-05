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

public import Papers.arxiv_2611_12752.WMEPDuality
public import Papers.arxiv_2611_12752.AMEP

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Wasserstein-Constrained Maximum Entropy Principle (W-MEP)

Formalization of Section 3.2 and Appendix B (`sections/mep.tex` lines 55-139 and
`appendices/proof_wmep.tex`) of `arXiv:2611.12752v1`:
- Pointwise supremum swap over probability measures (`iSup_integral_eq_iSup_pointwise`),
- W-MEP weak and strong duality (`wmep_dual_weak_duality`, `wmepValue_le_wmepDualObj`,
  `wmep_dual_strong_duality`),
- Unconditional primal conditional-independence characterization (`wmep_primal_optimal_indep`),
  product-kernel reduction (`wmep_indep_kernel_reduction`), and Gibbs optimal marginal
  characterization from dual optimality (`wmep_optimal_marginal_and_indep`),
- Lipschitz-potential `W₁`-MEP weak and strong duality and optimal marginal characterization
  (`wmep1_dual_lipschitz`, `wmep1_dual_strong_duality`, `wmep1_optimal_marginal_and_indep`),
- Counterexample refuting the printed `+ E_X[φ^c]` sign in `Remark (W_2-MEP)`
  (`erratum_w2_mep_sign_counterexample`), repaired `W₂`-MEP strong duality and optimality
  (`wmep2_dual_repaired`, `wmep2_dual_strong_duality_repaired`, `wmep2_optimal_repaired`), and
  concrete non-vacuity witnesses (`wmep_optimal_marginal_and_indep_witness`,
  `wmep1_optimal_marginal_and_indep_witness`), proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2611_12752

section PointwiseSupSwap

private theorem integrable_dirac_of_measurable {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : Measurable f) (x : X) :
    Integrable f (Measure.dirac x) := by
  refine ⟨hf.stronglyMeasurable.aestronglyMeasurable, ?_⟩
  change ∫⁻ y, ‖f y‖ₑ ∂(Measure.dirac x) < ⊤
  rw [MeasureTheory.lintegral_dirac' x hf.eNorm]
  exact eNorm_lt_top

/-- **Supremum swap over integrable probability measures**: on a nonempty measurable space `X`,
for any measurable bounded-above `f : X → ℝ`, the supremum of `∫ x, f x ∂P` over probability
measures `P` for which `f ∈ L¹(P)` equals the pointwise supremum `⨆ x : X, f x`. -/
theorem iSup_integral_eq_iSup_pointwise {X : Type*} [MeasurableSpace X] [Nonempty X]
    {f : X → ℝ} (hf : Measurable f) (hbdd : BddAbove (Set.range f)) :
    (⨆ (P : {P : Measure X // IsProbabilityMeasure P ∧ Integrable f P}),
        ∫ x, f x ∂P.1) = ⨆ x : X, f x := by
  have hne : Nonempty {P : Measure X // IsProbabilityMeasure P ∧ Integrable f P} := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact ⟨⟨Measure.dirac x₀, inferInstance, integrable_dirac_of_measurable hf x₀⟩⟩
  have hle : ∀ P : {P : Measure X // IsProbabilityMeasure P ∧ Integrable f P},
      ∫ x, f x ∂P.1 ≤ ⨆ x : X, f x := by
    intro P
    have hP : IsProbabilityMeasure P.1 := P.2.1
    have hInt : Integrable f P.1 := P.2.2
    calc ∫ x, f x ∂P.1
        ≤ ∫ _x : X, (⨆ y : X, f y) ∂P.1 :=
          integral_mono hInt (integrable_const _) (fun x ↦ le_ciSup hbdd x)
      _ = ⨆ y : X, f y := by simp
  refine le_antisymm (ciSup_le hle) ?_
  refine ciSup_le fun x ↦ ?_
  let Px : {P : Measure X // IsProbabilityMeasure P ∧ Integrable f P} :=
    ⟨Measure.dirac x, inferInstance, integrable_dirac_of_measurable hf x⟩
  have hval : ∫ y, f y ∂Px.1 = f x := integral_dirac' f x hf.stronglyMeasurable
  rw [← hval]
  exact le_ciSup
    (f := fun P : {P : Measure X // IsProbabilityMeasure P ∧ Integrable f P} ↦
      ∫ y, f y ∂P.1)
    ⟨⨆ y : X, f y, Set.forall_mem_range.mpr hle⟩ Px

/-- Unconstrained form of `iSup_integral_eq_iSup_pointwise` when `f` is bounded both above
and below (so every probability measure makes `f` integrable). -/
theorem iSup_integral_eq_iSup_pointwise_of_bdd {X : Type*} [MeasurableSpace X] [Nonempty X]
    {f : X → ℝ} (hf : Measurable f) (hup : BddAbove (Set.range f))
    (hlo : BddBelow (Set.range f)) :
    (⨆ (P : {P : Measure X // IsProbabilityMeasure P}), ∫ x, f x ∂P.1) = ⨆ x : X, f x := by
  obtain ⟨M, hM⟩ := hup
  obtain ⟨m, hm⟩ := hlo
  have hint : ∀ P : Measure X, IsProbabilityMeasure P → Integrable f P := by
    intro P _
    refine Integrable.of_mem_Icc m M hf.aemeasurable (ae_of_all P fun x ↦ ⟨?_, ?_⟩)
    · exact hm ⟨x, rfl⟩
    · exact hM ⟨x, rfl⟩
  have hle : ∀ P : {P : Measure X // IsProbabilityMeasure P},
      ∫ x, f x ∂P.1 ≤ ⨆ x : X, f x := by
    intro P
    have hP : IsProbabilityMeasure P.1 := P.2
    calc ∫ x, f x ∂P.1
        ≤ ∫ _x : X, (⨆ y : X, f y) ∂P.1 :=
          integral_mono (hint P.1 hP) (integrable_const _) (fun x ↦ le_ciSup ⟨M, hM⟩ x)
      _ = ⨆ y : X, f y := by simp
  refine le_antisymm (ciSup_le hle) ?_
  refine ciSup_le fun x ↦ ?_
  let Px : {P : Measure X // IsProbabilityMeasure P} := ⟨Measure.dirac x, inferInstance⟩
  have hval : ∫ y, f y ∂Px.1 = f x := integral_dirac' f x hf.stronglyMeasurable
  rw [← hval]
  exact le_ciSup
    (f := fun P : {P : Measure X // IsProbabilityMeasure P} ↦ ∫ y, f y ∂P.1)
    ⟨⨆ y : X, f y, Set.forall_mem_range.mpr hle⟩ Px

end PointwiseSupSwap

section WMEPDualAndOptimality

variable {d : ℕ}

private theorem integrable_of_diffEnt_ne_bot {p α : ℝ} (hp : 1 ≤ p)
    {ν : Measure (Fin d → ℝ)} (hν : HasLpMoment p ν) (hne_bot : diffEnt ν ≠ ⊥)
    {φ : (Fin d → ℝ) → ℝ} (hφ_meas : Measurable φ)
    (hφ_exp : Integrable (fun v ↦ Real.exp (-φ v)) volume)
    (x₀ : Fin d → ℝ)
    (hx₀ : BddBelow (Set.range fun v ↦ α * lpVecNormPow p (x₀ - v) - φ v)) :
    Integrable φ ν := by
  have hνP : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hboltz_ne_top : TauCeti.boltzmannEntropy (volume : Measure (Fin d → ℝ)) ν ≠ ⊤ := by
    intro htop
    apply hne_bot
    rw [diffEnt_def, InformationTheory.relDiffEntropy_def, htop]
    simp
  have hν_ac : ν ≪ (volume : Measure (Fin d → ℝ)) := by
    by_contra hnot
    exact hboltz_ne_top (TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hnot)
  set ρ : (Fin d → ℝ) → ℝ := fun v ↦ (ν.rnDeriv volume v).toReal
  have hρ_meas : Measurable ρ := (Measure.measurable_rnDeriv ν volume).ennreal_toReal
  have hρ_nn : ∀ v, 0 ≤ ρ v := fun _ ↦ ENNReal.toReal_nonneg
  have hρ_int : Integrable ρ volume := Measure.integrable_toReal_rnDeriv
  have hpos_part : ∫⁻ v, ENNReal.ofReal (ρ v * Real.log (ρ v)) ∂volume ≠ ∞ := by
    have heq := (TauCeti.boltzmannEntropy_eq_top_iff (m := volume) (μ := ν)).not.mp hboltz_ne_top
    push Not at heq
    exact heq.2
  set C₀ : ℝ := cAlphaTransform p α φ x₀
  have hφ_ub : ∀ v : Fin d → ℝ, φ v ≤ α * lpVecNormPow p (x₀ - v) - C₀ := by
    intro v
    have hle := cAlphaTransform_le p α x₀ v hx₀
    dsimp only [C₀]
    linarith
  have hp0 : 0 ≤ p := by linarith
  have hdom_ub_ν : Integrable (fun v ↦ α * lpVecNormPow p (x₀ - v) - C₀) ν := by
    have hsub : Integrable (fun v ↦ lpVecNormPow p (x₀ - v)) ν := by
      refine ((hν.integrable_lpVecNormPow.add (integrable_const (lpVecNormPow p x₀))).const_mul
        ((2 : ℝ) ^ p)).mono'
        ((measurable_lpVecNormPow p).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (ae_of_all ν fun v ↦ ?_)
      rw [Real.norm_of_nonneg (lpVecNormPow_nonneg p _)]
      calc lpVecNormPow p (x₀ - v)
          ≤ (2 : ℝ) ^ p * (lpVecNormPow p x₀ + lpVecNormPow p v) :=
            lpVecNormPow_sub_le hp0 x₀ v
        _ = (2 : ℝ) ^ p * (lpVecNormPow p v + lpVecNormPow p x₀) := by ring
    exact (hsub.const_mul α).sub (integrable_const C₀)
  have hdom_ub_vol :
      Integrable (fun v ↦ ρ v * (α * lpVecNormPow p (x₀ - v) - C₀)) volume := by
    have h1 := (MeasureTheory.integrable_rnDeriv_smul_iff hν_ac).mpr hdom_ub_ν
    simpa [ρ, smul_eq_mul] using h1
  have hgibbs : ∀ v : Fin d → ℝ,
      -(ρ v * Real.log (ρ v)) ≤ ρ v * φ v - ρ v + Real.exp (-φ v) := fun v ↦ by
    have hkl := TauCeti.mul_sub_exp_sub_one_le_klFun (hρ_nn v) (-φ v)
    rw [InformationTheory.klFun_apply] at hkl
    linarith
  have hneg_part_ub : ∀ v : Fin d → ℝ,
      -(ρ v * Real.log (ρ v)) ≤
        ρ v * (α * lpVecNormPow p (x₀ - v) - C₀) - ρ v + Real.exp (-φ v) := fun v ↦ by
    have h1 := hgibbs v
    have h2 : ρ v * φ v ≤ ρ v * (α * lpVecNormPow p (x₀ - v) - C₀) :=
      mul_le_mul_of_nonneg_left (hφ_ub v) (hρ_nn v)
    linarith
  have hneg_part_lint :
      ∫⁻ v, ENNReal.ofReal (-(ρ v * Real.log (ρ v))) ∂volume ≠ ∞ := by
    have hrhs_int : Integrable (fun v ↦
        ρ v * (α * lpVecNormPow p (x₀ - v) - C₀) - ρ v + Real.exp (-φ v)) volume :=
      (hdom_ub_vol.sub hρ_int).add hφ_exp
    have hle_lint :
        ∫⁻ v, ENNReal.ofReal (-(ρ v * Real.log (ρ v))) ∂volume ≤
          ∫⁻ v, ‖ρ v * (α * lpVecNormPow p (x₀ - v) - C₀) - ρ v +
            Real.exp (-φ v)‖ₑ ∂volume := by
      refine lintegral_mono fun v ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hneg_part_ub v).trans (le_abs_self _))
    exact ne_top_of_le_ne_top hrhs_int.2.ne hle_lint
  have hρlogρ_int : Integrable (fun v ↦ ρ v * Real.log (ρ v)) volume := by
    refine ⟨(hρ_meas.mul hρ_meas.log).aestronglyMeasurable, ?_⟩
    change ∫⁻ v, ‖ρ v * Real.log (ρ v)‖ₑ ∂volume < ⊤
    have hle : ∫⁻ v, ‖ρ v * Real.log (ρ v)‖ₑ ∂volume ≤
        ∫⁻ v, ENNReal.ofReal (ρ v * Real.log (ρ v)) ∂volume +
          ∫⁻ v, ENNReal.ofReal (-(ρ v * Real.log (ρ v))) ∂volume := by
      have hadd := lintegral_add_left (μ := volume) (hρ_meas.mul hρ_meas.log).ennreal_ofReal
        (fun v ↦ ENNReal.ofReal (-(ρ v * Real.log (ρ v))))
      refine (lintegral_mono fun v ↦ ?_).trans hadd.le
      rw [Real.eNorm_eq_ofReal_abs]
      rcases le_total 0 (ρ v * Real.log (ρ v)) with h | h
      · rw [abs_of_nonneg h]; exact le_self_add
      · rw [abs_of_nonpos h]; exact le_add_self
    exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hpos_part,
      lt_top_iff_ne_top.mpr hneg_part_lint⟩)
  have hsandwich : Integrable (fun v ↦ ρ v * φ v) volume := by
    have hg1 : Integrable (fun v ↦ -(ρ v * Real.log (ρ v)) + ρ v - Real.exp (-φ v)) volume :=
      (hρlogρ_int.neg.add hρ_int).sub hφ_exp
    refine (hg1.norm.add hdom_ub_vol.norm).mono' (hρ_meas.mul hφ_meas).aestronglyMeasurable
      (ae_of_all volume fun v ↦ ?_)
    have hlo : -(ρ v * Real.log (ρ v)) + ρ v - Real.exp (-φ v) ≤ ρ v * φ v := by
      linarith [hgibbs v]
    have hup : ρ v * φ v ≤ ρ v * (α * lpVecNormPow p (x₀ - v) - C₀) :=
      mul_le_mul_of_nonneg_left (hφ_ub v) (hρ_nn v)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_le_abs (-(ρ v * Real.log (ρ v)) + ρ v - Real.exp (-φ v)),
        abs_nonneg (ρ v * (α * lpVecNormPow p (x₀ - v) - C₀))]
    · linarith [le_abs_self (ρ v * (α * lpVecNormPow p (x₀ - v) - C₀)),
        abs_nonneg (-(ρ v * Real.log (ρ v)) + ρ v - Real.exp (-φ v))]
  exact (MeasureTheory.integrable_rnDeriv_smul_iff hν_ac).mp
    (by simpa [ρ, smul_eq_mul] using hsandwich)

private theorem diffEnt_eq_log_add_integral_sub_klDiv {p α : ℝ} (hp : 1 ≤ p)
    {ν : Measure (Fin d → ℝ)} (hν : HasLpMoment p ν) (hne_bot : diffEnt ν ≠ ⊥)
    {φ : (Fin d → ℝ) → ℝ} (hφ_meas : Measurable φ)
    (hφ_exp : Integrable (fun v ↦ Real.exp (-φ v)) volume)
    (x₀ : Fin d → ℝ)
    (hx₀ : BddBelow (Set.range fun v ↦ α * lpVecNormPow p (x₀ - v) - φ v)) :
    Integrable φ ν ∧
      diffEnt ν =
        ((∫ v, φ v ∂ν + Real.log (∫ v, Real.exp (-φ v)) : ℝ) : EReal) -
          (klDiv ν (volume.tilted (-φ)) : EReal) := by
  have hνP : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hφ_ν : Integrable φ ν :=
    integrable_of_diffEnt_ne_bot hp hν hne_bot hφ_meas hφ_exp x₀ hx₀
  refine ⟨hφ_ν, ?_⟩
  have hid := relDiffEntropy_eq_sub_klDiv_tilted (m := (volume : Measure (Fin d → ℝ)))
    (ρ := ν) (f := -φ) hφ_exp hφ_ν.neg
  simp only [Pi.neg_apply, integral_neg, neg_neg] at hid
  rw [diffEnt_def]
  exact hid

private theorem integral_phi_le_sub_cTransform {p ζ α : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ)
    (hα : 0 ≤ α) {μ ν : Measure (Fin d → ℝ)}
    (hμ : HasLpMoment p μ) (hν : HasLpMoment p ν)
    (hwp : wpDist p μ ν ≤ ENNReal.ofReal ζ)
    {φ : (Fin d → ℝ) → ℝ} (hφ_ν : Integrable φ ν)
    (hφ_bdd : ∀ᵐ x ∂μ, BddBelow (Set.range fun v ↦ α * lpVecNormPow p (x - v) - φ v))
    (hφ_c : Integrable (cAlphaTransform p α φ) μ) :
    ∫ v, φ v ∂ν ≤ α * ζ ^ p - ∫ x, cAlphaTransform p α φ x ∂μ := by
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hνP : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  obtain ⟨γ, hγ, hγ_opt⟩ := exists_optimal_coupling_fin hp (μ := μ) (ν := ν)
  have hγP : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hcost_int : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      lpVecNormPow p (z.1 - z.2)) γ :=
    integrable_lpVecNormPow_sub_of_coupling (by linarith) hγ hμ hν
  have hcost_le :
      ∫ z : (Fin d → ℝ) × (Fin d → ℝ), lpVecNormPow p (z.1 - z.2) ∂γ ≤ ζ ^ p := by
    have h1 : ENNReal.ofReal (∫ z, lpVecNormPow p (z.1 - z.2) ∂γ) = wpDist p μ ν ^ p := by
      rw [ofReal_integral_eq_lintegral_ofReal hcost_int
        (ae_of_all _ fun z ↦ lpVecNormPow_nonneg p _)]
      exact hγ_opt
    have h2 : wpDist p μ ν ^ p ≤ ENNReal.ofReal (ζ ^ p) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg hζ (by linarith)]
      exact ENNReal.rpow_le_rpow hwp (by linarith)
    rw [← h1] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hζ p)).mp h2
  have hfst : Measure.map Prod.fst γ = μ := hγ.fst_eq
  have hsnd : Measure.map Prod.snd γ = ν := hγ.snd_eq
  have hφ_c' : Integrable (cAlphaTransform p α φ) (Measure.map Prod.fst γ) :=
    hfst.symm ▸ hφ_c
  have hφ_ν' : Integrable φ (Measure.map Prod.snd γ) :=
    hsnd.symm ▸ hφ_ν
  have hc_int_γ : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      cAlphaTransform p α φ z.1) γ := by
    have h := (integrable_map_measure hφ_c'.aestronglyMeasurable
      measurable_fst.aemeasurable).mp hφ_c'
    simpa [Function.comp_def] using h
  have hφ_int_γ : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ φ z.2) γ := by
    have h := (integrable_map_measure hφ_ν'.aestronglyMeasurable
      measurable_snd.aemeasurable).mp hφ_ν'
    simpa [Function.comp_def] using h
  have hqmp : QuasiMeasurePreserving Prod.fst γ μ :=
    ⟨measurable_fst.aemeasurable, hfst ▸ Measure.AbsolutelyContinuous.rfl⟩
  have hbdd_γ : ∀ᵐ z : (Fin d → ℝ) × (Fin d → ℝ) ∂γ,
      BddBelow (Set.range fun v ↦ α * lpVecNormPow p (z.1 - v) - φ v) :=
    hqmp.ae hφ_bdd
  have hineq_γ : ∀ᵐ z : (Fin d → ℝ) × (Fin d → ℝ) ∂γ,
      cAlphaTransform p α φ z.1 + φ z.2 ≤ α * lpVecNormPow p (z.1 - z.2) :=
    hbdd_γ.mono fun z hz ↦ by
      have hle := cAlphaTransform_le p α z.1 z.2 hz
      linarith
  have hint_sum :
      ∫ z : (Fin d → ℝ) × (Fin d → ℝ), (cAlphaTransform p α φ z.1 + φ z.2) ∂γ ≤
        ∫ z : (Fin d → ℝ) × (Fin d → ℝ), α * lpVecNormPow p (z.1 - z.2) ∂γ :=
    integral_mono_ae (hc_int_γ.add hφ_int_γ) (hcost_int.const_mul α) hineq_γ
  rw [integral_add hc_int_γ hφ_int_γ, integral_const_mul] at hint_sum
  have hc_eq : ∫ z : (Fin d → ℝ) × (Fin d → ℝ), cAlphaTransform p α φ z.1 ∂γ =
      ∫ x, cAlphaTransform p α φ x ∂μ := by
    rw [← integral_map measurable_fst.aemeasurable hφ_c'.aestronglyMeasurable, hfst]
  have hφ_eq : ∫ z : (Fin d → ℝ) × (Fin d → ℝ), φ z.2 ∂γ = ∫ v, φ v ∂ν := by
    rw [← integral_map measurable_snd.aemeasurable hφ_ν'.aestronglyMeasurable, hsnd]
  rw [hc_eq, hφ_eq] at hint_sum
  have hα_mul :
      α * ∫ z : (Fin d → ℝ) × (Fin d → ℝ), lpVecNormPow p (z.1 - z.2) ∂γ ≤
        α * ζ ^ p :=
    mul_le_mul_of_nonneg_left hcost_le hα
  linarith

/-- **W-MEP weak duality** (`\label{proposition:WMEP}` part 1): for any
`κ ∈ WassMarginalFeasible μ p ζ` and any admissible dual pair `(α, φ)`,
`condDiffEnt μ κ ≤ wmepDualObj μ p ζ α φ`. -/
theorem wmep_dual_weak_duality {p ζ α : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ) (hα : 0 ≤ α)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ)
    {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)} (hκ : κ ∈ WassMarginalFeasible μ p ζ)
    {φ : (Fin d → ℝ) → ℝ} (hφ_meas : Measurable φ)
    (hφ_exp : Integrable (fun v ↦ Real.exp (-φ v)) volume)
    (hφ_bdd : ∀ᵐ x ∂μ, BddBelow (Set.range fun v ↦ α * lpVecNormPow p (x - v) - φ v))
    (hφ_c : Integrable (cAlphaTransform p α φ) μ) :
    condDiffEnt μ κ ≤ (wmepDualObj μ p ζ α φ : EReal) := by
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hκ' := mem_wassMarginalFeasible_iff.mp hκ
  have hle_marg : condDiffEnt μ κ ≤ diffEnt (κ ∘ₘ μ) := condDiffEnt_le_diffEnt hp hκ'.1
  refine hle_marg.trans ?_
  by_cases hbot : diffEnt (κ ∘ₘ μ) = ⊥
  · rw [hbot]; exact bot_le
  obtain ⟨x₀, hx₀⟩ := hφ_bdd.exists
  obtain ⟨hφ_ν, hid⟩ := diffEnt_eq_log_add_integral_sub_klDiv hp hκ'.1.hasLpMoment_comp hbot
    hφ_meas hφ_exp x₀ hx₀
  rw [hid]
  have hkl_nonneg : (0 : EReal) ≤ (klDiv (κ ∘ₘ μ) (volume.tilted (-φ)) : EReal) :=
    EReal.coe_ennreal_nonneg _
  have hstep1 :
      ((∫ v, φ v ∂(κ ∘ₘ μ) + Real.log (∫ v, Real.exp (-φ v)) : ℝ) : EReal) -
          (klDiv (κ ∘ₘ μ) (volume.tilted (-φ)) : EReal) ≤
        ((∫ v, φ v ∂(κ ∘ₘ μ) + Real.log (∫ v, Real.exp (-φ v)) : ℝ) : EReal) :=
    EReal.sub_le_of_le_add (le_add_of_nonneg_right hkl_nonneg)
  refine hstep1.trans ?_
  rw [EReal.coe_le_coe_iff, wmepDualObj_def]
  have hstep2 := integral_phi_le_sub_cTransform hp hζ hα hμ hκ'.1.hasLpMoment_comp hκ'.2
    hφ_ν hφ_bdd hφ_c
  linarith

/-- **W-MEP optimal-value weak duality** (`\label{proposition:WMEP}` part 1):
`wmepValue μ p ζ ≤ wmepDualObj μ p ζ α φ`. -/
theorem wmepValue_le_wmepDualObj {p ζ α : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ) (hα : 0 ≤ α)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ)
    {φ : (Fin d → ℝ) → ℝ} (hφ_meas : Measurable φ)
    (hφ_exp : Integrable (fun v ↦ Real.exp (-φ v)) volume)
    (hφ_bdd : ∀ᵐ x ∂μ, BddBelow (Set.range fun v ↦ α * lpVecNormPow p (x - v) - φ v))
    (hφ_c : Integrable (cAlphaTransform p α φ) μ) :
    wmepValue μ p ζ ≤ (wmepDualObj μ p ζ α φ : EReal) := by
  rw [wmepValue_def]
  refine iSup₂_le fun κ hκ ↦ ?_
  exact wmep_dual_weak_duality hp hζ hα hμ hκ hφ_meas hφ_exp hφ_bdd hφ_c

/-- **W-MEP strong duality** (`\label{proposition:WMEP}` part 1): for `1 ≤ p`, `0 ≤ ζ`, and
`μ ∈ 𝒫ₚ(ℝᵈ)`, the primal W-MEP optimal value equals the infimum of the dual objective over all
nonnegative multipliers `α ≥ 0` and admissible dual potentials `φ`. -/
theorem wmep_dual_strong_duality {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ) :
    wmepValue μ p ζ =
      ⨅ (α : ℝ) (_ : 0 ≤ α) (φ : (Fin d → ℝ) → ℝ) (_ : WMEPAdmissible μ p α φ),
        (wmepDualObj μ p ζ α φ : EReal) := by
  refine le_antisymm ?_ (wmep_dual_strong_duality_le hp hζ hμ)
  refine le_iInf fun α ↦ le_iInf fun hα ↦ le_iInf fun φ ↦ le_iInf fun hφ ↦ ?_
  obtain ⟨hφ_meas, hφ_exp, hφ_bdd, hφ_c⟩ := wmepAdmissible_iff.mp hφ
  exact wmepValue_le_wmepDualObj hp hζ hα hμ hφ_meas hφ_exp hφ_bdd hφ_c

/-- **Unconditional product-kernel reduction** (`\label{remark:W-MEP}`): for any feasible
kernel `κ`, replacing `κ` by the `X`-independent product kernel `Kernel.const _ (κ ∘ₘ μ)`
preserves the induced marginal and Wasserstein feasibility, yields `jointMutualInfo = 0`, and
never decreases conditional differential entropy. -/
theorem wmep_indep_kernel_reduction {p ζ : ℝ} (hp : 1 ≤ p)
    {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ]
    {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)} (hκ : κ ∈ WassMarginalFeasible μ p ζ) :
    let κind := Kernel.const (Fin d → ℝ) (κ ∘ₘ μ)
    κind ∘ₘ μ = κ ∘ₘ μ ∧
    κind ∈ WassMarginalFeasible μ p ζ ∧
    jointMutualInfo μ κind = 0 ∧
    condDiffEnt μ κ ≤ condDiffEnt μ κind ∧
    condDiffEnt μ κind = diffEnt (κ ∘ₘ μ) := by
  have hκ' := mem_wassMarginalFeasible_iff.mp hκ
  have hκM : IsMarkovKernel κ := hκ'.1.isMarkovKernel
  have hν : HasLpMoment p (κ ∘ₘ μ) := hκ'.1.hasLpMoment_comp
  have hνP : IsProbabilityMeasure (κ ∘ₘ μ) := hν.isProbabilityMeasure
  dsimp only
  have hcomp : Kernel.const (Fin d → ℝ) (κ ∘ₘ μ) ∘ₘ μ = κ ∘ₘ μ := by simp
  refine ⟨hcomp, ?_, jointMutualInfo_const μ (κ ∘ₘ μ), ?_,
      condDiffEnt_const μ (κ ∘ₘ μ)⟩
  · refine mem_wassMarginalFeasible_iff.mpr
        ⟨hasKernelLpMoment_iff.mpr ⟨inferInstance, ?_⟩, ?_⟩
    · simpa [hcomp] using hν
    · simpa [hcomp] using hκ'.2
  · rw [condDiffEnt_const μ (κ ∘ₘ μ)]
    exact condDiffEnt_le_diffEnt hp hκ'.1

private theorem ae_eq_comp_of_jointMutualInfo_eq_zero
    {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ]
    {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)} [IsMarkovKernel κ]
    (hI : jointMutualInfo μ κ = 0) :
    ∀ᵐ x ∂μ, κ x = κ ∘ₘ μ := by
  have hkl_prod :
      klDiv (μ ⊗ₘ κ) (μ ⊗ₘ Kernel.const (Fin d → ℝ) (κ ∘ₘ μ)) = klDiv μ μ := by
    rw [Measure.compProd_const, klDiv_self, ← jointMutualInfo_eq_klDiv]
    exact hI
  exact (TauCeti.klDiv_compProd_eq_klDiv_iff (by simp : klDiv μ μ ≠ ∞)).mp hkl_prod

/-- **Unconditional conditional independence of any primal-optimal W-MEP kernel**
(`\label{proposition:WMEP}` part 2 and `\label{remark:W-MEP}`): for `1 ≤ p`, `0 < ζ`, and
`μ ∈ 𝒫ₚ(ℝᵈ)`, every primal-optimal kernel `κW ∈ WassMarginalFeasible μ p ζ` satisfies
`jointMutualInfo μ κW = 0`, `κW x = κW ∘ₘ μ` for `μ`-a.e. `x`, and
`condDiffEnt μ κW = diffEnt (κW ∘ₘ μ)`. -/
theorem wmep_primal_optimal_indep {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 < ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ)
    {κW : Kernel (Fin d → ℝ) (Fin d → ℝ)} (hκW : κW ∈ WassMarginalFeasible μ p ζ)
    (hopt : condDiffEnt μ κW = wmepValue μ p ζ) :
    jointMutualInfo μ κW = 0 ∧
    (∀ᵐ x ∂μ, κW x = κW ∘ₘ μ) ∧
    condDiffEnt μ κW = diffEnt (κW ∘ₘ μ) := by
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hκ' := mem_wassMarginalFeasible_iff.mp hκW
  have hκM : IsMarkovKernel κW := hκ'.1.isMarkovKernel
  have hν : HasLpMoment p (κW ∘ₘ μ) := hκ'.1.hasLpMoment_comp
  have hνP : IsProbabilityMeasure (κW ∘ₘ μ) := hν.isProbabilityMeasure
  by_cases hd : d = 0
  · subst hd
    set ν : Measure (Fin 0 → ℝ) := κW ∘ₘ μ
    have hκ_eq : κW = Kernel.const (Fin 0 → ℝ) ν := by
      ext x s _
      rw [Kernel.const_apply]
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨y, hy⟩
      · simp
      · have hs : s = Set.univ := Set.eq_univ_of_forall fun z ↦ Subsingleton.elim z y ▸ hy
        rw [hs, measure_univ, measure_univ]
    rw [hκ_eq]
    refine ⟨jointMutualInfo_const μ ν, ae_of_all _ fun _ ↦ by simp, by simp [condDiffEnt_const]⟩
  · let _ : NeZero d := ⟨hd⟩
    have hne_bot_val : wmepValue μ p ζ ≠ ⊥ := by
      intro hbot
      have hle : ((amepOptVal d p ζ : ℝ) : EReal) ≤ ⊥ := by
        rw [← amep_optimal_value (d := d) hp hζ hμ, ← hbot]
        exact amapValue_le_wmepValue hp hζ.le hμ
      exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
    have hle_marg : condDiffEnt μ κW ≤ diffEnt (κW ∘ₘ μ) := condDiffEnt_le_diffEnt hp hκ'.1
    have hmarg_le_val : diffEnt (κW ∘ₘ μ) ≤ wmepValue μ p ζ := by
      rw [wmepValue_eq_wmepMarginalValue hp μ, wmepMarginalValue_def]
      exact le_iSup₂_of_le (κW ∘ₘ μ) (mem_wassFeasible_iff.mpr ⟨hν, hκ'.2⟩) le_rfl
    have hmarg_eq_val : diffEnt (κW ∘ₘ μ) = wmepValue μ p ζ :=
      le_antisymm hmarg_le_val (hopt ▸ hle_marg)
    have hcond_eq_marg : condDiffEnt μ κW = diffEnt (κW ∘ₘ μ) :=
      hopt.trans hmarg_eq_val.symm
    have hlt_top : diffEnt (κW ∘ₘ μ) < ⊤ := diffEnt_lt_top_of_hasLpMoment hp hν
    have hne_bot : diffEnt (κW ∘ₘ μ) ≠ ⊥ := hmarg_eq_val ▸ hne_bot_val
    have hI_zero : jointMutualInfo μ κW = 0 := by
      have hcond_sub := condDiffEnt_eq_diffEnt_sub_mutualInfo hp hκ'.1
      rw [hcond_eq_marg] at hcond_sub
      induction hE : diffEnt (κW ∘ₘ μ) using EReal.rec with
      | bot => exact absurd hE hne_bot
      | top => rw [hE] at hlt_top; exact absurd hlt_top (lt_irrefl _)
      | coe r =>
          rw [hE] at hcond_sub
          set I : ℝ≥0∞ := jointMutualInfo μ κW
          have hI_ne_top : I ≠ ⊤ := by
            intro htop
            rw [htop, EReal.coe_ennreal_top, EReal.sub_top] at hcond_sub
            exact absurd hcond_sub (EReal.coe_ne_bot r)
          have hI_real : (I : EReal) = ((I.toReal : ℝ) : EReal) := by
            conv_lhs => rw [← ENNReal.ofReal_toReal hI_ne_top]
            rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
          rw [hI_real, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hcond_sub
          have hI0 : I.toReal = 0 := by linarith
          rw [← ENNReal.ofReal_toReal hI_ne_top, hI0, ENNReal.ofReal_zero]
    exact ⟨hI_zero, ae_eq_comp_of_jointMutualInfo_eq_zero hI_zero, hcond_eq_marg⟩

/-- Optimality predicate for a W-MEP dual pair `(αW, φW)` at nominal `μ`, exponent `p`, and
radius `ζ`. -/
def IsWMEPDualOptimal (μ : Measure (Fin d → ℝ)) (p ζ αW : ℝ) (φW : (Fin d → ℝ) → ℝ) : Prop :=
  0 ≤ αW ∧ WMEPAdmissible μ p αW φW ∧
    ∀ (α : ℝ) (φ : (Fin d → ℝ) → ℝ),
      0 ≤ α → WMEPAdmissible μ p α φ → wmepDualObj μ p ζ αW φW ≤ wmepDualObj μ p ζ α φ

theorem isWMEPDualOptimal_def (μ : Measure (Fin d → ℝ)) (p ζ αW : ℝ) (φW : (Fin d → ℝ) → ℝ) :
    IsWMEPDualOptimal μ p ζ αW φW ↔
      0 ≤ αW ∧ WMEPAdmissible μ p αW φW ∧
        ∀ (α : ℝ) (φ : (Fin d → ℝ) → ℝ),
          0 ≤ α → WMEPAdmissible μ p α φ → wmepDualObj μ p ζ αW φW ≤ wmepDualObj μ p ζ α φ := by
  rw [IsWMEPDualOptimal]

@[simp] theorem isWMEPDualOptimal_iff {μ : Measure (Fin d → ℝ)} {p ζ αW : ℝ}
    {φW : (Fin d → ℝ) → ℝ} :
    IsWMEPDualOptimal μ p ζ αW φW ↔
      0 ≤ αW ∧ WMEPAdmissible μ p αW φW ∧
        ∀ (α : ℝ) (φ : (Fin d → ℝ) → ℝ),
          0 ≤ α → WMEPAdmissible μ p α φ → wmepDualObj μ p ζ αW φW ≤ wmepDualObj μ p ζ α φ := by
  rw [IsWMEPDualOptimal]

private theorem wmepValue_eq_dualObj_of_isWMEPDualOptimal {p ζ αW : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ)
    {φW : (Fin d → ℝ) → ℝ} (hdual : IsWMEPDualOptimal μ p ζ αW φW) :
    wmepValue μ p ζ = (wmepDualObj μ p ζ αW φW : EReal) := by
  obtain ⟨hαW, hadmW, hminW⟩ := isWMEPDualOptimal_iff.mp hdual
  rw [wmep_dual_strong_duality hp hζ hμ]
  refine le_antisymm ?_ ?_
  · exact iInf_le_of_le αW (iInf_le_of_le hαW (iInf_le_of_le φW (iInf_le _ hadmW)))
  · refine le_iInf fun α ↦ le_iInf fun hα ↦ le_iInf fun φ ↦ le_iInf fun hφ ↦ ?_
    exact EReal.coe_le_coe_iff.mpr (hminW α φ hα hφ)

/-- **W-MEP optimal marginal and conditional independence** (`\label{proposition:WMEP}` part 2 and
`\label{remark:W-MEP}`): for any `1 ≤ p`, `0 ≤ ζ`, `μ ∈ 𝒫ₚ(ℝᵈ)`, and dual-optimal pair `(αW, φW)`
(`IsWMEPDualOptimal μ p ζ αW φW`):
1. the Gibbs measure `volume.tilted (-φW)` is Wasserstein-feasible and attains `wmepValue μ p ζ`,
2. every primal-optimal marginal `νW ∈ WassFeasible μ p ζ` equals `volume.tilted (-φW)` with
   density `exp (-φW v) / ∫ u, exp (-φW u)`, and
3. every primal-optimal kernel `κW ∈ WassMarginalFeasible μ p ζ` has marginal
   `κW ∘ₘ μ = volume.tilted (-φW)`, satisfies `jointMutualInfo μ κW = 0` and `κW x = κW ∘ₘ μ`
   for `μ`-a.e. `x`, and attains `condDiffEnt μ κW = diffEnt (κW ∘ₘ μ)`. -/
theorem wmep_optimal_marginal_and_indep {p ζ αW : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ)
    {φW : (Fin d → ℝ) → ℝ} (hdual : IsWMEPDualOptimal μ p ζ αW φW) :
    ((volume : Measure (Fin d → ℝ)).tilted (-φW) ∈ WassFeasible μ p ζ ∧
      diffEnt ((volume : Measure (Fin d → ℝ)).tilted (-φW)) = wmepValue μ p ζ) ∧
    (∀ νW ∈ WassFeasible μ p ζ, diffEnt νW = wmepValue μ p ζ →
      νW = (volume : Measure (Fin d → ℝ)).tilted (-φW) ∧
      (∀ s : Set (Fin d → ℝ),
        νW s =
          ∫⁻ v in s,
            ENNReal.ofReal
              (Real.exp (-φW v) / ∫ u : Fin d → ℝ, Real.exp (-φW u)) ∂volume)) ∧
    (∀ κW ∈ WassMarginalFeasible μ p ζ, condDiffEnt μ κW = wmepValue μ p ζ →
      κW ∘ₘ μ = (volume : Measure (Fin d → ℝ)).tilted (-φW) ∧
      (∀ s : Set (Fin d → ℝ),
        (κW ∘ₘ μ) s =
          ∫⁻ v in s,
            ENNReal.ofReal
              (Real.exp (-φW v) / ∫ u : Fin d → ℝ, Real.exp (-φW u)) ∂volume) ∧
      jointMutualInfo μ κW = 0 ∧
      (∀ᵐ x ∂μ, κW x = κW ∘ₘ μ) ∧
      condDiffEnt μ κW = diffEnt (κW ∘ₘ μ)) := by
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨hα, hadm, _⟩ := isWMEPDualOptimal_iff.mp hdual
  obtain ⟨hφ_meas, hφ_exp, hφ_bdd, hφ_c⟩ := wmepAdmissible_iff.mp hadm
  have hval : wmepValue μ p ζ = (wmepDualObj μ p ζ αW φW : EReal) :=
    wmepValue_eq_dualObj_of_isWMEPDualOptimal hp hζ hμ hdual
  have hprob_tilt : IsProbabilityMeasure ((volume : Measure (Fin d → ℝ)).tilted (-φW)) :=
    isProbabilityMeasure_tilted hφ_exp
  have hpart_b : ∀ νW ∈ WassFeasible μ p ζ, diffEnt νW = wmepValue μ p ζ →
      νW = (volume : Measure (Fin d → ℝ)).tilted (-φW) ∧
      (∀ s : Set (Fin d → ℝ),
        νW s =
          ∫⁻ v in s,
            ENNReal.ofReal
              (Real.exp (-φW v) / ∫ u : Fin d → ℝ, Real.exp (-φW u)) ∂volume) := by
    intro νW hνW hopt_ν
    obtain ⟨hν_mom, hν_wp⟩ := mem_wassFeasible_iff.mp hνW
    have hνP : IsProbabilityMeasure νW := hν_mom.isProbabilityMeasure
    have hne_bot : diffEnt νW ≠ ⊥ := by
      rw [hopt_ν, hval]
      exact EReal.coe_ne_bot _
    obtain ⟨x₀, hx₀⟩ := hφ_bdd.exists
    obtain ⟨hφ_ν, hdiff⟩ := diffEnt_eq_log_add_integral_sub_klDiv hp hν_mom hne_bot
      hφ_meas hφ_exp x₀ hx₀
    have hdual_le :
        ∫ v, φW v ∂νW + Real.log (∫ v, Real.exp (-φW v)) ≤ wmepDualObj μ p ζ αW φW := by
      rw [wmepDualObj_def]
      have hstep2 := integral_phi_le_sub_cTransform hp hζ hα hμ hν_mom hν_wp hφ_ν hφ_bdd hφ_c
      linarith
    set A : ℝ := ∫ v, φW v ∂νW + Real.log (∫ v, Real.exp (-φW v))
    set K : ℝ≥0∞ := klDiv νW ((volume : Measure (Fin d → ℝ)).tilted (-φW))
    have hchain : (wmepDualObj μ p ζ αW φW : EReal) = (A : EReal) - (K : EReal) := by
      rw [← hval, ← hopt_ν, hdiff]
    have hK_ne_top : K ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_ennreal_top, EReal.sub_top] at hchain
      exact absurd hchain (EReal.coe_ne_bot _)
    have hK_real : (K : EReal) = ((K.toReal : ℝ) : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hK_ne_top]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rw [hK_real, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hchain
    have hK_nn : 0 ≤ K.toReal := ENNReal.toReal_nonneg
    have hK_zero_real : K.toReal = 0 := by linarith
    have hK_zero : K = 0 := by
      rw [← ENNReal.ofReal_toReal hK_ne_top, hK_zero_real, ENNReal.ofReal_zero]
    have hν_eq : νW = (volume : Measure (Fin d → ℝ)).tilted (-φW) :=
      (InformationTheory.klDiv_eq_zero_iff).mp hK_zero
    refine ⟨hν_eq, fun s ↦ ?_⟩
    rw [hν_eq, tilted_apply]
    rfl
  have hpart_a :
      (volume : Measure (Fin d → ℝ)).tilted (-φW) ∈ WassFeasible μ p ζ ∧
        diffEnt ((volume : Measure (Fin d → ℝ)).tilted (-φW)) = wmepValue μ p ζ := by
    obtain ⟨ν₀, hν₀_feas, hν₀_opt⟩ := exists_wmep_primal_optimal hp hζ hμ
    have hν₀_eq := (hpart_b ν₀ hν₀_feas hν₀_opt).1
    rw [← hν₀_eq]
    exact ⟨hν₀_feas, hν₀_opt⟩
  have hpart_c : ∀ κW ∈ WassMarginalFeasible μ p ζ, condDiffEnt μ κW = wmepValue μ p ζ →
      κW ∘ₘ μ = (volume : Measure (Fin d → ℝ)).tilted (-φW) ∧
      (∀ s : Set (Fin d → ℝ),
        (κW ∘ₘ μ) s =
          ∫⁻ v in s,
            ENNReal.ofReal
              (Real.exp (-φW v) / ∫ u : Fin d → ℝ, Real.exp (-φW u)) ∂volume) ∧
      jointMutualInfo μ κW = 0 ∧
      (∀ᵐ x ∂μ, κW x = κW ∘ₘ μ) ∧
      condDiffEnt μ κW = diffEnt (κW ∘ₘ μ) := by
    intro κW hκW hopt_κ
    have hκ' := mem_wassMarginalFeasible_iff.mp hκW
    have hκM : IsMarkovKernel κW := hκ'.1.isMarkovKernel
    have hν : HasLpMoment p (κW ∘ₘ μ) := hκ'.1.hasLpMoment_comp
    have hνP : IsProbabilityMeasure (κW ∘ₘ μ) := hν.isProbabilityMeasure
    have hstrong : condDiffEnt μ κW = (wmepDualObj μ p ζ αW φW : EReal) :=
      hopt_κ.trans hval
    have hne_bot_cond : condDiffEnt μ κW ≠ ⊥ := by
      rw [hstrong]
      exact EReal.coe_ne_bot _
    have hne_bot_marg : diffEnt (κW ∘ₘ μ) ≠ ⊥ := by
      intro hbot
      apply hne_bot_cond
      have hle := condDiffEnt_le_diffEnt hp hκ'.1
      rw [hbot] at hle
      exact le_bot_iff.mp hle
    obtain ⟨x₀, hx₀⟩ := hφ_bdd.exists
    obtain ⟨hφ_ν, hdiff⟩ := diffEnt_eq_log_add_integral_sub_klDiv hp hν hne_bot_marg
      hφ_meas hφ_exp x₀ hx₀
    have hcond_eq := condDiffEnt_eq_diffEnt_sub_mutualInfo hp hκ'.1
    have hdual_le :
        ∫ v, φW v ∂(κW ∘ₘ μ) + Real.log (∫ v, Real.exp (-φW v)) ≤
          wmepDualObj μ p ζ αW φW := by
      rw [wmepDualObj_def]
      have hstep2 := integral_phi_le_sub_cTransform hp hζ hα hμ hν hκ'.2 hφ_ν hφ_bdd hφ_c
      linarith
    set A : ℝ := ∫ v, φW v ∂(κW ∘ₘ μ) + Real.log (∫ v, Real.exp (-φW v))
    set K : ℝ≥0∞ := klDiv (κW ∘ₘ μ) ((volume : Measure (Fin d → ℝ)).tilted (-φW))
    set I : ℝ≥0∞ := jointMutualInfo μ κW
    have hchain :
        (wmepDualObj μ p ζ αW φW : EReal) =
          ((A : EReal) - (K : EReal)) - (I : EReal) := by
      rw [← hstrong, hcond_eq, hdiff]
    have hK_ne_top : K ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_ennreal_top, EReal.sub_top, EReal.bot_sub] at hchain
      exact absurd hchain (EReal.coe_ne_bot _)
    have hI_ne_top : I ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_ennreal_top, EReal.sub_top] at hchain
      exact absurd hchain (EReal.coe_ne_bot _)
    have hK_real : (K : EReal) = ((K.toReal : ℝ) : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hK_ne_top]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    have hI_real : (I : EReal) = ((I.toReal : ℝ) : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hI_ne_top]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rw [hK_real, hI_real, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hchain
    have hK_nn : 0 ≤ K.toReal := ENNReal.toReal_nonneg
    have hI_nn : 0 ≤ I.toReal := ENNReal.toReal_nonneg
    have hK_zero_real : K.toReal = 0 := by linarith
    have hI_zero_real : I.toReal = 0 := by linarith
    have hK_zero : K = 0 := by
      rw [← ENNReal.ofReal_toReal hK_ne_top, hK_zero_real, ENNReal.ofReal_zero]
    have hI_zero : I = 0 := by
      rw [← ENNReal.ofReal_toReal hI_ne_top, hI_zero_real, ENNReal.ofReal_zero]
    have hmarg_eq : κW ∘ₘ μ = (volume : Measure (Fin d → ℝ)).tilted (-φW) :=
      (InformationTheory.klDiv_eq_zero_iff).mp hK_zero
    refine ⟨hmarg_eq, ?_, hI_zero, ae_eq_comp_of_jointMutualInfo_eq_zero hI_zero, ?_⟩
    · intro s
      rw [hmarg_eq, tilted_apply]
      rfl
    · rw [hcond_eq, hI_zero, EReal.coe_ennreal_zero, sub_zero]
  exact ⟨hpart_a, hpart_b, hpart_c⟩

end WMEPDualAndOptimality

section WMEP1

variable {d : ℕ}

/-- `α`-Lipschitz predicate w.r.t. the `ℓ₁` metric `lpVecDist 1`:
`|φ v - φ x| ≤ α * lpVecDist 1 v x` for all `x, v`. -/
def IsL1Lipschitz (α : ℝ) (φ : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x v : Fin d → ℝ, |φ v - φ x| ≤ α * lpVecDist 1 v x

theorem isL1Lipschitz_def (α : ℝ) (φ : (Fin d → ℝ) → ℝ) :
    IsL1Lipschitz α φ ↔ ∀ x v : Fin d → ℝ, |φ v - φ x| ≤ α * lpVecDist 1 v x := by
  rw [IsL1Lipschitz]

@[simp] theorem isL1Lipschitz_iff {α : ℝ} {φ : (Fin d → ℝ) → ℝ} :
    IsL1Lipschitz α φ ↔ ∀ x v : Fin d → ℝ, |φ v - φ x| ≤ α * lpVecDist 1 v x := by
  rw [IsL1Lipschitz]

/-- Best nonnegative `ℓ₁`-Lipschitz constant `Lip(φ)`. -/
def l1LipConst (φ : (Fin d → ℝ) → ℝ) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ IsL1Lipschitz α φ}

theorem l1LipConst_def (φ : (Fin d → ℝ) → ℝ) :
    l1LipConst φ = sInf {α : ℝ | 0 ≤ α ∧ IsL1Lipschitz α φ} := by
  rw [l1LipConst]

theorem isL1Lipschitz_l1LipConst {α₀ : ℝ} (hα₀ : 0 ≤ α₀) {φ : (Fin d → ℝ) → ℝ}
    (hφ : IsL1Lipschitz α₀ φ) :
    0 ≤ l1LipConst φ ∧ IsL1Lipschitz (l1LipConst φ) φ := by
  set S : Set ℝ := {α : ℝ | 0 ≤ α ∧ IsL1Lipschitz α φ}
  have hne : S.Nonempty := ⟨α₀, hα₀, hφ⟩
  have h0 : 0 ≤ l1LipConst φ := by
    rw [l1LipConst_def]
    exact le_csInf hne fun α hα ↦ hα.1
  refine ⟨h0, isL1Lipschitz_iff.mpr fun x v ↦ ?_⟩
  have hd : 0 ≤ lpVecDist 1 v x := by
    rw [lpVecDist_def]
    exact lpVecNorm_nonneg 1 _
  rcases eq_or_lt_of_le hd with h0d | hposd
  · have hle : |φ v - φ x| ≤ α₀ * lpVecDist 1 v x := isL1Lipschitz_iff.mp hφ x v
    rw [← h0d, mul_zero] at hle ⊢
    exact hle
  · rw [← div_le_iff₀ hposd, l1LipConst_def]
    refine le_csInf hne fun α hα ↦ ?_
    exact (div_le_iff₀ hposd).mpr (isL1Lipschitz_iff.mp hα.2 x v)

theorem l1LipConst_le {α : ℝ} (hα : 0 ≤ α) {φ : (Fin d → ℝ) → ℝ}
    (hφ : IsL1Lipschitz α φ) :
    l1LipConst φ ≤ α := by
  rw [l1LipConst_def]
  exact csInf_le ⟨0, fun β hβ ↦ hβ.1⟩ ⟨hα, hφ⟩

/-- `W₁`-MEP dual objective: `log (∫ v, exp (-φ v)) + ∫ x, φ x ∂μ + α * ζ`. -/
def wmep1DualObj (μ : Measure (Fin d → ℝ)) (ζ α : ℝ)
    (φ : (Fin d → ℝ) → ℝ) : ℝ :=
  Real.log (∫ v : Fin d → ℝ, Real.exp (-φ v)) + ∫ x, φ x ∂μ + α * ζ

theorem wmep1DualObj_def (μ : Measure (Fin d → ℝ)) (ζ α : ℝ)
    (φ : (Fin d → ℝ) → ℝ) :
    wmep1DualObj μ ζ α φ =
      Real.log (∫ v : Fin d → ℝ, Real.exp (-φ v)) + ∫ x, φ x ∂μ + α * ζ := by
  rw [wmep1DualObj]

@[simp] theorem wmep1DualObj_apply (μ : Measure (Fin d → ℝ)) (ζ α : ℝ)
    (φ : (Fin d → ℝ) → ℝ) :
    wmep1DualObj μ ζ α φ =
      Real.log (∫ v : Fin d → ℝ, Real.exp (-φ v)) + ∫ x, φ x ∂μ + α * ζ := by
  rw [wmep1DualObj]

/-- Admissibility predicate for a `W₁`-MEP Lipschitz dual potential `φ` at constant `α` and
nominal `μ`. -/
def WMEP1Admissible (μ : Measure (Fin d → ℝ)) (α : ℝ) (φ : (Fin d → ℝ) → ℝ) : Prop :=
  Measurable φ ∧ IsL1Lipschitz α φ ∧
    Integrable (fun v ↦ Real.exp (-φ v)) volume ∧ Integrable φ μ

theorem wmep1Admissible_def (μ : Measure (Fin d → ℝ)) (α : ℝ) (φ : (Fin d → ℝ) → ℝ) :
    WMEP1Admissible μ α φ ↔
      Measurable φ ∧ IsL1Lipschitz α φ ∧
        Integrable (fun v ↦ Real.exp (-φ v)) volume ∧ Integrable φ μ := by
  rw [WMEP1Admissible]

@[simp] theorem wmep1Admissible_iff {μ : Measure (Fin d → ℝ)} {α : ℝ}
    {φ : (Fin d → ℝ) → ℝ} :
    WMEP1Admissible μ α φ ↔
      Measurable φ ∧ IsL1Lipschitz α φ ∧
        Integrable (fun v ↦ Real.exp (-φ v)) volume ∧ Integrable φ μ := by
  rw [WMEP1Admissible]

/-- Optimality predicate for a `W₁`-MEP Lipschitz dual pair `(αW, φW)`. -/
def IsWMEP1DualOptimal (μ : Measure (Fin d → ℝ)) (ζ αW : ℝ) (φW : (Fin d → ℝ) → ℝ) : Prop :=
  0 ≤ αW ∧ WMEP1Admissible μ αW φW ∧
    ∀ (α : ℝ) (φ : (Fin d → ℝ) → ℝ),
      0 ≤ α → WMEP1Admissible μ α φ → wmep1DualObj μ ζ αW φW ≤ wmep1DualObj μ ζ α φ

theorem isWMEP1DualOptimal_def (μ : Measure (Fin d → ℝ)) (ζ αW : ℝ) (φW : (Fin d → ℝ) → ℝ) :
    IsWMEP1DualOptimal μ ζ αW φW ↔
      0 ≤ αW ∧ WMEP1Admissible μ αW φW ∧
        ∀ (α : ℝ) (φ : (Fin d → ℝ) → ℝ),
          0 ≤ α → WMEP1Admissible μ α φ → wmep1DualObj μ ζ αW φW ≤ wmep1DualObj μ ζ α φ := by
  rw [IsWMEP1DualOptimal]

@[simp] theorem isWMEP1DualOptimal_iff {μ : Measure (Fin d → ℝ)} {ζ αW : ℝ}
    {φW : (Fin d → ℝ) → ℝ} :
    IsWMEP1DualOptimal μ ζ αW φW ↔
      0 ≤ αW ∧ WMEP1Admissible μ αW φW ∧
        ∀ (α : ℝ) (φ : (Fin d → ℝ) → ℝ),
          0 ≤ α → WMEP1Admissible μ α φ → wmep1DualObj μ ζ αW φW ≤ wmep1DualObj μ ζ α φ := by
  rw [IsWMEP1DualOptimal]

private theorem lpVecDist_one_eq_lpVecNormPow (x v : Fin d → ℝ) :
    lpVecDist 1 v x = lpVecNormPow 1 (x - v) := by
  rw [lpVecDist_def, lpVecNorm_def, div_one, Real.rpow_one, lpVecNormPow_sub_comm]

theorem bddBelow_cAlpha_one_of_isL1Lipschitz {α : ℝ} {φ : (Fin d → ℝ) → ℝ}
    (hφ : IsL1Lipschitz α φ) (x : Fin d → ℝ) :
    BddBelow (Set.range fun v ↦ α * lpVecNormPow 1 (x - v) - φ v) := by
  refine ⟨-φ x, ?_⟩
  rintro _ ⟨v, rfl⟩
  have h1 : φ v - φ x ≤ α * lpVecNormPow 1 (x - v) := by
    rw [← lpVecDist_one_eq_lpVecNormPow]
    exact (le_abs_self _).trans (isL1Lipschitz_iff.mp hφ x v)
  linarith

/-- For `p = 1` and `α`-Lipschitz `φ`, the `c_α`-transform equals `-φ`. -/
theorem cAlphaTransform_one_eq_neg {α : ℝ} {φ : (Fin d → ℝ) → ℝ}
    (hφ : IsL1Lipschitz α φ) (x : Fin d → ℝ) :
    cAlphaTransform 1 α φ x = -φ x := by
  rw [cAlphaTransform_def]
  refine le_antisymm ?_ ?_
  · calc ⨅ v : Fin d → ℝ, α * lpVecNormPow 1 (x - v) - φ v
        ≤ α * lpVecNormPow 1 (x - x) - φ x :=
          ciInf_le (bddBelow_cAlpha_one_of_isL1Lipschitz hφ x) x
      _ = -φ x := by rw [sub_self, lpVecNormPow_zero 1 one_ne_zero, mul_zero, zero_sub]
  · refine le_ciInf fun v ↦ ?_
    have h1 : φ v - φ x ≤ α * lpVecNormPow 1 (x - v) := by
      rw [← lpVecDist_one_eq_lpVecNormPow]
      exact (le_abs_self _).trans (isL1Lipschitz_iff.mp hφ x v)
    linarith

theorem wmepDualObj_one_eq_wmep1DualObj (μ : Measure (Fin d → ℝ)) (ζ α : ℝ)
    {φ : (Fin d → ℝ) → ℝ} (hφ : IsL1Lipschitz α φ) :
    wmepDualObj μ 1 ζ α φ = wmep1DualObj μ ζ α φ := by
  rw [wmepDualObj_def, wmep1DualObj_def, Real.rpow_one]
  have hfun : cAlphaTransform 1 α φ = fun x ↦ -φ x :=
    funext (cAlphaTransform_one_eq_neg hφ)
  rw [hfun, integral_neg, sub_neg_eq_add]

/-- **Lipschitz-potential `W₁`-MEP dual characterization** (`\label{corollary:WMEP1}`):
for any `α ≥ 0` and `α`-Lipschitz measurable potential `φ` with `exp (-φ) ∈ L¹(volume)` and
`φ ∈ L¹(μ)`, weak duality holds with `wmep1DualObj μ ζ α φ` as well as with the optimal
Lipschitz constant `l1LipConst φ`. -/
theorem wmep1_dual_lipschitz {ζ α : ℝ} (hζ : 0 ≤ ζ) (hα : 0 ≤ α)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment 1 μ)
    {φ : (Fin d → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_lip : IsL1Lipschitz α φ)
    (hφ_exp : Integrable (fun v ↦ Real.exp (-φ v)) volume)
    (hφ_int : Integrable φ μ) :
    wmepValue μ 1 ζ ≤ (wmep1DualObj μ ζ (l1LipConst φ) φ : EReal) ∧
    wmep1DualObj μ ζ (l1LipConst φ) φ ≤ wmep1DualObj μ ζ α φ ∧
    wmepValue μ 1 ζ ≤ (wmep1DualObj μ ζ α φ : EReal) := by
  obtain ⟨hlip0, hlip_c⟩ := isL1Lipschitz_l1LipConst hα hφ_lip
  have hbdd_l : ∀ᵐ x ∂μ,
      BddBelow (Set.range fun v ↦ l1LipConst φ * lpVecNormPow 1 (x - v) - φ v) :=
    ae_of_all μ (bddBelow_cAlpha_one_of_isL1Lipschitz hlip_c)
  have hc_l : Integrable (cAlphaTransform 1 (l1LipConst φ) φ) μ := by
    rw [show cAlphaTransform 1 (l1LipConst φ) φ = fun x ↦ -φ x from
      funext (cAlphaTransform_one_eq_neg hlip_c)]
    exact hφ_int.neg
  have h1 : wmepValue μ 1 ζ ≤ (wmep1DualObj μ ζ (l1LipConst φ) φ : EReal) := by
    rw [← wmepDualObj_one_eq_wmep1DualObj μ ζ (l1LipConst φ) hlip_c]
    exact wmepValue_le_wmepDualObj le_rfl hζ hlip0 hμ hφ_meas hφ_exp hbdd_l hc_l
  have h2 : wmep1DualObj μ ζ (l1LipConst φ) φ ≤ wmep1DualObj μ ζ α φ := by
    rw [wmep1DualObj_def, wmep1DualObj_def]
    have hle : l1LipConst φ * ζ ≤ α * ζ :=
      mul_le_mul_of_nonneg_right (l1LipConst_le hα hφ_lip) hζ
    linarith
  exact ⟨h1, h2, h1.trans (EReal.coe_le_coe_iff.mpr h2)⟩

/-- **`W₁`-MEP Lipschitz-potential strong duality** (`\label{corollary:WMEP1}` part 1):
for `0 ≤ ζ` and `μ ∈ 𝒫₁(ℝᵈ)`, `wmepValue μ 1 ζ` equals both the infimum of `wmep1DualObj` over
admissible Lipschitz pairs `(α, φ)` and the infimum over admissible Lipschitz potentials `φ` with
optimal constant `l1LipConst φ`, matching the general `p = 1` W-MEP dual infimum. -/
theorem wmep1_dual_strong_duality {ζ : ℝ} (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment 1 μ) :
    wmepValue μ 1 ζ =
      (⨅ (α : ℝ) (_ : 0 ≤ α) (φ : (Fin d → ℝ) → ℝ) (_ : WMEP1Admissible μ α φ),
        (wmep1DualObj μ ζ α φ : EReal)) ∧
    wmepValue μ 1 ζ =
      (⨅ (φ : (Fin d → ℝ) → ℝ) (_ : ∃ α ≥ 0, WMEP1Admissible μ α φ),
        (wmep1DualObj μ ζ (l1LipConst φ) φ : EReal)) ∧
    (⨅ (α : ℝ) (_ : 0 ≤ α) (φ : (Fin d → ℝ) → ℝ) (_ : WMEPAdmissible μ 1 α φ),
      (wmepDualObj μ 1 ζ α φ : EReal)) =
      (⨅ (φ : (Fin d → ℝ) → ℝ) (_ : ∃ α ≥ 0, WMEP1Admissible μ α φ),
        (wmep1DualObj μ ζ (l1LipConst φ) φ : EReal)) := by
  set I1 : EReal :=
    ⨅ (α : ℝ) (_ : 0 ≤ α) (φ : (Fin d → ℝ) → ℝ) (_ : WMEP1Admissible μ α φ),
      (wmep1DualObj μ ζ α φ : EReal)
  set I2 : EReal :=
    ⨅ (φ : (Fin d → ℝ) → ℝ) (_ : ∃ α ≥ 0, WMEP1Admissible μ α φ),
      (wmep1DualObj μ ζ (l1LipConst φ) φ : EReal)
  have hval_le_I2 : wmepValue μ 1 ζ ≤ I2 := by
    refine le_iInf fun φ ↦ le_iInf fun ⟨α, hα, hadm⟩ ↦ ?_
    obtain ⟨hφ_meas, hφ_lip, hφ_exp, hφ_int⟩ := wmep1Admissible_iff.mp hadm
    exact (wmep1_dual_lipschitz hζ hα hμ hφ_meas hφ_lip hφ_exp hφ_int).1
  have hI2_le_I1 : I2 ≤ I1 := by
    refine le_iInf fun α ↦ le_iInf fun hα ↦ le_iInf fun φ ↦ le_iInf fun hadm ↦ ?_
    obtain ⟨hφ_meas, hφ_lip, hφ_exp, hφ_int⟩ := wmep1Admissible_iff.mp hadm
    have hI2_le : I2 ≤ (wmep1DualObj μ ζ (l1LipConst φ) φ : EReal) :=
      iInf_le_of_le φ (iInf_le _ ⟨α, hα, hadm⟩)
    exact hI2_le.trans (EReal.coe_le_coe_iff.mpr
      (wmep1_dual_lipschitz hζ hα hμ hφ_meas hφ_lip hφ_exp hφ_int).2.1)
  have hI1_le_val : I1 ≤ wmepValue μ 1 ζ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨α, φ, hα, hφ_lip, hφ_meas, hφ_exp, hφ_int, hobj_lt⟩ :=
      wmep1_dual_strong_duality_approx hζ hμ I1 hlt
    have hadm : WMEP1Admissible μ α φ :=
      wmep1Admissible_iff.mpr ⟨hφ_meas, isL1Lipschitz_iff.mpr hφ_lip, hφ_exp, hφ_int⟩
    have hle : I1 ≤ (wmep1DualObj μ ζ α φ : EReal) :=
      iInf_le_of_le α (iInf_le_of_le hα (iInf_le_of_le φ (iInf_le _ hadm)))
    rw [wmep1DualObj_def] at hle
    exact not_le.mpr hobj_lt hle
  have h1 : wmepValue μ 1 ζ = I1 := le_antisymm (hval_le_I2.trans hI2_le_I1) hI1_le_val
  have h2 : wmepValue μ 1 ζ = I2 := le_antisymm hval_le_I2 (hI2_le_I1.trans hI1_le_val)
  exact ⟨h1, h2, (wmep_dual_strong_duality le_rfl hζ hμ).symm.trans h2⟩

private theorem isWMEPDualOptimal_of_isWMEP1DualOptimal {ζ αW : ℝ} (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment 1 μ)
    {φW : (Fin d → ℝ) → ℝ} (hdual : IsWMEP1DualOptimal μ ζ αW φW) :
    IsWMEPDualOptimal μ 1 ζ αW φW := by
  obtain ⟨hαW, hadm1, hmin1⟩ := isWMEP1DualOptimal_iff.mp hdual
  obtain ⟨hφ_meas, hφ_lip, hφ_exp, hφ_int⟩ := wmep1Admissible_iff.mp hadm1
  have hbdd : ∀ᵐ x ∂μ, BddBelow (Set.range fun v ↦ αW * lpVecNormPow 1 (x - v) - φW v) :=
    ae_of_all μ (bddBelow_cAlpha_one_of_isL1Lipschitz hφ_lip)
  have hc : Integrable (cAlphaTransform 1 αW φW) μ := by
    rw [show cAlphaTransform 1 αW φW = fun x ↦ -φW x from
      funext (cAlphaTransform_one_eq_neg hφ_lip)]
    exact hφ_int.neg
  have hadm : WMEPAdmissible μ 1 αW φW :=
    wmepAdmissible_iff.mpr ⟨hφ_meas, hφ_exp, hbdd, hc⟩
  have hval_eq : wmepValue μ 1 ζ = (wmep1DualObj μ ζ αW φW : EReal) := by
    rw [(wmep1_dual_strong_duality hζ hμ).1]
    refine le_antisymm ?_ ?_
    · exact iInf_le_of_le αW (iInf_le_of_le hαW (iInf_le_of_le φW (iInf_le _ hadm1)))
    · refine le_iInf fun α ↦ le_iInf fun hα ↦ le_iInf fun φ ↦ le_iInf fun hφ ↦ ?_
      exact EReal.coe_le_coe_iff.mpr (hmin1 α φ hα hφ)
  refine isWMEPDualOptimal_iff.mpr ⟨hαW, hadm, fun α φ hα hφ ↦ ?_⟩
  obtain ⟨hm, he, hb, hci⟩ := wmepAdmissible_iff.mp hφ
  rw [wmepDualObj_one_eq_wmep1DualObj μ ζ αW hφ_lip]
  refine EReal.coe_le_coe_iff.mp ?_
  rw [← hval_eq]
  exact wmepValue_le_wmepDualObj le_rfl hζ hα hμ hm he hb hci

/-- **Optimal marginal and conditional independence for `W₁`-MEP**
(`\label{corollary:WMEP1}` part 2): for any `0 ≤ ζ`, `μ ∈ 𝒫₁(ℝᵈ)`, and `W₁`-dual-optimal pair
`(αW, φW)` (`IsWMEP1DualOptimal μ ζ αW φW`), the Gibbs measure `volume.tilted (-φW)` is the unique
optimal marginal and every optimal kernel is `μ`-a.e. independent of `X`. -/
theorem wmep1_optimal_marginal_and_indep {ζ αW : ℝ} (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment 1 μ)
    {φW : (Fin d → ℝ) → ℝ} (hdual : IsWMEP1DualOptimal μ ζ αW φW) :
    ((volume : Measure (Fin d → ℝ)).tilted (-φW) ∈ WassFeasible μ 1 ζ ∧
      diffEnt ((volume : Measure (Fin d → ℝ)).tilted (-φW)) = wmepValue μ 1 ζ) ∧
    (∀ νW ∈ WassFeasible μ 1 ζ, diffEnt νW = wmepValue μ 1 ζ →
      νW = (volume : Measure (Fin d → ℝ)).tilted (-φW) ∧
      (∀ s : Set (Fin d → ℝ),
        νW s =
          ∫⁻ v in s,
            ENNReal.ofReal
              (Real.exp (-φW v) / ∫ u : Fin d → ℝ, Real.exp (-φW u)) ∂volume)) ∧
    (∀ κW ∈ WassMarginalFeasible μ 1 ζ, condDiffEnt μ κW = wmepValue μ 1 ζ →
      κW ∘ₘ μ = (volume : Measure (Fin d → ℝ)).tilted (-φW) ∧
      (∀ s : Set (Fin d → ℝ),
        (κW ∘ₘ μ) s =
          ∫⁻ v in s,
            ENNReal.ofReal
              (Real.exp (-φW v) / ∫ u : Fin d → ℝ, Real.exp (-φW u)) ∂volume) ∧
      jointMutualInfo μ κW = 0 ∧
      (∀ᵐ x ∂μ, κW x = κW ∘ₘ μ) ∧
      condDiffEnt μ κW = diffEnt (κW ∘ₘ μ)) :=
  wmep_optimal_marginal_and_indep le_rfl hζ hμ
    (isWMEPDualOptimal_of_isWMEP1DualOptimal hζ hμ hdual)

end WMEP1

section WMEP2AndSignNote

variable {d : ℕ}

/-- Printed `W₂`-MEP dual expression from `Remark (W₂-MEP)` (carrying the printed `+` sign
on `∫ x, cAlphaTransform 2 α φ x ∂μ`). -/
def wmep2PrintedDualObj (μ : Measure (Fin d → ℝ)) (ζ α : ℝ)
    (φ : (Fin d → ℝ) → ℝ) : ℝ :=
  Real.log (∫ v : Fin d → ℝ, Real.exp (-φ v)) +
    ∫ x, cAlphaTransform 2 α φ x ∂μ + α * ζ ^ 2

theorem wmep2PrintedDualObj_def (μ : Measure (Fin d → ℝ)) (ζ α : ℝ)
    (φ : (Fin d → ℝ) → ℝ) :
    wmep2PrintedDualObj μ ζ α φ =
      Real.log (∫ v : Fin d → ℝ, Real.exp (-φ v)) +
        ∫ x, cAlphaTransform 2 α φ x ∂μ + α * ζ ^ 2 := by
  rw [wmep2PrintedDualObj]

@[simp] theorem wmep2PrintedDualObj_apply (μ : Measure (Fin d → ℝ)) (ζ α : ℝ)
    (φ : (Fin d → ℝ) → ℝ) :
    wmep2PrintedDualObj μ ζ α φ =
      Real.log (∫ v : Fin d → ℝ, Real.exp (-φ v)) +
        ∫ x, cAlphaTransform 2 α φ x ∂μ + α * ζ ^ 2 := by
  rw [wmep2PrintedDualObj]

/-- **Repaired `W₂`-MEP strong duality** (`Remark (W₂-MEP)` with the repaired `- E_X[φ^c(x)]`
sign): `wmepValue μ 2 ζ` equals the infimum of `wmepDualObj μ 2 ζ α φ` over all `α ≥ 0` and
admissible quadratic dual potentials `φ`. -/
theorem wmep2_dual_strong_duality_repaired {ζ : ℝ} (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment 2 μ) :
    wmepValue μ 2 ζ =
      ⨅ (α : ℝ) (_ : 0 ≤ α) (φ : (Fin d → ℝ) → ℝ) (_ : WMEPAdmissible μ 2 α φ),
        (wmepDualObj μ 2 ζ α φ : EReal) :=
  wmep_dual_strong_duality (by norm_num) hζ hμ

/-- **Repaired `W₂`-MEP weak and strong duality** (`Remark (W₂-MEP)` with the repaired
`- E_X[φ^c(x)]` sign): weak duality holds at `(κ, α, φ)` and strong duality holds for
`wmepValue μ 2 ζ`. -/
theorem wmep2_dual_repaired {ζ α : ℝ} (hζ : 0 ≤ ζ) (hα : 0 ≤ α)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment 2 μ)
    {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)} (hκ : κ ∈ WassMarginalFeasible μ 2 ζ)
    {φ : (Fin d → ℝ) → ℝ} (hφ_meas : Measurable φ)
    (hφ_exp : Integrable (fun v ↦ Real.exp (-φ v)) volume)
    (hφ_bdd : ∀ᵐ x ∂μ, BddBelow (Set.range fun v ↦ α * lpVecNormPow 2 (x - v) - φ v))
    (hφ_c : Integrable (cAlphaTransform 2 α φ) μ) :
    condDiffEnt μ κ ≤ (wmepDualObj μ 2 ζ α φ : EReal) ∧
    wmepValue μ 2 ζ ≤ (wmepDualObj μ 2 ζ α φ : EReal) ∧
    wmepValue μ 2 ζ =
      ⨅ (α' : ℝ) (_ : 0 ≤ α') (φ' : (Fin d → ℝ) → ℝ) (_ : WMEPAdmissible μ 2 α' φ'),
        (wmepDualObj μ 2 ζ α' φ' : EReal) :=
  ⟨wmep_dual_weak_duality (by norm_num) hζ hα hμ hκ hφ_meas hφ_exp hφ_bdd hφ_c,
   wmepValue_le_wmepDualObj (by norm_num) hζ hα hμ hφ_meas hφ_exp hφ_bdd hφ_c,
   wmep2_dual_strong_duality_repaired hζ hμ⟩

/-- **Repaired `W₂`-MEP optimal marginal and conditional independence**: for any `0 ≤ ζ`,
`μ ∈ 𝒫₂(ℝᵈ)`, and dual-optimal pair `(αW, φW)` (`IsWMEPDualOptimal μ 2 ζ αW φW`) for the
repaired `- E_X[φ^c(x)]` objective, `volume.tilted (-φW)` is the unique optimal marginal and
every optimal kernel is `μ`-a.e. independent of `X`. -/
theorem wmep2_optimal_repaired {ζ αW : ℝ} (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment 2 μ)
    {φW : (Fin d → ℝ) → ℝ} (hdual : IsWMEPDualOptimal μ 2 ζ αW φW) :
    ((volume : Measure (Fin d → ℝ)).tilted (-φW) ∈ WassFeasible μ 2 ζ ∧
      diffEnt ((volume : Measure (Fin d → ℝ)).tilted (-φW)) = wmepValue μ 2 ζ) ∧
    (∀ νW ∈ WassFeasible μ 2 ζ, diffEnt νW = wmepValue μ 2 ζ →
      νW = (volume : Measure (Fin d → ℝ)).tilted (-φW) ∧
      (∀ s : Set (Fin d → ℝ),
        νW s =
          ∫⁻ v in s,
            ENNReal.ofReal
              (Real.exp (-φW v) / ∫ u : Fin d → ℝ, Real.exp (-φW u)) ∂volume)) ∧
    (∀ κW ∈ WassMarginalFeasible μ 2 ζ, condDiffEnt μ κW = wmepValue μ 2 ζ →
      κW ∘ₘ μ = (volume : Measure (Fin d → ℝ)).tilted (-φW) ∧
      (∀ s : Set (Fin d → ℝ),
        (κW ∘ₘ μ) s =
          ∫⁻ v in s,
            ENNReal.ofReal
              (Real.exp (-φW v) / ∫ u : Fin d → ℝ, Real.exp (-φW u)) ∂volume) ∧
      jointMutualInfo μ κW = 0 ∧
      (∀ᵐ x ∂μ, κW x = κW ∘ₘ μ) ∧
      condDiffEnt μ κW = diffEnt (κW ∘ₘ μ)) :=
  wmep_optimal_marginal_and_indep (by norm_num) hζ hμ hdual

/-- **Formalization note — printed sign discrepancy counterexample (`Remark (W₂-MEP)`)**:
On `Fin 1 → ℝ`, take `μ = Measure.dirac 0`, `ζ = 1`, `α = 1`, and `φ K v = (v 0) ^ 2 + K`.
Then `μ ∈ 𝒫₂`, `(1, φ K)` is dual-admissible, `N(0, 1)` gives a primal-feasible product
kernel with entropy `(1 / 2) * Real.log (2 * Real.pi * Real.exp 1) ≤ wmepValue μ 2 1`, the
printed `+ E_X[φ^c]` expression evaluates to `-2 * K + (1 / 2) * Real.log Real.pi + 1`
(tending to `-∞` as `K → ∞`), and at `K = 2` it is strictly less than the Gaussian primal
value `(1 / 2) * Real.log (2 * π * e)` (refuting weak duality of the printed sign). Meanwhile
the repaired dual `wmepDualObj μ 2 1 1 (φ K)` equals `(1 / 2) * Real.log Real.pi + 1` and
satisfies weak duality. -/
theorem erratum_w2_mep_sign_counterexample :
    let μ : Measure (Fin 1 → ℝ) := Measure.dirac 0
    let φ : ℝ → (Fin 1 → ℝ) → ℝ := fun K v ↦ (v 0) ^ 2 + K
    let νG : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1
    let κG : Kernel (Fin 1 → ℝ) (Fin 1 → ℝ) := Kernel.const (Fin 1 → ℝ) νG
    HasLpMoment 2 μ ∧
    κG ∈ WassMarginalFeasible μ 2 1 ∧
    condDiffEnt μ κG = (((1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) : ℝ) : EReal) ∧
    (∀ K : ℝ,
      Measurable (φ K) ∧
      Integrable (fun v ↦ Real.exp (-φ K v)) volume ∧
      (∀ᵐ x ∂μ, BddBelow (Set.range fun v ↦ 1 * lpVecNormPow 2 (x - v) - φ K v)) ∧
      Integrable (cAlphaTransform 2 1 (φ K)) μ ∧
      wmep2PrintedDualObj μ 1 1 (φ K) = -2 * K + (1 / 2 : ℝ) * Real.log Real.pi + 1 ∧
      wmepDualObj μ 2 1 1 (φ K) = (1 / 2 : ℝ) * Real.log Real.pi + 1) ∧
    (wmep2PrintedDualObj μ 1 1 (φ 2) : EReal) < condDiffEnt μ κG ∧
    (wmep2PrintedDualObj μ 1 1 (φ 2) : EReal) < wmepValue μ 2 1 ∧
    Tendsto (fun K : ℝ ↦ wmep2PrintedDualObj μ 1 1 (φ K)) atTop atBot := by
  dsimp only
  set μ : Measure (Fin 1 → ℝ) := Measure.dirac 0
  set φ : ℝ → (Fin 1 → ℝ) → ℝ := fun K v ↦ (v 0) ^ 2 + K
  set νG : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1
  set κG : Kernel (Fin 1 → ℝ) (Fin 1 → ℝ) := Kernel.const (Fin 1 → ℝ) νG
  have h0_ae : ∀ᵐ x ∂μ, x = 0 := by
    rw [ae_iff]
    simp [μ]
  have hμ_mom : HasLpMoment 2 μ := by
    refine hasLpMoment_iff.mpr ⟨inferInstance, ?_⟩
    refine ⟨(measurable_lpVecNormPow 2).stronglyMeasurable.aestronglyMeasurable, ?_⟩
    change ∫⁻ x, ‖lpVecNormPow 2 x‖ₑ ∂(Measure.dirac 0) < ⊤
    rw [MeasureTheory.lintegral_dirac' 0 (measurable_lpVecNormPow 2).eNorm]
    exact eNorm_lt_top
  have hmp : MeasurePreserving (fun v : Fin 1 → ℝ ↦ v 0) νG (gaussianReal 0 1) :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0
  have hνG_mom : HasLpMoment 2 νG := by
    refine hasLpMoment_iff.mpr ⟨inferInstance, ?_⟩
    have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    have hsq_g : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) := by
      simpa using hmem.integrable_sq
    have hsq_ν : Integrable (fun v : Fin 1 → ℝ ↦ (v 0) ^ 2) νG :=
      (hmp.integrable_comp_of_integrable hsq_g).congr (ae_of_all νG fun _ ↦ rfl)
    simpa [sq_abs] using hsq_ν
  have hcomp_eq : κG ∘ₘ μ = νG := by simp [κG]
  have havg_G : avgTransportCost 2 μ κG = 1 := by
    rw [avgTransportCost_def]
    have hprod : μ ⊗ₘ κG = μ.prod νG := Measure.compProd_const
    rw [hprod, integral_prod _ ?_]
    · simp only [μ]
      have hdir :
          ∫ x : Fin 1 → ℝ,
            (∫ y : Fin 1 → ℝ, lpVecNormPow 2 (x - y) ∂νG) ∂Measure.dirac 0 =
            ∫ y : Fin 1 → ℝ, lpVecNormPow 2 (0 - y) ∂νG := by
        refine integral_dirac' _ 0 ?_
        have hmeas_int : Measurable (fun x : Fin 1 → ℝ ↦
            ∫ y : Fin 1 → ℝ, lpVecNormPow 2 (x - y) ∂νG) := by
          refine StronglyMeasurable.measurable ?_
          exact ((continuous_lpVecNormPow 2 (by norm_num)).comp
            (continuous_fst.sub continuous_snd)).stronglyMeasurable.integral_prod_right'
        exact hmeas_int.stronglyMeasurable
      rw [hdir]
      have hsub0 : (fun y : Fin 1 → ℝ ↦ lpVecNormPow 2 (0 - y)) = fun y ↦ (y 0) ^ 2 := by
        funext y
        simp [sq_abs]
      rw [hsub0]
      have hint_eval :
          ∫ y : Fin 1 → ℝ, (y 0) ^ 2 ∂νG = ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          (continuous_pow 2).measurable.aestronglyMeasurable]
      rw [hint_eval]
      have hvar : Var[id; gaussianReal 0 1] = (1 : ℝ≥0) := variance_id_gaussianReal
      have hmean : ∫ t : ℝ, t ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
      have hveq : ∫ t : ℝ, (t - 0) ^ 2 ∂gaussianReal 0 1 = Var[id; gaussianReal 0 1] := by
        conv_lhs => arg 2; ext t; rw [← hmean]
        exact (variance_eq_integral (memLp_id_gaussianReal 2).aemeasurable).symm
      simpa [hvar] using hveq
    · exact integrable_lpVecNormPow_sub_of_coupling (by norm_num)
        ⟨Measure.fst_prod, Measure.snd_prod⟩ hμ_mom hνG_mom
  have hκG_feas : κG ∈ WassMarginalFeasible μ 2 1 := by
    refine mem_wassMarginalFeasible_iff.mpr
        ⟨hasKernelLpMoment_iff.mpr ⟨inferInstance, ?_⟩, ?_⟩
    · simpa [hcomp_eq] using hνG_mom
    · refine wpDist_le_of_avgTransportCost_le (by norm_num) zero_le_one ?_ ?_
      · exact integrable_lpVecNormPow_sub_of_hasKernelLpMoment (by norm_num) hμ_mom
          (hasKernelLpMoment_iff.mpr ⟨inferInstance, by simpa [hcomp_eq] using hνG_mom⟩)
      · rw [havg_G]; norm_num
  have hκG_ent : condDiffEnt μ κG =
      (((1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) : ℝ) : EReal) := by
    rw [show κG = Kernel.const (Fin 1 → ℝ) νG from rfl, condDiffEnt_const, diffEnt_def,
      MeasureTheory.volume_pi]
    have hpi := InformationTheory.relDiffEntropy_pi_gaussianReal
      (fun _ : Fin 1 ↦ (0 : ℝ)) (v := fun _ : Fin 1 ↦ (1 : ℝ≥0)) (fun _ ↦ one_ne_zero)
    simpa [one_div] using hpi
  have hdual_all : ∀ K : ℝ,
      Measurable (φ K) ∧
      Integrable (fun v ↦ Real.exp (-φ K v)) volume ∧
      (∀ᵐ x ∂μ, BddBelow (Set.range fun v ↦ 1 * lpVecNormPow 2 (x - v) - φ K v)) ∧
      Integrable (cAlphaTransform 2 1 (φ K)) μ ∧
      wmep2PrintedDualObj μ 1 1 (φ K) = -2 * K + (1 / 2 : ℝ) * Real.log Real.pi + 1 ∧
      wmepDualObj μ 2 1 1 (φ K) = (1 / 2 : ℝ) * Real.log Real.pi + 1 := by
    intro K
    have hφ_meas : Measurable (φ K) :=
      ((measurable_pi_apply (X := fun _ : Fin 1 ↦ ℝ) 0).pow_const 2).add measurable_const
    have hbase_int : Integrable (fun v : Fin 1 → ℝ ↦ Real.exp (-((v 0) ^ 2))) volume := by
      have hrew : (fun v : Fin 1 → ℝ ↦ Real.exp (-((v 0) ^ 2))) =
          fun v ↦ ∏ i : Fin 1, Real.exp (-(v i) ^ 2) := by
        funext v; simp
      rw [hrew]
      have h1 : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume := by
        simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos
      exact Integrable.fintype_prod (ι := Fin 1) fun _ ↦ h1
    have hexp_eq : (fun v : Fin 1 → ℝ ↦ Real.exp (-φ K v)) =
        fun v ↦ Real.exp (-K) * Real.exp (-((v 0) ^ 2)) := by
      funext v
      dsimp only [φ]
      rw [← Real.exp_add]
      congr 1
      ring
    have hφ_exp : Integrable (fun v : Fin 1 → ℝ ↦ Real.exp (-φ K v)) volume := by
      rw [hexp_eq]
      exact hbase_int.const_mul _
    have hbase_val : ∫ v : Fin 1 → ℝ, Real.exp (-((v 0) ^ 2)) = Real.sqrt Real.pi := by
      have hrew : (fun v : Fin 1 → ℝ ↦ Real.exp (-((v 0) ^ 2))) =
          fun v ↦ ∏ i : Fin 1, Real.exp (-(v i) ^ 2) := by
        funext v; simp
      rw [hrew, integral_fintype_prod_volume_eq_pow (fun t : ℝ ↦ Real.exp (-t ^ 2))]
      have h1 : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi := by
        simpa using integral_gaussian (1 : ℝ)
      rw [h1, Fintype.card_fin, pow_one]
    have hexp_val :
        ∫ v : Fin 1 → ℝ, Real.exp (-φ K v) = Real.exp (-K) * Real.sqrt Real.pi := by
      rw [hexp_eq, integral_const_mul, hbase_val]
    have hlog_val : Real.log (∫ v : Fin 1 → ℝ, Real.exp (-φ K v)) =
        -K + (1 / 2 : ℝ) * Real.log Real.pi := by
      rw [hexp_val, Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_pos.mpr Real.pi_pos).ne',
        Real.log_exp, Real.log_sqrt Real.pi_pos.le]
      ring
    have hconst0 :
        (fun v : Fin 1 → ℝ ↦ 1 * lpVecNormPow 2 (0 - v) - φ K v) = fun _ ↦ -K := by
      funext v
      dsimp only [φ]
      simp [sq_abs]
    have hc_at_zero : cAlphaTransform 2 1 (φ K) 0 = -K := by
      rw [cAlphaTransform_def, hconst0, ciInf_const]
    have hbdd :
        ∀ᵐ x ∂μ, BddBelow (Set.range fun v ↦ 1 * lpVecNormPow 2 (x - v) - φ K v) :=
      h0_ae.mono fun x hx ↦ by
        rw [hx, hconst0]
        exact ⟨-K, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
    have hae_c : cAlphaTransform 2 1 (φ K) =ᵐ[μ] fun _ ↦ -K :=
      h0_ae.mono fun x hx ↦ by rw [hx, hc_at_zero]
    have hc_int : Integrable (cAlphaTransform 2 1 (φ K)) μ :=
      (integrable_const (-K : ℝ)).congr hae_c.symm
    have hc_val : ∫ x, cAlphaTransform 2 1 (φ K) x ∂μ = -K := by
      rw [integral_congr_ae hae_c]
      simp
    have hpr :
        wmep2PrintedDualObj μ 1 1 (φ K) = -2 * K + (1 / 2 : ℝ) * Real.log Real.pi + 1 := by
      rw [wmep2PrintedDualObj_def, hlog_val, hc_val]
      ring
    have hrep : wmepDualObj μ 2 1 1 (φ K) = (1 / 2 : ℝ) * Real.log Real.pi + 1 := by
      rw [wmepDualObj_def, hlog_val, hc_val]
      ring
    exact ⟨hφ_meas, hφ_exp, hbdd, hc_int, hpr, hrep⟩
  have hlt_primal : (wmep2PrintedDualObj μ 1 1 (φ 2) : EReal) < condDiffEnt μ κG := by
    rw [(hdual_all 2).2.2.2.2.1, hκG_ent, EReal.coe_lt_coe_iff]
    have hlog_lt : Real.log Real.pi < Real.log (2 * Real.pi * Real.exp 1) := by
      refine Real.log_lt_log Real.pi_pos ?_
      have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      nlinarith [Real.pi_pos]
    linarith
  have hle_val : condDiffEnt μ κG ≤ wmepValue μ 2 1 := by
    rw [wmepValue_def]
    exact le_trans
      (le_iSup (fun _ : κG ∈ WassMarginalFeasible μ 2 1 ↦ condDiffEnt μ κG) hκG_feas)
      (le_iSup (fun κ ↦ ⨆ _ : κ ∈ WassMarginalFeasible μ 2 1, condDiffEnt μ κ) κG)
  have htend : Tendsto (fun K : ℝ ↦ wmep2PrintedDualObj μ 1 1 (φ K)) atTop atBot := by
    have hfun : (fun K : ℝ ↦ wmep2PrintedDualObj μ 1 1 (φ K)) =
        fun K ↦ (-2 : ℝ) * K + ((1 / 2 : ℝ) * Real.log Real.pi + 1) := by
      funext K
      rw [(hdual_all K).2.2.2.2.1]
      ring
    rw [hfun]
    exact (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)).atBot_add
      tendsto_const_nhds
  exact ⟨hμ_mom, hκG_feas, hκG_ent, hdual_all, hlt_primal,
    lt_of_lt_of_le hlt_primal hle_val, htend⟩

end WMEP2AndSignNote

section NonVacuityWitnesses

private theorem hasLpMoment_dirac_zero (p : ℝ) :
    HasLpMoment p (Measure.dirac (0 : Fin 1 → ℝ)) := by
  refine hasLpMoment_iff.mpr ⟨inferInstance, ?_⟩
  refine ⟨(measurable_lpVecNormPow p).stronglyMeasurable.aestronglyMeasurable, ?_⟩
  change ∫⁻ x, ‖lpVecNormPow p x‖ₑ ∂(Measure.dirac 0) < ⊤
  rw [MeasureTheory.lintegral_dirac' 0 (measurable_lpVecNormPow p).eNorm]
  exact eNorm_lt_top

/-- Non-vacuity witness for `wmep_optimal_marginal_and_indep` and `wmep2_optimal_repaired`:
on `Fin 1 → ℝ`, `μ = Measure.dirac 0`, `p = 2`, `ζ = 1`, `αW = 1 / 2`, and
`φW v = (v 0) ^ 2 / 2` satisfy `HasLpMoment 2 μ` and `IsWMEPDualOptimal μ 2 1 (1 / 2) φW`. -/
theorem wmep_optimal_marginal_and_indep_witness :
    let μ : Measure (Fin 1 → ℝ) := Measure.dirac 0
    let φW : (Fin 1 → ℝ) → ℝ := fun v ↦ (v 0) ^ 2 / 2
    HasLpMoment 2 μ ∧ IsWMEPDualOptimal μ 2 1 (1 / 2) φW := by
  dsimp only
  set μ : Measure (Fin 1 → ℝ) := Measure.dirac 0
  set φW : (Fin 1 → ℝ) → ℝ := fun v ↦ (v 0) ^ 2 / 2
  have hμ_mom : HasLpMoment 2 μ := hasLpMoment_dirac_zero 2
  have h0_ae : ∀ᵐ x ∂μ, x = 0 := by
    rw [ae_iff]
    simp [μ]
  have hφ_meas : Measurable φW :=
    ((measurable_pi_apply (X := fun _ : Fin 1 ↦ ℝ) 0).pow_const 2).div_const 2
  have hφ_exp : Integrable (fun v : Fin 1 → ℝ ↦ Real.exp (-φW v)) volume := by
    have hrew : (fun v : Fin 1 → ℝ ↦ Real.exp (-φW v)) =
        fun v ↦ ∏ i : Fin 1, Real.exp (-(1 / 2 : ℝ) * (v i) ^ 2) := by
      funext v
      simp [φW]
      ring_nf
    rw [hrew]
    exact Integrable.fintype_prod (ι := Fin 1) fun _ ↦
      integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
  have hexp_val : ∫ v : Fin 1 → ℝ, Real.exp (-φW v) = Real.sqrt (2 * Real.pi) := by
    have hrew : (fun v : Fin 1 → ℝ ↦ Real.exp (-φW v)) =
        fun v ↦ ∏ i : Fin 1, Real.exp (-(1 / 2 : ℝ) * (v i) ^ 2) := by
      funext v
      simp [φW]
      ring_nf
    rw [hrew, integral_fintype_prod_volume_eq_pow (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2))]
    have h1 : ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) = Real.sqrt (2 * Real.pi) := by
      have hg := integral_gaussian (1 / 2 : ℝ)
      simpa [div_eq_mul_inv, mul_comm] using hg
    rw [h1, Fintype.card_fin, pow_one]
  have hconst0 :
      (fun v : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * lpVecNormPow 2 (0 - v) - φW v) = fun _ ↦ 0 := by
    funext v
    dsimp only [φW]
    simp [sq_abs]
    ring
  have hc_at_zero : cAlphaTransform 2 (1 / 2) φW 0 = 0 := by
    rw [cAlphaTransform_def, hconst0, ciInf_const]
  have hbdd :
      ∀ᵐ x ∂μ, BddBelow (Set.range fun v ↦ (1 / 2 : ℝ) * lpVecNormPow 2 (x - v) - φW v) :=
    h0_ae.mono fun x hx ↦ by
      rw [hx, hconst0]
      exact ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  have hae_c : cAlphaTransform 2 (1 / 2) φW =ᵐ[μ] fun _ ↦ 0 :=
    h0_ae.mono fun x hx ↦ by rw [hx, hc_at_zero]
  have hc_int : Integrable (cAlphaTransform 2 (1 / 2) φW) μ :=
    (integrable_const (0 : ℝ)).congr hae_c.symm
  have hc_val : ∫ x, cAlphaTransform 2 (1 / 2) φW x ∂μ = 0 := by
    rw [integral_congr_ae hae_c]
    simp
  have hdual_val : wmepDualObj μ 2 1 (1 / 2) φW = Real.log (Real.sqrt (2 * Real.pi)) + 1 / 2 := by
    rw [wmepDualObj_def, hexp_val, hc_val]
    norm_num
  have hval_le : (wmepDualObj μ 2 1 (1 / 2) φW : EReal) ≤ wmepValue μ 2 1 := by
    have hamap := (amep_l2_optimal (d := 1) zero_lt_one hμ_mom).1
    have hle := amapValue_le_wmepValue (by norm_num) zero_le_one hμ_mom
    rw [hamap] at hle
    refine le_trans (le_of_eq ?_) hle
    rw [hdual_val]
    congr 1
    norm_num
    ring
  refine ⟨hμ_mom, isWMEPDualOptimal_iff.mpr ⟨by norm_num,
    wmepAdmissible_iff.mpr ⟨hφ_meas, hφ_exp, hbdd, hc_int⟩, fun α φ hα hφ ↦ ?_⟩⟩
  obtain ⟨hm, he, hb, hci⟩ := wmepAdmissible_iff.mp hφ
  exact EReal.coe_le_coe_iff.mp
    (hval_le.trans (wmepValue_le_wmepDualObj (by norm_num) zero_le_one hα hμ_mom hm he hb hci))

/-- Non-vacuity witness for `wmep1_optimal_marginal_and_indep`: on `Fin 1 → ℝ`,
`μ = Measure.dirac 0`, `ζ = 1`, `αW = 1`, and `φW v = |v 0|` satisfy `HasLpMoment 1 μ` and
`IsWMEP1DualOptimal μ 1 1 φW`. -/
theorem wmep1_optimal_marginal_and_indep_witness :
    let μ : Measure (Fin 1 → ℝ) := Measure.dirac 0
    let φW : (Fin 1 → ℝ) → ℝ := fun v ↦ |v 0|
    HasLpMoment 1 μ ∧ IsWMEP1DualOptimal μ 1 1 φW := by
  dsimp only
  set μ : Measure (Fin 1 → ℝ) := Measure.dirac 0
  set φW : (Fin 1 → ℝ) → ℝ := fun v ↦ |v 0|
  have hμ_mom : HasLpMoment 1 μ := hasLpMoment_dirac_zero 1
  have h0_ae : ∀ᵐ x ∂μ, x = 0 := by
    rw [ae_iff]
    simp [μ]
  have hφ_meas : Measurable φW :=
    continuous_abs.measurable.comp (measurable_pi_apply (X := fun _ : Fin 1 ↦ ℝ) 0)
  have hφ_lip : IsL1Lipschitz 1 φW := isL1Lipschitz_iff.mpr fun x v ↦ by
    dsimp only [φW]
    rw [one_mul, lpVecDist_def, lpVecNorm_def, div_one, Real.rpow_one, lpVecNormPow_eq_sum_abs,
      Fin.sum_univ_one, Pi.sub_apply]
    exact abs_abs_sub_abs_le_abs_sub (v 0) (x 0)
  have hφ_eq_norm : (fun v : Fin 1 → ℝ ↦ Real.exp (-φW v)) =
      fun v ↦ Real.exp (-lpVecNormPow 1 v) := by
    funext v
    simp [φW]
  have hφ_exp : Integrable (fun v : Fin 1 → ℝ ↦ Real.exp (-φW v)) volume := by
    rw [hφ_eq_norm]
    exact integrable_exp_neg_lpVecNormPow
  have hexp_val : ∫ v : Fin 1 → ℝ, Real.exp (-φW v) = 2 := by
    rw [hφ_eq_norm, integral_exp_neg_lpVecNormPow]
    norm_num
  have hae_φ : φW =ᵐ[μ] fun _ ↦ 0 := h0_ae.mono fun x hx ↦ by simp [φW, hx]
  have hφ_int : Integrable φW μ := (integrable_const (0 : ℝ)).congr hae_φ.symm
  have hφ_val : ∫ x, φW x ∂μ = 0 := by
    rw [integral_congr_ae hae_φ]
    simp
  have hdual_val : wmep1DualObj μ 1 1 φW = Real.log 2 + 1 := by
    rw [wmep1DualObj_def, hexp_val, hφ_val]
    ring
  have hval_le : (wmep1DualObj μ 1 1 φW : EReal) ≤ wmepValue μ 1 1 := by
    have hamap := (amep_l1_optimal (d := 1) zero_lt_one hμ_mom).1
    have hle := amapValue_le_wmepValue le_rfl zero_le_one hμ_mom
    rw [hamap] at hle
    refine le_trans (le_of_eq ?_) hle
    rw [hdual_val]
    congr 1
    norm_num
    ring
  refine ⟨hμ_mom, isWMEP1DualOptimal_iff.mpr ⟨zero_le_one,
    wmep1Admissible_iff.mpr ⟨hφ_meas, hφ_lip, hφ_exp, hφ_int⟩, fun α φ hα hφ ↦ ?_⟩⟩
  obtain ⟨hm, hlip, he, hi⟩ := wmep1Admissible_iff.mp hφ
  exact EReal.coe_le_coe_iff.mp
    (hval_le.trans (wmep1_dual_lipschitz zero_le_one hα hμ_mom hm hlip he hi).2.2)

end NonVacuityWitnesses

end Papers.arxiv_2611_12752
