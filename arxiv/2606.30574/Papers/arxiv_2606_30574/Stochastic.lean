module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sivaraman Balakrishnan, "The Fundamental
   Limits of Valid Transport Map Estimation", arXiv:2606.30574 (v1),
   https://arxiv.org/abs/2606.30574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30574.Defs
public import Mathlib.Topology.MetricSpace.Polish

import PaperLib.MeasureTheory.OptimalTransport.MeasurablePlanSelection
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.Probability.Kernel.ProbabilityMeasure

/-!
# Stochastic Transport Maps and Minimax Risk Equivalence

Formalization of Appendix B (`app:stochastic`) of Balakrishnan (arXiv:2606.30574v1):
- Lemma 8 (`lem:stochastic-main`): for any Markov kernel `K_hat` and any probability measures
  `μ, ν`, `lvalidsp p μ ν K_hat = W_p^p(K_hat ∘ₘ μ, ν)` for `1 ≤ p < ∞`, together with the
  `p = 2` specialization (`wassersteinEDist_sq_le_lvalids`, `lvalids_eq_wassersteinEDist_sq`).
- Lemma 9 (`lem:kernel-risk-equals-w2-risk`): the stochastic valid-map minimax risk equals the
  squared 2-Wasserstein distribution-estimation minimax risk
  (`wtwominimaxrisk_le_validsminimaxrisk`, `validsminimaxrisk_eq_wtwominimaxrisk`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_30574

section StochasticProjectionRisk

variable {E : Type*} [NormedAddCommGroup E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **Lemma 8 (`lem:stochastic-main`, inequality)**: for `1 ≤ p < ∞`, measures `μ, ν`, and any
Markov kernel `K_hat : Kernel E E`, `W_p^p(K_hat ∘ₘ μ, ν) ≤ L^S_{valid, p}(K_hat)`. -/
theorem wassersteinEDist_rpow_le_lvalidsp {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (μ ν : Measure E) (K_hat : Kernel E E) [IsMarkovKernel K_hat] :
    wassersteinEDist p (K_hat ∘ₘ μ) ν ^ p.toReal ≤ lvalidsp p μ ν K_hat := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  refine le_lvalidsp fun K hK ↦ ?_
  obtain ⟨hK_markov, hK_eq⟩ := isValidStochasticMap_iff.mp hK
  let c : E × E → ℝ≥0∞ := fun z ↦ edist z.1 z.2 ^ p.toReal
  have hc : LowerSemicontinuous c :=
    (ENNReal.continuous_rpow_const.comp continuous_edist).lowerSemicontinuous
  let Γ : Kernel E (E × E) := optimalCouplingKernel hc K_hat K
  let γ : Measure (E × E) := Γ ∘ₘ μ
  have hγ : IsCoupling γ (K_hat ∘ₘ μ) ν := by
    refine ⟨?_, ?_⟩
    · ext s hs
      rw [Measure.fst_apply hs, Measure.bind_apply (measurable_fst hs) Γ.aemeasurable,
        Measure.bind_apply hs K_hat.aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      have hx := (optimalCouplingKernel_isOptimalCoupling hc K_hat K x).toIsCoupling
      rw [← Measure.fst_apply hs, hx.fst_eq]
    · rw [← hK_eq]
      ext s hs
      rw [Measure.snd_apply hs, Measure.bind_apply (measurable_snd hs) Γ.aemeasurable,
        Measure.bind_apply hs K.aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      have hx := (optimalCouplingKernel_isOptimalCoupling hc K_hat K x).toIsCoupling
      rw [← Measure.snd_apply hs, hx.snd_eq]
  have hle := wassersteinEDist_rpow_le_lintegral measurable_edist hp0 hp_top hγ
  have hc_meas : Measurable c := measurable_edist.pow_const p.toReal
  have hbind : ∫⁻ z : E × E, c z ∂γ = ∫⁻ x, ∫⁻ z, c z ∂(Γ x) ∂μ :=
    Measure.lintegral_bind Γ.aemeasurable hc_meas.aemeasurable
  refine hle.trans_eq (hbind.trans (lintegral_congr fun x ↦ ?_))
  have hx := optimalCouplingKernel_isOptimalCoupling hc K_hat K x
  exact hx.lintegral_edist_rpow_eq measurable_edist hp0 hp_top

/-- **Lemma 8 (`lem:stochastic-main`, equality)**: for `1 ≤ p < ∞`, probability measures `μ, ν`,
and any Markov kernel `K_hat : Kernel E E`,
`L^S_{valid, p}(K_hat) = W_p^p(K_hat ∘ₘ μ, ν)`. -/
theorem lvalidsp_eq_wassersteinEDist_rpow {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (K_hat : Kernel E E) [IsMarkovKernel K_hat] :
    lvalidsp p μ ν K_hat = wassersteinEDist p (K_hat ∘ₘ μ) ν ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  refine le_antisymm ?_ (wassersteinEDist_rpow_le_lvalidsp hp hp_top μ ν K_hat)
  obtain ⟨Λ, hΛ⟩ := exists_isOptimalCoupling_edist_rpow (K_hat ∘ₘ μ) ν p.toReal
  have : IsFiniteMeasure Λ := hΛ.toIsCoupling.isFiniteMeasure
  let Q : Kernel E E := Λ.condKernel
  let K_star : Kernel E E := Q ∘ₖ K_hat
  have hK_star : IsValidStochasticMap μ ν K_star := by
    refine isValidStochasticMap_iff.mpr ⟨inferInstance, ?_⟩
    rw [show K_star ∘ₘ μ = Q ∘ₘ (K_hat ∘ₘ μ) from Measure.comp_assoc.symm]
    exact hΛ.toIsCoupling.condKernel_comp
  refine (lvalidsp_le_lintegral hK_star).trans ?_
  have hc_meas : Measurable (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) :=
    measurable_edist.pow_const p.toReal
  have hpoint : ∀ x : E,
      wassersteinEDist p (K_hat x) (K_star x) ^ p.toReal ≤
        ∫⁻ y_hat, ∫⁻ y, edist y_hat y ^ p.toReal ∂(Q y_hat) ∂(K_hat x) := by
    intro x
    have hcoup : IsCoupling ((K_hat x) ⊗ₘ Q) (K_hat x) (K_star x) := by
      rw [show K_star x = Q ∘ₘ K_hat x from Kernel.comp_apply Q K_hat x]
      exact isCoupling_compProd (K_hat x) Q
    have hle := wassersteinEDist_rpow_le_lintegral measurable_edist hp0 hp_top hcoup
    exact hle.trans_eq (Measure.lintegral_compProd hc_meas)
  have hf_meas : Measurable fun y_hat : E ↦ ∫⁻ y, edist y_hat y ^ p.toReal ∂(Q y_hat) :=
    hc_meas.lintegral_kernel_prod_right
  calc ∫⁻ x, wassersteinEDist p (K_hat x) (K_star x) ^ p.toReal ∂μ
      ≤ ∫⁻ x, (∫⁻ y_hat, ∫⁻ y, edist y_hat y ^ p.toReal ∂(Q y_hat) ∂(K_hat x)) ∂μ :=
        lintegral_mono hpoint
    _ = ∫⁻ y_hat, (∫⁻ y, edist y_hat y ^ p.toReal ∂(Q y_hat)) ∂(K_hat ∘ₘ μ) :=
        (Measure.lintegral_bind K_hat.aemeasurable hf_meas.aemeasurable).symm
    _ = ∫⁻ z : E × E, edist z.1 z.2 ^ p.toReal ∂((K_hat ∘ₘ μ) ⊗ₘ Q) :=
        (Measure.lintegral_compProd hc_meas).symm
    _ = ∫⁻ z : E × E, edist z.1 z.2 ^ p.toReal ∂Λ := by
        rw [hΛ.toIsCoupling.compProd_condKernel]
    _ = wassersteinEDist p (K_hat ∘ₘ μ) ν ^ p.toReal :=
        hΛ.lintegral_edist_rpow_eq measurable_edist hp0 hp_top

/-- **Lemma 8 (`lem:stochastic-main`, `p = 2` inequality)**: for measures `μ, ν` and any Markov
kernel `K_hat : Kernel E E`, `W_2^2(K_hat ∘ₘ μ, ν) ≤ lvalids μ ν K_hat`. -/
theorem wassersteinEDist_sq_le_lvalids (μ ν : Measure E)
    (K_hat : Kernel E E) [IsMarkovKernel K_hat] :
    wassersteinEDist 2 (K_hat ∘ₘ μ) ν ^ (2 : ℝ) ≤ lvalids μ ν K_hat := by
  simpa [lvalids_def] using
    wassersteinEDist_rpow_le_lvalidsp (p := 2) one_le_two (by norm_num) μ ν K_hat

/-- **Lemma 8 (`lem:stochastic-main`, `p = 2` equality)**: for probability measures `μ, ν` and any
Markov kernel `K_hat : Kernel E E`, `lvalids μ ν K_hat = W_2^2(K_hat ∘ₘ μ, ν)`. -/
theorem lvalids_eq_wassersteinEDist_sq (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (K_hat : Kernel E E) [IsMarkovKernel K_hat] :
    lvalids μ ν K_hat = wassersteinEDist 2 (K_hat ∘ₘ μ) ν ^ (2 : ℝ) := by
  simpa [lvalids_def] using
    lvalidsp_eq_wassersteinEDist_rpow (p := 2) one_le_two (by norm_num) μ ν K_hat

end StochasticProjectionRisk

section StochasticMinimaxEquivalence

variable {E : Type*} [NormedAddCommGroup E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **Lemma 9 (`lem:kernel-risk-equals-w2-risk`, lower bound)**: for any sample size `n`,
source probability measure `μ`, and target class `𝔑`,
`wtwominimaxrisk n 𝔑 ≤ validsminimaxrisk n μ 𝔑`. -/
theorem wtwominimaxrisk_le_validsminimaxrisk (n : ℕ) (μ : Measure E) [IsProbabilityMeasure μ]
    (𝔑 : Set (Measure E)) :
    wtwominimaxrisk n 𝔑 ≤ validsminimaxrisk n μ 𝔑 := by
  refine le_validsminimaxrisk fun K_hat hK_hat ↦ ?_
  let K_ind : Kernel (Fin n → E) E :=
    K_hat ∘ₖ (Kernel.id ×ₖ Kernel.const (Fin n → E) μ)
  let ν_hat : (Fin n → E) → ProbabilityMeasure E := K_ind.probabilityMeasure
  have hν_meas : Measurable ν_hat := Kernel.measurable_probabilityMeasure K_ind
  have hν_eq : ∀ y : Fin n → E, (ν_hat y : Measure E) = sliceKernel K_hat y ∘ₘ μ := by
    intro y
    rw [Kernel.probabilityMeasure_toMeasure]
    ext s hs
    simp only [K_ind, Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
    have hmeas_int : Measurable fun y' : Fin n → E ↦ ∫⁻ x, K_hat (y', x) s ∂μ :=
      (K_hat.measurable_coe hs).lintegral_prod_right'
    rw [Measure.bind_apply hs K_hat.aemeasurable,
      Measure.bind_apply hs (sliceKernel K_hat y).aemeasurable,
      MeasureTheory.lintegral_prod _ (K_hat.measurable_coe hs).aemeasurable,
      lintegral_dirac' _ hmeas_int]
    simp
  refine (wtwominimaxrisk_le n 𝔑 hν_meas).trans (iSup₂_mono fun ν _ ↦ lintegral_mono fun y ↦ ?_)
  rw [hν_eq y]
  exact wassersteinEDist_sq_le_lvalids μ ν (sliceKernel K_hat y)

/-- **Lemma 9 (`lem:kernel-risk-equals-w2-risk`, equality)**: for any sample size `n`, source
probability measure `μ`, and class `𝔑` of target probability measures,
`validsminimaxrisk n μ 𝔑 = wtwominimaxrisk n 𝔑`. -/
theorem validsminimaxrisk_eq_wtwominimaxrisk (n : ℕ) (μ : Measure E) [IsProbabilityMeasure μ]
    (𝔑 : Set (Measure E)) (h𝔑 : ∀ ν ∈ 𝔑, IsProbabilityMeasure ν) :
    validsminimaxrisk n μ 𝔑 = wtwominimaxrisk n 𝔑 := by
  refine le_antisymm ?_ (wtwominimaxrisk_le_validsminimaxrisk n μ 𝔑)
  refine le_wtwominimaxrisk fun ν_tilde hν_tilde ↦ ?_
  let K_hat : Kernel ((Fin n → E) × E) E :=
    (TauCeti.Probability.samplingKernel E).comap (ν_tilde ∘ Prod.fst)
      (hν_tilde.comp measurable_fst)
  refine (validsminimaxrisk_le n μ 𝔑 K_hat).trans (iSup₂_mono fun ν hν ↦ ?_)
  have : IsProbabilityMeasure ν := h𝔑 ν hν
  refine lintegral_mono fun y ↦ ?_
  have hK_valid : IsValidStochasticMap μ ν (Kernel.const E ν) :=
    isValidStochasticMap_iff.mpr ⟨inferInstance, by simp⟩
  rw [lvalids_def]
  refine (lvalidsp_le_lintegral hK_valid).trans_eq ?_
  have hslice : ∀ x : E, sliceKernel K_hat y x = (ν_tilde y : Measure E) := by
    intro x
    simp [K_hat, Kernel.comap_apply, TauCeti.Probability.samplingKernel_apply]
  simp_rw [hslice, Kernel.const_apply]
  simp

end StochasticMinimaxEquivalence

end Papers.arxiv_2606_30574

end
