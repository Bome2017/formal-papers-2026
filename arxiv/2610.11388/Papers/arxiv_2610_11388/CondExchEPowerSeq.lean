module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angel Reyero-Lobo, Michele Meziu, Sebastian Uriel Arias, and Peter Grünwald, "Sequential
Conditional Independence Testing with Machine Learning Models", arXiv:2610.11388 (v1),
https://arxiv.org/abs/2610.11388v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_11388/README.md. -/

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2610_11388.AsymptoticGRO

import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Conditional-Exchangeability E-Power Monotonicity and Convergence

This module formalizes Proposition `\ref{prop:cond_exch_e_power_seq}` from Appendix B.4 of
Reyero-Lobo, Meziu, Arias, and Grünwald, *Sequential Conditional Independence Testing with Machine
Learning Models* (`arXiv:2610.11388v1`), using standard Lean axioms.

## Main declarations

- `dropLastCondExch`, `map_dropLastCondExch_mem_condExchNull`,
  `isEVariableFor_comp_dropLast_condExchNull`, `ePower_condExchGRO_mono`: monotonicity of the
  conditional-exchangeability GRO e-power in the dummy sample size `B`.
- `isGROFor_condExchGROEVal_prod`, `isEVariable_resamplePFXCI`, `ePower_condExchGRO_le_pfxCI`,
  `integrable_log_pfxCI_of_integrable_klDiv`, `realEPower_pfxCI_eq_integral_klDiv`: upper bound by
  the push-forward model-X GRO e-power and identification with expected conditional KL divergence.
- `log_neg_part_condExchGRO_le`, `uniformIntegrable_identDistrib`,
  `uniformIntegrable_condExch_neg_part`, `tendsto_realEPower_condExchGRO_pfxCI`: negative-part
  uniform integrability and convergence of the conditional-exchangeability GRO e-power to the
  expected conditional KL divergence (`Proposition \ref{prop:cond_exch_e_power_seq}`).

## Source correspondence

- Appendix B.4 (`Proposition \ref{prop:cond_exch_e_power_seq}`): `ePower_condExchGRO_mono`,
  `ePower_condExchGRO_le_pfxCI`, `log_neg_part_condExchGRO_le`,
  `uniformIntegrable_condExch_neg_part`, `tendsto_realEPower_condExchGRO_pfxCI`.

## Formalization Notes

None.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2610_11388

/-! ### 2. Monotonicity and convergence of conditional-exchangeability e-power -/

section CondExchEPowerSeq

/-- Projection dropping the last dummy coordinate (`Fin.last (B + 1)`) from
`(Fin (B + 2) → 𝓣) × 𝓨 × 𝓩` to `(Fin (B + 1) → 𝓣) × 𝓨 × 𝓩`. -/
@[expose] def dropLastCondExch {𝓣 𝓨 𝓩 : Type*} (B : ℕ)
    (p : (Fin (B + 2) → 𝓣) × 𝓨 × 𝓩) : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 :=
  (fun i ↦ p.1 i.castSucc, p.2)

/-- Definitional expansion of `dropLastCondExch`. -/
lemma dropLastCondExch_def {𝓣 𝓨 𝓩 : Type*} (B : ℕ)
    (p : (Fin (B + 2) → 𝓣) × 𝓨 × 𝓩) :
    dropLastCondExch B p = (fun i ↦ p.1 i.castSucc, p.2) := rfl

/-- Pointwise evaluation of `dropLastCondExch`. -/
@[simp, grind =]
lemma dropLastCondExch_apply {𝓣 𝓨 𝓩 : Type*} (B : ℕ)
    (v : Fin (B + 2) → 𝓣) (yz : 𝓨 × 𝓩) :
    dropLastCondExch B (v, yz) = (fun i ↦ v i.castSucc, yz) := rfl

/-- Measurability of `dropLastCondExch`. -/
lemma measurable_dropLastCondExch {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] (B : ℕ) :
    Measurable (dropLastCondExch (𝓣 := 𝓣) (𝓨 := 𝓨) (𝓩 := 𝓩) B) :=
  (Measurable.of_eval fun i : Fin (B + 1) ↦
    (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk measurable_snd

private def liftPermLast {B : ℕ} (σ : Equiv.Perm (Fin (B + 1))) : Equiv.Perm (Fin (B + 2)) where
  toFun := Fin.lastCases (Fin.last (B + 1)) (fun i ↦ (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last (B + 1)) (fun i ↦ (σ.symm i).castSucc)
  left_inv i := by cases i using Fin.lastCases <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

/-- Dropping the last dummy coordinate maps `condExchNull (B + 1)` into `condExchNull B`. -/
theorem map_dropLastCondExch_mem_condExchNull {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] {B : ℕ}
    {P : Measure ((Fin (B + 2) → 𝓣) × 𝓨 × 𝓩)} (hP : P ∈ condExchNull (B + 1)) :
    P.map (dropLastCondExch B) ∈ condExchNull B := by
  obtain ⟨_, hexch⟩ := hP
  have hdrop := measurable_dropLastCondExch (𝓣 := 𝓣) (𝓨 := 𝓨) (𝓩 := 𝓩) B
  refine ⟨⟨by rw [Measure.map_apply hdrop MeasurableSet.univ, preimage_univ, measure_univ]⟩, ?_⟩
  intro σ
  have hperm1 : Measurable (fun q : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 ↦ (q.1 ∘ σ, q.2)) :=
    (Measurable.of_eval fun i ↦ (measurable_pi_apply (σ i)).comp measurable_fst).prodMk
      measurable_snd
  have hperm2 : Measurable (fun p : (Fin (B + 2) → 𝓣) × 𝓨 × 𝓩 ↦
      (p.1 ∘ liftPermLast σ, p.2)) :=
    (Measurable.of_eval fun i ↦
      (measurable_pi_apply (liftPermLast σ i)).comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_map hperm1 hdrop]
  have hcomm : (fun q : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 ↦ (q.1 ∘ σ, q.2)) ∘
      dropLastCondExch (𝓣 := 𝓣) (𝓨 := 𝓨) (𝓩 := 𝓩) B =
      dropLastCondExch B ∘ fun p ↦ (p.1 ∘ liftPermLast σ, p.2) := by
    ext p i <;> simp [dropLastCondExch_def, liftPermLast]
  rw [hcomm, ← Measure.map_map hdrop hperm2, hexch (liftPermLast σ)]

/-- Any valid measurable e-variable for `condExchNull B` pulls back along `dropLastCondExch B` to
a valid e-variable for `condExchNull (B + 1)`. -/
theorem isEVariableFor_comp_dropLast_condExchNull {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] {B : ℕ}
    {E : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 → ℝ} (hE_meas : Measurable E)
    (hE : IsEVariableFor E (condExchNull B)) :
    IsEVariableFor (fun p ↦ E (dropLastCondExch B p)) (condExchNull (B + 1)) := by
  intro P hP
  have hEv := hE _ (map_dropLastCondExch_mem_condExchNull hP)
  have hdrop := measurable_dropLastCondExch (𝓣 := 𝓣) (𝓨 := 𝓨) (𝓩 := 𝓩) B
  refine ⟨(integrable_map_measure hE_meas.aestronglyMeasurable hdrop.aemeasurable).mp
    hEv.integrable,
    (ae_map_iff hdrop.aemeasurable (measurableSet_le measurable_const hE_meas)).mp hEv.ae_nonneg,
    ?_⟩
  rw [← integral_map hdrop.aemeasurable hE_meas.aestronglyMeasurable]
  exact hEv.integral_le_one

private lemma ePower_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {Q : Measure α} {Φ : α → β} (hΦ : Measurable Φ) {E : β → ℝ} (hE : Measurable E) :
    ePower (Q.map Φ) E = ePower Q (fun ω ↦ E (Φ ω)) := by
  have hiff : (∀ᵐ b ∂(Q.map Φ), 0 < E b) ↔ (∀ᵐ ω ∂Q, 0 < E (Φ ω)) :=
    ae_map_iff hΦ.aemeasurable (measurableSet_lt measurable_const hE)
  by_cases hpos : ∀ᵐ ω ∂Q, 0 < E (Φ ω)
  · rw [ePower_of_ae_pos (hiff.mpr hpos), ePower_of_ae_pos hpos]
    have h1 : ∫⁻ ω, ENNReal.ofReal (Real.log (max (E ω) 1)) ∂(Q.map Φ) =
        ∫⁻ ω, ENNReal.ofReal (Real.log (max (E (Φ ω)) 1)) ∂Q :=
      lintegral_map ((Real.measurable_log.comp (hE.max measurable_const)).ennreal_ofReal) hΦ
    have h2 : ∫⁻ ω, (if 0 < E ω then ENNReal.ofReal (max (-Real.log (E ω)) 0) else ∞)
          ∂(Q.map Φ) =
        ∫⁻ ω, (if 0 < E (Φ ω) then ENNReal.ofReal (max (-Real.log (E (Φ ω))) 0) else ∞) ∂Q :=
      lintegral_map (Measurable.ite (measurableSet_lt measurable_const hE)
        ((Real.measurable_log.comp hE).neg.max measurable_const).ennreal_ofReal measurable_const)
        hΦ
    rw [h1, h2]
  · rw [ePower_eq_bot_of_not_ae_pos (fun h ↦ hpos (hiff.mp h)), ePower_eq_bot_of_not_ae_pos hpos]

private lemma ePower_congr_ae {α : Type*} [MeasurableSpace α] {Q : Measure α}
    {E₁ E₂ : α → ℝ} (h : E₁ =ᵐ[Q] E₂) : ePower Q E₁ = ePower Q E₂ := by
  have hiff : (∀ᵐ ω ∂Q, 0 < E₁ ω) ↔ (∀ᵐ ω ∂Q, 0 < E₂ ω) :=
    ⟨fun hp ↦ by filter_upwards [hp, h] with ω h1 heq using heq ▸ h1,
     fun hp ↦ by filter_upwards [hp, h] with ω h2 heq using heq.symm ▸ h2⟩
  by_cases hpos : ∀ᵐ ω ∂Q, 0 < E₁ ω
  · rw [ePower_of_ae_pos hpos, ePower_of_ae_pos (hiff.mp hpos)]
    have h1 : ∫⁻ ω, ENNReal.ofReal (Real.log (max (E₁ ω) 1)) ∂Q =
        ∫⁻ ω, ENNReal.ofReal (Real.log (max (E₂ ω) 1)) ∂Q :=
      lintegral_congr_ae (h.mono fun _ hω ↦ by dsimp only; rw [hω])
    have h2 : ∫⁻ ω, (if 0 < E₁ ω then ENNReal.ofReal (max (-Real.log (E₁ ω)) 0) else ∞) ∂Q =
        ∫⁻ ω, (if 0 < E₂ ω then ENNReal.ofReal (max (-Real.log (E₂ ω)) 0) else ∞) ∂Q :=
      lintegral_congr_ae (h.mono fun _ hω ↦ by dsimp only; rw [hω])
    rw [h1, h2]
  · rw [ePower_eq_bot_of_not_ae_pos hpos, ePower_eq_bot_of_not_ae_pos fun h2 ↦ hpos (hiff.mpr h2)]

/-- **E-power monotonicity (`ePower_condExchGRO_mono`)**: if `Q_B` is the marginal of `Q_B1` under
`dropLastCondExch B`, and `E_B`, `E_B1` are GRO e-variables for `condExchNull B` and
`condExchNull (B + 1)` respectively, then `ePower Q_B E_B ≤ ePower Q_B1 E_B1`. -/
theorem ePower_condExchGRO_mono {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] {B : ℕ}
    {Q_B : Measure ((Fin (B + 1) → 𝓣) × 𝓨 × 𝓩)}
    {Q_B1 : Measure ((Fin (B + 2) → 𝓣) × 𝓨 × 𝓩)}
    {E_B : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 → ℝ}
    {E_B1 : (Fin (B + 2) → 𝓣) × 𝓨 × 𝓩 → ℝ}
    (hmarg : Q_B1.map (dropLastCondExch B) = Q_B)
    (hE_B_meas : Measurable E_B)
    (hGRO_B : IsGROFor Q_B (condExchNull B) E_B)
    (hGRO_B1 : IsGROFor Q_B1 (condExchNull (B + 1)) E_B1) :
    ePower Q_B E_B ≤ ePower Q_B1 E_B1 := by
  rw [← hmarg, ePower_map_eq (measurable_dropLastCondExch B) hE_B_meas]
  exact hGRO_B1.2 (fun p ↦ E_B (dropLastCondExch B p))
    (isEVariableFor_comp_dropLast_condExchNull hE_B_meas hGRO_B.1)

private lemma map_infinitePi_fin {𝓣 : Type*} [MeasurableSpace 𝓣] (κ : Measure 𝓣)
    [IsProbabilityMeasure κ] (B : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ κ).map (fun (v : ℕ → 𝓣) (i : Fin B) ↦ v i.val) =
      Measure.pi fun _ : Fin B ↦ κ := by
  have hind := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ κ) (X := fun _ t ↦ t)
    (fun _ ↦ measurable_id)).precomp (Fin.val_injective (n := B))
  rw [hind.map_fun_eq_pi_map (fun i ↦ (measurable_pi_apply i.val).aemeasurable)]
  congr 1; ext1 i; exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ κ) i.val).map_eq

private lemma map_fst_prod_canonical {𝓨 𝓩 𝓣 : Type*} [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓣] (Q_YZ : Measure (𝓨 × 𝓩)) [SFinite Q_YZ]
    (K₁ K₂ : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel K₁] [IsMarkovKernel K₂] :
    (Q_YZ ⊗ₘ (K₁ ×ₖ infiniteResampleKernel K₂)).map (fun x ↦ (x.1, x.2.1)) = Q_YZ ⊗ₘ K₁ := by
  ext s hs
  have hm : Measurable (fun x : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) ↦ (x.1, x.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hs.preimage hm), Measure.compProd_apply hs]
  refine lintegral_congr fun yz ↦ ?_
  have hpre : Prod.mk yz ⁻¹' ((fun x : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) ↦ (x.1, x.2.1)) ⁻¹' s) =
      (Prod.mk yz ⁻¹' s) ×ˢ Set.univ := by ext ⟨t, v⟩; simp
  rw [Kernel.prod_apply, hpre, Measure.prod_prod, measure_univ, mul_one]

private lemma map_eval_prod_canonical {𝓨 𝓩 𝓣 : Type*} [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓣] (Q_YZ : Measure (𝓨 × 𝓩)) [SFinite Q_YZ]
    (K₁ K₂ : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel K₁] [IsMarkovKernel K₂] (i : ℕ) :
    (Q_YZ ⊗ₘ (K₁ ×ₖ infiniteResampleKernel K₂)).map (fun x ↦ (x.1, x.2.2 i)) =
      Q_YZ ⊗ₘ K₂ := by
  ext s hs
  have hm : Measurable (fun x : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) ↦ (x.1, x.2.2 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.snd)
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hs.preimage hm), Measure.compProd_apply hs]
  refine lintegral_congr fun yz ↦ ?_
  have hpre : Prod.mk yz ⁻¹' ((fun x : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) ↦ (x.1, x.2.2 i)) ⁻¹' s) =
      Set.univ ×ˢ (Function.eval i ⁻¹' (Prod.mk yz ⁻¹' s)) := by ext ⟨t, v⟩; simp
  rw [Kernel.prod_apply, hpre, Measure.prod_prod, measure_univ, one_mul,
    infiniteResampleKernel_apply]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ K₂ yz) i).measure_preimage
    (measurable_prodMk_left hs).nullMeasurableSet

private lemma kernel_withDensity_ratio {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] {ν : Measure 𝓣} {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ}
    (hf2_nn : ∀ r, 0 ≤ f_Ttilde r) (hf1_meas : Measurable f_T) (hf2_meas : Measurable f_Ttilde)
    (hac : ∀ t y z, f_Ttilde (t, y, z) = 0 → f_T (t, y, z) = 0) (K_T Ksharp : Kernel (𝓨 × 𝓩) 𝓣)
    (hK_T : ∀ yz, K_T yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, yz.1, yz.2))))
    (hKsharp : ∀ yz,
      Ksharp yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2))))
    (yz : 𝓨 × 𝓩) :
    K_T yz = (Ksharp yz).withDensity
      (fun t ↦ ENNReal.ofReal (f_T (t, yz.1, yz.2) / f_Ttilde (t, yz.1, yz.2))) := by
  have hm_pair : Measurable (fun t : 𝓣 ↦ (t, yz.1, yz.2)) :=
    measurable_id.prodMk (measurable_const.prodMk measurable_const)
  have hm_f2 : Measurable (fun t ↦ ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2))) :=
    (hf2_meas.comp hm_pair).ennreal_ofReal
  have hm_rat : Measurable (fun t ↦
      ENNReal.ofReal (f_T (t, yz.1, yz.2) / f_Ttilde (t, yz.1, yz.2))) :=
    ((hf1_meas.comp hm_pair).div (hf2_meas.comp hm_pair)).ennreal_ofReal
  rw [hK_T yz, hKsharp yz, ← withDensity_mul ν hm_f2 hm_rat]
  refine withDensity_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hf2_nn _)]
  by_cases h0 : f_Ttilde (t, yz.1, yz.2) = 0
  · rw [h0, zero_mul, hac t yz.1 yz.2 h0]
  · rw [mul_div_cancel₀ _ h0]

private lemma compProd_withDensity_ratio {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] {Q_YZ : Measure (𝓨 × 𝓩)} [IsProbabilityMeasure Q_YZ]
    {ν : Measure 𝓣} {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ} (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : Measurable f_T) (hf2_meas : Measurable f_Ttilde)
    (hac : ∀ t y z, f_Ttilde (t, y, z) = 0 → f_T (t, y, z) = 0)
    (K_T Ksharp : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel K_T] [IsMarkovKernel Ksharp]
    (hK_T : ∀ yz, K_T yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, yz.1, yz.2))))
    (hKsharp : ∀ yz,
      Ksharp yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2)))) :
    Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp) =
      (Q_YZ ⊗ₘ (Ksharp ×ₖ infiniteResampleKernel Ksharp)).withDensity
        (fun x ↦
          ENNReal.ofReal (f_T (x.2.1, x.1.1, x.1.2) / f_Ttilde (x.2.1, x.1.1, x.1.2))) := by
  let g : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (f_T (x.2.1, x.1.1, x.1.2) / f_Ttilde (x.2.1, x.1.1, x.1.2))
  have hg_meas : Measurable g :=
    ((hf1_meas.comp (measurable_snd.fst.prodMk measurable_fst)).div
      (hf2_meas.comp (measurable_snd.fst.prodMk measurable_fst))).ennreal_ofReal
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs,
    Measure.lintegral_compProd (hg_meas.indicator hs), Measure.compProd_apply hs]
  refine lintegral_congr fun yz ↦ ?_
  rw [Kernel.prod_apply, Kernel.prod_apply]
  let sec : Set (𝓣 × (ℕ → 𝓣)) := Prod.mk yz ⁻¹' s
  have hsec : MeasurableSet sec := measurable_prodMk_left hs
  have hm_pair : Measurable (fun t : 𝓣 ↦ (t, yz.1, yz.2)) :=
    measurable_id.prodMk (measurable_const.prodMk measurable_const)
  have hm_t : Measurable (fun t : 𝓣 ↦
      ENNReal.ofReal (f_T (t, yz.1, yz.2) / f_Ttilde (t, yz.1, yz.2))) :=
    ((hf1_meas.comp hm_pair).div (hf2_meas.comp hm_pair)).ennreal_ofReal
  rw [Measure.prod_apply_symm hsec]
  have heq_sec : ∀ v : ℕ → 𝓣, (K_T yz) ((fun t : 𝓣 ↦ (t, v)) ⁻¹' sec) =
      ∫⁻ t, ENNReal.ofReal (f_T (t, yz.1, yz.2) / f_Ttilde (t, yz.1, yz.2)) *
        sec.indicator (1 : 𝓣 × (ℕ → 𝓣) → ℝ≥0∞) (t, v) ∂(Ksharp yz) := fun v ↦ by
    have hpre : MeasurableSet ((fun t : 𝓣 ↦ (t, v)) ⁻¹' sec) :=
      hsec.preimage (measurable_id.prodMk measurable_const)
    rw [kernel_withDensity_ratio hf2_nn hf1_meas hf2_meas hac K_T Ksharp hK_T hKsharp yz,
      withDensity_apply _ hpre, ← lintegral_indicator hpre]
    exact lintegral_congr fun t ↦ by by_cases ht : (t, v) ∈ sec <;> simp [ht]
  simp_rw [heq_sec]
  have hm_swap : Measurable (Function.uncurry fun (v : ℕ → 𝓣) (t : 𝓣) ↦
      ENNReal.ofReal (f_T (t, yz.1, yz.2) / f_Ttilde (t, yz.1, yz.2)) *
        sec.indicator (1 : 𝓣 × (ℕ → 𝓣) → ℝ≥0∞) (t, v)) :=
    (hm_t.comp measurable_snd).mul
      ((measurable_const.indicator hsec).comp (measurable_snd.prodMk measurable_fst))
  rw [lintegral_lintegral_swap hm_swap.aemeasurable,
    lintegral_prod (fun b ↦ s.indicator g (yz, b))
      ((hg_meas.indicator hs).comp (measurable_const.prodMk measurable_id)).aemeasurable]
  refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
  by_cases hp : (y, x) ∈ sec
  · rw [Set.indicator_of_mem (show (yz, y, x) ∈ s from hp), Set.indicator_of_mem hp, Pi.one_apply,
      mul_one]
  · rw [Set.indicator_of_notMem (show (yz, y, x) ∉ s from hp), Set.indicator_of_notMem hp,
      mul_zero]

private lemma map_withDensity_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {Φ : α → β} (hΦ : Measurable Φ) {f : β → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (fun x ↦ f (Φ x))).map Φ = (μ.map Φ).withDensity f := by
  ext s hs
  rw [Measure.map_apply hΦ hs, withDensity_apply _ (hs.preimage hΦ), withDensity_apply _ hs,
    ← lintegral_indicator (hs.preimage hΦ), ← lintegral_indicator hs,
    lintegral_map (hf.indicator hs) hΦ]
  congr 1

private lemma map_finCons_prod_infiniteResample {𝓣 : Type*} [MeasurableSpace 𝓣]
    (κ : Measure 𝓣) [IsProbabilityMeasure κ] (B : ℕ) :
    (κ.prod (Measure.infinitePi fun _ : ℕ ↦ κ)).map
        (fun q : 𝓣 × (ℕ → 𝓣) ↦ @Fin.cons B (fun _ ↦ 𝓣) q.1 (fun i : Fin B ↦ q.2 i.val)) =
      Measure.pi fun _ : Fin (B + 1) ↦ κ := by
  have hm_proj : Measurable (fun (v : ℕ → 𝓣) (i : Fin B) ↦ v i.val) :=
    Measurable.of_eval fun i : Fin B ↦ measurable_pi_apply i.val
  have hm_cons : Measurable (fun q : 𝓣 × (Fin B → 𝓣) ↦ @Fin.cons B (fun _ ↦ 𝓣) q.1 q.2) :=
    Measurable.comp_finCons (β := 𝓣) (n := B) (F := id) measurable_id
  have hcomp : (fun q : 𝓣 × (ℕ → 𝓣) ↦
        @Fin.cons B (fun _ ↦ 𝓣) q.1 (fun i : Fin B ↦ q.2 i.val)) =
      (fun q : 𝓣 × (Fin B → 𝓣) ↦ @Fin.cons B (fun _ ↦ 𝓣) q.1 q.2) ∘
        Prod.map id (fun (v : ℕ → 𝓣) (i : Fin B) ↦ v i.val) := rfl
  rw [hcomp, ← Measure.map_map hm_cons (measurable_id.prodMap hm_proj),
    ← Measure.map_prod_map κ (Measure.infinitePi fun _ : ℕ ↦ κ) measurable_id hm_proj,
    Measure.map_id, map_infinitePi_fin]
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hm_cons (MeasurableSet.univ_pi hs), Fin.prod_univ_succ]
  have hpre : (fun q : 𝓣 × (Fin B → 𝓣) ↦ @Fin.cons B (fun _ ↦ 𝓣) q.1 q.2) ⁻¹' (univ.pi s) =
      s 0 ×ˢ univ.pi (fun j : Fin B ↦ s j.succ) := by ext ⟨t, u⟩; simp [Fin.forall_fin_succ]
  rw [hpre, Measure.prod_prod, Measure.pi_pi]

private lemma map_canonical_condExch_mem_null {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] {Q_YZ : Measure (𝓨 × 𝓩)} [IsProbabilityMeasure Q_YZ]
    (Ksharp : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel Ksharp] (B : ℕ) :
    (Q_YZ ⊗ₘ (Ksharp ×ₖ infiniteResampleKernel Ksharp)).map (condExchProj B) ∈
      condExchNull B := by
  have hΦ := measurable_condExchProj (𝓣 := 𝓣) (𝓨 := 𝓨) (𝓩 := 𝓩) B
  refine ⟨⟨by rw [Measure.map_apply hΦ MeasurableSet.univ, preimage_univ, measure_univ]⟩, ?_⟩
  intro σ
  have hperm : Measurable (fun p : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 ↦ (p.1 ∘ σ, p.2)) :=
    (Measurable.of_eval fun i ↦ (measurable_pi_apply (σ i)).comp measurable_fst).prodMk
      measurable_snd
  have hm_σ : Measurable (fun v : Fin (B + 1) → 𝓣 ↦ v ∘ σ) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
  have hcons : Measurable (fun q : 𝓣 × (ℕ → 𝓣) ↦
      @Fin.cons B (fun _ ↦ 𝓣) q.1 (fun i : Fin B ↦ q.2 i.val)) :=
    (Measurable.comp_finCons (β := 𝓣) (n := B) (F := id) measurable_id).comp
      (measurable_fst.prodMk ((Measurable.of_eval fun i : Fin B ↦
        measurable_pi_apply i.val).comp measurable_snd))
  rw [Measure.map_map hperm hΦ]
  ext s hs
  rw [Measure.map_apply (hperm.comp hΦ) hs, Measure.map_apply hΦ hs,
    Measure.compProd_apply (hs.preimage (hperm.comp hΦ)), Measure.compProd_apply (hs.preimage hΦ)]
  refine lintegral_congr fun yz ↦ ?_
  rw [Kernel.prod_apply, infiniteResampleKernel_apply]
  have hpi : (Measure.pi fun _ : Fin (B + 1) ↦ Ksharp yz).map (· ∘ σ) =
      Measure.pi fun _ : Fin (B + 1) ↦ Ksharp yz := by
    symm; refine Measure.pi_eq fun t ht ↦ ?_
    rw [Measure.map_apply hm_σ (MeasurableSet.univ_pi ht)]
    have hpre : (fun v : Fin (B + 1) → 𝓣 ↦ v ∘ σ) ⁻¹' (univ.pi t) =
        univ.pi (fun i ↦ t (σ⁻¹ i)) := by
      ext v; simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
      exact ⟨fun h i ↦ by simpa using h (σ⁻¹ i), fun h i ↦ by simpa using h (σ i)⟩
    rw [hpre, Measure.pi_pi]; exact Fintype.prod_equiv σ⁻¹ _ _ fun _ ↦ rfl
  have hsec : MeasurableSet ((fun v : Fin (B + 1) → 𝓣 ↦ (v, yz)) ⁻¹' s) :=
    hs.preimage (measurable_id.prodMk measurable_const)
  have hpre_l : Prod.mk yz ⁻¹' (((fun p ↦ (p.1 ∘ σ, p.2)) ∘ condExchProj B) ⁻¹' s) =
      (fun q ↦ @Fin.cons B (fun _ ↦ 𝓣) q.1 (fun i : Fin B ↦ q.2 i.val)) ⁻¹'
        ((fun v ↦ v ∘ σ) ⁻¹' ((fun v ↦ (v, yz)) ⁻¹' s)) := by
    ext ⟨t, v⟩; simp [condExchProj_apply]
  have hpre_r : Prod.mk yz ⁻¹' (condExchProj B ⁻¹' s) =
      (fun q ↦ @Fin.cons B (fun _ ↦ 𝓣) q.1 (fun i : Fin B ↦ q.2 i.val)) ⁻¹'
        ((fun v ↦ (v, yz)) ⁻¹' s) := by
    ext ⟨t, v⟩; simp [condExchProj_apply]
  rw [hpre_l, hpre_r, ← Measure.map_apply hcons (hsec.preimage hm_σ),
    ← Measure.map_apply hcons hsec, map_finCons_prod_infiniteResample,
    ← Measure.map_apply hm_σ hsec, hpi]

/-- **GRO optimality of `condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)`** under the
`(B + 1)`-step marginal of the canonical resampling law. -/
theorem isGROFor_condExchGROEVal_prod {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] {Q_YZ : Measure (𝓨 × 𝓩)} [IsProbabilityMeasure Q_YZ] {ν : Measure 𝓣}
    {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ} (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : Measurable f_T) (hf2_meas : Measurable f_Ttilde)
    (hac : ∀ t y z, f_Ttilde (t, y, z) = 0 → f_T (t, y, z) = 0)
    (K_T Ksharp : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel K_T] [IsMarkovKernel Ksharp]
    (hK_T : ∀ yz, K_T yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, yz.1, yz.2))))
    (hKsharp : ∀ yz,
      Ksharp yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2)))) (B : ℕ) :
    IsGROFor ((Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)).map
        (fun x : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) ↦
          (@Fin.cons B (fun _ ↦ 𝓣) x.2.1 (fun i : Fin B ↦ x.2.2 i.val), x.1)))
      (condExchNull B) (condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)) := by
  let Q_can := Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)
  let μ_can := Q_YZ ⊗ₘ (Ksharp ×ₖ infiniteResampleKernel Ksharp)
  let Φ := condExchProj (𝓣 := 𝓣) (𝓨 := 𝓨) (𝓩 := 𝓩) B
  have hΦ_eq : (fun x : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) ↦
      (@Fin.cons B (fun _ ↦ 𝓣) x.2.1 (fun i : Fin B ↦ x.2.2 i.val), x.1)) = Φ := by
    ext1 x; exact (condExchProj_def B x).symm
  rw [hΦ_eq]
  have hΦ : Measurable Φ := measurable_condExchProj B
  let g : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 → ℝ :=
    fun p ↦ f_T (p.1 0, p.2.1, p.2.2) / f_Ttilde (p.1 0, p.2.1, p.2.2)
  have hg_meas : Measurable g :=
    (hf1_meas.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)).div
      (hf2_meas.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd))
  have hg_nn : ∀ p, 0 ≤ g p := fun p ↦ div_nonneg (hf1_nn _) (hf2_nn _)
  have hQ_can_eq : Q_can = μ_can.withDensity (fun x ↦ ENNReal.ofReal (g (Φ x))) := by
    dsimp only [Q_can, μ_can]
    rw [compProd_withDensity_ratio (Q_YZ := Q_YZ) hf2_nn hf1_meas hf2_meas hac K_T Ksharp
      hK_T hKsharp]
    congr 1; ext1 x; dsimp only [g, Φ]; simp only [condExchProj_def, Fin.cons_zero]
  have hQ_B_eq : Q_can.map Φ = (μ_can.map Φ).withDensity (fun p ↦ ENNReal.ofReal (g p)) := by
    rw [hQ_can_eq]; exact map_withDensity_eq hΦ hg_meas.ennreal_ofReal
  have hQ_prob : IsProbabilityMeasure (Q_can.map Φ) :=
    ⟨by rw [Measure.map_apply hΦ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hg_int : ∫⁻ p, ENNReal.ofReal (g p) ∂(μ_can.map Φ) = 1 := by
    have h := hQ_prob.measure_univ
    rwa [hQ_B_eq, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
  have hGRO_g := isGROFor_condExchGROEVal B
    (map_canonical_condExch_mem_null (Q_YZ := Q_YZ) Ksharp B).2 hg_meas hg_nn hg_int
  rw [← hQ_B_eq] at hGRO_g
  have hpos_can := ae_pos_canonical (Q_YZ := Q_YZ) (ν := ν) hf2_nn hf1_meas hf2_meas hac K_T
    Ksharp hK_T hKsharp
  have hm_pos : MeasurableSet {p : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 |
      ∀ i : Fin (B + 1), 0 < f_Ttilde (p.1 i, p.2.1, p.2.2)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
      (hf2_meas.comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd))
  have hpos_B : ∀ᵐ p ∂(Q_can.map Φ), ∀ i : Fin (B + 1), 0 < f_Ttilde (p.1 i, p.2.1, p.2.2) :=
    (ae_map_iff hΦ.aemeasurable hm_pos).mpr <| by
      filter_upwards [hpos_can] with ω hω i
      cases i using Fin.cases with
      | zero => simpa only [Φ, condExchProj_def, Fin.cons_zero] using hω.2.1
      | succ j => simpa only [Φ, condExchProj_def, Fin.cons_succ] using hω.2.2 j
  have hae : condExchGROEVal B (condExchProdDensity f_T f_Ttilde B) =ᵐ[Q_can.map Φ]
      condExchGROEVal B g := by
    filter_upwards [hpos_B] with ⟨v, y, z⟩ hv
    rw [condExchGROEVal_apply, condExchGROEVal_apply]
    let P_prod : ℝ := ∏ i : Fin (B + 1), f_Ttilde (v i, y, z)
    have hP_pos : 0 < P_prod := Finset.prod_pos fun i _ ↦ hv i
    have hterm : ∀ σ : Equiv.Perm (Fin (B + 1)),
        condExchProdDensity f_T f_Ttilde B (v ∘ σ, (y, z)) = g (v ∘ σ, (y, z)) * P_prod :=
      fun σ ↦ by
        simp only [condExchProdDensity_apply, g, Function.comp_apply]
        have hσ : f_Ttilde (v (σ 0), y, z) * ∏ i : Fin B, f_Ttilde (v (σ i.succ), y, z) =
            P_prod := by
          rw [← Fin.prod_univ_succ (fun i ↦ f_Ttilde (v (σ i), y, z))]
          exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl
        rw [← hσ, ← mul_assoc, div_mul_cancel₀ _ (hv (σ 0)).ne']
    simp_rw [hterm]
    have hterm1 := hterm 1
    simp only [Equiv.Perm.coe_one, Function.comp_id] at hterm1
    rw [hterm1, ← Finset.sum_mul, ← mul_assoc, mul_div_mul_right _ _ hP_pos.ne']
  refine ⟨isEVariableFor_condExchGROEVal B (measurable_condExchProdDensity hf1_meas hf2_meas B)
    (condExchProdDensity_nonneg hf1_nn hf2_nn B), fun E hE ↦ ?_⟩
  rw [ePower_congr_ae hae]; exact hGRO_g.2 E hE

/-- **Dummy-variable bridge (`L2318-2319`)**: pulling back any `condExchNull B` e-variable along
`resamplePFXCI Ksharp B P` yields an e-variable under any `P ∈ pfxCINull Ksharp`. -/
theorem isEVariable_resamplePFXCI {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓣] [Nonempty 𝓣] {Ksharp : Kernel (𝓨 × 𝓩) 𝓣}
    [IsMarkovKernel Ksharp] (B : ℕ) {E : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 → ℝ}
    (hE : IsEVariableFor E (condExchNull B)) {P : Measure (𝓣 × 𝓣 × 𝓨 × 𝓩)}
    (hP : P ∈ pfxCINull Ksharp) :
    IsEVariable E (resamplePFXCI Ksharp B P) :=
  hE _ (resamplePFXCI_mem_condExchNull B hP)

/-- **Upper bound by `PFX-CI` GRO e-power (`L2317`)**: for every `B`, the e-power of the
`B`-step conditional exchangeability GRO e-variable is bounded above by the `PFX-CI` GRO
e-power. -/
theorem ePower_condExchGRO_le_pfxCI {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] {Q_YZ : Measure (𝓨 × 𝓩)} [IsProbabilityMeasure Q_YZ]
    {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ}
    (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : Measurable f_T) (hf2_meas : Measurable f_Ttilde)
    (hac : ∀ t y z, f_Ttilde (t, y, z) = 0 → f_T (t, y, z) = 0)
    (K_T Ksharp : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel K_T] [IsMarkovKernel Ksharp]
    {ν : Measure 𝓣}
    (hK_T : ∀ yz, K_T yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, yz.1, yz.2))))
    (hKsharp : ∀ yz,
      Ksharp yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2))))
    (hint_pfx : Integrable (fun ω : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) ↦
      Real.log (pfxCIGROEVal f_T f_Ttilde (ω.2.2 0, ω.2.1, ω.1.1, ω.1.2)))
      (Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)))
    (B : ℕ) :
    ePower (Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)) (fun ω ↦ condExchGROEVal B
        (condExchProdDensity f_T f_Ttilde B)
        (@Fin.cons B (fun _ ↦ 𝓣) ω.2.1 (fun i : Fin B ↦ ω.2.2 i.val), ω.1)) ≤
      ePower (Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp))
        (fun ω ↦ pfxCIGROEVal f_T f_Ttilde (ω.2.2 0, ω.2.1, ω.1.1, ω.1.2)) := by
  let Q_can := Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)
  let μ_can := Q_YZ ⊗ₘ (Ksharp ×ₖ infiniteResampleKernel Ksharp)
  let E_pfx : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) → ℝ :=
    fun ω ↦ pfxCIGROEVal f_T f_Ttilde (ω.2.2 0, ω.2.1, ω.1.1, ω.1.2)
  have hQ_eq : Q_can = μ_can.withDensity (fun ω ↦ ENNReal.ofReal (E_pfx ω)) :=
    compProd_withDensity_ratio hf2_nn hf1_meas hf2_meas hac K_T Ksharp hK_T hKsharp
  have hEpfx_meas : Measurable E_pfx :=
    (hf1_meas.comp (measurable_snd.fst.prodMk measurable_fst)).div
      (hf2_meas.comp (measurable_snd.fst.prodMk measurable_fst))
  have hEpfx_nn : ∀ ω, 0 ≤ E_pfx ω := fun ω ↦ div_nonneg (hf1_nn _) (hf2_nn _)
  have hEpfx_ev : IsEVariableFor E_pfx ({μ_can} : Set (Measure _)) := by
    rintro _ rfl
    have hlint : ∫⁻ ω, ENNReal.ofReal (E_pfx ω) ∂μ_can = 1 := by
      have h1 : Q_can univ = 1 := measure_univ
      rwa [hQ_eq, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    refine ⟨⟨hEpfx_meas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hEpfx_nn), hlint]
      exact ENNReal.one_lt_top⟩, Eventually.of_forall hEpfx_nn, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hEpfx_nn)
      hEpfx_meas.aestronglyMeasurable, hlint, ENNReal.toReal_one]
  have hGRO := isGROFor_of_withDensity_null (P_null := μ_can) (P0 := {μ_can}) rfl hQ_eq
    hEpfx_ev hint_pfx
  have hE_B_meas := measurable_condExchGROEVal_prod hf1_meas hf2_meas B
  have hE_B_null : IsEVariableFor
      (fun ω ↦ condExchGROEVal B (condExchProdDensity f_T f_Ttilde B) (condExchProj B ω))
      ({μ_can} : Set (Measure _)) := by
    rintro _ rfl
    have hEv := isEVariableFor_condExchGROEVal B
      (measurable_condExchProdDensity hf1_meas hf2_meas B)
      (condExchProdDensity_nonneg hf1_nn hf2_nn B) _
      (map_canonical_condExch_mem_null (Q_YZ := Q_YZ) Ksharp B)
    have hΦ := measurable_condExchProj (𝓣 := 𝓣) (𝓨 := 𝓨) (𝓩 := 𝓩) B
    refine ⟨(integrable_map_measure hE_B_meas.aestronglyMeasurable hΦ.aemeasurable).mp
      hEv.integrable, (ae_map_iff hΦ.aemeasurable
        (measurableSet_le measurable_const hE_B_meas)).mp hEv.ae_nonneg, ?_⟩
    rw [← integral_map hΦ.aemeasurable hE_B_meas.aestronglyMeasurable]; exact hEv.integral_le_one
  have hproj_eq : (fun ω ↦ condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)
      (@Fin.cons B (fun _ ↦ 𝓣) ω.2.1 (fun i : Fin B ↦ ω.2.2 i.val), ω.1)) =
      fun ω ↦ condExchGROEVal B (condExchProdDensity f_T f_Ttilde B) (condExchProj B ω) :=
    funext fun ω ↦ by rw [condExchProj_def]
  rw [hproj_eq]
  exact hGRO.2 _ hE_B_null

private lemma neg_log_mul_le_one {u : ℝ} (hu : 0 ≤ u) :
    max (-Real.log u) 0 * u ≤ 1 := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · rcases le_total 1 u with h1 | h1
    · rw [max_eq_right (neg_nonpos.mpr (Real.log_nonneg h1)), zero_mul]; exact zero_le_one
    · rw [max_eq_left (neg_nonneg.mpr (Real.log_nonpos hu_pos.le h1)), ← Real.log_inv]
      calc Real.log u⁻¹ * u ≤ (u⁻¹ - 1) * u :=
            mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)) hu
        _ = 1 - u := by rw [sub_mul, inv_mul_cancel₀ hu_pos.ne', one_mul]
        _ ≤ 1 := by linarith

private lemma llr_kernel_ae_eq_log {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] {ν : Measure 𝓣} {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ}
    (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : Measurable f_T) (hf2_meas : Measurable f_Ttilde)
    (hac : ∀ t y z, f_Ttilde (t, y, z) = 0 → f_T (t, y, z) = 0)
    (K_T Ksharp : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel Ksharp]
    (hK_T : ∀ yz, K_T yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, yz.1, yz.2))))
    (hKsharp : ∀ yz,
      Ksharp yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2))))
    (yz : 𝓨 × 𝓩) :
    K_T yz ≪ Ksharp yz ∧
      llr (K_T yz) (Ksharp yz) =ᵐ[K_T yz]
        fun t ↦ Real.log (f_T (t, yz.1, yz.2) / f_Ttilde (t, yz.1, yz.2)) := by
  have hK_eq := kernel_withDensity_ratio hf2_nn hf1_meas hf2_meas hac K_T Ksharp hK_T hKsharp yz
  have hac_m : K_T yz ≪ Ksharp yz := by rw [hK_eq]; exact withDensity_absolutelyContinuous _ _
  have hm_pair : Measurable (fun t : 𝓣 ↦ (t, yz.1, yz.2)) :=
    measurable_id.prodMk (measurable_const.prodMk measurable_const)
  have hm_w : Measurable (fun t ↦
      ENNReal.ofReal (f_T (t, yz.1, yz.2) / f_Ttilde (t, yz.1, yz.2))) :=
    ((hf1_meas.comp hm_pair).div (hf2_meas.comp hm_pair)).ennreal_ofReal
  have hrn : (K_T yz).rnDeriv (Ksharp yz) =ᵐ[Ksharp yz]
      fun t ↦ ENNReal.ofReal (f_T (t, yz.1, yz.2) / f_Ttilde (t, yz.1, yz.2)) := by
    rw [hK_eq]; exact Measure.rnDeriv_withDensity (Ksharp yz) hm_w
  refine ⟨hac_m, ?_⟩
  filter_upwards [hac_m hrn] with t ht
  rw [llr_def]; dsimp only; rw [ht, ENNReal.toReal_ofReal (div_nonneg (hf1_nn _) (hf2_nn _))]

/-- When the fiberwise KL divergences `klDiv (K_T yz) (Ksharp yz)` are `Q_YZ`-a.e. finite and
their real values are `Q_YZ`-integrable, `Real.log ∘ E_PFXCI` is `Q_can`-integrable. -/
theorem integrable_log_pfxCI_of_integrable_klDiv {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] {Q_YZ : Measure (𝓨 × 𝓩)} [IsProbabilityMeasure Q_YZ]
    {ν : Measure 𝓣} {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ}
    (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : Measurable f_T) (hf2_meas : Measurable f_Ttilde)
    (hac : ∀ t y z, f_Ttilde (t, y, z) = 0 → f_T (t, y, z) = 0)
    (K_T Ksharp : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel K_T] [IsMarkovKernel Ksharp]
    (hK_T : ∀ yz, K_T yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, yz.1, yz.2))))
    (hKsharp : ∀ yz,
      Ksharp yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2))))
    (hkl_fin : ∀ᵐ yz ∂Q_YZ, klDiv (K_T yz) (Ksharp yz) ≠ ∞)
    (hkl_int : Integrable (fun yz ↦ (klDiv (K_T yz) (Ksharp yz)).toReal) Q_YZ) :
    Integrable (fun ω : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) ↦
      Real.log (pfxCIGROEVal f_T f_Ttilde (ω.2.2 0, ω.2.1, ω.1.1, ω.1.2)))
      (Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)) := by
  let Φ : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) → (𝓨 × 𝓩) × 𝓣 := fun ω ↦ (ω.1, ω.2.1)
  have hΦ : Measurable Φ := measurable_fst.prodMk measurable_snd.fst
  let g : (𝓨 × 𝓩) × 𝓣 → ℝ :=
    fun p ↦ Real.log (f_T (p.2, p.1.1, p.1.2) / f_Ttilde (p.2, p.1.1, p.1.2))
  have hg : Measurable g := Real.measurable_log.comp
    ((hf1_meas.comp (measurable_snd.prodMk measurable_fst)).div
      (hf2_meas.comp (measurable_snd.prodMk measurable_fst)))
  have hpair : Integrable g (Q_YZ ⊗ₘ K_T) := by
    rw [Measure.integrable_compProd_iff hg.aestronglyMeasurable]
    have hfib : ∀ yz : 𝓨 × 𝓩, klDiv (K_T yz) (Ksharp yz) ≠ ∞ →
        Integrable (fun t ↦ g (yz, t)) (K_T yz) ∧
          ∫ t, ‖g (yz, t)‖ ∂(K_T yz) ≤ (klDiv (K_T yz) (Ksharp yz)).toReal + 2 := fun yz hfin ↦ by
      obtain ⟨hac_m, hllr⟩ := llr_kernel_ae_eq_log (ν := ν) hf1_nn hf2_nn hf1_meas hf2_meas
        hac K_T Ksharp hK_T hKsharp yz
      have hint_g : Integrable (fun t ↦ g (yz, t)) (K_T yz) :=
        (klDiv_ne_top_iff.mp hfin).2.congr hllr
      have hkl_eq : (klDiv (K_T yz) (Ksharp yz)).toReal = ∫ t, g (yz, t) ∂(K_T yz) := by
        rw [toReal_klDiv_of_measure_eq hac_m (by simp), integral_congr_ae hllr]
      have hneg_le : ∫ t, max (-g (yz, t)) 0 ∂(K_T yz) ≤ 1 := by
        have hK_eq := kernel_withDensity_ratio hf2_nn hf1_meas hf2_meas hac K_T Ksharp
          hK_T hKsharp yz
        have hm_pair : Measurable (fun t : 𝓣 ↦ (t, yz.1, yz.2)) :=
          measurable_id.prodMk (measurable_const.prodMk measurable_const)
        have hw_meas : Measurable (fun t ↦
            ENNReal.ofReal (f_T (t, yz.1, yz.2) / f_Ttilde (t, yz.1, yz.2))) :=
          ((hf1_meas.comp hm_pair).div (hf2_meas.comp hm_pair)).ennreal_ofReal
        have hlt : ∀ᵐ t ∂(Ksharp yz),
            ENNReal.ofReal (f_T (t, yz.1, yz.2) / f_Ttilde (t, yz.1, yz.2)) < ⊤ :=
          Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
        have hneg_int : Integrable (fun t ↦ max (-g (yz, t)) 0) (K_T yz) := hint_g.neg_part
        rw [hK_eq] at hneg_int ⊢
        rw [integral_withDensity_eq_integral_toReal_smul₀ hw_meas.aemeasurable hlt]
        have hsmul_int :=
          (integrable_withDensity_iff_integrable_smul₀' hw_meas.aemeasurable hlt).mp hneg_int
        have hle1 : ∀ t, (ENNReal.ofReal (f_T (t, yz.1, yz.2) /
            f_Ttilde (t, yz.1, yz.2))).toReal • max (-g (yz, t)) 0 ≤ (1 : ℝ) := fun t ↦ by
          rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (hf1_nn _) (hf2_nn _)), mul_comm]
          exact neg_log_mul_le_one (div_nonneg (hf1_nn _) (hf2_nn _))
        exact (integral_mono hsmul_int (integrable_const 1) hle1).trans_eq (by simp)
      refine ⟨hint_g, ?_⟩
      have habs_eq : (fun t ↦ ‖g (yz, t)‖) = fun t ↦ g (yz, t) + 2 * max (-g (yz, t)) 0 := by
        ext t; rw [Real.norm_eq_abs]; rcases le_total (g (yz, t)) 0 with h | h
        · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h)]; ring
        · rw [abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h)]; ring
      rw [habs_eq, integral_add hint_g (hint_g.neg_part.const_mul 2), integral_const_mul, hkl_eq]
      linarith
    refine ⟨hkl_fin.mono fun yz h ↦ (hfib yz h).1, ?_⟩
    have hsm : StronglyMeasurable (fun yz ↦ ∫ t, ‖g (yz, t)‖ ∂(K_T yz)) :=
      (hg.norm.stronglyMeasurable).integral_kernel_prod_right'
    refine (hkl_int.add (integrable_const 2)).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hkl_fin] with yz hfin
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (hfib yz hfin).2
  rw [← map_fst_prod_canonical Q_YZ K_T Ksharp] at hpair
  exact (integrable_map_measure hg.aestronglyMeasurable hΦ.aemeasurable).mp hpair

/-- Equality between `realEPower Q_can E_PFXCI` and
`∫ yz, (klDiv (K_T yz) (Ksharp yz)).toReal ∂Q_YZ`. -/
theorem realEPower_pfxCI_eq_integral_klDiv {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] {Q_YZ : Measure (𝓨 × 𝓩)} [IsProbabilityMeasure Q_YZ]
    {ν : Measure 𝓣} {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ}
    (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : Measurable f_T) (hf2_meas : Measurable f_Ttilde)
    (hac : ∀ t y z, f_Ttilde (t, y, z) = 0 → f_T (t, y, z) = 0)
    (K_T Ksharp : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel K_T] [IsMarkovKernel Ksharp]
    (hK_T : ∀ yz, K_T yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, yz.1, yz.2))))
    (hKsharp : ∀ yz,
      Ksharp yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2))))
    (hint_pfx : Integrable (fun ω : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) ↦
      Real.log (pfxCIGROEVal f_T f_Ttilde (ω.2.2 0, ω.2.1, ω.1.1, ω.1.2)))
      (Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp))) :
    realEPower (Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp))
        (fun ω ↦ pfxCIGROEVal f_T f_Ttilde (ω.2.2 0, ω.2.1, ω.1.1, ω.1.2)) =
      ∫ yz, (klDiv (K_T yz) (Ksharp yz)).toReal ∂Q_YZ := by
  let Φ : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) → (𝓨 × 𝓩) × 𝓣 := fun ω ↦ (ω.1, ω.2.1)
  have hΦ : Measurable Φ := measurable_fst.prodMk measurable_snd.fst
  let g : (𝓨 × 𝓩) × 𝓣 → ℝ :=
    fun p ↦ Real.log (f_T (p.2, p.1.1, p.1.2) / f_Ttilde (p.2, p.1.1, p.1.2))
  have hg : Measurable g := Real.measurable_log.comp
    ((hf1_meas.comp (measurable_snd.prodMk measurable_fst)).div
      (hf2_meas.comp (measurable_snd.prodMk measurable_fst)))
  have hint_pair : Integrable g (Q_YZ ⊗ₘ K_T) := by
    rw [← map_fst_prod_canonical Q_YZ K_T Ksharp]
    exact (integrable_map_measure hg.aestronglyMeasurable hΦ.aemeasurable).mpr hint_pfx
  rw [realEPower_def]
  have heq_int : ∫ ω, Real.log (pfxCIGROEVal f_T f_Ttilde (ω.2.2 0, ω.2.1, ω.1.1, ω.1.2))
        ∂(Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)) =
      ∫ p, g p ∂(Q_YZ ⊗ₘ K_T) := by
    rw [← map_fst_prod_canonical Q_YZ K_T Ksharp,
      integral_map hΦ.aemeasurable hg.aestronglyMeasurable]
    rfl
  rw [heq_int, Measure.integral_compProd hint_pair]
  refine integral_congr_ae (Eventually.of_forall fun yz ↦ ?_)
  obtain ⟨hac_m, hllr⟩ := llr_kernel_ae_eq_log (ν := ν) hf1_nn hf2_nn hf1_meas hf2_meas
    hac K_T Ksharp hK_T hKsharp yz
  dsimp only [g]; rw [toReal_klDiv_of_measure_eq hac_m (by simp), integral_congr_ae hllr]

/-- **Pointwise negative-part domination (`L2343-2353`)**:
`max (-Real.log (w₀ / M_B)) 0 ≤ |Real.log w₀| + Real.log 2 + A_B`. -/
theorem log_neg_part_condExchGRO_le {B : ℕ} {w₀ : ℝ} {w : Fin B → ℝ}
    (hw₀ : 0 < w₀) (hw : ∀ i, 0 ≤ w i) :
    max (-Real.log (w₀ / ((1 / (B + 1 : ℝ)) * (w₀ + ∑ i : Fin B, w i)))) 0 ≤
      |Real.log w₀| + Real.log 2 + (1 / (B + 1 : ℝ)) * ∑ i : Fin B, w i := by
  let S : ℝ := ∑ i : Fin B, w i
  let A : ℝ := (1 / (B + 1 : ℝ)) * S
  let M : ℝ := (1 / (B + 1 : ℝ)) * (w₀ + S)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hw i
  have hA_nn : 0 ≤ A := mul_nonneg (by positivity) hS_nn
  have hM_pos : 0 < M := mul_pos (by positivity) (add_pos_of_pos_of_nonneg hw₀ hS_nn)
  have hM_le : M ≤ w₀ + A := by
    have hinv : (1 / (B + 1 : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hmul : (1 / (B + 1 : ℝ)) * w₀ ≤ 1 * w₀ := mul_le_mul_of_nonneg_right hinv hw₀.le
    dsimp only [M, A]; linarith
  have hlog_add : max (Real.log (w₀ + A)) 0 ≤ Real.log 2 + max (Real.log w₀) 0 + A := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
    · rw [← hA0, add_zero]; linarith [le_max_left (Real.log w₀) 0]
    · have hmax_pos : 0 < max w₀ A := lt_of_lt_of_le hw₀ (le_max_left _ _)
      have hle2 : w₀ + A ≤ 2 * max w₀ A := by linarith [le_max_left w₀ A, le_max_right w₀ A]
      have hlog_le : Real.log (w₀ + A) ≤ Real.log 2 + max (Real.log w₀) (Real.log A) := by
        calc Real.log (w₀ + A) ≤ Real.log (2 * max w₀ A) :=
              Real.log_le_log (add_pos hw₀ hA_pos) hle2
          _ = Real.log 2 + Real.log (max w₀ A) := Real.log_mul (by norm_num) hmax_pos.ne'
          _ = Real.log 2 + max (Real.log w₀) (Real.log A) := by
              congr 1; rcases le_total w₀ A with h | h
              · rw [max_eq_right h, max_eq_right (Real.log_le_log hw₀ h)]
              · rw [max_eq_left h, max_eq_left (Real.log_le_log hA_pos h)]
      have hlogA : Real.log A ≤ A := (Real.log_le_sub_one_of_pos hA_pos).trans (by linarith)
      have hmax_le : max (Real.log w₀) (Real.log A) ≤ max (Real.log w₀) 0 + A :=
        max_le (le_add_of_le_of_nonneg (le_max_left _ _) hA_nn)
          (le_add_of_nonneg_of_le (le_max_right _ _) hlogA)
      exact max_le (hlog_le.trans (by linarith)) (by positivity)
  have hM_log : max (Real.log M) 0 ≤ max (Real.log (w₀ + A)) 0 :=
    max_le ((Real.log_le_log hM_pos hM_le).trans (le_max_left _ _)) (le_max_right _ _)
  have habs : |Real.log w₀| = max (-Real.log w₀) 0 + max (Real.log w₀) 0 := by
    rcases le_total (Real.log w₀) 0 with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, h]
  have h1 : -Real.log (w₀ / M) ≤ |Real.log w₀| + Real.log 2 + A := by
    rw [Real.log_div hw₀.ne' hM_pos.ne']
    linarith [le_max_left (-Real.log w₀) 0, le_max_left (Real.log M) 0, hM_log, hlog_add]
  exact max_le h1 (by positivity)

/-- Every identically distributed `L¹` sequence on a finite measure space is uniformly integrable
in `L¹`. -/
theorem uniformIntegrable_identDistrib {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ℕ → α → ℝ} (hf_int : Integrable (f 0) μ)
    (hident : ∀ i : ℕ, IdentDistrib (f i) (f 0) μ μ) :
    UniformIntegrable f 1 μ := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top
    (fun i ↦ (hident i).aemeasurable_fst.aestronglyMeasurable) fun ε hε ↦ ?_
  obtain ⟨M, hM_pos, hM⟩ :=
    (memLp_one_iff_integrable.mpr hf_int).eLpNorm_indicator_norm_ge_pos_le hε
  let C : ℝ≥0 := ⟨M, hM_pos.le⟩
  refine ⟨C, fun i ↦ ?_⟩
  let g : ℝ → ℝ := fun y ↦ if C ≤ ‖y‖₊ then y else 0
  have hg : Measurable g :=
    Measurable.ite (measurableSet_le measurable_const measurable_nnNorm) measurable_id
      measurable_const
  have heq : ∀ j, {x | C ≤ ‖f j x‖₊}.indicator (f j) = g ∘ f j := fun j ↦ by
    ext x; simp [g, Set.indicator_apply]
  have hset : {x | C ≤ ‖f 0 x‖₊} = {x | M ≤ (‖f 0 x‖₊ : ℝ)} := by
    ext x; exact NNReal.coe_le_coe.symm
  rw [heq i, ((hident i).comp hg).eLpNorm_eq 1, ← heq 0, hset]; exact hM

private lemma integrable_likRatio_resample {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] {Q_YZ : Measure (𝓨 × 𝓩)} [IsProbabilityMeasure Q_YZ]
    {ν : Measure 𝓣} {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ} (hf1_nn : ∀ r, 0 ≤ f_T r)
    (hf2_nn : ∀ r, 0 ≤ f_Ttilde r) (hf1_meas : Measurable f_T) (hf2_meas : Measurable f_Ttilde)
    (hac : ∀ t y z, f_Ttilde (t, y, z) = 0 → f_T (t, y, z) = 0)
    (K_T Ksharp : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel K_T] [IsMarkovKernel Ksharp]
    (hK_T : ∀ yz, K_T yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, yz.1, yz.2))))
    (hKsharp : ∀ yz,
      Ksharp yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2)))) :
    let Q_can := Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)
    let W : ℕ → (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) → ℝ :=
      fun j ω ↦ f_T (ω.2.2 j, ω.1.1, ω.1.2) / f_Ttilde (ω.2.2 j, ω.1.1, ω.1.2)
    (∀ i, Integrable (W i) Q_can) ∧ (∀ i, IdentDistrib (W i) (W 0) Q_can Q_can) := by
  intro Q_can W
  let w_pair : (𝓨 × 𝓩) × 𝓣 → ℝ :=
    fun p ↦ f_T (p.2, p.1.1, p.1.2) / f_Ttilde (p.2, p.1.1, p.1.2)
  have hw_pair_meas : Measurable w_pair :=
    (hf1_meas.comp (measurable_snd.prodMk measurable_fst)).div
      (hf2_meas.comp (measurable_snd.prodMk measurable_fst))
  have hproj : ∀ i : ℕ, Measurable (fun ω : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) ↦ (ω.1, ω.2.2 i)) :=
    fun i ↦ measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.snd)
  have hW_meas : ∀ i : ℕ, Measurable (W i) := fun i ↦ hw_pair_meas.comp (hproj i)
  have hident : ∀ i : ℕ, IdentDistrib (W i) (W 0) Q_can Q_can := fun i ↦
    ⟨(hW_meas i).aemeasurable, (hW_meas 0).aemeasurable, by
      change Measure.map (w_pair ∘ fun ω ↦ (ω.1, ω.2.2 i)) Q_can =
        Measure.map (w_pair ∘ fun ω ↦ (ω.1, ω.2.2 0)) Q_can
      rw [← Measure.map_map hw_pair_meas (hproj i), ← Measure.map_map hw_pair_meas (hproj 0),
        map_eval_prod_canonical, map_eval_prod_canonical]⟩
  have hW0_int : Integrable (W 0) Q_can := by
    have hcomp_int : Integrable w_pair (Q_YZ ⊗ₘ Ksharp) := by
      rw [Measure.integrable_compProd_iff hw_pair_meas.aestronglyMeasurable]
      have hfib : ∀ yz : 𝓨 × 𝓩, Integrable (fun t ↦ w_pair (yz, t)) (Ksharp yz) ∧
          ∫ t, ‖w_pair (yz, t)‖ ∂(Ksharp yz) = 1 := fun yz ↦ by
        have h := integral_likRatio_withDensity_eq_one (ν := ν) hf1_nn hf2_nn hf1_meas hf2_meas
          hac yz (by rw [← hK_T yz]; infer_instance)
        rw [← hKsharp yz] at h
        refine ⟨h.1, ?_⟩
        dsimp only [w_pair]
        simp_rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hf1_nn _) (hf2_nn _))]
        exact h.2
      refine ⟨Eventually.of_forall fun yz ↦ (hfib yz).1, ?_⟩
      simp_rw [fun yz ↦ (hfib yz).2]; exact integrable_const 1
    rw [← map_eval_prod_canonical Q_YZ K_T Ksharp 0] at hcomp_int
    exact (integrable_map_measure hw_pair_meas.aestronglyMeasurable (hproj 0).aemeasurable).mp
      hcomp_int
  exact ⟨fun i ↦ (hident i).symm.integrable_snd hW0_int, hident⟩

private lemma ae_neg_part_condExch_le {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] {Q_YZ : Measure (𝓨 × 𝓩)}
    {ν : Measure 𝓣} {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ} (hf1_nn : ∀ r, 0 ≤ f_T r)
    (hf2_nn : ∀ r, 0 ≤ f_Ttilde r) (hf1_meas : Measurable f_T) (hf2_meas : Measurable f_Ttilde)
    (hac : ∀ t y z, f_Ttilde (t, y, z) = 0 → f_T (t, y, z) = 0)
    (K_T Ksharp : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel K_T] [IsMarkovKernel Ksharp]
    (hK_T : ∀ yz, K_T yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, yz.1, yz.2))))
    (hKsharp : ∀ yz,
      Ksharp yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2)))) (B : ℕ) :
    ∀ᵐ ω ∂(Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)),
      max (-Real.log (condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)
        (condExchProj B ω))) 0 ≤
        |Real.log (pfxCIGROEVal f_T f_Ttilde (ω.2.2 0, ω.2.1, ω.1.1, ω.1.2))| + Real.log 2 +
          (1 / (B + 1 : ℝ)) * ∑ j ∈ Finset.range B,
            f_T (ω.2.2 j, ω.1.1, ω.1.2) / f_Ttilde (ω.2.2 j, ω.1.1, ω.1.2) := by
  filter_upwards [ae_pos_canonical (Q_YZ := Q_YZ) (ν := ν) hf2_nn hf1_meas hf2_meas hac K_T
    Ksharp hK_T hKsharp] with ω hω
  have hpos_v : ∀ i : Fin (B + 1),
      0 < f_Ttilde (@Fin.cons B (fun _ ↦ 𝓣) ω.2.1 (fun j : Fin B ↦ ω.2.2 j.val) i,
        ω.1.1, ω.1.2) := Fin.cases hω.2.1 (fun j ↦ hω.2.2 j)
  have hcollapse := condExchGROEVal_prod_eq_ratio (f_T := f_T) (f_Ttilde := f_Ttilde) hpos_v
  simp only [Fin.cons_zero, Fin.cons_succ] at hcollapse
  rw [condExchProj_def B ω]
  conv_lhs => rw [← Prod.mk.eta (p := ω.1)]
  rw [hcollapse, Fin.sum_univ_eq_sum_range (fun j ↦
    f_T (ω.2.2 j, ω.1.1, ω.1.2) / f_Ttilde (ω.2.2 j, ω.1.1, ω.1.2)), pfxCIGROEVal_apply]
  have hdom := log_neg_part_condExchGRO_le
    (w₀ := f_T (ω.2.1, ω.1.1, ω.1.2) / f_Ttilde (ω.2.1, ω.1.1, ω.1.2))
    (w := fun j : Fin B ↦ f_T (ω.2.2 j.val, ω.1.1, ω.1.2) / f_Ttilde (ω.2.2 j.val, ω.1.1, ω.1.2))
    (div_pos hω.1 hω.2.1) (fun j ↦ div_nonneg (hf1_nn _) (hf2_nn _))
  rwa [Fin.sum_univ_eq_sum_range (fun j ↦
    f_T (ω.2.2 j, ω.1.1, ω.1.2) / f_Ttilde (ω.2.2 j, ω.1.1, ω.1.2))] at hdom

/-- **Uniform integrability of `(ln E_B)^-` (`L2355-2378`)**: under finite expected conditional
KL divergence, `{ fun ω ↦ max (-Real.log (E_B ω)) 0 }` is uniformly integrable under `Q_can`. -/
theorem uniformIntegrable_condExch_neg_part {𝓣 𝓨 𝓩 : Type*} [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] {Q_YZ : Measure (𝓨 × 𝓩)} [IsProbabilityMeasure Q_YZ]
    {ν : Measure 𝓣} {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ}
    (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : Measurable f_T) (hf2_meas : Measurable f_Ttilde)
    (hac : ∀ t y z, f_Ttilde (t, y, z) = 0 → f_T (t, y, z) = 0)
    (K_T Ksharp : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel K_T] [IsMarkovKernel Ksharp]
    (hK_T : ∀ yz, K_T yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, yz.1, yz.2))))
    (hKsharp : ∀ yz,
      Ksharp yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2))))
    (hint_pfx : Integrable (fun ω : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) ↦
      Real.log (pfxCIGROEVal f_T f_Ttilde (ω.2.2 0, ω.2.1, ω.1.1, ω.1.2)))
      (Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp))) :
    UnifIntegrable (fun B ω ↦ max (-Real.log (condExchGROEVal B
      (condExchProdDensity f_T f_Ttilde B)
      (@Fin.cons B (fun _ ↦ 𝓣) ω.2.1 (fun i : Fin B ↦ ω.2.2 i.val), ω.1))) 0) 1
      (Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)) := by
  let Q_can := Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)
  let W : ℕ → (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) → ℝ :=
    fun j ω ↦ f_T (ω.2.2 j, ω.1.1, ω.1.2) / f_Ttilde (ω.2.2 j, ω.1.1, ω.1.2)
  obtain ⟨hW_int, hident⟩ := integrable_likRatio_resample (Q_YZ := Q_YZ) (ν := ν)
    hf1_nn hf2_nn hf1_meas hf2_meas hac K_T Ksharp hK_T hKsharp
  have hUI_avg := (uniformIntegrable_average_real le_rfl
    (uniformIntegrable_identDistrib (hW_int 0) hident)).unifIntegrable
  let A_seq : ℕ → (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) → ℝ :=
    fun B ω ↦ (1 / (B + 1 : ℝ)) * ∑ j ∈ Finset.range B, W j ω
  have hW_meas : ∀ i, Measurable (W i) := fun i ↦
    (hf1_meas.comp (((measurable_pi_apply i).comp measurable_snd.snd).prodMk measurable_fst)).div
      (hf2_meas.comp (((measurable_pi_apply i).comp measurable_snd.snd).prodMk measurable_fst))
  have hA_meas : ∀ B, AEStronglyMeasurable (A_seq B) Q_can := fun B ↦
    (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hW_meas j)).aestronglyMeasurable
  have hUI_A : UnifIntegrable A_seq 1 Q_can := hUI_avg.ae_mono hA_meas fun B ↦
    Eventually.of_forall fun ω ↦ by
      have hS_nn : 0 ≤ ∑ j ∈ Finset.range B, W j ω :=
        Finset.sum_nonneg fun j _ ↦ div_nonneg (hf1_nn _) (hf2_nn _)
      have hA_nn : 0 ≤ A_seq B ω := mul_nonneg (by positivity) hS_nn
      have havg_nn : 0 ≤ (∑ j ∈ Finset.range B, W j ω) / (B : ℝ) :=
        div_nonneg hS_nn (Nat.cast_nonneg B)
      have hgoal : ((∑ i ∈ Finset.range B, W i) /
          (B : ((𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣)) → ℝ)) ω =
          (∑ j ∈ Finset.range B, W j ω) / (B : ℝ) := by simp
      dsimp only
      rw [Real.eNorm_of_nonneg hA_nn, hgoal, Real.eNorm_of_nonneg havg_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases eq_or_ne B 0 with rfl | hB
      · simp [A_seq]
      · simp only [A_seq, one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left hS_nn (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB))
          (by linarith)
  let c_fun : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) → ℝ := fun ω ↦
    |Real.log (pfxCIGROEVal f_T f_Ttilde (ω.2.2 0, ω.2.1, ω.1.1, ω.1.2))| + Real.log 2
  have hc_memLp : MemLp c_fun 1 Q_can :=
    memLp_one_iff_integrable.mpr (hint_pfx.abs.add (integrable_const (Real.log 2)))
  have hUI_sum :=
    (uniformIntegrable_const le_rfl ENNReal.one_ne_top hc_memLp).unifIntegrable.add hUI_A
  have hG_meas : ∀ B, AEStronglyMeasurable (fun ω ↦ max (-Real.log (condExchGROEVal B
      (condExchProdDensity f_T f_Ttilde B) (condExchProj B ω))) 0) Q_can := fun B ↦
    ((Real.measurable_log.comp ((measurable_condExchGROEVal_prod hf1_meas hf2_meas B).comp
      (measurable_condExchProj B))).neg.max measurable_const).aestronglyMeasurable
  have hrew : (fun B ω ↦ max (-Real.log (condExchGROEVal B
      (condExchProdDensity f_T f_Ttilde B)
      (@Fin.cons B (fun _ ↦ 𝓣) ω.2.1 (fun i : Fin B ↦ ω.2.2 i.val), ω.1))) 0) =
      fun B ω ↦ max (-Real.log (condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)
        (condExchProj B ω))) 0 := by
    ext B ω; rw [condExchProj_def]
  rw [hrew]
  refine hUI_sum.ae_mono hG_meas fun B ↦ ?_
  filter_upwards [ae_neg_part_condExch_le (Q_YZ := Q_YZ) (ν := ν) hf1_nn hf2_nn hf1_meas hf2_meas
    hac K_T Ksharp hK_T hKsharp B] with ω hω
  have hG_nn : 0 ≤ max (-Real.log (condExchGROEVal B
      (condExchProdDensity f_T f_Ttilde B) (condExchProj B ω))) 0 := le_max_right _ _
  have hRHS_nn : 0 ≤ (c_fun + A_seq B) ω := add_nonneg (add_nonneg (abs_nonneg _)
    (Real.log_nonneg (by norm_num))) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      div_nonneg (hf1_nn _) (hf2_nn _)))
  rw [Real.eNorm_of_nonneg hG_nn]
  change _ ≤ ‖(c_fun + A_seq B) ω‖ₑ
  rw [Real.eNorm_of_nonneg hRHS_nn]
  exact ENNReal.ofReal_le_ofReal hω

private lemma eq_max_zero_sub_max_neg_zero (x : ℝ) : x = max x 0 - max (-x) 0 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]

private lemma tendsto_integral_of_unifIntegrable_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ) (hf_int : ∀ n, Integrable (f n) μ)
    (hg_int : Integrable g μ) (hUI : UnifIntegrable f 1 μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hf_meas
    (memLp_one_iff_integrable.mpr hg_int) hUI hae
  have htoReal : Tendsto (fun n ↦ (eLpNorm (f n - g) 1 μ).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1
    rw [ENNReal.toReal_zero] at h
    exact h
  rw [Metric.tendsto_atTop] at htoReal ⊢
  intro ε hε; obtain ⟨N, hN⟩ := htoReal ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (hf_int n) hg_int]
  have hsub : Integrable (f n - g) μ := (hf_int n).sub hg_int
  have hnorm_eq : ∫ x, ‖(f n - g) x‖ ∂μ = (eLpNorm (f n - g) 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hsub.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
        hsub.norm.aestronglyMeasurable]
    congr 1; exact lintegral_congr fun x ↦ ofReal_norm _
  have hle : |∫ x, (f n - g) x ∂μ| ≤ (eLpNorm (f n - g) 1 μ).toReal :=
    abs_integral_le_integral_abs.trans (by simpa only [Real.norm_eq_abs] using hnorm_eq.le)
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hlt
  exact hle.trans_lt hlt

private lemma eventually_lt_integral_of_ae_tendsto_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf_meas : ∀ n, Measurable (f n)) (hf_nn : ∀ n x, 0 ≤ f n x)
    (hf_int : ∀ n, Integrable (f n) μ) (hg_int : Integrable g μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∫ x, g x ∂μ - ε < ∫ x, f n x ∂μ := by
  let L : ℝ := ∫ x, g x ∂μ
  by_cases hL0 : L < ε
  · exact Eventually.of_forall fun n ↦
      lt_of_lt_of_le (sub_neg.mpr hL0) (integral_nonneg (hf_nn n))
  · push Not at hL0
    have hfat := lintegral_liminf_le (μ := μ) (u := (atTop : Filter ℕ))
      fun n ↦ (hf_meas n).ennreal_ofReal
    have hliminf_ae : (fun x ↦ atTop.liminf fun n ↦ ENNReal.ofReal (f n x)) =ᵐ[μ]
        fun x ↦ ENNReal.ofReal (g x) := by
      filter_upwards [hae] with x hx
      exact ((ENNReal.continuous_ofReal.tendsto (g x)).comp hx).liminf_eq
    rw [lintegral_congr_ae hliminf_ae,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (hae.mono fun _ hx ↦
        ge_of_tendsto hx (Eventually.of_forall fun n ↦ hf_nn n _))] at hfat
    have hlt : ENNReal.ofReal (L - ε) < ENNReal.ofReal L :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hev := Filter.eventually_lt_of_lt_liminf (hlt.trans_le hfat)
    filter_upwards [hev] with n hn
    rwa [← ofReal_integral_eq_lintegral_ofReal (hf_int n) (Eventually.of_forall (hf_nn n)),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sub_nonneg.mpr hL0)] at hn

/-- **Proposition `prop:cond_exch_e_power_seq` (`L2298-2307`)**: whenever the expected conditional
KL divergence is finite, the e-power of `condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)`
converges to `∫ yz, (klDiv (K_T yz) (Ksharp yz)).toReal ∂Q_YZ` as `B → ∞`. -/
theorem tendsto_realEPower_condExchGRO_pfxCI {Ω 𝓣 𝓨 𝓩 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓣] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {ν : Measure 𝓣}
    {f_T f_Ttilde : 𝓣 × 𝓨 × 𝓩 → ℝ}
    (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : Measurable f_T) (hf2_meas : Measurable f_Ttilde)
    (hac : ∀ t y z, f_Ttilde (t, y, z) = 0 → f_T (t, y, z) = 0)
    (K_T Ksharp : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel K_T] [IsMarkovKernel Ksharp]
    (hK_T : ∀ yz, K_T yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, yz.1, yz.2))))
    (hKsharp : ∀ yz,
      Ksharp yz = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, yz.1, yz.2))))
    {T : Ω → 𝓣} {Ttilde : ℕ → Ω → 𝓣} {Y : Ω → 𝓨} {Z : Ω → 𝓩}
    (hT : Measurable T) (hTtilde : ∀ i, Measurable (Ttilde i))
    (hY : Measurable Y) (hZ : Measurable Z)
    (hjoint : Q.map (fun ω ↦ ((Y ω, Z ω), (T ω, fun i ↦ Ttilde i ω))) =
      (Q.map (fun ω ↦ (Y ω, Z ω))) ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp))
    (hkl_fin : ∀ᵐ yz ∂(Q.map (fun ω ↦ (Y ω, Z ω))), klDiv (K_T yz) (Ksharp yz) ≠ ∞)
    (hkl_int : Integrable (fun yz ↦ (klDiv (K_T yz) (Ksharp yz)).toReal)
      (Q.map (fun ω ↦ (Y ω, Z ω)))) :
    Tendsto (fun B ↦ realEPower Q (fun ω ↦ condExchGROEVal B
      (condExchProdDensity f_T f_Ttilde B)
      (Fin.cons (T ω) (fun i : Fin B ↦ Ttilde i ω), (Y ω, Z ω)))) atTop
      (𝓝 (∫ yz, (klDiv (K_T yz) (Ksharp yz)).toReal ∂(Q.map (fun ω ↦ (Y ω, Z ω))))) := by
  let Q_YZ := Q.map (fun ω ↦ (Y ω, Z ω))
  have hQ_YZ : IsProbabilityMeasure Q_YZ :=
    ⟨by rw [Measure.map_apply (hY.prodMk hZ) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let Q_can := Q_YZ ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)
  let Ψ : Ω → (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) := fun ω ↦ ((Y ω, Z ω), (T ω, fun i ↦ Ttilde i ω))
  have hΨ : Measurable Ψ := (hY.prodMk hZ).prodMk (hT.prodMk (Measurable.of_eval hTtilde))
  have hE_B_meas := fun B ↦ measurable_condExchGROEVal_prod hf1_meas hf2_meas B
  have hreal_eq : ∀ B, realEPower Q (fun ω ↦ condExchGROEVal B
      (condExchProdDensity f_T f_Ttilde B)
      (Fin.cons (T ω) (fun i : Fin B ↦ Ttilde i ω), (Y ω, Z ω))) =
      realEPower Q_can (fun x ↦ condExchGROEVal B
        (condExchProdDensity f_T f_Ttilde B) (condExchProj B x)) := fun B ↦ by
    have hcomp : (fun ω ↦ Real.log (condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)
        (Fin.cons (T ω) (fun i : Fin B ↦ Ttilde i ω), (Y ω, Z ω)))) =
        fun ω ↦ (fun x ↦ Real.log (condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)
          (condExchProj B x))) (Ψ ω) := by
      ext ω; simp only [Ψ, condExchProj_apply]
    dsimp only [Q_can, Q_YZ]; rw [realEPower_def, realEPower_def, hcomp]
    have him := integral_map (μ := Q)
      (f := fun x ↦ Real.log (condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)
        (condExchProj B x)))
      hΨ.aemeasurable (Real.measurable_log.comp
        ((hE_B_meas B).comp (measurable_condExchProj B))).aestronglyMeasurable
    rw [← him, hjoint]
  simp_rw [hreal_eq]
  have hint_pfx := integrable_log_pfxCI_of_integrable_klDiv (Q_YZ := Q_YZ)
    hf1_nn hf2_nn hf1_meas hf2_meas hac K_T Ksharp hK_T hKsharp hkl_fin hkl_int
  rw [← realEPower_pfxCI_eq_integral_klDiv hf1_nn hf2_nn hf1_meas hf2_meas hac
    K_T Ksharp hK_T hKsharp hint_pfx]
  let E_B : ℕ → (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) → ℝ :=
    fun B x ↦ condExchGROEVal B (condExchProdDensity f_T f_Ttilde B) (condExchProj B x)
  let E_inf : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) → ℝ :=
    fun x ↦ pfxCIGROEVal f_T f_Ttilde (x.2.2 0, x.2.1, x.1.1, x.1.2)
  let g_B : ℕ → _ → ℝ := fun B x ↦ Real.log (E_B B x)
  let g_inf : _ → ℝ := fun x ↦ Real.log (E_inf x)
  have hg_B_meas : ∀ B, Measurable (g_B B) := fun B ↦
    Real.measurable_log.comp ((hE_B_meas B).comp (measurable_condExchProj B))
  have hpos_can := ae_pos_canonical (Q_YZ := Q_YZ) (ν := ν) hf2_nn hf1_meas hf2_meas hac K_T
    Ksharp hK_T hKsharp
  have hae_log : ∀ᵐ x ∂Q_can, Tendsto (fun B ↦ g_B B x) atTop (𝓝 (g_inf x)) := by
    filter_upwards [ae_tendsto_condExchGROEVal_pfxCIGRO_canonical (Q_YZ := Q_YZ) (ν := ν)
      hf1_nn hf2_nn hf1_meas hf2_meas hac K_T Ksharp hK_T hKsharp, hpos_can] with x hx hω
    have hpfx_pos : 0 < E_inf x := by
      dsimp only [E_inf]; rw [pfxCIGROEVal_apply]; exact div_pos hω.1 hω.2.1
    exact (Real.continuousAt_log hpfx_pos.ne').tendsto.comp hx
  have hgp_int : ∀ B, Integrable (fun x ↦ max (g_B B x) 0) Q_can := fun B ↦ by
    refine Integrable.of_bound ((hg_B_meas B).max measurable_const).aestronglyMeasurable
      (max (Real.log (B + 1 : ℝ)) 0) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    have hEB_nn : 0 ≤ E_B B x := by
      dsimp only [E_B]; rw [condExchGROEVal_def]
      exact div_nonneg (condExchProdDensity_nonneg hf1_nn hf2_nn B _)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
          condExchProdDensity_nonneg hf1_nn hf2_nn B _))
    rcases eq_or_lt_of_le hEB_nn with h0 | hpos
    · have hlog0 : g_B B x = 0 := by dsimp only [g_B]; rw [← h0, Real.log_zero]
      exact (max_eq_right (le_of_eq hlog0)).trans_le (le_max_right _ _)
    · exact max_le ((Real.log_le_log hpos
        (condExchGROEVal_prod_le_succ hf1_nn hf2_nn B (condExchProj B x))).trans
          (le_max_left _ _)) (le_max_right _ _)
  obtain ⟨hW_int, _⟩ := integrable_likRatio_resample (Q_YZ := Q_YZ) (ν := ν)
    hf1_nn hf2_nn hf1_meas hf2_meas hac K_T Ksharp hK_T hKsharp
  have hgn_int : ∀ B, Integrable (fun x ↦ max (-g_B B x) 0) Q_can := fun B ↦ by
    have hmaj_int : Integrable (fun ω : (𝓨 × 𝓩) × 𝓣 × (ℕ → 𝓣) ↦
        |Real.log (pfxCIGROEVal f_T f_Ttilde (ω.2.2 0, ω.2.1, ω.1.1, ω.1.2))| + Real.log 2 +
          (1 / (B + 1 : ℝ)) * ∑ j ∈ Finset.range B,
            f_T (ω.2.2 j, ω.1.1, ω.1.2) / f_Ttilde (ω.2.2 j, ω.1.1, ω.1.2)) Q_can :=
      (hint_pfx.abs.add (integrable_const (Real.log 2))).add
        ((MeasureTheory.integrable_finsetSum _ fun j _ ↦ hW_int j).const_mul _)
    refine hmaj_int.mono' ((hg_B_meas B).neg.max measurable_const).aestronglyMeasurable ?_
    filter_upwards [ae_neg_part_condExch_le (Q_YZ := Q_YZ) (ν := ν) hf1_nn hf2_nn hf1_meas
      hf2_meas hac K_T Ksharp hK_T hKsharp B] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]; exact hω
  have hg_B_int : ∀ B, Integrable (g_B B) Q_can := fun B ↦ by
    have hsplit : g_B B = fun x ↦ max (g_B B x) 0 - max (-g_B B x) 0 :=
      funext fun x ↦ eq_max_zero_sub_max_neg_zero (g_B B x)
    rw [hsplit]; exact (hgp_int B).sub (hgn_int B)
  have hup_le : ∀ B, realEPower Q_can (E_B B) ≤ realEPower Q_can E_inf := fun B ↦ by
    have he := ePower_condExchGRO_le_pfxCI (Q_YZ := Q_YZ) hf1_nn hf2_nn hf1_meas hf2_meas hac
      K_T Ksharp hK_T hKsharp hint_pfx B
    have hpos_B : ∀ᵐ x ∂Q_can, 0 < E_B B x := by
      filter_upwards [hpos_can] with ω hω
      dsimp only [E_B]; rw [condExchProj_def, condExchGROEVal_apply]
      have hnum : 0 < condExchProdDensity f_T f_Ttilde B
          (@Fin.cons B (fun _ ↦ 𝓣) ω.2.1 (fun i : Fin B ↦ ω.2.2 i.val), ω.1) := by
        rw [condExchProdDensity_apply, Fin.cons_zero]
        exact mul_pos hω.1
          (Finset.prod_pos fun i _ ↦ by simpa only [Fin.cons_succ] using hω.2.2 i)
      refine div_pos hnum (mul_pos (by positivity) (hnum.trans_le ?_))
      simpa only [Equiv.Perm.coe_one, Function.comp_id] using Finset.single_le_sum
        (fun (σ : Equiv.Perm (Fin (B + 1))) _ ↦ condExchProdDensity_nonneg hf1_nn hf2_nn B
          ((@Fin.cons B (fun _ ↦ 𝓣) ω.2.1 (fun i : Fin B ↦ ω.2.2 i.val)) ∘ σ, ω.1))
        (Finset.mem_univ (1 : Equiv.Perm (Fin (B + 1))))
    have hpos_p : ∀ᵐ x ∂Q_can, 0 < E_inf x := by
      filter_upwards [hpos_can] with x hω
      dsimp only [E_inf]; rw [pfxCIGROEVal_apply]; exact div_pos hω.1 hω.2.1
    have hE_B_rew : (fun ω ↦ condExchGROEVal B (condExchProdDensity f_T f_Ttilde B)
        (@Fin.cons B (fun _ ↦ 𝓣) ω.2.1 (fun i : Fin B ↦ ω.2.2 i.val), ω.1)) = E_B B :=
      funext fun ω ↦ by dsimp only [E_B]; rw [condExchProj_def]
    rw [hE_B_rew] at he
    change ePower Q_can (E_B B) ≤ ePower Q_can E_inf at he
    rw [ePower_eq_coe_realEPower hpos_B (hg_B_int B), ePower_eq_coe_realEPower hpos_p hint_pfx,
      EReal.coe_le_coe_iff] at he
    exact he
  have hUI_neg : UnifIntegrable (fun B x ↦ max (-g_B B x) 0) 1 Q_can := by
    have h := uniformIntegrable_condExch_neg_part (Q_YZ := Q_YZ) (ν := ν)
      hf1_nn hf2_nn hf1_meas hf2_meas hac K_T Ksharp hK_T hKsharp hint_pfx
    have hfun : (fun B ω ↦ max (-Real.log (condExchGROEVal B
        (condExchProdDensity f_T f_Ttilde B)
        (@Fin.cons B (fun _ ↦ 𝓣) ω.2.1 (fun i : Fin B ↦ ω.2.2 i.val), ω.1))) 0) =
        fun B x ↦ max (-g_B B x) 0 := by
      ext B x; dsimp only [g_B, E_B]; rw [condExchProj_def]
    rwa [hfun] at h
  have hgn_tendsto := tendsto_integral_of_unifIntegrable_ae (f := fun B x ↦ max (-g_B B x) 0)
    (fun B ↦ ((hg_B_meas B).neg.max measurable_const).aestronglyMeasurable) hgn_int
    hint_pfx.neg_part hUI_neg (hae_log.mono fun _ hx ↦ hx.neg.max tendsto_const_nhds)
  have hgp_fatou : ∀ ε > 0, ∀ᶠ B in atTop,
      ∫ x, max (g_inf x) 0 ∂Q_can - ε < ∫ x, max (g_B B x) 0 ∂Q_can := fun ε hε ↦
    eventually_lt_integral_of_ae_tendsto_nonneg (fun B ↦ (hg_B_meas B).max measurable_const)
      (fun _ _ ↦ le_max_right _ _) hgp_int hint_pfx.pos_part
      (hae_log.mono fun _ hx ↦ hx.max tendsto_const_nhds) hε
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hgn_ev := hgn_tendsto.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hgp_fatou (ε / 2) (half_pos hε)).and hgn_ev)
  refine ⟨N, fun B hB ↦ ?_⟩
  obtain ⟨hgp_B, hgn_B⟩ := hN B hB
  have hsplit_B : realEPower Q_can (E_B B) =
      ∫ x, max (g_B B x) 0 ∂Q_can - ∫ x, max (-g_B B x) 0 ∂Q_can := by
    rw [realEPower_def, ← integral_sub (hgp_int B) (hgn_int B)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦
      eq_max_zero_sub_max_neg_zero (g_B B x))
  have hsplit_inf : realEPower Q_can E_inf =
      ∫ x, max (g_inf x) 0 ∂Q_can - ∫ x, max (-g_inf x) 0 ∂Q_can := by
    rw [realEPower_def, ← integral_sub hint_pfx.pos_part hint_pfx.neg_part]
    exact integral_congr_ae (Eventually.of_forall fun x ↦
      eq_max_zero_sub_max_neg_zero (g_inf x))
  have hup := hup_le B
  dsimp only [Q_can, E_B, E_inf, g_B, g_inf] at hsplit_B hsplit_inf hgp_B hgn_B hup
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end CondExchEPowerSeq

end Papers.arxiv_2610_11388
