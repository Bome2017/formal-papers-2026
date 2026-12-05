module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc de Montella, Sebastian Sager,
   "Adjoint-Compatible Surrogates of the Expected Information Gain for Optimal Experimental
   Design", arXiv:2603.26431 (arXiv:2603.26431v3), https://arxiv.org/abs/2603.26431. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import Mathlib.Probability.Kernel.Posterior
public import Papers.arxiv_2603_26431.ObservationModel

import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Expected Information Gain and Exact Multi-Stage Chain-Rule Decompositions

This module formalizes the Bayesian expected information gain (EIG) objective, its forward
predictive and posterior-to-prior Kullback–Leibler divergence representations, general conditional
mutual information with two-order chain rules, trajectory-level conditional mutual information
increments under conditional independence, exact $M$-stage telescoping decompositions, and
zero-weight stage vanishing on relaxed cemetery channels (`arXiv:2603.26431v3`), under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.26431».eigObjective`, `Papers.«arxiv-2603.26431».eigObjectiveReal`:
  extended-real and real-valued expected information gain $J_{\mathrm{EIG}}(\pi_0, \kappa)$, with
  data-processing monotonicity, measurable-equivalence invariance, forward predictive KL
  expectation, and posterior-to-prior KL expectation formulas.
* `Papers.«arxiv-2603.26431».condMutualInfo`: conditional mutual information $I(X; Y \mid Z)$ of a
  joint distribution via standard Borel disintegration, with two-variable chain rules in both
  conditioning orders and posterior-channel factorization under conditional independence.
* `Papers.«arxiv-2603.26431».stageCondMI`, `Papers.«arxiv-2603.26431».stageCondMIReal`:
  stage-$i$ conditional mutual information increments $I(\Theta; Y_i \mid Y_{1:i-1})$, direct
  trajectory-level identification `condMutualInfo_trajObsKernel_eq_stageCondMI`, posterior
  predictive KL increment identity, exact $M$-stage chain rules, and vanishing at zero sensor
  weights.

## Source correspondence

* Section 2.2 (`sections/general_settings.tex`): expected information gain $J_{\mathrm{EIG}}$ as
  mutual information $I(\theta; y \mid w, u)$, predictive-to-marginal KL expectation, and expected
  posterior-to-prior KL divergence.
* Section 3.1 (`sections/eig_approximations.tex`, eqs. (7)–(9)): $M$-stage chain-rule
  decomposition of $J_{\mathrm{EIG}}$, trajectory-level conditional mutual information increment
  and posterior-predictive KL increment formula under conditional independence, and zero-weight
  stage vanishing.
-/

public section

open Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_26431

/-! ### Section 1: Expected information gain and exact chain-rule decompositions -/

section EIGAndChainRule

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma mutualInfo_map_prodCongr {α α' β β' : Type*}
    [MeasurableSpace α] [MeasurableSpace α'] [MeasurableSpace β] [MeasurableSpace β']
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (e₁ : α ≃ᵐ α') (e₂ : β ≃ᵐ β') :
    mutualInfo (ρ.map (e₁.prodCongr e₂)) = mutualInfo ρ := by
  have hfst : (ρ.map (e₁.prodCongr e₂)).fst = ρ.fst.map e₁ := by
    rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst (e₁.prodCongr e₂).measurable,
      Measure.map_map e₁.measurable measurable_fst]; rfl
  have hsnd : (ρ.map (e₁.prodCongr e₂)).snd = ρ.snd.map e₂ := by
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd (e₁.prodCongr e₂).measurable,
      Measure.map_map e₂.measurable measurable_snd]; rfl
  have hprod : (ρ.fst.map e₁).prod (ρ.snd.map e₂) =
      (ρ.fst.prod ρ.snd).map (e₁.prodCongr e₂) := by
    have hcoe : (⇑(e₁.prodCongr e₂) : α × β → α' × β') = Prod.map e₁ e₂ := by
      ext ⟨a, b⟩ <;> rfl
    rw [hcoe, Measure.map_prod_map ρ.fst ρ.snd e₁.measurable e₂.measurable]
  rw [mutualInfo_def, mutualInfo_def, hfst, hsnd, hprod]
  exact klDiv_map_measurableEquiv ρ (ρ.fst.prod ρ.snd) (e₁.prodCongr e₂)

theorem channelMutualInfo_map_measurableEquiv {Θ Ω Ω' : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] [MeasurableSpace Ω']
    (π₀ : Measure Θ) (κ : Kernel Θ Ω) [IsProbabilityMeasure π₀] [IsMarkovKernel κ] (e : Ω ≃ᵐ Ω') :
    channelMutualInfo π₀ (κ.map e) = channelMutualInfo π₀ κ := by
  have hmap : π₀ ⊗ₘ (κ.map e) = (π₀ ⊗ₘ κ).map ((MeasurableEquiv.refl Θ).prodCongr e) := by
    rw [Measure.compProd_map e.measurable]; rfl
  rw [channelMutualInfo_def, channelMutualInfo_def, hmap]
  exact mutualInfo_map_prodCongr (π₀ ⊗ₘ κ) (MeasurableEquiv.refl Θ) e

/-- Extended-real **expected information gain (EIG)** $J_{\mathrm{EIG}} = I(\Theta; Y)$. -/
noncomputable def eigObjective {Θ Ω_Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_Y]
    (π₀ : Measure Θ) (κ : Kernel Θ Ω_Y) : ℝ≥0∞ := channelMutualInfo π₀ κ
theorem eigObjective_def {Θ Ω_Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_Y]
    (π₀ : Measure Θ) (κ : Kernel Θ Ω_Y) : eigObjective π₀ κ = channelMutualInfo π₀ κ := by rfl

/-- Real-valued **expected information gain (EIG)** `(eigObjective π₀ κ).toReal`. -/
noncomputable def eigObjectiveReal {Θ Ω_Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_Y]
    (π₀ : Measure Θ) (κ : Kernel Θ Ω_Y) : ℝ := (eigObjective π₀ κ).toReal
theorem eigObjectiveReal_def {Θ Ω_Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_Y]
    (π₀ : Measure Θ) (κ : Kernel Θ Ω_Y) :
    eigObjectiveReal π₀ κ = (eigObjective π₀ κ).toReal := by rfl
theorem eigObjectiveReal_nonneg {Θ Ω_Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_Y]
    (π₀ : Measure Θ) (κ : Kernel Θ Ω_Y) : 0 ≤ eigObjectiveReal π₀ κ := ENNReal.toReal_nonneg

theorem eigObjective_map_le {Θ Ω₁ Ω₂ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (π₀ : Measure Θ) (κ : Kernel Θ Ω₁)
    [IsProbabilityMeasure π₀] [IsMarkovKernel κ] {f : Ω₁ → Ω₂} (hf : Measurable f) :
    eigObjective π₀ (κ.map f) ≤ eigObjective π₀ κ := by
  rw [eigObjective_def, eigObjective_def, channelMutualInfo_def, channelMutualInfo_def,
    Measure.compProd_map hf]
  exact mutualInfo_map_prodMap_le (π₀ ⊗ₘ κ) measurable_id hf

theorem eigObjective_map_measurableEquiv {Θ Ω₁ Ω₂ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (π₀ : Measure Θ) (κ : Kernel Θ Ω₁)
    [IsProbabilityMeasure π₀] [IsMarkovKernel κ] (e : Ω₁ ≃ᵐ Ω₂) :
    eigObjective π₀ (κ.map e) = eigObjective π₀ κ :=
  channelMutualInfo_map_measurableEquiv π₀ κ e

@[simp, grind =]
theorem eigObjective_const {Θ Ω_Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_Y]
    (π₀ : Measure Θ) (ν : Measure Ω_Y) [IsProbabilityMeasure π₀] [IsProbabilityMeasure ν] :
    eigObjective π₀ (Kernel.const Θ ν) = 0 := channelMutualInfo_const π₀ ν

/-- **Forward predictive KL representation of EIG**. -/
theorem eigObjective_eq_lintegral_klDiv_predictive {Θ Ω_Y : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω_Y] [MeasurableSpace.CountableOrCountablyGenerated Θ Ω_Y]
    (π₀ : Measure Θ) (κ : Kernel Θ Ω_Y) [IsProbabilityMeasure π₀] [IsMarkovKernel κ] :
    eigObjective π₀ κ = ∫⁻ θ, klDiv (κ θ) (κ ∘ₘ π₀) ∂π₀ :=
  channelMutualInfo_eq_lintegral_klDiv π₀ κ

/-- **Posterior-to-prior KL representation of EIG** for standard Borel $\Theta$. -/
theorem eigObjective_eq_lintegral_klDiv_posterior {Θ Ω_Y : Type*} [MeasurableSpace Θ]
    [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace Ω_Y]
    (π₀ : Measure Θ) (κ : Kernel Θ Ω_Y) [IsProbabilityMeasure π₀] [IsMarkovKernel κ] :
    eigObjective π₀ κ = ∫⁻ y, klDiv ((κ†π₀) y) π₀ ∂(κ ∘ₘ π₀) := by
  calc eigObjective π₀ κ
    _ = mutualInfo (π₀ ⊗ₘ κ) := by rw [eigObjective_def, channelMutualInfo_def]
    _ = mutualInfo ((π₀ ⊗ₘ κ).map Prod.swap) := (mutualInfo_swap (π₀ ⊗ₘ κ)).symm
    _ = mutualInfo ((κ ∘ₘ π₀) ⊗ₘ (κ†π₀)) := by rw [compProd_posterior_eq_map_swap]
    _ = channelMutualInfo (κ ∘ₘ π₀) (κ†π₀) := (channelMutualInfo_def _ _).symm
    _ = ∫⁻ y, klDiv ((κ†π₀) y) ((κ†π₀) ∘ₘ (κ ∘ₘ π₀)) ∂(κ ∘ₘ π₀) :=
        channelMutualInfo_eq_lintegral_klDiv (κ ∘ₘ π₀) (κ†π₀)
    _ = ∫⁻ y, klDiv ((κ†π₀) y) π₀ ∂(κ ∘ₘ π₀) := by simp only [posterior_comp_self]

/-- Real-valued posterior-to-prior KL expectation formula for `eigObjectiveReal` when finite. -/
theorem eigObjectiveReal_eq_integral_toReal_klDiv_posterior {Θ Ω_Y : Type*} [MeasurableSpace Θ]
    [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace Ω_Y]
    (π₀ : Measure Θ) (κ : Kernel Θ Ω_Y) [IsProbabilityMeasure π₀] [IsMarkovKernel κ]
    (hfin : eigObjective π₀ κ ≠ ∞) :
    eigObjectiveReal π₀ κ = ∫ y, (klDiv ((κ†π₀) y) π₀).toReal ∂(κ ∘ₘ π₀) := by
  have hmeas : Measurable fun y ↦ klDiv ((κ†π₀) y) π₀ := by
    simpa only [Kernel.const_apply] using Kernel.measurable_klDiv (κ†π₀) (Kernel.const Ω_Y π₀)
  have hlint : (∫⁻ y, klDiv ((κ†π₀) y) π₀ ∂(κ ∘ₘ π₀)) ≠ ∞ := by
    rwa [← eigObjective_eq_lintegral_klDiv_posterior]
  rw [eigObjectiveReal_def, eigObjective_eq_lintegral_klDiv_posterior,
    integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hlint)]

/-- Conditional mutual information $I(X; Y \mid Z)$ of a joint law $\sigma$. -/
noncomputable def condMutualInfo {γ α β : Type*} [MeasurableSpace γ] [MeasurableSpace α]
    [MeasurableSpace β] [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty α] [Nonempty β]
    (σ : Measure (γ × (α × β))) [IsFiniteMeasure σ] : ℝ≥0∞ :=
  ∫⁻ z, mutualInfo (σ.condKernel z) ∂σ.fst
theorem condMutualInfo_def {γ α β : Type*} [MeasurableSpace γ] [MeasurableSpace α]
    [MeasurableSpace β] [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty α] [Nonempty β]
    (σ : Measure (γ × (α × β))) [IsFiniteMeasure σ] :
    condMutualInfo σ = ∫⁻ z, mutualInfo (σ.condKernel z) ∂σ.fst := by rfl

/-- **General two-variable chain rule**: $I(X; (Z, Y)) = I(X; Z) + I(X; Y \mid Z)$. -/
theorem mutualInfo_prod_right_eq_add_condMutualInfo {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty α] [Nonempty β]
    (ρ : Measure (α × (γ × β))) [IsProbabilityMeasure ρ] :
    mutualInfo ρ =
      mutualInfo (ρ.map (fun p ↦ (p.1, p.2.1))) +
        condMutualInfo (ρ.map (fun p ↦ (p.2.1, (p.1, p.2.2)))) := by
  let e : (α × (γ × β)) ≃ᵐ (γ × (α × β)) :=
    (MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm (α := α) (β := γ)).prodCongr (MeasurableEquiv.refl β))).trans
      MeasurableEquiv.prodAssoc
  have he_apply : (⇑e : α × (γ × β) → γ × (α × β)) = fun p ↦ (p.2.1, (p.1, p.2.2)) := by
    ext ⟨a, z, b⟩ <;> rfl
  let σ : Measure (γ × (α × β)) := ρ.map e
  have hσ_fst : σ.fst = ρ.snd.fst := by
    rw [Measure.fst, Measure.snd, Measure.fst,
      Measure.map_map measurable_fst e.measurable, Measure.map_map measurable_fst measurable_snd]
    rfl
  have hXZ_eq : ρ.map (fun p ↦ (p.1, p.2.1)) =
      (σ.map (Prod.map id Prod.fst)).map Prod.swap := by
    rw [Measure.map_map measurable_swap (measurable_id.prodMap measurable_fst),
      Measure.map_map (measurable_swap.comp (measurable_id.prodMap measurable_fst)) e.measurable]
    rfl
  let ν : Measure (γ × (α × β)) := (ρ.fst.prod ρ.snd).map e
  have hMI_ρ : mutualInfo ρ = klDiv σ ν := by
    rw [mutualInfo_def]; exact (klDiv_map_measurableEquiv ρ (ρ.fst.prod ρ.snd) e).symm
  have hν_disint : ν = σ.fst ⊗ₘ Kernel.prod (Kernel.const γ ρ.fst) ρ.snd.condKernel := by
    have h1 : ρ.fst.prod ρ.snd = ρ.fst.prod (ρ.snd.fst ⊗ₘ ρ.snd.condKernel) := by
      rw [Measure.disintegrate ρ.snd ρ.snd.condKernel]
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    change ∫⁻ x, f x ∂((ρ.fst.prod ρ.snd).map e) = _
    rw [lintegral_map hf e.measurable, h1,
      lintegral_prod (fun p ↦ f (e p)) (hf.comp e.measurable).aemeasurable]
    have hinner : ∀ a : α, ∫⁻ zb, f (e (a, zb)) ∂(ρ.snd.fst ⊗ₘ ρ.snd.condKernel) =
        ∫⁻ z, ∫⁻ b, f (z, (a, b)) ∂(ρ.snd.condKernel z) ∂ρ.snd.fst := fun a ↦ by
      rw [Measure.lintegral_compProd (f := fun zb ↦ f (e (a, zb))) (by fun_prop)]; rfl
    simp_rw [hinner]
    have hmeas_inner : Measurable (uncurry fun (x : α) (z : γ) ↦
        ∫⁻ b, f (z, (x, b)) ∂(ρ.snd.condKernel z)) :=
      Measurable.lintegral_kernel_prod_right (κ := ρ.snd.condKernel.comap Prod.snd measurable_snd)
        (by fun_prop : Measurable (fun p : (α × γ) × β ↦ f (p.1.2, (p.1.1, p.2))))
    rw [lintegral_lintegral_swap hmeas_inner.aemeasurable, Measure.lintegral_compProd hf, hσ_fst]
    exact lintegral_congr fun z ↦ by
      rw [Kernel.prod_apply, Kernel.const_apply, lintegral_prod _ (by fun_prop)]
  have hkl_σν : klDiv σ ν =
      ∫⁻ z, klDiv (σ.condKernel z) (ρ.fst.prod (ρ.snd.condKernel z)) ∂σ.fst := by
    conv_lhs => rw [← σ.disintegrate σ.condKernel, hν_disint]
    rw [TauCeti.klDiv_compProd_right]
    exact lintegral_congr fun z ↦ by rw [Kernel.prod_apply, Kernel.const_apply]
  have hsnd_cond : ∀ᵐ z ∂σ.fst, (σ.condKernel z).snd = ρ.snd.condKernel z := by
    have hcomp : σ.fst ⊗ₘ (σ.condKernel.map Prod.snd) = σ.fst ⊗ₘ ρ.snd.condKernel := by
      rw [Measure.compProd_map measurable_snd, σ.disintegrate σ.condKernel]
      have hmap_snd : σ.map (Prod.map id Prod.snd) = ρ.snd := by
        rw [Measure.map_map (measurable_id.prodMap measurable_snd) e.measurable]; rfl
      rw [hmap_snd, hσ_fst, Measure.disintegrate ρ.snd ρ.snd.condKernel]
    filter_upwards [Kernel.ae_eq_of_compProd_eq hcomp] with z hz
    rwa [Kernel.map_apply _ measurable_snd] at hz
  have hfst_cond : σ.fst ⊗ₘ (σ.condKernel.map Prod.fst) = σ.map (Prod.map id Prod.fst) := by
    rw [Measure.compProd_map measurable_fst, σ.disintegrate σ.condKernel]
  have hMI_XZ : mutualInfo (ρ.map (fun p ↦ (p.1, p.2.1))) =
      ∫⁻ z, klDiv (σ.condKernel z).fst ρ.fst ∂σ.fst := by
    rw [hXZ_eq, mutualInfo_swap, mutualInfo_def]
    have hm1 : (σ.map (Prod.map id Prod.fst)).fst = σ.fst := by
      rw [Measure.fst, Measure.fst,
        Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst)]; rfl
    have hm2 : (σ.map (Prod.map id Prod.fst)).snd = ρ.fst := by
      rw [Measure.snd, Measure.fst,
        Measure.map_map measurable_snd (measurable_id.prodMap measurable_fst),
        Measure.map_map (measurable_snd.comp (measurable_id.prodMap measurable_fst)) e.measurable]
      rfl
    rw [hm1, hm2, ← hfst_cond, ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
    exact lintegral_congr fun z ↦ by rw [Kernel.map_apply _ measurable_fst, Kernel.const_apply]; rfl
  have hfib : ∀ᵐ z ∂σ.fst,
      klDiv (σ.condKernel z) (ρ.fst.prod (ρ.snd.condKernel z)) =
        klDiv (σ.condKernel z).fst ρ.fst + mutualInfo (σ.condKernel z) := by
    filter_upwards [hsnd_cond] with z hz
    rw [← hz, klDiv_prod_snd_eq_mutualInfo_add (σ.condKernel z) ρ.fst, add_comm]
  have hmeas_fst_kl : Measurable fun z ↦ klDiv (σ.condKernel z).fst ρ.fst := by
    have hm := Kernel.measurable_klDiv (σ.condKernel.map Prod.fst) (Kernel.const γ ρ.fst)
    have hfun : (fun z ↦ klDiv ((σ.condKernel.map Prod.fst) z) ((Kernel.const γ ρ.fst) z)) =
        fun z ↦ klDiv (σ.condKernel z).fst ρ.fst := by
      ext z; rw [Kernel.map_apply _ measurable_fst, Kernel.const_apply]; rfl
    rwa [hfun] at hm
  have hcond_eq : condMutualInfo (ρ.map (fun p ↦ (p.2.1, (p.1, p.2.2)))) = condMutualInfo σ := by
    change condMutualInfo (ρ.map (fun p ↦ (p.2.1, (p.1, p.2.2)))) = condMutualInfo (ρ.map e)
    rw [he_apply]
  rw [hMI_ρ, hkl_σν, lintegral_congr_ae hfib, lintegral_add_left hmeas_fst_kl,
    hMI_XZ, hcond_eq, condMutualInfo_def]

/-- **Reversed two-variable chain rule**: $I(X; (Y, Z)) = I(X; Z) + I(X; Y \mid Z)$. -/
theorem mutualInfo_prod_right_eq_snd_add_condMutualInfo {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty α] [Nonempty β]
    (ρ : Measure (α × (β × γ))) [IsProbabilityMeasure ρ] :
    mutualInfo ρ =
      mutualInfo (ρ.map (fun p ↦ (p.1, p.2.2))) +
        condMutualInfo (ρ.map (fun p ↦ (p.2.2, (p.1, p.2.1)))) := by
  let e : (α × (β × γ)) ≃ᵐ (α × (γ × β)) :=
    (MeasurableEquiv.refl α).prodCongr (MeasurableEquiv.prodComm (α := β) (β := γ))
  rw [(mutualInfo_map_prodCongr ρ (MeasurableEquiv.refl α) MeasurableEquiv.prodComm).symm,
    mutualInfo_prod_right_eq_add_condMutualInfo (ρ.map e)]
  have hm1 : (ρ.map e).map (fun p ↦ (p.1, p.2.1)) = ρ.map (fun p ↦ (p.1, p.2.2)) := by
    rw [Measure.map_map (by fun_prop) e.measurable]; rfl
  have hm2 : condMutualInfo ((ρ.map e).map (fun p ↦ (p.2.1, (p.1, p.2.2)))) =
      condMutualInfo (ρ.map (fun p ↦ (p.2.2, (p.1, p.2.1)))) := by
    congr 1; rw [Measure.map_map (by fun_prop) e.measurable]; rfl
  rw [hm1, hm2]

/-- **Two-order chain rule symmetry**:
$I(X; Y) + I(X; Z \mid Y) = I(X; Z) + I(X; Y \mid Z)$. -/
theorem mutualInfo_chainRule_comm {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [StandardBorelSpace α] [StandardBorelSpace β] [StandardBorelSpace γ]
    [Nonempty α] [Nonempty β] [Nonempty γ]
    (ρ : Measure (α × (β × γ))) [IsProbabilityMeasure ρ] :
    mutualInfo (ρ.map (fun p ↦ (p.1, p.2.1))) +
        condMutualInfo (ρ.map (fun p ↦ (p.2.1, (p.1, p.2.2)))) =
      mutualInfo (ρ.map (fun p ↦ (p.1, p.2.2))) +
        condMutualInfo (ρ.map (fun p ↦ (p.2.2, (p.1, p.2.1)))) := by
  rw [← mutualInfo_prod_right_eq_add_condMutualInfo ρ,
    ← mutualInfo_prod_right_eq_snd_add_condMutualInfo ρ]

/-- **Conditional mutual information under conditional independence (`κ_past ×ₖ κ_curr`)**:
$I(\Theta; Y \mid Z) = \int_Z I((\kappa_{\mathrm{past}}^\dagger \pi_0)(z), \kappa_{\mathrm{curr}})\,
d(\kappa_{\mathrm{past}} \circ_m \pi_0)(z)$. -/
theorem condMutualInfo_compProd_prod {Θ Z Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Z] [MeasurableSpace Y]
    [StandardBorelSpace Θ] [StandardBorelSpace Y] [Nonempty Θ] [Nonempty Y]
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ_past : Kernel Θ Z) [IsMarkovKernel κ_past]
    (κ_curr : Kernel Θ Y) [IsMarkovKernel κ_curr] :
    condMutualInfo ((π₀ ⊗ₘ (κ_past ×ₖ κ_curr)).map (fun p ↦ (p.2.1, (p.1, p.2.2)))) =
      ∫⁻ z, channelMutualInfo ((κ_past†π₀) z) κ_curr ∂(κ_past ∘ₘ π₀) := by
  set ρ_reorder : Measure (Z × (Θ × Y)) :=
    (π₀ ⊗ₘ (κ_past ×ₖ κ_curr)).map (fun p ↦ (p.2.1, (p.1, p.2.2)))
  have hm_reord : Measurable (fun p : Θ × (Z × Y) ↦ (p.2.1, (p.1, p.2.2))) := by fun_prop
  have hfst_reorder : ρ_reorder.fst = κ_past ∘ₘ π₀ := by
    calc ρ_reorder.fst
      _ = ((κ_past ×ₖ κ_curr) ∘ₘ π₀).fst := by
        rw [Measure.fst, Measure.fst, ← Measure.snd_compProd π₀ (κ_past ×ₖ κ_curr),
          Measure.snd, Measure.map_map measurable_fst hm_reord,
          Measure.map_map measurable_fst measurable_snd]; rfl
      _ = κ_past ∘ₘ π₀ := by
        rw [Measure.fst, Measure.map_comp _ _ measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod]
  let η : Kernel Z (Θ × Y) := (Kernel.id ×ₖ κ_curr) ∘ₖ (κ_past†π₀)
  have hη_apply : ∀ z : Z, η z = ((κ_past†π₀) z) ⊗ₘ κ_curr := fun z ↦ by
    rw [Kernel.comp_apply, Measure.compProd_eq_comp_prod]
  have hcomp_eq : (κ_past ∘ₘ π₀) ⊗ₘ η = ρ_reorder := by
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    rw [Measure.lintegral_compProd hf]; simp_rw [hη_apply]
    have hinner : ∀ z : Z, ∫⁻ θy, f (z, θy) ∂(((κ_past†π₀) z) ⊗ₘ κ_curr) =
        ∫⁻ θ, ∫⁻ y, f (z, (θ, y)) ∂(κ_curr θ) ∂((κ_past†π₀) z) := fun z ↦
      Measure.lintegral_compProd (f := fun θy ↦ f (z, θy)) (by fun_prop)
    simp_rw [hinner]
    let g : Z × Θ → ℝ≥0∞ := fun zθ ↦ ∫⁻ y, f (zθ.1, (zθ.2, y)) ∂(κ_curr zθ.2)
    have hg_meas : Measurable g :=
      Measurable.lintegral_kernel_prod_right (κ := κ_curr.comap Prod.snd measurable_snd)
        (by fun_prop : Measurable (fun p : (Z × Θ) × Y ↦ f (p.1.1, (p.1.2, p.2))))
    have hstep1 : ∫⁻ z, ∫⁻ θ, g (z, θ) ∂((κ_past†π₀) z) ∂(κ_past ∘ₘ π₀) =
        ∫⁻ zθ, g zθ ∂((κ_past ∘ₘ π₀) ⊗ₘ (κ_past†π₀)) :=
      (Measure.lintegral_compProd hg_meas).symm
    change ∫⁻ z, ∫⁻ θ, g (z, θ) ∂((κ_past†π₀) z) ∂(κ_past ∘ₘ π₀) = ∫⁻ a, f a ∂ρ_reorder
    rw [hstep1, compProd_posterior_eq_map_swap, lintegral_map hg_meas measurable_swap,
      Measure.lintegral_compProd (f := fun p ↦ g p.swap) (hg_meas.comp measurable_swap)]
    have hrhs : ∫⁻ a, f a ∂ρ_reorder =
        ∫⁻ θ, ∫⁻ zy, f (zy.1, (θ, zy.2)) ∂((κ_past ×ₖ κ_curr) θ) ∂π₀ := by
      change ∫⁻ a, f a ∂((π₀ ⊗ₘ (κ_past ×ₖ κ_curr)).map (fun p ↦ (p.2.1, (p.1, p.2.2)))) = _
      rw [lintegral_map hf hm_reord]
      exact Measure.lintegral_compProd
        (f := fun p : Θ × (Z × Y) ↦ f (p.2.1, (p.1, p.2.2))) (hf.comp hm_reord)
    rw [hrhs]
    exact lintegral_congr fun θ ↦ by
      rw [Kernel.prod_apply, lintegral_prod (fun zy ↦ f (zy.1, (θ, zy.2))) (by fun_prop)]; rfl
  have hae : ρ_reorder.condKernel =ᵐ[κ_past ∘ₘ π₀] η := by
    have hdis' : (κ_past ∘ₘ π₀) ⊗ₘ ρ_reorder.condKernel = (κ_past ∘ₘ π₀) ⊗ₘ η := by
      calc (κ_past ∘ₘ π₀) ⊗ₘ ρ_reorder.condKernel
        _ = ρ_reorder.fst ⊗ₘ ρ_reorder.condKernel := by rw [hfst_reorder]
        _ = ρ_reorder := ρ_reorder.disintegrate ρ_reorder.condKernel
        _ = (κ_past ∘ₘ π₀) ⊗ₘ η := hcomp_eq.symm
    exact Kernel.ae_eq_of_compProd_eq hdis'
  rw [condMutualInfo_def, hfst_reorder]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with z hz; rw [hz, hη_apply, channelMutualInfo_def]

/-- **Two-channel EIG chain rule under conditional independence**. -/
theorem eigObjective_prod_eq_add {Θ Z Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Z] [MeasurableSpace Y]
    [StandardBorelSpace Θ] [StandardBorelSpace Y] [Nonempty Θ] [Nonempty Y]
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ_past : Kernel Θ Z) [IsMarkovKernel κ_past]
    (κ_curr : Kernel Θ Y) [IsMarkovKernel κ_curr] :
    eigObjective π₀ (κ_past ×ₖ κ_curr) =
      eigObjective π₀ κ_past +
        ∫⁻ z, channelMutualInfo ((κ_past†π₀) z) κ_curr ∂(κ_past ∘ₘ π₀) := by
  rw [eigObjective_def, channelMutualInfo_def,
    mutualInfo_prod_right_eq_add_condMutualInfo (π₀ ⊗ₘ (κ_past ×ₖ κ_curr)),
    condMutualInfo_compProd_prod]
  congr 1
  have hm : (π₀ ⊗ₘ (κ_past ×ₖ κ_curr)).map (fun p ↦ (p.1, p.2.1)) = π₀ ⊗ₘ κ_past := by
    have h1 : (fun p : Θ × (Z × Y) ↦ (p.1, p.2.1)) = Prod.map id Prod.fst := rfl
    rw [h1, ← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod]
  rw [hm, ← channelMutualInfo_def, ← eigObjective_def]

/-- Stage-$i$ conditional mutual information increment $I(\Theta; Y_i \mid Y_{1:i-1})$. -/
noncomputable def stageCondMI {Θ Ω_obs : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    [Nonempty Θ] [MeasurableSpace Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (i : Fin M) : ℝ≥0∞ :=
  ∫⁻ y_past,
    channelMutualInfo (((prefixObsKernel κ i.1 i.isLt.le)†π₀) y_past) (κ i)
    ∂((prefixObsKernel κ i.1 i.isLt.le) ∘ₘ π₀)

theorem stageCondMI_def {Θ Ω_obs : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    [Nonempty Θ] [MeasurableSpace Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (i : Fin M) :
    stageCondMI π₀ κ i =
      ∫⁻ y_past,
        channelMutualInfo (((prefixObsKernel κ i.1 i.isLt.le)†π₀) y_past) (κ i)
        ∂((prefixObsKernel κ i.1 i.isLt.le) ∘ₘ π₀) := by rfl

/-- Real-valued stage-$i$ conditional mutual information increment `(stageCondMI π₀ κ i).toReal`. -/
noncomputable def stageCondMIReal {Θ Ω_obs : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    [Nonempty Θ] [MeasurableSpace Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (i : Fin M) : ℝ :=
  (stageCondMI π₀ κ i).toReal

theorem stageCondMIReal_def {Θ Ω_obs : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    [Nonempty Θ] [MeasurableSpace Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (i : Fin M) :
    stageCondMIReal π₀ κ i = (stageCondMI π₀ κ i).toReal := by rfl

theorem stageCondMIReal_nonneg {Θ Ω_obs : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    [Nonempty Θ] [MeasurableSpace Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (i : Fin M) :
    0 ≤ stageCondMIReal π₀ κ i := ENNReal.toReal_nonneg

/-- **Direct trajectory-level conditional mutual information identity**: under the joint law
$\pi_0 \otimes_m \kappa_{1:M}$, the conditional mutual information $I(\Theta; Y_i \mid Y_{1:i-1})$
equals `stageCondMI π₀ κ i`. -/
theorem condMutualInfo_trajObsKernel_eq_stageCondMI {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω_obs] [StandardBorelSpace Ω_obs] [Nonempty Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (i : Fin M) :
    condMutualInfo ((π₀ ⊗ₘ trajObsKernel M κ).map
      (fun p ↦ (fun j : Fin i.1 ↦ p.2 (Fin.castLE i.isLt.le j), (p.1, p.2 i)))) =
      stageCondMI π₀ κ i := by
  let proj : (Fin M → Ω_obs) → (Fin i.1 → Ω_obs) × Ω_obs :=
    fun y ↦ (fun j : Fin i.1 ↦ y (Fin.castLE i.isLt.le j), y i)
  have hproj : Measurable proj :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)
  let reord : Θ × ((Fin i.1 → Ω_obs) × Ω_obs) → (Fin i.1 → Ω_obs) × (Θ × Ω_obs) :=
    fun p ↦ (p.2.1, (p.1, p.2.2))
  have hreord : Measurable reord := by fun_prop
  have hcond :
      condMutualInfo ((π₀ ⊗ₘ trajObsKernel M κ).map
        (fun p ↦ (fun j : Fin i.1 ↦ p.2 (Fin.castLE i.isLt.le j), (p.1, p.2 i)))) =
      condMutualInfo ((π₀ ⊗ₘ (prefixObsKernel κ i.1 i.isLt.le ×ₖ κ i)).map reord) := by
    congr 1
    rw [← trajObsKernel_map_prefix_prod_eval κ i, Measure.compProd_map hproj,
      Measure.map_map hreord (measurable_id.prodMap hproj)]
    rfl
  rw [hcond, condMutualInfo_compProd_prod, stageCondMI_def]

/-- **Posterior-predictive KL increment identity**: under conditional independence given $\theta$,
$I(\Theta; Y_i \mid Y_{1:i-1})$ equals the nested expectation of
$D(\kappa_i(\theta) \Vert \kappa_i \circ_m (\kappa_{1:i-1}^\dagger \pi_0)(y_{1:i-1}))$. -/
theorem stageCondMI_eq_lintegral_klDiv_posteriorPredictive {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω_obs] [MeasurableSpace.CountableOrCountablyGenerated Θ Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (i : Fin M) :
    stageCondMI π₀ κ i =
      ∫⁻ y_past,
        (∫⁻ θ, klDiv (κ i θ) (κ i ∘ₘ ((prefixObsKernel κ i.1 i.isLt.le)†π₀) y_past)
          ∂(((prefixObsKernel κ i.1 i.isLt.le)†π₀) y_past))
        ∂((prefixObsKernel κ i.1 i.isLt.le) ∘ₘ π₀) := by
  rw [stageCondMI_def]
  exact lintegral_congr fun y_past ↦
    channelMutualInfo_eq_lintegral_klDiv (((prefixObsKernel κ i.1 i.isLt.le)†π₀) y_past) (κ i)

@[simp, grind =]
theorem eigObjective_prefixObsKernel_zero {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (hk : 0 ≤ M) :
    eigObjective π₀ (prefixObsKernel κ 0 hk) = 0 := by
  have hconst : prefixObsKernel κ 0 hk = Kernel.const Θ (Measure.dirac isEmptyElim) :=
    Kernel.ext fun θ ↦ by
      rw [prefixObsKernel_def, trajObsKernel_apply, Kernel.const_apply, Measure.pi_of_empty]
  rw [hconst, eigObjective_const]

/-- **One-step prefix EIG recursion**. -/
theorem eigObjective_prefixObsKernel_succ {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω_obs] [StandardBorelSpace Ω_obs] [Nonempty Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (k : ℕ) (hk : k + 1 ≤ M) :
    eigObjective π₀ (prefixObsKernel κ (k + 1) hk) =
      eigObjective π₀ (prefixObsKernel κ k (Nat.le_of_succ_le hk)) +
        stageCondMI π₀ κ ⟨k, hk⟩ := by
  let e_snoc : ((Fin k → Ω_obs) × Ω_obs) ≃ᵐ (Fin (k + 1) → Ω_obs) :=
    (MeasurableEquiv.prodComm (α := Fin k → Ω_obs) (β := Ω_obs)).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Ω_obs) (Fin.last k)).symm
  have hfun : (fun p : (Fin k → Ω_obs) × Ω_obs ↦ Fin.snoc (α := fun _ ↦ Ω_obs) p.1 p.2) =
      ⇑e_snoc := by
    ext ⟨y_past, y_curr⟩ j
    change Fin.snoc (α := fun _ ↦ Ω_obs) y_past y_curr j =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Ω_obs) (Fin.last k)).symm
        (y_curr, y_past) j
    simp
  rw [prefixObsKernel_succ_eq_map_snoc κ k hk, hfun, eigObjective_map_measurableEquiv _ _ e_snoc,
    eigObjective_prod_eq_add π₀ (prefixObsKernel κ k (Nat.le_of_succ_le hk)) (κ ⟨k, hk⟩),
    stageCondMI_def]

/-- **Prefix EIG telescoping decomposition** for any $k \le M$. -/
theorem eigObjective_prefixObsKernel_eq_sum {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω_obs] [StandardBorelSpace Ω_obs] [Nonempty Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (k : ℕ) (hk : k ≤ M) :
    eigObjective π₀ (prefixObsKernel κ k hk) =
      ∑ j : Fin k, stageCondMI π₀ κ (Fin.castLE hk j) := by
  induction k with
  | zero => simp [eigObjective_prefixObsKernel_zero]
  | succ k ih =>
    rw [eigObjective_prefixObsKernel_succ π₀ κ k hk, ih (Nat.le_of_succ_le hk),
      Fin.sum_univ_castSucc]
    congr 1

/-- **Exact $M$-stage chain rule for expected information gain**:
$J_{\mathrm{EIG}}(\pi_0, \kappa_{1:M}) = \sum_{i = 1}^M I(\Theta; Y_i \mid Y_{1:i-1})$. -/
theorem eigObjective_trajObsKernel_eq_sum_stageCondMI {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω_obs] [StandardBorelSpace Ω_obs] [Nonempty Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] :
    eigObjective π₀ (trajObsKernel M κ) = ∑ i : Fin M, stageCondMI π₀ κ i := by
  simpa only [prefixObsKernel_self, Fin.castLE_rfl, id_eq] using
    eigObjective_prefixObsKernel_eq_sum π₀ κ M le_rfl

/-- **Trajectory-level $M$-stage chain rule in terms of `condMutualInfo`**. -/
theorem eigObjective_trajObsKernel_eq_sum_condMutualInfo {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω_obs] [StandardBorelSpace Ω_obs] [Nonempty Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] :
    eigObjective π₀ (trajObsKernel M κ) =
      ∑ i : Fin M, condMutualInfo ((π₀ ⊗ₘ trajObsKernel M κ).map
        (fun p ↦ (fun j : Fin i.1 ↦ p.2 (Fin.castLE i.isLt.le j), (p.1, p.2 i)))) := by
  rw [eigObjective_trajObsKernel_eq_sum_stageCondMI]
  exact Finset.sum_congr rfl fun i _ ↦ (condMutualInfo_trajObsKernel_eq_stageCondMI π₀ κ i).symm

/-- **Real-valued $M$-stage chain rule for expected information gain** when finite. -/
theorem eigObjectiveReal_trajObsKernel_eq_sum_stageCondMIReal {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω_obs] [StandardBorelSpace Ω_obs] [Nonempty Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)]
    (hfin : eigObjective π₀ (trajObsKernel M κ) ≠ ∞) :
    eigObjectiveReal π₀ (trajObsKernel M κ) = ∑ i : Fin M, stageCondMIReal π₀ κ i := by
  rw [eigObjective_trajObsKernel_eq_sum_stageCondMI] at hfin
  have hterm_ne_top : ∀ i ∈ (Finset.univ : Finset (Fin M)), stageCondMI π₀ κ i ≠ ∞ :=
    fun i hi htop ↦ hfin (top_le_iff.mp (htop ▸ Finset.single_le_sum (fun _ _ ↦ by positivity) hi))
  rw [eigObjectiveReal_def, eigObjective_trajObsKernel_eq_sum_stageCondMI,
    ENNReal.toReal_sum hterm_ne_top]
  rfl

/-- **Stage increment vanishing at zero sensor weight ($w_i = 0$)**. -/
theorem stageCondMI_eq_zero_of_stageObsKernel_zero {Θ d Y : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [Fintype d] [DecidableEq d] [MeasurableSpace Y] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ_act : Fin M → d → Kernel Θ Y) [∀ m j, IsMarkovKernel (κ_act m j)]
    (w : Fin M → d → ℝ) (hw : ∀ m j, w m j ∈ Icc (0 : ℝ) 1)
    {i : Fin M} (hw_zero : w i = 0) :
    stageCondMI π₀ (fun m ↦ stageObsKernel (κ_act m) (w m) (hw m)) i = 0 := by
  have hzero : stageObsKernel (κ_act i) (w i) (hw i) =
      Kernel.const Θ (Measure.dirac (fun _ ↦ (Sum.inr () : SensorObs Y))) := by
    refine Kernel.ext fun θ ↦ ?_
    rw [stageObsKernel_apply, hw_zero, Finset.sum_eq_single (fun _ : d ↦ false)]
    · simp [configWeight_zero]
    · intro η _ hη; simp [configWeight_zero, hη]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [stageCondMI_def, hzero]; simp only [channelMutualInfo_const, lintegral_zero]

/-- Real-valued stage increment vanishing when $w_i = 0$. -/
theorem stageCondMIReal_eq_zero_of_stageObsKernel_zero {Θ d Y : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [Fintype d] [DecidableEq d] [MeasurableSpace Y] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ_act : Fin M → d → Kernel Θ Y) [∀ m j, IsMarkovKernel (κ_act m j)]
    (w : Fin M → d → ℝ) (hw : ∀ m j, w m j ∈ Icc (0 : ℝ) 1)
    {i : Fin M} (hw_zero : w i = 0) :
    stageCondMIReal π₀ (fun m ↦ stageObsKernel (κ_act m) (w m) (hw m)) i = 0 := by
  rw [stageCondMIReal_def, stageCondMI_eq_zero_of_stageObsKernel_zero π₀ κ_act w hw hw_zero,
    ENNReal.toReal_zero]

end EIGAndChainRule

/-! ### Section 2: Strict positivity and zero-weight chain-rule witness -/

section NonVacuity

/-- **Strict positivity and two-stage chain-rule witness on relaxed cemetery channels**. -/
theorem exists_twoStage_relaxed_eig_pos_and_zero_witness :
    let π₀ : Measure Bool := uniformBoolMeasure
    let κ_act : Fin 2 → Fin 1 → Kernel Bool Bool := fun _ _ ↦ Kernel.id
    let w : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ (1 / 2 : ℝ), 0]
    have hw : ∀ m j, w m j ∈ Icc (0 : ℝ) 1 := by intro m j; fin_cases m <;> norm_num [w]
    let κ : Fin 2 → Kernel Bool (Fin 1 → SensorObs Bool) :=
      fun m ↦ stageObsKernel (κ_act m) (w m) (hw m)
    0 < eigObjectiveReal π₀ (trajObsKernel 2 κ) ∧
      0 < stageCondMIReal π₀ κ 0 ∧
      stageCondMIReal π₀ κ 1 = 0 ∧
      eigObjectiveReal π₀ (trajObsKernel 2 κ) =
        stageCondMIReal π₀ κ 0 + stageCondMIReal π₀ κ 1 := by
  intro π₀ κ_act w hw κ
  have hstage1 : stageCondMI π₀ κ 1 = 0 :=
    stageCondMI_eq_zero_of_stageObsKernel_zero π₀ κ_act w hw rfl
  have hstage1_real : stageCondMIReal π₀ κ 1 = 0 :=
    stageCondMIReal_eq_zero_of_stageObsKernel_zero π₀ κ_act w hw rfl
  have hstage0_eq : stageCondMI π₀ κ 0 = channelMutualInfo π₀ (κ 0) := by
    have h1' : eigObjective π₀ (prefixObsKernel κ 1 (by omega)) = stageCondMI π₀ κ 0 := by
      simpa [eigObjective_prefixObsKernel_zero π₀ κ (Nat.zero_le 2)] using
        eigObjective_prefixObsKernel_succ π₀ κ 0 (by omega)
    let e1 : (Fin 1 → Fin 1 → SensorObs Bool) ≃ᵐ (Fin 1 → SensorObs Bool) :=
      MeasurableEquiv.piUnique fun _ : Fin 1 ↦ (Fin 1 → SensorObs Bool)
    have hmap1 : (prefixObsKernel κ 1 (by omega)).map e1 = κ 0 := by
      rw [prefixObsKernel_def, trajObsKernel_def]
      exact kernelPi_map_eval (fun j : Fin 1 ↦ κ (Fin.castLE (by omega) j)) 0
    have heig1 : eigObjective π₀ (prefixObsKernel κ 1 (by omega)) = channelMutualInfo π₀ (κ 0) := by
      rw [← eigObjective_map_measurableEquiv π₀ _ e1, hmap1, eigObjective_def]
    exact h1'.symm.trans heig1
  have hne_zero : channelMutualInfo π₀ (κ 0) ≠ 0 := by
    intro hzero
    have hae := (channelMutualInfo_eq_zero_iff_ae_eq (μ := π₀) (κ := κ 0)).mp hzero
    have hmeas_eq : ∀ b : Bool, π₀ {b} ≠ 0 → κ 0 b = κ 0 ∘ₘ π₀ := fun b hb ↦ by
      by_contra hne; apply hb
      exact measure_mono_null (fun x (hx : x = b) ↦ by
        rw [Set.mem_compl_iff, Set.mem_ofPred_eq, hx]; exact hne) hae
    have hpt : π₀ {true} ≠ 0 := by
      rw [show π₀ = uniformBoolMeasure from rfl, uniformBoolMeasure_eq_smul_dirac]; simp
    have hpf : π₀ {false} ≠ 0 := by
      rw [show π₀ = uniformBoolMeasure from rfl, uniformBoolMeasure_eq_smul_dirac]; simp
    have htf : κ 0 true = κ 0 false := (hmeas_eq true hpt).trans (hmeas_eq false hpf).symm
    let A : Set (Fin 1 → SensorObs Bool) := univ.pi fun _ ↦ {Sum.inl true}
    have hAt : κ 0 true A = ENNReal.ofReal (1 / 2) := by
      change stageObsKernel (κ_act 0) (w 0) (hw 0) true A = _
      rw [stageObsKernel_eq_kernelPi_sensorMixtureKernel, kernelPi_pi, Fintype.prod_unique,
        sensorMixtureKernel_apply]
      have hw0 : w 0 0 = 1 / 2 := rfl; simp [κ_act, Kernel.id_apply, hw0]
    have hAf : κ 0 false A = 0 := by
      change stageObsKernel (κ_act 0) (w 0) (hw 0) false A = _
      rw [stageObsKernel_eq_kernelPi_sensorMixtureKernel, kernelPi_pi, Fintype.prod_unique,
        sensorMixtureKernel_apply]
      have hw0 : w 0 0 = 1 / 2 := rfl; simp [κ_act, Kernel.id_apply, hw0]
    rw [htf, hAf] at hAt; norm_num at hAt
  have hlt_top : channelMutualInfo π₀ (κ 0) ≠ ∞ := by
    have hkl_bool_le : ∀ (μ : Measure Bool) [IsProbabilityMeasure μ],
        klDiv μ uniformBoolMeasure ≤ ENNReal.ofReal (Real.log 2) := fun μ _ ↦ by
      have h := klDiv_comp_add_channelMutualInfo_le_of_forall
        (fun ν _ ↦ channelMutualInfo_id_le_uniformBoolMeasure ν) μ
      rw [Measure.id_comp, Measure.id_comp, channelMutualInfo_uniformBoolMeasure_id] at h
      exact le_self_add.trans h
    have hpost_eq : channelMutualInfo π₀ (κ 0) =
        ∫⁻ y, klDiv (((κ 0)†π₀) y) π₀ ∂(κ 0 ∘ₘ π₀) := by
      simpa only [eigObjective_def] using eigObjective_eq_lintegral_klDiv_posterior π₀ (κ 0)
    have hle_log2 : channelMutualInfo π₀ (κ 0) ≤ ENNReal.ofReal (Real.log 2) := by
      rw [hpost_eq]
      exact (lintegral_mono fun y ↦ hkl_bool_le (((κ 0)†π₀) y)).trans (by simp)
    exact ne_of_lt (lt_of_le_of_lt hle_log2 ENNReal.ofReal_lt_top)
  have hstage0_pos : 0 < stageCondMIReal π₀ κ 0 := by
    rw [stageCondMIReal_def, hstage0_eq]; exact ENNReal.toReal_pos hne_zero hlt_top
  have htraj_fin : eigObjective π₀ (trajObsKernel 2 κ) ≠ ∞ := by
    rw [eigObjective_trajObsKernel_eq_sum_stageCondMI, Fin.sum_univ_two, hstage1, add_zero,
      hstage0_eq]
    exact hlt_top
  have hchain_real := eigObjectiveReal_trajObsKernel_eq_sum_stageCondMIReal π₀ κ htraj_fin
  rw [Fin.sum_univ_two] at hchain_real
  exact ⟨by linarith, hstage0_pos, hstage1_real, hchain_real⟩

end NonVacuity

end Papers.arxiv_2603_26431
