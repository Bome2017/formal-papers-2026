module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gengze Xu, Anxin Guo, Yifei Hu, Xiangyu Wu,
   Yong Liu, Ziqiao Wang, "Learning Rules, Memorizing Facts: An Information-Theoretic View of
   Hallucination", arXiv:2610.16233 (v1), https://arxiv.org/abs/2610.16233v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16233.Preliminaries

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity

/-!
# Rules-and-Facts Information Decomposition and Uniform Fano Lower Bound

This module formalizes the rules-and-facts generative protocol, its three-term mutual-information
budget decomposition into rule learning, atomic-fact memory, and excess selector memorization, the
world-information and factual-versus-selection sub-identities, the all-atomic-observed training
variant and its conditioning dominance inequality, and the uniform Fano rule-recovery bound together
with its binary Kullback–Leibler representation, monotonicity below random guessing, and sharp
positivity threshold for *Learning Rules, Memorizing Facts: An Information-Theoretic View of
Hallucination* (`arXiv:2610.16233v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16233.mutualInfoRV_comp_eq_of_compProd`,
  `Papers.arxiv_2610_16233.condMutualInfoRV_eq_of_indepFun_compProd`,
  `Papers.arxiv_2610_16233.condIndepFun_world_of_markov`:
  Markov-channel invariance of mutual information $I(W; S) = I(W; B, \Theta, K)$, conditioning
  reduction $I(W; K \mid B, \Theta) = I(W; K \mid \widetilde{Z})$ over arbitrary fact spaces, and
  conditional independence $(W, K) \perp\!\!\!\perp (B, \Theta) \mid \widetilde{Z}$.
* `Papers.arxiv_2610_16233.threeMI_decomposition`,
  `Papers.arxiv_2610_16233.threeMI_decompositionReal`,
  `Papers.arxiv_2610_16233.threeMI_decomposition_deterministic`,
  `Papers.arxiv_2610_16233.threeMI_decompositionReal_deterministic`,
  `Papers.arxiv_2610_16233.mutualInfoRV_world_eq_add`,
  `Papers.arxiv_2610_16233.condMutualInfoRV_facts_selector_eq_add`:
  exact three-term decomposition $I(W; S) = I(W; \Theta) + I(W; B \mid \Theta) +
  I(W; K \mid \widetilde{Z})$ for randomized Markov-kernel and deterministic learners, together with
  $I(W; B, \Theta) = I(W; \Theta) + I(W; B \mid \Theta)$ and
  $I(W; B, K \mid \Theta) = I(W; B \mid \Theta) + I(W; K \mid \widetilde{Z})$.
* `Papers.arxiv_2610_16233.allAtomicObserved_decomposition`,
  `Papers.arxiv_2610_16233.allAtomicObserved_decomposition_deterministic`,
  `Papers.arxiv_2610_16233.condMutualInfoRV_le_condMutualInfoRV_world`,
  `Papers.arxiv_2610_16233.allAtomicObserved_ge_threeMI`,
  `Papers.arxiv_2610_16233.allAtomicObserved_ge_threeMIReal`,
  `Papers.arxiv_2610_16233.allAtomicObserved_ge_threeMI_deterministic`,
  `Papers.arxiv_2610_16233.allAtomicObserved_ge_threeMIReal_deterministic`:
  exact decomposition for $S_{\mathrm{full}} = (B, \widetilde{Z}_K)$, conditioning dominance
  $I(W; K \mid \widetilde{Z}) \le I(W; K \mid B, \Theta)$, and resulting three-term lower bound.
* `Papers.arxiv_2610_16233.ruleInfoBound`,
  `Papers.arxiv_2610_16233.klDiv_bernoulliProb_eq_ofReal_ruleInfoBound`,
  `Papers.arxiv_2610_16233.ruleInfoBound_eq_toReal_klDiv`,
  `Papers.arxiv_2610_16233.ruleInfoBound_antitoneOn`,
  `Papers.arxiv_2610_16233.ruleInfoBound_strictAntiOn`,
  `Papers.arxiv_2610_16233.ruleInfoBound_strictMonoOn`,
  `Papers.arxiv_2610_16233.ruleInfoBound_pos_of_gt`,
  `Papers.arxiv_2610_16233.ofReal_ruleInfoBound_errorProb_le_mutualInfoRV`,
  `Papers.arxiv_2610_16233.ruleInfoBound_errorProb_le_mutualInfoRV`,
  `Papers.arxiv_2610_16233.ruleInfoBound_le_mutualInfoRV`:
  rule-recovery bound $C_{\mathrm{rule}}(N_\Theta, \varepsilon_\Theta) = \log N_\Theta -
  h(\varepsilon_\Theta) - \varepsilon_\Theta \log(N_\Theta - 1)$, binary KL representation,
  monotonicity on $[0, 1 - 1 / N_\Theta]$, strict positivity above $1 - 1 / N_\Theta$, and uniform
  Fano lower bounds over arbitrary measurable hypothesis spaces.

## Source correspondence

* `rules-and-facts.tex` (Section 4, Lines 4–98) and
  `Appendix.tex` (Lines 451–496)
  in `arXiv:2610.16233v1`.

## Formalization Notes

* In Theorem 4.1 (`rules-and-facts.tex:71-97`) and Eq. (13) (`Appendix.tex:485`), when the rule
  decoding guarantee $\mathbb{P}(\widehat{\Theta}(W) \neq \Theta) \le \varepsilon_\Theta$ is an
  inequality rather than equality, passing from the exact error probability $p_e$ to
  $\varepsilon_\Theta$ in $C_{\mathrm{rule}}(N_\Theta, \varepsilon_\Theta)$ requires the
  below-random-guessing condition $\varepsilon_\Theta \le 1 - 1 / N_\Theta$: on
  $[0, 1 - 1 / N_\Theta]$ the map $\varepsilon \mapsto C_{\mathrm{rule}}(N_\Theta, \varepsilon)$
  is strictly decreasing to $0$, whereas on $[1 - 1 / N_\Theta, 1]$ it strictly increases from $0$
  to $\log(N_\Theta / (N_\Theta - 1))$. `ruleInfoBound_errorProb_le_mutualInfoRV` holds for exact
  error probability $p_e$ without restriction, and `ruleInfoBound_le_mutualInfoRV` incorporates
  $\varepsilon_\Theta \le 1 - 1 / N_\Theta$.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_16233

/-! ### 1. Markov-channel reductions and the rules-and-facts three-term decomposition -/

private lemma isProbMap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → Y} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance

private lemma map_prod_deterministic {Ω α W : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace W] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Ω → α} (hV : AEMeasurable V P) {f : α → W} (hf : Measurable f) :
    P.map (fun ω ↦ (V ω, f (V ω))) = (P.map V) ⊗ₘ Kernel.deterministic f hf := by
  have : IsProbabilityMeasure (P.map V) := isProbMap hV
  have hfn : Measurable (fun v : α ↦ (v, f v)) := measurable_id.prodMk hf
  have hmap : P.map (fun ω ↦ (V ω, f (V ω))) = (P.map V).map (fun v ↦ (v, f v)) := by
    rw [AEMeasurable.map_map_of_aemeasurable hfn.aemeasurable hV]; rfl
  rw [hmap]; ext s hs
  rw [Measure.map_apply hfn hs, Measure.compProd_apply hs]
  have hind : (fun v : α ↦ Kernel.deterministic f hf v (Prod.mk v ⁻¹' s)) =
      ((fun v : α ↦ (v, f v)) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext v; rw [Kernel.deterministic_apply' hf v (measurable_prodMk_left hs)]; rfl
  rw [hind, lintegral_indicator (hfn hs), lintegral_const, Measure.restrict_apply_univ, one_mul]

/-- **Markov-channel data-processing identity for mutual information**: if $(U, W)$ has joint law
$P_U \otimes_{\mathrm{m}} (\kappa \circ g)$ for a measurable compression $g : \beta_U \to \gamma_S$
and a Markov kernel $\kappa : \gamma_S \leadsto W$, then $I_P(W; g(U)) = I_P(W; U)$. -/
theorem mutualInfoRV_comp_eq_of_compProd {Ω βU γS W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace βU] [MeasurableSpace γS] [MeasurableSpace W]
    [StandardBorelSpace W] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → βU} {W_rv : Ω → W} {g : βU → γS} {κ : Kernel γS W} [IsMarkovKernel κ]
    (hg : Measurable g) (hU : AEMeasurable U P) (hW : AEMeasurable W_rv P)
    (hlaw : P.map (fun ω ↦ (U ω, W_rv ω)) = (P.map U) ⊗ₘ κ.comap g hg) :
    mutualInfoRV W_rv (g ∘ U) P = mutualInfoRV W_rv U P := by
  have : IsProbabilityMeasure (P.map U) := isProbMap hU
  have : IsProbabilityMeasure (P.map W_rv) := isProbMap hW
  have : IsProbabilityMeasure (P.map (g ∘ U)) := isProbMap (hg.comp_aemeasurable hU)
  have hmap_S : P.map (fun ω ↦ ((g ∘ U) ω, W_rv ω)) = (P.map (g ∘ U)) ⊗ₘ κ := by
    have h1 : P.map (fun ω ↦ ((g ∘ U) ω, W_rv ω)) =
        (P.map fun ω ↦ (U ω, W_rv ω)).map (Prod.map g id) := by
      rw [AEMeasurable.map_map_of_aemeasurable (hg.prodMap measurable_id).aemeasurable
        (hU.prodMk hW)]; rfl
    rw [h1, hlaw]; ext s hs
    rw [Measure.map_apply (hg.prodMap measurable_id) hs,
      Measure.compProd_apply ((hg.prodMap measurable_id) hs), Measure.compProd_apply hs,
      show P.map (g ∘ U) = (P.map U).map g from
        (AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hU).symm,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hg]; rfl
  have hmi_U : mutualInfoRV W_rv U P =
      ∫⁻ u, klDiv (κ (g u)) (P.map W_rv) ∂(P.map U) := by
    rw [mutualInfoRV_comm hW hU, mutualInfoRV_def, mutualInfo_def,
      Measure.fst_map_prodMk₀ hU hW, Measure.snd_map_prodMk₀ hU hW,
      hlaw, ← Measure.compProd_const, TauCeti.klDiv_compProd_right]; rfl
  have hmi_S : mutualInfoRV W_rv (g ∘ U) P =
      ∫⁻ s, klDiv (κ s) (P.map W_rv) ∂(P.map (g ∘ U)) := by
    rw [mutualInfoRV_comm hW (hg.comp_aemeasurable hU), mutualInfoRV_def, mutualInfo_def,
      Measure.fst_map_prodMk₀ (hg.comp_aemeasurable hU) hW,
      Measure.snd_map_prodMk₀ (hg.comp_aemeasurable hU) hW,
      hmap_S, ← Measure.compProd_const, TauCeti.klDiv_compProd_right]; rfl
  have hm_kl : Measurable (fun s : γS ↦ klDiv (κ s) (P.map W_rv)) :=
    Kernel.measurable_klDiv κ (Kernel.const γS (P.map W_rv))
  rw [hmi_S, hmi_U,
    show P.map (g ∘ U) = (P.map U).map g from
      (AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hU).symm,
    lintegral_map hm_kl hg]

/-- **Conditioning reduction under independent selection and a Markov channel**: if $K$ is
independent of $U$ and $W \mid (U, K) \sim \kappa(\sigma(\Gamma(U), K))$, then
$I_P(W; K \mid U) = I_P(W; K \mid \Gamma(U))$ over any measurable intermediate space $\gamma_Z$. -/
theorem condMutualInfoRV_eq_of_indepFun_compProd {Ω βU βK γZ γS W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace βU] [MeasurableSpace βK] [MeasurableSpace γZ]
    [MeasurableSpace γS] [MeasurableSpace W]
    [StandardBorelSpace βK] [Nonempty βK] [StandardBorelSpace W] [Nonempty W]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → βU} {K : Ω → βK} {W_rv : Ω → W}
    {Γ : βU → γZ} {σ : γZ × βK → γS} {κ : Kernel γS W} [IsMarkovKernel κ]
    (hΓ : Measurable Γ) (hσ : Measurable σ)
    (hU : AEMeasurable U P) (hK : AEMeasurable K P) (hW : AEMeasurable W_rv P)
    (hind : K ⟂ᵢ[P] U)
    (hlaw : P.map (fun ω ↦ ((U ω, K ω), W_rv ω)) =
      (P.map fun ω ↦ (U ω, K ω)) ⊗ₘ κ.comap (fun p ↦ σ (Γ p.1, p.2))
        (hσ.comp (hΓ.prodMap measurable_id))) :
    condMutualInfoRV W_rv K U P = condMutualInfoRV W_rv K (Γ ∘ U) P := by
  have : IsProbabilityMeasure (P.map U) := isProbMap hU
  have : IsProbabilityMeasure (P.map K) := isProbMap hK
  have : IsProbabilityMeasure (P.map (Γ ∘ U)) := isProbMap (hΓ.comp_aemeasurable hU)
  let μ_K : Measure βK := P.map K
  let η_KW : Kernel γZ (βK × W) := Kernel.const γZ μ_K ⊗ₖ κ.comap σ hσ
  let η_W : Kernel γZ W := η_KW.map Prod.snd
  have hη_fst : η_KW.map Prod.fst = Kernel.const γZ μ_K := by
    ext z s hs
    rw [Kernel.map_apply' _ measurable_fst z hs, Kernel.compProd_apply (measurable_fst hs),
      Kernel.const_apply]
    have hind_s : (fun k : βK ↦ (κ.comap σ hσ) (z, k) (Prod.mk k ⁻¹' (Prod.fst ⁻¹' s))) =
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext k; by_cases hk : k ∈ s
      · rw [show Prod.mk k ⁻¹' (Prod.fst ⁻¹' s : Set (βK × W)) = Set.univ by ext w; simp [hk],
          measure_univ, indicator_of_mem hk]
      · rw [show Prod.mk k ⁻¹' (Prod.fst ⁻¹' s : Set (βK × W)) = ∅ by ext w; simp [hk],
          measure_empty, indicator_of_notMem hk]
    change ∫⁻ k, (κ.comap σ hσ) (z, k) (Prod.mk k ⁻¹' (Prod.fst ⁻¹' s)) ∂μ_K = μ_K s
    rw [hind_s, lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ, one_mul]
  have hlaw_U : P.map (fun ω ↦ (U ω, K ω, W_rv ω)) = (P.map U) ⊗ₘ η_KW.comap Γ hΓ := by
    have hUK : P.map (fun ω ↦ (U ω, K ω)) = (P.map U) ⊗ₘ Kernel.const βU μ_K := by
      rw [Measure.compProd_const, hind.symm.map_prod_eq_prod_map_map hU hK]
    have hassoc : (P.map fun ω ↦ ((U ω, K ω), W_rv ω)).map MeasurableEquiv.prodAssoc =
        P.map (fun ω ↦ (U ω, K ω, W_rv ω)) := by
      rw [AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.measurable.aemeasurable
        ((hU.prodMk hK).prodMk hW)]; rfl
    rw [← hassoc, hlaw, hUK, Measure.compProd_assoc']
    congr 1; ext u s hs
    rw [Kernel.compProd_apply hs, Kernel.comap_apply, Kernel.compProd_apply hs]; rfl
  have hlaw_Z : P.map (fun ω ↦ ((Γ ∘ U) ω, K ω, W_rv ω)) = (P.map (Γ ∘ U)) ⊗ₘ η_KW := by
    have hmap : P.map (fun ω ↦ ((Γ ∘ U) ω, K ω, W_rv ω)) =
        (P.map fun ω ↦ (U ω, K ω, W_rv ω)).map (Prod.map Γ id) := by
      rw [AEMeasurable.map_map_of_aemeasurable (hΓ.prodMap measurable_id).aemeasurable
        (hU.prodMk (hK.prodMk hW))]; rfl
    rw [hmap, hlaw_U]; ext s hs
    rw [Measure.map_apply (hΓ.prodMap measurable_id) hs,
      Measure.compProd_apply ((hΓ.prodMap measurable_id) hs), Measure.compProd_apply hs,
      show P.map (Γ ∘ U) = (P.map U).map Γ from
        (AEMeasurable.map_map_of_aemeasurable hΓ.aemeasurable hU).symm,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hΓ]; rfl
  have hcond_KZ : condDistrib K (Γ ∘ U) P =ᵐ[P.map (Γ ∘ U)] Kernel.const γZ μ_K := by
    refine condDistrib_ae_eq_of_measure_eq_compProd (hΓ.comp_aemeasurable hU) hK ?_
    have h := Measure.compProd_map (μ := P.map (Γ ∘ U)) (κ := η_KW) measurable_fst
    rw [hη_fst, ← hlaw_Z, AEMeasurable.map_map_of_aemeasurable
      (measurable_id.prodMap measurable_fst).aemeasurable
      ((hΓ.comp_aemeasurable hU).prodMk (hK.prodMk hW))] at h
    exact h.symm
  have hcond_WZ : condDistrib W_rv (Γ ∘ U) P =ᵐ[P.map (Γ ∘ U)] η_W := by
    refine condDistrib_ae_eq_of_measure_eq_compProd (hΓ.comp_aemeasurable hU) hW ?_
    have h := Measure.compProd_map (μ := P.map (Γ ∘ U)) (κ := η_KW) measurable_snd
    rw [← hlaw_Z, AEMeasurable.map_map_of_aemeasurable
      (measurable_id.prodMap measurable_snd).aemeasurable
      ((hΓ.comp_aemeasurable hU).prodMk (hK.prodMk hW))] at h
    exact h.symm
  have hcond_KU : condDistrib K U P =ᵐ[P.map U] Kernel.const βU μ_K :=
    condDistrib_ae_eq_of_measure_eq_compProd hU hK
      (by rw [Measure.compProd_const]; exact hind.symm.map_prod_eq_prod_map_map hU hK)
  have hcond_WU : condDistrib W_rv U P =ᵐ[P.map U] η_W.comap Γ hΓ := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hU hW ?_
    have h := Measure.compProd_map (μ := P.map U) (κ := η_KW.comap Γ hΓ) measurable_snd
    have hmc : (η_KW.comap Γ hΓ).map Prod.snd = η_W.comap Γ hΓ := by
      ext u s hs
      rw [Kernel.map_apply' _ measurable_snd u hs, Kernel.comap_apply, Kernel.comap_apply,
        Kernel.map_apply' _ measurable_snd (Γ u) hs]
    rw [hmc, ← hlaw_U, AEMeasurable.map_map_of_aemeasurable
      (measurable_id.prodMap measurable_snd).aemeasurable (hU.prodMk (hK.prodMk hW))] at h
    exact h.symm
  have hae_Z : condDistrib K (Γ ∘ U) P ×ₖ condDistrib W_rv (Γ ∘ U) P =ᵐ[P.map (Γ ∘ U)]
      Kernel.const γZ μ_K ×ₖ η_W := by
    filter_upwards [hcond_KZ, hcond_WZ] with z hKz hWz
    rw [Kernel.prod_apply, Kernel.prod_apply, hKz, hWz]
  have hae_U : condDistrib K U P ×ₖ condDistrib W_rv U P =ᵐ[P.map U]
      Kernel.const βU μ_K ×ₖ η_W.comap Γ hΓ := by
    filter_upwards [hcond_KU, hcond_WU] with u hKu hWu
    rw [Kernel.prod_apply, Kernel.prod_apply, hKu, hWu]
  rw [condMutualInfoRV_comm hW hK hU, condMutualInfoRV_comm hW hK (hΓ.comp_aemeasurable hU),
    condMutualInfoRV_def, condMutualInfoRV_def, hlaw_U, hlaw_Z,
    Measure.compProd_congr hae_U, Measure.compProd_congr hae_Z,
    TauCeti.klDiv_compProd_right, TauCeti.klDiv_compProd_right,
    show P.map (Γ ∘ U) = (P.map U).map Γ from
      (AEMeasurable.map_map_of_aemeasurable hΓ.aemeasurable hU).symm,
    lintegral_map (Kernel.measurable_klDiv η_KW (Kernel.const γZ μ_K ×ₖ η_W)) hΓ]
  refine lintegral_congr fun u ↦ ?_
  rw [Kernel.comap_apply, Kernel.prod_apply, Kernel.prod_apply,
    Kernel.const_apply, Kernel.const_apply, Kernel.comap_apply]

/-- **Conditional independence $(W, K) \perp\!\!\!\perp (B, \Theta) \mid \widetilde{Z}$**: on a
standard Borel sample space, if $K$ is independent of $(B, \Theta)$ and $W$ is conditionally
independent of $(B, \Theta, K)$ given $S = \sigma(\widetilde{Z}, K)$ where
$\widetilde{Z} = \Gamma(B, \Theta)$, then $(W, K)$ is conditionally independent of $(B, \Theta)$
given $\widetilde{Z}$. -/
theorem condIndepFun_world_of_markov {Ω βB βΘ βK γZ γS W : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace βB] [StandardBorelSpace βB] [Nonempty βB]
    [MeasurableSpace βΘ] [StandardBorelSpace βΘ] [Nonempty βΘ]
    [MeasurableSpace βK] [StandardBorelSpace βK] [Nonempty βK]
    [MeasurableSpace γZ] [StandardBorelSpace γZ] [Nonempty γZ]
    [MeasurableSpace γS] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → βB} {Θ : Ω → βΘ} {K : Ω → βK} {W_rv : Ω → W}
    {Γ : βB × βΘ → γZ} {σ : γZ × βK → γS}
    (hΓ : Measurable Γ) (hσ : Measurable σ)
    (hB : Measurable B) (hΘ : Measurable Θ) (hK : Measurable K) (hW : Measurable W_rv)
    (hind : K ⟂ᵢ[P] (fun ω ↦ (B ω, Θ ω)))
    (hci : W_rv ⟂ᵢ[fun ω ↦ σ (Γ (B ω, Θ ω), K ω),
      hσ.comp ((hΓ.comp (hB.prodMk hΘ)).prodMk hK); P] (fun ω ↦ ((B ω, Θ ω), K ω))) :
    (fun ω ↦ (W_rv ω, K ω)) ⟂ᵢ[fun ω ↦ Γ (B ω, Θ ω), hΓ.comp (hB.prodMk hΘ); P]
      (fun ω ↦ (B ω, Θ ω)) := by
  let U := fun ω ↦ (B ω, Θ ω)
  let Z_tilde := fun ω ↦ Γ (B ω, Θ ω)
  let S := fun ω ↦ σ (Z_tilde ω, K ω)
  have hU : Measurable U := hB.prodMk hΘ
  have hZ : Measurable Z_tilde := hΓ.comp hU
  have hS : Measurable S := hσ.comp (hZ.prodMk hK)
  rw [← condMutualInfoRV_eq_zero_iff_condIndepFun (hW.prodMk hK) hU hZ, ← nonpos_iff_eq_zero]
  refine (condMutualInfoRV_comp_left_le (f := fun p : γZ × (βK × W) ↦ (p.2.2, p.2.1))
    (by fun_prop) (hK.prodMk hW).aemeasurable hU.aemeasurable hZ.aemeasurable).trans ?_
  rw [condMutualInfoRV_comm (hK.prodMk hW).aemeasurable hU.aemeasurable hZ.aemeasurable,
    condMutualInfoRV_prod_right_eq_add hU.aemeasurable hK.aemeasurable hW.aemeasurable
      hZ.aemeasurable]
  have hKU0 : condMutualInfoRV U K Z_tilde P = 0 := by
    rw [condMutualInfoRV_comm hU.aemeasurable hK.aemeasurable hZ.aemeasurable, ← nonpos_iff_eq_zero]
    have hle : mutualInfoRV K (fun ω ↦ (Z_tilde ω, U ω)) P ≤ mutualInfoRV K U P :=
      mutualInfoRV_comp_right_le (P := P) (f := fun u ↦ (Γ u, u))
        (hΓ.prodMk measurable_id) hK.aemeasurable hU.aemeasurable
    rw [(mutualInfoRV_eq_zero_iff_indepFun hK.aemeasurable hU.aemeasurable).mpr hind,
      mutualInfoRV_prod_right_eq_add_condMutualInfoRV hK.aemeasurable hU.aemeasurable
        hZ.aemeasurable] at hle
    exact le_add_self.trans hle
  have hUW0 : condMutualInfoRV U W_rv (fun ω ↦ (Z_tilde ω, K ω)) P = 0 := by
    rw [condMutualInfoRV_comm hU.aemeasurable hW.aemeasurable (hZ.prodMk hK).aemeasurable,
      ← condMutualInfoRV_comp_retraction_cond (ι := fun zk : γZ × βK ↦ (σ zk, zk))
        (r := Prod.snd) (hσ.prodMk measurable_id) measurable_snd (fun _ ↦ rfl)
        hW.aemeasurable hU.aemeasurable (hZ.prodMk hK).aemeasurable,
      ← nonpos_iff_eq_zero]
    have hle : condMutualInfoRV W_rv (fun ω ↦ ((Z_tilde ω, K ω), U ω)) S P ≤
        condMutualInfoRV W_rv (fun ω ↦ (U ω, K ω)) S P :=
      condMutualInfoRV_comp_right_le (P := P) (Z := S)
        (g := fun p : γS × ((βB × βΘ) × βK) ↦ ((Γ p.2.1, p.2.2), p.2.1))
        (by fun_prop) hW.aemeasurable (hU.prodMk hK).aemeasurable hS.aemeasurable
    rw [(condMutualInfoRV_eq_zero_iff_condIndepFun hW (hU.prodMk hK) hS).mpr hci,
      condMutualInfoRV_prod_right_eq_add hW.aemeasurable (hZ.prodMk hK).aemeasurable
        hU.aemeasurable hS.aemeasurable] at hle
    exact le_add_self.trans hle
  rw [hKU0, hUW0, add_zero]

/-- **World-information chain-rule decomposition**: $I_P(W; (B, \Theta)) = I_P(W; \Theta) +
I_P(W; B \mid \Theta)$. -/
theorem mutualInfoRV_world_eq_add {Ω βB βΘ W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace βB] [MeasurableSpace βΘ] [MeasurableSpace W]
    [StandardBorelSpace βB] [Nonempty βB] [StandardBorelSpace W] [Nonempty W]
    {P : Measure Ω} [IsProbabilityMeasure P] {W_rv : Ω → W} {B : Ω → βB} {Θ : Ω → βΘ}
    (hW : AEMeasurable W_rv P) (hB : AEMeasurable B P) (hΘ : AEMeasurable Θ P) :
    mutualInfoRV W_rv (fun ω ↦ (B ω, Θ ω)) P =
      mutualInfoRV W_rv Θ P + condMutualInfoRV W_rv B Θ P := by
  have hswap : mutualInfoRV W_rv (fun ω ↦ (B ω, Θ ω)) P =
      mutualInfoRV W_rv (fun ω ↦ (Θ ω, B ω)) P :=
    le_antisymm (mutualInfoRV_comp_right_le measurable_swap hW (hΘ.prodMk hB))
      (mutualInfoRV_comp_right_le measurable_swap hW (hB.prodMk hΘ))
  rw [hswap, mutualInfoRV_prod_right_eq_add_condMutualInfoRV hW hB hΘ]

/-- Real-valued world-information decomposition when $I_P(W; (B, \Theta)) \neq \infty$. -/
theorem mutualInfoRV_world_toReal_eq_add {Ω βB βΘ W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace βB] [MeasurableSpace βΘ] [MeasurableSpace W]
    [StandardBorelSpace βB] [Nonempty βB] [StandardBorelSpace W] [Nonempty W]
    {P : Measure Ω} [IsProbabilityMeasure P] {W_rv : Ω → W} {B : Ω → βB} {Θ : Ω → βΘ}
    (hW : AEMeasurable W_rv P) (hB : AEMeasurable B P) (hΘ : AEMeasurable Θ P)
    (hfin : mutualInfoRV W_rv (fun ω ↦ (B ω, Θ ω)) P ≠ ∞) :
    (mutualInfoRV W_rv (fun ω ↦ (B ω, Θ ω)) P).toReal =
      (mutualInfoRV W_rv Θ P).toReal + condMutualInfoRVReal W_rv B Θ P := by
  have heq := mutualInfoRV_world_eq_add hW hB hΘ
  rw [heq] at hfin ⊢
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mp hfin).1 (ENNReal.add_ne_top.mp hfin).2,
    condMutualInfoRVReal_def]

section ThreeMI

variable {Ω βB βΘ Z W : Type*} {N n : ℕ} [Nonempty (Selector N n)]
  [MeasurableSpace Ω] [MeasurableSpace βB] [MeasurableSpace βΘ]
  [MeasurableSpace Z] [MeasurableSpace W]
  [StandardBorelSpace βB] [Nonempty βB] [StandardBorelSpace W] [Nonempty W]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Rules-and-facts three-term mutual information decomposition** (Markov-kernel learner): when
$K$ is independent of $(B, \Theta)$, $\widetilde{Z} = \Gamma(B, \Theta)$, $S = \widetilde{Z}_K$, and
$W \mid (B, \Theta, K) \sim \kappa(S)$, the training-sample mutual information decomposes into rule
learning, atomic-fact memory, and excess selector memorization:
$I_P(W; S) = I_P(W; \Theta) + I_P(W; B \mid \Theta) + I_P(W; K \mid \widetilde{Z})$. -/
theorem threeMI_decomposition {B : Ω → βB} {Θ : Ω → βΘ} {K : Ω → Selector N n} {W_rv : Ω → W}
    {Γ : βB × βΘ → (Fin N → Z)} {κ : Kernel (Fin n → Z) W} [IsMarkovKernel κ]
    (hΓ : Measurable Γ) (hB : AEMeasurable B P) (hΘ : AEMeasurable Θ P)
    (hK : AEMeasurable K P) (hW : AEMeasurable W_rv P)
    (hind : K ⟂ᵢ[P] (fun ω ↦ (B ω, Θ ω)))
    (hlaw : P.map (fun ω ↦ (((B ω, Θ ω), K ω), W_rv ω)) =
      (P.map fun ω ↦ ((B ω, Θ ω), K ω)) ⊗ₘ κ.comap (fun p ↦ selectSubtuple (Γ p.1) p.2)
        (measurable_selectSubtuple.comp (hΓ.prodMap measurable_id))) :
    mutualInfoRV W_rv (fun ω ↦ selectSubtuple (Γ (B ω, Θ ω)) (K ω)) P =
      mutualInfoRV W_rv Θ P + condMutualInfoRV W_rv B Θ P +
        condMutualInfoRV W_rv K (fun ω ↦ Γ (B ω, Θ ω)) P := by
  have hmarkov := mutualInfoRV_comp_eq_of_compProd
    (g := fun p : (βB × βΘ) × Selector N n ↦ selectSubtuple (Γ p.1) p.2)
    (measurable_selectSubtuple.comp (hΓ.prodMap measurable_id))
    ((hB.prodMk hΘ).prodMk hK) hW hlaw
  have hred := condMutualInfoRV_eq_of_indepFun_compProd hΓ measurable_selectSubtuple
    (hB.prodMk hΘ) hK hW hind hlaw
  change mutualInfoRV W_rv ((fun p : (βB × βΘ) × Selector N n ↦ selectSubtuple (Γ p.1) p.2) ∘
    fun ω ↦ ((B ω, Θ ω), K ω)) P = _
  rw [hmarkov, mutualInfoRV_prod_right_eq_add_condMutualInfoRV hW hK (hB.prodMk hΘ),
    mutualInfoRV_world_eq_add hW hB hΘ, hred]; rfl

/-- Real-valued rules-and-facts three-term mutual information decomposition (Markov-kernel learner)
when $I_P(W; S) \neq \infty$. -/
theorem threeMI_decompositionReal {B : Ω → βB} {Θ : Ω → βΘ} {K : Ω → Selector N n} {W_rv : Ω → W}
    {Γ : βB × βΘ → (Fin N → Z)} {κ : Kernel (Fin n → Z) W} [IsMarkovKernel κ]
    (hΓ : Measurable Γ) (hB : AEMeasurable B P) (hΘ : AEMeasurable Θ P)
    (hK : AEMeasurable K P) (hW : AEMeasurable W_rv P)
    (hind : K ⟂ᵢ[P] (fun ω ↦ (B ω, Θ ω)))
    (hlaw : P.map (fun ω ↦ (((B ω, Θ ω), K ω), W_rv ω)) =
      (P.map fun ω ↦ ((B ω, Θ ω), K ω)) ⊗ₘ κ.comap (fun p ↦ selectSubtuple (Γ p.1) p.2)
        (measurable_selectSubtuple.comp (hΓ.prodMap measurable_id)))
    (hfin : mutualInfoRV W_rv (fun ω ↦ selectSubtuple (Γ (B ω, Θ ω)) (K ω)) P ≠ ∞) :
    (mutualInfoRV W_rv (fun ω ↦ selectSubtuple (Γ (B ω, Θ ω)) (K ω)) P).toReal =
      (mutualInfoRV W_rv Θ P).toReal + condMutualInfoRVReal W_rv B Θ P +
        condMutualInfoRVReal W_rv K (fun ω ↦ Γ (B ω, Θ ω)) P := by
  have heq := threeMI_decomposition hΓ hB hΘ hK hW hind hlaw
  rw [heq] at hfin ⊢
  have h12 := (ENNReal.add_ne_top.mp hfin).1
  rw [ENNReal.toReal_add h12 (ENNReal.add_ne_top.mp hfin).2,
    ENNReal.toReal_add (ENNReal.add_ne_top.mp h12).1 (ENNReal.add_ne_top.mp h12).2,
    condMutualInfoRVReal_def, condMutualInfoRVReal_def]

/-- **Rules-and-facts three-term mutual information decomposition** (deterministic learner
$W = \mathcal{A}(\widetilde{Z}_K)$): for any measurable learning map $\mathcal{A} : (\mathrm{Fin}\,n
\to Z) \to W$ and selector $K$ independent of $(B, \Theta)$,
$I_P(\mathcal{A}(S); S) = I_P(\mathcal{A}(S); \Theta) + I_P(\mathcal{A}(S); B \mid \Theta) +
I_P(\mathcal{A}(S); K \mid \widetilde{Z})$. -/
theorem threeMI_decomposition_deterministic {B : Ω → βB} {Θ : Ω → βΘ} {K : Ω → Selector N n}
    {Γ : βB × βΘ → (Fin N → Z)} {A : (Fin n → Z) → W}
    (hΓ : Measurable Γ) (hA : Measurable A)
    (hB : AEMeasurable B P) (hΘ : AEMeasurable Θ P) (hK : AEMeasurable K P)
    (hind : K ⟂ᵢ[P] (fun ω ↦ (B ω, Θ ω))) :
    let S := fun ω ↦ selectSubtuple (Γ (B ω, Θ ω)) (K ω)
    let W_rv := fun ω ↦ A (S ω)
    mutualInfoRV W_rv S P =
      mutualInfoRV W_rv Θ P + condMutualInfoRV W_rv B Θ P +
        condMutualInfoRV W_rv K (fun ω ↦ Γ (B ω, Θ ω)) P := by
  intro S W_rv
  let g : (βB × βΘ) × Selector N n → (Fin n → Z) := fun p ↦ selectSubtuple (Γ p.1) p.2
  have hg : Measurable g := measurable_selectSubtuple.comp (hΓ.prodMap measurable_id)
  have hW : AEMeasurable W_rv P := (hA.comp hg).comp_aemeasurable ((hB.prodMk hΘ).prodMk hK)
  have hdet : (Kernel.deterministic A hA).comap g hg =
      Kernel.deterministic (A ∘ g) (hA.comp hg) := by
    ext p s hs
    rw [Kernel.comap_apply, Kernel.deterministic_apply' hA _ hs,
      Kernel.deterministic_apply' (hA.comp hg) p hs]; rfl
  have hlaw : P.map (fun ω ↦ (((B ω, Θ ω), K ω), W_rv ω)) =
      (P.map fun ω ↦ ((B ω, Θ ω), K ω)) ⊗ₘ (Kernel.deterministic A hA).comap g hg := by
    rw [hdet]; exact map_prod_deterministic ((hB.prodMk hΘ).prodMk hK) (hA.comp hg)
  exact threeMI_decomposition hΓ hB hΘ hK hW hind hlaw

/-- Real-valued rules-and-facts three-term decomposition for a deterministic learner
$W = \mathcal{A}(\widetilde{Z}_K)$ when $I_P(\mathcal{A}(S); S) \neq \infty$. -/
theorem threeMI_decompositionReal_deterministic {B : Ω → βB} {Θ : Ω → βΘ} {K : Ω → Selector N n}
    {Γ : βB × βΘ → (Fin N → Z)} {A : (Fin n → Z) → W}
    (hΓ : Measurable Γ) (hA : Measurable A)
    (hB : AEMeasurable B P) (hΘ : AEMeasurable Θ P) (hK : AEMeasurable K P)
    (hind : K ⟂ᵢ[P] (fun ω ↦ (B ω, Θ ω)))
    (hfin : mutualInfoRV (fun ω ↦ A (selectSubtuple (Γ (B ω, Θ ω)) (K ω)))
      (fun ω ↦ selectSubtuple (Γ (B ω, Θ ω)) (K ω)) P ≠ ∞) :
    let S := fun ω ↦ selectSubtuple (Γ (B ω, Θ ω)) (K ω)
    let W_rv := fun ω ↦ A (S ω)
    (mutualInfoRV W_rv S P).toReal =
      (mutualInfoRV W_rv Θ P).toReal + condMutualInfoRVReal W_rv B Θ P +
        condMutualInfoRVReal W_rv K (fun ω ↦ Γ (B ω, Θ ω)) P := by
  intro S W_rv
  have heq : mutualInfoRV W_rv S P = mutualInfoRV W_rv Θ P + condMutualInfoRV W_rv B Θ P +
      condMutualInfoRV W_rv K (fun ω ↦ Γ (B ω, Θ ω)) P :=
    threeMI_decomposition_deterministic hΓ hA hB hΘ hK hind
  change mutualInfoRV W_rv S P ≠ ∞ at hfin
  rw [heq] at hfin ⊢
  have h12 := (ENNReal.add_ne_top.mp hfin).1
  rw [ENNReal.toReal_add h12 (ENNReal.add_ne_top.mp hfin).2,
    ENNReal.toReal_add (ENNReal.add_ne_top.mp h12).1 (ENNReal.add_ne_top.mp h12).2,
    condMutualInfoRVReal_def, condMutualInfoRVReal_def]

/-- **Conditional separation of factual content from training selection**: under the rules-and-facts
Markov channel, $I_P(W; (B, K) \mid \Theta) = I_P(W; B \mid \Theta) + I_P(W; K \mid \widetilde{Z})$.
-/
theorem condMutualInfoRV_facts_selector_eq_add {B : Ω → βB} {Θ : Ω → βΘ}
    {K : Ω → Selector N n} {W_rv : Ω → W}
    {Γ : βB × βΘ → (Fin N → Z)} {κ : Kernel (Fin n → Z) W} [IsMarkovKernel κ]
    (hΓ : Measurable Γ) (hB : AEMeasurable B P) (hΘ : AEMeasurable Θ P)
    (hK : AEMeasurable K P) (hW : AEMeasurable W_rv P)
    (hind : K ⟂ᵢ[P] (fun ω ↦ (B ω, Θ ω)))
    (hlaw : P.map (fun ω ↦ (((B ω, Θ ω), K ω), W_rv ω)) =
      (P.map fun ω ↦ ((B ω, Θ ω), K ω)) ⊗ₘ κ.comap (fun p ↦ selectSubtuple (Γ p.1) p.2)
        (measurable_selectSubtuple.comp (hΓ.prodMap measurable_id))) :
    condMutualInfoRV W_rv (fun ω ↦ (B ω, K ω)) Θ P =
      condMutualInfoRV W_rv B Θ P + condMutualInfoRV W_rv K (fun ω ↦ Γ (B ω, Θ ω)) P := by
  have hswap : condMutualInfoRV W_rv K (fun ω ↦ (Θ ω, B ω)) P =
      condMutualInfoRV W_rv K (fun ω ↦ (B ω, Θ ω)) P :=
    condMutualInfoRV_comp_retraction_cond measurable_swap measurable_swap (fun _ ↦ Prod.swap_swap _)
      hW hK (hB.prodMk hΘ)
  have hred := condMutualInfoRV_eq_of_indepFun_compProd hΓ measurable_selectSubtuple
    (hB.prodMk hΘ) hK hW hind hlaw
  rw [condMutualInfoRV_prod_right_eq_add hW hB hK hΘ, hswap, hred]; rfl

/-- Real-valued conditional separation $I_P(W; (B, K) \mid \Theta) = I_P(W; B \mid \Theta) +
I_P(W; K \mid \widetilde{Z})$ when $I_P(W; (B, K) \mid \Theta) \neq \infty$. -/
theorem condMutualInfoRVReal_facts_selector_eq_add {B : Ω → βB} {Θ : Ω → βΘ}
    {K : Ω → Selector N n} {W_rv : Ω → W}
    {Γ : βB × βΘ → (Fin N → Z)} {κ : Kernel (Fin n → Z) W} [IsMarkovKernel κ]
    (hΓ : Measurable Γ) (hB : AEMeasurable B P) (hΘ : AEMeasurable Θ P)
    (hK : AEMeasurable K P) (hW : AEMeasurable W_rv P)
    (hind : K ⟂ᵢ[P] (fun ω ↦ (B ω, Θ ω)))
    (hlaw : P.map (fun ω ↦ (((B ω, Θ ω), K ω), W_rv ω)) =
      (P.map fun ω ↦ ((B ω, Θ ω), K ω)) ⊗ₘ κ.comap (fun p ↦ selectSubtuple (Γ p.1) p.2)
        (measurable_selectSubtuple.comp (hΓ.prodMap measurable_id)))
    (hfin : condMutualInfoRV W_rv (fun ω ↦ (B ω, K ω)) Θ P ≠ ∞) :
    condMutualInfoRVReal W_rv (fun ω ↦ (B ω, K ω)) Θ P =
      condMutualInfoRVReal W_rv B Θ P + condMutualInfoRVReal W_rv K (fun ω ↦ Γ (B ω, Θ ω)) P := by
  have heq := condMutualInfoRV_facts_selector_eq_add hΓ hB hΘ hK hW hind hlaw
  rw [condMutualInfoRVReal_def, heq]
  rw [heq] at hfin
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mp hfin).1 (ENNReal.add_ne_top.mp hfin).2,
    condMutualInfoRVReal_def, condMutualInfoRVReal_def]

end ThreeMI

/-! ### 2. All-atomic-observed training variant and conditioning dominance -/

/-- **Exact gap identity between world-conditioned and supersample-conditioned selector CMI**:
whenever $K$ is independent of $(B, \Theta)$ and $\widetilde{Z} = \Gamma(B, \Theta)$,
$I_P(W; K \mid (B, \Theta)) = I_P(W; K \mid \widetilde{Z}) +
I_P(K; (B, \Theta) \mid (\widetilde{Z}, W))$ for every measurable random variable $W$. -/
theorem condMutualInfoRV_world_eq_add {Ω βB βΘ βK γZ W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace βB] [MeasurableSpace βΘ] [MeasurableSpace βK]
    [MeasurableSpace γZ] [MeasurableSpace W]
    [StandardBorelSpace βB] [Nonempty βB] [StandardBorelSpace βΘ] [Nonempty βΘ]
    [StandardBorelSpace βK] [Nonempty βK] [StandardBorelSpace W] [Nonempty W]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W_rv : Ω → W} {K : Ω → βK} {B : Ω → βB} {Θ : Ω → βΘ} {Γ : βB × βΘ → γZ}
    (hΓ : Measurable Γ) (hW : AEMeasurable W_rv P) (hK : AEMeasurable K P)
    (hB : AEMeasurable B P) (hΘ : AEMeasurable Θ P) (hind : K ⟂ᵢ[P] (fun ω ↦ (B ω, Θ ω))) :
    condMutualInfoRV W_rv K (fun ω ↦ (B ω, Θ ω)) P =
      condMutualInfoRV W_rv K (fun ω ↦ Γ (B ω, Θ ω)) P +
        condMutualInfoRV K (fun ω ↦ (B ω, Θ ω)) (fun ω ↦ (Γ (B ω, Θ ω), W_rv ω)) P := by
  let U := fun ω ↦ (B ω, Θ ω)
  let Z_tilde := fun ω ↦ Γ (B ω, Θ ω)
  have hU : AEMeasurable U P := hB.prodMk hΘ
  have hZ : AEMeasurable Z_tilde P := hΓ.comp_aemeasurable hU
  have hswap_pair : condMutualInfoRV K (fun ω ↦ (U ω, W_rv ω)) Z_tilde P =
      condMutualInfoRV K (fun ω ↦ (W_rv ω, U ω)) Z_tilde P :=
    le_antisymm
      (condMutualInfoRV_comp_right_le (g := fun p : γZ × (W × (βB × βΘ)) ↦ (p.2.2, p.2.1))
        (by fun_prop) hK (hW.prodMk hU) hZ)
      (condMutualInfoRV_comp_right_le (g := fun p : γZ × ((βB × βΘ) × W) ↦ (p.2.2, p.2.1))
        (by fun_prop) hK (hU.prodMk hW) hZ)
  have hKU0 : condMutualInfoRV K U Z_tilde P = 0 := by
    rw [← nonpos_iff_eq_zero]
    have hle : mutualInfoRV K (fun ω ↦ (Z_tilde ω, U ω)) P ≤ mutualInfoRV K U P :=
      mutualInfoRV_comp_right_le (P := P) (f := fun u ↦ (Γ u, u))
        (hΓ.prodMk measurable_id) hK hU
    rw [(mutualInfoRV_eq_zero_iff_indepFun hK hU).mpr hind,
      mutualInfoRV_prod_right_eq_add_condMutualInfoRV hK hU hZ] at hle
    exact le_add_self.trans hle
  have hret : condMutualInfoRV K W_rv (fun ω ↦ (Z_tilde ω, U ω)) P = condMutualInfoRV K W_rv U P :=
    condMutualInfoRV_comp_retraction_cond (ι := fun u ↦ (Γ u, u)) (r := Prod.snd)
      (hΓ.prodMk measurable_id) measurable_snd (fun _ ↦ rfl) hK hW hU
  have h1 := condMutualInfoRV_prod_right_eq_add hK hU hW hZ
  have h2 := condMutualInfoRV_prod_right_eq_add hK hW hU hZ
  rw [hKU0, zero_add, hret, condMutualInfoRV_comm hK hW hU] at h1
  rw [condMutualInfoRV_comm hK hW hZ] at h2
  exact h1.symm.trans (hswap_pair.trans h2)

/-- **Conditioning dominance for selector CMI**: whenever $K$ is independent of $(B, \Theta)$ and
$\widetilde{Z} = \Gamma(B, \Theta)$,
$I_P(W; K \mid \widetilde{Z}) \le I_P(W; K \mid (B, \Theta))$. -/
theorem condMutualInfoRV_le_condMutualInfoRV_world {Ω βB βΘ βK γZ W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace βB] [MeasurableSpace βΘ] [MeasurableSpace βK]
    [MeasurableSpace γZ] [MeasurableSpace W]
    [StandardBorelSpace βB] [Nonempty βB] [StandardBorelSpace βΘ] [Nonempty βΘ]
    [StandardBorelSpace βK] [Nonempty βK] [StandardBorelSpace W] [Nonempty W]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W_rv : Ω → W} {K : Ω → βK} {B : Ω → βB} {Θ : Ω → βΘ} {Γ : βB × βΘ → γZ}
    (hΓ : Measurable Γ) (hW : AEMeasurable W_rv P) (hK : AEMeasurable K P)
    (hB : AEMeasurable B P) (hΘ : AEMeasurable Θ P) (hind : K ⟂ᵢ[P] (fun ω ↦ (B ω, Θ ω))) :
    condMutualInfoRV W_rv K (fun ω ↦ Γ (B ω, Θ ω)) P ≤
      condMutualInfoRV W_rv K (fun ω ↦ (B ω, Θ ω)) P := by
  rw [condMutualInfoRV_world_eq_add hΓ hW hK hB hΘ hind]
  exact le_self_add

section AllAtomicObserved

variable {Ω βB βΘ Z W : Type*} {N n : ℕ} [Nonempty (Selector N n)]
  [MeasurableSpace Ω] [MeasurableSpace βB] [MeasurableSpace βΘ]
  [MeasurableSpace Z] [MeasurableSpace W]
  [StandardBorelSpace βB] [Nonempty βB] [StandardBorelSpace W] [Nonempty W]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Exact decomposition for the all-atomic-observed training sample**
$S_{\mathrm{full}} = (B, \widetilde{Z}_K)$ under a Markov-kernel learner:
$I_P(W; (B, \widetilde{Z}_K)) = I_P(W; \Theta) + I_P(W; B \mid \Theta) +
I_P(W; K \mid (B, \Theta))$. -/
theorem allAtomicObserved_decomposition {B : Ω → βB} {Θ : Ω → βΘ}
    {K : Ω → Selector N n} {W_rv : Ω → W}
    {Γ : βB × βΘ → (Fin N → Z)} {κ : Kernel (βB × (Fin n → Z)) W} [IsMarkovKernel κ]
    (hΓ : Measurable Γ) (hB : AEMeasurable B P) (hΘ : AEMeasurable Θ P)
    (hK : AEMeasurable K P) (hW : AEMeasurable W_rv P)
    (hlaw : P.map (fun ω ↦ (((B ω, Θ ω), K ω), W_rv ω)) =
      (P.map fun ω ↦ ((B ω, Θ ω), K ω)) ⊗ₘ κ.comap (fun p ↦ (p.1.1, selectSubtuple (Γ p.1) p.2))
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_selectSubtuple.comp (hΓ.prodMap measurable_id)))) :
    mutualInfoRV W_rv (fun ω ↦ (B ω, selectSubtuple (Γ (B ω, Θ ω)) (K ω))) P =
      mutualInfoRV W_rv Θ P + condMutualInfoRV W_rv B Θ P +
        condMutualInfoRV W_rv K (fun ω ↦ (B ω, Θ ω)) P := by
  have hg : Measurable (fun p : (βB × βΘ) × Selector N n ↦ (p.1.1, selectSubtuple (Γ p.1) p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_selectSubtuple.comp (hΓ.prodMap measurable_id))
  have hmarkov := mutualInfoRV_comp_eq_of_compProd hg ((hB.prodMk hΘ).prodMk hK) hW hlaw
  change mutualInfoRV W_rv
    ((fun p : (βB × βΘ) × Selector N n ↦ (p.1.1, selectSubtuple (Γ p.1) p.2)) ∘
      fun ω ↦ ((B ω, Θ ω), K ω)) P = _
  rw [hmarkov, mutualInfoRV_prod_right_eq_add_condMutualInfoRV hW hK (hB.prodMk hΘ),
    mutualInfoRV_world_eq_add hW hB hΘ]

/-- **Exact decomposition for the all-atomic-observed training sample** under a deterministic
learner $W = \mathcal{A}(B, \widetilde{Z}_K)$. -/
theorem allAtomicObserved_decomposition_deterministic {B : Ω → βB} {Θ : Ω → βΘ}
    {K : Ω → Selector N n} {Γ : βB × βΘ → (Fin N → Z)} {A : βB × (Fin n → Z) → W}
    (hΓ : Measurable Γ) (hA : Measurable A)
    (hB : AEMeasurable B P) (hΘ : AEMeasurable Θ P) (hK : AEMeasurable K P) :
    let S_full := fun ω ↦ (B ω, selectSubtuple (Γ (B ω, Θ ω)) (K ω))
    let W_rv := fun ω ↦ A (S_full ω)
    mutualInfoRV W_rv S_full P =
      mutualInfoRV W_rv Θ P + condMutualInfoRV W_rv B Θ P +
        condMutualInfoRV W_rv K (fun ω ↦ (B ω, Θ ω)) P := by
  intro S_full W_rv
  let g : (βB × βΘ) × Selector N n → βB × (Fin n → Z) :=
    fun p ↦ (p.1.1, selectSubtuple (Γ p.1) p.2)
  have hg : Measurable g := (measurable_fst.comp measurable_fst).prodMk
    (measurable_selectSubtuple.comp (hΓ.prodMap measurable_id))
  have hW : AEMeasurable W_rv P := (hA.comp hg).comp_aemeasurable ((hB.prodMk hΘ).prodMk hK)
  have hdet : (Kernel.deterministic A hA).comap g hg =
      Kernel.deterministic (A ∘ g) (hA.comp hg) := by
    ext p s hs
    rw [Kernel.comap_apply, Kernel.deterministic_apply' hA _ hs,
      Kernel.deterministic_apply' (hA.comp hg) p hs]; rfl
  have hlaw : P.map (fun ω ↦ (((B ω, Θ ω), K ω), W_rv ω)) =
      (P.map fun ω ↦ ((B ω, Θ ω), K ω)) ⊗ₘ (Kernel.deterministic A hA).comap g hg := by
    rw [hdet]; exact map_prod_deterministic ((hB.prodMk hΘ).prodMk hK) (hA.comp hg)
  exact allAtomicObserved_decomposition hΓ hB hΘ hK hW hlaw

variable [StandardBorelSpace βΘ] [Nonempty βΘ]

/-- Real-valued conditioning dominance $I_P(W; K \mid \widetilde{Z}) \le I_P(W; K \mid (B, \Theta))$
for a finite selector $K : \Omega \to \mathrm{Selector}\,N\,n$. -/
theorem condMutualInfoRVReal_le_condMutualInfoRVReal_world
    {W_rv : Ω → W} {K : Ω → Selector N n} {B : Ω → βB} {Θ : Ω → βΘ} {Γ : βB × βΘ → (Fin N → Z)}
    (hΓ : Measurable Γ) (hW : AEMeasurable W_rv P) (hK : AEMeasurable K P)
    (hB : AEMeasurable B P) (hΘ : AEMeasurable Θ P) (hind : K ⟂ᵢ[P] (fun ω ↦ (B ω, Θ ω))) :
    condMutualInfoRVReal W_rv K (fun ω ↦ Γ (B ω, Θ ω)) P ≤
      condMutualInfoRVReal W_rv K (fun ω ↦ (B ω, Θ ω)) P := by
  have htop : condMutualInfoRV W_rv K (fun ω ↦ (B ω, Θ ω)) P ≠ ∞ := by
    rw [condMutualInfoRV_comm hW hK (hB.prodMk hΘ)]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (condMutualInfoRV_fintype_le_log_card hK hW (hB.prodMk hΘ))
  rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def]
  exact ENNReal.toReal_mono htop (condMutualInfoRV_le_condMutualInfoRV_world hΓ hW hK hB hΘ hind)

/-- **Three-term mutual information lower bound for the all-atomic-observed variant**
(Markov-kernel learner): when $S_{\mathrm{full}} = (B, \widetilde{Z}_K)$, $K$ is independent of
$(B, \Theta)$, and $W \mid (B, \Theta, K) \sim \kappa(S_{\mathrm{full}})$,
$I_P(W; \Theta) + I_P(W; B \mid \Theta) + I_P(W; K \mid \widetilde{Z}) \le
I_P(W; S_{\mathrm{full}})$. -/
theorem allAtomicObserved_ge_threeMI {B : Ω → βB} {Θ : Ω → βΘ}
    {K : Ω → Selector N n} {W_rv : Ω → W}
    {Γ : βB × βΘ → (Fin N → Z)} {κ : Kernel (βB × (Fin n → Z)) W} [IsMarkovKernel κ]
    (hΓ : Measurable Γ) (hB : AEMeasurable B P) (hΘ : AEMeasurable Θ P)
    (hK : AEMeasurable K P) (hW : AEMeasurable W_rv P)
    (hind : K ⟂ᵢ[P] (fun ω ↦ (B ω, Θ ω)))
    (hlaw : P.map (fun ω ↦ (((B ω, Θ ω), K ω), W_rv ω)) =
      (P.map fun ω ↦ ((B ω, Θ ω), K ω)) ⊗ₘ κ.comap (fun p ↦ (p.1.1, selectSubtuple (Γ p.1) p.2))
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_selectSubtuple.comp (hΓ.prodMap measurable_id)))) :
    mutualInfoRV W_rv Θ P + condMutualInfoRV W_rv B Θ P +
      condMutualInfoRV W_rv K (fun ω ↦ Γ (B ω, Θ ω)) P ≤
        mutualInfoRV W_rv (fun ω ↦ (B ω, selectSubtuple (Γ (B ω, Θ ω)) (K ω))) P := by
  rw [allAtomicObserved_decomposition hΓ hB hΘ hK hW hlaw]
  exact add_le_add le_rfl (condMutualInfoRV_le_condMutualInfoRV_world hΓ hW hK hB hΘ hind)

/-- Real-valued three-term mutual information lower bound for the all-atomic-observed variant
(Markov-kernel learner) when $I_P(W; S_{\mathrm{full}}) \neq \infty$. -/
theorem allAtomicObserved_ge_threeMIReal {B : Ω → βB} {Θ : Ω → βΘ}
    {K : Ω → Selector N n} {W_rv : Ω → W}
    {Γ : βB × βΘ → (Fin N → Z)} {κ : Kernel (βB × (Fin n → Z)) W} [IsMarkovKernel κ]
    (hΓ : Measurable Γ) (hB : AEMeasurable B P) (hΘ : AEMeasurable Θ P)
    (hK : AEMeasurable K P) (hW : AEMeasurable W_rv P)
    (hind : K ⟂ᵢ[P] (fun ω ↦ (B ω, Θ ω)))
    (hlaw : P.map (fun ω ↦ (((B ω, Θ ω), K ω), W_rv ω)) =
      (P.map fun ω ↦ ((B ω, Θ ω), K ω)) ⊗ₘ κ.comap (fun p ↦ (p.1.1, selectSubtuple (Γ p.1) p.2))
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_selectSubtuple.comp (hΓ.prodMap measurable_id))))
    (hfin : mutualInfoRV W_rv (fun ω ↦ (B ω, selectSubtuple (Γ (B ω, Θ ω)) (K ω))) P ≠ ∞) :
    (mutualInfoRV W_rv Θ P).toReal + condMutualInfoRVReal W_rv B Θ P +
      condMutualInfoRVReal W_rv K (fun ω ↦ Γ (B ω, Θ ω)) P ≤
        (mutualInfoRV W_rv (fun ω ↦ (B ω, selectSubtuple (Γ (B ω, Θ ω)) (K ω))) P).toReal := by
  have hle := allAtomicObserved_ge_threeMI hΓ hB hΘ hK hW hind hlaw
  have hlhs_fin := ne_top_of_le_ne_top hfin hle
  have h12 := (ENNReal.add_ne_top.mp hlhs_fin).1
  have hmono := ENNReal.toReal_mono hfin hle
  rwa [ENNReal.toReal_add h12 (ENNReal.add_ne_top.mp hlhs_fin).2,
    ENNReal.toReal_add (ENNReal.add_ne_top.mp h12).1 (ENNReal.add_ne_top.mp h12).2,
    ← condMutualInfoRVReal_def, ← condMutualInfoRVReal_def] at hmono

/-- **Three-term mutual information lower bound for the all-atomic-observed variant** under a
deterministic learner $W = \mathcal{A}(B, \widetilde{Z}_K)$. -/
theorem allAtomicObserved_ge_threeMI_deterministic {B : Ω → βB} {Θ : Ω → βΘ}
    {K : Ω → Selector N n} {Γ : βB × βΘ → (Fin N → Z)} {A : βB × (Fin n → Z) → W}
    (hΓ : Measurable Γ) (hA : Measurable A)
    (hB : AEMeasurable B P) (hΘ : AEMeasurable Θ P) (hK : AEMeasurable K P)
    (hind : K ⟂ᵢ[P] (fun ω ↦ (B ω, Θ ω))) :
    let S_full := fun ω ↦ (B ω, selectSubtuple (Γ (B ω, Θ ω)) (K ω))
    let W_rv := fun ω ↦ A (S_full ω)
    mutualInfoRV W_rv Θ P + condMutualInfoRV W_rv B Θ P +
      condMutualInfoRV W_rv K (fun ω ↦ Γ (B ω, Θ ω)) P ≤ mutualInfoRV W_rv S_full P := by
  intro S_full W_rv
  have hg : Measurable (fun p : (βB × βΘ) × Selector N n ↦ (p.1.1, selectSubtuple (Γ p.1) p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_selectSubtuple.comp (hΓ.prodMap measurable_id))
  have hW : AEMeasurable W_rv P := (hA.comp hg).comp_aemeasurable ((hB.prodMk hΘ).prodMk hK)
  have heq : mutualInfoRV W_rv S_full P = mutualInfoRV W_rv Θ P + condMutualInfoRV W_rv B Θ P +
      condMutualInfoRV W_rv K (fun ω ↦ (B ω, Θ ω)) P :=
    allAtomicObserved_decomposition_deterministic hΓ hA hB hΘ hK
  rw [heq]
  exact add_le_add le_rfl (condMutualInfoRV_le_condMutualInfoRV_world hΓ hW hK hB hΘ hind)

/-- Real-valued three-term mutual information lower bound for the all-atomic-observed variant under
a deterministic learner $W = \mathcal{A}(B, \widetilde{Z}_K)$ when
$I_P(\mathcal{A}(S_{\mathrm{full}}); S_{\mathrm{full}}) \neq \infty$. -/
theorem allAtomicObserved_ge_threeMIReal_deterministic {B : Ω → βB} {Θ : Ω → βΘ}
    {K : Ω → Selector N n} {Γ : βB × βΘ → (Fin N → Z)} {A : βB × (Fin n → Z) → W}
    (hΓ : Measurable Γ) (hA : Measurable A)
    (hB : AEMeasurable B P) (hΘ : AEMeasurable Θ P) (hK : AEMeasurable K P)
    (hind : K ⟂ᵢ[P] (fun ω ↦ (B ω, Θ ω)))
    (hfin : mutualInfoRV (fun ω ↦ A (B ω, selectSubtuple (Γ (B ω, Θ ω)) (K ω)))
      (fun ω ↦ (B ω, selectSubtuple (Γ (B ω, Θ ω)) (K ω))) P ≠ ∞) :
    let S_full := fun ω ↦ (B ω, selectSubtuple (Γ (B ω, Θ ω)) (K ω))
    let W_rv := fun ω ↦ A (S_full ω)
    (mutualInfoRV W_rv Θ P).toReal + condMutualInfoRVReal W_rv B Θ P +
      condMutualInfoRVReal W_rv K (fun ω ↦ Γ (B ω, Θ ω)) P ≤
        (mutualInfoRV W_rv S_full P).toReal := by
  intro S_full W_rv
  have hle : mutualInfoRV W_rv Θ P + condMutualInfoRV W_rv B Θ P +
      condMutualInfoRV W_rv K (fun ω ↦ Γ (B ω, Θ ω)) P ≤ mutualInfoRV W_rv S_full P :=
    allAtomicObserved_ge_threeMI_deterministic hΓ hA hB hΘ hK hind
  change mutualInfoRV W_rv S_full P ≠ ∞ at hfin
  have hlhs_fin := ne_top_of_le_ne_top hfin hle
  have h12 := (ENNReal.add_ne_top.mp hlhs_fin).1
  have hmono := ENNReal.toReal_mono hfin hle
  rwa [ENNReal.toReal_add h12 (ENNReal.add_ne_top.mp hlhs_fin).2,
    ENNReal.toReal_add (ENNReal.add_ne_top.mp h12).1 (ENNReal.add_ne_top.mp h12).2,
    ← condMutualInfoRVReal_def, ← condMutualInfoRVReal_def] at hmono

end AllAtomicObserved

/-! ### 3. Uniform Fano lower bound, binary KL representation, and monotonicity -/

section UniformFano

/-- Information-theoretic rule-recovery lower bound
$C_{\mathrm{rule}}(N_\Theta, \varepsilon_\Theta) = \log N_\Theta - h(\varepsilon_\Theta) -
\varepsilon_\Theta \log(N_\Theta - 1)$ for uniform $N_\Theta$-ary rule identification at error
rate $\varepsilon_\Theta$. -/
@[nolint defsWithUnderscore]
noncomputable def ruleInfoBound (N_Θ : ℕ) (ε_Θ : ℝ) : ℝ :=
  Real.log N_Θ - Real.binEntropy ε_Θ - ε_Θ * Real.log (N_Θ - 1)

/-- Definitional unfolding of `ruleInfoBound`. -/
theorem ruleInfoBound_def (N_Θ : ℕ) (ε_Θ : ℝ) :
    ruleInfoBound N_Θ ε_Θ = Real.log N_Θ - Real.binEntropy ε_Θ - ε_Θ * Real.log (N_Θ - 1) := by rfl

/-- At zero decoding error $\varepsilon_\Theta = 0$, $C_{\mathrm{rule}}(N_\Theta, 0) =
\log N_\Theta$. -/
@[simp, grind =]
theorem ruleInfoBound_zero (N_Θ : ℕ) : ruleInfoBound N_Θ 0 = Real.log N_Θ := by
  simp [ruleInfoBound_def]

private lemma randomGuess_eq_one_sub_inv {N_Θ : ℕ} (hN : 1 ≤ N_Θ) :
    ((N_Θ - 1 : ℕ) : ℝ) / (N_Θ : ℝ) = 1 - 1 / (N_Θ : ℝ) := by
  have hN_pos : (0 : ℝ) < N_Θ := Nat.cast_pos.mpr (by omega)
  rw [Nat.cast_sub hN, Nat.cast_one, sub_div, div_self hN_pos.ne']

private lemma randomGuess_mem_Ioo {N_Θ : ℕ} (hN : 2 ≤ N_Θ) :
    ((N_Θ - 1 : ℕ) : ℝ) / (N_Θ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hN_pos : (0 : ℝ) < N_Θ := Nat.cast_pos.mpr (by omega)
  have hsub_pos : (0 : ℝ) < (N_Θ - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  refine ⟨div_pos hsub_pos hN_pos, (div_lt_one hN_pos).mpr ?_⟩
  exact_mod_cast Nat.sub_lt (by omega) zero_lt_one

private lemma binEntropy_eq_neg_mul_log_sub (p : ℝ) :
    Real.binEntropy p = -p * Real.log p - (1 - p) * Real.log (1 - p) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]; ring

/-- At the uniform random-guessing error rate $((N_\Theta - 1) / N_\Theta)$,
$C_{\mathrm{rule}}$ vanishes. -/
theorem ruleInfoBound_div_pred {N_Θ : ℕ} (hN : 2 ≤ N_Θ) :
    ruleInfoBound N_Θ (((N_Θ - 1 : ℕ) : ℝ) / (N_Θ : ℝ)) = 0 := by
  have hN_pos : (0 : ℝ) < N_Θ := Nat.cast_pos.mpr (by omega)
  have hsub_pos : (0 : ℝ) < (N_Θ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N_Θ := by exact_mod_cast hN
    linarith
  set q := ((N_Θ - 1 : ℕ) : ℝ) / (N_Θ : ℝ)
  have hq_eq : q = ((N_Θ : ℝ) - 1) / (N_Θ : ℝ) := by
    dsimp [q]; rw [Nat.cast_sub (by omega : 1 ≤ N_Θ), Nat.cast_one]
  have h1q_eq : 1 - q = 1 / (N_Θ : ℝ) := by rw [hq_eq]; field_simp; ring
  have hlog_q : Real.log q = Real.log ((N_Θ : ℝ) - 1) - Real.log N_Θ := by
    rw [hq_eq, Real.log_div hsub_pos.ne' hN_pos.ne']
  have hlog_1q : Real.log (1 - q) = -Real.log N_Θ := by rw [h1q_eq, one_div, Real.log_inv]
  rw [ruleInfoBound_def, binEntropy_eq_neg_mul_log_sub, hlog_q, hlog_1q]; linarith

/-- At the uniform random-guessing error rate $1 - 1 / N_\Theta$, $C_{\mathrm{rule}}$ vanishes. -/
theorem ruleInfoBound_one_sub_inv {N_Θ : ℕ} (hN : 2 ≤ N_Θ) :
    ruleInfoBound N_Θ (1 - 1 / (N_Θ : ℝ)) = 0 := by
  rw [← randomGuess_eq_one_sub_inv (by omega), ruleInfoBound_div_pred hN]

/-- **Binary Kullback–Leibler representation of `ruleInfoBound`** in `ℝ≥0∞`: for $N_\Theta \ge 2$
and $p \in [0, 1]$,
$D_{\mathrm{KL}}(\mathrm{Bern}(p) \Vert \mathrm{Bern}((N_\Theta - 1) / N_\Theta)) =
\mathrm{ofReal}(C_{\mathrm{rule}}(N_\Theta, p))$. -/
theorem klDiv_bernoulliProb_eq_ofReal_ruleInfoBound {N_Θ : ℕ} (hN : 2 ≤ N_Θ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    klDiv (bernoulliProb p) (bernoulliProb (((N_Θ - 1 : ℕ) : ℝ) / (N_Θ : ℝ))) =
      ENNReal.ofReal (ruleInfoBound N_Θ p) := by
  set q := ((N_Θ - 1 : ℕ) : ℝ) / (N_Θ : ℝ)
  have hq : q ∈ Set.Ioo (0 : ℝ) 1 := randomGuess_mem_Ioo hN
  have hN_pos : (0 : ℝ) < N_Θ := Nat.cast_pos.mpr (by omega)
  have hsub_pos : (0 : ℝ) < (N_Θ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N_Θ := by exact_mod_cast hN
    linarith
  have hq_eq : q = ((N_Θ : ℝ) - 1) / (N_Θ : ℝ) := by
    dsimp [q]; rw [Nat.cast_sub (by omega : 1 ≤ N_Θ), Nat.cast_one]
  have h1q_eq : 1 - q = 1 / (N_Θ : ℝ) := by rw [hq_eq]; field_simp; ring
  rw [klDiv_bernoulliProb_of_mem_Ioo hp hq]; congr 1
  have h1 : p * Real.log (p / q) =
      p * Real.log p - p * (Real.log ((N_Θ : ℝ) - 1) - Real.log N_Θ) := by
    rcases hp.1.eq_or_lt with rfl | hp0; · simp
    rw [Real.log_div hp0.ne' hq.1.ne', hq_eq, Real.log_div hsub_pos.ne' hN_pos.ne']; ring
  have h2 : (1 - p) * Real.log ((1 - p) / (1 - q)) =
      (1 - p) * Real.log (1 - p) + (1 - p) * Real.log N_Θ := by
    rcases hp.2.eq_or_lt with rfl | hp1; · simp
    rw [Real.log_div (sub_pos.mpr hp1).ne' (sub_pos.mpr hq.2).ne', h1q_eq, one_div, Real.log_inv]
    ring
  rw [h1, h2, ruleInfoBound_def, binEntropy_eq_neg_mul_log_sub]; ring

/-- Binary Pinsker quadratic lower bound $2 (p - (1 - 1 / N_\Theta))^2 \le
C_{\mathrm{rule}}(N_\Theta, p)$ for $N_\Theta \ge 2$ and $p \in [0, 1]$. -/
theorem two_mul_sq_sub_le_ruleInfoBound {N_Θ : ℕ} (hN : 2 ≤ N_Θ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    2 * (p - (1 - 1 / (N_Θ : ℝ))) ^ 2 ≤ ruleInfoBound N_Θ p := by
  set q := ((N_Θ - 1 : ℕ) : ℝ) / (N_Θ : ℝ)
  have hq : q ∈ Set.Ioo (0 : ℝ) 1 := randomGuess_mem_Ioo hN
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq.1.le, hq.2.le⟩
  have hle := ofReal_two_mul_sq_sub_le_binaryKL ⟨p, hp⟩ ⟨q, hq_mem⟩
  rw [binaryKL_def, ← bernoulliProb_eq_bernoulliMeasure ⟨p, hp⟩,
    ← bernoulliProb_eq_bernoulliMeasure ⟨q, hq_mem⟩,
    klDiv_bernoulliProb_eq_ofReal_ruleInfoBound hN hp] at hle
  have hnn : 0 ≤ ruleInfoBound N_Θ p := by
    by_contra! hneg
    rw [ENNReal.ofReal_of_nonpos hneg.le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    have hpq : p = q := by nlinarith [sq_nonneg (p - q)]
    rw [hpq, ruleInfoBound_div_pred hN] at hneg
    exact lt_irrefl 0 hneg
  have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hnn] at hmono
  rwa [← randomGuess_eq_one_sub_inv (by omega)]

/-- Nonnegativity $0 \le C_{\mathrm{rule}}(N_\Theta, p)$ for $N_\Theta \ge 2$ and $p \in [0, 1]$. -/
theorem ruleInfoBound_nonneg {N_Θ : ℕ} (hN : 2 ≤ N_Θ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ruleInfoBound N_Θ p :=
  (by positivity : 0 ≤ 2 * (p - (1 - 1 / (N_Θ : ℝ))) ^ 2).trans
    (two_mul_sq_sub_le_ruleInfoBound hN hp)

/-- Real-valued binary KL representation of `ruleInfoBound` for $N_\Theta \ge 2$ and
$p \in [0, 1]$. -/
theorem ruleInfoBound_eq_toReal_klDiv {N_Θ : ℕ} (hN : 2 ≤ N_Θ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ruleInfoBound N_Θ p =
      (klDiv (bernoulliProb p) (bernoulliProb (((N_Θ - 1 : ℕ) : ℝ) / (N_Θ : ℝ)))).toReal := by
  rw [klDiv_bernoulliProb_eq_ofReal_ruleInfoBound hN hp,
    ENNReal.toReal_ofReal (ruleInfoBound_nonneg hN hp)]

/-- Characterization of zero rule-information bound on $[0, 1]$: for $N_\Theta \ge 2$,
$C_{\mathrm{rule}}(N_\Theta, p) = 0$ if and only if $p = 1 - 1 / N_\Theta$. -/
theorem ruleInfoBound_eq_zero_iff {N_Θ : ℕ} (hN : 2 ≤ N_Θ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ruleInfoBound N_Θ p = 0 ↔ p = 1 - 1 / (N_Θ : ℝ) := by
  refine ⟨fun h0 ↦ ?_, fun hp_eq ↦ hp_eq ▸ ruleInfoBound_one_sub_inv hN⟩
  have hsq := two_mul_sq_sub_le_ruleInfoBound hN hp
  rw [h0] at hsq
  nlinarith [sq_nonneg (p - (1 - 1 / (N_Θ : ℝ)))]

/-- Strict positivity $0 < C_{\mathrm{rule}}(N_\Theta, \varepsilon_\Theta)$ whenever
$\varepsilon_\Theta \in [0, 1]$ differs from the random-guessing rate $1 - 1 / N_\Theta$. -/
theorem ruleInfoBound_pos_of_ne {N_Θ : ℕ} (hN : 2 ≤ N_Θ)
    {ε_Θ : ℝ} (hε : ε_Θ ∈ Set.Icc (0 : ℝ) 1) (hne : ε_Θ ≠ 1 - 1 / (N_Θ : ℝ)) :
    0 < ruleInfoBound N_Θ ε_Θ :=
  lt_of_le_of_ne (ruleInfoBound_nonneg hN hε)
    (fun h0 ↦ hne ((ruleInfoBound_eq_zero_iff hN hε).mp h0.symm))

/-- **Strict positivity above random guessing**: for $N_\Theta \ge 2$ and
$1 - 1 / N_\Theta < \varepsilon_\Theta \le 1$,
$0 < C_{\mathrm{rule}}(N_\Theta, \varepsilon_\Theta)$. -/
theorem ruleInfoBound_pos_of_gt {N_Θ : ℕ} (hN : 2 ≤ N_Θ)
    {ε_Θ : ℝ} (hgt : 1 - 1 / (N_Θ : ℝ) < ε_Θ) (hle : ε_Θ ≤ 1) :
    0 < ruleInfoBound N_Θ ε_Θ := by
  have hq_pos : 0 < 1 - 1 / (N_Θ : ℝ) := by
    rw [← randomGuess_eq_one_sub_inv (by omega)]; exact (randomGuess_mem_Ioo hN).1
  exact ruleInfoBound_pos_of_ne hN ⟨(hq_pos.trans hgt).le, hle⟩ hgt.ne'

/-- Strict positivity below random guessing: for $N_\Theta \ge 2$ and
$0 \le \varepsilon_\Theta < 1 - 1 / N_\Theta$,
$0 < C_{\mathrm{rule}}(N_\Theta, \varepsilon_\Theta)$. -/
theorem ruleInfoBound_pos_of_lt {N_Θ : ℕ} (hN : 2 ≤ N_Θ)
    {ε_Θ : ℝ} (h0 : 0 ≤ ε_Θ) (hlt : ε_Θ < 1 - 1 / (N_Θ : ℝ)) :
    0 < ruleInfoBound N_Θ ε_Θ := by
  have hq_lt1 : 1 - 1 / (N_Θ : ℝ) < 1 := by
    rw [← randomGuess_eq_one_sub_inv (by omega)]; exact (randomGuess_mem_Ioo hN).2
  exact ruleInfoBound_pos_of_ne hN ⟨h0, (hlt.trans hq_lt1).le⟩ hlt.ne

private lemma ruleInfoBound_convex_le {N_Θ : ℕ} (hN : 2 ≤ N_Θ)
    {p t : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ruleInfoBound N_Θ (t * p + (1 - t) * (((N_Θ - 1 : ℕ) : ℝ) / (N_Θ : ℝ))) ≤
      t * ruleInfoBound N_Θ p := by
  set q := ((N_Θ - 1 : ℕ) : ℝ) / (N_Θ : ℝ)
  have hq_Ioo : q ∈ Set.Ioo (0 : ℝ) 1 := randomGuess_mem_Ioo hN
  have hq_Icc : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq_Ioo.1.le, hq_Ioo.2.le⟩
  set m := t * p + (1 - t) * q
  have hm_Icc : m ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨add_nonneg (mul_nonneg ht.1 hp.1) (mul_nonneg (sub_nonneg.mpr ht.2) hq_Icc.1),
     by nlinarith [ht.1, ht.2, hp.2, hq_Icc.2]⟩
  let a : ℝ≥0 := ⟨t, ht.1⟩
  let b : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr ht.2⟩
  have ha_ofReal : ENNReal.ofReal t = a := ENNReal.ofReal_eq_coe_nnreal ht.1
  have hab : a + b = 1 := by ext; change t + (1 - t) = 1; ring
  have hmix : bernoulliProb m = a • bernoulliProb p + b • bernoulliProb q := by
    change bernoulliProb (t * p + (1 - t) * q) = _
    rw [← binaryMixtureMeasure_bernoulliProb ht hp hq_Icc, binaryMixtureMeasure_def,
      ENNReal.ofReal_eq_coe_nnreal ht.1, ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr ht.2),
      ENNReal.smul_def, ENNReal.smul_def, Measure.coe_nnreal_smul, Measure.coe_nnreal_smul]
    rfl
  have hq_nn : bernoulliProb q = a • bernoulliProb q + b • bernoulliProb q := by
    rw [← add_smul, hab, one_smul]
  have hconv := klDiv_smul_add_smul_le_add
    (μ₁ := bernoulliProb p) (μ₂ := bernoulliProb q)
    (ν₁ := bernoulliProb q) (ν₂ := bernoulliProb q) hab
  rw [← hmix, ← hq_nn, klDiv_self, mul_zero, add_zero,
    klDiv_bernoulliProb_eq_ofReal_ruleInfoBound hN hm_Icc,
    klDiv_bernoulliProb_eq_ofReal_ruleInfoBound hN hp,
    ← ha_ofReal, ← ENNReal.ofReal_mul ht.1] at hconv
  have hm_mono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hconv
  rwa [ENNReal.toReal_ofReal (ruleInfoBound_nonneg hN hm_Icc),
    ENNReal.toReal_ofReal (mul_nonneg ht.1 (ruleInfoBound_nonneg hN hp))] at hm_mono

/-- **Strict monotonicity (decreasing) below the random-guessing threshold**: for $N_\Theta \ge 2$,
`ruleInfoBound N_Θ` is strictly decreasing on $[0, 1 - 1 / N_\Theta]$. -/
theorem ruleInfoBound_strictAntiOn {N_Θ : ℕ} (hN : 2 ≤ N_Θ) :
    StrictAntiOn (ruleInfoBound N_Θ) (Set.Icc 0 (1 - 1 / (N_Θ : ℝ))) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  set q := ((N_Θ - 1 : ℕ) : ℝ) / (N_Θ : ℝ)
  have hq_eq : q = 1 - 1 / (N_Θ : ℝ) := randomGuess_eq_one_sub_inv (by omega)
  have hq_Ioo : q ∈ Set.Ioo (0 : ℝ) 1 := randomGuess_mem_Ioo hN
  have hp₂_le_q : p₂ ≤ q := hq_eq ▸ hp₂.2
  have hp₁_lt_q : p₁ < q := hp₁₂.trans_le hp₂_le_q
  set t := (q - p₂) / (q - p₁)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp₂_le_q) (sub_pos.mpr hp₁_lt_q).le
  have ht_lt1 : t < 1 := (div_lt_one (sub_pos.mpr hp₁_lt_q)).mpr (by linarith)
  have hcomb : t * p₁ + (1 - t) * q = p₂ := by
    dsimp [t]; have := (sub_pos.mpr hp₁_lt_q).ne'; field_simp; ring
  have hle := ruleInfoBound_convex_le hN ⟨hp₁.1, hp₁_lt_q.le.trans hq_Ioo.2.le⟩ ⟨ht0, ht_lt1.le⟩
  rw [hcomb] at hle
  have hpos := ruleInfoBound_pos_of_lt hN hp₁.1 (hq_eq ▸ hp₁_lt_q)
  nlinarith

/-- **Monotonicity (antitone) of `ruleInfoBound` below the random-guessing threshold**: for
$N_\Theta \ge 2$, `ruleInfoBound N_Θ` is antitone on $[0, 1 - 1 / N_\Theta]$. -/
theorem ruleInfoBound_antitoneOn {N_Θ : ℕ} (hN : 2 ≤ N_Θ) :
    AntitoneOn (ruleInfoBound N_Θ) (Set.Icc 0 (1 - 1 / (N_Θ : ℝ))) :=
  (ruleInfoBound_strictAntiOn hN).antitoneOn

/-- **Strict monotonicity (increasing) above the random-guessing threshold**: for $N_\Theta \ge 2$,
`ruleInfoBound N_Θ` is strictly increasing on $[1 - 1 / N_\Theta, 1]$. -/
theorem ruleInfoBound_strictMonoOn {N_Θ : ℕ} (hN : 2 ≤ N_Θ) :
    StrictMonoOn (ruleInfoBound N_Θ) (Set.Icc (1 - 1 / (N_Θ : ℝ)) 1) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  set q := ((N_Θ - 1 : ℕ) : ℝ) / (N_Θ : ℝ)
  have hq_eq : q = 1 - 1 / (N_Θ : ℝ) := randomGuess_eq_one_sub_inv (by omega)
  have hq_Ioo : q ∈ Set.Ioo (0 : ℝ) 1 := randomGuess_mem_Ioo hN
  have hq_le_p₁ : q ≤ p₁ := hq_eq.symm ▸ hp₁.1
  have hq_lt_p₂ : q < p₂ := hq_le_p₁.trans_lt hp₁₂
  set t := (p₁ - q) / (p₂ - q)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hq_le_p₁) (sub_pos.mpr hq_lt_p₂).le
  have ht_lt1 : t < 1 := (div_lt_one (sub_pos.mpr hq_lt_p₂)).mpr (by linarith)
  have hcomb : t * p₂ + (1 - t) * q = p₁ := by
    dsimp [t]; have := (sub_pos.mpr hq_lt_p₂).ne'; field_simp; ring
  have hle := ruleInfoBound_convex_le hN ⟨hq_Ioo.1.le.trans hq_lt_p₂.le, hp₂.2⟩ ⟨ht0, ht_lt1.le⟩
  rw [hcomb] at hle
  have hpos := ruleInfoBound_pos_of_gt hN (hq_eq ▸ hq_lt_p₂) hp₂.2
  nlinarith

section FanoRV

variable {Ω W : Type*} {N_Θ : ℕ} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Exact-error uniform Fano inequality** in `ℝ≥0∞`: over any measurable space $W$, if
$\Theta \sim \mathrm{Unif}(\mathrm{Fin}\,N_\Theta)$ ($N_\Theta \ge 2$) and
$\widehat{\Theta} : W \to \mathrm{Fin}\,N_\Theta$ is measurable with exact error probability
$p_e = \mathbb{P}(\widehat{\Theta}(W) \neq \Theta)$, then
$\mathrm{ofReal}(C_{\mathrm{rule}}(N_\Theta, p_e)) \le I_P(W; \Theta)$. -/
theorem ofReal_ruleInfoBound_errorProb_le_mutualInfoRV
    {W_rv : Ω → W} {Θ : Ω → Fin N_Θ} {Θ_hat : W → Fin N_Θ}
    (hN : 2 ≤ N_Θ)
    (hW : AEMeasurable W_rv P) (hΘ : AEMeasurable Θ P) (hΘ_hat : Measurable Θ_hat)
    (hunif : P.map Θ = uniformOn (Set.univ : Set (Fin N_Θ))) :
    ENNReal.ofReal (ruleInfoBound N_Θ (P.real {ω | Θ_hat (W_rv ω) ≠ Θ ω})) ≤
      mutualInfoRV W_rv Θ P := by
  have : Nonempty (Fin N_Θ) := Fin.pos_iff_nonempty.mp (by omega)
  have : IsProbabilityMeasure (P.map W_rv) := isProbMap hW
  let u : Measure (Fin N_Θ) := uniformOn (Set.univ : Set (Fin N_Θ))
  have : IsProbabilityMeasure u := instIsProbabilityMeasure_uniformOn_univ
  have : IsProbabilityMeasure (P.map fun ω ↦ (W_rv ω, Θ ω)) := isProbMap (hW.prodMk hΘ)
  let errInd : W × Fin N_Θ → Bool := fun p ↦ decide (Θ_hat p.1 ≠ p.2)
  have herrInd : Measurable errInd := by
    refine measurable_to_bool ?_
    rw [show errInd ⁻¹' ({true} : Set Bool) =
      ⋃ i : Fin N_Θ, (Θ_hat ⁻¹' ({i}ᶜ)) ×ˢ ({i} : Set (Fin N_Θ)) by ext ⟨w, θ⟩; simp [errInd]]
    exact MeasurableSet.iUnion fun i ↦
      (hΘ_hat (measurableSet_singleton i).compl).prod (measurableSet_singleton i)
  have hmap_joint : (P.map fun ω ↦ (W_rv ω, Θ ω)).map errInd =
      bernoulliProb (P.real {ω | Θ_hat (W_rv ω) ≠ Θ ω}) := by
    have herr_ae : AEMeasurable (fun ω ↦ decide (Θ_hat (W_rv ω) ≠ Θ ω)) P :=
      herrInd.comp_aemeasurable (hW.prodMk hΘ)
    have hcomp : (P.map fun ω ↦ (W_rv ω, Θ ω)).map errInd =
        P.map (fun ω ↦ decide (Θ_hat (W_rv ω) ≠ Θ ω)) := by
      rw [AEMeasurable.map_map_of_aemeasurable herrInd.aemeasurable (hW.prodMk hΘ)]; rfl
    have : IsProbabilityMeasure (P.map fun ω ↦ decide (Θ_hat (W_rv ω) ≠ Θ ω)) := isProbMap herr_ae
    rw [hcomp, measure_bool_eq_bernoulliProb (P.map fun ω ↦ decide (Θ_hat (W_rv ω) ≠ Θ ω))]
    congr 1
    rw [Measure.real, Measure.map_apply_of_aemeasurable herr_ae (measurableSet_singleton true),
      show (fun ω ↦ decide (Θ_hat (W_rv ω) ≠ Θ ω)) ⁻¹' ({true} : Set Bool) =
        {ω | Θ_hat (W_rv ω) ≠ Θ ω} by ext ω; simp, Measure.real]
  have hmap_prod : ((P.map W_rv).prod u).map errInd =
      bernoulliProb (((N_Θ - 1 : ℕ) : ℝ) / (N_Θ : ℝ)) := by
    have : IsProbabilityMeasure (((P.map W_rv).prod u).map errInd) :=
      isProbMap herrInd.aemeasurable
    rw [measure_bool_eq_bernoulliProb (((P.map W_rv).prod u).map errInd)]
    congr 1
    rw [Measure.real, Measure.map_apply herrInd (measurableSet_singleton true),
      Measure.prod_apply (herrInd (measurableSet_singleton true))]
    have hconst : ∀ w : W, u (Prod.mk w ⁻¹' (errInd ⁻¹' ({true} : Set Bool))) =
        ((N_Θ - 1 : ℕ) : ℝ≥0∞) / (N_Θ : ℝ≥0∞) := fun w ↦ by
      have hsec : Prod.mk w ⁻¹' (errInd ⁻¹' ({true} : Set Bool)) =
          ((Finset.univ.erase (Θ_hat w) : Finset (Fin N_Θ)) : Set (Fin N_Θ)) := by
        ext θ; simp [errInd, ne_comm]
      rw [hsec, show (u : Measure (Fin N_Θ)) = uniformOn Set.univ from rfl, uniformOn_univ,
        Measure.count_apply_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    simp_rw [hconst, lintegral_const, measure_univ, mul_one, ENNReal.toReal_div,
      ENNReal.toReal_natCast]
  have hdpe := klDiv_map_le (P.map fun ω ↦ (W_rv ω, Θ ω)) ((P.map W_rv).prod u) herrInd
  rw [hmap_joint, hmap_prod,
    klDiv_bernoulliProb_eq_ofReal_ruleInfoBound hN ⟨measureReal_nonneg, measureReal_le_one⟩] at hdpe
  refine hdpe.trans_eq ?_
  rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk₀ hW hΘ,
    Measure.snd_map_prodMk₀ hW hΘ, hunif]

/-- **Exact-error uniform Fano inequality** in `ℝ` (unconditional finiteness): over any measurable
space $W$, if $\Theta \sim \mathrm{Unif}(\mathrm{Fin}\,N_\Theta)$ ($N_\Theta \ge 2$) and
$\widehat{\Theta} : W \to \mathrm{Fin}\,N_\Theta$ is measurable, then
$C_{\mathrm{rule}}(N_\Theta, \mathbb{P}(\widehat{\Theta}(W) \neq \Theta)) \le
(I_P(W; \Theta)).\mathrm{toReal}$. -/
theorem ruleInfoBound_errorProb_le_mutualInfoRV
    {W_rv : Ω → W} {Θ : Ω → Fin N_Θ} {Θ_hat : W → Fin N_Θ}
    (hN : 2 ≤ N_Θ)
    (hW : AEMeasurable W_rv P) (hΘ : AEMeasurable Θ P) (hΘ_hat : Measurable Θ_hat)
    (hunif : P.map Θ = uniformOn (Set.univ : Set (Fin N_Θ))) :
    ruleInfoBound N_Θ (P.real {ω | Θ_hat (W_rv ω) ≠ Θ ω}) ≤
      (mutualInfoRV W_rv Θ P).toReal := by
  have : Nonempty (Fin N_Θ) := Fin.pos_iff_nonempty.mp (by omega)
  have htop : mutualInfoRV W_rv Θ P ≠ ∞ := by
    rw [mutualInfoRV_comm hW hΘ]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mutualInfoRV_fintype_le_log_card hΘ hW)
  have hm := ENNReal.toReal_mono htop
    (ofReal_ruleInfoBound_errorProb_le_mutualInfoRV hN hW hΘ hΘ_hat hunif)
  rwa [ENNReal.toReal_ofReal
    (ruleInfoBound_nonneg hN ⟨measureReal_nonneg, measureReal_le_one⟩)] at hm

/-- **Uniform Fano inequality under an error-rate upper bound** in `ℝ≥0∞`: if
$\Theta \sim \mathrm{Unif}(\mathrm{Fin}\,N_\Theta)$ ($N_\Theta \ge 2$),
$\mathbb{P}(\widehat{\Theta}(W) \neq \Theta) \le \varepsilon_\Theta$, and
$\varepsilon_\Theta \le 1 - 1 / N_\Theta$, then
$\mathrm{ofReal}(C_{\mathrm{rule}}(N_\Theta, \varepsilon_\Theta)) \le I_P(W; \Theta)$. -/
theorem ofReal_ruleInfoBound_le_mutualInfoRV
    {W_rv : Ω → W} {Θ : Ω → Fin N_Θ} {Θ_hat : W → Fin N_Θ} {ε_Θ : ℝ}
    (hN : 2 ≤ N_Θ)
    (hW : AEMeasurable W_rv P) (hΘ : AEMeasurable Θ P) (hΘ_hat : Measurable Θ_hat)
    (hunif : P.map Θ = uniformOn (Set.univ : Set (Fin N_Θ)))
    (herr : P.real {ω | Θ_hat (W_rv ω) ≠ Θ ω} ≤ ε_Θ)
    (hε : ε_Θ ≤ 1 - 1 / (N_Θ : ℝ)) :
    ENNReal.ofReal (ruleInfoBound N_Θ ε_Θ) ≤ mutualInfoRV W_rv Θ P := by
  have hpe0 : 0 ≤ P.real {ω | Θ_hat (W_rv ω) ≠ Θ ω} := measureReal_nonneg
  have hmono := ruleInfoBound_antitoneOn hN ⟨hpe0, herr.trans hε⟩ ⟨hpe0.trans herr, hε⟩ herr
  exact (ENNReal.ofReal_le_ofReal hmono).trans
    (ofReal_ruleInfoBound_errorProb_le_mutualInfoRV hN hW hΘ hΘ_hat hunif)

/-- **Uniform Fano inequality under an error-rate upper bound** in `ℝ`: if
$\Theta \sim \mathrm{Unif}(\mathrm{Fin}\,N_\Theta)$ ($N_\Theta \ge 2$),
$\mathbb{P}(\widehat{\Theta}(W) \neq \Theta) \le \varepsilon_\Theta$, and
$\varepsilon_\Theta \le 1 - 1 / N_\Theta$, then
$C_{\mathrm{rule}}(N_\Theta, \varepsilon_\Theta) \le (I_P(W; \Theta)).\mathrm{toReal}$. -/
theorem ruleInfoBound_le_mutualInfoRV
    {W_rv : Ω → W} {Θ : Ω → Fin N_Θ} {Θ_hat : W → Fin N_Θ} {ε_Θ : ℝ}
    (hN : 2 ≤ N_Θ)
    (hW : AEMeasurable W_rv P) (hΘ : AEMeasurable Θ P) (hΘ_hat : Measurable Θ_hat)
    (hunif : P.map Θ = uniformOn (Set.univ : Set (Fin N_Θ)))
    (herr : P.real {ω | Θ_hat (W_rv ω) ≠ Θ ω} ≤ ε_Θ)
    (hε : ε_Θ ≤ 1 - 1 / (N_Θ : ℝ)) :
    ruleInfoBound N_Θ ε_Θ ≤ (mutualInfoRV W_rv Θ P).toReal := by
  have hpe0 : 0 ≤ P.real {ω | Θ_hat (W_rv ω) ≠ Θ ω} := measureReal_nonneg
  exact (ruleInfoBound_antitoneOn hN ⟨hpe0, herr.trans hε⟩ ⟨hpe0.trans herr, hε⟩ herr).trans
    (ruleInfoBound_errorProb_le_mutualInfoRV hN hW hΘ hΘ_hat hunif)

end FanoRV

end UniformFano

end Papers.arxiv_2610_16233
