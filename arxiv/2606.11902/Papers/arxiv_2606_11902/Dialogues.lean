module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christina Pawlowitsch, Stefan Schrott,
   Daniel Toneian, "Delta-Epsilon-Common Knowledge and Quantitative Agreement Theorems",
   arXiv:2606.11902 (v1), https://arxiv.org/abs/2606.11902. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11902.RandomVariables
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.Kernel.CondExpKernel
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import Mathlib.Probability.Martingale.Convergence
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable

/-!
# Bayesian Dialogues and Approximate Convergence of Posteriors

This module formalizes Section 5 of Pawlowitsch, Schrott, and Toneian (`arXiv:2606.11902v1`),
developing Nielsen's dynamic dialogue agreement theorem, quantitative $\varepsilon$-dialogue
convergence of posteriors in $L^2$ and almost surely, and the noisy-channel communication example
under standard Lean axioms.

## Main declarations

- **Lévy upward convergence**: `tendsto_condExp_ae_iSup` and `tendsto_integral_condExp_sub_sq_iSup`,
  establishing almost-sure and $L^2$ convergence of $(\mu[X \mid \mathcal{F}_n])_{n \in \mathbb{N}}$
  to $\mu[X \mid \bigsqcup_k \mathcal{F}_k]$.
- **Nielsen's dialogue theorem**: `theo_dialog_nielsen` (`\label{theo:dialog_nielsen}`), proving
  almost-sure convergence of $\mu[X \mid \mathcal{G}^1_n]$ and $\mu[X \mid \mathcal{G}^2_n]$ to
  the same limit whenever each individual's posterior at time $n$ is common information at some
  later time $m > n$.
- **Quantitative $\varepsilon$-dialogue theorem**: `tendsto_iterated_integral_condVar`,
  `theo_dialoge_epsilon` (`\label{theo:dialoge_epsilon}`), and `cor_dialoge_zero` (Corollary 5.3),
  showing that $\lim_{n \to \infty} \lim_{m \to \infty} \mathbb{E}[\mathrm{Var}(\mathbb{E}[X \mid
  \mathcal{G}^i_n] \mid \mathcal{G}^j_m)] \le \varepsilon$ implies
  $\mathbb{E}[(\mathbb{E}[X \mid \mathcal{G}^1_\infty] - \mathbb{E}[X \mid \mathcal{G}^2_\infty])^2]
  \le 2\sqrt{\varepsilon\,\mathrm{Var}(X)}$, with almost-sure agreement when $\varepsilon = 0$.
- **Communication with noise**: `noisyDialogueFiltration₁`, `noisyDialogueFiltration₂`, and
  `ex_com_noise` (`\label{ex:com_noise}`), bounding the asymptotic posterior discrepancy under
  noisy posterior exchanges with noise variance at most $\varepsilon$.

## Source correspondence

Source file: `arxiv_version.tex` (`arXiv:2606.11902v1`):

- Section 5.1:
  - `\label{theo:dialog_nielsen}`: `theo_dialog_nielsen`.
  - `\label{theo:dialoge_epsilon}`: `theo_dialoge_epsilon`, `tendsto_iterated_integral_condVar`.
  - Corollary 5.3: `cor_dialoge_zero`.
- Section 5.2:
  - `\label{ex:com_noise}`: `noisyDialogueFiltration₁`, `noisyDialogueFiltration₂`, `ex_com_noise`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2606_11902

/-! ### Section 5.1: Lévy Upward Convergence and Nielsen's Dialogue Theorem -/

section NielsenDialogue

private theorem limitProcess_condExp_ae_eq_condExp_iSup {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀)
    {X : Ω → ℝ} (hX : Integrable X μ) :
    ℱ.limitProcess (fun n ↦ μ[X | ℱ n]) μ =ᵐ[μ] μ[X | ⨆ n, ℱ n] := by
  let L : Ω → ℝ := ℱ.limitProcess (fun n ↦ μ[X | ℱ n]) μ
  have hmart : Martingale (fun n ↦ μ[X | ℱ n]) ℱ μ := martingale_condExp X ℱ μ
  have hui : UniformIntegrable (fun n ↦ μ[X | ℱ n]) 1 μ :=
    hX.uniformIntegrable_condExp fun n ↦ ℱ.le n
  have hL_sm : StronglyMeasurable[⨆ n, ℱ n] L := Filtration.stronglyMeasurable_limitProcess
  have hL_int : Integrable L μ := by
    have hbnd : (⨆ n, eLpNorm (μ[X | ℱ n]) 1 μ) < ∞ := by
      refine lt_of_le_of_lt (b := eLpNorm X 1 μ) (iSup_le fun n ↦ ?_) ?_
      · exact eLpNorm_condExp_le_eLpNorm X le_rfl
      · exact lt_top_iff_ne_top.2 (memLp_one_iff_integrable.2 hX).eLpNorm_ne_top
    exact memLp_one_iff_integrable.1 (hmart.submartingale.memLp_limitProcess hbnd)
  have hbasic : ∀ (n : ℕ) (s : Set Ω), MeasurableSet[ℱ n] s →
      ∫ ω in s, L ω ∂μ = ∫ ω in s, X ω ∂μ := by
    intro n s hs
    have hae : (μ[X | ℱ n]) =ᵐ[μ] μ[L | ℱ n] := hmart.ae_eq_condExp_limitProcess hui n
    calc ∫ ω in s, L ω ∂μ
        = ∫ ω in s, (μ[L | ℱ n]) ω ∂μ := (setIntegral_condExp (ℱ.le n) hL_int hs).symm
      _ = ∫ ω in s, (μ[X | ℱ n]) ω ∂μ :=
          setIntegral_congr_ae (ℱ.le n s hs) (hae.symm.mono fun _ h _ ↦ h)
      _ = ∫ ω in s, X ω ∂μ := setIntegral_condExp (ℱ.le n) hX hs
  have hpi : IsPiSystem {s : Set Ω | ∃ n, MeasurableSet[ℱ n] s} := by
    rw [Set.ofPred_exists]
    exact isPiSystem_iUnion_of_monotone _ (fun n ↦ (ℱ n).isPiSystem_measurableSet)
      fun _ _ h ↦ ℱ.mono h
  have hset : ∀ (s : Set Ω), MeasurableSet[⨆ n, ℱ n] s →
      ∫ ω in s, L ω ∂μ = ∫ ω in s, X ω ∂μ := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter
        (MeasurableSpace.measurableSpace_iSup_eq fun n ↦ ℱ n) hpi with
    | empty => simp only [Measure.restrict_empty, integral_zero_measure]
    | basic t ht => rcases ht with ⟨n, hn⟩; exact hbasic n t hn
    | compl t htm ih =>
      have htm₀ : MeasurableSet[m₀] t := iSup_le ℱ.le t htm
      have huniv := hbasic 0 Set.univ MeasurableSet.univ
      simp only [setIntegral_univ] at huniv
      rw [setIntegral_compl htm₀ hL_int, setIntegral_compl htm₀ hX, ih, huniv]
    | iUnion g hdisj hgm ih =>
      have hgm₀ : ∀ i, MeasurableSet[m₀] (g i) := fun i ↦ iSup_le ℱ.le (g i) (hgm i)
      rw [integral_iUnion hgm₀ hdisj hL_int.integrableOn,
        integral_iUnion hgm₀ hdisj hX.integrableOn]
      exact tsum_congr ih
  exact ae_eq_condExp_of_forall_setIntegral_eq (iSup_le ℱ.le) hX
    (fun _ _ _ ↦ hL_int.integrableOn) (fun s hs _ ↦ hset s hs) hL_sm.aestronglyMeasurable

/-- Lévy's upward theorem along a discrete-time filtration: for $X \in L^1(\mu)$, the conditional
expectations $\mu[X \mid \mathcal{F}_n]$ converge $\mu$-almost surely to
$\mu[X \mid \bigsqcup_{k \in \mathbb{N}} \mathcal{F}_k]$. -/
theorem tendsto_condExp_ae_iSup {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀)
    {X : Ω → ℝ} (hX : Integrable X μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (μ[X | ℱ n]) ω) atTop (𝓝 ((μ[X | ⨆ n, ℱ n]) ω)) := by
  have hmart : Martingale (fun n ↦ μ[X | ℱ n]) ℱ μ := martingale_condExp X ℱ μ
  have hui : UniformIntegrable (fun n ↦ μ[X | ℱ n]) 1 μ :=
    hX.uniformIntegrable_condExp fun n ↦ ℱ.le n
  have hae_lim := hmart.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hui
  have hae_eq := limitProcess_condExp_ae_eq_condExp_iSup ℱ hX
  filter_upwards [hae_lim, hae_eq] with ω h1 h2
  rwa [← h2]

private theorem aestronglyMeasurable_condExp_iSup_of_eventually_commonInfo {Ω : Type*}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ₁ ℱ₂ : Filtration ℕ m₀) {X : Ω → ℝ} (hX : Integrable X μ)
    (h_ci : ∀ n : ℕ, ∃ m > n, IsCommonInfo μ (ℱ₁ m) (ℱ₂ m) (μ[X | ℱ₁ n])) :
    AEStronglyMeasurable[⨆ k, ℱ₂ k] (μ[X | ⨆ k, ℱ₁ k]) μ := by
  have h_each : ∀ n : ℕ, AEStronglyMeasurable[⨆ k, ℱ₂ k] (μ[X | ℱ₁ n]) μ := by
    intro n
    rcases h_ci n with ⟨m, _, hci_nm⟩
    let K : Set Ω := rvCommonKnowledgeSet μ (ℱ₁ m) (ℱ₂ m) (μ[X | ℱ₁ n])
    have hKind : Measurable[ℱ₁ m ⊓ ℱ₂ m] (K.indicator (μ[X | ℱ₁ n])) :=
      rvCommonKnowledgeSet_measurable_indicator (ℱ₁.le m) (μ[X | ℱ₁ n])
    have hZ_sm : StronglyMeasurable[⨆ k, ℱ₂ k] (K.indicator (μ[X | ℱ₁ n])) :=
      hKind.stronglyMeasurable.mono (inf_le_right.trans (le_iSup (fun k ↦ ℱ₂ k) m))
    have hZae : K.indicator (μ[X | ℱ₁ n]) =ᵐ[μ] μ[X | ℱ₁ n] := by
      filter_upwards [isCommonInfo_def _ _ _ _ ▸ hci_nm] with ω hω
      exact Set.indicator_of_mem hω _
    exact hZ_sm.aestronglyMeasurable.congr hZae
  have hae := tendsto_condExp_ae_iSup ℱ₁ hX
  exact TauCeti.MeasureTheory.aestronglyMeasurable_of_tendsto_ae' h_each hae

private theorem condExp_ae_eq_of_mutual_aestronglyMeasurable {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒢₁ 𝒢₂ : MeasurableSpace Ω}
    (h𝒢₁ : 𝒢₁ ≤ m₀) (h𝒢₂ : 𝒢₂ ≤ m₀) {X : Ω → ℝ} (hX : Integrable X μ)
    (h12 : AEStronglyMeasurable[𝒢₂] (μ[X | 𝒢₁]) μ)
    (h21 : AEStronglyMeasurable[𝒢₁] (μ[X | 𝒢₂]) μ) :
    μ[X | 𝒢₁] =ᵐ[μ] μ[X | 𝒢₂] := by
  let Z₁ : Ω → ℝ := μ[X | 𝒢₁]
  let Z₂ : Ω → ℝ := μ[X | 𝒢₂]
  let W₁ : Ω → ℝ := h12.mk Z₁
  let W₂ : Ω → ℝ := h21.mk Z₂
  have hW₁_sm : StronglyMeasurable[𝒢₂] W₁ := h12.stronglyMeasurable_mk
  have hW₂_sm : StronglyMeasurable[𝒢₁] W₂ := h21.stronglyMeasurable_mk
  have hW₁_ae : Z₁ =ᵐ[μ] W₁ := h12.ae_eq_mk
  have hW₂_ae : Z₂ =ᵐ[μ] W₂ := h21.ae_eq_mk
  have h_gt_zero : ∀ {𝒢ₐ 𝒢ᵦ : MeasurableSpace Ω} (h𝒢ₐ : 𝒢ₐ ≤ m₀) (h𝒢ᵦ : 𝒢ᵦ ≤ m₀)
      {U V U' V' : Ω → ℝ},
      StronglyMeasurable[𝒢ₐ] U → StronglyMeasurable[𝒢ᵦ] V →
      StronglyMeasurable[𝒢ᵦ] U' → StronglyMeasurable[𝒢ₐ] V' →
      U =ᵐ[μ] U' → V =ᵐ[μ] V' →
      (∀ s : Set Ω, MeasurableSet[𝒢ₐ] s → ∫ ω in s, U ω ∂μ = ∫ ω in s, X ω ∂μ) →
      (∀ s : Set Ω, MeasurableSet[𝒢ᵦ] s → ∫ ω in s, V ω ∂μ = ∫ ω in s, X ω ∂μ) →
      Integrable U μ → Integrable V μ →
      ∀ᵐ ω ∂μ, U ω ≤ V ω := by
    intro 𝒢ₐ 𝒢ᵦ h𝒢ₐ h𝒢ᵦ U V U' V' hU hV hU' hV' hUU' hVV' hsetU hsetV hUint hVint
    let A₁ : Set Ω := {ω | V' ω < U ω}
    let A₂ : Set Ω := {ω | V ω < U' ω}
    have hA₁m : MeasurableSet[𝒢ₐ] A₁ := measurableSet_lt hV'.measurable hU.measurable
    have hA₂m : MeasurableSet[𝒢ᵦ] A₂ := measurableSet_lt hV.measurable hU'.measurable
    have hA₁m₀ : MeasurableSet[m₀] A₁ := h𝒢ₐ A₁ hA₁m
    have hA₂m₀ : MeasurableSet[m₀] A₂ := h𝒢ᵦ A₂ hA₂m
    have hA_ae : A₁ =ᵐ[μ] A₂ := by
      filter_upwards [hUU', hVV'] with ω h1 h2
      simp only [A₁, A₂, Set.mem_ofPred_eq, h1, h2]
    have h_int_eq : ∫ ω in A₁, (U ω - V ω) ∂μ = 0 := by
      have hU_eq : ∫ ω in A₁, U ω ∂μ = ∫ ω in A₂, X ω ∂μ := by
        rw [hsetU A₁ hA₁m, ← integral_indicator hA₁m₀, ← integral_indicator hA₂m₀]
        refine integral_congr_ae ?_
        filter_upwards [hA_ae] with ω hω
        by_cases h1 : ω ∈ A₁
        · have h2 : ω ∈ A₂ := hω.1 h1; simp [h1, h2]
        · have h2 : ω ∉ A₂ := fun h2 ↦ h1 (hω.2 h2); simp [h1, h2]
      have hV_eq : ∫ ω in A₁, V ω ∂μ = ∫ ω in A₂, X ω ∂μ := by
        rw [← hsetV A₂ hA₂m, ← integral_indicator hA₁m₀, ← integral_indicator hA₂m₀]
        refine integral_congr_ae ?_
        filter_upwards [hA_ae] with ω hω
        by_cases h1 : ω ∈ A₁
        · have h2 : ω ∈ A₂ := hω.1 h1; simp [h1, h2]
        · have h2 : ω ∉ A₂ := fun h2 ↦ h1 (hω.2 h2); simp [h1, h2]
      rw [integral_sub hUint.integrableOn hVint.integrableOn, hU_eq, hV_eq, sub_self]
    have h_nonneg_ae : ∀ᵐ ω ∂μ.restrict A₁, 0 ≤ U ω - V ω := by
      rw [ae_restrict_iff' hA₁m₀]
      filter_upwards [hVV'] with ω hω hmem
      have hlt : V ω < U ω := by simpa [A₁, hω] using hmem
      linarith
    have h_zero_ae : (fun ω ↦ U ω - V ω) =ᵐ[μ.restrict A₁] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae h_nonneg_ae
        (hUint.sub hVint).integrableOn).1 h_int_eq
    rw [EventuallyEq, ae_restrict_iff' hA₁m₀] at h_zero_ae
    filter_upwards [h_zero_ae, hVV'] with ω h1 h2
    by_contra hlt
    push Not at hlt
    have hmem : ω ∈ A₁ := by simp only [A₁, Set.mem_ofPred_eq, ← h2]; exact hlt
    have h0 : U ω - V ω = 0 := h1 hmem
    linarith
  have h12_le := h_gt_zero h𝒢₁ h𝒢₂ stronglyMeasurable_condExp stronglyMeasurable_condExp
    hW₁_sm hW₂_sm hW₁_ae hW₂_ae
    (fun s hs ↦ setIntegral_condExp h𝒢₁ hX hs)
    (fun s hs ↦ setIntegral_condExp h𝒢₂ hX hs)
    integrable_condExp integrable_condExp
  have h21_le := h_gt_zero h𝒢₂ h𝒢₁ stronglyMeasurable_condExp stronglyMeasurable_condExp
    hW₂_sm hW₁_sm hW₂_ae hW₁_ae
    (fun s hs ↦ setIntegral_condExp h𝒢₂ hX hs)
    (fun s hs ↦ setIntegral_condExp h𝒢₁ hX hs)
    integrable_condExp integrable_condExp
  filter_upwards [h12_le, h21_le] with ω h1 h2
  exact le_antisymm h1 h2

/-- Nielsen's dynamic dialogue theorem (`\label{theo:dialog_nielsen}`): if $X \in L^1(\mu)$ and for
every $n \in \mathbb{N}$ there exists $m > n$ such that $\mu[X \mid \mathcal{G}^1_n]$ and
$\mu[X \mid \mathcal{G}^2_n]$ are common information at time $m$, then
$\lim_{n \to \infty} \mu[X \mid \mathcal{G}^1_n]$ and
$\lim_{n \to \infty} \mu[X \mid \mathcal{G}^2_n]$ exist and agree $\mu$-almost surely. -/
theorem theo_dialog_nielsen {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ₁ ℱ₂ : Filtration ℕ m₀)
    {X : Ω → ℝ} (hX : Integrable X μ)
    (h_ci : ∀ n : ℕ, ∃ m > n,
      IsCommonInfo μ (ℱ₁ m) (ℱ₂ m) (μ[X | ℱ₁ n]) ∧
      IsCommonInfo μ (ℱ₁ m) (ℱ₂ m) (μ[X | ℱ₂ n])) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ (μ[X | ℱ₁ n]) ω) atTop (𝓝 ((μ[X | ⨆ n, ℱ₁ n]) ω)) ∧
      Tendsto (fun n ↦ (μ[X | ℱ₂ n]) ω) atTop (𝓝 ((μ[X | ⨆ n, ℱ₂ n]) ω)) ∧
      (μ[X | ⨆ n, ℱ₁ n]) ω = (μ[X | ⨆ n, ℱ₂ n]) ω := by
  have h12 : AEStronglyMeasurable[⨆ k, ℱ₂ k] (μ[X | ⨆ k, ℱ₁ k]) μ :=
    aestronglyMeasurable_condExp_iSup_of_eventually_commonInfo ℱ₁ ℱ₂ hX
      fun n ↦ let ⟨m, hm, h1, _⟩ := h_ci n; ⟨m, hm, h1⟩
  have h21 : AEStronglyMeasurable[⨆ k, ℱ₁ k] (μ[X | ⨆ k, ℱ₂ k]) μ :=
    aestronglyMeasurable_condExp_iSup_of_eventually_commonInfo ℱ₂ ℱ₁ hX
      fun n ↦ let ⟨m, hm, _, h2⟩ := h_ci n; ⟨m, hm, (isCommonInfo_comm _ _ _ _).1 h2⟩
  have h_eq := condExp_ae_eq_of_mutual_aestronglyMeasurable (iSup_le ℱ₁.le) (iSup_le ℱ₂.le)
    hX h12 h21
  filter_upwards [tendsto_condExp_ae_iSup ℱ₁ hX, tendsto_condExp_ae_iSup ℱ₂ hX, h_eq]
    with ω ht1 ht2 heq
  exact ⟨ht1, ht2, heq⟩

end NielsenDialogue

/-! ### Section 5.1 Continued: Quantitative $\varepsilon$-Dialogue (Theorem 5.2 & Corollary 5.3)
-/

section QuantitativeDialogue

private theorem integrable_mul_of_memLp_two_dlg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ f ω * g ω) μ :=
  memLp_one_iff_integrable.1 (hf.mul hg)

private theorem integral_mul_le_sqrt_integral_sq_dlg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, f ω * g ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  let A : ℝ := Real.sqrt (∫ ω, f ω ^ 2 ∂μ)
  let B : ℝ := Real.sqrt (∫ ω, g ω ^ 2 ∂μ)
  have hf2_int := hf.integrable_sq
  have hg2_int := hg.integrable_sq
  have hfg_int := integrable_mul_of_memLp_two_dlg hf hg
  have hA_sq : A ^ 2 = ∫ ω, f ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (f ω))
  have hB_sq : B ^ 2 = ∫ ω, g ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (g ω))
  by_cases hAB : A * B = 0
  · rw [hAB]
    have h_zero_mul : ∀ {u v : Ω → ℝ}, MemLp u 2 μ → MemLp v 2 μ →
        ∫ ω, u ω ^ 2 ∂μ = 0 → ∫ ω, u ω * v ω ∂μ ≤ 0 := by
      intro u v hu _ hu0
      have hae : (fun ω ↦ u ω ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω ↦ sq_nonneg _)
          hu.integrable_sq).1 hu0
      have hprod0 : (fun ω ↦ u ω * v ω) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae] with ω hω
        have h0 : u ω ^ 2 = 0 := hω; simp [sq_eq_zero_iff.1 h0]
      rw [integral_congr_ae hprod0, integral_zero]
    rcases mul_eq_zero.1 hAB with hA0 | hB0
    · exact h_zero_mul hf hg (by rw [← hA_sq, hA0, sq, mul_zero])
    · simpa only [mul_comm] using h_zero_mul hg hf (by rw [← hB_sq, hB0, sq, mul_zero])
  · have hAB_pos : 0 < A * B :=
      lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hAB)
    have h_nonneg : 0 ≤ ∫ ω, (B * f ω - A * g ω) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    have h_exp : (fun ω ↦ (B * f ω - A * g ω) ^ 2) =
        fun ω ↦ (B ^ 2 * f ω ^ 2 + A ^ 2 * g ω ^ 2) - 2 * A * B * (f ω * g ω) := by
      ext ω; ring
    have h_sub := integral_sub ((hf2_int.const_mul (B ^ 2)).add (hg2_int.const_mul (A ^ 2)))
      (hfg_int.const_mul (2 * A * B))
    have h_add := integral_add (hf2_int.const_mul (B ^ 2)) (hg2_int.const_mul (A ^ 2))
    simp only [Pi.add_apply, integral_const_mul] at h_sub h_add
    rw [h_exp, h_sub, h_add, ← hA_sq, ← hB_sq] at h_nonneg
    nlinarith

private theorem sqrt_integral_add_sq_le_dlg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (∫ ω, (f ω + g ω) ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂μ) + Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  let A : ℝ := Real.sqrt (∫ ω, f ω ^ 2 ∂μ)
  let B : ℝ := Real.sqrt (∫ ω, g ω ^ 2 ∂μ)
  have hf2_int := hf.integrable_sq
  have hg2_int := hg.integrable_sq
  have hfg_int := integrable_mul_of_memLp_two_dlg hf hg
  have h_exp : (fun ω ↦ (f ω + g ω) ^ 2) =
      fun ω ↦ (f ω ^ 2 + g ω ^ 2) + 2 * (f ω * g ω) := by ext ω; ring
  have hcs := integral_mul_le_sqrt_integral_sq_dlg hf hg
  have h_sq_le : ∫ ω, (f ω + g ω) ^ 2 ∂μ ≤ (A + B) ^ 2 := by
    have h_add1 := integral_add (hf2_int.add hg2_int) (hfg_int.const_mul 2)
    have h_add2 := integral_add hf2_int hg2_int
    simp only [Pi.add_apply, integral_const_mul] at h_add1 h_add2
    rw [h_exp, h_add1, h_add2,
      (Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (f ω))).symm,
      (Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (g ω))).symm]
    nlinarith
  have h_sqrt := Real.sqrt_le_sqrt h_sq_le
  rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h_sqrt

private theorem integral_sq_eq_eLpNorm_two_toReal_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    ∫ ω, g ω ^ 2 ∂μ = (eLpNorm g 2 μ).toReal ^ 2 := by
  have h1 : eLpNorm g 2 μ = (∫⁻ ω, ‖g ω‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) ^ (1 / (2 : ℝ≥0∞).toReal) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hg.aestronglyMeasurable, eLpNorm']
  simp only [ENNReal.toReal_ofNat] at h1
  have h2 : (eLpNorm g 2 μ) ^ (2 : ℝ) = ∫⁻ ω, ‖g ω‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [h1, ← ENNReal.rpow_mul]; norm_num
  have h3 : (fun ω ↦ ‖g ω‖ₑ ^ (2 : ℝ)) = fun ω ↦ ENNReal.ofReal (g ω ^ 2) := by
    ext ω
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have h4 : ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂μ = ENNReal.ofReal (∫ ω, g ω ^ 2 ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hg.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  rw [h3, h4] at h2
  have h5 := congrArg ENNReal.toReal h2
  rw [← ENNReal.toReal_rpow, Real.rpow_two,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at h5
  exact h5.symm

/-- $L^2$ convergence of conditional expectations along a filtration (`\label{equ:dialoge_eps2}`).
-/
theorem tendsto_integral_condExp_sub_sq_iSup {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Tendsto (fun n ↦ ∫ ω, ((μ[X | ℱ n]) ω - (μ[X | ⨆ k, ℱ k]) ω) ^ 2 ∂μ) atTop (𝓝 0) := by
  have h_eLp := tendsto_eLpNorm_two_condExp_monotone (fun n ↦ ℱ.le n) (fun _ _ h ↦ ℱ.mono h) hX
  have h_toReal : Tendsto (fun n ↦ (eLpNorm (μ[X | ℱ n] - μ[X | ⨆ k, ℱ k]) 2 μ).toReal)
      atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_eLp
    simpa [Function.comp_def] using h
  have h_sq : Tendsto (fun n ↦ (eLpNorm (μ[X | ℱ n] - μ[X | ⨆ k, ℱ k]) 2 μ).toReal ^ 2)
      atTop (𝓝 0) := by
    simpa using h_toReal.pow 2
  refine h_sq.congr fun n ↦ ?_
  exact (integral_sq_eq_eLpNorm_two_toReal_sq
    ((hX.condExp (by norm_num)).sub (hX.condExp (by norm_num)))).symm

private theorem tendsto_integral_sq_of_tendsto_diff_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (hdiff : Tendsto (fun n ↦ ∫ ω, (f n ω - g ω) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, f n ω ^ 2 ∂μ) atTop (𝓝 (∫ ω, g ω ^ 2 ∂μ)) := by
  have h_sqrt_diff : Tendsto (fun n ↦ Real.sqrt (∫ ω, (f n ω - g ω) ^ 2 ∂μ)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt.tendsto (x := 0)).comp hdiff
    simpa [Function.comp_def] using h
  have h_abs : Tendsto (fun n ↦ |Real.sqrt (∫ ω, f n ω ^ 2 ∂μ) - Real.sqrt (∫ ω, g ω ^ 2 ∂μ)|)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sqrt_diff
      (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    have htri1 := sqrt_integral_add_sq_le_dlg ((hf n).sub hg) hg
    have htri2 := sqrt_integral_add_sq_le_dlg (hg.sub (hf n)) (hf n)
    dsimp only [Pi.sub_apply] at htri1 htri2
    have heq1 : (fun ω ↦ ((f n ω - g ω) + g ω) ^ 2) = fun ω ↦ f n ω ^ 2 := by ext ω; ring
    rw [heq1] at htri1
    have heq2 : (fun ω ↦ ((g ω - f n ω) + f n ω) ^ 2) = fun ω ↦ g ω ^ 2 := by ext ω; ring
    have heq3 : (∫ ω, (g ω - f n ω) ^ 2 ∂μ) = ∫ ω, (f n ω - g ω) ^ 2 ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); ring
    rw [heq2, heq3] at htri2
    rw [abs_le]; constructor <;> linarith
  have h_sqrt_fn : Tendsto (fun n ↦ Real.sqrt (∫ ω, f n ω ^ 2 ∂μ)) atTop
      (𝓝 (Real.sqrt (∫ ω, g ω ^ 2 ∂μ))) := by
    have h0 := (tendsto_zero_iff_abs_tendsto_zero _).2 h_abs
    convert h0.add (tendsto_const_nhds (x := Real.sqrt (∫ ω, g ω ^ 2 ∂μ))) using 1
    · ext n; ring
    · congr 1; ring
  have h_pow := h_sqrt_fn.pow 2
  rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at h_pow
  refine h_pow.congr fun n ↦ ?_
  exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Inner limit of expected conditional variance along a filtration
(`\label{equ:dialoge_eps1}`). -/
theorem tendsto_integral_condVar_filtration {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀)
    {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    Tendsto (fun m ↦ ∫ ω, (Var[Y; μ | ℱ m]) ω ∂μ) atTop
      (𝓝 (∫ ω, (Var[Y; μ | ⨆ k, ℱ k]) ω ∂μ)) := by
  have h_eq_m : ∀ m, (∫ ω, (Var[Y; μ | ℱ m]) ω ∂μ) =
      ∫ ω, (Y ω - (μ[Y | ℱ m]) ω) ^ 2 ∂μ :=
    fun m ↦ integral_condVar_eq_integral_sq_sub (ℱ.le m) hY
  have h_eq_sup : (∫ ω, (Var[Y; μ | ⨆ k, ℱ k]) ω ∂μ) =
      ∫ ω, (Y ω - (μ[Y | ⨆ k, ℱ k]) ω) ^ 2 ∂μ :=
    integral_condVar_eq_integral_sq_sub (iSup_le ℱ.le) hY
  simp_rw [h_eq_m, h_eq_sup]
  have hdiff : Tendsto (fun m ↦ ∫ ω, ((Y ω - (μ[Y | ℱ m]) ω) -
      (Y ω - (μ[Y | ⨆ k, ℱ k]) ω)) ^ 2 ∂μ) atTop (𝓝 0) := by
    have heq : (fun m ↦ ∫ ω, ((Y ω - (μ[Y | ℱ m]) ω) - (Y ω - (μ[Y | ⨆ k, ℱ k]) ω)) ^ 2 ∂μ) =
        fun m ↦ ∫ ω, ((μ[Y | ℱ m]) ω - (μ[Y | ⨆ k, ℱ k]) ω) ^ 2 ∂μ := by
      ext m; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); ring
    rw [heq]
    exact tendsto_integral_condExp_sub_sq_iSup ℱ hY
  exact tendsto_integral_sq_of_tendsto_diff_sq
    (fun m ↦ hY.sub (hY.condExp (by norm_num)))
    (hY.sub (hY.condExp (by norm_num))) hdiff

/-- Outer limit of expected conditional variance along a filtration
(`\label{equ:dialoge_eps3}`). -/
theorem tendsto_integral_condVar_condExp_filtration {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ₁ ℱ₂ : Filtration ℕ m₀)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Tendsto (fun n ↦ ∫ ω, (Var[μ[X | ℱ₁ n]; μ | ⨆ k, ℱ₂ k]) ω ∂μ) atTop
      (𝓝 (∫ ω, (Var[μ[X | ⨆ k, ℱ₁ k]; μ | ⨆ k, ℱ₂ k]) ω ∂μ)) := by
  have hG₂ : (⨆ k, ℱ₂ k) ≤ m₀ := iSup_le ℱ₂.le
  have h_eq_n : ∀ n, (∫ ω, (Var[μ[X | ℱ₁ n]; μ | ⨆ k, ℱ₂ k]) ω ∂μ) =
      ∫ ω, ((μ[X | ℱ₁ n]) ω - (μ[μ[X | ℱ₁ n] | ⨆ k, ℱ₂ k]) ω) ^ 2 ∂μ :=
    fun n ↦ integral_condVar_eq_integral_sq_sub hG₂ (hX.condExp (by norm_num))
  have h_eq_sup : (∫ ω, (Var[μ[X | ⨆ k, ℱ₁ k]; μ | ⨆ k, ℱ₂ k]) ω ∂μ) =
      ∫ ω, ((μ[X | ⨆ k, ℱ₁ k]) ω - (μ[μ[X | ⨆ k, ℱ₁ k] | ⨆ k, ℱ₂ k]) ω) ^ 2 ∂μ :=
    integral_condVar_eq_integral_sq_sub hG₂ (hX.condExp (by norm_num))
  rw [show (fun n ↦ ∫ ω, (Var[μ[X | ℱ₁ n]; μ | ⨆ k, ℱ₂ k]) ω ∂μ) =
      fun n ↦ ∫ ω, ((μ[X | ℱ₁ n]) ω - (μ[μ[X | ℱ₁ n] | ⨆ k, ℱ₂ k]) ω) ^ 2 ∂μ from funext h_eq_n,
    h_eq_sup]
  have h_contr : ∀ n, ∫ ω, ((μ[μ[X | ℱ₁ n] | ⨆ k, ℱ₂ k]) ω -
        (μ[μ[X | ⨆ k, ℱ₁ k] | ⨆ k, ℱ₂ k]) ω) ^ 2 ∂μ ≤
      ∫ ω, ((μ[X | ℱ₁ n]) ω - (μ[X | ⨆ k, ℱ₁ k]) ω) ^ 2 ∂μ := by
    intro n
    let D : Ω → ℝ := fun ω ↦ (μ[X | ℱ₁ n]) ω - (μ[X | ⨆ k, ℱ₁ k]) ω
    have hD : MemLp D 2 μ := (hX.condExp (by norm_num)).sub (hX.condExp (by norm_num))
    have hf1 : Integrable (μ[X | ℱ₁ n]) μ := integrable_condExp
    have hf2 : Integrable (μ[X | ⨆ k, ℱ₁ k]) μ := integrable_condExp
    have hsub := condExp_sub hf1 hf2 (⨆ k, ℱ₂ k)
    have heq : (∫ ω, ((μ[μ[X | ℱ₁ n] | ⨆ k, ℱ₂ k]) ω -
          (μ[μ[X | ⨆ k, ℱ₁ k] | ⨆ k, ℱ₂ k]) ω) ^ 2 ∂μ) =
        ∫ ω, (μ[D | ⨆ k, ℱ₂ k]) ω ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hsub] with ω hω
      change ((μ[μ[X | ℱ₁ n] | ⨆ k, ℱ₂ k]) ω - (μ[μ[X | ⨆ k, ℱ₁ k] | ⨆ k, ℱ₂ k]) ω) ^ 2 =
        (μ[μ[X | ℱ₁ n] - μ[X | ⨆ k, ℱ₁ k] | ⨆ k, ℱ₂ k]) ω ^ 2
      rw [hω, Pi.sub_apply]
    rw [heq]
    have hcv_nn : 0 ≤ ∫ ω, (Var[D; μ | ⨆ k, ℱ₂ k]) ω ∂μ := integral_condVar_nonneg hG₂ hD
    have h_var_eq : ∫ ω, (Var[D; μ | ⨆ k, ℱ₂ k]) ω ∂μ =
        ∫ ω, (D ω - (μ[D | ⨆ k, ℱ₂ k]) ω) ^ 2 ∂μ := integral_condVar_eq_integral_sq_sub hG₂ hD
    have h_orth : ∫ ω, (D ω - (μ[D | ⨆ k, ℱ₂ k]) ω) * (μ[D | ⨆ k, ℱ₂ k]) ω ∂μ = 0 :=
      integral_sub_condExp_mul_of_stronglyMeasurable hG₂ hD (hD.condExp (by norm_num))
        stronglyMeasurable_condExp
    have h_pyth : ∫ ω, D ω ^ 2 ∂μ =
        ∫ ω, (D ω - (μ[D | ⨆ k, ℱ₂ k]) ω) ^ 2 ∂μ + ∫ ω, (μ[D | ⨆ k, ℱ₂ k]) ω ^ 2 ∂μ := by
      have h_alg : (fun ω ↦ D ω ^ 2) =
          fun ω ↦ ((D ω - (μ[D | ⨆ k, ℱ₂ k]) ω) ^ 2 +
            2 * ((D ω - (μ[D | ⨆ k, ℱ₂ k]) ω) * (μ[D | ⨆ k, ℱ₂ k]) ω)) +
            (μ[D | ⨆ k, ℱ₂ k]) ω ^ 2 := by ext ω; ring
      have hi1 : Integrable (fun ω ↦ (D ω - (μ[D | ⨆ k, ℱ₂ k]) ω) ^ 2) μ :=
        (hD.sub (hD.condExp (by norm_num))).integrable_sq
      have hi2 : Integrable (fun ω ↦ 2 * ((D ω - (μ[D | ⨆ k, ℱ₂ k]) ω) *
          (μ[D | ⨆ k, ℱ₂ k]) ω)) μ :=
        (integrable_mul_of_memLp_two_dlg (hD.sub (hD.condExp (by norm_num)))
          (hD.condExp (by norm_num))).const_mul 2
      have hi3 : Integrable (fun ω ↦ (μ[D | ⨆ k, ℱ₂ k]) ω ^ 2) μ :=
        (hD.condExp (by norm_num)).integrable_sq
      have ha1 := integral_add hi1 hi2
      have ha2 := integral_add (hi1.add hi2) hi3
      simp only [Pi.add_apply] at ha1 ha2
      rw [h_alg, ha2, ha1, integral_const_mul, h_orth]; ring
    linarith [h_var_eq ▸ hcv_nn]
  have h_tendsto_1 := tendsto_integral_condExp_sub_sq_iSup ℱ₁ hX
  have h_tendsto_2 : Tendsto
      (fun n ↦ ∫ ω, ((μ[μ[X | ℱ₁ n] | ⨆ k, ℱ₂ k]) ω -
        (μ[μ[X | ⨆ k, ℱ₁ k] | ⨆ k, ℱ₂ k]) ω) ^ 2 ∂μ)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_tendsto_1
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) h_contr
  have hdiff : Tendsto (fun n ↦ ∫ ω, (((μ[X | ℱ₁ n]) ω - (μ[μ[X | ℱ₁ n] | ⨆ k, ℱ₂ k]) ω) -
      ((μ[X | ⨆ k, ℱ₁ k]) ω - (μ[μ[X | ⨆ k, ℱ₁ k] | ⨆ k, ℱ₂ k]) ω)) ^ 2 ∂μ) atTop (𝓝 0) := by
    have h_bound : ∀ n, ∫ ω, (((μ[X | ℱ₁ n]) ω - (μ[μ[X | ℱ₁ n] | ⨆ k, ℱ₂ k]) ω) -
        ((μ[X | ⨆ k, ℱ₁ k]) ω - (μ[μ[X | ⨆ k, ℱ₁ k] | ⨆ k, ℱ₂ k]) ω)) ^ 2 ∂μ ≤
        2 * ∫ ω, ((μ[X | ℱ₁ n]) ω - (μ[X | ⨆ k, ℱ₁ k]) ω) ^ 2 ∂μ +
          2 * ∫ ω, ((μ[μ[X | ℱ₁ n] | ⨆ k, ℱ₂ k]) ω -
            (μ[μ[X | ⨆ k, ℱ₁ k] | ⨆ k, ℱ₂ k]) ω) ^ 2 ∂μ := by
      intro n
      have ha_int : Integrable (fun ω ↦ ((μ[X | ℱ₁ n]) ω - (μ[X | ⨆ k, ℱ₁ k]) ω) ^ 2) μ :=
        ((hX.condExp (by norm_num)).sub (hX.condExp (by norm_num))).integrable_sq
      have hb_int : Integrable (fun ω ↦ ((μ[μ[X | ℱ₁ n] | ⨆ k, ℱ₂ k]) ω -
          (μ[μ[X | ⨆ k, ℱ₁ k] | ⨆ k, ℱ₂ k]) ω) ^ 2) μ :=
        (((hX.condExp (by norm_num)).condExp (by norm_num)).sub
          ((hX.condExp (by norm_num)).condExp (by norm_num))).integrable_sq
      have h_pt : ∀ ω, (((μ[X | ℱ₁ n]) ω - (μ[μ[X | ℱ₁ n] | ⨆ k, ℱ₂ k]) ω) -
          ((μ[X | ⨆ k, ℱ₁ k]) ω - (μ[μ[X | ⨆ k, ℱ₁ k] | ⨆ k, ℱ₂ k]) ω)) ^ 2 ≤
          2 * ((μ[X | ℱ₁ n]) ω - (μ[X | ⨆ k, ℱ₁ k]) ω) ^ 2 +
            2 * ((μ[μ[X | ℱ₁ n] | ⨆ k, ℱ₂ k]) ω -
              (μ[μ[X | ⨆ k, ℱ₁ k] | ⨆ k, ℱ₂ k]) ω) ^ 2 := by
        intro ω; nlinarith [sq_nonneg (((μ[X | ℱ₁ n]) ω - (μ[X | ⨆ k, ℱ₁ k]) ω) +
          ((μ[μ[X | ℱ₁ n] | ⨆ k, ℱ₂ k]) ω - (μ[μ[X | ⨆ k, ℱ₁ k] | ⨆ k, ℱ₂ k]) ω))]
      have h_int := integral_mono (((hX.condExp (by norm_num)).sub
        ((hX.condExp (by norm_num)).condExp (by norm_num))).sub
        ((hX.condExp (by norm_num)).sub
        ((hX.condExp (by norm_num)).condExp (by norm_num)))).integrable_sq
        ((ha_int.const_mul 2).add (hb_int.const_mul 2)) h_pt
      have h_add := integral_add (ha_int.const_mul 2) (hb_int.const_mul 2)
      simp only [integral_const_mul] at h_add
      dsimp only [Pi.sub_apply, Pi.add_apply] at h_int
      rw [h_add] at h_int
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (h_tendsto_1.const_mul 2).add (h_tendsto_2.const_mul 2))
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) h_bound
  exact tendsto_integral_sq_of_tendsto_diff_sq
    (fun n ↦ (hX.condExp (by norm_num)).sub ((hX.condExp (by norm_num)).condExp (by norm_num)))
    ((hX.condExp (by norm_num)).sub ((hX.condExp (by norm_num)).condExp (by norm_num))) hdiff

/-- Existence and exact value of the iterated limit
$\lim_{n \to \infty} \lim_{m \to \infty} \mathbb{E}[\mathrm{Var}(\mu[X \mid \mathcal{F}^1_n]
\mid \mathcal{F}^2_m)] = \mathbb{E}[\mathrm{Var}(\mu[X \mid \mathcal{F}^1_\infty] \mid
\mathcal{F}^2_\infty)]$. -/
theorem tendsto_iterated_integral_condVar {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ₁ ℱ₂ : Filtration ℕ m₀)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Tendsto (fun n ↦ limUnder atTop (fun m ↦ ∫ ω, (Var[μ[X | ℱ₁ n]; μ | ℱ₂ m]) ω ∂μ))
      atTop (𝓝 (∫ ω, (Var[μ[X | ⨆ k, ℱ₁ k]; μ | ⨆ k, ℱ₂ k]) ω ∂μ)) := by
  have h_inner : ∀ n, limUnder atTop (fun m ↦ ∫ ω, (Var[μ[X | ℱ₁ n]; μ | ℱ₂ m]) ω ∂μ) =
      ∫ ω, (Var[μ[X | ℱ₁ n]; μ | ⨆ k, ℱ₂ k]) ω ∂μ :=
    fun n ↦ (tendsto_integral_condVar_filtration ℱ₂ (hX.condExp (by norm_num))).limUnder_eq
  simp_rw [h_inner]
  exact tendsto_integral_condVar_condExp_filtration ℱ₁ ℱ₂ hX

/-- Quantitative $\varepsilon$-dialogue theorem (`\label{theo:dialoge_epsilon}`): if
$X \in L^2(\mu)$ and for both pairs $(i, j) \in \{(1, 2), (2, 1)\}$ the iterated limit satisfies
$\lim_{n \to \infty} \lim_{m \to \infty} \mathbb{E}[\mathrm{Var}(\mu[X \mid \mathcal{G}^i_n]
\mid \mathcal{G}^j_m)] \le \varepsilon$, then
$$\mathbb{E}[(\mu[X \mid \mathcal{G}^1_\infty] - \mu[X \mid \mathcal{G}^2_\infty])^2]
  \le 2 \sqrt{\varepsilon \, \mathrm{Var}[X; \mu]}.$$ -/
theorem theo_dialoge_epsilon {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ₁ ℱ₂ : Filtration ℕ m₀)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) {ε : ℝ} (hε : 0 ≤ ε)
    (h₁₂ : ∃ L₁₂ : ℝ,
      Tendsto (fun n ↦ limUnder atTop (fun m ↦ ∫ ω, (Var[μ[X | ℱ₁ n]; μ | ℱ₂ m]) ω ∂μ))
        atTop (𝓝 L₁₂) ∧ L₁₂ ≤ ε)
    (h₂₁ : ∃ L₂₁ : ℝ,
      Tendsto (fun n ↦ limUnder atTop (fun m ↦ ∫ ω, (Var[μ[X | ℱ₂ n]; μ | ℱ₁ m]) ω ∂μ))
        atTop (𝓝 L₂₁) ∧ L₂₁ ≤ ε) :
    ∫ ω, ((μ[X | ⨆ k, ℱ₁ k]) ω - (μ[X | ⨆ k, ℱ₂ k]) ω) ^ 2 ∂μ ≤
      2 * Real.sqrt (ε * Var[X; μ]) := by
  rcases h₁₂ with ⟨L₁₂, hL₁₂_t, hL₁₂_le⟩
  rcases h₂₁ with ⟨L₂₁, hL₂₁_t, hL₂₁_le⟩
  have heq₁₂ : ∫ ω, (Var[μ[X | ⨆ k, ℱ₁ k]; μ | ⨆ k, ℱ₂ k]) ω ∂μ = L₁₂ :=
    tendsto_nhds_unique (tendsto_iterated_integral_condVar ℱ₁ ℱ₂ hX) hL₁₂_t
  have heq₂₁ : ∫ ω, (Var[μ[X | ⨆ k, ℱ₂ k]; μ | ⨆ k, ℱ₁ k]) ω ∂μ = L₂₁ :=
    tendsto_nhds_unique (tendsto_iterated_integral_condVar ℱ₂ ℱ₁ hX) hL₂₁_t
  let G₁ : MeasurableSpace Ω := ⨆ k, ℱ₁ k
  let G₂ : MeasurableSpace Ω := ⨆ k, ℱ₂ k
  have hG₁ : G₁ ≤ m₀ := iSup_le ℱ₁.le
  have hG₂ : G₂ ≤ m₀ := iSup_le ℱ₂.le
  have h_ci₁ : IsEpsCommonInfo μ G₁ G₂ ε (μ[X | G₁]) := by
    rw [isEpsCommonInfo_iff, isEpsInformed_iff, isEpsInformed_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Var[μ[X | G₁]; μ | G₁] = 0 := by
        ext ω
        simp only [condVar, Pi.zero_apply]
        have hself : μ[μ[X | G₁] | G₁] = μ[X | G₁] :=
          condExp_of_stronglyMeasurable hG₁ stronglyMeasurable_condExp integrable_condExp
        rw [hself, sub_self, zero_pow two_ne_zero]
        exact congrFun (condExp_zero (μ := μ) (m := G₁)) ω
      rw [h0]; change ∫ _ : Ω, (0 : ℝ) ∂μ ≤ ε; simp [hε]
    · exact heq₁₂ ▸ hL₁₂_le
  have h_ci₂ : IsEpsCommonInfo μ G₁ G₂ ε (μ[X | G₂]) := by
    rw [isEpsCommonInfo_iff, isEpsInformed_iff, isEpsInformed_iff]
    refine ⟨?_, ?_⟩
    · exact heq₂₁ ▸ hL₂₁_le
    · have h0 : Var[μ[X | G₂]; μ | G₂] = 0 := by
        ext ω
        simp only [condVar, Pi.zero_apply]
        have hself : μ[μ[X | G₂] | G₂] = μ[X | G₂] :=
          condExp_of_stronglyMeasurable hG₂ stronglyMeasurable_condExp integrable_condExp
        rw [hself, sub_self, zero_pow two_ne_zero]
        exact congrFun (condExp_zero (μ := μ) (m := G₂)) ω
      rw [h0]; change ∫ _ : Ω, (0 : ℝ) ∂μ ≤ ε; simp [hε]
  exact theo_globalaumann (m₀ := m₀) hG₁ hG₂ hX hε h_ci₁ h_ci₂

/-- Corollary 5.3: when $\varepsilon = 0$ in `theo_dialoge_epsilon`, the posteriors
$\mu[X \mid \mathcal{G}^1_n]$ and $\mu[X \mid \mathcal{G}^2_n]$ converge $\mu$-almost surely to
the same limit. -/
theorem cor_dialoge_zero {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ₁ ℱ₂ : Filtration ℕ m₀)
    {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (h₁₂ : ∃ L₁₂ : ℝ,
      Tendsto (fun n ↦ limUnder atTop (fun m ↦ ∫ ω, (Var[μ[X | ℱ₁ n]; μ | ℱ₂ m]) ω ∂μ))
        atTop (𝓝 L₁₂) ∧ L₁₂ ≤ 0)
    (h₂₁ : ∃ L₂₁ : ℝ,
      Tendsto (fun n ↦ limUnder atTop (fun m ↦ ∫ ω, (Var[μ[X | ℱ₂ n]; μ | ℱ₁ m]) ω ∂μ))
        atTop (𝓝 L₂₁) ∧ L₂₁ ≤ 0) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ (μ[X | ℱ₁ n]) ω) atTop (𝓝 ((μ[X | ⨆ k, ℱ₁ k]) ω)) ∧
      Tendsto (fun n ↦ (μ[X | ℱ₂ n]) ω) atTop (𝓝 ((μ[X | ⨆ k, ℱ₂ k]) ω)) ∧
      (μ[X | ⨆ k, ℱ₁ k]) ω = (μ[X | ⨆ k, ℱ₂ k]) ω := by
  have hle := theo_dialoge_epsilon ℱ₁ ℱ₂ hX le_rfl h₁₂ h₂₁
  rw [zero_mul, Real.sqrt_zero, mul_zero] at hle
  have hint : Integrable (fun ω ↦ ((μ[X | ⨆ k, ℱ₁ k]) ω - (μ[X | ⨆ k, ℱ₂ k]) ω) ^ 2) μ :=
    ((hX.condExp (by norm_num)).sub (hX.condExp (by norm_num))).integrable_sq
  have heq0 : ∫ ω, ((μ[X | ⨆ k, ℱ₁ k]) ω - (μ[X | ⨆ k, ℱ₂ k]) ω) ^ 2 ∂μ = 0 :=
    le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae0 : (fun ω ↦ ((μ[X | ⨆ k, ℱ₁ k]) ω - (μ[X | ⨆ k, ℱ₂ k]) ω) ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hint).1 heq0
  have hX1 := hX.integrable one_le_two
  filter_upwards [tendsto_condExp_ae_iSup ℱ₁ hX1, tendsto_condExp_ae_iSup ℱ₂ hX1, hae0]
    with ω ht1 ht2 h0
  exact ⟨ht1, ht2, sub_eq_zero.1 (sq_eq_zero_iff.1 h0)⟩

end QuantitativeDialogue

/-! ### Section 5.2: Communication with Noise (Example 5.4) -/

section CommunicationWithNoise

/-- Recursive pair of noisy-dialogue $\sigma$-algebras starting from $(G_{1,0}, G_{2,0})$ with
messages $\mu[X \mid \mathcal{G}^j_n] + \eta^j_n$. -/
noncomputable def noisyDialogueSeq {Ω : Type*} (G₁₀ G₂₀ : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (η₁ η₂ : ℕ → Ω → ℝ) :
    ℕ → MeasurableSpace Ω × MeasurableSpace Ω
  | 0 => (G₁₀, G₂₀)
  | n + 1 =>
    let prev := noisyDialogueSeq G₁₀ G₂₀ μ X η₁ η₂ n
    (prev.1 ⊔ MeasurableSpace.comap (fun ω ↦ (μ[X | prev.2]) ω + η₂ n ω) Real.measurableSpace,
     prev.2 ⊔ MeasurableSpace.comap (fun ω ↦ (μ[X | prev.1]) ω + η₁ n ω) Real.measurableSpace)

theorem noisyDialogueSeq_le {Ω : Type*} {G₁₀ G₂₀ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (hG₁₀ : G₁₀ ≤ m₀) (hG₂₀ : G₂₀ ≤ m₀)
    (X : Ω → ℝ) {η₁ η₂ : ℕ → Ω → ℝ}
    (hη₁ : ∀ n, Measurable[m₀] (η₁ n)) (hη₂ : ∀ n, Measurable[m₀] (η₂ n)) :
    ∀ n, (noisyDialogueSeq G₁₀ G₂₀ μ X η₁ η₂ n).1 ≤ m₀ ∧
      (noisyDialogueSeq G₁₀ G₂₀ μ X η₁ η₂ n).2 ≤ m₀
  | 0 => ⟨hG₁₀, hG₂₀⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := noisyDialogueSeq_le μ hG₁₀ hG₂₀ X hη₁ hη₂ n
    have hm1 : Measurable[m₀] (fun ω ↦ (μ[X | (noisyDialogueSeq G₁₀ G₂₀ μ X η₁ η₂ n).2]) ω +
        η₂ n ω) :=
      (stronglyMeasurable_condExp.measurable.mono h2 le_rfl).add (hη₂ n)
    have hm2 : Measurable[m₀] (fun ω ↦ (μ[X | (noisyDialogueSeq G₁₀ G₂₀ μ X η₁ η₂ n).1]) ω +
        η₁ n ω) :=
      (stronglyMeasurable_condExp.measurable.mono h1 le_rfl).add (hη₁ n)
    exact ⟨sup_le h1 (MeasurableSpace.comap_le_iff_le_map.2 hm1),
      sup_le h2 (MeasurableSpace.comap_le_iff_le_map.2 hm2)⟩

theorem noisyDialogueSeq_mono {Ω : Type*} (G₁₀ G₂₀ : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (η₁ η₂ : ℕ → Ω → ℝ) :
    Monotone (fun n ↦ (noisyDialogueSeq G₁₀ G₂₀ μ X η₁ η₂ n).1) ∧
    Monotone (fun n ↦ (noisyDialogueSeq G₁₀ G₂₀ μ X η₁ η₂ n).2) := by
  refine ⟨monotone_nat_of_le_succ fun n ↦ ?_, monotone_nat_of_le_succ fun n ↦ ?_⟩
  · exact (le_sup_left : (noisyDialogueSeq G₁₀ G₂₀ μ X η₁ η₂ n).1 ≤
      (noisyDialogueSeq G₁₀ G₂₀ μ X η₁ η₂ (n + 1)).1)
  · exact (le_sup_left : (noisyDialogueSeq G₁₀ G₂₀ μ X η₁ η₂ n).2 ≤
      (noisyDialogueSeq G₁₀ G₂₀ μ X η₁ η₂ (n + 1)).2)

/-- Filtration of individual 1 in the noisy posterior-exchange dialogue
$\mathcal{G}^1_{n+1} = \mathcal{G}^1_n \vee \sigma(\mathbb{E}[X \mid \mathcal{G}^2_n] + \eta^2_n)$
(`\label{ex:com_noise}`). -/
noncomputable def noisyDialogueFiltration₁ {Ω : Type*} {G₁₀ G₂₀ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (hG₁₀ : G₁₀ ≤ m₀) (hG₂₀ : G₂₀ ≤ m₀)
    (X : Ω → ℝ) {η₁ η₂ : ℕ → Ω → ℝ}
    (hη₁ : ∀ n, Measurable[m₀] (η₁ n)) (hη₂ : ∀ n, Measurable[m₀] (η₂ n)) : Filtration ℕ m₀ where
  seq n := (noisyDialogueSeq G₁₀ G₂₀ μ X η₁ η₂ n).1
  mono' := (noisyDialogueSeq_mono G₁₀ G₂₀ μ X η₁ η₂).1
  le' n := (noisyDialogueSeq_le μ hG₁₀ hG₂₀ X hη₁ hη₂ n).1

/-- Filtration of individual 2 in the noisy posterior-exchange dialogue
$\mathcal{G}^2_{n+1} = \mathcal{G}^2_n \vee \sigma(\mathbb{E}[X \mid \mathcal{G}^1_n] + \eta^1_n)$
(`\label{ex:com_noise}`). -/
noncomputable def noisyDialogueFiltration₂ {Ω : Type*} {G₁₀ G₂₀ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (hG₁₀ : G₁₀ ≤ m₀) (hG₂₀ : G₂₀ ≤ m₀)
    (X : Ω → ℝ) {η₁ η₂ : ℕ → Ω → ℝ}
    (hη₁ : ∀ n, Measurable[m₀] (η₁ n)) (hη₂ : ∀ n, Measurable[m₀] (η₂ n)) : Filtration ℕ m₀ where
  seq n := (noisyDialogueSeq G₁₀ G₂₀ μ X η₁ η₂ n).2
  mono' := (noisyDialogueSeq_mono G₁₀ G₂₀ μ X η₁ η₂).2
  le' n := (noisyDialogueSeq_le μ hG₁₀ hG₂₀ X hη₁ hη₂ n).2

/-- Communication with noise (`\label{ex:com_noise}`): when two individuals repeatedly exchange
their posteriors corrupted by zero-mean or arbitrary noise $(\eta^1_n), (\eta^2_n)$ with uniformly
bounded variance $\mathrm{Var}(\eta^i_n) \le \varepsilon$, we have
$\mathbb{E}[\mathrm{Var}(\mathbb{E}[X \mid \mathcal{G}^i_n] \mid \mathcal{G}^j_m)] \le \varepsilon$
for all $m \ge n + 1$, and consequently
$$\mathbb{E}[(\mu[X \mid \mathcal{G}^1_\infty] - \mu[X \mid \mathcal{G}^2_\infty])^2]
  \le 2 \sqrt{\varepsilon \, \mathrm{Var}[X; \mu]}.$$ -/
theorem ex_com_noise {Ω : Type*} {G₁₀ G₂₀ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hG₁₀ : G₁₀ ≤ m₀) (hG₂₀ : G₂₀ ≤ m₀)
    {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {η₁ η₂ : ℕ → Ω → ℝ} (hη₁m : ∀ n, Measurable[m₀] (η₁ n)) (hη₂m : ∀ n, Measurable[m₀] (η₂ n))
    (hη₁_mem : ∀ n, MemLp (η₁ n) 2 μ) (hη₂_mem : ∀ n, MemLp (η₂ n) 2 μ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hvar₁ : ∀ n, Var[η₁ n; μ] ≤ ε) (hvar₂ : ∀ n, Var[η₂ n; μ] ≤ ε) :
    let ℱ₁ := noisyDialogueFiltration₁ μ hG₁₀ hG₂₀ X hη₁m hη₂m
    let ℱ₂ := noisyDialogueFiltration₂ μ hG₁₀ hG₂₀ X hη₁m hη₂m
    (∀ n m : ℕ, n + 1 ≤ m →
      (∫ ω, (Var[μ[X | ℱ₁ n]; μ | ℱ₂ m]) ω ∂μ ≤ ε) ∧
      (∫ ω, (Var[μ[X | ℱ₂ n]; μ | ℱ₁ m]) ω ∂μ ≤ ε)) ∧
    (∫ ω, ((μ[X | ⨆ k, ℱ₁ k]) ω - (μ[X | ⨆ k, ℱ₂ k]) ω) ^ 2 ∂μ ≤
      2 * Real.sqrt (ε * Var[X; μ])) := by
  intro ℱ₁ ℱ₂
  have h_step : ∀ n m : ℕ, n + 1 ≤ m →
      (∫ ω, (Var[μ[X | ℱ₁ n]; μ | ℱ₂ m]) ω ∂μ ≤ ε) ∧
      (∫ ω, (Var[μ[X | ℱ₂ n]; μ | ℱ₁ m]) ω ∂μ ≤ ε) := by
    intro n m hnm
    refine ⟨?_, ?_⟩
    · let msg₁ : Ω → ℝ := fun ω ↦ (μ[X | ℱ₁ n]) ω + η₁ n ω
      have hmsg₁_m : Measurable[m₀] msg₁ :=
        (stronglyMeasurable_condExp.measurable.mono (ℱ₁.le n) le_rfl).add (hη₁m n)
      have hS₁_le_m₀ : MeasurableSpace.comap msg₁ Real.measurableSpace ≤ m₀ :=
        MeasurableSpace.comap_le_iff_le_map.2 hmsg₁_m
      have hS₁_le_F₂ : MeasurableSpace.comap msg₁ Real.measurableSpace ≤ ℱ₂ (n + 1) :=
        (le_sup_right : MeasurableSpace.comap msg₁ Real.measurableSpace ≤
          (noisyDialogueSeq G₁₀ G₂₀ μ X η₁ η₂ (n + 1)).2)
      have h_mono1 : ∫ ω, (Var[μ[X | ℱ₁ n]; μ | ℱ₂ m]) ω ∂μ ≤
          ∫ ω, (Var[μ[X | ℱ₁ n]; μ | ℱ₂ (n + 1)]) ω ∂μ :=
        integral_condVar_mono (ℱ₂.mono hnm) (ℱ₂.le m) (hX.condExp (by norm_num))
      have h_mono2 : ∫ ω, (Var[μ[X | ℱ₁ n]; μ | ℱ₂ (n + 1)]) ω ∂μ ≤
          ∫ ω, (Var[μ[X | ℱ₁ n]; μ | MeasurableSpace.comap msg₁ Real.measurableSpace]) ω ∂μ :=
        integral_condVar_mono hS₁_le_F₂ (ℱ₂.le (n + 1)) (hX.condExp (by norm_num))
      have hmsg₁_sm : StronglyMeasurable[MeasurableSpace.comap msg₁ Real.measurableSpace] msg₁ :=
        (measurable_iff_comap_le.2 le_rfl).stronglyMeasurable
      have h_refl : (Var[μ[X | ℱ₁ n]; μ | MeasurableSpace.comap msg₁ Real.measurableSpace]) =ᵐ[μ]
          (Var[η₁ n; μ | MeasurableSpace.comap msg₁ Real.measurableSpace]) :=
        condVar_eq_condVar_of_add_stronglyMeasurable hS₁_le_m₀
          ((hX.condExp (by norm_num)).integrable one_le_two)
          ((hη₁_mem n).integrable one_le_two) hmsg₁_sm
      have h_refl_int :
          ∫ ω, (Var[μ[X | ℱ₁ n]; μ | MeasurableSpace.comap msg₁ Real.measurableSpace]) ω ∂μ =
          ∫ ω, (Var[η₁ n; μ | MeasurableSpace.comap msg₁ Real.measurableSpace]) ω ∂μ :=
        integral_congr_ae h_refl
      have h_var_le :
          ∫ ω, (Var[η₁ n; μ | MeasurableSpace.comap msg₁ Real.measurableSpace]) ω ∂μ ≤
          Var[η₁ n; μ] :=
        integral_condVar_le_variance hS₁_le_m₀ (hη₁_mem n)
      linarith [hvar₁ n]
    · let msg₂ : Ω → ℝ := fun ω ↦ (μ[X | ℱ₂ n]) ω + η₂ n ω
      have hmsg₂_m : Measurable[m₀] msg₂ :=
        (stronglyMeasurable_condExp.measurable.mono (ℱ₂.le n) le_rfl).add (hη₂m n)
      have hS₂_le_m₀ : MeasurableSpace.comap msg₂ Real.measurableSpace ≤ m₀ :=
        MeasurableSpace.comap_le_iff_le_map.2 hmsg₂_m
      have hS₂_le_F₁ : MeasurableSpace.comap msg₂ Real.measurableSpace ≤ ℱ₁ (n + 1) :=
        (le_sup_right : MeasurableSpace.comap msg₂ Real.measurableSpace ≤
          (noisyDialogueSeq G₁₀ G₂₀ μ X η₁ η₂ (n + 1)).1)
      have h_mono1 : ∫ ω, (Var[μ[X | ℱ₂ n]; μ | ℱ₁ m]) ω ∂μ ≤
          ∫ ω, (Var[μ[X | ℱ₂ n]; μ | ℱ₁ (n + 1)]) ω ∂μ :=
        integral_condVar_mono (ℱ₁.mono hnm) (ℱ₁.le m) (hX.condExp (by norm_num))
      have h_mono2 : ∫ ω, (Var[μ[X | ℱ₂ n]; μ | ℱ₁ (n + 1)]) ω ∂μ ≤
          ∫ ω, (Var[μ[X | ℱ₂ n]; μ | MeasurableSpace.comap msg₂ Real.measurableSpace]) ω ∂μ :=
        integral_condVar_mono hS₂_le_F₁ (ℱ₁.le (n + 1)) (hX.condExp (by norm_num))
      have hmsg₂_sm : StronglyMeasurable[MeasurableSpace.comap msg₂ Real.measurableSpace] msg₂ :=
        (measurable_iff_comap_le.2 le_rfl).stronglyMeasurable
      have h_refl : (Var[μ[X | ℱ₂ n]; μ | MeasurableSpace.comap msg₂ Real.measurableSpace]) =ᵐ[μ]
          (Var[η₂ n; μ | MeasurableSpace.comap msg₂ Real.measurableSpace]) :=
        condVar_eq_condVar_of_add_stronglyMeasurable hS₂_le_m₀
          ((hX.condExp (by norm_num)).integrable one_le_two)
          ((hη₂_mem n).integrable one_le_two) hmsg₂_sm
      have h_refl_int :
          ∫ ω, (Var[μ[X | ℱ₂ n]; μ | MeasurableSpace.comap msg₂ Real.measurableSpace]) ω ∂μ =
          ∫ ω, (Var[η₂ n; μ | MeasurableSpace.comap msg₂ Real.measurableSpace]) ω ∂μ :=
        integral_congr_ae h_refl
      have h_var_le :
          ∫ ω, (Var[η₂ n; μ | MeasurableSpace.comap msg₂ Real.measurableSpace]) ω ∂μ ≤
          Var[η₂ n; μ] :=
        integral_condVar_le_variance hS₂_le_m₀ (hη₂_mem n)
      linarith [hvar₂ n]
  have h₁₂_lim : ∃ L₁₂ : ℝ,
      Tendsto (fun n ↦ limUnder atTop (fun m ↦ ∫ ω, (Var[μ[X | ℱ₁ n]; μ | ℱ₂ m]) ω ∂μ))
        atTop (𝓝 L₁₂) ∧ L₁₂ ≤ ε := by
    refine ⟨∫ ω, (Var[μ[X | ⨆ k, ℱ₁ k]; μ | ⨆ k, ℱ₂ k]) ω ∂μ,
      tendsto_iterated_integral_condVar ℱ₁ ℱ₂ hX, ?_⟩
    refine le_of_tendsto (tendsto_iterated_integral_condVar ℱ₁ ℱ₂ hX)
      (Eventually.of_forall fun n ↦ ?_)
    have h_in := tendsto_integral_condVar_filtration ℱ₂ (Y := μ[X | ℱ₁ n])
      (hX.condExp (by norm_num))
    rw [h_in.limUnder_eq]
    exact le_of_tendsto h_in
      (eventually_atTop.2 ⟨n + 1, fun m hm ↦ (h_step n m hm).1⟩)
  have h₂₁_lim : ∃ L₂₁ : ℝ,
      Tendsto (fun n ↦ limUnder atTop (fun m ↦ ∫ ω, (Var[μ[X | ℱ₂ n]; μ | ℱ₁ m]) ω ∂μ))
        atTop (𝓝 L₂₁) ∧ L₂₁ ≤ ε := by
    refine ⟨∫ ω, (Var[μ[X | ⨆ k, ℱ₂ k]; μ | ⨆ k, ℱ₁ k]) ω ∂μ,
      tendsto_iterated_integral_condVar ℱ₂ ℱ₁ hX, ?_⟩
    refine le_of_tendsto (tendsto_iterated_integral_condVar ℱ₂ ℱ₁ hX)
      (Eventually.of_forall fun n ↦ ?_)
    have h_in := tendsto_integral_condVar_filtration ℱ₁ (Y := μ[X | ℱ₂ n])
      (hX.condExp (by norm_num))
    rw [h_in.limUnder_eq]
    exact le_of_tendsto h_in
      (eventually_atTop.2 ⟨n + 1, fun m hm ↦ (h_step n m hm).2⟩)
  exact ⟨h_step, theo_dialoge_epsilon ℱ₁ ℱ₂ hX hε h₁₂_lim h₂₁_lim⟩

end CommunicationWithNoise

/-! ### Non-Vacuity Benchmark for Section 5 -/

section NonVacuityWitness

private noncomputable abbrev benchG₁₀ : MeasurableSpace (Fin 4) :=
  MeasurableSpace.generateFrom {({0, 1} : Set (Fin 4))}

private noncomputable abbrev benchG₂₀ : MeasurableSpace (Fin 4) :=
  MeasurableSpace.generateFrom {({1, 2} : Set (Fin 4))}

/-- Non-vacuity benchmark on `Fin 4` with uniform probability measure `(1/4) • Measure.count`,
initial non-nested $\sigma$-algebras $G_{1,0} = \sigma(\{0, 1\})$ and $G_{2,0} = \sigma(\{1, 2\})$,
$X = ![0, 0, 1, 1]$, and non-zero bounded-variance channel noise $\eta^1_n = \eta^2_n =
![0, 1, 2, 3]$, jointly instantiating `theo_dialog_nielsen`, `theo_dialoge_epsilon`, and
`ex_com_noise` on the same noisy-dialogue filtrations. -/
theorem dialogues_nonvacuity_witness :
    ∃ (μ : Measure (Fin 4)) (ℱ₁ ℱ₂ : Filtration ℕ (Fin.instMeasurableSpace 4))
      (X : Fin 4 → ℝ),
      IsProbabilityMeasure μ ∧
      (∀ᵐ ω ∂μ,
        Tendsto (fun n ↦ (μ[X | ℱ₁ n]) ω) atTop (𝓝 ((μ[X | ⨆ k, ℱ₁ k]) ω)) ∧
        Tendsto (fun n ↦ (μ[X | ℱ₂ n]) ω) atTop (𝓝 ((μ[X | ⨆ k, ℱ₂ k]) ω)) ∧
        (μ[X | ⨆ k, ℱ₁ k]) ω = (μ[X | ⨆ k, ℱ₂ k]) ω) ∧
      (∫ ω, ((μ[X | ⨆ k, ℱ₁ k]) ω - (μ[X | ⨆ k, ℱ₂ k]) ω) ^ 2 ∂μ ≤
        2 * Real.sqrt (2 * Var[X; μ])) := by
  classical
  let instDisc : DiscreteMeasurableSpace (Fin 4) := ⟨fun _ ↦ trivial⟩
  let μ : Measure (Fin 4) := (1 / 4 : ℝ≥0∞) • Measure.count
  have hμ : IsProbabilityMeasure μ := by
    refine isProbabilityMeasure_iff.2 ?_
    rw [smul_apply, smul_eq_mul, Measure.count_univ]; norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let X : Fin 4 → ℝ := ![0, 0, 1, 1]
  let η : ℕ → Fin 4 → ℝ := fun _ ↦ ![0, 1, 2, 3]
  have hXm : Measurable X := Measurable.of_discrete
  have hηm : ∀ n, Measurable (η n) := fun _ ↦ Measurable.of_discrete
  have hX2 : MemLp X 2 μ :=
    MemLp.of_bound hXm.aestronglyMeasurable 1
      (Eventually.of_forall fun i ↦ by fin_cases i <;> simp [X])
  have hη_mem : ∀ n, MemLp (η n) 2 μ := fun n ↦
    MemLp.of_bound (hηm n).aestronglyMeasurable 3
      (Eventually.of_forall fun i ↦ by fin_cases i <;> simp [η]; norm_num)
  have hμ_real : ∀ s : Set (Fin 4),
      μ.real s = (∑ x : Fin 4, if x ∈ s then (1 : ℝ) else 0) / 4 := by
    intro s
    rw [Measure.real, smul_apply, smul_eq_mul, Measure.count_apply_finite s (Set.toFinite s)]
    have h_eq : (Set.toFinite s).toFinset = Finset.univ.filter (· ∈ s) := by ext x; simp
    rw [h_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; norm_num; ring
  have h_int_fintype : ∀ g : Fin 4 → ℝ,
      ∫ ω, g ω ∂μ = (1 / 4 : ℝ) * ∑ ω : Fin 4, g ω := by
    intro g
    rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have h_sing : μ.real {ω} = 1 / 4 := by
      rw [hμ_real, Fin.sum_univ_four]; fin_cases ω <;> simp
    rw [h_sing, smul_eq_mul]
  have hvar_η : ∀ n, Var[η n; μ] ≤ 2 := by
    intro n
    rw [variance_eq_integral (hηm n).aemeasurable]
    have hmean : ∫ ω, η n ω ∂μ = 3 / 2 := by
      rw [h_int_fintype, Fin.sum_univ_four]; simp [η]; norm_num
    simp_rw [hmean]
    rw [h_int_fintype, Fin.sum_univ_four]; simp [η]; norm_num
  let ℱ₁ := noisyDialogueFiltration₁ μ (le_top : benchG₁₀ ≤ _) (le_top : benchG₂₀ ≤ _) X hηm hηm
  let ℱ₂ := noisyDialogueFiltration₂ μ (le_top : benchG₁₀ ≤ _) (le_top : benchG₂₀ ≤ _) X hηm hηm
  have h_bound := (ex_com_noise
    (G₁₀ := benchG₁₀) (G₂₀ := benchG₂₀) le_top le_top hX2 hηm hηm hη_mem hη_mem
    (by norm_num : (0 : ℝ) ≤ 2) hvar_η hvar_η).2
  have h_ce_G₁₀ : μ[X | benchG₁₀] = X := by
    refine condExp_of_stronglyMeasurable (le_top : benchG₁₀ ≤ _) ?_ (hX2.integrable one_le_two)
    refine Measurable.stronglyMeasurable fun s _ ↦ ?_
    by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s
    · have huniv : X ⁻¹' s = Set.univ := by ext i; fin_cases i <;> simp [X, h0, h1]
      rw [huniv]; exact @MeasurableSet.univ (Fin 4) benchG₁₀
    · have hset : X ⁻¹' s = ({0, 1} : Set (Fin 4)) := by ext i; fin_cases i <;> simp [X, h0, h1]
      rw [hset]
      exact @MeasurableSpace.measurableSet_generateFrom (Fin 4)
        {({0, 1} : Set (Fin 4))} ({0, 1} : Set (Fin 4)) (Set.mem_singleton _)
    · have hset : X ⁻¹' s = ({0, 1} : Set (Fin 4))ᶜ := by
        ext i; fin_cases i <;> simp [X, h0, h1]
      rw [hset]
      exact (@MeasurableSpace.measurableSet_generateFrom (Fin 4)
        {({0, 1} : Set (Fin 4))} ({0, 1} : Set (Fin 4)) (Set.mem_singleton _)).compl
    · have hemp : X ⁻¹' s = ∅ := by ext i; fin_cases i <;> simp [X, h0, h1]
      rw [hemp]; exact @MeasurableSet.empty (Fin 4) benchG₁₀
  have h_ce_G₂₀ : μ[X | benchG₂₀] =ᵐ[μ] fun _ ↦ (1 / 2 : ℝ) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (le_top : benchG₂₀ ≤ _)
      (hX2.integrable one_le_two) (fun _ _ _ ↦ (integrable_const _).integrableOn)
      (fun s hs _ ↦ ?_)
      (@stronglyMeasurable_const (Fin 4) ℝ benchG₂₀ _ (1 / 2 : ℝ)).aestronglyMeasurable).symm
    have h_symm : (0 ∈ s ↔ 3 ∈ s) ∧ (1 ∈ s ↔ 2 ∈ s) := by
      induction s, hs using MeasurableSpace.generateFrom_induction with
      | hC t ht => rcases Set.mem_singleton_iff.1 ht with rfl; simp
      | empty => simp
      | compl t _ ih =>
        have ih' := ih (measure_lt_top μ t)
        exact ⟨not_congr ih'.1, not_congr ih'.2⟩
      | iUnion f _ ih =>
        simp only [Set.mem_iUnion]
        exact ⟨⟨fun ⟨n, hn⟩ ↦ ⟨n, (ih n (measure_lt_top μ (f n))).1.1 hn⟩,
            fun ⟨n, hn⟩ ↦ ⟨n, (ih n (measure_lt_top μ (f n))).1.2 hn⟩⟩,
          ⟨fun ⟨n, hn⟩ ↦ ⟨n, (ih n (measure_lt_top μ (f n))).2.1 hn⟩,
            fun ⟨n, hn⟩ ↦ ⟨n, (ih n (measure_lt_top μ (f n))).2.2 hn⟩⟩⟩
    rw [← integral_indicator MeasurableSet.of_discrete,
      ← integral_indicator MeasurableSet.of_discrete,
      h_int_fintype, h_int_fintype, Fin.sum_univ_four, Fin.sum_univ_four]
    by_cases h0 : (0 : Fin 4) ∈ s <;> by_cases h1 : (1 : Fin 4) ∈ s
    · have h3 : (3 : Fin 4) ∈ s := h_symm.1.1 h0
      have h2 : (2 : Fin 4) ∈ s := h_symm.2.1 h1
      simp [X, h0, h1, h2, h3]; norm_num
    · have h3 : (3 : Fin 4) ∈ s := h_symm.1.1 h0
      have h2 : (2 : Fin 4) ∉ s := mt h_symm.2.2 h1
      simp [X, h0, h1, h2, h3]; norm_num
    · have h3 : (3 : Fin 4) ∉ s := mt h_symm.1.2 h0
      have h2 : (2 : Fin 4) ∈ s := h_symm.2.1 h1
      simp [X, h0, h1, h2, h3]; norm_num
    · have h3 : (3 : Fin 4) ∉ s := mt h_symm.1.2 h0
      have h2 : (2 : Fin 4) ∉ s := mt h_symm.2.2 h1
      simp [X, h0, h1, h2, h3]
  have h_F₂_one : ℱ₂ 1 = ⊤ := by
    refine eq_top_iff.2 fun s _ ↦ ?_
    have h_decomp : s = ⋃ i ∈ s, ({i} : Set (Fin 4)) := by ext x; simp
    rw [h_decomp]
    refine MeasurableSet.biUnion (Set.to_countable s) fun i _ ↦ ?_
    have hle : MeasurableSpace.comap (fun ω ↦ (μ[X | ℱ₁ 0]) ω + η 0 ω) Real.measurableSpace ≤
        ℱ₂ 1 := le_sup_right
    have hfn : (fun ω ↦ (μ[X | ℱ₁ 0]) ω + η 0 ω) = (![0, 1, 3, 4] : Fin 4 → ℝ) := by
      have h0 : ℱ₁ 0 = benchG₁₀ := rfl
      rw [h0, h_ce_G₁₀]; ext j; fin_cases j <;> simp [X, η] <;> norm_num
    refine hle _ ⟨{(![0, 1, 3, 4] : Fin 4 → ℝ) i}, measurableSet_singleton _, ?_⟩
    rw [hfn]; ext j; fin_cases i <;> fin_cases j <;> simp
  have h_F₁_one : ℱ₁ 1 = ⊤ := by
    have h_ae_eq : (fun ω ↦ (μ[X | ℱ₂ 0]) ω + η 0 ω) =ᵐ[μ]
        (![1 / 2, 3 / 2, 5 / 2, 7 / 2] : Fin 4 → ℝ) := by
      have h0 : ℱ₂ 0 = benchG₂₀ := rfl
      filter_upwards [h_ce_G₂₀] with ω hω
      simp only [h0, hω]; fin_cases ω <;> simp [η] <;> norm_num
    have h_pt_eq : (fun ω ↦ (μ[X | ℱ₂ 0]) ω + η 0 ω) =
        (![1 / 2, 3 / 2, 5 / 2, 7 / 2] : Fin 4 → ℝ) := by
      ext ω
      have hpos : μ {ω} ≠ 0 := by
        rw [smul_apply, smul_eq_mul, Measure.count_singleton]; norm_num
      by_contra hne
      have hsub : {ω} ⊆
          {x | (μ[X | ℱ₂ 0]) x + η 0 x ≠ (![1 / 2, 3 / 2, 5 / 2, 7 / 2] : Fin 4 → ℝ) x} :=
        Set.singleton_subset_iff.2 hne
      exact hpos (measure_mono_null hsub (ae_iff.1 h_ae_eq))
    refine eq_top_iff.2 fun s _ ↦ ?_
    have h_decomp : s = ⋃ i ∈ s, ({i} : Set (Fin 4)) := by ext x; simp
    rw [h_decomp]
    refine MeasurableSet.biUnion (Set.to_countable s) fun i _ ↦ ?_
    have hle : MeasurableSpace.comap (fun ω ↦ (μ[X | ℱ₂ 0]) ω + η 0 ω) Real.measurableSpace ≤
        ℱ₁ 1 := le_sup_right
    refine hle _ ⟨{(![1 / 2, 3 / 2, 5 / 2, 7 / 2] : Fin 4 → ℝ) i}, measurableSet_singleton _, ?_⟩
    rw [h_pt_eq]; ext j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have h_ci : ∀ n : ℕ, ∃ m > n,
      IsCommonInfo μ (ℱ₁ m) (ℱ₂ m) (μ[X | ℱ₁ n]) ∧
      IsCommonInfo μ (ℱ₁ m) (ℱ₂ m) (μ[X | ℱ₂ n]) := by
    intro n
    have h1top : ℱ₁ (n + 1) = ⊤ := eq_top_iff.2 (h_F₁_one ▸ ℱ₁.mono (Nat.succ_pos n))
    have h2top : ℱ₂ (n + 1) = ⊤ := eq_top_iff.2 (h_F₂_one ▸ ℱ₂.mono (Nat.succ_pos n))
    refine ⟨n + 1, Nat.lt_succ_self n, ?_, ?_⟩
    · rw [h1top, h2top, isCommonInfo_def]
      have hmax := rvCommonKnowledgeSet_max_ae (μ := μ) (G₁ := ⊤) (G₂ := ⊤) le_rfl
        (μ[X | ℱ₁ n]) (@MeasurableSet.univ (Fin 4) (⊤ ⊓ ⊤))
        (by rw [Set.indicator_univ]; exact fun _ _ ↦ ⟨trivial, trivial⟩)
      simp only [← Set.compl_eq_univ_sdiff] at hmax
      exact (ae_iff.2 hmax)
    · rw [h1top, h2top, isCommonInfo_def]
      have hmax := rvCommonKnowledgeSet_max_ae (μ := μ) (G₁ := ⊤) (G₂ := ⊤) le_rfl
        (μ[X | ℱ₂ n]) (@MeasurableSet.univ (Fin 4) (⊤ ⊓ ⊤))
        (by rw [Set.indicator_univ]; exact fun _ _ ↦ ⟨trivial, trivial⟩)
      simp only [← Set.compl_eq_univ_sdiff] at hmax
      exact (ae_iff.2 hmax)
  have h_nielsen := theo_dialog_nielsen ℱ₁ ℱ₂ (hX2.integrable one_le_two) h_ci
  exact ⟨μ, ℱ₁, ℱ₂, X, hμ, h_nielsen, h_bound⟩

end NonVacuityWitness

end Papers.arxiv_2606_11902
