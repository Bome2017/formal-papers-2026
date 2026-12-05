module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang,
"A Finite-Entropy Criterion for the Entropic Conditional Central Limit Theorem",
arXiv:2608.30579 (v1), https://arxiv.org/abs/2608.30579.
Original paper copyright (c) 2026 Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See Papers/arxiv-2608.30579/README.md.
-/

public import Papers.arxiv_2608_30579.ConditionalSmoothing

import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Conditional Fisher-Information Convergence under Gaussian Smoothing

Proof of Proposition 3.2 (`\label{prop:conditional-fisher}`, Conditional Fisher-information
convergence) of `arXiv:2608.30579v1` on both Markov kernels and random-variable sequences.

## Main declarations

- `Papers.«arxiv-2608.30579».condLocationFisherInfo_tendsto_inv_variance_of_gaussianSmoothed`:
  kernel-level Proposition 3.2 (`𝔼[J(κ_n(Y_n))] → s2⁻¹`).
- `Papers.«arxiv-2608.30579».condLocationFisherInfoRV_tendsto_inv_variance`: random-variable
  Proposition 3.2 matching `\label{prop:conditional-fisher}` (Eqs. (3.1)–(3.5)) 1-to-1.

## Source correspondence

- `finite_entropy_cclt_arxiv.tex` (`arXiv:2608.30579v1`):
  - Section 3.2 (`\label{prop:conditional-fisher}`), Eqs. (3.1)–(3.15).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_30579

/-! ### Conditional Fisher-information convergence (Proposition 3.2) -/

section ConditionalFisherConvergence

private lemma exists_measurable_klTerm_and_prob_gt {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ₀ κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ₀] [IsMarkovKernel κ]
    (ν : Measure 𝓨) {a : ℝ} (ha : 0 < a)
    (hκ_ae : κ =ᵐ[ν] fun y ↦ κ₀ y ∗ gaussianReal 0 a.toNNReal)
    (h2₀ : ∀ᵐ y ∂ν, MemLp id 2 (κ₀ y)) :
    ∃ klM : 𝓨 → ℝ, Measurable klM ∧
      (∀ᵐ y ∂ν,
        (klDiv (κ y) (gaussianReal (∫ x, x ∂(κ y)) (Var[id; κ y]).toNNReal)).toReal = klM y) ∧
      ∀ δ : ℝ, ν.real {y : 𝓨 | klM y ≤ δ}ᶜ =
        ν.real {y : 𝓨 |
          δ < (klDiv (κ y) (gaussianReal (∫ x, x ∂(κ y)) (Var[id; κ y]).toNNReal)).toReal} := by
  have h2_κ := ae_memLp_id_two_of_ae_conv_gaussianReal κ₀ κ hκ_ae h2₀
  let klTerm (y : 𝓨) : ℝ :=
    (klDiv (κ y) (gaussianReal (∫ x, x ∂(κ y)) (Var[id; κ y]).toNNReal)).toReal
  have haem_kl : AEMeasurable klTerm ν :=
    (((Real.measurable_log.comp (measurable_const.mul (measurable_condVariance κ))).const_mul
      2⁻¹).aemeasurable.sub (aemeasurable_diffEntropy_kernel κ h2_κ).ereal_toReal).congr
      (ae_klDiv_gaussianReal_eq_entropy_gap κ₀ κ ha hκ_ae h2₀)
  refine ⟨haem_kl.mk klTerm, haem_kl.measurable_mk, haem_kl.ae_eq_mk, fun δ ↦ ?_⟩
  refine measureReal_congr (haem_kl.ae_eq_mk.mono fun y hy ↦ ?_)
  change ¬(haem_kl.mk klTerm y ≤ δ) ↔ δ < klTerm y
  rw [not_le, hy]

private lemma tendsto_prob_klDiv_gt_zero
    {𝓨 : ℕ → Type*} [∀ n, MeasurableSpace (𝓨 n)]
    (κ₀ : ∀ n, Kernel (𝓨 n) ℝ) [∀ n, IsMarkovKernel (κ₀ n)]
    (κ : ∀ n, Kernel (𝓨 n) ℝ) [∀ n, IsMarkovKernel (κ n)]
    (ν : ∀ n, Measure (𝓨 n)) [∀ n, IsProbabilityMeasure (ν n)]
    {a : ℝ} (ha : 0 < a)
    (hκ_ae : ∀ n, κ n =ᵐ[ν n] fun y ↦ κ₀ n y ∗ gaussianReal 0 a.toNNReal)
    (h2₀ : ∀ n, ∀ᵐ y ∂(ν n), MemLp id 2 (κ₀ n y))
    (hvar_int : ∀ n, Integrable (fun y ↦ Var[id; κ n y]) (ν n))
    {l : ℝ → ℝ} (hl_lim : Tendsto l atTop (𝓝 0))
    (htail : ∀ n R, 0 ≤ R → condTailSecondMoment (κ n) (ν n) R ≤ l R)
    (hH_ev_bot : ∀ᶠ n in atTop, ⊥ < condDiffEntropy (κ n) (ν n))
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hjump_lim : Tendsto (fun n ↦
      (erealExpect (fun yy : 𝓨 n × 𝓨 n ↦
        diffEntropy (scaledConv (κ n yy.1) (κ n yy.2) lam)) ((ν n).prod (ν n))).toReal -
      (condDiffEntropy (κ n) (ν n)).toReal) atTop (𝓝 0)) :
    ∀ δ > 0, Tendsto (fun n ↦ (ν n).real {y : 𝓨 n |
      δ < (klDiv (κ n y) (gaussianReal (∫ x, x ∂(κ n y)) (Var[id; κ n y]).toNNReal)).toReal})
      atTop (𝓝 0) := by
  intro δ hδ
  rw [Metric.tendsto_atTop]
  by_contra hnot
  push Not at hnot
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := hnot
  choose next hge hbad using fun N ↦ hη₀ N
  let φ : ℕ → ℕ := fun k ↦ Nat.rec (next 0) (fun _ prev ↦ next (prev + 1)) k
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hge (φ k + 1))
  obtain ⟨l₁, _, hl₁_lim, hU₁⟩ := exists_antitone_tail_envelope_and_prob_compl_le κ ν hl_lim
    (fun n R _ ↦ integrable_tailSecondMoment_of_integrable_variance (κ n) (hvar_int n) R)
    htail (div_pos hη₀_pos two_pos)
  let K_bad : Set (WeightedL1 × WeightedL1) :=
    {pq ∈ closedSmoothedTailClass a l₁ ×ˢ closedSmoothedTailClass a l₁ |
      δ ≤ weightedL1KLGap pq.1 ∧ δ ≤ weightedL1KLGap pq.2}
  have hK_comp : IsCompact K_bad :=
    isCompact_closedSmoothedTailClass_prod_subset ha hl₁_lim
      ((isClosed_preimage_weightedL1KLGap_proj ha hl₁_lim continuousOn_fst
        (fun _ hx ↦ hx.1) isClosed_Ici).inter
        (isClosed_preimage_weightedL1KLGap_proj ha hl₁_lim continuousOn_snd
          (fun _ hx ↦ hx.2) isClosed_Ici))
  obtain ⟨γ, hγ_pos, hγ⟩ := exists_pos_min_scaledConvEntropyGap_of_isCompact ha hl₁_lim hlam0 hlam1
    hK_comp (fun _ hpq ↦ hpq.1) fun pq hpq hzero ↦ by
    have hkl := (scaledConvEntropyGap_eq_zero_props ha hl₁_lim hlam0 hlam1 hpq.1 hzero).1
    have hge : δ ≤ weightedL1KLGap pq.1 := hpq.2.1
    rw [weightedL1KLGap_def] at hge
    linarith [hkl, hge, hδ]
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hH_ev_bot.and
    (Metric.tendsto_nhds.mp hjump_lim (γ * (η₀ / 2) ^ 2) (by positivity)))
  let n := φ K₀
  obtain ⟨hbot_n, hjump_lt⟩ := hK₀ n (hφ_mono.id_le K₀)
  have h2_n := ae_memLp_id_two_of_ae_conv_gaussianReal (κ₀ n) (κ n) (hκ_ae n) (h2₀ n)
  obtain ⟨_, hint_h, hint_sc, hae_nonneg, hgap_eq⟩ :=
    condScaledConvEntropyGap_eq_integral (κ n) h2_n (hvar_int n) hlam0 hlam1 hbot_n
  obtain ⟨U, hU_m, hU_sub, hU_compl⟩ := hU₁ n
  obtain ⟨klM, hm_kl, hae_kl_mk, hkl_compl_eq⟩ :=
    exists_measurable_klTerm_and_prob_gt (κ₀ n) (κ n) (ν n) ha (hκ_ae n) (h2₀ n)
  let B : Set (𝓨 n) := {y : 𝓨 n | δ < klM y}
  have hB_m : MeasurableSet B := measurableSet_lt measurable_const hm_kl
  have hB_ge : η₀ ≤ (ν n).real B := by
    have hb : η₀ ≤ dist ((ν n).real {y : 𝓨 n | δ < (klDiv (κ n y)
        (gaussianReal (∫ x, x ∂(κ n y)) (Var[id; κ n y]).toNNReal)).toReal}) 0 := by
      cases K₀ with
      | zero => exact hbad 0
      | succ m => exact hbad (φ m + 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, ← hkl_compl_eq δ] at hb
    rwa [show {y : 𝓨 n | klM y ≤ δ}ᶜ = B by ext y; simp [B, not_le]] at hb
  let G : Set (𝓨 n) := B ∩ U
  have hG_m : MeasurableSet G := hB_m.inter hU_m
  have hG_ge : η₀ / 2 ≤ (ν n).real G := by
    classical
    have hsub : B ⊆ G ∪ Uᶜ := fun y hy ↦ if hyU : y ∈ U then Or.inl ⟨hy, hyU⟩ else Or.inr hyU
    linarith [(measureReal_mono (μ := ν n) hsub).trans (measureReal_union_le G Uᶜ)]
  have hG_prod_ge : (η₀ / 2) ^ 2 ≤ ((ν n).prod (ν n)).real (G ×ˢ G) := by
    have hprod_eq : ((ν n).prod (ν n)) (G ×ˢ G) = (ν n) G * (ν n) G := by
      rw [Measure.prod_apply (hG_m.prod hG_m)]
      have hsec : (fun y ↦ (ν n) (Prod.mk y ⁻¹' (G ×ˢ G))) = G.indicator (fun _ ↦ (ν n) G) := by
        ext y; by_cases hy : y ∈ G <;> simp [hy]
      rw [hsec, lintegral_indicator_const hG_m, mul_comm]
    rw [Measure.real, hprod_eq, ENNReal.toReal_mul, sq]
    exact mul_self_le_mul_self (by positivity) hG_ge
  have hae_kl_id := ae_klDiv_gaussianReal_eq_entropy_gap (κ₀ n) (κ n) ha (hκ_ae n) (h2₀ n)
  have hae_good := (hκ_ae n).and ((h2₀ n).and (hae_kl_id.and hae_kl_mk))
  have hae_gap_ge : ∀ᵐ yy ∂((ν n).prod (ν n)),
      (G ×ˢ G).indicator (fun _ ↦ γ) yy ≤
        (diffEntropy (scaledConv (κ n yy.1) (κ n yy.2) lam)).toReal -
          (lam ^ 2 * (diffEntropy (κ n yy.1)).toReal +
            (1 - lam ^ 2) * (diffEntropy (κ n yy.2)).toReal) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hae_good,
      measurePreserving_snd.quasiMeasurePreserving.ae hae_good, hae_nonneg] with yy
      ⟨hκ₁, hy₀₁, hkl₁, hmk₁⟩ ⟨hκ₂, hy₀₂, hkl₂, hmk₂⟩ hnn
    by_cases hyy : yy ∈ G ×ˢ G
    · rw [Set.indicator_of_mem hyy]
      obtain ⟨hp₁_mem, hkl₁_eq⟩ :=
        centeredSmoothedWeightedL1_mem_and_klGap hy₀₁ ha hκ₁ (hU_sub hyy.1.2) hkl₁
      obtain ⟨hp₂_mem, hkl₂_eq⟩ :=
        centeredSmoothedWeightedL1_mem_and_klGap hy₀₂ ha hκ₂ (hU_sub hyy.2.2) hkl₂
      have hk1' : δ ≤ weightedL1KLGap (centeredSmoothedWeightedL1 hy₀₁ ha) := by
        rw [hkl₁_eq, hmk₁]; exact (hyy.1.1 : δ < klM yy.1).le
      have hk2' : δ ≤ weightedL1KLGap (centeredSmoothedWeightedL1 hy₀₂ ha) := by
        rw [hkl₂_eq, hmk₂]; exact (hyy.2.1 : δ < klM yy.2).le
      rw [hκ₁, hκ₂, ← scaledConvEntropyGap_centeredSmoothedWeightedL1 hy₀₁ hy₀₂ ha lam]
      exact hγ _ ⟨⟨hp₁_mem, hp₂_mem⟩, hk1', hk2'⟩
    · rw [Set.indicator_of_notMem hyy]; exact hnn
  have hgamma_le := (mul_le_mul_of_nonneg_left hG_prod_ge hγ_pos.le).trans
    (mul_measureReal_le_condScaledConvEntropyGap (κ n) hint_h hint_sc hgap_eq
      (hG_m.prod hG_m) hae_gap_ge)
  rw [Real.dist_eq, sub_zero] at hjump_lt
  linarith [le_abs_self ((erealExpect (fun yy : 𝓨 n × 𝓨 n ↦
    diffEntropy (scaledConv (κ n yy.1) (κ n yy.2) lam)) ((ν n).prod (ν n))).toReal -
    (condDiffEntropy (κ n) (ν n)).toReal)]

private lemma tendsto_prob_abs_variance_sub_gt_zero
    {𝓨 : ℕ → Type*} [∀ n, MeasurableSpace (𝓨 n)]
    (κ₀ : ∀ n, Kernel (𝓨 n) ℝ) [∀ n, IsMarkovKernel (κ₀ n)]
    (κ : ∀ n, Kernel (𝓨 n) ℝ) [∀ n, IsMarkovKernel (κ n)]
    (ν : ∀ n, Measure (𝓨 n)) [∀ n, IsProbabilityMeasure (ν n)]
    {a : ℝ} (ha : 0 < a)
    (hκ_ae : ∀ n, κ n =ᵐ[ν n] fun y ↦ κ₀ n y ∗ gaussianReal 0 a.toNNReal)
    (h2₀ : ∀ n, ∀ᵐ y ∂(ν n), MemLp id 2 (κ₀ n y))
    (hvar_int : ∀ n, Integrable (fun y ↦ Var[id; κ n y]) (ν n))
    {l : ℝ → ℝ} (hl_lim : Tendsto l atTop (𝓝 0))
    (htail : ∀ n R, 0 ≤ R → condTailSecondMoment (κ n) (ν n) R ≤ l R)
    {s2 : ℝ} (hσ_pos : 0 < s2) (hvar_lim : Tendsto (fun n ↦ condVariance (κ n) (ν n)) atTop (𝓝 s2))
    (hH_ev_bot : ∀ᶠ n in atTop, ⊥ < condDiffEntropy (κ n) (ν n))
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hjump_lim : Tendsto (fun n ↦
      (erealExpect (fun yy : 𝓨 n × 𝓨 n ↦
        diffEntropy (scaledConv (κ n yy.1) (κ n yy.2) lam)) ((ν n).prod (ν n))).toReal -
      (condDiffEntropy (κ n) (ν n)).toReal) atTop (𝓝 0))
    (hkl_tendsto_zero : ∀ δ > 0, Tendsto (fun n ↦ (ν n).real {y : 𝓨 n |
      δ < (klDiv (κ n y) (gaussianReal (∫ x, x ∂(κ n y)) (Var[id; κ n y]).toNNReal)).toReal})
      atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (ν n).real {y : 𝓨 n | ε < |Var[id; κ n y] - s2|}) atTop (𝓝 0) := by
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro η hη
  let ε₁ := min ε s2
  have hε₁_pos : 0 < ε₁ := lt_min hε hσ_pos
  obtain ⟨R_hl, hR_hl⟩ := Metric.tendsto_atTop.mp hl_lim (ε₁ / 9) (by positivity)
  let R₀ : ℝ := max R_hl 1
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le (le_max_right _ _)
  have hl_R₀ : l R₀ ≤ ε₁ / 9 := by
    have hd := hR_hl R₀ (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at hd; exact (le_abs_self _).trans hd.le
  let α : ℝ := min (η / 4) (min (1 / 4) (min (ε₁ / (9 * R₀ ^ 2)) (ε₁ / (27 * (s2 + ε₁)))))
  have hα_pos : 0 < α := by positivity
  obtain ⟨l₁, _, hl₁_lim, hU₁⟩ := exists_antitone_tail_envelope_and_prob_compl_le κ ν hl_lim
    (fun n R _ ↦ integrable_tailSecondMoment_of_integrable_variance (κ n) (hvar_int n) R)
    htail hα_pos
  let K_var : Set (WeightedL1 × WeightedL1) :=
    {pq ∈ closedSmoothedTailClass a l₁ ×ˢ closedSmoothedTailClass a l₁ |
      weightedL1KLGap pq.1 ≤ 1 ∧ weightedL1KLGap pq.2 ≤ 1 ∧
      ε₁ / 3 ≤ |varOfWeightedL1 pq.1 - varOfWeightedL1 pq.2|}
  have hK_var_comp : IsCompact K_var := by
    have hclosed : IsClosed {pq : closedSmoothedTailClass a l₁ ×ˢ closedSmoothedTailClass a l₁ |
        weightedL1KLGap pq.1.1 ≤ 1 ∧ weightedL1KLGap pq.1.2 ≤ 1 ∧
        ε₁ / 3 ≤ |varOfWeightedL1 pq.1.1 - varOfWeightedL1 pq.1.2|} := by
      have h1 := isClosed_preimage_weightedL1KLGap_proj ha hl₁_lim continuousOn_fst
        (fun _ hx ↦ hx.1) isClosed_Iic (S := Set.Iic 1)
      have h2 := isClosed_preimage_weightedL1KLGap_proj ha hl₁_lim continuousOn_snd
        (fun _ hx ↦ hx.2) isClosed_Iic (S := Set.Iic 1)
      have h3 : IsClosed {pq : closedSmoothedTailClass a l₁ ×ˢ closedSmoothedTailClass a l₁ |
          ε₁ / 3 ≤ |varOfWeightedL1 pq.1.1 - varOfWeightedL1 pq.1.2|} :=
        isClosed_Ici.preimage
          ((continuous_varOfWeightedL1.comp (continuous_fst.comp continuous_subtype_val)).sub
            (continuous_varOfWeightedL1.comp
              (continuous_snd.comp continuous_subtype_val))).abs
      have hclosed_eq :
          {pq : closedSmoothedTailClass a l₁ ×ˢ closedSmoothedTailClass a l₁ |
            weightedL1KLGap pq.1.1 ≤ 1 ∧ weightedL1KLGap pq.1.2 ≤ 1 ∧
            ε₁ / 3 ≤ |varOfWeightedL1 pq.1.1 - varOfWeightedL1 pq.1.2|} =
          {x : closedSmoothedTailClass a l₁ ×ˢ closedSmoothedTailClass a l₁ |
            weightedL1KLGap x.1.1 ∈ Set.Iic 1} ∩
          ({x : closedSmoothedTailClass a l₁ ×ˢ closedSmoothedTailClass a l₁ |
            weightedL1KLGap x.1.2 ∈ Set.Iic 1} ∩
          {pq : closedSmoothedTailClass a l₁ ×ˢ closedSmoothedTailClass a l₁ |
            ε₁ / 3 ≤ |varOfWeightedL1 pq.1.1 - varOfWeightedL1 pq.1.2|}) := by
        ext x; rfl
      rw [hclosed_eq]
      exact h1.inter (h2.inter h3)
    exact isCompact_closedSmoothedTailClass_prod_subset ha hl₁_lim hclosed
  obtain ⟨γ₁, hγ₁_pos, hγ₁⟩ := exists_pos_min_scaledConvEntropyGap_of_isCompact ha hl₁_lim hlam0
    hlam1 hK_var_comp (fun _ hpq ↦ hpq.1) fun pq hpq hzero ↦ by
    have hv_eq := (scaledConvEntropyGap_eq_zero_props ha hl₁_lim hlam0 hlam1 hpq.1 hzero).2
    have hge : ε₁ / 3 ≤ |varOfWeightedL1 pq.1 - varOfWeightedL1 pq.2| := hpq.2.2.2
    rw [hv_eq, sub_self, abs_zero] at hge; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hH_ev_bot.and
    ((Metric.tendsto_nhds.mp hvar_lim (ε₁ / 9) (by positivity)).and
      ((Metric.tendsto_nhds.mp (hkl_tendsto_zero 1 zero_lt_one) α hα_pos).and
        (Metric.tendsto_nhds.mp hjump_lim (γ₁ * α ^ 2) (by positivity)))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hbot_n, hvar_close, hkl_small, hjump_small⟩ := hN n hn
  have h2_n := ae_memLp_id_two_of_ae_conv_gaussianReal (κ₀ n) (κ n) (hκ_ae n) (h2₀ n)
  obtain ⟨_, hint_h, hint_sc, hae_nonneg, hgap_eq⟩ :=
    condScaledConvEntropyGap_eq_integral (κ n) h2_n (hvar_int n) hlam0 hlam1 hbot_n
  obtain ⟨U, hU_m, hU_sub, hU_compl⟩ := hU₁ n
  obtain ⟨klM, hm_kl, hae_kl_mk, hkl_compl_eq⟩ :=
    exists_measurable_klTerm_and_prob_gt (κ₀ n) (κ n) (ν n) ha (hκ_ae n) (h2₀ n)
  let R_kl : Set (𝓨 n) := {y : 𝓨 n | klM y ≤ 1}
  have hR_kl_m : MeasurableSet R_kl := measurableSet_le hm_kl measurable_const
  have hR_kl_compl : (ν n).real R_klᶜ < α := by
    rw [← hkl_compl_eq 1, Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hkl_small
    exact hkl_small
  let G_n : Set (𝓨 n) := U ∩ R_kl
  have hG_n_m : MeasurableSet G_n := hU_m.inter hR_kl_m
  have hG_n_compl : (ν n).real G_nᶜ ≤ 2 * α := by
    have hsub : G_nᶜ ⊆ Uᶜ ∪ R_klᶜ := fun y hy ↦ by
      rw [mem_compl_iff, mem_inter_iff, not_and_or] at hy; exact hy
    exact (measureReal_mono (μ := ν n) hsub).trans
      ((measureReal_union_le Uᶜ R_klᶜ).trans (by linarith))
  let E_pair : Set (𝓨 n × 𝓨 n) :=
    (G_n ×ˢ G_n) ∩ {yy : 𝓨 n × 𝓨 n | ε₁ / 3 < |Var[id; κ n yy.1] - Var[id; κ n yy.2]|}
  have hE_pair_m : MeasurableSet E_pair :=
    (hG_n_m.prod hG_n_m).inter
      (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (((measurable_condVariance (κ n)).comp measurable_fst).sub
          ((measurable_condVariance (κ n)).comp measurable_snd))))
  have hae_kl_id := ae_klDiv_gaussianReal_eq_entropy_gap (κ₀ n) (κ n) ha (hκ_ae n) (h2₀ n)
  have hae_good := (hκ_ae n).and ((h2₀ n).and (hae_kl_id.and hae_kl_mk))
  have hae_E_ge : ∀ᵐ yy ∂((ν n).prod (ν n)),
      E_pair.indicator (fun _ ↦ γ₁) yy ≤
        (diffEntropy (scaledConv (κ n yy.1) (κ n yy.2) lam)).toReal -
          (lam ^ 2 * (diffEntropy (κ n yy.1)).toReal +
            (1 - lam ^ 2) * (diffEntropy (κ n yy.2)).toReal) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hae_good,
      measurePreserving_snd.quasiMeasurePreserving.ae hae_good, hae_nonneg] with yy
      ⟨hκ₁, hy₀₁, hkl₁, hmk₁⟩ ⟨hκ₂, hy₀₂, hkl₂, hmk₂⟩ hnn
    by_cases hyy : yy ∈ E_pair
    · rw [Set.indicator_of_mem hyy]
      obtain ⟨hp₁_mem, hkl₁_eq⟩ :=
        centeredSmoothedWeightedL1_mem_and_klGap hy₀₁ ha hκ₁ (hU_sub hyy.1.1.1) hkl₁
      obtain ⟨hp₂_mem, hkl₂_eq⟩ :=
        centeredSmoothedWeightedL1_mem_and_klGap hy₀₂ ha hκ₂ (hU_sub hyy.1.2.1) hkl₂
      have hv_diff : ε₁ / 3 ≤ |varOfWeightedL1 (centeredSmoothedWeightedL1 hy₀₁ ha) -
          varOfWeightedL1 (centeredSmoothedWeightedL1 hy₀₂ ha)| := by
        rw [varOfWeightedL1_centeredSmoothedWeightedL1 hy₀₁ ha,
          varOfWeightedL1_centeredSmoothedWeightedL1 hy₀₂ ha, ← hκ₁, ← hκ₂]
        exact le_of_lt hyy.2
      have hk1' : weightedL1KLGap (centeredSmoothedWeightedL1 hy₀₁ ha) ≤ 1 := by
        rw [hkl₁_eq, hmk₁]; exact hyy.1.1.2
      have hk2' : weightedL1KLGap (centeredSmoothedWeightedL1 hy₀₂ ha) ≤ 1 := by
        rw [hkl₂_eq, hmk₂]; exact hyy.1.2.2
      rw [hκ₁, hκ₂, ← scaledConvEntropyGap_centeredSmoothedWeightedL1 hy₀₁ hy₀₂ ha lam]
      exact hγ₁ _ ⟨⟨hp₁_mem, hp₂_mem⟩, hk1', hk2', hv_diff⟩
    · rw [Set.indicator_of_notMem hyy]; exact hnn
  have hE_pair_lt : ((ν n).prod (ν n)).real E_pair < α ^ 2 := by
    have hle_int := mul_measureReal_le_condScaledConvEntropyGap (κ n) hint_h hint_sc hgap_eq
      hE_pair_m hae_E_ge
    rw [Real.dist_eq, sub_zero] at hjump_small
    exact (mul_lt_mul_iff_of_pos_left hγ₁_pos).mp
      (hle_int.trans_lt ((le_abs_self _).trans_lt hjump_small))
  let slice : 𝓨 n → ℝ := fun y₁ ↦ (ν n).real (Prod.mk y₁ ⁻¹' E_pair)
  have hmeas_m : Measurable (fun y₁ ↦ (ν n) (Prod.mk y₁ ⁻¹' E_pair)) := by
    have heq : (fun y₁ ↦ (ν n) (Prod.mk y₁ ⁻¹' E_pair)) =
        fun y₁ ↦ ∫⁻ y₂, E_pair.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y₁, y₂) ∂(ν n) :=
      funext fun y₁ ↦ (lintegral_indicator_one (measurable_prodMk_left hE_pair_m)).symm
    rw [heq]
    exact Measurable.lintegral_kernel_prod_right' (κ := Kernel.const (𝓨 n) (ν n))
      (measurable_const.indicator hE_pair_m)
  have hslice_int : Integrable slice (ν n) := by
    refine (integrable_const (1 : ℝ)).mono' hmeas_m.ennreal_toReal.aestronglyMeasurable
      (ae_of_all _ fun y₁ ↦ ?_)
    dsimp only [slice]
    rw [Measure.real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hslice_eq : ∫ y₁, slice y₁ ∂(ν n) = ((ν n).prod (ν n)).real E_pair := by
    rw [Measure.real, Measure.prod_apply hE_pair_m]
    exact integral_toReal hmeas_m.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)
  let BadSlice : Set (𝓨 n) := {y₁ : 𝓨 n | α ≤ slice y₁}
  have hBadSlice_lt : (ν n).real BadSlice < α := by
    have hm := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) hslice_int α
    change α * (ν n).real BadSlice ≤ ∫ y₁, slice y₁ ∂(ν n) at hm
    rw [hslice_eq] at hm
    exact (mul_lt_mul_iff_of_pos_left hα_pos).mp (hm.trans_lt (hE_pair_lt.trans_eq (sq α)))
  have hsub_bad : {y : 𝓨 n | ε < |Var[id; κ n y] - s2|} ⊆ G_nᶜ ∪ BadSlice := by
    intro y₁ hy₁
    by_cases hy₁G : y₁ ∈ G_n
    · right
      by_contra hy₁_not_bad
      simp only [BadSlice, mem_ofPred_eq, not_le] at hy₁_not_bad
      let A₁ : Set (𝓨 n) := G_n \ (Prod.mk y₁ ⁻¹' E_pair)
      have hA₁_m : MeasurableSet A₁ := hG_n_m.diff (measurable_prodMk_left hE_pair_m)
      have hA₁_compl : (ν n).real A₁ᶜ ≤ 3 * α := by
        classical
        have hsub_c : A₁ᶜ ⊆ G_nᶜ ∪ (Prod.mk y₁ ⁻¹' E_pair) := fun y₂ hy₂ ↦ by
          by_cases hy₂G : y₂ ∈ G_n
          · right; by_contra hy₂E; exact hy₂ ⟨hy₂G, hy₂E⟩
          · exact Or.inl hy₂G
        exact (measureReal_mono (μ := ν n) hsub_c).trans ((measureReal_union_le _ _).trans (by
          dsimp only [slice] at hy₁_not_bad; linarith))
      have hA₁_ge : 1 - 3 * α ≤ (ν n).real A₁ := by
        have hunion : (ν n).real A₁ + (ν n).real A₁ᶜ = 1 := by
          rw [← measureReal_union disjoint_compl_right hA₁_m.compl, union_compl_self, probReal_univ]
        linarith
      have hA₁_close (y₂ : 𝓨 n) (hy₂ : y₂ ∈ A₁) :
          |Var[id; κ n y₁] - Var[id; κ n y₂]| ≤ ε₁ / 3 := by
        have hnotE : (y₁, y₂) ∉ E_pair := hy₂.2
        simp only [E_pair, mem_inter_iff, mem_prod, mem_ofPred_eq, not_and, not_lt] at hnotE
        exact hnotE ⟨hy₁G, hy₂.1⟩
      have hvar_close' : |condVariance (κ n) (ν n) - s2| < ε₁ / 9 := by
        rw [Real.dist_eq] at hvar_close; exact hvar_close
      have hy₁_gt : ε₁ < |Var[id; κ n y₁] - s2| := (min_le_left ε s2).trans_lt hy₁
      rcases lt_or_ge (Var[id; κ n y₁]) s2 with hlt | hge
      · have hv₁_lt : Var[id; κ n y₁] < s2 - ε₁ := by
          rw [abs_of_neg (sub_neg.mpr hlt)] at hy₁_gt; linarith
        have h_on_A₁ : ∫ y₂ in A₁, Var[id; κ n y₂] ∂(ν n) ≤ s2 - 2 * ε₁ / 3 := by
          calc ∫ y₂ in A₁, Var[id; κ n y₂] ∂(ν n)
            _ ≤ ∫ _ in A₁, (s2 - 2 * ε₁ / 3) ∂(ν n) :=
                setIntegral_mono_on (hvar_int n).integrableOn
                  (integrable_const _).integrableOn hA₁_m fun y₂ hy₂ ↦ by
                    have hc := (abs_le.mp (hA₁_close y₂ hy₂)).1; linarith
            _ = (ν n).real A₁ * (s2 - 2 * ε₁ / 3) := by rw [setIntegral_const, smul_eq_mul]
            _ ≤ 1 * (s2 - 2 * ε₁ / 3) := by
                have hprob1 : (ν n).real A₁ ≤ 1 := by
                  simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
                have hnn_rhs : 0 ≤ s2 - 2 * ε₁ / 3 := by
                  have : ε₁ ≤ s2 := min_le_right ε s2; linarith
                exact mul_le_mul_of_nonneg_right hprob1 hnn_rhs
            _ = s2 - 2 * ε₁ / 3 := one_mul _
        have h_on_A₁c : ∫ y₂ in A₁ᶜ, Var[id; κ n y₂] ∂(ν n) ≤ 4 * ε₁ / 9 := by
          have hae_ub : ∀ᵐ y₂ ∂(ν n), Var[id; κ n y₂] ≤
              R₀ ^ 2 + tailSecondMoment (κ n y₂) R₀ := by
            filter_upwards [h2_n] with y₂ hy₂
            exact variance_le_sq_add_tailSecondMoment hy₂ R₀
          have htail_R₀ := integrable_tailSecondMoment_of_integrable_variance (κ n) (hvar_int n) R₀
          calc ∫ y₂ in A₁ᶜ, Var[id; κ n y₂] ∂(ν n)
            _ ≤ ∫ y₂ in A₁ᶜ, (R₀ ^ 2 + tailSecondMoment (κ n y₂) R₀) ∂(ν n) :=
                setIntegral_mono_ae_restrict (hvar_int n).integrableOn
                  ((integrable_const _).add htail_R₀).integrableOn (ae_restrict_of_ae hae_ub)
            _ = (∫ _ in A₁ᶜ, R₀ ^ 2 ∂(ν n)) + ∫ y₂ in A₁ᶜ, tailSecondMoment (κ n y₂) R₀ ∂(ν n) :=
                integral_add (integrable_const _).integrableOn htail_R₀.integrableOn
            _ ≤ R₀ ^ 2 * (ν n).real A₁ᶜ + condTailSecondMoment (κ n) (ν n) R₀ := by
                rw [setIntegral_const, smul_eq_mul, mul_comm, condTailSecondMoment_def]
                exact add_le_add le_rfl (setIntegral_le_integral htail_R₀
                  (ae_of_all _ fun _ ↦ tailSecondMoment_nonneg _ _))
            _ ≤ R₀ ^ 2 * (3 * α) + l R₀ :=
                add_le_add (mul_le_mul_of_nonneg_left hA₁_compl (sq_nonneg R₀))
                  (htail n R₀ hR₀_pos.le)
            _ ≤ 4 * ε₁ / 9 := by
                have hα_R : α ≤ ε₁ / (9 * R₀ ^ 2) :=
                  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
                rw [le_div_iff₀ (by positivity)] at hα_R; linarith
        have hsplit := integral_add_compl hA₁_m (hvar_int n)
        rw [← condVariance_def (κ := κ n) (ν := ν n)] at hsplit
        linarith only [hsplit, h_on_A₁, h_on_A₁c, (abs_lt.mp hvar_close').1, hε₁_pos]
      · have hv₁_gt : s2 + ε₁ < Var[id; κ n y₁] := by
          rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hy₁_gt; linarith
        have h_on_A₁ : (1 - 3 * α) * (s2 + 2 * ε₁ / 3) ≤
            ∫ y₂ in A₁, Var[id; κ n y₂] ∂(ν n) := by
          calc (1 - 3 * α) * (s2 + 2 * ε₁ / 3)
            _ ≤ (ν n).real A₁ * (s2 + 2 * ε₁ / 3) :=
                mul_le_mul_of_nonneg_right hA₁_ge (by positivity)
            _ = ∫ _ in A₁, (s2 + 2 * ε₁ / 3) ∂(ν n) := by rw [setIntegral_const, smul_eq_mul]
            _ ≤ ∫ y₂ in A₁, Var[id; κ n y₂] ∂(ν n) :=
                setIntegral_mono_on (integrable_const _).integrableOn
                  (hvar_int n).integrableOn hA₁_m fun y₂ hy₂ ↦ by
                    have hc := (abs_le.mp (hA₁_close y₂ hy₂)).2; linarith
        have hsplit := integral_add_compl hA₁_m (hvar_int n)
        rw [← condVariance_def (κ := κ n) (ν := ν n)] at hsplit
        have h_nonneg_c : 0 ≤ ∫ y₂ in A₁ᶜ, Var[id; κ n y₂] ∂(ν n) :=
          setIntegral_nonneg hA₁_m.compl fun _ _ ↦ variance_nonneg _ _
        have hα_σ : α ≤ ε₁ / (27 * (s2 + ε₁)) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        rw [le_div_iff₀ (by positivity)] at hα_σ
        have hprod_lb : s2 + 2 * ε₁ / 3 - 3 * (α * (s2 + ε₁)) ≤
            (1 - 3 * α) * (s2 + 2 * ε₁ / 3) := by nlinarith
        linarith only [hsplit, h_on_A₁, h_nonneg_c, hprod_lb, (abs_lt.mp hvar_close').2,
          hα_σ, hε₁_pos]
    · exact Or.inl hy₁G
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have htot := (measureReal_mono (μ := ν n) hsub_bad).trans (measureReal_union_le G_nᶜ BadSlice)
  have hα_η : α ≤ η / 4 := min_le_left _ _
  linarith only [htot, hG_n_compl, hBadSlice_lt, hα_η, hη]

/-- **Kernel-level Proposition 3.2 (`\label{prop:conditional-fisher}`)**: if a sequence of Markov
kernels `κ n` is a.e. `κ₀ n y ∗ 𝒩(0, a)` (`a > 0`) with uniformly decaying expected tail second
moments, convergent conditional variance `s2`, finite convergent conditional differential entropy,
and vanishing scaled-convolution entropy jump at `lam ∈ (0, 1)`, then
`condLocationFisherInfo (κ n) (ν n) → s2⁻¹`. -/
theorem condLocationFisherInfo_tendsto_inv_variance_of_gaussianSmoothed
    {𝓨 : ℕ → Type*} [∀ n, MeasurableSpace (𝓨 n)]
    (κ₀ : ∀ n, Kernel (𝓨 n) ℝ) [∀ n, IsMarkovKernel (κ₀ n)]
    (κ : ∀ n, Kernel (𝓨 n) ℝ) [∀ n, IsMarkovKernel (κ n)]
    (ν : ∀ n, Measure (𝓨 n)) [∀ n, IsProbabilityMeasure (ν n)]
    {a : ℝ} (ha : 0 < a)
    (hκ_ae : ∀ n, κ n =ᵐ[ν n] fun y ↦ κ₀ n y ∗ gaussianReal 0 a.toNNReal)
    (h2₀ : ∀ n, ∀ᵐ y ∂(ν n), MemLp id 2 (κ₀ n y))
    (hvar_int : ∀ n, Integrable (fun y ↦ Var[id; κ n y]) (ν n))
    {l : ℝ → ℝ} (hl_lim : Tendsto l atTop (𝓝 0))
    (htail : ∀ n R, 0 ≤ R → condTailSecondMoment (κ n) (ν n) R ≤ l R)
    {s2 : ℝ} (hvar_lim : Tendsto (fun n ↦ condVariance (κ n) (ν n)) atTop (𝓝 s2))
    {H_lim : EReal} (hH_bot : ⊥ < H_lim)
    (hH_lim : Tendsto (fun n ↦ condDiffEntropy (κ n) (ν n)) atTop (𝓝 H_lim))
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hjump_lim : Tendsto (fun n ↦
      (erealExpect (fun yy : 𝓨 n × 𝓨 n ↦
        diffEntropy (scaledConv (κ n yy.1) (κ n yy.2) lam)) ((ν n).prod (ν n))).toReal -
      (condDiffEntropy (κ n) (ν n)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ condLocationFisherInfo (κ n) (ν n)) atTop (𝓝 (s2 ⁻¹)) := by
  have ha_ne : a.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ha).ne'
  have hvar_ge_a (n : ℕ) : a ≤ condVariance (κ n) (ν n) := by
    have hae : ∀ᵐ y ∂(ν n), a ≤ Var[id; κ n y] := by
      filter_upwards [hκ_ae n, h2₀ n] with y hκ hy₀
      rw [hκ, variance_id_conv_gaussianReal_eq hy₀ ha]
      linarith [variance_nonneg id (κ₀ n y)]
    have hm := integral_mono_ae (integrable_const a) (hvar_int n) hae
    rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at hm
  have hσ_pos : 0 < s2 := ha.trans_le (ge_of_tendsto' hvar_lim hvar_ge_a)
  have hJ_ae_le (n : ℕ) : ∀ᵐ y ∂(ν n), (locationFisherInfo (κ n y)).toReal ≤ a⁻¹ := by
    filter_upwards [hκ_ae n] with y hκ
    rw [hκ]; exact toReal_locationFisherInfo_conv_gaussianReal_le_inv (κ₀ n y) ha
  have hJ_int (n : ℕ) : Integrable (fun y ↦ (locationFisherInfo (κ n y)).toReal) (ν n) := by
    have hae : (fun y ↦ (locationFisherInfo (κ n y)).toReal) =ᵐ[ν n]
        fun y ↦ gaussianSmoothedFisherInfo (κ₀ n y) a := by
      filter_upwards [hκ_ae n] with y hκ
      rw [hκ, locationFisherInfo_conv_gaussianReal_eq_smoothedFisherInfo ha,
        ENNReal.toReal_ofReal (gaussianSmoothedFisherInfo_nonneg (κ₀ n y) ha)]
    refine ((integrable_const a⁻¹).mono'
      (measurable_gaussianSmoothedFisherInfo (κ₀ n) ha).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)).congr hae.symm
    rw [Real.norm_of_nonneg (gaussianSmoothedFisherInfo_nonneg (κ₀ n y) ha)]
    exact gaussianSmoothedFisherInfo_le_inv (κ₀ n y) ha
  have hcr_prod (n : ℕ) : 1 ≤ condVariance (κ n) (ν n) * condLocationFisherInfo (κ n) (ν n) := by
    refine one_le_condVariance_mul_condLocationFisherInfo (κ n) (hvar_int n) (hJ_int n) ?_
    filter_upwards [hκ_ae n, h2₀ n] with y hκ hy₀
    rw [hκ]
    have hsc := hasLocationScore_gaussianSmoothedScore (κ₀ n y) ha_ne
    exact hsc.one_le_locationFisherInfo_mul_variance
      (memLp_id_two_conv_gaussianReal hy₀ a.toNNReal)
  have hH_ev_bot : ∀ᶠ n in atTop, ⊥ < condDiffEntropy (κ n) (ν n) :=
    hH_lim.eventually (Ioi_mem_nhds hH_bot)
  have hkl_tendsto_zero := tendsto_prob_klDiv_gt_zero κ₀ κ ν ha hκ_ae h2₀ hvar_int
    hl_lim htail hH_ev_bot hlam0 hlam1 hjump_lim
  have hvar_tendsto_zero := tendsto_prob_abs_variance_sub_gt_zero κ₀ κ ν ha hκ_ae h2₀ hvar_int
    hl_lim htail hσ_pos hvar_lim hH_ev_bot hlam0 hlam1 hjump_lim hkl_tendsto_zero
  rw [Metric.tendsto_atTop]
  intro ε' hε'
  let ε : ℝ := min (s2 / 2) (min (ε' / 8) (ε' * s2 ^ 2 / 16))
  have hε_pos : 0 < ε := by positivity
  have hε_e8 : ε ≤ ε' / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_sq : ε ≤ ε' * s2 ^ 2 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have hσε_pos : 0 < s2 - ε := by have : ε ≤ s2 / 2 := min_le_left _ _; linarith
  obtain ⟨ltilde, _, hltilde_lim, hU⟩ := exists_antitone_tail_envelope_and_prob_compl_le κ ν hl_lim
    (fun n R _ ↦ integrable_tailSecondMoment_of_integrable_variance (κ n) (hvar_int n) R)
    htail (by positivity : 0 < a * ε' / 8)
  let M : ℝ := s2 + ε + 1
  have hM_pos : 0 < M := by positivity
  let l_aug : ℝ → ℝ := fun R ↦ max (ltilde R) (3 * M ^ 2 / R ^ 2)
  have hl_aug_lim : Tendsto l_aug atTop (𝓝 0) := by
    have hinv2 : Tendsto (fun R : ℝ ↦ 3 * M ^ 2 / R ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun R : ℝ ↦ R⁻¹ ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
      simpa [div_eq_mul_inv, inv_pow] using h0.const_mul (3 * M ^ 2)
    simpa only [max_self] using hltilde_lim.max hinv2
  obtain ⟨δ, hδ_pos, hmod⟩ := exists_klDiv_fisherInfo_modulus ha hl_aug_lim hε_pos
  let ε_V : ℝ := min (s2 / 2) (ε' * s2 ^ 2 / 4)
  have hε_V_pos : 0 < ε_V := by positivity
  have hev_upper := (Metric.tendsto_nhds.mp hvar_lim ε_V hε_V_pos).and
    ((Metric.tendsto_nhds.mp (hkl_tendsto_zero δ hδ_pos) (a * ε' / 8) (by positivity)).and
      (Metric.tendsto_nhds.mp (hvar_tendsto_zero ε hε_pos) (a * ε' / 8) (by positivity)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_upper
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hvar_close, hkl_n, hvar_n⟩ := hN n hn
  rw [Real.dist_eq] at hvar_close
  have hV_gt_half : s2 / 2 < condVariance (κ n) (ν n) := by
    have : ε_V ≤ s2 / 2 := min_le_left _ _; linarith [(abs_lt.mp hvar_close).1]
  have hV_pos : 0 < condVariance (κ n) (ν n) := by linarith
  have hV_lt_ub : condVariance (κ n) (ν n) < s2 + ε' * s2 ^ 2 / 4 := by
    have : ε_V ≤ ε' * s2 ^ 2 / 4 := min_le_right _ _; linarith [(abs_lt.mp hvar_close).2]
  have hlow_bound : s2 ⁻¹ - ε' < condLocationFisherInfo (κ n) (ν n) := by
    have hJ_ge : (condVariance (κ n) (ν n))⁻¹ ≤ condLocationFisherInfo (κ n) (ν n) := by
      rw [inv_le_iff_one_le_mul₀ hV_pos, mul_comm]; exact hcr_prod n
    have heq : s2 ⁻¹ - (condVariance (κ n) (ν n))⁻¹ =
        (condVariance (κ n) (ν n) - s2) / (s2 * condVariance (κ n) (ν n)) := by
      rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hσ_pos.ne' hV_pos.ne']; ring
    have hdiff_le : s2 ⁻¹ - (condVariance (κ n) (ν n))⁻¹ < ε' := by
      rw [heq, div_lt_iff₀ (mul_pos hσ_pos hV_pos)]
      nlinarith [sq_pos_of_pos hσ_pos]
    linarith only [hJ_ge, hdiff_le]
  obtain ⟨U_n, hU_m, hU_sub, hU_compl⟩ := hU n
  obtain ⟨klM, hm_kl, hae_kl_mk, hkl_compl_eq⟩ :=
    exists_measurable_klTerm_and_prob_gt (κ₀ n) (κ n) (ν n) ha (hκ_ae n) (h2₀ n)
  let R_n : Set (𝓨 n) := {y : 𝓨 n | klM y ≤ δ}
  let W_n : Set (𝓨 n) := {y : 𝓨 n | |Var[id; κ n y] - s2| ≤ ε}
  have hR_m : MeasurableSet R_n := measurableSet_le hm_kl measurable_const
  have hW_m : MeasurableSet W_n :=
    measurableSet_le
      (continuous_abs.measurable.comp ((measurable_condVariance (κ n)).sub measurable_const))
      measurable_const
  let T_n : Set (𝓨 n) := U_n ∩ R_n ∩ W_n
  have hT_m : MeasurableSet T_n := (hU_m.inter hR_m).inter hW_m
  have hR_compl : (ν n).real R_nᶜ < a * ε' / 8 := by
    rw [hkl_compl_eq δ]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hkl_n; exact hkl_n
  have hW_compl : (ν n).real W_nᶜ < a * ε' / 8 := by
    rw [show W_nᶜ = {y : 𝓨 n | ε < |Var[id; κ n y] - s2|} by ext y; simp [W_n, not_le]]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hvar_n; exact hvar_n
  have hT_compl : (ν n).real T_nᶜ ≤ 3 * (a * ε' / 8) := by
    have hsub : T_nᶜ ⊆ U_nᶜ ∪ (R_nᶜ ∪ W_nᶜ) := fun y hy ↦ by
      simp only [T_n, mem_compl_iff, mem_inter_iff, not_and] at hy
      by_cases hyU : y ∈ U_n
      · exact if hyR : y ∈ R_n then Or.inr (Or.inr (hy ⟨hyU, hyR⟩)) else Or.inr (Or.inl hyR)
      · exact Or.inl hyU
    calc (ν n).real T_nᶜ
      _ ≤ (ν n).real U_nᶜ + ((ν n).real R_nᶜ + (ν n).real W_nᶜ) :=
          (measureReal_mono (μ := ν n) hsub).trans ((measureReal_union_le U_nᶜ (R_nᶜ ∪ W_nᶜ)).trans
            (add_le_add le_rfl (measureReal_union_le R_nᶜ W_nᶜ)))
      _ ≤ a * ε' / 8 + (a * ε' / 8 + a * ε' / 8) :=
          add_le_add hU_compl (add_le_add hR_compl.le hW_compl.le)
      _ = 3 * (a * ε' / 8) := by ring
  have hae_on_T : ∀ᵐ y ∂(ν n), y ∈ T_n →
      (locationFisherInfo (κ n y)).toReal ≤ ε + (s2 - ε)⁻¹ := by
    filter_upwards [hκ_ae n, h2₀ n, hae_kl_mk] with y hκ hy₀ hmk hyT
    let p := centeredSmoothedWeightedL1 hy₀ ha
    have hp_mem : p ∈ closedSmoothedTailClass a l_aug :=
      centeredSmoothedWeightedL1_mem_closedSmoothedTailClass hy₀ ha fun R hR ↦
        (hκ ▸ hU_sub hyT.1.1 R hR).trans (le_max_left _ _)
    set v_y := Var[id; κ n y]
    have ha_vy : a ≤ v_y := by
      dsimp only [v_y]; rw [hκ, variance_id_conv_gaussianReal_eq hy₀ ha]
      linarith [variance_nonneg id (κ₀ n y)]
    have hvy_pos : 0 < v_y := ha.trans_le ha_vy
    have hvy_bounds := abs_le.mp (show |Var[id; κ n y] - s2| ≤ ε from hyT.2)
    have hv_le_M : v_y ≤ M := by dsimp only [M]; linarith
    let q := gaussianPDFWeightedL1 0 hvy_pos
    have hq_mem : q ∈ closedSmoothedTailClass a l_aug :=
      subset_closedSmoothedTailClass a l_aug
        (gaussianReal_mem_smoothedTailClass ha ha_vy hv_le_M fun _ _ ↦ le_max_right _ _)
    have hm_eq : ∫ x, x ∂(κ n y) = ∫ x, x ∂(κ₀ n y) := by
      rw [hκ]; exact integral_id_conv_gaussianReal_eq hy₀ a.toNNReal
    have hkl_eq : klDiv (measureOfL1 (weightedL1ToL1 p)) (measureOfL1 (weightedL1ToL1 q)) =
        klDiv (κ n y) (gaussianReal (∫ x, x ∂(κ n y)) v_y.toNNReal) := by
      rw [measureOfL1_centeredSmoothedWeightedL1 hy₀ ha,
        measureOfL1_gaussianPDFWeightedL1 0 hvy_pos, ← hκ, hm_eq, ← sub_self (∫ x, x ∂(κ₀ n y))]
      exact klDiv_gaussianReal_map_sub_const (κ n y) (∫ x, x ∂(κ₀ n y))
        (∫ x, x ∂(κ₀ n y)) v_y.toNNReal
    have hkl_ne_top : klDiv (κ n y) (gaussianReal (∫ x, x ∂(κ n y)) v_y.toNNReal) ≠ ∞ := by
      have hb := klDiv_conv_gaussianReal_add_le hy₀ ha
      have hv_eq : Var[id; κ₀ n y] + a = v_y := by
        dsimp only [v_y]; rw [hκ, variance_id_conv_gaussianReal_eq hy₀ ha]
      rw [← hκ, ← hm_eq, hv_eq] at hb
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
    have hkl_le : klDiv (measureOfL1 (weightedL1ToL1 p)) (measureOfL1 (weightedL1ToL1 q)) ≤
        ENNReal.ofReal δ := by
      rw [hkl_eq, ← ENNReal.ofReal_toReal hkl_ne_top]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [v_y]; rw [hmk]; exact hyT.1.2)
    have hdist := hmod p hp_mem q hq_mem hkl_le
    rw [l1FisherInfoReal_centeredSmoothedWeightedL1 hy₀ ha,
      l1FisherInfoReal_gaussianPDFWeightedL1 0 hvy_pos, ← hκ] at hdist
    have hinv_le : v_y⁻¹ ≤ (s2 - ε)⁻¹ :=
      (inv_le_inv₀ hvy_pos hσε_pos).mpr (by linarith)
    linarith [(abs_le.mp hdist).2]
  have hint_T : ∫ y in T_n, (locationFisherInfo (κ n y)).toReal ∂(ν n) ≤ ε + (s2 - ε)⁻¹ := by
    calc ∫ y in T_n, (locationFisherInfo (κ n y)).toReal ∂(ν n)
      _ ≤ ∫ _ in T_n, (ε + (s2 - ε)⁻¹) ∂(ν n) :=
          setIntegral_mono_ae_restrict (hJ_int n).integrableOn
            (integrable_const _).integrableOn ((ae_restrict_iff' hT_m).mpr hae_on_T)
      _ = (ν n).real T_n * (ε + (s2 - ε)⁻¹) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (ε + (s2 - ε)⁻¹) := by
          have hprob1 : (ν n).real T_n ≤ 1 := by
            simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
          have hnn_rhs : 0 ≤ ε + (s2 - ε)⁻¹ := by positivity
          exact mul_le_mul_of_nonneg_right hprob1 hnn_rhs
      _ = ε + (s2 - ε)⁻¹ := one_mul _
  have hint_Tc : ∫ y in T_nᶜ, (locationFisherInfo (κ n y)).toReal ∂(ν n) ≤ 3 * ε' / 8 := by
    calc ∫ y in T_nᶜ, (locationFisherInfo (κ n y)).toReal ∂(ν n)
      _ ≤ ∫ _ in T_nᶜ, a⁻¹ ∂(ν n) :=
          setIntegral_mono_ae_restrict (hJ_int n).integrableOn
            (integrable_const _).integrableOn (ae_restrict_of_ae (hJ_ae_le n))
      _ = (ν n).real T_nᶜ * a⁻¹ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ (3 * (a * ε' / 8)) * a⁻¹ := mul_le_mul_of_nonneg_right hT_compl (by positivity)
      _ = 3 * ε' / 8 := by field_simp [ha.ne']
  have hinv_diff : (s2 - ε)⁻¹ - s2 ⁻¹ ≤ ε' / 8 := by
    have heq : (s2 - ε)⁻¹ - s2 ⁻¹ = ε / (s2 * (s2 - ε)) := by
      rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hσε_pos.ne' hσ_pos.ne']; ring
    have hε_half : ε ≤ s2 / 2 := min_le_left _ _
    rw [heq, div_le_iff₀ (mul_pos hσ_pos hσε_pos)]
    nlinarith [sq_pos_of_pos hσ_pos, hε_sq, hε_half]
  have hsplit := integral_add_compl hT_m (hJ_int n)
  rw [Real.dist_eq, abs_lt, condLocationFisherInfo_def]
  rw [condLocationFisherInfo_def] at hlow_bound
  refine ⟨?_, ?_⟩
  · have hnn1 : 0 ≤ ∫ y in T_n, (locationFisherInfo (κ n y)).toReal ∂(ν n) :=
      setIntegral_nonneg hT_m fun _ _ ↦ ENNReal.toReal_nonneg
    have hnn2 : 0 ≤ ∫ y in T_nᶜ, (locationFisherInfo (κ n y)).toReal ∂(ν n) :=
      setIntegral_nonneg hT_m.compl fun _ _ ↦ ENNReal.toReal_nonneg
    linarith only [hlow_bound, hsplit, hnn1, hnn2]
  · linarith only [hsplit, hint_T, hint_Tc, hinv_diff, hε_e8, hε']

/-- **Random-variable Proposition 3.2 (`\label{prop:conditional-fisher}`, Eqs. (3.1)–(3.5))**:
for `X_n = X_{0,n} + G_{a,n}` with `G_{a,n} ~ 𝒩(0, a)` independent of `(X_{0,n}, Y_n)`, uniform
expected conditional tail bound `𝔼[L_{X_n | Y_n}(R)] ≤ l(R) → 0`, independent copies `(X'_n, Y'_n)`,
convergent `𝔼[h(X_n | Y_n)]` and `𝔼[Var(X_n | Y_n)] → s2`, and increment identity
`|𝔼[h(X_{n+1} | Y_{n+1})] - 𝔼[h(X_n | Y_n)]| = 𝔼[h(X_n *_{λ} X'_n | Y_n, Y'_n) - h(X_n | Y_n)]`,
the expected conditional Fisher information satisfies `𝔼[J(X_n | Y_n)] → s2⁻¹`. -/
theorem condLocationFisherInfoRV_tendsto_inv_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓨 : ℕ → Type*} [∀ n, MeasurableSpace (𝓨 n)]
    (X₀ X : ℕ → Ω → ℝ) (Y : ∀ n, Ω → 𝓨 n) (G : ℕ → Ω → ℝ)
    (hX₀ : ∀ n, Measurable (X₀ n)) (hY : ∀ n, Measurable (Y n)) (hG : ∀ n, Measurable (G n))
    {a : ℝ} (ha : 0 < a)
    (hX_eq : ∀ n, X n = fun ω ↦ X₀ n ω + G n ω)
    (hG_indep : ∀ n, IndepFun (G n) (fun ω ↦ (X₀ n ω, Y n ω)) P)
    (hG_law : ∀ n, P.map (G n) = gaussianReal 0 a.toNNReal)
    (h2₀ : ∀ n, ∀ᵐ y ∂(P.map (Y n)), MemLp id 2 (condDistrib (X₀ n) (Y n) P y))
    (hvar_int : ∀ n, Integrable (fun y ↦ Var[id; condDistrib (X n) (Y n) P y]) (P.map (Y n)))
    {l : ℝ → ℝ} (hl_lim : Tendsto l atTop (𝓝 0))
    (htail : ∀ n R, 0 ≤ R → condTailSecondMomentRV (X n) (Y n) P R ≤ l R)
    (X' : ℕ → Ω → ℝ) (Y' : ∀ n, Ω → 𝓨 n)
    (hX' : ∀ n, Measurable (X' n)) (hY' : ∀ n, Measurable (Y' n))
    (hindep_copy : ∀ n, IndepFun (fun ω ↦ (X n ω, Y n ω)) (fun ω ↦ (X' n ω, Y' n ω)) P)
    (hcopy_law : ∀ n, P.map (fun ω ↦ (X' n ω, Y' n ω)) = P.map (fun ω ↦ (X n ω, Y n ω)))
    {H_lim : EReal} (hH_bot : ⊥ < H_lim)
    (hH_lim : Tendsto (fun n ↦ condDiffEntropyRV (X n) (Y n) P) atTop (𝓝 H_lim))
    {s2 : ℝ} (hvar_lim : Tendsto (fun n ↦ condVarianceRV (X n) (Y n) P) atTop (𝓝 s2))
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hjump_eq : ∀ n,
      |(condDiffEntropyRV (X (n + 1)) (Y (n + 1)) P).toReal -
        (condDiffEntropyRV (X n) (Y n) P).toReal| =
      (condDiffEntropyRV
        (fun ω ↦ lam * X n ω + Real.sqrt (1 - lam ^ 2) * X' n ω)
        (fun ω ↦ (Y n ω, Y' n ω)) P).toReal -
      (condDiffEntropyRV (X n) (Y n) P).toReal) :
    Tendsto (fun n ↦ condLocationFisherInfoRV (X n) (Y n) P) atTop (𝓝 (s2 ⁻¹)) := by
  have hX (n : ℕ) : Measurable (X n) := by rw [hX_eq n]; exact (hX₀ n).add (hG n)
  have hκ_ae (n : ℕ) : condDistrib (X n) (Y n) P =ᵐ[P.map (Y n)]
      fun y ↦ condDistrib (X₀ n) (Y n) P y ∗ gaussianReal 0 a.toNNReal := by
    rw [hX_eq n]
    exact condDistrib_add_gaussianReal_ae (hX₀ n) (hY n) (hG n) (hG_indep n) (hG_law n)
  have h2_κ (n : ℕ) : ∀ᵐ y ∂(P.map (Y n)), MemLp id 2 (condDistrib (X n) (Y n) P y) := by
    filter_upwards [hκ_ae n, h2₀ n] with y hκ hy₀
    rw [hκ]; exact memLp_id_two_conv_gaussianReal hy₀ a.toNNReal
  have hvar_ge_a (n : ℕ) : a ≤ condVarianceRV (X n) (Y n) P := by
    have hae : ∀ᵐ y ∂(P.map (Y n)), a ≤ Var[id; condDistrib (X n) (Y n) P y] := by
      filter_upwards [hκ_ae n, h2₀ n] with y hκ hy₀
      rw [hκ, variance_id_conv_gaussianReal_eq hy₀ ha]
      linarith [variance_nonneg id (condDistrib (X₀ n) (Y n) P y)]
    have hm := integral_mono_ae (integrable_const a) (hvar_int n) hae
    rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at hm
  have hσ_pos : 0 < s2 := ha.trans_le (ge_of_tendsto' hvar_lim hvar_ge_a)
  have hH_top : H_lim ≠ ⊤ := by
    have hub : ∀ n, condDiffEntropyRV (X n) (Y n) P ≤
        ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * condVarianceRV (X n) (Y n) P) : ℝ) : EReal) :=
      fun n ↦ condDiffEntropy_le_log_condVariance (condDistrib (X n) (Y n) P) (h2_κ n)
        (hvar_int n) (ha.trans_le (hvar_ge_a n))
    have hrhs_lim : Tendsto (fun n ↦
        ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
          condVarianceRV (X n) (Y n) P) : ℝ) : EReal)) atTop
        (𝓝 ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * s2) : ℝ) : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp
        (((Real.continuousAt_log (mul_pos (by positivity) hσ_pos).ne').tendsto.comp
          (hvar_lim.const_mul _)).const_mul 2⁻¹)
    have hle := le_of_tendsto_of_tendsto hH_lim hrhs_lim (Eventually.of_forall hub)
    exact ne_of_lt (hle.trans_lt (EReal.coe_lt_top _))
  have hH_toReal : Tendsto (fun n ↦ (condDiffEntropyRV (X n) (Y n) P).toReal) atTop
      (𝓝 H_lim.toReal) :=
    (EReal.tendsto_toReal hH_top hH_bot.ne').comp hH_lim
  have hinc_lim : Tendsto (fun n ↦
      |(condDiffEntropyRV (X (n + 1)) (Y (n + 1)) P).toReal -
        (condDiffEntropyRV (X n) (Y n) P).toReal|) atTop (𝓝 0) := by
    have hsub := (hH_toReal.comp (tendsto_add_atTop_nat 1)).sub hH_toReal
    rw [sub_self] at hsub
    simpa only [Function.comp_apply, add_comm 1, abs_zero] using hsub.abs
  have hjump_lim : Tendsto (fun n ↦
      (erealExpect (fun yy : 𝓨 n × 𝓨 n ↦
        diffEntropy (scaledConv (condDistrib (X n) (Y n) P yy.1)
          (condDistrib (X n) (Y n) P yy.2) lam)) ((P.map (Y n)).prod (P.map (Y n)))).toReal -
      (condDiffEntropy (condDistrib (X n) (Y n) P) (P.map (Y n))).toReal) atTop (𝓝 0) := by
    refine hinc_lim.congr fun n ↦ ?_
    rw [hjump_eq n, condDiffEntropyRV_scaledConv_indepCopy (hX n) (hY n) (hX' n) (hY' n)
      (hindep_copy n) (hcopy_law n) lam, condDiffEntropyRV_def]
  exact condLocationFisherInfo_tendsto_inv_variance_of_gaussianSmoothed
    (fun n ↦ condDistrib (X₀ n) (Y n) P) (fun n ↦ condDistrib (X n) (Y n) P)
    (fun n ↦ P.map (Y n)) ha hκ_ae h2₀ hvar_int hl_lim htail hvar_lim hH_bot hH_lim
    hlam0 hlam1 hjump_lim

end ConditionalFisherConvergence

end Papers.arxiv_2608_30579
