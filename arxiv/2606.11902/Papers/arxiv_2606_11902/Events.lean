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

public import Papers.arxiv_2606_11902.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Exact and $(\delta, \varepsilon)$-Common Knowledge of Events and Agreement Theorems

This module formalizes the results of Sections 2 and 3 of Pawlowitsch, Schrott, and Toneian
(`arXiv:2606.11902v1`) on exact and $(\delta, \varepsilon)$-common knowledge of events,
quantitative Aumann agreement theorems for events and bounded random variables, and conversions
between $(\delta, \varepsilon)$-common knowledge and weak common $p$-belief, in Lean with
standard axioms.

## Main declarations

- **Minimal $\delta$ characterization**: `lemma_smallest_delta` and `lemma_smallest_delta_pos`,
  showing that $G^* := \{\mu[\mathbf{1}_A \mid G] \ge 1/2\}$ minimizes
  $\mu_{\mathrm{real}}(A \triangle G')$ over $G' \in G$ and achieves the least $\delta \ge 0$
  with `NearMem μ G δ A`.
- **Falling sequence & hierarchical equivalences**: `lemma_falling_sequence`,
  `MeasurableHierNearCommonKnowledgeOn`, `MeasurableAltHierNearCommonKnowledgeOn`,
  `prop_equivalences_of_near_common_knowledge` (plus direct `_iff` characterizations and the
  $\delta = 0$ equivalence `prop_equivalences_of_near_common_knowledge_zero` on unmeasurable
  sequences), and `prop_ck_in_two_ways` for exact common knowledge.
- **Quantitative Aumann agreement theorems**: `lemma_ungl_fuer_aumann`,
  `theo_aumann_for_delta_eps_ck`, `theo_aumann_for_delta_eps_ck_schwach`,
  `cor_aumann_common_knowledge_intervals`, and classical `theo_aumann`.
- **Weak common $p$-belief conversions**: `prop_delta_to_p` and `prop_p_to_delta`.

## Source correspondence

Source file: `arxiv_version.tex` (`arXiv:2606.11902v1`):

- Section 2.1:
  - `\label{lemma:ck_in_two_ways}` (Proposition 2.8): `prop_ck_in_two_ways`,
    `commonKnowledgeOn_iff_hier`, `commonKnowledgeOn_iff_altHier`,
    `hierCommonKnowledgeOn_iff_altHier`.
  - `\label{theo:Aumann}` (Theorem 2.9): `theo_aumann`.
- Section 3.1:
  - `\label{lemma:smallest_delta}`: `lemma_smallest_delta`, `lemma_smallest_delta_pos`.
  - `\label{lemma:falling_sequence}`: `lemma_falling_sequence`.
  - `\label{prop:equivalences_of_near_common_knowledge}`:
    `prop_equivalences_of_near_common_knowledge`,
    `nearCommonKnowledgeOn_iff_measurableHier`,
    `nearCommonKnowledgeOn_iff_measurableAltHier`,
    `measurableHier_iff_measurableAltHier`.
- Section 3.2:
  - `\label{theo:aumann_for_delta_eps_ck_schwach}`: `theo_aumann_for_delta_eps_ck_schwach`.
  - Corollary 3.13: `cor_aumann_common_knowledge_intervals` (proving both the tight bound
    $b_1 - a_1 + b_2 - a_2$ and the source's weaker bound $b_1 - a_1 + b_2 + a_2$, which holds
    since $a_2 \ge 0$).
  - `\label{theo:aumann_for_delta_eps_ck}`: `theo_aumann_for_delta_eps_ck`.
  - `\label{lemma:ungl_fuer_aumann}`: `lemma_ungl_fuer_aumann`.
- Section 3.3:
  - `\label{lemma:delta_to_p}`: `prop_delta_to_p`.
  - `\label{lemma:p_to_delta}`: `prop_p_to_delta`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology symmDiff

namespace Papers.arxiv_2606_11902

/-! ### Section 3.1: Smallest $\delta$, Falling Sequences, and Hierarchical Equivalences -/

section SmallestDelta

private theorem setIntegral_condExp_indicator_eq {Ω : Type*} {G : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hG : G ≤ m₀)
    {A S : Set Ω} (hA : MeasurableSet A) (hSG : MeasurableSet[G] S) :
    ∫ ω in S, (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]) ω ∂μ = μ.real (S ∩ A) := by
  have hS : MeasurableSet S := hG S hSG
  have hf_int : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  rw [setIntegral_condExp hG hf_int hSG, ← integral_indicator hS, Set.indicator_indicator,
    inter_comm S A, integral_indicator (hA.inter hS), setIntegral_const, smul_eq_mul, mul_one,
    inter_comm A S]

private theorem measureReal_symmDiff_half_le {Ω : Type*} {G : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hG : G ≤ m₀)
    {A : Set Ω} (hA : MeasurableSet A) {G' : Set Ω} (hG' : MeasurableSet[G] G') :
    μ.real (A ∆ {ω | (1 / 2 : ℝ) ≤ (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]) ω}) ≤
      μ.real (A ∆ G') := by
  let Y : Ω → ℝ := μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]
  let Gstar : Set Ω := {ω | (1 / 2 : ℝ) ≤ Y ω}
  have hGstar : MeasurableSet[G] Gstar :=
    measurableSet_le measurable_const stronglyMeasurable_condExp.measurable
  have hGstar_m₀ : MeasurableSet Gstar := hG Gstar hGstar
  have hG'_m₀ : MeasurableSet G' := hG G' hG'
  let H : Set Ω := G' \ Gstar
  let K : Set Ω := Gstar \ G'
  have hHG : MeasurableSet[G] H := hG'.diff hGstar
  have hKG : MeasurableSet[G] K := hGstar.diff hG'
  have hH : MeasurableSet H := hG H hHG
  have hK : MeasurableSet K := hG K hKG
  have hY_int : Integrable Y μ := integrable_condExp
  have hH_le : μ.real (H ∩ A) ≤ μ.real (H \ A) := by
    have hint_le : ∫ ω in H, Y ω ∂μ ≤ ∫ _ω in H, (1 / 2 : ℝ) ∂μ := by
      refine setIntegral_mono_on hY_int.integrableOn integrableOn_const hH fun ω hω ↦ ?_
      have hnot : ¬ ((1 / 2 : ℝ) ≤ Y ω) := hω.2
      linarith
    rw [setIntegral_condExp_indicator_eq hG hA hHG, setIntegral_const, smul_eq_mul] at hint_le
    have hH_split : μ.real H = μ.real (H ∩ A) + μ.real (H \ A) :=
      (measureReal_inter_add_sdiff (s := H) hA).symm
    linarith
  have hK_le : μ.real (K \ A) ≤ μ.real (K ∩ A) := by
    have hint_le : ∫ _ω in K, (1 / 2 : ℝ) ∂μ ≤ ∫ ω in K, Y ω ∂μ := by
      refine setIntegral_mono_on integrableOn_const hY_int.integrableOn hK fun ω hω ↦ hω.1
    rw [setIntegral_condExp_indicator_eq hG hA hKG, setIntegral_const, smul_eq_mul] at hint_le
    have hK_split : μ.real K = μ.real (K ∩ A) + μ.real (K \ A) :=
      (measureReal_inter_add_sdiff (s := K) hA).symm
    linarith
  let D : Set Ω := Gstar ∆ G'
  have hD : MeasurableSet D := hGstar_m₀.symmDiff hG'_m₀
  have h_rest_eq : (A ∆ Gstar) \ D = (A ∆ G') \ D := by
    ext ω
    simp only [Set.mem_sdiff, Set.mem_symmDiff, D]
    tauto
  have h_inter_star : (A ∆ Gstar) ∩ D = (K \ A) ∪ (H ∩ A) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff, D, K, H]
    tauto
  have h_inter_G' : (A ∆ G') ∩ D = (K ∩ A) ∪ (H \ A) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff, D, K, H]
    tauto
  have h_disj_KH1 : Disjoint (K \ A) (H ∩ A) :=
    Set.disjoint_left.2 fun ω h1 h2 ↦ h1.1.2 h2.1.1
  have h_disj_KH2 : Disjoint (K ∩ A) (H \ A) :=
    Set.disjoint_left.2 fun ω h1 h2 ↦ h1.1.2 h2.1.1
  have h_split_star : μ.real (A ∆ Gstar) =
      μ.real ((A ∆ Gstar) \ D) + μ.real (K \ A) + μ.real (H ∩ A) := by
    rw [← measureReal_inter_add_sdiff (s := A ∆ Gstar) hD, add_comm, h_inter_star,
      measureReal_union h_disj_KH1 (hH.inter hA), add_assoc]
  have h_split_G' : μ.real (A ∆ G') =
      μ.real ((A ∆ G') \ D) + μ.real (K ∩ A) + μ.real (H \ A) := by
    rw [← measureReal_inter_add_sdiff (s := A ∆ G') hD, add_comm, h_inter_G',
      measureReal_union h_disj_KH2 (hH.diff hA), add_assoc]
  rw [h_split_star, h_split_G', h_rest_eq]
  linarith

/-- For a finite measure $\mu$, sub-$\sigma$-algebra $G \le m_0$, and measurable set $A$, the
superlevel event $G^* := \{\mu[\mathbf{1}_A \mid G] \ge 1/2\}$ is $G$-measurable, minimizes
$\mu_{\mathrm{real}}(A \triangle G')$ among all $G$-measurable sets $G'$, and attains the least
$\delta \ge 0$ with `NearMem μ G δ A`. -/
theorem lemma_smallest_delta {Ω : Type*} {G : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hG : G ≤ m₀) {A : Set Ω}
    (hA : MeasurableSet A) :
    let Gstar : Set Ω := {ω | (1 / 2 : ℝ) ≤ (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]) ω}
    MeasurableSet[G] Gstar ∧
      μ.real (A ∆ Gstar) =
        (⨅ G' : {s : Set Ω // MeasurableSet[G] s}, μ.real (A ∆ G'.1)) ∧
      IsLeast {δ : ℝ | 0 ≤ δ ∧ NearMem μ G δ A} (μ.real (A ∆ Gstar) / μ.real A) := by
  intro Gstar
  have hGstar : MeasurableSet[G] Gstar :=
    measurableSet_le measurable_const stronglyMeasurable_condExp.measurable
  have hmin : ∀ G', MeasurableSet[G] G' → μ.real (A ∆ Gstar) ≤ μ.real (A ∆ G') :=
    fun G' hG' ↦ measureReal_symmDiff_half_le hG hA hG'
  have hbdd :
      BddBelow (Set.range fun G' : {s : Set Ω // MeasurableSet[G] s} ↦ μ.real (A ∆ G'.1)) :=
    ⟨0, by rintro _ ⟨G', rfl⟩; exact ENNReal.toReal_nonneg⟩
  have hiInf :
      μ.real (A ∆ Gstar) = ⨅ G' : {s : Set Ω // MeasurableSet[G] s}, μ.real (A ∆ G'.1) :=
    le_antisymm (le_ciInf fun G' ↦ hmin G'.1 G'.2) (ciInf_le hbdd ⟨Gstar, hGstar⟩)
  refine ⟨hGstar, hiInf, ⟨div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, Gstar, hGstar,
    ?_⟩, ?_⟩
  · by_cases hA0 : μ.real A = 0
    · have hle0 : μ.real (A ∆ Gstar) ≤ μ.real (A ∆ ∅) := hmin ∅ (@MeasurableSet.empty Ω G)
      rw [← Set.bot_eq_empty, symmDiff_bot, hA0] at hle0
      have h0 : μ.real (A ∆ Gstar) = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
      rw [h0, hA0, zero_mul]
    · rw [mul_div_cancel₀ _ hA0]
  · rintro δ ⟨hδ0, G', hG', hle⟩
    by_cases hA0 : μ.real A = 0
    · have hle0 : μ.real (A ∆ Gstar) ≤ μ.real (A ∆ ∅) := hmin ∅ (@MeasurableSet.empty Ω G)
      rw [← Set.bot_eq_empty, symmDiff_bot, hA0] at hle0
      have h0 : μ.real (A ∆ Gstar) = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
      rw [h0, zero_div]
      exact hδ0
    · have hApos : 0 < μ.real A := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hA0)
      have hle' : μ.real (A ∆ Gstar) ≤ δ * μ.real A := by
        rw [mul_comm]
        exact (hmin G' hG').trans hle
      exact (div_le_iff₀ hApos).2 hle'

/-- When $\mu_{\mathrm{real}}(A) > 0$,
$\mu_{\mathrm{real}}(A \triangle G^*) / \mu_{\mathrm{real}}(A)$ is the least element of
$\{\delta \in \mathbb{R} \mid \mathrm{NearMem}\,\mu\,G\,\delta\,A\}$
without requiring an explicit nonnegativity side condition. -/
theorem lemma_smallest_delta_pos {Ω : Type*} {G : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hG : G ≤ m₀) {A : Set Ω}
    (hA : MeasurableSet A) (hApos : 0 < μ.real A) :
    let Gstar : Set Ω := {ω | (1 / 2 : ℝ) ≤ (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]) ω}
    IsLeast {δ : ℝ | NearMem μ G δ A} (μ.real (A ∆ Gstar) / μ.real A) := by
  intro Gstar
  obtain ⟨hGstar, _, _, hleast⟩ := lemma_smallest_delta (μ := μ) hG hA
  refine ⟨⟨Gstar, hGstar, by rw [mul_div_cancel₀ _ hApos.ne']⟩, fun δ hδ ↦ ?_⟩
  have hδ0 : 0 ≤ δ := by
    obtain ⟨G', _, hle⟩ := hδ
    have hnonneg : 0 ≤ μ.real (A ∆ G') := ENNReal.toReal_nonneg
    nlinarith
  exact hleast ⟨hδ0, hδ⟩

end SmallestDelta

section FallingAndEquivalences

private theorem tendsto_measureReal_iInter_atTop {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {s : ℕ → Set Ω}
    (hsm : ∀ i, MeasurableSet (s i)) (hanti : ∀ i j, j < i → s i ⊆ s j) :
    Tendsto (fun i ↦ μ.real (s i)) atTop (𝓝 (μ.real (⋂ i, s i))) := by
  have h_anti : Antitone s := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact Subset.rfl
    · exact hanti j i hlt
  have h_tend : Tendsto (fun i ↦ μ (s i)) atTop (𝓝 (μ (⋂ i, s i))) :=
    tendsto_measure_iInter_atTop (fun i ↦ (hsm i).nullMeasurableSet) h_anti
      ⟨0, measure_ne_top μ (s 0)⟩
  exact (ENNReal.continuousAt_toReal (measure_ne_top μ (⋂ i, s i))).tendsto.comp h_tend

private theorem altSeq_of_hierSeq {Ω : Type*} (C D : ℕ → Set Ω)
    (P₁ P₂ : Set Ω → Prop) (hP : ∀ n, P₁ (C n) ∧ P₂ (D n))
    (hsub : ∀ n, C (n + 1) ⊆ C n ∩ D n ∧ D (n + 1) ⊆ C n ∩ D n) :
    let S : ℕ → Set Ω := fun n ↦ if Odd n then C n else D n
    (∀ i j, j < i → S i ⊆ S j) ∧ (⋂ n, C n ∩ D n) = ⋂ n, S n ∧
      (∀ n, Odd n → P₁ (S n)) ∧ (∀ n, Even n → P₂ (S n)) := by
  intro S
  have hsucc : ∀ k, S (k + 1) ⊆ S k := by
    intro k
    dsimp only [S]
    by_cases hk : Odd k
    · have hk1 : ¬ Odd (k + 1) := Nat.not_odd_iff_even.2 hk.add_one
      rw [ite_eq_right hk1, ite_eq_left hk]
      exact (hsub k).2.trans inter_subset_left
    · have hk1 : Odd (k + 1) := (Nat.not_odd_iff_even.1 hk).add_one
      rw [ite_eq_left hk1, ite_eq_right hk]
      exact (hsub k).1.trans inter_subset_right
  have hanti : ∀ i j, j < i → S i ⊆ S j := by
    intro i j hij
    have hle : ∀ d : ℕ, S (j + d) ⊆ S j := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← add_assoc]
        exact (hsucc (j + d)).trans ih
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    exact (hsucc (j + d)).trans (hle d)
  have hBeq : (⋂ n, C n ∩ D n) = ⋂ n, S n := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · intro hω n
      dsimp only [S]
      split_ifs
      · exact (hω n).1
      · exact (hω n).2
    · intro hω n
      by_cases hn : Odd n
      · have h1 : ω ∈ S n := hω n
        have h2 : ω ∈ S (n + 1) := hω (n + 1)
        have hn1 : ¬ Odd (n + 1) := Nat.not_odd_iff_even.2 hn.add_one
        dsimp only [S] at h1 h2
        rw [ite_eq_left hn] at h1
        rw [ite_eq_right hn1] at h2
        exact ⟨h1, ((hsub n).2 h2).2⟩
      · have h1 : ω ∈ S n := hω n
        have h2 : ω ∈ S (n + 1) := hω (n + 1)
        have hn1 : Odd (n + 1) := (Nat.not_odd_iff_even.1 hn).add_one
        dsimp only [S] at h1 h2
        rw [ite_eq_right hn] at h1
        rw [ite_eq_left hn1] at h2
        exact ⟨((hsub n).1 h2).1, h1⟩
  refine ⟨hanti, hBeq, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · dsimp only [S]
    rw [ite_eq_left hn]
    exact (hP n).1
  · dsimp only [S]
    rw [ite_eq_right (Nat.not_odd_iff_even.2 hn)]
    exact (hP n).2

/-- If an event $A$ is $(\delta, \varepsilon)$-known by $G$ on every member of a decreasing
sequence $(B_i)_{i \in \mathbb{N}}$ of measurable events, then $A$ is $(\delta, \varepsilon)$-known
by $G$ on $\bigcap_{i \in \mathbb{N}} B_i$. -/
theorem lemma_falling_sequence {Ω : Type*} {G : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hG : G ≤ m₀) {A : Set Ω}
    (hA : MeasurableSet A) {B : ℕ → Set Ω} (hBm : ∀ i, MeasurableSet (B i))
    (hanti : ∀ i j, j < i → B i ⊆ B j) {δ ε : ℝ} (_hδ : 0 ≤ δ) (_hε : 0 ≤ ε)
    (hK : ∀ i, NearKnowsOn μ G δ ε A (B i)) :
    NearKnowsOn μ G δ ε A (⋂ i, B i) := by
  let Binf : Set Ω := ⋂ i, B i
  have hBinf : MeasurableSet Binf := MeasurableSet.iInter hBm
  have h_tend_B : Tendsto (fun i ↦ μ.real (B i)) atTop (𝓝 (μ.real Binf)) :=
    tendsto_measureReal_iInter_atTop hBm hanti
  rw [nearKnowsOn_iff, nearMem_iff_iInf_le hG δ hBinf, nearSubset_iff]
  refine ⟨?_, ?_⟩
  · let L : ℝ := ⨅ G' : {s : Set Ω // MeasurableSet[G] s}, μ.real (Binf ∆ G'.1)
    have hbdd :
        BddBelow (Set.range fun G' : {s : Set Ω // MeasurableSet[G] s} ↦ μ.real (Binf ∆ G'.1)) :=
      ⟨0, by rintro _ ⟨G', rfl⟩; exact ENNReal.toReal_nonneg⟩
    have h_bound : ∀ i : ℕ, L ≤ μ.real (B i) - μ.real Binf + μ.real (B i) * δ := by
      intro i
      obtain ⟨G', hG', hle⟩ := (hK i).1
      have h1 : L ≤ μ.real (Binf ∆ G') := ciInf_le hbdd ⟨G', hG'⟩
      have h2 : μ.real (Binf ∆ G') ≤ μ.real (Binf ∆ B i) + μ.real (B i ∆ G') :=
        measureReal_symmDiff_le (s := Binf) (t := B i) (u := G')
      have hsub : Binf ⊆ B i := Set.iInter_subset B i
      have hsymm : Binf ∆ B i = B i \ Binf := by
        ext ω
        simp only [Set.mem_symmDiff, Set.mem_sdiff]
        refine ⟨?_, fun h ↦ Or.inr h⟩
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact absurd (hsub h1) h2
        · exact ⟨h1, h2⟩
      have h3 : μ.real (Binf ∆ B i) = μ.real (B i) - μ.real Binf := by
        rw [hsymm, measureReal_sdiff hsub hBinf (measure_ne_top μ (B i))]
      linarith
    have h_tend_rhs :
        Tendsto (fun i ↦ μ.real (B i) - μ.real Binf + μ.real (B i) * δ) atTop
          (𝓝 (μ.real Binf - μ.real Binf + μ.real Binf * δ)) :=
      (h_tend_B.sub tendsto_const_nhds).add (h_tend_B.mul tendsto_const_nhds)
    have h_lim : μ.real Binf - μ.real Binf + μ.real Binf * δ ≥ L :=
      ge_of_tendsto h_tend_rhs (Eventually.of_forall h_bound)
    linarith
  · have h_diff_eq : Binf \ A = ⋂ i, (B i \ A) := by
      ext ω
      simp [Binf, forall_and]
    have h_tend_diff : Tendsto (fun i ↦ μ.real (B i \ A)) atTop (𝓝 (μ.real (Binf \ A))) := by
      rw [h_diff_eq]
      exact tendsto_measureReal_iInter_atTop (fun i ↦ (hBm i).diff hA)
        fun i j hij ↦ Set.sdiff_subset_sdiff_left (hanti i j hij)
    have h_tend_rhs : Tendsto (fun i ↦ μ.real (B i) * ε) atTop (𝓝 (μ.real Binf * ε)) :=
      h_tend_B.mul tendsto_const_nhds
    exact le_of_tendsto_of_tendsto' h_tend_diff h_tend_rhs fun i ↦ (hK i).2

/-- Hierarchical $(\delta, \varepsilon)$-common knowledge of $A$ on $B$ with measurable
witnessing sequences of events $(C_n)_{n \in \mathbb{N}}$ and $(D_n)_{n \in \mathbb{N}}$. -/
def MeasurableHierNearCommonKnowledgeOn {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (A B : Set Ω) : Prop :=
  ∃ C D : ℕ → Set Ω,
    (∀ n, MeasurableSet[m₀] (C n) ∧ MeasurableSet[m₀] (D n)) ∧
    (∀ n, NearKnowsOn μ G₁ δ ε A (C n) ∧ NearKnowsOn μ G₂ δ ε A (D n)) ∧
    (∀ n, C (n + 1) ⊆ C n ∩ D n ∧ D (n + 1) ⊆ C n ∩ D n) ∧
    B = ⋂ n, C n ∩ D n

/-- Alternating hierarchical $(\delta, \varepsilon)$-common knowledge of $A$ on $B$ with a
measurable witnessing sequence of events $(S_n)_{n \in \mathbb{N}}$. -/
def MeasurableAltHierNearCommonKnowledgeOn {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (A B : Set Ω) : Prop :=
  ∃ S : ℕ → Set Ω,
    (∀ n, MeasurableSet[m₀] (S n)) ∧
    B = ⋂ n, S n ∧
    (∀ i j, j < i → S i ⊆ S j) ∧
    (∀ n, Odd n → NearKnowsOn μ G₁ δ ε A (S n)) ∧
    (∀ n, Even n → NearKnowsOn μ G₂ δ ε A (S n))

private theorem nearCommonKnowledgeOn_imp_measurableHier {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {G₁ G₂ : MeasurableSpace Ω} {δ ε : ℝ} {A B : Set Ω}
    (hB : MeasurableSet[m₀] B) (h : NearCommonKnowledgeOn μ G₁ G₂ δ ε A B) :
    MeasurableHierNearCommonKnowledgeOn μ G₁ G₂ δ ε A B := by
  rw [nearCommonKnowledgeOn_iff_and] at h
  exact ⟨fun _ ↦ B, fun _ ↦ B, fun _ ↦ ⟨hB, hB⟩, fun _ ↦ h,
    fun _ ↦ ⟨by simp, by simp⟩, by simp [Set.iInter_const]⟩

private theorem measurableHier_imp_measurableAltHier {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {G₁ G₂ : MeasurableSpace Ω} {δ ε : ℝ} {A B : Set Ω}
    (h : MeasurableHierNearCommonKnowledgeOn μ G₁ G₂ δ ε A B) :
    MeasurableAltHierNearCommonKnowledgeOn μ G₁ G₂ δ ε A B := by
  obtain ⟨C, D, hCDm, hCD, hsub, hBeq⟩ := h
  obtain ⟨hanti, hBeq', hodd, heven⟩ :=
    altSeq_of_hierSeq C D (NearKnowsOn μ G₁ δ ε A) (NearKnowsOn μ G₂ δ ε A) hCD hsub
  refine ⟨fun n ↦ if Odd n then C n else D n, fun n ↦ ?_, hBeq.trans hBeq', hanti, hodd, heven⟩
  dsimp only
  split_ifs
  · exact (hCDm n).1
  · exact (hCDm n).2

private theorem measurableAltHier_imp_nearCommonKnowledgeOn {Ω : Type*}
    {G₁ G₂ : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀) {A : Set Ω} (hA : MeasurableSet A)
    {B : Set Ω} {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (h : MeasurableAltHierNearCommonKnowledgeOn μ G₁ G₂ δ ε A B) :
    NearCommonKnowledgeOn μ G₁ G₂ δ ε A B := by
  obtain ⟨S, hSm, hBeq, hanti, hodd, heven⟩ := h
  have hB_odd : B = ⋂ n, S (2 * n + 1) := by
    rw [hBeq]
    ext ω
    simp only [Set.mem_iInter]
    exact ⟨fun hω n ↦ hω (2 * n + 1), fun hω m ↦ hanti (2 * m + 1) m (by omega) (hω m)⟩
  have hB_even : B = ⋂ n, S (2 * n) := by
    rw [hBeq]
    ext ω
    simp only [Set.mem_iInter]
    exact ⟨fun hω n ↦ hω (2 * n), fun hω m ↦ hanti (2 * (m + 1)) m (by omega) (hω (m + 1))⟩
  have hK1 : NearKnowsOn μ G₁ δ ε A B := by
    rw [hB_odd]
    exact lemma_falling_sequence hG₁ hA (fun n ↦ hSm (2 * n + 1))
      (fun i j hij ↦ hanti (2 * i + 1) (2 * j + 1) (by omega))
      hδ hε (fun n ↦ hodd (2 * n + 1) ⟨n, rfl⟩)
  have hK2 : NearKnowsOn μ G₂ δ ε A B := by
    rw [hB_even]
    exact lemma_falling_sequence hG₂ hA (fun n ↦ hSm (2 * n))
      (fun i j hij ↦ hanti (2 * i) (2 * j) (by omega))
      hδ hε (fun n ↦ heven (2 * n) ⟨n, two_mul n⟩)
  exact (nearCommonKnowledgeOn_iff_and μ G₁ G₂ δ ε A B).2 ⟨hK1, hK2⟩

/-- Equivalence of $(\delta, \varepsilon)$-common knowledge on $B$, hierarchical
$(\delta, \varepsilon)$-common knowledge with measurable event sequences, and alternating
hierarchical $(\delta, \varepsilon)$-common knowledge with a measurable event sequence. -/
theorem prop_equivalences_of_near_common_knowledge {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀) {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    List.TFAE
      [NearCommonKnowledgeOn μ G₁ G₂ δ ε A B,
       MeasurableHierNearCommonKnowledgeOn μ G₁ G₂ δ ε A B,
       MeasurableAltHierNearCommonKnowledgeOn μ G₁ G₂ δ ε A B] := by
  tfae_have 1 → 2 := nearCommonKnowledgeOn_imp_measurableHier hB
  tfae_have 2 → 3 := measurableHier_imp_measurableAltHier
  tfae_have 3 → 1 := measurableAltHier_imp_nearCommonKnowledgeOn hG₁ hG₂ hA hδ hε
  tfae_finish

/-- Equivalence between $(\delta, \varepsilon)$-common knowledge on $B$ and measurable-sequence
hierarchical $(\delta, \varepsilon)$-common knowledge on $B$. -/
theorem nearCommonKnowledgeOn_iff_measurableHier {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀) {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    NearCommonKnowledgeOn μ G₁ G₂ δ ε A B ↔
      MeasurableHierNearCommonKnowledgeOn μ G₁ G₂ δ ε A B :=
  (prop_equivalences_of_near_common_knowledge hG₁ hG₂ hA hB hδ hε).out 1 2

/-- Equivalence between $(\delta, \varepsilon)$-common knowledge on $B$ and measurable-sequence
alternating hierarchical $(\delta, \varepsilon)$-common knowledge on $B$. -/
theorem nearCommonKnowledgeOn_iff_measurableAltHier {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀) {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    NearCommonKnowledgeOn μ G₁ G₂ δ ε A B ↔
      MeasurableAltHierNearCommonKnowledgeOn μ G₁ G₂ δ ε A B :=
  (prop_equivalences_of_near_common_knowledge hG₁ hG₂ hA hB hδ hε).out 1 3

/-- Equivalence between measurable-sequence hierarchical and alternating hierarchical
$(\delta, \varepsilon)$-common knowledge on $B$. -/
theorem measurableHier_iff_measurableAltHier {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀) {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    MeasurableHierNearCommonKnowledgeOn μ G₁ G₂ δ ε A B ↔
      MeasurableAltHierNearCommonKnowledgeOn μ G₁ G₂ δ ε A B :=
  (prop_equivalences_of_near_common_knowledge hG₁ hG₂ hA hB hδ hε).out 2 3

/-- $(\delta, \varepsilon)$-common knowledge on $B$ implies `HierNearCommonKnowledgeOn`. -/
theorem nearCommonKnowledgeOn_imp_hierNearCommonKnowledgeOn {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} {G₁ G₂ : MeasurableSpace Ω} {δ ε : ℝ} {A B : Set Ω}
    (h : NearCommonKnowledgeOn μ G₁ G₂ δ ε A B) :
    HierNearCommonKnowledgeOn μ G₁ G₂ δ ε A B := by
  rw [nearCommonKnowledgeOn_iff_and] at h
  exact ⟨fun _ ↦ B, fun _ ↦ B, fun _ ↦ h,
    fun _ ↦ ⟨by simp, by simp⟩, by simp [Set.iInter_const]⟩

/-- `HierNearCommonKnowledgeOn` implies `AltHierNearCommonKnowledgeOn`. -/
theorem hierNearCommonKnowledgeOn_imp_altHierNearCommonKnowledgeOn {Ω : Type*}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} {G₁ G₂ : MeasurableSpace Ω} {δ ε : ℝ}
    {A B : Set Ω} (h : HierNearCommonKnowledgeOn μ G₁ G₂ δ ε A B) :
    AltHierNearCommonKnowledgeOn μ G₁ G₂ δ ε A B := by
  obtain ⟨C, D, hCD, hsub, hBeq⟩ := h
  obtain ⟨hanti, hBeq', hodd, heven⟩ :=
    altSeq_of_hierSeq C D (NearKnowsOn μ G₁ δ ε A) (NearKnowsOn μ G₂ δ ε A) hCD hsub
  exact ⟨fun n ↦ if Odd n then C n else D n, hBeq.trans hBeq', hanti, hodd, heven⟩

private theorem nearKnows_zero_to_measurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {G : MeasurableSpace Ω}
    {A E : Set Ω} {ε : ℝ} (hK : NearKnowsOn μ G 0 ε A E) :
    ∃ G', MeasurableSet[G] G' ∧ μ (E ∆ G') = 0 := by
  obtain ⟨G', hG', hle⟩ := hK.1
  have h0 : μ.real (E ∆ G') = 0 := by
    rw [mul_zero] at hle
    exact le_antisymm hle ENNReal.toReal_nonneg
  exact ⟨G', hG', (measureReal_eq_zero_iff (measure_ne_top μ _)).1 h0⟩

private theorem altHier_zero_side {Ω : Type*} {G : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hG : G ≤ m₀)
    {A B : Set Ω} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 ≤ ε)
    {S : ℕ → Set Ω} (hanti : ∀ i j, j < i → S i ⊆ S j)
    (idx : ℕ → ℕ) (hidx : StrictMono idx) (hB_sub : B = ⋂ n, S (idx n))
    (hK : ∀ n, NearKnowsOn μ G 0 ε A (S (idx n))) :
    NearKnowsOn μ G 0 ε A B := by
  choose G' hG' hnull using fun n ↦ nearKnows_zero_to_measurable (hK n)
  let H : ℕ → Set Ω := fun n ↦ ⋂ k ≤ n, G' k
  have hHG : ∀ n, MeasurableSet[G] (H n) := fun n ↦
    MeasurableSet.biInter (Set.to_countable _) fun k _ ↦ hG' k
  have hHm : ∀ n, MeasurableSet (H n) := fun n ↦ hG (H n) (hHG n)
  have hHanti : ∀ i j, j < i → H i ⊆ H j := by
    intro i j hij ω hω
    rw [Set.mem_iInter₂] at hω ⊢
    intro k hk
    exact hω k (hk.trans hij.le)
  have hSH_ae : ∀ n, S (idx n) =ᵐ[μ] H n := by
    intro n
    have hS_eq : S (idx n) = ⋂ k ≤ n, S (idx k) := by
      ext ω
      simp only [Set.mem_iInter]
      refine ⟨fun hω k hk ↦ ?_, fun hω ↦ hω n le_rfl⟩
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact hω
      · exact hanti _ _ (hidx hlt) hω
    have h_all : ∀ᵐ ω ∂μ, ∀ k : ℕ, ω ∈ S (idx k) ↔ ω ∈ G' k :=
      ae_all_iff.2 fun k ↦ ((measure_symmDiff_eq_zero_iff (μ := μ)).1 (hnull k)).mono
        fun ω hω ↦ by simp [hω]
    filter_upwards [h_all] with ω hω
    rw [hS_eq]
    simp [H, hω]
  have hKH : ∀ n, NearKnowsOn μ G 0 ε A (H n) := by
    intro n
    refine ⟨nearMem_zero_of_measurableSet μ (hHG n), ?_⟩
    rw [nearSubset_iff]
    have hdiff_ae : (H n \ A : Set Ω) =ᵐ[μ] (S (idx n) \ A : Set Ω) := by
      filter_upwards [hSH_ae n] with ω hω
      simp only [Set.mem_sdiff, hω]
    rw [measureReal_def, measureReal_def, measure_congr hdiff_ae,
      measure_congr (hSH_ae n).symm]
    exact (hK n).2
  have hKHinf : NearKnowsOn μ G 0 ε A (⋂ n, H n) :=
    lemma_falling_sequence hG hA hHm hHanti le_rfl hε hKH
  have hSH_mem : ∀ n, ∀ᵐ ω ∂μ, ω ∈ S (idx n) ↔ ω ∈ H n :=
    fun n ↦ (hSH_ae n).mono fun ω hω ↦ by simp [hω]
  have hBH_ae : B =ᵐ[μ] ⋂ n, H n := by
    filter_upwards [ae_all_iff.2 hSH_mem] with ω hω
    rw [hB_sub]
    simp [hω]
  obtain ⟨Ginf, hGinf, hle⟩ := hKHinf.1
  have hnull_inf : μ ((⋂ n, H n) ∆ Ginf) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top μ _)).1
      (le_antisymm (by simpa using hle) ENNReal.toReal_nonneg)
  have hBGinf : B =ᵐ[μ] Ginf :=
    hBH_ae.trans ((measure_symmDiff_eq_zero_iff (μ := μ)).1 hnull_inf)
  refine ⟨⟨Ginf, hGinf, ?_⟩, ?_⟩
  · rw [mul_zero, measureReal_def, (measure_symmDiff_eq_zero_iff (μ := μ)).2 hBGinf,
      ENNReal.toReal_zero]
  · rw [nearSubset_iff]
    have hdiff_ae : (B \ A : Set Ω) =ᵐ[μ] ((⋂ n, H n) \ A : Set Ω) := by
      filter_upwards [hBH_ae] with ω hω
      simp only [Set.mem_sdiff, hω]
    rw [measureReal_def, measureReal_def, measure_congr hdiff_ae, measure_congr hBH_ae]
    exact hKHinf.2

/-- At $\delta = 0$, the three notions `NearCommonKnowledgeOn`, `HierNearCommonKnowledgeOn`, and
`AltHierNearCommonKnowledgeOn` are equivalent even without a priori measurability of the
witnessing sequences, since `NearMem μ G 0 E` forces null-measurability. -/
theorem prop_equivalences_of_near_common_knowledge_zero {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀) {A B : Set Ω} (hA : MeasurableSet A)
    (_hB : MeasurableSet B) {ε : ℝ} (hε : 0 ≤ ε) :
    List.TFAE
      [NearCommonKnowledgeOn μ G₁ G₂ 0 ε A B,
       HierNearCommonKnowledgeOn μ G₁ G₂ 0 ε A B,
       AltHierNearCommonKnowledgeOn μ G₁ G₂ 0 ε A B] := by
  tfae_have 1 → 2 := nearCommonKnowledgeOn_imp_hierNearCommonKnowledgeOn
  tfae_have 2 → 3 := hierNearCommonKnowledgeOn_imp_altHierNearCommonKnowledgeOn
  tfae_have 3 → 1 := by
    rintro ⟨S, hBeq, hanti, hodd, heven⟩
    rw [nearCommonKnowledgeOn_iff_and]
    refine ⟨altHier_zero_side hG₁ hA hε hanti (fun n ↦ 2 * n + 1)
        (fun a b hab ↦ by dsimp only; omega)
        ?_ (fun n ↦ hodd (2 * n + 1) ⟨n, rfl⟩),
      altHier_zero_side hG₂ hA hε hanti (fun n ↦ 2 * n)
        (fun a b hab ↦ by dsimp only; omega)
        ?_ (fun n ↦ heven (2 * n) ⟨n, two_mul n⟩)⟩
    · rw [hBeq]
      ext ω
      simp only [Set.mem_iInter]
      exact ⟨fun hω n ↦ hω (2 * n + 1), fun hω m ↦ hanti (2 * m + 1) m (by omega) (hω m)⟩
    · rw [hBeq]
      ext ω
      simp only [Set.mem_iInter]
      exact ⟨fun hω n ↦ hω (2 * n), fun hω m ↦ hanti (2 * (m + 1)) m (by omega) (hω (m + 1))⟩
  tfae_finish

end FallingAndEquivalences

/-! ### Section 2.1: Equivalence of Exact Common Knowledge Definitions -/

section ExactCommonKnowledgeEquivalences

/-- Equivalence of exact common knowledge `CommonKnowledgeOn`, hierarchical common knowledge
`HierCommonKnowledgeOn`, and alternating hierarchical common knowledge
`AltHierCommonKnowledgeOn` (Proposition 2.8). -/
theorem prop_ck_in_two_ways {Ω : Type*} (G₁ G₂ : MeasurableSpace Ω) (A B : Set Ω) :
    List.TFAE
      [CommonKnowledgeOn G₁ G₂ A B,
       HierCommonKnowledgeOn G₁ G₂ A B,
       AltHierCommonKnowledgeOn G₁ G₂ A B] := by
  tfae_have 1 → 2 := by
    intro h
    rw [commonKnowledgeOn_iff_and] at h
    exact ⟨fun _ ↦ B, fun _ ↦ B, fun _ ↦ h,
      fun _ ↦ ⟨by simp, by simp⟩, by simp [Set.iInter_const]⟩
  tfae_have 2 → 3 := by
    rintro ⟨C, D, hCD, hsub, hBeq⟩
    obtain ⟨hanti, hBeq', hodd, heven⟩ :=
      altSeq_of_hierSeq C D (KnowsOn G₁ A) (KnowsOn G₂ A) hCD hsub
    exact ⟨fun n ↦ if Odd n then C n else D n, hBeq.trans hBeq', hanti, hodd, heven⟩
  tfae_have 3 → 1 := by
    rintro ⟨S, hBeq, hanti, hodd, heven⟩
    rw [commonKnowledgeOn_iff_and, knowsOn_iff, knowsOn_iff]
    have hB_odd : B = ⋂ n, S (2 * n + 1) := by
      rw [hBeq]
      ext ω
      simp only [Set.mem_iInter]
      exact ⟨fun hω n ↦ hω (2 * n + 1), fun hω m ↦ hanti (2 * m + 1) m (by omega) (hω m)⟩
    have hB_even : B = ⋂ n, S (2 * n) := by
      rw [hBeq]
      ext ω
      simp only [Set.mem_iInter]
      exact ⟨fun hω n ↦ hω (2 * n), fun hω m ↦ hanti (2 * (m + 1)) m (by omega) (hω (m + 1))⟩
    have hBG₁ : MeasurableSet[G₁] B := by
      rw [hB_odd]
      let _ : MeasurableSpace Ω := G₁
      exact MeasurableSet.iInter fun n ↦ (hodd (2 * n + 1) ⟨n, rfl⟩).1
    have hBG₂ : MeasurableSet[G₂] B := by
      rw [hB_even]
      let _ : MeasurableSpace Ω := G₂
      exact MeasurableSet.iInter fun n ↦ (heven (2 * n) ⟨n, two_mul n⟩).1
    have hBA : B ⊆ A := by
      rw [hBeq]
      exact (Set.iInter_subset S 0).trans (heven 0 Even.zero).2
    exact ⟨⟨hBG₁, hBA⟩, ⟨hBG₂, hBA⟩⟩
  tfae_finish

/-- Equivalence between `CommonKnowledgeOn` and `HierCommonKnowledgeOn`. -/
theorem commonKnowledgeOn_iff_hier {Ω : Type*} (G₁ G₂ : MeasurableSpace Ω) (A B : Set Ω) :
    CommonKnowledgeOn G₁ G₂ A B ↔ HierCommonKnowledgeOn G₁ G₂ A B :=
  (prop_ck_in_two_ways G₁ G₂ A B).out 1 2

/-- Equivalence between `CommonKnowledgeOn` and `AltHierCommonKnowledgeOn`. -/
theorem commonKnowledgeOn_iff_altHier {Ω : Type*} (G₁ G₂ : MeasurableSpace Ω) (A B : Set Ω) :
    CommonKnowledgeOn G₁ G₂ A B ↔ AltHierCommonKnowledgeOn G₁ G₂ A B :=
  (prop_ck_in_two_ways G₁ G₂ A B).out 1 3

/-- Equivalence between `HierCommonKnowledgeOn` and `AltHierCommonKnowledgeOn`. -/
theorem hierCommonKnowledgeOn_iff_altHier {Ω : Type*} (G₁ G₂ : MeasurableSpace Ω) (A B : Set Ω) :
    HierCommonKnowledgeOn G₁ G₂ A B ↔ AltHierCommonKnowledgeOn G₁ G₂ A B :=
  (prop_ck_in_two_ways G₁ G₂ A B).out 2 3

end ExactCommonKnowledgeEquivalences

/-! ### Section 3.2: Aumann's Agreement Theorem under $(\delta, \varepsilon)$-Common Knowledge -/

section QuantitativeAgreement

private theorem cond_real_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {s : Set Ω} (hs : MeasurableSet s) (t : Set Ω) :
    (μ[|s]).real t = μ.real (s ∩ t) / μ.real s := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, div_eq_inv_mul]

private theorem measureReal_sub_union_three {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (B C D E : Set Ω)
    (hcov : B ⊆ C ∪ D ∪ E) :
    μ.real B ≤ μ.real C + μ.real D + μ.real E := by
  calc
    μ.real B ≤ μ.real (C ∪ D ∪ E) := measureReal_mono hcov (measure_ne_top μ _)
    _ ≤ μ.real (C ∪ D) + μ.real E := measureReal_union_le _ _
    _ ≤ μ.real C + μ.real D + μ.real E := by linarith [measureReal_union_le (μ := μ) C D]

/-- For a $[0, 1]$-valued random variable $Z$ and events $E, F$ with
$\mu_{\mathrm{real}}(E \cap F) > 0$,
$\mu[|E]_{\mathrm{real}}(F) \cdot \frac{\int_{E \cap F} Z \, d\mu}{\mu_{\mathrm{real}}(E \cap F)}
\le \frac{\int_E Z \, d\mu}{\mu_{\mathrm{real}}(E)}$. -/
theorem lemma_ungl_fuer_aumann {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → ℝ} (hZm : AEStronglyMeasurable Z μ)
    (hZ01 : ∀ᵐ ω ∂μ, Z ω ∈ Set.Icc (0 : ℝ) 1) {E F : Set Ω}
    (hEm : MeasurableSet E) (hFm : MeasurableSet F) (hEFpos : 0 < μ.real (E ∩ F)) :
    (μ[|E]).real F * ((∫ ω in E ∩ F, Z ω ∂μ) / μ.real (E ∩ F)) ≤
      (∫ ω in E, Z ω ∂μ) / μ.real E := by
  have hZ_norm : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1 := by
    filter_upwards [hZ01] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hω.1], hω.2⟩
  have hZ_int : Integrable Z μ := Integrable.of_bound hZm 1 hZ_norm
  have hEpos : 0 < μ.real E :=
    lt_of_lt_of_le hEFpos (measureReal_mono inter_subset_left (measure_ne_top μ E))
  have h_lhs :
      (μ[|E]).real F * ((∫ ω in E ∩ F, Z ω ∂μ) / μ.real (E ∩ F)) =
        (∫ ω in E ∩ F, Z ω ∂μ) / μ.real E := by
    rw [cond_real_eq μ hEm F]
    field_simp [hEFpos.ne', hEpos.ne']
  have h_int_le : ∫ ω in E ∩ F, Z ω ∂μ ≤ ∫ ω in E, Z ω ∂μ := by
    rw [← integral_indicator (hEm.inter hFm), ← integral_indicator hEm]
    refine integral_mono_ae (hZ_int.indicator (hEm.inter hFm)) (hZ_int.indicator hEm) ?_
    filter_upwards [hZ01] with ω hω
    by_cases h1 : ω ∈ E ∩ F
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (inter_subset_left h1)]
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : ω ∈ E
      · rw [Set.indicator_of_mem h2]
        exact hω.1
      · rw [Set.indicator_of_notMem h2]
  rw [h_lhs]
  exact div_le_div_of_nonneg_right h_int_le hEpos.le

private theorem condExp_mem_Icc_ae_on_pos {Ω : Type*} {G : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hG : G ≤ m₀)
    {X : Ω → ℝ} {a b : ℝ} {A : Set Ω} (hAm : MeasurableSet A)
    (hAS : A ⊆ {ω | (μ[X | G]) ω ∈ Set.Icc a b}) :
    ∀ᵐ ω ∂μ, 0 < (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]) ω →
      (μ[X | G]) ω ∈ Set.Icc a b := by
  let S : Set Ω := {ω | (μ[X | G]) ω ∈ Set.Icc a b}
  have hSG : MeasurableSet[G] S :=
    measurableSet_Icc.preimage stronglyMeasurable_condExp.measurable
  have hSm : MeasurableSet S := hG S hSG
  have hA_int : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hAm
  have hS_int : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hSm
  have hle_ind : A.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[μ] S.indicator (fun _ ↦ (1 : ℝ)) := by
    refine Eventually.of_forall fun ω ↦ ?_
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hAS hω)]
    · rw [Set.indicator_of_notMem hω]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hmono : μ[A.indicator (fun _ ↦ (1 : ℝ)) | G] ≤ᵐ[μ]
      μ[S.indicator (fun _ ↦ (1 : ℝ)) | G] :=
    condExp_mono hA_int hS_int hle_ind
  have hS_ce : μ[S.indicator (fun _ ↦ (1 : ℝ)) | G] =
      S.indicator (fun _ ↦ (1 : ℝ)) :=
    condExp_of_stronglyMeasurable hG
      (stronglyMeasurable_const.indicator hSG) hS_int
  rw [hS_ce] at hmono
  filter_upwards [hmono] with ω hω hpos
  have hSpos : (0 : ℝ) < S.indicator (fun _ ↦ (1 : ℝ)) ω := hpos.trans_le hω
  by_contra hnot
  have hnotS : ω ∉ S := hnot
  rw [Set.indicator_of_notMem hnotS] at hSpos
  exact lt_irrefl (0 : ℝ) hSpos

private theorem ae_subset_pos_condExp {Ω : Type*} {G : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hG : G ≤ m₀)
    {A : Set Ω} (hAm : MeasurableSet A) :
    ∀ᵐ ω ∂μ, ω ∈ A → 0 < (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]) ω := by
  let Apos : Set Ω := {ω | 0 < (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]) ω}
  have hAposG : MeasurableSet[G] Apos :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have hApos_m : MeasurableSet Apos := hG Apos hAposG
  have hnonneg : 0 ≤ᵐ[μ] μ[A.indicator (fun _ ↦ (1 : ℝ)) | G] :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have h_ae_zero :
      ∀ᵐ ω ∂(μ.restrict Aposᶜ), (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]) ω = 0 := by
    rw [ae_restrict_iff' hApos_m.compl]
    filter_upwards [hnonneg] with ω hω0 hωc
    have hle0 : (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]) ω ≤ 0 := not_lt.1 hωc
    exact le_antisymm hle0 hω0
  have hint_zero : ∫ ω in Aposᶜ, (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]) ω ∂μ = 0 := by
    rw [integral_congr_ae h_ae_zero, integral_zero]
  rw [setIntegral_condExp_indicator_eq hG hAm hAposG.compl] at hint_zero
  have hnull : μ (Aposᶜ ∩ A) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top μ _)).1 hint_zero
  have hae : ∀ᵐ ω ∂μ, ω ∉ Aposᶜ ∩ A := by
    rw [ae_iff]
    convert hnull using 2
    ext ω
    simp
  filter_upwards [hae] with ω hω hωA
  by_contra hnot
  exact hω ⟨hnot, hωA⟩

private theorem setIntegral_condExp_div_mem_Icc {Ω : Type*} {G : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hG : G ≤ m₀)
    {X : Ω → ℝ} (hX_int : Integrable X μ) {C : Set Ω} (hCG : MeasurableSet[G] C)
    (hCpos : 0 < μ.real C) {a b : ℝ}
    (h_ae : ∀ᵐ ω ∂μ, ω ∈ C → (μ[X | G]) ω ∈ Set.Icc a b) :
    (∫ ω in C, X ω ∂μ) / μ.real C ∈ Set.Icc a b := by
  have hCm : MeasurableSet C := hG C hCG
  have hY_int : Integrable (μ[X | G]) μ := integrable_condExp
  rw [← setIntegral_condExp hG hX_int hCG]
  have h_ae_restrict : ∀ᵐ ω ∂(μ.restrict C), (μ[X | G]) ω ∈ Set.Icc a b :=
    (ae_restrict_iff' hCm).2 h_ae
  have h_lower : a * μ.real C ≤ ∫ ω in C, (μ[X | G]) ω ∂μ := by
    have h1 : ∫ _ω in C, a ∂μ ≤ ∫ ω in C, (μ[X | G]) ω ∂μ :=
      setIntegral_mono_ae_restrict integrableOn_const hY_int.integrableOn
        (h_ae_restrict.mono fun _ h ↦ h.1)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact h1
  have h_upper : ∫ ω in C, (μ[X | G]) ω ∂μ ≤ b * μ.real C := by
    have h1 : ∫ ω in C, (μ[X | G]) ω ∂μ ≤ ∫ _ω in C, b ∂μ :=
      setIntegral_mono_ae_restrict hY_int.integrableOn integrableOn_const
        (h_ae_restrict.mono fun _ h ↦ h.2)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact h1
  exact ⟨(le_div_iff₀ hCpos).2 h_lower, (div_le_iff₀ hCpos).2 h_upper⟩

private theorem aumann_cond_prob_lower_bound {a b a' δ ε : ℝ}
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (_ha' : 0 ≤ a') (hab : a + b ≤ δ) (ha'δ : a' ≤ δ)
    (_hδ : 0 ≤ δ) (_hε : 0 ≤ ε) (hde : 3 * δ + 2 * ε ≤ 1) :
    (1 - δ - ε) / (1 + δ) ≤ (1 - a - a' - ε) / (1 - a + b) := by
  have h1δ_pos : 0 < 1 + δ := by linarith
  have h1ab_pos : 0 < 1 - a + b := by linarith
  rw [div_le_div_iff₀ h1δ_pos h1ab_pos]
  have h_step1 : (1 - a - δ - ε) * (1 + δ) ≤ (1 - a - a' - ε) * (1 + δ) :=
    mul_le_mul_of_nonneg_right (by linarith) h1δ_pos.le
  have h1δε : 0 ≤ 1 - δ - ε := by linarith
  have h132 : 0 ≤ 1 - 3 * δ - 2 * ε := by linarith
  have h_id :
      (1 - a - δ - ε) * (1 + δ) - (1 - δ - ε) * (1 - a + b) =
        (δ - a - b) * (1 - δ - ε) + a * (1 - 3 * δ - 2 * ε) := by
    ring
  have h_nonneg : 0 ≤ (δ - a - b) * (1 - δ - ε) + a * (1 - 3 * δ - 2 * ε) :=
    add_nonneg (mul_nonneg (by linarith) h1δε) (mul_nonneg ha h132)
  linarith

/-- Quantitative Aumann agreement theorem for $(\delta, \varepsilon)$-common knowledge of
posterior-expectation intervals for a $[0, 1]$-valued random variable $X$
(Theorem `theo:aumann_for_delta_eps_ck`). -/
theorem theo_aumann_for_delta_eps_ck {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀)
    {X : Ω → ℝ} (hXm : AEStronglyMeasurable X μ)
    (hX01 : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1)
    {a₁ b₁ a₂ b₂ : ℝ} (_ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1) (_hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1)
    (_ha₂ : a₂ ∈ Set.Icc (0 : ℝ) 1) (_hb₂ : b₂ ∈ Set.Icc (0 : ℝ) 1)
    {B : Set Ω} (hB : MeasurableSet B) (hBpos : 0 < μ.real B)
    {δ ε : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hde : 3 * δ + 2 * ε ≤ 1)
    (hNCK : NearCommonKnowledgeOn μ G₁ G₂ δ ε
      ({ω | (μ[X | G₁]) ω ∈ Set.Icc a₁ b₁} ∩ {ω | (μ[X | G₂]) ω ∈ Set.Icc a₂ b₂}) B) :
    ∃ q₁ ∈ Set.Icc a₁ b₁, ∃ q₂ ∈ Set.Icc a₂ b₂,
      |q₁ - q₂| ≤ (2 * δ + ε) / (1 + δ) ∧ (2 * δ + ε) / (1 + δ) ≤ 2 * (δ + ε) := by
  let S₁ : Set Ω := {ω | (μ[X | G₁]) ω ∈ Set.Icc a₁ b₁}
  let S₂ : Set Ω := {ω | (μ[X | G₂]) ω ∈ Set.Icc a₂ b₂}
  let A : Set Ω := S₁ ∩ S₂
  have hS₁G : MeasurableSet[G₁] S₁ :=
    measurableSet_Icc.preimage stronglyMeasurable_condExp.measurable
  have hS₂G : MeasurableSet[G₂] S₂ :=
    measurableSet_Icc.preimage stronglyMeasurable_condExp.measurable
  have hAm : MeasurableSet A := (hG₁ S₁ hS₁G).inter (hG₂ S₂ hS₂G)
  let A₁ : Set Ω := {ω | 0 < (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G₁]) ω}
  let A₂ : Set Ω := {ω | 0 < (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G₂]) ω}
  have hA₁G : MeasurableSet[G₁] A₁ :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have hA₂G : MeasurableSet[G₂] A₂ :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  obtain ⟨⟨B₁, hB₁G, hBB₁⟩, ⟨B₂, hB₂G, hBB₂⟩, hBA⟩ := hNCK
  rw [nearSubset_iff] at hBA
  have hB₁m : MeasurableSet B₁ := hG₁ B₁ hB₁G
  have hB₂m : MeasurableSet B₂ := hG₂ B₂ hB₂G
  let C₁ : Set Ω := A₁ ∩ B₁
  let C₂ : Set Ω := A₂ ∩ B₂
  have hC₁G : MeasurableSet[G₁] C₁ := hA₁G.inter hB₁G
  have hC₂G : MeasurableSet[G₂] C₂ := hA₂G.inter hB₂G
  have hC₁m : MeasurableSet C₁ := hG₁ C₁ hC₁G
  have hC₂m : MeasurableSet C₂ := hG₂ C₂ hC₂G
  have hae₁ : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ A₁ := ae_subset_pos_condExp hG₁ hAm
  have hae₂ : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ A₂ := ae_subset_pos_condExp hG₂ hAm
  have h_sub_ae : B₁ ∩ B₂ ∩ A ≤ᵐ[μ] C₁ ∩ C₂ := by
    filter_upwards [hae₁, hae₂] with ω h1 h2 ⟨⟨hωB₁, hωB₂⟩, hωA⟩
    exact ⟨⟨h1 hωA, hωB₁⟩, ⟨h2 hωA, hωB₂⟩⟩
  have h_le_C₁C₂ : μ.real (B₁ ∩ B₂ ∩ A) ≤ μ.real (C₁ ∩ C₂) :=
    ENNReal.toReal_mono (measure_ne_top μ (C₁ ∩ C₂)) (measure_mono_ae h_sub_ae)
  have hB_le1 : μ.real B ≤ μ.real (B₁ ∩ B₂ ∩ B) + μ.real (B \ B₁) + μ.real (B \ B₂) := by
    refine measureReal_sub_union_three μ B (B₁ ∩ B₂ ∩ B) (B \ B₁) (B \ B₂) fun ω hω ↦ ?_
    by_cases h1 : ω ∈ B₁
    · by_cases h2 : ω ∈ B₂
      · exact Or.inl (Or.inl ⟨⟨h1, h2⟩, hω⟩)
      · exact Or.inr ⟨hω, h2⟩
    · exact Or.inl (Or.inr ⟨hω, h1⟩)
  have hB_cov2 : B₁ ∩ B₂ ∩ B ⊆ (B₁ ∩ B₂ ∩ A) ∪ (B \ A) := by
    intro ω ⟨⟨h1, h2⟩, hωB⟩
    by_cases hωA : ω ∈ A
    · exact Or.inl ⟨⟨h1, h2⟩, hωA⟩
    · exact Or.inr ⟨hωB, hωA⟩
  have hB_le2 : μ.real (B₁ ∩ B₂ ∩ B) ≤ μ.real (B₁ ∩ B₂ ∩ A) + μ.real (B \ A) :=
    (measureReal_mono hB_cov2 (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  let a₁' : ℝ := μ.real (B \ B₁) / μ.real B
  let b₁' : ℝ := μ.real (B₁ \ B) / μ.real B
  let a₂' : ℝ := μ.real (B \ B₂) / μ.real B
  let b₂' : ℝ := μ.real (B₂ \ B) / μ.real B
  have ha₁'_nn : 0 ≤ a₁' := div_nonneg ENNReal.toReal_nonneg hBpos.le
  have hb₁'_nn : 0 ≤ b₁' := div_nonneg ENNReal.toReal_nonneg hBpos.le
  have ha₂'_nn : 0 ≤ a₂' := div_nonneg ENNReal.toReal_nonneg hBpos.le
  have hb₂'_nn : 0 ≤ b₂' := div_nonneg ENNReal.toReal_nonneg hBpos.le
  have hBB₁_split : μ.real (B ∆ B₁) = μ.real (B \ B₁) + μ.real (B₁ \ B) := by
    rw [symmDiff_def]
    exact measureReal_union disjoint_sdiff_sdiff (hB₁m.diff hB)
  have hBB₂_split : μ.real (B ∆ B₂) = μ.real (B \ B₂) + μ.real (B₂ \ B) := by
    rw [symmDiff_def]
    exact measureReal_union disjoint_sdiff_sdiff (hB₂m.diff hB)
  have hab₁ : a₁' + b₁' ≤ δ := by
    dsimp only [a₁', b₁']
    rw [← add_div, div_le_iff₀ hBpos, ← hBB₁_split, mul_comm]
    exact hBB₁
  have hab₂ : a₂' + b₂' ≤ δ := by
    dsimp only [a₂', b₂']
    rw [← add_div, div_le_iff₀ hBpos, ← hBB₂_split, mul_comm]
    exact hBB₂
  have hB₁_eq : μ.real B₁ = μ.real B * (1 - a₁' + b₁') := by
    have h1 : μ.real B₁ = μ.real (B₁ ∩ B) + μ.real (B₁ \ B) :=
      (measureReal_inter_add_sdiff (s := B₁) hB).symm
    have h2 : μ.real B = μ.real (B ∩ B₁) + μ.real (B \ B₁) :=
      (measureReal_inter_add_sdiff (s := B) hB₁m).symm
    rw [inter_comm B₁ B] at h1
    have h_diff1 : μ.real (B \ B₁) = a₁' * μ.real B := (div_mul_cancel₀ _ hBpos.ne').symm
    have h_diff2 : μ.real (B₁ \ B) = b₁' * μ.real B := (div_mul_cancel₀ _ hBpos.ne').symm
    linarith
  have hB₂_eq : μ.real B₂ = μ.real B * (1 - a₂' + b₂') := by
    have h1 : μ.real B₂ = μ.real (B₂ ∩ B) + μ.real (B₂ \ B) :=
      (measureReal_inter_add_sdiff (s := B₂) hB).symm
    have h2 : μ.real B = μ.real (B ∩ B₂) + μ.real (B \ B₂) :=
      (measureReal_inter_add_sdiff (s := B) hB₂m).symm
    rw [inter_comm B₂ B] at h1
    have h_diff1 : μ.real (B \ B₂) = a₂' * μ.real B := (div_mul_cancel₀ _ hBpos.ne').symm
    have h_diff2 : μ.real (B₂ \ B) = b₂' * μ.real B := (div_mul_cancel₀ _ hBpos.ne').symm
    linarith
  have hC₁C₂_lower : μ.real B * (1 - a₁' - a₂' - ε) ≤ μ.real (C₁ ∩ C₂) := by
    have h_diff1 : μ.real (B \ B₁) = a₁' * μ.real B := (div_mul_cancel₀ _ hBpos.ne').symm
    have h_diff2 : μ.real (B \ B₂) = a₂' * μ.real B := (div_mul_cancel₀ _ hBpos.ne').symm
    have hBA' : μ.real (B \ A) ≤ μ.real B * ε := hBA
    linarith
  have hC₁C₂_pos : 0 < μ.real (C₁ ∩ C₂) := by
    have hpos_fac : 0 < 1 - a₁' - a₂' - ε := by
      linarith [hb₁'_nn, hb₂'_nn, hab₁, hab₂, hde, hδ.1, hε.1]
    exact lt_of_lt_of_le (mul_pos hBpos hpos_fac) hC₁C₂_lower
  have hC₁pos : 0 < μ.real C₁ :=
    lt_of_lt_of_le hC₁C₂_pos (measureReal_mono inter_subset_left (measure_ne_top μ _))
  have hC₂pos : 0 < μ.real C₂ :=
    lt_of_lt_of_le hC₁C₂_pos (measureReal_mono inter_subset_right (measure_ne_top μ _))
  let p : ℝ := (1 - δ - ε) / (1 + δ)
  have hp_le_12 : p ≤ (μ[|C₁]).real C₂ := by
    have hC₁_le_B₁ : μ.real C₁ ≤ μ.real B₁ :=
      measureReal_mono inter_subset_right (measure_ne_top μ B₁)
    have h1ab_pos : 0 < 1 - a₁' + b₁' := by linarith [hb₁'_nn, hab₁, hde, hε.1]
    have h_step : (1 - a₁' - a₂' - ε) / (1 - a₁' + b₁') ≤ (μ[|C₁]).real C₂ := by
      rw [cond_real_eq μ hC₁m C₂, div_le_div_iff₀ h1ab_pos hC₁pos]
      calc
        (1 - a₁' - a₂' - ε) * μ.real C₁ ≤ (1 - a₁' - a₂' - ε) * μ.real B₁ :=
          mul_le_mul_of_nonneg_left hC₁_le_B₁ (by
            linarith [hb₁'_nn, hb₂'_nn, hab₁, hab₂, hde, hδ.1, hε.1])
        _ = μ.real B * (1 - a₁' - a₂' - ε) * (1 - a₁' + b₁') := by rw [hB₁_eq]; ring
        _ ≤ μ.real (C₁ ∩ C₂) * (1 - a₁' + b₁') :=
          mul_le_mul_of_nonneg_right hC₁C₂_lower h1ab_pos.le
    exact (aumann_cond_prob_lower_bound ha₁'_nn hb₁'_nn ha₂'_nn hab₁ (by linarith)
      hδ.1 hε.1 hde).trans h_step
  have hp_le_21 : p ≤ (μ[|C₂]).real C₁ := by
    have hC₂_le_B₂ : μ.real C₂ ≤ μ.real B₂ :=
      measureReal_mono inter_subset_right (measure_ne_top μ B₂)
    have h1ab_pos : 0 < 1 - a₂' + b₂' := by linarith [hb₂'_nn, hab₂, hde, hε.1]
    have h_step : (1 - a₂' - a₁' - ε) / (1 - a₂' + b₂') ≤ (μ[|C₂]).real C₁ := by
      rw [cond_real_eq μ hC₂m C₁, inter_comm C₂ C₁, div_le_div_iff₀ h1ab_pos hC₂pos]
      calc
        (1 - a₂' - a₁' - ε) * μ.real C₂ ≤ (1 - a₂' - a₁' - ε) * μ.real B₂ :=
          mul_le_mul_of_nonneg_left hC₂_le_B₂ (by
            linarith [hb₁'_nn, hb₂'_nn, hab₁, hab₂, hde, hδ.1, hε.1])
        _ = μ.real B * (1 - a₂' - a₁' - ε) * (1 - a₂' + b₂') := by rw [hB₂_eq]; ring
        _ ≤ μ.real (C₁ ∩ C₂) * (1 - a₂' + b₂') := by
          rw [show 1 - a₂' - a₁' - ε = 1 - a₁' - a₂' - ε by ring]
          exact mul_le_mul_of_nonneg_right hC₁C₂_lower h1ab_pos.le
    exact (aumann_cond_prob_lower_bound ha₂'_nn hb₂'_nn ha₁'_nn hab₂ (by linarith)
      hδ.1 hε.1 hde).trans h_step
  have hX_norm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ 1 := by
    filter_upwards [hX01] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hω.1], hω.2⟩
  have hX_int : Integrable X μ := Integrable.of_bound hXm 1 hX_norm
  let q₁ : ℝ := (∫ ω in C₁, X ω ∂μ) / μ.real C₁
  let q₂ : ℝ := (∫ ω in C₂, X ω ∂μ) / μ.real C₂
  have hq₁_mem : q₁ ∈ Set.Icc a₁ b₁ := by
    have h_ae : ∀ᵐ ω ∂μ, ω ∈ C₁ → (μ[X | G₁]) ω ∈ Set.Icc a₁ b₁ := by
      filter_upwards [condExp_mem_Icc_ae_on_pos hG₁ hAm inter_subset_left] with ω hω hωC
      exact hω hωC.1
    exact setIntegral_condExp_div_mem_Icc hG₁ hX_int hC₁G hC₁pos h_ae
  have hq₂_mem : q₂ ∈ Set.Icc a₂ b₂ := by
    have h_ae : ∀ᵐ ω ∂μ, ω ∈ C₂ → (μ[X | G₂]) ω ∈ Set.Icc a₂ b₂ := by
      filter_upwards [condExp_mem_Icc_ae_on_pos hG₂ hAm inter_subset_right] with ω hω hωC
      exact hω hωC.1
    exact setIntegral_condExp_div_mem_Icc hG₂ hX_int hC₂G hC₂pos h_ae
  let r : ℝ := (∫ ω in C₁ ∩ C₂, X ω ∂μ) / μ.real (C₁ ∩ C₂)
  have hr_nonneg : 0 ≤ r := by
    refine div_nonneg ?_ hC₁C₂_pos.le
    exact setIntegral_nonneg_ae (hC₁m.inter hC₂m) (hX01.mono fun _ h _ ↦ h.1)
  have hr_le_one : r ≤ 1 := by
    rw [div_le_one hC₁C₂_pos]
    have h1 : ∫ ω in C₁ ∩ C₂, X ω ∂μ ≤ ∫ _ω in C₁ ∩ C₂, (1 : ℝ) ∂μ :=
      setIntegral_mono_ae hX_int.integrableOn integrableOn_const (hX01.mono fun _ h ↦ h.2)
    rwa [setIntegral_const, smul_eq_mul, mul_one] at h1
  have hq₁_lower : p * r ≤ q₁ := by
    have h_ungl := lemma_ungl_fuer_aumann hXm hX01 hC₁m hC₂m hC₁C₂_pos
    exact (mul_le_mul_of_nonneg_right hp_le_12 hr_nonneg).trans h_ungl
  have hq₂_lower : p * r ≤ q₂ := by
    have hC₂C₁_pos : 0 < μ.real (C₂ ∩ C₁) := by rwa [inter_comm]
    have h_ungl := lemma_ungl_fuer_aumann hXm hX01 hC₂m hC₁m hC₂C₁_pos
    rw [inter_comm C₂ C₁] at h_ungl
    exact (mul_le_mul_of_nonneg_right hp_le_21 hr_nonneg).trans h_ungl
  have h1X_m : AEStronglyMeasurable (fun ω ↦ 1 - X ω) μ :=
    aestronglyMeasurable_const.sub hXm
  have h1X_01 : ∀ᵐ ω ∂μ, (1 - X ω) ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hX01] with ω hω
    exact ⟨by linarith [hω.2], by linarith [hω.1]⟩
  have h1r_eq : (∫ ω in C₁ ∩ C₂, (1 - X ω) ∂μ) / μ.real (C₁ ∩ C₂) = 1 - r := by
    rw [integral_sub integrableOn_const hX_int.integrableOn, setIntegral_const, smul_eq_mul,
      mul_one, sub_div, div_self hC₁C₂_pos.ne']
  have h1q₁_eq : (∫ ω in C₁, (1 - X ω) ∂μ) / μ.real C₁ = 1 - q₁ := by
    rw [integral_sub integrableOn_const hX_int.integrableOn, setIntegral_const, smul_eq_mul,
      mul_one, sub_div, div_self hC₁pos.ne']
  have h1q₂_eq : (∫ ω in C₂, (1 - X ω) ∂μ) / μ.real C₂ = 1 - q₂ := by
    rw [integral_sub integrableOn_const hX_int.integrableOn, setIntegral_const, smul_eq_mul,
      mul_one, sub_div, div_self hC₂pos.ne']
  have h1q₁_lower : p * (1 - r) ≤ 1 - q₁ := by
    have h_ungl := lemma_ungl_fuer_aumann h1X_m h1X_01 hC₁m hC₂m hC₁C₂_pos
    rw [h1r_eq, h1q₁_eq] at h_ungl
    exact (mul_le_mul_of_nonneg_right hp_le_12 (by linarith)).trans h_ungl
  have h1q₂_lower : p * (1 - r) ≤ 1 - q₂ := by
    have hC₂C₁_pos : 0 < μ.real (C₂ ∩ C₁) := by rwa [inter_comm]
    have h_ungl := lemma_ungl_fuer_aumann h1X_m h1X_01 hC₂m hC₁m hC₂C₁_pos
    rw [inter_comm C₂ C₁, h1r_eq, h1q₂_eq] at h_ungl
    exact (mul_le_mul_of_nonneg_right hp_le_21 (by linarith)).trans h_ungl
  have h1p_eq : 1 - p = (2 * δ + ε) / (1 + δ) := by
    dsimp only [p]
    have h1δ_ne : (1 + δ : ℝ) ≠ 0 := by linarith [hδ.1]
    field_simp
    ring
  have hq₁_upper : q₁ ≤ p * r + (2 * δ + ε) / (1 + δ) := by linarith
  have hq₂_upper : q₂ ≤ p * r + (2 * δ + ε) / (1 + δ) := by linarith
  have h_abs : |q₁ - q₂| ≤ (2 * δ + ε) / (1 + δ) := by
    rw [abs_le]
    constructor <;> linarith
  have h_bound : (2 * δ + ε) / (1 + δ) ≤ 2 * (δ + ε) := by
    have h1δ_ge : (1 : ℝ) ≤ 1 + δ := by linarith [hδ.1]
    have hnum_nn : 0 ≤ 2 * δ + ε := by linarith [hδ.1, hε.1]
    calc
      (2 * δ + ε) / (1 + δ) ≤ (2 * δ + ε) / 1 :=
        div_le_div_of_nonneg_left hnum_nn zero_lt_one h1δ_ge
      _ = 2 * δ + ε := div_one _
      _ ≤ 2 * (δ + ε) := by linarith [hε.1]
  exact ⟨q₁, hq₁_mem, q₂, hq₂_mem, h_abs, h_bound⟩

/-- Quantitative Aumann agreement theorem for $(\delta, \varepsilon)$-common knowledge that the
posterior probabilities of an event $C$ lie in $[a_1, b_1]$ and $[a_2, b_2]$
(Theorem `theo:aumann_for_delta_eps_ck_schwach`). -/
theorem theo_aumann_for_delta_eps_ck_schwach {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀) {C : Set Ω} (hC : MeasurableSet C)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1) (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1)
    (ha₂ : a₂ ∈ Set.Icc (0 : ℝ) 1) (hb₂ : b₂ ∈ Set.Icc (0 : ℝ) 1)
    {B : Set Ω} (hB : MeasurableSet B) (hBpos : 0 < μ.real B)
    {δ ε : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hde : 3 * δ + 2 * ε ≤ 1)
    (hNCK : NearCommonKnowledgeOn μ G₁ G₂ δ ε
      ({ω | (μ[C.indicator (fun _ ↦ (1 : ℝ)) | G₁]) ω ∈ Set.Icc a₁ b₁} ∩
       {ω | (μ[C.indicator (fun _ ↦ (1 : ℝ)) | G₂]) ω ∈ Set.Icc a₂ b₂}) B) :
    (∃ q₁ ∈ Set.Icc a₁ b₁, ∃ q₂ ∈ Set.Icc a₂ b₂,
      |q₁ - q₂| ≤ (2 * δ + ε) / (1 + δ) ∧ (2 * δ + ε) / (1 + δ) ≤ 2 * (δ + ε)) ∧
    ∀ ω ∈ ({ω | (μ[C.indicator (fun _ ↦ (1 : ℝ)) | G₁]) ω ∈ Set.Icc a₁ b₁} ∩
      {ω | (μ[C.indicator (fun _ ↦ (1 : ℝ)) | G₂]) ω ∈ Set.Icc a₂ b₂}),
      |(μ[C.indicator (fun _ ↦ (1 : ℝ)) | G₁]) ω -
       (μ[C.indicator (fun _ ↦ (1 : ℝ)) | G₂]) ω| ≤
        b₁ - a₁ + b₂ - a₂ + 2 * (δ + ε) := by
  let X : Ω → ℝ := C.indicator (fun _ ↦ (1 : ℝ))
  have hXm : AEStronglyMeasurable X μ :=
    (measurable_const.indicator hC).aestronglyMeasurable
  have hX01 : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1 := by
    refine Eventually.of_forall fun ω ↦ ?_
    by_cases hω : ω ∈ C <;> simp [X, hω]
  obtain ⟨q₁, hq₁, q₂, hq₂, hq_abs, h_bound⟩ :=
    theo_aumann_for_delta_eps_ck hG₁ hG₂ hXm hX01 ha₁ hb₁ ha₂ hb₂ hB hBpos hδ hε hde hNCK
  refine ⟨⟨q₁, hq₁, q₂, hq₂, hq_abs, h_bound⟩, fun ω ⟨hω₁, hω₂⟩ ↦ ?_⟩
  rw [abs_le] at hq_abs ⊢
  constructor <;> linarith [hq₁.1, hq₁.2, hq₂.1, hq₂.2, hω₁.1, hω₁.2, hω₂.1, hω₂.2]

/-- Specialization of quantitative agreement to exact common knowledge ($\delta = \varepsilon = 0$)
of posterior-probability intervals $[a_1, b_1]$ and $[a_2, b_2]$ (Corollary 3.13), showing that the
intervals overlap and bounding the pointwise posterior difference on $A$. -/
theorem cor_aumann_common_knowledge_intervals {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀) {C : Set Ω} (hC : MeasurableSet C)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1) (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1)
    (ha₂ : a₂ ∈ Set.Icc (0 : ℝ) 1) (hb₂ : b₂ ∈ Set.Icc (0 : ℝ) 1)
    {B : Set Ω} (hB : MeasurableSet B) (hBpos : 0 < μ.real B)
    (hCK : CommonKnowledgeOn G₁ G₂
      ({ω | (μ[C.indicator (fun _ ↦ (1 : ℝ)) | G₁]) ω ∈ Set.Icc a₁ b₁} ∩
       {ω | (μ[C.indicator (fun _ ↦ (1 : ℝ)) | G₂]) ω ∈ Set.Icc a₂ b₂}) B) :
    (Set.Icc a₁ b₁ ∩ Set.Icc a₂ b₂).Nonempty ∧
    (∀ ω ∈ ({ω | (μ[C.indicator (fun _ ↦ (1 : ℝ)) | G₁]) ω ∈ Set.Icc a₁ b₁} ∩
      {ω | (μ[C.indicator (fun _ ↦ (1 : ℝ)) | G₂]) ω ∈ Set.Icc a₂ b₂}),
      |(μ[C.indicator (fun _ ↦ (1 : ℝ)) | G₁]) ω -
       (μ[C.indicator (fun _ ↦ (1 : ℝ)) | G₂]) ω| ≤ b₁ - a₁ + b₂ - a₂) ∧
    (∀ ω ∈ ({ω | (μ[C.indicator (fun _ ↦ (1 : ℝ)) | G₁]) ω ∈ Set.Icc a₁ b₁} ∩
      {ω | (μ[C.indicator (fun _ ↦ (1 : ℝ)) | G₂]) ω ∈ Set.Icc a₂ b₂}),
      |(μ[C.indicator (fun _ ↦ (1 : ℝ)) | G₁]) ω -
       (μ[C.indicator (fun _ ↦ (1 : ℝ)) | G₂]) ω| ≤ b₁ - a₁ + b₂ + a₂) := by
  have hNCK : NearCommonKnowledgeOn μ G₁ G₂ 0 0
      ({ω | (μ[C.indicator (fun _ ↦ (1 : ℝ)) | G₁]) ω ∈ Set.Icc a₁ b₁} ∩
       {ω | (μ[C.indicator (fun _ ↦ (1 : ℝ)) | G₂]) ω ∈ Set.Icc a₂ b₂}) B :=
    nearCommonKnowledgeOn_zero_of_commonKnowledgeOn μ hCK
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨⟨q₁, hq₁, q₂, hq₂, hq_abs, _⟩, hdiff⟩ :=
    theo_aumann_for_delta_eps_ck_schwach hG₁ hG₂ hC ha₁ hb₁ ha₂ hb₂ hB hBpos
      h0_mem h0_mem (by norm_num) hNCK
  have hq_eq : q₁ = q₂ := by
    have h0 : (2 * (0 : ℝ) + 0) / (1 + 0) = 0 := by norm_num
    rw [h0] at hq_abs
    exact sub_eq_zero.1 (abs_nonpos_iff.1 hq_abs)
  refine ⟨⟨q₁, hq₁, hq_eq ▸ hq₂⟩, fun ω hω ↦ ?_, fun ω hω ↦ ?_⟩
  · have h := hdiff ω hω
    linarith
  · have h := hdiff ω hω
    linarith [ha₂.1]

/-- Classical Aumann agreement theorem on an event $B$: if the posteriors
$\mu[\mathbf{1}_A \mid G_1] = q_1$ and $\mu[\mathbf{1}_A \mid G_2] = q_2$ are common knowledge on
$B$ with $\mu_{\mathrm{real}}(B) > 0$, then $q_1 = q_2$ (Theorem `theo:Aumann`). -/
theorem theo_aumann {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀)
    {A : Set Ω} (hA : MeasurableSet A) {q₁ q₂ : ℝ}
    (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1)
    {B : Set Ω} (hB : MeasurableSet B) (hBpos : 0 < μ.real B)
    (hCK : CommonKnowledgeOn G₁ G₂
      ({ω | (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G₁]) ω = q₁} ∩
       {ω | (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G₂]) ω = q₂}) B) :
    q₁ = q₂ := by
  have h1 : ∀ x : ℝ, (x ∈ Set.Icc q₁ q₁) ↔ x = q₁ :=
    fun x ↦ ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩
  have h2 : ∀ x : ℝ, (x ∈ Set.Icc q₂ q₂) ↔ x = q₂ :=
    fun x ↦ ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩
  have hCK' : CommonKnowledgeOn G₁ G₂
      ({ω | (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G₁]) ω ∈ Set.Icc q₁ q₁} ∩
       {ω | (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G₂]) ω ∈ Set.Icc q₂ q₂}) B := by
    simpa only [h1, h2] using hCK
  obtain ⟨⟨q, hq_mem1, hq_mem2⟩, _⟩ :=
    cor_aumann_common_knowledge_intervals hG₁ hG₂ hA hq₁ hq₁ hq₂ hq₂ hB hBpos hCK'
  exact ((h1 q).1 hq_mem1).symm.trans ((h2 q).1 hq_mem2)

end QuantitativeAgreement

/-!
### Section 3.3: Conversion Between $(\delta, \varepsilon)$-Common Knowledge and Weak Common
$p$-Belief
-/

section WeakCommonBeliefConversion

private theorem cond_prob_inter_ge_of_nearMem {a b₁ b₂ δ : ℝ}
    (_ha : 0 ≤ a) (hb₁ : 0 ≤ b₁) (_hb₂ : 0 ≤ b₂)
    (hab : a + b₁ ≤ δ) (hb₂δ : b₂ ≤ δ) (hδ3 : δ ≤ 1 / 3) :
    (1 - δ) / (1 + δ) ≤ (1 - b₁ - b₂) / (1 + a - b₁) := by
  have h1δ_pos : 0 < 1 + δ := by linarith
  have h1ab_pos : 0 < 1 + a - b₁ := by linarith
  rw [div_le_div_iff₀ h1δ_pos h1ab_pos]
  have h_id :
      (1 - b₁ - b₂) * (1 + δ) - (1 - δ) * (1 + a - b₁) =
        (δ - a - b₁) * (1 - δ) + (δ - b₂) * (1 + δ) + b₁ * (1 - 3 * δ) := by
    ring
  have h_nonneg :
      0 ≤ (δ - a - b₁) * (1 - δ) + (δ - b₂) * (1 + δ) + b₁ * (1 - 3 * δ) :=
    add_nonneg
      (add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (by linarith) h1δ_pos.le))
      (mul_nonneg hb₁ (by linarith))
  linarith

private theorem cond_prob_target_ge_of_nearMem {a b δ ε : ℝ}
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ δ) (hδ3 : δ ≤ 1 / 3) (h2εδ : 2 * ε + δ ≤ 1) :
    (1 - ε) / (1 + δ) ≤ (1 - b - ε) / (1 + a - b) := by
  have h1δ_pos : 0 < 1 + δ := by linarith
  have h1ab_pos : 0 < 1 + a - b := by linarith
  rw [div_le_div_iff₀ h1δ_pos h1ab_pos]
  have h_id :
      (1 - b - ε) * (1 + δ) - (1 - ε) * (1 + a - b) =
        (δ - a - b) * (1 - ε) + b * (1 - δ - 2 * ε) := by
    ring
  have h1ε : 0 ≤ 1 - ε := by linarith
  have h_nonneg : 0 ≤ (δ - a - b) * (1 - ε) + b * (1 - δ - 2 * ε) :=
    add_nonneg (mul_nonneg (by linarith) h1ε) (mul_nonneg hb (by linarith))
  linarith

/-- Conversion from $(\delta, \varepsilon)$-common knowledge on $B$ (with $B_i \in G_i$ witnessing
$\mu_{\mathrm{real}}(B \triangle B_i) \le \mu_{\mathrm{real}}(B)\,\delta$) to weak common
$\frac{1 - \max(\delta, \varepsilon)}{1 + \delta}$-belief on $B_1 \cap B_2$
(Proposition `lemma:delta_to_p`). -/
theorem prop_delta_to_p {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀)
    {A B B₁ B₂ : Set Ω} (_hA : MeasurableSet A) (hB : MeasurableSet B) (hBpos : 0 < μ.real B)
    (hB₁ : MeasurableSet[G₁] B₁) (hB₂ : MeasurableSet[G₂] B₂)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (_hε : 0 ≤ ε) (hδ3 : δ ≤ 1 / 3) (h2εδ : 2 * ε + δ ≤ 1)
    (hNCK : NearCommonKnowledgeOn μ G₁ G₂ δ ε A B)
    (hBB₁ : μ.real (B ∆ B₁) ≤ μ.real B * δ) (hBB₂ : μ.real (B ∆ B₂) ≤ μ.real B * δ) :
    WeakCommonBeliefOn μ G₁ G₂ ((1 - max δ ε) / (1 + δ)) A (B₁ ∩ B₂) := by
  have hB₁m : MeasurableSet B₁ := hG₁ B₁ hB₁
  have hB₂m : MeasurableSet B₂ := hG₂ B₂ hB₂
  have hBA : μ.real (B \ A) ≤ μ.real B * ε := hNCK.2.2
  let a₁ : ℝ := μ.real (B₁ \ B) / μ.real B
  let b₁ : ℝ := μ.real (B \ B₁) / μ.real B
  let a₂ : ℝ := μ.real (B₂ \ B) / μ.real B
  let b₂ : ℝ := μ.real (B \ B₂) / μ.real B
  have ha₁_nn : 0 ≤ a₁ := div_nonneg ENNReal.toReal_nonneg hBpos.le
  have hb₁_nn : 0 ≤ b₁ := div_nonneg ENNReal.toReal_nonneg hBpos.le
  have ha₂_nn : 0 ≤ a₂ := div_nonneg ENNReal.toReal_nonneg hBpos.le
  have hb₂_nn : 0 ≤ b₂ := div_nonneg ENNReal.toReal_nonneg hBpos.le
  have hBB₁_split : μ.real (B ∆ B₁) = μ.real (B \ B₁) + μ.real (B₁ \ B) := by
    rw [symmDiff_def]
    exact measureReal_union disjoint_sdiff_sdiff (hB₁m.diff hB)
  have hBB₂_split : μ.real (B ∆ B₂) = μ.real (B \ B₂) + μ.real (B₂ \ B) := by
    rw [symmDiff_def]
    exact measureReal_union disjoint_sdiff_sdiff (hB₂m.diff hB)
  have hab₁ : a₁ + b₁ ≤ δ := by
    dsimp only [a₁, b₁]
    rw [← add_div, div_le_iff₀ hBpos, add_comm, ← hBB₁_split, mul_comm]
    exact hBB₁
  have hab₂ : a₂ + b₂ ≤ δ := by
    dsimp only [a₂, b₂]
    rw [← add_div, div_le_iff₀ hBpos, add_comm, ← hBB₂_split, mul_comm]
    exact hBB₂
  have hB₁_eq : μ.real B₁ = μ.real B * (1 + a₁ - b₁) := by
    have h1 : μ.real B₁ = μ.real (B₁ ∩ B) + μ.real (B₁ \ B) :=
      (measureReal_inter_add_sdiff (s := B₁) hB).symm
    have h2 : μ.real B = μ.real (B ∩ B₁) + μ.real (B \ B₁) :=
      (measureReal_inter_add_sdiff (s := B) hB₁m).symm
    rw [inter_comm B₁ B] at h1
    have h_d1 : μ.real (B₁ \ B) = a₁ * μ.real B := (div_mul_cancel₀ _ hBpos.ne').symm
    have h_d2 : μ.real (B \ B₁) = b₁ * μ.real B := (div_mul_cancel₀ _ hBpos.ne').symm
    linarith
  have hB₂_eq : μ.real B₂ = μ.real B * (1 + a₂ - b₂) := by
    have h1 : μ.real B₂ = μ.real (B₂ ∩ B) + μ.real (B₂ \ B) :=
      (measureReal_inter_add_sdiff (s := B₂) hB).symm
    have h2 : μ.real B = μ.real (B ∩ B₂) + μ.real (B \ B₂) :=
      (measureReal_inter_add_sdiff (s := B) hB₂m).symm
    rw [inter_comm B₂ B] at h1
    have h_d1 : μ.real (B₂ \ B) = a₂ * μ.real B := (div_mul_cancel₀ _ hBpos.ne').symm
    have h_d2 : μ.real (B \ B₂) = b₂ * μ.real B := (div_mul_cancel₀ _ hBpos.ne').symm
    linarith
  have hB₁pos : 0 < μ.real B₁ := by
    rw [hB₁_eq]
    exact mul_pos hBpos (by linarith)
  have hB₂pos : 0 < μ.real B₂ := by
    rw [hB₂_eq]
    exact mul_pos hBpos (by linarith)
  have hB₁B₂_lower : μ.real B * (1 - b₁ - b₂) ≤ μ.real (B₁ ∩ B₂) := by
    have h_le : μ.real B ≤ μ.real (B₁ ∩ B₂) + μ.real (B \ B₁) + μ.real (B \ B₂) := by
      refine measureReal_sub_union_three μ B (B₁ ∩ B₂) (B \ B₁) (B \ B₂) fun ω hω ↦ ?_
      by_cases h1 : ω ∈ B₁
      · by_cases h2 : ω ∈ B₂
        · exact Or.inl (Or.inl ⟨h1, h2⟩)
        · exact Or.inr ⟨hω, h2⟩
      · exact Or.inl (Or.inr ⟨hω, h1⟩)
    have h_d1 : μ.real (B \ B₁) = b₁ * μ.real B := (div_mul_cancel₀ _ hBpos.ne').symm
    have h_d2 : μ.real (B \ B₂) = b₂ * μ.real B := (div_mul_cancel₀ _ hBpos.ne').symm
    linarith
  have h12 : (1 - δ) / (1 + δ) ≤ (μ[|B₁]).real B₂ := by
    have h1ab_pos : 0 < 1 + a₁ - b₁ := by linarith
    have h_step : (1 - b₁ - b₂) / (1 + a₁ - b₁) ≤ (μ[|B₁]).real B₂ := by
      rw [cond_real_eq μ hB₁m B₂, div_le_div_iff₀ h1ab_pos hB₁pos, hB₁_eq]
      have h_eq : (1 - b₁ - b₂) * (μ.real B * (1 + a₁ - b₁)) =
          μ.real B * (1 - b₁ - b₂) * (1 + a₁ - b₁) := by ring
      rw [h_eq]
      exact mul_le_mul_of_nonneg_right hB₁B₂_lower h1ab_pos.le
    exact (cond_prob_inter_ge_of_nearMem ha₁_nn hb₁_nn hb₂_nn hab₁ (by linarith) hδ3).trans h_step
  have h21 : (1 - δ) / (1 + δ) ≤ (μ[|B₂]).real B₁ := by
    have h1ab_pos : 0 < 1 + a₂ - b₂ := by linarith
    have h_step : (1 - b₂ - b₁) / (1 + a₂ - b₂) ≤ (μ[|B₂]).real B₁ := by
      rw [cond_real_eq μ hB₂m B₁, inter_comm B₂ B₁, div_le_div_iff₀ h1ab_pos hB₂pos, hB₂_eq]
      have h_eq : (1 - b₂ - b₁) * (μ.real B * (1 + a₂ - b₂)) =
          μ.real B * (1 - b₁ - b₂) * (1 + a₂ - b₂) := by ring
      rw [h_eq]
      exact mul_le_mul_of_nonneg_right hB₁B₂_lower h1ab_pos.le
    exact (cond_prob_inter_ge_of_nearMem ha₂_nn hb₂_nn hb₁_nn hab₂ (by linarith) hδ3).trans h_step
  have h1A : (1 - ε) / (1 + δ) ≤ (μ[|B₁]).real A := by
    have hB₁A_lower : μ.real B * (1 - b₁ - ε) ≤ μ.real (B₁ ∩ A) := by
      have h_le : μ.real B ≤ μ.real (B₁ ∩ A) + μ.real (B \ B₁) + μ.real (B \ A) := by
        refine measureReal_sub_union_three μ B (B₁ ∩ A) (B \ B₁) (B \ A) fun ω hω ↦ ?_
        by_cases h1 : ω ∈ B₁
        · by_cases h2 : ω ∈ A
          · exact Or.inl (Or.inl ⟨h1, h2⟩)
          · exact Or.inr ⟨hω, h2⟩
        · exact Or.inl (Or.inr ⟨hω, h1⟩)
      have h_d1 : μ.real (B \ B₁) = b₁ * μ.real B := (div_mul_cancel₀ _ hBpos.ne').symm
      linarith
    have h1ab_pos : 0 < 1 + a₁ - b₁ := by linarith
    have h_step : (1 - b₁ - ε) / (1 + a₁ - b₁) ≤ (μ[|B₁]).real A := by
      rw [cond_real_eq μ hB₁m A, div_le_div_iff₀ h1ab_pos hB₁pos, hB₁_eq]
      have h_eq : (1 - b₁ - ε) * (μ.real B * (1 + a₁ - b₁)) =
          μ.real B * (1 - b₁ - ε) * (1 + a₁ - b₁) := by ring
      rw [h_eq]
      exact mul_le_mul_of_nonneg_right hB₁A_lower h1ab_pos.le
    exact (cond_prob_target_ge_of_nearMem ha₁_nn hb₁_nn hab₁ hδ3 h2εδ).trans h_step
  have h2A : (1 - ε) / (1 + δ) ≤ (μ[|B₂]).real A := by
    have hB₂A_lower : μ.real B * (1 - b₂ - ε) ≤ μ.real (B₂ ∩ A) := by
      have h_le : μ.real B ≤ μ.real (B₂ ∩ A) + μ.real (B \ B₂) + μ.real (B \ A) := by
        refine measureReal_sub_union_three μ B (B₂ ∩ A) (B \ B₂) (B \ A) fun ω hω ↦ ?_
        by_cases h1 : ω ∈ B₂
        · by_cases h2 : ω ∈ A
          · exact Or.inl (Or.inl ⟨h1, h2⟩)
          · exact Or.inr ⟨hω, h2⟩
        · exact Or.inl (Or.inr ⟨hω, h1⟩)
      have h_d2 : μ.real (B \ B₂) = b₂ * μ.real B := (div_mul_cancel₀ _ hBpos.ne').symm
      linarith
    have h1ab_pos : 0 < 1 + a₂ - b₂ := by linarith
    have h_step : (1 - b₂ - ε) / (1 + a₂ - b₂) ≤ (μ[|B₂]).real A := by
      rw [cond_real_eq μ hB₂m A, div_le_div_iff₀ h1ab_pos hB₂pos, hB₂_eq]
      have h_eq : (1 - b₂ - ε) * (μ.real B * (1 + a₂ - b₂)) =
          μ.real B * (1 - b₂ - ε) * (1 + a₂ - b₂) := by ring
      rw [h_eq]
      exact mul_le_mul_of_nonneg_right hB₂A_lower h1ab_pos.le
    exact (cond_prob_target_ge_of_nearMem ha₂_nn hb₂_nn hab₂ hδ3 h2εδ).trans h_step
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hp_le_δ : (1 - max δ ε) / (1 + δ) ≤ (1 - δ) / (1 + δ) :=
    div_le_div_of_nonneg_right (by linarith [le_max_left δ ε]) h1δ_pos.le
  have hp_le_ε : (1 - max δ ε) / (1 + δ) ≤ (1 - ε) / (1 + δ) :=
    div_le_div_of_nonneg_right (by linarith [le_max_right δ ε]) h1δ_pos.le
  exact ⟨B₁, B₂, hB₁, hB₂, rfl,
    hp_le_δ.trans h12, hp_le_δ.trans h21, hp_le_ε.trans h1A, hp_le_ε.trans h2A⟩

/-- Conversion from weak common $p$-belief on $B_1 \cap B_2$ ($0 < p \le 1$) to
$(\frac{1 - p}{p}, \frac{1 - p}{p})$-common knowledge on $B_1 \cap B_2$
(Proposition `lemma:p_to_delta`). -/
theorem prop_p_to_delta {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀)
    {A B₁ B₂ : Set Ω} (hA : MeasurableSet A)
    (_hB₁ : MeasurableSet[G₁] B₁) (_hB₂ : MeasurableSet[G₂] B₂)
    (hBpos : 0 < μ.real (B₁ ∩ B₂)) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hWCB : WeakCommonBeliefOn μ G₁ G₂ p A (B₁ ∩ B₂)) :
    NearCommonKnowledgeOn μ G₁ G₂ ((1 - p) / p) ((1 - p) / p) A (B₁ ∩ B₂) := by
  let B : Set Ω := B₁ ∩ B₂
  obtain ⟨B₁', B₂', hB₁', hB₂', hBeq, h12, h21, h1A, _h2A⟩ := hWCB
  have hB₁'m : MeasurableSet B₁' := hG₁ B₁' hB₁'
  have hB₂'m : MeasurableSet B₂' := hG₂ B₂' hB₂'
  have hBm : MeasurableSet B := by
    dsimp only [B]
    rw [hBeq]
    exact hB₁'m.inter hB₂'m
  have hB_sub1 : B ⊆ B₁' := by
    dsimp only [B]
    rw [hBeq]
    exact inter_subset_left
  have hB_sub2 : B ⊆ B₂' := by
    dsimp only [B]
    rw [hBeq]
    exact inter_subset_right
  have hB₁'pos : 0 < μ.real B₁' :=
    lt_of_lt_of_le hBpos (measureReal_mono hB_sub1 (measure_ne_top μ B₁'))
  have hB₂'pos : 0 < μ.real B₂' :=
    lt_of_lt_of_le hBpos (measureReal_mono hB_sub2 (measure_ne_top μ B₂'))
  have hB₁'_le : μ.real B₁' ≤ μ.real B / p := by
    have hcond : (μ[|B₁']).real B₂' = μ.real B / μ.real B₁' := by
      rw [cond_real_eq μ hB₁'m B₂', ← hBeq]
    rw [hcond, le_div_iff₀ hB₁'pos] at h12
    exact (le_div_iff₀ hp0).2 (by linarith)
  have hB₂'_le : μ.real B₂' ≤ μ.real B / p := by
    have hcond : (μ[|B₂']).real B₁' = μ.real B / μ.real B₂' := by
      rw [cond_real_eq μ hB₂'m B₁', inter_comm B₂' B₁', ← hBeq]
    rw [hcond, le_div_iff₀ hB₂'pos] at h21
    exact (le_div_iff₀ hp0).2 (by linarith)
  have hmem1 : NearMem μ G₁ ((1 - p) / p) B := by
    refine ⟨B₁', hB₁', ?_⟩
    have hsymm : B ∆ B₁' = B₁' \ B := by
      ext ω
      simp only [Set.mem_symmDiff, Set.mem_sdiff]
      refine ⟨?_, fun h ↦ Or.inr h⟩
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact absurd (hB_sub1 h1) h2
      · exact ⟨h1, h2⟩
    rw [hsymm, measureReal_sdiff hB_sub1 hBm (measure_ne_top μ B₁')]
    have h_eq : μ.real B / p - μ.real B = μ.real B * ((1 - p) / p) := by
      field_simp [hp0.ne']
    linarith
  have hmem2 : NearMem μ G₂ ((1 - p) / p) B := by
    refine ⟨B₂', hB₂', ?_⟩
    have hsymm : B ∆ B₂' = B₂' \ B := by
      ext ω
      simp only [Set.mem_symmDiff, Set.mem_sdiff]
      refine ⟨?_, fun h ↦ Or.inr h⟩
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact absurd (hB_sub2 h1) h2
      · exact ⟨h1, h2⟩
    rw [hsymm, measureReal_sdiff hB_sub2 hBm (measure_ne_top μ B₂')]
    have h_eq : μ.real B / p - μ.real B = μ.real B * ((1 - p) / p) := by
      field_simp [hp0.ne']
    linarith
  have hsub : NearSubset μ ((1 - p) / p) B A := by
    rw [nearSubset_iff]
    have hcond : (μ[|B₁']).real A = μ.real (B₁' ∩ A) / μ.real B₁' := cond_real_eq μ hB₁'m A
    rw [hcond, le_div_iff₀ hB₁'pos] at h1A
    have h_inter_eq : μ.real B₁' = μ.real (B₁' ∩ A) + μ.real (B₁' \ A) :=
      (measureReal_inter_add_sdiff (s := B₁') hA).symm
    have h_le1 : μ.real (B \ A) ≤ μ.real (B₁' \ A) :=
      measureReal_mono (Set.sdiff_subset_sdiff_left hB_sub1) (measure_ne_top μ (B₁' \ A))
    have h_le2 : μ.real (B₁' \ A) ≤ μ.real B₁' * (1 - p) := by linarith
    have h_le3 : μ.real B₁' * (1 - p) ≤ (μ.real B / p) * (1 - p) :=
      mul_le_mul_of_nonneg_right hB₁'_le (by linarith)
    have h_eq : (μ.real B / p) * (1 - p) = μ.real B * ((1 - p) / p) := by
      field_simp [hp0.ne']
    linarith
  exact ⟨hmem1, hmem2, hsub⟩

end WeakCommonBeliefConversion

end Papers.arxiv_2606_11902
