module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reznichenko E. A., Sadovnichiy Yu., "A New
   Approach to Universal Measurability", arXiv:2609.14414, https://arxiv.org/abs/2609.14414.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14414.WeakLocallyConvex
public import Papers.arxiv_2609_14414.MeasureProperties
public import PaperLib.Topology.Compactness.Pseudocompact

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UrysohnsLemma

/-!
# Main Alternating Measure Equivalence and Pushforward Theorem

This module formalizes Theorem `t:main:1` (`gums-en-corrected.tex` §1.4, §4, `arXiv:2609.14414v2`)
and the pushforward results into separable metrizable spaces:

1. **Theorem `t:main:1` equivalences `(i)`--`(iv)`**: under $M_p(X) \subseteq M_q(X)$, universal
   $M_{[p,q]}$-measurability, universal $M^*_{[p,q]}$-measurability, $G_\delta$-density of $M_p(X)$
   in $M_q(X)$, and sequential matching on $C(\beta X, \mathbb{R})$ are equivalent
   (`tfae_universallyM_pq_measurable`), and $G_\delta$-density of $M_\sigma(X)$ in $M_a(X)$
   implies pseudocompactness (`gDeltaDense_sigma_a_implies_isPseudocompact`).
2. **Pushforward into separable metrizable spaces (`About this version` `(a)`)**: under
   $M_p(X) \subseteq M_q(X)$, $G_\delta$-density of $M_p(X)$ in $M_q(X)$ implies both the
   inclusion `M(β f)(M_q(X)) ⊆ M_p(Y)` (`universallyM_pq_measurable_implies_pushforward`) and the
   exact image equality `M(β f)(M_p(X)) = M(β f)(M_q(X))`
   (`image_measureDualMap_stoneCechMap_eq_of_gDeltaDenseIn`) for every continuous surjection
   `f : C(X, Y)` onto a separable metrizable space `Y`.

All results depend only on standard Lean axioms.

## Source correspondence

- `gums-en-corrected.tex` (§1.4 `L731-743`, §4 `L958-967`,
  `About this version` `(a)` `L979`, `arXiv:2609.14414v2`):
  - Theorem  (`(i)`--`(iv)`): `tfae_universallyM_pq_measurable`,
    `gDeltaDense_sigma_a_implies_isPseudocompact`.
  - `About this version` `(a)` (`L979`): `universallyM_pq_measurable_implies_pushforward`,
    `image_measureDualMap_stoneCechMap_eq_of_gDeltaDenseIn`.
-/

public section

namespace Papers.arxiv_2609_14414

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-! ### 1. Topological bridges and Theorem `t:main:1` equivalences `(i)`--`(iv)` -/

section MainEquivalences

private lemma mem_measureSpace_P_iff {k : MeasureClass} {X : Type*} [TopologicalSpace X]
    {μ : MeasureDual (StoneCech X)} :
    μ ∈ measureSpace .P k X ↔ μ ∈ isMeasureClass k X ∧ μ ∈ probMeasures (StoneCech X) := by
  rw [measureSpace_P]; rfl

private lemma homeomorph_isGδDense_image_iff {Z W : Type*} [TopologicalSpace Z]
    [TopologicalSpace W] (e : Z ≃ₜ W) {A : Set Z} : IsGδDense (e '' A) ↔ IsGδDense A := by
  rw [isGδDense_iff, isGδDense_iff]
  refine ⟨fun h G hG hGne ↦ ?_, fun h G hG hGne ↦ ?_⟩
  · obtain ⟨_, ⟨z, hzA, rfl⟩, hyG⟩ := h (e.symm ⁻¹' G) (hG.preimage e.symm.continuous)
      (let ⟨z, hz⟩ := hGne; ⟨e z, by simpa using hz⟩)
    exact ⟨z, hzA, by simpa using hyG⟩
  · obtain ⟨z, hzA, hzG⟩ := h (e ⁻¹' G) (hG.preimage e.continuous)
      (let ⟨w, hw⟩ := hGne; ⟨e.symm w, by simpa using hw⟩)
    exact ⟨e z, mem_image_of_mem e hzA, hzG⟩

private lemma dense_image_homeomorph_iff {Z W : Type*} [TopologicalSpace Z]
    [TopologicalSpace W] (e : Z ≃ₜ W) {A : Set Z} : Dense (e '' A) ↔ Dense A := by
  rw [dense_iff_closure_eq, dense_iff_closure_eq, ← e.image_closure]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, image_univ, e.range_coe]⟩
  ext z; obtain ⟨w, hw, hwe⟩ : e z ∈ e '' closure A := h ▸ mem_univ (e z)
  exact ⟨fun _ ↦ mem_univ z, fun _ ↦ (e.injective hwe) ▸ hw⟩

private lemma setCongr_preimage_image {Z : Type*} [TopologicalSpace Z] {A S₁ S₂ : Set Z}
    (h : S₁ = S₂) :
    (Homeomorph.setCongr h) '' ((Subtype.val : S₁ → Z) ⁻¹' A) = (Subtype.val : S₂ → Z) ⁻¹' A := by
  ext ⟨z, hz⟩; simp only [mem_image, mem_preimage, Subtype.exists]
  exact ⟨fun ⟨w, _, hwA, hweq⟩ ↦ by cases congrArg Subtype.val hweq; exact hwA,
    fun hzA ↦ ⟨z, h.symm ▸ hz, hzA, rfl⟩⟩

private lemma separatingDual_continuousMap_compact (K : Type*) [TopologicalSpace K] :
    SeparatingDual ℝ C(K, ℝ) :=
  ⟨fun f hne ↦ by
    have hpt : ∃ x : K, f x ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (ContinuousMap.ext hall)
    obtain ⟨x, hx⟩ := hpt
    exact ⟨measureDualToStrong K (diracDual K x), fun heq ↦
      hx (by simpa [measureDualToStrong_apply, diracDual_apply] using heq)⟩⟩

private lemma isGδ_eq_eval_seq {K : Type*} [TopologicalSpace K] {S : Set (MeasureDual K)}
    (μ : S) (h : ℕ → C(K, ℝ)) : IsGδ {ν : S | ∀ n : ℕ, ν.1 (h n) = μ.1 (h n)} := by
  rw [show {ν : S | ∀ n : ℕ, ν.1 (h n) = μ.1 (h n)} =
      ⋂ n : ℕ, (fun ν : S ↦ ν.1 (h n)) ⁻¹' {μ.1 (h n)} from by ext ν; simp]
  exact IsGδ.iInter fun n ↦ isClosed_singleton.isGδ.preimage
    ((WeakDual.eval_continuous (𝕜 := ℝ) (h n)).comp continuous_subtype_val)

private lemma exists_seq_subset_open_weakDual {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E]
    {S : Set (WeakDual ℝ E)} {G : Set S} (hG : IsGδ G) (μ : S) (hμG : μ ∈ G) :
    ∃ h : ℕ → E, ∀ ν : S, (∀ n : ℕ, ν.1 (h n) = μ.1 (h n)) → ν ∈ G := by
  classical
  obtain ⟨U, hUo, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hG
  have hemb : Topology.IsEmbedding (fun (ν : WeakDual ℝ E) (f : E) ↦ ν f) :=
    WeakBilin.isEmbedding ContinuousLinearMap.coe_injective
  have hstep : ∀ m : ℕ, ∃ F : Finset E, ∃ u : E → Set ℝ,
      (∀ f ∈ F, IsOpen (u f) ∧ μ.1 f ∈ u f) ∧
      ∀ ν : S, (∀ f ∈ F, ν.1 f ∈ u f) → ν ∈ U m := fun m ↦ by
    obtain ⟨W, hWo, hWU⟩ := isOpen_induced_iff.mp (hUo m)
    obtain ⟨V, hVo, hVW⟩ := hemb.isInducing.isOpen_iff.mp hWo
    have hμV : (fun f : E ↦ μ.1 f) ∈ V := by
      change μ.1 ∈ (fun (ν : WeakDual ℝ E) (f : E) ↦ ν f) ⁻¹' V; rw [hVW]
      change μ ∈ Subtype.val ⁻¹' W; rw [hWU]; exact mem_iInter.mp hμG m
    obtain ⟨F, u, hFu, hsub⟩ := isOpen_pi_iff.mp hVo (fun f ↦ μ.1 f) hμV
    refine ⟨F, u, hFu, fun ν hν ↦ ?_⟩
    have hνW : ν.1 ∈ W := by rw [← hVW]; exact hsub hν
    rw [← hWU]; exact hνW
  choose F u hFu hFU using hstep
  let T : Set E := ⋃ m : ℕ, (F m : Set E)
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · refine ⟨fun _ ↦ 0, fun ν _ ↦ mem_iInter.mpr fun m ↦ hFU m ν fun f hf ↦ ?_⟩
    exfalso; have hfT : f ∈ T := mem_iUnion.mpr ⟨m, hf⟩; rw [hTe] at hfT; exact hfT
  · obtain ⟨h, hh⟩ := (countable_iUnion fun m ↦ (F m).countable_toSet).exists_eq_range hTne
    refine ⟨h, fun ν hν ↦ mem_iInter.mpr fun m ↦ hFU m ν fun f hf ↦ ?_⟩
    obtain ⟨n, rfl⟩ : f ∈ Set.range h := hh ▸ mem_iUnion.mpr ⟨m, hf⟩
    rw [hν n]; exact (hFu m (h n) hf).2

/-- Theorem `t:main:1` (`gums-en-corrected.tex:731-743, 958-967`): under the inclusion
$M_p(X) \subseteq M_q(X)$, universal $M_{[p,q]}$-measurability, universal
$M^*_{[p,q]}$-measurability, $G_\delta$-density of $M_p(X)$ in $M_q(X)$, and sequential matching
on $C(\beta X, \mathbb{R})$ are equivalent. -/
theorem tfae_universallyM_pq_measurable {p q : MeasureClass} {X : Type*}
    [TopologicalSpace X] (hpq : isMeasureClass p X ⊆ isMeasureClass q X) :
    List.TFAE
      [IsUniversallyQPQMeasurable .M p q X,
       IsUniversallyQPQStarMeasurable .M p q X,
       IsGδDenseIn (measureSpace .M p X) (measureSpace .M q X),
       ∀ μ ∈ isMeasureClass q X, ∀ h : ℕ → C(StoneCech X, ℝ),
         ∃ ν ∈ isMeasureClass p X, ∀ n : ℕ, ν (h n) = μ (h n)] := by
  have hsep : SeparatingDual ℝ C(StoneCech X, ℝ) :=
    separatingDual_continuousMap_compact (StoneCech X)
  have hS_dense : Dense (measureClassSubmodule q X : Set (MeasureDual (StoneCech X))) :=
    dense_measureClassSubmodule q X
  have hS_eq : (measureClassSubmodule q X : Set (MeasureDual (StoneCech X))) =
      measureSpace .M q X := (coe_measureClassSubmodule q X).trans (measureSpace_M q X).symm
  let e : ↥(measureClassSubmodule q X) ≃ₜ ↥(measureSpace .M q X) := Homeomorph.setCongr hS_eq
  let A₀ : Set ↥(measureClassSubmodule q X) :=
    (Subtype.val : measureClassSubmodule q X → MeasureDual (StoneCech X)) ⁻¹' measureSpace .M p X
  have hA₀_img : e '' A₀ =
      (Subtype.val : measureSpace .M q X → MeasureDual (StoneCech X)) ⁻¹' measureSpace .M p X :=
    setCongr_preimage_image hS_eq
  have hA₀_dense : Dense A₀ := by
    rw [← dense_image_homeomorph_iff e, hA₀_img]; exact dense_measureSpace_M p q X
  have htfae_wk := tfae_dense_in_dense_submodule_weakDual hS_dense hA₀_dense
  have hsub_M : measureSpace .M p X ⊆ measureSpace .M q X := by
    simpa only [measureSpace_M] using hpq
  tfae_have 1 ↔ 2 := by
    rw [isUniversallyQPQMeasurable_iff, isUniversallyQPQStarMeasurable_iff, isCEmbeddedIn_iff,
      isCStarEmbeddedIn_iff, ← hA₀_img, Homeomorph.isCEmbedded_image_iff e,
      Homeomorph.isCStarEmbedded_image_iff e]
    exact ⟨fun h ↦ ⟨h.1, (htfae_wk.out 2 1).mp h.2⟩, fun h ↦ ⟨h.1, (htfae_wk.out 1 2).mp h.2⟩⟩
  tfae_have 2 ↔ 3 := by
    rw [isUniversallyQPQStarMeasurable_iff, isGδDenseIn_iff, isCStarEmbeddedIn_iff, ← hA₀_img,
      Homeomorph.isCStarEmbedded_image_iff e, homeomorph_isGδDense_image_iff e]
    exact ⟨fun h ↦ ⟨h.1, (htfae_wk.out 1 3).mp h.2⟩, fun h ↦ ⟨h.1, (htfae_wk.out 3 1).mp h.2⟩⟩
  tfae_have 3 → 4 := fun h3 μ hμ hseq ↦ by
    rw [isGδDenseIn_iff] at h3
    let μ' : ↥(measureSpace .M q X) := ⟨μ, (measureSpace_M q X).symm ▸ hμ⟩
    let G : Set ↥(measureSpace .M q X) := {ν | ∀ n : ℕ, ν.1 (hseq n) = μ'.1 (hseq n)}
    obtain ⟨ν', hν'p, hν'G⟩ :=
      (isGδDense_iff.mp h3.2) G (isGδ_eq_eval_seq μ' hseq) ⟨μ', fun _ ↦ rfl⟩
    exact ⟨ν'.1, (measureSpace_M p X) ▸ hν'p, hν'G⟩
  tfae_have 4 → 3 := fun h4 ↦ by
    rw [isGδDenseIn_iff]
    refine ⟨hsub_M, isGδDense_iff.mpr fun G hG ⟨⟨μ, hμq⟩, hμG⟩ ↦ ?_⟩
    obtain ⟨hseq, hhseq⟩ := exists_seq_subset_open_weakDual hG ⟨μ, hμq⟩ hμG
    obtain ⟨ν, hνp, hνeq⟩ := h4 μ ((measureSpace_M q X) ▸ hμq) hseq
    have hνq : ν ∈ measureSpace .M q X := hsub_M ((measureSpace_M p X).symm ▸ hνp)
    exact ⟨⟨ν, hνq⟩, (measureSpace_M p X).symm ▸ hνp, hhseq ⟨ν, hνq⟩ hνeq⟩
  tfae_finish

private lemma isPseudocompact_of_seq_match_sigma_a {X : Type*} [TopologicalSpace X]
    (h : ∀ μ ∈ isMeasureClass .a X, ∀ seq : ℕ → C(StoneCech X, ℝ),
      ∃ ν ∈ isMeasureClass .sigma X, ∀ n : ℕ, ν (seq n) = μ (seq n)) :
    TopologicalSpace.IsPseudocompact X := by
  by_contra hnot
  rw [TopologicalSpace.isPseudocompact_iff] at hnot; push Not at hnot
  obtain ⟨φ, hφ_unb⟩ := hnot
  let ψ : X → unitInterval := fun x ↦ ⟨1 / (1 + |φ x|),
    ⟨by positivity, div_le_one_of_le₀ (by linarith [abs_nonneg (φ x)]) (by positivity)⟩⟩
  have hψ_cont : Continuous ψ := (continuous_const.div (continuous_const.add φ.continuous.abs)
    fun x ↦ (by positivity : (0 : ℝ) < 1 + |φ x|).ne').subtype_mk _
  let h₀_I : StoneCech X → unitInterval := stoneCechExtend hψ_cont
  let h₀ : C(StoneCech X, ℝ) :=
    ⟨fun z ↦ (h₀_I z : ℝ), continuous_subtype_val.comp (continuous_stoneCechExtend hψ_cont)⟩
  have h₀_unit : ∀ x : X, h₀ (stoneCechUnit x) = 1 / (1 + |φ x|) := fun x ↦
    congrArg Subtype.val (stoneCechExtend_stoneCechUnit hψ_cont x)
  have h₀_mem : ∀ z : StoneCech X, h₀ z ∈ Set.Icc (0 : ℝ) 1 := fun z ↦ (h₀_I z).2
  have hz₀_ex : ∃ z₀ : StoneCech X, h₀ z₀ = 0 := by
    suffices hmem : (0 : ℝ) ∈ Set.range h₀ from let ⟨z₀, hz₀⟩ := hmem; ⟨z₀, hz₀⟩
    rw [← (isCompact_range h₀.continuous).isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hnb : ¬ Set.range φ ⊆ Metric.closedBall (0 : ℝ) (N : ℝ) := fun hsub ↦
      hφ_unb ((Metric.isBounded_closedBall (x := (0 : ℝ)) (r := (N : ℝ))).subset hsub)
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Set.not_subset.mp hnb
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
    refine ⟨h₀ (stoneCechUnit x), mem_range_self _, ?_⟩
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (h₀_mem _).1, h₀_unit x]
    exact (one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (N : ℝ) + 1)
      (by linarith)).trans hN
  obtain ⟨z₀, hz₀⟩ := hz₀_ex
  have hKsub : h₀.zeroSet ⊆ (Set.range (stoneCechUnit : X → StoneCech X))ᶜ := by
    rintro _ hz ⟨x, rfl⟩
    have h0 : h₀ (stoneCechUnit x) = 0 := hz; rw [h₀_unit x] at h0
    exact absurd h0 (by positivity)
  let seq : ℕ → C(StoneCech X, ℝ) := fun n ↦ (1 - h₀) ^ n
  let μ : MeasureDual (StoneCech X) := diracDual (StoneCech X) z₀
  have hμ_seq : ∀ n : ℕ, μ (seq n) = 1 := fun n ↦ by
    change diracDual (StoneCech X) z₀ ((1 - h₀) ^ n) = 1; rw [diracDual_apply]; simp [hz₀]
  obtain ⟨ν, hνσ, hν_seq⟩ := h μ mem_isMeasureClass_a seq
  let : MeasurableSpace (StoneCech X) := borel _
  have : BorelSpace (StoneCech X) := ⟨rfl⟩
  have := isFiniteMeasure_measureDualPosPart (StoneCech X) ν
  have := isFiniteMeasure_measureDualNegPart (StoneCech X) ν
  have hvar0 := mem_isMeasureClass_sigma.mp hνσ h₀.zeroSet h₀.isClosed_zeroSet.isCompact
    h₀.isGδ_zeroSet hKsub
  have hpos0 : measureDualPosPart (StoneCech X) ν h₀.zeroSet = 0 :=
    nonpos_iff_eq_zero.mp (((measureDualVariation_eq_posPart_add_negPart (StoneCech X) ν).symm ▸
      Measure.le_add_right le_rfl) h₀.zeroSet |>.trans_eq hvar0)
  have hneg0 : measureDualNegPart (StoneCech X) ν h₀.zeroSet = 0 :=
    nonpos_iff_eq_zero.mp (((measureDualVariation_eq_posPart_add_negPart (StoneCech X) ν).symm ▸
      Measure.le_add_left le_rfl) h₀.zeroSet |>.trans_eq hvar0)
  have htend_part : ∀ (m : @Measure (StoneCech X) (borel _)),
      IsFiniteMeasure m → m h₀.zeroSet = 0 →
      Tendsto (fun n : ℕ ↦ ∫ z, seq n z ∂m) atTop (𝓝 0) := fun m _ hmK ↦ by
    have hae : ∀ᵐ z ∂m, z ∉ h₀.zeroSet := mem_ae_iff.mpr (by convert hmK; ext; simp)
    have ht := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (seq n).continuous.aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ ae_of_all m fun z ↦ by
        have hz01 := h₀_mem z; change ‖(1 - h₀ z) ^ n‖ ≤ 1
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (sub_nonneg.mpr hz01.2)]
        exact pow_le_one₀ (sub_nonneg.mpr hz01.2) (sub_le_self 1 hz01.1))
      (hae.mono fun z hzK ↦ by
        have hz_pos : 0 < h₀ z := lt_of_le_of_ne (h₀_mem z).1 (Ne.symm hzK)
        change Tendsto (fun n : ℕ ↦ (1 - h₀ z) ^ n) atTop (𝓝 0)
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (h₀_mem z).2) (by linarith))
    rwa [integral_zero] at ht
  have hν_tend0 : Tendsto (fun n : ℕ ↦ ν (seq n)) atTop (𝓝 0) := by
    have h_eq : (fun n : ℕ ↦ ν (seq n)) = fun n : ℕ ↦
        (∫ z, seq n z ∂measureDualPosPart (StoneCech X) ν) -
        (∫ z, seq n z ∂measureDualNegPart (StoneCech X) ν) :=
      funext fun n ↦ measureDual_apply_eq_integral (StoneCech X) ν (seq n)
    rw [h_eq]; simpa using (htend_part _ inferInstance hpos0).sub (htend_part _ inferInstance hneg0)
  have hν_tend1 : Tendsto (fun n : ℕ ↦ ν (seq n)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n ↦ (hν_seq n).trans (hμ_seq n) |>.symm
  exact zero_ne_one (tendsto_nhds_unique hν_tend0 hν_tend1)

/-- If $M_\sigma(X)$ is $G_\delta$-dense in $M_a(X)$, then $X$ is pseudocompact. -/
theorem gDeltaDense_sigma_a_implies_isPseudocompact {X : Type*} [TopologicalSpace X]
    (h : IsGδDenseIn (measureSpace .M .sigma X) (measureSpace .M .a X)) :
    TopologicalSpace.IsPseudocompact X :=
  isPseudocompact_of_seq_match_sigma_a
    (((tfae_universallyM_pq_measurable (isMeasureClass_sigma_subset_a X)).out 3 4).mp h)

end MainEquivalences

/-! ### 2. Pushforward to separable metrizable spaces (`About this version` `(a)`) -/

section PushforwardTheorem

private lemma isMeasureClass_subset_sigma_of_ne_a {p : MeasureClass} (X : Type*)
    [TopologicalSpace X] (hp : p ≠ .a) :
    isMeasureClass p X ⊆ isMeasureClass .sigma X := by
  cases p with
  | d =>
    exact (isMeasureClass_d_subset_R X).trans
      ((isMeasureClass_R_subset_tau X).trans (isMeasureClass_tau_subset_sigma X))
  | beta =>
    exact (isMeasureClass_beta_subset_R X).trans
      ((isMeasureClass_R_subset_tau X).trans (isMeasureClass_tau_subset_sigma X))
  | R => exact (isMeasureClass_R_subset_tau X).trans (isMeasureClass_tau_subset_sigma X)
  | tau => exact isMeasureClass_tau_subset_sigma X
  | sigma => exact Subset.rfl
  | a => exact False.elim (hp rfl)

private lemma isMeasureClass_sigma_eq_tau_of_lindelofSpace (Y : Type*)
    [TopologicalSpace Y] [LindelofSpace Y] :
    isMeasureClass .sigma Y = isMeasureClass .tau Y := by
  refine Subset.antisymm (fun η hη ↦ mem_isMeasureClass_tau.mpr fun K hK hKsub ↦ ?_)
    (isMeasureClass_tau_subset_sigma Y)
  have hex : ∀ y : Y, ∃ g : C(StoneCech Y, ℝ),
      g (stoneCechUnit y) = 1 ∧ (∀ z ∈ K, g z = 0) ∧ ∀ z, 0 ≤ g z ∧ g z ≤ 1 := fun y ↦ by
    obtain ⟨g, hg0, hg1, hg01⟩ := exists_continuous_zero_one_of_isClosed hK.isClosed
      isClosed_singleton (disjoint_singleton_right.mpr fun hy ↦ hKsub hy (mem_range_self y))
    exact ⟨g, hg1 (mem_singleton _), hg0, hg01⟩
  choose g hg1 hgK _ using hex
  obtain ⟨T, hT_cnt, hT_cov⟩ := isLindelof_univ.elim_countable_subcover
    (fun y ↦ {y' : Y | 0 < g y (stoneCechUnit y')})
    (fun y ↦ isOpen_lt continuous_const ((g y).continuous.comp continuous_stoneCechUnit))
    (fun y' _ ↦ mem_iUnion.mpr
      ⟨y', show 0 < g y' (stoneCechUnit y') by rw [hg1 y']; exact zero_lt_one⟩)
  let K' : Set (StoneCech Y) := ⋂ y ∈ T, (g y).zeroSet
  have hK'sub : K' ⊆ (Set.range (stoneCechUnit : Y → StoneCech Y))ᶜ := by
    rintro _ hz ⟨y', rfl⟩
    obtain ⟨y, hyT, hyU⟩ := mem_iUnion₂.mp (hT_cov (mem_univ y'))
    have h0 : g y (stoneCechUnit y') = 0 := mem_iInter₂.mp hz y hyT
    have hpos : 0 < g y (stoneCechUnit y') := hyU; linarith
  exact nonpos_iff_eq_zero.mp
    ((measure_mono (fun z hz ↦ mem_iInter₂.mpr fun y _ ↦ hgK y z hz)).trans_eq
      (mem_isMeasureClass_sigma.mp hη K'
        (isClosed_biInter fun y _ ↦ (g y).isClosed_zeroSet).isCompact
        (IsGδ.biInter hT_cnt fun y _ ↦ (g y).isGδ_zeroSet) hK'sub))

private lemma measureDualMap_eq_zero_of_isMeasureClass_tau_of_isEmbedding
    {Y K₀ : Type*} [TopologicalSpace Y] [TopologicalSpace K₀] [CompactSpace K₀] [T2Space K₀]
    {e : Y → K₀} (he : Topology.IsEmbedding e)
    (φ : C(StoneCech Y, K₀)) (hφ : ∀ y : Y, φ (stoneCechUnit y) = e y)
    {η : MeasureDual (StoneCech Y)} (hητ : η ∈ isMeasureClass .tau Y)
    (hmap0 : measureDualMap φ η = 0) : η = 0 := by
  let ηpos := posPartDual (StoneCech Y) η; let ηneg := negPartDual (StoneCech Y) η
  have hparts := (mem_isMeasureClass_iff_posPart_negPart .tau Y).mp hητ
  have hηpos_nn := posPartDual_mem_nonnegMeasures (K := StoneCech Y) η
  have hηneg_nn := negPartDual_mem_nonnegMeasures (K := StoneCech Y) η
  have hmap_eq : measureDualMap φ ηpos = measureDualMap φ ηneg := by
    rw [← sub_eq_zero, ← map_sub, posPartDual_sub_negPartDual, hmap0]
  have hone : ηpos 1 = ηneg 1 := by
    simpa [measureDualMap_apply] using DFunLike.congr_fun hmap_eq 1
  have ht : 0 ≤ ηpos 1 := (mem_nonnegMeasures_iff _).mp hηpos_nn 1 fun _ ↦ zero_le_one
  by_cases hc : ηpos 1 = 0
  · have hp0 : ηpos = 0 := (map_eq_zero_iff _ (measureDualToStrong _).injective).mp
      ((norm_eq_zero (a := measureDualToStrong _ ηpos)).mp
        (by rw [norm_eq_apply_one_of_mem_nonnegMeasures hηpos_nn, hc]))
    have hn0 : ηneg = 0 := (map_eq_zero_iff _ (measureDualToStrong _).injective).mp
      ((norm_eq_zero (a := measureDualToStrong _ ηneg)).mp
        (by rw [norm_eq_apply_one_of_mem_nonnegMeasures hηneg_nn, ← hone, hc]))
    rw [← posPartDual_sub_negPartDual (StoneCech Y) η]
    change ηpos - ηneg = 0; rw [hp0, hn0, sub_zero]
  · let c : ℝ := ηpos 1; let ξ₁ : MeasureDual (StoneCech Y) := c⁻¹ • ηpos
    let ξ₂ : MeasureDual (StoneCech Y) := c⁻¹ • ηneg
    have hξ₁_tau : ξ₁ ∈ measureSpace .P .tau Y := mem_measureSpace_P_iff.mpr
      ⟨(mem_measureClassSubmodule_iff .tau Y).mp ((measureClassSubmodule .tau Y).smul_mem _
        ((mem_measureClassSubmodule_iff .tau Y).mpr hparts.1)), (mem_probMeasures_iff _).mpr
        ⟨(mem_nonnegMeasures_iff _).mpr fun g hg ↦
          smul_nonneg (inv_nonneg.mpr ht) ((mem_nonnegMeasures_iff _).mp hηpos_nn g hg),
          by change c⁻¹ * ηpos 1 = 1; exact inv_mul_cancel₀ hc⟩⟩
    have hξ₂_tau : ξ₂ ∈ measureSpace .P .tau Y := mem_measureSpace_P_iff.mpr
      ⟨(mem_measureClassSubmodule_iff .tau Y).mp ((measureClassSubmodule .tau Y).smul_mem _
        ((mem_measureClassSubmodule_iff .tau Y).mpr hparts.2)), (mem_probMeasures_iff _).mpr
        ⟨(mem_nonnegMeasures_iff _).mpr fun g hg ↦
          smul_nonneg (inv_nonneg.mpr ht) ((mem_nonnegMeasures_iff _).mp hηneg_nn g hg),
          by change c⁻¹ * ηneg 1 = 1; rw [← hone]; exact inv_mul_cancel₀ hc⟩⟩
    let eY : Y ≃ₜ ↥(Set.range e) := he.toHomeomorph
    let eMap : C(StoneCech Y, StoneCech ↥(Set.range e)) := stoneCechMap ⟨eY, eY.continuous⟩
    have hcomp : (stoneCechInclusion (Set.range e)).comp eMap = φ := by
      refine DFunLike.coe_injective (stoneCech_hom_ext
        ((stoneCechInclusion (Set.range e)).comp eMap).continuous φ.continuous (funext fun y ↦ ?_))
      change stoneCechInclusion (Set.range e) (eMap (stoneCechUnit y)) = φ (stoneCechUnit y)
      rw [coe_stoneCechMap, stoneCechExtend_stoneCechUnit]
      exact (stoneCechInclusion_apply_unit (Set.range e) (eY y)).trans (hφ y).symm
    let ζ₁ := measureDualMap eMap ξ₁; let ζ₂ := measureDualMap eMap ξ₂
    have hζ₁ : ζ₁ ∈ measureSpace .P .tau ↥(Set.range e) :=
      measureDualMap_stoneCechMap_mapsTo ⟨eY, eY.continuous⟩ .P .tau hξ₁_tau
    have hζ₂ : ζ₂ ∈ measureSpace .P .tau ↥(Set.range e) :=
      measureDualMap_stoneCechMap_mapsTo ⟨eY, eY.continuous⟩ .P .tau hξ₂_tau
    have hmap_ζ : measureDualMap (stoneCechInclusion (Set.range e)) ζ₁ =
        measureDualMap (stoneCechInclusion (Set.range e)) ζ₂ := by
      dsimp only [ζ₁, ζ₂]
      change ((measureDualMap (stoneCechInclusion _)).comp (measureDualMap eMap)) ξ₁ =
        ((measureDualMap (stoneCechInclusion _)).comp (measureDualMap eMap)) ξ₂
      rw [← measureDualMap_comp, hcomp]
      dsimp only [ξ₁, ξ₂]; rw [map_smul, map_smul, hmap_eq]
    have hζ_sub : (⟨ζ₁, hζ₁⟩ : measureSpace .P .tau ↥(Set.range e)) = ⟨ζ₂, hζ₂⟩ :=
      (isEmbedding_measureDualMap_probMeasures_tau (Set.range e)).injective (Subtype.ext hmap_ζ)
    have hζ_eq : ζ₁ = ζ₂ := congrArg Subtype.val hζ_sub
    let eInv : C(StoneCech ↥(Set.range e), StoneCech Y) :=
      stoneCechMap ⟨eY.symm, eY.symm.continuous⟩
    have hinv_id : eInv.comp eMap = ContinuousMap.id (StoneCech Y) := by
      refine DFunLike.coe_injective (stoneCech_hom_ext (eInv.comp eMap).continuous
        continuous_id (funext fun y ↦ ?_))
      change eInv (eMap (stoneCechUnit y)) = stoneCechUnit y
      dsimp only [eInv, eMap]
      rw [stoneCechMap_apply_unit, stoneCechMap_apply_unit]
      exact congrArg stoneCechUnit (eY.symm_apply_apply y)
    have hξ_eq : ξ₁ = ξ₂ := by
      have h1 : measureDualMap eInv ζ₁ = ξ₁ := by
        change ((measureDualMap eInv).comp (measureDualMap eMap)) ξ₁ = ξ₁
        rw [← measureDualMap_comp, hinv_id, measureDualMap_id]; rfl
      have h2 : measureDualMap eInv ζ₂ = ξ₂ := by
        change ((measureDualMap eInv).comp (measureDualMap eMap)) ξ₂ = ξ₂
        rw [← measureDualMap_comp, hinv_id, measureDualMap_id]; rfl
      rw [← h1, ← h2, hζ_eq]
    have hpos_neg : ηpos = ηneg := by
      have h3 : c • ξ₁ = c • ξ₂ := congrArg (c • ·) hξ_eq
      dsimp only [ξ₁, ξ₂] at h3
      rwa [smul_smul, mul_inv_cancel₀ hc, one_smul, smul_smul, mul_inv_cancel₀ hc, one_smul] at h3
    rw [← posPartDual_sub_negPartDual (StoneCech Y) η]
    change ηpos - ηneg = 0; rw [hpos_neg, sub_self]

private lemma exists_pushforward_eq_of_gDeltaDenseIn {p q : MeasureClass}
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SeparableSpace Y] [MetrizableSpace Y]
    (h : IsGδDenseIn (measureSpace .M p X) (measureSpace .M q X))
    (f : C(X, Y)) (hf : Function.Surjective f)
    {μ : MeasureDual (StoneCech X)} (hμ : μ ∈ isMeasureClass q X) :
    ∃ ν ∈ isMeasureClass p X,
      measureDualMap (stoneCechMap f) ν = measureDualMap (stoneCechMap f) μ := by
  by_cases hpq_eq : p = q
  · subst hpq_eq; exact ⟨μ, hμ, rfl⟩
  · have hpq : isMeasureClass p X ⊆ isMeasureClass q X := by
      simpa only [measureSpace_M] using (isGδDenseIn_iff.mp h).1
    have h4 := ((tfae_universallyM_pq_measurable hpq).out 3 4).mp h
    have hY_sc : SecondCountableTopology Y := by
      let : UniformSpace Y := TopologicalSpace.pseudoMetrizableSpaceUniformity Y
      have := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated Y
      exact UniformSpace.secondCountable_of_separable Y
    have hτ : ∀ μ' ∈ isMeasureClass q X,
        measureDualMap (stoneCechMap f) μ' ∈ isMeasureClass .tau Y := fun μ' hμ' ↦ by
      by_cases hqa : q = .a
      · subst hqa
        have hX_ps : TopologicalSpace.IsPseudocompact X :=
          isPseudocompact_of_seq_match_sigma_a fun ξ hξ seq ↦
            let ⟨ν, hνp, hνeq⟩ := h4 ξ hξ seq
            ⟨ν, isMeasureClass_subset_sigma_of_ne_a X hpq_eq hνp, hνeq⟩
        have hY_ps : TopologicalSpace.IsPseudocompact Y :=
          TopologicalSpace.IsPseudocompact.of_continuous_surjective f.continuous hf
        have hY_comp : CompactSpace Y :=
          TopologicalSpace.IsPseudocompact.compactSpace_of_metrizableSpace
        have hrem : (Set.range (stoneCechUnit : Y → StoneCech Y))ᶜ = ∅ :=
          IsHausdorffCompactification.remainder_eq_empty_of_compactSpace
            isHausdorffCompactification_stoneCechUnit
        refine mem_isMeasureClass_tau.mpr fun K _ hKsub ↦ ?_
        rw [hrem, subset_empty_iff] at hKsub; simp [hKsub]
      · have hpush : measureDualMap (stoneCechMap f) μ' ∈ isMeasureClass .sigma Y := by
          rw [← measureSpace_M .sigma Y]
          exact measureDualMap_stoneCechMap_mapsTo f .M .sigma
            (by rw [measureSpace_M]; exact isMeasureClass_subset_sigma_of_ne_a X hqa hμ')
        rwa [← isMeasureClass_sigma_eq_tau_of_lindelofSpace Y]
    obtain ⟨K₀, _, _, _, e, he, hK₀_wt⟩ := exists_compact_t2_isEmbedding_engelkingWeight_le Y
    have hK₀_sc : SecondCountableTopology K₀ :=
      TopologicalSpace.secondCountableTopology_of_topologicalWeight_le_aleph0
        ((topologicalWeight_le_engelkingWeight K₀).trans
          (hK₀_wt.trans_eq (engelkingWeight_eq_aleph0_of_secondCountableTopology Y)))
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(K₀, ℝ)
    obtain ⟨ψ, hψ⟩ := hD_cnt.exists_eq_range hD_dense.nonempty
    let φ : C(StoneCech Y, K₀) :=
      ⟨stoneCechExtend he.continuous, continuous_stoneCechExtend he.continuous⟩
    have hφ_unit : ∀ y : Y, φ (stoneCechUnit y) = e y := stoneCechExtend_stoneCechUnit he.continuous
    let h_seq : ℕ → C(StoneCech X, ℝ) := fun n ↦ ((ψ n).comp φ).comp (stoneCechMap f)
    obtain ⟨ν, hνp, hνeq⟩ := h4 μ hμ h_seq
    let η₁ := measureDualMap (stoneCechMap f) μ; let η₂ := measureDualMap (stoneCechMap f) ν
    have hmap_eq : measureDualMap φ η₁ = measureDualMap φ η₂ := by
      refine DFunLike.ext _ _ fun ψ₀ ↦ ?_
      rw [← measureDualToStrong_apply K₀, ← measureDualToStrong_apply K₀]
      refine congrFun ((measureDualToStrong K₀ (measureDualMap φ η₁)).continuous.ext_on
        hD_dense (measureDualToStrong K₀ (measureDualMap φ η₂)).continuous fun ξ hξ ↦ ?_) ψ₀
      obtain ⟨n, rfl⟩ := hψ ▸ hξ
      rw [measureDualToStrong_apply, measureDualToStrong_apply]
      simp only [η₁, η₂, measureDualMap_apply]
      exact (hνeq n).symm
    have hη_τ : η₁ - η₂ ∈ isMeasureClass .tau Y := (mem_measureClassSubmodule_iff .tau Y).mp
      ((measureClassSubmodule .tau Y).sub_mem ((mem_measureClassSubmodule_iff .tau Y).mpr (hτ μ hμ))
        ((mem_measureClassSubmodule_iff .tau Y).mpr (hτ ν (hpq hνp))))
    have hη_eq : η₁ = η₂ := sub_eq_zero.mp
      (measureDualMap_eq_zero_of_isMeasureClass_tau_of_isEmbedding he φ hφ_unit hη_τ
        (by rw [map_sub, hmap_eq, sub_self]))
    exact ⟨ν, hνp, hη_eq.symm⟩

/-- Pushforward inclusion (`gums-en-corrected.tex`, `About this version` `(a)`, `L979`): if
$M_p(X)$ is $G_\delta$-dense in $M_q(X)$ (which entails $M_p(X) \subseteq M_q(X)$), then for every
separable metrizable space $Y$ and continuous surjection $f : C(X, Y)$, the pushforward
$M(\beta f)$ maps $M_q(X)$ into $M_p(Y)$. -/
theorem universallyM_pq_measurable_implies_pushforward {p q : MeasureClass}
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SeparableSpace Y] [MetrizableSpace Y]
    (h : IsGδDenseIn (measureSpace .M p X) (measureSpace .M q X))
    (f : C(X, Y)) (hf : Function.Surjective f) :
    Set.MapsTo (measureDualMap (stoneCechMap f)) (isMeasureClass q X) (isMeasureClass p Y) := by
  intro μ hμ
  obtain ⟨ν, hνp, hνeq⟩ := exists_pushforward_eq_of_gDeltaDenseIn h f hf hμ
  rw [← hνeq, ← measureSpace_M p Y]
  exact measureDualMap_stoneCechMap_mapsTo f .M p (by rw [measureSpace_M]; exact hνp)

/-- Pushforward image equality (`gums-en-corrected.tex`, `About this version` `(a)`, `L979`): if
$M_p(X)$ is $G_\delta$-dense in $M_q(X)$ (so $M_p(X) \subseteq M_q(X)$), then for every separable
metrizable space $Y$ and continuous surjection $f : C(X, Y)$,
$M(\beta f)(M_p(X)) = M(\beta f)(M_q(X))$. -/
theorem image_measureDualMap_stoneCechMap_eq_of_gDeltaDenseIn {p q : MeasureClass}
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SeparableSpace Y] [MetrizableSpace Y]
    (h : IsGδDenseIn (measureSpace .M p X) (measureSpace .M q X))
    (f : C(X, Y)) (hf : Function.Surjective f) :
    (measureDualMap (stoneCechMap f)) '' isMeasureClass p X =
      (measureDualMap (stoneCechMap f)) '' isMeasureClass q X := by
  have hpq : isMeasureClass p X ⊆ isMeasureClass q X := by
    simpa only [measureSpace_M] using (isGδDenseIn_iff.mp h).1
  refine Subset.antisymm (image_mono hpq) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact exists_pushforward_eq_of_gDeltaDenseIn h f hf hμ

end PushforwardTheorem

end Papers.arxiv_2609_14414
