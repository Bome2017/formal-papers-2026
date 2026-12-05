module

/- Source paper attribution (adapted work):
   Adapted from: Mateus Jesus de Arruda Campos, Gabriel Fernandes, and Vinicius de Oliveira
   Rodrigues, "A Borel Concept Class of VC Dimension One with a Non-PAC Consistent Learner
   in ZFC", arXiv:2608.30246v1, https://arxiv.org/abs/2608.30246v1. Copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2608_30246.Preliminaries

import Mathlib.Probability.UniformOn

/-!
# The Blumer–Ehrenfeucht–Haussler–Warmuth Fundamental Theorem of Statistical Learning

Complete proofs under standard Lean axioms of the results cited at the end of Section 2 of
Campos, Fernandes, and Rodrigues (`arXiv:2608.30246v1`, lines 112–129):
1. Universal separability implies well-behavedness for Borel concept classes (Blumer, Ehrenfeucht,
   Haussler, and Warmuth, 1989, Lemma A1.1, p. 954).
2. Infinite Vapnik–Chervonenkis dimension precludes PAC learnability on any Polish Borel space,
   even without assuming non-triviality or Borel measurability of the concepts.
3. Finite Vapnik–Chervonenkis dimension together with well-behavedness implies consistent PAC
   learnability for Borel concept classes via double-sample Chebyshev symmetrization, coordinate
   swap invariance, and the Sauer–Shelah–Perles trace bound.
4. Combined statement of the fundamental theorem (`\label{thm:fundamental-behw}`) and non-vacuity
   verifications on `closedLeftHalfRays` over `ℝ` and `Set.univ` over `ℤ`.

## Main declarations

- `Papers.arxiv_2608_30246.isWellBehavedConceptClass_of_isUniversallySeparable`: universally
  separable Borel concept classes are well-behaved.
- `Papers.arxiv_2608_30246.not_isPACLearnable_of_vcDim_eq_top`: infinite VC dimension implies not
  PAC learnable on Polish spaces.
- `Papers.arxiv_2608_30246.isConsistentlyPACLearnable_of_vcDim_lt_top`: finite VC dimension and
  well-behavedness imply consistent PAC learnability for Borel concept classes.
- `Papers.arxiv_2608_30246.fundamental_theorem_behw`: combined statement corresponding to
  `\label{thm:fundamental-behw}`.
- `Papers.arxiv_2608_30246.isWellBehavedConceptClass_closedLeftHalfRays`,
  `Papers.arxiv_2608_30246.isConsistentlyPACLearnable_closedLeftHalfRays`,
  `Papers.arxiv_2608_30246.not_isPACLearnable_univ_int`: concrete positive and negative benchmark
  verifications on `ℝ` and `ℤ`.

## Source correspondence

Corresponds to `sections/02-preliminaries.tex` (lines 112–129):
- Lines 125–126 (well-behavedness of universally separable Borel classes):
  `isWellBehavedConceptClass_of_isUniversallySeparable`,
  `isWellBehavedConceptClass_closedLeftHalfRays`.
- `\label{thm:fundamental-behw}` (lines 114–121, 127–128):
  `not_isPACLearnable_of_vcDim_eq_top`, `isConsistentlyPACLearnable_of_vcDim_lt_top`,
  `fundamental_theorem_behw`, `isConsistentlyPACLearnable_closedLeftHalfRays`,
  `not_isPACLearnable_univ_int`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology symmDiff

namespace Papers.arxiv_2608_30246

/-! ### 1. Universal Separability Implies Well-Behavedness (BEHW Lemma A1.1) -/

section UniversalSeparability

private lemma behwSingleSampleEvent_eq_of_dense {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {𝒞 𝒞₀ : Set (Set X)} (hsub₀ : 𝒞₀ ⊆ 𝒞)
    (hBorel : IsBorelConceptClass 𝒞)
    (happrox : ∀ H ∈ 𝒞, ∃ seq : ℕ → Set X,
      (∀ k : ℕ, seq k ∈ 𝒞₀) ∧ ∀ x : X, ∀ᶠ k in atTop, x ∈ seq k ↔ x ∈ H)
    {C : Set X} (hC : C ∈ 𝒞) (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ+) (ε : ℝ) :
    behwSingleSampleEvent 𝒞 C μ m ε = behwSingleSampleEvent 𝒞₀ C μ m ε := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (fun x hx ↦ let ⟨H, hH, h1, h2⟩ := mem_behwSingleSampleEvent_iff.mp hx
      mem_behwSingleSampleEvent_iff.mpr ⟨H, hsub₀ hH, h1, h2⟩)
  obtain ⟨H, hH, hμH, hxH⟩ := mem_behwSingleSampleEvent_iff.mp hx
  obtain ⟨seq, hseq₀, hpt⟩ := happrox H hH
  have hC_meas : MeasurableSet C := hBorel.measurableSet hC
  have hH_meas : MeasurableSet (H ∆ C) := (hBorel.measurableSet hH).symmDiff hC_meas
  have hseq_meas : ∀ k : ℕ, MeasurableSet (seq k ∆ C) :=
    fun k ↦ (hBorel.measurableSet (hsub₀ (hseq₀ k))).symmDiff hC_meas
  have htend_int : Tendsto (fun k : ℕ ↦ ∫ z, (seq k ∆ C).indicator (1 : X → ℝ) z ∂μ) atTop
      (𝓝 (∫ z, (H ∆ C).indicator (1 : X → ℝ) z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (measurable_one.indicator (hseq_meas k)).aestronglyMeasurable)
      (integrable_const 1)
      (fun k ↦ ae_of_all μ fun z ↦ by by_cases hz : z ∈ seq k ∆ C <;> simp [hz])
      (ae_of_all μ fun z ↦ tendsto_nhds_of_eventually_eq ?_)
    refine (hpt z).mono fun k hk ↦ ?_
    have hiff : z ∈ seq k ∆ C ↔ z ∈ H ∆ C := by simp only [Set.mem_symmDiff, hk]
    by_cases hz : z ∈ H ∆ C
    · simp [hz, hiff.mpr hz]
    · simp [hz, mt hiff.mp hz]
  have htend_real : Tendsto (fun k : ℕ ↦ μ.real (seq k ∆ C)) atTop (𝓝 (μ.real (H ∆ C))) := by
    have hfun : (fun k : ℕ ↦ ∫ z, (seq k ∆ C).indicator (1 : X → ℝ) z ∂μ) =
        fun k ↦ μ.real (seq k ∆ C) :=
      funext fun k ↦ integral_indicator_one (hseq_meas k)
    rwa [hfun, integral_indicator_one hH_meas] at htend_int
  have hev_μ : ∀ᶠ k in atTop, ε < μ.real (seq k ∆ C) :=
    htend_real.eventually (Ioi_mem_nhds hμH)
  have hev_x : ∀ᶠ k in atTop, ∀ i : Fin m, x i ∉ seq k ∆ C :=
    Filter.eventually_all.mpr fun i ↦ (hpt (x i)).mono fun k hk ↦ by
      have hnot := hxH i
      simpa only [Set.mem_symmDiff, hk] using hnot
  obtain ⟨k, hk_μ, hk_x⟩ := (hev_μ.and hev_x).exists
  exact mem_behwSingleSampleEvent_iff.mpr ⟨seq k, hseq₀ k, hk_μ, hk_x⟩

private lemma behwDoubleSampleEvent_eq_of_dense {X : Type*} {𝒞 𝒞₀ : Set (Set X)} (hsub₀ : 𝒞₀ ⊆ 𝒞)
    (happrox : ∀ H ∈ 𝒞, ∃ seq : ℕ → Set X,
      (∀ k : ℕ, seq k ∈ 𝒞₀) ∧ ∀ x : X, ∀ᶠ k in atTop, x ∈ seq k ↔ x ∈ H)
    (C : Set X) (m : ℕ+) (ε : ℝ) :
    behwDoubleSampleEvent 𝒞 C m ε = behwDoubleSampleEvent 𝒞₀ C m ε := by
  ext p
  rw [mem_behwDoubleSampleEvent_iff_exists_finset, mem_behwDoubleSampleEvent_iff_exists_finset]
  refine ⟨?_, fun ⟨H, hH, h1, h2⟩ ↦ ⟨H, hsub₀ hH, h1, h2⟩⟩
  rintro ⟨H, hH, hxH, I, hyH, hcard⟩
  obtain ⟨seq, hseq₀, hpt⟩ := happrox H hH
  have hev1 : ∀ᶠ k in atTop, ∀ i : Fin m, p.1 i ∈ seq k ↔ p.1 i ∈ H :=
    Filter.eventually_all.mpr fun i ↦ hpt (p.1 i)
  have hev2 : ∀ᶠ k in atTop, ∀ i : Fin m, p.2 i ∈ seq k ↔ p.2 i ∈ H :=
    Filter.eventually_all.mpr fun i ↦ hpt (p.2 i)
  obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
  refine ⟨seq k, hseq₀ k, fun i ↦ ?_, I, fun i hi ↦ ?_, hcard⟩
  · have hnot := hxH i
    simpa only [Set.mem_symmDiff, hk1 i] using hnot
  · have hin := hyH i hi
    simpa only [Set.mem_symmDiff, hk2 i] using hin

private lemma measurableSet_behwSingleSampleEvent_of_countable {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {𝒞₀ : Set (Set X)} (hcount : 𝒞₀.Countable)
    (hBorel₀ : IsBorelConceptClass 𝒞₀) {C : Set X} (hC : MeasurableSet C) (μ : Measure X)
    (m : ℕ+) (ε : ℝ) :
    MeasurableSet (behwSingleSampleEvent 𝒞₀ C μ m ε) := by
  let S : Set (Set X) := {H ∈ 𝒞₀ | ε < μ.real (H ∆ C)}
  have hS_count : S.Countable := hcount.mono fun _ h ↦ h.1
  have heq : behwSingleSampleEvent 𝒞₀ C μ m ε =
      ⋃ H ∈ S, ⋂ i : Fin m, (fun x : Fin m → X ↦ x i) ⁻¹' (H ∆ C)ᶜ := by
    ext x
    simp only [S, mem_behwSingleSampleEvent_iff, mem_iUnion, mem_iInter, mem_preimage,
      mem_compl_iff, exists_prop]
    exact ⟨fun ⟨H, h1, h2, h3⟩ ↦ ⟨H, ⟨h1, h2⟩, h3⟩, fun ⟨H, ⟨h1, h2⟩, h3⟩ ↦ ⟨H, h1, h2, h3⟩⟩
  rw [heq]
  exact MeasurableSet.biUnion hS_count fun H hH ↦
    MeasurableSet.iInter fun i ↦
      ((hBorel₀.measurableSet hH.1).symmDiff hC).compl.preimage (measurable_pi_apply i)

private lemma measurableSet_behwDoubleSampleEvent_of_countable {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {𝒞₀ : Set (Set X)} (hcount : 𝒞₀.Countable)
    (hBorel₀ : IsBorelConceptClass 𝒞₀) {C : Set X} (hC : MeasurableSet C) (m : ℕ+) (ε : ℝ) :
    MeasurableSet (behwDoubleSampleEvent 𝒞₀ C m ε) := by
  let Idx := {I : Finset (Fin m) // ε / 2 ≤ (I.card : ℝ) / (m : ℝ)}
  have heq : behwDoubleSampleEvent 𝒞₀ C m ε =
      ⋃ H ∈ 𝒞₀, ⋃ I : Idx,
        (⋂ i : Fin m, (fun p : (Fin m → X) × (Fin m → X) ↦ p.1 i) ⁻¹' (H ∆ C)ᶜ) ∩
          (⋂ i ∈ I.1, (fun p : (Fin m → X) × (Fin m → X) ↦ p.2 i) ⁻¹' (H ∆ C)) := by
    ext p
    rw [mem_behwDoubleSampleEvent_iff_exists_finset]
    simp only [Idx, mem_iUnion, mem_inter_iff, mem_iInter, mem_preimage, mem_compl_iff,
      Subtype.exists, exists_prop]
    refine exists_congr fun H ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨hx, I, hy, hle⟩
      exact ⟨I, hle, hx, hy⟩
    · rintro ⟨I, hle, hx, hy⟩
      exact ⟨hx, I, hy, hle⟩
  rw [heq]
  refine MeasurableSet.biUnion hcount fun H hH ↦ MeasurableSet.iUnion fun I ↦ ?_
  have hHC : MeasurableSet (H ∆ C) := (hBorel₀.measurableSet hH).symmDiff hC
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun i ↦
      hHC.compl.preimage ((measurable_pi_apply i).comp measurable_fst)
  · exact Finset.measurableSet_biInter I.1 fun i _ ↦
      hHC.preimage ((measurable_pi_apply i).comp measurable_snd)

/-- Every universally separable Borel concept class on a Borel space is well-behaved (Blumer,
Ehrenfeucht, Haussler, and Warmuth, 1989, p. 954). -/
theorem isWellBehavedConceptClass_of_isUniversallySeparable {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {𝒞 : Set (Set X)} (hBorel : IsBorelConceptClass 𝒞)
    (hsep : IsUniversallySeparable 𝒞) :
    IsWellBehavedConceptClass 𝒞 := by
  rw [isWellBehavedConceptClass_iff]
  obtain ⟨𝒞₀, hsub₀, hcount₀, happrox⟩ := isUniversallySeparable_iff.mp hsep
  have hBorel₀ : IsBorelConceptClass 𝒞₀ := hBorel.mono hsub₀
  intro C hC μ _ m ε _
  have hC_meas : MeasurableSet C := hBorel.measurableSet hC
  rw [behwSingleSampleEvent_eq_of_dense hsub₀ hBorel happrox hC μ m ε,
    behwDoubleSampleEvent_eq_of_dense hsub₀ happrox C m ε]
  exact ⟨(measurableSet_behwSingleSampleEvent_of_countable hcount₀ hBorel₀ hC_meas μ m
      ε).nullMeasurableSet,
    (measurableSet_behwDoubleSampleEvent_of_countable hcount₀ hBorel₀ hC_meas m
      ε).nullMeasurableSet⟩

end UniversalSeparability

/-! ### 2. Infinite VC Dimension Precludes PAC Learnability -/

section InfiniteVCDim

private lemma uniformOn_real_coe_finset {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (F : Finset X) (A : Set X) :
    (let _ := Classical.propDecidable;
      (uniformOn (F : Set X)).real A = ((Finset.univ.filter fun y : F ↦ (y : X) ∈ A).card : ℝ) /
        (F.card : ℝ)) := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp
  let G : Finset X := F.filter (· ∈ A)
  have hFG : (F : Set X) ∩ A = (G : Set X) := by
    ext x; simp [G]
  have hμA : uniformOn (F : Set X) A = (G.card : ℝ≥0∞) / (F.card : ℝ≥0∞) := by
    rw [ ← uniformOn_inter_self F.finite_toSet, hFG, uniformOn_apply_finset,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ F)]
  have hcard : G.card = (Finset.univ.filter fun y : F ↦ (y : X) ∈ A).card := by
    refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
    · intro x hx; simpa using (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
    · intro y hy
      exact ⟨y.1, Finset.mem_filter.mpr ⟨y.2, by simpa using hy⟩, rfl⟩
  rw [Measure.real, hμA, hcard, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma pi_uniformOn_real_ge_card {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {F : Finset X} (hFne : F.Nonempty) (n : ℕ+)
    (B : Set (Fin n → X)) (S : Finset (Fin n → F))
    (hS : ∀ v ∈ S, (fun i ↦ (v i : X)) ∈ B) :
    (S.card : ℝ) / ((F.card : ℝ) ^ (n : ℕ)) ≤
      (Measure.pi fun _ : Fin n ↦ uniformOn (F : Set X)).real B := by
  classical
  let μ : Measure X := uniformOn (F : Set X)
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn F.finite_toSet (Finset.coe_nonempty.mpr hFne)
  let μ_n : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ μ
  let emb : (Fin n → F) → (Fin n → X) := fun v i ↦ (v i : X)
  have hemb_inj : Function.Injective emb := fun v₁ v₂ h ↦
    funext fun i ↦ Subtype.ext (congrFun h i)
  let B₀ : Set (Fin n → X) := ⋃ v ∈ S, {emb v}
  have hB₀_sub : B₀ ⊆ B := by
    rintro _ ⟨_, ⟨v, rfl⟩, _, ⟨hvS, rfl⟩, rfl⟩
    exact hS v hvS
  have hsingle_meas : ∀ z : Fin n → X, MeasurableSet ({z} : Set (Fin n → X)) := fun z ↦ by
    rw [show ({z} : Set (Fin n → X)) = Set.univ.pi fun i ↦ {z i} by ext w; simp [funext_iff]]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (z i)
  have hμ_pt : ∀ y : F, μ {(y : X)} = ((F.card : ℝ≥0∞))⁻¹ := fun y ↦ by
    have h1 := uniformOn_apply_finset (s := F) (t := {(y : X)})
    have hinter : F ∩ {(y : X)} = {(y : X)} := Finset.inter_eq_right.mpr
      (Finset.singleton_subset_iff.mpr y.2)
    rw [Finset.coe_singleton] at h1
    rw [h1, hinter, Finset.card_singleton, Nat.cast_one, ENNReal.div_eq_inv_mul, mul_one]
  have hμn_pt : ∀ v : Fin n → F, μ_n {emb v} = (((F.card : ℝ≥0∞))⁻¹) ^ (n : ℕ) := fun v ↦ by
    rw [show ({emb v} : Set (Fin n → X)) = Set.univ.pi fun i ↦ {(v i : X)} by
      ext w; simp [emb, funext_iff], Measure.pi_pi]
    simp [hμ_pt]
  have hμn_B₀ : μ_n B₀ = (S.card : ℝ≥0∞) * (((F.card : ℝ≥0∞))⁻¹) ^ (n : ℕ) := by
    rw [measure_biUnion_finset
      (fun v₁ _ v₂ _ hne ↦ Set.disjoint_singleton.mpr (hemb_inj.ne hne))
      (fun v _ ↦ hsingle_meas (emb v))]
    simp [hμn_pt]
  have hreal_B₀ : μ_n.real B₀ = (S.card : ℝ) / ((F.card : ℝ) ^ (n : ℕ)) := by
    rw [Measure.real, hμn_B₀, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv, inv_pow]
  exact hreal_B₀.symm.trans_le (measureReal_mono hB₀_sub)

/-- On any Polish Borel space $X$, a concept class $\mathcal{C} \subseteq \mathcal{P}(X)$ with
`vcDim 𝒞 = ⊤` is not PAC learnable. -/
theorem not_isPACLearnable_of_vcDim_eq_top {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {𝒞 : Set (Set X)} (hvc : vcDim 𝒞 = ⊤) :
    ¬ IsPACLearnable 𝒞 := by
  classical
  rintro ⟨L, hPAC⟩
  obtain ⟨n, hn⟩ := isPACLearner_iff.mp hPAC (1 / 8) (by norm_num) (1 / 16) (by norm_num)
  let k : ℕ := (n : ℕ)
  have hk_pos : 0 < k := n.pos
  obtain ⟨F, hFcard, hFshat⟩ := vcDim_eq_top_iff.mp hvc (2 * k)
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  let μ : Measure X := uniformOn (F : Set X)
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn F.finite_toSet (Finset.coe_nonempty.mpr hFne)
  have hexC : ∀ T : Finset F, ∃ C ∈ 𝒞, ∀ y : F, (y : X) ∈ C ↔ y ∈ T := fun T ↦ by
    have hsub : (Subtype.val '' (T : Set F)) ⊆ (F : Set X) := by
      rintro _ ⟨y, _, rfl⟩; exact y.2
    obtain ⟨C, hC, hFC⟩ := shattersSet_iff.mp hFshat hsub
    refine ⟨C, hC, fun y ↦ ?_⟩
    have hy : (y : X) ∈ (F : Set X) ∩ C ↔ (y : X) ∈ Subtype.val '' (T : Set F) := by rw [hFC]
    simpa [y.2] using hy
  choose C_of hC_mem hC_iff using hexC
  let emb : (Fin n → F) → (Fin n → X) := fun v i ↦ (v i : X)
  let r : Finset F → (Fin n → F) → ℝ := fun T v ↦ trueRisk L (C_of T) μ n (emb v)
  have hsum_T : ∀ v : Fin n → F,
      (1 / 4 : ℝ) * (Fintype.card (Finset F) : ℝ) ≤ ∑ T : Finset F, r T v := fun v ↦ by
    let R_v : Finset F := Finset.univ.image v
    let U_v : Finset F := Finset.univ \ R_v
    have hRv_le : R_v.card ≤ k :=
      Finset.card_image_le.trans_eq (by simp [k])
    have hUv_ge : k ≤ U_v.card := by
      have hcard_univ : (Finset.univ : Finset F).card = 2 * k := by simp [hFcard]
      have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R_v)
      dsimp only [U_v]
      omega
    let hyp (T : Finset F) : Set X := (L n (labeledSample (C_of T) (emb v)) : Set X)
    let ind (T : Finset F) (y : F) : ℝ := if (y : X) ∈ hyp T ∆ C_of T then 1 else 0
    have hr_eq : ∀ T : Finset F, r T v = (∑ y : F, ind T y) / (2 * (k : ℝ)) := fun T ↦ by
      dsimp only [r]
      rw [trueRisk_def, uniformOn_real_coe_finset F (hyp T ∆ C_of T), hFcard]
      push_cast
      congr 1
      simp [ind]
    have hflip_sum : ∀ y ∈ U_v,
        ∑ T : Finset F, ind T y = (Fintype.card (Finset F) : ℝ) / 2 := fun y hy ↦ by
      have hy_not : ∀ i : Fin n, v i ≠ y := fun i hvi ↦
        (Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hvi⟩)
      let flip : Finset F ≃ Finset F :=
        { toFun := fun T ↦ T ∆ {y}
          invFun := fun T ↦ T ∆ {y}
          left_inv := fun T ↦ by dsimp only; rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]
          right_inv := fun T ↦ by dsimp only; rw [symmDiff_assoc, symmDiff_self, symmDiff_bot] }
      have hhyp_flip : ∀ T : Finset F, hyp (flip T) = hyp T := fun T ↦ by
        have hls : labeledSample (C_of (flip T)) (emb v) = labeledSample (C_of T) (emb v) := by
          ext i : 1
          simp only [labeledSample_apply, Prod.mk.injEq, true_and]
          have hmem_eq : ((v i : X) ∈ C_of (flip T)) ↔ ((v i : X) ∈ C_of T) := by
            rw [hC_iff, hC_iff]
            simp [flip, Finset.mem_symmDiff, hy_not i]
          by_cases hv : (v i : X) ∈ C_of T
          · rw [charFun_of_mem (hmem_eq.mpr hv), charFun_of_mem hv]
          · rw [charFun_of_notMem (mt hmem_eq.mp hv), charFun_of_notMem hv]
        dsimp only [hyp]
        rw [hls]
      have hpair_one : ∀ T : Finset F, ind T y + ind (flip T) y = 1 := fun T ↦ by
        dsimp only [ind]
        rw [hhyp_flip T]
        have hy_flip : ((y : X) ∈ C_of (flip T)) ↔ ¬ ((y : X) ∈ C_of T) := by
          rw [hC_iff, hC_iff]
          simp [flip, Finset.mem_symmDiff]
        by_cases h1 : (y : X) ∈ hyp T <;> by_cases h2 : (y : X) ∈ C_of T <;>
          simp [Set.mem_symmDiff, h1, h2, hy_flip]
      have hreidx : ∑ T : Finset F, ind (flip T) y = ∑ T : Finset F, ind T y :=
        Equiv.sum_comp flip (fun T ↦ ind T y)
      have h2 : 2 * ∑ T : Finset F, ind T y = (Fintype.card (Finset F) : ℝ) := by
        calc 2 * ∑ T : Finset F, ind T y
            = (∑ T : Finset F, ind T y) + ∑ T : Finset F, ind (flip T) y := by linarith
          _ = ∑ T : Finset F, (ind T y + ind (flip T) y) := Finset.sum_add_distrib.symm
          _ = ∑ _ : Finset F, (1 : ℝ) := Finset.sum_congr rfl fun T _ ↦ hpair_one T
          _ = (Fintype.card (Finset F) : ℝ) := by simp
      linarith
    simp_rw [hr_eq, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hsub_sum : ∑ y ∈ U_v, ∑ T : Finset F, ind T y ≤ ∑ y : F, ∑ T : Finset F, ind T y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U_v) fun y _ _ ↦
        Finset.sum_nonneg fun T _ ↦ by dsimp only [ind]; split_ifs <;> norm_num
    have hUv_val : ∑ y ∈ U_v, ∑ T : Finset F, ind T y =
        (U_v.card : ℝ) * ((Fintype.card (Finset F) : ℝ) / 2) := by
      rw [Finset.sum_congr rfl hflip_sum, Finset.sum_const, nsmul_eq_mul]
    have hk_pos_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hUv_ge_r : (k : ℝ) ≤ (U_v.card : ℝ) := Nat.cast_le.mpr hUv_ge
    refine (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * k)).mpr ?_
    calc (1 / 4 : ℝ) * (Fintype.card (Finset F) : ℝ) * (2 * (k : ℝ))
        = (k : ℝ) * ((Fintype.card (Finset F) : ℝ) / 2) := by ring
      _ ≤ (U_v.card : ℝ) * ((Fintype.card (Finset F) : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hUv_ge_r (by positivity)
      _ = ∑ y ∈ U_v, ∑ T : Finset F, ind T y := hUv_val.symm
      _ ≤ ∑ y : F, ∑ T : Finset F, ind T y := hsub_sum
  have hexT : ∃ T₀ : Finset F,
      (1 / 4 : ℝ) * (Fintype.card (Fin n → F) : ℝ) ≤ ∑ v : Fin n → F, r T₀ v := by
    by_contra! hlt
    have hsum_lt : ∑ T : Finset F, ∑ v : Fin n → F, r T v <
        ∑ _ : Finset F, (1 / 4 : ℝ) * (Fintype.card (Fin n → F) : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun T _ ↦ hlt T
    have hsum_ge : (1 / 4 : ℝ) * (Fintype.card (Finset F) : ℝ) *
        (Fintype.card (Fin n → F) : ℝ) ≤ ∑ v : Fin n → F, ∑ T : Finset F, r T v := by
      calc (1 / 4 : ℝ) * (Fintype.card (Finset F) : ℝ) * (Fintype.card (Fin n → F) : ℝ)
          = ∑ _ : Fin n → F, (1 / 4 : ℝ) * (Fintype.card (Finset F) : ℝ) := by
              simp [mul_comm]
        _ ≤ ∑ v : Fin n → F, ∑ T : Finset F, r T v := Finset.sum_le_sum fun v _ ↦ hsum_T v
    rw [Finset.sum_comm] at hsum_lt
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
    linarith
  obtain ⟨T₀, hT₀⟩ := hexT
  let B : Set (Fin n → X) := badSampleEvent L (C_of T₀) μ n (1 / 8)
  let S_B : Finset (Fin n → F) := Finset.univ.filter fun v ↦ emb v ∈ B
  have hpoint_le : ∀ v : Fin n → F, r T₀ v ≤ (1 / 8 : ℝ) + if v ∈ S_B then 1 else 0 := fun v ↦ by
    by_cases hv : v ∈ S_B
    · simp only [hv, ↓reduceIte]
      linarith [trueRisk_le_one L (C_of T₀) μ n (emb v)]
    · simp only [hv, ↓reduceIte, add_zero]
      have hnb : emb v ∉ B := fun hb ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hb⟩)
      exact le_of_not_gt (mt mem_badSampleEvent_iff.mpr hnb)
  have hsum_v_le : ∑ v : Fin n → F, r T₀ v ≤
      (1 / 8 : ℝ) * (Fintype.card (Fin n → F) : ℝ) + (S_B.card : ℝ) := by
    refine (Finset.sum_le_sum fun v _ ↦ hpoint_le v).trans_eq ?_
    rw [Finset.sum_add_distrib]
    simp [S_B, mul_comm]
  have hcard_FnF : (Fintype.card (Fin n → F) : ℝ) = (F.card : ℝ) ^ k := by
    simp [k]
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) ^ k := by
    exact pow_pos (Nat.cast_pos.mpr hFne.card_pos) k
  have hSB_lb : (1 / 8 : ℝ) ≤ (S_B.card : ℝ) / ((F.card : ℝ) ^ k) := by
    rw [le_div_iff₀ hcard_pos, ← hcard_FnF]
    linarith
  have hmeas_lb : (1 / 8 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ μ).real B :=
    hSB_lb.trans (pi_uniformOn_real_ge_card hFne n B S_B fun _ hv ↦ (Finset.mem_filter.mp hv).2)
  have hmeas_ub : (Measure.pi fun _ : Fin n ↦ μ).real B ≤ 1 / 16 :=
    hn n le_rfl (C_of T₀) (hC_mem T₀) μ
  linarith

end InfiniteVCDim

/-! ### 3. Finite VC Dimension and Well-Behavedness Imply Consistent PAC Learnability -/

section FiniteVCDim

private lemma measure_emp_ge_half_of_gt {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {R : Set X} (hR : MeasurableSet R) (m : ℕ+) {ε : ℝ}
    (hε : 0 < ε) (hm : 8 / ε ≤ (m : ℝ)) (hμR : ε < μ.real R) :
    (1 / 2 : ℝ≥0∞) ≤
      (Measure.pi fun _ : Fin m ↦ μ)
        {y : Fin m → X | ε / 2 ≤ (∑ i : Fin m, R.indicator (1 : X → ℝ) (y i)) / (m : ℝ)} := by
  let μ_m : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ μ
  let p : ℝ := μ.real R
  have hp_pos : 0 < p := hε.trans hμR
  let f : X → ℝ := R.indicator 1
  have hf_meas : Measurable f := measurable_one.indicator hR
  have hf_memLp : MemLp f 2 μ := MemLp.of_bound hf_meas.aestronglyMeasurable 1
    (ae_of_all μ fun x ↦ by by_cases hx : x ∈ R <;> simp [f, hx])
  have hf_int : Integrable f μ := hf_memLp.integrable one_le_two
  have hint_f : ∫ x, f x ∂μ = p := integral_indicator_one hR
  have hvar_le : Var[f; μ] ≤ p := by
    rw [variance_eq_integral hf_memLp.aemeasurable, hint_f]
    have hsq : (fun x ↦ (f x - p) ^ 2) = fun x ↦ (1 - 2 * p) * f x + p ^ 2 := by
      ext x
      have hfx2 : (f x) ^ 2 = f x := by by_cases hx : x ∈ R <;> simp [f, hx]
      linear_combination (1 : ℝ) * hfx2
    rw [hsq, integral_add (hf_int.const_mul _) (integrable_const _), integral_const_mul, hint_f,
      integral_const, probReal_univ, one_smul]
    nlinarith [sq_nonneg p]
  have hmse : ∫ y : Fin m → X, (empiricalExpectation y f - p) ^ 2 ∂μ_m ≤ p / (m : ℝ) := by
    have h1 := integral_sq_empiricalExpectation_sub (μ := μ_m) (P := μ)
      (X := fun (i : Fin m) (y : Fin m → X) ↦ y i)
      (fun i ↦ measurable_pi_apply i)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin m ↦ μ) i).map_eq)
      (fun _ _ hij ↦ (iIndepFun_pi (μ := fun _ : Fin m ↦ μ) fun _ ↦ aemeasurable_id).indepFun hij)
      hf_memLp
    rw [hint_f, Fintype.card_fin] at h1
    exact h1.trans_le (div_le_div_of_nonneg_right hvar_le (Nat.cast_nonneg _))
  let E : Set (Fin m → X) :=
    {y : Fin m → X | ε / 2 ≤ (∑ i : Fin m, f (y i)) / (m : ℝ)}
  have hE_eq : E = {y : Fin m → X | ε / 2 ≤ empiricalExpectation y f} := by
    ext y
    simp [E, empiricalExpectation_def, div_eq_inv_mul]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact measurableSet_Ici.preimage (measurable_empiricalExpectation hf_meas)
  let g : (Fin m → X) → ℝ := fun y ↦ (empiricalExpectation y f - p) ^ 2
  have hg_meas : Measurable g :=
    ((measurable_empiricalExpectation hf_meas).sub measurable_const).pow_const 2
  have hg_int : Integrable g μ_m := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 4 (ae_of_all μ_m fun y ↦ ?_)
    have he1 : 0 ≤ empiricalExpectation y f := by
      rw [empiricalExpectation_def]
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ ?_)
      by_cases hy : y i ∈ R <;> simp [f, hy]
    have he2 : empiricalExpectation y f ≤ 1 := by
      rw [empiricalExpectation_def, Fintype.card_fin]
      have hle : ∑ i : Fin m, f (y i) ≤ (m : ℝ) := by
        refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
        by_cases hy : y i ∈ R <;> simp [f, hy]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
      exact (inv_mul_le_iff₀ hm_pos).mpr (by linarith)
    have hp1 : 0 ≤ p := measureReal_nonneg
    have hp2 : p ≤ 1 := (measureReal_mono (subset_univ R)).trans_eq probReal_univ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  have hEc_sub : Eᶜ ⊆ {y : Fin m → X | (p / 2) ^ 2 ≤ g y} := fun y hy ↦ by
    have hlt : empiricalExpectation y f < ε / 2 := by simpa [hE_eq] using hy
    change (p / 2) ^ 2 ≤ (empiricalExpectation y f - p) ^ 2
    nlinarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ_m)
    (ae_of_all μ_m fun y ↦ sq_nonneg _) hg_int ((p / 2) ^ 2)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  have hEc_le : μ_m.real Eᶜ ≤ 1 / 2 := by
    have h1 : (p / 2) ^ 2 * μ_m.real Eᶜ ≤ p / (m : ℝ) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hEc_sub) (sq_nonneg _)).trans
        (hmarkov.trans hmse)
    have h2 : μ_m.real Eᶜ ≤ (p / (m : ℝ)) / ((p / 2) ^ 2) :=
      (le_div_iff₀' (by positivity : 0 < (p / 2) ^ 2)).mpr h1
    have h3 : (p / (m : ℝ)) / ((p / 2) ^ 2) = 4 / ((m : ℝ) * p) := by
      field_simp [hp_pos.ne', hm_pos.ne']
      ring
    have hmε : 8 ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp hm
    have hmp : 8 ≤ (m : ℝ) * p := hmε.trans (mul_le_mul_of_nonneg_left hμR.le hm_pos.le)
    have h4 : 4 / ((m : ℝ) * p) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      linarith
    exact h2.trans (h3.symm ▸ h4)
  have hE_real : 1 / 2 ≤ μ_m.real E := by
    have hsum_real : μ_m.real E + μ_m.real Eᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hE_meas.compl, union_compl_self, probReal_univ]
    linarith
  have hofReal := ENNReal.ofReal_le_ofReal hE_real
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]
  rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ_m E), hhalf] at hofReal

private lemma behw_symmetrization_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {𝒞 : Set (Set X)} (hBorel : IsBorelConceptClass 𝒞) {C : Set X} (hC : C ∈ 𝒞)
    (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ+) {ε : ℝ} (hε : 0 < ε)
    (hm : 8 / ε ≤ (m : ℝ))
    (hQ : NullMeasurableSet (behwSingleSampleEvent 𝒞 C μ m ε) (Measure.pi fun _ : Fin m ↦ μ)) :
    (Measure.pi fun _ : Fin m ↦ μ).real (behwSingleSampleEvent 𝒞 C μ m ε) ≤
      2 * ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ)).real
        (behwDoubleSampleEvent 𝒞 C m ε) := by
  let μ_m : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ μ
  let ν : Measure ((Fin m → X) × (Fin m → X)) := μ_m.prod μ_m
  let Q := behwSingleSampleEvent 𝒞 C μ m ε
  let J := behwDoubleSampleEvent 𝒞 C m ε
  let Q' : Set (Fin m → X) := (toMeasurable μ_m Qᶜ)ᶜ
  have hQ'_meas : MeasurableSet Q' := (measurableSet_toMeasurable μ_m Qᶜ).compl
  have hQ'_sub : Q' ⊆ Q := compl_subset_comm.mp (subset_toMeasurable μ_m Qᶜ)
  have hQ'_eq : μ_m Q' = μ_m Q := by
    rw [measure_compl hQ'_meas.of_compl (measure_ne_top μ_m _), measure_toMeasurable Qᶜ,
      ← measure_compl₀ hQ.compl (measure_ne_top μ_m _), compl_compl]
  let J' : Set ((Fin m → X) × (Fin m → X)) := toMeasurable ν J
  have hJ'_meas : MeasurableSet J' := measurableSet_toMeasurable ν J
  have hJ_sub : J ⊆ J' := subset_toMeasurable ν J
  have hJ'_eq : ν J' = ν J := measure_toMeasurable J
  have hsec_ge : ∀ x ∈ Q', (1 / 2 : ℝ≥0∞) ≤ μ_m (Prod.mk x ⁻¹' J') := fun x hx ↦ by
    obtain ⟨H, hH, hμH, hxH⟩ := mem_behwSingleSampleEvent_iff.mp (hQ'_sub hx)
    have hR_meas : MeasurableSet (H ∆ C) :=
      (hBorel.measurableSet hH).symmDiff (hBorel.measurableSet hC)
    let E := {y : Fin m → X | ε / 2 ≤ (∑ i : Fin m, (H ∆ C).indicator (1 : X → ℝ) (y i)) / (m : ℝ)}
    have hE_sub : E ⊆ Prod.mk x ⁻¹' J' := fun y hy ↦
      hJ_sub (mem_behwDoubleSampleEvent_iff_sum_indicator.mpr ⟨H, hH, hxH, hy⟩)
    exact (measure_emp_ge_half_of_gt μ hR_meas m hε hm hμH).trans (measure_mono hE_sub)
  have hlint : (1 / 2 : ℝ≥0∞) * μ_m Q ≤ ν J := by
    calc (1 / 2 : ℝ≥0∞) * μ_m Q
        = (1 / 2 : ℝ≥0∞) * μ_m Q' := by rw [hQ'_eq]
      _ = ∫⁻ _ in Q', (1 / 2 : ℝ≥0∞) ∂μ_m := by simp
      _ ≤ ∫⁻ x in Q', μ_m (Prod.mk x ⁻¹' J') ∂μ_m := setLIntegral_mono' hQ'_meas hsec_ge
      _ ≤ ∫⁻ x, μ_m (Prod.mk x ⁻¹' J') ∂μ_m := setLIntegral_le_lintegral Q' _
      _ = ν J' := (Measure.prod_apply hJ'_meas).symm
      _ = ν J := hJ'_eq
  have hreal := ENNReal.toReal_mono (measure_ne_top ν J) hlint
  rw [ENNReal.toReal_mul, show ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num] at hreal
  change (1 / 2 : ℝ) * μ_m.real Q ≤ ν.real J at hreal
  linarith

private def behwSwap {X : Type*} {m : ℕ+} (η : Fin m → Bool)
    (p : (Fin m → X) × (Fin m → X)) : (Fin m → X) × (Fin m → X) :=
  (fun i ↦ if η i then p.2 i else p.1 i, fun i ↦ if η i then p.1 i else p.2 i)

private lemma measurePreserving_behwSwap {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {m : ℕ+} (η : Fin m → Bool) :
    MeasurePreserving (behwSwap (X := X) η)
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ))
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow X X (Fin m)
  let f (i : Fin m) : X × X → X × X := if η i then Prod.swap else id
  have mp_f : ∀ i : Fin m, MeasurePreserving (f i) (μ.prod μ) (μ.prod μ) := fun i ↦ by
    cases h : η i <;> simp [f, h, MeasurePreserving.id, Measure.measurePreserving_swap]
  have mp2 := measurePreserving_arrowProdEquivProdArrow X X (Fin m) (fun _ ↦ μ) (fun _ ↦ μ)
  rw [← show (e1 ∘ (fun (z : Fin m → X × X) i ↦ f i (z i)) ∘ e1.symm) = behwSwap η by
    ext p i <;> cases h : η i <;> simp [e1, f, behwSwap, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]]
  exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)

private lemma pointwise_swap_avg_le {X : Type*} {𝒞 : Set (Set X)} {d : ℕ} (hd : HasVCDimLe 𝒞 d)
    (C : Set X) (m : ℕ+) (ε : ℝ) (p : (Fin m → X) × (Fin m → X)) :
    ((2 : ℝ) ^ (m : ℕ))⁻¹ *
        (∑ η : Fin m → Bool,
          (behwDoubleSampleEvent 𝒞 C m ε).indicator (fun _ ↦ (1 : ℝ)) (behwSwap η p)) ≤
      ((2 * (m : ℝ) + 1) ^ d) * Real.exp (-(Real.log 2 * ε / 2) * (m : ℝ)) := by
  classical
  let 𝒞' : Set (Set X) := (· ∆ C) '' 𝒞
  have hd' : HasVCDimLe 𝒞' d := hasVCDimLe_symmDiff_image_iff.mpr hd
  let z : Fin m ⊕ Fin m → X := Sum.elim p.1 p.2
  let 𝒯 : Finset (Finset (Fin m ⊕ Fin m)) := tupleTrace 𝒞' z
  have h𝒯_card : 𝒯.card ≤ (2 * (m : ℕ) + 1) ^ d := by
    have hc := hd'.card_tupleTrace_le_add_one_pow z
    simpa [𝒯, Fintype.card_sum, Fintype.card_fin, two_mul] using hc
  let asymSet (s : Finset (Fin m ⊕ Fin m)) : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m ↦ (Sum.inl i ∈ s) ≠ (Sum.inr i ∈ s)
  let Good (s : Finset (Fin m ⊕ Fin m)) (η : Fin m → Bool) : Prop :=
    (∀ i ∈ asymSet s, η i = decide (Sum.inl i ∈ s)) ∧
      (m : ℝ) * (ε / 2) ≤ ((asymSet s).card : ℝ)
  have hcov : ∀ η : Fin m → Bool,
      (behwDoubleSampleEvent 𝒞 C m ε).indicator (fun _ ↦ (1 : ℝ)) (behwSwap η p) ≤
        ∑ s ∈ 𝒯, if Good s η then (1 : ℝ) else 0 := fun η ↦ by
    by_cases hmem : behwSwap η p ∈ behwDoubleSampleEvent 𝒞 C m ε
    · rw [Set.indicator_of_mem hmem]
      rw [← behwDoubleSampleEvent_symmDiff_image_empty 𝒞 C m ε,
        mem_behwDoubleSampleEvent_iff_exists_finset] at hmem
      obtain ⟨R, hR, hxR, I, hyR, hIcard⟩ := hmem
      simp only [← Set.bot_eq_empty, symmDiff_bot] at hxR hyR
      let s : Finset (Fin m ⊕ Fin m) := Finset.univ.filter fun u ↦ z u ∈ R
      have hs_mem : s ∈ 𝒯 := filter_mem_tupleTrace hR z
      have hη_fix : ∀ i ∈ asymSet s, η i = decide (Sum.inl i ∈ s) := fun i hi ↦ by
        have hneq : (p.1 i ∈ R) ≠ (p.2 i ∈ R) := by
          simpa [asymSet, s, z] using hi
        have hnot1 : (behwSwap η p).1 i ∉ R := hxR i
        cases hη : η i
        · simp only [behwSwap, hη, Bool.false_eq_true, ↓reduceIte] at hnot1
          simp [s, z, hnot1]
        · simp only [behwSwap, hη, ↓reduceIte] at hnot1
          have hp1 : p.1 i ∈ R := by
            by_contra hp1_not
            exact hneq (propext (iff_of_false hp1_not hnot1))
          simp [s, z, hp1]
      have hI_sub : I ⊆ asymSet s := fun i hi ↦ by
        have hin2 : (behwSwap η p).2 i ∈ R := hyR i hi
        have hnot1 : (behwSwap η p).1 i ∉ R := hxR i
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        cases hη : η i <;> simp_all [behwSwap, s, z]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
      have hcard_ge : (m : ℝ) * (ε / 2) ≤ ((asymSet s).card : ℝ) := by
        have h1 : (m : ℝ) * (ε / 2) ≤ (I.card : ℝ) :=
          (le_div_iff₀' hm_pos).mp hIcard
        exact h1.trans (Nat.cast_le.mpr (Finset.card_le_card hI_sub))
      have hgood : Good s η := ⟨hη_fix, hcard_ge⟩
      exact (by simp [hgood] : (1 : ℝ) = if Good s η then 1 else 0).trans_le
        (Finset.single_le_sum (f := fun s' ↦ if Good s' η then (1 : ℝ) else 0)
          (fun _ _ ↦ by split_ifs <;> norm_num) hs_mem)
    · rw [Set.indicator_of_notMem hmem]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hcount_η : ∀ s : Finset (Fin m ⊕ Fin m),
      ((2 : ℝ) ^ (m : ℕ))⁻¹ * (∑ η : Fin m → Bool, if Good s η then (1 : ℝ) else 0) ≤
        Real.exp (-(Real.log 2 * ε / 2) * (m : ℝ)) := fun s ↦ by
    by_cases hcard_s : (m : ℝ) * (ε / 2) ≤ ((asymSet s).card : ℝ)
    · let S_η : Finset (Fin m → Bool) :=
        Finset.univ.filter fun η ↦ ∀ i ∈ asymSet s, η i = decide (Sum.inl i ∈ s)
      have hsum_eq : (∑ η : Fin m → Bool, if Good s η then (1 : ℝ) else 0) = (S_η.card : ℝ) := by
        have hcongr : ∀ η : Fin m → Bool,
            (if Good s η then (1 : ℝ) else 0) = if η ∈ S_η then 1 else 0 := fun η ↦ by
          simp [Good, S_η, hcard_s]
        simp [hcongr]
      let Compl := {i : Fin m // i ∉ asymSet s}
      have hinj : Set.InjOn (fun (η : Fin m → Bool) (j : Compl) ↦ η j.1)
          (S_η : Set (Fin m → Bool)) :=
        fun η₁ h₁ η₂ h₂ heq ↦ funext fun i ↦ by
          by_cases hi : i ∈ asymSet s
          · rw [(Finset.mem_filter.mp h₁).2 i hi, (Finset.mem_filter.mp h₂).2 i hi]
          · exact congrFun heq ⟨i, hi⟩
      have hSη_card : S_η.card ≤ 2 ^ ((m : ℕ) - (asymSet s).card) := by
        have hle1 : S_η.card ≤ Fintype.card (Compl → Bool) :=
          (Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq (by simp)
        have hcompl_card : Fintype.card Compl = (m : ℕ) - (asymSet s).card := by
          have hc := Fintype.card_subtype_compl (fun i : Fin m ↦ i ∈ asymSet s)
          simp [Compl, Fintype.card_fin]
        simpa [hcompl_card] using hle1
      have hk_le : (asymSet s).card ≤ (m : ℕ) :=
        (Finset.card_le_univ (asymSet s)).trans_eq (Fintype.card_fin m)
      let k := (asymSet s).card
      have hratio : ((2 : ℝ) ^ (m : ℕ))⁻¹ * ((2 : ℝ) ^ ((m : ℕ) - k)) = ((2 : ℝ) ^ k)⁻¹ := by
        have hpow : (2 : ℝ) ^ (m : ℕ) = (2 : ℝ) ^ ((m : ℕ) - k) * (2 : ℝ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hk_le]
        rw [hpow, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), mul_one]
      have hexp : ((2 : ℝ) ^ k)⁻¹ ≤ Real.exp (-(Real.log 2 * ε / 2) * (m : ℝ)) := by
        have h2exp : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
        rw [h2exp, ← Real.exp_neg]
        refine Real.exp_le_exp.mpr ?_
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        nlinarith
      rw [hsum_eq]
      have hcast : (S_η.card : ℝ) ≤ (2 : ℝ) ^ ((m : ℕ) - k) := by exact_mod_cast hSη_card
      exact (mul_le_mul_of_nonneg_left hcast (by positivity)).trans (hratio.symm ▸ hexp)
    · have hzero : (∑ η : Fin m → Bool, if Good s η then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun η _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 hcard_s
      rw [hzero, mul_zero]
      exact Real.exp_nonneg _
  calc ((2 : ℝ) ^ (m : ℕ))⁻¹ *
        (∑ η : Fin m → Bool,
          (behwDoubleSampleEvent 𝒞 C m ε).indicator (fun _ ↦ (1 : ℝ)) (behwSwap η p))
      ≤ ((2 : ℝ) ^ (m : ℕ))⁻¹ *
          ∑ η : Fin m → Bool, ∑ s ∈ 𝒯, if Good s η then (1 : ℝ) else 0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun η _ ↦ hcov η) (by positivity)
    _ = ∑ s ∈ 𝒯, ((2 : ℝ) ^ (m : ℕ))⁻¹ * ∑ η : Fin m → Bool, if Good s η then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ _ ∈ 𝒯, Real.exp (-(Real.log 2 * ε / 2) * (m : ℝ)) :=
        Finset.sum_le_sum fun s _ ↦ hcount_η s
    _ = (𝒯.card : ℝ) * Real.exp (-(Real.log 2 * ε / 2) * (m : ℝ)) := by simp
    _ ≤ ((2 * (m : ℝ) + 1) ^ d) * Real.exp (-(Real.log 2 * ε / 2) * (m : ℝ)) := by
        have hcast : (𝒯.card : ℝ) ≤ (2 * (m : ℝ) + 1) ^ d := by exact_mod_cast h𝒯_card
        exact mul_le_mul_of_nonneg_right hcast (Real.exp_nonneg _)

private lemma behw_swap_bound {X : Type*} [MeasurableSpace X] {𝒞 : Set (Set X)} {d : ℕ}
    (hd : HasVCDimLe 𝒞 d) (C : Set X) (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ+)
    (ε : ℝ)
    (hJ : NullMeasurableSet (behwDoubleSampleEvent 𝒞 C m ε)
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ))) :
    ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ)).real
        (behwDoubleSampleEvent 𝒞 C m ε) ≤
      ((2 * (m : ℝ) + 1) ^ d) * Real.exp (-(Real.log 2 * ε / 2) * (m : ℝ)) := by
  classical
  let Pair := (Fin m → X) × (Fin m → X)
  let μ_m : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ μ
  let ν : Measure Pair := μ_m.prod μ_m
  let J : Set Pair := behwDoubleSampleEvent 𝒞 C m ε
  let J₀ : Set Pair := (toMeasurable ν Jᶜ)ᶜ
  have hJ₀_meas : MeasurableSet J₀ := (measurableSet_toMeasurable ν Jᶜ).compl
  have hJ₀_sub : J₀ ⊆ J := compl_subset_comm.mp (subset_toMeasurable ν Jᶜ)
  have hJ₀_eq : ν.real J₀ = ν.real J := by
    have hμ_eq : ν J₀ = ν J := by
      rw [measure_compl hJ₀_meas.of_compl (measure_ne_top ν _), measure_toMeasurable Jᶜ,
        ← measure_compl₀ hJ.compl (measure_ne_top ν _), compl_compl]
    simp [Measure.real, hμ_eq]
  have hpre_meas : ∀ η : Fin m → Bool, MeasurableSet (behwSwap η ⁻¹' J₀) :=
    fun η ↦ hJ₀_meas.preimage (measurePreserving_behwSwap μ η).measurable
  have hpre_int : ∀ η : Fin m → Bool,
      Integrable (fun p : Pair ↦ J₀.indicator (fun _ ↦ (1 : ℝ)) (behwSwap η p)) ν := fun η ↦
    Integrable.of_bound
      ((measurable_const.indicator (hpre_meas η)).aestronglyMeasurable) 1
      (ae_of_all ν fun p ↦ by by_cases hp : behwSwap η p ∈ J₀ <;> simp [hp])
  have hpre_val : ∀ η : Fin m → Bool,
      ∫ p : Pair, J₀.indicator (fun _ ↦ (1 : ℝ)) (behwSwap η p) ∂ν = ν.real J := fun η ↦ by
    change ∫ p : Pair, (behwSwap η ⁻¹' J₀).indicator (1 : Pair → ℝ) p ∂ν = ν.real J
    rw [integral_indicator_one (hpre_meas η),
      (measurePreserving_behwSwap μ η).measureReal_preimage hJ₀_meas.nullMeasurableSet, hJ₀_eq]
  have havg_eq : ν.real J = ∫ p : Pair, ((2 : ℝ) ^ (m : ℕ))⁻¹ *
      ∑ η : Fin m → Bool, J₀.indicator (fun _ ↦ (1 : ℝ)) (behwSwap η p) ∂ν := by
    rw [integral_const_mul, integral_finsetSum _ fun η _ ↦ hpre_int η]
    simp [hpre_val, Fintype.card_fin]
  rw [havg_eq]
  refine (integral_mono
    ((integrable_finsetSum _ fun η _ ↦ hpre_int η).const_mul _)
    (integrable_const _) fun p ↦ ?_).trans_eq (by rw [integral_const, probReal_univ, one_smul])
  have hle_J : ((2 : ℝ) ^ (m : ℕ))⁻¹ *
      (∑ η : Fin m → Bool, J₀.indicator (fun _ ↦ (1 : ℝ)) (behwSwap η p)) ≤
      ((2 : ℝ) ^ (m : ℕ))⁻¹ *
      (∑ η : Fin m → Bool, J.indicator (fun _ ↦ (1 : ℝ)) (behwSwap η p)) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun η _ ↦ ?_) (by positivity)
    exact Set.indicator_le_indicator_of_subset hJ₀_sub (fun _ ↦ zero_le_one) (behwSwap η p)
  exact hle_J.trans (pointwise_swap_avg_le hd C m ε p)

/-- On any Polish Borel space $X$, every well-behaved Borel concept class of finite VC dimension
is consistently PAC learnable. -/
@[nolint unusedArguments]
theorem isConsistentlyPACLearnable_of_vcDim_lt_top {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {𝒞 : Set (Set X)}
    (hBorel : IsBorelConceptClass 𝒞) (hvc : vcDim 𝒞 < ⊤)
    (hwb : IsWellBehavedConceptClass 𝒞) :
    IsConsistentlyPACLearnable 𝒞 := by
  obtain ⟨d, hd⟩ := vcDim_lt_top_iff.mp hvc
  rw [isConsistentlyPACLearnable_iff]
  intro L hL
  rw [isPACLearner_iff]
  intro ε hε δ hδ
  let c : ℝ := Real.log 2 * ε / 2
  have hc_pos : 0 < c := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  let r : ℝ := c / 3
  have hr_pos : 0 < r := by positivity
  let u : ℕ → ℝ := fun k ↦ r * (2 * (k : ℝ) + 1)
  have hu_top : Tendsto u atTop atTop := by
    refine Tendsto.const_mul_atTop hr_pos ?_
    exact tendsto_atTop_add_const_right atTop 1
      (Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop)
  have htend0 : Tendsto (fun k : ℕ ↦ 2 * ((1 / r) ^ d * ((u k) ^ d * Real.exp (-u k)))) atTop
      (𝓝 0) := by
    simpa using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp hu_top).const_mul
      ((1 / r) ^ d)).const_mul 2
  have hev : ∀ᶠ k : ℕ in atTop,
      2 * ((1 / r) ^ d * ((u k) ^ d * Real.exp (-u k))) < δ :=
    htend0.eventually (Iio_mem_nhds hδ)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  let N : ℕ+ := ⟨max 1 (max N₁ ⌈8 / ε⌉₊), by positivity⟩
  refine ⟨N, fun m hm C hC μ _ ↦ ?_⟩
  have hm_ge_N₁ : N₁ ≤ (m : ℕ) :=
    (le_max_left N₁ ⌈8 / ε⌉₊).trans ((le_max_right 1 _).trans hm)
  have hm_ge_ceil : ⌈8 / ε⌉₊ ≤ (m : ℕ) :=
    (le_max_right N₁ ⌈8 / ε⌉₊).trans ((le_max_right 1 _).trans hm)
  have hm_8 : 8 / ε ≤ (m : ℝ) := (Nat.le_ceil (8 / ε)).trans (Nat.cast_le.mpr hm_ge_ceil)
  obtain ⟨hQ_null, hJ_null⟩ := isWellBehavedConceptClass_iff.mp hwb hC μ m ε hε
  have hsub := badSampleEvent_subset_behwSingleSampleEvent hL hC μ m ε
  have hstep1 := (measureReal_mono hsub).trans
    (behw_symmetrization_le hBorel hC μ m hε hm_8 hQ_null)
  have hstep2 := behw_swap_bound hd C μ m ε hJ_null
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.pos
  have hu_le : u (m : ℕ) ≤ c * (m : ℝ) := by
    dsimp only [u, r]
    nlinarith
  have hexp_le : Real.exp (-c * (m : ℝ)) ≤ Real.exp (-u (m : ℕ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow_eq : (2 * (m : ℝ) + 1) ^ d = (1 / r) ^ d * (u (m : ℕ)) ^ d := by
    rw [← mul_pow]
    congr 1
    dsimp only [u]
    field_simp [hr_pos.ne']
  calc (Measure.pi fun _ : Fin m ↦ μ).real (badSampleEvent L C μ m ε)
      ≤ 2 * ((2 * (m : ℝ) + 1) ^ d * Real.exp (-c * (m : ℝ))) := by
        have hmul := mul_le_mul_of_nonneg_left hstep2 zero_le_two
        exact hstep1.trans hmul
    _ ≤ 2 * ((1 / r) ^ d * ((u (m : ℕ)) ^ d * Real.exp (-u (m : ℕ)))) := by
        rw [hpow_eq, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity))
          zero_le_two
    _ ≤ δ := (hN₁ (m : ℕ) hm_ge_N₁).le

end FiniteVCDim

/-! ### 4. Combined Fundamental Theorem and Canonical Benchmark Verifications -/

section CombinedAndBenchmarks

/-- **Fundamental theorem of statistical learning** (Blumer, Ehrenfeucht, Haussler, and Warmuth,
1989): for any Borel concept class $\mathcal{C}$ on a Polish space $X$,
(i) if $\mathrm{VCdim}(\mathcal{C}) = \infty$ and $\mathcal{C}$ is non-trivial, then $\mathcal{C}$
is not PAC learnable; and
(ii) if $\mathrm{VCdim}(\mathcal{C}) < \infty$ and $\mathcal{C}$ is well-behaved, then
$\mathcal{C}$ is consistently PAC learnable. -/
theorem fundamental_theorem_behw {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {𝒞 : Set (Set X)} (hBorel : IsBorelConceptClass 𝒞) :
    (vcDim 𝒞 = ⊤ → IsNontrivialConceptClass 𝒞 → ¬ IsPACLearnable 𝒞) ∧
      (vcDim 𝒞 < ⊤ → IsWellBehavedConceptClass 𝒞 → IsConsistentlyPACLearnable 𝒞) :=
  ⟨fun hvc _ ↦ not_isPACLearnable_of_vcDim_eq_top hvc,
    fun hvc hwb ↦ isConsistentlyPACLearnable_of_vcDim_lt_top hBorel hvc hwb⟩

/-- The closed left half-ray class $\{(-\infty, t] : t \in \mathbb{R}\}$ on $\mathbb{R}$ is
well-behaved. -/
theorem isWellBehavedConceptClass_closedLeftHalfRays :
    IsWellBehavedConceptClass closedLeftHalfRays :=
  isWellBehavedConceptClass_of_isUniversallySeparable isBorelConceptClass_closedLeftHalfRays
    isUniversallySeparable_closedLeftHalfRays

/-- The closed left half-ray class $\{(-\infty, t] : t \in \mathbb{R}\}$ on $\mathbb{R}$ is
consistently PAC learnable. -/
theorem isConsistentlyPACLearnable_closedLeftHalfRays :
    IsConsistentlyPACLearnable closedLeftHalfRays :=
  isConsistentlyPACLearnable_of_vcDim_lt_top isBorelConceptClass_closedLeftHalfRays
    (by simp) isWellBehavedConceptClass_closedLeftHalfRays

/-- On $\mathbb{Z}$, the full powerset concept class `Set.univ : Set (Set ℤ)` is not PAC
learnable. -/
theorem not_isPACLearnable_univ_int : ¬ IsPACLearnable (Set.univ : Set (Set ℤ)) :=
  not_isPACLearnable_of_vcDim_eq_top vcDim_univ_int

end CombinedAndBenchmarks

end Papers.arxiv_2608_30246
