module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhod Haydarov, Shirali Kadyrov,
   Mirmukhsin Makhmudov, Khudoyor Mamayusupov, "Effective Intrinsic Ergodicity for renewal-type
   potentials on S-gap shifts", arXiv:2606.17031, https://arxiv.org/abs/2606.17031v1, DOI:
   https://doi.org/10.1007/s00605-026-02255-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17031.Inducing
public import PaperLib.Dynamics.HyperbolicMarkovCoding.SkyscraperEntropy
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Top-Level Induced Partitions and Measure Formulas for $S$-Gap Shifts

Auxiliary partition-lifting construction (`topPartitionOfBase`) and conditional entropy scaling
identity (`topPartitionOfBase_condEntropy_eq`) used in the proof of Abramov's entropy formula and
the Kac–Abramov equivalence in Section 2 (`\label{lem:kac-abramov}`) of Farhod Haydarov,
Shirali Kadyrov, Mirmukhsin Makhmudov, and Khudoyor Mamayusupov, *Effective Intrinsic Ergodicity
for renewal-type potentials on $S$-gap shifts* (`arXiv:2606.17031`).

## Main declarations
- `sGapCoordPart`, `generateFrom_sGapCoordPart_eq`: coordinate bipartition `{[1], [0]}` of $X_S$
  and proof that its forward pullbacks generate the Borel $\sigma$-algebra of $X_S$.
- `topPartitionOfBase`: partition of $X_S$ into $X_S \setminus \pi(Y_S)$ together with the images
  $\pi(E)$ for $E \in P$.
- `isOneSidedGenerator_topPartitionOfBase`: `topPartitionOfBase hS P` is a one-sided measurable
  generator for $(X_S, L(\nu), \sigma)$ for every finite partition $P$ of $Y_S$.
- `topPartitionOfBase_condEntropy_eq`: conditional partition entropy scaling identity
  $H_{L(\nu)}(P_{\mathrm{top}} \mid G \vee \{R, R^c\}) =
  (\int \tau\,d\nu)^{-1} H_\nu(P \mid \pi^{-1}G)$.

## Source correspondence
Corresponds to `main.tex`, Section 2 (`\label{lem:kac-abramov}`).

## Formalization notes
None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal symmDiff

namespace Papers.arxiv_2606_17031

private lemma sum_erase_empty_image_parts {α X M : Type*} [AddCommMonoid M] (s : Finset α)
    (φ : α → Set X) (hdisj : (s : Set α).PairwiseDisjoint φ) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a => φ a ≠ ∅).image φ := by
    ext B
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ => ⟨a, ⟨ha, h ▸ hB⟩, h⟩,
      fun ⟨a, ⟨ha, hne⟩, h⟩ => ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a => φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 => by
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ hd))
  rw [heq, Finset.sum_image hinj, ← Finset.sum_filter_add_sum_filter_not s (fun a => φ a ≠ ∅),
    Finset.sum_eq_zero (s := s.filter fun a => ¬φ a ≠ ∅) fun a ha => by
      rw [Classical.not_not.mp (Finset.mem_filter.mp ha).2, hg], add_zero]

private lemma sum_parts_inf_univ {X M : Type*} [AddCommMonoid M]
    (P Q : Finpartition (Set.univ : Set X)) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ C ∈ (P ⊓ Q).parts, g C = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  rw [Finpartition.parts_inf, Set.bot_eq_empty,
    sum_erase_empty_image_parts (P.parts ×ˢ Q.parts) (fun bc => bc.1 ∩ bc.2)
      (fun bc₁ h₁ bc₂ h₂ hne => ?_) g hg,
    ← Finset.sum_product']
  rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
  · exact (P.disjoint (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₂).1 h1).mono
      Set.inter_subset_left Set.inter_subset_left
  · exact (Q.disjoint (Finset.mem_product.mp h₁).2 (Finset.mem_product.mp h₂).2
      fun h2 => hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right

private lemma dynamicalRefinement_le_preimage_iterate_univ {X : Type*}
    (P : Finpartition (Set.univ : Set X)) (T : X → X) {j m : ℕ} (hjm : j < m) :
    P.dynamicalRefinement T m ≤ P.preimage (T^[j]) := by
  have hant : Antitone (P.dynamicalRefinement T) :=
    antitone_nat_of_succ_le fun n => by
      rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one]
      exact inf_le_left
  refine (hant (Nat.succ_le_of_lt hjm)).trans ?_
  rw [Nat.succ_eq_add_one, Finpartition.dynamicalRefinement_add,
    Finpartition.dynamicalRefinement_one]
  exact inf_le_right

private lemma generateFrom_parts_le_of_le {X : Type*}
    {P Q : Finpartition (Set.univ : Set X)} (hQP : Q ≤ P) :
    MeasurableSpace.generateFrom (P.parts : Set (Set X)) ≤
      MeasurableSpace.generateFrom (Q.parts : Set (Set X)) := by
  classical
  refine MeasurableSpace.generateFrom_le fun A hA => ?_
  have hQsup : (⋃ B ∈ Q.parts, B) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using Q.sup_parts
  have hA_eq : A = ⋃ B ∈ Q.parts.filter (fun B => B ⊆ A), B := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop]
    refine ⟨fun hxA => ?_, fun ⟨B, ⟨_, hBA⟩, hxB⟩ => hBA hxB⟩
    obtain ⟨B, hBQ, hxB⟩ := Set.mem_iUnion₂.mp (hQsup.symm ▸ Set.mem_univ x)
    obtain ⟨A', hA'P, hBA'⟩ := hQP hBQ
    have hAA' : A = A' := by
      by_contra hne
      exact Set.disjoint_left.mp (P.disjoint hA hA'P hne) hxA (hBA' hxB)
    exact ⟨B, ⟨hBQ, hAA' ▸ hBA'⟩, hxB⟩
  rw [hA_eq]
  refine @Finset.measurableSet_biUnion X (Set X)
    (MeasurableSpace.generateFrom (Q.parts : Set (Set X))) _ _ fun B hB => ?_
  exact MeasurableSpace.measurableSet_generateFrom (Finset.mem_filter.mp hB).1

private lemma compl_recurrentCylinderOne_ne_bot (S : Set ℕ) :
    (recurrentCylinderOne S)ᶜ ≠ ⊥ := by
  intro hbot
  have hmem : zeroSeq S ∈ (recurrentCylinderOne S)ᶜ := by
    intro hz
    have h0 : (zeroSeq S : ℕ → Bool) 0 = true := hz.1
    simp [coe_zeroSeq] at h0
  rw [hbot, Set.bot_eq_empty] at hmem
  exact hmem

/-! ### Generating coordinate partition of $X_S$ -/

/-- The coordinate bipartition $\{[1], [1]^c\}$ generating the Borel $\sigma$-algebra of $X_S$. -/
@[expose] noncomputable def sGapCoordPart (S : Set ℕ) :
    Finpartition (Set.univ : Set (SGapSpace S)) :=
  Finpartition.bipartition (cylinderOne S)

lemma measurableSet_of_mem_sGapCoordPart (S : Set ℕ)
    {A : Set (SGapSpace S)} (hA : A ∈ (sGapCoordPart S).parts) :
    MeasurableSet A :=
  Finpartition.measurableSet_of_mem_bipartition (measurableSet_cylinderOne S) hA

lemma generateFrom_sGapCoordPart_eq (S : Set ℕ) :
    (inferInstance : MeasurableSpace (SGapSpace S)) =
      MeasurableSpace.generateFrom
        (⋃ j : ℕ, (((sGapCoordPart S).preimage ((sGapShift S)^[j])).parts :
          Set (Set (SGapSpace S)))) := by
  let m₀ : MeasurableSpace (SGapSpace S) := inferInstance
  let 𝒢 := MeasurableSpace.generateFrom
    (⋃ j : ℕ, (((sGapCoordPart S).preimage ((sGapShift S)^[j])).parts :
      Set (Set (SGapSpace S))))
  change m₀ = 𝒢
  refine le_antisymm ?_ ?_
  · have hval : @Measurable (SGapSpace S) (ℕ → Bool) 𝒢 inferInstance Subtype.val := by
      refine Measurable.of_eval fun j => ?_
      refine measurable_to_countable' fun b => ?_
      have htrue : MeasurableSet[𝒢] {x : SGapSpace S | (x : ℕ → Bool) j = true} := by
        let E : Set (SGapSpace S) := (sGapShift S)^[j] ⁻¹' cylinderOne S
        have hE_eq : {x : SGapSpace S | (x : ℕ → Bool) j = true} = E := by
          ext x
          simp [E, mem_cylinderOne_iff, sGapShift_iterate_apply]
        rw [hE_eq]
        rcases E.eq_empty_or_nonempty with h0 | hne
        · rw [h0]; exact MeasurableSet.empty
        · by_cases hE_univ : E = Set.univ
          · rw [hE_univ]; exact MeasurableSet.univ
          · have hmem : E ∈ (((sGapCoordPart S).preimage ((sGapShift S)^[j])).parts :
                Set (Set (SGapSpace S))) := by
              rw [Finset.mem_coe, Finpartition.mem_parts_preimage_iff]
              refine ⟨hne.ne_empty, cylinderOne S, ?_, rfl⟩
              refine Finpartition.mem_bipartition_of_ne_bot fun hbot => ?_
              apply hne.ne_empty
              simp [E, hbot]
            exact MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨j, hmem⟩)
      cases b
      · have hcompl : ((fun c : SGapSpace S => (c : ℕ → Bool) j) ⁻¹' {false}) =
            {x : SGapSpace S | (x : ℕ → Bool) j = true}ᶜ := by
          ext x; simp
        rw [hcompl]
        exact htrue.compl
      · exact htrue
    exact MeasurableSpace.comap_le_iff_le_map.mpr (fun s hs => hval hs)
  · refine MeasurableSpace.generateFrom_le fun A hA => ?_
    rcases Set.mem_iUnion.mp hA with ⟨j, hAj⟩
    rw [Finset.mem_coe] at hAj
    exact @Finpartition.measurableSet_of_mem_preimage (SGapSpace S) (SGapSpace S) m₀ m₀
      (sGapCoordPart S) (fun _ hB => measurableSet_of_mem_sGapCoordPart S hB)
      ((sGapShift S)^[j]) ((measurable_sGapShift S).iterate j) A hAj

/-! ### Top-level induced partitions and tower measure formulas -/

lemma range_renewalEncode_eq (S : Set ℕ) (hS : S.Nonempty) :
    Set.range (renewalEncode S) = recurrentCylinderOne S := by
  ext x
  refine ⟨?_, fun hx => ⟨renewalDecode S hS x, renewalEncode_renewalDecode hS hx⟩⟩
  rintro ⟨y, rfl⟩
  exact renewalEncode_mem_recurrentCylinderOne S y

lemma measurableSet_image_renewalEncode {S : Set ℕ}
    {D : Set (RenewalSpace S)} (hD : MeasurableSet D) :
    MeasurableSet (renewalEncode S '' D) := by
  rcases Set.eq_empty_or_nonempty D with rfl | ⟨y₀, _⟩
  · simp
  · have hS : S.Nonempty := ⟨(y₀ 0 : ℕ), (y₀ 0).2⟩
    have heq : renewalEncode S '' D = recurrentCylinderOne S ∩ (renewalDecode S hS) ⁻¹' D := by
      ext x
      simp only [mem_image, mem_inter_iff, mem_preimage]
      refine ⟨?_, fun ⟨hx, hxD⟩ => ⟨renewalDecode S hS x, hxD, renewalEncode_renewalDecode hS hx⟩⟩
      rintro ⟨z, hzD, rfl⟩
      exact ⟨renewalEncode_mem_recurrentCylinderOne S z, by rwa [renewalDecode_renewalEncode]⟩
    rw [heq]
    exact (measurableSet_recurrentCylinderOne S).inter ((measurable_renewalDecode S hS) hD)

lemma towerKernel_image_renewalEncode {S : Set ℕ}
    {D : Set (RenewalSpace S)} (hD : MeasurableSet D) (y : RenewalSpace S) :
    towerKernel y (renewalEncode S '' D) = D.indicator (fun _ => (1 : ℝ≥0∞)) y := by
  rw [towerKernel_apply S y (measurableSet_image_renewalEncode hD)]
  have hr_pos : 0 < returnTime S y := returnTime_pos S y
  rw [Finset.sum_eq_single 0]
  · simp only [Function.iterate_zero, id_eq]
    by_cases hy : y ∈ D
    · rw [indicator_of_mem (mem_image_of_mem _ hy)]; simp [hy]
    · rw [indicator_of_notMem, indicator_of_notMem hy]
      rintro ⟨z, hzD, hzeq⟩
      exact hy ((renewalEncode_injective S hzeq) ▸ hzD)
  · intro j hj hj0
    rw [Finset.mem_range] at hj
    rw [indicator_of_notMem]
    rintro ⟨z, _, hzeq⟩
    have h0 : ((sGapShift S)^[j] (renewalEncode S y) : ℕ → Bool) 0 = false := by
      rw [sGapShift_iterate_apply, zero_add, coe_renewalEncode]
      exact renewalEncodeSeq_of_lt_first_return (Nat.pos_of_ne_zero hj0) hj
    have h1 : (renewalEncode S z : ℕ → Bool) 0 = true := renewalEncodeSeq_zero S z
    rw [hzeq, h0] at h1
    cases h1
  · intro h0
    exact absurd (Finset.mem_range.mpr hr_pos) h0

lemma towerLift_image_renewalEncode {S : Set ℕ}
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν)
    {D : Set (RenewalSpace S)} (hD : MeasurableSet D) :
    towerLift ν (renewalEncode S '' D) =
      ENNReal.ofReal (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ * ν D := by
  have hm_nn : 0 ≤ ∫ y, (returnTime S y : ℝ) ∂ν :=
    le_trans zero_le_one (one_le_integral_returnTime hm)
  rw [towerLift_apply ν (measurableSet_image_renewalEncode hD)]
  simp_rw [towerKernel_image_renewalEncode hD]
  rw [lintegral_indicator hD, lintegral_const, Measure.restrict_apply_univ, one_mul,
    ENNReal.ofReal_inv_of_pos (lt_of_lt_of_le zero_lt_one (one_le_integral_returnTime hm))]

lemma towerLift_real_image_renewalEncode {S : Set ℕ}
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν)
    {D : Set (RenewalSpace S)} (hD : MeasurableSet D) :
    (towerLift ν).real (renewalEncode S '' D) =
      (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ * ν.real D := by
  have hm_pos : 0 < ∫ y, (returnTime S y : ℝ) ∂ν :=
    lt_of_lt_of_le zero_lt_one (one_le_integral_returnTime hm)
  rw [Measure.real, towerLift_image_renewalEncode hm hD, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hm_pos.le), Measure.real]

/-- Partition of $X_S$ lifting a measurable finite partition $P$ of $Y_S$ onto the recurrent
base $\pi(Y_S) = \mathrm{recurrentCylinderOne}\,S$ together with its complement. -/
@[expose] noncomputable def topPartitionOfBase {S : Set ℕ} (hS : S.Nonempty)
    (P : Finpartition (Set.univ : Set (RenewalSpace S))) :
    Finpartition (Set.univ : Set (SGapSpace S)) where
  parts := insert (recurrentCylinderOne S)ᶜ (P.parts.image (renewalEncode S '' ·))
  supIndep := by
    refine Finset.supIndep_iff_pairwiseDisjoint.mpr ?_
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
    refine ⟨?_, ?_⟩
    · intro A₁ hA₁ A₂ hA₂ hne
      rw [Finset.mem_coe, Finset.mem_image] at hA₁ hA₂
      rcases hA₁ with ⟨E₁, hE₁, rfl⟩
      rcases hA₂ with ⟨E₂, hE₂, rfl⟩
      have hEne : E₁ ≠ E₂ := fun h => hne (congrArg _ h)
      change Disjoint (renewalEncode S '' E₁) (renewalEncode S '' E₂)
      rw [Set.disjoint_left]
      rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hyeq⟩
      exact Set.disjoint_left.mp (P.disjoint hE₁ hE₂ hEne) hy₁
        ((renewalEncode_injective S hyeq) ▸ hy₂)
    · intro A hA _
      rw [Finset.mem_coe, Finset.mem_image] at hA
      rcases hA with ⟨E, _, rfl⟩
      change Disjoint (recurrentCylinderOne S)ᶜ (renewalEncode S '' E)
      rw [Set.disjoint_left]
      rintro x hx1 ⟨y, _, rfl⟩
      exact hx1 (renewalEncode_mem_recurrentCylinderOne S y)
  sup_parts := by
    rw [Finset.sup_id_set_eq_sUnion, Finset.coe_insert, Set.sUnion_insert, Finset.coe_image]
    have hbi : ⋃₀ ((fun E => renewalEncode S '' E) '' (P.parts : Set (Set (RenewalSpace S)))) =
        renewalEncode S '' (⋃ E ∈ P.parts, E) := by
      rw [Set.sUnion_image, ← Set.image_iUnion₂]
      simp
    have hPsup : (⋃ E ∈ P.parts, E) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
    rw [hbi, hPsup, Set.image_univ, range_renewalEncode_eq S hS, Set.compl_union_self]
  bot_notMem := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with hbot | hA'
    · exact compl_recurrentCylinderOne_ne_bot S hbot.symm
    · rcases Finset.mem_image.mp hA' with ⟨E, hE, hbot⟩
      apply P.ne_bot hE
      rw [Set.bot_eq_empty] at hbot ⊢
      exact Set.image_eq_empty.mp hbot

lemma measurableSet_of_mem_topPartitionOfBase {S : Set ℕ} (hS : S.Nonempty)
    {P : Finpartition (Set.univ : Set (RenewalSpace S))}
    (hP : ∀ E ∈ P.parts, MeasurableSet E)
    {C : Set (SGapSpace S)} (hC : C ∈ (topPartitionOfBase hS P).parts) :
    MeasurableSet C := by
  dsimp only [topPartitionOfBase] at hC
  rcases Finset.mem_insert.mp hC with rfl | hC'
  · exact (measurableSet_recurrentCylinderOne S).compl
  · rcases Finset.mem_image.mp hC' with ⟨E, hE, rfl⟩
    exact measurableSet_image_renewalEncode (hP E hE)

lemma topPartitionOfBase_le_bipartition_rec {S : Set ℕ} (hS : S.Nonempty)
    (P : Finpartition (Set.univ : Set (RenewalSpace S))) :
    topPartitionOfBase hS P ≤ Finpartition.bipartition (recurrentCylinderOne S) := by
  intro C hC
  have hC' : C ∈ insert (recurrentCylinderOne S)ᶜ (P.parts.image (renewalEncode S '' ·)) := hC
  rcases Finset.mem_insert.mp hC' with rfl | hC''
  · refine ⟨(recurrentCylinderOne S)ᶜ, ?_, Subset.rfl⟩
    rw [Finpartition.parts_bipartition]
    exact Finset.mem_erase.mpr ⟨compl_recurrentCylinderOne_ne_bot S, by simp⟩
  · rcases Finset.mem_image.mp hC'' with ⟨E, _, rfl⟩
    have hsub : renewalEncode S '' E ⊆ recurrentCylinderOne S := by
      rintro _ ⟨y, _, rfl⟩
      exact renewalEncode_mem_recurrentCylinderOne S y
    have hne_bot : renewalEncode S '' E ≠ ⊥ := (topPartitionOfBase hS P).ne_bot hC
    exact ⟨recurrentCylinderOne S,
      Finpartition.mem_bipartition_of_ne_bot (ne_bot_of_le_ne_bot hne_bot hsub), hsub⟩

lemma isOneSidedGenerator_topPartitionOfBase {S : Set ℕ} (hS : S.Nonempty)
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (renewalShift S) ν ν)
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν)
    (P : Finpartition (Set.univ : Set (RenewalSpace S))) :
    IsOneSidedGenerator (sGapShift S) (towerLift ν) (topPartitionOfBase hS P) := by
  classical
  let μ := towerLift ν
  let T := sGapShift S
  have : IsProbabilityMeasure μ := isProbabilityMeasure_towerLift hm
  have hμ : MeasurePreserving T μ μ := measurePreserving_sGapShift_towerLift hν hm
  have hzero : μ {zeroSeq S} = 0 := towerLift_zeroSeq_eq_zero ν
  have hnull : μ (cylinderOne S \ recurrentCylinderOne S) = 0 :=
    measure_sdiff_recurrentCylinderOne hμ hzero
  have hnull_iter (j : ℕ) : μ (T^[j] ⁻¹' (cylinderOne S \ recurrentCylinderOne S)) = 0 :=
    ((hμ.iterate j).measure_preimage
      ((measurableSet_cylinderOne S).diff
        (measurableSet_recurrentCylinderOne S)).nullMeasurableSet).trans hnull
  let Ptop := topPartitionOfBase hS P
  have href : Ptop ≤ Finpartition.bipartition (recurrentCylinderOne S) :=
    topPartitionOfBase_le_bipartition_rec hS P
  have hgen0 : IsOneSidedGenerator T μ (sGapCoordPart S) :=
    IsOneSidedGenerator.of_generateFrom_eq (generateFrom_sGapCoordPart_eq S)
  intro A hA ε hε
  obtain ⟨m, hm1, B₀, hB₀_meas, hB₀_lt⟩ := hgen0 hA hε
  let 𝒢_top := MeasurableSpace.generateFrom
    ((Ptop.dynamicalRefinement T m).parts : Set (Set (SGapSpace S)))
  let ℋ : MeasurableSpace (SGapSpace S) :=
    { MeasurableSet' := fun E => ∃ B : Set (SGapSpace S), MeasurableSet[𝒢_top] B ∧ μ (E ∆ B) = 0
      measurableSet_empty := ⟨∅, MeasurableSet.empty, by simp⟩
      measurableSet_compl := fun E ⟨B, hB, hEB⟩ => ⟨Bᶜ, hB.compl, by rwa [compl_symmDiff_compl]⟩
      measurableSet_iUnion := fun f hf => by
        choose g hg_meas hg_null using hf
        refine ⟨⋃ i : ℕ, g i, MeasurableSet.iUnion hg_meas, ?_⟩
        refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null hg_null)
        rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · rcases Set.mem_iUnion.mp hx1 with ⟨i, hxi⟩
          exact Set.mem_iUnion.mpr ⟨i, Or.inl ⟨hxi, fun hgi => hx2 (Set.mem_iUnion.mpr ⟨i, hgi⟩)⟩⟩
        · rcases Set.mem_iUnion.mp hx1 with ⟨i, hxi⟩
          exact Set.mem_iUnion.mpr ⟨i, Or.inr ⟨hxi, fun hfi => hx2 (Set.mem_iUnion.mpr ⟨i, hfi⟩)⟩⟩ }
  have hle_ℋ : MeasurableSpace.generateFrom
      (((sGapCoordPart S).dynamicalRefinement T m).parts : Set (Set (SGapSpace S))) ≤ ℋ := by
    have hdyn_le : ∀ k : ℕ, MeasurableSpace.generateFrom
        (((sGapCoordPart S).dynamicalRefinement T k).parts : Set (Set (SGapSpace S))) ≤
        MeasurableSpace.generateFrom
          (⋃ j < k, (((sGapCoordPart S).preimage (T^[j])).parts : Set (Set (SGapSpace S)))) := by
      intro k
      induction k with
      | zero =>
        refine MeasurableSpace.generateFrom_le fun U hU => ?_
        have hU_univ : U = Set.univ :=
          Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hU)
        rw [hU_univ]
        exact MeasurableSet.univ
      | succ k ih =>
        rw [Finpartition.dynamicalRefinement_succ]
        refine MeasurableSpace.generateFrom_le fun U hU => ?_
        rw [Finpartition.parts_inf, Finset.mem_coe, Finset.mem_erase, Finset.mem_image] at hU
        obtain ⟨_, ⟨U₁, U₂⟩, hU12, rfl⟩ := hU
        obtain ⟨hU1, hU2⟩ := Finset.mem_product.mp hU12
        have hU1_mem : U₁ ∈ ⋃ j < k + 1,
            (((sGapCoordPart S).preimage (T^[j])).parts : Set (Set (SGapSpace S))) := by
          refine Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨Nat.zero_lt_succ k, ?_⟩⟩
          simpa using hU1
        obtain ⟨_, V, hV, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hU2
        have hV_meas : @MeasurableSet (SGapSpace S)
            (MeasurableSpace.generateFrom
              (⋃ j < k, (((sGapCoordPart S).preimage (T^[j])).parts :
                Set (Set (SGapSpace S))))) V :=
          ih V (MeasurableSpace.measurableSet_generateFrom hV)
        have hT_meas : @Measurable (SGapSpace S) (SGapSpace S)
            (MeasurableSpace.generateFrom
              (⋃ j < k + 1, (((sGapCoordPart S).preimage (T^[j])).parts :
                Set (Set (SGapSpace S)))))
            (MeasurableSpace.generateFrom
              (⋃ j < k, (((sGapCoordPart S).preimage (T^[j])).parts :
                Set (Set (SGapSpace S))))) T := by
          refine @measurable_generateFrom (SGapSpace S) (SGapSpace S)
            (MeasurableSpace.generateFrom
              (⋃ j < k + 1, (((sGapCoordPart S).preimage (T^[j])).parts :
                Set (Set (SGapSpace S)))))
            (⋃ j < k, (((sGapCoordPart S).preimage (T^[j])).parts :
              Set (Set (SGapSpace S)))) T fun Z hZ => ?_
          rcases Set.mem_iUnion.mp hZ with ⟨j, hZj⟩
          rcases Set.mem_iUnion.mp hZj with ⟨hjk, hZpart⟩
          rw [Finset.mem_coe] at hZpart
          rcases (T ⁻¹' Z).eq_empty_or_nonempty with h0 | hne
          · rw [h0]; exact @MeasurableSet.empty _
              (MeasurableSpace.generateFrom
                (⋃ j < k + 1, (((sGapCoordPart S).preimage (T^[j])).parts :
                  Set (Set (SGapSpace S)))))
          · have hmemZ : T ⁻¹' Z ∈ (((sGapCoordPart S).preimage (T^[j + 1])).parts :
                Set (Set (SGapSpace S))) := by
              have hcomp : T^[j + 1] = T^[j] ∘ T := Function.iterate_succ T j
              rw [Finset.mem_coe, hcomp, Finpartition.preimage_comp,
                Finpartition.mem_parts_preimage_iff]
              exact ⟨hne.ne_empty, Z, hZpart, rfl⟩
            exact @MeasurableSpace.measurableSet_generateFrom _
              (⋃ j < k + 1, (((sGapCoordPart S).preimage (T^[j])).parts :
                Set (Set (SGapSpace S)))) _
              (Set.mem_iUnion.mpr ⟨j + 1,
                Set.mem_iUnion.mpr ⟨Nat.succ_lt_succ hjk, hmemZ⟩⟩)
        exact (@MeasurableSet.inter _
          (MeasurableSpace.generateFrom
            (⋃ j < k + 1, (((sGapCoordPart S).preimage (T^[j])).parts :
              Set (Set (SGapSpace S))))) _ _
          (MeasurableSpace.measurableSet_generateFrom hU1_mem) (hT_meas hV_meas))
    have hsub_ℋ : MeasurableSpace.generateFrom
        (⋃ j < m, (((sGapCoordPart S).preimage (T^[j])).parts : Set (Set (SGapSpace S)))) ≤ ℋ := by
      refine MeasurableSpace.generateFrom_le fun F hF => ?_
      rcases Set.mem_iUnion.mp hF with ⟨j, hFj⟩
      rcases Set.mem_iUnion.mp hFj with ⟨hjm, hFpart⟩
      rw [Finset.mem_coe] at hFpart
      obtain ⟨_, W, hW, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hFpart
      have hrec_𝒢 : MeasurableSet[𝒢_top] (T^[j] ⁻¹' recurrentCylinderOne S) := by
        have hsup : (⋃ C ∈ Ptop.parts, C) = Set.univ := by
          simpa [Finset.sup_id_set_eq_sUnion] using Ptop.sup_parts
        have hrec_eq : recurrentCylinderOne S =
            ⋃ C ∈ Ptop.parts.filter (fun C => C ⊆ recurrentCylinderOne S), C := by
          ext x
          simp only [mem_iUnion, Finset.mem_filter, exists_prop]
          constructor
          · intro hx
            obtain ⟨C, hCP, hxC⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
            refine ⟨C, ⟨hCP, ?_⟩, hxC⟩
            obtain ⟨U, hU, hCU⟩ := href hCP
            have hUmem : U ∈ ({recurrentCylinderOne S, (recurrentCylinderOne S)ᶜ} :
                Finset (Set (SGapSpace S))) :=
              Finset.mem_of_mem_erase
                (Finpartition.parts_bipartition (recurrentCylinderOne S) ▸ hU)
            rcases Finset.mem_insert.mp hUmem with rfl | hU'
            · exact hCU
            · rw [Finset.mem_singleton.mp hU'] at hCU
              exact False.elim (hCU hxC hx)
          · rintro ⟨C, ⟨_, hsub⟩, hxC⟩
            exact hsub hxC
        rw [hrec_eq, Set.preimage_iUnion₂]
        refine @Finset.measurableSet_biUnion (SGapSpace S) (Set (SGapSpace S)) 𝒢_top _ _
          fun C hC => ?_
        have hCP : C ∈ Ptop.parts := (Finset.mem_filter.mp hC).1
        rcases (T^[j] ⁻¹' C).eq_empty_or_nonempty with h0 | hne
        · rw [h0]; exact @MeasurableSet.empty _ 𝒢_top
        · have hmem : T^[j] ⁻¹' C ∈ (((Ptop.preimage (T^[j])).parts :
              Set (Set (SGapSpace S)))) := by
            rw [Finset.mem_coe, Finpartition.mem_parts_preimage_iff]
            exact ⟨hne.ne_empty, C, hCP, rfl⟩
          exact generateFrom_parts_le_of_le
            (dynamicalRefinement_le_preimage_iterate_univ Ptop T hjm) _
            (MeasurableSpace.measurableSet_generateFrom hmem)
      have hdiff_null :
          μ ((T^[j] ⁻¹' cylinderOne S) ∆ (T^[j] ⁻¹' recurrentCylinderOne S)) = 0 := by
        have hsub : (T^[j] ⁻¹' cylinderOne S) ∆ (T^[j] ⁻¹' recurrentCylinderOne S) ⊆
            T^[j] ⁻¹' (cylinderOne S \ recurrentCylinderOne S) := by
          intro x hx
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1, h2⟩
          · exact False.elim (h2 h1.1)
        exact measure_mono_null hsub (hnull_iter j)
      have hWmem : W ∈ ({cylinderOne S, (cylinderOne S)ᶜ} : Finset (Set (SGapSpace S))) :=
        Finset.mem_of_mem_erase (Finpartition.parts_bipartition (cylinderOne S) ▸ hW)
      rcases Finset.mem_insert.mp hWmem with rfl | hW'
      · exact ⟨T^[j] ⁻¹' recurrentCylinderOne S, hrec_𝒢, hdiff_null⟩
      · rw [Finset.mem_singleton.mp hW', Set.preimage_compl]
        exact ⟨(T^[j] ⁻¹' recurrentCylinderOne S)ᶜ, hrec_𝒢.compl,
          by rwa [compl_symmDiff_compl]⟩
    exact (hdyn_le m).trans hsub_ℋ
  obtain ⟨B, hB_meas, hB₀B⟩ := hle_ℋ B₀ hB₀_meas
  refine ⟨m, hm1, B, hB_meas, ?_⟩
  have hsub : A ∆ B ⊆ (A ∆ B₀) ∪ (B₀ ∆ B) := symmDiff_triangle A B₀ B
  have hle_sum : μ (A ∆ B) ≤ μ (A ∆ B₀) + μ (B₀ ∆ B) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  rw [hB₀B, add_zero] at hle_sum
  exact hle_sum.trans_lt hB₀_lt

lemma topPartitionOfBase_condEntropy_eq {S : Set ℕ} (hS : S.Nonempty)
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν)
    {P : Finpartition (Set.univ : Set (RenewalSpace S))}
    (hP : ∀ E ∈ P.parts, MeasurableSet E)
    {G : Finpartition (Set.univ : Set (SGapSpace S))}
    (hG : ∀ B ∈ G.parts, MeasurableSet B) :
    let μ := towerLift ν
    let Ptop := topPartitionOfBase hS P
    condPartitionEntropy μ Ptop (G ⊓ Finpartition.bipartition (recurrentCylinderOne S)) =
      (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ *
        condPartitionEntropy ν P (G.preimage (renewalEncode S)) := by
  classical
  intro μ Ptop
  have : IsProbabilityMeasure μ := isProbabilityMeasure_towerLift hm
  let c : ℝ := (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹
  let Rec := recurrentCylinderOne S
  let Brec := Finpartition.bipartition Rec
  let G' := G ⊓ Brec
  have hPtop_meas : ∀ C ∈ Ptop.parts, MeasurableSet C :=
    fun _ hC => measurableSet_of_mem_topPartitionOfBase hS hP hC
  have hBrec_meas : ∀ B ∈ Brec.parts, MeasurableSet B :=
    fun _ hB =>
      Finpartition.measurableSet_of_mem_bipartition (measurableSet_recurrentCylinderOne S) hB
  have hG'_meas : ∀ B ∈ G'.parts, MeasurableSet B :=
    fun _ hB => Finpartition.measurableSet_of_mem_inf hG hBrec_meas hB
  let Q := G.preimage (renewalEncode S)
  have hQ_meas : ∀ D ∈ Q.parts, MeasurableSet D :=
    fun _ hD => Finpartition.measurableSet_of_mem_preimage hG (measurable_renewalEncode S) hD
  have hfiber (P₀ : Finpartition (Set.univ : Set (SGapSpace S)))
      (hP₀ : ∀ C ∈ P₀.parts, MeasurableSet C)
      (Q₀ : Finpartition (Set.univ : Set (SGapSpace S)))
      (hQ₀ : ∀ B ∈ Q₀.parts, MeasurableSet B) :
      condPartitionEntropy μ P₀ Q₀ =
        ∑ B ∈ Q₀.parts, μ.real B * ∑ C ∈ P₀.parts, Real.negMulLog (μ.real (C ∩ B) / μ.real B) := by
    rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def,
      sum_parts_inf_univ P₀ Q₀ _ (by simp), Finset.sum_comm]
    have hterm (B : Set (SGapSpace S)) (hB : B ∈ Q₀.parts) :
        ∑ C ∈ P₀.parts, Real.negMulLog (μ.real (C ∩ B)) =
          Real.negMulLog (μ.real B) +
            μ.real B * ∑ C ∈ P₀.parts, Real.negMulLog (μ.real (C ∩ B) / μ.real B) := by
      by_cases hB0 : μ.real B = 0
      · have hCB0 (C : Set (SGapSpace S)) : μ.real (C ∩ B) = 0 := le_antisymm
          ((measureReal_mono (μ := μ) Set.inter_subset_right).trans_eq hB0) measureReal_nonneg
        rw [Finset.sum_eq_zero fun C _ => by rw [hCB0 C, Real.negMulLog_zero], hB0,
          Real.negMulLog_zero, zero_add, zero_mul]
      · have hexp (C : Set (SGapSpace S)) (_ : C ∈ P₀.parts) :
            Real.negMulLog (μ.real (C ∩ B)) =
              (μ.real (C ∩ B) / μ.real B) * Real.negMulLog (μ.real B) +
                μ.real B * Real.negMulLog (μ.real (C ∩ B) / μ.real B) := by
          conv_lhs =>
            rw [show μ.real (C ∩ B) = μ.real B * (μ.real (C ∩ B) / μ.real B) from
              (mul_div_cancel₀ _ hB0).symm]
          exact Real.negMulLog_mul _ _
        have hsum1 : ∑ C ∈ P₀.parts, μ.real (C ∩ B) = μ.real B := by
          have hsup : (⋃ C ∈ P₀.parts, C) = Set.univ := by
            simpa [Finset.sup_id_set_eq_sUnion] using P₀.sup_parts
          have hunion : (⋃ C ∈ P₀.parts, C ∩ B) = B := Set.Subset.antisymm
            (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right) fun x hxB =>
              let ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
              Set.mem_iUnion₂.mpr ⟨C, hC, hxC, hxB⟩
          conv_rhs => rw [← hunion]
          exact (measureReal_biUnion_finset (μ := μ) (f := fun C => C ∩ B)
            (fun _ h₁ _ h₂ hne => (P₀.disjoint h₁ h₂ hne).mono
              Set.inter_subset_left Set.inter_subset_left)
            (fun C hC => (hP₀ C hC).inter (hQ₀ B hB))).symm
        rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
          hsum1, div_self hB0, one_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_sub_cancel_left]
  have hfiber_ν :
      condPartitionEntropy ν P Q =
        ∑ D ∈ Q.parts, ν.real D * ∑ E ∈ P.parts, Real.negMulLog (ν.real (E ∩ D) / ν.real D) := by
    rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def,
      sum_parts_inf_univ P Q _ (by simp), Finset.sum_comm]
    have hterm (D : Set (RenewalSpace S)) (hD : D ∈ Q.parts) :
        ∑ E ∈ P.parts, Real.negMulLog (ν.real (E ∩ D)) =
          Real.negMulLog (ν.real D) +
            ν.real D * ∑ E ∈ P.parts, Real.negMulLog (ν.real (E ∩ D) / ν.real D) := by
      by_cases hD0 : ν.real D = 0
      · have hED0 (E : Set (RenewalSpace S)) : ν.real (E ∩ D) = 0 := le_antisymm
          ((measureReal_mono (μ := ν) Set.inter_subset_right).trans_eq hD0) measureReal_nonneg
        rw [Finset.sum_eq_zero fun E _ => by rw [hED0 E, Real.negMulLog_zero], hD0,
          Real.negMulLog_zero, zero_add, zero_mul]
      · have hexp (E : Set (RenewalSpace S)) (_ : E ∈ P.parts) :
            Real.negMulLog (ν.real (E ∩ D)) =
              (ν.real (E ∩ D) / ν.real D) * Real.negMulLog (ν.real D) +
                ν.real D * Real.negMulLog (ν.real (E ∩ D) / ν.real D) := by
          conv_lhs =>
            rw [show ν.real (E ∩ D) = ν.real D * (ν.real (E ∩ D) / ν.real D) from
              (mul_div_cancel₀ _ hD0).symm]
          exact Real.negMulLog_mul _ _
        have hsum1 : ∑ E ∈ P.parts, ν.real (E ∩ D) = ν.real D := by
          have hsup : (⋃ E ∈ P.parts, E) = Set.univ := by
            simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
          have hunion : (⋃ E ∈ P.parts, E ∩ D) = D := Set.Subset.antisymm
            (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right) fun y hyD =>
              let ⟨E, hE, hyE⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ y)
              Set.mem_iUnion₂.mpr ⟨E, hE, hyE, hyD⟩
          conv_rhs => rw [← hunion]
          exact (measureReal_biUnion_finset (μ := ν) (f := fun E => E ∩ D)
            (fun _ h₁ _ h₂ hne => (P.disjoint h₁ h₂ hne).mono
              Set.inter_subset_left Set.inter_subset_left)
            (fun E hE => (hP E hE).inter (hQ_meas D hD))).symm
        rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
          hsum1, div_self hD0, one_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_sub_cancel_left]
  rw [hfiber Ptop hPtop_meas G' hG'_meas, hfiber_ν, Finset.mul_sum]
  let GRec := G'.parts.filter fun B => B ⊆ Rec
  have hG'_split :
      ∑ B ∈ G'.parts, μ.real B *
        ∑ C ∈ Ptop.parts, Real.negMulLog (μ.real (C ∩ B) / μ.real B) =
      ∑ B ∈ GRec, μ.real B *
        ∑ C ∈ Ptop.parts, Real.negMulLog (μ.real (C ∩ B) / μ.real B) := by
    rw [← Finset.sum_filter_add_sum_filter_not G'.parts (fun B => B ⊆ Rec)]
    have hrest :
        ∑ B ∈ G'.parts.filter (fun B => ¬B ⊆ Rec), μ.real B *
          ∑ C ∈ Ptop.parts, Real.negMulLog (μ.real (C ∩ B) / μ.real B) = 0 := by
      refine Finset.sum_eq_zero fun B hB => ?_
      obtain ⟨hBG', hBnot⟩ := Finset.mem_filter.mp hB
      have hBsub_compl : B ⊆ Recᶜ := by
        obtain ⟨W, hW, hBW⟩ := (inf_le_right : G' ≤ Brec) hBG'
        have hWmem : W ∈ ({Rec, Recᶜ} : Finset (Set (SGapSpace S))) :=
          Finset.mem_of_mem_erase (Finpartition.parts_bipartition Rec ▸ hW)
        rcases Finset.mem_insert.mp hWmem with rfl | hW'
        · exact absurd hBW hBnot
        · rwa [Finset.mem_singleton.mp hW'] at hBW
      have hinner :
          ∑ C ∈ Ptop.parts, Real.negMulLog (μ.real (C ∩ B) / μ.real B) = 0 := by
        rw [Finset.sum_eq_single Recᶜ]
        · have hinter : Recᶜ ∩ B = B := Set.inter_eq_right.mpr hBsub_compl
          rw [hinter]
          by_cases hB0 : μ.real B = 0
          · simp [hB0]
          · simp [div_self hB0]
        · intro C hC hCne
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact absurd rfl hCne
          · rcases Finset.mem_image.mp hC' with ⟨E, _, rfl⟩
            have hdisj : Disjoint (renewalEncode S '' E) B := by
              rw [Set.disjoint_left]
              intro x hx1 hx2
              rcases hx1 with ⟨y, _, rfl⟩
              exact hBsub_compl hx2 (renewalEncode_mem_recurrentCylinderOne S y)
            rw [hdisj.inter_eq, measureReal_empty, zero_div, Real.negMulLog_zero]
        · intro hnot
          exact absurd (Finset.mem_insert_self _ _) hnot
      rw [hinner, mul_zero]
    rw [hrest, add_zero]
  rw [hG'_split]
  have hGRec_eq : GRec = Q.parts.image (renewalEncode S '' ·) := by
    ext B
    simp only [GRec, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hBG', hBRec⟩
      rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image] at hBG'
      obtain ⟨hBne, ⟨A, W⟩, hAW, rfl⟩ := hBG'
      obtain ⟨hAG, hWB⟩ := Finset.mem_product.mp hAW
      have hW_eq : W = Rec := by
        have hWmem : W ∈ ({Rec, Recᶜ} : Finset (Set (SGapSpace S))) :=
          Finset.mem_of_mem_erase (Finpartition.parts_bipartition Rec ▸ hWB)
        rcases Finset.mem_insert.mp hWmem with rfl | hW'
        · rfl
        · rw [Finset.mem_singleton.mp hW'] at hWB hBRec hBne
          exfalso
          apply hBne
          rw [Set.bot_eq_empty, Set.eq_empty_iff_forall_notMem]
          intro x hx
          exact hx.2 (hBRec hx)
      subst hW_eq
      let D := renewalEncode S ⁻¹' A
      have hD_eq : renewalEncode S '' D = A ∩ Rec := by
        ext x
        simp only [D, mem_image, mem_preimage, mem_inter_iff]
        refine ⟨?_, fun ⟨hxA, hxRec⟩ =>
          ⟨renewalDecode S hS x, ?_, renewalEncode_renewalDecode hS hxRec⟩⟩
        · rintro ⟨y, hyA, rfl⟩
          exact ⟨hyA, renewalEncode_mem_recurrentCylinderOne S y⟩
        · rwa [renewalEncode_renewalDecode hS hxRec]
      have hDne : D ≠ ⊥ := by
        intro hbot
        apply hBne
        rw [Set.bot_eq_empty] at hbot ⊢
        rw [← hD_eq, hbot, Set.image_empty]
      refine ⟨D, ?_, hD_eq⟩
      exact Finpartition.mem_parts_preimage_iff.mpr ⟨hDne, A, hAG, rfl⟩
    · rintro ⟨D, hDQ, rfl⟩
      obtain ⟨hDne, A, hAG, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hDQ
      have himg_eq : renewalEncode S '' (renewalEncode S ⁻¹' A) = A ∩ Rec := by
        ext x
        simp only [mem_image, mem_preimage, mem_inter_iff]
        refine ⟨?_, fun ⟨hxA, hxRec⟩ =>
          ⟨renewalDecode S hS x, ?_, renewalEncode_renewalDecode hS hxRec⟩⟩
        · rintro ⟨y, hyA, rfl⟩
          exact ⟨hyA, renewalEncode_mem_recurrentCylinderOne S y⟩
        · rwa [renewalEncode_renewalDecode hS hxRec]
      refine ⟨?_, ?_⟩
      · rw [himg_eq, Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image]
        refine ⟨?_, ⟨A, Rec⟩, Finset.mem_product.mpr ⟨hAG, ?_⟩, rfl⟩
        · intro hbot
          apply hDne
          have hbot' : A ∩ Rec = ∅ := hbot
          exact Set.image_eq_empty.mp (himg_eq.trans hbot')
        · exact Finpartition.mem_bipartition_of_ne_bot fun hbot => by
            apply hDne
            have hbot' : Rec = ∅ := hbot
            have hempty : renewalEncode S '' (renewalEncode S ⁻¹' A) = ∅ := by
              rw [himg_eq, hbot', Set.inter_empty]
            exact Set.image_eq_empty.mp hempty
      · rintro _ ⟨y, _, rfl⟩
        exact renewalEncode_mem_recurrentCylinderOne S y
  rw [hGRec_eq, Finset.sum_image (fun D₁ _ D₂ _ h => (renewalEncode_injective S).image_injective h)]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hD_meas := hQ_meas D hD
  have hB_meas : μ.real (renewalEncode S '' D) = c * ν.real D := by
    dsimp only [c]
    exact towerLift_real_image_renewalEncode hm hD_meas
  have hinner_D :
      ∑ C ∈ Ptop.parts,
        Real.negMulLog (μ.real (C ∩ (renewalEncode S '' D)) / μ.real (renewalEncode S '' D)) =
      ∑ E ∈ P.parts, Real.negMulLog (ν.real (E ∩ D) / ν.real D) := by
    dsimp only [Ptop, topPartitionOfBase]
    rw [Finset.sum_insert]
    · have hcompl_zero :
          Real.negMulLog
            (μ.real (Recᶜ ∩ (renewalEncode S '' D)) / μ.real (renewalEncode S '' D)) = 0 := by
        have hdisj : Disjoint Recᶜ (renewalEncode S '' D) := by
          rw [Set.disjoint_left]
          rintro x hx1 ⟨y, _, rfl⟩
          exact hx1 (renewalEncode_mem_recurrentCylinderOne S y)
        rw [hdisj.inter_eq, measureReal_empty, zero_div, Real.negMulLog_zero]
      rw [hcompl_zero, zero_add,
        Finset.sum_image (fun E₁ _ E₂ _ h => (renewalEncode_injective S).image_injective h)]
      refine Finset.sum_congr rfl fun E hE => ?_
      have hinter_img :
          (renewalEncode S '' E) ∩ (renewalEncode S '' D) = renewalEncode S '' (E ∩ D) :=
        (Set.image_inter (renewalEncode_injective S)).symm
      rw [hinter_img, towerLift_real_image_renewalEncode hm ((hP E hE).inter hD_meas), hB_meas]
      have hc_pos : 0 < c := inv_pos.mpr
        (lt_of_lt_of_le zero_lt_one (one_le_integral_returnTime hm))
      rw [mul_div_mul_left _ _ hc_pos.ne']
    · simp only [Finset.mem_image]
      rintro ⟨E, _, hEq⟩
      have h0 : zeroSeq S ∈ Recᶜ := by
        intro hz
        have htrue : (zeroSeq S : ℕ → Bool) 0 = true := hz.1
        simp [coe_zeroSeq] at htrue
      have hmem_img : zeroSeq S ∈ renewalEncode S '' E := by
        simpa [Rec, ← hEq] using h0
      rcases hmem_img with ⟨y, _, hyz⟩
      have htrue : (zeroSeq S : ℕ → Bool) 0 = true :=
        hyz ▸ renewalEncodeSeq_zero S y
      simp [coe_zeroSeq] at htrue
  rw [hinner_D, hB_meas]
  dsimp only [c]
  ring

end Papers.arxiv_2606_17031

end
