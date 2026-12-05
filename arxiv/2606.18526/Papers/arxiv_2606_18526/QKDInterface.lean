module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio F. G. Buono, "From Bits to
   Mixed-Radix Keys: Horner Decomposition, Uniform Sampling, and the Information-Theoretic QKD
   Interface of the MR-OTP", arXiv:2606.18526 (v1), https://arxiv.org/abs/2606.18526v1, DOI:
   https://doi.org/10.5281/zenodo.20723997. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2606_18526.Horner
public import Papers.arxiv_2606_18526.RejectionSampling
public import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Independence.InfinitePi

/-!
# End-to-End QKD Interface, Multi-Session Partition Key Rolling, and Dynamic Key Rolling

Formalization of Sections 4 and 6 of Fabio F. G. Buono, *"From Bits to Mixed-Radix Keys: Horner
Decomposition, Uniform Sampling, and the Information-Theoretic QKD Interface of the MR-OTP"*
(`arXiv:2606.18526v1`).

## Main declarations

* `idealQkdStreamMeasure`, `IdealQKDSource`, `extractBitBlock`, `chunkBitStream`,
  `qkdExtractKey`, `qkdExtractKeyOn`, `prop_stage2_uniformity`, `thm_e2e_perfect_secrecy`,
  `rem_qkd_rate`: ideal QKD bit-stream model, Stage 2 key extraction uniformity and digit
  independence, end-to-end single-session Shannon perfect secrecy, and QKD bit consumption rate.
* `IsPartitionPadSchedule`, `thm_multisession_key_indep`, `thm_multisession_perfect_secrecy`,
  `IsPartitionRolling`, `thm_multisession_random_bases_perfect_secrecy`: multi-session partition
  key rolling and perfect secrecy across fixed and random session base schedules.
* `dynamicBaseSeq`, `dynamicBaseSeq_forward_exposure`, `HasDynamicRollingInvariant`,
  `hasDynamicRollingInvariant_of_fresh_qkd_pads`, `sessionTotalKeyBits`, `baseOverheadFraction`,
  `baseOverheadFraction_binary_eq_one`: dynamic key rolling invariant formulation and base
  transmission overhead.

## Source correspondence

* `sec:qkd`, `ass:qkd`, `prop:stage2`, `thm:e2e`: `IdealQKDSource`, `prop_stage2_uniformity`,
  `thm_e2e_perfect_secrecy`, `rem_qkd_rate`.
* `sec:rolling`, `def:partition-rolling`, `thm:multisession`, `op:dynamic`:
  `IsPartitionPadSchedule`, `IsPartitionRolling`, `thm_multisession_key_indep`,
  `thm_multisession_perfect_secrecy`, `thm_multisession_random_bases_perfect_secrecy`,
  `dynamicBaseSeq`, `HasDynamicRollingInvariant`, `hasDynamicRollingInvariant_of_fresh_qkd_pads`,
  `sessionTotalKeyBits`, `baseOverheadFraction`.

## Formalization Notes

None.

All statements are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_18526

/-! ### Shared Private Helpers -/

private lemma measure_ext_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {μ ν : Measure α} (h : ∀ x : α, μ {x} = ν {x}) : μ = ν := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  refine Measure.ext fun s _ ↦ ?_
  rw [show s = ((Finset.univ.filter (· ∈ s) : Finset α) : Set α) by ext x; simp,
    ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ h x

private lemma measurable_into_countable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Countable β] {f : Ω → β} (hf : ∀ y : β, MeasurableSet (f ⁻¹' {y})) : Measurable f :=
  fun s _ ↦ by
    rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
    exact MeasurableSet.biUnion (Set.to_countable s) fun y _ ↦ hf y

private lemma blockSigma_le_comap_stream {Ω ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (Z : ∀ i, Ω → β i) (S : Set ι) :
    TauCeti.Probability.blockSigma Z S ≤
      MeasurableSpace.comap (fun ω i ↦ Z i ω) inferInstance := by
  rw [TauCeti.Probability.blockSigma_def, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  exact iSup₂_le fun i _ ↦ le_iSup_of_le i (by rw [MeasurableSpace.comap_comp]; exact le_rfl)

private lemma indepFun_of_countable_slice {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [Countable β] [DiscreteMeasurableSpace β] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β} (hU : Measurable U) (hV : Measurable V)
    {w : β → ℝ≥0∞}
    (hslice : ∀ A, MeasurableSet A → ∀ y, P (U ⁻¹' A ∩ V ⁻¹' {y}) = P (U ⁻¹' A) * w y) :
    (∀ y : β, P (V ⁻¹' {y}) = w y) ∧ U ⟂ᵢ[P] V := by
  have hV_s : ∀ y, P (V ⁻¹' {y}) = w y := fun y ↦ by
    simpa [measure_univ] using hslice Set.univ MeasurableSet.univ y
  refine ⟨hV_s,
    ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mpr fun A B hA _ ↦ ?_⟩
  have hd₁ : B.PairwiseDisjoint (fun y ↦ U ⁻¹' A ∩ V ⁻¹' {y}) := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hd₂ : B.PairwiseDisjoint (fun y ↦ V ⁻¹' {y}) := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [show U ⁻¹' A ∩ V ⁻¹' B = ⋃ y ∈ B, (U ⁻¹' A ∩ V ⁻¹' {y}) by ext ω; simp,
    measure_biUnion (Set.to_countable B) hd₁
      (fun y _ ↦ (hU hA).inter (hV (measurableSet_singleton y))),
    show V ⁻¹' B = ⋃ y ∈ B, V ⁻¹' {y} by ext ω; simp,
    measure_biUnion (Set.to_countable B) hd₂ (fun y _ ↦ hV (measurableSet_singleton y))]
  simp_rw [hslice A hA, hV_s, ENNReal.tsum_mul_left]

private lemma indepFun_prod_left_of_indep_prod_right {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β} {W : Ω → γ}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (hU_VW : U ⟂ᵢ[P] (fun ω ↦ (V ω, W ω))) (hV_W : V ⟂ᵢ[P] W) :
    (fun ω ↦ (U ω, V ω)) ⟂ᵢ[P] W := by
  have h1 := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable
    (hV.prodMk hW).aemeasurable).mp hU_VW
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable
    hW.aemeasurable).mp hV_W] at h1
  let e := MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ)
  have hjoint :
      P.map (fun ω ↦ ((U ω, V ω), W ω)) = ((P.map U).prod (P.map V)).prod (P.map W) := by
    rw [show (fun ω ↦ ((U ω, V ω), W ω)) = e.symm ∘ fun ω ↦ (U ω, (V ω, W ω)) from rfl,
      ← Measure.map_map e.symm.measurable (hU.prodMk (hV.prodMk hW)), h1,
      ← Measure.prodAssoc_prod, Measure.map_map e.symm.measurable e.measurable]; simp [e]
  have hUV := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable
    hV.aemeasurable).mp (hU_VW.comp measurable_id measurable_fst)
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (hU.prodMk hV).aemeasurable
    hW.aemeasurable, hjoint, ← hUV]

private lemma cond_preimage_eq_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β}
    (hind : U ⟂ᵢ[P] V) {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hV : Measurable V) (ht0 : P (V ⁻¹' t) ≠ 0) :
    P[U ⁻¹' s | V ⁻¹' t] = P (U ⁻¹' s) ∧ (P[|V ⁻¹' t]).real (U ⁻¹' s) = P.real (U ⁻¹' s) := by
  have hc : P[U ⁻¹' s | V ⁻¹' t] = P (U ⁻¹' s) := by
    rw [ProbabilityTheory.cond_apply (hV ht), Set.inter_comm,
      ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind s t hs ht,
      mul_comm (P (U ⁻¹' s)), ← mul_assoc, ENNReal.inv_mul_cancel ht0 (measure_ne_top P _),
      one_mul]
  exact ⟨hc, by rw [Measure.real, Measure.real, hc]⟩

private lemma indepFun_of_uniform_bijection_mask {Ω κ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace κ] [Fintype κ] [Nonempty κ] [DiscreteMeasurableSpace κ] {P : Measure Ω}
    [IsProbabilityMeasure P] {M K : Ω → κ} (hM : Measurable M) (hK : Measurable K)
    (hK_unif : P.map K = Measure.uniformOfFinset (Finset.univ : Finset κ))
    (hind : M ⟂ᵢ[P] K) (enc : κ → κ → κ) (henc : ∀ m, Function.Bijective (enc m)) :
    let C : Ω → κ := fun ω ↦ enc (M ω) (K ω)
    P.map C = Measure.uniformOfFinset (Finset.univ : Finset κ) ∧ M ⟂ᵢ[P] C := by
  intro C
  have hC : Measurable C :=
    (measurable_of_finite (fun p : κ × κ ↦ enc p.1 p.2)).comp (hM.prodMk hK)
  have hjoint : P.map (fun ω ↦ (M ω, K ω)) =
      (P.map M).prod (Measure.uniformOfFinset (Finset.univ : Finset κ)) := by
    rw [← hK_unif]; exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hM.aemeasurable hK.aemeasurable).mp hind
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset κ)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
  obtain ⟨hC_s, hMC⟩ := indepFun_of_countable_slice hM hC
    (w := fun _ ↦ (Fintype.card κ : ℝ≥0∞)⁻¹) fun A hA c ↦ by
      let E : Set (κ × κ) := {p | p.1 ∈ A ∧ enc p.1 p.2 = c}
      have hE : MeasurableSet E := (measurable_fst hA).inter
        ((measurable_of_finite (fun q : κ × κ ↦ enc q.1 q.2)) (measurableSet_singleton c))
      rw [show M ⁻¹' A ∩ C ⁻¹' {c} = (fun ω ↦ (M ω, K ω)) ⁻¹' E by ext ω; simp [E, C],
        ← Measure.map_apply (hM.prodMk hK) hE, hjoint, Measure.prod_apply hE]
      have hsec : ∀ m : κ, Measure.uniformOfFinset (Finset.univ : Finset κ) (Prod.mk m ⁻¹' E) =
          A.indicator (fun _ ↦ (Fintype.card κ : ℝ≥0∞)⁻¹) m := fun m ↦ by
        by_cases hm : m ∈ A
        · obtain ⟨k₀, hk₀, huniq⟩ := (henc m).existsUnique c
          rw [show Prod.mk m ⁻¹' E = {k₀} by
              ext k; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, hm, true_and,
                Set.mem_singleton_iff]; exact ⟨fun h ↦ huniq k h, fun h ↦ h ▸ hk₀⟩,
            Set.indicator_of_mem hm,
            Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ]
        · rw [show Prod.mk m ⁻¹' E = ∅ by ext k; simp [E, hm], measure_empty,
            Set.indicator_of_notMem hm]
      simp_rw [hsec]
      rw [lintegral_indicator hA, setLIntegral_const, Measure.map_apply hM hA, mul_comm]
  refine ⟨measure_ext_of_finite fun c ↦ ?_, hMC⟩
  rw [Measure.map_apply hC (measurableSet_singleton c), hC_s c,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ]

/-! ### Stage 1: Ideal QKD Bit Stream and Disjoint Blocks -/

/-- Canonical infinite product measure on raw QKD bit streams `ℕ → Bool`. -/
def idealQkdStreamMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)
/-- Definitional unfolding of `idealQkdStreamMeasure`. -/
theorem idealQkdStreamMeasure_def : idealQkdStreamMeasure =
    Measure.infinitePi fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool) := by rfl

instance instIsProbabilityMeasureIdealQkdStreamMeasure :
    IsProbabilityMeasure idealQkdStreamMeasure := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
  rw [idealQkdStreamMeasure_def]; infer_instance

/-- Ideal QKD source: mutually independent, uniformly distributed measurable bits on `(Ω, P)`. -/
def IdealQKDSource {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → Bool) (P : Measure Ω) : Prop :=
  (∀ n, Measurable (X n)) ∧ iIndepFun X P ∧
    ∀ n, P.map (X n) = Measure.uniformOfFinset (Finset.univ : Finset Bool)
/-- Definitional unfolding of `IdealQKDSource`. -/
theorem IdealQKDSource_def {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → Bool) (P : Measure Ω) :
    IdealQKDSource X P ↔ (∀ n, Measurable (X n)) ∧ iIndepFun X P ∧
      ∀ n, P.map (X n) = Measure.uniformOfFinset (Finset.univ : Finset Bool) := Iff.rfl

/-- The coordinate projections on `(ℕ → Bool, idealQkdStreamMeasure)` form an `IdealQKDSource`. -/
theorem idealQkdStreamMeasure_isIdealQKDSource :
    IdealQKDSource (fun n (ω : ℕ → Bool) ↦ ω n) idealQkdStreamMeasure := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
  refine ⟨fun n ↦ measurable_pi_apply n, ?_, fun n ↦ ?_⟩
  · rw [idealQkdStreamMeasure_def]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
  · rw [idealQkdStreamMeasure_def, Measure.infinitePi_map_eval]

/-- The joint law of an `IdealQKDSource` is `idealQkdStreamMeasure`. -/
theorem IdealQKDSource.map_stream_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Bool} (hX : IdealQKDSource X P) :
    P.map (fun ω n ↦ X n ω) = idealQkdStreamMeasure := by
  rw [idealQkdStreamMeasure_def,
    (ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map hX.1).mp hX.2.1]
  exact congrArg Measure.infinitePi (funext hX.2.2)

/-- Selecting coordinates along an injection `e : ℕ → ℕ` preserves `IdealQKDSource`. -/
theorem IdealQKDSource.precomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Bool} (hX : IdealQKDSource X P) {e : ℕ → ℕ} (he : Function.Injective e) :
    IdealQKDSource (fun n ↦ X (e n)) P :=
  ⟨fun n ↦ hX.1 (e n), hX.2.1.precomp he, fun n ↦ hX.2.2 (e n)⟩

/-- Pairwise disjoint blocks of an independent family generate mutually independent σ-algebras. -/
theorem iIndep_blockSigma_of_disjoint {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {Z : ∀ i, Ω → β i} (hZ_ind : iIndepFun Z P) (hZ_meas : ∀ i, Measurable (Z i))
    {S : κ → Set ι} (hS : Pairwise fun t₁ t₂ ↦ Disjoint (S t₁) (S t₂)) :
    iIndep (fun t ↦ TauCeti.Probability.blockSigma Z (S t)) P := by
  classical
  rw [ProbabilityTheory.iIndep_iff]
  intro s; induction s using Finset.induction_on with
  | empty => intro _ _; simp [measure_univ]
  | @insert a s ha ih =>
    intro f hf
    have hdisj : Disjoint (S a) (⋃ t ∈ s, S t) :=
      Set.disjoint_iUnion₂_right.mpr fun t ht ↦ hS fun h ↦ ha (h ▸ ht)
    have hfs : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ t ∈ s, S t)] (⋂ t ∈ s, f t) :=
      MeasurableSet.biInter s.countable_toSet fun t ht ↦
        TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem ht) (f t)
          (hf t (Finset.mem_insert_of_mem ht))
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, (ProbabilityTheory.Indep_iff _ _ P).mp
        (TauCeti.Probability.indep_blockSigma_of_disjoint hZ_ind hZ_meas hdisj) (f a) _
        (hf a (Finset.mem_insert_self a s)) hfs,
      ih (fun t ht ↦ hf t (Finset.mem_insert_of_mem ht))]

/-- Random elements measurable for pairwise disjoint blocks of an `IdealQKDSource` are mutually
independent. -/
theorem IdealQKDSource.iIndepFun_of_measurable_blockSigma {Ω κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → Bool} (hX : IdealQKDSource X P)
    {S : κ → Set ℕ} (hS : Pairwise fun t₁ t₂ ↦ Disjoint (S t₁) (S t₂))
    {β : κ → Type*} [∀ t, MeasurableSpace (β t)] {U : ∀ t, Ω → β t}
    (hU : ∀ t, Measurable[TauCeti.Probability.blockSigma X (S t)] (U t)) : iIndepFun U P := by
  rw [ProbabilityTheory.iIndepFun_iff_iIndep]
  exact ProbabilityTheory.iIndep_of_iIndep_of_le
    (iIndep_blockSigma_of_disjoint hX.2.1 hX.1 hS) fun t ↦ (hU t).comap_le

/-- Random elements measurable for disjoint blocks `S, T ⊆ ℕ` of an `IdealQKDSource` are
independent. -/
theorem IdealQKDSource.indepFun_disjointBlocks {Ω γ δ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → Bool} (hX : IdealQKDSource X P)
    {S T : Set ℕ} (hST : Disjoint S T) [MeasurableSpace γ] [MeasurableSpace δ]
    {U : Ω → γ} {V : Ω → δ} (hU : Measurable[TauCeti.Probability.blockSigma X S] U)
    (hV : Measurable[TauCeti.Probability.blockSigma X T] V) : U ⟂ᵢ[P] V :=
  TauCeti.Probability.indepFun_of_measurable_blockSigma
    (hZ := hX.2.1.precomp Subtype.val_injective) (fun i _ ↦ hX.1 i) hST hU hV

/-- Interpret the `k` bits at positions `e : Fin k → ℕ` of `s : ℕ → Bool` as `Fin (2 ^ k)`. -/
def extractBitBlock {k : ℕ} (e : Fin k → ℕ) (s : ℕ → Bool) : Fin (2 ^ k) :=
  bitsEquivFinPowTwo k (fun i ↦ s (e i))
/-- Definitional unfolding of `extractBitBlock`. -/
theorem extractBitBlock_def {k : ℕ} (e : Fin k → ℕ) (s : ℕ → Bool) :
    extractBitBlock e s = bitsEquivFinPowTwo k (fun i ↦ s (e i)) := by rfl
/-- Natural-number value of `extractBitBlock`. -/
@[simp] theorem extractBitBlock_val {k : ℕ} (e : Fin k → ℕ) (s : ℕ → Bool) :
    (extractBitBlock e s : ℕ) = bitsToNat (fun i ↦ s (e i)) := by
  rw [extractBitBlock_def, bitsEquivFinPowTwo_apply_val]

private lemma measurable_extractBitBlock {k : ℕ} (e : Fin k → ℕ) :
    Measurable (extractBitBlock e) :=
  (measurable_of_finite (bitsEquivFinPowTwo k)).comp
    (Measurable.of_eval fun i ↦ measurable_pi_apply (e i))

/-- Any injective `k`-bit block extracted from an `IdealQKDSource` is uniform on `Fin (2 ^ k)`. -/
theorem IdealQKDSource.map_extractBitBlock_eq_uniform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → Bool} (hX : IdealQKDSource X P)
    {k : ℕ} {e : Fin k → ℕ} (he : Function.Injective e) :
    P.map (fun ω ↦ extractBitBlock e (fun n ↦ X n ω)) = roundMeasure k := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
  have hbits : P.map (fun ω (i : Fin k) ↦ X (e i) ω) = Measure.infinitePi
      (fun _ : Fin k ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) := by
    rw [(ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map fun i ↦ hX.1 (e i)).mp
      (hX.2.1.precomp he)]
    exact congrArg Measure.infinitePi (funext fun i ↦ hX.2.2 (e i))
  rw [show (fun ω ↦ extractBitBlock e (fun n ↦ X n ω)) =
        (bitsEquivFinPowTwo k) ∘ (fun ω (i : Fin k) ↦ X (e i) ω) by
      ext ω; simp [extractBitBlock_def],
    ← Measure.map_map (measurable_of_finite _) (Measurable.of_eval fun i ↦ hX.1 (e i)), hbits]
  refine measure_ext_of_finite fun v ↦ ?_
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton v),
    show (bitsEquivFinPowTwo k) ⁻¹' {v} = {(bitsEquivFinPowTwo k).symm v} by
      ext b; simp [Equiv.eq_symm_apply],
    Measure.infinitePi_singleton_of_fintype, roundMeasure_def,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]
  simp only [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_bool, Nat.cast_ofNat, Finset.prod_const, Fintype.card_fin, ← ENNReal.inv_pow,
    Nat.cast_pow]

/-- Partition a raw bit stream `ℕ → Bool` into consecutive `k`-bit integers `ℕ → Fin (2 ^ k)`. -/
def chunkBitStream (k : ℕ) (s : ℕ → Bool) : ℕ → Fin (2 ^ k) :=
  fun r ↦ extractBitBlock (fun i : Fin k ↦ r * k + i.val) s
/-- Definitional unfolding of `chunkBitStream`. -/
theorem chunkBitStream_def (k : ℕ) (s : ℕ → Bool) :
    chunkBitStream k s = fun r ↦ extractBitBlock (fun i : Fin k ↦ r * k + i.val) s := by rfl
/-- Integer value of the `r`-th `k`-bit word in `chunkBitStream`. -/
@[simp] theorem chunkBitStream_apply_val (k : ℕ) (s : ℕ → Bool) (r : ℕ) :
    (chunkBitStream k s r : ℕ) = bitsToNat (fun i : Fin k ↦ s (r * k + i.val)) := by
  rw [chunkBitStream_def, extractBitBlock_val]

/-- Pushing `idealQkdStreamMeasure` forward along `chunkBitStream k` gives `streamMeasure k`. -/
theorem map_chunkBitStream_eq_streamMeasure (k : ℕ) :
    idealQkdStreamMeasure.map (chunkBitStream k) = streamMeasure k := by
  let S : ℕ → Set ℕ := fun r ↦ Set.range (fun i : Fin k ↦ r * k + i.val)
  have hS_disj : Pairwise fun r₁ r₂ ↦ Disjoint (S r₁) (S r₂) := fun r₁ r₂ hne ↦
    Set.disjoint_left.mpr fun n ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ ↦ by
      dsimp only at hi₁ hi₂
      have hk : 0 < k := Nat.pos_of_ne_zero (by have := i₁.isLt; omega)
      have hd : ∀ r (i : Fin k), (r * k + i.val) / k = r := fun r i ↦ by
        rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt i.isLt, add_zero]
      exact hne (by rw [← hd r₁ i₁, hi₁, ← hi₂, hd r₂ i₂])
  have hround : ∀ r : ℕ, Measurable[TauCeti.Probability.blockSigma
      (fun n (s : ℕ → Bool) ↦ s n) (S r)] (fun s ↦ chunkBitStream k s r) := fun r ↦
    (measurable_of_finite (bitsEquivFinPowTwo k)).comp (@Measurable.of_eval _ _ _
      (TauCeti.Probability.blockSigma (fun n (s : ℕ → Bool) ↦ s n) (S r)) _ _ fun i ↦
        TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun n (s : ℕ → Bool) ↦ s n) (S := S r) (Set.mem_range_self i))
  have hmap := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun r ↦ measurable_extractBitBlock (fun i : Fin k ↦ r * k + i.val))).mp
    (idealQkdStreamMeasure_isIdealQKDSource.iIndepFun_of_measurable_blockSigma hS_disj hround)
  rw [streamMeasure_def, show chunkBitStream k =
      fun s r ↦ extractBitBlock (fun i : Fin k ↦ r * k + i.val) s from rfl, hmap]
  exact congrArg Measure.infinitePi (funext fun r ↦
    idealQkdStreamMeasure_isIdealQKDSource.map_extractBitBlock_eq_uniform
      (fun _ _ h ↦ Fin.ext (by omega)))

/-! ### Stage 2: Algorithm 1 Preserves Uniformity and Digit Independence -/

private lemma measurable_rejectionSampleKey {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    Measurable (rejectionSampleKey b hb) := by
  classical
  let P := radixProd b; let k := sampleBitLen b; have hP : 0 < P := radixProd_pos hb
  have hc : ∀ (t : ℕ) (p : Fin (2 ^ k) → Prop), MeasurableSet {ω : ℕ → Fin (2 ^ k) | p (ω t)} :=
    fun t p ↦ measurable_pi_apply t (MeasurableSet.of_discrete (s := {v | p v}))
  have hval : Measurable (rejectionSampleVal P k hP) := measurable_into_countable fun u ↦ by
    rw [show (rejectionSampleVal P k hP) ⁻¹' {u} =
        ((⋃ t : ℕ, {ω : ℕ → Fin (2 ^ k) | (ω t).val < P})ᶜ ∩ {ω | (⟨0, hP⟩ : Fin P) = u}) ∪
          ⋃ t : ℕ, ((⋂ s ∈ Set.Iio t, {ω | P ≤ (ω s).val}) ∩ {ω | (ω t).val = u.val}) by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, rejectionSampleVal_def,
        Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_iInter,
        Set.mem_Iio, Set.mem_ofPred_eq]
      split_ifs with hex
      · simp only [hex, not_true_eq_false, false_and, false_or, Fin.ext_iff]
        refine ⟨fun h ↦ ⟨Nat.find hex, fun s hs ↦ Nat.not_lt.mp (Nat.find_min hex hs), h⟩,
          fun ⟨t, hmin, ht⟩ ↦ ?_⟩
        have hf : Nat.find hex = t := le_antisymm (Nat.find_le (ht ▸ u.isLt))
          (Nat.not_lt.mp fun hlt ↦ by have := hmin _ hlt; have := Nat.find_spec hex; omega)
        rw [hf, ht]
      · simp only [hex, not_false_eq_true, true_and]
        exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨t, _, ht⟩ ↦ False.elim (hex ⟨t, ht ▸ u.isLt⟩)⟩]
    exact ((MeasurableSet.iUnion fun t ↦ hc t (·.val < P)).compl.inter
      (by by_cases h0 : (⟨0, hP⟩ : Fin P) = u <;> simp [h0])).union
      (MeasurableSet.iUnion fun t ↦ (MeasurableSet.biInter (Set.to_countable _)
        fun s _ ↦ hc s (P ≤ ·.val)).inter (hc t (·.val = u.val)))
  rw [show rejectionSampleKey b hb = (fun u : Fin P ↦ invHorner b hb u.val) ∘
      rejectionSampleVal P k hP by ext ω; rw [rejectionSampleKey_def]; rfl]
  exact (measurable_of_finite _).comp hval

/-- Algorithm 1 applied to a raw QKD bit stream `s : ℕ → Bool`. -/
def qkdExtractKey {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) (s : ℕ → Bool) : KeySpace b :=
  rejectionSampleKey b hb (chunkBitStream (sampleBitLen b) s)
/-- Definitional unfolding of `qkdExtractKey`. -/
theorem qkdExtractKey_def {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) (s : ℕ → Bool) :
    qkdExtractKey b hb s = rejectionSampleKey b hb (chunkBitStream (sampleBitLen b) s) := by rfl

/-- `qkdExtractKey b hb` is measurable from `ℕ → Bool` to `KeySpace b`. -/
theorem measurable_qkdExtractKey {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    Measurable (qkdExtractKey b hb) := (measurable_rejectionSampleKey b hb).comp
  (Measurable.of_eval fun r ↦ measurable_extractBitBlock (fun i ↦ r * sampleBitLen b + i.val))

/-- Algorithm 1 applied to the sub-stream `n ↦ s (e n)` extracted along `e : ℕ → ℕ`. -/
def qkdExtractKeyOn {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) (e : ℕ → ℕ) (s : ℕ → Bool) :
    KeySpace b := qkdExtractKey b hb (fun n ↦ s (e n))
/-- Definitional unfolding of `qkdExtractKeyOn`. -/
theorem qkdExtractKeyOn_def {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) (e : ℕ → ℕ)
    (s : ℕ → Bool) : qkdExtractKeyOn b hb e s = qkdExtractKey b hb (fun n ↦ s (e n)) := by rfl

private lemma uniformOfFinset_pi_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, DiscreteMeasurableSpace (α i)] :
    Measure.uniformOfFinset (Finset.univ : Finset (∀ i, α i)) =
      Measure.pi (fun i ↦ Measure.uniformOfFinset (Finset.univ : Finset (α i))) :=
  measure_ext_of_finite fun x ↦ by
    rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
      ← Measure.infinitePi_eq_pi, Measure.infinitePi_singleton_of_fintype,
      Finset.card_univ, Fintype.card_pi]
    simp only [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
      Finset.card_univ, Nat.cast_prod]
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.mul_inv (Or.inl
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _)), ih]

/-- Stage 2 preserves uniformity and digit independence: under `IdealQKDSource X P`, Algorithm 1
along any injective schedule `e : ℕ → ℕ` yields a uniform key on `KeySpace b` (matching the
product PMF measure), uniform digit marginals, and mutually independent digits. -/
theorem prop_stage2_uniformity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Bool} (hX : IdealQKDSource X P)
    {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) {e : ℕ → ℕ} (he : Function.Injective e) :
    have : ∀ i : Fin L, Nonempty (Fin (b i)) := fun i ↦ ⟨⟨0, hb i⟩⟩
    let K : Ω → KeySpace b := fun ω ↦ qkdExtractKeyOn b hb e (fun n ↦ X n ω)
    P.map K = Measure.uniformOfFinset (Finset.univ : Finset (KeySpace b)) ∧
      P.map K = (PMF.pi fun i : Fin L ↦ PMF.uniformFintype (Fin (b i))).toMeasure ∧
      (∀ i : Fin L,
        P.map (fun ω ↦ K ω i) = Measure.uniformOfFinset (Finset.univ : Finset (Fin (b i)))) ∧
      iIndepFun (fun i ω ↦ K ω i) P := by
  intro _ K; have : Nonempty (KeySpace b) := nonempty_keySpace hb
  have : ∀ i : Fin L, Nonempty (Fin (b i)) := fun i ↦ ⟨⟨0, hb i⟩⟩
  have hsub : Measurable (fun ω n ↦ X (e n) ω) := Measurable.of_eval fun n ↦ hX.1 (e n)
  have hchunk : Measurable (chunkBitStream (sampleBitLen b)) :=
    Measurable.of_eval fun r ↦ measurable_extractBitBlock (fun i ↦ r * sampleBitLen b + i.val)
  have hK_law : P.map K = Measure.uniformOfFinset (Finset.univ : Finset (KeySpace b)) := by
    rw [show K = (rejectionSampleKey b hb) ∘ (chunkBitStream (sampleBitLen b)) ∘
        (fun ω n ↦ X (e n) ω) by ext ω i; simp [K, qkdExtractKeyOn_def, qkdExtractKey_def],
      ← Measure.map_map (measurable_rejectionSampleKey b hb) (hchunk.comp hsub),
      ← Measure.map_map hchunk hsub, (hX.precomp he).map_stream_eq,
      map_chunkBitStream_eq_streamMeasure, map_rejectionSampleKey_eq_uniform b hb]
  have hK_m : Measurable K := (measurable_qkdExtractKey b hb).comp hsub
  have hpi : P.map K = Measure.pi (fun j : Fin L ↦
      Measure.uniformOfFinset (Finset.univ : Finset (Fin (b j)))) :=
    hK_law.trans (uniformOfFinset_pi_eq_pi (α := fun i : Fin L ↦ Fin (b i)))
  have hcoord : ∀ i : Fin L,
      P.map (fun ω ↦ K ω i) = Measure.uniformOfFinset (Finset.univ : Finset (Fin (b i))) := by
    intro i; rw [show (fun ω ↦ K ω i) = (fun k : KeySpace b ↦ k i) ∘ K from rfl,
      ← Measure.map_map (measurable_pi_apply i) hK_m, hpi, ← Measure.infinitePi_eq_pi,
      Measure.infinitePi_map_eval]
  refine ⟨hK_law, ?_, hcoord, ?_⟩
  · rw [hK_law, ← uniformFintype_keySpace_eq_pi b hb]
    exact measure_ext_of_finite fun x ↦ by
      rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), PMF.uniformFintype_apply,
        Finset.card_univ]
  · rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω ↦ K ω i)
      (fun i ↦ ((measurable_pi_apply i).comp hK_m).aemeasurable)]
    simpa only [hcoord] using hpi

/-! ### Stage 3 & End-to-End Single-Session Perfect Secrecy and Key Consumption Rate -/

/-- End-to-end single-session information-theoretic security: under `IdealQKDSource X P`, if `M`
is independent of `X`, then extracting `K = qkdExtractKey b hb X` and encrypting
`C = mrOtpEncrypt b hb M K` yields uniform `C`, `M ⟂ᵢ[P] C`, zero mutual information, unchanged
conditional entropy, and Shannon perfect secrecy `P[M = m | C = c] = P (M = m)` (in `ℝ≥0∞` and
`ℝ`) for every `c` with `P (C ⁻¹' {c}) ≠ 0`. -/
theorem thm_e2e_perfect_secrecy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Bool} (hX : IdealQKDSource X P)
    {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    {M : Ω → KeySpace b} (hM : Measurable M) (hMX : M ⟂ᵢ[P] (fun ω n ↦ X n ω)) :
    let K : Ω → KeySpace b := fun ω ↦ qkdExtractKey b hb (fun n ↦ X n ω)
    let C : Ω → KeySpace b := fun ω ↦ mrOtpEncrypt b hb (M ω) (K ω)
    P.map C = Measure.uniformOfFinset (Finset.univ : Finset (KeySpace b)) ∧ M ⟂ᵢ[P] C ∧
      InformationTheory.mutualInfoRV M C P = 0 ∧
      InformationTheory.condEntropyRVReal M C P = InformationTheory.shannonEntropyRVReal M P ∧
      (∀ m c : KeySpace b, P (C ⁻¹' {c}) ≠ 0 → P[M ⁻¹' {m} | C ⁻¹' {c}] = P (M ⁻¹' {m}) ∧
        (P[|C ⁻¹' {c}]).real (M ⁻¹' {m}) = P.real (M ⁻¹' {m})) := by
  intro K C
  have : Nonempty (KeySpace b) := nonempty_keySpace hb
  have hK : Measurable K := (measurable_qkdExtractKey b hb).comp (Measurable.of_eval hX.1)
  have hC : Measurable C := (measurable_of_finite
    (fun p : KeySpace b × KeySpace b ↦ mrOtpEncrypt b hb p.1 p.2)).comp (hM.prodMk hK)
  obtain ⟨hC_unif, hMC⟩ := indepFun_of_uniform_bijection_mask hM hK
    (prop_stage2_uniformity hX b hb Function.injective_id).1
    (hMX.comp measurable_id (measurable_qkdExtractKey b hb))
    (mrOtpEncrypt b hb) (mrOtpEncrypt_bijective_left b hb)
  exact ⟨hC_unif, hMC,
    (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hM.aemeasurable hC.aemeasurable).mpr hMC,
    (InformationTheory.condEntropyRVReal_eq_shannonEntropyRVReal_iff hM.aemeasurable
      hC.aemeasurable).mpr hMC,
    fun m c hc ↦ cond_preimage_eq_of_indepFun hMC (measurableSet_singleton m)
      (measurableSet_singleton c) hC hc⟩

/-- Ideal per-message key entropy `∑ i : Fin L, log₂ (b i)` in bits. -/
def baseEntropyBits {L : ℕ} (b : Fin L → ℕ) : ℝ := ∑ i : Fin L, Real.logb 2 (b i)
/-- Definitional unfolding of `baseEntropyBits`. -/
theorem baseEntropyBits_def {L : ℕ} (b : Fin L → ℕ) :
    baseEntropyBits b = ∑ i : Fin L, Real.logb 2 (b i) := by rfl

/-- Key consumption rate bounds: for `1 ≤ L` and `∀ i, 2 ≤ b i`, the ideal key rate is
`∑ i, log₂ (b i) = log₂ P`, expected QKD bits satisfy
`∑ i, log₂ (b i) ≤ expectedBits b hb0 ≤ 2 * sampleBitLen b` and `≤ 2 * (∑ i, log₂ (b i) + 1)`,
and rejection overhead vanishes when `radixProd b = 2 ^ m`. -/
theorem rem_qkd_rate {L : ℕ} (hL : 1 ≤ L) (b : Fin L → ℕ) (hb : ∀ i, 2 ≤ b i) :
    let hb0 := pos_of_two_le hb
    baseEntropyBits b = Real.logb 2 (radixProd b) ∧ baseEntropyBits b ≤ expectedBits b hb0 ∧
      expectedBits b hb0 ≤ 2 * (sampleBitLen b : ℝ) ∧
      expectedBits b hb0 ≤ 2 * (baseEntropyBits b + 1) ∧
      (∀ m : ℕ, radixProd b = 2 ^ m →
        expectedRounds b hb0 = 1 ∧ expectedBits b hb0 = baseEntropyBits b) := by
  intro hb0
  have hent : baseEntropyBits b = Real.logb 2 (radixProd b) := by
    rw [baseEntropyBits_def, radixProd_def, Nat.cast_prod]
    exact (Real.logb_prod (Finset.univ : Finset (Fin L)) (fun i ↦ (b i : ℝ))
      fun i _ ↦ Nat.cast_ne_zero.mpr (hb0 i).ne').symm
  have hcost := prop_cost_bound hL b hb
  have hgap := rem_draper_saad_gap b (two_le_radixProd hL hb)
  refine ⟨hent, by rw [hent, hcost.2.1]; exact hgap.2.1, hcost.2.2,
    by rw [hent, hcost.2.1]; exact hgap.2.2.2, fun m hm ↦ ?_⟩
  have hk : sampleBitLen b = m := by rw [sampleBitLen_def, hm, Nat.clog_pow _ _ Nat.one_lt_two]
  have hr : expectedRounds b hb0 = 1 := by
    rw [prop_cost_expected_rounds, hm, hk, Nat.cast_pow, Nat.cast_ofNat]
    exact div_self (by positivity)
  exact ⟨hr, by rw [expectedBits_def, hr, mul_one, hent, hm, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, hk]⟩

/-! ### Multi-Session Partition Key Rolling (Fixed and Random Bases) -/

/-- Pairwise-disjoint pad bit-block schedule for `N` sessions of partition key rolling. -/
def IsPartitionPadSchedule {N : ℕ} (padIdx : Fin N → ℕ → ℕ) : Prop :=
  (∀ t, Function.Injective (padIdx t)) ∧
    Pairwise fun s t ↦ Disjoint (Set.range (padIdx s)) (Set.range (padIdx t))
/-- Definitional unfolding of `IsPartitionPadSchedule`. -/
theorem IsPartitionPadSchedule_def {N : ℕ} (padIdx : Fin N → ℕ → ℕ) :
    IsPartitionPadSchedule padIdx ↔ (∀ t, Function.Injective (padIdx t)) ∧
      Pairwise fun s t ↦ Disjoint (Set.range (padIdx s)) (Set.range (padIdx t)) := Iff.rfl

/-- Multi-session key independence: under `IdealQKDSource X P` and `IsPartitionPadSchedule`, the
`N` session keys are mutually independent and individually uniform on `KeySpace (b t)`. -/
theorem thm_multisession_key_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Bool} (hX : IdealQKDSource X P)
    {N : ℕ} {L : Fin N → ℕ} (b : ∀ t : Fin N, Fin (L t) → ℕ) (hb : ∀ t i, 0 < b t i)
    {padIdx : Fin N → ℕ → ℕ} (hpad : IsPartitionPadSchedule padIdx) :
    let K : ∀ t : Fin N, Ω → KeySpace (b t) :=
      fun t ω ↦ qkdExtractKeyOn (b t) (hb t) (padIdx t) (fun n ↦ X n ω)
    iIndepFun K P ∧ ∀ t : Fin N,
      P.map (K t) = Measure.uniformOfFinset (Finset.univ : Finset (KeySpace (b t))) :=
  ⟨hX.iIndepFun_of_measurable_blockSigma hpad.2 fun t ↦
      (measurable_qkdExtractKey (b t) (hb t)).comp
        (@Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma X (Set.range (padIdx t))) _ _
          fun n ↦ TauCeti.Probability.measurable_blockSigma_of_mem (Z := X)
            (Set.mem_range_self n)),
    fun t ↦ (prop_stage2_uniformity hX (b t) (hb t) (hpad.1 t)).1⟩

/-- Multi-session perfect secrecy with fixed bases: under `IdealQKDSource X P` and a partition
pad schedule `padIdx`, if `M` is independent of `X`, then the session keys are mutually
independent, `M ⟂ᵢ[P] C`, and every session ciphertext history has positive probability and
satisfies `P[M t = m | C_0 = c_0, ..., C_t = c_t] = P (M t = m)`. -/
theorem thm_multisession_perfect_secrecy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Bool} (hX : IdealQKDSource X P)
    {N : ℕ} {L : Fin N → ℕ} (b : ∀ t : Fin N, Fin (L t) → ℕ) (hb : ∀ t i, 0 < b t i)
    {padIdx : Fin N → ℕ → ℕ} (hpad : IsPartitionPadSchedule padIdx)
    {M : ∀ t : Fin N, Ω → KeySpace (b t)} (hM : ∀ t, Measurable (M t))
    (hMX : (fun ω t ↦ M t ω) ⟂ᵢ[P] (fun ω n ↦ X n ω)) :
    let K : ∀ t : Fin N, Ω → KeySpace (b t) :=
      fun t ω ↦ qkdExtractKeyOn (b t) (hb t) (padIdx t) (fun n ↦ X n ω)
    let C : ∀ t : Fin N, Ω → KeySpace (b t) :=
      fun t ω ↦ mrOtpEncrypt (b t) (hb t) (M t ω) (K t ω)
    iIndepFun K P ∧ (fun ω t ↦ M t ω) ⟂ᵢ[P] (fun ω t ↦ C t ω) ∧
      ∀ (t : Fin N) (m : KeySpace (b t)) (c : ∀ s : Fin N, s ≤ t → KeySpace (b s)),
        let hist : Set Ω := ⋂ (s : Fin N) (hs : s ≤ t), C s ⁻¹' {c s hs}
        P hist ≠ 0 ∧ P[M t ⁻¹' {m} | hist] = P (M t ⁻¹' {m}) ∧
          (P[|hist]).real (M t ⁻¹' {m}) = P.real (M t ⁻¹' {m}) := by
  intro K C
  obtain ⟨hK_ind, hK_unif⟩ := thm_multisession_key_indep hX b hb hpad
  have : ∀ t : Fin N, Nonempty (KeySpace (b t)) := fun t ↦ nonempty_keySpace (hb t)
  have hK_m : ∀ t, Measurable (K t) := fun t ↦
    (measurable_qkdExtractKey (b t) (hb t)).comp (Measurable.of_eval fun n ↦ hX.1 (padIdx t n))
  have hC_vec : Measurable (fun ω t ↦ C t ω) := Measurable.of_eval fun t ↦
    (measurable_of_finite (fun p : KeySpace (b t) × KeySpace (b t) ↦
      mrOtpEncrypt (b t) (hb t) p.1 p.2)).comp ((hM t).prodMk (hK_m t))
  have hK_pi : P.map (fun ω t ↦ K t ω) =
      Measure.uniformOfFinset (Finset.univ : Finset (∀ t : Fin N, KeySpace (b t))) :=
    (((ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (f := K)
        fun t ↦ (hK_m t).aemeasurable).mp hK_ind).trans
      (congrArg Measure.pi (funext hK_unif))).trans
      (uniformOfFinset_pi_eq_pi (α := fun t ↦ KeySpace (b t))).symm
  have henc_bij : ∀ m : ∀ t : Fin N, KeySpace (b t),
      Function.Bijective (fun (k : ∀ t : Fin N, KeySpace (b t)) t ↦
        mrOtpEncrypt (b t) (hb t) (m t) (k t)) := fun m ↦ Function.bijective_iff_has_inverse.mpr
    ⟨fun c t ↦ mrOtpDecrypt (b t) (hb t) (c t) (m t),
      fun k ↦ funext fun t ↦ by dsimp only; rw [mrOtpEncrypt_comm, mrOtpDecrypt_encrypt],
      fun c ↦ funext fun t ↦ by dsimp only; rw [mrOtpEncrypt_comm, mrOtpEncrypt_decrypt]⟩
  obtain ⟨hC_unif, hMC⟩ := indepFun_of_uniform_bijection_mask (Measurable.of_eval hM)
    (Measurable.of_eval hK_m) hK_pi (hMX.comp measurable_id (Measurable.of_eval fun t ↦
      (measurable_qkdExtractKey (b t) (hb t)).comp
        (Measurable.of_eval fun n ↦ measurable_pi_apply (padIdx t n))))
    (fun m k t ↦ mrOtpEncrypt (b t) (hb t) (m t) (k t)) henc_bij
  refine ⟨hK_ind, hMC, fun t m c ↦ ?_⟩
  let histSet : Set (∀ s : Fin N, KeySpace (b s)) :=
    {v | ∀ (s : Fin N) (hs : s ≤ t), v s = c s hs}
  let cFull : ∀ s : Fin N, KeySpace (b s) :=
    fun s ↦ if hs : s ≤ t then c s hs else fun i ↦ ⟨0, hb s i⟩
  have hhist_ne : P ((fun ω s ↦ C s ω) ⁻¹' histSet) ≠ 0 := by
    have hle : P ((fun ω s ↦ C s ω) ⁻¹' {cFull}) ≤ P ((fun ω s ↦ C s ω) ⁻¹' histSet) :=
      measure_mono fun ω hω s hs ↦ by
        have hEq : (fun s ↦ C s ω) = cFull := hω; simpa [cFull, hs] using congrFun hEq s
    have hpos : (0 : ℝ≥0∞) < P ((fun ω s ↦ C s ω) ⁻¹' {cFull}) := by
      rw [← Measure.map_apply hC_vec (measurableSet_singleton cFull), hC_unif,
        Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _)]
      exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    exact (lt_of_lt_of_le hpos hle).ne'
  rw [show (⋂ (s : Fin N) (hs : s ≤ t), C s ⁻¹' {c s hs}) =
      (fun ω s ↦ C s ω) ⁻¹' histSet by ext ω; simp [histSet]]
  obtain ⟨h1, h2⟩ := cond_preimage_eq_of_indepFun (hMC.comp (measurable_pi_apply t) measurable_id)
    (measurableSet_singleton m) MeasurableSet.of_discrete hC_vec hhist_ne
  exact ⟨hhist_ne, h1, h2⟩

/-! #### Varying Bases, Unified One-Step Encryption Secrecy, and Random-Base Rolling -/

/-- A valid mixed-radix base sequence of length `L`, where every base is strictly positive. -/
abbrev ValidBase (L : ℕ) := { b : Fin L → ℕ // ∀ i, 0 < b i }
/-- Coordinate-vector representation of a length-`L` plaintext, key, or ciphertext. -/
abbrev Word (L : ℕ) := Fin L → ℕ

/-- Coordinatewise MR-OTP encryption on `Word L` modulo `b : ValidBase L`. -/
def mrOtpEncryptNat {L : ℕ} (b : ValidBase L) (m k : Word L) : Word L :=
  fun i ↦ (m i + k i) % b.1 i
/-- Definitional unfolding of `mrOtpEncryptNat`. -/
theorem mrOtpEncryptNat_def {L : ℕ} (b : ValidBase L) (m k : Word L) :
    mrOtpEncryptNat b m k = fun i ↦ (m i + k i) % b.1 i := by rfl
/-- Coordinate evaluation of `mrOtpEncryptNat`. -/
@[simp] theorem mrOtpEncryptNat_apply {L : ℕ} (b : ValidBase L) (m k : Word L) (i : Fin L) :
    mrOtpEncryptNat b m k i = (m i + k i) % b.1 i := by rfl

/-- Natural-vector output of Algorithm 1 applied to sub-stream `e : ℕ → ℕ` for base `b`. -/
def qkdExtractKeyNat {L : ℕ} (b : ValidBase L) (e : ℕ → ℕ) (s : ℕ → Bool) : Word L :=
  fun i ↦ (qkdExtractKeyOn b.1 b.2 e s i).val
/-- Definitional unfolding of `qkdExtractKeyNat`. -/
theorem qkdExtractKeyNat_def {L : ℕ} (b : ValidBase L) (e : ℕ → ℕ) (s : ℕ → Bool) :
    qkdExtractKeyNat b e s = fun i ↦ (qkdExtractKeyOn b.1 b.2 e s i).val := by rfl
/-- Coordinate evaluation of `qkdExtractKeyNat`. -/
@[simp] theorem qkdExtractKeyNat_apply {L : ℕ} (b : ValidBase L) (e : ℕ → ℕ) (s : ℕ → Bool)
    (i : Fin L) : qkdExtractKeyNat b e s i = (qkdExtractKeyOn b.1 b.2 e s i).val := by rfl

private lemma measurable_mrOtpStep {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    {b : Ω → ValidBase L} {m : Ω → Word L} {w : Ω → ℕ → Bool}
    (hb : Measurable b) (hm : Measurable m) (hw : Measurable w) :
    Measurable (fun ω ↦ mrOtpEncryptNat (b ω) (m ω) (qkdExtractKeyNat (b ω) id (w ω))) := by
  have hk : Measurable (fun p : ValidBase L × (ℕ → Bool) ↦ qkdExtractKeyNat p.1 id p.2) :=
    measurable_into_countable fun w' ↦ by
      rw [show (fun p : ValidBase L × (ℕ → Bool) ↦ qkdExtractKeyNat p.1 id p.2) ⁻¹' {w'} =
          ⋃ b' : ValidBase L, ({b'} : Set (ValidBase L)) ×ˢ
            ((fun s : ℕ → Bool ↦ qkdExtractKeyNat b' id s) ⁻¹' {w'}) by ext ⟨_, _⟩; simp]
      exact MeasurableSet.iUnion fun b' ↦ (measurableSet_singleton b').prod <|
        ((measurable_of_finite (fun (k : KeySpace b'.1) (i : Fin L) ↦ (k i).val)).comp
          (measurable_qkdExtractKey b'.1 b'.2)) (measurableSet_singleton w')
  exact (measurable_of_countable (fun q : ValidBase L × Word L × Word L ↦
    mrOtpEncryptNat q.1 q.2.1 q.2.2)).comp (hb.prodMk (hm.prodMk (hk.comp (hb.prodMk hw))))

private lemma indepFun_qkd_iter_step
    {Ω α β₀ γ γ' : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β₀]
    [MeasurableSpace γ] [Countable γ] [DiscreteMeasurableSpace γ] [MeasurableSpace γ']
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → Bool} (hX : IdealQKDSource X P)
    {M : Ω → α} (hM : Measurable M) (hMX : M ⟂ᵢ[P] (fun ω n ↦ X n ω))
    {S₀ : Set ℕ} {U : Ω → β₀} (hU : Measurable[TauCeti.Probability.blockSigma X S₀] U)
    {k L : ℕ} {idx : Fin k → ℕ → ℕ} {idx' : ℕ → ℕ} (hinj' : Function.Injective idx')
    (hdisj₀ : Disjoint S₀ (Set.range idx'))
    (hdisj_pad : ∀ s : Fin k, Disjoint (Set.range (idx s)) (Set.range idx'))
    {H : Ω → γ} (hMH : M ⟂ᵢ[P] H) {ψ : α × (β₀ × (Fin k → ℕ → Bool)) → γ} (hψ : Measurable ψ)
    (hH_eq : ∀ ω, H ω = ψ (M ω, (U ω, fun s n ↦ X (idx s n) ω)))
    (mFun : α → Word L) (hmFun : Measurable mFun) (bFun : γ → ValidBase L)
    (hbound : ∀ ω i, mFun (M ω) i < (bFun (H ω)).1 i) (upd : γ → Word L → γ') :
    let W' : Ω → ℕ → Bool := fun ω n ↦ X (idx' n) ω
    let H' : Ω → γ' := fun ω ↦ upd (H ω)
      (mrOtpEncryptNat (bFun (H ω)) (mFun (M ω)) (qkdExtractKeyNat (bFun (H ω)) id (W' ω)))
    (M ⟂ᵢ[P] H') ∧ ∃ ψ' : α × (β₀ × (Fin (k + 1) → ℕ → Bool)) → γ', Measurable ψ' ∧
      ∀ ω, H' ω = ψ' (M ω, (U ω, Fin.snoc (fun s n ↦ X (idx s n) ω) (W' ω))) := by
  intro W' H'
  have hU_m := hU.mono (TauCeti.Probability.blockSigma_le S₀ fun n _ ↦ hX.1 n) le_rfl
  have hW'_m : Measurable W' := Measurable.of_eval fun n ↦ hX.1 (idx' n)
  let S_past : Set ℕ := S₀ ∪ ⋃ s : Fin k, Set.range (idx s)
  have hUW_b : Measurable[TauCeti.Probability.blockSigma X S_past]
      (fun ω ↦ (U ω, fun (s : Fin k) n ↦ X (idx s n) ω)) :=
    (hU.mono (TauCeti.Probability.blockSigma_mono Set.subset_union_left) le_rfl).prodMk
      (@Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma X S_past) _ _ fun s ↦
        @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma X S_past) _ _ fun n ↦
          TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) (S := S_past)
            (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨s, Set.mem_range_self n⟩)))
  have hW'_b : Measurable[TauCeti.Probability.blockSigma X (Set.range idx')] W' :=
    @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma X (Set.range idx')) _ _ fun n ↦
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) (Set.mem_range_self n)
  have hpair := indepFun_prod_left_of_indep_prod_right hM
    (hU_m.prodMk (Measurable.of_eval fun s ↦ Measurable.of_eval fun n ↦ hX.1 (idx s n))) hW'_m
    (ProbabilityTheory.indep_of_indep_of_le hMX le_rfl
      (((hUW_b.mono (TauCeti.Probability.blockSigma_mono (Set.subset_univ _)) le_rfl).prodMk
        (hW'_b.mono (TauCeti.Probability.blockSigma_mono (Set.subset_univ _))
          le_rfl)).comap_le.trans (blockSigma_le_comap_stream X Set.univ)))
    (hX.indepFun_disjointBlocks
      (Set.disjoint_union_left.mpr ⟨hdisj₀, Set.disjoint_iUnion_left.mpr hdisj_pad⟩) hUW_b hW'_b)
  have hH_m : Measurable H := by
    rw [show H = ψ ∘ fun ω ↦ (M ω, (U ω, fun s n ↦ X (idx s n) ω)) from funext hH_eq]
    exact hψ.comp (hM.prodMk (hU_m.prodMk
      (Measurable.of_eval fun s ↦ Measurable.of_eval fun n ↦ hX.1 (idx s n))))
  have hMH_W' : (fun ω ↦ (M ω, H ω)) ⟂ᵢ[P] W' := by
    rw [show (fun ω ↦ (M ω, H ω)) = (fun p ↦ (p.1, ψ p)) ∘
        fun ω ↦ (M ω, (U ω, fun s n ↦ X (idx s n) ω)) from funext fun ω ↦ Prod.ext rfl (hH_eq ω)]
    exact hpair.comp (measurable_fst.prodMk hψ) measurable_id
  let C : Ω → Word L :=
    fun ω ↦ mrOtpEncryptNat (bFun (H ω)) (mFun (M ω)) (qkdExtractKeyNat (bFun (H ω)) id (W' ω))
  have hC : Measurable C :=
    measurable_mrOtpStep ((measurable_of_countable bFun).comp hH_m) (hmFun.comp hM) hW'_m
  have hjoint : P.map (fun ω ↦ ((M ω, H ω), W' ω)) =
      ((P.map M).prod (P.map H)).prod idealQkdStreamMeasure := by
    rw [← (hX.precomp hinj').map_stream_eq,
      ← (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hM.aemeasurable
        hH_m.aemeasurable).mp hMH]
    exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (hM.prodMk hH_m).aemeasurable
      hW'_m.aemeasurable).mp hMH_W'
  have hstep : M ⟂ᵢ[P] (fun ω ↦ (H ω, C ω)) :=
    (indepFun_of_countable_slice hM (hH_m.prodMk hC) (w := fun p : γ × Word L ↦ P (H ⁻¹' {p.1}) *
        if ∀ i, p.2 i < (bFun p.1).1 i then (radixProd (bFun p.1).1 : ℝ≥0∞)⁻¹ else 0)
      fun A hA ⟨h, c⟩ ↦ by
        let E : Set ((α × γ) × (ℕ → Bool)) := {p | p.1.1 ∈ A ∧ p.1.2 = h ∧
          mrOtpEncryptNat (bFun h) (mFun p.1.1) (qkdExtractKeyNat (bFun h) id p.2) = c}
        have hE : MeasurableSet E := ((measurable_fst.comp measurable_fst) hA).inter
          (((measurable_snd.comp measurable_fst) (measurableSet_singleton h)).inter
            ((measurable_mrOtpStep measurable_const
              (hmFun.comp (measurable_fst.comp measurable_fst)) measurable_snd)
                (measurableSet_singleton c)))
        rw [show M ⁻¹' A ∩ (fun ω ↦ (H ω, C ω)) ⁻¹' {(h, c)} = (fun ω ↦ ((M ω, H ω), W' ω)) ⁻¹' E
            by ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
                Prod.mk.injEq, E, Set.mem_ofPred_eq, C]
               exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2, by rwa [← h2]⟩,
                 fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2, by rwa [h2]⟩⟩,
          ← Measure.map_apply ((hM.prodMk hH_m).prodMk hW'_m) hE, hjoint, Measure.prod_apply hE]
        have hae : ∀ᵐ uh ∂((P.map M).prod (P.map H)), ∀ i, mFun uh.1 i < (bFun uh.2).1 i := by
          rw [← (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hM.aemeasurable
            hH_m.aemeasurable).mp hMH, ae_map_iff (hM.prodMk hH_m).aemeasurable ?_]
          · exact Filter.Eventually.of_forall hbound
          · rw [show {uh : α × γ | ∀ i, mFun uh.1 i < (bFun uh.2).1 i} =
                ⋃ h' : γ, {u : α | ∀ i, mFun u i < (bFun h').1 i} ×ˢ ({h'} : Set γ) by
              ext ⟨_, _⟩; simp]
            exact MeasurableSet.iUnion fun h' ↦ (hmFun (MeasurableSet.of_discrete
              (s := {w : Word L | ∀ i, w i < (bFun h').1 i}))).prod (measurableSet_singleton h')
        let wt : ℝ≥0∞ := if ∀ i, c i < (bFun h).1 i then (radixProd (bFun h).1 : ℝ≥0∞)⁻¹ else 0
        have hint : (∫⁻ uh, idealQkdStreamMeasure (Prod.mk uh ⁻¹' E)
              ∂((P.map M).prod (P.map H))) =
            ∫⁻ uh, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) uh.1 *
              ({h} : Set γ).indicator (fun _ ↦ wt) uh.2 ∂((P.map M).prod (P.map H)) := by
          refine lintegral_congr_ae ?_; filter_upwards [hae] with uh huh
          by_cases h1 : uh.1 ∈ A <;> [by_cases h2 : uh.2 = h; skip]
          · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, one_mul]
            by_cases hc : ∀ i, c i < (bFun h).1 i
            · rw [show wt = (radixProd (bFun h).1 : ℝ≥0∞)⁻¹ from
                  ite_eq_left_iff.mpr fun n ↦ absurd hc n]
              let m₀ : KeySpace (bFun h).1 := fun i ↦ ⟨mFun uh.1 i, h2 ▸ huh i⟩
              let c₀ : KeySpace (bFun h).1 := fun i ↦ ⟨c i, hc i⟩
              let k₀ : KeySpace (bFun h).1 := mrOtpDecrypt (bFun h).1 (bFun h).2 c₀ m₀
              have hset : Prod.mk uh ⁻¹' E = (qkdExtractKey (bFun h).1 (bFun h).2) ⁻¹' {k₀} := by
                ext s; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, h1, h2, true_and,
                  Set.mem_singleton_iff, qkdExtractKeyNat_def, qkdExtractKeyOn_def, id_eq]
                refine ⟨fun heq ↦ ?_, fun heq ↦ funext fun i ↦ ?_⟩
                · have hck : mrOtpEncrypt (bFun h).1 (bFun h).2 m₀
                      (qkdExtractKey (bFun h).1 (bFun h).2 s) = c₀ := funext fun i ↦ Fin.ext
                    (by simpa [mrOtpEncrypt_apply_val, mrOtpEncryptNat_apply, m₀, c₀] using
                      congrFun heq i)
                  simpa [k₀, mrOtpEncrypt_comm, mrOtpDecrypt_encrypt] using
                    congrArg (fun x ↦ mrOtpDecrypt (bFun h).1 (bFun h).2 x m₀) hck
                · have hck : mrOtpEncrypt (bFun h).1 (bFun h).2 m₀
                      (qkdExtractKey (bFun h).1 (bFun h).2 s) = c₀ := by
                    rw [heq]; dsimp only [k₀]; rw [mrOtpEncrypt_comm, mrOtpEncrypt_decrypt]
                  simpa [mrOtpEncrypt_apply_val, mrOtpEncryptNat_apply, m₀, c₀] using
                    congrArg (fun x : KeySpace (bFun h).1 ↦ (x i).val) hck
              have hunif : idealQkdStreamMeasure.map (qkdExtractKey (bFun h).1 (bFun h).2) =
                  Measure.uniformOfFinset (Finset.univ : Finset (KeySpace (bFun h).1)) :=
                (prop_stage2_uniformity idealQkdStreamMeasure_isIdealQKDSource _ _
                  Function.injective_id).1
              rw [hset, ← Measure.map_apply (measurable_qkdExtractKey _ _)
                  (measurableSet_singleton k₀),
                hunif, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
                Finset.card_univ, card_keySpace]
            · rw [show wt = 0 from ite_eq_right_iff.mpr fun h' ↦ absurd h' hc,
                show Prod.mk uh ⁻¹' E = ∅ by
                  ext s; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, h1, h2, true_and,
                    Set.mem_empty_iff_false, iff_false]
                  exact fun heq ↦ hc fun i ↦ heq ▸ Nat.mod_lt _ ((bFun h).2 i), measure_empty]
          · rw [Set.indicator_of_notMem (show uh.2 ∉ ({h} : Set γ) from h2), mul_zero,
              show Prod.mk uh ⁻¹' E = ∅ by ext s; simp [E, h2], measure_empty]
          · rw [Set.indicator_of_notMem h1, zero_mul,
              show Prod.mk uh ⁻¹' E = ∅ by ext s; simp [E, h1], measure_empty]
        rw [hint, lintegral_prod_mul (f := A.indicator (fun _ ↦ (1 : ℝ≥0∞)))
            (g := ({h} : Set γ).indicator (fun _ ↦ wt))
            (measurable_const.indicator hA).aemeasurable
            (measurable_const.indicator (measurableSet_singleton h)).aemeasurable,
          lintegral_indicator hA, setLIntegral_one,
          lintegral_indicator (measurableSet_singleton h), setLIntegral_const,
          Measure.map_apply hM hA, Measure.map_apply hH_m (measurableSet_singleton h),
          mul_comm wt]).2
  let prev : α × (β₀ × (Fin (k + 1) → ℕ → Bool)) → γ :=
    fun p ↦ ψ (p.1, (p.2.1, fun s : Fin k ↦ p.2.2 s.castSucc))
  have hprev : Measurable prev := hψ.comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk (Measurable.of_eval fun s : Fin k ↦
      (measurable_pi_apply s.castSucc).comp (measurable_snd.comp measurable_snd))))
  let ψ' : α × (β₀ × (Fin (k + 1) → ℕ → Bool)) → γ' := fun p ↦ upd (prev p)
    (mrOtpEncryptNat (bFun (prev p)) (mFun p.1)
      (qkdExtractKeyNat (bFun (prev p)) id (p.2.2 (Fin.last k))))
  refine ⟨hstep.comp measurable_id (measurable_of_countable fun q : γ × Word L ↦ upd q.1 q.2),
    ψ', (measurable_of_countable fun q : γ × Word L ↦ upd q.1 q.2).comp (hprev.prodMk
      (measurable_mrOtpStep ((measurable_of_countable bFun).comp hprev)
        (hmFun.comp measurable_fst)
        ((measurable_pi_apply (Fin.last k)).comp (measurable_snd.comp measurable_snd)))),
    fun ω ↦ by simp only [H', ψ', prev, Fin.snoc_castSucc, Fin.snoc_last, ← hH_eq ω]⟩

/-- Partition key rolling: pairwise-disjoint pad schedules `padIdx t` and pairwise-disjoint base
blocks `baseBlock t` of `X`, mutually disjoint from each other, with each `B t` measurable for
`blockSigma X (baseBlock t)`. -/
def IsPartitionRolling {Ω : Type*} {N : ℕ} {L : Fin N → ℕ}
    (X : ℕ → Ω → Bool) (padIdx : Fin N → ℕ → ℕ) (baseBlock : Fin N → Set ℕ)
    (B : ∀ t : Fin N, Ω → ValidBase (L t)) : Prop :=
  IsPartitionPadSchedule padIdx ∧ (Pairwise fun s t ↦ Disjoint (baseBlock s) (baseBlock t)) ∧
    (∀ s t, Disjoint (baseBlock s) (Set.range (padIdx t))) ∧
    ∀ t, Measurable[TauCeti.Probability.blockSigma X (baseBlock t)] (B t)
/-- Definitional unfolding of `IsPartitionRolling`. -/
theorem IsPartitionRolling_def {Ω : Type*} {N : ℕ} {L : Fin N → ℕ}
    (X : ℕ → Ω → Bool) (padIdx : Fin N → ℕ → ℕ) (baseBlock : Fin N → Set ℕ)
    (B : ∀ t : Fin N, Ω → ValidBase (L t)) :
    IsPartitionRolling X padIdx baseBlock B ↔ IsPartitionPadSchedule padIdx ∧
      (Pairwise fun s t ↦ Disjoint (baseBlock s) (baseBlock t)) ∧
      (∀ s t, Disjoint (baseBlock s) (Set.range (padIdx t))) ∧
      ∀ t, Measurable[TauCeti.Probability.blockSigma X (baseBlock t)] (B t) := Iff.rfl

/-- Multi-session perfect secrecy with random bases: under `IsPartitionRolling`, independent
messages `M` respecting `M t ω i < (B t ω).1 i` satisfy `iIndepFun B P`, `M ⟂ᵢ[P] C`, and
`P[M t = m | C_0 = c_0, ..., C_t = c_t] = P (M t = m)` for every positive-probability history. -/
theorem thm_multisession_random_bases_perfect_secrecy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → Bool} (hX : IdealQKDSource X P)
    {N : ℕ} {L : Fin N → ℕ} {padIdx : Fin N → ℕ → ℕ} {baseBlock : Fin N → Set ℕ}
    {B : ∀ t : Fin N, Ω → ValidBase (L t)} (hroll : IsPartitionRolling X padIdx baseBlock B)
    {M : ∀ t : Fin N, Ω → Word (L t)} (hM : ∀ t, Measurable (M t))
    (hMX : (fun ω t ↦ M t ω) ⟂ᵢ[P] (fun ω n ↦ X n ω)) (hM_lt : ∀ ω t i, M t ω i < (B t ω).1 i) :
    let K : ∀ t : Fin N, Ω → Word (L t) :=
      fun t ω ↦ qkdExtractKeyNat (B t ω) (padIdx t) (fun n ↦ X n ω)
    let C : ∀ t : Fin N, Ω → Word (L t) := fun t ω ↦ mrOtpEncryptNat (B t ω) (M t ω) (K t ω)
    iIndepFun B P ∧ (fun ω t ↦ M t ω) ⟂ᵢ[P] (fun ω t ↦ C t ω) ∧
      ∀ (t : Fin N) (m : Word (L t)) (c : ∀ s : Fin N, s ≤ t → Word (L s)),
        let hist : Set Ω := ⋂ (s : Fin N) (hs : s ≤ t), C s ⁻¹' {c s hs}
        P hist ≠ 0 → P[M t ⁻¹' {m} | hist] = P (M t ⁻¹' {m}) ∧
          (P[|hist]).real (M t ⁻¹' {m}) = P.real (M t ⁻¹' {m}) := by
  intro K C
  have hB_m : ∀ t, Measurable (B t) := fun t ↦
    (hroll.2.2.2 t).mono (TauCeti.Probability.blockSigma_le (baseBlock t) fun n _ ↦ hX.1 n) le_rfl
  have hM_vec : Measurable (fun ω t ↦ M t ω) := Measurable.of_eval hM
  have hC_m : ∀ t, Measurable (C t) := fun t ↦
    measurable_mrOtpStep (hB_m t) (hM t) (Measurable.of_eval fun n ↦ hX.1 (padIdx t n))
  have hB_block : Measurable[TauCeti.Probability.blockSigma X (⋃ t : Fin N, baseBlock t)]
      (fun ω t ↦ B t ω) :=
    @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma X (⋃ t : Fin N, baseBlock t)) _ _
      fun t ↦ (hroll.2.2.2 t).mono
        (TauCeti.Probability.blockSigma_mono (Set.subset_iUnion baseBlock t)) le_rfl
  have hind_prefix : ∀ (k : ℕ) (hk : k ≤ N),
      let Hk : Ω → (∀ t : Fin N, ValidBase (L t)) ×
          (∀ s : Fin k, Word (L ⟨s.val, lt_of_lt_of_le s.isLt hk⟩)) :=
        fun ω ↦ (fun t ↦ B t ω, fun s ↦ C ⟨s.val, lt_of_lt_of_le s.isLt hk⟩ ω)
      ((fun ω t ↦ M t ω) ⟂ᵢ[P] Hk) ∧
        ∃ ψ : (∀ t : Fin N, Word (L t)) × ((∀ t : Fin N, ValidBase (L t)) × (Fin k → ℕ → Bool)) →
          (∀ t : Fin N, ValidBase (L t)) ×
            (∀ s : Fin k, Word (L ⟨s.val, lt_of_lt_of_le s.isLt hk⟩)),
        Measurable ψ ∧ ∀ ω, Hk ω = ψ (fun t ↦ M t ω, (fun t ↦ B t ω,
          fun s n ↦ X (padIdx ⟨s.val, lt_of_lt_of_le s.isLt hk⟩ n) ω)) := by
    intro k; induction k with
    | zero =>
      intro hk
      let toEmpty : (∀ t : Fin N, ValidBase (L t)) → (∀ t : Fin N, ValidBase (L t)) ×
          (∀ s : Fin 0, Word (L ⟨s.val, lt_of_lt_of_le s.isLt hk⟩)) :=
        fun b ↦ (b, fun s ↦ s.elim0)
      have hMB : (fun ω t ↦ M t ω) ⟂ᵢ[P] (fun ω t ↦ B t ω) :=
        ProbabilityTheory.indep_of_indep_of_le hMX le_rfl
          (hB_block.comap_le.trans (blockSigma_le_comap_stream X _))
      have h0 : (fun ω t ↦ M t ω) ⟂ᵢ[P]
          (fun ω ↦ (fun t ↦ B t ω, fun s : Fin 0 ↦ C ⟨s.val, lt_of_lt_of_le s.isLt hk⟩ ω)) := by
        rw [show (fun ω ↦ (fun t ↦ B t ω,
            fun s : Fin 0 ↦ C ⟨s.val, lt_of_lt_of_le s.isLt hk⟩ ω)) =
          toEmpty ∘ (fun ω t ↦ B t ω) from funext fun _ ↦ Prod.ext rfl (funext fun s ↦ s.elim0)]
        exact hMB.comp measurable_id (measurable_of_countable toEmpty)
      exact ⟨h0, fun p ↦ toEmpty p.2.1, (measurable_of_countable toEmpty).comp
          (measurable_fst.comp measurable_snd), fun _ ↦ Prod.ext rfl (funext fun s ↦ s.elim0)⟩
    | succ k ih =>
      intro hk; obtain ⟨ih_ind, ψ, hψ, hψ_eq⟩ := ih (Nat.le_of_succ_le hk)
      let t₀ : Fin N := ⟨k, hk⟩
      let idxOf : Fin k → Fin N := fun s ↦ ⟨s.val, lt_of_lt_of_le s.isLt (Nat.le_of_succ_le hk)⟩
      let upd : ((∀ t : Fin N, ValidBase (L t)) × (∀ s : Fin k, Word (L (idxOf s)))) →
          Word (L t₀) → ((∀ t : Fin N, ValidBase (L t)) ×
            (∀ s : Fin (k + 1), Word (L ⟨s.val, lt_of_lt_of_le s.isLt hk⟩))) :=
        fun h c ↦ (h.1, fun s ↦ Fin.lastCases c h.2 s)
      obtain ⟨hind', ψ', hψ', hψ'_eq⟩ := indepFun_qkd_iter_step hX hM_vec hMX hB_block
        (idx := fun s ↦ padIdx (idxOf s)) (idx' := padIdx t₀) (hroll.1.1 t₀)
        (Set.disjoint_iUnion_left.mpr fun s ↦ hroll.2.2.1 s t₀)
        (fun s ↦ hroll.1.2 (Fin.ne_of_val_ne (Nat.ne_of_lt s.isLt)))
        ih_ind hψ hψ_eq (fun m ↦ m t₀) (measurable_pi_apply t₀) (fun h ↦ h.1 t₀)
        (fun ω i ↦ hM_lt ω t₀ i) upd
      have hH_eq : ∀ ω, (fun t ↦ B t ω, fun s : Fin (k + 1) ↦
            C ⟨s.val, lt_of_lt_of_le s.isLt hk⟩ ω) =
          upd (fun t ↦ B t ω, fun s ↦ C (idxOf s) ω) (mrOtpEncryptNat (B t₀ ω) (M t₀ ω)
            (qkdExtractKeyNat (B t₀ ω) id (fun n ↦ X (padIdx t₀ n) ω))) := fun ω ↦
        Prod.ext rfl (funext fun s ↦ by
          cases s using Fin.lastCases with
          | last => ext i; simp [upd, C, K, t₀, qkdExtractKeyNat_def, qkdExtractKeyOn_def]
          | cast j => simp only [upd, Fin.lastCases_castSucc]; rfl)
      have hsnoc : ∀ ω, Fin.snoc (fun (s : Fin k) n ↦ X (padIdx (idxOf s) n) ω)
            (fun n ↦ X (padIdx t₀ n) ω) =
          fun (s : Fin (k + 1)) n ↦ X (padIdx ⟨s.val, lt_of_lt_of_le s.isLt hk⟩ n) ω := fun ω ↦
        funext fun s ↦ by cases s using Fin.lastCases <;> simp [t₀, idxOf]
      exact ⟨by rw [funext hH_eq]; exact hind', ψ', hψ',
        fun ω ↦ by rw [← hsnoc ω]; exact (hH_eq ω).trans (hψ'_eq ω)⟩
  have hM_C : (fun ω t ↦ M t ω) ⟂ᵢ[P] (fun ω t ↦ C t ω) :=
    (hind_prefix N le_rfl).1.comp measurable_id measurable_snd
  refine ⟨hX.iIndepFun_of_measurable_blockSigma hroll.2.1 hroll.2.2.2, hM_C, fun t m c hpos ↦ ?_⟩
  let histSet : Set (∀ s : Fin N, Word (L s)) := {v | ∀ (s : Fin N) (hs : s ≤ t), v s = c s hs}
  rw [show (⋂ (s : Fin N) (hs : s ≤ t), C s ⁻¹' {c s hs}) =
      (fun ω s ↦ C s ω) ⁻¹' histSet by ext ω; simp [histSet]] at hpos ⊢
  exact cond_preimage_eq_of_indepFun (hM_C.comp (measurable_pi_apply t) measurable_id)
    (measurableSet_singleton m) MeasurableSet.of_discrete (Measurable.of_eval hC_m) hpos

/-! ### Dynamic Key Rolling and Base Transmission Overhead -/

/-- Dynamic base recurrence `B_{t+1} = f C_t B_t` starting from `B_0 = b0`. -/
def dynamicBaseSeq {L : ℕ} (f : Word L → ValidBase L → ValidBase L)
    (b0 : ValidBase L) (c : ℕ → Word L) : ℕ → ValidBase L
  | 0 => b0 | t + 1 => f (c t) (dynamicBaseSeq f b0 c t)
/-- Base step of `dynamicBaseSeq`. -/
@[simp] theorem dynamicBaseSeq_zero {L : ℕ} (f : Word L → ValidBase L → ValidBase L)
    (b0 : ValidBase L) (c : ℕ → Word L) : dynamicBaseSeq f b0 c 0 = b0 := by rfl
/-- Recurrence step of `dynamicBaseSeq`. -/
@[simp] theorem dynamicBaseSeq_succ {L : ℕ} (f : Word L → ValidBase L → ValidBase L)
    (b0 : ValidBase L) (c : ℕ → Word L) (t : ℕ) :
    dynamicBaseSeq f b0 c (t + 1) = f (c t) (dynamicBaseSeq f b0 c t) := by rfl

/-- Forward-exposure determinism: for every `t, k : ℕ`, `B_{t+k}` is the deterministic iteration
of `f` starting from `B_t` along the shifted ciphertext stream `r ↦ c (t + r)`. -/
theorem dynamicBaseSeq_add {L : ℕ} (f : Word L → ValidBase L → ValidBase L)
    (b0 : ValidBase L) (c : ℕ → Word L) (t k : ℕ) :
    dynamicBaseSeq f b0 c (t + k) =
      dynamicBaseSeq f (dynamicBaseSeq f b0 c t) (fun r ↦ c (t + r)) k := by
  induction k with | zero => simp | succ k ih => rw [← Nat.add_assoc]; simp [ih]

/-- Forward-exposure consequence: recovering `B_t` together with the public ciphertext stream `c`
uniquely determines `B_s` for every `s ≥ t`. -/
theorem dynamicBaseSeq_forward_exposure {L : ℕ} (f : Word L → ValidBase L → ValidBase L)
    (b0 b0' : ValidBase L) (c : ℕ → Word L) (t : ℕ)
    (ht : dynamicBaseSeq f b0 c t = dynamicBaseSeq f b0' c t) :
    ∀ s : ℕ, t ≤ s → dynamicBaseSeq f b0 c s = dynamicBaseSeq f b0' c s := by
  intro s hts; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hts
  rw [dynamicBaseSeq_add, dynamicBaseSeq_add, ht]

/-- Coupled dynamic `(B_t, C_t)` trajectory evolving via `B_{t+1} = f C_t B_t` and
`C_t = mrOtpEncryptNat B_t (m t) (k t)`. -/
def dynamicBC {L : ℕ} (f : Word L → ValidBase L → ValidBase L)
    (b0 : ValidBase L) (m k : ℕ → Word L) : ℕ → ValidBase L × Word L
  | 0 => (b0, mrOtpEncryptNat b0 (m 0) (k 0))
  | t + 1 =>
    let p := dynamicBC f b0 m k t
    (f p.2 p.1, mrOtpEncryptNat (f p.2 p.1) (m (t + 1)) (k (t + 1)))
/-- Base step for `dynamicBC`. -/
@[simp] theorem dynamicBC_zero {L : ℕ} (f : Word L → ValidBase L → ValidBase L)
    (b0 : ValidBase L) (m k : ℕ → Word L) :
    dynamicBC f b0 m k 0 = (b0, mrOtpEncryptNat b0 (m 0) (k 0)) := by rfl
/-- Recurrence step for `dynamicBC`. -/
@[simp] theorem dynamicBC_succ {L : ℕ} (f : Word L → ValidBase L → ValidBase L)
    (b0 : ValidBase L) (m k : ℕ → Word L) (t : ℕ) :
    dynamicBC f b0 m k (t + 1) =
      (f (dynamicBC f b0 m k t).2 (dynamicBC f b0 m k t).1,
       mrOtpEncryptNat (f (dynamicBC f b0 m k t).2 (dynamicBC f b0 m k t).1)
         (m (t + 1)) (k (t + 1))) := by rfl

/-- Joint history space `(C_0..C_t, B_0..B_t, M_0..M_t)` up to session `t`. -/
abbrev DynamicHistory (L t : ℕ) :=
  (Fin (t + 1) → Word L) × (Fin (t + 1) → ValidBase L) × (Fin (t + 1) → Word L)

/-- Joint law of `(C_0..C_t, B_0..B_t, M_0..M_t)` under `(Ω, P)` for dynamic key rolling. -/
def dynamicJointLaw {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (f : Word L → ValidBase L → ValidBase L) (B0 : Ω → ValidBase L)
    (M K : ℕ → Ω → Word L) (P : Measure Ω) (t : ℕ) : Measure (DynamicHistory L t) :=
  P.map fun ω ↦
    (fun s : Fin (t + 1) ↦ (dynamicBC f (B0 ω) (fun r ↦ M r ω) (fun r ↦ K r ω) s.val).2,
     fun s : Fin (t + 1) ↦ (dynamicBC f (B0 ω) (fun r ↦ M r ω) (fun r ↦ K r ω) s.val).1,
     fun s : Fin (t + 1) ↦ M s.val ω)
/-- Definitional unfolding of `dynamicJointLaw`. -/
theorem dynamicJointLaw_def {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (f : Word L → ValidBase L → ValidBase L) (B0 : Ω → ValidBase L)
    (M K : ℕ → Ω → Word L) (P : Measure Ω) (t : ℕ) :
    dynamicJointLaw f B0 M K P t = P.map (fun ω ↦
      (fun s : Fin (t + 1) ↦ (dynamicBC f (B0 ω) (fun r ↦ M r ω) (fun r ↦ K r ω) s.val).2,
       fun s : Fin (t + 1) ↦ (dynamicBC f (B0 ω) (fun r ↦ M r ω) (fun r ↦ K r ω) s.val).1,
       fun s : Fin (t + 1) ↦ M s.val ω)) := by rfl

/-- Perfect secrecy of `M_t` conditioned on `(C_0, ..., C_t)` for
`μ : Measure (DynamicHistory L t)`. -/
def DynamicStepPerfectSecrecy {L : ℕ} (t : ℕ) (μ : Measure (DynamicHistory L t)) : Prop :=
  ∀ (m : Word L) (c : Fin (t + 1) → Word L), μ {h | h.1 = c} ≠ 0 →
    μ[{h | h.2.2 (Fin.last t) = m} | {h | h.1 = c}] = μ {h | h.2.2 (Fin.last t) = m}
/-- Definitional unfolding of `DynamicStepPerfectSecrecy`. -/
theorem DynamicStepPerfectSecrecy_def {L : ℕ} (t : ℕ) (μ : Measure (DynamicHistory L t)) :
    DynamicStepPerfectSecrecy t μ ↔
      ∀ (m : Word L) (c : Fin (t + 1) → Word L), μ {h | h.1 = c} ≠ 0 →
        μ[{h | h.2.2 (Fin.last t) = m} | {h | h.1 = c}] = μ {h | h.2.2 (Fin.last t) = m} :=
  Iff.rfl

/-- Dynamic rolling invariant predicate: existence of a property `Inv` on joint distributions
`Measure (DynamicHistory L t)` holding at session `0`, preserved at every step `t → t + 1`, and
implying `DynamicStepPerfectSecrecy` for every `t`. -/
def HasDynamicRollingInvariant {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (f : Word L → ValidBase L → ValidBase L) (B0 : Ω → ValidBase L)
    (M K : ℕ → Ω → Word L) (P : Measure Ω) : Prop :=
  ∃ Inv : ∀ t : ℕ, Measure (DynamicHistory L t) → Prop, Inv 0 (dynamicJointLaw f B0 M K P 0) ∧
    (∀ t : ℕ, Inv t (dynamicJointLaw f B0 M K P t) →
      Inv (t + 1) (dynamicJointLaw f B0 M K P (t + 1))) ∧
    (∀ t : ℕ, ∀ μ : Measure (DynamicHistory L t), Inv t μ → DynamicStepPerfectSecrecy t μ)
/-- Definitional unfolding of `HasDynamicRollingInvariant`. -/
theorem HasDynamicRollingInvariant_def {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (f : Word L → ValidBase L → ValidBase L) (B0 : Ω → ValidBase L)
    (M K : ℕ → Ω → Word L) (P : Measure Ω) :
    HasDynamicRollingInvariant f B0 M K P ↔ ∃ Inv : ∀ t : ℕ, Measure (DynamicHistory L t) → Prop,
      Inv 0 (dynamicJointLaw f B0 M K P 0) ∧
      (∀ t : ℕ, Inv t (dynamicJointLaw f B0 M K P t) →
        Inv (t + 1) (dynamicJointLaw f B0 M K P (t + 1))) ∧
      (∀ t : ℕ, ∀ μ : Measure (DynamicHistory L t),
        Inv t μ → DynamicStepPerfectSecrecy t μ) := Iff.rfl

/-- Any dynamic rolling invariant certifies step-`t` perfect secrecy for every `t`. -/
theorem HasDynamicRollingInvariant.perfect_secrecy {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : Word L → ValidBase L → ValidBase L} {B0 : Ω → ValidBase L}
    {M K : ℕ → Ω → Word L} {P : Measure Ω} (h : HasDynamicRollingInvariant f B0 M K P) (t : ℕ) :
    DynamicStepPerfectSecrecy t (dynamicJointLaw f B0 M K P t) := by
  obtain ⟨Inv, h0, hstep, hsec⟩ := h
  have hInv : ∀ n, Inv n (dynamicJointLaw f B0 M K P n) := fun n ↦ by
    induction n with | zero => exact h0 | succ n ih => exact hstep n ih
  exact hsec t _ (hInv t)

/-- Coupled dynamic trajectory `(B_t, K_t, C_t)` driven by disjoint pad streams `w` via
Algorithm 1 (`qkdExtractKeyNat`). -/
def dynamicQkdStep {L : ℕ} (f : Word L → ValidBase L → ValidBase L)
    (b0 : ValidBase L) (m : ℕ → Word L) (w : ℕ → ℕ → Bool) : ℕ → ValidBase L × Word L × Word L
  | 0 => let k0 := qkdExtractKeyNat b0 id (w 0); (b0, k0, mrOtpEncryptNat b0 (m 0) k0)
  | t + 1 =>
    let p := dynamicQkdStep f b0 m w t; let bNext := f p.2.2 p.1
    let kNext := qkdExtractKeyNat bNext id (w (t + 1))
    (bNext, kNext, mrOtpEncryptNat bNext (m (t + 1)) kNext)

/-- Sufficiency of fresh independent pads for dynamic key rolling: when `B0` comes from a block
`baseBlock0` of an `IdealQKDSource X P`, each key `K_t` is extracted from a fresh disjoint pad
block `padIdx t`, and messages `M` are independent of `X` and stay within the dynamic base
bounds, then `HasDynamicRollingInvariant f B0 M K P` and step-`t` perfect secrecy hold for every
deterministic update `f` and every `t`. -/
theorem hasDynamicRollingInvariant_of_fresh_qkd_pads {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → Bool} (hX : IdealQKDSource X P)
    (f : Word L → ValidBase L → ValidBase L) {baseBlock0 : Set ℕ} {B0 : Ω → ValidBase L}
    (hB0 : Measurable[TauCeti.Probability.blockSigma X baseBlock0] B0)
    {padIdx : ℕ → ℕ → ℕ} (hpad_inj : ∀ t, Function.Injective (padIdx t))
    (hpad_disj : Pairwise fun s t ↦ Disjoint (Set.range (padIdx s)) (Set.range (padIdx t)))
    (hdisj0 : ∀ t, Disjoint baseBlock0 (Set.range (padIdx t)))
    {M : ℕ → Ω → Word L} (hM : ∀ t, Measurable (M t))
    (hMX : (fun ω t ↦ M t ω) ⟂ᵢ[P] (fun ω n ↦ X n ω))
    (hM_lt : ∀ ω t i, M t ω i <
      (dynamicQkdStep f (B0 ω) (fun r ↦ M r ω) (fun r n ↦ X (padIdx r n) ω) t).1.1 i) :
    let K : ℕ → Ω → Word L :=
      fun t ω ↦ (dynamicQkdStep f (B0 ω) (fun r ↦ M r ω) (fun r n ↦ X (padIdx r n) ω) t).2.1
    HasDynamicRollingInvariant f B0 M K P ∧
      ∀ t : ℕ, DynamicStepPerfectSecrecy t (dynamicJointLaw f B0 M K P t) := by
  intro K
  have hB0_m := hB0.mono (TauCeti.Probability.blockSigma_le baseBlock0 fun n _ ↦ hX.1 n) le_rfl
  have hM_vec : Measurable (fun ω r ↦ M r ω) := Measurable.of_eval hM
  let step : ℕ → Ω → ValidBase L × Word L × Word L :=
    fun t ω ↦ dynamicQkdStep f (B0 ω) (fun r ↦ M r ω) (fun r n ↦ X (padIdx r n) ω) t
  have hBC : ∀ t ω, dynamicBC f (B0 ω) (fun r ↦ M r ω) (fun r ↦ K r ω) t =
      ((step t ω).1, (step t ω).2.2) := fun t ω ↦ by
    induction t with | zero => rfl | succ t ih => rw [dynamicBC_succ, ih]; rfl
  let H : ∀ t : ℕ, Ω → (Fin (t + 1) → Word L) × (Fin (t + 1) → ValidBase L) :=
    fun t ω ↦ (fun s : Fin (t + 1) ↦ (step s.val ω).2.2, fun s : Fin (t + 1) ↦ (step s.val ω).1)
  have hind_all : ∀ t : ℕ, ((fun ω r ↦ M r ω) ⟂ᵢ[P] H t) ∧
      ∃ ψ : (ℕ → Word L) × (ValidBase L × (Fin (t + 1) → ℕ → Bool)) →
          ((Fin (t + 1) → Word L) × (Fin (t + 1) → ValidBase L)),
        Measurable ψ ∧ ∀ ω, H t ω = ψ (fun r ↦ M r ω,
          (B0 ω, fun s n ↦ X (padIdx s.val n) ω)) := by
    intro t; induction t with
    | zero =>
      let idx0 : Fin 0 → ℕ → ℕ := fun s ↦ s.elim0
      have hM_B0 : (fun ω r ↦ M r ω) ⟂ᵢ[P] B0 := ProbabilityTheory.indep_of_indep_of_le hMX le_rfl
        (hB0.comap_le.trans (blockSigma_le_comap_stream X baseBlock0))
      obtain ⟨h0, ψ₀, hψ₀, hψ₀_eq⟩ := indepFun_qkd_iter_step hX hM_vec hMX hB0
        (idx := idx0) (idx' := padIdx 0) (hpad_inj 0) (hdisj0 0) (fun s ↦ s.elim0)
        hM_B0 (ψ := fun p ↦ p.2.1) (measurable_fst.comp measurable_snd)
        (fun _ ↦ rfl) (fun m ↦ m 0) (measurable_pi_apply 0) id (fun ω i ↦ hM_lt ω 0 i)
        (fun b0 c0 ↦ (fun _ : Fin 1 ↦ c0, fun _ : Fin 1 ↦ b0))
      have hH0 : ∀ ω, H 0 ω = (fun _ : Fin 1 ↦ mrOtpEncryptNat (B0 ω) (M 0 ω)
            (qkdExtractKeyNat (B0 ω) id (fun n ↦ X (padIdx 0 n) ω)), fun _ : Fin 1 ↦ B0 ω) :=
        fun ω ↦ Prod.ext (funext fun s ↦ by rw [Fin.eq_zero s]; rfl)
          (funext fun s ↦ by rw [Fin.eq_zero s]; rfl)
      have hsnoc0 : ∀ ω, Fin.snoc (fun (s : Fin 0) n ↦ X (idx0 s n) ω)
            (fun n ↦ X (padIdx 0 n) ω) = fun (s : Fin 1) n ↦ X (padIdx s.val n) ω :=
        fun ω ↦ funext fun s ↦ by rw [Fin.eq_zero s]; rfl
      exact ⟨by rw [funext hH0]; exact h0, ψ₀, hψ₀,
        fun ω ↦ by rw [hH0 ω, ← hsnoc0 ω]; exact hψ₀_eq ω⟩
    | succ t ih =>
      obtain ⟨ih_ind, ψ, hψ, hψ_eq⟩ := ih
      let upd : ((Fin (t + 1) → Word L) × (Fin (t + 1) → ValidBase L)) → Word L →
          ((Fin (t + 2) → Word L) × (Fin (t + 2) → ValidBase L)) :=
        fun h c ↦ (Fin.snoc h.1 c, Fin.snoc h.2 (f (h.1 (Fin.last t)) (h.2 (Fin.last t))))
      obtain ⟨hsucc, ψ', hψ', hψ'_eq⟩ := indepFun_qkd_iter_step hX hM_vec hMX hB0
        (idx := fun s : Fin (t + 1) ↦ padIdx s.val) (idx' := padIdx (t + 1)) (hpad_inj (t + 1))
        (hdisj0 (t + 1)) (fun s ↦ hpad_disj (Nat.ne_of_lt s.isLt)) ih_ind hψ hψ_eq
        (fun m ↦ m (t + 1)) (measurable_pi_apply (t + 1))
        (fun h ↦ f (h.1 (Fin.last t)) (h.2 (Fin.last t))) (fun ω i ↦ hM_lt ω (t + 1) i) upd
      have hH_eq : ∀ ω, H (t + 1) ω = upd (H t ω)
          (mrOtpEncryptNat (f ((H t ω).1 (Fin.last t)) ((H t ω).2 (Fin.last t))) (M (t + 1) ω)
            (qkdExtractKeyNat (f ((H t ω).1 (Fin.last t)) ((H t ω).2 (Fin.last t))) id
              (fun n ↦ X (padIdx (t + 1) n) ω))) := fun ω ↦ by
        ext s <;> cases s using Fin.lastCases <;>
          simp [upd, Fin.snoc_last, Fin.snoc_castSucc, H, step, dynamicQkdStep]
      have hsnoc : ∀ ω, Fin.snoc (fun (s : Fin (t + 1)) n ↦ X (padIdx s.val n) ω)
            (fun n ↦ X (padIdx (t + 1) n) ω) = fun (s : Fin (t + 2)) n ↦ X (padIdx s.val n) ω :=
        fun ω ↦ funext fun s ↦ by cases s using Fin.lastCases <;> simp
      exact ⟨by rw [funext hH_eq]; exact hsucc, ψ', hψ',
        fun ω ↦ by rw [hH_eq ω, ← hsnoc ω]; exact hψ'_eq ω⟩
  let Inv : ∀ t : ℕ, Measure (DynamicHistory L t) → Prop := fun t μ ↦ IsProbabilityMeasure μ ∧
    (fun h : DynamicHistory L t ↦ h.2.2) ⟂ᵢ[μ] (fun h : DynamicHistory L t ↦ (h.1, h.2.1))
  have hInv : ∀ t : ℕ, Inv t (dynamicJointLaw f B0 M K P t) := fun t ↦ by
    obtain ⟨hMt_Ht, ψ, hψ, hψ_eq⟩ := hind_all t
    have hHt_m : Measurable (H t) := by
      rw [show H t = ψ ∘ fun ω ↦ (fun r ↦ M r ω, (B0 ω, fun s n ↦ X (padIdx s.val n) ω)) from
        funext hψ_eq]
      exact hψ.comp (hM_vec.prodMk (hB0_m.prodMk
        (Measurable.of_eval fun s ↦ Measurable.of_eval fun n ↦ hX.1 (padIdx s.val n))))
    have hmap_m : Measurable (fun ω ↦ ((H t ω).1, (H t ω).2, fun s : Fin (t + 1) ↦ M s.val ω)) :=
      (measurable_fst.comp hHt_m).prodMk ((measurable_snd.comp hHt_m).prodMk
        (Measurable.of_eval fun s : Fin (t + 1) ↦ hM s.val))
    have hlaw : dynamicJointLaw f B0 M K P t = P.map (fun ω ↦
        ((H t ω).1, (H t ω).2, fun s : Fin (t + 1) ↦ M s.val ω)) := by
      rw [dynamicJointLaw_def]; congr 1; ext ω s <;> simp [H, hBC]
    refine ⟨by rw [hlaw]; infer_instance,
      ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mpr fun A Bset _ _ ↦ ?_⟩
    rw [hlaw,
      Measure.map_apply hmap_m (MeasurableSet.of_discrete.inter MeasurableSet.of_discrete),
      Measure.map_apply hmap_m MeasurableSet.of_discrete,
      Measure.map_apply hmap_m MeasurableSet.of_discrete]
    exact ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp (hMt_Ht.comp
      (Measurable.of_eval fun s : Fin (t + 1) ↦ measurable_pi_apply s.val) measurable_id)
      A Bset MeasurableSet.of_discrete MeasurableSet.of_discrete
  have hDyn : HasDynamicRollingInvariant f B0 M K P := ⟨Inv, hInv 0, fun t _ ↦ hInv (t + 1),
    fun t μ ⟨_, hind⟩ m c hc ↦ (cond_preimage_eq_of_indepFun (hind.comp
      (measurable_pi_apply (Fin.last t)) measurable_fst) (measurableSet_singleton m)
      (measurableSet_singleton c) measurable_fst hc).1⟩
  exact ⟨hDyn, fun t ↦ hDyn.perfect_secrecy t⟩

/-- Special case of `hasDynamicRollingInvariant_of_fresh_qkd_pads` when `f _ b = b` is constant
(fixed initial base `B0` carried across all sessions). -/
theorem hasDynamicRollingInvariant_const {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → Bool} (hX : IdealQKDSource X P)
    {baseBlock0 : Set ℕ} {B0 : Ω → ValidBase L}
    (hB0 : Measurable[TauCeti.Probability.blockSigma X baseBlock0] B0)
    {padIdx : ℕ → ℕ → ℕ} (hpad_inj : ∀ t, Function.Injective (padIdx t))
    (hpad_disj : Pairwise fun s t ↦ Disjoint (Set.range (padIdx s)) (Set.range (padIdx t)))
    (hdisj0 : ∀ t, Disjoint baseBlock0 (Set.range (padIdx t)))
    {M : ℕ → Ω → Word L} (hM : ∀ t, Measurable (M t))
    (hMX : (fun ω t ↦ M t ω) ⟂ᵢ[P] (fun ω n ↦ X n ω)) (hM_lt : ∀ ω t i, M t ω i < (B0 ω).1 i) :
    let f : Word L → ValidBase L → ValidBase L := fun _ b ↦ b
    let K : ℕ → Ω → Word L :=
      fun t ω ↦ (dynamicQkdStep f (B0 ω) (fun r ↦ M r ω) (fun r n ↦ X (padIdx r n) ω) t).2.1
    HasDynamicRollingInvariant f B0 M K P := by
  intro f K
  have hBc : ∀ ω t,
      (dynamicQkdStep f (B0 ω) (fun r ↦ M r ω) (fun r n ↦ X (padIdx r n) ω) t).1 = B0 ω := by
    intro ω t; induction t with | zero => rfl | succ t ih => simp only [dynamicQkdStep, f, ih]
  exact (hasDynamicRollingInvariant_of_fresh_qkd_pads hX f hB0 hpad_inj hpad_disj hdisj0 hM hMX
    (fun ω t i ↦ by rw [hBc ω t]; exact hM_lt ω t i)).1

/-! ### Key Consumption and Overhead of Base Transmission -/

/-- Total QKD key material consumed per session: `(∑ i : Fin L, log₂ (b i)) + L * β`. -/
def sessionTotalKeyBits {L : ℕ} (b : Fin L → ℕ) (β : ℝ) : ℝ :=
  (∑ i : Fin L, Real.logb 2 (b i)) + (L : ℝ) * β
/-- Definitional unfolding of `sessionTotalKeyBits`. -/
theorem sessionTotalKeyBits_def {L : ℕ} (b : Fin L → ℕ) (β : ℝ) :
    sessionTotalKeyBits b β = (∑ i : Fin L, Real.logb 2 (b i)) + (L : ℝ) * β := by rfl

/-- Base transmission overhead fraction relative to pad entropy: `(L * β) / ∑ i, log₂ (b i)`. -/
def baseOverheadFraction {L : ℕ} (b : Fin L → ℕ) (β : ℝ) : ℝ :=
  ((L : ℝ) * β) / (∑ i : Fin L, Real.logb 2 (b i))
/-- Definitional unfolding of `baseOverheadFraction`. -/
theorem baseOverheadFraction_def {L : ℕ} (b : Fin L → ℕ) (β : ℝ) :
    baseOverheadFraction b β = ((L : ℝ) * β) / (∑ i : Fin L, Real.logb 2 (b i)) := by rfl

/-- Equivalent form in terms of the average base entropy `(1 / L) ∑ i, log₂ (b i)`. -/
theorem baseOverheadFraction_eq_div_avg {L : ℕ} (hL : L ≠ 0) (b : Fin L → ℕ) (β : ℝ) :
    baseOverheadFraction b β = β / ((∑ i : Fin L, Real.logb 2 (b i)) / (L : ℝ)) := by
  have _ : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  rw [baseOverheadFraction_def, div_div_eq_mul_div, mul_comm β]

/-- When `β / ε ≤ (1 / L) ∑ i, log₂ (b i)` with `0 < β, ε`, the overhead fraction is at most
`ε`. -/
theorem baseOverheadFraction_le_of_avg_ge {L : ℕ} (hL : 0 < L) (b : Fin L → ℕ) {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (havg : β / ε ≤ (∑ i : Fin L, Real.logb 2 (b i)) / (L : ℝ)) :
    baseOverheadFraction b β ≤ ε := by
  rw [baseOverheadFraction_eq_div_avg hL.ne', div_le_iff₀ (lt_of_lt_of_le (div_pos hβ hε) havg)]
  linarith [(div_le_iff₀ hε).mp havg]

/-- Binary degenerate case: when `0 < L`, `b i = 2` for all `i`, and `β = 1`, the base overhead
equals the pad length (`baseOverheadFraction b 1 = 1` and `sessionTotalKeyBits b 1 = 2 * L`). -/
theorem baseOverheadFraction_binary_eq_one {L : ℕ} (hL : 0 < L) (b : Fin L → ℕ)
    (hb2 : ∀ i, b i = 2) : baseOverheadFraction b 1 = 1 ∧ sessionTotalKeyBits b 1 = 2 * (L : ℝ) :=
  let hsum : ∑ i : Fin L, Real.logb 2 (b i) = (L : ℝ) := by simp [hb2]
  ⟨by rw [baseOverheadFraction_def, hsum, mul_one, div_self (Nat.cast_ne_zero.mpr hL.ne')],
   by rw [sessionTotalKeyBits_def, hsum, mul_one, two_mul]⟩

end Papers.arxiv_2606_18526
