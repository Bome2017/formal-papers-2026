module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11844.ChannelShufflePadding

import Mathlib.Data.Fintype.BigOperators

/-!
# Monotonicity Between Combinatorial and Non-Cooperative Combinatorial NDT

Constructs `concatShuffleCode` to concatenate two MapReduce shuffle codes on `A₁`-bit and
`A₂`-bit IVAs into a `(A₁ + A₂)`-bit code of blocklength `n₁ + n₂` with additive power budget
and union-bound error probability, and proves `combinatorialNDT_le_nonCoopCombinatorialNDT`
by combining `NonCoopMapReduceShuffleCode.toMapReduceShuffleCode` with `exists_paddedSubCode`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

/-! ### 1. Concatenating Two Shuffle Codes Across Bit-Widths -/

private lemma ivaJointMeasure_singleton_pos {K M A : ℕ}
    (v : Fin K → Fin M → Fin A → Bool) : ivaJointMeasure K M A {v} ≠ 0 :=
  ivaJointMeasure_singleton_ne_zero v

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hsub : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω
        exact Finset.sum_insert ha
      rw [hsub]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Concatenates an `A₁`-bit shuffle code of blocklength `n₁` and an `A₂`-bit shuffle code of
blocklength `n₂` into an `A`-bit shuffle code of blocklength `n₁ + n₂` (`hA : A₁ + A₂ = A`). -/
def concatShuffleCode {K M A A₁ A₂ n₁ n₂ : ℕ} {assign : FileAssignment K M}
    (hA : A₁ + A₂ = A)
    (c₁ : MapReduceShuffleCode K M A₁ n₁ assign)
    (c₂ : MapReduceShuffleCode K M A₂ n₂ assign) :
    MapReduceShuffleCode K M A (n₁ + n₂) assign :=
  let eIdx : Fin A₁ ⊕ Fin A₂ ≃ Fin A := finSumFinEquiv.trans (finCongr hA)
  let eTime : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
  let p₁ : ∀ {k : Fin K},
      (Fin K → {p : Fin M // p ∈ assign k} → Fin A → Bool) →
      (Fin K → {p : Fin M // p ∈ assign k} → Fin A₁ → Bool) :=
    fun {_} loc q p i ↦ loc q p (eIdx (Sum.inl i))
  let p₂ : ∀ {k : Fin K},
      (Fin K → {p : Fin M // p ∈ assign k} → Fin A → Bool) →
      (Fin K → {p : Fin M // p ∈ assign k} → Fin A₂ → Bool) :=
    fun {_} loc q p j ↦ loc q p (eIdx (Sum.inr j))
  { enc := fun k loc H t ↦
      match eTime.symm t with
      | Sum.inl s₁ => c₁.enc k (p₁ loc) (fun s ↦ H (eTime (Sum.inl s))) s₁
      | Sum.inr s₂ => c₂.enc k (p₂ loc) (fun s ↦ H (eTime (Sum.inr s))) s₂
    measurable_enc := fun k loc ↦ by
      refine Measurable.of_eval fun t ↦ ?_
      cases hs : eTime.symm t with
      | inl s₁ =>
          dsimp only
          have hm :
              (fun H : ChannelRealization K (n₁ + n₂) ↦
                c₁.enc k (p₁ loc) (fun s ↦ H (eTime (Sum.inl s))) s₁) =
              (fun H : ChannelRealization K n₁ ↦ c₁.enc k (p₁ loc) H s₁) ∘
                (fun H s ↦ H (eTime (Sum.inl s))) := rfl
          rw [hm]
          exact ((measurable_pi_apply s₁).comp (c₁.measurable_enc k _)).comp
            (Measurable.of_eval fun s ↦ measurable_pi_apply (eTime (Sum.inl s)))
      | inr s₂ =>
          dsimp only
          have hm :
              (fun H : ChannelRealization K (n₁ + n₂) ↦
                c₂.enc k (p₂ loc) (fun s ↦ H (eTime (Sum.inr s))) s₂) =
              (fun H : ChannelRealization K n₂ ↦ c₂.enc k (p₂ loc) H s₂) ∘
                (fun H s ↦ H (eTime (Sum.inr s))) := rfl
          rw [hm]
          exact ((measurable_pi_apply s₂).comp (c₂.measurable_enc k _)).comp
            (Measurable.of_eval fun s ↦ measurable_pi_apply (eTime (Sum.inr s)))
    dec := fun k p hp loc Y H x ↦
      match eIdx.symm x with
      | Sum.inl i =>
          c₁.dec k p hp (p₁ loc) (fun s ↦ Y (eTime (Sum.inl s)))
            (fun s ↦ H (eTime (Sum.inl s))) i
      | Sum.inr j =>
          c₂.dec k p hp (p₂ loc) (fun s ↦ Y (eTime (Sum.inr s)))
            (fun s ↦ H (eTime (Sum.inr s))) j
    measurable_dec := fun k p hp loc ↦ by
      refine Measurable.of_eval fun x ↦ ?_
      cases hx : eIdx.symm x with
      | inl i =>
          have hmY :
              Measurable (fun q : (Fin (n₁ + n₂) → ℂ) × ChannelRealization K (n₁ + n₂) ↦
                ((fun s ↦ q.1 (eTime (Sum.inl s))), (fun s ↦ q.2 (eTime (Sum.inl s))))) :=
            (Measurable.of_eval fun s ↦
              (measurable_pi_apply (eTime (Sum.inl s))).comp measurable_fst).prodMk
              (Measurable.of_eval fun s ↦
                (measurable_pi_apply (eTime (Sum.inl s))).comp measurable_snd)
          have hcomp :
              (fun q : (Fin (n₁ + n₂) → ℂ) × ChannelRealization K (n₁ + n₂) ↦
                c₁.dec k p hp (p₁ loc) (fun s ↦ q.1 (eTime (Sum.inl s)))
                  (fun s ↦ q.2 (eTime (Sum.inl s))) i) =
              (fun w : Fin A₁ → Bool ↦ w i) ∘
                Function.uncurry (c₁.dec k p hp (p₁ loc)) ∘
                (fun q ↦
                  ((fun s ↦ q.1 (eTime (Sum.inl s))), (fun s ↦ q.2 (eTime (Sum.inl s))))) := rfl
          simp only [Function.uncurry, hx]
          rw [hcomp]
          exact Measurable.of_discrete.comp ((c₁.measurable_dec k p hp _).comp hmY)
      | inr j =>
          have hmY :
              Measurable (fun q : (Fin (n₁ + n₂) → ℂ) × ChannelRealization K (n₁ + n₂) ↦
                ((fun s ↦ q.1 (eTime (Sum.inr s))), (fun s ↦ q.2 (eTime (Sum.inr s))))) :=
            (Measurable.of_eval fun s ↦
              (measurable_pi_apply (eTime (Sum.inr s))).comp measurable_fst).prodMk
              (Measurable.of_eval fun s ↦
                (measurable_pi_apply (eTime (Sum.inr s))).comp measurable_snd)
          have hcomp :
              (fun q : (Fin (n₁ + n₂) → ℂ) × ChannelRealization K (n₁ + n₂) ↦
                c₂.dec k p hp (p₂ loc) (fun s ↦ q.1 (eTime (Sum.inr s)))
                  (fun s ↦ q.2 (eTime (Sum.inr s))) j) =
              (fun w : Fin A₂ → Bool ↦ w j) ∘
                Function.uncurry (c₂.dec k p hp (p₂ loc)) ∘
                (fun q ↦
                  ((fun s ↦ q.1 (eTime (Sum.inr s))), (fun s ↦ q.2 (eTime (Sum.inr s))))) := rfl
          simp only [Function.uncurry, hx]
          rw [hcomp]
          exact Measurable.of_discrete.comp ((c₂.measurable_dec k p hp _).comp hmY) }

lemma concatShuffleCode_satisfiesPower_and_errorProb {K M A A₁ A₂ n₁ n₂ : ℕ}
    {assign : FileAssignment K M} (hA : A₁ + A₂ = A)
    (c₁ : MapReduceShuffleCode K M A₁ n₁ assign)
    (c₂ : MapReduceShuffleCode K M A₂ n₂ assign)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {P : ℝ}
    (hc₁ : c₁.SatisfiesPower μ P) (hc₂ : c₂.SatisfiesPower μ P) :
    (concatShuffleCode hA c₁ c₂).SatisfiesPower μ P ∧
      (concatShuffleCode hA c₁ c₂).errorProb μ ≤ c₁.errorProb μ + c₂.errorProb μ := by
  let _ : IsProbabilityMeasure (channelFadingMeasure K n₁ μ) :=
    isProbabilityMeasure_channelFadingMeasure K n₁
  let _ : IsProbabilityMeasure (channelFadingMeasure K n₂ μ) :=
    isProbabilityMeasure_channelFadingMeasure K n₂
  let _ : IsProbabilityMeasure (channelFadingMeasure K (n₁ + n₂) μ) :=
    isProbabilityMeasure_channelFadingMeasure K (n₁ + n₂)
  let _ : IsProbabilityMeasure (shuffleSampleMeasure K M A (n₁ + n₂) μ) :=
    isProbabilityMeasure_shuffleSampleMeasure K M A (n₁ + n₂)
  let c := concatShuffleCode hA c₁ c₂
  let eSplit := ivaSplitEquiv (K := K) (M := M) hA
  let eTime : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
  let ι₁ : Fin n₁ ↪ Fin (n₁ + n₂) :=
    ⟨fun s ↦ eTime (Sum.inl s), fun a b h ↦ Sum.inl.inj (eTime.injective h)⟩
  let ι₂ : Fin n₂ ↪ Fin (n₁ + n₂) :=
    ⟨fun s ↦ eTime (Sum.inr s), fun a b h ↦ Sum.inr.inj (eTime.injective h)⟩
  let ν := (channelFadingMeasure K (n₁ + n₂) μ).prod (channelNoiseMeasure K (n₁ + n₂))
  let ν₁ := (channelFadingMeasure K n₁ μ).prod (channelNoiseMeasure K n₁)
  let ν₂ := (channelFadingMeasure K n₂ μ).prod (channelNoiseMeasure K n₂)
  let _ : IsProbabilityMeasure ν := inferInstance
  let _ : IsProbabilityMeasure ν₁ := inferInstance
  let _ : IsProbabilityMeasure ν₂ := inferInstance
  let projH₁ : ChannelRealization K (n₁ + n₂) → ChannelRealization K n₁ := fun H s ↦ H (ι₁ s)
  let projH₂ : ChannelRealization K (n₁ + n₂) → ChannelRealization K n₂ := fun H s ↦ H (ι₂ s)
  let projZ₁ : (Fin (n₁ + n₂) → Fin K → ℂ) → (Fin n₁ → Fin K → ℂ) := fun Z s ↦ Z (ι₁ s)
  let projZ₂ : (Fin (n₁ + n₂) → Fin K → ℂ) → (Fin n₂ → Fin K → ℂ) := fun Z s ↦ Z (ι₂ s)
  have hprojH₁_m : Measurable projH₁ := Measurable.of_eval fun s ↦ measurable_pi_apply (ι₁ s)
  have hprojH₂_m : Measurable projH₂ := Measurable.of_eval fun s ↦ measurable_pi_apply (ι₂ s)
  have hprojZ₁_m : Measurable projZ₁ := Measurable.of_eval fun s ↦ measurable_pi_apply (ι₁ s)
  have hprojZ₂_m : Measurable projZ₂ := Measurable.of_eval fun s ↦ measurable_pi_apply (ι₂ s)
  have hmap₁ : ν.map (Prod.map projH₁ projZ₁) = ν₁ := by
    rw [← Measure.map_prod_map _ _ hprojH₁_m hprojZ₁_m,
      channelFadingMeasure_map_emb ι₁, channelNoiseMeasure_map_emb ι₁]
  have hmap₂ : ν.map (Prod.map projH₂ projZ₂) = ν₂ := by
    rw [← Measure.map_prod_map _ _ hprojH₂_m hprojZ₂_m,
      channelFadingMeasure_map_emb ι₂, channelNoiseMeasure_map_emb ι₂]
  let map₁ :
      ((Fin K → Fin M → Fin A → Bool) ×
        ChannelRealization K (n₁ + n₂) × (Fin (n₁ + n₂) → Fin K → ℂ)) →
      ((Fin K → Fin M → Fin A₁ → Bool) × ChannelRealization K n₁ × (Fin n₁ → Fin K → ℂ)) :=
    Prod.map (fun v ↦ (eSplit v).1) (Prod.map projH₁ projZ₁)
  let map₂ :
      ((Fin K → Fin M → Fin A → Bool) ×
        ChannelRealization K (n₁ + n₂) × (Fin (n₁ + n₂) → Fin K → ℂ)) →
      ((Fin K → Fin M → Fin A₂ → Bool) × ChannelRealization K n₂ × (Fin n₂ → Fin K → ℂ)) :=
    Prod.map (fun v ↦ (eSplit v).2) (Prod.map projH₂ projZ₂)
  have hmap₁_meas : Measurable map₁ :=
    Measurable.of_discrete.prodMap (hprojH₁_m.prodMap hprojZ₁_m)
  have hmap₂_meas : Measurable map₂ :=
    Measurable.of_discrete.prodMap (hprojH₂_m.prodMap hprojZ₂_m)
  have hiva₁ : (ivaJointMeasure K M A).map (fun v ↦ (eSplit v).1) = ivaJointMeasure K M A₁ := by
    have hcomp :
        (fun v : Fin K → Fin M → Fin A → Bool ↦ (eSplit v).1) = Prod.fst ∘ eSplit := rfl
    rw [hcomp, ← Measure.map_map measurable_fst Measurable.of_discrete,
      ivaJointMeasure_map_ivaSplitEquiv hA, Measure.map_fst_prod, measure_univ, one_smul]
  have hiva₂ : (ivaJointMeasure K M A).map (fun v ↦ (eSplit v).2) = ivaJointMeasure K M A₂ := by
    have hcomp :
        (fun v : Fin K → Fin M → Fin A → Bool ↦ (eSplit v).2) = Prod.snd ∘ eSplit := rfl
    rw [hcomp, ← Measure.map_map measurable_snd Measurable.of_discrete,
      ivaJointMeasure_map_ivaSplitEquiv hA, Measure.map_snd_prod, measure_univ, one_smul]
  have hfull₁ : (shuffleSampleMeasure K M A (n₁ + n₂) μ).map map₁ =
      shuffleSampleMeasure K M A₁ n₁ μ := by
    rw [shuffleSampleMeasure_def, shuffleSampleMeasure_def,
      ← Measure.map_prod_map _ _ Measurable.of_discrete (hprojH₁_m.prodMap hprojZ₁_m),
      hiva₁, hmap₁]
  have hfull₂ : (shuffleSampleMeasure K M A (n₁ + n₂) μ).map map₂ =
      shuffleSampleMeasure K M A₂ n₂ μ := by
    rw [shuffleSampleMeasure_def, shuffleSampleMeasure_def,
      ← Measure.map_prod_map _ _ Measurable.of_discrete (hprojH₂_m.prodMap hprojZ₂_m),
      hiva₂, hmap₂]
  have hp₁_eq : ∀ (v : Fin K → Fin M → Fin A → Bool) (k : Fin K) (q : Fin K)
      (p : {p : Fin M // p ∈ assign k}) (i : Fin A₁),
      localIvas assign v k q p ((finSumFinEquiv.trans (finCongr hA)) (Sum.inl i)) =
        localIvas assign (eSplit v).1 k q p i := by
    intro v k q p i
    rw [localIvas_apply, localIvas_apply, ivaSplitEquiv_apply_fst]
  have hp₂_eq : ∀ (v : Fin K → Fin M → Fin A → Bool) (k : Fin K) (q : Fin K)
      (p : {p : Fin M // p ∈ assign k}) (j : Fin A₂),
      localIvas assign v k q p ((finSumFinEquiv.trans (finCongr hA)) (Sum.inr j)) =
        localIvas assign (eSplit v).2 k q p j := by
    intro v k q p j
    rw [localIvas_apply, localIvas_apply, ivaSplitEquiv_apply_snd]
  have htx₁ : ∀ (ω : (Fin K → Fin M → Fin A → Bool) ×
      ChannelRealization K (n₁ + n₂) × (Fin (n₁ + n₂) → Fin K → ℂ))
      (k : Fin K) (s₁ : Fin n₁),
      c.txSignal ω k (ι₁ s₁) = c₁.txSignal (map₁ ω) k s₁ := by
    intro ω k s₁
    rw [MapReduceShuffleCode.txSignal_apply, MapReduceShuffleCode.txSignal_apply]
    dsimp only [c, concatShuffleCode, ι₁]
    change (match eTime.symm (eTime (Sum.inl s₁)) with
      | Sum.inl s₁' => _
      | Sum.inr s₂' => _) = _
    rw [eTime.symm_apply_apply]
    have hloc :
        (fun q p i ↦
            localIvas assign ω.1 k q p ((finSumFinEquiv.trans (finCongr hA)) (Sum.inl i))) =
          localIvas assign (eSplit ω.1).1 k := by
      ext q p i
      exact hp₁_eq ω.1 k q p i
    exact congrArg (fun loc ↦ c₁.enc k loc (projH₁ ω.2.1) s₁) hloc
  have htx₂ : ∀ (ω : (Fin K → Fin M → Fin A → Bool) ×
      ChannelRealization K (n₁ + n₂) × (Fin (n₁ + n₂) → Fin K → ℂ))
      (k : Fin K) (s₂ : Fin n₂),
      c.txSignal ω k (ι₂ s₂) = c₂.txSignal (map₂ ω) k s₂ := by
    intro ω k s₂
    rw [MapReduceShuffleCode.txSignal_apply, MapReduceShuffleCode.txSignal_apply]
    dsimp only [c, concatShuffleCode, ι₂]
    change (match eTime.symm (eTime (Sum.inr s₂)) with
      | Sum.inl s₁' => _
      | Sum.inr s₂' => _) = _
    rw [eTime.symm_apply_apply]
    have hloc :
        (fun q p j ↦
            localIvas assign ω.1 k q p ((finSumFinEquiv.trans (finCongr hA)) (Sum.inr j))) =
          localIvas assign (eSplit ω.1).2 k := by
      ext q p j
      exact hp₂_eq ω.1 k q p j
    exact congrArg (fun loc ↦ c₂.enc k loc (projH₂ ω.2.1) s₂) hloc
  have hc₁' := (c₁.satisfiesPower_iff μ P).mp hc₁
  have hc₂' := (c₂.satisfiesPower_iff μ P).mp hc₂
  constructor
  · rw [MapReduceShuffleCode.satisfiesPower_iff]
    have hint_c : ∀ (u : Fin K) (t : Fin (n₁ + n₂)),
        Integrable (fun ω ↦ ‖c.txSignal ω u t‖ ^ 2) (shuffleSampleMeasure K M A (n₁ + n₂) μ) := by
      intro u t
      cases hs : eTime.symm t with
      | inl s₁ =>
          have ht : t = ι₁ s₁ := eTime.symm_apply_eq.mp hs
          rw [ht]
          have hcomp :
              (fun ω ↦ ‖c.txSignal ω u (ι₁ s₁)‖ ^ 2) =
                (fun ω' ↦ ‖c₁.txSignal ω' u s₁‖ ^ 2) ∘ map₁ := by
            ext ω
            exact congrArg (fun z ↦ ‖z‖ ^ 2) (htx₁ ω u s₁)
          rw [hcomp]
          have hi := hc₁'.2.1 u s₁
          rw [← hfull₁] at hi
          exact (integrable_map_measure hi.aestronglyMeasurable hmap₁_meas.aemeasurable).mp hi
      | inr s₂ =>
          have ht : t = ι₂ s₂ := eTime.symm_apply_eq.mp hs
          rw [ht]
          have hcomp :
              (fun ω ↦ ‖c.txSignal ω u (ι₂ s₂)‖ ^ 2) =
                (fun ω' ↦ ‖c₂.txSignal ω' u s₂‖ ^ 2) ∘ map₂ := by
            ext ω
            exact congrArg (fun z ↦ ‖z‖ ^ 2) (htx₂ ω u s₂)
          rw [hcomp]
          have hi := hc₂'.2.1 u s₂
          rw [← hfull₂] at hi
          exact (integrable_map_measure hi.aestronglyMeasurable hmap₂_meas.aemeasurable).mp hi
    refine ⟨hc₁'.1, hint_c, fun u ↦ ?_⟩
    have hsplit_sum :
        (∑ t : Fin (n₁ + n₂),
            ∫ ω, ‖c.txSignal ω u t‖ ^ 2 ∂shuffleSampleMeasure K M A (n₁ + n₂) μ) =
          (∑ s₁ : Fin n₁,
            ∫ ω', ‖c₁.txSignal ω' u s₁‖ ^ 2 ∂shuffleSampleMeasure K M A₁ n₁ μ) +
          (∑ s₂ : Fin n₂,
            ∫ ω', ‖c₂.txSignal ω' u s₂‖ ^ 2 ∂shuffleSampleMeasure K M A₂ n₂ μ) := by
      rw [← eTime.sum_comp, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
        have hi := hc₁'.2.1 u s₁
        rw [← hfull₁] at hi ⊢
        rw [integral_map hmap₁_meas.aemeasurable hi.aestronglyMeasurable]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        exact congrArg (fun z ↦ ‖z‖ ^ 2) (htx₁ ω u s₁)
      · refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
        have hi := hc₂'.2.1 u s₂
        rw [← hfull₂] at hi ⊢
        rw [integral_map hmap₂_meas.aemeasurable hi.aestronglyMeasurable]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        exact congrArg (fun z ↦ ‖z‖ ^ 2) (htx₂ ω u s₂)
    rw [hsplit_sum]
    calc
      (∑ s₁ : Fin n₁, ∫ ω', ‖c₁.txSignal ω' u s₁‖ ^ 2 ∂shuffleSampleMeasure K M A₁ n₁ μ) +
          (∑ s₂ : Fin n₂, ∫ ω', ‖c₂.txSignal ω' u s₂‖ ^ 2 ∂shuffleSampleMeasure K M A₂ n₂ μ)
          ≤ (n₁ : ℝ) * P + (n₂ : ℝ) * P := add_le_add (hc₁'.2.2 u) (hc₂'.2.2 u)
      _ = ((n₁ + n₂ : ℕ) : ℝ) * P := by push_cast; ring
  · rw [c.errorProb_def, c₁.errorProb_def, c₂.errorProb_def]
    let E₁ : Set ((Fin K → Fin M → Fin A₁ → Bool) ×
        ChannelRealization K n₁ × (Fin n₁ → Fin K → ℂ)) :=
      {ω₁ | ∃ (k : Fin K) (p : Fin M) (hp : p ∉ assign k),
        c₁.dec k p hp (localIvas assign ω₁.1 k) (c₁.rxSignal ω₁ k) ω₁.2.1 ≠ ω₁.1 k p}
    let E₂ : Set ((Fin K → Fin M → Fin A₂ → Bool) ×
        ChannelRealization K n₂ × (Fin n₂ → Fin K → ℂ)) :=
      {ω₂ | ∃ (k : Fin K) (p : Fin M) (hp : p ∉ assign k),
        c₂.dec k p hp (localIvas assign ω₂.1 k) (c₂.rxSignal ω₂ k) ω₂.2.1 ≠ ω₂.1 k p}
    have hE₁_meas : MeasurableSet E₁ := by
      have heq :
          E₁ =
            ⋃ (v : Fin K → Fin M → Fin A₁ → Bool) (k : Fin K) (p : Fin M) (hp : p ∉ assign k),
              ({v} : Set _) ×ˢ
                {p_ch : ChannelRealization K n₁ × (Fin n₁ → Fin K → ℂ) |
                  c₁.dec k p hp (localIvas assign v k) (c₁.rxSignal (v, p_ch) k) p_ch.1 ≠
                    v k p} := by
        ext ⟨v0, p0⟩
        simp only [E₁, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
        constructor
        · rintro ⟨k, p, hp, h⟩; exact ⟨v0, k, p, hp, rfl, h⟩
        · rintro ⟨v, k, p, hp, rfl, h⟩; exact ⟨k, p, hp, h⟩
      rw [heq]
      refine MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun k ↦
        MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun hp ↦ ?_
      refine (measurableSet_singleton v).prod ?_
      have hrx : Measurable (fun p_ch : ChannelRealization K n₁ × (Fin n₁ → Fin K → ℂ) ↦
          c₁.rxSignal (v, p_ch) k) := by
        have hsum :
            (fun p_ch : ChannelRealization K n₁ × (Fin n₁ → Fin K → ℂ) ↦
                c₁.rxSignal (v, p_ch) k) =
              fun p_ch t ↦
                (∑ k' : {k' : Fin K // k' ≠ k},
                  p_ch.1 t ⟨(k, k'.1), k'.2.symm⟩ *
                    c₁.enc k'.1 (localIvas assign v k'.1) p_ch.1 t) + p_ch.2 t k := by
          ext p_ch t
          simp [MapReduceShuffleCode.rxSignal_apply, channelOutput_apply,
            MapReduceShuffleCode.txSignal_apply]
        rw [hsum]
        refine Measurable.add (Measurable.of_eval fun t ↦ Finset.measurable_sum _ fun k' _ ↦
          Measurable.mul ?_ ?_) (by fun_prop)
        · fun_prop
        · exact ((measurable_pi_apply t).comp (c₁.measurable_enc k'.1 _)).comp measurable_fst
      have hdec_m : Measurable (fun p_ch : ChannelRealization K n₁ × (Fin n₁ → Fin K → ℂ) ↦
          c₁.dec k p hp (localIvas assign v k) (c₁.rxSignal (v, p_ch) k) p_ch.1) :=
        (c₁.measurable_dec k p hp _).comp (hrx.prodMk measurable_fst)
      exact hdec_m (measurableSet_singleton (v k p)).compl
    have hE₂_meas : MeasurableSet E₂ := by
      have heq :
          E₂ =
            ⋃ (v : Fin K → Fin M → Fin A₂ → Bool) (k : Fin K) (p : Fin M) (hp : p ∉ assign k),
              ({v} : Set _) ×ˢ
                {p_ch : ChannelRealization K n₂ × (Fin n₂ → Fin K → ℂ) |
                  c₂.dec k p hp (localIvas assign v k) (c₂.rxSignal (v, p_ch) k) p_ch.1 ≠
                    v k p} := by
        ext ⟨v0, p0⟩
        simp only [E₂, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
        constructor
        · rintro ⟨k, p, hp, h⟩; exact ⟨v0, k, p, hp, rfl, h⟩
        · rintro ⟨v, k, p, hp, rfl, h⟩; exact ⟨k, p, hp, h⟩
      rw [heq]
      refine MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun k ↦
        MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun hp ↦ ?_
      refine (measurableSet_singleton v).prod ?_
      have hrx : Measurable (fun p_ch : ChannelRealization K n₂ × (Fin n₂ → Fin K → ℂ) ↦
          c₂.rxSignal (v, p_ch) k) := by
        have hsum :
            (fun p_ch : ChannelRealization K n₂ × (Fin n₂ → Fin K → ℂ) ↦
                c₂.rxSignal (v, p_ch) k) =
              fun p_ch t ↦
                (∑ k' : {k' : Fin K // k' ≠ k},
                  p_ch.1 t ⟨(k, k'.1), k'.2.symm⟩ *
                    c₂.enc k'.1 (localIvas assign v k'.1) p_ch.1 t) + p_ch.2 t k := by
          ext p_ch t
          simp [MapReduceShuffleCode.rxSignal_apply, channelOutput_apply,
            MapReduceShuffleCode.txSignal_apply]
        rw [hsum]
        refine Measurable.add (Measurable.of_eval fun t ↦ Finset.measurable_sum _ fun k' _ ↦
          Measurable.mul ?_ ?_) (by fun_prop)
        · fun_prop
        · exact ((measurable_pi_apply t).comp (c₂.measurable_enc k'.1 _)).comp measurable_fst
      have hdec_m : Measurable (fun p_ch : ChannelRealization K n₂ × (Fin n₂ → Fin K → ℂ) ↦
          c₂.dec k p hp (localIvas assign v k) (c₂.rxSignal (v, p_ch) k) p_ch.1) :=
        (c₂.measurable_dec k p hp _).comp (hrx.prodMk measurable_fst)
      exact hdec_m (measurableSet_singleton (v k p)).compl
    have hrx₁ : ∀ ω (k : Fin K) (s₁ : Fin n₁),
        c.rxSignal ω k (ι₁ s₁) = c₁.rxSignal (map₁ ω) k s₁ := by
      intro ω k s₁
      simp only [MapReduceShuffleCode.rxSignal_apply, channelOutput_apply]
      congr 1
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      congr 1
      exact htx₁ ω k'.1 s₁
    have hrx₂ : ∀ ω (k : Fin K) (s₂ : Fin n₂),
        c.rxSignal ω k (ι₂ s₂) = c₂.rxSignal (map₂ ω) k s₂ := by
      intro ω k s₂
      simp only [MapReduceShuffleCode.rxSignal_apply, channelOutput_apply]
      congr 1
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      congr 1
      exact htx₂ ω k'.1 s₂
    have hsub :
        {ω : (Fin K → Fin M → Fin A → Bool) ×
            ChannelRealization K (n₁ + n₂) × (Fin (n₁ + n₂) → Fin K → ℂ) |
          ∃ (k : Fin K) (p : Fin M) (hp : p ∉ assign k),
            c.dec k p hp (localIvas assign ω.1 k) (c.rxSignal ω k) ω.2.1 ≠ ω.1 k p} ⊆
          (map₁ ⁻¹' E₁) ∪ (map₂ ⁻¹' E₂) := by
      rintro ω ⟨k, p, hp, hne⟩
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      apply hne
      ext x
      let eIdx : Fin A₁ ⊕ Fin A₂ ≃ Fin A := finSumFinEquiv.trans (finCongr hA)
      rcases hx : eIdx.symm x with i | j
      · have h1 : ¬ (∃ (k' : Fin K) (p' : Fin M) (hp' : p' ∉ assign k'),
            c₁.dec k' p' hp' (localIvas assign (map₁ ω).1 k') (c₁.rxSignal (map₁ ω) k')
              (map₁ ω).2.1 ≠ (map₁ ω).1 k' p') := hnot.1
        push Not at h1
        have heqi := congrArg (fun w : Fin A₁ → Bool ↦ w i) (h1 k p hp)
        have hx' : x = eIdx (Sum.inl i) := eIdx.symm_apply_eq.mp hx
        rw [hx']
        have hdec :
            c.dec k p hp (localIvas assign ω.1 k) (c.rxSignal ω k) ω.2.1 (eIdx (Sum.inl i)) =
              c₁.dec k p hp (localIvas assign (map₁ ω).1 k) (c₁.rxSignal (map₁ ω) k)
                (map₁ ω).2.1 i := by
          dsimp only [c, concatShuffleCode]
          change (match eIdx.symm (eIdx (Sum.inl i)) with
            | Sum.inl i' => _
            | Sum.inr j' => _) = _
          rw [eIdx.symm_apply_apply]
          have hloc :
              (fun q p' i' ↦ localIvas assign ω.1 k q p' (eIdx (Sum.inl i'))) =
                localIvas assign (map₁ ω).1 k := by
            ext q p' i'
            exact hp₁_eq ω.1 k q p' i'
          have hrx_eq :
              (fun s₁ ↦ c.rxSignal ω k (eTime (Sum.inl s₁))) = c₁.rxSignal (map₁ ω) k := by
            ext s₁
            exact hrx₁ ω k s₁
          change c₁.dec k p hp
              (fun q p' i' ↦ localIvas assign ω.1 k q p' (eIdx (Sum.inl i')))
              (fun s₁ ↦ c.rxSignal ω k (eTime (Sum.inl s₁)))
              (projH₁ ω.2.1) i =
            c₁.dec k p hp (localIvas assign (map₁ ω).1 k) (c₁.rxSignal (map₁ ω) k)
              (map₁ ω).2.1 i
          rw [hloc, hrx_eq]
          rfl
        rw [hdec, heqi]
        exact ivaSplitEquiv_apply_fst hA ω.1 k p i
      · have h2 : ¬ (∃ (k' : Fin K) (p' : Fin M) (hp' : p' ∉ assign k'),
            c₂.dec k' p' hp' (localIvas assign (map₂ ω).1 k') (c₂.rxSignal (map₂ ω) k')
              (map₂ ω).2.1 ≠ (map₂ ω).1 k' p') := hnot.2
        push Not at h2
        have heqj := congrArg (fun w : Fin A₂ → Bool ↦ w j) (h2 k p hp)
        have hx' : x = eIdx (Sum.inr j) := eIdx.symm_apply_eq.mp hx
        rw [hx']
        have hdec :
            c.dec k p hp (localIvas assign ω.1 k) (c.rxSignal ω k) ω.2.1 (eIdx (Sum.inr j)) =
              c₂.dec k p hp (localIvas assign (map₂ ω).1 k) (c₂.rxSignal (map₂ ω) k)
                (map₂ ω).2.1 j := by
          dsimp only [c, concatShuffleCode]
          change (match eIdx.symm (eIdx (Sum.inr j)) with
            | Sum.inl i' => _
            | Sum.inr j' => _) = _
          rw [eIdx.symm_apply_apply]
          have hloc :
              (fun q p' j' ↦ localIvas assign ω.1 k q p' (eIdx (Sum.inr j'))) =
                localIvas assign (map₂ ω).1 k := by
            ext q p' j'
            exact hp₂_eq ω.1 k q p' j'
          have hrx_eq :
              (fun s₂ ↦ c.rxSignal ω k (eTime (Sum.inr s₂))) = c₂.rxSignal (map₂ ω) k := by
            ext s₂
            exact hrx₂ ω k s₂
          change c₂.dec k p hp
              (fun q p' j' ↦ localIvas assign ω.1 k q p' (eIdx (Sum.inr j')))
              (fun s₂ ↦ c.rxSignal ω k (eTime (Sum.inr s₂)))
              (projH₂ ω.2.1) j =
            c₂.dec k p hp (localIvas assign (map₂ ω).1 k) (c₂.rxSignal (map₂ ω) k)
              (map₂ ω).2.1 j
          rw [hloc, hrx_eq]
          rfl
        rw [hdec, heqj]
        exact ivaSplitEquiv_apply_snd hA ω.1 k p j
    have hE₁_eq : (shuffleSampleMeasure K M A (n₁ + n₂) μ).real (map₁ ⁻¹' E₁) =
        (shuffleSampleMeasure K M A₁ n₁ μ).real E₁ := by
      rw [← hfull₁, Measure.real, Measure.real, Measure.map_apply hmap₁_meas hE₁_meas]
    have hE₂_eq : (shuffleSampleMeasure K M A (n₁ + n₂) μ).real (map₂ ⁻¹' E₂) =
        (shuffleSampleMeasure K M A₂ n₂ μ).real E₂ := by
      rw [← hfull₂, Measure.real, Measure.real, Measure.map_apply hmap₂_meas hE₂_meas]
    exact (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans (by rw [hE₁_eq, hE₂_eq]))

/-! ### 2. Monotonicity Between Combinatorial and Non-Cooperative NDT -/

private lemma liminf_ereal_mul_le {f : ℕ → EReal} (r : ℕ) (hr : 1 ≤ r) :
    Filter.liminf (fun A : ℕ ↦ f A) Filter.atTop ≤
      Filter.liminf (fun A_sub : ℕ ↦ f (r * A_sub)) Filter.atTop := by
  have hten : Filter.Tendsto (fun A_sub : ℕ ↦ r * A_sub) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun A_sub hA ↦ ?_⟩
    calc
      N ≤ A_sub := hA
      _ = 1 * A_sub := (one_mul _).symm
      _ ≤ r * A_sub := Nat.mul_le_mul_right A_sub hr
  exact hten.liminf_le_liminf_comp

private def zeroLenShuffleCode {K M A : ℕ} (assign : FileAssignment K M) :
    MapReduceShuffleCode K M A 0 assign where
  enc _ _ _ t := Fin.elim0 t
  measurable_enc _ _ := measurable_const
  dec _ _ _ _ _ _ _ := false
  measurable_dec _ _ _ _ := measurable_const

private lemma zeroLenShuffleCode_satisfiesPower {K M A : ℕ} (assign : FileAssignment K M)
    (μ : Measure ℝ) {P : ℝ} (hP : 0 ≤ P) :
    (zeroLenShuffleCode (K := K) (M := M) (A := A) assign).SatisfiesPower μ P := by
  rw [MapReduceShuffleCode.satisfiesPower_iff]
  refine ⟨hP, fun _ t ↦ Fin.elim0 t, fun _ ↦ ?_⟩
  simp

private def reindexShuffleCode {K M A₁ A₂ n₁ n₂ : ℕ} {assign : FileAssignment K M}
    (hA : A₁ = A₂) (hn : n₁ = n₂)
    (c : MapReduceShuffleCode K M A₁ n₁ assign) :
    MapReduceShuffleCode K M A₂ n₂ assign where
  enc k loc H t := c.enc k (fun q p i ↦ loc q p (Fin.cast hA i)) (fun s ↦ H (Fin.cast hn s))
    (Fin.cast hn.symm t)
  measurable_enc k loc := by
    refine Measurable.of_eval fun t ↦ ?_
    exact ((measurable_pi_apply (Fin.cast hn.symm t)).comp (c.measurable_enc k _)).comp
      (Measurable.of_eval fun s ↦ measurable_pi_apply (Fin.cast hn s))
  dec k p hp loc Y H i :=
    c.dec k p hp (fun q p' j ↦ loc q p' (Fin.cast hA j))
      (fun s ↦ Y (Fin.cast hn s)) (fun s ↦ H (Fin.cast hn s)) (Fin.cast hA.symm i)
  measurable_dec k p hp loc := by
    refine Measurable.of_eval fun i ↦ ?_
    have hmY : Measurable (fun q : (Fin n₂ → ℂ) × ChannelRealization K n₂ ↦
        ((fun s ↦ q.1 (Fin.cast hn s)), (fun s ↦ q.2 (Fin.cast hn s)))) :=
      (Measurable.of_eval fun s ↦
        (measurable_pi_apply (Fin.cast hn s)).comp measurable_fst).prodMk
        (Measurable.of_eval fun s ↦
          (measurable_pi_apply (Fin.cast hn s)).comp measurable_snd)
    have hcomp :
        (fun q : (Fin n₂ → ℂ) × ChannelRealization K n₂ ↦
          c.dec k p hp (fun q' p' j ↦ loc q' p' (Fin.cast hA j))
            (fun s ↦ q.1 (Fin.cast hn s)) (fun s ↦ q.2 (Fin.cast hn s))
            (Fin.cast hA.symm i)) =
          (fun w : Fin A₁ → Bool ↦ w (Fin.cast hA.symm i)) ∘
            Function.uncurry (c.dec k p hp _) ∘
            (fun q : (Fin n₂ → ℂ) × ChannelRealization K n₂ ↦
              ((fun s ↦ q.1 (Fin.cast hn s)), (fun s ↦ q.2 (Fin.cast hn s)))) := rfl
    change Measurable
      (fun q : (Fin n₂ → ℂ) × ChannelRealization K n₂ ↦
        c.dec k p hp (fun q' p' j ↦ loc q' p' (Fin.cast hA j))
          (fun s ↦ q.1 (Fin.cast hn s)) (fun s ↦ q.2 (Fin.cast hn s))
          (Fin.cast hA.symm i))
    rw [hcomp]
    exact Measurable.of_discrete.comp ((c.measurable_dec k p hp _).comp hmY)

private lemma reindexShuffleCode_satisfiesPower_and_errorProb {K M A₁ A₂ n₁ n₂ : ℕ}
    {assign : FileAssignment K M} (hA : A₁ = A₂) (hn : n₁ = n₂)
    (c : MapReduceShuffleCode K M A₁ n₁ assign) {μ : Measure ℝ} {P : ℝ} :
    ((reindexShuffleCode hA hn c).SatisfiesPower μ P ↔ c.SatisfiesPower μ P) ∧
      (reindexShuffleCode hA hn c).errorProb μ = c.errorProb μ := by
  subst hA hn
  constructor
  · rfl
  · rfl

/-- Monotonicity between combinatorial NDT $\Delta(\mathsf{r})$ and non-cooperative sub-IVA NDT
$\Delta_{\mathrm{nc}}(\mathsf{r})$ (`1 ≤ r`). -/
theorem combinatorialNDT_le_nonCoopCombinatorialNDT {K r : ℕ} (hr : 1 ≤ r) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hne : {Δ | IsAchievableNonCoopNDT K r μ Δ}.Nonempty) :
    combinatorialNDT K r μ ≤ nonCoopCombinatorialNDT K r μ := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hcomb0 : combinatorialNDT 0 r μ = 0 := by
      rw [combinatorialNDT_def]
      refine le_antisymm ?_
        (Real.sInf_nonneg fun Δ hΔ ↦ (isAchievableCombinatorialNDT_iff.mp hΔ).1)
      refine csInf_le ⟨0, fun Δ hΔ ↦ (isAchievableCombinatorialNDT_iff.mp hΔ).1⟩ ?_
      change IsAchievableCombinatorialNDT 0 r μ 0
      rw [isAchievableCombinatorialNDT_iff]
      refine ⟨le_rfl, 1, fun _ _ ↦ 0,
        fun _ A ↦ zeroLenShuffleCode (A := A) (combinatorialFileAssignment 0 r 1),
        le_rfl, fun P hP ↦ ⟨fun A _ ↦
          zeroLenShuffleCode_satisfiesPower _ μ (by linarith), ?_⟩, ?_⟩
      · have herr0 :
            ∀ A : ℕ,
              (zeroLenShuffleCode (K := 0) (M := Nat.choose 0 r * 1) (A := A)
                (combinatorialFileAssignment 0 r 1)).errorProb μ = 0 := by
          intro A
          rw [MapReduceShuffleCode.errorProb_def]
          have hemp :
              {ω : (Fin 0 → Fin (Nat.choose 0 r * 1) → Fin A → Bool) ×
                  ChannelRealization 0 0 × (Fin 0 → Fin 0 → ℂ) |
                ∃ (k : Fin 0) (p : Fin (Nat.choose 0 r * 1))
                  (hp : p ∉ combinatorialFileAssignment 0 r 1 k),
                  (zeroLenShuffleCode (K := 0) (M := Nat.choose 0 r * 1) (A := A)
                    (combinatorialFileAssignment 0 r 1)).dec k p hp
                      (localIvas (combinatorialFileAssignment 0 r 1) ω.1 k)
                      ((zeroLenShuffleCode (K := 0) (M := Nat.choose 0 r * 1) (A := A)
                        (combinatorialFileAssignment 0 r 1)).rxSignal ω k)
                      ω.2.1 ≠ ω.1 k p} = ∅ := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
            intro k
            exact Fin.elim0 k
          rw [hemp, measureReal_empty]
        simp_rw [herr0]
        exact tendsto_const_nhds
      · simp
    rw [hcomb0, nonCoopCombinatorialNDT_def]
    exact Real.sInf_nonneg fun Δ hΔ ↦ (isAchievableNonCoopNDT_iff.mp hΔ).1
  rw [combinatorialNDT_def, nonCoopCombinatorialNDT_def]
  refine csInf_le_csInf ⟨0, fun Δ hΔ ↦ (isAchievableCombinatorialNDT_iff.mp hΔ).1⟩ hne ?_
  intro Δ hΔ
  rcases isAchievableNonCoopNDT_iff.mp hΔ with
    ⟨hΔ0, B, n_nc, code_nc, hB, hncP, hnclim⟩
  let errTarget : ℕ → ℝ := fun A ↦ 1 / (2 * (A : ℝ) + 2)
  have hmSeq_spec : ∀ (P : ℝ) (hP : 1 < P) (A : ℕ),
      ∃ m : ℕ, 1 ≤ m ∧
        ((code_nc P m).toMapReduceShuffleCode).errorProb μ < errTarget A := by
    intro P hP A
    have hev := (hncP P hP).2.eventually
      (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < errTarget A))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨max 1 N, le_max_left 1 N, ?_⟩
    have hm := hN (max 1 N) (le_max_right 1 N)
    rw [Real.dist_eq, sub_zero] at hm
    exact (le_abs_self _).trans_lt hm
  let pickM : ℝ → ℕ → ℕ := fun P A ↦
    if h : 1 < P then (hmSeq_spec P h A).choose else 1
  have hpickM_eq : ∀ {P : ℝ} (hP : 1 < P) (A : ℕ),
      pickM P A = (hmSeq_spec P hP A).choose := fun hP A ↦ by
    simp only [pickM, hP, ↓reduceDIte]
  have hpickM : ∀ {P : ℝ} (hP : 1 < P) (A : ℕ),
      1 ≤ pickM P A ∧
        ((code_nc P (pickM P A)).toMapReduceShuffleCode).errorProb μ < errTarget A := by
    intro P hP A
    rw [hpickM_eq hP A]
    exact (hmSeq_spec P hP A).choose_spec
  have hpickM_ge : ∀ {P : ℝ} (hP : 1 < P) (A : ℕ), 1 ≤ pickM P A :=
    fun hP A ↦ (hpickM hP A).1
  have hpickM_err : ∀ {P : ℝ} (hP : 1 < P) (A : ℕ),
      ((code_nc P (pickM P A)).toMapReduceShuffleCode).errorProb μ < errTarget A :=
    fun hP A ↦ (hpickM hP A).2
  let padCode : ∀ (P : ℝ) (A : ℕ),
      {c : MapReduceShuffleCode K (Nat.choose K r * B) (A % r)
          (if 1 < P ∧ A % r ≠ 0 then 2 * K * n_nc P (pickM P A) else 0)
          (combinatorialFileAssignment K r B) //
        (1 < P → A % r ≠ 0 →
          c.SatisfiesPower μ P ∧ c.errorProb μ ≤ 2 * errTarget A) ∧
        (1 < P → A % r = 0 →
          c.SatisfiesPower μ P ∧ c.errorProb μ ≤ 1)} := fun P A ↦
    if h : 1 < P ∧ A % r ≠ 0 then
      let m := pickM P A
      have hm1 : 1 ≤ m := hpickM_ge h.1 A
      have hrem : A % r ≤ r * m := by
        have hlt : A % r < r := Nat.mod_lt A hr
        calc
          A % r ≤ r := hlt.le
          _ = r * 1 := (mul_one r).symm
          _ ≤ r * m := Nat.mul_le_mul_left r hm1
      have hPow := (hncP P h.1).1 m hm1
      have hErr := hpickM_err h.1 A
      have hex := exists_paddedSubCode (assign := combinatorialFileAssignment K r B) hK
        (code_nc P m).toMapReduceShuffleCode (by linarith) hPow hrem
        (by dsimp [errTarget]; positivity) hErr
      ⟨reindexShuffleCode rfl (by simp [h, m]) hex.choose,
        fun _ _ ↦ by
          have hre := reindexShuffleCode_satisfiesPower_and_errorProb (rfl : A % r = A % r)
            (show 2 * K * n_nc P m =
              if 1 < P ∧ A % r ≠ 0 then 2 * K * n_nc P (pickM P A) else 0 by simp [h, m])
            hex.choose (μ := μ) (P := P)
          exact ⟨hre.1.mpr hex.choose_spec.1, hre.2 ▸ hex.choose_spec.2⟩,
        fun _ h0 ↦ False.elim (h.2 h0)⟩
    else
      ⟨reindexShuffleCode rfl (by simp [h]) (zeroLenShuffleCode _),
        fun h1 h2 ↦ False.elim (h ⟨h1, h2⟩),
        fun h1 h0 ↦ by
          have hre := reindexShuffleCode_satisfiesPower_and_errorProb (rfl : A % r = A % r)
            (show 0 = if 1 < P ∧ A % r ≠ 0 then 2 * K * n_nc P (pickM P A) else 0 by simp [h])
            (zeroLenShuffleCode (K := K) (M := Nat.choose K r * B) (A := A % r)
              (combinatorialFileAssignment K r B)) (μ := μ) (P := P)
          refine ⟨hre.1.mpr (zeroLenShuffleCode_satisfiesPower _ μ (by linarith)), ?_⟩
          rw [hre.2, MapReduceShuffleCode.errorProb_def]
          let _ : IsProbabilityMeasure
              (shuffleSampleMeasure K (Nat.choose K r * B) (A % r) 0 μ) :=
            isProbabilityMeasure_shuffleSampleMeasure K (Nat.choose K r * B) (A % r) 0
          exact measureReal_le_one⟩
  let n : ℝ → ℕ → ℕ := fun P A ↦
    if 1 < P then
      (if r ≤ A then n_nc P (A / r) else 0) +
        (if A % r = 0 then 0 else 2 * K * n_nc P (pickM P A))
    else 0
  let code : ∀ (P : ℝ) (A : ℕ),
      MapReduceShuffleCode K (Nat.choose K r * B) A (n P A)
        (combinatorialFileAssignment K r B) := fun P A ↦
    if hP1 : 1 < P then
      if hA_ge : r ≤ A then
        if h0 : A % r = 0 then
          let hAeq : r * (A / r) + 0 = A := by
            have hdiv := Nat.div_add_mod A r
            omega
          let hneq : n_nc P (A / r) + 0 = n P A := by
            simp [n, hP1, hA_ge, h0]
          reindexShuffleCode hAeq hneq
            (concatShuffleCode rfl (code_nc P (A / r)).toMapReduceShuffleCode
              (zeroLenShuffleCode _))
        else
          let hAeq : r * (A / r) + A % r = A := Nat.div_add_mod A r
          let hneq : n_nc P (A / r) + (2 * K * n_nc P (pickM P A)) = n P A := by
            simp [n, hP1, hA_ge, h0]
          let c_rem : MapReduceShuffleCode K (Nat.choose K r * B) (A % r)
              (2 * K * n_nc P (pickM P A)) (combinatorialFileAssignment K r B) :=
            reindexShuffleCode rfl (by simp [hP1, h0]) (padCode P A).1
          reindexShuffleCode hAeq hneq
            (concatShuffleCode rfl (code_nc P (A / r)).toMapReduceShuffleCode c_rem)
      else
        let hmod : A % r = A := Nat.mod_eq_of_lt (not_le.mp hA_ge)
        if h0 : A % r = 0 then
          have hAz : A = 0 := hmod.symm.trans h0
          let hneq : 0 = n P A := by simp [n, hP1, hA_ge, h0]
          reindexShuffleCode hAz.symm hneq (zeroLenShuffleCode _)
        else
          let c_rem : MapReduceShuffleCode K (Nat.choose K r * B) A
              (2 * K * n_nc P (pickM P A)) (combinatorialFileAssignment K r B) :=
            reindexShuffleCode hmod (by simp [hP1, h0]) (padCode P A).1
          reindexShuffleCode rfl (by simp [n, hP1, hA_ge, h0]) c_rem
    else
      reindexShuffleCode rfl (by simp [n, hP1]) (zeroLenShuffleCode _)
  refine isAchievableCombinatorialNDT_iff.mpr ⟨hΔ0, B, n, code, hB, fun P hP ↦ ⟨?_, ?_⟩, ?_⟩
  · intro A hA
    have hge1 : 1 ≤ A / r → ((code_nc P (A / r)).toMapReduceShuffleCode).SatisfiesPower μ P :=
      (hncP P hP).1 (A / r)
    by_cases hA_ge : r ≤ A
    · have hdiv_pos : 1 ≤ A / r := Nat.div_pos hA_ge hr
      have hPow1 := hge1 hdiv_pos
      by_cases h0 : A % r = 0
      · have hcat := concatShuffleCode_satisfiesPower_and_errorProb (assign :=
            combinatorialFileAssignment K r B) (rfl : r * (A / r) + 0 = r * (A / r))
          (code_nc P (A / r)).toMapReduceShuffleCode (zeroLenShuffleCode _) hPow1
          (zeroLenShuffleCode_satisfiesPower _ μ (by linarith))
        have hre := (reindexShuffleCode_satisfiesPower_and_errorProb
          (show r * (A / r) + 0 = A by have := Nat.div_add_mod A r; omega)
          (show n_nc P (A / r) + 0 = n P A by simp [n, hP, hA_ge, h0])
          (concatShuffleCode rfl (code_nc P (A / r)).toMapReduceShuffleCode
            (zeroLenShuffleCode _)) (μ := μ) (P := P)).1
        simpa [code, hP, hA_ge, h0] using hre.mpr hcat.1
      · have hpad := (padCode P A).2.1 hP h0
        let hneq_pad :
            (if 1 < P ∧ A % r ≠ 0 then 2 * K * n_nc P (pickM P A) else 0) =
              2 * K * n_nc P (pickM P A) := by simp [hP, h0]
        have hre_pad := (reindexShuffleCode_satisfiesPower_and_errorProb rfl
          hneq_pad (padCode P A).1 (μ := μ) (P := P)).1
        have hcat := concatShuffleCode_satisfiesPower_and_errorProb (assign :=
            combinatorialFileAssignment K r B) (rfl : r * (A / r) + A % r = r * (A / r) + A % r)
          (code_nc P (A / r)).toMapReduceShuffleCode
          (reindexShuffleCode rfl hneq_pad (padCode P A).1) hPow1 (hre_pad.mpr hpad.1)
        have hre := (reindexShuffleCode_satisfiesPower_and_errorProb
          (Nat.div_add_mod A r)
          (show n_nc P (A / r) + 2 * K * n_nc P (pickM P A) = n P A by simp [n, hP, hA_ge, h0])
          (concatShuffleCode rfl (code_nc P (A / r)).toMapReduceShuffleCode
            (reindexShuffleCode rfl hneq_pad (padCode P A).1)) (μ := μ) (P := P)).1
        simpa [code, hP, hA_ge, h0] using hre.mpr hcat.1
    · have hmod : A % r = A := Nat.mod_eq_of_lt (not_le.mp hA_ge)
      have h0 : A % r ≠ 0 := by omega
      have hpad := (padCode P A).2.1 hP h0
      let hneq_pad :
          (if 1 < P ∧ A % r ≠ 0 then 2 * K * n_nc P (pickM P A) else 0) =
            2 * K * n_nc P (pickM P A) := by simp [hP, h0]
      have hre := (reindexShuffleCode_satisfiesPower_and_errorProb hmod
        hneq_pad (padCode P A).1 (μ := μ) (P := P)).1
      have hre2 := (reindexShuffleCode_satisfiesPower_and_errorProb (rfl : A = A)
        (show 2 * K * n_nc P (pickM P A) = n P A by simp [n, hP, hA_ge, h0])
        (reindexShuffleCode hmod hneq_pad (padCode P A).1) (μ := μ) (P := P)).1
      simpa [code, hP, hA_ge, h0] using hre2.mpr (hre.mpr hpad.1)
  · have herr_bound : ∀ A ≥ r,
        (code P A).errorProb μ ≤
          ((code_nc P (A / r)).toMapReduceShuffleCode).errorProb μ + 2 * errTarget A := by
      intro A hA_ge
      have hdiv_pos : 1 ≤ A / r := Nat.div_pos hA_ge hr
      have hPow1 := (hncP P hP).1 (A / r) hdiv_pos
      by_cases h0 : A % r = 0
      · have hcat := concatShuffleCode_satisfiesPower_and_errorProb (assign :=
            combinatorialFileAssignment K r B) (rfl : r * (A / r) + 0 = r * (A / r))
          (code_nc P (A / r)).toMapReduceShuffleCode (zeroLenShuffleCode _) hPow1
          (zeroLenShuffleCode_satisfiesPower _ μ (by linarith))
        have hre := (reindexShuffleCode_satisfiesPower_and_errorProb
          (show r * (A / r) + 0 = A by have := Nat.div_add_mod A r; omega)
          (show n_nc P (A / r) + 0 = n P A by simp [n, hP, hA_ge, h0])
          (concatShuffleCode rfl (code_nc P (A / r)).toMapReduceShuffleCode
            (zeroLenShuffleCode _)) (μ := μ) (P := P)).2
        have hz0 : (zeroLenShuffleCode (K := K) (M := Nat.choose K r * B) (A := 0)
            (combinatorialFileAssignment K r B)).errorProb μ = 0 := by
          rw [MapReduceShuffleCode.errorProb_def]
          have hemp :
              {ω : (Fin K → Fin (Nat.choose K r * B) → Fin 0 → Bool) ×
                  ChannelRealization K 0 × (Fin 0 → Fin K → ℂ) |
                ∃ (k : Fin K) (p : Fin (Nat.choose K r * B))
                  (hp : p ∉ combinatorialFileAssignment K r B k),
                  (zeroLenShuffleCode (K := K) (M := Nat.choose K r * B) (A := 0)
                    (combinatorialFileAssignment K r B)).dec k p hp
                      (localIvas (combinatorialFileAssignment K r B) ω.1 k)
                      ((zeroLenShuffleCode (K := K) (M := Nat.choose K r * B) (A := 0)
                        (combinatorialFileAssignment K r B)).rxSignal ω k)
                      ω.2.1 ≠ ω.1 k p} = ∅ := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
            intro k p hp
            exact not_not.mpr (funext fun x ↦ Fin.elim0 x)
          rw [hemp, measureReal_empty]
        have hcode_eq :
            (code P A).errorProb μ =
              (reindexShuffleCode (show r * (A / r) + 0 = A by have := Nat.div_add_mod A r; omega)
                (show n_nc P (A / r) + 0 = n P A by simp [n, hP, hA_ge, h0])
                (concatShuffleCode rfl (code_nc P (A / r)).toMapReduceShuffleCode
                  (zeroLenShuffleCode _))).errorProb μ := by
          simp [code, hP, hA_ge, h0]
        rw [hcode_eq, hre]
        calc
          (concatShuffleCode rfl (code_nc P (A / r)).toMapReduceShuffleCode
              (zeroLenShuffleCode _)).errorProb μ
              ≤ ((code_nc P (A / r)).toMapReduceShuffleCode).errorProb μ + 0 := by
                simpa [hz0] using hcat.2
          _ ≤ ((code_nc P (A / r)).toMapReduceShuffleCode).errorProb μ + 2 * errTarget A := by
                have he : 0 ≤ 2 * errTarget A := by dsimp [errTarget]; positivity
                linarith
      · have hpad := (padCode P A).2.1 hP h0
        let hneq_pad :
            (if 1 < P ∧ A % r ≠ 0 then 2 * K * n_nc P (pickM P A) else 0) =
              2 * K * n_nc P (pickM P A) := by simp [hP, h0]
        have hre_pad := reindexShuffleCode_satisfiesPower_and_errorProb rfl
          hneq_pad (padCode P A).1 (μ := μ) (P := P)
        have hcat := concatShuffleCode_satisfiesPower_and_errorProb (assign :=
            combinatorialFileAssignment K r B) (rfl : r * (A / r) + A % r = r * (A / r) + A % r)
          (code_nc P (A / r)).toMapReduceShuffleCode
          (reindexShuffleCode rfl hneq_pad (padCode P A).1) hPow1 (hre_pad.1.mpr hpad.1)
        have hre := (reindexShuffleCode_satisfiesPower_and_errorProb
          (Nat.div_add_mod A r)
          (show n_nc P (A / r) + 2 * K * n_nc P (pickM P A) = n P A by simp [n, hP, hA_ge, h0])
          (concatShuffleCode rfl (code_nc P (A / r)).toMapReduceShuffleCode
            (reindexShuffleCode rfl hneq_pad (padCode P A).1)) (μ := μ) (P := P)).2
        have hcode_eq :
            (code P A).errorProb μ =
              (reindexShuffleCode (Nat.div_add_mod A r)
                (show n_nc P (A / r) + 2 * K * n_nc P (pickM P A) = n P A by
                  simp [n, hP, hA_ge, h0])
                (concatShuffleCode rfl (code_nc P (A / r)).toMapReduceShuffleCode
                  (reindexShuffleCode rfl hneq_pad (padCode P A).1))).errorProb μ := by
          simp [code, hP, hA_ge, h0]
        rw [hcode_eq, hre]
        calc
          (concatShuffleCode rfl (code_nc P (A / r)).toMapReduceShuffleCode
              (reindexShuffleCode rfl hneq_pad (padCode P A).1)).errorProb μ
              ≤ ((code_nc P (A / r)).toMapReduceShuffleCode).errorProb μ +
                  (reindexShuffleCode rfl hneq_pad (padCode P A).1).errorProb μ := hcat.2
          _ ≤ ((code_nc P (A / r)).toMapReduceShuffleCode).errorProb μ + 2 * errTarget A := by
                rw [hre_pad.2]
                gcongr
                exact hpad.2
    have hten1 :
        Filter.Tendsto (fun A ↦ ((code_nc P (A / r)).toMapReduceShuffleCode).errorProb μ)
          Filter.atTop (nhds 0) := by
      have hdiv : Filter.Tendsto (fun A ↦ A / r) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨r * N, fun A hA ↦ ?_⟩
        exact Nat.le_div_iff_mul_le hr |>.mpr (by linarith)
      exact (hncP P hP).2.comp hdiv
    have hten2 : Filter.Tendsto (fun A ↦ 2 * errTarget A) Filter.atTop (nhds 0) := by
      have hten_den : Filter.Tendsto (fun A : ℕ ↦ 2 * (A : ℝ) + 2) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil b, fun A hA ↦ ?_⟩
        have hb : b ≤ (A : ℝ) := (Nat.le_ceil b).trans (Nat.cast_le.mpr hA)
        linarith [show (0 : ℝ) ≤ (A : ℝ) from Nat.cast_nonneg A]
      have hten_e : Filter.Tendsto errTarget Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hten_den
      simpa using tendsto_const_nhds.mul hten_e
    have hten_sum :
        Filter.Tendsto (fun A ↦ ((code_nc P (A / r)).toMapReduceShuffleCode).errorProb μ +
          2 * errTarget A) Filter.atTop (nhds 0) := by
      simpa using hten1.add hten2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hten_sum ?_ ?_
    · filter_upwards with A
      rw [MapReduceShuffleCode.errorProb_def]
      exact measureReal_nonneg
    · filter_upwards [Filter.eventually_ge_atTop r] with A hA
      exact herr_bound A hA
  · refine le_trans ?_ hnclim
    refine Filter.liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with P hP1
    have hsub :
        Filter.liminf (fun A : ℕ ↦
          ((((n P A : ℝ) / ((A : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ))) *
            Real.logb 2 P : ℝ) : EReal)) Filter.atTop ≤
          Filter.liminf (fun A_sub : ℕ ↦
            ((((n P (r * A_sub) : ℝ) /
              (((r * A_sub : ℕ) : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ))) *
              Real.logb 2 P : ℝ) : EReal)) Filter.atTop :=
      liminf_ereal_mul_le r hr
    refine hsub.trans ?_
    have hev : ∀ᶠ A_sub : ℕ in Filter.atTop,
        ((((n P (r * A_sub) : ℝ) /
          (((r * A_sub : ℕ) : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ))) *
          Real.logb 2 P : ℝ) : EReal) =
        ((((n_nc P A_sub : ℝ) /
          (((r * A_sub : ℕ) : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ))) *
          Real.logb 2 P : ℝ) : EReal) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with A_sub hA1
      have hdiv : r * A_sub / r = A_sub := Nat.mul_div_right A_sub hr
      have hmod : (r * A_sub) % r = 0 := Nat.mul_mod_right r A_sub
      have hge : r ≤ r * A_sub := Nat.le_mul_of_pos_right r hA1
      have hn_eq : n P (r * A_sub) = n_nc P A_sub := by
        simp [n, hP1, hge, hmod, hdiv]
      rw [hn_eq]
    exact (Filter.liminf_congr hev).le

end Papers.arxiv_2601_11844
