module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Li, Andi Han, Dai Shi, Jiaojiao
   Jiang, Junbin Gao, "On Computational Hardness of Mistake-Bounded Language Generation: A
   Random-Oracle Query Separation", arXiv:2608.05029, https://arxiv.org/abs/2608.05029. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Papers.arxiv_2608_05029.Construction

import Mathlib.Data.Finset.Card

/-!
# Property `(S3)`: Planted-Oracle Coupling and Fresh-Point Unpredictability (`arXiv:2608.05029`)

This module proves `(S3)` (`lem:construction` `(S3)` and `lem:s3-formal`):

- `plantOracle` and `oracleMeasure_map_plantOracle` (faithfulness of planting independent uniform
  samples `(y_i)_{i ∈ Q}` at hidden seed `b`).
- `s3_fresh_point_unpredictability_det` and `s3_fresh_point_unpredictability`: any (possibly
  randomized) algorithm making at most `T` adaptive oracle queries outputs `E(b, j)` for some
  `j ∉ Q` with probability at most `(T + 1) * 2^{-λ} ≤ (T + 2) * 2^{-λ}`.
- `negligible_s3_bound`: `Cslib.Crypto.Negligible` decay when `T = poly(λ)`.
-/

public section

namespace Papers.arxiv_2608_05029

open MeasureTheory ProbabilityTheory Cslib Cslib.Crypto
open scoped NNReal ENNReal Topology

/-! ### Planted oracle coupling (`lem:s3-formal`) -/

/-- Planted oracle overwriting coordinates `⟨len, b, i⟩` (`i ∈ Q`) with `y i` while matching
`g` everywhere else (`lem:s3-formal`). -/
@[expose] def plantOracle (len : ℕ+) (b : Cslib.BitString len) (Q : Finset ℕ+)
    (y : (i : Q) → Cslib.BitString len) (g : Oracle) : Oracle := fun q =>
  if h : q.len = len then
    if hq : cast (congrArg (fun l : ℕ+ => Cslib.BitString l.val) h) q.seed = b ∧ q.idx ∈ Q then
      cast (congrArg (fun l : ℕ+ => Cslib.BitString l.val) h.symm) (y ⟨q.idx, hq.2⟩)
    else g q
  else g q

@[simp]
theorem plantOracle_at_planted (len : ℕ+) (b : Cslib.BitString len) (Q : Finset ℕ+)
    (y : (i : Q) → Cslib.BitString len) (g : Oracle) (i : Q) :
    plantOracle len b Q y g ⟨len, b, i.1⟩ = y i := by
  simp [plantOracle, i.2]

theorem plantOracle_eq_generic_of_ne (len : ℕ+) (b : Cslib.BitString len) (Q : Finset ℕ+)
    (y : (i : Q) → Cslib.BitString len) (g : Oracle) {q : OracleQuery}
    (hq : ∀ h : q.len = len,
      cast (congrArg (fun l : ℕ+ => Cslib.BitString l.val) h) q.seed = b → q.idx ∉ Q) :
    plantOracle len b Q y g q = g q := by
  unfold plantOracle
  split_ifs with h1 h2
  · exact absurd h2.2 (hq h1 h2.1)
  · rfl
  · rfl

theorem plantOracle_eq_generic_of_seed_ne (len : ℕ+) (b : Cslib.BitString len) (Q : Finset ℕ+)
    (y : (i : Q) → Cslib.BitString len) (g : Oracle) {q : OracleQuery}
    (hs : ∀ h : q.len = len,
      cast (congrArg (fun l : ℕ+ => Cslib.BitString l.val) h) q.seed ≠ b) :
    plantOracle len b Q y g q = g q := by
  unfold plantOracle
  split_ifs with h1 h2
  · exact absurd h2.1 (hs h1)
  · rfl
  · rfl

theorem measurable_plantOracle (len : ℕ+) (b : Cslib.BitString len) (Q : Finset ℕ+) :
    Measurable (fun p : Oracle × ((i : Q) → Cslib.BitString len) =>
      plantOracle len b Q p.2 p.1) := by
  rw [measurable_pi_iff]
  intro q
  unfold plantOracle
  split_ifs with h1 h2
  · rcases q with ⟨l, sd, idx⟩
    dsimp only at h1 ⊢
    subst h1
    exact (measurable_pi_apply (⟨idx, h2.2⟩ : Q)).comp measurable_snd
  · exact (measurable_pi_apply q).comp measurable_fst
  · exact (measurable_pi_apply q).comp measurable_fst

/-- Uniform product measure on sample tuple `(i : Q) → Cslib.BitString len`. -/
@[expose] noncomputable def sampleTupleMeasure (len : ℕ+) (Q : Finset ℕ+) :
    Measure ((i : Q) → Cslib.BitString len) :=
  Measure.pi (fun _ : Q => uniformBitStringMeasure len)

instance instIsProbabilityMeasureSampleTuple (len : ℕ+) (Q : Finset ℕ+) :
    IsProbabilityMeasure (sampleTupleMeasure len Q) := by
  unfold sampleTupleMeasure
  infer_instance

/-- **Faithfulness (`lem:s3-formal`)**: for any fixed seed `b`, planting uniform independent samples
`y` into a generic random oracle `g` yields a full random oracle distributed as `oracleMeasure`. -/
theorem oracleMeasure_map_plantOracle (len : ℕ+) (b : Cslib.BitString len) (Q : Finset ℕ+) :
    (oracleMeasure.prod (sampleTupleMeasure len Q)).map
        (fun p => plantOracle len b Q p.2 p.1) =
      oracleMeasure := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (measurable_plantOracle len b Q)
    (MeasurableSet.pi s.countable_toSet fun q _ => ht q)]
  let Q₀ : Finset OracleQuery := Q.image (fun i => ⟨len, b, i⟩)
  let s₁ : Finset OracleQuery := s \ Q₀
  let s₂ : Finset OracleQuery := s ∩ Q₀
  have hpre : (fun p : Oracle × ((i : Q) → Cslib.BitString len) =>
        plantOracle len b Q p.2 p.1) ⁻¹' Set.pi (s : Set OracleQuery) t =
      (Set.pi (s₁ : Set OracleQuery) t) ×ˢ
        Set.pi (Set.univ : Set Q) (fun i =>
          if (⟨len, b, i.1⟩ : OracleQuery) ∈ s then t ⟨len, b, i.1⟩ else Set.univ) := by
    ext ⟨g, y⟩
    dsimp only [Q₀, s₁]
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_sdiff,
      Set.mem_univ, true_implies, Finset.mem_image]
    constructor
    · intro h
      refine ⟨fun q ⟨hqs, hqn⟩ => ?_, fun i => ?_⟩
      · have hq : plantOracle len b Q y g q = g q := by
          apply plantOracle_eq_generic_of_ne
          intro hlen hseed hiQ
          apply hqn
          refine ⟨q.idx, hiQ, ?_⟩
          rcases q with ⟨l, sd, ix⟩
          dsimp only at hlen hseed ⊢
          subst hlen
          cases hseed
          rfl
        simpa [hq] using h q hqs
      · by_cases his : (⟨len, b, i.1⟩ : OracleQuery) ∈ s
        · simp only [his, ↓reduceIte]
          have hp := h ⟨len, b, i.1⟩ his
          simpa using hp
        · simp only [his, ↓reduceIte]
          trivial
    · rintro ⟨hg, hy⟩ q hqs
      by_cases hq : ∃ i ∈ Q, (⟨len, b, i⟩ : OracleQuery) = q
      · rcases hq with ⟨i, hiQ, rfl⟩
        have hyi := hy ⟨i, hiQ⟩
        simp only [hqs, ↓reduceIte] at hyi
        rw [plantOracle_at_planted (len := len) (b := b) (Q := Q) y g ⟨i, hiQ⟩]
        exact hyi
      · have hp := hg q ⟨hqs, hq⟩
        have hpeq : plantOracle len b Q y g q = g q := by
          apply plantOracle_eq_generic_of_ne
          intro hlen hseed hiQ
          apply hq
          refine ⟨q.idx, hiQ, ?_⟩
          rcases q with ⟨l, sd, ix⟩
          dsimp only at hlen hseed ⊢
          subst hlen
          cases hseed
          rfl
        rwa [hpeq]
  rw [hpre, Measure.prod_prod, oracleMeasure_pi s₁ t (fun q _ => ht q)]
  rw [sampleTupleMeasure, Measure.pi_pi]
  have hprodQ : (∏ i : Q, (uniformBitStringMeasure len)
      (if (⟨len, b, i.1⟩ : OracleQuery) ∈ s then t ⟨len, b, i.1⟩ else Set.univ)) =
      ∏ q ∈ s₂, uniformBitStringMeasure q.len (t q) := by
    have hinj : Function.Injective (fun i : Q => (⟨len, b, i.1⟩ : OracleQuery)) :=
      fun i₁ i₂ h => Subtype.ext (OracleQuery.mk.inj h).2.2
    have hsplit : (∏ i : Q, (uniformBitStringMeasure len)
        (if (⟨len, b, i.1⟩ : OracleQuery) ∈ s then t ⟨len, b, i.1⟩ else Set.univ)) =
        ∏ i ∈ (Finset.univ : Finset Q).filter (fun i => (⟨len, b, i.1⟩ : OracleQuery) ∈ s),
          uniformBitStringMeasure len (t ⟨len, b, i.1⟩) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset Q)
        (fun i => (⟨len, b, i.1⟩ : OracleQuery) ∈ s)]
      have h1 : (∏ i ∈ Finset.univ.filter (fun i : Q => (⟨len, b, i.1⟩ : OracleQuery) ∈ s),
          (uniformBitStringMeasure len)
            (if (⟨len, b, i.1⟩ : OracleQuery) ∈ s then t ⟨len, b, i.1⟩ else Set.univ)) =
          ∏ i ∈ Finset.univ.filter (fun i : Q => (⟨len, b, i.1⟩ : OracleQuery) ∈ s),
            uniformBitStringMeasure len (t ⟨len, b, i.1⟩) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]
      have h2 : (∏ i ∈ Finset.univ.filter (fun i : Q => ¬ (⟨len, b, i.1⟩ : OracleQuery) ∈ s),
          (uniformBitStringMeasure len)
            (if (⟨len, b, i.1⟩ : OracleQuery) ∈ s then t ⟨len, b, i.1⟩ else Set.univ)) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte, measure_univ]
      rw [h1, h2, mul_one]
    rw [hsplit]
    have himg : ((Finset.univ : Finset Q).filter
        (fun i => (⟨len, b, i.1⟩ : OracleQuery) ∈ s)).image
        (fun i : Q => (⟨len, b, i.1⟩ : OracleQuery)) = s₂ := by
      ext q
      simp only [s₂, Q₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, Subtype.exists]
      constructor
      · rintro ⟨i, hiQ, his, rfl⟩
        exact ⟨his, ⟨i, hiQ, rfl⟩⟩
      · rintro ⟨hqs, i, hiQ, rfl⟩
        exact ⟨i, hiQ, hqs, rfl⟩
    rw [← himg, Finset.prod_image (fun i₁ _ i₂ _ h => hinj h)]
  rw [hprodQ]
  have hs₁Eq : s \ s₂ = s₁ := by
    ext q
    simp [s₁, s₂, Finset.mem_sdiff]
  have hcomb := Finset.prod_sdiff (Finset.inter_subset_left : s₂ ⊆ s)
    (f := fun q => uniformBitStringMeasure q.len (t q))
  rw [hs₁Eq] at hcomb
  exact hcomb

/-! ### Measurability of `OracleComp` evaluations and traces -/

theorem measurableSet_evalOracleComp_eq {α : Type} (p : Cslib.OracleComp TaggedOracleSpec α)
    (v : α) : MeasurableSet { H : Oracle | evalOracleComp H p = v } := by
  induction p with
  | pure a =>
    by_cases h : a = v <;> simp [h]
  | liftBind q cont ih =>
    have heq : { H : Oracle | evalOracleComp H (.liftBind q cont) = v } =
        ⋃ r : Cslib.BitString q.len,
          { H : Oracle | H q = r } ∩ { H : Oracle | evalOracleComp H (cont r) = v } := by
      ext H
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, evalOracleComp_liftBind,
        exists_eq_left']
    rw [heq]
    refine MeasurableSet.iUnion fun r => ?_
    exact ((measurableSet_singleton r).preimage (measurable_pi_apply q)).inter (ih r)

theorem measurableSet_mem_seedsOfTrace (len : ℕ+) (b : Cslib.BitString len)
    {α : Type} (p : Cslib.OracleComp TaggedOracleSpec α) :
    MeasurableSet { H : Oracle | b ∈ seedsOfTrace len (queryTrace H p) } := by
  induction p with
  | pure a =>
    simp
  | liftBind q cont ih =>
    by_cases hq : q.len = len
    · by_cases hqb : cast (congrArg (fun n : ℕ+ => Cslib.BitString n.val) hq) q.seed = b
      · have heq : { H : Oracle | b ∈ seedsOfTrace len (queryTrace H (.liftBind q cont)) } =
            Set.univ := by
          ext H
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, queryTrace_liftBind]
          rw [mem_seedsOfTrace_iff]
          refine ⟨q.idx, ?_⟩
          rcases q with ⟨l, s, i⟩
          dsimp only at hq hqb
          subst hq
          cases hqb
          simp
        rw [heq]
        exact MeasurableSet.univ
      · have hnot : ∀ i : ℕ+, (⟨len, b, i⟩ : OracleQuery) ≠ q := by
          rintro i rfl
          exact hqb rfl
        have heq : { H : Oracle | b ∈ seedsOfTrace len (queryTrace H (.liftBind q cont)) } =
            ⋃ r : Cslib.BitString q.len,
              { H : Oracle | H q = r } ∩
                { H : Oracle | b ∈ seedsOfTrace len (queryTrace H (cont r)) } := by
          ext H
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, queryTrace_liftBind,
            mem_seedsOfTrace_iff, List.mem_cons]
          constructor
          · rintro ⟨i, hi | hi⟩
            · exact absurd hi (hnot i)
            · exact ⟨H q, rfl, i, hi⟩
          · rintro ⟨r, hr, i, hi⟩
            rw [hr]
            exact ⟨i, Or.inr hi⟩
        rw [heq]
        refine MeasurableSet.iUnion fun r => ?_
        exact ((measurableSet_singleton r).preimage (measurable_pi_apply q)).inter (ih r)
    · have hnot : ∀ i : ℕ+, (⟨len, b, i⟩ : OracleQuery) ≠ q := fun i h =>
        hq (OracleQuery.mk.inj h).1.symm
      have heq : { H : Oracle | b ∈ seedsOfTrace len (queryTrace H (.liftBind q cont)) } =
          ⋃ r : Cslib.BitString q.len,
            { H : Oracle | H q = r } ∩
              { H : Oracle | b ∈ seedsOfTrace len (queryTrace H (cont r)) } := by
        ext H
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, queryTrace_liftBind,
          mem_seedsOfTrace_iff, List.mem_cons]
        constructor
        · rintro ⟨i, hi | hi⟩
          · exact absurd hi (hnot i)
          · exact ⟨H q, rfl, i, hi⟩
        · rintro ⟨r, hr, i, hi⟩
          rw [hr]
          exact ⟨i, Or.inr hi⟩
      rw [heq]
      refine MeasurableSet.iUnion fun r => ?_
      exact ((measurableSet_singleton r).preimage (measurable_pi_apply q)).inter (ih r)

private theorem oracleMeasure_map_update (q : OracleQuery) :
    (oracleMeasure.prod (uniformBitStringMeasure q.len)).map
        (fun p : Oracle × Cslib.BitString q.len => Function.update p.1 q p.2) =
      oracleMeasure := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hm : Measurable (fun p : Oracle × Cslib.BitString q.len => Function.update p.1 q p.2) := by
    rw [measurable_pi_iff]
    intro q'
    by_cases h : q' = q
    · subst h
      simpa using measurable_snd
    · have hm' : Measurable (fun p : Oracle × Cslib.BitString q.len => p.1 q') :=
        (measurable_pi_apply q').comp measurable_fst
      simpa [Function.update, h] using hm'
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun q' _ => ht q')]
  by_cases hq : q ∈ s
  · have hpre : (fun p : Oracle × Cslib.BitString q.len => Function.update p.1 q p.2) ⁻¹'
          Set.pi (s : Set OracleQuery) t =
        Set.pi ((s.erase q : Finset OracleQuery) : Set OracleQuery) t ×ˢ t q := by
      ext ⟨g, z⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
      constructor
      · intro h
        refine ⟨fun q' ⟨hne, hq's⟩ => ?_, by simpa using h q hq⟩
        have hupd := h q' hq's
        simpa [Function.update, hne] using hupd
      · rintro ⟨hg, hz⟩ q' hq's
        by_cases hne : q' = q
        · subst hne; simpa using hz
        · simpa [Function.update, hne] using hg q' ⟨hne, hq's⟩
    rw [hpre, Measure.prod_prod, oracleMeasure_pi (s.erase q) t (fun q' _ => ht q')]
    rw [← Finset.mul_prod_erase s (fun q' => (uniformBitStringMeasure q'.len) (t q')) hq,
      mul_comm]
  · have hpre : (fun p : Oracle × Cslib.BitString q.len => Function.update p.1 q p.2) ⁻¹'
          Set.pi (s : Set OracleQuery) t =
        Set.pi (s : Set OracleQuery) t ×ˢ Set.univ := by
      ext ⟨g, z⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
        and_true]
      refine ⟨fun h q' hq' => ?_, fun h q' hq' => ?_⟩
      · have hne : q' ≠ q := fun hEq => hq (hEq ▸ hq')
        simpa [Function.update, hne] using h q' hq'
      · have hne : q' ≠ q := fun hEq => hq (hEq ▸ hq')
        simpa [Function.update, hne] using h q' hq'
    rw [hpre, Measure.prod_prod, measure_univ, mul_one, oracleMeasure_pi s t (fun q' _ => ht q')]

/-! ### `(S3)` Unpredictability bounds (`lem:s3-formal`, `lem:construction` `(S3)`) -/

/-- Deterministic fresh-point unpredictability (`lem:s3-formal`): any algorithm `A` making at
most `T` adaptive queries to `H` given planted samples `(i, H(b, i))_{i ∈ Q}` outputs `E(b, j)`
for some `j ∉ Q` with probability at most `(T + 1) * 2^{-λ}`. -/
theorem s3_fresh_point_unpredictability_det (len : ℕ+) (Q : Finset ℕ+) (T : ℕ)
    (A : ((i : Q) → Cslib.BitString len) → Cslib.OracleComp TaggedOracleSpec (List Bool))
    (hT : ∀ s, Cslib.OracleComp.IsQueryBounded (A s) T) :
    ((uniformBitStringMeasure len).prod oracleMeasure)
      { p : Cslib.BitString len × Oracle |
        ∃ j : ℕ+, j ∉ Q ∧
          evalOracleComp p.2 (A (fun i => p.2 ⟨len, p.1, i.1⟩)) =
            pointOf p.2 len p.1 j } ≤
      ((T : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ (len : ℕ) := by
  classical
  let μb : Measure (Cslib.BitString len) := uniformBitStringMeasure len
  let μy : Measure ((i : Q) → Cslib.BitString len) := sampleTupleMeasure len Q
  let E : Set (Cslib.BitString len × Oracle) :=
    { p | ∃ j : ℕ+, j ∉ Q ∧
      evalOracleComp p.2 (A (fun i => p.2 ⟨len, p.1, i.1⟩)) = pointOf p.2 len p.1 j }
  have hE_meas : MeasurableSet E := by
    have hE_eq : E = ⋃ b : Cslib.BitString len, ⋃ y : (i : Q) → Cslib.BitString len,
        ⋃ j : ℕ+, ⋃ (_ : j ∉ Q),
          {p : Cslib.BitString len × Oracle | p.1 = b} ∩
          ({p : Cslib.BitString len × Oracle | (fun i : Q => p.2 ⟨len, b, i.1⟩) = y}) ∩
          ({p : Cslib.BitString len × Oracle |
            ∃ w : Cslib.BitString len,
              evalOracleComp p.2 (A y) = encodeTaggedPoint ⟨len, j, w⟩ ∧
              p.2 ⟨len, b, j⟩ = w}) := by
      ext ⟨b, H⟩
      simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨j, hjQ, hj⟩
        refine ⟨b, fun i => H ⟨len, b, i.1⟩, j, hjQ, ⟨rfl, rfl⟩,
          H ⟨len, b, j⟩, hj, rfl⟩
      · rintro ⟨b', y, j, hjQ, ⟨rfl, rfl⟩, w, hw1, rfl⟩
        exact ⟨j, hjQ, hw1⟩
    rw [hE_eq]
    refine MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun y =>
      MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_
    refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_
    · exact (measurableSet_singleton b).preimage measurable_fst
    · exact (measurableSet_singleton y).preimage
        ((measurable_pi_iff.mpr fun i => measurable_pi_apply _).comp measurable_snd)
    · have heq : { p : Cslib.BitString len × Oracle | ∃ w : Cslib.BitString len,
          evalOracleComp p.2 (A y) = encodeTaggedPoint ⟨len, j, w⟩ ∧ p.2 ⟨len, b, j⟩ = w } =
          ⋃ w : Cslib.BitString len,
            ((fun p : Cslib.BitString len × Oracle => p.2) ⁻¹'
              ({H | evalOracleComp H (A y) = encodeTaggedPoint ⟨len, j, w⟩} ∩
                {H | H ⟨len, b, j⟩ = w})) := by
        ext p
        simp
      rw [heq]
      refine MeasurableSet.iUnion fun w => ?_
      exact ((measurableSet_evalOracleComp_eq (A y) _).inter
        ((measurableSet_singleton w).preimage (measurable_pi_apply _))).preimage measurable_snd
  -- Step 1: rewrite in planted coupling space via `oracleMeasure_map_plantOracle`.
  have hLHS_planted : (μb.prod oracleMeasure) E =
      ∫⁻ b, (oracleMeasure.prod μy)
        { p : Oracle × ((i : Q) → Cslib.BitString len) |
          ∃ j : ℕ+, j ∉ Q ∧
            evalOracleComp (plantOracle len b Q p.2 p.1) (A p.2) =
              pointOf (plantOracle len b Q p.2 p.1) len b j } ∂μb := by
    rw [Measure.prod_apply hE_meas]
    refine lintegral_congr fun b => ?_
    let HSet : Set Oracle := { H : Oracle | ∃ j : ℕ+, j ∉ Q ∧
      evalOracleComp H (A (fun i => H ⟨len, b, i.1⟩)) = pointOf H len b j }
    have hmeasH : MeasurableSet HSet := by
      have hpre' : HSet = Prod.mk b ⁻¹' E := rfl
      rw [hpre']
      exact hE_meas.preimage measurable_prodMk_left
    have hprePlant :
        (fun p : Oracle × ((i : Q) → Cslib.BitString len) => plantOracle len b Q p.2 p.1) ⁻¹'
          HSet =
        { p : Oracle × ((i : Q) → Cslib.BitString len) |
          ∃ j : ℕ+, j ∉ Q ∧
            evalOracleComp (plantOracle len b Q p.2 p.1) (A p.2) =
              pointOf (plantOracle len b Q p.2 p.1) len b j } := by
      ext ⟨g, y⟩
      simp [HSet]
    change oracleMeasure HSet = _
    conv_lhs =>
      rw [← oracleMeasure_map_plantOracle len b Q,
        Measure.map_apply (measurable_plantOracle len b Q) hmeasH, hprePlant]
  rw [hLHS_planted]
  -- Partition each planted slice into QT (true seed tested in shadow run) and ¬QT.
  let QT : Set (Cslib.BitString len × Oracle × ((i : Q) → Cslib.BitString len)) :=
    { t | t.1 ∈ seedsOfTrace len (queryTrace t.2.1 (A t.2.2)) }
  let NQT : Set (Cslib.BitString len × Oracle × ((i : Q) → Cslib.BitString len)) :=
    { t | t.1 ∉ seedsOfTrace len (queryTrace t.2.1 (A t.2.2)) ∧
      ∃ j : ℕ+, j ∉ Q ∧
        evalOracleComp t.2.1 (A t.2.2) = pointOf t.2.1 len t.1 j }
  have hQT_meas : MeasurableSet QT := by
    have heq : QT = ⋃ b : Cslib.BitString len, ⋃ y : (i : Q) → Cslib.BitString len,
        ({ t : Cslib.BitString len × Oracle × ((i : Q) → Cslib.BitString len) | t.1 = b } ∩
         { t | t.2.2 = y } ∩
         ((fun t : Cslib.BitString len × Oracle × ((i : Q) → Cslib.BitString len) => t.2.1) ⁻¹'
           { g | b ∈ seedsOfTrace len (queryTrace g (A y)) })) := by
      ext ⟨b, g, y⟩
      simp [QT]
    rw [heq]
    refine MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun y => ?_
    exact (((measurableSet_singleton b).preimage measurable_fst).inter
      ((measurableSet_singleton y).preimage (measurable_snd.comp measurable_snd))).inter
      ((measurableSet_mem_seedsOfTrace len b (A y)).preimage (measurable_fst.comp measurable_snd))
  have hNQT_meas : MeasurableSet NQT := by
    have heq : NQT = ⋃ b : Cslib.BitString len, ⋃ y : (i : Q) → Cslib.BitString len,
        ⋃ j : ℕ+, ⋃ (_ : j ∉ Q),
          ({ t : Cslib.BitString len × Oracle × ((i : Q) → Cslib.BitString len) | t.1 = b } ∩
           { t | t.2.2 = y } ∩
           ((fun t : Cslib.BitString len × Oracle × ((i : Q) → Cslib.BitString len) => t.2.1) ⁻¹'
             ({ g | b ∉ seedsOfTrace len (queryTrace g (A y)) } ∩
              ⋃ w : Cslib.BitString len,
                { g | evalOracleComp g (A y) = encodeTaggedPoint ⟨len, j, w⟩ } ∩
                { g | g ⟨len, b, j⟩ = w }))) := by
      ext ⟨b, g, y⟩
      simp only [NQT, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hbnot, j, hjQ, hj⟩
        exact ⟨b, y, j, hjQ, ⟨rfl, rfl⟩, hbnot, g ⟨len, b, j⟩, hj, rfl⟩
      · rintro ⟨b', y', j, hjQ, ⟨rfl, rfl⟩, hbnot, w, hw, hg⟩
        exact ⟨hbnot, j, hjQ, by simpa [pointOf_eq_encodeTaggedPoint, hg] using hw⟩
    rw [heq]
    refine MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun y =>
      MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_
    refine (((measurableSet_singleton b).preimage measurable_fst).inter
      ((measurableSet_singleton y).preimage (measurable_snd.comp measurable_snd))).inter ?_
    refine MeasurableSet.preimage ?_ (measurable_fst.comp measurable_snd)
    refine (measurableSet_mem_seedsOfTrace len b (A y)).compl.inter
      (MeasurableSet.iUnion fun w => ?_)
    exact (measurableSet_evalOracleComp_eq (A y) _).inter
      ((measurableSet_singleton w).preimage (measurable_pi_apply _))
  -- Slice containment: if H := plantOracle succeeds, either b ∈ seeds_shadow or ¬QT & fresh match.
  have hsub : ∀ b : Cslib.BitString len,
      { p : Oracle × ((i : Q) → Cslib.BitString len) |
        ∃ j : ℕ+, j ∉ Q ∧
          evalOracleComp (plantOracle len b Q p.2 p.1) (A p.2) =
            pointOf (plantOracle len b Q p.2 p.1) len b j } ⊆
      (Prod.mk b ⁻¹' QT) ∪ (Prod.mk b ⁻¹' NQT) := by
    intro b ⟨g, y⟩ ⟨j, hjQ, hj⟩
    by_cases hhit : b ∈ seedsOfTrace len (queryTrace g (A y))
    · exact Or.inl hhit
    · right
      refine ⟨hhit, j, hjQ, ?_⟩
      have hagree : ∀ q ∈ queryTrace g (A y), g q = plantOracle len b Q y g q := by
        intro q hq
        symm
        apply plantOracle_eq_generic_of_seed_ne
        intro hlen hseed
        apply hhit
        rw [mem_seedsOfTrace_iff]
        refine ⟨q.idx, ?_⟩
        rcases q with ⟨l, sd, idx⟩
        dsimp only at hlen hseed
        subst hlen
        cases hseed
        exact hq
      have hcongr := evalOracleComp_congr_of_trace (A y) hagree
      have hpj : plantOracle len b Q y g ⟨len, b, j⟩ = g ⟨len, b, j⟩ := by
        apply plantOracle_eq_generic_of_ne
        intro _ _
        exact hjQ
      rw [hcongr.1, hj]
      rw [pointOf_eq_encodeTaggedPoint, pointOf_eq_encodeTaggedPoint, hpj]
  have hboundSplit :
      (∫⁻ b, (oracleMeasure.prod μy)
        { p : Oracle × ((i : Q) → Cslib.BitString len) |
          ∃ j : ℕ+, j ∉ Q ∧
            evalOracleComp (plantOracle len b Q p.2 p.1) (A p.2) =
              pointOf (plantOracle len b Q p.2 p.1) len b j } ∂μb) ≤
      (μb.prod (oracleMeasure.prod μy)) QT + (μb.prod (oracleMeasure.prod μy)) NQT := by
    have hstep1 : ∀ b : Cslib.BitString len,
        (oracleMeasure.prod μy)
          { p : Oracle × ((i : Q) → Cslib.BitString len) |
            ∃ j : ℕ+, j ∉ Q ∧
              evalOracleComp (plantOracle len b Q p.2 p.1) (A p.2) =
                pointOf (plantOracle len b Q p.2 p.1) len b j } ≤
          (oracleMeasure.prod μy) (Prod.mk b ⁻¹' QT) +
            (oracleMeasure.prod μy) (Prod.mk b ⁻¹' NQT) := fun b =>
      (measure_mono (hsub b)).trans (measure_union_le _ _)
    calc (∫⁻ b, (oracleMeasure.prod μy) _ ∂μb)
        ≤ ∫⁻ b, ((oracleMeasure.prod μy) (Prod.mk b ⁻¹' QT) +
            (oracleMeasure.prod μy) (Prod.mk b ⁻¹' NQT)) ∂μb := lintegral_mono hstep1
      _ = (∫⁻ b, (oracleMeasure.prod μy) (Prod.mk b ⁻¹' QT) ∂μb) +
            (∫⁻ b, (oracleMeasure.prod μy) (Prod.mk b ⁻¹' NQT) ∂μb) := by
          refine lintegral_add_left (measurable_measure_prodMk_left hQT_meas) _
      _ = (μb.prod (oracleMeasure.prod μy)) QT + (μb.prod (oracleMeasure.prod μy)) NQT := by
          rw [← Measure.prod_apply hQT_meas, ← Measure.prod_apply hNQT_meas]
  -- Bound part (i): QT has measure ≤ T * 2^{-λ}.
  have hQT_bound :
      (μb.prod (oracleMeasure.prod μy)) QT ≤ (T : ENNReal) * (2 : ENNReal)⁻¹ ^ (len : ℕ) := by
    rw [Measure.prod_apply_symm hQT_meas]
    have hinner : ∀ p : Oracle × ((i : Q) → Cslib.BitString len),
        μb { b : Cslib.BitString len | b ∈ seedsOfTrace len (queryTrace p.1 (A p.2)) } ≤
          (T : ENNReal) * (2 : ENNReal)⁻¹ ^ (len : ℕ) := by
      intro ⟨g, y⟩
      let S : Finset (Cslib.BitString len) := seedsOfTrace len (queryTrace g (A y))
      have hset : { b : Cslib.BitString len | b ∈ S } = ⋃ b ∈ S, {b} := by
        ext b
        simp
      rw [hset, measure_biUnion_finset (fun b₁ _ b₂ _ hne => Set.disjoint_singleton.mpr hne)
        (fun b _ => measurableSet_singleton b)]
      have hsum : (∑ b ∈ S, μb {b}) = (S.card : ENNReal) * (2 : ENNReal)⁻¹ ^ (len : ℕ) := by
        simp_rw [μb, uniformBitStringMeasure_singleton]
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      have hScard : S.card ≤ T :=
        (card_seedsOfTrace_le len (queryTrace g (A y))).trans (length_queryTrace_le g (hT y))
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hScard) (zero_le)
    calc (∫⁻ p, μb (Prod.mk p ⁻¹' (Prod.swap ⁻¹' QT)) ∂(oracleMeasure.prod μy))
        = ∫⁻ p : Oracle × ((i : Q) → Cslib.BitString len),
            μb { b | (b, p) ∈ QT } ∂(oracleMeasure.prod μy) := rfl
      _ ≤ ∫⁻ _ : Oracle × ((i : Q) → Cslib.BitString len),
            (T : ENNReal) * (2 : ENNReal)⁻¹ ^ (len : ℕ) ∂(oracleMeasure.prod μy) :=
          lintegral_mono hinner
      _ = (T : ENNReal) * (2 : ENNReal)⁻¹ ^ (len : ℕ) := by simp
  -- Bound part (ii): NQT has measure ≤ 2^{-λ} via partitioning by j ∉ Q.
  have hNQT_bound : (μb.prod (oracleMeasure.prod μy)) NQT ≤ (2 : ENNReal)⁻¹ ^ (len : ℕ) := by
    rw [Measure.prod_apply hNQT_meas]
    suffices hslice : ∀ b : Cslib.BitString len,
        (oracleMeasure.prod μy) (Prod.mk b ⁻¹' NQT) ≤ (2 : ENNReal)⁻¹ ^ (len : ℕ) by
      calc (∫⁻ b, (oracleMeasure.prod μy) (Prod.mk b ⁻¹' NQT) ∂μb)
          ≤ ∫⁻ _b, (2 : ENNReal)⁻¹ ^ (len : ℕ) ∂μb := lintegral_mono hslice
        _ = (2 : ENNReal)⁻¹ ^ (len : ℕ) := by simp
    intro b
    let E' : ℕ+ → Set (Oracle × ((i : Q) → Cslib.BitString len)) := fun j =>
      if j ∈ Q then ∅ else
        { p : Oracle × ((i : Q) → Cslib.BitString len) |
          b ∉ seedsOfTrace len (queryTrace p.1 (A p.2)) ∧
          evalOracleComp p.1 (A p.2) = pointOf p.1 len b j }
    let F' : ℕ+ → Set (Oracle × ((i : Q) → Cslib.BitString len)) := fun j =>
      if j ∈ Q then ∅ else
        { p : Oracle × ((i : Q) → Cslib.BitString len) |
          b ∉ seedsOfTrace len (queryTrace p.1 (A p.2)) ∧
          ∃ w : Cslib.BitString len,
            evalOracleComp p.1 (A p.2) = encodeTaggedPoint ⟨len, j, w⟩ }
    have hUnion : Prod.mk b ⁻¹' NQT = ⋃ j : ℕ+, E' j := by
      ext ⟨g, y⟩
      simp only [Set.mem_preimage, NQT, Set.mem_ofPred_eq, Set.mem_iUnion, E']
      constructor
      · rintro ⟨hbnot, j, hjQ, hj⟩
        exact ⟨j, by simp [hjQ, hbnot, hj]⟩
      · rintro ⟨j, hj⟩
        by_cases hjQ : j ∈ Q
        · simp [hjQ] at hj
        · simp only [hjQ, ↓reduceIte, Set.mem_ofPred_eq] at hj
          exact ⟨hj.1, j, hjQ, hj.2⟩
    have hE'disj : Pairwise fun j₁ j₂ : ℕ+ => Disjoint (E' j₁) (E' j₂) := by
      intro j₁ j₂ hne
      rw [Set.disjoint_left]
      rintro ⟨g, y⟩ hj₁ hj₂
      simp only [E'] at hj₁ hj₂
      by_cases h1 : j₁ ∈ Q
      · simp [h1] at hj₁
      · by_cases h2 : j₂ ∈ Q
        · simp [h2] at hj₂
        · simp only [h1, h2, ↓reduceIte, Set.mem_ofPred_eq] at hj₁ hj₂
          exact hne (pointOf_injective g len b (hj₁.2.symm.trans hj₂.2))
    have hF'disj : Pairwise fun j₁ j₂ : ℕ+ => Disjoint (F' j₁) (F' j₂) := by
      intro j₁ j₂ hne
      rw [Set.disjoint_left]
      rintro ⟨g, y⟩ hj₁ hj₂
      simp only [F'] at hj₁ hj₂
      by_cases h1 : j₁ ∈ Q
      · simp [h1] at hj₁
      · by_cases h2 : j₂ ∈ Q
        · simp [h2] at hj₂
        · simp only [h1, h2, ↓reduceIte, Set.mem_ofPred_eq] at hj₁ hj₂
          rcases hj₁.2 with ⟨w₁, hw₁⟩
          rcases hj₂.2 with ⟨w₂, hw₂⟩
          have hp := encodeTaggedPoint_injective (hw₁.symm.trans hw₂)
          exact hne (TaggedPoint.mk.inj hp).2.1
    have hE'meas : ∀ j : ℕ+, MeasurableSet (E' j) := by
      intro j
      simp only [E']
      split_ifs
      · exact MeasurableSet.empty
      · have heq : { p : Oracle × ((i : Q) → Cslib.BitString len) |
            b ∉ seedsOfTrace len (queryTrace p.1 (A p.2)) ∧
            evalOracleComp p.1 (A p.2) = pointOf p.1 len b j } =
            ⋃ y : (i : Q) → Cslib.BitString len,
              ({ p : Oracle × ((i : Q) → Cslib.BitString len) | p.2 = y } ∩
               (Prod.fst ⁻¹' ({ g | b ∉ seedsOfTrace len (queryTrace g (A y)) } ∩
                 ⋃ w : Cslib.BitString len,
                   { g | evalOracleComp g (A y) = encodeTaggedPoint ⟨len, j, w⟩ } ∩
                   { g | g ⟨len, b, j⟩ = w }))) := by
          ext ⟨g, y⟩
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
          constructor
          · rintro ⟨hbnot, hj⟩
            exact ⟨y, rfl, hbnot, g ⟨len, b, j⟩, hj, rfl⟩
          · rintro ⟨y', rfl, hbnot, w, hw, hg⟩
            exact ⟨hbnot, by simpa [pointOf_eq_encodeTaggedPoint, hg] using hw⟩
        rw [heq]
        refine MeasurableSet.iUnion fun y => ?_
        refine ((measurableSet_singleton y).preimage measurable_snd).inter
          (MeasurableSet.preimage ?_ measurable_fst)
        exact (measurableSet_mem_seedsOfTrace len b (A y)).compl.inter
          (MeasurableSet.iUnion fun w => (measurableSet_evalOracleComp_eq (A y) _).inter
            ((measurableSet_singleton w).preimage (measurable_pi_apply _)))
    have hF'meas : ∀ j : ℕ+, MeasurableSet (F' j) := by
      intro j
      simp only [F']
      split_ifs
      · exact MeasurableSet.empty
      · have heq : { p : Oracle × ((i : Q) → Cslib.BitString len) |
            b ∉ seedsOfTrace len (queryTrace p.1 (A p.2)) ∧
            ∃ w : Cslib.BitString len,
              evalOracleComp p.1 (A p.2) = encodeTaggedPoint ⟨len, j, w⟩ } =
            ⋃ y : (i : Q) → Cslib.BitString len,
              ({ p : Oracle × ((i : Q) → Cslib.BitString len) | p.2 = y } ∩
               (Prod.fst ⁻¹' ({ g | b ∉ seedsOfTrace len (queryTrace g (A y)) } ∩
                 ⋃ w : Cslib.BitString len,
                   { g | evalOracleComp g (A y) = encodeTaggedPoint ⟨len, j, w⟩ }))) := by
          ext ⟨g, y⟩
          simp
        rw [heq]
        refine MeasurableSet.iUnion fun y => ?_
        refine ((measurableSet_singleton y).preimage measurable_snd).inter
          (MeasurableSet.preimage ?_ measurable_fst)
        exact (measurableSet_mem_seedsOfTrace len b (A y)).compl.inter
          (MeasurableSet.iUnion fun w => measurableSet_evalOracleComp_eq (A y) _)
    have hEj_le : ∀ j : ℕ+, (oracleMeasure.prod μy) (E' j) ≤
        (2 : ENNReal)⁻¹ ^ (len : ℕ) * (oracleMeasure.prod μy) (F' j) := by
      intro j
      by_cases hjQ : j ∈ Q
      · simp [E', F', hjQ]
      · simp only [E', F', hjQ, ↓reduceIte]
        let qStar : OracleQuery := ⟨len, b, j⟩
        let Φ : (Oracle × Cslib.BitString len) × ((i : Q) → Cslib.BitString len) →
            Oracle × ((i : Q) → Cslib.BitString len) :=
          fun t => (Function.update t.1.1 qStar t.1.2, t.2)
        have hΦmeas : Measurable Φ := by
          refine Measurable.prodMk ?_ measurable_snd
          rw [measurable_pi_iff]
          intro q'
          by_cases h : q' = qStar
          · subst h
            dsimp only [Φ, qStar]
            simp only [Function.update_self]
            exact measurable_snd.comp measurable_fst
          · have hm' : Measurable (fun t : (Oracle × Cslib.BitString len) ×
                ((i : Q) → Cslib.BitString len) => t.1.1 q') :=
              (measurable_pi_apply q').comp (measurable_fst.comp measurable_fst)
            simpa [Φ, Function.update, h] using hm'
        have hΦlaw : ((oracleMeasure.prod (uniformBitStringMeasure len)).prod μy).map Φ =
            oracleMeasure.prod μy := by
          have hΦeq : Φ = Prod.map (fun p : Oracle × Cslib.BitString len =>
              Function.update p.1 qStar p.2) id := rfl
          have hm1 : Measurable (fun p : Oracle × Cslib.BitString len =>
              Function.update p.1 qStar p.2) := by
            rw [measurable_pi_iff]
            intro q'
            by_cases h : q' = qStar
            · subst h
              dsimp only [qStar]
              simp only [Function.update_self]
              exact measurable_snd
            · have hm' : Measurable (fun p : Oracle × Cslib.BitString len => p.1 q') :=
                (measurable_pi_apply q').comp measurable_fst
              simpa [Function.update, h] using hm'
          rw [hΦeq, ← Measure.map_prod_map _ _ hm1 measurable_id,
            oracleMeasure_map_update qStar, Measure.map_id]
        let EjSet := { p : Oracle × ((i : Q) → Cslib.BitString len) |
          b ∉ seedsOfTrace len (queryTrace p.1 (A p.2)) ∧
          evalOracleComp p.1 (A p.2) = pointOf p.1 len b j }
        let FjSet := { p : Oracle × ((i : Q) → Cslib.BitString len) |
          b ∉ seedsOfTrace len (queryTrace p.1 (A p.2)) ∧
          ∃ w : Cslib.BitString len,
            evalOracleComp p.1 (A p.2) = encodeTaggedPoint ⟨len, j, w⟩ }
        have hEjMeas : MeasurableSet EjSet := by
          have h := hE'meas j
          dsimp only [E'] at h
          split_ifs at h
          exact h
        have hFjMeas : MeasurableSet FjSet := by
          have h := hF'meas j
          dsimp only [F'] at h
          split_ifs at h
          exact h
        let Ψ : ((Oracle × ((i : Q) → Cslib.BitString len)) × Cslib.BitString len) →
            (Oracle × Cslib.BitString len) × ((i : Q) → Cslib.BitString len) :=
          fun p => ((p.1.1, p.2), p.1.2)
        have hΨmp : MeasurePreserving Ψ ((oracleMeasure.prod μy).prod (uniformBitStringMeasure len))
            ((oracleMeasure.prod (uniformBitStringMeasure len)).prod μy) :=
          ((measurePreserving_prodAssoc oracleMeasure (uniformBitStringMeasure len) μy).symm.comp
            ((MeasurePreserving.id oracleMeasure).prod Measure.measurePreserving_swap)).comp
            (measurePreserving_prodAssoc oracleMeasure μy (uniformBitStringMeasure len))
        have hpreMeas : MeasurableSet ((Φ ∘ Ψ) ⁻¹' EjSet) :=
          (hEjMeas.preimage hΦmeas).preimage hΨmp.measurable
        conv_lhs =>
          rw [← hΦlaw, Measure.map_apply hΦmeas hEjMeas,
            ← hΨmp.map_eq, Measure.map_apply hΨmp.measurable (hEjMeas.preimage hΦmeas)]
        change ((oracleMeasure.prod μy).prod (uniformBitStringMeasure len)) ((Φ ∘ Ψ) ⁻¹' EjSet) ≤ _
        rw [Measure.prod_apply hpreMeas]
        have hslice_le : ∀ p : Oracle × ((i : Q) → Cslib.BitString len),
            uniformBitStringMeasure len (Prod.mk p ⁻¹' ((Φ ∘ Ψ) ⁻¹' EjSet)) ≤
              if p ∈ FjSet then (2 : ENNReal)⁻¹ ^ (len : ℕ) else 0 := by
          rintro ⟨g, y⟩
          by_cases hpF : (g, y) ∈ FjSet
          · simp only [hpF, ↓reduceIte]
            rcases hpF with ⟨hbnot, w₀, hw₀⟩
            have hqStarNot : qStar ∉ queryTrace g (A y) := fun hmem =>
              hbnot (mem_seedsOfTrace_iff.mpr ⟨j, hmem⟩)
            have hsubZ : Prod.mk (g, y) ⁻¹' ((Φ ∘ Ψ) ⁻¹' EjSet) ⊆ {w₀} := by
              intro z hz
              simp only [Set.mem_preimage, Function.comp_apply, Φ, Ψ, EjSet,
                Set.mem_ofPred_eq] at hz
              let gz : Oracle := Function.update g qStar z
              have hagree : ∀ q ∈ queryTrace g (A y), g q = gz q := by
                intro q hq
                have hne : q ≠ qStar := fun heq => hqStarNot (heq ▸ hq)
                simp [gz, hne]
              have hcongr := evalOracleComp_congr_of_trace (A y) hagree
              have hzEq : encodeTaggedPoint ⟨len, j, w₀⟩ = encodeTaggedPoint ⟨len, j, z⟩ := by
                calc encodeTaggedPoint ⟨len, j, w₀⟩
                    = evalOracleComp g (A y) := hw₀.symm
                  _ = evalOracleComp gz (A y) := hcongr.1
                  _ = pointOf gz len b j := hz.2
                  _ = encodeTaggedPoint ⟨len, j, z⟩ := by
                    rw [pointOf_eq_encodeTaggedPoint]
                    simp [gz, qStar]
              exact eq_of_heq (TaggedPoint.mk.inj (encodeTaggedPoint_injective hzEq)).2.2.symm
            exact (measure_mono hsubZ).trans (by rw [uniformBitStringMeasure_singleton])
          · simp only [hpF, ↓reduceIte]
            have hsubEmpty : Prod.mk (g, y) ⁻¹' ((Φ ∘ Ψ) ⁻¹' EjSet) = ∅ := by
              ext z
              simp only [Set.mem_preimage, Function.comp_apply, Φ, Ψ, EjSet,
                Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              intro hz
              apply hpF
              let gz : Oracle := Function.update g qStar z
              have hqStarNot : qStar ∉ queryTrace gz (A y) := fun hmem =>
                hz.1 (mem_seedsOfTrace_iff.mpr ⟨j, hmem⟩)
              have hagree : ∀ q ∈ queryTrace gz (A y), gz q = g q := by
                intro q hq
                have hne : q ≠ qStar := fun heq => hqStarNot (heq ▸ hq)
                simp [gz, hne]
              have hcongr := evalOracleComp_congr_of_trace (A y) hagree
              refine ⟨?_, z, ?_⟩
              · rw [← hcongr.2]
                exact hz.1
              · rw [← hcongr.1]
                simpa [pointOf_eq_encodeTaggedPoint, gz, qStar] using hz.2
            rw [hsubEmpty, measure_empty]
        calc (∫⁻ p, (uniformBitStringMeasure len) (Prod.mk p ⁻¹' ((Φ ∘ Ψ) ⁻¹' EjSet))
              ∂(oracleMeasure.prod μy))
            ≤ ∫⁻ p, (if p ∈ FjSet then (2 : ENNReal)⁻¹ ^ (len : ℕ) else 0)
              ∂(oracleMeasure.prod μy) := lintegral_mono hslice_le
          _ = ∫⁻ p, FjSet.indicator (fun _ => (2 : ENNReal)⁻¹ ^ (len : ℕ)) p
              ∂(oracleMeasure.prod μy) := by
              refine lintegral_congr fun p => ?_
              simp [Set.indicator]
          _ = (2 : ENNReal)⁻¹ ^ (len : ℕ) * (oracleMeasure.prod μy) FjSet := by
              rw [lintegral_indicator hFjMeas, setLIntegral_const, mul_comm]
    rw [hUnion, measure_iUnion hE'disj hE'meas]
    calc ∑' j : ℕ+, (oracleMeasure.prod μy) (E' j)
        ≤ ∑' j : ℕ+, (2 : ENNReal)⁻¹ ^ (len : ℕ) * (oracleMeasure.prod μy) (F' j) :=
          tsum_le_tsum hEj_le
      _ = (2 : ENNReal)⁻¹ ^ (len : ℕ) * ∑' j : ℕ+, (oracleMeasure.prod μy) (F' j) :=
          ENNReal.tsum_mul_left
      _ = (2 : ENNReal)⁻¹ ^ (len : ℕ) * (oracleMeasure.prod μy) (⋃ j : ℕ+, F' j) := by
          rw [← measure_iUnion hF'disj hF'meas]
      _ ≤ (2 : ENNReal)⁻¹ ^ (len : ℕ) * 1 := mul_le_mul_of_nonneg_left prob_le_one (zero_le)
      _ = (2 : ENNReal)⁻¹ ^ (len : ℕ) := mul_one _
  calc (∫⁻ b, (oracleMeasure.prod μy) _ ∂μb)
      ≤ (μb.prod (oracleMeasure.prod μy)) QT + (μb.prod (oracleMeasure.prod μy)) NQT := hboundSplit
    _ ≤ (T : ENNReal) * (2 : ENNReal)⁻¹ ^ (len : ℕ) + (2 : ENNReal)⁻¹ ^ (len : ℕ) :=
        add_le_add hQT_bound hNQT_bound
    _ = ((T : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ (len : ℕ) := by ring

/-- Randomized fresh-point unpredictability (`lem:s3-formal` & `lem:construction` `(S3)`):
for any randomized algorithm `A` using private coins `ρ` under any probability measure `μρ`,
making at most `T` queries to `H`, the joint success probability over `(b, H, ρ)` is at most
`(T + 1) * 2^{-λ}` (and hence at most `(T + 2) * 2^{-λ}`). -/
theorem s3_fresh_point_unpredictability {Ωρ : Type*} [MeasurableSpace Ωρ]
    (μρ : Measure Ωρ) [IsProbabilityMeasure μρ]
    (len : ℕ+) (Q : Finset ℕ+) (T : ℕ)
    (A : Ωρ → ((i : Q) → Cslib.BitString len) → Cslib.OracleComp TaggedOracleSpec (List Bool))
    (hT : ∀ ρ s, Cslib.OracleComp.IsQueryBounded (A ρ s) T)
    (hm : MeasurableSet { t : Ωρ × Cslib.BitString len × Oracle |
      ∃ j : ℕ+, j ∉ Q ∧
        evalOracleComp t.2.2 (A t.1 (fun i => t.2.2 ⟨len, t.2.1, i.1⟩)) =
          pointOf t.2.2 len t.2.1 j }) :
    (μρ.prod ((uniformBitStringMeasure len).prod oracleMeasure))
      { t : Ωρ × Cslib.BitString len × Oracle |
        ∃ j : ℕ+, j ∉ Q ∧
          evalOracleComp t.2.2 (A t.1 (fun i => t.2.2 ⟨len, t.2.1, i.1⟩)) =
            pointOf t.2.2 len t.2.1 j } ≤
      ((T : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ (len : ℕ) := by
  rw [Measure.prod_apply hm]
  calc (∫⁻ ρ, ((uniformBitStringMeasure len).prod oracleMeasure) _ ∂μρ)
      ≤ ∫⁻ _ρ, ((T : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ (len : ℕ) ∂μρ := by
        refine lintegral_mono fun ρ => ?_
        exact s3_fresh_point_unpredictability_det len Q T (A ρ) (hT ρ)
    _ = ((T : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ (len : ℕ) := by simp

/-- Convenience `(T + 2) * 2^{-λ}` bound from `lem:construction` `(S3)` and `lem:s3-formal`. -/
theorem s3_fresh_point_unpredictability_plus2 {Ωρ : Type*} [MeasurableSpace Ωρ]
    (μρ : Measure Ωρ) [IsProbabilityMeasure μρ]
    (len : ℕ+) (Q : Finset ℕ+) (T : ℕ)
    (A : Ωρ → ((i : Q) → Cslib.BitString len) → Cslib.OracleComp TaggedOracleSpec (List Bool))
    (hT : ∀ ρ s, Cslib.OracleComp.IsQueryBounded (A ρ s) T)
    (hm : MeasurableSet { t : Ωρ × Cslib.BitString len × Oracle |
      ∃ j : ℕ+, j ∉ Q ∧
        evalOracleComp t.2.2 (A t.1 (fun i => t.2.2 ⟨len, t.2.1, i.1⟩)) =
          pointOf t.2.2 len t.2.1 j }) :
    (μρ.prod ((uniformBitStringMeasure len).prod oracleMeasure))
      { t : Ωρ × Cslib.BitString len × Oracle |
        ∃ j : ℕ+, j ∉ Q ∧
          evalOracleComp t.2.2 (A t.1 (fun i => t.2.2 ⟨len, t.2.1, i.1⟩)) =
            pointOf t.2.2 len t.2.1 j } ≤
      ((T : ENNReal) + 2) * (2 : ENNReal)⁻¹ ^ (len : ℕ) := by
  refine (s3_fresh_point_unpredictability μρ len Q T A hT hm).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (zero_le)

/-- `2^{-n}` in `ℝ≥0` is negligible (`Cslib.Crypto.Negligible`) in `n : ℕ`. -/
theorem negligible_two_inv_pow :
    Negligible (fun n : ℕ => ((2 : ℝ≥0)⁻¹) ^ n) := by
  rw [negligible_iff]
  intro k δ hδ
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ n) Filter.atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using
      (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2))
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨m, hm⟩ := ht δ.toReal (NNReal.coe_pos.mpr hδ)
  refine ⟨m, fun n hn => ?_⟩
  have hlt := hm n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  exact_mod_cast hlt

/-- For polynomially bounded `T(λ)`, `(T(λ) + 2) * 2^{-λ}` is `Cslib.Crypto.Negligible`
(`lem:construction` `(S3)`). -/
theorem negligible_s3_bound {T : ℕ → ℕ} (hT : Cslib.PolynomiallyBounded T) :
    Negligible (fun n : ℕ => ((T n + 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ n)) := by
  have hp2 : Cslib.PolynomiallyBounded (fun n => T n + 2) := by
    rw [polynomiallyBounded_iff_le] at hT ⊢
    obtain ⟨c, d, hc⟩ := hT
    refine ⟨c + 2, d, fun n => (Nat.add_le_add_right (hc n) 2).trans ?_⟩
    have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
    nlinarith
  simpa [Nat.cast_add, Nat.cast_ofNat] using negligible_two_inv_pow.polynomiallyBounded_mul hp2

end Papers.arxiv_2608_05029
