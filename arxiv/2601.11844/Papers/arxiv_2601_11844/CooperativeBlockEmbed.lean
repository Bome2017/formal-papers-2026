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

public import Papers.arxiv_2601_11844.CooperativeConversions

import Mathlib.Data.Fintype.BigOperators

/-!
# Embeddings from Shuffle Codes to Cooperative and Non-Cooperative Block Codes

Provides the two converse-direction embeddings needed for Lemma 1 and
Theorem 2:

1. **`exists_coopBlockCode_of_shuffleCode`**: converts any `MapReduceShuffleCode` under
   `combinatorialFileAssignment K r B` into a `CoopBlockCode` with alphabet size `2 ^ (A * B)`
   at power budget `2 * K * P` and error probability at most `2 * ε`.
2. **`exists_nonCoopSubIvaCode_of_shuffleCode`**: converts any `NonCoopMapReduceShuffleCode`
   into a `NonCoopSubIvaCode` with alphabet size `2 ^ (B * A_sub)` at power budget `2 * K * P`
   and error probability at most `2 * ε`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

/-! ### 1. Embedding Combinatorial `MapReduceShuffleCode` into `CoopBlockCode` -/

private def bundledBitsEquiv (A B : ℕ) : (Fin B → Fin A → Bool) ≃ Fin (2 ^ (A * B)) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, pow_mul])

private def bundledSubBitsEquiv (B A_sub : ℕ) :
    (Fin B → Fin A_sub → Bool) ≃ Fin (2 ^ (B * A_sub)) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, pow_mul]; ring)

private def combIvaPartitionEquiv (K r B A : ℕ) :
    (Fin K → Fin (Nat.choose K r * B) → Fin A → Bool) ≃
      (∀ _ : CoopMsgIdx K r, Fin (2 ^ (A * B))) ×
        (∀ _ : {p : Fin K × Fin (Nat.choose K r * B) //
          p.2 ∈ combinatorialFileAssignment K r B p.1}, Fin A → Bool) where
  toFun v :=
    (fun m ↦ bundledBitsEquiv A B fun b ↦
        v m.1.1 (combinatorialFileEquiv K r B (⟨m.1.2, m.2.1⟩, b)),
     fun p ↦ v p.1.1 p.1.2)
  invFun wp k i :=
    if hk : i ∈ combinatorialFileAssignment K r B k then wp.2 ⟨(k, i), hk⟩
    else
      let pair := (combinatorialFileEquiv K r B).symm i
      let m : CoopMsgIdx K r :=
        ⟨(k, pair.1.1), pair.1.2, fun h ↦ hk (mem_combinatorialFileAssignment_iff.mpr h)⟩
      (bundledBitsEquiv A B).symm (wp.1 m) pair.2
  left_inv v := by
    ext k i x
    dsimp only
    split_ifs with hk
    · rfl
    · rw [(bundledBitsEquiv A B).symm_apply_apply]
      congr 2
      exact (combinatorialFileEquiv K r B).apply_symm_apply i
  right_inv wp := by
    rcases wp with ⟨w, locAll⟩
    refine Prod.ext (funext fun m ↦ ?_) (funext fun p ↦ ?_)
    · dsimp only
      have heq : (fun b : Fin B ↦
          if hk : combinatorialFileEquiv K r B (⟨m.1.2, m.2.1⟩, b) ∈
              combinatorialFileAssignment K r B m.1.1 then
            locAll ⟨(m.1.1, combinatorialFileEquiv K r B (⟨m.1.2, m.2.1⟩, b)), hk⟩
          else
            let pair := (combinatorialFileEquiv K r B).symm
              (combinatorialFileEquiv K r B (⟨m.1.2, m.2.1⟩, b))
            (bundledBitsEquiv A B).symm
              (w ⟨(m.1.1, pair.1.1), pair.1.2,
                fun h ↦ hk (mem_combinatorialFileAssignment_iff.mpr h)⟩) pair.2) =
          (bundledBitsEquiv A B).symm (w m) := by
        ext b x
        have hnb : combinatorialFileEquiv K r B (⟨m.1.2, m.2.1⟩, b) ∉
            combinatorialFileAssignment K r B m.1.1 := by
          rw [mem_combinatorialFileAssignment_iff, Equiv.symm_apply_apply]
          exact m.2.2
        simp only [hnb, ↓reduceDIte]
        have hp1 : ((combinatorialFileEquiv K r B).symm
            (combinatorialFileEquiv K r B (⟨m.1.2, m.2.1⟩, b))).1 = ⟨m.1.2, m.2.1⟩ := by
          rw [Equiv.symm_apply_apply]
        have hp2 : ((combinatorialFileEquiv K r B).symm
            (combinatorialFileEquiv K r B (⟨m.1.2, m.2.1⟩, b))).2 = b := by
          rw [Equiv.symm_apply_apply]
        have hm' :
            (⟨(m.1.1, ((combinatorialFileEquiv K r B).symm
                (combinatorialFileEquiv K r B (⟨m.1.2, m.2.1⟩, b))).1.1),
              ((combinatorialFileEquiv K r B).symm
                (combinatorialFileEquiv K r B (⟨m.1.2, m.2.1⟩, b))).1.2,
              fun h ↦ hnb (mem_combinatorialFileAssignment_iff.mpr h)⟩ : CoopMsgIdx K r) = m :=
          Subtype.ext (Prod.ext rfl (congrArg Subtype.val hp1))
        rw [hm', hp2]
      exact (congrArg (bundledBitsEquiv A B) heq).trans
        ((bundledBitsEquiv A B).apply_symm_apply (w m))
    · dsimp only
      simp only [p.2, ↓reduceDIte]

private lemma combIvaPartitionEquiv_miss_eq {K r B A : ℕ}
    (v : Fin K → Fin (Nat.choose K r * B) → Fin A → Bool) (m : CoopMsgIdx K r) (b : Fin B) :
    (bundledBitsEquiv A B).symm ((combIvaPartitionEquiv K r B A v).1 m) b =
      v m.1.1 (combinatorialFileEquiv K r B (⟨m.1.2, m.2.1⟩, b)) :=
  congrArg (fun f ↦ f b) ((bundledBitsEquiv A B).symm_apply_apply _)

private lemma combIvaPartitionEquiv_loc_eq {K r B A : ℕ}
    (v : Fin K → Fin (Nat.choose K r * B) → Fin A → Bool)
    (p : {p : Fin K × Fin (Nat.choose K r * B) // p.2 ∈ combinatorialFileAssignment K r B p.1}) :
    (combIvaPartitionEquiv K r B A v).2 p = v p.1.1 p.1.2 := rfl

private lemma ivaJointMeasure_map_combIvaPartitionEquiv {K r B A : ℕ} :
    (ivaJointMeasure K (Nat.choose K r * B) A).map (combIvaPartitionEquiv K r B A) =
      (coopMsgMeasure (fun _ ↦ 2 ^ (A * B))
          (fun _ ↦ Nat.one_le_pow (A * B) 2 (by norm_num))).prod
        (PMF.uniformFintype
          (∀ _ : {p : Fin K × Fin (Nat.choose K r * B) //
            p.2 ∈ combinatorialFileAssignment K r B p.1}, Fin A → Bool)).toMeasure := by
  have hsing : ∀ wp :
      (∀ _ : CoopMsgIdx K r, Fin (2 ^ (A * B))) ×
        (∀ _ : {p : Fin K × Fin (Nat.choose K r * B) //
          p.2 ∈ combinatorialFileAssignment K r B p.1}, Fin A → Bool),
      ((ivaJointMeasure K (Nat.choose K r * B) A).map (combIvaPartitionEquiv K r B A)) {wp} =
        ((coopMsgMeasure (fun _ ↦ 2 ^ (A * B))
            (fun _ ↦ Nat.one_le_pow (A * B) 2 (by norm_num))).prod
          (PMF.uniformFintype
            (∀ _ : {p : Fin K × Fin (Nat.choose K r * B) //
              p.2 ∈ combinatorialFileAssignment K r B p.1}, Fin A → Bool)).toMeasure) {wp} := by
    intro ⟨w, locAll⟩
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    have hpre :
        (combIvaPartitionEquiv K r B A) ⁻¹' ({(w, locAll)} : Set _) =
          {(combIvaPartitionEquiv K r B A).symm (w, locAll)} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact (combIvaPartitionEquiv K r B A).eq_symm_apply.symm
    rw [hpre, ivaJointMeasure_singleton]
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    have hw_meas :
        coopMsgMeasure (fun _ ↦ 2 ^ (A * B))
            (fun _ ↦ Nat.one_le_pow (A * B) 2 (by norm_num)) {w} =
          (Fintype.card (∀ _ : CoopMsgIdx K r, Fin (2 ^ (A * B))) : ℝ≥0∞)⁻¹ := by
      rw [coopMsgMeasure_def]
      have hs : ({w} : Set _) = Set.univ.pi fun m ↦ ({w m} : Set _) := by
        ext x; simp [Set.mem_pi, funext_iff]
      rw [hs, Measure.pi_pi]
      have ht : ∀ m : CoopMsgIdx K r,
          (@PMF.uniformFintype (Fin (2 ^ (A * B))) inferInstance
            ⟨⟨0, Nat.one_le_pow (A * B) 2 (by norm_num)⟩⟩).toMeasure {w m} =
            ((2 ^ (A * B) : ℕ) : ℝ≥0∞)⁻¹ := by
        intro m
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          PMF.uniformFintype_apply, Fintype.card_fin]
      have hprod1 :
          (∏ m : CoopMsgIdx K r,
              (@PMF.uniformFintype (Fin (2 ^ (A * B))) inferInstance
                ⟨⟨0, Nat.one_le_pow (A * B) 2 (by norm_num)⟩⟩).toMeasure {w m}) =
            ((2 ^ (A * B) : ℕ) : ℝ≥0∞)⁻¹ ^ Fintype.card (CoopMsgIdx K r) := by
        rw [Finset.prod_congr rfl (fun m _ ↦ ht m), Finset.prod_const, Finset.card_univ]
      have hcard_eq :
          Fintype.card (∀ _ : CoopMsgIdx K r, Fin (2 ^ (A * B))) =
            (2 ^ (A * B)) ^ Fintype.card (CoopMsgIdx K r) := by
        simp [Fintype.card_pi, Fintype.card_fin]
      rw [hprod1, hcard_eq, ← ENNReal.inv_pow]
      push_cast
      rfl
    have hloc_meas :
        (PMF.uniformFintype
          (∀ _ : {p : Fin K × Fin (Nat.choose K r * B) //
            p.2 ∈ combinatorialFileAssignment K r B p.1}, Fin A → Bool)).toMeasure {locAll} =
          (Fintype.card
            (∀ _ : {p : Fin K × Fin (Nat.choose K r * B) //
              p.2 ∈ combinatorialFileAssignment K r B p.1}, Fin A → Bool) : ℝ≥0∞)⁻¹ := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply]
    rw [hw_meas, hloc_meas]
    have hcard_eq :
        Fintype.card (Fin K → Fin (Nat.choose K r * B) → Fin A → Bool) =
          Fintype.card (∀ _ : CoopMsgIdx K r, Fin (2 ^ (A * B))) *
            Fintype.card
              (∀ _ : {p : Fin K × Fin (Nat.choose K r * B) //
                p.2 ∈ combinatorialFileAssignment K r B p.1}, Fin A → Bool) := by
      rw [Fintype.card_congr (combIvaPartitionEquiv K r B A), Fintype.card_prod]
    rw [hcard_eq, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
      (Or.inr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))]
  ext s _
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun wp _ ↦ hsing wp

private def shuffleLocOfCoop {K r B A : ℕ}
    (locAll : ∀ _ : {p : Fin K × Fin (Nat.choose K r * B) //
      p.2 ∈ combinatorialFileAssignment K r B p.1}, Fin A → Bool)
    (u : Fin K)
    (loc : ∀ _ : {m : CoopMsgIdx K r // u ∈ m.1.2}, Fin (2 ^ (A * B))) :
    Fin K → {p : Fin (Nat.choose K r * B) // p ∈ combinatorialFileAssignment K r B u} →
      Fin A → Bool :=
  fun q p ↦
    if hq : p.1 ∈ combinatorialFileAssignment K r B q then locAll ⟨(q, p.1), hq⟩
    else
      let pair := (combinatorialFileEquiv K r B).symm p.1
      have hTu : u ∈ pair.1.1 := (mem_combinatorialFileAssignment_iff).mp p.2
      let m : CoopMsgIdx K r :=
        ⟨(q, pair.1.1), pair.1.2, fun h ↦ hq ((mem_combinatorialFileAssignment_iff).mpr h)⟩
      (bundledBitsEquiv A B).symm (loc ⟨m, hTu⟩) pair.2

/-- Converts a combinatorial `MapReduceShuffleCode` (`B`-file bundles, `A`-bit IVAs) into a
`CoopBlockCode` with uniform alphabet size `2 ^ (A * B)` at power budget `2 * K * P` and error
probability at most `2 * ε`. -/
lemma exists_coopBlockCode_of_shuffleCode {K r B A n : ℕ} (hK : 1 ≤ K)
    (code : MapReduceShuffleCode K (Nat.choose K r * B) A n (combinatorialFileAssignment K r B))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {P : ℝ} (hP : 0 < P)
    (hcPow : code.SatisfiesPower μ P) {ε : ℝ} (hε : 0 < ε) (hcErr : code.errorProb μ < ε) :
    ∃ c_coop : CoopBlockCode K r n (fun _ ↦ 2 ^ (A * B)),
      c_coop.SatisfiesPower (fun _ ↦ Nat.one_le_pow (A * B) 2 (by norm_num)) μ
        (2 * (K : ℝ) * P) ∧
        c_coop.errorProb (fun _ ↦ Nat.one_le_pow (A * B) 2 (by norm_num)) μ ≤ 2 * ε := by
  let hL : ∀ _ : CoopMsgIdx K r, 1 ≤ 2 ^ (A * B) := fun _ ↦ Nat.one_le_pow (A * B) 2 (by norm_num)
  let _ : IsProbabilityMeasure (channelFadingMeasure K n μ) :=
    isProbabilityMeasure_channelFadingMeasure K n
  let ν : Measure (ChannelRealization K n × (Fin n → Fin K → ℂ)) :=
    (channelFadingMeasure K n μ).prod (channelNoiseMeasure K n)
  let _ : IsProbabilityMeasure ν := inferInstance
  let W := ∀ m : CoopMsgIdx K r, Fin (2 ^ (A * B))
  let L_loc := ∀ p : {p : Fin K × Fin (Nat.choose K r * B) //
    p.2 ∈ combinatorialFileAssignment K r B p.1}, Fin A → Bool
  let V := Fin K → Fin (Nat.choose K r * B) → Fin A → Bool
  let ePart := combIvaPartitionEquiv K r B A
  let ρ_w := coopMsgMeasure (fun _ : CoopMsgIdx K r ↦ 2 ^ (A * B)) hL
  let ρ_loc := (PMF.uniformFintype L_loc).toMeasure
  let _ : IsProbabilityMeasure ρ_w := isProbabilityMeasure_coopMsgMeasure _ hL
  let _ : IsProbabilityMeasure ρ_loc := PMF.toMeasure.isProbabilityMeasure _
  have hcP := (code.satisfiesPower_iff μ P).mp hcPow
  have hcP_int : ∀ (u : Fin K) (t : Fin n),
      Integrable (fun ω ↦ ‖code.txSignal ω u t‖ ^ 2)
        ((ivaJointMeasure K (Nat.choose K r * B) A).prod ν) := by
    intro u t
    rw [← shuffleSampleMeasure_def]
    exact hcP.2.1 u t
  have hint_full : ∀ (u : Fin K) (t : Fin n) (v : V),
      Integrable (fun ω_ch ↦ ‖code.txSignal (v, ω_ch) u t‖ ^ 2) ν := by
    intro u t v
    have hm : ∀ v0 : V,
        AEStronglyMeasurable (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
          ‖code.txSignal (v0, ω_ch) u t‖ ^ 2) ν := by
      intro v0
      have htx : Measurable (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
          code.txSignal (v0, ω_ch) u t) := by
        have heq :
            (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
                code.txSignal (v0, ω_ch) u t) =
              fun ω_ch ↦
                code.enc u (localIvas (combinatorialFileAssignment K r B) v0 u) ω_ch.1 t := by
          ext ω_ch
          rw [MapReduceShuffleCode.txSignal_apply]
        rw [heq]
        exact ((measurable_pi_apply t).comp (code.measurable_enc u _)).comp measurable_fst
      exact ((continuous_pow 2).comp continuous_norm).measurable.comp htx |>.aestronglyMeasurable
    exact (integrable_uniform_prod_iff (ivaJointMeasure K (Nat.choose K r * B) A)
      ivaJointMeasure_singleton_ne_zero ν (f := fun ω ↦ ‖code.txSignal ω u t‖ ^ 2) hm).mp
      (hcP_int u t) v
  let E_u : Fin K → V → ℝ := fun u v ↦
    ∑ t : Fin n, ∫ ω_ch, ‖code.txSignal (v, ω_ch) u t‖ ^ 2 ∂ν
  have hE_nn : ∀ u v, 0 ≤ E_u u v := fun u v ↦
    Finset.sum_nonneg fun t _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hE_sum_v : ∀ u : Fin K,
      (∑ v : V, (ivaJointMeasure K (Nat.choose K r * B) A).real {v} * E_u u v) ≤ (n : ℝ) * P := by
    intro u
    calc
      (∑ v : V, (ivaJointMeasure K (Nat.choose K r * B) A).real {v} * E_u u v)
          = ∑ t : Fin n, ∑ v : V, (ivaJointMeasure K (Nat.choose K r * B) A).real {v} *
              ∫ ω_ch, ‖code.txSignal (v, ω_ch) u t‖ ^ 2 ∂ν := by
            simp_rw [E_u, Finset.mul_sum]
            exact Finset.sum_comm
      _ = ∑ t : Fin n, ∫ ω, ‖code.txSignal ω u t‖ ^ 2
            ∂shuffleSampleMeasure K (Nat.choose K r * B) A n μ := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [shuffleSampleMeasure_def]
            exact (integral_uniform_prod (ivaJointMeasure K (Nat.choose K r * B) A) ν
              (hcP_int u t)).symm
      _ ≤ (n : ℝ) * P := hcP.2.2 u
  let errSet : V → Set (ChannelRealization K n × (Fin n → Fin K → ℂ)) := fun v ↦
    {ω_ch | ∃ (k : Fin K) (p : Fin (Nat.choose K r * B))
      (hp : p ∉ combinatorialFileAssignment K r B k),
      code.dec k p hp (localIvas (combinatorialFileAssignment K r B) v k)
        (code.rxSignal (v, ω_ch) k) ω_ch.1 ≠ v k p}
  have herrSet_meas : ∀ v : V, MeasurableSet (errSet v) := by
    intro v
    have hset_eq :
        errSet v = ⋃ (k : Fin K) (p : Fin (Nat.choose K r * B))
            (hp : p ∉ combinatorialFileAssignment K r B k),
          {ω_ch | code.dec k p hp (localIvas (combinatorialFileAssignment K r B) v k)
            (code.rxSignal (v, ω_ch) k) ω_ch.1 ≠ v k p} := by
      ext ω_ch; simp [errSet]
    rw [hset_eq]
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun p ↦
      MeasurableSet.iUnion fun hp ↦ ?_
    have hrx : Measurable (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
        code.rxSignal (v, ω_ch) k) := by
      have hsum :
          (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
              code.rxSignal (v, ω_ch) k) =
            fun ω_ch t ↦
              (∑ k' : {k' : Fin K // k' ≠ k},
                ω_ch.1 t ⟨(k, k'.1), k'.2.symm⟩ *
                  code.enc k'.1 (localIvas (combinatorialFileAssignment K r B) v k'.1) ω_ch.1 t) +
                ω_ch.2 t k := by
        ext ω_ch t
        simp [MapReduceShuffleCode.rxSignal_apply, channelOutput_apply,
          MapReduceShuffleCode.txSignal_apply]
      rw [hsum]
      refine Measurable.add (Measurable.of_eval fun t ↦ Finset.measurable_sum _ fun k' _ ↦
        Measurable.mul ?_ ?_) (by fun_prop)
      · fun_prop
      · exact ((measurable_pi_apply t).comp (code.measurable_enc k'.1 _)).comp measurable_fst
    exact ((code.measurable_dec k p hp _).comp (hrx.prodMk measurable_fst))
      (measurableSet_singleton (v k p)).compl
  have herrSet_full_meas :
      MeasurableSet
        {ω : V × (ChannelRealization K n × (Fin n → Fin K → ℂ)) | ω.2 ∈ errSet ω.1} := by
    have heq :
        {ω : V × (ChannelRealization K n × (Fin n → Fin K → ℂ)) | ω.2 ∈ errSet ω.1} =
          ⋃ v : V, ({v} : Set V) ×ˢ errSet v := by
      ext ⟨v0, ω_ch⟩; simp
    rw [heq]
    exact MeasurableSet.iUnion fun v ↦ (measurableSet_singleton v).prod (herrSet_meas v)
  let err : V → ℝ := fun v ↦ ν.real (errSet v)
  have herr_nn : ∀ v, 0 ≤ err v := fun _ ↦ measureReal_nonneg
  have herr_sum_v :
      (∑ v : V, (ivaJointMeasure K (Nat.choose K r * B) A).real {v} * err v) =
        code.errorProb μ := by
    rw [code.errorProb_def, shuffleSampleMeasure_def]
    exact (measureReal_uniform_prod (ivaJointMeasure K (Nat.choose K r * B) A) ν
      herrSet_full_meas).symm
  let avgE : Fin K → L_loc → ℝ := fun u locAll ↦
    ∑ w : W, ρ_w.real {w} * E_u u (ePart.symm (w, locAll))
  let avgErr : L_loc → ℝ := fun locAll ↦
    ∑ w : W, ρ_w.real {w} * err (ePart.symm (w, locAll))
  have hsing_mul : ∀ (w : W) (locAll : L_loc),
      (ivaJointMeasure K (Nat.choose K r * B) A).real {ePart.symm (w, locAll)} =
        ρ_w.real {w} * ρ_loc.real {locAll} := by
    intro w locAll
    have hmap := congrArg (fun ρ ↦ ρ.real {(w, locAll)})
      (ivaJointMeasure_map_combIvaPartitionEquiv (K := K) (r := r) (B := B) (A := A))
    have hlhs :
        ((ivaJointMeasure K (Nat.choose K r * B) A).map ePart).real {(w, locAll)} =
          (ivaJointMeasure K (Nat.choose K r * B) A).real {ePart.symm (w, locAll)} := by
      rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
        Measure.real]
      congr 2
      ext v
      simp [ePart, Equiv.eq_symm_apply]
    have hrhs :
        (ρ_w.prod ρ_loc).real {(w, locAll)} = ρ_w.real {w} * ρ_loc.real {locAll} := by
      rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]
      rfl
    rw [hlhs, hrhs] at hmap
    exact hmap
  have havgE_sum : ∀ u : Fin K,
      (∑ locAll : L_loc, ρ_loc.real {locAll} * avgE u locAll) ≤ (n : ℝ) * P := by
    intro u
    let fE : V → ℝ := fun v ↦ (ivaJointMeasure K (Nat.choose K r * B) A).real {v} * E_u u v
    calc
      (∑ locAll : L_loc, ρ_loc.real {locAll} * avgE u locAll)
          = ∑ locAll : L_loc, ∑ w : W, fE (ePart.symm (w, locAll)) := by
            refine Finset.sum_congr rfl fun locAll _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            dsimp only [fE]
            rw [hsing_mul w locAll]
            ring
      _ = ∑ v : V, fE v := by
            rw [← Fintype.sum_prod_type_right (fun p : W × L_loc ↦ fE (ePart.symm p)),
              ePart.symm.sum_comp]
      _ ≤ (n : ℝ) * P := hE_sum_v u
  have havgErr_sum :
      (∑ locAll : L_loc, ρ_loc.real {locAll} * avgErr locAll) = code.errorProb μ := by
    let fErr : V → ℝ := fun v ↦ (ivaJointMeasure K (Nat.choose K r * B) A).real {v} * err v
    calc
      (∑ locAll : L_loc, ρ_loc.real {locAll} * avgErr locAll)
          = ∑ locAll : L_loc, ∑ w : W, fErr (ePart.symm (w, locAll)) := by
            refine Finset.sum_congr rfl fun locAll _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            dsimp only [fErr]
            rw [hsing_mul w locAll]
            ring
      _ = ∑ v : V, fErr v := by
            rw [← Fintype.sum_prod_type_right (fun p : W × L_loc ↦ fErr (ePart.symm p)),
              ePart.symm.sum_comp]
      _ = code.errorProb μ := herr_sum_v
  have hloc_ex := exists_good_markov_witness hK ρ_loc hP hε avgE avgErr
    (fun u locAll ↦ Finset.sum_nonneg fun w _ ↦ mul_nonneg measureReal_nonneg (hE_nn u _))
    (fun locAll ↦ Finset.sum_nonneg fun w _ ↦ mul_nonneg measureReal_nonneg (herr_nn _))
    (fun hn u locAll ↦ by subst hn; simp [E_u, avgE])
    havgE_sum (havgErr_sum.trans_lt hcErr)
  obtain ⟨locAll, hE_loc, hErr_loc⟩ := hloc_ex
  let c_coop : CoopBlockCode K r n (fun _ ↦ 2 ^ (A * B)) :=
    { enc := fun u loc H ↦ code.enc u (shuffleLocOfCoop locAll u loc) H
      measurable_enc := fun u _ ↦ code.measurable_enc u _
      dec := fun m loc Y H ↦
        bundledBitsEquiv A B fun b ↦
          let p := combinatorialFileEquiv K r B (⟨m.1.2, m.2.1⟩, b)
          have hp : p ∉ combinatorialFileAssignment K r B m.1.1 := by
            rw [mem_combinatorialFileAssignment_iff, Equiv.symm_apply_apply]
            exact m.2.2
          code.dec m.1.1 p hp (shuffleLocOfCoop locAll m.1.1 loc) Y H
      measurable_dec := fun m loc ↦ by
        let fdec : (Fin n → ℂ) × ChannelRealization K n → Fin B → Fin A → Bool :=
          fun q b ↦
            let p := combinatorialFileEquiv K r B (⟨m.1.2, m.2.1⟩, b)
            have hp : p ∉ combinatorialFileAssignment K r B m.1.1 := by
              rw [mem_combinatorialFileAssignment_iff, Equiv.symm_apply_apply]
              exact m.2.2
            code.dec m.1.1 p hp (shuffleLocOfCoop locAll m.1.1 loc) q.1 q.2
        change Measurable (bundledBitsEquiv A B ∘ fdec)
        refine Measurable.of_discrete.comp (Measurable.of_eval fun b ↦ ?_)
        exact code.measurable_dec m.1.1 _ _ (shuffleLocOfCoop locAll m.1.1 loc) }
  have hloc_match : ∀ (w : W) (u : Fin K),
      shuffleLocOfCoop locAll u (fun m ↦ w m.1) =
        localIvas (combinatorialFileAssignment K r B) (ePart.symm (w, locAll)) u := by
    intro w u
    ext q p i
    rw [localIvas_apply]
    dsimp only [shuffleLocOfCoop]
    split_ifs with hq
    · have heq := combIvaPartitionEquiv_loc_eq (ePart.symm (w, locAll)) ⟨(q, p.1), hq⟩
      rw [ePart.apply_symm_apply] at heq
      exact congrArg (fun f ↦ f i) heq
    · let pair := (combinatorialFileEquiv K r B).symm p.1
      have hTu : u ∈ pair.1.1 := (mem_combinatorialFileAssignment_iff).mp p.2
      let m : CoopMsgIdx K r :=
        ⟨(q, pair.1.1), pair.1.2, fun h ↦ hq ((mem_combinatorialFileAssignment_iff).mpr h)⟩
      have heq := combIvaPartitionEquiv_miss_eq (ePart.symm (w, locAll)) m pair.2
      rw [ePart.apply_symm_apply] at heq
      have hp_eq : combinatorialFileEquiv K r B (⟨m.1.2, m.2.1⟩, pair.2) = p.1 :=
        (combinatorialFileEquiv K r B).apply_symm_apply p.1
      rw [hp_eq] at heq
      exact congrArg (fun f ↦ f i) heq
  have htx_eq : ∀ (w : W)
      (ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ)) (u : Fin K),
      c_coop.txSignal (w, ω_ch) u = code.txSignal (ePart.symm (w, locAll), ω_ch) u := by
    intro w ω_ch u
    rw [CoopBlockCode.txSignal_apply, MapReduceShuffleCode.txSignal_apply]
    dsimp only [c_coop]
    rw [hloc_match w u]
  have hrx_eq : ∀ (w : W)
      (ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ)) (k : Fin K),
      c_coop.rxSignal (w, ω_ch) k = code.rxSignal (ePart.symm (w, locAll), ω_ch) k := by
    intro w ω_ch k
    rw [CoopBlockCode.rxSignal_apply, MapReduceShuffleCode.rxSignal_apply]
    ext t
    rw [channelOutput_apply, channelOutput_apply]
    congr 1
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [htx_eq w ω_ch k'.1]
  refine ⟨c_coop, ?_, ?_⟩
  · rw [CoopBlockCode.satisfiesPower_iff]
    have hsing_w_ne : ∀ w : W, ρ_w {w} ≠ 0 := by
      intro w
      have hr : ρ_w.real {w} = (Fintype.card W : ℝ)⁻¹ := by
        dsimp only [ρ_w]
        rw [Measure.real, coopMsgMeasure_def]
        have hs : ({w} : Set W) = Set.univ.pi fun m ↦ ({w m} : Set _) := by
          ext x
          rw [Set.mem_singleton_iff, Set.mem_univ_pi]
          exact ⟨fun h m ↦ h ▸ rfl, fun h ↦ funext h⟩
        rw [hs, Measure.pi_pi]
        have ht : ∀ m : CoopMsgIdx K r,
            (@PMF.uniformFintype (Fin (2 ^ (A * B))) inferInstance
              ⟨⟨0, hL m⟩⟩).toMeasure {w m} = ((2 ^ (A * B) : ℕ) : ℝ≥0∞)⁻¹ := by
          intro m
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
            PMF.uniformFintype_apply, Fintype.card_fin]
        have hprod1 :
            (∏ m : CoopMsgIdx K r,
                (@PMF.uniformFintype (Fin (2 ^ (A * B))) inferInstance
                  ⟨⟨0, hL m⟩⟩).toMeasure {w m}) =
              ((2 ^ (A * B) : ℕ) : ℝ≥0∞)⁻¹ ^ Fintype.card (CoopMsgIdx K r) := by
          rw [Finset.prod_congr rfl (fun m _ ↦ ht m), Finset.prod_const, Finset.card_univ]
        have hcardW : Fintype.card W = (2 ^ (A * B)) ^ Fintype.card (CoopMsgIdx K r) := by
          simp [W, Fintype.card_pi, Fintype.card_fin]
        rw [hprod1, hcardW, ← ENNReal.inv_pow, ← Nat.cast_pow, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
      intro hz
      have hr' : ρ_w.real {w} = 0 := by rw [Measure.real, hz, ENNReal.toReal_zero]
      rw [hr'] at hr
      have hpos : (0 : ℝ) < (Fintype.card W : ℝ)⁻¹ :=
        inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      linarith
    have hint_c : ∀ (u : Fin K) (t : Fin n) (w : W),
        Integrable (fun ω_ch ↦ ‖c_coop.txSignal (w, ω_ch) u t‖ ^ 2) ν := by
      intro u t w
      have hfun : (fun ω_ch ↦ ‖c_coop.txSignal (w, ω_ch) u t‖ ^ 2) =
          fun ω_ch ↦ ‖code.txSignal (ePart.symm (w, locAll), ω_ch) u t‖ ^ 2 := by
        ext ω_ch
        exact congrArg (fun z : Fin n → ℂ ↦ ‖z t‖ ^ 2) (htx_eq w ω_ch u)
      rw [hfun]
      exact hint_full u t (ePart.symm (w, locAll))
    refine ⟨by positivity, fun u t ↦ ?_, fun u ↦ ?_⟩
    · rw [coopSampleMeasure_def]
      exact (integrable_uniform_prod_iff ρ_w hsing_w_ne ν
        (f := fun ω ↦ ‖c_coop.txSignal ω u t‖ ^ 2)
        fun w ↦ (hint_c u t w).aestronglyMeasurable).mpr (hint_c u t)
    · have hsum_u :
          (∑ t : Fin n, ∫ ω, ‖c_coop.txSignal ω u t‖ ^ 2 ∂coopSampleMeasure n _ hL μ) =
            avgE u locAll := by
        calc
          (∑ t : Fin n, ∫ ω, ‖c_coop.txSignal ω u t‖ ^ 2 ∂coopSampleMeasure n _ hL μ)
              = ∑ t : Fin n, ∑ w : W, ρ_w.real {w} *
                  ∫ ω_ch, ‖c_coop.txSignal (w, ω_ch) u t‖ ^ 2 ∂ν := by
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                rw [coopSampleMeasure_def]
                exact integral_uniform_prod ρ_w ν
                  ((integrable_uniform_prod_iff ρ_w hsing_w_ne ν
                    (f := fun ω ↦ ‖c_coop.txSignal ω u t‖ ^ 2)
                    fun w ↦ (hint_c u t w).aestronglyMeasurable).mpr (hint_c u t))
          _ = ∑ w : W, ρ_w.real {w} *
                ∑ t : Fin n, ∫ ω_ch, ‖c_coop.txSignal (w, ω_ch) u t‖ ^ 2 ∂ν := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                rw [Finset.mul_sum]
          _ = avgE u locAll := by
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                congr 1
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                exact integral_congr_ae (Filter.Eventually.of_forall fun ω_ch ↦
                  congrArg (fun z : Fin n → ℂ ↦ ‖z t‖ ^ 2) (htx_eq w ω_ch u))
      rw [hsum_u]
      calc
        avgE u locAll ≤ 2 * (K : ℝ) * (n : ℝ) * P := hE_loc u
        _ = (n : ℝ) * (2 * (K : ℝ) * P) := by ring
  · refine le_trans ?_ hErr_loc
    rw [c_coop.errorProb_def, coopSampleMeasure_def]
    have hset_meas :
        MeasurableSet
          {ω : W × (ChannelRealization K n × (Fin n → Fin K → ℂ)) |
            ∃ m : CoopMsgIdx K r,
              c_coop.dec m (fun m' ↦ ω.1 m'.1) (c_coop.rxSignal ω m.1.1) ω.2.1 ≠ ω.1 m} := by
      have heq :
          {ω : W × (ChannelRealization K n × (Fin n → Fin K → ℂ)) |
            ∃ m : CoopMsgIdx K r,
              c_coop.dec m (fun m' ↦ ω.1 m'.1) (c_coop.rxSignal ω m.1.1) ω.2.1 ≠ ω.1 m} =
            ⋃ (w : W) (m : CoopMsgIdx K r),
              ({w} : Set W) ×ˢ
                {ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) |
                  c_coop.dec m (fun m' ↦ w m'.1) (c_coop.rxSignal (w, ω_ch) m.1.1) ω_ch.1 ≠
                    w m} := by
        ext ⟨w0, ω_ch⟩
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
        constructor
        · rintro ⟨m, hm⟩; exact ⟨w0, m, rfl, hm⟩
        · rintro ⟨w, m, rfl, hm⟩; exact ⟨m, hm⟩
      rw [heq]
      refine MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun m ↦ ?_
      refine (measurableSet_singleton w).prod ?_
      have hrx_m : Measurable
          (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
            c_coop.rxSignal (w, ω_ch) m.1.1) := by
        have hsum :
            (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
                c_coop.rxSignal (w, ω_ch) m.1.1) =
              fun ω_ch t ↦
                (∑ k' : {k' : Fin K // k' ≠ m.1.1},
                  ω_ch.1 t ⟨(m.1.1, k'.1), k'.2.symm⟩ *
                    c_coop.enc k'.1 (fun m' ↦ w m'.1) ω_ch.1 t) + ω_ch.2 t m.1.1 := by
          ext ω_ch t
          simp [CoopBlockCode.rxSignal_apply, channelOutput_apply, CoopBlockCode.txSignal_apply]
        rw [hsum]
        refine Measurable.add (Measurable.of_eval fun t ↦ Finset.measurable_sum _ fun k' _ ↦
          Measurable.mul ?_ ?_) (by fun_prop)
        · fun_prop
        · exact ((measurable_pi_apply t).comp (c_coop.measurable_enc k'.1 _)).comp measurable_fst
      exact ((c_coop.measurable_dec m _).comp (hrx_m.prodMk measurable_fst))
        (measurableSet_singleton (w m)).compl
    rw [measureReal_uniform_prod ρ_w ν hset_meas]
    refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    refine measureReal_mono ?_
    rintro ω_ch ⟨m, hm⟩
    let v := ePart.symm (w, locAll)
    have hnot_mem : ∃ b : Fin B,
        code.dec m.1.1 (combinatorialFileEquiv K r B (⟨m.1.2, m.2.1⟩, b))
          (by rw [mem_combinatorialFileAssignment_iff, Equiv.symm_apply_apply]; exact m.2.2)
          (localIvas (combinatorialFileAssignment K r B) v m.1.1)
          (code.rxSignal (v, ω_ch) m.1.1) ω_ch.1 ≠
            v m.1.1 (combinatorialFileEquiv K r B (⟨m.1.2, m.2.1⟩, b)) := by
      by_contra hall
      push Not at hall
      apply hm
      dsimp only [c_coop]
      have heq_b :
          (fun b : Fin B ↦
            code.dec m.1.1 (combinatorialFileEquiv K r B (⟨m.1.2, m.2.1⟩, b))
              (by rw [mem_combinatorialFileAssignment_iff, Equiv.symm_apply_apply]; exact m.2.2)
              (shuffleLocOfCoop locAll m.1.1 (fun m' ↦ w m'.1))
              (c_coop.rxSignal (w, ω_ch) m.1.1) ω_ch.1) =
            fun b : Fin B ↦ (bundledBitsEquiv A B).symm (w m) b := by
        ext b i
        rw [hloc_match w m.1.1, hrx_eq w ω_ch m.1.1, hall b]
        have heq_v := combIvaPartitionEquiv_miss_eq v m b
        dsimp only [v] at heq_v ⊢
        rw [ePart.apply_symm_apply] at heq_v
        exact congrArg (fun f ↦ f i) heq_v.symm
      rw [heq_b]
      exact (bundledBitsEquiv A B).apply_symm_apply (w m)
    obtain ⟨b, hb⟩ := hnot_mem
    exact ⟨m.1.1, combinatorialFileEquiv K r B (⟨m.1.2, m.2.1⟩, b),
      by rw [mem_combinatorialFileAssignment_iff, Equiv.symm_apply_apply]; exact m.2.2, hb⟩

end Papers.arxiv_2601_11844
