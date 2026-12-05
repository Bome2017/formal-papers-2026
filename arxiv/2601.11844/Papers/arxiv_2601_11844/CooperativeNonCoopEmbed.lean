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

public import Papers.arxiv_2601_11844.CooperativeBlockEmbed

import Mathlib.Data.Fintype.BigOperators

/-!
# Embedding Non-Cooperative MapReduce Shuffle Codes into Non-Cooperative Sub-IVA Block Codes

Provides `exists_nonCoopSubIvaCode_of_shuffleCode`, converting any `NonCoopMapReduceShuffleCode`
(`B`-file bundles, `A_sub`-bit sub-IVAs) into a `NonCoopSubIvaCode` with uniform alphabet size
`2 ^ (B * A_sub)` at power budget `2 * K * P` and error probability at most `2 * ε`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

private def bundledSubBitsEquiv' (B A_sub : ℕ) :
    (Fin B → Fin A_sub → Bool) ≃ Fin (2 ^ (B * A_sub)) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, pow_mul]; ring)

private def subIvaPartitionEquiv (K r B A_sub : ℕ) :
    (Fin K → Fin (Nat.choose K r * B) → Fin (r * A_sub) → Bool) ≃
      (∀ _ : SubIvaIdx K r, Fin (2 ^ (B * A_sub))) ×
        (∀ _ : {p : Fin K × Fin (Nat.choose K r * B) //
          p.2 ∈ combinatorialFileAssignment K r B p.1}, Fin (r * A_sub) → Bool) where
  toFun v :=
    (fun a ↦ bundledSubBitsEquiv' B A_sub fun b ↦
        extractSubIvaSlice a.2.1 a.2.2.1
          (v a.1.1 (combinatorialFileEquiv K r B (⟨a.1.2.2, a.2.1⟩, b))),
     fun p ↦ v p.1.1 p.1.2)
  invFun wp k i :=
    if hk : i ∈ combinatorialFileAssignment K r B k then wp.2 ⟨(k, i), hk⟩
    else
      let pair := (combinatorialFileEquiv K r B).symm i
      have hnot : k ∉ pair.1.1 := fun h ↦ hk (mem_combinatorialFileAssignment_iff.mpr h)
      let eT : {t : Fin K // t ∈ pair.1.1} ≃ Fin r :=
        (pair.1.1.orderIsoOfFin (mem_rSubsets_iff.mp pair.1.2)).symm.toEquiv
      fun x ↦
        let idx := finProdFinEquiv.symm x
        let t := eT.symm idx.1
        let a : SubIvaIdx K r := ⟨(k, t.1, pair.1.1), pair.1.2, t.2, hnot⟩
        (bundledSubBitsEquiv' B A_sub).symm (wp.1 a) pair.2 idx.2
  left_inv v := by
    ext k i x
    dsimp only
    split_ifs with hk
    · rfl
    · have hred :
          ((fun x ↦
            (bundledSubBitsEquiv' B A_sub).symm
              ((bundledSubBitsEquiv' B A_sub) fun b ↦
                extractSubIvaSlice
                  ((combinatorialFileEquiv K r B).symm i).1.2
                  (by
                    let pair := (combinatorialFileEquiv K r B).symm i
                    let eT : {t : Fin K // t ∈ pair.1.1} ≃ Fin r :=
                      (pair.1.1.orderIsoOfFin (mem_rSubsets_iff.mp pair.1.2)).symm.toEquiv
                    exact (eT.symm (finProdFinEquiv.symm x).1).2)
                  (v k (combinatorialFileEquiv K r B
                    (⟨((combinatorialFileEquiv K r B).symm i).1.1,
                      ((combinatorialFileEquiv K r B).symm i).1.2⟩, b))))
              ((combinatorialFileEquiv K r B).symm i).2
              (finProdFinEquiv.symm x).2) x) = v k i x := by
        dsimp only
        rw [(bundledSubBitsEquiv' B A_sub).symm_apply_apply]
        rw [extractSubIvaSlice_apply]
        have hp_eq :
            combinatorialFileEquiv K r B
              (⟨((combinatorialFileEquiv K r B).symm i).1.1,
                ((combinatorialFileEquiv K r B).symm i).1.2⟩,
                ((combinatorialFileEquiv K r B).symm i).2) = i :=
          (combinatorialFileEquiv K r B).apply_symm_apply i
        rw [hp_eq]
        congr 1
        let eT : {t : Fin K // t ∈ ((combinatorialFileEquiv K r B).symm i).1.1} ≃ Fin r :=
          (((combinatorialFileEquiv K r B).symm i).1.1.orderIsoOfFin
            (mem_rSubsets_iff.mp ((combinatorialFileEquiv K r B).symm i).1.2)).symm.toEquiv
        have h1 : eT (eT.symm (finProdFinEquiv.symm x).1) = (finProdFinEquiv.symm x).1 :=
          eT.apply_symm_apply _
        exact (congrArg (fun u ↦ finProdFinEquiv (u, (finProdFinEquiv.symm x).2)) h1).trans
          (finProdFinEquiv.apply_symm_apply x)
      exact hred
  right_inv wp := by
    rcases wp with ⟨w, locAll⟩
    have hIso : ∀ {S T : Finset (Fin K)} (hS : S.card = r) (hT : T.card = r) (_hST : S = T)
        (x : {t : Fin K // t ∈ T}),
        ((S.orderIsoOfFin hS).symm.toEquiv.symm ((T.orderIsoOfFin hT).symm x)).1 = x.1 := by
      intro S T hS hT hST x
      subst hST
      exact congrArg Subtype.val ((S.orderIsoOfFin hS).symm.toEquiv.symm_apply_apply x)
    refine Prod.ext (funext fun a ↦ ?_) (funext fun p ↦ ?_)
    · dsimp only
      have heq : (fun b : Fin B ↦ extractSubIvaSlice a.2.1 a.2.2.1
          (if hk : combinatorialFileEquiv K r B (⟨a.1.2.2, a.2.1⟩, b) ∈
              combinatorialFileAssignment K r B a.1.1 then
            locAll ⟨(a.1.1, combinatorialFileEquiv K r B (⟨a.1.2.2, a.2.1⟩, b)), hk⟩
          else
            let pair := (combinatorialFileEquiv K r B).symm
              (combinatorialFileEquiv K r B (⟨a.1.2.2, a.2.1⟩, b))
            let hnot : a.1.1 ∉ pair.1.1 :=
              fun h ↦ hk (mem_combinatorialFileAssignment_iff.mpr h)
            let eT : {t : Fin K // t ∈ pair.1.1} ≃ Fin r :=
              (pair.1.1.orderIsoOfFin (mem_rSubsets_iff.mp pair.1.2)).symm.toEquiv
            fun x ↦
              let idx := finProdFinEquiv.symm x
              let t := eT.symm idx.1
              (bundledSubBitsEquiv' B A_sub).symm
                (w ⟨(a.1.1, t.1, pair.1.1), pair.1.2, t.2, hnot⟩) pair.2 idx.2)) =
          (bundledSubBitsEquiv' B A_sub).symm (w a) := by
        ext b j
        have hnb : combinatorialFileEquiv K r B (⟨a.1.2.2, a.2.1⟩, b) ∉
            combinatorialFileAssignment K r B a.1.1 := by
          rw [mem_combinatorialFileAssignment_iff, Equiv.symm_apply_apply]
          exact a.2.2.2
        rw [extractSubIvaSlice_apply]
        simp only [hnb, ↓reduceDIte]
        rw [finProdFinEquiv.symm_apply_apply]
        let pair := (combinatorialFileEquiv K r B).symm
          (combinatorialFileEquiv K r B (⟨a.1.2.2, a.2.1⟩, b))
        have hpair : pair = (⟨a.1.2.2, a.2.1⟩, b) :=
          (combinatorialFileEquiv K r B).symm_apply_apply _
        have hT_eq : pair.1.1 = a.1.2.2 := congrArg (fun q ↦ q.1.1) hpair
        have hb_eq : pair.2 = b := congrArg Prod.snd hpair
        let eT : {t : Fin K // t ∈ pair.1.1} ≃ Fin r :=
          (pair.1.1.orderIsoOfFin (mem_rSubsets_iff.mp pair.1.2)).symm.toEquiv
        let t := eT.symm ((a.1.2.2.orderIsoOfFin (mem_rSubsets_iff.mp a.2.1)).symm
          ⟨a.1.2.1, a.2.2.1⟩)
        have ht_eq : t.1 = a.1.2.1 := hIso _ _ hT_eq ⟨a.1.2.1, a.2.2.1⟩
        have hnot : a.1.1 ∉ pair.1.1 :=
          fun h ↦ hnb (mem_combinatorialFileAssignment_iff.mpr h)
        have ha_eq : (⟨(a.1.1, t.1, pair.1.1), pair.1.2, t.2, hnot⟩ : SubIvaIdx K r) = a :=
          Subtype.ext (Prod.ext rfl (Prod.ext ht_eq hT_eq))
        change (bundledSubBitsEquiv' B A_sub).symm
            (w ⟨(a.1.1, t.1, pair.1.1), pair.1.2, t.2, hnot⟩) pair.2 j =
          (bundledSubBitsEquiv' B A_sub).symm (w a) b j
        rw [ha_eq, hb_eq]
      exact (congrArg (bundledSubBitsEquiv' B A_sub) heq).trans
        ((bundledSubBitsEquiv' B A_sub).apply_symm_apply (w a))
    · dsimp only
      simp only [p.2, ↓reduceDIte]

private lemma subIvaPartitionEquiv_miss_eq {K r B A_sub : ℕ}
    (v : Fin K → Fin (Nat.choose K r * B) → Fin (r * A_sub) → Bool)
    (a : SubIvaIdx K r) (b : Fin B) :
    extractSubIvaSlice a.2.1 a.2.2.1
        (v a.1.1 (combinatorialFileEquiv K r B (⟨a.1.2.2, a.2.1⟩, b))) =
      (bundledSubBitsEquiv' B A_sub).symm ((subIvaPartitionEquiv K r B A_sub v).1 a) b := by
  have h :
      (subIvaPartitionEquiv K r B A_sub v).1 a =
        bundledSubBitsEquiv' B A_sub fun b' ↦
          extractSubIvaSlice a.2.1 a.2.2.1
            (v a.1.1 (combinatorialFileEquiv K r B (⟨a.1.2.2, a.2.1⟩, b'))) := by
    rfl
  rw [h, (bundledSubBitsEquiv' B A_sub).symm_apply_apply]

private lemma subIvaPartitionEquiv_loc_eq {K r B A_sub : ℕ}
    (v : Fin K → Fin (Nat.choose K r * B) → Fin (r * A_sub) → Bool)
    (p : {p : Fin K × Fin (Nat.choose K r * B) //
      p.2 ∈ combinatorialFileAssignment K r B p.1}) :
    (subIvaPartitionEquiv K r B A_sub v).2 p = v p.1.1 p.1.2 := by
  rfl

private def nonCoopShuffleLocOfSub {K r B A_sub : ℕ}
    (locAll : ∀ _ : {p : Fin K × Fin (Nat.choose K r * B) //
      p.2 ∈ combinatorialFileAssignment K r B p.1}, Fin (r * A_sub) → Bool)
    (k : Fin K)
    (loc : ∀ _ : {a' : SubIvaIdx K r // k ∈ a'.1.2.2}, Fin (2 ^ (B * A_sub))) :
    Fin K → {p : Fin (Nat.choose K r * B) // p ∈ combinatorialFileAssignment K r B k} →
      Fin (r * A_sub) → Bool :=
  fun q p ↦
    if hq : p.1 ∈ combinatorialFileAssignment K r B q then locAll ⟨(q, p.1), hq⟩
    else
      let pair := (combinatorialFileEquiv K r B).symm p.1
      have hTk : k ∈ pair.1.1 := (mem_combinatorialFileAssignment_iff).mp p.2
      have hq_not : q ∉ pair.1.1 := fun h ↦ hq ((mem_combinatorialFileAssignment_iff).mpr h)
      let eT : {t : Fin K // t ∈ pair.1.1} ≃ Fin r :=
        (pair.1.1.orderIsoOfFin (mem_rSubsets_iff.mp pair.1.2)).symm.toEquiv
      fun x ↦
        let idx := finProdFinEquiv.symm x
        let t := eT.symm idx.1
        let a' : SubIvaIdx K r := ⟨(q, t.1, pair.1.1), pair.1.2, t.2, hq_not⟩
        (bundledSubBitsEquiv' B A_sub).symm (loc ⟨a', hTk⟩) pair.2 idx.2

/-- Converts a `NonCoopMapReduceShuffleCode` (`B`-file bundles, `A_sub`-bit sub-IVAs) into a
`NonCoopSubIvaCode` with uniform alphabet size `2 ^ (B * A_sub)` at power budget `2 * K * P`
and error probability at most `2 * ε`. -/
lemma exists_nonCoopSubIvaCode_of_shuffleCode {K r B A_sub n : ℕ} (hK : 1 ≤ K)
    (code : NonCoopMapReduceShuffleCode K r B A_sub n) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {P : ℝ} (hP : 0 < P) (hcPow : (code.toMapReduceShuffleCode).SatisfiesPower μ P)
    {ε : ℝ} (hε : 0 < ε) (hcErr : (code.toMapReduceShuffleCode).errorProb μ < ε) :
    ∃ c_nc : NonCoopSubIvaCode K r n (fun _ ↦ 2 ^ (B * A_sub)),
      c_nc.SatisfiesPower (fun _ ↦ Nat.one_le_pow (B * A_sub) 2 (by norm_num)) μ
        (2 * (K : ℝ) * P) ∧
        c_nc.errorProb (fun _ ↦ Nat.one_le_pow (B * A_sub) 2 (by norm_num)) μ ≤ 2 * ε := by
  let hL : ∀ _ : SubIvaIdx K r, 1 ≤ 2 ^ (B * A_sub) :=
    fun _ ↦ Nat.one_le_pow (B * A_sub) 2 (by norm_num)
  let _ : IsProbabilityMeasure (channelFadingMeasure K n μ) :=
    isProbabilityMeasure_channelFadingMeasure K n
  let ν : Measure (ChannelRealization K n × (Fin n → Fin K → ℂ)) :=
    (channelFadingMeasure K n μ).prod (channelNoiseMeasure K n)
  let _ : IsProbabilityMeasure ν := inferInstance
  let W := ∀ a : SubIvaIdx K r, Fin (2 ^ (B * A_sub))
  let L_loc := ∀ _ : {p : Fin K × Fin (Nat.choose K r * B) //
    p.2 ∈ combinatorialFileAssignment K r B p.1}, Fin (r * A_sub) → Bool
  let V := Fin K → Fin (Nat.choose K r * B) → Fin (r * A_sub) → Bool
  let ePart := subIvaPartitionEquiv K r B A_sub
  let ρ_w := subIvaMsgMeasure (fun _ : SubIvaIdx K r ↦ 2 ^ (B * A_sub)) hL
  let ρ_loc := (PMF.uniformFintype L_loc).toMeasure
  let _ : IsProbabilityMeasure ρ_w := isProbabilityMeasure_subIvaMsgMeasure _ hL
  let _ : IsProbabilityMeasure ρ_loc := PMF.toMeasure.isProbabilityMeasure _
  let csh := code.toMapReduceShuffleCode
  have hcP := (csh.satisfiesPower_iff μ P).mp hcPow
  have hcP_int : ∀ (u : Fin K) (t : Fin n),
      Integrable (fun ω ↦ ‖csh.txSignal ω u t‖ ^ 2)
        ((ivaJointMeasure K (Nat.choose K r * B) (r * A_sub)).prod ν) := by
    intro u t
    rw [← shuffleSampleMeasure_def]
    exact hcP.2.1 u t
  have hint_full : ∀ (u : Fin K) (t : Fin n) (v : V),
      Integrable (fun ω_ch ↦ ‖csh.txSignal (v, ω_ch) u t‖ ^ 2) ν := by
    intro u t v
    have hm : ∀ v0 : V,
        AEStronglyMeasurable (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
          ‖csh.txSignal (v0, ω_ch) u t‖ ^ 2) ν := by
      intro v0
      have htx : Measurable (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
          csh.txSignal (v0, ω_ch) u t) := by
        have heq :
            (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
                csh.txSignal (v0, ω_ch) u t) =
              fun ω_ch ↦
                csh.enc u (localIvas (combinatorialFileAssignment K r B) v0 u) ω_ch.1 t := by
          ext ω_ch
          rw [MapReduceShuffleCode.txSignal_apply]
        rw [heq]
        exact ((measurable_pi_apply t).comp (csh.measurable_enc u _)).comp measurable_fst
      exact ((continuous_pow 2).comp continuous_norm).measurable.comp htx |>.aestronglyMeasurable
    exact (integrable_uniform_prod_iff (ivaJointMeasure K (Nat.choose K r * B) (r * A_sub))
      ivaJointMeasure_singleton_ne_zero ν (f := fun ω ↦ ‖csh.txSignal ω u t‖ ^ 2) hm).mp
      (hcP_int u t) v
  let E_u : Fin K → V → ℝ := fun u v ↦
    ∑ t : Fin n, ∫ ω_ch, ‖csh.txSignal (v, ω_ch) u t‖ ^ 2 ∂ν
  have hE_nn : ∀ u v, 0 ≤ E_u u v := fun u v ↦
    Finset.sum_nonneg fun t _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hE_sum_v : ∀ u : Fin K,
      (∑ v : V, (ivaJointMeasure K (Nat.choose K r * B) (r * A_sub)).real {v} * E_u u v) ≤
        (n : ℝ) * P := by
    intro u
    calc
      (∑ v : V, (ivaJointMeasure K (Nat.choose K r * B) (r * A_sub)).real {v} * E_u u v)
          = ∑ t : Fin n, ∑ v : V,
              (ivaJointMeasure K (Nat.choose K r * B) (r * A_sub)).real {v} *
                ∫ ω_ch, ‖csh.txSignal (v, ω_ch) u t‖ ^ 2 ∂ν := by
            simp_rw [E_u, Finset.mul_sum]
            exact Finset.sum_comm
      _ = ∑ t : Fin n, ∫ ω, ‖csh.txSignal ω u t‖ ^ 2
            ∂shuffleSampleMeasure K (Nat.choose K r * B) (r * A_sub) n μ := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [shuffleSampleMeasure_def]
            exact (integral_uniform_prod (ivaJointMeasure K (Nat.choose K r * B) (r * A_sub)) ν
              (hcP_int u t)).symm
      _ ≤ (n : ℝ) * P := hcP.2.2 u
  let errSet : V → Set (ChannelRealization K n × (Fin n → Fin K → ℂ)) := fun v ↦
    {ω_ch | ∃ (k : Fin K) (p : Fin (Nat.choose K r * B))
      (hp : p ∉ combinatorialFileAssignment K r B k),
      csh.dec k p hp (localIvas (combinatorialFileAssignment K r B) v k)
        (csh.rxSignal (v, ω_ch) k) ω_ch.1 ≠ v k p}
  have herrSet_meas : ∀ v : V, MeasurableSet (errSet v) := by
    intro v
    have hset_eq :
        errSet v = ⋃ (k : Fin K) (p : Fin (Nat.choose K r * B))
            (hp : p ∉ combinatorialFileAssignment K r B k),
          {ω_ch | csh.dec k p hp (localIvas (combinatorialFileAssignment K r B) v k)
            (csh.rxSignal (v, ω_ch) k) ω_ch.1 ≠ v k p} := by
      ext ω_ch; simp [errSet]
    rw [hset_eq]
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun p ↦
      MeasurableSet.iUnion fun hp ↦ ?_
    have hrx : Measurable (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
        csh.rxSignal (v, ω_ch) k) := by
      have hsum :
          (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
              csh.rxSignal (v, ω_ch) k) =
            fun ω_ch t ↦
              (∑ k' : {k' : Fin K // k' ≠ k},
                ω_ch.1 t ⟨(k, k'.1), k'.2.symm⟩ *
                  csh.enc k'.1 (localIvas (combinatorialFileAssignment K r B) v k'.1) ω_ch.1 t) +
                ω_ch.2 t k := by
        ext ω_ch t
        simp [MapReduceShuffleCode.rxSignal_apply, channelOutput_apply,
          MapReduceShuffleCode.txSignal_apply]
      rw [hsum]
      refine Measurable.add (Measurable.of_eval fun t ↦ Finset.measurable_sum _ fun k' _ ↦
        Measurable.mul ?_ ?_) (by fun_prop)
      · fun_prop
      · exact ((measurable_pi_apply t).comp (csh.measurable_enc k'.1 _)).comp measurable_fst
    exact ((csh.measurable_dec k p hp _).comp (hrx.prodMk measurable_fst))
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
      (∑ v : V, (ivaJointMeasure K (Nat.choose K r * B) (r * A_sub)).real {v} * err v) =
        csh.errorProb μ := by
    rw [csh.errorProb_def, shuffleSampleMeasure_def]
    exact (measureReal_uniform_prod (ivaJointMeasure K (Nat.choose K r * B) (r * A_sub)) ν
      herrSet_full_meas).symm
  have hpart_meas :
      (ivaJointMeasure K (Nat.choose K r * B) (r * A_sub)).map ePart = ρ_w.prod ρ_loc := by
    have hsing : ∀ wp : W × L_loc,
        ((ivaJointMeasure K (Nat.choose K r * B) (r * A_sub)).map ePart) {wp} =
          (ρ_w.prod ρ_loc) {wp} := by
      intro ⟨w, locAll⟩
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
      have hpre : ePart ⁻¹' ({(w, locAll)} : Set _) = {ePart.symm (w, locAll)} := by
        ext v
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ePart.eq_symm_apply.symm
      rw [hpre, ivaJointMeasure_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod]
      have hw_meas : ρ_w {w} = (Fintype.card W : ℝ≥0∞)⁻¹ := by
        dsimp only [ρ_w]
        rw [subIvaMsgMeasure_def]
        have hs : ({w} : Set W) = Set.univ.pi fun a ↦ ({w a} : Set _) := by
          ext x
          rw [Set.mem_singleton_iff, Set.mem_univ_pi]
          exact ⟨fun h a ↦ h ▸ rfl, fun h ↦ funext h⟩
        rw [hs, Measure.pi_pi]
        have ht : ∀ a : SubIvaIdx K r,
            (@PMF.uniformFintype (Fin (2 ^ (B * A_sub))) inferInstance
              ⟨⟨0, hL a⟩⟩).toMeasure {w a} = ((2 ^ (B * A_sub) : ℕ) : ℝ≥0∞)⁻¹ := by
          intro a
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
            PMF.uniformFintype_apply, Fintype.card_fin]
        have hprod1 :
            (∏ a : SubIvaIdx K r,
                (@PMF.uniformFintype (Fin (2 ^ (B * A_sub))) inferInstance
                  ⟨⟨0, hL a⟩⟩).toMeasure {w a}) =
              ((2 ^ (B * A_sub) : ℕ) : ℝ≥0∞)⁻¹ ^ Fintype.card (SubIvaIdx K r) := by
          rw [Finset.prod_congr rfl (fun a _ ↦ ht a), Finset.prod_const, Finset.card_univ]
        have hcard_eq :
            Fintype.card (∀ _ : SubIvaIdx K r, Fin (2 ^ (B * A_sub))) =
              (2 ^ (B * A_sub)) ^ Fintype.card (SubIvaIdx K r) := by
          simp [Fintype.card_pi, Fintype.card_fin]
        rw [hprod1, hcard_eq, ← ENNReal.inv_pow]
        push_cast
        rfl
      have hloc_meas : ρ_loc {locAll} = (Fintype.card L_loc : ℝ≥0∞)⁻¹ := by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply]
      rw [hw_meas, hloc_meas]
      have hcard_eq : Fintype.card V = Fintype.card W * Fintype.card L_loc := by
        rw [Fintype.card_congr ePart, Fintype.card_prod]
      rw [hcard_eq, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
          (Or.inr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))]
    ext s _
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
    exact Finset.sum_congr rfl fun wp _ ↦ hsing wp
  let avgE : Fin K → L_loc → ℝ := fun u locAll ↦
    ∑ w : W, ρ_w.real {w} * E_u u (ePart.symm (w, locAll))
  let avgErr : L_loc → ℝ := fun locAll ↦
    ∑ w : W, ρ_w.real {w} * err (ePart.symm (w, locAll))
  have hsing_mul : ∀ (w : W) (locAll : L_loc),
      (ivaJointMeasure K (Nat.choose K r * B) (r * A_sub)).real {ePart.symm (w, locAll)} =
        ρ_w.real {w} * ρ_loc.real {locAll} := by
    intro w locAll
    have hmap := congrArg (fun ρ ↦ ρ.real {(w, locAll)}) hpart_meas
    have hlhs :
        ((ivaJointMeasure K (Nat.choose K r * B) (r * A_sub)).map ePart).real {(w, locAll)} =
          (ivaJointMeasure K (Nat.choose K r * B) (r * A_sub)).real {ePart.symm (w, locAll)} := by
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
    let fE : V → ℝ := fun v ↦
      (ivaJointMeasure K (Nat.choose K r * B) (r * A_sub)).real {v} * E_u u v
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
      (∑ locAll : L_loc, ρ_loc.real {locAll} * avgErr locAll) = csh.errorProb μ := by
    let fErr : V → ℝ := fun v ↦
      (ivaJointMeasure K (Nat.choose K r * B) (r * A_sub)).real {v} * err v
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
      _ = csh.errorProb μ := herr_sum_v
  have hloc_ex := exists_good_markov_witness hK ρ_loc hP hε avgE avgErr
    (fun u locAll ↦ Finset.sum_nonneg fun w _ ↦ mul_nonneg measureReal_nonneg (hE_nn u _))
    (fun locAll ↦ Finset.sum_nonneg fun w _ ↦ mul_nonneg measureReal_nonneg (herr_nn _))
    (fun hn u locAll ↦ by subst hn; simp [E_u, avgE])
    havgE_sum (havgErr_sum.trans_lt hcErr)
  obtain ⟨locAll, hE_loc, hErr_loc⟩ := hloc_ex
  let c_nc : NonCoopSubIvaCode K r n (fun _ ↦ 2 ^ (B * A_sub)) :=
    { enc := fun t own H ↦
        code.enc t (fun a b ↦ (bundledSubBitsEquiv' B A_sub).symm (own a) b) H
      measurable_enc := fun t _ ↦ code.measurable_enc t _
      dec := fun a loc Y H ↦
        bundledSubBitsEquiv' B A_sub fun b ↦
          let p := combinatorialFileEquiv K r B (⟨a.1.2.2, a.2.1⟩, b)
          have hp : p ∉ combinatorialFileAssignment K r B a.1.1 := by
            rw [mem_combinatorialFileAssignment_iff, Equiv.symm_apply_apply]
            exact a.2.2.2
          extractSubIvaSlice a.2.1 a.2.2.1
            (code.dec a.1.1 p hp (nonCoopShuffleLocOfSub locAll a.1.1 loc) Y H)
      measurable_dec := fun a loc ↦ by
        let fdec : (Fin n → ℂ) × ChannelRealization K n → Fin B → Fin A_sub → Bool :=
          fun q b ↦
            let p := combinatorialFileEquiv K r B (⟨a.1.2.2, a.2.1⟩, b)
            have hp : p ∉ combinatorialFileAssignment K r B a.1.1 := by
              rw [mem_combinatorialFileAssignment_iff, Equiv.symm_apply_apply]
              exact a.2.2.2
            extractSubIvaSlice a.2.1 a.2.2.1
              (code.dec a.1.1 p hp (nonCoopShuffleLocOfSub locAll a.1.1 loc) q.1 q.2)
        change Measurable (bundledSubBitsEquiv' B A_sub ∘ fdec)
        refine Measurable.of_discrete.comp (Measurable.of_eval fun b ↦ ?_)
        exact Measurable.of_discrete.comp
          (code.measurable_dec a.1.1 _ _ (nonCoopShuffleLocOfSub locAll a.1.1 loc)) }
  have hloc_match : ∀ (w : W) (k : Fin K),
      nonCoopShuffleLocOfSub locAll k (fun a ↦ w a.1) =
        localIvas (combinatorialFileAssignment K r B) (ePart.symm (w, locAll)) k := by
    intro w k
    ext q p x
    rw [localIvas_apply]
    dsimp only [nonCoopShuffleLocOfSub]
    split_ifs with hq
    · have heq := subIvaPartitionEquiv_loc_eq (ePart.symm (w, locAll)) ⟨(q, p.1), hq⟩
      rw [ePart.apply_symm_apply] at heq
      exact congrArg (fun f ↦ f x) heq
    · let pair := (combinatorialFileEquiv K r B).symm p.1
      have hq_not : q ∉ pair.1.1 := fun h ↦ hq ((mem_combinatorialFileAssignment_iff).mpr h)
      let eT : {t : Fin K // t ∈ pair.1.1} ≃ Fin r :=
        (pair.1.1.orderIsoOfFin (mem_rSubsets_iff.mp pair.1.2)).symm.toEquiv
      let idx := finProdFinEquiv.symm x
      let t := eT.symm idx.1
      let a' : SubIvaIdx K r := ⟨(q, t.1, pair.1.1), pair.1.2, t.2, hq_not⟩
      have heq := subIvaPartitionEquiv_miss_eq (ePart.symm (w, locAll)) a' pair.2
      rw [ePart.apply_symm_apply] at heq
      have hp_eq : combinatorialFileEquiv K r B (⟨a'.1.2.2, a'.2.1⟩, pair.2) = p.1 :=
        (combinatorialFileEquiv K r B).apply_symm_apply p.1
      rw [hp_eq] at heq
      have hx_eq := congrArg (fun f ↦ f idx.2) heq.symm
      rw [extractSubIvaSlice_apply] at hx_eq
      have heT_idx :
          ((pair.1.1.orderIsoOfFin (mem_rSubsets_iff.mp pair.1.2)).symm ⟨t.1, t.2⟩) = idx.1 :=
        eT.apply_symm_apply idx.1
      have hfin_eq : finProdFinEquiv
          (((pair.1.1.orderIsoOfFin (mem_rSubsets_iff.mp pair.1.2)).symm ⟨t.1, t.2⟩), idx.2) =
          x := by
        rw [heT_idx]
        exact finProdFinEquiv.apply_symm_apply x
      rw [hfin_eq] at hx_eq
      exact hx_eq
  have htx_eq : ∀ (w : W)
      (ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ)) (t : Fin K),
      c_nc.txSignal (w, ω_ch) t = csh.txSignal (ePart.symm (w, locAll), ω_ch) t := by
    intro w ω_ch t
    rw [NonCoopSubIvaCode.txSignal_apply, MapReduceShuffleCode.txSignal_apply]
    dsimp only [c_nc, csh]
    rw [NonCoopMapReduceShuffleCode.toMapReduceShuffleCode_enc]
    congr 1
    funext a b
    dsimp only
    rw [localIvas_apply]
    have heq := subIvaPartitionEquiv_miss_eq (ePart.symm (w, locAll)) a.1 b
    rw [ePart.apply_symm_apply] at heq
    rw [← heq]
    ext j
    rw [extractSubIvaSlice_apply, extractSubIvaSlice_apply]
    have ht_mem : t ∈ a.1.1.2.2 :=
      Eq.subst (motive := fun x ↦ x ∈ a.1.1.2.2) a.2 a.1.2.2.1
    have ht_eq :
        ((a.1.1.2.2.orderIsoOfFin (mem_rSubsets_iff.mp a.1.2.1)).symm ⟨t, ht_mem⟩) =
          ((a.1.1.2.2.orderIsoOfFin (mem_rSubsets_iff.mp a.1.2.1)).symm
            ⟨a.1.1.2.1, a.1.2.2.1⟩) :=
      congrArg (a.1.1.2.2.orderIsoOfFin (mem_rSubsets_iff.mp a.1.2.1)).symm
        (Subtype.ext a.2.symm)
    rw [ht_eq]
  have hrx_eq : ∀ (w : W)
      (ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ)) (k : Fin K),
      c_nc.rxSignal (w, ω_ch) k = csh.rxSignal (ePart.symm (w, locAll), ω_ch) k := by
    intro w ω_ch k
    rw [NonCoopSubIvaCode.rxSignal_apply, MapReduceShuffleCode.rxSignal_apply]
    ext t
    rw [channelOutput_apply, channelOutput_apply]
    congr 1
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [htx_eq w ω_ch k'.1]
  refine ⟨c_nc, ?_, ?_⟩
  · rw [NonCoopSubIvaCode.satisfiesPower_iff]
    have hsing_w_ne : ∀ w : W, ρ_w {w} ≠ 0 := by
      intro w
      have hr : ρ_w.real {w} = (Fintype.card W : ℝ)⁻¹ := by
        dsimp only [ρ_w]
        rw [Measure.real, subIvaMsgMeasure_def]
        have hs : ({w} : Set W) = Set.univ.pi fun a ↦ ({w a} : Set _) := by
          ext x
          rw [Set.mem_singleton_iff, Set.mem_univ_pi]
          exact ⟨fun h a ↦ h ▸ rfl, fun h ↦ funext h⟩
        rw [hs, Measure.pi_pi]
        have ht : ∀ a : SubIvaIdx K r,
            (@PMF.uniformFintype (Fin (2 ^ (B * A_sub))) inferInstance
              ⟨⟨0, hL a⟩⟩).toMeasure {w a} = ((2 ^ (B * A_sub) : ℕ) : ℝ≥0∞)⁻¹ := by
          intro a
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
            PMF.uniformFintype_apply, Fintype.card_fin]
        have hprod1 :
            (∏ a : SubIvaIdx K r,
                (@PMF.uniformFintype (Fin (2 ^ (B * A_sub))) inferInstance
                  ⟨⟨0, hL a⟩⟩).toMeasure {w a}) =
              ((2 ^ (B * A_sub) : ℕ) : ℝ≥0∞)⁻¹ ^ Fintype.card (SubIvaIdx K r) := by
          rw [Finset.prod_congr rfl (fun a _ ↦ ht a), Finset.prod_const, Finset.card_univ]
        have hcardW : Fintype.card W = (2 ^ (B * A_sub)) ^ Fintype.card (SubIvaIdx K r) := by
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
        Integrable (fun ω_ch ↦ ‖c_nc.txSignal (w, ω_ch) u t‖ ^ 2) ν := by
      intro u t w
      have hfun : (fun ω_ch ↦ ‖c_nc.txSignal (w, ω_ch) u t‖ ^ 2) =
          fun ω_ch ↦ ‖csh.txSignal (ePart.symm (w, locAll), ω_ch) u t‖ ^ 2 := by
        ext ω_ch
        exact congrArg (fun z : Fin n → ℂ ↦ ‖z t‖ ^ 2) (htx_eq w ω_ch u)
      rw [hfun]
      exact hint_full u t (ePart.symm (w, locAll))
    refine ⟨by positivity, fun u t ↦ ?_, fun u ↦ ?_⟩
    · rw [nonCoopSampleMeasure_def]
      exact (integrable_uniform_prod_iff ρ_w hsing_w_ne ν
        (f := fun ω ↦ ‖c_nc.txSignal ω u t‖ ^ 2)
        fun w ↦ (hint_c u t w).aestronglyMeasurable).mpr (hint_c u t)
    · have hsum_u :
          (∑ t : Fin n, ∫ ω, ‖c_nc.txSignal ω u t‖ ^ 2 ∂nonCoopSampleMeasure n _ hL μ) =
            avgE u locAll := by
        calc
          (∑ t : Fin n, ∫ ω, ‖c_nc.txSignal ω u t‖ ^ 2 ∂nonCoopSampleMeasure n _ hL μ)
              = ∑ t : Fin n, ∑ w : W, ρ_w.real {w} *
                  ∫ ω_ch, ‖c_nc.txSignal (w, ω_ch) u t‖ ^ 2 ∂ν := by
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                rw [nonCoopSampleMeasure_def]
                exact integral_uniform_prod ρ_w ν
                  ((integrable_uniform_prod_iff ρ_w hsing_w_ne ν
                    (f := fun ω ↦ ‖c_nc.txSignal ω u t‖ ^ 2)
                    fun w ↦ (hint_c u t w).aestronglyMeasurable).mpr (hint_c u t))
          _ = ∑ w : W, ρ_w.real {w} *
                ∑ t : Fin n, ∫ ω_ch, ‖c_nc.txSignal (w, ω_ch) u t‖ ^ 2 ∂ν := by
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
    rw [c_nc.errorProb_def, nonCoopSampleMeasure_def]
    have hset_meas :
        MeasurableSet
          {ω : W × (ChannelRealization K n × (Fin n → Fin K → ℂ)) |
            ∃ a : SubIvaIdx K r,
              c_nc.dec a (fun a' ↦ ω.1 a'.1) (c_nc.rxSignal ω a.1.1) ω.2.1 ≠ ω.1 a} := by
      have heq :
          {ω : W × (ChannelRealization K n × (Fin n → Fin K → ℂ)) |
            ∃ a : SubIvaIdx K r,
              c_nc.dec a (fun a' ↦ ω.1 a'.1) (c_nc.rxSignal ω a.1.1) ω.2.1 ≠ ω.1 a} =
            ⋃ (w : W) (a : SubIvaIdx K r),
              ({w} : Set W) ×ˢ
                {ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) |
                  c_nc.dec a (fun a' ↦ w a'.1) (c_nc.rxSignal (w, ω_ch) a.1.1) ω_ch.1 ≠
                    w a} := by
        ext ⟨w0, ω_ch⟩
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
        constructor
        · rintro ⟨a, ha⟩; exact ⟨w0, a, rfl, ha⟩
        · rintro ⟨w, a, rfl, ha⟩; exact ⟨a, ha⟩
      rw [heq]
      refine MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun a ↦ ?_
      refine (measurableSet_singleton w).prod ?_
      have hrx_m : Measurable
          (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
            c_nc.rxSignal (w, ω_ch) a.1.1) := by
        have hsum :
            (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
                c_nc.rxSignal (w, ω_ch) a.1.1) =
              fun ω_ch t ↦
                (∑ k' : {k' : Fin K // k' ≠ a.1.1},
                  ω_ch.1 t ⟨(a.1.1, k'.1), k'.2.symm⟩ *
                    c_nc.enc k'.1 (fun a' ↦ w a'.1) ω_ch.1 t) + ω_ch.2 t a.1.1 := by
          ext ω_ch t
          simp [NonCoopSubIvaCode.rxSignal_apply, channelOutput_apply,
            NonCoopSubIvaCode.txSignal_apply]
        rw [hsum]
        refine Measurable.add (Measurable.of_eval fun t ↦ Finset.measurable_sum _ fun k' _ ↦
          Measurable.mul ?_ ?_) (by fun_prop)
        · fun_prop
        · exact ((measurable_pi_apply t).comp (c_nc.measurable_enc k'.1 _)).comp measurable_fst
      exact ((c_nc.measurable_dec a _).comp (hrx_m.prodMk measurable_fst))
        (measurableSet_singleton (w a)).compl
    rw [measureReal_uniform_prod ρ_w ν hset_meas]
    refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    refine measureReal_mono ?_
    rintro ω_ch ⟨a, ha⟩
    let v := ePart.symm (w, locAll)
    have hnot_mem : ∃ b : Fin B,
        csh.dec a.1.1 (combinatorialFileEquiv K r B (⟨a.1.2.2, a.2.1⟩, b))
          (by rw [mem_combinatorialFileAssignment_iff, Equiv.symm_apply_apply]; exact a.2.2.2)
          (localIvas (combinatorialFileAssignment K r B) v a.1.1)
          (csh.rxSignal (v, ω_ch) a.1.1) ω_ch.1 ≠
            v a.1.1 (combinatorialFileEquiv K r B (⟨a.1.2.2, a.2.1⟩, b)) := by
      by_contra hall
      push Not at hall
      apply ha
      dsimp only [c_nc]
      have heq_b :
          (fun b : Fin B ↦
            extractSubIvaSlice a.2.1 a.2.2.1
              (code.dec a.1.1 (combinatorialFileEquiv K r B (⟨a.1.2.2, a.2.1⟩, b))
                (by rw [mem_combinatorialFileAssignment_iff, Equiv.symm_apply_apply]; exact a.2.2.2)
                (nonCoopShuffleLocOfSub locAll a.1.1 (fun a' ↦ w a'.1))
                (c_nc.rxSignal (w, ω_ch) a.1.1) ω_ch.1)) =
            fun b : Fin B ↦ (bundledSubBitsEquiv' B A_sub).symm (w a) b := by
        ext b j
        have hb := hall b
        dsimp only [csh, v] at hb ⊢
        rw [NonCoopMapReduceShuffleCode.toMapReduceShuffleCode_dec] at hb
        rw [hloc_match w a.1.1, hrx_eq w ω_ch a.1.1]
        dsimp only [csh] at hb ⊢
        rw [hb]
        have heq_v := subIvaPartitionEquiv_miss_eq v a b
        dsimp only [v] at heq_v ⊢
        rw [ePart.apply_symm_apply] at heq_v
        exact congrArg (fun f ↦ f j) heq_v
      rw [heq_b]
      exact (bundledSubBitsEquiv' B A_sub).apply_symm_apply (w a)
    obtain ⟨b, hb⟩ := hnot_mem
    exact ⟨a.1.1, combinatorialFileEquiv K r B (⟨a.1.2.2, a.2.1⟩, b),
      by rw [mem_combinatorialFileAssignment_iff, Equiv.symm_apply_apply]; exact a.2.2.2, hb⟩

end Papers.arxiv_2601_11844
