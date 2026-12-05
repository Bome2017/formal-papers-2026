module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Ayush Basu,
   Christian Reiher, Vojtěch Rödl, Giovanne Santos, Mathias Schacht, "Canonical Ramsey theorem
   for graphs with clean intersections", arXiv:2606.16955, https://arxiv.org/abs/2606.16955.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16955.ExtensionsDistanceHelpers

/-!
# Disjoint-Attachment Extensions of Conform Systems

Preservation of `n`-conformity under adding a single copy `φ'` whose intersection with a
covering `n`-conform system `(B, ℬ)` is partitioned into two vertex-disjoint cliques `S₁, S₂`
satisfying the paper's distance hypotheses:

* `isConform_extend_ve` (`lem:extend-family-ve`): an edge `ab` and a disjoint vertex `y`.
* `isConform_extend_2m` (`lem:extend-family-2m`): two disjoint edges `ab` and `xy`.
-/

@[expose] public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

private lemma min_eoddGirth_sub_one_add_one {W : Type*} (F : SimpleGraph W) (n : ℕ) :
    min (F.eoddGirth - 1) ((2 * n : ℕ) : ℕ∞) + 1 =
      min F.eoddGirth ((2 * n + 1 : ℕ) : ℕ∞) := by
  by_cases htop : F.eoddGirth = ⊤
  · simp [htop]
  · obtain ⟨g, hg⟩ : ∃ g : ℕ, (g : ℕ∞) = F.eoddGirth :=
      ⟨F.eoddGirth.toNat, ENat.natCast_toNat htop⟩
    have h3 : 3 ≤ g := ENat.natCast_le_natCast.mp (by rw [hg]; exact F.three_le_eoddGirth)
    obtain ⟨g', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
    rw [← hg]
    have hsub : ((g'.succ : ℕ) : ℕ∞) - 1 = (g' : ℕ∞) := by
      rw [Nat.succ_eq_add_one, ← Nat.cast_one (R := ℕ∞), ← ENat.natCast_sub]
      simp
    rw [hsub]
    rcases le_total g' (2 * n) with hle | hle
    · rw [min_eq_left (ENat.natCast_le_natCast.mpr hle),
        min_eq_left (ENat.natCast_le_natCast.mpr (by omega : g'.succ ≤ 2 * n + 1))]
      norm_cast
    · rw [min_eq_right (ENat.natCast_le_natCast.mpr hle),
        min_eq_right (ENat.natCast_le_natCast.mpr (by omega : 2 * n + 1 ≤ g'.succ))]
      norm_cast

private lemma disjoint_odd_cycle_same_side {W V : Type*} [LinearOrder V]
    {B F' : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W} {n : ℕ}
    (hodd_B : min F.eoddGirth ((2 * n + 1 : ℕ) : ℕ∞) ≤ B.coe.eoddGirth)
    {S : Set V}
    (hS_adj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → B.Adj u v ∧ F'.Adj u v)
    {m : ℕ}
    (ih : ∀ m' < m, ∀ (a : (B ⊔ F').verts) (w : (B ⊔ F').coe.Walk a a),
      w.length = m' → Odd w.length → min F.eoddGirth ((2 * n + 1 : ℕ) : ℕ∞) ≤ m')
    {u₀ x y' : (B ⊔ F').verts}
    (hx : x.1 ∈ S) (hy' : y'.1 ∈ S) (hxB : x.1 ∈ B.verts) (hy'B : y'.1 ∈ B.verts)
    {pL : (B ⊔ F').coe.Walk u₀ x} {mid : (B ⊔ F').coe.Walk x y'}
    {pR : (B ⊔ F').coe.Walk y' u₀}
    (hpL_darts : ∀ d ∈ pL.darts, B.Adj d.fst.1 d.snd.1)
    (hpR_darts : ∀ d ∈ pR.darts, B.Adj d.fst.1 d.snd.1)
    (hpL_pos : 1 ≤ pL.length) (hpR_pos : 1 ≤ pR.length)
    (hlen_sum : pL.length + mid.length + pR.length = m) (hodd : Odd m) :
    min F.eoddGirth ((2 * n + 1 : ℕ) : ℕ∞) ≤ m := by
  by_cases hxy : x = y'
  · by_cases hmid_odd : Odd mid.length
    · let mid' : (B ⊔ F').coe.Walk x x := mid.copy rfl hxy.symm
      have hmid'_len : mid'.length = mid.length := Walk.length_copy mid _ _
      have hmid'_lt : mid'.length < m := by omega
      have hmid'_odd : Odd mid'.length := hmid'_len ▸ hmid_odd
      exact (ih mid'.length hmid'_lt x mid' rfl hmid'_odd).trans
        (ENat.natCast_le_natCast.mpr hmid'_lt.le)
    · rw [Nat.not_odd_iff_even] at hmid_odd
      let p_outer := pR.append pL
      have houter_odd : Odd p_outer.length := by
        rw [Nat.odd_iff]
        have hm_odd := Nat.odd_iff.mp hodd
        have he := Nat.even_iff.mp hmid_odd
        simp only [p_outer, Walk.length_append]
        omega
      have houter_darts : ∀ d ∈ p_outer.darts, B.Adj d.fst.1 d.snd.1 := by
        intro d hd
        rw [Walk.darts_append, List.mem_append] at hd
        exact hd.elim (hpR_darts d) (hpL_darts d)
      obtain ⟨q_B, hq_Blen, _⟩ := walkPullSubgraph p_outer hy'B hxB houter_darts
      let q_B' : B.coe.Walk ⟨y'.1, hy'B⟩ ⟨y'.1, hy'B⟩ :=
        q_B.copy rfl (Subtype.ext (congrArg (fun z : (B ⊔ F').verts => z.1) hxy))
      have hq'_odd : Odd q_B'.length := by simpa [q_B', hq_Blen] using houter_odd
      have hq'_le : q_B'.length ≤ m := by
        simp only [q_B', Walk.length_copy, hq_Blen, p_outer, Walk.length_append]
        omega
      exact hodd_B.trans ((Walk.eoddGirth_le_length_of_odd hq'_odd).trans
        (ENat.natCast_le_natCast.mpr hq'_le))
  · have hB_xy : B.Adj x.1 y'.1 :=
      (hS_adj x.1 hx y'.1 hy' (fun h => hxy (Subtype.ext h))).1
    let e_xy : (B ⊔ F').coe.Adj x y' := Or.inl hB_xy
    by_cases hmid_odd : Odd mid.length
    · have hmid_pos : 1 ≤ mid.length :=
        Nat.pos_of_ne_zero fun h => by simp [h] at hmid_odd
      let w' := e_xy.toWalk.append (pR.append pL)
      have hw'_odd : Odd w'.length := by
        rw [Nat.odd_iff]
        have hm_odd := Nat.odd_iff.mp hodd
        have hmo := Nat.odd_iff.mp hmid_odd
        simp only [w', Walk.length_append, SimpleGraph.Adj.length_toWalk]
        omega
      have hw'_darts : ∀ d ∈ w'.darts, B.Adj d.fst.1 d.snd.1 := by
        intro d hd
        rw [Walk.darts_append, List.mem_append] at hd
        rcases hd with hd1 | hd2
        · simp only [SimpleGraph.Adj.toWalk, Walk.darts_cons, Walk.darts_nil,
            List.mem_singleton] at hd1
          rw [hd1]
          exact hB_xy
        · rw [Walk.darts_append, List.mem_append] at hd2
          exact hd2.elim (hpR_darts d) (hpL_darts d)
      obtain ⟨q_B, hq_Blen, _⟩ := walkPullSubgraph w' hxB hxB hw'_darts
      have hq_odd : Odd q_B.length := hq_Blen ▸ hw'_odd
      have hq_le : q_B.length ≤ m := by
        simp only [hq_Blen, w', Walk.length_append, SimpleGraph.Adj.length_toWalk]
        omega
      exact hodd_B.trans ((Walk.eoddGirth_le_length_of_odd hq_odd).trans
        (ENat.natCast_le_natCast.mpr hq_le))
    · rw [Nat.not_odd_iff_even] at hmid_odd
      have hmid_ge2 : 2 ≤ mid.length := by
        obtain ⟨k, hk⟩ := hmid_odd
        cases mid with
        | nil => exact (hxy rfl).elim
        | cons _ _ => simp only [Walk.length_cons] at hk ⊢; omega
      let w' := mid.concat e_xy.symm
      have hw'_odd : Odd w'.length := by
        simpa [w', Walk.length_concat] using hmid_odd.add_one
      have hw'_lt : w'.length < m := by
        simp only [w', Walk.length_concat]
        omega
      exact (ih w'.length hw'_lt x w' rfl hw'_odd).trans
        (ENat.natCast_le_natCast.mpr hw'_lt.le)

private theorem isConform_extend_disjoint {W V : Type*} [LinearOrder W] [LinearOrder V]
    {B : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {ℬ : Set (W ↪o V)} {φ' : W ↪o V} {n : ℕ}
    [Finite W] [Finite B.verts]
    (hB : ∀ φ ∈ ℬ, IsIndCopyIn B F φ)
    (hconf : IsConform F B.coe (copySet B F ℬ) n)
    (hcover : ∀ w ∈ B.verts, ∃ φ ∈ ℬ, w ∈ Set.range φ)
    {S₁ S₂ : Set V} (hdisj : Disjoint S₁ S₂)
    (hinter : Set.range φ' ∩ B.verts = S₁ ∪ S₂)
    (hS₁_adj : ∀ u ∈ S₁, ∀ v ∈ S₁, u ≠ v → B.Adj u v ∧ (copySubgraph F φ').Adj u v)
    (hS₂_adj : ∀ u ∈ S₂, ∀ v ∈ S₂, u ≠ v → B.Adj u v ∧ (copySubgraph F φ').Adj u v)
    (hS₁_clean : HasCleanIntersection (B ⊔ copySubgraph F φ').spanningCoe S₁ S₁)
    (hS₂_clean : HasCleanIntersection (B ⊔ copySubgraph F φ').spanningCoe S₂ S₂)
    (hdist : ∀ φ ∈ ℬ,
      max (3 : ℕ∞) (max (min (F.eoddGirth - 1) ((2 * n : ℕ) : ℕ∞)) ((n + 1 : ℕ) : ℕ∞)) ≤
        subgraphEdistSet B S₁ (Set.range φ) + subgraphEdistSet B S₂ (Set.range φ)) :
    (∀ φ ∈ insert φ' ℬ, IsIndCopyIn (B ⊔ copySubgraph F φ') F φ) ∧
      IsConform F (B ⊔ copySubgraph F φ').coe
        (copySet (B ⊔ copySubgraph F φ') F (insert φ' ℬ)) n := by
  classical
  let F' := copySubgraph F φ'
  have hS₁_sub : S₁ ⊆ F'.verts ∩ B.verts := fun u hu => hinter ▸ Or.inl hu
  have hS₂_sub : S₂ ⊆ F'.verts ∩ B.verts := fun u hu => hinter ▸ Or.inr hu
  have hno_cross : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ B.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨φ, hφ, huφ⟩ := hcover u (hS₁_sub hu).2
    have h0 : subgraphEdistSet B S₁ (Set.range φ) = 0 :=
      subgraphEdistSet_eq_zero_of_mem_inter (hS₁_sub hu).2 hu huφ
    have h1 : subgraphEdistSet B S₂ (Set.range φ) ≤ 1 := by
      have hadj' : B.coe.Adj ⟨v, (hS₂_sub hv).2⟩ ⟨u, (hS₁_sub hu).2⟩ := hadj.symm
      exact subgraphEdistSet_le_length (B := B) hv huφ hadj'.toWalk
    have hle : subgraphEdistSet B S₁ (Set.range φ) +
        subgraphEdistSet B S₂ (Set.range φ) ≤ 1 := by
      simpa [h0] using h1
    have hge : (3 : ℕ∞) ≤ subgraphEdistSet B S₁ (Set.range φ) +
        subgraphEdistSet B S₂ (Set.range φ) := (le_max_left _ _).trans (hdist φ hφ)
    exact not_lt_of_ge (hge.trans hle) (by decide)
  have hno_both : ∀ φ ∈ ℬ,
      ¬ ((∃ u ∈ S₁, u ∈ Set.range φ) ∧ (∃ v ∈ S₂, v ∈ Set.range φ)) := by
    rintro φ hφ ⟨⟨u, hu1, huφ⟩, ⟨v, hv2, hvφ⟩⟩
    have h01 := subgraphEdistSet_eq_zero_of_mem_inter (hS₁_sub hu1).2 hu1 huφ
    have h02 := subgraphEdistSet_eq_zero_of_mem_inter (hS₂_sub hv2).2 hv2 hvφ
    have hge : (3 : ℕ∞) ≤ subgraphEdistSet B S₁ (Set.range φ) +
        subgraphEdistSet B S₂ (Set.range φ) := (le_max_left _ _).trans (hdist φ hφ)
    rw [h01, h02] at hge
    exact not_lt_of_ge hge (by decide)
  have hno_common_nbr : ∀ w ∈ B.verts \ (S₁ ∪ S₂),
      ¬ ((∃ u ∈ S₁, B.Adj u w) ∧ (∃ v ∈ S₂, B.Adj v w)) := by
    rintro w ⟨hwB, _⟩ ⟨⟨u, hu1, huw⟩, ⟨v, hv2, hvw⟩⟩
    obtain ⟨φ, hφ, hwφ⟩ := hcover w hwB
    have h1 : subgraphEdistSet B S₁ (Set.range φ) ≤ 1 := by
      have hadj : B.coe.Adj ⟨u, (hS₁_sub hu1).2⟩ ⟨w, hwB⟩ := huw
      exact subgraphEdistSet_le_length (B := B) hu1 hwφ hadj.toWalk
    have h2 : subgraphEdistSet B S₂ (Set.range φ) ≤ 1 := by
      have hadj : B.coe.Adj ⟨v, (hS₂_sub hv2).2⟩ ⟨w, hwB⟩ := hvw
      exact subgraphEdistSet_le_length (B := B) hv2 hwφ hadj.toWalk
    have hle : subgraphEdistSet B S₁ (Set.range φ) +
        subgraphEdistSet B S₂ (Set.range φ) ≤ 2 :=
      (add_le_add h1 h2).trans_eq one_add_one_eq_two
    have hge : (3 : ℕ∞) ≤ subgraphEdistSet B S₁ (Set.range φ) +
        subgraphEdistSet B S₂ (Set.range φ) := (le_max_left _ _).trans (hdist φ hφ)
    exact not_lt_of_ge (hge.trans hle) (by decide)
  have hindF' : ∀ u v : V, u ∈ F'.verts → v ∈ F'.verts → (B ⊔ F').Adj u v → F'.Adj u v := by
    intro u v hu hv hadj
    rcases hadj with hBuv | hFuv
    · have hu_inter : u ∈ S₁ ∪ S₂ := hinter ▸ ⟨hu, hBuv.fst_mem⟩
      have hv_inter : v ∈ S₁ ∪ S₂ := hinter ▸ ⟨hv, hBuv.snd_mem⟩
      have hne : u ≠ v := B.adj_sub hBuv
      rcases hu_inter with hu1 | hu2 <;> rcases hv_inter with hv1 | hv2
      · exact (hS₁_adj u hu1 v hv1 hne).2
      · exact (hno_cross u hu1 v hv2 hBuv).elim
      · exact (hno_cross v hv1 u hu2 hBuv.symm).elim
      · exact (hS₂_adj u hu2 v hv2 hne).2
    · exact hFuv
  have hIndExt : ∀ φ ∈ insert φ' ℬ, IsIndCopyIn (B ⊔ F') F φ := by
    rintro φ (rfl | hφ)
    · refine ⟨fun w => Or.inr (Set.mem_range_self w), fun u v => ?_⟩
      exact ⟨fun h => (copySubgraph_adj_apply F φ u v).mp
        (hindF' (φ u) (φ v) (Set.mem_range_self u) (Set.mem_range_self v) h),
        fun h => Or.inr ((copySubgraph_adj_apply F φ u v).mpr h)⟩
    · refine ⟨fun w => Or.inl ((hB φ hφ).mem_verts w), fun u v => ?_⟩
      refine ⟨fun h => ((hB φ hφ).map_adj_iff u v).mp ?_,
        fun h => Or.inl (((hB φ hφ).map_adj_iff u v).mpr h)⟩
      rcases h with hBuv | hFuv
      · exact hBuv
      · have hu_inter : φ u ∈ S₁ ∪ S₂ :=
          hinter ▸ ⟨hFuv.fst_mem, (hB φ hφ).mem_verts u⟩
        have hv_inter : φ v ∈ S₁ ∪ S₂ :=
          hinter ▸ ⟨hFuv.snd_mem, (hB φ hφ).mem_verts v⟩
        have hne : φ u ≠ φ v := F'.adj_sub hFuv
        rcases hu_inter with hu1 | hu2 <;> rcases hv_inter with hv1 | hv2
        · exact (hS₁_adj (φ u) hu1 (φ v) hv1 hne).1
        · exact (hno_both φ hφ ⟨⟨φ u, hu1, Set.mem_range_self u⟩,
            ⟨φ v, hv2, Set.mem_range_self v⟩⟩).elim
        · exact (hno_both φ hφ ⟨⟨φ v, hv1, Set.mem_range_self v⟩,
            ⟨φ u, hu2, Set.mem_range_self u⟩⟩).elim
        · exact (hS₂_adj (φ u) hu2 (φ v) hv2 hne).1
  have hcleanB : ∀ φ₁ ∈ ℬ, ∀ φ₂ ∈ ℬ, φ₁ ≠ φ₂ →
      HasCleanIntersection (B ⊔ F').spanningCoe (Set.range φ₁) (Set.range φ₂) :=
    fun φ₁ h1 φ₂ h2 h12 => hasCleanIntersection_spanningCoe_of_le le_sup_left
      (hasCleanIntersection_spanningCoe_of_conform hB hconf h1 h2 h12)
  have hclean_cross : ∀ φ ∈ ℬ,
      HasCleanIntersection (B ⊔ F').spanningCoe (Set.range φ) (Set.range φ') := by
    intro φ hφ
    have hsub : Set.range φ ∩ Set.range φ' ⊆ S₁ ∪ S₂ := by
      intro z ⟨hz1, hz2⟩
      exact hinter ▸ ⟨hz2, (hB φ hφ).range_subset hz1⟩
    by_cases h1 : ∃ u ∈ S₁, u ∈ Set.range φ
    · have hsub1 : Set.range φ ∩ Set.range φ' ⊆ S₁ ∩ S₁ := by
        intro z hz
        rw [Set.inter_self]
        rcases hsub hz with hz1 | hz2
        · exact hz1
        · exact (hno_both φ hφ ⟨h1, ⟨z, hz2, hz.1⟩⟩).elim
      exact hasCleanIntersection_of_inter_subset hsub1 hS₁_clean
    · push Not at h1
      have hsub2 : Set.range φ ∩ Set.range φ' ⊆ S₂ ∩ S₂ := by
        intro z hz
        rw [Set.inter_self]
        rcases hsub hz with hz1 | hz2
        · exact (h1 z hz1 hz.1).elim
        · exact hz2
      exact hasCleanIntersection_of_inter_subset hsub2 hS₂_clean
  refine ⟨hIndExt, ⟨?_, ?_, ?_, ?_⟩⟩
  · -- (i) Clean intersections
    intro f₁ hf₁ f₂ hf₂ hne
    rw [mem_copySet_iff] at hf₁ hf₂
    have hneφ : f₁.valOrderEmbedding ≠ f₂.valOrderEmbedding :=
      fun h => hne (OrderedIndCopy.valOrderEmbedding_injective h)
    rw [hasCleanIntersection_coe_iff, ← f₁.range_valOrderEmbedding,
      ← f₂.range_valOrderEmbedding]
    rcases hf₁ with h1 | h1 <;> rcases hf₂ with h2 | h2
    · exact (hneφ (h1.trans h2.symm)).elim
    · rw [h1]; exact (hclean_cross _ h2).symm
    · rw [h2]; exact hclean_cross _ h1
    · exact hcleanB _ h1 _ h2 hneφ
  · -- (ii) Clique number
    have : Finite (B ⊔ F').verts := by
      change Finite ↑(B.verts ∪ F'.verts)
      exact Set.Finite.to_subtype (Set.Finite.union (Set.finite_coe_iff.mp ‹_›)
        (Set.finite_coe_iff.mp (finite_copySubgraph_verts F φ')))
    refine le_antisymm ?_
      (cliqueNum_le_of_hom
        (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy.toGraphEmbedding.toHom)
    obtain ⟨t, ht⟩ := (B ⊔ F').coe.exists_isNClique_cliqueNum
    rw [← ht.card_eq]
    by_cases hsubB : ∀ v ∈ t, v.1 ∈ B.verts
    · by_cases hboth : (∃ u ∈ t, u.1 ∈ S₁) ∧ (∃ v ∈ t, v.1 ∈ S₂)
      · obtain ⟨⟨u, hu, hu1⟩, ⟨v, hv, hv2⟩⟩ := hboth
        have hsubF' : ∀ w ∈ t, w.1 ∈ F'.verts := by
          intro w hw
          by_contra hwF'
          have hwu : w ≠ u := fun h => hwF' (h ▸ (hS₁_sub hu1).1)
          have hwv : w ≠ v := fun h => hwF' (h ▸ (hS₂_sub hv2).1)
          have hadj1 : B.Adj u.1 w.1 :=
            (ht.isClique hu hw hwu.symm).resolve_right (fun h => hwF' h.snd_mem)
          have hadj2 : B.Adj v.1 w.1 :=
            (ht.isClique hv hw hwv.symm).resolve_right (fun h => hwF' h.snd_mem)
          have hw_not_S : w.1 ∉ S₁ ∪ S₂ := fun hm =>
            hwF' (hm.elim (fun h => (hS₁_sub h).1) (fun h => (hS₂_sub h).1))
          exact hno_common_nbr w.1 ⟨hsubB w hw, hw_not_S⟩ ⟨⟨u.1, hu1, hadj1⟩, ⟨v.1, hv2, hadj2⟩⟩
        exact clique_card_le_of_subgraph hsubF'
          (fun p hp q hq hpq => hindF' p.1 q.1 (hsubF' p hp) (hsubF' q hq) (ht.isClique hp hq hpq))
          (copySubgraph_cliqueNum F φ')
      · have hadjB : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → B.Adj p.1 q.1 := by
          intro p hp q hq hpq
          rcases ht.isClique hp hq hpq with hB' | hF'
          · exact hB'
          · have hp_inter : p.1 ∈ S₁ ∪ S₂ := hinter ▸ ⟨hF'.fst_mem, hsubB p hp⟩
            have hq_inter : q.1 ∈ S₁ ∪ S₂ := hinter ▸ ⟨hF'.snd_mem, hsubB q hq⟩
            have hne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
            rcases hp_inter with hp1 | hp2 <;> rcases hq_inter with hq1 | hq2
            · exact (hS₁_adj p.1 hp1 q.1 hq1 hne).1
            · exact (hboth ⟨⟨p, hp, hp1⟩, ⟨q, hq, hq2⟩⟩).elim
            · exact (hboth ⟨⟨q, hq, hq1⟩, ⟨p, hp, hp2⟩⟩).elim
            · exact (hS₂_adj p.1 hp2 q.1 hq2 hne).1
        exact clique_card_le_of_subgraph hsubB hadjB hconf.cliqueNum_eq
    · push Not at hsubB
      obtain ⟨u, hu, huB⟩ := hsubB
      have huF' : u.1 ∈ F'.verts := u.2.resolve_left huB
      have hsubF' : ∀ v ∈ t, v.1 ∈ F'.verts := by
        intro v hv
        by_contra hvF'
        have hvne : v ≠ u := fun h => hvF' (h ▸ huF')
        rcases ht.isClique hv hu hvne with hB' | hF'
        · exact huB hB'.snd_mem
        · exact hvF' hF'.fst_mem
      exact clique_card_le_of_subgraph hsubF'
        (fun p hp q hq hpq => hindF' p.1 q.1 (hsubF' p hp) (hsubF' q hq) (ht.isClique hp hq hpq))
        (copySubgraph_cliqueNum F φ')
  · -- (iii) Odd girth
    rw [le_eoddGirth]
    intro a W₀ _ hW₀_odd
    suffices hrec : ∀ m : ℕ, ∀ (a : (B ⊔ F').verts) (w : (B ⊔ F').coe.Walk a a),
        w.length = m → Odd w.length → min F.eoddGirth ((2 * n + 1 : ℕ) : ℕ∞) ≤ m by
      exact hrec W₀.length a W₀ rfl hW₀_odd
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro a w hm hodd
      by_cases hallB_darts : ∀ d ∈ w.darts, B.Adj d.fst.1 d.snd.1
      · have haB : a.1 ∈ B.verts := by
          cases w with
          | nil => simp at hodd
          | cons h' _ => exact (hallB_darts ⟨(_, _), h'⟩ (by simp)).fst_mem
        obtain ⟨w₁, hw₁len, _⟩ := walkPullSubgraph w haB haB hallB_darts
        have hw₁_odd : Odd w₁.length := by simpa [hw₁len] using hodd
        exact hconf.eoddGirth_ge.trans ((Walk.eoddGirth_le_length_of_odd hw₁_odd).trans
          (ENat.natCast_le_natCast.mpr (by omega)))
      · by_cases hallF' : ∀ z ∈ w.support, z.1 ∈ F'.verts
        · obtain ⟨w₂, hw₂len, _⟩ := walkPullSubgraph w (hallF' a (Walk.start_mem_support _))
            (hallF' a (Walk.end_mem_support _)) (darts_adj_in_of_induced hindF' w hallF')
          have hw₂_odd : Odd w₂.length := by simpa [hw₂len] using hodd
          have hF'_og : min F.eoddGirth ((2 * n + 1 : ℕ) : ℕ∞) ≤ F'.coe.eoddGirth := by
            rw [copySubgraph_eoddGirth]; exact min_le_left _ _
          exact hF'_og.trans ((Walk.eoddGirth_le_length_of_odd hw₂_odd).trans
            (ENat.natCast_le_natCast.mpr (by omega)))
        · push Not at hallB_darts hallF'
          obtain ⟨d₀, hd₀_darts, hd₀_notB⟩ := hallB_darts
          obtain ⟨u₀, hu₀_supp, hu₀_notF'⟩ := hallF'
          have hd₀_F' : F'.Adj d₀.fst.1 d₀.snd.1 := d₀.adj.resolve_left hd₀_notB
          have hd₀_supp : d₀.fst ∈ w.support :=
            Walk.dart_fst_mem_support_of_mem_darts w hd₀_darts
          let w₁ := w.rotate u₀ hu₀_supp
          have hw₁_len : w₁.length = m := (Walk.length_rotate w u₀ hu₀_supp).trans hm
          have hw₁_odd : Odd w₁.length := (Walk.length_rotate w u₀ hu₀_supp).symm ▸ hodd
          have hd₀_w₁ : d₀.fst ∈ w₁.support :=
            (Walk.mem_support_rotate_iff w u₀ hu₀_supp).mpr hd₀_supp
          have hu₀_B : u₀.1 ∈ B.verts := u₀.2.resolve_right hu₀_notF'
          let S : Set (B ⊔ F').verts := { z | z.1 ∈ F'.verts }
          obtain ⟨x, y', hxS, hy'S, pL, mid, pR, hw₁_eq, hL, hR⟩ :=
            splitFirstLastMem S w₁ hd₀_w₁ hd₀_F'.fst_mem
          have hpL_darts : ∀ d ∈ pL.darts, B.Adj d.fst.1 d.snd.1 :=
            darts_in_left_of_prefix_not_right hL
          have hpR_darts : ∀ d ∈ pR.darts, B.Adj d.fst.1 d.snd.1 :=
            darts_in_left_of_suffix_not_right hR
          have hpL_pos : 1 ≤ pL.length := by
            rcases hL with hlen | ⟨_, _, _, rfl, _⟩
            · cases pL with
              | nil => exact (hu₀_notF' hxS).elim
              | cons _ _ => simp at hlen
            · simp
          have hpR_pos : 1 ≤ pR.length := by
            rcases hR with hlen | ⟨_, _, _, rfl, _⟩
            · cases pR with
              | nil => exact (hu₀_notF' hy'S).elim
              | cons _ _ => simp at hlen
            · simp
          have hxB : x.1 ∈ B.verts := end_mem_left_of_walk_darts pL hu₀_B hpL_darts
          have hy'B : y'.1 ∈ B.verts := start_mem_left_of_walk_darts pR hu₀_B hpR_darts
          have hx_inter : x.1 ∈ S₁ ∪ S₂ := hinter ▸ ⟨hxS, hxB⟩
          have hy'_inter : y'.1 ∈ S₁ ∪ S₂ := hinter ▸ ⟨hy'S, hy'B⟩
          have hlen_sum : pL.length + mid.length + pR.length = m := by
            have := congrArg Walk.length hw₁_eq
            simp only [Walk.length_append, hw₁_len] at this
            omega
          have hcase_cross : (x.1 ∈ S₁ ∧ y'.1 ∈ S₂) ∨ (x.1 ∈ S₂ ∧ y'.1 ∈ S₁) →
              min F.eoddGirth ((2 * n + 1 : ℕ) : ℕ∞) ≤ m := by
            intro hcross
            have hne : x ≠ y' := by
              intro heq
              subst heq
              rcases hcross with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> exact hdisj.le_bot ⟨h1, h2⟩
            have hmid_pos : 1 ≤ mid.length := by
              cases mid with
              | nil => exact (hne rfl).elim
              | cons _ _ => simp
            obtain ⟨φ, hφ, hu₀φ⟩ := hcover u₀.1 hu₀_B
            obtain ⟨pL_B, hpL_Blen, _⟩ := walkPullSubgraph pL hu₀_B hxB hpL_darts
            obtain ⟨pR_B, hpR_Blen, _⟩ := walkPullSubgraph pR hy'B hu₀_B hpR_darts
            have hdist_sum : subgraphEdistSet B S₁ (Set.range φ) +
                subgraphEdistSet B S₂ (Set.range φ) ≤ pL.length + pR.length := by
              rcases hcross with ⟨hx1, hy2⟩ | ⟨hx2, hy1⟩
              · have d1 : subgraphEdistSet B S₁ (Set.range φ) ≤ pL.length := by
                  rw [subgraphEdistSet_comm, ← hpL_Blen]
                  exact subgraphEdistSet_le_length (B := B) hu₀φ hx1 pL_B
                have d2 : subgraphEdistSet B S₂ (Set.range φ) ≤ pR.length := by
                  rw [← hpR_Blen]
                  exact subgraphEdistSet_le_length (B := B) hy2 hu₀φ pR_B
                simpa [Nat.cast_add] using add_le_add d1 d2
              · have d2 : subgraphEdistSet B S₂ (Set.range φ) ≤ pL.length := by
                  rw [subgraphEdistSet_comm, ← hpL_Blen]
                  exact subgraphEdistSet_le_length (B := B) hu₀φ hx2 pL_B
                have d1 : subgraphEdistSet B S₁ (Set.range φ) ≤ pR.length := by
                  rw [← hpR_Blen]
                  exact subgraphEdistSet_le_length (B := B) hy1 hu₀φ pR_B
                simpa [Nat.cast_add, add_comm] using add_le_add d1 d2
            have hmin_le : min (F.eoddGirth - 1) ((2 * n : ℕ) : ℕ∞) ≤
                ((pL.length + pR.length : ℕ) : ℕ∞) :=
              ((le_max_left _ _).trans (le_max_right _ _)).trans ((hdist φ hφ).trans hdist_sum)
            have hadd1 : min F.eoddGirth ((2 * n + 1 : ℕ) : ℕ∞) ≤
                ((pL.length + pR.length + 1 : ℕ) : ℕ∞) := by
              rw [← min_eoddGirth_sub_one_add_one, Nat.cast_add, Nat.cast_one]
              exact add_le_add hmin_le le_rfl
            exact hadd1.trans (ENat.natCast_le_natCast.mpr (by omega))
          rcases hx_inter with hx1 | hx2 <;> rcases hy'_inter with hy1 | hy2
          · exact disjoint_odd_cycle_same_side hconf.eoddGirth_ge hS₁_adj ih
              hx1 hy1 hxB hy'B hpL_darts hpR_darts hpL_pos hpR_pos hlen_sum
              (hm ▸ hodd)
          · exact hcase_cross (Or.inl ⟨hx1, hy2⟩)
          · exact hcase_cross (Or.inr ⟨hx2, hy1⟩)
          · exact disjoint_odd_cycle_same_side hconf.eoddGirth_ge hS₂_adj ih
              hx2 hy2 hxB hy'B hpL_darts hpR_darts hpL_pos hpR_pos hlen_sum
              (hm ▸ hodd)
  · -- (iv) n-inducedness
    intro f hf
    rw [mem_copySet_iff] at hf
    rcases hf with hφ | hφ
    · have hEq : f = (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy :=
        OrderedIndCopy.valOrderEmbedding_injective hφ
      rw [hEq]
      intro x y _ p _ ⟨v, hv_supp, hv_range⟩ hplen
      suffices hrec : ∀ k ≤ n, ∀ ⦃x y : W⦄
          (p : (B ⊔ F').coe.Walk ((hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy x)
            ((hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy y)),
          p.length = k → (∃ v ∈ p.support, v ∉ Set.range
            (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy) → F.edist x y < k by
        exact hrec p.length hplen p rfl ⟨v, hv_supp, hv_range⟩
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hkn x y p hplen ⟨v, hv_supp, hv_range⟩
        have hv_notF' : v.1 ∉ F'.verts := by
          rintro ⟨a, ha⟩
          have ha' : ((hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy a : V) = v.1 := ha
          exact hv_range ⟨a, Subtype.ext ha'⟩
        let S : Set (B ⊔ F').verts := { z | z.1 ∈ F'.verts }
        obtain ⟨b, c, hbF', hcF', pL, E, pR, hp_eq, hE_len, hv_E,
            b₁, c₁, h₁, q₁, q₂, h₂, rfl, hq₁, hq₂⟩ :=
          extractExcursion S p (Set.mem_range_self x) (Set.mem_range_self y) hv_supp hv_notF'
        have hEx := excursion_darts_in_left_of_sup (B₁ := B) (B₂ := F') (b := b) (c := c)
          (w₀ := v) (b₁ := b₁) (c₁ := c₁) (h₁ := h₁) (q₁ := q₁) (q₂ := q₂) (h₂ := h₂) hq₁ hq₂
        have hb_inter : b.1 ∈ S₁ ∪ S₂ := hinter ▸ ⟨hbF', hEx.1⟩
        have hc_inter : c.1 ∈ S₁ ∪ S₂ := hinter ▸ ⟨hcF', hEx.2.1⟩
        have hlen_eq : pL.length +
            ((Walk.cons h₁ q₁).append (q₂.concat h₂)).length + pR.length = p.length := by
          have hlen := congrArg Walk.length hp_eq
          simp only [Walk.length_append] at hlen ⊢
          omega
        have hcross_contra : (b.1 ∈ S₁ ∧ c.1 ∈ S₂) ∨ (b.1 ∈ S₂ ∧ c.1 ∈ S₁) → False := by
          intro hcross
          have hvB : v.1 ∈ B.verts := v.2.resolve_right hv_notF'
          obtain ⟨φ, hφ, hvφ⟩ := hcover v.1 hvB
          obtain ⟨E_B, hE_Blen, hE_Bsupp⟩ := walkPullSubgraph _ hEx.1 hEx.2.1 hEx.2.2
          obtain ⟨hvB', hv_in_EB⟩ := (hE_Bsupp v.1).mpr ⟨v.2, hv_E⟩
          have hdist_le : subgraphEdistSet B S₁ (Set.range φ) +
              subgraphEdistSet B S₂ (Set.range φ) ≤ E_B.length := by
            rcases hcross with ⟨hb1, hc2⟩ | ⟨hb2, hc1⟩
            · exact edist_sum_le_walk_through (B := B) hb1 hvφ hc2 E_B hv_in_EB
            · rw [add_comm]
              exact edist_sum_le_walk_through (B := B) hb2 hvφ hc1 E_B hv_in_EB
          have hge : ((n + 1 : ℕ) : ℕ∞) ≤
              subgraphEdistSet B S₁ (Set.range φ) + subgraphEdistSet B S₂ (Set.range φ) :=
            ((le_max_right _ _).trans (le_max_right _ _)).trans (hdist φ hφ)
          have hnat : n + 1 ≤ E_B.length := ENat.natCast_le_natCast.mp (hge.trans hdist_le)
          omega
        have hshortcut_eq : b = c → F.edist x y < k := by
          intro hbc
          let p' := pL.append (pR.copy hbc.symm rfl)
          have hp'_lt : p'.length < k := by
            have hp'_eq : p'.length = pL.length + pR.length := by
              simp [p', Walk.length_append, Walk.length_copy]
            omega
          by_cases hsub' : ∀ z ∈ p'.support, z ∈ Set.range
              (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy
          · exact (edist_le_length_of_support_subset_range
              (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy.toGraphEmbedding
              hsub').trans_lt (ENat.natCast_lt_natCast.mpr hp'_lt)
          · push Not at hsub'
            exact (ih p'.length hp'_lt (hp'_lt.le.trans hkn) p' rfl hsub').trans
              (ENat.natCast_lt_natCast.mpr hp'_lt)
        have hshortcut_adj : b ≠ c → F'.Adj b.1 c.1 → F.edist x y < k := by
          intro _ hF'_bc
          let hadj : (B ⊔ F').coe.Adj b c := Or.inr hF'_bc
          let p' := pL.append (hadj.toWalk.append pR)
          have hp'_lt : p'.length < k := by
            have hp'_eq : p'.length = pL.length + 1 + pR.length := by
              simp [p', Walk.length_append]; omega
            omega
          by_cases hsub' : ∀ z ∈ p'.support, z ∈ Set.range
              (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy
          · exact (edist_le_length_of_support_subset_range
              (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy.toGraphEmbedding
              hsub').trans_lt (ENat.natCast_lt_natCast.mpr hp'_lt)
          · push Not at hsub'
            exact (ih p'.length hp'_lt (hp'_lt.le.trans hkn) p' rfl hsub').trans
              (ENat.natCast_lt_natCast.mpr hp'_lt)
        rcases hb_inter with hb1 | hb2 <;> rcases hc_inter with hc1 | hc2
        · by_cases hbc : b = c
          · exact hshortcut_eq hbc
          · exact hshortcut_adj hbc (hS₁_adj b.1 hb1 c.1 hc1 (fun h => hbc (Subtype.ext h))).2
        · exact (hcross_contra (Or.inl ⟨hb1, hc2⟩)).elim
        · exact (hcross_contra (Or.inr ⟨hb2, hc1⟩)).elim
        · by_cases hbc : b = c
          · exact hshortcut_eq hbc
          · exact hshortcut_adj hbc (hS₂_adj b.1 hb2 c.1 hc2 (fun h => hbc (Subtype.ext h))).2
    · let φ := f.valOrderEmbedding
      have hEq : f = (hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy :=
        OrderedIndCopy.valOrderEmbedding_injective rfl
      rw [hEq]
      let fB := (hB φ hφ).toOrderedIndCopy
      have hind_fB : IsNInduced fB.toGraphEmbedding n :=
        hconf.nInduced fB ((hB φ hφ).toOrderedIndCopy_mem_copySet hφ)
      intro x y _ p _ ⟨v, hv_supp, hv_range⟩ hplen
      suffices hrec : ∀ k ≤ n, ∀ ⦃x y : W⦄
          (p : (B ⊔ F').coe.Walk ((hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy x)
            ((hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy y)),
          p.length = k → (∃ v ∈ p.support, v ∉ Set.range
            (hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy) → F.edist x y < k by
        exact hrec p.length hplen p rfl ⟨v, hv_supp, hv_range⟩
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hkn x y p hplen ⟨v, hv_supp, hv_range⟩
        by_cases hallB_darts : ∀ d ∈ p.darts, B.Adj d.fst.1 d.snd.1
        · obtain ⟨pB, hpBlen, hpBsupp⟩ := walkPullSubgraph p ((hB φ hφ).mem_verts x)
            ((hB φ hφ).mem_verts y) hallB_darts
          let pB' : B.coe.Walk (fB x) (fB y) := pB.copy rfl rfl
          have hvB : ∃ w ∈ pB'.support, w ∉ Set.range fB := by
            obtain ⟨hvB, hvmem⟩ := (hpBsupp v.1).mpr ⟨v.2, hv_supp⟩
            refine ⟨⟨v.1, hvB⟩, hvmem, ?_⟩
            rintro ⟨a, ha⟩
            have ha' : (fB a : V) = v.1 := congrArg Subtype.val ha
            exact hv_range ⟨a, Subtype.ext ha'⟩
          have hpB'_len : pB'.length = k := (Walk.length_copy pB _ _).trans (hpBlen.trans hplen)
          have hlt := (isNInduced_iff_walk fB.toGraphEmbedding n).mp hind_fB pB' hvB
            (hpB'_len.symm ▸ hkn)
          exact hpB'_len ▸ hlt
        · push Not at hallB_darts
          obtain ⟨d₀, hd₀_darts, hd₀_notB⟩ := hallB_darts
          have hd₀_F' : F'.Adj d₀.fst.1 d₀.snd.1 := d₀.adj.resolve_left hd₀_notB
          have hd₀_supp : d₀.fst ∈ p.support :=
            Walk.dart_fst_mem_support_of_mem_darts p hd₀_darts
          let S : Set (B ⊔ F').verts := { z | z.1 ∈ F'.verts }
          obtain ⟨b, c, hbF', hcF', pL, mid, pR, hp_eq, hL, hR⟩ :=
            splitFirstLastMem S p hd₀_supp hd₀_F'.fst_mem
          have hpL_darts : ∀ d ∈ pL.darts, B.Adj d.fst.1 d.snd.1 :=
            darts_in_left_of_prefix_not_right hL
          have hpR_darts : ∀ d ∈ pR.darts, B.Adj d.fst.1 d.snd.1 :=
            darts_in_left_of_suffix_not_right hR
          have hbB : b.1 ∈ B.verts :=
            end_mem_left_of_walk_darts pL ((hB φ hφ).mem_verts x) hpL_darts
          have hcB : c.1 ∈ B.verts :=
            start_mem_left_of_walk_darts pR ((hB φ hφ).mem_verts y) hpR_darts
          have hb_inter : b.1 ∈ S₁ ∪ S₂ := hinter ▸ ⟨hbF', hbB⟩
          have hc_inter : c.1 ∈ S₁ ∪ S₂ := hinter ▸ ⟨hcF', hcB⟩
          have hlen_eq : pL.length + mid.length + pR.length = k := by
            have := congrArg Walk.length hp_eq
            simp only [Walk.length_append, hplen] at this
            omega
          have hmid_has_nonB : ∃ d ∈ mid.darts, ¬ B.Adj d.fst.1 d.snd.1 := by
            by_contra hmid_allB
            push Not at hmid_allB
            have hd₀_in : d₀ ∈ (pL.append (mid.append pR)).darts := hp_eq ▸ hd₀_darts
            rw [Walk.darts_append, List.mem_append, Walk.darts_append, List.mem_append] at hd₀_in
            rcases hd₀_in with hdL | hdM | hdR
            · exact hd₀_notB (hpL_darts d₀ hdL)
            · exact hd₀_notB (hmid_allB d₀ hdM)
            · exact hd₀_notB (hpR_darts d₀ hdR)
          have hmid_pos : 1 ≤ mid.length := by
            obtain ⟨d, hd, _⟩ := hmid_has_nonB
            cases mid with
            | nil => simp at hd
            | cons _ _ => simp
          have hcross_contra : (b.1 ∈ S₁ ∧ c.1 ∈ S₂) ∨ (b.1 ∈ S₂ ∧ c.1 ∈ S₁) → False := by
            intro hcross
            obtain ⟨pL_B, hpL_Blen, _⟩ := walkPullSubgraph pL ((hB φ hφ).mem_verts x) hbB hpL_darts
            obtain ⟨pR_B, hpR_Blen, _⟩ := walkPullSubgraph pR hcB ((hB φ hφ).mem_verts y) hpR_darts
            have hdist_le : subgraphEdistSet B S₁ (Set.range φ) +
                subgraphEdistSet B S₂ (Set.range φ) ≤ pL.length + pR.length := by
              rcases hcross with ⟨hb1, hc2⟩ | ⟨hb2, hc1⟩
              · have d1 : subgraphEdistSet B S₁ (Set.range φ) ≤ pL.length := by
                  rw [subgraphEdistSet_comm, ← hpL_Blen]
                  exact subgraphEdistSet_le_length (B := B) (X := Set.range φ) (Y := S₁)
                    (Set.mem_range_self x) hb1 pL_B
                have d2 : subgraphEdistSet B S₂ (Set.range φ) ≤ pR.length := by
                  rw [← hpR_Blen]
                  exact subgraphEdistSet_le_length (B := B) (X := S₂) (Y := Set.range φ)
                    hc2 (Set.mem_range_self y) pR_B
                simpa [Nat.cast_add] using add_le_add d1 d2
              · have d2 : subgraphEdistSet B S₂ (Set.range φ) ≤ pL.length := by
                  rw [subgraphEdistSet_comm, ← hpL_Blen]
                  exact subgraphEdistSet_le_length (B := B) (X := Set.range φ) (Y := S₂)
                    (Set.mem_range_self x) hb2 pL_B
                have d1 : subgraphEdistSet B S₁ (Set.range φ) ≤ pR.length := by
                  rw [← hpR_Blen]
                  exact subgraphEdistSet_le_length (B := B) (X := S₁) (Y := Set.range φ)
                    hc1 (Set.mem_range_self y) pR_B
                simpa [Nat.cast_add, add_comm] using add_le_add d1 d2
            have hge : ((n + 1 : ℕ) : ℕ∞) ≤
                subgraphEdistSet B S₁ (Set.range φ) + subgraphEdistSet B S₂ (Set.range φ) :=
              ((le_max_right _ _).trans (le_max_right _ _)).trans (hdist φ hφ)
            have hnat : n + 1 ≤ pL.length + pR.length :=
              ENat.natCast_le_natCast.mp (hge.trans hdist_le)
            omega
          have hshortcut_eq : b = c → F.edist x y < k := by
            intro hbc
            let p' := pL.append (pR.copy hbc.symm rfl)
            have hp'_lt : p'.length < k := by
              have hp'_eq : p'.length = pL.length + pR.length := by
                simp [p', Walk.length_append, Walk.length_copy]
              omega
            by_cases hsub' : ∀ z ∈ p'.support, z ∈ Set.range
                (hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy
            · exact (edist_le_length_of_support_subset_range
                (hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy.toGraphEmbedding
                hsub').trans_lt (ENat.natCast_lt_natCast.mpr hp'_lt)
            · push Not at hsub'
              exact (ih p'.length hp'_lt (hp'_lt.le.trans hkn) p' rfl hsub').trans
                (ENat.natCast_lt_natCast.mpr hp'_lt)
          have hshortcut_adj : b ≠ c → B.Adj b.1 c.1 → F.edist x y < k := by
            intro _ hB_bc
            have hmid_ge2 : 2 ≤ mid.length := by
              obtain ⟨d, hd, hd_notB⟩ := hmid_has_nonB
              cases mid with
              | nil => simp at hd
              | cons _ mid2 =>
                cases mid2 with
                | nil =>
                  simp only [Walk.darts_cons, Walk.darts_nil, List.mem_singleton] at hd
                  subst hd
                  exact (hd_notB hB_bc).elim
                | cons _ _ => simp
            let hadj : (B ⊔ F').coe.Adj b c := Or.inl hB_bc
            let p' := pL.append (hadj.toWalk.append pR)
            have hp'_lt : p'.length < k := by
              have hp'_eq : p'.length = pL.length + 1 + pR.length := by
                simp [p', Walk.length_append]; omega
              omega
            by_cases hsub' : ∀ z ∈ p'.support, z ∈ Set.range
                (hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy
            · exact (edist_le_length_of_support_subset_range
                (hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy.toGraphEmbedding
                hsub').trans_lt (ENat.natCast_lt_natCast.mpr hp'_lt)
            · push Not at hsub'
              exact (ih p'.length hp'_lt (hp'_lt.le.trans hkn) p' rfl hsub').trans
                (ENat.natCast_lt_natCast.mpr hp'_lt)
          rcases hb_inter with hb1 | hb2 <;> rcases hc_inter with hc1 | hc2
          · by_cases hbc : b = c
            · exact hshortcut_eq hbc
            · exact hshortcut_adj hbc (hS₁_adj b.1 hb1 c.1 hc1 (fun h => hbc (Subtype.ext h))).1
          · exact (hcross_contra (Or.inl ⟨hb1, hc2⟩)).elim
          · exact (hcross_contra (Or.inr ⟨hb2, hc1⟩)).elim
          · by_cases hbc : b = c
            · exact hshortcut_eq hbc
            · exact hshortcut_adj hbc (hS₂_adj b.1 hb2 c.1 hc2 (fun h => hbc (Subtype.ext h))).1

/-- Extending an `n`-conform `F`-system `(B, ℬ)` covering `B` by a copy `φ'` intersecting `B`
in an edge `ab` and a vertex `y` satisfying the distance condition preserves `n`-conformity
(`lem:extend-family-ve`). -/
theorem isConform_extend_ve {W V : Type*} [LinearOrder W] [LinearOrder V]
    {B : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {ℬ : Set (W ↪o V)} {φ' : W ↪o V} {n : ℕ}
    [Finite W] [Finite B.verts]
    (hB : ∀ φ ∈ ℬ, IsIndCopyIn B F φ)
    (hconf : IsConform F B.coe (copySet B F ℬ) n)
    (hcover : ∀ w ∈ B.verts, ∃ φ ∈ ℬ, w ∈ Set.range φ)
    {a b y : V} (habB : B.Adj a b) (_hyB : y ∈ B.verts) (hya : y ≠ a) (hyb : y ≠ b)
    (hdist : ∀ φ ∈ ℬ,
      max (3 : ℕ∞) (max (min (F.eoddGirth - 1) ((2 * n : ℕ) : ℕ∞)) ((n + 1 : ℕ) : ℕ∞)) ≤
        subgraphEdistSet B {a, b} (Set.range φ) + subgraphEdistSet B {y} (Set.range φ))
    (hinter : Set.range φ' ∩ B.verts = {a, b, y})
    (habF' : (copySubgraph F φ').Adj a b) :
    (∀ φ ∈ insert φ' ℬ, IsIndCopyIn (B ⊔ copySubgraph F φ') F φ) ∧
      IsConform F (B ⊔ copySubgraph F φ').coe
        (copySet (B ⊔ copySubgraph F φ') F (insert φ' ℬ)) n := by
  refine isConform_extend_disjoint hB hconf hcover (S₁ := {a, b}) (S₂ := {y}) ?_ ?_ ?_ ?_ ?_ ?_
    hdist
  · rw [Set.disjoint_singleton_right]
    rintro (rfl | rfl)
    · exact hya rfl
    · exact hyb rfl
  · rw [hinter]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    tauto
  · intro u hu v hv hne
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨habB, habF'⟩
    · exact ⟨habB.symm, habF'.symm⟩
    · exact (hne rfl).elim
  · intro u hu v hv hne
    rw [Set.mem_singleton_iff] at hu hv
    exact (hne (hu.trans hv.symm)).elim
  · exact Or.inr ⟨a, b, Or.inl habB, by simp⟩
  · exact Or.inl (by simp [Set.subsingleton_singleton])

/-- Extending an `n`-conform `F`-system `(B, ℬ)` covering `B` by a copy `φ'` intersecting `B`
in two disjoint edges `ab` and `xy` satisfying the distance condition preserves `n`-conformity
(`lem:extend-family-2m`). -/
theorem isConform_extend_2m {W V : Type*} [LinearOrder W] [LinearOrder V]
    {B : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {ℬ : Set (W ↪o V)} {φ' : W ↪o V} {n : ℕ}
    [Finite W] [Finite B.verts]
    (hB : ∀ φ ∈ ℬ, IsIndCopyIn B F φ)
    (hconf : IsConform F B.coe (copySet B F ℬ) n)
    (hcover : ∀ w ∈ B.verts, ∃ φ ∈ ℬ, w ∈ Set.range φ)
    {a b x y : V} (habB : B.Adj a b) (hxyB : B.Adj x y)
    (hdisj : Disjoint ({a, b} : Set V) ({x, y} : Set V))
    (hdist : ∀ φ ∈ ℬ,
      max (3 : ℕ∞) (max (min (F.eoddGirth - 1) ((2 * n : ℕ) : ℕ∞)) ((n + 1 : ℕ) : ℕ∞)) ≤
        subgraphEdistSet B {a, b} (Set.range φ) + subgraphEdistSet B {x, y} (Set.range φ))
    (hinter : Set.range φ' ∩ B.verts = {a, b, x, y})
    (habF' : (copySubgraph F φ').Adj a b) (hxyF' : (copySubgraph F φ').Adj x y) :
    (∀ φ ∈ insert φ' ℬ, IsIndCopyIn (B ⊔ copySubgraph F φ') F φ) ∧
      IsConform F (B ⊔ copySubgraph F φ').coe
        (copySet (B ⊔ copySubgraph F φ') F (insert φ' ℬ)) n := by
  refine isConform_extend_disjoint hB hconf hcover (S₁ := {a, b}) (S₂ := {x, y}) hdisj ?_ ?_ ?_
    ?_ ?_ hdist
  · rw [hinter]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    tauto
  · intro u hu v hv hne
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨habB, habF'⟩
    · exact ⟨habB.symm, habF'.symm⟩
    · exact (hne rfl).elim
  · intro u hu v hv hne
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨hxyB, hxyF'⟩
    · exact ⟨hxyB.symm, hxyF'.symm⟩
    · exact (hne rfl).elim
  · exact Or.inr ⟨a, b, Or.inl habB, by simp⟩
  · exact Or.inr ⟨x, y, Or.inl hxyB, by simp⟩

end Papers.arxiv_2606_16955
