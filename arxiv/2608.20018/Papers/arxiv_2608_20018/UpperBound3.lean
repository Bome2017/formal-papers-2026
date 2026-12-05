module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Chukhin, Alexander S. Kulikov, Ivan
   Mihajlin, Alexander Smal, "The Greedy Superstring Algorithm Achieves Ratio 2 for Strings of
   Length 6 Already", arXiv:2608.20018, https://arxiv.org/abs/2608.20018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20018.UpperBound3Local
public import Papers.arxiv_2608_20018.LowerBound3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Length-3 Upper Bound: Global Cover of `ℳ`, Theorem 5.1, and `ρ₃ = 9/5`

This file completes Section 5.5 of Chukhin, Kulikov, Mihajlin, and Smal (`arXiv:2608.20018`):
* Free insertion of non-isolated-in-`ℳ` self-loops into an existing partial trail cover without
  increasing the trail count.
* **Lemma 5.11 (`lem:M-cover`)**: `τ(ℳ) ≤ 2 σ + 2 τ(𝒢(S))`.
* **Theorem 5.1 (`thm:rho3-upper`)**: for every `3`-SCS instance `S` and every greedy output `g`,
  `|g| / OPT(S) < 9 / 5` (equivalently `5 * |g| < 9 * OPT(S)`), and therefore `ρ₃ ≤ 9 / 5`.
* **Exact value of `ρ₃`**: combining Theorem 4.1 (`9 / 5 ≤ ρ₃`) and Theorem 5.1 (`ρ₃ ≤ 9 / 5`)
  yields `ρ₃ = 9 / 5`.

## Main results

* `M_trailCoverNum_le`: Lemma 5.11 (`lem:M-cover`).
* `greedy_ratio_lt_nine_fifths`, `approxRatio_three_le`: Theorem 5.1 (`thm:rho3-upper`).
* `approxRatio_three_eq`: exact determination `approxRatio 3 = 9 / 5`.

## References

* N. Chukhin, A. S. Kulikov, I. Mihajlin, A. Smal, *The Greedy Superstring Algorithm Achieves
  Ratio 2 for Strings of Length 6 Already*, arXiv:2608.20018, Section 5.5.
-/

namespace Papers.arxiv_2608_20018

public section

variable {α : Type*}

/-! ### Free insertion of non-isolated self-loops into a partial trail cover -/

/-- Inserting a fresh self-loop `L` (`src L = tgt L = v`) into a trail `Q` that contains an edge
incident to `v` yields a trail `Q'` with `Q'.toFinset = insert L Q.toFinset`. -/
private theorem insert_selfLoop_in_trail {V E : Type*} [DecidableEq E] (G : FinMultidigraph V E)
    {Q : List E} {L : E} {v : V} (hQ : G.IsTrail Q) (hLG : L ∈ G.edges)
    (hLs : G.src L = v) (hLt : G.tgt L = v) (hLnotQ : L ∉ Q)
    (hinc : ∃ e ∈ Q, G.src e = v ∨ G.tgt e = v) :
    ∃ Q' : List E, G.IsTrail Q' ∧ Q'.toFinset = insert L Q.toFinset := by
  obtain ⟨hQne, hQnd, hQmem, hQch⟩ := G.isTrail_iff.mp hQ
  obtain ⟨e, heQ, hest⟩ := hinc
  obtain ⟨Q₁, Q₂, rfl⟩ := List.append_of_mem heQ
  rcases hest with hse | hte
  · -- Insert `L` immediately before `e`: `Q' = Q₁ ++ (L :: e :: Q₂)`
    refine ⟨Q₁ ++ L :: e :: Q₂, ?_, ?_⟩
    · rw [G.isTrail_iff]
      refine ⟨by simp, ?_, ?_, ?_⟩
      · have hnd := List.nodup_append.mp hQnd
        rw [List.nodup_append]
        refine ⟨hnd.1, List.nodup_cons.mpr ⟨fun h ↦ hLnotQ (by simp [h]), hnd.2.1⟩, ?_⟩
        intro a ha b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · intro heq; exact hLnotQ (by simp [← heq, ha])
        · exact hnd.2.2 a ha b hb'
      · intro x hx
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with hx1 | rfl | hxe | hx2
        · exact hQmem x (by simp [hx1])
        · exact hLG
        · exact hQmem x (by simp [hxe])
        · exact hQmem x (by simp [hx2])
      · have hch := List.isChain_append.mp hQch
        rw [List.isChain_append]
        refine ⟨hch.1, List.isChain_cons_cons.mpr ⟨hLt.trans hse.symm, hch.2.1⟩, ?_⟩
        intro a ha b hb
        simp only [List.head?_cons, Option.mem_some_iff] at hb; subst hb
        exact (hch.2.2 a ha e (by simp)).trans (hse.trans hLs.symm)
    · ext x; simp
  · -- Insert `L` immediately after `e`: `Q' = Q₁ ++ (e :: L :: Q₂)`
    refine ⟨Q₁ ++ e :: L :: Q₂, ?_, ?_⟩
    · rw [G.isTrail_iff]
      refine ⟨by simp, ?_, ?_, ?_⟩
      · have hnd := List.nodup_append.mp hQnd
        have hnd2 := List.nodup_cons.mp hnd.2.1
        rw [List.nodup_append]
        refine ⟨hnd.1, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr
            ⟨fun h ↦ hLnotQ (by simp [h]), hnd2.2⟩⟩, ?_⟩
        · intro h
          rcases List.mem_cons.mp h with heL | he2
          · exact hLnotQ (by simp [heL])
          · exact hnd2.1 he2
        · intro a ha b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hnd.2.2 a ha b List.mem_cons_self
          · rcases List.mem_cons.mp hb' with rfl | hb''
            · intro heq; exact hLnotQ (by simp [← heq, ha])
            · exact hnd.2.2 a ha b (List.mem_cons_of_mem _ hb'')
      · intro x hx
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with hx1 | hxe | rfl | hx2
        · exact hQmem x (by simp [hx1])
        · exact hQmem x (by simp [hxe])
        · exact hLG
        · exact hQmem x (by simp [hx2])
      · have hch := List.isChain_append.mp hQch
        rw [List.isChain_append]
        have hchLQ₂ : (L :: Q₂).IsChain (fun a b ↦ G.tgt a = G.src b) := by
          cases Q₂ with
          | nil => exact List.isChain_singleton L
          | cons b bs =>
            have h1 := List.isChain_cons_cons.mp hch.2.1
            exact List.isChain_cons_cons.mpr ⟨hLt.trans (hte.symm.trans h1.1), h1.2⟩
        refine ⟨hch.1, List.isChain_cons_cons.mpr ⟨hte.trans hLs.symm, hchLQ₂⟩, ?_⟩
        intro a ha b hb
        simp only [List.head?_cons, Option.mem_some_iff] at hb; subst hb
        exact hch.2.2 a ha e (by simp)
    · ext x; simp [or_left_comm]

/-- Completing a partial cover `T` of `G` when every uncovered edge is a self-loop incident to an
already-covered edge does not increase the number of trails. -/
private theorem trailCoverNum_le_of_partial_cover_plus_loops {V E : Type*} [DecidableEq E]
    (G : FinMultidigraph V E) (T : Finset (List E))
    (hT_tr : ∀ Q ∈ T, G.IsTrail Q)
    (hT_disj : ∀ Q₁ ∈ T, ∀ Q₂ ∈ T, Q₁ ≠ Q₂ → Q₁.Disjoint Q₂)
    (hrem : ∀ L ∈ G.edges \ T.biUnion List.toFinset,
      G.src L = G.tgt L ∧
        ∃ e ∈ T.biUnion List.toFinset, G.src e = G.src L ∨ G.tgt e = G.src L) :
    G.trailCoverNum ≤ T.card := by
  classical
  suffices h : ∀ k : ℕ, ∀ T : Finset (List E),
      (G.edges \ T.biUnion List.toFinset).card = k →
      (∀ Q ∈ T, G.IsTrail Q) →
      (∀ Q₁ ∈ T, ∀ Q₂ ∈ T, Q₁ ≠ Q₂ → Q₁.Disjoint Q₂) →
      (∀ L ∈ G.edges \ T.biUnion List.toFinset,
        G.src L = G.tgt L ∧
          ∃ e ∈ T.biUnion List.toFinset, G.src e = G.src L ∨ G.tgt e = G.src L) →
      G.trailCoverNum ≤ T.card from h _ T rfl hT_tr hT_disj hrem
  intro k
  induction k with
  | zero =>
    intro T hk htr hdisj _
    have hempty : G.edges \ T.biUnion List.toFinset = ∅ := Finset.card_eq_zero.mp hk
    refine G.trailCoverNum_le_card (G.isTrailCover_iff.mpr ⟨htr, hdisj, fun e he ↦ ?_⟩)
    have hmem : e ∈ T.biUnion List.toFinset := by
      by_contra hnot
      exact Finset.notMem_empty e (hempty ▸ Finset.mem_sdiff.mpr ⟨he, hnot⟩)
    obtain ⟨Q, hQT, heQ⟩ := Finset.mem_biUnion.mp hmem
    exact ⟨Q, hQT, List.mem_toFinset.mp heQ⟩
  | succ m ih =>
    intro T hk htr hdisj hrem
    obtain ⟨L, hL⟩ := Finset.card_pos.mp (by omega : 0 < (G.edges \ T.biUnion List.toFinset).card)
    obtain ⟨hLG, hLnotU⟩ := Finset.mem_sdiff.mp hL
    obtain ⟨hLloop, e, heU, hest⟩ := hrem L hL
    obtain ⟨Q, hQT, heQ⟩ := Finset.mem_biUnion.mp heU
    have hLnotQ : L ∉ Q := fun h ↦
      hLnotU (Finset.mem_biUnion.mpr ⟨Q, hQT, List.mem_toFinset.mpr h⟩)
    obtain ⟨Q', hQ'_tr, hQ'_fin⟩ := insert_selfLoop_in_trail G (htr Q hQT) hLG rfl hLloop.symm
      hLnotQ ⟨e, List.mem_toFinset.mp heQ, hest⟩
    let T' : Finset (List E) := insert Q' (T.erase Q)
    have hQ'_not_er : Q' ∉ T.erase Q := by
      intro hmem
      have hL_in : L ∈ T.biUnion List.toFinset := Finset.mem_biUnion.mpr
        ⟨Q', Finset.mem_of_mem_erase hmem, hQ'_fin ▸ Finset.mem_insert_self L _⟩
      exact hLnotU hL_in
    have hU' : T'.biUnion List.toFinset = insert L (T.biUnion List.toFinset) := by
      ext x
      simp only [T', Finset.mem_biUnion, Finset.mem_insert, Finset.mem_erase, List.mem_toFinset]
      constructor
      · rintro ⟨R, rfl | ⟨_, hRT⟩, hxR⟩
        · have hx' := hQ'_fin ▸ List.mem_toFinset.mpr hxR
          rcases Finset.mem_insert.mp hx' with rfl | hxQ
          · exact Or.inl rfl
          · exact Or.inr ⟨Q, hQT, List.mem_toFinset.mp hxQ⟩
        · exact Or.inr ⟨R, hRT, hxR⟩
      · rintro (rfl | ⟨R, hRT, hxR⟩)
        · exact ⟨Q', Or.inl rfl, List.mem_toFinset.mp (hQ'_fin ▸ Finset.mem_insert_self x _)⟩
        · by_cases hRQ : R = Q
          · subst hRQ
            exact ⟨Q', Or.inl rfl, List.mem_toFinset.mp
              (hQ'_fin ▸ Finset.mem_insert_of_mem (List.mem_toFinset.mpr hxR))⟩
          · exact ⟨R, Or.inr ⟨hRQ, hRT⟩, hxR⟩
    have hcard_rem : (G.edges \ T'.biUnion List.toFinset).card = m := by
      rw [hU', Finset.sdiff_insert]
      have hcard := Finset.card_erase_of_mem hL
      omega
    have hT'_tr : ∀ R ∈ T', G.IsTrail R := by
      intro R hR
      rcases Finset.mem_insert.mp hR with rfl | hR'
      · exact hQ'_tr
      · exact htr R (Finset.mem_of_mem_erase hR')
    have hT'_disj : ∀ R₁ ∈ T', ∀ R₂ ∈ T', R₁ ≠ R₂ → R₁.Disjoint R₂ := by
      intro R₁ h1 R₂ h2 hne x hx1 hx2
      rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
        rcases Finset.mem_insert.mp h2 with rfl | h2'
      · exact hne rfl
      · have hx1' := hQ'_fin ▸ List.mem_toFinset.mpr hx1
        rcases Finset.mem_insert.mp hx1' with rfl | hxQ
        · exact hLnotU (Finset.mem_biUnion.mpr
            ⟨R₂, Finset.mem_of_mem_erase h2', List.mem_toFinset.mpr hx2⟩)
        · exact hdisj Q hQT R₂ (Finset.mem_of_mem_erase h2') (Finset.ne_of_mem_erase h2').symm
            (List.mem_toFinset.mp hxQ) hx2
      · have hx2' := hQ'_fin ▸ List.mem_toFinset.mpr hx2
        rcases Finset.mem_insert.mp hx2' with rfl | hxQ
        · exact hLnotU (Finset.mem_biUnion.mpr
            ⟨R₁, Finset.mem_of_mem_erase h1', List.mem_toFinset.mpr hx1⟩)
        · exact hdisj R₁ (Finset.mem_of_mem_erase h1') Q hQT (Finset.ne_of_mem_erase h1')
            hx1 (List.mem_toFinset.mp hxQ)
      · exact hdisj R₁ (Finset.mem_of_mem_erase h1') R₂ (Finset.mem_of_mem_erase h2') hne hx1 hx2
    have hT'_rem : ∀ L' ∈ G.edges \ T'.biUnion List.toFinset,
        G.src L' = G.tgt L' ∧
          ∃ e' ∈ T'.biUnion List.toFinset, G.src e' = G.src L' ∨ G.tgt e' = G.src L' := by
      intro L' hL'
      rw [hU', Finset.mem_sdiff, Finset.mem_insert, not_or] at hL'
      obtain ⟨hloop', e', he', hest'⟩ := hrem L' (Finset.mem_sdiff.mpr ⟨hL'.1, hL'.2.2⟩)
      exact ⟨hloop', e', hU' ▸ Finset.mem_insert_of_mem he', hest'⟩
    have hT'_card : T'.card = T.card := by
      rw [Finset.card_insert_of_notMem hQ'_not_er, Finset.card_erase_of_mem hQT]
      have hpos : 0 < T.card := Finset.card_pos.mpr ⟨Q, hQT⟩
      omega
    exact (ih T' hcard_rem hT'_tr hT'_disj hT'_rem).trans hT'_card.le

/-! ### Lemma 5.11 (`lem:M-cover`) -/

section Lemma511

variable [DecidableEq α] {S : Finset (List α)} {g : List α}

/-- Every trail in `D.localEdges P` lies in the same weak component of `𝒢(S)` as `P`. -/
private theorem localEdges_subset_compTrails (hS : IsKInstance 3 S) (D : ThreeGreedyDecomp S g)
    {E' : Finset (List α)} (hE' : E' ∈ (deBruijnSubgraph 3 S).weakComponentEdgeSets)
    {P : List (List α)} (hP : P ∈ D.connectors) (hPc : P ∈ D.compTrails E') :
    D.localEdges P ⊆ D.compTrails E' := by
  intro e he
  rcases D.mem_localEdges_iff.mp he with rfl | ⟨p, hp, hep⟩ | ⟨p, hp, hep⟩ | hL
  · exact hPc
  · obtain ⟨hp_all, hp_end, hp_own⟩ := D.mem_endpointBundlesAt_iff.mp hp
    have hspec := D.endpointOwner_spec hp_end
    rw [hp_own] at hspec
    have hv_in : ∃ v, v ∈ trailVertexSet D.a₀ P ∧ v ∈ D.bundleVertices p := by
      rcases hspec.2 with h0 | hL
      · exact ⟨_, mem_trailVertexSet_iff.mpr ⟨0, Nat.zero_le _, rfl⟩, h0⟩
      · exact ⟨_, mem_trailVertexSet_iff.mpr ⟨P.length, le_rfl, rfl⟩, hL⟩
    obtain ⟨v, hvP, hvB⟩ := hv_in
    obtain ⟨Q, hQb, hvQ⟩ := D.mem_bundleVertices_iff.mp hvB
    have hQc : Q ∈ D.compTrails E' := D.mem_compTrails_of_vertex_mem hS hE'
      (D.mem_cStar_iff.mp (D.mem_bundle_iff.mp hQb).1).1 hvQ
      (D.trailVertexSet_subset_comp_vertices hS hPc hvP)
    exact D.bundle_union_loops_subset_compTrails hS hE' hp_all hQb hQc hep
  · obtain ⟨hp_all, ht, hne, htargetP⟩ := D.mem_internalBundlesAt_iff.mp hp
    have hspec := D.internalTarget_spec ht hne
    have hvP : trailVertex D.a₀ P (D.internalTarget p).2 ∈ trailVertexSet D.a₀ P :=
      mem_trailVertexSet_iff.mpr ⟨(D.internalTarget p).2, le_of_lt (htargetP ▸ hspec.2.2.1), rfl⟩
    have hvB : trailVertex D.a₀ P (D.internalTarget p).2 ∈ D.bundleVertices p :=
      htargetP ▸ hspec.2.2.2
    obtain ⟨Q, hQb, hvQ⟩ := D.mem_bundleVertices_iff.mp hvB
    have hQc : Q ∈ D.compTrails E' := D.mem_compTrails_of_vertex_mem hS hE'
      (D.mem_cStar_iff.mp (D.mem_bundle_iff.mp hQb).1).1 hvQ
      (D.trailVertexSet_subset_comp_vertices hS hPc hvP)
    exact D.bundle_union_loops_subset_compTrails hS hE' hp_all hQb hQc hep
  · obtain ⟨hLass, hLmiso⟩ := D.mem_mIsoLoopsAt_iff.mp hL
    obtain ⟨hLni, hLP⟩ := D.mem_assignedLoopsAt_iff.mp hLass
    have hspec := D.assignTarget_spec hLni
    have hLC : e ∈ D.C := (D.mem_loops_iff.mp (D.isMIsoLoop_iff.mp hLmiso).1).1
    have hvL : trailVertex D.a₀ e 0 ∈ trailVertexSet D.a₀ e :=
      mem_trailVertexSet_iff.mpr ⟨0, Nat.zero_le _, rfl⟩
    have hvP : trailVertex D.a₀ e 0 ∈ trailVertexSet D.a₀ P := by
      rw [← hspec.2.2.2, hLP]
      exact mem_trailVertexSet_iff.mpr ⟨(D.assignTarget e).2, le_of_lt (hLP ▸ hspec.2.2.1), rfl⟩
    exact D.mem_compTrails_of_vertex_mem hS hE' hLC hvL
      (D.trailVertexSet_subset_comp_vertices hS hPc hvP)

/-- Distinct connectors have disjoint `localEdges` sets. -/
private theorem disjoint_localEdges (D : ThreeGreedyDecomp S g)
    {P₁ P₂ : List (List α)} (hP₁ : P₁ ∈ D.connectors) (hP₂ : P₂ ∈ D.connectors) (hne : P₁ ≠ P₂) :
    Disjoint (D.localEdges P₁) (D.localEdges P₂) := by
  have hconn_not_bundle : ∀ P ∈ D.connectors, ∀ p, P ∉ D.bundle p ∪ D.bundleLoops p := by
    intro P hP p hPin
    rcases Finset.mem_union.mp hPin with hPb | hPl
    · obtain ⟨hPc, hcl, hδ, _⟩ := D.mem_bundle_iff.mp hPb
      have hPtr := D.isTrail_of_mem_C (D.mem_cStar_iff.mp hPc).1
      rcases (D.mem_connectors_iff.mp hP).2 with ho | hpos
      · exact ((deBruijnSubgraph 3 S).isOpenTrail_iff_not_isClosedTrail
          ((deBruijnSubgraph 3 S).isTrail_iff.mp hPtr).1).mp ho hcl
      · omega
    · obtain ⟨_, _, hL⟩ := D.mem_bundleLoops_iff.mp hPl
      exact Finset.disjoint_left.mp D.disjoint_cStar_loops (D.mem_connectors_iff.mp hP).1
        (D.nonIsoLoops_subset_loops (D.mem_assignedLoopsAt_iff.mp hL).1)
  have hbundle_not_miso : ∀ P ∈ D.connectors, ∀ p, ∀ e ∈ D.bundle p ∪ D.bundleLoops p,
      e ∉ D.mIsoLoopsAt P := by
    intro P hP p e he hm
    obtain ⟨hLass, hLm⟩ := D.mem_mIsoLoopsAt_iff.mp hm
    rcases Finset.mem_union.mp he with hb | hl
    · exact Finset.disjoint_left.mp D.disjoint_cStar_loops (D.mem_bundle_iff.mp hb).1
        (D.isMIsoLoop_iff.mp hLm).1
    · obtain ⟨R, hRb, hLR⟩ := D.mem_bundleLoops_iff.mp hl
      have hPR : P = R :=
        (D.mem_assignedLoopsAt_iff.mp hLass).2.symm.trans (D.mem_assignedLoopsAt_iff.mp hLR).2
      exact hconn_not_bundle P hP p (Finset.mem_union_left _ (hPR ▸ hRb))
  rw [Finset.disjoint_left]
  intro e he1 he2
  rcases D.mem_localEdges_iff.mp he1 with rfl | ⟨p₁, hp₁, h1⟩ | ⟨p₁, hp₁, h1⟩ | h1 <;>
    rcases D.mem_localEdges_iff.mp he2 with heq | ⟨p₂, hp₂, h2⟩ | ⟨p₂, hp₂, h2⟩ | h2
  · exact hne heq
  · exact hconn_not_bundle e hP₁ p₂ h2
  · exact hconn_not_bundle e hP₁ p₂ h2
  · exact Finset.disjoint_left.mp D.disjoint_cStar_loops (D.mem_connectors_iff.mp hP₁).1
      (D.isMIsoLoop_iff.mp (D.mem_mIsoLoopsAt_iff.mp h2).2).1
  · exact hconn_not_bundle P₂ hP₂ p₁ (heq ▸ h1)
  · have hpne : p₁ ≠ p₂ := fun h ↦ hne
      ((D.mem_endpointBundlesAt_iff.mp hp₁).2.2.symm.trans
        (h ▸ (D.mem_endpointBundlesAt_iff.mp hp₂).2.2))
    exact Finset.disjoint_left.mp (D.disjoint_bundle_union_loops hpne) h1 h2
  · have hpne : p₁ ≠ p₂ := fun h ↦
      (D.mem_internalBundlesAt_iff.mp hp₂).2.2.1 (h ▸ (D.mem_endpointBundlesAt_iff.mp hp₁).2.1)
    exact Finset.disjoint_left.mp (D.disjoint_bundle_union_loops hpne) h1 h2
  · exact hbundle_not_miso P₂ hP₂ p₁ e h1 h2
  · exact hconn_not_bundle P₂ hP₂ p₁ (heq ▸ h1)
  · have hpne : p₁ ≠ p₂ := fun h ↦
      (D.mem_internalBundlesAt_iff.mp hp₁).2.2.1 (h.symm ▸ (D.mem_endpointBundlesAt_iff.mp hp₂).2.1)
    exact Finset.disjoint_left.mp (D.disjoint_bundle_union_loops hpne) h1 h2
  · have hpne : p₁ ≠ p₂ := fun h ↦ hne
      ((D.mem_internalBundlesAt_iff.mp hp₁).2.2.2.symm.trans
        (h ▸ (D.mem_internalBundlesAt_iff.mp hp₂).2.2.2))
    exact Finset.disjoint_left.mp (D.disjoint_bundle_union_loops hpne) h1 h2
  · exact hbundle_not_miso P₂ hP₂ p₁ e h1 h2
  · exact Finset.disjoint_left.mp D.disjoint_cStar_loops (D.mem_connectors_iff.mp hP₂).1
      (heq ▸ (D.isMIsoLoop_iff.mp (D.mem_mIsoLoopsAt_iff.mp h1).2).1)
  · exact hbundle_not_miso P₁ hP₁ p₂ e h2 h1
  · exact hbundle_not_miso P₁ hP₁ p₂ e h2 h1
  · exact hne
      ((D.mem_assignedLoopsAt_iff.mp (D.mem_mIsoLoopsAt_iff.mp h1).1).2.symm.trans
        (D.mem_assignedLoopsAt_iff.mp (D.mem_mIsoLoopsAt_iff.mp h2).1).2)

/-- **Lemma 5.11 (`lem:M-cover`)**:
`D.M.trailCoverNum ≤ 2 * D.totalBudget + 2 * (deBruijnSubgraph 3 S).trailCoverNum`. -/
theorem M_trailCoverNum_le (hS : IsKInstance 3 S) (D : ThreeGreedyDecomp S g) :
    D.M.trailCoverNum ≤ 2 * D.totalBudget + 2 * (deBruijnSubgraph 3 S).trailCoverNum := by
  classical
  set G := deBruijnSubgraph 3 S
  -- Connector-free weak components of `G`
  let freeComps : Finset (Finset (List α)) :=
    G.weakComponentEdgeSets.filter fun E' ↦ ∀ P ∈ D.connectors, P ∉ D.compTrails E'
  -- Every trail `P ∈ D.C` lies in a unique weak component `E' ∈ G.weakComponentEdgeSets`
  have hcomp_of_C : ∀ P ∈ D.C, ∃ E' ∈ G.weakComponentEdgeSets, P ∈ D.compTrails E' := by
    intro P hPC
    have hPtr := D.isTrail_of_mem_C hPC
    obtain ⟨e₀, he₀P⟩ := List.exists_mem_of_ne_nil P (G.isTrail_iff.mp hPtr).1
    have he₀G : e₀ ∈ G.edges := (G.isTrail_iff.mp hPtr).2.2.1 e₀ he₀P
    refine ⟨G.componentEdges (G.src e₀), G.mem_weakComponentEdgeSets_iff.mpr ⟨e₀, he₀G, rfl⟩,
      D.mem_compTrails_iff.mpr ⟨hPC, fun e heP ↦ G.mem_componentEdges_iff.mpr
        ⟨(G.isTrail_iff.mp hPtr).2.2.1 e heP, G.weakReach_of_mem_isTrail hPtr he₀P heP⟩⟩⟩
  have hcomp_disj : ∀ E₁ ∈ G.weakComponentEdgeSets, ∀ E₂ ∈ G.weakComponentEdgeSets,
      E₁ ≠ E₂ → Disjoint (D.compTrails E₁) (D.compTrails E₂) := by
    intro E₁ h1 E₂ h2 hne
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    have hPtr := D.isTrail_of_mem_C (D.mem_compTrails_iff.mp hP1).1
    obtain ⟨e, heP⟩ := List.exists_mem_of_ne_nil P (G.isTrail_iff.mp hPtr).1
    exact Finset.disjoint_left.mp (G.disjoint_weakComponentEdgeSets h1 h2 hne)
      ((D.mem_compTrails_iff.mp hP1).2 e heP) ((D.mem_compTrails_iff.mp hP2).2 e heP)
  -- Pick a minimum trail cover `locCov P` of `D.M.restrict (D.localEdges P)` for each connector `P`
  let locCov : List (List α) → Finset (List (List (List α))) := fun P ↦
    Classical.choose (D.M.restrict (D.localEdges P)).exists_isTrailCover_min
  have hlocCov_spec : ∀ P,
      (D.M.restrict (D.localEdges P)).IsTrailCover (locCov P) ∧
      (locCov P).card = (D.M.restrict (D.localEdges P)).trailCoverNum :=
    fun P ↦ Classical.choose_spec (D.M.restrict (D.localEdges P)).exists_isTrailCover_min
  -- Pick a single covering trail `compTrail E'` in `D.M` for each `E' ∈ freeComps`
  let compTrail : Finset (List α) → List (List (List α)) := fun E' ↦
    if h : E' ∈ freeComps then
      Classical.choose (D.connector_free_component_single_M_trail hS
        (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2)
    else []
  have hcompTrail_spec : ∀ E' ∈ freeComps,
      D.M.IsTrail (compTrail E') ∧ (compTrail E').toFinset = D.compTrails E' := fun E' h ↦ by
    simp only [compTrail, h, ↓reduceDIte]
    exact Classical.choose_spec (D.connector_free_component_single_M_trail hS
      (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2)
  -- Helper: any trail in `locCov P` is a trail of `D.M` whose edges lie in `D.localEdges P`
  have hloc_trail : ∀ P ∈ D.connectors, ∀ Q ∈ locCov P,
      D.M.IsTrail Q ∧ ∀ e ∈ Q, e ∈ D.localEdges P := by
    intro P hP Q hQ
    have hQtr := ((D.M.restrict (D.localEdges P)).isTrailCover_iff.mp (hlocCov_spec P).1).1 Q hQ
    obtain ⟨hne, hnd, hmem, hch⟩ := (D.M.restrict (D.localEdges P)).isTrail_iff.mp hQtr
    simp only [FinMultidigraph.restrict_edges, FinMultidigraph.restrict_src,
      FinMultidigraph.restrict_tgt] at hmem hch
    exact ⟨D.M.isTrail_iff.mpr ⟨hne, hnd, fun e he ↦ by
      rw [D.M_edges]; exact D.localEdges_subset_C hP (hmem e he), hch⟩, hmem⟩
  -- Assemble the partial cover `T₀` of `D.M`
  let T₀ : Finset (List (List (List α))) :=
    D.connectors.biUnion locCov ∪ freeComps.image compTrail
  -- Edge set covered by `T₀`
  have hU_eq : T₀.biUnion List.toFinset =
      D.connectors.biUnion D.localEdges ∪ freeComps.biUnion D.compTrails := by
    ext e
    simp only [T₀, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨Q, ⟨P, hP, hQP⟩ | ⟨E', hE', rfl⟩, heQ⟩
      · exact Or.inl ⟨P, hP, (hloc_trail P hP Q hQP).2 e heQ⟩
      · exact Or.inr ⟨E', hE', (hcompTrail_spec E' hE').2 ▸ List.mem_toFinset.mpr heQ⟩
    · rintro (⟨P, hP, heP⟩ | ⟨E', hE', heE⟩)
      · obtain ⟨Q, hQP, heQ⟩ :=
          ((D.M.restrict (D.localEdges P)).isTrailCover_iff.mp (hlocCov_spec P).1).2.2 e
            (by rw [FinMultidigraph.restrict_edges]; exact heP)
        exact ⟨Q, Or.inl ⟨P, hP, hQP⟩, heQ⟩
      · exact ⟨compTrail E', Or.inr ⟨E', hE', rfl⟩,
          List.mem_toFinset.mp ((hcompTrail_spec E' hE').2.symm ▸ heE)⟩
  -- Every bundle `p ∈ D.allBundles` has `D.bundle p ∪ D.bundleLoops p ⊆ T₀.biUnion List.toFinset`
  have hbundle_covered : ∀ p ∈ D.allBundles,
      D.bundle p ∪ D.bundleLoops p ⊆ T₀.biUnion List.toFinset := by
    intro p hp
    obtain ⟨Q₀, hQ₀b⟩ := ((D.mem_allBundles_iff hS).mp hp).2
    obtain ⟨E', hE', hQ₀c⟩ := hcomp_of_C Q₀ (D.mem_cStar_iff.mp (D.mem_bundle_iff.mp hQ₀b).1).1
    rw [hU_eq]
    by_cases hfree : E' ∈ freeComps
    · intro e he
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨E', hfree, D.bundle_union_loops_subset_compTrails hS hE' hp hQ₀b hQ₀c he⟩)
    · have hex_conn : ∃ R ∈ D.connectors, R ∈ D.compTrails E' := by
        by_contra hnone; push Not at hnone
        exact hfree (Finset.mem_filter.mpr ⟨hE', hnone⟩)
      obtain ⟨R, hRconn, hRc⟩ := hex_conn
      have hRnot : R ∉ D.bundle p ∪ D.bundleLoops p := by
        intro hRin
        rcases Finset.mem_union.mp hRin with hRb | hRl
        · obtain ⟨hRc', hcl, hδ, _⟩ := D.mem_bundle_iff.mp hRb
          rcases (D.mem_connectors_iff.mp hRconn).2 with ho | hpos
          · exact ((G.isOpenTrail_iff_not_isClosedTrail
              (G.isTrail_iff.mp (D.isTrail_of_mem_C (D.mem_cStar_iff.mp hRc').1)).1).mp ho) hcl
          · omega
        · obtain ⟨_, _, hL⟩ := D.mem_bundleLoops_iff.mp hRl
          exact Finset.disjoint_left.mp D.disjoint_cStar_loops
            (D.mem_connectors_iff.mp hRconn).1
            (D.nonIsoLoops_subset_loops (D.mem_assignedLoopsAt_iff.mp hL).1)
      obtain ⟨P, hPconn, _, v, hvP, hvB⟩ :=
        D.exists_connector_sharing_vertex hS hE' hp hQ₀b hQ₀c hRc hRnot
      obtain ⟨i, hi, rfl⟩ := mem_trailVertexSet_iff.mp hvP
      have htouch : D.TouchesConnector p := D.touchesConnector_iff.mpr ⟨P, hPconn, i, hi, hvB⟩
      by_cases hend : D.IsEndpointBundle p
      · have hown := D.endpointOwner_spec hend
        intro e he
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨D.endpointOwner p, hown.1,
          D.mem_localEdges_iff.mpr (Or.inr (Or.inl ⟨p,
            D.mem_endpointBundlesAt_iff.mpr ⟨hp, hend, rfl⟩, he⟩))⟩)
      · have hspec := D.internalTarget_spec htouch hend
        intro e he
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(D.internalTarget p).1, hspec.1,
          D.mem_localEdges_iff.mpr (Or.inr (Or.inr (Or.inl ⟨p,
            D.mem_internalBundlesAt_iff.mpr ⟨hp, htouch, hend, rfl⟩, he⟩)))⟩)
  -- Every `P ∈ D.cStar` is already covered in `T₀.biUnion List.toFinset`
  have hcStar_covered : D.cStar ⊆ T₀.biUnion List.toFinset := by
    intro P hPc
    rcases D.cStar_mem_connectors_or_bundle hS hPc with hconn | ⟨p, hp, hPb⟩
    · rw [hU_eq]
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨P, hconn, D.mem_localEdges_iff.mpr (Or.inl rfl)⟩)
    · exact hbundle_covered p hp (Finset.mem_union_left _ hPb)
  -- Check hypotheses of `trailCoverNum_le_of_partial_cover_plus_loops`
  have hT₀_tr : ∀ Q ∈ T₀, D.M.IsTrail Q := by
    intro Q hQ
    rcases Finset.mem_union.mp hQ with h1 | h2
    · obtain ⟨P, hP, hQP⟩ := Finset.mem_biUnion.mp h1
      exact (hloc_trail P hP Q hQP).1
    · obtain ⟨E', hE', rfl⟩ := Finset.mem_image.mp h2
      exact (hcompTrail_spec E' hE').1
  have hT₀_disj : ∀ Q₁ ∈ T₀, ∀ Q₂ ∈ T₀, Q₁ ≠ Q₂ → Q₁.Disjoint Q₂ := by
    intro Q₁ h1 Q₂ h2 hne e he1 he2
    rcases Finset.mem_union.mp h1 with h1' | h1' <;> rcases Finset.mem_union.mp h2 with h2' | h2'
    · obtain ⟨P₁, hP₁, hQ1⟩ := Finset.mem_biUnion.mp h1'
      obtain ⟨P₂, hP₂, hQ2⟩ := Finset.mem_biUnion.mp h2'
      by_cases hPeq : P₁ = P₂
      · subst hPeq
        exact ((D.M.restrict (D.localEdges P₁)).isTrailCover_iff.mp (hlocCov_spec P₁).1).2.1
          Q₁ hQ1 Q₂ hQ2 hne he1 he2
      · exact Finset.disjoint_left.mp (disjoint_localEdges D hP₁ hP₂ hPeq)
          ((hloc_trail P₁ hP₁ Q₁ hQ1).2 e he1) ((hloc_trail P₂ hP₂ Q₂ hQ2).2 e he2)
    · obtain ⟨P₁, hP₁, hQ1⟩ := Finset.mem_biUnion.mp h1'
      obtain ⟨E₂, hE₂, rfl⟩ := Finset.mem_image.mp h2'
      obtain ⟨E₁, hE₁, hP₁c⟩ := hcomp_of_C P₁ (D.mem_cStar_iff.mp (D.mem_connectors_iff.mp hP₁).1).1
      have hEne : E₁ ≠ E₂ := fun h ↦ (Finset.mem_filter.mp hE₂).2 P₁ hP₁ (h ▸ hP₁c)
      exact Finset.disjoint_left.mp (hcomp_disj E₁ hE₁ E₂ (Finset.mem_filter.mp hE₂).1 hEne)
        (localEdges_subset_compTrails hS D hE₁ hP₁ hP₁c ((hloc_trail P₁ hP₁ Q₁ hQ1).2 e he1))
        ((hcompTrail_spec E₂ hE₂).2 ▸ List.mem_toFinset.mpr he2)
    · obtain ⟨E₁, hE₁, rfl⟩ := Finset.mem_image.mp h1'
      obtain ⟨P₂, hP₂, hQ2⟩ := Finset.mem_biUnion.mp h2'
      obtain ⟨E₂, hE₂, hP₂c⟩ := hcomp_of_C P₂ (D.mem_cStar_iff.mp (D.mem_connectors_iff.mp hP₂).1).1
      have hEne : E₁ ≠ E₂ := fun h ↦ (Finset.mem_filter.mp hE₁).2 P₂ hP₂ (h.symm ▸ hP₂c)
      exact Finset.disjoint_left.mp (hcomp_disj E₁ (Finset.mem_filter.mp hE₁).1 E₂ hE₂ hEne)
        ((hcompTrail_spec E₁ hE₁).2 ▸ List.mem_toFinset.mpr he1)
        (localEdges_subset_compTrails hS D hE₂ hP₂ hP₂c ((hloc_trail P₂ hP₂ Q₂ hQ2).2 e he2))
    · obtain ⟨E₁, hE₁, rfl⟩ := Finset.mem_image.mp h1'
      obtain ⟨E₂, hE₂, rfl⟩ := Finset.mem_image.mp h2'
      have hEne : E₁ ≠ E₂ := fun h ↦ hne (h ▸ rfl)
      exact Finset.disjoint_left.mp
        (hcomp_disj E₁ (Finset.mem_filter.mp hE₁).1 E₂ (Finset.mem_filter.mp hE₂).1 hEne)
        ((hcompTrail_spec E₁ hE₁).2 ▸ List.mem_toFinset.mpr he1)
        ((hcompTrail_spec E₂ hE₂).2 ▸ List.mem_toFinset.mpr he2)
  have hrem : ∀ L ∈ D.M.edges \ T₀.biUnion List.toFinset,
      D.M.src L = D.M.tgt L ∧
        ∃ e ∈ T₀.biUnion List.toFinset, D.M.src e = D.M.src L ∨ D.M.tgt e = D.M.src L := by
    intro L hL
    obtain ⟨hLC, hLnotU⟩ := Finset.mem_sdiff.mp hL
    rw [D.M_edges] at hLC
    have hLloops : L ∈ D.loops :=
      (Finset.mem_union.mp (D.cStar_union_loops ▸ hLC)).resolve_left
        (fun hc ↦ hLnotU (hcStar_covered hc))
    obtain ⟨a, ha⟩ := (isLoop_iff_exists_triple hS (D.isTrail_of_mem_C hLC)).mp
      (D.mem_loops_iff.mp hLloops).2
    have hLsrc : D.M.src L = a := by simp [ha]
    have hLtgt : D.M.tgt L = a := by simp [ha]
    -- `L` cannot be isolated in `ℳ`
    have hnot_miso : ¬ D.IsMIsoLoop L := by
      intro hmiso
      by_cases hiso : L ∈ D.isoLoops
      · obtain ⟨E', hE', hLc⟩ := hcomp_of_C L hLC
        have hE'_eq : E' = {[a, a, a]} := by
          have haE : [a, a, a] ∈ E' := (D.mem_compTrails_iff.mp hLc).2 [a, a, a] (by simp [ha])
          obtain ⟨e₂, _, rfl⟩ := G.mem_weakComponentEdgeSets_iff.mp hE'
          rw [G.componentEdges_eq_of_weakReach (G.mem_componentEdges_iff.mp haE).2]
          simpa [G, deBruijnSubgraph_src] using D.isoLoop_componentEdges hS hiso ha
        have hE'_free : E' ∈ freeComps := by
          refine Finset.mem_filter.mpr ⟨hE', fun P hP hPc ↦ ?_⟩
          have hPC := (D.mem_compTrails_iff.mp hPc).1
          obtain ⟨e, heP⟩ :=
            List.exists_mem_of_ne_nil P (G.isTrail_iff.mp (D.isTrail_of_mem_C hPC)).1
          have he_eq : e = [a, a, a] :=
            Finset.mem_singleton.mp (hE'_eq ▸ (D.mem_compTrails_iff.mp hPc).2 e heP)
          have hPneL : P ≠ L := fun h ↦ Finset.disjoint_left.mp D.disjoint_cStar_loops
            (D.mem_connectors_iff.mp hP).1 (h ▸ hLloops)
          have hcov := G.isTrailCover_iff.mp (G.isMaximalTrailCover_iff.mp D.maxTrailCover).1
          exact hcov.2.1 P hPC L hLC hPneL (he_eq ▸ heP) (by simp [ha])
        exact hLnotU (hU_eq ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨E', hE'_free, hLc⟩))
      · have hni : L ∈ D.nonIsoLoops := D.mem_nonIsoLoops_iff.mpr (by
          by_contra h; exact hiso (D.mem_isoLoops_iff.mpr ⟨hLloops, h⟩))
        have hspec := D.assignTarget_spec hni
        set P := (D.assignTarget L).1
        have hLass : L ∈ D.assignedLoopsAt P := D.mem_assignedLoopsAt_iff.mpr ⟨hni, rfl⟩
        rcases D.cStar_mem_connectors_or_bundle hS hspec.1 with hconn | ⟨p, hp, hPb⟩
        · exact hLnotU (hU_eq ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨P, hconn, D.mem_localEdges_iff.mpr
              (Or.inr (Or.inr (Or.inr (D.mem_mIsoLoopsAt_iff.mpr ⟨hLass, hmiso⟩))))⟩))
        · exact hLnotU (hbundle_covered p hp (Finset.mem_union_right _
            (D.mem_bundleLoops_iff.mpr ⟨P, hPb, hLass⟩)))
    have hex_inc : ∃ e ∈ D.C, e ≠ L ∧ (D.M.src e = D.M.src L ∨ D.M.tgt e = D.M.src L) := by
      by_contra hnone; push Not at hnone
      exact hnot_miso (D.isMIsoLoop_iff.mpr ⟨hLloops, fun e he hne ↦ hnone e he hne⟩)
    obtain ⟨e, heC, hene, hest⟩ := hex_inc
    have he_cStar : e ∈ D.cStar := by
      rcases Finset.mem_union.mp (D.cStar_union_loops ▸ heC) with hs | hl
      · exact hs
      · exfalso
        obtain ⟨b, hb⟩ := (isLoop_iff_exists_triple hS (D.isTrail_of_mem_C heC)).mp
          (D.mem_loops_iff.mp hl).2
        rw [hLsrc] at hest
        have hba : b = a := by
          rcases hest with h | h <;> simpa [hb] using h
        exact hene (hb.trans (by rw [hba, ha]))
    exact ⟨hLsrc.trans hLtgt.symm, e, hcStar_covered he_cStar, hest⟩
  have htau_le : D.M.trailCoverNum ≤ T₀.card :=
    trailCoverNum_le_of_partial_cover_plus_loops D.M T₀ hT₀_tr hT₀_disj hrem
  -- Bound `T₀.card` component by component via Lemmas 5.10 and 5.5
  let connIn : Finset (List α) → Finset (List (List α)) :=
    fun E' ↦ D.connectors.filter fun P ↦ P ∈ D.compTrails E'
  have hpart_conn : D.connectors = G.weakComponentEdgeSets.biUnion connIn := by
    ext P
    simp only [connIn, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hP
      obtain ⟨E', hE', hPc⟩ := hcomp_of_C P (D.mem_cStar_iff.mp (D.mem_connectors_iff.mp hP).1).1
      exact ⟨E', hE', hP, hPc⟩
    · rintro ⟨_, _, hP, _⟩; exact hP
  have hdisj_conn : ∀ E₁ ∈ G.weakComponentEdgeSets, ∀ E₂ ∈ G.weakComponentEdgeSets,
      E₁ ≠ E₂ → Disjoint (connIn E₁) (connIn E₂) := by
    intro E₁ h1 E₂ h2 hne
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    exact Finset.disjoint_left.mp (hcomp_disj E₁ h1 E₂ h2 hne)
      (Finset.mem_filter.mp hP1).2 (Finset.mem_filter.mp hP2).2
  have hT₀_card_le : T₀.card ≤
      (∑ P ∈ D.connectors, (locCov P).card) + freeComps.card := by
    have h1 : T₀.card ≤ (D.connectors.biUnion locCov).card + (freeComps.image compTrail).card :=
      Finset.card_union_le _ _
    have h2 := Finset.card_biUnion_le (s := D.connectors) (t := locCov)
    have h3 := Finset.card_image_le (s := freeComps) (f := compTrail)
    omega
  have hsum_loc : ∑ P ∈ D.connectors, (locCov P).card =
      ∑ E' ∈ G.weakComponentEdgeSets, ∑ P ∈ connIn E', (locCov P).card := by
    conv_lhs => rw [hpart_conn]
    exact Finset.sum_biUnion fun E₁ h1 E₂ h2 hne ↦ hdisj_conn E₁ h1 E₂ h2 hne
  have hfree_sum : freeComps.card =
      ∑ E' ∈ G.weakComponentEdgeSets, if E' ∈ freeComps then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  have hcomp_bound : ∀ E' ∈ G.weakComponentEdgeSets,
      (∑ P ∈ connIn E', (locCov P).card) + (if E' ∈ freeComps then 1 else 0) ≤
        2 * (∑ P ∈ connIn E', D.budget P) + 2 * max (G.restrict E').posImbalance 1 := by
    intro E' hE'
    by_cases hfree : E' ∈ freeComps
    · have hempty : connIn E' = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro P hP
        exact (Finset.mem_filter.mp hfree).2 P (Finset.mem_filter.mp hP).1
          (Finset.mem_filter.mp hP).2
      simp only [hempty, Finset.sum_empty, hfree, ↓reduceIte]
      omega
    · simp only [hfree, ↓reduceIte, add_zero]
      have hper : ∀ P ∈ connIn E',
          (locCov P).card ≤ 2 * D.budget P + if G.IsOpenTrail P then 2 else 0 := by
        intro P hP
        have hPconn := (Finset.mem_filter.mp hP).1
        rw [(hlocCov_spec P).2]
        have hloc := local_connector_cover hS D hPconn
        split_ifs with ho
        · exact hloc.1 ho
        · have hPtr := D.isTrail_of_mem_C (D.mem_cStar_iff.mp (D.mem_connectors_iff.mp hPconn).1).1
          have hcl : G.IsClosedTrail P := by
            by_contra hnc
            exact ho ((G.isOpenTrail_iff_not_isClosedTrail (G.isTrail_iff.mp hPtr).1).mpr hnc)
          have := hloc.2 hcl; omega
      have hsum_per := Finset.sum_le_sum hper
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_per
      have hopen_eq : (∑ P ∈ connIn E', if G.IsOpenTrail P then 2 else 0) =
          2 * (G.componentOpenTrails D.C E').card := by
        have h1 : ∑ P ∈ connIn E', (if G.IsOpenTrail P then 2 else 0) =
            ∑ P ∈ connIn E', 2 * (if G.IsOpenTrail P then 1 else 0) :=
          Finset.sum_congr rfl fun P _ ↦ by split_ifs <;> rfl
        rw [h1, ← Finset.mul_sum, ← Finset.card_filter]
        congr 1; congr 1
        ext P
        simp only [connIn, Finset.mem_filter, D.mem_connectors_iff, D.mem_cStar_iff,
          D.mem_compTrails_iff, G.mem_componentOpenTrails_iff]
        tauto
      rw [hopen_eq, G.card_openTrails_in_component D.maxTrailCover hE'] at hsum_per
      omega
  have hsum_all := Finset.sum_le_sum hcomp_bound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← hsum_loc, ← hfree_sum, ← G.trailCoverNum_eq_sum_weakComponents] at hsum_all
  have hbud_sum : ∑ E' ∈ G.weakComponentEdgeSets, ∑ P ∈ connIn E', D.budget P ≤ D.totalBudget := by
    rw [← Finset.sum_biUnion (fun E₁ h1 E₂ h2 hne ↦ hdisj_conn E₁ h1 E₂ h2 hne), ← hpart_conn,
      D.totalBudget_eq_sum]
    exact Finset.sum_le_sum_of_subset fun P hP ↦ (D.mem_connectors_iff.mp hP).1
  omega

end Lemma511

/-! ### Theorem 5.1 (`thm:rho3-upper`) and Corollary `ρ₃ = 9 / 5` -/

/-- **Theorem 5.1 (`thm:rho3-upper`, integer form)**: for every `3`-SCS instance `S` and every
greedy output `g`, `5 * g.length < 9 * optLen S`. -/
theorem five_mul_greedy_lt_nine_mul_optLen {S : Finset (List α)} {g : List α}
    (hS : IsKInstance 3 S) (hg : GreedyOutput S g) :
    5 * g.length < 9 * optLen S := by
  classical
  obtain ⟨D⟩ := exists_threeGreedyDecomp hS hg
  have hlen := D.length_eq
  have hκ := D.κ₁_le_card
  have h54 := two_mul_kappa1_le_kappa2_add_tau_M hS D
  have h56 := two_mul_kappa2_add_sigma_le hS D
  have h511 := M_trailCoverNum_le hS D
  have h52 := optLen_ge_card_add_tau_add_one hS
  omega

/-- **Theorem 5.1 (`thm:rho3-upper`, pointwise ratio form)**: for every `3`-SCS instance `S` and
every greedy output `g`, `(g.length : ℝ) / optLen S < 9 / 5`. -/
theorem greedy_ratio_lt_nine_fifths {S : Finset (List α)} {g : List α}
    (hS : IsKInstance 3 S) (hg : GreedyOutput S g) :
    (g.length : ℝ) / (optLen S : ℝ) < 9 / 5 := by
  have hnat := five_mul_greedy_lt_nine_mul_optLen hS hg
  have hopt_pos : (0 : ℝ) < (optLen S : ℝ) := by
    have h1 := optLen_ge_card_add_tau_add_one hS
    exact_mod_cast (by omega : 0 < optLen S)
  rw [div_lt_div_iff₀ hopt_pos (by norm_num : (0 : ℝ) < 5)]
  exact_mod_cast (by omega : g.length * 5 < 9 * optLen S)

/-- **Theorem 5.1 (`thm:rho3-upper`, supremum form)**: `ρ₃ ≤ 9 / 5`. -/
theorem approxRatio_three_le : approxRatio 3 ≤ (9 : ℝ) / 5 :=
  approxRatio_le_of_forall fun _ _ _ _ hS hg ↦ (greedy_ratio_lt_nine_fifths hS hg).le

/-- **Exact approximation ratio for length-3 strings**: combining Theorem 4.1 (`9 / 5 ≤ ρ₃`) and
Theorem 5.1 (`ρ₃ ≤ 9 / 5`) yields `ρ₃ = 9 / 5`. -/
theorem approxRatio_three_eq : approxRatio 3 = (9 : ℝ) / 5 :=
  le_antisymm approxRatio_three_le approxRatio_three_ge

/-! ### Unconditional non-degenerate joint-hypothesis witnesses -/

/-- Non-degenerate witness showing that the hypotheses of Theorem 5.1 (`IsKInstance 3` and
`GreedyOutput`) are jointly satisfied by the `t = 1` instance of Theorem 4.1 (`|g| = 9`,
`OPT(S) ≤ 7`, witnessing `5 * |g| < 9 * OPT(S)`). -/
theorem witness_three_scs_instance :
    ∃ (S : Finset (List (Sym3 1))) (g : List (Sym3 1)),
      IsKInstance 3 S ∧ GreedyOutput S g ∧ g.length = 9 ∧ optLen S ≤ 7 ∧
        5 * g.length < 9 * optLen S := by
  obtain ⟨g, hg, hglen⟩ := exists_greedyOutput_inst3 (t := 1) (by omega)
  have hS : IsKInstance 3 (inst3 1) := isKInstance_inst3 (by omega)
  exact ⟨inst3 1, g, hS, hg, hglen, optLen_inst3_le 1,
    five_mul_greedy_lt_nine_mul_optLen hS hg⟩

/-- Non-degenerate witness showing that the hypotheses of Lemma 2.3 (`lem:eulerian-optimum`) are
jointly satisfied on a balanced weakly connected length-3 de Bruijn instance (`S = {[0,0,1],
[0,1,0], [1,0,0]}` of cardinality 3, with `optLen S = 5`). -/
theorem witness_eulerian_optimum :
    ∃ S : Finset (List (Fin 2)),
      IsKInstance 3 S ∧
      (deBruijnSubgraph 3 S).IsWeaklyConnected ∧
      (deBruijnSubgraph 3 S).IsBalanced ∧
      S.card = 3 ∧
      optLen S = 5 := by
  let e₀ : List (Fin 2) := [0, 0, 1]
  let e₁ : List (Fin 2) := [0, 1, 0]
  let e₂ : List (Fin 2) := [1, 0, 0]
  let S : Finset (List (Fin 2)) := {e₀, e₁, e₂}
  have hS : IsKInstance 3 S := isKInstance_iff.mpr
    ⟨⟨e₀, by simp [S]⟩, fun s hs ↦ by
      simp only [S, e₀, e₁, e₂, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> rfl⟩
  have hcard : S.card = 3 := by decide
  set G := deBruijnSubgraph 3 S
  have he0 : e₀ ∈ G.edges := by simp [G, S]
  have he1 : e₁ ∈ G.edges := by simp [G, S]
  have he2 : e₂ ∈ G.edges := by simp [G, S]
  have h01 : G.WeakReach [0, 0] [0, 1] := by simpa [G, e₀] using G.weakReach_src_tgt he0
  have h12 : G.WeakReach [0, 1] [1, 0] := by simpa [G, e₁] using G.weakReach_src_tgt he1
  have hverts : G.vertices = {[0, 0], [0, 1], [1, 0]} := by
    ext v
    rw [G.mem_vertices_iff]
    simp only [G, deBruijnSubgraph_edges, deBruijnSubgraph_src, deBruijnSubgraph_tgt, S,
      Finset.mem_insert, Finset.mem_singleton, e₀, e₁, e₂]
    constructor
    · rintro ⟨e, rfl | rfl | rfl, rfl | rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨[0, 0, 1], Or.inl rfl, Or.inl rfl⟩
      · exact ⟨[0, 1, 0], Or.inr (Or.inl rfl), Or.inl rfl⟩
      · exact ⟨[1, 0, 0], Or.inr (Or.inr rfl), Or.inl rfl⟩
  have hwconn : G.IsWeaklyConnected := by
    rw [G.isWeaklyConnected_iff, hverts]
    refine ⟨⟨[0, 0], by simp⟩, fun u hu v hv ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact G.weakReach_refl _
    · exact h01
    · exact G.weakReach_trans h01 h12
    · exact G.weakReach_symm h01
    · exact G.weakReach_refl _
    · exact h12
    · exact G.weakReach_symm (G.weakReach_trans h01 h12)
    · exact G.weakReach_symm h12
    · exact G.weakReach_refl _
  have hbal : G.IsBalanced := by
    rw [G.isBalanced_iff]
    intro v
    rw [G.outDeg_eq_card_filter, G.inDeg_eq_card_filter]
    simp only [G, deBruijnSubgraph_edges, deBruijnSubgraph_src, deBruijnSubgraph_tgt, S,
      e₀, e₁, e₂]
    by_cases h1 : v = [0, 0]
    · subst h1; decide
    · by_cases h2 : v = [0, 1]
      · subst h2; decide
      · by_cases h3 : v = [1, 0]
        · subst h3; decide
        · have hfilter_empty : ∀ (f : List (Fin 2) → List (Fin 2)),
              (∀ x ∈ ({[0, 0, 1], [0, 1, 0], [1, 0, 0]} : Finset (List (Fin 2))), f x ≠ v) →
              (({[0, 0, 1], [0, 1, 0], [1, 0, 0]} : Finset (List (Fin 2))).filter
                fun x ↦ f x = v).card = 0 :=
            fun f hf ↦ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr hf)
          rw [hfilter_empty _ (by simp [Ne.symm h1, Ne.symm h2, Ne.symm h3]),
            hfilter_empty _ (by simp [Ne.symm h1, Ne.symm h2, Ne.symm h3])]
  have hopt : optLen S = 5 := by
    have := eulerian_optimum (k := 3) (by omega) hS hbal hwconn
    omega
  exact ⟨S, hS, hwconn, hbal, hcard, hopt⟩

end

end Papers.arxiv_2608_20018
