module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.TreedepthDPLeaf
public import Papers.arxiv_2607_13677.TreedepthDPPigeonhole

/-!
# Treedepth Dynamic Programming: Merge Transitions (`lem_merge_children`, `lem_merge_parent`)

This module completes the local transition lemmas of Section 4.4 of Yi-Jun Chang, Yi-Xuan Lee, and
Meng-Tsung Tsai, *"Local Certification of Vertex and Edge Connectivity"* (`arXiv:2607.13677`,
`main.tex:1102-1241`):

- `lem_merge_children` (`lem-merge-children`, `main.tex:1102-1214`): existence, soundness, and
  completeness of child-merge DP tables under `CheckMergeChildrenDP`;
- `splitIntervalAt`, `parentChildStates`, and `CheckMergeParentDP`: computable parent-promotion
  transition moving `v` from the child boundary `A(v) ∪ {v}` into the internal region `D(v)`;
- `lem_merge_parent` (`lem-merge-parent`, `main.tex:1217-1241`): existence, soundness, and
  completeness of parent DP tables under `CheckMergeParentDP`.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

section DPMerge

variable {V : Type*} {G : SimpleGraph V}

/-- Deduplicate a list of `PartialSol`s by keeping the first representative of each `slot`. -/
def dedupPartialSolsBySlot {α : Type*} [DecidableEq α] :
    List (PartialSol α) → List (PartialSol α) :=
  List.foldr (fun Q acc ↦ if acc.any (fun Q' ↦ Q'.slot == Q.slot) then acc else Q :: acc) []

/-- Specification of `dedupPartialSolsBySlot`: distinct `slot`s, subset of input, and every input
element has a representative with identical `slot`. -/
theorem dedupPartialSolsBySlot_spec {α : Type*} [DecidableEq α] (L : List (PartialSol α)) :
    ((dedupPartialSolsBySlot L).map PartialSol.slot).Nodup ∧
    (∀ Q ∈ dedupPartialSolsBySlot L, Q ∈ L) ∧
    (∀ Q ∈ L, ∃ Q' ∈ dedupPartialSolsBySlot L, Q'.slot = Q.slot) := by
  induction L with
  | nil => simp [dedupPartialSolsBySlot]
  | cons hd tl ih =>
    dsimp only [dedupPartialSolsBySlot] at ih ⊢
    simp only [List.foldr_cons]
    split_ifs with hany
    · obtain ⟨hnd, hsub, hcov⟩ := ih
      refine ⟨hnd, fun Q hQ ↦ List.mem_cons_of_mem _ (hsub Q hQ), fun Q hQ ↦ ?_⟩
      rcases List.mem_cons.mp hQ with rfl | htl
      · obtain ⟨Q', hQ', hslot⟩ := List.any_eq_true.mp hany
        exact ⟨Q', hQ', beq_iff_eq.mp hslot⟩
      · exact hcov Q htl
    · obtain ⟨hnd, hsub, hcov⟩ := ih
      refine ⟨?_, fun Q hQ ↦ ?_, fun Q hQ ↦ ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem ↦ ?_, hnd⟩
        obtain ⟨Q', hQ', hslot⟩ := List.mem_map.mp hmem
        exact hany (List.any_eq_true.mpr ⟨Q', hQ', beq_iff_eq.mpr hslot⟩)
      · rcases List.mem_cons.mp hQ with rfl | htl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub Q htl)
      · rcases List.mem_cons.mp hQ with rfl | htl
        · exact ⟨Q, List.mem_cons_self, rfl⟩
        · obtain ⟨Q', hQ', hslot⟩ := hcov Q htl
          exact ⟨Q', List.mem_cons_of_mem _ hQ', hslot⟩

/-- Helper: left-slot injectivity of `mergePartialSol` on valid partial solutions for a sublist
partition `(J₁, J₂)` of `J ⊆ patternIntervals π`. -/
private lemma slot_eq_left_of_merge_slot_eq {M : PlanarMap G} {t : ℕ}
    {anc : Fin t → V ⊕ Face M} {Int₁ : Set (V ⊕ Face M)}
    {π : CyclePattern t} {J₁ : List (ℕ × ℕ)}
    {Q₁ Q₁' Q₂ : PartialSol (V ⊕ Face M)}
    (hQ₁ : IsValidPartialSol M anc Int₁ π J₁ Q₁)
    (hQ₁' : IsValidPartialSol M anc Int₁ π J₁ Q₁')
    (hm_eq : (mergePartialSol (planarLocalAncInfo M anc) Q₁ Q₂).slot =
      (mergePartialSol (planarLocalAncInfo M anc) Q₁' Q₂).slot) :
    Q₁.slot = Q₁'.slot := by
  refine List.ext_getElem (hQ₁.slot_length.trans hQ₁'.slot_length.symm) fun k hk₁ hk₂ ↦ ?_
  have hk : k < π.len := by rw [← hQ₁.slot_length]; exact hk₁
  have h1 : Q₁.slot[k]?.join = Q₁.slot[k]'hk₁ := by rw [List.getElem?_eq_getElem hk₁]; rfl
  have h2 : Q₁'.slot[k]?.join = Q₁'.slot[k]'hk₂ := by rw [List.getElem?_eq_getElem hk₂]; rfl
  rw [← h1, ← h2]
  have hp1 := hQ₁.place k hk
  have hp1' := hQ₁'.place k hk
  cases hseq : π.seq[k]'hk with
  | some i => rw [hseq] at hp1 hp1'; exact hp1.trans hp1'.symm
  | none =>
    rw [hseq] at hp1 hp1'
    by_cases hex : ∃ I ∈ J₁, isInternalSlotOf π.len I k = true
    · rw [ite_eq_left hex] at hp1 hp1'
      obtain ⟨w, _, hw⟩ := hp1; obtain ⟨w', _, hw'⟩ := hp1'
      have hm_k := congrArg (fun L ↦ L[k]?.join) hm_eq
      simp only [mergePartialSol_slot, hQ₁.slot_length, hQ₁'.slot_length, List.getElem?_map,
        List.getElem?_range hk, Option.map_some, Option.join_some, hw, hw'] at hm_k
      rw [hw, hw', hm_k]
    · rw [ite_eq_right hex] at hp1 hp1'; exact hp1.trans hp1'.symm

/-- Helper: right-slot injectivity of `mergePartialSol` on valid partial solutions for a sublist
partition `(J₁, J₂)` of `J ⊆ patternIntervals π`. -/
private lemma slot_eq_right_of_merge_slot_eq {M : PlanarMap G} {t : ℕ}
    {anc : Fin t → V ⊕ Face M} {Int₁ Int₂ : Set (V ⊕ Face M)}
    {π : CyclePattern t} {J J₁ J₂ : List (ℕ × ℕ)}
    (hJsub : J.Sublist (patternIntervals π))
    (hpart : IsSublistPartition J J₁ J₂)
    {Q₁ Q₂ Q₂' : PartialSol (V ⊕ Face M)}
    (hQ₁ : IsValidPartialSol M anc Int₁ π J₁ Q₁)
    (hQ₂ : IsValidPartialSol M anc Int₂ π J₂ Q₂)
    (hQ₂' : IsValidPartialSol M anc Int₂ π J₂ Q₂')
    (hm_eq : (mergePartialSol (planarLocalAncInfo M anc) Q₁ Q₂).slot =
      (mergePartialSol (planarLocalAncInfo M anc) Q₁ Q₂').slot) :
    Q₂.slot = Q₂'.slot := by
  refine List.ext_getElem (hQ₂.slot_length.trans hQ₂'.slot_length.symm) fun k hk₁ hk₂ ↦ ?_
  have hk : k < π.len := by rw [← hQ₂.slot_length]; exact hk₁
  have h1 : Q₂.slot[k]?.join = Q₂.slot[k]'hk₁ := by rw [List.getElem?_eq_getElem hk₁]; rfl
  have h2 : Q₂'.slot[k]?.join = Q₂'.slot[k]'hk₂ := by rw [List.getElem?_eq_getElem hk₂]; rfl
  rw [← h1, ← h2]
  have hp1 := hQ₁.place k hk
  have hp2 := hQ₂.place k hk
  have hp2' := hQ₂'.place k hk
  cases hseq : π.seq[k]'hk with
  | some i => rw [hseq] at hp2 hp2'; exact hp2.trans hp2'.symm
  | none =>
    rw [hseq] at hp1 hp2 hp2'
    by_cases hex : ∃ I ∈ J₂, isInternalSlotOf π.len I k = true
    · have hnot1 : ¬ ∃ I ∈ J₁, isInternalSlotOf π.len I k = true := by
        rintro ⟨I₁, hI₁, hI₁k⟩
        obtain ⟨I₂, hI₂, hI₂k⟩ := hex
        have hne : I₁ ≠ I₂ := fun heq ↦ hpart.disj I₁ hI₁ (heq ▸ hI₂)
        have hf := isPatternInterval_disjoint_internal
          (hJsub.subset (hpart.sub₁.subset hI₁)) (hJsub.subset (hpart.sub₂.subset hI₂)) hne hI₁k
        rw [hf] at hI₂k; simp at hI₂k
      rw [ite_eq_right hnot1] at hp1
      have hm_k := congrArg (fun L ↦ L[k]?.join) hm_eq
      simp only [mergePartialSol_slot, hQ₁.slot_length, List.getElem?_map, List.getElem?_range hk,
        Option.map_some, Option.join_some, hp1] at hm_k
      exact hm_k
    · rw [ite_eq_right hex] at hp2 hp2'; exact hp2.trans hp2'.symm

/-- Helper: `mergePartialSol` is symmetric in `slot` when both inputs are valid on complementary
sublist partitions. -/
private lemma mergePartialSol_slot_comm {M : PlanarMap G} {t : ℕ}
    {anc : Fin t → V ⊕ Face M} {Int₁ Int₂ : Set (V ⊕ Face M)}
    {π : CyclePattern t} {J J₁ J₂ : List (ℕ × ℕ)}
    (hJsub : J.Sublist (patternIntervals π))
    (hpart : IsSublistPartition J J₁ J₂)
    {Q₁ Q₂ : PartialSol (V ⊕ Face M)}
    (hQ₁ : IsValidPartialSol M anc Int₁ π J₁ Q₁)
    (hQ₂ : IsValidPartialSol M anc Int₂ π J₂ Q₂) :
    (mergePartialSol (planarLocalAncInfo M anc) Q₁ Q₂).slot =
      (mergePartialSol (planarLocalAncInfo M anc) Q₂ Q₁).slot := by
  refine List.ext_getElem (by simp [mergePartialSol_slot, hQ₁.slot_length, hQ₂.slot_length])
    fun k hk₁ hk₂ ↦ ?_
  have hk : k < π.len := by simpa [mergePartialSol_slot, hQ₁.slot_length] using hk₁
  simp only [mergePartialSol_slot, hQ₁.slot_length, hQ₂.slot_length, List.getElem_map,
    List.getElem_range]
  have hp1 := hQ₁.place k hk
  have hp2 := hQ₂.place k hk
  cases hseq : π.seq[k]'hk with
  | some i => rw [hseq] at hp1 hp2; rw [hp1, hp2]
  | none =>
    rw [hseq] at hp1 hp2
    by_cases h1 : ∃ I ∈ J₁, isInternalSlotOf π.len I k = true
    · have h2 : ¬ ∃ I ∈ J₂, isInternalSlotOf π.len I k = true := by
        rintro ⟨I₂, hI₂, hI₂k⟩; obtain ⟨I₁, hI₁, hI₁k⟩ := h1
        have hne : I₁ ≠ I₂ := fun heq ↦ hpart.disj I₁ hI₁ (heq ▸ hI₂)
        have hf := isPatternInterval_disjoint_internal
          (hJsub.subset (hpart.sub₁.subset hI₁)) (hJsub.subset (hpart.sub₂.subset hI₂)) hne hI₁k
        rw [hf] at hI₂k; simp at hI₂k
      rw [ite_eq_left h1] at hp1; rw [ite_eq_right h2] at hp2
      obtain ⟨w, _, hw⟩ := hp1; rw [hw, hp2]
    · rw [ite_eq_right h1] at hp1
      cases hq2 : Q₂.slot[k]?.join <;> simp [hp1]

/-- **Lemma (`lem-merge-children`, `main.tex:1102-1214`)**:
given valid DP tables `T₁` (on `Int₁`) and `T₂` (on `Int₂`) with boundary `anc : Fin t → V ⊕ Face M`
where `Int₁, Int₂` are disjoint from `range anc`, pairwise disjoint, and non-adjacent in `R(G)`:
1. There exists `T` satisfying `CheckMergeChildrenDP (planarLocalAncInfo M anc) T₁ T₂ T`.
2. Every table `T` satisfying `CheckMergeChildrenDP (planarLocalAncInfo M anc) T₁ T₂ T` satisfies
   `IsValidDPTable M anc (Int₁ ∪ Int₂) T`. -/
theorem lem_merge_children [Finite V] (h3 : G.IsVertexConnected 3) {M : PlanarMap G}
    [DecidableEq (V ⊕ Face M)] {t : ℕ}
    {anc : Fin t → V ⊕ Face M}
    {Int₁ Int₂ : Set (V ⊕ Face M)}
    (hdisj_anc₁ : Disjoint (Set.range anc) Int₁)
    (hdisj_anc₂ : Disjoint (Set.range anc) Int₂)
    (hdisj_int : Disjoint Int₁ Int₂)
    (hno_edge : ∀ x ∈ Int₁, ∀ y ∈ Int₂, ¬ (augRadialGraph M).Adj x y)
    {T₁ T₂ : DPTable (V ⊕ Face M) t}
    (hT₁ : IsValidDPTable M anc Int₁ T₁) (hT₂ : IsValidDPTable M anc Int₂ T₂) :
    let info := planarLocalAncInfo M anc
    (∃ T : DPTable (V ⊕ Face M) t, CheckMergeChildrenDP info T₁ T₂ T) ∧
    (∀ T : DPTable (V ⊕ Face M) t,
      CheckMergeChildrenDP info T₁ T₂ T → IsValidDPTable M anc (Int₁ ∪ Int₂) T) := by
  classical
  intro info
  have hslot_merge_eq : ∀ {Q₁ Q₁' Q₂ Q₂' : PartialSol (V ⊕ Face M)},
      Q₁.slot = Q₁'.slot → Q₂.slot = Q₂'.slot →
      (mergePartialSol info Q₁ Q₂).slot = (mergePartialSol info Q₁' Q₂').slot := by
    intro Q₁ Q₁' Q₂ Q₂' h1 h2; simp [mergePartialSol_slot, h1, h2]
  constructor
  · let allParts (J : List (ℕ × ℕ)) : List (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
      J.sublists.map fun J₁ ↦ (J₁, J.filter fun I ↦ decide (I ∉ J₁))
    have hallParts_iff : ∀ {J : List (ℕ × ℕ)}, J.Nodup → ∀ {J₁ J₂ : List (ℕ × ℕ)},
        IsSublistPartition J J₁ J₂ ↔ (J₁, J₂) ∈ allParts J := by
      intro J hJnd J₁ J₂
      constructor
      · intro hpart
        have hJ₂_eq : J₂ = J.filter fun I ↦ decide (I ∉ J₁) := by
          refine eq_of_sublist_of_mem_iff hJnd hpart.sub₂ List.filter_sublist fun I ↦ ?_
          simp only [List.mem_filter, decide_eq_true_eq]
          constructor
          · intro h2; exact ⟨hpart.sub₂.subset h2, fun h1 ↦ hpart.disj I h1 h2⟩
          · rintro ⟨hIJ, hn1⟩
            exact (hpart.mem_iff I).mp hIJ |>.resolve_left hn1
        simp only [allParts, List.mem_map, Prod.mk.injEq]
        exact ⟨J₁, List.mem_sublists.mpr hpart.sub₁, rfl, hJ₂_eq.symm⟩
      · intro hmem
        simp only [allParts, List.mem_map, Prod.mk.injEq] at hmem
        obtain ⟨J₁', hsub, rfl, rfl⟩ := hmem
        refine ⟨List.mem_sublists.mp hsub, List.filter_sublist, fun I ↦ ?_, fun I h1 h2 ↦ ?_⟩
        · simp only [List.mem_filter, decide_eq_true_eq]
          constructor
          · intro hIJ
            by_cases h1 : I ∈ J₁'
            · exact Or.inl h1
            · exact Or.inr ⟨hIJ, h1⟩
          · rintro (h1 | ⟨hIJ, _⟩)
            · exact (List.mem_sublists.mp hsub).subset h1
            · exact hIJ
        · simp only [List.mem_filter, decide_eq_true_eq] at h2; exact h2.2 h1
    let rawMerges (sd : StateDesc t) : List (PartialSol (V ⊕ Face M)) :=
      if sd.2.Sublist (patternIntervals sd.1) then
        (allParts sd.2).flatMap fun p ↦
          (T₁.entries (sd.1, p.1)).flatMap fun Q₁ ↦
            (T₂.entries (sd.1, p.2)).map fun Q₂ ↦ mergePartialSol info Q₁ Q₂
      else []
    let entries (sd : StateDesc t) : List (PartialSol (V ⊕ Face M)) :=
      (dedupPartialSolsBySlot (rawMerges sd)).take dpTau
    let completeLens : Set ℕ :=
      {m : ℕ | ∃ (π : CyclePattern t) (J₁ J₂ : List (ℕ × ℕ)),
        IsSublistPartition (patternIntervals π) J₁ J₂ ∧
        ∃ Q₁ ∈ T₁.entries (π, J₁), ∃ Q₂ ∈ T₂.entries (π, J₂),
          let Q := mergePartialSol info Q₁ Q₂
          (∀ k < π.len, (Q.slot[k]?.join).isSome) ∧ isNonFacialComplete Q = true ∧ π.len = m}
    let ell : ℕ :=
      if hne : completeLens.Nonempty then min (min T₁.ell T₂.ell) (sInf completeLens)
      else min T₁.ell T₂.ell
    refine ⟨⟨entries, ell⟩, ⟨fun sd ↦ ?_, fun π J J₁ J₂ hJsub hpart ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · refine ⟨List.length_take_le _ _,
        ((dedupPartialSolsBySlot_spec _).1).sublist ((List.take_sublist _ _).map _), fun Q hQ ↦ ?_⟩
      have hQraw := (dedupPartialSolsBySlot_spec _).2.1 Q ((List.take_sublist _ _).subset hQ)
      dsimp only [rawMerges] at hQraw
      split_ifs at hQraw with hsub
      · simp only [List.mem_flatMap, List.mem_map] at hQraw
        obtain ⟨⟨J₁, J₂⟩, hp, Q₁, hQ₁, Q₂, hQ₂, rfl⟩ := hQraw
        have hJnd : sd.2.Nodup := (patternIntervals_nodup sd.1).sublist hsub
        exact ⟨hsub, J₁, J₂, (hallParts_iff hJnd).mpr hp, Q₁, hQ₁, Q₂, hQ₂, rfl⟩
      · simp at hQraw
    · by_cases hlt : (dedupPartialSolsBySlot (rawMerges (π, J))).length < dpTau
      · right
        intro Q₁ hQ₁ Q₂ hQ₂
        have hJnd : J.Nodup := (patternIntervals_nodup π).sublist hJsub
        have hmem_raw : mergePartialSol info Q₁ Q₂ ∈ rawMerges (π, J) := by
          simp only [rawMerges, hJsub, ↓reduceIte, List.mem_flatMap, List.mem_map]
          exact ⟨(J₁, J₂), (hallParts_iff hJnd).mp hpart, Q₁, hQ₁, Q₂, hQ₂, rfl⟩
        obtain ⟨Q, hQded, hslot⟩ := (dedupPartialSolsBySlot_spec _).2.2 _ hmem_raw
        refine ⟨Q, ?_, hslot⟩
        simpa [entries, List.take_of_length_le (le_of_lt hlt)] using hQded
      · left; simp [entries, List.length_take]; omega
    · dsimp only [ell]; split_ifs
      · exact le_trans (min_le_left _ _) (min_le_left _ _)
      · exact min_le_left _ _
    · dsimp only [ell]; split_ifs
      · exact le_trans (min_le_left _ _) (min_le_right _ _)
      · exact min_le_right _ _
    · dsimp only [ell]; have := hT₁.ell_le; split_ifs
      · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) this)
      · exact le_trans (min_le_left _ _) this
    · intro π J₁ J₂ hpart Q₁ hQ₁ Q₂ hQ₂
      dsimp only
      intro hcomp hnf
      have hmem : π.len ∈ completeLens := ⟨π, J₁, J₂, hpart, Q₁, hQ₁, Q₂, hQ₂, hcomp, hnf, rfl⟩
      dsimp only [ell]; rw [dite_eq_left_of_eq_true (eq_true ⟨_, hmem⟩)]
      exact le_trans (min_le_right _ _) (Nat.sInf_le hmem)
    · intro hlt
      dsimp only [ell] at hlt ⊢
      split_ifs at hlt ⊢ with hne
      · have hmin_lt : sInf completeLens < min T₁.ell T₂.ell := by omega
        have heq : min (min T₁.ell T₂.ell) (sInf completeLens) = sInf completeLens :=
          min_eq_right (le_of_lt hmin_lt)
        rw [heq]; exact Nat.sInf_mem hne
      · omega
  · -- Soundness & completeness of ANY table `T` passing `CheckMergeChildrenDP`.
    rintro T ⟨hT_ent, hT_cov, hell1, hell2, hell10, hell_comp, hell_wit⟩
    refine ⟨fun sd ↦ ?_, fun π J hJsub ↦ ?_, hell10, ?_, ?_⟩
    · -- 1. Entry validity
      obtain ⟨hlen, hnd, hmem⟩ := hT_ent sd
      refine ⟨hlen, hnd, fun Q hQ ↦ ?_⟩
      obtain ⟨hsub, J₁, J₂, hpart, Q₁, hQ₁, Q₂, hQ₂, rfl⟩ := hmem Q hQ
      exact ⟨hsub, mergePartialSol_valid hdisj_anc₁ hdisj_anc₂ hdisj_int hno_edge hsub hpart
        ((hT₁.entries_valid (sd.1, J₁)).2.2 Q₁ hQ₁).2 ((hT₂.entries_valid (sd.1, J₂)).2.2 Q₂ hQ₂).2⟩
    · -- 2. Truncation completeness
      by_cases hfull : (T.entries (π, J)).length = dpTau
      · exact Or.inl hfull
      · right
        intro Q hQ
        obtain ⟨J₁, J₂, hpart, Q₁, Q₂, hQ₁v, hQ₂v, hmerge_eq⟩ :=
          split_valid_partialSol hno_edge hJsub hQ
        have hJ₁sub : J₁.Sublist (patternIntervals π) := hpart.sub₁.trans hJsub
        have hJ₂sub : J₂.Sublist (patternIntervals π) := hpart.sub₂.trans hJsub
        have hcov := (hT_cov π J J₁ J₂ hJsub hpart).resolve_left hfull
        -- Both `T₁.entries (π, J₁)` and `T₂.entries (π, J₂)` are nonempty.
        have hT₁_ne : ∃ Q₁' ∈ T₁.entries (π, J₁), True := by
          rcases hT₁.entries_complete π J₁ hJ₁sub with hlen1 | hcov1
          · have hne : T₁.entries (π, J₁) ≠ [] := fun h ↦ by simp [h, dpTau_eq] at hlen1
            obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne; exact ⟨x, hx, trivial⟩
          · obtain ⟨x, hx, _⟩ := hcov1 Q₁ hQ₁v; exact ⟨x, hx, trivial⟩
        have hT₂_ne : ∃ Q₂' ∈ T₂.entries (π, J₂), True := by
          rcases hT₂.entries_complete π J₂ hJ₂sub with hlen2 | hcov2
          · have hne : T₂.entries (π, J₂) ≠ [] := fun h ↦ by simp [h, dpTau_eq] at hlen2
            obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne; exact ⟨x, hx, trivial⟩
          · obtain ⟨x, hx, _⟩ := hcov2 Q₂ hQ₂v; exact ⟨x, hx, trivial⟩
        -- Neither `T₁.entries (π, J₁)` nor `T₂.entries (π, J₂)` can have length `dpTau`!
        have hnot_full1 : (T₁.entries (π, J₁)).length ≠ dpTau := by
          intro hlen1
          obtain ⟨Q₂', hQ₂', _⟩ := hT₂_ne
          have hpick : ∀ i : Fin (T₁.entries (π, J₁)).length,
              ∃ j : Fin (T.entries (π, J)).length,
                ((T.entries (π, J))[j.1]'j.2).slot =
                  (mergePartialSol info ((T₁.entries (π, J₁))[i.1]'i.2) Q₂').slot := by
            intro i
            obtain ⟨Q', hQ', hsl⟩ := hcov _ (List.getElem_mem i.2) Q₂' hQ₂'
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hQ'
            exact ⟨⟨j, hj⟩, hsl⟩
          let f : Fin (T₁.entries (π, J₁)).length → Fin (T.entries (π, J)).length :=
            fun i ↦ (hpick i).choose
          have hf_inj : Function.Injective f := by
            intro a b hab
            have heq_slot :
                (mergePartialSol info ((T₁.entries (π, J₁))[a.1]'a.2) Q₂').slot =
                (mergePartialSol info ((T₁.entries (π, J₁))[b.1]'b.2) Q₂').slot := by
              have ha := (hpick a).choose_spec
              have hb := (hpick b).choose_spec
              have hf_eq : f a = f b := hab
              change ((T.entries (π, J))[(f a).1]'(f a).2).slot = _ at ha
              change ((T.entries (π, J))[(f b).1]'(f b).2).slot = _ at hb
              rw [← ha, ← hb, hf_eq]
            have hq1_eq := slot_eq_left_of_merge_slot_eq
              ((hT₁.entries_valid (π, J₁)).2.2 _ (List.getElem_mem a.2)).2
              ((hT₁.entries_valid (π, J₁)).2.2 _ (List.getElem_mem b.2)).2 heq_slot
            have hnd1 := (hT₁.entries_valid (π, J₁)).2.1
            exact Fin.ext ((List.Nodup.getElem_inj_iff hnd1).mp (by simpa using hq1_eq :
              ((T₁.entries (π, J₁)).map PartialSol.slot)[a.1]'(by simp [a.2]) =
              ((T₁.entries (π, J₁)).map PartialSol.slot)[b.1]'(by simp [b.2])))
          have hle := Fintype.card_le_of_injective f hf_inj
          simp only [Fintype.card_fin] at hle
          have hle_tau := (hT_ent (π, J)).1
          omega
        have hnot_full2 : (T₂.entries (π, J₂)).length ≠ dpTau := by
          intro hlen2
          obtain ⟨Q₁', hQ₁', _⟩ := hT₁_ne
          have hpick : ∀ i : Fin (T₂.entries (π, J₂)).length,
              ∃ j : Fin (T.entries (π, J)).length,
                ((T.entries (π, J))[j.1]'j.2).slot =
                  (mergePartialSol info Q₁' ((T₂.entries (π, J₂))[i.1]'i.2)).slot := by
            intro i
            obtain ⟨Q', hQ', hsl⟩ := hcov Q₁' hQ₁' _ (List.getElem_mem i.2)
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hQ'
            exact ⟨⟨j, hj⟩, hsl⟩
          let f : Fin (T₂.entries (π, J₂)).length → Fin (T.entries (π, J)).length :=
            fun i ↦ (hpick i).choose
          have hf_inj : Function.Injective f := by
            intro a b hab
            have heq_slot :
                (mergePartialSol info Q₁' ((T₂.entries (π, J₂))[a.1]'a.2)).slot =
                (mergePartialSol info Q₁' ((T₂.entries (π, J₂))[b.1]'b.2)).slot := by
              have ha := (hpick a).choose_spec
              have hb := (hpick b).choose_spec
              have hf_eq : f a = f b := hab
              change ((T.entries (π, J))[(f a).1]'(f a).2).slot = _ at ha
              change ((T.entries (π, J))[(f b).1]'(f b).2).slot = _ at hb
              rw [← ha, ← hb, hf_eq]
            have hq2_eq := slot_eq_right_of_merge_slot_eq hJsub hpart
              ((hT₁.entries_valid (π, J₁)).2.2 Q₁' hQ₁').2
              ((hT₂.entries_valid (π, J₂)).2.2 _ (List.getElem_mem a.2)).2
              ((hT₂.entries_valid (π, J₂)).2.2 _ (List.getElem_mem b.2)).2 heq_slot
            have hnd2 := (hT₂.entries_valid (π, J₂)).2.1
            exact Fin.ext ((List.Nodup.getElem_inj_iff hnd2).mp (by simpa using hq2_eq :
              ((T₂.entries (π, J₂)).map PartialSol.slot)[a.1]'(by simp [a.2]) =
              ((T₂.entries (π, J₂)).map PartialSol.slot)[b.1]'(by simp [b.2])))
          have hle := Fintype.card_le_of_injective f hf_inj
          simp only [Fintype.card_fin] at hle
          have hle_tau := (hT_ent (π, J)).1
          omega
        obtain ⟨Q₁', hQ₁', hsl1⟩ :=
          (hT₁.entries_complete π J₁ hJ₁sub).resolve_left hnot_full1 Q₁ hQ₁v
        obtain ⟨Q₂', hQ₂', hsl2⟩ :=
          (hT₂.entries_complete π J₂ hJ₂sub).resolve_left hnot_full2 Q₂ hQ₂v
        obtain ⟨Q', hQ', hsl'⟩ := hcov Q₁' hQ₁' Q₂' hQ₂'
        exact ⟨Q', hQ', hsl'.trans ((hslot_merge_eq hsl1 hsl2).trans hmerge_eq)⟩
    · -- 4. `T.ell < 10` soundness
      intro hlt10
      by_cases hlt_min : T.ell < min T₁.ell T₂.ell
      · obtain ⟨π, J₁, J₂, hpart, Q₁, hQ₁, Q₂, hQ₂, hcomp, hnf, hlen⟩ := hell_wit hlt_min
        have hQv := mergePartialSol_valid hdisj_anc₁ hdisj_anc₂ hdisj_int hno_edge
          (List.Sublist.refl _) hpart ((hT₁.entries_valid (π, J₁)).2.2 Q₁ hQ₁).2
          ((hT₂.entries_valid (π, J₂)).2.2 Q₂ hQ₂).2
        have hspec := hQv.toCycle_spec h3 hcomp
        exact ⟨(mergePartialSol info Q₁ Q₂).toCycle, hspec.2.1, hspec.2.2.2.1,
          hspec.2.2.2.2.mp hnf, hspec.1.trans hlen⟩
      · by_cases h1 : T.ell = T₁.ell
        · obtain ⟨C, hCsub, hCch, hCnf, hClen⟩ := hT₁.ell_sound (by omega)
          exact ⟨C, fun x hx ↦ (hCsub x hx).imp id Or.inl, hCch, hCnf, hClen.trans h1.symm⟩
        · have h2 : T.ell = T₂.ell := by omega
          obtain ⟨C, hCsub, hCch, hCnf, hClen⟩ := hT₂.ell_sound (by omega)
          exact ⟨C, fun x hx ↦ (hCsub x hx).imp id Or.inr, hCch, hCnf, hClen.trans h2.symm⟩
    · -- 5. `T.ell ≤ min 10 C.length` completeness
      intro C hCsub hCch hCnf
      by_cases h10 : 10 ≤ C.length
      · rw [min_eq_left h10]; exact hell10
      · by_cases huse1 : ∃ x ∈ C, x ∈ Int₁
        · by_cases huse2 : ∃ x ∈ C, x ∈ Int₂
          · -- `C` straddles BOTH `Int₁` and `Int₂` and has length `< 10`!
            obtain ⟨π, J₁, J₂, hπlen, hpart, hJ₁_ne, hJ₂_ne, Q₁, Q₂, hQ₁v, hQ₂v, hmerge_eq⟩ :=
              cycle_to_split_partialSols hdisj_anc₁ hdisj_anc₂ hdisj_int hno_edge
                hCsub hCch hCnf (by omega) huse1 huse2
            -- Helper: ANY valid pair `(Qa, Qb)` on `(π, J₁)` and `(π, J₂)` merges to a complete
            -- cycle (every slot is `some`), because `(merge Q₁ Q₂).slot = C.map some`!
            have hall_comp : ∀ (Qa Qb : PartialSol (V ⊕ Face M)),
                IsValidPartialSol M anc Int₁ π J₁ Qa →
                IsValidPartialSol M anc Int₂ π J₂ Qb →
                ∀ k < π.len, ((mergePartialSol info Qa Qb).slot[k]?.join).isSome := by
              intro Qa Qb hQa hQb k hk
              have h1 : ((mergePartialSol info Q₁ Q₂).slot[k]?.join).isSome := by
                rw [hmerge_eq, List.getElem?_map,
                  List.getElem?_eq_getElem (by omega : k < C.length)]
                rfl
              have hpa := hQa.place k hk; have hpb := hQb.place k hk
              have hp1 := hQ₁v.place k hk; have hp2 := hQ₂v.place k hk
              simp only [mergePartialSol_slot, hQa.slot_length, List.getElem?_map,
                List.getElem?_range hk, Option.map_some, Option.join_some]
              cases hseq : π.seq[k]'hk with
              | some i => rw [hseq] at hpa; rw [hpa]; rfl
              | none =>
                rw [hseq] at hpa hpb hp1 hp2
                by_cases hx1 : ∃ I ∈ J₁, isInternalSlotOf π.len I k = true
                · rw [ite_eq_left hx1] at hpa; obtain ⟨w, _, hw⟩ := hpa; rw [hw]; rfl
                · rw [ite_eq_right hx1] at hpa hp1; rw [hpa]
                  by_cases hx2 : ∃ I ∈ J₂, isInternalSlotOf π.len I k = true
                  · rw [ite_eq_left hx2] at hpb; obtain ⟨w, _, hw⟩ := hpb; rw [hw]; rfl
                  · rw [ite_eq_right hx2] at hp2
                    simp only [mergePartialSol_slot, hQ₁v.slot_length, List.getElem?_map,
                      List.getElem?_range hk, Option.map_some, Option.join_some, hp1, hp2] at h1
                    simp at h1
            have hT₁_ne : ∃ Q₁' ∈ T₁.entries (π, J₁), True := by
              rcases hT₁.entries_complete π J₁ hpart.sub₁ with hlen1 | hcov1
              · have hne : T₁.entries (π, J₁) ≠ [] := fun h ↦ by simp [h, dpTau_eq] at hlen1
                obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne; exact ⟨x, hx, trivial⟩
              · obtain ⟨x, hx, _⟩ := hcov1 Q₁ hQ₁v; exact ⟨x, hx, trivial⟩
            have hT₂_ne : ∃ Q₂' ∈ T₂.entries (π, J₂), True := by
              rcases hT₂.entries_complete π J₂ hpart.sub₂ with hlen2 | hcov2
              · have hne : T₂.entries (π, J₂) ≠ [] := fun h ↦ by simp [h, dpTau_eq] at hlen2
                obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne; exact ⟨x, hx, trivial⟩
              · obtain ⟨x, hx, _⟩ := hcov2 Q₂ hQ₂v; exact ⟨x, hx, trivial⟩
            rw [min_eq_right (by omega), ← hπlen]
            by_cases hfull1 : (T₁.entries (π, J₁)).length = dpTau
            · obtain ⟨Q₂', hQ₂', _⟩ := hT₂_ne
              have hQ₂'v := ((hT₂.entries_valid (π, J₂)).2.2 Q₂' hQ₂').2
              obtain ⟨Q₁', hQ₁', hnf⟩ := exists_nonFacial_merge_of_dpTau h3 hdisj_anc₁ hdisj_anc₂
                hdisj_int hno_edge hpart hJ₂_ne hfull1 (hT₁.entries_valid (π, J₁)).2.1
                (fun Q' hQ' ↦ ((hT₁.entries_valid (π, J₁)).2.2 Q' hQ').2) hQ₂'v
                (fun Q' hQ' ↦ hall_comp Q' Q₂' ((hT₁.entries_valid (π, J₁)).2.2 Q' hQ').2 hQ₂'v)
              exact hell_comp π J₁ J₂ hpart Q₁' hQ₁' Q₂' hQ₂'
                (hall_comp Q₁' Q₂' ((hT₁.entries_valid (π, J₁)).2.2 Q₁' hQ₁').2 hQ₂'v) hnf
            · by_cases hfull2 : (T₂.entries (π, J₂)).length = dpTau
              · obtain ⟨Q₁', hQ₁', _⟩ := hT₁_ne
                have hQ₁'v := ((hT₁.entries_valid (π, J₁)).2.2 Q₁' hQ₁').2
                have hpart_sym : IsSublistPartition (patternIntervals π) J₂ J₁ :=
                  ⟨hpart.sub₂, hpart.sub₁, fun I ↦ (hpart.mem_iff I).trans or_comm,
                    fun I h2 h1 ↦ hpart.disj I h1 h2⟩
                have hno_sym : ∀ x ∈ Int₂, ∀ y ∈ Int₁, ¬ (augRadialGraph M).Adj x y :=
                  fun x hx y hy hadj ↦ hno_edge y hy x hx hadj.symm
                obtain ⟨Q₂', hQ₂', hnf_sw⟩ := exists_nonFacial_merge_of_dpTau h3 hdisj_anc₂
                  hdisj_anc₁ hdisj_int.symm hno_sym hpart_sym hJ₁_ne hfull2
                  (hT₂.entries_valid (π, J₂)).2.1
                  (fun Q' hQ' ↦ ((hT₂.entries_valid (π, J₂)).2.2 Q' hQ').2) hQ₁'v
                  (fun Q' hQ' k hk ↦ by
                    have hQ'v := ((hT₂.entries_valid (π, J₂)).2.2 Q' hQ').2
                    have hcm := mergePartialSol_slot_comm (List.Sublist.refl _) hpart hQ₁'v hQ'v
                    rw [← hcm]; exact hall_comp Q₁' Q' hQ₁'v hQ'v k hk)
                have hQ₂'v := ((hT₂.entries_valid (π, J₂)).2.2 Q₂' hQ₂').2
                have hcm := mergePartialSol_slot_comm (List.Sublist.refl _) hpart hQ₁'v hQ₂'v
                have hQv1 := mergePartialSol_valid hdisj_anc₁ hdisj_anc₂ hdisj_int hno_edge
                  (List.Sublist.refl _) hpart hQ₁'v hQ₂'v
                have hQv2 := mergePartialSol_valid hdisj_anc₂ hdisj_anc₁ hdisj_int.symm hno_sym
                  (List.Sublist.refl _) hpart_sym hQ₂'v hQ₁'v
                have hcomp1 := hall_comp Q₁' Q₂' hQ₁'v hQ₂'v
                have hcomp2 : ∀ k < π.len,
                    ((mergePartialSol info Q₂' Q₁').slot[k]?.join).isSome := fun k hk ↦ by
                  rw [← hcm]; exact hcomp1 k hk
                have hnf1 : isNonFacialComplete (mergePartialSol info Q₁' Q₂') = true := by
                  have hcyc_eq : (mergePartialSol info Q₁' Q₂').toCycle =
                      (mergePartialSol info Q₂' Q₁').toCycle := by
                    rw [PartialSol.toCycle_eq, PartialSol.toCycle_eq, hcm]
                  have h1 := (hQv1.toCycle_spec h3 hcomp1).2.2.2.2
                  have h2 := (hQv2.toCycle_spec h3 hcomp2).2.2.2.2
                  rw [h1, hcyc_eq, ← h2]; exact hnf_sw
                exact hell_comp π J₁ J₂ hpart Q₁' hQ₁' Q₂' hQ₂' hcomp1 hnf1
              · obtain ⟨Q₁', hQ₁', hsl1⟩ :=
                  (hT₁.entries_complete π J₁ hpart.sub₁).resolve_left hfull1 Q₁ hQ₁v
                obtain ⟨Q₂', hQ₂', hsl2⟩ :=
                  (hT₂.entries_complete π J₂ hpart.sub₂).resolve_left hfull2 Q₂ hQ₂v
                have hQ₁'v := ((hT₁.entries_valid (π, J₁)).2.2 Q₁' hQ₁').2
                have hQ₂'v := ((hT₂.entries_valid (π, J₂)).2.2 Q₂' hQ₂').2
                have hQv := mergePartialSol_valid hdisj_anc₁ hdisj_anc₂ hdisj_int hno_edge
                  (List.Sublist.refl _) hpart hQ₁'v hQ₂'v
                have hcomp' := hall_comp Q₁' Q₂' hQ₁'v hQ₂'v
                have hslot' : (mergePartialSol info Q₁' Q₂').slot = C.map some :=
                  (hslot_merge_eq hsl1 hsl2).trans hmerge_eq
                have hcyc_eq : (mergePartialSol info Q₁' Q₂').toCycle = C := by
                  rw [PartialSol.toCycle_eq]; rw [hslot']
                  have haux : ∀ L : List (V ⊕ Face M), (L.map some).filterMap id = L := by
                    intro L; induction L with | nil => rfl | cons a l _ => simp
                  exact haux C
                have hnf' : isNonFacialComplete (mergePartialSol info Q₁' Q₂') = true :=
                  (hQv.toCycle_spec h3 hcomp').2.2.2.2.mpr (hcyc_eq.symm ▸ hCnf)
                exact hell_comp π J₁ J₂ hpart Q₁' hQ₁' Q₂' hQ₂' hcomp' hnf'
          · -- `C` uses no vertex of `Int₂`, so `C ⊆ range anc ∪ Int₁`.
            have hsub1 : ∀ x ∈ C, x ∈ Set.range anc ∪ Int₁ := fun x hx ↦ by
              rcases hCsub x hx with ha | (h1 | h2)
              · exact Or.inl ha
              · exact Or.inr h1
              · exact (huse2 ⟨x, hx, h2⟩).elim
            exact le_trans hell1 (hT₁.ell_complete C hsub1 hCch hCnf)
        · -- `C` uses no vertex of `Int₁`, so `C ⊆ range anc ∪ Int₂`.
          have hsub2 : ∀ x ∈ C, x ∈ Set.range anc ∪ Int₂ := fun x hx ↦ by
            rcases hCsub x hx with ha | (h1 | h2)
            · exact Or.inl ha
            · exact (huse1 ⟨x, hx, h1⟩).elim
            · exact Or.inr h2
          exact le_trans hell2 (hT₂.ell_complete C hsub2 hCch hCnf)

/-! ### Parent-Promotion Transition (`lem_merge_parent`, `main.tex:1217-1241`) -/

/-- When vertex `v` (`Fin.last t`) occupies offset `s` (`0 < s < I.2`) inside interval `I = (p, l)`,
`splitIntervalAt m I s` returns the `≤ 2` resulting sub-intervals of length `≥ 2`. -/
def splitIntervalAt (m : ℕ) (I : ℕ × ℕ) (s : ℕ) : List (ℕ × ℕ) :=
  (if 2 ≤ s then [(I.1, s)] else []) ++
  (if 2 ≤ I.2 - s then [((I.1 + s) % m, I.2 - s)] else [])

/-- All child-level state descriptors `(πc, Jc)` at boundary size `t + 1` that project to `(π, J)`
at boundary size `t` when `v` (`Fin.last t`) moves from the boundary into the internal region:
either `v` is unused (`(π.liftSucc, J)`), or `v` occupies internal slot `(I.1 + s) % π.len` of some
interval `I ∈ J` (`0 < s < I.2`). -/
def parentChildStates {t : ℕ} (π : CyclePattern t) (J : List (ℕ × ℕ)) :
    List (StateDesc (t + 1)) :=
  (π.liftSucc, J) ::
    J.flatMap fun I ↦
      ((List.range I.2).filter (fun s ↦ decide (0 < s))).map fun s ↦
        let p_v := (I.1 + s) % π.len
        let πc := π.insertLast p_v
        let keep := J.erase I ++ splitIntervalAt π.len I s
        let Jc := (patternIntervals πc).filter fun I' ↦ decide (I' ∈ keep)
        (πc, Jc)

/-- Locally checkable parent-promotion specification (`main.tex:1217-1241`):
`T` (at boundary size `t`, internal `{v} ∪ Int_ch`) is obtained from `T_ch` (at boundary size
`t + 1`, internal `Int_ch`) by projecting out `v = Fin.last t` via `parentChildStates`. -/
structure CheckMergeParentDP {α : Type*} [DecidableEq α] {t : ℕ}
    (T_ch : DPTable α (t + 1)) (T : DPTable α t) : Prop where
  /-- Every stored entry comes from a child state in `parentChildStates`, capped at `dpTau` with
  distinct slots. -/
  entries_valid : ∀ sd : StateDesc t,
    (T.entries sd).length ≤ dpTau ∧
    ((T.entries sd).map PartialSol.slot).Nodup ∧
    ∀ Q ∈ T.entries sd,
      sd.2.Sublist (patternIntervals sd.1) ∧
      ∃ sdc ∈ parentChildStates sd.1 sd.2, Q ∈ T_ch.entries sdc
  /-- Coverage of child-state entries up to the `dpTau` cap. -/
  entries_cov : ∀ (π : CyclePattern t) (J : List (ℕ × ℕ)),
    J.Sublist (patternIntervals π) →
    (T.entries (π, J)).length = dpTau ∨
    ∀ sdc ∈ parentChildStates π J, ∀ Q ∈ T_ch.entries sdc,
      ∃ Q' ∈ T.entries (π, J), Q'.slot = Q.slot
  /-- Exact preservation of the minimum bad cycle length. -/
  ell_eq : T.ell = T_ch.ell

/-- Helper: when `I ∈ J ⊆ patternIntervals π` and `0 < s < I.2`, every element of
`J.erase I ++ splitIntervalAt π.len I s` is a genuine interval of
`π.insertLast ((I.1 + s) % π.len)`, and internal-slot membership away from `p_v` is preserved. -/
private lemma insertLast_split_spec {t : ℕ} {π : CyclePattern t} {J : List (ℕ × ℕ)}
    (hJsub : J.Sublist (patternIntervals π)) {I : ℕ × ℕ} (hIJ : I ∈ J)
    {s : ℕ} (hs0 : 0 < s) (hsl : s < I.2) :
    let p_v := (I.1 + s) % π.len
    let πc := π.insertLast p_v
    let keep := J.erase I ++ splitIntervalAt π.len I s
    let Jc := (patternIntervals πc).filter fun I' ↦ decide (I' ∈ keep)
    (∀ I' ∈ keep, I' ∈ patternIntervals πc) ∧
    (∀ k < π.len, k ≠ p_v →
      ((∃ I' ∈ J, isInternalSlotOf π.len I' k = true) ↔
       (∃ I' ∈ Jc, isInternalSlotOf πc.len I' k = true))) := by
  intro p_v πc keep Jc
  have hm := π.len_bounds
  have hπc_len : πc.len = π.len := by
    simp [πc, CyclePattern.len_eq_length, CyclePattern.insertLast_seq]
  have hIpat : I ∈ patternIntervals π := hJsub.subset hIJ
  have hIsp := (isPatternInterval_iff π I).mp ((mem_patternIntervals_iff π).mp hIpat)
  have hI2_lt : I.2 < π.len := hIsp.2.2.1
  have hpv_lt : p_v < π.len := Nat.mod_lt _ (by omega)
  have hpv_none : π.seq[p_v]?.join = none := hIsp.2.2.2.2.2 s hsl hs0
  have hπc_get : ∀ k < π.len,
      πc.seq[k]?.join =
        if k = p_v then some (Fin.last t) else (π.seq[k]?.join).map Fin.castSucc := by
    intro k hk
    simp [πc, CyclePattern.insertLast_seq, hk]
  have hkeep_pat : ∀ I' ∈ keep, I' ∈ patternIntervals πc := by
    intro I' hI'
    rcases List.mem_append.mp hI' with hEr | hSp
    · have hI'J : I' ∈ J := List.mem_of_mem_erase hEr
      have hI'ne : I' ≠ I := by
        have hJnd : J.Nodup := (patternIntervals_nodup π).sublist hJsub
        intro heq; subst heq
        exact (List.Nodup.not_mem_erase hJnd) hEr
      have hI'pat : I' ∈ patternIntervals π := hJsub.subset hI'J
      have sp' := (isPatternInterval_iff π I').mp ((mem_patternIntervals_iff π).mp hI'pat)
      rw [mem_patternIntervals_iff, isPatternInterval_iff, hπc_len]
      have h1ne : I'.1 ≠ p_v := fun h ↦ by
        have hsm := sp'.2.2.2.1; rw [h, hpv_none] at hsm; simp at hsm
      have h2ne : (I'.1 + I'.2) % π.len ≠ p_v := fun h ↦ by
        have hsm := sp'.2.2.2.2.1; rw [h, hpv_none] at hsm; simp at hsm
      refine ⟨sp'.1, sp'.2.1, sp'.2.2.1, ?_, ?_, fun k hklt hk0 ↦ ?_⟩
      · rw [hπc_get I'.1 sp'.1, ite_eq_right h1ne, Option.isSome_map]; exact sp'.2.2.2.1
      · rw [hπc_get _ (Nat.mod_lt _ (by omega)), ite_eq_right h2ne, Option.isSome_map]
        exact sp'.2.2.2.2.1
      · have hkne : (I'.1 + k) % π.len ≠ p_v := fun h ↦ by
          have h1int : isInternalSlotOf π.len I p_v = true :=
            isInternalSlotOf_eq_true.mpr ⟨s, hs0, hsl, rfl⟩
          have h2int : isInternalSlotOf π.len I' p_v = true :=
            isInternalSlotOf_eq_true.mpr ⟨k, hk0, hklt, h⟩
          rw [isPatternInterval_disjoint_internal hIpat hI'pat hI'ne.symm h1int] at h2int
          simp at h2int
        rw [hπc_get _ (Nat.mod_lt _ (by omega)), ite_eq_right hkne, sp'.2.2.2.2.2 k hklt hk0]
        rfl
    · dsimp only [splitIntervalAt] at hSp
      rcases List.mem_append.mp hSp with hL | hR
      · split_ifs at hL with h2s
        · have hEq : I' = (I.1, s) := List.mem_singleton.mp hL
          subst hEq
          rw [mem_patternIntervals_iff, isPatternInterval_iff, hπc_len]
          have h1ne : I.1 ≠ p_v := fun h ↦ by
            have hsm := hIsp.2.2.2.1; rw [h, hpv_none] at hsm; simp at hsm
          refine ⟨hIsp.1, h2s, by omega, ?_, ?_, fun k hklt hk0 ↦ ?_⟩
          · rw [hπc_get I.1 hIsp.1, ite_eq_right h1ne, Option.isSome_map]; exact hIsp.2.2.2.1
          · rw [hπc_get p_v hpv_lt, ite_eq_left rfl]; rfl
          · have hkne : (I.1 + k) % π.len ≠ p_v := fun h ↦ by
              dsimp only [p_v] at h
              have hmod : k % π.len = s % π.len :=
                mod_eq_of_add_mod_eq (a := k) (b := s) (d := I.1) (by omega)
                  (by simpa [add_comm] using h)
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
            rw [hπc_get _ (Nat.mod_lt _ (by omega)), ite_eq_right hkne,
              hIsp.2.2.2.2.2 k (by omega) hk0]
            rfl
        · simp at hL
      · split_ifs at hR with h2r
        · have hEq : I' = (p_v, I.2 - s) := List.mem_singleton.mp hR
          subst hEq
          rw [mem_patternIntervals_iff, isPatternInterval_iff, hπc_len]
          have hmod_end : (p_v + (I.2 - s)) % π.len = (I.1 + I.2) % π.len := by
            dsimp only [p_v]
            rw [Nat.add_mod ((I.1 + s) % π.len) (I.2 - s), Nat.mod_mod, ← Nat.add_mod,
              show I.1 + s + (I.2 - s) = I.1 + I.2 by omega]
          have h2ne : (I.1 + I.2) % π.len ≠ p_v := fun h ↦ by
            have hsm := hIsp.2.2.2.2.1; rw [h, hpv_none] at hsm; simp at hsm
          refine ⟨hpv_lt, h2r, by omega, ?_, ?_, fun k hklt hk0 ↦ ?_⟩
          · rw [hπc_get p_v hpv_lt, ite_eq_left rfl]; rfl
          · rw [hmod_end, hπc_get _ (Nat.mod_lt _ (by omega)), ite_eq_right h2ne,
              Option.isSome_map]
            exact hIsp.2.2.2.2.1
          · have hmod_k : (p_v + k) % π.len = (I.1 + (s + k)) % π.len := by
              dsimp only [p_v]
              rw [Nat.add_mod ((I.1 + s) % π.len) k, Nat.mod_mod, ← Nat.add_mod, add_assoc]
            have hkne : (I.1 + (s + k)) % π.len ≠ p_v := fun h ↦ by
              dsimp only [p_v] at h
              have hmod := mod_eq_of_add_mod_eq (m := π.len) (a := s + k) (b := s) (d := I.1)
                (by omega) (by simpa [add_comm] using h)
              rw [Nat.mod_eq_of_lt (by omega : s + k < π.len),
                Nat.mod_eq_of_lt (by omega : s < π.len)] at hmod; omega
            rw [hmod_k, hπc_get _ (Nat.mod_lt _ (by omega)), ite_eq_right hkne,
              hIsp.2.2.2.2.2 (s + k) (by omega) (by omega)]
            rfl
        · simp at hR
  refine ⟨hkeep_pat, fun k hk hkne ↦ ?_⟩
  have hmem_Jc : ∀ I', I' ∈ Jc ↔ I' ∈ keep := fun I' ↦ by
    simp only [Jc, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hkeep_pat I' h, h⟩⟩
  rw [hπc_len]
  constructor
  · rintro ⟨I', hI'J, hI'k⟩
    by_cases hEq : I' = I
    · subst I'
      obtain ⟨r, hr0, hrl, hkr⟩ := isInternalSlotOf_eq_true.mp hI'k
      have hrs : r ≠ s := fun h ↦ hkne (by rw [← hkr, h])
      rcases lt_or_gt_of_ne hrs with hlt | hgt
      · refine ⟨(I.1, s), (hmem_Jc _).mpr (List.mem_append_right _ ?_),
          isInternalSlotOf_eq_true.mpr ⟨r, hr0, hlt, hkr⟩⟩
        dsimp only [splitIntervalAt]
        apply List.mem_append_left
        have h2s : 2 ≤ s := by omega
        simp [h2s]
      · refine ⟨(p_v, I.2 - s), (hmem_Jc _).mpr (List.mem_append_right _ ?_),
          isInternalSlotOf_eq_true.mpr ⟨r - s, by omega, by omega, ?_⟩⟩
        · dsimp only [splitIntervalAt]
          apply List.mem_append_right
          have h2r : 2 ≤ I.2 - s := by omega
          simp [h2r, p_v]
        · dsimp only [p_v]
          rw [Nat.add_mod ((I.1 + s) % π.len) (r - s), Nat.mod_mod, ← Nat.add_mod,
            show I.1 + s + (r - s) = I.1 + r by omega, hkr]
    · exact ⟨I', (hmem_Jc _).mpr (List.mem_append_left _ (List.mem_erase_of_ne hEq |>.mpr hI'J)),
        hI'k⟩
  · rintro ⟨I', hI'Jc, hI'k⟩
    rcases List.mem_append.mp ((hmem_Jc I').mp hI'Jc) with hEr | hSp
    · exact ⟨I', List.mem_of_mem_erase hEr, hI'k⟩
    · dsimp only [splitIntervalAt] at hSp
      rcases List.mem_append.mp hSp with hL | hR
      · split_ifs at hL with h2s
        · have hEq : I' = (I.1, s) := List.mem_singleton.mp hL; subst hEq
          obtain ⟨r, hr0, hrl, hkr⟩ := isInternalSlotOf_eq_true.mp hI'k
          exact ⟨I, hIJ, isInternalSlotOf_eq_true.mpr ⟨r, hr0, by omega, hkr⟩⟩
        · simp at hL
      · split_ifs at hR with h2r
        · have hEq : I' = (p_v, I.2 - s) := List.mem_singleton.mp hR; subst hEq
          obtain ⟨r, hr0, hrl, hkr⟩ := isInternalSlotOf_eq_true.mp hI'k
          refine ⟨I, hIJ, isInternalSlotOf_eq_true.mpr ⟨s + r, by omega, by omega, ?_⟩⟩
          rw [← hkr]; dsimp only [p_v]
          rw [← add_assoc, Nat.add_mod (I.1 + s) r, Nat.mod_eq_of_lt (by omega : r < π.len)]
        · simp at hR

/-- **Lemma (`lem-merge-parent`, `main.tex:1217-1241`)**:
given a valid DP table `T_ch` on child boundary `ancV` (`ancV i.castSucc = anc i`,
`ancV (Fin.last t) = v`) and child internal region `Int_ch` (disjoint from `range ancV`):
1. There exists a parent DP table `T` satisfying `CheckMergeParentDP T_ch T`.
2. Every table `T` satisfying `CheckMergeParentDP T_ch T` satisfies
   `IsValidDPTable M anc (insert v Int_ch) T`. -/
theorem lem_merge_parent {M : PlanarMap G} [DecidableEq (V ⊕ Face M)] {t : ℕ}
    {anc : Fin t → V ⊕ Face M} {v : V ⊕ Face M} (hv : v ∉ Set.range anc)
    {Int_ch : Set (V ⊕ Face M)}
    (hv_not_ch : v ∉ Int_ch)
    {T_ch : DPTable (V ⊕ Face M) (t + 1)}
    (hT_ch : IsValidDPTable M
      (fun i : Fin (t + 1) ↦ if hi : i.1 < t then anc ⟨i.1, hi⟩ else v) Int_ch T_ch) :
    (∃ T : DPTable (V ⊕ Face M) t, CheckMergeParentDP T_ch T) ∧
    (∀ T : DPTable (V ⊕ Face M) t,
      CheckMergeParentDP T_ch T → IsValidDPTable M anc (insert v Int_ch) T) := by
  classical
  let ancV : Fin (t + 1) → V ⊕ Face M := fun i ↦ if hi : i.1 < t then anc ⟨i.1, hi⟩ else v
  have hancV_cast : ∀ i : Fin t, ancV i.castSucc = anc i := fun i ↦ by simp [ancV, i.2]
  have hancV_last : ancV (Fin.last t) = v := by simp [ancV]
  have hrange_eq : Set.range ancV ∪ Int_ch = Set.range anc ∪ insert v Int_ch := by
    ext x; simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro (⟨i, rfl⟩ | hx)
      · dsimp only [ancV]; split_ifs with hi
        · exact Or.inl ⟨⟨i.1, hi⟩, rfl⟩
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hx)
    · rintro (⟨i, rfl⟩ | rfl | hx)
      · exact Or.inl ⟨i.castSucc, hancV_cast i⟩
      · exact Or.inl ⟨Fin.last t, hancV_last⟩
      · exact Or.inr hx
  -- Helper: any valid `Q` for `sdc ∈ parentChildStates π J` on `(ancV, Int_ch)` is valid for
  -- `(π, J)` on `(anc, insert v Int_ch)`!
  have hchild_to_parent : ∀ {π : CyclePattern t} {J : List (ℕ × ℕ)},
      J.Sublist (patternIntervals π) →
      ∀ {sdc : StateDesc (t + 1)}, sdc ∈ parentChildStates π J →
      ∀ {Q : PartialSol (V ⊕ Face M)},
        IsValidPartialSol M ancV Int_ch sdc.1 sdc.2 Q →
        IsValidPartialSol M anc (insert v Int_ch) π J Q := by
    intro π J hJsub sdc hsdc Q hQ
    obtain ⟨hslen, hclen, hplace, hnodup, hrad, hchord, hcands⟩ := hQ
    rcases List.mem_cons.mp hsdc with rfl | hsdc_split
    · -- Case 1: `sdc = (π.liftSucc, J)` (`v` unused)
      have hlen : π.liftSucc.len = π.len := by
        simp [CyclePattern.len_eq_length, CyclePattern.liftSucc_seq]
      rw [hlen] at hslen hclen hrad hchord hcands
      refine ⟨hslen, hclen, fun k hk ↦ ?_, hnodup, hrad, hchord, hcands⟩
      have hp := hplace k (by rw [hlen]; exact hk)
      simp only [CyclePattern.liftSucc_seq, List.getElem_map] at hp
      cases hseq : π.seq[k]'hk with
      | some i => rw [hseq] at hp; simpa [hancV_cast] using hp
      | none =>
        rw [hseq, hlen] at hp
        dsimp only [Option.map_none] at hp
        split_ifs at hp ⊢ with hex
        · obtain ⟨w, hw, hweq⟩ := hp; exact ⟨w, Or.inr hw, hweq⟩
        · exact hp
    · -- Case 2: `sdc = (π.insertLast p_v, Jc)` for some `I ∈ J` and `0 < s < I.2`
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hsdc_split
      obtain ⟨I, hIJ, s, ⟨hsl, hs0⟩, rfl⟩ := hsdc_split
      have hspec := insertLast_split_spec hJsub hIJ hs0 hsl
      have hπc_len : (π.insertLast ((I.1 + s) % π.len)).len = π.len := by
        simp [CyclePattern.len_eq_length, CyclePattern.insertLast_seq]
      rw [hπc_len] at hslen hclen hrad hchord hcands
      refine ⟨hslen, hclen, fun k hk ↦ ?_, hnodup, hrad, hchord, hcands⟩
      have hp := hplace k (by rw [hπc_len]; exact hk)
      have hseq_c : (π.insertLast ((I.1 + s) % π.len)).seq[k]'(by
          rw [← CyclePattern.len_eq_length, hπc_len]; exact hk) =
          if k = (I.1 + s) % π.len then some (Fin.last t)
          else (π.seq[k]?.join).map Fin.castSucc := by
        simp [CyclePattern.insertLast_seq, hk]
      rw [hseq_c] at hp
      by_cases hkp : k = (I.1 + s) % π.len
      · rw [ite_eq_left hkp] at hp
        have hIsp := (isPatternInterval_iff π I).mp
          ((mem_patternIntervals_iff π).mp (hJsub.subset hIJ))
        have hnone : π.seq[k]'hk = none := by
          have hn := hIsp.2.2.2.2.2 s hsl hs0
          rw [← hkp, List.getElem?_eq_getElem hk] at hn; exact hn
        rw [hnone]
        have hex : ∃ I' ∈ J, isInternalSlotOf π.len I' k = true :=
          ⟨I, hIJ, isInternalSlotOf_eq_true.mpr ⟨s, hs0, hsl, hkp.symm⟩⟩
        rw [ite_eq_left hex]
        exact ⟨v, Or.inl rfl, by simpa [hancV_last] using hp⟩
      · rw [ite_eq_right hkp, List.getElem?_eq_getElem hk] at hp
        cases hseq : π.seq[k]'hk with
        | some i => rw [hseq] at hp; simpa [hancV_cast] using hp
        | none =>
          rw [hseq] at hp; dsimp only [Option.join_some, Option.map_none] at hp
          have hiff := hspec.2 k hk hkp
          by_cases hex : ∃ I' ∈ J, isInternalSlotOf π.len I' k = true
          · rw [ite_eq_left hex]
            rw [ite_eq_left (hiff.mp hex)] at hp
            obtain ⟨w, hw, hweq⟩ := hp; exact ⟨w, Or.inr hw, hweq⟩
          · rw [ite_eq_right hex]
            rw [ite_eq_right (fun h ↦ hex (hiff.mpr h))] at hp
            exact hp
  -- Helper: any valid `Q` for `(π, J)` on `(anc, insert v Int_ch)` is valid for SOME
  -- `sdc ∈ parentChildStates π J` on `(ancV, Int_ch)`!
  have hparent_to_child : ∀ {π : CyclePattern t} {J : List (ℕ × ℕ)},
      J.Sublist (patternIntervals π) →
      ∀ {Q : PartialSol (V ⊕ Face M)},
        IsValidPartialSol M anc (insert v Int_ch) π J Q →
        ∃ sdc ∈ parentChildStates π J,
          sdc.2.Sublist (patternIntervals sdc.1) ∧
          IsValidPartialSol M ancV Int_ch sdc.1 sdc.2 Q := by
    intro π J hJsub Q hQ
    obtain ⟨hslen, hclen, hplace, hnodup, hrad, hchord, hcands⟩ := hQ
    by_cases hv_in : ∃ (k : ℕ) (_ : k < π.len), Q.slot[k]?.join = some v
    · obtain ⟨p_v, hpv_lt, hpv_eq⟩ := hv_in
      -- `p_v` cannot be a boundary slot (`v ∉ range anc`), so it lies inside a unique `I ∈ J`.
      have hpv_p := hplace p_v hpv_lt
      cases hseq_pv : π.seq[p_v]'hpv_lt with
      | some i =>
        rw [hseq_pv, hpv_eq] at hpv_p
        exact (hv ⟨i, Option.some.inj hpv_p.symm⟩).elim
      | none =>
        rw [hseq_pv] at hpv_p
        have hex : ∃ I ∈ J, isInternalSlotOf π.len I p_v = true := by
          by_contra hn; rw [ite_eq_right hn, hpv_eq] at hpv_p; simp at hpv_p
        obtain ⟨I, hIJ, hIpv⟩ := hex
        obtain ⟨s, hs0, hsl, hps⟩ := isInternalSlotOf_eq_true.mp hIpv
        let πc := π.insertLast ((I.1 + s) % π.len)
        let keep := J.erase I ++ splitIntervalAt π.len I s
        let Jc := (patternIntervals πc).filter fun I' ↦ decide (I' ∈ keep)
        have hsdc_mem : (πc, Jc) ∈ parentChildStates π J := by
          apply List.mem_cons_of_mem
          simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            decide_eq_true_eq]
          exact ⟨I, hIJ, s, ⟨hsl, hs0⟩, rfl⟩
        have hspec := insertLast_split_spec hJsub hIJ hs0 hsl
        have hπc_len : πc.len = π.len := by
          simp [πc, CyclePattern.len_eq_length, CyclePattern.insertLast_seq]
        refine ⟨(πc, Jc), hsdc_mem, List.filter_sublist, ?_⟩
        refine ⟨by rw [hπc_len]; exact hslen, by rw [hπc_len]; exact hclen, fun k hk ↦ ?_,
          hnodup, by simpa [hπc_len] using hrad, by simpa [hπc_len] using hchord,
          by simpa [hπc_len] using hcands⟩
        have hk' : k < π.len := by rw [← hπc_len]; exact hk
        have hseq_c : πc.seq[k]'hk =
            if k = (I.1 + s) % π.len then some (Fin.last t)
            else (π.seq[k]?.join).map Fin.castSucc := by
          simp [πc, CyclePattern.insertLast_seq, hk']
        rw [hseq_c]
        by_cases hkp : k = (I.1 + s) % π.len
        · rw [ite_eq_left hkp]; simpa [hancV_last, hkp, hps] using hpv_eq
        · rw [ite_eq_right hkp, List.getElem?_eq_getElem hk']
          have hp := hplace k hk'
          cases hseq : π.seq[k]'hk' with
          | some i => rw [hseq] at hp; simpa [hancV_cast] using hp
          | none =>
            rw [hseq] at hp; dsimp only [Option.join_some, Option.map_none]
            have hiff := hspec.2 k hk' hkp
            by_cases hex' : ∃ I' ∈ J, isInternalSlotOf π.len I' k = true
            · rw [ite_eq_left hex'] at hp
              rw [ite_eq_left (hiff.mp hex')]
              obtain ⟨w, hw, hweq⟩ := hp
              rcases hw with rfl | hw_ch
              · have heqk := slot_getElem_inj_of_filterMap_nodup hnodup (by rw [hslen]; exact hk')
                  (by rw [hslen]; exact hpv_lt) hweq hpv_eq
                exact (hkp (heqk.trans hps.symm)).elim
              · exact ⟨w, hw_ch, hweq⟩
            · rw [ite_eq_right hex'] at hp
              rw [ite_eq_right (fun h ↦ hex' (hiff.mpr h))]
              exact hp
    · -- `v` does not appear in `Q.slot`: use `(π.liftSucc, J)`!
      push Not at hv_in
      have hlen : π.liftSucc.len = π.len := by
        simp [CyclePattern.len_eq_length, CyclePattern.liftSucc_seq]
      refine ⟨(π.liftSucc, J), List.mem_cons_self, by rwa [patternIntervals_liftSucc], ?_⟩
      refine ⟨by rw [hlen]; exact hslen, by rw [hlen]; exact hclen, fun k hk ↦ ?_,
        hnodup, by simpa [hlen] using hrad, by simpa [hlen] using hchord,
        by simpa [hlen] using hcands⟩
      have hk' : k < π.len := by rw [← hlen]; exact hk
      have hp := hplace k hk'
      simp only [CyclePattern.liftSucc_seq, List.getElem_map]
      cases hseq : π.seq[k]'hk' with
      | some i => rw [hseq] at hp; simpa [hancV_cast] using hp
      | none =>
        rw [hseq] at hp; dsimp only [Option.map_none]; rw [hlen]
        split_ifs at hp ⊢ with hex
        · obtain ⟨w, hw, hweq⟩ := hp
          rcases hw with rfl | hw_ch
          · exact (hv_in k hk' hweq).elim
          · exact ⟨w, hw_ch, hweq⟩
        · exact hp
  constructor
  · -- Existence: collect from `parentChildStates`, deduplicate by `slot`, take `dpTau`, copy `ell`.
    let rawParent (sd : StateDesc t) : List (PartialSol (V ⊕ Face M)) :=
      if sd.2.Sublist (patternIntervals sd.1) then
        (parentChildStates sd.1 sd.2).flatMap fun sdc ↦ T_ch.entries sdc
      else []
    let entries (sd : StateDesc t) : List (PartialSol (V ⊕ Face M)) :=
      (dedupPartialSolsBySlot (rawParent sd)).take dpTau
    refine ⟨⟨entries, T_ch.ell⟩, ⟨fun sd ↦ ?_, fun π J hJsub ↦ ?_, rfl⟩⟩
    · refine ⟨List.length_take_le _ _,
        ((dedupPartialSolsBySlot_spec _).1).sublist ((List.take_sublist _ _).map _), fun Q hQ ↦ ?_⟩
      have hQraw := (dedupPartialSolsBySlot_spec _).2.1 Q ((List.take_sublist _ _).subset hQ)
      dsimp only [rawParent] at hQraw
      split_ifs at hQraw with hsub
      · obtain ⟨sdc, hsdc, hQsdc⟩ := List.mem_flatMap.mp hQraw
        exact ⟨hsub, sdc, hsdc, hQsdc⟩
      · simp at hQraw
    · by_cases hlt : (dedupPartialSolsBySlot (rawParent (π, J))).length < dpTau
      · right
        intro sdc hsdc Q hQ
        have hmem_raw : Q ∈ rawParent (π, J) := by
          simp only [rawParent, hJsub, ↓reduceIte, List.mem_flatMap]
          exact ⟨sdc, hsdc, hQ⟩
        obtain ⟨Q', hQ'ded, hslot⟩ := (dedupPartialSolsBySlot_spec _).2.2 _ hmem_raw
        refine ⟨Q', ?_, hslot⟩
        simpa [entries, List.take_of_length_le (le_of_lt hlt)] using hQ'ded
      · left; simp [entries, List.length_take]; omega
  · -- Soundness & completeness of ANY table `T` passing `CheckMergeParentDP`.
    rintro T ⟨hT_ent, hT_cov, hell_eq⟩
    refine ⟨fun sd ↦ ?_, fun π J hJsub ↦ ?_, hell_eq ▸ hT_ch.ell_le, ?_, ?_⟩
    · obtain ⟨hlen, hnd, hmem⟩ := hT_ent sd
      refine ⟨hlen, hnd, fun Q hQ ↦ ?_⟩
      obtain ⟨hsub, sdc, hsdc, hQsdc⟩ := hmem Q hQ
      exact ⟨hsub, hchild_to_parent hsub hsdc ((hT_ch.entries_valid sdc).2.2 Q hQsdc).2⟩
    · by_cases hfull : (T.entries (π, J)).length = dpTau
      · exact Or.inl hfull
      · right
        intro Q hQ
        obtain ⟨sdc, hsdc, hsdc_sub, hQ_ch⟩ := hparent_to_child hJsub hQ
        have hcov := (hT_cov π J hJsub).resolve_left hfull sdc hsdc
        -- `T_ch.entries sdc` cannot have length `dpTau`, else its `dpTau` distinct-slot entries
        -- inject into `T.entries (π, J)`, contradicting `hfull`!
        have hnot_full : (T_ch.entries sdc).length ≠ dpTau := by
          intro hlen_ch
          have hpick : ∀ i : Fin (T_ch.entries sdc).length,
              ∃ j : Fin (T.entries (π, J)).length,
                ((T.entries (π, J))[j.1]'j.2).slot = ((T_ch.entries sdc)[i.1]'i.2).slot := by
            intro i
            obtain ⟨Q', hQ', hsl⟩ := hcov _ (List.getElem_mem i.2)
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hQ'
            exact ⟨⟨j, hj⟩, hsl⟩
          let f : Fin (T_ch.entries sdc).length → Fin (T.entries (π, J)).length :=
            fun i ↦ (hpick i).choose
          have hf_inj : Function.Injective f := by
            intro a b hab
            have hslot_eq :
                ((T_ch.entries sdc)[a.1]'a.2).slot = ((T_ch.entries sdc)[b.1]'b.2).slot := by
              have ha := (hpick a).choose_spec
              have hb := (hpick b).choose_spec
              have hf_eq : f a = f b := hab
              change ((T.entries (π, J))[(f a).1]'(f a).2).slot = _ at ha
              change ((T.entries (π, J))[(f b).1]'(f b).2).slot = _ at hb
              rw [← ha, ← hb, hf_eq]
            have hnd_ch := (hT_ch.entries_valid sdc).2.1
            exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_ch).mp (by simpa using hslot_eq :
              ((T_ch.entries sdc).map PartialSol.slot)[a.1]'(by simp [a.2]) =
              ((T_ch.entries sdc).map PartialSol.slot)[b.1]'(by simp [b.2])))
          have hle := Fintype.card_le_of_injective f hf_inj
          simp only [Fintype.card_fin] at hle
          have hle_tau := (hT_ent (π, J)).1
          omega
        obtain ⟨Q_ch, hQ_ch_mem, hsl_ch⟩ :=
          (hT_ch.entries_complete sdc.1 sdc.2 hsdc_sub).resolve_left hnot_full Q hQ_ch
        obtain ⟨Q', hQ'_mem, hsl'⟩ := hcov Q_ch hQ_ch_mem
        exact ⟨Q', hQ'_mem, hsl'.trans hsl_ch⟩
    · intro hlt
      obtain ⟨C, hCsub, hCch, hCnf, hClen⟩ := hT_ch.ell_sound (hell_eq ▸ hlt)
      exact ⟨C, fun x hx ↦ hrange_eq ▸ hCsub x hx, hCch, hCnf, hClen.trans hell_eq.symm⟩
    · intro C hCsub hCch hCnf
      rw [hell_eq]
      exact hT_ch.ell_complete C (fun x hx ↦ hrange_eq.symm ▸ hCsub x hx) hCch hCnf

end DPMerge

end Papers.arxiv_2607_13677
