module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexuan Liu, "Trident Tableaux for
   Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux",
   arXiv:2609.28892, https://arxiv.org/abs/2609.28892v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28892.NetworkDecoding

import Mathlib.Data.Fintype.Card

/-!
# Right-Inverse Recovery for Decoded Networks

Proves the path-component structure and right-inverse recovery theorems for `decodeNet` and
`decodeFreeChoice` from Section 2.1 of Hexuan Liu, *Trident
Tableaux for Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux*
(`arXiv:2609.28892v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2609_28892.decodeNetRaw_isFreeTreeNode_iff`
- `Papers.arxiv_2609_28892.decodeCompStartEquivRaw`
- `Papers.arxiv_2609_28892.compIndexEquiv_decodeNetRaw`,
  `Papers.arxiv_2609_28892.compIndexEquiv_decodeNet`
- `Papers.arxiv_2609_28892.encodeLeafPerm_decodeNet`,
  `Papers.arxiv_2609_28892.encodeTableau_decodeNet`
- `Papers.arxiv_2609_28892.decodeChoiceClass`,
  `Papers.arxiv_2609_28892.encodeChoiceClass_decodeChoiceClass`

## Source correspondence

- `arxiv.tex` §2.1: verification that decoding followed by
  path-component wave indexing, word reading, and leaf reading recovers `(T, π)`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2609_28892

/-- Free tree nodes of `decodeNetRaw T π` are `.tree ⟨T.middle c, _⟩` for `c ≠ T.bottomCol`. -/
theorem decodeNetRaw_isFreeTreeNode_iff {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (v : DecodeVertex T) :
    IsFreeTreeNode (decodeNetRaw T π).1 v ↔
      ∃ c : Fin n, c ≠ T.bottomCol ∧ v = .tree ⟨T.middle c, by simp⟩ := by
  rw [isFreeTreeNode_iff, decodeNetRaw_isTreeNode_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨p, rfl⟩, hno⟩
    have hnr : otherTreeTarget T π p ≠ .ret := fun h ↦
      hno .ret (by simp [h]) ((decodeNetRaw_isRetNode_iff T π .ret).mpr rfl)
    rw [ne_eq, otherTreeTarget_eq_ret_iff, not_or] at hnr
    rcases T.cell_trichotomy p.1 with ⟨c, hc⟩ | ⟨c, hc⟩ | hb
    · refine ⟨c, fun heq ↦ hnr.2 (hc.symm.trans (congrArg T.middle heq)),
        congrArg DecodeVertex.tree (Subtype.ext hc.symm)⟩
    · exact (p.2 (hc ▸ T.rowSymbolAt_top c)).elim
    · exact (hnr.1 hb.symm).elim
  · rintro ⟨c, hc, rfl⟩
    refine ⟨⟨⟨T.middle c, by simp⟩, rfl⟩, fun w hw hret ↦ ?_⟩
    rw [decodeNetRaw_isRetNode_iff] at hret; subst hret
    rw [decodeNetRaw_digraph, decodeDigraph_adj_tree] at hw
    rcases hw with h | h
    · exact nextInComp_ne_ret T π _ h.symm
    · rw [otherTreeTarget_middle] at h; simp [hc] at h
      exact firstInComp_ne_ret T π c.succ h.symm

private lemma decodeNetRaw_middle_isFreeTreeNode {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) {c : Fin n} (hc : c ≠ T.bottomCol) :
    IsFreeTreeNode (decodeNetRaw T π).1 (.tree ⟨T.middle c, by simp⟩) :=
  (decodeNetRaw_isFreeTreeNode_iff T π _).mpr ⟨c, hc, rfl⟩

private def decodeStartVertex {n : ℕ} (T : TridentShapeTableau n) (π : Equiv.Perm (Fin (n + 1))) :
    Fin (n + 1) →
      DecodeVertex T ⊕ ({u : DecodeVertex T // IsFreeTreeNode (decodeNetRaw T π).1 u} × Bool) :=
  Fin.cases (.inl .root) fun c ↦
    if hc : c = T.bottomCol then .inl .ret
    else .inr (⟨.tree ⟨T.middle c, by simp⟩, decodeNetRaw_middle_isFreeTreeNode T π hc⟩, true)

private theorem decodeStartVertex_isPathCompStart {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    IsPathCompStart (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π))
      (decodeStartVertex T π i) := by
  rw [isPathCompStart_iff]
  refine Fin.cases (.inl ((subdivideNetwork_root _ _).trans
    (congrArg Sum.inl (decodeNetRaw_root T π))).symm) (fun c ↦ ?_) i
  dsimp only [decodeStartVertex, Fin.cases_succ]; split_ifs with hc
  · exact .inr ((subdivideNetwork_isRetNode_inl _ _ _).mpr
      ((decodeNetRaw_isRetNode_iff T π .ret).mpr rfl))
  · exact .inr (subdivideNetwork_isRetNode_inr_true _ _ _)

/-- Explicit path-component start indexing `Fin (n + 1) ≃ PathCompStart M₀` for `decodeNetRaw`. -/
noncomputable def decodeCompStartEquivRaw {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) :
    Fin (n + 1) ≃
      PathCompStart (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π)) := by
  let f : Fin (n + 1) →
      PathCompStart (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π)) :=
    fun i ↦ ⟨decodeStartVertex T π i, decodeStartVertex_isPathCompStart T π i⟩
  have hinj : Injective f := fun i₁ i₂ h ↦ by
    have hv : decodeStartVertex T π i₁ = decodeStartVertex T π i₂ := congrArg Subtype.val h
    rcases Fin.eq_zero_or_eq_succ i₁ with rfl | ⟨c₁, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ i₂ with rfl | ⟨c₂, rfl⟩
    · rfl
    · dsimp only [decodeStartVertex, Fin.cases_zero, Fin.cases_succ] at hv
      split_ifs at hv; simp at hv
    · dsimp only [decodeStartVertex, Fin.cases_zero, Fin.cases_succ] at hv
      split_ifs at hv; simp at hv
    · dsimp only [decodeStartVertex, Fin.cases_succ] at hv
      by_cases h1 : c₁ = T.bottomCol <;> by_cases h2 : c₂ = T.bottomCol
      · exact congrArg Fin.succ (h1.trans h2.symm)
      · simp [h1, h2] at hv
      · simp [h1, h2] at hv
      · simp only [h1, h2, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, and_true,
          Subtype.mk.injEq, DecodeVertex.tree.injEq] at hv
        exact congrArg Fin.succ (T.middle_strictMono.injective hv)
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [Fintype.card_fin, card_pathCompStart_subdivideNetwork]⟩)

@[simp] theorem decodeCompStartEquivRaw_zero {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) : (decodeCompStartEquivRaw T π 0).1 = .inl .root := by rfl

@[simp] theorem decodeCompStartEquivRaw_succ {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (c : Fin n) :
    (decodeCompStartEquivRaw T π c.succ).1 =
      if hc : c = T.bottomCol then .inl .ret
      else .inr (⟨.tree ⟨T.middle c, by simp⟩,
        (decodeNetRaw_isFreeTreeNode_iff T π _).mpr ⟨c, hc, rfl⟩⟩, true) := by rfl

private theorem otherFreeChild_decodeFreeChoiceRaw {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) {c : Fin n} (hc : c ≠ T.bottomCol) :
    (otherFreeChild (decodeNetRaw T π).1
      ⟨.tree ⟨T.middle c, by simp⟩, decodeNetRaw_middle_isFreeTreeNode T π hc⟩
      (decodeFreeChoiceRaw T π
        ⟨.tree ⟨T.middle c, by simp⟩, decodeNetRaw_middle_isFreeTreeNode T π hc⟩)).1 =
      firstInComp T π c.succ := by
  let u : {u : DecodeVertex T // IsFreeTreeNode (decodeNetRaw T π).1 u} :=
    ⟨.tree ⟨T.middle c, by simp⟩, decodeNetRaw_middle_isFreeTreeNode T π hc⟩
  have hadj : (decodeNetRaw T π).1.digraph.Adj u.1 (firstInComp T π c.succ) := by
    rw [decodeNetRaw_digraph, decodeDigraph_adj_tree]
    right; rw [otherTreeTarget_middle]; simp [hc]
  rcases eq_or_eq_otherFreeChild (decodeNetRaw T π).1 u (decodeFreeChoiceRaw T π u)
    ⟨firstInComp T π c.succ, hadj⟩ with heq | heq
  · have h1 := congrArg Subtype.val heq; dsimp only at h1; rw [decodeFreeChoiceRaw_tree] at h1
    exact absurd h1 (firstInComp_ne_nextInComp T π c.succ _)
  · exact (congrArg Subtype.val heq).symm

private theorem compStart_depth_firstInComp {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    compStart (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π))
        (.inl (firstInComp T π i)) = decodeCompStartEquivRaw T π i ∧
      compDepth (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π))
        (.inl (firstInComp T π i)) = 1 := by
  have hnr : ¬ (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π)).IsRetNode
      (.inl (firstInComp T π i)) := fun h ↦ firstInComp_ne_ret T π i
    ((decodeNetRaw_isRetNode_iff T π _).mp ((subdivideNetwork_isRetNode_inl _ _ _).mp h))
  have hadj : (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π)).digraph.Adj
      (decodeCompStartEquivRaw T π i).1 (.inl (firstInComp T π i)) := by
    refine Fin.cases ?_ (fun c ↦ ?_) i
    · rw [decodeCompStartEquivRaw_zero, subdivideNetwork_digraph, subdivideDigraph_adj_inl_inl]
      exact ⟨by simp, fun h ↦ h.isTreeNode.ne_root (decodeNetRaw_root T π).symm⟩
    · rw [decodeCompStartEquivRaw_succ]; split_ifs with hc
      · rw [subdivideNetwork_digraph, subdivideDigraph_adj_inl_inl]
        exact ⟨by simp [hc], fun h ↦
          ((decodeNetRaw_isRetNode_iff T π .ret).mpr rfl).not_isTreeNode h.isTreeNode⟩
      · rw [subdivideNetwork_digraph, subdivideDigraph_adj_inr_true_inl]
        exact (otherFreeChild_decodeFreeChoiceRaw T π hc).symm
  rw [compStart_eq_of_adj_not_ret hadj hnr, compDepth_eq_succ_of_adj_not_ret hadj hnr]
  simp

private theorem adj_nextInComp_step {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (q : {q : Fin (2 * n + 1) // T.rowSymbolAt q ≠ .top}) :
    compStart (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π))
        (.inl (nextInComp T π q)) =
      compStart (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π))
        (.inl (.tree q)) ∧
    compDepth (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π))
        (.inl (nextInComp T π q)) =
      compDepth (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π))
        (.inl (.tree q)) + (if IsFreeTreeNode (decodeNetRaw T π).1 (.tree q) then 2 else 1) := by
  let M₀ := subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π)
  have hnr : ¬ M₀.IsRetNode (.inl (nextInComp T π q)) := fun h ↦
    nextInComp_ne_ret T π q ((decodeNetRaw_isRetNode_iff T π _).mp
      ((subdivideNetwork_isRetNode_inl _ _ _).mp h))
  split_ifs with hf
  · let u : {u : DecodeVertex T // IsFreeTreeNode (decodeNetRaw T π).1 u} := ⟨.tree q, hf⟩
    have ha1 : M₀.digraph.Adj (.inl (.tree q)) (.inr (u, false)) := by
      rw [subdivideNetwork_digraph, subdivideDigraph_adj_inl_inr]
    have ha2 : M₀.digraph.Adj (.inr (u, false)) (.inl (nextInComp T π q)) := by
      rw [subdivideNetwork_digraph, subdivideDigraph_adj_inr_false_inl]
      exact (decodeFreeChoiceRaw_tree T π q hf).symm
    have hnr1 := subdivideNetwork_not_isRetNode_inr_false (decodeNetRaw T π).1
      (decodeFreeChoiceRaw T π) u
    rw [compStart_eq_of_adj_not_ret ha2 hnr, compStart_eq_of_adj_not_ret ha1 hnr1,
      compDepth_eq_succ_of_adj_not_ret ha2 hnr, compDepth_eq_succ_of_adj_not_ret ha1 hnr1]
    exact ⟨rfl, rfl⟩
  · have ha : M₀.digraph.Adj (.inl (.tree q)) (.inl (nextInComp T π q)) := by
      rw [subdivideNetwork_digraph, subdivideDigraph_adj_inl_inl]; exact ⟨by simp, hf⟩
    rw [compStart_eq_of_adj_not_ret ha hnr, compDepth_eq_succ_of_adj_not_ret ha hnr]
    exact ⟨rfl, rfl⟩

private theorem compStart_depth_tree_aux {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) :
    ∀ (k : ℕ) (hk : k < 2 * n + 1) (hp : T.rowSymbolAt ⟨k, hk⟩ ≠ .top),
      compStart (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π))
          (.inl (.tree ⟨⟨k, hk⟩, hp⟩)) = decodeCompStartEquivRaw T π (compIdxT T ⟨k, hk⟩) ∧
        1 ≤ compDepth (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π))
          (.inl (.tree ⟨⟨k, hk⟩, hp⟩)) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hp
    let p : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top} := ⟨⟨k, hk⟩, hp⟩
    let i := compIdxT T p.1; let S := (compNonTop T i).filter (fun r ↦ r < p.1)
    by_cases hne : S.Nonempty
    · obtain ⟨hq₀_idx, hq₀_sym⟩ := (mem_compNonTop T i (S.max' hne)).mp
        (mem_filter.mp (S.max'_mem hne)).1
      let q : {q : Fin (2 * n + 1) // T.rowSymbolAt q ≠ .top} := ⟨S.max' hne, hq₀_sym⟩
      have hnext : nextInComp T π q = .tree p := (nextInComp_eq_tree_iff T π q p).mpr
        ⟨(mem_nextNonTop T q.1 p.1).mpr ⟨(mem_filter.mp (S.max'_mem hne)).2, hq₀_idx.symm, p.2⟩,
          fun r hr ↦ not_lt.mp fun hlt ↦ by
            obtain ⟨hqr, hr_idx, hr_sym⟩ := (mem_nextNonTop T q.1 r).mp hr
            exact not_le_of_gt hqr (S.le_max' r
              (mem_filter.mpr ⟨(mem_compNonTop T i r).mpr ⟨hr_idx.trans hq₀_idx, hr_sym⟩, hlt⟩))⟩
      obtain ⟨ihs, _⟩ := ih (S.max' hne).val (mem_filter.mp (S.max'_mem hne)).2
        (S.max' hne).isLt hq₀_sym
      obtain ⟨hs, hd⟩ := adj_nextInComp_step T π q
      dsimp only [p] at hnext; rw [hnext] at hs hd; rw [hs, hd, ihs, hq₀_idx]
      exact ⟨rfl, by split_ifs <;> omega⟩
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hne
      have hfirst : firstInComp T π i = .tree p := (firstInComp_eq_tree_iff T π i p).mpr
        ⟨(mem_compNonTop T i p.1).mpr ⟨rfl, p.2⟩,
          fun r hr ↦ not_lt.mp fun hlt ↦ hne r (mem_filter.mpr ⟨hr, hlt⟩)⟩
      obtain ⟨hs, hd⟩ := compStart_depth_firstInComp T π i
      dsimp only [p] at hfirst; rw [hfirst] at hs hd; exact ⟨hs, by rw [hd]⟩

private theorem compStart_decodeNetRaw_tree {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (p : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top}) :
    compStart (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π)) (.inl (.tree p)) =
      decodeCompStartEquivRaw T π (compIdxT T p.1) :=
  (compStart_depth_tree_aux T π p.1.val p.1.isLt p.2).1

private theorem compDepth_decodeNetRaw_tree_pos {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (p : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top}) :
    1 ≤ compDepth (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π))
      (.inl (.tree p)) :=
  (compStart_depth_tree_aux T π p.1.val p.1.isLt p.2).2

private theorem compDepth_decodeNetRaw_lt_of_lt {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) {q p : {x : Fin (2 * n + 1) // T.rowSymbolAt x ≠ .top}}
    (hlt : q.1 < p.1) (hidx : compIdxT T q.1 = compIdxT T p.1) :
    compDepth (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π)) (.inl (.tree q)) +
        (if IsFreeTreeNode (decodeNetRaw T π).1 (.tree q) then 1 else 0) <
      compDepth (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π))
        (.inl (.tree p)) := by
  let M₀ := subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π)
  suffices ∀ (d : ℕ) (x : {x : Fin (2 * n + 1) // T.rowSymbolAt x ≠ .top}),
      p.1.val - x.1.val = d → x.1 < p.1 → compIdxT T x.1 = compIdxT T p.1 →
      compDepth M₀ (.inl (.tree x)) +
          (if IsFreeTreeNode (decodeNetRaw T π).1 (.tree x) then 1 else 0) <
        compDepth M₀ (.inl (.tree p)) from this (p.1.val - q.1.val) q rfl hlt hidx
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x hd hxp hidx_xp
    let S := nextNonTop T x.1
    have hpS : p.1 ∈ S := (mem_nextNonTop T x.1 p.1).mpr ⟨hxp, hidx_xp.symm, p.2⟩
    let r₀ := S.min' ⟨p.1, hpS⟩; have hr₀_mem := S.min'_mem ⟨p.1, hpS⟩
    obtain ⟨hxr, hr_idx, hr_sym⟩ := (mem_nextNonTop T x.1 r₀).mp hr₀_mem
    let r : {x : Fin (2 * n + 1) // T.rowSymbolAt x ≠ .top} := ⟨r₀, hr_sym⟩
    have hnext : nextInComp T π x = .tree r :=
      (nextInComp_eq_tree_iff T π x r).mpr ⟨hr₀_mem, fun z hz ↦ S.min'_le z hz⟩
    have hstep := (adj_nextInComp_step T π x).2; rw [hnext] at hstep
    rcases eq_or_lt_of_le (S.min'_le p.1 hpS) with heq | hr_lt
    · have hrp : r = p := Subtype.ext heq; dsimp only [M₀]; rw [← hrp, hstep]; split_ifs <;> omega
    · have hdec : p.1.val - r.1.val < d := by
        change p.1.val - r₀.val < d; have : x.1.val < r₀.val := hxr
        have : r₀.val < p.1.val := hr_lt; omega
      have ih_r := ih (p.1.val - r.1.val) hdec r rfl hr_lt (hr_idx.trans hidx_xp)
      have h1 : compDepth M₀ (.inl (.tree x)) +
            (if IsFreeTreeNode (decodeNetRaw T π).1 (.tree x) then 1 else 0) <
          compDepth M₀ (.inl (.tree r)) := by dsimp only [M₀]; rw [hstep]; split_ifs <;> omega
      exact lt_trans h1 (lt_of_le_of_lt (Nat.le_add_right _ _) ih_r)

private theorem decodeCompStart_adj_bounds {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (c : Fin n)
    {p : DecodeVertex T ⊕ ({u : DecodeVertex T // IsFreeTreeNode (decodeNetRaw T π).1 u} × Bool)}
    (hp : (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π)).digraph.Adj p
      (decodeCompStartEquivRaw T π c.succ).1) :
    (decodeCompStartEquivRaw T π).symm
        (compStart (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π)) p) < c.succ ∧
      toLex (((decodeCompStartEquivRaw T π).symm
          (compStart (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π)) p)).val,
          compDepth (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π)) p) ≤
        toLex ((compIdxT T (T.middle c)).val,
          compDepth (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π))
            (.inl (.tree ⟨T.middle c, by simp⟩)) + (if c = T.bottomCol then 0 else 1)) := by
  let N₀ := decodeNetRaw T π; let ch₀ := decodeFreeChoiceRaw T π
  let M₀ := subdivideNetwork N₀.1 ch₀
  rw [decodeCompStartEquivRaw_succ] at hp; split_ifs at hp with hc <;>
    rw [subdivideNetwork_digraph] at hp
  · subst hc; simp only [↓reduceIte, Nat.add_zero]
    rcases p with v | ⟨u, _ | _⟩
    · rw [subdivideDigraph_adj_inl_inl] at hp
      obtain ⟨q, rfl⟩ : ∃ q, v = .tree q := by
        rw [decodeNetRaw_digraph] at hp; rcases v with _ | l | q | _
        · simp [eq_comm, firstInComp_ne_ret] at hp
        · simp at hp
        · exact ⟨q, rfl⟩
        · simp [eq_comm, firstInComp_ne_ret] at hp
      have hstart : (decodeCompStartEquivRaw T π).symm (compStart M₀ (.inl (.tree q))) =
          compIdxT T q.1 := by
        dsimp only [M₀]
        rw [compStart_decodeNetRaw_tree, (decodeCompStartEquivRaw T π).symm_apply_apply]
      have hadj := hp.1; rw [decodeNetRaw_digraph, decodeDigraph_adj_tree] at hadj
      rcases hadj with h | h
      · exact (nextInComp_ne_ret T π q h.symm).elim
      · rw [← eq_comm, otherTreeTarget_eq_ret_iff] at h; rw [hstart]; rcases h with hb | hm
        · refine ⟨hb ▸ compIdxT_bottom_lt T, ?_⟩
          rw [show q = ⟨T.bottom, by simp⟩ from Subtype.ext hb, Prod.Lex.toLex_le_toLex]
          rcases lt_or_eq_of_le (compIdxT_monotone T T.bottom_lt_middle.le) with hlt | heq
          · exact .inl (Fin.lt_def.mp hlt)
          · have hd := compDepth_decodeNetRaw_lt_of_lt T π (q := ⟨T.bottom, by simp⟩)
              (p := ⟨T.middle T.bottomCol, by simp⟩) T.bottom_lt_middle heq
            exact .inr ⟨congrArg Fin.val heq,
              le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hd)⟩
        · refine ⟨hm ▸ compIdxT_middle_lt T T.bottomCol, ?_⟩
          rw [show q = ⟨T.middle T.bottomCol, by simp⟩ from Subtype.ext hm]
    · rw [subdivideDigraph_adj_inr_false_inl] at hp
      exact (u.2.not_isRetNode_of_adj ((ch₀ u).2)
        (hp ▸ (decodeNetRaw_isRetNode_iff T π .ret).mpr rfl)).elim
    · rw [subdivideDigraph_adj_inr_true_inl] at hp
      exact (u.2.not_isRetNode_of_adj ((otherFreeChild N₀.1 u (ch₀ u)).2)
        (hp ▸ (decodeNetRaw_isRetNode_iff T π .ret).mpr rfl)).elim
  · simp only [hc, ↓reduceIte]
    let p_m : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top} := ⟨T.middle c, by simp⟩
    rcases p with v | ⟨u', _ | _⟩
    · rw [subdivideDigraph_adj_inl_inr] at hp; rw [hp]
      change (decodeCompStartEquivRaw T π).symm (compStart M₀ (.inl (.tree p_m))) < c.succ ∧ _
      dsimp only [M₀]
      rw [compStart_decodeNetRaw_tree, (decodeCompStartEquivRaw T π).symm_apply_apply]
      exact ⟨compIdxT_middle_lt T c, Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl, Nat.le_succ _⟩)⟩
    · rw [subdivideDigraph_adj_inr_false_inr_true] at hp
      have hnr1 := subdivideNetwork_not_isRetNode_inr_false N₀.1 ch₀ u'
      have ha1 : M₀.digraph.Adj (.inl u'.1) (.inr (u', false)) := by
        rw [subdivideNetwork_digraph, subdivideDigraph_adj_inl_inr]
      rw [compStart_eq_of_adj_not_ret ha1 hnr1, compDepth_eq_succ_of_adj_not_ret ha1 hnr1, hp]
      change (decodeCompStartEquivRaw T π).symm (compStart M₀ (.inl (.tree p_m))) < c.succ ∧ _
      dsimp only [M₀]
      rw [compStart_decodeNetRaw_tree, (decodeCompStartEquivRaw T π).symm_apply_apply]
      exact ⟨compIdxT_middle_lt T c, le_rfl⟩
    · exact (subdivideDigraph_adj_inr_true_inr _ _ _ _ _ hp).elim

private theorem decodeCompStartEquivRaw_maxParentKey {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (c : Fin n) :
    maxParentKeyOf (decodeCompStartEquivRaw T π) c =
      toLex ((compIdxT T (T.middle c)).val,
        compDepth (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π))
          (.inl (.tree ⟨T.middle c, by simp⟩)) + (if c = T.bottomCol then 0 else 1)) := by
  let N₀ := decodeNetRaw T π; let ch₀ := decodeFreeChoiceRaw T π
  let M₀ := subdivideNetwork N₀.1 ch₀; let f := decodeCompStartEquivRaw T π
  refine le_antisymm ((maxParentKeyOf_le_iff f c).mpr fun p hp ↦
    (decodeCompStart_adj_bounds T π c hp).2) ?_
  by_cases hc : c = T.bottomCol
  · subst hc; simp only [↓reduceIte, Nat.add_zero]
    let p_m : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top} := ⟨T.middle T.bottomCol, by simp⟩
    have hm_adj : M₀.digraph.Adj (.inl (.tree p_m)) (f T.bottomCol.succ).1 := by
      change M₀.digraph.Adj _ (decodeCompStartEquivRaw T π T.bottomCol.succ).1
      rw [decodeCompStartEquivRaw_succ]; simp only [↓reduceDIte]
      rw [subdivideNetwork_digraph, subdivideDigraph_adj_inl_inl]
      refine ⟨by rw [decodeNetRaw_digraph, decodeDigraph_adj_tree]
                 right; rw [otherTreeTarget_middle]; simp, fun hf ↦ ?_⟩
      obtain ⟨c', hc', heq⟩ := (decodeNetRaw_isFreeTreeNode_iff T π _).mp hf
      exact hc' (T.middle_strictMono.injective
        (congrArg Subtype.val (DecodeVertex.tree.inj heq)).symm)
    have hkey := le_maxParentKeyOf_of_adj f T.bottomCol hm_adj
    rwa [show compStart M₀ (.inl (.tree p_m)) = f (compIdxT T (T.middle T.bottomCol)) from
      compStart_decodeNetRaw_tree T π p_m, f.symm_apply_apply] at hkey
  · simp only [hc, ↓reduceIte]
    let u : {u : DecodeVertex T // IsFreeTreeNode N₀.1 u} :=
      ⟨.tree ⟨T.middle c, by simp⟩, decodeNetRaw_middle_isFreeTreeNode T π hc⟩
    have ha1 : M₀.digraph.Adj (.inl u.1) (.inr (u, false)) := by
      rw [subdivideNetwork_digraph, subdivideDigraph_adj_inl_inr]
    have ha2 : M₀.digraph.Adj (.inr (u, false)) (f c.succ).1 := by
      change M₀.digraph.Adj _ (decodeCompStartEquivRaw T π c.succ).1
      rw [decodeCompStartEquivRaw_succ]; simp only [hc, ↓reduceDIte]
      dsimp only [M₀]; rw [subdivideNetwork_digraph, subdivideDigraph_adj_inr_false_inr_true]
    have hnr1 := subdivideNetwork_not_isRetNode_inr_false N₀.1 ch₀ u
    have hkey := le_maxParentKeyOf_of_adj f c ha2
    rw [compStart_eq_of_adj_not_ret ha1 hnr1, compDepth_eq_succ_of_adj_not_ret ha1 hnr1,
      show compStart M₀ (.inl u.1) = f (compIdxT T (T.middle c)) from
        compStart_decodeNetRaw_tree T π ⟨T.middle c, by simp⟩, f.symm_apply_apply] at hkey
    exact hkey

/-- `compIndexEquiv` on `(decodeNetRaw T π, decodeFreeChoiceRaw T π)` agrees with
`decodeCompStartEquivRaw T π`. -/
theorem compIndexEquiv_decodeNetRaw {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) :
    compIndexEquiv (decodeNetRaw T π) (decodeFreeChoiceRaw T π) =
      decodeCompStartEquivRaw T π := by
  let N₀ := decodeNetRaw T π; let ch₀ := decodeFreeChoiceRaw T π
  let M₀ := subdivideNetwork N₀.1 ch₀; let f := decodeCompStartEquivRaw T π
  have hf0 : f 0 = rootStart M₀ := Subtype.ext ((decodeCompStartEquivRaw_zero T π).trans
    ((congrArg Sum.inl (decodeNetRaw_root T π).symm).trans
      ((subdivideNetwork_root N₀.1 ch₀).symm.trans (rootStart_val M₀).symm)))
  symm; refine compIndexEquiv_unique N₀ ch₀ f hf0
    (fun c p hp ↦ (decodeCompStart_adj_bounds T π c hp).1) fun c₁ c₂ hlt ↦ ?_
  rw [decodeCompStartEquivRaw_maxParentKey T π c₁, decodeCompStartEquivRaw_maxParentKey T π c₂,
    Prod.Lex.toLex_lt_toLex]
  have hm_lt : T.middle c₁ < T.middle c₂ := T.middle_strictMono hlt
  rcases lt_or_eq_of_le (compIdxT_monotone T hm_lt.le) with hidx_lt | hidx_eq
  · exact .inl (Fin.lt_def.mp hidx_lt)
  · refine .inr ⟨congrArg Fin.val hidx_eq, ?_⟩
    have hd := compDepth_decodeNetRaw_lt_of_lt T π
      (q := ⟨T.middle c₁, by simp⟩) (p := ⟨T.middle c₂, by simp⟩) hm_lt hidx_eq
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) (ne_of_lt hlt)
    · split_ifs at hd <;> omega
    · simp only [decodeNetRaw_middle_isFreeTreeNode T π h1, ↓reduceIte] at hd; omega
    · simp only [decodeNetRaw_middle_isFreeTreeNode T π h1, ↓reduceIte] at hd; omega

private theorem compIndexEquiv_subdivideIso_eq {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : OneRetTreeChild V₁ (n + 1)} {N₂ : OneRetTreeChild V₂ (n + 1)}
    (e : NetworkIso N₁.1 N₂.1) (ch₁ : FreeEdgeChoice N₁.1) (i : Fin (n + 1)) :
    (compIndexEquiv N₂ (e.freeEdgeChoiceEquiv ch₁) i).1 =
      e.subdivideIso ch₁ (compIndexEquiv N₁ ch₁ i).1 := by
  let E := e.subdivideIso ch₁; let ch₂ := e.freeEdgeChoiceEquiv ch₁
  let sEquiv : PathCompStart (subdivideNetwork N₁.1 ch₁) ≃
      PathCompStart (subdivideNetwork N₂.1 ch₂) :=
    E.toIso.toEquiv.subtypeEquiv fun x ↦ (isPathCompStart_iff _).trans ((or_congr
      ⟨fun h ↦ (congrArg E h).trans E.map_root, fun h ↦ E.toIso.injective (h.trans E.map_root.symm)⟩
      (E.isRetNode_iff x).symm).trans (isPathCompStart_iff _).symm)
  let g := (compIndexEquiv N₂ ch₂).trans sEquiv.symm
  have hg_val : ∀ j, E (g j).1 = (compIndexEquiv N₂ ch₂ j).1 :=
    fun j ↦ E.toIso.toEquiv.apply_symm_apply _
  have hg_symm : ∀ p, g.symm (compStart (subdivideNetwork N₁.1 ch₁) p) =
      (compIndexEquiv N₂ ch₂).symm (compStart (subdivideNetwork N₂.1 ch₂) (E p)) := fun p ↦ by
    have hs : sEquiv (compStart (subdivideNetwork N₁.1 ch₁) p) =
        compStart (subdivideNetwork N₂.1 ch₂) (E p) :=
      Subtype.ext (E.map_compStart_and_depth p).1.symm
    simp [g, hs]
  have hg0 : g 0 = rootStart (subdivideNetwork N₁.1 ch₁) := Subtype.ext (E.toIso.injective
    ((hg_val 0).trans (((congrArg Subtype.val (compIndexEquiv_zero N₂ ch₂)).trans
      (rootStart_val _)).trans (E.map_root.symm.trans (congrArg E (rootStart_val _).symm)))))
  have hg_par : ∀ (c : Fin n) p, (subdivideNetwork N₁.1 ch₁).digraph.Adj p (g c.succ).1 →
      g.symm (compStart (subdivideNetwork N₁.1 ch₁) p) < c.succ := fun c p hp ↦ by
    rw [hg_symm p]; exact compIndex_parent_lt N₂ ch₂ c (hg_val c.succ ▸ (E.map_adj_iff p _).mpr hp)
  have hkey : maxParentKeyOf g = compMaxParentKey N₂ ch₂ := by
    funext c; refine le_antisymm ?_ ?_
    · rw [maxParentKeyOf_le_iff]; intro p hp
      rw [hg_symm p, ← (E.map_compStart_and_depth p).2, compMaxParentKey_apply]
      exact le_maxParentKeyOf_of_adj (compIndexEquiv N₂ ch₂) c
        (hg_val c.succ ▸ (E.map_adj_iff p _).mpr hp)
    · rw [compMaxParentKey_apply, maxParentKeyOf_le_iff]; intro q hq
      have hp : (subdivideNetwork N₁.1 ch₁).digraph.Adj (E.symm q) (g c.succ).1 :=
        (E.map_adj_iff _ _).mp (by rw [E.apply_symm_apply q, hg_val c.succ]; exact hq)
      have hq' := E.apply_symm_apply q; have hd := (E.map_compStart_and_depth (E.symm q)).2
      rw [← hq', hd, ← hg_symm (E.symm q)]; exact le_maxParentKeyOf_of_adj g c hp
  exact (hg_val i).symm.trans (congrArg (fun f ↦ E (f i).1)
    (compIndexEquiv_unique N₁ ch₁ g hg0 hg_par (hkey ▸ compMaxParentKey_strictMono N₂ ch₂)))

/-- Action of `compIndexEquiv` on `(decodeNet T π, decodeFreeChoice T π)` via `decodeNetIso`. -/
theorem compIndexEquiv_decodeNet {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    (compIndexEquiv (decodeNet T π) (decodeFreeChoice T π) i).1 =
      (decodeNetIso T π).subdivideIso (decodeFreeChoiceRaw T π)
        (decodeCompStartEquivRaw T π i).1 := by
  rw [decodeFreeChoice_def, compIndexEquiv_subdivideIso_eq, compIndexEquiv_decodeNetRaw]

private theorem compStart_decodeNetRaw_leaf {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    compStart (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π))
        (.inl (.leaf (π i))) = decodeCompStartEquivRaw T π i := by
  let S := compNonTop T i
  by_cases hne : S.Nonempty
  · obtain ⟨hq_idx, hq_sym⟩ := (mem_compNonTop T i (S.max' hne)).mp (S.max'_mem hne)
    let q : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top} := ⟨S.max' hne, hq_sym⟩
    have hnext : nextInComp T π q = .leaf (π i) := (nextInComp_eq_leaf_iff T π q (π i)).mpr
      ⟨Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦ by
        obtain ⟨hqr, hr_idx, hr_sym⟩ := (mem_nextNonTop T q.1 r).mp hr
        exact not_le_of_gt hqr
          (S.le_max' r ((mem_compNonTop T i r).mpr ⟨hr_idx.trans hq_idx, hr_sym⟩)),
      congrArg π hq_idx⟩
    obtain ⟨hs, _⟩ := adj_nextInComp_step T π q
    rw [hnext] at hs; rw [hs, compStart_decodeNetRaw_tree, hq_idx]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hfirst : firstInComp T π i = .leaf (π i) :=
      (firstInComp_eq_leaf_iff T π i (π i)).mpr ⟨hne, rfl⟩
    obtain ⟨hs, _⟩ := compStart_depth_firstInComp T π i; rwa [hfirst] at hs

/-- Right-inverse recovery of the leaf permutation on `decodeNetRaw T π`. -/
theorem encodeLeafPerm_decodeNetRaw {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) :
    encodeLeafPerm (decodeNetRaw T π) (decodeFreeChoiceRaw T π) = π := by
  apply Equiv.ext; intro i
  let N₀ := decodeNetRaw T π; let ch₀ := decodeFreeChoiceRaw T π
  have hl : (subdivideNetwork N₀.1 ch₀).IsLeaf (.inl (.leaf (π i))) :=
    (subdivideNetwork_isLeaf_inl N₀.1 ch₀ _).mpr ((decodeNetRaw_isLeaf_iff T π _).mpr ⟨π i, rfl⟩)
  have h1 := leafLabel_encodeLeafPerm N₀ ch₀ i
  have h2 := compLeaf_compStart_of_isLeaf N₀ ch₀ hl
  rw [compStart_decodeNetRaw_leaf T π i, ← compIndexEquiv_decodeNetRaw T π] at h2
  have h3 := (congrArg Subtype.val h2).symm.trans h1.symm
  rw [subdivideNetwork_leafLabel_val, decodeNetRaw_leafLabel_val] at h3
  exact (DecodeVertex.leaf.inj (Sum.inl.inj h3)).symm

private noncomputable def decodeReadVertex {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (p : Fin (2 * n + 1)) :
    ReadVertex (decodeNetRaw T π) (decodeFreeChoiceRaw T π) :=
  if hp : T.rowSymbolAt p = .top then
    ⟨(decodeCompStartEquivRaw T π (compIdxT T p)).1, isReadVertex_of_isRetNode <| by
      obtain ⟨c, rfl⟩ := (T.rowSymbolAt_eq_top_iff p).mp hp
      rw [compIdxT_top, ← compIndexEquiv_decodeNetRaw T π]
      exact isRetNode_compIndexEquiv_succ _ _ c⟩
  else
    ⟨.inl (.tree ⟨p, hp⟩),
      isReadVertex_of_isTreeNode ((decodeNetRaw_isTreeNode_iff T π _).mpr ⟨_, rfl⟩)⟩

private theorem decodeReadVertex_top {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (c : Fin n) :
    (decodeReadVertex T π (T.top c)).1 = (decodeCompStartEquivRaw T π c.succ).1 := by
  dsimp only [decodeReadVertex]; simp

private theorem decodeReadVertex_of_ne_top {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) {p : Fin (2 * n + 1)} (hp : T.rowSymbolAt p ≠ .top) :
    decodeReadVertex T π p = ⟨.inl (.tree ⟨p, hp⟩),
      isReadVertex_of_isTreeNode ((decodeNetRaw_isTreeNode_iff T π _).mpr ⟨_, rfl⟩)⟩ := by
  dsimp only [decodeReadVertex]; simp [hp]

private theorem vertexKey_decodeReadVertex {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (p : Fin (2 * n + 1)) :
    ∃ d : ℕ,
      vertexKey (decodeNetRaw T π) (decodeFreeChoiceRaw T π) (decodeReadVertex T π p).1 =
        toLex ((compIdxT T p).val, d) ∧ (d = 0 ↔ T.rowSymbolAt p = .top) ∧
      (∀ hp : T.rowSymbolAt p ≠ .top,
        d = compDepth (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π))
          (.inl (.tree ⟨p, hp⟩))) := by
  by_cases htop : T.rowSymbolAt p = .top
  · obtain ⟨c, hc⟩ := (T.rowSymbolAt_eq_top_iff p).mp htop
    refine ⟨0, ?_, by simp [htop], fun hp ↦ (hp htop).elim⟩
    rw [← hc, decodeReadVertex_top, ← compIndexEquiv_decodeNetRaw T π, vertexKey_compIndexEquiv,
      compIdxT_top]
  · refine ⟨compDepth (subdivideNetwork (decodeNetRaw T π).1 (decodeFreeChoiceRaw T π))
      (.inl (.tree ⟨p, htop⟩)), ?_, ?_, fun _ ↦ rfl⟩
    · rw [decodeReadVertex_of_ne_top T π htop, vertexKey_apply, compStart_decodeNetRaw_tree,
        ← compIndexEquiv_decodeNetRaw T π, Equiv.symm_apply_apply]
    · have hpos := compDepth_decodeNetRaw_tree_pos T π ⟨p, htop⟩
      exact ⟨fun h0 ↦ by omega, fun h ↦ (htop h).elim⟩

private theorem vertexKey_decodeReadVertex_strictMono {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) :
    StrictMono fun p : Fin (2 * n + 1) ↦
      vertexKey (decodeNetRaw T π) (decodeFreeChoiceRaw T π) (decodeReadVertex T π p).1 := by
  intro p q hpq; dsimp only
  obtain ⟨dp, hkp, hdp0, hdp⟩ := vertexKey_decodeReadVertex T π p
  obtain ⟨dq, hkq, hdq0, hdq⟩ := vertexKey_decodeReadVertex T π q
  rw [hkp, hkq, Prod.Lex.toLex_lt_toLex]
  rcases lt_or_eq_of_le (compIdxT_monotone T hpq.le) with hlt | heq
  · exact .inl (Fin.lt_def.mp hlt)
  · refine .inr ⟨congrArg Fin.val heq, ?_⟩
    have hq_nt : T.rowSymbolAt q ≠ .top := fun htop ↦ by
      obtain ⟨c, hc⟩ := (T.rowSymbolAt_eq_top_iff q).mp htop
      have hlt' : compIdxT T p < c.succ := (compIdxT_lt_succ_iff T p c).mpr (hc.symm ▸ hpq)
      rw [heq, ← hc, compIdxT_top] at hlt'; exact lt_irrefl _ hlt'
    by_cases hp_top : T.rowSymbolAt p = .top
    · have hp0 : dp = 0 := hdp0.mpr hp_top
      have hqpos : 0 < dq := Nat.pos_of_ne_zero fun h0 ↦ hq_nt (hdq0.mp h0)
      omega
    · rw [hdp hp_top, hdq hq_nt]
      exact lt_of_le_of_lt (Nat.le_add_right _ _)
        (compDepth_decodeNetRaw_lt_of_lt T π (q := ⟨p, hp_top⟩) (p := ⟨q, hq_nt⟩) hpq heq)

private theorem strictMono_fin_ge' {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f) :
    ∀ (m : ℕ) (hm : m < k), m ≤ (f ⟨m, hm⟩).val
  | 0, _ => Nat.zero_le _
  | m + 1, hm => by
    have hlt := Fin.lt_def.mp
      (hf (a := ⟨m, by omega⟩) (b := ⟨m + 1, hm⟩) (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)))
    have := strictMono_fin_ge' hf m (by omega); omega

private theorem readPosEquiv_decodeReadVertex {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (p : Fin (2 * n + 1)) :
    readPosEquiv (decodeNetRaw T π) (decodeFreeChoiceRaw T π) (decodeReadVertex T π p) = p := by
  let N₀ := decodeNetRaw T π; let ch₀ := decodeFreeChoiceRaw T π
  have hinj : Injective (decodeReadVertex T π) := fun _ _ h ↦
    (vertexKey_decodeReadVertex_strictMono T π).injective
      (congrArg (fun r : ReadVertex N₀ ch₀ ↦ vertexKey N₀ ch₀ r.1) h)
  let g := (Equiv.ofBijective (decodeReadVertex T π)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by rw [Fintype.card_fin, card_readVertex]⟩)).trans (readPosEquiv N₀ ch₀)
  have hg : StrictMono g := fun a b hab ↦
    (readPosEquiv_lt_iff N₀ ch₀).mpr (vertexKey_decodeReadVertex_strictMono T π hab)
  have hgs : StrictMono g.symm := fun a b hab ↦
    not_le.mp fun hle ↦ not_le_of_gt hab (by simpa using hg.monotone hle)
  have h2 := strictMono_fin_ge' hgs (g p).val (g p).isLt
  rw [g.symm_apply_apply] at h2
  exact Fin.ext (le_antisymm h2 (strictMono_fin_ge' hg p.val p.isLt))

private theorem readParents_image_decodeNetRaw {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (c : Fin n) :
    (readParents (decodeNetRaw T π) (decodeFreeChoiceRaw T π) c).image
        (readPosEquiv (decodeNetRaw T π) (decodeFreeChoiceRaw T π)) =
      if c = T.bottomCol then {T.bottom, T.middle T.bottomCol} else {T.middle c} := by
  let N₀ := decodeNetRaw T π; let ch₀ := decodeFreeChoiceRaw T π
  let M₀ := subdivideNetwork N₀.1 ch₀
  have hread_eq : ∀ r : ReadVertex N₀ ch₀, r = decodeReadVertex T π (readPosEquiv N₀ ch₀ r) :=
    fun r ↦ (readPosEquiv N₀ ch₀).injective (readPosEquiv_decodeReadVertex T π _).symm
  ext p; simp only [mem_image, mem_readParents]
  have hiff : (∃ r : ReadVertex N₀ ch₀,
      M₀.digraph.Adj r.1 (compIndexEquiv N₀ ch₀ c.succ).1 ∧ readPosEquiv N₀ ch₀ r = p) ↔
      M₀.digraph.Adj (decodeReadVertex T π p).1 (decodeCompStartEquivRaw T π c.succ).1 := by
    rw [compIndexEquiv_decodeNetRaw T π]
    exact ⟨fun ⟨r, hr, hpr⟩ ↦ hpr ▸ (hread_eq r) ▸ hr,
      fun hp ↦ ⟨decodeReadVertex T π p, hp, readPosEquiv_decodeReadVertex T π p⟩⟩
  rw [hiff, decodeCompStartEquivRaw_succ]; split_ifs with hc
  · refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · rcases hsym : T.cellEquiv.symm p with c' | (c' | ⟨⟩)
      · have hp_m : p = T.middle c' := (T.cellEquiv_symm_eq_inl_iff p c').mp hsym
        rw [hp_m, decodeReadVertex_of_ne_top T π (by simp), subdivideNetwork_digraph,
          subdivideDigraph_adj_inl_inl, decodeNetRaw_digraph, decodeDigraph_adj_tree] at hp
        rcases hp.1 with h | h
        · exact (nextInComp_ne_ret T π _ h.symm).elim
        · rw [← eq_comm, otherTreeTarget_eq_ret_iff] at h
          rcases h with hb | hm
          exacts [(T.bottom_ne_middle c' hb.symm).elim, by simp [hp_m.trans hm]]
      · rw [(T.cellEquiv_symm_eq_inr_inl_iff p c').mp hsym, decodeReadVertex_top,
          decodeCompStartEquivRaw_succ] at hp
        split_ifs at hp with hc'
        · exact absurd hp (M₀.acyclic.isLoopless (.inl .ret))
        · rw [subdivideNetwork_digraph, subdivideDigraph_adj_inr_true_inl] at hp
          let u' : {u : DecodeVertex T // IsFreeTreeNode N₀.1 u} :=
            ⟨.tree ⟨T.middle c', by simp⟩, decodeNetRaw_middle_isFreeTreeNode T π hc'⟩
          exact (u'.2.not_isRetNode_of_adj (hp ▸ (otherFreeChild N₀.1 u' (ch₀ u')).2)
            ((decodeNetRaw_isRetNode_iff T π .ret).mpr rfl)).elim
      · simp [(T.cellEquiv_symm_eq_inr_inr_iff p).mp hsym]
    · simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;> rw [decodeReadVertex_of_ne_top T π (by simp),
        subdivideNetwork_digraph, subdivideDigraph_adj_inl_inl]
      · exact ⟨by rw [decodeNetRaw_digraph, decodeDigraph_adj_tree]; right; simp, fun hf ↦ by
          obtain ⟨c', _, heq⟩ := (decodeNetRaw_isFreeTreeNode_iff T π _).mp hf
          exact T.bottom_ne_middle c' (congrArg Subtype.val (DecodeVertex.tree.inj heq))⟩
      · exact ⟨by rw [decodeNetRaw_digraph, decodeDigraph_adj_tree]; right; simp, fun hf ↦ by
          obtain ⟨c', hc', heq⟩ := (decodeNetRaw_isFreeTreeNode_iff T π _).mp hf
          exact hc' (T.middle_strictMono.injective
            (congrArg Subtype.val (DecodeVertex.tree.inj heq)).symm)⟩
  · simp only [mem_singleton]; refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · rcases hsym : T.cellEquiv.symm p with c' | (c' | ⟨⟩)
      · have hp_m : p = T.middle c' := (T.cellEquiv_symm_eq_inl_iff p c').mp hsym
        rw [hp_m, decodeReadVertex_of_ne_top T π (by simp), subdivideNetwork_digraph,
          subdivideDigraph_adj_inl_inr] at hp
        exact hp_m.trans (congrArg T.middle (T.middle_strictMono.injective
          (congrArg Subtype.val (DecodeVertex.tree.inj hp))))
      · rw [(T.cellEquiv_symm_eq_inr_inl_iff p c').mp hsym, decodeReadVertex_top,
          decodeCompStartEquivRaw_succ] at hp
        split_ifs at hp with hc'
        · rw [subdivideNetwork_digraph, subdivideDigraph_adj_inl_inr] at hp
          exact absurd hp (by simp)
        · rw [subdivideNetwork_digraph] at hp
          exact (subdivideDigraph_adj_inr_true_inr _ _ _ _ _ hp).elim
      · rw [(T.cellEquiv_symm_eq_inr_inr_iff p).mp hsym, decodeReadVertex_of_ne_top T π (by simp),
          subdivideNetwork_digraph, subdivideDigraph_adj_inl_inr] at hp
        exact (T.bottom_ne_middle c (congrArg Subtype.val (DecodeVertex.tree.inj hp))).elim
    · rw [hp, decodeReadVertex_of_ne_top T π (by simp), subdivideNetwork_digraph,
        subdivideDigraph_adj_inl_inr]

/-- Right-inverse recovery of the trident-shape tableau on `decodeNetRaw T π`. -/
theorem encodeTableau_decodeNetRaw {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) :
    encodeTableau (decodeNetRaw T π) (decodeFreeChoiceRaw T π) = T := by
  let N₀ := decodeNetRaw T π; let ch₀ := decodeFreeChoiceRaw T π
  have hbcol : encodeBottomCol N₀ ch₀ = T.bottomCol := by
    obtain ⟨hρ, hc⟩ := compIndexEquiv_encodeBottomCol N₀ ch₀
    have hρ_eq : Classical.choose (existsUnique_isRetNode N₀.1 N₀.2.2).exists = .ret :=
      (decodeNetRaw_isRetNode_iff T π _).mp hρ
    rw [hρ_eq, compIndexEquiv_decodeNetRaw T π] at hc
    exact Fin.succ_inj.mp ((decodeCompStartEquivRaw T π).injective
      (Subtype.ext (hc.trans
        (by simp : (decodeCompStartEquivRaw T π T.bottomCol.succ).1 = _).symm)))
  have hmax_eq : ∀ {S₁ S₂ : Finset (Fin (2 * n + 1))} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty),
      S₁ = S₂ → S₁.max' h₁ = S₂.max' h₂ := by rintro _ _ _ _ rfl; rfl
  have hmin_eq : ∀ {S₁ S₂ : Finset (Fin (2 * n + 1))} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty),
      S₁ = S₂ → S₁.min' h₁ = S₂.min' h₂ := by rintro _ _ _ _ rfl; rfl
  refine TridentShapeTableau.ext (funext fun c ↦ ?_) (funext fun c ↦ ?_)
    ((encodeTableau_bottomCol N₀ ch₀).trans hbcol) ?_
  · rw [encodeTableau_top]
    have hsub : (⟨(compIndexEquiv N₀ ch₀ c.succ).1, isReadVertex_of_isRetNode
        (isRetNode_compIndexEquiv_succ N₀ ch₀ c)⟩ : ReadVertex N₀ ch₀) =
        decodeReadVertex T π (T.top c) :=
      Subtype.ext (by dsimp only; rw [compIndexEquiv_decodeNetRaw T π, decodeReadVertex_top])
    rw [hsub, readPosEquiv_decodeReadVertex]
  · rw [encodeTableau_middle]; by_cases hc : c = T.bottomCol
    · have hS : (readParents N₀ ch₀ c).image (readPosEquiv N₀ ch₀) =
          {T.bottom, T.middle T.bottomCol} := by
        rw [readParents_image_decodeNetRaw T π c]; simp [hc]
      exact ((hmax_eq _ (Finset.insert_nonempty _ _) hS).trans
        (Finset.max'_pair T.bottom (T.middle T.bottomCol))).trans
        ((max_eq_right T.bottom_lt_middle.le).trans (congrArg T.middle hc.symm))
    · have hS : (readParents N₀ ch₀ c).image (readPosEquiv N₀ ch₀) = {T.middle c} := by
        rw [readParents_image_decodeNetRaw T π c]; simp [hc]
      exact (hmax_eq _ (Finset.singleton_nonempty _) hS).trans (Finset.max'_singleton _)
  · rw [encodeTableau_bottom]
    have hS : (readParents N₀ ch₀ (encodeBottomCol N₀ ch₀)).image (readPosEquiv N₀ ch₀) =
        {T.bottom, T.middle T.bottomCol} := by
      rw [hbcol, readParents_image_decodeNetRaw T π T.bottomCol]; simp
    exact ((hmin_eq _ (Finset.insert_nonempty _ _) hS).trans
      (Finset.min'_pair T.bottom (T.middle T.bottomCol))).trans (min_eq_left T.bottom_lt_middle.le)

/-- Right-inverse recovery of the leaf permutation on `decodeNet T π`. -/
theorem encodeLeafPerm_decodeNet {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) :
    encodeLeafPerm (decodeNet T π) (decodeFreeChoice T π) = π := by
  rw [decodeFreeChoice_def]
  exact (encodeLeafPerm_freeEdgeChoiceEquiv (decodeNetIso T π)
    (decodeFreeChoiceRaw T π)).trans (encodeLeafPerm_decodeNetRaw T π)

/-- Right-inverse recovery of the trident-shape tableau on `decodeNet T π`. -/
theorem encodeTableau_decodeNet {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) :
    encodeTableau (decodeNet T π) (decodeFreeChoice T π) = T := by
  rw [decodeFreeChoice_def]
  exact (encodeTableau_freeEdgeChoiceEquiv (decodeNetIso T π)
    (decodeFreeChoiceRaw T π)).trans (encodeTableau_decodeNetRaw T π)

/-- Decoding map from `(T, π)` into `(N, ch)` isomorphism classes `OneRetTreeChildChoiceClass`. -/
noncomputable def decodeChoiceClass (n : ℕ)
    (p : TridentShapeTableau n × Equiv.Perm (Fin (n + 1))) :
    OneRetTreeChildChoiceClass (n + 1) :=
  OneRetTreeChildChoiceClass.mk ⟨decodeNet p.1 p.2, decodeFreeChoice p.1 p.2⟩

lemma decodeChoiceClass_def (n : ℕ)
    (p : TridentShapeTableau n × Equiv.Perm (Fin (n + 1))) :
    decodeChoiceClass n p =
      OneRetTreeChildChoiceClass.mk ⟨decodeNet p.1 p.2, decodeFreeChoice p.1 p.2⟩ := by rfl

/-- `encodeChoiceClass ∘ decodeChoiceClass = id`. -/
@[simp] theorem encodeChoiceClass_decodeChoiceClass (n : ℕ)
    (p : TridentShapeTableau n × Equiv.Perm (Fin (n + 1))) :
    encodeChoiceClass (decodeChoiceClass n p) = p := by
  rw [decodeChoiceClass_def, encodeChoiceClass_mk, encodeTableau_decodeNet,
    encodeLeafPerm_decodeNet]

end Papers.arxiv_2609_28892
