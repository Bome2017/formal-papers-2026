module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, Detlef Plump,
   "Implementing Binary Search Trees in GP 2 (Extended Abstract)", arXiv:2601.03897v1,
   https://arxiv.org/abs/2601.03897v1, DOI: https://doi.org/10.4204/EPTCS.440.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03897.SearchSteps
public import Papers.arxiv_2601_03897.SwapApplicable
import Mathlib.Tactic.Linarith

/-!
# Loop Invariants and `Insert` / `Search` Procedure Correctness

This module proves termination, correctness, and telescoping height-linear step/work bounds for
the two core loops (`{go_right1, go_left1}!` and `go_right2!`) and the `Insert` and `Search`
procedures (`repairedInsertProg`, `repairedSearchProg`).

## Main definitions

- `SearchStop`: predicate characterizing the terminal vertex of `{go_right1, go_left1}!`.

## Main results

- `execOps_append`, `execOps_snd_length`, `execOps_take_succ`, `eraseLeftMax_eq_self_of_notMem`:
  reference semantics helpers.
- `eval_searchLoop`: existence and universal soundness of `{go_right1, go_left1}!` (identical to
  the literal Figure 2 search loop) with telescoping bound
  `steps + NodeTree.subHeight v nt ≤ NodeTree.subHeight u nt + 1` and
  `work ≤ steps * (2 * ruleWorkConst)`.
- `eval_goRight2Loop`: existence and universal soundness of `go_right2!` stopping at the unique
  rightmost node `NodeTree.rightmost pl lr`.
- `repairedInsert_correct`, `repairedSearch_correct`: full correctness, dashed-edge update, and
  `steps ≤ nt.height + 3`, `work ≤ steps * (2 * ruleWorkConst)`.
-/

public section

namespace Papers.arxiv_2601_03897

open Cslib.DataStructure

/-! ### Prefix Helpers for `execOps`, `eraseLeftMax`, and Subtree Heights -/

/-- `execOps` distributes over list concatenation. -/
public theorem execOps_append (t : BinaryTree ℤ) (xs ys : List Op) :
    execOps t (xs ++ ys) =
      ((execOps (execOps t xs).1 ys).1, (execOps t xs).2 ++ (execOps (execOps t xs).1 ys).2) := by
  induction xs generalizing t with
  | nil => simp
  | cons op xs ih =>
    simp only [List.cons_append, execOps_cons, ih]

/-- The search-result list produced by `execOps` has length equal to `ops.length`. -/
public theorem execOps_snd_length (t : BinaryTree ℤ) (ops : List Op) :
    (execOps t ops).2.length = ops.length := by
  induction ops generalizing t with
  | nil => rfl
  | cons op ops ih => simp [ih]

/-- One-step prefix recursion for `execOps` and its `idx`-th search outcome. -/
public theorem execOps_take_succ {ops : List Op} {idx : ℕ} (h : idx < ops.length) :
    (execOps .nil (ops.take (idx + 1))).1 =
      (execOp (execOps .nil (ops.take idx)).1 (ops[idx]'h)).1 ∧
    (execOps .nil ops).2[idx]? =
      some (execOp (execOps .nil (ops.take idx)).1 (ops[idx]'h)).2 := by
  have htake : ops.take (idx + 1) = ops.take idx ++ [ops[idx]'h] :=
    List.take_succ_eq_append_getElem h
  have h1 : (execOps .nil (ops.take (idx + 1))).1 =
      (execOp (execOps .nil (ops.take idx)).1 (ops[idx]'h)).1 := by
    rw [htake, execOps_append]
    simp
  refine ⟨h1, ?_⟩
  have hsplit : ops = ops.take idx ++ (ops[idx]'h :: ops.drop (idx + 1)) := by
    simp
  have hlen : (execOps .nil (ops.take idx)).2.length = idx := by
    rw [execOps_snd_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt h)]
  conv_lhs => rw [hsplit]
  rw [execOps_append]
  rw [execOps_cons]
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

/-- Deleting an absent key from an ordered BST leaves the tree unchanged. -/
public theorem eraseLeftMax_eq_self_of_notMem {t : BinaryTree ℤ} (ht : SearchTree.Ordered t)
    {x : ℤ} (hx : x ∉ SearchTree.elements t) : eraseLeftMax x t = t := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, _, _⟩ := ht
    simp only [SearchTree.elements, Finset.mem_insert, Finset.mem_union, not_or] at hx
    rw [eraseLeftMax_node]
    split_ifs with h1 h2
    · rw [ihl hl hx.2.1]
    · rw [ihr hr hx.2.2]
    · exact absurd (by omega) hx.1

private theorem mem_ids_of_onRightSpine {u : ℕ} {t : NodeTree}
    (h : NodeTree.OnRightSpine u t) : u ∈ NodeTree.ids t := by
  induction t with
  | nil => exact False.elim h
  | node p l r _ ihr =>
    rcases h with rfl | hr
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ihr hr))

private theorem onRightSpine_right {u vr : ℕ} {a kr : ℤ} {lu rl rr t : NodeTree}
    (hnd : NodeTree.IdsDistinct t) (hsp : NodeTree.OnRightSpine u t)
    (hsub : NodeTree.subtreeAt u t = some (.node (u, a) lu (.node (vr, kr) rl rr))) :
    NodeTree.OnRightSpine vr t := by
  induction t with
  | nil => exact False.elim hsp
  | node p l r _ ihr =>
    obtain ⟨_, hr, _, hnr, hdisj⟩ := hnd
    rcases hsp with rfl | hspR
    · simp only [NodeTree.subtreeAt_node, ↓reduceIte, Option.some.injEq,
      BinaryTree.node.injEq] at hsub
      rcases hsub with ⟨_, _, hreq⟩
      subst hreq
      exact Or.inr (Or.inl rfl)
    · have huR : u ∈ NodeTree.ids r := mem_ids_of_onRightSpine hspR
      have hpu : p.1 ≠ u := fun h ↦ hnr (h ▸ huR)
      have huNotL : u ∉ NodeTree.ids l := Finset.disjoint_right.mp hdisj huR
      simp only [NodeTree.subtreeAt_node, hpu, ↓reduceIte,
        NodeTree.subtreeAt_eq_none_of_notMem huNotL, Option.or] at hsub
      exact Or.inr (ihr hr hspR hsub)

/-- Moving from a node to either child strictly decreases `NodeTree.subHeight`. -/
public theorem subHeight_lt_of_child {nt l r c : NodeTree} {u v : ℕ} {a : ℤ}
    (hnd : NodeTree.IdsDistinct nt)
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, a) l r))
    (hc : (c = l ∨ c = r) ∧ NodeTree.topId c = some v) :
    NodeTree.subHeight v nt + 1 ≤ NodeTree.subHeight u nt := by
  have hsu : NodeTree.subHeight u nt = (BinaryTree.node (u, a) l r).height := by
    exact NodeTree.subHeight_of_subtreeAt hsub
  rcases hc with ⟨hcEq, htop⟩
  rcases hcEq with rfl | rfl
  · cases hc' : c with
    | nil => rw [hc'] at htop; simp at htop
    | node pl ll lr =>
      rw [hc'] at htop hsub hsu
      simp only [NodeTree.topId_node, Option.some.injEq] at htop; subst htop
      have hndS := NodeTree.idsDistinct_of_subtreeAt hnd hsub
      have huv : u ≠ pl.1 := fun h ↦ hndS.2.2.1 (h ▸ by simp)
      have hsubV : NodeTree.subtreeAt pl.1 nt = some (.node pl ll lr) :=
        NodeTree.subtreeAt_trans hnd hsub (by simp [NodeTree.subtreeAt_node, huv])
      have hsv : NodeTree.subHeight pl.1 nt = (BinaryTree.node pl ll lr).height := by
        exact NodeTree.subHeight_of_subtreeAt hsubV
      rw [hsu, hsv]; dsimp only [BinaryTree.height]; omega
  · cases hc' : c with
    | nil => rw [hc'] at htop; simp at htop
    | node pr rl rr =>
      rw [hc'] at htop hsub hsu
      simp only [NodeTree.topId_node, Option.some.injEq] at htop; subst htop
      have hndS := NodeTree.idsDistinct_of_subtreeAt hnd hsub
      have huv : u ≠ pr.1 := fun h ↦ hndS.2.2.2.1 (h ▸ by simp)
      have hnotL : pr.1 ∉ NodeTree.ids l :=
        Finset.disjoint_right.mp hndS.2.2.2.2 (by simp)
      have hsubV : NodeTree.subtreeAt pr.1 nt = some (.node pr rl rr) :=
        NodeTree.subtreeAt_trans hnd hsub
          (by simp [NodeTree.subtreeAt_node, huv, NodeTree.subtreeAt_eq_none_of_notMem hnotL])
      have hsv : NodeTree.subHeight pr.1 nt = (BinaryTree.node pr rl rr).height := by
        exact NodeTree.subHeight_of_subtreeAt hsubV
      rw [hsu, hsv]; dsimp only [BinaryTree.height]; omega

private theorem ruleSetCost_search_le {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g : ℕ} {nt : NodeTree} {phase : Phase}
    (hs : GraphState G instIds ops idx g nt phase) :
    ruleSetCost rootedMatchWork G [ruleGoRight1, ruleGoLeft1] ≤ 2 * ruleWorkConst := by
  have h := ruleSetCost_le_of_forall (cost := rootedMatchWork) (G := G)
    (rs := [ruleGoRight1, ruleGoLeft1]) (B := ruleWorkConst) (fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hs.rootedMatchWork_le_const (by simp)
      · exact hs.rootedMatchWork_le_const (by simp))
  simpa using h

/-! ### Search Loop `{go_right1, go_left1}!` and Right-Spine Loop `go_right2!` -/

/-- Terminal condition for `{go_right1, go_left1}!`: `v` lies on the search path for `x` in `nt`,
and either carries key `x` or lacks the child in the direction of `x`. -/
@[expose] public def SearchStop (x : ℤ) (v : ℕ) (nt : NodeTree) : Prop :=
  NodeTree.OnSearchPath x v nt ∧
  ∃ b lb rb, NodeTree.subtreeAt v nt = some (.node (v, b) lb rb) ∧
    (x = b ∨ (x < b ∧ lb = .nil) ∨ (b < x ∧ rb = .nil))

/-- Existence and universal soundness of `{go_right1, go_left1}!` (identical to the literal Figure 2
search loop) with telescoping height bound `steps + subHeight v nt ≤ subHeight u nt + 1`. -/
public theorem eval_searchLoop {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g u : ℕ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.cursor u))
    (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hpath : NodeTree.OnSearchPath (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).key u nt) :
    (∃ H steps work,
      Eval rootedMatchWork (.loop (.ruleSet [ruleGoRight1, ruleGoLeft1])) G (.ok H) steps work) ∧
    (∀ res steps work,
      Eval rootedMatchWork (.loop (.ruleSet [ruleGoRight1, ruleGoLeft1])) G res steps work →
      ∃ H v, res = .ok H ∧
        GraphState H instIds ops idx g nt (.cursor v) ∧
        SearchStop (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).key v nt ∧
        steps + NodeTree.subHeight v nt ≤ NodeTree.subHeight u nt + 1 ∧
        work ≤ steps * (2 * ruleWorkConst) ∧
        (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
          SearchDashedSpec H instIds ops processed hLen)) := by
  set x := (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).key
  suffices aux : ∀ (h : ℕ) {G : HostGraph} {u : ℕ}
      (hs : GraphState G instIds ops idx g nt (.cursor u))
      (_hpath : NodeTree.OnSearchPath x u nt)
      (_hht : NodeTree.subHeight u nt ≤ h),
      (∃ H steps work,
        Eval rootedMatchWork (.loop (.ruleSet [ruleGoRight1, ruleGoLeft1])) G (.ok H) steps work) ∧
      (∀ res steps work,
        Eval rootedMatchWork (.loop (.ruleSet [ruleGoRight1, ruleGoLeft1])) G res steps work →
        ∃ H v, res = .ok H ∧
          GraphState H instIds ops idx g nt (.cursor v) ∧
          SearchStop x v nt ∧
          steps + NodeTree.subHeight v nt ≤ NodeTree.subHeight u nt + 1 ∧
          work ≤ steps * (2 * ruleWorkConst) ∧
          (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
            SearchDashedSpec H instIds ops processed hLen)) from
    aux (NodeTree.subHeight u nt) hs hpath le_rfl
  intro h
  induction h with
  | zero =>
    intro G u hs hpath hht
    have hpos := NodeTree.subHeight_pos_of_mem (NodeTree.mem_ids_of_onSearchPath hpath)
    omega
  | succ h ih =>
    intro G u hs hpath hht
    obtain ⟨a, l, r, hsub⟩ := NodeTree.exists_subtreeAt_of_mem hs.phase_spec.1
    have hR := ruleGoRight1_spec hs ho hsub
    have hL := ruleGoLeft1_spec hs ho hsub
    have hCost := ruleSetCost_search_le hs
    constructor
    · by_cases hax : a < x ∧ r ≠ .nil
      · obtain ⟨G₁, hstep⟩ := hR.1.mpr hax
        obtain ⟨_, vr, htopR, hs₁, _⟩ := hR.2 G₁ hstep
        have hlt : NodeTree.subHeight vr nt + 1 ≤ NodeTree.subHeight u nt :=
          subHeight_lt_of_child hs.nt_distinct hsub ⟨Or.inr rfl, htopR⟩
        have hpath₁ : NodeTree.OnSearchPath x vr nt := by
          cases r with
          | nil => simp at htopR
          | node pr rl rr =>
            simp only [NodeTree.topId_node, Option.some.injEq] at htopR; subst htopR
            exact NodeTree.onSearchPath_right hs.nt_distinct hpath hsub hax.1
        obtain ⟨⟨H, s₂, w₂, hev₂⟩, _⟩ := ih hs₁ hpath₁ (by omega)
        exact ⟨H, 1 + s₂, _, .loopStep (.ruleSetOk (by simp) hstep) hev₂⟩
      · by_cases hxa : x < a ∧ l ≠ .nil
        · obtain ⟨G₁, hstep⟩ := hL.1.mpr hxa
          obtain ⟨_, vl, htopL, hs₁, _⟩ := hL.2 G₁ hstep
          have hlt : NodeTree.subHeight vl nt + 1 ≤ NodeTree.subHeight u nt :=
            subHeight_lt_of_child hs.nt_distinct hsub ⟨Or.inl rfl, htopL⟩
          have hpath₁ : NodeTree.OnSearchPath x vl nt := by
            cases l with
            | nil => simp at htopL
            | node pl ll lr =>
              simp only [NodeTree.topId_node, Option.some.injEq] at htopL; subst htopL
              exact NodeTree.onSearchPath_left hs.nt_distinct hpath hsub hxa.1
          obtain ⟨⟨H, s₂, w₂, hev₂⟩, _⟩ := ih hs₁ hpath₁ (by omega)
          exact ⟨H, 1 + s₂, _, .loopStep (.ruleSetOk (by simp) hstep) hev₂⟩
        · refine ⟨G, 1, _, .loopFail (.ruleSetFail (fun rule hr ↦ ?_))⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact mt hR.1.mp hax
          · exact mt hL.1.mp hxa
    · intro res steps work hev
      cases hev with
      | loopStep hbody hrec =>
        cases hbody with
        | ruleSetOk hmem hstep =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · obtain ⟨hax, vr, htopR, hs₁, hsd₁⟩ := hR.2 _ hstep
            have hlt : NodeTree.subHeight vr nt + 1 ≤ NodeTree.subHeight u nt :=
              subHeight_lt_of_child hs.nt_distinct hsub ⟨Or.inr rfl, htopR⟩
            have hpath₁ : NodeTree.OnSearchPath x vr nt := by
              cases r with
              | nil => simp at htopR
              | node pr rl rr =>
                simp only [NodeTree.topId_node, Option.some.injEq] at htopR; subst htopR
                exact NodeTree.onSearchPath_right hs.nt_distinct hpath hsub hax
            obtain ⟨H, v, rfl, hs₂, hstop, hsteps, hwork, hsd₂⟩ :=
              (ih hs₁ hpath₁ (by omega)).2 _ _ _ hrec
            refine ⟨H, v, rfl, hs₂, hstop, by omega, ?_,
              fun p hl hsd ↦ hsd₂ p hl (hsd₁ p hl hsd)⟩
            nlinarith
          · obtain ⟨hxa, vl, htopL, hs₁, hsd₁⟩ := hL.2 _ hstep
            have hlt : NodeTree.subHeight vl nt + 1 ≤ NodeTree.subHeight u nt :=
              subHeight_lt_of_child hs.nt_distinct hsub ⟨Or.inl rfl, htopL⟩
            have hpath₁ : NodeTree.OnSearchPath x vl nt := by
              cases l with
              | nil => simp at htopL
              | node pl ll lr =>
                simp only [NodeTree.topId_node, Option.some.injEq] at htopL; subst htopL
                exact NodeTree.onSearchPath_left hs.nt_distinct hpath hsub hxa
            obtain ⟨H, v, rfl, hs₂, hstop, hsteps, hwork, hsd₂⟩ :=
              (ih hs₁ hpath₁ (by omega)).2 _ _ _ hrec
            refine ⟨H, v, rfl, hs₂, hstop, by omega, ?_,
              fun p hl hsd ↦ hsd₂ p hl (hsd₁ p hl hsd)⟩
            nlinarith
      | loopFail hbody =>
        cases hbody with
        | ruleSetFail hfail =>
          have hnoR : ¬ (a < x ∧ r ≠ .nil) := fun h' ↦ hfail ruleGoRight1 (by simp) (hR.1.mpr h')
          have hnoL : ¬ (x < a ∧ l ≠ .nil) := fun h' ↦ hfail ruleGoLeft1 (by simp) (hL.1.mpr h')
          have hstop : x = a ∨ (x < a ∧ l = .nil) ∨ (a < x ∧ r = .nil) := by
            rcases lt_trichotomy x a with hlt | heq | hgt
            · right; left; exact ⟨hlt, by by_contra hne; exact hnoL ⟨hlt, hne⟩⟩
            · left; exact heq
            · right; right; exact ⟨hgt, by by_contra hne; exact hnoR ⟨hgt, hne⟩⟩
          exact ⟨G, u, rfl, hs, ⟨hpath, a, l, r, hsub, hstop⟩, by omega, by omega,
            fun _ _ hsd ↦ hsd⟩
      | loopBrk hbody => cases hbody

/-- Existence and universal soundness of `go_right2!` inside `Case3`, stopping at the unique
rightmost node `NodeTree.rightmost pl lr` with telescoping height bound. -/
public theorem eval_goRight2Loop {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g s u r : ℕ} {ks : ℤ} {pl pr : ℕ × ℤ} {ll lr rl rr nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.saved s u r))
    (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hsubS : NodeTree.subtreeAt s nt = some (.node (s, ks) (.node pl ll lr) (.node pr rl rr)))
    (hsp : NodeTree.OnRightSpine u (.node pl ll lr)) :
    (∃ H steps work,
      Eval rootedMatchWork (.loop (.rule ruleGoRight2)) G (.ok H) steps work) ∧
    (∀ res steps work,
      Eval rootedMatchWork (.loop (.rule ruleGoRight2)) G res steps work →
      let m := NodeTree.rightmost pl lr
      ∃ H lm, res = .ok H ∧
        GraphState H instIds ops idx g nt (.saved s m.1 r) ∧
        NodeTree.subtreeAt m.1 nt = some (.node m lm .nil) ∧
        steps + NodeTree.subHeight m.1 nt ≤ NodeTree.subHeight u nt + 1 ∧
        work ≤ steps * ruleWorkConst ∧
        (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
          SearchDashedSpec H instIds ops processed hLen)) := by
  have hndS := NodeTree.idsDistinct_of_subtreeAt hs.nt_distinct hsubS
  have hs_ne_pl : s ≠ pl.1 := fun h ↦ hndS.2.2.1 (h ▸ by simp)
  have hsubL : NodeTree.subtreeAt pl.1 nt = some (.node pl ll lr) :=
    NodeTree.subtreeAt_trans hs.nt_distinct hsubS (by simp [NodeTree.subtreeAt_node, hs_ne_pl])
  suffices aux : ∀ (h : ℕ) {G : HostGraph} {u : ℕ}
      (hs : GraphState G instIds ops idx g nt (.saved s u r))
      (_hsp : NodeTree.OnRightSpine u (.node pl ll lr))
      (_hht : NodeTree.subHeight u nt ≤ h),
      (∃ H steps work,
        Eval rootedMatchWork (.loop (.rule ruleGoRight2)) G (.ok H) steps work) ∧
      (∀ res steps work,
        Eval rootedMatchWork (.loop (.rule ruleGoRight2)) G res steps work →
        let m := NodeTree.rightmost pl lr
        ∃ H lm, res = .ok H ∧
          GraphState H instIds ops idx g nt (.saved s m.1 r) ∧
          NodeTree.subtreeAt m.1 nt = some (.node m lm .nil) ∧
          steps + NodeTree.subHeight m.1 nt ≤ NodeTree.subHeight u nt + 1 ∧
          work ≤ steps * ruleWorkConst ∧
          (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
            SearchDashedSpec H instIds ops processed hLen)) from
    aux (NodeTree.subHeight u nt) hs hsp le_rfl
  intro h
  induction h with
  | zero =>
    intro G u hs _ hht
    have hpos := NodeTree.subHeight_pos_of_mem hs.phase_spec.2.1
    omega
  | succ h ih =>
    intro G u hs hsp hht
    obtain ⟨a, lu, ru, hsubU⟩ := NodeTree.exists_subtreeAt_of_mem hs.phase_spec.2.1
    have hR := ruleGoRight2_spec hs ho hsubU
    have hCost : rootedMatchWork G ruleGoRight2 ≤ ruleWorkConst :=
      hs.rootedMatchWork_le_const (by simp)
    have hsubUInL : NodeTree.subtreeAt u (.node pl ll lr) = some (.node (u, a) lu ru) := by
      obtain ⟨a', l', r', hs'⟩ := NodeTree.exists_subtreeAt_of_mem (mem_ids_of_onRightSpine hsp)
      have htr := NodeTree.subtreeAt_trans hs.nt_distinct hsubL hs'
      rw [hsubU] at htr; simp only [Option.some.injEq] at htr; rw [htr]; exact hs'
    constructor
    · by_cases hru : ru ≠ .nil
      · obtain ⟨G₁, hstep⟩ := hR.1.mpr hru
        obtain ⟨vr, htopR, hs₁, _⟩ := hR.2 G₁ hstep
        have hlt : NodeTree.subHeight vr nt + 1 ≤ NodeTree.subHeight u nt :=
          subHeight_lt_of_child hs.nt_distinct hsubU ⟨Or.inr rfl, htopR⟩
        have hsp₁ : NodeTree.OnRightSpine vr (.node pl ll lr) := by
          cases ru with
          | nil => simp at htopR
          | node pr' rl' rr' =>
            simp only [NodeTree.topId_node, Option.some.injEq] at htopR; subst htopR
            exact onRightSpine_right hndS.1 hsp hsubUInL
        obtain ⟨⟨H, s₂, w₂, hev₂⟩, _⟩ := ih hs₁ hsp₁ (by omega)
        exact ⟨H, 1 + s₂, _, .loopStep (.ruleOk hstep) hev₂⟩
      · exact ⟨G, 1, _, .loopFail (.ruleFail (mt hR.1.mp hru))⟩
    · intro res steps work hev
      cases hev with
      | loopStep hbody hrec =>
        cases hbody with
        | ruleOk hstep =>
          obtain ⟨vr, htopR, hs₁, hsd₁⟩ := hR.2 _ hstep
          have hlt : NodeTree.subHeight vr nt + 1 ≤ NodeTree.subHeight u nt :=
            subHeight_lt_of_child hs.nt_distinct hsubU ⟨Or.inr rfl, htopR⟩
          have hsp₁ : NodeTree.OnRightSpine vr (.node pl ll lr) := by
            cases ru with
            | nil => simp at htopR
            | node pr' rl' rr' =>
              simp only [NodeTree.topId_node, Option.some.injEq] at htopR; subst htopR
              exact onRightSpine_right hndS.1 hsp hsubUInL
          obtain ⟨H, lm, rfl, hs₂, hsubM, hsteps, hwork, hsd₂⟩ :=
            (ih hs₁ hsp₁ (by omega)).2 _ _ _ hrec
          refine ⟨H, lm, rfl, hs₂, hsubM, by omega, ?_,
            fun p hl hsd ↦ hsd₂ p hl (hsd₁ p hl hsd)⟩
          nlinarith
      | loopFail hbody =>
        cases hbody with
        | ruleFail hfail =>
          have hnil : ru = .nil := by by_contra hne; exact hfail (hR.1.mpr hne)
          subst hnil
          have heqM : (u, a) = NodeTree.rightmost pl lr :=
            NodeTree.eq_rightmost_of_onRightSpine hndS.1 hsp hsubUInL
          have huEq : (NodeTree.rightmost pl lr).1 = u := by rw [← heqM]
          refine ⟨G, lu, rfl, huEq.symm ▸ hs, ?_, by rw [huEq]; omega, by omega,
            fun _ _ hsd ↦ hsd⟩
          rw [← heqM]; exact hsubU
      | loopBrk hbody => cases hbody

/-! ### Procedures `repairedInsertProg` and `repairedSearchProg` -/

/-- Full correctness, termination, and height-linear step/work bound of `repairedInsertProg`. -/
public theorem repairedInsert_correct {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g : ℕ} {k : ℤ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt .quiescent)
    (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hop : ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt) = .insert k) :
    (∃ H steps work, Eval rootedMatchWork repairedInsertProg G (.ok H) steps work) ∧
    (∀ res steps work, Eval rootedMatchWork repairedInsertProg G res steps work →
      ∃ H nt', res = .ok H ∧
        GraphState H instIds ops idx g nt' .quiescent ∧
        NodeTree.keys nt' = SearchTree.insert k (NodeTree.keys nt) ∧
        steps ≤ nt.height + 3 ∧
        work ≤ steps * (2 * ruleWorkConst) ∧
        (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
          SearchDashedSpec H instIds ops processed hLen)) := by
  have hRoot := ruleRoot_spec hs
  have hCostRoot : rootedMatchWork G ruleRoot ≤ ruleWorkConst :=
    hs.rootedMatchWork_le_const (by simp)
  have hKeyEq : (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).key = k := by rw [hop]; rfl
  cases nt with
  | nil =>
    have hAddR := ruleAddRoot_spec hs hop
    have hCostAddR : rootedMatchWork G ruleAddRoot ≤ ruleWorkConst :=
      hs.rootedMatchWork_le_const (by simp)
    have hNoRoot : ¬ RuleApplicable ruleRoot G := by rw [hRoot.1]; simp
    constructor
    · obtain ⟨H, hstep⟩ := hAddR.1
      exact ⟨H, 1 + 1, _, .tryFail (.ruleFail hNoRoot) (.ruleOk hstep)⟩
    · intro res steps work hev
      cases hev with
      | tryOk hc _ =>
        cases hc with
        | ruleOk hstep => exact absurd ⟨_, hstep⟩ hNoRoot
      | tryFail hc hq =>
        cases hc with
        | ruleFail _ =>
          cases hq with
          | ruleOk hstep =>
            obtain ⟨w, hs', hsd'⟩ := hAddR.2 _ hstep
            refine ⟨_, .node (w, k) .nil .nil, rfl, hs', rfl, by simp [BinaryTree.height], ?_, hsd'⟩
            nlinarith
          | ruleFail hnf => exact absurd hAddR.1 hnf
      | tryBrk hc => cases hc
  | node p l r =>
    have hne : BinaryTree.node p l r ≠ .nil := by simp
    have hpathTop : NodeTree.OnSearchPath
        (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).key p.1 (.node p l r) := Or.inl rfl
    have hsubTop : NodeTree.subHeight p.1 (.node p l r) = (BinaryTree.node p l r).height :=
      NodeTree.subHeight_top p.1 p.2 l r
    constructor
    · obtain ⟨G₁, hstepR⟩ := hRoot.1.mpr hne
      obtain ⟨top, htop, hs₁, _⟩ := hRoot.2 G₁ hstepR
      simp only [NodeTree.topId_node, Option.some.injEq] at htop; subst htop
      have hLoop := eval_searchLoop hs₁ ho hpathTop
      obtain ⟨G₂, sL, wL, hevL⟩ := hLoop.1
      obtain ⟨_, v, hok, hs₂, hstop, _, _, _⟩ := hLoop.2 _ _ _ hevL
      cases hok
      obtain ⟨hpathV, b, lb, rb, hsubV, hcases⟩ := hstop
      have hkeyV : NodeTree.keyAt v (.node p l r) = some b := NodeTree.keyAt_of_subtreeAt_node hsubV
      have hM := ruleMatch_spec hs₂ hkeyV
      by_cases hkb : b = k
      · obtain ⟨G₃, hstepM⟩ := hM.1.mpr (hkb.trans hKeyEq.symm)
        obtain ⟨H, hstepU⟩ := (ruleUnrootGrey_spec hs₂).1
        exact ⟨H, _, _, .tryOk (.ruleOk hstepR)
          (.seqOk hevL (.ifOk (.ruleOk hstepM) (.ruleOk hstepU)))⟩
      · have hnoM : ¬ RuleApplicable ruleMatch G₂ := fun h' ↦ hkb ((hM.1.mp h').trans hKeyEq)
        have hstop' : (k < b ∧ lb = .nil) ∨ (b < k ∧ rb = .nil) := by
          rw [hKeyEq] at hcases
          exact hcases.resolve_left (Ne.symm hkb)
        have hAdd := ruleAddLeaf_spec hs₂ hop (hKeyEq ▸ hpathV) hsubV hstop'
        obtain ⟨H, hstepA⟩ := hAdd.1
        exact ⟨H, _, _, .tryOk (.ruleOk hstepR)
          (.seqOk hevL (.ifFail (.ruleFail hnoM) (.ruleOk hstepA)))⟩
    · intro res steps work hev
      cases hev with
      | tryFail hc _ =>
        cases hc with
        | ruleFail hnf => exact absurd (hRoot.1.mpr hne) hnf
      | tryBrk hc => cases hc
      | tryOk hc hp =>
        cases hc with
        | ruleOk hstepR =>
          obtain ⟨top, htop, hs₁, hsd₁⟩ := hRoot.2 _ hstepR
          simp only [NodeTree.topId_node, Option.some.injEq] at htop; subst htop
          have hLoop := eval_searchLoop hs₁ ho hpathTop
          cases hp with
          | seqFail hl =>
            obtain ⟨_, _, hcontra, _, _, _, _, _⟩ := hLoop.2 _ _ _ hl
            cases hcontra
          | seqBrk hl =>
            obtain ⟨_, _, hcontra, _, _, _, _, _⟩ := hLoop.2 _ _ _ hl
            cases hcontra
          | seqOk hl htail =>
            rename_i G₂ _ _ _ _
            obtain ⟨_, v, hok, hs₂, hstop, hstepsL, hworkL, hsd₂⟩ := hLoop.2 _ _ _ hl
            cases hok
            obtain ⟨hpathV, b, lb, rb, hsubV, hcases⟩ := hstop
            have hkeyV : NodeTree.keyAt v (.node p l r) = some b :=
              NodeTree.keyAt_of_subtreeAt_node hsubV
            have hM := ruleMatch_spec hs₂ hkeyV
            have hCostM : rootedMatchWork G₂ ruleMatch ≤ ruleWorkConst :=
              hs₂.rootedMatchWork_le_const (by simp)
            have hposV := NodeTree.subHeight_pos_of_mem (NodeTree.mem_ids_of_onSearchPath hpathV)
            cases htail with
            | ifBrk hm => cases hm
            | ifOk hm hthen =>
              cases hm with
              | ruleOk hstepM =>
                have hbk : b = k := (hM.2 _ hstepM).1.trans hKeyEq
                have hU := ruleUnrootGrey_spec hs₂
                have hCostU : rootedMatchWork G₂ ruleUnrootGrey ≤ ruleWorkConst :=
                  hs₂.rootedMatchWork_le_const (by simp)
                cases hthen with
                | ruleFail hnf => exact absurd hU.1 hnf
                | ruleOk hstepU =>
                  obtain ⟨hs₃, hsd₃⟩ := hU.2 _ hstepU
                  have hkMem : k ∈ SearchTree.elements (NodeTree.keys (.node p l r)) :=
                    hbk ▸ NodeTree.key_mem_elements_of_subtreeAt hsubV
                  refine ⟨_, .node p l r, rfl, hs₃, (SearchTree.insert_eq_self ho hkMem).symm,
                    by omega, ?_, fun q hl' hsd ↦ hsd₃ q hl' (hsd₂ q hl' (hsd₁ q hl' hsd))⟩
                  nlinarith
            | ifFail hm helse =>
              cases hm with
              | ruleFail hnoM =>
                have hbk : b ≠ k := fun h ↦ hnoM (hM.1.mpr (h.trans hKeyEq.symm))
                have hstop' : (k < b ∧ lb = .nil) ∨ (b < k ∧ rb = .nil) := by
                  rw [hKeyEq] at hcases
                  exact hcases.resolve_left (Ne.symm hbk)
                have hAdd := ruleAddLeaf_spec hs₂ hop (hKeyEq ▸ hpathV) hsubV hstop'
                have hCostA : rootedMatchWork G₂ ruleAddLeaf ≤ ruleWorkConst :=
                  hs₂.rootedMatchWork_le_const (by simp)
                cases helse with
                | ruleFail hnf => exact absurd hAdd.1 hnf
                | ruleOk hstepA =>
                  obtain ⟨w, _, hs₃, hsd₃⟩ := hAdd.2 _ hstepA
                  refine ⟨_, NodeTree.insertWithId w k (.node p l r), rfl, hs₃,
                    NodeTree.keys_insertWithId w k (.node p l r), by omega, ?_,
                    fun q hl' hsd ↦ hsd₃ q hl' (hsd₂ q hl' (hsd₁ q hl' hsd))⟩
                  nlinarith

/-- Full correctness, termination, dashed-edge update, and height-linear step/work bound of
`repairedSearchProg`. -/
public theorem repairedSearch_correct {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g : ℕ} {k : ℤ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt .quiescent)
    (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hop : ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt) = .search k)
    (hkeys : NodeTree.keys nt = (execOps .nil (ops.take idx)).1)
    (hsd : SearchDashedSpec G instIds ops idx hs.inst.len_eq) :
    (∃ H steps work, Eval rootedMatchWork repairedSearchProg G (.ok H) steps work) ∧
    (∀ res steps work, Eval rootedMatchWork repairedSearchProg G res steps work →
      ∃ H, res = .ok H ∧
        GraphState H instIds ops idx g nt .quiescent ∧
        SearchDashedSpec H instIds ops (idx + 1) hs.inst.len_eq ∧
        steps ≤ nt.height + 3 ∧
        work ≤ steps * (2 * ruleWorkConst)) := by
  have hRoot := ruleRoot_spec hs
  have hCostRoot : rootedMatchWork G ruleRoot ≤ ruleWorkConst :=
    hs.rootedMatchWork_le_const (by simp)
  have hKeyEq : (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).key = k := by rw [hop]; rfl
  have hExecIdx := (execOps_take_succ (hs.inst.len_eq ▸ hs.idx_lt)).2
  rw [← hkeys, hop] at hExecIdx
  rw [execOp_search] at hExecIdx
  cases nt with
  | nil =>
    have hNoRoot : ¬ RuleApplicable ruleRoot G := by rw [hRoot.1]; simp
    have hResNone : (execOps .nil ops).2[idx]? = some none := by
      simpa [SearchTree.contains] using hExecIdx
    constructor
    · exact ⟨G, 1 + 0, _, .tryFail (.ruleFail hNoRoot) (.skip G)⟩
    · intro res steps work hev
      cases hev with
      | tryOk hc _ =>
        cases hc with
        | ruleOk hstep => exact absurd ⟨_, hstep⟩ hNoRoot
      | tryFail hc hq =>
        cases hc with
        | ruleFail _ =>
          cases hq with
          | skip _ =>
            refine ⟨G, rfl, hs, hsd.advance_none hResNone, by simp [BinaryTree.height], ?_⟩
            nlinarith
      | tryBrk hc => cases hc
  | node p l r =>
    have hne : BinaryTree.node p l r ≠ .nil := by simp
    have hpathTop : NodeTree.OnSearchPath
        (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).key p.1 (.node p l r) := Or.inl rfl
    have hsubTop : NodeTree.subHeight p.1 (.node p l r) = (BinaryTree.node p l r).height :=
      NodeTree.subHeight_top p.1 p.2 l r
    constructor
    · obtain ⟨G₁, hstepR⟩ := hRoot.1.mpr hne
      obtain ⟨top, htop, hs₁, _⟩ := hRoot.2 G₁ hstepR
      simp only [NodeTree.topId_node, Option.some.injEq] at htop; subst htop
      have hLoop := eval_searchLoop hs₁ ho hpathTop
      obtain ⟨G₂, sL, wL, hevL⟩ := hLoop.1
      obtain ⟨_, v, hok, hs₂, hstop, _, _, _⟩ := hLoop.2 _ _ _ hevL
      cases hok
      obtain ⟨_, b, lb, rb, hsubV, _⟩ := hstop
      have hkeyV : NodeTree.keyAt v (.node p l r) = some b := NodeTree.keyAt_of_subtreeAt_node hsubV
      have hM := ruleMatch_spec hs₂ hkeyV
      by_cases hkb : b = k
      · obtain ⟨G₃, hstepM⟩ := hM.1.mpr (hkb.trans hKeyEq.symm)
        have hs₃ := (hM.2 G₃ hstepM).2.1
        obtain ⟨H, hstepU⟩ := (ruleUnrootGrey_spec hs₃).1
        exact ⟨H, _, _, .tryOk (.ruleOk hstepR)
          (.seqOk hevL (.seqOk (.tryOk (.ruleOk hstepM) (.skip G₃)) (.ruleOk hstepU)))⟩
      · have hnoM : ¬ RuleApplicable ruleMatch G₂ := fun h' ↦ hkb ((hM.1.mp h').trans hKeyEq)
        obtain ⟨H, hstepU⟩ := (ruleUnrootGrey_spec hs₂).1
        exact ⟨H, _, _, .tryOk (.ruleOk hstepR)
          (.seqOk hevL (.seqOk (.tryFail (.ruleFail hnoM) (.skip G₂)) (.ruleOk hstepU)))⟩
    · intro res steps work hev
      cases hev with
      | tryFail hc _ =>
        cases hc with
        | ruleFail hnf => exact absurd (hRoot.1.mpr hne) hnf
      | tryBrk hc => cases hc
      | tryOk hc hp =>
        cases hc with
        | ruleOk hstepR =>
          obtain ⟨top, htop, hs₁, hsd₁⟩ := hRoot.2 _ hstepR
          simp only [NodeTree.topId_node, Option.some.injEq] at htop; subst htop
          have hLoop := eval_searchLoop hs₁ ho hpathTop
          cases hp with
          | seqFail hl =>
            obtain ⟨_, _, hcontra, _, _, _, _, _⟩ := hLoop.2 _ _ _ hl
            cases hcontra
          | seqBrk hl =>
            obtain ⟨_, _, hcontra, _, _, _, _, _⟩ := hLoop.2 _ _ _ hl
            cases hcontra
          | seqOk hl htail =>
            rename_i G₂ _ _ _ _
            obtain ⟨_, v, hok, hs₂, hstop, hstepsL, hworkL, hsd₂⟩ := hLoop.2 _ _ _ hl
            cases hok
            obtain ⟨hpathV, b, lb, rb, hsubV, hcases⟩ := hstop
            have hkeyV : NodeTree.keyAt v (.node p l r) = some b :=
              NodeTree.keyAt_of_subtreeAt_node hsubV
            have hM := ruleMatch_spec hs₂ hkeyV
            have hCostM : rootedMatchWork G₂ ruleMatch ≤ ruleWorkConst :=
              hs₂.rootedMatchWork_le_const (by simp)
            have hposV := NodeTree.subHeight_pos_of_mem (NodeTree.mem_ids_of_onSearchPath hpathV)
            have hsdG₂ : SearchDashedSpec G₂ instIds ops idx hs.inst.len_eq :=
              hsd₂ idx hs.inst.len_eq (hsd₁ idx hs.inst.len_eq hsd)
            cases htail with
            | seqFail htm =>
              cases htm with
              | tryOk _ hs' => cases hs'
              | tryFail _ hs' => cases hs'
            | seqBrk htm =>
              cases htm with
              | tryOk _ hs' => cases hs'
              | tryFail _ hs' => cases hs'
              | tryBrk hm => cases hm
            | seqOk htm hu =>
              cases htm with
              | tryOk hm hsk =>
                cases hm with
                | ruleOk hstepM =>
                  cases hsk with
                  | skip _ =>
                    have hbk : b = k := (hM.2 _ hstepM).1.trans hKeyEq
                    have hkMem : k ∈ SearchTree.elements (NodeTree.keys (.node p l r)) :=
                      hbk ▸ NodeTree.key_mem_elements_of_subtreeAt hsubV
                    have hCont : SearchTree.contains k (NodeTree.keys (.node p l r)) = true :=
                      (SearchTree.contains_eq_true ho k).mpr hkMem
                    have hResSome : (execOps .nil ops).2[idx]? = some (some b) := by
                      rw [hCont] at hExecIdx; simpa [hbk] using hExecIdx
                    obtain ⟨hs₃, hsd₃⟩ :=
                      SearchDashedSpec.advance_found hs₂ hsdG₂ hkeyV hResSome hstepM
                    have hU := ruleUnrootGrey_spec hs₃
                    have hCostU : rootedMatchWork _ ruleUnrootGrey ≤ ruleWorkConst :=
                      hs₃.rootedMatchWork_le_const (by simp)
                    cases hu with
                    | ruleFail hnf => exact absurd hU.1 hnf
                    | ruleOk hstepU =>
                      obtain ⟨hs₄, hsd₄⟩ := hU.2 _ hstepU
                      refine ⟨_, rfl, hs₄, hsd₄ (idx + 1) hs.inst.len_eq hsd₃, by omega, ?_⟩
                      nlinarith
              | tryFail hm hsk =>
                cases hm with
                | ruleFail hnoM =>
                  cases hsk with
                  | skip _ =>
                    have hbk : b ≠ k := fun h ↦ hnoM (hM.1.mpr (h.trans hKeyEq.symm))
                    have hstop' : (k < b ∧ lb = .nil) ∨ (b < k ∧ rb = .nil) := by
                      rw [hKeyEq] at hcases
                      exact hcases.resolve_left (Ne.symm hbk)
                    have hkNotMem : k ∉ SearchTree.elements (NodeTree.keys (.node p l r)) :=
                      NodeTree.notMem_elements_of_searchStop hs.nt_distinct ho
                        (hKeyEq ▸ hpathV) hsubV hstop'
                    have hCont : SearchTree.contains k (NodeTree.keys (.node p l r)) = false := by
                      cases hc : SearchTree.contains k (NodeTree.keys (.node p l r)) with
                      | false => rfl
                      | true => exact absurd ((SearchTree.contains_eq_true ho k).mp hc) hkNotMem
                    have hResNone : (execOps .nil ops).2[idx]? = some none := by
                      rw [hCont] at hExecIdx; simpa using hExecIdx
                    have hsd₃ := hsdG₂.advance_none hResNone
                    have hU := ruleUnrootGrey_spec hs₂
                    have hCostU : rootedMatchWork G₂ ruleUnrootGrey ≤ ruleWorkConst :=
                      hs₂.rootedMatchWork_le_const (by simp)
                    cases hu with
                    | ruleFail hnf => exact absurd hU.1 hnf
                    | ruleOk hstepU =>
                      obtain ⟨hs₄, hsd₄⟩ := hU.2 _ hstepU
                      refine ⟨_, rfl, hs₄, hsd₄ (idx + 1) hs.inst.len_eq hsd₃, by omega, ?_⟩
                      nlinarith

end Papers.arxiv_2601_03897

end
