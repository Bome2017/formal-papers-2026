module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kellerhals, Mitja Krebs, André
   Nichterlein, Stefan Schmid, "Designing Approximate Binary Trees for Trees", arXiv:2604.20786,
   https://arxiv.org/abs/2604.20786. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2604_20786.BracketBuilder

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Section 5: Running the Tournament (`ssec:tournament`) & Main Theorem (`thm:approximation`)

This module formalizes Section 5 (`ssec:tournament`, `main.tex:771-977`) and Theorem 1
(`thm:approximation`, `main.tex:342-344`) of Kellerhals, Krebs, Nichterlein, and Schmid
(*Designing Approximate Binary Trees for Trees*, `arXiv:2604.20786`).

Starting from the Steiner binary tree produced by Algorithm `Bracket Builder`, Algorithm
`Tournament Runner` eliminates every Steiner node via bottom-up knockout matches between
sibling real nodes (the child with fewer children in `G` wins and replaces the Steiner node,
while the loser inherits the winner's subtree). Using a potential function charging `c_y` to
each eliminated loser `y`, we prove that every invariant of Lemma `lem:invariants` is preserved,
the total cost increase is at most `n - 1` (Lemma `lem:second-phase`), and the two-phase
algorithm achieves a linear-time `4`-approximation for `Tree in Binary Tree` (`TBT`, Theorem
`thm:approximation`).

## Main definitions

* `Papers.arxiv_2604_20786.MatchStepAt`, `Papers.arxiv_2604_20786.MatchStep`: single
  knockout match step with arbitrary tie-breaking (`main.tex:807-809`).
* `Papers.arxiv_2604_20786.TournamentInv`: structural invariants maintained across Phase 1
  and Phase 2 (`lem:invariants`).
* `Papers.arxiv_2604_20786.eliminateSteinerM`: linear-time `TimeM ℕ` implementation of
  Algorithm `Tournament Runner`.
* `Papers.arxiv_2604_20786.tbtApproxM`, `Papers.arxiv_2604_20786.tbtApproxGraph`: full
  two-phase linear-time `4`-approximation algorithm for `TBT`.

## Main results

* `Papers.arxiv_2604_20786.bracketBuilder_tournamentInv`,
  `Papers.arxiv_2604_20786.MatchStep.preserves_tournamentInv`,
  `Papers.arxiv_2604_20786.tournamentInv_graph_invariants`: **Lemma `lem:invariants`**
  (`main.tex:946-956`).
* `Papers.arxiv_2604_20786.second_phase_cost_increase_le`: **Lemma `lem:second-phase`**
  (`main.tex:958-971`).
* `Papers.arxiv_2604_20786.approximation_tbt`,
  `Papers.arxiv_2604_20786.exists_four_approx_binaryTree`: **Theorem `thm:approximation`**
  (`main.tex:342-344, 973-977`).
-/

public section

namespace Papers.arxiv_2604_20786

open SimpleGraph Cslib.Algorithms.Lean

section MatchRelation

variable {V : Type*}

/-- One knockout match step at a Steiner node whose two children are real nodes `x` and `y`
(each having empty right child), naming the winner `win` and loser `lose` (`main.tex:807-809`).
Ties (`c x = c y`) may be broken arbitrarily. -/
inductive MatchStepAt (c : V → ℕ) :
    V → V → BinaryTree (SteinerVertex V) → BinaryTree (SteinerVertex V) → Prop where
  | match_left (u : V) (p : List Bool) (x y : V) (hx hy : BinaryTree (SteinerVertex V))
      (hle : c x ≤ c y) :
      MatchStepAt c x y
        (.node (.steiner u p) (.node (.real x) hx .nil) (.node (.real y) hy .nil))
        (.node (.real x) (.node (.real y) hx hy) .nil)
  | match_right (u : V) (p : List Bool) (x y : V) (hx hy : BinaryTree (SteinerVertex V))
      (hle : c y ≤ c x) :
      MatchStepAt c y x
        (.node (.steiner u p) (.node (.real x) hx .nil) (.node (.real y) hy .nil))
        (.node (.real y) (.node (.real x) hx hy) .nil)
  | congr_left {win lose : V} (a : SteinerVertex V) {l l' : BinaryTree (SteinerVertex V)}
      (r : BinaryTree (SteinerVertex V)) (h : MatchStepAt c win lose l l') :
      MatchStepAt c win lose (.node a l r) (.node a l' r)
  | congr_right {win lose : V} (a : SteinerVertex V) (l : BinaryTree (SteinerVertex V))
      {r r' : BinaryTree (SteinerVertex V)} (h : MatchStepAt c win lose r r') :
      MatchStepAt c win lose (.node a l r) (.node a l r')

/-- One knockout match step of Algorithm `Tournament Runner` with arbitrary tie-breaking. -/
def MatchStep (c : V → ℕ) (t t' : BinaryTree (SteinerVertex V)) : Prop :=
  ∃ win lose, MatchStepAt c win lose t t'

/-- Predicate indicating that real vertex `v` is currently a child of a Steiner node in `t`. -/
def isSteinerChild (t : BinaryTree (SteinerVertex V)) (v : V) : Prop :=
  ∃ u p, btParentChild t (.steiner u p) (.real v)

lemma MatchStepAt.le_cost {c : V → ℕ} {win lose : V} {t t' : BinaryTree (SteinerVertex V)}
    (h : MatchStepAt c win lose t t') : c win ≤ c lose := by
  induction h with
  | match_left _ _ _ _ _ _ hle => exact hle
  | match_right _ _ _ _ _ _ hle => exact hle
  | congr_left _ _ _ ih => exact ih
  | congr_right _ _ _ ih => exact ih

lemma MatchStepAt.win_mem {c : V → ℕ} {win lose : V} {t t' : BinaryTree (SteinerVertex V)}
    (h : MatchStepAt c win lose t t') : SteinerVertex.real win ∈ btNodes t := by
  induction h with
  | match_left _ _ _ _ _ _ _ => simp [btNodes_node]
  | match_right _ _ _ _ _ _ _ => simp [btNodes_node]
  | congr_left _ _ _ ih => exact mem_btNodes_node.mpr (Or.inr (Or.inl ih))
  | congr_right _ _ _ ih => exact mem_btNodes_node.mpr (Or.inr (Or.inr ih))

lemma MatchStepAt.lose_mem {c : V → ℕ} {win lose : V} {t t' : BinaryTree (SteinerVertex V)}
    (h : MatchStepAt c win lose t t') : SteinerVertex.real lose ∈ btNodes t := by
  induction h with
  | match_left _ _ _ _ _ _ _ => simp [btNodes_node]
  | match_right _ _ _ _ _ _ _ => simp [btNodes_node]
  | congr_left _ _ _ ih => exact mem_btNodes_node.mpr (Or.inr (Or.inl ih))
  | congr_right _ _ _ ih => exact mem_btNodes_node.mpr (Or.inr (Or.inr ih))

lemma MatchStepAt.mem_subset {c : V → ℕ} {win lose : V} {t t' : BinaryTree (SteinerVertex V)}
    (h : MatchStepAt c win lose t t') {z : SteinerVertex V} (hz : z ∈ btNodes t') :
    z ∈ btNodes t := by
  induction h with
  | match_left _ _ _ _ _ _ _ =>
    simp only [btNodes_node, btNodes_nil, List.append_nil, List.mem_cons, List.mem_append] at hz ⊢
    tauto
  | match_right _ _ _ _ _ _ _ =>
    simp only [btNodes_node, btNodes_nil, List.append_nil, List.mem_cons, List.mem_append] at hz ⊢
    tauto
  | congr_left _ _ _ ih =>
    rcases mem_btNodes_node.mp hz with rfl | hl | hr
    · exact mem_btNodes_node.mpr (Or.inl rfl)
    · exact mem_btNodes_node.mpr (Or.inr (Or.inl (ih hl)))
    · exact mem_btNodes_node.mpr (Or.inr (Or.inr hr))
  | congr_right _ _ _ ih =>
    rcases mem_btNodes_node.mp hz with rfl | hl | hr
    · exact mem_btNodes_node.mpr (Or.inl rfl)
    · exact mem_btNodes_node.mpr (Or.inr (Or.inl hl))
    · exact mem_btNodes_node.mpr (Or.inr (Or.inr (ih hr)))

lemma MatchStepAt.mem_real_iff {c : V → ℕ} {win lose : V} {t t' : BinaryTree (SteinerVertex V)}
    (h : MatchStepAt c win lose t t') (v : V) :
    SteinerVertex.real v ∈ btNodes t' ↔ SteinerVertex.real v ∈ btNodes t := by
  induction h with
  | match_left _ _ _ _ _ _ _ =>
    simp only [btNodes_node, btNodes_nil, List.append_nil, List.mem_cons, List.mem_append,
      reduceCtorEq, false_or]
    tauto
  | match_right _ _ _ _ _ _ _ =>
    simp only [btNodes_node, btNodes_nil, List.append_nil, List.mem_cons, List.mem_append,
      reduceCtorEq, false_or]
    tauto
  | congr_left _ _ _ ih =>
    simp only [mem_btNodes_node, ih]
  | congr_right _ _ _ ih =>
    simp only [mem_btNodes_node, ih]

lemma MatchStepAt.nodup {c : V → ℕ} {win lose : V} {t t' : BinaryTree (SteinerVertex V)}
    (h : MatchStepAt c win lose t t') (hnd : btNodup t) : btNodup t' := by
  induction h with
  | match_left _ _ x y hx hy _ =>
    rw [btNodup_node_iff] at hnd
    obtain ⟨_, _, hdisj, hndl, hndr⟩ := hnd
    rw [btNodup_node_iff] at hndl hndr
    obtain ⟨hx_not_hx, _, _, hnd_hx, _⟩ := hndl
    obtain ⟨hy_not_hy, _, _, hnd_hy, _⟩ := hndr
    have hxy : SteinerVertex.real x ≠ SteinerVertex.real y := fun heq ↦
      hdisj (mem_btNodes_node.mpr (Or.inl rfl)) (heq ▸ mem_btNodes_node.mpr (Or.inl rfl))
    have hx_not_hy : SteinerVertex.real x ∉ btNodes hy := fun hm ↦
      hdisj (mem_btNodes_node.mpr (Or.inl rfl)) (mem_btNodes_node.mpr (Or.inr (Or.inl hm)))
    have hy_not_hx : SteinerVertex.real y ∉ btNodes hx := fun hm ↦
      hdisj (mem_btNodes_node.mpr (Or.inr (Or.inl hm))) (mem_btNodes_node.mpr (Or.inl rfl))
    have hdisj_xy : List.Disjoint (btNodes hx) (btNodes hy) := fun z hzx hzy ↦
      hdisj (mem_btNodes_node.mpr (Or.inr (Or.inl hzx)))
        (mem_btNodes_node.mpr (Or.inr (Or.inl hzy)))
    rw [btNodup_node_iff]
    refine ⟨?_, by simp, fun _ _ hm ↦ by simp at hm, ?_, btNodup_nil⟩
    · simp only [mem_btNodes_node, not_or]
      exact ⟨hxy, hx_not_hx, hx_not_hy⟩
    · rw [btNodup_node_iff]
      exact ⟨hy_not_hx, hy_not_hy, hdisj_xy, hnd_hx, hnd_hy⟩
  | match_right _ _ x y hx hy _ =>
    rw [btNodup_node_iff] at hnd
    obtain ⟨_, _, hdisj, hndl, hndr⟩ := hnd
    rw [btNodup_node_iff] at hndl hndr
    obtain ⟨hx_not_hx, _, _, hnd_hx, _⟩ := hndl
    obtain ⟨hy_not_hy, _, _, hnd_hy, _⟩ := hndr
    have hyx : SteinerVertex.real y ≠ SteinerVertex.real x := fun heq ↦
      hdisj (heq ▸ mem_btNodes_node.mpr (Or.inl rfl)) (mem_btNodes_node.mpr (Or.inl rfl))
    have hx_not_hy : SteinerVertex.real x ∉ btNodes hy := fun hm ↦
      hdisj (mem_btNodes_node.mpr (Or.inl rfl)) (mem_btNodes_node.mpr (Or.inr (Or.inl hm)))
    have hy_not_hx : SteinerVertex.real y ∉ btNodes hx := fun hm ↦
      hdisj (mem_btNodes_node.mpr (Or.inr (Or.inl hm))) (mem_btNodes_node.mpr (Or.inl rfl))
    have hdisj_xy : List.Disjoint (btNodes hx) (btNodes hy) := fun z hzx hzy ↦
      hdisj (mem_btNodes_node.mpr (Or.inr (Or.inl hzx)))
        (mem_btNodes_node.mpr (Or.inr (Or.inl hzy)))
    rw [btNodup_node_iff]
    refine ⟨?_, by simp, fun _ _ hm ↦ by simp at hm, ?_, btNodup_nil⟩
    · simp only [mem_btNodes_node, not_or]
      exact ⟨hyx, hy_not_hx, hy_not_hy⟩
    · rw [btNodup_node_iff]
      exact ⟨hx_not_hx, hx_not_hy, hdisj_xy, hnd_hx, hnd_hy⟩
  | congr_left a r hstep ih =>
    rw [btNodup_node_iff] at hnd ⊢
    obtain ⟨hal, har, hdisj, hndl, hndr⟩ := hnd
    refine ⟨fun hm ↦ hal (hstep.mem_subset hm), har, fun z hzl hzr ↦
      hdisj (hstep.mem_subset hzl) hzr, ih hndl, hndr⟩
  | congr_right a l hstep ih =>
    rw [btNodup_node_iff] at hnd ⊢
    obtain ⟨hal, har, hdisj, hndl, hndr⟩ := hnd
    refine ⟨hal, fun hm ↦ har (hstep.mem_subset hm), fun z hzl hzr ↦
      hdisj hzl (hstep.mem_subset hzr), hndl, ih hndr⟩

lemma MatchStepAt.root_real_nil {c : V → ℕ} {win lose r : V}
    {leftR t' : BinaryTree (SteinerVertex V)}
    (h : MatchStepAt c win lose (.node (.real r) leftR .nil) t') :
    ∃ leftR', t' = .node (.real r) leftR' .nil := by
  cases h with
  | congr_left _ _ hstep => exact ⟨_, rfl⟩
  | congr_right _ _ hstep => cases hstep

lemma MatchStepAt.btIsAnc_real {c : V → ℕ} {win lose : V} {t t' : BinaryTree (SteinerVertex V)}
    (h : MatchStepAt c win lose t t') {a b : V} (hanc : btIsAnc t (.real a) (.real b)) :
    btIsAnc t' (.real a) (.real b) := by
  induction h with
  | match_left _ _ x y hx hy _ =>
    rw [btIsAnc_node_iff] at hanc ⊢
    rcases hanc with ⟨ha, _⟩ | hl | hr
    · cases ha
    · rw [btIsAnc_node_iff] at hl
      rcases hl with ⟨ha, hb⟩ | h1 | h2
      · cases ha
        refine Or.inl ⟨rfl, ?_⟩
        simp only [btNodes_node, btNodes_nil, List.append_nil, List.mem_cons,
          List.mem_append] at hb ⊢
        tauto
      · exact Or.inr (Or.inl (btIsAnc_node_iff.mpr (Or.inr (Or.inl h1))))
      · exact False.elim (btIsAnc_nil h2)
    · rw [btIsAnc_node_iff] at hr
      rcases hr with ⟨ha, hb⟩ | h1 | h2
      · cases ha
        refine Or.inr (Or.inl (btIsAnc_node_iff.mpr (Or.inl ⟨rfl, ?_⟩)))
        simp only [btNodes_node, btNodes_nil, List.append_nil, List.mem_cons,
          List.mem_append] at hb ⊢
        tauto
      · exact Or.inr (Or.inl (btIsAnc_node_iff.mpr (Or.inr (Or.inr h1))))
      · exact False.elim (btIsAnc_nil h2)
  | match_right _ _ x y hx hy _ =>
    rw [btIsAnc_node_iff] at hanc ⊢
    rcases hanc with ⟨ha, _⟩ | hl | hr
    · cases ha
    · rw [btIsAnc_node_iff] at hl
      rcases hl with ⟨ha, hb⟩ | h1 | h2
      · cases ha
        refine Or.inr (Or.inl (btIsAnc_node_iff.mpr (Or.inl ⟨rfl, ?_⟩)))
        simp only [btNodes_node, btNodes_nil, List.append_nil, List.mem_cons,
          List.mem_append] at hb ⊢
        tauto
      · exact Or.inr (Or.inl (btIsAnc_node_iff.mpr (Or.inr (Or.inl h1))))
      · exact False.elim (btIsAnc_nil h2)
    · rw [btIsAnc_node_iff] at hr
      rcases hr with ⟨ha, hb⟩ | h1 | h2
      · cases ha
        refine Or.inl ⟨rfl, ?_⟩
        simp only [btNodes_node, btNodes_nil, List.append_nil, List.mem_cons,
          List.mem_append] at hb ⊢
        tauto
      · exact Or.inr (Or.inl (btIsAnc_node_iff.mpr (Or.inr (Or.inr h1))))
      · exact False.elim (btIsAnc_nil h2)
  | congr_left root r hstep ih =>
    rw [btIsAnc_node_iff] at hanc ⊢
    rcases hanc with ⟨rfl, hb⟩ | hl | hr
    · refine Or.inl ⟨rfl, ?_⟩
      rw [mem_btNodes_node] at hb ⊢
      rw [hstep.mem_real_iff]
      exact hb
    · exact Or.inr (Or.inl (ih hl))
    · exact Or.inr (Or.inr hr)
  | congr_right root l hstep ih =>
    rw [btIsAnc_node_iff] at hanc ⊢
    rcases hanc with ⟨rfl, hb⟩ | hl | hr
    · refine Or.inl ⟨rfl, ?_⟩
      rw [mem_btNodes_node] at hb ⊢
      rw [hstep.mem_real_iff]
      exact hb
    · exact Or.inr (Or.inl hl)
    · exact Or.inr (Or.inr (ih hr))

private lemma MatchStepAt.root_shape_of_steinerValid {P : V → V → Prop} {c : V → ℕ}
    {win lose u : V} {t t' : BinaryTree (SteinerVertex V)}
    (h : MatchStepAt c win lose t t') (hval : SteinerValid P t)
    (hinit : t ≠ .nil ∧ ∀ x lx rx, t = .node x lx rx →
      match x with
      | .real v => P u v ∧ rx = .nil
      | .steiner u' _ => u' = u) :
    t' ≠ .nil ∧ ∀ x lx rx, t' = .node x lx rx →
      match x with
      | .real v => P u v ∧ rx = .nil
      | .steiner u' _ => u' = u := by
  cases h with
  | match_left u₀ p _ _ hx hy _ =>
    have hu : u₀ = u := hinit.2 (.steiner u₀ p) _ _ rfl
    subst hu
    have hpx := ((steinerValid_iff P _).mp hval u₀ p _ _ (IsSubtree.refl _)).2.2
      (.real win) hx .nil (Or.inl rfl)
    refine ⟨by simp, fun z lz rz heq ↦ ?_⟩
    cases heq
    exact ⟨hpx.1, rfl⟩
  | match_right u₀ p _ _ hx hy _ =>
    have hu : u₀ = u := hinit.2 (.steiner u₀ p) _ _ rfl
    subst hu
    have hpy := ((steinerValid_iff P _).mp hval u₀ p _ _ (IsSubtree.refl _)).2.2
      (.real win) hy .nil (Or.inr rfl)
    refine ⟨by simp, fun z lz rz heq ↦ ?_⟩
    cases heq
    exact ⟨hpy.1, rfl⟩
  | congr_left a r hstep =>
    refine ⟨by simp, fun z lz rz heq ↦ ?_⟩
    cases heq
    exact hinit.2 a _ r rfl
  | congr_right a l hstep =>
    refine ⟨by simp, fun z lz rz heq ↦ ?_⟩
    cases heq
    have ha := hinit.2 a l _ rfl
    cases a with
    | real v =>
      rcases ha with ⟨_, hrnil⟩
      subst hrnil
      cases hstep
    | steiner u' p' => exact ha

lemma MatchStepAt.steinerValid {P : V → V → Prop} {c : V → ℕ} {win lose : V}
    {t t' : BinaryTree (SteinerVertex V)} (h : MatchStepAt c win lose t t')
    (hval : SteinerValid P t) : SteinerValid P t' := by
  induction h with
  | match_left u₀ p₀ x y hx hy _ =>
    rw [steinerValid_iff] at hval ⊢
    intro u p l r hsub
    rcases isSubtree_node_iff.mp hsub with heq | hl | hr
    · cases heq
    · rcases isSubtree_node_iff.mp hl with heq | hl' | hr'
      · cases heq
      · exact hval u p l r (IsSubtree.of_left (IsSubtree.of_left hl'))
      · exact hval u p l r (IsSubtree.of_right (IsSubtree.of_left hr'))
    · exact absurd (isSubtree_nil_iff.mp hr) (by simp)
  | match_right u₀ p₀ x y hx hy _ =>
    rw [steinerValid_iff] at hval ⊢
    intro u p l r hsub
    rcases isSubtree_node_iff.mp hsub with heq | hl | hr
    · cases heq
    · rcases isSubtree_node_iff.mp hl with heq | hl' | hr'
      · cases heq
      · exact hval u p l r (IsSubtree.of_left (IsSubtree.of_left hl'))
      · exact hval u p l r (IsSubtree.of_right (IsSubtree.of_left hr'))
    · exact absurd (isSubtree_nil_iff.mp hr) (by simp)
  | congr_left a r hstep ih =>
    have hval_l : SteinerValid P _ := (steinerValid_iff P _).mpr fun u p sl sr hs ↦
      (steinerValid_iff P _).mp hval u p sl sr (IsSubtree.of_left hs)
    have hval_r : SteinerValid P r := (steinerValid_iff P _).mpr fun u p sl sr hs ↦
      (steinerValid_iff P _).mp hval u p sl sr (IsSubtree.of_right hs)
    rw [steinerValid_iff]
    intro u p sl sr hsub
    rcases isSubtree_node_iff.mp hsub with heq | hl | hr
    · cases heq
      have hroot := (steinerValid_iff P _).mp hval u p _ r (IsSubtree.refl _)
      have hleft := hstep.root_shape_of_steinerValid hval_l
        ⟨hroot.1, fun x lx rx hx ↦ hroot.2.2 x lx rx (Or.inl hx)⟩
      exact ⟨hleft.1, hroot.2.1, fun x lx rx hlr ↦
        hlr.elim (hleft.2 x lx rx) (fun hr' ↦ hroot.2.2 x lx rx (Or.inr hr'))⟩
    · exact (steinerValid_iff P _).mp (ih hval_l) u p sl sr hl
    · exact (steinerValid_iff P _).mp hval_r u p sl sr hr
  | congr_right a l hstep ih =>
    have hval_l : SteinerValid P l := (steinerValid_iff P _).mpr fun u p sl sr hs ↦
      (steinerValid_iff P _).mp hval u p sl sr (IsSubtree.of_left hs)
    have hval_r : SteinerValid P _ := (steinerValid_iff P _).mpr fun u p sl sr hs ↦
      (steinerValid_iff P _).mp hval u p sl sr (IsSubtree.of_right hs)
    rw [steinerValid_iff]
    intro u p sl sr hsub
    rcases isSubtree_node_iff.mp hsub with heq | hl | hr
    · cases heq
      have hroot := (steinerValid_iff P _).mp hval u p l _ (IsSubtree.refl _)
      have hright := hstep.root_shape_of_steinerValid hval_r
        ⟨hroot.2.1, fun x lx rx hx ↦ hroot.2.2 x lx rx (Or.inr hx)⟩
      exact ⟨hroot.1, hright.1, fun x lx rx hlr ↦
        hlr.elim (fun hl' ↦ hroot.2.2 x lx rx (Or.inl hl')) (hright.2 x lx rx)⟩
    · exact (steinerValid_iff P _).mp hval_l u p sl sr hl
    · exact (steinerValid_iff P _).mp (ih hval_r) u p sl sr hr

lemma MatchStepAt.btDepth_win [DecidableEq V] {c : V → ℕ} {win lose : V}
    {t t' : BinaryTree (SteinerVertex V)} (h : MatchStepAt c win lose t t') (hnd : btNodup t) :
    btDepth t' (.real win) + 1 = btDepth t (.real win) := by
  induction h with
  | match_left _ _ x y hx hy _ =>
    rw [btDepth_root, btDepth_node_left hnd (mem_btNodes_node.mpr (Or.inl rfl)), btDepth_root]
  | match_right _ _ x y hx hy _ =>
    rw [btDepth_root, btDepth_node_right hnd (mem_btNodes_node.mpr (Or.inl rfl)), btDepth_root]
  | @congr_left w _ a _ _ r hstep ih =>
    have hnd' := (MatchStepAt.congr_left a r hstep).nodup hnd
    have hw_l := hstep.win_mem
    have hw_l' := (hstep.mem_real_iff w).mpr hw_l
    rw [btDepth_node_left hnd hw_l, btDepth_node_left hnd' hw_l']
    have := ih hnd.left
    omega
  | @congr_right w _ a l _ _ hstep ih =>
    have hnd' := (MatchStepAt.congr_right a l hstep).nodup hnd
    have hw_r := hstep.win_mem
    have hw_r' := (hstep.mem_real_iff w).mpr hw_r
    rw [btDepth_node_right hnd hw_r, btDepth_node_right hnd' hw_r']
    have := ih hnd.right
    omega

lemma MatchStepAt.btDepth_ne [DecidableEq V] {c : V → ℕ} {win lose : V}
    {t t' : BinaryTree (SteinerVertex V)} (h : MatchStepAt c win lose t t') (hnd : btNodup t)
    {v : V} (hv_mem : SteinerVertex.real v ∈ btNodes t) (hv : v ≠ win) :
    btDepth t' (.real v) = btDepth t (.real v) := by
  induction h with
  | match_left u p x y hx hy _ =>
    have hnd' := (MatchStepAt.match_left u p x y hx hy ‹_›).nodup hnd
    by_cases hvy : v = y
    · subst hvy
      rw [btDepth_node_left hnd' (mem_btNodes_node.mpr (Or.inl rfl)), btDepth_root,
        btDepth_node_right hnd (mem_btNodes_node.mpr (Or.inl rfl)), btDepth_root]
    · by_cases hvx : SteinerVertex.real v ∈ btNodes hx
      · rw [btDepth_node_left hnd' (mem_btNodes_node.mpr (Or.inr (Or.inl hvx))),
          btDepth_node_left hnd'.left hvx,
          btDepth_node_left hnd (mem_btNodes_node.mpr (Or.inr (Or.inl hvx))),
          btDepth_node_left hnd.left hvx]
      · by_cases hvy' : SteinerVertex.real v ∈ btNodes hy
        · rw [btDepth_node_left hnd' (mem_btNodes_node.mpr (Or.inr (Or.inr hvy'))),
            btDepth_node_right hnd'.left hvy',
            btDepth_node_right hnd (mem_btNodes_node.mpr (Or.inr (Or.inl hvy'))),
            btDepth_node_left hnd.right hvy']
        · exfalso
          simp [btNodes_node, btNodes_nil, hv, hvy, hvx, hvy'] at hv_mem
  | match_right u p x y hx hy _ =>
    have hnd' := (MatchStepAt.match_right u p x y hx hy ‹_›).nodup hnd
    by_cases hvx : v = x
    · subst hvx
      rw [btDepth_node_left hnd' (mem_btNodes_node.mpr (Or.inl rfl)), btDepth_root,
        btDepth_node_left hnd (mem_btNodes_node.mpr (Or.inl rfl)), btDepth_root]
    · by_cases hvx' : SteinerVertex.real v ∈ btNodes hx
      · rw [btDepth_node_left hnd' (mem_btNodes_node.mpr (Or.inr (Or.inl hvx'))),
          btDepth_node_left hnd'.left hvx',
          btDepth_node_left hnd (mem_btNodes_node.mpr (Or.inr (Or.inl hvx'))),
          btDepth_node_left hnd.left hvx']
      · by_cases hvy' : SteinerVertex.real v ∈ btNodes hy
        · rw [btDepth_node_left hnd' (mem_btNodes_node.mpr (Or.inr (Or.inr hvy'))),
            btDepth_node_right hnd'.left hvy',
            btDepth_node_right hnd (mem_btNodes_node.mpr (Or.inr (Or.inl hvy'))),
            btDepth_node_left hnd.right hvy']
        · exfalso
          simp [btNodes_node, btNodes_nil, hv, hvx, hvx', hvy'] at hv_mem
  | congr_left a r hstep ih =>
    have hnd' := (MatchStepAt.congr_left a r hstep).nodup hnd
    rcases mem_btNodes_node.mp hv_mem with hva | hvl | hvr
    · rw [hva, btDepth_root, btDepth_root]
    · have hvl' := (hstep.mem_real_iff v).mpr hvl
      rw [btDepth_node_left hnd hvl, btDepth_node_left hnd' hvl', ih hnd.left hvl hv]
    · rw [btDepth_node_right hnd hvr, btDepth_node_right hnd' hvr]
  | congr_right a l hstep ih =>
    have hnd' := (MatchStepAt.congr_right a l hstep).nodup hnd
    rcases mem_btNodes_node.mp hv_mem with hva | hvl | hvr
    · rw [hva, btDepth_root, btDepth_root]
    · rw [btDepth_node_left hnd hvl, btDepth_node_left hnd' hvl]
    · have hvr' := (hstep.mem_real_iff v).mpr hvr
      rw [btDepth_node_right hnd hvr, btDepth_node_right hnd' hvr', ih hnd.right hvr hv]

lemma MatchStepAt.isSteinerChild_lose {c : V → ℕ} {win lose : V}
    {t t' : BinaryTree (SteinerVertex V)} (h : MatchStepAt c win lose t t') :
    isSteinerChild t lose := by
  induction h with
  | match_left u p x y hx hy _ =>
    exact ⟨u, p, btParentChild_node_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
  | match_right u p x y hx hy _ =>
    exact ⟨u, p, btParentChild_node_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
  | congr_left _ _ _ ih =>
    obtain ⟨u, p, hp⟩ := ih
    exact ⟨u, p, btParentChild_node_iff.mpr (Or.inr (Or.inl hp))⟩
  | congr_right _ _ _ ih =>
    obtain ⟨u, p, hp⟩ := ih
    exact ⟨u, p, btParentChild_node_iff.mpr (Or.inr (Or.inr hp))⟩

private lemma MatchStepAt.root_ne_lose {c : V → ℕ} {win lose : V}
    {t t' : BinaryTree (SteinerVertex V)} (h : MatchStepAt c win lose t t') (hnd : btNodup t) :
    btRoot? t' ≠ some (.real lose) := by
  cases h with
  | match_left _ _ hx hy _ =>
    intro hxy
    simp only [btRoot?_node] at hxy
    cases hxy
    exact hnd.disjoint (mem_btNodes_node.mpr (Or.inl rfl)) (mem_btNodes_node.mpr (Or.inl rfl))
  | match_right _ _ hx hy _ =>
    intro hyx
    simp only [btRoot?_node] at hyx
    cases hyx
    exact hnd.disjoint (mem_btNodes_node.mpr (Or.inl rfl)) (mem_btNodes_node.mpr (Or.inl rfl))
  | congr_left a r hstep =>
    intro ha
    simp only [btRoot?_node] at ha
    cases ha
    exact hnd.notMem_left hstep.lose_mem
  | congr_right a l hstep =>
    intro ha
    simp only [btRoot?_node] at ha
    cases ha
    exact hnd.notMem_right hstep.lose_mem

lemma MatchStepAt.not_isSteinerChild_lose {c : V → ℕ} {win lose : V}
    {t t' : BinaryTree (SteinerVertex V)} (h : MatchStepAt c win lose t t') (hnd : btNodup t) :
    ¬isSteinerChild t' lose := by
  induction h with
  | match_left _ _ x y hx hy _ =>
    rintro ⟨u', p', hp⟩
    rw [btParentChild_node_iff] at hp
    rcases hp with ⟨h1, _⟩ | hl | hr
    · cases h1
    · rw [btParentChild_node_iff] at hl
      rcases hl with ⟨h1, _⟩ | hl' | hr'
      · cases h1
      · exact hnd.disjoint
          (mem_btNodes_node.mpr (Or.inr (Or.inl (btParentChild_mem_right hl'))))
          (mem_btNodes_node.mpr (Or.inl rfl))
      · exact hnd.right.notMem_left (btParentChild_mem_right hr')
    · exact btParentChild_nil hr
  | match_right _ _ x y hx hy _ =>
    rintro ⟨u', p', hp⟩
    rw [btParentChild_node_iff] at hp
    rcases hp with ⟨h1, _⟩ | hl | hr
    · cases h1
    · rw [btParentChild_node_iff] at hl
      rcases hl with ⟨h1, _⟩ | hl' | hr'
      · cases h1
      · exact hnd.left.notMem_left (btParentChild_mem_right hl')
      · exact hnd.disjoint (mem_btNodes_node.mpr (Or.inl rfl))
          (mem_btNodes_node.mpr (Or.inr (Or.inl (btParentChild_mem_right hr'))))
    · exact btParentChild_nil hr
  | congr_left a r hstep ih =>
    rintro ⟨u', p', hp⟩
    rw [btParentChild_node_iff] at hp
    rcases hp with ⟨_, hl | hr⟩ | hl | hr
    · exact hstep.root_ne_lose hnd.left hl
    · exact hnd.disjoint hstep.lose_mem (mem_btNodes_of_btRoot?_eq_some hr)
    · exact ih hnd.left ⟨u', p', hl⟩
    · exact hnd.disjoint hstep.lose_mem (btParentChild_mem_right hr)
  | congr_right a l hstep ih =>
    rintro ⟨u', p', hp⟩
    rw [btParentChild_node_iff] at hp
    rcases hp with ⟨_, hl | hr⟩ | hl | hr
    · exact hnd.disjoint (mem_btNodes_of_btRoot?_eq_some hl) hstep.lose_mem
    · exact hstep.root_ne_lose hnd.right hr
    · exact hnd.disjoint (btParentChild_mem_right hl) hstep.lose_mem
    · exact ih hnd.right ⟨u', p', hr⟩

private lemma MatchStepAt.root_real_source {c : V → ℕ} {win lose : V}
    {t t' : BinaryTree (SteinerVertex V)} (h : MatchStepAt c win lose t t') {v : V}
    (hr : btRoot? t' = some (.real v)) :
    btRoot? t = some (.real v) ∨ isSteinerChild t v := by
  cases h with
  | match_left u p hx hy _ =>
    simp only [btRoot?_node] at hr
    cases hr
    exact Or.inr ⟨u, p, btParentChild_node_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
  | match_right u p hx hy _ =>
    simp only [btRoot?_node] at hr
    cases hr
    exact Or.inr ⟨u, p, btParentChild_node_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
  | congr_left _ _ _ => exact Or.inl hr
  | congr_right _ _ _ => exact Or.inl hr

lemma MatchStepAt.isSteinerChild_subset {c : V → ℕ} {win lose : V}
    {t t' : BinaryTree (SteinerVertex V)} (h : MatchStepAt c win lose t t') {v : V}
    (hv : isSteinerChild t' v) : isSteinerChild t v := by
  induction h with
  | match_left _ _ _ _ _ _ _ =>
    obtain ⟨u', p', hp⟩ := hv
    rw [btParentChild_node_iff] at hp
    rcases hp with ⟨h1, _⟩ | hl | hr
    · cases h1
    · rw [btParentChild_node_iff] at hl
      rcases hl with ⟨h1, _⟩ | hl' | hr'
      · cases h1
      · exact ⟨u', p', btParentChild_node_iff.mpr
          (Or.inr (Or.inl (btParentChild_node_iff.mpr (Or.inr (Or.inl hl')))))⟩
      · exact ⟨u', p', btParentChild_node_iff.mpr
          (Or.inr (Or.inr (btParentChild_node_iff.mpr (Or.inr (Or.inl hr')))))⟩
    · exact False.elim (btParentChild_nil hr)
  | match_right _ _ _ _ _ _ _ =>
    obtain ⟨u', p', hp⟩ := hv
    rw [btParentChild_node_iff] at hp
    rcases hp with ⟨h1, _⟩ | hl | hr
    · cases h1
    · rw [btParentChild_node_iff] at hl
      rcases hl with ⟨h1, _⟩ | hl' | hr'
      · cases h1
      · exact ⟨u', p', btParentChild_node_iff.mpr
          (Or.inr (Or.inl (btParentChild_node_iff.mpr (Or.inr (Or.inl hl')))))⟩
      · exact ⟨u', p', btParentChild_node_iff.mpr
          (Or.inr (Or.inr (btParentChild_node_iff.mpr (Or.inr (Or.inl hr')))))⟩
    · exact False.elim (btParentChild_nil hr)
  | congr_left a r hstep ih =>
    obtain ⟨u', p', hp⟩ := hv
    rw [btParentChild_node_iff] at hp
    rcases hp with ⟨rfl, hl | hr⟩ | hl | hr
    · rcases hstep.root_real_source hl with hroot | ⟨u₀, p₀, hp₀⟩
      · exact ⟨u', p', btParentChild_node_iff.mpr (Or.inl ⟨rfl, Or.inl hroot⟩)⟩
      · exact ⟨u₀, p₀, btParentChild_node_iff.mpr (Or.inr (Or.inl hp₀))⟩
    · exact ⟨u', p', btParentChild_node_iff.mpr (Or.inl ⟨rfl, Or.inr hr⟩)⟩
    · obtain ⟨u₀, p₀, hp₀⟩ := ih ⟨u', p', hl⟩
      exact ⟨u₀, p₀, btParentChild_node_iff.mpr (Or.inr (Or.inl hp₀))⟩
    · exact ⟨u', p', btParentChild_node_iff.mpr (Or.inr (Or.inr hr))⟩
  | congr_right a l hstep ih =>
    obtain ⟨u', p', hp⟩ := hv
    rw [btParentChild_node_iff] at hp
    rcases hp with ⟨rfl, hl | hr⟩ | hl | hr
    · exact ⟨u', p', btParentChild_node_iff.mpr (Or.inl ⟨rfl, Or.inl hl⟩)⟩
    · rcases hstep.root_real_source hr with hroot | ⟨u₀, p₀, hp₀⟩
      · exact ⟨u', p', btParentChild_node_iff.mpr (Or.inl ⟨rfl, Or.inr hroot⟩)⟩
      · exact ⟨u₀, p₀, btParentChild_node_iff.mpr (Or.inr (Or.inr hp₀))⟩
    · exact ⟨u', p', btParentChild_node_iff.mpr (Or.inr (Or.inl hl))⟩
    · obtain ⟨u₀, p₀, hp₀⟩ := ih ⟨u', p', hr⟩
      exact ⟨u₀, p₀, btParentChild_node_iff.mpr (Or.inr (Or.inr hp₀))⟩

end MatchRelation

section Invariants

variable {V : Type*}

/-- Structural invariants maintained at the end of Algorithm `Bracket Builder` and after every
match step of Algorithm `Tournament Runner` (`lem:invariants`, `main.tex:946-956`). -/
structure TournamentInv (G : SimpleGraph V) (hG : G.IsTree) (r : V)
    (t : BinaryTree (SteinerVertex V)) : Prop where
  /-- The tree is rooted at `.real r` with empty right child. -/
  root_real : ∃ leftR, t = .node (.real r) leftR .nil
  /-- All node labels in `t` are distinct. -/
  nodup : btNodup t
  /-- Every real vertex `v ∈ V` appears in `t`. -/
  real_mem : ∀ v : V, SteinerVertex.real v ∈ btNodes t
  /-- Invariant `(ii)`: every parent in `G` is an ancestor of its child in `t`. -/
  parent_anc : ∀ u v : V, hG.IsChild r u v → btIsAnc t (.real u) (.real v)
  /-- Invariants `(i)` and `(iii)`: Steiner nodes have two children, and every real child of a
  Steiner node in `T_u` is a child of `u` in `G` with empty right child. -/
  steiner_valid : SteinerValid (hG.IsChild r) t

/-- Algorithm `Bracket Builder` establishes `TournamentInv` (`lem:invariants`, `main.tex:947`). -/
theorem bracketBuilder_tournamentInv [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) :
    TournamentInv G hG r (bracketBuilderTree rep) where
  root_real := bracketBuilderTree_root rep
  nodup := bracketBuilderTree_btNodup rep
  real_mem := real_mem_bracketBuilderTree rep
  parent_anc _ _ huv := (bracketBuilder_dist_child_le rep huv).1
  steiner_valid := bracketBuilderTree_steinerValid rep

/-- Every single knockout match preserves `TournamentInv` (`lem:invariants`, `main.tex:947`). -/
theorem MatchStep.preserves_tournamentInv {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    {c : V → ℕ} {t t' : BinaryTree (SteinerVertex V)}
    (hinv : TournamentInv G hG r t) (hstep : MatchStep c t t') :
    TournamentInv G hG r t' := by
  obtain ⟨win, lose, h⟩ := hstep
  obtain ⟨leftR, hroot⟩ := hinv.root_real
  refine
    { root_real := (hroot ▸ h).root_real_nil
      nodup := h.nodup hinv.nodup
      real_mem := fun v ↦ (h.mem_real_iff v).mpr (hinv.real_mem v)
      parent_anc := fun u v huv ↦ h.btIsAnc_real (hinv.parent_anc u v huv)
      steiner_valid := h.steinerValid hinv.steiner_valid }

/-- Any sequence of knockout matches preserves `TournamentInv` (`lem:invariants`). -/
theorem reflTransGen_matchStep_preserves_tournamentInv {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    {c : V → ℕ} {t t' : BinaryTree (SteinerVertex V)}
    (hinv : TournamentInv G hG r t) (hsteps : Relation.ReflTransGen (MatchStep c) t t') :
    TournamentInv G hG r t' := by
  induction hsteps with
  | refl => exact hinv
  | tail _ hstep ih => exact hstep.preserves_tournamentInv ih

private lemma exists_subtree_of_mem_btNodes {α : Type*} {t : BinaryTree α} {a : α}
    (ha : a ∈ btNodes t) : ∃ l r, IsSubtree (.node a l r) t := by
  induction t with
  | nil => simp at ha
  | node x l r ihl ihr =>
    rcases mem_btNodes_node.mp ha with rfl | hl | hr
    · exact ⟨l, r, IsSubtree.refl _⟩
    · obtain ⟨sl, sr, hs⟩ := ihl hl
      exact ⟨sl, sr, IsSubtree.of_left hs⟩
    · obtain ⟨sl, sr, hs⟩ := ihr hr
      exact ⟨sl, sr, IsSubtree.of_right hs⟩

private lemma isSubtree_trans {α : Type*} {a b t : BinaryTree α}
    (hab : IsSubtree a b) (hbt : IsSubtree b t) : IsSubtree a t := by
  induction t with
  | nil =>
    rw [isSubtree_nil_iff.mp hbt] at hab
    exact hab
  | node _ _ _ ihl ihr =>
    rcases isSubtree_node_iff.mp hbt with rfl | hl | hr
    · exact hab
    · exact IsSubtree.of_left (ihl hl)
    · exact IsSubtree.of_right (ihr hr)

private lemma btParentChild_iff_of_isSubtree {α : Type*} {t : BinaryTree α} (ht : btNodup t)
    {a : α} {l r : BinaryTree α} (hsub : IsSubtree (.node a l r) t) (y : α) :
    btParentChild t a y ↔ btRoot? l = some y ∨ btRoot? r = some y := by
  induction t with
  | nil => exact absurd (isSubtree_nil_iff.mp hsub) (by simp)
  | node x tl tr ihl ihr =>
    rw [btParentChild_node_iff]
    rcases isSubtree_node_iff.mp hsub with heq | hl | hr
    · cases heq
      constructor
      · rintro (⟨_, h⟩ | h | h)
        · exact h
        · exact False.elim (ht.notMem_left (btParentChild_mem_left h))
        · exact False.elim (ht.notMem_right (btParentChild_mem_left h))
      · intro h
        exact Or.inl ⟨rfl, h⟩
    · have ha_l : a ∈ btNodes tl :=
        IsSubtree.mem_btNodes hl (mem_btNodes_node.mpr (Or.inl rfl))
      constructor
      · rintro (⟨rfl, _⟩ | h | h)
        · exact False.elim (ht.notMem_left ha_l)
        · exact (ihl ht.left hl).mp h
        · exact False.elim (ht.disjoint ha_l (btParentChild_mem_left h))
      · intro h
        exact Or.inr (Or.inl ((ihl ht.left hl).mpr h))
    · have ha_r : a ∈ btNodes tr :=
        IsSubtree.mem_btNodes hr (mem_btNodes_node.mpr (Or.inl rfl))
      constructor
      · rintro (⟨rfl, _⟩ | h | h)
        · exact False.elim (ht.notMem_right ha_r)
        · exact False.elim (ht.disjoint (btParentChild_mem_left h) ha_r)
        · exact (ihr ht.right hr).mp h
      · intro h
        exact Or.inr (Or.inr ((ihr ht.right hr).mpr h))

/-- **Lemma `lem:invariants`** (`main.tex:946-956`) in explicit graph-theoretic form on the tree
`H = btSubgraph (.node (.real r) leftR .nil)`:
`(i)` every Steiner node has exactly `2` children in `H`;
`(ii)` for every non-root `v ∈ V(G)`, `v`'s parent in `G` is an ancestor of `v` in `H`;
`(iii)` if real vertex `v` is a child of a Steiner node `.steiner u p` in `H`, then `u` is `v`'s
parent in `G` and `v` has at most `1` child in `H` (is either a leaf or has a single child). -/
theorem tournamentInv_graph_invariants {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    {leftR : BinaryTree (SteinerVertex V)}
    (hinv : TournamentInv G hG r (.node (.real r) leftR .nil)) :
    let t := BinaryTree.node (SteinerVertex.real r) leftR .nil
    let hT := btSubgraph_isTree hinv.nodup
    let root : {z : SteinerVertex V // z ∈ btNodes t} :=
      ⟨.real r, mem_btNodes_node.mpr (Or.inl rfl)⟩
    (∀ (u : V) (p : List Bool) (hs : SteinerVertex.steiner u p ∈ btNodes t),
      (hT.children root ⟨.steiner u p, hs⟩).encard = 2) ∧
    (∀ (v : V), v ≠ r →
      hT.IsAncestor root ⟨.real (hG.treeParent r v), hinv.real_mem _⟩
        ⟨.real v, hinv.real_mem v⟩) ∧
    (∀ (u v : V) (p : List Bool) (hs : SteinerVertex.steiner u p ∈ btNodes t),
      hT.IsChild root ⟨.steiner u p, hs⟩ ⟨.real v, hinv.real_mem v⟩ →
        hG.IsChild r u v ∧ (hT.children root ⟨.real v, hinv.real_mem v⟩).encard ≤ 1) := by
  intro t hT root
  refine ⟨?_, ?_, ?_⟩
  · intro u p hs
    obtain ⟨sl, sr, hsub⟩ := exists_subtree_of_mem_btNodes hs
    have hsv := (steinerValid_iff _ _).mp hinv.steiner_valid u p sl sr hsub
    cases hsl : sl with
    | nil => exact absurd hsl hsv.1
    | node xl lxl rxl =>
      cases hsr : sr with
      | nil => exact absurd hsr hsv.2.1
      | node xr lxr rxr =>
        subst hsl hsr
        have hsub_nd := hsub.nodup hinv.nodup
        have hne : xl ≠ xr := fun heq ↦
          hsub_nd.disjoint (mem_btNodes_node.mpr (Or.inl rfl))
            (heq ▸ mem_btNodes_node.mpr (Or.inl rfl))
        have hxl_mem : xl ∈ btNodes t :=
          IsSubtree.mem_btNodes hsub (mem_btNodes_node.mpr (Or.inr (Or.inl
            (mem_btNodes_node.mpr (Or.inl rfl)))))
        have hxr_mem : xr ∈ btNodes t :=
          IsSubtree.mem_btNodes hsub (mem_btNodes_node.mpr (Or.inr (Or.inr
            (mem_btNodes_node.mpr (Or.inl rfl)))))
        have himg : Subtype.val '' (hT.children root ⟨.steiner u p, hs⟩) = {xl, xr} := by
          ext y
          simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨w, hw, rfl⟩
            have hpc := (btSubgraph_isChild_iff hinv.nodup).mp hw
            rw [btParentChild_iff_of_isSubtree hinv.nodup hsub] at hpc
            simpa [btRoot?_node, eq_comm] using hpc
          · rintro (hy | hy)
            · rw [hy]
              refine ⟨⟨xl, hxl_mem⟩, (btSubgraph_isChild_iff hinv.nodup).mpr ?_, rfl⟩
              rw [btParentChild_iff_of_isSubtree hinv.nodup hsub]
              exact Or.inl rfl
            · rw [hy]
              refine ⟨⟨xr, hxr_mem⟩, (btSubgraph_isChild_iff hinv.nodup).mpr ?_, rfl⟩
              rw [btParentChild_iff_of_isSubtree hinv.nodup hsub]
              exact Or.inr rfl
        rw [← Set.InjOn.encard_image (Subtype.val_injective.injOn), himg, Set.encard_pair hne]
  · intro v hv
    exact (btSubgraph_isAncestor_iff hinv.nodup).mpr
      (hinv.parent_anc _ v (hG.isChild_treeParent hv))
  · intro u v p hs hch
    have hpc : btParentChild t (.steiner u p) (.real v) :=
      (btSubgraph_isChild_iff hinv.nodup).mp hch
    obtain ⟨sl, sr, hsub⟩ := exists_subtree_of_mem_btNodes hs
    have hroots := (btParentChild_iff_of_isSubtree hinv.nodup hsub _).mp hpc
    have hsv := (steinerValid_iff _ _).mp hinv.steiner_valid u p sl sr hsub
    have hshape : ∃ lv, IsSubtree (.node (.real v) lv .nil) t ∧ hG.IsChild r u v := by
      rcases hroots with hl | hr
      · obtain ⟨lv, rv, rfl⟩ := btRoot?_eq_some_iff.mp hl
        obtain ⟨huv, rfl⟩ := hsv.2.2 (.real v) lv rv (Or.inl rfl)
        exact ⟨lv, isSubtree_trans (IsSubtree.of_left (IsSubtree.refl _)) hsub, huv⟩
      · obtain ⟨lv, rv, rfl⟩ := btRoot?_eq_some_iff.mp hr
        obtain ⟨huv, rfl⟩ := hsv.2.2 (.real v) lv rv (Or.inr rfl)
        exact ⟨lv, isSubtree_trans (IsSubtree.of_right (IsSubtree.refl _)) hsub, huv⟩
    obtain ⟨lv, hsub_v, huv⟩ := hshape
    refine ⟨huv, ?_⟩
    have himg : Subtype.val '' (hT.children root ⟨.real v, hinv.real_mem v⟩) ⊆
        {y : SteinerVertex V | btRoot? lv = some y} := by
      rintro y ⟨w, hw, rfl⟩
      have hpcv := (btSubgraph_isChild_iff hinv.nodup).mp hw
      rw [btParentChild_iff_of_isSubtree hinv.nodup hsub_v] at hpcv
      simpa [btRoot?_nil] using hpcv
    rw [← Set.InjOn.encard_image (Subtype.val_injective.injOn)]
    refine (Set.encard_le_encard himg).trans ?_
    cases lv with
    | nil => simp [btRoot?_nil]
    | node la _ _ => simp [btRoot?_node]

end Invariants

section PotentialAndSecondPhase

variable {V : Type*} [Fintype V]

/-- Canonical embedding of `V` into the vertex subtype of `t` under `TournamentInv`. -/
def tournamentEmb {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    {t : BinaryTree (SteinerVertex V)} (hinv : TournamentInv G hG r t) :
    V ↪ {x : SteinerVertex V // x ∈ btNodes t} where
  toFun v := ⟨.real v, hinv.real_mem v⟩
  inj' _ _ h := by
    have := congrArg Subtype.val h
    cases this
    rfl

/-- Total embedding cost expressed directly via depth differences in `t`. -/
noncomputable def tournamentCost (G : SimpleGraph V) (hG : G.IsTree) (r : V)
    (t : BinaryTree (SteinerVertex V)) : ℕ := by
  classical
  exact ∑ u : V, ∑ v ∈ hG.childrenFinset r u, (btDepth t (.real v) - btDepth t (.real u))

/-- Potential function `Φ(t) = ∑_{v : isSteinerChild t v} c_v` charging `c_v` to each active
tournament player (`main.tex:962-971`). -/
noncomputable def tournamentPotential (G : SimpleGraph V) (hG : G.IsTree) (r : V)
    (t : BinaryTree (SteinerVertex V)) : ℕ := by
  classical
  exact ∑ v ∈ Finset.univ.filter (fun v : V ↦ isSteinerChild t v), numChildren G hG r v

omit [Fintype V] in
private lemma btSubgraph_dist_congr {t₁ t₂ : BinaryTree (SteinerVertex V)} (heq : t₁ = t₂)
    {a b : SteinerVertex V} (ha₁ : a ∈ btNodes t₁) (hb₁ : b ∈ btNodes t₁)
    (ha₂ : a ∈ btNodes t₂) (hb₂ : b ∈ btNodes t₂) :
    (btSubgraph t₁).dist ⟨a, ha₁⟩ ⟨b, hb₁⟩ = (btSubgraph t₂).dist ⟨a, ha₂⟩ ⟨b, hb₂⟩ := by
  subst heq
  rfl

/-- Under `TournamentInv`, `edgeCost G (btSubgraph t) (tournamentEmb hinv)` coincides with
`tournamentCost G hG r t`. -/
theorem edgeCost_btSubgraph_eq_tournamentCost {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    {t : BinaryTree (SteinerVertex V)} (hinv : TournamentInv G hG r t) :
    edgeCost G (btSubgraph t) (tournamentEmb hinv) = tournamentCost G hG r t := by
  classical
  obtain ⟨leftR, hroot⟩ := hinv.root_real
  rw [edgeCost_eq_sum_vertexCost G hG r]
  unfold tournamentCost
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [vertexCost_eq_sum_childrenFinset G hG r]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have huv : hG.IsChild r u v := (hG.mem_childrenFinset_iff).mp hv
  have hanc : btIsAnc t (.real u) (.real v) := hinv.parent_anc u v huv
  have hnd' : btNodup (.node (.real r) leftR .nil) := hroot ▸ hinv.nodup
  have hanc' : btIsAnc (.node (.real r) leftR .nil) (.real u) (.real v) := hroot ▸ hanc
  have h1 := btSubgraph_dist_congr hroot (hinv.real_mem u) (hinv.real_mem v)
    (hroot ▸ hinv.real_mem u) (hroot ▸ hinv.real_mem v)
  have h2 := btSubgraph_dist_of_btIsAnc hnd'
    (x := ⟨.real u, hroot ▸ hinv.real_mem u⟩)
    (y := ⟨.real v, hroot ▸ hinv.real_mem v⟩) hanc'
  change (btSubgraph t).dist ⟨.real u, hinv.real_mem u⟩ ⟨.real v, hinv.real_mem v⟩ = _
  rw [h1, h2]
  dsimp only
  rw [← hroot]

/-- Monotonicity of `tournamentCost + tournamentPotential` under a single knockout match
(`main.tex:963-969`): advancing winner `x` increases cost by at most `c_x ≤ c_y`, while
eliminating loser `y` decreases `Φ` by at least `c_y`. -/
theorem matchStep_cost_add_potential_le {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    {t t' : BinaryTree (SteinerVertex V)} (hinv : TournamentInv G hG r t)
    (hstep : MatchStep (numChildren G hG r) t t') :
    tournamentCost G hG r t' + tournamentPotential G hG r t' ≤
      tournamentCost G hG r t + tournamentPotential G hG r t := by
  classical
  obtain ⟨win, lose, h⟩ := hstep
  have hcost_le : tournamentCost G hG r t' ≤
      tournamentCost G hG r t + numChildren G hG r win := by
    unfold tournamentCost
    have hpoint : ∀ u : V,
        ∑ v ∈ hG.childrenFinset r u, (btDepth t' (.real v) - btDepth t' (.real u)) ≤
          (∑ v ∈ hG.childrenFinset r u, (btDepth t (.real v) - btDepth t (.real u))) +
            if u = win then numChildren G hG r win else 0 := by
      intro u
      by_cases hu : u = win
      · subst hu
        simp only [↓reduceIte]
        have hcard : numChildren G hG r u = ∑ _v ∈ hG.childrenFinset r u, 1 := by
          rw [numChildren_eq_card_childrenFinset G hG r u]
          simp
        rw [hcard, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have huv : hG.IsChild r u v := (hG.mem_childrenFinset_iff).mp hv
        have hne : v ≠ u := huv.ne.symm
        have hdw := h.btDepth_win hinv.nodup
        have hdv := h.btDepth_ne hinv.nodup (hinv.real_mem v) hne
        omega
      · simp only [hu, ↓reduceIte, add_zero]
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hdu := h.btDepth_ne hinv.nodup (hinv.real_mem u) hu
        by_cases hvw : v = win
        · subst hvw
          have hdw := h.btDepth_win hinv.nodup
          omega
        · have hdv := h.btDepth_ne hinv.nodup (hinv.real_mem v) hvw
          omega
    calc ∑ u : V, ∑ v ∈ hG.childrenFinset r u, (btDepth t' (.real v) - btDepth t' (.real u))
      _ ≤ ∑ u : V, ((∑ v ∈ hG.childrenFinset r u, (btDepth t (.real v) - btDepth t (.real u))) +
            if u = win then numChildren G hG r win else 0) := Finset.sum_le_sum fun u _ ↦ hpoint u
      _ = (∑ u : V, ∑ v ∈ hG.childrenFinset r u, (btDepth t (.real v) - btDepth t (.real u))) +
            numChildren G hG r win := by
          rw [Finset.sum_add_distrib]
          simp
  have hpot_le : tournamentPotential G hG r t' + numChildren G hG r lose ≤
      tournamentPotential G hG r t := by
    unfold tournamentPotential
    set S := Finset.univ.filter (fun v : V ↦ isSteinerChild t v)
    set S' := Finset.univ.filter (fun v : V ↦ isSteinerChild t' v)
    have hlose_mem : lose ∈ S := by
      simp [S, h.isSteinerChild_lose]
    have hsub : S' ⊆ S.erase lose := by
      intro v hv
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine Finset.mem_erase.mpr ⟨?_, by simp [S, h.isSteinerChild_subset hv]⟩
      intro heq
      subst heq
      exact h.not_isSteinerChild_lose hinv.nodup hv
    have hsum_sub : ∑ v ∈ S', numChildren G hG r v ≤ ∑ v ∈ S.erase lose, numChildren G hG r v :=
      Finset.sum_le_sum_of_subset hsub
    have herase := Finset.add_sum_erase S (fun v ↦ numChildren G hG r v) hlose_mem
    omega
  have hle_wl : numChildren G hG r win ≤ numChildren G hG r lose := h.le_cost
  omega

/-- Initial potential is bounded by `|V(G)| - 1`. -/
theorem tournamentPotential_le_card_sub_one (G : SimpleGraph V) (hG : G.IsTree) (r : V)
    (t : BinaryTree (SteinerVertex V)) :
    tournamentPotential G hG r t ≤ Fintype.card V - 1 := by
  classical
  unfold tournamentPotential
  calc ∑ v ∈ Finset.univ.filter (fun v : V ↦ isSteinerChild t v), numChildren G hG r v
    _ ≤ ∑ v : V, numChildren G hG r v :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = Fintype.card V - 1 := sum_numChildren_eq G hG r

/-- **Lemma `lem:second-phase` (Removing Steiner Nodes)** (`main.tex:958-971`):
for any multi-step execution of Algorithm `Tournament Runner` starting from a valid tree `t₀`
and ending at `t₁`, the total increase in cost is at most `n - 1`. -/
theorem second_phase_cost_increase_le {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    {t₀ t₁ : BinaryTree (SteinerVertex V)} (hinv₀ : TournamentInv G hG r t₀)
    (hsteps : Relation.ReflTransGen (MatchStep (numChildren G hG r)) t₀ t₁) :
    let hinv₁ := reflTransGen_matchStep_preserves_tournamentInv hinv₀ hsteps
    edgeCost G (btSubgraph t₁) (tournamentEmb hinv₁) ≤
      edgeCost G (btSubgraph t₀) (tournamentEmb hinv₀) + (Fintype.card V - 1) := by
  intro hinv₁
  have hmono : ∀ {a b : BinaryTree (SteinerVertex V)},
      TournamentInv G hG r a →
      Relation.ReflTransGen (MatchStep (numChildren G hG r)) a b →
      tournamentCost G hG r b + tournamentPotential G hG r b ≤
        tournamentCost G hG r a + tournamentPotential G hG r a := by
    intro a b ha htr
    induction htr with
    | refl => exact le_refl _
    | @tail x y hax hxy ih =>
      have hx := reflTransGen_matchStep_preserves_tournamentInv ha hax
      exact (matchStep_cost_add_potential_le hx hxy).trans ih
  have h1 := hmono hinv₀ hsteps
  have h2 := tournamentPotential_le_card_sub_one G hG r t₀
  rw [edgeCost_btSubgraph_eq_tournamentCost hinv₀, edgeCost_btSubgraph_eq_tournamentCost hinv₁]
  omega

end PotentialAndSecondPhase

section TournamentAlgorithm

variable {V : Type*}

/-- One `O(1)`-time knockout match between two real-rooted subtrees (`main.tex:807-809`). -/
def runMatchM (c : V → ℕ) (l r : BinaryTree V) : TimeM ℕ (BinaryTree V) :=
  match l, r with
  | .node x hx .nil, .node y hy .nil =>
    TimeM.bind (TimeM.tick 1 : TimeM ℕ Unit) fun _ ↦
      if c x ≤ c y then TimeM.pure (.node x (.node y hx hy) .nil)
      else TimeM.pure (.node y (.node x hx hy) .nil)
  | _, _ => TimeM.pure l

/-- Algorithm `Tournament Runner` (`ssec:tournament`, `main.tex:801-810`): bottom-up
Steiner-node elimination in `TimeM ℕ`, charging `1` tick per node / match given `O(1)` access
to precomputed child counts `c` (computed once per vertex during `Bracket Builder`). -/
def eliminateSteinerM (c : V → ℕ) : BinaryTree (SteinerVertex V) → TimeM ℕ (BinaryTree V)
  | .nil => TimeM.pure .nil
  | .node (.real v) l r =>
    TimeM.bind (eliminateSteinerM c l) fun l' ↦
      TimeM.bind (eliminateSteinerM c r) fun r' ↦
        TimeM.bind (TimeM.tick 1 : TimeM ℕ Unit) fun _ ↦
          TimeM.pure (.node v l' r')
  | .node (.steiner _ _) l r =>
    TimeM.bind (eliminateSteinerM c l) fun l' ↦
      TimeM.bind (eliminateSteinerM c r) fun r' ↦
        runMatchM c l' r'

/-- Full two-phase linear-time `4`-approximation algorithm (`Bracket Builder` followed by
`Tournament Runner`, `thm:approximation`, `main.tex:342-344, 973-977`). -/
def tbtApproxM [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) : TimeM ℕ (BinaryTree V) :=
  TimeM.bind (bracketBuilderM rep) fun t ↦
    eliminateSteinerM (fun v ↦ (rep.children v).length) t

/-- The `BinaryTree V` produced by the two-phase approximation algorithm. -/
def tbtApproxTree [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) : BinaryTree V :=
  (tbtApproxM rep).ret

/-- The output `SimpleGraph V` (binary tree on `V`) produced by the two-phase algorithm. -/
def tbtApproxGraph [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) : SimpleGraph V :=
  btGraph (tbtApproxTree rep)

private lemma runMatchM_time_le (c : V → ℕ) (l r : BinaryTree V) :
    (runMatchM c l r).time ≤ 1 := by
  cases l with
  | nil => simp [runMatchM, timeM_time_pure]
  | node x hx rx =>
    cases rx with
    | nil =>
      cases r with
      | nil => simp [runMatchM, timeM_time_pure]
      | node y hy ry =>
        cases ry with
        | nil =>
          simp only [runMatchM, timeM_time_bind, timeM_time_tick]
          split_ifs <;> simp [timeM_time_pure]
        | node _ _ _ => simp [runMatchM, timeM_time_pure]
    | node _ _ _ => simp [runMatchM, timeM_time_pure]

/-- `eliminateSteinerM` charges at most `t.numNodes` elementary steps. -/
theorem eliminateSteinerM_time_le (c : V → ℕ) (t : BinaryTree (SteinerVertex V)) :
    (eliminateSteinerM c t).time ≤ t.numNodes := by
  induction t with
  | nil => simp [eliminateSteinerM, timeM_time_pure, BinaryTree.numNodes]
  | node a l r ihl ihr =>
    cases a with
    | real v =>
      simp only [eliminateSteinerM, timeM_time_bind, timeM_time_pure, timeM_time_tick,
        BinaryTree.numNodes]
      omega
    | steiner u p =>
      simp only [eliminateSteinerM, timeM_time_bind, BinaryTree.numNodes]
      have hm := runMatchM_time_le c (eliminateSteinerM c l).ret (eliminateSteinerM c r).ret
      omega

private lemma reflTransGen_congr_left {c : V → ℕ} (a : SteinerVertex V)
    {l l' : BinaryTree (SteinerVertex V)} (r : BinaryTree (SteinerVertex V))
    (h : Relation.ReflTransGen (MatchStep c) l l') :
    Relation.ReflTransGen (MatchStep c) (.node a l r) (.node a l' r) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨w, lo, hs⟩ := hstep
    exact ih.tail ⟨w, lo, .congr_left a r hs⟩

private lemma reflTransGen_congr_right {c : V → ℕ} (a : SteinerVertex V)
    (l : BinaryTree (SteinerVertex V)) {r r' : BinaryTree (SteinerVertex V)}
    (h : Relation.ReflTransGen (MatchStep c) r r') :
    Relation.ReflTransGen (MatchStep c) (.node a l r) (.node a l r') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨w, lo, hs⟩ := hstep
    exact ih.tail ⟨w, lo, .congr_right a l hs⟩

/-- Bottom-up `eliminateSteinerM c t` produces a real-only tree reachable from `t` via valid
knockout match steps (`Relation.ReflTransGen (MatchStep c)`). -/
theorem eliminateSteinerM_spec {P : V → V → Prop} (c : V → ℕ)
    (t : BinaryTree (SteinerVertex V)) (hrr : RealRightNil t) (hval : SteinerValid P t) :
    (t ≠ .nil → ∃ v l', (eliminateSteinerM c t).ret = .node v l' .nil) ∧
      Relation.ReflTransGen (MatchStep c) t ((eliminateSteinerM c t).ret.map .real) := by
  induction t with
  | nil =>
    exact ⟨fun h ↦ absurd rfl h, .refl⟩
  | node a l r ihl ihr =>
    have hval_l : SteinerValid P l := (steinerValid_iff P _).mpr fun u p sl sr hs ↦
      (steinerValid_iff P _).mp hval u p sl sr (IsSubtree.of_left hs)
    have hval_r : SteinerValid P r := (steinerValid_iff P _).mpr fun u p sl sr hs ↦
      (steinerValid_iff P _).mp hval u p sl sr (IsSubtree.of_right hs)
    cases a with
    | real v =>
      rcases hrr with ⟨rfl, hrr_l⟩
      obtain ⟨_, hreach_l⟩ := ihl hrr_l hval_l
      have hret : (eliminateSteinerM c (.node (.real v) l .nil)).ret =
          .node v (eliminateSteinerM c l).ret .nil := by
        simp [eliminateSteinerM, timeM_ret_bind, timeM_ret_pure]
      rw [hret]
      refine ⟨fun _ ↦ ⟨v, (eliminateSteinerM c l).ret, rfl⟩, ?_⟩
      simpa [BinaryTree.map] using reflTransGen_congr_left (.real v) .nil hreach_l
    | steiner u p =>
      rcases hrr with ⟨hrr_l, hrr_r⟩
      have hroot_val := (steinerValid_iff P _).mp hval u p l r (IsSubtree.refl _)
      obtain ⟨hsh_l, hreach_l⟩ := ihl hrr_l hval_l
      obtain ⟨hsh_r, hreach_r⟩ := ihr hrr_r hval_r
      obtain ⟨x, hx, hret_l⟩ := hsh_l hroot_val.1
      obtain ⟨y, hy, hret_r⟩ := hsh_r hroot_val.2.1
      rw [hret_l] at hreach_l
      rw [hret_r] at hreach_r
      have hmid : Relation.ReflTransGen (MatchStep c)
          (.node (.steiner u p) l r)
          (.node (.steiner u p) (.node (.real x) (hx.map .real) .nil)
            (.node (.real y) (hy.map .real) .nil)) := by
        refine (reflTransGen_congr_left (.steiner u p) r hreach_l).trans ?_
        simpa [BinaryTree.map] using
          reflTransGen_congr_right (.steiner u p) (.node (.real x) (hx.map .real) .nil) hreach_r
      have hret : (eliminateSteinerM c (.node (.steiner u p) l r)).ret =
          if c x ≤ c y then .node x (.node y hx hy) .nil
          else .node y (.node x hx hy) .nil := by
        simp only [eliminateSteinerM, timeM_ret_bind, hret_l, hret_r, runMatchM]
        split_ifs <;> simp [timeM_ret_pure]
      rw [hret]
      by_cases hxy : c x ≤ c y
      · simp only [hxy, ↓reduceIte]
        refine ⟨fun _ ↦ ⟨x, .node y hx hy, rfl⟩, ?_⟩
        exact hmid.tail ⟨x, y, .match_left u p x y (hx.map .real) (hy.map .real) hxy⟩
      · simp only [hxy, ↓reduceIte]
        refine ⟨fun _ ↦ ⟨y, .node x hx hy, rfl⟩, ?_⟩
        exact hmid.tail ⟨y, x, .match_right u p x y (hx.map .real) (hy.map .real) (by omega)⟩

private def realCount : BinaryTree (SteinerVertex V) → ℕ
  | .nil => 0
  | .node (.real _) l r => 1 + realCount l + realCount r
  | .node (.steiner _ _) l r => realCount l + realCount r

private lemma numNodes_eq_realCount_add_steinerCount (t : BinaryTree (SteinerVertex V)) :
    t.numNodes = realCount t + steinerCount t := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    cases a <;>
      simp [BinaryTree.numNodes, realCount, steinerCount_node_real, steinerCount_node_steiner] <;>
      omega

private lemma realCount_le_card [Fintype V] {t : BinaryTree (SteinerVertex V)} (hnd : btNodup t) :
    realCount t ≤ Fintype.card V := by
  classical
  let extractReal : SteinerVertex V → Option V
    | .real v => some v
    | .steiner _ _ => none
  have hfilt : ∀ t' : BinaryTree (SteinerVertex V),
      realCount t' = ((btNodes t').filterMap extractReal).length := by
    intro t'
    induction t' with
    | nil => rfl
    | node a l r ihl ihr =>
      cases a with
      | real v =>
        simp only [realCount, btNodes_node, List.filterMap_cons, extractReal, List.filterMap_append,
          List.length_cons, List.length_append, ihl, ihr]
        omega
      | steiner u p =>
        simp only [realCount, btNodes_node, List.filterMap_cons, extractReal, List.filterMap_append,
          List.length_append, ihl, ihr]
  have hnodup_rl : ((btNodes t).filterMap extractReal).Nodup := by
    refine hnd.nodup.filterMap fun a b x ha hb ↦ ?_
    cases a <;> cases b <;> simp_all [extractReal]
  rw [hfilt t, ← List.toFinset_card_of_nodup hnodup_rl]
  exact Finset.card_le_univ _

/-- Linear running time of the full two-phase algorithm: `(tbtApproxM rep).time ≤ 7 * |V(G)|`
(`thm:approximation`, `main.tex:342-344, 975-976`). -/
theorem tbtApproxM_time_le [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) :
    (tbtApproxM rep).time ≤ 7 * Fintype.card V := by
  have h1 := bracketBuilderM_time_le rep
  have h2 := eliminateSteinerM_time_le (fun v ↦ (rep.children v).length) (bracketBuilderTree rep)
  have h3 := numNodes_eq_realCount_add_steinerCount (bracketBuilderTree rep)
  have h4 := realCount_le_card (bracketBuilderTree_btNodup rep)
  have h5 := bracketBuilder_steinerCount_le_card rep
  have htime : (tbtApproxM rep).time =
      (bracketBuilderM rep).time +
        (eliminateSteinerM (fun v ↦ (rep.children v).length) (bracketBuilderTree rep)).time := by
    simp [tbtApproxM, timeM_time_bind, bracketBuilderM_ret]
  omega

/-- Reachability of `(tbtApproxTree rep).map .real` from `bracketBuilderTree rep` via
`MatchStep (numChildren G hG r)`. -/
theorem tbtApproxTree_reachable [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) :
    Relation.ReflTransGen (MatchStep (numChildren G hG r))
      (bracketBuilderTree rep) ((tbtApproxTree rep).map .real) := by
  have hfun : (fun v ↦ (rep.children v).length) = numChildren G hG r := by
    funext v
    exact rep.length_children v
  have hret : tbtApproxTree rep =
      (eliminateSteinerM (numChildren G hG r) (bracketBuilderTree rep)).ret := by
    simp [tbtApproxTree, tbtApproxM, timeM_ret_bind, bracketBuilderM_ret, hfun]
  rw [hret]
  exact (eliminateSteinerM_spec (numChildren G hG r) (bracketBuilderTree rep)
    (bracketBuilderTree_realRightNil rep) (bracketBuilderTree_steinerValid rep)).2

/-- `tbtApproxTree rep` is rooted at `r`, label-distinct, and covers all of `V`. -/
theorem tbtApproxTree_props [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) :
    (∃ leftR, tbtApproxTree rep = .node r leftR .nil) ∧
      btNodup (tbtApproxTree rep) ∧
      (∀ v : V, v ∈ btNodes (tbtApproxTree rep)) := by
  have hinv := reflTransGen_matchStep_preserves_tournamentInv
    (bracketBuilder_tournamentInv rep) (tbtApproxTree_reachable rep)
  have hinj : Function.Injective (SteinerVertex.real (V := V)) := fun _ _ h ↦ by cases h; rfl
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨leftR, hroot⟩ := hinv.root_real
    cases ht : tbtApproxTree rep with
    | nil => simp [ht, BinaryTree.map] at hroot
    | node a l r' =>
      rw [ht] at hroot
      simp only [BinaryTree.map, BinaryTree.node.injEq] at hroot
      rcases hroot with ⟨ha, _, hr'⟩
      cases ha
      cases r' with
      | nil => exact ⟨l, rfl⟩
      | node _ _ _ => simp [BinaryTree.map] at hr'
  · have hnd := hinv.nodup
    rw [btNodup_iff, btNodes_map] at hnd
    exact btNodup_iff.mpr (List.Nodup.of_map _ hnd)
  · intro v
    have hm := hinv.real_mem v
    rw [btNodes_map, List.mem_map_of_injective hinj] at hm
    exact hm

/-- `tbtApproxGraph rep` is a binary tree (`IsBinaryTree`) on `V`. -/
theorem tbtApprox_isBinaryTree [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) :
    IsBinaryTree (tbtApproxGraph rep) := by
  obtain ⟨⟨leftR, hroot⟩, hnd, hcov⟩ := tbtApproxTree_props rep
  rw [tbtApproxGraph, hroot]
  rw [hroot] at hnd hcov
  exact btGraph_isBinaryTree hnd hcov

/-- `tbtApproxGraph rep` is a tree on `V`. -/
theorem tbtApprox_isTree [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) :
    (tbtApproxGraph rep).IsTree := by
  obtain ⟨⟨leftR, hroot⟩, hnd, hcov⟩ := tbtApproxTree_props rep
  rw [tbtApproxGraph, hroot]
  rw [hroot] at hnd hcov
  exact btGraph_isTree hnd hcov

/-- Exact cost comparison between the Phase-2 output `tbtApproxGraph rep` and the Phase-1
Steiner tree `bracketBuilderGraph rep`: `tbtCost ≤ edgeCost_phase1 + (n - 1)`
(`lem:second-phase`, `main.tex:958-971`). -/
theorem tbtCost_tbtApproxGraph_le_first_phase [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    {r : V} (rep : RootedChildrenRep G hG r) :
    tbtCost G (tbtApproxGraph rep) ≤
      edgeCost G (bracketBuilderGraph rep) (bracketBuilderEmb rep) + (Fintype.card V - 1) := by
  have hsteps := tbtApproxTree_reachable rep
  have hinv₀ := bracketBuilder_tournamentInv rep
  have hinv₁ := reflTransGen_matchStep_preserves_tournamentInv hinv₀ hsteps
  have h2 := second_phase_cost_increase_le hinv₀ hsteps
  have hphase1 : edgeCost G (btSubgraph (bracketBuilderTree rep)) (tournamentEmb hinv₀) =
      edgeCost G (bracketBuilderGraph rep) (bracketBuilderEmb rep) := by
    have hemb : tournamentEmb hinv₀ = bracketBuilderEmb rep := by
      ext v
      exact (bracketBuilderEmb_val rep v).symm
    rw [bracketBuilderGraph_eq, hemb]
  have hphase2 : tbtCost G (tbtApproxGraph rep) =
      edgeCost G (btSubgraph ((tbtApproxTree rep).map SteinerVertex.real))
        (tournamentEmb hinv₁) := by
    obtain ⟨_, hnd, _⟩ := tbtApproxTree_props rep
    have hinj : Function.Injective (SteinerVertex.real (V := V)) := fun _ _ h ↦ by cases h; rfl
    let iso : btGraph (tbtApproxTree rep) ≃g
        btSubgraph ((tbtApproxTree rep).map SteinerVertex.real) :=
      { toFun v := ⟨SteinerVertex.real v, hinv₁.real_mem v⟩
        invFun w := match w.1 with
          | .real v => v
          | .steiner _ _ => r
        left_inv _ := rfl
        right_inv w := by
          obtain ⟨z, hz⟩ := w
          rw [btNodes_map, List.mem_map] at hz
          obtain ⟨v, _, rfl⟩ := hz
          rfl
        map_rel_iff' := by
          intro u v
          rw [btSubgraph_adj_iff hinv₁.nodup, btGraph_adj_iff hnd]
          change btParentChild ((tbtApproxTree rep).map SteinerVertex.real)
              (SteinerVertex.real u) (SteinerVertex.real v) ∨
            btParentChild ((tbtApproxTree rep).map SteinerVertex.real)
              (SteinerVertex.real v) (SteinerVertex.real u) ↔ _
          rw [btParentChild_map_iff hinj, btParentChild_map_iff hinj] }
    have hemb : (Function.Embedding.refl V).trans iso.toEquiv.toEmbedding =
        tournamentEmb hinv₁ := by
      ext v
      rfl
    rw [tbtCost_eq_edgeCost, tbtApproxGraph, ← edgeCost_congr_iso G iso, hemb]
  rw [hphase2, ← hphase1]
  exact h2

/-- **Theorem `thm:approximation`** (`main.tex:342-344, 973-977`):
given a rooted-tree children representation `rep` of an `n`-vertex tree `G`, the two-phase
algorithm `tbtApproxM rep` runs in linear time (`≤ 7n`), outputs a binary tree `H` on `V(G)`
(without Steiner nodes), and achieves a `4`-approximation against every connected supergraph
`H_opt` of maximum degree `≤ 3` (in particular every Steiner binary tree and every binary tree
on `V(G)`). -/
theorem approximation_tbt {W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {hG : G.IsTree} {r : V} (rep : RootedChildrenRep G hG r)
    (H_opt : SimpleGraph W) [DecidableRel H_opt.Adj] (ι_opt : V ↪ W)
    (hdeg : ∀ w : W, H_opt.degree w ≤ 3)
    (hconn : H_opt.Connected) :
    IsBinaryTree (tbtApproxGraph rep) ∧
    (tbtApproxM rep).time ≤ 7 * Fintype.card V ∧
    tbtCost G (tbtApproxGraph rep) ≤ 4 * edgeCost G H_opt ι_opt := by
  refine ⟨tbtApprox_isBinaryTree rep, tbtApproxM_time_le rep, ?_⟩
  have hst := (approximation_steiner rep H_opt ι_opt hdeg hconn).2.2.2
  have h2 := tbtCost_tbtApproxGraph_le_first_phase rep
  have hlb := card_sub_one_le_edgeCost G hG H_opt ι_opt (fun u v _ ↦ hconn (ι_opt u) (ι_opt v))
  omega

/-- Specialization of **Theorem `thm:approximation`** comparing `tbtApproxGraph rep` directly
against any binary tree `H_opt` on `V` (`TBT` without Steiner nodes). -/
theorem tbtCost_tbtApproxGraph_le_four_mul [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) (H_opt : SimpleGraph V) (hH : IsBinaryTree H_opt) :
    tbtCost G (tbtApproxGraph rep) ≤ 4 * tbtCost G H_opt := by
  classical
  rw [tbtCost_eq_edgeCost G H_opt]
  exact (approximation_tbt rep H_opt (Function.Embedding.refl V)
    (fun w ↦ hH.degree_le_three w) (isBinaryTree_iff.mp hH).1.connected).2.2

/-- Pure graph-theoretic existence form of **Theorem `thm:approximation`** (`main.tex:342-344`):
for every finite tree `G`, there exists a binary tree `H` on `V(G)` whose `TBT` cost is at most
`4` times the optimal `TBT` cost (and even at most `4` times the optimal Steiner-binary-tree
cost). -/
theorem exists_four_approx_binaryTree [Fintype V] (G : SimpleGraph V) (hG : G.IsTree) :
    ∃ H : SimpleGraph V, IsBinaryTree H ∧
      ∀ (H_opt : SimpleGraph V), IsBinaryTree H_opt → tbtCost G H ≤ 4 * tbtCost G H_opt := by
  have hne : Nonempty V := hG.connected.nonempty
  let r : V := Classical.choice hne
  let rep := RootedChildrenRep.ofIsTree G hG r
  exact ⟨tbtApproxGraph rep, tbtApprox_isBinaryTree rep,
    fun H_opt hH ↦ tbtCost_tbtApproxGraph_le_four_mul rep H_opt hH⟩

end TournamentAlgorithm

end Papers.arxiv_2604_20786
