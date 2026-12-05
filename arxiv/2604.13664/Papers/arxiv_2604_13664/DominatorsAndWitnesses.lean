module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, Tamás Kozsik, "Fully Dynamic
   Maintenance of Loop Nesting Forests in Reducible Flow Graphs", arXiv:2604.13664,
   https://arxiv.org/abs/2604.13664. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2604_13664.FlowGraph
public import Papers.arxiv_2604_13664.DFSTree
public import Papers.arxiv_2604_13664.LoopNesting
public import Papers.arxiv_2604_13664.Defs
public import Papers.arxiv_2604_13664.Incremental
public import Papers.arxiv_2604_13664.IncrementalCorrectness
public import Papers.arxiv_2604_13664.IncrementalIrreducible
public import Papers.arxiv_2604_13664.Decremental
public import Papers.arxiv_2604_13664.LocalityAndComplexity

import Mathlib.Tactic.Linarith

/-!
# Dominator Recovery, Counterexamples, and Non-Vacuity Witnesses (`arXiv:2604.13664`, Sec. 4 & 6)

This module formalizes **Section 6** (dominator recovery from the maintained loop nesting forest),
finite counterexamples to the literal wording of Proposition 4.1 (`main.tex:573–578`) and the
unqualified Section 6 header-dominance statement (`main.tex:666–667`), and a joint non-vacuity
witness on a 6-vertex depth-2 nested reducible CFG.

## Main results

* `Papers.arxiv_2604_13664.header_to_member_dominance`,
  `Papers.arxiv_2604_13664.loopAncestor_implies_dominance`,
  `Papers.arxiv_2604_13664.header_dominates_iff_loopAncestor_in_domRegion`,
  `Papers.arxiv_2604_13664.topLevel_header_dominates_iff_loopAncestor`, and
  `Papers.arxiv_2604_13664.dominator_set_fixed_point`: Section 6 dominator recovery theorems.
* `Papers.arxiv_2604_13664.literal_locality_counterexample`: 7-vertex counterexample to the
  literal wording of Proposition 4.1 (`main.tex:573–578`).
* `Papers.arxiv_2604_13664.sequential_loops_dominance_not_loopAncestor` and
  `Papers.arxiv_2604_13664.sibling_nested_loops_dominance_not_loopAncestor`: 5- and 6-vertex
  counterexamples to the unqualified Section 6 header-dominance statement (`main.tex:666–667`).
* `Papers.arxiv_2604_13664.nonvacuity_nested_reducible_cfg`: joint non-vacuity witness on a
  6-vertex depth-2 nested reducible CFG.
-/

public section

namespace Papers.arxiv_2604_13664

section Dominators

variable {V : Type*}

/-- **Section 6 (header-to-member dominance)**: every vertex `v` in a reducible natural loop or
pointing to `h` via `state.loopHeaders v = some h` is dominated by `h`. -/
theorem header_to_member_dominance {G : Digraph V} {r h v : V}
    (hred : IsReducible G r) {D : DFSTree G r} {state : LNFState V} (hval : IsValidLNF G D state) :
    (state.loopHeaders v = some h → Dominates G r h v) ∧
      (v ∈ naturalLoop G D h → Dominates G r h v) :=
  ⟨hval.dominates_of_loopHeader hred, header_dominates_of_mem_naturalLoop hred⟩

/-- **Section 6 (loop-forest ancestry implies dominance)**: any loop-forest ancestor `h` of `v` in
a valid reducible LNF dominates `v`. -/
theorem loopAncestor_implies_dominance {G : Digraph V} {r h v : V}
    (hred : IsReducible G r) {D : DFSTree G r} {state : LNFState V} (hval : IsValidLNF G D state)
    (hanc : IsLoopAncestor state h v) : Dominates G r h v :=
  hval.dominates_of_isLoopAncestor hred hanc

/-- **Section 6 (repaired header-to-header / member dominance equivalence)**: for any reducible
loop header `h` and vertex `v`, `IsLoopAncestor state h v` holds if and only if `h` dominates `v`
and `v` can reach `h` within the region dominated by `h`. -/
theorem header_dominates_iff_loopAncestor_in_domRegion {G : Digraph V} {r h v : V}
    (hG : IsFlowGraph G r) (hred : IsReducible G r) {D : DFSTree G r} {state : LNFState V}
    (hval : IsValidLNF G D state) (hback : HasBackEdge G D h) :
    IsLoopAncestor state h v ↔
      Dominates G r h v ∧
        Relation.ReflTransGen (fun a b => G.Adj a b ∧ Dominates G r h a ∧
          Dominates G r h b) v h :=
  hval.isLoopAncestor_iff_dominates_and_domRegion_reachable hG hred hback

/-- **Section 6 (top-level header dominance equivalence)**: when `h` is a top-level reducible loop
header (`state.loopHeaders h = none`) and `v` can reach `h`, `h` dominates `v` if and only if `h`
is a loop-forest ancestor of `v`. -/
theorem topLevel_header_dominates_iff_loopAncestor {G : Digraph V} {r h v : V}
    (hG : IsFlowGraph G r) (hred : IsReducible G r) {D : DFSTree G r} {state : LNFState V}
    (hval : IsValidLNF G D state) (hback : HasBackEdge G D h)
    (htop : state.loopHeaders h = none) (hreach : Relation.ReflTransGen G.Adj v h) :
    Dominates G r h v ↔ IsLoopAncestor state h v :=
  hval.isLoopAncestor_iff_dominates_of_topLevel hG hred hback htop hreach

/-- **Section 6 (on-demand dominator materialization fixed-point equation)**: dominator sets of
non-root vertices satisfy `domSet G r v = insert v (⋂ p ∈ pred(v), domSet G r p)`. -/
theorem dominator_set_fixed_point {G : Digraph V} {r v : V} (hvr : v ≠ r) :
    domSet G r v = insert v (⋂ p ∈ {p | G.Adj p v}, domSet G r p) :=
  domSet_eq_insert_biInter hvr

end Dominators

section ConcreteHelpers

private lemma dominates_of_closed_avoiding {V : Type*} {G : Digraph V} {r d v : V}
    (S : Set V) (hr : r ∈ S) (hv : v ∉ S)
    (hclosed : ∀ a ∈ S, ∀ b : V, G.Adj a b → b ≠ d → b ∈ S) :
    Dominates G r d v := by
  rw [dominates_iff_avoiding]
  right; right
  intro hreach
  have hin : ∀ {x : V}, Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ d ∧ b ≠ d) r x →
      x ∈ S := by
    intro x hx
    induction hx with
    | refl => exact hr
    | tail _ hstep ih => exact hclosed _ ih _ hstep.1 hstep.2.2
  exact hv (hin hreach)

private lemma isReducible_of_nat_level {V : Type*} {G : Digraph V} {r : V} (f : V → ℕ)
    (hedge : ∀ a b : V, G.Adj a b → f a < f b ∨ Dominates G r b a) :
    IsReducible G r := by
  rw [isReducible_iff]
  intro v htc
  have hlt : ∀ {a b : V}, Relation.TransGen (fun x y => G.Adj x y ∧ ¬ Dominates G r y x) a b →
      f a < f b := by
    intro a b h
    induction h with
    | single hs =>
      rcases hedge _ _ hs.1 with hlt | hdom
      · exact hlt
      · exact absurd hdom hs.2
    | tail _ hs ih =>
      rcases hedge _ _ hs.1 with hlt | hdom
      · exact Nat.lt_trans ih hlt
      · exact absurd hdom hs.2
  exact Nat.lt_irrefl _ (hlt htc)

private lemma isFlowGraph_of_dfsTree {V : Type*} {G : Digraph V} {r : V} (D : DFSTree G r) :
    IsFlowGraph G r :=
  isFlowGraph_iff.mpr fun v =>
    Relation.ReflTransGen.mono D.le _ _
      (isTreeAncestor_iff.mp (isTreeAncestor_root_of_isOutArborescence D.arborescence v))

private lemma not_mem_naturalLoop_of_closed {V : Type*} {G : Digraph V} {r h v : V}
    (D : DFSTree G r) (S : Set V) (hv : v ∈ S) (hh : h ∉ S)
    (hclosed : ∀ a ∈ S, ∀ b : V, G.Adj a b → b ≠ h → b ∈ S)
    (hnoback : ∀ z ∈ S, z ≠ h → G.Adj z h → ¬ IsTreeAncestor D.tree h z) :
    v ∉ naturalLoop G D h := by
  intro hmem
  obtain ⟨_, hcases⟩ := mem_naturalLoop_iff.mp hmem
  rcases hcases with rfl | ⟨z, hzh, hz_adj, hz_anc, hvz⟩
  · exact hh hv
  · have hz_in : z ∈ S := by
      clear * - hvz hv hclosed
      induction hvz with
      | refl => exact hv
      | tail _ hstep ih => exact hclosed _ ih _ hstep.1 hstep.2.2
    exact hnoback z hz_in hzh hz_adj hz_anc

private abbrev mkFinDFSTree {n : ℕ} [NeZero n] (adj : Fin n → Fin n → Bool)
    (parent : Fin n → Option (Fin n)) (pre post : Fin n → ℕ)
    (hroot : parent 0 = none)
    (hpar_le : ∀ v p : Fin n, parent v = some p →
      adj p v = true ∧ p.val < v.val ∧ pre p < pre v ∧ post v < post p)
    (hpar_ne : ∀ v : Fin n, v ≠ 0 → (parent v).isSome = true)
    (hpre_lt : ∀ u : Fin n, pre u < post u)
    (hpre_inj : ∀ u v : Fin n, pre u = pre v → u = v)
    (hpost_inj : ∀ u v : Fin n, post u = post v → u = v)
    (hpre_ne_post : ∀ u v : Fin n, pre u ≠ post v)
    (hstep_up : ∀ u v : Fin n, u ≠ v → pre u ≤ pre v → post v ≤ post u →
      (match parent v with
      | none => false
      | some p => decide (pre u ≤ pre p ∧ post p ≤ post u)) = true)
    (hdisj : ∀ u v : Fin n, ¬ (pre u ≤ pre v ∧ post v ≤ post u) →
      ¬ (pre v ≤ pre u ∧ post u ≤ post v) → post u < pre v ∨ post v < pre u)
    (hnofc : ∀ u v : Fin n, adj u v = true → ¬ post u < pre v) :
    DFSTree { Adj a b := adj a b = true } 0 where
  tree := { Adj a b := parent b = some a }
  le := fun a b hab => (hpar_le b a hab).1
  arborescence := by
    let T : Digraph (Fin n) := { Adj a b := parent b = some a }
    have hreach_root : ∀ k : ℕ, ∀ v : Fin n, v.val ≤ k → Relation.ReflTransGen T.Adj 0 v := by
      intro k
      induction k with
      | zero =>
        intro v hv
        have hv0 : v = 0 := Fin.ext (Nat.eq_zero_of_le_zero hv)
        rw [hv0]
      | succ k ih =>
        intro v hv
        by_cases hv0 : v = 0
        · rw [hv0]
        · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hpar_ne v hv0)
          have hlt := (hpar_le v p hp).2.1
          exact (ih p (by omega)).tail hp
    rw [Digraph.isOutArborescence_iff]
    refine ⟨(fun u hu => by change parent 0 = some u at hu; rw [hroot] at hu; cases hu),
      fun v hv => ?_, fun v => hreach_root v.val v le_rfl⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hpar_ne v hv)
    exact ⟨p, hp, fun q hq => Option.some.inj (hq.symm.trans hp)⟩
  pre := pre
  post := post
  pre_lt_post := hpre_lt
  pre_inj := fun _ _ h => hpre_inj _ _ h
  post_inj := fun _ _ h => hpost_inj _ _ h
  pre_ne_post := hpre_ne_post
  interval_subset_iff := by
    intro u v
    let T : Digraph (Fin n) := { Adj a b := parent b = some a }
    have hsub_of_anc : ∀ {a b : Fin n}, IsTreeAncestor T a b →
        pre a ≤ pre b ∧ post b ≤ post a := by
      intro a b hanc
      have hrt := isTreeAncestor_iff.mp hanc
      clear * - hrt hpar_le
      induction hrt with
      | refl => exact ⟨le_rfl, le_rfl⟩
      | @tail x y _ hxy ih =>
        have h1 := (hpar_le y x hxy).2.2
        exact ⟨le_trans ih.1 (le_of_lt h1.1), le_trans (le_of_lt h1.2) ih.2⟩
    have hanc_of_sub_aux : ∀ k : ℕ, ∀ a b : Fin n, b.val ≤ k →
        pre a ≤ pre b → post b ≤ post a → IsTreeAncestor T a b := by
      intro k
      induction k with
      | zero =>
        intro a b hb hpre hpost
        have hb0 : b = 0 := Fin.ext (Nat.eq_zero_of_le_zero hb)
        by_cases hab : a = b
        · rw [hab]; exact isTreeAncestor_refl T b
        · have hs := hstep_up a b hab hpre hpost
          rw [hb0, hroot] at hs; cases hs
      | succ k ih =>
        intro a b hb hpre hpost
        by_cases hab : a = b
        · rw [hab]; exact isTreeAncestor_refl T b
        · have hs := hstep_up a b hab hpre hpost
          cases hp : parent b with
          | none => rw [hp] at hs; cases hs
          | some p =>
            rw [hp, decide_eq_true_eq] at hs
            have hlt := (hpar_le b p hp).2.1
            exact isTreeAncestor_iff.mpr
              ((isTreeAncestor_iff.mp (ih a p (by omega) hs.1 hs.2)).tail hp)
    exact ⟨fun h => hanc_of_sub_aux v.val u v le_rfl h.1 h.2, hsub_of_anc⟩
  interval_disjoint_iff := by
    intro u v
    let T : Digraph (Fin n) := { Adj a b := parent b = some a }
    have hsub_of_anc : ∀ {a b : Fin n}, IsTreeAncestor T a b →
        pre a ≤ pre b ∧ post b ≤ post a := by
      intro a b hanc
      have hrt := isTreeAncestor_iff.mp hanc
      clear * - hrt hpar_le
      induction hrt with
      | refl => exact ⟨le_rfl, le_rfl⟩
      | @tail x y _ hxy ih =>
        have h1 := (hpar_le y x hxy).2.2
        exact ⟨le_trans ih.1 (le_of_lt h1.1), le_trans (le_of_lt h1.2) ih.2⟩
    have hanc_of_sub_aux : ∀ k : ℕ, ∀ a b : Fin n, b.val ≤ k →
        pre a ≤ pre b → post b ≤ post a → IsTreeAncestor T a b := by
      intro k
      induction k with
      | zero =>
        intro a b hb hpre hpost
        have hb0 : b = 0 := Fin.ext (Nat.eq_zero_of_le_zero hb)
        by_cases hab : a = b
        · rw [hab]; exact isTreeAncestor_refl T b
        · have hs := hstep_up a b hab hpre hpost
          rw [hb0, hroot] at hs; cases hs
      | succ k ih =>
        intro a b hb hpre hpost
        by_cases hab : a = b
        · rw [hab]; exact isTreeAncestor_refl T b
        · have hs := hstep_up a b hab hpre hpost
          cases hp : parent b with
          | none => rw [hp] at hs; cases hs
          | some p =>
            rw [hp, decide_eq_true_eq] at hs
            have hlt := (hpar_le b p hp).2.1
            exact isTreeAncestor_iff.mpr
              ((isTreeAncestor_iff.mp (ih a p (by omega) hs.1 hs.2)).tail hp)
    have hint : ∀ {a b : Fin n}, (pre a ≤ pre b ∧ post b ≤ post a) ↔ IsTreeAncestor T a b :=
      fun {a b} => ⟨fun h => hanc_of_sub_aux b.val a b le_rfl h.1 h.2, hsub_of_anc⟩
    constructor
    · intro h
      have h1 : ¬ (pre u ≤ pre v ∧ post v ≤ post u) := by
        rintro ⟨ha, hb⟩; have := hpre_lt u; have := hpre_lt v; omega
      have h2 : ¬ (pre v ≤ pre u ∧ post u ≤ post v) := by
        rintro ⟨ha, hb⟩; have := hpre_lt u; have := hpre_lt v; omega
      exact ⟨fun ha => h1 (hint.mpr ha), fun hb => h2 (hint.mpr hb)⟩
    · rintro ⟨h1, h2⟩
      exact hdisj u v (fun ha => h1 (hint.mp ha)) (fun hb => h2 (hint.mp hb))
  no_forward_cross := fun {u v} huv => hnofc u v huv

end ConcreteHelpers

section CounterexamplesAndWitnesses

/-- Case-1 discrepancy witness for the literal wording of **Proposition 4.1** (`main.tex:573–578`
of `arXiv:2604.13664`): on a 7-vertex reducible flow graph with loop `1 = {1, 2, 3, 4, 5, 6}`,
deleting the non-tree back-cross edge `(5, 3)` leaves the DFS spanning tree completely unchanged
(empty DFST repair cone), yet changes `loopHeaders 6` from `some 1` to `none`, even though vertex
`6` is neither a loop header, nor on any loop-header chain from `1`, nor in the DFST subtrees of
`5` or `3`. -/
theorem literal_locality_counterexample :
    let adj0 : Fin 7 → Fin 7 → Bool := fun a b =>
      (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) || (a == 3 && b == 4) ||
      (a == 2 && b == 5) || (a == 1 && b == 6) || (a == 4 && b == 1) || (a == 5 && b == 3) ||
      (a == 6 && b == 5)
    let G₀ : Digraph (Fin 7) := { Adj a b := adj0 a b = true }
    let pre : Fin 7 → ℕ := fun v =>
      match v with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 7 | 6 => 10
    let post : Fin 7 → ℕ := fun v =>
      match v with | 0 => 13 | 1 => 12 | 2 => 9 | 3 => 6 | 4 => 5 | 5 => 8 | 6 => 11
    let state₀ : LNFState (Fin 7) :=
      { loopTypes := fun v => if v == 1 then .reducible else .nonHeader
        loopHeaders := fun v => if v == 0 || v == 1 then none else some 1 }
    let isAnc : Fin 7 → Fin 7 → Bool := fun a b => decide (pre a ≤ pre b ∧ post b ≤ post a)
    let isFwd : Fin 7 → Fin 7 → Bool := fun a b => decide (pre a < pre b ∧ post b < post a)
    let isBackCross : Fin 7 → Fin 7 → Bool := fun a b => decide (post b < pre a)
    let preds₁ : Fin 7 → List (Fin 7) := fun v =>
      match v with
      | 0 => [] | 1 => [0, 4] | 2 => [1] | 3 => [2] | 4 => [3] | 5 => [2, 6] | 6 => [1]
    let state' := removeEdgeLNF preds₁ isAnc isFwd isBackCross state₀ 5 3
    ∃ (D₀ : DFSTree G₀ 0) (hnt : ¬ D₀.tree.Adj 5 3),
      IsFlowGraph G₀ 0 ∧ IsReducible G₀ 0 ∧ IsValidLNF G₀ D₀ state₀ ∧
      IsValidLNF (deleteEdge G₀ 5 3) (dfsTreeOfDeleteNonTree D₀ hnt) state' ∧
      ¬ IsTreeAncestor D₀.tree 5 6 ∧ ¬ IsTreeAncestor D₀.tree 3 6 ∧
      state₀.loopTypes 6 = .nonHeader ∧
      state₀.loopHeaders 6 = some 1 ∧ state'.loopHeaders 6 = none := by
  intro adj0 G₀ pre post state₀ isAnc isFwd isBackCross preds₁ state'
  let parent : Fin 7 → Option (Fin 7) := fun v =>
    match v with
    | 0 => none | 1 => some 0 | 2 => some 1 | 3 => some 2 | 4 => some 3
    | 5 => some 2 | 6 => some 1
  let D₀ : DFSTree G₀ 0 := mkFinDFSTree adj0 parent pre post
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hnt : ¬ D₀.tree.Adj 5 3 := by decide
  have hG₀ : IsFlowGraph G₀ 0 := isFlowGraph_of_dfsTree D₀
  have hdom14 : Dominates G₀ 0 1 4 := by
    refine dominates_of_closed_avoiding {0} rfl (by decide) ?_
    intro a ha b hab hne
    subst ha
    fin_cases b <;> first | exact absurd rfl hne | (exfalso; revert hab; decide)
  have hred₀ : IsReducible G₀ 0 := by
    let f : Fin 7 → ℕ := fun v =>
      match v with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 5 | 4 => 6 | 5 => 4 | 6 => 2
    refine isReducible_of_nat_level f ?_
    intro a b hab
    by_cases h41 : a = 4 ∧ b = 1
    · rcases h41 with ⟨rfl, rfl⟩; exact Or.inr hdom14
    · left
      have : ∀ a b : Fin 7, adj0 a b = true → ¬ (a = 4 ∧ b = 1) → f a < f b := by decide
      exact this a b hab h41
  have hback_iff : ∀ h : Fin 7, HasBackEdge G₀ D₀ h ↔ h = 1 := by
    intro h; rw [hasBackEdge_iff]
    constructor
    · rintro ⟨z, hzh, hz_adj, hz_anc⟩
      have hz_int := D₀.interval_subset_iff.mpr hz_anc
      have : ∀ h z : Fin 7, z ≠ h → adj0 z h = true → pre h ≤ pre z → post z ≤ post h → h = 1 := by
        decide
      exact this h z hzh hz_adj hz_int.1 hz_int.2
    · rintro rfl
      exact ⟨4, by decide, by decide, D₀.interval_subset_iff.mp (by decide)⟩
  have h4_in : (4 : Fin 7) ∈ naturalLoop G₀ D₀ 1 :=
    mem_naturalLoop_of_backEdge (by decide) (by decide) (D₀.interval_subset_iff.mp (by decide))
  have h3_in : (3 : Fin 7) ∈ naturalLoop G₀ D₀ 1 :=
    mem_naturalLoop_of_adj_ne (by decide) h4_in (by decide) (by decide)
  have h2_in : (2 : Fin 7) ∈ naturalLoop G₀ D₀ 1 :=
    mem_naturalLoop_of_adj_ne (by decide) h3_in (by decide) (by decide)
  have h5_in : (5 : Fin 7) ∈ naturalLoop G₀ D₀ 1 :=
    mem_naturalLoop_of_adj_ne (by decide) h3_in (by decide) (by decide)
  have h6_in : (6 : Fin 7) ∈ naturalLoop G₀ D₀ 1 :=
    mem_naturalLoop_of_adj_ne (by decide) h5_in (by decide) (by decide)
  have h0_not : (0 : Fin 7) ∉ naturalLoop G₀ D₀ 1 := fun hm => by
    have hi := D₀.interval_subset_iff.mpr (isTreeAncestor_of_mem_naturalLoop hred₀ hm)
    revert hi; decide
  have hval₀ : IsValidLNF G₀ D₀ state₀ := by
    rw [isValidLNF_iff]
    refine ⟨fun v => ?_, fun v => ?_⟩
    · fin_cases v <;> dsimp only
      · exact (canonicalLoopType_eq_nonHeader_iff.mpr
          ⟨fun hb => by have h := (hback_iff 0).mp hb; revert h; decide, by decide⟩).symm
      · exact (canonicalLoopType_eq_reducible_iff.mpr ((hback_iff 1).mpr rfl)).symm
      · exact (canonicalLoopType_eq_nonHeader_iff.mpr
          ⟨fun hb => by have h := (hback_iff 2).mp hb; revert h; decide, by decide⟩).symm
      · exact (canonicalLoopType_eq_nonHeader_iff.mpr
          ⟨fun hb => by have h := (hback_iff 3).mp hb; revert h; decide, by decide⟩).symm
      · exact (canonicalLoopType_eq_nonHeader_iff.mpr
          ⟨fun hb => by have h := (hback_iff 4).mp hb; revert h; decide, by decide⟩).symm
      · exact (canonicalLoopType_eq_nonHeader_iff.mpr
          ⟨fun hb => by have h := (hback_iff 5).mp hb; revert h; decide, by decide⟩).symm
      · exact (canonicalLoopType_eq_nonHeader_iff.mpr
          ⟨fun hb => by have h := (hback_iff 6).mp hb; revert h; decide, by decide⟩).symm
    · have honly : ∀ g : Fin 7, ∀ u : Fin 7, u ∈ naturalLoop G₀ D₀ g → g = 1 :=
        fun g _ hm => (hback_iff g).mp (hasBackEdge_of_mem_naturalLoop hm)
      fin_cases v <;> dsimp only
      · change IsImmLoopHeader G₀ D₀ 0 none; rw [isImmLoopHeader_none_iff]
        intro g _ hm; rw [honly g 0 hm] at hm; exact h0_not hm
      · change IsImmLoopHeader G₀ D₀ 1 none; rw [isImmLoopHeader_none_iff]
        intro g hne hm; exact hne (honly g 1 hm)
      · change IsImmLoopHeader G₀ D₀ 2 (some 1); rw [isImmLoopHeader_some_iff]
        exact ⟨by decide, h2_in, fun g _ hm => by rw [honly g 2 hm]⟩
      · change IsImmLoopHeader G₀ D₀ 3 (some 1); rw [isImmLoopHeader_some_iff]
        exact ⟨by decide, h3_in, fun g _ hm => by rw [honly g 3 hm]⟩
      · change IsImmLoopHeader G₀ D₀ 4 (some 1); rw [isImmLoopHeader_some_iff]
        exact ⟨by decide, h4_in, fun g _ hm => by rw [honly g 4 hm]⟩
      · change IsImmLoopHeader G₀ D₀ 5 (some 1); rw [isImmLoopHeader_some_iff]
        exact ⟨by decide, h5_in, fun g _ hm => by rw [honly g 5 hm]⟩
      · change IsImmLoopHeader G₀ D₀ 6 (some 1); rw [isImmLoopHeader_some_iff]
        exact ⟨by decide, h6_in, fun g _ hm => by rw [honly g 6 hm]⟩
  have hG₁ : IsFlowGraph (deleteEdge G₀ 5 3) 0 :=
    isFlowGraph_of_dfsTree (dfsTreeOfDeleteNonTree D₀ hnt)
  have hval' : IsValidLNF (deleteEdge G₀ 5 3) (dfsTreeOfDeleteNonTree D₀ hnt) state' := by
    refine removeEdgeLNF_correct_nonTree hG₀ hred₀ (by decide) hG₁ D₀ hnt hval₀ preds₁ ?_
      isAnc ?_ isFwd ?_ isBackCross ?_
    · intro v w
      change w ∈ preds₁ v ↔ adj0 w v = true ∧ ¬ (w = 5 ∧ v = 3)
      revert v w; decide
    · intro a b; rw [← D₀.interval_subset_iff]; simp only [isAnc, decide_eq_true_eq]; exact Iff.rfl
    · intro a b
      have h1 : IsTreeAncestor D₀.tree a b ∧ a ≠ b ↔ pre a < pre b ∧ post b < post a := by
        constructor
        · rintro ⟨ha, hne⟩; exact D₀.strict_interval_iff.mpr ⟨hne, ha⟩
        · intro hlt; exact ⟨D₀.interval_subset_iff.mp ⟨le_of_lt hlt.1, le_of_lt hlt.2⟩,
            fun hEq => by subst hEq; omega⟩
      rw [h1]; simp [isFwd]
    · intro a b
      rw [D₀.isBackCross_iff_interval]
      simp only [isBackCross, decide_eq_true_eq]
      exact Iff.rfl
  refine ⟨D₀, hnt, hG₀, hred₀, hval₀, hval', ?_, ?_, rfl, rfl, rfl⟩
  · intro ha; have hi := D₀.interval_subset_iff.mpr ha; revert hi; decide
  · intro ha; have hi := D₀.interval_subset_iff.mpr ha; revert hi; decide

/-- Case-1 discrepancy witness for **Section 6** (`main.tex:666–667` of `arXiv:2604.13664`,
"header-to-header dominance reduces to ancestry in the loop forest"): on the 5-vertex reducible
flow graph with sequential loops `0 → 1 ↔ 2` and `1 → 3 ↔ 4`, both `1` and `3` are reducible loop
headers and `Dominates G 0 1 3`, yet `¬ IsLoopAncestor state 1 3`. -/
theorem sequential_loops_dominance_not_loopAncestor :
    let adj : Fin 5 → Fin 5 → Bool := fun a b =>
      (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 1) ||
      (a == 1 && b == 3) || (a == 3 && b == 4) || (a == 4 && b == 3)
    let G : Digraph (Fin 5) := { Adj a b := adj a b = true }
    let state : LNFState (Fin 5) :=
      { loopTypes := fun v => if v == 1 || v == 3 then .reducible else .nonHeader
        loopHeaders := fun v => match v with | 2 => some 1 | 4 => some 3 | _ => none }
    ∃ D : DFSTree G 0,
      IsFlowGraph G 0 ∧ IsReducible G 0 ∧ IsValidLNF G D state ∧
      state.loopTypes 1 = .reducible ∧ state.loopTypes 3 = .reducible ∧
      Dominates G 0 1 3 ∧ ¬ IsLoopAncestor state 1 3 := by
  intro adj G state
  let parent : Fin 5 → Option (Fin 5) := fun v =>
    match v with | 0 => none | 1 => some 0 | 2 => some 1 | 3 => some 1 | 4 => some 3
  let pre : Fin 5 → ℕ := fun v =>
    match v with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 5
  let post : Fin 5 → ℕ := fun v =>
    match v with | 0 => 9 | 1 => 8 | 2 => 3 | 3 => 7 | 4 => 6
  let D : DFSTree G 0 := mkFinDFSTree adj parent pre post
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hG : IsFlowGraph G 0 := isFlowGraph_of_dfsTree D
  have hdom12 : Dominates G 0 1 2 := by
    refine dominates_of_closed_avoiding {0} rfl (by decide) ?_
    intro a ha b hab hne; subst ha
    fin_cases b <;> first | exact absurd rfl hne | (exfalso; revert hab; decide)
  have hdom13 : Dominates G 0 1 3 := by
    refine dominates_of_closed_avoiding {0} rfl (by decide) ?_
    intro a ha b hab hne; subst ha
    fin_cases b <;> first | exact absurd rfl hne | (exfalso; revert hab; decide)
  have hdom34 : Dominates G 0 3 4 := by
    refine dominates_of_closed_avoiding {0, 1, 2} (by decide) (by decide) ?_
    intro a ha b hab hne
    rcases ha with rfl | rfl | rfl <;>
      fin_cases b <;> first | exact absurd rfl hne | decide | (exfalso; revert hab; decide)
  have hred : IsReducible G 0 := by
    refine isReducible_of_nat_level (fun v : Fin 5 => v.val) ?_
    intro a b hab
    by_cases h21 : a = 2 ∧ b = 1
    · rcases h21 with ⟨rfl, rfl⟩; exact Or.inr hdom12
    · by_cases h43 : a = 4 ∧ b = 3
      · rcases h43 with ⟨rfl, rfl⟩; exact Or.inr hdom34
      · left
        have : ∀ a b : Fin 5, adj a b = true → ¬ (a = 2 ∧ b = 1) → ¬ (a = 4 ∧ b = 3) →
            a.val < b.val := by decide
        exact this a b hab h21 h43
  have hback_iff : ∀ h : Fin 5, HasBackEdge G D h ↔ h = 1 ∨ h = 3 := by
    intro h; rw [hasBackEdge_iff]
    constructor
    · rintro ⟨z, hzh, hz_adj, hz_anc⟩
      have hz_int := D.interval_subset_iff.mpr hz_anc
      have : ∀ h z : Fin 5, z ≠ h → adj z h = true → pre h ≤ pre z → post z ≤ post h →
          h = 1 ∨ h = 3 := by decide
      exact this h z hzh hz_adj hz_int.1 hz_int.2
    · rintro (rfl | rfl)
      · exact ⟨2, by decide, by decide, D.interval_subset_iff.mp (by decide)⟩
      · exact ⟨4, by decide, by decide, D.interval_subset_iff.mp (by decide)⟩
  have h2_in1 : (2 : Fin 5) ∈ naturalLoop G D 1 :=
    mem_naturalLoop_of_backEdge (by decide) (by decide) (D.interval_subset_iff.mp (by decide))
  have h4_in3 : (4 : Fin 5) ∈ naturalLoop G D 3 :=
    mem_naturalLoop_of_backEdge (by decide) (by decide) (D.interval_subset_iff.mp (by decide))
  have h3_not1 : (3 : Fin 5) ∉ naturalLoop G D 1 := by
    refine not_mem_naturalLoop_of_closed D {3, 4} (by decide) (by decide) ?_ ?_
    · intro a ha b hab _
      rcases ha with rfl | rfl <;> fin_cases b <;> first | decide | (exfalso; revert hab; decide)
    · intro z hz _ hza _; rcases hz with rfl | rfl <;> (revert hza; decide)
  have h4_not1 : (4 : Fin 5) ∉ naturalLoop G D 1 := by
    refine not_mem_naturalLoop_of_closed D {3, 4} (by decide) (by decide) ?_ ?_
    · intro a ha b hab _
      rcases ha with rfl | rfl <;> fin_cases b <;> first | decide | (exfalso; revert hab; decide)
    · intro z hz _ hza _; rcases hz with rfl | rfl <;> (revert hza; decide)
  have hnot_anc : ∀ g v : Fin 5, ¬ (pre g ≤ pre v ∧ post v ≤ post g) →
      v ∉ naturalLoop G D g := fun g v hna hm =>
    hna (D.interval_subset_iff.mpr (isTreeAncestor_of_mem_naturalLoop hred hm))
  have hval : IsValidLNF G D state := by
    rw [isValidLNF_iff]
    refine ⟨fun v => ?_, fun v => ?_⟩
    · fin_cases v <;> dsimp only
      · exact (canonicalLoopType_eq_nonHeader_iff.mpr
          ⟨fun hb => by rcases (hback_iff 0).mp hb with h | h <;> (revert h; decide),
            by decide⟩).symm
      · exact (canonicalLoopType_eq_reducible_iff.mpr ((hback_iff 1).mpr (Or.inl rfl))).symm
      · exact (canonicalLoopType_eq_nonHeader_iff.mpr
          ⟨fun hb => by rcases (hback_iff 2).mp hb with h | h <;> (revert h; decide),
            by decide⟩).symm
      · exact (canonicalLoopType_eq_reducible_iff.mpr ((hback_iff 3).mpr (Or.inr rfl))).symm
      · exact (canonicalLoopType_eq_nonHeader_iff.mpr
          ⟨fun hb => by rcases (hback_iff 4).mp hb with h | h <;> (revert h; decide),
            by decide⟩).symm
    · have honly : ∀ g u : Fin 5, u ∈ naturalLoop G D g → g = 1 ∨ g = 3 :=
        fun g _ hm => (hback_iff g).mp (hasBackEdge_of_mem_naturalLoop hm)
      fin_cases v <;> dsimp only
      · change IsImmLoopHeader G D 0 none; rw [isImmLoopHeader_none_iff]; intro g _ hm
        rcases honly g 0 hm with rfl | rfl
        · exact hnot_anc 1 0 (by decide) hm
        · exact hnot_anc 3 0 (by decide) hm
      · change IsImmLoopHeader G D 1 none; rw [isImmLoopHeader_none_iff]; intro g hne hm
        rcases honly g 1 hm with rfl | rfl
        · exact hne rfl
        · exact hnot_anc 3 1 (by decide) hm
      · change IsImmLoopHeader G D 2 (some 1); rw [isImmLoopHeader_some_iff]
        refine ⟨by decide, h2_in1, fun g _ hm => ?_⟩
        rcases honly g 2 hm with rfl | rfl
        · exact Set.Subset.rfl
        · exact absurd hm (hnot_anc 3 2 (by decide))
      · change IsImmLoopHeader G D 3 none; rw [isImmLoopHeader_none_iff]; intro g hne hm
        rcases honly g 3 hm with rfl | rfl
        · exact h3_not1 hm
        · exact hne rfl
      · change IsImmLoopHeader G D 4 (some 3); rw [isImmLoopHeader_some_iff]
        refine ⟨by decide, h4_in3, fun g _ hm => ?_⟩
        rcases honly g 4 hm with rfl | rfl
        · exact absurd hm h4_not1
        · exact Set.Subset.rfl
  refine ⟨D, hG, hred, hval, rfl, rfl, hdom13, fun hanc => ?_⟩
  rcases (isLoopAncestor_iff.mp hanc).cases_tail with hEq | ⟨p, _, hp⟩
  · revert hEq; decide
  · change none = some p at hp; cases hp

/-- Second Case-1 discrepancy witness for **Section 6** (`main.tex:666–667` of `arXiv:2604.13664`):
even when two reducible loop headers `2` and `4` satisfy BOTH `Dominates G 0 2 4` AND mutual
reachability `Relation.ReflTransGen G.Adj 4 2` (through an enclosing outer loop `1`), they can be
sibling inner loops with `¬ IsLoopAncestor state 2 4`. This shows the dominated-region restriction
in `header_dominates_iff_loopAncestor_in_domRegion` is sharp. -/
theorem sibling_nested_loops_dominance_not_loopAncestor :
    let adj : Fin 6 → Fin 6 → Bool := fun a b =>
      (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) || (a == 3 && b == 2) ||
      (a == 2 && b == 4) || (a == 4 && b == 5) || (a == 5 && b == 4) || (a == 5 && b == 1)
    let G : Digraph (Fin 6) := { Adj a b := adj a b = true }
    let state : LNFState (Fin 6) :=
      { loopTypes := fun v => if v == 1 || v == 2 || v == 4 then .reducible else .nonHeader
        loopHeaders := fun v =>
          match v with | 2 => some 1 | 3 => some 2 | 4 => some 1 | 5 => some 4 | _ => none }
    ∃ D : DFSTree G 0,
      IsFlowGraph G 0 ∧ IsReducible G 0 ∧ IsValidLNF G D state ∧
      state.loopTypes 2 = .reducible ∧ state.loopTypes 4 = .reducible ∧
      Dominates G 0 2 4 ∧ Relation.ReflTransGen G.Adj 4 2 ∧
      ¬ IsLoopAncestor state 2 4 := by
  intro adj G state
  let parent : Fin 6 → Option (Fin 6) := fun v =>
    match v with
    | 0 => none | 1 => some 0 | 2 => some 1 | 3 => some 2 | 4 => some 2 | 5 => some 4
  let pre : Fin 6 → ℕ := fun v =>
    match v with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 6
  let post : Fin 6 → ℕ := fun v =>
    match v with | 0 => 11 | 1 => 10 | 2 => 9 | 3 => 4 | 4 => 8 | 5 => 7
  let D : DFSTree G 0 := mkFinDFSTree adj parent pre post
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hG : IsFlowGraph G 0 := isFlowGraph_of_dfsTree D
  have hdom15 : Dominates G 0 1 5 := by
    refine dominates_of_closed_avoiding {0} rfl (by decide) ?_
    intro a ha b hab hne; subst ha
    fin_cases b <;> first | exact absurd rfl hne | (exfalso; revert hab; decide)
  have hdom23 : Dominates G 0 2 3 := by
    refine dominates_of_closed_avoiding {0, 1} (by decide) (by decide) ?_
    intro a ha b hab hne
    rcases ha with rfl | rfl <;>
      fin_cases b <;> first | exact absurd rfl hne | decide | (exfalso; revert hab; decide)
  have hdom24 : Dominates G 0 2 4 := by
    refine dominates_of_closed_avoiding {0, 1} (by decide) (by decide) ?_
    intro a ha b hab hne
    rcases ha with rfl | rfl <;>
      fin_cases b <;> first | exact absurd rfl hne | decide | (exfalso; revert hab; decide)
  have hdom45 : Dominates G 0 4 5 := by
    refine dominates_of_closed_avoiding {0, 1, 2, 3} (by decide) (by decide) ?_
    intro a ha b hab hne
    rcases ha with rfl | rfl | rfl | rfl <;>
      fin_cases b <;> first | exact absurd rfl hne | decide | (exfalso; revert hab; decide)
  have hred : IsReducible G 0 := by
    refine isReducible_of_nat_level (fun v : Fin 6 => v.val) ?_
    intro a b hab
    by_cases h51 : a = 5 ∧ b = 1
    · rcases h51 with ⟨rfl, rfl⟩; exact Or.inr hdom15
    · by_cases h32 : a = 3 ∧ b = 2
      · rcases h32 with ⟨rfl, rfl⟩; exact Or.inr hdom23
      · by_cases h54 : a = 5 ∧ b = 4
        · rcases h54 with ⟨rfl, rfl⟩; exact Or.inr hdom45
        · left
          have : ∀ a b : Fin 6, adj a b = true → ¬ (a = 5 ∧ b = 1) → ¬ (a = 3 ∧ b = 2) →
              ¬ (a = 5 ∧ b = 4) → a.val < b.val := by decide
          exact this a b hab h51 h32 h54
  have hback_iff : ∀ h : Fin 6, HasBackEdge G D h ↔ h = 1 ∨ h = 2 ∨ h = 4 := by
    intro h; rw [hasBackEdge_iff]
    constructor
    · rintro ⟨z, hzh, hz_adj, hz_anc⟩
      have hz_int := D.interval_subset_iff.mpr hz_anc
      have : ∀ h z : Fin 6, z ≠ h → adj z h = true → pre h ≤ pre z → post z ≤ post h →
          h = 1 ∨ h = 2 ∨ h = 4 := by decide
      exact this h z hzh hz_adj hz_int.1 hz_int.2
    · rintro (rfl | rfl | rfl)
      · exact ⟨5, by decide, by decide, D.interval_subset_iff.mp (by decide)⟩
      · exact ⟨3, by decide, by decide, D.interval_subset_iff.mp (by decide)⟩
      · exact ⟨5, by decide, by decide, D.interval_subset_iff.mp (by decide)⟩
  have h5_in1 : (5 : Fin 6) ∈ naturalLoop G D 1 :=
    mem_naturalLoop_of_backEdge (by decide) (by decide) (D.interval_subset_iff.mp (by decide))
  have h4_in1 : (4 : Fin 6) ∈ naturalLoop G D 1 :=
    mem_naturalLoop_of_adj_ne (by decide) h5_in1 (by decide) (by decide)
  have h2_in1 : (2 : Fin 6) ∈ naturalLoop G D 1 :=
    mem_naturalLoop_of_adj_ne (by decide) h4_in1 (by decide) (by decide)
  have h3_in1 : (3 : Fin 6) ∈ naturalLoop G D 1 :=
    mem_naturalLoop_of_adj_ne (by decide) h2_in1 (by decide) (by decide)
  have h3_in2 : (3 : Fin 6) ∈ naturalLoop G D 2 :=
    mem_naturalLoop_of_backEdge (by decide) (by decide) (D.interval_subset_iff.mp (by decide))
  have h5_in4 : (5 : Fin 6) ∈ naturalLoop G D 4 :=
    mem_naturalLoop_of_backEdge (by decide) (by decide) (D.interval_subset_iff.mp (by decide))
  have h4_not2 : (4 : Fin 6) ∉ naturalLoop G D 2 := by
    refine not_mem_naturalLoop_of_closed D {0, 1, 4, 5} (by decide) (by decide) ?_ ?_
    · intro a ha b hab hne
      rcases ha with rfl | rfl | rfl | rfl <;>
        fin_cases b <;> first | exact absurd rfl hne | decide | (exfalso; revert hab; decide)
    · intro z hz _ hza hanc
      have hi := D.interval_subset_iff.mpr hanc
      rcases hz with rfl | rfl | rfl | rfl <;> first | (revert hza; decide) | (revert hi; decide)
  have h5_not2 : (5 : Fin 6) ∉ naturalLoop G D 2 := by
    refine not_mem_naturalLoop_of_closed D {0, 1, 4, 5} (by decide) (by decide) ?_ ?_
    · intro a ha b hab hne
      rcases ha with rfl | rfl | rfl | rfl <;>
        fin_cases b <;> first | exact absurd rfl hne | decide | (exfalso; revert hab; decide)
    · intro z hz _ hza hanc
      have hi := D.interval_subset_iff.mpr hanc
      rcases hz with rfl | rfl | rfl | rfl <;> first | (revert hza; decide) | (revert hi; decide)
  have hnot_anc : ∀ g v : Fin 6, ¬ (pre g ≤ pre v ∧ post v ≤ post g) →
      v ∉ naturalLoop G D g := fun g v hna hm =>
    hna (D.interval_subset_iff.mpr (isTreeAncestor_of_mem_naturalLoop hred hm))
  have hsub21 : naturalLoop G D 2 ⊆ naturalLoop G D 1 := by
    intro u hu
    fin_cases u
    · exact absurd hu (hnot_anc 2 0 (by decide))
    · exact absurd hu (hnot_anc 2 1 (by decide))
    · exact h2_in1
    · exact h3_in1
    · exact absurd hu h4_not2
    · exact absurd hu h5_not2
  have hsub41 : naturalLoop G D 4 ⊆ naturalLoop G D 1 := by
    intro u hu
    fin_cases u
    · exact absurd hu (hnot_anc 4 0 (by decide))
    · exact absurd hu (hnot_anc 4 1 (by decide))
    · exact absurd hu (hnot_anc 4 2 (by decide))
    · exact absurd hu (hnot_anc 4 3 (by decide))
    · exact h4_in1
    · exact h5_in1
  have hval : IsValidLNF G D state := by
    rw [isValidLNF_iff]
    refine ⟨fun v => ?_, fun v => ?_⟩
    · fin_cases v <;> dsimp only
      · exact (canonicalLoopType_eq_nonHeader_iff.mpr
          ⟨fun hb => by rcases (hback_iff 0).mp hb with h | h | h <;> (revert h; decide),
            by decide⟩).symm
      · exact (canonicalLoopType_eq_reducible_iff.mpr ((hback_iff 1).mpr (Or.inl rfl))).symm
      · exact (canonicalLoopType_eq_reducible_iff.mpr
          ((hback_iff 2).mpr (Or.inr (Or.inl rfl)))).symm
      · exact (canonicalLoopType_eq_nonHeader_iff.mpr
          ⟨fun hb => by rcases (hback_iff 3).mp hb with h | h | h <;> (revert h; decide),
            by decide⟩).symm
      · exact (canonicalLoopType_eq_reducible_iff.mpr
          ((hback_iff 4).mpr (Or.inr (Or.inr rfl)))).symm
      · exact (canonicalLoopType_eq_nonHeader_iff.mpr
          ⟨fun hb => by rcases (hback_iff 5).mp hb with h | h | h <;> (revert h; decide),
            by decide⟩).symm
    · have honly : ∀ g u : Fin 6, u ∈ naturalLoop G D g → g = 1 ∨ g = 2 ∨ g = 4 :=
        fun g _ hm => (hback_iff g).mp (hasBackEdge_of_mem_naturalLoop hm)
      fin_cases v <;> dsimp only
      · change IsImmLoopHeader G D 0 none; rw [isImmLoopHeader_none_iff]; intro g _ hm
        rcases honly g 0 hm with rfl | rfl | rfl <;> exact hnot_anc _ 0 (by decide) hm
      · change IsImmLoopHeader G D 1 none; rw [isImmLoopHeader_none_iff]; intro g hne hm
        rcases honly g 1 hm with rfl | rfl | rfl
        · exact hne rfl
        · exact hnot_anc 2 1 (by decide) hm
        · exact hnot_anc 4 1 (by decide) hm
      · change IsImmLoopHeader G D 2 (some 1); rw [isImmLoopHeader_some_iff]
        refine ⟨by decide, h2_in1, fun g hne hm => ?_⟩
        rcases honly g 2 hm with rfl | rfl | rfl
        · exact Set.Subset.rfl
        · exact absurd rfl hne
        · exact absurd hm (hnot_anc 4 2 (by decide))
      · change IsImmLoopHeader G D 3 (some 2); rw [isImmLoopHeader_some_iff]
        refine ⟨by decide, h3_in2, fun g _ hm => ?_⟩
        rcases honly g 3 hm with rfl | rfl | rfl
        · exact hsub21
        · exact Set.Subset.rfl
        · exact absurd hm (hnot_anc 4 3 (by decide))
      · change IsImmLoopHeader G D 4 (some 1); rw [isImmLoopHeader_some_iff]
        refine ⟨by decide, h4_in1, fun g hne hm => ?_⟩
        rcases honly g 4 hm with rfl | rfl | rfl
        · exact Set.Subset.rfl
        · exact absurd hm h4_not2
        · exact absurd rfl hne
      · change IsImmLoopHeader G D 5 (some 4); rw [isImmLoopHeader_some_iff]
        refine ⟨by decide, h5_in4, fun g _ hm => ?_⟩
        rcases honly g 5 hm with rfl | rfl | rfl
        · exact hsub41
        · exact absurd hm h5_not2
        · exact Set.Subset.rfl
  have hreach42 : Relation.ReflTransGen G.Adj 4 2 :=
    ((Relation.ReflTransGen.single (by decide : G.Adj 4 5)).tail (by decide : G.Adj 5 1)).tail
      (by decide : G.Adj 1 2)
  refine ⟨D, hG, hred, hval, rfl, rfl, hdom24, hreach42, fun hanc => ?_⟩
  rcases (isLoopAncestor_iff.mp hanc).cases_tail with hEq | ⟨p, h2p, hp4⟩
  · revert hEq; decide
  · have hp1 : p = 1 := Option.some.inj (by simpa [state] using hp4.symm)
    subst hp1
    rcases h2p.cases_tail with hEq2 | ⟨q, _, hq1⟩
    · revert hEq2; decide
    · change none = some q at hq1; cases hq1

/-- **Joint non-vacuity witness**: on a concrete 6-vertex depth-2 nested reducible CFG `G₀`
(outer loop `1 = {1, 2, 3, 4, 5}`, inner loop `2 = {2, 3, 4}`), all hypotheses of our incremental
(`addEdgeLNF_correct_nonForwardCross`, `addEdgeLNFWork_eq`), irreducibility detection, and
decremental (`removeEdgeLNF_correct_nonTree`) theorems are jointly satisfied:
1. Inserting back edge `(5, 2)` is reducible and expands inner loop `2` to absorb `5` in `(2, 1)`
   work (`1` changed vertex with `1` predecessor);
2. Inserting forward edge `(1, 3)` creates a side entry into inner loop `2`, rejected by
   `addEdgeLNF = none`, certifying `¬ IsReducible (insertEdge G₀ 1 3) 0`;
3. Deleting back edge `(4, 2)` dissolves inner loop `2` while preserving outer loop `1`,
   downgrading `loopTypes 2` to `.nonHeader`, promoting `loopHeaders 3` from `some 2` to `some 1`,
   and evicting `4` (`loopHeaders 4 = none`) since `4` can no longer reach `1`. -/
theorem nonvacuity_nested_reducible_cfg :
    let adj0 : Fin 6 → Fin 6 → Bool := fun a b =>
      (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) || (a == 3 && b == 4) ||
      (a == 4 && b == 2) || (a == 3 && b == 5) || (a == 5 && b == 1)
    let G₀ : Digraph (Fin 6) := { Adj a b := adj0 a b = true }
    let pre : Fin 6 → ℕ := fun v =>
      match v with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6
    let post : Fin 6 → ℕ := fun v =>
      match v with | 0 => 11 | 1 => 10 | 2 => 9 | 3 => 8 | 4 => 5 | 5 => 7
    let state₀ : LNFState (Fin 6) :=
      { loopTypes := fun v => if v == 1 || v == 2 then .reducible else .nonHeader
        loopHeaders := fun v =>
          match v with | 2 => some 1 | 3 => some 2 | 4 => some 2 | 5 => some 1 | _ => none }
    let isAnc : Fin 6 → Fin 6 → Bool := fun a b => decide (pre a ≤ pre b ∧ post b ≤ post a)
    let isFwd : Fin 6 → Fin 6 → Bool := fun a b => decide (pre a < pre b ∧ post b < post a)
    let isBackCross : Fin 6 → Fin 6 → Bool := fun a b => decide (post b < pre a)
    let preds_inc : Fin 6 → List (Fin 6) := fun v =>
      match v with | 0 => [] | 1 => [0, 5] | 2 => [1, 4, 5] | 3 => [2] | 4 => [3] | 5 => [3]
    let preds_irr : Fin 6 → List (Fin 6) := fun v =>
      match v with | 0 => [] | 1 => [0, 5] | 2 => [1, 4] | 3 => [1, 2] | 4 => [3] | 5 => [3]
    let preds_dec : Fin 6 → List (Fin 6) := fun v =>
      match v with | 0 => [] | 1 => [0, 5] | 2 => [1] | 3 => [2] | 4 => [3] | 5 => [3]
    ∃ (D₀ : DFSTree G₀ 0) (hnfc_inc : D₀.classifyEdge 5 2 ≠ .forwardCross)
      (hnt_dec : ¬ D₀.tree.Adj 4 2) (st_inc : LNFState (Fin 6)),
      IsFlowGraph G₀ 0 ∧ IsReducible G₀ 0 ∧ IsValidLNF G₀ D₀ state₀ ∧
      state₀.loopHeaders 3 = some 2 ∧ state₀.loopHeaders 2 = some 1 ∧
      addEdgeLNF preds_inc isAnc isAnc false [] state₀ 5 2 = some st_inc ∧
      IsReducible (insertEdge G₀ 5 2) 0 ∧
      IsValidLNF (insertEdge G₀ 5 2) (dfsTreeOfInsertNonForwardCross D₀ hnfc_inc) st_inc ∧
      st_inc.loopHeaders 5 = some 2 ∧
      addEdgeLNFWork preds_inc isAnc isAnc false [] state₀ 5 2 = (2, 1) ∧
      addEdgeLNF preds_irr isAnc isAnc false [] state₀ 1 3 = none ∧
      ¬ IsReducible (insertEdge G₀ 1 3) 0 ∧
      IsValidLNF (deleteEdge G₀ 4 2) (dfsTreeOfDeleteNonTree D₀ hnt_dec)
        (removeEdgeLNF preds_dec isAnc isFwd isBackCross state₀ 4 2) ∧
      (removeEdgeLNF preds_dec isAnc isFwd isBackCross state₀ 4 2).loopTypes 2 = .nonHeader ∧
      (removeEdgeLNF preds_dec isAnc isFwd isBackCross state₀ 4 2).loopTypes 1 = .reducible ∧
      (removeEdgeLNF preds_dec isAnc isFwd isBackCross state₀ 4 2).loopHeaders 3 = some 1 ∧
      (removeEdgeLNF preds_dec isAnc isFwd isBackCross state₀ 4 2).loopHeaders 4 = none := by
  intro adj0 G₀ pre post state₀ isAnc isFwd isBackCross preds_inc preds_irr preds_dec
  let parent : Fin 6 → Option (Fin 6) := fun v =>
    match v with
    | 0 => none | 1 => some 0 | 2 => some 1 | 3 => some 2 | 4 => some 3 | 5 => some 3
  let D₀ : DFSTree G₀ 0 := mkFinDFSTree adj0 parent pre post
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hG₀ : IsFlowGraph G₀ 0 := isFlowGraph_of_dfsTree D₀
  have hdom15 : Dominates G₀ 0 1 5 := by
    refine dominates_of_closed_avoiding {0} rfl (by decide) ?_
    intro a ha b hab hne; subst ha
    fin_cases b <;> first | exact absurd rfl hne | (exfalso; revert hab; decide)
  have hdom24 : Dominates G₀ 0 2 4 := by
    refine dominates_of_closed_avoiding {0, 1} (by decide) (by decide) ?_
    intro a ha b hab hne
    rcases ha with rfl | rfl <;>
      fin_cases b <;> first | exact absurd rfl hne | decide | (exfalso; revert hab; decide)
  have hred₀ : IsReducible G₀ 0 := by
    refine isReducible_of_nat_level (fun v : Fin 6 => v.val) ?_
    intro a b hab
    by_cases h51 : a = 5 ∧ b = 1
    · rcases h51 with ⟨rfl, rfl⟩; exact Or.inr hdom15
    · by_cases h42 : a = 4 ∧ b = 2
      · rcases h42 with ⟨rfl, rfl⟩; exact Or.inr hdom24
      · left
        have : ∀ a b : Fin 6, adj0 a b = true → ¬ (a = 5 ∧ b = 1) → ¬ (a = 4 ∧ b = 2) →
            a.val < b.val := by decide
        exact this a b hab h51 h42
  have hback_iff : ∀ h : Fin 6, HasBackEdge G₀ D₀ h ↔ h = 1 ∨ h = 2 := by
    intro h; rw [hasBackEdge_iff]
    constructor
    · rintro ⟨z, hzh, hz_adj, hz_anc⟩
      have hz_int := D₀.interval_subset_iff.mpr hz_anc
      have : ∀ h z : Fin 6, z ≠ h → adj0 z h = true → pre h ≤ pre z → post z ≤ post h →
          h = 1 ∨ h = 2 := by decide
      exact this h z hzh hz_adj hz_int.1 hz_int.2
    · rintro (rfl | rfl)
      · exact ⟨5, by decide, by decide, D₀.interval_subset_iff.mp (by decide)⟩
      · exact ⟨4, by decide, by decide, D₀.interval_subset_iff.mp (by decide)⟩
  have h5_in1 : (5 : Fin 6) ∈ naturalLoop G₀ D₀ 1 :=
    mem_naturalLoop_of_backEdge (by decide) (by decide) (D₀.interval_subset_iff.mp (by decide))
  have h3_in1 : (3 : Fin 6) ∈ naturalLoop G₀ D₀ 1 :=
    mem_naturalLoop_of_adj_ne (by decide) h5_in1 (by decide) (by decide)
  have h2_in1 : (2 : Fin 6) ∈ naturalLoop G₀ D₀ 1 :=
    mem_naturalLoop_of_adj_ne (by decide) h3_in1 (by decide) (by decide)
  have h4_in1 : (4 : Fin 6) ∈ naturalLoop G₀ D₀ 1 :=
    mem_naturalLoop_of_adj_ne (by decide) h2_in1 (by decide) (by decide)
  have h4_in2 : (4 : Fin 6) ∈ naturalLoop G₀ D₀ 2 :=
    mem_naturalLoop_of_backEdge (by decide) (by decide) (D₀.interval_subset_iff.mp (by decide))
  have h3_in2 : (3 : Fin 6) ∈ naturalLoop G₀ D₀ 2 :=
    mem_naturalLoop_of_adj_ne (by decide) h4_in2 (by decide) (by decide)
  have h5_not2 : (5 : Fin 6) ∉ naturalLoop G₀ D₀ 2 := by
    refine not_mem_naturalLoop_of_closed D₀ {0, 1, 5} (by decide) (by decide) ?_ ?_
    · intro a ha b hab hne
      rcases ha with rfl | rfl | rfl <;>
        fin_cases b <;> first | exact absurd rfl hne | decide | (exfalso; revert hab; decide)
    · intro z hz _ hza hanc
      have hi := D₀.interval_subset_iff.mpr hanc
      rcases hz with rfl | rfl | rfl <;> first | (revert hza; decide) | (revert hi; decide)
  have hnot_anc : ∀ g v : Fin 6, ¬ (pre g ≤ pre v ∧ post v ≤ post g) →
      v ∉ naturalLoop G₀ D₀ g := fun g v hna hm =>
    hna (D₀.interval_subset_iff.mpr (isTreeAncestor_of_mem_naturalLoop hred₀ hm))
  have hsub21 : naturalLoop G₀ D₀ 2 ⊆ naturalLoop G₀ D₀ 1 := by
    intro u hu
    fin_cases u
    · exact absurd hu (hnot_anc 2 0 (by decide))
    · exact absurd hu (hnot_anc 2 1 (by decide))
    · exact h2_in1
    · exact h3_in1
    · exact h4_in1
    · exact absurd hu h5_not2
  have hval₀ : IsValidLNF G₀ D₀ state₀ := by
    rw [isValidLNF_iff]
    refine ⟨fun v => ?_, fun v => ?_⟩
    · fin_cases v <;> dsimp only
      · exact (canonicalLoopType_eq_nonHeader_iff.mpr
          ⟨fun hb => by rcases (hback_iff 0).mp hb with h | h <;> (revert h; decide),
            by decide⟩).symm
      · exact (canonicalLoopType_eq_reducible_iff.mpr ((hback_iff 1).mpr (Or.inl rfl))).symm
      · exact (canonicalLoopType_eq_reducible_iff.mpr ((hback_iff 2).mpr (Or.inr rfl))).symm
      · exact (canonicalLoopType_eq_nonHeader_iff.mpr
          ⟨fun hb => by rcases (hback_iff 3).mp hb with h | h <;> (revert h; decide),
            by decide⟩).symm
      · exact (canonicalLoopType_eq_nonHeader_iff.mpr
          ⟨fun hb => by rcases (hback_iff 4).mp hb with h | h <;> (revert h; decide),
            by decide⟩).symm
      · exact (canonicalLoopType_eq_nonHeader_iff.mpr
          ⟨fun hb => by rcases (hback_iff 5).mp hb with h | h <;> (revert h; decide),
            by decide⟩).symm
    · have honly : ∀ g u : Fin 6, u ∈ naturalLoop G₀ D₀ g → g = 1 ∨ g = 2 :=
        fun g _ hm => (hback_iff g).mp (hasBackEdge_of_mem_naturalLoop hm)
      fin_cases v <;> dsimp only
      · change IsImmLoopHeader G₀ D₀ 0 none; rw [isImmLoopHeader_none_iff]; intro g _ hm
        rcases honly g 0 hm with rfl | rfl <;> exact hnot_anc _ 0 (by decide) hm
      · change IsImmLoopHeader G₀ D₀ 1 none; rw [isImmLoopHeader_none_iff]; intro g hne hm
        rcases honly g 1 hm with rfl | rfl
        · exact hne rfl
        · exact hnot_anc 2 1 (by decide) hm
      · change IsImmLoopHeader G₀ D₀ 2 (some 1); rw [isImmLoopHeader_some_iff]
        refine ⟨by decide, h2_in1, fun g hne hm => ?_⟩
        rcases honly g 2 hm with rfl | rfl
        · exact Set.Subset.rfl
        · exact absurd rfl hne
      · change IsImmLoopHeader G₀ D₀ 3 (some 2); rw [isImmLoopHeader_some_iff]
        refine ⟨by decide, h3_in2, fun g _ hm => ?_⟩
        rcases honly g 3 hm with rfl | rfl
        · exact hsub21
        · exact Set.Subset.rfl
      · change IsImmLoopHeader G₀ D₀ 4 (some 2); rw [isImmLoopHeader_some_iff]
        refine ⟨by decide, h4_in2, fun g _ hm => ?_⟩
        rcases honly g 4 hm with rfl | rfl
        · exact hsub21
        · exact Set.Subset.rfl
      · change IsImmLoopHeader G₀ D₀ 5 (some 1); rw [isImmLoopHeader_some_iff]
        refine ⟨by decide, h5_in1, fun g _ hm => ?_⟩
        rcases honly g 5 hm with rfl | rfl
        · exact Set.Subset.rfl
        · exact absurd hm h5_not2
  have hisAnc : ∀ a b : Fin 6, isAnc a b = true ↔ IsTreeAncestor D₀.tree a b := by
    intro a b; rw [← D₀.interval_subset_iff]; simp only [isAnc, decide_eq_true_eq]; exact Iff.rfl
  have hnfc_inc : D₀.classifyEdge 5 2 ≠ .forwardCross := fun h => by
    have hi := D₀.isForwardCross_iff_interval.mp h; revert hi; decide
  have hnfc_irr : D₀.classifyEdge 1 3 ≠ .forwardCross := fun h => by
    have hi := D₀.isForwardCross_iff_interval.mp h; revert hi; decide
  have hnt_dec : ¬ D₀.tree.Adj 4 2 := by decide
  have hinc_spec := addEdgeLNF_correct_nonForwardCross hG₀ hred₀ D₀ hnfc_inc hval₀ preds_inc
    (by intro v w; change w ∈ preds_inc v ↔ adj0 w v = true ∨ w = 5 ∧ v = 2; revert v w; decide)
    isAnc hisAnc
  have hirr_spec := addEdgeLNF_correct_nonForwardCross hG₀ hred₀ D₀ hnfc_irr hval₀ preds_irr
    (by intro v w; change w ∈ preds_irr v ↔ adj0 w v = true ∨ w = 1 ∧ v = 3; revert v w; decide)
    isAnc hisAnc
  have hinc_eq : ∃ st_inc, addEdgeLNF preds_inc isAnc isAnc false [] state₀ 5 2 = some st_inc ∧
      st_inc.loopHeaders 5 = some 2 := ⟨_, rfl, rfl⟩
  obtain ⟨st_inc, hst_inc_eq, hst_inc_5⟩ := hinc_eq
  have hred_inc : IsReducible (insertEdge G₀ 5 2) 0 :=
    hinc_spec.1.mp (by rw [hst_inc_eq]; rfl)
  have hval_inc := hinc_spec.2 st_inc hst_inc_eq
  have hirr_none : addEdgeLNF preds_irr isAnc isAnc false [] state₀ 1 3 = none := rfl
  have hnred_irr : ¬ IsReducible (insertEdge G₀ 1 3) 0 := fun hr => by
    have hs := hirr_spec.1.mpr hr; rw [hirr_none] at hs; cases hs
  have hG_dec : IsFlowGraph (deleteEdge G₀ 4 2) 0 :=
    isFlowGraph_of_dfsTree (dfsTreeOfDeleteNonTree D₀ hnt_dec)
  have hval_dec := removeEdgeLNF_correct_nonTree hG₀ hred₀ (by decide) hG_dec D₀ hnt_dec hval₀
    preds_dec
    (by intro v w; change w ∈ preds_dec v ↔ adj0 w v = true ∧ ¬ (w = 4 ∧ v = 2); revert v w; decide)
    isAnc hisAnc isFwd
    (by
      intro a b
      have h1 : IsTreeAncestor D₀.tree a b ∧ a ≠ b ↔ pre a < pre b ∧ post b < post a :=
        ⟨fun ⟨ha, hne⟩ => D₀.strict_interval_iff.mpr ⟨hne, ha⟩,
          fun hlt => ⟨D₀.interval_subset_iff.mp ⟨le_of_lt hlt.1, le_of_lt hlt.2⟩,
            fun hEq => by subst hEq; omega⟩⟩
      rw [h1]; simp [isFwd])
    isBackCross (by
      intro a b
      rw [D₀.isBackCross_iff_interval]
      simp only [isBackCross, decide_eq_true_eq]
      exact Iff.rfl)
  exact ⟨D₀, hnfc_inc, hnt_dec, st_inc, hG₀, hred₀, hval₀, rfl, rfl,
    hst_inc_eq, hred_inc, hval_inc, hst_inc_5, rfl, hirr_none, hnred_irr,
    hval_dec, rfl, rfl, rfl, rfl⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2604_13664
