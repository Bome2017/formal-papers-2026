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

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Correctness of Repaired Incremental LNF Maintenance (`arXiv:2604.13664`, Theorem 4.2)

This module establishes **Theorem 4.2** for the repaired incremental algorithm `addEdgeLNF`:
1. `addEdgeLNFStep_idempotent_of_isValidLNF`: on any valid LNF of a reducible flow graph,
   replaying any existing edge `(a, b)` via `addEdgeLNFStep` is an `O(1)` no-op returning
   `some (state, 1, 0)`.
2. `addEdgeLNF_correct`: whenever `insertEdge G₀ x y` is reducible, `addEdgeLNF` succeeds and
   outputs the unique canonical Havlak LNF for `(insertEdge G₀ x y, D)`.
3. `addEdgeLNF_eq_none_of_not_isReducible`: whenever `insertEdge G₀ x y` is irreducible,
   `addEdgeLNF` rejects and returns `none`.
4. `addEdgeLNF_isSome_iff_isReducible` and `addEdgeLNF_eq_some_implies`: exact iff
   characterization of irreducibility detection and output soundness.

## Main results

* `Papers.arxiv_2604_13664.addEdgeLNFStep_idempotent_of_isValidLNF`
* `Papers.arxiv_2604_13664.addEdgeLNF_correct`
* `Papers.arxiv_2604_13664.addEdgeLNF_eq_none_of_not_isReducible`
* `Papers.arxiv_2604_13664.addEdgeLNF_isSome_iff_isReducible`
* `Papers.arxiv_2604_13664.addEdgeLNF_eq_some_implies`
* `Papers.arxiv_2604_13664.addEdgeLNF_correct_nonForwardCross`
-/

public section

namespace Papers.arxiv_2604_13664


section Idempotence

variable {V : Type*}

/-- On a valid LNF `(G, D, state)` of a finite reducible flow graph, executing `addEdgeLNFStep`
on any edge `(a, b)` already present in `G` leaves `state` unchanged and performs `(1, 0)` work. -/
theorem addEdgeLNFStep_idempotent_of_isValidLNF [Fintype V] [DecidableEq V]
    {G : Digraph V} {r : V} (hG : IsFlowGraph G r) (hred : IsReducible G r)
    (D : DFSTree G r) {state : LNFState V} (hval : IsValidLNF G D state)
    (preds : V → List V) (isAnc : V → V → Bool)
    (hisAnc : ∀ u v : V, isAnc u v = true ↔ IsTreeAncestor D.tree u v)
    {a b : V} (hab : G.Adj a b) :
    addEdgeLNFStep preds isAnc state a b = some (state, 1, 0) := by
  by_cases heq : a = b
  · subst heq
    rw [addEdgeLNFStep_self]
    have hlt : state.loopTypes a ≠ .nonHeader := by
      rw [hval.loopType_eq a]
      intro hnh
      exact (canonicalLoopType_eq_nonHeader_iff.mp hnh).2 hab
    have hbeq : (state.loopTypes a == LoopType.nonHeader) = false := by
      cases h0 : state.loopTypes a <;> simp_all
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
  · by_cases hback : isAnc b a = true
    · rw [addEdgeLNFStep_back preds isAnc state heq hback]
      have hanc : IsTreeAncestor D.tree b a := (hisAnc b a).mp hback
      have hback_b : HasBackEdge G D b := hasBackEdge_iff.mpr ⟨a, heq, hab, hanc⟩
      have hlt_b : state.loopTypes b = .reducible := by
        rw [hval.loopType_eq b]
        exact canonicalLoopType_eq_reducible_iff.mpr hback_b
      have hmem_a : a ∈ naturalLoop G D b := mem_naturalLoop_of_backEdge heq hab hanc
      have hloop_a : IsLoopAncestor state b a :=
        (hval.mem_naturalLoop_iff_isLoopAncestor hG hred hback_b).mp hmem_a
      have hchild : state.loopHeaders
          (findLoopHead state.loopHeaders isAnc (Fintype.card V) a b) = some b :=
        findLoopHead_eq_child_of_isLoopAncestor hred hval isAnc hisAnc heq hloop_a
      have hanc_a' : isAnc b (findLoopHead state.loopHeaders isAnc (Fintype.card V) a b) = true :=
        (hisAnc b _).mpr (hval.isTreeAncestor_of_loopHeader hred hchild).2.1
      rw [propagateIntoLoop_eq_of_stop preds isAnc (Fintype.card V) state b _ a hanc_a'
        (by simp [hchild]), ← hlt_b, Function.update_eq_self]
    · simp only [Bool.not_eq_true] at hback
      cases hlb : state.loopHeaders b with
      | none => exact addEdgeLNFStep_nonBack_none preds isAnc state heq hback hlb
      | some h =>
        have hmem_b := hval.mem_naturalLoop_of_loopHeader hlb
        by_cases hah : a = h
        · subst hah
          have hanc_hh : isAnc a a = true := (hisAnc a a).mpr (isTreeAncestor_refl D.tree a)
          exact addEdgeLNFStep_nonBack_some_eq preds isAnc state heq hback hlb hanc_hh
        · have hmem_a : a ∈ naturalLoop G D h :=
            mem_naturalLoop_of_adj_ne hab hmem_b.2 hmem_b.1.symm hah
          have hanc_ha : isAnc h a = true :=
            (hisAnc h a).mpr (isTreeAncestor_of_mem_naturalLoop hred hmem_a)
          have hloop_a : IsLoopAncestor state h a :=
            (hval.mem_naturalLoop_iff_isLoopAncestor hG hred
              (hasBackEdge_of_mem_naturalLoop hmem_b.2)).mp hmem_a
          have hchild : state.loopHeaders
              (findLoopHead state.loopHeaders isAnc (Fintype.card V) a h) = some h :=
            findLoopHead_eq_child_of_isLoopAncestor hred hval isAnc hisAnc hah hloop_a
          have hanc_a' :
              isAnc h (findLoopHead state.loopHeaders isAnc (Fintype.card V) a h) = true :=
            (hisAnc h _).mpr (hval.isTreeAncestor_of_loopHeader hred hchild).2.1
          rw [addEdgeLNFStep_nonBack_some_ne preds isAnc state heq hback hlb hanc_ha hah,
            propagateIntoLoop_eq_of_stop preds isAnc (Fintype.card V) state h _ a hanc_a'
              (by simp [hchild])]

private lemma foldl_addEdgeLNFStep_idempotent [Fintype V] [DecidableEq V]
    {G : Digraph V} {r : V} (hG : IsFlowGraph G r) (hred : IsReducible G r)
    (D : DFSTree G r) {state : LNFState V} (hval : IsValidLNF G D state)
    (preds : V → List V) (isAnc : V → V → Bool)
    (hisAnc : ∀ u v : V, isAnc u v = true ↔ IsTreeAncestor D.tree u v) :
    ∀ es : List (V × V), (∀ e ∈ es, G.Adj e.1 e.2) →
      es.foldl
        (fun acc e =>
          match acc with
          | none => none
          | some st => (addEdgeLNFStep preds isAnc st e.1 e.2).map (fun t => t.1))
        (some state) = some state
  | [], _ => rfl
  | e :: rest, hes => by
    simp only [List.foldl_cons]
    have h1 := addEdgeLNFStep_idempotent_of_isValidLNF hG hred D hval preds isAnc hisAnc
      (hes e List.mem_cons_self)
    rw [h1]
    exact foldl_addEdgeLNFStep_idempotent hG hred D hval preds isAnc hisAnc rest
      (fun e' he' => hes e' (List.mem_cons_of_mem e he'))

end Idempotence

section ReducibleCase

variable {V : Type*}

private lemma reflTransGen_insertEdge_split {G₀ : Digraph V} {x y h u v : V}
    (hru : Relation.ReflTransGen
      (fun a b => (insertEdge G₀ x y).Adj a b ∧ a ≠ h ∧ b ≠ h) u v) :
    Relation.ReflTransGen (fun a b => G₀.Adj a b ∧ a ≠ h ∧ b ≠ h) u v ∨
      (x ≠ h ∧ y ≠ h ∧
        Relation.ReflTransGen (fun a b => G₀.Adj a b ∧ a ≠ h ∧ b ≠ h) u x ∧
        Relation.ReflTransGen (fun a b => G₀.Adj a b ∧ a ≠ h ∧ b ≠ h) y v) := by
  induction hru with
  | refl => exact Or.inl .refl
  | @tail c d _ hcd ih =>
    rcases ih with h0 | ⟨hxh, hyh, hux, hyc⟩
    · rcases hcd.1 with hG0 | ⟨rfl, rfl⟩
      · exact Or.inl (h0.tail ⟨hG0, hcd.2.1, hcd.2.2⟩)
      · exact Or.inr ⟨hcd.2.1, hcd.2.2, h0, .refl⟩
    · rcases hcd.1 with hG0 | ⟨rfl, rfl⟩
      · exact Or.inr ⟨hxh, hyh, hux, hyc.tail ⟨hG0, hcd.2.1, hcd.2.2⟩⟩
      · exact Or.inr ⟨hcd.2.1, hcd.2.2, hux, .refl⟩

private lemma naturalLoop_mono_reducible [Finite V] {G₀ : Digraph V} {r x y : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (hred : IsReducible (insertEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (insertEdge G₀ x y) r) (h : V) :
    naturalLoop G₀ D₀ h ⊆ naturalLoop (insertEdge G₀ x y) D h := by
  have hback_iff : ∀ {u v : V}, G₀.Adj u v →
      (IsTreeAncestor D.tree v u ↔ IsTreeAncestor D₀.tree v u) := fun huv =>
    isTreeAncestor_iff_of_reducible_supergraph (le_insertEdge G₀ x y) hG₀ hred₀ hred D₀ D huv
  intro v hv
  obtain ⟨hb0, hcases⟩ := mem_naturalLoop_iff.mp hv
  obtain ⟨z0, hz0_ne, hz0_adj, hz0_anc⟩ := hasBackEdge_iff.mp hb0
  have hbG : HasBackEdge (insertEdge G₀ x y) D h :=
    hasBackEdge_iff.mpr ⟨z0, hz0_ne, le_insertEdge G₀ x y hz0_adj, (hback_iff hz0_adj).mpr hz0_anc⟩
  rw [mem_naturalLoop_iff]
  refine ⟨hbG, ?_⟩
  rcases hcases with rfl | ⟨z, hz_ne, hz_adj, hz_anc, hvz⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨z, hz_ne, le_insertEdge G₀ x y hz_adj, (hback_iff hz_adj).mpr hz_anc, ?_⟩
    clear * - hvz
    induction hvz with
    | refl => exact .refl
    | tail _ hstep ih =>
      exact ih.tail ⟨le_insertEdge G₀ x y hstep.1, hstep.2.1, hstep.2.2⟩

private lemma findLoopHead_agree_of_ne
    (lh₀ lh₁ : V → Option V) (isAnc : V → V → Bool) (h : V)
    (hrefl : ∀ u : V, isAnc u u = true)
    (hagree : ∀ u : V, lh₁ u ≠ some h → lh₁ u = lh₀ u) :
    ∀ (k : ℕ) (w : V),
      let w' := findLoopHead lh₁ isAnc k w h
      lh₁ w' ≠ some h →
      findLoopHead lh₁ isAnc k w h = findLoopHead lh₀ isAnc k w h ∧
        Relation.ReflTransGen (fun a b => lh₀ b = some a) w' w
  | 0, _, _ => ⟨rfl, .refl⟩
  | k + 1, w, hne => by
    rw [findLoopHead_succ] at hne ⊢
    rw [findLoopHead_succ]
    cases h1 : lh₁ w with
    | none =>
      have h0 : lh₀ w = none := by
        have := hagree w (by simp [h1])
        rw [h1] at this; exact this.symm
      simp only [h0]
      exact ⟨trivial, .refl⟩
    | some p =>
      by_cases hph : p = h
      · subst hph
        have hanc : isAnc p p = true := hrefl p
        simp only [h1, hanc, ↓reduceIte] at hne
        exact absurd rfl hne
      · have h0 : lh₀ w = some p := by
          have := hagree w (by rw [h1]; intro heq; exact hph (Option.some.inj heq))
          rw [h1] at this; exact this.symm
        simp only [h0]
        by_cases hanc : isAnc p h = true
        · simp only [hanc, ↓reduceIte]
          exact ⟨trivial, .refl⟩
        · simp only [Bool.not_eq_true] at hanc
          simp only [h1, hanc, Bool.false_eq_true, ↓reduceIte] at hne
          simp only [hanc, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨heq, hrt⟩ := findLoopHead_agree_of_ne lh₀ lh₁ isAnc h hrefl hagree k p hne
          exact ⟨heq, hrt.trans (.single h0)⟩

private lemma propagateIntoLoop_correct [Fintype V] [DecidableEq V]
    {G₀ : Digraph V} {r x y h₀ : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (hred : IsReducible (insertEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (insertEdge G₀ x y) r)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (preds : V → List V) (hpreds : ∀ v w : V, w ∈ preds v ↔ (insertEdge G₀ x y).Adj w v)
    (isAnc : V → V → Bool) (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    (lt : V → LoopType) (hlt : ∀ v : V, lt v = canonicalLoopType (insertEdge G₀ x y) D v)
    (hxne : x ≠ h₀) (hx_in : x ∈ naturalLoop (insertEdge G₀ x y) D h₀)
    (hgrow_sub : ∀ h v : V,
      v ∈ naturalLoop (insertEdge G₀ x y) D h → v ∉ naturalLoop G₀ D₀ h →
      h = h₀ ∨ (h₀ ∈ naturalLoop G₀ D₀ h ∧ h₀ ≠ h ∧
        v ∈ naturalLoop (insertEdge G₀ x y) D h₀ ∧ v ∉ naturalLoop G₀ D₀ h₀))
    (hnew_walk : ∀ v : V,
      v ∈ naturalLoop (insertEdge G₀ x y) D h₀ → v ≠ h₀ → v ∉ naturalLoop G₀ D₀ h₀ →
      Relation.ReflTransGen (fun a b => G₀.Adj a b ∧ a ≠ h₀ ∧ b ≠ h₀) v x) :
    ∃ st' s p,
      propagateIntoLoop preds isAnc (Fintype.card V) state₀ h₀ lt x = some (st', s, p) ∧
      IsValidLNF (insertEdge G₀ x y) D st' := by
  let G := insertEdge G₀ x y
  have hG : IsFlowGraph G r := insertEdge_isFlowGraph hG₀ x y
  have hle : G₀ ≤ G := le_insertEdge G₀ x y
  have hback_iff : ∀ {u v : V}, G₀.Adj u v →
      (IsTreeAncestor D.tree v u ↔ IsTreeAncestor D₀.tree v u) := fun huv =>
    isTreeAncestor_iff_of_reducible_supergraph hle hG₀ hred₀ hred D₀ D huv
  have hmono_nl : ∀ h : V, naturalLoop G₀ D₀ h ⊆ naturalLoop G D h :=
    naturalLoop_mono_reducible hG₀ hred₀ hred D₀ D
  have hlh₀_dom : ∀ z g : V, state₀.loopHeaders z = some g → g ≠ z ∧ Dominates G r g z := by
    intro z g hzg
    have hmem := hval₀.mem_naturalLoop_of_loopHeader hzg
    exact ⟨hmem.1, naturalLoop_dominates_of_reducible_supergraph hle hG₀ hred₀ hred D₀ D hmem.2⟩
  have hlh₀_pre : ∀ z g : V, state₀.loopHeaders z = some g → D.pre g < D.pre z := by
    intro z g hzg
    have ⟨hne, hdom⟩ := hlh₀_dom z g hzg
    exact (D.strict_interval_iff.mpr ⟨hne, dominates_implies_isTreeAncestor D hdom⟩).1
  have hrefl : ∀ u : V, isAnc u u = true := fun u => (hisAnc u u).mpr (isTreeAncestor_refl D.tree u)
  have hdom_h₀x : Dominates G r h₀ x := header_dominates_of_mem_naturalLoop hred hx_in
  set x' := findLoopHead state₀.loopHeaders isAnc (Fintype.card V) x h₀
  have hx'ne : x' ≠ h₀ :=
    findLoopHead_ne_of_ne state₀.loopHeaders isAnc hrefl (Fintype.card V) x h₀ hxne
  obtain ⟨hdom_h₀x', hanc_x'_imp⟩ :=
    dominates_lift_findLoopHead hG D state₀.loopHeaders isAnc hisAnc hlh₀_dom (Fintype.card V)
      hdom_h₀x
  have hanc_x' : isAnc h₀ x' = true := hanc_x'_imp hx'ne
  have hrt_x' : IsLoopAncestor state₀ x' x :=
    isLoopAncestor_iff.mpr
      (findLoopHead_reflTransGen state₀.loopHeaders isAnc (Fintype.card V) x h₀)
  by_cases hstop_x' : (x' == h₀ || state₀.loopHeaders x' == some h₀) = true
  · -- `x` is already inside `naturalLoop G₀ D₀ h₀`
    rw [propagateIntoLoop_eq_of_stop preds isAnc (Fintype.card V) state₀ h₀ lt x hanc_x' hstop_x']
    refine ⟨{ state₀ with loopTypes := lt }, 1, 0, rfl, ?_⟩
    rw [isValidLNF_iff]
    refine ⟨hlt, fun v => ?_⟩
    have hlh_x' : state₀.loopHeaders x' = some h₀ := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hstop_x'
      rcases hstop_x' with h1 | h2
      · exact absurd h1 hx'ne
      · exact h2
    have hx_in0 : x ∈ naturalLoop G₀ D₀ h₀ := by
      have hback0 := hasBackEdge_of_mem_naturalLoop (hval₀.mem_naturalLoop_of_loopHeader hlh_x').2
      exact hval₀.mem_naturalLoop_of_isLoopAncestor hG₀ hred₀ hback0
        (IsValidLNF.isLoopAncestor_trans (IsValidLNF.isLoopAncestor_of_loopHeader hlh_x') hrt_x')
    have hnl_eq_h₀ : ∀ u : V, u ≠ h₀ → (u ∈ naturalLoop G D h₀ ↔ u ∈ naturalLoop G₀ D₀ h₀) := by
      intro u hu_ne
      refine ⟨fun huG => ?_, fun hu0 => hmono_nl h₀ hu0⟩
      by_contra hu0
      have hru := hnew_walk u huG hu_ne hu0
      exact hu0 (mem_naturalLoop_of_reflTransGen hru hx_in0)
    have hnl_eq : ∀ h u : V, h ≠ u → (u ∈ naturalLoop G D h ↔ u ∈ naturalLoop G₀ D₀ h) := by
      intro h u hne
      refine ⟨fun huG => ?_, fun hu0 => hmono_nl h hu0⟩
      by_contra hu0
      rcases hgrow_sub h u huG hu0 with rfl | ⟨_, _, huG0, hu0'⟩
      · exact hu0 ((hnl_eq_h₀ u hne.symm).mp huG)
      · exact hu0' ((hnl_eq_h₀ u (fun hEq => hu0' (by
          rw [hEq]; exact mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hx_in0)))).mp
            huG0)
    cases hlv : state₀.loopHeaders v with
    | none =>
      rw [isImmLoopHeader_none_iff]
      intro h hne hvG
      have himm0 := hval₀.immLoopHeader v
      rw [hlv, isImmLoopHeader_none_iff] at himm0
      exact himm0 h hne ((hnl_eq h v hne).mp hvG)
    | some g =>
      rw [isImmLoopHeader_some_iff]
      have himm0 := hval₀.immLoopHeader v
      rw [hlv, isImmLoopHeader_some_iff] at himm0
      refine ⟨himm0.1, hmono_nl g himm0.2.1, fun h' hh' hvG => ?_⟩
      have hv0 : v ∈ naturalLoop G₀ D₀ h' := (hnl_eq h' v hh').mp hvG
      have hsub0 : naturalLoop G₀ D₀ g ⊆ naturalLoop G₀ D₀ h' := himm0.2.2 h' hh' hv0
      intro z hzG
      by_cases hzg : z = g
      · rw [hzg]
        exact hmono_nl h'
          (hsub0 (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop himm0.2.1)))
      · have hz0 : z ∈ naturalLoop G₀ D₀ g := (hnl_eq g z (Ne.symm hzg)).mp hzG
        exact hmono_nl h' (hsub0 hz0)
  · -- BFS worklist propagation
    simp only [Bool.not_eq_true] at hstop_x'
    rw [propagateIntoLoop_eq_of_bfs preds isAnc (Fintype.card V) state₀ h₀ lt x hanc_x' hstop_x']
    have hx'ne_lh : state₀.loopHeaders x' ≠ some h₀ := by
      intro heq; simp [heq] at hstop_x'
    have hfuel : remCount state₀.loopHeaders h₀ + 1 ≤
        Fintype.card V * Fintype.card V + Fintype.card V + 2 := by
      have hcard : remCount state₀.loopHeaders h₀ ≤ Fintype.card V :=
        remCount_le_card state₀.loopHeaders h₀
      nlinarith
    obtain ⟨lh', s', p', hbfs⟩ := addEdgeWorklistLoop_exists_of_reducible hG D preds hpreds
      isAnc hisAnc (Fintype.card V) h₀ (Fintype.card V * Fintype.card V + Fintype.card V + 2)
      [x'] state₀.loopHeaders 0 0 hfuel (List.nodup_singleton x')
      (fun u hu => by rw [List.mem_singleton.mp hu]; exact ⟨hx'ne_lh, hx'ne, hdom_h₀x'⟩) hlh₀_dom
    rw [hbfs]
    refine ⟨{ loopTypes := lt, loopHeaders := lh' }, s' + 1, p', rfl, ?_⟩
    obtain ⟨hmono, hwl', hdiff, hpred_closed, _, _⟩ := addEdgeWorklistLoop_spec preds isAnc
      (Fintype.card V) h₀ (Fintype.card V * Fintype.card V + Fintype.card V + 2)
      [x'] state₀.loopHeaders lh' 0 s' 0 p' hfuel (List.nodup_singleton x')
      (fun u hu => by rw [List.mem_singleton.mp hu]; exact hx'ne_lh)
      (fun u hu => by rw [List.mem_singleton.mp hu]; exact hanc_x') hbfs
    -- Invariant `P`: popped vertices lie in `naturalLoop G D h₀ \ ({h₀} ∪ naturalLoop G₀ D₀ h₀)`
    -- and meet the `findLoopHead` stopping condition in `state₀.loopHeaders`.
    let P : V → Prop := fun u =>
      u ≠ h₀ ∧ u ∈ naturalLoop G D h₀ ∧ u ∉ naturalLoop G₀ D₀ h₀ ∧
        match state₀.loopHeaders u with | none => True | some p => isAnc p h₀ = true
    have hstop_x'_cond : match state₀.loopHeaders x' with
        | none => True | some p => isAnc p h₀ = true :=
      findLoopHead_stop_card state₀.loopHeaders isAnc D.pre hlh₀_pre x h₀
    have hlift_P : ∀ w : V, w ≠ h₀ → w ∈ naturalLoop G D h₀ →
        let w' := findLoopHead state₀.loopHeaders isAnc (Fintype.card V) w h₀
        state₀.loopHeaders w' ≠ some h₀ → P w' := by
      intro w hw_ne hw_in w' hw'_lh
      have hw'_ne : w' ≠ h₀ :=
        findLoopHead_ne_of_ne state₀.loopHeaders isAnc hrefl (Fintype.card V) w h₀ hw_ne
      have hdom_w' : Dominates G r h₀ w' :=
        (dominates_lift_findLoopHead hG D state₀.loopHeaders isAnc hisAnc hlh₀_dom (Fintype.card V)
          (header_dominates_of_mem_naturalLoop hred hw_in)).1
      have hrt_w : IsLoopAncestor state₀ w' w :=
        isLoopAncestor_iff.mpr
          (findLoopHead_reflTransGen state₀.loopHeaders isAnc (Fintype.card V) w h₀)
      have hw'_in : w' ∈ naturalLoop G D h₀ := by
        by_cases heq : w' = w
        · rwa [heq]
        · rcases (isLoopAncestor_iff.mp hrt_w).cases_head with hEq | ⟨c, hwc, hcw⟩
          · exact absurd hEq heq
          · have hmem_c := hval₀.mem_naturalLoop_of_loopHeader hwc
            have hback_w' := hasBackEdge_of_mem_naturalLoop hmem_c.2
            have hw_in_w' : w ∈ naturalLoop G D w' :=
              hmono_nl w' (hval₀.mem_naturalLoop_of_isLoopAncestor hG₀ hred₀ hback_w' hrt_w)
            rcases naturalLoop_nested_or_disjoint hG hred D w' h₀ with hsub | hsup | hdisj
            · exact hsub (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hw_in_w'))
            · exfalso
              have hh₀_in_w' : h₀ ∈ naturalLoop G D w' :=
                hsup (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hw_in))
              have hdom_w'h₀ := header_dominates_of_mem_naturalLoop hred hh₀_in_w'
              exact hw'_ne (dominates_antisymm (hG.reachable h₀) hdom_w'h₀ hdom_w')
            · exact absurd hw_in (Set.disjoint_left.mp hdisj hw_in_w')
      have hw'_not0 : w' ∉ naturalLoop G₀ D₀ h₀ := by
        intro hw'_in0
        have hback0 := hasBackEdge_of_mem_naturalLoop hw'_in0
        have hanc0 : IsLoopAncestor state₀ h₀ w' :=
          (hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀ hback0).mp hw'_in0
        have hdom_pre : ∀ z g : V, state₀.loopHeaders z = some g → D.pre g < D.pre z := hlh₀_pre
        have hstop_w' := findLoopHead_stop_card state₀.loopHeaders isAnc D.pre hdom_pre w h₀
        rcases (isLoopAncestor_iff.mp hanc0).cases_tail with hEq | ⟨p, hhp, hpw'⟩
        · exact hw'_ne hEq
        · change match state₀.loopHeaders w' with | none => True | some p => isAnc p h₀ = true
            at hstop_w'
          rw [hpw'] at hstop_w'
          have hph : IsTreeAncestor D.tree p h₀ := (hisAnc p h₀).mp hstop_w'
          have hhp_anc : IsTreeAncestor D.tree h₀ p := by
            rcases hhp.cases_tail with hEq2 | ⟨_, _, _⟩
            · rw [hEq2]; exact isTreeAncestor_refl D.tree h₀
            · exact dominates_implies_isTreeAncestor D
                (naturalLoop_dominates_of_reducible_supergraph hle hG₀ hred₀ hred D₀ D
                  (hval₀.mem_naturalLoop_of_isLoopAncestor hG₀ hred₀ hback0
                    (isLoopAncestor_iff.mpr hhp)))
          have hpeq : p = h₀ := isTreeAncestor_antisymm D.arborescence hph hhp_anc
          rw [hpeq] at hpw'
          exact hw'_lh hpw'
      exact ⟨hw'_ne, hw'_in, hw'_not0,
        findLoopHead_stop_card state₀.loopHeaders isAnc D.pre hlh₀_pre w h₀⟩
    have hP_pop : ∀ u : V, lh' u ≠ state₀.loopHeaders u → lh' u = some h₀ ∧ P u := by
      refine addEdgeWorklistLoop_invariant preds isAnc (Fintype.card V) h₀ P state₀.loopHeaders
        ?_ (Fintype.card V * Fintype.card V + Fintype.card V + 2) [x'] state₀.loopHeaders lh'
        0 s' 0 p' (fun _ hne => absurd rfl hne)
        (fun u hu => by
          rw [List.mem_singleton.mp hu]
          exact hlift_P x hxne hx_in hx'ne_lh) hbfs
      intro lh₁ hlh₁ v hPv w hw hne_wv _
      dsimp only
      intro _ hw'_ne hw'_lh
      have hagree₁ : ∀ u : V, lh₁ u ≠ some h₀ → lh₁ u = state₀.loopHeaders u := by
        intro u hu
        by_contra hneq
        exact hu (hlh₁ u hneq).1
      obtain ⟨heq_flh, _⟩ :=
        findLoopHead_agree_of_ne state₀.loopHeaders lh₁ isAnc h₀ hrefl hagree₁ (Fintype.card V) w
          hw'_lh
      have hwh₀ : w ≠ h₀ := by
        intro hEq
        subst hEq
        have hself : findLoopHead lh₁ isAnc (Fintype.card V) w w = w := by
          have hdom_lh₁ : ∀ z g : V, lh₁ z = some g → g ≠ z ∧ Dominates G r g z := by
            intro z g hzg
            by_cases hchg : lh₁ z = state₀.loopHeaders z
            · rw [hchg] at hzg; exact hlh₀_dom z g hzg
            · have h1 := hlh₁ z hchg
              rw [h1.1] at hzg
              have hg : g = w := Option.some.inj hzg.symm
              subst hg
              exact ⟨h1.2.1.symm, header_dominates_of_mem_naturalLoop hred h1.2.2.1⟩
          by_contra hne
          have hfalse := findLoopHead_ne_not_isAnc lh₁ isAnc (Fintype.card V) w w hne
          have hdom := (dominates_lift_findLoopHead hG D lh₁ isAnc hisAnc hdom_lh₁ (Fintype.card V)
            (dominates_refl G r w)).1
          have htrue : isAnc (findLoopHead lh₁ isAnc (Fintype.card V) w w) w = true := by
            have hrt := findLoopHead_reflTransGen lh₁ isAnc (Fintype.card V) w w
            have hdom2 : Dominates G r (findLoopHead lh₁ isAnc (Fintype.card V) w w) w := by
              have hall : ∀ {a : V},
                  Relation.ReflTransGen (fun u v => lh₁ v = some u)
                    (findLoopHead lh₁ isAnc (Fintype.card V) w w) a →
                  Dominates G r (findLoopHead lh₁ isAnc (Fintype.card V) w w) a := by
                intro a ha
                induction ha with
                | refl => exact dominates_refl G r _
                | @tail c d _ hcd ih => exact dominates_trans ih (hdom_lh₁ d c hcd).2
              exact hall hrt
            exact (hisAnc _ _).mpr (dominates_implies_isTreeAncestor D hdom2)
          rw [htrue] at hfalse; cases hfalse
        exact hw'_ne hself
      have hw_in : w ∈ naturalLoop G D h₀ :=
        mem_naturalLoop_of_adj_ne ((hpreds v w).mp hw) hPv.2.1 hPv.1 hwh₀
      have hw'_lh0 :
          state₀.loopHeaders (findLoopHead state₀.loopHeaders isAnc (Fintype.card V) w h₀) ≠
            some h₀ := by
        rw [← heq_flh]
        rwa [← hagree₁ _ hw'_lh]
      rw [heq_flh]
      exact hlift_P w hwh₀ hw_in hw'_lh0
    -- Completeness: every `v ∈ naturalLoop G D h₀ \ ({h₀} ∪ naturalLoop G₀ D₀ h₀)` is in `S'`.
    let S' : Set V := { u | ∃ p : V, lh' p = some h₀ ∧ IsLoopAncestor state₀ p u }
    have hS'_complete : ∀ v : V,
        v ∈ naturalLoop G D h₀ → v ≠ h₀ → v ∉ naturalLoop G₀ D₀ h₀ → v ∈ S' := by
      intro v hvG hv_ne hv0
      by_contra hv_notin
      have hru := hnew_walk v hvG hv_ne hv0
      obtain ⟨l, hl, hl_avoid⟩ := reflTransGen_avoid_to_walk hv_ne hru
      have hx_in_S' : x ∈ S' := ⟨x', hwl' x' List.mem_cons_self, hrt_x'⟩
      obtain ⟨q, l₁, _, hqS', hl₁, _, hl₁_sub, _, hl₁_drop⟩ :=
        hl.split_first_set ⟨x, hl.getLast_mem, hx_in_S'⟩
      have hqv : q ≠ v := fun hEq => hv_notin (hEq ▸ hqS')
      have hl₁_len : 2 ≤ l₁.length := by
        cases l₁ with
        | nil => exact absurd rfl hl₁.ne_nil
        | cons a rest =>
          cases rest with
          | nil =>
            have h1 : a = v := Option.some.inj hl₁.head?
            have h2 : a = q := Option.some.inj hl₁.getLast?
            exact absurd (h2.symm.trans h1) hqv
          | cons _ _ => simp
      obtain ⟨w, hvw, hwq, hvw_sub⟩ := hl₁.dropLast_snoc hl₁_len
      have hw_notin : w ∉ S' := hl₁_drop.1 w hvw.getLast_mem
      have hw_ne_h₀ : w ≠ h₀ := hl_avoid w (hl₁_sub w (hvw_sub w hvw.getLast_mem))
      have hq_ne_h₀ : q ≠ h₀ := hl_avoid q (hl₁_sub q hl₁.getLast_mem)
      obtain ⟨p, hlp', hpq⟩ := hqS'
      by_cases hp0 : state₀.loopHeaders p = some h₀
      · have hback0 := hasBackEdge_of_mem_naturalLoop (hval₀.mem_naturalLoop_of_loopHeader hp0).2
        have hq_in0 : q ∈ naturalLoop G₀ D₀ h₀ :=
          hval₀.mem_naturalLoop_of_isLoopAncestor hG₀ hred₀ hback0
            (IsValidLNF.isLoopAncestor_trans (IsValidLNF.isLoopAncestor_of_loopHeader hp0) hpq)
        have hw_in0 : w ∈ naturalLoop G₀ D₀ h₀ :=
          mem_naturalLoop_of_adj_ne hwq hq_in0 hq_ne_h₀ hw_ne_h₀
        have hw_anc0 : IsLoopAncestor state₀ h₀ w :=
          (hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀ hback0).mp hw_in0
        rcases (isLoopAncestor_iff.mp hw_anc0).cases_head with hEq | ⟨p₁, hp₁, hp₁w⟩
        · exact hw_ne_h₀ hEq.symm
        · exact hw_notin ⟨p₁, hmono p₁ hp₁, isLoopAncestor_iff.mpr hp₁w⟩
      · by_cases hpq_eq : p = q
        · subst hpq_eq
          have hwq_G : G.Adj w p := hle hwq
          have hwp_ne : w ≠ p := fun hEq =>
            hw_notin (hEq ▸ ⟨p, hlp', IsValidLNF.isLoopAncestor_refl _ p⟩)
          by_cases hback_pq : isAnc p w = true
          · -- `(w, p)` is a `G₀`-back-edge in `D` hence in `D₀`, so `v ∈ naturalLoop₀ p`.
            have hanc0_pw : IsTreeAncestor D₀.tree p w :=
              (hback_iff hwq).mp ((hisAnc p w).mp hback_pq)
            have hno_p : ∀ z ∈ l₁.dropLast, z ≠ p := fun z hz hEq =>
              hl₁_drop.1 z hz (hEq ▸ ⟨p, hlp', IsValidLNF.isLoopAncestor_refl _ p⟩)
            have hv_to_w : Relation.ReflTransGen (fun a b => G₀.Adj a b ∧ a ≠ p ∧ b ≠ p) v w := by
              have h1 := hvw.avoid_set_reflTransGen (S := {p})
                (fun z hz hzp => hno_p z hz (Set.mem_singleton_iff.mp hzp))
              exact h1
            have hv_in_p : v ∈ naturalLoop G₀ D₀ p :=
              mem_naturalLoop_of_reflTransGen hv_to_w
                (mem_naturalLoop_of_backEdge hwp_ne hwq hanc0_pw)
            have hanc_pv : IsLoopAncestor state₀ p v :=
              (hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
                (hasBackEdge_of_mem_naturalLoop hv_in_p)).mp hv_in_p
            exact hv_notin ⟨p, hlp', hanc_pv⟩
          · simp only [Bool.not_eq_true] at hback_pq
            obtain ⟨g, hg, hgw⟩ :=
              hpred_closed p hlp' hp0 w ((hpreds p w).mpr hwq_G) hwp_ne hback_pq
            have hagree' : ∀ u : V, lh' u ≠ some h₀ → lh' u = state₀.loopHeaders u := by
              intro u hu; by_contra hneq; exact hu (hdiff u hneq).1
            have hreach_S' : ∀ {a b : V},
                Relation.ReflTransGen (fun u v => lh' v = some u) a b →
                (a = h₀ ∨ lh' a = some h₀) → b ≠ h₀ → b ∈ S' := by
              intro a b hab
              induction hab with
              | refl =>
                intro ha hb
                rcases ha with rfl | ha
                · exact absurd rfl hb
                · exact ⟨a, ha, IsValidLNF.isLoopAncestor_refl _ a⟩
              | @tail c d hcd_pre hcd ih =>
                intro ha hd
                by_cases hdh : lh' d = some h₀
                · exact ⟨d, hdh, IsValidLNF.isLoopAncestor_refl _ d⟩
                · have hcd0 : state₀.loopHeaders d = some c := by
                    rw [← hagree' d hdh]; exact hcd
                  by_cases hch : c = h₀
                  · subst hch; exact absurd (hmono d hcd0) hdh
                  · obtain ⟨p₁, hp₁, hp₁c⟩ := ih ha hch
                    exact ⟨p₁, hp₁, IsValidLNF.isLoopAncestor_trans hp₁c
                      (IsValidLNF.isLoopAncestor_of_loopHeader hcd0)⟩
            exact hw_notin (hreach_S' hgw hg hw_ne_h₀)
        · rcases (isLoopAncestor_iff.mp hpq).cases_tail with hEq | ⟨p', hpp', hp'q⟩
          · exact absurd hEq.symm hpq_eq
          · have hmem_q := hval₀.mem_naturalLoop_of_loopHeader hp'q
            by_cases hwp' : w = p'
            · subst hwp'
              exact hw_notin ⟨p, hlp', isLoopAncestor_iff.mpr hpp'⟩
            · have hw_in_p' : w ∈ naturalLoop G₀ D₀ p' :=
                mem_naturalLoop_of_adj_ne hwq hmem_q.2 hmem_q.1.symm hwp'
              have hw_anc_p' : IsLoopAncestor state₀ p' w :=
                (hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
                  (hasBackEdge_of_mem_naturalLoop hmem_q.2)).mp hw_in_p'
              exact hw_notin ⟨p, hlp',
                IsValidLNF.isLoopAncestor_trans (isLoopAncestor_iff.mpr hpp') hw_anc_p'⟩
    -- Prove `IsValidLNF G D { loopTypes := lt, loopHeaders := lh' }`:
    rw [isValidLNF_iff]
    refine ⟨hlt, fun v => ?_⟩
    dsimp only
    by_cases hpop : lh' v ≠ state₀.loopHeaders v
    · obtain ⟨hlhv, hPv⟩ := hP_pop v hpop
      rw [hlhv, isImmLoopHeader_some_iff]
      refine ⟨hPv.1.symm, hPv.2.1, fun h' hh' hvG => ?_⟩
      by_cases h'eq : h' = h₀
      · rw [h'eq]
      rcases naturalLoop_nested_or_disjoint hG hred D h₀ h' with hsub | hsup | hdisj
      · exact hsub
      · exfalso
        have hh'_in_h₀ : h' ∈ naturalLoop G D h₀ :=
          hsup (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hvG))
        have hv_in_h'0 : v ∈ naturalLoop G₀ D₀ h' := by
          by_contra hv_not0
          rcases hgrow_sub h' v hvG hv_not0 with rfl | ⟨hh₀_in_h', _, _, _⟩
          · exact h'eq rfl
          · exact (naturalLoop_ssubset_of_mem hG hred h'eq hh'_in_h₀).2 (hmono_nl h' hh₀_in_h')
        have hv_anc_h' : IsLoopAncestor state₀ h' v :=
          (hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
            (hasBackEdge_of_mem_naturalLoop hv_in_h'0)).mp hv_in_h'0
        rcases (isLoopAncestor_iff.mp hv_anc_h').cases_tail with hEq | ⟨p, hh'p, hpv⟩
        · exact hh' hEq.symm
        · have hstop_v := hPv.2.2.2
          rw [hpv] at hstop_v
          have hph₀ : IsTreeAncestor D.tree p h₀ := (hisAnc p h₀).mp hstop_v
          have hp_in_h' : p ∈ naturalLoop G D h' :=
            hmono_nl h' (hval₀.mem_naturalLoop_of_isLoopAncestor hG₀ hred₀
              (hasBackEdge_of_mem_naturalLoop hv_in_h'0) (isLoopAncestor_iff.mpr hh'p))
          have hp_in_h₀ : p ∈ naturalLoop G D h₀ := hsup hp_in_h'
          have hh₀p : IsTreeAncestor D.tree h₀ p := isTreeAncestor_of_mem_naturalLoop hred hp_in_h₀
          have hpeq : p = h₀ := isTreeAncestor_antisymm D.arborescence hph₀ hh₀p
          rw [hpeq] at hpv
          exact hpop (hlhv.trans hpv.symm)
      · exact absurd hvG (Set.disjoint_left.mp hdisj hPv.2.1)
    · push Not at hpop
      rw [hpop]
      -- `lh' v = state₀.loopHeaders v`
      by_cases hv_new : v ∈ naturalLoop G D h₀ ∧ v ≠ h₀ ∧ v ∉ naturalLoop G₀ D₀ h₀
      · -- `v ∈ S' \ S_pop`: `v` is strictly inside an inner loop `p` whose header became `some h₀`.
        obtain ⟨p, hlp', hpv⟩ := hS'_complete v hv_new.1 hv_new.2.1 hv_new.2.2
        have hp_ne_v : p ≠ v := by
          intro hEq; subst hEq
          have hmem0 : p ∈ naturalLoop G₀ D₀ h₀ := by
            have h1 : state₀.loopHeaders p = some h₀ := hpop.symm.trans hlp'
            exact (hval₀.mem_naturalLoop_of_loopHeader h1).2
          exact hv_new.2.2 hmem0
        rcases (isLoopAncestor_iff.mp hpv).cases_tail with hEq | ⟨g, hpg, hgv⟩
        · exact absurd hEq.symm hp_ne_v
        · rw [hgv, isImmLoopHeader_some_iff]
          have himm0 := hval₀.immLoopHeader v
          rw [hgv, isImmLoopHeader_some_iff] at himm0
          refine ⟨himm0.1, hmono_nl g himm0.2.1, fun h' hh' hvG => ?_⟩
          by_cases hv_in0 : v ∈ naturalLoop G₀ D₀ h'
          · have hsub0 := himm0.2.2 h' hh' hv_in0
            rcases naturalLoop_nested_or_disjoint hG hred D g h' with hsub | hsup | hdisj
            · exact hsub
            · have hh'_in_g : h' ∈ naturalLoop G D g :=
                hsup (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hvG))
              by_cases hgh' : g = h'
              · rw [hgh']
              · exfalso
                have hg_in_h' : g ∈ naturalLoop G₀ D₀ h' :=
                  hsub0 (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop himm0.2.1))
                exact (naturalLoop_ssubset_of_mem hG hred hgh' (hmono_nl h' hg_in_h')).2 hh'_in_g
            · exact absurd hvG (Set.disjoint_left.mp hdisj (hmono_nl g himm0.2.1))
          · -- `v` newly entered `h'`, so `h' = h₀` or `h₀ ⊂ h'`, and `g ∈ naturalLoop G D h₀`!
            have hg_in_h₀ : g ∈ naturalLoop G D h₀ := by
              by_cases hp0 : state₀.loopHeaders p = some h₀
              · exfalso
                have hback0 := hasBackEdge_of_mem_naturalLoop
                  (hval₀.mem_naturalLoop_of_loopHeader hp0).2
                exact hv_new.2.2 (hval₀.mem_naturalLoop_of_isLoopAncestor hG₀ hred₀ hback0
                  (IsValidLNF.isLoopAncestor_trans (IsValidLNF.isLoopAncestor_of_loopHeader hp0)
                    hpv))
              · have hPp := (hP_pop p (by rw [hlp']; exact Ne.symm hp0)).2
                by_cases hpg_eq : p = g
                · rw [← hpg_eq]; exact hPp.2.1
                · rcases hpg.cases_head with hEq | ⟨c, hpc, _⟩
                  · exact absurd hEq hpg_eq
                  · have hback_p := hasBackEdge_of_mem_naturalLoop
                      (hval₀.mem_naturalLoop_of_loopHeader hpc).2
                    have hg_in_p := hmono_nl p
                      (hval₀.mem_naturalLoop_of_isLoopAncestor hG₀ hred₀ hback_p
                        (isLoopAncestor_iff.mpr hpg))
                    rcases naturalLoop_nested_or_disjoint hG hred D p h₀ with hsub | hsup | hdisj
                    · exact hsub hg_in_p
                    · exfalso
                      have hh₀_in_p := hsup (mem_naturalLoop_self.mpr
                        (hasBackEdge_of_mem_naturalLoop hPp.2.1))
                      exact (naturalLoop_ssubset_of_mem hG hred hPp.1 hPp.2.1).2 hh₀_in_p
                    · exact absurd hPp.2.1 (Set.disjoint_left.mp hdisj
                        (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hg_in_p)))
            have hsub_gh₀ : naturalLoop G D g ⊆ naturalLoop G D h₀ := by
              by_cases hgh₀ : g = h₀
              · rw [hgh₀]
              · exact (naturalLoop_ssubset_of_mem hG hred hgh₀ hg_in_h₀).1.subset
            rcases hgrow_sub h' v hvG hv_in0 with rfl | ⟨hh₀_in_h', hh₀_ne, _, _⟩
            · exact hsub_gh₀
            · exact hsub_gh₀.trans
                (naturalLoop_ssubset_of_mem hG hred hh₀_ne (hmono_nl h' hh₀_in_h')).1.subset
      · -- `v` did not newly enter `naturalLoop G D h₀` (except possibly `v = h₀` itself)
        have hv_same : ∀ h : V, h ≠ v → (v ∈ naturalLoop G D h ↔ v ∈ naturalLoop G₀ D₀ h) := by
          intro h hne
          refine ⟨fun hvG => ?_, fun hv0 => hmono_nl h hv0⟩
          by_contra hv0
          rcases hgrow_sub h v hvG hv0 with rfl | ⟨hh₀_in, _, hvG0, hv0'⟩
          · exact hv_new ⟨hvG, hne.symm, hv0⟩
          · exact hv_new ⟨hvG0, fun hEq => hv0 (hEq ▸ hh₀_in), hv0'⟩
        cases hlv : state₀.loopHeaders v with
        | none =>
          rw [isImmLoopHeader_none_iff]
          intro h hne hvG
          have himm0 := hval₀.immLoopHeader v
          rw [hlv, isImmLoopHeader_none_iff] at himm0
          exact himm0 h hne ((hv_same h hne).mp hvG)
        | some g =>
          rw [isImmLoopHeader_some_iff]
          have himm0 := hval₀.immLoopHeader v
          rw [hlv, isImmLoopHeader_some_iff] at himm0
          refine ⟨himm0.1, hmono_nl g himm0.2.1, fun h' hh' hvG => ?_⟩
          have hv0 : v ∈ naturalLoop G₀ D₀ h' := (hv_same h' hh').mp hvG
          have hsub0 := himm0.2.2 h' hh' hv0
          rcases naturalLoop_nested_or_disjoint hG hred D g h' with hsub | hsup | hdisj
          · exact hsub
          · by_cases hgh' : g = h'
            · rw [hgh']
            · exfalso
              have hh'_in_g := hsup (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hvG))
              have hg_in_h' := hsub0
                (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop himm0.2.1))
              exact (naturalLoop_ssubset_of_mem hG hred hgh' (hmono_nl h' hg_in_h')).2 hh'_in_g
          · exact absurd hvG (Set.disjoint_left.mp hdisj (hmono_nl g himm0.2.1))

/-- Single-step correctness of `addEdgeLNFStep` on `(x, y)` when `insertEdge G₀ x y` is reducible:
returns `some (st', s, p)` with `IsValidLNF (insertEdge G₀ x y) D st'`. -/
theorem addEdgeLNFStep_correct [Fintype V] [DecidableEq V]
    {G₀ : Digraph V} {r x y : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (hred : IsReducible (insertEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (insertEdge G₀ x y) r)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (preds : V → List V) (hpreds : ∀ v w : V, w ∈ preds v ↔ (insertEdge G₀ x y).Adj w v)
    (isAnc : V → V → Bool) (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b) :
    ∃ st' s p,
      addEdgeLNFStep preds isAnc state₀ x y = some (st', s, p) ∧
      IsValidLNF (insertEdge G₀ x y) D st' := by
  let G := insertEdge G₀ x y
  have hG : IsFlowGraph G r := insertEdge_isFlowGraph hG₀ x y
  have hle : G₀ ≤ G := le_insertEdge G₀ x y
  have hback_iff : ∀ {u v : V}, G₀.Adj u v →
      (IsTreeAncestor D.tree v u ↔ IsTreeAncestor D₀.tree v u) := fun huv =>
    isTreeAncestor_iff_of_reducible_supergraph hle hG₀ hred₀ hred D₀ D huv
  have hmono_nl : ∀ h : V, naturalLoop G₀ D₀ h ⊆ naturalLoop G D h :=
    naturalLoop_mono_reducible hG₀ hred₀ hred D₀ D
  by_cases hxy : x = y
  · subst hxy
    rw [addEdgeLNFStep_self]
    have hbe_iff : ∀ h : V, HasBackEdge G D h ↔ HasBackEdge G₀ D₀ h := by
      intro h
      rw [hasBackEdge_iff, hasBackEdge_iff]
      constructor
      · rintro ⟨z, hzh, hzG, hanc⟩
        rcases hzG with hz0 | ⟨rfl, rfl⟩
        · exact ⟨z, hzh, hz0, (hback_iff hz0).mp hanc⟩
        · exact absurd rfl hzh
      · rintro ⟨z, hzh, hz0, hanc⟩
        exact ⟨z, hzh, hle hz0, (hback_iff hz0).mpr hanc⟩
    have hnl_eq : ∀ h : V, naturalLoop G D h = naturalLoop G₀ D₀ h := by
      intro h
      ext v
      refine ⟨fun hv => ?_, fun hv => hmono_nl h hv⟩
      obtain ⟨hbG, hcases⟩ := mem_naturalLoop_iff.mp hv
      rw [mem_naturalLoop_iff]
      refine ⟨(hbe_iff h).mp hbG, ?_⟩
      rcases hcases with rfl | ⟨z, hzh, hzG, hanc, hvz⟩
      · exact Or.inl rfl
      · rcases hzG with hz0 | ⟨rfl, rfl⟩
        · refine Or.inr ⟨z, hzh, hz0, (hback_iff hz0).mp hanc, ?_⟩
          rcases reflTransGen_insertEdge_split hvz with h0 | ⟨_, _, hvx, hxz⟩
          · exact h0
          · exact hvx.trans hxz
        · exact absurd rfl hzh
    refine ⟨_, 1, 0, rfl, ?_⟩
    rw [isValidLNF_iff]
    refine ⟨fun v => ?_, fun v => ?_⟩
    · by_cases hvx : v = x
      · subst hvx
        simp only [Function.update_self]
        rw [hval₀.loopType_eq v]
        cases hlt0 : canonicalLoopType G₀ D₀ v with
        | nonHeader =>
          have ⟨hnb0, _⟩ := canonicalLoopType_eq_nonHeader_iff.mp hlt0
          simp only [beq_self_eq_true, ↓reduceIte]
          exact (canonicalLoopType_eq_selfLoop_iff.mpr
            ⟨fun hb => hnb0 ((hbe_iff v).mp hb), insertEdge_adj_self G₀ v v⟩).symm
        | selfLoop =>
          have ⟨hnb0, _⟩ := canonicalLoopType_eq_selfLoop_iff.mp hlt0
          simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
          exact (canonicalLoopType_eq_selfLoop_iff.mpr
            ⟨fun hb => hnb0 ((hbe_iff v).mp hb), insertEdge_adj_self G₀ v v⟩).symm
        | reducible =>
          have hb0 := canonicalLoopType_eq_reducible_iff.mp hlt0
          simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
          exact (canonicalLoopType_eq_reducible_iff.mpr ((hbe_iff v).mpr hb0)).symm
      · simp only [Function.update_of_ne hvx]
        rw [hval₀.loopType_eq v]
        have hadj_iff : G.Adj v v ↔ G₀.Adj v v := by
          constructor
          · exact fun h => h.elim id (fun ⟨hEq, _⟩ => absurd hEq hvx)
          · exact fun h0 => hle h0
        cases hlt0 : canonicalLoopType G₀ D₀ v with
        | nonHeader =>
          have ⟨hnb, hna⟩ := canonicalLoopType_eq_nonHeader_iff.mp hlt0
          exact (canonicalLoopType_eq_nonHeader_iff.mpr
            ⟨fun hb => hnb ((hbe_iff v).mp hb), fun ha => hna (hadj_iff.mp ha)⟩).symm
        | selfLoop =>
          have ⟨hnb, ha⟩ := canonicalLoopType_eq_selfLoop_iff.mp hlt0
          exact (canonicalLoopType_eq_selfLoop_iff.mpr
            ⟨fun hb => hnb ((hbe_iff v).mp hb), hadj_iff.mpr ha⟩).symm
        | reducible =>
          have hb := canonicalLoopType_eq_reducible_iff.mp hlt0
          exact (canonicalLoopType_eq_reducible_iff.mpr ((hbe_iff v).mpr hb)).symm
    · have himm0 := hval₀.immLoopHeader v
      cases hlv : state₀.loopHeaders v with
      | none =>
        rw [hlv, isImmLoopHeader_none_iff] at himm0
        rw [isImmLoopHeader_none_iff]
        intro h hne; rw [hnl_eq h]; exact himm0 h hne
      | some g =>
        rw [hlv, isImmLoopHeader_some_iff] at himm0
        rw [isImmLoopHeader_some_iff]
        refine ⟨himm0.1, by change v ∈ naturalLoop G D g; rw [hnl_eq]; exact himm0.2.1,
          fun h' hh' hv => ?_⟩
        change v ∈ naturalLoop G D h' at hv
        change naturalLoop G D g ⊆ naturalLoop G D h'
        rw [hnl_eq] at hv
        rw [hnl_eq, hnl_eq]
        exact himm0.2.2 h' hh' hv
  · by_cases hback : isAnc y x = true
    · -- Back-edge case: `x ≠ y` and `IsTreeAncestor D.tree y x`, header `h₀ := y`
      rw [addEdgeLNFStep_back preds isAnc state₀ hxy hback]
      have hanc_yx : IsTreeAncestor D.tree y x := (hisAnc y x).mp hback
      have hbe_iff : ∀ h : V, HasBackEdge G D h ↔ HasBackEdge G₀ D₀ h ∨ h = y := by
        intro h
        rw [hasBackEdge_iff, hasBackEdge_iff]
        constructor
        · rintro ⟨z, hzh, hzG, hanc⟩
          rcases hzG with hz0 | ⟨hzx, hhy⟩
          · exact Or.inl ⟨z, hzh, hz0, (hback_iff hz0).mp hanc⟩
          · exact Or.inr hhy
        · rintro (⟨z, hzh, hz0, hanc⟩ | hhy)
          · exact ⟨z, hzh, hle hz0, (hback_iff hz0).mpr hanc⟩
          · rw [hhy]; exact ⟨x, hxy, insertEdge_adj_self G₀ x y, hanc_yx⟩
      have hlt_spec : ∀ v : V,
          Function.update state₀.loopTypes y .reducible v = canonicalLoopType G D v := by
        intro v
        by_cases hvy : v = y
        · subst hvy
          simp only [Function.update_self]
          exact (canonicalLoopType_eq_reducible_iff.mpr ((hbe_iff v).mpr (Or.inr rfl))).symm
        · simp only [Function.update_of_ne hvy]
          rw [hval₀.loopType_eq v]
          have hbe_v : HasBackEdge G D v ↔ HasBackEdge G₀ D₀ v := by
            rw [hbe_iff v]; exact ⟨fun h => h.resolve_right hvy, Or.inl⟩
          have hadj_v : G.Adj v v ↔ G₀.Adj v v := by
            constructor
            · exact fun h => h.elim id (fun ⟨h1, h2⟩ => absurd (h1.symm.trans h2) hxy)
            · exact fun h0 => hle h0
          cases hlt0 : canonicalLoopType G₀ D₀ v with
          | nonHeader =>
            have ⟨hnb, hna⟩ := canonicalLoopType_eq_nonHeader_iff.mp hlt0
            exact (canonicalLoopType_eq_nonHeader_iff.mpr
              ⟨fun hb => hnb (hbe_v.mp hb), fun ha => hna (hadj_v.mp ha)⟩).symm
          | selfLoop =>
            have ⟨hnb, ha⟩ := canonicalLoopType_eq_selfLoop_iff.mp hlt0
            exact (canonicalLoopType_eq_selfLoop_iff.mpr
              ⟨fun hb => hnb (hbe_v.mp hb), hadj_v.mpr ha⟩).symm
          | reducible =>
            have hb := canonicalLoopType_eq_reducible_iff.mp hlt0
            exact (canonicalLoopType_eq_reducible_iff.mpr (hbe_v.mpr hb)).symm
      have hx_in : x ∈ naturalLoop G D y :=
        mem_naturalLoop_of_backEdge hxy (insertEdge_adj_self G₀ x y) hanc_yx
      have hnew_walk : ∀ v : V,
          v ∈ naturalLoop G D y → v ≠ y → v ∉ naturalLoop G₀ D₀ y →
          Relation.ReflTransGen (fun a b => G₀.Adj a b ∧ a ≠ y ∧ b ≠ y) v x := by
        intro v hvG hv_ne hv0
        obtain ⟨_, hcases⟩ := mem_naturalLoop_iff.mp hvG
        rcases hcases with rfl | ⟨z, hzy, hzG, hanc, hvz⟩
        · exact absurd rfl hv_ne
        · rcases reflTransGen_insertEdge_split hvz with h0 | ⟨_, hyy, _, _⟩
          · rcases hzG with hz0 | ⟨hzx, _⟩
            · exact absurd (mem_naturalLoop_of_reflTransGen h0
                (mem_naturalLoop_of_backEdge hzy hz0 ((hback_iff hz0).mp hanc))) hv0
            · exact hzx ▸ h0
          · exact absurd rfl hyy
      have hgrow_sub : ∀ h v : V,
          v ∈ naturalLoop G D h → v ∉ naturalLoop G₀ D₀ h →
          h = y ∨ (y ∈ naturalLoop G₀ D₀ h ∧ y ≠ h ∧
            v ∈ naturalLoop G D y ∧ v ∉ naturalLoop G₀ D₀ y) := by
        intro h v hvG hv0
        by_cases hhy : h = y
        · exact Or.inl hhy
        · right
          obtain ⟨hbG, hcases⟩ := mem_naturalLoop_iff.mp hvG
          have hb0 : HasBackEdge G₀ D₀ h := ((hbe_iff h).mp hbG).resolve_right hhy
          rcases hcases with rfl | ⟨z, hzh, hzG, hanc, hvz⟩
          · exact absurd (mem_naturalLoop_self.mpr hb0) hv0
          · rcases hzG with hz0 | ⟨_, hhy'⟩
            · rcases reflTransGen_insertEdge_split hvz with h0 | ⟨hxh, hyh, hvx, hyz⟩
              · exact absurd (mem_naturalLoop_of_reflTransGen h0
                  (mem_naturalLoop_of_backEdge hzh hz0 ((hback_iff hz0).mp hanc))) hv0
              · have hy_in0 : y ∈ naturalLoop G₀ D₀ h :=
                  mem_naturalLoop_of_reflTransGen hyz
                    (mem_naturalLoop_of_backEdge hzh hz0 ((hback_iff hz0).mp hanc))
                have hv_not0_y : v ∉ naturalLoop G₀ D₀ y := by
                  intro hvy0
                  exact hv0 ((naturalLoop_ssubset_of_mem hG₀ hred₀ hyh hy_in0).1.subset hvy0)
                have hv_to_x_y :
                    Relation.ReflTransGen (fun a b => G₀.Adj a b ∧ a ≠ y ∧ b ≠ y) v x := by
                  obtain ⟨l, hl, hl_avoid⟩ := reflTransGen_avoid_to_walk
                    (fun hEq => hv0 (by rw [hEq]; exact mem_naturalLoop_self.mpr hb0)) hvx
                  have hy_notin_l : y ∉ l := by
                    intro hy_mem
                    obtain ⟨l₁, _, hl₁, _, hsub1, _, _, _⟩ := hl.split_first hy_mem
                    have hvy_avoid :
                        Relation.ReflTransGen (fun a b => G₀.Adj a b ∧ a ≠ h ∧ b ≠ h) v y :=
                      hl₁.avoid_set_reflTransGen (S := {h})
                        (fun q hq hqh => hl_avoid q (hsub1 q hq) (Set.mem_singleton_iff.mp hqh))
                    exact hv0 (mem_naturalLoop_of_reflTransGen hvy_avoid hy_in0)
                  exact hl.avoid_set_reflTransGen (S := {y})
                    (fun q hq hqy => hy_notin_l (Set.mem_singleton_iff.mp hqy ▸ hq))
                have hv_to_x_y_G :
                    Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ y ∧ b ≠ y) v x :=
                  Relation.ReflTransGen.mono (fun _ _ hs => ⟨hle hs.1, hs.2.1, hs.2.2⟩) _ _
                    hv_to_x_y
                exact ⟨hy_in0, hyh, mem_naturalLoop_of_reflTransGen hv_to_x_y_G hx_in,
                  hv_not0_y⟩
            · exact absurd hhy' hhy
      exact propagateIntoLoop_correct hG₀ hred₀ hred D₀ D hval₀ preds hpreds isAnc hisAnc
        (Function.update state₀.loopTypes y .reducible) hlt_spec hxy hx_in hgrow_sub hnew_walk
    · -- Non-back-edge case: `x ≠ y` and `¬ IsTreeAncestor D.tree y x`
      simp only [Bool.not_eq_true] at hback
      have hnanc_yx : ¬ IsTreeAncestor D.tree y x := fun ha => by
        have ht := (hisAnc y x).mpr ha; rw [ht] at hback; cases hback
      have hbe_iff : ∀ h : V, HasBackEdge G D h ↔ HasBackEdge G₀ D₀ h := by
        intro h
        rw [hasBackEdge_iff, hasBackEdge_iff]
        constructor
        · rintro ⟨z, hzh, hzG, hanc⟩
          rcases hzG with hz0 | ⟨rfl, rfl⟩
          · exact ⟨z, hzh, hz0, (hback_iff hz0).mp hanc⟩
          · exact absurd hanc hnanc_yx
        · rintro ⟨z, hzh, hz0, hanc⟩
          exact ⟨z, hzh, hle hz0, (hback_iff hz0).mpr hanc⟩
      have hlt_eq : ∀ v : V, state₀.loopTypes v = canonicalLoopType G D v := by
        intro v
        rw [hval₀.loopType_eq v]
        have hadj_v : G.Adj v v ↔ G₀.Adj v v := by
          constructor
          · exact fun h => h.elim id (fun ⟨h1, h2⟩ => absurd (h1.symm.trans h2) hxy)
          · exact fun h0 => hle h0
        cases hlt0 : canonicalLoopType G₀ D₀ v with
        | nonHeader =>
          have ⟨hnb, hna⟩ := canonicalLoopType_eq_nonHeader_iff.mp hlt0
          exact (canonicalLoopType_eq_nonHeader_iff.mpr
            ⟨fun hb => hnb ((hbe_iff v).mp hb), fun ha => hna (hadj_v.mp ha)⟩).symm
        | selfLoop =>
          have ⟨hnb, ha⟩ := canonicalLoopType_eq_selfLoop_iff.mp hlt0
          exact (canonicalLoopType_eq_selfLoop_iff.mpr
            ⟨fun hb => hnb ((hbe_iff v).mp hb), hadj_v.mpr ha⟩).symm
        | reducible =>
          have hb := canonicalLoopType_eq_reducible_iff.mp hlt0
          exact (canonicalLoopType_eq_reducible_iff.mpr ((hbe_iff v).mpr hb)).symm
      cases hly : state₀.loopHeaders y with
      | none =>
        rw [addEdgeLNFStep_nonBack_none preds isAnc state₀ hxy hback hly]
        have hnl_eq : ∀ h : V, naturalLoop G D h = naturalLoop G₀ D₀ h := by
          intro h
          ext v
          refine ⟨fun hvG => ?_, fun hv0 => hmono_nl h hv0⟩
          obtain ⟨hbG, hcases⟩ := mem_naturalLoop_iff.mp hvG
          have hb0 := (hbe_iff h).mp hbG
          rcases hcases with rfl | ⟨z, hzh, hzG, hanc, hvz⟩
          · exact mem_naturalLoop_self.mpr hb0
          · rcases hzG with hz0 | ⟨rfl, rfl⟩
            · rcases reflTransGen_insertEdge_split hvz with h0 | ⟨_, hyh, _, hyz⟩
              · exact mem_naturalLoop_of_reflTransGen h0
                  (mem_naturalLoop_of_backEdge hzh hz0 ((hback_iff hz0).mp hanc))
              · exfalso
                have himm_y := hval₀.immLoopHeader y
                rw [hly, isImmLoopHeader_none_iff] at himm_y
                exact himm_y h hyh.symm (mem_naturalLoop_of_reflTransGen hyz
                  (mem_naturalLoop_of_backEdge hzh hz0 ((hback_iff hz0).mp hanc)))
            · exact absurd hanc hnanc_yx
        refine ⟨state₀, 1, 0, rfl, ?_⟩
        rw [isValidLNF_iff]
        refine ⟨hlt_eq, fun v => ?_⟩
        have himm0 := hval₀.immLoopHeader v
        cases hlv : state₀.loopHeaders v with
        | none =>
          rw [hlv, isImmLoopHeader_none_iff] at himm0
          rw [isImmLoopHeader_none_iff]
          intro h hne; rw [hnl_eq h]; exact himm0 h hne
        | some g =>
          rw [hlv, isImmLoopHeader_some_iff] at himm0
          rw [isImmLoopHeader_some_iff]
          refine ⟨himm0.1, by change v ∈ naturalLoop G D g; rw [hnl_eq]; exact himm0.2.1,
            fun h' hh' hv => ?_⟩
          change v ∈ naturalLoop G D h' at hv
          change naturalLoop G D g ⊆ naturalLoop G D h'
          rw [hnl_eq] at hv
          rw [hnl_eq, hnl_eq]
          exact himm0.2.2 h' hh' hv
      | some h₀ =>
        have hy_imm := hval₀.immLoopHeader y
        rw [hly, isImmLoopHeader_some_iff] at hy_imm
        by_cases hxh₀ : x = h₀
        · subst hxh₀
          have hanc_xx : isAnc x x = true := (hisAnc x x).mpr (isTreeAncestor_refl D.tree x)
          rw [addEdgeLNFStep_nonBack_some_eq preds isAnc state₀ hxy hback hly hanc_xx]
          have hnl_eq : ∀ h : V, naturalLoop G D h = naturalLoop G₀ D₀ h := by
            intro h
            ext v
            refine ⟨fun hvG => ?_, fun hv0 => hmono_nl h hv0⟩
            obtain ⟨hbG, hcases⟩ := mem_naturalLoop_iff.mp hvG
            have hb0 := (hbe_iff h).mp hbG
            rcases hcases with rfl | ⟨z, hzh, hzG, hanc, hvz⟩
            · exact mem_naturalLoop_self.mpr hb0
            · rcases hzG with hz0 | ⟨rfl, rfl⟩
              · rcases reflTransGen_insertEdge_split hvz with h0 | ⟨hxh, hyh, hvx, hyz⟩
                · exact mem_naturalLoop_of_reflTransGen h0
                    (mem_naturalLoop_of_backEdge hzh hz0 ((hback_iff hz0).mp hanc))
                · have hy_in_h : y ∈ naturalLoop G₀ D₀ h :=
                    mem_naturalLoop_of_reflTransGen hyz
                      (mem_naturalLoop_of_backEdge hzh hz0 ((hback_iff hz0).mp hanc))
                  have hx_in_h : x ∈ naturalLoop G₀ D₀ h :=
                    hy_imm.2.2 h hyh.symm hy_in_h
                      (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hy_imm.2.1))
                  exact mem_naturalLoop_of_reflTransGen hvx hx_in_h
              · exact absurd hanc hnanc_yx
          refine ⟨state₀, 1, 0, rfl, ?_⟩
          rw [isValidLNF_iff]
          refine ⟨hlt_eq, fun v => ?_⟩
          have himm0 := hval₀.immLoopHeader v
          cases hlv : state₀.loopHeaders v with
          | none =>
            rw [hlv, isImmLoopHeader_none_iff] at himm0
            rw [isImmLoopHeader_none_iff]
            intro h hne; rw [hnl_eq h]; exact himm0 h hne
          | some g =>
            rw [hlv, isImmLoopHeader_some_iff] at himm0
            rw [isImmLoopHeader_some_iff]
            refine ⟨himm0.1, by change v ∈ naturalLoop G D g; rw [hnl_eq]; exact himm0.2.1,
              fun h' hh' hv => ?_⟩
            change v ∈ naturalLoop G D h' at hv
            change naturalLoop G D g ⊆ naturalLoop G D h'
            rw [hnl_eq] at hv
            rw [hnl_eq, hnl_eq]
            exact himm0.2.2 h' hh' hv
        · have hx_in : x ∈ naturalLoop G D h₀ :=
            mem_naturalLoop_of_adj_ne (insertEdge_adj_self G₀ x y) (hmono_nl h₀ hy_imm.2.1)
              hy_imm.1.symm hxh₀
          have hanc_h₀x : isAnc h₀ x = true :=
            (hisAnc h₀ x).mpr (isTreeAncestor_of_mem_naturalLoop hred hx_in)
          rw [addEdgeLNFStep_nonBack_some_ne preds isAnc state₀ hxy hback hly hanc_h₀x hxh₀]
          have hnew_walk : ∀ v : V,
              v ∈ naturalLoop G D h₀ → v ≠ h₀ → v ∉ naturalLoop G₀ D₀ h₀ →
              Relation.ReflTransGen (fun a b => G₀.Adj a b ∧ a ≠ h₀ ∧ b ≠ h₀) v x := by
            intro v hvG hv_ne hv0
            obtain ⟨_, hcases⟩ := mem_naturalLoop_iff.mp hvG
            rcases hcases with rfl | ⟨z, hzh, hzG, hanc, hvz⟩
            · exact absurd rfl hv_ne
            · rcases hzG with hz0 | ⟨rfl, rfl⟩
              · rcases reflTransGen_insertEdge_split hvz with h0 | ⟨_, _, hvx, _⟩
                · exact absurd (mem_naturalLoop_of_reflTransGen h0
                    (mem_naturalLoop_of_backEdge hzh hz0 ((hback_iff hz0).mp hanc))) hv0
                · exact hvx
              · exact absurd hanc hnanc_yx
          have hgrow_sub : ∀ h v : V,
              v ∈ naturalLoop G D h → v ∉ naturalLoop G₀ D₀ h →
              h = h₀ ∨ (h₀ ∈ naturalLoop G₀ D₀ h ∧ h₀ ≠ h ∧
                v ∈ naturalLoop G D h₀ ∧ v ∉ naturalLoop G₀ D₀ h₀) := by
            intro h v hvG hv0
            by_cases hhh₀ : h = h₀
            · exact Or.inl hhh₀
            · right
              obtain ⟨hbG, hcases⟩ := mem_naturalLoop_iff.mp hvG
              have hb0 := (hbe_iff h).mp hbG
              rcases hcases with rfl | ⟨z, hzh, hzG, hanc, hvz⟩
              · exact absurd (mem_naturalLoop_self.mpr hb0) hv0
              · rcases hzG with hz0 | ⟨rfl, rfl⟩
                · rcases reflTransGen_insertEdge_split hvz with h0 | ⟨hxh, hyh, hvx, hyz⟩
                  · exact absurd (mem_naturalLoop_of_reflTransGen h0
                      (mem_naturalLoop_of_backEdge hzh hz0 ((hback_iff hz0).mp hanc))) hv0
                  · have hy_in_h : y ∈ naturalLoop G₀ D₀ h :=
                      mem_naturalLoop_of_reflTransGen hyz
                        (mem_naturalLoop_of_backEdge hzh hz0 ((hback_iff hz0).mp hanc))
                    have hsub_h₀h : naturalLoop G₀ D₀ h₀ ⊆ naturalLoop G₀ D₀ h :=
                      hy_imm.2.2 h hyh.symm hy_in_h
                    have hh₀_in_h : h₀ ∈ naturalLoop G₀ D₀ h :=
                      hsub_h₀h
                        (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hy_imm.2.1))
                    have hv_not0_h₀ : v ∉ naturalLoop G₀ D₀ h₀ := fun h1 => hv0 (hsub_h₀h h1)
                    have hv_to_x_h₀ :
                        Relation.ReflTransGen (fun a b => G₀.Adj a b ∧ a ≠ h₀ ∧ b ≠ h₀) v x := by
                      obtain ⟨l, hl, hl_avoid⟩ := reflTransGen_avoid_to_walk
                        (fun hEq => hv0 (by rw [hEq]; exact mem_naturalLoop_self.mpr hb0)) hvx
                      have hh₀_notin_l : h₀ ∉ l := by
                        intro hh₀_mem
                        obtain ⟨l₁, _, hl₁, _, hsub1, _, _, _⟩ := hl.split_first hh₀_mem
                        have hvh₀_avoid :
                            Relation.ReflTransGen (fun a b => G₀.Adj a b ∧ a ≠ h ∧ b ≠ h) v h₀ :=
                          hl₁.avoid_set_reflTransGen (S := {h})
                            (fun q hq hqh => hl_avoid q (hsub1 q hq) (Set.mem_singleton_iff.mp hqh))
                        exact hv0 (mem_naturalLoop_of_reflTransGen hvh₀_avoid hh₀_in_h)
                      exact hl.avoid_set_reflTransGen (S := {h₀})
                        (fun q hq hqh₀ => hh₀_notin_l (Set.mem_singleton_iff.mp hqh₀ ▸ hq))
                    have hv_to_x_h₀_G :
                        Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ h₀ ∧ b ≠ h₀) v x :=
                      Relation.ReflTransGen.mono (fun _ _ hs => ⟨hle hs.1, hs.2.1, hs.2.2⟩) _ _
                        hv_to_x_h₀
                    exact ⟨hh₀_in_h, Ne.symm hhh₀,
                      mem_naturalLoop_of_reflTransGen hv_to_x_h₀_G hx_in, hv_not0_h₀⟩
                · exact absurd hanc hnanc_yx
          exact propagateIntoLoop_correct hG₀ hred₀ hred D₀ D hval₀ preds hpreds isAnc hisAnc
            state₀.loopTypes hlt_eq hxh₀ hx_in hgrow_sub hnew_walk

/-- **Theorem 4.2 (reducible direction)**: whenever `insertEdge G₀ x y` is reducible, repaired
Algorithm 2 (`addEdgeLNF`) succeeds and yields the valid Havlak LNF for `(insertEdge G₀ x y, D)`. -/
theorem addEdgeLNF_correct [Fintype V] [DecidableEq V]
    {G₀ : Digraph V} {r x y : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (hred : IsReducible (insertEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (insertEdge G₀ x y) r)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (preds : V → List V) (hpreds : ∀ v w : V, w ∈ preds v ↔ (insertEdge G₀ x y).Adj w v)
    (isAnc₀ isAnc : V → V → Bool)
    (hisAnc₀ : ∀ a b : V, isAnc₀ a b = true ↔ IsTreeAncestor D₀.tree a b)
    (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    (coneEdges : List (V × V))
    (hcone_mem : ∀ e ∈ coneEdges, (insertEdge G₀ x y).Adj e.1 e.2) :
    ∃ state' : LNFState V,
      addEdgeLNF preds isAnc₀ isAnc (decide (D₀.classifyEdge x y = .forwardCross))
        coneEdges state₀ x y = some state' ∧
      IsValidLNF (insertEdge G₀ x y) D state' := by
  let G := insertEdge G₀ x y
  have hG : IsFlowGraph G r := insertEdge_isFlowGraph hG₀ x y
  obtain ⟨st₁, s₁, p₁, hstep₁, hval₁⟩ :=
    addEdgeLNFStep_correct hG₀ hred₀ hred D₀ D hval₀ preds hpreds isAnc hisAnc
  refine ⟨st₁, ?_, hval₁⟩
  have hfold_cons :
      List.foldl (fun acc e => match acc with
        | none => none
        | some st => (addEdgeLNFStep preds isAnc st e.1 e.2).map (·.1))
        (some state₀) ((x, y) :: coneEdges) = some st₁ := by
    simp only [List.foldl_cons, hstep₁, Option.map_some]
    exact foldl_addEdgeLNFStep_idempotent hG hred D hval₁ preds isAnc hisAnc coneEdges hcone_mem
  by_cases hfc : D₀.classifyEdge x y = .forwardCross
  · simp only [hfc, decide_true]
    have hpre : x = y ∨ state₀.loopHeaders y = none ∨
        ∃ h₀ : V, state₀.loopHeaders y = some h₀ ∧ isAnc₀ h₀ x = true := by
      cases hly : state₀.loopHeaders y with
      | none => exact Or.inr (Or.inl rfl)
      | some h₀ =>
        right; right
        refine ⟨h₀, rfl, ?_⟩
        by_contra hnot
        have hnotAnc : ¬ IsTreeAncestor D₀.tree h₀ x := fun ha => hnot ((hisAnc₀ h₀ x).mpr ha)
        exact not_isReducible_insertEdge_of_preCheck_false hG₀ hred₀ D₀ hval₀ hly hnotAnc hred
    rw [addEdgeLNF_eq_foldl_true preds isAnc₀ isAnc coneEdges state₀ hpre]
    exact hfold_cons
  · simp only [hfc, decide_false, addEdgeLNF_eq_foldl_false, hstep₁, Option.map_some]

end ReducibleCase

end Papers.arxiv_2604_13664
