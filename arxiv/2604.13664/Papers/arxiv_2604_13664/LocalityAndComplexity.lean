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
public import Papers.arxiv_2604_13664.DecrementalHelpers
public import Papers.arxiv_2604_13664.DecrementalOuter
public import Papers.arxiv_2604_13664.Decremental

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Locality of Change and Localized Complexity Bounds (`arXiv:2604.13664`, Prop. 4.1 & Sec. 5)

This module proves the repaired **Proposition 4.1** (incremental and decremental locality of
change) and the **Section 5** localized complexity bounds (exact step and predecessor-inspection
counts) for both `addEdgeLNF` and `removeEdgeLNF`.

## Main results

* `Papers.arxiv_2604_13664.addEdgeLNFStep_work_and_locality`: exact step/predecessor work and
  structural mutation locality of a single `addEdgeLNFStep`.
* `Papers.arxiv_2604_13664.locality_of_change_addEdgeLNF`: repaired Proposition 4.1 for
  reducible edge insertions.
* `Papers.arxiv_2604_13664.locality_of_change_removeEdgeLNF`: repaired Proposition 4.1 for
  edge deletions.
* `Papers.arxiv_2604_13664.addEdgeLNFWork_eq` and
  `Papers.arxiv_2604_13664.addEdgeLNFWork_of_preCheck_false`: Section 5 exact work identities
  for repaired Algorithm 2 (`addEdgeLNF`).
* `Papers.arxiv_2604_13664.decOuterLoop_work_spec`,
  `Papers.arxiv_2604_13664.removeEdgeLNFWork_earlyReturn`, and
  `Papers.arxiv_2604_13664.removeEdgeLNFWork_resolved_bound`: Section 5 localized work bounds
  for Algorithm 3 (`removeEdgeLNF`).
-/

public section

namespace Papers.arxiv_2604_13664

section Locality

variable {V : Type*}

private lemma propagateIntoLoop_work_and_locality [Fintype V] [DecidableEq V]
    (preds : V → List V) (isAnc : V → V → Bool)
    (state state' : LNFState V) (h : V) (lt : V → LoopType) (a : V) (s p : ℕ)
    (hres : propagateIntoLoop preds isAnc (Fintype.card V) state h lt a = some (state', s, p)) :
    state'.loopTypes = lt ∧
      (∀ u : V, state'.loopHeaders u ≠ state.loopHeaders u →
        state'.loopHeaders u = some h ∧ state.loopHeaders u ≠ some h ∧ isAnc h u = true) ∧
      s = (Finset.univ.filter fun u : V => state'.loopHeaders u ≠ state.loopHeaders u).card + 1 ∧
      p = ∑ u ∈ Finset.univ.filter (fun u : V => state'.loopHeaders u ≠ state.loopHeaders u),
        (preds u).length := by
  set a' := findLoopHead state.loopHeaders isAnc (Fintype.card V) a h
  by_cases hanc : isAnc h a' = true
  · by_cases hstop : (a' == h || state.loopHeaders a' == some h) = true
    · rw [propagateIntoLoop_eq_of_stop preds isAnc (Fintype.card V) state h lt a hanc hstop] at hres
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl, rfl⟩ := hres
      exact ⟨rfl, fun _ hne => absurd rfl hne, by simp, by simp⟩
    · simp only [Bool.not_eq_true] at hstop
      rw [propagateIntoLoop_eq_of_bfs preds isAnc (Fintype.card V) state h lt a hanc hstop] at hres
      cases hbfs : addEdgeWorklistLoop preds isAnc (Fintype.card V) h
          (Fintype.card V * Fintype.card V + Fintype.card V + 2) [a'] state.loopHeaders 0 0 with
      | none => rw [hbfs] at hres; cases hres
      | some res =>
        rcases res with ⟨lh', s', p'⟩
        rw [hbfs] at hres
        simp only [Option.some.injEq, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl, rfl⟩ := hres
        have hfuel : remCount state.loopHeaders h + 1 ≤
            Fintype.card V * Fintype.card V + Fintype.card V + 2 := by
          have hle := remCount_le_card state.loopHeaders h
          nlinarith
        have hne_a' : state.loopHeaders a' ≠ some h := fun hEq => by simp [hEq] at hstop
        obtain ⟨_, _, hdiff, _, hs', hp'⟩ := addEdgeWorklistLoop_spec preds isAnc (Fintype.card V) h
          _ [a'] state.loopHeaders lh' 0 s' 0 p' hfuel (List.nodup_singleton a')
          (fun u hu => by rw [List.mem_singleton.mp hu]; exact hne_a')
          (fun u hu => by rw [List.mem_singleton.mp hu]; exact hanc) hbfs
        have hfilt : Finset.univ.filter (fun u : V => lh' u ≠ state.loopHeaders u) =
            Finset.univ.filter (fun u : V => lh' u = some h ∧ state.loopHeaders u ≠ some h) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hne => ⟨(hdiff u hne).1, (hdiff u hne).2.1⟩,
            fun ⟨h1, h2⟩ hEq => h2 (hEq.symm.trans h1)⟩
        refine ⟨rfl, hdiff, ?_, ?_⟩
        · rw [hfilt, hs']; omega
        · rw [hfilt, hp']; omega
  · simp only [Bool.not_eq_true] at hanc
    rw [propagateIntoLoop_eq_none_of_not_isAnc preds isAnc (Fintype.card V) state h lt a hanc]
      at hres
    cases hres

/-- Exact work count and structural locality of a single successful `addEdgeLNFStep` call. -/
theorem addEdgeLNFStep_work_and_locality [Fintype V] [DecidableEq V]
    (preds : V → List V) (isAnc : V → V → Bool)
    (state state' : LNFState V) (a b : V) (s p : ℕ)
    (hres : addEdgeLNFStep preds isAnc state a b = some (state', s, p)) :
    s = (Finset.univ.filter fun u : V => state'.loopHeaders u ≠ state.loopHeaders u).card + 1 ∧
      p = ∑ u ∈ Finset.univ.filter (fun u : V => state'.loopHeaders u ≠ state.loopHeaders u),
        (preds u).length ∧
      (a = b → state'.loopHeaders = state.loopHeaders ∧
        ∀ v : V, v ≠ a → state'.loopTypes v = state.loopTypes v) ∧
      (a ≠ b → isAnc b a = true →
        (∀ v : V, v ≠ b → state'.loopTypes v = state.loopTypes v) ∧
        ∀ u : V, state'.loopHeaders u ≠ state.loopHeaders u → state'.loopHeaders u = some b) ∧
      (a ≠ b → isAnc b a = false →
        state'.loopTypes = state.loopTypes ∧
        (state.loopHeaders b = none → state' = state) ∧
        ∀ h₀ : V, state.loopHeaders b = some h₀ →
          ∀ u : V, state'.loopHeaders u ≠ state.loopHeaders u →
            state'.loopHeaders u = some h₀) := by
  by_cases hab : a = b
  · subst hab
    rw [addEdgeLNFStep_self] at hres
    simp only [Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl, rfl⟩ := hres
    exact ⟨by simp, by simp, fun _ => ⟨rfl, fun v hva => Function.update_of_ne hva _ _⟩,
      fun h => absurd rfl h, fun h => absurd rfl h⟩
  · by_cases hback : isAnc b a = true
    · rw [addEdgeLNFStep_back preds isAnc state hab hback] at hres
      obtain ⟨hlt, hdiff, hs, hp⟩ := propagateIntoLoop_work_and_locality preds isAnc state state' b
        (Function.update state.loopTypes b .reducible) a s p hres
      refine ⟨hs, hp, fun h => absurd h hab,
        fun _ _ => ⟨fun v hvb => by rw [hlt, Function.update_of_ne hvb],
          fun u hu => (hdiff u hu).1⟩,
        (fun _ hf => by rw [hback] at hf; cases hf)⟩
    · simp only [Bool.not_eq_true] at hback
      cases hlb : state.loopHeaders b with
      | none =>
        rw [addEdgeLNFStep_nonBack_none preds isAnc state hab hback hlb] at hres
        simp only [Option.some.injEq, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl, rfl⟩ := hres
        exact ⟨by simp, by simp, fun h => absurd h hab,
          (fun _ ht => by rw [hback] at ht; cases ht),
          fun _ _ => ⟨rfl, fun _ => rfl, (fun _ hh₀ => by cases hh₀)⟩⟩
      | some h₀ =>
        by_cases hanc_h : isAnc h₀ a = true
        · by_cases hah : a = h₀
          · subst hah
            rw [addEdgeLNFStep_nonBack_some_eq preds isAnc state hab hback hlb hanc_h] at hres
            simp only [Option.some.injEq, Prod.mk.injEq] at hres
            obtain ⟨rfl, rfl, rfl⟩ := hres
            exact ⟨by simp, by simp, fun h => absurd h hab,
              (fun _ ht => by rw [hback] at ht; cases ht),
              fun _ _ => ⟨rfl, (fun hn => by cases hn),
                fun _ _ _ hne => absurd rfl hne⟩⟩
          · rw [addEdgeLNFStep_nonBack_some_ne preds isAnc state hab hback hlb hanc_h hah] at hres
            obtain ⟨hlt, hdiff, hs, hp⟩ := propagateIntoLoop_work_and_locality preds isAnc state
              state' h₀ state.loopTypes a s p hres
            refine ⟨hs, hp, fun h => absurd h hab,
              (fun _ ht => by rw [hback] at ht; cases ht),
              fun _ _ => ⟨hlt, (fun hn => by cases hn), fun h₁ hh₁ u hu => ?_⟩⟩
            have hEq : h₁ = h₀ := Option.some.inj hh₁.symm
            subst hEq
            exact (hdiff u hu).1
        · simp only [Bool.not_eq_true] at hanc_h
          rw [addEdgeLNFStep_nonBack_some_not_isAnc preds isAnc state hab hback hlb hanc_h] at hres
          cases hres

/-- **Repaired Proposition 4.1 (incremental locality of change)**: on any reducible edge insertion
`(x, y)`, `addEdgeLNF` confines all `loopTypes` and `loopHeaders` mutations strictly to the newly
enlarged natural loop body `naturalLoop G D h \ ({h} ∪ naturalLoop G₀ D₀ h) ⊆ T_D(h)` of the single
affected header `h` (namely `y` for a back edge, or `state₀.loopHeaders y` for a non-back edge into
an existing loop); non-back edges targeting a non-loop vertex leave `state₀` completely unchanged,
and self-loops alter only `loopTypes x`. -/
theorem locality_of_change_addEdgeLNF [Fintype V] [DecidableEq V]
    {G₀ : Digraph V} {r x y : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (hred : IsReducible (insertEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (insertEdge G₀ x y) r)
    {state₀ state' : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (preds : V → List V) (hpreds : ∀ v w : V, w ∈ preds v ↔ (insertEdge G₀ x y).Adj w v)
    (isAnc₀ isAnc : V → V → Bool)
    (hisAnc₀ : ∀ a b : V, isAnc₀ a b = true ↔ IsTreeAncestor D₀.tree a b)
    (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    (coneEdges : List (V × V))
    (hcone_mem : ∀ e ∈ coneEdges, (insertEdge G₀ x y).Adj e.1 e.2)
    (hres : addEdgeLNF preds isAnc₀ isAnc (decide (D₀.classifyEdge x y = .forwardCross))
      coneEdges state₀ x y = some state') :
    (x = y → state'.loopHeaders = state₀.loopHeaders ∧
      ∀ v : V, v ≠ x → state'.loopTypes v = state₀.loopTypes v) ∧
    (x ≠ y → IsTreeAncestor D.tree y x →
      (∀ v : V, v ≠ y → state'.loopTypes v = state₀.loopTypes v) ∧
      ∀ v : V, state'.loopHeaders v ≠ state₀.loopHeaders v →
        state'.loopHeaders v = some y ∧ v ∈ naturalLoop (insertEdge G₀ x y) D y ∧
          v ≠ y ∧ v ∉ naturalLoop G₀ D₀ y ∧ IsTreeAncestor D.tree y v) ∧
    (x ≠ y → ¬ IsTreeAncestor D.tree y x →
      state'.loopTypes = state₀.loopTypes ∧
      (state₀.loopHeaders y = none → state' = state₀) ∧
      ∀ h₀ : V, state₀.loopHeaders y = some h₀ →
        ∀ v : V, state'.loopHeaders v ≠ state₀.loopHeaders v →
          state'.loopHeaders v = some h₀ ∧ v ∈ naturalLoop (insertEdge G₀ x y) D h₀ ∧
            v ≠ h₀ ∧ v ∉ naturalLoop G₀ D₀ h₀ ∧ IsTreeAncestor D.tree h₀ v) := by
  let G := insertEdge G₀ x y
  have hle : G₀ ≤ G := le_insertEdge G₀ x y
  have hG : IsFlowGraph G r := insertEdge_isFlowGraph hG₀ x y
  obtain ⟨st₁, hst₁, hval₁⟩ := addEdgeLNF_correct hG₀ hred₀ hred D₀ D hval₀
    preds hpreds isAnc₀ isAnc hisAnc₀ hisAnc coneEdges hcone_mem
  have hEq : state' = st₁ := Option.some.inj (hres.symm.trans hst₁)
  subst state'
  obtain ⟨st₂, s₂, p₂, hstep₂, hval₂⟩ :=
    addEdgeLNFStep_correct hG₀ hred₀ hred D₀ D hval₀ preds hpreds isAnc hisAnc
  have hst_eq : st₂ = st₁ := hval₂.ext hG hred hval₁
  subst st₂
  obtain ⟨_, _, hself, hback, hnonback⟩ :=
    addEdgeLNFStep_work_and_locality preds isAnc state₀ st₁ x y s₂ p₂ hstep₂
  have hnot_old : ∀ h v : V, st₁.loopHeaders v ≠ state₀.loopHeaders v →
      st₁.loopHeaders v = some h →
      v ∈ naturalLoop G D h ∧ v ≠ h ∧ v ∉ naturalLoop G₀ D₀ h ∧ IsTreeAncestor D.tree h v := by
    intro h v hchg hlh'
    obtain ⟨hhv, hv_in⟩ := hval₁.mem_naturalLoop_of_loopHeader hlh'
    have hanc := isTreeAncestor_of_mem_naturalLoop hred hv_in
    refine ⟨hv_in, Ne.symm hhv, ?_, hanc⟩
    intro hv_in0
    have himm0 := hval₀.immLoopHeader v
    cases hlv : state₀.loopHeaders v with
    | none =>
      rw [hlv, isImmLoopHeader_none_iff] at himm0
      exact himm0 h hhv hv_in0
    | some g =>
      by_cases hgh : g = h
      · exact hchg (hlh'.trans (hgh ▸ hlv.symm))
      · rw [hlv, isImmLoopHeader_some_iff] at himm0
        have hsub0 := himm0.2.2 h hhv hv_in0
        have hg_in_h0 : g ∈ naturalLoop G₀ D₀ h :=
          hsub0 (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop himm0.2.1))
        have hdom_hg : Dominates G r h g :=
          naturalLoop_dominates_of_reducible_supergraph hle hG₀ hred₀ hred D₀ D hg_in_h0
        have hv_in_g : v ∈ naturalLoop G D g := by
          obtain ⟨_, hcs⟩ := mem_naturalLoop_iff.mp himm0.2.1
          rcases hcs with hvg | ⟨z, hzg, hz0, hanc0, hvz⟩
          · exact absurd hvg.symm himm0.1
          · have hancG := (isTreeAncestor_iff_of_reducible_supergraph hle hG₀ hred₀ hred D₀ D
              hz0).mpr hanc0
            exact mem_naturalLoop_of_reflTransGen
              (Relation.ReflTransGen.mono (fun _ _ e => ⟨hle e.1, e.2⟩) _ _ hvz)
              (mem_naturalLoop_of_backEdge hzg (hle hz0) hancG)
        have himm1 := hval₁.immLoopHeader v
        rw [hlh', isImmLoopHeader_some_iff] at himm1
        have hh_in_g : h ∈ naturalLoop G D g :=
          himm1.2.2 g himm0.1 hv_in_g
            (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop himm1.2.1))
        have hdom_gh : Dominates G r g h := header_dominates_of_mem_naturalLoop hred hh_in_g
        exact hgh (dominates_antisymm (hG.reachable h) hdom_gh hdom_hg)
  refine ⟨hself, fun hxy hanc_yx => ?_, fun hxy hnanc_yx => ?_⟩
  · obtain ⟨hlt, hch⟩ := hback hxy ((hisAnc y x).mpr hanc_yx)
    exact ⟨hlt, fun v hv => ⟨hch v hv, hnot_old y v hv (hch v hv)⟩⟩
  · have hf : isAnc y x = false := by
      cases h0 : isAnc y x
      · rfl
      · exact absurd ((hisAnc y x).mp h0) hnanc_yx
    obtain ⟨hlt, hnone, hsome⟩ := hnonback hxy hf
    exact ⟨hlt, hnone, fun h₀ hh₀ v hv =>
      ⟨hsome h₀ hh₀ v hv, hnot_old h₀ v hv (hsome h₀ hh₀ v hv)⟩⟩

/-- **Repaired Proposition 4.1 (decremental locality of change)**: after deleting an edge `(x, y)`
of a reducible flow graph `(G₀, r)` via Algorithm 3 (`removeEdgeLNF`), either `state' = state₀`,
or `x = y` and only `loopTypes x` can change, or there is a unique innermost affected loop header
`h` (`h ≠ x`, `x, y ∈ naturalLoop G₀ D₀ h`) such that only `loopTypes h` and `loopHeaders v` for
vertices `v` with `state₀.loopHeaders v = some h` (hence strictly inside `naturalLoop G₀ D₀ h` and
in `T_{D₀}(h) ∩ T_D(h)`) can change. -/
theorem locality_of_change_removeEdgeLNF [Fintype V] [DecidableEq V]
    {G₀ : Digraph V} {r x y : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (hxy0 : G₀.Adj x y) (hG : IsFlowGraph (deleteEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (deleteEdge G₀ x y) r)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (preds : V → List V) (hpreds : ∀ v w : V, w ∈ preds v ↔ (deleteEdge G₀ x y).Adj w v)
    (isAnc : V → V → Bool) (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    (isFwd : V → V → Bool)
    (hisFwd : ∀ a b : V, isFwd a b = true ↔ IsTreeAncestor D.tree a b ∧ a ≠ b)
    (isBackCross : V → V → Bool)
    (hisBackCross : ∀ a b : V, isBackCross a b = true ↔ D.classifyEdge a b = .backCross) :
    let state' := removeEdgeLNF preds isAnc isFwd isBackCross state₀ x y
    state' = state₀ ∨
      (x = y ∧ state'.loopHeaders = state₀.loopHeaders ∧
        ∀ v : V, v ≠ x → state'.loopTypes v = state₀.loopTypes v) ∨
      ∃ h : V, h ≠ x ∧ x ∈ naturalLoop G₀ D₀ h ∧ y ∈ naturalLoop G₀ D₀ h ∧
        (∀ v : V, v ≠ h → state'.loopTypes v = state₀.loopTypes v) ∧
        ∀ v : V, state'.loopHeaders v ≠ state₀.loopHeaders v →
          state₀.loopHeaders v = some h ∧ v ∈ naturalLoop G₀ D₀ h ∧ v ≠ h ∧
            IsTreeAncestor D₀.tree h v ∧ IsTreeAncestor D.tree h v := by
  classical
  let G := deleteEdge G₀ x y
  have hle : G ≤ G₀ := deleteEdge_le G₀ x y
  have hred : IsReducible G r := hred₀.anti hle
  set state' := removeEdgeLNF preds isAnc isFwd isBackCross state₀ x y
  have hval : IsValidLNF G D state' := removeEdgeLNF_correct hG₀ hred₀ hxy0 hG D₀ D hval₀
    preds hpreds isAnc hisAnc isFwd hisFwd isBackCross hisBackCross
  have hbe_iff : ∀ {u v : V}, G.Adj u v →
      (IsTreeAncestor D.tree v u ↔ IsTreeAncestor D₀.tree v u) :=
    fun huv => deleteEdge_backEdge_iff hred₀ hG D₀ D huv
  by_cases hxy : x = y
  · right; left
    subst hxy
    have hhb : ∀ g : V, HasBackEdge G D g ↔ HasBackEdge G₀ D₀ g := by
      intro g; rw [hasBackEdge_iff, hasBackEdge_iff]
      constructor
      · rintro ⟨z, hzg, hzG, hanc⟩; exact ⟨z, hzg, hle hzG, (hbe_iff hzG).mp hanc⟩
      · rintro ⟨z, hzg, hz0, hanc0⟩
        have hzG : G.Adj z g := ⟨hz0, fun ⟨h1, h2⟩ => hzg (h1.trans h2.symm)⟩
        exact ⟨z, hzg, hzG, (hbe_iff hzG).mpr hanc0⟩
    have hnl : ∀ g : V, naturalLoop G D g = naturalLoop G₀ D₀ g := by
      intro g
      refine Set.Subset.antisymm (deleteEdge_naturalLoop_subset hred₀ hG D₀ D g) fun v hv => ?_
      obtain ⟨hb0, hcs⟩ := mem_naturalLoop_iff.mp hv
      rcases hcs with hvg | ⟨z, hzg, hz0, hanc0, hvz⟩
      · rw [hvg]; exact mem_naturalLoop_self.mpr ((hhb g).mpr hb0)
      · have hzG : G.Adj z g := ⟨hz0, fun ⟨h1, h2⟩ => hzg (h1.trans h2.symm)⟩
        have hz_inG := mem_naturalLoop_of_backEdge hzg hzG ((hbe_iff hzG).mpr hanc0)
        have hrtG : Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ g ∧ b ≠ g) v z := by
          clear * - hvz
          induction hvz with
          | refl => exact .refl
          | @tail c d _ hcd ih =>
            by_cases hcd_eq : c = x ∧ d = x
            · rcases hcd_eq with ⟨rfl, rfl⟩; exact ih
            · exact ih.tail ⟨⟨hcd.1, hcd_eq⟩, hcd.2.1, hcd.2.2⟩
        exact mem_naturalLoop_of_reflTransGen hrtG hz_inG
    refine ⟨rfl, funext fun v => ?_, fun v hvx => ?_⟩
    · have himm' := hval.immLoopHeader v
      have himm0 := hval₀.immLoopHeader v
      have himm0G : IsImmLoopHeader G D v (state₀.loopHeaders v) := by
        cases hlv : state₀.loopHeaders v with
        | none =>
          rw [hlv, isImmLoopHeader_none_iff] at himm0
          rw [isImmLoopHeader_none_iff]
          intro g hg; rw [hnl g]; exact himm0 g hg
        | some g =>
          rw [hlv, isImmLoopHeader_some_iff] at himm0
          rw [isImmLoopHeader_some_iff]
          refine ⟨himm0.1, by rw [hnl]; exact himm0.2.1, fun h' hh' hv => ?_⟩
          rw [hnl] at hv; rw [hnl, hnl]; exact himm0.2.2 h' hh' hv
      exact himm'.unique hG hred himm0G
    · rw [hval.loopType_eq v, hval₀.loopType_eq v]
      have hadj : G.Adj v v ↔ G₀.Adj v v := ⟨fun h => h.1, fun h => ⟨h, fun ⟨h1, _⟩ => hvx h1⟩⟩
      cases hlt0 : canonicalLoopType G₀ D₀ v with
      | nonHeader =>
        have ⟨h1, h2⟩ := canonicalLoopType_eq_nonHeader_iff.mp hlt0
        exact canonicalLoopType_eq_nonHeader_iff.mpr
          ⟨fun hb => h1 ((hhb v).mp hb), fun ha => h2 (hadj.mp ha)⟩
      | selfLoop =>
        have ⟨h1, h2⟩ := canonicalLoopType_eq_selfLoop_iff.mp hlt0
        exact canonicalLoopType_eq_selfLoop_iff.mpr ⟨fun hb => h1 ((hhb v).mp hb), hadj.mpr h2⟩
      | reducible =>
        have h1 := canonicalLoopType_eq_reducible_iff.mp hlt0
        exact canonicalLoopType_eq_reducible_iff.mpr ((hhb v).mpr h1)
  · set Aff : Finset V :=
      Finset.univ.filter fun g : V => g ≠ x ∧ x ∈ naturalLoop G₀ D₀ g ∧ y ∈ naturalLoop G₀ D₀ g
    by_cases hne : Aff.Nonempty
    · right; right
      obtain ⟨h, hh_mem, hh_max⟩ := Aff.exists_max_image D₀.pre hne
      simp only [Aff, Finset.mem_filter, Finset.mem_univ, true_and] at hh_mem
      obtain ⟨hh_ne_x, hh_x, hh_y⟩ := hh_mem
      have hmin_aff : ∀ g : V, (g ≠ x ∧ x ∈ naturalLoop G₀ D₀ g ∧ y ∈ naturalLoop G₀ D₀ g) →
          IsLoopAncestor state₀ g h := by
        intro g hg
        rcases naturalLoop_nested_or_disjoint hG₀ hred₀ D₀ h g with hsub | hsup | hdisj
        · have hh_in_g : h ∈ naturalLoop G₀ D₀ g :=
            hsub (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hh_x))
          exact (hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
            (hasBackEdge_of_mem_naturalLoop hh_in_g)).mp hh_in_g
        · have hg_in_h : g ∈ naturalLoop G₀ D₀ h :=
            hsup (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hg.2.1))
          have hpre1 : D₀.pre h ≤ D₀.pre g :=
            (D₀.interval_subset_iff.mpr (isTreeAncestor_of_mem_naturalLoop hred₀ hg_in_h)).1
          have hpre2 : D₀.pre g ≤ D₀.pre h :=
            hh_max g (by simp only [Aff, Finset.mem_filter, Finset.mem_univ, true_and]; exact hg)
          have hgh : g = h := D₀.pre_inj (le_antisymm hpre2 hpre1)
          rw [hgh]; exact IsValidLNF.isLoopAncestor_refl state₀ h
        · exact absurd hg.2.1 (Set.disjoint_left.mp hdisj hh_x)
      refine ⟨h, hh_ne_x, hh_x, hh_y, fun v hvh => ?_, fun v hchg => ?_⟩
      · rw [hval.loopType_eq v, hval₀.loopType_eq v]
        have hbe_v : HasBackEdge G D v ↔ HasBackEdge G₀ D₀ v := by
          by_cases haff : v ≠ x ∧ x ∈ naturalLoop G₀ D₀ v ∧ y ∈ naturalLoop G₀ D₀ v
          · have hga := hmin_aff v haff
            have hst := strict_anc_localization hG₀ hred₀ hG D₀ D hval₀ hh_x hh_y hga hvh
            exact ⟨fun _ => hasBackEdge_of_mem_naturalLoop haff.2.1, fun _ => hst.1⟩
          · exact (naturalLoop_eq_of_not_affected hred₀ hG D₀ D haff).1
        have hadj_v : G.Adj v v ↔ G₀.Adj v v :=
          ⟨fun ha => ha.1, fun ha => ⟨ha, fun ⟨h1, h2⟩ => hxy (h1.symm.trans h2)⟩⟩
        cases hlt0 : canonicalLoopType G₀ D₀ v with
        | nonHeader =>
          have ⟨h1, h2⟩ := canonicalLoopType_eq_nonHeader_iff.mp hlt0
          exact canonicalLoopType_eq_nonHeader_iff.mpr
            ⟨fun hb => h1 (hbe_v.mp hb), fun ha => h2 (hadj_v.mp ha)⟩
        | selfLoop =>
          have ⟨h1, h2⟩ := canonicalLoopType_eq_selfLoop_iff.mp hlt0
          exact canonicalLoopType_eq_selfLoop_iff.mpr ⟨fun hb => h1 (hbe_v.mp hb), hadj_v.mpr h2⟩
        | reducible =>
          have h1 := canonicalLoopType_eq_reducible_iff.mp hlt0
          exact canonicalLoopType_eq_reducible_iff.mpr (hbe_v.mpr h1)
      · have hv_lh : state₀.loopHeaders v = some h := by
          by_contra hv_U₀
          have himm0 := hval₀.immLoopHeader v
          have himm0G : IsImmLoopHeader G D v (state₀.loopHeaders v) := by
            cases hlv : state₀.loopHeaders v with
            | none =>
              rw [hlv, isImmLoopHeader_none_iff] at himm0
              rw [isImmLoopHeader_none_iff]
              intro g hgv hv_g
              exact himm0 g hgv (deleteEdge_naturalLoop_subset hred₀ hG D₀ D g hv_g)
            | some g =>
              rw [hlv, isImmLoopHeader_some_iff] at himm0
              rw [isImmLoopHeader_some_iff]
              have hg_ne_h : g ≠ h := fun hEq => hv_U₀ (hEq ▸ hlv)
              have hv_in_g : v ∈ naturalLoop G D g := by
                by_cases hga : IsLoopAncestor state₀ g h
                · obtain ⟨_, hh_in_g, hout_g⟩ :=
                    strict_anc_localization hG₀ hred₀ hG D₀ D hval₀ hh_x hh_y hga hg_ne_h
                  by_cases hv_in_h0 : v ∈ naturalLoop G₀ D₀ h
                  · by_cases hvh : v = h
                    · exact hvh ▸ hh_in_g
                    · exfalso
                      have hsub := himm0.2.2 h (Ne.symm hvh) hv_in_h0
                      have hg_in_h0 : g ∈ naturalLoop G₀ D₀ h :=
                        hsub (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop himm0.2.1))
                      exact hg_ne_h (dominates_antisymm (hG₀.reachable h)
                        (hval₀.dominates_of_isLoopAncestor hred₀ hga)
                        (header_dominates_of_mem_naturalLoop hred₀ hg_in_h0))
                  · exact (hout_g v hv_in_h0).mpr himm0.2.1
                · have hnl_eq := (naturalLoop_eq_of_not_affected hred₀ hG D₀ D
                    (fun haff => hga (hmin_aff g haff))).2
                  exact hnl_eq ▸ himm0.2.1
              refine ⟨himm0.1, hv_in_g, fun g' hg'v hv_g' => ?_⟩
              have hsub0 := himm0.2.2 g' hg'v
                (deleteEdge_naturalLoop_subset hred₀ hG D₀ D g' hv_g')
              rcases naturalLoop_nested_or_disjoint hG hred D g g' with hsub | hsup | hdisj
              · exact hsub
              · by_cases hEq : g = g'
                · rw [hEq]
                · exfalso
                  have hg'_in_g0 := deleteEdge_naturalLoop_subset hred₀ hG D₀ D g
                    (hsup (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hv_g')))
                  have hg_in_g'0 : g ∈ naturalLoop G₀ D₀ g' :=
                    hsub0 (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop himm0.2.1))
                  exact (naturalLoop_ssubset_of_mem hG₀ hred₀ hEq hg_in_g'0).2 hg'_in_g0
              · exact absurd hv_g' (Set.disjoint_left.mp hdisj hv_in_g)
          exact hchg ((hval.immLoopHeader v).unique hG hred himm0G)
        obtain ⟨hhv, hv_in0⟩ := hval₀.mem_naturalLoop_of_loopHeader hv_lh
        exact ⟨hv_lh, hv_in0, Ne.symm hhv,
          (hval₀.isTreeAncestor_of_loopHeader hred₀ hv_lh).2.1,
          (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hv_lh).2.2.1⟩
    · left
      have hnot_aff : ∀ g : V, ¬ (g ≠ x ∧ x ∈ naturalLoop G₀ D₀ g ∧ y ∈ naturalLoop G₀ D₀ g) := by
        intro g hg
        exact hne ⟨g, by simp only [Aff, Finset.mem_filter, Finset.mem_univ, true_and]; exact hg⟩
      have hnl : ∀ g : V, naturalLoop G D g = naturalLoop G₀ D₀ g :=
        fun g => (naturalLoop_eq_of_not_affected hred₀ hG D₀ D (hnot_aff g)).2
      have hhb : ∀ g : V, HasBackEdge G D g ↔ HasBackEdge G₀ D₀ g :=
        fun g => (naturalLoop_eq_of_not_affected hred₀ hG D₀ D (hnot_aff g)).1
      have hval0G : IsValidLNF G D state₀ := by
        rw [isValidLNF_iff]
        refine ⟨fun v => ?_, fun v => ?_⟩
        · rw [hval₀.loopType_eq v]
          have hadj : G.Adj v v ↔ G₀.Adj v v :=
            ⟨fun h => h.1, fun h => ⟨h, fun ⟨h1, h2⟩ => hxy (h1.symm.trans h2)⟩⟩
          cases hlt0 : canonicalLoopType G₀ D₀ v with
          | nonHeader =>
            have ⟨h1, h2⟩ := canonicalLoopType_eq_nonHeader_iff.mp hlt0
            exact (canonicalLoopType_eq_nonHeader_iff.mpr
              ⟨fun hb => h1 ((hhb v).mp hb), fun ha => h2 (hadj.mp ha)⟩).symm
          | selfLoop =>
            have ⟨h1, h2⟩ := canonicalLoopType_eq_selfLoop_iff.mp hlt0
            exact (canonicalLoopType_eq_selfLoop_iff.mpr
              ⟨fun hb => h1 ((hhb v).mp hb), hadj.mpr h2⟩).symm
          | reducible =>
            have h1 := canonicalLoopType_eq_reducible_iff.mp hlt0
            exact (canonicalLoopType_eq_reducible_iff.mpr ((hhb v).mpr h1)).symm
        · have himm0 := hval₀.immLoopHeader v
          cases hlv : state₀.loopHeaders v with
          | none =>
            rw [hlv, isImmLoopHeader_none_iff] at himm0
            rw [isImmLoopHeader_none_iff]
            intro g hg; rw [hnl g]; exact himm0 g hg
          | some g =>
            rw [hlv, isImmLoopHeader_some_iff] at himm0
            rw [isImmLoopHeader_some_iff]
            refine ⟨himm0.1, by rw [hnl]; exact himm0.2.1, fun h' hh' hv => ?_⟩
            rw [hnl] at hv; rw [hnl, hnl]; exact himm0.2.2 h' hh' hv
      exact hval.ext hG hred hval0G

end Locality

section Complexity

variable {V : Type*}

private lemma foldl_addEdgeLNFWork_idempotent [Fintype V] [DecidableEq V]
    {G : Digraph V} {r : V} (hG : IsFlowGraph G r) (hred : IsReducible G r)
    (D : DFSTree G r) {state : LNFState V} (hval : IsValidLNF G D state)
    (preds : V → List V) (isAnc : V → V → Bool)
    (hisAnc : ∀ u v : V, isAnc u v = true ↔ IsTreeAncestor D.tree u v) :
    ∀ (es : List (V × V)) (s₀ p₀ : ℕ), (∀ e ∈ es, G.Adj e.1 e.2) →
      (es.foldl
        (fun (acc : Option (LNFState V) × ℕ × ℕ) e =>
          match acc.1 with
          | none => (none, acc.2)
          | some st =>
            match addEdgeLNFStep preds isAnc st e.1 e.2 with
            | none => (none, acc.2.1 + 1, acc.2.2)
            | some (st', s, p) => (some st', acc.2.1 + s, acc.2.2 + p))
        (some state, s₀, p₀)).2 = (s₀ + es.length, p₀)
  | [], s₀, p₀, _ => by simp
  | e :: rest, s₀, p₀, hes => by
    simp only [List.foldl_cons, List.length_cons]
    have h1 := addEdgeLNFStep_idempotent_of_isValidLNF hG hred D hval preds isAnc hisAnc
      (hes e List.mem_cons_self)
    rw [h1]
    have h2 := foldl_addEdgeLNFWork_idempotent hG hred D hval preds isAnc hisAnc rest
      (s₀ + 1) (p₀ + 0) (fun e' he' => hes e' (List.mem_cons_of_mem e he'))
    rw [h2]
    exact Prod.ext (by omega) (by omega)

/-- **Section 5 (exact incremental complexity bound)**: on any reducible edge insertion `(x, y)`,
repaired Algorithm 2 (`addEdgeLNF`) executes exactly `Changed.card + 1 + coneLen` worklist/step
operations and exactly `∑ u ∈ Changed, (preds u).length` predecessor inspections, where
`Changed = {u | state'.loopHeaders u ≠ state₀.loopHeaders u}` is the set of vertices whose
immediate loop header changed and `coneLen = coneEdges.length` when `(x, y)` is a forward-cross
edge (and `0` otherwise). -/
theorem addEdgeLNFWork_eq [Fintype V] [DecidableEq V]
    {G₀ : Digraph V} {r x y : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (hred : IsReducible (insertEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (insertEdge G₀ x y) r)
    {state₀ state' : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (preds : V → List V) (hpreds : ∀ v w : V, w ∈ preds v ↔ (insertEdge G₀ x y).Adj w v)
    (isAnc₀ isAnc : V → V → Bool)
    (hisAnc₀ : ∀ a b : V, isAnc₀ a b = true ↔ IsTreeAncestor D₀.tree a b)
    (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    (coneEdges : List (V × V))
    (hcone_mem : ∀ e ∈ coneEdges, (insertEdge G₀ x y).Adj e.1 e.2)
    (hres : addEdgeLNF preds isAnc₀ isAnc (decide (D₀.classifyEdge x y = .forwardCross))
      coneEdges state₀ x y = some state') :
    let Changed := Finset.univ.filter fun u : V => state'.loopHeaders u ≠ state₀.loopHeaders u
    let coneLen := if D₀.classifyEdge x y = .forwardCross then coneEdges.length else 0
    addEdgeLNFWork preds isAnc₀ isAnc (decide (D₀.classifyEdge x y = .forwardCross))
      coneEdges state₀ x y =
      (Changed.card + 1 + coneLen, ∑ u ∈ Changed, (preds u).length) := by
  let G := insertEdge G₀ x y
  have hG : IsFlowGraph G r := insertEdge_isFlowGraph hG₀ x y
  obtain ⟨st₁, hst₁, hval₁⟩ := addEdgeLNF_correct hG₀ hred₀ hred D₀ D hval₀
    preds hpreds isAnc₀ isAnc hisAnc₀ hisAnc coneEdges hcone_mem
  have hEq : state' = st₁ := Option.some.inj (hres.symm.trans hst₁)
  subst state'
  obtain ⟨st₂, s₂, p₂, hstep₂, hval₂⟩ :=
    addEdgeLNFStep_correct hG₀ hred₀ hred D₀ D hval₀ preds hpreds isAnc hisAnc
  have hst_eq : st₂ = st₁ := hval₂.ext hG hred hval₁
  subst st₂
  obtain ⟨hs₂, hp₂, _, _, _⟩ :=
    addEdgeLNFStep_work_and_locality preds isAnc state₀ st₁ x y s₂ p₂ hstep₂
  have hfold_cons :
      (((x, y) :: coneEdges).foldl
        (fun (acc : Option (LNFState V) × ℕ × ℕ) e =>
          match acc.1 with
          | none => (none, acc.2)
          | some st =>
            match addEdgeLNFStep preds isAnc st e.1 e.2 with
            | none => (none, acc.2.1 + 1, acc.2.2)
            | some (st', s, p) => (some st', acc.2.1 + s, acc.2.2 + p))
        (some state₀, 0, 0)).2 =
      ((Finset.univ.filter fun u : V => st₁.loopHeaders u ≠ state₀.loopHeaders u).card + 1 +
          coneEdges.length,
        ∑ u ∈ Finset.univ.filter (fun u : V => st₁.loopHeaders u ≠ state₀.loopHeaders u),
          (preds u).length) := by
    simp only [List.foldl_cons, hstep₂, Nat.zero_add]
    rw [foldl_addEdgeLNFWork_idempotent hG hred D hval₁ preds isAnc hisAnc coneEdges s₂ p₂
      hcone_mem, hs₂, hp₂]
  by_cases hfc : D₀.classifyEdge x y = .forwardCross
  · simp only [hfc, decide_true, ↓reduceIte]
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
    rw [addEdgeLNFWork_eq_foldl_true preds isAnc₀ isAnc coneEdges state₀ hpre]
    exact hfold_cons
  · simp only [hfc, decide_false, ↓reduceIte, Nat.add_zero, addEdgeLNFWork_eq_foldl_false,
      hstep₂, hs₂, hp₂]

/-- Early rejection of an irreducible forward-cross edge insertion takes `(1, 0)` work. -/
theorem addEdgeLNFWork_of_preCheck_false [Fintype V] [DecidableEq V]
    (preds : V → List V) (isAnc₀ isAnc : V → V → Bool)
    (coneEdges : List (V × V)) (state₀ : LNFState V) {x y h₀ : V}
    (hxy : x ≠ y) (hly : state₀.loopHeaders y = some h₀) (hnot : isAnc₀ h₀ x = false) :
    addEdgeLNFWork preds isAnc₀ isAnc true coneEdges state₀ x y = (1, 0) :=
  addEdgeLNFWork_eq_preCheck_false preds isAnc₀ isAnc coneEdges state₀ hxy hly hnot

/-- **Section 5 (outer decremental loop work bound)**: across all header-climbing iterations of
`decOuterLoop`, each vertex is added to `body` at most once, total predecessor inspections equal
the exact sum of `(preds u).length` over vertices added to `body`, and total steps are bounded by
the number of added vertices plus the remaining header chain depth. -/
theorem decOuterLoop_work_spec [Fintype V] [DecidableEq V]
    (preds : V → List V) (isAnc : V → V → Bool) (h : V)
    (lh₀ : V → Option V) (pre : V → ℕ)
    (hpre_lh : ∀ a b : V, lh₀ b = some a → pre a < pre b)
    (hrefl : isAnc h h = true)
    (hanc_c : ∀ i : ℕ, ∀ g : V, chainAt lh₀ h i = some g → isAnc g h = true) :
    ∀ (fuel j : ℕ) (newHead? : Option V) (wl : List V) (lh : V → Option V)
      (body worklist : List V) (steps pc : ℕ),
      newHead? = chainAt lh₀ h j →
      body.Nodup →
      wl.Nodup →
      (∀ u ∈ wl, u ∉ body) →
      (∀ g : V, newHead? = some g → ∀ u ∈ wl, lh u = some h ∨ lh u = some g) →
      (∀ u : V, lh u ≠ lh₀ u →
        lh₀ u = some h ∧ (lh u = none ∨ ∃ g : V, lh u = some g ∧ isAnc g h = true)) →
      let (_, _, body', _, steps', pc') :=
        decOuterLoop preds isAnc (Fintype.card V) h fuel newHead? wl lh body worklist steps pc
      body'.Nodup ∧
        (∀ u ∈ body, u ∈ body') ∧
        steps' ≤ steps + (body'.length - body.length) + (Fintype.card V - j + 1) ∧
        pc' = pc + ∑ u ∈ (body'.filter (fun u => !(u ∈ body))).toFinset, (preds u).length
  | 0, j, newHead?, wl, lh, body, worklist, steps, pc, _, hnd, _, _, _, _ => by
    rw [decOuterLoop_zero]
    have hempty : (body.filter (fun u => !(u ∈ body))).toFinset = ∅ := by ext u; simp
    exact ⟨hnd, fun _ hu => hu, by omega, by simp [hempty]⟩
  | _ + 1, j, none, wl, lh, body, worklist, steps, pc, _, hnd, _, _, _, _ => by
    rw [decOuterLoop_none]
    have hempty : (body.filter (fun u => !(u ∈ body))).toFinset = ∅ := by ext u; simp
    exact ⟨hnd, fun _ hu => hu, by omega, by simp [hempty]⟩
  | k + 1, j, some h_j, wl, lh, body, worklist, steps, pc, hnh, hnd, hnd_wl, hdisj, hok,
    hcongr => by
    rw [decOuterLoop_some]
    by_cases hshort : worklist.all (fun z => wl.any (fun w => isAnc z w)) = true
    · simp only [hshort, ↓reduceIte]
      have hempty : (body.filter (fun u => !(u ∈ body))).toFinset = ∅ := by ext u; simp
      exact ⟨hnd, fun _ hu => hu, by omega, by simp [hempty]⟩
    · simp only [Bool.not_eq_true] at hshort
      simp only [hshort, Bool.false_eq_true, ↓reduceIte]
      have hj : chainAt lh₀ h j = some h_j := hnh.symm
      have hbfs_fuel : Fintype.card V - body.length + 1 ≤
          Fintype.card V * Fintype.card V + Fintype.card V + 2 := by
        have : Fintype.card V - body.length ≤ Fintype.card V := Nat.sub_le _ _
        nlinarith
      have hbfs_spec := decInnerBFS_spec preds isAnc (Fintype.card V) h h_j lh₀ hrefl
        (hanc_c j h_j hj) (Fintype.card V * Fintype.card V + Fintype.card V + 2) wl lh body
        worklist steps pc hbfs_fuel hnd_wl hnd hdisj (hok h_j rfl) hcongr
      generalize hbfs_eq :
        decInnerBFS preds isAnc (Fintype.card V) h h_j _ wl lh body worklist steps pc = bfsRes
          at hbfs_spec ⊢
      rcases bfsRes with ⟨lh₁, body₁, worklist₁, s1, pc1⟩
      dsimp only at hbfs_spec ⊢
      obtain ⟨hnd₁, hb_sub, _, _, _, hcongr₁, _, _, hs1, hpc1⟩ := hbfs_spec
      have hlen_le1 : body.length ≤ body₁.length := by
        have hsub : body.toFinset ⊆ body₁.toFinset := fun a ha =>
          List.mem_toFinset.mpr (hb_sub a (List.mem_toFinset.mp ha))
        have h1 := Finset.card_le_card hsub
        rwa [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hnd₁] at h1
      have hpre_hj_h : pre h_j ≤ pre h := by
        have hrt := chainAt_reflTransGen hj
        clear * - hrt hpre_lh
        induction hrt with
        | refl => exact le_rfl
        | tail _ hs ih => exact le_trans ih (le_of_lt (hpre_lh _ _ hs))
      have hlh₁_hj : lh₁ h_j = lh₀ h_j := by
        by_contra hne
        have h1 := (hcongr₁ h_j hne).1
        have hlt := hpre_lh h h_j h1
        omega
      by_cases hstop : ((lh₁ h_j).isNone || worklist₁.isEmpty) = true
      · simp only [hstop, ↓reduceIte]
        exact ⟨hnd₁, hb_sub, by omega, hpc1⟩
      · simp only [Bool.not_eq_true] at hstop
        simp only [hstop, Bool.false_eq_true, ↓reduceIte]
        cases hnh1 : lh₁ h_j with
        | none =>
          rw [hnh1] at hstop
          simp only [Option.isNone_none, Bool.true_or, Bool.true_eq_false] at hstop
        | some nh =>
          dsimp only
          have hj1 : chainAt lh₀ h (j + 1) = some nh := by
            rw [chainAt_succ, hj]; exact hlh₁_hj.symm.trans hnh1
          have hj1_lt : j + 1 < Fintype.card V := chainAt_index_lt_card hpre_lh hj1
          have hseed := seedBackPreds_spec preds isAnc lh₁ (Fintype.card V) h nh
            (fun v => lh₁ v == some h || lh₁ v == some nh) body₁
          have hih := decOuterLoop_work_spec preds isAnc h lh₀ pre hpre_lh hrefl hanc_c
            k (j + 1) (some nh) _ lh₁ body₁ worklist₁ (s1 + 1) pc1 hj1.symm hnd₁ hseed.1
            (fun u hu => (hseed.2 u).mp hu |>.elim fun _ h1 => h1.2.2.2.2.2)
            (fun g hg u hu => by
              rw [Option.some.injEq] at hg; subst hg
              obtain ⟨_, _, _, _, _, hok', _⟩ := (hseed.2 u).mp hu
              simp only [Bool.or_eq_true, beq_iff_eq] at hok'
              exact hok')
            hcongr₁
          generalize hrec_eq : decOuterLoop preds isAnc (Fintype.card V) h k (some nh) _ lh₁ body₁
            worklist₁ (s1 + 1) pc1 = recRes at hih ⊢
          rcases recRes with ⟨nh', lh', body', wl', s', pc'⟩
          dsimp only at hih ⊢
          obtain ⟨hnd', hb₁_sub, hs', hpc'⟩ := hih
          have hlen_le2 : body₁.length ≤ body'.length := by
            have hsub : body₁.toFinset ⊆ body'.toFinset := fun a ha =>
              List.mem_toFinset.mpr (hb₁_sub a (List.mem_toFinset.mp ha))
            have h1 := Finset.card_le_card hsub
            rwa [List.toFinset_card_of_nodup hnd₁, List.toFinset_card_of_nodup hnd'] at h1
          refine ⟨hnd', fun u hu => hb₁_sub u (hb_sub u hu), by omega, ?_⟩
          have hunion : (body'.filter (fun u => !(u ∈ body))).toFinset =
              (body₁.filter (fun u => !(u ∈ body))).toFinset ∪
                (body'.filter (fun u => !(u ∈ body₁))).toFinset := by
            ext u
            simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true',
              decide_eq_false_iff_not, Finset.mem_union]
            constructor
            · rintro ⟨hu', hnb⟩
              by_cases hb1 : u ∈ body₁
              · exact Or.inl ⟨hb1, hnb⟩
              · exact Or.inr ⟨hu', hb1⟩
            · rintro (⟨hb1, hnb⟩ | ⟨hu', hnb1⟩)
              · exact ⟨hb₁_sub u hb1, hnb⟩
              · exact ⟨hu', fun hb => hnb1 (hb_sub u hb)⟩
          have hdisj_fs : Disjoint (body₁.filter (fun u => !(u ∈ body))).toFinset
              (body'.filter (fun u => !(u ∈ body₁))).toFinset := by
            rw [Finset.disjoint_left]
            intro u hu1 hu2
            simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true',
              decide_eq_false_iff_not] at hu1 hu2
            exact hu2.2 hu1.1
          rw [hunion, Finset.sum_union hdisj_fs, hpc', hpc1]
          omega

/-- **Section 5 (early-return decremental work)**: self-loop deletions, forward-edge deletions,
back-cross deletions into non-loop targets, and deletions from non-loop sources perform `(1, 0)`
work. -/
theorem removeEdgeLNFWork_earlyReturn [Fintype V] [DecidableEq V]
    (preds : V → List V) (isAnc isFwd isBackCross : V → V → Bool)
    (state₀ : LNFState V) (x y : V)
    (hcase : x = y ∨ isFwd x y = true ∨ (isBackCross x y = true ∧ state₀.loopHeaders y = none) ∨
      state₀.loopHeaders x = none) :
    removeEdgeLNFWork preds isAnc isFwd isBackCross state₀ x y = (1, 0) := by
  rw [removeEdgeLNFWork_eq_snd]
  by_cases hxy : x = y
  · subst hxy
    rw [removeEdgeLNFWithWork_self]
  · rcases hcase with rfl | hfwd | ⟨hbc, hly⟩ | hlx
    · exact absurd rfl hxy
    · rw [removeEdgeLNFWithWork_skip preds isAnc isFwd isBackCross state₀ hxy (by simp [hfwd])]
    · rw [removeEdgeLNFWithWork_skip preds isAnc isFwd isBackCross state₀ hxy
        (by simp [hbc, hly])]
    · by_cases hskip : (isFwd x y || (isBackCross x y && state₀.loopHeaders y == none)) = true
      · rw [removeEdgeLNFWithWork_skip preds isAnc isFwd isBackCross state₀ hxy hskip]
      · simp only [Bool.not_eq_true] at hskip
        rw [removeEdgeLNFWithWork_lh_x_none preds isAnc isFwd isBackCross state₀ hxy hskip hlx]

/-- **Section 5 (resolved decremental complexity bound)**: on any resolved edge deletion at header
`h`, the outer loop plus eviction phase touches a disjoint union `Touched = body₁ ∪ Evicted` of
vertices belonging to the loop-header chain of `h`; whenever `worklist₁ = []` (no eviction needed)
or `newHead? ≠ some h` (eviction reassigns evicted vertices away from `h`), total predecessor
inspections equal `(preds h).length + ∑ u ∈ Touched, (preds u).length` and total steps are bounded
by `1 + (Fintype.card V + 1) + Touched.card`. -/
theorem removeEdgeLNFWork_resolved_bound [Fintype V] [DecidableEq V]
    {G₀ : Digraph V} {r x y h x' : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (hG : IsFlowGraph (deleteEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (deleteEdge G₀ x y) r)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (hh_ne_x : h ≠ x) (hh_x : x ∈ naturalLoop G₀ D₀ h) (hh_y : y ∈ naturalLoop G₀ D₀ h)
    (hmin_aff : ∀ g : V, (g ≠ x ∧ x ∈ naturalLoop G₀ D₀ g ∧ y ∈ naturalLoop G₀ D₀ g) →
      IsLoopAncestor state₀ g h)
    {preds : V → List V} (hpreds : ∀ v w : V, w ∈ preds v ↔ (deleteEdge G₀ x y).Adj w v)
    {isAnc : V → V → Bool} (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    (hx'_eq : x' = findLoopHead state₀.loopHeaders isAnc (Fintype.card V) x h) :
    let cardV := Fintype.card V
    let wl0 := seedBackPreds preds isAnc state₀.loopHeaders cardV h h
      (fun v => state₀.loopHeaders v == some h) []
    let (newHead?, lh₁, body₁, worklist₁, s1, pc1) :=
      decOuterLoop preds isAnc cardV h (cardV + 2) (some h) wl0
        state₀.loopHeaders [] [x'] 1 (preds h).length
    let (lh₂, s2, pc2) :=
      decEvictLoop preds isAnc cardV h newHead? body₁ (cardV * cardV + cardV + 2)
        worklist₁ lh₁ s1 pc1
    (worklist₁ = [] ∨ newHead? ≠ some h) →
      let Evicted := Finset.univ.filter fun u : V => lh₁ u = some h ∧ lh₂ u ≠ some h
      let Touched := body₁.toFinset ∪ Evicted
      Disjoint body₁.toFinset Evicted ∧
        (∀ u ∈ Touched, ∃ g : V, IsLoopAncestor state₀ g h ∧ state₀.loopHeaders u = some g) ∧
        s2 ≤ 1 + (cardV + 1) + Touched.card ∧
        pc2 = (preds h).length + ∑ u ∈ Touched, (preds u).length := by
  have hpre_lh : ∀ a b : V, state₀.loopHeaders b = some a → D.pre a < D.pre b :=
    fun _ _ hab => (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hab).2.2.2
  have hanc_lh : ∀ a b : V, state₀.loopHeaders b = some a → IsTreeAncestor D.tree a b :=
    fun _ _ hab => (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hab).2.2.1
  have hrefl : isAnc h h = true := (hisAnc h h).mpr (isTreeAncestor_refl D.tree h)
  have hanc_c : ∀ i : ℕ, ∀ g : V, chainAt state₀.loopHeaders h i = some g → isAnc g h = true := by
    intro i g hi
    refine (hisAnc g h).mpr ?_
    have hrt := chainAt_reflTransGen hi
    clear * - hrt hanc_lh
    induction hrt with
    | refl => exact isTreeAncestor_refl D.tree g
    | tail _ hs ih => exact isTreeAncestor_trans ih (hanc_lh _ _ hs)
  have hx'_lh : state₀.loopHeaders x' = some h := by
    rw [hx'_eq]
    exact flh_lh_eq_of_mem_naturalLoop hG₀ hred₀ D₀ D hval₀ hisAnc hh_x hh_ne_x.symm
  set cardV := Fintype.card V
  set wl0 := seedBackPreds preds isAnc state₀.loopHeaders cardV h h
    (fun v => state₀.loopHeaders v == some h) []
  have hwl0_spec := seedBackPreds_spec preds isAnc state₀.loopHeaders cardV h h
    (fun v => state₀.loopHeaders v == some h) []
  have houter := decOuterLoop_spec hG₀ hred₀ hG D₀ D hval₀ hh_x hh_y hmin_aff hpreds hisAnc hx'_lh
    (cardV + 2) 0 (some h) wl0 state₀.loopHeaders [] [x'] 1 (preds h).length
    (by omega) rfl List.nodup_nil (fun _ hu => by cases hu)
    (fun _ _ ⟨_, hi, _⟩ => by omega) (fun _ hu => by cases hu) (fun _ _ => rfl)
    (fun _ hne => absurd rfl hne) (Or.inr ⟨rfl, by simp⟩) (by
      intro g hg; rw [Option.some.injEq] at hg; subst hg
      refine ⟨hwl0_spec.1, fun v => ?_⟩
      rw [hwl0_spec.2 v]
      constructor
      · rintro ⟨z, hz, hne, hanc, hv, hok, hnb⟩
        exact ⟨z, hz, hne, hanc, hv, Or.inl (beq_iff_eq.mp hok), hnb⟩
      · rintro ⟨z, hz, hne, hanc, hv, hok | hok, hnb⟩ <;>
          exact ⟨z, hz, hne, hanc, hv, beq_iff_eq.mpr hok, hnb⟩)
  have hwork := decOuterLoop_work_spec preds isAnc h state₀.loopHeaders D.pre hpre_lh hrefl
    hanc_c (cardV + 2) 0 (some h) wl0 state₀.loopHeaders [] [x'] 1
    (preds h).length rfl List.nodup_nil hwl0_spec.1 (fun _ _ h => by cases h)
    (fun g hg u hu => by
      rw [Option.some.injEq] at hg; subst hg
      obtain ⟨_, _, _, _, _, hok, _⟩ := (hwl0_spec.2 u).mp hu
      exact Or.inl (beq_iff_eq.mp hok))
    (fun _ hne => absurd rfl hne)
  generalize houter_eq : decOuterLoop preds isAnc cardV h (cardV + 2) (some h) wl0
    state₀.loopHeaders [] [x'] 1 (preds h).length = outerRes at houter hwork
  rcases outerRes with ⟨newHead?, lh₁, body₁, worklist₁, s1, pc1⟩
  dsimp only at houter hwork
  obtain ⟨j', hnh_eq, hnd₁, hb₁_s, _, _, hlh₁_o, hcongr₁, hwl₁_st⟩ := houter
  obtain ⟨_, _, hs1, hpc1⟩ := hwork
  have hfilt_empty : (body₁.filter (fun u => !(u ∈ ([] : List V)))).toFinset = body₁.toFinset := by
    ext u; simp
  rw [hfilt_empty] at hpc1
  have hbody_card : body₁.toFinset.card = body₁.length := List.toFinset_card_of_nodup hnd₁
  have hb₁_chain : ∀ u ∈ body₁.toFinset,
      ∃ g : V, IsLoopAncestor state₀ g h ∧ state₀.loopHeaders u = some g := by
    intro u hu
    rcases (hb₁_s u (List.mem_toFinset.mp hu)).1 with h1 | ⟨i, _, g, hg, h2⟩
    · exact ⟨h, IsValidLNF.isLoopAncestor_refl state₀ h, h1⟩
    · exact ⟨g, isLoopAncestor_iff.mpr (chainAt_reflTransGen hg), h2⟩
  generalize hevict_eq : decEvictLoop preds isAnc cardV h newHead? body₁
    (cardV * cardV + cardV + 2) worklist₁ lh₁ s1 pc1 = evictRes
  rcases evictRes with ⟨lh₂, s2, pc2⟩
  dsimp only
  dsimp only [wl0] at houter_eq
  rw [houter_eq]
  dsimp only
  rw [hevict_eq]
  dsimp only
  intro hcond
  rcases hwl₁_st with ⟨hwl1_nil, _⟩ | ⟨hwl1_eq, hx'_not_b₁, _⟩
  · rw [hwl1_nil] at hevict_eq
    rw [decEvictLoop_nil] at hevict_eq
    have he1 : lh₂ = lh₁ := congrArg Prod.fst hevict_eq.symm
    have he2 : s2 = s1 := congrArg (fun t => t.2.1) hevict_eq.symm
    have he3 : pc2 = pc1 := congrArg (fun t => t.2.2) hevict_eq.symm
    have hev_empty : Finset.univ.filter (fun u : V => lh₁ u = some h ∧ lh₂ u ≠ some h) = ∅ := by
      ext u; simp [he1]
    simp only [hev_empty, Finset.union_empty, Finset.disjoint_empty_right, true_and]
    refine ⟨hb₁_chain, ?_, ?_⟩
    · rw [he2, hbody_card]; simp only [List.length_nil, Nat.sub_zero] at hs1; omega
    · rw [he3, hpc1]
  · have hnh_ne : newHead? ≠ some h := by
      rcases hcond with hnil | hne
      · rw [hwl1_eq] at hnil; cases hnil
      · exact hne
    have hnh_ok : newHead? = none ∨ ∃ g : V, newHead? = some g ∧ isAnc g h = true := by
      cases hnh : newHead? with
      | none => exact Or.inl rfl
      | some g => exact Or.inr ⟨g, rfl, hanc_c j' g (hnh_eq.symm.trans hnh)⟩
    have hfuel_ev : (Finset.univ.filter fun u : V => lh₁ u = some h).card + 1 ≤
        cardV * cardV + cardV + 2 := by
      have hle : (Finset.univ.filter fun u : V => lh₁ u = some h).card ≤ cardV :=
        Finset.card_le_univ _
      nlinarith
    have hev_spec := decEvictLoop_spec preds isAnc cardV h newHead? body₁ state₀.loopHeaders hrefl
      hnh_ne hnh_ok (cardV * cardV + cardV + 2) [x'] lh₁ s1 pc1 hfuel_ev
      (List.nodup_singleton x')
      (fun u hu => by
        rw [List.mem_singleton.mp hu]
        exact ⟨(hlh₁_o x' hx'_not_b₁).trans hx'_lh, hx'_not_b₁⟩)
      hcongr₁
    rw [hwl1_eq] at hevict_eq
    rw [hevict_eq] at hev_spec
    dsimp only at hev_spec
    obtain ⟨_, hdiff₂, _, hs2, hpc2⟩ := hev_spec
    have hdisj : Disjoint body₁.toFinset
        (Finset.univ.filter fun u : V => lh₁ u = some h ∧ lh₂ u ≠ some h) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu2
      have hchg : lh₂ u ≠ lh₁ u := fun hEq => hu2.2 (hEq.trans hu2.1)
      exact (hdiff₂ u hchg).2.1 (List.mem_toFinset.mp hu1)
    refine ⟨hdisj, fun u hu => ?_, ?_, ?_⟩
    · rcases Finset.mem_union.mp hu with hb | hev
      · exact hb₁_chain u hb
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hev
        have hchg : lh₂ u ≠ lh₁ u := fun hEq => hev.2 (hEq.trans hev.1)
        exact ⟨h, IsValidLNF.isLoopAncestor_refl state₀ h,
          (hlh₁_o u (hdiff₂ u hchg).2.1).symm.trans hev.1⟩
    · rw [Finset.card_union_of_disjoint hdisj, hbody_card, hs2]
      simp only [List.length_nil, Nat.sub_zero] at hs1
      omega
    · rw [Finset.sum_union hdisj, hpc2, hpc1]
      omega

end Complexity

end Papers.arxiv_2604_13664
