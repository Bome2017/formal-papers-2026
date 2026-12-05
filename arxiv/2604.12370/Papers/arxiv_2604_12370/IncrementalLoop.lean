module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, Tamás Kozsik, "Fully Dynamic
   Breadth First Search and Spanning Trees in Directed Graphs", arXiv:2604.12370,
   https://arxiv.org/abs/2604.12370. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12370.IncrementalParent

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Outer-Loop Invariant and Termination for Algorithm 1

Proves level-transition preservation, loop termination (`incBFSLoop_finalize`), and full inductive
correctness (`incBFSLoop_valid`) for Algorithm 1's outer layer-by-layer loop (`incBFSLoop`).

## Main results

* `Papers.arxiv_2604_12370.exists_dist_eq_of_le`: every intermediate distance `k ≤ d` is realized
  along a shortest walk.
* `Papers.arxiv_2604_12370.reachable_addEdge_iff_of_reachable`: inserting an edge `(x, y)` to an
  already-reachable target `y` preserves the reachable vertex set.
* `Papers.arxiv_2604_12370.incBFSLoop_valid`: `incBFSLoop` terminates with a valid
  `ValidBFSState (addEdge G x y) r` and exact per-counter work bounds.
-/

public section

namespace Papers.arxiv_2604_12370

universe u

section LoopHelpers

variable {V : Type u}

/-- If `dist G r v = d` (`d : ℕ`), then every intermediate distance `k ≤ d` is realized by some
vertex `w`. -/
theorem exists_dist_eq_of_le {G : Digraph V} {r v : V} {d : ℕ}
    (hd : dist G r v = d) : ∀ k ≤ d, ∃ w, dist G r w = k := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, d = k + m := ⟨d - k, by omega⟩
  induction m generalizing v with
  | zero => exact ⟨v, by simpa using hd⟩
  | succ m ih =>
    rcases exists_pred_of_dist_eq_succ
      (show dist G r v = (((k + m) + 1 : ℕ) : ℕ∞) by simpa [Nat.add_assoc] using hd) with
      ⟨u, _, hu⟩
    exact ih hu (by omega)

/-- Adding `(x, y)` to `G` when `y` is already reachable from `r` in `G` does not change the set
of vertices reachable from `r`. -/
theorem reachable_addEdge_iff_of_reachable {G : Digraph V} {r x y : V}
    (hy : Relation.ReflTransGen G.Adj r y) (v : V) :
    Relation.ReflTransGen (addEdge G x y).Adj r v ↔ Relation.ReflTransGen G.Adj r v := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      rcases addEdge_adj.mp hab with hG | ⟨rfl, rfl⟩
      · exact ih.tail hG
      · exact hy
  · intro h
    induction h with
    | refl => exact .refl
    | @tail a b _ hab ih => exact ih.tail (addEdge_adj.mpr (Or.inl hab))

/-- Adding an edge preserves reachability. -/
private theorem reach_addEdge {G : Digraph V} {x y r v : V}
    (h : Relation.ReflTransGen G.Adj r v) :
    Relation.ReflTransGen (addEdge G x y).Adj r v := by
  induction h with
  | refl => exact .refl
  | @tail a b _ hab ih => exact ih.tail (addEdge_adj.mpr (Or.inl hab))

/-- Modifying only `bfsLevel` preserves `treeDigraph` reachability. -/
private theorem treePath_congr_pred {bfs₁ bfs₂ : BFSState V} {a b : V}
    (hpred : bfs₁.pred = bfs₂.pred)
    (hpath : Relation.ReflTransGen bfs₁.treeDigraph.Adj a b) :
    Relation.ReflTransGen bfs₂.treeDigraph.Adj a b := by
  induction hpath with
  | refl => exact .refl
  | @tail c d _ hcd ih =>
    have h1 : bfs₁.pred d = some c := (BFSState.treeDigraph_adj bfs₁ c d).mp hcd
    exact ih.tail ((BFSState.treeDigraph_adj bfs₂ c d).mpr (hpred ▸ h1))

/-- The set of vertices in `InPrefix st.bfs st.p` forms a `Finset` of exact cardinality `st.p`. -/
private theorem prefix_finset_card [Fintype V] {G : Digraph V} {r x y : V} {adjSucc : V → List V}
    {S₀ : BFSState V} {lx lvl start₀ end₀ curIdx : ℕ} {st : IncLoopState V}
    (hI : IncBaseInv G r x y adjSucc S₀ lx lvl start₀ end₀ curIdx st) :
    ∃ A : Finset V, A.card = st.p ∧ ∀ v, v ∈ A ↔ InPrefix st.bfs st.p v := by
  classical
  let f : Fin st.p → V := fun j ↦ st.bfs.bfsRevInt[j.1]'(by have := hI.p_le_revLen; omega)
  have hf : Function.Injective f := fun a b hab ↦ Fin.ext <|
    hI.prefix_nodup a.1 b.1 a.2 b.2 (by
      rw [List.getElem?_eq_getElem (by have := hI.p_le_revLen; omega),
        List.getElem?_eq_getElem (by have := hI.p_le_revLen; omega)]
      exact congrArg some hab)
  refine ⟨Finset.univ.image f, ?_, fun v ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨i, hi, List.getElem?_eq_getElem (by have := hI.p_le_revLen; omega)⟩
    · rintro ⟨i, hi, hget⟩
      refine ⟨⟨i, hi⟩, ?_⟩
      rw [List.getElem?_eq_getElem (by have := hI.p_le_revLen; omega)] at hget
      exact Option.some.inj hget

/-- In `IncBaseInv`, the prefix length `st.p` never exceeds `Fintype.card V`. -/
private theorem p_le_card [Fintype V] {G : Digraph V} {r x y : V} {adjSucc : V → List V}
    {S₀ : BFSState V} {lx lvl start₀ end₀ curIdx : ℕ} {st : IncLoopState V}
    (hI : IncBaseInv G r x y adjSucc S₀ lx lvl start₀ end₀ curIdx st) :
    st.p ≤ Fintype.card V := by
  rcases prefix_finset_card hI with ⟨A, hA_card, _⟩
  exact hA_card ▸ Finset.card_le_univ A

/-- In `IncBaseInv`, the finalized prefix length `st.p` never exceeds `st.numDiscovered`. -/
private theorem p_le_numDisc [Fintype V] {G : Digraph V} {r x y : V} {adjSucc : V → List V}
    {S₀ : BFSState V} {lx lvl start₀ end₀ curIdx : ℕ} {st : IncLoopState V}
    (hI : IncBaseInv G r x y adjSucc S₀ lx lvl start₀ end₀ curIdx st) :
    st.p ≤ st.numDiscovered := by
  classical
  rcases prefix_finset_card hI with ⟨A, hA_card, hA_mem⟩
  have hsub : A ⊆ Finset.univ.filter (fun v : V ↦ (st.bfs.bfsInt v).isSome) := by
    intro v hv
    rcases (hA_mem v).mp hv with ⟨i, hi, hget⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hI.bfsInt_prefix i v hi hget]; rfl
  rw [hI.numDisc_eq, ← hA_card]
  exact Finset.card_le_card hsub

/-- If `st.p < st.numDiscovered`, some vertex outside `InPrefix st.bfs st.p` has `S₀.bfsInt`
defined (and is therefore reachable in `G`). -/
private theorem exists_unfin_of_p_lt_numDisc [Fintype V] {G : Digraph V} {r x y : V}
    {adjSucc : V → List V} {S₀ : BFSState V} {lx lvl start₀ end₀ curIdx : ℕ}
    {st : IncLoopState V}
    (hI : IncBaseInv G r x y adjSucc S₀ lx lvl start₀ end₀ curIdx st)
    (hlt : st.p < st.numDiscovered) :
    ∃ v, ¬ InPrefix st.bfs st.p v ∧ (S₀.bfsInt v).isSome := by
  classical
  rcases prefix_finset_card hI with ⟨A, hA_card, hA_mem⟩
  let D : Finset V := Finset.univ.filter fun v ↦ (st.bfs.bfsInt v).isSome
  have hlt_card : A.card < D.card := by rw [hA_card, ← hI.numDisc_eq]; exact hlt
  have hnot_sub : ¬ D ⊆ A := fun h ↦ by have := Finset.card_le_card h; omega
  rcases Finset.not_subset.mp hnot_sub with ⟨v, hvD, hvA⟩
  have hv_not : ¬ InPrefix st.bfs st.p v := fun h ↦ hvA ((hA_mem v).mpr h)
  simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hvD
  exact ⟨v, hv_not, by rwa [← hI.unfin_bfsInt v hv_not]⟩

/-- After completing all parents at level `lvl` (`curIdx = end₀ + 1`), `InPrefix st1.bfs st1.p`
holds precisely the vertices at distance `≤ lvl` in `addEdge G x y`. -/
private theorem inPrefix_iff_dist_le [Fintype V] {G : Digraph V} {r x y : V}
    {adjSucc : V → List V} {S₀ : BFSState V} {lx lvl start₀ end₀ : ℕ}
    {st1 : IncLoopState V}
    (hI1 : IncBaseInv G r x y adjSucc S₀ lx lvl start₀ end₀ (end₀ + 1) st1) (v : V) :
    InPrefix st1.bfs st1.p v ↔ ∃ d ≤ lvl, dist (addEdge G x y) r v = d := by
  let G' := addEdge G x y
  constructor
  · rintro ⟨i, hi, hget⟩
    by_cases hi_end : i < end₀ + 1
    · rcases (hI1.prefix_dist_lt v).mp ⟨i, hi_end, hget⟩ with ⟨d, hd, hdd⟩
      exact ⟨d, by omega, hdd⟩
    · exact ⟨lvl, le_rfl, (hI1.prefix_cur_lvl i v (by omega) hi hget).1⟩
  · rintro ⟨d, hdle, hdd⟩
    by_cases hdlt : d < lvl
    · exact ((hI1.prefix_dist_lt v).mpr ⟨d, hdlt, hdd⟩).mono hI1.p_ge
    · have hdeq : d = lvl := by omega
      subst d
      have := hI1.lvl_ge
      rcases exists_pred_of_dist_eq_succ
        (show dist G' r v = (((lvl - 1) + 1 : ℕ) : ℕ∞) by
          simpa [show lvl - 1 + 1 = lvl by omega] using hdd) with ⟨u₀, hu₀_adj, hu₀_dist⟩
      have hu₀_pre : InPrefix st1.bfs (end₀ + 1) u₀ :=
        (hI1.prefix_dist_lt u₀).mpr ⟨lvl - 1, by omega, hu₀_dist⟩
      have hex : ∃ j < end₀ + 1, ∃ u, st1.bfs.bfsRevInt[j]? = some u ∧ G'.Adj u v := by
        rcases hu₀_pre with ⟨j, hj, hget⟩; exact ⟨j, hj, u₀, hget, hu₀_adj⟩
      classical
      let jmin := Nat.find hex
      rcases Nat.find_spec hex with ⟨hj_lt, u, hu_get, hu_adj⟩
      have hu_opt : IsOptParent G' st1.bfs (end₀ + 1) u v := by
        refine ⟨hu_adj, ⟨jmin, hj_lt, hu_get⟩, fun a ⟨ja, hja, ha_get⟩ ha_adj ↦ ?_⟩
        exact ⟨jmin, ja, hI1.bfsInt_prefix jmin u (by have := hI1.p_ge; omega) hu_get,
          hI1.bfsInt_prefix ja a (by have := hI1.p_ge; omega) ha_get,
          Nat.find_min' hex ⟨hja, a, ha_get, ha_adj⟩⟩
      exact hI1.done_parents_complete u jmin v hj_lt hu_get hdd hu_opt

/-- Updated `bfsLevel` array `bl1` at the end of level `lvl` (`Incremental.lean` lines 361–366)
agrees with `st1.bfs.bfsLevel` on `0 .. lvl - 1`, has length `≥ lvl + 1`, and stores `st1.p - 1`
at index `lvl`. -/
private theorem bl1_spec [Fintype V] {G : Digraph V} {r x y : V} {adjSucc : V → List V}
    {S₀ : BFSState V} {lx lvl start₀ end₀ : ℕ} {st1 : IncLoopState V} {newnode : Bool}
    (hS₀ : ValidBFSState G r S₀)
    (hI1 : IncBaseInv G r x y adjSucc S₀ lx lvl start₀ end₀ (end₀ + 1) st1)
    (hnew : newnode = (S₀.level y).isNone)
    (hbl_len_of_old : newnode = false → st1.bfs.bfsLevel.length = S₀.bfsLevel.length)
    (hdist_lvl : ∃ w, dist (addEdge G x y) r w = lvl) :
    let bl1 :=
      if lvl < st1.bfs.bfsLevel.length then
        st1.bfs.bfsLevel.set lvl (st1.p - 1)
      else if newnode && lvl ≥ st1.bfs.bfsLevel.length - 1 then
        st1.bfs.bfsLevel ++ [st1.p - 1]
      else st1.bfs.bfsLevel
    lvl + 1 ≤ bl1.length ∧
    bl1[lvl]? = some (st1.p - 1) ∧
    (∀ l < lvl, bl1[l]? = st1.bfs.bfsLevel[l]?) ∧
    (newnode = false → bl1.length = S₀.bfsLevel.length) := by
  dsimp only
  by_cases hlt : lvl < st1.bfs.bfsLevel.length
  · simp only [hlt, ↓reduceIte]
    refine ⟨by simp; omega, by simp [hlt], fun l hl ↦ by
      rw [List.getElem?_set_ne (by omega)], fun hf ↦ by simp [hbl_len_of_old hf]⟩
  · have hge : st1.bfs.bfsLevel.length ≤ lvl := Nat.le_of_not_lt hlt
    have heq : lvl = st1.bfs.bfsLevel.length := by have := hI1.bfsLevel_len_ge; omega
    have hnew_t : newnode = true := by
      cases hnt : newnode with
      | true => rfl
      | false =>
        exfalso
        have hy_some : (S₀.level y).isSome = true := by
          cases hly : S₀.level y <;> simp_all
        have hy_reach : Relation.ReflTransGen G.Adj r y := (hS₀.reach_iff y).mp hy_some
        rcases hdist_lvl with ⟨w, hdw⟩
        have hw_reach' : Relation.ReflTransGen (addEdge G x y).Adj r w :=
          dist_ne_top_iff.mp (by rw [hdw]; exact ENat.natCast_ne_top lvl)
        have hw_reach : Relation.ReflTransGen G.Adj r w :=
          (reachable_addEdge_iff_of_reachable hy_reach w).mp hw_reach'
        rcases Option.isSome_iff_exists.mp ((hS₀.reach_iff w).mpr hw_reach) with ⟨dw, hdw0⟩
        have hdwG : dist G r w = dw := (hS₀.level_eq_some_iff_dist w dw).mp hdw0
        have hle : dist (addEdge G x y) r w ≤ dist G r w := dist_addEdge_le G r x y w
        rw [hdw, hdwG] at hle
        have h1 : lvl ≤ dw := Nat.cast_le.mp hle
        have h2 : dw < S₀.bfsLevel.length := hS₀.invI2.level_lt_length hdw0
        have h3 := hbl_len_of_old hnt
        omega
    simp only [hlt, ↓reduceIte, hnew_t, Bool.true_and, ge_iff_le,
      show st1.bfs.bfsLevel.length - 1 ≤ lvl by omega, decide_true, ↓reduceIte]
    refine ⟨by simp; omega, by simp [heq], fun l hl ↦ by
      rw [List.getElem?_append_left (by omega)], fun hf ↦ by cases hf⟩

/-- When Algorithm 1's outer loop terminates at line 375 (`st1.p = st1.bfs.bfsRevInt.length`,
`st1.nextLevel.nonempty = false`, and `¬ (newnode ∧ st1.p ≠ st1.numDiscovered)`), the truncated
state `{ bfs1 with bfsLevel := bl1.take (lvl + 1) }` is a full `ValidBFSState (addEdge G x y) r`. -/
private theorem incBFSLoop_finalize [Fintype V] {G : Digraph V} {r x y : V}
    {adjSucc : V → List V} {S₀ : BFSState V} {lx lvl start₀ end₀ : ℕ}
    {st1 : IncLoopState V} {newnode : Bool} {bl1 : List ℕ}
    (hS₀ : ValidBFSState G r S₀)
    (hSw1 : SweepInv G r x y adjSucc S₀ lx lvl start₀ end₀ (end₀ + 1) st1)
    (hnew : newnode = (S₀.level y).isNone)
    (hlx : S₀.level x = some lx)
    (hp_gt : end₀ + 1 < st1.p)
    (hp_len : st1.p = st1.bfs.bfsRevInt.length)
    (hnl_f : st1.nextLevel.nonempty = false)
    (hnum_eq : newnode = true → st1.p = st1.numDiscovered)
    (hbl_len : lvl + 1 ≤ bl1.length)
    (hbl_lvl : bl1[lvl]? = some (st1.p - 1))
    (hbl_prev : ∀ l < lvl, bl1[l]? = st1.bfs.bfsLevel[l]?) :
    ValidBFSState (addEdge G x y) r { st1.bfs with bfsLevel := bl1.take (lvl + 1) } := by
  let G' := addEdge G x y
  have hI1 := hSw1.base
  set blF := bl1.take (lvl + 1)
  set bfsF : BFSState V := { st1.bfs with bfsLevel := blF }
  have hblF_len : blF.length = lvl + 1 := by simp [blF, Nat.min_eq_left hbl_len]
  have hblF_prev : ∀ l < lvl, blF[l]? = st1.bfs.bfsLevel[l]? := fun l hl ↦ by
    rw [List.getElem?_take_of_lt (by omega), hbl_prev l hl]
  have hblF_lvl : blF[lvl]? = some (st1.p - 1) := by
    rw [List.getElem?_take_of_lt (by omega)]; exact hbl_lvl
  have hp_eq_num : st1.p = st1.numDiscovered := by
    cases hnt : newnode with
    | true => exact hnum_eq hnt
    | false =>
      have hy_some : (S₀.level y).isSome = true := by cases hly : S₀.level y <;> simp_all
      have hy_reach : Relation.ReflTransGen G.Adj r y := (hS₀.reach_iff y).mp hy_some
      have hle : st1.p ≤ st1.numDiscovered := p_le_numDisc hI1
      have hge : st1.numDiscovered ≤ st1.p := by
        classical
        have hsub : (Finset.univ.filter fun v : V ↦ (st1.bfs.bfsInt v).isSome) ⊆
            (Finset.univ.filter fun v : V ↦ (S₀.bfsInt v).isSome) := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          by_cases hpre : InPrefix st1.bfs st1.p v
          · rcases (inPrefix_iff_dist_le hI1 v).mp hpre with ⟨d, _, hd⟩
            have hr' : Relation.ReflTransGen G'.Adj r v :=
              dist_ne_top_iff.mp (by rw [hd]; exact ENat.natCast_ne_top d)
            have hr : Relation.ReflTransGen G.Adj r v :=
              (reachable_addEdge_iff_of_reachable hy_reach v).mp hr'
            exact (hS₀.bfsInt_isSome_iff v).mpr ((hS₀.reach_iff v).mpr hr)
          · rwa [hI1.unfin_bfsInt v hpre] at hv
        have hcard := Finset.card_le_card hsub
        rw [← hI1.numDisc_eq, card_bfsInt_eq_length hS₀] at hcard
        have hlen_eq : st1.bfs.bfsRevInt.length = max S₀.bfsRevInt.length st1.p := hI1.revLen_eq
        omega
      omega
  have hno_succ : ¬ ∃ w, dist G' r w = ((lvl + 1 : ℕ) : ℕ∞) := by
    rintro ⟨w, hdw⟩
    rcases exists_pred_of_dist_eq_succ hdw with ⟨q₀, hq₀_adj, hq₀_dist⟩
    have hq₀_pre : InPrefix st1.bfs st1.p q₀ :=
      (inPrefix_iff_dist_le hI1 q₀).mpr ⟨lvl, le_rfl, hq₀_dist⟩
    have hq₀_ge : end₀ + 1 ≤ hq₀_pre.choose :=
      hI1.prefix_idx_ge_of_dist_eq hq₀_pre.choose_spec.2 hq₀_dist
    have hex : ∃ j, end₀ + 1 ≤ j ∧ j < st1.p ∧
        ∃ q, st1.bfs.bfsRevInt[j]? = some q ∧ G'.Adj q w :=
      ⟨hq₀_pre.choose, hq₀_ge, hq₀_pre.choose_spec.1, q₀, hq₀_pre.choose_spec.2, hq₀_adj⟩
    classical
    let jmin := Nat.find hex
    rcases Nat.find_spec hex with ⟨hj_lo, hj_hi, q, hq_get, hq_adj⟩
    have hno_earlier : ∀ q' iq', end₀ + 1 ≤ iq' → iq' < jmin →
        st1.bfs.bfsRevInt[iq']? = some q' → ¬ G'.Adj q' w := fun q' iq' h1 h2 h3 ha ↦ by
      have := Nat.find_min' hex ⟨h1, by omega, q', h3, ha⟩; omega
    by_cases hq_scan : q ∈ st1.work.scannedVertices
    · have hcov := hI1.nextLevel_covered q jmin w hj_lo hj_hi hq_get hq_scan hq_adj hdw hno_earlier
      have hne : st1.nextLevel.nonempty = true := by
        rw [hI1.nextLevel_nonempty_iff]
        by_cases hp : S₀.pred w = some q
        · exact ⟨q, (hcov.1 hp).2⟩
        · rcases hcov.2 hp with ⟨zs, hzs, _⟩; exact ⟨q, by rw [hzs]; rfl⟩
      rw [hnl_f] at hne; cases hne
    · have hq_ex : st1.exclude q = false := hSw1.prefix_excl_false q jmin hj_hi hq_get hq_scan
      have hq_lvl : st1.bfs.level q = some lvl :=
        (hI1.prefix_cur_lvl jmin q hj_lo hj_hi hq_get).2.1
      have hq_dist : dist G' r q = lvl :=
        (hI1.prefix_cur_lvl jmin q hj_lo hj_hi hq_get).1
      have hq_ne_x : q ≠ x := by
        intro heq; subst q
        have hdx : dist G r x = lx := (hS₀.level_eq_some_iff_dist x lx).mp hlx
        have hdx' : dist G' r x = lx := (dist_addEdge_le_lx_iff hdx x lx le_rfl).mpr hdx
        rw [hdx'] at hq_dist
        have : lx = lvl := Nat.cast_injective hq_dist
        have := hI1.lvl_ge; omega
      have hq_adjG : G.Adj q w := (addEdge_adj.mp hq_adj).resolve_right (fun h ↦ hq_ne_x h.1)
      have hq_lvl0 : S₀.level q = some lvl :=
        (hI1.unscanned_order q jmin hj_hi hq_get hq_scan hq_ex).1.trans hq_lvl
      rcases hS₀.level_le_add_one_of_adj hq_lvl0 hq_adjG with ⟨lw, hlw0, _⟩
      have hw_bi0 : (S₀.bfsInt w).isSome = true := (hS₀.bfsInt_isSome_iff w).mpr (by simp [hlw0])
      have hw_not_pre : ¬ InPrefix st1.bfs st1.p w := hI1.not_inPrefix_of_dist_succ hdw
      have hw_bi : (st1.bfs.bfsInt w).isSome = true := by rwa [hI1.unfin_bfsInt w hw_not_pre]
      let A : Finset V := Finset.univ.filter fun v ↦ InPrefix st1.bfs st1.p v
      let D : Finset V := Finset.univ.filter fun v ↦ (st1.bfs.bfsInt v).isSome
      have hsub : A ⊆ D := by
        intro v hv
        simp only [A, D, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rcases hv with ⟨i, hi, hget⟩
        simp [hI1.bfsInt_prefix i v hi hget]
      have hA_card : A.card = st1.p := by
        let f : Fin st1.p → V := fun j ↦ st1.bfs.bfsRevInt[j.1]'(by omega)
        have hf : Function.Injective f := fun a b hab ↦ Fin.ext <|
          hI1.prefix_nodup a.1 b.1 a.2 b.2 (by
            rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
            exact congrArg some hab)
        have hA_eq : A = Finset.univ.image f := by
          ext v
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨i, hi, hget⟩
            refine ⟨⟨i, hi⟩, ?_⟩
            rw [List.getElem?_eq_getElem (by omega)] at hget
            exact Option.some.inj hget
          · rintro ⟨⟨i, hi⟩, rfl⟩
            exact ⟨i, hi, List.getElem?_eq_getElem (by omega)⟩
        rw [hA_eq, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
      have hssub : A ⊂ D := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
        have hwD : w ∈ D := by simp [D, hw_bi]
        rw [← heq] at hwD
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hwD
        exact hw_not_pre hwD⟩
      have hlt_c := Finset.card_lt_card hssub
      rw [hA_card, ← hI1.numDisc_eq] at hlt_c
      omega
  have hpre_iff_reach : ∀ v, InPrefix st1.bfs st1.p v ↔ Relation.ReflTransGen G'.Adj r v := by
    intro v
    rw [inPrefix_iff_dist_le hI1 v, ← dist_ne_top_iff]
    constructor
    · rintro ⟨d, _, hd⟩; rw [hd]; exact ENat.natCast_ne_top d
    · intro hne
      cases hd : dist G' r v with
      | top => exact (hne hd).elim
      | coe d =>
        by_cases hdle : d ≤ lvl
        · exact ⟨d, hdle, rfl⟩
        · exact (hno_succ (exists_dist_eq_of_le hd (lvl + 1) (by omega))).elim
  have hunfin_none : ∀ v, ¬ InPrefix st1.bfs st1.p v →
      st1.bfs.level v = none ∧ st1.bfs.pred v = none ∧ st1.bfs.bfsInt v = none := by
    intro v hnot
    have hnotG' : ¬ Relation.ReflTransGen G'.Adj r v := fun h ↦ hnot ((hpre_iff_reach v).mpr h)
    have hnotG : ¬ Relation.ReflTransGen G.Adj r v := fun h ↦ hnotG' (reach_addEdge h)
    have hl0 : S₀.level v = none := by
      cases hl : S₀.level v with
      | none => rfl
      | some d => exact (hnotG ((hS₀.reach_iff v).mp (by simp [hl]))).elim
    have hp0 : S₀.pred v = none := by
      cases hp : S₀.pred v with
      | none => rfl
      | some p =>
        rcases (hS₀.invI1.pred_spec hp).2 with ⟨_, _, hlv⟩
        rw [hl0] at hlv; cases hlv
    have hb0 : S₀.bfsInt v = none := by
      cases hb : S₀.bfsInt v with
      | none => rfl
      | some i =>
        have := (hS₀.bfsInt_isSome_iff v).mp (by simp [hb])
        rw [hl0] at this; cases this
    exact ⟨(hI1.unfin_level v hnot).trans hl0, (hI1.unfin_pred v hnot).trans hp0,
      (hI1.unfin_bfsInt v hnot).trans hb0⟩
  have hlevel_some_iff_pre : ∀ v, (st1.bfs.level v).isSome = true ↔ InPrefix st1.bfs st1.p v := by
    intro v
    constructor
    · intro hs
      by_contra hnot
      rw [(hunfin_none v hnot).1] at hs; cases hs
    · intro hpre
      rcases (inPrefix_iff_dist_le hI1 v).mp hpre with ⟨d, _, hd⟩
      rw [(hI1.level_prefix v d hpre).mpr hd]; rfl
  have hlevelStart_prev : ∀ l < lvl, bfsF.levelStart l = st1.bfs.levelStart l := by
    intro l hl
    cases l with
    | zero => simp [BFSState.levelStart_zero]
    | succ m =>
      simp only [BFSState.levelStart_succ, List.getD_eq_getElem?_getD]
      have := hblF_prev m (by omega)
      simp only [bfsF, this]
  have hlevelStart_lvl : bfsF.levelStart lvl = end₀ + 1 := by
    have := hI1.lvl_ge
    obtain ⟨m, hm⟩ : ∃ m, lvl = m + 1 := ⟨lvl - 1, by omega⟩
    rw [hm, BFSState.levelStart_succ, List.getD_eq_getElem?_getD]
    have h1 := hblF_prev m (by omega)
    have h2 : st1.bfs.bfsLevel[m]? = some end₀ := by simpa [hm] using hI1.bfsLevel_prev
    change (blF[m]?).getD 0 + 1 = end₀ + 1
    rw [h1, h2]; rfl
  have hblF_get_prev : ∀ (l : ℕ) (hl : l < blF.length) (hlt : l < lvl),
      blF[l] = st1.bfs.bfsLevel[l]'(by have := hI1.bfsLevel_len_ge; omega) := by
    intro l hl hlt
    have h1 := hblF_prev l hlt
    rw [List.getElem?_eq_getElem hl,
      List.getElem?_eq_getElem (by have := hI1.bfsLevel_len_ge; omega)] at h1
    exact Option.some.inj h1
  have hblF_get_lvl : blF[lvl]'(by omega) = st1.p - 1 := by
    have h1 := hblF_lvl
    rw [List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some.inj h1
  refine
    { reach_iff := fun v ↦ (hlevel_some_iff_pre v).trans (hpre_iff_reach v)
      invI1 :=
        { level_root := hI1.level_root
          pred_root := hI1.pred_root
          pred_spec := fun v p hp ↦ by
            have hvpre : InPrefix st1.bfs st1.p v := by
              by_contra hnot; rw [(hunfin_none v hnot).2.1] at hp; cases hp
            rcases hI1.pred_prefix_spec v p hvpre hp with ⟨hadj, _, d, h1, h2⟩
            exact ⟨hadj, d, h1, h2⟩
          pred_isSome_of_ne_root := fun v hv hvne ↦
            hI1.pred_prefix_isSome v ((hlevel_some_iff_pre v).mp hv) hvne }
      invI2 :=
        { bfsLevel_nonempty := by change 0 < blF.length; omega
          bfsLevel_zero := by
            change blF[0]? = some 0
            rw [hblF_prev 0 (by have := hI1.lvl_ge; omega)]
            exact hI1.bfsLevel_zero
          bfsLevel_strictMono := fun l₁ l₂ h₁ h₂ hlt ↦ by
            change l₁ < blF.length at h₁; change l₂ < blF.length at h₂
            change blF[l₁] < blF[l₂]
            by_cases h2lt : l₂ < lvl
            · rw [hblF_get_prev l₁ h₁ (by omega), hblF_get_prev l₂ h₂ h2lt]
              exact hI1.bfsLevel_strictMono l₁ l₂ (by have := hI1.bfsLevel_len_ge; omega)
                (by have := hI1.bfsLevel_len_ge; omega) hlt h2lt
            · have hl2e : l₂ = lvl := by omega
              subst l₂
              rw [hblF_get_prev l₁ h₁ (by omega), hblF_get_lvl]
              have hlm1 : lvl - 1 < st1.bfs.bfsLevel.length := by
                have := hI1.lvl_ge; have := hI1.bfsLevel_len_ge; omega
              have hend_eq : st1.bfs.bfsLevel[lvl - 1] = end₀ := by
                have h := hI1.bfsLevel_prev
                rw [List.getElem?_eq_getElem hlm1] at h; exact Option.some.inj h
              have hle_end : st1.bfs.bfsLevel[l₁]'(by have := hI1.bfsLevel_len_ge; omega) ≤
                  end₀ := by
                by_cases h1e : l₁ = lvl - 1
                · subst l₁; omega
                · have := hI1.bfsLevel_strictMono l₁ (lvl - 1)
                    (by have := hI1.bfsLevel_len_ge; omega) hlm1 (by omega)
                    (by have := hI1.lvl_ge; omega)
                  omega
              omega
          bfsLevel_last := by
            change blF.getLast? = some (st1.bfs.bfsRevInt.length - 1)
            rw [List.getLast?_eq_getElem?, show blF.length - 1 = lvl by omega, hblF_lvl, hp_len]
          level_block_iff := fun l hl i hi ↦ by
            change l < blF.length at hl; change i < st1.bfs.bfsRevInt.length at hi
            change st1.bfs.level st1.bfs.bfsRevInt[i] = some l ↔
              bfsF.levelStart l ≤ i ∧ i ≤ blF[l]
            by_cases hlt : l < lvl
            · rw [hlevelStart_prev l hlt, hblF_get_prev l hl hlt]
              by_cases hi_end : i < end₀ + 1
              · exact hI1.level_block_prev l (by have := hI1.bfsLevel_len_ge; omega) hlt i hi hi_end
              · have hlvl_i : st1.bfs.level st1.bfs.bfsRevInt[i] = some lvl :=
                  (hI1.prefix_cur_lvl i st1.bfs.bfsRevInt[i] (by omega) (by omega)
                    (List.getElem?_eq_getElem hi)).2.1
                have hbl_le_end : st1.bfs.bfsLevel[l]'(by have := hI1.bfsLevel_len_ge; omega) ≤
                    end₀ := by
                  have hlm1 : lvl - 1 < st1.bfs.bfsLevel.length := by
                    have := hI1.lvl_ge; have := hI1.bfsLevel_len_ge; omega
                  have hend_eq : st1.bfs.bfsLevel[lvl - 1] = end₀ := by
                    have h := hI1.bfsLevel_prev
                    rw [List.getElem?_eq_getElem hlm1] at h; exact Option.some.inj h
                  by_cases hle : l = lvl - 1
                  · subst l; omega
                  · have := hI1.bfsLevel_strictMono l (lvl - 1)
                      (by have := hI1.bfsLevel_len_ge; omega) hlm1 (by omega)
                      (by have := hI1.lvl_ge; omega)
                    omega
                constructor
                · intro h; rw [hlvl_i] at h; have := Option.some.inj h; omega
                · intro h; omega
            · have hle : l = lvl := by omega
              subst l
              rw [hlevelStart_lvl, hblF_get_lvl]
              constructor
              · intro h
                have hdist_i : dist G' r st1.bfs.bfsRevInt[i] = lvl :=
                  (hI1.level_prefix _ lvl ⟨i, by omega, List.getElem?_eq_getElem hi⟩).mp h
                have hge := hI1.prefix_idx_ge_of_dist_eq (List.getElem?_eq_getElem hi) hdist_i
                omega
              · intro ⟨hlo, hhi⟩
                exact (hI1.prefix_cur_lvl i st1.bfs.bfsRevInt[i] hlo (by omega)
                  (List.getElem?_eq_getElem hi)).2.1
          level_lt_length := fun v l hl ↦ by
            change st1.bfs.level v = some l at hl
            change l < blF.length
            have hvpre : InPrefix st1.bfs st1.p v :=
              (hlevel_some_iff_pre v).mp (by rw [hl]; rfl)
            have hdist := (hI1.level_prefix v l hvpre).mp hl
            rcases (inPrefix_iff_dist_le hI1 v).mp hvpre with ⟨d, hdle, hdd⟩
            rw [hdist] at hdd
            have : l = d := Nat.cast_injective hdd
            omega }
      invI3 :=
        { parent_min_bfsInt := fun v p hp u hu hadj ↦ by
            have hvpre : InPrefix st1.bfs st1.p v := by
              by_contra hnot; rw [(hunfin_none v hnot).2.1] at hp; cases hp
            have hupre : InPrefix st1.bfs st1.p u := (hlevel_some_iff_pre u).mp hu
            rcases hupre with ⟨iu, hiu, hu_get⟩
            by_cases hiu_end : iu < end₀ + 1
            · exact (hI1.opt_parent_prefix v p hvpre hp).2.2 u ⟨iu, hiu_end, hu_get⟩ hadj
            · rcases (hI1.pred_prefix_spec v p hvpre hp).2.1 with ⟨ip, hip, hp_get⟩
              exact ⟨ip, iu, hI1.bfsInt_prefix ip p (by have := hI1.p_ge; omega) hp_get,
                hI1.bfsInt_prefix iu u hiu hu_get, by omega⟩
          parent_bfsInt_mono := fun i j u v pu pv iu iv hij hu hv hpu hpv hiu hiv ↦ by
            have hj_lt : j < st1.p := by
              by_contra hge
              change st1.bfs.bfsRevInt[j]? = some v at hv
              rw [List.getElem?_eq_none (by omega)] at hv; cases hv
            exact hI1.parent_mono_prefix i j u v pu pv iu iv hij hj_lt hu hv hpu hpv hiu hiv }
      bfsRevInt_nodup := List.nodup_iff_injective_getElem.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ heq ↦ by
        change i < st1.bfs.bfsRevInt.length at hi
        change j < st1.bfs.bfsRevInt.length at hj
        exact Fin.ext <| hI1.prefix_nodup i j (by omega) (by omega) (by
          rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
          exact congrArg some heq)
      bfsRevInt_zero := hI1.revInt_zero
      bfsInt_iff_revInt := fun v i ↦ by
        constructor
        · intro hbi
          have hvpre : InPrefix st1.bfs st1.p v := by
            by_contra hnot; rw [(hunfin_none v hnot).2.2] at hbi; cases hbi
          rcases hvpre with ⟨j, hj, hget⟩
          have hje : j = i := Option.some.inj ((hI1.bfsInt_prefix j v hj hget).symm.trans hbi)
          exact hje ▸ hget
        · intro hget
          have hi : i < st1.p := by
            by_contra hge
            change st1.bfs.bfsRevInt[i]? = some v at hget
            rw [List.getElem?_eq_none (by omega)] at hget; cases hget
          exact hI1.bfsInt_prefix i v hi hget
      bfsInt_isSome_iff := fun v ↦ by
        constructor
        · intro hbi
          have hvpre : InPrefix st1.bfs st1.p v := by
            by_contra hnot; rw [(hunfin_none v hnot).2.2] at hbi; cases hbi
          exact (hlevel_some_iff_pre v).mpr hvpre
        · intro hl
          rcases (hlevel_some_iff_pre v).mp hl with ⟨i, hi, hget⟩
          change (st1.bfs.bfsInt v).isSome = true
          rw [hI1.bfsInt_prefix i v hi hget]; rfl
      succ_nodup := fun u ↦ by
        by_cases hu : ∃ iu < end₀ + 1, st1.bfs.bfsRevInt[iu]? = some u
        · rcases hu with ⟨iu, hiu, hget⟩
          exact (hI1.succ_done u iu hiu hget).1
        · exact (hSw1.succ_untouched u (fun ⟨iu, h1, _, h3⟩ ↦ hu ⟨iu, h1, h3⟩)).1
      mem_succ_iff := fun u w ↦ by
        by_cases hu : ∃ iu < end₀ + 1, st1.bfs.bfsRevInt[iu]? = some u
        · rcases hu with ⟨iu, hiu, hget⟩
          rw [(hI1.succ_done u iu hiu hget).2.1 w]
          constructor
          · exact And.right
          · intro hpw
            refine ⟨?_, hpw⟩
            by_contra hnot; rw [(hunfin_none w hnot).2.1] at hpw; cases hpw
        · rw [(hSw1.succ_untouched u (fun ⟨iu, h1, _, h3⟩ ↦ hu ⟨iu, h1, h3⟩)).2.1 w]
          constructor
          · rintro ⟨hnot, hpw0⟩
            have := (hunfin_none w hnot).2.1
            rw [hI1.unfin_pred w hnot, hpw0] at this; cases this
          · intro hpw
            exfalso
            have hwpre : InPrefix st1.bfs st1.p w := by
              by_contra hnot; rw [(hunfin_none w hnot).2.1] at hpw; cases hpw
            rcases (hI1.pred_prefix_spec w u hwpre hpw).2.1 with ⟨iu, hiu, hget⟩
            exact hu ⟨iu, hiu, hget⟩
      succ_sorted := fun u ↦ by
        by_cases hu : ∃ iu < end₀ + 1, st1.bfs.bfsRevInt[iu]? = some u
        · rcases hu with ⟨iu, hiu, hget⟩
          exact (hI1.succ_done u iu hiu hget).2.2
        · have hnil : st1.bfs.succ u = [] := by
            cases hs : st1.bfs.succ u with
            | nil => rfl
            | cons a as =>
              exfalso
              have ha := ((hSw1.succ_untouched u
                (fun ⟨iu, h1, _, h3⟩ ↦ hu ⟨iu, h1, h3⟩)).2.1 a).mp (by simp [hs])
              have := (hunfin_none a ha.1).2.1
              rw [hI1.unfin_pred a ha.1, ha.2] at this; cases this
          change (st1.bfs.succ u).IsChain _
          rw [hnil]; exact .nil }

/-- Advancing `SweepInv` from completed level `lvl` (`curIdx = end₀ + 1`) to the start of level
`lvl + 1` (`start₀' = end₀ + 1`, `end₀' = st1.p - 1`, `thisLevel' = st1.nextLevel`,
`nextLevel' = IncMap.empty`). -/
private theorem incBFSLoop_step_next [Fintype V] {G : Digraph V} {r x y : V}
    {adjSucc : V → List V} {S₀ : BFSState V} {lx lvl start₀ end₀ : ℕ}
    {st1 : IncLoopState V} {bl1 : List ℕ}
    (hS₀ : ValidBFSState G r S₀) (hlx : S₀.level x = some lx)
    (hSw1 : SweepInv G r x y adjSucc S₀ lx lvl start₀ end₀ (end₀ + 1) st1)
    (hp_gt : end₀ + 1 < st1.p)
    (hbl_len : lvl + 1 ≤ bl1.length)
    (hbl_lvl : bl1[lvl]? = some (st1.p - 1))
    (hbl_prev : ∀ l < lvl, bl1[l]? = st1.bfs.bfsLevel[l]?) :
    let stNext : IncLoopState V :=
      { st1 with
        bfs := { st1.bfs with bfsLevel := bl1 }
        thisLevel := st1.nextLevel
        nextLevel := IncMap.empty }
    SweepInv G r x y adjSucc S₀ lx (lvl + 1) (end₀ + 1) (st1.p - 1) (end₀ + 1) stNext := by
  let G' := addEdge G x y
  have hI1 := hSw1.base
  set bfs1 : BFSState V := { st1.bfs with bfsLevel := bl1 }
  set stNext : IncLoopState V :=
    { st1 with bfs := bfs1, thisLevel := st1.nextLevel, nextLevel := IncMap.empty }
  have hp_eq : st1.p - 1 + 1 = st1.p := by omega
  have hbl_get_prev : ∀ (l : ℕ) (hl : l < bl1.length) (hlt : l < lvl),
      bl1[l] = st1.bfs.bfsLevel[l]'(by have := hI1.bfsLevel_len_ge; omega) := by
    intro l hl hlt
    have h1 := hbl_prev l hlt
    rw [List.getElem?_eq_getElem hl,
      List.getElem?_eq_getElem (by have := hI1.bfsLevel_len_ge; omega)] at h1
    exact Option.some.inj h1
  have hbl_get_lvl : bl1[lvl]'(by omega) = st1.p - 1 := by
    have h1 := hbl_lvl
    rw [List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some.inj h1
  have hlevelStart_prev : ∀ l < lvl, bfs1.levelStart l = st1.bfs.levelStart l := by
    intro l hl
    cases l with
    | zero => simp [BFSState.levelStart_zero]
    | succ m =>
      simp only [BFSState.levelStart_succ, List.getD_eq_getElem?_getD]
      have := hbl_prev m (by omega)
      simp only [bfs1, this]
  have hlevelStart_lvl : bfs1.levelStart lvl = end₀ + 1 := by
    have := hI1.lvl_ge
    obtain ⟨m, hm⟩ : ∃ m, lvl = m + 1 := ⟨lvl - 1, by omega⟩
    rw [hm, BFSState.levelStart_succ, List.getD_eq_getElem?_getD]
    have h1 := hbl_prev m (by omega)
    have h2 : st1.bfs.bfsLevel[m]? = some end₀ := by simpa [hm] using hI1.bfsLevel_prev
    change (bl1[m]?).getD 0 + 1 = end₀ + 1
    rw [h1, h2]; rfl
  have hopt_from_cur : ∀ q z,
      dist G' r z = ((lvl + 1 : ℕ) : ℕ∞) → G'.Adj q z →
      InPrefix st1.bfs st1.p q →
      (∀ q' iq' iq, end₀ + 1 ≤ iq' → iq' < st1.p → st1.bfs.bfsRevInt[iq']? = some q' →
        st1.bfs.bfsInt q = some iq → G'.Adj q' z → iq ≤ iq') →
      IsOptParent G' bfs1 (st1.p - 1 + 1) q z := by
    intro q z hzd hadj hqpre hmin
    rw [hp_eq]
    refine ⟨hadj, hqpre, fun u' ⟨iu', hiu', hu'_get⟩ hu'_adj ↦ ?_⟩
    rcases hqpre with ⟨iq, hiq, hq_get⟩
    have hq_bi : st1.bfs.bfsInt q = some iq := hI1.bfsInt_prefix iq q hiq hq_get
    have hu'_bi : st1.bfs.bfsInt u' = some iu' := hI1.bfsInt_prefix iu' u' hiu' hu'_get
    by_cases hiu'_lo : end₀ + 1 ≤ iu'
    · exact ⟨iq, iu', hq_bi, hu'_bi, hmin u' iu' iq hiu'_lo hiu' hu'_get hq_bi hu'_adj⟩
    · exfalso
      rcases (hI1.prefix_dist_lt u').mp ⟨iu', by omega, hu'_get⟩ with ⟨du', hdu'_lt, hdu'_eq⟩
      have hle : dist G' r z ≤ ((du' + 1 : ℕ) : ℕ∞) := by
        calc dist G' r z ≤ dist G' r u' + 1 := dist_le_dist_add_one hu'_adj
          _ = ((du' + 1 : ℕ) : ℕ∞) := by simp [G', hdu'_eq]
      rw [hzd] at hle
      have : lvl + 1 ≤ du' + 1 := Nat.cast_le.mp hle
      omega
  have hI_next : IncBaseInv G r x y adjSucc S₀ lx (lvl + 1) (end₀ + 1) (st1.p - 1) (end₀ + 1)
      stNext :=
    { lvl_ge := by have := hI1.lvl_ge; omega
      range_valid := ⟨le_rfl, by omega⟩
      p_ge := by change st1.p - 1 + 1 ≤ st1.p; omega
      p_le_revLen := hI1.p_le_revLen
      revLen_eq := hI1.revLen_eq
      numDisc_eq := hI1.numDisc_eq
      prefix_nodup := hI1.prefix_nodup
      revInt_zero := hI1.revInt_zero
      bfsInt_prefix := hI1.bfsInt_prefix
      prefix_dist_lt := fun v ↦ by
        change InPrefix st1.bfs (st1.p - 1 + 1) v ↔ ∃ d < lvl + 1, dist G' r v = d
        rw [hp_eq, inPrefix_iff_dist_le hI1 v]
        exact ⟨fun ⟨d, hd, h⟩ ↦ ⟨d, by omega, h⟩, fun ⟨d, hd, h⟩ ↦ ⟨d, by omega, h⟩⟩
      prefix_cur_lvl := fun i v hlo hhi _ ↦ by
        change i < st1.p at hhi; omega
      level_prefix := hI1.level_prefix
      level_root := hI1.level_root
      pred_root := hI1.pred_root
      pred_prefix_spec := fun v p hv hp ↦ by
        rcases hI1.pred_prefix_spec v p hv hp with ⟨h1, h2, d, h3, h4⟩
        exact ⟨h1, h2.mono (by have := hI1.p_ge; omega), d, h3, h4⟩
      pred_prefix_isSome := hI1.pred_prefix_isSome
      bfsLevel_len_ge := hbl_len
      bfsLevel_zero := by
        change bl1[0]? = some 0
        rw [hbl_prev 0 (by have := hI1.lvl_ge; omega)]; exact hI1.bfsLevel_zero
      bfsLevel_strictMono := fun l₁ l₂ h₁ h₂ hlt h2lt ↦ by
        change l₁ < bl1.length at h₁; change l₂ < bl1.length at h₂
        change bl1[l₁] < bl1[l₂]
        by_cases h2lt' : l₂ < lvl
        · rw [hbl_get_prev l₁ h₁ (by omega), hbl_get_prev l₂ h₂ h2lt']
          exact hI1.bfsLevel_strictMono l₁ l₂ (by have := hI1.bfsLevel_len_ge; omega)
            (by have := hI1.bfsLevel_len_ge; omega) hlt h2lt'
        · have hl2e : l₂ = lvl := by omega
          subst l₂
          rw [hbl_get_prev l₁ h₁ (by omega), hbl_get_lvl]
          have hlm1 : lvl - 1 < st1.bfs.bfsLevel.length := by
            have := hI1.lvl_ge; have := hI1.bfsLevel_len_ge; omega
          have hend_eq : st1.bfs.bfsLevel[lvl - 1] = end₀ := by
            have h := hI1.bfsLevel_prev
            rw [List.getElem?_eq_getElem hlm1] at h; exact Option.some.inj h
          have hle_end : st1.bfs.bfsLevel[l₁]'(by have := hI1.bfsLevel_len_ge; omega) ≤ end₀ := by
            by_cases h1e : l₁ = lvl - 1
            · subst l₁; omega
            · have := hI1.bfsLevel_strictMono l₁ (lvl - 1)
                (by have := hI1.bfsLevel_len_ge; omega) hlm1 (by omega)
                (by have := hI1.lvl_ge; omega)
              omega
          omega
      bfsLevel_prev := by simpa using hbl_lvl
      start₀_eq := by simpa using hlevelStart_lvl.symm
      level_block_prev := fun l hl hlt i hi hi_p ↦ by
        change l < bl1.length at hl; change i < st1.bfs.bfsRevInt.length at hi
        change st1.bfs.level st1.bfs.bfsRevInt[i] = some l ↔
          bfs1.levelStart l ≤ i ∧ i ≤ bl1[l]
        by_cases hlt' : l < lvl
        · rw [hlevelStart_prev l hlt', hbl_get_prev l hl hlt']
          by_cases hi_end : i < end₀ + 1
          · exact hI1.level_block_prev l (by have := hI1.bfsLevel_len_ge; omega) hlt' i hi hi_end
          · have hlvl_i : st1.bfs.level st1.bfs.bfsRevInt[i] = some lvl :=
              (hI1.prefix_cur_lvl i st1.bfs.bfsRevInt[i] (by omega) (by omega)
                (List.getElem?_eq_getElem hi)).2.1
            have hbl_le_end : st1.bfs.bfsLevel[l]'(by have := hI1.bfsLevel_len_ge; omega) ≤
                end₀ := by
              have hlm1 : lvl - 1 < st1.bfs.bfsLevel.length := by
                have := hI1.lvl_ge; have := hI1.bfsLevel_len_ge; omega
              have hend_eq : st1.bfs.bfsLevel[lvl - 1] = end₀ := by
                have h := hI1.bfsLevel_prev
                rw [List.getElem?_eq_getElem hlm1] at h; exact Option.some.inj h
              by_cases hle : l = lvl - 1
              · subst l; omega
              · have := hI1.bfsLevel_strictMono l (lvl - 1)
                  (by have := hI1.bfsLevel_len_ge; omega) hlm1 (by omega)
                  (by have := hI1.lvl_ge; omega)
                omega
            constructor
            · intro h; rw [hlvl_i] at h; have := Option.some.inj h; omega
            · intro h; omega
        · have hle : l = lvl := by omega
          subst l
          rw [hlevelStart_lvl, hbl_get_lvl]
          constructor
          · intro h
            have hdist_i : dist G' r st1.bfs.bfsRevInt[i] = lvl :=
              (hI1.level_prefix _ lvl ⟨i, by omega, List.getElem?_eq_getElem hi⟩).mp h
            have hge := hI1.prefix_idx_ge_of_dist_eq (List.getElem?_eq_getElem hi) hdist_i
            omega
          · intro ⟨hlo, hhi⟩
            exact (hI1.prefix_cur_lvl i st1.bfs.bfsRevInt[i] hlo (by omega)
              (List.getElem?_eq_getElem hi)).2.1
      opt_parent_prefix := fun v p hv hp ↦ by
        rcases hI1.opt_parent_prefix v p hv hp with ⟨hadj, hppre, hmin⟩
        refine ⟨hadj, hppre.mono (by have := hI1.p_ge; omega),
          fun u' ⟨iu', hiu', hu'_get⟩ hu'_adj ↦ ?_⟩
        by_cases hiu'_end : iu' < end₀ + 1
        · exact hmin u' ⟨iu', hiu'_end, hu'_get⟩ hu'_adj
        · rcases hppre with ⟨ip, hip, hp_get⟩
          exact ⟨ip, iu', hI1.bfsInt_prefix ip p (by have := hI1.p_ge; omega) hp_get,
            hI1.bfsInt_prefix iu' u' (by omega) hu'_get, by omega⟩
      parent_mono_prefix := hI1.parent_mono_prefix
      done_parents_complete := fun u iu v hiu hu hd hopt ↦ by
        exfalso
        rcases (hI1.prefix_dist_lt u).mp ⟨iu, hiu, hu⟩ with ⟨du, hdu_lt, hdu_eq⟩
        have hle : dist G' r v ≤ ((du + 1 : ℕ) : ℕ∞) := by
          calc dist G' r v ≤ dist G' r u + 1 := dist_le_dist_add_one hopt.1
            _ = ((du + 1 : ℕ) : ℕ∞) := by simp [G', hdu_eq]
        rw [hd] at hle
        have : lvl + 1 ≤ du + 1 := Nat.cast_le.mp hle
        omega
      succ_done := hI1.succ_done
      succ_after := fun u hnot ↦
        hSw1.succ_untouched u (fun ⟨iu, h1, _, h3⟩ ↦ hnot ⟨iu, by omega, by omega, h3⟩)
      unfin_level := hI1.unfin_level
      unfin_pred := hI1.unfin_pred
      unfin_bfsInt := hI1.unfin_bfsInt
      revInt_suffix := hI1.revInt_suffix
      thisLevel_dom_lvl := fun u hu ↦ by
        rcases hI1.nextLevel_dom_cur u hu with ⟨iq, h1, h2, h3, _⟩
        exact ⟨iq, h1, by omega, h3⟩
      thisLevel_bucket_spec := fun u qs hqs ↦ by
        rcases hI1.nextLevel_bucket_spec u qs hqs with ⟨hnd, hmem⟩
        rcases hI1.nextLevel_dom_cur u (by rw [hqs]; rfl) with ⟨iu, _, hiu_lt, hu_get, _⟩
        have hu_scan : u ∈ st1.work.scannedVertices :=
          hSw1.nextLevel_keys_scanned u (by rw [hqs]; rfl)
        refine ⟨hnd, fun z hz ↦ ?_⟩
        rcases hmem z hz with ⟨h1, h2, _, h4, h5, h6, h7⟩
        exact ⟨h1, hopt_from_cur u z h1 h2 ⟨iu, hiu_lt, hu_get⟩ h7, h4, h5, h6, Or.inr hu_scan⟩
      thisLevel_complete := fun u iu v hlo hhi hu hvd hopt hp_ne ↦ by
        have hiu_lt : iu < st1.p := by omega
        by_cases hu_scan : u ∈ st1.work.scannedVertices
        · have hno : ∀ q' iq', end₀ + 1 ≤ iq' → iq' < iu → st1.bfs.bfsRevInt[iq']? = some q' →
              ¬ G'.Adj q' v := fun q' iq' _ hlt hq'_get hq'_adj ↦ by
            rcases hopt.2.2 q' ⟨iq', by omega, hq'_get⟩ hq'_adj with ⟨iu1, iq1, h1, h2, hle⟩
            rw [hI1.bfsInt_prefix iu u hiu_lt hu] at h1
            rw [hI1.bfsInt_prefix iq' q' (by omega) hq'_get] at h2
            have := Option.some.inj h1; have := Option.some.inj h2; omega
          exact (hI1.nextLevel_covered u iu v hlo hiu_lt hu hu_scan hopt.1 hvd hno).2 hp_ne
        · exfalso
          have hu_ex : st1.exclude u = false := hSw1.prefix_excl_false u iu hiu_lt hu hu_scan
          have hu_lvl : st1.bfs.level u = some lvl :=
            (hI1.prefix_cur_lvl iu u hlo hiu_lt hu).2.1
          have hu_dist : dist G' r u = lvl :=
            (hI1.prefix_cur_lvl iu u hlo hiu_lt hu).1
          have hu_ne_x : u ≠ x := by
            intro heq; subst u
            have hdx : dist G r x = lx := (hS₀.level_eq_some_iff_dist x lx).mp hlx
            have hdx' : dist G' r x = lx := (dist_addEdge_le_lx_iff hdx x lx le_rfl).mpr hdx
            rw [hdx'] at hu_dist
            have : lx = lvl := Nat.cast_injective hu_dist; have := hI1.lvl_ge; omega
          have hu_adjG : G.Adj u v := (addEdge_adj.mp hopt.1).resolve_right (fun h ↦ hu_ne_x h.1)
          have hu_lvl0 : S₀.level u = some lvl :=
            (hI1.unscanned_order u iu hiu_lt hu hu_scan hu_ex).1.trans hu_lvl
          rcases hS₀.level_le_add_one_of_adj hu_lvl0 hu_adjG with ⟨lv, hlv0, hlv_le⟩
          have hlv_eq : lv = lvl + 1 := by
            have hdvG : dist G r v = lv := (hS₀.level_eq_some_iff_dist v lv).mp hlv0
            have hle' : dist G' r v ≤ dist G r v := dist_addEdge_le G r x y v
            rw [hvd, hdvG] at hle'
            have : lvl + 1 ≤ lv := Nat.cast_le.mp hle'; omega
          subst lv
          have hv_ne_r : v ≠ r := by
            intro heq; subst heq; rw [hS₀.invI1.level_root] at hlv0
            have := Option.some.inj hlv0; omega
          rcases Option.isSome_iff_exists.mp
            (hS₀.invI1.pred_isSome_of_ne_root (by simp [hlv0]) hv_ne_r) with ⟨pv, hpv0⟩
          rcases hS₀.invI3.parent_min_bfsInt hpv0 (by simp [hu_lvl0]) hu_adjG with
            ⟨ipv0, iu0, hipv0, hiu0, hle0⟩
          have hpv_ne_u : pv ≠ u := fun h ↦ hp_ne (h ▸ hpv0)
          have hipv_lt : ipv0 < iu0 := by
            by_contra hge
            have heq0 : ipv0 = iu0 := by omega
            subst heq0
            exact hpv_ne_u (Option.some.inj
              (((hS₀.bfsInt_iff_revInt pv ipv0).mp hipv0).symm.trans
                ((hS₀.bfsInt_iff_revInt u ipv0).mp hiu0)))
          rcases (hI1.unscanned_order u iu hiu_lt hu hu_scan hu_ex).2 pv ipv0 iu0 hipv0 hiu0
            hipv_lt with ⟨ipv, hipv_lt', hpv_get⟩
          have hpv_adj' : G'.Adj pv v := addEdge_adj.mpr (Or.inl (hS₀.invI1.pred_spec hpv0).1)
          rcases hopt.2.2 pv ⟨ipv, by omega, hpv_get⟩ hpv_adj' with ⟨iu1, ipv1, h1, h2, hle1⟩
          rw [hI1.bfsInt_prefix iu u hiu_lt hu] at h1
          rw [hI1.bfsInt_prefix ipv pv (by omega) hpv_get] at h2
          have := Option.some.inj h1; have := Option.some.inj h2; omega
      nextLevel_nonempty_iff := by simp [stNext]
      nextLevel_has_dist_succ := by simp [stNext]
      nextLevel_dom_cur := fun _ h ↦ by simp [stNext] at h
      nextLevel_bucket_spec := fun _ _ h ↦ by simp [stNext] at h
      nextLevel_covered := fun _ iq _ hlo hhi ↦ by change iq < st1.p at hhi; omega
      monitor_unfin_spec := fun z hz hmon ↦ by
        rcases hI1.monitor_unfin_spec z hz hmon with ⟨hex, hdisj⟩
        refine ⟨hex, ?_⟩
        rcases hdisj with ⟨_, _, iu, h1, h2, _⟩ | ⟨hd, q, iq, h1, h2, h3, h4, h5, _⟩
        · omega
        · exact Or.inl ⟨hd, q, iq, h1, by omega, h3, h4, h5, hSw1.nextLevel_keys_scanned q h5⟩
      monitor_rem_complete := fun u iu v hlo hhi hu hu_scan hp0 _ hvd hopt ↦ by
        have hiu_lt : iu < st1.p := by omega
        have hno : ∀ q' iq', end₀ + 1 ≤ iq' → iq' < iu → st1.bfs.bfsRevInt[iq']? = some q' →
            ¬ G'.Adj q' v := fun q' iq' _ hlt hq'_get hq'_adj ↦ by
          rcases hopt.2.2 q' ⟨iq', by omega, hq'_get⟩ hq'_adj with ⟨iu1, iq1, h1, h2, hle⟩
          rw [hI1.bfsInt_prefix iu u hiu_lt hu] at h1
          rw [hI1.bfsInt_prefix iq' q' (by omega) hq'_get] at h2
          have := Option.some.inj h1; have := Option.some.inj h2; omega
        exact (hI1.nextLevel_covered u iu v hlo hiu_lt hu hu_scan hopt.1 hvd hno).1 hp0
      exclude_sound := fun z hex hnot ↦ by
        rcases hI1.exclude_sound z hex hnot with htl | hnl | hm
        · exfalso
          rcases htl with ⟨u, qs, hqs, hzq⟩
          have hd := ((hI1.thisLevel_bucket_spec u qs hqs).2 z hzq).1
          exact hnot ((inPrefix_iff_dist_le hI1 z).mpr ⟨lvl, le_rfl, hd⟩)
        · exact Or.inl hnl
        · exact Or.inr (Or.inr hm)
      unscanned_order := hI1.unscanned_order
      scanned_nodup := hI1.scanned_nodup
      scanned_in_prefix := hI1.scanned_in_prefix
      scanned_in_subtree := fun q hq ↦
        treePath_congr_pred (bfs₁ := st1.bfs) (bfs₂ := stNext.bfs) rfl
          (hI1.scanned_in_subtree q hq)
      edgesScanned_eq := hI1.edgesScanned_eq
      fastPathSkips_le := hI1.fastPathSkips_le
      verticesEmitted_le := hI1.verticesEmitted_le }
  exact
    { base := hI_next
      succ_untouched := fun u hnot ↦
        hSw1.succ_untouched u (fun ⟨iu, h1, _, h3⟩ ↦ hnot ⟨iu, h1, by omega, h3⟩)
      prefix_cur_lt := fun i _ hlo hhi _ ↦ by change i < st1.p at hhi; omega
      nextLevel_keys_scanned := fun _ h ↦ by simp [stNext] at h
      prefix_excl_false := hSw1.prefix_excl_false }

/-- Main inductive correctness and work-bound theorem for Algorithm 1's outer loop
(`incBFSLoop`). -/
theorem incBFSLoop_valid [Fintype V] [DecidableEq V] {G : Digraph V} {r x y : V}
    {A : AdjLists (addEdge G x y)} {S₀ : BFSState V} {lx : ℕ} {newnode : Bool}
    (hS₀ : ValidBFSState G r S₀) (hlx : S₀.level x = some lx)
    (hnew : newnode = (S₀.level y).isNone) :
    ∀ (fuel lvl start₀ end₀ : ℕ) (st : IncLoopState V),
      SweepInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ start₀ st →
      start₀ ≤ end₀ →
      st.p = end₀ + 1 →
      (newnode = false → st.bfs.bfsLevel.length = S₀.bfsLevel.length) →
      (∃ w, dist (addEdge G x y) r w = lvl) →
      st.work.parentsVisited ≤ start₀ →
      Fintype.card V + 1 - st.p ≤ fuel →
      let res := incBFSLoop A.adjSucc newnode fuel lvl start₀ end₀ st
      ValidBFSState (addEdge G x y) r res.1 ∧
      res.2.parentsVisited ≤ res.1.bfsRevInt.length ∧
      res.2.fastPathSkips ≤ res.2.parentsVisited ∧
      res.2.verticesEmitted ≤ res.1.bfsRevInt.length ∧
      res.2.scannedVertices.Nodup ∧
      (∀ q ∈ res.2.scannedVertices, Relation.ReflTransGen res.1.treeDigraph.Adj y q) ∧
      res.2.edgesScanned = (res.2.scannedVertices.map fun q ↦ (A.adjSucc q).length).sum := by
  intro fuel
  induction fuel with
  | zero =>
    intro lvl start₀ end₀ st hSw _ _ _ _ _ hfuel
    exfalso
    have := p_le_card hSw.base
    omega
  | succ fuel ih =>
    intro lvl start₀ end₀ st hSw hse hp_eq hbl_old hdist_lvl hpv_le hfuel
    let G' := addEdge G x y
    rw [incBFSLoop_succ]
    simp only [hse, ↓reduceIte]
    have hcount_eq : start₀ + (end₀ - start₀ + 1) = end₀ + 1 := by omega
    set st1 := incSweepParents A.adjSucc lvl (end₀ - start₀ + 1) start₀ st
    rcases incSweepParents_preserves hS₀ hlx (end₀ - start₀ + 1) start₀ st hSw (by omega) with
      ⟨hSw1', hbl1_eq, hp1_ge, _, _, hpv1_eq⟩
    have hbl1_eq' : st1.bfs.bfsLevel = st.bfs.bfsLevel := hbl1_eq
    have hpv1_eq' : st1.work.parentsVisited = st.work.parentsVisited + (end₀ - start₀ + 1) :=
      hpv1_eq
    have hSw1 : SweepInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ (end₀ + 1) st1 := hcount_eq ▸ hSw1'
    have hI1 := hSw1.base
    have hp1_gt : end₀ + 1 < st1.p := by
      rcases hdist_lvl with ⟨w, hdw⟩
      rcases (inPrefix_iff_dist_le hI1 w).mpr ⟨lvl, le_rfl, hdw⟩ with ⟨iw, hiw, hw_get⟩
      have hge := hI1.prefix_idx_ge_of_dist_eq hw_get hdw
      omega
    have hbl_spec := bl1_spec hS₀ hI1 hnew
      (fun hf ↦ (congrArg List.length hbl1_eq').trans (hbl_old hf)) hdist_lvl
    set bl1 :=
      if lvl < st1.bfs.bfsLevel.length then
        st1.bfs.bfsLevel.set lvl (st1.p - 1)
      else if newnode && lvl ≥ st1.bfs.bfsLevel.length - 1 then
        st1.bfs.bfsLevel ++ [st1.p - 1]
      else st1.bfs.bfsLevel
    have hex_next_of_lt_S0 : st1.p < S₀.bfsRevInt.length →
        ∃ z, dist G' r z = ((lvl + 1 : ℕ) : ℕ∞) := by
      intro hlt_S0
      classical
      let Aset : Finset V := Finset.univ.filter fun v ↦ InPrefix st1.bfs st1.p v
      let Sset : Finset V := S₀.bfsRevInt.toFinset
      have hA_card : Aset.card = st1.p := by
        let f : Fin st1.p → V := fun j ↦
          st1.bfs.bfsRevInt[j.1]'(by have := hI1.p_le_revLen; omega)
        have hf : Function.Injective f := fun a b hab ↦ Fin.ext <|
          hI1.prefix_nodup a.1 b.1 a.2 b.2 (by
            rw [List.getElem?_eq_getElem (by have := hI1.p_le_revLen; omega),
              List.getElem?_eq_getElem (by have := hI1.p_le_revLen; omega)]
            exact congrArg some hab)
        have hA_eq : Aset = Finset.univ.image f := by
          ext v
          simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨i, hi, hget⟩
            refine ⟨⟨i, hi⟩, ?_⟩
            rw [List.getElem?_eq_getElem (by have := hI1.p_le_revLen; omega)] at hget
            exact Option.some.inj hget
          · rintro ⟨⟨i, hi⟩, rfl⟩
            exact ⟨i, hi, List.getElem?_eq_getElem (by have := hI1.p_le_revLen; omega)⟩
        rw [hA_eq, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
      have hS_card : Sset.card = S₀.bfsRevInt.length :=
        List.toFinset_card_of_nodup hS₀.bfsRevInt_nodup
      have hnot_sub : ¬ Sset ⊆ Aset := fun h ↦ by have := Finset.card_le_card h; omega
      rcases Finset.not_subset.mp hnot_sub with ⟨v, hvS, hvA⟩
      simp only [Sset, Aset, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ,
        true_and] at hvS hvA
      have hv_reach : Relation.ReflTransGen G.Adj r v := (hS₀.mem_bfsRevInt_iff v).mp hvS
      have hv_reach' : Relation.ReflTransGen G'.Adj r v := reach_addEdge hv_reach
      cases hdv : dist G' r v with
      | top => exact (dist_ne_top_iff.mpr hv_reach' hdv).elim
      | coe d =>
        have hd_gt : lvl + 1 ≤ d := by
          by_contra hlt; exact hvA ((inPrefix_iff_dist_le hI1 v).mpr ⟨d, by omega, hdv⟩)
        exact exists_dist_eq_of_le hdv (lvl + 1) hd_gt
    have hrecurse : (∃ z, dist G' r z = ((lvl + 1 : ℕ) : ℕ∞)) →
        let stNext : IncLoopState V :=
          { st1 with
            bfs := { st1.bfs with bfsLevel := bl1 }
            thisLevel := st1.nextLevel
            nextLevel := IncMap.empty }
        let res := incBFSLoop A.adjSucc newnode fuel (lvl + 1) st.p (st1.p - 1) stNext
        ValidBFSState G' r res.1 ∧
        res.2.parentsVisited ≤ res.1.bfsRevInt.length ∧
        res.2.fastPathSkips ≤ res.2.parentsVisited ∧
        res.2.verticesEmitted ≤ res.1.bfsRevInt.length ∧
        res.2.scannedVertices.Nodup ∧
        (∀ q ∈ res.2.scannedVertices, Relation.ReflTransGen res.1.treeDigraph.Adj y q) ∧
        res.2.edgesScanned = (res.2.scannedVertices.map fun q ↦ (A.adjSucc q).length).sum := by
      intro hdist_next
      have hSwNext := incBFSLoop_step_next hS₀ hlx hSw1 hp1_gt hbl_spec.1 hbl_spec.2.1
        hbl_spec.2.2.1
      rw [hp_eq]
      exact ih (lvl + 1) (end₀ + 1) (st1.p - 1) _ hSwNext (by omega) (by change st1.p = _; omega)
        hbl_spec.2.2.2 hdist_next (by change st1.work.parentsVisited ≤ end₀ + 1; omega)
        (by change Fintype.card V + 1 - st1.p ≤ fuel; have := p_le_card hI1; omega)
    split_ifs with hbr1 hbr2 hbr3
    · apply hrecurse
      rcases Bool.or_eq_true _ _ |>.mp hbr1 with hnl_t | hnew_disc
      · exact hI1.nextLevel_has_dist_succ hnl_t
      · have hne : st1.p ≠ st1.numDiscovered :=
          bne_iff_ne.mp ((Bool.and_eq_true _ _).mp hnew_disc).2
        have hlt_num : st1.p < st1.numDiscovered := by
          have := p_le_numDisc hI1; omega
        rcases exists_unfin_of_p_lt_numDisc hI1 hlt_num with ⟨v, hv_not_pre, hv_bi0⟩
        have hv_reach : Relation.ReflTransGen G.Adj r v :=
          (hS₀.reach_iff v).mp ((hS₀.bfsInt_isSome_iff v).mp hv_bi0)
        have hv_reach' : Relation.ReflTransGen G'.Adj r v := reach_addEdge hv_reach
        cases hdv : dist G' r v with
        | top => exact (dist_ne_top_iff.mpr hv_reach' hdv).elim
        | coe d =>
          have hd_gt : lvl + 1 ≤ d := by
            by_contra hlt; exact hv_not_pre ((inPrefix_iff_dist_le hI1 v).mpr ⟨d, by omega, hdv⟩)
          exact exists_dist_eq_of_le hdv (lvl + 1) hd_gt
    · have hp_len : st1.p = st1.bfs.bfsRevInt.length := beq_iff_eq.mp hbr2
      have hnl_f : st1.nextLevel.nonempty = false := by
        cases h : st1.nextLevel.nonempty with
        | false => rfl
        | true => exfalso; exact hbr1 (by simp [h])
      have hnum_eq : newnode = true → st1.p = st1.numDiscovered := by
        intro hnt
        by_contra hne
        exact hbr1 (by simp [hnt, bne_iff_ne, hne])
      have hval := incBFSLoop_finalize hS₀ hSw1 hnew hlx hp1_gt hp_len hnl_f hnum_eq
        hbl_spec.1 hbl_spec.2.1 hbl_spec.2.2.1
      refine ⟨hval, ?_, hI1.fastPathSkips_le, ?_, hI1.scanned_nodup,
        fun q hq ↦ treePath_congr_pred (bfs₁ := st1.bfs) rfl (hI1.scanned_in_subtree q hq),
        hI1.edgesScanned_eq⟩
      · change st1.work.parentsVisited ≤ st1.bfs.bfsRevInt.length; omega
      · change st1.work.verticesEmitted ≤ st1.bfs.bfsRevInt.length
        have := hI1.verticesEmitted_le; omega
    · exfalso
      have := beq_iff_eq.mp hbr3
      omega
    · have hp_ne_len : st1.p ≠ st1.bfs.bfsRevInt.length := fun h ↦ hbr2 (beq_iff_eq.mpr h)
      have hp_lt_S0 : st1.p < S₀.bfsRevInt.length := by
        have := hI1.p_le_revLen; have := hI1.revLen_eq; omega
      exact hrecurse (hex_next_of_lt_S0 hp_lt_S0)

end LoopHelpers

end Papers.arxiv_2604_12370
