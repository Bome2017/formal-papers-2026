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

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2604_12370.State

import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Static BFS Initialization for `BFSState`

Implements standard level-by-level static breadth-first search (`staticBFS`) producing a
`BFSState` from an adjacency-list directed graph and root, and proves that it satisfies
`ValidBFSState` (`main.tex` §1, lines 102–105 and 135–140).

## Main definitions

* `Papers.arxiv_2604_12370.initBFSState`: singleton root BFS state.
* `Papers.arxiv_2604_12370.staticBFS`: level-by-level static BFS producing a full `BFSState`.

## Main results

* `Papers.arxiv_2604_12370.staticBFS_valid`: `staticBFS A r` satisfies `ValidBFSState G r` on
  every finite directed graph `G` and root `r`.
-/

public section

namespace Papers.arxiv_2604_12370

universe u

variable {V : Type u}

/-- Initial single-vertex BFS state containing only the root `r` at level `0` and index `0`. -/
def initBFSState [DecidableEq V] (r : V) : BFSState V where
  pred := fun _ ↦ none
  level := fun w ↦ if w = r then some 0 else none
  succ := fun _ ↦ []
  bfsInt := fun w ↦ if w = r then some 0 else none
  bfsRevInt := [r]
  bfsLevel := [0]

/-- Expand a single frontier vertex `u` at level `ℓ` in static BFS, discovering unvisited
out-neighbors from `adjSucc u`. -/
def staticBFSExpandOne [DecidableEq V] (adjSucc : V → List V) (ℓ : ℕ) (u : V)
    (st : BFSState V × List V) : BFSState V × List V :=
  (adjSucc u).foldl (fun (acc : BFSState V × List V) v ↦
    let S := acc.1
    let nextF := acc.2
    if (S.level v).isSome then acc
    else
      let idx := S.bfsRevInt.length
      let S' : BFSState V :=
        { pred := fun w ↦ if w = v then some u else S.pred w
          level := fun w ↦ if w = v then some (ℓ + 1) else S.level w
          succ := fun w ↦ if w = u then S.succ u ++ [v] else S.succ w
          bfsInt := fun w ↦ if w = v then some idx else S.bfsInt w
          bfsRevInt := S.bfsRevInt ++ [v]
          bfsLevel := S.bfsLevel }
      (S', nextF ++ [v])) st

/-- One level sweep of static BFS, processing all vertices in `frontier` at level `ℓ` and appending
the end-index of level `ℓ + 1` to `bfsLevel` whenever `nextFrontier` is nonempty. -/
def staticBFSLoop [DecidableEq V] (adjSucc : V → List V) :
    ℕ → ℕ → List V → BFSState V → BFSState V
  | 0, _, _, S => S
  | fuel + 1, ℓ, frontier, S =>
    let res := frontier.foldl (fun acc u ↦ staticBFSExpandOne adjSucc ℓ u acc) (S, [])
    let S' := res.1
    let nextF := res.2
    if nextF.isEmpty then S'
    else
      let S'' := { S' with bfsLevel := S'.bfsLevel ++ [S'.bfsRevInt.length - 1] }
      staticBFSLoop adjSucc fuel (ℓ + 1) nextF S''

/-- Standard static BFS constructing a `BFSState` from adjacency lists `A` and root `r` on a
finite vertex type `V`. -/
def staticBFS [Fintype V] [DecidableEq V] {G : Digraph V} (A : AdjLists G) (r : V) : BFSState V :=
  staticBFSLoop A.adjSucc (Fintype.card V) 0 [r] (initBFSState r)

/-- Level-by-level prefix invariant maintained by `staticBFSLoop`. -/
private structure StaticInv (G : Digraph V) (r : V) (ℓ : ℕ) (frontier : List V)
    (S : BFSState V) : Prop where
  level_eq_dist_le : ∀ v d, S.level v = some d ↔ d ≤ ℓ ∧ dist G r v = d
  invI1 : InvI1 G r S
  bfsRevInt_nodup : S.bfsRevInt.Nodup
  bfsRevInt_zero : S.bfsRevInt[0]? = some r
  bfsInt_iff_revInt : ∀ v i, S.bfsInt v = some i ↔ S.bfsRevInt[i]? = some v
  bfsInt_isSome_iff : ∀ v, (S.bfsInt v).isSome ↔ (S.level v).isSome
  succ_nodup : ∀ u, (S.succ u).Nodup
  mem_succ_iff : ∀ u v, v ∈ S.succ u ↔ S.pred v = some u
  succ_sorted : ∀ u, (S.succ u).IsChain
    (fun a b ↦ ∃ ia ib, S.bfsInt a = some ia ∧ S.bfsInt b = some ib ∧ ia < ib)
  invI2 : InvI2 S
  bfsLevel_len : S.bfsLevel.length = ℓ + 1
  invI3 : InvI3 G S
  frontier_nodup : frontier.Nodup
  frontier_mem_iff : ∀ u, u ∈ frontier ↔ S.level u = some ℓ
  frontier_sorted : frontier.IsChain
    (fun a b ↦ ∃ ia ib, S.bfsInt a = some ia ∧ S.bfsInt b = some ib ∧ ia < ib)
  frontier_no_children : ∀ u ∈ frontier, S.succ u = []

/-- Inner invariant during the fold over a single level `ℓ` in `staticBFSLoop`. -/
private structure ExpandInv (G : Digraph V) (r : V) (ℓ : ℕ)
    (covered pDone rem : List V) (S₀ S : BFSState V) (nextF : List V) : Prop where
  level_old : ∀ v d, d ≤ ℓ → (S.level v = some d ↔ S₀.level v = some d)
  level_new_iff : ∀ v, S.level v = some (ℓ + 1) ↔ v ∈ nextF
  level_le_succ : ∀ v d, S.level v = some d → d ≤ ℓ + 1
  nextF_nodup : nextF.Nodup
  nextF_fresh : ∀ v ∈ nextF, S₀.level v = none
  nextF_dist : ∀ v ∈ nextF, dist G r v = ((ℓ + 1 : ℕ) : ℕ∞)
  done_covered : ∀ u ∈ covered, ∀ v, G.Adj u v → (S.level v).isSome
  nextF_parent_in_done : ∀ v ∈ nextF, ∃ u ∈ pDone, S.pred v = some u
  invI1 : InvI1 G r S
  bfsRevInt_eq : S.bfsRevInt = S₀.bfsRevInt ++ nextF
  bfsRevInt_nodup : S.bfsRevInt.Nodup
  bfsRevInt_zero : S.bfsRevInt[0]? = some r
  bfsInt_iff_revInt : ∀ v i, S.bfsInt v = some i ↔ S.bfsRevInt[i]? = some v
  bfsInt_isSome_iff : ∀ v, (S.bfsInt v).isSome ↔ (S.level v).isSome
  bfsInt_old : ∀ v i, S₀.bfsInt v = some i → S.bfsInt v = some i
  bfsLevel_eq : S.bfsLevel = S₀.bfsLevel
  succ_nodup : ∀ u, (S.succ u).Nodup
  mem_succ_iff : ∀ u v, v ∈ S.succ u ↔ S.pred v = some u
  succ_sorted : ∀ u, (S.succ u).IsChain
    (fun a b ↦ ∃ ia ib, S.bfsInt a = some ia ∧ S.bfsInt b = some ib ∧ ia < ib)
  rem_no_children : ∀ u ∈ rem, S.succ u = []
  invI3_old_parent : ∀ v p, S.pred v = some p → ∀ u,
    (S₀.level u).isSome → G.Adj u v →
    (∃ d < ℓ, S₀.level u = some d) ∨ u ∈ pDone →
    ∃ ip iu, S.bfsInt p = some ip ∧ S.bfsInt u = some iu ∧ ip ≤ iu
  invI3_mono : ∀ ⦃i j : ℕ⦄ ⦃u v pu pv : V⦄ ⦃iu iv : ℕ⦄,
    i < j → S.bfsRevInt[i]? = some u → S.bfsRevInt[j]? = some v →
    S.pred u = some pu → S.pred v = some pv →
    S.bfsInt pu = some iu → S.bfsInt pv = some iv → iu ≤ iv

private theorem staticInv_init [DecidableEq V] (G : Digraph V) (r : V) :
    StaticInv G r 0 [r] (initBFSState r) := by
  refine
    { level_eq_dist_le := fun v d ↦ by
        simp only [initBFSState]
        by_cases hvr : v = r
        · subst hvr
          simp only [↓reduceIte, Option.some.injEq, Nat.le_zero, dist_self]
          constructor
          · rintro rfl; exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, _⟩; rfl
        · simp only [hvr, ↓reduceIte, reduceCtorEq, false_iff, not_and]
          intro hd
          have h0 : d = 0 := Nat.le_zero.mp hd
          subst h0
          intro hdist
          have h0' : dist G r v = 0 := by simpa using hdist
          exact hvr (dist_eq_zero_iff.mp h0')
      invI1 :=
        { level_root := by simp [initBFSState]
          pred_root := rfl
          pred_spec := fun _ _ h ↦ by simp [initBFSState] at h
          pred_isSome_of_ne_root := fun v hv hne ↦ by simp [initBFSState, hne] at hv }
      bfsRevInt_nodup := List.nodup_singleton r
      bfsRevInt_zero := rfl
      bfsInt_iff_revInt := fun v i ↦ by
        simp only [initBFSState]
        cases i with
        | zero =>
          by_cases h : v = r
          · subst h; simp
          · simp [h, Ne.symm h]
        | succ m =>
          by_cases h : v = r <;> simp [h]
      bfsInt_isSome_iff := fun v ↦ by
        by_cases h : v = r <;> simp [initBFSState, h]
      succ_nodup := fun _ ↦ List.nodup_nil
      mem_succ_iff := fun _ _ ↦ by simp [initBFSState]
      succ_sorted := fun _ ↦ .nil
      invI2 :=
        { bfsLevel_nonempty := by simp [initBFSState]
          bfsLevel_zero := rfl
          bfsLevel_strictMono := fun l₁ l₂ h₁ h₂ hlt ↦ by simp [initBFSState] at h₁ h₂; omega
          bfsLevel_last := rfl
          level_block_iff := fun ℓ hℓ i hi ↦ by
            simp only [initBFSState, List.length_singleton] at hℓ hi
            have hℓ0 : ℓ = 0 := by omega
            have hi0 : i = 0 := by omega
            subst hℓ0; subst hi0
            simp [initBFSState]
          level_lt_length := fun v ℓ h ↦ by
            simp only [initBFSState] at h ⊢
            split_ifs at h with hv
            have h0 : 0 = ℓ := Option.some.inj h
            simp [← h0] }
      bfsLevel_len := rfl
      invI3 :=
        { parent_min_bfsInt := fun _ _ h ↦ by simp [initBFSState] at h
          parent_bfsInt_mono := fun _ _ _ _ _ _ _ _ _ _ _ h ↦ by simp [initBFSState] at h }
      frontier_nodup := List.nodup_singleton r
      frontier_mem_iff := fun u ↦ by
        by_cases h : u = r <;> simp [initBFSState, h]
      frontier_sorted := .singleton r
      frontier_no_children := fun _ _ ↦ rfl }

/-- Helper: strict chain ordering implies every element in `done` precedes `u` in `bfsInt`. -/
private theorem frontier_done_lt {G : Digraph V} {r : V} {ℓ : ℕ}
    {done rem : List V} {u : V} {S₀ : BFSState V}
    (h0 : StaticInv G r ℓ (done ++ u :: rem) S₀) :
    ∀ w ∈ done, ∃ iw iu, S₀.bfsInt w = some iw ∧ S₀.bfsInt u = some iu ∧ iw < iu := by
  intro w hw
  have hrel := List.isChain_iff_getElem.mp h0.frontier_sorted
  rcases List.mem_iff_getElem.mp hw with ⟨a, ha, rfl⟩
  have htrans : ∀ (d : ℕ) (hd : a + d + 1 < (done ++ u :: rem).length),
      ∃ ia ib, S₀.bfsInt ((done ++ u :: rem)[a]) = some ia ∧
        S₀.bfsInt ((done ++ u :: rem)[a + d + 1]) = some ib ∧ ia < ib := by
    intro d
    induction d with
    | zero => intro hd; simpa using hrel a hd
    | succ d ihd =>
      intro hd
      rcases ihd (by omega) with ⟨ia, im, hia, him, hlt1⟩
      rcases hrel (a + d + 1) hd with ⟨im', ib, him', hib, hlt2⟩
      rw [him] at him'
      have := Option.some.inj him'
      exact ⟨ia, ib, hia, hib, by omega⟩
  have hlen : done.length < (done ++ u :: rem).length := by simp
  have hbd : a + (done.length - a - 1) + 1 = done.length := by omega
  rcases htrans (done.length - a - 1) (by omega) with ⟨ia, ib, hia, hib, hlt⟩
  have hleft : (done ++ u :: rem)[a]'(by omega) = done[a] := List.getElem_append_left ha
  have hright : (done ++ u :: rem)[a + (done.length - a - 1) + 1]'(by omega) = u := by
    simp [hbd]
  exact ⟨ia, ib, hleft ▸ hia, hright ▸ hib, hlt⟩

/-- Helper: adding a single newly discovered child `v` of `u` at level `ℓ + 1` preserves `ExpandInv`
with `covered = done` and `pDone = done ++ [u]`. -/
private theorem expandOne_step [DecidableEq V] {G : Digraph V} {r : V} {ℓ : ℕ}
    {done rem : List V} {S₀ S : BFSState V} {nextF : List V} {u v : V}
    (h0 : StaticInv G r ℓ (done ++ u :: rem) S₀)
    (hE : ExpandInv G r ℓ done (done ++ [u]) rem S₀ S nextF)
    (hu_in : S₀.level u = some ℓ)
    (hu_bi : ∀ w ∈ done, ∃ iw iu, S₀.bfsInt w = some iw ∧ S₀.bfsInt u = some iu ∧ iw < iu)
    (hadj : G.Adj u v) (hfresh : ¬ (S.level v).isSome) :
    let idx := S.bfsRevInt.length
    let S' : BFSState V :=
      { pred := fun w ↦ if w = v then some u else S.pred w
        level := fun w ↦ if w = v then some (ℓ + 1) else S.level w
        succ := fun w ↦ if w = u then S.succ u ++ [v] else S.succ w
        bfsInt := fun w ↦ if w = v then some idx else S.bfsInt w
        bfsRevInt := S.bfsRevInt ++ [v]
        bfsLevel := S.bfsLevel }
    ExpandInv G r ℓ done (done ++ [u]) rem S₀ S' (nextF ++ [v]) := by
  intro idx S'
  have hv_none : S.level v = none := Option.not_isSome_iff_eq_none.mp hfresh
  have hv_none0 : S₀.level v = none := by
    cases hv0 : S₀.level v with
    | none => rfl
    | some d =>
      have hd_le : d ≤ ℓ := ((h0.level_eq_dist_le v d).mp hv0).1
      have hSv := (hE.level_old v d hd_le).mpr hv0
      rw [hv_none] at hSv
      cases hSv
  have hv_not_nextF : v ∉ nextF := by
    intro hmem
    have hSv := (hE.level_new_iff v).mpr hmem
    rw [hv_none] at hSv
    cases hSv
  have hv_not_rev : v ∉ S.bfsRevInt := by
    intro hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hj_eq⟩
    have hbi := (hE.bfsInt_iff_revInt v j).mpr (by rw [List.getElem?_eq_getElem hj, hj_eq])
    have hsome := (hE.bfsInt_isSome_iff v).mp (by simp [hbi])
    exact hfresh hsome
  have hv_ne_r : v ≠ r := by
    intro heq
    subst heq
    have := hE.invI1.level_root
    rw [hv_none] at this
    cases this
  have hSu : S.level u = some ℓ := (hE.level_old u ℓ le_rfl).mpr hu_in
  have hiu0 : (S₀.bfsInt u).isSome := (h0.bfsInt_isSome_iff u).mpr (by simp [hu_in])
  rcases Option.isSome_iff_exists.mp hiu0 with ⟨iu, hiu_eq0⟩
  have hiu_eq : S.bfsInt u = some iu := hE.bfsInt_old u iu hiu_eq0
  have hiu_lt_S0 : iu < S₀.bfsRevInt.length := by
    have hrev := (h0.bfsInt_iff_revInt u iu).mp hiu_eq0
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hrev
    cases hrev
  have hv_dist : dist G r v = ((ℓ + 1 : ℕ) : ℕ∞) := by
    have hdu : dist G r u = ℓ := ((h0.level_eq_dist_le u ℓ).mp hu_in).2
    apply le_antisymm
    · calc dist G r v ≤ dist G r u + 1 := dist_le_dist_add_one hadj
        _ = ((ℓ + 1 : ℕ) : ℕ∞) := by simp [hdu]
    · by_contra hlt
      have hlt' : dist G r v < ((ℓ + 1 : ℕ) : ℕ∞) := lt_of_not_ge hlt
      cases hdv : dist G r v with
      | top =>
        rw [hdv] at hlt'
        exact not_top_lt hlt'
      | coe dv =>
        rw [hdv] at hlt'
        have hdv_lt : dv < ℓ + 1 := Nat.cast_lt.mp hlt'
        have hSv0 := (h0.level_eq_dist_le v dv).mpr ⟨by omega, hdv⟩
        rw [hv_none0] at hSv0
        cases hSv0
  have hv_not_succ_u : v ∉ S.succ u := by
    intro hmem
    have hp := (hE.mem_succ_iff u v).mp hmem
    rcases (hE.invI1.pred_spec hp).2 with ⟨_, _, hlv⟩
    rw [hv_none] at hlv
    cases hlv
  have hS'_rev : S'.bfsRevInt = S₀.bfsRevInt ++ (nextF ++ [v]) := by
    simp [S', hE.bfsRevInt_eq, List.append_assoc]
  have hS'_bi_iff : ∀ w i, S'.bfsInt w = some i ↔ S'.bfsRevInt[i]? = some w := by
    intro w i
    simp only [S']
    by_cases hvw : w = v
    · subst hvw
      simp only [↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl
        simp [idx]
      · intro hget
        by_cases hlt : i < S.bfsRevInt.length
        · rw [List.getElem?_append_left hlt] at hget
          have hmem : w ∈ S.bfsRevInt := by
            rw [List.getElem?_eq_getElem hlt] at hget
            exact (Option.some.inj hget) ▸ List.getElem_mem hlt
          exact (hv_not_rev hmem).elim
        · have hge : S.bfsRevInt.length ≤ i := Nat.le_of_not_lt hlt
          rw [List.getElem?_append_right hge] at hget
          cases hd : i - S.bfsRevInt.length with
          | zero => omega
          | succ m =>
            rw [hd] at hget
            simp at hget
    · simp only [hvw, ↓reduceIte]
      rw [hE.bfsInt_iff_revInt w i]
      by_cases hlt : i < S.bfsRevInt.length
      · rw [List.getElem?_append_left hlt]
      · have hge : S.bfsRevInt.length ≤ i := Nat.le_of_not_lt hlt
        rw [List.getElem?_eq_none hge, List.getElem?_append_right hge]
        cases hd : i - S.bfsRevInt.length with
        | zero => simp [Ne.symm hvw]
        | succ m => simp
  have hS'_bi_old : ∀ w i, S.bfsInt w = some i → S'.bfsInt w = some i := by
    intro w i hwi
    simp only [S']
    split_ifs with hvw
    · subst hvw
      have hsome := (hE.bfsInt_isSome_iff w).mp (by simp [hwi])
      exact (hfresh hsome).elim
    · exact hwi
  have hu_not_rem : u ∉ rem := by
    have hnd := h0.frontier_nodup
    have hnd' := (List.nodup_append.mp hnd).2.1
    exact (List.nodup_cons.mp hnd').1
  refine
    { level_old := fun w d hd ↦ by
        simp only [S']
        split_ifs with hvw
        · subst hvw
          simp only [Option.some.injEq, hv_none0, reduceCtorEq, iff_false]
          omega
        · exact hE.level_old w d hd
      level_new_iff := fun w ↦ by
        simp only [S', List.mem_append, List.mem_singleton]
        split_ifs with hvw
        · simp [hvw]
        · rw [hE.level_new_iff w]
          simp [hvw]
      level_le_succ := fun w d hwd ↦ by
        simp only [S'] at hwd
        split_ifs at hwd with hvw
        · have := Option.some.inj hwd; omega
        · exact hE.level_le_succ w d hwd
      nextF_nodup := List.nodup_append.mpr
        ⟨hE.nextF_nodup, List.nodup_singleton v, fun a ha b hb hab ↦
          hv_not_nextF (by simpa [List.mem_singleton.mp hb, hab] using ha)⟩
      nextF_fresh := fun w hw ↦ by
        rcases List.mem_append.mp hw with hw | hw
        · exact hE.nextF_fresh w hw
        · rw [List.mem_singleton.mp hw]
          exact hv_none0
      nextF_dist := fun w hw ↦ by
        rcases List.mem_append.mp hw with hw | hw
        · exact hE.nextF_dist w hw
        · rw [List.mem_singleton.mp hw]
          exact hv_dist
      done_covered := fun a ha b hab ↦ by
        have hS_b := hE.done_covered a ha b hab
        simp only [S']
        split_ifs <;> simp [hS_b]
      nextF_parent_in_done := fun w hw ↦ by
        rcases List.mem_append.mp hw with hw | hw
        · rcases hE.nextF_parent_in_done w hw with ⟨a, ha, hpa⟩
          have hne : w ≠ v := fun heq ↦ hv_not_nextF (heq ▸ hw)
          exact ⟨a, ha, by simp [S', hne, hpa]⟩
        · rw [List.mem_singleton.mp hw]
          exact ⟨u, by simp, by simp [S']⟩
      invI1 :=
        { level_root := by simp [S', Ne.symm hv_ne_r, hE.invI1.level_root]
          pred_root := by simp [S', Ne.symm hv_ne_r, hE.invI1.pred_root]
          pred_spec := fun w p hp ↦ by
            simp only [S'] at hp ⊢
            split_ifs at hp with hvw
            · subst hvw
              have hpu : u = p := Option.some.inj hp
              subst hpu
              refine ⟨hadj, ℓ, ?_, by simp⟩
              split_ifs with huv
              · subst huv
                rw [hSu] at hv_none
                cases hv_none
              · exact hSu
            · rcases hE.invI1.pred_spec hp with ⟨hadj', d, hdp, hdw⟩
              refine ⟨hadj', d, ?_, by simp [hvw, hdw]⟩
              split_ifs with hpv
              · subst hpv
                rw [hdp] at hv_none
                cases hv_none
              · exact hdp
          pred_isSome_of_ne_root := fun w hw hne ↦ by
            simp only [S'] at hw ⊢
            split_ifs with hvw
            · simp
            · simp only [hvw, ↓reduceIte] at hw
              exact hE.invI1.pred_isSome_of_ne_root hw hne }
      bfsRevInt_eq := hS'_rev
      bfsRevInt_nodup := List.nodup_append.mpr
        ⟨hE.bfsRevInt_nodup, List.nodup_singleton v, fun a ha b hb hab ↦
          hv_not_rev (by simpa [List.mem_singleton.mp hb, hab] using ha)⟩
      bfsRevInt_zero := by
        simp only [S']
        have hpos : 0 < S.bfsRevInt.length := by
          cases h : S.bfsRevInt with
          | nil =>
            have := hE.bfsRevInt_zero
            simp [h] at this
          | cons _ _ => simp
        rw [List.getElem?_append_left hpos]
        exact hE.bfsRevInt_zero
      bfsInt_iff_revInt := hS'_bi_iff
      bfsInt_isSome_iff := fun w ↦ by
        simp only [S']
        by_cases hvw : w = v
        · simp [hvw]
        · simp only [hvw, ↓reduceIte]
          exact hE.bfsInt_isSome_iff w
      bfsInt_old := fun w i hi ↦ hS'_bi_old w i (hE.bfsInt_old w i hi)
      bfsLevel_eq := hE.bfsLevel_eq
      succ_nodup := fun w ↦ by
        simp only [S']
        split_ifs with hwu
        · subst hwu
          exact List.nodup_append.mpr ⟨hE.succ_nodup w, List.nodup_singleton v,
            fun a ha b hb hab ↦ hv_not_succ_u (by simpa [List.mem_singleton.mp hb, hab] using ha)⟩
        · exact hE.succ_nodup w
      mem_succ_iff := fun a b ↦ by
        simp only [S']
        by_cases hab : b = v
        · subst hab
          by_cases hau : a = u
          · subst hau; simp
          · simp only [hau, ↓reduceIte, Option.some.injEq, Ne.symm hau, iff_false]
            intro hmem
            have hp := (hE.mem_succ_iff a b).mp hmem
            rcases (hE.invI1.pred_spec hp).2 with ⟨_, _, hlb⟩
            rw [hv_none] at hlb
            cases hlb
        · by_cases hau : a = u
          · subst hau
            simp [hab, hE.mem_succ_iff]
          · simp [hab, hau, hE.mem_succ_iff]
      succ_sorted := fun w ↦ by
        simp only [S']
        split_ifs with hwu
        · subst hwu
          refine List.isChain_append.mpr ⟨?_, .singleton v, ?_⟩
          · exact (hE.succ_sorted w).imp fun a b ⟨ia, ib, hia, hib, hlt⟩ ↦
              ⟨ia, ib, hS'_bi_old a ia hia, hS'_bi_old b ib hib, hlt⟩
          · intro a ha b hb
            rw [List.head?_singleton, Option.mem_some_iff] at hb
            subst hb
            have ha_mem : a ∈ S.succ w := List.mem_of_getLast? ha
            have hpa : S.pred a = some w := (hE.mem_succ_iff w a).mp ha_mem
            rcases (hE.invI1.pred_spec hpa).2 with ⟨_, _, hla⟩
            rcases Option.isSome_iff_exists.mp ((hE.bfsInt_isSome_iff a).mpr (by simp [hla])) with
              ⟨ia, hia⟩
            have hia_lt : ia < idx := by
              have hrev := (hE.bfsInt_iff_revInt a ia).mp hia
              by_contra hge
              rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hrev
              cases hrev
            exact ⟨ia, idx, hS'_bi_old a ia hia, by simp, hia_lt⟩
        · exact (hE.succ_sorted w).imp fun a b ⟨ia, ib, hia, hib, hlt⟩ ↦
            ⟨ia, ib, hS'_bi_old a ia hia, hS'_bi_old b ib hib, hlt⟩
      rem_no_children := fun a ha ↦ by
        have hne : a ≠ u := fun heq ↦ hu_not_rem (heq ▸ ha)
        simp [S', hne, hE.rem_no_children a ha]
      invI3_old_parent := fun w p hp a ha hadj_aw ha_scope ↦ by
        simp only [S'] at hp
        split_ifs at hp with hvw
        · subst hvw
          have hup : u = p := Option.some.inj hp
          subst hup
          rcases ha_scope with ⟨da, hda_lt, hda⟩ | ha_done
          · exfalso
            have hda_dist : dist G r a = da := ((h0.level_eq_dist_le a da).mp hda).2
            have htri : dist G r w ≤ ((da + 1 : ℕ) : ℕ∞) := by
              calc dist G r w ≤ dist G r a + 1 := dist_le_dist_add_one hadj_aw
                _ = ((da + 1 : ℕ) : ℕ∞) := by simp [hda_dist]
            rw [hv_dist] at htri
            have : ℓ + 1 ≤ da + 1 := Nat.cast_le.mp htri
            omega
          · rcases List.mem_append.mp ha_done with ha_d | ha_u
            · exfalso
              exact hfresh (hE.done_covered a ha_d w hadj_aw)
            · rw [List.mem_singleton.mp ha_u]
              exact ⟨iu, iu, hS'_bi_old u iu hiu_eq, hS'_bi_old u iu hiu_eq, le_rfl⟩
        · rcases hE.invI3_old_parent w p hp a ha hadj_aw ha_scope with ⟨ip, ia, hip, hia, hle⟩
          exact ⟨ip, ia, hS'_bi_old p ip hip, hS'_bi_old a ia hia, hle⟩
      invI3_mono := fun i j a b pa pb ia ib hij hri hrj hpa hpb hia hib ↦ by
        by_cases hj_end : j = idx
        · subst hj_end
          have hb_eq : b = v := by
            simp only [S', idx] at hrj
            have : S.bfsRevInt.length ≤ S.bfsRevInt.length := le_rfl
            rw [List.getElem?_append_right this] at hrj
            exact (Option.some.inj (by simpa using hrj)).symm
          subst b
          have hpb_eq : pb = u := by
            simp only [S', ↓reduceIte, Option.some.injEq] at hpb
            exact hpb.symm
          subst pb
          have hib_eq : ib = iu := by
            have := hS'_bi_old u iu hiu_eq
            rw [this] at hib
            exact Option.some.inj hib.symm
          subst ib
          have hi_lt : i < S.bfsRevInt.length := hij
          have hri_S : S.bfsRevInt[i]? = some a := by
            simp only [S'] at hri
            rwa [List.getElem?_append_left hi_lt] at hri
          have ha_ne_v : a ≠ v := by
            intro heq
            subst heq
            exact hv_not_rev (List.mem_of_getElem? hri_S)
          have hpa_S : S.pred a = some pa := by
            simpa [S', ha_ne_v] using hpa
          have hia_S : S.bfsInt pa = some ia := by
            have hpa_ne_v : pa ≠ v := by
              intro heq
              subst heq
              rcases (hE.invI1.pred_spec hpa_S).2 with ⟨_, hlp, _⟩
              rw [hv_none] at hlp
              cases hlp
            simpa [S', hpa_ne_v] using hia
          by_cases ha_old : a ∈ S₀.bfsRevInt
          · rcases List.mem_iff_getElem.mp ha_old with ⟨ia0, hia0, ha0_eq⟩
            have ha_bi0 : S₀.bfsInt a = some ia0 := (h0.bfsInt_iff_revInt a ia0).mpr (by
              rw [List.getElem?_eq_getElem hia0, ha0_eq])
            have ha_some0 : (S₀.level a).isSome := (h0.bfsInt_isSome_iff a).mp (by simp [ha_bi0])
            rcases Option.isSome_iff_exists.mp ha_some0 with ⟨da, hda0⟩
            have hda_le : da ≤ ℓ := ((h0.level_eq_dist_le a da).mp hda0).1
            have hda_S : S.level a = some da := (hE.level_old a da hda_le).mpr hda0
            rcases (hE.invI1.pred_spec hpa_S).2 with ⟨dpa, hdpa_S, hda_S'⟩
            rw [hda_S] at hda_S'
            have hda_eq : da = dpa + 1 := Option.some.inj hda_S'
            have hdpa_0 : S₀.level pa = some dpa := (hE.level_old pa dpa (by omega)).mp hdpa_S
            have hpa_bi0 : S₀.bfsInt pa = some ia := by
              rcases Option.isSome_iff_exists.mp
                ((h0.bfsInt_isSome_iff pa).mpr (by simp [hdpa_0])) with ⟨ia', hia'⟩
              have h1 := hE.bfsInt_old pa ia' hia'
              rw [hia_S] at h1
              exact (Option.some.inj h1) ▸ hia'
            have hpa_lt_S0 : ia < S₀.bfsRevInt.length := by
              have hrev := (h0.bfsInt_iff_revInt pa ia).mp hpa_bi0
              by_contra hge
              rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hrev
              cases hrev
            have hpa_eq_rev : S₀.bfsRevInt[ia] = pa := Option.some.inj
              ((List.getElem?_eq_getElem hpa_lt_S0).symm.trans
                ((h0.bfsInt_iff_revInt pa ia).mp hpa_bi0))
            have hu_eq_rev : S₀.bfsRevInt[iu] = u := Option.some.inj
              ((List.getElem?_eq_getElem hiu_lt_S0).symm.trans
                ((h0.bfsInt_iff_revInt u iu).mp hiu_eq0))
            have hdpa_lt_bl := h0.invI2.level_lt_length hdpa_0
            have hℓ_lt_bl := h0.invI2.level_lt_length hu_in
            have hbp := (h0.invI2.level_block_iff dpa hdpa_lt_bl ia hpa_lt_S0).mp
              (hpa_eq_rev.symm ▸ hdpa_0)
            have hbu := (h0.invI2.level_block_iff ℓ hℓ_lt_bl iu hiu_lt_S0).mp
              (hu_eq_rev.symm ▸ hu_in)
            cases ℓ with
            | zero => omega
            | succ m =>
              have hstart : S₀.levelStart (m + 1) = S₀.bfsLevel[m]'(by omega) + 1 := by
                simp [BFSState.levelStart_succ, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (show m < S₀.bfsLevel.length by omega)]
              rw [hstart] at hbu
              have hmono : S₀.bfsLevel[dpa] ≤ S₀.bfsLevel[m]'(by omega) := by
                by_cases heq : dpa = m
                · subst heq; exact le_rfl
                · exact le_of_lt (h0.invI2.bfsLevel_strictMono hdpa_lt_bl (by omega) (by omega))
              omega
          · have ha_in_nextF : a ∈ nextF := by
              have ha_mem : a ∈ S.bfsRevInt := List.mem_of_getElem? hri_S
              rw [hE.bfsRevInt_eq, List.mem_append] at ha_mem
              exact ha_mem.resolve_left ha_old
            rcases hE.nextF_parent_in_done a ha_in_nextF with ⟨pa', hpa'_mem, hpa'_eq⟩
            rw [hpa_S] at hpa'_eq
            have heq_pa : pa = pa' := Option.some.inj hpa'_eq
            subst heq_pa
            rcases List.mem_append.mp hpa'_mem with hpa_d | hpa_u
            · rcases hu_bi pa hpa_d with ⟨ipa0, iu0', hipa0, hiu0', hlt⟩
              have h1 := hE.bfsInt_old pa ipa0 hipa0
              have h2 := hE.bfsInt_old u iu0' hiu0'
              rw [hia_S] at h1
              rw [hiu_eq] at h2
              have e1 := Option.some.inj h1
              have e2 := Option.some.inj h2
              omega
            · rw [List.mem_singleton.mp hpa_u] at hia_S
              rw [hiu_eq] at hia_S
              exact le_of_eq (Option.some.inj hia_S.symm)
        · have hj_lt : j < S.bfsRevInt.length := by
            have hj_le : j < (S.bfsRevInt ++ [v]).length := by
              by_contra hge
              rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hrj
              cases hrj
            simp only [List.length_append, List.length_singleton] at hj_le
            omega
          have hi_lt : i < S.bfsRevInt.length := by omega
          have hri_S : S.bfsRevInt[i]? = some a := by
            simp only [S'] at hri
            rwa [List.getElem?_append_left hi_lt] at hri
          have hrj_S : S.bfsRevInt[j]? = some b := by
            simp only [S'] at hrj
            rwa [List.getElem?_append_left hj_lt] at hrj
          have ha_ne : a ≠ v := fun h ↦ hv_not_rev (h ▸ List.mem_of_getElem? hri_S)
          have hb_ne : b ≠ v := fun h ↦ hv_not_rev (h ▸ List.mem_of_getElem? hrj_S)
          have hpa_S : S.pred a = some pa := by simpa [S', ha_ne] using hpa
          have hpb_S : S.pred b = some pb := by simpa [S', hb_ne] using hpb
          have hpa_ne : pa ≠ v := fun h ↦ by
            rcases (hE.invI1.pred_spec hpa_S).2 with ⟨_, hl, _⟩
            rw [h, hv_none] at hl; cases hl
          have hpb_ne : pb ≠ v := fun h ↦ by
            rcases (hE.invI1.pred_spec hpb_S).2 with ⟨_, hl, _⟩
            rw [h, hv_none] at hl; cases hl
          have hia_S : S.bfsInt pa = some ia := by simpa [S', hpa_ne] using hia
          have hib_S : S.bfsInt pb = some ib := by simpa [S', hpb_ne] using hib
          exact hE.invI3_mono hij hri_S hrj_S hpa_S hpb_S hia_S hib_S }

/-- Folding over a neighbor list of `u` preserves `ExpandInv` and marks every visited neighbor. -/
private theorem foldl_expand_aux [DecidableEq V] {G : Digraph V} {r : V} {ℓ : ℕ}
    {done rem : List V} {S₀ : BFSState V} {u : V}
    (h0 : StaticInv G r ℓ (done ++ u :: rem) S₀)
    (hu_in : S₀.level u = some ℓ)
    (hu_bi : ∀ w ∈ done, ∃ iw iu, S₀.bfsInt w = some iw ∧ S₀.bfsInt u = some iu ∧ iw < iu)
    (ns : List V) (hns : ∀ v ∈ ns, G.Adj u v)
    (st : BFSState V × List V)
    (hE : ExpandInv G r ℓ done (done ++ [u]) rem S₀ st.1 st.2) :
    let res := ns.foldl (fun (acc : BFSState V × List V) v ↦
      let S := acc.1
      let nextF := acc.2
      if (S.level v).isSome then acc
      else
        let idx := S.bfsRevInt.length
        let S' : BFSState V :=
          { pred := fun w ↦ if w = v then some u else S.pred w
            level := fun w ↦ if w = v then some (ℓ + 1) else S.level w
            succ := fun w ↦ if w = u then S.succ u ++ [v] else S.succ w
            bfsInt := fun w ↦ if w = v then some idx else S.bfsInt w
            bfsRevInt := S.bfsRevInt ++ [v]
            bfsLevel := S.bfsLevel }
        (S', nextF ++ [v])) st
    ExpandInv G r ℓ done (done ++ [u]) rem S₀ res.1 res.2 ∧
      (∀ w, (st.1.level w).isSome → (res.1.level w).isSome) ∧
      (∀ v ∈ ns, (res.1.level v).isSome) := by
  induction ns generalizing st with
  | nil => exact ⟨hE, fun _ h ↦ h, fun _ h ↦ by simp at h⟩
  | cons v vs ih =>
    simp only [List.foldl_cons]
    by_cases hvis : (st.1.level v).isSome
    · simp only [hvis, ↓reduceIte]
      rcases ih (fun x hx ↦ hns x (by simp [hx])) st hE with ⟨hE', hmono, hcov⟩
      refine ⟨hE', hmono, fun w hw ↦ ?_⟩
      rcases List.mem_cons.mp hw with rfl | hws
      · exact hmono w hvis
      · exact hcov w hws
    · simp only [hvis]
      have hstep := expandOne_step h0 hE hu_in hu_bi (hns v (by simp)) hvis
      let stNext : BFSState V × List V :=
        ({ pred := fun w ↦ if w = v then some u else st.1.pred w
           level := fun w ↦ if w = v then some (ℓ + 1) else st.1.level w
           succ := fun w ↦ if w = u then st.1.succ u ++ [v] else st.1.succ w
           bfsInt := fun w ↦ if w = v then some st.1.bfsRevInt.length else st.1.bfsInt w
           bfsRevInt := st.1.bfsRevInt ++ [v]
           bfsLevel := st.1.bfsLevel }, st.2 ++ [v])
      rcases ih (fun x hx ↦ hns x (by simp [hx])) stNext hstep with ⟨hE', hmono, hcov⟩
      refine ⟨hE', fun w hw ↦ hmono w (by simp [stNext]; split_ifs <;> simp [hw]), fun w hw ↦ ?_⟩
      rcases List.mem_cons.mp hw with rfl | hws
      · exact hmono w (by simp [stNext])
      · exact hcov w hws

/-- Folding `staticBFSExpandOne` across the entire frontier preserves `ExpandInv` and advances
both `covered` and `pDone` through `done ++ rem`. -/
private theorem foldl_frontier_static [DecidableEq V] {G : Digraph V} {A : AdjLists G}
    {r : V} {ℓ : ℕ} {S₀ : BFSState V} (done rem : List V)
    (h0 : StaticInv G r ℓ (done ++ rem) S₀)
    (st : BFSState V × List V)
    (hE : ExpandInv G r ℓ done done rem S₀ st.1 st.2) :
    let res := rem.foldl (fun acc u ↦ staticBFSExpandOne A.adjSucc ℓ u acc) st
    ExpandInv G r ℓ (done ++ rem) (done ++ rem) [] S₀ res.1 res.2 := by
  induction rem generalizing done st with
  | nil => simpa using hE
  | cons u rs ih =>
    simp only [List.foldl_cons]
    have hu_in : S₀.level u = some ℓ := (h0.frontier_mem_iff u).mp (by simp)
    have hu_bi := frontier_done_lt h0
    have hE_pre : ExpandInv G r ℓ done (done ++ [u]) rs S₀ st.1 st.2 :=
      { level_old := hE.level_old
        level_new_iff := hE.level_new_iff
        level_le_succ := hE.level_le_succ
        nextF_nodup := hE.nextF_nodup
        nextF_fresh := hE.nextF_fresh
        nextF_dist := hE.nextF_dist
        done_covered := hE.done_covered
        nextF_parent_in_done := fun w hw ↦ by
          rcases hE.nextF_parent_in_done w hw with ⟨a, ha, hpa⟩
          exact ⟨a, List.mem_append_left [u] ha, hpa⟩
        invI1 := hE.invI1
        bfsRevInt_eq := hE.bfsRevInt_eq
        bfsRevInt_nodup := hE.bfsRevInt_nodup
        bfsRevInt_zero := hE.bfsRevInt_zero
        bfsInt_iff_revInt := hE.bfsInt_iff_revInt
        bfsInt_isSome_iff := hE.bfsInt_isSome_iff
        bfsInt_old := hE.bfsInt_old
        bfsLevel_eq := hE.bfsLevel_eq
        succ_nodup := hE.succ_nodup
        mem_succ_iff := hE.mem_succ_iff
        succ_sorted := hE.succ_sorted
        rem_no_children := fun a ha ↦ hE.rem_no_children a (List.mem_cons_of_mem u ha)
        invI3_old_parent := fun w p hp a ha hadj ha_scope ↦ by
          rcases ha_scope with hlt | ha_du
          · exact hE.invI3_old_parent w p hp a ha hadj (Or.inl hlt)
          · rcases List.mem_append.mp ha_du with ha_d | ha_u
            · exact hE.invI3_old_parent w p hp a ha hadj (Or.inr ha_d)
            · rw [List.mem_singleton.mp ha_u] at hadj ⊢
              rcases Option.isSome_iff_exists.mp
                ((h0.bfsInt_isSome_iff u).mpr (by simp [hu_in])) with ⟨iu, hiu0⟩
              have hiu := hE.bfsInt_old u iu hiu0
              by_cases hw_new : w ∈ st.2
              · rcases hE.nextF_parent_in_done w hw_new with ⟨p', hp'_d, hp'_eq⟩
                rw [hp] at hp'_eq
                have := Option.some.inj hp'_eq
                subst this
                rcases hu_bi p hp'_d with ⟨ip0, iu0', hip0, hiu0', hlt⟩
                have hip := hE.bfsInt_old p ip0 hip0
                rw [hiu0] at hiu0'
                have := Option.some.inj hiu0'
                exact ⟨ip0, iu, hip, hiu, by omega⟩
              · rcases (hE.invI1.pred_spec hp).2 with ⟨dp, hdp, hdw⟩
                have hdw_le : dp + 1 ≤ ℓ := by
                  have := hE.level_le_succ w (dp + 1) hdw
                  by_contra hgt
                  have heq : dp + 1 = ℓ + 1 := by omega
                  exact hw_new ((hE.level_new_iff w).mp (heq ▸ hdw))
                have hdp0 : S₀.level p = some dp := (hE.level_old p dp (by omega)).mp hdp
                rcases Option.isSome_iff_exists.mp
                  ((h0.bfsInt_isSome_iff p).mpr (by simp [hdp0])) with ⟨ip0, hip0⟩
                have hip_lt : ip0 < S₀.bfsRevInt.length := by
                  have hrev := (h0.bfsInt_iff_revInt p ip0).mp hip0
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hrev
                  cases hrev
                have hiu_lt : iu < S₀.bfsRevInt.length := by
                  have hrev := (h0.bfsInt_iff_revInt u iu).mp hiu0
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hrev
                  cases hrev
                have hp_rev : S₀.bfsRevInt[ip0] = p := Option.some.inj
                  ((List.getElem?_eq_getElem hip_lt).symm.trans
                    ((h0.bfsInt_iff_revInt p ip0).mp hip0))
                have hu_rev : S₀.bfsRevInt[iu] = u := Option.some.inj
                  ((List.getElem?_eq_getElem hiu_lt).symm.trans
                    ((h0.bfsInt_iff_revInt u iu).mp hiu0))
                have hdp_bl := h0.invI2.level_lt_length hdp0
                have hℓ_bl := h0.invI2.level_lt_length hu_in
                have hbp := (h0.invI2.level_block_iff dp hdp_bl ip0 hip_lt).mp (hp_rev.symm ▸ hdp0)
                have hbu := (h0.invI2.level_block_iff ℓ hℓ_bl iu hiu_lt).mp (hu_rev.symm ▸ hu_in)
                cases ℓ with
                | zero => omega
                | succ m =>
                  have hstart : S₀.levelStart (m + 1) = S₀.bfsLevel[m]'(by omega) + 1 := by
                    simp [BFSState.levelStart_succ, List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (show m < S₀.bfsLevel.length by omega)]
                  rw [hstart] at hbu
                  have hmono : S₀.bfsLevel[dp] ≤ S₀.bfsLevel[m]'(by omega) := by
                    by_cases heq : dp = m
                    · subst heq; exact le_rfl
                    · exact le_of_lt (h0.invI2.bfsLevel_strictMono hdp_bl (by omega) (by omega))
                  exact ⟨ip0, iu, hE.bfsInt_old p ip0 hip0, hiu, by omega⟩
        invI3_mono := hE.invI3_mono }
    rcases foldl_expand_aux h0 hu_in hu_bi (A.adjSucc u)
      (fun v hv ↦ (A.mem_succ_iff u v).mp hv) st hE_pre with ⟨hE_post, _, hcov_u⟩
    have hE_next : ExpandInv G r ℓ (done ++ [u]) (done ++ [u]) rs S₀
        (staticBFSExpandOne A.adjSucc ℓ u st).1 (staticBFSExpandOne A.adjSucc ℓ u st).2 :=
      { level_old := hE_post.level_old
        level_new_iff := hE_post.level_new_iff
        level_le_succ := hE_post.level_le_succ
        nextF_nodup := hE_post.nextF_nodup
        nextF_fresh := hE_post.nextF_fresh
        nextF_dist := hE_post.nextF_dist
        done_covered := fun a ha b hab ↦ by
          rcases List.mem_append.mp ha with ha_d | ha_u
          · exact hE_post.done_covered a ha_d b hab
          · rw [List.mem_singleton.mp ha_u] at hab
            exact hcov_u b ((A.mem_succ_iff u b).mpr hab)
        nextF_parent_in_done := hE_post.nextF_parent_in_done
        invI1 := hE_post.invI1
        bfsRevInt_eq := hE_post.bfsRevInt_eq
        bfsRevInt_nodup := hE_post.bfsRevInt_nodup
        bfsRevInt_zero := hE_post.bfsRevInt_zero
        bfsInt_iff_revInt := hE_post.bfsInt_iff_revInt
        bfsInt_isSome_iff := hE_post.bfsInt_isSome_iff
        bfsInt_old := hE_post.bfsInt_old
        bfsLevel_eq := hE_post.bfsLevel_eq
        succ_nodup := hE_post.succ_nodup
        mem_succ_iff := hE_post.mem_succ_iff
        succ_sorted := hE_post.succ_sorted
        rem_no_children := hE_post.rem_no_children
        invI3_old_parent := hE_post.invI3_old_parent
        invI3_mono := hE_post.invI3_mono }
    have h0' : StaticInv G r ℓ ((done ++ [u]) ++ rs) S₀ := by simpa [List.append_assoc] using h0
    simpa [List.append_assoc] using ih (done ++ [u]) h0' _ hE_next

/-- Initial `ExpandInv` before scanning level `ℓ`. -/
private theorem expandInv_start {G : Digraph V} {r : V} {ℓ : ℕ} {frontier : List V}
    {S₀ : BFSState V} (h0 : StaticInv G r ℓ frontier S₀) :
    ExpandInv G r ℓ [] [] frontier S₀ S₀ [] :=
  { level_old := fun _ _ _ ↦ Iff.rfl
    level_new_iff := fun v ↦ by
      simp only [List.not_mem_nil, iff_false]
      intro h
      have hle := ((h0.level_eq_dist_le v (ℓ + 1)).mp h).1
      omega
    level_le_succ := fun v d h ↦ by
      have := ((h0.level_eq_dist_le v d).mp h).1
      omega
    nextF_nodup := List.nodup_nil
    nextF_fresh := fun _ h ↦ by simp at h
    nextF_dist := fun _ h ↦ by simp at h
    done_covered := fun _ h ↦ by simp at h
    nextF_parent_in_done := fun _ h ↦ by simp at h
    invI1 := h0.invI1
    bfsRevInt_eq := by simp
    bfsRevInt_nodup := h0.bfsRevInt_nodup
    bfsRevInt_zero := h0.bfsRevInt_zero
    bfsInt_iff_revInt := h0.bfsInt_iff_revInt
    bfsInt_isSome_iff := h0.bfsInt_isSome_iff
    bfsInt_old := fun _ _ h ↦ h
    bfsLevel_eq := rfl
    succ_nodup := h0.succ_nodup
    mem_succ_iff := h0.mem_succ_iff
    succ_sorted := h0.succ_sorted
    rem_no_children := h0.frontier_no_children
    invI3_old_parent := fun v p hp u hu hadj _ ↦ h0.invI3.parent_min_bfsInt hp hu hadj
    invI3_mono := h0.invI3.parent_bfsInt_mono }

/-- When a level produces no new vertices, `StaticInv` upgrades directly to `ValidBFSState`. -/
private theorem validBFSState_of_empty_nextF {G : Digraph V} {r : V} {ℓ : ℕ}
    {frontier : List V} {S₀ S' : BFSState V}
    (h0 : StaticInv G r ℓ frontier S₀)
    (hE : ExpandInv G r ℓ frontier frontier [] S₀ S' []) :
    ValidBFSState G r S' := by
  have hS'_eq_level : S'.level = S₀.level := by
    funext v
    cases h : S'.level v with
    | none =>
      cases h' : S₀.level v with
      | none => rfl
      | some d =>
        have hd_le := ((h0.level_eq_dist_le v d).mp h').1
        have hSv := (hE.level_old v d hd_le).mpr h'
        rw [h] at hSv
        cases hSv
    | some d =>
      have hd_le := hE.level_le_succ v d h
      by_cases hdeq : d = ℓ + 1
      · subst hdeq
        have := (hE.level_new_iff v).mp h
        simp at this
      · exact ((hE.level_old v d (by omega)).mp h).symm
  have hS'_rev : S'.bfsRevInt = S₀.bfsRevInt := by simpa using hE.bfsRevInt_eq
  have hreach_le : ∀ v, Relation.ReflTransGen G.Adj r v → (S'.level v).isSome := by
    intro v hv
    induction hv with
    | refl => simp [hE.invI1.level_root]
    | @tail b c _ hadj ih =>
      rcases Option.isSome_iff_exists.mp ih with ⟨du, hdu⟩
      rw [hS'_eq_level] at hdu
      have hdu_spec := (h0.level_eq_dist_le b du).mp hdu
      by_cases hdu_eq : du = ℓ
      · subst hdu_eq
        exact hE.done_covered b ((h0.frontier_mem_iff b).mpr hdu) c hadj
      · have hdist_v : dist G r c ≤ ((du + 1 : ℕ) : ℕ∞) := by
          calc dist G r c ≤ dist G r b + 1 := dist_le_dist_add_one hadj
            _ = ((du + 1 : ℕ) : ℕ∞) := by simp [hdu_spec.2]
        cases hdv : dist G r c with
        | top =>
          rw [hdv] at hdist_v
          exact (ENat.natCast_ne_top (du + 1) (top_le_iff.mp hdist_v)).elim
        | coe dv =>
          rw [hdv] at hdist_v
          have hdv_le : dv ≤ du + 1 := Nat.cast_le.mp hdist_v
          have hv0 := (h0.level_eq_dist_le c dv).mpr ⟨by omega, hdv⟩
          rw [hS'_eq_level]
          simp [hv0]
  refine
    { reach_iff := fun v ↦ by
        constructor
        · intro hv
          rcases Option.isSome_iff_exists.mp hv with ⟨d, hd⟩
          rw [hS'_eq_level] at hd
          have hdist := ((h0.level_eq_dist_le v d).mp hd).2
          exact dist_ne_top_iff.mp (by simp [hdist])
        · exact hreach_le v
      invI1 := hE.invI1
      invI2 := by
        have hI2 := h0.invI2
        refine
          { bfsLevel_nonempty := hE.bfsLevel_eq ▸ hI2.bfsLevel_nonempty
            bfsLevel_zero := hE.bfsLevel_eq ▸ hI2.bfsLevel_zero
            bfsLevel_strictMono := by simpa [hE.bfsLevel_eq] using hI2.bfsLevel_strictMono
            bfsLevel_last := by simpa [hE.bfsLevel_eq, hS'_rev] using hI2.bfsLevel_last
            level_block_iff := fun l hl i hi ↦ by
              have hl' : l < S₀.bfsLevel.length := hE.bfsLevel_eq ▸ hl
              have hi' : i < S₀.bfsRevInt.length := hS'_rev ▸ hi
              have hblock := hI2.level_block_iff l hl' i hi'
              have hls : S'.levelStart l = S₀.levelStart l := by
                cases l <;> simp [hE.bfsLevel_eq]
              simpa [hS'_eq_level, hS'_rev, hE.bfsLevel_eq, hls] using hblock
            level_lt_length := fun v l hl ↦ by
              rw [hS'_eq_level] at hl
              rw [hE.bfsLevel_eq]
              exact hI2.level_lt_length hl }
      invI3 :=
        { parent_min_bfsInt := fun v p hp u hu hadj ↦ by
            rw [hS'_eq_level] at hu
            rcases Option.isSome_iff_exists.mp hu with ⟨du, hdu⟩
            have hdu_le := ((h0.level_eq_dist_le u du).mp hdu).1
            have hscope : (∃ d < ℓ, S₀.level u = some d) ∨ u ∈ frontier := by
              by_cases hdeq : du = ℓ
              · exact Or.inr ((h0.frontier_mem_iff u).mpr (hdeq ▸ hdu))
              · exact Or.inl ⟨du, by omega, hdu⟩
            exact hE.invI3_old_parent v p hp u (by simp [hdu]) hadj hscope
          parent_bfsInt_mono := hE.invI3_mono }
      bfsRevInt_nodup := hE.bfsRevInt_nodup
      bfsRevInt_zero := hE.bfsRevInt_zero
      bfsInt_iff_revInt := hE.bfsInt_iff_revInt
      bfsInt_isSome_iff := hE.bfsInt_isSome_iff
      succ_nodup := hE.succ_nodup
      mem_succ_iff := hE.mem_succ_iff
      succ_sorted := hE.succ_sorted }

/-- When a level produces a nonempty `nextF`, appending `S'.bfsRevInt.length - 1` to `bfsLevel`
advances `StaticInv` from level `ℓ` to level `ℓ + 1`. -/
private theorem staticInv_step {G : Digraph V} {r : V} {ℓ : ℕ}
    {frontier nextF : List V} {S₀ S' : BFSState V}
    (h0 : StaticInv G r ℓ frontier S₀)
    (hE : ExpandInv G r ℓ frontier frontier [] S₀ S' nextF)
    (hne : nextF ≠ []) :
    StaticInv G r (ℓ + 1) nextF
      { S' with bfsLevel := S'.bfsLevel ++ [S'.bfsRevInt.length - 1] } := by
  have hS0_pos : 0 < S₀.bfsRevInt.length := by
    cases h : S₀.bfsRevInt with
    | nil =>
      have := h0.bfsRevInt_zero
      simp [h] at this
    | cons _ _ => simp
  have hnextF_pos : 0 < nextF.length := List.length_pos_of_ne_nil hne
  have hS'_len : S'.bfsRevInt.length = S₀.bfsRevInt.length + nextF.length := by
    rw [hE.bfsRevInt_eq, List.length_append]
  have hbl0_len : S₀.bfsLevel.length = ℓ + 1 := h0.bfsLevel_len
  have hbl0_last : S₀.bfsLevel[ℓ]'(by omega) = S₀.bfsRevInt.length - 1 := by
    have hlast := h0.invI2.bfsLevel_last
    rw [List.getLast?_eq_getElem?] at hlast
    have hidx : S₀.bfsLevel.length - 1 = ℓ := by omega
    rw [hidx, List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  have hlevel_dist : ∀ v d, S'.level v = some d ↔ d ≤ ℓ + 1 ∧ dist G r v = d := by
    intro v d
    constructor
    · intro hv
      have hd_le := hE.level_le_succ v d hv
      by_cases hdeq : d = ℓ + 1
      · subst hdeq
        have hmem := (hE.level_new_iff v).mp hv
        exact ⟨le_rfl, hE.nextF_dist v hmem⟩
      · have hv0 := (hE.level_old v d (by omega)).mp hv
        exact ⟨hd_le, ((h0.level_eq_dist_le v d).mp hv0).2⟩
    · rintro ⟨hd_le, hdist⟩
      by_cases hdeq : d = ℓ + 1
      · subst hdeq
        rcases exists_pred_of_dist_eq_succ hdist with ⟨u, hadj, hdu⟩
        have hu0 : S₀.level u = some ℓ := (h0.level_eq_dist_le u ℓ).mpr ⟨le_rfl, hdu⟩
        have hu_mem : u ∈ frontier := (h0.frontier_mem_iff u).mpr hu0
        have hv_some : (S'.level v).isSome := hE.done_covered u hu_mem v hadj
        rcases Option.isSome_iff_exists.mp hv_some with ⟨dv, hdv⟩
        have hdv_le := hE.level_le_succ v dv hdv
        by_cases hdv_eq : dv = ℓ + 1
        · exact hdv_eq ▸ hdv
        · exfalso
          have hv0 := (hE.level_old v dv (by omega)).mp hdv
          have hdv_dist := ((h0.level_eq_dist_le v dv).mp hv0).2
          rw [hdist] at hdv_dist
          have : ℓ + 1 = dv := Nat.cast_injective hdv_dist
          omega
      · exact (hE.level_old v d (by omega)).mpr ((h0.level_eq_dist_le v d).mpr ⟨by omega, hdist⟩)
  refine
    { level_eq_dist_le := hlevel_dist
      invI1 :=
        { level_root := hE.invI1.level_root
          pred_root := hE.invI1.pred_root
          pred_spec := hE.invI1.pred_spec
          pred_isSome_of_ne_root := hE.invI1.pred_isSome_of_ne_root }
      bfsRevInt_nodup := hE.bfsRevInt_nodup
      bfsRevInt_zero := hE.bfsRevInt_zero
      bfsInt_iff_revInt := hE.bfsInt_iff_revInt
      bfsInt_isSome_iff := hE.bfsInt_isSome_iff
      succ_nodup := hE.succ_nodup
      mem_succ_iff := hE.mem_succ_iff
      succ_sorted := hE.succ_sorted
      invI2 :=
        { bfsLevel_nonempty := by simp
          bfsLevel_zero := by
            simp only [hE.bfsLevel_eq]
            rw [List.getElem?_append_left h0.invI2.bfsLevel_nonempty]
            exact h0.invI2.bfsLevel_zero
          bfsLevel_strictMono := fun l₁ l₂ h₁ h₂ hlt ↦ by
            simp only [hE.bfsLevel_eq, List.length_append, List.length_singleton] at h₁ h₂ ⊢
            by_cases hl₂ : l₂ < S₀.bfsLevel.length
            · have hl₁ : l₁ < S₀.bfsLevel.length := by omega
              rw [List.getElem_append_left hl₁, List.getElem_append_left hl₂]
              exact h0.invI2.bfsLevel_strictMono hl₁ hl₂ hlt
            · have hl₂_eq : l₂ = S₀.bfsLevel.length := by omega
              have hl₁ : l₁ < S₀.bfsLevel.length := by omega
              rw [List.getElem_append_left hl₁, List.getElem_append_right (by omega)]
              simp only [hl₂_eq, Nat.sub_self, List.getElem_singleton]
              have hle_last : S₀.bfsLevel[l₁] ≤ S₀.bfsLevel[ℓ]'(by omega) := by
                by_cases heq : l₁ = ℓ
                · subst heq; exact le_rfl
                · exact le_of_lt (h0.invI2.bfsLevel_strictMono hl₁ (by omega) (by omega))
              omega
          bfsLevel_last := by simp
          level_block_iff := fun l hl i hi ↦ by
            dsimp only at hl hi ⊢
            simp only [hE.bfsLevel_eq, List.length_append, List.length_singleton] at hl ⊢
            by_cases hl_old : l < S₀.bfsLevel.length
            · rw [List.getElem_append_left hl_old]
              have hl_le : l ≤ ℓ := by omega
              have hstart_eq :
                  ({ S' with bfsLevel := S₀.bfsLevel ++ [S'.bfsRevInt.length - 1] } :
                      BFSState V).levelStart l = S₀.levelStart l := by
                cases l with
                | zero => simp
                | succ m =>
                  simp only [BFSState.levelStart_succ, List.getD_eq_getElem?_getD]
                  rw [List.getElem?_append_left (by omega)]
              rw [hstart_eq]
              by_cases hi_old : i < S₀.bfsRevInt.length
              · have hget : S'.bfsRevInt[i] = S₀.bfsRevInt[i] := by
                  simp only [hE.bfsRevInt_eq]
                  exact List.getElem_append_left hi_old
                rw [hget, hE.level_old _ l hl_le]
                exact h0.invI2.level_block_iff l hl_old i hi_old
              · have hget_mem : S'.bfsRevInt[i] ∈ nextF := by
                  have hge : S₀.bfsRevInt.length ≤ i := Nat.le_of_not_lt hi_old
                  have hlt_n : i - S₀.bfsRevInt.length < nextF.length := by omega
                  have hget : S'.bfsRevInt[i] = nextF[i - S₀.bfsRevInt.length] := by
                    simp only [hE.bfsRevInt_eq]
                    exact List.getElem_append_right hge
                  rw [hget]
                  exact List.getElem_mem hlt_n
                have hl_v : S'.level S'.bfsRevInt[i] = some (ℓ + 1) :=
                  (hE.level_new_iff _).mpr hget_mem
                have hbl_le : S₀.bfsLevel[l] ≤ S₀.bfsRevInt.length - 1 := by
                  have hle : S₀.bfsLevel[l] ≤ S₀.bfsLevel[ℓ]'(by omega) := by
                    by_cases heq : l = ℓ
                    · subst heq; exact le_rfl
                    · exact le_of_lt (h0.invI2.bfsLevel_strictMono hl_old (by omega) (by omega))
                  omega
                rw [hl_v]
                simp only [Option.some.injEq]
                constructor <;> intro h <;> omega
            · have hl_eq : l = ℓ + 1 := by omega
              subst hl_eq
              have hstart_new :
                  ({ S' with bfsLevel := S₀.bfsLevel ++ [S'.bfsRevInt.length - 1] } :
                      BFSState V).levelStart (ℓ + 1) = S₀.bfsRevInt.length := by
                simp only [BFSState.levelStart_succ, List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
                simp only [Option.getD_some, hbl0_last]
                omega
              rw [hstart_new, List.getElem_append_right (by omega)]
              simp only [show ℓ + 1 - S₀.bfsLevel.length = 0 by omega, List.getElem_singleton]
              rw [hE.level_new_iff]
              constructor
              · intro hmem
                have hnot_old : S'.bfsRevInt[i] ∉ S₀.bfsRevInt := by
                  intro hold
                  rcases List.mem_iff_getElem.mp hold with ⟨j, hj, hjeq⟩
                  have hbi : S₀.bfsInt S'.bfsRevInt[i] = some j := (h0.bfsInt_iff_revInt _ j).mpr
                    (by rw [List.getElem?_eq_getElem hj, hjeq])
                  have hsome : (S₀.level S'.bfsRevInt[i]).isSome :=
                    (h0.bfsInt_isSome_iff _).mp (by rw [hbi]; rfl)
                  rw [hE.nextF_fresh _ hmem] at hsome
                  simp at hsome
                have hge : S₀.bfsRevInt.length ≤ i := by
                  by_contra hlt
                  have hget : S'.bfsRevInt[i] = S₀.bfsRevInt[i] := by
                    simp only [hE.bfsRevInt_eq]
                    exact List.getElem_append_left (Nat.lt_of_not_le hlt)
                  exact hnot_old (hget ▸ List.getElem_mem (Nat.lt_of_not_le hlt))
                omega
              · rintro ⟨hge, hle⟩
                have hget : S'.bfsRevInt[i] = nextF[i - S₀.bfsRevInt.length]'(by omega) := by
                  simp only [hE.bfsRevInt_eq]
                  exact List.getElem_append_right hge
                rw [hget]
                exact List.getElem_mem (by omega)
          level_lt_length := fun v l hl ↦ by
            have := hE.level_le_succ v l hl
            simp only [hE.bfsLevel_eq, List.length_append, List.length_singleton]
            omega }
      bfsLevel_len := by simp [hE.bfsLevel_eq, hbl0_len]
      invI3 :=
        { parent_min_bfsInt := fun v p hp u hu hadj ↦ by
            rcases Option.isSome_iff_exists.mp hu with ⟨du, hdu⟩
            have hdu_le := hE.level_le_succ u du hdu
            by_cases hdu_new : du = ℓ + 1
            · rcases (hE.invI1.pred_spec hp).2 with ⟨dp, hdp, hdv⟩
              have hdp_le : dp ≤ ℓ := by
                have := hE.level_le_succ v (dp + 1) hdv
                omega
              have hdp0 := (hE.level_old p dp hdp_le).mp hdp
              rcases Option.isSome_iff_exists.mp
                ((h0.bfsInt_isSome_iff p).mpr (by simp [hdp0])) with ⟨ip, hip0⟩
              have hip := hE.bfsInt_old p ip hip0
              have hip_lt : ip < S₀.bfsRevInt.length := by
                have hrev := (h0.bfsInt_iff_revInt p ip).mp hip0
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hrev
                cases hrev
              rcases Option.isSome_iff_exists.mp
                ((hE.bfsInt_isSome_iff u).mpr (by rw [hdu]; rfl)) with ⟨iu, hiu⟩
              have hu_nextF : u ∈ nextF := (hE.level_new_iff u).mp (hdu_new ▸ hdu)
              have hiu_ge : S₀.bfsRevInt.length ≤ iu := by
                by_contra hlt
                have hrev := (hE.bfsInt_iff_revInt u iu).mp hiu
                rw [hE.bfsRevInt_eq, List.getElem?_append_left (Nat.lt_of_not_le hlt)] at hrev
                have hbi0 := (h0.bfsInt_iff_revInt u iu).mpr hrev
                have hsome0 := (h0.bfsInt_isSome_iff u).mp (by simp [hbi0])
                rw [hE.nextF_fresh u hu_nextF] at hsome0
                simp at hsome0
              exact ⟨ip, iu, hip, hiu, by omega⟩
            · have hdu0 := (hE.level_old u du (by omega)).mp hdu
              have hscope : (∃ d < ℓ, S₀.level u = some d) ∨ u ∈ frontier := by
                by_cases hdeq : du = ℓ
                · exact Or.inr ((h0.frontier_mem_iff u).mpr (hdeq ▸ hdu0))
                · exact Or.inl ⟨du, by omega, hdu0⟩
              exact hE.invI3_old_parent v p hp u (by simp [hdu0]) hadj hscope
          parent_bfsInt_mono := hE.invI3_mono }
      frontier_nodup := hE.nextF_nodup
      frontier_mem_iff := fun u ↦ (hE.level_new_iff u).symm
      frontier_sorted := by
        rw [List.isChain_iff_getElem]
        intro i hi
        have h1 : S'.bfsInt nextF[i] = some (S₀.bfsRevInt.length + i) := by
          rw [hE.bfsInt_iff_revInt, hE.bfsRevInt_eq, List.getElem?_append_right (by omega)]
          rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by omega)]
        have h2 : S'.bfsInt nextF[i + 1] = some (S₀.bfsRevInt.length + i + 1) := by
          rw [hE.bfsInt_iff_revInt, hE.bfsRevInt_eq, List.getElem?_append_right (by omega)]
          rw [show S₀.bfsRevInt.length + i + 1 - S₀.bfsRevInt.length = i + 1 by omega,
            List.getElem?_eq_getElem hi]
        exact ⟨S₀.bfsRevInt.length + i, S₀.bfsRevInt.length + i + 1, h1, h2, by omega⟩
      frontier_no_children := fun u hu ↦ by
        by_contra hne_ch
        rcases List.exists_mem_of_ne_nil (S'.succ u) hne_ch with ⟨c, hc⟩
        have hpc := (hE.mem_succ_iff u c).mp hc
        rcases (hE.invI1.pred_spec hpc).2 with ⟨du, hdu, hdc⟩
        have hu_lvl := (hE.level_new_iff u).mpr hu
        rw [hu_lvl] at hdu
        have hdu_eq : ℓ + 1 = du := Option.some.inj hdu
        have hdc_le := hE.level_le_succ c (du + 1) hdc
        omega }

/-- Main induction for `staticBFSLoop`: sufficient fuel always terminates with a `ValidBFSState`. -/
private theorem staticBFSLoop_valid [Fintype V] [DecidableEq V] {G : Digraph V} (A : AdjLists G)
    (r : V) :
    ∀ (fuel ℓ : ℕ) (frontier : List V) (S : BFSState V),
      StaticInv G r ℓ frontier S →
      Fintype.card V ≤ fuel + S.bfsRevInt.length →
      ValidBFSState G r (staticBFSLoop A.adjSucc fuel ℓ frontier S) := by
  intro fuel
  induction fuel with
  | zero =>
    intro ℓ frontier S hS hcard
    have hmem_all : ∀ v : V, v ∈ S.bfsRevInt := by
      have hlen_le : S.bfsRevInt.length ≤ Fintype.card V := hS.bfsRevInt_nodup.length_le_card
      have hlen_eq : S.bfsRevInt.length = Fintype.card V := by omega
      have hfin : S.bfsRevInt.toFinset = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [List.toFinset_card_of_nodup hS.bfsRevInt_nodup, hlen_eq]
      intro v
      exact List.mem_toFinset.mp (hfin.symm ▸ Finset.mem_univ v)
    have hlevel_some : ∀ v : V, (S.level v).isSome := fun v ↦ by
      rcases List.mem_iff_getElem.mp (hmem_all v) with ⟨i, hi, hi_eq⟩
      have hbi := (hS.bfsInt_iff_revInt v i).mpr (by rw [List.getElem?_eq_getElem hi, hi_eq])
      exact (hS.bfsInt_isSome_iff v).mp (by simp [hbi])
    simp only [staticBFSLoop]
    exact
      { reach_iff := fun v ↦ by
          constructor
          · intro hv
            rcases Option.isSome_iff_exists.mp hv with ⟨d, hd⟩
            exact dist_ne_top_iff.mp (by simp [((hS.level_eq_dist_le v d).mp hd).2])
          · intro _; exact hlevel_some v
        invI1 := hS.invI1
        invI2 := hS.invI2
        invI3 := hS.invI3
        bfsRevInt_nodup := hS.bfsRevInt_nodup
        bfsRevInt_zero := hS.bfsRevInt_zero
        bfsInt_iff_revInt := hS.bfsInt_iff_revInt
        bfsInt_isSome_iff := hS.bfsInt_isSome_iff
        succ_nodup := hS.succ_nodup
        mem_succ_iff := hS.mem_succ_iff
        succ_sorted := hS.succ_sorted }
  | succ f ih =>
    intro ℓ frontier S hS hcard
    simp only [staticBFSLoop]
    have hE := foldl_frontier_static (A := A) [] frontier (by simpa using hS) (S, [])
      (expandInv_start hS)
    simp only [List.nil_append] at hE
    set res := frontier.foldl (fun acc u ↦ staticBFSExpandOne A.adjSucc ℓ u acc) (S, [])
    by_cases hemp : res.2.isEmpty
    · simp only [hemp, ↓reduceIte]
      have hnil : res.2 = [] := List.isEmpty_iff.mp hemp
      rw [hnil] at hE
      exact validBFSState_of_empty_nextF hS hE
    · simp only [hemp]
      have hne : res.2 ≠ [] := fun h ↦ hemp (by simp [h])
      have hS' := staticInv_step hS hE hne
      have hpos : 0 < res.2.length := List.length_pos_of_ne_nil hne
      have hlen : res.1.bfsRevInt.length = S.bfsRevInt.length + res.2.length := by
        rw [hE.bfsRevInt_eq, List.length_append]
      exact ih (ℓ + 1) res.2 _ hS' (by simp only [hlen]; omega)

/-- Static BFS initialization produces a valid dynamic BFS state on every finite directed graph
`G` and root `r`. -/
theorem staticBFS_valid [Fintype V] [DecidableEq V] {G : Digraph V} (A : AdjLists G) (r : V) :
    ValidBFSState G r (staticBFS A r) :=
  staticBFSLoop_valid A r (Fintype.card V) 0 [r] (initBFSState r)
    (staticInv_init G r) (by simp [initBFSState])

end Papers.arxiv_2604_12370
