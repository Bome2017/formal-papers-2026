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

public import Papers.arxiv_2604_12370.Incremental

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Loop Invariants and Vertex-Emission Lemmas for Algorithm 1

Defines the loop invariant `IncBaseInv` for Algorithm 1 (`incBFS`) and proves preservation across
outgoing-edge scanning (`incScanSucc`) and single-vertex emission (`incEmitVertex`).

## Main definitions

* `Papers.arxiv_2604_12370.InPrefix`: membership in the finalized prefix `[0 .. p - 1]` of
  `bfsRevInt`.
* `Papers.arxiv_2604_12370.InMapBucket` / `InMapValues`: bucket membership in `IncMap`.
* `Papers.arxiv_2604_12370.IsOptParent`: minimum-`bfsInt` in-neighbor optimality in a prefix.
* `Papers.arxiv_2604_12370.IncBaseInv`: core prefix/suffix invariant shared across parent
  sweeps, vertex emissions, and outgoing-edge scans.

## Main results

* `Papers.arxiv_2604_12370.incShouldReparent_spec`: exact semantic characterization of
  Algorithm 1 line 504 (`incShouldReparent`).
* `Papers.arxiv_2604_12370.incScanSucc_preserves`: scanning `adjSucc q` preserves `IncBaseInv`
  and accounts for exact edge-scan work.
* `Papers.arxiv_2604_12370.incEmitVertex_preserves`: emitting one child `q` under parent `node`
  preserves `IncBaseInv` and advances the emitted prefix by `1`.
-/

public section

namespace Papers.arxiv_2604_12370

universe u

section SharedPredicates

variable {V : Type u}

/-- Membership of `v` in the finalized prefix `[0 .. p - 1]` of `bfs.bfsRevInt`. -/
@[expose] def InPrefix (bfs : BFSState V) (p : ℕ) (v : V) : Prop :=
  ∃ i < p, bfs.bfsRevInt[i]? = some v

/-- Membership of `q` in the bucket of `u` inside an `IncMap`. -/
@[expose] def InMapBucket (m : IncMap V) (u q : V) : Prop :=
  ∃ qs, m.lookup u = some qs ∧ q ∈ qs

/-- The empty `IncMap` has no bucket entries. -/
@[simp]
theorem not_inMapBucket_empty (u q : V) : ¬ InMapBucket (IncMap.empty : IncMap V) u q := by
  rintro ⟨qs, hqs, _⟩; simp at hqs

/-- Pushing `(p, r)` onto `m` adds `(p, r)` to `InMapBucket` and preserves existing entries. -/
theorem inMapBucket_push [DecidableEq V] (m : IncMap V) (p r u q : V) :
    InMapBucket (m.push p r) u q ↔ InMapBucket m u q ∨ (u = p ∧ q = r) := by
  unfold InMapBucket
  rw [IncMap.lookup_push]
  by_cases hup : u = p
  · subst hup
    simp only [↓reduceIte, Option.some.injEq, exists_eq_left', List.mem_append, List.mem_singleton,
      true_and]
    cases hl : m.lookup u with
    | none => simp
    | some qs => simp
  · simp [hup]

/-- Existence of a parent bucket in `m` containing `q`. -/
@[expose] def InMapValues (m : IncMap V) (q : V) : Prop :=
  ∃ u, InMapBucket m u q

/-- `u` is a minimum-`bfsInt` in-neighbor of `v` in `G'` among vertices in `[0 .. bound - 1]`. -/
@[expose] def IsOptParent (G' : Digraph V) (bfs : BFSState V) (bound : ℕ) (u v : V) : Prop :=
  G'.Adj u v ∧ InPrefix bfs bound u ∧
    ∀ u', InPrefix bfs bound u' → G'.Adj u' v →
      ∃ iu iu', bfs.bfsInt u = some iu ∧ bfs.bfsInt u' = some iu' ∧ iu ≤ iu'

/-- An `InPrefix` index is strictly less than `bfs.bfsRevInt.length`. -/
theorem inPrefix_lt_length {bfs : BFSState V} {p : ℕ} {v : V}
    (h : InPrefix bfs p v) : ∃ i < p, i < bfs.bfsRevInt.length ∧ bfs.bfsRevInt[i]? = some v := by
  rcases h with ⟨i, hip, hget⟩
  have hlt : i < bfs.bfsRevInt.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
    cases hget
  exact ⟨i, hip, hlt, hget⟩

/-- Monotonicity of `InPrefix` in the prefix length `p`. -/
theorem InPrefix.mono {bfs : BFSState V} {p₁ p₂ : ℕ} {v : V} (hle : p₁ ≤ p₂)
    (h : InPrefix bfs p₁ v) : InPrefix bfs p₂ v := by
  rcases h with ⟨i, hi, hget⟩
  exact ⟨i, by omega, hget⟩

/-- Distances `≤ lx` are identical in `addEdge G x y` and `G` whenever `dist G r x = lx`. -/
theorem dist_addEdge_le_lx_iff {G : Digraph V} {r x y : V} {lx : ℕ}
    (hdx : dist G r x = lx) :
    ∀ (v : V) (d : ℕ), d ≤ lx → (dist (addEdge G x y) r v = d ↔ dist G r v = d) := by
  have hwG : ∀ {m : ℕ} {w : V}, m ≤ lx → HasWalkLen (addEdge G x y) r m w →
      HasWalkLen G r m w := by
    intro m w hm hwalk
    induction hwalk with
    | zero => exact .zero
    | @succ k a b _ hadj ih =>
      rcases addEdge_adj.mp hadj with hG | ⟨rfl, rfl⟩
      · exact .succ (ih (by omega)) hG
      · exfalso
        have hle_a : dist G r a ≤ k := dist_le_of_hasWalkLen (ih (by omega))
        rw [hdx] at hle_a
        have : lx ≤ k := Nat.cast_le.mp hle_a
        omega
  intro v d hd
  constructor
  · intro hnew
    have hle : dist G r v ≤ d := dist_le_of_hasWalkLen (hwG hd (hasWalkLen_of_dist_eq hnew))
    exact le_antisymm hle (hnew ▸ dist_addEdge_le G r x y v)
  · intro hold
    apply le_antisymm (hold ▸ dist_addEdge_le G r x y v)
    apply le_dist_of_forall_hasWalkLen
    intro m hm
    by_contra hlt
    have hm_lt : m < d := Nat.cast_lt.mp (lt_of_not_ge hlt)
    have hle : dist G r v ≤ m := dist_le_of_hasWalkLen (hwG (by omega) hm)
    rw [hold] at hle
    have : d ≤ m := Nat.cast_le.mp hle
    omega

/-- In `ValidBFSState G r S₀`, `S₀.levelStart ℓ ≤ S₀.bfsLevel[ℓ] < S₀.bfsRevInt.length`. -/
theorem valid_level_bounds {G : Digraph V} {r : V} {S₀ : BFSState V}
    (hS₀ : ValidBFSState G r S₀) {ℓ : ℕ} (hℓ : ℓ < S₀.bfsLevel.length) :
    S₀.levelStart ℓ ≤ S₀.bfsLevel[ℓ] ∧ S₀.bfsLevel[ℓ] < S₀.bfsRevInt.length := by
  have hlast := hS₀.invI2.bfsLevel_last
  rw [List.getLast?_eq_getElem?] at hlast
  have hpos := hS₀.invI2.bfsLevel_nonempty
  have hlast_val : S₀.bfsLevel[S₀.bfsLevel.length - 1]'(by omega) = S₀.bfsRevInt.length - 1 := by
    rw [List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  have hle_last : S₀.bfsLevel[ℓ] ≤ S₀.bfsLevel[S₀.bfsLevel.length - 1]'(by omega) := by
    by_cases heq : ℓ = S₀.bfsLevel.length - 1
    · subst heq; exact le_rfl
    · exact le_of_lt (hS₀.invI2.bfsLevel_strictMono hℓ (by omega) (by omega))
  have hlt_len : S₀.bfsLevel[ℓ] < S₀.bfsRevInt.length := by
    have := hS₀.bfsRevInt_pos
    omega
  refine ⟨?_, hlt_len⟩
  cases ℓ with
  | zero => simp
  | succ m =>
    have hsm : S₀.levelStart (m + 1) = S₀.bfsLevel[m]'(by omega) + 1 := by
      simp [BFSState.levelStart_succ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show m < S₀.bfsLevel.length by omega)]
    rw [hsm]
    have := hS₀.invI2.bfsLevel_strictMono (show m < S₀.bfsLevel.length by omega) hℓ (by omega)
    omega

/-- In `ValidBFSState`, `|{v | (S₀.bfsInt v).isSome}| = S₀.bfsRevInt.length`. -/
theorem card_bfsInt_eq_length [Fintype V] {G : Digraph V} {r : V}
    {S₀ : BFSState V} (hS₀ : ValidBFSState G r S₀) :
    (Finset.univ.filter fun v : V ↦ (S₀.bfsInt v).isSome).card = S₀.bfsRevInt.length := by
  classical
  have heq : (Finset.univ.filter fun v : V ↦ (S₀.bfsInt v).isSome) = S₀.bfsRevInt.toFinset := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    rw [hS₀.mem_bfsRevInt_iff, ← hS₀.reach_iff, ← hS₀.bfsInt_isSome_iff]
  rw [heq, List.toFinset_card_of_nodup hS₀.bfsRevInt_nodup]

end SharedPredicates

section IncBaseInvariant

variable {V : Type u} [Fintype V]

/-- Unified loop invariant for Algorithm 1 (`incBFS`) at level `lvl` (`lvl ≥ lx + 1`).
When `curIdx = start₀` and `st.p = end₀ + 1`, this is the outer-loop entry invariant;
during `incProcessParent` at `curIdx`, `succ_cur` is tracked separately while `succ_done` and
`succ_after` remain invariant. -/
structure IncBaseInv (G : Digraph V) (r x y : V) (adjSucc : V → List V) (S₀ : BFSState V)
    (lx lvl start₀ end₀ curIdx : ℕ) (st : IncLoopState V) : Prop where
  /-- Current target level is at least `lx + 1`. -/
  lvl_ge : lx + 1 ≤ lvl
  /-- Current parent cursor lies within `[start₀ .. end₀ + 1]`. -/
  range_valid : start₀ ≤ curIdx ∧ curIdx ≤ end₀ + 1
  /-- Write cursor `st.p` lies in `[end₀ + 1 .. st.bfs.bfsRevInt.length]`. -/
  p_ge : end₀ + 1 ≤ st.p
  /-- `st.p` never exceeds `st.bfs.bfsRevInt.length`. -/
  p_le_revLen : st.p ≤ st.bfs.bfsRevInt.length
  /-- `st.bfs.bfsRevInt.length = max S₀.bfsRevInt.length st.p`. -/
  revLen_eq : st.bfs.bfsRevInt.length = max S₀.bfsRevInt.length st.p
  /-- Exact count of vertices with `bfsInt` defined. -/
  numDisc_eq : st.numDiscovered =
    (Finset.univ.filter fun v : V ↦ (st.bfs.bfsInt v).isSome).card
  /-- Finalized prefix `[0 .. st.p - 1]` has no duplicate vertices. -/
  prefix_nodup : ∀ i j, i < st.p → j < st.p →
    st.bfs.bfsRevInt[i]? = st.bfs.bfsRevInt[j]? → i = j
  /-- Root sits at index `0`. -/
  revInt_zero : st.bfs.bfsRevInt[0]? = some r
  /-- On the finalized prefix, `bfsInt` is the exact inverse of `bfsRevInt`. -/
  bfsInt_prefix : ∀ i v, i < st.p → st.bfs.bfsRevInt[i]? = some v → st.bfs.bfsInt v = some i
  /-- `[0 .. end₀]` holds precisely vertices at distance `< lvl` in `addEdge G x y`. -/
  prefix_dist_lt : ∀ v, InPrefix st.bfs (end₀ + 1) v ↔
    ∃ d < lvl, dist (addEdge G x y) r v = d
  /-- `[end₀ + 1 .. st.p - 1]` holds level-`lvl` vertices with parent in `[start₀ .. curIdx]`. -/
  prefix_cur_lvl : ∀ i v, end₀ + 1 ≤ i → i < st.p → st.bfs.bfsRevInt[i]? = some v →
    dist (addEdge G x y) r v = lvl ∧ st.bfs.level v = some lvl ∧
    ∃ u pu_idx, st.bfs.pred v = some u ∧ st.bfs.bfsInt u = some pu_idx ∧
      start₀ ≤ pu_idx ∧ pu_idx ≤ curIdx
  /-- On the finalized prefix, `level` matches exact distance in `addEdge G x y`. -/
  level_prefix : ∀ v d, InPrefix st.bfs st.p v →
    (st.bfs.level v = some d ↔ dist (addEdge G x y) r v = d)
  /-- Root stays at level `0`. -/
  level_root : st.bfs.level r = some 0
  /-- Root has `pred = none`. -/
  pred_root : st.bfs.pred r = none
  /-- I1 on finalized prefix. -/
  pred_prefix_spec : ∀ v p, InPrefix st.bfs st.p v → st.bfs.pred v = some p →
    (addEdge G x y).Adj p v ∧ InPrefix st.bfs (end₀ + 1) p ∧
    ∃ d, st.bfs.level p = some d ∧ st.bfs.level v = some (d + 1)
  /-- Every non-root prefix vertex has a parent. -/
  pred_prefix_isSome : ∀ v, InPrefix st.bfs st.p v → v ≠ r → (st.bfs.pred v).isSome
  /-- I2 on levels `0 .. lvl - 1`. -/
  bfsLevel_len_ge : lvl ≤ st.bfs.bfsLevel.length
  /-- Level 0 ends at index 0. -/
  bfsLevel_zero : st.bfs.bfsLevel[0]? = some 0
  /-- `bfsLevel` is strictly increasing on `0 .. lvl - 1`. -/
  bfsLevel_strictMono : ∀ l₁ l₂ (h₁ : l₁ < st.bfs.bfsLevel.length)
    (h₂ : l₂ < st.bfs.bfsLevel.length),
    l₁ < l₂ → l₂ < lvl → st.bfs.bfsLevel[l₁] < st.bfs.bfsLevel[l₂]
  /-- Level `lvl - 1` ends at `end₀`. -/
  bfsLevel_prev : st.bfs.bfsLevel[lvl - 1]? = some end₀
  /-- `start₀ = st.bfs.levelStart (lvl - 1)`. -/
  start₀_eq : start₀ = st.bfs.levelStart (lvl - 1)
  /-- Exact level block characterization on levels `0 .. lvl - 1`. -/
  level_block_prev : ∀ (l : ℕ) (hl : l < st.bfs.bfsLevel.length), l < lvl →
    ∀ (i : ℕ) (hi : i < st.bfs.bfsRevInt.length), i < end₀ + 1 →
      (st.bfs.level st.bfs.bfsRevInt[i] = some l ↔ st.bfs.levelStart l ≤ i ∧ i ≤ st.bfs.bfsLevel[l])
  /-- I3 parent optimality on finalized prefix. -/
  opt_parent_prefix : ∀ v p, InPrefix st.bfs st.p v → st.bfs.pred v = some p →
    IsOptParent (addEdge G x y) st.bfs (end₀ + 1) p v
  /-- I3 monotonicity of parent `bfsInt` across `[0 .. st.p - 1]`. -/
  parent_mono_prefix : ∀ i j u v pu pv iu iv,
    i < j → j < st.p →
    st.bfs.bfsRevInt[i]? = some u → st.bfs.bfsRevInt[j]? = some v →
    st.bfs.pred u = some pu → st.bfs.pred v = some pv →
    st.bfs.bfsInt pu = some iu → st.bfs.bfsInt pv = some iv → iu ≤ iv
  /-- All level-`lvl` optimal children of completed parents `[0 .. curIdx - 1]` are emitted. -/
  done_parents_complete : ∀ u iu v,
    iu < curIdx → st.bfs.bfsRevInt[iu]? = some u →
    dist (addEdge G x y) r v = lvl →
    IsOptParent (addEdge G x y) st.bfs (end₀ + 1) u v →
    InPrefix st.bfs st.p v
  /-- `succ` consistency for completed parents `[0 .. curIdx - 1]`. -/
  succ_done : ∀ u iu, iu < curIdx → st.bfs.bfsRevInt[iu]? = some u →
    (st.bfs.succ u).Nodup ∧
    (∀ w, w ∈ st.bfs.succ u ↔ InPrefix st.bfs st.p w ∧ st.bfs.pred w = some u) ∧
    (st.bfs.succ u).IsChain
      (fun a b ↦ ∃ ia ib, st.bfs.bfsInt a = some ia ∧ st.bfs.bfsInt b = some ib ∧ ia < ib)
  /-- `succ` consistency for parents strictly after `curIdx` (and unfinalized vertices). -/
  succ_after : ∀ u, (¬ ∃ iu ≤ curIdx, iu < end₀ + 1 ∧ st.bfs.bfsRevInt[iu]? = some u) →
    (st.bfs.succ u).Nodup ∧
    (∀ w, w ∈ st.bfs.succ u ↔ ¬ InPrefix st.bfs st.p w ∧ S₀.pred w = some u) ∧
    (st.bfs.succ u).IsChain
      (fun a b ↦ ∃ ia ib, S₀.bfsInt a = some ia ∧ S₀.bfsInt b = some ib ∧ ia < ib)
  /-- Unfinalized vertices keep their `S₀` level. -/
  unfin_level : ∀ v, ¬ InPrefix st.bfs st.p v → st.bfs.level v = S₀.level v
  /-- Unfinalized vertices keep their `S₀` parent. -/
  unfin_pred : ∀ v, ¬ InPrefix st.bfs st.p v → st.bfs.pred v = S₀.pred v
  /-- Unfinalized vertices keep their `S₀` `bfsInt`. -/
  unfin_bfsInt : ∀ v, ¬ InPrefix st.bfs st.p v → st.bfs.bfsInt v = S₀.bfsInt v
  /-- Suffix `[st.p ..]` of `bfsRevInt` equals `S₀.bfsRevInt`. -/
  revInt_suffix : ∀ i, st.p ≤ i → st.bfs.bfsRevInt[i]? = S₀.bfsRevInt[i]?
  /-- `thisLevel` keys lie in level `lvl - 1`. -/
  thisLevel_dom_lvl : ∀ u, (st.thisLevel.lookup u).isSome →
    ∃ iu, start₀ ≤ iu ∧ iu ≤ end₀ ∧ st.bfs.bfsRevInt[iu]? = some u
  /-- `thisLevel` bucket elements are distinct level-`lvl` optimal children of their key. -/
  thisLevel_bucket_spec : ∀ u qs, st.thisLevel.lookup u = some qs →
    qs.Nodup ∧
    ∀ q ∈ qs, dist (addEdge G x y) r q = lvl ∧
      IsOptParent (addEdge G x y) st.bfs (end₀ + 1) u q ∧
      S₀.pred q ≠ some u ∧ st.monitor q = false ∧ st.exclude q = true ∧
      (q = y ∨ u ∈ st.work.scannedVertices)
  /-- Completeness of `thisLevel` for remaining parents `[curIdx .. end₀]`. -/
  thisLevel_complete : ∀ u iu v,
    curIdx ≤ iu → iu ≤ end₀ → st.bfs.bfsRevInt[iu]? = some u →
    dist (addEdge G x y) r v = lvl →
    IsOptParent (addEdge G x y) st.bfs (end₀ + 1) u v →
    S₀.pred v ≠ some u → InMapBucket st.thisLevel u v
  /-- `nextLevel.nonempty` flag accuracy. -/
  nextLevel_nonempty_iff : st.nextLevel.nonempty = true ↔ ∃ q, (st.nextLevel.lookup q).isSome
  /-- A nonempty `nextLevel` witnesses the existence of a vertex at distance `lvl + 1`. -/
  nextLevel_has_dist_succ : st.nextLevel.nonempty = true →
    ∃ z, dist (addEdge G x y) r z = ((lvl + 1 : ℕ) : ℕ∞)
  /-- `nextLevel` keys are already-emitted vertices at level `lvl` in `y`'s subtree. -/
  nextLevel_dom_cur : ∀ q, (st.nextLevel.lookup q).isSome →
    ∃ iq, end₀ + 1 ≤ iq ∧ iq < st.p ∧ st.bfs.bfsRevInt[iq]? = some q ∧
      Relation.ReflTransGen st.bfs.treeDigraph.Adj y q
  /-- `nextLevel` bucket elements are level-`lvl + 1` vertices whose earliest in-neighbor is `q`. -/
  nextLevel_bucket_spec : ∀ q zs, st.nextLevel.lookup q = some zs →
    zs.Nodup ∧
    ∀ z ∈ zs, dist (addEdge G x y) r z = ((lvl + 1 : ℕ) : ℕ∞) ∧
      (addEdge G x y).Adj q z ∧ ¬ InPrefix st.bfs st.p z ∧
      S₀.pred z ≠ some q ∧ st.monitor z = false ∧ st.exclude z = true ∧
      (∀ q' iq' iq, end₀ + 1 ≤ iq' → iq' < st.p → st.bfs.bfsRevInt[iq']? = some q' →
        st.bfs.bfsInt q = some iq → (addEdge G x y).Adj q' z → iq ≤ iq')
  /-- Every already-scanned level-`lvl` vertex has covered its level-`lvl + 1` optimal children. -/
  nextLevel_covered : ∀ q iq z,
    end₀ + 1 ≤ iq → iq < st.p → st.bfs.bfsRevInt[iq]? = some q →
    q ∈ st.work.scannedVertices → (addEdge G x y).Adj q z →
    dist (addEdge G x y) r z = ((lvl + 1 : ℕ) : ℕ∞) →
    (∀ q' iq', end₀ + 1 ≤ iq' → iq' < iq → st.bfs.bfsRevInt[iq']? = some q' →
      ¬ (addEdge G x y).Adj q' z) →
    (S₀.pred z = some q → st.monitor z = true ∧ (st.nextLevel.lookup q).isSome) ∧
    (S₀.pred z ≠ some q → InMapBucket st.nextLevel q z)
  /-- Unfinalized monitored vertices come either from a remaining level-`lvl` parent or an emitted
  level-`lvl` vertex for level `lvl + 1`. -/
  monitor_unfin_spec : ∀ z, ¬ InPrefix st.bfs st.p z → st.monitor z = true →
    st.exclude z = true ∧
    ((dist (addEdge G x y) r z = lvl ∧
        ∃ u iu, curIdx ≤ iu ∧ iu ≤ end₀ ∧ st.bfs.bfsRevInt[iu]? = some u ∧
          S₀.pred z = some u ∧ (st.thisLevel.lookup u).isSome ∧ u ∈ st.work.scannedVertices) ∨
     (dist (addEdge G x y) r z = ((lvl + 1 : ℕ) : ℕ∞) ∧
        ∃ q iq, end₀ + 1 ≤ iq ∧ iq < st.p ∧ st.bfs.bfsRevInt[iq]? = some q ∧
          S₀.pred z = some q ∧ (st.nextLevel.lookup q).isSome ∧
          Relation.ReflTransGen st.bfs.treeDigraph.Adj y q))
  /-- Remaining level-`lvl` tree children of scanned parents are marked in `monitor`. -/
  monitor_rem_complete : ∀ u iu v,
    curIdx ≤ iu → iu ≤ end₀ → st.bfs.bfsRevInt[iu]? = some u →
    u ∈ st.work.scannedVertices → S₀.pred v = some u → ¬ InPrefix st.bfs st.p v →
    dist (addEdge G x y) r v = lvl →
    IsOptParent (addEdge G x y) st.bfs (end₀ + 1) u v →
    st.monitor v = true ∧ (st.thisLevel.lookup u).isSome
  /-- Every unfinalized excluded vertex is queued in `thisLevel`, `nextLevel`, or `monitor`. -/
  exclude_sound : ∀ z, st.exclude z = true → ¬ InPrefix st.bfs st.p z →
    InMapValues st.thisLevel z ∨ InMapValues st.nextLevel z ∨ st.monitor z = true
  /-- Unscanned non-excluded prefix vertices keep their `S₀` level and never overtake earlier
  `S₀` vertices. -/
  unscanned_order : ∀ u iu, iu < st.p → st.bfs.bfsRevInt[iu]? = some u →
    u ∉ st.work.scannedVertices → st.exclude u = false →
    S₀.level u = st.bfs.level u ∧
    ∀ w iw₀ iu₀, S₀.bfsInt w = some iw₀ → S₀.bfsInt u = some iu₀ → iw₀ < iu₀ →
      ∃ iw, iw < iu ∧ st.bfs.bfsRevInt[iw]? = some w
  /-- Scanned vertex list has no duplicates. -/
  scanned_nodup : st.work.scannedVertices.Nodup
  /-- Every scanned vertex lies in the finalized prefix. -/
  scanned_in_prefix : ∀ q ∈ st.work.scannedVertices, InPrefix st.bfs st.p q
  /-- Every scanned vertex is reachable from `y` in the current BFST. -/
  scanned_in_subtree : ∀ q ∈ st.work.scannedVertices,
    Relation.ReflTransGen st.bfs.treeDigraph.Adj y q
  /-- Exact edge-scan work equality. -/
  edgesScanned_eq : st.work.edgesScanned =
    (st.work.scannedVertices.map fun q ↦ (adjSucc q).length).sum
  /-- Fast-path skips never exceed visited parents. -/
  fastPathSkips_le : st.work.fastPathSkips ≤ st.work.parentsVisited
  /-- Emitted vertex count never exceeds `st.p`. -/
  verticesEmitted_le : st.work.verticesEmitted ≤ st.p

/-- In `IncBaseInv`, every vertex at distance `lvl` with `InPrefix st.bfs st.p` lies in
`[end₀ + 1 .. st.p - 1]`. -/
theorem IncBaseInv.prefix_idx_ge_of_dist_eq {G : Digraph V} {r x y : V} {adjSucc : V → List V}
    {S₀ : BFSState V} {lx lvl start₀ end₀ curIdx : ℕ} {st : IncLoopState V}
    (hI : IncBaseInv G r x y adjSucc S₀ lx lvl start₀ end₀ curIdx st)
    {i : ℕ} {v : V} (hget : st.bfs.bfsRevInt[i]? = some v)
    (hdist : dist (addEdge G x y) r v = lvl) : end₀ + 1 ≤ i := by
  by_contra hlt
  have hpre : InPrefix st.bfs (end₀ + 1) v := ⟨i, by omega, hget⟩
  rcases (hI.prefix_dist_lt v).mp hpre with ⟨d, hdlt, hdd⟩
  rw [hdist] at hdd
  have : lvl = d := Nat.cast_injective hdd
  omega

/-- Every vertex in `InPrefix st.bfs st.p` has `dist (addEdge G x y) r v ≤ lvl`. -/
theorem IncBaseInv.dist_le_of_inPrefix {G : Digraph V} {r x y : V} {adjSucc : V → List V}
    {S₀ : BFSState V} {lx lvl start₀ end₀ curIdx : ℕ} {st : IncLoopState V}
    (hI : IncBaseInv G r x y adjSucc S₀ lx lvl start₀ end₀ curIdx st)
    {v : V} (hv : InPrefix st.bfs st.p v) :
    ∃ d ≤ lvl, dist (addEdge G x y) r v = d := by
  rcases hv with ⟨i, hi, hget⟩
  by_cases hlt : i < end₀ + 1
  · rcases (hI.prefix_dist_lt v).mp ⟨i, hlt, hget⟩ with ⟨d, hdlt, hdd⟩
    exact ⟨d, by omega, hdd⟩
  · exact ⟨lvl, le_rfl, (hI.prefix_cur_lvl i v (by omega) hi hget).1⟩

/-- Every vertex with `dist (addEdge G x y) r v = lvl + 1` is NOT in `InPrefix st.bfs st.p`. -/
theorem IncBaseInv.not_inPrefix_of_dist_succ {G : Digraph V} {r x y : V} {adjSucc : V → List V}
    {S₀ : BFSState V} {lx lvl start₀ end₀ curIdx : ℕ} {st : IncLoopState V}
    (hI : IncBaseInv G r x y adjSucc S₀ lx lvl start₀ end₀ curIdx st)
    {v : V} (hv : dist (addEdge G x y) r v = ((lvl + 1 : ℕ) : ℕ∞)) :
    ¬ InPrefix st.bfs st.p v := by
  intro hpre
  rcases hI.dist_le_of_inPrefix hpre with ⟨d, hdle, hdd⟩
  rw [hv] at hdd
  have : lvl + 1 = d := Nat.cast_injective hdd
  omega

/-- Key semantic characterization of Algorithm 1 line 504 (`incShouldReparent`) right after emitting
vertex `q` at index `iq = st.p - 1` under parent `node` at `curIdx`. -/
theorem incShouldReparent_spec [DecidableEq V] {G : Digraph V} {r x y : V}
    {A : AdjLists (addEdge G x y)}
    {S₀ : BFSState V} {lx lvl start₀ end₀ curIdx : ℕ} {st : IncLoopState V}
    {node q z : V}
    (hS₀ : ValidBFSState G r S₀) (hlx : S₀.level x = some lx)
    (hI : IncBaseInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx st)
    (hcur_le : curIdx ≤ end₀)
    (hiq_pos : end₀ + 1 < st.p)
    (hq_pos : st.bfs.bfsRevInt[st.p - 1]? = some q)
    (hq_adj : (addEdge G x y).Adj q z)
    (hnex : st.exclude z = false)
    (hnode_prev_scanned : ∀ pz, InMapBucket st.thisLevel node pz →
      InPrefix st.bfs (st.p - 1) pz → pz ∈ st.work.scannedVertices)
    (hprev_excl : ∀ u iu, iu < st.p - 1 → st.bfs.bfsRevInt[iu]? = some u →
      u ∉ st.work.scannedVertices → st.exclude u = false) :
    incShouldReparent lvl node q st z = true ↔
      (dist (addEdge G x y) r z = ((lvl + 1 : ℕ) : ℕ∞) ∧
        ∀ q' iq', end₀ + 1 ≤ iq' → iq' < st.p - 1 →
          st.bfs.bfsRevInt[iq']? = some q' → ¬ (addEdge G x y).Adj q' z) := by
  let G' := addEdge G x y
  have hq_lvl : dist G' r q = lvl ∧ st.bfs.level q = some lvl := by
    have h := hI.prefix_cur_lvl (st.p - 1) q (by omega) (by omega) hq_pos
    exact ⟨h.1, h.2.1⟩
  have hq_bi : st.bfs.bfsInt q = some (st.p - 1) :=
    hI.bfsInt_prefix (st.p - 1) q (by omega) hq_pos
  have hdx : dist G r x = lx := (hS₀.level_eq_some_iff_dist x lx).mp hlx
  have hdx' : dist G' r x = lx := (dist_addEdge_le_lx_iff hdx x lx le_rfl).mpr hdx
  have hpred_not_q_of_pre : ∀ w, InPrefix st.bfs st.p w → st.bfs.pred w ≠ some q := by
    intro w hw hpw
    have hqp : InPrefix st.bfs (end₀ + 1) q := (hI.pred_prefix_spec w q hw hpw).2.1
    rcases (hI.prefix_dist_lt q).mp hqp with ⟨d, hdlt, hdd⟩
    rw [hq_lvl.1] at hdd
    have : lvl = d := Nat.cast_injective hdd
    omega
  constructor
  · -- Forward direction: `incShouldReparent = true` implies `dist = lvl + 1` and no earlier parent.
    intro hrep
    have hz_not_pre : ¬ InPrefix st.bfs st.p z := by
      intro hpre
      rcases hI.dist_le_of_inPrefix hpre with ⟨dz, hdz_le, hdz_dist⟩
      have hz_lvl : st.bfs.level z = some dz := (hI.level_prefix z dz hpre).mpr hdz_dist
      have hpred_ne : st.bfs.pred z ≠ some q := hpred_not_q_of_pre z hpre
      rw [incShouldReparent_of_level_some hz_lvl] at hrep
      have hbeq_pred : (st.bfs.pred z == some q) = false := beq_false_of_ne hpred_ne
      simp only [hbeq_pred, Bool.false_eq_true, ↓reduceIte] at hrep
      have h1 : ¬ (dz > lvl + 1) := by omega
      have h2 : (dz == lvl + 1) = false := beq_false_of_ne (by omega)
      simp [h1, h2] at hrep
    have hz_dist : dist G' r z = ((lvl + 1 : ℕ) : ℕ∞) := by
      have hle : dist G' r z ≤ ((lvl + 1 : ℕ) : ℕ∞) := by
        calc dist G' r z ≤ dist G' r q + 1 := dist_le_dist_add_one hq_adj
          _ = ((lvl + 1 : ℕ) : ℕ∞) := by simp [hq_lvl.1]
      apply le_antisymm hle
      by_contra hlt
      have hlt' : dist G' r z < ((lvl + 1 : ℕ) : ℕ∞) := lt_of_not_ge hlt
      cases hd : dist G' r z with
      | top => rw [hd] at hlt'; exact not_top_lt hlt'
      | coe d =>
        rw [hd] at hlt'
        have hd_lt : d < lvl + 1 := Nat.cast_lt.mp hlt'
        by_cases hdl : d < lvl
        · exact hz_not_pre (((hI.prefix_dist_lt z).mpr ⟨d, hdl, hd⟩).mono hI.p_ge)
        · have hdeq : d = lvl := by omega
          subst d
          rcases exists_pred_of_dist_eq_succ
            (show dist G' r z = ((lvl - 1 + 1 : ℕ) : ℕ∞) by
              have := hI.lvl_ge; simpa [show lvl - 1 + 1 = lvl by omega] using hd) with
            ⟨u₀, hu₀_adj, hu₀_dist⟩
          have hu₀_pre : InPrefix st.bfs (end₀ + 1) u₀ :=
            (hI.prefix_dist_lt u₀).mpr ⟨lvl - 1, by have := hI.lvl_ge; omega, hu₀_dist⟩
          have hex : ∃ i < end₀ + 1, ∃ u, st.bfs.bfsRevInt[i]? = some u ∧ G'.Adj u z := by
            rcases hu₀_pre with ⟨i, hi, hget⟩
            exact ⟨i, hi, u₀, hget, hu₀_adj⟩
          classical
          let imin := Nat.find hex
          rcases Nat.find_spec hex with ⟨himin_lt, u, hu_get, hu_adj⟩
          have hu_opt : IsOptParent G' st.bfs (end₀ + 1) u z := by
            refine ⟨hu_adj, ⟨imin, himin_lt, hu_get⟩, ?_⟩
            intro u' hu'_pre hu'_adj
            rcases hu'_pre with ⟨i', hi', hu'_get⟩
            exact ⟨imin, i', hI.bfsInt_prefix imin u (by omega) hu_get,
              hI.bfsInt_prefix i' u' (by omega) hu'_get,
              Nat.find_min' hex ⟨hi', u', hu'_get, hu'_adj⟩⟩
          by_cases him_lt : imin < curIdx
          · exact hz_not_pre (hI.done_parents_complete u imin z him_lt hu_get hd hu_opt)
          · have him_ge : curIdx ≤ imin := Nat.le_of_not_lt him_lt
            by_cases hpred_eq : S₀.pred z = some u
            · by_cases hu_scan : u ∈ st.work.scannedVertices
              · have hmon := (hI.monitor_rem_complete u imin z him_ge (by omega) hu_get
                  hu_scan hpred_eq hz_not_pre hd hu_opt).1
                have hexcl := (hI.monitor_unfin_spec z hz_not_pre hmon).1
                rw [hnex] at hexcl
                cases hexcl
              · have hu_lvl_S : st.bfs.level u = some (lvl - 1) := by
                  have hu_dist : dist G' r u = ((lvl - 1 : ℕ) : ℕ∞) := by
                    have hpre_u : InPrefix st.bfs (end₀ + 1) u := ⟨imin, himin_lt, hu_get⟩
                    rcases (hI.prefix_dist_lt u).mp hpre_u with ⟨du, hdu_lt, hdu_dist⟩
                    have hle_z : dist G' r z ≤ ((du + 1 : ℕ) : ℕ∞) := by
                      calc dist G' r z ≤ dist G' r u + 1 := dist_le_dist_add_one hu_adj
                        _ = ((du + 1 : ℕ) : ℕ∞) := by simp [G', hdu_dist]
                    rw [hd] at hle_z
                    have : lvl ≤ du + 1 := Nat.cast_le.mp hle_z
                    have : du = lvl - 1 := by omega
                    exact this ▸ hdu_dist
                  exact (hI.level_prefix u (lvl - 1) ⟨imin, by omega, hu_get⟩).mpr hu_dist
                have hu_lvl0 : S₀.level u = some (lvl - 1) :=
                  (hI.unscanned_order u imin (by omega) hu_get hu_scan
                    (hprev_excl u imin (by omega) hu_get hu_scan)).1.trans hu_lvl_S
                rcases (hS₀.invI1.pred_spec hpred_eq).2 with ⟨du', hdu', hdz0⟩
                rw [hu_lvl0] at hdu'
                have hdu'_eq : lvl - 1 = du' := Option.some.inj hdu'
                have hz_lvl0 : S₀.level z = some lvl := by
                  have := hI.lvl_ge
                  simpa [← hdu'_eq, show lvl - 1 + 1 = lvl by omega] using hdz0
                have hz_lvl : st.bfs.level z = some lvl :=
                  (hI.unfin_level z hz_not_pre).trans hz_lvl0
                have hz_pred : st.bfs.pred z = some u :=
                  (hI.unfin_pred z hz_not_pre).trans hpred_eq
                have hu_ne_q : u ≠ q := by
                  intro heq
                  subst heq
                  rw [hq_lvl.2] at hu_lvl_S
                  have := Option.some.inj hu_lvl_S
                  have := hI.lvl_ge
                  omega
                rw [incShouldReparent_of_level_some hz_lvl, hz_pred] at hrep
                have hbeq_p : (some u == some q) = false :=
                  beq_false_of_ne (fun h ↦ hu_ne_q (Option.some.inj h))
                have h1 : ¬ (lvl > lvl + 1) := by omega
                have h2 : (lvl == lvl + 1) = false := beq_false_of_ne (by omega)
                simp [hbeq_p, h1, h2] at hrep
            · rcases hI.thisLevel_complete u imin z him_ge (by omega) hu_get hd hu_opt hpred_eq
                with ⟨qs, hqs, hzq⟩
              have hexcl := ((hI.thisLevel_bucket_spec u qs hqs).2 z hzq).2.2.2.2.1
              rw [hnex] at hexcl
              cases hexcl
    refine ⟨hz_dist, ?_⟩
    -- Prove no earlier `q'` at `[end₀ + 1 .. st.p - 2]` has an edge to `z`.
    intro q' iq' hiq'_lo hiq'_hi hq'_get hq'_adj
    have hex_q : ∃ j, end₀ + 1 ≤ j ∧ j < st.p - 1 ∧
        ∃ a, st.bfs.bfsRevInt[j]? = some a ∧ G'.Adj a z :=
      ⟨iq', hiq'_lo, hiq'_hi, q', hq'_get, hq'_adj⟩
    classical
    let jmin := Nat.find hex_q
    rcases Nat.find_spec hex_q with ⟨hj_lo, hj_hi, a, ha_get, ha_adj⟩
    have ha_min : ∀ b ib, end₀ + 1 ≤ ib → ib < jmin →
        st.bfs.bfsRevInt[ib]? = some b → ¬ G'.Adj b z := by
      intro b ib hib_lo hib_lt hb_get hb_adj
      have hge := Nat.find_min' hex_q ⟨hib_lo, by omega, b, hb_get, hb_adj⟩
      omega
    by_cases ha_scan : a ∈ st.work.scannedVertices
    · have hcov := hI.nextLevel_covered a jmin z hj_lo (by omega) ha_get ha_scan ha_adj hz_dist
        ha_min
      by_cases hpa : S₀.pred z = some a
      · have hmon := (hcov.1 hpa).1
        have hexcl := (hI.monitor_unfin_spec z hz_not_pre hmon).1
        rw [hnex] at hexcl
        cases hexcl
      · rcases hcov.2 hpa with ⟨zs, hzs, hzzs⟩
        have hexcl := ((hI.nextLevel_bucket_spec a zs hzs).2 z hzzs).2.2.2.2.2.1
        rw [hnex] at hexcl
        cases hexcl
    · -- `a ∉ scannedVertices`, so `a` kept `S₀.level a = some lvl` and did not overtake `pz`.
      have ha_lvl : st.bfs.level a = some lvl :=
        (hI.prefix_cur_lvl jmin a hj_lo (by omega) ha_get).2.1
      have ha_dist : dist G' r a = lvl :=
        (hI.prefix_cur_lvl jmin a hj_lo (by omega) ha_get).1
      have ha_ne_x : a ≠ x := by
        intro heq
        subst heq
        rw [hdx'] at ha_dist
        have : lx = lvl := Nat.cast_injective ha_dist
        have := hI.lvl_ge
        omega
      have ha_adjG : G.Adj a z := (addEdge_adj.mp ha_adj).resolve_right (fun h ↦ ha_ne_x h.1)
      have ha_ex : st.exclude a = false := hprev_excl a jmin hj_hi ha_get ha_scan
      have ha_lvl0 : S₀.level a = some lvl :=
        (hI.unscanned_order a jmin (by omega) ha_get ha_scan ha_ex).1.trans ha_lvl
      rcases hS₀.level_le_add_one_of_adj ha_lvl0 ha_adjG with ⟨lz, hlz0, hlz_le⟩
      have hlz_eq : lz = lvl + 1 := by
        have hdzG : dist G r z = lz := (hS₀.level_eq_some_iff_dist z lz).mp hlz0
        have hle' : dist G' r z ≤ dist G r z := dist_addEdge_le G r x y z
        rw [hz_dist, hdzG] at hle'
        have : lvl + 1 ≤ lz := Nat.cast_le.mp hle'
        omega
      subst hlz_eq
      have hz_ne_r : z ≠ r := by
        intro heq
        subst heq
        rw [hS₀.invI1.level_root] at hlz0
        have := Option.some.inj hlz0
        omega
      rcases Option.isSome_iff_exists.mp
        (hS₀.invI1.pred_isSome_of_ne_root (by simp [hlz0]) hz_ne_r) with ⟨pz, hpz0⟩
      rcases hS₀.invI3.parent_min_bfsInt hpz0 (by simp [ha_lvl0]) ha_adjG with
        ⟨ipz0, ia0, hipz0, hia0, hipz_le_ia⟩
      -- Show `pz` is ALREADY in `InPrefix st.bfs (st.p - 1)` at some `ipz ≤ jmin < st.p - 1`!
      have hpz_pre : ∃ ipz ≤ jmin, st.bfs.bfsRevInt[ipz]? = some pz := by
        by_cases heq0 : ipz0 = ia0
        · subst heq0
          have h1 := (hS₀.bfsInt_iff_revInt pz ipz0).mp hipz0
          have h2 := (hS₀.bfsInt_iff_revInt a ipz0).mp hia0
          have hpz_eq : pz = a := Option.some.inj (h1.symm.trans h2)
          exact ⟨jmin, le_rfl, hpz_eq ▸ ha_get⟩
        · rcases (hI.unscanned_order a jmin (by omega) ha_get ha_scan ha_ex).2
            pz ipz0 ia0 hipz0 hia0 (by omega) with ⟨ipz, hipz_lt, hpz_get⟩
          exact ⟨ipz, by omega, hpz_get⟩
      rcases hpz_pre with ⟨ipz, hipz_le_j, hpz_get⟩
      have hpz_bi : st.bfs.bfsInt pz = some ipz := hI.bfsInt_prefix ipz pz (by omega) hpz_get
      have hpz_ne_q : pz ≠ q := by
        intro heq
        subst heq
        have heq_idx :=
          hI.prefix_nodup ipz (st.p - 1) (by omega) (by omega) (hpz_get.trans hq_pos.symm)
        omega
      have hz_lvl_cur : st.bfs.level z = some (lvl + 1) :=
        (hI.unfin_level z hz_not_pre).trans hlz0
      have hz_pred_cur : st.bfs.pred z = some pz :=
        (hI.unfin_pred z hz_not_pre).trans hpz0
      -- Also `pz ∉ thisLevel[node]`: otherwise `pz ∈ scannedVertices` and `pz` already covered `z`!
      have hpz_not_bucket : ¬ InMapBucket st.thisLevel node pz := by
        intro hbuck
        have hpz_scan : pz ∈ st.work.scannedVertices :=
          hnode_prev_scanned pz hbuck ⟨ipz, by omega, hpz_get⟩
        have hpz_adjG' : G'.Adj pz z := addEdge_adj.mpr (Or.inl (hS₀.invI1.pred_spec hpz0).1)
        have hpz_ge : end₀ + 1 ≤ ipz := by
          have hpz_d : dist G' r pz = lvl :=
            ((hI.thisLevel_bucket_spec node _ hbuck.choose_spec.1).2 pz hbuck.choose_spec.2).1
          exact hI.prefix_idx_ge_of_dist_eq hpz_get hpz_d
        have hlt_j : jmin ≤ ipz := Nat.find_min' hex_q ⟨hpz_ge, by omega, pz, hpz_get, hpz_adjG'⟩
        have heq_j : ipz = jmin := by omega
        have hpz_eq_a : pz = a := Option.some.inj (hpz_get.symm.trans (heq_j ▸ ha_get))
        exact ha_scan (hpz_eq_a ▸ hpz_scan)
      -- Now evaluate `incShouldReparent` and obtain a contradiction!
      rw [incShouldReparent_of_level_some hz_lvl_cur, hz_pred_cur] at hrep
      dsimp only at hrep
      rw [hpz_bi, hq_bi] at hrep
      have hb1 : (some pz == some q) = false :=
        beq_false_of_ne (fun h ↦ hpz_ne_q (Option.some.inj h))
      have hb3 : (st.bfs.bfsRevInt[ipz]? != some pz) = false := by simp [hpz_get]
      have hb4 : ¬ (ipz > st.p - 1) := by omega
      simp only [hb1, Bool.false_eq_true, ↓reduceIte, gt_iff_lt, lt_self_iff_false,
        beq_self_eq_true, hb3, hb4, decide_false, Bool.false_or] at hrep
      cases hl : st.thisLevel.lookup node with
      | none => rw [hl] at hrep; cases hrep
      | some qs =>
        rw [hl] at hrep
        exact hpz_not_bucket ⟨qs, hl, of_decide_eq_true hrep⟩
  · -- Reverse direction: `dist = lvl + 1` and no earlier `q'` implies `incShouldReparent = true`.
    rintro ⟨hz_dist, hno_earlier⟩
    have hz_not_pre : ¬ InPrefix st.bfs st.p z := hI.not_inPrefix_of_dist_succ hz_dist
    have hz_lvl_eq : st.bfs.level z = S₀.level z := hI.unfin_level z hz_not_pre
    have hz_pred_eq : st.bfs.pred z = S₀.pred z := hI.unfin_pred z hz_not_pre
    cases hlz0 : S₀.level z with
    | none => exact incShouldReparent_of_level_none (hz_lvl_eq.trans hlz0)
    | some lz =>
      rw [incShouldReparent_of_level_some (hz_lvl_eq.trans hlz0), hz_pred_eq]
      by_cases hpred_q : S₀.pred z = some q
      · simp [hpred_q]
      · have hbeq_q : (S₀.pred z == some q) = false := beq_false_of_ne hpred_q
        simp only [hbeq_q, Bool.false_eq_true, ↓reduceIte]
        have hlz_ge : lvl + 1 ≤ lz := by
          have hdzG : dist G r z = lz := (hS₀.level_eq_some_iff_dist z lz).mp hlz0
          have hle := dist_addEdge_le G r x y z
          rw [hz_dist, hdzG] at hle
          exact Nat.cast_le.mp hle
        by_cases hgt : lz > lvl + 1
        · simp [hgt]
        · have heq : lz = lvl + 1 := by omega
          subst heq
          have hz_ne_r : z ≠ r := by
            intro heq
            subst heq
            rw [hS₀.invI1.level_root] at hlz0
            have := Option.some.inj hlz0
            omega
          rcases Option.isSome_iff_exists.mp
            (hS₀.invI1.pred_isSome_of_ne_root (by simp [hlz0]) hz_ne_r) with ⟨pz, hpz0⟩
          have hpz_not_pre : ¬ InPrefix st.bfs st.p pz := by
            intro hpre
            rcases hpre with ⟨ipz, hipz_lt, hpz_get⟩
            have hpz_adjG' : G'.Adj pz z := addEdge_adj.mpr (Or.inl (hS₀.invI1.pred_spec hpz0).1)
            by_cases hlo : ipz < end₀ + 1
            · rcases (hI.prefix_dist_lt pz).mp ⟨ipz, hlo, hpz_get⟩ with ⟨dpz, hdpz_lt, hdpz_dist⟩
              have hle_z : dist G' r z ≤ ((dpz + 1 : ℕ) : ℕ∞) := by
                calc dist G' r z ≤ dist G' r pz + 1 := dist_le_dist_add_one hpz_adjG'
                  _ = ((dpz + 1 : ℕ) : ℕ∞) := by simp [G', hdpz_dist]
              rw [hz_dist] at hle_z
              have : lvl + 1 ≤ dpz + 1 := Nat.cast_le.mp hle_z
              omega
            · by_cases heq_q : ipz = st.p - 1
              · have hpz_eq_q : pz = q := Option.some.inj (hpz_get.symm.trans (heq_q ▸ hq_pos))
                exact hpred_q (hpz_eq_q ▸ hpz0)
              · exact hno_earlier pz ipz (by omega) (by omega) hpz_get hpz_adjG'
          rcases (hS₀.invI1.pred_spec hpz0).2 with ⟨_, hlpz0, _⟩
          rcases Option.isSome_iff_exists.mp
            ((hS₀.bfsInt_isSome_iff pz).mpr (by simp [hlpz0])) with ⟨ipz, hipz0⟩
          have hpz_bi : st.bfs.bfsInt pz = some ipz := (hI.unfin_bfsInt pz hpz_not_pre).trans hipz0
          simp only [hpz0, hpz_bi, hq_bi, show ¬ (lvl + 1 > lvl + 1) by omega,
            ↓reduceIte, beq_self_eq_true]
          by_cases hcmp : ipz > st.p - 1
          · simp [hcmp]
          · have hne_rev : st.bfs.bfsRevInt[ipz]? ≠ some pz := by
              intro hget
              exact hpz_not_pre ⟨ipz, by omega, hget⟩
            simp [bne_iff_ne, hne_rev]

/-- Inner invariant during the fold of `incScanSucc` over a suffix of `adjSucc q`. -/
private structure ScanFoldInv (G : Digraph V) (r x y : V) (adjSucc : V → List V) (S₀ : BFSState V)
    (lx lvl start₀ end₀ curIdx : ℕ) (q : V) (doneZ : List V)
    (st₀ st : IncLoopState V) : Prop where
  bfs_eq : st.bfs = st₀.bfs
  p_eq : st.p = st₀.p
  numDisc_eq : st.numDiscovered = st₀.numDiscovered
  thisLevel_eq : st.thisLevel = st₀.thisLevel
  work_eq : st.work = st₀.work
  nextLevel_keys_sub : ∀ q', (st.nextLevel.lookup q').isSome →
    q' = q ∨ (st₀.nextLevel.lookup q').isSome
  monitor_eq_ne : ∀ w, dist (addEdge G x y) r w ≠ ((lvl + 1 : ℕ) : ℕ∞) →
    st.monitor w = st₀.monitor w
  exclude_eq_pre : ∀ w, InPrefix st₀.bfs st₀.p w → st.exclude w = st₀.exclude w
  base : IncBaseInv G r x y adjSucc S₀ lx lvl start₀ end₀ curIdx st
  done_covered : ∀ z ∈ doneZ,
    dist (addEdge G x y) r z = ((lvl + 1 : ℕ) : ℕ∞) →
    (∀ q' iq', end₀ + 1 ≤ iq' → iq' < st.p - 1 → st.bfs.bfsRevInt[iq']? = some q' →
      ¬ (addEdge G x y).Adj q' z) →
    (S₀.pred z = some q → st.monitor z = true ∧ (st.nextLevel.lookup q).isSome) ∧
    (S₀.pred z ≠ some q → InMapBucket st.nextLevel q z)

/-- Single neighbor step in `incScanSucc` preserves `ScanFoldInv`. -/
private theorem incScanSucc_step [DecidableEq V] {G : Digraph V} {r x y : V}
    {A : AdjLists (addEdge G x y)}
    {S₀ : BFSState V} {lx lvl start₀ end₀ curIdx : ℕ} {node q z : V} {doneZ : List V}
    {st₀ st : IncLoopState V}
    (hS₀ : ValidBFSState G r S₀) (hlx : S₀.level x = some lx)
    (hF : ScanFoldInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx q doneZ st₀ st)
    (hcur_le : curIdx ≤ end₀)
    (hiq_pos : end₀ + 1 < st.p)
    (hq_pos : st.bfs.bfsRevInt[st.p - 1]? = some q)
    (hq_sub : Relation.ReflTransGen st.bfs.treeDigraph.Adj y q)
    (hq_not_scan : q ∉ st.work.scannedVertices)
    (hnode_prev_scanned : ∀ pz, InMapBucket st.thisLevel node pz →
      InPrefix st.bfs (st.p - 1) pz → pz ∈ st.work.scannedVertices)
    (hprev_excl : ∀ u iu, iu < st.p - 1 → st.bfs.bfsRevInt[iu]? = some u →
      u ∉ st.work.scannedVertices → st.exclude u = false)
    (hz_adj : (addEdge G x y).Adj q z) :
    ScanFoldInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx q (doneZ ++ [z]) st₀
      (incScanStep lvl node q st z) := by
  let G' := addEdge G x y
  have hI := hF.base
  have hq_lvl : dist G' r q = lvl :=
    (hI.prefix_cur_lvl (st.p - 1) q (by omega) (by omega) hq_pos).1
  have hq_bi : st.bfs.bfsInt q = some (st.p - 1) :=
    hI.bfsInt_prefix (st.p - 1) q (by omega) hq_pos
  have hcov_if_unchanged :
      (dist G' r z = ((lvl + 1 : ℕ) : ℕ∞) →
        (∀ q' iq', end₀ + 1 ≤ iq' → iq' < st.p - 1 → st.bfs.bfsRevInt[iq']? = some q' →
          ¬ G'.Adj q' z) →
        (S₀.pred z = some q → st.monitor z = true ∧ (st.nextLevel.lookup q).isSome) ∧
        (S₀.pred z ≠ some q → InMapBucket st.nextLevel q z)) →
      ScanFoldInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx q (doneZ ++ [z]) st₀ st := by
    intro hz_cov
    refine ⟨hF.bfs_eq, hF.p_eq, hF.numDisc_eq, hF.thisLevel_eq, hF.work_eq,
      hF.nextLevel_keys_sub, hF.monitor_eq_ne, hF.exclude_eq_pre, hI, ?_⟩
    intro w hw hwd hwno
    rcases List.mem_append.mp hw with hwdone | hwz
    · exact hF.done_covered w hwdone hwd hwno
    · rw [List.mem_singleton.mp hwz] at hwd hwno ⊢
      exact hz_cov hwd hwno
  by_cases hskip : (z == q || st.exclude z) = true
  · have hstep_eq : incScanStep lvl node q st z = st := incScanStep_of_skip hskip
    rw [hstep_eq]
    apply hcov_if_unchanged
    intro hz_dist hno_earlier
    have hneq : z ≠ q := by
      intro heq
      subst heq
      rw [hq_lvl] at hz_dist
      have : lvl = lvl + 1 := Nat.cast_injective hz_dist
      omega
    have hexcl : st.exclude z = true := by
      have hb : (z == q) = false := beq_false_of_ne hneq
      simpa [hb] using hskip
    have hz_not_pre : ¬ InPrefix st.bfs st.p z := hI.not_inPrefix_of_dist_succ hz_dist
    rcases hI.exclude_sound z hexcl hz_not_pre with hthis | hnext | hmon
    · rcases hthis with ⟨u, qs, hqs, hzq⟩
      have hd := ((hI.thisLevel_bucket_spec u qs hqs).2 z hzq).1
      rw [hz_dist] at hd
      have : lvl + 1 = lvl := Nat.cast_injective hd
      omega
    · rcases hnext with ⟨q', zs, hzs, hzzs⟩
      rcases hI.nextLevel_dom_cur q' (by simp [hzs]) with ⟨iq', hiq'_lo, hiq'_lt, hq'_get, _⟩
      have hq'_adj := ((hI.nextLevel_bucket_spec q' zs hzs).2 z hzzs).2.1
      have hq'_eq : q' = q := by
        by_contra hne
        have hiq'_ne : iq' ≠ st.p - 1 := by
          intro heq
          exact hne (Option.some.inj (hq'_get.symm.trans (heq ▸ hq_pos)))
        exact hno_earlier q' iq' hiq'_lo (by omega) hq'_get hq'_adj
      subst hq'_eq
      have hpred_ne := ((hI.nextLevel_bucket_spec q' zs hzs).2 z hzzs).2.2.2.1
      exact ⟨fun h ↦ (hpred_ne h).elim, fun _ ↦ ⟨zs, hzs, hzzs⟩⟩
    · rcases (hI.monitor_unfin_spec z hz_not_pre hmon).2 with
        ⟨hd, _⟩ | ⟨_, q', iq', hiq'_lo, hiq'_lt, hq'_get, hpz, hnl, _⟩
      · rw [hz_dist] at hd
        have : lvl + 1 = lvl := Nat.cast_injective hd
        omega
      · have hq'_adj : G'.Adj q' z := addEdge_adj.mpr (Or.inl (hS₀.invI1.pred_spec hpz).1)
        have hq'_eq : q' = q := by
          by_contra hne
          have hiq'_ne : iq' ≠ st.p - 1 := by
            intro heq
            exact hne (Option.some.inj (hq'_get.symm.trans (heq ▸ hq_pos)))
          exact hno_earlier q' iq' hiq'_lo (by omega) hq'_get hq'_adj
        subst hq'_eq
        exact ⟨fun _ ↦ ⟨hmon, hnl⟩, fun hne ↦ (hne hpz).elim⟩
  · have hskip_f : (z == q || st.exclude z) = false := Bool.eq_false_iff.mpr hskip
    have hnex : st.exclude z = false := by
      cases h : st.exclude z with
      | false => rfl
      | true => simp [h] at hskip_f
    by_cases hrep : incShouldReparent lvl node q st z = true
    · have hspec := (incShouldReparent_spec hS₀ hlx hI hcur_le hiq_pos hq_pos hz_adj hnex
        hnode_prev_scanned hprev_excl).mp hrep
      rcases hspec with ⟨hz_dist, hno_earlier⟩
      have hz_not_pre : ¬ InPrefix st.bfs st.p z := hI.not_inPrefix_of_dist_succ hz_dist
      have hz_not_lvl : (st.bfs.level z == some lvl) = false := by
        rw [hI.unfin_level z hz_not_pre]
        apply beq_false_of_ne
        intro hl0
        have hdzG : dist G r z = lvl := (hS₀.level_eq_some_iff_dist z lvl).mp hl0
        have hle := dist_addEdge_le G r x y z
        rw [hz_dist, hdzG] at hle
        have : lvl + 1 ≤ lvl := Nat.cast_le.mp hle
        omega
      have hz_pred_eq : st.bfs.pred z = S₀.pred z := hI.unfin_pred z hz_not_pre
      have hz_not_mon : st.monitor z = false := by
        cases hm : st.monitor z with
        | false => rfl
        | true =>
          have := (hI.monitor_unfin_spec z hz_not_pre hm).1
          rw [hnex] at this
          cases this
      have hz_not_in_nl : ∀ q' zs', st.nextLevel.lookup q' = some zs' → z ∉ zs' := by
        intro q' zs' hzs' hmem
        have := ((hI.nextLevel_bucket_spec q' zs' hzs').2 z hmem).2.2.2.2.2.1
        rw [hnex] at this
        cases this
      have hz_not_in_tl : ∀ u qs, st.thisLevel.lookup u = some qs → z ∉ qs := by
        intro u qs hqs hmem
        have := ((hI.thisLevel_bucket_spec u qs hqs).2 z hmem).2.2.2.2.1
        rw [hnex] at this
        cases this
      by_cases hpz_q : S₀.pred z = some q
      · have hstep_eq : incScanStep lvl node q st z =
            { st with
              nextLevel := st.nextLevel.touch q,
              monitor := fun v ↦ if v = z then true else st.monitor v,
              exclude := fun v ↦ if v = z then true else st.exclude v } :=
          incScanStep_of_monitor hskip_f hrep (ne_of_beq_false hz_not_lvl) (hz_pred_eq.trans hpz_q)
        rw [hstep_eq]
        refine ⟨hF.bfs_eq, hF.p_eq, hF.numDisc_eq, hF.thisLevel_eq, hF.work_eq,
          fun q' hq' ↦ by
            simp only [IncMap.lookup_touch] at hq'
            split_ifs at hq' with hqq'
            · exact Or.inl hqq'
            · exact hF.nextLevel_keys_sub q' hq',
          fun w hw ↦ by
            have hne : w ≠ z := fun h ↦ hw (h ▸ hz_dist)
            simp [hne, hF.monitor_eq_ne w hw],
          fun w hw ↦ by
            have hne : w ≠ z := fun h ↦ hz_not_pre (h ▸ hF.bfs_eq.symm ▸ hF.p_eq.symm ▸ hw)
            simp [hne, hF.exclude_eq_pre w hw], ?_, ?_⟩
        · refine
            { lvl_ge := hI.lvl_ge, range_valid := hI.range_valid, p_ge := hI.p_ge,
              p_le_revLen := hI.p_le_revLen, revLen_eq := hI.revLen_eq, numDisc_eq := hI.numDisc_eq,
              prefix_nodup := hI.prefix_nodup, revInt_zero := hI.revInt_zero,
              bfsInt_prefix := hI.bfsInt_prefix, prefix_dist_lt := hI.prefix_dist_lt,
              prefix_cur_lvl := hI.prefix_cur_lvl, level_prefix := hI.level_prefix,
              level_root := hI.level_root, pred_root := hI.pred_root,
              pred_prefix_spec := hI.pred_prefix_spec, pred_prefix_isSome := hI.pred_prefix_isSome,
              bfsLevel_len_ge := hI.bfsLevel_len_ge, bfsLevel_zero := hI.bfsLevel_zero,
              bfsLevel_strictMono := hI.bfsLevel_strictMono, bfsLevel_prev := hI.bfsLevel_prev,
              start₀_eq := hI.start₀_eq, level_block_prev := hI.level_block_prev,
              opt_parent_prefix := hI.opt_parent_prefix,
              parent_mono_prefix := hI.parent_mono_prefix,
              done_parents_complete := hI.done_parents_complete, succ_done := hI.succ_done,
              succ_after := hI.succ_after, unfin_level := hI.unfin_level,
              unfin_pred := hI.unfin_pred, unfin_bfsInt := hI.unfin_bfsInt,
              revInt_suffix := hI.revInt_suffix, thisLevel_dom_lvl := hI.thisLevel_dom_lvl,
              thisLevel_bucket_spec := fun u qs hqs ↦ by
                rcases hI.thisLevel_bucket_spec u qs hqs with ⟨hnd, hmem⟩
                refine ⟨hnd, fun a ha ↦ ?_⟩
                have hne : a ≠ z := fun h ↦ hz_not_in_tl u qs hqs (h ▸ ha)
                rcases hmem a ha with ⟨h1, h2, h3, h4, h5, h6⟩
                exact ⟨h1, h2, h3, by simp [hne, h4], by simp [hne, h5], h6⟩,
              thisLevel_complete := hI.thisLevel_complete,
              nextLevel_nonempty_iff := by
                simp only [IncMap.nonempty_touch, IncMap.lookup_touch, true_iff]
                exact ⟨q, by simp⟩,
              nextLevel_has_dist_succ := fun _ ↦ ⟨z, hz_dist⟩,
              nextLevel_dom_cur := fun q' hq' ↦ by
                dsimp only at hq' ⊢
                simp only [IncMap.lookup_touch] at hq'
                split_ifs at hq' with hqq'
                · subst hqq'
                  exact ⟨st.p - 1, by omega, by omega, hq_pos, hq_sub⟩
                · exact hI.nextLevel_dom_cur q' hq',
              nextLevel_bucket_spec := fun q' zs hzs ↦ by
                dsimp only at hzs ⊢
                simp only [IncMap.lookup_touch] at hzs
                split_ifs at hzs with hqq'
                · subst hqq'
                  cases hlu : st.nextLevel.lookup q' with
                  | none =>
                    rw [hlu] at hzs
                    have hzs_nil : zs = [] := (Option.some.inj hzs).symm
                    subst hzs_nil
                    exact ⟨List.nodup_nil, fun _ h ↦ by simp at h⟩
                  | some zs0 =>
                    rw [hlu] at hzs
                    have heq : zs = zs0 := (Option.some.inj hzs).symm
                    subst heq
                    rcases hI.nextLevel_bucket_spec q' zs hlu with ⟨hnd, hmem⟩
                    refine ⟨hnd, fun a ha ↦ ?_⟩
                    have hne : a ≠ z := fun h ↦ hz_not_in_nl q' zs hlu (h ▸ ha)
                    rcases hmem a ha with ⟨h1, h2, h3, h4, h5, h6, h7⟩
                    exact ⟨h1, h2, h3, h4, by simp [hne, h5], by simp [hne, h6], h7⟩
                · rcases hI.nextLevel_bucket_spec q' zs hzs with ⟨hnd, hmem⟩
                  refine ⟨hnd, fun a ha ↦ ?_⟩
                  have hne : a ≠ z := fun h ↦ hz_not_in_nl q' zs hzs (h ▸ ha)
                  rcases hmem a ha with ⟨h1, h2, h3, h4, h5, h6, h7⟩
                  exact ⟨h1, h2, h3, h4, by simp [hne, h5], by simp [hne, h6], h7⟩,
              nextLevel_covered :=
                fun q' iq' w hiq'_lo hiq'_lt hq'_get hq'_scan hq'_adj hwd hno ↦ by
                dsimp only at hiq'_lt hq'_get hq'_scan ⊢
                have hcov := hI.nextLevel_covered q' iq' w hiq'_lo hiq'_lt hq'_get hq'_scan hq'_adj
                  hwd hno
                refine ⟨fun hpw ↦ ?_, fun hpw ↦ ?_⟩
                · rcases hcov.1 hpw with ⟨hm, hnl⟩
                  refine ⟨by split_ifs <;> simp [hm], ?_⟩
                  simp only [IncMap.lookup_touch]
                  split_ifs <;> simp [hnl]
                · rcases hcov.2 hpw with ⟨zs, hzs, hwzs⟩
                  by_cases hqq' : q' = q
                  · subst hqq'; exact (hq_not_scan hq'_scan).elim
                  · exact ⟨zs, by simp [IncMap.lookup_touch, hqq', hzs], hwzs⟩,
              monitor_unfin_spec := fun w hw hmon ↦ by
                dsimp only at hw hmon ⊢
                by_cases hwz : w = z
                · subst hwz
                  refine ⟨by simp, Or.inr ⟨hz_dist, q, st.p - 1, by omega, by omega, hq_pos, hpz_q,
                    by simp, hq_sub⟩⟩
                · simp only [hwz, ↓reduceIte] at hmon
                  rcases hI.monitor_unfin_spec w hw hmon with ⟨hex, hdisj⟩
                  refine ⟨by simp [hwz, hex], ?_⟩
                  rcases hdisj with h1 | ⟨hd, q', iq', h1, h2, h3, h4, h5, h6⟩
                  · exact Or.inl h1
                  · refine Or.inr ⟨hd, q', iq', h1, h2, h3, h4, ?_, h6⟩
                    simp only [IncMap.lookup_touch]
                    split_ifs <;> simp [h5],
              monitor_rem_complete := fun u iu v h1 h2 h3 h4 h5 h6 h7 h8 ↦ by
                dsimp only at h3 h4 h6 ⊢
                rcases hI.monitor_rem_complete u iu v h1 h2 h3 h4 h5 h6 h7 h8 with ⟨hm, htl⟩
                exact ⟨by split_ifs <;> simp [hm], htl⟩,
              exclude_sound := fun w hex hnotpre ↦ by
                dsimp only at hex hnotpre ⊢
                by_cases hwz : w = z
                · subst hwz; exact Or.inr (Or.inr (by simp))
                · simp only [hwz, ↓reduceIte] at hex
                  rcases hI.exclude_sound w hex hnotpre with h1 | h2 | h3
                  · exact Or.inl h1
                  · rcases h2 with ⟨q', zs, hzs, hwzs⟩
                    refine Or.inr (Or.inl ⟨q', zs, ?_, hwzs⟩)
                    simp only [IncMap.lookup_touch]
                    split_ifs with hqq'
                    · subst hqq'; simp [hzs]
                    · exact hzs
                  · exact Or.inr (Or.inr (by simp [hwz, h3])),
              unscanned_order := fun u iu hiu hget hnot hex ↦ by
                have hne : u ≠ z := fun h ↦ hz_not_pre ⟨iu, hiu, h ▸ hget⟩
                exact hI.unscanned_order u iu hiu hget hnot (by simpa [hne] using hex),
              scanned_nodup := hI.scanned_nodup,
              scanned_in_prefix := hI.scanned_in_prefix,
              scanned_in_subtree := hI.scanned_in_subtree,
              edgesScanned_eq := hI.edgesScanned_eq,
              fastPathSkips_le := hI.fastPathSkips_le,
              verticesEmitted_le := hI.verticesEmitted_le }
        · intro w hw hwd hwno
          dsimp only at hwno ⊢
          rcases List.mem_append.mp hw with hwdone | hwz
          · rcases hF.done_covered w hwdone hwd hwno with ⟨h1, h2⟩
            refine ⟨fun hpw ↦ ?_, fun hpw ↦ ?_⟩
            · rcases h1 hpw with ⟨hm, _⟩
              exact ⟨by split_ifs <;> simp [hm], by simp⟩
            · rcases h2 hpw with ⟨zs, hzs, hwzs⟩
              exact ⟨zs, by simp [IncMap.lookup_touch, hzs], hwzs⟩
          · rw [List.mem_singleton.mp hwz]
            exact ⟨fun _ ↦ ⟨by simp, by simp⟩, fun hne ↦ (hne hpz_q).elim⟩
      · have hstep_eq : incScanStep lvl node q st z =
            { st with
              nextLevel := st.nextLevel.push q z,
              exclude := fun v ↦ if v = z then true else st.exclude v } :=
          incScanStep_of_nextLevel hskip_f hrep (ne_of_beq_false hz_not_lvl)
            (by rw [hz_pred_eq]; exact hpz_q)
        rw [hstep_eq]
        refine ⟨hF.bfs_eq, hF.p_eq, hF.numDisc_eq, hF.thisLevel_eq, hF.work_eq,
          fun q' hq' ↦ by
            simp only [IncMap.lookup_push] at hq'
            split_ifs at hq' with hqq'
            · exact Or.inl hqq'
            · exact hF.nextLevel_keys_sub q' hq',
          hF.monitor_eq_ne,
          fun w hw ↦ by
            have hne : w ≠ z := fun h ↦ hz_not_pre (h ▸ hF.bfs_eq.symm ▸ hF.p_eq.symm ▸ hw)
            simp [hne, hF.exclude_eq_pre w hw], ?_, ?_⟩
        · refine
            { lvl_ge := hI.lvl_ge, range_valid := hI.range_valid, p_ge := hI.p_ge,
              p_le_revLen := hI.p_le_revLen, revLen_eq := hI.revLen_eq, numDisc_eq := hI.numDisc_eq,
              prefix_nodup := hI.prefix_nodup, revInt_zero := hI.revInt_zero,
              bfsInt_prefix := hI.bfsInt_prefix, prefix_dist_lt := hI.prefix_dist_lt,
              prefix_cur_lvl := hI.prefix_cur_lvl, level_prefix := hI.level_prefix,
              level_root := hI.level_root, pred_root := hI.pred_root,
              pred_prefix_spec := hI.pred_prefix_spec, pred_prefix_isSome := hI.pred_prefix_isSome,
              bfsLevel_len_ge := hI.bfsLevel_len_ge, bfsLevel_zero := hI.bfsLevel_zero,
              bfsLevel_strictMono := hI.bfsLevel_strictMono, bfsLevel_prev := hI.bfsLevel_prev,
              start₀_eq := hI.start₀_eq, level_block_prev := hI.level_block_prev,
              opt_parent_prefix := hI.opt_parent_prefix,
              parent_mono_prefix := hI.parent_mono_prefix,
              done_parents_complete := hI.done_parents_complete, succ_done := hI.succ_done,
              succ_after := hI.succ_after, unfin_level := hI.unfin_level,
              unfin_pred := hI.unfin_pred, unfin_bfsInt := hI.unfin_bfsInt,
              revInt_suffix := hI.revInt_suffix, thisLevel_dom_lvl := hI.thisLevel_dom_lvl,
              thisLevel_bucket_spec := fun u qs hqs ↦ by
                dsimp only at hqs ⊢
                rcases hI.thisLevel_bucket_spec u qs hqs with ⟨hnd, hmem⟩
                refine ⟨hnd, fun a ha ↦ ?_⟩
                rcases hmem a ha with ⟨h1, h2, h3, h4, h5, h6⟩
                exact ⟨h1, h2, h3, h4, by split_ifs <;> simp [h5], h6⟩,
              thisLevel_complete := hI.thisLevel_complete,
              nextLevel_nonempty_iff := by
                simp only [IncMap.nonempty_push, IncMap.lookup_push, true_iff]
                exact ⟨q, by simp⟩,
              nextLevel_has_dist_succ := fun _ ↦ ⟨z, hz_dist⟩,
              nextLevel_dom_cur := fun q' hq' ↦ by
                dsimp only at hq' ⊢
                simp only [IncMap.lookup_push] at hq'
                split_ifs at hq' with hqq'
                · subst hqq'
                  exact ⟨st.p - 1, by omega, by omega, hq_pos, hq_sub⟩
                · exact hI.nextLevel_dom_cur q' hq',
              nextLevel_bucket_spec := fun q' zs hzs ↦ by
                dsimp only at hzs ⊢
                simp only [IncMap.lookup_push] at hzs
                split_ifs at hzs with hqq'
                · subst hqq'
                  have heq : zs = (st.nextLevel.lookup q').getD [] ++ [z] :=
                    (Option.some.inj hzs).symm
                  subst heq
                  have hprev : ((st.nextLevel.lookup q').getD []).Nodup ∧
                      z ∉ (st.nextLevel.lookup q').getD [] ∧
                      ∀ a ∈ (st.nextLevel.lookup q').getD [],
                        dist G' r a = ((lvl + 1 : ℕ) : ℕ∞) ∧ G'.Adj q' a ∧
                        ¬ InPrefix st.bfs st.p a ∧ S₀.pred a ≠ some q' ∧
                        st.monitor a = false ∧ st.exclude a = true ∧
                        (∀ q'' iq'' iq, end₀ + 1 ≤ iq'' → iq'' < st.p →
                          st.bfs.bfsRevInt[iq'']? = some q'' → st.bfs.bfsInt q' = some iq →
                          G'.Adj q'' a → iq ≤ iq'') := by
                    cases hlu : st.nextLevel.lookup q' with
                    | none => exact ⟨List.nodup_nil, by simp, fun _ h ↦ by simp at h⟩
                    | some zs0 =>
                      rcases hI.nextLevel_bucket_spec q' zs0 hlu with ⟨hnd, hmem⟩
                      exact ⟨hnd, hz_not_in_nl q' zs0 hlu, hmem⟩
                  refine ⟨List.nodup_append.mpr ⟨hprev.1, List.nodup_singleton z,
                    fun a ha b hb hab ↦
                      hprev.2.1 (by simpa [List.mem_singleton.mp hb, hab] using ha)⟩,
                    fun a ha ↦ ?_⟩
                  rcases List.mem_append.mp ha with ha0 | haz
                  · rcases hprev.2.2 a ha0 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
                    exact ⟨h1, h2, h3, h4, h5, by split_ifs <;> simp [h6], h7⟩
                  · rw [List.mem_singleton.mp haz]
                    refine ⟨hz_dist, hz_adj, hz_not_pre, hpz_q, hz_not_mon, by simp, ?_⟩
                    intro q'' iq'' iq hiq''_lo hiq''_lt hq''_get hiq hq''_adj
                    rw [hq_bi] at hiq
                    have hiq_eq : st.p - 1 = iq := Option.some.inj hiq
                    by_contra hlt
                    exact hno_earlier q'' iq'' hiq''_lo (by omega) hq''_get hq''_adj
                · rcases hI.nextLevel_bucket_spec q' zs hzs with ⟨hnd, hmem⟩
                  refine ⟨hnd, fun a ha ↦ ?_⟩
                  rcases hmem a ha with ⟨h1, h2, h3, h4, h5, h6, h7⟩
                  exact ⟨h1, h2, h3, h4, h5, by split_ifs <;> simp [h6], h7⟩,
              nextLevel_covered :=
                fun q' iq' w hiq'_lo hiq'_lt hq'_get hq'_scan hq'_adj hwd hno ↦ by
                dsimp only at hiq'_lt hq'_get hq'_scan ⊢
                have hcov := hI.nextLevel_covered q' iq' w hiq'_lo hiq'_lt hq'_get hq'_scan hq'_adj
                  hwd hno
                have hqq' : q' ≠ q := fun h ↦ hq_not_scan (h ▸ hq'_scan)
                refine ⟨fun hpw ↦ ?_, fun hpw ↦ ?_⟩
                · rcases hcov.1 hpw with ⟨hm, hnl⟩
                  exact ⟨hm, by simp [IncMap.lookup_push, hqq', hnl]⟩
                · rcases hcov.2 hpw with ⟨zs, hzs, hwzs⟩
                  exact ⟨zs, by simp [IncMap.lookup_push, hqq', hzs], hwzs⟩,
              monitor_unfin_spec := fun w hw hmon ↦ by
                dsimp only at hw hmon ⊢
                rcases hI.monitor_unfin_spec w hw hmon with ⟨hex, hdisj⟩
                refine ⟨by split_ifs <;> simp [hex], ?_⟩
                rcases hdisj with h1 | ⟨hd, q', iq', h1, h2, h3, h4, h5, h6⟩
                · exact Or.inl h1
                · refine Or.inr ⟨hd, q', iq', h1, h2, h3, h4, ?_, h6⟩
                  simp only [IncMap.lookup_push]
                  split_ifs <;> simp [h5],
              monitor_rem_complete := hI.monitor_rem_complete,
              exclude_sound := fun w hex hnotpre ↦ by
                dsimp only at hex hnotpre ⊢
                by_cases hwz : w = z
                · subst hwz
                  exact Or.inr (Or.inl ⟨q, (st.nextLevel.lookup q).getD [] ++ [w],
                    by simp, by simp⟩)
                · simp only [hwz, ↓reduceIte] at hex
                  rcases hI.exclude_sound w hex hnotpre with h1 | h2 | h3
                  · exact Or.inl h1
                  · rcases h2 with ⟨q', zs, hzs, hwzs⟩
                    by_cases hqq' : q' = q
                    · subst hqq'
                      exact Or.inr (Or.inl ⟨q', zs ++ [z], by simp [hzs], by simp [hwzs]⟩)
                    · exact Or.inr (Or.inl ⟨q', zs, by simp [hqq', hzs], hwzs⟩)
                  · exact Or.inr (Or.inr h3),
              unscanned_order := fun u iu hiu hget hnot hex ↦ by
                have hne : u ≠ z := fun h ↦ hz_not_pre ⟨iu, hiu, h ▸ hget⟩
                exact hI.unscanned_order u iu hiu hget hnot (by simpa [hne] using hex),
              scanned_nodup := hI.scanned_nodup,
              scanned_in_prefix := hI.scanned_in_prefix,
              scanned_in_subtree := hI.scanned_in_subtree,
              edgesScanned_eq := hI.edgesScanned_eq,
              fastPathSkips_le := hI.fastPathSkips_le,
              verticesEmitted_le := hI.verticesEmitted_le }
        · intro w hw hwd hwno
          dsimp only at hwno ⊢
          rcases List.mem_append.mp hw with hwdone | hwz
          · rcases hF.done_covered w hwdone hwd hwno with ⟨h1, h2⟩
            refine ⟨fun hpw ↦ ⟨(h1 hpw).1, by simp⟩, fun hpw ↦ ?_⟩
            rcases h2 hpw with ⟨zs, hzs, hwzs⟩
            exact ⟨zs ++ [z], by simp [hzs], by simp [hwzs]⟩
          · rw [List.mem_singleton.mp hwz]
            exact ⟨fun h ↦ (hpz_q h).elim,
              fun _ ↦ ⟨(st.nextLevel.lookup q).getD [] ++ [z], by simp, by simp⟩⟩
    · have hrep_f : incShouldReparent lvl node q st z = false := Bool.eq_false_iff.mpr hrep
      have hstep_eq : incScanStep lvl node q st z = st :=
        incScanStep_of_not_reparent hskip_f hrep_f
      rw [hstep_eq]
      apply hcov_if_unchanged
      intro hz_dist hno_earlier
      exfalso
      have htrue := (incShouldReparent_spec hS₀ hlx hI hcur_le hiq_pos hq_pos hz_adj hnex
        hnode_prev_scanned hprev_excl).mpr ⟨hz_dist, hno_earlier⟩
      rw [hrep_f] at htrue
      cases htrue

/-- Scanning `A.adjSucc q` via `incScanSucc` preserves `IncBaseInv`, adds `q` to
`work.scannedVertices`, and increases `work.edgesScanned` by `(A.adjSucc q).length`. -/
theorem incScanSucc_preserves [DecidableEq V] {G : Digraph V} {r x y : V}
    {A : AdjLists (addEdge G x y)}
    {S₀ : BFSState V} {lx lvl start₀ end₀ curIdx : ℕ} {node q : V} {st : IncLoopState V}
    (hS₀ : ValidBFSState G r S₀) (hlx : S₀.level x = some lx)
    (hI : IncBaseInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx st)
    (hcur_le : curIdx ≤ end₀)
    (hiq_pos : end₀ + 1 < st.p)
    (hq_pos : st.bfs.bfsRevInt[st.p - 1]? = some q)
    (hq_sub : Relation.ReflTransGen st.bfs.treeDigraph.Adj y q)
    (hq_not_scan : q ∉ st.work.scannedVertices)
    (hnode_prev_scanned : ∀ pz, InMapBucket st.thisLevel node pz →
      InPrefix st.bfs (st.p - 1) pz → pz ∈ st.work.scannedVertices)
    (hprev_excl : ∀ u iu, iu < st.p - 1 → st.bfs.bfsRevInt[iu]? = some u →
      u ∉ st.work.scannedVertices → st.exclude u = false) :
    let st' := incScanSucc A.adjSucc lvl node q st
    st'.bfs = st.bfs ∧ st'.p = st.p ∧ st'.numDiscovered = st.numDiscovered ∧
    st'.thisLevel = st.thisLevel ∧
    st'.work.scannedVertices = st.work.scannedVertices ++ [q] ∧
    st'.work.parentsVisited = st.work.parentsVisited ∧
    st'.work.fastPathSkips = st.work.fastPathSkips ∧
    st'.work.verticesEmitted = st.work.verticesEmitted ∧
    (∀ q', (st'.nextLevel.lookup q').isSome → q' = q ∨ (st.nextLevel.lookup q').isSome) ∧
    (∀ w, dist (addEdge G x y) r w ≠ ((lvl + 1 : ℕ) : ℕ∞) → st'.monitor w = st.monitor w) ∧
    (∀ w, InPrefix st.bfs st.p w → st'.exclude w = st.exclude w) ∧
    IncBaseInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx st' := by
  have hfold : ∀ (doneZ remZ : List V) (st1 : IncLoopState V),
      (∀ z ∈ remZ, (addEdge G x y).Adj q z) →
      ScanFoldInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx q doneZ st st1 →
      ScanFoldInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx q (doneZ ++ remZ) st
        (remZ.foldl (incScanStep lvl node q) st1) := by
    intro doneZ remZ
    induction remZ generalizing doneZ with
    | nil => intro st1 _ hF; simpa using hF
    | cons z zs ih =>
      intro st1 hrem hF
      simp only [List.foldl_cons]
      have hstep := incScanSucc_step hS₀ hlx hF hcur_le
        (hF.p_eq.symm ▸ hiq_pos)
        (hF.bfs_eq.symm ▸ hF.p_eq.symm ▸ hq_pos) (hF.bfs_eq.symm ▸ hq_sub)
        (hF.work_eq.symm ▸ hq_not_scan)
        (by simpa [hF.thisLevel_eq, hF.bfs_eq, hF.p_eq, hF.work_eq] using hnode_prev_scanned)
        (fun u iu hiu hget hnot ↦ by
          have hpre0 : InPrefix st.bfs st.p u :=
            ⟨iu, by rw [← hF.p_eq]; omega, hF.bfs_eq ▸ hget⟩
          rw [hF.exclude_eq_pre u hpre0]
          exact hprev_excl u iu (by rw [← hF.p_eq]; omega) (hF.bfs_eq ▸ hget)
            (hF.work_eq ▸ hnot))
        (hrem z (by simp))
      simpa [List.append_assoc] using ih (doneZ ++ [z]) _ (fun w hw ↦ hrem w (by simp [hw])) hstep
  have hinit : ScanFoldInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx q [] st st :=
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ h ↦ Or.inr h, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hI,
      fun _ h ↦ by simp at h⟩
  have hres := hfold [] (A.adjSucc q) st (fun z hz ↦ (A.mem_succ_iff q z).mp hz) hinit
  simp only [List.nil_append] at hres
  set stMid := (A.adjSucc q).foldl (incScanStep lvl node q) st
  have hM := hres.base
  have hwork_eq : stMid.work = st.work := hres.work_eq
  have hst'_eq : incScanSucc A.adjSucc lvl node q st =
      { stMid with
        work :=
          { stMid.work with
            edgesScanned := stMid.work.edgesScanned + (A.adjSucc q).length,
            scannedVertices := stMid.work.scannedVertices ++ [q] } } := rfl
  rw [hst'_eq]
  refine ⟨hres.bfs_eq, hres.p_eq, hres.numDisc_eq, hres.thisLevel_eq,
    by simp [hwork_eq], by simp [hwork_eq], by simp [hwork_eq], by simp [hwork_eq],
    hres.nextLevel_keys_sub, hres.monitor_eq_ne, hres.exclude_eq_pre, ?_⟩
  refine
    { lvl_ge := hM.lvl_ge, range_valid := hM.range_valid, p_ge := hM.p_ge,
      p_le_revLen := hM.p_le_revLen, revLen_eq := hM.revLen_eq, numDisc_eq := hM.numDisc_eq,
      prefix_nodup := hM.prefix_nodup, revInt_zero := hM.revInt_zero,
      bfsInt_prefix := hM.bfsInt_prefix, prefix_dist_lt := hM.prefix_dist_lt,
      prefix_cur_lvl := hM.prefix_cur_lvl, level_prefix := hM.level_prefix,
      level_root := hM.level_root, pred_root := hM.pred_root,
      pred_prefix_spec := hM.pred_prefix_spec, pred_prefix_isSome := hM.pred_prefix_isSome,
      bfsLevel_len_ge := hM.bfsLevel_len_ge, bfsLevel_zero := hM.bfsLevel_zero,
      bfsLevel_strictMono := hM.bfsLevel_strictMono, bfsLevel_prev := hM.bfsLevel_prev,
      start₀_eq := hM.start₀_eq, level_block_prev := hM.level_block_prev,
      opt_parent_prefix := hM.opt_parent_prefix, parent_mono_prefix := hM.parent_mono_prefix,
      done_parents_complete := hM.done_parents_complete, succ_done := hM.succ_done,
      succ_after := hM.succ_after, unfin_level := hM.unfin_level,
      unfin_pred := hM.unfin_pred, unfin_bfsInt := hM.unfin_bfsInt,
      revInt_suffix := hM.revInt_suffix, thisLevel_dom_lvl := hM.thisLevel_dom_lvl,
      thisLevel_bucket_spec := fun u qs hqs ↦ by
        rcases hM.thisLevel_bucket_spec u qs hqs with ⟨hnd, hmem⟩
        refine ⟨hnd, fun a ha ↦ ?_⟩
        rcases hmem a ha with ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨h1, h2, h3, h4, h5, h6.elim Or.inl (fun h ↦ Or.inr (by simp [h]))⟩,
      thisLevel_complete := hM.thisLevel_complete,
      nextLevel_nonempty_iff := hM.nextLevel_nonempty_iff,
      nextLevel_has_dist_succ := hM.nextLevel_has_dist_succ,
      nextLevel_dom_cur := hM.nextLevel_dom_cur,
      nextLevel_bucket_spec := hM.nextLevel_bucket_spec,
      nextLevel_covered := fun q' iq' w hiq'_lo hiq'_lt hq'_get hq'_scan hq'_adj hwd hno ↦ by
        dsimp only at hiq'_lt hq'_get hq'_scan ⊢
        simp only [List.mem_append, List.mem_singleton] at hq'_scan
        rcases hq'_scan with hprev | rfl
        · exact hM.nextLevel_covered q' iq' w hiq'_lo hiq'_lt hq'_get hprev hq'_adj hwd hno
        · have hiq'_eq : iq' = stMid.p - 1 := hM.prefix_nodup iq' (stMid.p - 1) hiq'_lt
            (by rw [hres.p_eq]; omega)
            (hq'_get.trans (hres.bfs_eq.symm ▸ hres.p_eq.symm ▸ hq_pos).symm)
          subst hiq'_eq
          exact hres.done_covered w ((A.mem_succ_iff q' w).mpr hq'_adj) hwd hno,
      monitor_unfin_spec := fun w hw hmon ↦ by
        dsimp only at hw hmon ⊢
        rcases hM.monitor_unfin_spec w hw hmon with ⟨hex, hdisj⟩
        refine ⟨hex, ?_⟩
        rcases hdisj with ⟨hd, u, iu, h1, h2, h3, h4, h5, h6⟩ | h2
        · exact Or.inl ⟨hd, u, iu, h1, h2, h3, h4, h5, by simp [h6]⟩
        · exact Or.inr h2,
      monitor_rem_complete := fun u iu v h1 h2 h3 h4 h5 h6 h7 h8 ↦ by
        dsimp only at h3 h4 h6 ⊢
        simp only [List.mem_append, List.mem_singleton] at h4
        rcases h4 with hprev | rfl
        · exact hM.monitor_rem_complete u iu v h1 h2 h3 hprev h5 h6 h7 h8
        · exfalso
          have hu_eq := hM.prefix_nodup iu (stMid.p - 1) (by have := hM.p_ge; omega)
            (by rw [hres.p_eq]; omega)
            (h3.trans (hres.bfs_eq.symm ▸ hres.p_eq.symm ▸ hq_pos).symm)
          have := hres.p_eq
          omega,
      exclude_sound := hM.exclude_sound,
      unscanned_order := fun u iu hiu hget hnot hex ↦
        hM.unscanned_order u iu hiu hget (fun h ↦ hnot (by simp [h])) hex,
      scanned_nodup := List.nodup_append.mpr ⟨hM.scanned_nodup, List.nodup_singleton q,
        fun a ha b hb hab ↦ (hwork_eq.symm ▸ hq_not_scan)
          (by simpa [List.mem_singleton.mp hb, hab] using ha)⟩,
      scanned_in_prefix := fun w hw ↦ by
        dsimp only at hw ⊢
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hprev | rfl
        · exact hM.scanned_in_prefix w hprev
        · exact ⟨stMid.p - 1, by rw [hres.p_eq]; omega,
            hres.bfs_eq.symm ▸ hres.p_eq.symm ▸ hq_pos⟩,
      scanned_in_subtree := fun w hw ↦ by
        dsimp only at hw ⊢
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hprev | rfl
        · exact hM.scanned_in_subtree w hprev
        · exact hres.bfs_eq.symm ▸ hq_sub,
      edgesScanned_eq := by
        dsimp only
        simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        rw [hM.edgesScanned_eq],
      fastPathSkips_le := hM.fastPathSkips_le,
      verticesEmitted_le := hM.verticesEmitted_le }

end IncBaseInvariant

end Papers.arxiv_2604_12370
