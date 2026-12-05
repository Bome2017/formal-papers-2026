module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, John Iacono, Eva
   Rotenberg, Daniel Rutschmann, "Near-Optimal Working-Set Heaps and Dijkstra on Pointer
   Machines", arXiv:2604.24134, https://arxiv.org/abs/2604.24134. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24134.DijkstraRelax
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Universal Optimality of Pointer-Machine Dijkstra (Corollary 4)

Formalizes Corollary 4 (`cor:dijkstra`, `main.tex:263-269`) of arXiv:2604.24134:

> Fix any directed graph `G` with `n` vertices and `m` edges, with source vertex `s`. Denote for a
> fixed SSSP algorithm `𝒜` by `U(𝒜, G)` the maximum running time required by `𝒜` to sort all
> vertices by their distance from `s` over all positive edge-weightings of `G`, and let `𝒰` denote
> the minimum of `U(𝒜, G)` over all SSSP algorithms `𝒜`. Then Dijkstra's algorithm equipped with
> the pointer-machine working-set heap from Theorem 3 (`theorem_main`) achieves running time
> `O(α(n) · m + 𝒰)`.

Executes Dijkstra's algorithm on `(G, w)` step-by-step using `wsExec` / `wsImpl` and
`workingSet_zeroPotential_unified` (`WorkingSetHeap`), verifies exact shortest-path distances via
`Cslib.Algorithms.Dijkstra.Instance.Inv` and `ListInstance.relaxEdges_eq_relax` (`CslibFrontier`),
extracts the rooted discovery tree `T_disc`, and combines `TreeEntropy.sum_log_ageBound_le`,
`card_linearExt_le_realizable`, and `n_add_log_realizable_le_univOpt` (`DijkstraLowerBound`) to
establish `totalTime ≤ cDijkstra * (Nat.inverseAckermann G.n * G.m + univOpt G)` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2604_24134.cDijkstra`: explicit universal constant (`1689079`).

## Main results

* `Papers.arxiv_2604_24134.corollary_dijkstra`: **Corollary 4 (`cor:dijkstra`)**.
* `Papers.arxiv_2604_24134.dijkstraUniversal_nondegenerate_witness`: concrete 4-vertex,
  5-edge directed graph witness exercising `corollary_dijkstra` and `2 ≤ |RealizableOrder G|`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.Algorithms.Dijkstra TreeEntropy

private structure DijkstraState (G : DiGraphTop) (w : PosWeight G) where
  c : PMHeapState ℕ
  H : AbstractHeap ℕ
  S : Finset (Fin G.n)
  D : Fin G.n → ℕ∞
  handle : Fin G.n → Option ℕ
  settled : List (Fin G.n)
  discParent : Fin G.n → Option (Fin G.n)
  discStep : Fin G.n → ℕ
  pushBeforePop : List ℕ
  ages : List ℕ
  totalTime : ℕ
  edgeSteps : ℕ

private structure DijkstraInv (G : DiGraphTop) (w : PosWeight G)
    (st : DijkstraState G w) : Prop where
  trace : DijkstraTrace G w st.c st.S st.D st.settled st.totalTime
  rep : wsImpl.rep st.H st.c
  pushCount_eq : st.H.pushCount = st.H.nextHandle
  birth_eq : ∀ j ∈ st.H.live, st.H.birth j = j + 1
  dijk : (G.withWeights w).toInstance.Inv st.S st.D
  nodup : st.settled.Nodup
  settled_mem : ∀ v, v ∈ st.settled ↔ v ∈ st.S
  settled_mono : ∀ (i j : ℕ) (hi : i < st.settled.length) (hj : j < st.settled.length),
    i ≤ j → (G.withWeights w).dist G.source st.settled[i] ≤
      (G.withWeights w).dist G.source st.settled[j]
  settled_le_unsettled : ∀ a ∈ st.S, ∀ v ∉ st.S, st.D a ≤ st.D v
  settled_fin : ∀ a ∈ st.S, st.D a ≠ ⊤
  handle_isSome : ∀ v, (st.handle v).isSome ↔ st.D v ≠ ⊤
  handle_lt : ∀ v j, st.handle v = some j → j < st.H.nextHandle
  handle_inj : ∀ v₁ v₂ j, st.handle v₁ = some j → st.handle v₂ = some j → v₁ = v₂
  handle_surj : ∀ j, j < st.H.nextHandle → ∃ v, st.handle v = some j
  handle_live : ∀ v j, st.handle v = some j → (j ∈ st.H.live ↔ v ∉ st.S)
  handle_key : ∀ v j, st.handle v = some j → v ∉ st.S →
    ∃ d : ℕ, st.D v = d ∧ st.H.key j = some d
  source_handle : st.handle G.source = some 0
  source_first : ∀ hpos : 0 < st.settled.length, st.settled[0]'hpos = G.source
  disc_spec : ∀ v, st.D v ≠ ⊤ → v ≠ G.source →
    ∃ u, st.discParent v = some u ∧ v ∈ G.adj u ∧
      ∃ ht : st.discStep v < st.settled.length, st.settled[st.discStep v]'ht = u
  pushBefore_len : st.pushBeforePop.length = st.settled.length
  pushBefore_eq : ∀ (t : ℕ) (ht : t < st.settled.length),
    st.pushBeforePop[t]'(pushBefore_len.symm ▸ ht) =
      1 + (Finset.univ.filter fun v : Fin G.n =>
        st.D v ≠ ⊤ ∧ v ≠ G.source ∧ st.discStep v < t).card
  handle_ge_pushBefore : ∀ v j, st.handle v = some j → v ≠ G.source →
    ∃ ht : st.discStep v < st.pushBeforePop.length, st.pushBeforePop[st.discStep v]'ht ≤ j
  ages_len : st.ages.length = st.settled.length
  ages_pos : ∀ (t : ℕ) (ht : t < st.ages.length), 1 ≤ st.ages[t]'ht
  ages_bound : ∀ (t : ℕ) (ht : t < st.settled.length),
    (t = 0 → st.ages[t]'(ages_len.symm ▸ ht) = 1) ∧
    (t ≠ 0 →
      ∃ hdt : st.discStep (st.settled[t]'ht) < st.pushBeforePop.length,
        st.ages[t]'(ages_len.symm ▸ ht) ≤
          st.pushBeforePop[t]'(pushBefore_len.symm ▸ ht) -
            st.pushBeforePop[st.discStep (st.settled[t]'ht)]'hdt)
  edgeSteps_eq : st.edgeSteps = ∑ u ∈ st.S, (G.adj u).length
  pot_bound :
    st.totalTime + wsPotential st.H st.c ≤
      36 + st.H.nextHandle * (cWsReb + 477031) +
        st.edgeSteps * (86 * Nat.inverseAckermann G.n + 1002) +
        (st.ages.map fun a => 3880 * Nat.log 2 a + 4251).sum


private theorem dijkstra_init (G : DiGraphTop) (w : PosWeight G) :
    ∃ st : DijkstraState G w, DijkstraInv G w st := by
  classical
  obtain ⟨c0, t0, he0, ht0, hr0, hpot0⟩ := (theorem_main (α := ℕ)).1
  obtain ⟨h0, c1, t1, he1⟩ := wsImpl.total (.push 0) hr0 trivial
  obtain ⟨H1, ⟨rfl, hh0⟩, hr1, hpot1, _⟩ :=
    workingSet_zeroPotential_unified.step (o := .push 0) hr0 trivial he1
  have hh0' : h0 = (0 : ℕ) := hh0
  subst hh0'
  let D0 : Fin G.n → ℕ∞ := Function.update (fun _ => ⊤) G.source 0
  let handle0 : Fin G.n → Option ℕ := fun v => if v = G.source then some 0 else none
  refine ⟨⟨c1, AbstractHeap.empty.push 0, ∅, D0, handle0, [], fun _ => none, fun _ => 0,
    [], [], t0 + t1, 0⟩, ?_⟩
  refine
    { trace := DijkstraTrace.init he0 he1
      rep := hr1
      pushCount_eq := rfl
      birth_eq := fun j hj => by
        simp only [AbstractHeap.push_live, AbstractHeap.empty_live, AbstractHeap.empty_nextHandle,
          Finset.mem_insert, Finset.notMem_empty, or_false] at hj
        subst hj; simp
      dijk := Instance.Inv.init (G.withWeights w).toInstance
      nodup := List.nodup_nil
      settled_mem := fun v => by simp
      settled_mono := fun _ _ hi => by simp at hi
      settled_le_unsettled := fun _ ha => by simp at ha
      settled_fin := fun _ ha => by simp at ha
      handle_isSome := fun v => by
        by_cases hv : v = G.source
        · subst hv; simp [D0, handle0]
        · simp [D0, handle0, hv]
      handle_lt := fun v j h => by
        by_cases hv : v = G.source
        · simp only [handle0, hv, ↓reduceIte, Option.some.injEq] at h
          subst h; simp
        · simp [handle0, hv] at h
      handle_inj := fun v₁ v₂ j h1 h2 => by
        by_cases hv1 : v₁ = G.source <;> by_cases hv2 : v₂ = G.source
        · exact hv1.trans hv2.symm
        · simp [handle0, hv2] at h2
        · simp [handle0, hv1] at h1
        · simp [handle0, hv1] at h1
      handle_surj := fun j hj => by
        simp only [AbstractHeap.push_nextHandle, AbstractHeap.empty_nextHandle] at hj
        have hj0 : j = 0 := by omega
        subst hj0
        exact ⟨G.source, by simp [handle0]⟩
      handle_live := fun v j h => by
        by_cases hv : v = G.source
        · simp only [handle0, hv, ↓reduceIte, Option.some.injEq] at h
          subst h; simp
        · simp [handle0, hv] at h
      handle_key := fun v j h _ => by
        by_cases hv : v = G.source
        · simp only [handle0, hv, ↓reduceIte, Option.some.injEq] at h
          subst hv; subst h
          exact ⟨0, by simp [D0], by simp⟩
        · simp [handle0, hv] at h
      source_handle := by simp [handle0]
      source_first := fun hpos => by simp at hpos
      disc_spec := fun v hne hvs => by simp [D0, hvs] at hne
      pushBefore_len := rfl
      pushBefore_eq := fun _ ht => by simp at ht
      handle_ge_pushBefore := fun v j h hvs => by simp [handle0, hvs] at h
      ages_len := rfl
      ages_pos := fun _ ht => by simp at ht
      ages_bound := fun _ ht => by simp at ht
      edgeSteps_eq := by simp
      pot_bound := ?_ }
  have hnh0 : (AbstractHeap.empty.push (0 : ℕ)).nextHandle = 1 := rfl
  change t0 + t1 + wsPotential (AbstractHeap.empty.push 0) c1 ≤
    36 + (AbstractHeap.empty.push (0 : ℕ)).nextHandle * (cWsReb + 477031) +
      0 * (86 * Nat.inverseAckermann G.n + 1002) + 0
  rw [hnh0]
  have hchg : wsChargeUnified AbstractHeap.empty (.push (0 : ℕ)) (0 : ℕ) = cWsReb + 477031 :=
    wsChargeUnified_push AbstractHeap.empty 0 0
  rw [hchg] at hpot1
  simp only [id_eq, hpot0, add_zero] at hpot1
  linarith


/-- One outer iteration of Dijkstra's algorithm: pops the minimum live vertex `u` from `wsImpl`,
relaxes its outgoing adjacency list, and preserves `DijkstraInv` while incrementing `st.S.card`. -/
private theorem dijkstra_pop_step {G : DiGraphTop} {w : PosWeight G}
    {st : DijkstraState G w} (hinv : DijkstraInv G w st) (hlive : st.H.live.Nonempty) :
    ∃ st' : DijkstraState G w,
      DijkstraInv G w st' ∧ st'.S.card = st.S.card + 1 := by
  classical
  obtain ⟨popRes, c1, tPop, hePop⟩ := wsImpl.total .pop hinv.rep trivial
  obtain ⟨H1, hstepPop, hr1, hpotPop, _⟩ :=
    workingSet_zeroPotential_unified.step (o := .pop) hinv.rep trivial hePop
  cases popRes with
  | none =>
    exact absurd hstepPop.1 (Finset.nonempty_iff_ne_empty.mp hlive)
  | some p =>
    rcases p with ⟨j, du⟩
    obtain ⟨⟨hj_live, hj_key, hj_min⟩, rfl⟩ := hstepPop
    have hj_lt : j < st.H.nextHandle := st.H.live_lt j hj_live
    obtain ⟨u, hu_handle⟩ := hinv.handle_surj j hj_lt
    have hu_not_S : u ∉ st.S := (hinv.handle_live u j hu_handle).mp hj_live
    obtain ⟨du', hDu', hkey_u⟩ := hinv.handle_key u j hu_handle hu_not_S
    rw [hj_key] at hkey_u
    have hdu_eq : du = du' := Option.some.inj hkey_u
    subst hdu_eq
    have hu_min : ∀ v ∉ st.S, st.D u ≤ st.D v := by
      intro v hv
      cases hDv : st.D v with
      | top => exact le_top
      | coe dv =>
        have hvsome : (st.handle v).isSome :=
          (hinv.handle_isSome v).mpr (by rw [hDv]; exact ENat.natCast_ne_top dv)
        cases hvj : st.handle v with
        | none => simp [hvj] at hvsome
        | some jv =>
          have hjv_live : jv ∈ st.H.live := (hinv.handle_live v jv hvj).mpr hv
          obtain ⟨dv', hdv', hkey_v⟩ := hinv.handle_key v jv hvj hv
          rw [hDv] at hdv'
          have hdv_eq : dv = dv' := by exact_mod_cast hdv'
          subst hdv_eq
          have hle := hj_min jv hjv_live dv hkey_v
          rw [hDu']
          exact_mod_cast hle
    have hS_le_u : ∀ a ∈ insert u st.S, st.D a ≤ du := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | haS
      · exact le_of_eq hDu'
      · exact (hinv.settled_le_unsettled a haS u hu_not_S).trans (le_of_eq hDu')
    have hS_le_unS : ∀ a ∈ insert u st.S, ∀ v ∉ insert u st.S, st.D a ≤ st.D v := by
      intro a ha v hv
      have hv_not_S : v ∉ st.S := fun h => hv (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.mp ha with rfl | haS
      · exact hu_min v hv_not_S
      · exact hinv.settled_le_unsettled a haS v hv_not_S
    let pb' : List ℕ := st.pushBeforePop ++ [st.H.nextHandle]
    have hpb'_len : pb'.length = st.settled.length + 1 := by
      simp [pb', hinv.pushBefore_len]
    have ht0 : st.settled.length < pb'.length := by omega
    have hpb'_last : pb'[st.settled.length]'ht0 = st.H.nextHandle := by
      simp [pb', hinv.pushBefore_len]
    have hrem : ∀ e ∈ (G.withWeights w).adj u, e.1 ∈ G.adj u ∧ 0 < e.2 := by
      intro e he
      obtain ⟨i, hi_eq, hw_eq⟩ := mem_withWeights_adj_iff.mp he
      exact ⟨hi_eq ▸ List.getElem_mem i.isLt, hw_eq ▸ w.pos u i⟩
    have hH1_live : ∀ v jv, st.handle v = some jv →
        (jv ∈ (st.H.erase j).live ↔ v ∉ insert u st.S) := by
      intro v jv hvj
      simp only [AbstractHeap.erase_live, Finset.mem_erase, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨hne, hlv⟩
        exact ⟨fun huv => hne (Option.some.inj (hvj.symm.trans (huv ▸ hu_handle))),
          (hinv.handle_live v jv hvj).mp hlv⟩
      · rintro ⟨hvu, hvS⟩
        exact ⟨fun hjeq => hvu (hinv.handle_inj v u jv hvj (hjeq ▸ hu_handle)),
          (hinv.handle_live v jv hvj).mpr hvS⟩
    have hH1_key : ∀ v jv, st.handle v = some jv → v ∉ insert u st.S →
        ∃ d : ℕ, st.D v = d ∧ (st.H.erase j).key jv = some d := by
      intro v jv hvj hv_not
      have hvu : v ≠ u := fun h => hv_not (h ▸ Finset.mem_insert_self u st.S)
      have hvS : v ∉ st.S := fun h => hv_not (Finset.mem_insert_of_mem h)
      have hjne : jv ≠ j := fun h => hvu (hinv.handle_inj v u jv hvj (h ▸ hu_handle))
      obtain ⟨d, hd, hkey⟩ := hinv.handle_key v jv hvj hvS
      exact ⟨d, hd, by simp [hjne, hkey]⟩
    have hdisc_ext : ∀ v, st.D v ≠ ⊤ → v ≠ G.source →
        ∃ a, st.discParent v = some a ∧ v ∈ G.adj a ∧
          ∃ ht : st.discStep v < (st.settled ++ [u]).length,
            (st.settled ++ [u])[st.discStep v]'ht = a := by
      intro v hne hvs
      obtain ⟨a, haP, haE, ht, hget⟩ := hinv.disc_spec v hne hvs
      refine ⟨a, haP, haE, by simp; omega, ?_⟩
      rw [List.getElem_append_left ht]; exact hget
    have hge_pb_ext : ∀ v jv, st.handle v = some jv → v ≠ G.source →
        ∃ ht : st.discStep v < pb'.length, pb'[st.discStep v]'ht ≤ jv := by
      intro v jv hvj hvs
      obtain ⟨ht, hle⟩ := hinv.handle_ge_pushBefore v jv hvj hvs
      refine ⟨by simp [pb']; omega, ?_⟩
      rw [List.getElem_append_left ht]; exact hle
    have hlt_step_ext : ∀ v, st.D v ≠ ⊤ → v ≠ G.source → st.discStep v ≤ st.settled.length := by
      intro v hne hvs
      obtain ⟨_, _, _, ht, _⟩ := hinv.disc_spec v hne hvs
      omega
    obtain ⟨c2, H2, tRelax, D2, handle2, discP2, discS2, steps, hsteps_len, hsteps_head,
      hsteps_last, hsteps_rel, hrep2, hpc2, hb2, hD2_relax, hnh2, hS_le_unS2, h_isSome2, h_lt2,
      h_inj2, h_surj2, h_live2, h_key2, h_src2, h_disc2, h_ge_pb2, h_pres2, h_new2, hpotRelax⟩ :=
      dijkstra_relax_list ht0 ((G.withWeights w).adj u) hrem
        c1 (st.H.erase j) st.D st.handle st.discParent st.discStep hr1
        hinv.pushCount_eq (fun k hk => hinv.birth_eq k (Finset.mem_of_mem_erase hk))
        hDu' hS_le_u hS_le_unS (by rw [hpb'_last]; rfl)
        hinv.handle_isSome hinv.handle_lt hinv.handle_inj hinv.handle_surj
        hH1_live hH1_key hinv.source_handle hdisc_ext hge_pb_ext hlt_step_ext
    have hD2_eq_relax : D2 = (G.withWeights w).toInstance.relax st.D u := by
      ext v
      rw [hD2_relax v, ← hDu']
      exact ListInstance.relaxEdges_eq_relax (G.withWeights w) st.D u v
    have hdijk2 : (G.withWeights w).toInstance.Inv (insert u st.S) D2 := by
      rw [hD2_eq_relax]
      exact hinv.dijk.step (G.withWeights w).toInstance hu_not_S hu_min
        (by rw [hDu']; exact ENat.natCast_ne_top du)
    -- Exact age formula: `st.H.age j = st.H.nextHandle - j`.
    have hage_eq : st.H.age j = st.H.nextHandle - j := by
      rw [st.H.age_of_mem hj_live, hinv.pushCount_eq, hinv.birth_eq j hj_live]
      omega
    have hage_pos : 1 ≤ st.H.age j := st.H.age_pos hj_live
    have hage_bound_last :
        (st.settled.length = 0 → st.H.age j = 1) ∧
        (st.settled.length ≠ 0 →
          ∃ hdt : discS2 u < pb'.length,
            st.H.age j ≤ pb'[st.settled.length]'ht0 - pb'[discS2 u]'hdt) := by
      constructor
      · intro hlen0
        have hnh1 : st.H.nextHandle = 1 := by
          by_contra hne
          have h0lt : 0 < st.H.nextHandle := hinv.handle_lt G.source 0 hinv.source_handle
          have h1lt : 1 < st.H.nextHandle := by omega
          obtain ⟨v, hv⟩ := hinv.handle_surj 1 h1lt
          have hvs : v ≠ G.source := fun h => by
            rw [h, hinv.source_handle] at hv; cases hv
          have hv_fin : st.D v ≠ ⊤ := (hinv.handle_isSome v).mp (by simp [hv])
          obtain ⟨_, _, _, ht, _⟩ := hinv.disc_spec v hv_fin hvs
          omega
        omega
      · intro hlen_ne
        have hu_ne_src : u ≠ G.source := by
          intro hus
          have hpos : 0 < st.settled.length := by omega
          have hsrc_in : G.source ∈ st.S :=
            (hinv.settled_mem G.source).mp (hinv.source_first hpos ▸ List.getElem_mem hpos)
          exact hu_not_S (hus ▸ hsrc_in)
        have hDu_fin : st.D u ≠ ⊤ := by rw [hDu']; exact ENat.natCast_ne_top du
        have hds_eq : discS2 u = st.discStep u := (h_pres2 u hDu_fin).2
        obtain ⟨hdt, hle_j⟩ := hinv.handle_ge_pushBefore u j hu_handle hu_ne_src
        have hdt' : discS2 u < pb'.length := by
          rw [hds_eq]; simp only [pb', List.length_append, List.length_singleton]
          exact Nat.lt_succ_of_lt hdt
        refine ⟨hdt', ?_⟩
        rw [hpb'_last]
        have hget : pb'[discS2 u]'hdt' = st.pushBeforePop[st.discStep u]'hdt := by
          simp only [hds_eq, pb']
          exact List.getElem_append_left hdt
        rw [hget, hage_eq]
        exact Nat.sub_le_sub_left hle_j st.H.nextHandle
    have hu_if_empty : st.settled.length = 0 → u = G.source := by
      intro hlen0
      by_contra hne
      have hDu_fin : st.D u ≠ ⊤ := by rw [hDu']; exact ENat.natCast_ne_top du
      obtain ⟨_, _, _, ht, _⟩ := hinv.disc_spec u hDu_fin hne
      omega
    have hpb'_eq : ∀ (t : ℕ) (ht : t < (st.settled ++ [u]).length),
        pb'[t]'(by simpa only [pb', List.length_append, List.length_singleton,
          hinv.pushBefore_len] using ht) =
          1 + (Finset.univ.filter fun v : Fin G.n =>
            D2 v ≠ ⊤ ∧ v ≠ G.source ∧ discS2 v < t).card := by
      intro t ht
      simp only [List.length_append, List.length_singleton] at ht
      by_cases hlt_old : t < st.settled.length
      · have hfilt_eq :
            (Finset.univ.filter fun v : Fin G.n => D2 v ≠ ⊤ ∧ v ≠ G.source ∧ discS2 v < t) =
            (Finset.univ.filter fun v : Fin G.n =>
              st.D v ≠ ⊤ ∧ v ≠ G.source ∧ st.discStep v < t) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hvD2, hvs, hvstep⟩
            by_cases hvD : st.D v = ⊤
            · have := h_new2 v hvD hvD2; omega
            · have := (h_pres2 v hvD).2; exact ⟨hvD, hvs, this ▸ hvstep⟩
          · rintro ⟨hvD, hvs, hvstep⟩
            have ⟨hvD2, hds⟩ := h_pres2 v hvD
            exact ⟨hvD2, hvs, hds.symm ▸ hvstep⟩
        rw [hfilt_eq]
        have hlt_pb : t < st.pushBeforePop.length := hinv.pushBefore_len.symm ▸ hlt_old
        rw [List.getElem_append_left hlt_pb]
        exact hinv.pushBefore_eq t hlt_old
      · have hteq : t = st.settled.length := by omega
        subst hteq
        rw [hpb'_last]
        have hfilt_eq :
            (Finset.univ.filter fun v : Fin G.n =>
              D2 v ≠ ⊤ ∧ v ≠ G.source ∧ discS2 v < st.settled.length) =
            (Finset.univ.filter fun v : Fin G.n => st.D v ≠ ⊤).erase G.source := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          constructor
          · rintro ⟨hvD2, hvs, hvstep⟩
            refine ⟨hvs, ?_⟩
            intro hvtop
            have := h_new2 v hvtop hvD2; omega
          · rintro ⟨hvs, hvD⟩
            have ⟨hvD2, hds⟩ := h_pres2 v hvD
            obtain ⟨_, _, _, hlt_s, _⟩ := hinv.disc_spec v hvD hvs
            exact ⟨hvD2, hvs, hds.symm ▸ hlt_s⟩
        rw [hfilt_eq]
        have hcard_fin :
            (Finset.univ.filter fun v : Fin G.n => st.D v ≠ ⊤).card = st.H.nextHandle := by
          have hbij : Finset.card (Finset.univ.filter fun v : Fin G.n => st.D v ≠ ⊤) =
              (Finset.range st.H.nextHandle).card := by
            refine Finset.card_bij (fun v hv =>
              (st.handle v).get ((hinv.handle_isSome v).mpr (Finset.mem_filter.mp hv).2)) ?_ ?_ ?_
            · intro v hv
              rw [Finset.mem_range]
              have hsome := (hinv.handle_isSome v).mpr (Finset.mem_filter.mp hv).2
              exact hinv.handle_lt v _ (Option.some_get hsome).symm
            · intro v₁ hv₁ v₂ hv₂ hEq
              have hs1 := (hinv.handle_isSome v₁).mpr (Finset.mem_filter.mp hv₁).2
              have hs2 := (hinv.handle_isSome v₂).mpr (Finset.mem_filter.mp hv₂).2
              exact hinv.handle_inj v₁ v₂ _ (Option.some_get hs1).symm
                (hEq ▸ (Option.some_get hs2).symm)
            · intro jv hjv
              rw [Finset.mem_range] at hjv
              obtain ⟨v, hv⟩ := hinv.handle_surj jv hjv
              refine ⟨v, Finset.mem_filter.mpr
                ⟨Finset.mem_univ v, (hinv.handle_isSome v).mp (by simp [hv])⟩, by simp [hv]⟩
          simpa [Finset.card_range] using hbij
        have hsrc_mem : G.source ∈ Finset.univ.filter fun v : Fin G.n => st.D v ≠ ⊤ :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (hinv.handle_isSome G.source).mp (by simp [hinv.source_handle])⟩
        rw [Finset.card_erase_of_mem hsrc_mem, hcard_fin]
        have hpos : 0 < st.H.nextHandle := hinv.handle_lt G.source 0 hinv.source_handle
        omega
    have hadj_len : ((G.withWeights w).adj u).length = (G.adj u).length :=
      G.withWeights_adj_length w u
    have htrace2 : DijkstraTrace G w c2 (insert u st.S) D2 (st.settled ++ [u])
        (st.totalTime + tPop + tRelax) :=
      DijkstraTrace.popStep hinv.trace hePop
        ⟨steps, hadj_len ▸ hsteps_len, hsteps_head, hsteps_last,
          fun idx hidx => hsteps_rel idx (hadj_len.symm ▸ hidx)⟩
    refine ⟨⟨c2, H2, insert u st.S, D2, handle2, st.settled ++ [u], discP2, discS2, pb',
      st.ages ++ [st.H.age j], st.totalTime + tPop + tRelax, st.edgeSteps + (G.adj u).length⟩,
      ?_, Finset.card_insert_of_notMem hu_not_S⟩
    refine
      { trace := htrace2
        rep := hrep2
        pushCount_eq := hpc2
        birth_eq := hb2
        dijk := hdijk2
        nodup := List.nodup_append.mpr ⟨hinv.nodup, List.nodup_singleton u,
          fun a ha b hb hEq => by
            simp only [List.mem_singleton] at hb
            subst hb; subst hEq
            exact hu_not_S ((hinv.settled_mem a).mp ha)⟩
        settled_mem := fun v => by
          simp only [List.mem_append, List.mem_singleton, Finset.mem_insert, hinv.settled_mem]
          tauto
        settled_mono := fun i₁ i₂ hi₁ hi₂ hle => by
          simp only [List.length_append, List.length_singleton] at hi₁ hi₂
          by_cases h2lt : i₂ < st.settled.length
          · have h1lt : i₁ < st.settled.length := by omega
            rw [List.getElem_append_left h1lt, List.getElem_append_left h2lt]
            exact hinv.settled_mono i₁ i₂ h1lt h2lt hle
          · have hi2_eq : i₂ = st.settled.length := by omega
            subst hi2_eq
            have hget2 : (st.settled ++ [u])[st.settled.length]'(by simp) = u := by simp
            rw [hget2]
            by_cases h1lt : i₁ < st.settled.length
            · rw [List.getElem_append_left h1lt]
              have haS : st.settled[i₁]'h1lt ∈ st.S :=
                (hinv.settled_mem _).mp (List.getElem_mem h1lt)
              have hDa : st.D (st.settled[i₁]'h1lt) =
                  (G.withWeights w).dist G.source (st.settled[i₁]'h1lt) :=
                hinv.dijk.eq_of_mem _ haS
              have hDu_exact : D2 u = (G.withWeights w).dist G.source u :=
                hdijk2.eq_of_mem u (Finset.mem_insert_self u st.S)
              have hD2_u_eq : D2 u = st.D u := by
                rw [hD2_eq_relax]
                dsimp only [Instance.relax]
                cases hwt : (G.withWeights w).toInstance.weight u u with
                | none => rfl
                | some c =>
                  rw [hDu']
                  exact min_eq_left (by exact_mod_cast Nat.le_add_right du c)
              rw [← hDa, ← hDu_exact, hD2_u_eq]
              exact hinv.settled_le_unsettled _ haS u hu_not_S
            · have hi1_eq : i₁ = st.settled.length := by omega
              subst hi1_eq; rw [hget2]
        settled_le_unsettled := hS_le_unS2
        settled_fin := fun a ha => by
          rcases Finset.mem_insert.mp ha with rfl | haS
          · exact (h_pres2 a (by rw [hDu']; exact ENat.natCast_ne_top du)).1
          · exact (h_pres2 a (hinv.settled_fin a haS)).1
        handle_isSome := h_isSome2
        handle_lt := h_lt2
        handle_inj := h_inj2
        handle_surj := h_surj2
        handle_live := h_live2
        handle_key := h_key2
        source_handle := h_src2
        source_first := fun hpos => by
          by_cases h0 : 0 < st.settled.length
          · rw [List.getElem_append_left h0]; exact hinv.source_first h0
          · have hlen0 : st.settled.length = 0 := by omega
            have hnil : st.settled = [] := List.eq_nil_of_length_eq_zero hlen0
            simp only [hnil, List.nil_append, List.getElem_singleton]
            exact hu_if_empty hlen0
        disc_spec := h_disc2
        pushBefore_len := by simp [pb', hinv.pushBefore_len]
        pushBefore_eq := hpb'_eq
        handle_ge_pushBefore := h_ge_pb2
        ages_len := by simp [hinv.ages_len]
        ages_pos := fun t ht => by
          simp only [List.length_append, List.length_singleton] at ht
          by_cases hlt : t < st.ages.length
          · rw [List.getElem_append_left hlt]; exact hinv.ages_pos t hlt
          · have hteq : t = st.ages.length := by omega
            subst hteq; simp [hage_pos]
        ages_bound := fun t ht => by
          simp only [List.length_append, List.length_singleton] at ht
          by_cases hlt : t < st.settled.length
          · have hlt_a : t < st.ages.length := hinv.ages_len.symm ▸ hlt
            have hlt_p : t < st.pushBeforePop.length := hinv.pushBefore_len.symm ▸ hlt
            have hlt_a' : t < (st.ages ++ [st.H.age j]).length := by
              simp only [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hlt_a
            have hlt_s' : t < (st.settled ++ [u]).length := by
              simp only [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hlt
            have hlt_p' : t < pb'.length := by
              simp only [pb', List.length_append, List.length_singleton]
              exact Nat.lt_succ_of_lt hlt_p
            have hget_a : (st.ages ++ [st.H.age j])[t]'hlt_a' = st.ages[t]'hlt_a :=
              List.getElem_append_left hlt_a
            have hget_s : (st.settled ++ [u])[t]'hlt_s' = st.settled[t]'hlt :=
              List.getElem_append_left hlt
            have hget_p : pb'[t]'hlt_p' = st.pushBeforePop[t]'hlt_p :=
              List.getElem_append_left hlt_p
            have hprev_b := hinv.ages_bound t hlt
            refine ⟨fun ht0 => by rw [hget_a]; exact hprev_b.1 ht0, fun htne => ?_⟩
            obtain ⟨hdt, hle⟩ := hprev_b.2 htne
            have hvS : st.settled[t]'hlt ∈ st.S := (hinv.settled_mem _).mp (List.getElem_mem hlt)
            have hds_eq : discS2 (st.settled[t]'hlt) = st.discStep (st.settled[t]'hlt) :=
              (h_pres2 _ (hinv.settled_fin _ hvS)).2
            have hdt' : discS2 ((st.settled ++ [u])[t]'hlt_s') < pb'.length := by
              rw [hget_s, hds_eq]; simp only [pb', List.length_append, List.length_singleton]
              exact Nat.lt_succ_of_lt hdt
            refine ⟨hdt', ?_⟩
            rw [hget_a, hget_p]
            have hget_pd : pb'[discS2 ((st.settled ++ [u])[t]'hlt_s')]'hdt' =
                st.pushBeforePop[st.discStep (st.settled[t]'hlt)]'hdt := by
              simp only [hget_s, hds_eq, pb']
              exact List.getElem_append_left hdt
            rw [hget_pd]; exact hle
          · have hteq : t = st.settled.length := by omega
            subst hteq
            have hget_a : (st.ages ++ [st.H.age j])[st.settled.length]'(by simp [hinv.ages_len]) =
                st.H.age j := by simp [hinv.ages_len]
            have hget_s : (st.settled ++ [u])[st.settled.length]'(by simp) = u := by simp
            rw [hget_a, hget_s]
            exact hage_bound_last
        edgeSteps_eq := by
          dsimp only
          rw [Finset.sum_insert hu_not_S, ← hinv.edgeSteps_eq, add_comm]
        pot_bound := ?_ }
    have hpot_prev := hinv.pot_bound
    rw [wsChargeUnified_pop_some] at hpotPop
    simp only [id_eq] at hpotPop
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hpotRelax' :
        tRelax + wsPotential H2 c2 + st.H.nextHandle * (cWsReb + 477031) ≤
          wsPotential (st.H.erase j) c1 + H2.nextHandle * (cWsReb + 477031) +
            (G.adj u).length * (86 * Nat.inverseAckermann G.n + 1002) := by
      rw [← hadj_len]
      exact hpotRelax
    have hmul_e : (st.edgeSteps + (G.adj u).length) * (86 * Nat.inverseAckermann G.n + 1002) =
        st.edgeSteps * (86 * Nat.inverseAckermann G.n + 1002) +
          (G.adj u).length * (86 * Nat.inverseAckermann G.n + 1002) :=
      Nat.add_mul _ _ _
    linarith only [hpot_prev, hpotPop, hpotRelax', hmul_e]

private theorem dijkstra_run_to_end {G : DiGraphTop} {w : PosWeight G}
    (st : DijkstraState G w) (hinv : DijkstraInv G w st) :
    ∃ stEnd : DijkstraState G w, DijkstraInv G w stEnd ∧ stEnd.H.live = ∅ := by
  obtain ⟨fuel, hfuel⟩ : ∃ fuel, G.n - st.S.card = fuel := ⟨G.n - st.S.card, rfl⟩
  induction fuel generalizing st with
  | zero =>
    by_cases hne : st.H.live.Nonempty
    · obtain ⟨st', hinv', hcard'⟩ := dijkstra_pop_step hinv hne
      have hle : st'.S.card ≤ G.n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ st'.S
      omega
    · exact ⟨st, hinv, Finset.not_nonempty_iff_eq_empty.mp hne⟩
  | succ fuel ih =>
    by_cases hne : st.H.live.Nonempty
    · obtain ⟨st', hinv', hcard'⟩ := dijkstra_pop_step hinv hne
      have hle : st'.S.card ≤ G.n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ st'.S
      exact ih st' hinv' (by omega)
    · exact ⟨st, hinv, Finset.not_nonempty_iff_eq_empty.mp hne⟩

/-- Explicit universal constant for Corollary 4 (`cDijkstra = cWsReb + 489079 = 1689079`). -/
@[expose] def cDijkstra : ℕ := cWsReb + 489079

/-- **Corollary 4 (`cor:dijkstra`, `main.tex:263-269`)**:
Fix any directed graph topology `G` with `n` vertices, `m` edges, and source `s`. For every
positive edge-weighting `w` of `G`, Dijkstra's algorithm equipped with the pointer-machine
working-set heap from Theorem 3 (`theorem_main` / `wsExec`) sorts all vertices by their exact
shortest-path distance `(G.withWeights w).dist G.source ·` in running time
`≤ cDijkstra * (Nat.inverseAckermann G.n * G.m + univOpt G)`, i.e. `O(α(n) · m + 𝒰)`. -/
theorem corollary_dijkstra (G : DiGraphTop) (w : PosWeight G) :
    ∃ (ord : Fin G.n ≃ Fin G.n) (totalTime : ℕ),
      DijkstraExec G w ord totalTime ∧
      IsDistanceOrder G w ord ∧
      totalTime ≤ cDijkstra * (Nat.inverseAckermann G.n * G.m + univOpt G) := by
  classical
  obtain ⟨st0, hinv0⟩ := dijkstra_init G w
  obtain ⟨st, hinv, hempty⟩ := dijkstra_run_to_end st0 hinv0
  have hdone : ∀ v ∉ st.S, st.D v = ⊤ := by
    intro v hv
    by_contra hne
    have hsome := (hinv.handle_isSome v).mpr hne
    cases hvj : st.handle v with
    | none => simp [hvj] at hsome
    | some jv =>
      have hlive := (hinv.handle_live v jv hvj).mpr hv
      rw [hempty] at hlive
      exact Finset.notMem_empty jv hlive
  have hD_exact : ∀ v, st.D v = (G.withWeights w).dist G.source v :=
    hinv.dijk.eq_dist (G.withWeights w).toInstance hdone
  have hS_eq : st.S = reachableFinset G := by
    ext v
    rw [mem_reachableFinset_iff, ← dist_ne_top_iff_reachable G w v, ← hD_exact v]
    exact ⟨fun hvS => hinv.settled_fin v hvS,
      fun hne => by by_contra hv_not; exact hne (hdone v hv_not)⟩
  set R := reachableFinset G
  set k := R.card
  have hk : 0 < k := card_reachableFinset_pos G
  have hlen_eq : st.settled.length = k := by
    have htf : st.settled.toFinset = R := by
      ext v
      simp only [List.mem_toFinset, hinv.settled_mem]
      rw [hS_eq]
    rw [← List.toFinset_card_of_nodup hinv.nodup, htf]
  set U := (Finset.univ : Finset (Fin G.n)) \ R
  have hU_card : U.card = G.n - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hk_le_n : k ≤ G.n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ R
  let eU : Fin (G.n - k) ↪o Fin G.n := U.orderEmbOfFin hU_card
  let fOrd : Fin G.n → Fin G.n := fun i =>
    if hi : i.val < k then st.settled[i.val]'(hlen_eq.symm ▸ hi)
    else eU ⟨i.val - k, by omega⟩
  have hfOrd_inj : Function.Injective fOrd := by
    intro i j hij
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [fOrd, hi, hj, ↓reduceDIte] at hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hinv.nodup).mp hij)
    · simp only [fOrd, hi, hj, ↓reduceDIte] at hij
      have hm1 : st.settled[i.val]'(hlen_eq.symm ▸ hi) ∈ R := by
        rw [← hS_eq]; exact (hinv.settled_mem _).mp (List.getElem_mem _)
      have hm2 : eU ⟨j.val - k, by omega⟩ ∈ U := Finset.orderEmbOfFin_mem U hU_card _
      rw [hij] at hm1
      exact absurd hm1 (Finset.mem_sdiff.mp hm2).2
    · simp only [fOrd, hi, hj, ↓reduceDIte] at hij
      have hm1 : st.settled[j.val]'(hlen_eq.symm ▸ hj) ∈ R := by
        rw [← hS_eq]; exact (hinv.settled_mem _).mp (List.getElem_mem _)
      have hm2 : eU ⟨i.val - k, by omega⟩ ∈ U := Finset.orderEmbOfFin_mem U hU_card _
      rw [← hij] at hm1
      exact absurd hm1 (Finset.mem_sdiff.mp hm2).2
    · simp only [fOrd, hi, hj, ↓reduceDIte] at hij
      have hidx : i.val - k = j.val - k := by
        simpa using congrArg Fin.val (eU.injective hij)
      exact Fin.ext (by omega)
  have hfOrd_bij : Function.Bijective fOrd := by
    rw [Fintype.bijective_iff_injective_and_card]; exact ⟨hfOrd_inj, rfl⟩
  let ord : Fin G.n ≃ Fin G.n := Equiv.ofBijective fOrd hfOrd_bij
  have hord_valid : IsDistanceOrder G w ord := by
    intro i j hij
    change (G.withWeights w).dist G.source (fOrd i) ≤ (G.withWeights w).dist G.source (fOrd j)
    by_cases hj : j.val < k
    · have hi : i.val < k := lt_of_le_of_lt hij hj
      simp only [fOrd, hi, hj, ↓reduceDIte]
      exact hinv.settled_mono i.val j.val (hlen_eq.symm ▸ hi) (hlen_eq.symm ▸ hj) hij
    · simp only [fOrd, hj, ↓reduceDIte]
      have hnotR : eU ⟨j.val - k, by omega⟩ ∉ R :=
        (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem U hU_card _)).2
      have htop : (G.withWeights w).dist G.source (eU ⟨j.val - k, by omega⟩) = ⊤ := by
        rw [← hD_exact]; exact hdone _ (hS_eq.symm ▸ hnotR)
      rw [htop]
      exact le_top
  have hord_exec : DijkstraExec G w ord (st.totalTime + G.n) := by
    refine ⟨st.c, st.S, st.D, st.settled, st.totalTime, hinv.trace, hD_exact, ?_, rfl⟩
    intro i hi
    refine ⟨hi, ?_⟩
    change fOrd i = st.settled[i.val]'hi
    simp only [fOrd, hlen_eq ▸ hi, ↓reduceDIte]
  let popFun : Fin k → { v : Fin G.n // v ∈ R } := fun i =>
    ⟨st.settled[i.val]'(hlen_eq.symm ▸ i.isLt), by
      rw [← hS_eq]; exact (hinv.settled_mem _).mp (List.getElem_mem _)⟩
  have hpop_inj : Function.Injective popFun := by
    intro i j hij
    have hval := congrArg Subtype.val hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hinv.nodup).mp hval)
  have hpop_bij : Function.Bijective popFun := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hpop_inj, by simp [k]⟩
  let popOrder : Fin k ≃ { v : Fin G.n // v ∈ R } := Equiv.ofBijective popFun hpop_bij
  have hroot_eq : popOrder ⟨0, hk⟩ = ⟨G.source, mem_reachableFinset_source G⟩ := by
    apply Subtype.ext
    exact hinv.source_first (hlen_eq.symm ▸ hk)
  have hdisc_lt_idx : ∀ i : Fin k, i ≠ ⟨0, hk⟩ → st.discStep (popOrder i).1 < i.val := by
    intro i hi0
    have hage_b := (hinv.ages_bound i.val (hlen_eq.symm ▸ i.isLt)).2 (fun h => hi0 (Fin.ext h))
    obtain ⟨hdt, hage_le⟩ := hage_b
    have hage_pos := hinv.ages_pos i.val (hinv.ages_len.symm ▸ (hlen_eq.symm ▸ i.isLt))
    have hpb_lt :
        st.pushBeforePop[st.discStep (popOrder i).1]'hdt <
          st.pushBeforePop[i.val]'(hinv.pushBefore_len.symm ▸ (hlen_eq.symm ▸ i.isLt)) := by
      change st.pushBeforePop[st.discStep (st.settled[i.val]'(hlen_eq.symm ▸ i.isLt))]'hdt < _
      omega
    by_contra hge
    have hle : i.val ≤ st.discStep (popOrder i).1 := by omega
    have hdt_s : st.discStep (popOrder i).1 < st.settled.length := hinv.pushBefore_len ▸ hdt
    have hpb_i := hinv.pushBefore_eq i.val (hlen_eq.symm ▸ i.isLt)
    have hpb_d := hinv.pushBefore_eq (st.discStep (popOrder i).1) hdt_s
    have hsub :
        (Finset.univ.filter fun v : Fin G.n =>
          st.D v ≠ ⊤ ∧ v ≠ G.source ∧ st.discStep v < i.val) ⊆
        (Finset.univ.filter fun v : Fin G.n =>
          st.D v ≠ ⊤ ∧ v ≠ G.source ∧ st.discStep v < st.discStep (popOrder i).1) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, hx.2.1, lt_of_lt_of_le hx.2.2 hle⟩
    have hcard_le := Finset.card_le_card hsub
    omega
  let forest : ForestParent k :=
    { parent := fun i =>
        if hi : i = ⟨0, hk⟩ then none
        else some ⟨st.discStep (popOrder i).1, lt_trans (hdisc_lt_idx i hi) i.isLt⟩
      parent_lt := fun i u hiu => by
        by_cases hi : i = ⟨0, hk⟩
        · simp [hi] at hiu
        · simp only [hi, ↓reduceDIte, Option.some.injEq] at hiu
          rw [← hiu]
          exact hdisc_lt_idx i hi }
  let Tdisc : DiscoveryTree G :=
    { popOrder := popOrder
      root_eq := hroot_eq
      forest := forest
      parent_root := by simp [forest]
      parent_nonroot := fun i hi => by simp [forest, hi]
      edge_mem := fun i u hiu => by
        by_cases hi : i = ⟨0, hk⟩
        · simp [forest, hi] at hiu
        · simp only [forest, hi, ↓reduceDIte, Option.some.injEq] at hiu
          have hv_ne_src : (popOrder i).1 ≠ G.source := by
            intro hEq
            apply hi
            apply popOrder.injective
            exact Subtype.ext (hEq.trans (congrArg Subtype.val hroot_eq).symm)
          have hv_fin : st.D (popOrder i).1 ≠ ⊤ := hinv.settled_fin _ (hS_eq.symm ▸ (popOrder i).2)
          obtain ⟨a, _, hadj, ht, hget⟩ := hinv.disc_spec (popOrder i).1 hv_fin hv_ne_src
          have ha_eq : (popOrder u).1 = a := by
            rw [← hiu]
            exact hget
          rw [ha_eq]; exact hadj }
  let P : Fin k → ℕ := fun i =>
    st.pushBeforePop[i.val]'(hinv.pushBefore_len.symm ▸ (hlen_eq.symm ▸ i.isLt)) - 1
  have hP_card : ∀ i : Fin k,
      P i = (Finset.univ.filter fun v : Fin G.n =>
        st.D v ≠ ⊤ ∧ v ≠ G.source ∧ st.discStep v < i.val).card := by
    intro i
    simp only [P]
    rw [hinv.pushBefore_eq i.val (hlen_eq.symm ▸ i.isLt)]
    omega
  have hP0 : P ⟨0, hk⟩ = 0 := by rw [hP_card]; simp
  have hP_le : ∀ i : Fin k, P i ≤ k - 1 := by
    intro i
    rw [hP_card]
    have hsub :
        (Finset.univ.filter fun v : Fin G.n =>
          st.D v ≠ ⊤ ∧ v ≠ G.source ∧ st.discStep v < i.val) ⊆ R.erase G.source := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine Finset.mem_erase.mpr ⟨hv.2.1, ?_⟩
      rw [← hS_eq]
      by_contra hnotS
      exact hv.1 (hdone v hnotS)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (mem_reachableFinset_source G)] at hle
    exact hle
  have hP_lt : ∀ i u, forest.parent i = some u → P u < P i := by
    intro i u hiu
    have hu_lt : u.val < i.val := forest.parent_lt i u hiu
    have hi_ne : i ≠ ⟨0, hk⟩ := fun h => by subst h; simp [forest] at hiu
    have hu_eq : u.val = st.discStep (popOrder i).1 := by
      simp only [forest, hi_ne, ↓reduceDIte, Option.some.injEq] at hiu
      exact (congrArg Fin.val hiu).symm
    rw [hP_card u, hP_card i]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact ⟨hv.1, hv.2.1, lt_trans hv.2.2 hu_lt⟩
    · intro hEq
      have hv_ne_src : (popOrder i).1 ≠ G.source := by
        intro h
        apply hi_ne
        apply popOrder.injective
        exact Subtype.ext (h.trans (congrArg Subtype.val hroot_eq).symm)
      have hv_fin : st.D (popOrder i).1 ≠ ⊤ := hinv.settled_fin _ (hS_eq.symm ▸ (popOrder i).2)
      have hmem_i : (popOrder i).1 ∈ Finset.univ.filter fun v : Fin G.n =>
          st.D v ≠ ⊤ ∧ v ≠ G.source ∧ st.discStep v < i.val := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hv_fin, hv_ne_src, hu_eq ▸ hu_lt⟩
      rw [← hEq] at hmem_i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem_i
      omega
  let Gbound : Fin k → ℕ := fun i =>
    match forest.parent i with | none => 1 | some u => P i - P u
  have hentropy := sum_log_ageBound_le hk forest (by simp [forest])
    (fun i hi => by simp [forest, hi]) P hP0 hP_le hP_lt
  have hreal_le := card_linearExt_le_realizable Tdisc
  have hlog_real : Nat.log 2 (Fintype.card (LinearExt forest Finset.univ)) ≤
      Nat.log 2 (Fintype.card (RealizableOrder G)) := Nat.log_mono_right hreal_le
  have hage_le_G : ∀ i : Fin k,
      st.ages[i.val]'(hinv.ages_len.symm ▸ (hlen_eq.symm ▸ i.isLt)) ≤ Gbound i := by
    intro i
    by_cases hi : i = ⟨0, hk⟩
    · subst hi
      have h1 := (hinv.ages_bound 0 (hlen_eq.symm ▸ hk)).1 rfl
      simp [Gbound, forest, h1]
    · have hi_val : i.val ≠ 0 := fun h => hi (Fin.ext h)
      obtain ⟨hdt, hle⟩ := (hinv.ages_bound i.val (hlen_eq.symm ▸ i.isLt)).2 hi_val
      have hpu : forest.parent i =
          some ⟨st.discStep (popOrder i).1, lt_trans (hdisc_lt_idx i hi) i.isLt⟩ := by
        simp [forest, hi]
      simp only [Gbound, hpu, P]
      have hpb_ge1_i :
          1 ≤ st.pushBeforePop[i.val]'(hinv.pushBefore_len.symm ▸ (hlen_eq.symm ▸ i.isLt)) := by
        rw [hinv.pushBefore_eq i.val (hlen_eq.symm ▸ i.isLt)]; omega
      have hpb_ge1_d : 1 ≤ st.pushBeforePop[st.discStep (popOrder i).1]'hdt := by
        rw [hinv.pushBefore_eq _ (hinv.pushBefore_len ▸ hdt)]; omega
      have hget_eq : st.pushBeforePop[st.discStep (st.settled[i.val]'(hlen_eq.symm ▸ i.isLt))]'hdt =
          st.pushBeforePop[st.discStep (popOrder i).1]'hdt := rfl
      rw [hget_eq] at hle
      omega
  have hsum_ages_eq :
      (st.ages.map fun a => 3880 * Nat.log 2 a + 4251).sum =
        3880 * (∑ i : Fin k,
          Nat.log 2 (st.ages[i.val]'(hinv.ages_len.symm ▸ (hlen_eq.symm ▸ i.isLt)))) +
          4251 * k := by
    have hlist :
        (st.ages.map fun a => 3880 * Nat.log 2 a + 4251).sum =
          ∑ i : Fin st.ages.length, (3880 * Nat.log 2 st.ages[i] + 4251) := by
      have haux : ∀ l : List ℕ,
          (l.map fun a => 3880 * Nat.log 2 a + 4251).sum =
            ∑ i : Fin l.length, (3880 * Nat.log 2 l[i] + 4251) := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.map_cons, List.sum_cons]
          change (3880 * Nat.log 2 x + 4251) + (xs.map fun a => 3880 * Nat.log 2 a + 4251).sum =
            ∑ i : Fin (xs.length + 1), (3880 * Nat.log 2 (x :: xs)[i] + 4251)
          rw [Fin.sum_univ_succ, ih]
          rfl
      exact haux st.ages
    have hfin_eq :
        ∑ i : Fin st.ages.length, (3880 * Nat.log 2 st.ages[i] + 4251) =
          ∑ i : Fin k, (3880 *
            Nat.log 2 (st.ages[i.val]'(hinv.ages_len.symm ▸ (hlen_eq.symm ▸ i.isLt))) + 4251) :=
      Fintype.sum_equiv (finCongr (hinv.ages_len.trans hlen_eq)) _ _ fun _ => rfl
    rw [hlist, hfin_eq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm k 4251]
  have hsum_log_le :
      ∑ i : Fin k, Nat.log 2 (st.ages[i.val]'(hinv.ages_len.symm ▸ (hlen_eq.symm ▸ i.isLt))) ≤
        2 * G.n + Nat.log 2 (Fintype.card (RealizableOrder G)) := by
    calc ∑ i : Fin k, Nat.log 2 (st.ages[i.val]'(hinv.ages_len.symm ▸ (hlen_eq.symm ▸ i.isLt)))
        ≤ ∑ i : Fin k, Nat.log 2 (Gbound i) :=
          Finset.sum_le_sum fun i _ => Nat.log_mono_right (hage_le_G i)
      _ ≤ 2 * k + Nat.log 2 (Fintype.card (LinearExt forest Finset.univ)) := hentropy
      _ ≤ 2 * G.n + Nat.log 2 (Fintype.card (RealizableOrder G)) := by omega
  have hnh_le_n : st.H.nextHandle ≤ G.n := nextHandle_le_n hinv.handle_surj
  have hedge_le_m : st.edgeSteps ≤ G.m := by
    rw [hinv.edgeSteps_eq]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have huniv := n_add_log_realizable_le_univOpt G
  have hn_pos : 1 ≤ G.n := Nat.pos_of_ne_zero (Fin.pos G.source).ne'
  have hα_pos : 1 ≤ Nat.inverseAckermann G.n :=
    (by decide : 1 = Nat.inverseAckermann 0) ▸ Nat.inverseAckermann_mono (Nat.zero_le G.n)
  have hpot_final := hinv.pot_bound
  rw [hsum_ages_eq] at hpot_final
  refine ⟨ord, st.totalTime + G.n, hord_exec, hord_valid, ?_⟩
  have h1 : st.H.nextHandle * (cWsReb + 477031) ≤ G.n * (cWsReb + 477031) :=
    Nat.mul_le_mul_right _ hnh_le_n
  have h2 : st.edgeSteps * (86 * Nat.inverseAckermann G.n + 1002) ≤
      1088 * (Nat.inverseAckermann G.n * G.m) := by
    have ha : 86 * Nat.inverseAckermann G.n + 1002 ≤ 1088 * Nat.inverseAckermann G.n := by linarith
    calc st.edgeSteps * (86 * Nat.inverseAckermann G.n + 1002)
        ≤ G.m * (1088 * Nat.inverseAckermann G.n) := Nat.mul_le_mul hedge_le_m ha
      _ = 1088 * (Nat.inverseAckermann G.n * G.m) := by ring
  have h3 : cDijkstra * (Nat.inverseAckermann G.n * G.m + univOpt G) =
      cDijkstra * (Nat.inverseAckermann G.n * G.m) + cDijkstra * univOpt G := Nat.mul_add ..
  have h4 : 1088 * (Nat.inverseAckermann G.n * G.m) ≤
      cDijkstra * (Nat.inverseAckermann G.n * G.m) :=
    Nat.mul_le_mul_right _ (by decide)
  have h5 : G.n + 36 + G.n * (cWsReb + 477031) +
      3880 * (2 * G.n + Nat.log 2 (Fintype.card (RealizableOrder G))) + 4251 * k ≤
      cDijkstra * univOpt G := by
    have hmul_u : cDijkstra * (G.n + Nat.log 2 (Fintype.card (RealizableOrder G))) ≤
        cDijkstra * univOpt G := Nat.mul_le_mul_left _ huniv
    have hcWs : cWsReb ≤ 1200000 := cWsReb_le
    unfold cDijkstra at hmul_u ⊢
    nlinarith
  linarith

/-- Concrete 4-vertex, 5-edge directed DAG topology for the Corollary 4 witness. -/
@[expose] def witnessGraph : DiGraphTop where
  n := 4
  adj u :=
    match u.val with
    | 0 => [⟨1, by omega⟩, ⟨2, by omega⟩]
    | 1 => [⟨2, by omega⟩, ⟨3, by omega⟩]
    | 2 => [⟨3, by omega⟩]
    | _ => []
  source := ⟨0, by omega⟩

/-- Concrete positive edge-weighting `(1, 5, 2, 10, 1)` on `witnessGraph`. -/
@[expose] def witnessWeight : PosWeight witnessGraph where
  val u i :=
    match u.val, i.val with
    | 0, 0 => 1
    | 0, 1 => 5
    | 1, 0 => 2
    | 1, 1 => 10
    | 2, 0 => 1
    | _, _ => 1
  pos u i := by
    split <;> decide

/-- Concrete non-degenerate witness for Corollary 4 (`cor:dijkstra`): a 4-vertex, 5-edge directed
DAG (`0 → {1, 2}`, `1 → {2, 3}`, `2 → {3}`) with positive weights `(1, 5, 2, 10, 1)` where
shortest paths use two `DecreaseKey` relaxations (`dist = [0, 1, 3, 4]`), demonstrating both
`corollary_dijkstra` and `2 ≤ Fintype.card (RealizableOrder G)`. -/
theorem dijkstraUniversal_nondegenerate_witness :
    witnessGraph.m = 5 ∧
    2 ≤ Fintype.card (RealizableOrder witnessGraph) ∧
    ∃ (ord : Fin witnessGraph.n ≃ Fin witnessGraph.n) (totalTime : ℕ),
      DijkstraExec witnessGraph witnessWeight ord totalTime ∧
      IsDistanceOrder witnessGraph witnessWeight ord ∧
      totalTime ≤ cDijkstra * (Nat.inverseAckermann witnessGraph.n * witnessGraph.m +
        univOpt witnessGraph) := by
  have hm : witnessGraph.m = 5 := by decide
  have hall_reach : ∀ v : Fin 4, Reachable witnessGraph v := by
    intro v; fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (List.Mem.head _)
    · exact Relation.ReflTransGen.single (List.Mem.tail _ (List.Mem.head _))
    · exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (List.Mem.head _))
        (List.Mem.tail _ (List.Mem.head _))
  have hR_univ : reachableFinset witnessGraph = Finset.univ := by
    ext v; rw [mem_reachableFinset_iff]
    exact ⟨fun _ => Finset.mem_univ _, fun _ => hall_reach v⟩
  have hcard_R : (reachableFinset witnessGraph).card = 4 := by rw [hR_univ]; decide
  let F4 : ForestParent 4 :=
    { parent := fun i =>
        match i.val with
        | 0 => none | 1 => some 0 | 2 => some 0 | _ => some 1
      parent_lt := fun i u hiu => by
        fin_cases i <;> simp only [Option.some.injEq, reduceCtorEq] at hiu <;>
          subst hiu <;> decide }
  let to4 : Fin (reachableFinset witnessGraph).card ≃ Fin 4 := finCongr hcard_R
  let T : DiscoveryTree witnessGraph :=
    { popOrder := to4.trans
        ((Equiv.subtypeUnivEquiv fun v : Fin 4 => hR_univ.symm ▸ Finset.mem_univ v).symm)
      root_eq := by apply Subtype.ext; rfl
      forest :=
        { parent := fun i => (F4.parent (to4 i)).map to4.symm
          parent_lt := fun i u hiu => by
            cases hp : F4.parent (to4 i) with
            | none => simp [hp] at hiu
            | some p =>
              simp only [hp, Option.map_some, Option.some.injEq] at hiu
              have hlt := F4.parent_lt (to4 i) p hp
              have hu_eq : u.val = p.val := by rw [← hiu]; simp [to4]
              simpa [to4, hu_eq] using hlt }
      parent_root := by
        have h0 : to4 ⟨0, card_reachableFinset_pos witnessGraph⟩ = 0 := Fin.ext rfl
        simp [h0, F4]
      parent_nonroot := fun i hi => by
        have hne : to4 i ≠ 0 := fun h => hi (Fin.ext (by simpa [to4] using congrArg Fin.val h))
        have hsome : (F4.parent (to4 i)).isSome := by
          generalize hx : to4 i = x at hne ⊢
          fin_cases x <;> simp [F4] at hne ⊢
        simp [hsome]
      edge_mem := fun i u hiu => by
        cases hp : F4.parent (to4 i) with
        | none => simp [hp] at hiu
        | some p =>
          simp only [hp, Option.map_some, Option.some.injEq] at hiu
          have hu_eq : to4 u = p := by rw [← hiu, Equiv.apply_symm_apply]
          change (to4 i) ∈ witnessGraph.adj (to4 u)
          rw [hu_eq]
          generalize hx : to4 i = x at hp ⊢
          fin_cases x <;> simp only [F4, Option.some.injEq, reduceCtorEq] at hp <;>
            subst hp <;> (first | exact List.Mem.head _ | exact List.Mem.tail _ (List.Mem.head _)) }
  have h2_le_L4 : 2 ≤ Fintype.card (LinearExt F4 Finset.univ) := by
    let e1 : { v : Fin 4 // v ∈ (Finset.univ : Finset (Fin 4)) } ≃
        Fin (Finset.univ : Finset (Fin 4)).card :=
      (Equiv.subtypeUnivEquiv fun _ => Finset.mem_univ _).trans (finCongr (by decide))
    let e2 : { v : Fin 4 // v ∈ (Finset.univ : Finset (Fin 4)) } ≃
        Fin (Finset.univ : Finset (Fin 4)).card :=
      (Equiv.subtypeUnivEquiv fun _ => Finset.mem_univ _).trans
        ((Equiv.swap (1 : Fin 4) (2 : Fin 4)).trans (finCongr (by decide)))
    let L1 : LinearExt F4 Finset.univ :=
      ⟨e1, fun u v huv => by
        simp only [e1, Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply, finCongr_apply,
          Fin.val_cast]
        exact F4.parent_lt v.1 u.1 huv⟩
    let L2 : LinearExt F4 Finset.univ :=
      ⟨e2, fun u v huv => by
        rcases v with ⟨v, _⟩; rcases u with ⟨u, _⟩
        simp only [e2, Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply, finCongr_apply,
          Fin.val_cast]
        fin_cases v <;> simp only [F4, Option.some.injEq, reduceCtorEq] at huv <;>
          subst huv <;> decide⟩
    have hne : L1 ≠ L2 := by
      intro hEq
      have hv := congrArg (fun x : LinearExt F4 Finset.univ =>
        (x.1 ⟨1, Finset.mem_univ _⟩).val) hEq
      exact absurd hv (by decide)
    exact Fintype.one_lt_card_iff.mpr ⟨L1, L2, hne⟩
  let liftL : LinearExt F4 Finset.univ → LinearExt T.forest Finset.univ := fun ⟨π, hπ⟩ =>
    let eqv : { v : Fin (reachableFinset witnessGraph).card // v ∈ Finset.univ } ≃
        { v : Fin 4 // v ∈ (Finset.univ : Finset (Fin 4)) } :=
      (Equiv.subtypeUnivEquiv fun _ => Finset.mem_univ _).trans
        (to4.trans (Equiv.subtypeUnivEquiv fun _ => Finset.mem_univ _).symm)
    ⟨eqv.trans (π.trans (finCongr (by simp [hcard_R]))), fun u v huv => by
      cases hp : F4.parent (to4 v.1) with
      | none => simp [T, hp] at huv
      | some p =>
        simp only [T, hp, Option.map_some, Option.some.injEq] at huv
        have hu_eq : to4 u.1 = p := by rw [← huv, Equiv.apply_symm_apply]
        have hlt := hπ ⟨p, Finset.mem_univ _⟩ ⟨to4 v.1, Finset.mem_univ _⟩ hp
        simp only [eqv, Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply,
          Equiv.subtypeUnivEquiv_symm_apply, finCongr_apply, Fin.val_cast, hu_eq]
        exact hlt⟩
  have hlift_inj : Function.Injective liftL := by
    intro ⟨π₁, h₁⟩ ⟨π₂, h₂⟩ hEq
    apply Subtype.ext; ext ⟨x, hx⟩
    have hv := congrArg (fun e : LinearExt T.forest Finset.univ =>
      (e.1 ⟨to4.symm x, Finset.mem_univ _⟩).val) hEq
    simp only [liftL, Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply,
      Equiv.subtypeUnivEquiv_symm_apply, Equiv.apply_symm_apply, finCongr_apply, Fin.val_cast] at hv
    exact hv
  have h2_le_LT : 2 ≤ Fintype.card (LinearExt T.forest Finset.univ) :=
    le_trans h2_le_L4 (Fintype.card_le_of_injective liftL hlift_inj)
  exact ⟨hm, le_trans h2_le_LT (card_linearExt_le_realizable T),
    corollary_dijkstra witnessGraph witnessWeight⟩

end Papers.arxiv_2604_24134
