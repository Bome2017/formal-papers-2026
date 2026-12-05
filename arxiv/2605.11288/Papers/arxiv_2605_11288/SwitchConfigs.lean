module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, António Girão,
   Bertille Granet, Gal Kronenberg, "On $2$-factors of Hamiltonian graphs", arXiv:2605.11288,
   https://arxiv.org/abs/2605.11288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11288.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cyclic Component Parameterization and $C_4$-Switch Infrastructure

Reusable graph-reconfiguration machinery for Section 5.3 (`sec:switches`, Lemma 11 `lm:switch`)
of Alberto Espuny Díaz, António Girão, Bertille Granet, and Gal Kronenberg,
*"On $2$-factors of Hamiltonian graphs"* (`arXiv:2605.11288`), inside
`namespace Papers.arxiv_2605_11288` under standard Lean axioms:

1. **Cyclic list graphs (`cycleListGraph`)**: builds the cycle graph on a list `L : List V` and
   establishes its subgraph inclusion (`cycleListGraph_le`), vertex degrees (`2` on `L`, `0` off
   `L`), component connectivity on `{v | v ∈ L}`, and exact edge set.
2. **Component parameterization & replacement**: parameterizes any connected component `K` of a
   finite $2$-regular graph via `cycleGraph L ≃g K.toSimpleGraph` (`L ≥ 3`) and replaces one or
   two components by vertex-disjoint `cycleListGraph`s while tracking `IsTwoFactor`,
   `cycleCount`, and `symmDiff` bounds.
3. **Index segments and switch bridges**: forward/backward index lists (`fwdIdx`, `bwdIdx`),
   consecutiveness predicates (`ConsecRel`, `Consec`), index/nodup helpers
   (`fin_mk_succ_mod_eq`, `fin_mk_last_mod_eq`, `two_fin_nodup_of_append`), and one- and
   two-cycle replacement bridges (`switch_one_cycle_bridge`, `switch_two_cycles_bridge`). The
   four concrete $C_4$-switch configurations live in `Papers/arxiv_2605_11288/SwitchCases.lean`.

## Main declarations

- `Papers.arxiv_2605_11288.cycleListGraph`
- `Papers.arxiv_2605_11288.exists_cycleGraph_iso_of_isRegularOfDegree_two`
- `Papers.arxiv_2605_11288.fwdIdx`, `Papers.arxiv_2605_11288.bwdIdx`
- `Papers.arxiv_2605_11288.ConsecRel`, `Papers.arxiv_2605_11288.Consec`
- `Papers.arxiv_2605_11288.switch_one_cycle_bridge`
- `Papers.arxiv_2605_11288.switch_two_cycles_bridge`

## Source correspondence

- `main.tex` (`arXiv:2605.11288`):
  - Section 5.3, Lemma 11 (`lm:switch`, `main.tex:1058-1075, 1347-1356`) and Figure `fig:three`.
-/

public section

namespace Papers.arxiv_2605_11288

open Set SimpleGraph

/-! ### Section 1: Cyclic List Graphs -/

section CycleListGraph

variable {V : Type*}

private def succFin {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩

private lemma succFin_eq_add_one {n : ℕ} [NeZero n] (hn : 0 < n) (i : Fin n) :
    succFin hn i = i + 1 := by
  ext
  rcases n with _ | _ | m
  · exact (Nat.lt_irrefl 0 hn).elim
  · simp [succFin]
  · simp [succFin, Fin.val_add, Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]

private lemma succFin_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    succFin (by omega) i ≠ i := by
  have : NeZero n := ⟨by omega⟩
  rw [succFin_eq_add_one]
  intro h
  have h1 : (1 : Fin n) = 0 := by
    calc (1 : Fin n) = (i + 1) - i := by abel
      _ = i - i := by rw [h]
      _ = 0 := sub_self _
  have hv := congrArg Fin.val h1
  simp only [Fin.val_one' (n := n), Fin.val_zero] at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma cycleGraph_adj_succFin {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).Adj i (succFin (by omega) i) := by
  have : NeZero n := ⟨by omega⟩
  rw [succFin_eq_add_one]
  exact TauCeti.cycleGraph_adj_add_one hn i

/-- Cycle graph on the vertices of `L : List V`, joining consecutive elements (and last to first)
whenever their endpoints are distinct. -/
def cycleListGraph (L : List V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ i j : Fin L.length,
    (cycleGraph L.length).Adj i j ∧ L[i] = u ∧ L[j] = v
  symm := ⟨fun _ _ ⟨hne, i, j, hij, hi, hj⟩ ↦ ⟨hne.symm, j, i, hij.symm, hj, hi⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem cycleListGraph_def (L : List V) :
    cycleListGraph L =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ i j : Fin L.length,
          (cycleGraph L.length).Adj i j ∧ L[i] = u ∧ L[j] = v
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Exists.elim h.2 fun i hi ↦
          Exists.elim hi fun j hj ↦ ⟨j, i, hj.1.symm, hj.2.2, hj.2.1⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  ext u v
  rfl

@[simp]
theorem cycleListGraph_adj_iff {L : List V} {u v : V} :
    (cycleListGraph L).Adj u v ↔
      u ≠ v ∧ ∃ i j : Fin L.length, (cycleGraph L.length).Adj i j ∧ L[i] = u ∧ L[j] = v :=
  Iff.rfl

private lemma nodup_getElem_inj {L : List V} (hnd : L.Nodup) {i j : Fin L.length}
    (h : L[i] = L[j]) : i = j :=
  (List.nodup_iff_injective_getElem.mp hnd) h

theorem cycleListGraph_adj_iff_of_nodup {L : List V} (hlen : 3 ≤ L.length) (hnd : L.Nodup)
    {u v : V} :
    (cycleListGraph L).Adj u v ↔
      ∃ i : Fin L.length,
        s(u, v) = s(L[i], L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
  have : NeZero L.length := ⟨by omega⟩
  rw [cycleListGraph_adj_iff]
  constructor
  · rintro ⟨_, i, j, hij, rfl, rfl⟩
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
    · refine ⟨i, ?_⟩
      rw [(succFin_eq_add_one (by omega) i).symm]
      rfl
    · refine ⟨j, ?_⟩
      rw [Sym2.eq_swap, (succFin_eq_add_one (by omega) j).symm]
      rfl
  · rintro ⟨i, heq⟩
    have hne_idx : i ≠ succFin (by omega) i := (succFin_ne_self hlen i).symm
    have hne_val : L[i] ≠ L[succFin (by omega) i] := fun h ↦ hne_idx (nodup_getElem_inj hnd h)
    change s(u, v) = s(L[i], L[succFin (by omega) i]) at heq
    have hne_uv : u ≠ v := by
      rintro rfl
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne_val (h1.symm.trans h2)
      · exact hne_val (h2.symm.trans h1)
    refine ⟨hne_uv, ?_⟩
    have hadj : (cycleGraph L.length).Adj i (succFin (by omega) i) :=
      cycleGraph_adj_succFin hlen i
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i, succFin (by omega) i, hadj, rfl, rfl⟩
    · exact ⟨succFin (by omega) i, i, hadj.symm, rfl, rfl⟩

theorem cycleListGraph_le {G : SimpleGraph V} {L : List V} (hlen : 3 ≤ L.length)
    (hadj : ∀ i : Fin L.length,
      G.Adj L[i] (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)))) :
    cycleListGraph L ≤ G := by
  have : NeZero L.length := ⟨by omega⟩
  intro u v huv
  rcases cycleListGraph_adj_iff.mp huv with ⟨_, i, j, hij, rfl, rfl⟩
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
  · have := hadj i
    rwa [← succFin_eq_add_one (by omega) i]
  · have := (hadj j).symm
    rwa [← succFin_eq_add_one (by omega) j]

theorem cycleListGraph_edgeSet {L : List V} (hlen : 3 ≤ L.length) (hnd : L.Nodup) :
    (cycleListGraph L).edgeSet =
      {e : Sym2 V | ∃ i : Fin L.length,
        e = s(L[i], L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)))} := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  exact cycleListGraph_adj_iff_of_nodup hlen hnd

theorem cycleListGraph_neighborSet_of_notMem {L : List V} {v : V} (hv : v ∉ L) :
    (cycleListGraph L).neighborSet v = ∅ := by
  ext w
  simp only [mem_neighborSet, cycleListGraph_adj_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro _ ⟨i, _, _, rfl, _⟩
  exact hv (List.getElem_mem ..)

theorem cycleListGraph_degree_of_notMem [Fintype V] (L : List V) {v : V} (hv : v ∉ L)
    [DecidableRel (cycleListGraph L).Adj] :
    (cycleListGraph L).degree v = 0 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  simp [cycleListGraph_neighborSet_of_notMem hv]

theorem cycleListGraph_degree_of_mem [Fintype V] {L : List V} (hlen : 3 ≤ L.length)
    (hnd : L.Nodup) [DecidableRel (cycleListGraph L).Adj] {v : V} (hv : v ∈ L) :
    (cycleListGraph L).degree v = 2 := by
  classical
  have : NeZero L.length := ⟨by omega⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
  let i : Fin L.length := ⟨k, hk⟩
  have hnb : (cycleListGraph L).neighborFinset L[i] = {L[i - 1], L[i + 1]} := by
    ext w
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, cycleListGraph_adj_iff]
    constructor
    · rintro ⟨_, a, b, hab, ha, rfl⟩
      obtain rfl : a = i := nodup_getElem_inj hnd ha
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with rfl | hba
      · exact .inr rfl
      · left; exact congrArg (fun p : Fin L.length ↦ L[p]) (eq_sub_of_add_eq hba.symm)
    · rintro (rfl | rfl)
      · have hne : i ≠ i - 1 := by
          intro h
          have h1 : (1 : Fin L.length) = 0 := by
            calc (1 : Fin L.length) = i - (i - 1) := by abel
              _ = i - i := by rw [← h]
              _ = 0 := sub_self _
          have hv := congrArg Fin.val h1
          simp only [Fin.val_one' (n := L.length), Fin.val_zero] at hv
          rw [Nat.mod_eq_of_lt (by omega)] at hv
          omega
        refine ⟨fun h ↦ hne (nodup_getElem_inj hnd h), i, i - 1, ?_, rfl, rfl⟩
        have hadj := (TauCeti.cycleGraph_adj_add_one hlen (i - 1)).symm
        rwa [sub_add_cancel] at hadj
      · have hne : i ≠ i + 1 := by
          rw [← succFin_eq_add_one (by omega) i]
          exact (succFin_ne_self hlen i).symm
        refine ⟨fun h ↦ hne (nodup_getElem_inj hnd h), i, i + 1,
          TauCeti.cycleGraph_adj_add_one hlen i, rfl, rfl⟩
  have hpair_ne : L[i - 1] ≠ L[i + 1] := by
    intro h
    have heq := nodup_getElem_inj hnd h
    have h2 : (1 : Fin L.length) + 1 = 0 := by
      calc (1 : Fin L.length) + 1 = (i + 1) - (i - 1) := by abel
        _ = (i + 1) - (i + 1) := by rw [← heq]
        _ = 0 := sub_self _
    have hv := congrArg Fin.val h2
    have h1val : (1 : Fin L.length).val = 1 := by
      rw [Fin.val_one' (n := L.length), Nat.mod_eq_of_lt (by omega)]
    rw [Fin.val_add, h1val, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  rw [show (cycleListGraph L).degree L[k] = ((cycleListGraph L).neighborFinset L[i]).card from rfl,
    hnb, Finset.card_pair hpair_ne]

theorem cycleListGraph_reachable_of_mem {L : List V} (_hlen : 3 ≤ L.length) (hnd : L.Nodup)
    {u v : V} (hu : u ∈ L) (hv : v ∈ L) : (cycleListGraph L).Reachable u v := by
  obtain ⟨ku, hku, rfl⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨kv, hkv, rfl⟩ := List.mem_iff_getElem.mp hv
  let f : cycleGraph L.length →g cycleListGraph L :=
    { toFun := fun i ↦ L[i]
      map_rel' := fun hij ↦ ⟨fun h ↦ hij.ne (nodup_getElem_inj hnd h), _, _, hij, rfl, rfl⟩ }
  exact ((preconnected_cycleGraph : (cycleGraph L.length).Preconnected)
    ⟨ku, hku⟩ ⟨kv, hkv⟩).map f

theorem eq_of_cycleListGraph_reachable_of_notMem {L : List V} {u v : V} (hu : u ∉ L)
    (hreach : (cycleListGraph L).Reachable u v) : v = u := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => rfl
  | @cons a b _ hadj _ =>
    exfalso
    have hnb := cycleListGraph_neighborSet_of_notMem hu
    have : b ∈ (cycleListGraph L).neighborSet a := hadj
    rw [hnb] at this
    exact this

end CycleListGraph

/-! ### Section 2: Cyclic Component Parameterization & Replacement -/

section ComponentReplacement

variable {V : Type*}

/-- Every connected component `K` of a finite $2$-regular graph has size `L ≥ 3` and is
isomorphic to `cycleGraph L`. -/
theorem exists_cycleGraph_iso_of_isRegularOfDegree_two [Finite V]
    {F : SimpleGraph V} [F.LocallyFinite] (hreg : F.IsRegularOfDegree 2)
    (K : F.ConnectedComponent) :
    3 ≤ Nat.card K.supp ∧ Nonempty (cycleGraph (Nat.card K.supp) ≃g K.toSimpleGraph) := by
  have h := connectedComponent_iso_cycleGraph_of_isRegularOfDegree_two hreg K
  exact ⟨h.1, let ⟨e⟩ := h.2; ⟨e.symm⟩⟩

theorem cycleParam_injective_of_iso {F : SimpleGraph V} {K : F.ConnectedComponent} {L : ℕ}
    (e : cycleGraph L ≃g K.toSimpleGraph) :
    Function.Injective (fun t : Fin L ↦ (e t).1) :=
  Subtype.val_injective.comp e.injective

theorem cycleParam_range_of_iso {F : SimpleGraph V} {K : F.ConnectedComponent} {L : ℕ}
    (e : cycleGraph L ≃g K.toSimpleGraph) :
    Set.range (fun t : Fin L ↦ (e t).1) = K.supp := by
  ext v
  simp only [Set.mem_range]
  constructor
  · rintro ⟨t, rfl⟩; exact (e t).2
  · intro hv; exact ⟨e.symm ⟨v, hv⟩, congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)⟩

theorem cycleParam_adj_succ_of_iso {F : SimpleGraph V} {K : F.ConnectedComponent} {L : ℕ}
    (hL : 3 ≤ L) (e : cycleGraph L ≃g K.toSimpleGraph) (t : Fin L) :
    F.Adj (e t).1 (e ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩).1 :=
  e.map_rel_iff.mpr (cycleGraph_adj_succFin hL t)

theorem mem_edgeSet_component_iff_exists_cycleEdge {F : SimpleGraph V}
    {K : F.ConnectedComponent} {L : ℕ} (hL : 3 ≤ L) {x : Fin L → V}
    (hx_range : Set.range x = K.supp)
    (hx_adj : ∀ t : Fin L, F.Adj (x t) (x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (hreg : ∀ t : Fin L, (∀ w, F.Adj (x t) w →
      w = x ⟨(t.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩ ∨
      w = x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    {e : Sym2 V} :
    (e ∈ F.edgeSet ∧ ∀ v ∈ e, v ∈ K.supp) ↔
      ∃ t : Fin L, e = s(x t, x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
  induction e using Sym2.ind with | _ u v =>
  constructor
  · rintro ⟨huv, hK⟩
    have hu : u ∈ K.supp := hK u (Sym2.mem_mk_left u v)
    rw [← hx_range] at hu
    rcases hu with ⟨t, rfl⟩
    rcases hreg t v huv with rfl | rfl
    · let t' : Fin L := ⟨(t.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩
      refine ⟨t', ?_⟩
      have hsucc : (t'.1 + 1) % L = t.1 := by
        dsimp [t']
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rcases Nat.eq_zero_or_pos t.1 with ht0 | _
        · have h1 : 0 + L - 1 + 1 = L := by omega
          rw [ht0, h1, Nat.mod_self]
        · have h1 : t.1 + L - 1 + 1 = L + t.1 := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt t.2]
      have ht' : (⟨(t'.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = t := Fin.ext hsucc
      rw [Sym2.eq_swap, ht']
    · exact ⟨t, rfl⟩
  · rintro ⟨t, heq⟩
    rw [heq]
    refine ⟨hx_adj t, fun w hw ↦ ?_⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> rw [← hx_range] <;> exact ⟨_, rfl⟩

theorem adj_of_cycleParam {F : SimpleGraph V} [F.LocallyFinite]
    (hreg : F.IsRegularOfDegree 2) {L : ℕ} (hL : 3 ≤ L) {x : Fin L → V}
    (hx_inj : Function.Injective x)
    (hx_adj : ∀ t : Fin L, F.Adj (x t) (x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (t : Fin L) (w : V) (hw : F.Adj (x t) w) :
    w = x ⟨(t.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩ ∨
    w = x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
  classical
  let tPrev : Fin L := ⟨(t.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩
  let tNext : Fin L := ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  have hprev_succ : (tPrev.1 + 1) % L = t.1 := by
    dsimp [tPrev]
    rcases Nat.eq_zero_or_pos t.1 with ht0 | _
    · rw [ht0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
      have : L - 1 + 1 = L := by omega
      rw [this, Nat.mod_self]
    · have h1 : t.1 + L - 1 = L + (t.1 - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : t.1 - 1 < L)]
      have : t.1 - 1 + 1 = t.1 := by omega
      rw [this, Nat.mod_eq_of_lt t.2]
  have hadj_prev : F.Adj (x t) (x tPrev) := by
    have h0 := (hx_adj tPrev).symm
    rwa [show (⟨(tPrev.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = t from
      Fin.ext hprev_succ] at h0
  have hadj_next : F.Adj (x t) (x tNext) := hx_adj t
  have hne : x tPrev ≠ x tNext := by
    intro heq
    have hval := congrArg Fin.val (hx_inj heq)
    dsimp [tPrev, tNext] at hval
    rcases Nat.eq_zero_or_pos t.1 with ht0 | _
    · rw [ht0] at hval
      simp [Nat.mod_eq_of_lt (by omega : L - 1 < L),
        Nat.mod_eq_of_lt (by omega : 1 < L)] at hval
      omega
    · have h1 : t.1 + L - 1 = L + (t.1 - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : t.1 - 1 < L)] at hval
      rcases lt_or_ge (t.1 + 1) L with hlt | _
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have htL : t.1 = L - 1 := by omega
        rw [htL] at hval
        have : L - 1 + 1 = L := by omega
        rw [this, Nat.mod_self] at hval
        omega
  have hsub : {x tPrev, x tNext} ⊆ F.neighborFinset (x t) := by
    intro y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [F.mem_neighborFinset]
    rcases hy with rfl | rfl <;> assumption
  have hcard : ({x tPrev, x tNext} : Finset V).card = (F.neighborFinset (x t)).card := by
    rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree, hreg (x t)]
  have heq_set : ({x tPrev, x tNext} : Finset V) = F.neighborFinset (x t) :=
    Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hwmem : w ∈ ({x tPrev, x tNext} : Finset V) := by
    rw [heq_set, F.mem_neighborFinset]; exact hw
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hwmem

private def replaceGraph (C₁ : SimpleGraph V) (S : Set V) {m : ℕ}
    (L_fn : Fin m → List V) : SimpleGraph V where
  Adj u v := (u ∉ S ∧ v ∉ S ∧ C₁.Adj u v) ∨ ∃ r : Fin m, (cycleListGraph (L_fn r)).Adj u v
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, hv, hadj⟩ | ⟨r, hadj⟩
    · exact .inl ⟨hv, hu, hadj.symm⟩
    · exact .inr ⟨r, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, hadj⟩ | ⟨_, hadj⟩
    · exact hadj.ne rfl
    · exact hadj.ne rfl⟩

private lemma replaceComponentsWithCycles [Finite V] {G C₁ : SimpleGraph V}
    (hC₁ : IsTwoFactor G C₁) (K_set : Finset C₁.ConnectedComponent)
    {m : ℕ} (L_fn : Fin m → List V)
    (hlen : ∀ r, 3 ≤ (L_fn r).length) (hnodup : ∀ r, (L_fn r).Nodup)
    (hdisj : Pairwise (fun r s ↦ ∀ v, ¬ (v ∈ L_fn r ∧ v ∈ L_fn s)))
    (hcover : ∀ v, (∃ r, v ∈ L_fn r) ↔ C₁.connectedComponentMk v ∈ K_set)
    (hle : ∀ r, cycleListGraph (L_fn r) ≤ G)
    (E_bad : Finset (Sym2 V))
    (hbad_add : ∀ r, ∀ e ∈ (cycleListGraph (L_fn r)).edgeSet, e ∉ C₁.edgeSet → e ∈ E_bad)
    (hbad_rem : ∀ e ∈ C₁.edgeSet, (∃ v ∈ e, C₁.connectedComponentMk v ∈ K_set) →
      (∀ r, e ∉ (cycleListGraph (L_fn r)).edgeSet) → e ∈ E_bad) :
    let S : Set V := {v : V | C₁.connectedComponentMk v ∈ K_set}
    let C₂ := replaceGraph C₁ S L_fn
    IsTwoFactor G C₂ ∧
      cycleCount C₂ + K_set.card = cycleCount C₁ + m ∧
      (symmDiff C₂.edgeSet C₁.edgeSet).ncard ≤ E_bad.card := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Set V := {v : V | C₁.connectedComponentMk v ∈ K_set}
  let C₂ := replaceGraph C₁ S L_fn
  have hS_iff : ∀ v : V, v ∈ S ↔ C₁.connectedComponentMk v ∈ K_set := fun _ ↦ Iff.rfl
  have hC₂_le : C₂ ≤ G := by
    rintro u v (⟨_, _, hadj⟩ | ⟨r, hadj⟩)
    · exact hC₁.le hadj
    · exact hle r hadj
  have hS_closed : ∀ ⦃u v : V⦄, C₁.Adj u v → (u ∈ S ↔ v ∈ S) := fun _ _ huv ↦ by
    change C₁.connectedComponentMk _ ∈ K_set ↔ C₁.connectedComponentMk _ ∈ K_set
    rw [ConnectedComponent.sound huv.reachable]
  have hS_reach : ∀ ⦃u v : V⦄, C₁.Reachable u v → u ∈ S → v ∈ S := fun _ _ h hS ↦ by
    change C₁.connectedComponentMk _ ∈ K_set at hS ⊢
    rwa [← ConnectedComponent.sound h]
  have hC₂_deg : C₂.IsRegularOfDegree 2 := by
    have hreg1 := hC₁.isRegularOfDegree
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨r, hvr⟩ := (hcover v).mpr ((hS_iff v).mp hv)
      have hnb : C₂.neighborFinset v = (cycleListGraph (L_fn r)).neighborFinset v := by
        ext w
        rw [mem_neighborFinset, mem_neighborFinset]
        dsimp only [C₂, replaceGraph]
        constructor
        · rintro (⟨hv', _, _⟩ | ⟨s, hs⟩)
          · exact False.elim (hv' hv)
          · by_cases hrs : s = r
            · exact hrs ▸ hs
            · exfalso
              rcases (cycleListGraph_adj_iff.mp hs) with ⟨_, a, _, _, ha, _⟩
              exact hdisj hrs v ⟨ha ▸ List.getElem_mem .., hvr⟩
        · intro hr; exact .inr ⟨r, hr⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
        SimpleGraph.card_neighborFinset_eq_degree]
      exact cycleListGraph_degree_of_mem (hlen r) (hnodup r) hvr
    · have hnb : C₂.neighborFinset v = C₁.neighborFinset v := by
        ext w
        rw [mem_neighborFinset, mem_neighborFinset]
        dsimp only [C₂, replaceGraph]
        constructor
        · rintro (⟨_, _, hadj⟩ | ⟨r, hr⟩)
          · exact hadj
          · exfalso
            rcases (cycleListGraph_adj_iff.mp hr) with ⟨_, a, _, _, ha, _⟩
            exact hv ((hS_iff v).mpr ((hcover v).mp ⟨r, ha ▸ List.getElem_mem ..⟩))
        · intro hadj
          exact .inl ⟨hv, fun hws ↦ hv ((hS_closed hadj).mpr hws), hadj⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
        SimpleGraph.card_neighborFinset_eq_degree]
      exact hreg1 v
  have h2f : IsTwoFactor G C₂ := IsTwoFactor.of_isRegularOfDegree hC₂_le hC₂_deg
  have hreach_out : ∀ ⦃u v : V⦄, u ∉ S → (C₂.Reachable u v ↔ C₁.Reachable u v) := by
    intro u v hu
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => exact Reachable.refl _
      | @cons a b _ hab _ ih =>
        rcases hab with ⟨_, hb, hab1⟩ | ⟨r, hr⟩
        · exact hab1.reachable.trans (ih hb)
        · exfalso
          rcases (cycleListGraph_adj_iff.mp hr) with ⟨_, i, _, _, hi, _⟩
          exact hu ((hS_iff a).mpr ((hcover a).mp ⟨r, hi ▸ List.getElem_mem ..⟩))
    · rintro ⟨w⟩
      induction w with
      | nil => exact Reachable.refl _
      | @cons a b _ hab _ ih =>
        have hb : b ∉ S := fun h ↦ hu ((hS_closed hab).mpr h)
        exact Reachable.trans (Adj.reachable (.inl ⟨hu, hb, hab⟩)) (ih hb)
  have hreach_in : ∀ ⦃r s : Fin m⦄ ⦃u v : V⦄, u ∈ L_fn r → v ∈ L_fn s →
      C₂.Reachable u v → r = s := by
    intro r s u v hu hv ⟨w⟩
    induction w generalizing r with
    | nil =>
      by_contra hrs
      exact hdisj hrs _ ⟨hu, hv⟩
    | @cons a b _ hab _ ih =>
      have haS : a ∈ S := (hS_iff a).mpr ((hcover a).mp ⟨r, hu⟩)
      rcases hab with ⟨ha', _, _⟩ | ⟨t, ht⟩
      · exact False.elim (ha' haS)
      · rcases (cycleListGraph_adj_iff.mp ht) with ⟨_, i, j, _, hi, hj⟩
        have hrt : r = t := by
          by_contra hne
          exact hdisj hne _ ⟨hu, hi ▸ List.getElem_mem ..⟩
        exact hrt.trans (ih (hj ▸ List.getElem_mem ..) hv)
  let rep (K : C₁.ConnectedComponent) : V := Classical.choose K.exists_rep
  have hrep : ∀ K, C₁.connectedComponentMk (rep K) = K := fun K ↦ Classical.choose_spec K.exists_rep
  let fIn : Fin m → C₂.ConnectedComponent := fun r ↦
    C₂.connectedComponentMk ((L_fn r)[0]'(by have := hlen r; omega))
  let fOut : {K : C₁.ConnectedComponent // K ∉ K_set} → C₂.ConnectedComponent :=
    fun K ↦ C₂.connectedComponentMk (rep K.1)
  have hfOut_eq : ∀ {v : V} {K : {K : C₁.ConnectedComponent // K ∉ K_set}},
      C₁.connectedComponentMk v = K.1 → C₂.connectedComponentMk v = fOut K := by
    intro v ⟨K, hK⟩ hvK
    have hvK' : C₁.connectedComponentMk v = K := hvK
    have hv_out : v ∉ S := fun hvS ↦ hK (hvK' ▸ (hS_iff v).mp hvS)
    apply ConnectedComponent.sound
    rw [hreach_out hv_out]
    exact ConnectedComponent.exact (hvK'.trans (hrep K).symm)
  let sumEquivC₂ : Fin m ⊕ {K : C₁.ConnectedComponent // K ∉ K_set} ≃ C₂.ConnectedComponent :=
    Equiv.ofBijective (Sum.elim fIn fOut)
      (by
        constructor
        · rintro (r | ⟨K₁, hK₁⟩) (s | ⟨K₂, hK₂⟩) heq
          · have h0r : (0 : ℕ) < (L_fn r).length := by have := hlen r; omega
            have h0s : (0 : ℕ) < (L_fn s).length := by have := hlen s; omega
            exact congrArg Sum.inl (hreach_in (List.getElem_mem h0r) (List.getElem_mem h0s)
              (ConnectedComponent.exact heq))
          · exfalso
            have h0r : (0 : ℕ) < (L_fn r).length := by have := hlen r; omega
            have hrep_out : rep K₂ ∉ S := fun hS ↦ hK₂ ((hrep K₂) ▸ (hS_iff _).mp hS)
            have hreach1 : C₁.Reachable (rep K₂) (L_fn r)[0] :=
              (hreach_out hrep_out).mp (ConnectedComponent.exact heq).symm
            have h0S : (L_fn r)[0] ∈ S :=
              (hS_iff _).mpr ((hcover _).mp ⟨r, List.getElem_mem h0r⟩)
            exact hrep_out (hS_reach hreach1.symm h0S)
          · exfalso
            have h0s : (0 : ℕ) < (L_fn s).length := by have := hlen s; omega
            have hrep_out : rep K₁ ∉ S := fun hS ↦ hK₁ ((hrep K₁) ▸ (hS_iff _).mp hS)
            have hreach1 : C₁.Reachable (rep K₁) (L_fn s)[0] :=
              (hreach_out hrep_out).mp (ConnectedComponent.exact heq)
            have h0S : (L_fn s)[0] ∈ S :=
              (hS_iff _).mpr ((hcover _).mp ⟨s, List.getElem_mem h0s⟩)
            exact hrep_out (hS_reach hreach1.symm h0S)
          · have hrep_out : rep K₁ ∉ S := fun hS ↦ hK₁ ((hrep K₁) ▸ (hS_iff _).mp hS)
            have hreach1 : C₁.Reachable (rep K₁) (rep K₂) :=
              (hreach_out hrep_out).mp (ConnectedComponent.exact heq)
            congr 2
            exact (hrep K₁).symm.trans ((ConnectedComponent.sound hreach1).trans (hrep K₂))
        · intro K₂
          obtain ⟨v, rfl⟩ := K₂.exists_rep
          by_cases hv : v ∈ S
          · obtain ⟨r, hvr⟩ := (hcover v).mpr ((hS_iff v).mp hv)
            refine ⟨.inl r, ConnectedComponent.sound ?_⟩
            have h0r : (0 : ℕ) < (L_fn r).length := by have := hlen r; omega
            let incl : cycleListGraph (L_fn r) →g C₂ :=
              { toFun := id
                map_rel' := fun hab ↦ Or.inr ⟨r, hab⟩ }
            exact (cycleListGraph_reachable_of_mem (hlen r) (hnodup r)
              (List.getElem_mem h0r) hvr).map incl
          · exact ⟨.inr ⟨C₁.connectedComponentMk v, hv⟩, (hfOut_eq rfl).symm⟩)
  let sumEquivC₁ : K_set ⊕ {K : C₁.ConnectedComponent // K ∉ K_set} ≃ C₁.ConnectedComponent :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun K ↦ if h : K ∈ K_set then .inl ⟨K, h⟩ else .inr ⟨K, h⟩
      left_inv := by rintro (⟨K, hK⟩ | ⟨K, hK⟩) <;> simp [hK]
      right_inv := fun K ↦ by by_cases h : K ∈ K_set <;> simp [h] }
  have hcount : cycleCount C₂ + K_set.card = cycleCount C₁ + m := by
    have hc₂ : cycleCount C₂ = m + Nat.card {K : C₁.ConnectedComponent // K ∉ K_set} := by
      rw [cycleCount_def, ← Nat.card_congr sumEquivC₂, Nat.card_sum, Nat.card_fin]
    have hc₁ : cycleCount C₁ = K_set.card + Nat.card {K : C₁.ConnectedComponent // K ∉ K_set} := by
      rw [cycleCount_def, ← Nat.card_congr sumEquivC₁, Nat.card_sum, Nat.card_eq_fintype_card,
        Fintype.card_coe]
    omega
  have hdiff : symmDiff C₂.edgeSet C₁.edgeSet ⊆ (E_bad : Set (Sym2 V)) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [Set.mem_symmDiff] at he
    rcases he with ⟨he2, he1⟩ | ⟨he1, he2⟩
    · rw [SimpleGraph.mem_edgeSet] at he2
      rcases he2 with ⟨_, _, hadj1⟩ | ⟨r, hr⟩
      · exact False.elim (he1 hadj1)
      · exact hbad_add r s(u, v) hr he1
    · rw [SimpleGraph.mem_edgeSet] at he1
      have hnot_all_out : ¬ (u ∉ S ∧ v ∉ S) := fun ⟨hu, hv⟩ ↦ he2 (.inl ⟨hu, hv, he1⟩)
      have hsome_in : ∃ w ∈ s(u, v), C₁.connectedComponentMk w ∈ K_set := by
        by_cases hu : u ∈ S
        · exact ⟨u, Sym2.mem_mk_left u v, (hS_iff u).mp hu⟩
        · by_cases hv : v ∈ S
          · exact ⟨v, Sym2.mem_mk_right u v, (hS_iff v).mp hv⟩
          · exact False.elim (hnot_all_out ⟨hu, hv⟩)
      have hnot_cyc : ∀ r, s(u, v) ∉ (cycleListGraph (L_fn r)).edgeSet := fun r hr ↦
        he2 (.inr ⟨r, hr⟩)
      exact hbad_rem s(u, v) he1 hsome_in hnot_cyc
  exact ⟨h2f, hcount,
    (Set.ncard_le_ncard hdiff (Set.toFinite _)).trans (by rw [Set.ncard_coe_finset])⟩

end ComponentReplacement

/-! ### Section 3: Index Segments and Switch Bridges -/

section IndexSegments

/-- Forward cyclic index segment `[a, a + 1, ..., b]` in `Fin L`. -/
def fwdIdx (L a b : ℕ) (hb : b < L) : List (Fin L) :=
  List.ofFn fun t : Fin (b + 1 - a) ↦ ⟨a + t.1, by omega⟩

/-- Definitional equation for `fwdIdx`. -/
theorem fwdIdx_def (L a b : ℕ) (hb : b < L) :
    fwdIdx L a b hb = List.ofFn fun t : Fin (b + 1 - a) ↦ ⟨a + t.1, by omega⟩ := by
  rfl

/-- Backward cyclic index segment `[b, b - 1, ..., a]` in `Fin L`. -/
def bwdIdx (L a b : ℕ) (hb : b < L) : List (Fin L) :=
  List.ofFn fun t : Fin (b + 1 - a) ↦ ⟨b - t.1, by omega⟩

/-- Definitional equation for `bwdIdx`. -/
theorem bwdIdx_def (L a b : ℕ) (hb : b < L) :
    bwdIdx L a b hb = List.ofFn fun t : Fin (b + 1 - a) ↦ ⟨b - t.1, by omega⟩ := by
  rfl

/-- Length of `fwdIdx L a b hb`. -/
@[simp]
theorem fwdIdx_length {L a b : ℕ} (hb : b < L) :
    (fwdIdx L a b hb).length = b + 1 - a := by simp [fwdIdx]

/-- Length of `bwdIdx L a b hb`. -/
@[simp]
theorem bwdIdx_length {L a b : ℕ} (hb : b < L) :
    (bwdIdx L a b hb).length = b + 1 - a := by simp [bwdIdx]

/-- Membership characterization for `fwdIdx`. -/
@[simp]
theorem mem_fwdIdx {L a b : ℕ} (hb : b < L) {i : Fin L} :
    i ∈ fwdIdx L a b hb ↔ a ≤ i.1 ∧ i.1 ≤ b := by
  simp only [fwdIdx, List.mem_ofFn, Fin.ext_iff]
  exact ⟨fun ⟨_, ht⟩ ↦ by omega, fun ⟨_, _⟩ ↦ ⟨⟨i.1 - a, by omega⟩, by dsimp; omega⟩⟩

/-- Membership characterization for `bwdIdx`. -/
@[simp]
theorem mem_bwdIdx {L a b : ℕ} (hb : b < L) {i : Fin L} :
    i ∈ bwdIdx L a b hb ↔ a ≤ i.1 ∧ i.1 ≤ b := by
  simp only [bwdIdx, List.mem_ofFn, Fin.ext_iff]
  exact ⟨fun ⟨_, ht⟩ ↦ by omega, fun ⟨_, _⟩ ↦ ⟨⟨b - i.1, by omega⟩, by dsimp; omega⟩⟩

/-- Every forward index segment is duplicate-free. -/
theorem nodup_fwdIdx {L a b : ℕ} (hb : b < L) : (fwdIdx L a b hb).Nodup := by
  rw [fwdIdx, List.nodup_ofFn]
  intro s t h; ext; have := congrArg Fin.val h; dsimp at this; omega

/-- Every backward index segment is duplicate-free. -/
theorem nodup_bwdIdx {L a b : ℕ} (hb : b < L) : (bwdIdx L a b hb).Nodup := by
  rw [bwdIdx, List.nodup_ofFn]
  intro s t h; ext; have := congrArg Fin.val h; dsimp at this; omega

/-- A forward index segment with `a ≤ b` is nonempty. -/
theorem fwdIdx_ne_nil {L a b : ℕ} (hab : a ≤ b) (hb : b < L) : fwdIdx L a b hb ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, fwdIdx_length]; omega

/-- A backward index segment with `a ≤ b` is nonempty. -/
theorem bwdIdx_ne_nil {L a b : ℕ} (hab : a ≤ b) (hb : b < L) : bwdIdx L a b hb ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, bwdIdx_length]; omega

/-- The first element of `fwdIdx L a b hb` has value `a`. -/
theorem fwdIdx_head {L a b : ℕ} (hab : a ≤ b) (hb : b < L) :
    ((fwdIdx L a b hb).head (fwdIdx_ne_nil hab hb)).1 = a := by
  rw [List.head_eq_getElem_zero]; simp [fwdIdx]

/-- The last element of `fwdIdx L a b hb` has value `b`. -/
theorem fwdIdx_getLast {L a b : ℕ} (hab : a ≤ b) (hb : b < L) :
    ((fwdIdx L a b hb).getLast (fwdIdx_ne_nil hab hb)).1 = b := by
  rw [List.getLast_eq_getElem]; simp only [fwdIdx, List.getElem_ofFn, List.length_ofFn]; omega

/-- The first element of `bwdIdx L a b hb` has value `b`. -/
theorem bwdIdx_head {L a b : ℕ} (hab : a ≤ b) (hb : b < L) :
    ((bwdIdx L a b hb).head (bwdIdx_ne_nil hab hb)).1 = b := by
  rw [List.head_eq_getElem_zero]; simp [bwdIdx]

/-- The last element of `bwdIdx L a b hb` has value `a`. -/
theorem bwdIdx_getLast {L a b : ℕ} (hab : a ≤ b) (hb : b < L) :
    ((bwdIdx L a b hb).getLast (bwdIdx_ne_nil hab hb)).1 = a := by
  rw [List.getLast_eq_getElem]; simp only [bwdIdx, List.getElem_ofFn, List.length_ofFn]; omega

/-- Predicate asserting that every consecutive pair in `M` satisfies the relation `R`. -/
def ConsecRel {α : Type*} (R : α → α → Prop) (M : List α) : Prop :=
  ∀ t : ℕ, (ht : t + 1 < M.length) → R M[t] M[t + 1]

/-- Equivalence expanding `ConsecRel`. -/
theorem consecRel_iff {α : Type*} {R : α → α → Prop} {M : List α} :
    ConsecRel R M ↔ ∀ t : ℕ, (ht : t + 1 < M.length) → R M[t] M[t + 1] := by
  exact Iff.rfl

/-- Concatenation preserves `ConsecRel` whenever the junction pair satisfies `R`. -/
theorem consecRel_append {α : Type*} {R : α → α → Prop} {A B : List α}
    (hA : ConsecRel R A) (hB : ConsecRel R B)
    (hbridge : ∀ (ha : A ≠ []) (hb : B ≠ []), R (A.getLast ha) (B.head hb)) :
    ConsecRel R (A ++ B) := by
  intro t ht
  rw [List.length_append] at ht
  rcases lt_trichotomy (t + 1) A.length with hlt | heq | hgt
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact hA t hlt
  · have ha : A ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
    have hb : B ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
    simp only [heq, Nat.sub_self]
    have h1 : A[t]'(by omega) = A.getLast ha := by rw [List.getLast_eq_getElem]; congr 1; omega
    have h2 : B[0]'(List.length_pos_iff_ne_nil.mpr hb) = B.head hb :=
      (List.head_eq_getElem_zero hb).symm
    rw [h1, h2]
    exact hbridge ha hb
  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    have heq' : t + 1 - A.length = (t - A.length) + 1 := by omega
    have := hB (t - A.length) (by omega)
    simpa [heq'] using this

/-- Mapping a list pushes `ConsecRel` forward along `f`. -/
theorem consecRel_map {α β : Type*} {R : β → β → Prop} {f : α → β} {M : List α}
    (h : ConsecRel (fun a b ↦ R (f a) (f b)) M) : ConsecRel R (M.map f) := by
  intro t ht
  rw [List.length_map] at ht
  rw [List.getElem_map, List.getElem_map]
  exact h t ht

/-- Consecutive vertices along a forward cycle segment are adjacent in any supergraph of `C₁`. -/
theorem consecRel_fwdIdx {V : Type*} {G C₁ : SimpleGraph V} {L a b : ℕ} (hb : b < L)
    (x : Fin L → V) (hC₁ : C₁ ≤ G)
    (hx_adj : ∀ t : Fin L, C₁.Adj (x t) (x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)) :
    ConsecRel (fun i j : Fin L ↦ G.Adj (x i) (x j)) (fwdIdx L a b hb) := by
  intro t ht
  rw [fwdIdx_length] at ht
  simp only [fwdIdx, List.getElem_ofFn]
  have hmod : (a + t + 1) % L = a + (t + 1) := Nat.mod_eq_of_lt (by omega)
  have hadj := hx_adj ⟨a + t, by omega⟩
  have hfin : (⟨(a + t + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨a + (t + 1), by omega⟩ :=
    Fin.ext hmod
  rw [hfin] at hadj
  exact hC₁ hadj

/-- Consecutive vertices along a backward cycle segment are adjacent in any supergraph of `C₁`. -/
theorem consecRel_bwdIdx {V : Type*} {G C₁ : SimpleGraph V} {L a b : ℕ} (hb : b < L)
    (x : Fin L → V) (hC₁ : C₁ ≤ G)
    (hx_adj : ∀ t : Fin L, C₁.Adj (x t) (x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)) :
    ConsecRel (fun i j : Fin L ↦ G.Adj (x i) (x j)) (bwdIdx L a b hb) := by
  intro t ht
  rw [bwdIdx_length] at ht
  simp only [bwdIdx, List.getElem_ofFn]
  have hmod : (b - (t + 1) + 1) % L = b - t := by
    have : b - (t + 1) + 1 = b - t := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hadj := (hx_adj ⟨b - (t + 1), by omega⟩).symm
  have hfin : (⟨(b - (t + 1) + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
      ⟨b - t, by omega⟩ := Fin.ext hmod
  rw [hfin] at hadj
  exact hC₁ hadj

/-- A cyclic list graph is a subgraph of `G` when consecutive elements and the wrap-around pair
are adjacent in `G`. -/
theorem cycleListGraph_le_of_consecRel {V : Type*} {G : SimpleGraph V} {M : List V}
    (hlen : 3 ≤ M.length) (hconsec : ConsecRel G.Adj M)
    (hwrap : ∀ (hm : M ≠ []), G.Adj (M.getLast hm) (M.head hm)) :
    cycleListGraph M ≤ G := by
  refine cycleListGraph_le hlen fun i ↦ ?_
  have hm : M ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  rcases Nat.lt_or_ge (i.1 + 1) M.length with hlt | _
  · have hmod : (i.1 + 1) % M.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
    have h1 := hconsec i.1 hlt
    have heq : (M[(i.1 + 1) % M.length]'(Nat.mod_lt _ (by omega))) = M[i.1 + 1]'hlt := by
      congr 1
    rwa [heq]
  · have heq : i.1 + 1 = M.length := by omega
    have hmod : (i.1 + 1) % M.length = 0 := by rw [heq, Nat.mod_self]
    have hi : M[i] = M.getLast hm := by
      rw [List.getLast_eq_getElem]
      change M[i.1] = M[M.length - 1]
      congr 1; omega
    have h0 : M[(i.1 + 1) % M.length]'(Nat.mod_lt _ (by omega)) = M.head hm := by
      rw [List.head_eq_getElem_zero]; congr 1
    rw [hi, h0]
    exact hwrap hm

/-- Predicate asserting that `u` immediately precedes `v` in the list `M`. -/
def Consec {α : Type*} (M : List α) (u v : α) : Prop :=
  ∃ k : ℕ, ∃ hk : k + 1 < M.length, M[k]'(by omega) = u ∧ M[k + 1]'hk = v

/-- Equivalence expanding `Consec`. -/
theorem consec_iff {α : Type*} {M : List α} {u v : α} :
    Consec M u v ↔ ∃ k : ℕ, ∃ hk : k + 1 < M.length, M[k]'(by omega) = u ∧ M[k + 1]'hk = v := by
  exact Iff.rfl

/-- Consecutive pairs in an infix remain consecutive in the ambient list. -/
theorem consec_of_infix {α : Type*} {A M : List α} (h : A <:+: M) {u v : α}
    (hc : Consec A u v) : Consec M u v := by
  rcases h with ⟨l₁, l₂, rfl⟩
  rcases hc with ⟨k, hk, hu, hv⟩
  refine ⟨l₁.length + k, by simp only [List.length_append]; omega, ?_, ?_⟩
  · rw [List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_right (by omega)]
    simpa [Nat.add_sub_cancel_left] using hu
  · rw [List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_right (by omega)]
    have hidx : l₁.length + k + 1 - l₁.length = k + 1 := by omega
    simpa [hidx] using hv

/-- The last element of `A` and first element of `B` are consecutive in `A ++ B`. -/
theorem consec_append_bridge {α : Type*} {A B : List α} (ha : A ≠ []) (hb : B ≠ []) :
    Consec (A ++ B) (A.getLast ha) (B.head hb) := by
  have hAl : 0 < A.length := List.length_pos_iff_ne_nil.mpr ha
  have hBl : 0 < B.length := List.length_pos_iff_ne_nil.mpr hb
  refine ⟨A.length - 1, by rw [List.length_append]; omega, ?_, ?_⟩
  · rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
  · rw [List.getElem_append_right (by omega), List.head_eq_getElem_zero]
    congr 1; omega

/-- Mapping a list preserves consecutive pairs. -/
theorem consec_map {α β : Type*} {M : List α} {f : α → β} {u v : α}
    (h : Consec M u v) : Consec (M.map f) (f u) (f v) := by
  rcases h with ⟨k, hk, rfl, rfl⟩
  exact ⟨k, by simpa using hk, by simp, by simp⟩

/-- Adjacent indices `t` and `t + 1` are consecutive in `fwdIdx L a b hb`. -/
theorem consec_fwdIdx {L a b t : ℕ} (hb : b < L) (ht1 : a ≤ t) (ht2 : t < b) :
    Consec (fwdIdx L a b hb) ⟨t, by omega⟩ ⟨t + 1, by omega⟩ := by
  refine ⟨t - a, by rw [fwdIdx_length]; omega, ?_, ?_⟩
  · simp only [fwdIdx, List.getElem_ofFn, Fin.ext_iff]; omega
  · simp only [fwdIdx, List.getElem_ofFn, Fin.ext_iff]; omega

/-- Adjacent indices `t + 1` and `t` are consecutive in `bwdIdx L a b hb`. -/
theorem consec_bwdIdx {L a b t : ℕ} (hb : b < L) (ht1 : a ≤ t) (ht2 : t < b) :
    Consec (bwdIdx L a b hb) ⟨t + 1, by omega⟩ ⟨t, by omega⟩ := by
  refine ⟨b - (t + 1), by rw [bwdIdx_length]; omega, ?_, ?_⟩
  · simp only [bwdIdx, List.getElem_ofFn, Fin.ext_iff]; omega
  · simp only [bwdIdx, List.getElem_ofFn, Fin.ext_iff]; omega

/-- A consecutive pair in `M` yields an edge of `cycleListGraph M`. -/
theorem edge_of_consec {V : Type*} {M : List V} (hlen : 3 ≤ M.length) (hnd : M.Nodup)
    {u v : V} (h : Consec M u v) : s(u, v) ∈ (cycleListGraph M).edgeSet := by
  rcases h with ⟨k, hk, rfl, rfl⟩
  rw [cycleListGraph_edgeSet hlen hnd]
  refine ⟨⟨k, by omega⟩, ?_⟩
  have hmod : (k + 1) % M.length = k + 1 := Nat.mod_eq_of_lt hk
  congr 2
  exact hmod.symm

/-- A reversed consecutive pair in `M` yields an edge of `cycleListGraph M`. -/
theorem edge_of_consec_symm {V : Type*} {M : List V} (hlen : 3 ≤ M.length) (hnd : M.Nodup)
    {u v : V} (h : Consec M v u) : s(u, v) ∈ (cycleListGraph M).edgeSet := by
  rw [Sym2.eq_swap]; exact edge_of_consec hlen hnd h

/-- The wrap-around pair `(M.getLast hm, M.head hm)` is an edge of `cycleListGraph M`. -/
theorem edge_of_wrap {V : Type*} {M : List V} (hlen : 3 ≤ M.length) (hnd : M.Nodup)
    (hm : M ≠ []) : s(M.getLast hm, M.head hm) ∈ (cycleListGraph M).edgeSet := by
  rw [cycleListGraph_edgeSet hlen hnd]
  refine ⟨⟨M.length - 1, by omega⟩, ?_⟩
  have h1 : (M.length - 1 + 1) % M.length = 0 := by
    have : M.length - 1 + 1 = M.length := by omega
    rw [this, Nat.mod_self]
  rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
  congr 2
  exact h1.symm

/-- Simplifies `⟨(t + 1) % L, _⟩` to `⟨t + 1, _⟩` when `t + 1 < L`. -/
theorem fin_mk_succ_mod_eq {L t : ℕ} (ht : t + 1 < L) :
    (⟨(t + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨t + 1, ht⟩ :=
  Fin.ext (Nat.mod_eq_of_lt ht)

/-- Simplifies `⟨((L - 1) + 1) % L, _⟩` to `⟨0, _⟩` when `0 < L`. -/
theorem fin_mk_last_mod_eq {L : ℕ} (hL : 0 < L) :
    (⟨((L - 1) + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨0, hL⟩ :=
  Fin.ext (show ((L - 1) + 1) % L = 0 by
    have : L - 1 + 1 = L := by omega
    rw [this, Nat.mod_self])

/-- Appending two disjoint duplicate-free lists yields a duplicate-free list. -/
theorem two_fin_nodup_of_append {α : Type*} {A B : List α} (hA : A.Nodup) (hB : B.Nodup)
    (hdisj : ∀ x, ¬ (x ∈ A ∧ x ∈ B)) : (A ++ B).Nodup :=
  List.nodup_append.mpr ⟨hA, hB, fun x hxA _ hyB heq ↦ hdisj x ⟨hxA, heq ▸ hyB⟩⟩

private lemma addEdgeGraph_le {V : Type*} (G : SimpleGraph V) (S_edges : Finset (Sym2 V))
    (hS : ∀ e ∈ S_edges, e ∈ G.edgeSet) :
    SimpleGraph.fromEdgeSet (S_edges : Set (Sym2 V)) ≤ G := fun u v huv ↦ by
  rw [SimpleGraph.fromEdgeSet_adj] at huv
  exact hS s(u, v) huv.1

/-- Bridge lemma replacing a single cyclic component `K` of a $2$-factor `C₁` by two vertex-disjoint
cycles in `G`, increasing `cycleCount` by `1` with symmetric-difference bound
`|E(C₂) △ E(C₁)| ≤ |A_edges| + |R_edges|`. -/
theorem switch_one_cycle_bridge {V : Type*} [Finite V] {G C₁ : SimpleGraph V}
    (hC₁ : IsTwoFactor G C₁) {K : C₁.ConnectedComponent} {L : ℕ} (hL : 3 ≤ L) {x : Fin L → V}
    (hx_inj : Function.Injective x) (hx_range : Set.range x = K.supp)
    (hx_adj : ∀ t : Fin L, C₁.Adj (x t) (x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (I_fn : Fin 2 → List (Fin L)) (A_edges R_edges : Finset (Sym2 V))
    (hGA : ∀ e ∈ A_edges, e ∈ G.edgeSet)
    (hlen : ∀ r : Fin 2, 3 ≤ (I_fn r).length)
    (hnodup : ∀ r : Fin 2, (I_fn r).Nodup)
    (hdisj : Pairwise (fun r s : Fin 2 ↦ ∀ t, ¬ (t ∈ I_fn r ∧ t ∈ I_fn s)))
    (hcover : ∀ t : Fin L, ∃ r : Fin 2, t ∈ I_fn r)
    (hle : ∀ r : Fin 2,
      cycleListGraph ((I_fn r).map x) ≤ C₁ ⊔ SimpleGraph.fromEdgeSet (A_edges : Set (Sym2 V)))
    (hrem : ∀ t : Fin L,
      s(x t, x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) ∈ R_edges ∨
      ∃ r : Fin 2,
        s(x t, x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) ∈
          (cycleListGraph ((I_fn r).map x)).edgeSet) :
    ∃ C₂ : SimpleGraph V,
      IsTwoFactor G C₂ ∧
      cycleCount C₂ = cycleCount C₁ + 1 ∧
      (symmDiff C₂.edgeSet C₁.edgeSet).ncard ≤ A_edges.card + R_edges.card := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let L_fn : Fin 2 → List V := fun r ↦ (I_fn r).map x
  let G_base : SimpleGraph V := C₁ ⊔ SimpleGraph.fromEdgeSet (A_edges : Set (Sym2 V))
  have hGbase_le : G_base ≤ G := sup_le hC₁.le (addEdgeGraph_le G A_edges hGA)
  let E_bad : Finset (Sym2 V) := A_edges ∪ R_edges
  have hlen_fn : ∀ r, 3 ≤ (L_fn r).length := fun r ↦ by simpa [L_fn] using hlen r
  have hnodup_fn : ∀ r, (L_fn r).Nodup := fun r ↦ (hnodup r).map hx_inj
  have hdisj_fn : Pairwise (fun r s : Fin 2 ↦ ∀ v, ¬ (v ∈ L_fn r ∧ v ∈ L_fn s)) := by
    intro r s hrs v ⟨hvr, hvs⟩
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hvr
    obtain ⟨t₂, ht₂, heq⟩ := List.mem_map.mp hvs
    obtain rfl : t₁ = t₂ := hx_inj heq.symm
    exact hdisj hrs t₁ ⟨ht₁, ht₂⟩
  have hcover_fn : ∀ v, (∃ r : Fin 2, v ∈ L_fn r) ↔
      C₁.connectedComponentMk v ∈ ({K} : Finset _) := by
    intro v
    rw [Finset.mem_singleton]
    constructor
    · rintro ⟨r, hvr⟩
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hvr
      have hmem : x t ∈ K.supp := hx_range ▸ ⟨t, rfl⟩
      exact hmem
    · intro hvK
      have hv : v ∈ K.supp := hvK
      rw [← hx_range] at hv
      obtain ⟨t, rfl⟩ := hv
      obtain ⟨r, htr⟩ := hcover t
      exact ⟨r, List.mem_map.mpr ⟨t, htr, rfl⟩⟩
  have hbad_add : ∀ r : Fin 2, ∀ e ∈ (cycleListGraph (L_fn r)).edgeSet,
      e ∉ C₁.edgeSet → e ∈ E_bad := by
    intro r e he heC₁
    have hebase : e ∈ G_base.edgeSet := edgeSet_mono (hle r) he
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at hebase
    rcases hebase with he1 | heA
    · exact False.elim (heC₁ he1)
    · rw [SimpleGraph.fromEdgeSet_adj] at heA
      exact Finset.mem_union_left _ heA.1
  have hreg_K : ∀ t : Fin L, (∀ w, C₁.Adj (x t) w →
      w = x ⟨(t.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩ ∨
      w = x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := fun t w hw ↦
    adj_of_cycleParam hC₁.isRegularOfDegree hL hx_inj hx_adj t w hw
  have hbad_rem : ∀ e ∈ C₁.edgeSet, (∃ v ∈ e, C₁.connectedComponentMk v ∈ ({K} : Finset _)) →
      (∀ r : Fin 2, e ∉ (cycleListGraph (L_fn r)).edgeSet) → e ∈ E_bad := by
    intro e heC₁ ⟨v, hve, hvK⟩ hnot
    have hallK : ∀ w ∈ e, w ∈ K.supp := by
      intro w hwe
      induction e using Sym2.ind with | _ a b =>
      have hadj : C₁.Adj a b := heC₁
      have heq_ab : C₁.connectedComponentMk a = C₁.connectedComponentMk b :=
        ConnectedComponent.sound hadj.reachable
      have haK : C₁.connectedComponentMk a = K := by
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · simpa using hvK
        · exact heq_ab.trans (by simpa using hvK)
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact haK
      · exact heq_ab.symm.trans haK
    obtain ⟨t, rfl⟩ :=
      (mem_edgeSet_component_iff_exists_cycleEdge hL hx_range hx_adj hreg_K).mp ⟨heC₁, hallK⟩
    rcases hrem t with hR | ⟨r, hr⟩
    · exact Finset.mem_union_right _ hR
    · exact False.elim (hnot r hr)
  obtain ⟨h2f, hcount, hdiff⟩ := replaceComponentsWithCycles hC₁ {K} L_fn hlen_fn hnodup_fn
    hdisj_fn hcover_fn (fun r ↦ (hle r).trans hGbase_le) E_bad hbad_add hbad_rem
  refine ⟨_, h2f, ?_, hdiff.trans (Finset.card_union_le _ _)⟩
  simp only [Finset.card_singleton] at hcount
  omega

/-- Bridge lemma replacing two distinct cyclic components `K ≠ K'` of a $2$-factor `C₁` by three
vertex-disjoint cycles in `G`, increasing `cycleCount` by `1` with symmetric-difference bound
`|E(C₂) △ E(C₁)| ≤ |A_edges| + |R_edges|`. -/
theorem switch_two_cycles_bridge {V : Type*} [Finite V] {G C₁ : SimpleGraph V}
    (hC₁ : IsTwoFactor G C₁) {K K' : C₁.ConnectedComponent} (hKK' : K ≠ K')
    {L L' : ℕ} (hL : 3 ≤ L) (hL' : 3 ≤ L') {x : Fin L → V} {y : Fin L' → V}
    (hx_inj : Function.Injective x) (hy_inj : Function.Injective y)
    (hx_range : Set.range x = K.supp) (hy_range : Set.range y = K'.supp)
    (hx_adj : ∀ t : Fin L, C₁.Adj (x t) (x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (hy_adj : ∀ t : Fin L', C₁.Adj (y t) (y ⟨(t.1 + 1) % L', Nat.mod_lt _ (by omega)⟩))
    (I_fn : Fin 3 → List (Fin L ⊕ Fin L')) (A_edges R_edges : Finset (Sym2 V))
    (hGA : ∀ e ∈ A_edges, e ∈ G.edgeSet)
    (hlen : ∀ r : Fin 3, 3 ≤ (I_fn r).length)
    (hnodup : ∀ r : Fin 3, (I_fn r).Nodup)
    (hdisj : Pairwise (fun r s : Fin 3 ↦ ∀ z, ¬ (z ∈ I_fn r ∧ z ∈ I_fn s)))
    (hcover : ∀ z : Fin L ⊕ Fin L', ∃ r : Fin 3, z ∈ I_fn r)
    (hle : ∀ r : Fin 3,
      cycleListGraph ((I_fn r).map (Sum.elim x y)) ≤
        C₁ ⊔ SimpleGraph.fromEdgeSet (A_edges : Set (Sym2 V)))
    (hremX : ∀ t : Fin L,
      s(x t, x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) ∈ R_edges ∨
      ∃ r : Fin 3,
        s(x t, x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) ∈
          (cycleListGraph ((I_fn r).map (Sum.elim x y))).edgeSet)
    (hremY : ∀ t : Fin L',
      s(y t, y ⟨(t.1 + 1) % L', Nat.mod_lt _ (by omega)⟩) ∈ R_edges ∨
      ∃ r : Fin 3,
        s(y t, y ⟨(t.1 + 1) % L', Nat.mod_lt _ (by omega)⟩) ∈
          (cycleListGraph ((I_fn r).map (Sum.elim x y))).edgeSet) :
    ∃ C₂ : SimpleGraph V,
      IsTwoFactor G C₂ ∧
      cycleCount C₂ = cycleCount C₁ + 1 ∧
      (symmDiff C₂.edgeSet C₁.edgeSet).ncard ≤ A_edges.card + R_edges.card := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let fXY : Fin L ⊕ Fin L' → V := Sum.elim x y
  have hfXY_inj : Function.Injective fXY := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (hx_inj h)
    · exfalso
      have ha : x a ∈ K.supp := hx_range ▸ ⟨a, rfl⟩
      have hb : y b ∈ K'.supp := hy_range ▸ ⟨b, rfl⟩
      have hab : x a = y b := h
      exact hKK' (ha.symm.trans (hab ▸ hb))
    · exfalso
      have ha : y a ∈ K'.supp := hy_range ▸ ⟨a, rfl⟩
      have hb : x b ∈ K.supp := hx_range ▸ ⟨b, rfl⟩
      have hab : y a = x b := h
      exact hKK' (hb.symm.trans (hab.symm ▸ ha))
    · exact congrArg Sum.inr (hy_inj h)
  let L_fn : Fin 3 → List V := fun r ↦ (I_fn r).map fXY
  let G_base : SimpleGraph V := C₁ ⊔ SimpleGraph.fromEdgeSet (A_edges : Set (Sym2 V))
  have hGbase_le : G_base ≤ G := sup_le hC₁.le (addEdgeGraph_le G A_edges hGA)
  let E_bad : Finset (Sym2 V) := A_edges ∪ R_edges
  have hlen_fn : ∀ r, 3 ≤ (L_fn r).length := fun r ↦ by simpa [L_fn] using hlen r
  have hnodup_fn : ∀ r, (L_fn r).Nodup := fun r ↦ (hnodup r).map hfXY_inj
  have hdisj_fn : Pairwise (fun r s : Fin 3 ↦ ∀ v, ¬ (v ∈ L_fn r ∧ v ∈ L_fn s)) := by
    intro r s hrs v ⟨hvr, hvs⟩
    obtain ⟨z₁, hz₁, rfl⟩ := List.mem_map.mp hvr
    obtain ⟨z₂, hz₂, heq⟩ := List.mem_map.mp hvs
    obtain rfl : z₁ = z₂ := hfXY_inj heq.symm
    exact hdisj hrs z₁ ⟨hz₁, hz₂⟩
  have hcover_fn : ∀ v, (∃ r : Fin 3, v ∈ L_fn r) ↔
      C₁.connectedComponentMk v ∈ ({K, K'} : Finset _) := by
    intro v
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨r, hvr⟩
      obtain ⟨(t | t), _, rfl⟩ := List.mem_map.mp hvr
      · left; have hmem : x t ∈ K.supp := hx_range ▸ ⟨t, rfl⟩; exact hmem
      · right; have hmem : y t ∈ K'.supp := hy_range ▸ ⟨t, rfl⟩; exact hmem
    · rintro (hvK | hvK')
      · have hv : v ∈ K.supp := hvK
        rw [← hx_range] at hv
        obtain ⟨t, rfl⟩ := hv
        obtain ⟨r, htr⟩ := hcover (.inl t)
        exact ⟨r, List.mem_map.mpr ⟨.inl t, htr, rfl⟩⟩
      · have hv : v ∈ K'.supp := hvK'
        rw [← hy_range] at hv
        obtain ⟨t, rfl⟩ := hv
        obtain ⟨r, htr⟩ := hcover (.inr t)
        exact ⟨r, List.mem_map.mpr ⟨.inr t, htr, rfl⟩⟩
  have hbad_add : ∀ r : Fin 3, ∀ e ∈ (cycleListGraph (L_fn r)).edgeSet,
      e ∉ C₁.edgeSet → e ∈ E_bad := by
    intro r e he heC₁
    have hebase : e ∈ G_base.edgeSet := edgeSet_mono (hle r) he
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at hebase
    rcases hebase with he1 | heA
    · exact False.elim (heC₁ he1)
    · rw [SimpleGraph.fromEdgeSet_adj] at heA
      exact Finset.mem_union_left _ heA.1
  have hreg_K : ∀ t : Fin L, (∀ w, C₁.Adj (x t) w →
      w = x ⟨(t.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩ ∨
      w = x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := fun t w hw ↦
    adj_of_cycleParam hC₁.isRegularOfDegree hL hx_inj hx_adj t w hw
  have hreg_K' : ∀ t : Fin L', (∀ w, C₁.Adj (y t) w →
      w = y ⟨(t.1 + L' - 1) % L', Nat.mod_lt _ (by omega)⟩ ∨
      w = y ⟨(t.1 + 1) % L', Nat.mod_lt _ (by omega)⟩) := fun t w hw ↦
    adj_of_cycleParam hC₁.isRegularOfDegree hL' hy_inj hy_adj t w hw
  have hbad_rem : ∀ e ∈ C₁.edgeSet, (∃ v ∈ e, C₁.connectedComponentMk v ∈ ({K, K'} : Finset _)) →
      (∀ r : Fin 3, e ∉ (cycleListGraph (L_fn r)).edgeSet) → e ∈ E_bad := by
    intro e heC₁ ⟨v, hve, hvKK'⟩ hnot
    have hcomp : (∀ w ∈ e, w ∈ K.supp) ∨ (∀ w ∈ e, w ∈ K'.supp) := by
      induction e using Sym2.ind with | _ a b =>
      have hadj : C₁.Adj a b := heC₁
      have heq_ab : C₁.connectedComponentMk a = C₁.connectedComponentMk b :=
        ConnectedComponent.sound hadj.reachable
      have ha_mem : C₁.connectedComponentMk a ∈ ({K, K'} : Finset _) := by
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact hvKK'
        · rwa [heq_ab]
      rw [Finset.mem_insert, Finset.mem_singleton] at ha_mem
      rcases ha_mem with haK | haK'
      · left; intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact haK; exact heq_ab.symm.trans haK]
      · right; intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact haK'; exact heq_ab.symm.trans haK']
    rcases hcomp with hallK | hallK'
    · obtain ⟨t, rfl⟩ :=
        (mem_edgeSet_component_iff_exists_cycleEdge hL hx_range hx_adj hreg_K).mp ⟨heC₁, hallK⟩
      rcases hremX t with hR | ⟨r, hr⟩
      · exact Finset.mem_union_right _ hR
      · exact False.elim (hnot r hr)
    · obtain ⟨t, rfl⟩ :=
        (mem_edgeSet_component_iff_exists_cycleEdge hL' hy_range hy_adj hreg_K').mp ⟨heC₁, hallK'⟩
      rcases hremY t with hR | ⟨r, hr⟩
      · exact Finset.mem_union_right _ hR
      · exact False.elim (hnot r hr)
  obtain ⟨h2f, hcount, hdiff⟩ := replaceComponentsWithCycles hC₁ {K, K'} L_fn hlen_fn hnodup_fn
    hdisj_fn hcover_fn (fun r ↦ (hle r).trans hGbase_le) E_bad hbad_add hbad_rem
  have hKK'_card : ({K, K'} : Finset C₁.ConnectedComponent).card = 2 := Finset.card_pair hKK'
  refine ⟨_, h2f, ?_, hdiff.trans (Finset.card_union_le _ _)⟩
  rw [hKK'_card] at hcount
  omega

end IndexSegments

end Papers.arxiv_2605_11288
