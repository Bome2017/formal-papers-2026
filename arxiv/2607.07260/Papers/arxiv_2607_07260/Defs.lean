module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Hovhannes Harutyunyan,
   "Sparse Relaxed Broadcast Graphs", arXiv:2607.07260, https://arxiv.org/abs/2607.07260.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Sparse Relaxed Broadcast Graphs

Formalizes the telephone broadcast model, broadcast time `b(G, s)` and `b(G)`, minimum edge count
`B(n, τ)` and overhead `h(n, τ)` of `τ`-relaxed minimum broadcast graphs (Definition 1.1,
`main.tex:157-159`), minimum broadcast cost `cost(n)` (`main.tex:282, 462`), the golden-ratio
constants `α = 1 / log₂ φ - 1` and `β = (√5 - 1) / (2 √5)`, the truncated-binomial sums
`f(s, m)` and `F(s)`, and the two open conjectures in Section 5 (`main.tex:682-690`) of
Fraigniaud and Harutyunyan, *Sparse Relaxed Broadcast Graphs* (`arXiv:2607.07260`).

## Main definitions

- `BroadcastProtocol`, `BroadcastProtocol.informed`, `BroadcastProtocol.CompletesIn`
- `CanBroadcastFromIn`, `CanBroadcastIn`, `broadcastTimeFrom`, `broadcastTime`
- `minBroadcastEdges`, `IsRelaxedMBG`, `broadcastOverhead`, `minBroadcastCost`
- `goldenAlpha`, `goldenBeta`, `truncBinomCount`, `maxTruncBinom`
- `ConjectureOne`, `ConjectureTwo`

## Main results

- `ncard_informed_le_two_pow`, `clog_le_broadcastTimeFrom`, `clog_le_broadcastTime`
- `canBroadcastIn_top`, `broadcastTime_top`
- `card_sub_one_le_ncard_edgeSet_of_canBroadcastIn`, `minBroadcastEdges_eq_add_overhead`
- `canBroadcastFromIn_of_dist_add`, `broadcastTimeFrom_le_dist_add`
- `logb_two_goldenRatio_pos`, `logb_two_goldenRatio_lt_one`, `exponent_identity`
-/

public section

namespace Papers.arxiv_2607_07260

/-! ### Telephone Broadcast Model -/

/-- A broadcast protocol from source `s` in a simple graph `G` under the telephone model.
At each synchronous round `r : ℕ`, every already informed vertex `u` may transmit the message to
at most one neighbor `v` specified by `call r u = some v`. -/
@[ext]
structure BroadcastProtocol {V : Type*} (G : SimpleGraph V) (s : V) where
  /-- Neighbor called by vertex `u` in round `r` (if `u` is already informed). -/
  call : ℕ → V → Option V
  /-- Every transmission traverses an edge of `G`. -/
  adj_of_call : ∀ (r : ℕ) (u v : V), call r u = some v → G.Adj u v

/-- The set of vertices informed after `r` synchronous rounds of protocol `P`. -/
def BroadcastProtocol.informed {V : Type*} {G : SimpleGraph V} {s : V}
    (P : BroadcastProtocol G s) : ℕ → Set V
  | 0 => {s}
  | r + 1 => P.informed r ∪ {v | ∃ u ∈ P.informed r, P.call r u = some v}

/-- Protocol `P` completes broadcasting to all vertices of `V` within `t` rounds. -/
def BroadcastProtocol.CompletesIn {V : Type*} {G : SimpleGraph V} {s : V}
    (P : BroadcastProtocol G s) (t : ℕ) : Prop :=
  ∀ v : V, v ∈ P.informed t

/-- There exists a broadcast protocol from `s` in `G` completing in at most `t` rounds. -/
def CanBroadcastFromIn {V : Type*} (G : SimpleGraph V) (s : V) (t : ℕ) : Prop :=
  ∃ P : BroadcastProtocol G s, P.CompletesIn t

/-- Every vertex of `G` can broadcast to all of `V` in at most `t` rounds. -/
def CanBroadcastIn {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ s : V, CanBroadcastFromIn G s t

/-- The broadcast time `b(G, s)` from source `s` in `G`, taking values in `ℕ∞` (`⊤` if
broadcasting from `s` is impossible). -/
noncomputable def broadcastTimeFrom {V : Type*} (G : SimpleGraph V) (s : V) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : CanBroadcastFromIn G s t), (t : ℕ∞)

/-- The broadcast time `b(G) = max_{s ∈ V} b(G, s)` of `G` in `ℕ∞`. -/
noncomputable def broadcastTime {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨆ s : V, broadcastTimeFrom G s

/-! ### Basic Protocol and Broadcast-Time API -/

section ProtocolAPI

variable {V W : Type*} {G H : SimpleGraph V} {s : V}

/-- At round `0`, only the source `s` is informed. -/
@[simp]
theorem BroadcastProtocol.informed_zero (P : BroadcastProtocol G s) :
    P.informed 0 = {s} := by rfl

/-- Step recurrence for the informed set of a broadcast protocol. -/
@[simp]
theorem BroadcastProtocol.informed_succ (P : BroadcastProtocol G s) (r : ℕ) :
    P.informed (r + 1) = P.informed r ∪ {v | ∃ u ∈ P.informed r, P.call r u = some v} := by rfl

/-- Membership characterization at round `0`. -/
theorem BroadcastProtocol.mem_informed_zero_iff (P : BroadcastProtocol G s) {v : V} :
    v ∈ P.informed 0 ↔ v = s := by
  rw [informed_zero, Set.mem_singleton_iff]

/-- Membership characterization at round `r + 1`. -/
theorem BroadcastProtocol.mem_informed_succ_iff (P : BroadcastProtocol G s) {r : ℕ} {v : V} :
    v ∈ P.informed (r + 1) ↔ v ∈ P.informed r ∨ ∃ u ∈ P.informed r, P.call r u = some v := by
  rw [informed_succ]
  rfl

/-- Characterization of `CompletesIn`. -/
theorem BroadcastProtocol.completesIn_iff (P : BroadcastProtocol G s) {t : ℕ} :
    P.CompletesIn t ↔ ∀ v : V, v ∈ P.informed t := by rfl

/-- Characterization of `CanBroadcastFromIn`. -/
theorem canBroadcastFromIn_iff {t : ℕ} :
    CanBroadcastFromIn G s t ↔ ∃ P : BroadcastProtocol G s, P.CompletesIn t := by rfl

/-- Characterization of `CanBroadcastIn`. -/
theorem canBroadcastIn_iff {t : ℕ} :
    CanBroadcastIn G t ↔ ∀ v : V, CanBroadcastFromIn G v t := by rfl

/-- The informed set grows monotonically with the round number. -/
theorem BroadcastProtocol.informed_mono (P : BroadcastProtocol G s) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    P.informed r₁ ⊆ P.informed r₂ := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Set.subset_union_left

/-- The source vertex is informed at every round. -/
theorem BroadcastProtocol.self_mem_informed (P : BroadcastProtocol G s) (r : ℕ) :
    s ∈ P.informed r :=
  P.informed_mono (Nat.zero_le r) (Set.mem_singleton s)

/-- Completion in `t₁` rounds implies completion in any `t₂ ≥ t₁` rounds. -/
theorem BroadcastProtocol.CompletesIn.mono {P : BroadcastProtocol G s} {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) (hP : P.CompletesIn t₁) : P.CompletesIn t₂ :=
  fun v ↦ P.informed_mono h (hP v)

/-- Monotonicity of `CanBroadcastFromIn` in the round budget. -/
theorem CanBroadcastFromIn.mono_rounds {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    (hG : CanBroadcastFromIn G s t₁) : CanBroadcastFromIn G s t₂ := by
  obtain ⟨P, hP⟩ := hG
  exact ⟨P, hP.mono h⟩

/-- Monotonicity of `CanBroadcastIn` in the round budget. -/
theorem CanBroadcastIn.mono_rounds {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    (hG : CanBroadcastIn G t₁) : CanBroadcastIn G t₂ :=
  fun s ↦ (hG s).mono_rounds h

/-- Transporting a protocol to a supergraph preserves its informed sets. -/
def BroadcastProtocol.ofLE (hle : G ≤ H) (P : BroadcastProtocol G s) :
    BroadcastProtocol H s where
  call := P.call
  adj_of_call r u v h := hle (P.adj_of_call r u v h)

/-- Informed sets are unchanged when lifting a protocol to a supergraph. -/
@[simp]
theorem BroadcastProtocol.informed_ofLE (hle : G ≤ H) (P : BroadcastProtocol G s) (r : ℕ) :
    (P.ofLE hle).informed r = P.informed r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [informed_succ, informed_succ, ih]
    rfl

/-- Adding edges cannot increase broadcast time from a source. -/
theorem CanBroadcastFromIn.mono_graph (hle : G ≤ H) {t : ℕ}
    (h : CanBroadcastFromIn G s t) : CanBroadcastFromIn H s t := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P.ofLE hle, fun v ↦ ?_⟩
  rw [BroadcastProtocol.informed_ofLE]
  exact hP v

/-- Adding edges cannot increase graph broadcast time. -/
theorem CanBroadcastIn.mono_graph (hle : G ≤ H) {t : ℕ}
    (h : CanBroadcastIn G t) : CanBroadcastIn H t :=
  fun s ↦ (h s).mono_graph hle

/-- Transporting a protocol across a graph isomorphism. -/
def BroadcastProtocol.mapIso {G' : SimpleGraph W} (e : G ≃g G')
    (P : BroadcastProtocol G s) : BroadcastProtocol G' (e s) where
  call r u := (P.call r (e.symm u)).map e
  adj_of_call r u v h := by
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    have hadj := P.adj_of_call r (e.symm u) w hw
    simpa only [RelIso.apply_symm_apply] using e.map_rel_iff.mpr hadj

/-- Informed sets commute with graph isomorphism transport. -/
theorem BroadcastProtocol.informed_mapIso {G' : SimpleGraph W} (e : G ≃g G')
    (P : BroadcastProtocol G s) (r : ℕ) :
    (P.mapIso e).informed r = e '' P.informed r := by
  induction r with
  | zero => simp [informed_zero]
  | succ r ih =>
    rw [informed_succ, ih]
    ext y
    simp only [informed_succ, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, mapIso,
      Option.map_eq_some_iff]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨u, ⟨x, hx, rfl⟩, w, hw, rfl⟩)
      · exact ⟨x, Or.inl hx, rfl⟩
      · simp only [RelIso.symm_apply_apply] at hw
        exact ⟨w, Or.inr ⟨x, hx, hw⟩, rfl⟩
    · rintro ⟨x, hx | ⟨u, hu, hw⟩, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
      · refine Or.inr ⟨e u, ⟨u, hu, rfl⟩, x, ?_, rfl⟩
        simpa only [RelIso.symm_apply_apply] using hw

/-- `CanBroadcastFromIn` is invariant under graph isomorphisms. -/
theorem CanBroadcastFromIn.iso {G' : SimpleGraph W} (e : G ≃g G') {t : ℕ}
    (h : CanBroadcastFromIn G s t) : CanBroadcastFromIn G' (e s) t := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P.mapIso e, fun y ↦ ?_⟩
  rw [BroadcastProtocol.informed_mapIso]
  exact ⟨e.symm y, hP (e.symm y), e.apply_symm_apply y⟩

/-- `CanBroadcastIn` is invariant under graph isomorphisms. -/
theorem CanBroadcastIn.iso {G' : SimpleGraph W} (e : G ≃g G') {t : ℕ}
    (h : CanBroadcastIn G t) : CanBroadcastIn G' t := by
  intro y
  have h' := (h (e.symm y)).iso e
  simpa only [RelIso.apply_symm_apply] using h'

/-- Characterization of `broadcastTimeFrom G s ≤ t` via `CanBroadcastFromIn`. -/
theorem broadcastTimeFrom_le_coe_iff {t : ℕ} :
    broadcastTimeFrom G s ≤ (t : ℕ∞) ↔ CanBroadcastFromIn G s t := by
  constructor
  · intro h
    by_contra hne
    have hge : ((t + 1 : ℕ) : ℕ∞) ≤ broadcastTimeFrom G s := by
      refine le_iInf fun k ↦ le_iInf fun hk ↦ ?_
      have htk : t + 1 ≤ k := by
        by_contra hlt
        exact hne (hk.mono_rounds (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)))
      exact_mod_cast htk
    have hle : ((t + 1 : ℕ) : ℕ∞) ≤ (t : ℕ∞) := hge.trans h
    have : t + 1 ≤ t := by exact_mod_cast hle
    omega
  · intro h
    exact iInf₂_le t h

/-- Characterization of `broadcastTime G ≤ t` via `CanBroadcastIn`. -/
theorem broadcastTime_le_coe_iff {t : ℕ} :
    broadcastTime G ≤ (t : ℕ∞) ↔ CanBroadcastIn G t := by
  simp only [broadcastTime, iSup_le_iff, broadcastTimeFrom_le_coe_iff, CanBroadcastIn]

/-- `broadcastTimeFrom` is antitone in the graph. -/
theorem broadcastTimeFrom_mono_graph (hle : G ≤ H) :
    broadcastTimeFrom H s ≤ broadcastTimeFrom G s := by
  refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
  exact broadcastTimeFrom_le_coe_iff.mpr (ht.mono_graph hle)

/-- `broadcastTime` is antitone in the graph. -/
theorem broadcastTime_mono_graph (hle : G ≤ H) :
    broadcastTime H ≤ broadcastTime G :=
  iSup_mono fun _ ↦ broadcastTimeFrom_mono_graph hle

/-- `broadcastTimeFrom` is invariant under graph isomorphisms. -/
theorem broadcastTimeFrom_iso {G' : SimpleGraph W} (e : G ≃g G') :
    broadcastTimeFrom G' (e s) = broadcastTimeFrom G s := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
    exact broadcastTimeFrom_le_coe_iff.mpr (ht.iso e)
  · refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
    have := ht.iso e.symm
    simp only [RelIso.symm_apply_apply] at this
    exact broadcastTimeFrom_le_coe_iff.mpr this

/-- `broadcastTime` is invariant under graph isomorphisms. -/
theorem broadcastTime_iso {G' : SimpleGraph W} (e : G ≃g G') :
    broadcastTime G' = broadcastTime G := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun y ↦ ?_
    have h1 := broadcastTimeFrom_iso (s := e.symm y) e
    simp only [RelIso.apply_symm_apply] at h1
    rw [h1]
    exact le_iSup (broadcastTimeFrom G) (e.symm y)
  · refine iSup_le fun x ↦ ?_
    rw [← broadcastTimeFrom_iso (s := x) e]
    exact le_iSup (broadcastTimeFrom G') (e x)

/-- Every informed set is finite. -/
theorem BroadcastProtocol.informed_finite (P : BroadcastProtocol G s) (r : ℕ) :
    (P.informed r).Finite := by
  induction r with
  | zero => exact Set.finite_singleton s
  | succ r ih =>
    refine ih.union ?_
    have hsub : {v | ∃ u ∈ P.informed r, P.call r u = some v} ⊆
        (fun o : Option V ↦ o.getD s) '' ((P.call r) '' P.informed r) := by
      rintro v ⟨u, hu, huv⟩
      exact ⟨some v, ⟨u, hu, huv⟩, rfl⟩
    exact ((ih.image (P.call r)).image _).subset hsub

/-- At most `2 ^ r` vertices are informed after `r` rounds (`main.tex:130`). -/
theorem BroadcastProtocol.ncard_informed_le_two_pow (P : BroadcastProtocol G s) (r : ℕ) :
    (P.informed r).ncard ≤ 2 ^ r := by
  induction r with
  | zero => simp [informed_zero]
  | succ r ih =>
    have hfin := P.informed_finite r
    have hsub : {v | ∃ u ∈ P.informed r, P.call r u = some v} ⊆
        (fun o : Option V ↦ o.getD s) '' ((P.call r) '' P.informed r) := by
      rintro v ⟨u, hu, huv⟩
      exact ⟨some v, ⟨u, hu, huv⟩, rfl⟩
    have hcard_new : {v | ∃ u ∈ P.informed r, P.call r u = some v}.ncard ≤ (P.informed r).ncard :=
      calc {v | ∃ u ∈ P.informed r, P.call r u = some v}.ncard
          ≤ ((fun o : Option V ↦ o.getD s) '' ((P.call r) '' P.informed r)).ncard :=
            Set.ncard_le_ncard hsub ((hfin.image _).image _)
        _ ≤ ((P.call r) '' P.informed r).ncard := Set.ncard_image_le (hfin.image _)
        _ ≤ (P.informed r).ncard := Set.ncard_image_le hfin
    calc (P.informed (r + 1)).ncard
        ≤ (P.informed r).ncard + {v | ∃ u ∈ P.informed r, P.call r u = some v}.ncard :=
          Set.ncard_union_le _ _
      _ ≤ (P.informed r).ncard + (P.informed r).ncard := Nat.add_le_add_left hcard_new _
      _ = 2 * (P.informed r).ncard := by ring
      _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (r + 1) := by ring

/-- Any vertex informed in round `r` is reachable from `s` by a walk of length at most `r`. -/
private theorem BroadcastProtocol.exists_walk_le_of_mem_informed
    (P : BroadcastProtocol G s) {r : ℕ} {v : V} (hv : v ∈ P.informed r) :
    ∃ p : G.Walk s v, p.length ≤ r := by
  induction r generalizing v with
  | zero =>
    rw [informed_zero, Set.mem_singleton_iff] at hv
    subst hv
    exact ⟨.nil, le_rfl⟩
  | succ r ih =>
    rcases hv with hprev | ⟨u, hu, huv⟩
    · obtain ⟨p, hp⟩ := ih hprev
      exact ⟨p, hp.trans (Nat.le_succ r)⟩
    · obtain ⟨p, hp⟩ := ih hu
      have hadj := P.adj_of_call r u v huv
      exact ⟨p.concat hadj, by
        simpa only [SimpleGraph.Walk.length_concat] using Nat.succ_le_succ hp⟩

/-- Any vertex informed in round `r` is reachable from `s` at graph distance at most `r`. -/
theorem BroadcastProtocol.reachable_and_dist_le_of_mem_informed
    (P : BroadcastProtocol G s) {r : ℕ} {v : V} (hv : v ∈ P.informed r) :
    G.Reachable s v ∧ G.dist s v ≤ r := by
  obtain ⟨p, hp⟩ := P.exists_walk_le_of_mem_informed hv
  exact ⟨⟨p⟩, (G.dist_le p).trans hp⟩

/-- If `s` can broadcast to all vertices in `t` rounds, then `|V| ≤ 2 ^ t`. -/
theorem card_le_two_pow_of_canBroadcastFromIn [Fintype V] {t : ℕ}
    (h : CanBroadcastFromIn G s t) : Fintype.card V ≤ 2 ^ t := by
  obtain ⟨P, hP⟩ := h
  have huniv : P.informed t = Set.univ := Set.eq_univ_of_forall hP
  have hcard := P.ncard_informed_le_two_pow t
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card] at hcard
  exact hcard

/-- Fundamental lower bound `⌈log₂ n⌉ ≤ b(G, s)` (`main.tex:132`). -/
theorem clog_le_broadcastTimeFrom [Fintype V] :
    (Nat.clog 2 (Fintype.card V) : ℕ∞) ≤ broadcastTimeFrom G s := by
  refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
  have hle : Nat.clog 2 (Fintype.card V) ≤ t :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (card_le_two_pow_of_canBroadcastFromIn ht)
  exact_mod_cast hle

/-- Fundamental lower bound `⌈log₂ n⌉ ≤ b(G)` for nonempty finite graphs. -/
theorem clog_le_broadcastTime [Fintype V] [Nonempty V] :
    (Nat.clog 2 (Fintype.card V) : ℕ∞) ≤ broadcastTime G := by
  inhabit V
  exact (clog_le_broadcastTimeFrom (G := G) (s := default)).trans
    (le_iSup (broadcastTimeFrom G) default)

/-- A graph admitting a finite-round broadcast from `s` is connected. -/
theorem SimpleGraph.Connected.of_canBroadcastFromIn {t : ℕ}
    (h : CanBroadcastFromIn G s t) : G.Connected where
  preconnected u v := by
    obtain ⟨P, hP⟩ := h
    have hu := (P.reachable_and_dist_le_of_mem_informed (hP u)).1
    have hv := (P.reachable_and_dist_le_of_mem_informed (hP v)).1
    exact hu.symm.trans hv
  nonempty := ⟨s⟩

/-- Every finite connected graph on `n` vertices has at least `n - 1` edges. -/
theorem card_sub_one_le_ncard_edgeSet_of_connected [Fintype V] (hG : G.Connected) :
    Fintype.card V - 1 ≤ G.edgeSet.ncard := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hTe : T.edgeSet.ncard + 1 = Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using hT.ncard_edgeSet_add_one
  have hsub : T.edgeSet ⊆ G.edgeSet := SimpleGraph.edgeSet_mono hTG
  have hle : T.edgeSet.ncard ≤ G.edgeSet.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- Every `n`-node graph with finite broadcast time has at least `n - 1` edges (`main.tex:167`). -/
theorem card_sub_one_le_ncard_edgeSet_of_canBroadcastIn [Fintype V] [Nonempty V] {t : ℕ}
    (h : CanBroadcastIn G t) : Fintype.card V - 1 ≤ G.edgeSet.ncard := by
  inhabit V
  have hconn := SimpleGraph.Connected.of_canBroadcastFromIn (h default)
  exact card_sub_one_le_ncard_edgeSet_of_connected hconn

/-! ### Protocol Splicing and Walk Forwarding -/

/-- Splice protocol `Q` (starting from `w`) after `t₁` rounds of protocol `P`. -/
def BroadcastProtocol.splice (P : BroadcastProtocol G s) (t₁ : ℕ) {w : V}
    (Q : BroadcastProtocol G w) : BroadcastProtocol G s where
  call r u := if r < t₁ then P.call r u else Q.call (r - t₁) u
  adj_of_call r u v h := by
    split_ifs at h with hr
    · exact P.adj_of_call r u v h
    · exact Q.adj_of_call (r - t₁) u v h

/-- Up to round `t₁`, splicing `Q` onto `P` agrees with `P`. -/
theorem BroadcastProtocol.informed_splice_le (P : BroadcastProtocol G s) (t₁ : ℕ) {w : V}
    (Q : BroadcastProtocol G w) {r : ℕ} (hr : r ≤ t₁) :
    (P.splice t₁ Q).informed r = P.informed r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hlt : r < t₁ := Nat.lt_of_succ_le hr
    rw [informed_succ, informed_succ, ih hlt.le]
    simp only [splice, hlt, ↓reduceIte]

/-- If `w` is informed by `P` at round `t₁`, then `Q.informed r` is contained in
`(P.splice t₁ Q).informed (t₁ + r)`. -/
theorem BroadcastProtocol.informed_subset_splice (P : BroadcastProtocol G s) {t₁ : ℕ} {w : V}
    (hw : w ∈ P.informed t₁) (Q : BroadcastProtocol G w) (r : ℕ) :
    Q.informed r ⊆ (P.splice t₁ Q).informed (t₁ + r) := by
  induction r with
  | zero =>
    rw [informed_zero, Nat.add_zero, P.informed_splice_le t₁ Q le_rfl]
    exact Set.singleton_subset_iff.mpr hw
  | succ r ih =>
    intro v hv
    rw [Nat.add_succ, informed_succ]
    rcases hv with hprev | ⟨u, hu, huv⟩
    · exact Or.inl (ih hprev)
    · refine Or.inr ⟨u, ih hu, ?_⟩
      have hge : ¬ (t₁ + r < t₁) := by omega
      simp only [splice, hge, ↓reduceIte, Nat.add_sub_cancel_left]
      exact huv

/-- Forwarding a message along a walk `p : G.Walk s w` informs `w` within `p.length` rounds. -/
theorem exists_protocol_informed_of_walk {w : V} (p : G.Walk s w) :
    ∃ P : BroadcastProtocol G s, w ∈ P.informed p.length := by
  classical
  induction p with
  | nil =>
    exact ⟨⟨fun _ _ ↦ none, fun _ _ _ h ↦ by cases h⟩, Set.mem_singleton _⟩
  | @cons u v w hadj p' ih =>
    obtain ⟨Q, hQ⟩ := ih
    let P₀ : BroadcastProtocol G u :=
      ⟨fun r x ↦ if r = 0 ∧ x = u then some v else none, fun r x y h ↦ by
        split_ifs at h with hx
        · cases h; exact hx.2 ▸ hadj⟩
    have hv : v ∈ P₀.informed 1 := by
      refine Or.inr ⟨u, Set.mem_singleton u, ?_⟩
      simp [P₀]
    refine ⟨P₀.splice 1 Q, ?_⟩
    rw [SimpleGraph.Walk.length_cons, Nat.add_comm]
    exact P₀.informed_subset_splice hv Q p'.length hQ

/-- If `w` is reachable from `s` at distance `d` and `w` can broadcast in `t` rounds, then `s`
can broadcast in `d + t` rounds. -/
theorem canBroadcastFromIn_of_dist_add {w : V} {t : ℕ}
    (hreach : G.Reachable s w) (hw : CanBroadcastFromIn G w t) :
    CanBroadcastFromIn G s (G.dist s w + t) := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  obtain ⟨P, hP⟩ := exists_protocol_informed_of_walk p
  rw [hp] at hP
  obtain ⟨Q, hQ⟩ := hw
  exact ⟨P.splice (G.dist s w) Q, fun v ↦ P.informed_subset_splice hP Q t (hQ v)⟩

/-- Triangle-type bound `b(G, s) ≤ dist_G(s, w) + b(G, w)`. -/
theorem broadcastTimeFrom_le_dist_add {w : V} (hreach : G.Reachable s w) :
    broadcastTimeFrom G s ≤ (G.dist s w : ℕ∞) + broadcastTimeFrom G w := by
  rw [show broadcastTimeFrom G w = ⨅ (t : ℕ) (_ : CanBroadcastFromIn G w t), (t : ℕ∞) from rfl,
    ENat.add_iInf]
  refine le_iInf fun t ↦ ?_
  rw [ENat.add_iInf]
  refine le_iInf fun ht ↦ ?_
  rw [← Nat.cast_add, broadcastTimeFrom_le_coe_iff]
  exact canBroadcastFromIn_of_dist_add hreach ht

/-! ### Complete Graph Broadcast Time -/

/-- The complete graph on `n` vertices broadcasts from any source in `⌈log₂ n⌉` rounds
(`main.tex:143`). -/
theorem canBroadcastFromIn_top [Fintype V] (s : V) :
    CanBroadcastFromIn (⊤ : SimpleGraph V) s (Nat.clog 2 (Fintype.card V)) := by
  classical
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨s⟩
  let e₀ : V ≃ Fin n := Fintype.equivFin V
  let e : V ≃ Fin n := e₀.trans (Equiv.swap (e₀ s) ⟨0, hn⟩)
  have hes : (e s).val = 0 := by simp [e]
  let callFn : ℕ → V → Option V := fun r u ↦
    if h : (e u).val + 2 ^ r < n then some (e.symm ⟨(e u).val + 2 ^ r, h⟩) else none
  let P : BroadcastProtocol (⊤ : SimpleGraph V) s :=
    { call := callFn
      adj_of_call := fun r u v h ↦ by
        simp only [callFn] at h
        split_ifs at h with hlt
        · cases h
          change u ≠ e.symm ⟨(e u).val + 2 ^ r, hlt⟩
          intro heq
          have hval := congrArg (fun x ↦ (e x).val) heq
          simp only [Equiv.apply_symm_apply] at hval
          have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
          omega }
  have hinv : ∀ r : ℕ, ∀ v : V, (e v).val < 2 ^ r → v ∈ P.informed r := by
    intro r
    induction r with
    | zero =>
      intro v hv
      have h0 : (e v).val = 0 := by omega
      have hv_eq : v = s := e.injective (Fin.ext (by omega))
      subst hv_eq
      exact Set.mem_singleton v
    | succ r ih =>
      intro v hv
      by_cases hlt : (e v).val < 2 ^ r
      · exact Or.inl (ih v hlt)
      · have hge : 2 ^ r ≤ (e v).val := Nat.le_of_not_lt hlt
        have hsub : (e v).val - 2 ^ r < 2 ^ r := by
          have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
          omega
        have hsub_n : (e v).val - 2 ^ r < n := lt_of_le_of_lt (Nat.sub_le _ _) (e v).isLt
        let u := e.symm ⟨(e v).val - 2 ^ r, hsub_n⟩
        have hu_mem : u ∈ P.informed r := by
          apply ih
          simpa only [u, Equiv.apply_symm_apply] using hsub
        refine Or.inr ⟨u, hu_mem, ?_⟩
        have hu_add : (e u).val + 2 ^ r = (e v).val := by
          simp only [u, Equiv.apply_symm_apply]
          omega
        have hlt_n : (e u).val + 2 ^ r < n := by rw [hu_add]; exact (e v).isLt
        simp only [P, callFn, hlt_n, ↓reduceDIte]
        congr 1
        apply e.injective
        apply Fin.ext
        simpa only [Equiv.apply_symm_apply] using hu_add
  refine ⟨P, fun v ↦ hinv _ v ?_⟩
  have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  exact lt_of_lt_of_le (e v).isLt hpow

/-- Complete graphs achieve broadcast time `⌈log₂ n⌉`. -/
theorem canBroadcastIn_top [Fintype V] :
    CanBroadcastIn (⊤ : SimpleGraph V) (Nat.clog 2 (Fintype.card V)) :=
  fun s ↦ canBroadcastFromIn_top s

/-- Exact broadcast time of the complete graph `K_n` (`main.tex:143`). -/
theorem broadcastTime_top [Fintype V] [Nonempty V] :
    broadcastTime (⊤ : SimpleGraph V) = (Nat.clog 2 (Fintype.card V) : ℕ∞) :=
  le_antisymm (broadcastTime_le_coe_iff.mpr canBroadcastIn_top) clog_le_broadcastTime

end ProtocolAPI

/-! ### Relaxed Minimum Broadcast Graphs, Overhead, and Broadcast Cost -/

/-- Minimum number of edges `B(n, τ)` of an `n`-node graph with broadcast time at most
`⌈log₂ n⌉ + τ` (Definition 1.1, `main.tex:157-159`). -/
noncomputable def minBroadcastEdges (n τ : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : SimpleGraph (Fin n),
    broadcastTime G ≤ (Nat.clog 2 n + τ : ℕ) ∧ G.edgeSet.ncard = m}

/-- Minimum number of edges `B(n) = B(n, 0)` of an `n`-node minimum broadcast graph
(`main.tex:143`). -/
noncomputable def minBroadcastEdgesZero (n : ℕ) : ℕ :=
  minBroadcastEdges n 0

/-- An `n`-node graph is a `τ`-relaxed minimum broadcast graph (`τ`-relaxed MBG) if it has
broadcast time at most `⌈log₂ n⌉ + τ` and `B(n, τ)` edges (Definition 1.1, `main.tex:158`). -/
def IsRelaxedMBG {n : ℕ} (G : SimpleGraph (Fin n)) (τ : ℕ) : Prop :=
  broadcastTime G ≤ (Nat.clog 2 n + τ : ℕ) ∧ G.edgeSet.ncard = minBroadcastEdges n τ

/-- Edge overhead `h(n, τ) = B(n, τ) - (n - 1)` above the spanning-tree baseline
(`main.tex:167`). -/
noncomputable def broadcastOverhead (n τ : ℕ) : ℕ :=
  minBroadcastEdges n τ - (n - 1)

/-- Minimum broadcast cost `cost(n) = min_G b(G) · |E(G)|` over all `n`-node graphs admitting
a finite-round broadcast (`main.tex:282, 462`). -/
noncomputable def minBroadcastCost (n : ℕ) : ℕ :=
  sInf {c : ℕ | ∃ (G : SimpleGraph (Fin n)) (t : ℕ),
    broadcastTime G ≤ (t : ℕ∞) ∧ c = t * G.edgeSet.ncard}

/-- Formula for `minBroadcastEdgesZero`. -/
theorem minBroadcastEdgesZero_eq (n : ℕ) :
    minBroadcastEdgesZero n = minBroadcastEdges n 0 := by rfl

/-- Characterization of `IsRelaxedMBG`. -/
theorem isRelaxedMBG_iff {n : ℕ} {G : SimpleGraph (Fin n)} {τ : ℕ} :
    IsRelaxedMBG G τ ↔
      broadcastTime G ≤ (Nat.clog 2 n + τ : ℕ) ∧ G.edgeSet.ncard = minBroadcastEdges n τ := by rfl

/-- Formula for `broadcastOverhead`. -/
theorem broadcastOverhead_eq (n τ : ℕ) :
    broadcastOverhead n τ = minBroadcastEdges n τ - (n - 1) := by rfl

/-- The feasible set defining `minBroadcastEdges n τ` is nonempty for all `n ≥ 1`. -/
theorem minBroadcastEdges_set_nonempty {n : ℕ} (τ : ℕ) :
    {m : ℕ | ∃ G : SimpleGraph (Fin n),
      broadcastTime G ≤ (Nat.clog 2 n + τ : ℕ) ∧ G.edgeSet.ncard = m}.Nonempty := by
  refine ⟨(⊤ : SimpleGraph (Fin n)).edgeSet.ncard, ⊤, ?_, rfl⟩
  rw [broadcastTime_le_coe_iff]
  have htop : CanBroadcastIn (⊤ : SimpleGraph (Fin n)) (Nat.clog 2 n) := by
    simpa only [Fintype.card_fin] using canBroadcastIn_top (V := Fin n)
  exact htop.mono_rounds (Nat.le_add_right _ τ)

/-- Upper bound criterion for `B(n, τ)`. -/
theorem minBroadcastEdges_le {n τ : ℕ} (G : SimpleGraph (Fin n))
    (hb : broadcastTime G ≤ (Nat.clog 2 n + τ : ℕ)) :
    minBroadcastEdges n τ ≤ G.edgeSet.ncard :=
  Nat.sInf_le ⟨G, hb, rfl⟩

/-- `B(n, τ)` is attained by an actual `τ`-relaxed MBG. -/
theorem exists_isRelaxedMBG (n τ : ℕ) :
    ∃ G : SimpleGraph (Fin n), IsRelaxedMBG G τ :=
  Nat.sInf_mem (minBroadcastEdges_set_nonempty τ)

/-- For every `n ≥ 1`, `n - 1 ≤ B(n, τ)`. -/
theorem sub_one_le_minBroadcastEdges {n : ℕ} (hn : 1 ≤ n) (τ : ℕ) :
    n - 1 ≤ minBroadcastEdges n τ := by
  obtain ⟨G, hGb, hGe⟩ := exists_isRelaxedMBG n τ
  rw [← hGe]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcan := broadcastTime_le_coe_iff.mp hGb
  simpa only [Fintype.card_fin] using card_sub_one_le_ncard_edgeSet_of_canBroadcastIn hcan

/-- Exact decomposition `B(n, τ) = (n - 1) + h(n, τ)` (`main.tex:167`). -/
theorem minBroadcastEdges_eq_add_overhead {n : ℕ} (hn : 1 ≤ n) (τ : ℕ) :
    minBroadcastEdges n τ = (n - 1) + broadcastOverhead n τ := by
  unfold broadcastOverhead
  have h := sub_one_le_minBroadcastEdges hn τ
  omega

/-- Lower bound criterion for `B(n, τ)`. -/
theorem le_minBroadcastEdges {n τ m : ℕ}
    (h : ∀ G : SimpleGraph (Fin n),
      broadcastTime G ≤ (Nat.clog 2 n + τ : ℕ) → m ≤ G.edgeSet.ncard) :
    m ≤ minBroadcastEdges n τ := by
  obtain ⟨G, hGb, hGe⟩ := exists_isRelaxedMBG n τ
  rw [← hGe]
  exact h G hGb

/-- The feasible set defining `minBroadcastCost n` is nonempty. -/
theorem minBroadcastCost_set_nonempty (n : ℕ) :
    {c : ℕ | ∃ (G : SimpleGraph (Fin n)) (t : ℕ),
      broadcastTime G ≤ (t : ℕ∞) ∧ c = t * G.edgeSet.ncard}.Nonempty := by
  refine ⟨Nat.clog 2 n * (⊤ : SimpleGraph (Fin n)).edgeSet.ncard, ⊤, Nat.clog 2 n, ?_, rfl⟩
  rw [broadcastTime_le_coe_iff]
  simpa only [Fintype.card_fin] using canBroadcastIn_top (V := Fin n)

/-- Upper bound criterion for `cost(n)`. -/
theorem minBroadcastCost_le {n t : ℕ} (G : SimpleGraph (Fin n))
    (hb : broadcastTime G ≤ (t : ℕ∞)) :
    minBroadcastCost n ≤ t * G.edgeSet.ncard :=
  Nat.sInf_le ⟨G, t, hb, rfl⟩

/-- `cost(n)` is attained by an actual `n`-node graph and round bound `t`. -/
theorem exists_minBroadcastCost (n : ℕ) :
    ∃ (G : SimpleGraph (Fin n)) (t : ℕ),
      broadcastTime G ≤ (t : ℕ∞) ∧ minBroadcastCost n = t * G.edgeSet.ncard :=
  Nat.sInf_mem (minBroadcastCost_set_nonempty n)

/-- Lower bound criterion for `cost(n)`. -/
theorem le_minBroadcastCost {n c : ℕ}
    (h : ∀ (G : SimpleGraph (Fin n)) (t : ℕ),
      broadcastTime G ≤ (t : ℕ∞) → c ≤ t * G.edgeSet.ncard) :
    c ≤ minBroadcastCost n := by
  obtain ⟨G, t, hGb, hceq⟩ := exists_minBroadcastCost n
  rw [hceq]
  exact h G t hGb

/-! ### Golden-Ratio Constants and Truncated-Binomial Counts -/

/-- The threshold parameter `α = 1 / log₂ φ - 1 ≈ 0.44042` (`main.tex:180`). -/
noncomputable def goldenAlpha : ℝ :=
  1 / Real.logb 2 Real.goldenRatio - 1

/-- Formula for `goldenAlpha`. -/
theorem goldenAlpha_eq : goldenAlpha = 1 / Real.logb 2 Real.goldenRatio - 1 := by rfl

/-- The optimal truncation ratio `β = (√5 - 1) / (2 √5) ≈ 0.27639` (`main.tex:394`). -/
noncomputable def goldenBeta : ℝ :=
  (Real.sqrt 5 - 1) / (2 * Real.sqrt 5)

/-- Formula for `goldenBeta`. -/
theorem goldenBeta_eq : goldenBeta = (Real.sqrt 5 - 1) / (2 * Real.sqrt 5) := by rfl

/-- The truncated binomial tree size `f(s, m) = ∑_{i=0}^m C(s - m, i)` (`main.tex:385`). -/
def truncBinomCount (s m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m + 1), (s - m).choose i

/-- Formula for `truncBinomCount`. -/
theorem truncBinomCount_eq (s m : ℕ) :
    truncBinomCount s m = ∑ i ∈ Finset.range (m + 1), (s - m).choose i := by rfl

/-- At `m = 0`, `f(s, 0) = 1`. -/
@[simp]
theorem truncBinomCount_zero (s : ℕ) : truncBinomCount s 0 = 1 := by
  rw [truncBinomCount_eq]
  simp

/-- The maximum truncated binomial tree size `F(s) = max_{0 ≤ m ≤ s} f(s, m)`
(`main.tex:385`). -/
def maxTruncBinom (s : ℕ) : ℕ :=
  (Finset.range (s + 1)).sup (truncBinomCount s)

/-- `truncBinomCount s m ≤ maxTruncBinom s` for all `m ≤ s`. -/
theorem truncBinomCount_le_maxTruncBinom {s m : ℕ} (hm : m ≤ s) :
    truncBinomCount s m ≤ maxTruncBinom s :=
  Finset.le_sup (f := truncBinomCount s) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

/-- `maxTruncBinom s` is attained at some `m ≤ s`. -/
theorem exists_eq_maxTruncBinom (s : ℕ) :
    ∃ m ≤ s, truncBinomCount s m = maxTruncBinom s := by
  have hne : (Finset.range (s + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos s)⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range (s + 1)) hne (truncBinomCount s)
  exact ⟨m, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm), hmax.symm⟩

/-- Every `maxTruncBinom s` is at least `1`. -/
theorem one_le_maxTruncBinom (s : ℕ) : 1 ≤ maxTruncBinom s := by
  have h0 : truncBinomCount s 0 = 1 := by simp [truncBinomCount]
  rw [← h0]
  exact truncBinomCount_le_maxTruncBinom (Nat.zero_le s)

/-- Basic bounds on `Real.logb 2 Real.goldenRatio`: `0 < log₂ φ < 1`. -/
theorem logb_two_goldenRatio_pos : 0 < Real.logb 2 Real.goldenRatio :=
  Real.logb_pos (by norm_num) Real.one_lt_goldenRatio

/-- `Real.logb 2 Real.goldenRatio < 1`. -/
theorem logb_two_goldenRatio_lt_one : Real.logb 2 Real.goldenRatio < 1 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) Real.goldenRatio_pos, Real.rpow_one]
  exact Real.goldenRatio_lt_two

/-- `goldenAlpha > 0`. -/
theorem goldenAlpha_pos : 0 < goldenAlpha := by
  unfold goldenAlpha
  have hpos := logb_two_goldenRatio_pos
  have hlt := logb_two_goldenRatio_lt_one
  have : 1 < 1 / Real.logb 2 Real.goldenRatio := (one_lt_div hpos).mpr hlt
  linarith

/-- Key algebraic identity `1 / log₂ φ = goldenAlpha + 1`. -/
theorem one_div_logb_goldenRatio :
    1 / Real.logb 2 Real.goldenRatio = goldenAlpha + 1 := by
  unfold goldenAlpha
  ring

/-- Key algebraic identity `(1 - (1 + ε) log₂ φ) / (1 - log₂ φ) = 1 - ε / goldenAlpha`. -/
theorem exponent_identity (ε : ℝ) :
    (1 - (1 + ε) * Real.logb 2 Real.goldenRatio) / (1 - Real.logb 2 Real.goldenRatio) =
      1 - ε / goldenAlpha := by
  have hpos := logb_two_goldenRatio_pos
  have hlt := logb_two_goldenRatio_lt_one
  have ha := goldenAlpha_pos
  have h1 : 1 - Real.logb 2 Real.goldenRatio ≠ 0 := by linarith
  have h2 : Real.logb 2 Real.goldenRatio ≠ 0 := hpos.ne'
  have h3 : goldenAlpha ≠ 0 := ha.ne'
  unfold goldenAlpha at h3 ⊢
  field_simp [h1, h2, h3]
  ring

/-! ### Open Conjectures from Section 5 -/

/-- **Conjecture 1** (`main.tex:682-684`): For every `ε ∈ (0, α)`, every `n`-node graph with
broadcast time at most `(1 + ε) log₂ n` has at least `n + Ω̃(n^{1 - ε / α})` edges (where `Ω̃`
hides polylogarithmic factors in `n`). -/
def ConjectureOne : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < goldenAlpha →
    ∃ (c : ℝ) (k N : ℕ), 0 < c ∧ 2 ≤ N ∧
      ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
        (∃ t : ℕ, broadcastTime G ≤ (t : ℕ∞) ∧ (t : ℝ) ≤ (1 + ε) * Real.logb 2 n) →
        (n : ℝ) + c * (n : ℝ) ^ (1 - ε / goldenAlpha) / (Real.logb 2 n) ^ k ≤
          (G.edgeSet.ncard : ℝ)

/-- Characterization of `ConjectureOne`. -/
theorem conjectureOne_iff :
    ConjectureOne ↔
      ∀ ε : ℝ, 0 < ε → ε < goldenAlpha →
        ∃ (c : ℝ) (k N : ℕ), 0 < c ∧ 2 ≤ N ∧
          ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
            (∃ t : ℕ, broadcastTime G ≤ (t : ℕ∞) ∧ (t : ℝ) ≤ (1 + ε) * Real.logb 2 n) →
            (n : ℝ) + c * (n : ℝ) ^ (1 - ε / goldenAlpha) / (Real.logb 2 n) ^ k ≤
              (G.edgeSet.ncard : ℝ) := by
  rfl

/-- **Conjecture 2** (`main.tex:688-690`): For every integer `c ≥ 1`, every `n`-node graph with
broadcast time at most `⌈log₂ n⌉ + c` has at least `n + Ω(n)` edges. -/
def ConjectureTwo : Prop :=
  ∀ c : ℕ, 1 ≤ c →
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
      ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
        broadcastTime G ≤ (Nat.clog 2 n + c : ℕ) →
        (n : ℝ) + δ * (n : ℝ) ≤ (G.edgeSet.ncard : ℝ)

/-- Characterization of `ConjectureTwo`. -/
theorem conjectureTwo_iff :
    ConjectureTwo ↔
      ∀ c : ℕ, 1 ≤ c →
        ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
          ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
            broadcastTime G ≤ (Nat.clog 2 n + c : ℕ) →
            (n : ℝ) + δ * (n : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by
  rfl

end Papers.arxiv_2607_07260
