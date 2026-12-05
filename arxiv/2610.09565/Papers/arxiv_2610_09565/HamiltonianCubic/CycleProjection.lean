module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gutierrez, Grover Ugarte, "Dynamic
   Coloring and Graph Squares of Regular Graphs", arXiv:2610.09565,
   https://arxiv.org/abs/2610.09565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2610_09565.DiamondStructure.Lifting

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Matching
import TauCeti.Combinatorics.Enumerative.PerfectMatching
import TauCeti.Combinatorics.Graph.Regular

/-!
# Hamiltonian Cycle Projection on `triangleDiamondGraph`

This module formalizes the structural projection at the beginning of the proof of Theorem 8
(`\label{thm:ham-clawfree}`, `sections/cubic.tex`, lines 329--350): on any Hamiltonian
`triangleDiamondGraph H srcPort tgtPort diamondCount` over a finite, nonempty, loopless, `3`-regular
multigraph `H`:
1. Every nonempty diamond chain is traversed from one boundary port to the other.
2. Every triangle block `{x} × Fin 3` has two boundary ports `a_x, b_x` whose external edges are
   traversed by the Hamiltonian cycle and one unmatched port `c_x` whose external edge is not
   traversed (and has `diamondCount = 0`).
3. Contracting each diamond chain yields a single `2`-regular cycle $D = a_0 b_0 \dots a_{r-1}
   b_{r-1} a_0$ on the `2r` boundary ports together with a fixed-point-free involution
   `mate : Fin r → Fin r` pairing the `c_i` ports, identifying `triangleDiamondGraph H srcPort
   tgtPort (fun _ ↦ 0)` with `projectedBaseGraph r mate` (`2 ≤ r`, `2 ∣ r`).

## Main declarations

- `Papers.arxiv_2610_09565.projectedBaseGraph`: carrier on `Fin r × Fin 3` matching `hamBaseGraph`
  definitionally.
- `Papers.arxiv_2610_09565.exists_projectedBaseGraph_of_isHamiltonian`: produces `(r, mate)`
  (`2 ≤ r`, `2 ∣ r`) and `triangleDiamondGraph H srcPort tgtPort (fun _ ↦ 0) ≃g
  projectedBaseGraph r mate ...`.

## Source correspondence

Corresponds to `sections/cubic.tex` (lines 329--350).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09565

open SimpleGraph
open scoped Graph

section CycleProjection

/-- Canonical carrier for the `0`-diamond base graph on `Fin r × Fin 3` obtained after relabeling
vertices via `Fin r ≃ V(H)` (`(i, 0)` = $a_i$, `(i, 1)` = $b_i$, `(i, 2)` = $c_i$): matches
`hamBaseGraph` definitionally. -/
def projectedBaseGraph (r : ℕ) (mate : Fin r → Fin r)
    (hmate_invol : ∀ i, mate (mate i) = i) (hmate_ne : ∀ i, mate i ≠ i) :
    SimpleGraph (Fin r × Fin 3) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
      (u.2 = 1 ∧ v.2 = 0 ∧ v.1.1 = (u.1.1 + 1) % r) ∨
      (u.2 = 0 ∧ v.2 = 1 ∧ u.1.1 = (v.1.1 + 1) % r) ∨
      (u.2 = 2 ∧ v.2 = 2 ∧ v.1 = mate u.1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))
    · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, h3 ▸ (hmate_invol _).symm⟩))⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, h3⟩
    · exact h2 rfl
    · exact absurd (h1.symm.trans h2) (by decide)
    · exact absurd (h1.symm.trans h2) (by decide)
    · exact hmate_ne u.1 h3.symm⟩

/-- In `triangleDiamondGraph H srcPort tgtPort diamondCount`, any Hamiltonian cycle `p` traverses
both boundary edges `s(.inl (srcPort e), .inr ⟨e, 0, 0, hk⟩)` and
`s(.inr ⟨e, diamondCount e - 1, 3, _⟩, .inl (tgtPort e))` of every nonempty diamond chain `e`. -/
private lemma cycle_chain_both_boundaries {α β : Type*} {H : Graph α β} [Finite V(H)] [Finite E(H)]
    [DecidableEq V(H)] [DecidableEq E(H)]
    {srcPort tgtPort : E(H) → V(H) × Fin 3} {diamondCount : E(H) → ℕ}
    {z₀ : (V(H) × Fin 3) ⊕ TriangleDiamondNode H diamondCount}
    {p : (triangleDiamondGraph H srcPort tgtPort diamondCount).Walk z₀ z₀}
    (hp : p.IsHamiltonianCycle) (e : E(H)) (hk : 1 ≤ diamondCount e) :
    p.toSubgraph.Adj (.inl (srcPort e)) (.inr ⟨e, 0, 0, hk⟩) ∧
      p.toSubgraph.Adj (.inr ⟨e, diamondCount e - 1, 3, by omega⟩) (.inl (tgtPort e)) := by
  classical
  cases nonempty_fintype V(H)
  cases nonempty_fintype E(H)
  let TG := triangleDiamondGraph H srcPort tgtPort diamondCount
  let n₀ : TriangleDiamondNode H diamondCount := ⟨e, 0, 0, hk⟩
  let n₁ : TriangleDiamondNode H diamondCount := ⟨e, diamondCount e - 1, 3, by omega⟩
  let S : Set ((V(H) × Fin 3) ⊕ TriangleDiamondNode H diamondCount) :=
    {z | ∃ n : TriangleDiamondNode H diamondCount, n.edge = e ∧ z = .inr n}
  have hn₀_mem : (.inr n₀ : (V(H) × Fin 3) ⊕ _) ∈ S := ⟨n₀, rfl, rfl⟩
  have hout_mem : (.inl (srcPort e) : (V(H) × Fin 3) ⊕ _) ∉ S := by
    rintro ⟨_, _, h⟩; cases h
  let b₁ : Sym2 ((V(H) × Fin 3) ⊕ TriangleDiamondNode H diamondCount) :=
    s(.inl (srcPort e), .inr n₀)
  let b₂ : Sym2 ((V(H) × Fin 3) ⊕ TriangleDiamondNode H diamondCount) :=
    s(.inr n₁, .inl (tgtPort e))
  have hcut : ∀ {u v}, TG.Adj u v → u ∈ S → v ∉ S → s(u, v) = b₁ ∨ s(u, v) = b₂ := by
    rintro _ v huv ⟨n, rfl, rfl⟩ hv
    rcases v with q | m
    · simp only [TG, triangleDiamondGraph_adj_inr_inl] at huv
      rcases huv with ⟨rfl, hi0, hv0⟩ | ⟨rfl, hilast, hv3⟩
      · left
        have hn : n = n₀ := TriangleDiamondNode.ext rfl hi0 hv0
        rw [hn, Sym2.eq_swap]
      · right
        have hn : n = n₁ := TriangleDiamondNode.ext rfl (by dsimp only [n₁]; omega) hv3
        rw [hn]
    · simp only [TG, triangleDiamondGraph_adj_inr_inr] at huv
      exact absurd ⟨m, huv.1.symm, rfl⟩ hv
  have hcyc : p.toSubgraph.spanningCoe.IsCycles := hp.isCycle.isCycles_spanningCoe_toSubgraph
  have walk_cross : ∀ {u v} (w : TG.Walk u v) (s_forbid : Sym2 _),
      (∀ ed ∈ w.edges, ed ∈ p.toSubgraph.edgeSet ∧ ed ≠ s_forbid) →
      u ∈ S → v ∉ S → ∃ ed ∈ p.toSubgraph.edgeSet, (ed = b₁ ∨ ed = b₂) ∧ ed ≠ s_forbid := by
    intro u v w s_forbid hw hu hv
    induction w with
    | nil => exact absurd hu hv
    | @cons x y z hxy tail ih =>
      have hhead := hw s(x, y) List.mem_cons_self
      by_cases hy : y ∈ S
      · exact ih (fun ed hed ↦ hw ed (List.mem_cons_of_mem _ hed)) hy hv
      · exact ⟨s(x, y), hhead.1, hcut hxy hu hy, hhead.2⟩
  have hm1 : (.inr n₀ : (V(H) × Fin 3) ⊕ _) ∈ p.toSubgraph.verts :=
    p.mem_verts_toSubgraph.mpr (hp.mem_support _)
  have hm2 : (.inl (srcPort e) : (V(H) × Fin 3) ⊕ _) ∈ p.toSubgraph.verts :=
    p.mem_verts_toSubgraph.mpr (hp.mem_support _)
  obtain ⟨w_sub⟩ := p.toSubgraph_connected ⟨.inr n₀, hm1⟩ ⟨.inl (srcPort e), hm2⟩
  have hex_one : b₁ ∈ p.toSubgraph.edgeSet ∨ b₂ ∈ p.toSubgraph.edgeSet := by
    obtain ⟨ed, hed_mem, hed_or, _⟩ := walk_cross
      (w_sub.map (Subgraph.hom _))
      s(.inl (srcPort e), .inl (srcPort e))
      (fun ed hed ↦ by
        rw [Walk.edges_map, List.mem_map] at hed
        obtain ⟨ed', hed'_mem, rfl⟩ := hed
        induction ed' using Sym2.ind with
        | h a b =>
          have hab : p.toSubgraph.coe.Adj a b := w_sub.adj_of_mem_edges hed'_mem
          have hab' : p.toSubgraph.Adj a.1 b.1 := hab
          refine ⟨hab', fun heq ↦ ?_⟩
          change s(a.1, b.1) = s(.inl (srcPort e), .inl (srcPort e)) at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hab'.ne (h1.trans h2.symm))
      hn₀_mem hout_mem
    rcases hed_or with rfl | rfl
    · exact Or.inl hed_mem
    · exact Or.inr hed_mem
  have other_of_one : ∀ {u v}, s(u, v) = b₁ ∨ s(u, v) = b₂ →
      p.toSubgraph.Adj u v → u ∈ S → v ∉ S →
      ∃ ed ∈ p.toSubgraph.edgeSet, (ed = b₁ ∨ ed = b₂) ∧ ed ≠ s(u, v) := by
    intro u v _ huv hu hv
    have hr := hcyc.reachable_deleteEdges (v := u) (w := v) huv
    obtain ⟨w₁⟩ := hr
    have hle_del : p.toSubgraph.spanningCoe.deleteEdges {s(u, v)} ≤ TG :=
      le_trans (SimpleGraph.deleteEdges_le _) p.toSubgraph.spanningCoe_le
    exact walk_cross
      (w₁.mapLe hle_del)
      s(u, v)
      (fun ed hed ↦ by
        rw [Walk.mapLe, Walk.edges_map, List.mem_map] at hed
        obtain ⟨ed', hed'_mem, rfl⟩ := hed
        induction ed' using Sym2.ind with
        | h a b =>
          have hab := w₁.adj_of_mem_edges hed'_mem
          rw [deleteEdges_adj, Set.mem_singleton_iff] at hab
          exact ⟨hab.1, hab.2⟩)
      hu hv
  rcases hex_one with hb₁ | hb₂
  · have hadj₁ : p.toSubgraph.Adj (.inr n₀) (.inl (srcPort e)) :=
      (p.toSubgraph.mem_edgeSet.mp hb₁).symm
    obtain ⟨ed, hed_mem, hed_or, hed_ne⟩ := other_of_one (Or.inl Sym2.eq_swap)
      hadj₁ hn₀_mem hout_mem
    rw [Sym2.eq_swap] at hed_ne
    have hed_b₂ : ed = b₂ := hed_or.resolve_left hed_ne
    rw [hed_b₂] at hed_mem
    exact ⟨hadj₁.symm, p.toSubgraph.mem_edgeSet.mp hed_mem⟩
  · have hadj₂ : p.toSubgraph.Adj (.inr n₁) (.inl (tgtPort e)) :=
      p.toSubgraph.mem_edgeSet.mp hb₂
    have hn₁_mem : (.inr n₁ : (V(H) × Fin 3) ⊕ _) ∈ S := ⟨n₁, rfl, rfl⟩
    have htgt_out : (.inl (tgtPort e) : (V(H) × Fin 3) ⊕ _) ∉ S := by
      rintro ⟨_, _, h⟩; cases h
    obtain ⟨ed, hed_mem, hed_or, hed_ne⟩ := other_of_one (Or.inr rfl)
      hadj₂ hn₁_mem htgt_out
    have hed_b₁ : ed = b₁ := hed_or.resolve_right hed_ne
    rw [hed_b₁] at hed_mem
    exact ⟨p.toSubgraph.mem_edgeSet.mp hed_mem, hadj₂⟩

/-- Projecting a Hamiltonian cycle of `triangleDiamondGraph H srcPort tgtPort diamondCount` (with
`H` finite, nonempty, loopless, and `3`-regular) yields an even `r ≥ 2`, a fixed-point-free
involution `mate : Fin r → Fin r`, and a graph isomorphism
`triangleDiamondGraph H srcPort tgtPort (fun _ ↦ 0) ≃g projectedBaseGraph r mate ...`. -/
theorem exists_projectedBaseGraph_of_isHamiltonian {α β : Type*} {H : Graph α β}
    [Finite V(H)] [Finite E(H)] (hneV : Nonempty V(H)) (hloopless : H.Loopless)
    (hdeg : ∀ x ∈ V(H), H.degree x = 3)
    {srcPort tgtPort : E(H) → V(H) × Fin 3} {diamondCount : E(H) → ℕ}
    (hlink : ∀ e : E(H), H.IsLink e.1 (srcPort e).1.1 (tgtPort e).1.1)
    (hsrc_ne_tgt : ∀ e : E(H), srcPort e ≠ tgtPort e)
    (hsrc_inj : ∀ e₁ e₂ : E(H), srcPort e₁ = srcPort e₂ → e₁ = e₂)
    (htgt_inj : ∀ e₁ e₂ : E(H), tgtPort e₁ = tgtPort e₂ → e₁ = e₂)
    (hsrc_ne_tgt2 : ∀ e₁ e₂ : E(H), srcPort e₁ ≠ tgtPort e₂)
    (hHam : ∀ [Fintype ((V(H) × Fin 3) ⊕ TriangleDiamondNode H diamondCount)]
      [DecidableEq ((V(H) × Fin 3) ⊕ TriangleDiamondNode H diamondCount)],
      (triangleDiamondGraph H srcPort tgtPort diamondCount).IsHamiltonian) :
    ∃ (r : ℕ) (mate : Fin r → Fin r) (hmate_invol : ∀ i, mate (mate i) = i)
      (hmate_ne : ∀ i, mate i ≠ i),
      2 ≤ r ∧ 2 ∣ r ∧
        Nonempty (triangleDiamondGraph H srcPort tgtPort (fun _ ↦ 0) ≃g
          projectedBaseGraph r mate hmate_invol hmate_ne) := by
  classical
  cases nonempty_fintype V(H)
  cases nonempty_fintype E(H)
  cases nonempty_fintype ((V(H) × Fin 3) ⊕ TriangleDiamondNode H diamondCount)
  let TG := triangleDiamondGraph H srcPort tgtPort diamondCount
  obtain ⟨x_init⟩ := hneV
  have h01_3 : (0 : Fin 3) ≠ 1 := by decide
  have hTG_nt : Nontrivial ((V(H) × Fin 3) ⊕ TriangleDiamondNode H diamondCount) :=
    ⟨.inl (x_init, 0), .inl (x_init, 1), fun h ↦ h01_3 (congrArg Prod.snd (Sum.inl.inj h))⟩
  obtain ⟨p, hp⟩ := (hHam).exists_isHamiltonianCycle (.inl (x_init, 0))
  let pEdge : V(H) × Fin 3 → E(H) := fun q ↦
    (exists_unique_port_edge_of_cubic hdeg hlink hsrc_inj htgt_inj hsrc_ne_tgt2 q).choose
  have hpEdge_spec : ∀ q, q = srcPort (pEdge q) ∨ q = tgtPort (pEdge q) := fun q ↦
    (exists_unique_port_edge_of_cubic hdeg hlink hsrc_inj htgt_inj hsrc_ne_tgt2 q).choose_spec.1
  have hpEdge_uniq : ∀ q e, (q = srcPort e ∨ q = tgtPort e) → e = pEdge q := fun q e he ↦
    (exists_unique_port_edge_of_cubic hdeg hlink hsrc_inj htgt_inj hsrc_ne_tgt2 q).choose_spec.2
      e he
  let otherPort : V(H) × Fin 3 → V(H) × Fin 3 := fun q ↦
    if q = srcPort (pEdge q) then tgtPort (pEdge q) else srcPort (pEdge q)
  have hother_of_src : ∀ {q : V(H) × Fin 3}, q = srcPort (pEdge q) →
      otherPort q = tgtPort (pEdge q) := by
    intro q hq; dsimp only [otherPort]; simp only [← hq, ↓reduceIte]
  have hother_of_tgt : ∀ {q : V(H) × Fin 3}, q = tgtPort (pEdge q) →
      otherPort q = srcPort (pEdge q) := by
    intro q hq
    have hns : q ≠ srcPort (pEdge q) := fun h ↦ hsrc_ne_tgt (pEdge q) (h.symm.trans hq)
    dsimp only [otherPort]; simp only [hns, ↓reduceIte]
  have hnloop_edge : ∀ e : E(H), (srcPort e).1 ≠ (tgtPort e).1 := fun e heq ↦ by
    have hl := hlink e
    rw [congrArg Subtype.val heq, Graph.isLink_self_iff] at hl
    exact hloopless.not_isLoopAt _ _ hl
  have hother_fst_ne : ∀ q : V(H) × Fin 3, (otherPort q).1 ≠ q.1 := fun q ↦ by
    rcases hpEdge_spec q with hq | hq
    · rw [hother_of_src hq]
      exact fun h ↦ hnloop_edge (pEdge q) ((congrArg Prod.fst hq).symm.trans h.symm)
    · rw [hother_of_tgt hq]
      exact fun h ↦ hnloop_edge (pEdge q) (h.trans (congrArg Prod.fst hq))
  have hother_invol : ∀ q, pEdge (otherPort q) = pEdge q ∧ otherPort (otherPort q) = q :=
    fun q ↦ by
    rcases hpEdge_spec q with hq | hq
    · have ho := hother_of_src hq
      have heo : pEdge (otherPort q) = pEdge q := (hpEdge_uniq _ (pEdge q) (Or.inr ho)).symm
      refine ⟨heo, ?_⟩
      rw [hother_of_tgt (ho.trans (congrArg tgtPort heo.symm)), heo]; exact hq.symm
    · have ho := hother_of_tgt hq
      have heo : pEdge (otherPort q) = pEdge q := (hpEdge_uniq _ (pEdge q) (Or.inl ho)).symm
      refine ⟨heo, ?_⟩
      rw [hother_of_src (ho.trans (congrArg srcPort heo.symm)), heo]; exact hq.symm
  have hcardV_ge2 : 2 ≤ Fintype.card V(H) :=
    Fintype.one_lt_card_iff.mpr ⟨(otherPort (x_init, 0)).1, x_init, hother_fst_ne (x_init, 0)⟩
  let extNbr : V(H) × Fin 3 → (V(H) × Fin 3) ⊕ TriangleDiamondNode H diamondCount := fun q ↦
    if hk : 1 ≤ diamondCount (pEdge q) then
      if q = srcPort (pEdge q) then .inr ⟨pEdge q, 0, 0, hk⟩
      else .inr ⟨pEdge q, diamondCount (pEdge q) - 1, 3, by omega⟩
    else .inl (otherPort q)
  have hextNbr_spec : ∀ q : V(H) × Fin 3,
      TG.Adj (.inl q) (extNbr q) ∧ (∀ j : Fin 3, extNbr q ≠ .inl (q.1, j)) ∧
      ∀ z, TG.Adj (.inl q) z → (∀ j : Fin 3, z ≠ .inl (q.1, j)) → z = extNbr q := by
    intro q
    by_cases hk : 1 ≤ diamondCount (pEdge q)
    · rcases hpEdge_spec q with hq | hq
      · have heq : extNbr q = .inr ⟨pEdge q, 0, 0, hk⟩ := by simp [extNbr, hk, ← hq]
        rw [heq]
        refine ⟨Or.inl ⟨hq, rfl, rfl⟩, fun _ ↦ Sum.inr_ne_inl, fun z hz hzj ↦ ?_⟩
        rcases z with q' | n
        · rcases hz.2 with ⟨h1, _⟩ | ⟨e, he0, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · exact absurd (congrArg Sum.inl (Prod.ext h1.symm rfl) :
              (.inl q' : (V(H) × Fin 3) ⊕ _) = .inl (q.1, q'.2)) (hzj q'.2)
          · have hee := hpEdge_uniq q e (Or.inl h1); subst hee; omega
          · have hee := hpEdge_uniq q e (Or.inr h1); subst hee; omega
        · rcases hz with ⟨h1, hi0, hv0⟩ | ⟨h1, _, _⟩
          · have hee := hpEdge_uniq q n.edge (Or.inl h1)
            exact congrArg Sum.inr (TriangleDiamondNode.ext hee hi0 hv0)
          · exact absurd (hq.symm.trans h1) (hsrc_ne_tgt2 _ _)
      · have hns : q ≠ srcPort (pEdge q) := fun h ↦ hsrc_ne_tgt (pEdge q) (h.symm.trans hq)
        have heq : extNbr q = .inr ⟨pEdge q, diamondCount (pEdge q) - 1, 3, by omega⟩ := by
          simp [extNbr, hk, hns]
        rw [heq]
        refine ⟨Or.inr ⟨hq, by dsimp only; omega, rfl⟩, fun _ ↦ Sum.inr_ne_inl,
          fun z hz hzj ↦ ?_⟩
        rcases z with q' | n
        · rcases hz.2 with ⟨h1, _⟩ | ⟨e, he0, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · exact absurd (congrArg Sum.inl (Prod.ext h1.symm rfl) :
              (.inl q' : (V(H) × Fin 3) ⊕ _) = .inl (q.1, q'.2)) (hzj q'.2)
          · have hee := hpEdge_uniq q e (Or.inl h1); subst hee; omega
          · have hee := hpEdge_uniq q e (Or.inr h1); subst hee; omega
        · rcases hz with ⟨h1, _, _⟩ | ⟨h1, hilast, hv3⟩
          · exact absurd (h1.symm.trans hq) (hsrc_ne_tgt2 _ _)
          · have hee := hpEdge_uniq q n.edge (Or.inr h1)
            exact congrArg Sum.inr (TriangleDiamondNode.ext hee
              (by dsimp only; rw [← hee]; omega) hv3)
    · have hk0 : diamondCount (pEdge q) = 0 := by omega
      have heq : extNbr q = .inl (otherPort q) := by simp [extNbr, hk]
      rw [heq]
      have hadj : TG.Adj (.inl q) (.inl (otherPort q)) := by
        refine ⟨fun h ↦ (hother_fst_ne q) (congrArg Prod.fst h).symm, Or.inr ⟨pEdge q, hk0, ?_⟩⟩
        rcases hpEdge_spec q with hq | hq
        · exact Or.inl ⟨hq, hother_of_src hq⟩
        · exact Or.inr ⟨hq, hother_of_tgt hq⟩
      refine ⟨hadj, fun j h ↦ hother_fst_ne q (Prod.mk.inj (Sum.inl.inj h)).1,
        fun z hz hzj ↦ ?_⟩
      rcases z with q' | n
      · rcases hz.2 with ⟨h1, _⟩ | ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact absurd (congrArg Sum.inl (Prod.ext h1.symm rfl) :
            (.inl q' : (V(H) × Fin 3) ⊕ _) = .inl (q.1, q'.2)) (hzj q'.2)
        · have hee := hpEdge_uniq q e (Or.inl h1); subst hee
          rw [hother_of_src h1, h2]
        · have hee := hpEdge_uniq q e (Or.inr h1); subst hee
          rw [hother_of_tgt h1, h2]
      · rcases hz with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hee := hpEdge_uniq q n.edge (Or.inl h1)
          have hlt := n.idx_lt; rw [hee] at hlt; omega
        · have hee := hpEdge_uniq q n.edge (Or.inr h1)
          have hlt := n.idx_lt; rw [hee] at hlt; omega
  have hext_symm : ∀ q : V(H) × Fin 3,
      p.toSubgraph.Adj (.inl q) (extNbr q) →
        p.toSubgraph.Adj (.inl (otherPort q)) (extNbr (otherPort q)) := by
    intro q huse
    by_cases hk : 1 ≤ diamondCount (pEdge q)
    · have hboth := cycle_chain_both_boundaries hp (pEdge q) hk
      have heo := (hother_invol q).1
      have hk_o : 1 ≤ diamondCount (pEdge (otherPort q)) := heo ▸ hk
      rcases hpEdge_spec q with hq | hq
      · have ho := hother_of_src hq
        have ho' : otherPort q = tgtPort (pEdge (otherPort q)) :=
          ho.trans (congrArg tgtPort heo.symm)
        have hns : otherPort q ≠ srcPort (pEdge (otherPort q)) := fun h ↦
          hsrc_ne_tgt _ (h.symm.trans ho')
        have hext_o : extNbr (otherPort q) =
            .inr ⟨pEdge (otherPort q), diamondCount (pEdge (otherPort q)) - 1, 3, by omega⟩ := by
          simp [extNbr, hk_o, hns]
        rw [hext_o]
        have hn_eq : (⟨pEdge (otherPort q), diamondCount (pEdge (otherPort q)) - 1, 3, by omega⟩ :
            TriangleDiamondNode H diamondCount) =
            ⟨pEdge q, diamondCount (pEdge q) - 1, 3, by omega⟩ :=
          TriangleDiamondNode.ext heo (by dsimp only; rw [heo]) rfl
        rw [hn_eq, ho]; exact hboth.2.symm
      · have ho := hother_of_tgt hq
        have ho' : otherPort q = srcPort (pEdge (otherPort q)) :=
          ho.trans (congrArg srcPort heo.symm)
        have hext_o : extNbr (otherPort q) = .inr ⟨pEdge (otherPort q), 0, 0, hk_o⟩ := by
          simp [extNbr, hk_o, ← ho']
        rw [hext_o]
        have hn_eq : (⟨pEdge (otherPort q), 0, 0, hk_o⟩ : TriangleDiamondNode H diamondCount) =
            ⟨pEdge q, 0, 0, hk⟩ :=
          TriangleDiamondNode.ext heo rfl rfl
        rw [hn_eq, ho]; exact hboth.1
    · have heo := (hother_invol q).1
      have hk_o : ¬ 1 ≤ diamondCount (pEdge (otherPort q)) := heo ▸ hk
      have he1 : extNbr q = .inl (otherPort q) := by simp [extNbr, hk]
      have he2 : extNbr (otherPort q) = .inl q := by simp [extNbr, hk_o, (hother_invol q).2]
      rw [he1] at huse; rw [he2]; exact huse.symm
  have htri_deg : ∀ x : V(H), ∃! c : Fin 3, ¬ p.toSubgraph.Adj (.inl (x, c)) (extNbr (x, c)) := by
    intro x
    have hTG_nbrs : ∀ j : Fin 3, ∀ z, TG.Adj (.inl (x, j)) z ↔
        z = .inl (x, j + 1) ∨ z = .inl (x, j + 2) ∨ z = extNbr (x, j) := by
      intro j z
      constructor
      · intro hz
        by_cases hin : ∃ k : Fin 3, z = .inl (x, k)
        · obtain ⟨k, rfl⟩ := hin
          have hjk : j ≠ k := fun h ↦ hz.ne (by rw [h])
          fin_cases j <;> fin_cases k <;>
            first | exact absurd rfl hjk | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
        · push Not at hin
          exact Or.inr (Or.inr ((hextNbr_spec (x, j)).2.2 z hz hin))
      · rintro (rfl | rfl | rfl)
        · have hne : j ≠ j + 1 := by fin_cases j <;> decide
          exact ⟨fun h ↦ hne (congrArg Prod.snd h), Or.inl ⟨rfl, hne⟩⟩
        · have hne : j ≠ j + 2 := by fin_cases j <;> decide
          exact ⟨fun h ↦ hne (congrArg Prod.snd h), Or.inl ⟨rfl, hne⟩⟩
        · exact (hextNbr_spec (x, j)).1
    have hp_deg2 : ∀ j : Fin 3,
        (p.toSubgraph.neighborSet (.inl (x, j))).ncard = 2 := fun j ↦
      hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support _)
    have h3_dist : ∀ j : Fin 3,
        (.inl (x, j + 1) : (V(H) × Fin 3) ⊕ TriangleDiamondNode H diamondCount) ≠ .inl (x, j + 2) ∧
        .inl (x, j + 1) ≠ extNbr (x, j) ∧ .inl (x, j + 2) ≠ extNbr (x, j) := fun j ↦
      ⟨fun h ↦ by have h2 := (Prod.mk.inj (Sum.inl.inj h)).2; fin_cases j <;> simp at h2,
        ((hextNbr_spec (x, j)).2.1 (j + 1)).symm,
        ((hextNbr_spec (x, j)).2.1 (j + 2)).symm⟩
    have hno_ext_iff : ∀ j : Fin 3,
        ¬ p.toSubgraph.Adj (.inl (x, j)) (extNbr (x, j)) ↔
          p.toSubgraph.Adj (.inl (x, j)) (.inl (x, j + 1)) ∧
            p.toSubgraph.Adj (.inl (x, j)) (.inl (x, j + 2)) := by
      intro j
      obtain ⟨hd12, hd13, hd23⟩ := h3_dist j
      have hsub3 : p.toSubgraph.neighborSet (.inl (x, j)) ⊆
          {.inl (x, j + 1), .inl (x, j + 2), extNbr (x, j)} := fun z hz ↦
        (hTG_nbrs j z).mp hz.adj_sub
      have hcard2 := hp_deg2 j
      constructor
      · intro hnot
        have hsub2 : p.toSubgraph.neighborSet (.inl (x, j)) ⊆
            {.inl (x, j + 1), .inl (x, j + 2)} := fun z hz ↦ by
          rcases hsub3 hz with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hz hnot
        have heq2 : p.toSubgraph.neighborSet (.inl (x, j)) =
            {.inl (x, j + 1), .inl (x, j + 2)} :=
          Set.eq_of_subset_of_ncard_le hsub2
            (by rw [Set.ncard_pair hd12, hcard2]) (Set.toFinite _)
        have hm1 : (.inl (x, j + 1) : (V(H) × Fin 3) ⊕ _) ∈
            p.toSubgraph.neighborSet (.inl (x, j)) := by
          rw [heq2]; exact Set.mem_insert _ _
        have hm2 : (.inl (x, j + 2) : (V(H) × Fin 3) ⊕ _) ∈
            p.toSubgraph.neighborSet (.inl (x, j)) := by
          rw [heq2]; exact Set.mem_insert_of_mem _ rfl
        exact ⟨hm1, hm2⟩
      · rintro ⟨ha1, ha2⟩ ha3
        have hsub_all : ({.inl (x, j + 1), .inl (x, j + 2), extNbr (x, j)} : Set _) ⊆
            p.toSubgraph.neighborSet (.inl (x, j)) := by
          rintro z (rfl | rfl | rfl); exacts [ha1, ha2, ha3]
        have hle := Set.ncard_le_ncard hsub_all (Set.toFinite _)
        have hc3 : ({.inl (x, j + 1), .inl (x, j + 2), extNbr (x, j)} : Set _).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem, Set.ncard_pair hd23]
          simp [hd12, hd13]
        omega
    let a01 := p.toSubgraph.Adj (.inl (x, 0)) (.inl (x, 1))
    let a12 := p.toSubgraph.Adj (.inl (x, 1)) (.inl (x, 2))
    let a20 := p.toSubgraph.Adj (.inl (x, 2)) (.inl (x, 0))
    have hnot_all3 : ¬ (a01 ∧ a12 ∧ a20) := by
      rintro ⟨h01, h12, h20⟩
      have hno0 : ¬ p.toSubgraph.Adj (.inl (x, 0)) (extNbr (x, 0)) :=
        (hno_ext_iff 0).mpr ⟨h01, h20.symm⟩
      have hno1 : ¬ p.toSubgraph.Adj (.inl (x, 1)) (extNbr (x, 1)) :=
        (hno_ext_iff 1).mpr ⟨h12, h01.symm⟩
      have hno2 : ¬ p.toSubgraph.Adj (.inl (x, 2)) (extNbr (x, 2)) :=
        (hno_ext_iff 2).mpr ⟨h20, h12.symm⟩
      have hstay : ∀ {u v} (w : p.toSubgraph.coe.Walk u v),
          (∃ j : Fin 3, u.1 = .inl (x, j)) → ∃ k : Fin 3, v.1 = .inl (x, k) := by
        intro u v w hu
        induction w with
        | nil => exact hu
        | @cons u₁ u₂ u₃ hadj tail ih =>
          obtain ⟨j, hj⟩ := hu
          have hadj' : p.toSubgraph.Adj (.inl (x, j)) u₂.1 := hj ▸ hadj
          rcases (hTG_nbrs j u₂.1).mp hadj'.adj_sub with hu₂ | hu₂ | hu₂
          · exact ih ⟨j + 1, hu₂⟩
          · exact ih ⟨j + 2, hu₂⟩
          · rw [hu₂] at hadj'
            fin_cases j
            · exact absurd hadj' hno0
            · exact absurd hadj' hno1
            · exact absurd hadj' hno2
      let y := (otherPort (x, 0)).1
      have hy_ne : y ≠ x := hother_fst_ne (x, 0)
      have hm_x : (.inl (x, 0) : (V(H) × Fin 3) ⊕ _) ∈ p.toSubgraph.verts :=
        p.mem_verts_toSubgraph.mpr (hp.mem_support _)
      have hm_y : (.inl (y, 0) : (V(H) × Fin 3) ⊕ _) ∈ p.toSubgraph.verts :=
        p.mem_verts_toSubgraph.mpr (hp.mem_support _)
      obtain ⟨w_xy⟩ := p.toSubgraph_connected ⟨.inl (x, 0), hm_x⟩ ⟨.inl (y, 0), hm_y⟩
      obtain ⟨k, hk_eq⟩ := hstay w_xy ⟨0, rfl⟩
      exact hy_ne (Prod.mk.inj (Sum.inl.inj hk_eq)).1
    have hat_least_one_int : ∀ j : Fin 3,
        p.toSubgraph.Adj (.inl (x, j)) (.inl (x, j + 1)) ∨
          p.toSubgraph.Adj (.inl (x, j)) (.inl (x, j + 2)) := by
      intro j
      by_contra hnone; push Not at hnone
      have hsub1 : p.toSubgraph.neighborSet (.inl (x, j)) ⊆ {extNbr (x, j)} := fun z hz ↦ by
        rcases (hTG_nbrs j z).mp hz.adj_sub with rfl | rfl | rfl
        · exact absurd hz hnone.1
        · exact absurd hz hnone.2
        · rfl
      have hle := Set.ncard_le_ncard hsub1 (Set.toFinite _)
      rw [hp_deg2 j, Set.ncard_singleton] at hle; omega
    have h0_or : a01 ∨ p.toSubgraph.Adj (.inl (x, 0)) (.inl (x, 2)) := hat_least_one_int 0
    have h1_or : a12 ∨ p.toSubgraph.Adj (.inl (x, 1)) (.inl (x, 0)) := hat_least_one_int 1
    have h2_or : a20 ∨ p.toSubgraph.Adj (.inl (x, 2)) (.inl (x, 1)) := hat_least_one_int 2
    have h0_iff : ¬ p.toSubgraph.Adj (.inl (x, 0)) (extNbr (x, 0)) ↔ a01 ∧ a20 := by
      rw [hno_ext_iff 0]; exact and_congr_right fun _ ↦ p.toSubgraph.adj_comm _ _
    have h1_iff : ¬ p.toSubgraph.Adj (.inl (x, 1)) (extNbr (x, 1)) ↔ a12 ∧ a01 := by
      rw [hno_ext_iff 1]; exact and_congr_right fun _ ↦ p.toSubgraph.adj_comm _ _
    have h2_iff : ¬ p.toSubgraph.Adj (.inl (x, 2)) (extNbr (x, 2)) ↔ a20 ∧ a12 := by
      rw [hno_ext_iff 2]; exact and_congr_right fun _ ↦ p.toSubgraph.adj_comm _ _
    by_cases ha01 : a01 <;> by_cases ha12 : a12 <;> by_cases ha20 : a20
    · exact absurd ⟨ha01, ha12, ha20⟩ hnot_all3
    · refine ⟨1, h1_iff.mpr ⟨ha12, ha01⟩, fun c hc ↦ ?_⟩
      fin_cases c
      · exact absurd (h0_iff.mp hc).2 ha20
      · rfl
      · exact absurd (h2_iff.mp hc).1 ha20
    · refine ⟨0, h0_iff.mpr ⟨ha01, ha20⟩, fun c hc ↦ ?_⟩
      fin_cases c
      · rfl
      · exact absurd (h1_iff.mp hc).1 ha12
      · exact absurd (h2_iff.mp hc).2 ha12
    · exfalso; rcases h2_or with h | h <;> [exact ha20 h; exact ha12 h.symm]
    · refine ⟨2, h2_iff.mpr ⟨ha20, ha12⟩, fun c hc ↦ ?_⟩
      fin_cases c
      · exact absurd (h0_iff.mp hc).1 ha01
      · exact absurd (h1_iff.mp hc).2 ha01
      · rfl
    · exfalso; rcases h0_or with h | h <;> [exact ha01 h; exact ha20 h.symm]
    · exfalso; rcases h1_or with h | h <;> [exact ha12 h; exact ha01 h.symm]
    · exfalso; rcases h0_or with h | h <;> [exact ha01 h; exact ha20 h.symm]
  let cPort : V(H) → Fin 3 := fun x ↦ (htri_deg x).choose
  have hcPort_not : ∀ x : V(H), ¬ p.toSubgraph.Adj (.inl (x, cPort x)) (extNbr (x, cPort x)) :=
    fun x ↦ (htri_deg x).choose_spec.1
  have hcPort_uniq : ∀ (x : V(H)) (j : Fin 3),
      ¬ p.toSubgraph.Adj (.inl (x, j)) (extNbr (x, j)) → j = cPort x :=
    fun x j hj ↦ (htri_deg x).choose_spec.2 j hj
  have hother_cPort : ∀ x : V(H),
      (otherPort (x, cPort x)).2 = cPort (otherPort (x, cPort x)).1 := by
    intro x; apply hcPort_uniq; intro h_use
    have h_back := hext_symm (otherPort (x, cPort x)) h_use
    rw [(hother_invol (x, cPort x)).2] at h_back
    exact hcPort_not x h_back
  have hother_ne_cPort : ∀ q : V(H) × Fin 3, q.2 ≠ cPort q.1 →
      (otherPort q).2 ≠ cPort (otherPort q).1 := by
    intro q hne heq
    apply hne
    have h1 := hother_cPort (otherPort q).1
    have hpair : ((otherPort q).1, cPort (otherPort q).1) = otherPort q := Prod.ext rfl heq.symm
    rw [hpair, (hother_invol q).2] at h1
    exact h1
  -- Construct the 2-regular contracted cycle graph D_graph on P_cyc := {q // q.2 ≠ cPort q.1}
  let P_cyc := {q : V(H) × Fin 3 // q.2 ≠ cPort q.1}
  let D_graph : SimpleGraph P_cyc :=
    { Adj := fun u v ↦ (u.1.1 = v.1.1 ∧ u.1.2 ≠ v.1.2) ∨ v.1 = otherPort u.1
      symm := ⟨fun u v h ↦ by
        rcases h with ⟨h1, h2⟩ | h
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr (by rw [h, (hother_invol u.1).2])⟩
      loopless := ⟨fun u h ↦ by
        rcases h with ⟨_, h2⟩ | h
        · exact h2 rfl
        · exact hother_fst_ne u.1 (congrArg Prod.fst h).symm⟩ }
  -- Every vertex u : P_cyc has unique internal neighbor intPartner u and external extPartner u
  let intPartner : P_cyc → P_cyc := fun ⟨⟨x, j⟩, hj⟩ ↦
    if h1 : j + 1 ≠ cPort x then ⟨(x, j + 1), h1⟩
    else ⟨(x, j + 2), by
      have hc := not_not.mp h1
      intro h2; have h12 : j + 1 = j + 2 := hc.trans h2.symm
      fin_cases j <;> simp at h12⟩
  let extPartner : P_cyc → P_cyc := fun u ↦ ⟨otherPort u.1, hother_ne_cPort u.1 u.2⟩
  have hfin3_uniq1 : ∀ j k c : Fin 3, j ≠ c → k ≠ c → j + 1 ≠ c → k ≠ j → k = j + 1 := by decide
  have hfin3_uniq2 : ∀ j k c : Fin 3, j ≠ c → k ≠ c → ¬ j + 1 ≠ c → k ≠ j → k = j + 2 := by
    decide
  have hfin3_other : ∀ j c : Fin 3, j ≠ c → j ≠ c + 1 → j = c + 2 := by decide
  have hintPartner_spec : ∀ u : P_cyc,
      (intPartner u).1.1 = u.1.1 ∧ (intPartner u).1.2 ≠ u.1.2 ∧
      ∀ v : P_cyc, v.1.1 = u.1.1 → v.1.2 ≠ u.1.2 → v = intPartner u := by
    rintro ⟨⟨x, j⟩, hj⟩
    dsimp only [intPartner]
    split_ifs with h1
    · refine ⟨rfl, fun h ↦ by fin_cases j <;> simp at h, fun ⟨⟨y, k⟩, hk⟩ hy hjk ↦ ?_⟩
      dsimp only at hy hjk hk hj; subst hy
      exact Subtype.ext (Prod.ext rfl (hfin3_uniq1 j k (cPort y) hj hk h1 hjk))
    · refine ⟨rfl, fun h ↦ by fin_cases j <;> simp at h, fun ⟨⟨y, k⟩, hk⟩ hy hjk ↦ ?_⟩
      dsimp only at hy hjk hk hj; subst hy
      exact Subtype.ext (Prod.ext rfl (hfin3_uniq2 j k (cPort y) hj hk h1 hjk))
  have hint_ne_ext : ∀ u : P_cyc, intPartner u ≠ extPartner u := fun u h ↦ by
    have h1 : (intPartner u).1.1 = (extPartner u).1.1 := congrArg (Prod.fst ∘ Subtype.val) h
    rw [(hintPartner_spec u).1] at h1
    exact hother_fst_ne u.1 h1.symm
  have hD_nbrSet : ∀ u : P_cyc, D_graph.neighborSet u = {intPartner u, extPartner u} := by
    intro u; ext v
    simp only [D_graph, mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · exact Or.inl ((hintPartner_spec u).2.2 v h1.symm h2.symm)
      · exact Or.inr (Subtype.ext h)
    · rintro (rfl | rfl)
      · exact Or.inl ⟨(hintPartner_spec u).1.symm, (hintPartner_spec u).2.1.symm⟩
      · exact Or.inr rfl
  have hD_isCycles : D_graph.IsCycles := fun u _ ↦ by
    rw [hD_nbrSet u, Set.ncard_pair (hint_ne_ext u)]
  have hc_succ_ne : ∀ c : Fin 3, c + 1 ≠ c := by decide
  have hc_add2_ne : ∀ c : Fin 3, c + 2 ≠ c := by decide
  have hc_add2_ne_succ : ∀ c : Fin 3, c + 2 ≠ c + 1 := by decide
  have hchain_src_cyc : ∀ n : TriangleDiamondNode H diamondCount,
      (srcPort n.edge).2 ≠ cPort (srcPort n.edge).1 := by
    intro n heq
    have hk : 1 ≤ diamondCount n.edge := by have := n.idx_lt; omega
    have hboth := cycle_chain_both_boundaries hp n.edge hk
    have hpe : pEdge (srcPort n.edge) = n.edge := (hpEdge_uniq _ n.edge (Or.inl rfl)).symm
    apply hcPort_not (srcPort n.edge).1
    have hq_eq : ((srcPort n.edge).1, cPort (srcPort n.edge).1) = srcPort n.edge :=
      Prod.ext rfl heq.symm
    have hadj_src : p.toSubgraph.Adj (.inl (srcPort n.edge)) (extNbr (srcPort n.edge)) := by
      have hk' : 1 ≤ diamondCount (pEdge (srcPort n.edge)) := by rw [hpe]; exact hk
      have hs_eq : srcPort n.edge = srcPort (pEdge (srcPort n.edge)) := congrArg srcPort hpe.symm
      have hext : extNbr (srcPort n.edge) = .inr ⟨pEdge (srcPort n.edge), 0, 0, hk'⟩ := by
        dsimp only [extNbr]; split_ifs; rfl
      have hn_eq : (⟨pEdge (srcPort n.edge), 0, 0, hk'⟩ : TriangleDiamondNode H diamondCount) =
          ⟨n.edge, 0, 0, hk⟩ := TriangleDiamondNode.ext hpe rfl rfl
      rw [hext, hn_eq]
      exact hboth.1
    rwa [hq_eq]
  let proj : (V(H) × Fin 3) ⊕ TriangleDiamondNode H diamondCount → P_cyc := fun z ↦ match z with
    | .inl ⟨x, j⟩ =>
      if hj : j ≠ cPort x then ⟨(x, j), hj⟩
      else ⟨(x, cPort x + 1), hc_succ_ne (cPort x)⟩
    | .inr n => ⟨srcPort n.edge, hchain_src_cyc n⟩
  have hproj_id : ∀ u : P_cyc, proj (.inl u.1) = u := fun ⟨⟨x, j⟩, hj⟩ ↦ by
    dsimp only [proj]
    split_ifs with hj'
    · rfl
    · exact absurd hj hj'
  have hproj_step : ∀ {z₁ z₂}, p.toSubgraph.Adj z₁ z₂ →
      proj z₁ = proj z₂ ∨ D_graph.Adj (proj z₁) (proj z₂) := by
    have hsym_aux : ∀ {z₁ z₂},
        (∀ a : V(H) × Fin 3, ∀ b : V(H) × Fin 3, p.toSubgraph.Adj (.inl a) (.inl b) →
          proj (.inl a) = proj (.inl b) ∨ D_graph.Adj (proj (.inl a)) (proj (.inl b))) →
        (∀ a : V(H) × Fin 3, ∀ n : TriangleDiamondNode H diamondCount,
          p.toSubgraph.Adj (.inl a) (.inr n) →
          proj (.inl a) = proj (.inr n) ∨ D_graph.Adj (proj (.inl a)) (proj (.inr n))) →
        p.toSubgraph.Adj z₁ z₂ →
        proj z₁ = proj z₂ ∨ D_graph.Adj (proj z₁) (proj z₂) := by
      intro z₁ z₂ h11 h12 hadj
      rcases z₁ with a | n <;> rcases z₂ with b | m
      · exact h11 a b hadj
      · exact h12 a m hadj
      · rcases h12 b n hadj.symm with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · have he : n.edge = m.edge := hadj.adj_sub.1
        exact Or.inl (Subtype.ext (congrArg srcPort he))
    refine fun {z₁ z₂} ↦ hsym_aux (fun a b hadj ↦ ?_) (fun a n hadj ↦ ?_)
    · have hTG_ab : TG.Adj (.inl a) (.inl b) := hadj.adj_sub
      rcases hTG_ab.2 with ⟨h1, _⟩ | ⟨e, he0, hpqe⟩
      · have hfst : (proj (.inl a)).1.1 = (proj (.inl b)).1.1 := by
          rcases a with ⟨xa, ja⟩; rcases b with ⟨xb, jb⟩
          dsimp only at h1; subst h1
          dsimp only [proj]; split_ifs <;> rfl
        by_cases heq : proj (.inl a) = proj (.inl b)
        · exact Or.inl heq
        · refine Or.inr (Or.inl ⟨hfst, fun h2 ↦ heq (Subtype.ext (Prod.ext hfst h2))⟩)
      · have ha_use : a.2 ≠ cPort a.1 := by
          intro hac
          have h_ext : (.inl b : (V(H) × Fin 3) ⊕ _) = extNbr a :=
            (hextNbr_spec a).2.2 (.inl b) hTG_ab fun j hj ↦ by
              have hfst : b.1 = a.1 := (Prod.mk.inj (Sum.inl.inj hj)).1
              rcases hpqe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hnloop_edge e hfst.symm
              · exact hnloop_edge e hfst
          have hadj' : p.toSubgraph.Adj (.inl (a.1, cPort a.1)) (extNbr (a.1, cPort a.1)) := by
            have ha_eq : (a.1, cPort a.1) = a := Prod.ext rfl hac.symm
            rw [ha_eq, ← h_ext]; exact hadj
          exact hcPort_not a.1 hadj'
        have hb_eq : b = otherPort a := by
          rcases hpqe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hpe : pEdge (srcPort e) = e := (hpEdge_uniq _ e (Or.inl rfl)).symm
            rw [hother_of_src (congrArg srcPort hpe.symm), hpe]
          · have hpe : pEdge (tgtPort e) = e := (hpEdge_uniq _ e (Or.inr rfl)).symm
            rw [hother_of_tgt (congrArg tgtPort hpe.symm), hpe]
        have hb_use : b.2 ≠ cPort b.1 := hb_eq ▸ hother_ne_cPort a ha_use
        rw [hproj_id ⟨a, ha_use⟩, hproj_id ⟨b, hb_use⟩]
        exact Or.inr (Or.inr hb_eq)
    · have hTG_an : TG.Adj (.inl a) (.inr n) := hadj.adj_sub
      rcases hTG_an with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
      · have ha_use : (srcPort n.edge).2 ≠ cPort (srcPort n.edge).1 := hchain_src_cyc n
        rw [hproj_id ⟨srcPort n.edge, ha_use⟩]
        exact Or.inl rfl
      · have hs_use : (srcPort n.edge).2 ≠ cPort (srcPort n.edge).1 := hchain_src_cyc n
        have hpe : pEdge (srcPort n.edge) = n.edge := (hpEdge_uniq _ n.edge (Or.inl rfl)).symm
        have ho : otherPort (srcPort n.edge) = tgtPort n.edge := by
          rw [hother_of_src (congrArg srcPort hpe.symm), hpe]
        have ht_use : (tgtPort n.edge).2 ≠ cPort (tgtPort n.edge).1 :=
          ho ▸ hother_ne_cPort (srcPort n.edge) hs_use
        rw [hproj_id ⟨tgtPort n.edge, ht_use⟩]
        refine Or.inr (Or.inr ?_)
        change srcPort n.edge = otherPort (tgtPort n.edge)
        rw [← ho, (hother_invol (srcPort n.edge)).2]
  have hD_preconn : D_graph.Preconnected := by
    intro u v
    have hm_u : (.inl u.1 : (V(H) × Fin 3) ⊕ _) ∈ p.toSubgraph.verts :=
      p.mem_verts_toSubgraph.mpr (hp.mem_support _)
    have hm_v : (.inl v.1 : (V(H) × Fin 3) ⊕ _) ∈ p.toSubgraph.verts :=
      p.mem_verts_toSubgraph.mpr (hp.mem_support _)
    obtain ⟨w⟩ := p.toSubgraph_connected ⟨.inl u.1, hm_u⟩ ⟨.inl v.1, hm_v⟩
    have walk_proj : ∀ {q₁ q₂} (w' : p.toSubgraph.coe.Walk q₁ q₂),
        D_graph.Reachable (proj q₁.1) (proj q₂.1) := by
      intro q₁ q₂ w'
      induction w' with
      | nil => exact Reachable.rfl
      | @cons q_a q_b q_c hadj tail ih =>
        rcases hproj_step hadj with heq | hadjD
        · rw [heq]; exact ih
        · exact hadjD.reachable.trans ih
    have hr := walk_proj w
    rwa [hproj_id u, hproj_id v] at hr
  let u₀ : P_cyc := ⟨(x_init, cPort x_init + 1), hc_succ_ne (cPort x_init)⟩
  obtain ⟨C₀, hC₀_cyc, hC₀_verts⟩ :=
    hD_isCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := D_graph.connectedComponentMk u₀) (v := u₀) rfl
      ⟨intPartner u₀, by rw [hD_nbrSet u₀]; exact Set.mem_insert _ _⟩
  have hC₀_all : ∀ u : P_cyc, u ∈ C₀.toSubgraph.verts := by
    intro u
    rw [hC₀_verts, SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact SimpleGraph.ConnectedComponent.eq.mpr (hD_preconn u u₀)
  have hu₀_int_mem : intPartner u₀ ∈ C₀.toSubgraph.neighborSet u₀ := by
    have hcard2 := hC₀_cyc.ncard_neighborSet_toSubgraph_eq_two
      (C₀.mem_verts_toSubgraph.mp (hC₀_all u₀))
    have hsub : C₀.toSubgraph.neighborSet u₀ ⊆ {intPartner u₀, extPartner u₀} := by
      rw [← hD_nbrSet u₀]; exact C₀.toSubgraph.neighborSet_subset u₀
    have heq := Set.eq_of_subset_of_ncard_le hsub
      (by rw [Set.ncard_pair (hint_ne_ext u₀), hcard2]) (Set.toFinite _)
    rw [heq]; exact Set.mem_insert _ _
  obtain ⟨C_D, hCD_cyc, hCD_snd, hCD_verts⟩ :=
    hC₀_cyc.exists_isCycle_snd_verts_eq hu₀_int_mem
  have hCD_ham : C_D.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
      ⟨hCD_cyc, fun u ↦ C_D.mem_verts_toSubgraph.mp (hCD_verts ▸ hC₀_all u)⟩
  let r := Fintype.card V(H)
  have hr_ge2 : 2 ≤ r := hcardV_ge2
  have hcard_Pcyc : Fintype.card P_cyc = 2 * r := by
    let equivP : (V(H) × Fin 2) ≃ P_cyc :=
      { toFun := fun ⟨x, b⟩ ↦ match b with
          | 0 => ⟨(x, cPort x + 1), hc_succ_ne (cPort x)⟩
          | 1 => ⟨(x, cPort x + 2), hc_add2_ne (cPort x)⟩
        invFun := fun ⟨⟨x, j⟩, hj⟩ ↦ (x, if j = cPort x + 1 then 0 else 1)
        left_inv := fun ⟨x, b⟩ ↦ by
          fin_cases b <;> dsimp only
          · simp
          · simp [hc_add2_ne_succ (cPort x)]
        right_inv := fun ⟨⟨x, j⟩, hj⟩ ↦ by
          dsimp only at hj ⊢
          split_ifs with h1
          · exact Subtype.ext (Prod.ext rfl h1.symm)
          · exact Subtype.ext (Prod.ext rfl (hfin3_other j (cPort x) hj h1).symm) }
    rw [← Fintype.card_congr equivP, Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hCD_len : C_D.length = 2 * r := hCD_ham.length_eq.trans hcard_Pcyc
  have hstep_partner : ∀ m < 2 * r,
      C_D.getVert (m + 1) = intPartner (C_D.getVert m) ∨
        C_D.getVert (m + 1) = extPartner (C_D.getVert m) := by
    intro m hm
    have hadj := C_D.adj_getVert_succ (hCD_len ▸ hm)
    have hmem : C_D.getVert (m + 1) ∈ D_graph.neighborSet (C_D.getVert m) := hadj
    rwa [hD_nbrSet] at hmem
  have hint_invol : ∀ u : P_cyc, intPartner (intPartner u) = u := fun u ↦
    ((hintPartner_spec (intPartner u)).2.2 u (hintPartner_spec u).1.symm
      (hintPartner_spec u).2.1.symm).symm
  have hext_invol : ∀ u : P_cyc, extPartner (extPartner u) = u := fun u ↦
    Subtype.ext ((hother_invol u.1).2)
  have hstep_no_backtrack : ∀ m, m + 2 ≤ 2 * r → C_D.getVert (m + 2) ≠ C_D.getVert m := by
    intro m hm heq
    by_cases hlast : m + 2 = 2 * r
    · have h0 : C_D.getVert (m + 2) = C_D.getVert 0 := by
        rw [hlast, ← hCD_len, C_D.getVert_length, Walk.getVert_zero]
      have hm_eq0 : m = 0 := hCD_cyc.getVert_injOn'
        (by rw [Set.mem_ofPred_eq, hCD_len]; omega)
        (by rw [Set.mem_ofPred_eq, hCD_len]; omega) (heq.symm.trans h0)
      omega
    · have hinj := hCD_cyc.getVert_injOn'
        (by rw [Set.mem_ofPred_eq, hCD_len]; omega)
        (by rw [Set.mem_ofPred_eq, hCD_len]; omega) heq
      omega
  have hparity : ∀ m < 2 * r,
      if m % 2 = 0 then C_D.getVert (m + 1) = intPartner (C_D.getVert m)
      else C_D.getVert (m + 1) = extPartner (C_D.getVert m) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.zero_mod, ↓reduceIte, zero_add, Walk.getVert_zero]
      exact hCD_snd
    | succ k ih =>
      intro hk
      have hk_prev := ih (by omega)
      have hno := hstep_no_backtrack k (by omega)
      by_cases hkeven : k % 2 = 0
      · have hodd : (k + 1) % 2 ≠ 0 := by omega
        simp only [hkeven, ↓reduceIte] at hk_prev
        simp only [hodd, ↓reduceIte]
        rcases hstep_partner (k + 1) hk with hint | hext
        · exfalso; apply hno
          rw [show k + 2 = (k + 1) + 1 from rfl, hint, hk_prev, hint_invol]
        · exact hext
      · have heven : (k + 1) % 2 = 0 := by omega
        simp only [hkeven, ↓reduceIte] at hk_prev
        simp only [heven, ↓reduceIte]
        rcases hstep_partner (k + 1) hk with hint | hext
        · exact hint
        · exfalso; apply hno
          rw [show k + 2 = (k + 1) + 1 from rfl, hext, hk_prev, hext_invol]
  -- Define aPort, bPort, tVert for i : Fin r
  let aNode : Fin r → P_cyc := fun i ↦ C_D.getVert (2 * i.1)
  let bNode : Fin r → P_cyc := fun i ↦ C_D.getVert (2 * i.1 + 1)
  have hb_eq_int : ∀ i : Fin r, bNode i = intPartner (aNode i) := fun i ↦ by
    have hp := hparity (2 * i.1) (by omega)
    simpa [aNode, bNode] using hp
  have ha_succ_eq_ext : ∀ i : Fin r,
      aNode ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ = extPartner (bNode i) := by
    intro i
    have hp := hparity (2 * i.1 + 1) (by omega)
    have hodd : (2 * i.1 + 1) % 2 ≠ 0 := by omega
    simp only [hodd, ↓reduceIte] at hp
    by_cases hlast : i.1 + 1 = r
    · have hmod : (i.1 + 1) % r = 0 := by rw [hlast, Nat.mod_self]
      have hlen_eq : 2 * i.1 + 1 + 1 = C_D.length := by rw [hCD_len]; omega
      change C_D.getVert (2 * ((i.1 + 1) % r)) = extPartner (C_D.getVert (2 * i.1 + 1))
      rw [hmod, mul_zero, Walk.getVert_zero, ← hp, hlen_eq, C_D.getVert_length]
    · have hmod : (i.1 + 1) % r = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      change C_D.getVert (2 * ((i.1 + 1) % r)) = extPartner (C_D.getVert (2 * i.1 + 1))
      rw [hmod, show 2 * (i.1 + 1) = 2 * i.1 + 1 + 1 by omega, hp]
  -- Show tVert : Fin r → V(H), i ↦ (aNode i).1.1 is bijective!
  let tVert : Fin r → V(H) := fun i ↦ (aNode i).1.1
  have hb_fst : ∀ i : Fin r, (bNode i).1.1 = tVert i := fun i ↦ by
    rw [hb_eq_int i]; exact (hintPartner_spec (aNode i)).1
  have htVert_inj : Function.Injective tVert := by
    intro i₁ i₂ h12
    by_contra hne
    have hinj4 : ∀ m₁ m₂ : ℕ, m₁ < 2 * r → m₂ < 2 * r →
        C_D.getVert m₁ = C_D.getVert m₂ → m₁ = m₂ := fun m₁ m₂ h₁ h₂ heq ↦
      hCD_cyc.getVert_injOn' (by rw [Set.mem_ofPred_eq, hCD_len]; omega)
        (by rw [Set.mem_ofPred_eq, hCD_len]; omega) heq
    have ha1_ne_b1 : aNode i₁ ≠ bNode i₁ := fun h ↦ by
      have := hinj4 (2 * i₁.1) (2 * i₁.1 + 1) (by omega) (by omega) h; omega
    have ha2_ne_a1 : aNode i₂ ≠ aNode i₁ := fun h ↦
      hne (Fin.ext (by have := hinj4 (2 * i₂.1) (2 * i₁.1) (by omega) (by omega) h; omega)).symm
    have ha2_ne_b1 : aNode i₂ ≠ bNode i₁ := fun h ↦ by
      have := hinj4 (2 * i₂.1) (2 * i₁.1 + 1) (by omega) (by omega) h; omega
    have ha2_eq_b1 : aNode i₂ = bNode i₁ := by
      rw [hb_eq_int i₁]
      refine (hintPartner_spec (aNode i₁)).2.2 (aNode i₂) h12.symm fun h2 ↦ ha2_ne_a1 ?_
      exact Subtype.ext (Prod.ext h12.symm h2)
    exact ha2_ne_b1 ha2_eq_b1
  have htVert_bij : Function.Bijective tVert :=
    (Fintype.bijective_iff_injective_and_card tVert).mpr ⟨htVert_inj, Fintype.card_fin r⟩
  let vEquiv : Fin r ≃ V(H) := Equiv.ofBijective tVert htVert_bij
  -- Define mate : Fin r → Fin r pairing the cPort vertices via otherPort!
  let mate : Fin r → Fin r := fun i ↦ vEquiv.symm (otherPort (vEquiv i, cPort (vEquiv i))).1
  have hmate_other : ∀ i : Fin r,
      otherPort (vEquiv i, cPort (vEquiv i)) = (vEquiv (mate i), cPort (vEquiv (mate i))) := by
    intro i
    have h1 : (otherPort (vEquiv i, cPort (vEquiv i))).1 = vEquiv (mate i) :=
      (vEquiv.apply_symm_apply _).symm
    have h2 := hother_cPort (vEquiv i)
    exact Prod.ext h1 (h2.trans (congrArg cPort h1))
  have hmate_invol : ∀ i : Fin r, mate (mate i) = i := fun i ↦ by
    apply vEquiv.injective
    rw [vEquiv.apply_symm_apply, ← hmate_other i, (hother_invol _).2]
  have hmate_ne : ∀ i : Fin r, mate i ≠ i := fun i h ↦ by
    have h1 := congrArg (Prod.fst) (hmate_other i)
    rw [h] at h1
    exact hother_fst_ne (vEquiv i, cPort (vEquiv i)) h1
  -- Evenness of r via TauCeti.even_card_of_nonempty_perfectMatching!
  have hr_even : 2 ∣ r := by
    let pm : TauCeti.PerfectMatching (Fin r) :=
      TauCeti.PerfectMatching.ofInvolutive hmate_invol hmate_ne
    have hev := TauCeti.even_card_of_nonempty_perfectMatching (Fin r) ⟨pm⟩
    rw [Fintype.card_fin] at hev
    exact even_iff_two_dvd.mp hev
  let portMap : Fin r × Fin 3 → V(H) × Fin 3 := fun ⟨i, l⟩ ↦ match l with
    | 0 => (aNode i).1
    | 1 => (bNode i).1
    | 2 => (vEquiv i, cPort (vEquiv i))
  have hportMap_fst : ∀ p : Fin r × Fin 3, (portMap p).1 = vEquiv p.1 := by
    rintro ⟨i, l⟩; fin_cases l
    · rfl
    · exact hb_fst i
    · rfl
  have habc_distinct : ∀ i : Fin r,
      (aNode i).1.2 ≠ (bNode i).1.2 ∧ (aNode i).1.2 ≠ cPort (vEquiv i) ∧
      (bNode i).1.2 ≠ cPort (vEquiv i) := fun i ↦ by
    refine ⟨?_, (aNode i).2, ?_⟩
    · rw [hb_eq_int i]; exact (hintPartner_spec (aNode i)).2.1.symm
    · have hb := (bNode i).2; rwa [hb_fst i] at hb
  have hportMap_inj : Function.Injective portMap := by
    rintro ⟨i₁, l₁⟩ ⟨i₂, l₂⟩ heq
    have hi : i₁ = i₂ := vEquiv.injective (by
      have h1 := congrArg Prod.fst heq
      rwa [hportMap_fst (i₁, l₁), hportMap_fst (i₂, l₂)] at h1)
    subst hi
    have h2 := congrArg Prod.snd heq
    obtain ⟨hab, hac, hbc⟩ := habc_distinct i₁
    fin_cases l₁ <;> fin_cases l₂
    · rfl
    · exact absurd h2 hab
    · exact absurd h2 hac
    · exact absurd h2.symm hab
    · rfl
    · exact absurd h2 hbc
    · exact absurd h2.symm hac
    · exact absurd h2.symm hbc
    · rfl
  have hportMap_bij : Function.Bijective portMap :=
    (Fintype.bijective_iff_injective_and_card portMap).mpr
      ⟨hportMap_inj, by simp [Fintype.card_prod, Fintype.card_fin, r]⟩
  let portEquiv : (Fin r × Fin 3) ≃ (V(H) × Fin 3) := Equiv.ofBijective portMap hportMap_bij
  let baseEquiv : (Fin r × Fin 3) ≃
      ((V(H) × Fin 3) ⊕ TriangleDiamondNode H (fun _ ↦ 0)) :=
    { toFun := fun u ↦ .inl (portEquiv u)
      invFun := Sum.elim portEquiv.symm (fun n ↦ False.elim (Nat.not_lt_zero _ n.idx_lt))
      left_inv := fun u ↦ portEquiv.symm_apply_apply u
      right_inv := fun z ↦ by
        rcases z with q | n
        · exact congrArg Sum.inl (portEquiv.apply_symm_apply q)
        · exact False.elim (Nat.not_lt_zero _ n.idx_lt) }
  -- Characterize adjacency in TG0 := triangleDiamondGraph H srcPort tgtPort (fun _ ↦ 0)
  let TG0 := triangleDiamondGraph H srcPort tgtPort (fun _ ↦ 0)
  have hTG0_adj : ∀ q₁ q₂ : V(H) × Fin 3,
      TG0.Adj (.inl q₁) (.inl q₂) ↔ (q₁.1 = q₂.1 ∧ q₁.2 ≠ q₂.2) ∨ q₂ = otherPort q₁ := by
    intro q₁ q₂
    rw [triangleDiamondGraph_adj_inl_inl]
    constructor
    · rintro ⟨_, h1 | ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
      · exact Or.inl h1
      · have hpe : pEdge (srcPort e) = e := (hpEdge_uniq _ e (Or.inl rfl)).symm
        exact Or.inr (by rw [hother_of_src (congrArg srcPort hpe.symm), hpe])
      · have hpe : pEdge (tgtPort e) = e := (hpEdge_uniq _ e (Or.inr rfl)).symm
        exact Or.inr (by rw [hother_of_tgt (congrArg tgtPort hpe.symm), hpe])
    · rintro (⟨h1, h2⟩ | rfl)
      · exact ⟨fun h ↦ h2 (congrArg Prod.snd h), Or.inl ⟨h1, h2⟩⟩
      · refine ⟨fun h ↦ hother_fst_ne q₁ (congrArg Prod.fst h).symm, Or.inr ⟨pEdge q₁, rfl, ?_⟩⟩
        rcases hpEdge_spec q₁ with hq | hq
        · exact Or.inl ⟨hq, hother_of_src hq⟩
        · exact Or.inr ⟨hq, hother_of_tgt hq⟩
  -- Compute otherPort (portEquiv (i, l)) for l = 0, 1, 2!
  have hother_portEquiv_1 : ∀ i : Fin r,
      otherPort (portEquiv (i, 1)) = portEquiv (⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩, 0) := by
    intro i
    change otherPort (bNode i).1 = (aNode ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩).1
    exact (congrArg Subtype.val (ha_succ_eq_ext i)).symm
  have hother_portEquiv_0 : ∀ i j : Fin r,
      portEquiv (j, 1) = otherPort (portEquiv (i, 0)) ↔ i.1 = (j.1 + 1) % r := by
    intro i j
    constructor
    · intro h
      have h' := congrArg otherPort h
      rw [(hother_invol _).2, hother_portEquiv_1 j] at h'
      have hinj := portEquiv.injective h'
      exact (congrArg (Fin.val ∘ Prod.fst) hinj).symm
    · intro hij
      have hj_succ : (⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = i := Fin.ext hij.symm
      have h1 := hother_portEquiv_1 j
      rw [hj_succ] at h1
      have h2 := congrArg otherPort h1
      rwa [(hother_invol _).2] at h2
  have hother_portEquiv_2 : ∀ i : Fin r,
      otherPort (portEquiv (i, 2)) = portEquiv (mate i, 2) := hmate_other
  -- Assemble the isomorphism TG0 ≃g projectedBaseGraph r mate hmate_invol hmate_ne
  refine ⟨r, mate, hmate_invol, hmate_ne, hr_ge2, hr_even, ⟨?_⟩⟩
  refine
    { toEquiv := baseEquiv.symm
      map_rel_iff' := ?_ }
  intro z₁ z₂
  -- Rewrite z₁ = baseEquiv u, z₂ = baseEquiv v
  obtain ⟨u, rfl⟩ := baseEquiv.surjective z₁
  obtain ⟨v, rfl⟩ := baseEquiv.surjective z₂
  simp only [Equiv.symm_apply_apply]
  change (projectedBaseGraph r mate hmate_invol hmate_ne).Adj u v ↔
    TG0.Adj (.inl (portEquiv u)) (.inl (portEquiv v))
  rw [hTG0_adj]
  rcases u with ⟨i, lu⟩; rcases v with ⟨j, lv⟩
  have hportEquiv_fst : ∀ p : Fin r × Fin 3, (portEquiv p).1 = vEquiv p.1 := hportMap_fst
  have hsame_tri : ((portEquiv (i, lu)).1 = (portEquiv (j, lv)).1 ∧
      (portEquiv (i, lu)).2 ≠ (portEquiv (j, lv)).2) ↔ (i = j ∧ lu ≠ lv) := by
    constructor
    · rintro ⟨h1, h2⟩
      have hij : i = j := vEquiv.injective (by
        rw [hportEquiv_fst (i, lu), hportEquiv_fst (j, lv)] at h1
        exact h1)
      exact ⟨hij, fun hl ↦ h2 (by rw [hij, hl])⟩
    · rintro ⟨rfl, hne⟩
      have hf : (portEquiv (i, lu)).1 = (portEquiv (i, lv)).1 := by
        rw [hportEquiv_fst (i, lu), hportEquiv_fst (i, lv)]
      refine ⟨hf, fun h2 ↦ hne ?_⟩
      exact (Prod.mk.inj (portEquiv.injective (Prod.ext hf h2))).2
  rw [hsame_tri]
  change ((i = j ∧ lu ≠ lv) ∨
      (lu = 1 ∧ lv = 0 ∧ j.1 = (i.1 + 1) % r) ∨
      (lu = 0 ∧ lv = 1 ∧ i.1 = (j.1 + 1) % r) ∨
      (lu = 2 ∧ lv = 2 ∧ j = mate i)) ↔
    (i = j ∧ lu ≠ lv) ∨ portEquiv (j, lv) = otherPort (portEquiv (i, lu))
  refine or_congr_right ?_
  have hprev_succ : ∀ j : Fin r, ((j.1 + r - 1) % r + 1) % r = j.1 := by
    intro j
    have hj := j.isLt
    have hr2 : 2 ≤ r := hr_ge2
    by_cases hj0 : j.1 = 0
    · have hsub : r - 1 < r := by omega
      rw [hj0, zero_add, Nat.mod_eq_of_lt hsub, show r - 1 + 1 = r by omega, Nat.mod_self]
    · have hsub : j.1 - 1 < r := by omega
      rw [show j.1 + r - 1 = (j.1 - 1) + r by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hsub, show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt hj]
  have hfin3 : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2 := by decide
  rcases hfin3 lu with rfl | rfl | rfl <;> rcases hfin3 lv with rfl | rfl | rfl
  · -- (0, 0)
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
    · intro h
      have h' : otherPort (portEquiv (j, 0)) = portEquiv (i, 0) := by rw [h, (hother_invol _).2]
      have h1 := hother_portEquiv_1 ⟨(j.1 + r - 1) % r, Nat.mod_lt _ (by omega)⟩
      have hprev_fin : (⟨((j.1 + r - 1) % r + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = j :=
        Fin.ext (hprev_succ j)
      rw [hprev_fin] at h1
      have h2 := congrArg otherPort h1
      rw [(hother_invol _).2, h'] at h2
      exact absurd (Prod.mk.inj (portEquiv.injective h2)).2 (by decide)
  · -- (0, 1)
    constructor
    · rintro (⟨h, _⟩ | ⟨_, _, hij⟩ | ⟨h, _⟩)
      · exact absurd h (by decide)
      · exact (hother_portEquiv_0 i j).mpr hij
      · exact absurd h (by decide)
    · intro h
      exact Or.inr (Or.inl ⟨rfl, rfl, (hother_portEquiv_0 i j).mp h⟩)
  · -- (0, 2)
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
    · intro h
      have h' : otherPort (portEquiv (j, 2)) = portEquiv (i, 0) := by rw [h, (hother_invol _).2]
      rw [hother_portEquiv_2 j] at h'
      exact absurd (Prod.mk.inj (portEquiv.injective h')).2 (by decide)
  · -- (1, 0)
    rw [hother_portEquiv_1 i]
    constructor
    · rintro (⟨_, _, hj⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact congrArg portEquiv (Prod.ext (Fin.ext hj) rfl)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · intro h
      exact Or.inl ⟨rfl, rfl, congrArg Fin.val (Prod.mk.inj (portEquiv.injective h)).1⟩
  · -- (1, 1)
    rw [hother_portEquiv_1 i]
    constructor
    · rintro (⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
    · intro h
      exact absurd (Prod.mk.inj (portEquiv.injective h)).2 (by decide)
  · -- (1, 2)
    rw [hother_portEquiv_1 i]
    constructor
    · rintro (⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
    · intro h
      exact absurd (Prod.mk.inj (portEquiv.injective h)).2 (by decide)
  · -- (2, 0)
    rw [hother_portEquiv_2 i]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩) <;> exact absurd h (by decide)
    · intro h
      exact absurd (Prod.mk.inj (portEquiv.injective h)).2 (by decide)
  · -- (2, 1)
    rw [hother_portEquiv_2 i]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩) <;> exact absurd h (by decide)
    · intro h
      exact absurd (Prod.mk.inj (portEquiv.injective h)).2 (by decide)
  · -- (2, 2)
    rw [hother_portEquiv_2 i]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, rfl⟩)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · rfl
    · intro h
      exact Or.inr (Or.inr ⟨rfl, rfl, (Prod.mk.inj (portEquiv.injective h)).1⟩)

end CycleProjection

end Papers.arxiv_2610_09565
