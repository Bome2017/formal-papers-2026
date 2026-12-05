module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nika Salia, Casey Tompkins, "A note on the
   extremal number of Berge-$C_4$", arXiv:2606.07126 (v1), https://arxiv.org/abs/2606.07126.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07126.MainTheorem

/-!
# Non-Vacuity and Intended-Domain Witnesses

This module provides concrete, non-degenerate `3`-uniform hypergraph witnesses verifying joint
satisfiability of all definitions, classifications, and theorem hypotheses from
N. Salia and C. Tompkins, *"A note on the extremal number of Berge-$C_4$"* (`arXiv:2606.07126v1`)
under standard Lean axioms:

- `witnessH`: a `5`-edge, `2`-block Berge-$C_4$-free `3`-uniform hypergraph on `Fin 7` containing
  both a $K_4^{(3)-}$ block (`IsIsoK4Minus`, not `IsStarLike`) and a star-like block
  (`IsStarLike`, not `IsIsoK4Minus`), cross-block `3`-vertex paths (`ThreePath.IsCrossBlock`), a
  good `3`-vertex path (`ThreePath.IsGood`), and a non-rare $4$-cycle (`¬ FourCycle.IsRare`),
  jointly satisfying `card_edges_le_of_isBergeFree_cycleGraph_four`.
- `rareWitnessH`: a `3`-edge Berge-$C_4$-free `3`-uniform hypergraph on `Fin 6` containing a rare
  $4$-cycle (`FourCycle.IsRare`) and a non-hyperedge non-good `3`-vertex path
  (`¬ ThreePath.IsGood`).
- `k4Three`: the complete `4`-edge `3`-uniform hypergraph $K_4^{(3)}$ on `Fin 4`, certifying
  `ContainsBerge (SimpleGraph.cycleGraph 4)` (so `IsBergeFree` is genuinely non-trivial).

## Main declarations

- `Papers.arxiv_2606_07126.witnessH`, `Papers.arxiv_2606_07126.witnessH_isBergeFree`,
  `Papers.arxiv_2606_07126.witnessH_blocks_dichotomy`,
  `Papers.arxiv_2606_07126.witnessH_crossBlock_and_good_and_nonRare`.
- `Papers.arxiv_2606_07126.rareWitnessH`, `Papers.arxiv_2606_07126.rareWitnessH_isBergeFree`,
  `Papers.arxiv_2606_07126.rareWitnessH_rare_and_nonGood`.
- `Papers.arxiv_2606_07126.k4Three`, `Papers.arxiv_2606_07126.k4Three_containsBerge`.

## Source correspondence

- Sanity and non-vacuity checks accompanying `main.tex`
  (`arXiv:2606.07126v1`).

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph TauCeti
open TauCeti.UniformHypergraph

namespace Papers.arxiv_2606_07126

/-! ### Multi-block 5-edge Berge-$C_4$-free witness on `Fin 7` -/

section MultiBlockWitness

/-- Explicit `5`-edge, `2`-block `3`-uniform hypergraph on `Fin 7`: a $K_4^{(3)-}$ block on
`{0, 1, 2, 3}` glued at vertex `0` to a `2`-edge star-like block on `{0, 4, 5, 6}`. -/
def witnessH : UniformHypergraph 3 (Fin 7) where
  edges := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 4, 5}, {0, 4, 6}}
  edge_card e he := by
    rcases mem_insert.mp he with rfl | he
    · decide
    · rcases mem_insert.mp he with rfl | he
      · decide
      · rcases mem_insert.mp he with rfl | he
        · decide
        · rcases mem_insert.mp he with rfl | he
          · decide
          · rw [mem_singleton.mp he]; decide

@[simp]
lemma card_witnessH_edges : #witnessH.edges = 5 := by decide

private def witnessGroupA : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}

private def witnessGroupB : Finset (Finset (Fin 7)) :=
  {{0, 4, 5}, {0, 4, 6}}

private lemma witnessH_edge_cases {e : Finset (Fin 7)} (he : e ∈ witnessH.edges) :
    e ∈ witnessGroupA ∨ e ∈ witnessGroupB := by
  change e ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 4, 5}, {0, 4, 6}} : Finset (Finset (Fin 7)))
    at he
  simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by simp [witnessGroupA])
  · exact Or.inl (by simp [witnessGroupA])
  · exact Or.inl (by simp [witnessGroupA])
  · exact Or.inr (by simp [witnessGroupB])
  · exact Or.inr (by simp [witnessGroupB])

private lemma witnessGroupA_notMem_B {e : Finset (Fin 7)} (he : e ∈ witnessGroupA) :
    e ∉ witnessGroupB := by
  simp only [witnessGroupA, witnessGroupB, mem_insert, mem_singleton] at he ⊢
  rcases he with rfl | rfl | rfl <;> decide

private lemma witness_inter_zero_of_A_B {e f : Finset (Fin 7)}
    (he : e ∈ witnessGroupA) (hf : f ∈ witnessGroupB) {v : Fin 7} (hve : v ∈ e) (hvf : v ∈ f) :
    v = 0 := by
  simp only [witnessGroupA, mem_insert, mem_singleton] at he
  simp only [witnessGroupB, mem_insert, mem_singleton] at hf
  rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl <;>
    fin_cases v <;> revert hve hvf <;> decide

private lemma witness_four_distinct_not_A {e₁ e₂ e₃ e₄ : Finset (Fin 7)}
    (h1 : e₁ ∈ witnessGroupA) (h2 : e₂ ∈ witnessGroupA)
    (h3 : e₃ ∈ witnessGroupA) (h4 : e₄ ∈ witnessGroupA)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄) : False := by
  have hsub : ({e₁, e₂, e₃, e₄} : Finset (Finset (Fin 7))) ⊆ witnessGroupA := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  have hc4 : #({e₁, e₂, e₃, e₄} : Finset (Finset (Fin 7))) = 4 := by
    rw [card_insert_of_notMem (by simp [h12, h13, h14]),
      card_insert_of_notMem (by simp [h23, h24]), card_pair h34]
  have hcA : #witnessGroupA = 3 := by decide
  have hle : 4 ≤ 3 := hc4 ▸ hcA ▸ card_le_card hsub
  omega

private lemma witness_four_distinct_not_B {e₁ e₂ e₃ e₄ : Finset (Fin 7)}
    (h1 : e₁ ∈ witnessGroupB) (h2 : e₂ ∈ witnessGroupB)
    (h3 : e₃ ∈ witnessGroupB) (h4 : e₄ ∈ witnessGroupB)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄) : False := by
  have hsub : ({e₁, e₂, e₃, e₄} : Finset (Finset (Fin 7))) ⊆ witnessGroupB := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  have hc4 : #({e₁, e₂, e₃, e₄} : Finset (Finset (Fin 7))) = 4 := by
    rw [card_insert_of_notMem (by simp [h12, h13, h14]),
      card_insert_of_notMem (by simp [h23, h24]), card_pair h34]
  have hcB : #witnessGroupB = 2 := by decide
  have hle : 4 ≤ 2 := hc4 ▸ hcB ▸ card_le_card hsub
  omega

/-- `witnessH` is Berge-$C_4$-free. -/
theorem witnessH_isBergeFree : witnessH.IsBergeFree (SimpleGraph.cycleGraph 4) := by
  rw [isBergeFree_iff, containsBerge_cycleGraph_four_iff]
  rintro ⟨v₁, v₂, v₃, v₄, e₁, e₂, e₃, e₄,
    hv12, hv13, hv14, hv23, hv24, hv34,
    he1, he2, he3, he4,
    he12, he13, he14, he23, he24, he34,
    hv1e1, hv2e1, hv2e2, hv3e2, hv3e3, hv4e3, hv4e4, hv1e4⟩
  have hbridge : ∀ {a b : Finset (Fin 7)} {v : Fin 7},
      (a ∈ witnessGroupA ↔ b ∉ witnessGroupA) → a ∈ witnessH.edges → b ∈ witnessH.edges →
      v ∈ a → v ∈ b → v = 0 := by
    intro a b v hdiff ha hb hva hvb
    rcases witnessH_edge_cases ha with haA | haB <;>
      rcases witnessH_edge_cases hb with hbA | hbB
    · exfalso; exact hdiff.mp haA hbA
    · exact witness_inter_zero_of_A_B haA hbB hva hvb
    · exact witness_inter_zero_of_A_B hbA haB hvb hva
    · exfalso
      have h1 : a ∉ witnessGroupA := fun h ↦ witnessGroupA_notMem_B h haB
      have h2 : b ∉ witnessGroupA := fun h ↦ witnessGroupA_notMem_B h hbB
      exact h1 (hdiff.mpr h2)
  by_cases ha1 : e₁ ∈ witnessGroupA
  · by_cases ha2 : e₂ ∈ witnessGroupA
    · by_cases ha3 : e₃ ∈ witnessGroupA
      · by_cases ha4 : e₄ ∈ witnessGroupA
        · exact witness_four_distinct_not_A ha1 ha2 ha3 ha4 he12 he13 he14 he23 he24 he34
        · have h40 := hbridge (by simp [ha3, ha4]) he3 he4 hv4e3 hv4e4
          have h10 := hbridge (by simp [ha4, ha1]) he4 he1 hv1e4 hv1e1
          exact hv14 (h10.trans h40.symm)
      · by_cases ha4 : e₄ ∈ witnessGroupA
        · have h30 := hbridge (by simp [ha2, ha3]) he2 he3 hv3e2 hv3e3
          have h40 := hbridge (by simp [ha3, ha4]) he3 he4 hv4e3 hv4e4
          exact hv34 (h30.trans h40.symm)
        · have h30 := hbridge (by simp [ha2, ha3]) he2 he3 hv3e2 hv3e3
          have h10 := hbridge (by simp [ha4, ha1]) he4 he1 hv1e4 hv1e1
          exact hv13 (h10.trans h30.symm)
    · by_cases ha3 : e₃ ∈ witnessGroupA
      · by_cases ha4 : e₄ ∈ witnessGroupA
        · have h20 := hbridge (by simp [ha1, ha2]) he1 he2 hv2e1 hv2e2
          have h30 := hbridge (by simp [ha2, ha3]) he2 he3 hv3e2 hv3e3
          exact hv23 (h20.trans h30.symm)
        · have h20 := hbridge (by simp [ha1, ha2]) he1 he2 hv2e1 hv2e2
          have h30 := hbridge (by simp [ha2, ha3]) he2 he3 hv3e2 hv3e3
          exact hv23 (h20.trans h30.symm)
      · by_cases ha4 : e₄ ∈ witnessGroupA
        · have h20 := hbridge (by simp [ha1, ha2]) he1 he2 hv2e1 hv2e2
          have h40 := hbridge (by simp [ha3, ha4]) he3 he4 hv4e3 hv4e4
          exact hv24 (h20.trans h40.symm)
        · have h20 := hbridge (by simp [ha1, ha2]) he1 he2 hv2e1 hv2e2
          have h10 := hbridge (by simp [ha4, ha1]) he4 he1 hv1e4 hv1e1
          exact hv12 (h10.trans h20.symm)
  · by_cases ha2 : e₂ ∈ witnessGroupA
    · by_cases ha3 : e₃ ∈ witnessGroupA
      · by_cases ha4 : e₄ ∈ witnessGroupA
        · have h20 := hbridge (by simp [ha1, ha2]) he1 he2 hv2e1 hv2e2
          have h10 := hbridge (by simp [ha4, ha1]) he4 he1 hv1e4 hv1e1
          exact hv12 (h10.trans h20.symm)
        · have h20 := hbridge (by simp [ha1, ha2]) he1 he2 hv2e1 hv2e2
          have h40 := hbridge (by simp [ha3, ha4]) he3 he4 hv4e3 hv4e4
          exact hv24 (h20.trans h40.symm)
      · by_cases ha4 : e₄ ∈ witnessGroupA
        · have h20 := hbridge (by simp [ha1, ha2]) he1 he2 hv2e1 hv2e2
          have h30 := hbridge (by simp [ha2, ha3]) he2 he3 hv3e2 hv3e3
          exact hv23 (h20.trans h30.symm)
        · have h20 := hbridge (by simp [ha1, ha2]) he1 he2 hv2e1 hv2e2
          have h30 := hbridge (by simp [ha2, ha3]) he2 he3 hv3e2 hv3e3
          exact hv23 (h20.trans h30.symm)
    · by_cases ha3 : e₃ ∈ witnessGroupA
      · by_cases ha4 : e₄ ∈ witnessGroupA
        · have h30 := hbridge (by simp [ha2, ha3]) he2 he3 hv3e2 hv3e3
          have h10 := hbridge (by simp [ha4, ha1]) he4 he1 hv1e4 hv1e1
          exact hv13 (h10.trans h30.symm)
        · have h30 := hbridge (by simp [ha2, ha3]) he2 he3 hv3e2 hv3e3
          have h40 := hbridge (by simp [ha3, ha4]) he3 he4 hv4e3 hv4e4
          exact hv34 (h30.trans h40.symm)
      · by_cases ha4 : e₄ ∈ witnessGroupA
        · have h40 := hbridge (by simp [ha3, ha4]) he3 he4 hv4e3 hv4e4
          have h10 := hbridge (by simp [ha4, ha1]) he4 he1 hv1e4 hv1e1
          exact hv14 (h10.trans h40.symm)
        · exact witness_four_distinct_not_B
            ((witnessH_edge_cases he1).resolve_left ha1)
            ((witnessH_edge_cases he2).resolve_left ha2)
            ((witnessH_edge_cases he3).resolve_left ha3)
            ((witnessH_edge_cases he4).resolve_left ha4)
            he12 he13 he14 he23 he24 he34

private lemma witness_not_adj_A_B {e f : witnessH.edges}
    (he : e.1 ∈ witnessGroupA) (hf : f.1 ∈ witnessGroupB) :
    ¬ (tightEdgeGraph witnessH).Adj e f := by
  intro hadj
  have h2 : #(e.1 ∩ f.1) = 2 := tightEdgeGraph_adj_three_iff.mp hadj
  have hsub : e.1 ∩ f.1 ⊆ ({0} : Finset (Fin 7)) := by
    intro v hv
    rw [mem_singleton]
    exact witness_inter_zero_of_A_B he hf (mem_inter.mp hv).1 (mem_inter.mp hv).2
  have hle : #(e.1 ∩ f.1) ≤ 1 := (card_le_card hsub).trans_eq (card_singleton 0)
  omega

private lemma witness_reachable_A_iff {e f : witnessH.edges} (he : e.1 ∈ witnessGroupA) :
    (tightEdgeGraph witnessH).Reachable e f → f.1 ∈ witnessGroupA := by
  intro hreach
  rcases hreach with ⟨p⟩
  induction p with
  | nil => exact he
  | @cons u v w hadj _ ih =>
    have huA : u.1 ∈ witnessGroupA := he
    have hvA : v.1 ∈ witnessGroupA := by
      rcases witnessH_edge_cases v.2 with hvA | hvB
      · exact hvA
      · exact absurd hadj (witness_not_adj_A_B huA hvB)
    exact ih hvA

private lemma witness_reachable_B_iff {e f : witnessH.edges} (he : e.1 ∈ witnessGroupB) :
    (tightEdgeGraph witnessH).Reachable e f → f.1 ∈ witnessGroupB := by
  intro hreach
  rcases hreach with ⟨p⟩
  induction p with
  | nil => exact he
  | @cons u v w hadj _ ih =>
    have huB : u.1 ∈ witnessGroupB := he
    have hvB : v.1 ∈ witnessGroupB := by
      rcases witnessH_edge_cases v.2 with hvA | hvB
      · exact absurd hadj.symm (witness_not_adj_A_B hvA huB)
      · exact hvB
    exact ih hvB

private lemma witnessB1_edges :
    (blockOf witnessH (by decide : ({0, 1, 2} : Finset (Fin 7)) ∈ witnessH.edges)).edges =
      witnessGroupA := by
  ext f
  rw [mem_blockOf_edges_iff]
  constructor
  · rintro ⟨hf, hreach⟩
    exact witness_reachable_A_iff (by decide) hreach
  · intro hfA
    have hfH : f ∈ witnessH.edges := by
      simp only [witnessGroupA, mem_insert, mem_singleton] at hfA
      rcases hfA with rfl | rfl | rfl <;> decide
    refine ⟨hfH, ?_⟩
    simp only [witnessGroupA, mem_insert, mem_singleton] at hfA
    rcases hfA with rfl | rfl | rfl
    · exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (tightEdgeGraph_adj.mpr
        ⟨fun h ↦ absurd (congrArg Subtype.val h)
          (by decide : ({0, 1, 2} : Finset (Fin 7)) ≠ {0, 1, 3}),
          (by decide : #(({0, 1, 2} : Finset (Fin 7)) ∩ {0, 1, 3}) = 2)⟩)
    · exact SimpleGraph.Adj.reachable (tightEdgeGraph_adj.mpr
        ⟨fun h ↦ absurd (congrArg Subtype.val h)
          (by decide : ({0, 1, 2} : Finset (Fin 7)) ≠ {0, 2, 3}),
          (by decide : #(({0, 1, 2} : Finset (Fin 7)) ∩ {0, 2, 3}) = 2)⟩)

private lemma witnessB2_edges :
    (blockOf witnessH (by decide : ({0, 4, 5} : Finset (Fin 7)) ∈ witnessH.edges)).edges =
      witnessGroupB := by
  ext f
  rw [mem_blockOf_edges_iff]
  constructor
  · rintro ⟨hf, hreach⟩
    exact witness_reachable_B_iff (by decide) hreach
  · intro hfB
    have hfH : f ∈ witnessH.edges := by
      simp only [witnessGroupB, mem_insert, mem_singleton] at hfB
      rcases hfB with rfl | rfl <;> decide
    refine ⟨hfH, ?_⟩
    simp only [witnessGroupB, mem_insert, mem_singleton] at hfB
    rcases hfB with rfl | rfl
    · exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (tightEdgeGraph_adj.mpr
        ⟨fun h ↦ absurd (congrArg Subtype.val h)
          (by decide : ({0, 4, 5} : Finset (Fin 7)) ≠ {0, 4, 6}),
          (by decide : #(({0, 4, 5} : Finset (Fin 7)) ∩ {0, 4, 6}) = 2)⟩)

/-- The two blocks of `witnessH` are distinct, with one strictly isomorphic to $K_4^{(3)-}$ (and
not star-like) and the other strictly star-like (and not isomorphic to $K_4^{(3)-}$). -/
theorem witnessH_blocks_dichotomy :
    let B₁ := blockOf witnessH (by decide : ({0, 1, 2} : Finset (Fin 7)) ∈ witnessH.edges)
    let B₂ := blockOf witnessH (by decide : ({0, 4, 5} : Finset (Fin 7)) ∈ witnessH.edges)
    B₁ ≠ B₂ ∧ B₁.IsIsoK4Minus ∧ ¬ B₁.IsStarLike ∧ B₂.IsStarLike ∧ ¬ B₂.IsIsoK4Minus := by
  let B₁ := blockOf witnessH (by decide : ({0, 1, 2} : Finset (Fin 7)) ∈ witnessH.edges)
  let B₂ := blockOf witnessH (by decide : ({0, 4, 5} : Finset (Fin 7)) ∈ witnessH.edges)
  have hne : B₁ ≠ B₂ := by
    intro hEq
    have hmem : ({0, 1, 2} : Finset (Fin 7)) ∈ B₂.edges :=
      hEq ▸ self_mem_blockOf_edges _
    rw [witnessB2_edges] at hmem
    exact witnessGroupA_notMem_B (by decide) hmem
  have hB1_verts : B₁.verts = ({0, 1, 2, 3} : Finset (Fin 7)) := by
    rw [Block.verts_def, witnessB1_edges]
    decide
  have hB1_k4 : B₁.IsIsoK4Minus := by
    rw [Block.isIsoK4Minus_iff, UniformHypergraph.isIso_iff]
    let toK : B₁.verts → Fin 4 := fun v ↦
      if v.1 = 0 then 0 else if v.1 = 1 then 1 else if v.1 = 2 then 2 else 3
    let fromK : Fin 4 → B₁.verts := fun i ↦
      if i = 0 then ⟨0, hB1_verts ▸ by decide⟩
      else if i = 1 then ⟨1, hB1_verts ▸ by decide⟩
      else if i = 2 then ⟨2, hB1_verts ▸ by decide⟩
      else ⟨3, hB1_verts ▸ by decide⟩
    have hL : Function.LeftInverse fromK toK := by
      rintro ⟨v, hv⟩
      rw [hB1_verts] at hv
      fin_cases v <;> revert hv <;> simp [toK, fromK]
    have hR : Function.RightInverse fromK toK := by
      intro i
      fin_cases i <;> simp [toK, fromK]
    let eqv : B₁.verts ≃ Fin 4 := ⟨toK, fromK, hL, hR⟩
    have hfwd : ∀ (f : Finset B₁.verts) {a b c : Fin 7}
        (ha : a ∈ B₁.verts) (hb : b ∈ B₁.verts) (hc : c ∈ B₁.verts),
        f.map (Function.Embedding.subtype _) = {a, b, c} →
          f.map eqv.toEmbedding = {toK ⟨a, ha⟩, toK ⟨b, hb⟩, toK ⟨c, hc⟩} := by
      intro f a b c ha hb hc hm
      have hf_eq : f = {⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩} := by
        ext ⟨w, hww⟩
        have hmem_iff : w ∈ f.map (Function.Embedding.subtype _) ↔
            w ∈ ({a, b, c} : Finset (Fin 7)) := by
          rw [hm]
        simp only [mem_map, Function.Embedding.coe_subtype, Subtype.exists, mem_insert,
          mem_singleton, Subtype.mk.injEq] at hmem_iff ⊢
        constructor
        · intro hwf
          exact hmem_iff.mp ⟨w, hww, hwf, rfl⟩
        · rintro (rfl | rfl | rfl)
          · obtain ⟨u, hu, huf, rfl⟩ := hmem_iff.mpr (Or.inl rfl)
            exact huf
          · obtain ⟨u, hu, huf, rfl⟩ := hmem_iff.mpr (Or.inr (Or.inl rfl))
            exact huf
          · obtain ⟨u, hu, huf, rfl⟩ := hmem_iff.mpr (Or.inr (Or.inr rfl))
            exact huf
      rw [hf_eq]
      simp [eqv]
    have hback : ∀ (f : Finset B₁.verts) (a b c : Fin 7)
        (ha : a ∈ B₁.verts) (hb : b ∈ B₁.verts) (hc : c ∈ B₁.verts),
        f.map eqv.toEmbedding = {toK ⟨a, ha⟩, toK ⟨b, hb⟩, toK ⟨c, hc⟩} →
          f.map (Function.Embedding.subtype _) = {a, b, c} := by
      intro f a b c ha hb hc hm
      ext v
      simp only [mem_map, Function.Embedding.coe_subtype, Subtype.exists, mem_insert, mem_singleton]
      constructor
      · rintro ⟨w, hww, hwf, rfl⟩
        have hw_in : toK ⟨w, hww⟩ ∈ f.map eqv.toEmbedding := mem_map.mpr ⟨⟨w, hww⟩, hwf, rfl⟩
        rw [hm] at hw_in
        simp only [mem_insert, mem_singleton] at hw_in
        rcases hw_in with h | h | h
        · left; exact congrArg Subtype.val (hL.injective h)
        · right; left; exact congrArg Subtype.val (hL.injective h)
        · right; right; exact congrArg Subtype.val (hL.injective h)
      · rintro (rfl | rfl | rfl)
        · have hmem : toK ⟨v, ha⟩ ∈ f.map eqv.toEmbedding := by
            rw [hm]; exact mem_insert_self _ _
          rcases mem_map.mp hmem with ⟨w, hwf, hwk⟩
          have hw_eq : w = ⟨v, ha⟩ := eqv.injective hwk
          exact ⟨w.1, w.2, hwf, congrArg Subtype.val hw_eq⟩
        · have hmem : toK ⟨v, hb⟩ ∈ f.map eqv.toEmbedding := by
            rw [hm]; exact mem_insert_of_mem (mem_insert_self _ _)
          rcases mem_map.mp hmem with ⟨w, hwf, hwk⟩
          have hw_eq : w = ⟨v, hb⟩ := eqv.injective hwk
          exact ⟨w.1, w.2, hwf, congrArg Subtype.val hw_eq⟩
        · have hmem : toK ⟨v, hc⟩ ∈ f.map eqv.toEmbedding := by
            rw [hm]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          rcases mem_map.mp hmem with ⟨w, hwf, hwk⟩
          have hw_eq : w = ⟨v, hc⟩ := eqv.injective hwk
          exact ⟨w.1, w.2, hwf, congrArg Subtype.val hw_eq⟩
    refine ⟨{
      toEquiv := eqv
      mem_edges_iff := fun f _ ↦ by
        rw [Block.mem_subhypergraph_edges_iff, witnessB1_edges, k4Minus_edges_def]
        constructor
        · intro hf
          have h1 : f.map (Function.Embedding.subtype _) ∈ witnessGroupA := hf
          simp only [witnessGroupA, mem_insert, mem_singleton] at h1
          rcases h1 with hEq | hEq | hEq
          · rw [hfwd f (hB1_verts ▸ by decide) (hB1_verts ▸ by decide)
              (hB1_verts ▸ by decide) hEq]
            simp [toK]
          · rw [hfwd f (hB1_verts ▸ by decide) (hB1_verts ▸ by decide)
              (hB1_verts ▸ by decide) hEq]
            simp [toK]
          · rw [hfwd f (hB1_verts ▸ by decide) (hB1_verts ▸ by decide)
              (hB1_verts ▸ by decide) hEq]
            simp [toK]
        · intro hfK
          simp only [mem_insert, mem_singleton] at hfK
          rcases hfK with hm | hm | hm
          · have hsub := hback f 0 1 2 (hB1_verts ▸ by decide) (hB1_verts ▸ by decide)
              (hB1_verts ▸ by decide) (by simpa [toK] using hm)
            rw [hsub]; decide
          · have hsub := hback f 0 1 3 (hB1_verts ▸ by decide) (hB1_verts ▸ by decide)
              (hB1_verts ▸ by decide) (by simpa [toK] using hm)
            rw [hsub]; decide
          · have hsub := hback f 0 2 3 (hB1_verts ▸ by decide) (hB1_verts ▸ by decide)
              (hB1_verts ▸ by decide) (by simpa [toK] using hm)
            rw [hsub]; decide }⟩
  have hB1_not_star : ¬ B₁.IsStarLike := by
    rw [Block.isStarLike_iff, witnessB1_edges]
    rintro ⟨e, he, _, hdisj⟩
    simp only [witnessGroupA, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · have hsub := hdisj {0, 1, 3} (by decide) (by decide) {0, 2, 3} (by decide)
        (by decide) (by decide)
      exact absurd (hsub (by decide : (3 : Fin 7) ∈ ({0, 1, 3} ∩ {0, 2, 3} : Finset (Fin 7))))
        (by decide)
    · have hsub := hdisj {0, 1, 2} (by decide) (by decide) {0, 2, 3} (by decide)
        (by decide) (by decide)
      exact absurd (hsub (by decide : (2 : Fin 7) ∈ ({0, 1, 2} ∩ {0, 2, 3} : Finset (Fin 7))))
        (by decide)
    · have hsub := hdisj {0, 1, 2} (by decide) (by decide) {0, 1, 3} (by decide)
        (by decide) (by decide)
      exact absurd (hsub (by decide : (1 : Fin 7) ∈ ({0, 1, 2} ∩ {0, 1, 3} : Finset (Fin 7))))
        (by decide)
  have hB2_star : B₂.IsStarLike := by
    rw [Block.isStarLike_iff, witnessB2_edges]
    refine ⟨{0, 4, 5}, by decide, ?_, ?_⟩
    · intro f hf hfne
      simp only [witnessGroupB, mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact absurd rfl hfne
      · decide
    · intro f₁ hf₁ hf1ne f₂ hf₂ hf2ne hfne
      simp only [witnessGroupB, mem_insert, mem_singleton] at hf₁ hf₂
      rcases hf₁ with rfl | rfl <;> rcases hf₂ with rfl | rfl
      · exact absurd rfl hf1ne
      · exact absurd rfl hf1ne
      · exact absurd rfl hf2ne
      · exact absurd rfl hfne
  have hB2_not_k4 : ¬ B₂.IsIsoK4Minus := by
    rw [Block.isIsoK4Minus_iff, UniformHypergraph.isIso_iff]
    rintro ⟨φ⟩
    have h3 : #B₂.edges = 3 := by
      rw [← B₂.card_subhypergraph_edges, φ.card_edges_eq, card_k4Minus_edges]
    rw [witnessB2_edges] at h3
    have h2 : #witnessGroupB = 2 := by decide
    omega
  exact ⟨hne, hB1_k4, hB1_not_star, hB2_star, hB2_not_k4⟩

/-- `witnessH` exhibits a cross-block `3`-vertex path (`1-0-4`), a good `3`-vertex path (`1-3-2`),
and a non-rare $4$-cycle (`0-1-3-2-0`), while also satisfying the main theorem bound. -/
theorem witnessH_crossBlock_and_good_and_nonRare :
    ∃ (p_cb p_good : ThreePath witnessH) (C_nonRare : FourCycle witnessH),
      p_cb.IsCrossBlock ∧ p_good.IsGood ∧ ¬ C_nonRare.IsRare := by
  have hadj01 : witnessH.primalGraph.Adj 0 1 :=
    primalGraph_adj.mpr ⟨by decide, {0, 1, 2}, by decide, by decide, by decide⟩
  have hadj04 : witnessH.primalGraph.Adj 0 4 :=
    primalGraph_adj.mpr ⟨by decide, {0, 4, 5}, by decide, by decide, by decide⟩
  have hadj31 : witnessH.primalGraph.Adj 3 1 :=
    primalGraph_adj.mpr ⟨by decide, {0, 1, 3}, by decide, by decide, by decide⟩
  have hadj32 : witnessH.primalGraph.Adj 3 2 :=
    primalGraph_adj.mpr ⟨by decide, {0, 2, 3}, by decide, by decide, by decide⟩
  have hadj20 : witnessH.primalGraph.Adj 2 0 :=
    primalGraph_adj.mpr ⟨by decide, {0, 1, 2}, by decide, by decide, by decide⟩
  let p_cb := ThreePath.ofTriple 1 0 4 (by decide) hadj01 hadj04
  let p_good := ThreePath.ofTriple 1 3 2 (by decide) hadj31 hadj32
  let C_nonRare := FourCycle.ofVertices 0 1 3 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hadj01 hadj31.symm hadj32 hadj20
  have hcb : p_cb.IsCrossBlock := by
    let B₁ := blockOf witnessH (by decide : ({0, 1, 2} : Finset (Fin 7)) ∈ witnessH.edges)
    let B₂ := blockOf witnessH (by decide : ({0, 4, 5} : Finset (Fin 7)) ∈ witnessH.edges)
    rw [ThreePath.isCrossBlock_iff]
    refine ⟨B₁, B₂, witnessH_blocks_dichotomy.1,
      1, by simp [p_cb], 4, by simp [p_cb], by decide, ?_, ?_⟩
    · rw [ThreePath.ofTriple_mid]
      exact Block.shadowGraph_adj.mpr ⟨by decide, {0, 1, 2},
        self_mem_blockOf_edges _, by decide, by decide⟩
    · rw [ThreePath.ofTriple_mid]
      exact Block.shadowGraph_adj.mpr ⟨by decide, {0, 4, 5},
        self_mem_blockOf_edges _, by decide, by decide⟩
  have hnonRare : ¬ C_nonRare.IsRare := by
    rw [FourCycle.isRare_iff, not_not]
    refine ⟨{0, 3}, by simp [C_nonRare], {0, 1, 3}, ?_, {0, 2, 3}, ?_,
      by decide, by decide, by decide⟩
    · rw [mem_induce_edges_iff, FourCycle.ofVertices_verts]
      exact ⟨by decide, by decide⟩
    · rw [mem_induce_edges_iff, FourCycle.ofVertices_verts]
      exact ⟨by decide, by decide⟩
  have hgood : p_good.IsGood := by
    rw [ThreePath.isGood_iff_not_exists_vert]
    refine ⟨by
      rw [ThreePath.verts_def, ThreePath.ofTriple_mid, ThreePath.ofTriple_endpoints]
      decide, ?_⟩
    rintro ⟨w, hw, hadj_w, hrare⟩
    have hw_in_1 : w ∈ ({0, 1, 2, 3} : Finset (Fin 7)) := by
      rcases primalGraph_adj.mp (hadj_w 1 (by simp [p_good])) with ⟨_, e, he, hwe, h1e⟩
      change e ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 4, 5}, {0, 4, 6}} :
        Finset (Finset (Fin 7))) at he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;>
        revert hwe h1e <;> decide
    have hw0 : w = 0 := by
      have hw_not_verts : w ∉ ({1, 2, 3} : Finset (Fin 7)) := by
        intro hwv
        apply hw
        rw [ThreePath.mem_verts_iff]
        simp only [p_good, ThreePath.ofTriple_mid, ThreePath.ofTriple_endpoints, mem_insert,
          mem_singleton] at hwv ⊢
        tauto
      fin_cases w <;> revert hw_in_1 hw_not_verts <;> decide
    subst hw0
    rw [FourCycle.isRare_iff] at hrare
    apply hrare
    refine ⟨{3, 0}, ?_, {0, 1, 3}, ?_, {0, 2, 3}, ?_, by decide, by decide, by decide⟩
    · rw [FourCycle.ofPathAndVert_diagonals]
      exact mem_insert_of_mem (mem_singleton.mpr (by simp [p_good]))
    · rw [mem_induce_edges_iff, FourCycle.ofPathAndVert_verts, ThreePath.verts_def,
        ThreePath.ofTriple_mid, ThreePath.ofTriple_endpoints]
      exact ⟨by decide, by decide⟩
    · rw [mem_induce_edges_iff, FourCycle.ofPathAndVert_verts, ThreePath.verts_def,
        ThreePath.ofTriple_mid, ThreePath.ofTriple_endpoints]
      exact ⟨by decide, by decide⟩
  exact ⟨p_cb, p_good, C_nonRare, hcb, hgood, hnonRare⟩

/-- Direct sanity check applying the main theorem bound to `witnessH`. -/
theorem witnessH_main_bound_check :
    (5 : ℝ) ≤ (7 : ℝ) ^ ((3 : ℝ) / 2) / (2 + Real.sqrt 2) +
      (46 / (2 + Real.sqrt 2) ^ 2) * (7 : ℝ) := by
  have h := card_edges_le_of_isBergeFree_cycleGraph_four witnessH witnessH_isBergeFree
  simpa [card_witnessH_edges] using h

end MultiBlockWitness

/-! ### Rare 4-cycle, non-good path, and positive Berge-$C_4$ witnesses -/

section RareAndPositiveWitnesses

/-- A `3`-edge `3`-uniform hypergraph on `Fin 6` whose $2$-shadow contains a rare $4$-cycle
`0-1-2-3-0` and a non-hyperedge non-good path `0-3-2`. -/
def rareWitnessH : UniformHypergraph 3 (Fin 6) where
  edges := {{0, 1, 2}, {0, 3, 4}, {2, 3, 5}}
  edge_card e he := by
    rcases mem_insert.mp he with rfl | he
    · decide
    · rcases mem_insert.mp he with rfl | he
      · decide
      · rw [mem_singleton.mp he]; decide

/-- `rareWitnessH` has fewer than `4` edges and is therefore Berge-$C_4$-free. -/
theorem rareWitnessH_isBergeFree : rareWitnessH.IsBergeFree (SimpleGraph.cycleGraph 4) :=
  isBergeFree_cycleGraph_four_of_card_edges_lt (by decide : #rareWitnessH.edges < 4)

/-- `rareWitnessH` contains a rare $4$-cycle (`0-1-2-3-0`) and a non-edge non-good `3`-vertex path
(`0-3-2`). -/
theorem rareWitnessH_rare_and_nonGood :
    ∃ (C : FourCycle rareWitnessH) (p : ThreePath rareWitnessH),
      C.IsRare ∧ p.verts ∉ rareWitnessH.edges ∧ ¬ p.IsGood := by
  have h01 : rareWitnessH.primalGraph.Adj 0 1 :=
    primalGraph_adj.mpr ⟨by decide, {0, 1, 2}, by decide, by decide, by decide⟩
  have h12 : rareWitnessH.primalGraph.Adj 1 2 :=
    primalGraph_adj.mpr ⟨by decide, {0, 1, 2}, by decide, by decide, by decide⟩
  have h23 : rareWitnessH.primalGraph.Adj 2 3 :=
    primalGraph_adj.mpr ⟨by decide, {2, 3, 5}, by decide, by decide, by decide⟩
  have h30 : rareWitnessH.primalGraph.Adj 3 0 :=
    primalGraph_adj.mpr ⟨by decide, {0, 3, 4}, by decide, by decide, by decide⟩
  let C := FourCycle.ofVertices 0 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    h01 h12 h23 h30
  let p := ThreePath.ofTriple 0 3 2 (by decide) h30 h23.symm
  have hCrare : C.IsRare := by
    rw [FourCycle.isRare_iff]
    rintro ⟨_, _, e₁, he₁, e₂, he₂, hne, hde1, hde2⟩
    rw [mem_induce_edges_iff, FourCycle.ofVertices_verts] at he₁ he₂
    have he_eq : ∀ {e : Finset (Fin 6)}, e ∈ rareWitnessH.edges →
        e ⊆ {0, 1, 2, 3} → e = {0, 1, 2} := by
      intro e he hsub
      change e ∈ ({{0, 1, 2}, {0, 3, 4}, {2, 3, 5}} : Finset (Finset (Fin 6))) at he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · rfl
      · exact absurd (hsub (by decide : (4 : Fin 6) ∈ ({0, 3, 4} : Finset (Fin 6))))
          (by decide : (4 : Fin 6) ∉ ({0, 1, 2, 3} : Finset (Fin 6)))
      · exact absurd (hsub (by decide : (5 : Fin 6) ∈ ({2, 3, 5} : Finset (Fin 6))))
          (by decide : (5 : Fin 6) ∉ ({0, 1, 2, 3} : Finset (Fin 6)))
    exact hne ((he_eq he₁.1 he₁.2).trans (he_eq he₂.1 he₂.2).symm)
  have hp_not_edge : p.verts ∉ rareWitnessH.edges := by
    rw [ThreePath.verts_def, ThreePath.ofTriple_mid, ThreePath.ofTriple_endpoints]
    decide
  have hp_not_good : ¬ p.IsGood := by
    rw [ThreePath.isGood_iff]
    rintro ⟨_, hno⟩
    apply hno
    refine ⟨C, hCrare, ?_, ?_⟩
    · simp [C, p]
    · exact FourCycle.mem_verts_iff.mpr ⟨{1, 3}, by simp [C], by simp [p]⟩
  exact ⟨C, p, hCrare, hp_not_edge, hp_not_good⟩

/-- The complete `4`-edge `3`-uniform hypergraph $K_4^{(3)}$ on `Fin 4`. -/
def k4Three : UniformHypergraph 3 (Fin 4) where
  edges := {{0, 1, 2}, {1, 2, 3}, {2, 3, 0}, {3, 0, 1}}
  edge_card e he := by
    rcases mem_insert.mp he with rfl | he
    · decide
    · rcases mem_insert.mp he with rfl | he
      · decide
      · rcases mem_insert.mp he with rfl | he
        · decide
        · rw [mem_singleton.mp he]; decide

/-- `k4Three` contains a Berge-$C_4$ (`0, 1, 2, 3`), showing `IsBergeFree` is non-trivial. -/
theorem k4Three_containsBerge : k4Three.ContainsBerge (SimpleGraph.cycleGraph 4) := by
  rw [containsBerge_cycleGraph_four_iff]
  refine ⟨0, 1, 2, 3, {0, 1, 2}, {1, 2, 3}, {2, 3, 0}, {3, 0, 1},
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end RareAndPositiveWitnesses

end Papers.arxiv_2606_07126
