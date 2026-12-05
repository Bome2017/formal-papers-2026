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

public import PaperLib.Combinatorics.Hypergraph.Berge
public import PaperLib.Combinatorics.Hypergraph.LinearBerge
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Hypergraph Blocks, 2-Shadows, and Berge-$C_4$ Foundations

This module formalizes the foundational definitions and structural identities from Section 1 and
the opening of Section 2 of N. Salia and C. Tompkins, *"A note on the extremal number of
Berge-$C_4$"* (`arXiv:2606.07126v1`) under standard Lean axioms.

All notions are built on the canonical shared carriers `TauCeti.UniformHypergraph`,
`TauCeti.UniformHypergraph.primalGraph` (the $2$-shadow $\partial H$),
`TauCeti.UniformHypergraph.ContainsBerge`, `TauCeti.UniformHypergraph.IsBergeFree`,
`TauCeti.UniformHypergraph.bergeExtremalNumber`, and `SimpleGraph.cycleGraph`.

## Main declarations

- **Berge-$C_4$ characterization & extremal transfer**:
  `Papers.arxiv_2606_07126.containsBerge_cycleGraph_four_iff`,
  `Papers.arxiv_2606_07126.isBergeFree_cycleGraph_four_of_card_edges_lt`,
  `Papers.arxiv_2606_07126.exists_isBergeFree_card_edges_eq_bergeExtremalNumber`.
- **Tight hyperedge equivalence & blocks**:
  `Papers.arxiv_2606_07126.tightEdgeGraph`, `Papers.arxiv_2606_07126.Block`,
  `Papers.arxiv_2606_07126.Block.verts`, `Papers.arxiv_2606_07126.Block.toUniformHypergraph`,
  `Papers.arxiv_2606_07126.Block.subhypergraph`, `Papers.arxiv_2606_07126.Block.shadowGraph`,
  `Papers.arxiv_2606_07126.blockOf`, `Papers.arxiv_2606_07126.blocks`,
  `Papers.arxiv_2606_07126.k4Minus`, `Papers.arxiv_2606_07126.Block.IsIsoK4Minus`,
  `Papers.arxiv_2606_07126.Block.IsStarLike`.
- **Shadow-edge partition & vertex degrees**:
  `Papers.arxiv_2606_07126.block_eq_of_pair_subset`,
  `Papers.arxiv_2606_07126.existsUnique_block_shadowGraph_adj`,
  `Papers.arxiv_2606_07126.card_primalGraph_edgeFinset_eq_sum_blocks`,
  `Papers.arxiv_2606_07126.shadowDegree`, `Papers.arxiv_2606_07126.blocksContaining`,
  `Papers.arxiv_2606_07126.blockDegree`, `Papers.arxiv_2606_07126.Block.neighborhood`,
  `Papers.arxiv_2606_07126.Block.neighborCard`,
  `Papers.arxiv_2606_07126.sum_shadowDegree_le_six_mul`,
  `Papers.arxiv_2606_07126.sum_blockDegree_le_three_mul`,
  `Papers.arxiv_2606_07126.sum_neighborCard_eq_shadowDegree`,
  `Papers.arxiv_2606_07126.two_le_neighborCard_of_mem_blocksContaining`,
  `Papers.arxiv_2606_07126.two_mul_blockDegree_le_shadowDegree`.

## Source correspondence

- `main.tex` (`arXiv:2606.07126v1`):
  - Lines 53–59 (Berge cycle of length $4$ and $\mathrm{ex}_3(n, \mathrm{BC}_4)$):
    `containsBerge_cycleGraph_four_iff`, `exists_isBergeFree_card_edges_eq_bergeExtremalNumber`.
  - Lines 103–112 ($2$-shadow $\partial H$, tight equivalence, blocks, $K_4^{(3)-}$, and star-like
    blocks): `tightEdgeGraph`, `Block`, `blocks`, `block_eq_of_pair_subset`,
    `existsUnique_block_shadowGraph_adj`, `k4Minus`, `Block.IsIsoK4Minus`, `Block.IsStarLike`.
  - Lines 122–135 ($d_s(v)$, $d_b(v)$, degree sum upper bounds, $N_B(v)$, $a_B(v) \ge 2$, and
    neighborhood partition): `shadowDegree`, `blocksContaining`, `blockDegree`,
    `Block.neighborhood`, `Block.neighborCard`, `sum_shadowDegree_le_six_mul`,
    `sum_blockDegree_le_three_mul`, `sum_neighborCard_eq_shadowDegree`,
    `two_le_neighborCard_of_mem_blocksContaining`, `two_mul_blockDegree_le_shadowDegree`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph TauCeti
open TauCeti.UniformHypergraph

namespace Papers.arxiv_2606_07126

/-! ### Berge-$C_4$ cyclic characterization and extremal-number helpers -/

section BergeFourCycle

private lemma cycleGraph_four_ne_bot : SimpleGraph.cycleGraph 4 ≠ ⊥ := by
  intro h
  have hadj : (SimpleGraph.cycleGraph 4).Adj 0 1 := by
    rw [SimpleGraph.cycleGraph_adj]
    right; decide
  rw [h] at hadj
  exact hadj

private lemma card_cycleGraph_four_edgeSet :
    Fintype.card (SimpleGraph.cycleGraph 4).edgeSet = 4 := by
  decide

/-- Explicit cyclic-tuple characterization of containing a Berge-$C_4$: `H` contains a Berge copy
of `SimpleGraph.cycleGraph 4` if and only if there exist four pairwise distinct vertices
`v₁, v₂, v₃, v₄` and four pairwise distinct hyperedges `e₁, e₂, e₃, e₄ ∈ H.edges` with
`{v₁, v₂} ⊆ e₁`, `{v₂, v₃} ⊆ e₂`, `{v₃, v₄} ⊆ e₃`, and `{v₄, v₁} ⊆ e₄`. -/
theorem containsBerge_cycleGraph_four_iff {k : ℕ} {V : Type*} {H : UniformHypergraph k V} :
    H.ContainsBerge (SimpleGraph.cycleGraph 4) ↔
      ∃ (v₁ v₂ v₃ v₄ : V) (e₁ e₂ e₃ e₄ : Finset V),
        v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₁ ≠ v₄ ∧ v₂ ≠ v₃ ∧ v₂ ≠ v₄ ∧ v₃ ≠ v₄ ∧
        e₁ ∈ H.edges ∧ e₂ ∈ H.edges ∧ e₃ ∈ H.edges ∧ e₄ ∈ H.edges ∧
        e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₁ ≠ e₄ ∧ e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧ e₃ ≠ e₄ ∧
        v₁ ∈ e₁ ∧ v₂ ∈ e₁ ∧ v₂ ∈ e₂ ∧ v₃ ∈ e₂ ∧
        v₃ ∈ e₃ ∧ v₄ ∈ e₃ ∧ v₄ ∈ e₄ ∧ v₁ ∈ e₄ := by
  rw [containsBerge_iff]
  constructor
  · rintro ⟨b⟩
    have ha01 : (SimpleGraph.cycleGraph 4).Adj 0 1 := by rw [SimpleGraph.cycleGraph_adj]; decide
    have ha12 : (SimpleGraph.cycleGraph 4).Adj 1 2 := by rw [SimpleGraph.cycleGraph_adj]; decide
    have ha23 : (SimpleGraph.cycleGraph 4).Adj 2 3 := by rw [SimpleGraph.cycleGraph_adj]; decide
    have ha30 : (SimpleGraph.cycleGraph 4).Adj 3 0 := by rw [SimpleGraph.cycleGraph_adj]; decide
    let s01 : (SimpleGraph.cycleGraph 4).edgeSet :=
      ⟨s(0, 1), (SimpleGraph.cycleGraph 4).mem_edgeSet.mpr ha01⟩
    let s12 : (SimpleGraph.cycleGraph 4).edgeSet :=
      ⟨s(1, 2), (SimpleGraph.cycleGraph 4).mem_edgeSet.mpr ha12⟩
    let s23 : (SimpleGraph.cycleGraph 4).edgeSet :=
      ⟨s(2, 3), (SimpleGraph.cycleGraph 4).mem_edgeSet.mpr ha23⟩
    let s30 : (SimpleGraph.cycleGraph 4).edgeSet :=
      ⟨s(3, 0), (SimpleGraph.cycleGraph 4).mem_edgeSet.mpr ha30⟩
    have hs_ne : s01 ≠ s12 ∧ s01 ≠ s23 ∧ s01 ≠ s30 ∧ s12 ≠ s23 ∧ s12 ≠ s30 ∧ s23 ≠ s30 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
        have := congrArg Subtype.val h <;> simp [s01, s12, s23, s30] at this
    refine ⟨b.toVert 0, b.toVert 1, b.toVert 2, b.toVert 3,
      (b.toEdge s01).1, (b.toEdge s12).1, (b.toEdge s23).1, (b.toEdge s30).1,
      b.toVert.injective.ne (by decide), b.toVert.injective.ne (by decide),
      b.toVert.injective.ne (by decide), b.toVert.injective.ne (by decide),
      b.toVert.injective.ne (by decide), b.toVert.injective.ne (by decide),
      (b.toEdge s01).2, (b.toEdge s12).2, (b.toEdge s23).2, (b.toEdge s30).2,
      Subtype.coe_ne_coe.mpr (b.toEdge.injective.ne hs_ne.1),
      Subtype.coe_ne_coe.mpr (b.toEdge.injective.ne hs_ne.2.1),
      Subtype.coe_ne_coe.mpr (b.toEdge.injective.ne hs_ne.2.2.1),
      Subtype.coe_ne_coe.mpr (b.toEdge.injective.ne hs_ne.2.2.2.1),
      Subtype.coe_ne_coe.mpr (b.toEdge.injective.ne hs_ne.2.2.2.2.1),
      Subtype.coe_ne_coe.mpr (b.toEdge.injective.ne hs_ne.2.2.2.2.2),
      b.mem_toEdge s01 (Sym2.mem_mk_left 0 1), b.mem_toEdge s01 (Sym2.mem_mk_right 0 1),
      b.mem_toEdge s12 (Sym2.mem_mk_left 1 2), b.mem_toEdge s12 (Sym2.mem_mk_right 1 2),
      b.mem_toEdge s23 (Sym2.mem_mk_left 2 3), b.mem_toEdge s23 (Sym2.mem_mk_right 2 3),
      b.mem_toEdge s30 (Sym2.mem_mk_left 3 0), b.mem_toEdge s30 (Sym2.mem_mk_right 3 0)⟩
  · rintro ⟨v₁, v₂, v₃, v₄, e₁, e₂, e₃, e₄,
      hv12, hv13, hv14, hv23, hv24, hv34,
      he1, he2, he3, he4,
      he12, he13, he14, he23, he24, he34,
      h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b⟩
    let fv : Fin 4 → V := ![v₁, v₂, v₃, v₄]
    have hfv_inj : Function.Injective fv := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [fv] at hij
      all_goals first | rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›
    let edgeIdx : Sym2 (Fin 4) → H.edges := fun s ↦
      if s = s(0, 1) then ⟨e₁, he1⟩
      else if s = s(1, 2) then ⟨e₂, he2⟩
      else if s = s(2, 3) then ⟨e₃, he3⟩
      else ⟨e₄, he4⟩
    have hedge_cases : ∀ e : (SimpleGraph.cycleGraph 4).edgeSet,
        e.1 = s(0, 1) ∨ e.1 = s(1, 2) ∨ e.1 = s(2, 3) ∨ e.1 = s(3, 0) := by
      rintro ⟨e, he⟩
      refine Sym2.ind (fun i j hij ↦ ?_) e he
      have hadj : (SimpleGraph.cycleGraph 4).Adj i j :=
        (SimpleGraph.cycleGraph 4).mem_edgeSet.mp hij
      dsimp only
      fin_cases i <;> fin_cases j <;> revert hadj <;> decide
    refine ⟨{
      toVert := ⟨fv, hfv_inj⟩
      toEdge := ⟨fun e ↦ edgeIdx e.1, ?_⟩
      mem_toEdge := ?_ }⟩
    · intro a b hab
      rcases hedge_cases a with ha | ha | ha | ha <;>
        rcases hedge_cases b with hb | hb | hb | hb
      all_goals try (exact Subtype.ext (ha.trans hb.symm))
      · exact absurd (by simpa [edgeIdx, ha, hb] using congrArg Subtype.val hab) he12
      · exact absurd (by simpa [edgeIdx, ha, hb] using congrArg Subtype.val hab) he13
      · exact absurd (by simpa [edgeIdx, ha, hb] using congrArg Subtype.val hab) he14
      · exact absurd (by simpa [edgeIdx, ha, hb] using congrArg Subtype.val hab : e₂ = e₁).symm he12
      · exact absurd (by simpa [edgeIdx, ha, hb] using congrArg Subtype.val hab) he23
      · exact absurd (by simpa [edgeIdx, ha, hb] using congrArg Subtype.val hab) he24
      · exact absurd (by simpa [edgeIdx, ha, hb] using congrArg Subtype.val hab : e₃ = e₁).symm he13
      · exact absurd (by simpa [edgeIdx, ha, hb] using congrArg Subtype.val hab : e₃ = e₂).symm he23
      · exact absurd (by simpa [edgeIdx, ha, hb] using congrArg Subtype.val hab) he34
      · exact absurd (by simpa [edgeIdx, ha, hb] using congrArg Subtype.val hab : e₄ = e₁).symm he14
      · exact absurd (by simpa [edgeIdx, ha, hb] using congrArg Subtype.val hab : e₄ = e₂).symm he24
      · exact absurd (by simpa [edgeIdx, ha, hb] using congrArg Subtype.val hab : e₄ = e₃).symm he34
    · intro e w hw
      change fv w ∈ (edgeIdx e.1).1
      rcases hedge_cases e with he | he | he | he <;> rw [he] at hw ⊢
      · rw [show (edgeIdx s(0, 1)).1 = e₁ by simp [edgeIdx]]
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simpa [fv]
      · rw [show (edgeIdx s(1, 2)).1 = e₂ by
          simp [edgeIdx, (by decide : s((1 : Fin 4), 2) ≠ s(0, 1))]]
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simpa [fv]
      · rw [show (edgeIdx s(2, 3)).1 = e₃ by
          simp [edgeIdx, (by decide : s((2 : Fin 4), 3) ≠ s(0, 1)),
            (by decide : s((2 : Fin 4), 3) ≠ s(1, 2))]]
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simpa [fv]
      · rw [show (edgeIdx s(3, 0)).1 = e₄ by
          simp [edgeIdx, (by decide : s((3 : Fin 4), 0) ≠ s(0, 1)),
            (by decide : s((3 : Fin 4), 0) ≠ s(1, 2)), (by decide : s((3 : Fin 4), 0) ≠ s(2, 3))]]
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simpa [fv]

/-- Any uniform hypergraph with fewer than four hyperedges is Berge-$C_4$-free. -/
theorem isBergeFree_cycleGraph_four_of_card_edges_lt {k : ℕ} {V : Type*}
    {H : UniformHypergraph k V} (hlt : #H.edges < 4) :
    H.IsBergeFree (SimpleGraph.cycleGraph 4) := by
  rw [isBergeFree_iff, containsBerge_iff]
  rintro ⟨b⟩
  have hle : Fintype.card (SimpleGraph.cycleGraph 4).edgeSet ≤ #H.edges := by
    simpa using Fintype.card_le_of_injective b.toEdge b.toEdge.injective
  rw [card_cycleGraph_four_edgeSet] at hle
  omega

/-- For every uniformity `k` and vertex count `n`, the Berge-$C_4$ extremal number
`bergeExtremalNumber k n (SimpleGraph.cycleGraph 4)` is attained by an explicit Berge-$C_4$-free
`k`-uniform hypergraph on `Fin n`. -/
theorem exists_isBergeFree_card_edges_eq_bergeExtremalNumber (k n : ℕ) :
    ∃ H : UniformHypergraph k (Fin n),
      H.IsBergeFree (SimpleGraph.cycleGraph 4) ∧
      #H.edges = bergeExtremalNumber k n (SimpleGraph.cycleGraph 4) := by
  let S : Set ℕ := {m : ℕ | ∃ H : UniformHypergraph k (Fin n),
    H.IsBergeFree (SimpleGraph.cycleGraph 4) ∧ #H.edges = m}
  have hne : S.Nonempty := ⟨0, empty k (Fin n),
    isBergeFree_empty_of_ne_bot cycleGraph_four_ne_bot, edges_empty ▸ card_empty⟩
  have hbdd : BddAbove S := ⟨n.choose k, by rintro _ ⟨G, _, rfl⟩; simpa using G.card_edges_le⟩
  rw [bergeExtremalNumber_def]
  exact Nat.sSup_mem hne hbdd

end BergeFourCycle

/-! ### Tight hyperedge equivalence, blocks, $K_4^{(3)-}$, and star-like blocks -/

section Blocks

/-- The tight adjacency graph on `H.edges`: two distinct hyperedges are adjacent when their
intersection has cardinality `2`. -/
def tightEdgeGraph {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) :
    SimpleGraph H.edges where
  Adj e f := e ≠ f ∧ #(e.1 ∩ f.1) = 2
  symm := ⟨fun _ _ ⟨hne, hc⟩ ↦ ⟨hne.symm, by rwa [inter_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma tightEdgeGraph_def {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) :
    (tightEdgeGraph H).Adj = fun e f : H.edges ↦ e ≠ f ∧ #(e.1 ∩ f.1) = 2 := by rfl

@[simp, grind =]
lemma tightEdgeGraph_adj {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    {e f : H.edges} :
    (tightEdgeGraph H).Adj e f ↔ e ≠ f ∧ #(e.1 ∩ f.1) = 2 := by rfl

instance instDecidableRelTightEdgeGraphAdj {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) : DecidableRel (tightEdgeGraph H).Adj :=
  fun e f ↦ inferInstanceAs (Decidable (e ≠ f ∧ #(e.1 ∩ f.1) = 2))

/-- In a `3`-uniform hypergraph, two hyperedges are adjacent in `tightEdgeGraph H` if and only if
their intersection has cardinality `2` (distinctness is automatic since `#(e ∩ e) = 3`). -/
lemma tightEdgeGraph_adj_three_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {e f : H.edges} :
    (tightEdgeGraph H).Adj e f ↔ #(e.1 ∩ f.1) = 2 := by
  rw [tightEdgeGraph_adj]
  refine ⟨And.right, fun h2 ↦ ⟨?_, h2⟩⟩
  rintro rfl
  rw [inter_self, H.edge_card e.1 e.2] at h2
  omega

/-- A **block** of a uniform hypergraph `H`: an equivalence class of hyperedges of `H` under tight
reachability (`|e_i ∩ e_{i+1}| = 2` along hyperedge sequences). -/
@[ext]
structure Block {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) where
  /-- The hyperedges belonging to the block. -/
  edges : Finset (Finset V)
  /-- Every block is an equivalence class of `tightEdgeGraph H` for some representative
  hyperedge. -/
  exists_rep : ∃ e₀ : H.edges,
    ∀ f : Finset V, f ∈ edges ↔ ∃ hf : f ∈ H.edges, (tightEdgeGraph H).Reachable e₀ ⟨f, hf⟩

instance instDecidableEqBlock {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) :
    DecidableEq (Block H) :=
  fun B₁ B₂ ↦ decidable_of_iff (B₁.edges = B₂.edges) Block.ext_iff.symm

lemma Block.edges_subset {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (B : Block H) : B.edges ⊆ H.edges := by
  rcases B.exists_rep with ⟨e₀, hrep⟩
  intro f hf
  exact ((hrep f).mp hf).1

lemma Block.edges_nonempty {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (B : Block H) : B.edges.Nonempty := by
  rcases B.exists_rep with ⟨e₀, hrep⟩
  exact ⟨e₀.1, (hrep e₀.1).mpr ⟨e₀.2, SimpleGraph.Reachable.rfl⟩⟩

lemma Block.edge_card {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (B : Block H) {e : Finset V} (he : e ∈ B.edges) : #e = r :=
  H.edge_card e (B.edges_subset he)

/-- If `e ∈ B.edges` and `f ∈ H.edges` are reachable in `tightEdgeGraph H`, then `f ∈ B.edges`. -/
lemma Block.mem_edges_of_reachable {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (B : Block H) {e f : Finset V} (heB : e ∈ B.edges)
    (heH : e ∈ H.edges) (hfH : f ∈ H.edges)
    (hreach : (tightEdgeGraph H).Reachable ⟨e, heH⟩ ⟨f, hfH⟩) : f ∈ B.edges := by
  rcases B.exists_rep with ⟨e₀, hrep⟩
  rcases (hrep e).mp heB with ⟨_, hr₀⟩
  exact (hrep f).mpr ⟨hfH, hr₀.trans hreach⟩

/-- Every two hyperedges in the same block are reachable from one another in `tightEdgeGraph H`. -/
lemma Block.reachable_of_mem_edges {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (B : Block H) {e f : Finset V}
    (heB : e ∈ B.edges) (hfB : f ∈ B.edges) :
    (tightEdgeGraph H).Reachable ⟨e, B.edges_subset heB⟩ ⟨f, B.edges_subset hfB⟩ := by
  rcases B.exists_rep with ⟨e₀, hrep⟩
  rcases (hrep e).mp heB with ⟨_, hre⟩
  rcases (hrep f).mp hfB with ⟨_, hrf⟩
  exact hre.symm.trans hrf

/-- Two blocks sharing a hyperedge are equal. -/
lemma Block.eq_of_mem_edges {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    {B₁ B₂ : Block H} {e : Finset V} (h₁ : e ∈ B₁.edges) (h₂ : e ∈ B₂.edges) : B₁ = B₂ := by
  ext f
  constructor
  · intro hf
    exact B₂.mem_edges_of_reachable h₂ (B₁.edges_subset h₁) (B₁.edges_subset hf)
      (B₁.reachable_of_mem_edges h₁ hf)
  · intro hf
    exact B₁.mem_edges_of_reachable h₁ (B₂.edges_subset h₂) (B₂.edges_subset hf)
      (B₂.reachable_of_mem_edges h₂ hf)

/-- The block of `H` containing a given hyperedge `e ∈ H.edges`. -/
noncomputable def blockOf {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    {e : Finset V} (he : e ∈ H.edges) : Block H where
  edges := by
    classical
    exact (H.edges.attach.filter fun f ↦ (tightEdgeGraph H).Reachable ⟨e, he⟩ f).image
      Subtype.val
  exists_rep := by
    classical
    refine ⟨⟨e, he⟩, fun f ↦ ?_⟩
    simp only [mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨g, hg, hr, hgf⟩ ↦ hgf ▸ ⟨hg, hr⟩, fun ⟨hf, hr⟩ ↦ ⟨f, hf, hr, rfl⟩⟩

@[simp, grind =]
lemma mem_blockOf_edges_iff {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    {e f : Finset V} (he : e ∈ H.edges) :
    f ∈ (blockOf H he).edges ↔
      ∃ hf : f ∈ H.edges, (tightEdgeGraph H).Reachable ⟨e, he⟩ ⟨f, hf⟩ := by
  classical
  simp only [blockOf, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨g, hg, hr, hgf⟩ ↦ hgf ▸ ⟨hg, hr⟩, fun ⟨hf, hr⟩ ↦ ⟨f, hf, hr, rfl⟩⟩

lemma self_mem_blockOf_edges {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    {e : Finset V} (he : e ∈ H.edges) : e ∈ (blockOf H he).edges :=
  (mem_blockOf_edges_iff he).mpr ⟨he, SimpleGraph.Reachable.rfl⟩

/-- The finite set of all blocks of `H`. -/
noncomputable def blocks {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) :
    Finset (Block H) := H.edges.attach.image (fun e ↦ blockOf H e.2)

lemma blocks_def {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) :
    blocks H = H.edges.attach.image (fun e ↦ blockOf H e.2) := by rfl

@[simp] lemma mem_blocks {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (B : Block H) : B ∈ blocks H := by
  rcases B.edges_nonempty with ⟨e, he⟩
  rw [blocks_def, mem_image]
  exact ⟨⟨e, B.edges_subset he⟩, mem_attach _ _,
    Block.eq_of_mem_edges (self_mem_blockOf_edges (B.edges_subset he)) he⟩

noncomputable instance instFintypeBlock {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) : Fintype (Block H) where
  elems := blocks H
  complete := mem_blocks

@[simp] lemma univ_block_eq_blocks {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) : (univ : Finset (Block H)) = blocks H := by rfl

/-- The hyperedge sets of the blocks of `H` form a pairwise disjoint partition of `H.edges`. -/
lemma biUnion_block_edges {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) :
    (blocks H).biUnion Block.edges = H.edges := by
  ext e
  simp only [mem_biUnion]
  exact ⟨fun ⟨B, _, he⟩ ↦ B.edges_subset he,
    fun he ↦ ⟨blockOf H he, mem_blocks _, self_mem_blockOf_edges he⟩⟩

lemma pairwiseDisjoint_block_edges {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) :
    ((blocks H : Set (Block H))).PairwiseDisjoint Block.edges := by
  intro B₁ _ B₂ _ hne
  exact Finset.disjoint_left.mpr fun e h₁ h₂ ↦ hne (Block.eq_of_mem_edges h₁ h₂)

/-- The hyperedge counts of the blocks of `H` sum to `#H.edges`. -/
theorem sum_card_block_edges {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) :
    ∑ B ∈ blocks H, #B.edges = #H.edges := by
  rw [← card_biUnion (pairwiseDisjoint_block_edges H), biUnion_block_edges]

/-- The vertex finset `V(B)` of a block `B`, defined as the union of its hyperedges. -/
def Block.verts {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (B : Block H) : Finset V :=
  B.edges.biUnion id

lemma Block.verts_def {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (B : Block H) : B.verts = B.edges.biUnion id := by rfl

@[simp, grind =]
lemma Block.mem_verts_iff {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    {B : Block H} {v : V} : v ∈ B.verts ↔ ∃ e ∈ B.edges, v ∈ e := by
  simp [Block.verts_def]

/-- A block `B` viewed as a spanning `r`-uniform subhypergraph on `V`. -/
def Block.toUniformHypergraph {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (B : Block H) : UniformHypergraph r V where
  edges := B.edges
  edge_card _ he := B.edge_card he

@[simp]
lemma Block.edges_toUniformHypergraph {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (B : Block H) : B.toUniformHypergraph.edges = B.edges := by rfl

/-- A block `B` viewed as an `r`-uniform hypergraph on its own vertex set `B.verts`. -/
def Block.subhypergraph {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (B : Block H) : UniformHypergraph r B.verts where
  edges := ((univ : Finset B.verts).powersetCard r).filter
    (fun f ↦ f.map (Function.Embedding.subtype _) ∈ B.edges)
  edge_card _ hf := (mem_powersetCard.mp (mem_filter.mp hf).1).2

@[simp, grind =]
lemma Block.mem_subhypergraph_edges_iff {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {B : Block H} {f : Finset B.verts} :
    f ∈ B.subhypergraph.edges ↔ f.map (Function.Embedding.subtype _) ∈ B.edges := by
  simp only [Block.subhypergraph, mem_filter, mem_powersetCard, subset_univ, true_and]
  exact ⟨And.right, fun hf ↦ ⟨by simpa using B.edge_card hf, hf⟩⟩

@[simp]
lemma Block.card_subhypergraph_edges {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (B : Block H) :
    #B.subhypergraph.edges = #B.edges := by
  refine card_bij (fun f _ ↦ f.map (Function.Embedding.subtype _)) ?_ ?_ ?_
  · intro f hf
    exact Block.mem_subhypergraph_edges_iff.mp hf
  · intro f₁ _ f₂ _ hEq
    exact map_injective (Function.Embedding.subtype _) hEq
  · intro e he
    let f : Finset B.verts := univ.filter (fun x : B.verts ↦ x.1 ∈ e)
    have hmap : f.map (Function.Embedding.subtype _) = e := by
      ext v
      simp only [f, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
        Subtype.exists]
      exact ⟨fun ⟨w, _, hwe, hwv⟩ ↦ hwv ▸ hwe,
        fun hve ↦ ⟨v, Block.mem_verts_iff.mpr ⟨e, he, hve⟩, hve, rfl⟩⟩
    exact ⟨f, Block.mem_subhypergraph_edges_iff.mpr (hmap.symm ▸ he), hmap⟩

/-- The $2$-shadow $\partial B$ of a block `B` on `V`. -/
def Block.shadowGraph {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (B : Block H) : SimpleGraph V :=
  B.toUniformHypergraph.primalGraph

lemma Block.shadowGraph_def {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (B : Block H) : B.shadowGraph = B.toUniformHypergraph.primalGraph := by rfl

@[simp, grind =]
lemma Block.shadowGraph_adj {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    {B : Block H} {u v : V} :
    B.shadowGraph.Adj u v ↔ u ≠ v ∧ ∃ e ∈ B.edges, u ∈ e ∧ v ∈ e := by
  exact primalGraph_adj

instance instDecidableRelBlockShadowGraphAdj {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (B : Block H) : DecidableRel B.shadowGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (B.toUniformHypergraph.primalGraph.Adj u v))

/-- The `3`-uniform hypergraph $K_4^{(3)-}$ on `Fin 4` with four vertices and three hyperedges. -/
def k4Minus : UniformHypergraph 3 (Fin 4) where
  edges := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}
  edge_card e he := by
    rcases mem_insert.mp he with rfl | he
    · decide
    · rcases mem_insert.mp he with rfl | he
      · decide
      · rw [mem_singleton.mp he]; decide

lemma k4Minus_edges_def :
    k4Minus.edges = ({{0, 1, 2}, {0, 1, 3}, {0, 2, 3}} : Finset (Finset (Fin 4))) := by rfl

@[simp]
lemma card_k4Minus_edges : #k4Minus.edges = 3 := by decide

/-- A block `B` is isomorphic to $K_4^{(3)-}$ if its hypergraph on `V(B)` is isomorphic to
`k4Minus`. -/
def Block.IsIsoK4Minus {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (B : Block H) : Prop :=
  B.subhypergraph.IsIso k4Minus

lemma Block.isIsoK4Minus_def {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (B : Block H) : B.IsIsoK4Minus = B.subhypergraph.IsIso k4Minus := by rfl

@[simp, grind =]
lemma Block.isIsoK4Minus_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {B : Block H} : B.IsIsoK4Minus ↔ B.subhypergraph.IsIso k4Minus := by rfl

/-- A block `B` has **star-like form** if there is a central edge `e ∈ B.edges` such that every
other edge of `B` shares two vertices with `e`, and any two distinct non-central edges intersect
only inside `e`. -/
def Block.IsStarLike {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (B : Block H) : Prop :=
  ∃ e ∈ B.edges,
    (∀ f ∈ B.edges, f ≠ e → #(f ∩ e) = 2) ∧
    (∀ f₁ ∈ B.edges, f₁ ≠ e → ∀ f₂ ∈ B.edges, f₂ ≠ e → f₁ ≠ f₂ → f₁ ∩ f₂ ⊆ e)

lemma Block.isStarLike_def {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (B : Block H) :
    B.IsStarLike = ∃ e ∈ B.edges,
      (∀ f ∈ B.edges, f ≠ e → #(f ∩ e) = 2) ∧
      (∀ f₁ ∈ B.edges, f₁ ≠ e → ∀ f₂ ∈ B.edges, f₂ ≠ e → f₁ ≠ f₂ → f₁ ∩ f₂ ⊆ e) := by rfl

@[simp, grind =]
lemma Block.isStarLike_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {B : Block H} :
    B.IsStarLike ↔ ∃ e ∈ B.edges,
      (∀ f ∈ B.edges, f ≠ e → #(f ∩ e) = 2) ∧
      (∀ f₁ ∈ B.edges, f₁ ≠ e → ∀ f₂ ∈ B.edges, f₂ ≠ e → f₁ ≠ f₂ → f₁ ∩ f₂ ⊆ e) := by rfl

end Blocks

/-! ### Shadow-edge partition across blocks and vertex-degree bounds -/

section ShadowPartitionAndDegrees

/-- In a `3`-uniform hypergraph, any two hyperedges containing the same pair of distinct vertices
belong to the same block. -/
theorem block_eq_of_pair_subset {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {B₁ B₂ : Block H} {e f : Finset V} (he : e ∈ B₁.edges) (hf : f ∈ B₂.edges)
    {x y : V} (hxy : x ≠ y) (hxe : x ∈ e) (hye : y ∈ e) (hxf : x ∈ f) (hyf : y ∈ f) :
    B₁ = B₂ := by
  by_cases hef : e = f
  · subst hef; exact Block.eq_of_mem_edges he hf
  · have hsub2 : ({x, y} : Finset V) ⊆ e ∩ f := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨hxe, hxf⟩
      · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hye, hyf⟩
    have hge2 : 2 ≤ #(e ∩ f) := (card_pair hxy).symm.trans_le (card_le_card hsub2)
    have hle3 : #(e ∩ f) ≤ 3 :=
      (card_le_card inter_subset_left).trans_eq (B₁.edge_card he)
    have hne3 : #(e ∩ f) ≠ 3 := by
      intro h3
      have heq : e ∩ f = e :=
        eq_of_subset_of_card_le inter_subset_left (by rw [B₁.edge_card he, h3])
      have hsub : e ⊆ f := heq ▸ inter_subset_right
      exact hef (eq_of_subset_of_card_le hsub (by rw [B₁.edge_card he, B₂.edge_card hf]))
    have h2 : #(e ∩ f) = 2 := by omega
    have hadj : (tightEdgeGraph H).Adj ⟨e, B₁.edges_subset he⟩ ⟨f, B₂.edges_subset hf⟩ :=
      ⟨Subtype.coe_ne_coe.mp hef, h2⟩
    have hfB₁ : f ∈ B₁.edges :=
      B₁.mem_edges_of_reachable he (B₁.edges_subset he) (B₂.edges_subset hf) hadj.reachable
    exact Block.eq_of_mem_edges hfB₁ hf

/-- Every edge of the $2$-shadow $\partial H$ belongs to the $2$-shadow $\partial B$ of a unique
block `B` of `H`. -/
theorem existsUnique_block_shadowGraph_adj {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {x y : V} (hadj : H.primalGraph.Adj x y) :
    ∃! B : Block H, B.shadowGraph.Adj x y := by
  rcases primalGraph_adj.mp hadj with ⟨hxy, e, he, hxe, hye⟩
  refine ⟨blockOf H he, Block.shadowGraph_adj.mpr ⟨hxy, e, self_mem_blockOf_edges he, hxe, hye⟩,
    fun B hB ↦ ?_⟩
  rcases Block.shadowGraph_adj.mp hB with ⟨_, f, hf, hxf, hyf⟩
  exact block_eq_of_pair_subset hf (self_mem_blockOf_edges he) hxy hxf hyf hxe hye

/-- The edge sets of the block $2$-shadows $\partial B$ partition the edge set of $\partial H$, so
their cardinalities sum to `#H.primalGraph.edgeFinset`. -/
theorem card_primalGraph_edgeFinset_eq_sum_blocks {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    #H.primalGraph.edgeFinset = ∑ B ∈ blocks H, #B.shadowGraph.edgeFinset := by
  have hdisj : ((blocks H : Set (Block H))).PairwiseDisjoint
      (fun B : Block H ↦ B.shadowGraph.edgeFinset) := by
    intro B₁ _ B₂ _ hne
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
    rw [SimpleGraph.mem_edgeFinset] at hs₁ hs₂
    refine Sym2.ind (fun x y hxy₁ hxy₂ ↦ ?_) s hs₁ hs₂
    have hadj₁ : B₁.shadowGraph.Adj x y := B₁.shadowGraph.mem_edgeSet.mp hxy₁
    have hadj₂ : B₂.shadowGraph.Adj x y := B₂.shadowGraph.mem_edgeSet.mp hxy₂
    rcases Block.shadowGraph_adj.mp hadj₁ with ⟨hxy, e, he, hxe, hye⟩
    rcases Block.shadowGraph_adj.mp hadj₂ with ⟨_, f, hf, hxf, hyf⟩
    exact hne (block_eq_of_pair_subset he hf hxy hxe hye hxf hyf)
  rw [← card_biUnion hdisj]
  congr 1
  ext s
  simp only [mem_biUnion, SimpleGraph.mem_edgeFinset]
  refine Sym2.ind (fun x y ↦ ?_) s
  simp only [SimpleGraph.mem_edgeSet, mem_blocks, true_and]
  exact ⟨fun h ↦ let ⟨B, hB, _⟩ := existsUnique_block_shadowGraph_adj h; ⟨B, hB⟩,
    fun ⟨B, hB⟩ ↦ by
      rcases Block.shadowGraph_adj.mp hB with ⟨hxy, e, he, hxe, hye⟩
      exact primalGraph_adj.mpr ⟨hxy, e, B.edges_subset he, hxe, hye⟩⟩

/-- The degree $d_s(v)$ of a vertex `v` in the $2$-shadow $G = \partial H$. -/
def shadowDegree {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (v : V) : ℕ :=
  H.primalGraph.degree v

lemma shadowDegree_def {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (v : V) :
    shadowDegree H v = H.primalGraph.degree v := by rfl

@[simp]
lemma shadowDegree_apply {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (v : V) :
    shadowDegree H v = H.primalGraph.degree v := by rfl

/-- The finset of blocks of `H` whose vertex set contains `v`. -/
noncomputable def blocksContaining {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (v : V) : Finset (Block H) :=
  (blocks H).filter (fun B ↦ v ∈ B.verts)

lemma blocksContaining_def {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (v : V) :
    blocksContaining H v = (blocks H).filter (fun B ↦ v ∈ B.verts) := by rfl

@[simp, grind =]
lemma mem_blocksContaining_iff {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {v : V} {B : Block H} :
    B ∈ blocksContaining H v ↔ v ∈ B.verts := by
  simp [blocksContaining_def]

/-- The block degree $d_b(v)$: the number of blocks of `H` containing `v`. -/
noncomputable def blockDegree {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (v : V) : ℕ :=
  #(blocksContaining H v)

lemma blockDegree_def {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (v : V) :
    blockDegree H v = #(blocksContaining H v) := by rfl

/-- Double-counting identity $\sum_v d_b(v) = \sum_B |V(B)|$. -/
theorem sum_blockDegree_eq_sum_card_verts {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) :
    ∑ v : V, blockDegree H v = ∑ B ∈ blocks H, #B.verts := by
  have h1 : ∀ v : V, blockDegree H v = ∑ B ∈ blocks H, if v ∈ B.verts then 1 else 0 := fun v ↦ by
    rw [blockDegree_def, blocksContaining_def, card_eq_sum_ones, sum_filter]
  have h2 : ∀ B ∈ blocks H, #B.verts = ∑ v : V, if v ∈ B.verts then 1 else 0 := fun B _ ↦ by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones]
  simp_rw [h1]
  rw [sum_comm, sum_congr rfl h2]

/-- Double-counting identity $\sum_v d_s(v) = 2 |E(\partial H)| = 2 \sum_B |E(\partial B)|$. -/
theorem sum_shadowDegree_eq_two_mul_sum_blocks {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    ∑ v : V, shadowDegree H v = 2 * ∑ B ∈ blocks H, #B.shadowGraph.edgeFinset := by
  simp only [shadowDegree_def]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, card_primalGraph_edgeFinset_eq_sum_blocks]

/-- Every `3`-uniform hypergraph satisfies $|E(\partial H)| \le 3 |E(H)|$. -/
theorem card_primalGraph_edgeFinset_le_three_mul {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    #H.primalGraph.edgeFinset ≤ 3 * #H.edges := by
  have hsub : H.primalGraph.edgeFinset ⊆
      H.edges.biUnion (fun e ↦ e.offDiag.image (fun p ↦ s(p.1, p.2))) := by
    intro s hs
    rw [SimpleGraph.mem_edgeFinset] at hs
    refine Sym2.ind (fun x y hxy ↦ ?_) s hs
    rcases primalGraph_adj.mp (H.primalGraph.mem_edgeSet.mp hxy) with ⟨hne, e, he, hxe, hye⟩
    rw [mem_biUnion]
    exact ⟨e, he, mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hxe, hye, hne⟩, rfl⟩⟩
  have hcard_e : ∀ e ∈ H.edges, #(e.offDiag.image (fun p : V × V ↦ s(p.1, p.2))) ≤ 3 := by
    intro e he
    have hc3 := H.edge_card e he
    rcases card_eq_three.mp hc3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hsub3 : (({a, b, c} : Finset V).offDiag.image (fun p : V × V ↦ s(p.1, p.2))) ⊆
        {s(a, b), s(a, c), s(b, c)} := by
      intro z hz
      rcases mem_image.mp hz with ⟨⟨u, v⟩, huv, rfl⟩
      rcases mem_offDiag.mp huv with ⟨hu, hv, huv_ne⟩
      simp only [mem_insert, mem_singleton] at hu hv ⊢
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals
        first
        | exact absurd rfl huv_ne
        | exact Or.inl rfl
        | exact Or.inl Sym2.eq_swap
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inl Sym2.eq_swap)
        | exact Or.inr (Or.inr rfl)
        | exact Or.inr (Or.inr Sym2.eq_swap)
    exact (card_le_card hsub3).trans card_le_three
  calc #H.primalGraph.edgeFinset
      ≤ #(H.edges.biUnion (fun e ↦ e.offDiag.image (fun p ↦ s(p.1, p.2)))) := card_le_card hsub
    _ ≤ ∑ e ∈ H.edges, #(e.offDiag.image (fun p ↦ s(p.1, p.2))) := card_biUnion_le
    _ ≤ ∑ _e ∈ H.edges, 3 := sum_le_sum hcard_e
    _ = 3 * #H.edges := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Upper bound $\sum_v d_s(v) \le 6 m$ for any `3`-uniform hypergraph on a finite vertex type. -/
theorem sum_shadowDegree_le_six_mul {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    ∑ v : V, shadowDegree H v ≤ 6 * #H.edges := by
  simp only [shadowDegree_def]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
  have h3 := card_primalGraph_edgeFinset_le_three_mul H
  omega

/-- Upper bound $\sum_v d_b(v) \le 3 m$ for any `3`-uniform hypergraph on a finite vertex type. -/
theorem sum_blockDegree_le_three_mul {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    ∑ v : V, blockDegree H v ≤ 3 * #H.edges := by
  rw [sum_blockDegree_eq_sum_card_verts]
  have hB : ∀ B ∈ blocks H, #B.verts ≤ 3 * #B.edges := fun B _ ↦ by
    calc #B.verts = #(B.edges.biUnion id) := by rfl
      _ ≤ ∑ e ∈ B.edges, #e := card_biUnion_le
      _ = ∑ _e ∈ B.edges, 3 := sum_congr rfl fun e he ↦ B.edge_card he
      _ = 3 * #B.edges := by rw [sum_const, smul_eq_mul, mul_comm]
  calc ∑ B ∈ blocks H, #B.verts
      ≤ ∑ B ∈ blocks H, 3 * #B.edges := sum_le_sum hB
    _ = 3 * ∑ B ∈ blocks H, #B.edges := (mul_sum (blocks H) (fun B ↦ #B.edges) 3).symm
    _ = 3 * #H.edges := by rw [sum_card_block_edges]

/-- The block neighborhood $N_B(v) = \{x \in V(H) : vx \in E(\partial B)\}$. -/
def Block.neighborhood {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (B : Block H) (v : V) : Finset V :=
  B.shadowGraph.neighborFinset v

lemma Block.neighborhood_def {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (B : Block H) (v : V) :
    B.neighborhood v = B.shadowGraph.neighborFinset v := by rfl

@[simp, grind =]
lemma Block.mem_neighborhood_iff {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {B : Block H} {v x : V} :
    x ∈ B.neighborhood v ↔ B.shadowGraph.Adj v x := by
  exact SimpleGraph.mem_neighborFinset B.shadowGraph v x

/-- The block neighborhood size $a_B(v) = |N_B(v)|$. -/
def Block.neighborCard {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (B : Block H) (v : V) : ℕ :=
  #(B.neighborhood v)

lemma Block.neighborCard_def {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (B : Block H) (v : V) :
    B.neighborCard v = #(B.neighborhood v) := by rfl

/-- Over all blocks `B` containing `v`, the neighborhoods `N_B(v)` are pairwise disjoint and
partition `N_G(v)`. -/
theorem pairwiseDisjoint_block_neighborhood {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (v : V) :
    ((blocksContaining H v : Set (Block H))).PairwiseDisjoint (fun B ↦ B.neighborhood v) := by
  intro B₁ _ B₂ _ hne
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rcases Block.shadowGraph_adj.mp (Block.mem_neighborhood_iff.mp hx₁) with ⟨hvx, e, he, hve, hxe⟩
  rcases Block.shadowGraph_adj.mp (Block.mem_neighborhood_iff.mp hx₂) with ⟨_, f, hf, hvf, hxf⟩
  exact hne (block_eq_of_pair_subset he hf hvx hve hxe hvf hxf)

theorem biUnion_block_neighborhood {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (v : V) :
    (blocksContaining H v).biUnion (fun B ↦ B.neighborhood v) =
      H.primalGraph.neighborFinset v := by
  ext x
  simp only [mem_biUnion, mem_blocksContaining_iff, Block.mem_neighborhood_iff,
    SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨B, _, hadj⟩
    rcases Block.shadowGraph_adj.mp hadj with ⟨hvx, e, he, hve, hxe⟩
    exact primalGraph_adj.mpr ⟨hvx, e, B.edges_subset he, hve, hxe⟩
  · intro hadj
    rcases existsUnique_block_shadowGraph_adj hadj with ⟨B, hB, _⟩
    rcases Block.shadowGraph_adj.mp hB with ⟨_, e, he, hve, _⟩
    exact ⟨B, Block.mem_verts_iff.mpr ⟨e, he, hve⟩, hB⟩

/-- For every vertex `v`, $\sum_{B \ni v} a_B(v) = d_s(v)$. -/
theorem sum_neighborCard_eq_shadowDegree {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (v : V) :
    ∑ B ∈ blocksContaining H v, B.neighborCard v = shadowDegree H v := by
  simp only [Block.neighborCard_def, shadowDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree]
  rw [← card_biUnion (pairwiseDisjoint_block_neighborhood H v), biUnion_block_neighborhood]

/-- For every block `B` containing `v` in a `3`-uniform hypergraph, $a_B(v) \ge 2$. -/
theorem two_le_neighborCard_of_mem_blocksContaining {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {v : V} {B : Block H} (hB : B ∈ blocksContaining H v) :
    2 ≤ B.neighborCard v := by
  rcases Block.mem_verts_iff.mp (mem_blocksContaining_iff.mp hB) with ⟨e, he, hve⟩
  have hc2 : #(e.erase v) = 2 := by
    rw [card_erase_of_mem hve, B.edge_card he]
  have hsub : e.erase v ⊆ B.neighborhood v := by
    intro x hx
    rcases mem_erase.mp hx with ⟨hxv, hxe⟩
    exact Block.mem_neighborhood_iff.mpr (Block.shadowGraph_adj.mpr ⟨hxv.symm, e, he, hve, hxe⟩)
  rw [Block.neighborCard_def, ← hc2]
  exact card_le_card hsub

/-- Every vertex `v` in a `3`-uniform hypergraph satisfies $d_s(v) \ge 2 d_b(v)$. -/
theorem two_mul_blockDegree_le_shadowDegree {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (v : V) :
    2 * blockDegree H v ≤ shadowDegree H v := by
  rw [← sum_neighborCard_eq_shadowDegree H v, blockDegree_def]
  calc 2 * #(blocksContaining H v)
      = ∑ _B ∈ blocksContaining H v, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ B ∈ blocksContaining H v, B.neighborCard v :=
        sum_le_sum fun _ hB ↦ two_le_neighborCard_of_mem_blocksContaining hB

end ShadowPartitionAndDegrees

end Papers.arxiv_2606_07126
