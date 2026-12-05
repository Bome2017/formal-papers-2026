module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metrose Metsidik, Xian'an Jin, "Two
   conjectures on graphs and their edge-path matrices", arXiv:2608.15992,
   https://arxiv.org/abs/2608.15992. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CactusGraph.Attach
public import Papers.arxiv_2608_15992.SuperWheels

import Mathlib.Tactic.Linarith

/-!
# Edge-Count Bounds and Conjecture 1 for `arXiv:2608.15992`

This module formalizes under standard Lean axioms the extremal edge-count bounds and sharp
block-cactus witnesses from Section 2 of Metrose Metsidik and Xian'an Jin, "Two conjectures on
graphs and their edge-path matrices" (`arXiv:2608.15992`):

1. **Rational `2`-cactus bounds (Proposition 2.2)**: rational companion `twoCactus_edge_bounds_rat`.
2. **Conjecture 1.1 / Corollary 2.11**: every finite simple graph with
   `edgePathMatrix G ≤ q • offDiagOnes V` satisfies
   `2 * G.edgeSet.ncard ≤ (q + 1) * (Nat.card V - 1)` (proved via Mader's theorem).
3. **Single-block `$q$-cactus` edge bound (Theorem 2.7)**: natural and rational upper bounds when
   `IsKCactus G q` and `G.blockCount = 1`.
4. **Two-sided bounds (Theorem 2.9)**: `q * n ≤ 2 * |E(G)| ≤ (q + 1) * (n - 1)` under
   `edgePathMatrix G = q • offDiagOnes V`.
5. **Graphs with super `$q$-wheel` blocks (Corollary 2.10)**: exact edge count
   `2 * |E(G)| = (q + 1) * (n - 1)` and a concrete `2`-block `3`-cactus witness
   `twoSuperWheelFourGraph`.

## Main declarations

- `twoCactus_edge_bounds_rat`
- `two_mul_ncard_edgeSet_le_of_edgePathMatrix_le`, `ncard_edgeSet_le_of_edgePathMatrix_le_rat`
- `two_mul_ncard_edgeSet_le_of_isKCactus_of_blockCount_eq_one`,
  `ncard_edgeSet_le_of_isKCactus_of_blockCount_eq_one_rat`
- `ncard_edgeSet_bounds_of_edgePathMatrix_eq`, `ncard_edgeSet_bounds_of_edgePathMatrix_eq_rat`
- `two_mul_ncard_edgeSet_eq_of_forall_isBlock_isSuperWheel`,
  `ncard_edgeSet_eq_of_forall_isBlock_isSuperWheel_rat`, `twoSuperWheelFourGraph`,
  `twoSuperWheelFourGraph_def`, `twoSuperWheelFourGraph_witness`

## Source correspondence

Corresponds to `arXiv:2608.15992` (Section 1: Conjecture 1.1; Section 2: Proposition 2.2,
Theorem 2.7, Theorem 2.9, Corollary 2.10, and Corollary 2.11).
-/

@[expose] public section

namespace Papers.arxiv_2608_15992

open Finset Matrix SimpleGraph
open scoped PaperLib.MatrixEntrywiseOrder

section RationalTwoCactus

/-- Rational form of the `2`-cactus edge-count bounds: for any nontrivial finite simple graph `G`
with `edgePathMatrix G = 2 • offDiagOnes V`, `n ≤ |E(G)| ≤ 3(n - 1)/2`. -/
theorem twoCactus_edge_bounds_rat {V : Type*} [Finite V] [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} (h : edgePathMatrix G = 2 • offDiagOnes V) :
    (Nat.card V : ℚ) ≤ G.edgeSet.ncard ∧
      (G.edgeSet.ncard : ℚ) ≤ 3 * ((Nat.card V : ℚ) - 1) / 2 := by
  obtain ⟨hlo, hhi⟩ := twoCactus_edge_bounds h
  have h1 : 1 ≤ Nat.card V := Nat.card_pos_iff.mpr ⟨‹Nontrivial V›.to_nonempty, inferInstance⟩
  have hlo' : (Nat.card V : ℚ) ≤ (G.edgeSet.ncard : ℚ) := by exact_mod_cast hlo
  have hhi' : (2 : ℚ) * (G.edgeSet.ncard : ℚ) ≤ 3 * ((Nat.card V - 1 : ℕ) : ℚ) := by
    exact_mod_cast hhi
  rw [Nat.cast_sub h1, Nat.cast_one] at hhi'
  exact ⟨hlo', by linarith⟩

end RationalTwoCactus

section ConjectureOneAndSingleBlock

/-- **Edge-count upper bound under bounded edge-path matrix**: every finite simple graph `G` on
`n` vertices satisfying `edgePathMatrix G ≤ q • offDiagOnes V` has
`2 * |E(G)| ≤ (q + 1) * (n - 1)`. -/
theorem two_mul_ncard_edgeSet_le_of_edgePathMatrix_le {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {q : ℕ} (h : edgePathMatrix G ≤ q • offDiagOnes V) :
    2 * G.edgeSet.ncard ≤ (q + 1) * (Nat.card V - 1) := by
  have := Fintype.ofFinite V
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  by_cases hn : q + 2 ≤ Fintype.card V
  · have huec : G.upperEdgeConnectivity ≤ q :=
      (edgePathMatrix_le_smul_offDiagOnes_iff_upperEdgeConnectivity_le G q).mp h
    have hsum := sum_max_degree_le_of_upperEdgeConnectivity_le G hn huec
    rw [← G.add_degreeDeficiencySum_eq_sum_max q] at hsum
    omega
  · have hdeg : ∀ v : V, G.degree v ≤ Fintype.card V - 1 := fun v ↦ by
      have := G.degree_lt_card_verts v
      omega
    have hsum_deg : 2 * #G.edgeFinset ≤ Fintype.card V * (Fintype.card V - 1) := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      calc
        ∑ v : V, G.degree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
          Finset.sum_le_sum fun v _ ↦ hdeg v
        _ = Fintype.card V * (Fintype.card V - 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hle_q1 : Fintype.card V ≤ q + 1 := by omega
    exact hsum_deg.trans (Nat.mul_le_mul_right _ hle_q1)

/-- Rational form of `two_mul_ncard_edgeSet_le_of_edgePathMatrix_le`: on a nonempty finite vertex
type, `edgePathMatrix G ≤ q • offDiagOnes V` implies `|E(G)| ≤ (q + 1) * (n - 1) / 2`. -/
theorem ncard_edgeSet_le_of_edgePathMatrix_le_rat {V : Type*} [Finite V] [Nonempty V]
    [DecidableEq V] {G : SimpleGraph V} {q : ℕ} (h : edgePathMatrix G ≤ q • offDiagOnes V) :
    (G.edgeSet.ncard : ℚ) ≤ (q + 1 : ℚ) * ((Nat.card V : ℚ) - 1) / 2 := by
  have hle := two_mul_ncard_edgeSet_le_of_edgePathMatrix_le h
  have h1 : 1 ≤ Nat.card V := Nat.card_pos_iff.mpr ⟨‹Nonempty V›, inferInstance⟩
  have hle' :
      (2 : ℚ) * (G.edgeSet.ncard : ℚ) ≤ ((q + 1 : ℕ) : ℚ) * ((Nat.card V - 1 : ℕ) : ℚ) := by
    exact_mod_cast hle
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub h1, Nat.cast_one] at hle'
  linarith

/-- **Single-block `$q$-cactus` edge bound**: every finite `$q$-cactus` with a single block
satisfies `2 * |E(G)| ≤ (q + 1) * (n - 1)`. -/
theorem two_mul_ncard_edgeSet_le_of_isKCactus_of_blockCount_eq_one {V : Type*} [Finite V]
    {G : SimpleGraph V} {q : ℕ} (hKC : IsKCactus G q) (hbc : G.blockCount = 1) :
    2 * G.edgeSet.ncard ≤ (q + 1) * (Nat.card V - 1) := by
  classical
  have hconn : G.Connected := ((isKCactus_iff G q).mp hKC).1
  have hUniv : G.IsBlock Set.univ := (isBlock_univ_iff_blockCount_eq_one hconn).mp hbc
  have hB : edgePathMatrix (G.induce Set.univ) = q • offDiagOnes (Set.univ : Set V) :=
    ((isKCactus_iff G q).mp hKC).2 Set.univ hUniv
  have hEP : edgePathMatrix G = q • offDiagOnes V := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · have hu : (⟨u, Set.mem_univ u⟩ : Set.univ) ≠ ⟨v, Set.mem_univ v⟩ :=
        fun heq ↦ huv (congrArg Subtype.val heq)
      have hiso := edgePathMatrix_iso G.induceUnivIso ⟨u, Set.mem_univ u⟩ ⟨v, Set.mem_univ v⟩
      change edgePathMatrix G u v =
        edgePathMatrix (G.induce Set.univ) ⟨u, Set.mem_univ u⟩ ⟨v, Set.mem_univ v⟩ at hiso
      have hmat := congrFun (congrFun hB ⟨u, Set.mem_univ u⟩) ⟨v, Set.mem_univ v⟩
      rw [hiso, hmat]
      simp [Matrix.smul_apply, huv, hu]
  exact two_mul_ncard_edgeSet_le_of_edgePathMatrix_le hEP.le

/-- Rational single-block `$q$-cactus` edge bound: `|E(G)| ≤ (q + 1) * (n - 1) / 2`. -/
theorem ncard_edgeSet_le_of_isKCactus_of_blockCount_eq_one_rat {V : Type*} [Finite V]
    {G : SimpleGraph V} {q : ℕ} (hKC : IsKCactus G q) (hbc : G.blockCount = 1) :
    (G.edgeSet.ncard : ℚ) ≤ (q + 1 : ℚ) * ((Nat.card V : ℚ) - 1) / 2 := by
  have hconn : G.Connected := ((isKCactus_iff G q).mp hKC).1
  have : Nonempty V := hconn.nonempty
  have hle := two_mul_ncard_edgeSet_le_of_isKCactus_of_blockCount_eq_one hKC hbc
  have h1 : 1 ≤ Nat.card V := Nat.card_pos_iff.mpr ⟨hconn.nonempty, inferInstance⟩
  have hle' :
      (2 : ℚ) * (G.edgeSet.ncard : ℚ) ≤ ((q + 1 : ℕ) : ℚ) * ((Nat.card V - 1 : ℕ) : ℚ) := by
    exact_mod_cast hle
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub h1, Nat.cast_one] at hle'
  linarith

end ConjectureOneAndSingleBlock

section TwoSidedBounds

/-- **Two-sided edge bounds under `EP(G) = q(J - I)`**: on a nontrivial finite vertex type,
`edgePathMatrix G = q • offDiagOnes V` implies `q * n ≤ 2 * |E(G)| ≤ (q + 1) * (n - 1)`. -/
theorem ncard_edgeSet_bounds_of_edgePathMatrix_eq {V : Type*} [Finite V] [Nontrivial V]
    [DecidableEq V] {G : SimpleGraph V} {q : ℕ} (h : edgePathMatrix G = q • offDiagOnes V) :
    q * Nat.card V ≤ 2 * G.edgeSet.ncard ∧ 2 * G.edgeSet.ncard ≤ (q + 1) * (Nat.card V - 1) := by
  have := Fintype.ofFinite V
  classical
  refine ⟨?_, two_mul_ncard_edgeSet_le_of_edgePathMatrix_le h.le⟩
  have hdeg : ∀ u : V, q ≤ G.degree u := fun u ↦ by
    obtain ⟨v, hvu⟩ := exists_ne u
    have hq : edgePathMatrix G u v = q :=
      (edgePathMatrix_eq_smul_offDiagOnes_iff G q).mp h u v hvu.symm
    exact hq ▸ edgePathMatrix_le_degree G v
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges,
    Nat.card_eq_fintype_card]
  calc
    q * Fintype.card V = ∑ _u : V, q := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.mul_comm]
    _ ≤ ∑ u : V, G.degree u := Finset.sum_le_sum fun u _ ↦ hdeg u

/-- Rational two-sided edge bounds under `EP(G) = q(J - I)`:
`n * q / 2 ≤ |E(G)| ≤ (q + 1) * (n - 1) / 2`. -/
theorem ncard_edgeSet_bounds_of_edgePathMatrix_eq_rat {V : Type*} [Finite V] [Nontrivial V]
    [DecidableEq V] {G : SimpleGraph V} {q : ℕ} (h : edgePathMatrix G = q • offDiagOnes V) :
    (Nat.card V : ℚ) * q / 2 ≤ G.edgeSet.ncard ∧
      (G.edgeSet.ncard : ℚ) ≤ (q + 1 : ℚ) * ((Nat.card V : ℚ) - 1) / 2 := by
  obtain ⟨hlo, hhi⟩ := ncard_edgeSet_bounds_of_edgePathMatrix_eq h
  have h1 : 1 ≤ Nat.card V := Nat.card_pos_iff.mpr ⟨‹Nontrivial V›.to_nonempty, inferInstance⟩
  have hlo' : (q : ℚ) * (Nat.card V : ℚ) ≤ (2 : ℚ) * (G.edgeSet.ncard : ℚ) := by
    exact_mod_cast hlo
  have hhi' :
      (2 : ℚ) * (G.edgeSet.ncard : ℚ) ≤ ((q + 1 : ℕ) : ℚ) * ((Nat.card V - 1 : ℕ) : ℚ) := by
    exact_mod_cast hhi
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub h1, Nat.cast_one] at hhi'
  exact ⟨by linarith, by linarith⟩

end TwoSidedBounds

section SuperWheelBlocks

/-- **Graphs whose blocks are super `$q$-wheels`**: if `G` is a finite connected simple graph in
which every block induces a super `$q$-wheel`, then `2 * |E(G)| = (q + 1) * (n - 1)`. -/
theorem two_mul_ncard_edgeSet_eq_of_forall_isBlock_isSuperWheel {V : Type*} [Finite V]
    {G : SimpleGraph V} {q : ℕ} (hconn : G.Connected)
    (hblocks : ∀ B, G.IsBlock B → IsSuperWheel (G.induce B) q) :
    2 * G.edgeSet.ncard = (q + 1) * (Nat.card V - 1) := by
  rw [sum_block_ncard_edgeSet G, Finset.mul_sum]
  have hterm :
      ∀ B ∈ blockFinset G, 2 * (G.induce B).edgeSet.ncard = (q + 1) * (B.ncard - 1) := by
    intro B hB
    have hsw := hblocks B ((mem_blockFinset G B).mp hB)
    rw [hsw.two_mul_ncard_edgeSet, Nat.card_coe_set_eq]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_block_card_sub_one hconn]

/-- Rational edge count for graphs whose blocks are super `$q$-wheels`:
`|E(G)| = (q + 1) * (n - 1) / 2`. -/
theorem ncard_edgeSet_eq_of_forall_isBlock_isSuperWheel_rat {V : Type*} [Finite V]
    {G : SimpleGraph V} {q : ℕ} (hconn : G.Connected)
    (hblocks : ∀ B, G.IsBlock B → IsSuperWheel (G.induce B) q) :
    (G.edgeSet.ncard : ℚ) = (q + 1 : ℚ) * ((Nat.card V : ℚ) - 1) / 2 := by
  have heq := two_mul_ncard_edgeSet_eq_of_forall_isBlock_isSuperWheel hconn hblocks
  have h1 : 1 ≤ Nat.card V := Nat.card_pos_iff.mpr ⟨hconn.nonempty, inferInstance⟩
  have heq' :
      (2 : ℚ) * (G.edgeSet.ncard : ℚ) = ((q + 1 : ℕ) : ℚ) * ((Nat.card V - 1 : ℕ) : ℚ) := by
    exact_mod_cast heq
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub h1, Nat.cast_one] at heq'
  linarith

/-- Concrete `2`-block graph obtained by attaching a second `Q_4^3` (`K_4`) at the hub `none` of
`superWheel 3 {1, 2}`. -/
def twoSuperWheelFourGraph : SimpleGraph (Option (ZMod 3) ⊕ ZMod 3) :=
  SimpleGraph.attachGraph (superWheel 3 {1, 2}) none Set.univ (circulantGraphFin 3 {1, 2})

/-- Definitional expansion of `twoSuperWheelFourGraph`. -/
theorem twoSuperWheelFourGraph_def :
    twoSuperWheelFourGraph =
      SimpleGraph.attachGraph (superWheel 3 {1, 2}) none Set.univ
        (circulantGraphFin 3 {1, 2}) := rfl

private lemma superWheel_three_isSuperWheel : IsSuperWheel (superWheel 3 {1, 2}) 3 := by
  refine ⟨3, {1, 2}, by decide, ⟨by decide, by decide⟩, by decide, ?_, ?_, ⟨Iso.refl⟩⟩
  · simp [circulantParamL_def]
  · intro h; exact absurd h (by decide)

private def attachRight_superWheel_iso :
    (twoSuperWheelFourGraph.induce (attachRightSet (none : Option (ZMod 3)) (ZMod 3))) ≃g
      superWheel 3 {1, 2} := by
  let ψ : attachGraph (⊥ : SimpleGraph Unit) () (Set.univ : Set (ZMod 3))
      (circulantGraphFin 3 {1, 2}) ≃g superWheel 3 {1, 2} :=
    { toFun := Sum.elim (fun _ ↦ none) some
      invFun := fun o ↦ Option.elim o (Sum.inl ()) Sum.inr
      left_inv := by rintro (⟨⟩ | x) <;> rfl
      right_inv := by rintro (_ | x) <;> rfl
      map_rel_iff' := by
        rintro (⟨⟩ | x) (⟨⟩ | y) <;> simp [attachGraph_def, superWheel_adj] }
  exact (attachRightIso (superWheel 3 {1, 2}) none Set.univ
    (circulantGraphFin 3 {1, 2})).symm.trans ψ

/-- Positive multi-block witness: `twoSuperWheelFourGraph` is connected, has `2` blocks, every
block is a super `3`-wheel, has `12` edges, and satisfies `2 * |E| = (3 + 1) * (n - 1)`. -/
theorem twoSuperWheelFourGraph_witness :
    twoSuperWheelFourGraph.Connected ∧
      twoSuperWheelFourGraph.blockCount = 2 ∧
      (∀ B, twoSuperWheelFourGraph.IsBlock B → IsSuperWheel (twoSuperWheelFourGraph.induce B) 3) ∧
      twoSuperWheelFourGraph.edgeSet.ncard = 12 ∧
      2 * twoSuperWheelFourGraph.edgeSet.ncard =
        (3 + 1) * (Nat.card (Option (ZMod 3) ⊕ ZMod 3) - 1) := by
  have hSW : IsSuperWheel (superWheel 3 {1, 2}) 3 := superWheel_three_isSuperWheel
  obtain ⟨hKC0, hbc0⟩ := hSW.isKCactus_and_blockCount_eq_one
  have hconn0 : (superWheel 3 {1, 2}).Connected := hKC0.1
  have hR_iso := attachRight_superWheel_iso
  have hKconn : (twoSuperWheelFourGraph.induce
      (attachRightSet (none : Option (ZMod 3)) (ZMod 3))).Connected :=
    hR_iso.connected_iff.mpr (connected_superWheel 3 {1, 2})
  have hKcut : ∀ x, ¬(twoSuperWheelFourGraph.induce
      (attachRightSet (none : Option (ZMod 3)) (ZMod 3))).IsCutVertex x := fun x ↦ by
    rw [← hR_iso.isCutVertex_iff]
    exact not_isCutVertex_coneGraph (connected_circulantGraphFin_of_coprime
      (by decide : 2 ≤ 3) (by decide : Nat.Coprime 1 3) (by decide)) _
  have hconn : twoSuperWheelFourGraph.Connected :=
    connected_attachGraph hconn0 hKconn
  have hbc : twoSuperWheelFourGraph.blockCount = 2 := by
    rw [twoSuperWheelFourGraph_def, blockCount_attachGraph hconn0 hKconn hKcut, hbc0]
  have hblocks : ∀ B, twoSuperWheelFourGraph.IsBlock B →
      IsSuperWheel (twoSuperWheelFourGraph.induce B) 3 := by
    intro B hB
    rw [twoSuperWheelFourGraph_def, isBlock_attachGraph_iff hconn0 hKconn hKcut] at hB
    rcases hB with rfl | ⟨B₀, hB₀, rfl⟩
    · exact (IsSuperWheel.iso hR_iso 3).mpr hSW
    · have hUniv : B₀ = Set.univ := by
        have hB1 : (superWheel 3 {1, 2}).IsBlock Set.univ :=
          (isBlock_univ_iff_blockCount_eq_one hconn0).mp hbc0
        by_contra hne
        have hne_sub : B₀ ≠ Set.univ := hne
        obtain ⟨x, hx⟩ := hB₀.nonempty
        exact (not_isCutVertex_coneGraph
          (connected_circulantGraphFin_of_coprime (by decide : 2 ≤ 3)
            (by decide : Nat.Coprime 1 3) (by decide)) x)
          (hB₀.isCutVertex_of_ne hB1 hne_sub hx (Set.mem_univ x))
      subst hUniv
      have hL_iso : (superWheel 3 {1, 2}).induce Set.univ ≃g
          twoSuperWheelFourGraph.induce (Sum.inl '' (Set.univ : Set (Option (ZMod 3)))) :=
        attachGraphInlInduceIso (superWheel 3 {1, 2}) none Set.univ
          (circulantGraphFin 3 {1, 2}) Set.univ
      have hL_iso' : twoSuperWheelFourGraph.induce
          (Sum.inl '' (Set.univ : Set (Option (ZMod 3)))) ≃g superWheel 3 {1, 2} :=
        hL_iso.symm.trans (superWheel 3 {1, 2}).induceUnivIso
      exact (IsSuperWheel.iso hL_iso' 3).mpr hSW
  have hedge2 : 2 * twoSuperWheelFourGraph.edgeSet.ncard =
      (3 + 1) * (Nat.card (Option (ZMod 3) ⊕ ZMod 3) - 1) :=
    two_mul_ncard_edgeSet_eq_of_forall_isBlock_isSuperWheel hconn hblocks
  have hcard : Nat.card (Option (ZMod 3) ⊕ ZMod 3) = 7 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_option, ZMod.card]
  have hedge : twoSuperWheelFourGraph.edgeSet.ncard = 12 := by omega
  exact ⟨hconn, hbc, hblocks, hedge, hedge2⟩

end SuperWheelBlocks

end Papers.arxiv_2608_15992
