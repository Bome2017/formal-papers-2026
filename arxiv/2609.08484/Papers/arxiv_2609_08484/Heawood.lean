module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Jakovac, Michael S. Lang, "Sequence
   b-colorings in graphs", arXiv:2609.08484, https://arxiv.org/abs/2609.08484. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08484.Defs
public import PaperLib.Combinatorics.Configuration.LeviGraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Defs

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FinCases

/-!
# The Heawood Graph: Models, Symmetries, and Non-Realization of `(3, 1, 1, 1)`

Formalizes the two representations of the Heawood graph in Section 5 (`\label{p:Heawood}`,
Figure 1 `\label{f:Heawood}`), bridges them to PaperLib's canonical `(3, 6)`-cage
`Configuration.leviGraph (ZMod 7) Configuration.FanoCyclicLine`, establishes its structural and
symmetry properties (`3`-regular, connected, bipartite, girth `6`, diameter `3`,
vertex-transitive, `S_4` stabilizer fixing `0` and permuting `{3, 7, 9, 11}`), and proves the
paper's 3-case automorphism proof that the Heawood graph does not realize `(3, 1, 1, 1)`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2609_08484

/-! ### 1. `ZMod 14` Representation of the Heawood Graph -/

section ZMod14Model

/-- The `ZMod 14` representation of the Heawood graph: each even residue `i` is adjacent to
`i - 1`, `i + 1`, and `i + 5` modulo `14`. -/
@[expose] def heawoodZMod14 : SimpleGraph (ZMod 14) where
  Adj u v :=
    (u.val % 2 = 0 ∧ (v = u - 1 ∨ v = u + 1 ∨ v = u + 5)) ∨
      (v.val % 2 = 0 ∧ (u = v - 1 ∨ u = v + 1 ∨ u = v + 5))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ (by revert u h; decide)⟩

/-- Definitional unfolding of adjacency in `heawoodZMod14`. -/
lemma heawoodZMod14_adj_def (u v : ZMod 14) : heawoodZMod14.Adj u v =
    ((u.val % 2 = 0 ∧ (v = u - 1 ∨ v = u + 1 ∨ v = u + 5)) ∨
      (v.val % 2 = 0 ∧ (u = v - 1 ∨ u = v + 1 ∨ u = v + 5))) := by rfl

/-- Explicit adjacency characterization for `heawoodZMod14`. -/
@[simp, grind =] lemma heawoodZMod14_adj_iff {u v : ZMod 14} : heawoodZMod14.Adj u v ↔
    (u.val % 2 = 0 ∧ (v = u - 1 ∨ v = u + 1 ∨ v = u + 5)) ∨
      (v.val % 2 = 0 ∧ (u = v - 1 ∨ u = v + 1 ∨ u = v + 5)) := by rfl

/-- Decidable adjacency instance on `heawoodZMod14`. -/
instance instDecidableRelHeawoodZMod14Adj : DecidableRel heawoodZMod14.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.val % 2 = 0 ∧ (v = u - 1 ∨ v = u + 1 ∨ v = u + 5)) ∨
    (v.val % 2 = 0 ∧ (u = v - 1 ∨ u = v + 1 ∨ u = v + 5))))

/-- For an even vertex `u : ZMod 14`, its neighbors are `u - 1`, `u + 1`, and `u + 5`. -/
lemma heawoodZMod14_adj_of_even {u v : ZMod 14} (hu : u.val % 2 = 0) :
    heawoodZMod14.Adj u v ↔ v = u - 1 ∨ v = u + 1 ∨ v = u + 5 := by revert u v hu; decide

/-- Canonical parity `Bool`-coloring of `heawoodZMod14`. -/
@[expose] def heawoodZMod14Coloring : heawoodZMod14.Coloring Bool :=
  Coloring.mk (fun v ↦ decide (v.val % 2 = 0)) fun {u v} h ↦ by revert u v h; decide

/-- Definitional unfolding of `heawoodZMod14Coloring`. -/
lemma heawoodZMod14Coloring_def :
    (heawoodZMod14Coloring : ZMod 14 → Bool) = fun v ↦ decide (v.val % 2 = 0) := by rfl

/-- Evaluation of `heawoodZMod14Coloring` on a vertex `v : ZMod 14`. -/
@[simp, grind =] lemma heawoodZMod14Coloring_apply (v : ZMod 14) :
    heawoodZMod14Coloring v = decide (v.val % 2 = 0) := by rfl

end ZMod14Model

/-! ### 2. Subset/Partition Representation (`f:Heawood`) and Isomorphisms -/

section SubsetAndLeviModels

/-- Vertices of the `[4]`-subset/partition representation of the Heawood graph (Figure 1 right,
with `{1, 2, 3, 4}` indexed as `Fin 4`). -/
inductive HeawoodSubsetVertex : Type
  | full : HeawoodSubsetVertex
  | singleton (x : Fin 4) : HeawoodSubsetVertex
  | pair (s : {s : Finset (Fin 4) // s.card = 2}) : HeawoodSubsetVertex
  | partition (i : {i : Fin 4 // i ≠ 0}) : HeawoodSubsetVertex
  deriving DecidableEq

/-- The two `2`-element blocks `{0, i}` and `{0, i}ᶜ` of the partition designated by `i ≠ 0`. -/
@[expose] def partitionBlocks (i : {i : Fin 4 // i ≠ 0}) : Finset (Finset (Fin 4)) :=
  {{0, i.1}, ({0, i.1} : Finset (Fin 4))ᶜ}

/-- Definitional unfolding of `partitionBlocks`. -/
lemma partitionBlocks_def (i : {i : Fin 4 // i ≠ 0}) :
    partitionBlocks i = {{0, i.1}, ({0, i.1} : Finset (Fin 4))ᶜ} := by rfl

/-- Membership characterization for `partitionBlocks`. -/
@[simp, grind =] lemma mem_partitionBlocks_iff {i : {i : Fin 4 // i ≠ 0}} {s : Finset (Fin 4)} :
    s ∈ partitionBlocks i ↔ s = {0, i.1} ∨ s = ({0, i.1} : Finset (Fin 4))ᶜ := by
  simp [partitionBlocks_def]

/-- Inclusion-based Heawood graph on `HeawoodSubsetVertex`. -/
@[expose] def heawoodSubset : SimpleGraph HeawoodSubsetVertex where
  Adj u v := match u, v with
    | .full, .partition _ | .partition _, .full => True
    | .partition i, .pair s | .pair s, .partition i => s.1 ∈ partitionBlocks i
    | .pair s, .singleton x | .singleton x, .pair s => x ∈ s.1
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u ↦ by cases u <;> exact id⟩

/-- Decidable adjacency instance on `heawoodSubset`. -/
instance instDecidableRelHeawoodSubsetAdj : DecidableRel heawoodSubset.Adj
  | .full, .partition _ | .partition _, .full => isTrue trivial
  | .partition i, .pair s | .pair s, .partition i =>
      inferInstanceAs (Decidable (s.1 ∈ partitionBlocks i))
  | .pair s, .singleton x | .singleton x, .pair s => inferInstanceAs (Decidable (x ∈ s.1))
  | .full, .full | .full, .singleton _ | .full, .pair _ | .singleton _, .full
  | .singleton _, .singleton _ | .singleton _, .partition _ | .pair _, .full
  | .pair _, .pair _ | .partition _, .singleton _ | .partition _, .partition _ => isFalse id

/-- `full` is adjacent to every `partition i` in `heawoodSubset`. -/
@[simp] lemma heawoodSubset_adj_full_partition (i : {i : Fin 4 // i ≠ 0}) :
    heawoodSubset.Adj .full (.partition i) := trivial

/-- `partition i` is adjacent to `pair s` iff `s` is a block of `partitionBlocks i`. -/
@[simp, grind =] lemma heawoodSubset_adj_partition_pair (i : {i : Fin 4 // i ≠ 0})
    (s : {s : Finset (Fin 4) // s.card = 2}) :
    heawoodSubset.Adj (.partition i) (.pair s) ↔ s.1 ∈ partitionBlocks i := by rfl

/-- `pair s` is adjacent to `singleton x` iff `x ∈ s`. -/
@[simp, grind =] lemma heawoodSubset_adj_pair_singleton
    (s : {s : Finset (Fin 4) // s.card = 2}) (x : Fin 4) :
    heawoodSubset.Adj (.pair s) (.singleton x) ↔ x ∈ s.1 := by rfl

/-- Explicit graph isomorphism between `heawoodZMod14` and `heawoodSubset`, matching Figure 1
with `{1, 2, 3, 4}` indexed as `0, 1, 2, 3 : Fin 4`. -/
@[expose] def heawoodZMod14IsoSubset : heawoodZMod14 ≃g heawoodSubset where
  toFun v := match v.val with
    | 0 => .full | 1 => .partition ⟨3, by decide⟩ | 2 => .pair ⟨{1, 2}, by decide⟩
    | 3 => .singleton 2 | 4 => .pair ⟨{2, 3}, by decide⟩ | 5 => .partition ⟨1, by decide⟩
    | 6 => .pair ⟨{0, 1}, by decide⟩ | 7 => .singleton 1 | 8 => .pair ⟨{1, 3}, by decide⟩
    | 9 => .singleton 3 | 10 => .pair ⟨{0, 3}, by decide⟩ | 11 => .singleton 0
    | 12 => .pair ⟨{0, 2}, by decide⟩ | _ => .partition ⟨2, by decide⟩
  invFun
    | .full => 0 | .singleton 0 => 11 | .singleton 1 => 7 | .singleton 2 => 3 | .singleton 3 => 9
    | .partition i => if i.1 = 1 then 5 else if i.1 = 2 then 13 else 1
    | .pair s => if 0 ∈ s.1 then (if 1 ∈ s.1 then 6 else if 2 ∈ s.1 then 12 else 10)
        else (if 1 ∉ s.1 then 4 else if 2 ∈ s.1 then 2 else 8)
  left_inv v := by revert v; decide
  right_inv v := by
    rcases v with _ | x | ⟨s, hs⟩ | ⟨i, hi⟩ <;>
      first | rfl | (fin_cases x <;> rfl) | (revert s hs; decide) | (revert i hi; decide)
  map_rel_iff' {u v} := by revert u v; decide

/-- Evaluation of `heawoodZMod14IsoSubset` on vertex `0`. -/
@[simp, grind =] lemma heawoodZMod14IsoSubset_zero : heawoodZMod14IsoSubset 0 = .full := by rfl

/-- Evaluation of `heawoodZMod14IsoSubset.symm` on `.full`. -/
@[simp, grind =] lemma heawoodZMod14IsoSubset_symm_full :
    heawoodZMod14IsoSubset.symm .full = 0 := by rfl

/-- Evaluation of `heawoodZMod14IsoSubset` on singletons `{3, 7, 9, 11}`. -/
@[simp] lemma heawoodZMod14IsoSubset_singletons :
    heawoodZMod14IsoSubset 11 = .singleton 0 ∧ heawoodZMod14IsoSubset 7 = .singleton 1 ∧
      heawoodZMod14IsoSubset 3 = .singleton 2 ∧ heawoodZMod14IsoSubset 9 = .singleton 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `Fintype` instance on `HeawoodSubsetVertex`, via `heawoodZMod14IsoSubset`. -/
instance instFintypeHeawoodSubsetVertex : Fintype HeawoodSubsetVertex :=
  Fintype.ofEquiv (ZMod 14) heawoodZMod14IsoSubset.toEquiv

/-- `HeawoodSubsetVertex` has `14` vertices. -/
@[simp] lemma fintypeCard_heawoodSubsetVertex : Fintype.card HeawoodSubsetVertex = 14 := by
  rw [Fintype.card_congr heawoodZMod14IsoSubset.symm.toEquiv, ZMod.card]

/-- Explicit graph isomorphism from `heawoodZMod14` to PaperLib's canonical Heawood graph
`Configuration.leviGraph (ZMod 7) Configuration.FanoCyclicLine`. -/
@[expose] def heawoodZMod14IsoLevi :
    heawoodZMod14 ≃g Configuration.leviGraph (ZMod 7) Configuration.FanoCyclicLine where
  toFun v := if v.val % 2 = 0 then Sum.inl ((3 * (v.val / 2) : ℕ) : ZMod 7)
    else Sum.inr ⟨((3 * (v.val / 2) : ℕ) : ZMod 7)⟩
  invFun
    | Sum.inl p => ((2 * (5 * p).val : ℕ) : ZMod 14)
    | Sum.inr l => ((2 * (5 * l.shift).val + 1 : ℕ) : ZMod 14)
  left_inv v := by revert v; decide
  right_inv x := by rcases x with p | ⟨s⟩ <;> [revert p; revert s] <;> decide
  map_rel_iff' {u v} := by revert u v; decide

end SubsetAndLeviModels

/-! ### 3. Structural Properties (`L498–501`) and Automorphisms -/

section StructuralAndAutomorphisms

private lemma iso_ediam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : G.ediam = H.ediam := by
  simp only [SimpleGraph.ediam_eq_iSup_iSup_edist]
  exact le_antisymm (iSup₂_le fun u v ↦ f.edist_eq u v ▸ SimpleGraph.edist_le_ediam)
    (iSup₂_le <| f.surjective.forall₂.mpr fun u v ↦ f.edist_eq u v ▸ SimpleGraph.edist_le_ediam)

private lemma iso_isRegularOfDegree_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (f : G ≃g H) {k : ℕ} :
    G.IsRegularOfDegree k ↔ H.IsRegularOfDegree k := by
  simp only [SimpleGraph.IsRegularOfDegree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact ⟨fun h w ↦ let ⟨v, hv⟩ := f.surjective w;
      hv ▸ (Fintype.card_congr (f.mapNeighborSet v)).symm.trans (h v),
    fun h v ↦ (Fintype.card_congr (f.mapNeighborSet v)).trans (h (f v))⟩

/-- `heawoodZMod14` is `3`-regular. -/
theorem heawoodZMod14_isRegularOfDegree_three : heawoodZMod14.IsRegularOfDegree 3 :=
  (iso_isRegularOfDegree_iff heawoodZMod14IsoLevi).mpr
    Configuration.heawoodGraph_isRegular_and_mooreBound.1

/-- `heawoodZMod14` is connected. -/
theorem heawoodZMod14_connected : heawoodZMod14.Connected :=
  heawoodZMod14IsoLevi.connected_iff.mpr Configuration.heawoodGraph_isRegular_and_mooreBound.2.1

/-- `heawoodZMod14` is bipartite. -/
theorem heawoodZMod14_isBipartite : heawoodZMod14.IsBipartite := heawoodZMod14Coloring.colorable

/-- `heawoodZMod14` has extended girth `6`. -/
theorem heawoodZMod14_egirth : heawoodZMod14.egirth = 6 :=
  heawoodZMod14IsoLevi.egirth_eq.trans Configuration.heawoodGraph_isRegular_and_mooreBound.2.2.1

/-- `heawoodZMod14` has `ℕ`-valued girth `6`. -/
theorem heawoodZMod14_girth : heawoodZMod14.girth = 6 := by rw [girth, heawoodZMod14_egirth]; rfl

/-- `heawoodZMod14` has extended diameter `3`. -/
theorem heawoodZMod14_ediam : heawoodZMod14.ediam = 3 :=
  (iso_ediam_eq heawoodZMod14IsoLevi).trans
    Configuration.heawoodGraph_isRegular_and_mooreBound.2.2.2.1

/-- `heawoodZMod14` has `ℕ`-valued diameter `3`. -/
theorem heawoodZMod14_diam : heawoodZMod14.diam = 3 := by rw [diam, heawoodZMod14_ediam]; rfl

/-- Parity-preserving cyclic translation automorphism `x ↦ x + 2k` of `heawoodZMod14`. -/
@[expose] def heawoodShift (k : ZMod 7) : heawoodZMod14 ≃g heawoodZMod14 where
  toFun x := x + (2 * k.val : ℕ); invFun x := x - (2 * k.val : ℕ)
  left_inv x := add_sub_cancel_right x _; right_inv x := sub_add_cancel x _
  map_rel_iff' {u v} := by revert k u v; decide

/-- Evaluation of `heawoodShift k` on `x : ZMod 14`. -/
@[simp, grind =] lemma heawoodShift_apply (k : ZMod 7) (x : ZMod 14) :
    heawoodShift k x = x + (2 * k.val : ℕ) := by rfl

/-- Parity-reversing involution `x ↦ 1 - x` of `heawoodZMod14`. -/
@[expose] def heawoodFlip : heawoodZMod14 ≃g heawoodZMod14 where
  toFun x := 1 - x; invFun x := 1 - x
  left_inv x := sub_sub_cancel 1 x; right_inv x := sub_sub_cancel 1 x
  map_rel_iff' {u v} := by revert u v; decide

/-- Evaluation of `heawoodFlip` on `x : ZMod 14`. -/
@[simp, grind =] lemma heawoodFlip_apply (x : ZMod 14) : heawoodFlip x = 1 - x := by rfl

/-- `heawoodZMod14` is vertex-transitive. -/
theorem heawoodZMod14_vertexTransitive :
    ∀ u v : ZMod 14, ∃ σ : heawoodZMod14 ≃g heawoodZMod14, σ u = v := fun u v ↦ by
  have hex : ∀ a b : ZMod 14, a.val % 2 = b.val % 2 → ∃ k : ZMod 7, a + (2 * k.val : ℕ) = b := by
    decide
  by_cases hp : u.val % 2 = v.val % 2
  · obtain ⟨k, hk⟩ := hex u v hp; exact ⟨heawoodShift k, hk⟩
  · obtain ⟨k, hk⟩ := hex (1 - u) v (by revert u v hp; decide)
    exact ⟨heawoodFlip.trans (heawoodShift k), hk⟩

private def partnerOfZeroFun (s : Finset (Fin 4)) : Fin 4 :=
  if (0 : Fin 4) ∈ s then (if 1 ∈ s then 1 else if 2 ∈ s then 2 else 3)
  else (if 1 ∉ s then 1 else if 2 ∉ s then 2 else 3)

private lemma partnerOfZeroFun_ne_zero (s : Finset (Fin 4)) : partnerOfZeroFun s ≠ 0 := by
  simp only [partnerOfZeroFun]; split_ifs <;> decide

private lemma mem_partitionBlocks_iff_partnerOfZeroFun (s : {s : Finset (Fin 4) // s.card = 2})
    (i : {i : Fin 4 // i ≠ 0}) : s.1 ∈ partitionBlocks i ↔ partnerOfZeroFun s.1 = i.1 := by
  rcases s with ⟨s, hs⟩; rcases i with ⟨i, hi⟩; revert s hs i hi; decide

private lemma partnerOfZeroFun_pair_zero {i : Fin 4} (hi : i ≠ 0) :
    partnerOfZeroFun {0, i} = i := by revert i hi; decide

private lemma partnerOfZeroFun_compl (s : Finset (Fin 4)) :
    partnerOfZeroFun sᶜ = partnerOfZeroFun s := by revert s; decide

private lemma partnerOfZeroFun_eq_iff (u v : Finset (Fin 4)) (hu : u.card = 2) (hv : v.card = 2) :
    partnerOfZeroFun u = partnerOfZeroFun v ↔ u = v ∨ u = vᶜ := by revert u hu v hv; decide

private lemma map_compl_perm (π : Equiv.Perm (Fin 4)) (s : Finset (Fin 4)) :
    sᶜ.map π.toEmbedding = (s.map π.toEmbedding)ᶜ := by ext x; simp

private lemma map_perm_mul (π₁ π₂ : Equiv.Perm (Fin 4)) (s : Finset (Fin 4)) :
    (s.map π₂.toEmbedding).map π₁.toEmbedding = s.map (π₁ * π₂).toEmbedding := by
  rw [Finset.map_map]; rfl

private def permPartition (π : Equiv.Perm (Fin 4)) (i : {i : Fin 4 // i ≠ 0}) :
    {i : Fin 4 // i ≠ 0} :=
  ⟨partnerOfZeroFun (({0, i.1} : Finset (Fin 4)).map π.toEmbedding), partnerOfZeroFun_ne_zero _⟩

private lemma mem_partitionBlocks_perm (π : Equiv.Perm (Fin 4))
    (s : {s : Finset (Fin 4) // s.card = 2}) (i : {i : Fin 4 // i ≠ 0}) :
    s.1.map π.toEmbedding ∈ partitionBlocks (permPartition π i) ↔ s.1 ∈ partitionBlocks i := by
  rw [mem_partitionBlocks_iff_partnerOfZeroFun ⟨s.1.map π.toEmbedding, by simp [s.2]⟩,
    mem_partitionBlocks_iff_partnerOfZeroFun]
  dsimp [permPartition]
  rw [partnerOfZeroFun_eq_iff _ _ (by simp [s.2])
      (by rw [Finset.card_map, Finset.card_pair i.2.symm]),
    ← map_compl_perm π {0, i.1}, Finset.map_inj, Finset.map_inj,
    ← partnerOfZeroFun_eq_iff s.1 {0, i.1} s.2 (Finset.card_pair i.2.symm),
    partnerOfZeroFun_pair_zero i.2]

private lemma permPartition_mul (π₁ π₂ : Equiv.Perm (Fin 4)) (i : {i : Fin 4 // i ≠ 0}) :
    permPartition π₁ (permPartition π₂ i) = permPartition (π₁ * π₂) i := by
  ext; set j := permPartition π₂ i
  rcases (partnerOfZeroFun_eq_iff _ _ (Finset.card_pair j.2.symm)
      (by rw [Finset.card_map, Finset.card_pair i.2.symm])).mp
      (partnerOfZeroFun_pair_zero j.2) with h | h <;>
    simp only [permPartition, h, map_compl_perm, partnerOfZeroFun_compl, map_perm_mul]

private def subsetPermFun (π : Equiv.Perm (Fin 4)) : HeawoodSubsetVertex → HeawoodSubsetVertex
  | .full => .full | .singleton x => .singleton (π x)
  | .pair s => .pair ⟨s.1.map π.toEmbedding, by simp [s.2]⟩
  | .partition i => .partition (permPartition π i)

private lemma subsetPermFun_mul (π₁ π₂ : Equiv.Perm (Fin 4)) (v : HeawoodSubsetVertex) :
    subsetPermFun π₁ (subsetPermFun π₂ v) = subsetPermFun (π₁ * π₂) v := by
  rcases v with _ | x | s | i <;> [rfl; rfl;
    exact congrArg HeawoodSubsetVertex.pair (Subtype.ext (map_perm_mul π₁ π₂ s.1));
    exact congrArg HeawoodSubsetVertex.partition (permPartition_mul π₁ π₂ i)]

private lemma subsetPermFun_one (v : HeawoodSubsetVertex) : subsetPermFun 1 v = v := by
  rcases v with _ | x | s | i <;> [rfl; rfl; simp [subsetPermFun, Equiv.Perm.one_def];
    simp [subsetPermFun, permPartition, Equiv.Perm.one_def, partnerOfZeroFun_pair_zero i.2]]

/-- `S_4` automorphism action on `heawoodSubset` induced by permuting `Fin 4`. -/
def heawoodSubsetPerm (π : Equiv.Perm (Fin 4)) : heawoodSubset ≃g heawoodSubset where
  toFun := subsetPermFun π; invFun := subsetPermFun π⁻¹
  left_inv v := by rw [subsetPermFun_mul, inv_mul_cancel, subsetPermFun_one]
  right_inv v := by rw [subsetPermFun_mul, mul_inv_cancel, subsetPermFun_one]
  map_rel_iff' {u v} := by
    rcases u with _ | x | s | i <;> rcases v with _ | y | t | j <;> first
      | exact Iff.rfl | exact mem_partitionBlocks_perm π _ _
      | (change _ ∈ Finset.map _ _ ↔ _; simp only [Finset.mem_map, Equiv.coe_toEmbedding,
          EmbeddingLike.apply_eq_iff_eq, exists_eq_right]; rfl)

/-- Action of `heawoodSubsetPerm π` on `.full`. -/
@[simp, grind =] lemma heawoodSubsetPerm_full (π : Equiv.Perm (Fin 4)) :
    heawoodSubsetPerm π .full = .full := by rfl

/-- Action of `heawoodSubsetPerm π` on `.singleton x`. -/
@[simp, grind =] lemma heawoodSubsetPerm_singleton (π : Equiv.Perm (Fin 4)) (x : Fin 4) :
    heawoodSubsetPerm π (.singleton x) = .singleton (π x) := by rfl

/-- Action of `heawoodSubsetPerm π` on `.pair s`. -/
@[simp, grind =] lemma heawoodSubsetPerm_pair (π : Equiv.Perm (Fin 4))
    (s : {s : Finset (Fin 4) // s.card = 2}) :
    heawoodSubsetPerm π (.pair s) = .pair ⟨s.1.map π.toEmbedding, by simp [s.2]⟩ := by rfl

/-- `S_4` point-stabilizer automorphisms of `heawoodZMod14` fixing `0` (`[4]`) and permuting
`{3, 7, 9, 11}`. -/
def heawoodZMod14Stab0 (π : Equiv.Perm (Fin 4)) : heawoodZMod14 ≃g heawoodZMod14 :=
  (heawoodZMod14IsoSubset.trans (heawoodSubsetPerm π)).trans heawoodZMod14IsoSubset.symm

/-- Every `heawoodZMod14Stab0 π` fixes vertex `0`. -/
@[simp, grind =] lemma heawoodZMod14Stab0_zero (π : Equiv.Perm (Fin 4)) :
    heawoodZMod14Stab0 π 0 = 0 := by simp [heawoodZMod14Stab0]

private def singletonToZMod14 : Fin 4 → ZMod 14 | 0 => 11 | 1 => 7 | 2 => 3 | 3 => 9

private def singletonEquiv : Fin 4 ≃ ({3, 7, 9, 11} : Finset (ZMod 14)) where
  toFun i := ⟨singletonToZMod14 i, by fin_cases i <;> decide⟩
  invFun x := match x.1.val with | 11 => 0 | 7 => 1 | 3 => 2 | 9 => 3 | _ => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun ⟨x, hx⟩ ↦ by revert x hx; decide

private lemma heawoodZMod14Stab0_singleton (π : Equiv.Perm (Fin 4)) (x : Fin 4) :
    heawoodZMod14Stab0 π (singletonToZMod14 x) = singletonToZMod14 (π x) := by
  have hs : ∀ i : Fin 4, heawoodZMod14IsoSubset (singletonToZMod14 i) = .singleton i :=
    fun i ↦ by fin_cases i <;> rfl
  simp only [heawoodZMod14Stab0, RelIso.trans_apply, hs, heawoodSubsetPerm_singleton]
  rw [← hs (π x), RelIso.symm_apply_apply]

/-- Arbitrary `S_4` permutation of `{3, 7, 9, 11}` can be realized by an automorphism of
`heawoodZMod14` fixing `0`. -/
theorem heawoodZMod14_stab0_perm_dist3 (π : Equiv.Perm ({3, 7, 9, 11} : Finset (ZMod 14))) :
    ∃ σ : heawoodZMod14 ≃g heawoodZMod14,
      σ 0 = 0 ∧ ∀ x : ({3, 7, 9, 11} : Finset (ZMod 14)), σ x.1 = (π x).1 := by
  let π' : Equiv.Perm (Fin 4) := (singletonEquiv.trans π).trans singletonEquiv.symm
  refine ⟨heawoodZMod14Stab0 π', heawoodZMod14Stab0_zero π', fun x ↦ ?_⟩
  have hx : singletonToZMod14 (singletonEquiv.symm x) = x.1 :=
    congrArg Subtype.val (singletonEquiv.apply_symm_apply x)
  rw [← hx, heawoodZMod14Stab0_singleton]
  exact congrArg Subtype.val (by simp [π'] : singletonEquiv (π' (singletonEquiv.symm x)) = π x)

end StructuralAndAutomorphisms

/-! ### 4. Proposition `p:Heawood` (`L490–573`): Non-Realization of `(3, 1, 1, 1)` -/

section PropositionHeawood

private lemma heawood_same_parity_iff (x y : ZMod 14) : (x.val % 2 = y.val % 2) ↔
    x = y ∨ ∃ z : ZMod 14, heawoodZMod14.Adj x z ∧ heawoodZMod14.Adj z y := by revert x y; decide

private lemma iso_preserves_parity (σ : heawoodZMod14 ≃g heawoodZMod14) (x y : ZMod 14) :
    (σ x).val % 2 = (σ y).val % 2 ↔ x.val % 2 = y.val % 2 := by
  simp only [heawood_same_parity_iff]
  exact ⟨by rintro (h | ⟨z, hx, hy⟩); exacts [Or.inl (σ.injective h),
      Or.inr ⟨σ.symm z, by simpa using σ.symm.map_adj_iff.mpr hx,
        by simpa using σ.symm.map_adj_iff.mpr hy⟩],
    by rintro (h | ⟨z, hx, hy⟩); exacts [Or.inl (congrArg σ h),
      Or.inr ⟨σ z, σ.map_adj_iff.mpr hx, σ.map_adj_iff.mpr hy⟩]⟩

private def permTo123 (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.Perm (Fin 4) where
  toFun x := if x = a then 1 else if x = b then 2 else if x = c then 3 else 0
  invFun | 1 => a | 2 => b | 3 => c | 0 => 2 - a - b - c
  left_inv x := by revert a b c hab hac hbc x; decide
  right_inv x := by revert a b c hab hac hbc x; decide

private lemma permTo123_maps (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b} : Finset (Fin 4)).map (permTo123 a b c hab hac hbc).toEmbedding = {1, 2} ∧
      ({b, c} : Finset (Fin 4)).map (permTo123 a b c hab hac hbc).toEmbedding = {2, 3} := by
  revert a b c hab hac hbc; decide

private lemma permTo123_fix0 (a b : Fin 4) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) :
    ∃ e : Equiv.Perm (Fin 4), e 0 = 0 ∧ e a = 1 ∧ e b = 2 := by
  have hac : a ≠ 2 - a - b := by revert a b ha0 hb0 hab; decide
  have hbc : b ≠ 2 - a - b := by revert a b ha0 hb0 hab; decide
  exact ⟨permTo123 a b (2 - a - b) hab hac hbc, by revert a b ha0 hb0 hab hac hbc; decide⟩

private lemma fin4_pairs_of_ne_not_compl (u v : Finset (Fin 4)) (hu : u.card = 2)
    (hv : v.card = 2) (hne : u ≠ v) (hnc : v ≠ uᶜ) :
    ∃ a b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ u = {a, b} ∧ v = {b, c} := by
  revert u hu v hv hne hnc; decide

private lemma stab0_map_pair_two_four {x y : ZMod 14}
    (hx : x ∈ ({2, 4, 6, 8, 10, 12} : Finset (ZMod 14)))
    (hy : y ∈ ({2, 4, 6, 8, 10, 12} : Finset (ZMod 14))) (hne : x ≠ y)
    (hnc : ¬ ∃ w : ZMod 14,
      heawoodZMod14.Adj 0 w ∧ heawoodZMod14.Adj x w ∧ heawoodZMod14.Adj y w) :
    ∃ π : Equiv.Perm (Fin 4), heawoodZMod14Stab0 π x = 2 ∧ heawoodZMod14Stab0 π y = 4 := by
  have hpair : ∀ a : ZMod 14, a ∈ ({2, 4, 6, 8, 10, 12} : Finset (ZMod 14)) →
      ∃ s : {s : Finset (Fin 4) // s.card = 2}, heawoodZMod14IsoSubset a = .pair s := by decide
  obtain ⟨s₁, hs₁⟩ := hpair x hx; obtain ⟨s₂, hs₂⟩ := hpair y hy
  have hs_ne : s₁.1 ≠ s₂.1 := fun heq ↦
    hne (heawoodZMod14IsoSubset.injective (by rw [hs₁, hs₂, Subtype.ext heq]))
  have hnot_compl : s₂.1 ≠ s₁.1ᶜ := fun hcomp ↦ by
    let p : {i : Fin 4 // i ≠ 0} := ⟨partnerOfZeroFun s₁.1, partnerOfZeroFun_ne_zero s₁.1⟩
    let w := heawoodZMod14IsoSubset.symm (.partition p)
    have hw := heawoodZMod14IsoSubset.apply_symm_apply (.partition p)
    refine hnc ⟨w,
      by rw [← heawoodZMod14IsoSubset.map_adj_iff, hw, heawoodZMod14IsoSubset_zero]; trivial,
      by rw [← heawoodZMod14IsoSubset.map_adj_iff, hw, hs₁]
         exact (mem_partitionBlocks_iff_partnerOfZeroFun s₁ p).mpr rfl,
      by rw [← heawoodZMod14IsoSubset.map_adj_iff, hw, hs₂]
         exact (mem_partitionBlocks_iff_partnerOfZeroFun s₂ p).mpr
           (by rw [hcomp, partnerOfZeroFun_compl])⟩
  obtain ⟨a, b, c, hab, hac, hbc, hs1_eq, hs2_eq⟩ :=
    fin4_pairs_of_ne_not_compl s₁.1 s₂.1 s₁.2 s₂.2 hs_ne hnot_compl
  refine ⟨permTo123 a b c hab hac hbc, ?_, ?_⟩
  · simp only [heawoodZMod14Stab0, RelIso.trans_apply, hs₁, heawoodSubsetPerm_pair]
    exact congrArg (fun t ↦ heawoodZMod14IsoSubset.symm (.pair t))
      (Subtype.ext ((congrArg _ hs1_eq).trans (permTo123_maps a b c hab hac hbc).1) :
        (⟨s₁.1.map _, _⟩ : {s : Finset (Fin 4) // s.card = 2}) = ⟨{1, 2}, by decide⟩)
  · simp only [heawoodZMod14Stab0, RelIso.trans_apply, hs₂, heawoodSubsetPerm_pair]
    exact congrArg (fun t ↦ heawoodZMod14IsoSubset.symm (.pair t))
      (Subtype.ext ((congrArg _ hs2_eq).trans (permTo123_maps a b c hab hac hbc).2) :
        (⟨s₂.1.map _, _⟩ : {s : Finset (Fin 4) // s.card = 2}) = ⟨{2, 3}, by decide⟩)

private lemma stab0_map_odd_pair {x y : ZMod 14}
    (hx : x ∈ ({3, 7, 9, 11} : Finset (ZMod 14)))
    (hy : y ∈ ({3, 7, 9, 11} : Finset (ZMod 14))) (hne : x ≠ y) :
    ∃ σ : heawoodZMod14 ≃g heawoodZMod14, σ 0 = 0 ∧ σ x = 3 ∧ σ y = 7 := by
  let ix := singletonEquiv.symm ⟨x, hx⟩; let iy := singletonEquiv.symm ⟨y, hy⟩
  have hne' : ix ≠ iy := singletonEquiv.symm.injective.ne fun h ↦ hne (congrArg Subtype.val h)
  let π := (Equiv.swap ix 2).trans (Equiv.swap (Equiv.swap ix 2 iy) 1)
  have h1 : Equiv.swap ix 2 iy ≠ 2 := fun h ↦
    hne' ((Equiv.swap ix 2).injective (h.trans (Equiv.swap_apply_left ix 2).symm)).symm
  have hπx : π ix = 2 := by
    dsimp [π]; rw [Equiv.swap_apply_left]; exact Equiv.swap_apply_of_ne_of_ne h1.symm (by decide)
  have hxy : singletonToZMod14 ix = x ∧ singletonToZMod14 iy = y :=
    ⟨congrArg Subtype.val (singletonEquiv.apply_symm_apply _),
      congrArg Subtype.val (singletonEquiv.apply_symm_apply _)⟩
  refine ⟨heawoodZMod14Stab0 π, heawoodZMod14Stab0_zero π, ?_, ?_⟩
  · rw [← hxy.1, heawoodZMod14Stab0_singleton, hπx]; rfl
  · rw [← hxy.2, heawoodZMod14Stab0_singleton]
    exact congrArg singletonToZMod14 (Equiv.swap_apply_left _ _)

/-- Three-case orbit classification (`L527–533`): any three pairwise distinct, pairwise
nonadjacent vertices of `heawoodZMod14` can be moved by an automorphism to `{1, 5, 13}`,
`{0, 2, 4}`, or `{0, 3, 7}`. -/
theorem heawoodZMod14_triple_orbit {u₁ u₂ u₃ : ZMod 14}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (ha12 : ¬ heawoodZMod14.Adj u₁ u₂) (ha13 : ¬ heawoodZMod14.Adj u₁ u₃)
    (ha23 : ¬ heawoodZMod14.Adj u₂ u₃) :
    ∃ σ : heawoodZMod14 ≃g heawoodZMod14,
      ({σ u₁, σ u₂, σ u₃} : Finset (ZMod 14)) = {1, 5, 13} ∨
      ({σ u₁, σ u₂, σ u₃} : Finset (ZMod 14)) = {0, 2, 4} ∨
      ({σ u₁, σ u₂, σ u₃} : Finset (ZMod 14)) = {0, 3, 7} := by
  by_cases hpar : u₁.val % 2 = u₂.val % 2 ∧ u₁.val % 2 = u₃.val % 2
  · by_cases hcom : ∃ w : ZMod 14,
        heawoodZMod14.Adj w u₁ ∧ heawoodZMod14.Adj w u₂ ∧ heawoodZMod14.Adj w u₃
    · obtain ⟨w, hw1, hw2, hw3⟩ := hcom
      obtain ⟨σ, hσw⟩ := heawoodZMod14_vertexTransitive w 0
      refine ⟨σ, Or.inl (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) (by
        rw [show ({1, 5, 13} : Finset (ZMod 14)).card = 3 by decide,
          Finset.card_insert_of_notMem (by simp [σ.injective.ne h12, σ.injective.ne h13]),
          Finset.card_pair (σ.injective.ne h23)]))⟩
      rcases (by simpa using hz : z = _ ∨ z = _ ∨ z = _) with rfl | rfl | rfl <;>
        exact (by decide : ∀ x : ZMod 14, heawoodZMod14.Adj 0 x →
          x ∈ ({1, 5, 13} : Finset (ZMod 14))) _ (by rwa [← hσw, σ.map_adj_iff])
    · obtain ⟨σ₁, hσ1⟩ := heawoodZMod14_vertexTransitive u₁ 0
      have heven : ∀ {x : ZMod 14}, u₁ ≠ x → u₁.val % 2 = x.val % 2 →
          σ₁ x ∈ ({2, 4, 6, 8, 10, 12} : Finset (ZMod 14)) := fun hne hp ↦
        (by decide : ∀ y : ZMod 14, y.val % 2 = 0 → y ≠ 0 →
            y ∈ ({2, 4, 6, 8, 10, 12} : Finset (ZMod 14))) _
          (((iso_preserves_parity σ₁ u₁ _).mpr hp).symm.trans (by rw [hσ1]; rfl))
          (hσ1 ▸ σ₁.injective.ne hne.symm)
      have hnc' : ¬ ∃ w : ZMod 14, heawoodZMod14.Adj 0 w ∧
          heawoodZMod14.Adj (σ₁ u₂) w ∧ heawoodZMod14.Adj (σ₁ u₃) w :=
        fun ⟨w, h0, h2, h3⟩ ↦ hcom ⟨σ₁.symm w,
          (σ₁.symm_apply_eq.mpr hσ1.symm) ▸ σ₁.symm.map_adj_iff.mpr h0.symm,
          by simpa using σ₁.symm.map_adj_iff.mpr h2.symm,
          by simpa using σ₁.symm.map_adj_iff.mpr h3.symm⟩
      obtain ⟨π, hπ2, hπ3⟩ :=
        stab0_map_pair_two_four (heven h12 hpar.1) (heven h13 hpar.2) (σ₁.injective.ne h23) hnc'
      exact ⟨σ₁.trans (heawoodZMod14Stab0 π), Or.inr (Or.inl (by simp [hσ1, hπ2, hπ3]))⟩
  · obtain ⟨a, b, c, hset, hnab, hnac, hbc, haab, haac⟩ :
        ∃ a b c : ZMod 14, ({a, b, c} : Finset (ZMod 14)) = {u₁, u₂, u₃} ∧
          a.val % 2 ≠ b.val % 2 ∧ a.val % 2 ≠ c.val % 2 ∧ b ≠ c ∧
          ¬ heawoodZMod14.Adj a b ∧ ¬ heawoodZMod14.Adj a c := by
      by_cases h12p : u₁.val % 2 = u₂.val % 2
      · exact ⟨u₃, u₁, u₂, by ext z; simp; tauto, fun h ↦ hpar ⟨h12p, h.symm⟩,
          fun h ↦ hpar ⟨h12p, h12p.trans h.symm⟩, h12, fun h ↦ ha13 h.symm, fun h ↦ ha23 h.symm⟩
      · by_cases h13p : u₁.val % 2 = u₃.val % 2
        · exact ⟨u₂, u₁, u₃, by ext z; simp; tauto, fun h ↦ h12p h.symm,
            fun h ↦ h12p (h13p.trans h.symm), h13, fun h ↦ ha12 h.symm, ha23⟩
        · exact ⟨u₁, u₂, u₃, rfl, h12p, h13p, h23, ha12, ha13⟩
    obtain ⟨σ₁, hσa⟩ := heawoodZMod14_vertexTransitive a 0
    have hdist3 : ∀ {x : ZMod 14}, a.val % 2 ≠ x.val % 2 → ¬ heawoodZMod14.Adj a x →
        σ₁ x ∈ ({3, 7, 9, 11} : Finset (ZMod 14)) := fun hnp haax ↦
      (by decide : ∀ y : ZMod 14, y.val % 2 ≠ 0 → ¬ heawoodZMod14.Adj 0 y →
          y ∈ ({3, 7, 9, 11} : Finset (ZMod 14))) _
        (fun h0 ↦ hnp ((iso_preserves_parity σ₁ a _).mp (by rw [hσa, h0]; decide)))
        (fun h ↦ haax (σ₁.map_adj_iff.mp (hσa.symm ▸ h)))
    obtain ⟨σ₂, hσ20, hσ2b, hσ2c⟩ :=
      stab0_map_odd_pair (hdist3 hnab haab) (hdist3 hnac haac) (σ₁.injective.ne hbc)
    refine ⟨σ₁.trans σ₂, Or.inr (Or.inr ?_)⟩
    simpa [Finset.image_insert, Finset.image_singleton, hσa, hσ20, hσ2b, hσ2c]
      using congrArg (Finset.image (σ₁.trans σ₂)) hset.symm

private lemma zmod14_eq_cases (v : ZMod 14) :
    v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨
      v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by revert v; decide

private lemma not_isCDV_of_adj_eq {c : heawoodZMod14.Coloring (Fin 4)} (hc : Function.Surjective c)
    (v u₁ u₂ : ZMod 14) (hcol : c u₁ = c u₂) (hv : IsCDV heawoodZMod14 c v)
    (hne : u₁ ≠ u₂ := by decide) (h1 : heawoodZMod14.Adj v u₁ := by decide)
    (h2 : heawoodZMod14.Adj v u₂ := by decide) : False := by
  let N := heawoodZMod14.neighborFinset v
  have hsub : (Finset.univ : Finset (Fin 4)) ⊆ insert (c v) ((N.erase u₂).image c) := fun a _ ↦ by
    rcases (isCDV_iff_of_surjective hc).mp hv a with rfl | ⟨u, hu, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr (if hu2 : u = u₂ then
        ⟨u₁, Finset.mem_erase.mpr ⟨hne, (heawoodZMod14.mem_neighborFinset _ _).mpr h1⟩, hu2 ▸ hcol⟩
        else ⟨u, Finset.mem_erase.mpr ⟨hu2, (heawoodZMod14.mem_neighborFinset _ _).mpr hu⟩, rfl⟩))
  exact absurd ((Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans (by
      rw [Finset.card_erase_of_mem ((heawoodZMod14.mem_neighborFinset v u₂).mpr h2),
        SimpleGraph.card_neighborFinset_eq_degree, heawoodZMod14_isRegularOfDegree_three v])) 1)))
    (by simp)

private lemma not_isCDV_of_neighbors_avoid {c : heawoodZMod14.Coloring (Fin 4)}
    (hc : Function.Surjective c) (v w₁ w₂ w₃ : ZMod 14) {a : Fin 4} (hcv : c v ≠ a)
    (hw1 : c w₁ ≠ a) (hw2 : c w₂ ≠ a) (hw3 : c w₃ ≠ a) (hv : IsCDV heawoodZMod14 c v)
    (hN : ∀ u : ZMod 14, heawoodZMod14.Adj v u → u = w₁ ∨ u = w₂ ∨ u = w₃ := by decide) :
    False := by
  rcases (isCDV_iff_of_surjective hc).mp hv a with rfl | ⟨u, hu, rfl⟩
  · exact hcv rfl
  · rcases hN u hu with rfl | rfl | rfl <;> contradiction

private lemma third_neighbor_color {c : heawoodZMod14.Coloring (Fin 4)}
    (hc : Function.Surjective c) (v w₁ w₂ w₃ : ZMod 14) (hv : IsCDV heawoodZMod14 c v)
    (a : Fin 4) {b₀ b₁ b₂ : Fin 4} (hcv : c v = b₀) (hw1 : c w₁ = b₁) (hw2 : c w₂ = b₂)
    (hb0 : b₀ ≠ a := by decide) (hb1 : b₁ ≠ a := by decide) (hb2 : b₂ ≠ a := by decide)
    (hN : ∀ u : ZMod 14, heawoodZMod14.Adj v u → u = w₁ ∨ u = w₂ ∨ u = w₃ := by decide) :
    c w₃ = a := by
  by_contra hne
  exact not_isCDV_of_neighbors_avoid hc v w₁ w₂ w₃ (hcv ▸ hb0) (hw1 ▸ hb1) (hw2 ▸ hb2) hne hv hN

private lemma adj_ne_color {c : heawoodZMod14.Coloring (Fin 4)} {z : ZMod 14} (w : ZMod 14)
    {a : Fin 4} (hz : c z = a) (hzw : heawoodZMod14.Adj z w := by decide) : c w ≠ a :=
  fun h ↦ c.valid hzw (hz.trans h.symm)

private lemma heawood_case1_false {c : heawoodZMod14.Coloring (Fin 4)}
    (hc : Function.Surjective c) (h1 : IsCDV heawoodZMod14 c 1 ∧ c 1 = 0)
    (h5 : IsCDV heawoodZMod14 c 5 ∧ c 5 = 0) (h13 : IsCDV heawoodZMod14 c 13 ∧ c 13 = 0)
    (hcdv_all : ∀ a : Fin 4, ∃ v : ZMod 14, c v = a ∧ IsCDV heawoodZMod14 c v) : False := by
  have hk0 : c 0 ≠ 0 := adj_ne_color 0 h1.2
  obtain ⟨v, hvk, hv⟩ := hcdv_all (c 0)
  obtain ⟨b, hb0, hbk⟩ :=
    (by decide : ∀ x : Fin 4, x ≠ 0 → ∃ b : Fin 4, b ≠ 0 ∧ b ≠ x) (c 0) hk0
  have h2 := adj_ne_color 2 h1.2; have h4 := adj_ne_color 4 h5.2; have h6 := adj_ne_color 6 h5.2
  have h8 := adj_ne_color 8 h13.2; have h10 := adj_ne_color 10 h1.2
  have h12 := adj_ne_color 12 h13.2
  rcases zmod14_eq_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact hk0 (hvk.symm.trans (by first | exact h1.2 | exact h5.2 | exact h13.2))
    | exact not_isCDV_of_adj_eq hc 1 0 2 hvk.symm h1.1
    | exact not_isCDV_of_adj_eq hc 5 0 4 hvk.symm h5.1
    | exact not_isCDV_of_adj_eq hc 5 0 6 hvk.symm h5.1
    | exact not_isCDV_of_adj_eq hc 13 0 8 hvk.symm h13.1
    | exact not_isCDV_of_adj_eq hc 1 0 10 hvk.symm h1.1
    | exact not_isCDV_of_adj_eq hc 13 0 12 hvk.symm h13.1
    | exact not_isCDV_of_neighbors_avoid hc 3 2 4 12 (hvk.trans_ne hk0) h2 h4 h12 hv
    | exact not_isCDV_of_neighbors_avoid hc 7 2 6 8 (hvk.trans_ne hk0) h2 h6 h8 hv
    | exact not_isCDV_of_neighbors_avoid hc 9 4 8 10 (hvk.trans_ne hk0) h4 h8 h10 hv
    | exact not_isCDV_of_neighbors_avoid hc 11 6 10 12 (hvk.trans_ne hk0) h6 h10 h12 hv
    | exact not_isCDV_of_neighbors_avoid hc 0 1 5 13 hbk.symm
        (h1.2.trans_ne hb0.symm) (h5.2.trans_ne hb0.symm) (h13.2.trans_ne hb0.symm) hv

private lemma recolor_cdv0 {c : heawoodZMod14.Coloring (Fin 4)} {e : Equiv.Perm (Fin 4)}
    (he0 : e 0 = 0) {v : ZMod 14} (hv : IsCDV heawoodZMod14 c v ∧ c v = 0) :
    IsCDV heawoodZMod14 (heawoodZMod14.recolorOfEquiv e c) v ∧
      (heawoodZMod14.recolorOfEquiv e c) v = 0 :=
  ⟨(isCDV_recolorOfEquiv e).mpr hv.1, by simp [hv.2, he0]⟩

private lemma heawood_case2_false {c : heawoodZMod14.Coloring (Fin 4)}
    (hc : Function.Surjective c) (h0 : IsCDV heawoodZMod14 c 0 ∧ c 0 = 0)
    (h2 : IsCDV heawoodZMod14 c 2 ∧ c 2 = 0) (h4 : IsCDV heawoodZMod14 c 4 ∧ c 4 = 0)
    (hcdv_all : ∀ a : Fin 4, ∃ v : ZMod 14, c v = a ∧ IsCDV heawoodZMod14 c v) : False := by
  obtain ⟨e, he0, he1, he3⟩ := permTo123_fix0 (c 1) (c 3) (adj_ne_color 1 h0.2)
    (adj_ne_color 3 h2.2) (fun h ↦ not_isCDV_of_adj_eq hc 2 1 3 h h2.1)
  let c' := heawoodZMod14.recolorOfEquiv e c
  have hc'_surj : Function.Surjective c' := e.surjective.comp hc
  have hc'0 : IsCDV heawoodZMod14 c' 0 ∧ c' 0 = 0 := recolor_cdv0 he0 h0
  have hc'2 : IsCDV heawoodZMod14 c' 2 ∧ c' 2 = 0 := recolor_cdv0 he0 h2
  have hc'4 : IsCDV heawoodZMod14 c' 4 ∧ c' 4 = 0 := recolor_cdv0 he0 h4
  obtain ⟨hc'1, hc'3⟩ : c' 1 = 1 ∧ c' 3 = 2 := ⟨by simp [c', he1], by simp [c', he3]⟩
  have hc'5 : c' 5 = 3 := (by decide : ∀ x : Fin 4, x ≠ 0 → x ≠ 1 → x ≠ 2 → x = 3) (e (c 5))
    (fun h ↦ (adj_ne_color 5 h4.2) (e.injective (h.trans he0.symm)))
    (fun h ↦ not_isCDV_of_adj_eq hc 0 1 5 (e.injective (he1.trans h.symm)) h0.1)
    (fun h ↦ not_isCDV_of_adj_eq hc 4 3 5 (e.injective (he3.trans h.symm)) h4.1)
  have hc'13 : c' 13 = 2 := third_neighbor_color hc'_surj 0 1 5 13 hc'0.1 2 hc'0.2 hc'1 hc'5
  have hc'7 : c' 7 = 3 := third_neighbor_color hc'_surj 2 1 3 7 hc'2.1 3 hc'2.2 hc'1 hc'3
  have hc'9 : c' 9 = 1 := third_neighbor_color hc'_surj 4 3 5 9 hc'4.1 1 hc'4.2 hc'3 hc'5
  have hc'8 : c' 8 = 0 := (by decide : ∀ x : Fin 4, x ≠ 1 → x ≠ 2 → x ≠ 3 → x = 0) (c' 8)
    (adj_ne_color 8 hc'9) (adj_ne_color 8 hc'13) (adj_ne_color 8 hc'7)
  have honly11 : ∀ v : ZMod 14, c' v ≠ 0 → IsCDV heawoodZMod14 c' v → v = 11 := fun v hv0 hv ↦ by
    rcases zmod14_eq_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | rfl | ((first | rw [hc'0.2] at hv0 | rw [hc'2.2] at hv0 |
          rw [hc'4.2] at hv0 | rw [hc'8] at hv0); exact (hv0 rfl).elim)
      | exact (not_isCDV_of_adj_eq hc'_surj 1 0 2 (hc'0.2.trans hc'2.2.symm) hv).elim
      | exact (not_isCDV_of_adj_eq hc'_surj 3 2 4 (hc'2.2.trans hc'4.2.symm) hv).elim
      | exact (not_isCDV_of_adj_eq hc'_surj 5 0 4 (hc'0.2.trans hc'4.2.symm) hv).elim
      | exact (not_isCDV_of_adj_eq hc'_surj 6 5 7 (hc'5.trans hc'7.symm) hv).elim
      | exact (not_isCDV_of_adj_eq hc'_surj 7 2 8 (hc'2.2.trans hc'8.symm) hv).elim
      | exact (not_isCDV_of_adj_eq hc'_surj 9 4 8 (hc'4.2.trans hc'8.symm) hv).elim
      | exact (not_isCDV_of_adj_eq hc'_surj 10 1 9 (hc'1.trans hc'9.symm) hv).elim
      | exact (not_isCDV_of_adj_eq hc'_surj 12 3 13 (hc'3.trans hc'13.symm) hv).elim
      | exact (not_isCDV_of_adj_eq hc'_surj 13 0 8 (hc'0.2.trans hc'8.symm) hv).elim
  have hv11 : ∀ {a : Fin 4}, a ≠ 0 → c' 11 = a := fun {a} ha0 ↦ by
    obtain ⟨v, hvc, hv⟩ := hcdv_all (e.symm a); have hvc' : c' v = a := by simp [c', hvc]
    rwa [← honly11 v (hvc'.trans_ne ha0) ((isCDV_recolorOfEquiv e).mpr hv)]
  exact absurd ((hv11 (a := 1) (by decide)).symm.trans (hv11 (a := 2) (by decide))) (by decide)

private lemma heawood_case3_normalized {c : heawoodZMod14.Coloring (Fin 4)}
    (hc : Function.Surjective c) (h0 : IsCDV heawoodZMod14 c 0 ∧ c 0 = 0)
    (h3 : IsCDV heawoodZMod14 c 3 ∧ c 3 = 0) (h7 : IsCDV heawoodZMod14 c 7 ∧ c 7 = 0)
    (hc1 : c 1 = 1) (hc2 : c 2 = 2) (hc5 : c 5 = 2)
    (hcdv_all : ∀ a : Fin 4, ∃ v : ZMod 14, c v = a ∧ IsCDV heawoodZMod14 c v) : False := by
  have hc13 : c 13 = 3 := third_neighbor_color hc 0 1 5 13 h0.1 3 h0.2 hc1 hc5
  have hc12 : c 12 = 1 := (by decide : ∀ x : Fin 4, x ≠ 0 → x ≠ 2 → x ≠ 3 → x = 1) (c 12)
    (adj_ne_color 12 h3.2) (fun h ↦ not_isCDV_of_adj_eq hc 3 2 12 (hc2.trans h.symm) h3.1)
    (adj_ne_color 12 hc13)
  have hc4 : c 4 = 3 := third_neighbor_color hc 3 2 12 4 h3.1 3 h3.2 hc2 hc12
  have hc8 : c 8 = 1 := (by decide : ∀ x : Fin 4, x ≠ 0 → x ≠ 2 → x ≠ 3 → x = 1) (c 8)
    (adj_ne_color 8 h7.2) (fun h ↦ not_isCDV_of_adj_eq hc 7 2 8 (hc2.trans h.symm) h7.1)
    (adj_ne_color 8 hc13)
  have hc6 : c 6 = 3 := third_neighbor_color hc 7 2 8 6 h7.1 3 h7.2 hc2 hc8
  obtain ⟨v₃, hv3_c, hv3_cdv⟩ := hcdv_all 3
  have hc10 : c 10 = 3 := by
    suffices v₃ = 10 by rwa [← this]
    rcases zmod14_eq_cases v₃ with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | rfl | exact absurd hv3_c (adj_ne_color 9 hc4) | exact absurd hv3_c (adj_ne_color 11 hc6)
      | ((first | rw [h0.2] at hv3_c | rw [h3.2] at hv3_c | rw [h7.2] at hv3_c |
            rw [hc1] at hv3_c | rw [hc2] at hv3_c | rw [hc5] at hv3_c |
            rw [hc8] at hv3_c | rw [hc12] at hv3_c); exact absurd hv3_c (by decide))
      | exact (not_isCDV_of_neighbors_avoid hc 4 3 5 9 (a := 1) (by rw [hc4]; decide)
          (by rw [h3.2]; decide) (by rw [hc5]; decide) (adj_ne_color 9 hc8) hv3_cdv).elim
      | exact (not_isCDV_of_neighbors_avoid hc 6 5 7 11 (a := 1) (by rw [hc6]; decide)
          (by rw [hc5]; decide) (by rw [h7.2]; decide) (adj_ne_color 11 hc12) hv3_cdv).elim
      | exact (not_isCDV_of_adj_eq hc 13 8 12 (hc8.trans hc12.symm) hv3_cdv).elim
  obtain ⟨v₂, hv2_c, hv2_cdv⟩ := hcdv_all 2
  rcases zmod14_eq_cases v₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | ((first | rw [h0.2] at hv2_c | rw [h3.2] at hv2_c | rw [h7.2] at hv2_c | rw [hc1] at hv2_c |
          rw [hc4] at hv2_c | rw [hc6] at hv2_c | rw [hc8] at hv2_c | rw [hc10] at hv2_c |
          rw [hc12] at hv2_c | rw [hc13] at hv2_c); exact absurd hv2_c (by decide))
    | exact not_isCDV_of_adj_eq hc 2 3 7 (h3.2.trans h7.2.symm) hv2_cdv
    | exact not_isCDV_of_adj_eq hc 5 4 6 (hc4.trans hc6.symm) hv2_cdv
    | exact not_isCDV_of_adj_eq hc 9 4 10 (hc4.trans hc10.symm) hv2_cdv
    | exact not_isCDV_of_adj_eq hc 11 6 10 (hc6.trans hc10.symm) hv2_cdv

private lemma heawood_case3_false {c : heawoodZMod14.Coloring (Fin 4)}
    (hc : Function.Surjective c) (h0 : IsCDV heawoodZMod14 c 0 ∧ c 0 = 0)
    (h3 : IsCDV heawoodZMod14 c 3 ∧ c 3 = 0) (h7 : IsCDV heawoodZMod14 c 7 ∧ c 7 = 0)
    (hcdv_all : ∀ a : Fin 4, ∃ v : ZMod 14, c v = a ∧ IsCDV heawoodZMod14 c v) : False := by
  obtain ⟨e, he0, he1, he2⟩ := permTo123_fix0 (c 1) (c 2) (adj_ne_color 1 h0.2)
    (adj_ne_color 2 h3.2) (fun h ↦ c.valid (by decide : heawoodZMod14.Adj 1 2) h)
  let c₁ := heawoodZMod14.recolorOfEquiv e c
  have hc1_surj : Function.Surjective c₁ := e.surjective.comp hc
  have h1_0 : IsCDV heawoodZMod14 c₁ 0 ∧ c₁ 0 = 0 := recolor_cdv0 he0 h0
  have h1_3 : IsCDV heawoodZMod14 c₁ 3 ∧ c₁ 3 = 0 := recolor_cdv0 he0 h3
  have h1_7 : IsCDV heawoodZMod14 c₁ 7 ∧ c₁ 7 = 0 := recolor_cdv0 he0 h7
  obtain ⟨h1_1, h1_2⟩ : c₁ 1 = 1 ∧ c₁ 2 = 2 := ⟨by simp [c₁, he1], by simp [c₁, he2]⟩
  have hc1_all : ∀ a : Fin 4, ∃ v : ZMod 14, c₁ v = a ∧ IsCDV heawoodZMod14 c₁ v := fun a ↦ by
    obtain ⟨v, hv, h⟩ := hcdv_all (e.symm a)
    exact ⟨v, by simp [c₁, hv], (isCDV_recolorOfEquiv e).mpr h⟩
  by_cases h52 : c₁ 5 = 2
  · exact heawood_case3_normalized hc1_surj h1_0 h1_3 h1_7 h1_1 h1_2 h52 hc1_all
  · have h5_3 : c₁ 5 = 3 := (by decide : ∀ x : Fin 4, x ≠ 0 → x ≠ 1 → x ≠ 2 → x = 3) (c₁ 5)
      (adj_ne_color 5 h1_0.2)
      (fun h ↦ not_isCDV_of_adj_eq hc1_surj 0 1 5 (h1_1.trans h.symm) h1_0.1) h52
    have h13_2 : c₁ 13 = 2 := (by decide : ∀ x : Fin 4, x ≠ 0 → x ≠ 1 → x ≠ 3 → x = 2) (c₁ 13)
      (adj_ne_color 13 h1_0.2)
      (fun h ↦ not_isCDV_of_adj_eq hc1_surj 0 1 13 (h1_1.trans h.symm) h1_0.1)
      (fun h ↦ not_isCDV_of_adj_eq hc1_surj 0 5 13 (h5_3.trans h.symm) h1_0.1)
    let τ := heawoodZMod14Stab0 (Equiv.swap (0 : Fin 4) 3)
    obtain ⟨hτ0, hτ1, hτ2, hτ3, hτ5, hτ7⟩ : τ.symm 0 = 0 ∧ τ.symm 1 = 1 ∧ τ.symm 2 = 2 ∧
        τ.symm 3 = 3 ∧ τ.symm 5 = 13 ∧ τ.symm 7 = 7 := by decide
    let c₂ : heawoodZMod14.Coloring (Fin 4) := c₁.comap τ.symm.toHom
    exact @heawood_case3_normalized c₂ (fun a ↦ let ⟨v, hv⟩ := hc1_surj a; ⟨τ v, by simp [c₂, hv]⟩)
      ⟨(iso_isCDV_comap_iff τ.symm).mpr (by simpa [hτ0] using h1_0.1), by simp [c₂, hτ0, h1_0.2]⟩
      ⟨(iso_isCDV_comap_iff τ.symm).mpr (by simpa [hτ3] using h1_3.1), by simp [c₂, hτ3, h1_3.2]⟩
      ⟨(iso_isCDV_comap_iff τ.symm).mpr (by simpa [hτ7] using h1_7.1), by simp [c₂, hτ7, h1_7.2]⟩
      (by simp [c₂, hτ1, h1_1]) (by simp [c₂, hτ2, h1_2]) (by simp [c₂, hτ5, h13_2])
      fun a ↦ let ⟨v, hv, hcdv⟩ := hc1_all a
        ⟨τ v, by simp [c₂, hv], (iso_isCDV_comap_iff τ.symm).mpr (by simpa using hcdv)⟩

/-- Proposition `\label{p:Heawood}` (`L490–573`): `heawoodZMod14` avoids `(3, 1, 1, 1)`. -/
theorem not_realizesFinSeq_heawoodZMod14_3111 : ¬ RealizesFinSeq heawoodZMod14 ![3, 1, 1, 1] := by
  classical
  intro hreal; obtain ⟨c, hc⟩ := realizesFinSeq_iff.mp hreal
  have hpos : ∀ i : Fin 4, 1 ≤ (![3, 1, 1, 1] : Fin 4 → ℕ) i := by decide
  have hc_surj : Function.Surjective c := hc.surjective hpos
  rw [coloringRealizes_iff] at hc
  have h0 : 3 ≤ cdvCount heawoodZMod14 c 0 := hc 0
  rw [cdvCount_eq_finset_card] at h0
  obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h13, h23⟩ :=
    Finset.two_lt_card.mp (Nat.lt_of_lt_of_le (by decide) h0)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂ hu₃
  obtain ⟨σ, hσ⟩ := heawoodZMod14_triple_orbit h12 h13 h23
    (fun h ↦ c.valid h (hu₁.1.trans hu₂.1.symm)) (fun h ↦ c.valid h (hu₁.1.trans hu₃.1.symm))
    (fun h ↦ c.valid h (hu₂.1.trans hu₃.1.symm))
  let c' : heawoodZMod14.Coloring (Fin 4) := c.comap σ.symm.toHom
  have hc'_surj : Function.Surjective c' := fun a ↦
    let ⟨v, hv⟩ := hc_surj a; ⟨σ v, by simp [c', hv]⟩
  have hc'_all : ∀ a : Fin 4, ∃ v : ZMod 14, c' v = a ∧ IsCDV heawoodZMod14 c' v := fun a ↦ by
    have ha : 1 ≤ cdvCount heawoodZMod14 c' a :=
      (hpos a).trans ((hc a).trans_eq (iso_cdvCount_comap_eq σ.symm c a).symm)
    rw [cdvCount_def] at ha; exact Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt ha)
  have hmem : ∀ {x : ZMod 14}, x ∈ ({σ u₁, σ u₂, σ u₃} : Finset (ZMod 14)) →
      IsCDV heawoodZMod14 c' x ∧ c' x = 0 := fun hx ↦ by
    rcases (by simpa using hx : _ ∨ _ ∨ _) with rfl | rfl | rfl
    · exact ⟨(iso_isCDV_comap_iff σ.symm).mpr (by simpa using hu₁.2), by simp [c', hu₁.1]⟩
    · exact ⟨(iso_isCDV_comap_iff σ.symm).mpr (by simpa using hu₂.2), by simp [c', hu₂.1]⟩
    · exact ⟨(iso_isCDV_comap_iff σ.symm).mpr (by simpa using hu₃.2), by simp [c', hu₃.1]⟩
  rcases hσ with hσ | hσ | hσ <;> [refine heawood_case1_false hc'_surj ?_ ?_ ?_ hc'_all;
    refine heawood_case2_false hc'_surj ?_ ?_ ?_ hc'_all;
    refine heawood_case3_false hc'_surj ?_ ?_ ?_ hc'_all] <;>
    exact hmem (hσ ▸ by decide)

/-- `heawoodSubset` does not realize `(3, 1, 1, 1)`. -/
theorem not_realizesFinSeq_heawoodSubset_3111 : ¬ RealizesFinSeq heawoodSubset ![3, 1, 1, 1] := by
  rw [← iso_realizesFinSeq_iff heawoodZMod14IsoSubset]; exact not_realizesFinSeq_heawoodZMod14_3111

/-- Proposition `\label{p:Heawood}` for PaperLib's canonical Heawood graph
`Configuration.leviGraph (ZMod 7) Configuration.FanoCyclicLine`, which avoids `(3, 1, 1, 1)`. -/
theorem not_realizesFinSeq_leviGraph_3111 :
    ¬ RealizesFinSeq (Configuration.leviGraph (ZMod 7) Configuration.FanoCyclicLine)
      ![3, 1, 1, 1] := by
  rw [← iso_realizesFinSeq_iff heawoodZMod14IsoLevi]; exact not_realizesFinSeq_heawoodZMod14_3111

end PropositionHeawood

end Papers.arxiv_2609_08484
