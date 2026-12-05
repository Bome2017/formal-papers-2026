module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Cunha Gomes, "An explicit
   family of 30 blocks meeting every 6-set of [60] in at least two points", arXiv:2601.04295,
   https://arxiv.org/abs/2601.04295. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04295.Construction
public import PaperLib.Combinatorics.SetFamily.JohnsonSpace
public import PaperLib.Combinatorics.SetFamily.TTransversal
public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Main Covering Theorem and Johnson-Space Interpretation

This module formalizes Sections 3 and 5 (and the arbitrary-partition remark of Section 2) of
`arXiv:2601.04295`:

1. **Two-case pigeonhole covering argument (Section 3)**: Given `2 * m` pairwise disjoint base
   blocks `G` paired as `(G (2p), G (2p + 1))` and split into halves `H i 0 ∪ H i 1 = G i`, any
   `(m + 1)`-subset `S` of `⋃ i, G i` either meets some base block `G i` in at least `2` points
   or meets `m + 1` distinct base blocks (`6` when `m = 5`), forcing by the pigeonhole principle a
   pair `(G (2p), G (2p + 1))` both hit by `S`, hence a recombined block meeting `S` in at least
   `2` points.
2. **Pair equivalence and arbitrary 10-block partitions**: Equivalence between `|S ∩ B| ≥ 2` and
   containing a `2`-element subset `{x, y} ⊆ S ∩ B`, together with the construction of a `30`-block
   covering family `ℬ` extending any `BlockDesign.IsParallelClass` `P` of size-`6` blocks (`P ⊆ ℬ`,
   adding `20` recombined blocks) on a `60`-element finite type.
3. **Main theorems (`thm:main`)**: Concrete covering theorems for `explicitBlocks` and the
   explicit Section 4 roster `sectionFourBlocks`.
4. **Johnson space `J(60, 6)`, Johnson graph `SimpleGraph.johnsonGraph`, and
   `TauCeti.UniformHypergraph` bridges (Section 5)**: Packaging on
   `GroundPoint = {x : ℕ // x ∈ Finset.Icc 1 60}` and on any `60`-element type `V`, showing that
   every `6`-slice `S : Johnson.Slice V 6` lies within `Finset.johnsonDist S.1 B.1 ≤ 4` and
   graph distance `(SimpleGraph.johnsonGraph V 6).dist S B ≤ 4` of one of the `30` blocks.

## Main declarations

- `Papers.arxiv_2601_04295.hitBaseIndices`,
  `Papers.arxiv_2601_04295.card_hitBaseIndices_eq_card`,
  `Papers.arxiv_2601_04295.exists_pair_hit_of_le_one`,
  `Papers.arxiv_2601_04295.partitionedBlocks_covers_of_le_one_case`,
  `Papers.arxiv_2601_04295.partitionedBlocks_covers`: general two-case pigeonhole covering proof.
- `Papers.arxiv_2601_04295.exists_card_inter_ge_two_iff_exists_pair`,
  `Papers.arxiv_2601_04295.exists_card_inter_ge_two_iff_exists_mem_ne`,
  `Papers.arxiv_2601_04295.card_eq_ten_of_isParallelClass_six`,
  `Papers.arxiv_2601_04295.exists_thirty_blocks_of_partition`: pair-containment equivalence and
  arbitrary `60`-point parallel-class extension theorem (`P ⊆ ℬ`).
- `Papers.arxiv_2601_04295.thm_main_inter`, `Papers.arxiv_2601_04295.thm_main`,
  `Papers.arxiv_2601_04295.thm_main_pair`,
  `Papers.arxiv_2601_04295.thm_main_sectionFour`: Theorem  and Section 4
  verification.
- `Papers.arxiv_2601_04295.GroundPoint`, `Papers.arxiv_2601_04295.card_groundPoint`,
  `Papers.arxiv_2601_04295.explicitHypergraph`,
  `Papers.arxiv_2601_04295.edges_explicitHypergraph`,
  `Papers.arxiv_2601_04295.explicitJohnsonBlocks`,
  `Papers.arxiv_2601_04295.explicitJohnsonBlocks_def`,
  `Papers.arxiv_2601_04295.mem_explicitJohnsonBlocks`,
  `Papers.arxiv_2601_04295.explicitJohnsonBlocks_covers`,
  `Papers.arxiv_2601_04295.exists_thirty_blocks_johnson_covering`: Johnson-space `J(60, 6)`,
  `SimpleGraph.johnsonGraph`, and `TauCeti.UniformHypergraph` theorems.

## Source correspondence

From `main.tex` (`arXiv:2601.04295`):

- Section 2 (`main.tex:57-81`): `card_eq_ten_of_isParallelClass_six`,
  `exists_thirty_blocks_of_partition`.
- Section 3 (`main.tex:83-116`, ): `hitBaseIndices`,
  `card_hitBaseIndices_eq_card`, `partitionedBlocks_covers_of_le_one_case`,
  `partitionedBlocks_covers`, `exists_card_inter_ge_two_iff_exists_pair`, `thm_main_inter`,
  `thm_main`, `thm_main_pair`.
- Section 4 (`main.tex:118-159`): `thm_main_sectionFour`.
- Section 5 (`main.tex:161-163`): `explicitHypergraph`, `explicitJohnsonBlocks`,
  `explicitJohnsonBlocks_covers`, `exists_thirty_blocks_johnson_covering`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_04295

open Finset

/-! ### 1. General Two-Case Pigeonhole Argument (Section 3) -/

section PigeonholeCovering

/-- Set of base-block indices `i : Fin (2 * m)` whose block `G i` meets `S`. -/
def hitBaseIndices {V : Type*} [DecidableEq V] {m : ℕ}
    (G : Fin (2 * m) → Finset V) (S : Finset V) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun i ↦ (S ∩ G i).Nonempty

/-- Definitional unfolding of `hitBaseIndices`. -/
lemma hitBaseIndices_def {V : Type*} [DecidableEq V] {m : ℕ}
    (G : Fin (2 * m) → Finset V) (S : Finset V) :
    hitBaseIndices G S = Finset.univ.filter fun i ↦ (S ∩ G i).Nonempty := by rfl

/-- Membership characterization for `hitBaseIndices`. -/
@[simp]
lemma mem_hitBaseIndices {V : Type*} [DecidableEq V] {m : ℕ}
    {G : Fin (2 * m) → Finset V} {S : Finset V} {i : Fin (2 * m)} :
    i ∈ hitBaseIndices G S ↔ (S ∩ G i).Nonempty := by
  simp [hitBaseIndices_def]

/-- When `G` is pairwise disjoint and `S ⊆ ⋃ i, G i`, `#S` decomposes as `∑ i, #(S ∩ G i)`. -/
lemma card_eq_sum_card_inter_of_subset_biUnion {V : Type*} [DecidableEq V] {m : ℕ}
    {G : Fin (2 * m) → Finset V}
    (hG_disj : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    {S : Finset V} (hS_sub : S ⊆ Finset.univ.biUnion G) :
    #S = ∑ i : Fin (2 * m), #(S ∩ G i) := by
  have hS_eq : S = Finset.univ.biUnion (fun i ↦ S ∩ G i) := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_inter]
    exact ⟨fun hx ↦ let ⟨i, _, hxi⟩ := mem_biUnion.mp (hS_sub hx); ⟨i, hx, hxi⟩,
      fun ⟨_, hx, _⟩ ↦ hx⟩
  have hdisj :
      ((Finset.univ : Finset (Fin (2 * m))) : Set (Fin (2 * m))).PairwiseDisjoint
        (fun i ↦ S ∩ G i) := by
    intro i _ j _ hij
    exact (hG_disj hij).mono inter_subset_right inter_subset_right
  conv_lhs => rw [hS_eq, card_biUnion hdisj]

/-- In Case 2 (`∀ i, #(S ∩ G i) ≤ 1`), the number of base blocks met by `S` equals `#S`. -/
theorem card_hitBaseIndices_eq_card {V : Type*} [DecidableEq V] {m : ℕ}
    {G : Fin (2 * m) → Finset V}
    (hG_disj : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    {S : Finset V} (hS_sub : S ⊆ Finset.univ.biUnion G)
    (h_le : ∀ i, #(S ∩ G i) ≤ 1) :
    #(hitBaseIndices G S) = #S := by
  rw [card_eq_sum_card_inter_of_subset_biUnion hG_disj hS_sub]
  have hterm : ∀ i : Fin (2 * m), #(S ∩ G i) = if i ∈ hitBaseIndices G S then 1 else 0 := by
    intro i
    by_cases hi : i ∈ hitBaseIndices G S
    · simp only [hi, ↓reduceIte]
      have hpos : 1 ≤ #(S ∩ G i) := Finset.card_pos.mpr (mem_hitBaseIndices.mp hi)
      have hle := h_le i
      omega
    · simp only [hi, ↓reduceIte]
      have hnot : ¬ (S ∩ G i).Nonempty := mt mem_hitBaseIndices.mpr hi
      rw [not_nonempty_iff_eq_empty] at hnot
      rw [hnot, card_empty]
  simp_rw [hterm, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one]

/-- Specialization of `card_hitBaseIndices_eq_card` to `m = 5` and `#S = 6`. -/
lemma card_hitBaseIndices_eq_six {V : Type*} [DecidableEq V]
    {G : Fin 10 → Finset V}
    (hG_disj : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    {S : Finset V} (hS_sub : S ⊆ Finset.univ.biUnion G)
    (hS_card : #S = 6) (h_le : ∀ i, #(S ∩ G i) ≤ 1) :
    #(hitBaseIndices (m := 5) G S) = 6 := by
  rw [card_hitBaseIndices_eq_card hG_disj hS_sub h_le, hS_card]

/-- By the pigeonhole principle, if `S` of size `m + 1` hits `m + 1` distinct base blocks among
the `m` pairs `(G_{2p}, G_{2p+1})`, then some pair has both blocks hit by `S`. -/
theorem exists_pair_hit_of_le_one {V : Type*} [DecidableEq V] {m : ℕ}
    {G : Fin (2 * m) → Finset V}
    (hG_disj : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    {S : Finset V} (hS_sub : S ⊆ Finset.univ.biUnion G)
    (hS_card : #S = m + 1) (h_le : ∀ i, #(S ∩ G i) ≤ 1) :
    ∃ p : Fin m,
      pairedBaseLeft p ∈ hitBaseIndices G S ∧ pairedBaseRight p ∈ hitBaseIndices G S := by
  have hhit_card : #(hitBaseIndices G S) = m + 1 := by
    rw [card_hitBaseIndices_eq_card hG_disj hS_sub h_le, hS_card]
  have hmaps : ∀ i ∈ hitBaseIndices G S, pairIndex i ∈ (Finset.univ : Finset (Fin m)) :=
    fun _ _ ↦ Finset.mem_univ _
  have hlt : #(Finset.univ : Finset (Fin m)) * 1 < #(hitBaseIndices G S) := by
    simp only [card_univ, Fintype.card_fin, mul_one, hhit_card]
    omega
  obtain ⟨p, -, hp⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hlt
  refine ⟨p, ?_, ?_⟩
  · by_contra hL
    have hsub : {i ∈ hitBaseIndices G S | pairIndex i = p} ⊆ {pairedBaseRight p} := by
      intro i hi
      rw [mem_filter] at hi
      rw [mem_singleton]
      rcases eq_pairedBaseLeft_or_pairedBaseRight_of_pairIndex_eq hi.2 with rfl | rfl
      · exact False.elim (hL hi.1)
      · rfl
    have hcard := (card_le_card hsub).trans (card_singleton _).le
    omega
  · by_contra hR
    have hsub : {i ∈ hitBaseIndices G S | pairIndex i = p} ⊆ {pairedBaseLeft p} := by
      intro i hi
      rw [mem_filter] at hi
      rw [mem_singleton]
      rcases eq_pairedBaseLeft_or_pairedBaseRight_of_pairIndex_eq hi.2 with rfl | rfl
      · rfl
      · exact False.elim (hR hi.1)
    have hcard := (card_le_card hsub).trans (card_singleton _).le
    omega

/-- Case 2 of the proof of : when `S` meets every base block in at most one
element, there exists a recombined block `recombinedBlock H p u v` meeting `S` in at least
two elements. -/
theorem partitionedBlocks_covers_of_le_one_case {V : Type*} [DecidableEq V] {m : ℕ}
    {G : Fin (2 * m) → Finset V} {H : Fin (2 * m) → Fin 2 → Finset V}
    (hG_disj : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    (hH_union : ∀ i, H i 0 ∪ H i 1 = G i)
    {S : Finset V} (hS_sub : S ⊆ Finset.univ.biUnion G)
    (hS_card : #S = m + 1) (h_le : ∀ i, #(S ∩ G i) ≤ 1) :
    ∃ (p : Fin m) (u v : Fin 2), 2 ≤ #(S ∩ recombinedBlock H p u v) := by
  obtain ⟨p, hpL, hpR⟩ := exists_pair_hit_of_le_one hG_disj hS_sub hS_card h_le
  obtain ⟨x, hx⟩ := mem_hitBaseIndices.mp hpL
  obtain ⟨y, hy⟩ := mem_hitBaseIndices.mp hpR
  rw [mem_inter] at hx hy
  have hxy : x ≠ y := by
    intro heq
    subst heq
    exact (disjoint_left.mp (hG_disj (pairedBaseLeft_ne_pairedBaseRight p))) hx.2 hy.2
  have hx' : x ∈ H (pairedBaseLeft p) 0 ∪ H (pairedBaseLeft p) 1 := by
    rw [hH_union]; exact hx.2
  have hy' : y ∈ H (pairedBaseRight p) 0 ∪ H (pairedBaseRight p) 1 := by
    rw [hH_union]; exact hy.2
  have hu : ∃ u : Fin 2, x ∈ H (pairedBaseLeft p) u := by
    rcases mem_union.mp hx' with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  have hv : ∃ v : Fin 2, y ∈ H (pairedBaseRight p) v := by
    rcases mem_union.mp hy' with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  obtain ⟨u, hxu⟩ := hu
  obtain ⟨v, hyv⟩ := hv
  refine ⟨p, u, v, ?_⟩
  have hsub : ({x, y} : Finset V) ⊆ S ∩ recombinedBlock H p u v := by
    intro z hz
    rw [mem_insert, mem_singleton] at hz
    rw [mem_inter, recombinedBlock_def, mem_union]
    rcases hz with rfl | rfl
    · exact ⟨hx.1, Or.inl hxu⟩
    · exact ⟨hy.1, Or.inr hyv⟩
  calc
    2 = #({x, y} : Finset V) := (card_pair hxy).symm
    _ ≤ #(S ∩ recombinedBlock H p u v) := card_le_card hsub

/-- General two-case covering theorem for `partitionedBlocks G H`: any `(m + 1)`-subset `S` of
`⋃ i, G i` meets some block `B ∈ partitionedBlocks G H` in at least two points. -/
theorem partitionedBlocks_covers {V : Type*} [DecidableEq V] {m : ℕ}
    {G : Fin (2 * m) → Finset V} {H : Fin (2 * m) → Fin 2 → Finset V}
    (hG_disj : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    (hH_union : ∀ i, H i 0 ∪ H i 1 = G i)
    {S : Finset V} (hS_sub : S ⊆ Finset.univ.biUnion G) (hS_card : #S = m + 1) :
    ∃ B ∈ partitionedBlocks G H, 2 ≤ #(S ∩ B) := by
  by_cases hcase : ∃ i : Fin (2 * m), 2 ≤ #(S ∩ G i)
  · obtain ⟨i, hi⟩ := hcase
    exact ⟨G i, mem_partitionedBlocks.mpr (Or.inl (mem_baseBlockFamily.mpr ⟨i, rfl⟩)), hi⟩
  · push Not at hcase
    have h_le : ∀ i : Fin (2 * m), #(S ∩ G i) ≤ 1 := fun i ↦ Nat.lt_succ_iff.mp (hcase i)
    obtain ⟨p, u, v, hcard⟩ :=
      partitionedBlocks_covers_of_le_one_case hG_disj hH_union hS_sub hS_card h_le
    exact ⟨recombinedBlock H p u v,
      mem_partitionedBlocks.mpr (Or.inr (mem_recombinedBlockFamily.mpr ⟨p, u, v, rfl⟩)), hcard⟩

end PigeonholeCovering

/-! ### 2. Pair Equivalence and Arbitrary `60`-Point Partitions (Sections 2 & 3) -/

section PairAndParallelClass

/-- Equivalence between `∃ B ∈ ℬ, 2 ≤ #(S ∩ B)` and `S` containing a `2`-element subset
`P` covered by some `B ∈ ℬ`. -/
theorem exists_card_inter_ge_two_iff_exists_pair {V : Type*} [DecidableEq V]
    (ℬ : Finset (Finset V)) (S : Finset V) :
    (∃ B ∈ ℬ, 2 ≤ #(S ∩ B)) ↔ (∃ P ⊆ S, #P = 2 ∧ ∃ B ∈ ℬ, P ⊆ B) := by
  constructor
  · rintro ⟨B, hB, hcard⟩
    obtain ⟨P, hPSB, hP⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨P, hPSB.trans inter_subset_left, hP, B, hB, hPSB.trans inter_subset_right⟩
  · rintro ⟨P, hPS, hP, B, hB, hPB⟩
    refine ⟨B, hB, ?_⟩
    calc
      2 = #P := hP.symm
      _ ≤ #(S ∩ B) := card_le_card (subset_inter hPS hPB)

/-- Equivalence between `∃ B ∈ ℬ, 2 ≤ #(S ∩ B)` and `S` containing two distinct points `x ≠ y`
lying in a common block `B ∈ ℬ`. -/
theorem exists_card_inter_ge_two_iff_exists_mem_ne {V : Type*} [DecidableEq V]
    (ℬ : Finset (Finset V)) (S : Finset V) :
    (∃ B ∈ ℬ, 2 ≤ #(S ∩ B)) ↔ (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ B ∈ ℬ, {x, y} ⊆ B) := by
  rw [exists_card_inter_ge_two_iff_exists_pair]
  constructor
  · rintro ⟨P, hPS, hP, B, hB, hPB⟩
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hP
    exact ⟨x, hPS (mem_insert_self x {y}), y, hPS (mem_insert_of_mem (mem_singleton_self y)),
      hxy, B, hB, hPB⟩
  · rintro ⟨x, hx, y, hy, hxy, B, hB, hxyB⟩
    refine ⟨{x, y}, ?_, card_pair hxy, B, hB, hxyB⟩
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption

/-- Any `BlockDesign.IsParallelClass` of `6`-element blocks on a `60`-element finite type has
exactly `10` blocks. -/
theorem card_eq_ten_of_isParallelClass_six {V : Type*} [Fintype V]
    (hV : Fintype.card V = 60) {P : Finset (Finset V)}
    (hP : BlockDesign.IsParallelClass P) (hcard : ∀ G ∈ P, #G = 6) :
    #P = 10 := by
  have hmul := hP.card_ground_eq_mul hcard
  omega

/-- Arbitrary-partition theorem (Section 2): given ANY partition `P` (`BlockDesign.IsParallelClass`)
of a `60`-element finite type `V` into `6`-element base blocks, splitting each base block into two
triples yields a `30`-block family `ℬ` of `6`-element blocks containing `P` (its `10` base blocks
together with `20` recombined blocks) and meeting every `6`-subset `S ⊆ V` in at least `2`
points. -/
theorem exists_thirty_blocks_of_partition {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 60) {P : Finset (Finset V)}
    (hP : BlockDesign.IsParallelClass P) (hcard : ∀ G ∈ P, #G = 6) :
    ∃ ℬ : Finset (Finset V),
      P ⊆ ℬ ∧ #ℬ = 30 ∧ (∀ B ∈ ℬ, #B = 6) ∧
      ∀ S : Finset V, #S = 6 →
        (∃ B ∈ ℬ, 2 ≤ #(S ∩ B)) ∧ (∃ Q ⊆ S, #Q = 2 ∧ ∃ B ∈ ℬ, Q ⊆ B) := by
  have hP_card : #P = 10 := card_eq_ten_of_isParallelClass_six hV hP hcard
  have hF_card : Fintype.card P = 10 := by simp [hP_card]
  let e : Fin 10 ≃ P := (Fintype.equivFinOfCardEq hF_card).symm
  let G : Fin 10 → Finset V := fun i ↦ (e i).1
  have hG_disj : Pairwise (fun i j : Fin 10 ↦ Disjoint (G i) (G j)) := by
    intro i j hij
    have hne : G i ≠ G j := by
      intro heq
      apply hij
      apply e.injective
      exact Subtype.ext heq
    exact hP.2.1 (e i).2 (e j).2 hne
  have hG_card : ∀ i : Fin 10, #(G i) = 6 := fun i ↦ hcard (G i) (e i).2
  have hhalf_exists : ∀ i : Fin 10, ∃ H₀ ⊆ G i, #H₀ = 3 := fun i ↦
    Finset.exists_subset_card_eq (by rw [hG_card i]; omega)
  let H₀ : Fin 10 → Finset V := fun i ↦ (hhalf_exists i).choose
  let H : Fin 10 → Fin 2 → Finset V := fun i u ↦ if u.1 = 0 then H₀ i else G i \ H₀ i
  have hH_union : ∀ i : Fin 10, H i 0 ∪ H i 1 = G i := fun i ↦ by
    simp only [H, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
    exact union_sdiff_of_subset (hhalf_exists i).choose_spec.1
  have hH_disj : ∀ i : Fin 10, Disjoint (H i 0) (H i 1) := fun i ↦ by
    simp only [H, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
    exact disjoint_sdiff_self_right
  have hH_card : ∀ (i : Fin 10) (u : Fin 2), #(H i u) = 3 := fun i u ↦ by
    fin_cases u
    · simp only [H, ↓reduceIte]
      exact (hhalf_exists i).choose_spec.2
    · simp only [H, one_ne_zero, ↓reduceIte]
      rw [card_sdiff_of_subset (hhalf_exists i).choose_spec.1, hG_card i,
        (hhalf_exists i).choose_spec.2]
  have hH_ne : ∀ (i : Fin 10) (u : Fin 2), (H i u).Nonempty := fun i u ↦
    Finset.card_pos.mp (by rw [hH_card i u]; omega)
  have hbiUnion : (Finset.univ : Finset (Fin 10)).biUnion G = Finset.univ := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, iff_true]
    obtain ⟨B, hBP, hxB⟩ := hP.2.2 x
    refine ⟨e.symm ⟨B, hBP⟩, ?_⟩
    simp only [G, Equiv.apply_symm_apply]
    exact hxB
  refine ⟨partitionedBlocks (m := 5) G H, ?_, ?_, ?_, fun S hS ↦ ?_⟩
  · intro B hB
    have hBeq : G (e.symm ⟨B, hB⟩) = B := by
      simp only [G, Equiv.apply_symm_apply]
    exact mem_partitionedBlocks.mpr
      (Or.inl (mem_baseBlockFamily.mpr ⟨e.symm ⟨B, hB⟩, hBeq⟩))
  · simpa using card_partitionedBlocks hG_disj hH_union hH_disj hH_ne
  · intro B hB
    simpa using mem_partitionedBlocks_card hG_disj hH_union hH_disj hH_card hB
  · have hcov := partitionedBlocks_covers (m := 5) hG_disj hH_union (hbiUnion ▸ subset_univ S) hS
    exact ⟨hcov, (exists_card_inter_ge_two_iff_exists_pair _ S).mp hcov⟩

end PairAndParallelClass

/-! ### 3. Main Theorem and Section 4 Verification -/

section MainTheorems

/-- Main theorem (, intersection form): for every `6`-subset `S ⊆ [60]`,
there exists a block `B ∈ explicitBlocks` such that `2 ≤ #(S ∩ B)`. -/
theorem thm_main_inter {S : Finset ℕ} (hS_sub : S ⊆ groundSet) (hS_card : #S = 6) :
    ∃ B ∈ explicitBlocks, 2 ≤ #(S ∩ B) := by
  have hS_sub' : S ⊆ (Finset.univ : Finset (Fin 10)).biUnion baseBlock := by
    rwa [biUnion_baseBlock_eq_groundSet]
  simpa [explicitBlocks_def] using
    partitionedBlocks_covers (m := 5) pairwise_disjoint_baseBlock baseHalf_union_eq hS_sub' hS_card

/-- Main theorem (, full equivalent statement): for every `6`-subset `S ⊆ [60]`,
there exists `B ∈ explicitBlocks` with `2 ≤ #(S ∩ B)`, and equivalently `S` contains a `2`-element
subset `P ⊆ S` contained in some block `B ∈ explicitBlocks`. -/
theorem thm_main {S : Finset ℕ} (hS_sub : S ⊆ groundSet) (hS_card : #S = 6) :
    (∃ B ∈ explicitBlocks, 2 ≤ #(S ∩ B)) ∧
    (∃ P ⊆ S, #P = 2 ∧ ∃ B ∈ explicitBlocks, P ⊆ B) := by
  have hcov := thm_main_inter hS_sub hS_card
  exact ⟨hcov, (exists_card_inter_ge_two_iff_exists_pair explicitBlocks S).mp hcov⟩

/-- Pair form of : every `6`-subset `S ⊆ [60]` contains two distinct elements
`x, y ∈ S` (`x ≠ y`) belonging to a common block `B ∈ explicitBlocks`. -/
theorem thm_main_pair {S : Finset ℕ} (hS_sub : S ⊆ groundSet) (hS_card : #S = 6) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ B ∈ explicitBlocks, {x, y} ⊆ B :=
  (exists_card_inter_ge_two_iff_exists_mem_ne explicitBlocks S).mp (thm_main_inter hS_sub hS_card)

/-- Direct verification for the explicit Section 4 list `sectionFourBlocks`: every `6`-subset
`S ⊆ [60]` meets at least one of the `30` listed blocks in at least `2` points. -/
theorem thm_main_sectionFour {S : Finset ℕ} (hS_sub : S ⊆ groundSet) (hS_card : #S = 6) :
    (∃ B ∈ sectionFourBlocks, 2 ≤ #(S ∩ B)) ∧
    (∃ P ⊆ S, #P = 2 ∧ ∃ B ∈ sectionFourBlocks, P ⊆ B) := by
  simpa [explicitBlocks_eq_sectionFourBlocks] using thm_main hS_sub hS_card

end MainTheorems

/-! ### 4. Johnson Space `J(60, 6)` and `TauCeti.UniformHypergraph` (Section 5) -/

section JohnsonSpaceView

/-- Concrete `60`-element ground type `{x : ℕ // x ∈ Finset.Icc 1 60}` representing `[60]`. -/
abbrev GroundPoint : Type := {x : ℕ // x ∈ Finset.Icc 1 60}

/-- Cardinality of `GroundPoint` is `60`. -/
lemma card_groundPoint : Fintype.card GroundPoint = 60 := by
  rw [Fintype.card_coe, Nat.card_Icc]

/-- Pull back a finite set `B : Finset ℕ` to `Finset GroundPoint`. -/
def groundPointBlock (B : Finset ℕ) : Finset GroundPoint :=
  Finset.univ.filter fun p ↦ p.1 ∈ B

/-- Definitional unfolding of `groundPointBlock`. -/
lemma groundPointBlock_def (B : Finset ℕ) :
    groundPointBlock B = Finset.univ.filter fun p ↦ p.1 ∈ B := by rfl

/-- Membership characterization for `groundPointBlock`. -/
@[simp]
lemma mem_groundPointBlock {B : Finset ℕ} {p : GroundPoint} :
    p ∈ groundPointBlock B ↔ p.1 ∈ B := by
  simp [groundPointBlock_def]

/-- Mapping `groundPointBlock B` back into `ℕ` recovers `B` whenever `B ⊆ groundSet`. -/
lemma image_val_groundPointBlock_eq {B : Finset ℕ} (hB : B ⊆ groundSet) :
    (groundPointBlock B).image Subtype.val = B := by
  ext x
  simp only [mem_image, mem_groundPointBlock, Subtype.exists]
  constructor
  · rintro ⟨a, _, haB, rfl⟩
    exact haB
  · intro hxB
    have hmem : x ∈ Finset.Icc 1 60 := by
      rw [← groundSet_def]
      exact hB hxB
    exact ⟨x, hmem, hxB, rfl⟩

/-- `groundPointBlock` preserves cardinality on subsets of `groundSet`. -/
lemma card_groundPointBlock_of_subset {B : Finset ℕ} (hB : B ⊆ groundSet) :
    #(groundPointBlock B) = #B := by
  conv_rhs => rw [← image_val_groundPointBlock_eq hB]
  rw [card_image_of_injective _ Subtype.val_injective]

/-- `groundPointBlock` commutes with intersection. -/
lemma groundPointBlock_inter (S B : Finset ℕ) :
    groundPointBlock (S ∩ B) = groundPointBlock S ∩ groundPointBlock B := by
  ext p
  simp

/-- Pushing `S : Finset GroundPoint` forward into `ℕ` via `Subtype.val`. -/
def groundPointToNat (S : Finset GroundPoint) : Finset ℕ :=
  S.image Subtype.val

/-- Definitional unfolding of `groundPointToNat`. -/
lemma groundPointToNat_def (S : Finset GroundPoint) :
    groundPointToNat S = S.image Subtype.val := by rfl

/-- `groundPointToNat S` lies inside `groundSet` and preserves cardinality. -/
lemma groundPointToNat_subset (S : Finset GroundPoint) :
    groundPointToNat S ⊆ groundSet := by
  intro x hx
  rw [groundPointToNat_def, mem_image] at hx
  obtain ⟨p, _, rfl⟩ := hx
  rw [groundSet_def]
  exact p.2

/-- Cardinality preservation for `groundPointToNat`. -/
@[simp]
lemma card_groundPointToNat (S : Finset GroundPoint) :
    #(groundPointToNat S) = #S := by
  rw [groundPointToNat_def, card_image_of_injective _ Subtype.val_injective]

/-- `groundPointBlock (groundPointToNat S) = S`. -/
@[simp]
lemma groundPointBlock_groundPointToNat (S : Finset GroundPoint) :
    groundPointBlock (groundPointToNat S) = S := by
  ext p
  simp only [mem_groundPointBlock, groundPointToNat_def, mem_image, Subtype.exists]
  constructor
  · rintro ⟨a, ha, haS, heq⟩
    have : p = ⟨a, ha⟩ := Subtype.ext heq.symm
    exact this ▸ haS
  · intro hp
    exact ⟨p.1, p.2, hp, rfl⟩

/-- `explicitBlocks` packaged as a `6`-uniform hypergraph `TauCeti.UniformHypergraph 6 GroundPoint`.
-/
def explicitHypergraph : TauCeti.UniformHypergraph 6 GroundPoint where
  edges := explicitBlocks.image groundPointBlock
  edge_card B hB := by
    rw [mem_image] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    rw [card_groundPointBlock_of_subset (mem_explicitBlocks_subset_groundSet hB₀),
      mem_explicitBlocks_card hB₀]

/-- Definitional edge set of `explicitHypergraph`. -/
@[simp]
lemma edges_explicitHypergraph :
    explicitHypergraph.edges = explicitBlocks.image groundPointBlock := by rfl

/-- `explicitHypergraph` has `30` hyperedges. -/
theorem card_edges_explicitHypergraph : #explicitHypergraph.edges = 30 := by
  have hinj : Set.InjOn groundPointBlock (explicitBlocks : Set (Finset ℕ)) := by
    intro B₁ hB₁ B₂ hB₂ heq
    have h1 := image_val_groundPointBlock_eq (mem_explicitBlocks_subset_groundSet hB₁)
    have h2 := image_val_groundPointBlock_eq (mem_explicitBlocks_subset_groundSet hB₂)
    rw [← h1, ← h2, heq]
  rw [edges_explicitHypergraph, card_image_of_injOn hinj, card_explicitBlocks]

/-- Every `6`-subset of `GroundPoint` meets some hyperedge of `explicitHypergraph` in at least `2`
points. -/
theorem explicitHypergraph_covers {S : Finset GroundPoint} (hS : #S = 6) :
    ∃ B ∈ explicitHypergraph.edges, 2 ≤ #(S ∩ B) := by
  have hS_nat : #(groundPointToNat S) = 6 := by rw [card_groundPointToNat, hS]
  obtain ⟨B₀, hB₀, hcard⟩ := thm_main_inter (groundPointToNat_subset S) hS_nat
  refine ⟨groundPointBlock B₀, edges_explicitHypergraph ▸ mem_image_of_mem _ hB₀, ?_⟩
  have hsub : groundPointToNat S ∩ B₀ ⊆ groundSet :=
    inter_subset_left.trans (groundPointToNat_subset S)
  rw [← groundPointBlock_groundPointToNat S, ← groundPointBlock_inter,
    card_groundPointBlock_of_subset hsub]
  exact hcard

/-- The `30` blocks of `explicitBlocks` represented as elements of the Johnson slice
`Johnson.Slice GroundPoint 6` (the vertex set of the Johnson space `J(60, 6)`). -/
def explicitJohnsonBlocks : Finset (Johnson.Slice GroundPoint 6) :=
  explicitHypergraph.edges.attach.image fun B ↦ ⟨B.1, explicitHypergraph.edge_card B.1 B.2⟩

/-- Definitional unfolding of `explicitJohnsonBlocks`. -/
lemma explicitJohnsonBlocks_def :
    explicitJohnsonBlocks =
      explicitHypergraph.edges.attach.image
        fun B ↦ ⟨B.1, explicitHypergraph.edge_card B.1 B.2⟩ := by rfl

/-- Membership characterization for `explicitJohnsonBlocks`. -/
@[simp]
lemma mem_explicitJohnsonBlocks {B : Johnson.Slice GroundPoint 6} :
    B ∈ explicitJohnsonBlocks ↔ B.1 ∈ explicitHypergraph.edges := by
  rw [explicitJohnsonBlocks_def, mem_image]
  constructor
  · rintro ⟨⟨E, hE⟩, _, rfl⟩
    exact hE
  · intro hB
    exact ⟨⟨B.1, hB⟩, mem_attach _ _, Subtype.ext rfl⟩

/-- `explicitJohnsonBlocks` has cardinality `30`. -/
theorem card_explicitJohnsonBlocks : #explicitJohnsonBlocks = 30 := by
  have hinj : Function.Injective
      (fun B : explicitHypergraph.edges ↦
        (⟨B.1, explicitHypergraph.edge_card B.1 B.2⟩ : Johnson.Slice GroundPoint 6)) := by
    rintro ⟨B₁, h₁⟩ ⟨B₂, h₂⟩ heq
    have : B₁ = B₂ := congrArg Subtype.val heq
    subst this
    rfl
  rw [explicitJohnsonBlocks_def, card_image_of_injective _ hinj, card_attach,
    card_edges_explicitHypergraph]

/-- Covering-type property in the Johnson space `J(60, 6)` and Johnson graph
`SimpleGraph.johnsonGraph GroundPoint 6` (Section 5): every `6`-subset `S` of `GroundPoint`
meets some block `B ∈ explicitJohnsonBlocks` in at least `2` elements, lying within Johnson
distance `Finset.johnsonDist S.1 B.1 ≤ 4` and graph distance
`(SimpleGraph.johnsonGraph GroundPoint 6).dist S B ≤ 4`. -/
theorem explicitJohnsonBlocks_covers (S : Johnson.Slice GroundPoint 6) :
    ∃ B ∈ explicitJohnsonBlocks,
      2 ≤ #(S.1 ∩ B.1) ∧ Finset.johnsonDist S.1 B.1 ≤ 4 ∧
      (SimpleGraph.johnsonGraph GroundPoint 6).dist S B ≤ 4 := by
  obtain ⟨B, hB, hcard⟩ := explicitHypergraph_covers S.2
  refine ⟨⟨B, explicitHypergraph.edge_card B hB⟩, mem_explicitJohnsonBlocks.mpr hB,
    hcard, ?_, ?_⟩
  · exact (Finset.johnsonDist_le_iff_le_card_inter S.2).mpr (by omega)
  · rw [SimpleGraph.dist_johnsonGraph]
    dsimp only
    omega

/-- Universe-polymorphic Johnson-space and Johnson-graph theorem: on ANY `60`-element finite
type `V`, there exists a `30`-element family `ℱ : Finset (Johnson.Slice V 6)` such that every
`S : Johnson.Slice V 6` meets some `B ∈ ℱ` in at least `2` elements (Johnson distance `≤ 4` in
`SimpleGraph.johnsonGraph V 6`). -/
theorem exists_thirty_blocks_johnson_covering {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 60) :
    ∃ ℱ : Finset (Johnson.Slice V 6), #ℱ = 30 ∧
      ∀ S : Johnson.Slice V 6, ∃ B ∈ ℱ,
        2 ≤ #(S.1 ∩ B.1) ∧ Finset.johnsonDist S.1 B.1 ≤ 4 ∧
        (SimpleGraph.johnsonGraph V 6).dist S B ≤ 4 := by
  let e : GroundPoint ≃ V := Fintype.equivOfCardEq (by rw [card_groundPoint, hV])
  let mapSlice : Johnson.Slice GroundPoint 6 → Johnson.Slice V 6 :=
    fun X ↦ ⟨X.1.map e.toEmbedding, by rw [card_map, X.2]⟩
  have hmap_inj : Function.Injective mapSlice := by
    intro X Y hXY
    apply Subtype.ext
    have hval := congrArg Subtype.val hXY
    exact Finset.map_injective e.toEmbedding hval
  refine ⟨explicitJohnsonBlocks.image mapSlice, ?_, ?_⟩
  · rw [card_image_of_injective _ hmap_inj, card_explicitJohnsonBlocks]
  · intro S
    let S₀ : Johnson.Slice GroundPoint 6 := ⟨S.1.map e.symm.toEmbedding, by rw [card_map, S.2]⟩
    obtain ⟨B₀, hB₀, hcard, _, _⟩ := explicitJohnsonBlocks_covers S₀
    have hS_map : S₀.1.map e.toEmbedding = S.1 := by
      ext v
      simp only [S₀, mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
        simpa using hy
      · intro hv
        exact ⟨e.symm v, ⟨v, hv, rfl⟩, by simp⟩
    have hcard_map : #(S.1 ∩ (mapSlice B₀).1) = #(S₀.1 ∩ B₀.1) := by
      rw [← hS_map]
      simp only [mapSlice, ← Finset.map_inter, card_map]
    refine ⟨mapSlice B₀, mem_image_of_mem _ hB₀, ?_, ?_, ?_⟩
    · omega
    · exact (Finset.johnsonDist_le_iff_le_card_inter S.2).mpr (by omega)
    · rw [SimpleGraph.dist_johnsonGraph]
      omega

end JohnsonSpaceView

end Papers.arxiv_2601_04295
