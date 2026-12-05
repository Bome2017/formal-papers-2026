module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Cunha Gomes, "A 920-block
   explicit construction guaranteeing a triple intersection with every 6-subset of [60]",
   arXiv:2601.06179 (v1), https://arxiv.org/abs/2601.06179. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.JohnsonCovering
public import PaperLib.Combinatorics.SpectralGraph.CompletelyRegular

/-!
# Explicit Pair-Triple 6-Subset Family on [60] and Triple-Intersection Theorem

Formalizes Sections 1–3 of Paulo Henrique Cunha Gomes, *"A 920-block explicit construction
guaranteeing a triple intersection with every 6-subset of [60]"* (`arXiv:2601.06179v1`), under
standard Lean axioms:

1. **Ground set and Johnson covering radius**: `groundSet = Finset.Icc 1 60`,
   `IsTripleIntersectingFamily`, and equivalence with both pointwise distance `≤ 3` and
   (when nonempty) `coveringRadius ≤ 3` in `SimpleGraph.johnsonGraph (↥groundSet) 6`.
2. **Pair-triple construction and base blocks**: disjoint halves `halfA = Finset.Icc 1 30` and
   `halfC = Finset.Icc 31 60`, `15` disjoint pairs (`pairA`, `pairC`), `6`-uniform families
   `blocksA` and `blocksC` of size `Nat.choose 15 3 = 455`, and `10` base blocks `baseBlock m`.
3. **Main theorem, covering radius, and 920-block multiset/superset**: every `6`-subset of
   `groundSet` meets `constructedBlocks` in `≥ 3` elements, `constructedBlocks` has exact
   covering radius `3` in `J(60, 6)`, `constructedBlockMultiset` has size `920` with
   `toFinset = constructedBlocks`, and padding `constructedBlocks` with `10` cross-half `6`-subsets
   yields a `920`-block triple-intersecting set family.

## Formalization Notes

In Section 2 (line 75 of `arXiv:2601.06179v1`), `\mathcal{B} = \mathcal{B}_A \cup \mathcal{B}_C
\cup \{G_1, \dots, G_{10}\}` is stated to have cardinality `455 + 455 + 10 = 920`. Since
`baseBlock m ∈ blocksA` (`1 ≤ m ≤ 5`) and `baseBlock m ∈ blocksC` (`6 ≤ m ≤ 10`),
`#((blocksA ∪ blocksC) ∩ baseBlocks) = 10` (`card_inter_blocksA_union_blocksC_baseBlocks`), so
`#constructedBlocks = 910 ≠ 920`, while `constructedBlockMultiset` has cardinality `920` and
underlying set `constructedBlocks`.
-/

public section

namespace Papers.arxiv_2601_06179

open Finset

/-! ### 1. Ground Set and Johnson Graph Covering-Radius Equivalence -/

/-- The canonical `60`-element ground set `{1, ..., 60}` inside `ℕ`. -/
def groundSet : Finset ℕ := Finset.Icc 1 60

/-- Definitional unfolding of `groundSet`. -/
theorem groundSet_def : groundSet = Finset.Icc 1 60 := by rfl

/-- The ground set `{1, ..., 60}` has cardinality `60`. -/
@[simp]
theorem card_groundSet : #groundSet = 60 := by rw [groundSet_def, Nat.card_Icc]

/-- Membership in `groundSet` characterizes integers `1 ≤ x ≤ 60`. -/
@[simp]
theorem mem_groundSet {x : ℕ} : x ∈ groundSet ↔ 1 ≤ x ∧ x ≤ 60 := Finset.mem_Icc

/-- A family `ℬ` of `6`-subsets of `groundSet` is triple-intersecting if every `6`-subset of
`groundSet` intersects some member of `ℬ` in at least `3` elements. -/
def IsTripleIntersectingFamily (ℬ : Finset (Finset ℕ)) : Prop :=
  Finset.IsInterCovering groundSet 6 3 ℬ

/-- Definitional unfolding of `IsTripleIntersectingFamily`. -/
theorem isTripleIntersectingFamily_def (ℬ : Finset (Finset ℕ)) :
    IsTripleIntersectingFamily ℬ = Finset.IsInterCovering groundSet 6 3 ℬ := by rfl

/-- Characterization of `IsTripleIntersectingFamily` in terms of `6`-subsets of `groundSet`. -/
@[simp, grind =]
theorem isTripleIntersectingFamily_iff {ℬ : Finset (Finset ℕ)} :
    IsTripleIntersectingFamily ℬ ↔
      ℬ ⊆ groundSet.powersetCard 6 ∧
        ∀ S ∈ groundSet.powersetCard 6, ∃ B ∈ ℬ, 3 ≤ #(S ∩ B) := by rfl

/-- Distance between two `6`-subsets `S` and `B` of `groundSet` in `J(60, 6)` equals
`6 - #(S.1 ∩ B.1)`. -/
theorem johnsonGraph_groundSet_dist_eq (S B : {A : Finset ↥groundSet // #A = 6}) :
    (SimpleGraph.johnsonGraph (↥groundSet) 6).dist S B = 6 - #(S.1 ∩ B.1) :=
  SimpleGraph.dist_johnsonGraph S B

/-- A `6`-uniform family `ℬ` on `groundSet` is triple-intersecting iff it covers `J(60, 6)`
within distance `3`. -/
theorem isTripleIntersectingFamily_iff_johnsonGraph_coveringRadius_three
    (ℬ : Finset (Finset ℕ)) :
    IsTripleIntersectingFamily ℬ ↔
      ℬ ⊆ groundSet.powersetCard 6 ∧
        ∀ S : {A : Finset ↥groundSet // #A = 6},
          ∃ B : {A : Finset ↥groundSet // #A = 6},
            B.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ ℬ ∧
              (SimpleGraph.johnsonGraph (↥groundSet) 6).dist S B ≤ 3 := by
  rw [isTripleIntersectingFamily_def, Finset.isInterCovering_iff_johnsonGraph_dist (by omega)]

private lemma exists_lift_six {S : Finset ℕ} (hS_sub : S ⊆ groundSet) (hS_card : #S = 6) :
    ∃ A : {A : Finset ↥groundSet // #A = 6},
      A.1.map ⟨Subtype.val, Subtype.val_injective⟩ = S := by
  refine ⟨⟨S.attach.map ⟨fun x ↦ ⟨x.1, hS_sub x.2⟩,
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, by simpa using hS_card⟩, ?_⟩
  ext x
  simp only [Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨_, ⟨b, hab⟩, hax⟩ ↦ (congrArg Subtype.val hab ▸ hax) ▸ b.2,
    fun hx ↦ ⟨⟨x, hS_sub hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩⟩

/-- A family `ℬ` of subsets of `groundSet` is triple-intersecting iff
`ℬ ⊆ groundSet.powersetCard 6`, `ℬ` is nonempty, and its lifted code has covering radius `≤ 3` in
`J(60, 6)`. -/
theorem isTripleIntersectingFamily_iff_coveringRadius_le_three
    (ℬ : Finset (Finset ℕ)) :
    IsTripleIntersectingFamily ℬ ↔
      ℬ ⊆ groundSet.powersetCard 6 ∧ ℬ.Nonempty ∧
        (SimpleGraph.johnsonGraph (↥groundSet) 6).coveringRadius
          {B : {A : Finset ↥groundSet // #A = 6} |
            B.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ ℬ} ≤ 3 := by
  rw [isTripleIntersectingFamily_iff_johnsonGraph_coveringRadius_three]
  set G := SimpleGraph.johnsonGraph (↥groundSet) 6
  set C : Set {A : Finset ↥groundSet // #A = 6} :=
    {B | B.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ ℬ}
  have hG : G.Connected := SimpleGraph.connected_johnsonGraph (by simp)
  refine and_congr_right fun hℬ ↦ ⟨fun hcov ↦ ?_, fun ⟨⟨B₀, hB₀⟩, hcr⟩ S ↦ ?_⟩
  · obtain ⟨B₀, hB₀, _⟩ := hcov hG.nonempty.some
    have hC : C.Nonempty := ⟨B₀, hB₀⟩
    refine ⟨⟨_, hB₀⟩, SimpleGraph.coveringRadius_def G C ▸ Finset.sup_le fun S _ ↦ ?_⟩
    obtain ⟨B, hB, hdist⟩ := hcov S
    have hle : G.codeDist C S ≤ 3 :=
      (iInf₂_le B hB).trans ((hG S B).coe_dist_eq_edist ▸ Nat.cast_le.mpr hdist)
    obtain ⟨k, hk⟩ :=
      ENat.ne_top_iff_exists.mp (SimpleGraph.codeDist_ne_top_of_nonempty_of_connected hG hC S)
    simpa [← hk] using hle
  · obtain ⟨hB₀_sub, hB₀_card⟩ := Finset.mem_powersetCard.mp (hℬ hB₀)
    obtain ⟨B₁, hB₁⟩ := exists_lift_six hB₀_sub hB₀_card
    have hC : C.Nonempty := ⟨B₁, by simpa [C, hB₁] using hB₀⟩
    obtain ⟨B, hB, hSB⟩ := SimpleGraph.exists_mem_code_edist_eq_codeDist hG hC S
    refine ⟨B, hB, Nat.cast_le (α := ℕ∞).mp ?_⟩
    calc (G.dist S B : ℕ∞) = G.edist S B := (hG S B).coe_dist_eq_edist
      _ = G.codeDist C S := hSB
      _ ≤ G.coveringRadius C := SimpleGraph.codeDist_le_coveringRadius hG hC S
      _ ≤ 3 := Nat.cast_le.mpr hcr

/-! ### 2. Halves, Pairs, and Pair-Triple Families -/

/-- The lower half `{1, ..., 30}` of `groundSet`. -/
def halfA : Finset ℕ := Finset.Icc 1 30

/-- Definitional unfolding of `halfA`. -/
theorem halfA_def : halfA = Finset.Icc 1 30 := by rfl

/-- `halfA` has cardinality `30`. -/
@[simp]
theorem card_halfA : #halfA = 30 := by rw [halfA_def, Nat.card_Icc]

/-- The upper half `{31, ..., 60}` of `groundSet`. -/
def halfC : Finset ℕ := Finset.Icc 31 60

/-- Definitional unfolding of `halfC`. -/
theorem halfC_def : halfC = Finset.Icc 31 60 := by rfl

/-- `halfC` has cardinality `30`. -/
@[simp]
theorem card_halfC : #halfC = 30 := by rw [halfC_def, Nat.card_Icc]

/-- The halves `halfA` and `halfC` are disjoint. -/
theorem disjoint_halfA_halfC : Disjoint halfA halfC :=
  Finset.disjoint_left.mpr fun _ hxA hxC ↦ by
    simp only [halfA_def, halfC_def, Finset.mem_Icc] at hxA hxC; omega

/-- The halves `halfA` and `halfC` cover `groundSet`. -/
theorem halfA_union_halfC : halfA ∪ halfC = groundSet := by
  ext x; simp only [halfA_def, halfC_def, groundSet_def, Finset.mem_union, Finset.mem_Icc]; omega

private lemma shiftedPair_subset_Icc (offset : ℕ) {i : ℕ} (hi : i ∈ Finset.Icc 1 15) :
    ({offset + 2 * i - 1, offset + 2 * i} : Finset ℕ) ⊆
      Finset.Icc (offset + 1) (offset + 30) := fun _ hx ↦ by
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hi hx ⊢; omega

private lemma disjoint_shiftedPair (offset : ℕ) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) :
    Disjoint ({offset + 2 * i - 1, offset + 2 * i} : Finset ℕ)
      {offset + 2 * j - 1, offset + 2 * j} :=
  Finset.disjoint_left.mpr fun _ hxi hxj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxi hxj; omega

private lemma shiftedPair_injOn (offset : ℕ) :
    Set.InjOn (fun i ↦ ({offset + 2 * i - 1, offset + 2 * i} : Finset ℕ))
      (Finset.Icc 1 15 : Set ℕ) := by
  intro i hi j hj heq; dsimp only at heq; by_contra hij
  have hmem : offset + 2 * i ∈ ({offset + 2 * i - 1, offset + 2 * i} : Finset ℕ) := by simp
  exact Finset.disjoint_left.mp (disjoint_shiftedPair offset
    (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1 hij) hmem (heq ▸ hmem)

private lemma pairwiseDisjoint_shiftedPair (offset : ℕ) :
    (((Finset.Icc 1 15).image fun i ↦
      ({offset + 2 * i - 1, offset + 2 * i} : Finset ℕ)) : Set (Finset ℕ)).PairwiseDisjoint
      id := by
  intro P hP Q hQ hPQ
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hQ
  exact disjoint_shiftedPair offset (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1
    fun h ↦ hPQ (congrArg (fun k ↦ ({offset + 2 * k - 1, offset + 2 * k} : Finset ℕ)) h)

private lemma biUnion_shiftedPair (offset : ℕ) :
    ((Finset.Icc 1 15).image fun i ↦
      ({offset + 2 * i - 1, offset + 2 * i} : Finset ℕ)).biUnion id =
      Finset.Icc (offset + 1) (offset + 30) := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc, id_eq]
  refine ⟨fun ⟨_, ⟨i, ⟨_, _⟩, rfl⟩, hx⟩ ↦ ?_, fun ⟨_, _⟩ ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega
  · refine ⟨{offset + 2 * ((x - offset + 1) / 2) - 1, offset + 2 * ((x - offset + 1) / 2)},
      ⟨(x - offset + 1) / 2, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- The `i`-th consecutive pair `{2 * i - 1, 2 * i}` in `halfA`. -/
def pairA (i : ℕ) : Finset ℕ := {2 * i - 1, 2 * i}

/-- Definitional unfolding of `pairA`. -/
theorem pairA_def (i : ℕ) : pairA i = {2 * i - 1, 2 * i} := by rfl

private lemma pairA_eq_shiftedPair :
    pairA = fun i ↦ ({0 + 2 * i - 1, 0 + 2 * i} : Finset ℕ) := by
  funext i; simp [pairA_def]

/-- For `1 ≤ i`, `pairA i` has cardinality `2`. -/
theorem card_pairA {i : ℕ} (hi : 1 ≤ i) : #(pairA i) = 2 := by
  rw [pairA_def, Finset.card_pair (by omega)]

/-- For `i ∈ Finset.Icc 1 15`, `pairA i ⊆ halfA`. -/
theorem pairA_subset_halfA {i : ℕ} (hi : i ∈ Finset.Icc 1 15) : pairA i ⊆ halfA := by
  rw [pairA_eq_shiftedPair, halfA_def]; exact shiftedPair_subset_Icc 0 hi

/-- Distinct indices `i, j ≥ 1` yield disjoint pairs `pairA i` and `pairA j`. -/
theorem disjoint_pairA {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) :
    Disjoint (pairA i) (pairA j) := by
  rw [pairA_eq_shiftedPair]; exact disjoint_shiftedPair 0 hi hj hij

/-- The `j`-th consecutive pair `{30 + 2 * j - 1, 30 + 2 * j}` in `halfC`. -/
def pairC (j : ℕ) : Finset ℕ := {30 + 2 * j - 1, 30 + 2 * j}

/-- Definitional unfolding of `pairC`. -/
theorem pairC_def (j : ℕ) : pairC j = {30 + 2 * j - 1, 30 + 2 * j} := by rfl

/-- For `1 ≤ j`, `pairC j` has cardinality `2`. -/
theorem card_pairC {j : ℕ} (hj : 1 ≤ j) : #(pairC j) = 2 := by
  rw [pairC_def, Finset.card_pair (by omega)]

/-- For `j ∈ Finset.Icc 1 15`, `pairC j ⊆ halfC`. -/
theorem pairC_subset_halfC {j : ℕ} (hj : j ∈ Finset.Icc 1 15) : pairC j ⊆ halfC := by
  rw [pairC_def, halfC_def]; exact shiftedPair_subset_Icc 30 hj

/-- Distinct indices `i, j ≥ 1` yield disjoint pairs `pairC i` and `pairC j`. -/
theorem disjoint_pairC {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) :
    Disjoint (pairC i) (pairC j) := by
  rw [pairC_def]; exact disjoint_shiftedPair 30 hi hj hij

/-- The `15`-element family of consecutive pairs partitioning `halfA`. -/
def pairsAFamily : Finset (Finset ℕ) := (Finset.Icc 1 15).image pairA

/-- Definitional unfolding of `pairsAFamily`. -/
theorem pairsAFamily_def : pairsAFamily = (Finset.Icc 1 15).image pairA := by rfl

private lemma pairA_injOn : Set.InjOn pairA (Finset.Icc 1 15 : Set ℕ) :=
  pairA_eq_shiftedPair ▸ shiftedPair_injOn 0

/-- `pairsAFamily` has cardinality `15`. -/
@[simp]
theorem card_pairsAFamily : #pairsAFamily = 15 := by
  rw [pairsAFamily_def, Finset.card_image_of_injOn pairA_injOn, Nat.card_Icc]

/-- The pairs in `pairsAFamily` are pairwise disjoint. -/
theorem pairwiseDisjoint_pairsAFamily :
    (pairsAFamily : Set (Finset ℕ)).PairwiseDisjoint id := by
  rw [pairsAFamily_def, pairA_eq_shiftedPair]; exact pairwiseDisjoint_shiftedPair 0

/-- The union of all pairs in `pairsAFamily` equals `halfA`. -/
theorem biUnion_pairsAFamily : pairsAFamily.biUnion id = halfA := by
  rw [pairsAFamily_def, halfA_def, pairA_eq_shiftedPair]; exact biUnion_shiftedPair 0

/-- The `15`-element family of consecutive pairs partitioning `halfC`. -/
def pairsCFamily : Finset (Finset ℕ) := (Finset.Icc 1 15).image pairC

/-- Definitional unfolding of `pairsCFamily`. -/
theorem pairsCFamily_def : pairsCFamily = (Finset.Icc 1 15).image pairC := by rfl

private lemma pairC_injOn : Set.InjOn pairC (Finset.Icc 1 15 : Set ℕ) := shiftedPair_injOn 30

/-- `pairsCFamily` has cardinality `15`. -/
@[simp]
theorem card_pairsCFamily : #pairsCFamily = 15 := by
  rw [pairsCFamily_def, Finset.card_image_of_injOn pairC_injOn, Nat.card_Icc]

/-- The pairs in `pairsCFamily` are pairwise disjoint. -/
theorem pairwiseDisjoint_pairsCFamily :
    (pairsCFamily : Set (Finset ℕ)).PairwiseDisjoint id := by
  rw [pairsCFamily_def]; exact pairwiseDisjoint_shiftedPair 30

/-- The union of all pairs in `pairsCFamily` equals `halfC`. -/
theorem biUnion_pairsCFamily : pairsCFamily.biUnion id = halfC := by
  rw [pairsCFamily_def, halfC_def]; exact biUnion_shiftedPair 30

/-- The family of unions `pairA i ∪ pairA j ∪ pairA k` for `1 ≤ i < j < k ≤ 15`. -/
def blocksA : Finset (Finset ℕ) :=
  (((Finset.Icc 1 15 ×ˢ Finset.Icc 1 15) ×ˢ Finset.Icc 1 15).filter
      (fun p ↦ p.1.1 < p.1.2 ∧ p.1.2 < p.2)).image
    (fun p ↦ pairA p.1.1 ∪ pairA p.1.2 ∪ pairA p.2)

/-- Definitional unfolding of `blocksA`. -/
theorem blocksA_def :
    blocksA = (((Finset.Icc 1 15 ×ˢ Finset.Icc 1 15) ×ˢ Finset.Icc 1 15).filter
        (fun p ↦ p.1.1 < p.1.2 ∧ p.1.2 < p.2)).image
      (fun p ↦ pairA p.1.1 ∪ pairA p.1.2 ∪ pairA p.2) := by rfl

attribute [irreducible] blocksA

/-- The family of unions `pairC i ∪ pairC j ∪ pairC k` for `1 ≤ i < j < k ≤ 15`. -/
def blocksC : Finset (Finset ℕ) :=
  (((Finset.Icc 1 15 ×ˢ Finset.Icc 1 15) ×ˢ Finset.Icc 1 15).filter
      (fun p ↦ p.1.1 < p.1.2 ∧ p.1.2 < p.2)).image
    (fun p ↦ pairC p.1.1 ∪ pairC p.1.2 ∪ pairC p.2)

/-- Definitional unfolding of `blocksC`. -/
theorem blocksC_def :
    blocksC = (((Finset.Icc 1 15 ×ˢ Finset.Icc 1 15) ×ˢ Finset.Icc 1 15).filter
        (fun p ↦ p.1.1 < p.1.2 ∧ p.1.2 < p.2)).image
      (fun p ↦ pairC p.1.1 ∪ pairC p.1.2 ∪ pairC p.2) := by rfl

attribute [irreducible] blocksC

private lemma exists_ordered_triple_union (f : ℕ → Finset ℕ) {I : Finset ℕ} {a b c : ℕ}
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ i ∈ I, ∃ j ∈ I, ∃ k ∈ I, i < j ∧ j < k ∧ f i ∪ f j ∪ f k = f a ∪ f b ∪ f c := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact ⟨a, ha, b, hb, c, hc, h1, h3, rfl⟩
  · exact ⟨a, ha, c, hc, b, hb, h2, h3, by ac_rfl⟩
  · omega
  · exact ⟨c, hc, a, ha, b, hb, h2, h1, by ac_rfl⟩
  · exact ⟨b, hb, a, ha, c, hc, h1, h2, by ac_rfl⟩
  · omega
  · exact ⟨b, hb, c, hc, a, ha, h3, h2, by ac_rfl⟩
  · exact ⟨c, hc, b, hb, a, ha, h3, h1, by ac_rfl⟩

private lemma image_ordered_triples_eq_pairTriples (f : ℕ → Finset ℕ)
    (hf_inj : Set.InjOn f (Finset.Icc 1 15 : Set ℕ)) :
    (((Finset.Icc 1 15 ×ˢ Finset.Icc 1 15) ×ˢ Finset.Icc 1 15).filter
        (fun p ↦ p.1.1 < p.1.2 ∧ p.1.2 < p.2)).image
      (fun p ↦ f p.1.1 ∪ f p.1.2 ∪ f p.2) =
        Finset.pairTriples ((Finset.Icc 1 15).image f) := by
  ext B
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_pairTriples]
  constructor
  · rintro ⟨⟨⟨i, j⟩, k⟩, ⟨⟨⟨hi, hj⟩, hk⟩, hij, hjk⟩, rfl⟩
    have hfij : f i ≠ f j := fun h ↦ hij.ne (hf_inj hi hj h)
    have hfik : f i ≠ f k := fun h ↦ (hij.trans hjk).ne (hf_inj hi hk h)
    have hfjk : f j ≠ f k := fun h ↦ hjk.ne (hf_inj hj hk h)
    refine ⟨{f i, f j, f k}, Finset.mem_powersetCard.mpr ⟨fun Q hQ ↦ ?_, ?_⟩,
      by simp [Finset.union_assoc]⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem f ‹_›
    · rw [Finset.card_insert_of_notMem (by simp [hfij, hfik]),
        Finset.card_insert_of_notMem (by simp [hfjk]), Finset.card_singleton]
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨Q₁, Q₂, Q₃, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hTcard
    have hQ₁ : Q₁ ∈ T := hTeq ▸ by simp
    have hQ₂ : Q₂ ∈ T := hTeq ▸ by simp
    have hQ₃ : Q₃ ∈ T := hTeq ▸ by simp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hTsub hQ₁)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (hTsub hQ₂)
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (hTsub hQ₃)
    obtain ⟨i, hi, j, hj, k, hk, hij, hjk, heq⟩ := exists_ordered_triple_union f ha hb hc
      (fun h ↦ h12 (congrArg f h)) (fun h ↦ h13 (congrArg f h)) (fun h ↦ h23 (congrArg f h))
    refine ⟨((i, j), k), ⟨⟨⟨hi, hj⟩, hk⟩, hij, hjk⟩, ?_⟩
    subst hTeq; simpa [Finset.union_assoc] using heq

/-- `blocksA` coincides with `Finset.pairTriples pairsAFamily`. -/
theorem blocksA_eq_pairTriples : blocksA = Finset.pairTriples pairsAFamily := by
  rw [blocksA_def, pairsAFamily_def]; exact image_ordered_triples_eq_pairTriples pairA pairA_injOn

/-- `blocksC` coincides with `Finset.pairTriples pairsCFamily`. -/
theorem blocksC_eq_pairTriples : blocksC = Finset.pairTriples pairsCFamily := by
  rw [blocksC_def, pairsCFamily_def]; exact image_ordered_triples_eq_pairTriples pairC pairC_injOn

/-- Every block in `blocksA` is a `6`-element subset of `halfA`. -/
theorem blocksA_subset_powersetCard : blocksA ⊆ halfA.powersetCard 6 := by
  rw [blocksA_eq_pairTriples]
  refine Finset.pairTriples_subset_powersetCard (fun Q hQ ↦ ?_) pairwiseDisjoint_pairsAFamily
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hQ
  exact ⟨pairA_subset_halfA hi, card_pairA (Finset.mem_Icc.mp hi).1⟩

/-- Every block in `blocksC` is a `6`-element subset of `halfC`. -/
theorem blocksC_subset_powersetCard : blocksC ⊆ halfC.powersetCard 6 := by
  rw [blocksC_eq_pairTriples]
  refine Finset.pairTriples_subset_powersetCard (fun Q hQ ↦ ?_) pairwiseDisjoint_pairsCFamily
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hQ
  exact ⟨pairC_subset_halfC hj, card_pairC (Finset.mem_Icc.mp hj).1⟩

/-- Every block in `blocksA` has cardinality `6`. -/
theorem card_block_of_mem_blocksA {B : Finset ℕ} (hB : B ∈ blocksA) : #B = 6 :=
  (Finset.mem_powersetCard.mp (blocksA_subset_powersetCard hB)).2

/-- Every block in `blocksC` has cardinality `6`. -/
theorem card_block_of_mem_blocksC {B : Finset ℕ} (hB : B ∈ blocksC) : #B = 6 :=
  (Finset.mem_powersetCard.mp (blocksC_subset_powersetCard hB)).2

private lemma card_pairTriples_image (f : ℕ → Finset ℕ)
    (hcard : ∀ i ∈ Finset.Icc 1 15, #(f i) = 2)
    (hpw : (((Finset.Icc 1 15).image f : Finset (Finset ℕ)) :
      Set (Finset ℕ)).PairwiseDisjoint id)
    (himg : #((Finset.Icc 1 15).image f) = 15) :
    #(Finset.pairTriples ((Finset.Icc 1 15).image f)) = Nat.choose 15 3 := by
  rw [Finset.card_pairTriples_eq _ hpw, himg]
  intro Q hQ; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hQ; exact hcard i hi

private lemma choose_15_3_eq : Nat.choose 15 3 = 455 := by decide

/-- `blocksA` has cardinality `Nat.choose 15 3`. -/
theorem card_blocksA_eq_choose : #blocksA = Nat.choose 15 3 := by
  rw [blocksA_eq_pairTriples, pairsAFamily_def]
  exact card_pairTriples_image pairA (fun _ hi ↦ card_pairA (Finset.mem_Icc.mp hi).1)
    (pairsAFamily_def ▸ pairwiseDisjoint_pairsAFamily) (pairsAFamily_def ▸ card_pairsAFamily)

/-- `blocksA` has exact cardinality `455`. -/
@[simp]
theorem card_blocksA : #blocksA = 455 := by rw [card_blocksA_eq_choose, choose_15_3_eq]

/-- `blocksC` has cardinality `Nat.choose 15 3`. -/
theorem card_blocksC_eq_choose : #blocksC = Nat.choose 15 3 := by
  rw [blocksC_eq_pairTriples, pairsCFamily_def]
  exact card_pairTriples_image pairC (fun _ hj ↦ card_pairC (Finset.mem_Icc.mp hj).1)
    (pairsCFamily_def ▸ pairwiseDisjoint_pairsCFamily) (pairsCFamily_def ▸ card_pairsCFamily)

/-- `blocksC` has exact cardinality `455`. -/
@[simp]
theorem card_blocksC : #blocksC = 455 := by rw [card_blocksC_eq_choose, choose_15_3_eq]

/-- The families `blocksA` and `blocksC` are disjoint. -/
theorem disjoint_blocksA_blocksC : Disjoint blocksA blocksC := by
  refine Finset.disjoint_left.mpr fun B hBA hBC ↦ ?_
  have hsubA : B ⊆ halfA := (Finset.mem_powersetCard.mp (blocksA_subset_powersetCard hBA)).1
  have hsubC : B ⊆ halfC := (Finset.mem_powersetCard.mp (blocksC_subset_powersetCard hBC)).1
  have hcard : #B = 6 := card_block_of_mem_blocksA hBA
  have hemp : B = ∅ := Finset.subset_empty.mp fun x hx ↦
    (Finset.disjoint_left.mp disjoint_halfA_halfC (hsubA hx) (hsubC hx)).elim
  rw [hemp, Finset.card_empty] at hcard; omega

/-! ### 3. Base Blocks, Combined Family, Multiset, and Cardinality Analysis -/

/-- The `m`-th consecutive `6`-element base block `{6 * m - 5, ..., 6 * m}`. -/
def baseBlock (m : ℕ) : Finset ℕ := Finset.Icc (6 * m - 5) (6 * m)

/-- Definitional unfolding of `baseBlock`. -/
theorem baseBlock_def (m : ℕ) : baseBlock m = Finset.Icc (6 * m - 5) (6 * m) := by rfl

/-- For `1 ≤ m`, `baseBlock m` has cardinality `6`. -/
theorem card_baseBlock {m : ℕ} (hm : 1 ≤ m) : #(baseBlock m) = 6 := by
  rw [baseBlock_def, Nat.card_Icc]; omega

/-- For `m ∈ Finset.Icc 1 10`, `baseBlock m ⊆ groundSet`. -/
theorem baseBlock_subset_groundSet {m : ℕ} (hm : m ∈ Finset.Icc 1 10) :
    baseBlock m ⊆ groundSet := fun _ hx ↦ by
  simp only [baseBlock_def, groundSet_def, Finset.mem_Icc] at hm hx ⊢; omega

/-- Distinct indices `m, n ≥ 1` yield disjoint base blocks `baseBlock m` and `baseBlock n`. -/
theorem disjoint_baseBlock {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n) :
    Disjoint (baseBlock m) (baseBlock n) :=
  Finset.disjoint_left.mpr fun _ hxm hxn ↦ by
    simp only [baseBlock_def, Finset.mem_Icc] at hxm hxn; omega

/-- The family of `10` consecutive base blocks partitioning `groundSet`. -/
def baseBlocks : Finset (Finset ℕ) := (Finset.Icc 1 10).image baseBlock

/-- Definitional unfolding of `baseBlocks`. -/
theorem baseBlocks_def : baseBlocks = (Finset.Icc 1 10).image baseBlock := by rfl

private lemma baseBlock_injOn : Set.InjOn baseBlock (Finset.Icc 1 10 : Set ℕ) := by
  intro m hm n hn heq; by_contra hmn
  have hmem : 6 * m ∈ baseBlock m := by simp only [baseBlock_def, Finset.mem_Icc]; omega
  exact Finset.disjoint_left.mp (disjoint_baseBlock
    (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hn).1 hmn) hmem (heq ▸ hmem)

/-- `baseBlocks` has cardinality `10`. -/
@[simp]
theorem card_baseBlocks : #baseBlocks = 10 := by
  rw [baseBlocks_def, Finset.card_image_of_injOn baseBlock_injOn, Nat.card_Icc]

/-- The `10` base blocks in `baseBlocks` are pairwise disjoint. -/
theorem pairwiseDisjoint_baseBlocks : (baseBlocks : Set (Finset ℕ)).PairwiseDisjoint id := by
  intro G hG H hH hGH
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hG
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hH
  exact disjoint_baseBlock (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hn).1
    fun h ↦ hGH (congrArg baseBlock h)

/-- The union of the `10` base blocks in `baseBlocks` equals `groundSet`. -/
theorem biUnion_baseBlocks : baseBlocks.biUnion id = groundSet := by
  ext x; simp only [baseBlocks_def, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc, id_eq,
    groundSet_def]
  refine ⟨fun ⟨_, ⟨m, ⟨_, _⟩, rfl⟩, hx⟩ ↦ ?_, fun ⟨_, _⟩ ↦ ?_⟩
  · simp only [baseBlock_def, Finset.mem_Icc] at hx; omega
  · refine ⟨baseBlock ((x + 5) / 6), ⟨(x + 5) / 6, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
    simp only [baseBlock_def, Finset.mem_Icc]; omega

/-- For `1 ≤ m ≤ 5`, `baseBlock m` is the union of three consecutive `pairA` pairs. -/
theorem baseBlock_eq_union_pairA {m : ℕ} (hm : m ∈ Finset.Icc 1 5) :
    baseBlock m = pairA (3 * m - 2) ∪ pairA (3 * m - 1) ∪ pairA (3 * m) := by
  ext x; simp only [baseBlock_def, pairA_def, Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hm ⊢; omega

/-- Every base block `baseBlock m` with `1 ≤ m ≤ 5` already belongs to `blocksA`. -/
theorem baseBlock_mem_blocksA {m : ℕ} (hm : m ∈ Finset.Icc 1 5) : baseBlock m ∈ blocksA := by
  rw [baseBlock_eq_union_pairA hm, blocksA_def, Finset.mem_image]
  simp only [Finset.mem_Icc] at hm
  refine ⟨((3 * m - 2, 3 * m - 1), 3 * m), ?_, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- For `6 ≤ m ≤ 10`, `baseBlock m` is the union of three consecutive `pairC` pairs. -/
theorem baseBlock_eq_union_pairC {m : ℕ} (hm : m ∈ Finset.Icc 6 10) :
    baseBlock m = pairC (3 * (m - 5) - 2) ∪ pairC (3 * (m - 5) - 1) ∪ pairC (3 * (m - 5)) := by
  ext x; simp only [baseBlock_def, pairC_def, Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hm ⊢; omega

/-- Every base block `baseBlock m` with `6 ≤ m ≤ 10` already belongs to `blocksC`. -/
theorem baseBlock_mem_blocksC {m : ℕ} (hm : m ∈ Finset.Icc 6 10) : baseBlock m ∈ blocksC := by
  rw [baseBlock_eq_union_pairC hm, blocksC_def, Finset.mem_image]
  simp only [Finset.mem_Icc] at hm
  refine ⟨((3 * (m - 5) - 2, 3 * (m - 5) - 1), 3 * (m - 5)), ?_, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- The constructed block family `blocksA ∪ blocksC ∪ baseBlocks`. -/
def constructedBlocks : Finset (Finset ℕ) := blocksA ∪ blocksC ∪ baseBlocks

/-- Definitional unfolding of `constructedBlocks`. -/
theorem constructedBlocks_def : constructedBlocks = blocksA ∪ blocksC ∪ baseBlocks := by rfl

attribute [irreducible] constructedBlocks

/-- All ten base blocks lie inside `blocksA ∪ blocksC`. -/
theorem baseBlocks_subset_blocksA_union_blocksC : baseBlocks ⊆ blocksA ∪ blocksC := by
  intro B hB; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hB; simp only [Finset.mem_Icc] at hm
  by_cases hm5 : m ≤ 5
  · exact Finset.mem_union_left _ (baseBlock_mem_blocksA (Finset.mem_Icc.mpr ⟨hm.1, hm5⟩))
  · exact Finset.mem_union_right _ (baseBlock_mem_blocksC (Finset.mem_Icc.mpr ⟨by omega, hm.2⟩))

/-- Because `baseBlocks ⊆ blocksA ∪ blocksC`, `constructedBlocks` reduces to `blocksA ∪ blocksC`. -/
theorem constructedBlocks_eq_blocksA_union_blocksC : constructedBlocks = blocksA ∪ blocksC := by
  rw [constructedBlocks_def, Finset.union_eq_left.mpr baseBlocks_subset_blocksA_union_blocksC]

/-- The overlap `(blocksA ∪ blocksC) ∩ baseBlocks` has cardinality `10`. -/
theorem card_inter_blocksA_union_blocksC_baseBlocks :
    #((blocksA ∪ blocksC) ∩ baseBlocks) = 10 := by
  rw [Finset.inter_eq_right.mpr baseBlocks_subset_blocksA_union_blocksC, card_baseBlocks]

/-- The exact cardinality of `constructedBlocks` is `910`. -/
theorem card_constructedBlocks : #constructedBlocks = 910 := by
  rw [constructedBlocks_eq_blocksA_union_blocksC,
    Finset.card_union_of_disjoint disjoint_blocksA_blocksC, card_blocksA, card_blocksC]

/-- Disproof of the literal `920`-block union cardinality claim: `#constructedBlocks ≠ 920`. -/
theorem card_constructedBlocks_ne_920 : #constructedBlocks ≠ 920 := by
  rw [card_constructedBlocks]; omega

/-- The constructed family satisfies `#constructedBlocks ≤ 920`. -/
theorem card_constructedBlocks_le_920 : #constructedBlocks ≤ 920 := by
  rw [card_constructedBlocks]; omega

/-- Every block in `constructedBlocks` is a `6`-element subset of `groundSet`. -/
theorem constructedBlocks_subset_powersetCard :
    constructedBlocks ⊆ groundSet.powersetCard 6 := by
  rw [constructedBlocks_eq_blocksA_union_blocksC]
  exact Finset.union_subset
    (blocksA_subset_powersetCard.trans
      (Finset.powersetCard_mono (halfA_union_halfC ▸ Finset.subset_union_left)))
    (blocksC_subset_powersetCard.trans
      (Finset.powersetCard_mono (halfA_union_halfC ▸ Finset.subset_union_right)))

/-- The multiset sum `blocksA.val + blocksC.val + baseBlocks.val`, counting the `10` duplicated
base blocks with multiplicity `2`. -/
def constructedBlockMultiset : Multiset (Finset ℕ) :=
  blocksA.val + blocksC.val + baseBlocks.val

/-- Definitional unfolding of `constructedBlockMultiset`. -/
theorem constructedBlockMultiset_def :
    constructedBlockMultiset = blocksA.val + blocksC.val + baseBlocks.val := by rfl

/-- The multiset `constructedBlockMultiset` has cardinality `920`. -/
theorem card_constructedBlockMultiset : constructedBlockMultiset.card = 920 := by
  rw [constructedBlockMultiset_def, Multiset.card_add, Multiset.card_add,
    ← Finset.card_def, ← Finset.card_def, ← Finset.card_def,
    card_blocksA, card_blocksC, card_baseBlocks]

/-- Deduplicating `constructedBlockMultiset` recovers `constructedBlocks`. -/
theorem constructedBlockMultiset_toFinset :
    constructedBlockMultiset.toFinset = constructedBlocks := by
  ext x
  simp only [constructedBlockMultiset_def, constructedBlocks_def, Multiset.mem_toFinset,
    Multiset.mem_add, Finset.mem_val, Finset.mem_union]

/-! ### 4. Main Triple-Intersection Theorem, Covering Radius, and 920-Block Families -/

/-- `constructedBlocks` is a triple-intersecting family of `6`-subsets of `groundSet`. -/
theorem isTripleIntersectingFamily_constructedBlocks :
    IsTripleIntersectingFamily constructedBlocks := by
  rw [isTripleIntersectingFamily_def, constructedBlocks_eq_blocksA_union_blocksC,
    blocksA_eq_pairTriples, blocksC_eq_pairTriples]
  refine (Finset.isInterCovering_pairTriples_union disjoint_halfA_halfC halfA_union_halfC.symm
    ?_ pairwiseDisjoint_pairsAFamily biUnion_pairsAFamily (by rw [card_pairsAFamily]; omega)
    ?_ pairwiseDisjoint_pairsCFamily biUnion_pairsCFamily (by rw [card_pairsCFamily]; omega)).1
  · intro Q hQ; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hQ
    exact card_pairA (Finset.mem_Icc.mp hi).1
  · intro Q hQ; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hQ
    exact card_pairC (Finset.mem_Icc.mp hj).1

private lemma card_inter_oddSix_shiftedPair_le_one (k m : ℕ) :
    #({1, 3, 5, 31, 33, 35} ∩ ({2 * k + 2 * m - 1, 2 * k + 2 * m} : Finset ℕ)) ≤ 1 := by
  refine (Finset.card_le_card
    (s := {1, 3, 5, 31, 33, 35} ∩ ({2 * k + 2 * m - 1, 2 * k + 2 * m} : Finset ℕ))
    (t := {2 * k + 2 * m - 1}) fun x hx ↦ ?_).trans_eq (Finset.card_singleton _)
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; omega

private lemma card_inter_oddSix_union_le_three {f : ℕ → Finset ℕ}
    (hf : ∀ m, #({1, 3, 5, 31, 33, 35} ∩ f m) ≤ 1) (i j k : ℕ) :
    #({1, 3, 5, 31, 33, 35} ∩ (f i ∪ f j ∪ f k)) ≤ 3 := by
  rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left]
  have h1 := Finset.card_union_le
    (({1, 3, 5, 31, 33, 35} ∩ f i) ∪ ({1, 3, 5, 31, 33, 35} ∩ f j))
    ({1, 3, 5, 31, 33, 35} ∩ f k)
  have h2 := Finset.card_union_le ({1, 3, 5, 31, 33, 35} ∩ f i) ({1, 3, 5, 31, 33, 35} ∩ f j)
  have hi := hf i; have hj := hf j; have hk := hf k
  omega

private lemma card_inter_oddSix_constructedBlocks {B : Finset ℕ} (hB : B ∈ constructedBlocks) :
    #({1, 3, 5, 31, 33, 35} ∩ B) ≤ 3 := by
  rw [constructedBlocks_eq_blocksA_union_blocksC, Finset.mem_union] at hB
  rcases hB with hA | hC
  · rw [blocksA_def, Finset.mem_image] at hA; obtain ⟨⟨⟨i, j⟩, k⟩, _, rfl⟩ := hA
    exact card_inter_oddSix_union_le_three
      (fun m ↦ by simpa [pairA_def] using card_inter_oddSix_shiftedPair_le_one 0 m) i j k
  · rw [blocksC_def, Finset.mem_image] at hC; obtain ⟨⟨⟨i, j⟩, k⟩, _, rfl⟩ := hC
    exact card_inter_oddSix_union_le_three
      (fun m ↦ by simpa [pairC_def] using card_inter_oddSix_shiftedPair_le_one 15 m) i j k

/-- The lifted code of `constructedBlocks` in `J(60, 6)` has exact covering radius `3`,
witnessed by `S₀ = {1, 3, 5, 31, 33, 35}`. -/
theorem coveringRadius_constructedBlocks :
    (SimpleGraph.johnsonGraph (↥groundSet) 6).coveringRadius
      {B : {A : Finset ↥groundSet // #A = 6} |
        B.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ constructedBlocks} = 3 := by
  obtain ⟨_, _, hle⟩ :=
    (isTripleIntersectingFamily_iff_coveringRadius_le_three constructedBlocks).mp
      isTripleIntersectingFamily_constructedBlocks
  set G := SimpleGraph.johnsonGraph (↥groundSet) 6
  set C : Set {A : Finset ↥groundSet // #A = 6} :=
    {B | B.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ constructedBlocks}
  have hG : G.Connected := SimpleGraph.connected_johnsonGraph (by simp)
  have hb₁ : baseBlock 1 ∈ constructedBlocks :=
    constructedBlocks_eq_blocksA_union_blocksC ▸ baseBlocks_subset_blocksA_union_blocksC
      (Finset.mem_image_of_mem baseBlock (by decide : 1 ∈ Finset.Icc 1 10))
  obtain ⟨hb₁_sub, hb₁_card⟩ :=
    Finset.mem_powersetCard.mp (constructedBlocks_subset_powersetCard hb₁)
  obtain ⟨b₁, hb₁_eq⟩ := exists_lift_six hb₁_sub hb₁_card
  have hC : C.Nonempty := ⟨b₁, by simpa [C, hb₁_eq] using hb₁⟩
  let S₀ : Finset ℕ := {1, 3, 5, 31, 33, 35}
  have hS₀_sub : S₀ ⊆ groundSet := by dsimp only [S₀]; rw [groundSet_def]; decide
  obtain ⟨s₀, hs₀⟩ := exists_lift_six hS₀_sub (by dsimp only [S₀]; decide)
  obtain ⟨B, hB, hSB⟩ := SimpleGraph.exists_mem_code_edist_eq_codeDist hG hC s₀
  have hinter_coe : #(s₀.1 ∩ B.1) ≤ 3 := by
    have hmap : (s₀.1 ∩ B.1).map ⟨Subtype.val, Subtype.val_injective⟩ =
        S₀ ∩ B.1.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      rw [Finset.map_inter, hs₀]
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap]
    exact card_inter_oddSix_constructedBlocks hB
  have hdist_ge : 3 ≤ G.dist s₀ B := by rw [johnsonGraph_groundSet_dist_eq]; omega
  have hcoe : (3 : ℕ∞) ≤ G.coveringRadius C := by
    calc (3 : ℕ∞) ≤ G.dist s₀ B := Nat.cast_le.mpr hdist_ge
      _ = G.edist s₀ B := (hG s₀ B).coe_dist_eq_edist
      _ = G.codeDist C s₀ := hSB
      _ ≤ G.coveringRadius C := SimpleGraph.codeDist_le_coveringRadius hG hC s₀
  exact le_antisymm hle (Nat.cast_le.mp hcoe)

/-- Every `6`-element subset `S` of `groundSet` meets some block `B ∈ constructedBlocks` in at
least `3` elements. -/
theorem exists_mem_constructedBlocks_card_inter_ge_three {S : Finset ℕ}
    (hS_sub : S ⊆ groundSet) (hS_card : #S = 6) :
    ∃ B ∈ constructedBlocks, 3 ≤ #(S ∩ B) :=
  (isTripleIntersectingFamily_iff.mp isTripleIntersectingFamily_constructedBlocks).2 S
    (Finset.mem_powersetCard.mpr ⟨hS_sub, hS_card⟩)

/-- Every `6`-element subset `S` of `groundSet` meets some block `B ∈ constructedBlockMultiset` in
at least `3` elements. -/
theorem exists_mem_constructedBlockMultiset_card_inter_ge_three {S : Finset ℕ}
    (hS_sub : S ⊆ groundSet) (hS_card : #S = 6) :
    ∃ B ∈ constructedBlockMultiset, 3 ≤ #(S ∩ B) := by
  obtain ⟨B, hB, hSB⟩ := exists_mem_constructedBlocks_card_inter_ge_three hS_sub hS_card
  rw [← constructedBlockMultiset_toFinset, Multiset.mem_toFinset] at hB
  exact ⟨B, hB, hSB⟩

/-- Padding `constructedBlocks` with `10` cross-half `6`-subsets yields a triple-intersecting
family of exact cardinality `920`. -/
theorem exists_family_card_920_isTripleIntersectingFamily :
    ∃ ℬ' : Finset (Finset ℕ),
      constructedBlocks ⊆ ℬ' ∧ #ℬ' = 920 ∧ IsTripleIntersectingFamily ℬ' := by
  let extraBlock : ℕ → Finset ℕ := fun k ↦ {1, 2, 3, 31, 32, k}
  let extra : Finset (Finset ℕ) := (Finset.Icc 33 42).image extraBlock
  have hinj : Set.InjOn extraBlock (Finset.Icc 33 42 : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    have hmem : k₁ ∈ extraBlock k₂ := heq ▸ (by simp [extraBlock])
    simp only [extraBlock, Finset.mem_insert, Finset.mem_singleton] at hmem; omega
  have hextra_sub : extra ⊆ groundSet.powersetCard 6 := by
    intro B hB; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hB; simp only [Finset.mem_Icc] at hk
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
    · simp only [extraBlock, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_groundSet]; omega
    · dsimp only [extraBlock]; iterate 5 rw [Finset.card_insert_of_notMem (by simp; omega)]
      rw [Finset.card_singleton]
  have hdisj : Disjoint constructedBlocks extra := by
    refine Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ ?_
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hB₂
    rw [constructedBlocks_eq_blocksA_union_blocksC, Finset.mem_union] at hB₁
    rcases hB₁ with hA | hC
    · have h31 : 31 ∈ halfA :=
        (Finset.mem_powersetCard.mp (blocksA_subset_powersetCard hA)).1 (by simp [extraBlock])
      simp only [halfA_def, Finset.mem_Icc] at h31; omega
    · have h1 : 1 ∈ halfC :=
        (Finset.mem_powersetCard.mp (blocksC_subset_powersetCard hC)).1 (by simp [extraBlock])
      simp only [halfC_def, Finset.mem_Icc] at h1; omega
  refine ⟨constructedBlocks ∪ extra, Finset.subset_union_left, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, card_constructedBlocks,
      Finset.card_image_of_injOn hinj, Nat.card_Icc]
  · rw [isTripleIntersectingFamily_iff]
    refine ⟨Finset.union_subset constructedBlocks_subset_powersetCard hextra_sub, fun S hS ↦ ?_⟩
    obtain ⟨B, hB, hSB⟩ :=
      (isTripleIntersectingFamily_iff.mp isTripleIntersectingFamily_constructedBlocks).2 S hS
    exact ⟨B, Finset.mem_union_left extra hB, hSB⟩

end Papers.arxiv_2601_06179
