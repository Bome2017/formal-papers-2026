module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Florath, "A Lean-Certified Proof of
   $K_8(4, 2) = 23$", arXiv:2606.16688 (v1), https://arxiv.org/abs/2606.16688v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic

import Mathlib.Tactic.FinCases

/-!
# Canonical Balanced Lower Profiles and 3+3+2 Block Systems

This module formalizes the structural classification of canonical balanced lower profiles on four
octonary coordinates (`Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)`) via an elementary combinatorial
counting proof, without invoking external SAT or LRAT certificates.

## Main declarations

- **Profile predicates**: `profileRowMissing`, `profileColMissing`, `HasNoFourPartiteClique`,
  `IsCanonicalBalancedLowerProfile`, `IsThreeThreeTwoBlockPartition`, `IsCrossBlockEdge`,
  `HasCommonThreeThreeTwoBlocks`, `HasLowBlockTwo`, `canonicalThreeThreeTwoBlocks`,
  `canonicalCrossBlockProfile`.
- **API & non-vacuity**: `_def` and `_iff` lemmas for every definition, together with
  `canonicalCrossBlockProfile_isCanonicalBalancedLowerProfile` witnessing non-vacuity.
- **Classification theorems**:
  - `canonicalBalancedLowerProfile_e01_crossBlock` (Finite Certificate A): every canonical
    balanced lower profile forces `E 0 1` into `3+3+2` cross-block form with low block `{6, 7}`.
  - `canonicalBalancedLowerProfile_exists_common_blocks` (Finite Certificate B, unrestricted):
    every canonical balanced lower profile admits a common `3+3+2` block system across all six
    coordinate pairs `i < j` with low block `{6, 7}`.
  - `canonicalBalancedLowerProfile_e01_fixed_aligned` and
    `canonicalBalancedLowerProfile_e01_fixed_implies_common` (Finite Certificate B, fixed `E 0 1`):
    fixing `E 0 1` to the canonical `3+3+2` cross-block form on `{0, 1, 2}`, `{3, 4, 5}`, `{6, 7}`
    yields a common `3+3+2` block system aligned with those blocks on coordinates `0` and `1`.

## Source correspondence

Formalizes the two finite classification claims in `subsec:profile-classifier`
(`arXiv:2606.16688v1`):
- Finite Certificate A (`E_{01}` is forced into `3+3+2` cross-block form):
  `canonicalBalancedLowerProfile_e01_crossBlock`.
- Finite Certificate B (the block form is global):
  `canonicalBalancedLowerProfile_exists_common_blocks` and
  `canonicalBalancedLowerProfile_e01_fixed_implies_common`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16688

/-! ### Missing-pair profiles and block-system predicates -/

/-- Row missing-pair fiber at `(i, j)` for symbol `u` in coordinate `i`: all `v : Fin 8` such
that `(u, v) ∈ E i j`. -/
def profileRowMissing (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)) (i j : Fin 4)
    (u : Fin 8) : Finset (Fin 8) :=
  Finset.univ.filter fun v ↦ (u, v) ∈ E i j

/-- Definitional unfolding lemma for `profileRowMissing`. -/
theorem profileRowMissing_def (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)) (i j : Fin 4)
    (u : Fin 8) :
    profileRowMissing E i j u = Finset.univ.filter fun v ↦ (u, v) ∈ E i j :=
  rfl

/-- Membership characterization for `profileRowMissing`. -/
@[simp, grind =]
theorem mem_profileRowMissing_iff {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)} {i j : Fin 4}
    {u v : Fin 8} :
    v ∈ profileRowMissing E i j u ↔ (u, v) ∈ E i j := by
  simp [profileRowMissing]

/-- Column missing-pair fiber at `(i, j)` for symbol `v` in coordinate `j`: all `u : Fin 8` such
that `(u, v) ∈ E i j`. -/
def profileColMissing (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)) (i j : Fin 4)
    (v : Fin 8) : Finset (Fin 8) :=
  Finset.univ.filter fun u ↦ (u, v) ∈ E i j

/-- Definitional unfolding lemma for `profileColMissing`. -/
theorem profileColMissing_def (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)) (i j : Fin 4)
    (v : Fin 8) :
    profileColMissing E i j v = Finset.univ.filter fun u ↦ (u, v) ∈ E i j :=
  rfl

/-- Membership characterization for `profileColMissing`. -/
@[simp, grind =]
theorem mem_profileColMissing_iff {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)} {i j : Fin 4}
    {u v : Fin 8} :
    u ∈ profileColMissing E i j v ↔ (u, v) ∈ E i j := by
  simp [profileColMissing]

/-- Absence of a simultaneous four-partite clique in the six missing-pair graphs `E i j`
(`0 ≤ i < j < 4`). -/
def HasNoFourPartiteClique (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)) : Prop :=
  ∀ a b c d : Fin 8,
    ¬ ((a, b) ∈ E 0 1 ∧ (a, c) ∈ E 0 2 ∧ (a, d) ∈ E 0 3 ∧
       (b, c) ∈ E 1 2 ∧ (b, d) ∈ E 1 3 ∧ (c, d) ∈ E 2 3)

/-- Definitional unfolding lemma for `HasNoFourPartiteClique`. -/
theorem hasNoFourPartiteClique_def (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)) :
    HasNoFourPartiteClique E =
      ∀ a b c d : Fin 8,
        ¬ ((a, b) ∈ E 0 1 ∧ (a, c) ∈ E 0 2 ∧ (a, d) ∈ E 0 3 ∧
           (b, c) ∈ E 1 2 ∧ (b, d) ∈ E 1 3 ∧ (c, d) ∈ E 2 3) :=
  rfl

/-- Characterization of `HasNoFourPartiteClique`. -/
@[simp, grind =]
theorem hasNoFourPartiteClique_iff {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)} :
    HasNoFourPartiteClique E ↔
      ∀ a b c d : Fin 8,
        ¬ ((a, b) ∈ E 0 1 ∧ (a, c) ∈ E 0 2 ∧ (a, d) ∈ E 0 3 ∧
           (b, c) ∈ E 1 2 ∧ (b, d) ∈ E 1 3 ∧ (c, d) ∈ E 2 3) :=
  Iff.rfl

/-- Canonical balanced lower profile: `E` has no four-partite missing-pair clique, every symbol
`u < 6` has row and column missing degree at least `5` in `E i j` for `i < j`, and every symbol
`6 ≤ u` has row and column missing degree at least `6` in `E i j` for `i < j`. -/
def IsCanonicalBalancedLowerProfile (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)) : Prop :=
  HasNoFourPartiteClique E ∧
    ∀ i j : Fin 4, i < j →
      ∀ u : Fin 8,
        (u.val < 6 →
          5 ≤ (profileRowMissing E i j u).card ∧ 5 ≤ (profileColMissing E i j u).card) ∧
        (6 ≤ u.val →
          6 ≤ (profileRowMissing E i j u).card ∧ 6 ≤ (profileColMissing E i j u).card)

/-- Definitional unfolding lemma for `IsCanonicalBalancedLowerProfile`. -/
theorem isCanonicalBalancedLowerProfile_def (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)) :
    IsCanonicalBalancedLowerProfile E =
      (HasNoFourPartiteClique E ∧
        ∀ i j : Fin 4, i < j →
          ∀ u : Fin 8,
            (u.val < 6 →
              5 ≤ (profileRowMissing E i j u).card ∧ 5 ≤ (profileColMissing E i j u).card) ∧
            (6 ≤ u.val →
              6 ≤ (profileRowMissing E i j u).card ∧ 6 ≤ (profileColMissing E i j u).card)) :=
  rfl

/-- Characterization of `IsCanonicalBalancedLowerProfile`. -/
@[simp, grind =]
theorem isCanonicalBalancedLowerProfile_iff {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)} :
    IsCanonicalBalancedLowerProfile E ↔
      (HasNoFourPartiteClique E ∧
        ∀ i j : Fin 4, i < j →
          ∀ u : Fin 8,
            (u.val < 6 →
              5 ≤ (profileRowMissing E i j u).card ∧ 5 ≤ (profileColMissing E i j u).card) ∧
            (6 ≤ u.val →
              6 ≤ (profileRowMissing E i j u).card ∧ 6 ≤ (profileColMissing E i j u).card)) :=
  Iff.rfl

/-- A `3+3+2` block partition of `Fin 8`: pairwise disjoint blocks indexed by `Fin 3` covering
`Finset.univ` with sizes `3`, `3`, and `2`. -/
def IsThreeThreeTwoBlockPartition (A : Fin 3 → Finset (Fin 8)) : Prop :=
  (Set.univ : Set (Fin 3)).PairwiseDisjoint A ∧
    Finset.univ.biUnion A = Finset.univ ∧
    (A 0).card = 3 ∧ (A 1).card = 3 ∧ (A 2).card = 2

/-- Definitional unfolding lemma for `IsThreeThreeTwoBlockPartition`. -/
theorem isThreeThreeTwoBlockPartition_def (A : Fin 3 → Finset (Fin 8)) :
    IsThreeThreeTwoBlockPartition A =
      ((Set.univ : Set (Fin 3)).PairwiseDisjoint A ∧
        Finset.univ.biUnion A = Finset.univ ∧
        (A 0).card = 3 ∧ (A 1).card = 3 ∧ (A 2).card = 2) :=
  rfl

/-- Characterization of `IsThreeThreeTwoBlockPartition`. -/
@[simp, grind =]
theorem isThreeThreeTwoBlockPartition_iff {A : Fin 3 → Finset (Fin 8)} :
    IsThreeThreeTwoBlockPartition A ↔
      ((Set.univ : Set (Fin 3)).PairwiseDisjoint A ∧
        Finset.univ.biUnion A = Finset.univ ∧
        (A 0).card = 3 ∧ (A 1).card = 3 ∧ (A 2).card = 2) :=
  Iff.rfl

/-- Cross-block missing-pair graph predicate: `(u, v) ∈ G` if and only if `u` and `v` lie in
distinct blocks of `A` and `B`. -/
def IsCrossBlockEdge (A B : Fin 3 → Finset (Fin 8)) (G : Finset (Fin 8 × Fin 8)) : Prop :=
  ∀ u v : Fin 8, (u, v) ∈ G ↔ ∃ r s : Fin 3, r ≠ s ∧ u ∈ A r ∧ v ∈ B s

/-- Definitional unfolding lemma for `IsCrossBlockEdge`. -/
theorem isCrossBlockEdge_def (A B : Fin 3 → Finset (Fin 8)) (G : Finset (Fin 8 × Fin 8)) :
    IsCrossBlockEdge A B G =
      ∀ u v : Fin 8, (u, v) ∈ G ↔ ∃ r s : Fin 3, r ≠ s ∧ u ∈ A r ∧ v ∈ B s :=
  rfl

/-- Characterization of `IsCrossBlockEdge`. -/
@[simp, grind =]
theorem isCrossBlockEdge_iff {A B : Fin 3 → Finset (Fin 8)} {G : Finset (Fin 8 × Fin 8)} :
    IsCrossBlockEdge A B G ↔
      ∀ u v : Fin 8, (u, v) ∈ G ↔ ∃ r s : Fin 3, r ≠ s ∧ u ∈ A r ∧ v ∈ B s :=
  Iff.rfl

/-- Common `3+3+2` block system for a profile `E`: each coordinate `i : Fin 4` carries a `3+3+2`
block partition `A i`, and every graph `E i j` (`i < j`) is the cross-block product of `A i` and
`A j`. -/
def HasCommonThreeThreeTwoBlocks (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8))
    (A : Fin 4 → Fin 3 → Finset (Fin 8)) : Prop :=
  (∀ i : Fin 4, IsThreeThreeTwoBlockPartition (A i)) ∧
    ∀ i j : Fin 4, i < j → IsCrossBlockEdge (A i) (A j) (E i j)

/-- Definitional unfolding lemma for `HasCommonThreeThreeTwoBlocks`. -/
theorem hasCommonThreeThreeTwoBlocks_def (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8))
    (A : Fin 4 → Fin 3 → Finset (Fin 8)) :
    HasCommonThreeThreeTwoBlocks E A =
      ((∀ i : Fin 4, IsThreeThreeTwoBlockPartition (A i)) ∧
        ∀ i j : Fin 4, i < j → IsCrossBlockEdge (A i) (A j) (E i j)) :=
  rfl

/-- Characterization of `HasCommonThreeThreeTwoBlocks`. -/
@[simp, grind =]
theorem hasCommonThreeThreeTwoBlocks_iff {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    {A : Fin 4 → Fin 3 → Finset (Fin 8)} :
    HasCommonThreeThreeTwoBlocks E A ↔
      ((∀ i : Fin 4, IsThreeThreeTwoBlockPartition (A i)) ∧
        ∀ i j : Fin 4, i < j → IsCrossBlockEdge (A i) (A j) (E i j)) :=
  Iff.rfl

/-- Predicate stating that the size-two block of every coordinate in `A` is `{6, 7}`. -/
def HasLowBlockTwo (A : Fin 4 → Fin 3 → Finset (Fin 8)) : Prop :=
  ∀ i : Fin 4, A i 2 = {6, 7}

/-- Definitional unfolding lemma for `HasLowBlockTwo`. -/
theorem hasLowBlockTwo_def (A : Fin 4 → Fin 3 → Finset (Fin 8)) :
    HasLowBlockTwo A = ∀ i : Fin 4, A i 2 = {6, 7} :=
  rfl

/-- Characterization of `HasLowBlockTwo`. -/
@[simp, grind =]
theorem hasLowBlockTwo_iff {A : Fin 4 → Fin 3 → Finset (Fin 8)} :
    HasLowBlockTwo A ↔ ∀ i : Fin 4, A i 2 = {6, 7} :=
  Iff.rfl

/-- The fixed canonical `3+3+2` block partition `{0, 1, 2}`, `{3, 4, 5}`, `{6, 7}` of `Fin 8`. -/
def canonicalThreeThreeTwoBlocks : Fin 3 → Finset (Fin 8)
  | 0 => {0, 1, 2}
  | 1 => {3, 4, 5}
  | 2 => {6, 7}

/-- Definitional unfolding lemma for `canonicalThreeThreeTwoBlocks`. -/
theorem canonicalThreeThreeTwoBlocks_def (r : Fin 3) :
    canonicalThreeThreeTwoBlocks r =
      match r with
      | 0 => {0, 1, 2}
      | 1 => {3, 4, 5}
      | 2 => {6, 7} :=
  rfl

/-- `canonicalThreeThreeTwoBlocks` is a valid `3+3+2` block partition of `Fin 8`. -/
theorem isThreeThreeTwoBlockPartition_canonicalThreeThreeTwoBlocks :
    IsThreeThreeTwoBlockPartition canonicalThreeThreeTwoBlocks := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro r _ s _ hrs
  fin_cases r <;> fin_cases s
  all_goals first | exact absurd rfl hrs | exact by decide

/-! ### Non-vacuity witness -/

/-- The cross-block profile induced on all coordinate pairs by `canonicalThreeThreeTwoBlocks`. -/
def canonicalCrossBlockProfile : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8) :=
  fun _ _ =>
    ((Finset.univ : Finset (Fin 8)) ×ˢ (Finset.univ : Finset (Fin 8))).filter fun p ↦
      ∃ r s : Fin 3, r ≠ s ∧
        p.1 ∈ canonicalThreeThreeTwoBlocks r ∧
        p.2 ∈ canonicalThreeThreeTwoBlocks s

/-- Non-vacuity of `IsCanonicalBalancedLowerProfile`: the `3+3+2` cross-block profile built from
`canonicalThreeThreeTwoBlocks` satisfies all canonical balanced lower-profile hypotheses. -/
theorem canonicalCrossBlockProfile_isCanonicalBalancedLowerProfile :
    IsCanonicalBalancedLowerProfile canonicalCrossBlockProfile := by
  refine ⟨?_, ?_⟩
  · intro a b c d ⟨hab, hac, had, hbc, hbd, hcd⟩
    simp only [canonicalCrossBlockProfile, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_self, true_and] at hab hac had hbc hbd hcd
    rcases hab with ⟨ra, rb, h01, ha0, hb1⟩
    rcases hac with ⟨ra2, rc, h02, ha2, hc2⟩
    rcases had with ⟨ra3, rd, h03, ha3, hd3⟩
    rcases hbc with ⟨rb2, rc2, h12, hb2, hc3⟩
    rcases hbd with ⟨rb3, rd2, h13, hb3, hd4⟩
    rcases hcd with ⟨rc3, rd3, h23, hc4, hd5⟩
    have hdisj := isThreeThreeTwoBlockPartition_canonicalThreeThreeTwoBlocks.1
    have huniq : ∀ x : Fin 8, ∀ r s : Fin 3,
        x ∈ canonicalThreeThreeTwoBlocks r → x ∈ canonicalThreeThreeTwoBlocks s → r = s := by
      intro x r s hxr hxs
      by_contra hrs
      exact Finset.disjoint_left.mp (hdisj (Set.mem_univ r) (Set.mem_univ s) hrs) hxr hxs
    have era2 := huniq a ra ra2 ha0 ha2
    have era3 := huniq a ra ra3 ha0 ha3
    have erb2 := huniq b rb rb2 hb1 hb2
    have erb3 := huniq b rb rb3 hb1 hb3
    have erc2 := huniq c rc rc2 hc2 hc3
    have erc3 := huniq c rc rc3 hc2 hc4
    have erd2 := huniq d rd rd2 hd3 hd4
    have erd3 := huniq d rd rd3 hd3 hd5
    subst era2 era3 erb2 erb3 erc2 erc3 erd2 erd3
    omega
  · intro _ _ _ u
    have hrow : ∀ x : Fin 8,
        (x.val < 6 → 5 ≤ (profileRowMissing canonicalCrossBlockProfile 0 1 x).card ∧
          5 ≤ (profileColMissing canonicalCrossBlockProfile 0 1 x).card) ∧
        (6 ≤ x.val → 6 ≤ (profileRowMissing canonicalCrossBlockProfile 0 1 x).card ∧
          6 ≤ (profileColMissing canonicalCrossBlockProfile 0 1 x).card) := by
      decide
    simpa [profileRowMissing, profileColMissing, canonicalCrossBlockProfile] using hrow u

/-! ### Elementary combinatorial proof of Certificates A and B -/

private def highSet : Finset (Fin 8) := {0, 1, 2, 3, 4, 5}

private def lowSet : Finset (Fin 8) := {6, 7}

private lemma mem_highSet_iff (u : Fin 8) : u ∈ highSet ↔ u.val < 6 := by
  revert u
  decide

private lemma mem_lowSet_iff (u : Fin 8) : u ∈ lowSet ↔ 6 ≤ u.val := by
  revert u
  decide

private lemma highSet_card : highSet.card = 6 := by decide

private lemma lowSet_card : lowSet.card = 2 := by decide

private lemma disjoint_highSet_lowSet : Disjoint highSet lowSet := by decide

private lemma mem_highSet_or_lowSet (u : Fin 8) : u ∈ highSet ∨ u ∈ lowSet := by
  revert u
  decide

private lemma six_mem_lowSet : (6 : Fin 8) ∈ lowSet := by decide

private lemma zero_mem_highSet : (0 : Fin 8) ∈ highSet := by decide

private def presentRow (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)) (i j : Fin 4)
    (u : Fin 8) : Finset (Fin 8) :=
  Finset.univ.filter fun v ↦ (u, v) ∉ E i j

private def presentCol (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)) (i j : Fin 4)
    (v : Fin 8) : Finset (Fin 8) :=
  Finset.univ.filter fun u ↦ (u, v) ∉ E i j

private lemma mem_presentRow_iff {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)} {i j : Fin 4}
    {u v : Fin 8} : v ∈ presentRow E i j u ↔ (u, v) ∉ E i j := by
  simp [presentRow]

private lemma mem_presentCol_iff {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)} {i j : Fin 4}
    {u v : Fin 8} : u ∈ presentCol E i j v ↔ (u, v) ∉ E i j := by
  simp [presentCol]

private lemma univ_fin8_card : (Finset.univ : Finset (Fin 8)).card = 8 := by decide

private lemma presentRow_card_add_missing (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8))
    (i j : Fin 4) (u : Fin 8) :
    (profileRowMissing E i j u).card + (presentRow E i j u).card = 8 := by
  have hunion : profileRowMissing E i j u ∪ presentRow E i j u = Finset.univ := by
    ext v
    simp only [Finset.mem_union, mem_profileRowMissing_iff, mem_presentRow_iff, Finset.mem_univ,
      iff_true]
    exact em ((u, v) ∈ E i j)
  have hdisj : Disjoint (profileRowMissing E i j u) (presentRow E i j u) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (mem_presentRow_iff.mp hv2) (mem_profileRowMissing_iff.mp hv1)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, univ_fin8_card]

private lemma presentCol_card_add_missing (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8))
    (i j : Fin 4) (v : Fin 8) :
    (profileColMissing E i j v).card + (presentCol E i j v).card = 8 := by
  have hunion : profileColMissing E i j v ∪ presentCol E i j v = Finset.univ := by
    ext u
    simp only [Finset.mem_union, mem_profileColMissing_iff, mem_presentCol_iff, Finset.mem_univ,
      iff_true]
    exact em ((u, v) ∈ E i j)
  have hdisj : Disjoint (profileColMissing E i j v) (presentCol E i j v) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (mem_presentCol_iff.mp hu2) (mem_profileColMissing_iff.mp hu1)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, univ_fin8_card]

private lemma row_missing_card_ge_five {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) {i j : Fin 4} (hij : i < j) (u : Fin 8) :
    5 ≤ (profileRowMissing E i j u).card := by
  by_cases hu : u.val < 6
  · exact ((hE.2 i j hij u).1 hu).1
  · have hu6 : 6 ≤ u.val := by omega
    have h6 := ((hE.2 i j hij u).2 hu6).1
    omega

private lemma col_missing_card_ge_five {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) {i j : Fin 4} (hij : i < j) (v : Fin 8) :
    5 ≤ (profileColMissing E i j v).card := by
  by_cases hv : v.val < 6
  · exact ((hE.2 i j hij v).1 hv).2
  · have hv6 : 6 ≤ v.val := by omega
    have h6 := ((hE.2 i j hij v).2 hv6).2
    omega

private lemma presentRow_card_le_three {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) {i j : Fin 4} (hij : i < j) (u : Fin 8) :
    (presentRow E i j u).card ≤ 3 := by
  have h1 := row_missing_card_ge_five hE hij u
  have h2 := presentRow_card_add_missing E i j u
  omega

private lemma presentCol_card_le_three {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) {i j : Fin 4} (hij : i < j) (v : Fin 8) :
    (presentCol E i j v).card ≤ 3 := by
  have h1 := col_missing_card_ge_five hE hij v
  have h2 := presentCol_card_add_missing E i j v
  omega

private lemma presentRow_card_le_two {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) {i j : Fin 4} (hij : i < j) {u : Fin 8}
    (hu : u ∈ lowSet) :
    (presentRow E i j u).card ≤ 2 := by
  rw [mem_lowSet_iff] at hu
  have h1 := ((hE.2 i j hij u).2 hu).1
  have h2 := presentRow_card_add_missing E i j u
  omega

private lemma presentCol_card_le_two {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) {i j : Fin 4} (hij : i < j) {v : Fin 8}
    (hv : v ∈ lowSet) :
    (presentCol E i j v).card ≤ 2 := by
  rw [mem_lowSet_iff] at hv
  have h1 := ((hE.2 i j hij v).2 hv).2
  have h2 := presentCol_card_add_missing E i j v
  omega

private lemma card_inter_ge_four {A B : Finset (Fin 8)} (hA : 6 ≤ A.card) (hB : 6 ≤ B.card) :
    4 ≤ (A ∩ B).card := by
  have hiu := Finset.card_inter_add_card_union A B
  have hunion : (A ∪ B).card ≤ 8 :=
    (Finset.card_le_card (Finset.subset_univ _)).trans_eq univ_fin8_card
  omega

private def otherCoord1 (i j : Fin 4) : Fin 4 :=
  if i = 0 then (if j = 1 then 2 else 1) else 0

private def otherCoord2 (i j : Fin 4) : Fin 4 :=
  if j = 3 then (if i = 2 then 1 else 2) else 3

private lemma otherCoord_lt {i j : Fin 4} (hij : i < j) :
    otherCoord1 i j < otherCoord2 i j := by
  revert i j hij
  decide

private lemma otherCoord_ne {i j : Fin 4} (hij : i < j) :
    i ≠ otherCoord1 i j ∧ i ≠ otherCoord2 i j ∧ j ≠ otherCoord1 i j ∧ j ≠ otherCoord2 i j := by
  revert i j hij
  decide

private def missingRel (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8))
    (i k : Fin 4) (u w : Fin 8) : Prop :=
  if i < k then (u, w) ∈ E i k else (w, u) ∈ E k i

private def missingNeighborsAt (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8))
    (i k : Fin 4) (u : Fin 8) : Finset (Fin 8) :=
  if i < k then profileRowMissing E i k u else profileColMissing E k i u

private lemma mem_missingNeighborsAt_iff {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    {i k : Fin 4} {u w : Fin 8} :
    w ∈ missingNeighborsAt E i k u ↔ missingRel E i k u w := by
  by_cases h : i < k <;> simp [missingNeighborsAt, missingRel, h]

private lemma missingNeighborsAt_card_ge_six {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) {i k : Fin 4} (hik : i ≠ k) {u : Fin 8}
    (hu : u ∈ lowSet) :
    6 ≤ (missingNeighborsAt E i k u).card := by
  rw [mem_lowSet_iff] at hu
  by_cases h : i < k
  · simpa [missingNeighborsAt, h] using ((hE.2 i k h u).2 hu).1
  · have hki : k < i := lt_of_le_of_ne (not_lt.mp h) hik.symm
    simpa [missingNeighborsAt, h] using ((hE.2 k i hki u).2 hu).2

private lemma not_all_missingRel_otherCoords {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hClique : HasNoFourPartiteClique E) {i j : Fin 4} (hij : i < j) {u v x y : Fin 8}
    (huv : (u, v) ∈ E i j)
    (hux : missingRel E i (otherCoord1 i j) u x)
    (huy : missingRel E i (otherCoord2 i j) u y)
    (hvx : missingRel E j (otherCoord1 i j) v x)
    (hvy : missingRel E j (otherCoord2 i j) v y)
    (hxy : (x, y) ∈ E (otherCoord1 i j) (otherCoord2 i j)) : False := by
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  · exact hClique u v x y
      ⟨by simpa using huv,
       by simpa [otherCoord1, otherCoord2, missingRel] using hux,
       by simpa [otherCoord1, otherCoord2, missingRel] using huy,
       by simpa [otherCoord1, otherCoord2, missingRel] using hvx,
       by simpa [otherCoord1, otherCoord2, missingRel] using hvy,
       by simpa [otherCoord1, otherCoord2] using hxy⟩
  · exact hClique u x v y
      ⟨by simpa [otherCoord1, otherCoord2, missingRel] using hux,
       by simpa using huv,
       by simpa [otherCoord1, otherCoord2, missingRel] using huy,
       by simpa [otherCoord1, otherCoord2, missingRel] using hvx,
       by simpa [otherCoord1, otherCoord2] using hxy,
       by simpa [otherCoord1, otherCoord2, missingRel] using hvy⟩
  · exact hClique u x y v
      ⟨by simpa [otherCoord1, otherCoord2, missingRel] using hux,
       by simpa [otherCoord1, otherCoord2, missingRel] using huy,
       by simpa using huv,
       by simpa [otherCoord1, otherCoord2] using hxy,
       by simpa [otherCoord1, otherCoord2, missingRel] using hvx,
       by simpa [otherCoord1, otherCoord2, missingRel] using hvy⟩
  · exact hClique x u v y
      ⟨by simpa [otherCoord1, otherCoord2, missingRel] using hux,
       by simpa [otherCoord1, otherCoord2, missingRel] using hvx,
       by simpa [otherCoord1, otherCoord2] using hxy,
       by simpa using huv,
       by simpa [otherCoord1, otherCoord2, missingRel] using huy,
       by simpa [otherCoord1, otherCoord2, missingRel] using hvy⟩
  · exact hClique x u y v
      ⟨by simpa [otherCoord1, otherCoord2, missingRel] using hux,
       by simpa [otherCoord1, otherCoord2] using hxy,
       by simpa [otherCoord1, otherCoord2, missingRel] using hvx,
       by simpa [otherCoord1, otherCoord2, missingRel] using huy,
       by simpa using huv,
       by simpa [otherCoord1, otherCoord2, missingRel] using hvy⟩
  · exact hClique x y u v
      ⟨by simpa [otherCoord1, otherCoord2] using hxy,
       by simpa [otherCoord1, otherCoord2, missingRel] using hux,
       by simpa [otherCoord1, otherCoord2, missingRel] using hvx,
       by simpa [otherCoord1, otherCoord2, missingRel] using huy,
       by simpa [otherCoord1, otherCoord2, missingRel] using hvy,
       by simpa using huv⟩

/-- Step 1: No pair of symbols in `{6, 7}` can be missing in `E i j` (`i < j`). -/
private lemma not_mem_of_lowSet {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) {i j : Fin 4} (hij : i < j)
    {u v : Fin 8} (hu : u ∈ lowSet) (hv : v ∈ lowSet) :
    (u, v) ∉ E i j := by
  intro huv
  let k := otherCoord1 i j
  let l := otherCoord2 i j
  have hkl : k < l := otherCoord_lt hij
  obtain ⟨hik, hil, hjk, hjl⟩ := otherCoord_ne hij
  let Sk := missingNeighborsAt E i k u ∩ missingNeighborsAt E j k v
  let Sl := missingNeighborsAt E i l u ∩ missingNeighborsAt E j l v
  have hSk : 4 ≤ Sk.card :=
    card_inter_ge_four
      (missingNeighborsAt_card_ge_six hE hik hu)
      (missingNeighborsAt_card_ge_six hE hjk hv)
  have hSl : 4 ≤ Sl.card :=
    card_inter_ge_four
      (missingNeighborsAt_card_ge_six hE hil hu)
      (missingNeighborsAt_card_ge_six hE hjl hv)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < Sk.card)
  rw [Finset.mem_inter, mem_missingNeighborsAt_iff, mem_missingNeighborsAt_iff] at hx
  have hsub : Sl ⊆ presentRow E k l x := by
    intro y hy
    rw [Finset.mem_inter, mem_missingNeighborsAt_iff, mem_missingNeighborsAt_iff] at hy
    rw [mem_presentRow_iff]
    intro hxy
    exact not_all_missingRel_otherCoords hE.1 hij huv hx.1 hy.1 hx.2 hy.2 hxy
  have hle : Sl.card ≤ (presentRow E k l x).card := Finset.card_le_card hsub
  have hle3 : (presentRow E k l x).card ≤ 3 := presentRow_card_le_three hE hkl x
  omega

/-- Step 2a: For `u ∈ {6, 7}` and `i < j`, the present-pair row of `u` is exactly `{6, 7}`. -/
private lemma presentRow_eq_lowSet {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) {i j : Fin 4} (hij : i < j)
    {u : Fin 8} (hu : u ∈ lowSet) :
    presentRow E i j u = lowSet := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    rw [mem_presentRow_iff]
    exact not_mem_of_lowSet hE hij hu hv
  · rw [lowSet_card]
    exact presentRow_card_le_two hE hij hu

/-- Step 2b: For `v ∈ {6, 7}` and `i < j`, the present-pair column of `v` is exactly `{6, 7}`. -/
private lemma presentCol_eq_lowSet {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) {i j : Fin 4} (hij : i < j)
    {v : Fin 8} (hv : v ∈ lowSet) :
    presentCol E i j v = lowSet := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro u hu
    rw [mem_presentCol_iff]
    exact not_mem_of_lowSet hE hij hu hv
  · rw [lowSet_card]
    exact presentCol_card_le_two hE hij hv

private lemma mem_of_lowSet_highSet {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) {i j : Fin 4} (hij : i < j)
    {u v : Fin 8} (hu : u ∈ lowSet) (hv : v ∈ highSet) :
    (u, v) ∈ E i j := by
  by_contra huv
  have hmem : v ∈ presentRow E i j u := mem_presentRow_iff.mpr huv
  rw [presentRow_eq_lowSet hE hij hu] at hmem
  exact Finset.disjoint_left.mp disjoint_highSet_lowSet hv hmem

private lemma mem_of_highSet_lowSet {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) {i j : Fin 4} (hij : i < j)
    {u v : Fin 8} (hu : u ∈ highSet) (hv : v ∈ lowSet) :
    (u, v) ∈ E i j := by
  by_contra huv
  have hmem : u ∈ presentCol E i j v := mem_presentCol_iff.mpr huv
  rw [presentCol_eq_lowSet hE hij hv] at hmem
  exact Finset.disjoint_left.mp disjoint_highSet_lowSet hu hmem

private lemma presentRow_subset_highSet {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) {i j : Fin 4} (hij : i < j)
    {u : Fin 8} (hu : u ∈ highSet) :
    presentRow E i j u ⊆ highSet := by
  intro v hv
  rcases mem_highSet_or_lowSet v with hvH | hvL
  · exact hvH
  · exfalso
    exact (mem_presentRow_iff.mp hv) (mem_of_highSet_lowSet hE hij hu hvL)

private def highMissingRow (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8))
    (i j : Fin 4) (u : Fin 8) : Finset (Fin 8) :=
  highSet.filter fun v ↦ (u, v) ∈ E i j

private lemma mem_highMissingRow_iff {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    {i j : Fin 4} {u v : Fin 8} :
    v ∈ highMissingRow E i j u ↔ v ∈ highSet ∧ (u, v) ∈ E i j := by
  simp [highMissingRow]

private lemma highMissingRow_subset (E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8))
    (i j : Fin 4) (u : Fin 8) :
    highMissingRow E i j u ⊆ highSet :=
  Finset.filter_subset _ _

private lemma card_highMissingRow_ge_three {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) {i j : Fin 4} (hij : i < j)
    {u : Fin 8} (hu : u ∈ highSet) :
    3 ≤ (highMissingRow E i j u).card := by
  have hunion : presentRow E i j u ∪ highMissingRow E i j u = highSet := by
    ext v
    simp only [Finset.mem_union, mem_presentRow_iff, mem_highMissingRow_iff]
    constructor
    · rintro (hv | hv)
      · exact presentRow_subset_highSet hE hij hu (mem_presentRow_iff.mpr hv)
      · exact hv.1
    · intro hv
      by_cases huv : (u, v) ∈ E i j
      · exact Or.inr ⟨hv, huv⟩
      · exact Or.inl huv
  have hdisj : Disjoint (presentRow E i j u) (highMissingRow E i j u) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (mem_presentRow_iff.mp hv1) (mem_highMissingRow_iff.mp hv2).2
  have hsum : (presentRow E i j u).card + (highMissingRow E i j u).card = 6 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, highSet_card]
  have hle : (presentRow E i j u).card ≤ 3 := presentRow_card_le_three hE hij u
  omega

private lemma three_three_pair_in_e23 {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) {U₂ U₃ : Finset (Fin 8)}
    (hc₂ : 3 ≤ U₂.card) (hc₃ : 3 ≤ U₃.card)
    (hmiss : ∀ c ∈ U₂, ∀ d ∈ U₃, (c, d) ∉ E 2 3) :
    U₂.card = 3 ∧ U₃.card = 3 ∧
      (∀ c ∈ U₂, presentRow E 2 3 c = U₃) ∧
      (∀ d ∈ U₃, presentCol E 2 3 d = U₂) := by
  have h23 : (2 : Fin 4) < 3 := by decide
  have hrow : ∀ c ∈ U₂, presentRow E 2 3 c = U₃ := by
    intro c hc
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      exact mem_presentRow_iff.mpr (hmiss c hc d hd)
    · have hle := presentRow_card_le_three hE h23 c
      omega
  have hcol : ∀ d ∈ U₃, presentCol E 2 3 d = U₂ := by
    intro d hd
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      exact mem_presentCol_iff.mpr (hmiss c hc d hd)
    · have hle := presentCol_card_le_three hE h23 d
      omega
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < U₂.card)
  obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp (by omega : 0 < U₃.card)
  have hU₃ : U₃.card = 3 := by
    have hle := presentRow_card_le_three hE h23 c₀
    rw [hrow c₀ hc₀] at hle
    omega
  have hU₂ : U₂.card = 3 := by
    have hle := presentCol_card_le_three hE h23 d₀
    rw [hcol d₀ hd₀] at hle
    omega
  exact ⟨hU₂, hU₃, hrow, hcol⟩

private lemma step3_coord0_structure {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) {a : Fin 8} (ha : a ∈ highSet) :
    (highMissingRow E 0 2 a).card = 3 ∧
      (highMissingRow E 0 3 a).card = 3 ∧
      (∀ c ∈ highMissingRow E 0 2 a, presentRow E 2 3 c = highMissingRow E 0 3 a) ∧
      (∀ d ∈ highMissingRow E 0 3 a, presentCol E 2 3 d = highMissingRow E 0 2 a) := by
  apply three_three_pair_in_e23 hE
    (card_highMissingRow_ge_three hE (by decide : (0 : Fin 4) < 2) ha)
    (card_highMissingRow_ge_three hE (by decide : (0 : Fin 4) < 3) ha)
  intro c hc d hd hcd
  rw [mem_highMissingRow_iff] at hc hd
  exact hE.1 a 6 c d
    ⟨mem_of_highSet_lowSet hE (by decide) ha six_mem_lowSet,
     hc.2,
     hd.2,
     mem_of_lowSet_highSet hE (by decide) six_mem_lowSet hc.1,
     mem_of_lowSet_highSet hE (by decide) six_mem_lowSet hd.1,
     hcd⟩

private lemma step5_coord1_structure {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) {b : Fin 8} (hb : b ∈ highSet) :
    (highMissingRow E 1 2 b).card = 3 ∧
      (highMissingRow E 1 3 b).card = 3 ∧
      (∀ c ∈ highMissingRow E 1 2 b, presentRow E 2 3 c = highMissingRow E 1 3 b) ∧
      (∀ d ∈ highMissingRow E 1 3 b, presentCol E 2 3 d = highMissingRow E 1 2 b) := by
  apply three_three_pair_in_e23 hE
    (card_highMissingRow_ge_three hE (by decide : (1 : Fin 4) < 2) hb)
    (card_highMissingRow_ge_three hE (by decide : (1 : Fin 4) < 3) hb)
  intro c hc d hd hcd
  rw [mem_highMissingRow_iff] at hc hd
  exact hE.1 6 b c d
    ⟨mem_of_lowSet_highSet hE (by decide) six_mem_lowSet hb,
     mem_of_lowSet_highSet hE (by decide) six_mem_lowSet hc.1,
     mem_of_lowSet_highSet hE (by decide) six_mem_lowSet hd.1,
     hc.2,
     hd.2,
     hcd⟩

private lemma step4_coord0_dichotomy {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) {a a' : Fin 8}
    (ha : a ∈ highSet) (ha' : a' ∈ highSet) :
    (highMissingRow E 0 2 a = highMissingRow E 0 2 a' ∧
      highMissingRow E 0 3 a = highMissingRow E 0 3 a') ∨
      (Disjoint (highMissingRow E 0 2 a) (highMissingRow E 0 2 a') ∧
        Disjoint (highMissingRow E 0 3 a) (highMissingRow E 0 3 a')) := by
  obtain ⟨_, hc3, hrow, hcol⟩ := step3_coord0_structure hE ha
  obtain ⟨_, _, hrow', hcol'⟩ := step3_coord0_structure hE ha'
  by_cases hdisj2 : Disjoint (highMissingRow E 0 2 a) (highMissingRow E 0 2 a')
  · right
    refine ⟨hdisj2, ?_⟩
    rw [Finset.disjoint_left]
    intro d hd hd'
    have heq2 : highMissingRow E 0 2 a = highMissingRow E 0 2 a' :=
      (hcol d hd).symm.trans (hcol' d hd')
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
      have := (step3_coord0_structure hE ha).1
      omega : 0 < (highMissingRow E 0 2 a).card)
    have hc' : c ∈ highMissingRow E 0 2 a' := heq2 ▸ hc
    exact Finset.disjoint_left.mp hdisj2 hc hc'
  · left
    obtain ⟨c, hc, hc'⟩ := Finset.not_disjoint_iff.mp hdisj2
    have heq3 : highMissingRow E 0 3 a = highMissingRow E 0 3 a' :=
      (hrow c hc).symm.trans (hrow' c hc')
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (highMissingRow E 0 3 a).card)
    have hd' : d ∈ highMissingRow E 0 3 a' := heq3 ▸ hd
    have heq2 : highMissingRow E 0 2 a = highMissingRow E 0 2 a' :=
      (hcol d hd).symm.trans (hcol' d hd')
    exact ⟨heq2, heq3⟩

private lemma step4_exists_distinct_coord0 {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) :
    ∃ a₂ ∈ highSet, highMissingRow E 0 2 a₂ ≠ highMissingRow E 0 2 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hc2, _, _, _⟩ := step3_coord0_structure hE zero_mem_highSet
  have hdiff_ne : (highSet \ highMissingRow E 0 2 0).Nonempty := by
    rw [← Finset.card_pos]
    have hsub := highMissingRow_subset E 0 2 0
    have hcard := Finset.card_sdiff_of_subset hsub
    rw [highSet_card, hc2] at hcard
    omega
  obtain ⟨c, hc⟩ := hdiff_ne
  rw [Finset.mem_sdiff] at hc
  have hsub : highSet ⊆ presentCol E 0 2 c := by
    intro a ha
    rw [mem_presentCol_iff]
    intro hac
    have hmem : c ∈ highMissingRow E 0 2 a := mem_highMissingRow_iff.mpr ⟨hc.1, hac⟩
    rw [hcon a ha] at hmem
    exact hc.2 hmem
  have hle := Finset.card_le_card hsub
  have hcol := presentCol_card_le_three hE (by decide : (0 : Fin 4) < 2) c
  rw [highSet_card] at hle
  omega

private def mkThreeThreeTwo (P₀ P₁ : Finset (Fin 8)) : Fin 3 → Finset (Fin 8)
  | 0 => P₀
  | 1 => P₁
  | 2 => lowSet

private lemma isThreeThreeTwoBlockPartition_mk {P₀ P₁ : Finset (Fin 8)}
    (h0 : P₀ ⊆ highSet) (h1 : P₁ ⊆ highSet) (hdisj : Disjoint P₀ P₁)
    (hc0 : P₀.card = 3) (hc1 : P₁.card = 3) :
    IsThreeThreeTwoBlockPartition (mkThreeThreeTwo P₀ P₁) ∧ P₀ ∪ P₁ = highSet := by
  have hunion : P₀ ∪ P₁ = highSet := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset h0 h1)
    rw [Finset.card_union_of_disjoint hdisj, hc0, hc1, highSet_card]
  refine ⟨⟨?_, ?_, hc0, hc1, lowSet_card⟩, hunion⟩
  · intro r _ s _ hrs
    fin_cases r <;> fin_cases s <;> try exact absurd rfl hrs
    · exact hdisj
    · exact Finset.disjoint_of_subset_left h0 disjoint_highSet_lowSet
    · exact hdisj.symm
    · exact Finset.disjoint_of_subset_left h1 disjoint_highSet_lowSet
    · exact Finset.disjoint_of_subset_right h0 disjoint_highSet_lowSet.symm
    · exact Finset.disjoint_of_subset_right h1 disjoint_highSet_lowSet.symm
  · ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    rcases mem_highSet_or_lowSet u with huH | huL
    · rw [← hunion, Finset.mem_union] at huH
      rcases huH with hu0 | hu1
      · exact ⟨0, hu0⟩
      · exact ⟨1, hu1⟩
    · exact ⟨2, huL⟩

private lemma isCrossBlockEdge_mk {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) {i j : Fin 4} (hij : i < j)
    {P₀ P₁ Q₀ Q₁ : Finset (Fin 8)}
    (hP0 : P₀ ⊆ highSet) (hP1 : P₁ ⊆ highSet) (hPdisj : Disjoint P₀ P₁)
    (hPunion : P₀ ∪ P₁ = highSet)
    (hQ0 : Q₀ ⊆ highSet) (hQ1 : Q₁ ⊆ highSet)
    (hQunion : Q₀ ∪ Q₁ = highSet)
    (hH0 : ∀ u ∈ P₀, ∀ v ∈ highSet, (u, v) ∈ E i j ↔ v ∈ Q₁)
    (hH1 : ∀ u ∈ P₁, ∀ v ∈ highSet, (u, v) ∈ E i j ↔ v ∈ Q₀) :
    IsCrossBlockEdge (mkThreeThreeTwo P₀ P₁) (mkThreeThreeTwo Q₀ Q₁) (E i j) := by
  intro u v
  rcases mem_highSet_or_lowSet u with huH | huL <;>
    rcases mem_highSet_or_lowSet v with hvH | hvL
  · have hu : u ∈ P₀ ∨ u ∈ P₁ := Finset.mem_union.mp (hPunion.symm ▸ huH)
    have hnotL_u : u ∉ lowSet := Finset.disjoint_left.mp disjoint_highSet_lowSet huH
    have hnotL_v : v ∉ lowSet := Finset.disjoint_left.mp disjoint_highSet_lowSet hvH
    rcases hu with hu0 | hu1
    · rw [hH0 u hu0 v hvH]
      constructor
      · intro hv1
        exact ⟨0, 1, by decide, hu0, hv1⟩
      · rintro ⟨r, s, hrs, hur, hvs⟩
        fin_cases r <;> fin_cases s <;> dsimp only [mkThreeThreeTwo] at hur hvs
        · exact absurd rfl hrs
        · exact hvs
        · exact absurd hvs hnotL_v
        · exact absurd hur (Finset.disjoint_left.mp hPdisj hu0)
        · exact absurd rfl hrs
        · exact absurd hur (Finset.disjoint_left.mp hPdisj hu0)
        · exact absurd hur hnotL_u
        · exact absurd hur hnotL_u
        · exact absurd rfl hrs
    · rw [hH1 u hu1 v hvH]
      constructor
      · intro hv0
        exact ⟨1, 0, by decide, hu1, hv0⟩
      · rintro ⟨r, s, hrs, hur, hvs⟩
        fin_cases r <;> fin_cases s <;> dsimp only [mkThreeThreeTwo] at hur hvs
        · exact absurd rfl hrs
        · exact absurd hur (Finset.disjoint_left.mp hPdisj.symm hu1)
        · exact absurd hur (Finset.disjoint_left.mp hPdisj.symm hu1)
        · exact hvs
        · exact absurd rfl hrs
        · exact absurd hvs hnotL_v
        · exact absurd hur hnotL_u
        · exact absurd hur hnotL_u
        · exact absurd rfl hrs
  · constructor
    · intro _
      have hu : u ∈ P₀ ∨ u ∈ P₁ := Finset.mem_union.mp (hPunion.symm ▸ huH)
      rcases hu with hu0 | hu1
      · exact ⟨0, 2, by decide, hu0, hvL⟩
      · exact ⟨1, 2, by decide, hu1, hvL⟩
    · intro _
      exact mem_of_highSet_lowSet hE hij huH hvL
  · constructor
    · intro _
      have hv : v ∈ Q₀ ∨ v ∈ Q₁ := Finset.mem_union.mp (hQunion.symm ▸ hvH)
      rcases hv with hv0 | hv1
      · exact ⟨2, 0, by decide, huL, hv0⟩
      · exact ⟨2, 1, by decide, huL, hv1⟩
    · intro _
      exact mem_of_lowSet_highSet hE hij huL hvH
  · constructor
    · intro huv
      exfalso
      exact not_mem_of_lowSet hE hij huL hvL huv
    · rintro ⟨r, s, hrs, hur, hvs⟩
      exfalso
      have hnotP0 : u ∉ P₀ := fun h ↦ Finset.disjoint_left.mp disjoint_highSet_lowSet (hP0 h) huL
      have hnotP1 : u ∉ P₁ := fun h ↦ Finset.disjoint_left.mp disjoint_highSet_lowSet (hP1 h) huL
      have hnotQ0 : v ∉ Q₀ := fun h ↦ Finset.disjoint_left.mp disjoint_highSet_lowSet (hQ0 h) hvL
      have hnotQ1 : v ∉ Q₁ := fun h ↦ Finset.disjoint_left.mp disjoint_highSet_lowSet (hQ1 h) hvL
      fin_cases r <;> fin_cases s <;> dsimp only [mkThreeThreeTwo] at hur hvs
      all_goals
        first
        | exact absurd rfl hrs
        | exact hnotP0 hur
        | exact hnotP1 hur
        | exact hnotQ0 hvs
        | exact hnotQ1 hvs

private lemma build_coord_blocks_to_23 {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) {i : Fin 4} (hi2 : i < 2) (hi3 : i < 3)
    {B₂₀ B₂₁ B₃₀ B₃₁ : Finset (Fin 8)}
    (hB₂₀ : B₂₀ ⊆ highSet) (hB₂₁ : B₂₁ ⊆ highSet) (hB₂disj : Disjoint B₂₀ B₂₁)
    (hB₂c₀ : B₂₀.card = 3) (hB₂c₁ : B₂₁.card = 3)
    (hB₃₀ : B₃₀ ⊆ highSet) (hB₃₁ : B₃₁ ⊆ highSet) (hB₃disj : Disjoint B₃₀ B₃₁)
    (hB₃c₀ : B₃₀.card = 3) (hB₃c₁ : B₃₁.card = 3)
    (hdich : ∀ x ∈ highSet,
      (highMissingRow E i 2 x = B₂₀ ∧ highMissingRow E i 3 x = B₃₀) ∨
      (highMissingRow E i 2 x = B₂₁ ∧ highMissingRow E i 3 x = B₃₁)) :
    let C₀ := highSet.filter fun x ↦ highMissingRow E i 2 x = B₂₁
    let C₁ := highSet.filter fun x ↦ highMissingRow E i 2 x = B₂₀
    IsThreeThreeTwoBlockPartition (mkThreeThreeTwo C₀ C₁) ∧
      C₀ ⊆ highSet ∧ C₁ ⊆ highSet ∧ Disjoint C₀ C₁ ∧ C₀ ∪ C₁ = highSet ∧
      C₀.card = 3 ∧ C₁.card = 3 ∧
      IsCrossBlockEdge (mkThreeThreeTwo C₀ C₁) (mkThreeThreeTwo B₂₀ B₂₁) (E i 2) ∧
      IsCrossBlockEdge (mkThreeThreeTwo C₀ C₁) (mkThreeThreeTwo B₃₀ B₃₁) (E i 3) := by
  intro C₀ C₁
  have hB₂ne : B₂₀ ≠ B₂₁ := by
    intro heq
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < B₂₀.card)
    have hc' : c ∈ B₂₁ := heq ▸ hc
    exact Finset.disjoint_left.mp hB₂disj hc hc'
  have hC₀sub : C₀ ⊆ highSet := Finset.filter_subset _ _
  have hC₁sub : C₁ ⊆ highSet := Finset.filter_subset _ _
  have hCdisj : Disjoint C₀ C₁ := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [C₀, C₁, Finset.mem_filter] at hx0 hx1
    exact hB₂ne (hx1.2.symm.trans hx0.2)
  have hCunion : C₀ ∪ C₁ = highSet := by
    ext x
    simp only [C₀, C₁, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (hx | hx) <;> exact hx.1
    · intro hx
      rcases hdich x hx with h0 | h1
      · exact Or.inr ⟨hx, h0.1⟩
      · exact Or.inl ⟨hx, h1.1⟩
  have hCsum : C₀.card + C₁.card = 6 := by
    rw [← Finset.card_union_of_disjoint hCdisj, hCunion, highSet_card]
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < B₂₀.card)
  have hC₀le : C₀.card ≤ 3 := by
    have hsub : C₀ ⊆ presentCol E i 2 c₀ := by
      intro x hx
      simp only [C₀, Finset.mem_filter] at hx
      rw [mem_presentCol_iff]
      intro hxc
      have hmem : c₀ ∈ highMissingRow E i 2 x := mem_highMissingRow_iff.mpr ⟨hB₂₀ hc₀, hxc⟩
      rw [hx.2] at hmem
      exact Finset.disjoint_left.mp hB₂disj hc₀ hmem
    exact (Finset.card_le_card hsub).trans (presentCol_card_le_three hE hi2 c₀)
  obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by omega : 0 < B₂₁.card)
  have hC₁le : C₁.card ≤ 3 := by
    have hsub : C₁ ⊆ presentCol E i 2 c₁ := by
      intro x hx
      simp only [C₁, Finset.mem_filter] at hx
      rw [mem_presentCol_iff]
      intro hxc
      have hmem : c₁ ∈ highMissingRow E i 2 x := mem_highMissingRow_iff.mpr ⟨hB₂₁ hc₁, hxc⟩
      rw [hx.2] at hmem
      exact Finset.disjoint_left.mp hB₂disj.symm hc₁ hmem
    exact (Finset.card_le_card hsub).trans (presentCol_card_le_three hE hi2 c₁)
  have hCc₀ : C₀.card = 3 := by omega
  have hCc₁ : C₁.card = 3 := by omega
  obtain ⟨hCpart, _⟩ := isThreeThreeTwoBlockPartition_mk hC₀sub hC₁sub hCdisj hCc₀ hCc₁
  obtain ⟨_, hB₂union⟩ := isThreeThreeTwoBlockPartition_mk hB₂₀ hB₂₁ hB₂disj hB₂c₀ hB₂c₁
  obtain ⟨_, hB₃union⟩ := isThreeThreeTwoBlockPartition_mk hB₃₀ hB₃₁ hB₃disj hB₃c₀ hB₃c₁
  have hE2 : IsCrossBlockEdge (mkThreeThreeTwo C₀ C₁) (mkThreeThreeTwo B₂₀ B₂₁) (E i 2) := by
    apply isCrossBlockEdge_mk hE hi2 hC₀sub hC₁sub hCdisj hCunion hB₂₀ hB₂₁ hB₂union
    · intro x hx c hcH
      simp only [C₀, Finset.mem_filter] at hx
      rw [← hx.2, mem_highMissingRow_iff]
      exact ⟨fun h ↦ ⟨hcH, h⟩, fun h ↦ h.2⟩
    · intro x hx c hcH
      simp only [C₁, Finset.mem_filter] at hx
      rw [← hx.2, mem_highMissingRow_iff]
      exact ⟨fun h ↦ ⟨hcH, h⟩, fun h ↦ h.2⟩
  have hE3 : IsCrossBlockEdge (mkThreeThreeTwo C₀ C₁) (mkThreeThreeTwo B₃₀ B₃₁) (E i 3) := by
    apply isCrossBlockEdge_mk hE hi3 hC₀sub hC₁sub hCdisj hCunion hB₃₀ hB₃₁ hB₃union
    · intro x hx d hdH
      simp only [C₀, Finset.mem_filter] at hx
      have h3eq : highMissingRow E i 3 x = B₃₁ := by
        rcases hdich x hx.1 with h0 | h1
        · exact absurd (hx.2.symm.trans h0.1) hB₂ne.symm
        · exact h1.2
      rw [← h3eq, mem_highMissingRow_iff]
      exact ⟨fun h ↦ ⟨hdH, h⟩, fun h ↦ h.2⟩
    · intro x hx d hdH
      simp only [C₁, Finset.mem_filter] at hx
      have h3eq : highMissingRow E i 3 x = B₃₀ := by
        rcases hdich x hx.1 with h0 | h1
        · exact h0.2
        · exact absurd (hx.2.symm.trans h1.1) hB₂ne
      rw [← h3eq, mem_highMissingRow_iff]
      exact ⟨fun h ↦ ⟨hdH, h⟩, fun h ↦ h.2⟩
  exact ⟨hCpart, hC₀sub, hC₁sub, hCdisj, hCunion, hCc₀, hCc₁, hE2, hE3⟩

/-- Finite Certificate B (unrestricted): every canonical balanced lower profile `E` admits a common
`3+3+2` block system `A` with low block `{6, 7}` in every coordinate. -/
theorem canonicalBalancedLowerProfile_exists_common_blocks
    {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) :
    ∃ A : Fin 4 → Fin 3 → Finset (Fin 8),
      HasCommonThreeThreeTwoBlocks E A ∧ HasLowBlockTwo A := by
  obtain ⟨a₂, ha₂, hne⟩ := step4_exists_distinct_coord0 hE
  obtain ⟨h2c0, h3c0, hrow0, hcol0⟩ := step3_coord0_structure hE zero_mem_highSet
  obtain ⟨h2ca, h3ca, hrowa, hcola⟩ := step3_coord0_structure hE ha₂
  have hdich_a := step4_coord0_dichotomy hE ha₂ zero_mem_highSet
  have hdisj2 : Disjoint (highMissingRow E 0 2 a₂) (highMissingRow E 0 2 0) := by
    rcases hdich_a with ⟨heq, _⟩ | ⟨hd2, _⟩
    · exact absurd heq hne
    · exact hd2
  have hdisj3 : Disjoint (highMissingRow E 0 3 a₂) (highMissingRow E 0 3 0) := by
    rcases hdich_a with ⟨heq, _⟩ | ⟨_, hd3⟩
    · exact absurd heq hne
    · exact hd3
  let B₂₀ := highMissingRow E 0 2 a₂
  let B₂₁ := highMissingRow E 0 2 0
  let B₃₀ := highMissingRow E 0 3 a₂
  let B₃₁ := highMissingRow E 0 3 0
  have hB₂₀ : B₂₀ ⊆ highSet := highMissingRow_subset E 0 2 a₂
  have hB₂₁ : B₂₁ ⊆ highSet := highMissingRow_subset E 0 2 0
  have hB₃₀ : B₃₀ ⊆ highSet := highMissingRow_subset E 0 3 a₂
  have hB₃₁ : B₃₁ ⊆ highSet := highMissingRow_subset E 0 3 0
  obtain ⟨hP2, hB₂union⟩ := isThreeThreeTwoBlockPartition_mk hB₂₀ hB₂₁ hdisj2 h2ca h2c0
  obtain ⟨hP3, hB₃union⟩ := isThreeThreeTwoBlockPartition_mk hB₃₀ hB₃₁ hdisj3 h3ca h3c0
  have hE23 : IsCrossBlockEdge (mkThreeThreeTwo B₂₀ B₂₁) (mkThreeThreeTwo B₃₀ B₃₁) (E 2 3) := by
    apply isCrossBlockEdge_mk hE (by decide : (2 : Fin 4) < 3)
      hB₂₀ hB₂₁ hdisj2 hB₂union hB₃₀ hB₃₁ hB₃union
    · intro c hc d hdH
      have hnot : (c, d) ∈ E 2 3 ↔ d ∉ presentRow E 2 3 c := by rw [mem_presentRow_iff, not_not]
      rw [hnot, hrowa c hc]
      have hd : d ∈ B₃₀ ∨ d ∈ B₃₁ := Finset.mem_union.mp (hB₃union.symm ▸ hdH)
      constructor
      · intro hdnot
        rcases hd with h0 | h1
        · exact absurd h0 hdnot
        · exact h1
      · intro hd1 hd0
        exact Finset.disjoint_left.mp hdisj3 hd0 hd1
    · intro c hc d hdH
      have hnot : (c, d) ∈ E 2 3 ↔ d ∉ presentRow E 2 3 c := by rw [mem_presentRow_iff, not_not]
      rw [hnot, hrow0 c hc]
      have hd : d ∈ B₃₀ ∨ d ∈ B₃₁ := Finset.mem_union.mp (hB₃union.symm ▸ hdH)
      constructor
      · intro hdnot
        rcases hd with h0 | h1
        · exact h0
        · exact absurd h1 hdnot
      · intro hd0 hd1
        exact Finset.disjoint_left.mp hdisj3 hd0 hd1
  have hdich0 : ∀ a ∈ highSet,
      (highMissingRow E 0 2 a = B₂₀ ∧ highMissingRow E 0 3 a = B₃₀) ∨
      (highMissingRow E 0 2 a = B₂₁ ∧ highMissingRow E 0 3 a = B₃₁) := by
    intro a ha
    have hcpos : 0 < (highMissingRow E 0 2 a).card := by
      have := (step3_coord0_structure hE ha).1
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hcpos
    have hcH : c ∈ highSet := highMissingRow_subset E 0 2 a hc
    have hc2 : c ∈ B₂₀ ∨ c ∈ B₂₁ := Finset.mem_union.mp (hB₂union.symm ▸ hcH)
    rcases hc2 with hc_a | hc_0
    · left
      rcases step4_coord0_dichotomy hE ha ha₂ with h | ⟨hd2, _⟩
      · exact h
      · exact absurd hc_a (Finset.disjoint_left.mp hd2 hc)
    · right
      rcases step4_coord0_dichotomy hE ha zero_mem_highSet with h | ⟨hd2, _⟩
      · exact h
      · exact absurd hc_0 (Finset.disjoint_left.mp hd2 hc)
  obtain ⟨hP0, hA₀₀sub, hA₀₁sub, hA₀disj, hA₀union, hA₀c₀, hA₀c₁, hE02, hE03⟩ :=
    build_coord_blocks_to_23 hE (by decide : (0 : Fin 4) < 2) (by decide : (0 : Fin 4) < 3)
      hB₂₀ hB₂₁ hdisj2 h2ca h2c0 hB₃₀ hB₃₁ hdisj3 h3ca h3c0 hdich0
  have hdich1 : ∀ b ∈ highSet,
      (highMissingRow E 1 2 b = B₂₀ ∧ highMissingRow E 1 3 b = B₃₀) ∨
      (highMissingRow E 1 2 b = B₂₁ ∧ highMissingRow E 1 3 b = B₃₁) := by
    intro b hb
    obtain ⟨hb2, hb3, hrowb, hcolb⟩ := step5_coord1_structure hE hb
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (highMissingRow E 1 2 b).card)
    have hcH : c ∈ highSet := highMissingRow_subset E 1 2 b hc
    have hc2 : c ∈ B₂₀ ∨ c ∈ B₂₁ := Finset.mem_union.mp (hB₂union.symm ▸ hcH)
    rcases hc2 with hc_a | hc_0
    · left
      have heq3 : highMissingRow E 1 3 b = B₃₀ :=
        (hrowb c hc).symm.trans (hrowa c hc_a)
      obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (highMissingRow E 1 3 b).card)
      have hd' : d ∈ B₃₀ := heq3 ▸ hd
      have heq2 : highMissingRow E 1 2 b = B₂₀ :=
        (hcolb d hd).symm.trans (hcola d hd')
      exact ⟨heq2, heq3⟩
    · right
      have heq3 : highMissingRow E 1 3 b = B₃₁ :=
        (hrowb c hc).symm.trans (hrow0 c hc_0)
      obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (highMissingRow E 1 3 b).card)
      have hd' : d ∈ B₃₁ := heq3 ▸ hd
      have heq2 : highMissingRow E 1 2 b = B₂₁ :=
        (hcolb d hd).symm.trans (hcol0 d hd')
      exact ⟨heq2, heq3⟩
  obtain ⟨hP1, hA₁₀sub, hA₁₁sub, hA₁disj, hA₁union, hA₁c₀, hA₁c₁, hE12, hE13⟩ :=
    build_coord_blocks_to_23 hE (by decide : (1 : Fin 4) < 2) (by decide : (1 : Fin 4) < 3)
      hB₂₀ hB₂₁ hdisj2 h2ca h2c0 hB₃₀ hB₃₁ hdisj3 h3ca h3c0 hdich1
  let A₀₀ := highSet.filter fun a ↦ highMissingRow E 0 2 a = B₂₁
  let A₀₁ := highSet.filter fun a ↦ highMissingRow E 0 2 a = B₂₀
  let A₁₀ := highSet.filter fun b ↦ highMissingRow E 1 2 b = B₂₁
  let A₁₁ := highSet.filter fun b ↦ highMissingRow E 1 2 b = B₂₀
  have hB₃₀c : B₃₀.card = 3 := h3ca
  have hB₃₁c : B₃₁.card = 3 := h3c0
  have hA₁₀c : A₁₀.card = 3 := hA₁c₀
  have hA₁₁c : A₁₁.card = 3 := hA₁c₁
  have hE01 : IsCrossBlockEdge (mkThreeThreeTwo A₀₀ A₀₁) (mkThreeThreeTwo A₁₀ A₁₁) (E 0 1) := by
    apply isCrossBlockEdge_mk hE (by decide : (0 : Fin 4) < 1)
      hA₀₀sub hA₀₁sub hA₀disj hA₀union hA₁₀sub hA₁₁sub hA₁union
    · intro a ha b hbH
      have hmiss0 : ∀ b' ∈ A₁₀, (a, b') ∉ E 0 1 := by
        intro b' hb' hab'
        obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < B₃₁.card)
        have hdH : d ∈ highSet := hB₃₁ hd
        have had : (a, d) ∈ E 0 3 :=
          (hE03 a d).mpr ⟨0, 1, by decide, ha, hd⟩
        have hbd : (b', d) ∈ E 1 3 :=
          (hE13 b' d).mpr ⟨0, 1, by decide, hb', hd⟩
        exact hE.1 a b' 6 d
          ⟨hab',
           mem_of_highSet_lowSet hE (by decide) (hA₀₀sub ha) six_mem_lowSet,
           had,
           mem_of_highSet_lowSet hE (by decide) (hA₁₀sub hb') six_mem_lowSet,
           hbd,
           mem_of_lowSet_highSet hE (by decide) six_mem_lowSet hdH⟩
      have hsub : A₁₀ ⊆ presentRow E 0 1 a := fun b' hb' ↦ mem_presentRow_iff.mpr (hmiss0 b' hb')
      have heq : presentRow E 0 1 a = A₁₀ := by
        symm
        apply Finset.eq_of_subset_of_card_le hsub
        have hle := presentRow_card_le_three hE (by decide : (0 : Fin 4) < 1) a
        omega
      have hnot : (a, b) ∈ E 0 1 ↔ b ∉ presentRow E 0 1 a := by rw [mem_presentRow_iff, not_not]
      rw [hnot, heq]
      have hb : b ∈ A₁₀ ∨ b ∈ A₁₁ := Finset.mem_union.mp (hA₁union.symm ▸ hbH)
      constructor
      · intro hnot0
        rcases hb with hb0 | hb1
        · exact absurd hb0 hnot0
        · exact hb1
      · intro hb1 hb0
        exact Finset.disjoint_left.mp hA₁disj hb0 hb1
    · intro a ha b hbH
      have hmiss1 : ∀ b' ∈ A₁₁, (a, b') ∉ E 0 1 := by
        intro b' hb' hab'
        obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < B₃₀.card)
        have hdH : d ∈ highSet := hB₃₀ hd
        have had : (a, d) ∈ E 0 3 :=
          (hE03 a d).mpr ⟨1, 0, by decide, ha, hd⟩
        have hbd : (b', d) ∈ E 1 3 :=
          (hE13 b' d).mpr ⟨1, 0, by decide, hb', hd⟩
        exact hE.1 a b' 6 d
          ⟨hab',
           mem_of_highSet_lowSet hE (by decide) (hA₀₁sub ha) six_mem_lowSet,
           had,
           mem_of_highSet_lowSet hE (by decide) (hA₁₁sub hb') six_mem_lowSet,
           hbd,
           mem_of_lowSet_highSet hE (by decide) six_mem_lowSet hdH⟩
      have hsub : A₁₁ ⊆ presentRow E 0 1 a := fun b' hb' ↦ mem_presentRow_iff.mpr (hmiss1 b' hb')
      have heq : presentRow E 0 1 a = A₁₁ := by
        symm
        apply Finset.eq_of_subset_of_card_le hsub
        have hle := presentRow_card_le_three hE (by decide : (0 : Fin 4) < 1) a
        omega
      have hnot : (a, b) ∈ E 0 1 ↔ b ∉ presentRow E 0 1 a := by rw [mem_presentRow_iff, not_not]
      rw [hnot, heq]
      have hb : b ∈ A₁₀ ∨ b ∈ A₁₁ := Finset.mem_union.mp (hA₁union.symm ▸ hbH)
      constructor
      · intro hnot1
        rcases hb with hb0 | hb1
        · exact hb0
        · exact absurd hb1 hnot1
      · intro hb0 hb1
        exact Finset.disjoint_left.mp hA₁disj hb0 hb1
  let A : Fin 4 → Fin 3 → Finset (Fin 8) :=
    fun i ↦
      match i with
      | 0 => mkThreeThreeTwo A₀₀ A₀₁
      | 1 => mkThreeThreeTwo A₁₀ A₁₁
      | 2 => mkThreeThreeTwo B₂₀ B₂₁
      | 3 => mkThreeThreeTwo B₃₀ B₃₁
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact hP0
    · exact hP1
    · exact hP2
    · exact hP3
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · exact hE01
    · exact hE02
    · exact hE03
    · exact hE12
    · exact hE13
    · exact hE23
  · intro i
    fin_cases i <;> rfl

/-- Finite Certificate A: in any canonical balanced lower profile `E`, `E 0 1` is a `3+3+2`
cross-block graph with low block `{6, 7}` on both sides. -/
theorem canonicalBalancedLowerProfile_e01_crossBlock
    {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E) :
    ∃ B₀ B₁ : Fin 3 → Finset (Fin 8),
      IsThreeThreeTwoBlockPartition B₀ ∧
      IsThreeThreeTwoBlockPartition B₁ ∧
      B₀ 2 = {6, 7} ∧
      B₁ 2 = {6, 7} ∧
      IsCrossBlockEdge B₀ B₁ (E 0 1) := by
  obtain ⟨A, hA, hL⟩ := canonicalBalancedLowerProfile_exists_common_blocks hE
  exact ⟨A 0, A 1, hA.1 0, hA.1 1, hL 0, hL 1, hA.2 0 1 (by decide)⟩

private def swapZeroOne (r : Fin 3) : Fin 3 :=
  match r with
  | 0 => 1
  | 1 => 0
  | 2 => 2

private lemma swapZeroOne_ne_iff {r s : Fin 3} :
    swapZeroOne r ≠ swapZeroOne s ↔ r ≠ s := by
  fin_cases r <;> fin_cases s <;> decide

private lemma isThreeThreeTwoBlockPartition_swap {B : Fin 3 → Finset (Fin 8)}
    (hB : IsThreeThreeTwoBlockPartition B) :
    IsThreeThreeTwoBlockPartition (fun r ↦ B (swapZeroOne r)) := by
  rcases hB with ⟨hdisj, hunion, h0, h1, h2⟩
  refine ⟨?_, ?_, h1, h0, h2⟩
  · intro r _ s _ hrs
    exact hdisj (Set.mem_univ _) (Set.mem_univ _) (swapZeroOne_ne_iff.mpr hrs)
  · rw [← hunion]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨swapZeroOne r, hr⟩
    · rintro ⟨r, hr⟩
      refine ⟨swapZeroOne r, ?_⟩
      fin_cases r <;> exact hr

private lemma isCrossBlockEdge_swap {B₀ B₁ : Fin 3 → Finset (Fin 8)}
    {G : Finset (Fin 8 × Fin 8)} (hG : IsCrossBlockEdge B₀ B₁ G) :
    IsCrossBlockEdge (fun r ↦ B₀ (swapZeroOne r)) (fun r ↦ B₁ (swapZeroOne r)) G := by
  intro u v
  rw [hG u v]
  constructor
  · rintro ⟨r, s, hrs, hu, hv⟩
    refine ⟨swapZeroOne r, swapZeroOne s, swapZeroOne_ne_iff.mpr hrs, ?_, ?_⟩
    · fin_cases r <;> exact hu
    · fin_cases s <;> exact hv
  · rintro ⟨r, s, hrs, hu, hv⟩
    exact ⟨swapZeroOne r, swapZeroOne s, swapZeroOne_ne_iff.mpr hrs, hu, hv⟩

private lemma align_canonical_blocks_aux {G : Finset (Fin 8 × Fin 8)}
    {B₀ B₁ : Fin 3 → Finset (Fin 8)}
    (hB₀ : IsThreeThreeTwoBlockPartition B₀) (hB₁ : IsThreeThreeTwoBlockPartition B₁)
    (hB : IsCrossBlockEdge B₀ B₁ G)
    (hcan : IsCrossBlockEdge canonicalThreeThreeTwoBlocks canonicalThreeThreeTwoBlocks G)
    {r₀ : Fin 3} (hr₀ : r₀ = 0 ∨ r₀ = 1) (hzero : (0 : Fin 8) ∈ B₀ r₀) :
    B₀ r₀ = {0, 1, 2} ∧ B₁ r₀ = {0, 1, 2} := by
  have h1sub : B₁ r₀ ⊆ {0, 1, 2} := by
    intro b hb
    have hnot : (0, b) ∉ G := by
      rw [hB 0 b]
      rintro ⟨r, s, hrs, h0r, hbs⟩
      have hr : r = r₀ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hB₀.1 (Set.mem_univ _) (Set.mem_univ _) hne) h0r hzero
      have hs : s = r₀ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hB₁.1 (Set.mem_univ _) (Set.mem_univ _) hne) hbs hb
      exact hrs (hr.trans hs.symm)
    have hbmem : b ∈ canonicalThreeThreeTwoBlocks 0 ∨
        b ∈ canonicalThreeThreeTwoBlocks 1 ∨
        b ∈ canonicalThreeThreeTwoBlocks 2 := by
      have hunion := isThreeThreeTwoBlockPartition_canonicalThreeThreeTwoBlocks.2.1
      have hbm : b ∈ Finset.univ.biUnion canonicalThreeThreeTwoBlocks := by
        rw [hunion]
        exact Finset.mem_univ b
      rw [Finset.mem_biUnion] at hbm
      rcases hbm with ⟨s, _, hbs⟩
      fin_cases s
      · exact Or.inl hbs
      · exact Or.inr (Or.inl hbs)
      · exact Or.inr (Or.inr hbs)
    rcases hbmem with hb0 | hb1 | hb2
    · exact hb0
    · exfalso
      exact hnot ((hcan 0 b).mpr ⟨0, 1, by decide, by decide, hb1⟩)
    · exfalso
      exact hnot ((hcan 0 b).mpr ⟨0, 2, by decide, by decide, hb2⟩)
  have h1card : (B₁ r₀).card = 3 := by
    rcases hr₀ with rfl | rfl
    · exact hB₁.2.2.1
    · exact hB₁.2.2.2.1
  have h1eq : B₁ r₀ = {0, 1, 2} :=
    Finset.eq_of_subset_of_card_le h1sub (by rw [h1card]; decide)
  have h0sub : B₀ r₀ ⊆ {0, 1, 2} := by
    intro a ha
    have h0in1 : (0 : Fin 8) ∈ B₁ r₀ := by rw [h1eq]; decide
    have hnot : (a, 0) ∉ G := by
      rw [hB a 0]
      rintro ⟨r, s, hrs, har, h0s⟩
      have hr : r = r₀ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hB₀.1 (Set.mem_univ _) (Set.mem_univ _) hne) har ha
      have hs : s = r₀ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hB₁.1 (Set.mem_univ _) (Set.mem_univ _) hne) h0s h0in1
      exact hrs (hr.trans hs.symm)
    have hamem : a ∈ canonicalThreeThreeTwoBlocks 0 ∨
        a ∈ canonicalThreeThreeTwoBlocks 1 ∨
        a ∈ canonicalThreeThreeTwoBlocks 2 := by
      have hunion := isThreeThreeTwoBlockPartition_canonicalThreeThreeTwoBlocks.2.1
      have ham : a ∈ Finset.univ.biUnion canonicalThreeThreeTwoBlocks := by
        rw [hunion]
        exact Finset.mem_univ a
      rw [Finset.mem_biUnion] at ham
      rcases ham with ⟨r, _, har⟩
      fin_cases r
      · exact Or.inl har
      · exact Or.inr (Or.inl har)
      · exact Or.inr (Or.inr har)
    rcases hamem with ha0 | ha1 | ha2
    · exact ha0
    · exfalso
      exact hnot ((hcan a 0).mpr ⟨1, 0, by decide, ha1, by decide⟩)
    · exfalso
      exact hnot ((hcan a 0).mpr ⟨2, 0, by decide, ha2, by decide⟩)
  have h0card : (B₀ r₀).card = 3 := by
    rcases hr₀ with rfl | rfl
    · exact hB₀.2.2.1
    · exact hB₀.2.2.2.1
  have h0eq : B₀ r₀ = {0, 1, 2} :=
    Finset.eq_of_subset_of_card_le h0sub (by rw [h0card]; decide)
  exact ⟨h0eq, h1eq⟩

private lemma mem_three_four_five_of_not_mem (x : Fin 8)
    (hnot0 : x ∉ ({0, 1, 2} : Finset (Fin 8)))
    (hnot2 : x ∉ ({6, 7} : Finset (Fin 8))) :
    x ∈ ({3, 4, 5} : Finset (Fin 8)) := by
  revert x hnot0 hnot2
  decide

private lemma zero_not_mem_six_seven : (0 : Fin 8) ∉ ({6, 7} : Finset (Fin 8)) := by decide

private lemma other_block_eq_three_four_five {B : Fin 3 → Finset (Fin 8)}
    (hB : IsThreeThreeTwoBlockPartition B) (hL : B 2 = {6, 7})
    (r₀ r₁ : Fin 3) (hr01 : r₀ ≠ r₁) (hr12 : r₁ ≠ 2)
    (hB0 : B r₀ = {0, 1, 2}) :
    B r₁ = {3, 4, 5} := by
  have hsub : B r₁ ⊆ {3, 4, 5} := by
    intro x hx
    have hnot0 : x ∉ B r₀ := Finset.disjoint_left.mp
      (hB.1 (Set.mem_univ _) (Set.mem_univ _) hr01.symm) hx
    have hnot2 : x ∉ B 2 := Finset.disjoint_left.mp
      (hB.1 (Set.mem_univ _) (Set.mem_univ _) hr12) hx
    rw [hB0] at hnot0
    rw [hL] at hnot2
    exact mem_three_four_five_of_not_mem x hnot0 hnot2
  have hcard : (B r₁).card = 3 := by
    fin_cases r₁
    · exact hB.2.2.1
    · exact hB.2.2.2.1
    · exact absurd rfl hr12
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)

/-- Coordinate-fixed aligned version of Finite Certificate B: when `E 0 1` already has the fixed
canonical `3+3+2` cross-block form on `{0, 1, 2}`, `{3, 4, 5}`, `{6, 7}`, there exists a common
`3+3+2` block system `A` with `A 0 = canonicalThreeThreeTwoBlocks`,
`A 1 = canonicalThreeThreeTwoBlocks`, and low block `{6, 7}` on all four coordinates. -/
theorem canonicalBalancedLowerProfile_e01_fixed_aligned
    {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E)
    (h01 : IsCrossBlockEdge canonicalThreeThreeTwoBlocks canonicalThreeThreeTwoBlocks (E 0 1)) :
    ∃ A : Fin 4 → Fin 3 → Finset (Fin 8),
      HasCommonThreeThreeTwoBlocks E A ∧
      A 0 = canonicalThreeThreeTwoBlocks ∧
      A 1 = canonicalThreeThreeTwoBlocks ∧
      HasLowBlockTwo A := by
  obtain ⟨A, hA, hL⟩ := canonicalBalancedLowerProfile_exists_common_blocks hE
  have h0in : (0 : Fin 8) ∈ A 0 0 ∨ (0 : Fin 8) ∈ A 0 1 := by
    have hmem : (0 : Fin 8) ∈ Finset.univ.biUnion (A 0) := by
      rw [(hA.1 0).2.1]
      exact Finset.mem_univ 0
    rw [Finset.mem_biUnion] at hmem
    rcases hmem with ⟨r, _, hr⟩
    fin_cases r
    · exact Or.inl hr
    · exact Or.inr hr
    · exfalso
      change (0 : Fin 8) ∈ A 0 2 at hr
      rw [hL 0] at hr
      exact zero_not_mem_six_seven hr
  rcases h0in with h00 | h01m
  · obtain ⟨hA00, hA10⟩ := align_canonical_blocks_aux
      (hA.1 0) (hA.1 1) (hA.2 0 1 (by decide)) h01 (Or.inl rfl) h00
    have hA01 := other_block_eq_three_four_five
      (hA.1 0) (hL 0) 0 1 (by decide) (by decide) hA00
    have hA11 := other_block_eq_three_four_five
      (hA.1 1) (hL 1) 0 1 (by decide) (by decide) hA10
    have h0eq : A 0 = canonicalThreeThreeTwoBlocks := by
      funext r
      fin_cases r <;> simp [canonicalThreeThreeTwoBlocks, hA00, hA01, hL 0]
    have h1eq : A 1 = canonicalThreeThreeTwoBlocks := by
      funext r
      fin_cases r <;> simp [canonicalThreeThreeTwoBlocks, hA10, hA11, hL 1]
    exact ⟨A, hA, h0eq, h1eq, hL⟩
  · obtain ⟨hA01, hA11⟩ := align_canonical_blocks_aux
      (hA.1 0) (hA.1 1) (hA.2 0 1 (by decide)) h01 (Or.inr rfl) h01m
    have hA00 := other_block_eq_three_four_five
      (hA.1 0) (hL 0) 1 0 (by decide) (by decide) hA01
    have hA10 := other_block_eq_three_four_five
      (hA.1 1) (hL 1) 1 0 (by decide) (by decide) hA11
    let A' : Fin 4 → Fin 3 → Finset (Fin 8) := fun i r ↦ A i (swapZeroOne r)
    have hA' : HasCommonThreeThreeTwoBlocks E A' :=
      ⟨fun i ↦ isThreeThreeTwoBlockPartition_swap (hA.1 i),
       fun i j hij ↦ isCrossBlockEdge_swap (hA.2 i j hij)⟩
    have h0eq : A' 0 = canonicalThreeThreeTwoBlocks := by
      funext r
      fin_cases r <;> simp [A', swapZeroOne, canonicalThreeThreeTwoBlocks, hA00, hA01, hL 0]
    have h1eq : A' 1 = canonicalThreeThreeTwoBlocks := by
      funext r
      fin_cases r <;> simp [A', swapZeroOne, canonicalThreeThreeTwoBlocks, hA10, hA11, hL 1]
    have hL' : HasLowBlockTwo A' := fun i ↦ hL i
    exact ⟨A', hA', h0eq, h1eq, hL'⟩

/-- Finite Certificate B (coordinate-fixed form): if `E` is a canonical balanced lower profile and
`E 0 1` has the fixed canonical `3+3+2` cross-block form on `{0, 1, 2}`, `{3, 4, 5}`, `{6, 7}`,
then `E` admits a common `3+3+2` block system. -/
theorem canonicalBalancedLowerProfile_e01_fixed_implies_common
    {E : Fin 4 → Fin 4 → Finset (Fin 8 × Fin 8)}
    (hE : IsCanonicalBalancedLowerProfile E)
    (h01 : IsCrossBlockEdge canonicalThreeThreeTwoBlocks canonicalThreeThreeTwoBlocks (E 0 1)) :
    ∃ A : Fin 4 → Fin 3 → Finset (Fin 8),
      HasCommonThreeThreeTwoBlocks E A := by
  obtain ⟨A, hA, _⟩ := canonicalBalancedLowerProfile_e01_fixed_aligned hE h01
  exact ⟨A, hA⟩

end Papers.arxiv_2606_16688
