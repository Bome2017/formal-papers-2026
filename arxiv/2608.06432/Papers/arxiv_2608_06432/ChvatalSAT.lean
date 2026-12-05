module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Looney, Jonah McDonald, Allison
   Klingler, Gloria Wu, Jonad Pulaj, Haoze Wu, "Solution Space Partitioning for Extremal Set
   Theory", arXiv:2608.06432, https://arxiv.org/abs/2608.06432, DOI:
   https://doi.org/10.34727/2026/isbn.978-3-85448-093-8_75. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jesse Looney, Jonah McDonald,
Allison Klingler, Gloria Wu, Jonad Pulaj, and Haoze Wu, "Solution Space Partitioning
for Extremal Set Theory", arXiv:2608.06432, https://arxiv.org/abs/2608.06432
(DOI: 10.34727/2026/isbn.978-3-85448-093-8_75).
Original paper copyright (c) 2026 the authors, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2608_06432/README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.CNFFormula
public import PaperLib.Combinatorics.SetFamily.DownsetMatching
public import Papers.arxiv_2608_06432.Calculus

/-!
# SAT Encoding of Chvátal's Conjecture for Solution-Space Partitioning

This module formalizes §5.1 ("Case Study: Chvátal's Conjecture") of Looney, McDonald, Klingler, Wu,
Pulaj, and Wu (`arXiv:2608.06432`), developing the two-family Boolean satisfiability encoding of
counterexamples to Chvátal's Conjecture over `[n]` (`Fin n`), its structural interpretations,
equisatisfiability with `Papers.arxiv_2608_06432.chvatalPred`, and isomorphism invariance.

Specifically:
1. **Counterexample pairs, minimal downsets, and maximal intersecting subfamilies**:
   `Papers.arxiv_2608_06432.IsChvatalCounterexamplePair`,
   `Papers.arxiv_2608_06432.IsMinimalDownsetContaining`, and
   `Papers.arxiv_2608_06432.IsMaximalIntersectingIn` formalize downset-intersecting counterexample
   pairs `(X, Y)` on `Fin n`, minimal downsets (`X = Y.downwardClosure`), and maximal intersecting
   subfamilies in `X` (`∀ s ∈ X \ Y, ∃ t ∈ Y, Disjoint t s` when `Y.Nonempty`), culminating in the
   normalization theorem
   `Papers.arxiv_2608_06432.exists_minimal_downset_maximal_intersecting_counterexample`.
2. **Individual SAT constraints `(c1)`–`(c7)` and structural interpretations**:
   `Papers.arxiv_2608_06432.chvatalSATC1` through `Papers.arxiv_2608_06432.chvatalSATC7`
   formalize each constraint on `(X, Y)`, prove the equivalence of `(c1)`–`(c3)` with
   `Papers.arxiv_2608_06432.chvatalPred`, and establish the structural interpretations of `(c1)`,
   `(c2)`, `(c3)`, `(c4)`, `(c5)`, `(c6)`, and `(c7)`, bundled into
   `Papers.arxiv_2608_06432.ChvatalSATPair` and the generated family predicate
   `Papers.arxiv_2608_06432.chvatalSATPred`.
3. **Explicit propositional CNF clauses on `BooleanFunction.Literal (2 * 2 ^ n)`**:
   `Papers.arxiv_2608_06432.chvatalVarEquiv` indexes the `2 * 2 ^ n` propositional variables `x_s`
   and `y_s` (`s ⊆ [n]`), `Papers.arxiv_2608_06432.chvatalSATClauses` builds the disjunctive
   clauses for `(c1)`, `(c2)`, `(c4)`, `(c5)`, `(c6)`, and `(c7)`, and
   `Papers.arxiv_2608_06432.boolConj_chvatalSATClauses_and_card_iff_chvatalSATPair` proves that a
   two-family Boolean assignment satisfies `BooleanFunction.boolConj` of those clauses together with
   the cardinality inequalities `(c3)` if and only if the corresponding pair `(X, Y)` satisfies
   `Papers.arxiv_2608_06432.ChvatalSATPair`.
4. **Equisatisfiability and isomorphism invariance**:
   `Papers.arxiv_2608_06432.isSatisfiable_chvatalSATPred_iff_chvatalPred` proves that
   `chvatalSATPred n` is equisatisfiable with `chvatalPred n` (combining singleton padding and
   size-`≤ 2` elimination from `DownsetMatching` with cardinality-maximal intersecting selection),
   and `Papers.arxiv_2608_06432.isIsoInvariant_chvatalSATPred` proves that `chvatalSATPred n` is
   isomorphism-invariant.

## Main declarations

- `Papers.arxiv_2608_06432.IsChvatalCounterexamplePair`,
  `Papers.arxiv_2608_06432.IsMinimalDownsetContaining`,
  `Papers.arxiv_2608_06432.IsMaximalIntersectingIn`,
  `Papers.arxiv_2608_06432.exists_minimal_downset_maximal_intersecting_counterexample`:
  counterexample pairs, minimal downsets, maximal intersecting subfamilies, and minimal-downset /
  maximal-intersecting counterexample normalization.
- `Papers.arxiv_2608_06432.chvatalSATC1`, `Papers.arxiv_2608_06432.chvatalSATC2`,
  `Papers.arxiv_2608_06432.chvatalSATC3`, `Papers.arxiv_2608_06432.chvatalSATC4`,
  `Papers.arxiv_2608_06432.chvatalSATC5`, `Papers.arxiv_2608_06432.chvatalSATC6`,
  `Papers.arxiv_2608_06432.chvatalSATC7`,
  `Papers.arxiv_2608_06432.exists_X_chvatalSATC1ToC3_iff_chvatalPred`: individual SAT constraints,
  structural characterizations, and equivalence of `(c1)`–`(c3)` with `chvatalPred`.
- `Papers.arxiv_2608_06432.ChvatalSATPair`, `Papers.arxiv_2608_06432.chvatalSATPred`: full
  `(c1)`–`(c7)` pair relation and generated family predicate `φ^{SAT}` on `Y`.
- `Papers.arxiv_2608_06432.chvatalVarEquiv`, `Papers.arxiv_2608_06432.chvatalXVar`,
  `Papers.arxiv_2608_06432.chvatalYVar`, `Papers.arxiv_2608_06432.chvatalBoolAssignment`,
  `Papers.arxiv_2608_06432.chvatalPairAssignment`, `Papers.arxiv_2608_06432.chvatalSATClauses`,
  `Papers.arxiv_2608_06432.chvatalBoolCardC3`,
  `Papers.arxiv_2608_06432.chvatalAssignmentCardC3`,
  `Papers.arxiv_2608_06432.boolConj_chvatalSATClauses_and_card_iff_chvatalSATPair`,
  `Papers.arxiv_2608_06432.boolConj_chvatalSATClauses_pairAssignment_iff_chvatalSATPair`,
  `Papers.arxiv_2608_06432.exists_satisfying_assignment_chvatalSATClauses_iff_isSatisfiable`:
  propositional `Literal (2 * 2 ^ n)` clause encoding and assignment equivalences.
- `Papers.arxiv_2608_06432.isSatisfiable_chvatalSATPred_iff_chvatalPred`,
  `Papers.arxiv_2608_06432.not_isSatisfiable_chvatalSATPred_iff_hasChvatalStarBoundOn`,
  `Papers.arxiv_2608_06432.not_isSatisfiable_chvatalSATPred_of_le_three`,
  `Papers.arxiv_2608_06432.isIsoInvariant_chvatalSATPred`: equisatisfiability with `chvatalPred`,
  bridge to `Finset.HasChvatalStarBoundOn`, unconditional `1 ≤ n ≤ 3` unsatisfiability, and
  isomorphism invariance of `chvatalSATPred`.

## Source correspondence

From `main.tex` (`arXiv:2608.06432`, §5.1, L482–526):

- §5.1 unlabelled Theorem (`main.tex` L499–504):
  `Papers.arxiv_2608_06432.IsChvatalCounterexamplePair`,
  `Papers.arxiv_2608_06432.IsMinimalDownsetContaining`,
  `Papers.arxiv_2608_06432.IsMaximalIntersectingIn`,
  `IsChvatalCounterexamplePair.exists_minimal_downset_maximal_intersecting`,
  `Papers.arxiv_2608_06432.exists_minimal_downset_maximal_intersecting_counterexample`.
- `\label{c1}`–`\label{c7}` (`main.tex` L484–496) and Table
  `\label{tab:chvatal-sat-interpretations}` (`main.tex` L507–526):
  `Papers.arxiv_2608_06432.chvatalSATC1`,
  `Papers.arxiv_2608_06432.chvatalSATC1_iff_intersecting`,
  `Papers.arxiv_2608_06432.chvatalSATC2`,
  `Papers.arxiv_2608_06432.chvatalSATC2_iff_downwardClosure_subset`,
  `Papers.arxiv_2608_06432.chvatalSATC3`,
  `Papers.arxiv_2608_06432.chvatalSATC3_iff_principalStar`,
  `Papers.arxiv_2608_06432.chvatalSATC3_iff_sum`,
  `Papers.arxiv_2608_06432.exists_X_chvatalSATC1ToC3_iff_chvatalPred`,
  `Papers.arxiv_2608_06432.chvatalSATC4`,
  `Papers.arxiv_2608_06432.chvatalSATC4_iff_three_le_card_of_c1`,
  `Papers.arxiv_2608_06432.chvatalSATC5`,
  `Papers.arxiv_2608_06432.chvatalSATC5_iff_forall_singleton_mem`,
  `Papers.arxiv_2608_06432.chvatalSATC6`,
  `Papers.arxiv_2608_06432.chvatalSATC6_iff_eq_downwardClosure_union_le_one`,
  `Papers.arxiv_2608_06432.chvatalSATC7`, `Papers.arxiv_2608_06432.chvatalSATC7_iff_sdiff`,
  `Papers.arxiv_2608_06432.chvatalSATC7_iff_isMaximalIntersectingIn_of_nonempty`,
  `Papers.arxiv_2608_06432.chvatalSATC7_iff_isMaximalIntersectingIn`,
  `Papers.arxiv_2608_06432.chvatalSATClauses`,
  `Papers.arxiv_2608_06432.boolConj_chvatalSATClauses_and_card_iff_chvatalSATPair`.
- §5.1 equisatisfiability and isomorphism invariance of `φ^{SAT}` (`main.tex` L505–511):
  `Papers.arxiv_2608_06432.ChvatalSATPair`, `Papers.arxiv_2608_06432.chvatalSATPred`,
  `Papers.arxiv_2608_06432.isSatisfiable_chvatalSATPred_iff_chvatalPred`,
  `Papers.arxiv_2608_06432.not_isSatisfiable_chvatalSATPred_iff_hasChvatalStarBoundOn`,
  `Papers.arxiv_2608_06432.isIsoInvariant_chvatalSATPred`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2608_06432

/-! ### 1. Counterexample pairs, minimal downsets, and maximal intersecting subfamilies -/

section CounterexampleNormalization

variable {n : ℕ}

/-- A pair `(X, Y)` of set families on `Fin n` is a counterexample pair to Chvátal's Conjecture if
`X` is downward closed (`IsLowerSet`), `Y ⊆ X` is an intersecting subfamily, and every principal
star `{s ∈ X | e ∈ s}` (`e : Fin n`) has cardinality strictly smaller than `#Y`. -/
def IsChvatalCounterexamplePair (n : ℕ) (X Y : Finset (Finset (Fin n))) : Prop :=
  IsLowerSet (X : Set (Finset (Fin n))) ∧ Y ⊆ X ∧
    (Y : Set (Finset (Fin n))).Intersecting ∧ ∀ e : Fin n, #{s ∈ X | e ∈ s} < #Y

/-- Definitional unfolding of `Papers.arxiv_2608_06432.IsChvatalCounterexamplePair`. -/
theorem isChvatalCounterexamplePair_def (n : ℕ) (X Y : Finset (Finset (Fin n))) :
    IsChvatalCounterexamplePair n X Y =
      (IsLowerSet (X : Set (Finset (Fin n))) ∧ Y ⊆ X ∧
        (Y : Set (Finset (Fin n))).Intersecting ∧ ∀ e : Fin n, #{s ∈ X | e ∈ s} < #Y) := rfl

/-- Logical characterization of `Papers.arxiv_2608_06432.IsChvatalCounterexamplePair`. -/
@[simp, grind =]
theorem isChvatalCounterexamplePair_iff {X Y : Finset (Finset (Fin n))} :
    IsChvatalCounterexamplePair n X Y ↔
      IsLowerSet (X : Set (Finset (Fin n))) ∧ Y ⊆ X ∧
        (Y : Set (Finset (Fin n))).Intersecting ∧ ∀ e : Fin n, #{s ∈ X | e ∈ s} < #Y := Iff.rfl

/-- If `(X, Y)` is a Chvátal counterexample pair, then `Y.downwardClosure ⊆ X`. -/
theorem IsChvatalCounterexamplePair.downwardClosure_subset {X Y : Finset (Finset (Fin n))}
    (h : IsChvatalCounterexamplePair n X Y) : Y.downwardClosure ⊆ X :=
  fun _ hs ↦ let ⟨_, ht, hst⟩ := Finset.mem_downwardClosure.mp hs; h.1 hst (h.2.1 ht)

/-- In any Chvátal counterexample pair `(X, Y)`, the intersecting subfamily `Y` satisfies
`chvatalPred n Y`. -/
theorem IsChvatalCounterexamplePair.chvatalPred {X Y : Finset (Finset (Fin n))}
    (h : IsChvatalCounterexamplePair n X Y) : chvatalPred n Y := by
  have hsub := h.downwardClosure_subset
  refine chvatalPred_iff.mpr ⟨h.2.2.1, fun e ↦ ?_⟩
  exact (Finset.card_le_card fun s hs ↦ by
    rw [Finset.mem_filter] at hs ⊢; exact ⟨hsub hs.1, hs.2⟩).trans_lt (h.2.2.2 e)

/-- `(Y.downwardClosure, Y)` is a Chvátal counterexample pair if and only if `chvatalPred n Y`
holds. -/
theorem isChvatalCounterexamplePair_downwardClosure_iff {Y : Finset (Finset (Fin n))} :
    IsChvatalCounterexamplePair n Y.downwardClosure Y ↔ chvatalPred n Y :=
  ⟨IsChvatalCounterexamplePair.chvatalPred, fun h ↦
    let ⟨hint, hstar⟩ := chvatalPred_iff.mp h
    ⟨Finset.isLowerSet_downwardClosure Y, Finset.subset_downwardClosure Y, hint, hstar⟩⟩

/-- For a fixed family `Y`, some downset `X` forms a Chvátal counterexample pair `(X, Y)` if and
only if `chvatalPred n Y` holds. -/
theorem exists_isChvatalCounterexamplePair_iff_chvatalPred (n : ℕ)
    (Y : Finset (Finset (Fin n))) :
    (∃ X : Finset (Finset (Fin n)), IsChvatalCounterexamplePair n X Y) ↔ chvatalPred n Y :=
  ⟨fun ⟨_, h⟩ ↦ h.chvatalPred,
    fun h ↦ ⟨Y.downwardClosure, isChvatalCounterexamplePair_downwardClosure_iff.mpr h⟩⟩

/-- Existence of a Chvátal counterexample pair `(X, Y)` on `Fin n` is equivalent to satisfiability
of `chvatalPred n`. -/
theorem exists_isChvatalCounterexamplePair_iff_isSatisfiable_chvatalPred (n : ℕ) :
    (∃ X Y : Finset (Finset (Fin n)), IsChvatalCounterexamplePair n X Y) ↔
      IsSatisfiable (chvatalPred n) := by
  rw [isSatisfiable_iff]
  exact ⟨fun ⟨X, Y, h⟩ ↦ ⟨Y, h.chvatalPred⟩,
    fun ⟨Y, h⟩ ↦ ⟨Y.downwardClosure, Y, isChvatalCounterexamplePair_downwardClosure_iff.mpr h⟩⟩

/-- For positive `n` (`[NeZero n]`), no Chvátal counterexample pair `(X, Y)` exists on `Fin n` if
and only if `Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n))` holds. -/
theorem not_exists_isChvatalCounterexamplePair_iff_hasChvatalStarBoundOn (n : ℕ) [NeZero n] :
    (¬ ∃ X Y : Finset (Finset (Fin n)), IsChvatalCounterexamplePair n X Y) ↔
      Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n)) := by
  rw [exists_isChvatalCounterexamplePair_iff_isSatisfiable_chvatalPred,
    not_isSatisfiable_chvatalPred_iff_hasChvatalStarBoundOn]

/-- `X` is the inclusion-minimal downset on `Fin n` containing `Y` if `X` is a lower set containing
`Y` and is contained in every lower set `X'` containing `Y`. -/
def IsMinimalDownsetContaining (X Y : Finset (Finset (Fin n))) : Prop :=
  IsLowerSet (X : Set (Finset (Fin n))) ∧ Y ⊆ X ∧
    ∀ X' : Finset (Finset (Fin n)), IsLowerSet (X' : Set (Finset (Fin n))) → Y ⊆ X' → X ⊆ X'

/-- Definitional unfolding of `Papers.arxiv_2608_06432.IsMinimalDownsetContaining`. -/
theorem isMinimalDownsetContaining_def (X Y : Finset (Finset (Fin n))) :
    IsMinimalDownsetContaining X Y =
      (IsLowerSet (X : Set (Finset (Fin n))) ∧ Y ⊆ X ∧
        ∀ X' : Finset (Finset (Fin n)),
          IsLowerSet (X' : Set (Finset (Fin n))) → Y ⊆ X' → X ⊆ X') := rfl

/-- Logical characterization of `Papers.arxiv_2608_06432.IsMinimalDownsetContaining`. -/
@[grind =]
theorem isMinimalDownsetContaining_iff {X Y : Finset (Finset (Fin n))} :
    IsMinimalDownsetContaining X Y ↔
      IsLowerSet (X : Set (Finset (Fin n))) ∧ Y ⊆ X ∧
        ∀ X' : Finset (Finset (Fin n)),
          IsLowerSet (X' : Set (Finset (Fin n))) → Y ⊆ X' → X ⊆ X' := Iff.rfl

/-- `X` is the minimal downset containing `Y` if and only if `X = Y.downwardClosure`. -/
@[simp]
theorem isMinimalDownsetContaining_iff_eq_downwardClosure {X Y : Finset (Finset (Fin n))} :
    IsMinimalDownsetContaining X Y ↔ X = Y.downwardClosure := by
  constructor
  · rintro ⟨hlow, hYX, hmin⟩
    refine Finset.Subset.antisymm
      (hmin Y.downwardClosure (Finset.isLowerSet_downwardClosure Y)
        (Finset.subset_downwardClosure Y))
      (fun s hs ↦ ?_)
    obtain ⟨t, ht, hst⟩ := Finset.mem_downwardClosure.mp hs
    exact hlow hst (hYX ht)
  · rintro rfl
    refine ⟨Finset.isLowerSet_downwardClosure Y, Finset.subset_downwardClosure Y,
      fun X' hX'low hYX' s hs ↦ ?_⟩
    obtain ⟨t, ht, hst⟩ := Finset.mem_downwardClosure.mp hs
    exact hX'low hst (hYX' ht)

/-- For every family `Y`, `Y.downwardClosure` is the minimal downset containing `Y`. -/
theorem isMinimalDownsetContaining_downwardClosure (Y : Finset (Finset (Fin n))) :
    IsMinimalDownsetContaining Y.downwardClosure Y :=
  isMinimalDownsetContaining_iff_eq_downwardClosure.mpr rfl

/-- `Y` is an inclusion-maximal intersecting subfamily of `X` if `Y ⊆ X` is intersecting and every
intersecting subfamily `Y'` satisfying `Y ⊆ Y' ⊆ X` equals `Y`. -/
def IsMaximalIntersectingIn (X Y : Finset (Finset (Fin n))) : Prop :=
  Y ⊆ X ∧ (Y : Set (Finset (Fin n))).Intersecting ∧
    ∀ Y' : Finset (Finset (Fin n)),
      Y ⊆ Y' → Y' ⊆ X → (Y' : Set (Finset (Fin n))).Intersecting → Y' = Y

/-- Definitional unfolding of `Papers.arxiv_2608_06432.IsMaximalIntersectingIn`. -/
theorem isMaximalIntersectingIn_def (X Y : Finset (Finset (Fin n))) :
    IsMaximalIntersectingIn X Y =
      (Y ⊆ X ∧ (Y : Set (Finset (Fin n))).Intersecting ∧
        ∀ Y' : Finset (Finset (Fin n)),
          Y ⊆ Y' → Y' ⊆ X → (Y' : Set (Finset (Fin n))).Intersecting → Y' = Y) := rfl

/-- Logical characterization of `Papers.arxiv_2608_06432.IsMaximalIntersectingIn`. -/
@[grind =]
theorem isMaximalIntersectingIn_iff {X Y : Finset (Finset (Fin n))} :
    IsMaximalIntersectingIn X Y ↔
      Y ⊆ X ∧ (Y : Set (Finset (Fin n))).Intersecting ∧
        ∀ Y' : Finset (Finset (Fin n)),
          Y ⊆ Y' → Y' ⊆ X → (Y' : Set (Finset (Fin n))).Intersecting → Y' = Y := Iff.rfl

/-- Restricting the ambient family from `X` to a subfamily `X' ⊆ X` containing `Y` preserves
`IsMaximalIntersectingIn`. -/
theorem IsMaximalIntersectingIn.mono_left {X X' Y : Finset (Finset (Fin n))}
    (h : IsMaximalIntersectingIn X Y) (hYX' : Y ⊆ X') (hX'X : X' ⊆ X) :
    IsMaximalIntersectingIn X' Y :=
  ⟨hYX', h.2.1, fun Y' hYY' hY'X' hint ↦ h.2.2 Y' hYY' (hY'X'.trans hX'X) hint⟩

/-- Unconditional elementwise characterization of `IsMaximalIntersectingIn X Y`: every `s ∈ X \ Y`
is either `∅` or disjoint from some member of `Y`. -/
theorem isMaximalIntersectingIn_iff_sdiff {X Y : Finset (Finset (Fin n))} :
    IsMaximalIntersectingIn X Y ↔
      Y ⊆ X ∧ (Y : Set (Finset (Fin n))).Intersecting ∧
        ∀ s ∈ X \ Y, s = ∅ ∨ ∃ t ∈ Y, Disjoint t s := by
  refine ⟨fun ⟨hYX, hint, hmax⟩ ↦ ⟨hYX, hint, fun s hs ↦ ?_⟩, fun ⟨hYX, hint, hsdiff⟩ ↦
    ⟨hYX, hint, fun Y' hYY' hY'X hint' ↦ ?_⟩⟩
  · obtain ⟨hsX, hsnotY⟩ := Finset.mem_sdiff.mp hs
    have hnotint : ¬ ((insert s Y : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Intersecting :=
      fun hins ↦ hsnotY (by
        have hEq := hmax (insert s Y) (Finset.subset_insert s Y) (Finset.insert_subset hsX hYX) hins
        exact hEq ▸ Finset.mem_insert_self s Y)
    rw [Set.Intersecting] at hnotint
    push Not at hnotint
    obtain ⟨a, ha, b, hb, hdisj⟩ := hnotint
    rw [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | haY <;> rcases hb with rfl | hbY
    · exact Or.inl (Finset.eq_empty_of_forall_notMem fun x hx ↦ Finset.disjoint_left.mp hdisj hx hx)
    · exact Or.inr ⟨b, hbY, hdisj.symm⟩
    · exact Or.inr ⟨a, haY, hdisj⟩
    · exact False.elim (hint haY hbY hdisj)
  · refine Finset.Subset.antisymm (fun s hsY' ↦ ?_) hYY'
    by_contra hsnotY
    have hsXY : s ∈ X \ Y := Finset.mem_sdiff.mpr ⟨hY'X hsY', hsnotY⟩
    rcases hsdiff s hsXY with rfl | ⟨t, htY, hdisj⟩
    · exact hint' hsY' hsY' (Finset.disjoint_empty_left ∅)
    · exact hint' (hYY' htY) hsY' hdisj

/-- When `Y` is nonempty, `Y` is a maximal intersecting subfamily of `X` if and only if `Y ⊆ X` is
intersecting and every `s ∈ X \ Y` is disjoint from some `t ∈ Y`. -/
theorem isMaximalIntersectingIn_iff_forall_sdiff_exists_disjoint {X Y : Finset (Finset (Fin n))}
    (hY : Y.Nonempty) :
    IsMaximalIntersectingIn X Y ↔
      Y ⊆ X ∧ (Y : Set (Finset (Fin n))).Intersecting ∧
        ∀ s ∈ X \ Y, ∃ t ∈ Y, Disjoint t s := by
  rw [isMaximalIntersectingIn_iff_sdiff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun s _ ↦ ?_
  refine ⟨fun h ↦ h.elim (fun hs0 ↦ ?_) id, Or.inr⟩
  obtain ⟨t, htY⟩ := hY
  exact ⟨t, htY, hs0 ▸ Finset.disjoint_empty_right t⟩

/-- Refinement of any Chvátal counterexample pair `(X, Y₀)` inside `X`: selecting an intersecting
subfamily `Y ⊆ X` of maximum cardinality and setting `X' = Y.downwardClosure` yields a
counterexample pair `(X', Y)` with `X' ⊆ X`, `#Y₀ ≤ #Y`, `X'` minimal downset containing `Y`, and
`Y` maximal intersecting in both `X` and `X'`. -/
theorem IsChvatalCounterexamplePair.exists_minimal_downset_maximal_intersecting
    {X Y₀ : Finset (Finset (Fin n))} (h : IsChvatalCounterexamplePair n X Y₀) :
    ∃ X' Y : Finset (Finset (Fin n)),
      X' ⊆ X ∧ #Y₀ ≤ #Y ∧
        IsChvatalCounterexamplePair n X' Y ∧
        IsMinimalDownsetContaining X' Y ∧
        IsMaximalIntersectingIn X Y ∧
        IsMaximalIntersectingIn X' Y ∧
        ∀ s ∈ X' \ Y, ∃ t ∈ Y, Disjoint t s := by
  classical
  let ℐ : Finset (Finset (Finset (Fin n))) :=
    X.powerset.filter (fun Z ↦ (Z : Set (Finset (Fin n))).Intersecting)
  have hY₀ℐ : Y₀ ∈ ℐ := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.2.1, h.2.2.1⟩
  obtain ⟨Y, hYℐ, hYmax⟩ := ℐ.exists_max_image Finset.card ⟨Y₀, hY₀ℐ⟩
  have hYX : Y ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hYℐ).1
  have hYint : (Y : Set (Finset (Fin n))).Intersecting := (Finset.mem_filter.mp hYℐ).2
  have hY₀Y : #Y₀ ≤ #Y := hYmax Y₀ hY₀ℐ
  have hmaxX : IsMaximalIntersectingIn X Y :=
    ⟨hYX, hYint, fun Z hYZ hZX hZint ↦
      (Finset.eq_of_subset_of_card_le hYZ
        (hYmax Z (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hZX, hZint⟩))).symm⟩
  let X' : Finset (Finset (Fin n)) := Y.downwardClosure
  have hX'X : X' ⊆ X := fun s hs ↦
    let ⟨t, ht, hst⟩ := Finset.mem_downwardClosure.mp hs; h.1 hst (hYX ht)
  have hYX' : Y ⊆ X' := Finset.subset_downwardClosure Y
  have hmaxX' : IsMaximalIntersectingIn X' Y := hmaxX.mono_left hYX' hX'X
  have hceX' : IsChvatalCounterexamplePair n X' Y := by
    refine ⟨Finset.isLowerSet_downwardClosure Y, hYX', hYint, fun e ↦ ?_⟩
    exact (Finset.card_le_card fun s hs ↦ by
      rw [Finset.mem_filter] at hs ⊢; exact ⟨hX'X hs.1, hs.2⟩).trans_lt
      ((h.2.2.2 e).trans_le hY₀Y)
  have hsdiff : ∀ s ∈ X' \ Y, ∃ t ∈ Y, Disjoint t s := fun s hs ↦ by
    obtain ⟨t₀, ht₀, _⟩ := Finset.mem_downwardClosure.mp (Finset.mem_sdiff.mp hs).1
    exact ((isMaximalIntersectingIn_iff_forall_sdiff_exists_disjoint ⟨t₀, ht₀⟩).mp hmaxX').2.2 s hs
  exact ⟨X', Y, hX'X, hY₀Y, hceX', isMinimalDownsetContaining_downwardClosure Y, hmaxX, hmaxX',
    hsdiff⟩

/-- **Minimal-downset and maximal-intersecting normalization for Chvátal counterexamples**: if
there exists a counterexample pair `(X, Y)` to Chvátal's Conjecture over `Fin n`, then there exists
a counterexample pair `(X', Y')` over `Fin n` in which `X'` is the minimal downset containing `Y'`
(`X' = Y'.downwardClosure`) and `Y'` is a maximal intersecting subfamily in `X'`. -/
theorem exists_minimal_downset_maximal_intersecting_counterexample
    (h : ∃ X Y : Finset (Finset (Fin n)), IsChvatalCounterexamplePair n X Y) :
    ∃ X' Y' : Finset (Finset (Fin n)),
      IsChvatalCounterexamplePair n X' Y' ∧
      IsMinimalDownsetContaining X' Y' ∧
      X' = Y'.downwardClosure ∧
      IsMaximalIntersectingIn X' Y' ∧
      ∀ s ∈ X' \ Y', ∃ t ∈ Y', Disjoint t s := by
  obtain ⟨X, Y₀, hce⟩ := h
  obtain ⟨X', Y', _, _, hce', hmin, _, hmax', hsdiff⟩ :=
    hce.exists_minimal_downset_maximal_intersecting
  exact ⟨X', Y', hce', hmin, isMinimalDownsetContaining_iff_eq_downwardClosure.mp hmin, hmax',
    hsdiff⟩

end CounterexampleNormalization

/-! ### 2. SAT constraints `(c1)`–`(c7)`, structural interpretations, and `chvatalSATPred` -/

section SATConstraints

variable {n : ℕ}

/-- Constraint `(c1)`: no two disjoint subsets `s, t ⊆ Fin n` both belong to `Y`. -/
def chvatalSATC1 (Y : Finset (Finset (Fin n))) : Prop :=
  ∀ s t : Finset (Fin n), Disjoint s t → ¬ (s ∈ Y ∧ t ∈ Y)

/-- Definitional unfolding of `Papers.arxiv_2608_06432.chvatalSATC1`. -/
theorem chvatalSATC1_def (Y : Finset (Finset (Fin n))) :
    chvatalSATC1 Y = ∀ s t : Finset (Fin n), Disjoint s t → ¬ (s ∈ Y ∧ t ∈ Y) := rfl

/-- Logical characterization of `Papers.arxiv_2608_06432.chvatalSATC1`. -/
@[grind =]
theorem chvatalSATC1_iff {Y : Finset (Finset (Fin n))} :
    chvatalSATC1 Y ↔ ∀ s t : Finset (Fin n), Disjoint s t → ¬ (s ∈ Y ∧ t ∈ Y) := Iff.rfl

/-- Structural interpretation of `(c1)`: `chvatalSATC1 Y` holds if and only if `Y` is an
intersecting family. -/
theorem chvatalSATC1_iff_intersecting {Y : Finset (Finset (Fin n))} :
    chvatalSATC1 Y ↔ (Y : Set (Finset (Fin n))).Intersecting :=
  ⟨fun h s hs t ht hdisj ↦ h s t hdisj ⟨hs, ht⟩,
    fun hint _ _ hdisj ⟨hs, ht⟩ ↦ hint hs ht hdisj⟩

/-- Constraint `(c2)`: whenever `s ⊆ t` and `t ∈ Y`, `s` belongs to `X`. -/
def chvatalSATC2 (X Y : Finset (Finset (Fin n))) : Prop :=
  ∀ s t : Finset (Fin n), s ⊆ t → (t ∈ Y → s ∈ X)

/-- Definitional unfolding of `Papers.arxiv_2608_06432.chvatalSATC2`. -/
theorem chvatalSATC2_def (X Y : Finset (Finset (Fin n))) :
    chvatalSATC2 X Y = ∀ s t : Finset (Fin n), s ⊆ t → (t ∈ Y → s ∈ X) := rfl

/-- Logical characterization of `Papers.arxiv_2608_06432.chvatalSATC2`. -/
@[grind =]
theorem chvatalSATC2_iff {X Y : Finset (Finset (Fin n))} :
    chvatalSATC2 X Y ↔ ∀ s t : Finset (Fin n), s ⊆ t → (t ∈ Y → s ∈ X) := Iff.rfl

/-- Structural interpretation of `(c2)`: `chvatalSATC2 X Y` holds if and only if `X` contains the
downward closure `Y.downwardClosure` generated by `Y`. -/
theorem chvatalSATC2_iff_downwardClosure_subset {X Y : Finset (Finset (Fin n))} :
    chvatalSATC2 X Y ↔ Y.downwardClosure ⊆ X :=
  ⟨fun h s hs ↦ let ⟨t, ht, hst⟩ := Finset.mem_downwardClosure.mp hs; h s t hst ht,
    fun hsub _ t hst ht ↦ hsub (Finset.mem_downwardClosure.mpr ⟨t, ht, hst⟩)⟩

/-- Constraint `(c2)` implies `Y ⊆ X`. -/
theorem chvatalSATC2.subset {X Y : Finset (Finset (Fin n))} (h : chvatalSATC2 X Y) : Y ⊆ X :=
  (Finset.subset_downwardClosure Y).trans (chvatalSATC2_iff_downwardClosure_subset.mp h)

/-- Constraint `(c3)`: for every ground element `e : Fin n`, the star `{s ∈ X | e ∈ s}` has
cardinality strictly less than `#Y`. -/
def chvatalSATC3 (X Y : Finset (Finset (Fin n))) : Prop :=
  ∀ e : Fin n, #{s ∈ X | e ∈ s} < #Y

/-- Definitional unfolding of `Papers.arxiv_2608_06432.chvatalSATC3`. -/
theorem chvatalSATC3_def (X Y : Finset (Finset (Fin n))) :
    chvatalSATC3 X Y = ∀ e : Fin n, #{s ∈ X | e ∈ s} < #Y := rfl

/-- Logical characterization of `Papers.arxiv_2608_06432.chvatalSATC3`. -/
@[grind =]
theorem chvatalSATC3_iff {X Y : Finset (Finset (Fin n))} :
    chvatalSATC3 X Y ↔ ∀ e : Fin n, #{s ∈ X | e ∈ s} < #Y := Iff.rfl

/-- Structural interpretation of `(c3)` via `principalStar`: every principal star of `X` has
cardinality strictly less than `#Y`. -/
theorem chvatalSATC3_iff_principalStar {X Y : Finset (Finset (Fin n))} :
    chvatalSATC3 X Y ↔ ∀ e : Fin n, #(principalStar X e) < #Y := by
  simp only [chvatalSATC3_iff, principalStar_def]

/-- Indicator-sum formulation of `(c3)` matching `∑_{s, e ∈ s} x_s < ∑_s y_s` for all `e`. -/
theorem chvatalSATC3_iff_sum {X Y : Finset (Finset (Fin n))} :
    chvatalSATC3 X Y ↔
      ∀ e : Fin n,
        (∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (e ∈ ·),
          if s ∈ X then 1 else 0) <
          ∑ s : Finset (Fin n), if s ∈ Y then 1 else 0 := by
  have hY : (∑ s : Finset (Fin n), if s ∈ Y then 1 else 0) = #Y := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext s; simp
  have hX : ∀ e : Fin n,
      (∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (e ∈ ·),
        if s ∈ X then 1 else 0) = #{s ∈ X | e ∈ s} := fun e ↦ by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext s; simp [and_comm]
  simp only [chvatalSATC3_iff, hY, hX]

/-- Together, constraints `(c1)`–`(c3)` generate over `Y` a family predicate equivalent to
`chvatalPred n`. -/
theorem exists_X_chvatalSATC1ToC3_iff_chvatalPred (n : ℕ) (Y : Finset (Finset (Fin n))) :
    (∃ X : Finset (Finset (Fin n)),
      chvatalSATC1 Y ∧ chvatalSATC2 X Y ∧ chvatalSATC3 X Y) ↔ chvatalPred n Y := by
  constructor
  · rintro ⟨X, hc1, hc2, hc3⟩
    have hsub : Y.downwardClosure ⊆ X := chvatalSATC2_iff_downwardClosure_subset.mp hc2
    refine chvatalPred_iff.mpr ⟨chvatalSATC1_iff_intersecting.mp hc1, fun e ↦ ?_⟩
    exact (Finset.card_le_card fun s hs ↦ by
      rw [Finset.mem_filter] at hs ⊢; exact ⟨hsub hs.1, hs.2⟩).trans_lt (hc3 e)
  · intro h
    obtain ⟨hint, hstar⟩ := chvatalPred_iff.mp h
    exact ⟨Y.downwardClosure, chvatalSATC1_iff_intersecting.mpr hint,
      chvatalSATC2_iff_downwardClosure_subset.mpr Finset.Subset.rfl, hstar⟩

/-- Constraint `(c4)`: `Y` contains no singleton or `2`-element subset of `Fin n`. -/
def chvatalSATC4 (Y : Finset (Finset (Fin n))) : Prop :=
  ∀ s : Finset (Fin n), #s = 1 ∨ #s = 2 → s ∉ Y

/-- Definitional unfolding of `Papers.arxiv_2608_06432.chvatalSATC4`. -/
theorem chvatalSATC4_def (Y : Finset (Finset (Fin n))) :
    chvatalSATC4 Y = ∀ s : Finset (Fin n), #s = 1 ∨ #s = 2 → s ∉ Y := rfl

/-- Logical characterization of `Papers.arxiv_2608_06432.chvatalSATC4`. -/
@[grind =]
theorem chvatalSATC4_iff {Y : Finset (Finset (Fin n))} :
    chvatalSATC4 Y ↔ ∀ s : Finset (Fin n), #s = 1 ∨ #s = 2 → s ∉ Y := Iff.rfl

/-- Under `(c1)` (which excludes `∅`), `chvatalSATC4 Y` holds if and only if every member `s ∈ Y`
has cardinality at least `3`. -/
theorem chvatalSATC4_iff_three_le_card_of_c1 {Y : Finset (Finset (Fin n))}
    (hc1 : chvatalSATC1 Y) : chvatalSATC4 Y ↔ ∀ s ∈ Y, 3 ≤ #s := by
  refine ⟨fun hc4 s hsY ↦ ?_, fun h3 s hs12 hsY ↦ ?_⟩
  · have h0 : #s ≠ 0 := fun h0 ↦ by
      rw [Finset.card_eq_zero] at h0
      exact hc1 ∅ ∅ (Finset.disjoint_empty_left ∅) ⟨h0 ▸ hsY, h0 ▸ hsY⟩
    have h1 : #s ≠ 1 := fun h1 ↦ hc4 s (Or.inl h1) hsY
    have h2 : #s ≠ 2 := fun h2 ↦ hc4 s (Or.inr h2) hsY
    omega
  · have hle := h3 s hsY
    rcases hs12 with h1 | h2 <;> omega

/-- Constraint `(c5)`: `X` contains every singleton subset of `Fin n`. -/
def chvatalSATC5 (X : Finset (Finset (Fin n))) : Prop :=
  ∀ s : Finset (Fin n), #s = 1 → s ∈ X

/-- Definitional unfolding of `Papers.arxiv_2608_06432.chvatalSATC5`. -/
theorem chvatalSATC5_def (X : Finset (Finset (Fin n))) :
    chvatalSATC5 X = ∀ s : Finset (Fin n), #s = 1 → s ∈ X := rfl

/-- Logical characterization of `Papers.arxiv_2608_06432.chvatalSATC5`. -/
@[grind =]
theorem chvatalSATC5_iff {X : Finset (Finset (Fin n))} :
    chvatalSATC5 X ↔ ∀ s : Finset (Fin n), #s = 1 → s ∈ X := Iff.rfl

/-- `chvatalSATC5 X` holds if and only if `{e} ∈ X` for every `e : Fin n`. -/
theorem chvatalSATC5_iff_forall_singleton_mem {X : Finset (Finset (Fin n))} :
    chvatalSATC5 X ↔ ∀ e : Fin n, ({e} : Finset (Fin n)) ∈ X := by
  refine ⟨fun h e ↦ h {e} (Finset.card_singleton e), fun h s hs1 ↦ ?_⟩
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hs1
  exact h e

/-- Constraint `(c6)`: every member `s ∈ X` of cardinality strictly greater than `1` is contained in
some member `t ∈ Y`. -/
def chvatalSATC6 (X Y : Finset (Finset (Fin n))) : Prop :=
  ∀ s : Finset (Fin n), 1 < #s → (s ∈ X → ∃ t : Finset (Fin n), s ⊆ t ∧ t ∈ Y)

/-- Definitional unfolding of `Papers.arxiv_2608_06432.chvatalSATC6`. -/
theorem chvatalSATC6_def (X Y : Finset (Finset (Fin n))) :
    chvatalSATC6 X Y =
      ∀ s : Finset (Fin n), 1 < #s → (s ∈ X → ∃ t : Finset (Fin n), s ⊆ t ∧ t ∈ Y) := rfl

/-- Logical characterization of `Papers.arxiv_2608_06432.chvatalSATC6`. -/
@[grind =]
theorem chvatalSATC6_iff {X Y : Finset (Finset (Fin n))} :
    chvatalSATC6 X Y ↔
      ∀ s : Finset (Fin n), 1 < #s → (s ∈ X → ∃ t : Finset (Fin n), s ⊆ t ∧ t ∈ Y) := Iff.rfl

/-- `chvatalSATC6 X Y` holds if and only if all members of `X` of size `> 1` belong to
`Y.downwardClosure`. -/
theorem chvatalSATC6_iff_filter_one_lt_subset_downwardClosure {X Y : Finset (Finset (Fin n))} :
    chvatalSATC6 X Y ↔ {s ∈ X | 1 < #s} ⊆ Y.downwardClosure := by
  refine ⟨fun h s hs ↦ ?_, fun hsub s hs1 hsX ↦ ?_⟩
  · obtain ⟨hsX, hs1⟩ := Finset.mem_filter.mp hs
    obtain ⟨t, hst, htY⟩ := h s hs1 hsX
    exact Finset.mem_downwardClosure.mpr ⟨t, htY, hst⟩
  · obtain ⟨t, htY, hst⟩ := Finset.mem_downwardClosure.mp (hsub (Finset.mem_filter.mpr ⟨hsX, hs1⟩))
    exact ⟨t, hst, htY⟩

/-- Under `(c2)`, `(c5)`, and `Y.Nonempty`, `chvatalSATC6 X Y` holds if and only if
`X = Y.downwardClosure ∪ {s : Finset (Fin n) | #s ≤ 1}` (the minimal downset containing `Y` and all
singletons). -/
theorem chvatalSATC6_iff_eq_downwardClosure_union_le_one {X Y : Finset (Finset (Fin n))}
    (hc2 : chvatalSATC2 X Y) (hc5 : chvatalSATC5 X) (hY : Y.Nonempty) :
    chvatalSATC6 X Y ↔
      X = Y.downwardClosure ∪ (Finset.univ : Finset (Finset (Fin n))).filter (fun s ↦ #s ≤ 1) := by
  constructor
  · intro hc6
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hsX ↦ ?_, fun hs ↦ ?_⟩
    · by_cases hs1 : #s ≤ 1
      · exact Or.inr hs1
      · obtain ⟨t, hst, htY⟩ := hc6 s (by omega) hsX
        exact Or.inl (Finset.mem_downwardClosure.mpr ⟨t, htY, hst⟩)
    · rcases hs with hsdc | hs1
      · exact chvatalSATC2_iff_downwardClosure_subset.mp hc2 hsdc
      · rcases (by omega : #s = 0 ∨ #s = 1) with hs0 | hs1'
        · rw [Finset.card_eq_zero.mp hs0]
          obtain ⟨t, htY⟩ := hY
          exact hc2 ∅ t (Finset.empty_subset t) htY
        · exact hc5 s hs1'
  · intro hEq s hs1 hsX
    rw [hEq, Finset.mem_union, Finset.mem_filter] at hsX
    rcases hsX with hsdc | ⟨_, hsle⟩
    · obtain ⟨t, htY, hst⟩ := Finset.mem_downwardClosure.mp hsdc
      exact ⟨t, hst, htY⟩
    · omega

/-- Under `(c2)`, `(c5)`, `(c6)`, and `Y.Nonempty`, `X` is automatically a lower set (`IsLowerSet`).
-/
theorem isLowerSet_of_c2_c5_c6 {X Y : Finset (Finset (Fin n))}
    (hc2 : chvatalSATC2 X Y) (hc5 : chvatalSATC5 X) (hc6 : chvatalSATC6 X Y)
    (hY : Y.Nonempty) : IsLowerSet (X : Set (Finset (Fin n))) := by
  rw [(chvatalSATC6_iff_eq_downwardClosure_union_le_one hc2 hc5 hY).mp hc6]
  intro A B hBA hA
  rw [Finset.mem_coe, Finset.mem_union, Finset.mem_filter] at hA ⊢
  rcases hA with hAdc | ⟨_, hA1⟩
  · exact Or.inl (Finset.isLowerSet_downwardClosure Y hBA hAdc)
  · exact Or.inr ⟨Finset.mem_univ B, (Finset.card_le_card hBA).trans hA1⟩

/-- Constraint `(c7)`: every member `s ∈ X` either belongs to `Y` or is disjoint from some member
`t ∈ Y`. -/
def chvatalSATC7 (X Y : Finset (Finset (Fin n))) : Prop :=
  ∀ s : Finset (Fin n), s ∈ X → s ∈ Y ∨ ∃ t : Finset (Fin n), Disjoint t s ∧ t ∈ Y

/-- Definitional unfolding of `Papers.arxiv_2608_06432.chvatalSATC7`. -/
theorem chvatalSATC7_def (X Y : Finset (Finset (Fin n))) :
    chvatalSATC7 X Y =
      ∀ s : Finset (Fin n), s ∈ X → s ∈ Y ∨ ∃ t : Finset (Fin n), Disjoint t s ∧ t ∈ Y := rfl

/-- Logical characterization of `Papers.arxiv_2608_06432.chvatalSATC7`. -/
@[grind =]
theorem chvatalSATC7_iff {X Y : Finset (Finset (Fin n))} :
    chvatalSATC7 X Y ↔
      ∀ s : Finset (Fin n), s ∈ X → s ∈ Y ∨ ∃ t : Finset (Fin n), Disjoint t s ∧ t ∈ Y := Iff.rfl

/-- Set-difference formulation of `(c7)`: every set in `X \ Y` is disjoint from some member of `Y`.
-/
theorem chvatalSATC7_iff_sdiff {X Y : Finset (Finset (Fin n))} :
    chvatalSATC7 X Y ↔ ∀ s ∈ X \ Y, ∃ t ∈ Y, Disjoint t s := by
  refine ⟨fun h s hs ↦ ?_, fun h s hsX ↦ ?_⟩
  · obtain ⟨hsX, hsnotY⟩ := Finset.mem_sdiff.mp hs
    obtain ⟨t, hdisj, htY⟩ := (h s hsX).resolve_left hsnotY
    exact ⟨t, htY, hdisj⟩
  · by_cases hsY : s ∈ Y
    · exact Or.inl hsY
    · obtain ⟨t, htY, hdisj⟩ := h s (Finset.mem_sdiff.mpr ⟨hsX, hsY⟩)
      exact Or.inr ⟨t, hdisj, htY⟩

/-- Structural interpretation of `(c7)` for nonempty `Y`: under `(c1)` and `Y ⊆ X`,
`chvatalSATC7 X Y` holds if and only if `Y` is a maximal intersecting subfamily in `X`. -/
theorem chvatalSATC7_iff_isMaximalIntersectingIn_of_nonempty {X Y : Finset (Finset (Fin n))}
    (hc1 : chvatalSATC1 Y) (hYX : Y ⊆ X) (hY : Y.Nonempty) :
    chvatalSATC7 X Y ↔ IsMaximalIntersectingIn X Y := by
  rw [chvatalSATC7_iff_sdiff, isMaximalIntersectingIn_iff_forall_sdiff_exists_disjoint hY]
  have hint : (Y : Set (Finset (Fin n))).Intersecting := chvatalSATC1_iff_intersecting.mp hc1
  exact ⟨fun h ↦ ⟨hYX, hint, h⟩, fun h ↦ h.2.2⟩

/-- Unconditional structural interpretation of `(c7)`: under `(c1)` and `Y ⊆ X`, `chvatalSATC7 X Y`
holds if and only if `Y` is a maximal intersecting subfamily in `X` and `∅ ∈ X → Y.Nonempty`. -/
theorem chvatalSATC7_iff_isMaximalIntersectingIn {X Y : Finset (Finset (Fin n))}
    (hc1 : chvatalSATC1 Y) (hYX : Y ⊆ X) :
    chvatalSATC7 X Y ↔ IsMaximalIntersectingIn X Y ∧ (∅ ∈ X → Y.Nonempty) := by
  have hint : (Y : Set (Finset (Fin n))).Intersecting := chvatalSATC1_iff_intersecting.mp hc1
  rw [chvatalSATC7_iff_sdiff, isMaximalIntersectingIn_iff_sdiff]
  refine ⟨fun h ↦ ⟨⟨hYX, hint, fun s hs ↦ Or.inr (h s hs)⟩, fun h0X ↦ ?_⟩,
    fun ⟨⟨_, _, hsdiff⟩, h0⟩ s hs ↦ ?_⟩
  · have h0notY : ∅ ∉ Y := fun h0Y ↦ hint h0Y h0Y (Finset.disjoint_empty_left ∅)
    obtain ⟨t, htY, _⟩ := h ∅ (Finset.mem_sdiff.mpr ⟨h0X, h0notY⟩)
    exact ⟨t, htY⟩
  · rcases hsdiff s hs with rfl | hex
    · obtain ⟨t, htY⟩ := h0 (Finset.mem_sdiff.mp hs).1
      exact ⟨t, htY, Finset.disjoint_empty_right t⟩
    · exact hex

/-- Full Chvátal SAT constraint relation on a pair of families `(X, Y)` over `Fin n`, combining
`(c1)` through `(c7)`. -/
def ChvatalSATPair (n : ℕ) (X Y : Finset (Finset (Fin n))) : Prop :=
  chvatalSATC1 Y ∧ chvatalSATC2 X Y ∧ chvatalSATC3 X Y ∧ chvatalSATC4 Y ∧
    chvatalSATC5 X ∧ chvatalSATC6 X Y ∧ chvatalSATC7 X Y

/-- Definitional unfolding of `Papers.arxiv_2608_06432.ChvatalSATPair`. -/
theorem chvatalSATPair_def (n : ℕ) (X Y : Finset (Finset (Fin n))) :
    ChvatalSATPair n X Y =
      (chvatalSATC1 Y ∧ chvatalSATC2 X Y ∧ chvatalSATC3 X Y ∧ chvatalSATC4 Y ∧
        chvatalSATC5 X ∧ chvatalSATC6 X Y ∧ chvatalSATC7 X Y) := rfl

/-- Logical characterization of `Papers.arxiv_2608_06432.ChvatalSATPair`. -/
@[grind =]
theorem chvatalSATPair_iff {X Y : Finset (Finset (Fin n))} :
    ChvatalSATPair n X Y ↔
      chvatalSATC1 Y ∧ chvatalSATC2 X Y ∧ chvatalSATC3 X Y ∧ chvatalSATC4 Y ∧
        chvatalSATC5 X ∧ chvatalSATC6 X Y ∧ chvatalSATC7 X Y := Iff.rfl

/-- The family predicate `φ^{SAT}` on `Fin n` generated over `Y` by existential quantification over
`X` in `ChvatalSATPair n X Y`. -/
def chvatalSATPred (n : ℕ) (Y : Finset (Finset (Fin n))) : Prop :=
  ∃ X : Finset (Finset (Fin n)), ChvatalSATPair n X Y

/-- Definitional unfolding of `Papers.arxiv_2608_06432.chvatalSATPred`. -/
theorem chvatalSATPred_def (n : ℕ) (Y : Finset (Finset (Fin n))) :
    chvatalSATPred n Y = ∃ X : Finset (Finset (Fin n)), ChvatalSATPair n X Y := rfl

/-- Logical characterization of `Papers.arxiv_2608_06432.chvatalSATPred`. -/
@[simp, grind =]
theorem chvatalSATPred_iff {Y : Finset (Finset (Fin n))} :
    chvatalSATPred n Y ↔ ∃ X : Finset (Finset (Fin n)), ChvatalSATPair n X Y := Iff.rfl

/-- Every pair `(X, Y)` satisfying `ChvatalSATPair n X Y` has `chvatalPred n Y`. -/
theorem ChvatalSATPair.chvatalPred {X Y : Finset (Finset (Fin n))} (h : ChvatalSATPair n X Y) :
    chvatalPred n Y :=
  (exists_X_chvatalSATC1ToC3_iff_chvatalPred n Y).mp ⟨X, h.1, h.2.1, h.2.2.1⟩

/-- Every family satisfying `chvatalSATPred n` satisfies `chvatalPred n`. -/
theorem chvatalSATPred_imp_chvatalPred {Y : Finset (Finset (Fin n))} (h : chvatalSATPred n Y) :
    chvatalPred n Y :=
  let ⟨_, hpair⟩ := h; hpair.chvatalPred

end SATConstraints

/-! ### 3. Propositional clause encoding on `BooleanFunction.Literal (2 * 2 ^ n)` -/

section ClauseEncoding

variable {n : ℕ}

/-- Canonical bijection indexing the `2 * 2 ^ n` propositional variables `Sum.inl s` (`x_s`) and
`Sum.inr s` (`y_s`) for `s : Finset (Fin n)` by `Fin (2 * 2 ^ n)`. -/
noncomputable def chvatalVarEquiv (n : ℕ) :
    Finset (Fin n) ⊕ Finset (Fin n) ≃ Fin (2 * 2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp [two_mul])

/-- Variable index `x_s : Fin (2 * 2 ^ n)` representing membership `s ∈ X`. -/
noncomputable def chvatalXVar (n : ℕ) (s : Finset (Fin n)) : Fin (2 * 2 ^ n) :=
  chvatalVarEquiv n (Sum.inl s)

/-- Variable index `y_s : Fin (2 * 2 ^ n)` representing membership `s ∈ Y`. -/
noncomputable def chvatalYVar (n : ℕ) (s : Finset (Fin n)) : Fin (2 * 2 ^ n) :=
  chvatalVarEquiv n (Sum.inr s)

/-- Positive literal `x_s` in `BooleanFunction.Literal (2 * 2 ^ n)`. -/
noncomputable def posXLit (n : ℕ) (s : Finset (Fin n)) : BooleanFunction.Literal (2 * 2 ^ n) :=
  ⟨chvatalXVar n s, true⟩

/-- Negated literal `¬ x_s` in `BooleanFunction.Literal (2 * 2 ^ n)`. -/
noncomputable def negXLit (n : ℕ) (s : Finset (Fin n)) : BooleanFunction.Literal (2 * 2 ^ n) :=
  ⟨chvatalXVar n s, false⟩

/-- Positive literal `y_s` in `BooleanFunction.Literal (2 * 2 ^ n)`. -/
noncomputable def posYLit (n : ℕ) (s : Finset (Fin n)) : BooleanFunction.Literal (2 * 2 ^ n) :=
  ⟨chvatalYVar n s, true⟩

/-- Negated literal `¬ y_s` in `BooleanFunction.Literal (2 * 2 ^ n)`. -/
noncomputable def negYLit (n : ℕ) (s : Finset (Fin n)) : BooleanFunction.Literal (2 * 2 ^ n) :=
  ⟨chvatalYVar n s, false⟩

/-- Set family `{s : Finset (Fin n) | x s = true}` decoded from a Boolean indicator `x`. -/
def chvatalBoolFamily (x : Finset (Fin n) → Bool) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun s ↦ x s = true)

/-- Membership in `chvatalBoolFamily x` holds if and only if `x s = true`. -/
@[simp]
theorem mem_chvatalBoolFamily {x : Finset (Fin n) → Bool} {s : Finset (Fin n)} :
    s ∈ chvatalBoolFamily x ↔ x s = true := by
  simp [chvatalBoolFamily]

/-- Decoding `fun s ↦ decide (s ∈ F)` via `chvatalBoolFamily` recovers `F`. -/
@[simp]
theorem chvatalBoolFamily_decide (F : Finset (Finset (Fin n))) :
    chvatalBoolFamily (fun s ↦ decide (s ∈ F)) = F := by
  ext s; simp

/-- Two-family Boolean assignment on `Fin (2 * 2 ^ n)` induced by `x, y : Finset (Fin n) → Bool`
(via `Sum.elim x y : Finset (Fin n) ⊕ Finset (Fin n) → Bool`). -/
noncomputable def chvatalBoolAssignment (n : ℕ) (x y : Finset (Fin n) → Bool) :
    Fin (2 * 2 ^ n) → Bool :=
  Sum.elim x y ∘ (chvatalVarEquiv n).symm

/-- Evaluating `chvatalBoolAssignment n x y` at `chvatalXVar n s` returns `x s`. -/
@[simp]
theorem chvatalBoolAssignment_xVar (x y : Finset (Fin n) → Bool) (s : Finset (Fin n)) :
    chvatalBoolAssignment n x y (chvatalXVar n s) = x s := by
  simp [chvatalBoolAssignment, chvatalXVar]

/-- Evaluating `chvatalBoolAssignment n x y` at `chvatalYVar n s` returns `y s`. -/
@[simp]
theorem chvatalBoolAssignment_yVar (x y : Finset (Fin n) → Bool) (s : Finset (Fin n)) :
    chvatalBoolAssignment n x y (chvatalYVar n s) = y s := by
  simp [chvatalBoolAssignment, chvatalYVar]

/-- Two-family Boolean assignment on `Fin (2 * 2 ^ n)` induced directly by set families `X` and `Y`.
-/
noncomputable def chvatalPairAssignment (n : ℕ) (X Y : Finset (Finset (Fin n))) :
    Fin (2 * 2 ^ n) → Bool :=
  chvatalBoolAssignment n (fun s ↦ decide (s ∈ X)) (fun s ↦ decide (s ∈ Y))

/-- Family `X` extracted from the `x_s` coordinates of an assignment `z : Fin (2 * 2 ^ n) → Bool`.
-/
noncomputable def chvatalAssignmentX (z : Fin (2 * 2 ^ n) → Bool) : Finset (Finset (Fin n)) :=
  chvatalBoolFamily (fun s ↦ z (chvatalXVar n s))

/-- Family `Y` extracted from the `y_s` coordinates of an assignment `z : Fin (2 * 2 ^ n) → Bool`.
-/
noncomputable def chvatalAssignmentY (z : Fin (2 * 2 ^ n) → Bool) : Finset (Finset (Fin n)) :=
  chvatalBoolFamily (fun s ↦ z (chvatalYVar n s))

/-- Reconstructing `chvatalBoolAssignment` from the `x_s` and `y_s` projections recovers `z`. -/
@[simp]
theorem chvatalBoolAssignment_reconstruct (z : Fin (2 * 2 ^ n) → Bool) :
    chvatalBoolAssignment n (fun s ↦ z (chvatalXVar n s)) (fun s ↦ z (chvatalYVar n s)) = z := by
  ext v
  obtain ⟨u, rfl⟩ := (chvatalVarEquiv n).surjective v
  rcases u with s | s <;> simp [chvatalBoolAssignment, chvatalXVar, chvatalYVar]

/-- Reconstructing `chvatalPairAssignment` from `chvatalAssignmentX` and `chvatalAssignmentY`
recovers `z`. -/
@[simp]
theorem chvatalPairAssignment_assignmentXY (z : Fin (2 * 2 ^ n) → Bool) :
    chvatalPairAssignment n (chvatalAssignmentX z) (chvatalAssignmentY z) = z := by
  have hx : (fun s ↦ decide (s ∈ chvatalAssignmentX z)) = fun s ↦ z (chvatalXVar n s) := by
    ext s; simp [chvatalAssignmentX]
  have hy : (fun s ↦ decide (s ∈ chvatalAssignmentY z)) = fun s ↦ z (chvatalYVar n s) := by
    ext s; simp [chvatalAssignmentY]
  rw [chvatalPairAssignment, hx, hy, chvatalBoolAssignment_reconstruct]

/-- Disjunctive clauses `{¬ y_s, ¬ y_t}` (`s ∩ t = ∅`) encoding constraint `(c1)`. -/
noncomputable def chvatalClausesC1 (n : ℕ) :
    Finset (Finset (BooleanFunction.Literal (2 * 2 ^ n))) :=
  ((Finset.univ ×ˢ Finset.univ).filter
    (fun p : Finset (Fin n) × Finset (Fin n) ↦ Disjoint p.1 p.2)).image
    (fun p ↦ {negYLit n p.1, negYLit n p.2})

/-- Disjunctive clauses `{¬ y_t, x_s}` (`s ⊆ t`) encoding constraint `(c2)`. -/
noncomputable def chvatalClausesC2 (n : ℕ) :
    Finset (Finset (BooleanFunction.Literal (2 * 2 ^ n))) :=
  ((Finset.univ ×ˢ Finset.univ).filter
    (fun p : Finset (Fin n) × Finset (Fin n) ↦ p.1 ⊆ p.2)).image
    (fun p ↦ {negYLit n p.2, posXLit n p.1})

/-- Unit clauses `{¬ y_s}` (`#s ∈ {1, 2}`) encoding constraint `(c4)`. -/
noncomputable def chvatalClausesC4 (n : ℕ) :
    Finset (Finset (BooleanFunction.Literal (2 * 2 ^ n))) :=
  (Finset.univ.filter (fun s : Finset (Fin n) ↦ #s = 1 ∨ #s = 2)).image
    (fun s ↦ {negYLit n s})

/-- Unit clauses `{x_s}` (`#s = 1`) encoding constraint `(c5)`. -/
noncomputable def chvatalClausesC5 (n : ℕ) :
    Finset (Finset (BooleanFunction.Literal (2 * 2 ^ n))) :=
  (Finset.univ.filter (fun s : Finset (Fin n) ↦ #s = 1)).image
    (fun s ↦ {posXLit n s})

/-- Disjunctive clauses `{¬ x_s} ∪ {y_t | s ⊆ t}` (`1 < #s`) encoding constraint `(c6)`. -/
noncomputable def chvatalClausesC6 (n : ℕ) :
    Finset (Finset (BooleanFunction.Literal (2 * 2 ^ n))) :=
  (Finset.univ.filter (fun s : Finset (Fin n) ↦ 1 < #s)).image
    (fun s ↦ insert (negXLit n s)
      ((Finset.univ.filter (fun t : Finset (Fin n) ↦ s ⊆ t)).image (posYLit n)))

/-- Disjunctive clauses `{y_t | Disjoint t s} ∪ {¬ x_s, y_s}` encoding constraint `(c7)`. -/
noncomputable def chvatalClausesC7 (n : ℕ) :
    Finset (Finset (BooleanFunction.Literal (2 * 2 ^ n))) :=
  Finset.univ.image
    (fun s : Finset (Fin n) ↦
      ((Finset.univ.filter (fun t : Finset (Fin n) ↦ Disjoint t s)).image (posYLit n)) ∪
        {negXLit n s, posYLit n s})

/-- The combined CNF clause family on `BooleanFunction.Literal (2 * 2 ^ n)` for all clausal
constraints `(c1)`, `(c2)`, `(c4)`, `(c5)`, `(c6)`, and `(c7)`. -/
noncomputable def chvatalSATClauses (n : ℕ) :
    Finset (Finset (BooleanFunction.Literal (2 * 2 ^ n))) :=
  chvatalClausesC1 n ∪ chvatalClausesC2 n ∪ chvatalClausesC4 n ∪
    chvatalClausesC5 n ∪ chvatalClausesC6 n ∪ chvatalClausesC7 n

/-- Cardinality inequality `(c3)` on Boolean assignments `x, y : Finset (Fin n) → Bool`:
`∑_{s, e ∈ s} x_s < ∑_s y_s` for every `e : Fin n`. -/
def chvatalBoolCardC3 (x y : Finset (Fin n) → Bool) : Prop :=
  ∀ e : Fin n,
    (∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (e ∈ ·), (x s).toNat) <
      ∑ s : Finset (Fin n), (y s).toNat

/-- Cardinality inequality `(c3)` evaluated directly on a literal assignment
`z : Fin (2 * 2 ^ n) → Bool`. -/
noncomputable def chvatalAssignmentCardC3 (z : Fin (2 * 2 ^ n) → Bool) : Prop :=
  chvatalBoolCardC3 (fun s ↦ z (chvatalXVar n s)) (fun s ↦ z (chvatalYVar n s))

/-- Evaluating `chvatalAssignmentCardC3` on `chvatalBoolAssignment n x y` reduces to
`chvatalBoolCardC3 x y`. -/
@[simp]
theorem chvatalAssignmentCardC3_boolAssignment (x y : Finset (Fin n) → Bool) :
    chvatalAssignmentCardC3 (chvatalBoolAssignment n x y) ↔ chvatalBoolCardC3 x y := by
  simp [chvatalAssignmentCardC3]

/-- Equivalence between `chvatalBoolCardC3 x y` and `chvatalSATC3` on the decoded families. -/
theorem chvatalBoolCardC3_iff (x y : Finset (Fin n) → Bool) :
    chvatalBoolCardC3 x y ↔ chvatalSATC3 (chvatalBoolFamily x) (chvatalBoolFamily y) := by
  have hY : (∑ s : Finset (Fin n), (y s).toNat) = #(chvatalBoolFamily y) := by
    have hfn : ∀ s : Finset (Fin n), (y s).toNat = if y s = true then 1 else 0 := fun s ↦ by
      cases y s <;> rfl
    simp [chvatalBoolFamily, hfn]
  have hX : ∀ e : Fin n,
      (∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (e ∈ ·), (x s).toNat) =
        #{s ∈ chvatalBoolFamily x | e ∈ s} := fun e ↦ by
    have hfn : ∀ s : Finset (Fin n), (x s).toNat = if x s = true then 1 else 0 := fun s ↦ by
      cases x s <;> rfl
    simp only [hfn, Finset.sum_boole, Nat.cast_id]
    congr 1; ext s; simp [chvatalBoolFamily, and_comm]
  simp only [chvatalBoolCardC3, chvatalSATC3_iff, hY, hX]

private lemma boolConj_image_evalClause_union
    (A B : Finset (Finset (BooleanFunction.Literal (2 * 2 ^ n))))
    (z : Fin (2 * 2 ^ n) → Bool) :
    (BooleanFunction.boolConj ((A ∪ B).image BooleanFunction.evalClause) z = true) ↔
      BooleanFunction.boolConj (A.image BooleanFunction.evalClause) z = true ∧
        BooleanFunction.boolConj (B.image BooleanFunction.evalClause) z = true := by
  rw [Finset.image_union, BooleanFunction.boolConj_union, Bool.and_eq_true]

private lemma boolConj_image_evalClause_iff
    (S : Finset (Finset (BooleanFunction.Literal (2 * 2 ^ n))))
    (z : Fin (2 * 2 ^ n) → Bool) :
    BooleanFunction.boolConj (S.image BooleanFunction.evalClause) z = true ↔
      ∀ C ∈ S, BooleanFunction.evalClause C z = true := by
  simp only [BooleanFunction.boolConj_eq_true_iff, Finset.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]

private lemma boolConj_c1_iff (x y : Finset (Fin n) → Bool) :
    BooleanFunction.boolConj ((chvatalClausesC1 n).image BooleanFunction.evalClause)
        (chvatalBoolAssignment n x y) = true ↔
      chvatalSATC1 (chvatalBoolFamily y) := by
  rw [boolConj_image_evalClause_iff, chvatalSATC1_iff]
  constructor
  · intro h s t hdisj ⟨hs, ht⟩
    have hmem : {negYLit n s, negYLit n t} ∈ chvatalClausesC1 n :=
      Finset.mem_image.mpr ⟨(s, t), Finset.mem_filter.mpr ⟨by simp, hdisj⟩, rfl⟩
    have hev := BooleanFunction.evalClause_eq_true_iff.mp (h _ hmem)
    rw [mem_chvatalBoolFamily] at hs ht
    rcases hev with ⟨l, hl, hleval⟩
    rcases Finset.mem_insert.mp hl with rfl | hl'
    · simp [negYLit, hs] at hleval
    · rw [Finset.mem_singleton.mp hl'] at hleval
      simp [negYLit, ht] at hleval
  · intro h C hC
    obtain ⟨⟨s, t⟩, hp, rfl⟩ := Finset.mem_image.mp hC
    have hdisj : Disjoint s t := (Finset.mem_filter.mp hp).2
    have hnot := h s t hdisj
    rw [mem_chvatalBoolFamily, mem_chvatalBoolFamily] at hnot
    refine BooleanFunction.evalClause_eq_true_iff.mpr ?_
    cases hys : y s
    · exact ⟨negYLit n s, Finset.mem_insert_self _ _, by simp [negYLit, hys]⟩
    · have hyt : y t = false := by
        cases hyt' : y t
        · rfl
        · exact False.elim (hnot ⟨hys, hyt'⟩)
      exact ⟨negYLit n t, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        by simp [negYLit, hyt]⟩

private lemma boolConj_c2_iff (x y : Finset (Fin n) → Bool) :
    BooleanFunction.boolConj ((chvatalClausesC2 n).image BooleanFunction.evalClause)
        (chvatalBoolAssignment n x y) = true ↔
      chvatalSATC2 (chvatalBoolFamily x) (chvatalBoolFamily y) := by
  rw [boolConj_image_evalClause_iff, chvatalSATC2_iff]
  constructor
  · intro h s t hst ht
    have hmem : {negYLit n t, posXLit n s} ∈ chvatalClausesC2 n :=
      Finset.mem_image.mpr ⟨(s, t), Finset.mem_filter.mpr ⟨by simp, hst⟩, rfl⟩
    have hev := BooleanFunction.evalClause_eq_true_iff.mp (h _ hmem)
    rw [mem_chvatalBoolFamily] at ht ⊢
    rcases hev with ⟨l, hl, hleval⟩
    rcases Finset.mem_insert.mp hl with rfl | hl'
    · simp [negYLit, ht] at hleval
    · rw [Finset.mem_singleton.mp hl'] at hleval
      simpa [posXLit] using hleval
  · intro h C hC
    obtain ⟨⟨s, t⟩, hp, rfl⟩ := Finset.mem_image.mp hC
    have hst : s ⊆ t := (Finset.mem_filter.mp hp).2
    refine BooleanFunction.evalClause_eq_true_iff.mpr ?_
    cases hyt : y t
    · exact ⟨negYLit n t, Finset.mem_insert_self _ _, by simp [negYLit, hyt]⟩
    · have hxs : x s = true :=
        mem_chvatalBoolFamily.mp (h s t hst (mem_chvatalBoolFamily.mpr hyt))
      exact ⟨posXLit n s, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        by simp [posXLit, hxs]⟩

private lemma boolConj_c4_iff (x y : Finset (Fin n) → Bool) :
    BooleanFunction.boolConj ((chvatalClausesC4 n).image BooleanFunction.evalClause)
        (chvatalBoolAssignment n x y) = true ↔
      chvatalSATC4 (chvatalBoolFamily y) := by
  simp only [chvatalClausesC4, BooleanFunction.boolConj_eq_true_iff, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, BooleanFunction.evalClause_eq_true_iff, Finset.mem_singleton,
    exists_eq_left, negYLit, BooleanFunction.Literal.eval_mk_false, chvatalBoolAssignment_yVar,
    Bool.not_eq_true', chvatalSATC4_iff, mem_chvatalBoolFamily]
  refine forall_congr' fun s ↦ imp_congr_right fun _ ↦ ?_
  cases y s <;> simp

private lemma boolConj_c5_iff (x y : Finset (Fin n) → Bool) :
    BooleanFunction.boolConj ((chvatalClausesC5 n).image BooleanFunction.evalClause)
        (chvatalBoolAssignment n x y) = true ↔
      chvatalSATC5 (chvatalBoolFamily x) := by
  simp only [chvatalClausesC5, BooleanFunction.boolConj_eq_true_iff, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, BooleanFunction.evalClause_eq_true_iff, Finset.mem_singleton,
    exists_eq_left, posXLit, BooleanFunction.Literal.eval_mk_true, chvatalBoolAssignment_xVar,
    chvatalSATC5_iff, mem_chvatalBoolFamily]

private lemma boolConj_c6_iff (x y : Finset (Fin n) → Bool) :
    BooleanFunction.boolConj ((chvatalClausesC6 n).image BooleanFunction.evalClause)
        (chvatalBoolAssignment n x y) = true ↔
      chvatalSATC6 (chvatalBoolFamily x) (chvatalBoolFamily y) := by
  simp only [chvatalClausesC6, BooleanFunction.boolConj_eq_true_iff, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, BooleanFunction.evalClause_eq_true_iff, Finset.mem_insert,
    exists_eq_or_imp, exists_exists_and_eq_and, negXLit, posYLit,
    BooleanFunction.Literal.eval_mk_false, BooleanFunction.Literal.eval_mk_true,
    chvatalBoolAssignment_xVar, chvatalBoolAssignment_yVar, Bool.not_eq_true',
    chvatalSATC6_iff, mem_chvatalBoolFamily]
  refine forall_congr' fun s ↦ imp_congr_right fun _ ↦ ?_
  cases x s <;> simp

private lemma boolConj_c7_iff (x y : Finset (Fin n) → Bool) :
    BooleanFunction.boolConj ((chvatalClausesC7 n).image BooleanFunction.evalClause)
        (chvatalBoolAssignment n x y) = true ↔
      chvatalSATC7 (chvatalBoolFamily x) (chvatalBoolFamily y) := by
  rw [boolConj_image_evalClause_iff, chvatalSATC7_iff]
  constructor
  · intro h s hsX
    have hmem :
        ((Finset.univ.filter (fun t : Finset (Fin n) ↦ Disjoint t s)).image (posYLit n)) ∪
          {negXLit n s, posYLit n s} ∈ chvatalClausesC7 n :=
      Finset.mem_image_of_mem _ (Finset.mem_univ s)
    have hev := BooleanFunction.evalClause_eq_true_iff.mp (h _ hmem)
    rw [mem_chvatalBoolFamily] at hsX ⊢
    rcases hev with ⟨l, hl, hleval⟩
    rcases Finset.mem_union.mp hl with hlt | hls
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hlt
      have hdisj : Disjoint t s := (Finset.mem_filter.mp ht).2
      have hyt : y t = true := by simpa [posYLit] using hleval
      exact Or.inr ⟨t, hdisj, mem_chvatalBoolFamily.mpr hyt⟩
    · rcases Finset.mem_insert.mp hls with rfl | hls'
      · simp [negXLit, hsX] at hleval
      · rw [Finset.mem_singleton.mp hls'] at hleval
        exact Or.inl (by simpa [posYLit] using hleval)
  · intro h C hC
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hC
    refine BooleanFunction.evalClause_eq_true_iff.mpr ?_
    cases hxs : x s
    · exact ⟨negXLit n s, Finset.mem_union_right _ (Finset.mem_insert_self _ _),
        by simp [negXLit, hxs]⟩
    · rcases h s (mem_chvatalBoolFamily.mpr hxs) with hsY | ⟨t, hdisj, htY⟩
      · have hys : y s = true := mem_chvatalBoolFamily.mp hsY
        exact ⟨posYLit n s,
          Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          by simp [posYLit, hys]⟩
      · have hyt : y t = true := mem_chvatalBoolFamily.mp htY
        exact ⟨posYLit n t,
          Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hdisj⟩)),
          by simp [posYLit, hyt]⟩

/-- **Clause-and-cardinality correctness for Boolean assignments**: an assignment `(x, y)` satisfies
the conjunction `BooleanFunction.boolConj` of all clauses in `chvatalSATClauses n` together with the
cardinality constraint `chvatalBoolCardC3 x y` if and only if the decoded families satisfy
`ChvatalSATPair n`. -/
theorem boolConj_chvatalSATClauses_and_card_iff_chvatalSATPair (n : ℕ)
    (x y : Finset (Fin n) → Bool) :
    (BooleanFunction.boolConj ((chvatalSATClauses n).image BooleanFunction.evalClause)
        (chvatalBoolAssignment n x y) = true ∧
      chvatalBoolCardC3 x y) ↔
      ChvatalSATPair n (chvatalBoolFamily x) (chvatalBoolFamily y) := by
  rw [chvatalSATClauses, boolConj_image_evalClause_union, boolConj_image_evalClause_union,
    boolConj_image_evalClause_union, boolConj_image_evalClause_union,
    boolConj_image_evalClause_union, boolConj_c1_iff, boolConj_c2_iff, boolConj_c4_iff,
    boolConj_c5_iff, boolConj_c6_iff, boolConj_c7_iff, chvatalBoolCardC3_iff, chvatalSATPair_iff]
  tauto

/-- **Clause-and-cardinality correctness for family pairs `(X, Y)`**: `chvatalPairAssignment n X Y`
satisfies all clauses in `chvatalSATClauses n` and `chvatalAssignmentCardC3` if and only if
`ChvatalSATPair n X Y` holds. -/
theorem boolConj_chvatalSATClauses_pairAssignment_iff_chvatalSATPair (n : ℕ)
    (X Y : Finset (Finset (Fin n))) :
    (BooleanFunction.boolConj ((chvatalSATClauses n).image BooleanFunction.evalClause)
        (chvatalPairAssignment n X Y) = true ∧
      chvatalAssignmentCardC3 (chvatalPairAssignment n X Y)) ↔
      ChvatalSATPair n X Y := by
  rw [chvatalPairAssignment, chvatalAssignmentCardC3_boolAssignment,
    boolConj_chvatalSATClauses_and_card_iff_chvatalSATPair, chvatalBoolFamily_decide,
    chvatalBoolFamily_decide]

/-- There exists a literal assignment `z : Fin (2 * 2 ^ n) → Bool` satisfying `chvatalSATClauses n`
and `chvatalAssignmentCardC3 z` if and only if `chvatalSATPred n` is satisfiable. -/
theorem exists_satisfying_assignment_chvatalSATClauses_iff_isSatisfiable (n : ℕ) :
    (∃ z : Fin (2 * 2 ^ n) → Bool,
      BooleanFunction.boolConj ((chvatalSATClauses n).image BooleanFunction.evalClause) z = true ∧
      chvatalAssignmentCardC3 z) ↔
      IsSatisfiable (chvatalSATPred n) := by
  rw [isSatisfiable_iff]
  constructor
  · rintro ⟨z, hz, hcard⟩
    refine ⟨chvatalAssignmentY z, chvatalAssignmentX z, ?_⟩
    refine (boolConj_chvatalSATClauses_pairAssignment_iff_chvatalSATPair n
      (chvatalAssignmentX z) (chvatalAssignmentY z)).mp ?_
    rw [chvatalPairAssignment_assignmentXY]
    exact ⟨hz, hcard⟩
  · rintro ⟨Y, X, hpair⟩
    exact ⟨chvatalPairAssignment n X Y,
      (boolConj_chvatalSATClauses_pairAssignment_iff_chvatalSATPair n X Y).mpr hpair⟩

end ClauseEncoding

/-! ### 4. Equisatisfiability with `chvatalPred` and isomorphism invariance -/

section CorrectnessAndInvariance

/-- Sharpness at `n = 0`: on `Fin 0`, the empty pair `(∅, ∅)` vacuously satisfies
`ChvatalSATPair 0 ∅ ∅`, so `chvatalSATPred 0 ∅` holds (matching `chvatalPred_zero_empty`). -/
theorem chvatalSATPred_zero_empty : chvatalSATPred 0 ∅ := by
  refine ⟨∅, ?_⟩
  refine chvatalSATPair_iff.mpr ⟨fun _ _ _ ⟨hs, _⟩ ↦ Finset.notMem_empty _ hs,
    fun _ _ _ ht ↦ False.elim (Finset.notMem_empty _ ht),
    fun e ↦ Fin.elim0 e,
    fun _ _ hs ↦ Finset.notMem_empty _ hs,
    fun s hs1 ↦ ?_,
    fun _ _ hs ↦ False.elim (Finset.notMem_empty _ hs),
    fun _ hs ↦ False.elim (Finset.notMem_empty _ hs)⟩
  have hle : #s ≤ Fintype.card (Fin 0) := Finset.card_le_univ s
  simp only [Fintype.card_fin] at hle
  omega

/-- **Equisatisfiability of `chvatalSATPred` and `chvatalPred`**: for every `n : ℕ`, the SAT-encoded
predicate `chvatalSATPred n` (`φ^{SAT}`) is satisfiable if and only if Chvátal's counterexample
predicate `chvatalPred n` (`φ^{Chv}`) is satisfiable. -/
theorem isSatisfiable_chvatalSATPred_iff_chvatalPred (n : ℕ) :
    IsSatisfiable (chvatalSATPred n) ↔ IsSatisfiable (chvatalPred n) := by
  rw [isSatisfiable_iff, isSatisfiable_iff]
  refine ⟨fun ⟨Y, hY⟩ ↦ ⟨Y, chvatalSATPred_imp_chvatalPred hY⟩, fun ⟨Y₀, hY₀⟩ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, chvatalSATPred_zero_empty⟩
  · classical
    obtain ⟨hY₀int, hY₀star⟩ := chvatalPred_iff.mp hY₀
    let D : Finset (Fin n) := Finset.univ
    let X₀ : Finset (Finset (Fin n)) := Y₀.downwardClosure
    have hY₀pos : 0 < #Y₀ := Nat.zero_lt_of_lt (hY₀star ⟨0, hn⟩)
    have hX₀D : X₀ ⊆ D.powerset :=
      fun s _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ s)
    have hlt₀ : (D.sup fun e ↦ #{s ∈ X₀ | e ∈ s}) < #Y₀ :=
      (Finset.sup_lt_iff hY₀pos).mpr fun e _ ↦ hY₀star e
    obtain ⟨_, hX₁low, hY₀X₁, hsing₁, hlt₁⟩ :=
      PaperLib.Finset.sup_star_union_singletons_lt_of_sup_star_lt hX₀D
        (Finset.isLowerSet_downwardClosure Y₀) (Finset.subset_downwardClosure Y₀) hY₀int hlt₀
    let X₁ : Finset (Finset (Fin n)) := X₀ ∪ D.image singleton ∪ {∅}
    have h0X₁ : (∅ : Finset (Fin n)) ∈ X₁ :=
      Finset.mem_union_right _ (Finset.mem_singleton_self ∅)
    let ℐ : Finset (Finset (Finset (Fin n))) :=
      X₁.powerset.filter (fun Z ↦ (Z : Set (Finset (Fin n))).Intersecting)
    have hY₀ℐ : Y₀ ∈ ℐ := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hY₀X₁, hY₀int⟩
    obtain ⟨Y, hYℐ, hYmax⟩ := ℐ.exists_max_image Finset.card ⟨Y₀, hY₀ℐ⟩
    have hYX₁ : Y ⊆ X₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hYℐ).1
    have hYint : (Y : Set (Finset (Fin n))).Intersecting := (Finset.mem_filter.mp hYℐ).2
    have hY₀Y : #Y₀ ≤ #Y := hYmax Y₀ hY₀ℐ
    have hYpos : 0 < #Y := lt_of_lt_of_le hY₀pos hY₀Y
    have hYne : Y.Nonempty := Finset.card_pos.mp hYpos
    have hmaxX₁ : IsMaximalIntersectingIn X₁ Y :=
      ⟨hYX₁, hYint, fun Z hYZ hZX₁ hZint ↦
        (Finset.eq_of_subset_of_card_le hYZ
          (hYmax Z (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hZX₁, hZint⟩))).symm⟩
    let X : Finset (Finset (Fin n)) := Y.downwardClosure ∪ D.image singleton ∪ {∅}
    have hXX₁ : X ⊆ X₁ := by
      refine Finset.union_subset (Finset.union_subset (fun s hs ↦ ?_) (fun s hs ↦ ?_))
        (Finset.singleton_subset_iff.mpr h0X₁)
      · obtain ⟨t, htY, hst⟩ := Finset.mem_downwardClosure.mp hs
        exact hX₁low hst (hYX₁ htY)
      · obtain ⟨e, heD, rfl⟩ := Finset.mem_image.mp hs
        exact hsing₁ e heD
    have hYX : Y ⊆ X :=
      fun s hs ↦ Finset.mem_union_left {∅}
        (Finset.mem_union_left _ (Finset.subset_downwardClosure Y hs))
    have hXlow : IsLowerSet (X : Set (Finset (Fin n))) := fun A B hBA hA ↦ by
      rw [Finset.mem_coe] at hA ⊢
      rcases Finset.mem_union.mp hA with hA₁ | hA₀
      · rcases Finset.mem_union.mp hA₁ with hAdc | hAsing
        · exact Finset.mem_union_left {∅}
            (Finset.mem_union_left _ (Finset.isLowerSet_downwardClosure Y hBA hAdc))
        · obtain ⟨e, heD, rfl⟩ := Finset.mem_image.mp hAsing
          rcases Finset.subset_singleton_iff.mp hBA with rfl | rfl
          · exact Finset.mem_union_right _ (Finset.mem_singleton_self ∅)
          · exact Finset.mem_union_left {∅}
              (Finset.mem_union_right _ (Finset.mem_image_of_mem singleton heD))
      · rw [Finset.mem_singleton.mp hA₀] at hBA
        rw [Finset.subset_empty.mp hBA]
        exact Finset.mem_union_right _ (Finset.mem_singleton_self ∅)
    have hstarX : ∀ e : Fin n, #{s ∈ X | e ∈ s} < #Y := fun e ↦ by
      have hle₁ : #{s ∈ X | e ∈ s} ≤ #{s ∈ X₁ | e ∈ s} :=
        Finset.card_le_card fun s hs ↦ by
          rw [Finset.mem_filter] at hs ⊢; exact ⟨hXX₁ hs.1, hs.2⟩
      have hle₂ : #{s ∈ X₁ | e ∈ s} ≤ D.sup fun x ↦ #{s ∈ X₁ | x ∈ s} :=
        Finset.le_sup (f := fun x ↦ #{s ∈ X₁ | x ∈ s}) (Finset.mem_univ e)
      exact (hle₁.trans hle₂).trans_lt (hlt₁.trans_le hY₀Y)
    have hltX : (D.sup fun e ↦ #{s ∈ X | e ∈ s}) < #Y :=
      (Finset.sup_lt_iff hYpos).mpr fun e _ ↦ hstarX e
    have h3le : ∀ s ∈ Y, 3 ≤ #s :=
      (PaperLib.Finset.three_le_card_of_mem_of_sup_star_lt
        (fun s _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ s))
        hXlow hYX hYint hltX).2
    have hc1 : chvatalSATC1 Y := chvatalSATC1_iff_intersecting.mpr hYint
    have hc2 : chvatalSATC2 X Y :=
      chvatalSATC2_iff_downwardClosure_subset.mpr
        (Finset.subset_union_left.trans Finset.subset_union_left)
    have hc3 : chvatalSATC3 X Y := hstarX
    have hc4 : chvatalSATC4 Y := (chvatalSATC4_iff_three_le_card_of_c1 hc1).mpr h3le
    have hc5 : chvatalSATC5 X := chvatalSATC5_iff_forall_singleton_mem.mpr fun e ↦
      Finset.mem_union_left {∅}
        (Finset.mem_union_right _ (Finset.mem_image_of_mem singleton (Finset.mem_univ e)))
    have hc6 : chvatalSATC6 X Y := fun s hs1 hsX ↦ by
      rcases Finset.mem_union.mp hsX with hs₁ | hs₀
      · rcases Finset.mem_union.mp hs₁ with hsdc | hssing
        · obtain ⟨t, htY, hst⟩ := Finset.mem_downwardClosure.mp hsdc
          exact ⟨t, hst, htY⟩
        · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hssing
          rw [Finset.card_singleton] at hs1; omega
      · rw [Finset.mem_singleton.mp hs₀, Finset.card_empty] at hs1; omega
    have hc7 : chvatalSATC7 X Y :=
      (chvatalSATC7_iff_isMaximalIntersectingIn_of_nonempty hc1 hYX hYne).mpr
        (hmaxX₁.mono_left hYX hXX₁)
    exact ⟨Y, X, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩

/-- For positive `n` (`[NeZero n]`), `chvatalSATPred n` is unsatisfiable if and only if
`Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n))` holds. -/
theorem not_isSatisfiable_chvatalSATPred_iff_hasChvatalStarBoundOn (n : ℕ) [NeZero n] :
    ¬ IsSatisfiable (chvatalSATPred n) ↔
      Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n)) := by
  rw [isSatisfiable_chvatalSATPred_iff_chvatalPred,
    not_isSatisfiable_chvatalPred_iff_hasChvatalStarBoundOn]

/-- For positive `n` (`[NeZero n]`), `¬ existsPred (chvatalSATPred n) Finset.univ` is equivalent to
`Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n))`. -/
theorem not_existsPred_chvatalSATPred_univ_iff_hasChvatalStarBoundOn (n : ℕ) [NeZero n] :
    ¬ existsPred (chvatalSATPred n) Finset.univ ↔
      Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n)) := by
  rw [existsPred_univ_iff_isSatisfiable,
    not_isSatisfiable_chvatalSATPred_iff_hasChvatalStarBoundOn]

/-- For `1 ≤ n ≤ 3`, `chvatalSATPred n` is unconditionally unsatisfiable. -/
theorem not_isSatisfiable_chvatalSATPred_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    ¬ IsSatisfiable (chvatalSATPred n) := by
  rw [isSatisfiable_chvatalSATPred_iff_chvatalPred]
  exact not_isSatisfiable_chvatalPred_of_le_three hn1 hn3

/-- For `1 ≤ n ≤ 3`, `¬ existsPred (chvatalSATPred n) Finset.univ` holds unconditionally. -/
theorem not_existsPred_chvatalSATPred_univ_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    ¬ existsPred (chvatalSATPred n) Finset.univ := by
  rw [existsPred_univ_iff_isSatisfiable]
  exact not_isSatisfiable_chvatalSATPred_of_le_three hn1 hn3

private lemma mem_map_finsetCongr_iff {n : ℕ} (π : Fin n ≃ Fin n)
    (F : Finset (Finset (Fin n))) (s : Finset (Fin n)) :
    s ∈ F.map π.finsetCongr.toEmbedding ↔ π.symm.finsetCongr s ∈ F := by
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨?_, fun hs ↦ ⟨π.symm.finsetCongr s, hs, by ext x; simp [Equiv.finsetCongr_apply]⟩⟩
  rintro ⟨a, ha, rfl⟩
  have hEq : π.symm.finsetCongr (π.finsetCongr a) = a := by
    ext x; simp [Equiv.finsetCongr_apply]
  rwa [hEq]

private lemma card_star_map_finsetCongr {n : ℕ} (π : Fin n ≃ Fin n)
    (X : Finset (Finset (Fin n))) (e : Fin n) :
    #{s' ∈ X.map π.finsetCongr.toEmbedding | e ∈ s'} =
      #{s ∈ X | π.symm e ∈ s} := by
  refine Finset.card_nbij' (π.symm.finsetCongr ·) (π.finsetCongr ·)
    ?_ ?_ (fun _ _ ↦ by ext x; simp [Equiv.finsetCongr_apply])
    (fun _ _ ↦ by ext x; simp [Equiv.finsetCongr_apply])
  · intro s' hs'
    obtain ⟨hs'X, hes'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hs')
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨(mem_map_finsetCongr_iff π X s').mp hs'X, ?_⟩)
    simpa [Equiv.finsetCongr_apply] using Finset.mem_map_of_mem π.symm.toEmbedding hes'
  · intro s hs
    obtain ⟨hsX, hes⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hs)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_map_of_mem π.finsetCongr.toEmbedding hsX, ?_⟩)
    have he := Finset.mem_map_of_mem π.toEmbedding hes
    simpa [Equiv.finsetCongr_apply] using he

/-- `ChvatalSATPair n` is preserved under simultaneous relabeling of `X` and `Y` by any permutation
`π : Fin n ≃ Fin n`. -/
theorem ChvatalSATPair.map {n : ℕ} {X Y : Finset (Finset (Fin n))} (π : Fin n ≃ Fin n)
    (h : ChvatalSATPair n X Y) :
    ChvatalSATPair n (X.map π.finsetCongr.toEmbedding) (Y.map π.finsetCongr.toEmbedding) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := chvatalSATPair_iff.mp h
  have hcard_symm : ∀ s : Finset (Fin n), #(π.symm.finsetCongr s) = #s := fun s ↦ by
    simp [Equiv.finsetCongr_apply]
  have hsub_symm : ∀ s t : Finset (Fin n),
      s ⊆ t ↔ π.symm.finsetCongr s ⊆ π.symm.finsetCongr t := fun s t ↦ by
    simp [Equiv.finsetCongr_apply, Finset.map_subset_map]
  have hdisj_symm : ∀ s t : Finset (Fin n),
      Disjoint s t ↔ Disjoint (π.symm.finsetCongr s) (π.symm.finsetCongr t) := fun s t ↦ by
    simp [Equiv.finsetCongr_apply]
  refine chvatalSATPair_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t hdisj ⟨hs, ht⟩
    exact hc1 _ _ ((hdisj_symm s t).mp hdisj)
      ⟨(mem_map_finsetCongr_iff π Y s).mp hs, (mem_map_finsetCongr_iff π Y t).mp ht⟩
  · intro s t hst ht
    exact (mem_map_finsetCongr_iff π X s).mpr
      (hc2 _ _ ((hsub_symm s t).mp hst) ((mem_map_finsetCongr_iff π Y t).mp ht))
  · intro e
    rw [card_star_map_finsetCongr, Finset.card_map]
    exact hc3 (π.symm e)
  · intro s hs12 hsY
    rw [← hcard_symm s] at hs12
    exact hc4 _ hs12 ((mem_map_finsetCongr_iff π Y s).mp hsY)
  · intro s hs1
    rw [← hcard_symm s] at hs1
    exact (mem_map_finsetCongr_iff π X s).mpr (hc5 _ hs1)
  · intro s hs1 hsX
    rw [← hcard_symm s] at hs1
    obtain ⟨t₀, hst₀, ht₀Y⟩ := hc6 _ hs1 ((mem_map_finsetCongr_iff π X s).mp hsX)
    refine ⟨π.finsetCongr t₀, ?_, Finset.mem_map_of_mem π.finsetCongr.toEmbedding ht₀Y⟩
    refine (hsub_symm s (π.finsetCongr t₀)).mpr ?_
    have hEq : π.symm.finsetCongr (π.finsetCongr t₀) = t₀ := by
      ext x; simp [Equiv.finsetCongr_apply]
    rwa [hEq]
  · intro s hsX
    rcases hc7 _ ((mem_map_finsetCongr_iff π X s).mp hsX) with hsY | ⟨t₀, hdisj₀, ht₀Y⟩
    · exact Or.inl ((mem_map_finsetCongr_iff π Y s).mpr hsY)
    · refine Or.inr ⟨π.finsetCongr t₀, ?_, Finset.mem_map_of_mem π.finsetCongr.toEmbedding ht₀Y⟩
      refine (hdisj_symm (π.finsetCongr t₀) s).mpr ?_
      have hEq : π.symm.finsetCongr (π.finsetCongr t₀) = t₀ := by
        ext x; simp [Equiv.finsetCongr_apply]
      rwa [hEq]

/-- **Isomorphism invariance of `chvatalSATPred`**: for every `n : ℕ`, the family predicate
`chvatalSATPred n` (`φ^{SAT}`) is invariant under `Finset.FamilyIsomorphic`. -/
theorem isIsoInvariant_chvatalSATPred (n : ℕ) : IsIsoInvariant (chvatalSATPred n) := by
  have himp : ∀ {Y₁ Y₂ : Finset (Finset (Fin n))},
      Finset.FamilyIsomorphic Y₁ Y₂ → chvatalSATPred n Y₁ → chvatalSATPred n Y₂ := by
    intro Y₁ Y₂ hIso ⟨X₁, hpair⟩
    obtain ⟨π, rfl⟩ := Finset.familyIsomorphic_iff.mp hIso
    exact ⟨X₁.map π.finsetCongr.toEmbedding, hpair.map π⟩
  exact isIsoInvariant_iff.mpr fun _ _ hIso ↦ ⟨himp hIso, himp hIso.symm⟩

end CorrectnessAndInvariance

end Papers.arxiv_2608_06432
