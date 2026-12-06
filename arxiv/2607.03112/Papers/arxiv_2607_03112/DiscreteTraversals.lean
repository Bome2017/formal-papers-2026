module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthijs Ebbens, Jie Lu, Alexander
   Munteanu, "Dimension Reduction for Curves: Simplified and Generalized", arXiv:2607.03112,
   https://arxiv.org/abs/2607.03112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort

/-!
# Discrete Traversals: Sequence-Set Equivalence (Appendix A)

This module formalizes Appendix A (Lemma 6, `main.tex:472-508`) of Ebbens,
Lu, and Munteanu (*Dimension Reduction for Curves: Simplified and Generalized*, arXiv:2607.03112):

- `literalTraversalSet_not_realized_by_seq`: counterexample (`m' = 2, m'' = 3`,
  `S = {(0, 0), (1, 0), (1, 2)}`) showing that the literal interior-only Condition 2 in
  `main.tex:246, 433, 488` omits boundary vertices `i = m'` and `j = m''`.
- `isTraversalSet_iff_exists_seq` and `traversalSeq_unique_of_toFinset_eq`: sharp repair showing
  that boundary-complete traversal sets (`IsTraversalSet`) are in bijection with valid discrete
  traversal sequences (`IsTraversalSeq`).
- `exists_sub_traversal_card_le`: every discrete traversal contains a sub-traversal of cardinality
  at most `m' + m'' - 2` (having at least one diagonal step).

## Main definitions

* `Papers.arxiv_2607_03112.IsTraversalStep`: admissible monotone step `(i, j) → (i', j')`.
* `Papers.arxiv_2607_03112.IsTraversalSeq`: sequence-based discrete traversal.
* `Papers.arxiv_2607_03112.IsLiteralTraversalSet`: literal interior-only set conditions.
* `Papers.arxiv_2607_03112.IsTraversalSet`: boundary-complete set-based discrete traversal.

## Main results

* `Papers.arxiv_2607_03112.literalTraversalSet_not_realized_by_seq`
* `Papers.arxiv_2607_03112.isTraversalSet_iff_exists_seq`
* `Papers.arxiv_2607_03112.traversalSeq_unique_of_toFinset_eq`
* `Papers.arxiv_2607_03112.exists_sub_traversal_card_le`
-/

public section

open Finset Set

namespace Papers.arxiv_2607_03112

/-! ### Part 1: Sequence vs. set definitions of discrete traversals (Appendix A) -/

/-- An admissible step in a discrete traversal: advance the first index by 1, the second by 1,
or both by 1. -/
@[nolint defsWithUnderscore]
def IsTraversalStep {m' m'' : ℕ} (p q : Fin m' × Fin m'') : Prop :=
  (q.1.1 = p.1.1 + 1 ∧ q.2 = p.2) ∨
  (q.1 = p.1 ∧ q.2.1 = p.2.1 + 1) ∨
  (q.1.1 = p.1.1 + 1 ∧ q.2.1 = p.2.1 + 1)

theorem isTraversalStep_iff {m' m'' : ℕ} {p q : Fin m' × Fin m''} :
    IsTraversalStep p q ↔
      p ≠ q ∧ p.1.1 ≤ q.1.1 ∧ q.1.1 ≤ p.1.1 + 1 ∧ p.2.1 ≤ q.2.1 ∧ q.2.1 ≤ p.2.1 + 1 := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨fun heq => by rw [heq] at h1; omega, by omega, by omega, ?_, ?_⟩
      · simp [h2]
      · simp [h2]
    · refine ⟨fun heq => by rw [heq] at h2; omega, ?_, ?_, by omega, by omega⟩
      · simp [h1]
      · simp [h1]
    · exact ⟨fun heq => by rw [heq] at h1; omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨hne, h1l, h1u, h2l, h2u⟩
    have h1 : q.1.1 = p.1.1 ∨ q.1.1 = p.1.1 + 1 := by omega
    have h2 : q.2.1 = p.2.1 ∨ q.2.1 = p.2.1 + 1 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exfalso; apply hne; exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)
    · exact Or.inr (Or.inl ⟨Fin.ext h1, h2⟩)
    · exact Or.inl ⟨h1, Fin.ext h2⟩
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- A **sequence-based discrete traversal** between curves of complexities `m'` and `m''`:
starts at `(0, 0)`, ends at `(m' - 1, m'' - 1)`, and every consecutive pair satisfies
`IsTraversalStep` (Appendix A Conditions A & B, including boundary steps). -/
@[nolint defsWithUnderscore]
def IsTraversalSeq {m' m'' : ℕ} (hm' : 0 < m') (hm'' : 0 < m'')
    (L : List (Fin m' × Fin m'')) : Prop :=
  ∃ hne : 0 < L.length,
    L[0]'hne = (⟨0, hm'⟩, ⟨0, hm''⟩) ∧
    L[L.length - 1]'(Nat.sub_lt hne one_pos) =
      (⟨m' - 1, Nat.sub_lt hm' one_pos⟩, ⟨m'' - 1, Nat.sub_lt hm'' one_pos⟩) ∧
    ∀ (k : ℕ) (hk : k + 1 < L.length),
      IsTraversalStep (L[k]'(Nat.lt_of_succ_lt hk)) (L[k + 1]'hk)

theorem isTraversalSeq_iff {m' m'' : ℕ} {hm' : 0 < m'} {hm'' : 0 < m''}
    {L : List (Fin m' × Fin m'')} :
    IsTraversalSeq hm' hm'' L ↔
      ∃ hne : 0 < L.length,
        L[0]'hne = (⟨0, hm'⟩, ⟨0, hm''⟩) ∧
        L[L.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one) =
          (⟨m' - 1, Nat.sub_lt hm' Nat.zero_lt_one⟩, ⟨m'' - 1, Nat.sub_lt hm'' Nat.zero_lt_one⟩) ∧
        ∀ (k : ℕ) (hk : k + 1 < L.length),
          IsTraversalStep (L[k]'(Nat.lt_of_succ_lt hk)) (L[k + 1]'hk) := by
  rfl

/-- The **literal set-based condition** from Section 2 (`main.tex:245-248`), Section 4.2
(`main.tex:432-435`), and Appendix A (`main.tex:487-490`), which restricts Condition 2 to
interior indices `i < m' - 1, j < m'' - 1`. -/
@[nolint defsWithUnderscore]
def IsLiteralTraversalSet {m' m'' : ℕ} (hm' : 0 < m') (hm'' : 0 < m'')
    (S : Finset (Fin m' × Fin m'')) : Prop :=
  (⟨0, hm'⟩, ⟨0, hm''⟩) ∈ S ∧
  (⟨m' - 1, Nat.sub_lt hm' one_pos⟩, ⟨m'' - 1, Nat.sub_lt hm'' one_pos⟩) ∈ S ∧
  (∀ (i : ℕ) (hi : i + 1 < m') (j : ℕ) (hj : j + 1 < m''),
    (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩) ∈ S →
    (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j + 1, hj⟩) ∈ S ∨
    (⟨i + 1, hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩) ∈ S ∨
    (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) ∈ S) ∧
  (∀ (i : ℕ) (hi : i + 1 < m') (j : ℕ) (hj : j + 1 < m''),
    (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j + 1, hj⟩) ∈ S →
    (⟨i + 1, hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩) ∉ S)

/-- The **boundary-complete set-based discrete traversal** definition: Conditions 1 and 3 from
`main.tex:487-490` together with the boundary-complete successor condition 2 requiring every
element `p ∈ S` other than `(m' - 1, m'' - 1)` to admit a valid step `q ∈ S`. -/
@[nolint defsWithUnderscore]
def IsTraversalSet {m' m'' : ℕ} (hm' : 0 < m') (hm'' : 0 < m'')
    (S : Finset (Fin m' × Fin m'')) : Prop :=
  (⟨0, hm'⟩, ⟨0, hm''⟩) ∈ S ∧
  (⟨m' - 1, Nat.sub_lt hm' one_pos⟩, ⟨m'' - 1, Nat.sub_lt hm'' one_pos⟩) ∈ S ∧
  (∀ p ∈ S, p ≠ (⟨m' - 1, Nat.sub_lt hm' one_pos⟩, ⟨m'' - 1, Nat.sub_lt hm'' one_pos⟩) →
    ∃ q ∈ S, IsTraversalStep p q) ∧
  (∀ (i : ℕ) (hi : i + 1 < m') (j : ℕ) (hj : j + 1 < m''),
    (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j + 1, hj⟩) ∈ S →
    (⟨i + 1, hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩) ∉ S)

theorem isTraversalSet_iff {m' m'' : ℕ} {hm' : 0 < m'} {hm'' : 0 < m''}
    {S : Finset (Fin m' × Fin m'')} :
    IsTraversalSet hm' hm'' S ↔
      (⟨0, hm'⟩, ⟨0, hm''⟩) ∈ S ∧
      (⟨m' - 1, Nat.sub_lt hm' Nat.zero_lt_one⟩, ⟨m'' - 1, Nat.sub_lt hm'' Nat.zero_lt_one⟩) ∈ S ∧
      (∀ p ∈ S, p ≠
        (⟨m' - 1, Nat.sub_lt hm' Nat.zero_lt_one⟩, ⟨m'' - 1, Nat.sub_lt hm'' Nat.zero_lt_one⟩) →
        ∃ q ∈ S, IsTraversalStep p q) ∧
      (∀ (i : ℕ) (hi : i + 1 < m') (j : ℕ) (hj : j + 1 < m''),
        (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j + 1, hj⟩) ∈ S →
        (⟨i + 1, hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩) ∉ S) := by
  rfl

theorem IsTraversalSet.zero_mem {m' m'' : ℕ} {hm' : 0 < m'} {hm'' : 0 < m''}
    {S : Finset (Fin m' × Fin m'')} (hS : IsTraversalSet hm' hm'' S) :
    (⟨0, hm'⟩, ⟨0, hm''⟩) ∈ S :=
  hS.1

theorem IsTraversalSet.toLiteral {m' m'' : ℕ} {hm' : 0 < m'} {hm'' : 0 < m''}
    {S : Finset (Fin m' × Fin m'')} (hS : IsTraversalSet hm' hm'' S) :
    IsLiteralTraversalSet hm' hm'' S := by
  refine ⟨hS.1, hS.2.1, fun i hi j hj hmem => ?_, hS.2.2.2⟩
  have hne : ((⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩) : Fin m' × Fin m'') ≠
      (⟨m' - 1, Nat.sub_lt hm' one_pos⟩, ⟨m'' - 1, Nat.sub_lt hm'' one_pos⟩) := by
    intro h
    have := congrArg (fun p : Fin m' × Fin m'' => p.1.1) h
    dsimp only at this
    omega
  obtain ⟨q, hqS, hstep⟩ := hS.2.2.1 _ hmem hne
  rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; left
    have : q = (⟨i + 1, hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩) := Prod.ext (Fin.ext h1) h2
    rwa [← this]
  · left
    have : q = (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j + 1, hj⟩) := Prod.ext h1 (Fin.ext h2)
    rwa [← this]
  · right; right
    have : q = (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) := Prod.ext (Fin.ext h1) (Fin.ext h2)
    rwa [← this]

/-- **Counterexample to literal Appendix A Condition 2** (`main.tex:488`): for `m' = 2, m'' = 3`,
the set `S = {(0, 0), (1, 0), (1, 2)}` satisfies `IsLiteralTraversalSet` (since `(1, 0)` lies on
the boundary `i = m' - 1` not covered by `i < m' - 1, j < m'' - 1`), yet admits no valid discrete
traversal sequence `L` with `L.toFinset = S`. -/
theorem literalTraversalSet_not_realized_by_seq :
    let S : Finset (Fin 2 × Fin 3) := {((0 : Fin 2), (0 : Fin 3)), (1, 0), (1, 2)}
    IsLiteralTraversalSet (by omega : 0 < 2) (by omega : 0 < 3) S ∧
      ∀ L : List (Fin 2 × Fin 3),
        IsTraversalSeq (by omega : 0 < 2) (by omega : 0 < 3) L → L.toFinset ≠ S := by
  dsimp only
  refine ⟨?_, ?_⟩
  · refine ⟨by simp, by simp, ?_, ?_⟩
    · intro i hi j hj hmem
      have hi0 : i = 0 := by omega
      subst hi0
      have hj_cases : j = 0 ∨ j = 1 := by omega
      rcases hj_cases with rfl | rfl
      · right; left; simp
      · simp at hmem
    · intro i hi j hj hmem
      have hi0 : i = 0 := by omega
      subst hi0
      have hj_cases : j = 0 ∨ j = 1 := by omega
      rcases hj_cases with rfl | rfl <;> simp at hmem
  · intro L hL hEq
    obtain ⟨hne, _, hlast, hstep⟩ := hL
    have hmem : ((1 : Fin 2), (0 : Fin 3)) ∈ L := by
      rw [← List.mem_toFinset, hEq]
      simp
    obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem hmem
    have hk_ne : k ≠ L.length - 1 := by
      intro heq
      have h1 : L[k]'hk = L[L.length - 1]'(Nat.sub_lt hne one_pos) := by
        congr 1
      rw [hLk, hlast] at h1
      have h2 := congrArg (fun p : Fin 2 × Fin 3 => p.2.1) h1
      simp at h2
    have hk1 : k + 1 < L.length := by omega
    have hst := hstep k hk1
    rw [hLk] at hst
    have hnext_mem : L[k + 1]'hk1 ∈ ({((0 : Fin 2), (0 : Fin 3)), (1, 0), (1, 2)} :
        Finset (Fin 2 × Fin 3)) := by
      rw [← hEq, List.mem_toFinset]
      exact List.getElem_mem hk1
    rcases hst with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
    · dsimp only at h1; have := (L[k + 1]'hk1).1.2; omega
    · have hval : L[k + 1]'hk1 = ((1 : Fin 2), (1 : Fin 3)) := Prod.ext h1 (Fin.ext h2)
      rw [hval] at hnext_mem
      simp at hnext_mem
    · dsimp only at h1; have := (L[k + 1]'hk1).1.2; omega

/-- Every sequence satisfying `IsTraversalSeq` is strictly monotone in coordinate sum and
coordinatewise non-decreasing. -/
theorem IsTraversalSeq.coord_le_of_le {m' m'' : ℕ} {hm' : 0 < m'} {hm'' : 0 < m''}
    {L : List (Fin m' × Fin m'')} (hL : IsTraversalSeq hm' hm'' L)
    {a b : ℕ} (hab : a ≤ b) (hb : b < L.length) :
    (L[a]'(Nat.lt_of_le_of_lt hab hb)).1 ≤ (L[b]'hb).1 ∧
    (L[a]'(Nat.lt_of_le_of_lt hab hb)).2 ≤ (L[b]'hb).2 := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact ⟨le_rfl, le_rfl⟩
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨le_rfl, le_rfl⟩
    · obtain ⟨h1, h2⟩ := ih (Nat.le_of_lt_succ hlt) (Nat.lt_of_succ_lt hb)
      obtain ⟨_, _, _, hstep⟩ := hL
      have hst := (isTraversalStep_iff.1 (hstep b hb))
      exact ⟨le_trans h1 hst.2.1, le_trans h2 hst.2.2.2.1⟩

theorem IsTraversalSeq.sum_lt_of_lt {m' m'' : ℕ} {hm' : 0 < m'} {hm'' : 0 < m''}
    {L : List (Fin m' × Fin m'')} (hL : IsTraversalSeq hm' hm'' L)
    {a b : ℕ} (hab : a < b) (hb : b < L.length) :
    (L[a]'(Nat.lt_trans hab hb)).1.1 + (L[a]'(Nat.lt_trans hab hb)).2.1 <
      (L[b]'hb).1.1 + (L[b]'hb).2.1 := by
  obtain ⟨_, _, _, hstep⟩ := hL
  induction b with
  | zero => omega
  | succ b ih =>
    have hst := hstep b hb
    have hinc : (L[b]'(Nat.lt_of_succ_lt hb)).1.1 + (L[b]'(Nat.lt_of_succ_lt hb)).2.1 <
        (L[b + 1]'hb).1.1 + (L[b + 1]'hb).2.1 := by
      rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        [have := congrArg Fin.val h2; have := congrArg Fin.val h1; skip] <;> omega
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
    · exact hinc
    · exact Nat.lt_trans (ih hlt (Nat.lt_of_succ_lt hb)) hinc

theorem IsTraversalSeq.nodup {m' m'' : ℕ} {hm' : 0 < m'} {hm'' : 0 < m''}
    {L : List (Fin m' × Fin m'')} (hL : IsTraversalSeq hm' hm'' L) :
    L.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨a, ha⟩ ⟨b, hb⟩ heq
  dsimp only at heq
  apply Fin.ext
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have := hL.sum_lt_of_lt hlt hb
    rw [heq] at this
    omega
  · rfl
  · have := hL.sum_lt_of_lt hgt ha
    rw [heq] at this
    omega

/-- **Downward-induction comparability lemma**: every boundary-complete discrete traversal set `S`
is totally ordered in the product order on `Fin m' × Fin m''`. -/
theorem isTraversalSet_comparable {m' m'' : ℕ} {hm' : 0 < m'} {hm'' : 0 < m''}
    {S : Finset (Fin m' × Fin m'')} (hS : IsTraversalSet hm' hm'' S) :
    ∀ p ∈ S, ∀ q ∈ S, (p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∨ (q.1 ≤ p.1 ∧ q.2 ≤ p.2) := by
  by_contra hnot
  push Not at hnot
  -- Collect all strictly incomparable pairs `(p, q)` in `S × S` with `p.1 < q.1 ∧ q.2 < p.2`.
  let bad : Finset ((Fin m' × Fin m'') × (Fin m' × Fin m'')) :=
    (S ×ˢ S).filter fun pq => pq.1.1.1 < pq.2.1.1 ∧ pq.2.2.1 < pq.1.2.1
  have hbad_ne : bad.Nonempty := by
    obtain ⟨p, hp, q, hq, h1, h2⟩ := hnot
    by_cases hlt1 : p.1.1 < q.1.1
    · have hlt2 : q.2.1 < p.2.1 := h1 (Nat.le_of_lt hlt1)
      exact ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hlt1, hlt2⟩⟩
    · have hlt1' : q.1.1 < p.1.1 := by
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hlt1) with heq | hlt
        · exfalso
          have hqlt : q.2.1 < p.2.1 := h1 (Nat.le_of_eq heq.symm)
          have hplt : p.2.1 < q.2.1 := h2 (Nat.le_of_eq heq)
          omega
        · exact hlt
      have hlt2' : p.2.1 < q.2.1 := h2 (Nat.le_of_lt hlt1')
      exact ⟨(q, p), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hq, hp⟩, hlt1', hlt2'⟩⟩
  -- Pick an incomparable pair `(p, q)` maximizing `p.1 + p.2 + q.1 + q.2`.
  let score : (Fin m' × Fin m'') × (Fin m' × Fin m'') → ℕ :=
    fun pq => pq.1.1.1 + pq.1.2.1 + pq.2.1.1 + pq.2.2.1
  obtain ⟨⟨p, q⟩, hpq_mem, hpq_max⟩ := Finset.exists_max_image bad score hbad_ne
  obtain ⟨hpq_prod, hlt1, hlt2⟩ := Finset.mem_filter.1 hpq_mem
  dsimp only at hlt1 hlt2
  obtain ⟨hpS, hqS⟩ := Finset.mem_product.1 hpq_prod
  -- Neither `p` nor `q` equals `(m' - 1, m'' - 1)`.
  have hp_ne : p ≠ (⟨m' - 1, Nat.sub_lt hm' one_pos⟩, ⟨m'' - 1, Nat.sub_lt hm'' one_pos⟩) := by
    intro heq
    have h1 := congrArg (fun r : Fin m' × Fin m'' => r.1.1) heq
    dsimp only at h1
    have := q.1.2
    omega
  have hq_ne : q ≠ (⟨m' - 1, Nat.sub_lt hm' one_pos⟩, ⟨m'' - 1, Nat.sub_lt hm'' one_pos⟩) := by
    intro heq
    have h2 := congrArg (fun r : Fin m' × Fin m'' => r.2.1) heq
    dsimp only at h2
    have := p.2.2
    omega
  obtain ⟨p', hp'S, hp_step⟩ := hS.2.2.1 p hpS hp_ne
  obtain ⟨q', hq'S, hq_step⟩ := hS.2.2.1 q hqS hq_ne
  have hp_st := isTraversalStep_iff.1 hp_step
  have hq_st := isTraversalStep_iff.1 hq_step
  have hp_inc : p.1.1 + p.2.1 < p'.1.1 + p'.2.1 := by
    rcases hp_step with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [have := congrArg Fin.val h2; have := congrArg Fin.val h1; skip] <;> omega
  have hq_inc : q.1.1 + q.2.1 < q'.1.1 + q'.2.1 := by
    rcases hq_step with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [have := congrArg Fin.val h2; have := congrArg Fin.val h1; skip] <;> omega
  -- By maximality, `(p', q) ∉ bad`, forcing `q.1.1 ≤ p'.1.1`, hence `q.1.1 = p.1.1 + 1`.
  have hq1_eq : q.1.1 = p.1.1 + 1 := by
    have hnot_bad : (p', q) ∉ bad := fun h => by
      have hle := hpq_max (p', q) h
      dsimp only [score] at hle
      omega
    have hnot_lt : ¬ (p'.1.1 < q.1.1 ∧ q.2.1 < p'.2.1) := fun h =>
      hnot_bad (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp'S, hqS⟩, h⟩)
    have : q.2.1 < p'.2.1 := by omega
    omega
  -- Symmetrically, `(p, q') ∉ bad`, forcing `p.2.1 ≤ q'.2.1`, hence `p.2.1 = q.2.1 + 1`.
  have hp2_eq : p.2.1 = q.2.1 + 1 := by
    have hnot_bad : (p, q') ∉ bad := fun h => by
      have hle := hpq_max (p, q') h
      dsimp only [score] at hle
      omega
    have hnot_lt : ¬ (p.1.1 < q'.1.1 ∧ q'.2.1 < p.2.1) := fun h =>
      hnot_bad (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hpS, hq'S⟩, h⟩)
    have : p.1.1 < q'.1.1 := by omega
    omega
  -- Hence `(p.1, q.2 + 1) = p ∈ S` and `(p.1 + 1, q.2) = q ∈ S`, contradicting Condition 3.
  have hi : p.1.1 + 1 < m' := by rw [← hq1_eq]; exact q.1.2
  have hj : q.2.1 + 1 < m'' := by rw [← hp2_eq]; exact p.2.2
  have hp_eq : p = (⟨p.1.1, Nat.lt_of_succ_lt hi⟩, ⟨q.2.1 + 1, hj⟩) :=
    Prod.ext (Fin.ext rfl) (Fin.ext hp2_eq)
  have hq_eq : q = (⟨p.1.1 + 1, hi⟩, ⟨q.2.1, Nat.lt_of_succ_lt hj⟩) :=
    Prod.ext (Fin.ext hq1_eq) (Fin.ext rfl)
  rw [hp_eq] at hpS
  rw [hq_eq] at hqS
  exact hS.2.2.2 p.1.1 hi q.2.1 hj hpS hqS

/-- **Repaired Appendix A Lemma (`app:traversal_equiv`, `main.tex:474-508`)**:
A finite set `S ⊆ Fin m' × Fin m''` satisfies the boundary-complete set conditions
`IsTraversalSet` if and only if there exists a valid discrete traversal sequence `L` with
`L.toFinset = S`. -/
theorem isTraversalSet_iff_exists_seq {m' m'' : ℕ} (hm' : 0 < m') (hm'' : 0 < m'')
    (S : Finset (Fin m' × Fin m'')) :
    IsTraversalSet hm' hm'' S ↔
      ∃ L : List (Fin m' × Fin m''), IsTraversalSeq hm' hm'' L ∧ L.toFinset = S := by
  constructor
  · intro hS
    -- Sort `S` by total order: ascending coordinate sum, breaking ties by first coordinate.
    let rel : (Fin m' × Fin m'') → (Fin m' × Fin m'') → Prop :=
      fun p q => p.1.1 + p.2.1 < q.1.1 + q.2.1 ∨ (p.1.1 + p.2.1 = q.1.1 + q.2.1 ∧ p.1.1 ≤ q.1.1)
    have : DecidableRel rel := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
    have : Std.Total rel := ⟨fun p q => by dsimp only [rel]; omega⟩
    have : IsTrans (Fin m' × Fin m'') rel := ⟨fun p q r hpq hqr => by dsimp only [rel] at *; omega⟩
    have : Std.Antisymm rel := ⟨fun p q hpq hqp => by
      dsimp only [rel] at hpq hqp
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
    let L : List (Fin m' × Fin m'') := S.sort rel
    have hcomp := isTraversalSet_comparable hS
    have hperm_mem : ∀ x, x ∈ L ↔ x ∈ S := fun x => Finset.mem_sort _
    have htoFinset : L.toFinset = S := by
      ext x; simp [hperm_mem]
    have hsorted : L.Pairwise rel := Finset.pairwise_sort S rel
    have hnodup : L.Nodup := Finset.sort_nodup _ _
    have hlen_pos : 0 < L.length := by
      have h0 : (⟨0, hm'⟩, ⟨0, hm''⟩) ∈ L := (hperm_mem _).2 hS.1
      exact List.length_pos_of_mem h0
    have hord : ∀ (a b : ℕ) (hab : a < b) (hb : b < L.length),
        (L[a]'(Nat.lt_trans hab hb)).1.1 ≤ (L[b]'hb).1.1 ∧
        (L[a]'(Nat.lt_trans hab hb)).2.1 ≤ (L[b]'hb).2.1 ∧
        (L[a]'(Nat.lt_trans hab hb)).1.1 + (L[a]'(Nat.lt_trans hab hb)).2.1 <
          (L[b]'hb).1.1 + (L[b]'hb).2.1 := by
      intro a b hab hb
      have hpa : L[a]'(Nat.lt_trans hab hb) ∈ S := (hperm_mem _).1 (List.getElem_mem _)
      have hpb : L[b]'hb ∈ S := (hperm_mem _).1 (List.getElem_mem _)
      have hrel := (List.pairwise_iff_getElem.1 hsorted) a b (Nat.lt_trans hab hb) hb hab
      have hle : (L[a]'(Nat.lt_trans hab hb)).1.1 + (L[a]'(Nat.lt_trans hab hb)).2.1 ≤
          (L[b]'hb).1.1 + (L[b]'hb).2.1 := by
        dsimp only [rel] at hrel; omega
      have hne : L[a]'(Nat.lt_trans hab hb) ≠ L[b]'hb := by
        intro heq
        have hinj := (List.nodup_iff_injective_getElem.1 hnodup)
          (a₁ := ⟨a, Nat.lt_trans hab hb⟩) (a₂ := ⟨b, hb⟩) heq
        have hval : a = b := by simpa using congrArg Fin.val hinj
        omega
      rcases hcomp _ hpa _ hpb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨h1, h2, ?_⟩
        by_contra hge
        have heq1 : (L[a]'(Nat.lt_trans hab hb)).1.1 = (L[b]'hb).1.1 := by omega
        have heq2 : (L[a]'(Nat.lt_trans hab hb)).2.1 = (L[b]'hb).2.1 := by omega
        exact hne (Prod.ext (Fin.ext heq1) (Fin.ext heq2))
      · exfalso
        have heq1 : (L[a]'(Nat.lt_trans hab hb)).1.1 = (L[b]'hb).1.1 := by omega
        have heq2 : (L[a]'(Nat.lt_trans hab hb)).2.1 = (L[b]'hb).2.1 := by omega
        exact hne (Prod.ext (Fin.ext heq1) (Fin.ext heq2))
    refine ⟨L, ⟨hlen_pos, ?_, ?_, ?_⟩, htoFinset⟩
    · -- First element is `(0, 0)`.
      obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem ((hperm_mem _).2 hS.1)
      rcases eq_or_ne k 0 with rfl | hk0
      · exact hLk
      · exfalso
        have hlt := (hord 0 k (Nat.pos_of_ne_zero hk0) hk).2.2
        rw [hLk] at hlt
        dsimp only at hlt
        omega
    · -- Last element is `(m' - 1, m'' - 1)`.
      obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem ((hperm_mem _).2 hS.2.1)
      rcases eq_or_ne k (L.length - 1) with rfl | hkne
      · exact hLk
      · exfalso
        have hlt := (hord k (L.length - 1) (by omega) (Nat.sub_lt hlen_pos one_pos)).2.2
        rw [hLk] at hlt
        dsimp only at hlt
        have h1 := (L[L.length - 1]'(Nat.sub_lt hlen_pos one_pos)).1.2
        have h2 := (L[L.length - 1]'(Nat.sub_lt hlen_pos one_pos)).2.2
        omega
    · -- Every consecutive pair `L[k], L[k + 1]` satisfies `IsTraversalStep`.
      intro k hk
      have hpkS : L[k]'(Nat.lt_of_succ_lt hk) ∈ S := (hperm_mem _).1 (List.getElem_mem _)
      have hne_last : L[k]'(Nat.lt_of_succ_lt hk) ≠
          (⟨m' - 1, Nat.sub_lt hm' one_pos⟩, ⟨m'' - 1, Nat.sub_lt hm'' one_pos⟩) := by
        intro heq
        have hlt := (hord k (k + 1) (Nat.lt_succ_self k) hk).2.2
        rw [heq] at hlt
        dsimp only at hlt
        have h1 := (L[k + 1]'hk).1.2
        have h2 := (L[k + 1]'hk).2.2
        omega
      obtain ⟨q, hqS, hstep⟩ := hS.2.2.1 _ hpkS hne_last
      obtain ⟨r, hr, hLr⟩ := List.getElem_of_mem ((hperm_mem q).2 hqS)
      have hst := isTraversalStep_iff.1 hstep
      have hkr : k < r := by
        by_contra hle
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
        · exact hst.1 hLr
        · have hlt_sum := (hord r k hlt (Nat.lt_of_succ_lt hk)).2.2
          rw [hLr] at hlt_sum
          omega
      have h12 := hord k (k + 1) (Nat.lt_succ_self k) hk
      have hq_ge : (L[k + 1]'hk).1.1 ≤ q.1.1 ∧ (L[k + 1]'hk).2.1 ≤ q.2.1 := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkr) with rfl | hlt
        · rw [hLr]; exact ⟨le_rfl, le_rfl⟩
        · have h := hord (k + 1) r hlt hr
          rw [hLr] at h
          exact ⟨h.1, h.2.1⟩
      rw [isTraversalStep_iff]
      refine ⟨fun heq => by rw [heq] at h12; omega, h12.1, le_trans hq_ge.1 hst.2.2.1,
        h12.2.1, le_trans hq_ge.2 hst.2.2.2.2⟩
  · -- Converse: `L.toFinset` satisfies `IsTraversalSet`.
    rintro ⟨L, hL, rfl⟩
    have ⟨hne, hfirst, hlast, hstep⟩ := hL
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.mem_toFinset, ← hfirst]; exact List.getElem_mem hne
    · rw [List.mem_toFinset, ← hlast]; exact List.getElem_mem (Nat.sub_lt hne one_pos)
    · intro p hp hne_last
      rw [List.mem_toFinset] at hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      have hk_ne : k ≠ L.length - 1 := by
        intro heq
        apply hne_last
        have : L[k]'hk = L[L.length - 1]'(Nat.sub_lt hne one_pos) := by congr 1
        rw [this, hlast]
      have hk1 : k + 1 < L.length := by omega
      exact ⟨L[k + 1]'hk1, List.mem_toFinset.2 (List.getElem_mem hk1), hstep k hk1⟩
    · intro i hi j hj hp hq
      rw [List.mem_toFinset] at hp hq
      obtain ⟨a, ha, hLa⟩ := List.getElem_of_mem hp
      obtain ⟨b, hb, hLb⟩ := List.getElem_of_mem hq
      rcases le_total a b with hab | hba
      · have h := hL.coord_le_of_le hab hb
        rw [hLa, hLb] at h
        have : j + 1 ≤ j := h.2
        omega
      · have h := hL.coord_le_of_le hba ha
        rw [hLa, hLb] at h
        have : i + 1 ≤ i := h.1
        omega

/-- Uniqueness of the traversal sequence realizing a given traversal set `S`. -/
theorem traversalSeq_unique_of_toFinset_eq {m' m'' : ℕ} {hm' : 0 < m'} {hm'' : 0 < m''}
    {L₁ L₂ : List (Fin m' × Fin m'')}
    (h₁ : IsTraversalSeq hm' hm'' L₁) (h₂ : IsTraversalSeq hm' hm'' L₂)
    (heq : L₁.toFinset = L₂.toFinset) : L₁ = L₂ := by
  have hlen : L₁.length = L₂.length := by
    have c1 := List.toFinset_card_of_nodup h₁.nodup
    have c2 := List.toFinset_card_of_nodup h₂.nodup
    rw [← c1, ← c2, heq]
  refine List.ext_getElem hlen fun k hk₁ hk₂ => ?_
  -- Count elements of `S` strictly smaller in coordinate sum than `L₁[k]` vs `L₂[k]`.
  have hrank : ∀ (L : List (Fin m' × Fin m'')) (hL : IsTraversalSeq hm' hm'' L)
      (r : ℕ) (hr : r < L.length),
      (L.toFinset.filter fun p => p.1.1 + p.2.1 < (L[r]'hr).1.1 + (L[r]'hr).2.1).card = r := by
    intro L hL r hr
    let f : Fin r → Fin m' × Fin m'' := fun x => L[x.1]'(Nat.lt_trans x.2 hr)
    have hfinj : Function.Injective f := fun x y hxy => by
      have := (List.nodup_iff_injective_getElem.1 hL.nodup)
        (a₁ := ⟨x.1, Nat.lt_trans x.2 hr⟩) (a₂ := ⟨y.1, Nat.lt_trans y.2 hr⟩) hxy
      exact Fin.ext (by simpa using congrArg Fin.val this)
    have himg : Finset.univ.image f =
        L.toFinset.filter fun p => p.1.1 + p.2.1 < (L[r]'hr).1.1 + (L[r]'hr).2.1 := by
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨List.getElem_mem _, hL.sum_lt_of_lt x.2 hr⟩
      · rintro ⟨hpL, hlt⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpL
        have hjr : j < r := by
          by_contra hge
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hgt
          · omega
          · have := hL.sum_lt_of_lt hgt hj; omega
        exact ⟨⟨j, hjr⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hsum_eq : (L₁[k]'hk₁).1.1 + (L₁[k]'hk₁).2.1 = (L₂[k]'hk₂).1.1 + (L₂[k]'hk₂).2.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : (L₁.toFinset.filter fun p => p.1.1 + p.2.1 < (L₁[k]'hk₁).1.1 + (L₁[k]'hk₁).2.1) ⊂
          (L₂.toFinset.filter fun p => p.1.1 + p.2.1 < (L₂[k]'hk₂).1.1 + (L₂[k]'hk₂).2.1) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp => ?_, fun hEq => ?_⟩
        · simp only [Finset.mem_filter, ← heq] at hp ⊢
          exact ⟨hp.1, Nat.lt_trans hp.2 hlt⟩
        · have hmem : L₁[k]'hk₁ ∈ L₂.toFinset.filter
              (fun p => p.1.1 + p.2.1 < (L₂[k]'hk₂).1.1 + (L₂[k]'hk₂).2.1) := by
            rw [← heq, Finset.mem_filter]
            exact ⟨List.mem_toFinset.2 (List.getElem_mem hk₁), hlt⟩
          rw [← hEq, Finset.mem_filter] at hmem
          omega
      have hcard := Finset.card_lt_card hsub
      rw [hrank L₁ h₁ k hk₁, hrank L₂ h₂ k hk₂] at hcard
      omega
    · have hsub : (L₂.toFinset.filter fun p => p.1.1 + p.2.1 < (L₂[k]'hk₂).1.1 + (L₂[k]'hk₂).2.1) ⊂
          (L₁.toFinset.filter fun p => p.1.1 + p.2.1 < (L₁[k]'hk₁).1.1 + (L₁[k]'hk₁).2.1) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp => ?_, fun hEq => ?_⟩
        · simp only [Finset.mem_filter, heq] at hp ⊢
          exact ⟨hp.1, Nat.lt_trans hp.2 hgt⟩
        · have hmem : L₂[k]'hk₂ ∈ L₁.toFinset.filter
              (fun p => p.1.1 + p.2.1 < (L₁[k]'hk₁).1.1 + (L₁[k]'hk₁).2.1) := by
            rw [heq, Finset.mem_filter]
            exact ⟨List.mem_toFinset.2 (List.getElem_mem hk₂), hgt⟩
          rw [← hEq, Finset.mem_filter] at hmem
          omega
      have hcard := Finset.card_lt_card hsub
      rw [hrank L₁ h₁ k hk₁, hrank L₂ h₂ k hk₂] at hcard
      omega
  have hmem₂ : L₂[k]'hk₂ ∈ L₁ := by
    rw [← List.mem_toFinset, heq, List.mem_toFinset]
    exact List.getElem_mem hk₂
  obtain ⟨r, hr, hLr⟩ := List.getElem_of_mem hmem₂
  have hkr : r = k := by
    rcases lt_trichotomy r k with hlt | rfl | hgt
    · have := h₁.sum_lt_of_lt hlt hk₁; rw [hLr, hsum_eq] at this; omega
    · rfl
    · have := h₁.sum_lt_of_lt hgt hr; rw [hLr, hsum_eq] at this; omega
  subst hkr
  exact hLr

/-- A traversal sequence `L` has length at most `m' + m'' - 2` if and only if it contains at
least one diagonal step `(i, j) → (i + 1, j + 1)`. -/
theorem IsTraversalSeq.length_le_iff_exists_diag {m' m'' : ℕ} {hm' : 0 < m'} {hm'' : 0 < m''}
    {L : List (Fin m' × Fin m'')} (hL : IsTraversalSeq hm' hm'' L) :
    L.length ≤ m' + m'' - 2 ↔
      ∃ (k : ℕ) (hk : k + 1 < L.length),
        (L[k + 1]'hk).1.1 = (L[k]'(Nat.lt_of_succ_lt hk)).1.1 + 1 ∧
        (L[k + 1]'hk).2.1 = (L[k]'(Nat.lt_of_succ_lt hk)).2.1 + 1 := by
  obtain ⟨hne, hfirst, hlast, hstep⟩ := hL
  -- Track coordinate sum `s(r) = L[r].1 + L[r].2`.
  have hbound : ∀ r (hr : r < L.length),
      r ≤ (L[r]'hr).1.1 + (L[r]'hr).2.1 := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      have h1 := ih (Nat.lt_of_succ_lt hr)
      have hst := hstep r hr
      rcases hst with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
        [have := congrArg Fin.val b; have := congrArg Fin.val a; skip] <;> omega
  constructor
  · intro hlen
    by_contra hno
    push Not at hno
    have hexact : ∀ r (hr : r < L.length),
        (L[r]'hr).1.1 + (L[r]'hr).2.1 = r := by
      intro r hr
      induction r with
      | zero => rw [hfirst]; simp
      | succ r ih =>
        have hprev := ih (Nat.lt_of_succ_lt hr)
        have hst := hstep r hr
        rcases hst with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · have := congrArg Fin.val b; omega
        · have := congrArg Fin.val a; omega
        · exfalso; exact hno r hr a b
    have hlast_sum := hexact (L.length - 1) (Nat.sub_lt hne one_pos)
    rw [hlast] at hlast_sum
    dsimp only at hlast_sum
    omega
  · rintro ⟨k, hk, h1, h2⟩
    have hge_after : ∀ r (hr : r < L.length), k + 1 ≤ r →
        r + 1 ≤ (L[r]'hr).1.1 + (L[r]'hr).2.1 := by
      intro r hr hkr
      induction r with
      | zero => omega
      | succ r ih =>
        rcases eq_or_lt_of_le hkr with heq | hlt
        · have heq' : r = k := by omega
          subst heq'
          have hbk := hbound r (Nat.lt_of_succ_lt hr)
          omega
        · have hprev := ih (Nat.lt_of_succ_lt hr) (by omega)
          have hst := hstep r hr
          rcases hst with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
            [have := congrArg Fin.val b; have := congrArg Fin.val a; skip] <;> omega
    have hlast_ge := hge_after (L.length - 1) (Nat.sub_lt hne one_pos) (by omega)
    rw [hlast] at hlast_ge
    dsimp only at hlast_ge
    omega


/-- Every discrete traversal `T` between curves with `m', m'' ≥ 2` vertices contains a sub-traversal
`T' ⊆ T` with `T'.card ≤ m' + m'' - 2` (obtained by shortcutting a corner into a diagonal step
whenever `T` is diagonal-free). -/
theorem exists_sub_traversal_card_le {m' m'' : ℕ} (hm' : 2 ≤ m') (hm'' : 2 ≤ m'')
    {T : Finset (Fin m' × Fin m'')}
    (hT : IsTraversalSet (by omega : 0 < m') (by omega : 0 < m'') T) :
    ∃ T' : Finset (Fin m' × Fin m''),
      T' ⊆ T ∧ IsTraversalSet (by omega : 0 < m') (by omega : 0 < m'') T' ∧
      T'.card ≤ m' + m'' - 2 := by
  by_cases hcard : T.card ≤ m' + m'' - 2
  · exact ⟨T, subset_rfl, hT, hcard⟩
  · -- `T` has no diagonal step; find a corner `L[k] → L[k+1] → L[k+2]` where direction changes.
    obtain ⟨L, hL, hLT⟩ :=
      (isTraversalSet_iff_exists_seq (by omega : 0 < m') (by omega : 0 < m'') T).1 hT
    have ⟨hne, hfirst, hlast, hstep⟩ := hL
    have hnodup := hL.nodup
    have hlen : L.length = m' + m'' - 1 := by
      have hc := List.toFinset_card_of_nodup hnodup
      rw [hLT] at hc
      have hupper : L.length ≤ m' + m'' - 1 := by
        have hbound : ∀ r (hr : r < L.length), r ≤ (L[r]'hr).1.1 + (L[r]'hr).2.1 := by
          intro r hr
          induction r with
          | zero => omega
          | succ r ih =>
            have h1 := ih (Nat.lt_of_succ_lt hr)
            rcases hstep r hr with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
              [have := congrArg Fin.val b; have := congrArg Fin.val a; skip] <;> omega
        have hl := hbound (L.length - 1) (Nat.sub_lt hne one_pos)
        rw [hlast] at hl
        dsimp only at hl
        omega
      omega
    -- No step is diagonal, so every step is either horizontal or vertical.
    have hno_diag : ∀ (k : ℕ) (hk : k + 1 < L.length),
        ¬ ((L[k + 1]'hk).1.1 = (L[k]'(Nat.lt_of_succ_lt hk)).1.1 + 1 ∧
           (L[k + 1]'hk).2.1 = (L[k]'(Nat.lt_of_succ_lt hk)).2.1 + 1) := by
      intro k hk hd
      have := hL.length_le_iff_exists_diag.2 ⟨k, hk, hd.1, hd.2⟩
      omega
    -- Both a horizontal step and a vertical step must occur since `m' ≥ 2` and `m'' ≥ 2`.
    have hexists_corner : ∃ (k : ℕ) (hk2 : k + 2 < L.length),
        (L[k + 2]'hk2).1.1 = (L[k]'(by omega)).1.1 + 1 ∧
        (L[k + 2]'hk2).2.1 = (L[k]'(by omega)).2.1 + 1 := by
      by_contra hno
      push Not at hno
      have hlen2 : 1 < L.length := by omega
      rcases hstep 0 hlen2 with ⟨h10, h20⟩ | ⟨h10, h20⟩ | ⟨h10, h20⟩
      · -- Step 0 is horizontal: every step must be horizontal, so `L[r].2 = 0`.
        have hall : ∀ r (hr : r < L.length), (L[r]'hr).2.1 = 0 := by
          intro r
          induction r using Nat.strong_induction_on with
          | ind r ih =>
            intro hr
            rcases r with _ | r
            · rw [hfirst]
            · rcases r with _ | r
              · have := congrArg Fin.val h20; rw [hfirst] at this; exact this
              · have hprev := ih (r + 1) (Nat.lt_succ_self _) (Nat.lt_of_succ_lt hr)
                have hprev2 := ih r (by omega) (by omega)
                have hst_prev := hstep r (Nat.lt_of_succ_lt hr)
                have hst_cur := hstep (r + 1) hr
                rcases hst_cur with ⟨_, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
                · have := congrArg Fin.val hb; omega
                · exfalso
                  have hp_h : (L[r + 1]'(Nat.lt_of_succ_lt hr)).1.1 =
                      (L[r]'(by omega)).1.1 + 1 := by
                    rcases hst_prev with ⟨a, _⟩ | ⟨_, b⟩ | ⟨a, _⟩
                    · exact a
                    · omega
                    · exact a
                  have h1 := congrArg Fin.val ha
                  have hc1 : (L[r + 2]'hr).1.1 = (L[r]'(by omega)).1.1 + 1 := h1.trans hp_h
                  have hc2 : (L[r + 2]'hr).2.1 = (L[r]'(by omega)).2.1 + 1 := by
                    calc (L[r + 2]'hr).2.1 = (L[r + 1]'(Nat.lt_of_succ_lt hr)).2.1 + 1 := hb
                      _ = (L[r]'(by omega)).2.1 + 1 := by rw [hprev, hprev2]
                  exact hno r hr hc1 hc2
                · exact (hno_diag (r + 1) hr ⟨ha, hb⟩).elim
        have hlast0 := hall (L.length - 1) (Nat.sub_lt hne one_pos)
        rw [hlast] at hlast0
        dsimp only at hlast0
        omega
      · -- Step 0 is vertical: every step must be vertical, so `L[r].1 = 0`.
        have hall : ∀ r (hr : r < L.length), (L[r]'hr).1.1 = 0 := by
          intro r
          induction r using Nat.strong_induction_on with
          | ind r ih =>
            intro hr
            rcases r with _ | r
            · rw [hfirst]
            · rcases r with _ | r
              · have := congrArg Fin.val h10; rw [hfirst] at this; exact this
              · have hprev := ih (r + 1) (Nat.lt_succ_self _) (Nat.lt_of_succ_lt hr)
                have hprev2 := ih r (by omega) (by omega)
                have hst_prev := hstep r (Nat.lt_of_succ_lt hr)
                have hst_cur := hstep (r + 1) hr
                rcases hst_cur with ⟨ha, hb⟩ | ⟨ha, _⟩ | ⟨ha, hb⟩
                · exfalso
                  have hp_v : (L[r + 1]'(Nat.lt_of_succ_lt hr)).2.1 =
                      (L[r]'(by omega)).2.1 + 1 := by
                    rcases hst_prev with ⟨a, _⟩ | ⟨_, b⟩ | ⟨_, b⟩
                    · omega
                    · exact b
                    · exact b
                  have h2 := congrArg Fin.val hb
                  have hc1 : (L[r + 2]'hr).1.1 = (L[r]'(by omega)).1.1 + 1 := by
                    calc (L[r + 2]'hr).1.1 = (L[r + 1]'(Nat.lt_of_succ_lt hr)).1.1 + 1 := ha
                      _ = (L[r]'(by omega)).1.1 + 1 := by rw [hprev, hprev2]
                  have hc2 : (L[r + 2]'hr).2.1 = (L[r]'(by omega)).2.1 + 1 := h2.trans hp_v
                  exact hno r hr hc1 hc2
                · have := congrArg Fin.val ha; omega
                · exact (hno_diag (r + 1) hr ⟨ha, hb⟩).elim
        have hlast0 := hall (L.length - 1) (Nat.sub_lt hne one_pos)
        rw [hlast] at hlast0
        dsimp only at hlast0
        omega
      · exact (hno_diag 0 hlen2 ⟨h10, h20⟩).elim
    obtain ⟨k, hk2, hdiag1, hdiag2⟩ := hexists_corner
    -- Delete `L[k + 1]` from `L`!
    have hlen' : (L.eraseIdx (k + 1)).length = L.length - 1 :=
      List.length_eraseIdx_of_lt (by omega)
    have hL'seq : IsTraversalSeq (by omega : 0 < m') (by omega : 0 < m'')
        (L.eraseIdx (k + 1)) := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · have h0 : (L.eraseIdx (k + 1))[0]'(by omega) = L[0]'hne :=
          List.getElem_eraseIdx_of_lt (by omega) (Nat.succ_pos k)
        rw [h0, hfirst]
      · have hlast' : (L.eraseIdx (k + 1))[(L.eraseIdx (k + 1)).length - 1]'(by omega) =
            L[L.length - 1]'(Nat.sub_lt hne one_pos) := by
          have h := List.getElem_eraseIdx_of_ge (l := L) (i := k + 1)
            (j := (L.eraseIdx (k + 1)).length - 1) (by omega) (by omega)
          have heq : ((L.eraseIdx (k + 1)).length - 1) + 1 = L.length - 1 := by omega
          calc (L.eraseIdx (k + 1))[(L.eraseIdx (k + 1)).length - 1]'(by omega)
              = L[((L.eraseIdx (k + 1)).length - 1) + 1]'(by omega) := h
            _ = L[L.length - 1]'(Nat.sub_lt hne one_pos) := by congr 1
        rw [hlast', hlast]
      · intro r hr
        by_cases hrk : r < k
        · have h1 := List.getElem_eraseIdx_of_lt (l := L) (i := k + 1) (j := r)
            (by omega) (by omega)
          have h2 := List.getElem_eraseIdx_of_lt (l := L) (i := k + 1) (j := r + 1)
            (by omega) (by omega)
          rw [h1, h2]
          exact hstep r (by omega)
        · by_cases hreq : r = k
          · subst hreq
            have h1 := List.getElem_eraseIdx_of_lt (l := L) (i := r + 1) (j := r)
              (by omega) (Nat.lt_succ_self r)
            have h2 := List.getElem_eraseIdx_of_ge (l := L) (i := r + 1) (j := r + 1)
              (by omega) le_rfl
            rw [h1, h2]
            exact Or.inr (Or.inr ⟨hdiag1, hdiag2⟩)
          · have h1 := List.getElem_eraseIdx_of_ge (l := L) (i := k + 1) (j := r)
              (by omega) (by omega)
            have h2 := List.getElem_eraseIdx_of_ge (l := L) (i := k + 1) (j := r + 1)
              (by omega) (by omega)
            rw [h1, h2]
            exact hstep (r + 1) (by omega)
    refine ⟨(L.eraseIdx (k + 1)).toFinset, ?_,
      (isTraversalSet_iff_exists_seq _ _ _).2 ⟨L.eraseIdx (k + 1), hL'seq, rfl⟩, ?_⟩
    · intro x hx
      rw [← hLT, List.mem_toFinset]
      exact List.mem_of_mem_eraseIdx (List.mem_toFinset.1 hx)
    · have hc' := List.toFinset_card_of_nodup hL'seq.nodup
      omega


end Papers.arxiv_2607_03112
