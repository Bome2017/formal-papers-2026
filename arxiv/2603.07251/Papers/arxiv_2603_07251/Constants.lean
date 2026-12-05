module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Paul, Shameek Paul, "$\{\pm
   1\}$-weighted zero-sum constants", arXiv:2603.07251 (v1), https://arxiv.org/abs/2603.07251.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.GaoConstant
public import PaperLib.GroupTheory.FiniteAbelian.Davenport
public import Papers.arxiv_2603_07251.Transfer

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Doubly-Weighted and Fixed-Length Zero-Sum Constants

This module formalizes in Lean under standard Lean axioms the definitions, specializations,
threshold characterizations, unweighted bridges, and general inequalities for the zero-sum constants
$D_{A,B}(M)$, $C_{A,B}(M)$, $E_{A,B}(M)$, and $E_A(M)$ from Section 1 of Krishnendu Paul and
Shameek Paul, *$\{\pm 1\}$-weighted zero-sum constants* (`arXiv:2603.07251v1`).

## Main declarations

- **Constant definitions**: `doublyWeightedDavenport`, `doublyWeightedConsecZeroSum`,
  `doublyWeightedZeroSumConstE`, and `weightedZeroSumConstE`.
- **$B = \{0\}$ and $A = \{1\}$ bridges**: `doublyWeightedDavenport_singleton_zero`,
  `doublyWeightedConsecZeroSum_singleton_zero`, `doublyWeightedZeroSumConstE_singleton_zero`,
  `weightedDavenport_int_one_eq_davenportConstant`, `weightedZeroSumConstE_int_one_eq_gaoConstant`,
  `weightedDavenport_one_eq_int_one`, `weightedConsecZeroSum_one_eq_int_one`, and
  `weightedZeroSumConstE_one_eq_int_one`.
- **Linear-equivalence congruence & threshold APIs**:
  `doublyWeightedDavenport_congr_linearEquiv`, `doublyWeightedConsecZeroSum_congr_linearEquiv`,
  `doublyWeightedZeroSumConstE_congr_linearEquiv`, `weightedZeroSumConstE_congr_linearEquiv`,
  `doublyWeightedDavenport_le_iff_of_pos`, `doublyWeightedConsecZeroSum_le_iff_of_pos`,
  `doublyWeightedZeroSumConstE_le_iff_of_pos`, `weightedZeroSumConstE_le_iff`,
  `lt_weightedZeroSumConstE_iff`, and `weightedZeroSumConstE_eq_iff`.
- **General inequalities & finiteness**:
  `doublyWeightedDavenport_le_doublyWeightedConsecZeroSum_of_pos`,
  `doublyWeightedDavenport_le_doublyWeightedZeroSumConstE_of_pos`,
  `weightedZeroSumConstE_le_doublyWeightedZeroSumConstE_of_pos`,
  `weightedZeroSumConstE_pos`, `weightedZeroSumConstE_le_card_mul_pred_add_one`,
  `card_sub_one_add_weightedDavenport_le_weightedZeroSumConstE`, and
  `doublyWeightedDavenport_pmOne_one_pos_and_le_card_add_one`.

## Source correspondence

Corresponds to Section 1 (, lines 59–66) and the general inequality
$|M| - 1 + D_A(M) \le E_A(M)$ used in Corollary 3.7 (, line 179) of
`Plus_minus_1.tex` (`arXiv:2603.07251v1`).

## Formalization Notes

In `arXiv:2603.07251v1`, Section 1 (lines 57–60) defines $D_{A,B}(M)$, $C_{A,B}(M)$, and
$E_{A,B}(M)$ as the smallest positive integer $k$ with the respective subsequence property over an
arbitrary ring $R$. In Lean, `sInf` on `ℕ` defaults to `0` when the defining set is empty (which
occurs in characteristic zero for $A = B = \{1\}$; see `LowerBounds.lean`), so threshold lemmas
carry an explicit positivity hypothesis `0 < ...` (or `0 < ringChar R`).
-/

public section

open scoped BigOperators List

namespace Papers.arxiv_2603_07251

section Defs

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- The doubly-weighted Davenport constant $D_{A,B}(M)$: the smallest positive integer $k$ such
that every sequence of length $k$ in $M$ has an $(A, B)$-weighted zero-sum subsequence. -/
noncomputable def doublyWeightedDavenport (A B : Set R) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → HasDoublyWeightedZeroSumSubseq A B S}

/-- The doubly-weighted consecutive zero-sum constant $C_{A,B}(M)$: the smallest positive integer
$k$ such that every sequence of length $k$ in $M$ has a consecutive $(A, B)$-weighted zero-sum
subsequence. -/
noncomputable def doublyWeightedConsecZeroSum (A B : Set R) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → HasDoublyWeightedConsecZeroSum A B S}

/-- The doubly-weighted zero-sum constant $E_{A,B}(M)$: the smallest positive integer $k$ such that
every sequence of length $k$ in $M$ has an $(A, B)$-weighted zero-sum subsequence of length
$|M|$. -/
noncomputable def doublyWeightedZeroSumConstE (A B : Set R) : ℕ :=
  sInf {k : ℕ | 0 < k ∧
    ∀ S : List M, S.length = k → HasDoublyWeightedZeroSumSubseqOfLength A B (Nat.card M) S}

/-- The $A$-weighted zero-sum constant $E_A(M)$: the smallest positive integer $k$ such that every
sequence of length $k$ in $M$ has an $A$-weighted zero-sum subsequence of length $|M|$. -/
noncomputable def weightedZeroSumConstE (A : Set R) : ℕ :=
  sInf {k : ℕ | 0 < k ∧
    ∀ S : List M, S.length = k → HasWeightedZeroSumSubseqOfLength A (Nat.card M) S}

theorem doublyWeightedDavenport_def (A B : Set R) :
    doublyWeightedDavenport R M A B =
      sInf {k : ℕ | 0 < k ∧
        ∀ S : List M, S.length = k → HasDoublyWeightedZeroSumSubseq A B S} := by rfl

theorem doublyWeightedConsecZeroSum_def (A B : Set R) :
    doublyWeightedConsecZeroSum R M A B =
      sInf {k : ℕ | 0 < k ∧
        ∀ S : List M, S.length = k → HasDoublyWeightedConsecZeroSum A B S} := by rfl

theorem doublyWeightedZeroSumConstE_def (A B : Set R) :
    doublyWeightedZeroSumConstE R M A B =
      sInf {k : ℕ | 0 < k ∧
        ∀ S : List M, S.length = k →
          HasDoublyWeightedZeroSumSubseqOfLength A B (Nat.card M) S} := by rfl

theorem weightedZeroSumConstE_def (A : Set R) :
    weightedZeroSumConstE R M A =
      sInf {k : ℕ | 0 < k ∧
        ∀ S : List M, S.length = k →
          HasWeightedZeroSumSubseqOfLength A (Nat.card M) S} := by rfl

/-- Specializing $B = \{0\}$ in $D_{A,B}(M)$ recovers `Module.weightedDavenport`. -/
@[simp]
theorem doublyWeightedDavenport_singleton_zero (A : Set R) :
    doublyWeightedDavenport R M A ({0} : Set R) = Module.weightedDavenport R M A := by
  simp only [doublyWeightedDavenport_def, Module.weightedDavenport_def,
    hasDoublyWeightedZeroSumSubseq_singleton_zero_right]

/-- Specializing $B = \{0\}$ in $C_{A,B}(M)$ recovers `Module.weightedConsecZeroSum`. -/
@[simp]
theorem doublyWeightedConsecZeroSum_singleton_zero (A : Set R) :
    doublyWeightedConsecZeroSum R M A ({0} : Set R) = Module.weightedConsecZeroSum R M A := by
  simp only [doublyWeightedConsecZeroSum_def, Module.weightedConsecZeroSum_def,
    hasDoublyWeightedConsecZeroSum_singleton_zero_right]

/-- Specializing $B = \{0\}$ in $E_{A,B}(M)$ recovers `weightedZeroSumConstE`. -/
@[simp]
theorem doublyWeightedZeroSumConstE_singleton_zero (A : Set R) :
    doublyWeightedZeroSumConstE R M A ({0} : Set R) = weightedZeroSumConstE R M A := by
  simp only [doublyWeightedZeroSumConstE_def, weightedZeroSumConstE_def,
    hasDoublyWeightedZeroSumSubseqOfLength_singleton_zero_right]

end Defs

section SeqThresholdHelpers

private lemma seqThreshold_congr {α β : Type*} {P : List α → Prop} {Q : List β → Prop}
    (f : α → β) (g : β → α) (hf : ∀ S, P (S.map g) → Q S) (hg : ∀ S, Q (S.map f) → P S) :
    sInf {k : ℕ | 0 < k ∧ ∀ S : List α, S.length = k → P S} =
      sInf {k : ℕ | 0 < k ∧ ∀ S : List β, S.length = k → Q S} := by
  congr 1; ext k; refine and_congr_right fun _ ↦
    ⟨fun h S hS ↦ hf S (h (S.map g) (by simpa using hS)),
     fun h S hS ↦ hg S (h (S.map f) (by simpa using hS))⟩

private lemma seqThreshold_pos_and_le {α : Type*} {P : List α → Prop} {k : ℕ} (hk : 0 < k)
    (hall : ∀ S : List α, S.length = k → P S) :
    0 < sInf {m : ℕ | 0 < m ∧ ∀ S : List α, S.length = m → P S} ∧
      sInf {m : ℕ | 0 < m ∧ ∀ S : List α, S.length = m → P S} ≤ k := by
  have hne : {m : ℕ | 0 < m ∧ ∀ S : List α, S.length = m → P S}.Nonempty := ⟨k, hk, hall⟩
  exact ⟨(Nat.sInf_mem hne).1, Nat.sInf_le ⟨hk, hall⟩⟩

private lemma seqThreshold_of_le {α : Type*} {P : List α → Prop}
    (htake : ∀ (S : List α) (m : ℕ), P (S.take m) → P S)
    (hpos : 0 < sInf {m : ℕ | 0 < m ∧ ∀ S : List α, S.length = m → P S}) {S : List α}
    (hle : sInf {m : ℕ | 0 < m ∧ ∀ S : List α, S.length = m → P S} ≤ S.length) : P S := by
  have hne : {m : ℕ | 0 < m ∧ ∀ S : List α, S.length = m → P S}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Nat.sInf_empty] at hpos; exact lt_irrefl 0 hpos
  exact htake S _ ((Nat.sInf_mem hne).2 _ (List.length_take_of_le hle))

private lemma seqThreshold_le_iff {α : Type*} {P : List α → Prop}
    (htake : ∀ (S : List α) (m : ℕ), P (S.take m) → P S)
    (hpos : 0 < sInf {m : ℕ | 0 < m ∧ ∀ S : List α, S.length = m → P S}) {k : ℕ} :
    sInf {m : ℕ | 0 < m ∧ ∀ S : List α, S.length = m → P S} ≤ k ↔
      0 < k ∧ ∀ S : List α, S.length = k → P S :=
  ⟨fun h ↦ ⟨hpos.trans_le h, fun _ hS ↦ seqThreshold_of_le htake hpos (h.trans_eq hS.symm)⟩,
   fun ⟨hk, hall⟩ ↦ (seqThreshold_pos_and_le hk hall).2⟩

private lemma lt_seqThreshold_iff {α : Type*} {P : List α → Prop} (hnil : ¬ P [])
    (htake : ∀ (S : List α) (m : ℕ), P (S.take m) → P S)
    (hpos : 0 < sInf {m : ℕ | 0 < m ∧ ∀ S : List α, S.length = m → P S}) {k : ℕ} :
    k < sInf {m : ℕ | 0 < m ∧ ∀ S : List α, S.length = m → P S} ↔
      ∃ S : List α, S.length = k ∧ ¬ P S := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact ⟨fun _ ↦ ⟨[], rfl, hnil⟩, fun _ ↦ hpos⟩
  · rw [← not_le, seqThreshold_le_iff htake hpos]; push Not
    exact ⟨fun h ↦ h (Nat.pos_of_ne_zero hk), fun h _ ↦ h⟩

private lemma seqThreshold_eq_iff {α : Type*} {P : List α → Prop} (hnil : ¬ P [])
    (htake : ∀ (S : List α) (m : ℕ), P (S.take m) → P S)
    (hpos : 0 < sInf {m : ℕ | 0 < m ∧ ∀ S : List α, S.length = m → P S}) {k : ℕ} :
    sInf {m : ℕ | 0 < m ∧ ∀ S : List α, S.length = m → P S} = k ↔
      0 < k ∧ (∀ S : List α, S.length = k → P S) ∧ (∃ S : List α, S.length = k - 1 ∧ ¬ P S) := by
  refine ⟨?_, fun ⟨hk, hall, hex⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨hpos, fun _ hS ↦ seqThreshold_of_le htake hpos hS.ge,
      (lt_seqThreshold_iff hnil htake hpos).mp (Nat.sub_one_lt_of_lt hpos)⟩
  · have := (seqThreshold_le_iff htake hpos).mpr ⟨hk, hall⟩
    have := (lt_seqThreshold_iff hnil htake hpos).mpr hex
    omega

end SeqThresholdHelpers

section Congr

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

/-- Isomorphic $R$-modules have equal doubly-weighted Davenport constants. -/
theorem doublyWeightedDavenport_congr_linearEquiv (e : M ≃ₗ[R] N) (A B : Set R) :
    doublyWeightedDavenport R M A B = doublyWeightedDavenport R N A B :=
  seqThreshold_congr e e.symm
    (fun _ ↦ (hasDoublyWeightedZeroSumSubseq_map_linearEquiv_iff e.symm).mp)
    (fun _ ↦ (hasDoublyWeightedZeroSumSubseq_map_linearEquiv_iff e).mp)

/-- Isomorphic $R$-modules have equal doubly-weighted consecutive zero-sum constants. -/
theorem doublyWeightedConsecZeroSum_congr_linearEquiv (e : M ≃ₗ[R] N) (A B : Set R) :
    doublyWeightedConsecZeroSum R M A B = doublyWeightedConsecZeroSum R N A B :=
  seqThreshold_congr e e.symm
    (fun _ ↦ (hasDoublyWeightedConsecZeroSum_map_linearEquiv_iff e.symm).mp)
    (fun _ ↦ (hasDoublyWeightedConsecZeroSum_map_linearEquiv_iff e).mp)

/-- Isomorphic $R$-modules have equal doubly-weighted length-$|M|$ zero-sum constants. -/
theorem doublyWeightedZeroSumConstE_congr_linearEquiv (e : M ≃ₗ[R] N) (A B : Set R) :
    doublyWeightedZeroSumConstE R M A B = doublyWeightedZeroSumConstE R N A B := by
  have hc : Nat.card M = Nat.card N := Nat.card_congr e.toEquiv
  exact seqThreshold_congr e e.symm
    (fun _ h ↦ hc ▸ (hasDoublyWeightedZeroSumSubseqOfLength_map_linearEquiv_iff e.symm).mp h)
    (fun _ h ↦ hc.symm ▸ (hasDoublyWeightedZeroSumSubseqOfLength_map_linearEquiv_iff e).mp h)

/-- Isomorphic $R$-modules have equal $A$-weighted length-$|M|$ zero-sum constants. -/
theorem weightedZeroSumConstE_congr_linearEquiv (e : M ≃ₗ[R] N) (A : Set R) :
    weightedZeroSumConstE R M A = weightedZeroSumConstE R N A := by
  rw [← doublyWeightedZeroSumConstE_singleton_zero,
    ← doublyWeightedZeroSumConstE_singleton_zero,
    doublyWeightedZeroSumConstE_congr_linearEquiv e]

end Congr

section Thresholds

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- If every sequence of positive length $k$ in $M$ has an $(A, B)$-weighted zero-sum subsequence,
then $D_{A,B}(M)$ is positive and at most $k$. -/
theorem doublyWeightedDavenport_pos_and_le_of_forall {A B : Set R} {k : ℕ} (hk : 0 < k)
    (hall : ∀ S : List M, S.length = k → HasDoublyWeightedZeroSumSubseq A B S) :
    0 < doublyWeightedDavenport R M A B ∧ doublyWeightedDavenport R M A B ≤ k :=
  seqThreshold_pos_and_le hk hall

theorem doublyWeightedDavenport_le_of_forall {A B : Set R} {k : ℕ} (hk : 0 < k)
    (hall : ∀ S : List M, S.length = k → HasDoublyWeightedZeroSumSubseq A B S) :
    doublyWeightedDavenport R M A B ≤ k :=
  (doublyWeightedDavenport_pos_and_le_of_forall hk hall).2

theorem hasDoublyWeightedZeroSumSubseq_of_doublyWeightedDavenport_le {A B : Set R}
    (hpos : 0 < doublyWeightedDavenport R M A B) {S : List M}
    (h : doublyWeightedDavenport R M A B ≤ S.length) :
    HasDoublyWeightedZeroSumSubseq A B S :=
  seqThreshold_of_le (fun _ _ hT ↦ hT.mono (List.take_sublist _ _)) hpos h

theorem doublyWeightedDavenport_le_iff_of_pos {A B : Set R}
    (hpos : 0 < doublyWeightedDavenport R M A B) {k : ℕ} :
    doublyWeightedDavenport R M A B ≤ k ↔
      0 < k ∧ ∀ S : List M, S.length = k → HasDoublyWeightedZeroSumSubseq A B S :=
  seqThreshold_le_iff (fun _ _ hT ↦ hT.mono (List.take_sublist _ _)) hpos

theorem lt_doublyWeightedDavenport_iff_of_pos {A B : Set R}
    (hpos : 0 < doublyWeightedDavenport R M A B) {k : ℕ} :
    k < doublyWeightedDavenport R M A B ↔
      ∃ S : List M, S.length = k ∧ ¬ HasDoublyWeightedZeroSumSubseq A B S :=
  lt_seqThreshold_iff (not_hasDoublyWeightedZeroSumSubseq_nil A B)
    (fun _ _ hT ↦ hT.mono (List.take_sublist _ _)) hpos

theorem doublyWeightedDavenport_eq_iff_of_pos {A B : Set R}
    (hpos : 0 < doublyWeightedDavenport R M A B) {k : ℕ} :
    doublyWeightedDavenport R M A B = k ↔
      0 < k ∧ (∀ S : List M, S.length = k → HasDoublyWeightedZeroSumSubseq A B S) ∧
        (∃ S : List M, S.length = k - 1 ∧ ¬ HasDoublyWeightedZeroSumSubseq A B S) :=
  seqThreshold_eq_iff (not_hasDoublyWeightedZeroSumSubseq_nil A B)
    (fun _ _ hT ↦ hT.mono (List.take_sublist _ _)) hpos

theorem exists_not_hasDoublyWeightedZeroSumSubseq_sub_one_of_pos {A B : Set R}
    (hpos : 0 < doublyWeightedDavenport R M A B) :
    ∃ S : List M, S.length = doublyWeightedDavenport R M A B - 1 ∧
      ¬ HasDoublyWeightedZeroSumSubseq A B S :=
  ((doublyWeightedDavenport_eq_iff_of_pos hpos).mp rfl).2.2

/-- If every sequence of positive length $k$ in $M$ has a consecutive $(A, B)$-weighted zero-sum
subsequence, then $C_{A,B}(M)$ is positive and at most $k$. -/
theorem doublyWeightedConsecZeroSum_pos_and_le_of_forall {A B : Set R} {k : ℕ} (hk : 0 < k)
    (hall : ∀ S : List M, S.length = k → HasDoublyWeightedConsecZeroSum A B S) :
    0 < doublyWeightedConsecZeroSum R M A B ∧ doublyWeightedConsecZeroSum R M A B ≤ k :=
  seqThreshold_pos_and_le hk hall

theorem doublyWeightedConsecZeroSum_le_of_forall {A B : Set R} {k : ℕ} (hk : 0 < k)
    (hall : ∀ S : List M, S.length = k → HasDoublyWeightedConsecZeroSum A B S) :
    doublyWeightedConsecZeroSum R M A B ≤ k :=
  (doublyWeightedConsecZeroSum_pos_and_le_of_forall hk hall).2

theorem hasDoublyWeightedConsecZeroSum_of_doublyWeightedConsecZeroSum_le {A B : Set R}
    (hpos : 0 < doublyWeightedConsecZeroSum R M A B) {S : List M}
    (h : doublyWeightedConsecZeroSum R M A B ≤ S.length) :
    HasDoublyWeightedConsecZeroSum A B S :=
  seqThreshold_of_le (fun _ _ hT ↦ hT.mono (List.take_prefix _ _).isInfix) hpos h

theorem doublyWeightedConsecZeroSum_le_iff_of_pos {A B : Set R}
    (hpos : 0 < doublyWeightedConsecZeroSum R M A B) {k : ℕ} :
    doublyWeightedConsecZeroSum R M A B ≤ k ↔
      0 < k ∧ ∀ S : List M, S.length = k → HasDoublyWeightedConsecZeroSum A B S :=
  seqThreshold_le_iff (fun _ _ hT ↦ hT.mono (List.take_prefix _ _).isInfix) hpos

theorem lt_doublyWeightedConsecZeroSum_iff_of_pos {A B : Set R}
    (hpos : 0 < doublyWeightedConsecZeroSum R M A B) {k : ℕ} :
    k < doublyWeightedConsecZeroSum R M A B ↔
      ∃ S : List M, S.length = k ∧ ¬ HasDoublyWeightedConsecZeroSum A B S :=
  lt_seqThreshold_iff (not_hasDoublyWeightedConsecZeroSum_nil A B)
    (fun _ _ hT ↦ hT.mono (List.take_prefix _ _).isInfix) hpos

theorem doublyWeightedConsecZeroSum_eq_iff_of_pos {A B : Set R}
    (hpos : 0 < doublyWeightedConsecZeroSum R M A B) {k : ℕ} :
    doublyWeightedConsecZeroSum R M A B = k ↔
      0 < k ∧ (∀ S : List M, S.length = k → HasDoublyWeightedConsecZeroSum A B S) ∧
        (∃ S : List M, S.length = k - 1 ∧ ¬ HasDoublyWeightedConsecZeroSum A B S) :=
  seqThreshold_eq_iff (not_hasDoublyWeightedConsecZeroSum_nil A B)
    (fun _ _ hT ↦ hT.mono (List.take_prefix _ _).isInfix) hpos

theorem exists_not_hasDoublyWeightedConsecZeroSum_sub_one_of_pos {A B : Set R}
    (hpos : 0 < doublyWeightedConsecZeroSum R M A B) :
    ∃ S : List M, S.length = doublyWeightedConsecZeroSum R M A B - 1 ∧
      ¬ HasDoublyWeightedConsecZeroSum A B S :=
  ((doublyWeightedConsecZeroSum_eq_iff_of_pos hpos).mp rfl).2.2

/-- When $C_{A,B}(M) > 0$, $D_{A,B}(M)$ is positive and $D_{A,B}(M) \le C_{A,B}(M)$. -/
theorem doublyWeightedDavenport_le_doublyWeightedConsecZeroSum_of_pos {A B : Set R}
    (hpos : 0 < doublyWeightedConsecZeroSum R M A B) :
    0 < doublyWeightedDavenport R M A B ∧
      doublyWeightedDavenport R M A B ≤ doublyWeightedConsecZeroSum R M A B :=
  doublyWeightedDavenport_pos_and_le_of_forall hpos fun _ hS ↦
    (hasDoublyWeightedConsecZeroSum_of_doublyWeightedConsecZeroSum_le hpos
      hS.ge).hasDoublyWeightedZeroSumSubseq

/-- If every sequence of positive length $k$ in $M$ has an $(A, B)$-weighted zero-sum subsequence
of length $|M|$, then $E_{A,B}(M)$ is positive and at most $k$. -/
theorem doublyWeightedZeroSumConstE_pos_and_le_of_forall {A B : Set R} {k : ℕ} (hk : 0 < k)
    (hall : ∀ S : List M, S.length = k →
      HasDoublyWeightedZeroSumSubseqOfLength A B (Nat.card M) S) :
    0 < doublyWeightedZeroSumConstE R M A B ∧ doublyWeightedZeroSumConstE R M A B ≤ k :=
  seqThreshold_pos_and_le hk hall

theorem doublyWeightedZeroSumConstE_le_of_forall {A B : Set R} {k : ℕ} (hk : 0 < k)
    (hall : ∀ S : List M, S.length = k →
      HasDoublyWeightedZeroSumSubseqOfLength A B (Nat.card M) S) :
    doublyWeightedZeroSumConstE R M A B ≤ k :=
  (doublyWeightedZeroSumConstE_pos_and_le_of_forall hk hall).2

theorem hasDoublyWeightedZeroSumSubseqOfLength_of_doublyWeightedZeroSumConstE_le {A B : Set R}
    (hpos : 0 < doublyWeightedZeroSumConstE R M A B) {S : List M}
    (h : doublyWeightedZeroSumConstE R M A B ≤ S.length) :
    HasDoublyWeightedZeroSumSubseqOfLength A B (Nat.card M) S :=
  seqThreshold_of_le (fun _ _ hT ↦ hT.mono (List.take_sublist _ _)) hpos h

theorem doublyWeightedZeroSumConstE_le_iff_of_pos {A B : Set R}
    (hpos : 0 < doublyWeightedZeroSumConstE R M A B) {k : ℕ} :
    doublyWeightedZeroSumConstE R M A B ≤ k ↔
      0 < k ∧ ∀ S : List M, S.length = k →
        HasDoublyWeightedZeroSumSubseqOfLength A B (Nat.card M) S :=
  seqThreshold_le_iff (fun _ _ hT ↦ hT.mono (List.take_sublist _ _)) hpos

theorem lt_doublyWeightedZeroSumConstE_iff_of_pos {A B : Set R}
    (hpos : 0 < doublyWeightedZeroSumConstE R M A B) {k : ℕ} :
    k < doublyWeightedZeroSumConstE R M A B ↔
      ∃ S : List M, S.length = k ∧
        ¬ HasDoublyWeightedZeroSumSubseqOfLength A B (Nat.card M) S :=
  lt_seqThreshold_iff (not_hasDoublyWeightedZeroSumSubseqOfLength_nil A B _)
    (fun _ _ hT ↦ hT.mono (List.take_sublist _ _)) hpos

theorem doublyWeightedZeroSumConstE_eq_iff_of_pos {A B : Set R}
    (hpos : 0 < doublyWeightedZeroSumConstE R M A B) {k : ℕ} :
    doublyWeightedZeroSumConstE R M A B = k ↔
      0 < k ∧ (∀ S : List M, S.length = k →
        HasDoublyWeightedZeroSumSubseqOfLength A B (Nat.card M) S) ∧
      (∃ S : List M, S.length = k - 1 ∧
        ¬ HasDoublyWeightedZeroSumSubseqOfLength A B (Nat.card M) S) :=
  seqThreshold_eq_iff (not_hasDoublyWeightedZeroSumSubseqOfLength_nil A B _)
    (fun _ _ hT ↦ hT.mono (List.take_sublist _ _)) hpos

theorem exists_not_hasDoublyWeightedZeroSumSubseqOfLength_sub_one_of_pos {A B : Set R}
    (hpos : 0 < doublyWeightedZeroSumConstE R M A B) :
    ∃ S : List M, S.length = doublyWeightedZeroSumConstE R M A B - 1 ∧
      ¬ HasDoublyWeightedZeroSumSubseqOfLength A B (Nat.card M) S :=
  ((doublyWeightedZeroSumConstE_eq_iff_of_pos hpos).mp rfl).2.2

/-- When $E_{A,B}(M) > 0$, $D_{A,B}(M)$ is positive and $D_{A,B}(M) \le E_{A,B}(M)$. -/
theorem doublyWeightedDavenport_le_doublyWeightedZeroSumConstE_of_pos {A B : Set R}
    (hpos : 0 < doublyWeightedZeroSumConstE R M A B) :
    0 < doublyWeightedDavenport R M A B ∧
      doublyWeightedDavenport R M A B ≤ doublyWeightedZeroSumConstE R M A B :=
  doublyWeightedDavenport_pos_and_le_of_forall hpos fun _ hS ↦
    (hasDoublyWeightedZeroSumSubseqOfLength_of_doublyWeightedZeroSumConstE_le hpos
      hS.ge).hasDoublyWeightedZeroSumSubseq

/-- If every sequence of positive length $k$ in $M$ has an $A$-weighted zero-sum subsequence of
length $|M|$, then $E_A(M)$ is positive and at most $k$. -/
theorem weightedZeroSumConstE_pos_and_le_of_forall {A : Set R} {k : ℕ} (hk : 0 < k)
    (hall : ∀ S : List M, S.length = k →
      HasWeightedZeroSumSubseqOfLength A (Nat.card M) S) :
    0 < weightedZeroSumConstE R M A ∧ weightedZeroSumConstE R M A ≤ k :=
  seqThreshold_pos_and_le hk hall

theorem weightedZeroSumConstE_le_of_forall {A : Set R} {k : ℕ} (hk : 0 < k)
    (hall : ∀ S : List M, S.length = k →
      HasWeightedZeroSumSubseqOfLength A (Nat.card M) S) :
    weightedZeroSumConstE R M A ≤ k :=
  (weightedZeroSumConstE_pos_and_le_of_forall hk hall).2

/-- When $E_{A,B}(M) > 0$, $E_A(M) \le E_{A,B}(M)$. -/
theorem weightedZeroSumConstE_le_doublyWeightedZeroSumConstE_of_pos {A B : Set R}
    (hpos : 0 < doublyWeightedZeroSumConstE R M A B) :
    weightedZeroSumConstE R M A ≤ doublyWeightedZeroSumConstE R M A B :=
  weightedZeroSumConstE_le_of_forall hpos fun _ hS ↦
    (hasDoublyWeightedZeroSumSubseqOfLength_of_doublyWeightedZeroSumConstE_le hpos
      hS.ge).isWeighted

end Thresholds

section UnweightedBridgesAndFiniteness

/-- Over any ring or semiring $R$ acting on an additive abelian group $M$, the $\{1\}$-weighted
Davenport constant agrees with the $\mathbb{Z}$-module $\{1\}$-weighted Davenport constant. -/
theorem weightedDavenport_one_eq_int_one (R M : Type*) [Semiring R] [AddCommGroup M]
    [Module R M] :
    Module.weightedDavenport R M ({1} : Set R) =
      Module.weightedDavenport ℤ M ({1} : Set ℤ) := by
  simp only [Module.weightedDavenport_def, List.hasWeightedZeroSumSubseq_singleton_one]

/-- Over any ring or semiring $R$ acting on an additive abelian group $M$, the $\{1\}$-weighted
consecutive zero-sum constant agrees with its $\mathbb{Z}$-module counterpart. -/
theorem weightedConsecZeroSum_one_eq_int_one (R M : Type*) [Semiring R] [AddCommGroup M]
    [Module R M] :
    Module.weightedConsecZeroSum R M ({1} : Set R) =
      Module.weightedConsecZeroSum ℤ M ({1} : Set ℤ) := by
  simp only [Module.weightedConsecZeroSum_def, List.hasWeightedConsecZeroSum_singleton_one]

/-- Over any ring or semiring $R$ acting on an additive abelian group $M$, the $\{1\}$-weighted
constant $E_{\{1\}}(M)$ agrees with its $\mathbb{Z}$-module counterpart. -/
theorem weightedZeroSumConstE_one_eq_int_one (R M : Type*) [Semiring R] [AddCommGroup M]
    [Module R M] :
    weightedZeroSumConstE R M ({1} : Set R) = weightedZeroSumConstE ℤ M ({1} : Set ℤ) := by
  simp only [weightedZeroSumConstE_def, hasWeightedZeroSumSubseqOfLength_singleton_one]

private lemma exists_finset_of_sublist_ofFn {M : Type*} [AddCommMonoid M] :
    ∀ {n : ℕ} {g : Fin n → M} {T : List M}, T <+ List.ofFn g →
      ∃ u : Finset (Fin n), u.card = T.length ∧ ∑ i ∈ u, g i = T.sum
  | 0, _, _, h => by
    obtain rfl := List.sublist_nil.mp (by simpa using h)
    exact ⟨∅, rfl, rfl⟩
  | n + 1, g, _, h => by
    rw [List.ofFn_succ] at h
    cases h with
    | cons _ hsub =>
      rcases exists_finset_of_sublist_ofFn hsub with ⟨u₀, hcard, hsum⟩
      exact ⟨u₀.map ⟨Fin.succ, Fin.succ_injective n⟩, by simpa using hcard,
        by simpa [Finset.sum_map] using hsum⟩
    | cons_cons _ hsub =>
      rcases exists_finset_of_sublist_ofFn hsub with ⟨u₀, hcard, hsum⟩
      let u' : Finset (Fin (n + 1)) := u₀.map ⟨Fin.succ, Fin.succ_injective n⟩
      have h0 : (0 : Fin (n + 1)) ∉ u' := by simp [u', Fin.succ_ne_zero]
      refine ⟨insert 0 u', by simp [Finset.card_insert_of_notMem h0, u', hcard], ?_⟩
      rw [Finset.sum_insert h0, List.sum_cons]
      have hu' : ∑ i ∈ u', g i = ∑ j ∈ u₀, g j.succ := by simp [u', Finset.sum_map]
      rw [hu', hsum]

private lemma exists_sublist_of_finset {M : Type*} [AddCommMonoid M] :
    ∀ {n : ℕ} (g : Fin n → M) (u : Finset (Fin n)),
      ∃ T : List M, T.length = u.card ∧ T <+ List.ofFn g ∧ T.sum = ∑ i ∈ u, g i
  | 0, _, u => ⟨[], by simp [Finset.eq_empty_of_isEmpty u], List.nil_sublist _,
      by simp [Finset.eq_empty_of_isEmpty u]⟩
  | n + 1, g, u => by
    classical
    let u₀ : Finset (Fin n) := u.preimage Fin.succ (Fin.succ_injective n).injOn
    rcases exists_sublist_of_finset (g ∘ Fin.succ) u₀ with ⟨T₀, hlen₀, hsub₀, hsum₀⟩
    let u' : Finset (Fin (n + 1)) := u₀.map ⟨Fin.succ, Fin.succ_injective n⟩
    have h0 : (0 : Fin (n + 1)) ∉ u' := by simp [u', Fin.succ_ne_zero]
    have hsum₀' : T₀.sum = ∑ j ∈ u₀, g j.succ := hsum₀
    by_cases hmem : (0 : Fin (n + 1)) ∈ u
    · have hu_eq : u = insert 0 u' := by
        ext i; refine Fin.cases (by simp [hmem]) (fun j ↦ by simp [u', u₀, Fin.succ_ne_zero]) i
      refine ⟨g 0 :: T₀, ?_, by rw [List.ofFn_succ]; exact List.Sublist.cons_cons (g 0) hsub₀, ?_⟩
      · rw [hu_eq, Finset.card_insert_of_notMem h0]; simp [u', hlen₀]
      · rw [hu_eq, Finset.sum_insert h0, List.sum_cons, hsum₀']
        simp [u', Finset.sum_map]
    · have hu_eq : u = u' := by
        ext i; refine Fin.cases (by simp [hmem, h0]) (fun j ↦ by simp [u', u₀]) i
      refine ⟨T₀, by rw [hu_eq]; simpa [u'] using hlen₀,
        by rw [List.ofFn_succ]; exact List.Sublist.cons (g 0) hsub₀, ?_⟩
      rw [hu_eq, hsum₀']; simp [u', Finset.sum_map]

/-- For every finite additive abelian group $M$, the unweighted (`{1}`-weighted) Davenport constant
`Module.weightedDavenport ℤ M {1}` coincides with `AddCommGroup.davenportConstant M`. -/
theorem weightedDavenport_int_one_eq_davenportConstant (M : Type*) [AddCommGroup M] [Finite M] :
    Module.weightedDavenport ℤ M ({1} : Set ℤ) = AddCommGroup.davenportConstant M := by
  apply le_antisymm
  · rw [Module.weightedDavenport_le_iff (Set.singleton_nonempty 1)]
    refine ⟨AddCommGroup.davenportConstant_pos M, fun S hS ↦ ?_⟩
    have hnot := AddCommGroup.not_isZeroSumFree_of_davenportConstant_le hS.symm.le
      (fun i : Fin S.length ↦ S[i])
    rcases AddCommMonoid.not_isZeroSumFree_iff.mp hnot with ⟨u, hune, husum⟩
    rcases exists_sublist_of_finset (fun i : Fin S.length ↦ S[i]) u with ⟨T, hlen, hsub, hsum⟩
    have hsub' : T <+ S := by simpa [List.ofFn_getElem] using hsub
    rw [List.hasWeightedZeroSumSubseq_singleton_one]
    exact ⟨T, List.length_pos_iff.mp (hlen ▸ Finset.card_pos.mpr hune), hsub', hsum.trans husum⟩
  · rw [AddCommGroup.davenportConstant_le_iff
      (Module.weightedDavenport_pos ℤ M (Set.singleton_nonempty 1))]
    intro g hg
    have hhas := Module.hasWeightedZeroSumSubseq_of_weightedDavenport_le
      (Set.singleton_nonempty (1 : ℤ)) (S := List.ofFn g) (by simp)
    rcases List.hasWeightedZeroSumSubseq_singleton_one.mp hhas with ⟨T, hne, hsub, hTsum⟩
    rcases exists_finset_of_sublist_ofFn hsub with ⟨u, hcard, husum⟩
    exact AddCommMonoid.isZeroSumFree_iff.mp hg u
      (Finset.card_pos.mp (hcard ▸ List.length_pos_iff.mpr hne)) (husum.trans hTsum)

private lemma isWeightedZeroSum_of_append_zero_left {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {A : Set R} {T₁ T₂ : List M} (h0 : ∀ x ∈ T₁, x = 0)
    (h : (T₁ ++ T₂).IsWeightedZeroSum A) : T₂.IsWeightedZeroSum A := by
  rcases List.isWeightedZeroSum_iff.mp h with ⟨a, ha, hsum⟩
  rw [List.isWeightedZeroSum_iff]
  let a₂ : Fin T₂.length → R := fun j ↦ a ((Fin.natAdd T₁.length j).cast List.length_append.symm)
  refine ⟨a₂, fun j ↦ ha _, ?_⟩
  have hsplit : ∑ i : Fin (T₁ ++ T₂).length, a i • (T₁ ++ T₂)[i] =
      ∑ j : Fin T₂.length, a₂ j • T₂[j] := by
    refine (Fintype.sum_equiv (finCongr List.length_append) _
      (fun i : Fin (T₁.length + T₂.length) ↦
        a (i.cast List.length_append.symm) • (T₁ ++ T₂)[i.1]) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_add]
    have hl : ∑ i : Fin T₁.length, a ((Fin.castAdd T₂.length i).cast List.length_append.symm) •
        (T₁ ++ T₂)[(Fin.castAdd T₂.length i).1] = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        change a _ • (T₁ ++ T₂)[i.1] = 0
        rw [List.getElem_append_left i.2, h0 T₁[i.1] (List.getElem_mem i.2), smul_zero]
    have hr : ∑ j : Fin T₂.length, a ((Fin.natAdd T₁.length j).cast List.length_append.symm) •
        (T₁ ++ T₂)[(Fin.natAdd T₁.length j).1] = ∑ j : Fin T₂.length, a₂ j • T₂[j] :=
      Finset.sum_congr rfl fun j _ ↦ by simp [a₂, List.getElem_append_right]
    rw [hl, hr, zero_add]
  exact hsplit.symm.trans hsum

private lemma card_nsmul_eq_zero_elem {M : Type*} [AddCommGroup M] (x : M) :
    Nat.card M • x = 0 := by
  apply Multiplicative.ofAdd.injective
  rw [ofAdd_nsmul, ofAdd_zero, ← Nat.card_congr Multiplicative.toAdd]
  exact pow_card_eq_one'

section FiniteConstE

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] [Finite M]

/-- Pigeonhole guarantee for `HasWeightedZeroSumSubseqOfLength`: every sequence of length at least
$|M|(|M| - 1) + 1$ in a finite $R$-module $M$ contains an $A$-weighted zero-sum subsequence of
length $|M|$ whenever $A$ is nonempty. -/
theorem hasWeightedZeroSumSubseqOfLength_of_card_mul_pred_add_one_le {A : Set R} (hA : A.Nonempty)
    {S : List M} (hS : Nat.card M * (Nat.card M - 1) + 1 ≤ S.length) :
    HasWeightedZeroSumSubseqOfLength A (Nat.card M) S := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  rcases hA with ⟨a₀, ha₀⟩
  let s : Multiset M := (S : Multiset M)
  have hex : ∃ x : M, Nat.card M ≤ s.count x := by
    by_contra! hlt
    have hcnt : ∀ x : M, s.count x ≤ Nat.card M - 1 := fun x ↦ Nat.le_sub_one_of_lt (hlt x)
    have hsum : S.length ≤ Nat.card M * (Nat.card M - 1) := by
      calc
        S.length = s.card := (Multiset.coe_card S).symm
        _ = ∑ x : M, s.count x := by simp
        _ ≤ ∑ _ : M, (Nat.card M - 1) := Finset.sum_le_sum fun x _ ↦ hcnt x
        _ = Fintype.card M * (Nat.card M - 1) := by simp
        _ = Nat.card M * (Nat.card M - 1) := by rw [Nat.card_eq_fintype_card]
    omega
  rcases hex with ⟨x, hx⟩
  have hsub : (List.replicate (Nat.card M) x).Subperm S := by
    rw [← Multiset.coe_le, Multiset.coe_replicate]
    exact Multiset.le_count_iff_replicate_le.mp hx
  have hne : List.replicate (Nat.card M) x ≠ [] :=
    List.length_pos_iff.mp (by rw [List.length_replicate]; exact Nat.card_pos)
  have hzs : (List.replicate (Nat.card M) x).IsWeightedZeroSum A := by
    rw [List.isWeightedZeroSum_iff]
    refine ⟨fun _ ↦ a₀, fun _ ↦ ha₀, ?_⟩
    rw [← Finset.smul_sum]
    have hsum : ∑ i : Fin (List.replicate (Nat.card M) x).length,
        (List.replicate (Nat.card M) x)[i] = Nat.card M • x := by simp
    rw [hsum, card_nsmul_eq_zero_elem, smul_zero]
  simpa using hasWeightedZeroSumSubseqOfLength_of_subperm hne hsub hzs

variable (R M) in
/-- Positivity of $E_A(M)$ for every finite $R$-module $M$ over a semiring $R$ and nonempty
weight set $A \subseteq R$. -/
theorem weightedZeroSumConstE_pos {A : Set R} (hA : A.Nonempty) :
    0 < weightedZeroSumConstE R M A :=
  (weightedZeroSumConstE_pos_and_le_of_forall (Nat.succ_pos _)
    fun _ hS ↦ hasWeightedZeroSumSubseqOfLength_of_card_mul_pred_add_one_le hA hS.ge).1

variable (R M) in
/-- Pigeonhole upper bound $E_A(M) \le |M|(|M| - 1) + 1$ for every finite $R$-module $M$ over a
semiring $R$ and nonempty weight set $A \subseteq R$. -/
theorem weightedZeroSumConstE_le_card_mul_pred_add_one {A : Set R} (hA : A.Nonempty) :
    weightedZeroSumConstE R M A ≤ Nat.card M * (Nat.card M - 1) + 1 :=
  (weightedZeroSumConstE_pos_and_le_of_forall (Nat.succ_pos _)
    fun _ hS ↦ hasWeightedZeroSumSubseqOfLength_of_card_mul_pred_add_one_le hA hS.ge).2

theorem hasWeightedZeroSumSubseqOfLength_of_weightedZeroSumConstE_le {A : Set R}
    (hA : A.Nonempty) {S : List M} (h : weightedZeroSumConstE R M A ≤ S.length) :
    HasWeightedZeroSumSubseqOfLength A (Nat.card M) S :=
  seqThreshold_of_le (fun _ _ hT ↦ hT.mono (List.take_sublist _ _))
    (weightedZeroSumConstE_pos R M hA) h

theorem weightedZeroSumConstE_le_iff {A : Set R} (hA : A.Nonempty) {k : ℕ} :
    weightedZeroSumConstE R M A ≤ k ↔
      0 < k ∧ ∀ S : List M, S.length = k →
        HasWeightedZeroSumSubseqOfLength A (Nat.card M) S :=
  seqThreshold_le_iff (fun _ _ hT ↦ hT.mono (List.take_sublist _ _))
    (weightedZeroSumConstE_pos R M hA)

theorem lt_weightedZeroSumConstE_iff {A : Set R} (hA : A.Nonempty) {k : ℕ} :
    k < weightedZeroSumConstE R M A ↔
      ∃ S : List M, S.length = k ∧ ¬ HasWeightedZeroSumSubseqOfLength A (Nat.card M) S :=
  lt_seqThreshold_iff (not_hasWeightedZeroSumSubseqOfLength_nil A _)
    (fun _ _ hT ↦ hT.mono (List.take_sublist _ _)) (weightedZeroSumConstE_pos R M hA)

theorem weightedZeroSumConstE_eq_iff {A : Set R} (hA : A.Nonempty) {k : ℕ} :
    weightedZeroSumConstE R M A = k ↔
      0 < k ∧ (∀ S : List M, S.length = k →
        HasWeightedZeroSumSubseqOfLength A (Nat.card M) S) ∧
      (∃ S : List M, S.length = k - 1 ∧
        ¬ HasWeightedZeroSumSubseqOfLength A (Nat.card M) S) :=
  seqThreshold_eq_iff (not_hasWeightedZeroSumSubseqOfLength_nil A _)
    (fun _ _ hT ↦ hT.mono (List.take_sublist _ _)) (weightedZeroSumConstE_pos R M hA)

variable (R M) in
theorem exists_not_hasWeightedZeroSumSubseqOfLength_sub_one {A : Set R} (hA : A.Nonempty) :
    ∃ S : List M, S.length = weightedZeroSumConstE R M A - 1 ∧
      ¬ HasWeightedZeroSumSubseqOfLength A (Nat.card M) S :=
  ((weightedZeroSumConstE_eq_iff (R := R) (M := M) hA).mp rfl).2.2

/-- General lower bound $|M| - 1 + D_A(M) \le E_A(M)$ for every finite $R$-module $M$ over a
semiring $R$ and nonempty weight set $A \subseteq R$. -/
theorem card_sub_one_add_weightedDavenport_le_weightedZeroSumConstE {A : Set R} (hA : A.Nonempty) :
    Nat.card M - 1 + Module.weightedDavenport R M A ≤ weightedZeroSumConstE R M A := by
  have hd_pos : 0 < Module.weightedDavenport R M A := Module.weightedDavenport_pos R M hA
  have hn_pos : 0 < Nat.card M := Nat.card_pos
  rcases Module.exists_not_hasWeightedZeroSumSubseq_sub_one R M hA with ⟨S', hS'len, hS'not⟩
  suffices (Nat.card M - 1) + (Module.weightedDavenport R M A - 1) <
      weightedZeroSumConstE R M A by omega
  rw [lt_weightedZeroSumConstE_iff hA]
  refine ⟨List.replicate (Nat.card M - 1) 0 ++ S', by simp [hS'len], ?_⟩
  rw [hasWeightedZeroSumSubseqOfLength_iff]
  rintro ⟨T, _, hTlen, hTsub, hTzs⟩
  rcases List.sublist_append_iff.mp hTsub with ⟨T₁, T₂, rfl, hT₁, hT₂⟩
  have hT₁len : T₁.length ≤ Nat.card M - 1 := by simpa using hT₁.length_le
  have hT₂ne : T₂ ≠ [] := by
    rw [← List.length_pos_iff]; rw [List.length_append] at hTlen; omega
  have h0 : ∀ x ∈ T₁, x = (0 : M) := fun x hx ↦ List.eq_of_mem_replicate (hT₁.subset hx)
  exact hS'not (List.hasWeightedZeroSumSubseq_iff.mpr
    ⟨T₂, hT₂ne, hT₂, isWeightedZeroSum_of_append_zero_left h0 hTzs⟩)

end FiniteConstE

/-- For every finite additive abelian group $M$, the unweighted constant $E_{\{1\}}(M)$ coincides
with Gao's constant `Group.gaoConstant (Multiplicative M)`. -/
theorem weightedZeroSumConstE_int_one_eq_gaoConstant (M : Type*) [AddCommGroup M] [Finite M] :
    weightedZeroSumConstE ℤ M ({1} : Set ℤ) = Group.gaoConstant (Multiplicative M) := by
  have hcard : Nat.card (Multiplicative M) = Nat.card M := Nat.card_congr Multiplicative.toAdd
  have hprod : ∀ T : List M, (T.map Multiplicative.ofAdd).prod = Multiplicative.ofAdd T.sum := by
    intro T; induction T with
    | nil => rfl
    | cons x tl ih => rw [List.map_cons, List.prod_cons, ih, List.sum_cons, ofAdd_add]
  apply le_antisymm
  · rw [weightedZeroSumConstE_le_iff (Set.singleton_nonempty 1)]
    refine ⟨Group.gaoConstant_pos (Multiplicative M), fun S hS ↦ ?_⟩
    let Smul : Multiset (Multiplicative M) := (S.map Multiplicative.ofAdd : List _)
    have hgao : Group.gaoConstant (Multiplicative M) ≤ Smul.card := by simp [Smul, hS]
    rcases Multiset.hasProdOneSubseq_iff_exists_prod_eq_one.mp
      (Group.hasProdOneSubseq_of_gaoConstant_le hgao) with ⟨Tmul, hTS, hTcard, hTprod⟩
    obtain ⟨Lmul, rfl⟩ := Quot.exists_rep Tmul
    let L : List M := Lmul.map Multiplicative.toAdd
    have hLlen : L.length = Nat.card M := by
      have hc : Lmul.length = Nat.card (Multiplicative M) := hTcard
      simpa [L, hcard] using hc
    have hLsub : L.Subperm S := by
      rw [← Multiset.coe_le]
      simpa [L, Smul, Function.comp_def] using Multiset.map_le_map (f := Multiplicative.toAdd) hTS
    have hLsum : L.sum = 0 := by
      have hp : (L.map Multiplicative.ofAdd).prod = 1 := by
        have hlm : L.map Multiplicative.ofAdd = Lmul := by simp [L, Function.comp_def]
        rw [hlm, ← Multiset.prod_coe]; exact hTprod
      exact Multiplicative.ofAdd.injective ((hprod L).symm.trans hp)
    have hLne : L ≠ [] := List.length_pos_iff.mp (hLlen ▸ Nat.card_pos)
    rw [← hLlen]
    exact hasWeightedZeroSumSubseqOfLength_of_subperm hLne hLsub
      (List.isWeightedZeroSum_singleton_one.mpr hLsum)
  · rw [Group.gaoConstant_le_iff]
    refine ⟨weightedZeroSumConstE_pos ℤ M (Set.singleton_nonempty 1), fun Smul hSmul ↦ ?_⟩
    obtain ⟨Lmul, rfl⟩ := Quot.exists_rep Smul
    let S : List M := (Lmul.map Multiplicative.toAdd).take
      (weightedZeroSumConstE ℤ M ({1} : Set ℤ))
    have hSlen : S.length = weightedZeroSumConstE ℤ M ({1} : Set ℤ) :=
      List.length_take_of_le (by simpa using hSmul)
    have hhas := hasWeightedZeroSumSubseqOfLength_of_weightedZeroSumConstE_le
      (Set.singleton_nonempty (1 : ℤ)) hSlen.ge
    rcases hasWeightedZeroSumSubseqOfLength_singleton_one.mp hhas with ⟨T, _, hTlen, hTsub, hTsum⟩
    have hTsub' : T <+ Lmul.map Multiplicative.toAdd := hTsub.trans (List.take_sublist _ _)
    refine Multiset.hasProdOneSubseq_iff_exists_prod_eq_one.mpr
      ⟨(T.map Multiplicative.ofAdd : List _), ?_, by simp [hcard, hTlen], ?_⟩
    · have hsp : (T.map Multiplicative.ofAdd).Subperm Lmul := by
        simpa [List.map_map, Function.comp_def] using (hTsub'.map Multiplicative.ofAdd).subperm
      exact Multiset.coe_le.mpr hsp
    · rw [Multiset.prod_coe, hprod, hTsum, ofAdd_zero]

/-- Over any ring $R$ and finite $R$-module $M$, $D_{\{\pm 1\}, \{1\}}(M)$ is positive and bounded
above by $|M| + 1$ (by pigeonhole on repeated entries). -/
theorem doublyWeightedDavenport_pmOne_one_pos_and_le_card_add_one
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Finite M] :
    0 < doublyWeightedDavenport R M ({1, -1} : Set R) ({1} : Set R) ∧
      doublyWeightedDavenport R M ({1, -1} : Set R) ({1} : Set R) ≤ Nat.card M + 1 := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  refine doublyWeightedDavenport_pos_and_le_of_forall (Nat.succ_pos _) fun S hS ↦ ?_
  have hlt : Fintype.card M < Fintype.card (Fin S.length) := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_fin, hS]; omega
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin S.length ↦ S[k]) hlt
  let U : Finset (Fin S.length) := {i, j}
  let a : Fin S.length → R := fun k ↦ if k = i then 1 else -1
  let b : Fin S.length → R := fun _ ↦ 1
  have hsum : ∑ k ∈ U, a k • S[k] = 0 := by
    simp only [U, Finset.sum_pair hij]
    simp [a, hij.symm, heq]
  have hscal : ∑ k ∈ U, b k * a k = 0 := by
    simp only [U, Finset.sum_pair hij]
    simp [a, b, hij.symm]
  have haA : ∀ k ∈ U, a k ∈ ({1, -1} : Set R) := fun k _ ↦ by
    dsimp [a]; split_ifs <;> simp
  rcases exists_sublist_of_finset_isDoublyWeightedZeroSum U a b haA
    (fun _ _ ↦ Set.mem_singleton 1) hsum hscal with ⟨T, hTlen, hTsub, hTzs⟩
  have hUcard : U.card = 2 := Finset.card_pair hij
  rw [hasDoublyWeightedZeroSumSubseq_iff]
  exact ⟨T, List.length_pos_iff.mp (by omega), hTsub, hTzs⟩

end UnweightedBridgesAndFiniteness

end Papers.arxiv_2603_07251
