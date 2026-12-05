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

public import PaperLib.Combinatorics.Additive.WeightedZeroSum
public import Mathlib.Data.List.Sublists

import Mathlib.GroupTheory.Perm.Fin

/-!
# Doubly-Weighted and Fixed-Length Zero-Sum Sequence Predicates

This module formalizes in Lean under standard Lean axioms the sequence-level predicates for
$(A, B)$-weighted zero-sum sequences, subsequences, consecutive subsequences, and fixed-length
subsequences from Section 1 of Krishnendu Paul and Shameek Paul, *$\{\pm 1\}$-weighted zero-sum
constants* (`arXiv:2603.07251v1`), together with their structural, monotonicity, permutation, and
index-subset extraction APIs.

## Main declarations

- **Core predicates**: `IsDoublyWeightedZeroSum`, `HasDoublyWeightedZeroSumSubseq`,
  `HasDoublyWeightedConsecZeroSum`, `HasDoublyWeightedZeroSumSubseqOfLength`, and
  `HasWeightedZeroSumSubseqOfLength`.
- **Specializations**: `isDoublyWeightedZeroSum_singleton_zero_right`,
  `hasDoublyWeightedZeroSumSubseq_singleton_zero_right`,
  `hasDoublyWeightedConsecZeroSum_singleton_zero_right`,
  `hasDoublyWeightedZeroSumSubseqOfLength_singleton_zero_right`,
  `hasWeightedZeroSumSubseqOfLength_singleton_one`,
  `isDoublyWeightedZeroSum_singleton_one_right`, and `isDoublyWeightedZeroSum_singleton_one_both`.
- **Monotonicity, concatenation & permutation**: `IsDoublyWeightedZeroSum.append`,
  `IsDoublyWeightedZeroSum.perm`, `isDoublyWeightedZeroSum_perm_iff`,
  `isWeightedZeroSum_perm_iff`, `hasDoublyWeightedZeroSumSubseq_of_subperm`,
  `hasDoublyWeightedZeroSumSubseqOfLength_of_subperm`,
  `hasWeightedZeroSumSubseqOfLength_of_subperm`,
  `exists_sublist_of_finset_isDoublyWeightedZeroSum`, and
  `exists_sublist_of_finset_isWeightedZeroSum`.

## Source correspondence

Corresponds to Section 1 (, lines 55–66) of
`Plus_minus_1.tex` (`arXiv:2603.07251v1`):
- Definition of $(A, B)$-weighted zero-sum sequences: `IsDoublyWeightedZeroSum`.
- Nonempty subsequences, consecutive subsequences, and fixed-length subsequences:
  `HasDoublyWeightedZeroSumSubseq`, `HasDoublyWeightedConsecZeroSum`,
  `HasDoublyWeightedZeroSumSubseqOfLength`, `HasWeightedZeroSumSubseqOfLength`.
- Specializations $B = \{0\}$ and $A = \{1\}$: `*_singleton_zero_right`, `*_singleton_one*`.

## Formalization Notes

None in this module (see `Constants.lean` and `LowerBounds.lean` for the characteristic-zero
finiteness discussion of $D_{A,B}(M)$ and $C_{A,B}(M)$).
-/

public section

open scoped BigOperators List

namespace Papers.arxiv_2603_07251

section Helpers

private def finSuccEquiv {m n : ℕ} (σ : Fin m ≃ Fin n) : Fin (m + 1) ≃ Fin (n + 1) where
  toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
  invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
  left_inv i := Fin.cases rfl (fun j ↦ by simp) i
  right_inv i := Fin.cases rfl (fun j ↦ by simp) i

private lemma exists_fin_equiv_of_perm {α : Type*} :
    ∀ {S₁ S₂ : List α}, S₁.Perm S₂ → ∃ σ : Fin S₁.length ≃ Fin S₂.length, ∀ i, S₂[σ i] = S₁[i]
  | [], [], _ => ⟨Equiv.refl _, fun i ↦ i.elim0⟩
  | _ :: _, _ :: _, .cons _ hp => by
    rcases exists_fin_equiv_of_perm hp with ⟨σ, hσ⟩
    exact ⟨finSuccEquiv σ, fun i ↦ Fin.cases rfl (fun j ↦ by simpa [finSuccEquiv] using hσ j) i⟩
  | _ :: _ :: L₁, _ :: _ :: _, .swap _ _ _ => by
    refine ⟨Equiv.swap (0 : Fin (L₁.length + 2)) (1 : Fin (L₁.length + 2)), fun ⟨i, hi⟩ ↦ ?_⟩
    rcases i with _ | _ | i
    · have h01 : Equiv.swap (0 : Fin (L₁.length + 2)) 1 0 = 1 := Equiv.swap_apply_left 0 1
      simp [Fin.zero_eta, h01]
    · have h10 : (Equiv.swap (0 : Fin (L₁.length + 2)) 1 ⟨1, hi⟩).1 = 0 :=
        congrArg Fin.val (Equiv.swap_apply_right (0 : Fin (L₁.length + 2)) 1)
      simp only [Fin.getElem_fin, h10]; rfl
    · have hne0 : (⟨i + 2, hi⟩ : Fin (L₁.length + 2)) ≠ 0 := by simp [Fin.ext_iff]
      have hne1 : (⟨i + 2, hi⟩ : Fin (L₁.length + 2)) ≠ 1 := by
        intro h; have hv : i + 2 = 1 := congrArg Fin.val h; omega
      have hfix : (Equiv.swap (0 : Fin (L₁.length + 2)) 1 ⟨i + 2, hi⟩).1 = i + 2 :=
        congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hne0 hne1)
      simp only [Fin.getElem_fin, hfix]; rfl
  | _, _, .trans h₁ h₂ => by
    rcases exists_fin_equiv_of_perm h₁ with ⟨σ₁, hσ₁⟩
    rcases exists_fin_equiv_of_perm h₂ with ⟨σ₂, hσ₂⟩
    exact ⟨σ₁.trans σ₂, fun i ↦ (hσ₂ (σ₁ i)).trans (hσ₁ i)⟩

private lemma sum_fin_list_append {α M : Type*} [AddCommMonoid M] (S₁ S₂ : List α)
    (F : Fin (S₁ ++ S₂).length → M) :
    ∑ i : Fin (S₁ ++ S₂).length, F i =
      (∑ i : Fin S₁.length, F ((Fin.castAdd S₂.length i).cast List.length_append.symm)) +
      (∑ j : Fin S₂.length, F ((Fin.natAdd S₁.length j).cast List.length_append.symm)) :=
  (Fintype.sum_equiv (finCongr List.length_append) _
    (fun k : Fin (S₁.length + S₂.length) ↦ F (k.cast List.length_append.symm))
    fun _ ↦ rfl).trans (Fin.sum_univ_add _)

private lemma sum_fin_getElem_eq_map_sum {α N : Type*} [AddCommMonoid N] :
    ∀ (L : List α) (f : α → N), ∑ r : Fin L.length, f L[r] = (L.map f).sum
  | [], _ => by simp
  | x :: xs, f =>
    (Fin.sum_univ_succ fun r : Fin (xs.length + 1) ↦ f (x :: xs)[r]).trans (by simp)

end Helpers

section Predicates

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A finite sequence $S$ in an $R$-module $M$ is an $(A, B)$-weighted zero-sum sequence if there
exist weights $a_i \in A$ and $b_i \in B$ such that $\sum_i a_i \cdot S_i = 0$ in $M$ and
$\sum_i b_i a_i = 0$ in $R$. -/
def IsDoublyWeightedZeroSum (A B : Set R) (S : List M) : Prop :=
  ∃ (a b : Fin S.length → R), (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧
    (∑ i : Fin S.length, a i • S[i] = 0) ∧ (∑ i : Fin S.length, b i * a i = 0)

/-- A finite sequence $S$ in an $R$-module $M$ has an $(A, B)$-weighted zero-sum subsequence if
some nonempty order-preserving sublist $T$ of $S$ is an $(A, B)$-weighted zero-sum sequence. -/
def HasDoublyWeightedZeroSumSubseq (A B : Set R) (S : List M) : Prop :=
  ∃ T : List M, T ≠ [] ∧ T <+ S ∧ IsDoublyWeightedZeroSum A B T

/-- A finite sequence $S$ in an $R$-module $M$ has a consecutive $(A, B)$-weighted zero-sum
subsequence if some nonempty contiguous block $T$ of $S$ is an $(A, B)$-weighted zero-sum
sequence. -/
def HasDoublyWeightedConsecZeroSum (A B : Set R) (S : List M) : Prop :=
  ∃ T : List M, T ≠ [] ∧ T <:+: S ∧ IsDoublyWeightedZeroSum A B T

/-- A finite sequence $S$ in an $R$-module $M$ has an $(A, B)$-weighted zero-sum subsequence of
length $m$ if some nonempty sublist $T$ of $S$ of length $m$ is an $(A, B)$-weighted zero-sum
sequence. -/
def HasDoublyWeightedZeroSumSubseqOfLength (A B : Set R) (m : ℕ) (S : List M) : Prop :=
  ∃ T : List M, T ≠ [] ∧ T.length = m ∧ T <+ S ∧ IsDoublyWeightedZeroSum A B T

/-- A finite sequence $S$ in an $R$-module $M$ has an $A$-weighted zero-sum subsequence of
length $m$ if some nonempty sublist $T$ of $S$ of length $m$ is an $A$-weighted zero-sum
sequence. -/
def HasWeightedZeroSumSubseqOfLength (A : Set R) (m : ℕ) (S : List M) : Prop :=
  ∃ T : List M, T ≠ [] ∧ T.length = m ∧ T <+ S ∧ T.IsWeightedZeroSum A

theorem isDoublyWeightedZeroSum_def (A B : Set R) (S : List M) :
    IsDoublyWeightedZeroSum A B S = (∃ (a b : Fin S.length → R), (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧
      (∑ i : Fin S.length, a i • S[i] = 0) ∧ (∑ i : Fin S.length, b i * a i = 0)) := by rfl

@[grind =] theorem isDoublyWeightedZeroSum_iff {A B : Set R} {S : List M} :
    IsDoublyWeightedZeroSum A B S ↔ ∃ (a b : Fin S.length → R), (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧
      (∑ i : Fin S.length, a i • S[i] = 0) ∧ (∑ i : Fin S.length, b i * a i = 0) := by rfl

theorem hasDoublyWeightedZeroSumSubseq_def (A B : Set R) (S : List M) :
    HasDoublyWeightedZeroSumSubseq A B S =
      (∃ T : List M, T ≠ [] ∧ T <+ S ∧ IsDoublyWeightedZeroSum A B T) := by rfl

@[grind =] theorem hasDoublyWeightedZeroSumSubseq_iff {A B : Set R} {S : List M} :
    HasDoublyWeightedZeroSumSubseq A B S ↔
      ∃ T : List M, T ≠ [] ∧ T <+ S ∧ IsDoublyWeightedZeroSum A B T := by rfl

theorem hasDoublyWeightedConsecZeroSum_def (A B : Set R) (S : List M) :
    HasDoublyWeightedConsecZeroSum A B S =
      (∃ T : List M, T ≠ [] ∧ T <:+: S ∧ IsDoublyWeightedZeroSum A B T) := by rfl

@[grind =] theorem hasDoublyWeightedConsecZeroSum_iff {A B : Set R} {S : List M} :
    HasDoublyWeightedConsecZeroSum A B S ↔
      ∃ T : List M, T ≠ [] ∧ T <:+: S ∧ IsDoublyWeightedZeroSum A B T := by rfl

theorem hasDoublyWeightedZeroSumSubseqOfLength_def (A B : Set R) (m : ℕ) (S : List M) :
    HasDoublyWeightedZeroSumSubseqOfLength A B m S =
      (∃ T : List M, T ≠ [] ∧ T.length = m ∧ T <+ S ∧ IsDoublyWeightedZeroSum A B T) := by rfl

@[grind =] theorem hasDoublyWeightedZeroSumSubseqOfLength_iff {A B : Set R} {m : ℕ} {S : List M} :
    HasDoublyWeightedZeroSumSubseqOfLength A B m S ↔
      ∃ T : List M, T ≠ [] ∧ T.length = m ∧ T <+ S ∧ IsDoublyWeightedZeroSum A B T := by rfl

theorem hasWeightedZeroSumSubseqOfLength_def (A : Set R) (m : ℕ) (S : List M) :
    HasWeightedZeroSumSubseqOfLength A m S =
      (∃ T : List M, T ≠ [] ∧ T.length = m ∧ T <+ S ∧ T.IsWeightedZeroSum A) := by rfl

@[grind =] theorem hasWeightedZeroSumSubseqOfLength_iff {A : Set R} {m : ℕ} {S : List M} :
    HasWeightedZeroSumSubseqOfLength A m S ↔
      ∃ T : List M, T ≠ [] ∧ T.length = m ∧ T <+ S ∧ T.IsWeightedZeroSum A := by rfl

/-- For positive target length $m > 0$, nonemptiness of a length-$m$ $(A, B)$-weighted zero-sum
subsequence is automatic. -/
theorem hasDoublyWeightedZeroSumSubseqOfLength_iff_of_pos {A B : Set R} {m : ℕ} (hm : 0 < m)
    {S : List M} :
    HasDoublyWeightedZeroSumSubseqOfLength A B m S ↔
      ∃ T : List M, T.length = m ∧ T <+ S ∧ IsDoublyWeightedZeroSum A B T :=
  ⟨fun ⟨T, _, hlen, hsub, hT⟩ ↦ ⟨T, hlen, hsub, hT⟩,
   fun ⟨T, hlen, hsub, hT⟩ ↦ ⟨T, List.length_pos_iff.mp (hlen ▸ hm), hlen, hsub, hT⟩⟩

/-- For positive target length $m > 0$, nonemptiness of a length-$m$ $A$-weighted zero-sum
subsequence is automatic. -/
theorem hasWeightedZeroSumSubseqOfLength_iff_of_pos {A : Set R} {m : ℕ} (hm : 0 < m)
    {S : List M} :
    HasWeightedZeroSumSubseqOfLength A m S ↔
      ∃ T : List M, T.length = m ∧ T <+ S ∧ T.IsWeightedZeroSum A :=
  ⟨fun ⟨T, _, hlen, hsub, hT⟩ ↦ ⟨T, hlen, hsub, hT⟩,
   fun ⟨T, hlen, hsub, hT⟩ ↦ ⟨T, List.length_pos_iff.mp (hlen ▸ hm), hlen, hsub, hT⟩⟩

@[simp] theorem isDoublyWeightedZeroSum_nil (A B : Set R) :
    IsDoublyWeightedZeroSum A B ([] : List M) :=
  ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp, by simp⟩

@[simp] theorem isDoublyWeightedZeroSum_empty_left {B : Set R} {S : List M} :
    IsDoublyWeightedZeroSum (∅ : Set R) B S ↔ S = [] := by
  rcases eq_or_ne S [] with rfl | hne
  · simp
  · exact ⟨fun ⟨_, _, ha, _, _, _⟩ ↦ (ha ⟨0, List.length_pos_iff.mpr hne⟩).elim,
      fun h ↦ (hne h).elim⟩

@[simp] theorem isDoublyWeightedZeroSum_empty_right {A : Set R} {S : List M} :
    IsDoublyWeightedZeroSum A (∅ : Set R) S ↔ S = [] := by
  rcases eq_or_ne S [] with rfl | hne
  · simp
  · exact ⟨fun ⟨_, _, _, hb, _, _⟩ ↦ (hb ⟨0, List.length_pos_iff.mpr hne⟩).elim,
      fun h ↦ (hne h).elim⟩

@[simp] theorem isDoublyWeightedZeroSum_singleton {A B : Set R} {x : M} :
    IsDoublyWeightedZeroSum A B [x] ↔ ∃ a ∈ A, ∃ b ∈ B, a • x = 0 ∧ b * a = 0 :=
  ⟨fun ⟨a, b, ha, hb, hsum, hscal⟩ ↦
    ⟨a 0, ha 0, b 0, hb 0, by simpa using hsum, by simpa using hscal⟩,
   fun ⟨a, ha, b, hb, hax, hba⟩ ↦
    ⟨fun _ ↦ a, fun _ ↦ b, fun _ ↦ ha, fun _ ↦ hb, by simpa using hax, by simpa using hba⟩⟩

@[simp] theorem isDoublyWeightedZeroSum_pair {A B : Set R} {x y : M} :
    IsDoublyWeightedZeroSum A B [x, y] ↔
      ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ b₁ ∈ B, ∃ b₂ ∈ B,
        a₁ • x + a₂ • y = 0 ∧ b₁ * a₁ + b₂ * a₂ = 0 := by
  refine ⟨fun ⟨a, b, ha, hb, hsum, hscal⟩ ↦ ⟨a 0, ha 0, a 1, ha 1, b 0, hb 0, b 1, hb 1,
    by simpa [Fin.sum_univ_two] using hsum, by simpa [Fin.sum_univ_two] using hscal⟩, ?_⟩
  rintro ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, hsum, hscal⟩
  refine ⟨![a₁, a₂], ![b₁, b₂], fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_,
    by simpa [Fin.sum_univ_two] using hsum, by simpa [Fin.sum_univ_two] using hscal⟩
  · simp only [List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | i <;> [exact ha₁; exact ha₂; omega]
  · simp only [List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | i <;> [exact hb₁; exact hb₂; omega]

@[simp] theorem not_hasDoublyWeightedZeroSumSubseq_nil (A B : Set R) :
    ¬ HasDoublyWeightedZeroSumSubseq A B ([] : List M) :=
  fun ⟨_, hne, hsub, _⟩ ↦ hne (List.sublist_nil.mp hsub)

@[simp] theorem not_hasDoublyWeightedZeroSumSubseq_empty_left (B : Set R) (S : List M) :
    ¬ HasDoublyWeightedZeroSumSubseq (∅ : Set R) B S :=
  fun ⟨_, hne, _, hT⟩ ↦ hne (isDoublyWeightedZeroSum_empty_left.mp hT)

@[simp] theorem not_hasDoublyWeightedZeroSumSubseq_empty_right (A : Set R) (S : List M) :
    ¬ HasDoublyWeightedZeroSumSubseq A (∅ : Set R) S :=
  fun ⟨_, hne, _, hT⟩ ↦ hne (isDoublyWeightedZeroSum_empty_right.mp hT)

@[simp] theorem hasDoublyWeightedZeroSumSubseq_singleton {A B : Set R} {x : M} :
    HasDoublyWeightedZeroSumSubseq A B [x] ↔ ∃ a ∈ A, ∃ b ∈ B, a • x = 0 ∧ b * a = 0 := by
  refine ⟨fun ⟨T, hne, hsub, hT⟩ ↦ ?_,
    fun h ↦ ⟨[x], by simp, List.Sublist.refl _, isDoublyWeightedZeroSum_singleton.mpr h⟩⟩
  rcases List.sublist_singleton.mp hsub with rfl | rfl
  · exact (hne rfl).elim
  · exact isDoublyWeightedZeroSum_singleton.mp hT

@[simp] theorem not_hasDoublyWeightedConsecZeroSum_nil (A B : Set R) :
    ¬ HasDoublyWeightedConsecZeroSum A B ([] : List M) :=
  fun ⟨_, hne, hinf, _⟩ ↦ hne (List.sublist_nil.mp hinf.sublist)

@[simp] theorem not_hasDoublyWeightedConsecZeroSum_empty_left (B : Set R) (S : List M) :
    ¬ HasDoublyWeightedConsecZeroSum (∅ : Set R) B S :=
  fun ⟨_, hne, _, hT⟩ ↦ hne (isDoublyWeightedZeroSum_empty_left.mp hT)

@[simp] theorem not_hasDoublyWeightedConsecZeroSum_empty_right (A : Set R) (S : List M) :
    ¬ HasDoublyWeightedConsecZeroSum A (∅ : Set R) S :=
  fun ⟨_, hne, _, hT⟩ ↦ hne (isDoublyWeightedZeroSum_empty_right.mp hT)

@[simp] theorem hasDoublyWeightedConsecZeroSum_singleton {A B : Set R} {x : M} :
    HasDoublyWeightedConsecZeroSum A B [x] ↔ ∃ a ∈ A, ∃ b ∈ B, a • x = 0 ∧ b * a = 0 := by
  refine ⟨fun ⟨T, hne, hinf, hT⟩ ↦ ?_,
    fun h ↦ ⟨[x], by simp, List.infix_refl _, isDoublyWeightedZeroSum_singleton.mpr h⟩⟩
  rcases (List.infix_singleton_iff T x).mp hinf with rfl | rfl
  · exact (hne rfl).elim
  · exact isDoublyWeightedZeroSum_singleton.mp hT

@[simp] theorem not_hasDoublyWeightedZeroSumSubseqOfLength_nil (A B : Set R) (m : ℕ) :
    ¬ HasDoublyWeightedZeroSumSubseqOfLength A B m ([] : List M) :=
  fun ⟨_, hne, _, hsub, _⟩ ↦ hne (List.sublist_nil.mp hsub)

@[simp] theorem not_hasDoublyWeightedZeroSumSubseqOfLength_zero (A B : Set R) (S : List M) :
    ¬ HasDoublyWeightedZeroSumSubseqOfLength A B 0 S :=
  fun ⟨_, hne, hlen, _, _⟩ ↦ hne (List.length_eq_zero_iff.mp hlen)

@[simp] theorem not_hasDoublyWeightedZeroSumSubseqOfLength_empty_left (B : Set R) (m : ℕ)
    (S : List M) : ¬ HasDoublyWeightedZeroSumSubseqOfLength (∅ : Set R) B m S :=
  fun ⟨_, hne, _, _, hT⟩ ↦ hne (isDoublyWeightedZeroSum_empty_left.mp hT)

@[simp] theorem not_hasDoublyWeightedZeroSumSubseqOfLength_empty_right (A : Set R) (m : ℕ)
    (S : List M) : ¬ HasDoublyWeightedZeroSumSubseqOfLength A (∅ : Set R) m S :=
  fun ⟨_, hne, _, _, hT⟩ ↦ hne (isDoublyWeightedZeroSum_empty_right.mp hT)

@[simp] theorem hasDoublyWeightedZeroSumSubseqOfLength_singleton {A B : Set R} {m : ℕ} {x : M} :
    HasDoublyWeightedZeroSumSubseqOfLength A B m [x] ↔
      m = 1 ∧ ∃ a ∈ A, ∃ b ∈ B, a • x = 0 ∧ b * a = 0 := by
  refine ⟨fun ⟨T, hne, hlen, hsub, hT⟩ ↦ ?_, fun ⟨hm, h⟩ ↦
    ⟨[x], by simp, hm.symm, List.Sublist.refl _, isDoublyWeightedZeroSum_singleton.mpr h⟩⟩
  rcases List.sublist_singleton.mp hsub with rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨hlen.symm, isDoublyWeightedZeroSum_singleton.mp hT⟩

@[simp] theorem not_hasWeightedZeroSumSubseqOfLength_nil (A : Set R) (m : ℕ) :
    ¬ HasWeightedZeroSumSubseqOfLength A m ([] : List M) :=
  fun ⟨_, hne, _, hsub, _⟩ ↦ hne (List.sublist_nil.mp hsub)

@[simp] theorem not_hasWeightedZeroSumSubseqOfLength_zero (A : Set R) (S : List M) :
    ¬ HasWeightedZeroSumSubseqOfLength A 0 S :=
  fun ⟨_, hne, hlen, _, _⟩ ↦ hne (List.length_eq_zero_iff.mp hlen)

@[simp] theorem not_hasWeightedZeroSumSubseqOfLength_empty (m : ℕ) (S : List M) :
    ¬ HasWeightedZeroSumSubseqOfLength (∅ : Set R) m S :=
  fun ⟨_, hne, _, _, hT⟩ ↦ hne (List.isWeightedZeroSum_empty.mp hT)

@[simp] theorem hasWeightedZeroSumSubseqOfLength_singleton {A : Set R} {m : ℕ} {x : M} :
    HasWeightedZeroSumSubseqOfLength A m [x] ↔ m = 1 ∧ ∃ a ∈ A, a • x = 0 := by
  refine ⟨fun ⟨T, hne, hlen, hsub, hT⟩ ↦ ?_, fun ⟨hm, h⟩ ↦
    ⟨[x], by simp, hm.symm, List.Sublist.refl _, List.isWeightedZeroSum_singleton.mpr h⟩⟩
  rcases List.sublist_singleton.mp hsub with rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨hlen.symm, List.isWeightedZeroSum_singleton.mp hT⟩

/-- Specializing $B = \{0\}$ recovers single-weight zero-sum sequences. -/
@[simp] theorem isDoublyWeightedZeroSum_singleton_zero_right {A : Set R} {S : List M} :
    IsDoublyWeightedZeroSum A ({0} : Set R) S ↔ S.IsWeightedZeroSum A := by
  rw [isDoublyWeightedZeroSum_iff, List.isWeightedZeroSum_iff]
  exact ⟨fun ⟨a, _, ha, _, hsum, _⟩ ↦ ⟨a, ha, hsum⟩,
    fun ⟨a, ha, hsum⟩ ↦ ⟨a, fun _ ↦ 0, ha, fun _ ↦ Set.mem_singleton 0, hsum, by simp⟩⟩

@[simp] theorem hasDoublyWeightedZeroSumSubseq_singleton_zero_right {A : Set R} {S : List M} :
    HasDoublyWeightedZeroSumSubseq A ({0} : Set R) S ↔ S.HasWeightedZeroSumSubseq A := by
  simp only [hasDoublyWeightedZeroSumSubseq_iff, List.hasWeightedZeroSumSubseq_iff,
    isDoublyWeightedZeroSum_singleton_zero_right]

@[simp] theorem hasDoublyWeightedConsecZeroSum_singleton_zero_right {A : Set R} {S : List M} :
    HasDoublyWeightedConsecZeroSum A ({0} : Set R) S ↔ S.HasWeightedConsecZeroSum A := by
  simp only [hasDoublyWeightedConsecZeroSum_iff, List.hasWeightedConsecZeroSum_iff,
    isDoublyWeightedZeroSum_singleton_zero_right]

@[simp] theorem hasDoublyWeightedZeroSumSubseqOfLength_singleton_zero_right {A : Set R} {m : ℕ}
    {S : List M} :
    HasDoublyWeightedZeroSumSubseqOfLength A ({0} : Set R) m S ↔
      HasWeightedZeroSumSubseqOfLength A m S := by
  simp only [hasDoublyWeightedZeroSumSubseqOfLength_iff, hasWeightedZeroSumSubseqOfLength_iff,
    isDoublyWeightedZeroSum_singleton_zero_right]

/-- For unit weight set $A = \{1\}$, a length-$m$ weighted zero-sum subsequence is a nonempty
length-$m$ zero-sum sublist. -/
theorem hasWeightedZeroSumSubseqOfLength_singleton_one {m : ℕ} {S : List M} :
    HasWeightedZeroSumSubseqOfLength ({1} : Set R) m S ↔
      ∃ T : List M, T ≠ [] ∧ T.length = m ∧ T <+ S ∧ T.sum = 0 := by
  simp only [hasWeightedZeroSumSubseqOfLength_iff, List.isWeightedZeroSum_singleton_one]

/-- Characterization of $(A, \{1\})$-weighted zero-sum sequences via a single weight tuple $a$
whose entries lie in $A$, sum to $0$ in $R$, and give $\sum_i a_i \cdot S_i = 0$ in $M$. -/
theorem isDoublyWeightedZeroSum_singleton_one_right {A : Set R} {S : List M} :
    IsDoublyWeightedZeroSum A ({1} : Set R) S ↔
      ∃ a : Fin S.length → R, (∀ i, a i ∈ A) ∧
        (∑ i : Fin S.length, a i • S[i] = 0) ∧ (∑ i : Fin S.length, a i = 0) := by
  rw [isDoublyWeightedZeroSum_iff]
  exact ⟨fun ⟨a, b, ha, hb, hsum, hscal⟩ ↦
      ⟨a, ha, hsum, by simpa [fun i ↦ Set.mem_singleton_iff.mp (hb i)] using hscal⟩,
    fun ⟨a, ha, hsum, hscal⟩ ↦
      ⟨a, fun _ ↦ 1, ha, fun _ ↦ Set.mem_singleton 1, hsum, by simpa using hscal⟩⟩

/-- Characterization of $(\{1\}, \{1\})$-weighted zero-sum sequences via `S.sum = 0` and
`(S.length : R) = 0`. -/
theorem isDoublyWeightedZeroSum_singleton_one_both {S : List M} :
    IsDoublyWeightedZeroSum ({1} : Set R) ({1} : Set R) S ↔ S.sum = 0 ∧ (S.length : R) = 0 := by
  rw [isDoublyWeightedZeroSum_singleton_one_right]
  refine ⟨fun ⟨a, ha, hsum, hscal⟩ ↦ ?_, fun ⟨hsum, hlen⟩ ↦
    ⟨fun _ ↦ 1, fun _ ↦ Set.mem_singleton 1,
      by simpa [Fin.sum_univ_getElem] using hsum, by simpa using hlen⟩⟩
  have ha1 : ∀ i, a i = 1 := fun i ↦ Set.mem_singleton_iff.mp (ha i)
  exact ⟨by simpa [ha1, Fin.sum_univ_getElem] using hsum, by simpa [ha1] using hscal⟩

/-- Every $(A, B)$-weighted zero-sum sequence is an $A$-weighted zero-sum sequence. -/
theorem IsDoublyWeightedZeroSum.isWeightedZeroSum {A B : Set R} {S : List M}
    (hS : IsDoublyWeightedZeroSum A B S) : S.IsWeightedZeroSum A :=
  let ⟨a, _, ha, _, hsum, _⟩ := hS; List.isWeightedZeroSum_iff.mpr ⟨a, ha, hsum⟩

theorem IsDoublyWeightedZeroSum.mono {A₁ A₂ B₁ B₂ : Set R} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂)
    {S : List M} (hS : IsDoublyWeightedZeroSum A₁ B₁ S) : IsDoublyWeightedZeroSum A₂ B₂ S :=
  let ⟨a, b, ha, hb, hsum, hscal⟩ := hS
  ⟨a, b, fun i ↦ hA (ha i), fun i ↦ hB (hb i), hsum, hscal⟩

theorem HasDoublyWeightedZeroSumSubseq.mono_weights {A₁ A₂ B₁ B₂ : Set R} (hA : A₁ ⊆ A₂)
    (hB : B₁ ⊆ B₂) {S : List M} (hS : HasDoublyWeightedZeroSumSubseq A₁ B₁ S) :
    HasDoublyWeightedZeroSumSubseq A₂ B₂ S :=
  let ⟨T, hne, hsub, hT⟩ := hS; ⟨T, hne, hsub, hT.mono hA hB⟩

theorem HasDoublyWeightedConsecZeroSum.mono_weights {A₁ A₂ B₁ B₂ : Set R} (hA : A₁ ⊆ A₂)
    (hB : B₁ ⊆ B₂) {S : List M} (hS : HasDoublyWeightedConsecZeroSum A₁ B₁ S) :
    HasDoublyWeightedConsecZeroSum A₂ B₂ S :=
  let ⟨T, hne, hinf, hT⟩ := hS; ⟨T, hne, hinf, hT.mono hA hB⟩

theorem HasDoublyWeightedZeroSumSubseqOfLength.mono_weights {A₁ A₂ B₁ B₂ : Set R} (hA : A₁ ⊆ A₂)
    (hB : B₁ ⊆ B₂) {m : ℕ} {S : List M}
    (hS : HasDoublyWeightedZeroSumSubseqOfLength A₁ B₁ m S) :
    HasDoublyWeightedZeroSumSubseqOfLength A₂ B₂ m S :=
  let ⟨T, hne, hlen, hsub, hT⟩ := hS; ⟨T, hne, hlen, hsub, hT.mono hA hB⟩

theorem HasWeightedZeroSumSubseqOfLength.mono_weights {A₁ A₂ : Set R} (hA : A₁ ⊆ A₂) {m : ℕ}
    {S : List M} (hS : HasWeightedZeroSumSubseqOfLength A₁ m S) :
    HasWeightedZeroSumSubseqOfLength A₂ m S :=
  let ⟨T, hne, hlen, hsub, hT⟩ := hS; ⟨T, hne, hlen, hsub, hT.mono hA⟩

theorem HasDoublyWeightedZeroSumSubseq.mono {A B : Set R} {S₁ S₂ : List M} (h : S₁ <+ S₂)
    (hS₁ : HasDoublyWeightedZeroSumSubseq A B S₁) : HasDoublyWeightedZeroSumSubseq A B S₂ :=
  let ⟨T, hne, hsub, hT⟩ := hS₁; ⟨T, hne, hsub.trans h, hT⟩

theorem HasDoublyWeightedConsecZeroSum.mono {A B : Set R} {S₁ S₂ : List M} (h : S₁ <:+: S₂)
    (hS₁ : HasDoublyWeightedConsecZeroSum A B S₁) : HasDoublyWeightedConsecZeroSum A B S₂ :=
  let ⟨T, hne, hinf, hT⟩ := hS₁; ⟨T, hne, hinf.trans h, hT⟩

theorem HasDoublyWeightedZeroSumSubseqOfLength.mono {A B : Set R} {m : ℕ} {S₁ S₂ : List M}
    (h : S₁ <+ S₂) (hS₁ : HasDoublyWeightedZeroSumSubseqOfLength A B m S₁) :
    HasDoublyWeightedZeroSumSubseqOfLength A B m S₂ :=
  let ⟨T, hne, hlen, hsub, hT⟩ := hS₁; ⟨T, hne, hlen, hsub.trans h, hT⟩

theorem HasWeightedZeroSumSubseqOfLength.mono {A : Set R} {m : ℕ} {S₁ S₂ : List M} (h : S₁ <+ S₂)
    (hS₁ : HasWeightedZeroSumSubseqOfLength A m S₁) :
    HasWeightedZeroSumSubseqOfLength A m S₂ :=
  let ⟨T, hne, hlen, hsub, hT⟩ := hS₁; ⟨T, hne, hlen, hsub.trans h, hT⟩

theorem HasDoublyWeightedConsecZeroSum.hasDoublyWeightedZeroSumSubseq {A B : Set R} {S : List M}
    (h : HasDoublyWeightedConsecZeroSum A B S) : HasDoublyWeightedZeroSumSubseq A B S :=
  let ⟨T, hne, hinf, hT⟩ := h; ⟨T, hne, hinf.sublist, hT⟩

theorem HasDoublyWeightedZeroSumSubseqOfLength.hasDoublyWeightedZeroSumSubseq {A B : Set R}
    {m : ℕ} {S : List M} (h : HasDoublyWeightedZeroSumSubseqOfLength A B m S) :
    HasDoublyWeightedZeroSumSubseq A B S :=
  let ⟨T, hne, _, hsub, hT⟩ := h; ⟨T, hne, hsub, hT⟩

theorem HasDoublyWeightedZeroSumSubseqOfLength.isWeighted {A B : Set R} {m : ℕ} {S : List M}
    (h : HasDoublyWeightedZeroSumSubseqOfLength A B m S) :
    HasWeightedZeroSumSubseqOfLength A m S :=
  let ⟨T, hne, hlen, hsub, hT⟩ := h; ⟨T, hne, hlen, hsub, hT.isWeightedZeroSum⟩

theorem HasWeightedZeroSumSubseqOfLength.hasWeightedZeroSumSubseq {A : Set R} {m : ℕ} {S : List M}
    (h : HasWeightedZeroSumSubseqOfLength A m S) : S.HasWeightedZeroSumSubseq A :=
  let ⟨T, hne, _, hsub, hT⟩ := h; List.hasWeightedZeroSumSubseq_iff.mpr ⟨T, hne, hsub, hT⟩

theorem HasDoublyWeightedZeroSumSubseq.hasWeightedZeroSumSubseq {A B : Set R} {S : List M}
    (h : HasDoublyWeightedZeroSumSubseq A B S) : S.HasWeightedZeroSumSubseq A :=
  let ⟨T, hne, hsub, hT⟩ := h
  List.hasWeightedZeroSumSubseq_iff.mpr ⟨T, hne, hsub, hT.isWeightedZeroSum⟩

theorem HasDoublyWeightedConsecZeroSum.hasWeightedConsecZeroSum {A B : Set R} {S : List M}
    (h : HasDoublyWeightedConsecZeroSum A B S) : S.HasWeightedConsecZeroSum A :=
  let ⟨T, hne, hinf, hT⟩ := h
  List.hasWeightedConsecZeroSum_iff.mpr ⟨T, hne, hinf, hT.isWeightedZeroSum⟩

theorem HasDoublyWeightedZeroSumSubseqOfLength.le_length {A B : Set R} {m : ℕ} {S : List M}
    (h : HasDoublyWeightedZeroSumSubseqOfLength A B m S) : m ≤ S.length :=
  let ⟨_, _, hlen, hsub, _⟩ := h; hlen ▸ hsub.length_le

theorem HasWeightedZeroSumSubseqOfLength.le_length {A : Set R} {m : ℕ} {S : List M}
    (h : HasWeightedZeroSumSubseqOfLength A m S) : m ≤ S.length :=
  let ⟨_, _, hlen, hsub, _⟩ := h; hlen ▸ hsub.length_le

/-- Concatenation of two $(A, B)$-weighted zero-sum sequences is an $(A, B)$-weighted zero-sum
sequence. -/
theorem IsDoublyWeightedZeroSum.append {A B : Set R} {S₁ S₂ : List M}
    (h₁ : IsDoublyWeightedZeroSum A B S₁) (h₂ : IsDoublyWeightedZeroSum A B S₂) :
    IsDoublyWeightedZeroSum A B (S₁ ++ S₂) := by
  rcases h₁ with ⟨a₁, b₁, ha₁, hb₁, hsum₁, hscal₁⟩
  rcases h₂ with ⟨a₂, b₂, ha₂, hb₂, hsum₂, hscal₂⟩
  have hlen : ∀ i : Fin (S₁ ++ S₂).length, i.1 < S₁.length + S₂.length := fun i ↦
    by simpa [List.length_append] using i.2
  let a : Fin (S₁ ++ S₂).length → R := fun i ↦
    if h : i.1 < S₁.length then a₁ ⟨i.1, h⟩ else a₂ ⟨i.1 - S₁.length, by have := hlen i; omega⟩
  let b : Fin (S₁ ++ S₂).length → R := fun i ↦
    if h : i.1 < S₁.length then b₁ ⟨i.1, h⟩ else b₂ ⟨i.1 - S₁.length, by have := hlen i; omega⟩
  refine ⟨a, b,
    fun i ↦ by by_cases hi : i.1 < S₁.length <;> simp [a, hi, ha₁, ha₂],
    fun i ↦ by by_cases hi : i.1 < S₁.length <;> simp [b, hi, hb₁, hb₂], ?_, ?_⟩
  · rw [sum_fin_list_append S₁ S₂ (fun i ↦ a i • (S₁ ++ S₂)[i])]
    have hl : ∑ i : Fin S₁.length, a ((Fin.castAdd S₂.length i).cast List.length_append.symm) •
        (S₁ ++ S₂)[(Fin.castAdd S₂.length i).cast List.length_append.symm] =
        ∑ i : Fin S₁.length, a₁ i • S₁[i] :=
      Finset.sum_congr rfl fun i _ ↦ by simp [a, i.2, List.getElem_append_left]
    have hr : ∑ j : Fin S₂.length, a ((Fin.natAdd S₁.length j).cast List.length_append.symm) •
        (S₁ ++ S₂)[(Fin.natAdd S₁.length j).cast List.length_append.symm] =
        ∑ j : Fin S₂.length, a₂ j • S₂[j] :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hn : ¬ (S₁.length + j.1 < S₁.length) := by omega
        simp [a, hn, List.getElem_append_right]
    rw [hl, hr, hsum₁, hsum₂, add_zero]
  · rw [sum_fin_list_append S₁ S₂ (fun i ↦ b i * a i)]
    have hl : ∑ i : Fin S₁.length,
        b ((Fin.castAdd S₂.length i).cast List.length_append.symm) *
          a ((Fin.castAdd S₂.length i).cast List.length_append.symm) =
        ∑ i : Fin S₁.length, b₁ i * a₁ i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [a, b, i.2]
    have hr : ∑ j : Fin S₂.length,
        b ((Fin.natAdd S₁.length j).cast List.length_append.symm) *
          a ((Fin.natAdd S₁.length j).cast List.length_append.symm) =
        ∑ j : Fin S₂.length, b₂ j * a₂ j :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hn : ¬ (S₁.length + j.1 < S₁.length) := by omega
        simp [a, b, hn]
    rw [hl, hr, hscal₁, hscal₂, add_zero]

/-- Permutation preservation of $(A, B)$-weighted zero-sum sequences. -/
theorem IsDoublyWeightedZeroSum.perm {A B : Set R} {S₁ S₂ : List M} (hp : S₁.Perm S₂)
    (hS₁ : IsDoublyWeightedZeroSum A B S₁) : IsDoublyWeightedZeroSum A B S₂ := by
  rcases exists_fin_equiv_of_perm hp with ⟨σ, hσ⟩
  rcases hS₁ with ⟨a, b, ha, hb, hsum, hscal⟩
  refine ⟨fun j ↦ a (σ.symm j), fun j ↦ b (σ.symm j),
    fun j ↦ ha (σ.symm j), fun j ↦ hb (σ.symm j), ?_, ?_⟩
  · refine (Fintype.sum_equiv σ.symm _ (fun i ↦ a i • S₁[i]) fun j ↦ ?_).trans hsum
    obtain ⟨i, rfl⟩ := σ.surjective j; simp [hσ i]
  · exact (Fintype.sum_equiv σ.symm _ (fun i ↦ b i * a i) fun _ ↦ by simp).trans hscal

/-- Permutation invariance of `IsDoublyWeightedZeroSum`. -/
theorem isDoublyWeightedZeroSum_perm_iff {A B : Set R} {S₁ S₂ : List M} (hp : S₁.Perm S₂) :
    IsDoublyWeightedZeroSum A B S₁ ↔ IsDoublyWeightedZeroSum A B S₂ :=
  ⟨fun h ↦ h.perm hp, fun h ↦ h.perm hp.symm⟩

/-- Permutation invariance of `List.IsWeightedZeroSum`. -/
theorem isWeightedZeroSum_perm_iff {A : Set R} {S₁ S₂ : List M} (hp : S₁.Perm S₂) :
    S₁.IsWeightedZeroSum A ↔ S₂.IsWeightedZeroSum A := by
  rw [← isDoublyWeightedZeroSum_singleton_zero_right,
    ← isDoublyWeightedZeroSum_singleton_zero_right, isDoublyWeightedZeroSum_perm_iff hp]

/-- Extracting an order-preserving $(A, B)$-weighted zero-sum sublist from a nonempty subperm. -/
theorem hasDoublyWeightedZeroSumSubseq_of_subperm {A B : Set R} {L S : List M} (hne : L ≠ [])
    (hsub : L.Subperm S) (hL : IsDoublyWeightedZeroSum A B L) :
    HasDoublyWeightedZeroSumSubseq A B S := by
  rcases hsub with ⟨T, hp, hTS⟩
  exact ⟨T, List.length_pos_iff.mp (hp.length_eq ▸ List.length_pos_iff.mpr hne), hTS,
    hL.perm hp.symm⟩

/-- Extracting an order-preserving $(A, B)$-weighted zero-sum sublist of fixed length from a
nonempty subperm. -/
theorem hasDoublyWeightedZeroSumSubseqOfLength_of_subperm {A B : Set R} {L S : List M}
    (hne : L ≠ []) (hsub : L.Subperm S) (hL : IsDoublyWeightedZeroSum A B L) :
    HasDoublyWeightedZeroSumSubseqOfLength A B L.length S := by
  rcases hsub with ⟨T, hp, hTS⟩
  exact ⟨T, List.length_pos_iff.mp (hp.length_eq ▸ List.length_pos_iff.mpr hne), hp.length_eq,
    hTS, hL.perm hp.symm⟩

/-- Extracting an order-preserving $A$-weighted zero-sum sublist of fixed length from a nonempty
subperm. -/
theorem hasWeightedZeroSumSubseqOfLength_of_subperm {A : Set R} {L S : List M} (hne : L ≠ [])
    (hsub : L.Subperm S) (hL : L.IsWeightedZeroSum A) :
    HasWeightedZeroSumSubseqOfLength A L.length S := by
  rw [← hasDoublyWeightedZeroSumSubseqOfLength_singleton_zero_right]
  exact hasDoublyWeightedZeroSumSubseqOfLength_of_subperm hne hsub
    (isDoublyWeightedZeroSum_singleton_zero_right.mpr hL)

/-- Extracting an order-preserving $(A, B)$-weighted zero-sum sublist of `S` from an index subset
`U : Finset (Fin S.length)` carrying valid weights and vanishing sums. -/
theorem exists_sublist_of_finset_isDoublyWeightedZeroSum {A B : Set R} {S : List M}
    (U : Finset (Fin S.length)) (a b : Fin S.length → R) (ha : ∀ i ∈ U, a i ∈ A)
    (hb : ∀ i ∈ U, b i ∈ B) (hsum : ∑ i ∈ U, a i • S[i] = 0)
    (hscal : ∑ i ∈ U, b i * a i = 0) :
    ∃ T : List M, T.length = U.card ∧ T <+ S ∧ IsDoublyWeightedZeroSum A B T := by
  classical
  let idxList : List (Fin S.length) := (List.finRange S.length).filter (fun i ↦ decide (i ∈ U))
  have hnodup : idxList.Nodup := (List.nodup_finRange S.length).filter _
  have hmem : ∀ i : Fin S.length, i ∈ idxList ↔ i ∈ U := fun i ↦ by simp [idxList]
  have hcoe : (idxList : Multiset (Fin S.length)) = U.val :=
    (Multiset.Nodup.ext (Multiset.coe_nodup.mpr hnodup) U.nodup).mpr
      (fun i ↦ by simpa using hmem i)
  let T : List M := idxList.map (fun i ↦ S[i])
  have hTlen : T.length = U.card := by simpa [T] using congrArg Multiset.card hcoe
  have hmap_finRange : (List.finRange S.length).map (fun i ↦ S[i]) = S := by
    rw [← List.ofFn_eq_map]; exact List.ofFn_getElem
  have hTsub : T <+ S := by
    simpa [T, hmap_finRange] using
      (List.filter_sublist (p := fun i ↦ decide (i ∈ U)) (l := List.finRange S.length)).map
        (fun i ↦ S[i])
  refine ⟨T, hTlen, hTsub, ?_⟩
  let a' : Fin T.length → R := fun r ↦ a (idxList[r.1]'(by simpa [T] using r.2))
  let b' : Fin T.length → R := fun r ↦ b (idxList[r.1]'(by simpa [T] using r.2))
  have hidx_mem : ∀ r : Fin T.length, idxList[r.1]'(by simpa [T] using r.2) ∈ U := fun r ↦
    (hmem _).mp (List.getElem_mem _)
  refine ⟨a', b', fun r ↦ ha _ (hidx_mem r), fun r ↦ hb _ (hidx_mem r), ?_, ?_⟩
  · have hsum_eq : ∑ r : Fin T.length, a' r • T[r] =
        ∑ r : Fin idxList.length, a idxList[r] • S[idxList[r]] :=
      (Fintype.sum_equiv (finCongr (by simp [T])) _ _ fun r ↦ by simp [T, a']).symm
    rw [hsum_eq, sum_fin_getElem_eq_map_sum idxList (fun i ↦ a i • S[i]), ← Multiset.sum_coe,
      ← Multiset.map_coe, hcoe]
    exact hsum
  · have hscal_eq : ∑ r : Fin T.length, b' r * a' r =
        ∑ r : Fin idxList.length, b idxList[r] * a idxList[r] :=
      (Fintype.sum_equiv (finCongr (by simp [T])) _ _ fun r ↦ by simp [T, a', b']).symm
    rw [hscal_eq, sum_fin_getElem_eq_map_sum idxList (fun i ↦ b i * a i), ← Multiset.sum_coe,
      ← Multiset.map_coe, hcoe]
    exact hscal

/-- Extracting an order-preserving $A$-weighted zero-sum sublist of `S` from an index subset
`U : Finset (Fin S.length)` carrying valid weights and vanishing sum. -/
theorem exists_sublist_of_finset_isWeightedZeroSum {A : Set R} {S : List M}
    (U : Finset (Fin S.length)) (a : Fin S.length → R) (ha : ∀ i ∈ U, a i ∈ A)
    (hsum : ∑ i ∈ U, a i • S[i] = 0) :
    ∃ T : List M, T.length = U.card ∧ T <+ S ∧ T.IsWeightedZeroSum A := by
  rcases exists_sublist_of_finset_isDoublyWeightedZeroSum U a (fun _ ↦ (0 : R)) ha
    (fun _ _ ↦ Set.mem_singleton 0) hsum (by simp) with ⟨T, hlen, hsub, hT⟩
  exact ⟨T, hlen, hsub, hT.isWeightedZeroSum⟩

end Predicates

end Papers.arxiv_2603_07251
