module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Testart, "On minimal
   pattern-containing inversion sequences", arXiv:2602.12130, https://arxiv.org/abs/2602.12130.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Permutation.Subexceedant
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.GetD

import Mathlib.Algebra.BigOperators.Fin

/-!
# Inversion Sequences, Cayley Permutations, Pattern Containment, and Sequence Statistics

This module establishes the foundational definitions and basic lemmas from Sections 1 and 2 of
Benjamin Testart, *On minimal pattern-containing inversion sequences* (`arXiv:2602.12130`):

- **Inversion sequences and Cayley permutations**: `IsInvSeq`, `InvSeq`,
  `invSeqEquivSubexceedant`, `card_invSeq`, `IsCayleyPerm`, `CayleyPerm`, `IsPerm`, `seqMax`,
  `seqPow`.
- **Pattern containment and avoidance**: `IsPatternOccurrence`, `ContainsPattern`,
  `AvoidsPattern`, `AvoidsSet`, preorder and partial-order properties, Kotsireas–Mansour–Yildirim
  `kmyPrefixSet`, and the paper's counterexample `[0, 0, 2, 1]` to Claim 1.
- **Sequence statistics and reduction**: `distCount`, maximum diagonal difference `mdd`,
  sequence reduction `red`, and saturated positions `satPositions`, along with all properties
  stated in Section 2 and Figure 1.

## Main declarations

- `IsInvSeq`, `InvSeq`, `invSeqEquivSubexceedant`, `card_invSeq`, `IsCayleyPerm`, `CayleyPerm`,
  `IsPerm`: canonical carriers for inversion sequences, Cayley permutations, and permutations.
- `IsPatternOccurrence`, `ContainsPattern`, `AvoidsPattern`, `AvoidsSet`: pattern containment and
  avoidance.
- `kmyPrefixSet`, `kmyPrefixSet_one_zero`, `claim1_counterexample`, `claim1_false`: KMY
  construction and refutation of Claim 1.
- `distCount`, `mdd`, `mdd_eq_zero_iff_isInvSeq`, `mdd_append`: distinct-value count and maximum
  diagonal difference.
- `red`, `red_getElem_le`, `mdd_red_le`, `isInvSeq_red`, `distCount_red`, `isCayleyPerm_red`,
  `eq_red_of_isCayleyPerm_containsPattern`, `containsPattern_red_iff`: sequence reduction.
- `satPositions`, `lt_of_mem_satPositions`, `not_saturated_max_witness`,
  `isInvSeq_eraseIdx_iff_satPositions_le`: saturated entries and deletion criterion.

## Source correspondence

- `main.tex` (Sections 1 and 2, ):
  - Section 1.1: `IsInvSeq`, `InvSeq`, `invSeqEquivSubexceedant`, `IsCayleyPerm`, `CayleyPerm`,
    `IsPerm`, `IsPatternOccurrence`, `ContainsPattern`, `AvoidsPattern`, `AvoidsSet`,
    `example_497416`, `example_0021401`.
  - Section 1.2: `kmyPrefixSet`, `kmyPrefixSet_one_zero`, `claim1_counterexample`,
    `claim1_false`.
  - Section 2: `containsPattern_refl`,
    `containsPattern_trans`, `length_le_of_containsPattern`,
    `eq_of_containsPattern_of_length_eq`, `length_lt_of_containsPattern_not_containsPattern`,
    `seqPow`, `distCount`, `mdd`, `mdd_eq_zero_iff_isInvSeq`, `mdd_append`,
    `fig_mdd_reduction_left_witness`, `red`, `red_getElem_le`, `mdd_red_le`, `isInvSeq_red`,
    `distCount_red`, `isCayleyPerm_red`, `eq_red_of_isCayleyPerm_containsPattern`,
    `containsPattern_red_iff`, `containsPattern_iff_exists_subseq_red`,
    `fig_mdd_reduction_right_witness`, `satPositions`, `satPositions_nonempty`,
    `lt_of_mem_satPositions`, `not_saturated_max_witness`,
    `isInvSeq_eraseIdx_iff_satPositions_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12130

/-! ### Inversion Sequences and Cayley Permutations -/

/-- A sequence of natural numbers `σ` is an *inversion sequence* if `σ[i] ≤ i` for every index
`i < σ.length` (corresponding to `σ_i ∈ {0, ..., i - 1}` in 1-indexed notation). -/
def IsInvSeq (σ : List ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i < σ.length), σ[i] ≤ i

/-- Definitional unfolding of `IsInvSeq`. -/
theorem isInvSeq_def (σ : List ℕ) :
    IsInvSeq σ ↔ ∀ (i : ℕ) (hi : i < σ.length), σ[i] ≤ i := Iff.rfl

instance instDecidableIsInvSeq (σ : List ℕ) : Decidable (IsInvSeq σ) :=
  decidable_of_iff (∀ i : Fin σ.length, σ[i.1] ≤ i.1)
    ⟨fun h ↦ (isInvSeq_def σ).mpr fun i hi ↦ h ⟨i, hi⟩,
     fun h i ↦ (isInvSeq_def σ).mp h i.1 i.2⟩

@[simp] theorem isInvSeq_nil : IsInvSeq [] := by
  intro i hi; simp at hi

/-- The subtype of inversion sequences of length `n`. -/
abbrev InvSeq (n : ℕ) : Type :=
  {σ : List ℕ // σ.length = n ∧ IsInvSeq σ}

section
open PaperLib

/-- Canonical equivalence between `InvSeq n` and `Equiv.Perm.Subexceedant n`. -/
def invSeqEquivSubexceedant (n : ℕ) : InvSeq n ≃ Equiv.Perm.Subexceedant n where
  toFun σ i :=
    ⟨σ.1[i.1]'(by rw [σ.2.1]; exact i.2),
     Nat.lt_succ_of_le (σ.2.2 i.1 (by rw [σ.2.1]; exact i.2))⟩
  invFun f := ⟨List.ofFn fun i : Fin n ↦ (f i).1, by simp, fun i hi ↦ by
    simp only [List.length_ofFn] at hi
    simpa using Nat.le_of_lt_succ (f ⟨i, hi⟩).2⟩
  left_inv σ := by
    ext1
    apply List.ext_getElem
    · simp [σ.2.1]
    · intro i h1 h2
      simp
  right_inv f := by
    ext i
    simp

@[simp] theorem invSeqEquivSubexceedant_apply (n : ℕ) (σ : InvSeq n) (i : Fin n) :
    (invSeqEquivSubexceedant n σ i).1 = σ.1[i.1]'(by rw [σ.2.1]; exact i.2) := by
  rfl

@[simp] theorem invSeqEquivSubexceedant_symm_apply (n : ℕ) (f : Equiv.Perm.Subexceedant n) :
    ((invSeqEquivSubexceedant n).symm f).1 = List.ofFn fun i : Fin n ↦ (f i).1 := by
  rfl

noncomputable instance instFintypeInvSeq (n : ℕ) : Fintype (InvSeq n) :=
  Fintype.ofEquiv _ (invSeqEquivSubexceedant n).symm

/-- There are `n!` inversion sequences of length `n`. -/
theorem card_invSeq (n : ℕ) : Fintype.card (InvSeq n) = n.factorial := by
  rw [Fintype.card_congr (invSeqEquivSubexceedant n), Equiv.Perm.Subexceedant.card_eq]

end

/-- A sequence of natural numbers `ρ` is a *Cayley permutation* (with values starting at `0`) if
every natural number strictly smaller than an element of `ρ` also appears in `ρ` (equivalently,
for nonempty `ρ`, its set of values is `{0, ..., max(ρ)}`). -/
def IsCayleyPerm (ρ : List ℕ) : Prop :=
  ∀ x ∈ ρ, ∀ v < x, v ∈ ρ

/-- Definitional unfolding of `IsCayleyPerm`. -/
theorem isCayleyPerm_def (ρ : List ℕ) :
    IsCayleyPerm ρ ↔ ∀ x ∈ ρ, ∀ v < x, v ∈ ρ := Iff.rfl

instance instDecidableIsCayleyPerm (ρ : List ℕ) : Decidable (IsCayleyPerm ρ) :=
  decidable_of_iff (∀ x ∈ ρ, ∀ v : Fin x, v.1 ∈ ρ)
    ⟨fun h ↦ (isCayleyPerm_def ρ).mpr fun x hx v hv ↦ h x hx ⟨v, hv⟩,
     fun h x hx v ↦ (isCayleyPerm_def ρ).mp h x hx v.1 v.2⟩

@[simp] theorem isCayleyPerm_nil : IsCayleyPerm [] := by
  intro x hx; simp at hx

/-- The subtype of Cayley permutations of length `n`. -/
abbrev CayleyPerm (n : ℕ) : Type :=
  {ρ : List ℕ // ρ.length = n ∧ IsCayleyPerm ρ}

/-- A sequence `ρ` is a *permutation* (in the paper's sense) if it is a Cayley permutation with
no repeated entries. -/
def IsPerm (ρ : List ℕ) : Prop :=
  IsCayleyPerm ρ ∧ ρ.Nodup

theorem isPerm_def (ρ : List ℕ) : IsPerm ρ ↔ IsCayleyPerm ρ ∧ ρ.Nodup := Iff.rfl

instance instDecidableIsPerm (ρ : List ℕ) : Decidable (IsPerm ρ) :=
  decidable_of_iff (IsCayleyPerm ρ ∧ ρ.Nodup) (isPerm_def ρ).symm

/-- The maximum value of a sequence of natural numbers (defaulting to `0` on `[]`). -/
@[expose] def seqMax (σ : List ℕ) : ℕ :=
  σ.foldr max 0

@[simp] theorem seqMax_nil : seqMax [] = 0 := rfl

@[simp] theorem seqMax_cons (a : ℕ) (t : List ℕ) : seqMax (a :: t) = max a (seqMax t) := rfl

theorem le_seqMax_of_mem {σ : List ℕ} {x : ℕ} (hx : x ∈ σ) : x ≤ seqMax σ := by
  induction σ with
  | nil => simp at hx
  | cons a t ih =>
    rw [seqMax_cons, le_max_iff]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact Or.inl le_rfl
    · exact Or.inr (ih ht)

theorem seqMax_mem_of_ne_nil {σ : List ℕ} (hσ : σ ≠ []) : seqMax σ ∈ σ := by
  induction σ with
  | nil => exact absurd rfl hσ
  | cons a t ih =>
    rcases eq_or_ne t [] with rfl | ht
    · simp [seqMax]
    · rw [seqMax_cons]
      rcases le_total a (seqMax t) with h | h
      · rw [max_eq_right h]
        exact List.mem_cons_of_mem a (ih ht)
      · rw [max_eq_left h]
        exact List.mem_cons_self

/-- A nonempty sequence is a Cayley permutation if and only if its set of values is
`{0, ..., seqMax ρ}`. -/
theorem isCayleyPerm_iff_mem_iff_le_seqMax {ρ : List ℕ} (hρ : ρ ≠ []) :
    IsCayleyPerm ρ ↔ ∀ v, v ∈ ρ ↔ v ≤ seqMax ρ := by
  constructor
  · intro h v
    refine ⟨fun hv ↦ le_seqMax_of_mem hv, fun hv ↦ ?_⟩
    rcases lt_or_eq_of_le hv with hlt | rfl
    · exact h (seqMax ρ) (seqMax_mem_of_ne_nil hρ) v hlt
    · exact seqMax_mem_of_ne_nil hρ
  · intro h x hx v hv
    exact (h v).mpr (le_trans (Nat.le_of_lt hv) ((h x).mp hx))

/-- Every entry of a Cayley permutation of length `n` is strictly less than `n`. -/
theorem lt_length_of_isCayleyPerm {ρ : List ℕ} (hρ : IsCayleyPerm ρ) {x : ℕ} (hx : x ∈ ρ) :
    x < ρ.length := by
  have hsub : Finset.range (x + 1) ⊆ ρ.toFinset := by
    intro v hv
    rw [Finset.mem_range, Nat.lt_succ_iff] at hv
    rw [List.mem_toFinset]
    rcases lt_or_eq_of_le hv with hlt | rfl
    · exact hρ x hx v hlt
    · exact hx
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  exact lt_of_lt_of_le (Nat.lt_succ_self x) (le_trans hcard (List.toFinset_card_le ρ))

noncomputable instance instFintypeCayleyPerm (n : ℕ) : Fintype (CayleyPerm n) :=
  Fintype.ofInjective
    (fun ρ : CayleyPerm n ↦ fun i : Fin n ↦
      (⟨ρ.1[i.1]'(by rw [ρ.2.1]; exact i.2), by
        have hmem : ρ.1[i.1]'(by rw [ρ.2.1]; exact i.2) ∈ ρ.1 := List.getElem_mem _
        have hlt := lt_length_of_isCayleyPerm ρ.2.2 hmem
        omega⟩ : Fin n))
    (fun ρ₁ ρ₂ h ↦ by
      ext1
      apply List.ext_getElem (ρ₁.2.1.trans ρ₂.2.1.symm)
      intro i h1 h2
      have hi : i < n := by rw [← ρ₁.2.1]; exact h1
      exact congrArg Fin.val (congrFun h ⟨i, hi⟩))

/-- Concatenation power `σ^k`: `k` copies of `σ` concatenated together. -/
@[expose] def seqPow (σ : List ℕ) (k : ℕ) : List ℕ :=
  (List.replicate k σ).flatten

@[simp] theorem seqPow_zero (σ : List ℕ) : seqPow σ 0 = [] := rfl

@[simp] theorem seqPow_succ (σ : List ℕ) (k : ℕ) : seqPow σ (k + 1) = σ ++ seqPow σ k := rfl

@[simp] theorem length_seqPow (σ : List ℕ) (k : ℕ) : (seqPow σ k).length = k * σ.length := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih, Nat.succ_mul, Nat.add_comm]

/-! ### Pattern Containment and Avoidance -/

/-- A strictly increasing index embedding `r : Fin ρ.length ↪o Fin σ.length` is an *occurrence* of
the pattern `ρ` in `σ` if the entries along `r` have the same strict relative order as `ρ`. -/
def IsPatternOccurrence (ρ σ : List ℕ) (r : Fin ρ.length ↪o Fin σ.length) : Prop :=
  ∀ i j : Fin ρ.length, ρ[i.1] < ρ[j.1] ↔ σ[(r i).1] < σ[(r j).1]

theorem isPatternOccurrence_def (ρ σ : List ℕ) (r : Fin ρ.length ↪o Fin σ.length) :
    IsPatternOccurrence ρ σ r ↔
      ∀ i j : Fin ρ.length, ρ[i.1] < ρ[j.1] ↔ σ[(r i).1] < σ[(r j).1] := Iff.rfl

theorem isPatternOccurrence_le_iff {ρ σ : List ℕ} {r : Fin ρ.length ↪o Fin σ.length}
    (hr : IsPatternOccurrence ρ σ r) (i j : Fin ρ.length) :
    ρ[i.1] ≤ ρ[j.1] ↔ σ[(r i).1] ≤ σ[(r j).1] := by
  rw [← not_lt, ← not_lt, hr j i]

theorem isPatternOccurrence_eq_iff {ρ σ : List ℕ} {r : Fin ρ.length ↪o Fin σ.length}
    (hr : IsPatternOccurrence ρ σ r) (i j : Fin ρ.length) :
    ρ[i.1] = ρ[j.1] ↔ σ[(r i).1] = σ[(r j).1] := by
  simp only [Nat.le_antisymm_iff, isPatternOccurrence_le_iff hr]

/-- `ContainsPattern ρ σ` (`ρ ⪯ σ`) holds when `σ` contains an occurrence of `ρ`. -/
def ContainsPattern (ρ σ : List ℕ) : Prop :=
  ∃ r : Fin ρ.length ↪o Fin σ.length, IsPatternOccurrence ρ σ r

theorem containsPattern_def (ρ σ : List ℕ) :
    ContainsPattern ρ σ ↔ ∃ r : Fin ρ.length ↪o Fin σ.length, IsPatternOccurrence ρ σ r :=
  Iff.rfl

/-- `AvoidsPattern ρ σ` holds when `σ` does not contain `ρ`. -/
def AvoidsPattern (ρ σ : List ℕ) : Prop :=
  ¬ ContainsPattern ρ σ

theorem avoidsPattern_def (ρ σ : List ℕ) :
    AvoidsPattern ρ σ ↔ ¬ ContainsPattern ρ σ := Iff.rfl

/-- `AvoidsSet S σ` holds when `σ` avoids every pattern in `S`. -/
def AvoidsSet (S : Set (List ℕ)) (σ : List ℕ) : Prop :=
  ∀ ρ ∈ S, AvoidsPattern ρ σ

theorem avoidsSet_def (S : Set (List ℕ)) (σ : List ℕ) :
    AvoidsSet S σ ↔ ∀ ρ ∈ S, AvoidsPattern ρ σ := Iff.rfl

instance instDecidableIsPatternOccurrence (ρ σ : List ℕ)
    (r : Fin ρ.length ↪o Fin σ.length) : Decidable (IsPatternOccurrence ρ σ r) :=
  decidable_of_iff (∀ i j : Fin ρ.length, ρ[i.1] < ρ[j.1] ↔ σ[(r i).1] < σ[(r j).1])
    (isPatternOccurrence_def ρ σ r).symm

/-- Returns `true` when all pairs `(a, b)` in a list of coordinate pairs induce the same strict
order on first and second coordinates. -/
@[expose] def isOrderIsoPairs : List (ℕ × ℕ) → Bool
  | [] => true
  | (a, b) :: rest =>
    rest.all (fun p ↦ (decide (a < p.1) == decide (b < p.2)) &&
      (decide (p.1 < a) == decide (p.2 < b))) && isOrderIsoPairs rest

private lemma isOrderIsoPairs_iff (l : List (ℕ × ℕ)) :
    isOrderIsoPairs l = true ↔
      ∀ i j : Fin l.length, l[i.1].1 < l[j.1].1 ↔ l[i.1].2 < l[j.1].2 := by
  induction l with
  | nil => simp [isOrderIsoPairs]
  | cons hd rest ih =>
    rcases hd with ⟨a, b⟩
    simp only [isOrderIsoPairs, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
      decide_eq_decide, ih]
    constructor
    · rintro ⟨hhead, hrest⟩ i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp
      · simpa using (hhead rest[j'.1] (List.getElem_mem j'.2)).1
      · simpa using (hhead rest[i'.1] (List.getElem_mem i'.2)).2
      · simpa using hrest i' j'
    · intro h
      refine ⟨fun p hp ↦ ?_, fun i j ↦ by simpa using h i.succ j.succ⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      exact ⟨by simpa using h 0 ⟨j + 1, Nat.succ_lt_succ hj⟩,
        by simpa using h ⟨j + 1, Nat.succ_lt_succ hj⟩ 0⟩

/-- Returns `true` if `σ` contains a length-`k` subsequence satisfying the Boolean predicate `p`. -/
@[expose] def anySubseq (k : ℕ) (σ : List ℕ) (p : List ℕ → Bool) : Bool :=
  match k, σ with
  | 0, _ => p []
  | _ + 1, [] => false
  | k + 1, x :: xs =>
    if xs.length < k then false
    else anySubseq k xs (fun sub ↦ p (x :: sub)) || anySubseq (k + 1) xs p

private lemma anySubseq_iff (k : ℕ) (σ : List ℕ) (p : List ℕ → Bool) :
    anySubseq k σ p = true ↔
      ∃ r : Fin k ↪o Fin σ.length, p (List.ofFn fun i ↦ σ[(r i).1]) = true := by
  induction σ generalizing k p with
  | nil =>
    cases k with
    | zero =>
      simp only [anySubseq, List.length_nil]
      exact ⟨fun h ↦ ⟨OrderEmbedding.ofStrictMono Fin.elim0 (fun a ↦ Fin.elim0 a), by
        simpa using h⟩, fun ⟨_, h⟩ ↦ by simpa using h⟩
    | succ k =>
      simp only [anySubseq, List.length_nil, Bool.false_eq_true, false_iff]
      rintro ⟨r, _⟩
      exact (r 0).elim0
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [anySubseq]
      exact ⟨fun h ↦ ⟨OrderEmbedding.ofStrictMono Fin.elim0 (fun a ↦ Fin.elim0 a), by
        simpa using h⟩, fun ⟨_, h⟩ ↦ by simpa using h⟩
    | succ k =>
      dsimp only [anySubseq]
      split_ifs with hlen
      · simp only [false_iff]
        rintro ⟨r, _⟩
        have hle := Fintype.card_le_of_injective r r.injective
        simp only [Fintype.card_fin, List.length_cons] at hle
        omega
      · rw [Bool.or_eq_true, ih k (fun sub ↦ p (x :: sub)), ih (k + 1) p]
        constructor
        · rintro (⟨r', hr'⟩ | ⟨r', hr'⟩)
          · let r : Fin (k + 1) ↪o Fin (x :: xs).length :=
              OrderEmbedding.ofStrictMono (Fin.cases (0 : Fin (x :: xs).length)
                fun i ↦ (r' i).succ) (fun a b hab ↦ by
                  refine Fin.cases (fun b hab ↦ ?_) (fun a' b hab ↦ ?_) a b hab
                  · refine Fin.cases (fun h ↦ absurd h (lt_irrefl 0))
                      (fun _ _ ↦ Fin.succ_pos _) b hab
                  · refine Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _))
                      (fun b' h ↦ Fin.succ_lt_succ_iff.mpr (r'.lt_iff_lt.mpr
                        (Fin.succ_lt_succ_iff.mp h))) b hab)
            refine ⟨r, ?_⟩
            have hof : (List.ofFn fun i ↦ (x :: xs)[(r i).1]) =
                x :: List.ofFn fun i ↦ xs[(r' i).1] := by
              rw [List.ofFn_succ]
              refine congrArg₂ List.cons rfl (congrArg List.ofFn (funext fun i ↦ ?_))
              change (x :: xs)[((r' i).succ).1] = xs[(r' i).1]
              simp
            rw [hof]
            exact hr'
          · let r : Fin (k + 1) ↪o Fin (x :: xs).length :=
              OrderEmbedding.ofStrictMono (fun i ↦ (r' i).succ)
                (fun a b hab ↦ Fin.succ_lt_succ_iff.mpr (r'.lt_iff_lt.mpr hab))
            refine ⟨r, ?_⟩
            have hof : (List.ofFn fun i ↦ (x :: xs)[(r i).1]) =
                List.ofFn fun i ↦ xs[(r' i).1] := by
              refine congrArg List.ofFn (funext fun i ↦ ?_)
              change (x :: xs)[((r' i).succ).1] = xs[(r' i).1]
              simp
            rw [hof]
            exact hr'
        · rintro ⟨r, hr⟩
          by_cases hr0 : (r 0).1 = 0
          · left
            have hsucc : ∀ i : Fin k, 0 < (r i.succ).1 := fun i ↦ by
              have hlt : (r 0).1 < (r i.succ).1 := r.lt_iff_lt.mpr (Fin.succ_pos i)
              omega
            let r' : Fin k ↪o Fin xs.length :=
              OrderEmbedding.ofStrictMono
                (fun i ↦ ⟨(r i.succ).1 - 1, by
                  have hgt := hsucc i
                  have hlt := Nat.lt_of_lt_of_eq (r i.succ).2 List.length_cons
                  omega⟩)
                (fun a b hab ↦ by
                  have h1 := hsucc a
                  have h2 := hsucc b
                  have hlt : (r a.succ).1 < (r b.succ).1 :=
                    r.lt_iff_lt.mpr (Fin.succ_lt_succ_iff.mpr hab)
                  exact Fin.mk_lt_mk.mpr (by omega))
            refine ⟨r', ?_⟩
            have hof : (List.ofFn fun i ↦ (x :: xs)[(r i).1]) =
                x :: List.ofFn fun i ↦ xs[(r' i).1] := by
              rw [List.ofFn_succ]
              congr 1
              · simp [hr0]
              · apply List.ext_getElem <;> simp only [List.length_ofFn, List.getElem_ofFn]
                intro i hi1 hi2
                have hgt := hsucc ⟨i, hi1⟩
                have hidx : (r (⟨i, hi1⟩ : Fin k).succ).1 - 1 < xs.length := by
                  have hlt := Nat.lt_of_lt_of_eq (r (⟨i, hi1⟩ : Fin k).succ).2 List.length_cons
                  omega
                have hcons := List.getElem_cons_succ x xs ((r (⟨i, hi1⟩ : Fin k).succ).1 - 1)
                  (Nat.succ_lt_succ hidx)
                change (x :: xs)[(r (⟨i, hi1⟩ : Fin k).succ).1] =
                  xs[(r (⟨i, hi1⟩ : Fin k).succ).1 - 1]'hidx
                rw [← hcons]
                congr 1
                omega
            rw [hof] at hr
            exact hr
          · right
            have hpos : ∀ i : Fin (k + 1), 0 < (r i).1 := fun i ↦ by
              by_cases hi : i = 0
              · subst hi; omega
              · have hlt : (r 0).1 < (r i).1 := r.lt_iff_lt.mpr (Fin.pos_of_ne_zero hi)
                omega
            let r' : Fin (k + 1) ↪o Fin xs.length :=
              OrderEmbedding.ofStrictMono
                (fun i ↦ ⟨(r i).1 - 1, by
                  have hgt := hpos i
                  have hlt := Nat.lt_of_lt_of_eq (r i).2 List.length_cons
                  omega⟩)
                (fun a b hab ↦ by
                  have h1 := hpos a
                  have h2 := hpos b
                  have hlt : (r a).1 < (r b).1 := r.lt_iff_lt.mpr hab
                  exact Fin.mk_lt_mk.mpr (by omega))
            refine ⟨r', ?_⟩
            have hof : (List.ofFn fun i ↦ (x :: xs)[(r i).1]) =
                List.ofFn fun i ↦ xs[(r' i).1] := by
              apply List.ext_getElem <;> simp only [List.length_ofFn, List.getElem_ofFn]
              intro i hi1 hi2
              have hgt := hpos ⟨i, hi1⟩
              have hidx : (r ⟨i, hi1⟩).1 - 1 < xs.length := by
                have hlt := Nat.lt_of_lt_of_eq (r ⟨i, hi1⟩).2 List.length_cons
                omega
              have hcons := List.getElem_cons_succ x xs ((r ⟨i, hi1⟩).1 - 1)
                (Nat.succ_lt_succ hidx)
              change (x :: xs)[(r ⟨i, hi1⟩).1] = xs[(r ⟨i, hi1⟩).1 - 1]'hidx
              rw [← hcons]
              congr 1
              omega
            rw [hof] at hr
            exact hr

/-- Computable Boolean decision procedure for `ContainsPattern ρ σ`. -/
@[expose] def containsPatternBool (ρ σ : List ℕ) : Bool :=
  anySubseq ρ.length σ fun sub ↦ isOrderIsoPairs (ρ.zip sub)

theorem containsPatternBool_eq_true_iff (ρ σ : List ℕ) :
    containsPatternBool ρ σ = true ↔ ContainsPattern ρ σ := by
  rw [containsPatternBool, anySubseq_iff, containsPattern_def]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, fun i j ↦ ?_⟩
    rw [isOrderIsoPairs_iff] at hr
    have hlen : (ρ.zip (List.ofFn fun k : Fin ρ.length ↦ σ[(r k).1])).length = ρ.length := by
      simp
    have hij := hr ⟨i.1, by rw [hlen]; exact i.2⟩ ⟨j.1, by rw [hlen]; exact j.2⟩
    simpa [List.getElem_zip, List.getElem_ofFn] using hij
  · rintro ⟨r, hr⟩
    refine ⟨r, (isOrderIsoPairs_iff _).mpr fun i j ↦ ?_⟩
    have hlen : (ρ.zip (List.ofFn fun k : Fin ρ.length ↦ σ[(r k).1])).length = ρ.length := by
      simp
    have hi : i.1 < ρ.length := Nat.lt_of_lt_of_eq i.2 hlen
    have hj : j.1 < ρ.length := Nat.lt_of_lt_of_eq j.2 hlen
    simpa [List.getElem_zip, List.getElem_ofFn] using hr ⟨i.1, hi⟩ ⟨j.1, hj⟩

instance instDecidableContainsPattern (ρ σ : List ℕ) :
    Decidable (ContainsPattern ρ σ) :=
  decidable_of_iff (containsPatternBool ρ σ = true) (containsPatternBool_eq_true_iff ρ σ)

instance instDecidableAvoidsPattern (ρ σ : List ℕ) :
    Decidable (AvoidsPattern ρ σ) :=
  decidable_of_iff (¬ ContainsPattern ρ σ) (avoidsPattern_def ρ σ).symm

/-- The sequence `497416` contains at least two occurrences of `010` (`494` and `474`) and avoids
`012`. -/
theorem example_497416 :
    (∃ r₁ r₂ : Fin [0, 1, 0].length ↪o Fin [4, 9, 7, 4, 1, 6].length,
      r₁ ≠ r₂ ∧ IsPatternOccurrence [0, 1, 0] [4, 9, 7, 4, 1, 6] r₁ ∧
        IsPatternOccurrence [0, 1, 0] [4, 9, 7, 4, 1, 6] r₂) ∧
      AvoidsPattern [0, 1, 2] [4, 9, 7, 4, 1, 6] := by
  refine ⟨⟨OrderEmbedding.ofStrictMono (fun i : Fin 3 ↦ match i.1 with
      | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | _ => (3 : Fin 6))
      (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp at h ⊢),
    OrderEmbedding.ofStrictMono (fun i : Fin 3 ↦ match i.1 with
      | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | _ => (3 : Fin 6))
      (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp at h ⊢),
    ?_, fun a b ↦ by fin_cases a <;> fin_cases b <;> decide,
    fun a b ↦ by fin_cases a <;> fin_cases b <;> decide⟩, ?_⟩
  · intro h
    have h1 := congrArg (fun r : Fin 3 ↪o Fin 6 ↦ (r 1).1) h
    simp at h1
  · rintro ⟨r, hr⟩
    have h01 : [4, 9, 7, 4, 1, 6][(r 0).1] < [4, 9, 7, 4, 1, 6][(r 1).1] :=
      (hr 0 1).mp (by decide)
    have h12 : [4, 9, 7, 4, 1, 6][(r 1).1] < [4, 9, 7, 4, 1, 6][(r 2).1] :=
      (hr 1 2).mp (by decide)
    have r01 : (r 0).1 < (r 1).1 := r.lt_iff_lt.mpr (by decide)
    have r12 : (r 1).1 < (r 2).1 := r.lt_iff_lt.mpr (by decide)
    have hno : ∀ a b c : Fin 6, a.1 < b.1 → b.1 < c.1 →
        [4, 9, 7, 4, 1, 6][a.1] < [4, 9, 7, 4, 1, 6][b.1] →
        [4, 9, 7, 4, 1, 6][b.1] < [4, 9, 7, 4, 1, 6][c.1] → False := by
      decide
    exact hno (r 0) (r 1) (r 2) r01 r12 h01 h12

/-- The inversion sequence `0021401 ∈ \I_7` contains the non-inversion pattern `120`. -/
theorem example_0021401 :
    IsInvSeq [0, 0, 2, 1, 4, 0, 1] ∧ ContainsPattern [1, 2, 0] [0, 0, 2, 1, 4, 0, 1] := by
  refine ⟨by decide, ⟨OrderEmbedding.ofStrictMono (fun i : Fin 3 ↦ match i.1 with
      | 0 => (2 : Fin 7) | 1 => (4 : Fin 7) | _ => (5 : Fin 7))
      (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp at h ⊢),
    fun a b ↦ by fin_cases a <;> fin_cases b <;> decide⟩⟩

private def kmyRevSet : List ℕ → Set (List ℕ)
  | [] => {[]}
  | x :: τ =>
    {w | ∃ u ∈ kmyRevSet τ, ∃ θ : List ℕ,
      w = u ++ θ ++ [x] ∧ IsInvSeq w ∧
      ∀ θ' : List ℕ, IsInvSeq (u ++ θ' ++ [x]) → θ.length ≤ θ'.length}

/-- Kotsireas–Mansour–Yildirim (2024) minimal-prefix extension set `L_τ`: sequences
`θ⁽¹⁾ τ₁ ... θ⁽ᵏ⁾ τₖ` such that each prefix `θ⁽¹⁾ τ₁ ... θ⁽ʲ⁾ τⱼ` is an inversion sequence
of minimal length given its predecessors. -/
def kmyPrefixSet (τ : List ℕ) : Set (List ℕ) :=
  kmyRevSet τ.reverse

theorem kmyPrefixSet_nil : kmyPrefixSet [] = {[]} := by rfl

private lemma isInvSeq_append_singleton_iff {u : List ℕ} (hu : IsInvSeq u)
    (θ : List ℕ) (x : ℕ) :
    IsInvSeq (u ++ θ ++ [x]) ↔
      (∀ (i : ℕ) (hi : i < θ.length), θ[i] ≤ u.length + i) ∧ x ≤ u.length + θ.length := by
  rw [List.append_assoc]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi' : u.length + i < (u ++ (θ ++ [x])).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hle := h (u.length + i) hi'
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem_append_left hi] at hle
      exact hle
    · have hi' : u.length + θ.length < (u ++ (θ ++ [x])).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hle := h (u.length + θ.length) hi'
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at hle
      exact hle
  · rintro ⟨hθ, hx⟩ j hj
    by_cases hj1 : j < u.length
    · rw [List.getElem_append_left hj1]
      exact hu j hj1
    · have hj_ge : u.length ≤ j := Nat.not_lt.mp hj1
      rw [List.getElem_append_right hj_ge]
      by_cases hj2 : j - u.length < θ.length
      · rw [List.getElem_append_left hj2]
        have := hθ (j - u.length) hj2
        omega
      · have hlen : j - u.length = θ.length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hj
          omega
        simp only [hlen, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
        omega

/-- For `τ = [1, 0]`, the KMY set `L_[1,0]` equals `{[0, 1, 0]}`. -/
theorem kmyPrefixSet_one_zero : kmyPrefixSet [1, 0] = {[0, 1, 0]} := by
  have h1 : kmyRevSet [1] = {[0, 1]} := by
    ext v
    simp only [kmyRevSet, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, rfl, θ, rfl, hinv, hmin⟩
      have h0 : IsInvSeq ([] ++ [0] ++ [1]) := by decide
      have hle := hmin [0] h0
      simp only [List.length_singleton] at hle
      have hθ0 : IsInvSeq (θ ++ [1]) := by simpa using hinv
      have hx := (isInvSeq_append_singleton_iff isInvSeq_nil θ 1).mp hθ0
      have hθlen : θ.length = 1 := by
        simp only [List.length_nil, Nat.zero_add] at hx
        omega
      rcases List.length_eq_one_iff.mp hθlen with ⟨a, rfl⟩
      have ha := hx.1 0 (by simp)
      simp only [List.length_nil, add_zero, List.getElem_singleton, Nat.le_zero] at ha
      subst ha
      rfl
    · rintro rfl
      refine ⟨[], rfl, [0], rfl, by decide, fun θ' hθ' ↦ ?_⟩
      have hx := (isInvSeq_append_singleton_iff isInvSeq_nil θ' 1).mp hθ'
      simpa using hx.2
  ext w
  simp only [kmyPrefixSet, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, Set.mem_singleton_iff]
  change w ∈ {w | ∃ u ∈ kmyRevSet [1], ∃ θ : List ℕ,
    w = u ++ θ ++ [0] ∧ IsInvSeq w ∧
      ∀ θ' : List ℕ, IsInvSeq (u ++ θ' ++ [0]) → θ.length ≤ θ'.length} ↔ w = [0, 1, 0]
  rw [h1]
  constructor
  · rintro ⟨u, hu, θ, rfl, hinv, hmin⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    have hle := hmin [] (by decide)
    rw [List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at hle
    subst hle
    rfl
  · rintro rfl
    exact ⟨[0, 1], rfl, [], rfl, by decide, fun _ _ ↦ Nat.zero_le _⟩

/-- Counterexample to the Kotsireas–Mansour–Yildirim (2024) prefix-set avoidance equivalence:
`σ = 0021 ∈ \I_4` contains the pattern `10` yet avoids `010`. -/
theorem claim1_counterexample :
    IsInvSeq [0, 0, 2, 1] ∧ ContainsPattern [1, 0] [0, 0, 2, 1] ∧
      AvoidsPattern [0, 1, 0] [0, 0, 2, 1] := by
  decide

/-- Refutation of the Kotsireas–Mansour–Yildirim (2024) prefix-set avoidance equivalence even
when restricted to sets `B` of nonempty Cayley permutations: taking `B = {[1, 0]}` gives
`L_B = {[0, 1, 0]}`, yet `[0, 0, 2, 1]` avoids `L_B` while containing `[1, 0]`. -/
theorem claim1_false :
    ¬ ∀ (B : Set (List ℕ)), (∀ τ ∈ B, IsCayleyPerm τ ∧ τ ≠ []) →
      ∀ (σ : List ℕ), IsInvSeq σ →
        (AvoidsSet B σ ↔ AvoidsSet (⋃ τ ∈ B, kmyPrefixSet τ) σ) := by
  intro h
  have hB : ∀ τ ∈ ({[1, 0]} : Set (List ℕ)), IsCayleyPerm τ ∧ τ ≠ [] := by
    rintro τ rfl; decide
  have hspec := h {[1, 0]} hB [0, 0, 2, 1] claim1_counterexample.1
  have hLB : (⋃ τ ∈ ({[1, 0]} : Set (List ℕ)), kmyPrefixSet τ) = {[0, 1, 0]} := by
    simp [kmyPrefixSet_one_zero]
  rw [hLB] at hspec
  have hAvoidLB : AvoidsSet ({[0, 1, 0]} : Set (List ℕ)) [0, 0, 2, 1] := by
    intro ρ hρ
    rw [Set.mem_singleton_iff] at hρ
    subst hρ
    exact claim1_counterexample.2.2
  exact ((hspec.mpr hAvoidLB) [1, 0] rfl) claim1_counterexample.2.1

theorem containsPattern_refl (σ : List ℕ) : ContainsPattern σ σ :=
  ⟨OrderEmbedding.ofStrictMono id strictMono_id, fun _ _ ↦ Iff.rfl⟩

theorem containsPattern_trans {τ ρ σ : List ℕ} (h1 : ContainsPattern τ ρ)
    (h2 : ContainsPattern ρ σ) : ContainsPattern τ σ := by
  rcases h1 with ⟨r1, hr1⟩
  rcases h2 with ⟨r2, hr2⟩
  exact ⟨r1.trans r2, fun i j ↦ (hr1 i j).trans (hr2 (r1 i) (r1 j))⟩

theorem length_le_of_containsPattern {ρ σ : List ℕ} (h : ContainsPattern ρ σ) :
    ρ.length ≤ σ.length := by
  rcases h with ⟨r, _⟩
  simpa using Fintype.card_le_of_injective r r.injective

private lemma orderEmbedding_fin_eq_id {n m : ℕ} (r : Fin n ↪o Fin m) (hnm : n = m)
    (i : Fin n) : (r i).1 = i.1 := by
  subst hnm
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    have hge : ∀ x : Fin (k + 1), x.1 ≤ (r x).1 := by
      intro x
      induction x using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ x ih =>
        have hlt : (r x.castSucc).1 < (r x.succ).1 :=
          r.lt_iff_lt.mpr (Fin.castSucc_lt_succ (i := x))
        simp only [Fin.val_castSucc] at ih
        simp only [Fin.val_succ]
        omega
    have hle : ∀ d : ℕ, ∀ x : Fin (k + 1), k - x.1 = d → (r x).1 ≤ x.1 := by
      intro d
      induction d with
      | zero =>
        intro x hx
        have hx1 : x.1 = k := by have := x.2; omega
        have hr2 := (r x).2
        omega
      | succ d ih =>
        intro x hx
        have hx_lt : x.1 + 1 < k + 1 := by have := x.2; omega
        have hlt : (r x).1 < (r ⟨x.1 + 1, hx_lt⟩).1 :=
          r.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self x.1))
        have hle' := ih ⟨x.1 + 1, hx_lt⟩ (by dsimp; omega)
        dsimp at hle'
        omega
    exact Nat.le_antisymm (hle (k - i.1) i rfl) (hge i)

theorem eq_of_containsPattern_of_length_eq {ρ σ : List ℕ} (hρ : IsCayleyPerm ρ)
    (hσ : IsCayleyPerm σ) (h : ContainsPattern ρ σ) (hlen : ρ.length = σ.length) :
    ρ = σ := by
  rcases h with ⟨r, hr⟩
  have hr_id : ∀ i : Fin ρ.length, (r i).1 = i.1 := orderEmbedding_fin_eq_id r hlen
  have hget_eq :
      ∀ i j : Fin ρ.length, ρ[i.1] < ρ[j.1] ↔ σ[i.1]'(hlen ▸ i.2) < σ[j.1]'(hlen ▸ j.2) := by
    intro i j
    have hij := hr i j
    simp only [hr_id] at hij
    exact hij
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have hlt1 : ρ[i] ≤ σ[i] := by
    classical
    let pick : ℕ → Fin ρ.length := fun v ↦
      if hv : v < ρ[i] then
        let ex := List.mem_iff_getElem.mp (hρ ρ[i] (List.getElem_mem hi1) v hv)
        ⟨ex.choose, ex.choose_spec.choose⟩
      else ⟨i, hi1⟩
    have hpick : ∀ {v}, v < ρ[i] → ρ[(pick v).1] = v := fun {v} hv ↦ by
      dsimp only [pick]
      split_ifs
      exact (List.mem_iff_getElem.mp (hρ ρ[i] (List.getElem_mem hi1) v hv)).choose_spec.choose_spec
    have hsub : (Finset.range ρ[i]).image (fun v ↦ σ[(pick v).1]'(hlen ▸ (pick v).2)) ⊆
        Finset.range σ[i] := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      rw [Finset.mem_range] at hv ⊢
      exact (hget_eq (pick v) ⟨i, hi1⟩).mp (by rw [hpick hv]; exact hv)
    have hinj : Set.InjOn (fun v ↦ σ[(pick v).1]'(hlen ▸ (pick v).2))
        ↑(Finset.range ρ[i]) := by
      intro v₁ hv₁ v₂ hv₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_range] at hv₁ hv₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : ρ[(pick v₁).1] < ρ[(pick v₂).1] := by
          rw [hpick hv₁, hpick hv₂]; exact hlt
        have := (hget_eq (pick v₁) (pick v₂)).mp hlt'
        omega
      · have hlt' : ρ[(pick v₂).1] < ρ[(pick v₁).1] := by
          rw [hpick hv₁, hpick hv₂]; exact hgt
        have := (hget_eq (pick v₂) (pick v₁)).mp hlt'
        omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_range] at hcard
    exact hcard
  have hlt2 : σ[i] ≤ ρ[i] := by
    classical
    let pick : ℕ → Fin ρ.length := fun v ↦
      if hv : v < σ[i] then
        let ex := List.mem_iff_getElem.mp (hσ σ[i] (List.getElem_mem hi2) v hv)
        ⟨ex.choose, by rw [hlen]; exact ex.choose_spec.choose⟩
      else ⟨i, hi1⟩
    have hpick : ∀ {v}, v < σ[i] → σ[(pick v).1]'(hlen ▸ (pick v).2) = v := fun {v} hv ↦ by
      dsimp only [pick]
      split_ifs
      exact (List.mem_iff_getElem.mp (hσ σ[i] (List.getElem_mem hi2) v hv)).choose_spec.choose_spec
    have hsub : (Finset.range σ[i]).image (fun v ↦ ρ[(pick v).1]) ⊆ Finset.range ρ[i] := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      rw [Finset.mem_range] at hv ⊢
      exact (hget_eq (pick v) ⟨i, hi1⟩).mpr (by rw [hpick hv]; exact hv)
    have hinj : Set.InjOn (fun v ↦ ρ[(pick v).1]) ↑(Finset.range σ[i]) := by
      intro v₁ hv₁ v₂ hv₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_range] at hv₁ hv₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : σ[(pick v₁).1]'(hlen ▸ (pick v₁).2) <
            σ[(pick v₂).1]'(hlen ▸ (pick v₂).2) := by rw [hpick hv₁, hpick hv₂]; exact hlt
        have := (hget_eq (pick v₁) (pick v₂)).mpr hlt'
        omega
      · have hlt' : σ[(pick v₂).1]'(hlen ▸ (pick v₂).2) <
            σ[(pick v₁).1]'(hlen ▸ (pick v₁).2) := by rw [hpick hv₁, hpick hv₂]; exact hgt
        have := (hget_eq (pick v₂) (pick v₁)).mpr hlt'
        omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_range] at hcard
    exact hcard
  exact Nat.le_antisymm hlt1 hlt2

theorem length_lt_of_containsPattern_not_containsPattern {τ σ : List ℕ}
    (h1 : ContainsPattern τ σ) (h2 : ¬ ContainsPattern σ τ) : τ.length < σ.length := by
  have hle := length_le_of_containsPattern h1
  rcases lt_or_eq_of_le hle with hlt | hlen
  · exact hlt
  · exfalso
    rcases h1 with ⟨r, hr⟩
    have hr_id : ∀ i : Fin τ.length, (r i).1 = i.1 := orderEmbedding_fin_eq_id r hlen
    refine h2 ⟨OrderEmbedding.ofStrictMono (fun i : Fin σ.length ↦ ⟨i.1, by omega⟩)
      (fun _ _ h ↦ h), fun i j ↦ ?_⟩
    have hij := hr ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    simp only [hr_id] at hij
    exact hij.symm

/-! ### Distinct Values, Maximum Diagonal Difference, Reduction, and Saturated Entries -/

/-- The number of distinct values appearing in `σ`. -/
@[expose] def distCount (σ : List ℕ) : ℕ :=
  σ.toFinset.card

theorem distCount_def (σ : List ℕ) : distCount σ = σ.toFinset.card := rfl

@[simp] theorem distCount_nil : distCount [] = 0 := rfl

/-- The maximum diagonal difference `mdd(σ) = max_{i} (σ_i - i)` (in 0-indexed coordinates).
For `σ = []`, `mdd [] = 0`. -/
@[expose] def mdd (σ : List ℕ) : ℕ :=
  Finset.univ.sup fun i : Fin σ.length ↦ σ[i.1] - i.1

theorem mdd_def (σ : List ℕ) :
    mdd σ = Finset.univ.sup fun i : Fin σ.length ↦ σ[i.1] - i.1 := rfl

@[simp] theorem mdd_nil : mdd [] = 0 := rfl

theorem sub_le_mdd (σ : List ℕ) {i : ℕ} (hi : i < σ.length) : σ[i] - i ≤ mdd σ :=
  Finset.le_sup (f := fun j : Fin σ.length ↦ σ[j.1] - j.1) (Finset.mem_univ ⟨i, hi⟩)

theorem getElem_le_add_mdd (σ : List ℕ) {i : ℕ} (hi : i < σ.length) : σ[i] ≤ i + mdd σ := by
  have h : σ[i] - i ≤ mdd σ := sub_le_mdd σ hi
  omega

/-- `mdd(σ) = 0` if and only if `σ` is an inversion sequence. -/
theorem mdd_eq_zero_iff_isInvSeq (σ : List ℕ) : mdd σ = 0 ↔ IsInvSeq σ := by
  rw [← Nat.le_zero]
  simp only [mdd_def, Finset.sup_le_iff, Finset.mem_univ, forall_true_left, isInvSeq_def]
  exact ⟨fun h i hi ↦ by have h' := h ⟨i, hi⟩; change σ[i] - i ≤ 0 at h'; omega,
    fun h i ↦ by have h' := h i.1 i.2; omega⟩

/-- Concatenation formula for `mdd`: `mdd(σ · τ) = max(mdd(σ), mdd(τ) - |σ|)`. -/
theorem mdd_append (σ τ : List ℕ) :
    mdd (σ ++ τ) = max (mdd σ) (mdd τ - σ.length) := by
  apply le_antisymm
  · rw [mdd_def, Finset.sup_le_iff]
    intro i _
    by_cases hi : i.1 < σ.length
    · rw [List.getElem_append_left hi]
      exact le_max_of_le_left (sub_le_mdd σ hi)
    · have hi' : i.1 - σ.length < τ.length := by
        have := i.2; simp only [List.length_append] at this; omega
      rw [List.getElem_append_right (Nat.not_lt.mp hi)]
      have hsub := sub_le_mdd τ hi'
      refine le_max_of_le_right ?_
      have hle : τ[i.1 - σ.length] - i.1 ≤ (τ[i.1 - σ.length] - (i.1 - σ.length)) - σ.length := by
        omega
      exact le_trans hle (Nat.sub_le_sub_right hsub σ.length)
  · apply max_le
    · rw [mdd_def, Finset.sup_le_iff]
      intro i _
      have hi : i.1 < (σ ++ τ).length := by simp [Nat.lt_add_right _ i.2]
      have hsub := sub_le_mdd (σ ++ τ) hi
      rwa [List.getElem_append_left i.2] at hsub
    · rw [Nat.sub_le_iff_le_add, mdd_def, Finset.sup_le_iff]
      intro j _
      have hj : σ.length + j.1 < (σ ++ τ).length := by simp [j.2]
      have hsub := sub_le_mdd (σ ++ τ) hj
      have hget : (σ ++ τ)[σ.length + j.1] = τ[j.1] := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      rw [hget] at hsub
      omega

/-- The sequence `20260` has `mdd = 3` and signed diagonal differences `[2, -1, 0, 3, -4]`. -/
theorem fig_mdd_reduction_left_witness :
    mdd [2, 0, 2, 6, 0] = 3 ∧
      List.ofFn (fun i : Fin 5 ↦ ([2, 0, 2, 6, 0][i.1] : ℤ) - i.1) = [2, -1, 0, 3, -4] := by
  decide

/-- The reduction `red(σ)` replaces each entry `x` of `σ` by the number of distinct values of `σ`
strictly smaller than `x` (equivalently replacing the `r`-th smallest distinct value by `r`). -/
@[expose] def red (σ : List ℕ) : List ℕ :=
  let vals := σ.dedup
  σ.map fun x ↦ vals.countP (· < x)

theorem red_def (σ : List ℕ) :
    red σ = σ.map fun x ↦ σ.dedup.countP (· < x) := rfl

@[simp] theorem length_red (σ : List ℕ) : (red σ).length = σ.length := by
  simp [red]

theorem getElem_red (σ : List ℕ) {i : ℕ} (hi : i < σ.length) :
    (red σ)[i]'(by simpa using hi) = σ.dedup.countP (· < σ[i]) := by
  simp [red]

private lemma countP_dedup_eq_card_filter (σ : List ℕ) (x : ℕ) :
    σ.dedup.countP (· < x) = (σ.toFinset.filter (· < x)).card := by
  have h1 : σ.dedup.countP (fun y ↦ decide (y < x)) =
      (σ.dedup.filter (fun y ↦ decide (y < x))).length := List.countP_eq_length_filter
  rw [h1]
  have hnd : (σ.dedup.filter (fun y ↦ decide (y < x))).Nodup :=
    (List.nodup_dedup σ).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext y
  simp [decide_eq_true_eq]

/-- For every index `i`, `(red σ)[i] ≤ σ[i]`. -/
theorem red_getElem_le (σ : List ℕ) {i : ℕ} (hi : i < σ.length) :
    (red σ)[i]'(by simpa using hi) ≤ σ[i] := by
  rw [getElem_red σ hi, countP_dedup_eq_card_filter]
  have hsub : σ.toFinset.filter (· < σ[i]) ⊆ Finset.range σ[i] := by
    intro y hy
    rw [Finset.mem_filter] at hy
    exact Finset.mem_range.mpr hy.2
  simpa using Finset.card_le_card hsub

/-- `mdd(red(σ)) ≤ mdd(σ)`. -/
theorem mdd_red_le (σ : List ℕ) : mdd (red σ) ≤ mdd σ := by
  rw [mdd_def, Finset.sup_le_iff]
  intro i _
  have hi : i.1 < σ.length := by simpa using i.2
  have h1 : (red σ)[i.1] ≤ σ[i.1] := red_getElem_le σ hi
  have h2 := sub_le_mdd σ hi
  omega

/-- If `σ` is an inversion sequence, then `red(σ)` is an inversion sequence. -/
theorem isInvSeq_red {σ : List ℕ} (hσ : IsInvSeq σ) : IsInvSeq (red σ) := by
  rw [← mdd_eq_zero_iff_isInvSeq] at hσ ⊢
  exact Nat.eq_zero_of_le_zero (hσ ▸ mdd_red_le σ)

/-- `red(σ)` is always a Cayley permutation. -/
theorem isCayleyPerm_red (σ : List ℕ) : IsCayleyPerm (red σ) := by
  intro r hr v hv
  simp only [red_def, List.mem_map] at hr ⊢
  rcases hr with ⟨y, hy, rfl⟩
  rw [countP_dedup_eq_card_filter] at hv
  let S := σ.toFinset.filter (· < y)
  have hlt : v < (S.sort (· ≤ ·)).length := by
    rwa [Finset.length_sort]
  let z := (S.sort (· ≤ ·))[v]'hlt
  have hz_mem_S : z ∈ S := (Finset.mem_sort _).mp (List.getElem_mem hlt)
  have hz_mem_σ : z ∈ σ := List.mem_toFinset.mp (Finset.mem_filter.mp hz_mem_S).1
  refine ⟨z, hz_mem_σ, ?_⟩
  rw [countP_dedup_eq_card_filter]
  have hz_eq : σ.toFinset.filter (· < z) = S.filter (· < z) := by
    ext w
    simp only [S, Finset.mem_filter]
    have hzy : z < y := (Finset.mem_filter.mp hz_mem_S).2
    exact ⟨fun ⟨hwσ, hwz⟩ ↦ ⟨⟨hwσ, lt_trans hwz hzy⟩, hwz⟩, fun ⟨⟨hwσ, _⟩, hwz⟩ ↦ ⟨hwσ, hwz⟩⟩
  rw [hz_eq]
  have hnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hsorted : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hset : S.filter (· < z) =
      Finset.image (fun k : Fin v ↦ (S.sort (· ≤ ·))[k.1]'(lt_trans k.2 hlt)) Finset.univ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hwS, hwz⟩
      have hw_sort : w ∈ S.sort (· ≤ ·) := (Finset.mem_sort _).mpr hwS
      obtain ⟨k, hk, hwk⟩ := List.mem_iff_getElem.mp hw_sort
      have hkv : k < v := by
        by_contra hge
        rw [Nat.not_lt] at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · dsimp only [z] at hwz; rw [hwk] at hwz; exact absurd hwz (lt_irrefl w)
        · have hle : (S.sort (· ≤ ·))[v]'hlt ≤ (S.sort (· ≤ ·))[k]'hk :=
            List.pairwise_iff_getElem.mp hsorted v k hlt hk hgt
          rw [hwk] at hle
          dsimp only [z] at hwz
          omega
      exact ⟨⟨k, hkv⟩, hwk⟩
    · rintro ⟨k, rfl⟩
      have hk_lt : k.1 < (S.sort (· ≤ ·)).length := lt_trans k.2 hlt
      refine ⟨(Finset.mem_sort _).mp (List.getElem_mem hk_lt), ?_⟩
      have hle : (S.sort (· ≤ ·))[k.1]'hk_lt ≤ z :=
        List.pairwise_iff_getElem.mp hsorted k.1 v hk_lt hlt k.2
      have hne : (S.sort (· ≤ ·))[k.1]'hk_lt ≠ z := by
        intro heq
        have heq_idx := (List.Nodup.getElem_inj_iff hnd).mp heq
        omega
      exact lt_of_le_of_ne hle hne
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)

/-- `red(σ)` has the same number of distinct values as `σ`. -/
theorem distCount_red (σ : List ℕ) : distCount (red σ) = distCount σ := by
  simp only [distCount, red_def]
  have hmap : (σ.map fun x ↦ σ.dedup.countP (· < x)).toFinset =
      σ.toFinset.image fun x ↦ σ.dedup.countP (· < x) := by
    ext z; simp
  rw [hmap]
  refine Finset.card_image_of_injOn ?_
  intro a ha b hb hab
  dsimp only at hab
  simp only [Finset.mem_coe, List.mem_toFinset] at ha hb
  rw [countP_dedup_eq_card_filter, countP_dedup_eq_card_filter] at hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : σ.toFinset.filter (· < a) ⊂ σ.toFinset.filter (· < b) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
      · rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, lt_trans hy.2 hlt⟩
      · have ha_mem : a ∈ σ.toFinset.filter (· < b) :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha, hlt⟩
        rw [← heq, Finset.mem_filter] at ha_mem
        exact lt_irrefl a ha_mem.2
    have hcard := Finset.card_lt_card hsub
    omega
  · have hsub : σ.toFinset.filter (· < b) ⊂ σ.toFinset.filter (· < a) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
      · rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, lt_trans hy.2 hgt⟩
      · have hb_mem : b ∈ σ.toFinset.filter (· < a) :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hb, hgt⟩
        rw [← heq, Finset.mem_filter] at hb_mem
        exact lt_irrefl b hb_mem.2
    have hcard := Finset.card_lt_card hsub
    omega

theorem red_lt_red_iff (σ : List ℕ) {i j : ℕ} (hi : i < σ.length) (hj : j < σ.length) :
    (red σ)[i]'(by simpa using hi) < (red σ)[j]'(by simpa using hj) ↔ σ[i] < σ[j] := by
  rw [getElem_red σ hi, getElem_red σ hj, countP_dedup_eq_card_filter,
    countP_dedup_eq_card_filter]
  constructor
  · intro hlt
    by_contra hge
    rw [Nat.not_lt] at hge
    have hsub : σ.toFinset.filter (· < σ[j]) ⊆ σ.toFinset.filter (· < σ[i]) := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, lt_of_lt_of_le hy.2 hge⟩
    have hcard := Finset.card_le_card hsub
    omega
  · intro hlt
    have hsub : σ.toFinset.filter (· < σ[i]) ⊂ σ.toFinset.filter (· < σ[j]) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
      · rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, lt_trans hy.2 hlt⟩
      · have hi_mem : σ[i] ∈ σ.toFinset.filter (· < σ[j]) :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hi), hlt⟩
        rw [← heq, Finset.mem_filter] at hi_mem
        exact lt_irrefl _ hi_mem.2
    exact Finset.card_lt_card hsub

private def finCastOrderEmb {m n : ℕ} (h : m = n) : Fin m ↪o Fin n where
  toFun i := ⟨i.1, by omega⟩
  inj' _ _ hab := Fin.ext (Fin.mk.inj hab)
  map_rel_iff' := Iff.rfl

private lemma containsPattern_red_self (σ : List ℕ) : ContainsPattern (red σ) σ := by
  refine ⟨finCastOrderEmb (length_red σ), fun i j ↦ ?_⟩
  have hi : i.1 < σ.length := Nat.lt_of_lt_of_eq i.2 (length_red σ)
  have hj : j.1 < σ.length := Nat.lt_of_lt_of_eq j.2 (length_red σ)
  change (red σ)[i.1] < (red σ)[j.1] ↔ σ[i.1]'hi < σ[j.1]'hj
  exact red_lt_red_iff σ hi hj

private lemma self_containsPattern_red (σ : List ℕ) : ContainsPattern σ (red σ) := by
  refine ⟨finCastOrderEmb (length_red σ).symm, fun i j ↦ ?_⟩
  have hi : i.1 < (red σ).length := Nat.lt_of_lt_of_eq i.2 (length_red σ).symm
  have hj : j.1 < (red σ).length := Nat.lt_of_lt_of_eq j.2 (length_red σ).symm
  change σ[i.1] < σ[j.1] ↔ (red σ)[i.1]'hi < (red σ)[j.1]'hj
  exact (red_lt_red_iff σ i.2 j.2).symm

/-- `red(σ)` is the unique Cayley permutation of length `σ.length` contained in `σ`. -/
theorem eq_red_of_isCayleyPerm_containsPattern {τ σ : List ℕ} (hτ : IsCayleyPerm τ)
    (hsub : ContainsPattern τ σ) (hlen : τ.length = σ.length) : τ = red σ :=
  eq_of_containsPattern_of_length_eq hτ (isCayleyPerm_red σ)
    (containsPattern_trans hsub (self_containsPattern_red σ)) (hlen.trans (length_red σ).symm)

/-- `red(σ)` contains the exact same patterns as `σ`. -/
theorem containsPattern_red_iff (ρ σ : List ℕ) :
    ContainsPattern ρ (red σ) ↔ ContainsPattern ρ σ :=
  ⟨fun h ↦ containsPattern_trans h (containsPattern_red_self σ),
   fun h ↦ containsPattern_trans h (self_containsPattern_red σ)⟩

/-- A pattern `ρ ∈ \P` is contained in `σ` if and only if `ρ` is the reduction of some
subsequence `(σ_{r_i})` of `σ`. -/
theorem containsPattern_iff_exists_subseq_red {ρ σ : List ℕ} (hρ : IsCayleyPerm ρ) :
    ContainsPattern ρ σ ↔
      ∃ r : Fin ρ.length ↪o Fin σ.length, ρ = red (List.ofFn fun i ↦ σ[(r i).1]) := by
  constructor
  · rintro ⟨r, hr⟩
    let L := List.ofFn fun i : Fin ρ.length ↦ σ[(r i).1]
    have hLlen : ρ.length = L.length := by simp [L]
    refine ⟨r, eq_red_of_isCayleyPerm_containsPattern hρ
      ⟨finCastOrderEmb hLlen, fun i j ↦ ?_⟩ hLlen⟩
    change ρ[i.1] < ρ[j.1] ↔ L[i.1]'(hLlen ▸ i.2) < L[j.1]'(hLlen ▸ j.2)
    simpa [L] using hr i j
  · rintro ⟨r, hred⟩
    let L := List.ofFn fun k : Fin ρ.length ↦ σ[(r k).1]
    have hLlen : (red L).length = ρ.length := by simp [L]
    have hocc : ContainsPattern (red L) σ := by
      refine ⟨(finCastOrderEmb hLlen).trans r, fun i j ↦ ?_⟩
      have hiL : i.1 < L.length := by have h := i.2; simpa using h
      have hjL : j.1 < L.length := by have h := j.2; simpa using h
      change (red L)[i.1] < (red L)[j.1] ↔
        σ[(r ⟨i.1, by simp only [L, List.length_ofFn] at hiL; exact hiL⟩).1] <
          σ[(r ⟨j.1, by simp only [L, List.length_ofFn] at hjL; exact hjL⟩).1]
      have hlt := red_lt_red_iff L hiL hjL
      simpa [L] using hlt
    rwa [← hred] at hocc

/-- The reduction `red(20260) = 10120` has `mdd = 1` and signed diagonal differences
`[1, -1, -1, -1, -4]`. -/
theorem fig_mdd_reduction_right_witness :
    red [2, 0, 2, 6, 0] = [1, 0, 1, 2, 0] ∧ mdd [1, 0, 1, 2, 0] = 1 ∧
      List.ofFn (fun i : Fin 5 ↦ ([1, 0, 1, 2, 0][i.1] : ℤ) - i.1) = [1, -1, -1, -1, -4] := by
  decide

/-! ### Saturated Positions -/

/-- The set `Sat(σ)` of positions of *saturated* entries of `σ`, i.e. indices `i` achieving
`σ[i] - i = mdd(σ)` (equivalently `σ[i] = i + mdd(σ)`). -/
@[expose] def satPositions (σ : List ℕ) : Finset (Fin σ.length) :=
  Finset.univ.filter fun i ↦ σ[i.1] = i.1 + mdd σ

@[simp] theorem mem_satPositions_iff {σ : List ℕ} {i : Fin σ.length} :
    i ∈ satPositions σ ↔ σ[i.1] = i.1 + mdd σ := by
  simp [satPositions]

theorem satPositions_nonempty {σ : List ℕ} (hσ : σ ≠ []) : (satPositions σ).Nonempty := by
  by_cases hmdd : mdd σ = 0
  · have hpos : 0 < σ.length := List.length_pos_of_ne_nil hσ
    have hle := getElem_le_add_mdd σ hpos
    refine ⟨⟨0, hpos⟩, mem_satPositions_iff.mpr ?_⟩
    dsimp only
    omega
  · have hne : (Finset.univ : Finset (Fin σ.length)).Nonempty :=
      ⟨⟨0, List.length_pos_of_ne_nil hσ⟩, Finset.mem_univ _⟩
    obtain ⟨i, _, hi⟩ :=
      Finset.exists_max_image Finset.univ (fun j : Fin σ.length ↦ σ[j.1] - j.1) hne
    refine ⟨i, mem_satPositions_iff.mpr ?_⟩
    have hle : mdd σ ≤ σ[i.1] - i.1 := by
      rw [mdd_def, Finset.sup_le_iff]
      intro b _
      exact hi b (Finset.mem_univ b)
    have hge := sub_le_mdd σ i.2
    omega

/-- Every saturated entry of `σ` is a strict left-to-right maximum (`σ[j] < σ[i]` for `j < i`). -/
theorem lt_of_mem_satPositions {σ : List ℕ} {i : Fin σ.length} (hi : i ∈ satPositions σ)
    {j : ℕ} (hj : j < i.1) : σ[j]'(lt_trans hj i.2) < σ[i.1] := by
  rw [mem_satPositions_iff] at hi
  have hle := getElem_le_add_mdd σ (lt_trans hj i.2)
  omega

/-- The maximum value of a sequence is not necessarily saturated: in `σ = 001`, the maximum value
`1` at index `2` is not saturated (`Sat(001) = {0}`). -/
theorem not_saturated_max_witness :
    (⟨2, by decide⟩ : Fin [0, 0, 1].length) ∉ satPositions [0, 0, 1] ∧
      satPositions [0, 0, 1] = {⟨0, by decide⟩} := by
  decide

/-- Deletion criterion for saturated positions: for an inversion sequence `σ` and index
`i < σ.length`, deleting `σ[i]` yields an inversion sequence if and only if every saturated
position of `σ` lies in `{0, ..., i}`. -/
theorem isInvSeq_eraseIdx_iff_satPositions_le {σ : List ℕ} (hσ : IsInvSeq σ)
    {i : ℕ} (hi : i < σ.length) :
    IsInvSeq (σ.eraseIdx i) ↔ ∀ s ∈ satPositions σ, s.1 ≤ i := by
  have hmdd : mdd σ = 0 := (mdd_eq_zero_iff_isInvSeq σ).mpr hσ
  constructor
  · intro herase s hs
    by_contra hgt
    rw [Nat.not_le] at hgt
    have hs_eq : σ[s.1] = s.1 := by
      have := mem_satPositions_iff.mp hs
      omega
    have hidx : s.1 - 1 < (σ.eraseIdx i).length := by
      rw [List.length_eraseIdx_of_lt hi]; omega
    have hle := herase (s.1 - 1) hidx
    rw [List.getElem_eraseIdx] at hle
    split_ifs at hle with hlt
    · omega
    · have heq_idx : s.1 - 1 + 1 = s.1 := by omega
      simp only [heq_idx, hs_eq] at hle
      omega
  · intro hsat j hj
    rw [List.length_eraseIdx_of_lt hi] at hj
    rw [List.getElem_eraseIdx]
    split_ifs with hji
    · exact hσ j (lt_trans hj (Nat.sub_lt (Nat.zero_lt_of_lt hi) zero_lt_one))
    · have hj1 : j + 1 < σ.length := by omega
      have hnot_sat : (⟨j + 1, hj1⟩ : Fin σ.length) ∉ satPositions σ := by
        intro hmem
        have := hsat _ hmem
        dsimp at this
        omega
      rw [mem_satPositions_iff, hmdd, add_zero] at hnot_sat
      dsimp at hnot_sat
      have hle := hσ (j + 1) hj1
      omega

end Papers.arxiv_2602_12130
