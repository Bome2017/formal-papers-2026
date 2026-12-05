module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Soumya Nalli, Karthikeya Polisetty,
   Jayalal Sarma, "On Condensation of Block Sensitivity, Certificate Complexity and the
   $\mathsf{AND}$ (and $\mathsf{OR}$) Decision Tree Complexity", arXiv:2602.01042,
   https://arxiv.org/abs/2602.01042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01042.AndOrTrees
public import CslibFrontier.Foundations.BooleanAnalysis.Tribes
import Mathlib.Tactic.Linarith

/-!
# Zero-Depth and AND/OR Decision Tree Complexity of Tribes

This module formalizes Lemma 4.1
($\mathsf{D}_0(\mathsf{TRIBES}_n) = \mathsf{D}_\wedge(\mathsf{TRIBES}_n) = n^2 - n + 1$),
its De Morgan dual for $f' = \bigvee_{i=1}^n \bigwedge_{j=1}^n x[i, j]$
(`Cslib.BitString.tribes n n`), and the source-note counterexample showing that bare $f'$ condenses
losslessly under restriction to $\mathsf{D}_\vee(f')$ variables (motivating the cheat-sheet
construction in `TribesCheatSheet.lean` for Corollary 4.3 of `arXiv:2602.01042`).

## Main definitions

* `Papers.arxiv_2602_01042.tribesAndOr`:
  $\mathsf{TRIBES}_n(x) = \bigwedge_{i=1}^n \bigvee_{j=1}^n x[i, j]$.
* `Papers.arxiv_2602_01042.IsTribesAdv`: the row-adversary invariant on partial assignments of
  `Fin (n * n)`, reused in `TribesCheatSheet.lean`.

## Main results

* `Papers.arxiv_2602_01042.zeroComplexity_tribesAndOr`: Lemma 4.1,
  $\mathsf{D}_0(\mathsf{TRIBES}_n) = n^2 - n + 1$ for $n \ge 1$.
* `Papers.arxiv_2602_01042.andComplexity_tribesAndOr`:
  $\mathsf{D}_\wedge(\mathsf{TRIBES}_n) = n^2 - n + 1$ for $n \ge 1$.
* `Papers.arxiv_2602_01042.oneComplexity_tribesOrAnd`, `orComplexity_tribesOrAnd`:
  $\mathsf{D}_1(f') = \mathsf{D}_\vee(f') = n^2 - n + 1$ for $n \ge 1$.
* `Papers.arxiv_2602_01042.tribesOrAnd_condenses_orComplexity`: counterexample showing bare
  $f' = \bigvee_{i=1}^n \bigwedge_{j=1}^n x[i, j]$ condenses losslessly.
-/

public section

namespace Papers.arxiv_2602_01042

open Cslib Cslib.BitString Cslib.DecisionTree Finset

/-- The AND-of-ORs tribes function $\mathsf{TRIBES}_n(x) = \bigwedge_{i=1}^n \bigvee_{j=1}^n x[i,j]$
on $n^2$ variables (Section 4 of `arXiv:2602.01042`). -/
@[expose] def tribesAndOr (n : ℕ) (x : BitString (n * n)) : Bool :=
  decide (∀ i : Fin n, ∃ j : Fin n, x (finProdFinEquiv (i, j)) = true)

theorem tribesAndOr_eq_true_iff {n : ℕ} {x : BitString (n * n)} :
    tribesAndOr n x = true ↔ ∀ i : Fin n, ∃ j : Fin n, x (finProdFinEquiv (i, j)) = true :=
  decide_eq_true_iff

/-- `tribesAndOr n` is the exact De Morgan dual of `Cslib.BitString.tribes n n`. -/
theorem tribesAndOr_eq_not_tribes_not (n : ℕ) (x : BitString (n * n)) :
    tribesAndOr n x = !Cslib.BitString.tribes n n (fun idx ↦ !x idx) := by
  by_cases h : ∀ i : Fin n, ∃ j : Fin n, x (finProdFinEquiv (i, j)) = true
  · rw [tribesAndOr_eq_true_iff.mpr h]
    have hf : Cslib.BitString.tribes n n (fun idx ↦ !x idx) = false := by
      rw [← Bool.not_eq_true, tribes_eq_true_iff]
      rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := h i
      have := hi j
      simp [hj] at this
    simp [hf]
  · have hf : tribesAndOr n x = false := by
      rw [← Bool.not_eq_true, tribesAndOr_eq_true_iff]; exact h
    rw [hf]
    push Not at h
    obtain ⟨i, hi⟩ := h
    have ht : Cslib.BitString.tribes n n (fun idx ↦ !x idx) = true := by
      rw [tribes_eq_true_iff]
      refine ⟨i, fun j ↦ ?_⟩
      cases hx : x (finProdFinEquiv (i, j))
      · rfl
      · exact absurd hx (hi j)
    simp [ht]

/-! ## Row-Adversary Invariant for $\mathsf{TRIBES}_n$ -/

/-- The row-adversary invariant on a partial assignment `ρ` of `Fin (n * n)`:
1. Any row with a free coordinate has only `false` among its fixed coordinates.
2. Any completely fixed row has at most one `true` coordinate.
3. If `ρ` still has a free coordinate, every completely fixed row has at least one `true` bit.
4. If `ρ` has no free coordinates, at least one row is all `false`. -/
structure IsTribesAdv {n : ℕ} (ρ : PartialAssignment (Fin (n * n))) : Prop where
  row_open_no_true :
    ∀ i : Fin n, (∃ j : Fin n, ρ (finProdFinEquiv (i, j)) = none) →
      ∀ j : Fin n, ρ (finProdFinEquiv (i, j)) ≠ some true
  row_at_most_one_true :
    ∀ i : Fin n, (Finset.univ.filter fun j : Fin n ↦
      ρ (finProdFinEquiv (i, j)) = some true).card ≤ 1
  row_full_has_true_of_nonempty :
    ρ.free.Nonempty → ∀ i : Fin n, (∀ j : Fin n, ρ (finProdFinEquiv (i, j)) ≠ none) →
      ∃ j : Fin n, ρ (finProdFinEquiv (i, j)) = some true
  all_fixed_has_false_row :
    ρ.free = ∅ → ∃ i : Fin n, ∀ j : Fin n, ρ (finProdFinEquiv (i, j)) = some false

/-- The empty partial assignment satisfies `IsTribesAdv` for `n ≥ 1`. -/
theorem isTribesAdv_empty {n : ℕ} (hn : 1 ≤ n) :
    IsTribesAdv (PartialAssignment.empty : PartialAssignment (Fin (n * n))) where
  row_open_no_true := fun _ _ _ h ↦ by simp at h
  row_at_most_one_true := fun _ ↦ by simp
  row_full_has_true_of_nonempty := fun _ i hfull ↦
    absurd rfl (hfull ⟨0, hn⟩)
  all_fixed_has_false_row := fun hemp ↦ by
    exfalso
    have hmem : finProdFinEquiv (⟨0, hn⟩, ⟨0, hn⟩) ∈
        (PartialAssignment.empty : PartialAssignment (Fin (n * n))).free := by simp
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem

/-- While `ρ.free` is nonempty, `IsTribesAdv ρ` allows completing `ρ` to either value `b`. -/
theorem isTribesAdv_exists_completion {n : ℕ} {ρ : PartialAssignment (Fin (n * n))}
    (hadv : IsTribesAdv ρ) (hne : ρ.free.Nonempty) (b : Bool) :
    ∃ x : BitString (n * n), ρ.Agrees x ∧ tribesAndOr n x = b := by
  cases b with
  | true =>
    refine ⟨ρ.fill (fun _ ↦ true), PartialAssignment.agrees_fill ρ _, ?_⟩
    rw [tribesAndOr_eq_true_iff]
    intro i
    by_cases hopen : ∃ j : Fin n, ρ (finProdFinEquiv (i, j)) = none
    · obtain ⟨j, hj⟩ := hopen
      exact ⟨j, by simp [PartialAssignment.fill_of_eq_none hj]⟩
    · push Not at hopen
      obtain ⟨j, hj⟩ := hadv.row_full_has_true_of_nonempty hne i hopen
      exact ⟨j, by simp [PartialAssignment.fill_of_eq_some hj]⟩
  | false =>
    refine ⟨ρ.fill (fun _ ↦ false), PartialAssignment.agrees_fill ρ _, ?_⟩
    rw [← Bool.not_eq_true, tribesAndOr_eq_true_iff]
    obtain ⟨idx, hidx⟩ := hne
    obtain ⟨⟨i₀, j₀⟩, rfl⟩ := finProdFinEquiv.surjective idx
    have hnone : ρ (finProdFinEquiv (i₀, j₀)) = none := PartialAssignment.mem_free.mp hidx
    intro hall
    obtain ⟨j, hj⟩ := hall i₀
    cases hρ : ρ (finProdFinEquiv (i₀, j)) with
    | none =>
      rw [PartialAssignment.fill_of_eq_none hρ] at hj
      exact Bool.false_ne_true hj
    | some v =>
      cases v with
      | false =>
        rw [PartialAssignment.fill_of_eq_some hρ] at hj
        exact Bool.false_ne_true hj
      | true =>
        exact hadv.row_open_no_true i₀ ⟨j₀, hnone⟩ j hρ

/-- Adversary response bit when a free coordinate `idx` is queried under `ρ`. -/
@[expose] def tribesAdvReply {n : ℕ} (ρ : PartialAssignment (Fin (n * n)))
    (idx : Fin (n * n)) : Bool :=
  let i := (finProdFinEquiv.symm idx).1
  decide ((Finset.univ.filter fun j : Fin n ↦ ρ (finProdFinEquiv (i, j)) = none).card = 1 ∧
    1 < ρ.free.card)

/-- Answering a free coordinate `idx` by `tribesAdvReply ρ idx` preserves `IsTribesAdv`. -/
theorem isTribesAdv_update {n : ℕ} {ρ : PartialAssignment (Fin (n * n))}
    (hadv : IsTribesAdv ρ) {idx : Fin (n * n)} (hfree : ρ idx = none) :
    IsTribesAdv (Function.update ρ idx (some (tribesAdvReply ρ idx))) := by
  obtain ⟨⟨i₀, j₀⟩, rfl⟩ := finProdFinEquiv.surjective idx
  set b := tribesAdvReply ρ (finProdFinEquiv (i₀, j₀))
  set ρ' : PartialAssignment (Fin (n * n)) := Function.update ρ (finProdFinEquiv (i₀, j₀)) (some b)
  let rowFree := Finset.univ.filter fun j : Fin n ↦ ρ (finProdFinEquiv (i₀, j)) = none
  have hj₀_mem : j₀ ∈ rowFree := mem_filter.mpr ⟨mem_univ _, hfree⟩
  have hfree_mem : finProdFinEquiv (i₀, j₀) ∈ ρ.free := PartialAssignment.mem_free.mpr hfree
  have hb_def : b = decide (rowFree.card = 1 ∧ 1 < ρ.free.card) := by
    simp [b, tribesAdvReply, rowFree]
  have hfree_eq : ρ'.free = ρ.free.erase (finProdFinEquiv (i₀, j₀)) :=
    PartialAssignment.free_update ρ _ b
  constructor
  · -- row_open_no_true
    intro i ⟨j_open, hj_open⟩ j hj_true
    by_cases hi : i = i₀
    · subst hi
      have hjopen_ne : j_open ≠ j₀ := by
        intro heq; subst heq; simp only [ρ', Function.update_self, reduceCtorEq] at hj_open
      have hjopen_none : ρ (finProdFinEquiv (i, j_open)) = none := by
        have hne : finProdFinEquiv (i, j_open) ≠ finProdFinEquiv (i, j₀) :=
          fun h ↦ hjopen_ne (congrArg Prod.snd (finProdFinEquiv.injective h))
        simpa [ρ', Function.update_of_ne hne] using hj_open
      have hcard_ge2 : 2 ≤ rowFree.card := by
        have hsub : ({j₀, j_open} : Finset (Fin n)) ⊆ rowFree := by
          intro k hk
          simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact hj₀_mem
          · exact mem_filter.mpr ⟨mem_univ _, hjopen_none⟩
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair hjopen_ne.symm] at h2
        exact h2
      have hbf : b = false := by rw [hb_def, decide_eq_false_iff_not]; omega
      by_cases hjj : j = j₀
      · subst hjj; simp [ρ', hbf] at hj_true
      · have hne : finProdFinEquiv (i, j) ≠ finProdFinEquiv (i, j₀) :=
          fun h ↦ hjj (congrArg Prod.snd (finProdFinEquiv.injective h))
        rw [show ρ' (finProdFinEquiv (i, j)) = ρ (finProdFinEquiv (i, j)) from
          Function.update_of_ne hne _ _] at hj_true
        exact hadv.row_open_no_true i ⟨j₀, hfree⟩ j hj_true
    · have hne1 : finProdFinEquiv (i, j_open) ≠ finProdFinEquiv (i₀, j₀) :=
        fun h ↦ hi (congrArg Prod.fst (finProdFinEquiv.injective h))
      have hne2 : finProdFinEquiv (i, j) ≠ finProdFinEquiv (i₀, j₀) :=
        fun h ↦ hi (congrArg Prod.fst (finProdFinEquiv.injective h))
      rw [show ρ' (finProdFinEquiv (i, j_open)) = ρ (finProdFinEquiv (i, j_open)) from
        Function.update_of_ne hne1 _ _] at hj_open
      rw [show ρ' (finProdFinEquiv (i, j)) = ρ (finProdFinEquiv (i, j)) from
        Function.update_of_ne hne2 _ _] at hj_true
      exact hadv.row_open_no_true i ⟨j_open, hj_open⟩ j hj_true
  · -- row_at_most_one_true
    intro i
    by_cases hi : i = i₀
    · subst hi
      refine Finset.card_le_one.mpr fun j₁ h₁ j₂ h₂ ↦ ?_
      simp only [mem_filter, mem_univ, true_and] at h₁ h₂
      have h1_eq : j₁ = j₀ := by
        by_contra hne
        have hne' : finProdFinEquiv (i, j₁) ≠ finProdFinEquiv (i, j₀) :=
          fun h ↦ hne (congrArg Prod.snd (finProdFinEquiv.injective h))
        rw [show ρ' (finProdFinEquiv (i, j₁)) = ρ (finProdFinEquiv (i, j₁)) from
          Function.update_of_ne hne' _ _] at h₁
        exact hadv.row_open_no_true i ⟨j₀, hfree⟩ j₁ h₁
      have h2_eq : j₂ = j₀ := by
        by_contra hne
        have hne' : finProdFinEquiv (i, j₂) ≠ finProdFinEquiv (i, j₀) :=
          fun h ↦ hne (congrArg Prod.snd (finProdFinEquiv.injective h))
        rw [show ρ' (finProdFinEquiv (i, j₂)) = ρ (finProdFinEquiv (i, j₂)) from
          Function.update_of_ne hne' _ _] at h₂
        exact hadv.row_open_no_true i ⟨j₀, hfree⟩ j₂ h₂
      exact h1_eq.trans h2_eq.symm
    · have heq : (Finset.univ.filter fun j : Fin n ↦ ρ' (finProdFinEquiv (i, j)) = some true) =
          Finset.univ.filter fun j : Fin n ↦ ρ (finProdFinEquiv (i, j)) = some true := by
        ext j
        have hne : finProdFinEquiv (i, j) ≠ finProdFinEquiv (i₀, j₀) :=
          fun h ↦ hi (congrArg Prod.fst (finProdFinEquiv.injective h))
        simp [ρ', Function.update_of_ne hne]
      rw [heq]
      exact hadv.row_at_most_one_true i
  · -- row_full_has_true_of_nonempty
    intro hne' i hfull
    have hcard_gt1 : 1 < ρ.free.card := by
      have hpos : 0 < ρ'.free.card := hne'.card_pos
      rw [hfree_eq] at hpos
      have := Finset.card_erase_add_one hfree_mem
      omega
    by_cases hi : i = i₀
    · subst hi
      have hrow1 : rowFree.card = 1 := by
        have hsub : rowFree = {j₀} := by
          ext j
          simp only [rowFree, mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro hj
            by_contra hne
            have hne' : finProdFinEquiv (i, j) ≠ finProdFinEquiv (i, j₀) :=
              fun h ↦ hne (congrArg Prod.snd (finProdFinEquiv.injective h))
            have h' := hfull j
            rw [show ρ' (finProdFinEquiv (i, j)) = ρ (finProdFinEquiv (i, j)) from
              Function.update_of_ne hne' _ _] at h'
            exact h' hj
          · rintro rfl; exact hfree
        rw [hsub, card_singleton]
      have hbt : b = true := by rw [hb_def, decide_eq_true ⟨hrow1, hcard_gt1⟩]
      exact ⟨j₀, by simp [ρ', hbt]⟩
    · have hfull_old : ∀ j : Fin n, ρ (finProdFinEquiv (i, j)) ≠ none := fun j ↦ by
        have hne : finProdFinEquiv (i, j) ≠ finProdFinEquiv (i₀, j₀) :=
          fun h ↦ hi (congrArg Prod.fst (finProdFinEquiv.injective h))
        simpa [ρ', Function.update_of_ne hne] using hfull j
      obtain ⟨j, hj⟩ := hadv.row_full_has_true_of_nonempty ⟨_, hfree_mem⟩ i hfull_old
      have hne : finProdFinEquiv (i, j) ≠ finProdFinEquiv (i₀, j₀) :=
        fun h ↦ hi (congrArg Prod.fst (finProdFinEquiv.injective h))
      exact ⟨j, by simpa [ρ', Function.update_of_ne hne] using hj⟩
  · -- all_fixed_has_false_row
    intro hemp
    have hcard1 : ρ.free.card = 1 := by
      have h0 : ρ'.free.card = 0 := by rw [hemp]; simp
      rw [hfree_eq] at h0
      have := Finset.card_erase_add_one hfree_mem
      omega
    have hbf : b = false := by rw [hb_def, decide_eq_false_iff_not]; omega
    refine ⟨i₀, fun j ↦ ?_⟩
    by_cases hjj : j = j₀
    · subst hjj; simp [ρ', hbf]
    · have hne : finProdFinEquiv (i₀, j) ≠ finProdFinEquiv (i₀, j₀) :=
        fun h ↦ hjj (congrArg Prod.snd (finProdFinEquiv.injective h))
      rw [show ρ' (finProdFinEquiv (i₀, j)) = ρ (finProdFinEquiv (i₀, j)) from
        Function.update_of_ne hne _ _]
      cases hρ : ρ (finProdFinEquiv (i₀, j)) with
      | none =>
        exfalso
        have hmem : finProdFinEquiv (i₀, j) ∈ ρ'.free := by
          rw [hfree_eq]
          exact mem_erase.mpr ⟨hne, PartialAssignment.mem_free.mpr hρ⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      | some v =>
        cases v with
        | false => rfl
        | true => exact absurd hρ (hadv.row_open_no_true i₀ ⟨j₀, hfree⟩ j)

/-- Number of coordinates fixed to `false` by a partial assignment `ρ`. -/
@[expose] def falseCount {ι : Type*} [Fintype ι] (ρ : PartialAssignment ι) : ℕ :=
  (Finset.univ.filter fun i : ι ↦ ρ i = some false).card

/-- Number of coordinates fixed to `true` by a partial assignment `ρ`. -/
@[expose] def trueCount {ι : Type*} [Fintype ι] (ρ : PartialAssignment ι) : ℕ :=
  (Finset.univ.filter fun i : ι ↦ ρ i = some true).card

/-- Characterization of `falseCount` as a filtered cardinality. -/
theorem falseCount_eq_card_filter {ι : Type*} [Fintype ι] (ρ : PartialAssignment ι) :
    falseCount ρ = (Finset.univ.filter fun i : ι ↦ ρ i = some false).card := rfl

/-- Characterization of `trueCount` as a filtered cardinality. -/
theorem trueCount_eq_card_filter {ι : Type*} [Fintype ι] (ρ : PartialAssignment ι) :
    trueCount ρ = (Finset.univ.filter fun i : ι ↦ ρ i = some true).card := rfl

/-- The empty partial assignment has zero coordinates fixed to `false`. -/
theorem falseCount_empty {ι : Type*} [Fintype ι] :
    falseCount (PartialAssignment.empty : PartialAssignment ι) = 0 := by
  simp [falseCount]

/-- Every coordinate is either free, fixed to `false`, or fixed to `true`. -/
theorem card_free_add_falseCount_add_trueCount {ι : Type*} [Fintype ι]
    (ρ : PartialAssignment ι) :
    ρ.free.card + falseCount ρ + trueCount ρ = Fintype.card ι := by
  classical
  have hdisj1 : Disjoint ρ.free (Finset.univ.filter fun i : ι ↦ ρ i = some false) :=
    disjoint_left.mpr fun i h1 h2 ↦ by
      have := PartialAssignment.mem_free.mp h1
      have := (mem_filter.mp h2).2
      simp_all
  have hdisj2 : Disjoint (ρ.free ∪ Finset.univ.filter fun i : ι ↦ ρ i = some false)
      (Finset.univ.filter fun i : ι ↦ ρ i = some true) :=
    disjoint_left.mpr fun i h1 h2 ↦ by
      have h2' := (mem_filter.mp h2).2
      rcases mem_union.mp h1 with h1' | h1'
      · have := PartialAssignment.mem_free.mp h1'; simp_all
      · have := (mem_filter.mp h1').2; simp_all
  have hunion : (ρ.free ∪ Finset.univ.filter fun i : ι ↦ ρ i = some false) ∪
      (Finset.univ.filter fun i : ι ↦ ρ i = some true) = Finset.univ := by
    ext i
    simp only [mem_union, PartialAssignment.mem_free, mem_filter, mem_univ, true_and, iff_true]
    cases ρ i with
    | none => exact Or.inl (Or.inl rfl)
    | some b =>
      cases b with
      | false => exact Or.inl (Or.inr rfl)
      | true => exact Or.inr rfl
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    card_univ] at hcard
  exact hcard

/-- If `IsTribesAdv ρ` and `ρ.free = ∅` (`n ≥ 1`), then `falseCount ρ ≥ n ^ 2 - n + 1`. -/
theorem isTribesAdv_falseCount_ge {n : ℕ} (hn : 1 ≤ n)
    {ρ : PartialAssignment (Fin (n * n))} (hadv : IsTribesAdv ρ) (hemp : ρ.free = ∅) :
    n ^ 2 - n + 1 ≤ falseCount ρ := by
  obtain ⟨i₀, hi₀⟩ := hadv.all_fixed_has_false_row hemp
  have htrue_le : trueCount ρ ≤ n - 1 := by
    let T := Finset.univ.filter fun idx : Fin (n * n) ↦ ρ idx = some true
    have hbij : T.card = ∑ i : Fin n,
        (Finset.univ.filter fun j : Fin n ↦ ρ (finProdFinEquiv (i, j)) = some true).card := by
      have h1 : T.card = (Finset.univ.sigma fun i : Fin n ↦
          Finset.univ.filter fun j : Fin n ↦ ρ (finProdFinEquiv (i, j)) = some true).card := by
        refine Finset.card_bij
          (fun idx _ ↦ ⟨(finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2⟩) ?_ ?_ ?_
        · intro idx hidx
          simp only [mem_sigma, mem_univ, true_and, mem_filter, Prod.mk.eta, Equiv.apply_symm_apply]
          exact (mem_filter.mp hidx).2
        · intro a _ b _ h
          exact finProdFinEquiv.symm.injective
            (Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h))
        · intro ⟨i, j⟩ hmem
          simp only [mem_sigma, mem_univ, true_and, mem_filter] at hmem
          exact ⟨finProdFinEquiv (i, j), mem_filter.mpr ⟨mem_univ _, hmem⟩, by simp⟩
      rw [h1, card_sigma]
    have hi₀_zero :
        (Finset.univ.filter fun j : Fin n ↦ ρ (finProdFinEquiv (i₀, j)) = some true).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      rw [hi₀ j]
      simp
    have hsum_le : ∑ i : Fin n,
        (Finset.univ.filter fun j : Fin n ↦ ρ (finProdFinEquiv (i, j)) = some true).card ≤
        n - 1 := by
      rw [← Finset.add_sum_erase _ _ (mem_univ i₀), hi₀_zero, zero_add]
      calc ∑ i ∈ Finset.univ.erase i₀,
            (Finset.univ.filter fun j : Fin n ↦ ρ (finProdFinEquiv (i, j)) = some true).card
          ≤ ∑ _i ∈ Finset.univ.erase i₀, 1 :=
            Finset.sum_le_sum fun i _ ↦ hadv.row_at_most_one_true i
        _ = (Finset.univ.erase i₀).card := by simp
        _ = n - 1 := by rw [card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
    exact hbij.le.trans hsum_le
  have htot := card_free_add_falseCount_add_trueCount ρ
  rw [hemp, card_empty, zero_add, Fintype.card_fin] at htot
  have hsq : n ^ 2 = n * n := sq n
  have hnle : n ≤ n * n := Nat.le_mul_of_pos_left n hn
  omega

/-- Updating a free coordinate to `some false` increases `falseCount` by `1`. -/
theorem falseCount_update_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : PartialAssignment ι) {i : ι} (hfree : ρ i = none) :
    falseCount (Function.update ρ i (some false)) = falseCount ρ + 1 := by
  have heq : (Finset.univ.filter fun j : ι ↦ Function.update ρ i (some false) j = some false) =
      insert i (Finset.univ.filter fun j : ι ↦ ρ j = some false) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hnot : i ∉ Finset.univ.filter fun j : ι ↦ ρ j = some false := by
    simp [hfree]
  rw [falseCount, heq, Finset.card_insert_of_notMem hnot, falseCount]

/-- Updating a free coordinate to `some true` leaves `falseCount` unchanged. -/
theorem falseCount_update_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : PartialAssignment ι) {i : ι} (hfree : ρ i = none) :
    falseCount (Function.update ρ i (some true)) = falseCount ρ := by
  have heq : (Finset.univ.filter fun j : ι ↦ Function.update ρ i (some true) j = some false) =
      Finset.univ.filter fun j : ι ↦ ρ j = some false := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [hfree]
    · simp [Function.update_of_ne hj]
  rw [falseCount, heq, falseCount]

/-- Inductive lower bound along the adversary: `zeroDepth t + falseCount ρ ≥ n ^ 2 - n + 1`. -/
private theorem tribesAndOr_zeroDepth_add_falseCount_ge {n : ℕ} (hn : 1 ≤ n)
    (t : DecisionTree (Fin (n * n)) Bool) :
    ∀ ρ : PartialAssignment (Fin (n * n)), IsTribesAdv ρ →
      (∀ x, ρ.Agrees x → t.eval x = tribesAndOr n x) →
      n ^ 2 - n + 1 ≤ zeroDepth t + falseCount ρ := by
  induction t with
  | leaf b =>
    intro ρ hadv hcomp
    by_cases hne : ρ.free.Nonempty
    · exfalso
      obtain ⟨x₀, hx₀A, hx₀⟩ := isTribesAdv_exists_completion hadv hne false
      obtain ⟨x₁, hx₁A, hx₁⟩ := isTribesAdv_exists_completion hadv hne true
      have h0 := hcomp x₀ hx₀A
      have h1 := hcomp x₁ hx₁A
      simp only [eval_leaf] at h0 h1
      rw [hx₀] at h0
      rw [hx₁] at h1
      exact Bool.false_ne_true (h0.symm.trans h1)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simpa only [zeroDepth_leaf, zero_add] using isTribesAdv_falseCount_ge hn hadv hne
  | node idx t₀ t₁ ih₀ ih₁ =>
    intro ρ hadv hcomp
    cases hρ : ρ idx with
    | some v =>
      cases v with
      | false =>
        have h0 := ih₀ ρ hadv fun x hx ↦ by
          have := hcomp x hx
          simpa only [DecisionTree.eval_node, hx idx false hρ, Bool.cond_false] using this
        simp only [zeroDepth_node]
        omega
      | true =>
        have h1 := ih₁ ρ hadv fun x hx ↦ by
          have := hcomp x hx
          simpa only [DecisionTree.eval_node, hx idx true hρ, Bool.cond_true] using this
        simp only [zeroDepth_node]
        omega
    | none =>
      have hadv' := isTribesAdv_update hadv hρ
      cases hb : tribesAdvReply ρ idx with
      | false =>
        rw [hb] at hadv'
        have h0 := ih₀ (Function.update ρ idx (some false)) hadv' fun x hx ↦ by
          have hA : ρ.Agrees x := fun j c hj ↦
            hx j c (by
              have hne : j ≠ idx := fun h ↦ by subst h; simp [hρ] at hj
              rw [Function.update_of_ne hne]; exact hj)
          have hxi : x idx = false := hx idx false (by simp)
          have := hcomp x hA
          simpa only [DecisionTree.eval_node, hxi, Bool.cond_false] using this
        rw [falseCount_update_false ρ hρ] at h0
        simp only [zeroDepth_node]
        omega
      | true =>
        rw [hb] at hadv'
        have h1 := ih₁ (Function.update ρ idx (some true)) hadv' fun x hx ↦ by
          have hA : ρ.Agrees x := fun j c hj ↦
            hx j c (by
              have hne : j ≠ idx := fun h ↦ by subst h; simp [hρ] at hj
              rw [Function.update_of_ne hne]; exact hj)
          have hxi : x idx = true := hx idx true (by simp)
          have := hcomp x hA
          simpa only [DecisionTree.eval_node, hxi, Bool.cond_true] using this
        rw [falseCount_update_true ρ hρ] at h1
        simp only [zeroDepth_node]
        omega

/-- Lower bound of Lemma 4.1: $\mathsf{D}_0(\mathsf{TRIBES}_n) \ge n^2 - n + 1$ for $n \ge 1$. -/
theorem zeroComplexity_tribesAndOr_ge {n : ℕ} (hn : 1 ≤ n) :
    n ^ 2 - n + 1 ≤ zeroComplexity (tribesAndOr n) := by
  rw [le_zeroComplexity_iff]
  intro t ht
  have h := tribesAndOr_zeroDepth_add_falseCount_ge hn t PartialAssignment.empty
    (isTribesAdv_empty hn) (fun x _ ↦ ht x)
  have h0 : falseCount (PartialAssignment.empty : PartialAssignment (Fin (n * n))) = 0 := by
    simp [falseCount]
  omega

/-! ## Matching Upper Bound $\mathsf{D}_\wedge(\mathsf{TRIBES}_n) \le n^2 - n + 1$ -/

/-- Graft single-bit `AND`-queries along a list `l`, recording observed bits in `a`. -/
private def andGraft {ι β : Type*} [DecidableEq ι] :
    List ι → ((ι → Bool) → AndDecisionTree ι β) → (ι → Bool) → AndDecisionTree ι β
  | [], k, a => k a
  | i :: l, k, a =>
    .node {i} (andGraft l k (Function.update a i false))
              (andGraft l k (Function.update a i true))

private theorem eval_andGraft {ι β : Type*} [DecidableEq ι]
    (l : List ι) (k : (ι → Bool) → AndDecisionTree ι β) (a x : ι → Bool) :
    (andGraft l k a).eval x = (k fun j ↦ if j ∈ l then x j else a j).eval x := by
  induction l generalizing a with
  | nil => simp [andGraft]
  | cons i l ih =>
    have hstep : (andGraft (i :: l) k a).eval x =
        (andGraft l k (Function.update a i (x i))).eval x := by
      cases hx : x i <;> simp [andGraft, hx]
    rw [hstep, ih]
    congr 2 with j : 1
    by_cases hj : j ∈ l
    · simp [hj]
    · by_cases hji : j = i
      · subst hji; simp
      · simp [hj, hji]

private theorem depth_andGraft_le {ι β : Type*} [DecidableEq ι]
    (l : List ι) (k : (ι → Bool) → AndDecisionTree ι β) (a : ι → Bool) {d : ℕ}
    (hk : ∀ b, (k b).depth ≤ d) : (andGraft l k a).depth ≤ l.length + d := by
  induction l generalizing a with
  | nil => simpa [andGraft] using hk a
  | cons i l ih =>
    simp only [andGraft, AndDecisionTree.depth_node, List.length_cons]
    have h0 := ih (Function.update a i false)
    have h1 := ih (Function.update a i true)
    omega

/-- Upper bound of Lemma 4.1 (Section 4, 2-step `AND`-query strategy):
$\mathsf{D}_\wedge(\mathsf{TRIBES}_n) \le n^2 - n + 1$ for $n \ge 1$. -/
theorem andComplexity_tribesAndOr_le {n : ℕ} (hn : 1 ≤ n) :
    AndDecisionTree.complexity (tribesAndOr n) ≤ n ^ 2 - n + 1 := by
  let Q : Finset (Fin (n * n)) :=
    Finset.univ.filter fun idx ↦ (finProdFinEquiv.symm idx).2.val < n - 1
  have hQcard : Q.card = n * (n - 1) := by
    have hbij : Q.card = (Finset.univ (α := Fin n) ×ˢ Finset.univ (α := Fin (n - 1))).card := by
      refine Finset.card_bij
        (fun idx hidx ↦ ((finProdFinEquiv.symm idx).1,
          ⟨(finProdFinEquiv.symm idx).2.val, (mem_filter.mp hidx).2⟩)) ?_ ?_ ?_
      · intro _ _; simp
      · intro a ha b hb h
        have ⟨h1, h2'⟩ := Prod.mk.inj h
        have hval := congrArg Fin.val h2'
        have h2 : (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2 := Fin.ext hval
        exact finProdFinEquiv.symm.injective (Prod.ext h1 h2)
      · intro ⟨i, j⟩ _
        have hjlt : j.val < n := by omega
        refine ⟨finProdFinEquiv (i, ⟨j.val, hjlt⟩), ?_, ?_⟩
        · simp only [Q, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
          exact j.isLt
        · simp only [Equiv.symm_apply_apply, Fin.eta]
    simpa [card_product] using hbij
  let finalQuery (a : BitString (n * n)) : AndDecisionTree (Fin (n * n)) Bool :=
    let badRows : Finset (Fin n) :=
      Finset.univ.filter fun i : Fin n ↦
        ∀ j : Fin n, j.val < n - 1 → a (finProdFinEquiv (i, j)) = false
    let S : Finset (Fin (n * n)) :=
      badRows.image fun i ↦ finProdFinEquiv (i, ⟨n - 1, by omega⟩)
    .node S (.leaf false) (.leaf true)
  let t : AndDecisionTree (Fin (n * n)) Bool :=
    andGraft Q.toList finalQuery (fun _ ↦ false)
  have ht_comp : t.Computes (tribesAndOr n) := by
    intro x
    rw [eval_andGraft]
    set a : BitString (n * n) := fun idx ↦ if idx ∈ Q.toList then x idx else false
    have ha_eq : ∀ i : Fin n, ∀ j : Fin n, j.val < n - 1 →
        a (finProdFinEquiv (i, j)) = x (finProdFinEquiv (i, j)) := by
      intro i j hj
      have hmem : finProdFinEquiv (i, j) ∈ Q.toList := by
        rw [Finset.mem_toList]
        simp only [Q, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
        exact hj
      simp only [a, hmem, ↓reduceIte]
    simp only [finalQuery, AndDecisionTree.eval_node, AndDecisionTree.eval_leaf]
    by_cases h : tribesAndOr n x = true
    · rw [h]
      have hall : ∀ idx ∈ (Finset.univ.filter fun i : Fin n ↦
          ∀ j : Fin n, j.val < n - 1 → a (finProdFinEquiv (i, j)) = false).image
          (fun i ↦ finProdFinEquiv (i, ⟨n - 1, by omega⟩)), x idx = true := by
        intro idx hidx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hidx
        have hbad := (mem_filter.mp hi).2
        obtain ⟨j, hj⟩ := tribesAndOr_eq_true_iff.mp h i
        by_cases hjlt : j.val < n - 1
        · have h0 := hbad j hjlt
          rw [ha_eq i j hjlt, hj] at h0
          exact absurd h0 Bool.false_ne_true.symm
        · have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
          rwa [← hjeq]
      have hdt : ∀ {p : Prop} {d : Decidable p}, p → @decide p d = true :=
        fun hp ↦ decide_eq_true hp
      rw [hdt hall]
      rfl
    · have hf : tribesAndOr n x = false := by
        cases hv : tribesAndOr n x
        · rfl
        · exact absurd hv h
      rw [hf]
      have hnot : ¬ ∀ idx ∈ (Finset.univ.filter fun i : Fin n ↦
          ∀ j : Fin n, j.val < n - 1 → a (finProdFinEquiv (i, j)) = false).image
          (fun i ↦ finProdFinEquiv (i, ⟨n - 1, by omega⟩)), x idx = true := by
        intro hall
        apply h
        rw [tribesAndOr_eq_true_iff]
        intro i
        by_cases hex : ∃ j : Fin n, j.val < n - 1 ∧ x (finProdFinEquiv (i, j)) = true
        · obtain ⟨j, _, hj⟩ := hex; exact ⟨j, hj⟩
        · push Not at hex
          have hbad : i ∈ Finset.univ.filter fun i : Fin n ↦
              ∀ j : Fin n, j.val < n - 1 → a (finProdFinEquiv (i, j)) = false := by
            refine mem_filter.mpr ⟨mem_univ _, fun j hj ↦ ?_⟩
            rw [ha_eq i j hj]
            cases hx : x (finProdFinEquiv (i, j))
            · rfl
            · exact absurd hx (hex j hj)
          exact ⟨⟨n - 1, by omega⟩, hall _ (mem_image.mpr ⟨i, hbad, rfl⟩)⟩
      have hdf : ∀ {p : Prop} {d : Decidable p}, ¬p → @decide p d = false :=
        fun hp ↦ decide_eq_false hp
      rw [hdf hnot]
      rfl
  have hdepth : t.depth ≤ n ^ 2 - n + 1 := by
    have h1 := depth_andGraft_le Q.toList finalQuery (fun _ ↦ false) (d := 1) fun _ ↦ by
      simp [finalQuery]
    have hlen : Q.toList.length = n * (n - 1) := (Finset.length_toList Q).trans hQcard
    have hsq : n * (n - 1) = n ^ 2 - n := by
      rw [Nat.mul_sub_left_distrib, sq, Nat.mul_one]
    exact h1.trans_eq (by rw [hlen, hsq])
  exact (AndDecisionTree.complexity_le_depth ht_comp).trans hdepth

/-- **Lemma 4.1** (Section 4 of `arXiv:2602.01042`):
$\mathsf{D}_0(\mathsf{TRIBES}_n) = n^2 - n + 1$ for all $n \ge 1$. -/
theorem zeroComplexity_tribesAndOr {n : ℕ} (hn : 1 ≤ n) :
    zeroComplexity (tribesAndOr n) = n ^ 2 - n + 1 :=
  le_antisymm
    ((zeroComplexity_le_andComplexity _).trans (andComplexity_tribesAndOr_le hn))
    (zeroComplexity_tribesAndOr_ge hn)

/-- **Matching AND-decision tree complexity of $\mathsf{TRIBES}_n$** (Section 4 of
`arXiv:2602.01042`): $\mathsf{D}_\wedge(\mathsf{TRIBES}_n) = n^2 - n + 1$ for all $n \ge 1$. -/
theorem andComplexity_tribesAndOr {n : ℕ} (hn : 1 ≤ n) :
    AndDecisionTree.complexity (tribesAndOr n) = n ^ 2 - n + 1 :=
  le_antisymm
    (andComplexity_tribesAndOr_le hn)
    ((zeroComplexity_tribesAndOr_ge hn).trans (zeroComplexity_le_andComplexity _))

/-! ## Dual Tribes $f' = \bigvee_{i=1}^n \bigwedge_{j=1}^n x[i, j]$ & Condensation Counterexample -/

/-- Dual of Lemma 4.1 for $f' = \bigvee_{i=1}^n \bigwedge_{j=1}^n x[i, j]$
(`Cslib.BitString.tribes n n`): $\mathsf{D}_1(f') = n^2 - n + 1$ for $n \ge 1$. -/
theorem oneComplexity_tribesOrAnd {n : ℕ} (hn : 1 ≤ n) :
    oneComplexity (Cslib.BitString.tribes n n) = n ^ 2 - n + 1 := by
  have hdual : Cslib.BitString.tribes n n = fun x ↦ !tribesAndOr n (fun idx ↦ !x idx) := by
    funext x
    rw [tribesAndOr_eq_not_tribes_not]
    simp only [Bool.not_not]
  rw [hdual, oneComplexity_dual_eq_zeroComplexity, zeroComplexity_tribesAndOr hn]

/-- Matching `OR`-decision tree complexity of $f' = \bigvee_{i=1}^n \bigwedge_{j=1}^n x[i, j]$:
$\mathsf{D}_\vee(f') = n^2 - n + 1$ for $n \ge 1$. -/
theorem orComplexity_tribesOrAnd {n : ℕ} (hn : 1 ≤ n) :
    OrDecisionTree.complexity (Cslib.BitString.tribes n n) = n ^ 2 - n + 1 := by
  rw [OrDecisionTree.complexity_eq_andComplexity_comp_not]
  have hdual : (fun x ↦ Cslib.BitString.tribes n n (fun idx ↦ !x idx)) =
      fun x ↦ !tribesAndOr n x := by
    funext x
    rw [tribesAndOr_eq_not_tribes_not, Bool.not_not]
  rw [hdual, AndDecisionTree.complexity_not, andComplexity_tribesAndOr hn]

/-- Pull back an `OR`-decision tree along an embedding of coordinates `embed : Fin a → Fin b`. -/
private def pullOrTree {a b : ℕ} (embed : Fin a → Fin b) :
    OrDecisionTree (Fin b) Bool → OrDecisionTree (Fin a) Bool
  | .leaf v => .leaf v
  | .node S t₀ t₁ =>
    .node (Finset.univ.filter fun idx : Fin a ↦ embed idx ∈ S)
      (pullOrTree embed t₀) (pullOrTree embed t₁)

private theorem depth_pullOrTree_le {a b : ℕ} (embed : Fin a → Fin b)
    (u : OrDecisionTree (Fin b) Bool) : (pullOrTree embed u).depth ≤ u.depth := by
  induction u with
  | leaf => exact le_rfl
  | node S t₀ t₁ ih₀ ih₁ =>
    simp only [pullOrTree, OrDecisionTree.depth_node]
    omega

/-- **Case-1 Source Note Counterexample** for literal Corollary 4.3 (`mainv2.tex:405-407`):
the bare function $f' = \bigvee_{i=1}^n \bigwedge_{j=1}^n x[i, j]$ on $n^2$ variables actually
*condenses losslessly* for $\mathsf{D}_\vee$: for every $n \ge 2$, there is a restriction `ρ`
leaving exactly $\mathsf{D}_\vee(f') = n^2 - n + 1$ free variables such that
$\mathsf{D}_\vee(f'|_\rho) \ge (n - 1)^2 - (n - 1) + 1$ (and hence
$3 \cdot \mathsf{D}_\vee(f'|_\rho) \ge \mathsf{D}_\vee(f')$, with ratio $1 - O(1/n)$). Thus
incondensability of $\mathsf{D}_\vee$ requires the cheat sheet $(f')_{CS}$ (proved in
`TribesCheatSheet.lean`). -/
theorem tribesOrAnd_condenses_orComplexity {n : ℕ} (hn : 2 ≤ n) :
    ∃ ρ : PartialAssignment (Fin (n * n)),
      ρ.free.card = OrDecisionTree.complexity (Cslib.BitString.tribes n n) ∧
      (n - 1) ^ 2 - (n - 1) + 1 ≤
        OrDecisionTree.complexity (Cslib.BitString.tribes n n ∘ ρ.fill) ∧
      OrDecisionTree.complexity (Cslib.BitString.tribes n n) ≤
        3 * OrDecisionTree.complexity (Cslib.BitString.tribes n n ∘ ρ.fill) := by
  let m := n - 1
  have hm : 1 ≤ m := by omega
  let ρ : PartialAssignment (Fin (n * n)) := fun idx ↦
    let p := finProdFinEquiv.symm idx
    if p.1.val = m ∧ p.2.val < m then some false else none
  have hfree_card : ρ.free.card = n ^ 2 - n + 1 := by
    have hsupp : ρ.support.card = m := by
      have hbij : ρ.support.card = (Finset.univ (α := Fin m)).card := by
        refine Finset.card_bij
          (fun idx hidx ↦ ⟨(finProdFinEquiv.symm idx).2.val, ?_⟩) ?_ ?_ ?_
        · simp only [PartialAssignment.mem_support, ρ] at hidx
          split_ifs at hidx with h
          · exact h.2
          · simp at hidx
        · intro _ _; simp
        · intro a ha b hb heq
          have hval := congrArg Fin.val heq
          have h2 : (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2 := Fin.ext hval
          simp only [PartialAssignment.mem_support, ρ] at ha hb
          split_ifs at ha with ha'
          · split_ifs at hb with hb'
            · have h1 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 :=
                Fin.ext (ha'.1.trans hb'.1.symm)
              exact finProdFinEquiv.symm.injective (Prod.ext h1 h2)
            · simp at hb
          · simp at ha
        · intro j _
          refine ⟨finProdFinEquiv (⟨m, by omega⟩, ⟨j.val, by omega⟩), ?_, ?_⟩
          · simp only [PartialAssignment.mem_support, ρ, Equiv.symm_apply_apply, j.isLt, and_self,
              ↓reduceIte, Option.isSome_some]
          · simp only [Equiv.symm_apply_apply, Fin.eta]
      simpa using hbij
    have hcomp : ρ.free.card + ρ.support.card = n * n := by
      rw [← PartialAssignment.compl_free, card_add_card_compl, Fintype.card_fin]
    have hsq : n ^ 2 = n * n := sq n
    have hnle : n ≤ n * n := Nat.le_mul_of_pos_left n (by omega)
    omega
  -- Further restrict column `m` in rows `< m` to `true` and row `m` to `false` to recover
  -- `tribes m m` on the upper-left `m × m` subgrid.
  let τ : PartialAssignment (Fin (n * n)) := fun idx ↦
    let p := finProdFinEquiv.symm idx
    if p.1.val = m then some false
    else if p.2.val = m then some true
    else none
  have hτ_ext : τ.Extends ρ := by
    intro idx b hρ
    simp only [ρ] at hρ
    split_ifs at hρ with h
    simp only [Option.some.injEq] at hρ
    subst hρ
    simp only [τ, h.1, ↓reduceIte]
  have hle_τ : OrDecisionTree.complexity (Cslib.BitString.tribes n n ∘ τ.fill) ≤
      OrDecisionTree.complexity (Cslib.BitString.tribes n n ∘ ρ.fill) := by
    have hcomp : Cslib.BitString.tribes n n ∘ τ.fill =
        (Cslib.BitString.tribes n n ∘ ρ.fill) ∘ τ.fill := by
      funext x
      simp only [Function.comp_apply, PartialAssignment.fill_fill_of_extends hτ_ext]
    rw [hcomp]
    exact OrDecisionTree.complexity_comp_fill_le τ _
  let embed : Fin (m * m) → Fin (n * n) := fun idx ↦
    let p := finProdFinEquiv.symm idx
    finProdFinEquiv (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)
  let embedInput (z : BitString (m * m)) : BitString (n * n) := fun idx ↦
    let p := finProdFinEquiv.symm idx
    if h : p.1.val < m ∧ p.2.val < m then
      z (finProdFinEquiv (⟨p.1.val, h.1⟩, ⟨p.2.val, h.2⟩))
    else false
  have hτ_eq : ∀ z : BitString (m * m),
      (Cslib.BitString.tribes n n ∘ τ.fill) (embedInput z) = Cslib.BitString.tribes m m z := by
    intro z
    simp only [Function.comp_apply]
    apply Bool.eq_iff_iff.mpr
    rw [tribes_eq_true_iff, tribes_eq_true_iff]
    constructor
    · rintro ⟨i, hi⟩
      have hilt : i.val < m := by
        by_contra hge
        have him : i.val = m := by omega
        have h0 := hi ⟨0, by omega⟩
        have hτf : τ (finProdFinEquiv (i, ⟨0, by omega⟩)) = some false := by
          simp only [τ, Equiv.symm_apply_apply, him, ↓reduceIte]
        rw [PartialAssignment.fill_of_eq_some hτf] at h0
        exact Bool.false_ne_true h0
      refine ⟨⟨i.val, hilt⟩, fun j ↦ ?_⟩
      have h1 := hi ⟨j.val, by omega⟩
      have hne_i : i.val ≠ m := by omega
      have hne_j : j.val ≠ m := by omega
      have hτn : τ (finProdFinEquiv (i, ⟨j.val, by omega⟩)) = none := by
        simp only [τ, Equiv.symm_apply_apply, hne_i, hne_j, ↓reduceIte]
      rw [PartialAssignment.fill_of_eq_none hτn] at h1
      simpa only [embedInput, Equiv.symm_apply_apply, hilt, j.isLt, and_self, dite_true] using h1
    · rintro ⟨i, hi⟩
      refine ⟨⟨i.val, by omega⟩, fun j ↦ ?_⟩
      have hne_i : i.val ≠ m := by omega
      by_cases hjm : j.val = m
      · have hτt : τ (finProdFinEquiv (⟨i.val, by omega⟩, j)) = some true := by
          simp only [τ, Equiv.symm_apply_apply, hne_i, hjm, ↓reduceIte]
        rw [PartialAssignment.fill_of_eq_some hτt]
      · have hjlt : j.val < m := by omega
        have hτn : τ (finProdFinEquiv (⟨i.val, by omega⟩, j)) = none := by
          simp only [τ, Equiv.symm_apply_apply, hne_i, hjm, ↓reduceIte]
        rw [PartialAssignment.fill_of_eq_none hτn]
        simpa only [embedInput, Equiv.symm_apply_apply, i.isLt, hjlt, and_self, dite_true] using
          hi ⟨j.val, hjlt⟩
  have hproj : OrDecisionTree.complexity (Cslib.BitString.tribes m m) ≤
      OrDecisionTree.complexity (Cslib.BitString.tribes n n ∘ τ.fill) := by
    obtain ⟨t, ht, hd⟩ :=
      OrDecisionTree.exists_computes_depth_eq_complexity (Cslib.BitString.tribes n n ∘ τ.fill)
    have hpull_eval : ∀ u : OrDecisionTree (Fin (n * n)) Bool, ∀ z : BitString (m * m),
        (pullOrTree embed u).eval z = u.eval (embedInput z) := by
      intro u
      induction u with
      | leaf b => intro _; rfl
      | node S t₀ t₁ ih₀ ih₁ =>
        intro z
        simp only [pullOrTree, OrDecisionTree.eval_node]
        have hiff : (∃ idx ∈ Finset.univ.filter (fun idx : Fin (m * m) ↦ embed idx ∈ S),
            z idx = true) ↔ (∃ idx ∈ S, embedInput z idx = true) := by
          constructor
          · rintro ⟨idx, hidx, hz⟩
            refine ⟨embed idx, (mem_filter.mp hidx).2, ?_⟩
            have h1 : (finProdFinEquiv.symm idx).1.val < m := (finProdFinEquiv.symm idx).1.isLt
            have h2 : (finProdFinEquiv.symm idx).2.val < m := (finProdFinEquiv.symm idx).2.isLt
            have hmk : finProdFinEquiv ((⟨(finProdFinEquiv.symm idx).1.val, h1⟩ : Fin m),
                (⟨(finProdFinEquiv.symm idx).2.val, h2⟩ : Fin m)) = idx := by
              rw [Fin.eta, Fin.eta, Prod.mk.eta, Equiv.apply_symm_apply]
            simpa only [embed, embedInput, Equiv.symm_apply_apply, h1, h2, and_self, dite_true,
              hmk] using hz
          · rintro ⟨idx, hidx, hx⟩
            simp only [embedInput] at hx
            split_ifs at hx with h
            refine ⟨finProdFinEquiv (⟨(finProdFinEquiv.symm idx).1.val, h.1⟩,
                ⟨(finProdFinEquiv.symm idx).2.val, h.2⟩), ?_, hx⟩
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            have hemb : embed (finProdFinEquiv (⟨(finProdFinEquiv.symm idx).1.val, h.1⟩,
                ⟨(finProdFinEquiv.symm idx).2.val, h.2⟩)) = idx := by
              simp only [embed, Equiv.symm_apply_apply]
              rw [Fin.eta, Fin.eta, Prod.mk.eta, Equiv.apply_symm_apply]
            rwa [hemb]
        have hdt : ∀ {p : Prop} {d : Decidable p}, p → @decide p d = true :=
          fun hp ↦ decide_eq_true hp
        have hdf : ∀ {p : Prop} {d : Decidable p}, ¬p → @decide p d = false :=
          fun hp ↦ decide_eq_false hp
        by_cases h : ∃ idx ∈ Finset.univ.filter (fun idx : Fin (m * m) ↦ embed idx ∈ S),
            z idx = true
        · rw [hdt h, hdt (hiff.mp h)]
          exact ih₁ z
        · rw [hdf h, hdf (mt hiff.mpr h)]
          exact ih₀ z
    refine (OrDecisionTree.complexity_le_depth (t := pullOrTree embed t) fun z ↦ ?_).trans
      ((depth_pullOrTree_le embed t).trans hd.le)
    rw [hpull_eval t z, ht, hτ_eq z]
  have hlb : m ^ 2 - m + 1 ≤ OrDecisionTree.complexity (Cslib.BitString.tribes n n ∘ ρ.fill) := by
    rw [← orComplexity_tribesOrAnd hm]
    exact hproj.trans hle_τ
  refine ⟨ρ, ?_, hlb, ?_⟩
  · rw [hfree_card, orComplexity_tribesOrAnd (by omega)]
  · rw [orComplexity_tribesOrAnd (by omega)]
    have hm_le : m ≤ m ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left m hm
    have hn_le : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left n (by omega)
    have harith : n ^ 2 - n + 1 ≤ 3 * (m ^ 2 - m + 1) := by
      have hm_eq : m + 1 = n := by omega
      have hsq1 : n ^ 2 = (m + 1) * (m + 1) := by rw [sq, hm_eq]
      have hsq2 : m ^ 2 = m * m := sq m
      zify [hm_le, hn_le]
      nlinarith
    omega

end Papers.arxiv_2602_01042
