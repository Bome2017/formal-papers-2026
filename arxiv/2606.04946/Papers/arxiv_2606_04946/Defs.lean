module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Dütting, Federico Fusco, Silvio
   Lattanzi, Ashkan Norouzi-Fard, Ola Svensson, Morteza Zadimoghaddam, "A General Framework for
   Dynamic Consistent Submodular Maximization", arXiv:2606.04946,
   https://arxiv.org/abs/2606.04946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Probability.PMF
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Data.Finset.SymmDiff
public import PaperLib.Combinatorics.Matroid.Rank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Dynamic Consistent Submodular Maximization

Core definitions and helper lemmas for the Lean 4 formalization of *A General Framework for Dynamic
Consistent Submodular Maximization* (`arXiv:2606.04946`, Sections 1–2):

* Normalized monotone submodular set functions on `Finset α`, reusing
  `Cslib.Algorithms.Lean.Submodular.IsSubmodular` and
  `Cslib.Algorithms.Lean.Submodular.marginalGain`.
* Fully-dynamic streams of insertions and deletions without re-insertion (`DynamicStream`),
  active sets `X_t`, interval convexity, and distance bounds on insertions/deletions.
* Dynamic optima `matroidOpt` and `cardOpt`, realization-wise consistency `IsConsistent`,
  and finite-support expectation `expectedVal` over `PMF` (including `support_pure_finite`).
* Inverse-marginal-gain sampling `invWeightPMF` and its exact deletion-loss identity, shared by
  both `Robust-Swap` (Section 4) and `Robust-Greedy` (Section 5).
* Telescoping submodular decompositions along nodup lists and symmetric-difference inequalities
  (including `card_symmDiff_empty_right`).
-/

public section

namespace Papers.arxiv_2606_04946

open Cslib.Algorithms.Lean.Submodular
open scoped symmDiff ENNReal

section SubmodularBasics

variable {α : Type*} [DecidableEq α]

/-- A real-valued set function `f : Finset α → ℝ` is normalized, monotone, and submodular
(`f ∅ = 0`, `Monotone f`, `IsSubmodular f`). -/
structure IsNormMonoSubmod (f : Finset α → ℝ) : Prop where
  /-- Normalization `f(∅) = 0`. -/
  map_empty : f ∅ = 0
  /-- Monotonicity: `S ⊆ T → f(S) ≤ f(T)`. -/
  monotone : Monotone f
  /-- Submodularity: `f(A ∪ B) + f(A ∩ B) ≤ f(A) + f(B)`. -/
  submodular : IsSubmodular f

/-- Every normalized monotone submodular function is nonnegative. -/
theorem IsNormMonoSubmod.nonneg {f : Finset α → ℝ} (hf : IsNormMonoSubmod f) (S : Finset α) :
    0 ≤ f S :=
  nonneg_of_empty_nonneg_of_monotone (le_of_eq hf.map_empty.symm) hf.monotone S

/-- Marginal gains of a normalized monotone submodular function are nonnegative. -/
theorem IsNormMonoSubmod.marginalGain_nonneg {f : Finset α → ℝ} (hf : IsNormMonoSubmod f)
    (S : Finset α) (x : α) : 0 ≤ marginalGain f S x :=
  marginalGain_nonneg_of_monotone hf.monotone S x

/-- Diminishing returns for a normalized monotone submodular function. -/
theorem IsNormMonoSubmod.marginalGain_anti {f : Finset α → ℝ} (hf : IsNormMonoSubmod f)
    {A B : Finset α} (hAB : A ⊆ B) (x : α) :
    marginalGain f B x ≤ marginalGain f A x :=
  hf.submodular.marginalGain_le_of_monotone hf.monotone x hAB

/-- Telescoping identity for `f (S ∪ L.toFinset) - f S` along a nodup list `L` disjoint from `S`. -/
theorem sub_union_toFinset_eq_sum_marginalGain (f : Finset α → ℝ) :
    ∀ (L : List α) (S : Finset α), L.Nodup → (∀ x ∈ L, x ∉ S) →
      f (S ∪ L.toFinset) - f S =
        ∑ i : Fin L.length, marginalGain f (S ∪ (L.take i).toFinset) L[i]
  | [], S, _, _ => by simp
  | a :: t, S, hnodup, hdisj => by
    rw [List.nodup_cons] at hnodup
    have hdisj' : ∀ x ∈ t, x ∉ insert a S := by
      intro x hx hmem
      rw [Finset.mem_insert] at hmem
      rcases hmem with rfl | hxS
      · exact hnodup.1 hx
      · exact hdisj x (List.mem_cons_of_mem a hx) hxS
    have ih := sub_union_toFinset_eq_sum_marginalGain f t (insert a S) hnodup.2 hdisj'
    have hunion : S ∪ (a :: t).toFinset = insert a S ∪ t.toFinset := by
      ext x
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    rw [hunion]
    have hsum : ∑ i : Fin (a :: t).length,
          marginalGain f (S ∪ ((a :: t).take i).toFinset) (a :: t)[i] =
        marginalGain f S a +
          ∑ i : Fin t.length, marginalGain f (insert a S ∪ (t.take i).toFinset) t[i] := by
      have hsucc := Fin.sum_univ_succ (n := t.length)
        (f := fun i : Fin (t.length + 1) =>
          marginalGain f (S ∪ ((a :: t).take i).toFinset) (a :: t)[i])
      simpa only [List.length_cons, Fin.getElem_fin, Fin.val_zero, List.take_zero,
        List.toFinset_nil, Finset.union_empty, List.getElem_cons_zero, Fin.val_succ,
        List.getElem_cons_succ, List.take_succ_cons, List.toFinset_cons, Finset.union_insert,
        Finset.insert_union] using hsucc
    rw [hsum, ← ih]
    simp only [marginalGain]
    ring

/-- Telescoping identity for `f L.toFinset` when `f ∅ = 0` and `L` is nodup. -/
theorem map_toFinset_eq_sum_marginalGain {f : Finset α → ℝ} (hf0 : f ∅ = 0)
    (L : List α) (hnodup : L.Nodup) :
    f L.toFinset = ∑ i : Fin L.length, marginalGain f (L.take i).toFinset L[i] := by
  have h := sub_union_toFinset_eq_sum_marginalGain f L ∅ hnodup (by simp)
  simpa [hf0] using h

end SubmodularBasics

section SymmDiffLemmas

variable {α : Type*} [DecidableEq α]

/-- Triangle inequality for the cardinality of symmetric differences of finite sets. -/
theorem card_symmDiff_triangle (A B C : Finset α) :
    (A ∆ C).card ≤ (A ∆ B).card + (B ∆ C).card := by
  have hsub : A ∆ C ⊆ (A ∆ B) ∪ (B ∆ C) := by
    intro x hx
    simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
    by_cases hB : x ∈ B <;> tauto
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Intersecting both sides with a common set `X` cannot increase symmetric-difference size. -/
theorem card_symmDiff_inter_right_le (A B X : Finset α) :
    ((A ∩ X) ∆ (B ∩ X)).card ≤ (A ∆ B).card := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_symmDiff, Finset.mem_inter] at hx ⊢
  tauto

/-- Varying the mask set `X` to `Y` changes `A ∩ X` by at most `|X ∆ Y|`. -/
theorem card_symmDiff_inter_left_le (A X Y : Finset α) :
    ((A ∩ X) ∆ (A ∩ Y)).card ≤ (X ∆ Y).card := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_symmDiff, Finset.mem_inter] at hx ⊢
  tauto

/-- Symmetric difference cardinality splits into additions and removals. -/
theorem card_symmDiff_eq_card_sdiff_add (A B : Finset α) :
    (A ∆ B).card = (A \ B).card + (B \ A).card := by
  rw [symmDiff_def, Finset.card_union_of_disjoint]
  exact disjoint_sdiff_sdiff

/-- Symmetric difference with `∅` has size `|A|`. -/
theorem card_symmDiff_empty_right (A : Finset α) : (A ∆ ∅).card = A.card := by
  simp [symmDiff_def]

/-- Symmetric difference size is bounded by the sum of cardinalities. -/
theorem card_symmDiff_le_card_add (A B : Finset α) :
    (A ∆ B).card ≤ A.card + B.card := by
  rw [card_symmDiff_eq_card_sdiff_add]
  exact Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
    (Finset.card_le_card Finset.sdiff_subset)

end SymmDiffLemmas

section DynamicOps

variable {α : Type*} [DecidableEq α]

/-- A single stream update operation: either inserting a new element or deleting an active one. -/
inductive DynamicOp (α : Type*) where
  /-- Insert element `x` into the active set. -/
  | insert (x : α)
  /-- Delete element `x` from the active set. -/
  | delete (x : α)
  deriving DecidableEq

/-- Apply a single dynamic update operation to an active set. -/
@[expose] def applyDynamicOp (S : Finset α) : DynamicOp α → Finset α
  | .insert x => insert x S
  | .delete x => S.erase x

@[simp] theorem applyDynamicOp_insert (S : Finset α) (x : α) :
    applyDynamicOp S (.insert x) = insert x S := rfl

@[simp] theorem applyDynamicOp_delete (S : Finset α) (x : α) :
    applyDynamicOp S (.delete x) = S.erase x := rfl

/-- Active set immediately *before* step `t` given a length-`n` sequence of operations. -/
@[expose] def activeSetBeforeAux {n : ℕ} (ops : Fin n → DynamicOp α) : ℕ → Finset α
  | 0 => ∅
  | t + 1 =>
    if h : t < n then
      applyDynamicOp (activeSetBeforeAux ops t) (ops ⟨t, h⟩)
    else
      activeSetBeforeAux ops t

@[simp] theorem activeSetBeforeAux_zero {n : ℕ} (ops : Fin n → DynamicOp α) :
    activeSetBeforeAux ops 0 = ∅ := rfl

theorem activeSetBeforeAux_succ_of_lt {n : ℕ} (ops : Fin n → DynamicOp α) {t : ℕ} (ht : t < n) :
    activeSetBeforeAux ops (t + 1) = applyDynamicOp (activeSetBeforeAux ops t) (ops ⟨t, ht⟩) := by
  simp [activeSetBeforeAux, ht]

end DynamicOps

/-- A fully-dynamic stream of `n` operations (indexed `0, ..., n - 1`) without re-insertions
(Section 1, footnote 1): each insertion introduces a fresh element never previously inserted, and
each deletion removes a currently active element. -/
@[ext] structure DynamicStream (α : Type*) [DecidableEq α] (n : ℕ) where
  /-- Stream operations indexed by `0, ..., n - 1`. -/
  ops : Fin n → DynamicOp α
  /-- No element is inserted more than once (deleted elements cannot be re-inserted). -/
  insert_fresh : ∀ (t : Fin n) (x : α), ops t = .insert x →
    ∀ (s : Fin n), s < t → ops s ≠ .insert x
  /-- Every deletion targets an element currently present in the active set. -/
  delete_active : ∀ (t : Fin n) (x : α), ops t = .delete x →
    x ∈ activeSetBeforeAux ops t.1

section DynamicStreams

variable {α : Type*} [DecidableEq α]

/-- Active set `X_{t-1}` immediately before the `t`-th operation (with `activeSetBefore 0 = ∅`). -/
@[expose] def DynamicStream.activeSetBefore {n : ℕ} (S : DynamicStream α n) (t : ℕ) : Finset α :=
  activeSetBeforeAux S.ops t

/-- Active set `X_t` immediately after the `t`-th operation (`0 ≤ t < n`). -/
@[expose] def DynamicStream.activeSet {n : ℕ} (S : DynamicStream α n) (t : ℕ) : Finset α :=
  S.activeSetBefore (t + 1)

@[simp] theorem DynamicStream.activeSetBefore_zero {n : ℕ} (S : DynamicStream α n) :
    S.activeSetBefore 0 = ∅ := by
  simp [DynamicStream.activeSetBefore, activeSetBeforeAux]

theorem DynamicStream.activeSetBefore_succ {n : ℕ} (S : DynamicStream α n) (t : ℕ) :
    S.activeSetBefore (t + 1) = S.activeSet t := by
  simp [DynamicStream.activeSet]

theorem DynamicStream.activeSet_eq_apply {n : ℕ} (S : DynamicStream α n) {t : ℕ} (ht : t < n) :
    S.activeSet t = applyDynamicOp (S.activeSetBefore t) (S.ops ⟨t, ht⟩) := by
  simp [DynamicStream.activeSet, DynamicStream.activeSetBefore, activeSetBeforeAux, ht]

theorem DynamicStream.activeSet_eq_of_ge {n : ℕ} (S : DynamicStream α n) {t : ℕ} (ht : n ≤ t) :
    S.activeSet t = S.activeSetBefore t := by
  have hnot : ¬ t < n := Nat.not_lt.mpr ht
  simp [DynamicStream.activeSet, DynamicStream.activeSetBefore, activeSetBeforeAux, hnot]

/-- Any element present before step `t` must have been inserted at some strictly earlier step. -/
theorem DynamicStream.exists_insert_of_mem_activeSetBefore {n : ℕ} (S : DynamicStream α n)
    {t : ℕ} {x : α} (hx : x ∈ S.activeSetBefore t) :
    ∃ s : Fin n, s.1 < t ∧ S.ops s = .insert x := by
  induction t with
  | zero => simp at hx
  | succ t ih =>
    by_cases ht : t < n
    · rw [S.activeSetBefore_succ, S.activeSet_eq_apply ht] at hx
      cases h : S.ops ⟨t, ht⟩ with
      | insert y =>
        rw [h] at hx
        simp only [applyDynamicOp, Finset.mem_insert] at hx
        rcases hx with rfl | hx'
        · exact ⟨⟨t, ht⟩, Nat.lt_succ_self t, h⟩
        · obtain ⟨s, hs, hops⟩ := ih hx'
          exact ⟨s, Nat.lt_succ_of_lt hs, hops⟩
      | delete y =>
        rw [h] at hx
        simp only [applyDynamicOp, Finset.mem_erase] at hx
        obtain ⟨s, hs, hops⟩ := ih hx.2
        exact ⟨s, Nat.lt_succ_of_lt hs, hops⟩
    · rw [S.activeSetBefore_succ, S.activeSet_eq_of_ge (Nat.le_of_not_lt ht)] at hx
      obtain ⟨s, hs, hops⟩ := ih hx
      exact ⟨s, Nat.lt_succ_of_lt hs, hops⟩

/-- Once an element is absent at step `t` after having been present at `s ≤ t`, it never returns. -/
theorem DynamicStream.not_mem_activeSetBefore_of_deleted {n : ℕ} (S : DynamicStream α n)
    {s t u : ℕ} (hst : s ≤ t) (htu : t ≤ u) {x : α}
    (hxs : x ∈ S.activeSetBefore s) (hxt : x ∉ S.activeSetBefore t) :
    x ∉ S.activeSetBefore u := by
  obtain ⟨r, hr, hro⟩ := S.exists_insert_of_mem_activeSetBefore hxs
  induction u, htu using Nat.le_induction with
  | base => exact hxt
  | succ k hk ih =>
    intro hmem
    by_cases hkn : k < n
    · rw [S.activeSetBefore_succ, S.activeSet_eq_apply hkn] at hmem
      cases h : S.ops ⟨k, hkn⟩ with
      | insert y =>
        rw [h] at hmem
        simp only [applyDynamicOp, Finset.mem_insert] at hmem
        rcases hmem with rfl | hmem'
        · have hrk : r < ⟨k, hkn⟩ := Nat.lt_of_lt_of_le hr (le_trans hst hk)
          exact S.insert_fresh ⟨k, hkn⟩ x h r hrk hro
        · exact ih hmem'
      | delete y =>
        rw [h] at hmem
        simp only [applyDynamicOp, Finset.mem_erase] at hmem
        exact ih hmem.2
    · rw [S.activeSetBefore_succ, S.activeSet_eq_of_ge (Nat.le_of_not_lt hkn)] at hmem
      exact ih hmem

/-- No-reinsertion interval convexity on `activeSetBefore`: if `x` is active at `s₁` and `s₃` with
`s₁ ≤ s₂ ≤ s₃`, then `x` is active at `s₂`. -/
theorem DynamicStream.mem_activeSetBefore_of_le_of_le {n : ℕ} (S : DynamicStream α n)
    {s₁ s₂ s₃ : ℕ} (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃) {x : α}
    (hx1 : x ∈ S.activeSetBefore s₁) (hx3 : x ∈ S.activeSetBefore s₃) :
    x ∈ S.activeSetBefore s₂ := by
  by_contra hx2
  exact S.not_mem_activeSetBefore_of_deleted h12 h23 hx1 hx2 hx3

/-- No-reinsertion interval convexity on `activeSet`: if `x ∈ X_{s₁}` and `x ∈ X_{s₃}` with
`s₁ ≤ s₂ ≤ s₃`, then `x ∈ X_{s₂}`. -/
theorem DynamicStream.mem_activeSet_of_le_of_le {n : ℕ} (S : DynamicStream α n)
    {s₁ s₂ s₃ : ℕ} (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃) {x : α}
    (hx1 : x ∈ S.activeSet s₁) (hx3 : x ∈ S.activeSet s₃) :
    x ∈ S.activeSet s₂ :=
  S.mem_activeSetBefore_of_le_of_le (Nat.add_le_add_right h12 1) (Nat.add_le_add_right h23 1)
    hx1 hx3

/-- Every single step changes the active set by at most one element. -/
theorem DynamicStream.card_symmDiff_activeSet_step {n : ℕ} (S : DynamicStream α n) (t : ℕ) :
    (S.activeSet t ∆ S.activeSetBefore t).card ≤ 1 := by
  by_cases ht : t < n
  · rw [S.activeSet_eq_apply ht]
    cases h : S.ops ⟨t, ht⟩ with
    | insert x =>
      simp only [applyDynamicOp]
      have hsub : insert x (S.activeSetBefore t) ∆ S.activeSetBefore t ⊆ {x} := by
        intro y hy
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        tauto
      exact le_trans (Finset.card_le_card hsub) (by simp)
    | delete x =>
      simp only [applyDynamicOp]
      have hsub : (S.activeSetBefore t).erase x ∆ S.activeSetBefore t ⊆ {x} := by
        intro y hy
        simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_singleton] at hy ⊢
        tauto
      exact le_trans (Finset.card_le_card hsub) (by simp)
  · rw [S.activeSet_eq_of_ge (Nat.le_of_not_lt ht), symmDiff_self]
    simp

/-- Each step adds at most one new element to the active set. -/
theorem DynamicStream.card_sdiff_activeSet_step {n : ℕ} (S : DynamicStream α n) (t : ℕ) :
    (S.activeSet t \ S.activeSetBefore t).card ≤ 1 := by
  have hsub : S.activeSet t \ S.activeSetBefore t ⊆ S.activeSet t ∆ S.activeSetBefore t :=
    Finset.subset_union_left
  exact le_trans (Finset.card_le_card hsub) (S.card_symmDiff_activeSet_step t)

/-- Each step deletes at most one element from the active set. -/
theorem DynamicStream.card_activeSetBefore_sdiff_step {n : ℕ} (S : DynamicStream α n) (t : ℕ) :
    (S.activeSetBefore t \ S.activeSet t).card ≤ 1 := by
  have hsub : S.activeSetBefore t \ S.activeSet t ⊆ S.activeSet t ∆ S.activeSetBefore t :=
    Finset.subset_union_right
  exact le_trans (Finset.card_le_card hsub) (S.card_symmDiff_activeSet_step t)

/-- Between times `s` and `t` (`s ≤ t`), at most `t - s` elements are inserted. -/
theorem DynamicStream.card_sdiff_activeSetBefore_le {n : ℕ} (S : DynamicStream α n)
    {s t : ℕ} (hst : s ≤ t) :
    (S.activeSetBefore t \ S.activeSetBefore s).card ≤ t - s := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsub : S.activeSetBefore (k + 1) \ S.activeSetBefore s ⊆
        (S.activeSetBefore (k + 1) \ S.activeSetBefore k) ∪
          (S.activeSetBefore k \ S.activeSetBefore s) := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
      by_cases hxk : x ∈ S.activeSetBefore k <;> tauto
    calc
      (S.activeSetBefore (k + 1) \ S.activeSetBefore s).card
          ≤ (S.activeSetBefore (k + 1) \ S.activeSetBefore k).card +
              (S.activeSetBefore k \ S.activeSetBefore s).card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      _ ≤ 1 + (k - s) := Nat.add_le_add (S.card_sdiff_activeSet_step k) ih
      _ = k + 1 - s := by omega

/-- Between times `s` and `t` (`s ≤ t`), at most `t - s` elements are deleted. -/
theorem DynamicStream.card_activeSetBefore_sdiff_le {n : ℕ} (S : DynamicStream α n)
    {s t : ℕ} (hst : s ≤ t) :
    (S.activeSetBefore s \ S.activeSetBefore t).card ≤ t - s := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsub : S.activeSetBefore s \ S.activeSetBefore (k + 1) ⊆
        (S.activeSetBefore s \ S.activeSetBefore k) ∪
          (S.activeSetBefore k \ S.activeSetBefore (k + 1)) := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
      by_cases hxk : x ∈ S.activeSetBefore k <;> tauto
    calc
      (S.activeSetBefore s \ S.activeSetBefore (k + 1)).card
          ≤ (S.activeSetBefore s \ S.activeSetBefore k).card +
              (S.activeSetBefore k \ S.activeSetBefore (k + 1)).card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      _ ≤ (k - s) + 1 := Nat.add_le_add ih (S.card_activeSetBefore_sdiff_step k)
      _ = k + 1 - s := by omega

/-- Between `X_s` and `X_t` (`s ≤ t`), at most `t - s` elements are newly active. -/
theorem DynamicStream.card_sdiff_activeSet_le {n : ℕ} (S : DynamicStream α n)
    {s t : ℕ} (hst : s ≤ t) :
    (S.activeSet t \ S.activeSet s).card ≤ t - s := by
  have h := S.card_sdiff_activeSetBefore_le (Nat.add_le_add_right hst 1)
  simpa [DynamicStream.activeSet] using h

/-- Between `X_s` and `X_t` (`s ≤ t`), at most `t - s` active elements are deleted. -/
theorem DynamicStream.card_activeSet_sdiff_le {n : ℕ} (S : DynamicStream α n)
    {s t : ℕ} (hst : s ≤ t) :
    (S.activeSet s \ S.activeSet t).card ≤ t - s := by
  have h := S.card_activeSetBefore_sdiff_le (Nat.add_le_add_right hst 1)
  simpa [DynamicStream.activeSet] using h

/-- Active set cardinality before step `t` is at most `t`. -/
theorem DynamicStream.card_activeSetBefore_le {n : ℕ} (S : DynamicStream α n) (t : ℕ) :
    (S.activeSetBefore t).card ≤ t := by
  have h := S.card_sdiff_activeSetBefore_le (Nat.zero_le t)
  simpa using h

/-- Active set cardinality after step `t` is at most `t + 1`. -/
theorem DynamicStream.card_activeSet_le {n : ℕ} (S : DynamicStream α n) (t : ℕ) :
    (S.activeSet t).card ≤ t + 1 :=
  S.card_activeSetBefore_le (t + 1)

/-- Previous solution at step `t`, with `prevAlg alg 0 = ∅` and `prevAlg alg (t + 1) = alg t`. -/
@[expose] def prevAlg (alg : ℕ → Finset α) : ℕ → Finset α
  | 0 => ∅
  | t + 1 => alg t

omit [DecidableEq α] in
@[simp] theorem prevAlg_zero (alg : ℕ → Finset α) : prevAlg alg 0 = ∅ := rfl

omit [DecidableEq α] in
@[simp] theorem prevAlg_succ (alg : ℕ → Finset α) (t : ℕ) : prevAlg alg (t + 1) = alg t := rfl

/-- Realization-wise `C`-consistency on a stream of length `n` (Section 1):
`|ALG_t ∆ ALG_{t-1}| ≤ C` for every step `t < n` (with `ALG_{-1} = ∅`). -/
def IsConsistent (alg : ℕ → Finset α) (n : ℕ) (C : ℝ) : Prop :=
  ∀ t < n, ((alg t ∆ prevAlg alg t).card : ℝ) ≤ C

/-- Equivalence characterization of `IsConsistent`. -/
theorem isConsistent_iff (alg : ℕ → Finset α) (n : ℕ) (C : ℝ) :
    IsConsistent alg n C ↔ ∀ t < n, ((alg t ∆ prevAlg alg t).card : ℝ) ≤ C := Iff.rfl

end DynamicStreams

section DynamicOptima

variable {α : Type*}

/-- Optimal value `f(OPT)` over independent subsets of `X` in matroid `M`. -/
noncomputable def matroidOpt (M : Matroid α) (f : Finset α → ℝ) (X : Finset α) : ℝ :=
  sSup (f '' {S : Finset α | S ⊆ X ∧ M.Indep (S : Set α)})

/-- Optimal value `f(OPT)` over subsets of `X` of cardinality at most `k`. -/
noncomputable def cardOpt (k : ℕ) (f : Finset α → ℝ) (X : Finset α) : ℝ :=
  sSup (f '' {S : Finset α | S ⊆ X ∧ S.card ≤ k})

private theorem matroidFeas_finite (M : Matroid α) (X : Finset α) :
    ({S : Finset α | S ⊆ X ∧ M.Indep (S : Set α)}).Finite :=
  X.powerset.finite_toSet.subset (fun _ h => Finset.mem_powerset.mpr h.1)

private theorem matroidFeas_nonempty (M : Matroid α) (X : Finset α) :
    ({S : Finset α | S ⊆ X ∧ M.Indep (S : Set α)}).Nonempty :=
  ⟨∅, Finset.empty_subset X, by simp⟩

/-- Every independent subset `S ⊆ X` has value at most `matroidOpt M f X`. -/
theorem le_matroidOpt {M : Matroid α} {f : Finset α → ℝ} {X S : Finset α}
    (hSX : S ⊆ X) (hI : M.Indep (S : Set α)) :
    f S ≤ matroidOpt M f X :=
  le_csSup ((matroidFeas_finite M X).image f).bddAbove ⟨S, ⟨hSX, hI⟩, rfl⟩

/-- `matroidOpt M f X` is attained by some independent subset `OPT ⊆ X`. -/
theorem exists_matroidOpt_eq (M : Matroid α) (f : Finset α → ℝ) (X : Finset α) :
    ∃ OPT : Finset α, OPT ⊆ X ∧ M.Indep (OPT : Set α) ∧ f OPT = matroidOpt M f X := by
  classical
  have hfin := matroidFeas_finite M X
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨S, hS⟩ := matroidFeas_nonempty M X
    exact ⟨S, hfin.mem_toFinset.mpr hS⟩
  obtain ⟨OPT, hOPT, hmax⟩ := Finset.exists_max_image hfin.toFinset f hne
  have hOPT' := hfin.mem_toFinset.mp hOPT
  refine ⟨OPT, hOPT'.1, hOPT'.2, le_antisymm (le_matroidOpt hOPT'.1 hOPT'.2) ?_⟩
  refine csSup_le ((matroidFeas_nonempty M X).image f) ?_
  rintro _ ⟨S, hS, rfl⟩
  exact hmax S (hfin.mem_toFinset.mpr hS)

/-- `matroidOpt` is monotone in the available ground set `X`. -/
theorem matroidOpt_mono (M : Matroid α) (f : Finset α → ℝ) {X Y : Finset α} (hXY : X ⊆ Y) :
    matroidOpt M f X ≤ matroidOpt M f Y := by
  obtain ⟨OPT, hOPT, hI, heq⟩ := exists_matroidOpt_eq M f X
  rw [← heq]
  exact le_matroidOpt (Finset.Subset.trans hOPT hXY) hI

/-- `matroidOpt` is nonnegative when `0 ≤ f ∅`. -/
theorem matroidOpt_nonneg (M : Matroid α) {f : Finset α → ℝ} (hf0 : 0 ≤ f ∅) (X : Finset α) :
    0 ≤ matroidOpt M f X :=
  le_trans hf0 (le_matroidOpt (Finset.empty_subset X) (by simp))

private theorem cardFeas_finite (k : ℕ) (X : Finset α) :
    ({S : Finset α | S ⊆ X ∧ S.card ≤ k}).Finite :=
  X.powerset.finite_toSet.subset (fun _ h => Finset.mem_powerset.mpr h.1)

private theorem cardFeas_nonempty (k : ℕ) (X : Finset α) :
    ({S : Finset α | S ⊆ X ∧ S.card ≤ k}).Nonempty :=
  ⟨∅, Finset.empty_subset X, by simp⟩

/-- Every subset `S ⊆ X` of size at most `k` has value at most `cardOpt k f X`. -/
theorem le_cardOpt {k : ℕ} {f : Finset α → ℝ} {X S : Finset α}
    (hSX : S ⊆ X) (hcard : S.card ≤ k) :
    f S ≤ cardOpt k f X :=
  le_csSup ((cardFeas_finite k X).image f).bddAbove ⟨S, ⟨hSX, hcard⟩, rfl⟩

/-- `cardOpt k f X` is attained by some subset `OPT ⊆ X` of size at most `k`. -/
theorem exists_cardOpt_eq (k : ℕ) (f : Finset α → ℝ) (X : Finset α) :
    ∃ OPT : Finset α, OPT ⊆ X ∧ OPT.card ≤ k ∧ f OPT = cardOpt k f X := by
  classical
  have hfin := cardFeas_finite k X
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨S, hS⟩ := cardFeas_nonempty k X
    exact ⟨S, hfin.mem_toFinset.mpr hS⟩
  obtain ⟨OPT, hOPT, hmax⟩ := Finset.exists_max_image hfin.toFinset f hne
  have hOPT' := hfin.mem_toFinset.mp hOPT
  refine ⟨OPT, hOPT'.1, hOPT'.2, le_antisymm (le_cardOpt hOPT'.1 hOPT'.2) ?_⟩
  refine csSup_le ((cardFeas_nonempty k X).image f) ?_
  rintro _ ⟨S, hS, rfl⟩
  exact hmax S (hfin.mem_toFinset.mpr hS)

/-- Cardinality optimum coincides with matroid optimum for `Matroid.unifOn Set.univ k`. -/
theorem cardOpt_eq_matroidOpt_unifOn (k : ℕ) (f : Finset α → ℝ) (X : Finset α) :
    cardOpt k f X = matroidOpt (Matroid.unifOn Set.univ k) f X := by
  simp only [cardOpt, matroidOpt]
  congr 2
  ext S
  simp [Matroid.unifOn_indep_iff]

/-- `cardOpt` is nonnegative when `0 ≤ f ∅`. -/
theorem cardOpt_nonneg (k : ℕ) {f : Finset α → ℝ} (hf0 : 0 ≤ f ∅) (X : Finset α) :
    0 ≤ cardOpt k f X :=
  le_trans hf0 (le_cardOpt (Finset.empty_subset X) (by simp))

end DynamicOptima

section FiniteSupportExpectation

/-- Real-valued expectation `𝔼_{x ∼ p}[g(x)]` of a function `g : β → ℝ` under a `PMF β`. -/
noncomputable def expectedVal {β : Type*} (p : PMF β) (g : β → ℝ) : ℝ :=
  ∑' x, (p x).toReal * g x

/-- On any finset containing `p.support`, `expectedVal p g` equals the finite sum. -/
theorem expectedVal_eq_sum {β : Type*} (p : PMF β) (g : β → ℝ) (s : Finset β)
    (hs : p.support ⊆ (s : Set β)) :
    expectedVal p g = ∑ x ∈ s, (p x).toReal * g x := by
  apply tsum_eq_sum
  intro x hx
  have hnot : x ∉ p.support := fun h => hx (hs h)
  rw [PMF.mem_support_iff, not_not] at hnot
  simp [hnot]

/-- The real probabilities over any finset containing `p.support` sum to `1`. -/
theorem sum_toReal_eq_one {β : Type*} (p : PMF β) (s : Finset β)
    (hs : p.support ⊆ (s : Set β)) :
    ∑ x ∈ s, (p x).toReal = 1 := by
  have h1 := Cslib.Probability.PMF.tsum_toReal p
  rw [← h1]
  symm
  apply tsum_eq_sum
  intro x hx
  have hnot : x ∉ p.support := fun h => hx (hs h)
  rw [PMF.mem_support_iff, not_not] at hnot
  simp [hnot]

/-- Expectation of a point mass `PMF.pure a`. -/
@[simp] theorem expectedVal_pure {β : Type*} (a : β) (g : β → ℝ) :
    expectedVal (PMF.pure a) g = g a := by
  classical
  rw [expectedVal_eq_sum (PMF.pure a) g {a} (by simp)]
  simp

/-- Support of a `PMF.pure` is finite. -/
theorem support_pure_finite {β : Type*} (a : β) : (PMF.pure a).support.Finite := by
  simp

/-- Support of `p.map f` is finite when `p.support` is finite. -/
theorem support_map_finite {α β : Type*} {p : PMF α} (hp : p.support.Finite) (f : α → β) :
    (p.map f).support.Finite := by
  rw [PMF.support_map]
  exact hp.image f

/-- Support of `p.bind k` is finite when `p.support` and each `(k a).support` are finite. -/
theorem support_bind_finite {α β : Type*} {p : PMF α} {k : α → PMF β}
    (hp : p.support.Finite) (hk : ∀ a ∈ p.support, (k a).support.Finite) :
    (p.bind k).support.Finite := by
  rw [PMF.support_bind]
  exact hp.biUnion hk

/-- Expectation of a constant function is that constant. -/
theorem expectedVal_const {β : Type*} {p : PMF β} (hp : p.support.Finite) (c : ℝ) :
    expectedVal p (fun _ => c) = c := by
  rw [expectedVal_eq_sum p _ hp.toFinset (by simp), ← Finset.sum_mul,
    sum_toReal_eq_one p hp.toFinset (by simp), one_mul]

/-- Linearity of expectation: scalar multiplication. -/
theorem expectedVal_const_mul {β : Type*} {p : PMF β} (hp : p.support.Finite)
    (c : ℝ) (g : β → ℝ) :
    expectedVal p (fun x => c * g x) = c * expectedVal p g := by
  rw [expectedVal_eq_sum p _ hp.toFinset (by simp),
    expectedVal_eq_sum p g hp.toFinset (by simp), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Linearity of expectation: addition. -/
theorem expectedVal_add {β : Type*} {p : PMF β} (hp : p.support.Finite) (g₁ g₂ : β → ℝ) :
    expectedVal p (fun x => g₁ x + g₂ x) = expectedVal p g₁ + expectedVal p g₂ := by
  rw [expectedVal_eq_sum p _ hp.toFinset (by simp),
    expectedVal_eq_sum p g₁ hp.toFinset (by simp),
    expectedVal_eq_sum p g₂ hp.toFinset (by simp), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Linearity of expectation: subtraction. -/
theorem expectedVal_sub {β : Type*} {p : PMF β} (hp : p.support.Finite) (g₁ g₂ : β → ℝ) :
    expectedVal p (fun x => g₁ x - g₂ x) = expectedVal p g₁ - expectedVal p g₂ := by
  rw [expectedVal_eq_sum p _ hp.toFinset (by simp),
    expectedVal_eq_sum p g₁ hp.toFinset (by simp),
    expectedVal_eq_sum p g₂ hp.toFinset (by simp), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Linearity of expectation over a finite sum. -/
theorem expectedVal_finset_sum {ι β : Type*} {p : PMF β} (hp : p.support.Finite)
    (s : Finset ι) (g : ι → β → ℝ) :
    expectedVal p (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, expectedVal p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expectedVal_const hp]
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [expectedVal_add hp, ih]

/-- Congruence of expectation on the support of `p`. -/
theorem expectedVal_congr {β : Type*} {p : PMF β} (hp : p.support.Finite)
    {g₁ g₂ : β → ℝ} (h : ∀ x ∈ p.support, g₁ x = g₂ x) :
    expectedVal p g₁ = expectedVal p g₂ := by
  rw [expectedVal_eq_sum p g₁ hp.toFinset (by simp),
    expectedVal_eq_sum p g₂ hp.toFinset (by simp)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [h x (hp.mem_toFinset.mp hx)]

/-- Monotonicity of expectation on the support of `p`. -/
theorem expectedVal_mono {β : Type*} {p : PMF β} (hp : p.support.Finite)
    {g₁ g₂ : β → ℝ} (h : ∀ x ∈ p.support, g₁ x ≤ g₂ x) :
    expectedVal p g₁ ≤ expectedVal p g₂ := by
  rw [expectedVal_eq_sum p g₁ hp.toFinset (by simp),
    expectedVal_eq_sum p g₂ hp.toFinset (by simp)]
  apply Finset.sum_le_sum
  intro x hx
  exact mul_le_mul_of_nonneg_left (h x (hp.mem_toFinset.mp hx)) ENNReal.toReal_nonneg

/-- Nonnegativity of expectation for functions nonnegative on the support. -/
theorem expectedVal_nonneg {β : Type*} {p : PMF β} (hp : p.support.Finite)
    {g : β → ℝ} (h : ∀ x ∈ p.support, 0 ≤ g x) :
    0 ≤ expectedVal p g := by
  rw [← expectedVal_const hp 0]
  exact expectedVal_mono hp h

/-- Law of total expectation for `PMF.bind` on finite-support distributions. -/
theorem expectedVal_bind {α β : Type*} {p : PMF α} {k : α → PMF β}
    (hp : p.support.Finite) (hk : ∀ a ∈ p.support, (k a).support.Finite) (g : β → ℝ) :
    expectedVal (p.bind k) g = expectedVal p (fun a => expectedVal (k a) g) := by
  classical
  have hbk := support_bind_finite hp hk
  let sA := hp.toFinset
  let sB := hbk.toFinset
  rw [expectedVal_eq_sum (p.bind k) g sB (by simp [sB]),
    expectedVal_eq_sum p _ sA (by simp [sA])]
  have hterm : ∀ b ∈ sB,
      ((p.bind k) b).toReal * g b = ∑ a ∈ sA, (p a).toReal * ((k a b).toReal * g b) := by
    intro b _
    rw [Cslib.Probability.PMF.bind_apply_toReal_tsum]
    have hts : ∑' a, (p a).toReal * (k a b).toReal = ∑ a ∈ sA, (p a).toReal * (k a b).toReal := by
      apply tsum_eq_sum
      intro a ha
      have hnot : a ∉ p.support := fun h => ha (hp.mem_toFinset.mpr h)
      rw [PMF.mem_support_iff, not_not] at hnot
      simp [hnot]
    rw [hts, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a ∈ p.support := hp.mem_toFinset.mp ha
  have hsubB : (k a).support ⊆ (sB : Set β) := by
    intro b hb
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, PMF.mem_support_bind_iff]
    exact ⟨a, ha', hb⟩
  rw [expectedVal_eq_sum (k a) g sB hsubB, Finset.mul_sum]

/-- Pushforward expectation formula for `PMF.map` on finite-support distributions. -/
theorem expectedVal_map {α β : Type*} {p : PMF α} (hp : p.support.Finite)
    (f : α → β) (g : β → ℝ) :
    expectedVal (p.map f) g = expectedVal p (fun a => g (f a)) := by
  change expectedVal (p.bind (fun a => PMF.pure (f a))) g = _
  rw [expectedVal_bind hp (fun a _ => support_pure_finite (f a))]
  simp

end FiniteSupportExpectation

section InverseWeightSampling

/-- Normalizing sum `Z(C, w) = ∑_{v ∈ C} 1 / w(v)` for inverse-weight sampling. -/
noncomputable def invWeightSum {α : Type*} (C : Finset α) (w : α → ℝ) : ℝ :=
  ∑ v ∈ C, (w v)⁻¹

/-- `invWeightSum C w` is strictly positive whenever `C` is nonempty and `w > 0` on `C`. -/
theorem invWeightSum_pos {α : Type*} {C : Finset α} {w : α → ℝ}
    (hC : C.Nonempty) (hw : ∀ u ∈ C, 0 < w u) :
    0 < invWeightSum C w :=
  Finset.sum_pos (fun u hu => inv_pos.mpr (hw u hu)) hC

variable {α : Type*} [DecidableEq α]

/-- Sample an element `u ∈ C` with probability proportional to `1 / w(u)` (used in `Robust-Swap`
and `Robust-Greedy`, Sections 4 and 5). -/
noncomputable def invWeightPMF (C : Finset α) (w : α → ℝ)
    (hC : C.Nonempty) (hw : ∀ u ∈ C, 0 < w u) : PMF α :=
  PMF.ofFinset
    (fun u => if u ∈ C then ENNReal.ofReal ((w u)⁻¹ / invWeightSum C w) else 0)
    C
    (by
      have hZ : 0 < invWeightSum C w := invWeightSum_pos hC hw
      have hsum : ∑ u ∈ C, (w u)⁻¹ / invWeightSum C w = 1 := by
        rw [← Finset.sum_div]
        exact div_self (ne_of_gt hZ)
      have hnonneg : ∀ u ∈ C, 0 ≤ (w u)⁻¹ / invWeightSum C w := fun u hu =>
        div_nonneg (inv_nonneg.mpr (le_of_lt (hw u hu))) (le_of_lt hZ)
      calc
        ∑ u ∈ C, (if u ∈ C then ENNReal.ofReal ((w u)⁻¹ / invWeightSum C w) else 0)
            = ∑ u ∈ C, ENNReal.ofReal ((w u)⁻¹ / invWeightSum C w) := by
          apply Finset.sum_congr rfl
          intro u hu
          simp [hu]
        _ = ENNReal.ofReal (∑ u ∈ C, (w u)⁻¹ / invWeightSum C w) :=
          (ENNReal.ofReal_sum_of_nonneg hnonneg).symm
        _ = 1 := by rw [hsum, ENNReal.ofReal_one])
    (fun u hu => by simp [hu])

/-- Real-valued probability mass of `invWeightPMF C w`. -/
theorem invWeightPMF_apply_toReal {C : Finset α} {w : α → ℝ}
    (hC : C.Nonempty) (hw : ∀ u ∈ C, 0 < w u) (u : α) :
    (invWeightPMF C w hC hw u).toReal =
      if u ∈ C then (w u)⁻¹ / invWeightSum C w else 0 := by
  have hZ : 0 < invWeightSum C w := invWeightSum_pos hC hw
  simp only [invWeightPMF, PMF.ofFinset_apply]
  split_ifs with hu
  · exact ENNReal.toReal_ofReal (div_nonneg (inv_nonneg.mpr (le_of_lt (hw u hu))) (le_of_lt hZ))
  · simp

/-- Support of `invWeightPMF C w` is exactly `C`. -/
theorem support_invWeightPMF {C : Finset α} {w : α → ℝ}
    (hC : C.Nonempty) (hw : ∀ u ∈ C, 0 < w u) :
    (invWeightPMF C w hC hw).support = (C : Set α) := by
  have hZ : 0 < invWeightSum C w := invWeightSum_pos hC hw
  ext u
  rw [PMF.mem_support_iff, invWeightPMF, PMF.ofFinset_apply, Finset.mem_coe]
  by_cases hu : u ∈ C
  · simp only [hu, ↓reduceIte, ne_eq, ENNReal.ofReal_eq_zero, not_le, iff_true]
    exact div_pos (inv_pos.mpr (hw u hu)) hZ
  · simp [hu]

/-- Support of `invWeightPMF C w` is finite. -/
theorem support_invWeightPMF_finite {C : Finset α} {w : α → ℝ}
    (hC : C.Nonempty) (hw : ∀ u ∈ C, 0 < w u) :
    (invWeightPMF C w hC hw).support.Finite := by
  rw [support_invWeightPMF]
  exact C.finite_toSet

/-- Expected weight under inverse-weight sampling: `𝔼[w(u)] = |C| / Z(C, w)`. -/
theorem expectedVal_invWeightPMF {C : Finset α} {w : α → ℝ}
    (hC : C.Nonempty) (hw : ∀ u ∈ C, 0 < w u) :
    expectedVal (invWeightPMF C w hC hw) w = (C.card : ℝ) / invWeightSum C w := by
  rw [expectedVal_eq_sum _ w C (by rw [support_invWeightPMF])]
  have hterm : ∀ u ∈ C,
      (invWeightPMF C w hC hw u).toReal * w u = (invWeightSum C w)⁻¹ := by
    intro u hu
    rw [invWeightPMF_apply_toReal]
    simp only [hu, ↓reduceIte]
    have hwu : w u ≠ 0 := ne_of_gt (hw u hu)
    field_simp [hwu]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Expected lost weight due to a deterministic deletion set `D`:
`𝔼[w(u) · 1_{u ∈ D}] = |C ∩ D| / Z(C, w)`. -/
theorem expectedVal_invWeightPMF_mem {C : Finset α} {w : α → ℝ}
    (hC : C.Nonempty) (hw : ∀ u ∈ C, 0 < w u) (D : Finset α) :
    expectedVal (invWeightPMF C w hC hw) (fun u => if u ∈ D then w u else 0) =
      ((C ∩ D).card : ℝ) / invWeightSum C w := by
  rw [expectedVal_eq_sum _ _ C (by rw [support_invWeightPMF])]
  have hterm : ∀ u ∈ C,
      (invWeightPMF C w hC hw u).toReal * (if u ∈ D then w u else 0) =
        if u ∈ D then (invWeightSum C w)⁻¹ else 0 := by
    intro u hu
    rw [invWeightPMF_apply_toReal]
    simp only [hu, ↓reduceIte]
    split_ifs with hD
    · have hwu : w u ≠ 0 := ne_of_gt (hw u hu)
      field_simp [hwu]
    · simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]
  have hfilt : C.filter (fun u => u ∈ D) = C ∩ D := by
    ext u
    simp [Finset.mem_filter, Finset.mem_inter]
  rw [hfilt]

/-- Core deletion-robustness inequality for inverse-weight sampling: if `|D| ≤ ε |C|`, then
`𝔼[w(u) · 1_{u ∈ D}] ≤ ε · 𝔼[w(u)]`. -/
theorem expectedVal_invWeightPMF_mem_le {C : Finset α} {w : α → ℝ}
    (hC : C.Nonempty) (hw : ∀ u ∈ C, 0 < w u) (D : Finset α) {ε : ℝ}
    (hD : (D.card : ℝ) ≤ ε * (C.card : ℝ)) :
    expectedVal (invWeightPMF C w hC hw) (fun u => if u ∈ D then w u else 0) ≤
      ε * expectedVal (invWeightPMF C w hC hw) w := by
  rw [expectedVal_invWeightPMF_mem, expectedVal_invWeightPMF]
  have hZ : 0 < invWeightSum C w := invWeightSum_pos hC hw
  have hCD : ((C ∩ D).card : ℝ) ≤ (D.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  calc
    ((C ∩ D).card : ℝ) / invWeightSum C w
        ≤ (D.card : ℝ) / invWeightSum C w := div_le_div_of_nonneg_right hCD (le_of_lt hZ)
    _ ≤ (ε * (C.card : ℝ)) / invWeightSum C w := div_le_div_of_nonneg_right hD (le_of_lt hZ)
    _ = ε * ((C.card : ℝ) / invWeightSum C w) := by ring

/-- Core survival inequality for inverse-weight sampling: if `|D| ≤ ε |C|`, then
`(1 - ε) · 𝔼[w(u)] ≤ 𝔼[w(u) · 1_{u ∉ D}]`. -/
theorem expectedVal_invWeightPMF_notMem_ge {C : Finset α} {w : α → ℝ}
    (hC : C.Nonempty) (hw : ∀ u ∈ C, 0 < w u) (D : Finset α) {ε : ℝ}
    (hD : (D.card : ℝ) ≤ ε * (C.card : ℝ)) :
    (1 - ε) * expectedVal (invWeightPMF C w hC hw) w ≤
      expectedVal (invWeightPMF C w hC hw) (fun u => if u ∉ D then w u else 0) := by
  have hfin := support_invWeightPMF_finite hC hw
  have hsplit : expectedVal (invWeightPMF C w hC hw) (fun u => if u ∉ D then w u else 0) =
      expectedVal (invWeightPMF C w hC hw) w -
        expectedVal (invWeightPMF C w hC hw) (fun u => if u ∈ D then w u else 0) := by
    rw [← expectedVal_sub hfin]
    apply expectedVal_congr hfin
    intro u _
    by_cases hu : u ∈ D <;> simp [hu]
  rw [hsplit]
  have hle := expectedVal_invWeightPMF_mem_le hC hw D hD
  linarith

end InverseWeightSampling

end Papers.arxiv_2606_04946
