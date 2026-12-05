module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Iwata, Haruto Konno, "A Unified
   Approach to Minimizing Symmetric Submodular Functions", arXiv:2605.01473,
   https://arxiv.org/abs/2605.01473. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.WeightedCut
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.PairCutCapacity
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Unified Symmetric Submodular Minimization

This module formalizes the core definitions and basic structural properties from
Satoru Iwata and Haruto Konno, *A Unified Approach to Minimizing Symmetric Submodular Functions*
(`arXiv:2605.01473`), Sections 1–5, reusing `TauCeti.IsSubmodular`, `TauCeti.IsSymmSubmodular`,
`TauCeti.pairCutCapacity`, and `Cslib.WeightedCut.IsNonTrivialCut`.

## Main definitions

- `Papers.arxiv_2605_01473.prefixSet`: prefix subset `V_i = {v_1, ..., v_i}` of an ordering.
- `Papers.arxiv_2605_01473.IsMAOrdering`: maximum adjacency ordering.
- `Papers.arxiv_2605_01473.IsMDOrdering`: minimum degree ordering.
- `Papers.arxiv_2605_01473.IsMCOrdering`: minimum capacity ordering.
- `Papers.arxiv_2605_01473.IsAlphaOrdering`: parameterized `α`-ordering.
- `Papers.arxiv_2605_01473.IsPendentPair`: pendent pair.
- `Papers.arxiv_2605_01473.IsFlatPair`: flat pair.
- `Papers.arxiv_2605_01473.IsContractiblePair`: contractible pair.
- `Papers.arxiv_2605_01473.IsNontrivialMinimizer`: proper nonempty minimizer of a set function.
- `Papers.arxiv_2605_01473.alphaShift`: shifted submodular function
  `g(S) = f(S) + α ∑_{v ∈ S} f({v})`.
- `Papers.arxiv_2605_01473.pairAdj`, `Papers.arxiv_2605_01473.pairDegOff`: graph adjacency and
  residual degree in terms of `TauCeti.pairCutCapacity`.

## Main results

- `isAlphaOrdering_neg_one_iff`, `isAlphaOrdering_zero_iff`, `isAlphaOrdering_one_iff`:
  `α`-orderings recover MA-orderings (`α = -1`), MC-orderings (`α = 0`), and MD-orderings
  (`α = 1`).
- `IsPendentPair.isContractiblePair`, `IsFlatPair.isContractiblePair`: every pendent pair and
  every flat pair is contractible.
- `isSubmodular_alphaShift`: `alphaShift α f` is submodular whenever `f` is submodular.
- `isAlphaOrdering_iff_isMCOrdering_alphaShift`: `α`-orderings for `f` coincide with MC-orderings
  for `alphaShift α f`.
- `exists_isMCOrdering`, `exists_isAlphaOrdering`: existence of MC- and `α`-orderings.
- `map_empty_le_of_isSymmSubmodular`, `map_univ_le_of_isSymmSubmodular`: `∅` and `V` minimize
  every symmetric submodular function.
- `pairAdj_eq_pairCutCapacity`, `pairDegOff_eq_pairCutCapacity`: graph cut formulas from Section 2.
-/

public section

open Finset

namespace Papers.arxiv_2605_01473

/-! ### Prefix Sets of an Ordering -/

section PrefixSet

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- The `i`-th prefix subset `V_i = {v_1, ..., v_i}` of an ordering `v : Fin n ≃ V`, with
`prefixSet v 0 = ∅` and `prefixSet v n = Finset.univ`. -/
def prefixSet (v : Fin n ≃ V) (i : ℕ) : Finset V :=
  (Finset.univ.filter (fun k : Fin n ↦ k.val < i)).image v

/-- Membership characterization for `prefixSet`. -/
theorem mem_prefixSet_iff {v : Fin n ≃ V} {i : ℕ} {x : V} :
    x ∈ prefixSet v i ↔ (v.symm x).val < i := by
  simp only [prefixSet, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa only [Equiv.symm_apply_apply] using hk
  · intro h
    exact ⟨v.symm x, h, v.apply_symm_apply x⟩

/-- The `0`-th prefix subset is empty (`V_0 = ∅`). -/
@[simp]
theorem prefixSet_zero (v : Fin n ≃ V) : prefixSet v 0 = ∅ := by
  ext x
  simp [mem_prefixSet_iff]

/-- Advancing a prefix by one index inserts `v i`. -/
theorem prefixSet_succ (v : Fin n ≃ V) (i : Fin n) :
    prefixSet v (i.val + 1) = prefixSet v i.val ∪ {v i} := by
  ext x
  simp only [mem_prefixSet_iff, mem_union, mem_singleton]
  constructor
  · intro hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (v.symm.injective (by rw [Equiv.symm_apply_apply]; exact Fin.ext heq))
  · rintro (hlt | rfl)
    · exact Nat.lt_succ_of_lt hlt
    · simp only [Equiv.symm_apply_apply, Nat.lt_succ_self]

/-- Every element at index `j ≥ i` lies outside `prefixSet v i`. -/
theorem notMem_prefixSet_of_le (v : Fin n ≃ V) {i j : Fin n} (hij : i ≤ j) :
    v j ∉ prefixSet v i.val := by
  rw [mem_prefixSet_iff, Equiv.symm_apply_apply]
  exact Nat.not_lt.mpr hij

/-- Every element at index `k < i` lies in `prefixSet v i`. -/
theorem mem_prefixSet_of_lt (v : Fin n ≃ V) {k : Fin n} {i : ℕ} (hk : k.val < i) :
    v k ∈ prefixSet v i := by
  rw [mem_prefixSet_iff, Equiv.symm_apply_apply]
  exact hk

/-- The full prefix covers the entire ground set `V`. -/
theorem prefixSet_eq_univ [Fintype V] (v : Fin n ≃ V) {i : ℕ} (hi : n ≤ i) :
    prefixSet v i = Finset.univ := by
  ext x
  simp only [mem_prefixSet_iff, mem_univ, iff_true]
  exact lt_of_lt_of_le (v.symm x).isLt hi

/-- For `n ≥ 1`, `V_{n - 1}` is the complement of `{v_n}`. -/
theorem prefixSet_pred_eq_compl_singleton [Fintype V] (v : Fin n ≃ V) (hn : 1 ≤ n) :
    prefixSet v (n - 1) = {v ⟨n - 1, by omega⟩}ᶜ := by
  ext x
  simp only [mem_prefixSet_iff, mem_compl, mem_singleton]
  constructor
  · intro hx hxeq
    subst hxeq
    simp only [Equiv.symm_apply_apply] at hx
    omega
  · intro hne
    have hsymm : v.symm x ≠ ⟨n - 1, by omega⟩ := fun h ↦
      hne (v.symm.injective (h.trans (v.symm_apply_apply _).symm))
    have hlt := (v.symm x).isLt
    have hval : (v.symm x).val ≠ n - 1 := fun hv ↦ hsymm (Fin.ext hv)
    omega

end PrefixSet

/-! ### Pair Separation Helpers -/

section PairSeparation

variable {V : Type*} [DecidableEq V]

/-- Any subset `X` with `|X ∩ {u, v}| = 1` is nonempty. -/
theorem nonempty_of_card_inter_pair_eq_one {X : Finset V} {u v : V}
    (hX : (X ∩ {u, v}).card = 1) : X.Nonempty := by
  have hne : (X ∩ {u, v}).Nonempty := Finset.card_pos.mp (by omega)
  exact hne.mono Finset.inter_subset_left

/-- For distinct `u ≠ v`, `|X ∩ {u, v}| = 1` holds iff `X` separates `u` and `v`. -/
theorem card_inter_pair_eq_one_iff {X : Finset V} {u v : V} (huv : u ≠ v) :
    (X ∩ {u, v}).card = 1 ↔ (u ∈ X ↔ v ∉ X) := by
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
  · have hEq : X ∩ {u, v} = {u, v} := by
      ext x
      simp only [mem_inter, mem_insert, mem_singleton, and_iff_right_iff_imp]
      rintro (rfl | rfl) <;> assumption
    rw [hEq, card_pair huv]
    simp [hu, hv]
  · have hEq : X ∩ {u, v} = {u} := by
      ext x
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · rfl
        · exact absurd hx hv
      · rintro rfl
        exact ⟨hu, Or.inl rfl⟩
    rw [hEq, card_singleton]
    simp [hu, hv]
  · have hEq : X ∩ {u, v} = {v} := by
      ext x
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · exact absurd hx hu
        · rfl
      · rintro rfl
        exact ⟨hv, Or.inr rfl⟩
    rw [hEq, card_singleton]
    simp [hu, hv]
  · have hEq : X ∩ {u, v} = ∅ := by
      ext x
      simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
      rintro hx (rfl | rfl)
      · exact hu hx
      · exact hv hx
    rw [hEq, card_empty]
    simp [hu, hv]

/-- Any subset separating two distinct elements `u ≠ v` is a proper subset of `Finset.univ`. -/
theorem ssubset_univ_of_card_inter_pair_eq_one [Fintype V] {X : Finset V} {u v : V}
    (huv : u ≠ v) (hX : (X ∩ {u, v}).card = 1) : X ⊂ Finset.univ := by
  rw [Finset.ssubset_univ_iff]
  intro hEq
  rw [hEq, Finset.univ_inter, Finset.card_pair huv] at hX
  omega

/-- Complementing a subset preserves separation of two distinct elements `u ≠ v`. -/
theorem card_compl_inter_pair_eq_one [Fintype V] {X : Finset V} {u v : V}
    (huv : u ≠ v) (hX : (X ∩ {u, v}).card = 1) : (Xᶜ ∩ {u, v}).card = 1 := by
  rw [card_inter_pair_eq_one_iff huv] at hX ⊢
  simp only [mem_compl]
  tauto

end PairSeparation

/-! ### Orderings of the Ground Set -/

section Orderings

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- **Maximum Adjacency Ordering (MA-ordering)** (`main.tex`, Section 2):
an ordering `v : Fin n ≃ V` satisfying
`f({v_i}) - f(V_{i-1} ∪ {v_i}) ≥ f({v_j}) - f(V_{i-1} ∪ {v_j})` for all `1 ≤ i ≤ j ≤ n`. -/
def IsMAOrdering (f : Finset V → ℝ) (v : Fin n ≃ V) : Prop :=
  ∀ i j : Fin n, i ≤ j →
    f {v j} - f (prefixSet v i.val ∪ {v j}) ≤ f {v i} - f (prefixSet v i.val ∪ {v i})

/-- Characterization of `IsMAOrdering`. -/
theorem isMAOrdering_iff {f : Finset V → ℝ} {v : Fin n ≃ V} :
    IsMAOrdering f v ↔
      ∀ i j : Fin n, i ≤ j →
        f {v j} - f (prefixSet v i.val ∪ {v j}) ≤ f {v i} - f (prefixSet v i.val ∪ {v i}) :=
  Iff.rfl

/-- **Minimum Degree Ordering (MD-ordering)** (`main.tex`, Section 2):
an ordering `v : Fin n ≃ V` satisfying
`f(V_{i-1} ∪ {v_i}) + f({v_i}) ≤ f(V_{i-1} ∪ {v_j}) + f({v_j})` for all `1 ≤ i ≤ j ≤ n`. -/
def IsMDOrdering (f : Finset V → ℝ) (v : Fin n ≃ V) : Prop :=
  ∀ i j : Fin n, i ≤ j →
    f (prefixSet v i.val ∪ {v i}) + f {v i} ≤ f (prefixSet v i.val ∪ {v j}) + f {v j}

/-- Characterization of `IsMDOrdering`. -/
theorem isMDOrdering_iff {f : Finset V → ℝ} {v : Fin n ≃ V} :
    IsMDOrdering f v ↔
      ∀ i j : Fin n, i ≤ j →
        f (prefixSet v i.val ∪ {v i}) + f {v i} ≤ f (prefixSet v i.val ∪ {v j}) + f {v j} :=
  Iff.rfl

/-- **Minimum Capacity Ordering (MC-ordering)** (`main.tex`, Section 4):
an ordering `v : Fin n ≃ V` satisfying
`f(V_{i-1} ∪ {v_i}) ≤ f(V_{i-1} ∪ {v_j})` for all `1 ≤ i ≤ j ≤ n`. -/
def IsMCOrdering (f : Finset V → ℝ) (v : Fin n ≃ V) : Prop :=
  ∀ i j : Fin n, i ≤ j →
    f (prefixSet v i.val ∪ {v i}) ≤ f (prefixSet v i.val ∪ {v j})

/-- Characterization of `IsMCOrdering`. -/
theorem isMCOrdering_iff {f : Finset V → ℝ} {v : Fin n ≃ V} :
    IsMCOrdering f v ↔
      ∀ i j : Fin n, i ≤ j →
        f (prefixSet v i.val ∪ {v i}) ≤ f (prefixSet v i.val ∪ {v j}) :=
  Iff.rfl

/-- **Parametrized `α`-Ordering** (`main.tex`, Section 5):
an ordering `v : Fin n ≃ V` satisfying
`f(V_{i-1} ∪ {v_i}) + α * f({v_i}) ≤ f(V_{i-1} ∪ {v_j}) + α * f({v_j})` for all `1 ≤ i ≤ j ≤ n`. -/
def IsAlphaOrdering (α : ℝ) (f : Finset V → ℝ) (v : Fin n ≃ V) : Prop :=
  ∀ i j : Fin n, i ≤ j →
    f (prefixSet v i.val ∪ {v i}) + α * f {v i} ≤
      f (prefixSet v i.val ∪ {v j}) + α * f {v j}

/-- Characterization of `IsAlphaOrdering`. -/
theorem isAlphaOrdering_iff {α : ℝ} {f : Finset V → ℝ} {v : Fin n ≃ V} :
    IsAlphaOrdering α f v ↔
      ∀ i j : Fin n, i ≤ j →
        f (prefixSet v i.val ∪ {v i}) + α * f {v i} ≤
          f (prefixSet v i.val ∪ {v j}) + α * f {v j} :=
  Iff.rfl

/-- For `α = -1`, an `α`-ordering is identical to an MA-ordering (`main.tex`, Section 5). -/
theorem isAlphaOrdering_neg_one_iff {f : Finset V → ℝ} {v : Fin n ≃ V} :
    IsAlphaOrdering (-1) f v ↔ IsMAOrdering f v := by
  simp only [isAlphaOrdering_iff, isMAOrdering_iff]
  refine forall₃_congr fun i j _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- For `α = 0`, an `α`-ordering is identical to an MC-ordering (`main.tex`, Section 5). -/
theorem isAlphaOrdering_zero_iff {f : Finset V → ℝ} {v : Fin n ≃ V} :
    IsAlphaOrdering 0 f v ↔ IsMCOrdering f v := by
  simp only [isAlphaOrdering_iff, isMCOrdering_iff, zero_mul, add_zero]

/-- For `α = 1`, an `α`-ordering is identical to an MD-ordering (`main.tex`, Section 5). -/
theorem isAlphaOrdering_one_iff {f : Finset V → ℝ} {v : Fin n ≃ V} :
    IsAlphaOrdering 1 f v ↔ IsMDOrdering f v := by
  simp only [isAlphaOrdering_iff, isMDOrdering_iff, one_mul]

omit [DecidableEq V] in
/-- The modularly shifted set function `g(S) = f(S) + α ∑_{v ∈ S} f({v})` from Section 5
(`main.tex`). -/
def alphaShift (α : ℝ) (f : Finset V → ℝ) (S : Finset V) : ℝ :=
  f S + α * ∑ v ∈ S, f {v}

omit [DecidableEq V] in
/-- Evaluation formula for `alphaShift`. -/
theorem alphaShift_apply (α : ℝ) (f : Finset V → ℝ) (S : Finset V) :
    alphaShift α f S = f S + α * ∑ v ∈ S, f {v} := by rfl

omit [DecidableEq V] in
/-- On singletons, `alphaShift α f {x} = (1 + α) * f {x}`. -/
@[simp]
theorem alphaShift_singleton (α : ℝ) (f : Finset V → ℝ) (x : V) :
    alphaShift α f {x} = (1 + α) * f {x} := by
  simp only [alphaShift, sum_singleton]
  ring

/-- Adding a modular singleton sum preserves submodularity (`main.tex`, Section 5). -/
theorem isSubmodular_alphaShift {f : Finset V → ℝ} (hf : TauCeti.IsSubmodular f) (α : ℝ) :
    TauCeti.IsSubmodular (alphaShift α f) := by
  have hsum : TauCeti.IsSubmodular (fun S : Finset V ↦ ∑ v ∈ S, α * f {v}) :=
    TauCeti.isSubmodular_finsetSum (fun v ↦ α * f {v})
  have hadd := hf.add hsum
  have heq : alphaShift α f = fun S : Finset V ↦ f S + ∑ v ∈ S, α * f {v} := by
    funext S
    simp only [alphaShift, Finset.mul_sum]
  rwa [heq]

/-- An ordering `v` is an `α`-ordering with respect to `f` iff it is an MC-ordering with respect to
`alphaShift α f`. -/
theorem isAlphaOrdering_iff_isMCOrdering_alphaShift {α : ℝ} {f : Finset V → ℝ} {v : Fin n ≃ V} :
    IsAlphaOrdering α f v ↔ IsMCOrdering (alphaShift α f) v := by
  simp only [isAlphaOrdering_iff, isMCOrdering_iff]
  refine forall₃_congr fun i j hij ↦ ?_
  have hni : v i ∉ prefixSet v i.val := notMem_prefixSet_of_le v le_rfl
  have hnj : v j ∉ prefixSet v i.val := notMem_prefixSet_of_le v hij
  simp only [alphaShift, union_singleton, sum_insert hni, sum_insert hnj]
  constructor <;> intro h <;> linarith

/-- Every set function on a finite ground set admits an MC-ordering. -/
theorem exists_isMCOrdering [Fintype V] (f : Finset V → ℝ) :
    ∃ v : Fin (Fintype.card V) ≃ V, IsMCOrdering f v := by
  suffices h : ∀ (m : ℕ) (W : Type _) [Fintype W] [DecidableEq W],
      Fintype.card W = m → ∀ (g : Finset W → ℝ), ∃ v : Fin m ≃ W, IsMCOrdering g v by
    exact h (Fintype.card V) V rfl f
  intro m
  induction m with
  | zero =>
    intro W _ _ hcard g
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) W, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro W _ _ hcard g
    have hne : (Finset.univ : Finset W).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ, hcard]; omega)
    obtain ⟨w₀, -, hw₀min⟩ :=
      Finset.exists_min_image (Finset.univ : Finset W) (fun x ↦ g {x}) hne
    let W' := {x : W // x ≠ w₀}
    have hcard' : Fintype.card W' = k := by
      change Fintype.card {x : W // ¬ x = w₀} = k
      rw [Fintype.card_subtype_compl, hcard, Fintype.card_unique]
      omega
    let lift : Finset W' → Finset W := fun S ↦ insert w₀ (S.image Subtype.val)
    let g' : Finset W' → ℝ := fun S ↦ g (lift S)
    obtain ⟨v', hv'⟩ := ih W' hcard' g'
    let v : Fin (k + 1) ≃ W :=
      { toFun := Fin.cases w₀ (fun j ↦ (v' j).val)
        invFun := fun x ↦ if hx : x = w₀ then 0 else (v'.symm ⟨x, hx⟩).succ
        left_inv := fun i ↦ by
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            have hne' : (v' j).val ≠ w₀ := (v' j).property
            simp [hne']
        right_inv := fun x ↦ by
          by_cases hx : x = w₀
          · simp [hx]
          · simp [hx] }
    have hv0 : v 0 = w₀ := rfl
    have hvsucc : ∀ j : Fin k, v j.succ = (v' j).val := fun _ ↦ rfl
    have hpref : ∀ j : Fin k, prefixSet v j.succ.val = lift (prefixSet v' j.val) := by
      intro j
      ext x
      simp only [mem_prefixSet_iff, lift, mem_insert, mem_image]
      constructor
      · intro hx
        by_cases hxw : x = w₀
        · exact Or.inl hxw
        · right
          refine ⟨⟨x, hxw⟩, ?_, rfl⟩
          have hsymm : v.symm x = (v'.symm ⟨x, hxw⟩).succ := by
            change (if hx' : x = w₀ then (0 : Fin (k + 1)) else (v'.symm ⟨x, hx'⟩).succ) = _
            simp [hxw]
          rw [hsymm] at hx
          exact Nat.lt_of_succ_lt_succ hx
      · rintro (rfl | ⟨⟨y, hyw⟩, hy, rfl⟩)
        · rw [← hv0, Equiv.symm_apply_apply]
          exact Nat.succ_pos _
        · have hsymm : v.symm y = (v'.symm ⟨y, hyw⟩).succ := by
            change (if hx' : y = w₀ then (0 : Fin (k + 1)) else (v'.symm ⟨y, hx'⟩).succ) = _
            simp [hyw]
          rw [hsymm]
          exact Nat.succ_lt_succ hy
    refine ⟨v, fun i j hij ↦ ?_⟩
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, prefixSet_zero, empty_union, hv0]
      exact hw₀min (v j) (mem_univ _)
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        exact absurd hij (Fin.not_le.mpr (Fin.succ_pos i'))
      | succ j' =>
        have hij' : i' ≤ j' := Fin.succ_le_succ_iff.mp hij
        have hstep := hv' i' j' hij'
        have hlift_union : ∀ (S : Finset W') (a : W'),
            lift S ∪ {a.val} = lift (S ∪ {a}) := fun S a ↦ by
          ext x
          simp only [lift, mem_union, mem_singleton, mem_insert, mem_image]
          constructor
          · rintro ((rfl | ⟨b, hb, rfl⟩) | rfl)
            · exact Or.inl rfl
            · exact Or.inr ⟨b, Or.inl hb, rfl⟩
            · exact Or.inr ⟨a, Or.inr rfl, rfl⟩
          · rintro (rfl | ⟨b, hb | rfl, rfl⟩)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr ⟨b, hb, rfl⟩)
            · exact Or.inr rfl
        have hli : prefixSet v i'.succ.val ∪ {v i'.succ} =
            lift (prefixSet v' i'.val ∪ {v' i'}) := by
          rw [hpref i', hvsucc, hlift_union]
        have hlj : prefixSet v i'.succ.val ∪ {v j'.succ} =
            lift (prefixSet v' i'.val ∪ {v' j'}) := by
          rw [hpref i', hvsucc, hlift_union]
        rw [hli, hlj]
        exact hstep

/-- Every set function on a finite ground set admits an `α`-ordering for every `α : ℝ`. -/
theorem exists_isAlphaOrdering [Fintype V] (α : ℝ) (f : Finset V → ℝ) :
    ∃ v : Fin (Fintype.card V) ≃ V, IsAlphaOrdering α f v := by
  obtain ⟨v, hv⟩ := exists_isMCOrdering (alphaShift α f)
  exact ⟨v, isAlphaOrdering_iff_isMCOrdering_alphaShift.mpr hv⟩

end Orderings

/-! ### Special Pairs and Nontrivial Minimizers -/

section SpecialPairs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Pendent Pair** (`main.tex`, Section 2): a pair `(u, v)` of distinct
elements of `V` such that `f(X) ≥ f({v})` for every `X ⊂ V` with `|X ∩ {u, v}| = 1`. -/
def IsPendentPair (f : Finset V → ℝ) (u v : V) : Prop :=
  u ≠ v ∧ ∀ X : Finset V, X ⊂ Finset.univ → (X ∩ {u, v}).card = 1 → f {v} ≤ f X

/-- Characterization of `IsPendentPair`. -/
theorem isPendentPair_iff {f : Finset V → ℝ} {u v : V} :
    IsPendentPair f u v ↔
      u ≠ v ∧ ∀ X : Finset V, X ⊂ Finset.univ → (X ∩ {u, v}).card = 1 → f {v} ≤ f X :=
  Iff.rfl

/-- **Flat Pair** (`main.tex`, Section 2): a pair `(u, v)` of distinct elements
of `V` such that `f(X) ≥ min_{x ∈ X} f({x})` for every `X ⊂ V` with `|X ∩ {u, v}| = 1`. -/
def IsFlatPair (f : Finset V → ℝ) (u v : V) : Prop :=
  u ≠ v ∧ ∀ X : Finset V, X ⊂ Finset.univ → (hX : (X ∩ {u, v}).card = 1) →
    X.inf' (nonempty_of_card_inter_pair_eq_one hX) (fun x ↦ f {x}) ≤ f X

/-- Characterization of `IsFlatPair`. -/
theorem isFlatPair_iff {f : Finset V → ℝ} {u v : V} :
    IsFlatPair f u v ↔
      u ≠ v ∧ ∀ X : Finset V, X ⊂ Finset.univ → (hX : (X ∩ {u, v}).card = 1) →
        X.inf' (nonempty_of_card_inter_pair_eq_one hX) (fun x ↦ f {x}) ≤ f X :=
  Iff.rfl

/-- **Contractible Pair** (`main.tex`, Section 3): a pair `(u, v)` of
distinct elements of `V` such that `f(X) ≥ min_{x ∈ V} f({x})` for every `X ⊂ V` with
`|X ∩ {u, v}| = 1`. -/
def IsContractiblePair (f : Finset V → ℝ) (u v : V) : Prop :=
  u ≠ v ∧ ∀ X : Finset V, X ⊂ Finset.univ → (X ∩ {u, v}).card = 1 →
    (Finset.univ : Finset V).inf' ⟨u, Finset.mem_univ u⟩ (fun x ↦ f {x}) ≤ f X

/-- Characterization of `IsContractiblePair`. -/
theorem isContractiblePair_iff {f : Finset V → ℝ} {u v : V} :
    IsContractiblePair f u v ↔
      u ≠ v ∧ ∀ X : Finset V, X ⊂ Finset.univ → (X ∩ {u, v}).card = 1 →
        (Finset.univ : Finset V).inf' ⟨u, Finset.mem_univ u⟩ (fun x ↦ f {x}) ≤ f X :=
  Iff.rfl

/-- Every pendent pair is a contractible pair (`main.tex`, Section 6, proof of Prop. 2). -/
theorem IsPendentPair.isContractiblePair {f : Finset V → ℝ} {u v : V}
    (hp : IsPendentPair f u v) : IsContractiblePair f u v := by
  refine ⟨hp.1, fun X hXsub hXcard ↦ ?_⟩
  exact (Finset.inf'_le (fun x ↦ f {x}) (Finset.mem_univ v)).trans (hp.2 X hXsub hXcard)

/-- Every flat pair is a contractible pair (`main.tex`, Section 6, proof of Prop. 3). -/
theorem IsFlatPair.isContractiblePair {f : Finset V → ℝ} {u v : V}
    (hf : IsFlatPair f u v) : IsContractiblePair f u v := by
  refine ⟨hf.1, fun X hXsub hXcard ↦ ?_⟩
  have hle : (Finset.univ : Finset V).inf' ⟨u, Finset.mem_univ u⟩ (fun x ↦ f {x}) ≤
      X.inf' (nonempty_of_card_inter_pair_eq_one hXcard) (fun x ↦ f {x}) :=
    Finset.le_inf' _ _ fun x _ ↦ Finset.inf'_le (fun y ↦ f {y}) (Finset.mem_univ x)
  exact hle.trans (hf.2 X hXsub hXcard)

/-- Contractibility of a pair is symmetric in its two entries. -/
theorem IsContractiblePair.symm {f : Finset V → ℝ} {u v : V}
    (hc : IsContractiblePair f u v) : IsContractiblePair f v u := by
  refine ⟨hc.1.symm, fun X hXsub hXcard ↦ ?_⟩
  rw [Finset.pair_comm] at hXcard
  exact hc.2 X hXsub hXcard

/-- Flatness of a pair is symmetric in its two entries. -/
theorem IsFlatPair.symm {f : Finset V → ℝ} {u v : V}
    (hf : IsFlatPair f u v) : IsFlatPair f v u := by
  refine ⟨hf.1.symm, fun X hXsub hXcard ↦ ?_⟩
  have hXcard' : (X ∩ {u, v}).card = 1 := by rwa [Finset.pair_comm]
  exact hf.2 X hXsub hXcard'

omit [DecidableEq V] in
/-- A **nontrivial minimizer** of a set function `f : Finset V → ℝ` (`main.tex`, Section 1):
a proper nonempty subset `Y` (`Cslib.WeightedCut.IsNonTrivialCut Y`) minimizing `f` over all
proper nonempty subsets of `V`. -/
def IsNontrivialMinimizer (f : Finset V → ℝ) (Y : Finset V) : Prop :=
  Cslib.WeightedCut.IsNonTrivialCut Y ∧
    ∀ X : Finset V, Cslib.WeightedCut.IsNonTrivialCut X → f Y ≤ f X

omit [DecidableEq V] in
/-- Characterization of `IsNontrivialMinimizer`. -/
theorem isNontrivialMinimizer_iff {f : Finset V → ℝ} {Y : Finset V} :
    IsNontrivialMinimizer f Y ↔
      Cslib.WeightedCut.IsNonTrivialCut Y ∧
        ∀ X : Finset V, Cslib.WeightedCut.IsNonTrivialCut X → f Y ≤ f X :=
  Iff.rfl

/-- For a symmetric submodular function, `∅` is a global minimizer (`main.tex`, Section 1). -/
theorem map_empty_le_of_isSymmSubmodular {f : Finset V → ℝ} (hf : TauCeti.IsSymmSubmodular f)
    (X : Finset V) : f ∅ ≤ f X := by
  have hsub := hf.submodular.apply X Xᶜ
  have hsup : X ⊔ Xᶜ = Finset.univ := sup_compl_eq_top
  have hinf : X ⊓ Xᶜ = ∅ := inf_compl_eq_bot
  have huniv : f Finset.univ = f ∅ := by
    simpa only [Finset.compl_empty] using hf.symm ∅
  rw [hsup, hinf, huniv, hf.symm X] at hsub
  linarith

/-- For a symmetric submodular function, `V` is a global minimizer (`main.tex`, Section 1). -/
theorem map_univ_le_of_isSymmSubmodular {f : Finset V → ℝ} (hf : TauCeti.IsSymmSubmodular f)
    (X : Finset V) : f Finset.univ ≤ f X := by
  have huniv : f Finset.univ = f ∅ := by
    simpa only [Finset.compl_empty] using hf.symm ∅
  rw [huniv]
  exact map_empty_le_of_isSymmSubmodular hf X

end SpecialPairs

/-! ### Undirected Graph Cut Adjacency and Residual Degree Formulas -/

section GraphCutIdentities

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adjacency `adj(W, y) = ∑_{x ∈ W} c(x, y)` between a subset `W` and a vertex `y` for symmetric
edge capacities `c : Sym2 V → ℝ` (`main.tex`, Section 2). -/
def pairAdj (c : Sym2 V → ℝ) (W : Finset V) (y : V) : ℝ :=
  ∑ x ∈ W, c s(x, y)

/-- Residual degree `deg_W(y) = ∑_{x ∉ W ∪ {y}} c(x, y)` of a vertex `y` after removing `W`
(`main.tex`, Section 2). -/
def pairDegOff (c : Sym2 V → ℝ) (W : Finset V) (y : V) : ℝ :=
  ∑ x ∈ (insert y W)ᶜ, c s(x, y)

omit [Fintype V] [DecidableEq V] in
private theorem sym2_mk_eq_right_inj (y : V) {a b : V} (h : s(a, y) = s(b, y)) : a = b := by
  rw [Sym2.eq, Sym2.rel_iff'] at h
  simp only [Prod.mk.injEq, Prod.swap_prod_mk] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ <;> rfl

private theorem pairCutCapacity_singleton_eq (c : Sym2 V → ℝ) (y : V) :
    TauCeti.pairCutCapacity c {y} = ∑ x ∈ ({y} : Finset V)ᶜ, c s(x, y) := by
  classical
  rw [TauCeti.pairCutCapacity_def]
  have hbi : (Finset.univ.filter fun p : Sym2 V ↦ p.Crosses (({y} : Finset V) : Set V)) =
      (({y} : Finset V)ᶜ).image (fun x ↦ s(x, y)) := by
    ext p
    induction p using Sym2.inductionOn with
    | _ a b =>
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_compl, mem_singleton,
        Sym2.crosses_mk_iff, Finset.mem_coe, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
        Prod.swap_prod_mk]
      constructor
      · rintro (⟨rfl, hb⟩ | ⟨rfl, ha⟩)
        · exact ⟨b, hb, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨a, ha, Or.inl ⟨rfl, rfl⟩⟩
      · rintro ⟨x, hxy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨rfl, hxy⟩
        · exact Or.inl ⟨rfl, hxy⟩
  rw [← Finset.sum_filter, hbi, Finset.sum_image]
  intro a _ b _ hab
  exact sym2_mk_eq_right_inj y hab

private theorem pairCutCapacity_insert_sub (c : Sym2 V → ℝ) {W : Finset V} {y : V} (hy : y ∉ W) :
    TauCeti.pairCutCapacity c (W ∪ {y}) - TauCeti.pairCutCapacity c W =
      pairDegOff c W y - pairAdj c W y := by
  classical
  rw [TauCeti.pairCutCapacity_def, TauCeti.pairCutCapacity_def, ← Finset.sum_sub_distrib]
  have hsplit : ∑ p : Sym2 V,
      ((if p.Crosses ((W ∪ {y} : Finset V) : Set V) then c p else 0) -
        (if p.Crosses (W : Set V) then c p else 0)) =
      (∑ p : Sym2 V, if p.Crosses (({y} : Finset V) : Set V) ∧ ¬ p.Crosses (W : Set V)
          then c p else 0) -
      (∑ p : Sym2 V, if p.Crosses (({y} : Finset V) : Set V) ∧ p.Crosses (W : Set V)
          then c p else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    induction p using Sym2.inductionOn with
    | _ a b =>
      simp only [Sym2.crosses_mk_iff, Finset.mem_coe, mem_union, mem_singleton]
      by_cases haW : a ∈ W <;> by_cases hbW : b ∈ W <;>
        by_cases hay : a = y <;> by_cases hby : b = y <;>
        simp_all
  rw [hsplit]
  have h1 : (∑ p : Sym2 V, if p.Crosses (({y} : Finset V) : Set V) ∧ ¬ p.Crosses (W : Set V)
        then c p else 0) = pairDegOff c W y := by
    rw [← Finset.sum_filter]
    have hset : (Finset.univ.filter fun p : Sym2 V ↦
          p.Crosses (({y} : Finset V) : Set V) ∧ ¬ p.Crosses (W : Set V)) =
        ((insert y W)ᶜ).image (fun x ↦ s(x, y)) := by
      ext p
      induction p using Sym2.inductionOn with
      | _ a b =>
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_compl, mem_insert,
          Sym2.crosses_mk_iff, Finset.mem_coe, mem_singleton, Sym2.eq, Sym2.rel_iff',
          Prod.mk.injEq, Prod.swap_prod_mk]
        constructor
        · rintro ⟨(⟨rfl, hb⟩ | ⟨rfl, ha⟩), hnot⟩
          · refine ⟨b, ?_, Or.inr ⟨rfl, rfl⟩⟩
            rintro (rfl | hbW)
            · exact hb rfl
            · exact hnot (Or.inr ⟨hbW, hy⟩)
          · refine ⟨a, ?_, Or.inl ⟨rfl, rfl⟩⟩
            rintro (rfl | haW)
            · exact ha rfl
            · exact hnot (Or.inl ⟨haW, hy⟩)
        · rintro ⟨x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · push Not at hx
            exact ⟨Or.inr ⟨rfl, hx.1⟩, fun h ↦ h.elim (fun h' ↦ hx.2 h'.1) (fun h' ↦ hy h'.1)⟩
          · push Not at hx
            exact ⟨Or.inl ⟨rfl, hx.1⟩, fun h ↦ h.elim (fun h' ↦ hy h'.1) (fun h' ↦ hx.2 h'.1)⟩
    rw [hset, Finset.sum_image]
    · rfl
    · intro a _ b _ hab
      exact sym2_mk_eq_right_inj y hab
  have h2 : (∑ p : Sym2 V, if p.Crosses (({y} : Finset V) : Set V) ∧ p.Crosses (W : Set V)
        then c p else 0) = pairAdj c W y := by
    rw [← Finset.sum_filter]
    have hset : (Finset.univ.filter fun p : Sym2 V ↦
          p.Crosses (({y} : Finset V) : Set V) ∧ p.Crosses (W : Set V)) =
        W.image (fun x ↦ s(x, y)) := by
      ext p
      induction p using Sym2.inductionOn with
      | _ a b =>
        simp only [mem_filter, mem_univ, true_and, mem_image,
          Sym2.crosses_mk_iff, Finset.mem_coe, mem_singleton, Sym2.eq, Sym2.rel_iff',
          Prod.mk.injEq, Prod.swap_prod_mk]
        constructor
        · rintro ⟨(⟨rfl, hb⟩ | ⟨rfl, ha⟩), (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
          · exact absurd h1 hy
          · exact ⟨b, h1, Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨a, h1, Or.inl ⟨rfl, rfl⟩⟩
          · exact absurd h1 hy
        · rintro ⟨x, hxW, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · have hxy : x ≠ y := fun h ↦ hy (h ▸ hxW)
            exact ⟨Or.inr ⟨rfl, hxy⟩, Or.inl ⟨hxW, hy⟩⟩
          · have hxy : x ≠ y := fun h ↦ hy (h ▸ hxW)
            exact ⟨Or.inl ⟨rfl, hxy⟩, Or.inr ⟨hxW, hy⟩⟩
    rw [hset, Finset.sum_image]
    · rfl
    · intro a _ b _ hab
      exact sym2_mk_eq_right_inj y hab
  rw [h1, h2]

private theorem pairCutCapacity_singleton_eq_adj_add_degOff (c : Sym2 V → ℝ) {W : Finset V}
    {y : V} (hy : y ∉ W) :
    TauCeti.pairCutCapacity c {y} = pairAdj c W y + pairDegOff c W y := by
  rw [pairCutCapacity_singleton_eq, pairAdj, pairDegOff]
  have hdisj : Disjoint W (insert y W)ᶜ := by
    rw [Finset.disjoint_left]
    intro x hxW hxc
    exact (Finset.mem_compl.mp hxc) (Finset.mem_insert_of_mem hxW)
  have hunion : W ∪ (insert y W)ᶜ = ({y} : Finset V)ᶜ := by
    ext x
    simp only [mem_union, mem_compl, mem_insert, mem_singleton]
    by_cases hxy : x = y
    · subst hxy; simp [hy]
    · tauto
  rw [← hunion, Finset.sum_union hdisj]

/-- Graph adjacency expressed via the cut capacity function (`main.tex`, Section 2):
`adj(W, y) = (1/2) * (κ({y}) + κ(W) - κ(W ∪ {y}))` for `y ∉ W`. -/
theorem pairAdj_eq_pairCutCapacity (c : Sym2 V → ℝ) {W : Finset V} {y : V} (hy : y ∉ W) :
    pairAdj c W y =
      (1 / 2 : ℝ) * (TauCeti.pairCutCapacity c {y} + TauCeti.pairCutCapacity c W -
        TauCeti.pairCutCapacity c (W ∪ {y})) := by
  have h1 := pairCutCapacity_singleton_eq_adj_add_degOff c hy
  have h2 := pairCutCapacity_insert_sub c hy
  linarith

/-- Residual graph degree expressed via the cut capacity function (`main.tex`, Section 2):
`deg_W(y) = (1/2) * (κ({y}) - κ(W) + κ(W ∪ {y}))` for `y ∉ W`. -/
theorem pairDegOff_eq_pairCutCapacity (c : Sym2 V → ℝ) {W : Finset V} {y : V} (hy : y ∉ W) :
    pairDegOff c W y =
      (1 / 2 : ℝ) * (TauCeti.pairCutCapacity c {y} - TauCeti.pairCutCapacity c W +
        TauCeti.pairCutCapacity c (W ∪ {y})) := by
  have h1 := pairCutCapacity_singleton_eq_adj_add_degOff c hy
  have h2 := pairCutCapacity_insert_sub c hy
  linarith

end GraphCutIdentities

end Papers.arxiv_2605_01473
