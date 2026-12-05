module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan and Alexis Metz-Donnadieu,
   "Probabilistic counting of labelled trees with prescribed vertical edge profile",
   arXiv:2611.12525 (v1), https://arxiv.org/abs/2611.12525v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12525.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Discrete

import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Count
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Ordered-Sum Formulas, Plane Tree Counting, and Excursion Decomposition

This module proves three foundational combinatorial results for the vertical edge profile
formalization of Dan and Metz-Donnadieu (`arXiv:2611.12525v1`):

1. **Explicit $S_{\mathcal{A}}(n, k)$ formulas** (`countOrderedSum_zero_d`,
   `countOrderedSum_univ_zero`, `countOrderedSum_univ`): closed-form binomial expressions for
   $d$-ary and plane-tree degree sequences.
2. **Bipartite parity plane tree counting** (`evenHeightChildCount`, `oddHeightChildCount`,
   `lemmaCounting`): exact enumeration of plane trees with prescribed child-count profiles at
   even and odd heights via a DFS encoding and the Cycle Lemma.
3. **Excursion forest decomposition** (`posExcursions`, `negExcursions`, `edgeCount_below_eq`,
   `edgeCount_above_eq`): decomposition of a well-labelled tree rooted at `0` across edges
   between `m - 1` and `m` into its truncation $t^{[m]}$ and positive/negative tree excursions.

## Source correspondence

- `CombinatoireProfilVertical.tex` (`arXiv:2611.12525v1`):
  - Section 2.4 (`\eqref{ExplicitSAdary}`, `\eqref{ExplicitSplane}`): `countOrderedSum_zero_d`,
    `countOrderedSum_univ`.
  - Section 3.1: `posExcursions`, `negExcursions`,
    `length_posExcursions`, `length_negExcursions`, `isPosExcursion_of_mem_posExcursions`,
    `isNegExcursion_of_mem_negExcursions`.
  - Section 3.2 (`\label{lemmaCounting}`, `\eqref{CountFormulaN}`): `parityChildCount`,
    `evenHeightChildCount`, `oddHeightChildCount`, `lemmaCounting`.
  - Section 3.3 (`\eqref{FormulaBelowLabelm}`, `\eqref{FormulaAboveLabelm}`):
    `edgeCount_below_eq`, `edgeCount_above_eq`.

## Formalization Notes

None in the results of this module.
-/

public section

namespace Papers.arxiv_2611_12525

open Finset

/-! ### 1. Explicit formulas for `S_A(n, k)` -/

private theorem countOrderedSum_zero_d_empty {d : ℕ} (hd : 1 ≤ d) {n k : ℕ}
    (hnot : ¬(d ∣ k ∧ k / d ≤ n)) :
    IsEmpty {f : Fin n → ℕ // (∀ i, f i ∈ ({0, d} : Set ℕ)) ∧ ∑ i, f i = k} := by
  refine ⟨fun ⟨f, hf, hsum⟩ ↦ hnot ⟨?_, ?_⟩⟩
  · rw [← hsum]; refine Finset.dvd_sum fun i _ ↦ ?_
    rcases Set.mem_insert_iff.mp (hf i) with h0 | hd0
    · rw [h0]; exact dvd_zero d
    · rw [Set.mem_singleton_iff.mp hd0]
  · have hsumle : ∑ i : Fin n, f i ≤ ∑ _ : Fin n, d := Finset.sum_le_sum fun i _ ↦ by
      rcases Set.mem_insert_iff.mp (hf i) with h0 | hd0
      · omega
      · have := Set.mem_singleton_iff.mp hd0; omega
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, hsum] at hsumle
    exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact hsumle)

/-- Explicit formula `\eqref{ExplicitSAdary}` for $S_{\{0, d\}}(n, k)$ when $d \ge 1$. -/
theorem countOrderedSum_zero_d {d : ℕ} (hd : 1 ≤ d) (n k : ℕ) :
    countOrderedSum {0, d} n k = if d ∣ k ∧ k / d ≤ n then n.choose (k / d) else 0 := by
  rw [countOrderedSum_def]
  split_ifs with h
  · rcases h with ⟨hdvd, _⟩
    have hm : k / d * d = k := Nat.div_mul_cancel hdvd
    let T := {f : Fin n → ℕ // (∀ i, f i ∈ ({0, d} : Set ℕ)) ∧ ∑ i, f i = k}
    let P := (Finset.univ : Finset (Fin n)).powersetCard (k / d)
    have hsum_filter (f : T) : (Finset.univ.filter fun i ↦ f.1 i = d).card * d = k := by
      have h1 : ∑ i : Fin n, f.1 i = (∑ i ∈ Finset.univ.filter (fun i ↦ f.1 i = d), f.1 i) +
          ∑ i ∈ Finset.univ.filter (fun i ↦ f.1 i ≠ d), f.1 i :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ f.1 i = d) f.1).symm
      have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ f.1 i = d), f.1 i =
          (Finset.univ.filter fun i ↦ f.1 i = d).card * d := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      have h3 : ∑ i ∈ Finset.univ.filter (fun i ↦ f.1 i ≠ d), f.1 i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rcases Set.mem_insert_iff.mp (f.2.1 i) with h0 | hd0
          · exact h0
          · exact absurd (Set.mem_singleton_iff.mp hd0) (Finset.mem_filter.mp hi).2
      rw [f.2.2] at h1; omega
    have heq : T ≃ P :=
      { toFun := fun f ↦ ⟨Finset.univ.filter (fun i ↦ f.1 i = d), Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _,
            Nat.eq_of_mul_eq_mul_right hd ((hsum_filter f).trans hm.symm)⟩⟩
        invFun := fun s ↦ ⟨fun i ↦ if i ∈ s.1 then d else 0, fun i ↦ by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; split_ifs <;> simp, by
            calc ∑ i : Fin n, (if i ∈ s.1 then d else 0) = ∑ i ∈ s.1, d := by
                  simp [Finset.sum_ite_mem]
              _ = s.1.card * d := by simp [smul_eq_mul]
              _ = k := by rw [(Finset.mem_powersetCard.mp s.2).2, hm]⟩
        left_inv := fun f ↦ by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hi
          · exact hi.symm
          · rcases Set.mem_insert_iff.mp (f.2.1 i) with h0 | hd0
            · exact h0.symm
            · exact absurd (Set.mem_singleton_iff.mp hd0) hi
        right_inv := fun s ↦ by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hi <;> simp [hi, show (0 : ℕ) ≠ d by omega] }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_fin]
  · exact Nat.card_eq_zero.mpr (Or.inl (countOrderedSum_zero_d_empty hd h))

/-- Boundary case `n = 0` of `\eqref{ExplicitSplane}`: `countOrderedSum Set.univ 0 k`. -/
theorem countOrderedSum_univ_zero (k : ℕ) :
    countOrderedSum Set.univ 0 k = if k = 0 then 1 else 0 := by
  rw [countOrderedSum_def]
  split_ifs with hk
  · subst hk
    have : Unique {f : Fin 0 → ℕ // (∀ i, f i ∈ (Set.univ : Set ℕ)) ∧ ∑ i, f i = 0} :=
      { default := ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩
        uniq := fun _ ↦ by ext i; exact Fin.elim0 i }
    exact Nat.card_unique
  · have : IsEmpty {f : Fin 0 → ℕ //
        (∀ i, f i ∈ (Set.univ : Set ℕ)) ∧ ∑ i, f i = k} :=
      ⟨fun ⟨_, _, hsum⟩ ↦ hk (by simpa using hsum.symm)⟩
    exact Nat.card_eq_zero.mpr (Or.inl this)

/-- Explicit formula `\eqref{ExplicitSplane}` for $S_{\mathbb{Z}_{\ge 0}}(n, k)$ when
$n \ge 1$. -/
theorem countOrderedSum_univ {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    countOrderedSum Set.univ n k = (n + k - 1).choose (n - 1) := by
  rw [countOrderedSum_def]
  let A := Finset.piAntidiag (Finset.univ : Finset (Fin n)) k
  have heq :
      {f : Fin n → ℕ // (∀ i, f i ∈ (Set.univ : Set ℕ)) ∧ ∑ i, f i = k} ≃ A :=
    { toFun := fun f ↦
        ⟨f.1, Finset.mem_piAntidiag.mpr ⟨f.2.2, fun _ _ ↦ Finset.mem_univ _⟩⟩
      invFun := fun f ↦ ⟨f.1, fun _ ↦ Set.mem_univ _, (Finset.mem_piAntidiag.mp f.2).1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  dsimp only [A]
  rw [← Finset.map_sym_eq_piAntidiag (Finset.univ : Finset (Fin n)) k, Finset.card_map]
  have hsym : ((Finset.univ : Finset (Fin n)).sym k).card = Fintype.card (Sym (Fin n) k) := by
    rw [← Finset.card_univ]; congr 1; ext s; simp
  rw [hsym, Sym.card_sym_eq_choose, Fintype.card_fin]
  have hsub : n + k - 1 - k = n - 1 := by omega
  rw [← hsub]; exact (Nat.choose_symm (by omega)).symm

/-! ### 2. Bipartite parity plane tree counting (`lemmaCounting`) -/

mutual
  /-- Count of vertices at even height (if `isEven = true`) or odd height (if `isEven = false`)
  having exactly `i` children in `t : OrderedTree Unit`. -/
  def parityChildCount (isEven : Bool) (i : ℕ) : OrderedTree Unit → ℕ
    | .node _ cs =>
      (if isEven ∧ cs.length = i then 1 else 0) + parityChildCountList (!isEven) i cs

  /-- Helper summing `parityChildCount` across a list of child subtrees. -/
  def parityChildCountList (isEven : Bool) (i : ℕ) : List (OrderedTree Unit) → ℕ
    | [] => 0
    | c :: cs => parityChildCount isEven i c + parityChildCountList isEven i cs
end

private theorem parityChildCountList_eq_sum (isEven : Bool) (i : ℕ)
    (cs : List (OrderedTree Unit)) :
    parityChildCountList isEven i cs = (cs.map (parityChildCount isEven i)).sum := by
  induction cs with
  | nil => simp [parityChildCountList] | cons c cs ih => simp [parityChildCountList, ih]

/-- Number of even-height vertices with `i` children in `t : OrderedTree Unit`. -/
def evenHeightChildCount (i : ℕ) (t : OrderedTree Unit) : ℕ := parityChildCount true i t

/-- Number of odd-height vertices with `i` children in `t : OrderedTree Unit`. -/
def oddHeightChildCount (i : ℕ) (t : OrderedTree Unit) : ℕ := parityChildCount false i t

@[simp, grind =]
theorem evenHeightChildCount_node (i : ℕ) (cs : List (OrderedTree Unit)) :
    evenHeightChildCount i (.node () cs) =
      (if cs.length = i then 1 else 0) + (cs.map (oddHeightChildCount i)).sum := by
  have h : (fun c ↦ parityChildCount false i c) = oddHeightChildCount i := rfl
  rw [evenHeightChildCount, parityChildCount, parityChildCountList_eq_sum]; simp [h]

@[simp, grind =]
theorem oddHeightChildCount_node (i : ℕ) (cs : List (OrderedTree Unit)) :
    oddHeightChildCount i (.node () cs) = (cs.map (evenHeightChildCount i)).sum := by
  have h : (fun c ↦ parityChildCount true i c) = evenHeightChildCount i := rfl
  rw [oddHeightChildCount, parityChildCount, parityChildCountList_eq_sum]; simp [h]

mutual
  private def dfsParityDegrees (isEven : Bool) : OrderedTree Unit → List ℕ
    | .node _ cs => (if isEven then [cs.length] else []) ++ dfsParityDegreesList (!isEven) cs

  private def dfsParityDegreesList (isEven : Bool) : List (OrderedTree Unit) → List ℕ
    | [] => []
    | c :: cs => dfsParityDegrees isEven c ++ dfsParityDegreesList isEven cs
end

private theorem dfsParityDegreesList_eq_flatten (isEven : Bool) (cs : List (OrderedTree Unit)) :
    dfsParityDegreesList isEven cs = (cs.map (dfsParityDegrees isEven)).flatten := by
  induction cs with
  | nil => simp [dfsParityDegreesList] | cons c cs ih => simp [dfsParityDegreesList, ih]

private def dfsEvenDegrees (t : OrderedTree Unit) : List ℕ := dfsParityDegrees true t
private def dfsOddDegrees (t : OrderedTree Unit) : List ℕ := dfsParityDegrees false t

private theorem dfsEvenDegrees_node (cs : List (OrderedTree Unit)) :
    dfsEvenDegrees (.node () cs) = cs.length :: (cs.map dfsOddDegrees).flatten := by
  have h : (fun c ↦ dfsParityDegrees false c) = dfsOddDegrees := rfl
  rw [dfsEvenDegrees, dfsParityDegrees, dfsParityDegreesList_eq_flatten]; simp [h]

private theorem dfsOddDegrees_node (cs : List (OrderedTree Unit)) :
    dfsOddDegrees (.node () cs) = (cs.map dfsEvenDegrees).flatten := by
  have h : (fun c ↦ dfsParityDegrees true c) = dfsEvenDegrees := rfl
  rw [dfsOddDegrees, dfsParityDegrees, dfsParityDegreesList_eq_flatten]; simp [h]

private theorem count_flatten {α : Type*} [DecidableEq α] (a : α) (L : List (List α)) :
    L.flatten.count a = (L.map (List.count a)).sum := by
  induction L with | nil => simp | cons x xs ih => simp [List.count_append, ih]

private theorem length_flatten {α : Type*} (L : List (List α)) :
    L.flatten.length = (L.map List.length).sum := by
  induction L with | nil => simp | cons x xs ih => simp [ih]

private theorem sum_flatten (L : List (List ℕ)) :
    L.flatten.sum = (L.map List.sum).sum := by
  induction L with | nil => simp | cons x xs ih => simp [ih]

private theorem dfsDegrees_count (t : OrderedTree Unit) (i : ℕ) :
    (dfsEvenDegrees t).count i = evenHeightChildCount i t ∧
      (dfsOddDegrees t).count i = oddHeightChildCount i t := by
  induction t using OrderedTree.ind with | node u cs ih =>
    cases u
    rw [dfsEvenDegrees_node, dfsOddDegrees_node, evenHeightChildCount_node,
      oddHeightChildCount_node]
    have h1 : (cs.map dfsOddDegrees).flatten.count i = (cs.map (oddHeightChildCount i)).sum := by
      rw [count_flatten, List.map_map]; congr 1; exact List.map_congr_left fun c hc ↦ (ih c hc).2
    have h2 : (cs.map dfsEvenDegrees).flatten.count i = (cs.map (evenHeightChildCount i)).sum := by
      rw [count_flatten, List.map_map]; congr 1; exact List.map_congr_left fun c hc ↦ (ih c hc).1
    refine ⟨?_, h2⟩
    rw [List.count_cons, h1, Nat.add_comm]; congr 1; by_cases hlen : cs.length = i <;> simp [hlen]

private theorem one_le_length_dfsEvenDegrees (t : OrderedTree Unit) :
    1 ≤ (dfsEvenDegrees t).length := by
  cases t with | node u cs => cases u; rw [dfsEvenDegrees_node]; simp

private theorem sum_dfsDegrees (t : OrderedTree Unit) :
    (dfsEvenDegrees t).sum = (dfsOddDegrees t).length ∧
      (dfsOddDegrees t).sum + 1 = (dfsEvenDegrees t).length := by
  induction t using OrderedTree.ind with | node u cs ih =>
    cases u
    rw [dfsEvenDegrees_node, dfsOddDegrees_node, List.sum_cons, List.length_cons,
      length_flatten, length_flatten, sum_flatten, sum_flatten, List.map_map, List.map_map,
      List.map_map, List.map_map]
    have h1 : cs.length + (cs.map (List.sum ∘ dfsOddDegrees)).sum =
        (cs.map (List.length ∘ dfsEvenDegrees)).sum := by
      induction cs with
      | nil => simp
      | cons c cs ihcs =>
        have hc := (ih c List.mem_cons_self).2
        have hrest := ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)
        simp only [List.length_cons, List.map_cons, Function.comp_apply, List.sum_cons] at hrest ⊢
        omega
    exact ⟨h1, congrArg (· + 1)
      (congrArg List.sum (List.map_congr_left fun c hc ↦ (ih c hc).1))⟩

private def IsLukasiewicz (c : List ℕ) : Prop :=
  c ≠ [] ∧ c.sum + 1 = c.length ∧ ∀ k, 1 ≤ k → k < c.length → k ≤ (c.take k).sum

private def blockSums : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: l₁, l₂ => (l₂.take a).sum :: blockSums l₁ (l₂.drop a)

private theorem length_blockSums (l₁ l₂ : List ℕ) :
    (blockSums l₁ l₂).length = l₁.length := by
  induction l₁ generalizing l₂ with
  | nil => simp [blockSums] | cons a l₁ ih => simp [blockSums, ih]

private theorem sum_take_add (l : List ℕ) (a b : ℕ) :
    (l.take (a + b)).sum = (l.take a).sum + ((l.drop a).take b).sum := by
  induction l generalizing a b with
  | nil => simp
  | cons x l ih => cases a with
    | zero => simp
    | succ a => simp only [Nat.succ_add, List.take_succ_cons, List.drop_succ_cons, List.sum_cons]
                rw [ih a b, Nat.add_assoc]

private theorem sum_take_blockSums (l₁ l₂ : List ℕ) (k : ℕ) :
    ((blockSums l₁ l₂).take k).sum = (l₂.take (l₁.take k).sum).sum := by
  induction l₁ generalizing l₂ k with
  | nil => simp [blockSums]
  | cons a l₁ ih => cases k with
    | zero => simp [blockSums]
    | succ k => simp only [blockSums, List.take_succ_cons, List.sum_cons, ih]; rw [← sum_take_add]

private theorem sum_blockSums_eq (l₁ l₂ : List ℕ) (h : l₁.sum = l₂.length) :
    (blockSums l₁ l₂).sum = l₂.sum := by
  have h1 := sum_take_blockSums l₁ l₂ l₁.length
  have hl : (blockSums l₁ l₂).take l₁.length = blockSums l₁ l₂ := by
    rw [← length_blockSums l₁ l₂, List.take_length]
  rw [hl, List.take_length, h, List.take_length] at h1; exact h1

private theorem sum_take_mono (l : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    (l.take a).sum ≤ (l.take b).sum := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab; rw [sum_take_add]; exact Nat.le_add_right _ _

private theorem sum_take_dfs_children (cs : List (OrderedTree Unit))
    (hB : ∀ c ∈ cs, ∀ m, m < (dfsOddDegrees c).length →
      m + 1 ≤ ((dfsEvenDegrees c).take (((dfsOddDegrees c).take m).sum + 1)).sum) :
    ∀ k' < (cs.map dfsOddDegrees).flatten.length,
      k' + 1 ≤ ((cs.map dfsEvenDegrees).flatten.take
        (cs.length + ((cs.map dfsOddDegrees).flatten.take k').sum)).sum := by
  induction cs with
  | nil => intro k' hk'; simp at hk'
  | cons c cs ihcs =>
    intro k' hklt
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at hklt ⊢
    by_cases hkc : k' < (dfsOddDegrees c).length
    · rw [List.take_append_of_le_length (Nat.le_of_lt hkc)]
      have hsub := hB c List.mem_cons_self k' hkc
      have hmono := sum_take_mono (dfsEvenDegrees c) (show ((dfsOddDegrees c).take k').sum + 1 ≤
          cs.length + 1 + ((dfsOddDegrees c).take k').sum by omega)
      have htake2 :
          ((dfsEvenDegrees c).take (cs.length + 1 + ((dfsOddDegrees c).take k').sum)).sum ≤
            ((dfsEvenDegrees c ++ (cs.map dfsEvenDegrees).flatten).take
              (cs.length + 1 + ((dfsOddDegrees c).take k').sum)).sum := by
        rw [List.take_append, List.sum_append]; exact Nat.le_add_right _ _
      omega
    · have hkge : (dfsOddDegrees c).length ≤ k' := Nat.le_of_not_lt hkc
      let k'' := k' - (dfsOddDegrees c).length
      have htake1 : (dfsOddDegrees c ++ (cs.map dfsOddDegrees).flatten).take k' =
          dfsOddDegrees c ++ (cs.map dfsOddDegrees).flatten.take k'' := by
        rw [List.take_append, List.take_of_length_le hkge]
      rw [htake1, List.sum_append]
      have hcs_sum := (sum_dfsDegrees c).2; have hlen_c := one_le_length_dfsEvenDegrees c
      rw [show cs.length + 1 + ((dfsOddDegrees c).sum +
            ((cs.map dfsOddDegrees).flatten.take k'').sum) = (dfsEvenDegrees c).length +
            (cs.length + ((cs.map dfsOddDegrees).flatten.take k'').sum) by omega,
        List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.sum_append, (sum_dfsDegrees c).1]
      have ihval := ihcs (fun d hd ↦ hB d (List.mem_cons_of_mem c hd)) k'' (by omega); omega

private theorem sum_take_dfs_duality (t : OrderedTree Unit) :
    (∀ k, 1 ≤ k → k < (dfsEvenDegrees t).length →
        k ≤ ((dfsOddDegrees t).take ((dfsEvenDegrees t).take k).sum).sum) ∧
      (∀ k, k < (dfsOddDegrees t).length →
        k + 1 ≤ ((dfsEvenDegrees t).take (((dfsOddDegrees t).take k).sum + 1)).sum) := by
  induction t using OrderedTree.ind with
  | node u cs ih =>
    cases u
    have hA : ∀ k, 1 ≤ k → k < (dfsEvenDegrees (.node () cs)).length →
        k ≤ ((dfsOddDegrees (.node () cs)).take
          ((dfsEvenDegrees (.node () cs)).take k).sum).sum := by
      intro k hk1 hklt; rw [dfsEvenDegrees_node] at hklt ⊢; rw [dfsOddDegrees_node]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rw [List.length_cons, Nat.add_lt_add_iff_right] at hklt
      simp only [List.take_succ_cons, List.sum_cons]
      have := sum_take_dfs_children cs (fun c hc ↦ (ih c hc).2) k' hklt; omega
    refine ⟨hA, fun k hklt ↦ ?_⟩
    let t0 : OrderedTree Unit := .node () cs; let s := ((dfsOddDegrees t0).take k).sum + 1
    by_cases hs : (dfsEvenDegrees t0).length ≤ s
    · change k + 1 ≤ ((dfsEvenDegrees t0).take s).sum
      rw [List.take_of_length_le hs, (sum_dfsDegrees t0).1]; exact hklt
    · have hback := hA s (by omega) (Nat.lt_of_not_le hs)
      change k + 1 ≤ ((dfsEvenDegrees t0).take s).sum; by_contra hnot
      have hmono := sum_take_mono (dfsOddDegrees t0)
        (show ((dfsEvenDegrees t0).take s).sum ≤ k by omega)
      change s ≤ ((dfsOddDegrees t0).take ((dfsEvenDegrees t0).take s).sum).sum at hback
      have hsdef : s = ((dfsOddDegrees t0).take k).sum + 1 := rfl; omega

private theorem isLukasiewicz_dfs (t : OrderedTree Unit) :
    IsLukasiewicz (blockSums (dfsEvenDegrees t) (dfsOddDegrees t)) := by
  refine ⟨fun h ↦ ?_, ?_, fun k hk1 hklt ↦ ?_⟩
  · have hl := length_blockSums (dfsEvenDegrees t) (dfsOddDegrees t)
    rw [h, List.length_nil] at hl; have := one_le_length_dfsEvenDegrees t; omega
  · rw [sum_blockSums_eq _ _ (sum_dfsDegrees t).1, length_blockSums]; exact (sum_dfsDegrees t).2
  · rw [length_blockSums] at hklt; rw [sum_take_blockSums]
    exact (sum_take_dfs_duality t).1 k hk1 hklt

mutual
  private def decodeTree :
      (l₁ l₂ : List ℕ) →
        Option {p : OrderedTree Unit × List ℕ × List ℕ //
          p.2.1.length + p.2.2.length < l₁.length + l₂.length}
    | [], _ => none
    | d :: l₁, l₂ =>
      match decodeForest d l₂ l₁ with
      | none => none
      | some ⟨(cs, r₂, r₁), hlen⟩ => some ⟨(.node () cs, r₁, r₂), by
          dsimp only at hlen; simp only [List.length_cons]; omega⟩
  termination_by l₁ l₂ => (l₁.length + l₂.length, 0)

  private def decodeForest :
      (n : ℕ) → (l₁ l₂ : List ℕ) →
        Option {p : List (OrderedTree Unit) × List ℕ × List ℕ //
          p.2.1.length + p.2.2.length ≤ l₁.length + l₂.length}
    | 0, l₁, l₂ => some ⟨([], l₁, l₂), le_rfl⟩
    | n + 1, l₁, l₂ =>
      match decodeTree l₁ l₂ with
      | none => none
      | some ⟨(t, r₁, r₂), hlen₁⟩ =>
        match decodeForest n r₁ r₂ with
        | none => none
        | some ⟨(ts, r₁', r₂'), hlen₂⟩ =>
          some ⟨(t :: ts, r₁', r₂'), Nat.le_trans hlen₂ (Nat.le_of_lt hlen₁)⟩
  termination_by n l₁ l₂ => (l₁.length + l₂.length, n + 1)
end

private def decodeOpt (l₁ l₂ : List ℕ) : Option (OrderedTree Unit × List ℕ × List ℕ) :=
  (decodeTree l₁ l₂).map Subtype.val

private def decodeForestOpt (n : ℕ) (l₁ l₂ : List ℕ) :
    Option (List (OrderedTree Unit) × List ℕ × List ℕ) :=
  (decodeForest n l₁ l₂).map Subtype.val

private theorem decodeTree_sound_aux :
    ∀ (N : ℕ) (l₁ l₂ : List ℕ), l₁.length + l₂.length ≤ N →
      (∀ t r₁ r₂, decodeOpt l₁ l₂ = some (t, r₁, r₂) →
        l₁ = dfsEvenDegrees t ++ r₁ ∧ l₂ = dfsOddDegrees t ++ r₂) ∧
      (∀ n cs r₁ r₂, decodeForestOpt n l₁ l₂ = some (cs, r₁, r₂) →
        cs.length = n ∧ l₁ = (cs.map dfsEvenDegrees).flatten ++ r₁ ∧
          l₂ = (cs.map dfsOddDegrees).flatten ++ r₂) := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro l₁ l₂ hN
    have htree : ∀ t r₁ r₂, decodeOpt l₁ l₂ = some (t, r₁, r₂) →
        l₁ = dfsEvenDegrees t ++ r₁ ∧ l₂ = dfsOddDegrees t ++ r₂ := by
      intro t r₁ r₂ hdec; cases l₁ with
      | nil => simp [decodeOpt, decodeTree] at hdec
      | cons d l₁' =>
        simp only [decodeOpt, decodeTree, Option.map_eq_some_iff] at hdec
        rcases hdec with ⟨⟨p, _⟩, hfor, hp_eq⟩
        cases hres : decodeForest d l₂ l₁' with
        | none => simp [hres] at hfor
        | some q =>
          rcases q with ⟨⟨cs, r₂', r₁'⟩, _⟩; rw [hres] at hfor; cases hfor; cases hp_eq
          have hN' : l₂.length + l₁'.length < N := by simp only [List.length_cons] at hN; omega
          rcases (ih _ hN' l₂ l₁' le_rfl).2 d cs r₂ r₁
            (by simp [decodeForestOpt, hres]) with ⟨hclen, hl₂, hl₁'⟩
          simp only [dfsEvenDegrees_node, dfsOddDegrees_node, hclen, ← hl₁', ← hl₂,
            List.cons_append]
          exact ⟨trivial, trivial⟩
    refine ⟨htree, fun n cs r₁ r₂ hfor ↦ ?_⟩
    cases n with
    | zero =>
      simp only [decodeForestOpt, decodeForest, Option.map_eq_some_iff] at hfor
      rcases hfor with ⟨⟨p, _⟩, h1, h2⟩; cases h1; cases h2; simp
    | succ n =>
      simp only [decodeForestOpt, decodeForest, Option.map_eq_some_iff] at hfor
      rcases hfor with ⟨⟨p, _⟩, h1, h2⟩
      cases ht : decodeTree l₁ l₂ with
      | none => simp [ht] at h1
      | some q₁ =>
        rcases q₁ with ⟨⟨t, s₁, s₂⟩, hlen₁⟩; rw [ht] at h1; dsimp only at h1
        cases hf : decodeForest n s₁ s₂ with
        | none => simp [hf] at h1
        | some q₂ =>
          rcases q₂ with ⟨⟨ts, r₁', r₂'⟩, _⟩; rw [hf] at h1; cases h1; cases h2
          rcases htree t s₁ s₂ (by simp [decodeOpt, ht]) with ⟨hl₁, hl₂⟩
          have hsN : s₁.length + s₂.length < N := by dsimp only at hlen₁; omega
          rcases (ih _ hsN s₁ s₂ le_rfl).2 n ts r₁ r₂
            (by simp [decodeForestOpt, hf]) with ⟨htslen, hs₁, hs₂⟩
          exact ⟨by simp [htslen],
            by rw [hl₁, hs₁, List.map_cons, List.flatten_cons, List.append_assoc],
            by rw [hl₂, hs₂, List.map_cons, List.flatten_cons, List.append_assoc]⟩

private theorem decodeOpt_sound {l₁ l₂ : List ℕ} {t : OrderedTree Unit} {r₁ r₂ : List ℕ}
    (h : decodeOpt l₁ l₂ = some (t, r₁, r₂)) :
    l₁ = dfsEvenDegrees t ++ r₁ ∧ l₂ = dfsOddDegrees t ++ r₂ :=
  (decodeTree_sound_aux (l₁.length + l₂.length) l₁ l₂ le_rfl).1 t r₁ r₂ h

private theorem decodeOpt_dfs (t : OrderedTree Unit) (r₁ r₂ : List ℕ) :
    decodeOpt (dfsEvenDegrees t ++ r₁) (dfsOddDegrees t ++ r₂) = some (t, r₁, r₂) := by
  induction t using OrderedTree.ind generalizing r₁ r₂ with
  | node u cs ih =>
    cases u; rw [dfsEvenDegrees_node, dfsOddDegrees_node, List.cons_append]
    suffices hfor : decodeForestOpt cs.length ((cs.map dfsEvenDegrees).flatten ++ r₂)
        ((cs.map dfsOddDegrees).flatten ++ r₁) = some (cs, r₂, r₁) by
      simp only [decodeOpt, decodeTree, Option.map_eq_some_iff]
      simp only [decodeForestOpt, Option.map_eq_some_iff] at hfor
      rcases hfor with ⟨⟨⟨cs', r₂', r₁'⟩, _⟩, hfor', heq⟩; cases heq
      exact ⟨⟨(.node () cs, r₁, r₂), _⟩, by rw [hfor'], rfl⟩
    induction cs generalizing r₁ r₂ with
    | nil => simp [decodeForestOpt, decodeForest]
    | cons c cs ihcs =>
      simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc]
      have hc := ih c List.mem_cons_self ((cs.map dfsEvenDegrees).flatten ++ r₂)
        ((cs.map dfsOddDegrees).flatten ++ r₁)
      have hrest := ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd)) r₁ r₂
      simp only [decodeOpt, Option.map_eq_some_iff] at hc
      simp only [decodeForestOpt, Option.map_eq_some_iff] at hrest
      rcases hc with ⟨⟨⟨t', s₁, s₂⟩, _⟩, htc, hceq⟩; cases hceq
      rcases hrest with ⟨⟨⟨ts', s₁', s₂'⟩, _⟩, hfor', hreq⟩; cases hreq
      simp [decodeForestOpt, decodeForest, htc, hfor']

private theorem decodeOpt_isSome_aux :
    ∀ (N : ℕ) (l₁ l₂ : List ℕ), l₁.length + l₂.length ≤ N →
      (l₁.sum ≤ l₂.length → l₂.sum + 1 ≤ l₁.length →
        (decodeOpt l₁ l₂).isSome) ∧
      (∀ n, l₁.sum ≤ l₂.length → l₂.sum + n ≤ l₁.length →
        (decodeForestOpt n l₁ l₂).isSome) := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro l₁ l₂ hN
    have htree : l₁.sum ≤ l₂.length → l₂.sum + 1 ≤ l₁.length →
        (decodeOpt l₁ l₂).isSome := by
      intro h12 h21; cases l₁ with
      | nil => simp at h21
      | cons a l₁' =>
        have hN' : l₂.length + l₁'.length < N := by simp only [List.length_cons] at hN; omega
        simp only [List.sum_cons, List.length_cons] at h12 h21
        obtain ⟨⟨cs, r₂, r₁⟩, hf⟩ := Option.isSome_iff_exists.mp
          ((ih _ hN' l₂ l₁' le_rfl).2 a (by omega) (by omega))
        simp only [decodeForestOpt, Option.map_eq_some_iff] at hf
        rcases hf with ⟨⟨p, _⟩, hfor', heq⟩; cases heq; simp [decodeOpt, decodeTree, hfor']
    refine ⟨htree, fun n h12 h21 ↦ ?_⟩
    cases n with
    | zero => simp [decodeForestOpt, decodeForest]
    | succ n =>
      obtain ⟨⟨t, r₁, r₂⟩, hteq⟩ := Option.isSome_iff_exists.mp (htree h12 (by omega))
      have hs := decodeOpt_sound hteq
      have hr1 : l₁.length = (dfsEvenDegrees t).length + r₁.length := by
        rw [hs.1, List.length_append]
      have hr2 : l₂.length = (dfsOddDegrees t).length + r₂.length := by
        rw [hs.2, List.length_append]
      have hrs1 : l₁.sum = (dfsOddDegrees t).length + r₁.sum := by
        rw [hs.1, List.sum_append, (sum_dfsDegrees t).1]
      have hrs2 : l₂.sum = (dfsOddDegrees t).sum + r₂.sum := by rw [hs.2, List.sum_append]
      have hdeg := (sum_dfsDegrees t).2; have hlen_ev := one_le_length_dfsEvenDegrees t
      obtain ⟨⟨ts, r₁', r₂'⟩, hfor⟩ := Option.isSome_iff_exists.mp
        ((ih _ (by omega) r₁ r₂ le_rfl).2 n (by omega) (by omega))
      simp only [decodeOpt, Option.map_eq_some_iff] at hteq
      simp only [decodeForestOpt, Option.map_eq_some_iff] at hfor
      rcases hteq with ⟨⟨p₁, _⟩, htree', heq₁⟩; cases heq₁
      rcases hfor with ⟨⟨p₂, _⟩, hfor', heq₂⟩; cases heq₂
      simp [decodeForestOpt, decodeForest, htree', hfor']

private theorem decodeOpt_eq_some_nil {l₁ l₂ : List ℕ}
    (h12 : l₁.sum = l₂.length) (h21 : l₂.sum + 1 = l₁.length)
    (hluk : IsLukasiewicz (blockSums l₁ l₂)) :
    ∃ t, decodeOpt l₁ l₂ = some (t, [], []) := by
  obtain ⟨⟨t, r₁, r₂⟩, hdec⟩ := Option.isSome_iff_exists.mp
    ((decodeOpt_isSome_aux (l₁.length + l₂.length) l₁ l₂ le_rfl).1
      (le_of_eq h12) (le_of_eq h21))
  have hs := decodeOpt_sound hdec
  have hk_le : (dfsEvenDegrees t).length ≤ l₁.length := by
    rw [hs.1, List.length_append]; exact Nat.le_add_right _ _
  have hk_eq : (dfsEvenDegrees t).length = l₁.length := by
    by_contra hne
    have hbig := hluk.2.2 (dfsEvenDegrees t).length (one_le_length_dfsEvenDegrees t)
      (by rw [length_blockSums]; exact Nat.lt_of_le_of_ne hk_le hne)
    rw [sum_take_blockSums, show l₁.take (dfsEvenDegrees t).length = dfsEvenDegrees t by
        rw [hs.1, List.take_left],
      show l₂.take (dfsEvenDegrees t).sum = dfsOddDegrees t by
        rw [hs.2, (sum_dfsDegrees t).1, List.take_left]] at hbig
    have := (sum_dfsDegrees t).2; omega
  have hr₁ : r₁ = [] := List.length_eq_zero_iff.mp (by
    have hlen1 : l₁.length = (dfsEvenDegrees t).length + r₁.length := by
      rw [hs.1, List.length_append]
    omega)
  have hr₂ : r₂ = [] := List.length_eq_zero_iff.mp (by
    have hlen2 : l₂.length = (dfsOddDegrees t).length + r₂.length := by
      rw [hs.2, List.length_append]
    have hsum1 : l₁.sum = (dfsEvenDegrees t).sum + r₁.sum := by rw [hs.1, List.sum_append]
    rw [hr₁, List.sum_nil, add_zero, (sum_dfsDegrees t).1, h12] at hsum1; omega)
  subst hr₁ hr₂; exact ⟨t, hdec⟩

private def shiftStep (p : List ℕ × List ℕ) : List ℕ × List ℕ :=
  match p.1 with | [] => ([], p.2) | a :: l₁ => (l₁ ++ [a], p.2.drop a ++ p.2.take a)

private def shiftIter : ℕ → List ℕ × List ℕ → List ℕ × List ℕ
  | 0, p => p
  | k + 1, p => shiftStep (shiftIter k p)

private theorem shiftIter_add (j k : ℕ) (p : List ℕ × List ℕ) :
    shiftIter (j + k) p = shiftIter j (shiftIter k p) := by
  induction j with | zero => simp [shiftIter] | succ j ih => simp [shiftIter, Nat.succ_add, ih]

private theorem shiftStep_inv {l₁ l₂ : List ℕ} (h12 : l₁.sum = l₂.length) :
    (shiftStep (l₁, l₂)).1.length = l₁.length ∧
      (shiftStep (l₁, l₂)).2.length = l₂.length ∧
      (shiftStep (l₁, l₂)).1.sum = l₁.sum ∧ (shiftStep (l₁, l₂)).2.sum = l₂.sum ∧
      (∀ i, (shiftStep (l₁, l₂)).1.count i = l₁.count i) ∧
      (∀ i, (shiftStep (l₁, l₂)).2.count i = l₂.count i) := by
  cases l₁ with
  | nil => simp [shiftStep]
  | cons a l₁ =>
    simp only [shiftStep, List.length_append, List.length_cons, List.length_nil,
      List.length_drop, List.length_take, List.sum_append, List.sum_cons, List.sum_nil,
      add_zero, List.count_append, List.count_cons, List.count_nil]
    have ha : a ≤ l₂.length := by rw [← h12, List.sum_cons]; exact Nat.le_add_right _ _
    have hsum_split : (l₂.take a).sum + (l₂.drop a).sum = l₂.sum := by
      rw [← List.sum_append, List.take_append_drop]
    have hcnt_split : ∀ i, (l₂.take a).count i + (l₂.drop a).count i = l₂.count i :=
      fun i ↦ by rw [← List.count_append, List.take_append_drop]
    refine ⟨trivial, by omega, by ring, by omega, fun i ↦ by omega, fun i ↦ ?_⟩
    have := hcnt_split i; omega

private theorem shiftIter_inv (k : ℕ) {l₁ l₂ : List ℕ} (h12 : l₁.sum = l₂.length) :
    (shiftIter k (l₁, l₂)).1.length = l₁.length ∧
      (shiftIter k (l₁, l₂)).2.length = l₂.length ∧
      (shiftIter k (l₁, l₂)).1.sum = l₁.sum ∧
      (shiftIter k (l₁, l₂)).2.sum = l₂.sum ∧
      (∀ i, (shiftIter k (l₁, l₂)).1.count i = l₁.count i) ∧
      (∀ i, (shiftIter k (l₁, l₂)).2.count i = l₂.count i) := by
  induction k with
  | zero => simp [shiftIter]
  | succ k ih =>
    have hstep := shiftStep_inv (show (shiftIter k (l₁, l₂)).1.sum =
        (shiftIter k (l₁, l₂)).2.length by rw [ih.2.2.1, ih.2.1, h12])
    exact ⟨hstep.1.trans ih.1, hstep.2.1.trans ih.2.1, hstep.2.2.1.trans ih.2.2.1,
      hstep.2.2.2.1.trans ih.2.2.2.1, fun i ↦ (hstep.2.2.2.2.1 i).trans (ih.2.2.2.2.1 i),
      fun i ↦ (hstep.2.2.2.2.2 i).trans (ih.2.2.2.2.2 i)⟩

private theorem shiftIter_eq_drop_take (k : ℕ) {l₁ l₂ : List ℕ}
    (hk : k ≤ l₁.length) (h12 : l₁.sum = l₂.length) :
    (shiftIter k (l₁, l₂)).1 = l₁.drop k ++ l₁.take k ∧
      (shiftIter k (l₁, l₂)).2 =
        l₂.drop (l₁.take k).sum ++ l₂.take (l₁.take k).sum := by
  induction k with
  | zero => simp [shiftIter]
  | succ k ih =>
    have hk' : k < l₁.length := hk
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_lt hk')
    have hpair : shiftIter k (l₁, l₂) =
        (l₁.drop k ++ l₁.take k, l₂.drop (l₁.take k).sum ++ l₂.take (l₁.take k).sum) :=
      Prod.ext ih1 ih2
    have hsplit : l₁.drop k = l₁[k] :: l₁.drop (k + 1) := List.drop_eq_getElem_cons hk'
    have htake : l₁.take (k + 1) = l₁.take k ++ [l₁[k]] :=
      List.take_succ_eq_append_getElem hk'
    simp only [shiftIter]; rw [hpair, hsplit, List.cons_append]
    simp only [shiftStep, List.append_assoc]
    refine ⟨by rw [htake], ?_⟩
    have hlen_drop : (l₂.drop (l₁.take k).sum).length = l₂.length - (l₁.take k).sum :=
      List.length_drop
    have hsum_take : (l₁.take k).sum + l₁[k] ≤ l₂.length := by
      have hle := sum_take_mono l₁ hk
      rw [List.take_length, h12, htake, List.sum_append, List.sum_singleton] at hle; exact hle
    rw [List.drop_append_of_le_length (by omega), List.drop_drop,
      List.take_append_of_le_length (by omega), htake, List.sum_append, List.sum_singleton,
      List.append_assoc]
    congr 1
    have hlen1 : (l₂.take (l₁.take k).sum).length = (l₁.take k).sum := by
      rw [List.length_take]; omega
    conv_rhs => rw [← List.take_append_drop (l₁.take k).sum l₂]
    rw [List.take_append, hlen1]; simp

private theorem shiftIter_length_eq {l₁ l₂ : List ℕ} (h12 : l₁.sum = l₂.length) :
    shiftIter l₁.length (l₁, l₂) = (l₁, l₂) := by
  have h := shiftIter_eq_drop_take l₁.length le_rfl h12
  exact Prod.ext (by rw [h.1, List.drop_length, List.nil_append, List.take_length])
    (by rw [h.2, List.take_length, h12, List.drop_length, List.nil_append, List.take_length])

private theorem blockSums_shiftStep {l₁ l₂ : List ℕ} (h12 : l₁.sum = l₂.length) :
    blockSums (shiftStep (l₁, l₂)).1 (shiftStep (l₁, l₂)).2 =
      (blockSums l₁ l₂).drop 1 ++ (blockSums l₁ l₂).take 1 := by
  cases l₁ with | nil => simp [shiftStep, blockSums] | cons a l₁ =>
    simp only [shiftStep, blockSums, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero]
    have ha : a ≤ l₂.length := by rw [← h12, List.sum_cons]; exact Nat.le_add_right _ _
    have hsum : l₁.sum = (l₂.drop a).length := by
      rw [List.length_drop, ← h12, List.sum_cons]; omega
    have gen : ∀ (u v w : List ℕ), u.sum = v.length → a ≤ w.length →
        blockSums (u ++ [a]) (v ++ w) = blockSums u v ++ [(w.take a).sum] := by
      intro u; induction u with
      | nil =>
        intro v w hv _; have hv0 : v = [] := List.length_eq_zero_iff.mp (by simpa using hv.symm)
        subst hv0; simp [blockSums]
      | cons b u ihu =>
        intro v w hv hw; simp only [List.sum_cons] at hv; have hbv : b ≤ v.length := by omega
        simp only [List.cons_append, blockSums]
        rw [List.take_append_of_le_length hbv, List.drop_append_of_le_length hbv,
          ihu (v.drop b) w (by rw [List.length_drop]; omega) hw]
    have hlen_w : (l₂.take a).length = a := by rw [List.length_take]; omega
    have res := gen l₁ (l₂.drop a) (l₂.take a) hsum (by omega)
    rwa [List.take_of_length_le (le_of_eq hlen_w)] at res

private theorem blockSums_shiftIter (k : ℕ) {l₁ l₂ : List ℕ}
    (hk : k ≤ l₁.length) (h12 : l₁.sum = l₂.length) :
    blockSums (shiftIter k (l₁, l₂)).1 (shiftIter k (l₁, l₂)).2 =
      (blockSums l₁ l₂).drop k ++ (blockSums l₁ l₂).take k := by
  induction k with | zero => simp [shiftIter] | succ k ih =>
    have hk' : k < l₁.length := hk; have ihk := ih (Nat.le_of_lt hk')
    have hinv := shiftIter_inv k h12
    have hstep := blockSums_shiftStep (show (shiftIter k (l₁, l₂)).1.sum =
        (shiftIter k (l₁, l₂)).2.length by rw [hinv.2.2.1, hinv.2.1, h12])
    simp only [shiftIter]; rw [hstep, ihk]
    have hk_bs : k < (blockSums l₁ l₂).length := by rw [length_blockSums]; exact hk'
    have hdrop1 : ((blockSums l₁ l₂).drop k ++ (blockSums l₁ l₂).take k).drop 1 =
        (blockSums l₁ l₂).drop (k + 1) ++ (blockSums l₁ l₂).take k := by
      rw [List.drop_eq_getElem_cons hk_bs, List.cons_append, List.drop_succ_cons, List.drop_zero]
    have htake1 : ((blockSums l₁ l₂).drop k ++ (blockSums l₁ l₂).take k).take 1 =
        [(blockSums l₁ l₂)[k]] := by
      rw [List.drop_eq_getElem_cons hk_bs, List.cons_append, List.take_succ_cons, List.take_zero]
    rw [hdrop1, htake1, List.take_succ_eq_append_getElem hk_bs, List.append_assoc]

private theorem cycle_lemma_exists_unique {c : List ℕ} (hc_ne : c ≠ [])
    (hc_sum : c.sum + 1 = c.length) :
    ∃! k : Fin c.length, IsLukasiewicz (c.drop k.1 ++ c.take k.1) := by
  let S : ℕ → ℤ := fun m ↦ ((c.take m).sum : ℤ) - m
  have hS_len : S c.length = -1 := by simp only [S, List.take_length]; omega
  let vals := (Finset.univ : Finset (Fin c.length)).image (fun i : Fin c.length ↦ S i.1)
  have hvals_ne : vals.Nonempty := ⟨S 0, Finset.mem_image.mpr
    ⟨⟨0, List.length_pos_of_ne_nil hc_ne⟩, Finset.mem_univ _, rfl⟩⟩
  let mmin := vals.min' hvals_ne
  let mins := (Finset.univ : Finset (Fin c.length)).filter (fun i : Fin c.length ↦ S i.1 = mmin)
  have hmins_ne : mins.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals_ne)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let k0 := mins.min' hmins_ne
  have hk0_mem : S k0.1 = mmin := (Finset.mem_filter.mp (Finset.min'_mem mins hmins_ne)).2
  have hk0_le : ∀ j : Fin c.length, S k0.1 ≤ S j.1 := fun j ↦ by
    rw [hk0_mem]
    exact Finset.min'_le vals (S j.1) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have hk0_lt : ∀ j : Fin c.length, j.1 < k0.1 → S k0.1 < S j.1 := fun j hj ↦
    lt_of_le_of_ne (hk0_le j) fun heq ↦ Nat.not_lt.mpr (Finset.min'_le mins j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0_mem ▸ heq.symm⟩)) hj
  have htake_sum : ∀ (k m : ℕ), k ≤ c.length → m ≤ c.length →
      (((c.drop k ++ c.take k).take m).sum : ℤ) - m =
        if m ≤ c.length - k then S (k + m) - S k
        else (S c.length - S k) + S (m - (c.length - k)) := by
    intro k m hk hm
    have hdrop_len : (c.drop k).length = c.length - k := List.length_drop
    split_ifs with hmk
    · rw [List.take_append_of_le_length (by omega)]
      have h1 : (c.take (k + m)).sum = (c.take k).sum + ((c.drop k).take m).sum :=
        sum_take_add c k m
      simp only [S] at *; omega
    · rw [List.take_append, List.take_of_length_le (by omega), List.sum_append, hdrop_len,
        List.take_take, min_eq_left (by omega)]
      have h1 : c.sum = (c.take k).sum + (c.drop k).sum := by
        rw [← List.sum_append, List.take_append_drop]
      simp only [S, List.take_length]; omega
  have hisLuk : ∀ k : Fin c.length,
      IsLukasiewicz (c.drop k.1 ++ c.take k.1) ↔
        (∀ j : Fin c.length, S k.1 ≤ S j.1) ∧
          (∀ j : Fin c.length, j.1 < k.1 → S k.1 < S j.1) := by
    intro k; have hk_lt := k.2
    have hrot_len : (c.drop k.1 ++ c.take k.1).length = c.length := by
      rw [List.length_append, List.length_drop, List.length_take]; omega
    constructor
    · rintro ⟨_, _, hpref⟩
      have hzero : 0 < k.1 → S k.1 < S 0 := fun hk0 ↦ by
        have hp := hpref (c.length - k.1) (by omega) (by rw [hrot_len]; omega)
        have hts := htake_sum k.1 (c.length - k.1) (Nat.le_of_lt hk_lt) (by omega)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (le_refl _) h),
          show k.1 + (c.length - k.1) = c.length by omega, hS_len] at hts
        simp only [S, List.take_zero, List.sum_nil, CharP.cast_eq_zero, sub_self] at *; omega
      have hlt_left : ∀ j : Fin c.length, j.1 < k.1 → S k.1 < S j.1 := fun j hj ↦ by
        by_cases hj0 : j.1 = 0
        · rw [hj0]; exact hzero (by omega)
        · have hp := hpref (c.length - k.1 + j.1) (by omega) (by rw [hrot_len]; omega)
          have hts := htake_sum k.1 (c.length - k.1 + j.1) (Nat.le_of_lt hk_lt) (by omega)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), hS_len,
            show c.length - k.1 + j.1 - (c.length - k.1) = j.1 by omega] at hts
          simp only [S] at hts ⊢; omega
      refine ⟨fun j ↦ ?_, hlt_left⟩
      by_cases hjk : k.1 ≤ j.1
      · by_cases heq : j.1 = k.1
        · rw [heq]
        · have hp := hpref (j.1 - k.1) (by omega) (by rw [hrot_len]; omega)
          have hts := htake_sum k.1 (j.1 - k.1) (Nat.le_of_lt hk_lt) (by omega)
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
            show k.1 + (j.1 - k.1) = j.1 by omega] at hts
          simp only [S] at hts ⊢; omega
      · exact le_of_lt (hlt_left j (Nat.lt_of_not_le hjk))
    · rintro ⟨hle, hlt⟩
      refine ⟨fun hemp ↦ by
          have := congrArg List.length hemp; rw [hrot_len, List.length_nil] at this; omega,
        by have hsplit : c.sum = (c.take k.1).sum + (c.drop k.1).sum := by
             rw [← List.sum_append, List.take_append_drop]
           rw [List.sum_append, hrot_len]; omega,
        fun m hm1 hmlt ↦ ?_⟩
      rw [hrot_len] at hmlt
      have hts := htake_sum k.1 m (Nat.le_of_lt hk_lt) (by omega)
      split_ifs at hts with hmk
      · by_cases hlt_sum : k.1 + m < c.length
        · have hbound := hle ⟨k.1 + m, hlt_sum⟩; simp only [S] at hbound hts; omega
        · have hk_pos : 0 < k.1 := by omega
          have hbound := hlt ⟨0, List.length_pos_of_ne_nil hc_ne⟩ (Fin.mk_lt_mk.mpr hk_pos)
          rw [show k.1 + m = c.length by omega, hS_len] at hts
          simp only [S, List.take_zero, List.sum_nil, CharP.cast_eq_zero, sub_self] at hbound hts
          omega
      · have hbound := hlt ⟨m - (c.length - k.1), by omega⟩ (by dsimp only; omega)
        rw [hS_len] at hts; simp only [S] at hbound hts; omega
  refine ⟨k0, (hisLuk k0).mpr ⟨hk0_le, hk0_lt⟩, fun k hk ↦ ?_⟩
  rcases (hisLuk k).mp hk with ⟨hle, hlt⟩
  ext; by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt_k | hgt_k
  · exact absurd (hle k0) (not_le_of_gt (hk0_lt k hlt_k))
  · exact absurd (hk0_le k) (not_le_of_gt (hlt k0 hgt_k))

private theorem sum_map_eq_sum_count {S : Finset ℕ} (l : List ℕ) (hl : ∀ x ∈ l, x ∈ S)
    (f : ℕ → ℕ) : (l.map f).sum = ∑ i ∈ S, l.count i * f i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a ∈ S := hl a List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ih (fun x hx ↦ hl x (List.mem_cons_of_mem a hx))]
    have hsum_s : ∑ i ∈ S, (a :: l).count i * f i =
        (a :: l).count a * f a + ∑ i ∈ S.erase a, (a :: l).count i * f i :=
      (Finset.add_sum_erase S (fun i ↦ (a :: l).count i * f i) ha).symm
    have hr : ∑ i ∈ S.erase a, (a :: l).count i * f i = ∑ i ∈ S.erase a, l.count i * f i :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [List.count_cons, beq_false_of_ne (Finset.mem_erase.mp hi).1.symm]; simp
    rw [hsum_s, hr, List.count_cons_self, ← Finset.add_sum_erase S (fun i ↦ l.count i * f i) ha]
    ring

private theorem sum_eq_sum_count {S : Finset ℕ} (l : List ℕ) (hl : ∀ x ∈ l, x ∈ S) :
    l.sum = ∑ i ∈ S, i * l.count i := by
  simpa [mul_comm] using sum_map_eq_sum_count l hl id

private theorem length_eq_sum_count {S : Finset ℕ} (l : List ℕ) (hl : ∀ x ∈ l, x ∈ S) :
    l.length = ∑ i ∈ S, l.count i := by
  simpa using sum_map_eq_sum_count l hl (fun _ ↦ 1)

private theorem card_list_with_counts (S : Finset ℕ) :
    ∀ (n : ℕ) (m : ℕ → ℕ), (∀ i ∉ S, m i = 0) → ∑ i ∈ S, m i = n →
      Nat.card {l : List ℕ // ∀ i, l.count i = m i} * (∏ i ∈ S, (m i).factorial) =
        n.factorial := by
  intro n; induction n with
  | zero =>
    intro m hm hn
    have hm0 : ∀ i, m i = 0 := fun i ↦
      if hi : i ∈ S then Finset.sum_eq_zero_iff.mp hn i hi else hm i hi
    have : Unique {l : List ℕ // ∀ i, l.count i = m i} :=
      { default := ⟨[], fun i ↦ by simp [hm0 i]⟩
        uniq := fun ⟨l, hl⟩ ↦ by
          ext1; cases l with
          | nil => rfl
          | cons a l => have := hl a; rw [List.count_cons_self, hm0 a] at this; omega }
    rw [Nat.card_unique, Finset.prod_eq_one fun i _ ↦ by simp [hm0 i]]; simp
  | succ n ih =>
    intro m hm hn
    let A := {a : S // 0 < m a.1}
    let Fiber := fun a : A ↦
      {l' : List ℕ // ∀ i, l'.count i = Function.update m a.1.1 (m a.1.1 - 1) i}
    have heq : {l : List ℕ // ∀ i, l.count i = m i} ≃ Σ a : A, Fiber a :=
      { toFun := fun ⟨l, hl⟩ ↦ match l, hl with
          | [], hl => by
            have h0 : ∑ i ∈ S, m i = 0 := Finset.sum_eq_zero fun i _ ↦ (hl i).symm; omega
          | a :: l', hl =>
            have ha_pos : 0 < m a := by rw [← hl a, List.count_cons_self]; omega
            have haS : a ∈ S := by by_contra hnot; have := hm a hnot; omega
            ⟨⟨⟨a, haS⟩, ha_pos⟩, ⟨l', fun i ↦ by
              by_cases hia : i = a
              · subst hia; have hcnt := hl i; rw [List.count_cons_self] at hcnt
                simp only [Function.update_self]; omega
              · have hcnt := hl i
                simp only [List.count_cons, beq_false_of_ne (Ne.symm hia)] at hcnt
                simpa [Function.update_of_ne hia] using hcnt⟩⟩
        invFun := fun ⟨⟨⟨a, _⟩, ha_pos⟩, ⟨l', hl'⟩⟩ ↦ ⟨a :: l', fun i ↦ by
          by_cases hia : i = a
          · subst hia; have hcnt := hl' i; rw [Function.update_self] at hcnt
            rw [List.count_cons_self, hcnt]; exact Nat.sub_add_cancel ha_pos
          · have hcnt := hl' i; rw [Function.update_of_ne hia] at hcnt
            rw [List.count_cons, beq_false_of_ne (Ne.symm hia)]; simp [hcnt]⟩
        left_inv := fun ⟨l, hl⟩ ↦ by cases l with
          | nil =>
            have h0 : ∑ i ∈ S, m i = 0 := Finset.sum_eq_zero fun i _ ↦ (hl i).symm; omega
          | cons _ _ => rfl
        right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    have hfin_fib : ∀ a : A, Finite (Fiber a) := fun a ↦ by
      let m' := Function.update m a.1.1 (m a.1.1 - 1)
      have hlen_bound : ∀ l' : Fiber a, l'.1.length = n := fun l' ↦ by
        have hl'_mem : ∀ x ∈ l'.1, x ∈ S := fun x hx ↦ by
          by_contra hnot; have hcnt : 0 < l'.1.count x := List.count_pos_iff.mpr hx
          rw [l'.2 x, Function.update_of_ne (fun h ↦ by rw [h] at hnot; exact hnot a.1.2),
            hm x hnot] at hcnt; omega
        rw [length_eq_sum_count _ hl'_mem, Finset.sum_congr rfl fun i _ ↦ l'.2 i,
          ← Finset.add_sum_erase S m' a.1.2]
        rw [← Finset.add_sum_erase S m a.1.2] at hn
        have hrest : ∑ i ∈ S.erase a.1.1, m' i = ∑ i ∈ S.erase a.1.1, m i :=
          Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
        have hma : m' a.1.1 = m a.1.1 - 1 := Function.update_self _ _ _; have := a.2; omega
      exact Finite.of_injective (fun l' : Fiber a ↦ (fun j : Fin n ↦
          ⟨l'.1[j.1]'(by rw [hlen_bound l']; exact j.2), by
            by_contra hnot
            have hcnt : 0 < l'.1.count (l'.1[j.1]'(by rw [hlen_bound l']; exact j.2)) :=
              List.count_pos_iff.mpr (List.getElem_mem _)
            rw [l'.2 _, Function.update_of_ne (fun h ↦ by rw [h] at hnot; exact hnot a.1.2),
              hm _ hnot] at hcnt; omega⟩ : Fin n → ↥S)) fun x y hxy ↦ Subtype.ext <|
        List.ext_getElem ((hlen_bound x).trans (hlen_bound y).symm) fun j h1 _ ↦
          congrArg Subtype.val (congrFun hxy ⟨j, by rw [← hlen_bound x]; exact h1⟩)
    have hcard_sigma : Nat.card (Σ a : A, Fiber a) = ∑ a : A, Nat.card (Fiber a) := by
      let instF : ∀ a : A, Fintype (Fiber a) := fun a ↦ Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, @Fintype.card_sigma A Fiber inferInstance instF]
      exact Finset.sum_congr rfl fun a _ ↦ (Nat.card_eq_fintype_card).symm
    rw [Nat.card_congr heq, hcard_sigma, Finset.sum_mul]
    have hterm : ∀ a : A,
        Nat.card (Fiber a) * (∏ i ∈ S, (m i).factorial) = m a.1.1 * n.factorial := fun a ↦ by
      let m' := Function.update m a.1.1 (m a.1.1 - 1)
      have hm' : ∀ i ∉ S, m' i = 0 := fun i hi ↦ by
        dsimp only [m']
        rw [Function.update_of_ne (fun h ↦ by rw [h] at hi; exact hi a.1.2), hm i hi]
      have hn' : ∑ i ∈ S, m' i = n := by
        rw [← Finset.add_sum_erase S m' a.1.2]; rw [← Finset.add_sum_erase S m a.1.2] at hn
        have hrest : ∑ i ∈ S.erase a.1.1, m' i = ∑ i ∈ S.erase a.1.1, m i :=
          Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
        have hma : m' a.1.1 = m a.1.1 - 1 := Function.update_self _ _ _; have := a.2; omega
      have hprod_rel : ∏ i ∈ S, (m i).factorial = m a.1.1 * ∏ i ∈ S, (m' i).factorial := by
        rw [← Finset.mul_prod_erase S (fun i ↦ (m i).factorial) a.1.2,
          ← Finset.mul_prod_erase S (fun i ↦ (m' i).factorial) a.1.2]
        have hrest : ∏ i ∈ S.erase a.1.1, (m' i).factorial =
            ∏ i ∈ S.erase a.1.1, (m i).factorial := Finset.prod_congr rfl fun i hi ↦ by
          rw [show m' i = m i from Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _]
        have hma : m' a.1.1 = m a.1.1 - 1 := Function.update_self _ _ _
        have hfact : (m a.1.1).factorial = m a.1.1 * (m a.1.1 - 1).factorial := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt a.2)
          rw [hk, Nat.factorial_succ]; simp
        rw [hrest, hma, hfact, mul_assoc]
      rw [hprod_rel, ← mul_assoc, mul_comm (Nat.card (Fiber a)) (m a.1.1), mul_assoc,
        ih m' hm' hn']
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a, ← Finset.sum_mul]
    have hsum_A : ∑ a : A, m a.1.1 = ∑ i ∈ S, m i := by
      rw [← Finset.sum_coe_sort S, show ∑ a : A, m a.1.1 = ∑ x : S with 0 < m x.1, m x.1 from
        Finset.sum_bij (fun a _ ↦ a.1) (fun a _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, a.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
          fun _ _ ↦ rfl]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hx
        exact hx
    rw [hsum_A, hn, Nat.factorial_succ]

private theorem tprod_factorial_eq_prod {m : ℕ → ℕ} {S : Finset ℕ}
    (hm : ∀ i ∉ S, m i = 0) :
    (∏' i : ℕ, ((m i).factorial : ℝ)) = ∏ i ∈ S, ((m i).factorial : ℝ) :=
  tprod_eq_prod fun i hi ↦ by rw [hm i hi, Nat.factorial_zero, Nat.cast_one]

private theorem list_count_prop {m : ℕ → ℕ} {S : Finset ℕ} (hm : ∀ i ∉ S, m i = 0)
    {n w : ℕ} (hsum : ∑ i ∈ S, m i = n) (hw : ∑ i ∈ S, i * m i = w)
    (l : {l : List ℕ // ∀ i, l.count i = m i}) : l.1.length = n ∧ l.1.sum = w := by
  have hmem : ∀ x ∈ l.1, x ∈ S := fun x hx ↦ by
    by_contra hnot; have hpos : 0 < l.1.count x := List.count_pos_iff.mpr hx
    rw [l.2 x, hm x hnot] at hpos; omega
  exact ⟨by rw [length_eq_sum_count _ hmem, ← hsum]
            exact Finset.sum_congr rfl fun i _ ↦ l.2 i,
    by rw [sum_eq_sum_count _ hmem, ← hw]; exact Finset.sum_congr rfl fun i _ ↦ by rw [l.2 i]⟩

private noncomputable def seqToTree {r p : ℕ} {mMinus mPlus : ℕ → ℕ}
    (S₁ S₂ : Finset ℕ) (hm₁ : ∀ i ∉ S₁, mMinus i = 0)
    (hm₂ : ∀ i ∉ S₂, mPlus i = 0)
    (hsum₁ : ∑ i ∈ S₁, mMinus i = r + 1) (hsum₂ : ∑ i ∈ S₂, mPlus i = p)
    (hw₁ : ∑ i ∈ S₁, i * mMinus i = p) (hw₂ : ∑ i ∈ S₂, i * mPlus i = r)
    (l₁ : {l : List ℕ // ∀ i, l.count i = mMinus i})
    (l₂ : {l : List ℕ // ∀ i, l.count i = mPlus i}) :
    Fin (r + 1) × {t : OrderedTree Unit // (∀ i, evenHeightChildCount i t = mMinus i) ∧
      (∀ i, oddHeightChildCount i t = mPlus i)} :=
  let hl₁ := list_count_prop hm₁ hsum₁ hw₁ l₁
  let hl₂ := list_count_prop hm₂ hsum₂ hw₂ l₂
  let h12 : l₁.1.sum = l₂.1.length := hl₁.2.trans hl₂.1.symm
  have hbs_ne : blockSums l₁.1 l₂.1 ≠ [] := fun h ↦ by
    have := length_blockSums l₁.1 l₂.1; rw [h, List.length_nil, hl₁.1] at this; omega
  have hbs_sum : (blockSums l₁.1 l₂.1).sum + 1 = (blockSums l₁.1 l₂.1).length := by
    rw [sum_blockSums_eq l₁.1 l₂.1 h12, length_blockSums, hl₁.1, hl₂.2]
  let ex := cycle_lemma_exists_unique hbs_ne hbs_sum; let k := Classical.choose ex
  have hk_lt : k.1 < r + 1 :=
    Nat.lt_of_lt_of_eq k.2 ((length_blockSums l₁.1 l₂.1).trans hl₁.1)
  let sh := shiftIter k.1 (l₁.1, l₂.1)
  have hsh_luk : IsLukasiewicz (blockSums sh.1 sh.2) := by
    rw [blockSums_shiftIter k.1 (by rw [hl₁.1]; exact le_of_lt hk_lt) h12]
    exact (Classical.choose_spec ex).1
  have hinv := shiftIter_inv k.1 h12
  let hdec_ex := decodeOpt_eq_some_nil (by rw [hinv.2.2.1, hinv.2.1, h12])
    (by rw [hinv.2.2.2.1, hinv.1, hl₂.2, hl₁.1]) hsh_luk
  let t := Classical.choose hdec_ex; have htsound := decodeOpt_sound (Classical.choose_spec hdec_ex)
  ⟨⟨k.1, hk_lt⟩, ⟨t, ⟨fun i ↦ by
      rw [← (dfsDegrees_count t i).1, show dfsEvenDegrees t = sh.1 by
        simpa using htsound.1.symm, hinv.2.2.2.2.1 i, l₁.2 i],
    fun i ↦ by
      rw [← (dfsDegrees_count t i).2, show dfsOddDegrees t = sh.2 by
        simpa using htsound.2.symm, hinv.2.2.2.2.2 i, l₂.2 i]⟩⟩⟩

private noncomputable def canonTreeEquiv {r p : ℕ} {mMinus mPlus : ℕ → ℕ}
    (S₁ S₂ : Finset ℕ) (hm₁ : ∀ i ∉ S₁, mMinus i = 0)
    (hm₂ : ∀ i ∉ S₂, mPlus i = 0)
    (hsum₁ : ∑ i ∈ S₁, mMinus i = r + 1) (hsum₂ : ∑ i ∈ S₂, mPlus i = p)
    (hw₁ : ∑ i ∈ S₁, i * mMinus i = p) (hw₂ : ∑ i ∈ S₂, i * mPlus i = r) :
    {l : List ℕ // ∀ i, l.count i = mMinus i} ×
        {l : List ℕ // ∀ i, l.count i = mPlus i} ≃
      Fin (r + 1) × {t : OrderedTree Unit // (∀ i, evenHeightChildCount i t = mMinus i) ∧
        (∀ i, oddHeightChildCount i t = mPlus i)} :=
  { toFun := fun ⟨l₁, l₂⟩ ↦
      seqToTree S₁ S₂ hm₁ hm₂ hsum₁ hsum₂ hw₁ hw₂ l₁ l₂
    invFun := fun ⟨k, t⟩ ↦
      have h12 : (dfsEvenDegrees t.1).sum = (dfsOddDegrees t.1).length := (sum_dfsDegrees t.1).1
      let sh := shiftIter (r + 1 - k.1) (dfsEvenDegrees t.1, dfsOddDegrees t.1)
      have hinv := shiftIter_inv (r + 1 - k.1) h12
      ⟨⟨sh.1, fun i ↦ by rw [hinv.2.2.2.2.1 i, (dfsDegrees_count t.1 i).1, t.2.1 i]⟩,
       ⟨sh.2, fun i ↦ by rw [hinv.2.2.2.2.2 i, (dfsDegrees_count t.1 i).2, t.2.2 i]⟩⟩
    left_inv := fun ⟨l₁, l₂⟩ ↦ by
      dsimp only [seqToTree]
      have hl₁ := list_count_prop hm₁ hsum₁ hw₁ l₁
      have hl₂ := list_count_prop hm₂ hsum₂ hw₂ l₂
      have h12 : l₁.1.sum = l₂.1.length := hl₁.2.trans hl₂.1.symm
      set ex := cycle_lemma_exists_unique (c := blockSums l₁.1 l₂.1)
        (fun h ↦ by
          have := length_blockSums l₁.1 l₂.1; rw [h, List.length_nil, hl₁.1] at this; omega)
        (by rw [sum_blockSums_eq l₁.1 l₂.1 h12, length_blockSums, hl₁.1, hl₂.2])
      set k := Classical.choose ex
      have hk_lt : k.1 < r + 1 :=
        Nat.lt_of_lt_of_eq k.2 ((length_blockSums l₁.1 l₂.1).trans hl₁.1)
      have hinv := shiftIter_inv k.1 h12
      have hsh_luk : IsLukasiewicz (blockSums (shiftIter k.1 (l₁.1, l₂.1)).1
          (shiftIter k.1 (l₁.1, l₂.1)).2) := by
        rw [blockSums_shiftIter k.1 (by rw [hl₁.1]; exact le_of_lt hk_lt) h12]
        exact (Classical.choose_spec ex).1
      set hdec_ex := decodeOpt_eq_some_nil (by rw [hinv.2.2.1, hinv.2.1, h12])
        (by rw [hinv.2.2.2.1, hinv.1, hl₂.2, hl₁.1]) hsh_luk
      set t := Classical.choose hdec_ex
      have htsound := decodeOpt_sound (Classical.choose_spec hdec_ex)
      have hshift_back :
          shiftIter (r + 1 - k.1) (dfsEvenDegrees t, dfsOddDegrees t) = (l₁.1, l₂.1) := by
        rw [show dfsEvenDegrees t = (shiftIter k.1 (l₁.1, l₂.1)).1 by
            simpa using htsound.1.symm,
          show dfsOddDegrees t = (shiftIter k.1 (l₁.1, l₂.1)).2 by simpa using htsound.2.symm,
          ← shiftIter_add, show r + 1 - k.1 + k.1 = l₁.1.length by rw [hl₁.1]; omega,
          shiftIter_length_eq h12]
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hshift_back))
        (Subtype.ext (congrArg Prod.snd hshift_back))
    right_inv := fun ⟨k, t⟩ ↦ by
      dsimp only [seqToTree]
      have htp_ev : (dfsEvenDegrees t.1).length = r + 1 := by
        have hev : ∀ x ∈ dfsEvenDegrees t.1, x ∈ S₁ := fun x hx ↦ by
          by_contra hnot; have hpos : 0 < (dfsEvenDegrees t.1).count x := List.count_pos_iff.mpr hx
          rw [(dfsDegrees_count t.1 x).1, t.2.1 x, hm₁ x hnot] at hpos; omega
        rw [length_eq_sum_count _ hev, ← hsum₁]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [(dfsDegrees_count t.1 i).1, t.2.1 i]
      have h12 : (dfsEvenDegrees t.1).sum = (dfsOddDegrees t.1).length := (sum_dfsDegrees t.1).1
      set sh := shiftIter (r + 1 - k.1) (dfsEvenDegrees t.1, dfsOddDegrees t.1)
      have hinv := shiftIter_inv (r + 1 - k.1) h12
      have hsh_sum : sh.1.sum = sh.2.length := by rw [hinv.2.2.1, hinv.2.1, h12]
      have hbs_ne : blockSums sh.1 sh.2 ≠ [] := fun h ↦ by
        have := length_blockSums sh.1 sh.2; rw [h, List.length_nil, hinv.1, htp_ev] at this; omega
      have hbs_sum : (blockSums sh.1 sh.2).sum + 1 = (blockSums sh.1 sh.2).length := by
        rw [sum_blockSums_eq sh.1 sh.2 hsh_sum, length_blockSums, hinv.1, hinv.2.2.2.1]
        exact (sum_dfsDegrees t.1).2
      set ex := cycle_lemma_exists_unique hbs_ne hbs_sum
      let k_idx : Fin (blockSums sh.1 sh.2).length :=
        ⟨k.1, by rw [length_blockSums, hinv.1, htp_ev]; exact k.2⟩
      have hk_shift : shiftIter k.1 sh = (dfsEvenDegrees t.1, dfsOddDegrees t.1) := by
        dsimp only [sh]; rw [← shiftIter_add,
          show k.1 + (r + 1 - k.1) = (dfsEvenDegrees t.1).length by rw [htp_ev]; omega,
          shiftIter_length_eq h12]
      have hk_luk : IsLukasiewicz ((blockSums sh.1 sh.2).drop k_idx.1 ++
          (blockSums sh.1 sh.2).take k_idx.1) := by
        dsimp only [k_idx]
        rw [← blockSums_shiftIter k.1 (by rw [hinv.1, htp_ev]; exact le_of_lt k.2) hsh_sum,
          hk_shift]; exact isLukasiewicz_dfs t.1
      have hk_val : (Classical.choose ex).1 = k.1 :=
        (congrArg Fin.val ((Classical.choose_spec ex).2 k_idx hk_luk)).symm
      have hsh_eq : shiftIter (Classical.choose ex).1 sh =
          (dfsEvenDegrees t.1, dfsOddDegrees t.1) := by rw [hk_val, hk_shift]
      let hdec_ex := decodeOpt_eq_some_nil
        (by rw [(shiftIter_inv (Classical.choose ex).1 hsh_sum).2.2.1,
          (shiftIter_inv (Classical.choose ex).1 hsh_sum).2.1, hsh_sum])
        (by rw [(shiftIter_inv (Classical.choose ex).1 hsh_sum).2.2.2.1,
          (shiftIter_inv (Classical.choose ex).1 hsh_sum).1, hinv.2.2.2.1, hinv.1,
          (sum_dfsDegrees t.1).2])
        (by rw [blockSums_shiftIter (Classical.choose ex).1
          (by rw [hinv.1, htp_ev]; exact Nat.le_of_lt (Nat.lt_of_lt_of_eq (Classical.choose ex).2
            ((length_blockSums sh.1 sh.2).trans (hinv.1.trans htp_ev)))) hsh_sum]
            exact (Classical.choose_spec ex).1)
      have hdec' : decodeOpt (dfsEvenDegrees t.1) (dfsOddDegrees t.1) =
          some (Classical.choose hdec_ex, [], []) := by
        have hdec := Classical.choose_spec hdec_ex
        convert hdec using 2
        · exact (congrArg Prod.fst hsh_eq).symm
        · exact (congrArg Prod.snd hsh_eq).symm
      have hdfs := decodeOpt_dfs t.1 [] []; simp only [List.append_nil] at hdfs
      rw [hdec'] at hdfs
      exact Prod.ext (Fin.ext hk_val) (Subtype.ext (Prod.mk.inj (Option.some.inj hdfs)).1) }

/-- Bipartite parity plane tree counting lemma (`\label{lemmaCounting}`, `\eqref{CountFormulaN}`):
the number of plane trees (`OrderedTree Unit`) having `mMinus i` even-height vertices with `i`
children and `mPlus i` odd-height vertices with `i` children equals
`p! * r! / (∏' i, mMinus i ! * ∏' i, mPlus i !)`. -/
theorem lemmaCounting {r p : ℕ} {mMinus mPlus : ℕ → ℕ}
    (hmMinusFin : mMinus.support.Finite) (hmPlusFin : mPlus.support.Finite)
    (hr : r + 1 = ∑' i, mMinus i) (hr' : ∑' i, mMinus i = 1 + ∑' i, i * mPlus i)
    (hp : p = ∑' i, mPlus i) (hp' : ∑' i, mPlus i = ∑' i, i * mMinus i) :
    (Nat.card {t : OrderedTree Unit // (∀ i, evenHeightChildCount i t = mMinus i) ∧
        (∀ i, oddHeightChildCount i t = mPlus i)} : ℝ) =
      ((p.factorial * r.factorial : ℕ) : ℝ) / ((∏' i : ℕ, ((mMinus i).factorial : ℝ)) *
        (∏' i : ℕ, ((mPlus i).factorial : ℝ))) := by
  let S₁ := hmMinusFin.toFinset; let S₂ := hmPlusFin.toFinset
  have hm₁ : ∀ i ∉ S₁, mMinus i = 0 := fun i hi ↦ by
    simpa [S₁, Function.mem_support] using hi
  have hm₂ : ∀ i ∉ S₂, mPlus i = 0 := fun i hi ↦ by
    simpa [S₂, Function.mem_support] using hi
  have hsum₁ : ∑ i ∈ S₁, mMinus i = r + 1 := by
    rw [hr, tsum_eq_sum (s := S₁) fun i hi ↦ hm₁ i hi]
  have hsum₂ : ∑ i ∈ S₂, mPlus i = p := by
    rw [hp, tsum_eq_sum (s := S₂) fun i hi ↦ hm₂ i hi]
  have hw₁ : ∑ i ∈ S₁, i * mMinus i = p := by
    rw [hp, hp', tsum_eq_sum (s := S₁) (f := fun i ↦ i * mMinus i)
      fun i hi ↦ by simp [hm₁ i hi]]
  have hw₂ : ∑ i ∈ S₂, i * mPlus i = r := by
    have h := hr'
    rw [← hr, tsum_eq_sum (s := S₂) (f := fun i ↦ i * mPlus i)
      fun i hi ↦ by simp [hm₂ i hi]] at h; omega
  have hcard_eq : Nat.card {l : List ℕ // ∀ i, l.count i = mMinus i} *
      Nat.card {l : List ℕ // ∀ i, l.count i = mPlus i} =
      (r + 1) * Nat.card {t : OrderedTree Unit // (∀ i, evenHeightChildCount i t = mMinus i) ∧
        (∀ i, oddHeightChildCount i t = mPlus i)} := by
    rw [← Nat.card_prod,
      Nat.card_congr (canonTreeEquiv S₁ S₂ hm₁ hm₂ hsum₁ hsum₂ hw₁ hw₂),
      Nat.card_prod, Nat.card_fin]
  have hmul : Nat.card {t : OrderedTree Unit // (∀ i, evenHeightChildCount i t = mMinus i) ∧
        (∀ i, oddHeightChildCount i t = mPlus i)} *
      ((∏ i ∈ S₁, (mMinus i).factorial) * (∏ i ∈ S₂, (mPlus i).factorial)) =
      p.factorial * r.factorial := by
    have h1 : (r + 1) * (Nat.card {t : OrderedTree Unit //
          (∀ i, evenHeightChildCount i t = mMinus i) ∧
            (∀ i, oddHeightChildCount i t = mPlus i)} *
        ((∏ i ∈ S₁, (mMinus i).factorial) * (∏ i ∈ S₂, (mPlus i).factorial))) =
        (r + 1) * (p.factorial * r.factorial) := by
      calc _ = ((r + 1) * Nat.card {t : OrderedTree Unit //
            (∀ i, evenHeightChildCount i t = mMinus i) ∧
              (∀ i, oddHeightChildCount i t = mPlus i)}) *
          ((∏ i ∈ S₁, (mMinus i).factorial) *
            (∏ i ∈ S₂, (mPlus i).factorial)) := by ring
        _ = (Nat.card {l : List ℕ // ∀ i, l.count i = mMinus i} *
              (∏ i ∈ S₁, (mMinus i).factorial)) *
            (Nat.card {l : List ℕ // ∀ i, l.count i = mPlus i} *
              (∏ i ∈ S₂, (mPlus i).factorial)) := by rw [← hcard_eq]; ring
        _ = (r + 1).factorial * p.factorial := by
          rw [card_list_with_counts S₁ (r + 1) mMinus hm₁ hsum₁,
            card_list_with_counts S₂ p mPlus hm₂ hsum₂]
        _ = (r + 1) * (p.factorial * r.factorial) := by rw [Nat.factorial_succ]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r) h1
  rw [tprod_factorial_eq_prod hm₁, tprod_factorial_eq_prod hm₂]
  have hpos : (∏ i ∈ S₁, ((mMinus i).factorial : ℝ)) *
      (∏ i ∈ S₂, ((mPlus i).factorial : ℝ)) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr
      (Nat.factorial_ne_zero _))
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [eq_div_iff hpos]; have hreal := congrArg (Nat.cast : ℕ → ℝ) hmul
  push_cast at hreal ⊢; exact hreal

/-! ### 3. Excursion forest decomposition -/

mutual
  /-- List of positive tree excursions $\tau_i^{m, +}$ obtained by disconnecting edges from
  label `(m : ℤ) - 1` to `(m : ℤ)` in `t`, truncating at `(m : ℤ) - 1`, and shifting labels
  by `-((m : ℤ) - 1)`. -/
  def posExcursions (m : ℕ) : OrderedTree ℤ → List (OrderedTree ℤ)
    | .node l cs => posExcursionsList m l cs

  /-- Helper collecting `posExcursions` across a list of child subtrees of a node labelled
  `l`. -/
  def posExcursionsList (m : ℕ) (l : ℤ) : List (OrderedTree ℤ) → List (OrderedTree ℤ)
    | [] => []
    | c :: cs => (if l = (m : ℤ) - 1 ∧ c.label = (m : ℤ) then
        [shiftTree (-((m : ℤ) - 1)) (truncateTree ((m : ℤ) - 1) c)]
      else []) ++ posExcursions m c ++ posExcursionsList m l cs
end

private theorem posExcursionsList_eq_flatten (m : ℕ) (l : ℤ) (cs : List (OrderedTree ℤ)) :
    posExcursionsList m l cs = (cs.map fun c ↦
      (if l = (m : ℤ) - 1 ∧ c.label = (m : ℤ) then
        [shiftTree (-((m : ℤ) - 1)) (truncateTree ((m : ℤ) - 1) c)]
      else []) ++ posExcursions m c).flatten := by
  induction cs with | nil => simp [posExcursionsList] | cons c cs ih =>
    simp [posExcursionsList, ih, List.append_assoc]

@[simp, grind =]
theorem posExcursions_node (m : ℕ) (l : ℤ) (cs : List (OrderedTree ℤ)) :
    posExcursions m (.node l cs) = (cs.map fun c ↦
      (if l = (m : ℤ) - 1 ∧ c.label = (m : ℤ) then
        [shiftTree (-((m : ℤ) - 1)) (truncateTree ((m : ℤ) - 1) c)]
      else []) ++ posExcursions m c).flatten := by
  rw [posExcursions, posExcursionsList_eq_flatten]

mutual
  /-- List of negative tree excursions $\tau_j^{m, -}$ obtained by disconnecting edges from
  label `(m : ℤ)` to `(m : ℤ) - 1` in `t`, truncating at `(m : ℤ)`, and shifting labels by
  `-(m : ℤ)`. -/
  def negExcursions (m : ℕ) : OrderedTree ℤ → List (OrderedTree ℤ)
    | .node l cs => negExcursionsList m l cs

  /-- Helper collecting `negExcursions` across a list of child subtrees of a node labelled
  `l`. -/
  def negExcursionsList (m : ℕ) (l : ℤ) : List (OrderedTree ℤ) → List (OrderedTree ℤ)
    | [] => []
    | c :: cs => (if l = (m : ℤ) ∧ c.label = (m : ℤ) - 1 then
        [shiftTree (-(m : ℤ)) (truncateTree (m : ℤ) c)]
      else []) ++ negExcursions m c ++ negExcursionsList m l cs
end

private theorem negExcursionsList_eq_flatten (m : ℕ) (l : ℤ) (cs : List (OrderedTree ℤ)) :
    negExcursionsList m l cs = (cs.map fun c ↦
      (if l = (m : ℤ) ∧ c.label = (m : ℤ) - 1 then
        [shiftTree (-(m : ℤ)) (truncateTree (m : ℤ) c)]
      else []) ++ negExcursions m c).flatten := by
  induction cs with | nil => simp [negExcursionsList] | cons c cs ih =>
    simp [negExcursionsList, ih, List.append_assoc]

@[simp, grind =]
theorem negExcursions_node (m : ℕ) (l : ℤ) (cs : List (OrderedTree ℤ)) :
    negExcursions m (.node l cs) = (cs.map fun c ↦
      (if l = (m : ℤ) ∧ c.label = (m : ℤ) - 1 then
        [shiftTree (-(m : ℤ)) (truncateTree (m : ℤ) c)]
      else []) ++ negExcursions m c).flatten := by
  rw [negExcursions, negExcursionsList_eq_flatten]

private theorem leavesAtLabel_truncateTree (l₀ : ℤ) (t : OrderedTree ℤ) :
    LeavesAtLabel l₀ (truncateTree l₀ t) := by
  induction t using OrderedTree.ind with | node x cs ih =>
    rw [truncateTree_node]; split_ifs with hxl
    · simp [leavesAtLabel_node_iff]
    · simp only [leavesAtLabel_node_iff, List.mem_map]
      exact ⟨fun h ↦ absurd h hxl, fun _ ⟨c, hc, hce⟩ ↦ hce ▸ ih c hc⟩

private theorem allLabels_shiftTree {P Q : ℤ → Prop} (d : ℤ) (t : OrderedTree ℤ)
    (hPQ : ∀ x, P x → Q (x + d)) (ht : AllLabels P t) : AllLabels Q (shiftTree d t) := by
  induction t using OrderedTree.ind with | node x cs ih =>
    rw [allLabels_node_iff] at ht; simp only [shiftTree_node, allLabels_node_iff, List.mem_map]
    exact ⟨hPQ x ht.1, fun _ ⟨c, hc, hce⟩ ↦ hce ▸ ih c hc (ht.2 c hc)⟩

private theorem leavesAtLabel_shiftTree (l₀ d : ℤ) (t : OrderedTree ℤ)
    (ht : LeavesAtLabel l₀ t) : LeavesAtLabel (l₀ + d) (shiftTree d t) := by
  induction t using OrderedTree.ind with | node x cs ih =>
    rw [leavesAtLabel_node_iff] at ht
    simp only [shiftTree_node, leavesAtLabel_node_iff, List.mem_map, List.map_eq_nil_iff]
    exact ⟨fun h ↦ ht.1 (by omega), fun _ ⟨c, hc, hce⟩ ↦ hce ▸ ih c hc (ht.2 c hc)⟩

private theorem allLabels_ge_truncateTree (b : ℤ) {t : OrderedTree ℤ}
    (ht : IsWellIncrement t) (hb : b ≤ t.label) : AllLabels (b ≤ ·) (truncateTree b t) := by
  induction t using OrderedTree.ind with | node x cs ih =>
    rw [isWellIncrement_node_iff] at ht; rw [OrderedTree.label_node] at hb; rw [truncateTree_node]
    split_ifs with hxb
    · simp [allLabels_node_iff, hxb]
    · simp only [allLabels_node_iff, List.mem_map]; refine ⟨hb, fun _ ⟨c, hc, hce⟩ ↦ ?_⟩
      obtain ⟨hinc, hcw⟩ := ht c hc
      exact hce ▸ ih c hc hcw (by rcases hinc with h1 | h2 | h3 <;> omega)

private theorem allLabels_le_truncateTree (b : ℤ) {t : OrderedTree ℤ}
    (ht : IsWellIncrement t) (hb : t.label ≤ b) : AllLabels (· ≤ b) (truncateTree b t) := by
  induction t using OrderedTree.ind with | node x cs ih =>
    rw [isWellIncrement_node_iff] at ht; rw [OrderedTree.label_node] at hb; rw [truncateTree_node]
    split_ifs with hxb
    · simp [allLabels_node_iff, hxb]
    · simp only [allLabels_node_iff, List.mem_map]; refine ⟨hb, fun _ ⟨c, hc, hce⟩ ↦ ?_⟩
      obtain ⟨hinc, hcw⟩ := ht c hc
      exact hce ▸ ih c hc hcw (by rcases hinc with h1 | h2 | h3 <;> omega)

private theorem isPosExcursion_of_mem_posExcursions_aux (m : ℕ) {t : OrderedTree ℤ}
    (ht : IsWellIncrement t) : ∀ τ ∈ posExcursions m t, IsPosExcursion τ := by
  induction t using OrderedTree.ind with | node l cs ih =>
    rw [isWellIncrement_node_iff] at ht; rw [posExcursions_node]
    intro τ hτ; simp only [List.mem_flatten, List.mem_map] at hτ
    rcases hτ with ⟨_, ⟨c, hc, rfl⟩, hτsub⟩; obtain ⟨_, hcw⟩ := ht c hc
    rcases List.mem_append.mp hτsub with hτhead | hτtail
    · split_ifs at hτhead with hedge
      · simp only [List.mem_singleton] at hτhead; subst hτhead
        rw [isPosExcursion_def, isWellLabelled_iff]
        refine ⟨⟨by simp [hedge.2],
            isWellIncrement_shiftTree _ (isWellIncrement_truncateTree _ hcw)⟩,
          allLabels_shiftTree _ _ (fun x hx ↦ by omega)
            (allLabels_ge_truncateTree ((m : ℤ) - 1) hcw (by rw [hedge.2]; omega)), ?_⟩
        simpa using leavesAtLabel_shiftTree ((m : ℤ) - 1) (-((m : ℤ) - 1))
          (truncateTree ((m : ℤ) - 1) c) (leavesAtLabel_truncateTree ((m : ℤ) - 1) c)
      · simp at hτhead
    · exact ih c hc hcw τ hτtail

private theorem isNegExcursion_of_mem_negExcursions_aux (m : ℕ) {t : OrderedTree ℤ}
    (ht : IsWellIncrement t) : ∀ τ ∈ negExcursions m t, IsNegExcursion τ := by
  induction t using OrderedTree.ind with | node l cs ih =>
    rw [isWellIncrement_node_iff] at ht; rw [negExcursions_node]
    intro τ hτ; simp only [List.mem_flatten, List.mem_map] at hτ
    rcases hτ with ⟨_, ⟨c, hc, rfl⟩, hτsub⟩; obtain ⟨_, hcw⟩ := ht c hc
    rcases List.mem_append.mp hτsub with hτhead | hτtail
    · split_ifs at hτhead with hedge
      · simp only [List.mem_singleton] at hτhead; subst hτhead
        rw [isNegExcursion_def, isWellLabelled_iff]
        refine ⟨⟨by rw [shiftTree_label, truncateTree_label, hedge.2]; omega,
            isWellIncrement_shiftTree _ (isWellIncrement_truncateTree _ hcw)⟩,
          allLabels_shiftTree _ _ (fun x hx ↦ by omega)
            (allLabels_le_truncateTree (m : ℤ) hcw (by rw [hedge.2]; omega)), ?_⟩
        simpa using leavesAtLabel_shiftTree (m : ℤ) (-(m : ℤ))
          (truncateTree (m : ℤ) c) (leavesAtLabel_truncateTree (m : ℤ) c)
      · simp at hτhead
    · exact ih c hc hcw τ hτtail

/-- Every tree in `posExcursions m t` is a positive tree excursion (`IsPosExcursion`). -/
theorem isPosExcursion_of_mem_posExcursions {m : ℕ} (_hm : 1 ≤ m) {t : OrderedTree ℤ}
    (ht : IsWellLabelled 0 t) : ∀ τ ∈ posExcursions m t, IsPosExcursion τ :=
  isPosExcursion_of_mem_posExcursions_aux m ((isWellLabelled_iff 0 t).mp ht).2

/-- Every tree in `negExcursions m t` is a negative tree excursion (`IsNegExcursion`). -/
theorem isNegExcursion_of_mem_negExcursions {m : ℕ} (_hm : 1 ≤ m) {t : OrderedTree ℤ}
    (ht : IsWellLabelled 0 t) : ∀ τ ∈ negExcursions m t, IsNegExcursion τ :=
  isNegExcursion_of_mem_negExcursions_aux m ((isWellLabelled_iff 0 t).mp ht).2

private theorem list_sum_map_add {α : Type*} (L : List α) (f g : α → ℕ) :
    (L.map (fun x ↦ f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp | cons x L ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_countP_eq_sum_ite {α : Type*} (L : List α) (p : α → Prop)
    [DecidablePred p] :
    L.countP (fun x ↦ decide (p x)) = (L.map fun x ↦ if p x then 1 else 0).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
                   split_ifs <;> simp_all [Nat.add_comm]

/-- The number of positive tree excursions at level `m` equals `edgeCount ((m : ℤ) - 1) m t`. -/
theorem length_posExcursions (m : ℕ) (t : OrderedTree ℤ) :
    (posExcursions m t).length = edgeCount ((m : ℤ) - 1) (m : ℤ) t := by
  induction t using OrderedTree.ind with | node l cs ih =>
    rw [posExcursions_node, edgeCount_node, length_flatten, List.map_map, list_countP_eq_sum_ite]
    have hlen : (cs.map (List.length ∘ fun c ↦
        (if l = (m : ℤ) - 1 ∧ c.label = (m : ℤ) then
          [shiftTree (-((m : ℤ) - 1)) (truncateTree ((m : ℤ) - 1) c)]
        else []) ++ posExcursions m c)).sum =
        (cs.map fun c ↦ (if l = (m : ℤ) - 1 ∧ c.label = (m : ℤ) then 1 else 0) +
          edgeCount ((m : ℤ) - 1) (m : ℤ) c).sum := by
      congr 1; refine List.map_congr_left fun c hc ↦ ?_
      simp only [Function.comp_apply, List.length_append, ih c hc]; split_ifs <;> simp
    rw [hlen, list_sum_map_add]

/-- The number of negative tree excursions at level `m` equals `edgeCount m ((m : ℤ) - 1) t`. -/
theorem length_negExcursions (m : ℕ) (t : OrderedTree ℤ) :
    (negExcursions m t).length = edgeCount (m : ℤ) ((m : ℤ) - 1) t := by
  induction t using OrderedTree.ind with | node l cs ih =>
    rw [negExcursions_node, edgeCount_node, length_flatten, List.map_map, list_countP_eq_sum_ite]
    have hlen : (cs.map (List.length ∘ fun c ↦
        (if l = (m : ℤ) ∧ c.label = (m : ℤ) - 1 then
          [shiftTree (-(m : ℤ)) (truncateTree (m : ℤ) c)]
        else []) ++ negExcursions m c)).sum =
        (cs.map fun c ↦ (if l = (m : ℤ) ∧ c.label = (m : ℤ) - 1 then 1 else 0) +
          edgeCount (m : ℤ) ((m : ℤ) - 1) c).sum := by
      congr 1; refine List.map_congr_left fun c hc ↦ ?_
      simp only [Function.comp_apply, List.length_append, ih c hc]; split_ifs <;> simp
    rw [hlen, list_sum_map_add]

private theorem edgeCount_below_split (m : ℕ) {i j : ℤ}
    (hi : i ≤ (m : ℤ) - 1) (_hj : j ≤ (m : ℤ) - 1) {t : OrderedTree ℤ}
    (ht : IsWellIncrement t) :
    (t.label ≤ (m : ℤ) - 1 →
        edgeCount i j t = edgeCount i j (truncateTree (m : ℤ) t) +
          ((negExcursions m t).map (edgeCount (i - (m : ℤ)) (j - (m : ℤ)))).sum) ∧
      ((m : ℤ) ≤ t.label →
        edgeCount i j t =
          ((negExcursions m t).map (edgeCount (i - (m : ℤ)) (j - (m : ℤ)))).sum) := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [isWellIncrement_node_iff] at ht; rw [OrderedTree.label_node]
    have hflat :
        ((negExcursions m (.node l cs)).map (edgeCount (i - (m : ℤ)) (j - (m : ℤ)))).sum =
          (cs.map fun c ↦
            (if l = (m : ℤ) ∧ c.label = (m : ℤ) - 1 then
              edgeCount i j (truncateTree (m : ℤ) c) else 0) +
              ((negExcursions m c).map (edgeCount (i - (m : ℤ)) (j - (m : ℤ)))).sum).sum := by
      rw [negExcursions_node, List.map_flatten, sum_flatten, List.map_map, List.map_map]
      congr 1; refine List.map_congr_left fun c _ ↦ ?_
      simp only [Function.comp_apply, List.map_append, List.sum_append]; congr 1
      split_ifs with hedge <;> simp [sub_eq_add_neg]
    constructor
    · intro hl
      rw [truncateTree_node, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        edgeCount_node, edgeCount_node, hflat]
      have hcp : (cs.map (truncateTree (m : ℤ))).countP
            (fun c ↦ decide (l = i ∧ c.label = j)) =
          cs.countP (fun c ↦ decide (l = i ∧ c.label = j)) := by
        rw [List.countP_map]; congr 1; funext c; simp [Function.comp_apply, truncateTree_label]
      rw [hcp, add_assoc]; congr 1; rw [List.map_map, ← list_sum_map_add]
      congr 1; refine List.map_congr_left fun c hc ↦ ?_
      obtain ⟨hinc, hcw⟩ := ht c hc
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_add]
      by_cases hcm : c.label ≤ (m : ℤ) - 1
      · exact (ih c hc hcw).1 hcm
      · have hcm_eq : c.label = (m : ℤ) := by rcases hinc with h1 | h2 | h3 <;> omega
        have htrunc : truncateTree (m : ℤ) c = .node (m : ℤ) [] := by
          cases c with | node _ _ =>
            rw [OrderedTree.label_node] at hcm_eq; subst hcm_eq; simp [truncateTree_node]
        have hzero : edgeCount i j (truncateTree (m : ℤ) c) = 0 := by
          rw [htrunc, edgeCount_node]; simp [show (m : ℤ) ≠ i by omega]
        simp only [Function.comp_apply, hzero, zero_add]; exact (ih c hc hcw).2 (by omega)
    · intro hl; rw [edgeCount_node, hflat]
      have hcp0 : cs.countP (fun c ↦ decide (l = i ∧ c.label = j)) = 0 := by
        rw [List.countP_eq_zero]; intro c _; simp only [decide_eq_true_eq, not_and]; intro; omega
      rw [hcp0, zero_add]; congr 1; refine List.map_congr_left fun c hc ↦ ?_
      obtain ⟨hinc, hcw⟩ := ht c hc
      by_cases hcm : c.label ≤ (m : ℤ) - 1
      · have hlm : l = (m : ℤ) ∧ c.label = (m : ℤ) - 1 := by
          rcases hinc with h1 | h2 | h3 <;> constructor <;> omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlm h), (ih c hc hcw).1 hcm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_add]
        exact (ih c hc hcw).2 (by omega)

private theorem edgeCount_above_split (m : ℕ) {i j : ℤ}
    (hi : (m : ℤ) ≤ i) (_hj : (m : ℤ) ≤ j) {t : OrderedTree ℤ} (ht : IsWellIncrement t) :
    (t.label ≤ (m : ℤ) - 1 → edgeCount i j t = ((posExcursions m t).map
        (edgeCount (i - ((m : ℤ) - 1)) (j - ((m : ℤ) - 1)))).sum) ∧
      ((m : ℤ) ≤ t.label → edgeCount i j t = edgeCount i j (truncateTree ((m : ℤ) - 1) t) +
        ((posExcursions m t).map (edgeCount (i - ((m : ℤ) - 1)) (j - ((m : ℤ) - 1)))).sum) := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [isWellIncrement_node_iff] at ht; rw [OrderedTree.label_node]
    have hflat : ((posExcursions m (.node l cs)).map
          (edgeCount (i - ((m : ℤ) - 1)) (j - ((m : ℤ) - 1)))).sum =
        (cs.map fun c ↦ (if l = (m : ℤ) - 1 ∧ c.label = (m : ℤ) then
            edgeCount i j (truncateTree ((m : ℤ) - 1) c) else 0) + ((posExcursions m c).map
            (edgeCount (i - ((m : ℤ) - 1)) (j - ((m : ℤ) - 1)))).sum).sum := by
      rw [posExcursions_node, List.map_flatten, sum_flatten, List.map_map, List.map_map]
      congr 1; refine List.map_congr_left fun c _ ↦ ?_
      simp only [Function.comp_apply, List.map_append, List.sum_append]; congr 1
      split_ifs with hedge <;> simp [sub_eq_add_neg]
    constructor
    · intro hl; rw [edgeCount_node, hflat]
      have hcp0 : cs.countP (fun c ↦ decide (l = i ∧ c.label = j)) = 0 := by
        rw [List.countP_eq_zero]; intro c _; simp only [decide_eq_true_eq, not_and]; intro; omega
      rw [hcp0, zero_add]; congr 1; refine List.map_congr_left fun c hc ↦ ?_
      obtain ⟨hinc, hcw⟩ := ht c hc
      by_cases hcm : (m : ℤ) ≤ c.label
      · have hlm : l = (m : ℤ) - 1 ∧ c.label = (m : ℤ) := by
          rcases hinc with h1 | h2 | h3 <;> constructor <;> omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlm h), (ih c hc hcw).2 hcm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_add]
        exact (ih c hc hcw).1 (by omega)
    · intro hl
      rw [truncateTree_node, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        edgeCount_node, edgeCount_node, hflat]
      have hcp : (cs.map (truncateTree ((m : ℤ) - 1))).countP
            (fun c ↦ decide (l = i ∧ c.label = j)) =
          cs.countP (fun c ↦ decide (l = i ∧ c.label = j)) := by
        rw [List.countP_map]; congr 1; funext c; simp [Function.comp_apply, truncateTree_label]
      rw [hcp, add_assoc]; congr 1; rw [List.map_map, ← list_sum_map_add]
      congr 1; refine List.map_congr_left fun c hc ↦ ?_
      obtain ⟨hinc, hcw⟩ := ht c hc
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_add]
      by_cases hcm : (m : ℤ) ≤ c.label
      · exact (ih c hc hcw).2 hcm
      · have hcm_eq : c.label = (m : ℤ) - 1 := by rcases hinc with h1 | h2 | h3 <;> omega
        have htrunc : truncateTree ((m : ℤ) - 1) c = .node ((m : ℤ) - 1) [] := by
          cases c with | node _ _ =>
            rw [OrderedTree.label_node] at hcm_eq; rw [hcm_eq]; simp [truncateTree_node]
        simp only [Function.comp_apply]
        rw [show edgeCount i j (truncateTree ((m : ℤ) - 1) c) = 0 by
            rw [htrunc, edgeCount_node]; simp [show (m : ℤ) - 1 ≠ i by omega], zero_add]
        exact (ih c hc hcw).1 (by omega)

/-- Edge-count decomposition below label `m` (`\eqref{FormulaBelowLabelm}`): for `1 ≤ m` and
`i, j ≤ m - 1`, `edgeCount i j t` splits as `edgeCount i j (truncateTree m t)` plus the
shifted edge counts across `negExcursions m t`. -/
theorem edgeCount_below_eq {m : ℕ} (_hm : 1 ≤ m) {i j : ℤ}
    (hi : i ≤ (m : ℤ) - 1) (hj : j ≤ (m : ℤ) - 1) {t : OrderedTree ℤ}
    (ht : IsWellLabelled 0 t) :
    edgeCount i j t = edgeCount i j (truncateTree (m : ℤ) t) +
      ((negExcursions m t).map (edgeCount (i - (m : ℤ)) (j - (m : ℤ)))).sum := by
  rw [isWellLabelled_iff] at ht; exact (edgeCount_below_split m hi hj ht.2).1 (by rw [ht.1]; omega)

/-- Edge-count decomposition above label `m` (`\eqref{FormulaAboveLabelm}`): for `1 ≤ m` and
`m ≤ i, j`, `edgeCount i j t` equals the sum of shifted edge counts across
`posExcursions m t`. -/
theorem edgeCount_above_eq {m : ℕ} (_hm : 1 ≤ m) {i j : ℤ}
    (hi : (m : ℤ) ≤ i) (hj : (m : ℤ) ≤ j) {t : OrderedTree ℤ}
    (ht : IsWellLabelled 0 t) :
    edgeCount i j t = ((posExcursions m t).map
      (edgeCount (i - ((m : ℤ) - 1)) (j - ((m : ℤ) - 1)))).sum := by
  rw [isWellLabelled_iff] at ht; exact (edgeCount_above_split m hi hj ht.2).1 (by rw [ht.1]; omega)

end Papers.arxiv_2611_12525
