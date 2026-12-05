/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2610_01912.OrderPreserving

import Papers.arxiv_2610_01912.General

/-!
# Deletion Incidence, Balanced Weighting of $D_r$, and Permutation Matchings for $\mathcal{O}_n$

Formalization of the remaining compiled results of Peter M. Higgins, *Balanced weightings and
permutation matchings applied to the monoid of order-preserving mappings*
(`main.tex`, lines 69–71 and 275–363), building on
`Papers.arxiv_2610_01912.General` and `Papers.arxiv_2610_01912.OrderPreserving`.

## Main declarations

* **Weakly increasing $k$-tuples $M_k$ and multiset identification**:
  `Semigroup.BalancedMatching.WeaklyIncTuple`,
  `Semigroup.BalancedMatching.instFintypeWeaklyIncTuple`,
  `Semigroup.BalancedMatching.instUniqueWeaklyIncTupleZero`,
  `Semigroup.BalancedMatching.weaklyIncTupleEquivSym`,
  `Semigroup.BalancedMatching.count_weaklyIncTupleEquivSym`,
  `Semigroup.BalancedMatching.card_weaklyIncTuple`,
  `Semigroup.BalancedMatching.card_weaklyIncTuple_zero`.
* **Shift encodings and interlacing**:
  `Semigroup.BalancedMatching.orderEmb_val_sub_le`,
  `Semigroup.BalancedMatching.orderEmb_val_ge_index`,
  `Semigroup.BalancedMatching.orderEmb_val_sub_lt`,
  `Semigroup.BalancedMatching.embShiftEquiv`,
  `Semigroup.BalancedMatching.cutPointShiftEquiv`,
  `Semigroup.BalancedMatching.subsetShiftEquiv`,
  `Semigroup.BalancedMatching.card_weaklyIncTuple_pred`,
  `Semigroup.BalancedMatching.card_weaklyIncTuple_self`,
  `Semigroup.BalancedMatching.IsInterlacing`,
  `Semigroup.BalancedMatching.lem_enc_transversal_iff_isInterlacing`.
* **Deletion incidence, multiset adjunction, and degree counts**:
  `Semigroup.BalancedMatching.deleteEntry`,
  `Semigroup.BalancedMatching.deletionIncidence`,
  `Semigroup.BalancedMatching.lem_del_interlacing`,
  `Semigroup.BalancedMatching.lem_del_sum_left`,
  `Semigroup.BalancedMatching.adjoinVal`,
  `Semigroup.BalancedMatching.lem_del_sum_right_general`,
  `Semigroup.BalancedMatching.lem_del_sum_right`,
  `Semigroup.BalancedMatching.mul_card_weaklyIncTuple_eq`.
* **Concrete $n = 3, r = 2$ matrix and `[Nontrivial]` shift witnesses**:
  `Semigroup.BalancedMatching.ex36S0`, `Semigroup.BalancedMatching.ex36S1`,
  `Semigroup.BalancedMatching.ex36T00`, `Semigroup.BalancedMatching.ex36T01`,
  `Semigroup.BalancedMatching.ex36T11`,
  `Semigroup.BalancedMatching.ex36_deletionIncidence_matrix`,
  `Semigroup.BalancedMatching.ex36_interlacing_not_biregular`,
  `Semigroup.BalancedMatching.ex36_nontrivial_and_shift_witnesses`.
* **Balanced weighting of transversals and permutation matchings for $\mathcal{O}_n$**:
  `Semigroup.BalancedMatching.transversalWeight`,
  `Semigroup.BalancedMatching.cor_weighting`,
  `Semigroup.BalancedMatching.hasBalancedWeighting_isTransversal`,
  `Semigroup.BalancedMatching.hasPermutationMatching_rankDClass`,
  `Semigroup.BalancedMatching.theoremB`,
  `Semigroup.BalancedMatching.theoremB_fun`,
  `Semigroup.BalancedMatching.theoremB_Icc`,
  `Semigroup.BalancedMatching.theoremB_nontrivial_fin3`.

## Source correspondence

Anchored to `main.tex` (lines 69–71 and 275–363):

* Lines 277–280 ($M_k$, multiset equivalence, $|M_k| = \binom{m + k - 1}{k}$, $|M_0| = 1$,
  multiplicity $|s|_v$, adjunction $s \uplus \{v\}$):
  `WeaklyIncTuple`, `weaklyIncTupleEquivSym`, `count_weaklyIncTupleEquivSym`,
  `card_weaklyIncTuple`, `card_weaklyIncTuple_zero`, `adjoinVal`.
* `\label{lem:enc}` (lines 282–297):
  `cutPointShiftEquiv`, `subsetShiftEquiv`, `card_weaklyIncTuple_pred`,
  `card_weaklyIncTuple_self`, `IsInterlacing`, `lem_enc_transversal_iff_isInterlacing`.
* Lines 299–304 (deletion incidence $e(s, t)$):
  `deleteEntry`, `deletionIncidence`.
* `\label{lem:del}` (lines 306–325) and line 327 (bi-regular degree check):
  `lem_del_interlacing`, `lem_del_sum_left`, `lem_del_sum_right`,
  `mul_card_weaklyIncTuple_eq`.
* Example 3.6 and lines 328–345:
  `ex36S0`, `ex36S1`, `ex36T00`, `ex36T01`, `ex36T11`,
  `ex36_deletionIncidence_matrix`, `ex36_interlacing_not_biregular`,
  `ex36_nontrivial_and_shift_witnesses`.
* `\label{cor:weighting}` (lines 347–353):
  `transversalWeight`, `cor_weighting`, `hasBalancedWeighting_isTransversal`.
* `\label{theoremB}` (lines 69–71, proof lines 355–362):
  `hasPermutationMatching_rankDClass`, `theoremB`, `theoremB_fun`, `theoremB_Icc`,
  `theoremB_nontrivial_fin3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Semigroup.BalancedMatching

/-! ### 1. Weakly Increasing $k$-Tuples $M_k$ and Multiset Identification -/

section WeaklyIncreasingTuples

/-- The type $M_k$ of weakly increasing $k$-tuples over `Fin m`. -/
abbrev WeaklyIncTuple (m k : ℕ) := Fin k →o Fin m

/-- Computable `Fintype` instance on `WeaklyIncTuple m k`. -/
instance instFintypeWeaklyIncTuple (m k : ℕ) : Fintype (WeaklyIncTuple m k) :=
  Fintype.ofEquiv { f : Fin k → Fin m // Monotone f }
    { toFun := fun f ↦ ⟨f.1, f.2⟩
      invFun := fun f ↦ ⟨f.1, f.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- `WeaklyIncTuple m 0` has a unique element (the empty tuple). -/
instance instUniqueWeaklyIncTupleZero (m : ℕ) : Unique (WeaklyIncTuple m 0) where
  default := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  uniq s := DFunLike.ext s _ fun i ↦ i.elim0

/-- Canonical bijection between weakly increasing $k$-tuples over `Fin m` and multisets of size
`k` drawn from `Fin m` (`Sym (Fin m) k`), sending a tuple to its multiset of entries and sorting
a multiset in nondecreasing order in the reverse direction. -/
def weaklyIncTupleEquivSym (m k : ℕ) : WeaklyIncTuple m k ≃ Sym (Fin m) k where
  toFun s := ⟨↑(List.ofFn s), by rw [Multiset.coe_card, List.length_ofFn]⟩
  invFun μ :=
    let l : List (Fin m) := μ.1.sort (· ≤ ·)
    have hlen : l.length = k := (Multiset.length_sort _).trans μ.2
    { toFun := fun i ↦ l[i.val]'(lt_of_lt_of_eq i.isLt hlen.symm)
      monotone' := fun i j hij ↦ by
        rcases eq_or_lt_of_le (Fin.le_def.mp hij) with h | h
        · exact (congrArg (fun x : Fin k ↦ l[x.val]'(lt_of_lt_of_eq x.isLt hlen.symm))
            (Fin.ext h)).le
        · exact (List.pairwise_iff_getElem.mp (Multiset.pairwise_sort μ.1 (· ≤ ·)))
            i.val j.val (lt_of_lt_of_eq i.isLt hlen.symm)
            (lt_of_lt_of_eq j.isLt hlen.symm) h }
  left_inv s := by
    ext i
    have hperm : List.Perm ((↑(List.ofFn s) : Multiset (Fin m)).sort (· ≤ ·)) (List.ofFn s) :=
      Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
    have heq : (↑(List.ofFn s) : Multiset (Fin m)).sort (· ≤ ·) = List.ofFn s :=
      hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _)
        (List.pairwise_ofFn.mpr fun _ _ hij ↦ s.monotone hij.le)
    have hlen : ((↑(List.ofFn s) : Multiset (Fin m)).sort (· ≤ ·)).length = k := by
      rw [heq, List.length_ofFn]
    change (((↑(List.ofFn s) : Multiset (Fin m)).sort (· ≤ ·))[i.val]'(lt_of_lt_of_eq i.isLt
      hlen.symm)).val = (s i).val
    simp only [heq, List.getElem_ofFn]
  right_inv μ := by
    apply Subtype.ext
    change (↑(List.ofFn fun i : Fin k ↦ (μ.1.sort (· ≤ ·))[i.val]'_) : Multiset (Fin m)) = μ.1
    have hlen : (μ.1.sort (· ≤ ·)).length = k := (Multiset.length_sort _).trans μ.2
    have hlist : List.ofFn (fun i : Fin k ↦
        (μ.1.sort (· ≤ ·))[i.val]'(lt_of_lt_of_eq i.isLt hlen.symm)) = μ.1.sort (· ≤ ·) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp
    rw [hlist, Multiset.sort_eq]

/-- Underlying multiset of `weaklyIncTupleEquivSym m k s`. -/
theorem weaklyIncTupleEquivSym_apply_coe (m k : ℕ) (s : WeaklyIncTuple m k) :
    (weaklyIncTupleEquivSym m k s : Multiset (Fin m)) = ↑(List.ofFn s) := rfl

private lemma list_count_ofFn {m : ℕ} :
    ∀ {k : ℕ} (f : Fin k → Fin m) (v : Fin m),
      List.count v (List.ofFn f) = (Finset.univ.filter fun j : Fin k ↦ f j = v).card
  | 0, f, v => by
    rw [List.ofFn_zero, List.count_nil, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j; exact j.elim0
  | k + 1, f, v => by
    rw [List.ofFn_succ, List.count_cons, Finset.card_filter, Fin.sum_univ_succ]
    have ih := list_count_ofFn (fun j : Fin k ↦ f j.succ) v
    rw [Finset.card_filter] at ih
    rw [ih]
    by_cases h0 : f 0 = v <;> simp [h0, add_comm]

@[simp, grind =] theorem count_weaklyIncTupleEquivSym (m k : ℕ)
    (s : WeaklyIncTuple m k) (v : Fin m) :
    Multiset.count v (weaklyIncTupleEquivSym m k s : Multiset (Fin m)) =
      (Finset.univ.filter fun j : Fin k ↦ s j = v).card := by
  rw [weaklyIncTupleEquivSym_apply_coe, Multiset.coe_count, list_count_ofFn]

@[simp, grind =] theorem mem_weaklyIncTupleEquivSym_iff (m k : ℕ)
    (s : WeaklyIncTuple m k) (v : Fin m) :
    v ∈ weaklyIncTupleEquivSym m k s ↔ ∃ j : Fin k, s j = v := by
  change v ∈ (weaklyIncTupleEquivSym m k s : Multiset (Fin m)) ↔ _
  rw [weaklyIncTupleEquivSym_apply_coe, Multiset.mem_coe, List.mem_ofFn]

/-- Stars-and-bars cardinality of weakly increasing $k$-tuples over `Fin m`:
`|WeaklyIncTuple m k| = Nat.choose (m + k - 1) k`. -/
theorem card_weaklyIncTuple (m k : ℕ) :
    Fintype.card (WeaklyIncTuple m k) = Nat.choose (m + k - 1) k := by
  rw [Fintype.card_congr (weaklyIncTupleEquivSym m k), Sym.card_sym_eq_choose, Fintype.card_fin]

/-- There is a unique weakly increasing $0$-tuple over `Fin m`. -/
theorem card_weaklyIncTuple_zero (m : ℕ) :
    Fintype.card (WeaklyIncTuple m 0) = 1 :=
  Fintype.card_unique

end WeaklyIncreasingTuples

/-! ### 2. Shift Encodings and Interlacing -/

section ShiftEncodings

/-- Monotonicity of the index-shifted values `(e i).val - i.val` and difference bound
`j.val - i.val ≤ (e j).val - (e i).val` for any strictly increasing embedding
`e : Fin k ↪o Fin N`. -/
lemma orderEmb_val_sub_le {k N : ℕ} (e : Fin k ↪o Fin N) :
    ∀ ⦃i j : Fin k⦄, i ≤ j → (e i).val - i.val ≤ (e j).val - j.val ∧
      j.val - i.val ≤ (e j).val - (e i).val := by
  intro i j hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  induction d generalizing j with
  | zero =>
    have hij' : i = j := Fin.ext (by omega)
    subst hij'
    exact ⟨le_rfl, by simp⟩
  | succ d ih =>
    have hj0 : 0 < j.val := by omega
    let j0 : Fin k := ⟨j.val - 1, by omega⟩
    have hj0_lt : j0 < j := Fin.lt_def.mpr (by dsimp [j0]; omega)
    have hle0 : i ≤ j0 := Fin.le_def.mpr (by dsimp [j0]; omega)
    obtain ⟨h1, h2⟩ := ih hle0 (by dsimp [j0]; omega)
    have hei : (e i).val ≤ (e j0).val := Fin.le_def.mp (e.monotone hle0)
    have he : (e j0).val < (e j).val := Fin.lt_def.mp (e.strictMono hj0_lt)
    have hj0_val : j0.val = j.val - 1 := rfl
    rw [hj0_val] at h1 h2
    exact ⟨by omega, by omega⟩

/-- Every index `i : Fin k` satisfies `i.val ≤ (e i).val` under an order embedding
`e : Fin k ↪o Fin N`. -/
lemma orderEmb_val_ge_index {k N : ℕ} (e : Fin k ↪o Fin N) (i : Fin k) :
    i.val ≤ (e i).val := by
  let z0 : Fin k := ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
  have h := (orderEmb_val_sub_le e (Fin.le_def.mpr (Nat.zero_le i.val) : z0 ≤ i)).2
  dsimp only [z0] at h
  omega

/-- Every index-shifted entry `(e i).val - i.val` of `e : Fin k ↪o Fin N` (with `k ≤ N`) lies
strictly below `N - k + 1`. -/
lemma orderEmb_val_sub_lt {k N : ℕ} (hkN : k ≤ N) (e : Fin k ↪o Fin N) (i : Fin k) :
    (e i).val - i.val < N - k + 1 := by
  let lastk : Fin k := ⟨k - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt) Nat.zero_lt_one⟩
  have hle : i ≤ lastk := Fin.le_def.mpr (by dsimp [lastk]; have := i.isLt; omega)
  have hsub := (orderEmb_val_sub_le e hle).1
  have hlt : (e lastk).val < N := (e lastk).isLt
  have hlastk : lastk.val = k - 1 := rfl
  rw [hlastk] at hsub
  omega

/-- Bijection between strictly increasing embeddings `Fin k ↪o Fin N` (for `k ≤ N`) and weakly
increasing $k$-tuples `WeaklyIncTuple m k` (where `m = N - k + 1`), given by `i ↦ (e i).val - i`. -/
def embShiftEquiv {k N m : ℕ} (hkN : k ≤ N) (hm : N - k + 1 = m) :
    (Fin k ↪o Fin N) ≃ WeaklyIncTuple m k where
  toFun e :=
    { toFun := fun i ↦ ⟨(e i).val - i.val, hm ▸ orderEmb_val_sub_lt hkN e i⟩
      monotone' := fun _ _ hij ↦ Fin.le_def.mpr (orderEmb_val_sub_le e hij).1 }
  invFun s :=
    OrderEmbedding.ofStrictMono
      (fun i ↦ ⟨(s i).val + i.val, by have hs := (s i).isLt; have hi := i.isLt; omega⟩)
      (fun i j hij ↦ Fin.lt_def.mpr (by
        have hs : (s i).val ≤ (s j).val := Fin.le_def.mp (s.monotone hij.le)
        have hij' : i.val < j.val := Fin.lt_def.mp hij
        change (s i).val + i.val < (s j).val + j.val; omega))
  left_inv e := by
    ext i
    dsimp [OrderEmbedding.ofStrictMono]
    exact Nat.sub_add_cancel (orderEmb_val_ge_index e i)
  right_inv s := by
    ext i
    dsimp [OrderEmbedding.ofStrictMono]
    exact Nat.add_sub_cancel (s i).val i.val

@[simp, grind =] theorem embShiftEquiv_apply_val {k N m : ℕ} (hkN : k ≤ N) (hm : N - k + 1 = m)
    (e : Fin k ↪o Fin N) (i : Fin k) :
    (embShiftEquiv hkN hm e i).val = (e i).val - i.val := rfl

@[simp, grind =] theorem embShiftEquiv_symm_apply_val {k N m : ℕ} (hkN : k ≤ N) (hm : N - k + 1 = m)
    (s : WeaklyIncTuple m k) (i : Fin k) :
    ((embShiftEquiv hkN hm).symm s i).val = (s i).val + i.val := rfl

/-- Shift bijection `s : OrderedIntervalPartition n r ≃ WeaklyIncTuple (n - r + 1) (r - 1)`
sending an interval partition `A` with cut points `cutPointsEmb A` to the weakly increasing tuple
`i ↦ (cutPointsEmb A i).val - i.val` whenever `1 ≤ r` and `r ≤ n`. -/
def cutPointShiftEquiv {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    OrderedIntervalPartition n r ≃ WeaklyIncTuple (n - r + 1) (r - 1) where
  toFun A := embShiftEquiv (Nat.sub_le_sub_right hrn 1) (by omega) (cutPointsEmb A)
  invFun s := (orderedIntervalPartitionEquivCutPoints hr hrn).symm
    (Set.powersetCard.ofFinEmbEquiv
      ((embShiftEquiv (Nat.sub_le_sub_right hrn 1) (by omega)).symm s))
  left_inv A := by
    dsimp only
    rw [Equiv.symm_apply_eq, orderedIntervalPartitionEquivCutPoints_apply, cutPointFinset_def,
      Equiv.symm_apply_apply]
  right_inv s := by
    dsimp only
    have hemb : cutPointsEmb ((orderedIntervalPartitionEquivCutPoints hr hrn).symm
        (Set.powersetCard.ofFinEmbEquiv
          ((embShiftEquiv (Nat.sub_le_sub_right hrn 1) (by omega)).symm s))) =
        (embShiftEquiv (Nat.sub_le_sub_right hrn 1) (by omega)).symm s := by
      rw [cutPointsEmb_orderedIntervalPartitionEquivCutPoints_symm, ← rSubsetEmb_def,
        rSubsetEmb_ofFinEmbEquiv]
    rw [hemb, Equiv.apply_symm_apply]

@[simp, grind =] theorem cutPointShiftEquiv_apply_val {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (A : OrderedIntervalPartition n r) (i : Fin (r - 1)) :
    (cutPointShiftEquiv hr hrn A i).val = (cutPointsEmb A i).val - i.val := rfl

theorem cutPointShiftEquiv_apply_val_add {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (A : OrderedIntervalPartition n r) (i : Fin (r - 1)) :
    (cutPointShiftEquiv hr hrn A i).val + i.val = (cutPointsEmb A i).val := by
  rw [cutPointShiftEquiv_apply_val, Nat.sub_add_cancel (orderEmb_val_ge_index (cutPointsEmb A) i)]

theorem cutPointsEmb_cutPointShiftEquiv_symm_val {n r : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ n) (s : WeaklyIncTuple (n - r + 1) (r - 1)) (i : Fin (r - 1)) :
    (cutPointsEmb ((cutPointShiftEquiv hr hrn).symm s) i).val = (s i).val + i.val := by
  change (cutPointsEmb ((orderedIntervalPartitionEquivCutPoints hr hrn).symm
      (Set.powersetCard.ofFinEmbEquiv
        ((embShiftEquiv (Nat.sub_le_sub_right hrn 1) (by omega)).symm s))) i).val = _
  rw [cutPointsEmb_orderedIntervalPartitionEquivCutPoints_symm, ← rSubsetEmb_def,
    rSubsetEmb_ofFinEmbEquiv, embShiftEquiv_symm_apply_val]

/-- Shift bijection `t : RSubset n r ≃ WeaklyIncTuple (n - r + 1) r` sending an $r$-subset `D`
to the weakly increasing tuple `i ↦ (rSubsetEmb D i).val - i.val` whenever `r ≤ n`. -/
def subsetShiftEquiv {n r : ℕ} (hrn : r ≤ n) :
    RSubset n r ≃ WeaklyIncTuple (n - r + 1) r where
  toFun D := embShiftEquiv hrn rfl (rSubsetEmb D)
  invFun t := Set.powersetCard.ofFinEmbEquiv ((embShiftEquiv hrn rfl).symm t)
  left_inv D := by
    dsimp only
    rw [Equiv.symm_apply_apply, ofFinEmbEquiv_rSubsetEmb]
  right_inv t := by
    dsimp only
    rw [rSubsetEmb_ofFinEmbEquiv, Equiv.apply_symm_apply]

@[simp, grind =] theorem subsetShiftEquiv_apply_val {n r : ℕ} (hrn : r ≤ n)
    (D : RSubset n r) (i : Fin r) :
    (subsetShiftEquiv hrn D i).val = (rSubsetEmb D i).val - i.val := rfl

theorem subsetShiftEquiv_apply_val_add {n r : ℕ} (hrn : r ≤ n)
    (D : RSubset n r) (i : Fin r) :
    (subsetShiftEquiv hrn D i).val + i.val = (rSubsetEmb D i).val := by
  rw [subsetShiftEquiv_apply_val, Nat.sub_add_cancel (orderEmb_val_ge_index (rSubsetEmb D) i)]

@[simp, grind =] theorem rSubsetEmb_subsetShiftEquiv_symm_val {n r : ℕ} (hrn : r ≤ n)
    (t : WeaklyIncTuple (n - r + 1) r) (i : Fin r) :
    (rSubsetEmb ((subsetShiftEquiv hrn).symm t) i).val = (t i).val + i.val := by
  change (rSubsetEmb (Set.powersetCard.ofFinEmbEquiv ((embShiftEquiv hrn rfl).symm t)) i).val = _
  rw [rSubsetEmb_ofFinEmbEquiv, embShiftEquiv_symm_apply_val]

/-- Cardinality of $M_{r - 1}$ over `Fin (n - r + 1)`: `Nat.choose (n - 1) (r - 1)` when `1 ≤ r`
and `r ≤ n`. -/
theorem card_weaklyIncTuple_pred {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    Fintype.card (WeaklyIncTuple (n - r + 1) (r - 1)) = Nat.choose (n - 1) (r - 1) := by
  rw [card_weaklyIncTuple, show (n - r + 1) + (r - 1) - 1 = n - 1 by omega]

/-- Cardinality of $M_r$ over `Fin (n - r + 1)`: `Nat.choose n r` when `r ≤ n`. -/
theorem card_weaklyIncTuple_self {n r : ℕ} (hrn : r ≤ n) :
    Fintype.card (WeaklyIncTuple (n - r + 1) r) = Nat.choose n r := by
  rw [card_weaklyIncTuple, show (n - r + 1) + r - 1 = n by omega]

/-- Interlacing relation between `s : WeaklyIncTuple m (r - 1)` and `t : WeaklyIncTuple m r`:
`t_j ≤ s_j ≤ t_{j + 1}` for every `j : Fin (r - 1)`. -/
def IsInterlacing {m r : ℕ} (hr : 1 ≤ r) (s : WeaklyIncTuple m (r - 1))
    (t : WeaklyIncTuple m r) : Prop :=
  ∀ j : Fin (r - 1),
    t (j.castSucc.cast (Nat.sub_add_cancel hr)) ≤ s j ∧
      s j ≤ t (j.succ.cast (Nat.sub_add_cancel hr))

lemma isInterlacing_def {m r : ℕ} (hr : 1 ≤ r) (s : WeaklyIncTuple m (r - 1))
    (t : WeaklyIncTuple m r) :
    IsInterlacing hr s t = ∀ j : Fin (r - 1),
      t (j.castSucc.cast (Nat.sub_add_cancel hr)) ≤ s j ∧
        s j ≤ t (j.succ.cast (Nat.sub_add_cancel hr)) := rfl

@[simp, grind =] theorem isInterlacing_iff {m r : ℕ} (hr : 1 ≤ r)
    {s : WeaklyIncTuple m (r - 1)} {t : WeaklyIncTuple m r} :
    IsInterlacing hr s t ↔
      ∀ j : Fin (r - 1),
        t (j.castSucc.cast (Nat.sub_add_cancel hr)) ≤ s j ∧
          s j ≤ t (j.succ.cast (Nat.sub_add_cancel hr)) := Iff.rfl

/-- Decidability of `Semigroup.BalancedMatching.IsInterlacing`. -/
instance instDecidableIsInterlacing {m r : ℕ} (hr : 1 ≤ r) (s : WeaklyIncTuple m (r - 1))
    (t : WeaklyIncTuple m r) : Decidable (IsInterlacing hr s t) :=
  decidable_of_iff _ (isInterlacing_iff hr).symm

/-- Transversal equivalence under shift encodings: `IsTransversal A D` holds if and only if
`cutPointShiftEquiv hr hrn A` and `subsetShiftEquiv hrn D` interlace. -/
theorem lem_enc_transversal_iff_isInterlacing {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (A : OrderedIntervalPartition n r) (D : RSubset n r) :
    IsTransversal A D ↔
      IsInterlacing hr (cutPointShiftEquiv hr hrn A) (subsetShiftEquiv hrn D) := by
  rw [isTransversal_iff_cutPointsEmb hr A D, isInterlacing_iff hr]
  refine forall_congr' fun j ↦ ?_
  rw [Fin.le_def, Fin.le_def, cutPointShiftEquiv_apply_val, subsetShiftEquiv_apply_val,
    subsetShiftEquiv_apply_val]
  have h1 : j.val ≤ (rSubsetEmb D (j.castSucc.cast (Nat.sub_add_cancel hr))).val := by
    simpa using orderEmb_val_ge_index (rSubsetEmb D) (j.castSucc.cast (Nat.sub_add_cancel hr))
  have h2 : j.val ≤ (cutPointsEmb A j).val := orderEmb_val_ge_index (cutPointsEmb A) j
  have h3 : j.val + 1 ≤ (rSubsetEmb D (j.succ.cast (Nat.sub_add_cancel hr))).val := by
    simpa using orderEmb_val_ge_index (rSubsetEmb D) (j.succ.cast (Nat.sub_add_cancel hr))
  have hj1 : (j.castSucc.cast (Nat.sub_add_cancel hr)).val = j.val := rfl
  have hj2 : (j.succ.cast (Nat.sub_add_cancel hr)).val = j.val + 1 := rfl
  rw [hj1, hj2]
  omega

end ShiftEncodings

/-! ### 3. Deletion Incidence, Multiset Adjunction, and Degree Counts -/

section DeletionIncidence

/-- Deleting the `i`-th entry of `t : WeaklyIncTuple m r` (when `1 ≤ r`) yields a weakly
increasing `(r - 1)`-tuple `WeaklyIncTuple m (r - 1)` via `Fin.succAbove`. -/
def deleteEntry {m r : ℕ} (hr : 1 ≤ r) (i : Fin r) (t : WeaklyIncTuple m r) :
    WeaklyIncTuple m (r - 1) where
  toFun j := t (((i.cast (Nat.sub_add_cancel hr).symm).succAbove j).cast (Nat.sub_add_cancel hr))
  monotone' _ _ h := t.monotone (Fin.succAbove_le_succAbove_iff.mpr h)

lemma deleteEntry_def {m r : ℕ} (hr : 1 ≤ r) (i : Fin r) (t : WeaklyIncTuple m r) :
    deleteEntry hr i t =
      ⟨fun j ↦ t (((i.cast (Nat.sub_add_cancel hr).symm).succAbove j).cast (Nat.sub_add_cancel hr)),
        fun _ _ h ↦ t.monotone (Fin.succAbove_le_succAbove_iff.mpr h)⟩ := rfl

@[simp, grind =] theorem deleteEntry_apply {m r : ℕ} (hr : 1 ≤ r) (i : Fin r)
    (t : WeaklyIncTuple m r) (j : Fin (r - 1)) :
    deleteEntry hr i t j =
      t (((i.cast (Nat.sub_add_cancel hr).symm).succAbove j).cast (Nat.sub_add_cancel hr)) := rfl

theorem deleteEntry_apply_of_lt {m r : ℕ} (hr : 1 ≤ r) {i : Fin r} {j : Fin (r - 1)}
    (hij : j.val < i.val) (t : WeaklyIncTuple m r) :
    deleteEntry hr i t j = t (j.castSucc.cast (Nat.sub_add_cancel hr)) := by
  rw [deleteEntry_apply, Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using hij))]

theorem deleteEntry_apply_of_le {m r : ℕ} (hr : 1 ≤ r) {i : Fin r} {j : Fin (r - 1)}
    (hij : i.val ≤ j.val) (t : WeaklyIncTuple m r) :
    deleteEntry hr i t j = t (j.succ.cast (Nat.sub_add_cancel hr)) := by
  rw [deleteEntry_apply, Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr hij)]

/-- The deletion incidence `deletionIncidence hr s t` counts the number of positions `i : Fin r`
whose deletion from `t : WeaklyIncTuple m r` produces `s : WeaklyIncTuple m (r - 1)`. -/
def deletionIncidence {m r : ℕ} (hr : 1 ≤ r) (s : WeaklyIncTuple m (r - 1))
    (t : WeaklyIncTuple m r) : ℕ :=
  (Finset.univ.filter fun i : Fin r ↦ deleteEntry hr i t = s).card

lemma deletionIncidence_def {m r : ℕ} (hr : 1 ≤ r) (s : WeaklyIncTuple m (r - 1))
    (t : WeaklyIncTuple m r) :
    deletionIncidence hr s t = (Finset.univ.filter fun i : Fin r ↦ deleteEntry hr i t = s).card :=
  rfl

@[simp, grind =] theorem deletionIncidence_pos_iff {m r : ℕ} (hr : 1 ≤ r)
    {s : WeaklyIncTuple m (r - 1)} {t : WeaklyIncTuple m r} :
    0 < deletionIncidence hr s t ↔ ∃ i : Fin r, deleteEntry hr i t = s := by
  rw [deletionIncidence_def, Finset.card_pos]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩

theorem deletionIncidence_eq_zero_iff {m r : ℕ} (hr : 1 ≤ r)
    {s : WeaklyIncTuple m (r - 1)} {t : WeaklyIncTuple m r} :
    deletionIncidence hr s t = 0 ↔ ∀ i : Fin r, deleteEntry hr i t ≠ s := by
  rw [← Nat.le_zero, ← not_lt, deletionIncidence_pos_iff]
  push Not
  rfl

/-- If `0 < deletionIncidence hr s t`, then `s` and `t` interlace. -/
theorem lem_del_interlacing {m r : ℕ} (hr : 1 ≤ r) {s : WeaklyIncTuple m (r - 1)}
    {t : WeaklyIncTuple m r} (h : 0 < deletionIncidence hr s t) :
    IsInterlacing hr s t := by
  obtain ⟨i, rfl⟩ := (deletionIncidence_pos_iff hr).mp h
  rw [isInterlacing_iff]
  intro j
  rcases lt_or_ge j.val i.val with hij | hij
  · rw [deleteEntry_apply_of_lt hr hij]
    exact ⟨le_rfl, t.monotone (Fin.le_def.mpr (Nat.le_succ j.val))⟩
  · rw [deleteEntry_apply_of_le hr hij]
    exact ⟨t.monotone (Fin.le_def.mpr (Nat.le_succ j.val)), le_rfl⟩

/-- Column sum of deletion incidence: for every `t : WeaklyIncTuple m r` (with `1 ≤ r`),
`∑ s, deletionIncidence hr s t = r`. -/
theorem lem_del_sum_left {m r : ℕ} (hr : 1 ≤ r) (t : WeaklyIncTuple m r) :
    ∑ s : WeaklyIncTuple m (r - 1), deletionIncidence hr s t = r := by
  simp_rw [deletionIncidence_def, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- Adjoining one copy of `v : Fin m` to the multiset represented by `s : WeaklyIncTuple m (r - 1)`
and sorting back into `WeaklyIncTuple m r` (when `1 ≤ r`). -/
def adjoinVal {m r : ℕ} (hr : 1 ≤ r) (v : Fin m) (s : WeaklyIncTuple m (r - 1)) :
    WeaklyIncTuple m r :=
  (weaklyIncTupleEquivSym m r).symm
    (Sym.cast (Nat.sub_add_cancel hr) (v ::ₛ weaklyIncTupleEquivSym m (r - 1) s))

@[simp, grind =] theorem coe_weaklyIncTupleEquivSym_adjoinVal {m r : ℕ} (hr : 1 ≤ r)
    (v : Fin m) (s : WeaklyIncTuple m (r - 1)) :
    (weaklyIncTupleEquivSym m r (adjoinVal hr v s) : Multiset (Fin m)) =
      v ::ₘ (weaklyIncTupleEquivSym m (r - 1) s : Multiset (Fin m)) := by
  simp [adjoinVal, Sym.coe_cons]

/-- For fixed `s`, adjoining distinct elements `v : Fin m` produces distinct tuples
`adjoinVal hr v s`. -/
theorem adjoinVal_injective {m r : ℕ} (hr : 1 ≤ r) (s : WeaklyIncTuple m (r - 1)) :
    Function.Injective (fun v : Fin m ↦ adjoinVal hr v s) := fun v₁ v₂ h ↦ by
  have hcoe := congrArg (fun t : WeaklyIncTuple m r ↦ (weaklyIncTupleEquivSym m r t).1) h
  change (weaklyIncTupleEquivSym m r (adjoinVal hr v₁ s) : Multiset (Fin m)) =
    (weaklyIncTupleEquivSym m r (adjoinVal hr v₂ s) : Multiset (Fin m)) at hcoe
  rw [coe_weaklyIncTupleEquivSym_adjoinVal, coe_weaklyIncTupleEquivSym_adjoinVal] at hcoe
  exact (Multiset.cons_inj_left _).mp hcoe

/-- Deleting entry `i` from `t` removes `t i` from the multiset of `t`. -/
theorem coe_weaklyIncTupleEquivSym_deleteEntry {m r : ℕ} (hr : 1 ≤ r) (i : Fin r)
    (t : WeaklyIncTuple m r) :
    t i ::ₘ (weaklyIncTupleEquivSym m (r - 1) (deleteEntry hr i t) : Multiset (Fin m)) =
      (weaklyIncTupleEquivSym m r t : Multiset (Fin m)) := by
  ext v
  rw [Multiset.count_cons, count_weaklyIncTupleEquivSym, count_weaklyIncTupleEquivSym]
  simp_rw [Finset.card_filter, eq_comm (a := v)]
  let e : Fin (r - 1 + 1) ≃ Fin r := (Fin.castOrderIso (Nat.sub_add_cancel hr)).toEquiv
  rw [← Equiv.sum_comp e, Fin.sum_univ_succAbove _ (e.symm i), e.apply_symm_apply]
  have hterm : ∑ j : Fin (r - 1), (if t (e ((e.symm i).succAbove j)) = v then 1 else 0) =
      ∑ j : Fin (r - 1), (if deleteEntry hr i t j = v then 1 else 0) :=
    Finset.sum_congr rfl fun j _ ↦ rfl
  rw [hterm, add_comm]

/-- If `deleteEntry hr i t = s`, then `t = adjoinVal hr (t i) s`. -/
theorem eq_adjoinVal_of_deleteEntry_eq {m r : ℕ} (hr : 1 ≤ r) {i : Fin r}
    {s : WeaklyIncTuple m (r - 1)} {t : WeaklyIncTuple m r}
    (h : deleteEntry hr i t = s) :
    t = adjoinVal hr (t i) s := by
  apply (weaklyIncTupleEquivSym m r).injective
  apply Subtype.ext
  change (weaklyIncTupleEquivSym m r t : Multiset (Fin m)) =
    (weaklyIncTupleEquivSym m r (adjoinVal hr (t i) s) : Multiset (Fin m))
  rw [coe_weaklyIncTupleEquivSym_adjoinVal, ← h, coe_weaklyIncTupleEquivSym_deleteEntry]

/-- Deleting position `i` from `adjoinVal hr v s` recovers `s` if and only if position `i` carries
the value `v`. -/
theorem deleteEntry_adjoinVal_eq_iff {m r : ℕ} (hr : 1 ≤ r) (i : Fin r) (v : Fin m)
    (s : WeaklyIncTuple m (r - 1)) :
    deleteEntry hr i (adjoinVal hr v s) = s ↔ adjoinVal hr v s i = v := by
  have h := coe_weaklyIncTupleEquivSym_deleteEntry hr i (adjoinVal hr v s)
  rw [coe_weaklyIncTupleEquivSym_adjoinVal] at h
  refine ⟨fun hs ↦ ?_, fun hv ↦ ?_⟩
  · rw [hs] at h
    exact (Multiset.cons_inj_left _).mp h
  · rw [hv] at h
    exact (weaklyIncTupleEquivSym m (r - 1)).injective
      (Subtype.ext ((Multiset.cons_inj_right v).mp h))

/-- Explicit multiplicity formula `deletionIncidence hr s (adjoinVal hr v s) = |s|_v + 1`. -/
theorem deletionIncidence_adjoinVal {m r : ℕ} (hr : 1 ≤ r) (v : Fin m)
    (s : WeaklyIncTuple m (r - 1)) :
    deletionIncidence hr s (adjoinVal hr v s) =
      Multiset.count v (weaklyIncTupleEquivSym m (r - 1) s : Multiset (Fin m)) + 1 := by
  rw [deletionIncidence_def]
  have hfilt : (Finset.univ.filter fun i : Fin r ↦ deleteEntry hr i (adjoinVal hr v s) = s) =
      (Finset.univ.filter fun i : Fin r ↦ adjoinVal hr v s i = v) :=
    Finset.filter_congr fun i _ ↦ deleteEntry_adjoinVal_eq_iff hr i v s
  rw [hfilt, ← count_weaklyIncTupleEquivSym, coe_weaklyIncTupleEquivSym_adjoinVal,
    Multiset.count_cons_self]

private lemma sum_count_weaklyIncTupleEquivSym (m k : ℕ) (s : WeaklyIncTuple m k) :
    ∑ v : Fin m, Multiset.count v (weaklyIncTupleEquivSym m k s : Multiset (Fin m)) = k := by
  simp_rw [count_weaklyIncTupleEquivSym, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- General row-sum identity over `Fin m`: for any `1 ≤ r` and `s : WeaklyIncTuple m (r - 1)`,
`∑ t : WeaklyIncTuple m r, deletionIncidence hr s t = m + r - 1`. -/
theorem lem_del_sum_right_general {m r : ℕ} (hr : 1 ≤ r) (s : WeaklyIncTuple m (r - 1)) :
    ∑ t : WeaklyIncTuple m r, deletionIncidence hr s t = m + r - 1 := by
  let S : Finset (WeaklyIncTuple m r) := Finset.univ.image (fun v : Fin m ↦ adjoinVal hr v s)
  have hzero : ∀ t : WeaklyIncTuple m r, t ∈ Finset.univ → t ∉ S →
      deletionIncidence hr s t = 0 := by
    intro t _ htS
    by_contra hne
    obtain ⟨i, hi⟩ := (deletionIncidence_pos_iff hr).mp (Nat.pos_of_ne_zero hne)
    exact htS (Finset.mem_image.mpr
      ⟨t i, Finset.mem_univ _, (eq_adjoinVal_of_deleteEntry_eq hr hi).symm⟩)
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
  rw [Finset.sum_image (fun v₁ _ v₂ _ h ↦ adjoinVal_injective hr s h)]
  simp_rw [deletionIncidence_adjoinVal, Finset.sum_add_distrib, sum_count_weaklyIncTupleEquivSym,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- Row sum of deletion incidence when `m = n - r + 1` (with `1 ≤ r` and `r ≤ n`):
for every `s : WeaklyIncTuple (n - r + 1) (r - 1)`, `∑ t, deletionIncidence hr s t = n`. -/
theorem lem_del_sum_right {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (s : WeaklyIncTuple (n - r + 1) (r - 1)) :
    ∑ t : WeaklyIncTuple (n - r + 1) r, deletionIncidence hr s t = n :=
  (lem_del_sum_right_general hr s).trans (by omega)

/-- Double-counting degree identity: `r * |M_r| = n * |M_{r - 1}|` over `Fin (n - r + 1)`. -/
theorem mul_card_weaklyIncTuple_eq {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    r * Fintype.card (WeaklyIncTuple (n - r + 1) r) =
      n * Fintype.card (WeaklyIncTuple (n - r + 1) (r - 1)) := by
  calc r * Fintype.card (WeaklyIncTuple (n - r + 1) r)
      = ∑ _t : WeaklyIncTuple (n - r + 1) r, r := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ = ∑ t : WeaklyIncTuple (n - r + 1) r,
          ∑ s : WeaklyIncTuple (n - r + 1) (r - 1), deletionIncidence hr s t :=
          Finset.sum_congr rfl fun t _ ↦ (lem_del_sum_left hr t).symm
    _ = ∑ s : WeaklyIncTuple (n - r + 1) (r - 1),
          ∑ t : WeaklyIncTuple (n - r + 1) r, deletionIncidence hr s t := Finset.sum_comm
    _ = ∑ _s : WeaklyIncTuple (n - r + 1) (r - 1), n :=
          Finset.sum_congr rfl fun s _ ↦ lem_del_sum_right hr hrn s
    _ = n * Fintype.card (WeaklyIncTuple (n - r + 1) (r - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

end DeletionIncidence

/-! ### 4. Concrete $n = 3, r = 2$ Matrix and `[Nontrivial]` Shift Witnesses -/

section ConcreteExample

/-- The tuple `(0) : WeaklyIncTuple 2 1`. -/
def ex36S0 : WeaklyIncTuple 2 1 := ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩

/-- The tuple `(1) : WeaklyIncTuple 2 1`. -/
def ex36S1 : WeaklyIncTuple 2 1 := ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩

/-- The tuple `(0, 0) : WeaklyIncTuple 2 2`. -/
def ex36T00 : WeaklyIncTuple 2 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩

/-- The tuple `(0, 1) : WeaklyIncTuple 2 2`. -/
def ex36T01 : WeaklyIncTuple 2 2 := ⟨fun i ↦ if i = 0 then 0 else 1, fun i j hij ↦ by
  revert i j hij; decide⟩

/-- The tuple `(1, 1) : WeaklyIncTuple 2 2`. -/
def ex36T11 : WeaklyIncTuple 2 2 := ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩

/-- Exact $2 \times 3$ deletion-incidence matrix for `n = 3, r = 2`, together with row sums `3`,
column sums `2`, and failure of interlacing at the two zero entries `(s₀, t₁₁)` and `(s₁, t₀₀)`. -/
theorem ex36_deletionIncidence_matrix :
    let hr : 1 ≤ 2 := by decide
    deletionIncidence hr ex36S0 ex36T00 = 2 ∧
      deletionIncidence hr ex36S0 ex36T01 = 1 ∧
      deletionIncidence hr ex36S0 ex36T11 = 0 ∧
      deletionIncidence hr ex36S1 ex36T00 = 0 ∧
      deletionIncidence hr ex36S1 ex36T01 = 1 ∧
      deletionIncidence hr ex36S1 ex36T11 = 2 ∧
      (∑ t : WeaklyIncTuple 2 2, deletionIncidence hr ex36S0 t = 3) ∧
      (∑ t : WeaklyIncTuple 2 2, deletionIncidence hr ex36S1 t = 3) ∧
      (∑ s : WeaklyIncTuple 2 1, deletionIncidence hr s ex36T00 = 2) ∧
      (∑ s : WeaklyIncTuple 2 1, deletionIncidence hr s ex36T01 = 2) ∧
      (∑ s : WeaklyIncTuple 2 1, deletionIncidence hr s ex36T11 = 2) ∧
      ¬ IsInterlacing hr ex36S0 ex36T11 ∧
      ¬ IsInterlacing hr ex36S1 ex36T00 := by
  intro hr
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    lem_del_sum_right hr (by decide : 2 ≤ 3) ex36S0,
    lem_del_sum_right hr (by decide : 2 ≤ 3) ex36S1,
    lem_del_sum_left hr ex36T00, lem_del_sum_left hr ex36T01, lem_del_sum_left hr ex36T11,
    by decide, by decide⟩

/-- The underlying $0$-$1$ interlacing relation on `WeaklyIncTuple 2 1 × WeaklyIncTuple 2 2` is not
bi-regular: `(0, 1)` interlaces with two tuples in `WeaklyIncTuple 2 1`, whereas `(0, 0)` interlaces
with only one. -/
theorem ex36_interlacing_not_biregular :
    let hr : 1 ≤ 2 := by decide
    IsInterlacing hr ex36S0 ex36T00 ∧
      IsInterlacing hr ex36S0 ex36T01 ∧
      IsInterlacing hr ex36S1 ex36T01 ∧
      IsInterlacing hr ex36S1 ex36T11 ∧
      (Finset.univ.filter fun s : WeaklyIncTuple 2 1 ↦ IsInterlacing hr s ex36T00).card = 1 ∧
      (Finset.univ.filter fun s : WeaklyIncTuple 2 1 ↦ IsInterlacing hr s ex36T01).card = 2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

end ConcreteExample

/-! ### 5. Balanced Weighting of Transversals and Permutation Matchings for $\mathcal{O}_n$ -/

section WeightingAndTheoremB

/-- The deletion-incidence weight `w_r(A, D) = e(s(A), t(D)) : ℝ` on pairs
`(A, D) : OrderedIntervalPartition n r × RSubset n r` for `1 ≤ r` and `r ≤ n`. -/
def transversalWeight {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (A : OrderedIntervalPartition n r) (D : RSubset n r) : ℝ :=
  (deletionIncidence hr (cutPointShiftEquiv hr hrn A) (subsetShiftEquiv hrn D) : ℝ)

lemma transversalWeight_def {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    transversalWeight hr hrn = fun A D ↦
      (deletionIncidence hr (cutPointShiftEquiv hr hrn A) (subsetShiftEquiv hrn D) : ℝ) := rfl

@[simp, grind =] theorem transversalWeight_apply {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (A : OrderedIntervalPartition n r) (D : RSubset n r) :
    transversalWeight hr hrn A D =
      (deletionIncidence hr (cutPointShiftEquiv hr hrn A) (subsetShiftEquiv hrn D) : ℝ) := rfl

/-- Concrete `[Nontrivial]` and shift-encoding witness on `Fin 3` (`n = 3, r = 2`), matching
`fin3PartZero`, `fin3PartZeroOne`, and `fin3Subset01` to `(0), (1), (0, 0)` and verifying
positive vs. zero `transversalWeight`. -/
theorem ex36_nontrivial_and_shift_witnesses :
    let hr : 1 ≤ 2 := by decide
    let hrn : 2 ≤ 3 := by decide
    Nontrivial (WeaklyIncTuple 2 1) ∧
      Nontrivial (WeaklyIncTuple 2 2) ∧
      cutPointShiftEquiv hr hrn fin3PartZero = ex36S0 ∧
      cutPointShiftEquiv hr hrn fin3PartZeroOne = ex36S1 ∧
      subsetShiftEquiv hrn fin3Subset01 = ex36T00 ∧
      transversalWeight hr hrn fin3PartZero fin3Subset01 = 2 ∧
      transversalWeight hr hrn fin3PartZeroOne fin3Subset01 = 0 := by
  intro hr hrn
  have hS01 : ex36S0 ≠ ex36S1 := by decide
  have hT01 : ex36T00 ≠ ex36T01 := by decide
  have hA0 : cutPointShiftEquiv hr hrn fin3PartZero = ex36S0 := by
    refine DFunLike.ext _ _ fun i ↦ Fin.ext ?_
    fin_cases i
    rw [cutPointShiftEquiv_apply_val, cutPointsEmb_apply_val]
    decide
  have hA1 : cutPointShiftEquiv hr hrn fin3PartZeroOne = ex36S1 := by
    refine DFunLike.ext _ _ fun i ↦ Fin.ext ?_
    fin_cases i
    rw [cutPointShiftEquiv_apply_val, cutPointsEmb_apply_val]
    decide
  have hD0 : subsetShiftEquiv hrn fin3Subset01 = ex36T00 := by
    let e : Fin 2 ↪o Fin 3 :=
      OrderEmbedding.ofStrictMono (Fin.castLE (by decide : 2 ≤ 3)) (fun _ _ h ↦ h)
    have hemb : rSubsetEmb fin3Subset01 = e :=
      (Finset.orderEmbOfFin_unique' fin3Subset01.2 fun i ↦ by fin_cases i <;> decide).symm
    refine DFunLike.ext _ _ fun i ↦ Fin.ext ?_
    rw [subsetShiftEquiv_apply_val, hemb]
    fin_cases i <;> decide
  refine ⟨⟨⟨ex36S0, ex36S1, hS01⟩⟩, ⟨⟨ex36T00, ex36T01, hT01⟩⟩, hA0, hA1, hD0, ?_, ?_⟩
  · rw [transversalWeight_apply, hA0, hD0, ex36_deletionIncidence_matrix.1]
    norm_num
  · rw [transversalWeight_apply, hA1, hD0, ex36_deletionIncidence_matrix.2.2.2.1]
    norm_num

/-- For `1 ≤ r ≤ n`, `transversalWeight hr hrn` is a balanced weighting of the transversal
relation `IsTransversal` on `OrderedIntervalPartition n r × RSubset n r` with row-sum constant
`n` and column-sum constant `r`. -/
theorem cor_weighting {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    Relation.IsBalancedWeighting (IsTransversal (n := n) (r := r))
      (n : ℝ) (r : ℝ) (transversalWeight hr hrn) := by
  rw [Relation.isBalancedWeighting_iff]
  refine ⟨Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hr.trans hrn)),
    Nat.cast_pos.mpr hr, fun A D ↦ Nat.cast_nonneg _, fun A D hnot ↦ ?_,
    fun A ↦ ?_, fun D ↦ ?_⟩
  · rw [lem_enc_transversal_iff_isInterlacing hr hrn] at hnot
    have hzero : deletionIncidence hr (cutPointShiftEquiv hr hrn A) (subsetShiftEquiv hrn D) = 0 :=
      Nat.eq_zero_of_not_pos fun hpos ↦ hnot (lem_del_interlacing hr hpos)
    rw [transversalWeight_apply, hzero, Nat.cast_zero]
  · simp_rw [transversalWeight_apply]
    rw [← Nat.cast_sum,
      Fintype.sum_equiv (subsetShiftEquiv hrn) _
        (fun t ↦ deletionIncidence hr (cutPointShiftEquiv hr hrn A) t) (fun _ ↦ rfl),
      lem_del_sum_right hr hrn]
  · simp_rw [transversalWeight_apply]
    rw [← Nat.cast_sum,
      Fintype.sum_equiv (cutPointShiftEquiv hr hrn) _
        (fun s ↦ deletionIncidence hr s (subsetShiftEquiv hrn D)) (fun _ ↦ rfl),
      lem_del_sum_left hr]

/-- For `1 ≤ r ≤ n`, the transversal relation `IsTransversal` admits a balanced weighting. -/
theorem hasBalancedWeighting_isTransversal {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    Relation.HasBalancedWeighting (IsTransversal (n := n) (r := r)) :=
  (Relation.hasBalancedWeighting_iff).mpr ⟨n, r, transversalWeight hr hrn, cor_weighting hr hrn⟩

/-- Every rank-$r$ $\mathcal{D}$-class `greenDClass α₀` (`α₀ ∈ rankDClass n r`, `1 ≤ r ≤ n`) in
`OrderPreservingMonoid n` admits a permutation matching. -/
theorem hasPermutationMatching_rankDClass {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {α₀ : OrderPreservingMonoid n} (hα₀ : α₀ ∈ rankDClass n r) :
    HasPermutationMatchingOn (greenDClass α₀) := by
  have hα₀' : opRank α₀ = r := mem_rankDClass_iff.mp hα₀
  let _ : Fintype (Quotient (greenRDSetoid α₀)) :=
    Fintype.ofEquiv _ (orderedIntervalPartitionEquivGreenRD hα₀')
  let _ : Fintype (Quotient (greenLDSetoid α₀)) :=
    Fintype.ofEquiv _ (rSubsetEquivGreenLD hα₀')
  have hBW : Relation.HasBalancedWeighting (dClassIdemRel α₀) :=
    (Relation.hasBalancedWeighting_congr (orderedIntervalPartitionEquivGreenRD hα₀')
      (rSubsetEquivGreenLD hα₀') (fun A D ↦ (dClassIdemRel_iff_isTransversal hα₀' A D).symm)).mp
      (hasBalancedWeighting_isTransversal hr hrn)
  exact (theoremA α₀ ((orderPreservingMonoid_isCombinatorial n).isCombinatorialOn _)).mpr hBW

/-- For every $n \ge 1$, the monoid `OrderPreservingMonoid n` of order-preserving transformations
on `Fin n` has a permutation matching. -/
theorem theoremB (n : ℕ) (hn : 1 ≤ n) :
    HasPermutationMatching (OrderPreservingMonoid n) := by
  rw [hasPermutationMatching_iff_forall_greenDClass]
  intro α₀
  exact hasPermutationMatching_rankDClass (one_le_opRank hn α₀) (opRank_le α₀)
    (mem_rankDClass_iff.mpr rfl)

/-- Function-composition variant: for every $n \ge 1$, `OrderPreservingMonoidFun n` has a
permutation matching. -/
theorem theoremB_fun (n : ℕ) (hn : 1 ≤ n) :
    HasPermutationMatching (OrderPreservingMonoidFun n) :=
  (orderPreservingMulOppositeEquiv (Fin n)).hasPermutationMatching_iff.mp
    ((hasPermutationMatching_mulOpposite_iff (OrderPreservingMonoid n)).mpr (theoremB n hn))

private def finEquivOrderIcc (n : ℕ) : Fin n ≃o Set.Icc 1 n where
  toFun i := ⟨i.val + 1, ⟨Nat.succ_pos i.val, i.isLt⟩⟩
  invFun x := ⟨x.1 - 1, by have hx := x.2; rw [Set.mem_Icc] at hx; omega⟩
  left_inv i := Fin.ext (Nat.add_sub_cancel i.val 1)
  right_inv x := Subtype.ext (by have hx := x.2; rw [Set.mem_Icc] at hx; dsimp; omega)
  map_rel_iff' := by
    intro a b
    change a.val + 1 ≤ b.val + 1 ↔ a ≤ b
    exact Nat.add_le_add_iff_right.trans Fin.le_def.symm

/-- Chain-interval variant: for every $n \ge 1$, the monoid
`Semigroup.orderPreserving (Set.Icc 1 n)` of order-preserving maps on $[n] = \{1 < 2 < \cdots < n\}$
has a permutation matching. -/
theorem theoremB_Icc (n : ℕ) (hn : 1 ≤ n) :
    HasPermutationMatching (Semigroup.orderPreserving (Set.Icc 1 n)) :=
  (finEquivOrderIcc n).orderPreservingMulEquiv.hasPermutationMatching_iff.mp (theoremB n hn)

/-- Concrete `[Nontrivial]` witness: `OrderPreservingMonoid 3` is nontrivial and admits a
permutation matching. -/
theorem theoremB_nontrivial_fin3 :
    Nontrivial (OrderPreservingMonoid 3) ∧ HasPermutationMatching (OrderPreservingMonoid 3) :=
  ⟨nontrivial_orderPreserving_fin3, theoremB 3 (by decide)⟩

end WeightingAndTheoremB

end Semigroup.BalancedMatching
