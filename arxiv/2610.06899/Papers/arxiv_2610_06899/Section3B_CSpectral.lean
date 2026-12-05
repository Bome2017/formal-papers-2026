module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Guo, Tao Hu, Quanyu Tang, "The
   number of Laplacian eigenvalues of trees less than one", arXiv:2610.06899,
   https://arxiv.org/abs/2610.06899v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06899.Defs
import Papers.arxiv_2610_06899.Preliminaries
import Papers.arxiv_2610_06899.Section2_Spectral
import Papers.arxiv_2610_06899.Section3A_Base
import Papers.arxiv_2610_06899.Section3_Splits
import Papers.arxiv_2610_06899.Section4_Sufficiency

/-!
# Lemma 3.10 Spectral Lower Bounds for (C1) and (C3) in `arXiv:2610.06899v1`

This module formalizes cases `(C1)` and `(C3)` of Lemma 3.10 (`lem:C-spectral`, lines 615–671)
from Jiaxin Guo, Tao Hu, and Quanyu Tang, *"The number of Laplacian eigenvalues of trees less
than one"* (`arXiv:2610.06899v1`), under standard Lean axioms (case `(C2)` is proved in
`Section3_Splits.lapCountLtOne_forbiddenC2`):

1. **`ceilDivThree_add_one_le_lapCountLtOne_forbiddenC1`**: for $d = 3k$ ($k \ge 2$) and
   $1 \le i < j \le 3k - 1$ with $\ell(j) < \ell(i)$, the forbidden subtree `(C1)` satisfies
   $m_{T'}[0,1) \ge \lceil(3k+1)/3\rceil + 1 = k + 2$ (covering label inversions `(1, 0)`,
   `(2, 1)` by path reversal, and `(2, 0)`).
2. **`lapCountLtOne_forbiddenC3`**: for $d = 3k$ ($k \ge 2$) and $1 \le a \le b \le k - 1$, the
   forbidden subtree `(C3)` satisfies $m_{T'}[0,1) = \lceil(3k+1)/3\rceil + 1 = k + 2$ (both
   for $a < b$ and for $a = b$).
-/

public section

namespace Papers.arxiv_2610_06899

open SimpleGraph Finset

/-! ### Private Helpers -/

private lemma lapCountLtOne_bridgeJoin_of_isNonzero_right {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq W] (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [DecidableRel G₂.Adj]
    (v₁ : V) (v₂ : W) (hv₂ : IsNonzeroEigenvalueOneVertex G₂ v₂) :
    lapCountLtOne (bridgeJoin G₁ G₂ v₁ v₂) = lapCountLtOne G₁ + lapCountLtOne G₂ := by
  rw [Iso.lapCountLtOne_eq (bridgeJoinSymmIso G₁ G₂ v₁ v₂),
    lapCountLtOne_bridgeJoin_of_isNonzero G₂ G₁ v₂ v₁ hv₂, add_comm]

private lemma forbiddenC1_adj_iff {k i j : ℕ} (hi : i < 3 * k + 1) (hj : j < 3 * k + 1)
    (u v : Option (Option (Fin (3 * k + 1)))) :
    (forbiddenC1 k i j hi hj).Adj u v ↔
      match u, v with
      | none, some (some b) => b.val = j
      | some (some a), none => a.val = j
      | some none, some (some b) => b.val = i
      | some (some a), some none => a.val = i
      | some (some a), some (some b) => a.val + 1 = b.val ∨ b.val + 1 = a.val
      | _, _ => False := by
  rw [show forbiddenC1 k i j hi hj =
      ((pathGraph (3 * k + 1)).adjoinLeaf ⟨i, hi⟩).adjoinLeaf (some ⟨j, hj⟩) from rfl]
  rcases u with _ | (_ | a) <;> rcases v with _ | (_ | b) <;>
    simp [SimpleGraph.attachLeaf_adj_none_some, SimpleGraph.attachLeaf_adj_some_none,
      SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj, Fin.ext_iff]

private lemma forbiddenF1_adj_iff {k a : ℕ} (ha : 3 * a - 1 < 3 * k + 2)
    (u v : Option (Fin (3 * k + 2))) :
    (forbiddenF1 k a ha).Adj u v ↔
      match u, v with
      | none, some b => b.val = 3 * a - 1
      | some x, none => x.val = 3 * a - 1
      | some x, some y => x.val + 1 = y.val ∨ y.val + 1 = x.val
      | none, none => False := by
  rw [show forbiddenF1 k a ha = (pathGraph (3 * k + 2)).adjoinLeaf ⟨3 * a - 1, ha⟩ from rfl]
  rcases u with _ | x <;> rcases v with _ | y <;>
    simp [SimpleGraph.attachLeaf_adj_none_some, SimpleGraph.attachLeaf_adj_some_none,
      SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj, Fin.ext_iff]

private lemma forbiddenC3_adj_iff {k a b : ℕ} (ha : 3 * a < 3 * k + 1) (hb : 3 * b < 3 * k + 1)
    (u v : Option (Fin (3 * k + 1) ⊕ Fin 2)) :
    (forbiddenC3 k a b ha hb).Adj u v ↔
      match u, v with
      | none, some (Sum.inl y) => y.val = 3 * b
      | some (Sum.inl x), none => x.val = 3 * b
      | some (Sum.inl x), some (Sum.inl y) => x.val + 1 = y.val ∨ y.val + 1 = x.val
      | some (Sum.inl x), some (Sum.inr s) => x.val = 3 * a ∧ s.val = 0
      | some (Sum.inr r), some (Sum.inl y) => y.val = 3 * a ∧ r.val = 0
      | some (Sum.inr r), some (Sum.inr s) => r.val + 1 = s.val ∨ s.val + 1 = r.val
      | _, _ => False := by
  rw [show forbiddenC3 k a b ha hb =
      (bridgeJoin (pathGraph (3 * k + 1)) (pathGraph 2) ⟨3 * a, ha⟩ 0).adjoinLeaf
        (.inl ⟨3 * b, hb⟩) from rfl]
  rcases u with _ | (x | r) <;> rcases v with _ | (y | s) <;>
    simp only [SimpleGraph.adjoinLeaf_def, bridgeJoin_adj_inl_inl,
      bridgeJoin_adj_inl_inr, bridgeJoin_adj_inr_inl,
      bridgeJoin_adj_inr_inr, pathGraph_adj, Sum.inl.injEq, Fin.ext_iff,
      Fin.val_zero, reduceCtorEq, and_comm]

/-! ### 1. Lemma 3.10, Case (C1) (lines 622–641) -/

private def forbiddenC1ReverseEquiv (k : ℕ) :
    Option (Option (Fin (3 * k + 1))) ≃ Option (Option (Fin (3 * k + 1))) where
  toFun := fun
    | none => some none
    | some none => none
    | some (some t) => some (some ⟨3 * k - t.val, by omega⟩)
  invFun := fun
    | none => some none
    | some none => none
    | some (some t) => some (some ⟨3 * k - t.val, by omega⟩)
  left_inv x := by
    rcases x with _ | (_ | t)
    · rfl
    · rfl
    · simp only [Option.some.injEq, Fin.ext_iff]
      have := t.isLt; omega
  right_inv x := by
    rcases x with _ | (_ | t)
    · rfl
    · rfl
    · simp only [Option.some.injEq, Fin.ext_iff]
      have := t.isLt; omega

private def forbiddenC1ReverseIso {k i j : ℕ} (hi : i < 3 * k + 1) (hj : j < 3 * k + 1) :
    forbiddenC1 k i j hi hj ≃g
      forbiddenC1 k (3 * k - j) (3 * k - i) (by omega) (by omega) where
  toEquiv := forbiddenC1ReverseEquiv k
  map_rel_iff' {u v} := by
    change (forbiddenC1 k (3 * k - j) (3 * k - i) (by omega) (by omega)).Adj
      (forbiddenC1ReverseEquiv k u) (forbiddenC1ReverseEquiv k v) ↔
      (forbiddenC1 k i j hi hj).Adj u v
    rw [forbiddenC1_adj_iff, forbiddenC1_adj_iff]
    rcases u with _ | (_ | a) <;> rcases v with _ | (_ | b)
    · simp [forbiddenC1ReverseEquiv]
    · simp [forbiddenC1ReverseEquiv]
    · dsimp only [forbiddenC1ReverseEquiv, Equiv.coe_fn_mk]
      have := b.isLt; omega
    · simp [forbiddenC1ReverseEquiv]
    · simp [forbiddenC1ReverseEquiv]
    · dsimp only [forbiddenC1ReverseEquiv, Equiv.coe_fn_mk]
      have := b.isLt; omega
    · dsimp only [forbiddenC1ReverseEquiv, Equiv.coe_fn_mk]
      have := a.isLt; omega
    · dsimp only [forbiddenC1ReverseEquiv, Equiv.coe_fn_mk]
      have := a.isLt; omega
    · dsimp only [forbiddenC1ReverseEquiv, Equiv.coe_fn_mk]
      have := a.isLt; have := b.isLt; omega

private def forbiddenC1OneZeroEquiv {k i : ℕ} (hi1 : 1 ≤ i) (hi_hi : i ≤ 3 * k)
    (hi3 : i % 3 = 0) :
    Option (Option (Fin (3 * k + 1))) ≃ Fin i ⊕ Option (Fin (3 * (k - i / 3) + 2)) where
  toFun := fun
    | none => Sum.inr none
    | some none => Sum.inr (some ⟨0, by omega⟩)
    | some (some t) =>
      if ht : t.val < i then Sum.inl ⟨t.val, ht⟩
      else Sum.inr (some ⟨t.val - i + 1, by omega⟩)
  invFun := fun
    | Sum.inl s => some (some ⟨s.val, by omega⟩)
    | Sum.inr none => none
    | Sum.inr (some s) =>
      if hs : s.val = 0 then some none
      else some (some ⟨i + s.val - 1, by omega⟩)
  left_inv x := by
    rcases x with _ | (_ | t)
    · rfl
    · simp
    · by_cases ht : t.val < i
      · simp [ht]
      · have hne : t.val - i + 1 ≠ 0 := by omega
        simp only [ht, ↓reduceDIte, hne, Option.some.injEq, Fin.ext_iff]; omega
  right_inv y := by
    rcases y with s | (_ | s)
    · simp [s.isLt]
    · rfl
    · by_cases hs : s.val = 0
      · simp only [hs, ↓reduceDIte, Sum.inr.injEq, Option.some.injEq]; exact Fin.ext hs.symm
      · have hnot : ¬ i + s.val - 1 < i := by omega
        simp only [hs, ↓reduceDIte, hnot, Sum.inr.injEq, Option.some.injEq, Fin.ext_iff]; omega

private def forbiddenC1OneZeroIso {k i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hj_hi : j + 1 ≤ 3 * k)
    (hi3 : i % 3 = 0) (hj3 : j % 3 = 1) (hi : i < 3 * k + 1) (hj : j < 3 * k + 1) :
    forbiddenC1 k i j hi hj ≃g
      bridgeJoin (pathGraph i)
        (forbiddenF1 (k - i / 3) ((j - i + 2) / 3) (by omega))
        ⟨i - 1, by omega⟩ (some ⟨1, by omega⟩) where
  toEquiv := forbiddenC1OneZeroEquiv hi1 (by omega) hi3
  map_rel_iff' {u v} := by
    change (bridgeJoin (pathGraph i) (forbiddenF1 (k - i / 3) ((j - i + 2) / 3) (by omega))
        ⟨i - 1, by omega⟩ (some ⟨1, by omega⟩)).Adj
      (forbiddenC1OneZeroEquiv hi1 (by omega) hi3 u)
      (forbiddenC1OneZeroEquiv hi1 (by omega) hi3 v) ↔
      (forbiddenC1 k i j hi hj).Adj u v
    rw [forbiddenC1_adj_iff]
    rcases u with _ | (_ | a) <;> rcases v with _ | (_ | b)
    · simp [forbiddenC1OneZeroEquiv]
    · simp only [forbiddenC1OneZeroEquiv, Equiv.coe_fn_mk, bridgeJoin_adj_inr_inr,
        forbiddenF1_adj_iff, iff_false]
      omega
    · by_cases hb : b.val < i
      · simp only [forbiddenC1OneZeroEquiv, Equiv.coe_fn_mk, hb, ↓reduceDIte,
          bridgeJoin_adj_inr_inl, reduceCtorEq, false_and, false_iff]
        omega
      · simp only [forbiddenC1OneZeroEquiv, Equiv.coe_fn_mk, hb, ↓reduceDIte,
          bridgeJoin_adj_inr_inr, forbiddenF1_adj_iff]
        omega
    · simp only [forbiddenC1OneZeroEquiv, Equiv.coe_fn_mk, bridgeJoin_adj_inr_inr,
        forbiddenF1_adj_iff, iff_false]
      omega
    · simp [forbiddenC1OneZeroEquiv]
    · by_cases hb : b.val < i
      · simp only [forbiddenC1OneZeroEquiv, Equiv.coe_fn_mk, hb, ↓reduceDIte,
          bridgeJoin_adj_inr_inl, Option.some.injEq, Fin.ext_iff]
        omega
      · simp only [forbiddenC1OneZeroEquiv, Equiv.coe_fn_mk, hb, ↓reduceDIte,
          bridgeJoin_adj_inr_inr, forbiddenF1_adj_iff]
        omega
    · by_cases ha : a.val < i
      · simp only [forbiddenC1OneZeroEquiv, Equiv.coe_fn_mk, ha, ↓reduceDIte,
          bridgeJoin_adj_inl_inr, reduceCtorEq, and_false, false_iff]
        omega
      · simp only [forbiddenC1OneZeroEquiv, Equiv.coe_fn_mk, ha, ↓reduceDIte,
          bridgeJoin_adj_inr_inr, forbiddenF1_adj_iff]
        omega
    · by_cases ha : a.val < i
      · simp only [forbiddenC1OneZeroEquiv, Equiv.coe_fn_mk, ha, ↓reduceDIte,
          bridgeJoin_adj_inl_inr, Option.some.injEq, Fin.ext_iff]
        omega
      · simp only [forbiddenC1OneZeroEquiv, Equiv.coe_fn_mk, ha, ↓reduceDIte,
          bridgeJoin_adj_inr_inr, forbiddenF1_adj_iff]
        omega
    · by_cases ha : a.val < i <;> by_cases hb : b.val < i
      · simp only [forbiddenC1OneZeroEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte,
          bridgeJoin_adj_inl_inl, pathGraph_adj]
      · simp only [forbiddenC1OneZeroEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte,
          bridgeJoin_adj_inl_inr, Option.some.injEq, Fin.ext_iff]
        omega
      · simp only [forbiddenC1OneZeroEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte,
          bridgeJoin_adj_inr_inl, Option.some.injEq, Fin.ext_iff]
        omega
      · simp only [forbiddenC1OneZeroEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte,
          bridgeJoin_adj_inr_inr, forbiddenF1_adj_iff]
        omega

private lemma lapCountLtOne_forbiddenC1_one_zero {k i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j)
    (hj_hi : j + 1 ≤ 3 * k) (hi3 : i % 3 = 0) (hj3 : j % 3 = 1)
    (hi : i < 3 * k + 1) (hj : j < 3 * k + 1) :
    ceilDivThree (3 * k) + 1 ≤ lapCountLtOne (forbiddenC1 k i j hi hj) := by
  have hiso := forbiddenC1OneZeroIso hi1 hij hj_hi hi3 hj3 hi hj
  rw [Iso.lapCountLtOne_eq hiso, lapCountLtOne_bridgeJoin_of_isNonzero _ _ _ _
    (isNonzeroEigenvalueOneVertex_pathGraph_last hi1 ⟨i / 3, by omega⟩),
    lapCountLtOne_pathGraph,
    lapCountLtOne_forbiddenF1 (by omega) (by omega) (by omega),
    ceilDivThree_def, ceilDivThree_def]
  omega

private def c1LeftDomSet (m s : ℕ) : Finset (Fin (3 * m + 1)) :=
  Finset.univ.filter fun t : Fin (3 * m + 1) ↦
    (t.val ≤ 3 * s ∧ t.val % 3 = 0) ∨ (3 * s + 2 ≤ t.val ∧ t.val ≤ 3 * m - 1 ∧ t.val % 3 = 2)

private lemma isDominatingSet_c1LeftDomSet {m s : ℕ} (hs : s + 1 ≤ m) :
    (pathGraph (3 * m + 1)).IsDominatingSet (c1LeftDomSet m s : Set (Fin (3 * m + 1))) := by
  rw [isDominatingSet_iff]
  intro t ht
  simp only [c1LeftDomSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  have ht_le : t.val ≤ 3 * m := by have := t.isLt; omega
  by_cases hlt : t.val ≤ 3 * s + 1
  · have hmod : t.val % 3 = 0 ∨ t.val % 3 = 1 ∨ t.val % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · exact False.elim (ht (Or.inl ⟨by omega, hm0⟩))
    · refine ⟨⟨t.val - 1, by omega⟩, ?_, by simp only [pathGraph_adj]; right; omega⟩
      simp only [c1LeftDomSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      left; omega
    · refine ⟨⟨t.val + 1, by omega⟩, ?_, by simp [pathGraph_adj]⟩
      simp only [c1LeftDomSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      left; omega
  · have hgt : 3 * s + 2 ≤ t.val := by omega
    have hmod : t.val % 3 = 0 ∨ t.val % 3 = 1 ∨ t.val % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · refine ⟨⟨t.val - 1, by omega⟩, ?_, by simp only [pathGraph_adj]; right; omega⟩
      simp only [c1LeftDomSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      right; omega
    · refine ⟨⟨t.val + 1, by omega⟩, ?_, by simp [pathGraph_adj]⟩
      simp only [c1LeftDomSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      right; omega
    · exact False.elim (ht (Or.inr ⟨by omega, by omega, hm2⟩))

private lemma card_c1LeftDomSet {m s : ℕ} (hs : s + 1 ≤ m) :
    (c1LeftDomSet m s).card = m + 1 := by
  let f : Fin (3 * m + 1) → Fin (m + 1) := fun t ↦
    if t.val ≤ 3 * s then ⟨t.val / 3, by omega⟩ else ⟨(t.val + 1) / 3, by omega⟩
  refine Finset.card_bij (fun t _ ↦ f t) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ |>.trans
    (Finset.card_fin (m + 1))
  · intro a ha b hb hab
    simp only [c1LeftDomSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hval := congrArg Fin.val hab
    dsimp only [f] at hval
    split_ifs at hval with ha_le hb_le <;> dsimp only at hval
    · apply Fin.ext
      rcases ha with ⟨_, ha0⟩ | ⟨ha2, _⟩ <;> rcases hb with ⟨_, hb0⟩ | ⟨hb2, _⟩ <;> omega
    · exfalso
      rcases ha with ⟨_, ha0⟩ | ⟨ha2, _⟩ <;> rcases hb with ⟨_, hb0⟩ | ⟨hb2, _⟩ <;> omega
    · exfalso
      rcases ha with ⟨_, ha0⟩ | ⟨ha2, _⟩ <;> rcases hb with ⟨_, hb0⟩ | ⟨hb2, _⟩ <;> omega
    · apply Fin.ext
      rcases ha with ⟨_, ha0⟩ | ⟨ha2, _⟩ <;> rcases hb with ⟨_, hb0⟩ | ⟨hb2, _⟩ <;> omega
  · intro y _
    by_cases hy : y.val ≤ s
    · refine ⟨⟨3 * y.val, by omega⟩, ?_, ?_⟩
      · simp only [c1LeftDomSet, Finset.mem_filter, Finset.mem_univ, true_and]
        left; omega
      · apply Fin.ext; dsimp only [f]; split_ifs <;> dsimp only <;> omega
    · refine ⟨⟨3 * y.val - 1, by omega⟩, ?_, ?_⟩
      · simp only [c1LeftDomSet, Finset.mem_filter, Finset.mem_univ, true_and]
        right; omega
      · apply Fin.ext; dsimp only [f]; split_ifs <;> dsimp only <;> omega

private lemma isMinDominatingSet_c1LeftDomSet {m s : ℕ} (hs : s + 1 ≤ m) :
    (pathGraph (3 * m + 1)).IsMinDominatingSet (c1LeftDomSet m s) := by
  rw [isMinDominatingSet_iff]
  refine ⟨isDominatingSet_c1LeftDomSet hs, ?_⟩
  rw [card_c1LeftDomSet hs, dominationNumber_pathGraph]
  omega

private def forbiddenC1TwoZeroEquiv {k i j : ℕ} (hij : i < j) (hj_hi : j + 1 ≤ 3 * k) :
    Option (Option (Fin (3 * k + 1))) ≃
      (Fin j ⊕ Σ t : Fin j, Fin (if t.val = i then 1 else 0)) ⊕ Fin (3 * k - j + 2) where
  toFun := fun
    | none => Sum.inr ⟨0, by omega⟩
    | some none => Sum.inl (Sum.inr ⟨⟨i, hij⟩, ⟨0, by simp⟩⟩)
    | some (some t) =>
      if ht : t.val < j then Sum.inl (Sum.inl ⟨t.val, ht⟩)
      else Sum.inr ⟨t.val - j + 1, by omega⟩
  invFun := fun
    | Sum.inl (Sum.inl t) => some (some ⟨t.val, by omega⟩)
    | Sum.inl (Sum.inr _) => some none
    | Sum.inr r =>
      if hr : r.val = 0 then none
      else some (some ⟨j + r.val - 1, by omega⟩)
  left_inv x := by
    rcases x with _ | (_ | t)
    · rfl
    · rfl
    · by_cases ht : t.val < j
      · simp [ht]
      · have hne : t.val - j + 1 ≠ 0 := by omega
        simp only [ht, ↓reduceDIte, hne, Option.some.injEq, Fin.ext_iff]; omega
  right_inv y := by
    rcases y with (t | ⟨⟨pv, hpv⟩, ⟨qv, hqv⟩⟩) | r
    · simp [t.isLt]
    · have hpi : pv = i := by
        by_contra hne
        simp [hne] at hqv
      subst hpi
      have hq0 : qv = 0 := by simp at hqv; omega
      subst hq0
      rfl
    · by_cases hr : r.val = 0
      · simp only [hr, ↓reduceDIte, Sum.inr.injEq]; exact Fin.ext hr.symm
      · have hnot : ¬ j + r.val - 1 < j := by omega
        simp only [hr, ↓reduceDIte, hnot, Sum.inr.injEq, Fin.ext_iff]; omega

private def forbiddenC1TwoZeroIso {k i j : ℕ} (hij : i < j) (hj_hi : j + 1 ≤ 3 * k)
    (hi : i < 3 * k + 1) (hj : j < 3 * k + 1) :
    forbiddenC1 k i j hi hj ≃g
      bridgeJoin (attachPendants (pathGraph j) (fun t ↦ if t.val = i then 1 else 0))
        (pathGraph (3 * k - j + 2)) (Sum.inl ⟨j - 1, by omega⟩) ⟨1, by omega⟩ where
  toEquiv := forbiddenC1TwoZeroEquiv hij hj_hi
  map_rel_iff' {u v} := by
    change (bridgeJoin (attachPendants (pathGraph j) (fun t ↦ if t.val = i then 1 else 0))
        (pathGraph (3 * k - j + 2)) (Sum.inl ⟨j - 1, by omega⟩) ⟨1, by omega⟩).Adj
      (forbiddenC1TwoZeroEquiv hij hj_hi u)
      (forbiddenC1TwoZeroEquiv hij hj_hi v) ↔
      (forbiddenC1 k i j hi hj).Adj u v
    rw [forbiddenC1_adj_iff]
    rcases u with _ | (_ | a) <;> rcases v with _ | (_ | b)
    · simp [forbiddenC1TwoZeroEquiv]
    · simp [forbiddenC1TwoZeroEquiv, bridgeJoin_adj_inr_inl]
    · by_cases hb : b.val < j
      · simp only [forbiddenC1TwoZeroEquiv, Equiv.coe_fn_mk, hb, ↓reduceDIte,
          bridgeJoin_adj_inr_inl, Sum.inl.injEq, Fin.ext_iff]
        omega
      · simp only [forbiddenC1TwoZeroEquiv, Equiv.coe_fn_mk, hb, ↓reduceDIte,
          bridgeJoin_adj_inr_inr, pathGraph_adj]
        omega
    · simp [forbiddenC1TwoZeroEquiv, bridgeJoin_adj_inl_inr]
    · simp [forbiddenC1TwoZeroEquiv]
    · by_cases hb : b.val < j
      · simp only [forbiddenC1TwoZeroEquiv, Equiv.coe_fn_mk, hb, ↓reduceDIte,
          bridgeJoin_adj_inl_inl, attachPendants_adj_inr_inl, Fin.ext_iff]
      · simp only [forbiddenC1TwoZeroEquiv, Equiv.coe_fn_mk, hb, ↓reduceDIte,
          bridgeJoin_adj_inl_inr, reduceCtorEq, false_and, false_iff]
        omega
    · by_cases ha : a.val < j
      · simp only [forbiddenC1TwoZeroEquiv, Equiv.coe_fn_mk, ha, ↓reduceDIte,
          bridgeJoin_adj_inl_inr, Sum.inl.injEq, Fin.ext_iff]
        omega
      · simp only [forbiddenC1TwoZeroEquiv, Equiv.coe_fn_mk, ha, ↓reduceDIte,
          bridgeJoin_adj_inr_inr, pathGraph_adj]
        omega
    · by_cases ha : a.val < j
      · simp only [forbiddenC1TwoZeroEquiv, Equiv.coe_fn_mk, ha, ↓reduceDIte,
          bridgeJoin_adj_inl_inl, attachPendants_adj_inl_inr, Fin.ext_iff]
      · simp only [forbiddenC1TwoZeroEquiv, Equiv.coe_fn_mk, ha, ↓reduceDIte,
          bridgeJoin_adj_inr_inl, reduceCtorEq, and_false, false_iff]
        omega
    · by_cases ha : a.val < j <;> by_cases hb : b.val < j
      · simp only [forbiddenC1TwoZeroEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte,
          bridgeJoin_adj_inl_inl, attachPendants_adj_inl_inl,
          pathGraph_adj]
      · simp only [forbiddenC1TwoZeroEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte,
          bridgeJoin_adj_inl_inr, Sum.inl.injEq, Fin.ext_iff]
        omega
      · simp only [forbiddenC1TwoZeroEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte,
          bridgeJoin_adj_inr_inl, Sum.inl.injEq, Fin.ext_iff]
        omega
      · simp only [forbiddenC1TwoZeroEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte,
          bridgeJoin_adj_inr_inr, pathGraph_adj]
        omega

private def attachPendantsCongrFin {m n : ℕ} (h : m = n) (mult₁ : Fin m → ℕ) (mult₂ : Fin n → ℕ)
    (hm : ∀ x : Fin m, mult₁ x = mult₂ (finCongr h x)) :
    attachPendants (pathGraph m) mult₁ ≃g attachPendants (pathGraph n) mult₂ where
  toEquiv := Equiv.sumCongr (finCongr h)
    (Equiv.sigmaCongr (finCongr h) fun x ↦ finCongr (hm x))
  map_rel_iff' := by
    intro x y
    cases x with
    | inl u =>
      cases y with
      | inl v => simp [pathGraph_adj]
      | inr p =>
        change finCongr h u = finCongr h p.1 ↔ u = p.1
        exact (finCongr h).injective.eq_iff
    | inr p =>
      cases y with
      | inl v =>
        change finCongr h v = finCongr h p.1 ↔ v = p.1
        exact (finCongr h).injective.eq_iff
      | inr q => simp

private lemma lapCountLtOne_forbiddenC1_two_zero {k i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j)
    (hj_hi : j + 1 ≤ 3 * k) (hi2 : i % 3 = 2) (hj1 : j % 3 = 1)
    (hi : i < 3 * k + 1) (hj : j < 3 * k + 1) :
    ceilDivThree (3 * k) + 1 ≤ lapCountLtOne (forbiddenC1 k i j hi hj) := by
  let m := (j - 1) / 3
  let s := (i - 2) / 3
  have hm_eq : j = 3 * m + 1 := by dsimp [m]; omega
  have hs_le : s + 1 ≤ m := by dsimp [m, s]; omega
  let mult₁ : Fin j → ℕ := fun t ↦ if t.val = i then 1 else 0
  let mult₂ : Fin (3 * m + 1) → ℕ := fun t ↦ if t.val = i then 1 else 0
  let heq_iso : attachPendants (pathGraph j) mult₁ ≃g
      attachPendants (pathGraph (3 * m + 1)) mult₂ :=
    attachPendantsCongrFin hm_eq mult₁ mult₂ fun x ↦ by simp [mult₁, mult₂]
  have hnz₁ : IsNonzeroEigenvalueOneVertex (attachPendants (pathGraph j) mult₁)
      (Sum.inl ⟨j - 1, by omega⟩) := by
    rw [Iso.isNonzeroEigenvalueOneVertex_iff heq_iso]
    have heq_pt : heq_iso (Sum.inl ⟨j - 1, by omega⟩) =
        Sum.inl ⟨3 * m, Nat.lt_succ_self (3 * m)⟩ := by
      apply congrArg Sum.inl; apply Fin.ext
      change j - 1 = 3 * m
      omega
    rw [heq_pt]
    exact isNonzeroEigenvalueOneVertex_attachPendants_last (d := 3 * m) mult₂
      (p := ⟨i, by omega⟩) (by simp [mult₂])
      (fun t ht ↦ by simp [mult₂, Nat.ne_of_gt ht]) (by change (3 * m - i) % 3 = 1; omega)
  have hleft_lap : lapCountLtOne (attachPendants (pathGraph j) mult₁) = m + 1 := by
    rw [Iso.lapCountLtOne_eq heq_iso,
      lapCountLtOne_attachPendants_pathGraph_eq_ceilDivThree (d := 3 * m)
        (isMinDominatingSet_c1LeftDomSet hs_le) (fun t ht ↦ ?_),
      ceilDivThree_three_mul]
    have hti : t.val = i := by
      by_contra hne
      exact ht (by simp [mult₂, hne])
    refine ⟨?_, by omega, by omega⟩
    simp only [c1LeftDomSet, Finset.mem_filter, Finset.mem_univ, true_and]
    right
    dsimp [s]; omega
  have hiso := forbiddenC1TwoZeroIso hij hj_hi hi hj
  rw [Iso.lapCountLtOne_eq hiso,
    lapCountLtOne_bridgeJoin_of_isNonzero _ _ _ _ hnz₁,
    hleft_lap, lapCountLtOne_pathGraph, ceilDivThree_three_mul]
  omega

/-- **Lemma 3.10, case (C1)** (Section 3.2, lines 622–641):
For $d = 3k$ ($k \ge 2$) and $1 \le i < j \le 3k - 1$ with $\ell(j) < \ell(i)$, the forbidden
subtree `(C1)` satisfies $m_{T'}[0,1) \ge \lceil(d+1)/3\rceil + 1 = k + 2$. -/
theorem ceilDivThree_add_one_le_lapCountLtOne_forbiddenC1 {k i j : ℕ}
    (_hk : 2 ≤ k) (hi1 : 1 ≤ i) (hij : i < j) (hj_hi : j + 1 ≤ 3 * k)
    (hinv : modThreeLabel j < modThreeLabel i)
    (hi : i < 3 * k + 1) (hj : j < 3 * k + 1) :
    ceilDivThree (3 * k) + 1 ≤ lapCountLtOne (forbiddenC1 k i j hi hj) := by
  rw [modThreeLabel_def, modThreeLabel_def] at hinv
  have hi_mod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hj_mod : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hi_mod with hi0 | hi1' | hi2
  · rcases hj_mod with hj0 | hj1 | hj2
    · simp [hi0, hj0] at hinv
    · exact lapCountLtOne_forbiddenC1_one_zero hi1 hij hj_hi hi0 hj1 hi hj
    · simp [hi0, hj2] at hinv
  · simp [hi1'] at hinv
  · rcases hj_mod with hj0 | hj1 | hj2
    · rw [Iso.lapCountLtOne_eq (forbiddenC1ReverseIso hi hj)]
      exact lapCountLtOne_forbiddenC1_one_zero (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    · exact lapCountLtOne_forbiddenC1_two_zero hi1 hij hj_hi hi2 hj1 hi hj
    · simp [hi2, hj2] at hinv

/-! ### 2. Lemma 3.10, Case (C3) (lines 657–670) -/

private def forbiddenC3SplitLtEquiv {k a b : ℕ} (hab : a < b) (hbk : b + 1 ≤ k) :
    Option (Fin (3 * k + 1) ⊕ Fin 2) ≃
      Option (Fin (3 * a + 3)) ⊕
        (Fin (3 * (k - a - 1) + 2) ⊕
          Σ idx : Fin (3 * (k - a - 1) + 2), Fin (if idx.val = 3 * (b - a) - 2 then 1 else 0)) where
  toFun := fun
    | none => Sum.inr (Sum.inr ⟨⟨3 * (b - a) - 2, by omega⟩, ⟨0, by simp⟩⟩)
    | some (Sum.inr r) => if r.val = 0 then Sum.inl (some ⟨1, by omega⟩)
                          else Sum.inl (some ⟨0, by omega⟩)
    | some (Sum.inl t) =>
      if ht1 : t.val ≤ 3 * a then Sum.inl (some ⟨3 * a + 2 - t.val, by omega⟩)
      else if ht2 : t.val = 3 * a + 1 then Sum.inl none
      else Sum.inr (Sum.inl ⟨t.val - (3 * a + 2), by omega⟩)
  invFun := fun
    | Sum.inl none => some (Sum.inl ⟨3 * a + 1, by omega⟩)
    | Sum.inl (some s) =>
      if s.val = 0 then some (Sum.inr 1)
      else if s.val = 1 then some (Sum.inr 0)
      else some (Sum.inl ⟨3 * a + 2 - s.val, by omega⟩)
    | Sum.inr (Sum.inl t) => some (Sum.inl ⟨3 * a + 2 + t.val, by omega⟩)
    | Sum.inr (Sum.inr _) => none
  left_inv x := by
    rcases x with _ | (t | r)
    · rfl
    · by_cases ht1 : t.val ≤ 3 * a
      · have hne0 : 3 * a + 2 - t.val ≠ 0 := by omega
        have hne1 : 3 * a + 2 - t.val ≠ 1 := by omega
        simp only [ht1, ↓reduceDIte, hne0, hne1, ↓reduceIte, Option.some.injEq, Sum.inl.injEq,
          Fin.ext_iff]
        omega
      · by_cases ht2 : t.val = 3 * a + 1
        · simp only [ht1, ↓reduceDIte]
          simp only [ht2, ↓reduceDIte]
          exact congrArg (fun x ↦ some (Sum.inl x)) (Fin.ext ht2.symm)
        · simp only [ht1, ht2, ↓reduceDIte, Option.some.injEq, Sum.inl.injEq, Fin.ext_iff]
          omega
    · fin_cases r <;> simp
  right_inv y := by
    rcases y with (_ | s) | (t | ⟨⟨pv, hpv⟩, ⟨qv, hqv⟩⟩)
    · have hnot : ¬ 3 * a + 1 ≤ 3 * a := by omega
      simp [hnot]
    · by_cases hs0 : s.val = 0
      · simp only [hs0, ↓reduceIte, Fin.val_one, one_ne_zero, Sum.inl.injEq, Option.some.injEq]
        exact Fin.ext hs0.symm
      · by_cases hs1 : s.val = 1
        · simp only [hs0, ↓reduceIte]
          simp only [hs1, ↓reduceIte, Fin.val_zero, Sum.inl.injEq, Option.some.injEq]
          exact Fin.ext hs1.symm
        · have hle : 3 * a + 2 - s.val ≤ 3 * a := by omega
          have hs_lt : s.val < 3 * a + 3 := s.isLt
          simp only [hs0, hs1, ↓reduceIte, hle, ↓reduceDIte, Sum.inl.injEq, Option.some.injEq,
            Fin.ext_iff]
          omega
    · have hnot1 : ¬ 3 * a + 2 + t.val ≤ 3 * a := by omega
      have hnot2 : 3 * a + 2 + t.val ≠ 3 * a + 1 := by omega
      simp only [hnot1, hnot2, ↓reduceDIte, Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]; omega
    · have hp_val : pv = 3 * (b - a) - 2 := by
        by_contra hne
        simp [hne] at hqv
      subst hp_val
      have hq0 : qv = 0 := by simp at hqv; omega
      subst hq0
      rfl

private def forbiddenC3SplitLtIso {k a b : ℕ} (ha1 : 1 ≤ a) (hab : a < b) (hbk : b + 1 ≤ k)
    (ha : 3 * a < 3 * k + 1) (hb : 3 * b < 3 * k + 1) :
    forbiddenC3 k a b ha hb ≃g
      bridgeJoin ((pathGraph (3 * a + 3)).adjoinLeaf ⟨2, by omega⟩)
        (attachPendants (pathGraph (3 * (k - a - 1) + 2))
          (fun idx ↦ if idx.val = 3 * (b - a) - 2 then 1 else 0))
        none (Sum.inl ⟨0, by omega⟩) where
  toEquiv := forbiddenC3SplitLtEquiv hab hbk
  map_rel_iff' {u v} := by
    change (bridgeJoin ((pathGraph (3 * a + 3)).adjoinLeaf ⟨2, by omega⟩)
        (attachPendants (pathGraph (3 * (k - a - 1) + 2))
          (fun idx ↦ if idx.val = 3 * (b - a) - 2 then 1 else 0))
        none (Sum.inl ⟨0, by omega⟩)).Adj
      (forbiddenC3SplitLtEquiv hab hbk u) (forbiddenC3SplitLtEquiv hab hbk v) ↔
      (forbiddenC3 k a b ha hb).Adj u v
    rw [forbiddenC3_adj_iff]
    rcases u with _ | (i | r₁) <;> rcases v with _ | (j | r₂)
    · simp [forbiddenC3SplitLtEquiv]
    · by_cases hj1 : j.val ≤ 3 * a
      · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hj1, ↓reduceDIte,
          bridgeJoin_adj_inr_inl, reduceCtorEq, false_and, false_iff]
        omega
      · by_cases hj2 : j.val = 3 * a + 1
        · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hj1, ↓reduceDIte]
          simp only [hj2, ↓reduceDIte, bridgeJoin_adj_inr_inl, reduceCtorEq,
            false_and, false_iff]
          omega
        · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hj1, hj2, ↓reduceDIte,
            bridgeJoin_adj_inr_inr, attachPendants_adj_inr_inl,
            Fin.ext_iff]
          omega
    · fin_cases r₂ <;> simp [forbiddenC3SplitLtEquiv, bridgeJoin_adj_inr_inl]
    · by_cases hi1 : i.val ≤ 3 * a
      · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hi1, ↓reduceDIte,
          bridgeJoin_adj_inl_inr, reduceCtorEq, and_false, false_iff]
        omega
      · by_cases hi2 : i.val = 3 * a + 1
        · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hi1, ↓reduceDIte]
          simp only [hi2, ↓reduceDIte, bridgeJoin_adj_inl_inr, reduceCtorEq,
            and_false, false_iff]
          omega
        · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hi1, hi2, ↓reduceDIte,
            bridgeJoin_adj_inr_inr, attachPendants_adj_inl_inr,
            Fin.ext_iff]
          omega
    · by_cases hi1 : i.val ≤ 3 * a <;> by_cases hj1 : j.val ≤ 3 * a
      · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hi1, hj1, ↓reduceDIte,
          bridgeJoin_adj_inl_inl, SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj]
        omega
      · by_cases hj2 : j.val = 3 * a + 1
        · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hi1, hj1, ↓reduceDIte]
          simp only [hj2, ↓reduceDIte, bridgeJoin_adj_inl_inl,
            SimpleGraph.attachLeaf_adj_some_none, Fin.ext_iff]
          omega
        · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hi1, hj1, hj2, ↓reduceDIte,
            bridgeJoin_adj_inl_inr, reduceCtorEq, false_and, false_iff]
          omega
      · by_cases hi2 : i.val = 3 * a + 1
        · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hi1, hj1, ↓reduceDIte]
          simp only [hi2, ↓reduceDIte, bridgeJoin_adj_inl_inl,
            SimpleGraph.attachLeaf_adj_none_some, Fin.ext_iff]
          omega
        · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hi1, hi2, hj1, ↓reduceDIte,
            bridgeJoin_adj_inr_inl, reduceCtorEq, and_false, false_iff]
          omega
      · by_cases hi2 : i.val = 3 * a + 1 <;> by_cases hj2 : j.val = 3 * a + 1
        · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hi1, hj1, ↓reduceDIte]
          simp [hi2, hj2]
        · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hi1, hj1, ↓reduceDIte]
          simp only [hi2, hj2, ↓reduceDIte, bridgeJoin_adj_inl_inr, Sum.inl.injEq,
            Fin.ext_iff, true_and]
          omega
        · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hi1, hj1, ↓reduceDIte]
          simp only [hi2, hj2, ↓reduceDIte, bridgeJoin_adj_inr_inl, Sum.inl.injEq,
            Fin.ext_iff, and_true]
          omega
        · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hi1, hi2, hj1, hj2, ↓reduceDIte,
            bridgeJoin_adj_inr_inr, attachPendants_adj_inl_inl,
            pathGraph_adj]
          omega
    · fin_cases r₂ <;> by_cases hi1 : i.val ≤ 3 * a
      · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hi1, ↓reduceDIte, ↓reduceIte,
          bridgeJoin_adj_inl_inl, SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj,
          Fin.isValue, and_true]
        omega
      · by_cases hi2 : i.val = 3 * a + 1
        · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hi1, ↓reduceDIte]
          simp only [hi2, ↓reduceDIte, ↓reduceIte, bridgeJoin_adj_inl_inl,
            SimpleGraph.attachLeaf_adj_none_some, Fin.ext_iff, and_true]
          omega
        · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hi1, hi2, ↓reduceDIte, ↓reduceIte,
            bridgeJoin_adj_inr_inl, Fin.isValue, reduceCtorEq, and_false, false_iff,
            and_true]
          omega
      · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hi1, ↓reduceDIte, one_ne_zero,
          ↓reduceIte, bridgeJoin_adj_inl_inl, SimpleGraph.attachLeaf_adj_some_some,
          pathGraph_adj, Fin.isValue, and_false, iff_false]
        omega
      · by_cases hi2 : i.val = 3 * a + 1
        · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hi1, ↓reduceDIte]
          simp only [hi2, ↓reduceDIte, one_ne_zero, ↓reduceIte,
            bridgeJoin_adj_inl_inl, SimpleGraph.attachLeaf_adj_none_some, Fin.ext_iff,
            and_false, iff_false]
          omega
        · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hi1, hi2, ↓reduceDIte, one_ne_zero,
            ↓reduceIte, bridgeJoin_adj_inr_inl, Fin.isValue, reduceCtorEq, and_false]
    · fin_cases r₁ <;> simp [forbiddenC3SplitLtEquiv, bridgeJoin_adj_inl_inr]
    · fin_cases r₁ <;> by_cases hj1 : j.val ≤ 3 * a
      · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hj1, ↓reduceDIte, ↓reduceIte,
          bridgeJoin_adj_inl_inl, SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj,
          Fin.isValue, and_true]
        omega
      · by_cases hj2 : j.val = 3 * a + 1
        · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hj1, ↓reduceDIte]
          simp only [hj2, ↓reduceDIte, ↓reduceIte, bridgeJoin_adj_inl_inl,
            SimpleGraph.attachLeaf_adj_some_none, Fin.ext_iff, and_true]
          omega
        · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hj1, hj2, ↓reduceDIte, ↓reduceIte,
            bridgeJoin_adj_inl_inr, Fin.isValue, reduceCtorEq, false_and, false_iff]
          omega
      · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hj1, ↓reduceDIte, one_ne_zero,
          ↓reduceIte, bridgeJoin_adj_inl_inl, SimpleGraph.attachLeaf_adj_some_some,
          pathGraph_adj, Fin.isValue, and_false, iff_false]
        omega
      · by_cases hj2 : j.val = 3 * a + 1
        · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hj1, ↓reduceDIte]
          simp only [hj2, ↓reduceDIte, one_ne_zero, ↓reduceIte,
            bridgeJoin_adj_inl_inl, SimpleGraph.attachLeaf_adj_some_none, Fin.ext_iff,
            and_false, iff_false]
          omega
        · simp only [forbiddenC3SplitLtEquiv, Equiv.coe_fn_mk, hj1, hj2, ↓reduceDIte, one_ne_zero,
            ↓reduceIte, bridgeJoin_adj_inl_inr, Fin.isValue, reduceCtorEq, false_and,
            false_iff]
          omega
    · fin_cases r₁ <;> fin_cases r₂ <;>
        simp [forbiddenC3SplitLtEquiv, bridgeJoin_adj_inl_inl,
          SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj]

private def forbiddenC3SplitEqEquiv (k a : ℕ) (hak : a + 1 ≤ k) :
    Option (Fin (3 * k + 1) ⊕ Fin 2) ≃ Fin (3 * a) ⊕ Option (Fin (3 * (k - a) + 3)) where
  toFun := fun
    | none => Sum.inr none
    | some (Sum.inr r) => if r.val = 0 then Sum.inr (some ⟨1, by omega⟩)
                          else Sum.inr (some ⟨0, by omega⟩)
    | some (Sum.inl t) =>
      if ht : t.val < 3 * a then Sum.inl ⟨t.val, ht⟩
      else Sum.inr (some ⟨t.val - 3 * a + 2, by omega⟩)
  invFun := fun
    | Sum.inl s => some (Sum.inl ⟨s.val, by omega⟩)
    | Sum.inr none => none
    | Sum.inr (some r) =>
      if r.val = 0 then some (Sum.inr 1)
      else if r.val = 1 then some (Sum.inr 0)
      else some (Sum.inl ⟨3 * a + (r.val - 2), by omega⟩)
  left_inv x := by
    rcases x with _ | (t | r)
    · rfl
    · by_cases ht : t.val < 3 * a
      · simp [ht]
      · have hne0 : t.val - 3 * a + 2 ≠ 0 := by omega
        have hne1 : t.val - 3 * a + 2 ≠ 1 := by omega
        simp only [ht, ↓reduceDIte, hne0, hne1, ↓reduceIte, Option.some.injEq, Sum.inl.injEq,
          Fin.ext_iff]
        have := t.isLt; omega
    · fin_cases r <;> simp
  right_inv y := by
    rcases y with s | (_ | r)
    · simp [s.isLt]
    · rfl
    · by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceIte, Fin.val_one, one_ne_zero, Sum.inr.injEq, Option.some.injEq]
        exact Fin.ext hr0.symm
      · by_cases hr1 : r.val = 1
        · simp only [hr0, ↓reduceIte]
          simp only [hr1, ↓reduceIte, Fin.val_zero, Sum.inr.injEq, Option.some.injEq]
          exact Fin.ext hr1.symm
        · have hnot : ¬ 3 * a + (r.val - 2) < 3 * a := by omega
          have hr_lt := r.isLt
          simp only [hr0, hr1, ↓reduceIte, hnot, ↓reduceDIte, Sum.inr.injEq, Option.some.injEq,
            Fin.ext_iff]
          omega

private def forbiddenC3SplitEqIso {k a : ℕ} (ha1 : 1 ≤ a) (hak : a + 1 ≤ k)
    (ha : 3 * a < 3 * k + 1) :
    forbiddenC3 k a a ha ha ≃g
      bridgeJoin (pathGraph (3 * a)) ((pathGraph (3 * (k - a) + 3)).adjoinLeaf ⟨2, by omega⟩)
        ⟨3 * a - 1, by omega⟩ (some ⟨2, by omega⟩) where
  toEquiv := forbiddenC3SplitEqEquiv k a hak
  map_rel_iff' {u v} := by
    change (bridgeJoin (pathGraph (3 * a)) ((pathGraph (3 * (k - a) + 3)).adjoinLeaf ⟨2, by omega⟩)
        ⟨3 * a - 1, by omega⟩ (some ⟨2, by omega⟩)).Adj
      (forbiddenC3SplitEqEquiv k a hak u) (forbiddenC3SplitEqEquiv k a hak v) ↔
      (forbiddenC3 k a a ha ha).Adj u v
    rw [forbiddenC3_adj_iff]
    rcases u with _ | (i | r₁) <;> rcases v with _ | (j | r₂)
    · simp [forbiddenC3SplitEqEquiv]
    · by_cases hj : j.val < 3 * a
      · simp only [forbiddenC3SplitEqEquiv, Equiv.coe_fn_mk, hj, ↓reduceDIte,
          bridgeJoin_adj_inr_inl, reduceCtorEq, false_and, false_iff]
        omega
      · simp only [forbiddenC3SplitEqEquiv, Equiv.coe_fn_mk, hj, ↓reduceDIte,
          bridgeJoin_adj_inr_inr, SimpleGraph.attachLeaf_adj_none_some, Fin.ext_iff]
        omega
    · fin_cases r₂ <;> simp [forbiddenC3SplitEqEquiv, bridgeJoin_adj_inr_inr,
        SimpleGraph.attachLeaf_adj_none_some]
    · by_cases hi : i.val < 3 * a
      · simp only [forbiddenC3SplitEqEquiv, Equiv.coe_fn_mk, hi, ↓reduceDIte,
          bridgeJoin_adj_inl_inr, reduceCtorEq, and_false, false_iff]
        omega
      · simp only [forbiddenC3SplitEqEquiv, Equiv.coe_fn_mk, hi, ↓reduceDIte,
          bridgeJoin_adj_inr_inr, SimpleGraph.attachLeaf_adj_some_none, Fin.ext_iff]
        omega
    · by_cases hi : i.val < 3 * a <;> by_cases hj : j.val < 3 * a
      · simp only [forbiddenC3SplitEqEquiv, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte,
          bridgeJoin_adj_inl_inl, pathGraph_adj]
      · simp only [forbiddenC3SplitEqEquiv, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte,
          bridgeJoin_adj_inl_inr, Option.some.injEq, Fin.ext_iff]
        omega
      · simp only [forbiddenC3SplitEqEquiv, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte,
          bridgeJoin_adj_inr_inl, Option.some.injEq, Fin.ext_iff]
        omega
      · simp only [forbiddenC3SplitEqEquiv, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte,
          bridgeJoin_adj_inr_inr, SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj]
        omega
    · fin_cases r₂ <;> by_cases hi : i.val < 3 * a
      · simp only [forbiddenC3SplitEqEquiv, Equiv.coe_fn_mk, hi, ↓reduceDIte, ↓reduceIte,
          bridgeJoin_adj_inl_inr, Option.some.injEq, Fin.ext_iff, Fin.isValue,
          and_true]
        omega
      · simp only [forbiddenC3SplitEqEquiv, Equiv.coe_fn_mk, hi, ↓reduceDIte, ↓reduceIte,
          bridgeJoin_adj_inr_inr, SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj,
          Fin.isValue, and_true]
        omega
      · simp only [forbiddenC3SplitEqEquiv, Equiv.coe_fn_mk, hi, ↓reduceDIte, one_ne_zero,
          ↓reduceIte, bridgeJoin_adj_inl_inr, Option.some.injEq, Fin.ext_iff,
          Fin.isValue, and_false, iff_false]
        omega
      · simp only [forbiddenC3SplitEqEquiv, Equiv.coe_fn_mk, hi, ↓reduceDIte, one_ne_zero,
          ↓reduceIte, bridgeJoin_adj_inr_inr, SimpleGraph.attachLeaf_adj_some_some,
          pathGraph_adj, Fin.isValue, and_false, iff_false]
        omega
    · fin_cases r₁ <;> simp [forbiddenC3SplitEqEquiv, bridgeJoin_adj_inr_inr,
        SimpleGraph.attachLeaf_adj_some_none]
    · fin_cases r₁ <;> by_cases hj : j.val < 3 * a
      · simp only [forbiddenC3SplitEqEquiv, Equiv.coe_fn_mk, hj, ↓reduceDIte, ↓reduceIte,
          bridgeJoin_adj_inr_inl, Option.some.injEq, Fin.ext_iff, Fin.isValue,
          and_true]
        omega
      · simp only [forbiddenC3SplitEqEquiv, Equiv.coe_fn_mk, hj, ↓reduceDIte, ↓reduceIte,
          bridgeJoin_adj_inr_inr, SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj,
          Fin.isValue, and_true]
        omega
      · simp only [forbiddenC3SplitEqEquiv, Equiv.coe_fn_mk, hj, ↓reduceDIte, one_ne_zero,
          ↓reduceIte, bridgeJoin_adj_inr_inl, Option.some.injEq, Fin.ext_iff,
          Fin.isValue, and_false, iff_false]
        omega
      · simp only [forbiddenC3SplitEqEquiv, Equiv.coe_fn_mk, hj, ↓reduceDIte, one_ne_zero,
          ↓reduceIte, bridgeJoin_adj_inr_inr, SimpleGraph.attachLeaf_adj_some_some,
          pathGraph_adj, Fin.isValue, and_false, iff_false]
        omega
    · fin_cases r₁ <;> fin_cases r₂ <;>
        simp [forbiddenC3SplitEqEquiv, bridgeJoin_adj_inr_inr,
          SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj]

/-- **Lemma 3.10, case (C3)** (Section 3.2, lines 657–670):
For $d = 3k$ ($k \ge 2$) and $1 \le a \le b \le k - 1$, the forbidden subtree `(C3)` satisfies
$m_{T'}[0,1) = \lceil(d+1)/3\rceil + 1 = k + 2$. -/
theorem lapCountLtOne_forbiddenC3 {k a b : ℕ} (_hk : 2 ≤ k) (ha1 : 1 ≤ a) (hab : a ≤ b)
    (hbk : b + 1 ≤ k) (ha : 3 * a < 3 * k + 1) (hb : 3 * b < 3 * k + 1) :
    lapCountLtOne (forbiddenC3 k a b ha hb) = ceilDivThree (3 * k) + 1 := by
  by_cases hlt : a < b
  · let k₂ := k - a - 1
    let mult₂ : Fin (3 * k₂ + 2) → ℕ := fun idx ↦ if idx.val = 3 * (b - a) - 2 then 1 else 0
    have hnz₂ : IsNonzeroEigenvalueOneVertex (attachPendants (pathGraph (3 * k₂ + 2)) mult₂)
        (Sum.inl ⟨0, Nat.succ_pos _⟩) :=
      isNonzeroEigenvalueOneVertex_attachPendants_zero mult₂
        (p := ⟨3 * (b - a) - 2, by omega⟩) (by simp [mult₂])
        (fun idx hidx ↦ by simp [mult₂, Nat.ne_of_lt hidx])
        (by change (3 * (b - a) - 2) % 3 = 1; omega)
    have hright_lap : lapCountLtOne (attachPendants (pathGraph (3 * k₂ + 2)) mult₂) = k - a := by
      have hmin := isMinDominatingSet_admissibleSetD1 (k := k₂) (s := k₂) (by omega) le_rfl
      rw [lapCountLtOne_attachPendants_pathGraph_eq_ceilDivThree (d := 3 * k₂ + 1) hmin,
        ceilDivThree_three_mul_add_one]
      · omega
      · intro idx hidx
        have hval : idx.val = 3 * (b - a) - 2 := by
          by_contra hne
          exact hidx (by simp [mult₂, hne])
        refine ⟨?_, by omega, by omega⟩
        rw [mem_admissibleSetD1]
        left
        omega
    rw [Iso.lapCountLtOne_eq (forbiddenC3SplitLtIso ha1 hlt hbk ha hb),
      lapCountLtOne_bridgeJoin_of_isNonzero_right _ _ _ _ hnz₂,
      lapCountLtOne_adjoinLeaf_pathGraph_wrong_pos (d := 3 * a + 2) (p := 2)
        (by omega) (by omega) (by omega) (by omega),
      hright_lap, ceilDivThree_three_mul]
    omega
  · obtain rfl : a = b := by omega
    rw [Iso.lapCountLtOne_eq (forbiddenC3SplitEqIso ha1 hbk ha),
      lapCountLtOne_bridgeJoin_of_isNonzero _ _ _ _
        (isNonzeroEigenvalueOneVertex_pathGraph_last (by omega) ⟨a, rfl⟩),
      lapCountLtOne_pathGraph,
      lapCountLtOne_adjoinLeaf_pathGraph_wrong_pos (d := 3 * (k - a) + 2) (p := 2)
        (by omega) (by omega) (by omega) (by omega),
      ceilDivThree_three_mul]
    omega

end Papers.arxiv_2610_06899
