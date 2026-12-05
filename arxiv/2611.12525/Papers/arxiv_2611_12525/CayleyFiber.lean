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

public import Papers.arxiv_2611_12525.CayleyTree

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity

/-!
# Plane-to-Cayley Tree Fiber and Multiplicity Identity

This module formalizes `treeOutDegFactProd` and the exact factorial-weighted bijection
(`sum_plane_outDegFact_inv_eq_cayley` and `sum_plane_outDegFact_inv_eq_cayley_ennreal`)
between `SEmbeddedPlaneTrees S x` and `SEmbeddedCayleyTrees S (N + 1) x` (Section 5 of
`arXiv:2611.12525v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2611_12525

open Finset
open scoped BigOperators ENNReal

/-! ### 1. Out-degree factorial products and preorder vertex-ID assignment -/

mutual
  /-- Product of `cs.length!` over all vertices of `t : OrderedTree ℤ`. -/
  def treeOutDegFactProd : OrderedTree ℤ → ℕ
    | .node _ cs => cs.length.factorial * treeOutDegFactProdList cs

  /-- Helper multiplying `treeOutDegFactProd` over a list of child subtrees. -/
  def treeOutDegFactProdList : List (OrderedTree ℤ) → ℕ
    | [] => 1
    | c :: cs => treeOutDegFactProd c * treeOutDegFactProdList cs
end

private theorem treeOutDegFactProdList_eq_prod (cs : List (OrderedTree ℤ)) :
    treeOutDegFactProdList cs = (cs.map treeOutDegFactProd).prod := by
  induction cs with
  | nil => simp [treeOutDegFactProdList]
  | cons c cs ih => simp [treeOutDegFactProdList, ih]

@[simp, grind =]
theorem treeOutDegFactProd_node (l : ℤ) (cs : List (OrderedTree ℤ)) :
    treeOutDegFactProd (.node l cs) =
      cs.length.factorial * (cs.map treeOutDegFactProd).prod := by
  rw [treeOutDegFactProd, treeOutDegFactProdList_eq_prod]

theorem treeOutDegFactProd_pos (t : OrderedTree ℤ) : 0 < treeOutDegFactProd t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [treeOutDegFactProd_node]; refine Nat.mul_pos (Nat.factorial_pos _) ?_
    induction cs with
    | nil => simp
    | cons c cs ihcs =>
      simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_pos (ih c List.mem_cons_self)
        (ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd))

mutual
  private def mapTree {α β : Type*} (f : α → β) : OrderedTree α → OrderedTree β
    | .node a cs => .node (f a) (mapTreeList f cs)

  private def mapTreeList {α β : Type*} (f : α → β) :
      List (OrderedTree α) → List (OrderedTree β)
    | [] => []
    | c :: cs => mapTree f c :: mapTreeList f cs
end

private theorem mapTreeList_eq_map {α β : Type*} (f : α → β) (cs : List (OrderedTree α)) :
    mapTreeList f cs = cs.map (mapTree f) := by
  induction cs with | nil => rfl | cons c cs ih => simp [mapTreeList, ih]

private theorem mapTree_node {α β : Type*} (f : α → β) (a : α) (cs : List (OrderedTree α)) :
    mapTree f (.node a cs) = .node (f a) (cs.map (mapTree f)) := by
  rw [mapTree, mapTreeList_eq_map]

private theorem numVertices_mapTree {α β : Type*} (f : α → β) (t : OrderedTree α) :
    numVertices (mapTree f t) = numVertices t := by
  induction t using OrderedTree.ind with
  | node a cs ih =>
    rw [mapTree_node, numVertices_node, numVertices_node, List.map_map]
    exact congrArg (1 + ·) (congrArg List.sum (List.map_congr_left ih))

private theorem preorder_mapTree {α β : Type*} (f : α → β) (t : OrderedTree α) :
    preorder (mapTree f t) = (preorder t).map f := by
  induction t using OrderedTree.ind with
  | node a cs ih =>
    rw [mapTree_node, preorder_node, preorder_node, List.map_cons, List.map_flatten,
      List.map_map, List.map_map]
    exact congrArg (f a :: ·) (congrArg List.flatten (List.map_congr_left ih))

private theorem mapTree_label {α β : Type*} (f : α → β) (t : OrderedTree α) :
    (mapTree f t).label = f t.label := by cases t; simp [mapTree_node]

mutual
  private def attachIDsAux {n : ℕ} (g : ℕ → Fin n) : OrderedTree ℤ → OrderedTree (Fin n)
    | .node _ cs => .node (g 0) (attachIDsList g 1 cs)

  private def attachIDsList {n : ℕ} (g : ℕ → Fin n) (off : ℕ) :
      List (OrderedTree ℤ) → List (OrderedTree (Fin n))
    | [] => []
    | c :: cs =>
      attachIDsAux (fun k ↦ g (off + k)) c :: attachIDsList g (off + numVertices c) cs
end

private theorem list_ofFn_append {α : Type*} {a b : ℕ} (f : ℕ → α) :
    (List.ofFn fun i : Fin a ↦ f i.1) ++ (List.ofFn fun j : Fin b ↦ f (a + j.1)) =
      List.ofFn fun k : Fin (a + b) ↦ f k.1 := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  simp only [List.length_append, List.length_ofFn] at hk₁
  by_cases hka : k < a
  · rw [List.getElem_append_left (by simp [hka])]; simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp [Nat.add_sub_cancel' (Nat.le_of_not_lt hka)]

private theorem list_cons_ofFn {α : Type*} {a : ℕ} (f : ℕ → α) :
    f 0 :: (List.ofFn fun i : Fin a ↦ f (1 + i.1)) =
      List.ofFn fun i : Fin (1 + a) ↦ f i.1 := by
  refine List.ext_getElem (by simp; omega) fun k hk₁ hk₂ ↦ ?_
  cases k with | zero => simp | succ _ => simp [Nat.add_comm]

private theorem attachIDsList_preorder {n : ℕ} (g : ℕ → Fin n) (off : ℕ)
    (cs : List (OrderedTree ℤ)) (ih : ∀ c ∈ cs, ∀ h : ℕ → Fin n,
      preorder (attachIDsAux h c) = List.ofFn fun i : Fin (numVertices c) ↦ h i.1) :
    ((attachIDsList g off cs).map preorder).flatten =
      List.ofFn fun i : Fin (cs.map numVertices).sum ↦ g (off + i.1) := by
  induction cs generalizing off with
  | nil => simp [attachIDsList]
  | cons c cs ihcs =>
    simp only [attachIDsList, List.map_cons, List.flatten_cons, List.sum_cons]
    rw [ih c List.mem_cons_self _, ihcs (off + numVertices c)
      fun d hd ↦ ih d (List.mem_cons_of_mem c hd)]
    have hfun : (fun j : Fin (cs.map numVertices).sum ↦ g (off + numVertices c + j.1)) =
        fun j : Fin (cs.map numVertices).sum ↦ g (off + (numVertices c + j.1)) := by
      funext j; simp [Nat.add_assoc]
    rw [hfun]; exact list_ofFn_append (fun k ↦ g (off + k))

private theorem preorder_attachIDsAux {n : ℕ} (g : ℕ → Fin n) (t : OrderedTree ℤ) :
    preorder (attachIDsAux g t) = List.ofFn fun i : Fin (numVertices t) ↦ g i.1 := by
  induction t using OrderedTree.ind generalizing g with
  | node l cs ih =>
    rw [attachIDsAux, preorder_node, numVertices_node, attachIDsList_preorder g 1 cs ih]
    exact list_cons_ofFn g

private theorem length_map_preorder_flatten {α : Type*} (cs : List (OrderedTree α)) :
    ((cs.map preorder).flatten).length = (cs.map numVertices).sum := by
  rw [List.length_flatten, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun c _ ↦ length_preorder c)

private theorem attachIDsList_mapTree {n : ℕ} (ℓ : Fin n → ℤ) (g : ℕ → Fin n)
    (off : ℕ) (cs : List (OrderedTree ℤ))
    (ih : ∀ c ∈ cs, ∀ h : ℕ → Fin n,
      (∀ i : Fin (numVertices c),
        ℓ (h i.1) = (preorder c)[i.1]'(by rw [length_preorder]; exact i.2)) →
      mapTree ℓ (attachIDsAux h c) = c)
    (hpre : ∀ i : Fin (cs.map numVertices).sum, ℓ (g (off + i.1)) =
      ((cs.map preorder).flatten)[i.1]'(by rw [length_map_preorder_flatten]; exact i.2)) :
    (attachIDsList g off cs).map (mapTree ℓ) = cs := by
  induction cs generalizing off with
  | nil => simp [attachIDsList]
  | cons c cs ihcs =>
    simp only [attachIDsList, List.map_cons]; have hlen_c := length_preorder c
    refine congrArg₂ List.cons (ih c List.mem_cons_self _ fun i ↦ ?_)
      (ihcs (off + numVertices c) (fun d hd ↦ ih d (List.mem_cons_of_mem c hd)) fun j ↦ ?_)
    · have hi := hpre ⟨i.1, by simp; omega⟩; simp only [List.map_cons, List.flatten_cons] at hi
      rwa [List.getElem_append_left (by rw [hlen_c]; exact i.2)] at hi
    · have hj := hpre ⟨numVertices c + j.1, by simp⟩
      simp only [List.map_cons, List.flatten_cons] at hj
      rw [List.getElem_append_right (by rw [hlen_c]; exact Nat.le_add_right _ _)] at hj
      have hsub : numVertices c + j.1 - (preorder c).length = j.1 := by rw [hlen_c]; omega
      simpa only [hsub, ← Nat.add_assoc] using hj

private theorem mapTree_attachIDsAux {n : ℕ} (ℓ : Fin n → ℤ) (g : ℕ → Fin n)
    (t : OrderedTree ℤ)
    (hpre : ∀ i : Fin (numVertices t),
      ℓ (g i.1) = (preorder t)[i.1]'(by rw [length_preorder]; exact i.2)) :
    mapTree ℓ (attachIDsAux g t) = t := by
  induction t using OrderedTree.ind generalizing g with
  | node l cs ih =>
    rw [attachIDsAux, mapTree_node]
    refine congrArg₂ OrderedTree.node
      (by simpa [preorder_node] using hpre ⟨0, one_le_numVertices _⟩)
      (attachIDsList_mapTree ℓ g 1 cs ih fun i ↦ ?_)
    have hi := hpre ⟨1 + i.1, by rw [numVertices_node]; omega⟩
    simp only [preorder_node] at hi; simpa [Nat.add_comm] using hi

private theorem attachIDsList_mapTree_inv {n : ℕ} (ℓ : Fin n → ℤ) (g : ℕ → Fin n)
    (off : ℕ) (cs : List (OrderedTree (Fin n)))
    (ih : ∀ c ∈ cs, ∀ h : ℕ → Fin n,
      (∀ i : Fin (numVertices c),
        h i.1 = (preorder c)[i.1]'(by rw [length_preorder]; exact i.2)) →
      attachIDsAux h (mapTree ℓ c) = c)
    (hpre : ∀ i : Fin (cs.map numVertices).sum, g (off + i.1) =
      ((cs.map preorder).flatten)[i.1]'(by rw [length_map_preorder_flatten]; exact i.2)) :
    attachIDsList g off (cs.map (mapTree ℓ)) = cs := by
  induction cs generalizing off with
  | nil => simp [attachIDsList]
  | cons c cs ihcs =>
    simp only [List.map_cons, attachIDsList, numVertices_mapTree]; have hlen_c := length_preorder c
    refine congrArg₂ List.cons (ih c List.mem_cons_self _ fun i ↦ ?_)
      (ihcs (off + numVertices c) (fun d hd ↦ ih d (List.mem_cons_of_mem c hd)) fun j ↦ ?_)
    · have hi := hpre ⟨i.1, by simp; omega⟩; simp only [List.map_cons, List.flatten_cons] at hi
      rwa [List.getElem_append_left (by rw [hlen_c]; exact i.2)] at hi
    · have hj := hpre ⟨numVertices c + j.1, by simp⟩
      simp only [List.map_cons, List.flatten_cons] at hj
      rw [List.getElem_append_right (by rw [hlen_c]; exact Nat.le_add_right _ _)] at hj
      have hsub : numVertices c + j.1 - (preorder c).length = j.1 := by rw [hlen_c]; omega
      simpa only [hsub, ← Nat.add_assoc] using hj

private theorem attachIDsAux_mapTree {n : ℕ} (ℓ : Fin n → ℤ) (g : ℕ → Fin n)
    (T : OrderedTree (Fin n))
    (hpre : ∀ i : Fin (numVertices T),
      g i.1 = (preorder T)[i.1]'(by rw [length_preorder]; exact i.2)) :
    attachIDsAux g (mapTree ℓ T) = T := by
  induction T using OrderedTree.ind generalizing g with
  | node r cs ih =>
    rw [mapTree_node, attachIDsAux]
    refine congrArg₂ OrderedTree.node
      (by simpa [preorder_node] using hpre ⟨0, one_le_numVertices _⟩)
      (attachIDsList_mapTree_inv ℓ g 1 cs ih fun i ↦ ?_)
    have hi := hpre ⟨1 + i.1, by rw [numVertices_node]; omega⟩
    simp only [preorder_node] at hi; simpa [Nat.add_comm] using hi

private abbrev ValidIDTree (n : ℕ) : Type :=
  {T : OrderedTree (Fin n) // (preorder T).Nodup ∧ (preorder T).length = n}

private noncomputable def preorderEquivOfValidIDTree {n : ℕ} (T : ValidIDTree n) :
    Fin (numVertices T.1) ≃ Fin n :=
  let φ : Fin (numVertices T.1) → Fin n := fun i ↦
    (preorder T.1)[i.1]'(by rw [length_preorder]; exact i.2)
  have hinj : Function.Injective φ := fun i j hij ↦ by
    have hnodup := T.2.1; rw [List.nodup_iff_injective_getElem] at hnodup
    have hidx : (⟨i.1, by rw [length_preorder]; exact i.2⟩ : Fin (preorder T.1).length) =
        ⟨j.1, by rw [length_preorder]; exact j.2⟩ := hnodup hij
    exact Fin.ext ((@Fin.ext_iff (preorder T.1).length _ _).mp hidx)
  Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hinj, by simp only [Fintype.card_fin, ← length_preorder T.1, T.2.2]⟩)

private theorem preorderEquivOfValidIDTree_apply {n : ℕ} (T : ValidIDTree n)
    (i : Fin (numVertices T.1)) :
    preorderEquivOfValidIDTree T i =
      (preorder T.1)[i.1]'(by rw [length_preorder]; exact i.2) := rfl

private def finCastEquiv {a b : ℕ} (h : a = b) : Fin a ≃ Fin b where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv _ := rfl
  right_inv _ := rfl

private theorem equiv_heq_of_symm_eq {α : Type*} {a b : ℕ} (h : a = b)
    (e₁ : α ≃ Fin a) (e₂ : α ≃ Fin b)
    (hsym : ∀ i : Fin a, e₁.symm i = e₂.symm (Fin.cast h i)) : HEq e₁ e₂ := by
  subst h; exact heq_of_eq (Equiv.symm_bijective.injective (Equiv.ext hsym))

private noncomputable def orderedTreePermEquivValidIDTree (n : ℕ) :
    (Σ t : {t : OrderedTree ℤ // numVertices t = n}, (Fin n ≃ Fin (numVertices t.1))) ≃
      ValidIDTree n × (Fin n → ℤ) where
  toFun := fun ⟨⟨t, ht⟩, π⟩ ↦
    let g : ℕ → Fin n := fun i ↦
      if hi : i < numVertices t then π.symm ⟨i, hi⟩ else π.symm ⟨0, one_le_numVertices t⟩
    let T := attachIDsAux g t
    have hpre : preorder T = List.ofFn π.symm := by
      rw [preorder_attachIDsAux]; congr 1; funext i; simp [g, i.2]
    (⟨T, hpre ▸ List.nodup_ofFn.mpr π.symm.injective, by rw [hpre, List.length_ofFn, ht]⟩,
      fun v ↦ (preorder t)[(π v).1]'(by rw [length_preorder]; exact (π v).2))
  invFun := fun ⟨T, ℓ⟩ ↦
    ⟨⟨mapTree ℓ T.1, by rw [numVertices_mapTree, ← length_preorder T.1, T.2.2]⟩,
      (preorderEquivOfValidIDTree T).symm.trans (finCastEquiv (numVertices_mapTree ℓ T.1).symm)⟩
  left_inv := fun ⟨⟨t, ht⟩, π⟩ ↦ by
    dsimp only
    let g : ℕ → Fin n := fun i ↦
      if hi : i < numVertices t then π.symm ⟨i, hi⟩ else π.symm ⟨0, one_le_numVertices t⟩
    let ℓ : Fin n → ℤ := fun v ↦
      (preorder t)[(π v).1]'(by rw [length_preorder]; exact (π v).2)
    have ht_eq : mapTree ℓ (attachIDsAux g t) = t :=
      mapTree_attachIDsAux ℓ g t fun i ↦ by simp [g, ℓ, i.2]
    refine Sigma.ext (Subtype.ext ht_eq) (equiv_heq_of_symm_eq (congrArg numVertices ht_eq) _ _
      fun i ↦ ?_)
    simp only [Equiv.symm_trans_apply, Equiv.symm_symm, finCastEquiv, Equiv.coe_fn_symm_mk]
    change preorderEquivOfValidIDTree _ (Fin.cast _ i) = π.symm (Fin.cast _ i)
    rw [preorderEquivOfValidIDTree_apply]
    have hpre : preorder (attachIDsAux g t) = List.ofFn π.symm := by
      rw [preorder_attachIDsAux]; congr 1; funext j; simp [g, j.2]
    dsimp only [g] at hpre; simp only [hpre, List.getElem_ofFn, Fin.val_cast]; rfl
  right_inv := fun ⟨T, ℓ⟩ ↦ by
    dsimp only
    have hT_eq : attachIDsAux (fun i ↦
        if hi : i < numVertices (mapTree ℓ T.1) then
          (preorderEquivOfValidIDTree T) ⟨i, (numVertices_mapTree ℓ T.1) ▸ hi⟩
        else (preorderEquivOfValidIDTree T) ⟨0, one_le_numVertices T.1⟩)
          (mapTree ℓ T.1) = T.1 := by
      refine attachIDsAux_mapTree ℓ _ T.1 fun i ↦ ?_
      have hi : i.1 < numVertices (mapTree ℓ T.1) := by rw [numVertices_mapTree]; exact i.2
      simp [hi, preorderEquivOfValidIDTree_apply]
    refine Prod.ext (Subtype.ext hT_eq) (funext fun v ↦ ?_)
    simp only [Equiv.trans_apply, finCastEquiv, Equiv.coe_fn_mk, Fin.val_cast,
      preorder_mapTree, List.getElem_map]
    exact congrArg ℓ ((preorderEquivOfValidIDTree T).apply_symm_apply v)

/-! ### 3. Bijection between vertex-ID ordered trees and Cayley trees with child orderings -/

private theorem nodup_flatten_mem_unique {α : Type*} {L : List (List α)}
    (h : L.flatten.Nodup) {i j : Fin L.length} {x : α}
    (hi : x ∈ L[i]) (hj : x ∈ L[j]) : i = j := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons a L ih =>
    simp only [List.flatten_cons, List.nodup_append] at h
    rcases h with ⟨_, hL, hdisj⟩
    rcases i with ⟨_ | i', hi_lt⟩ <;> rcases j with ⟨_ | j', hj_lt⟩
    · rfl
    · simp only [Fin.getElem_fin, List.getElem_cons_zero] at hi
      simp only [Fin.getElem_fin, List.getElem_cons_succ] at hj
      exact absurd rfl (hdisj x hi x (List.mem_flatten.mpr
        ⟨L[j']'(Nat.lt_of_succ_lt_succ hj_lt), List.getElem_mem _, hj⟩))
    · simp only [Fin.getElem_fin, List.getElem_cons_succ] at hi
      simp only [Fin.getElem_fin, List.getElem_cons_zero] at hj
      exact absurd rfl (hdisj x hj x (List.mem_flatten.mpr
        ⟨L[i']'(Nat.lt_of_succ_lt_succ hi_lt), List.getElem_mem _, hi⟩))
    · simp only [Fin.getElem_fin, List.getElem_cons_succ] at hi hj
      exact Fin.ext (congrArg (fun k : Fin L.length ↦ k.1 + 1) (ih hL
        (i := ⟨i', Nat.lt_of_succ_lt_succ hi_lt⟩)
        (j := ⟨j', Nat.lt_of_succ_lt_succ hj_lt⟩) hi hj))

private theorem label_mem_preorder {α : Type*} (t : OrderedTree α) : t.label ∈ preorder t := by
  cases t; simp [preorder_node]

private theorem nodup_children_of_nodup_preorder {α : Type*} {r : α}
    {cs : List (OrderedTree α)} (h : (preorder (.node r cs)).Nodup) :
    (cs.map preorder).flatten.Nodup ∧ ∀ c ∈ cs, (preorder c).Nodup ∧ r ∉ preorder c := by
  rw [preorder_node, List.nodup_cons] at h
  exact ⟨h.2, fun c hc ↦ ⟨(List.nodup_flatten.mp h.2).1 _ (List.mem_map_of_mem hc),
    fun hrc ↦ h.1 (List.mem_flatten.mpr ⟨preorder c, List.mem_map_of_mem hc, hrc⟩)⟩⟩

private theorem preorder_idx_eq {α : Type*} {cs : List (OrderedTree α)}
    (hflat : (cs.map preorder).flatten.Nodup) {i₁ i₂ : ℕ}
    (hi₁ : i₁ < cs.length) (hi₂ : i₂ < cs.length) {x : α}
    (hx₁ : x ∈ preorder cs[i₁]) (hx₂ : x ∈ preorder cs[i₂]) : i₁ = i₂ :=
  (@Fin.ext_iff (cs.map preorder).length _ _).mp (nodup_flatten_mem_unique hflat
    (i := ⟨i₁, by simp [hi₁]⟩) (j := ⟨i₂, by simp [hi₂]⟩)
    (by simp only [Fin.getElem_fin, List.getElem_map]; exact hx₁)
    (by simp only [Fin.getElem_fin, List.getElem_map]; exact hx₂))

private theorem mem_preorder_flatten_iff {α : Type*} {cs : List (OrderedTree α)} {v : α} :
    v ∈ (cs.map preorder).flatten ↔ ∃ i, ∃ (_ : i < cs.length), v ∈ preorder cs[i] := by
  constructor
  · intro hv
    rcases List.mem_flatten.mp hv with ⟨_, hc_map, hv'⟩
    rcases List.mem_map.mp hc_map with ⟨c, hc, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc; exact ⟨i, hi, hv'⟩
  · rintro ⟨i, hi, hv⟩
    exact List.mem_flatten.mpr ⟨preorder cs[i], List.mem_map_of_mem (List.getElem_mem hi), hv⟩

private theorem nodup_children_labels {α : Type*} {T : OrderedTree α}
    (h : (preorder T).Nodup) : (T.children.map OrderedTree.label).Nodup := by
  cases T with
  | node r cs =>
    rw [OrderedTree.children_node]
    obtain ⟨hflat, _⟩ := nodup_children_of_nodup_preorder h
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi_len : i.1 < cs.length := by simpa using i.2
    have hj_len : j.1 < cs.length := by simpa using j.2
    have hlab : cs[i.1].label = cs[j.1].label := by simpa using hij
    exact Fin.ext (preorder_idx_eq hflat hi_len hj_len (label_mem_preorder _)
      (hlab ▸ label_mem_preorder _))

mutual
  private def isParentChild {n : ℕ} : OrderedTree (Fin n) → Fin n → Fin n → Prop
    | .node r cs, u, v => (r = u ∧ ∃ c ∈ cs, c.label = v) ∨ isParentChildList cs u v

  private def isParentChildList {n : ℕ} : List (OrderedTree (Fin n)) → Fin n → Fin n → Prop
    | [], _, _ => False
    | c :: cs, u, v => isParentChild c u v ∨ isParentChildList cs u v
end

private theorem isParentChildList_iff {n : ℕ} (cs : List (OrderedTree (Fin n))) (u v : Fin n) :
    isParentChildList cs u v ↔ ∃ c ∈ cs, isParentChild c u v := by
  induction cs with
  | nil => simp [isParentChildList]
  | cons c cs ih => simp [isParentChildList, ih]

private theorem isParentChild_node {n : ℕ} (r : Fin n) (cs : List (OrderedTree (Fin n)))
    (u v : Fin n) :
    isParentChild (.node r cs) u v ↔
      (r = u ∧ ∃ c ∈ cs, c.label = v) ∨ ∃ c ∈ cs, isParentChild c u v := by
  rw [isParentChild, isParentChildList_iff]

private theorem isParentChild_mem_preorder {n : ℕ} {T : OrderedTree (Fin n)} {u v : Fin n}
    (h : isParentChild T u v) : u ∈ preorder T ∧ v ∈ preorder T := by
  induction T using OrderedTree.ind with
  | node r cs ih =>
    rw [isParentChild_node] at h; rw [preorder_node]
    rcases h with ⟨rfl, c, hc, rfl⟩ | ⟨c, hc, hpc⟩
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _
        (List.mem_flatten.mpr ⟨preorder c, List.mem_map_of_mem hc, label_mem_preorder c⟩)⟩
    · obtain ⟨hu, hv⟩ := ih c hc hpc
      exact ⟨List.mem_cons_of_mem _ (List.mem_flatten.mpr
          ⟨preorder c, List.mem_map_of_mem hc, hu⟩),
        List.mem_cons_of_mem _ (List.mem_flatten.mpr
          ⟨preorder c, List.mem_map_of_mem hc, hv⟩)⟩

mutual
  private def depthInTree {n : ℕ} : OrderedTree (Fin n) → Fin n → ℕ
    | .node r cs, v => if r = v then 0 else depthInTreeList cs v

  private def depthInTreeList {n : ℕ} : List (OrderedTree (Fin n)) → Fin n → ℕ
    | [], _ => 0
    | c :: cs, v => if v ∈ preorder c then 1 + depthInTree c v else depthInTreeList cs v
end

private theorem depthInTreeList_eq_of_mem_getElem {n : ℕ} (cs : List (OrderedTree (Fin n)))
    (hflat : (cs.map preorder).flatten.Nodup) {i : ℕ} (hi : i < cs.length) {v : Fin n}
    (hv : v ∈ preorder cs[i]) :
    depthInTreeList cs v = 1 + depthInTree cs[i] v := by
  induction cs generalizing i with
  | nil => simp at hi
  | cons c cs ih =>
    simp only [List.map_cons, List.flatten_cons, List.nodup_append] at hflat
    cases i with
    | zero => simp only [List.getElem_cons_zero] at hv ⊢; simp [depthInTreeList, hv]
    | succ i' =>
      simp only [List.getElem_cons_succ] at hv ⊢
      have hi' : i' < cs.length := Nat.lt_of_succ_lt_succ hi
      have hnot : v ∉ preorder c := fun hvc ↦ hflat.2.2 v hvc v (List.mem_flatten.mpr
        ⟨preorder cs[i'], List.mem_map_of_mem (List.getElem_mem hi'), hv⟩) rfl
      simp only [depthInTreeList, hnot, ↓reduceIte]; exact ih hflat.2.1 hi' hv

private theorem depthInTree_eq_succ_of_isParentChild {n : ℕ} {T : OrderedTree (Fin n)}
    (h : (preorder T).Nodup) {u v : Fin n} (hpc : isParentChild T u v) :
    depthInTree T v = depthInTree T u + 1 := by
  induction T using OrderedTree.ind with
  | node r cs ih =>
    obtain ⟨hflat, hcs⟩ := nodup_children_of_nodup_preorder h
    rw [isParentChild_node] at hpc
    rcases hpc with ⟨rfl, c, hc, rfl⟩ | ⟨c, hc, hpc_c⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      have hne : r ≠ cs[i].label :=
        fun heq ↦ (hcs _ (List.getElem_mem hi)).2 (heq ▸ label_mem_preorder _)
      have hdc : depthInTree cs[i] cs[i].label = 0 := by cases cs[i]; simp [depthInTree]
      simp only [depthInTree, ↓reduceIte, hne]
      rw [depthInTreeList_eq_of_mem_getElem cs hflat hi (label_mem_preorder _), hdc]
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨hu_c, hv_c⟩ := isParentChild_mem_preorder hpc_c
      have hru : r ≠ u := fun heq ↦ (hcs _ (List.getElem_mem hi)).2 (heq ▸ hu_c)
      have hrv : r ≠ v := fun heq ↦ (hcs _ (List.getElem_mem hi)).2 (heq ▸ hv_c)
      simp only [depthInTree, hru, hrv, ↓reduceIte]
      rw [depthInTreeList_eq_of_mem_getElem cs hflat hi hu_c,
        depthInTreeList_eq_of_mem_getElem cs hflat hi hv_c,
        ih _ (List.getElem_mem hi) (hcs _ (List.getElem_mem hi)).1 hpc_c]
      omega

mutual
  private def subtreeAt {n : ℕ} : OrderedTree (Fin n) → Fin n → OrderedTree (Fin n)
    | .node r cs, v => if r = v then .node r cs else subtreeAtList cs v

  private def subtreeAtList {n : ℕ} :
      List (OrderedTree (Fin n)) → Fin n → OrderedTree (Fin n)
    | [], v => .node v []
    | c :: cs, v => if v ∈ preorder c then subtreeAt c v else subtreeAtList cs v
end

private theorem subtreeAtList_eq_of_mem_getElem {n : ℕ} (cs : List (OrderedTree (Fin n)))
    (hflat : (cs.map preorder).flatten.Nodup) {i : ℕ} (hi : i < cs.length) {v : Fin n}
    (hv : v ∈ preorder cs[i]) :
    subtreeAtList cs v = subtreeAt cs[i] v := by
  induction cs generalizing i with
  | nil => simp at hi
  | cons c cs ih =>
    simp only [List.map_cons, List.flatten_cons, List.nodup_append] at hflat
    cases i with
    | zero => simp only [List.getElem_cons_zero] at hv ⊢; simp [subtreeAtList, hv]
    | succ i' =>
      simp only [List.getElem_cons_succ] at hv ⊢
      have hi' : i' < cs.length := Nat.lt_of_succ_lt_succ hi
      have hnot : v ∉ preorder c := fun hvc ↦ hflat.2.2 v hvc v (List.mem_flatten.mpr
        ⟨preorder cs[i'], List.mem_map_of_mem (List.getElem_mem hi'), hv⟩) rfl
      simp only [subtreeAtList, hnot, ↓reduceIte]; exact ih hflat.2.1 hi' hv

private theorem subtreeAt_spec {n : ℕ} {T : OrderedTree (Fin n)} (h : (preorder T).Nodup)
    {v : Fin n} (hv : v ∈ preorder T) :
    (subtreeAt T v).label = v ∧ (preorder (subtreeAt T v)).Nodup ∧
      ∀ w ∈ preorder (subtreeAt T v), w ∈ preorder T := by
  induction T using OrderedTree.ind with
  | node r cs ih =>
    obtain ⟨hflat, hcs⟩ := nodup_children_of_nodup_preorder h
    by_cases hrv : r = v
    · subst hrv; exact ⟨by simp [subtreeAt], by simpa [subtreeAt] using h,
        fun w hw ↦ by simpa [subtreeAt] using hw⟩
    · simp only [preorder_node, List.mem_cons] at hv
      obtain ⟨i, hi, hvc⟩ := mem_preorder_flatten_iff.mp (hv.resolve_left (Ne.symm hrv))
      simp only [subtreeAt, hrv, ↓reduceIte]
      rw [subtreeAtList_eq_of_mem_getElem cs hflat hi hvc]
      obtain ⟨hlab, hnod, hmem⟩ :=
        ih _ (List.getElem_mem hi) (hcs _ (List.getElem_mem hi)).1 hvc
      exact ⟨hlab, hnod, fun w hw ↦ by
        rw [preorder_node]; exact List.mem_cons_of_mem _ (List.mem_flatten.mpr
          ⟨preorder cs[i], List.mem_map_of_mem (List.getElem_mem hi), hmem w hw⟩)⟩

private theorem subtreeAt_child {n : ℕ} {T : OrderedTree (Fin n)} (h : (preorder T).Nodup)
    {v : Fin n} (hv : v ∈ preorder T) {c : OrderedTree (Fin n)}
    (hc : c ∈ (subtreeAt T v).children) :
    subtreeAt T c.label = c := by
  induction T using OrderedTree.ind with
  | node r cs ih =>
    obtain ⟨hflat, hcs⟩ := nodup_children_of_nodup_preorder h
    by_cases hrv : r = v
    · subst hrv; simp only [subtreeAt, ↓reduceIte, OrderedTree.children_node] at hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      have hne : r ≠ cs[i].label :=
        fun heq ↦ (hcs _ (List.getElem_mem hi)).2 (heq ▸ label_mem_preorder _)
      simp only [subtreeAt, hne, ↓reduceIte]
      rw [subtreeAtList_eq_of_mem_getElem cs hflat hi (label_mem_preorder _)]
      cases cs[i]; simp [subtreeAt]
    · simp only [preorder_node, List.mem_cons] at hv
      obtain ⟨i, hi, hvd⟩ := mem_preorder_flatten_iff.mp (hv.resolve_left (Ne.symm hrv))
      have hsub_v : subtreeAt (.node r cs) v = subtreeAt cs[i] v := by
        simp only [subtreeAt, hrv, ↓reduceIte]
        exact subtreeAtList_eq_of_mem_getElem cs hflat hi hvd
      rw [hsub_v] at hc
      have hc_pre : c.label ∈ preorder cs[i] := by
        have hmem_sub : c.label ∈ preorder (subtreeAt cs[i] v) := by
          cases hst : subtreeAt cs[i] v with
          | node l ds =>
            rw [hst] at hc; rw [preorder_node]
            exact List.mem_cons_of_mem _
              (List.mem_flatten.mpr ⟨preorder c, List.mem_map_of_mem hc, label_mem_preorder c⟩)
        exact (subtreeAt_spec (hcs _ (List.getElem_mem hi)).1 hvd).2.2 _ hmem_sub
      have hne_c : r ≠ c.label := fun heq ↦ (hcs _ (List.getElem_mem hi)).2 (heq ▸ hc_pre)
      simp only [subtreeAt, hne_c, ↓reduceIte]
      rw [subtreeAtList_eq_of_mem_getElem cs hflat hi hc_pre]
      exact ih _ (List.getElem_mem hi) (hcs _ (List.getElem_mem hi)).1 hvd hc

private theorem isParentChild_iff_mem_subtreeAt_children {n : ℕ} {T : OrderedTree (Fin n)}
    (h : (preorder T).Nodup) {u v : Fin n} (hu : u ∈ preorder T) :
    isParentChild T u v ↔ ∃ c ∈ (subtreeAt T u).children, c.label = v := by
  induction T using OrderedTree.ind with
  | node r cs ih =>
    obtain ⟨hflat, hcs⟩ := nodup_children_of_nodup_preorder h
    by_cases hru : r = u
    · subst hru
      simp only [subtreeAt, ↓reduceIte, OrderedTree.children_node, isParentChild_node, true_and]
      exact ⟨fun h1 ↦ h1.elim id fun ⟨c, hc, hpc⟩ ↦
        absurd (isParentChild_mem_preorder hpc).1 (hcs c hc).2, Or.inl⟩
    · simp only [preorder_node, List.mem_cons] at hu
      obtain ⟨i, hi, huc⟩ := mem_preorder_flatten_iff.mp (hu.resolve_left (Ne.symm hru))
      simp only [subtreeAt, hru, ↓reduceIte]
      rw [subtreeAtList_eq_of_mem_getElem cs hflat hi huc,
        ← ih _ (List.getElem_mem hi) (hcs _ (List.getElem_mem hi)).1 huc]
      simp only [isParentChild_node, hru, false_and, false_or]
      refine ⟨fun ⟨d, hd, hpc_d⟩ ↦ ?_,
        fun hpc_i ↦ ⟨cs[i], List.getElem_mem hi, hpc_i⟩⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
      have hji := preorder_idx_eq hflat hj hi (isParentChild_mem_preorder hpc_d).1 huc
      subst hji; exact hpc_d

private theorem isParentChild_unique_parent {n : ℕ} {T : OrderedTree (Fin n)}
    (h : (preorder T).Nodup) {u₁ u₂ v : Fin n}
    (h1 : isParentChild T u₁ v) (h2 : isParentChild T u₂ v) : u₁ = u₂ := by
  induction T using OrderedTree.ind with
  | node r cs ih =>
    obtain ⟨hflat, hcs⟩ := nodup_children_of_nodup_preorder h
    rw [isParentChild_node] at h1 h2
    rcases h1 with ⟨rfl, c₁, hc₁, rfl⟩ | ⟨c₁, hc₁, hpc₁⟩ <;>
      rcases h2 with ⟨rfl, c₂, hc₂, hv₂⟩ | ⟨c₂, hc₂, hpc₂⟩
    · rfl
    · obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hc₁
      obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hc₂
      have hidx := preorder_idx_eq hflat hi₁ hi₂ (label_mem_preorder _)
        (isParentChild_mem_preorder hpc₂).2; subst hidx
      have hd := depthInTree_eq_succ_of_isParentChild (hcs _ (List.getElem_mem hi₁)).1 hpc₂
      have hd0 : depthInTree cs[i₁] cs[i₁].label = 0 := by cases cs[i₁]; simp [depthInTree]
      omega
    · obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hc₁
      obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hc₂
      have hidx := preorder_idx_eq hflat hi₁ hi₂ (isParentChild_mem_preorder hpc₁).2
        (hv₂ ▸ label_mem_preorder _); subst hidx
      have hd := depthInTree_eq_succ_of_isParentChild (hcs _ (List.getElem_mem hi₁)).1 hpc₁
      have hd0 : depthInTree cs[i₁] cs[i₁].label = 0 := by cases cs[i₁]; simp [depthInTree]
      rw [← hv₂, hd0] at hd; omega
    · obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hc₁
      obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hc₂
      have hidx := preorder_idx_eq hflat hi₁ hi₂ (isParentChild_mem_preorder hpc₁).2
        (isParentChild_mem_preorder hpc₂).2; subst hidx
      exact ih _ (List.getElem_mem hi₁) (hcs _ (List.getElem_mem hi₁)).1 hpc₁ hpc₂

private theorem exists_parent_of_mem_preorder {n : ℕ} {T : OrderedTree (Fin n)}
    {v : Fin n} (hv : v ∈ preorder T) (hne : v ≠ T.label) :
    ∃ u : Fin n, isParentChild T u v := by
  induction T using OrderedTree.ind with
  | node r cs ih =>
    rw [preorder_node, List.mem_cons] at hv
    obtain ⟨i, hi, hvc⟩ := mem_preorder_flatten_iff.mp
      (hv.resolve_left (by simpa [OrderedTree.label_node] using hne))
    simp_rw [isParentChild_node]
    by_cases hcv : v = cs[i].label
    · exact ⟨r, Or.inl ⟨rfl, cs[i], List.getElem_mem hi, hcv.symm⟩⟩
    · obtain ⟨u, hu⟩ := ih _ (List.getElem_mem hi) hvc hcv
      exact ⟨u, Or.inr ⟨cs[i], List.getElem_mem hi, hu⟩⟩

private def treeAdj {n : ℕ} (T : OrderedTree (Fin n)) (u v : Fin n) : Prop :=
  isParentChild T u v ∨ isParentChild T v u

private def treeGraph {n : ℕ} (T : OrderedTree (Fin n)) (h : (preorder T).Nodup) :
    SimpleGraph (Fin n) where
  Adj := treeAdj T
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u hu ↦ by
    rcases hu with h1 | h1 <;> have hd := depthInTree_eq_succ_of_isParentChild h h1 <;> omega⟩

private theorem walk_support_subset_preorder {n : ℕ} {T : OrderedTree (Fin n)}
    (h : (preorder T).Nodup) {a b : Fin n} (p : (treeGraph T h).Walk a b)
    (ha : a ∈ preorder T) : ∀ x ∈ p.support, x ∈ preorder T := by
  induction p with
  | nil =>
    intro x hx; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ ha
  | @cons a b _ hadj tail ih =>
    intro x hx; simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | htail
    · exact ha
    · exact ih (hadj.elim (fun h1 ↦ (isParentChild_mem_preorder h1).2)
        fun h1 ↦ (isParentChild_mem_preorder h1).1) x htail

private theorem walk_of_mem_preorder {n : ℕ} {T : OrderedTree (Fin n)} (h : (preorder T).Nodup)
    {v : Fin n} (hv : v ∈ preorder T) :
    ∃ p : (treeGraph T h).Walk T.label v, p.IsPath ∧ p.length = depthInTree T v := by
  induction T using OrderedTree.ind with
  | node r cs ih =>
    obtain ⟨hflat, hcs⟩ := nodup_children_of_nodup_preorder h
    by_cases hrv : r = v
    · subst hrv
      exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp [depthInTree]⟩
    · simp only [preorder_node, List.mem_cons] at hv
      obtain ⟨i, hi, hvc⟩ := mem_preorder_flatten_iff.mp (hv.resolve_left (Ne.symm hrv))
      have hc_nodup := (hcs _ (List.getElem_mem hi)).1
      obtain ⟨p, hp_path, hp_len⟩ := ih _ (List.getElem_mem hi) hc_nodup hvc
      have hle : treeGraph cs[i] hc_nodup ≤ treeGraph (.node r cs) h := fun a b hab ↦ by
        change isParentChild cs[i] a b ∨ isParentChild cs[i] b a at hab
        change isParentChild (.node r cs) a b ∨ isParentChild (.node r cs) b a
        rw [isParentChild_node, isParentChild_node]
        exact hab.elim (fun h1 ↦ Or.inl (Or.inr ⟨cs[i], List.getElem_mem hi, h1⟩))
          fun h1 ↦ Or.inr (Or.inr ⟨cs[i], List.getElem_mem hi, h1⟩)
      let p' : (treeGraph (.node r cs) h).Walk cs[i].label v := p.mapLe hle
      have hr_not_supp : r ∉ p'.support := fun hr_supp ↦ by
        rw [SimpleGraph.Walk.support_mapLe_eq_support] at hr_supp
        exact (hcs _ (List.getElem_mem hi)).2
          (walk_support_subset_preorder hc_nodup p (label_mem_preorder _) r hr_supp)
      have hadj : (treeGraph (.node r cs) h).Adj r cs[i].label := by
        change isParentChild (.node r cs) r cs[i].label ∨ isParentChild (.node r cs) cs[i].label r
        rw [isParentChild_node]; exact Or.inl (Or.inl ⟨rfl, cs[i], List.getElem_mem hi, rfl⟩)
      refine ⟨(SimpleGraph.Walk.cons hadj p').copy (OrderedTree.label_node r cs).symm rfl,
          ?_, ?_⟩
      · rw [SimpleGraph.Walk.isPath_copy]
        exact (SimpleGraph.Walk.cons_isPath_iff hadj p').mpr ⟨hp_path.mapLe hle, hr_not_supp⟩
      · rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_mapLe, hp_len]
        simp only [depthInTree, hrv, ↓reduceIte]
        rw [depthInTreeList_eq_of_mem_getElem cs hflat hi hvc]; omega

private theorem mem_preorder_of_validIDTree {n : ℕ} (T : ValidIDTree n) (v : Fin n) :
    v ∈ preorder T.1 := by
  have hcard : (preorder T.1).toFinset.card = Fintype.card (Fin n) := by
    rw [List.toFinset_card_of_nodup T.2.1, T.2.2, Fintype.card_fin]
  exact List.mem_toFinset.mp (Finset.eq_univ_of_card _ hcard ▸ Finset.mem_univ v)

private theorem treeGraph_isTree {n : ℕ} (T : ValidIDTree n) :
    (treeGraph T.1 T.2.1).IsTree := by
  classical
  have : Nonempty (Fin n) := ⟨T.1.label⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hconn : (treeGraph T.1 T.2.1).Connected := SimpleGraph.Connected.mk fun u v ↦ by
    obtain ⟨pu, _, _⟩ := walk_of_mem_preorder T.2.1 (mem_preorder_of_validIDTree T u)
    obtain ⟨pv, _, _⟩ := walk_of_mem_preorder T.2.1 (mem_preorder_of_validIDTree T v)
    exact pu.reachable.symm.trans pv.reachable
  refine ⟨hconn, ?_⟩
  let par : ∀ v ∈ Finset.univ.erase T.1.label, Fin n := fun v hv ↦
    (exists_parent_of_mem_preorder (mem_preorder_of_validIDTree T v)
      (Finset.mem_erase.mp hv).1).choose
  have hpar_spec : ∀ v hv, isParentChild T.1 (par v hv) v := fun v hv ↦
    (exists_parent_of_mem_preorder (mem_preorder_of_validIDTree T v)
      (Finset.mem_erase.mp hv).1).choose_spec
  have hne_root : ∀ {a b}, isParentChild T.1 a b → b ≠ T.1.label := fun hab hbr ↦ by
    have hd := depthInTree_eq_succ_of_isParentChild T.2.1 hab
    have hdr : depthInTree T.1 T.1.label = 0 := by cases T.1; simp [depthInTree]
    rw [hbr, hdr] at hd; omega
  have hbij : (Finset.univ.erase T.1.label).card = (treeGraph T.1 T.2.1).edgeFinset.card := by
    refine Finset.card_bij (fun v hv ↦ s(par v hv, v)) ?_ ?_ ?_
    · intro v hv; rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact Or.inl (hpar_spec v hv)
    · intro v₁ hv₁ v₂ hv₂ heq; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hvv⟩ | ⟨huv₁, huv₂⟩
      · exact hvv
      · have hd₁ := depthInTree_eq_succ_of_isParentChild T.2.1 (hpar_spec v₁ hv₁)
        have hd₂ := depthInTree_eq_succ_of_isParentChild T.2.1 (hpar_spec v₂ hv₂)
        rw [huv₁] at hd₁; rw [← huv₂] at hd₂; omega
    · intro e he; rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he; rcases he with hab | hba
        · have hm : b ∈ Finset.univ.erase T.1.label :=
            Finset.mem_erase.mpr ⟨hne_root hab, Finset.mem_univ _⟩
          exact ⟨b, hm, by rw [isParentChild_unique_parent T.2.1 (hpar_spec b hm) hab]⟩
        · have hm : a ∈ Finset.univ.erase T.1.label :=
            Finset.mem_erase.mpr ⟨hne_root hba, Finset.mem_univ _⟩
          exact ⟨a, hm, by
            rw [isParentChild_unique_parent T.2.1 (hpar_spec a hm) hba, Sym2.eq_swap]⟩
  have hpos : 0 < n := Fin.pos T.1.label
  have hcard_eq :
      Nat.card (treeGraph T.1 T.2.1).edgeSet = (treeGraph T.1 T.2.1).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, SimpleGraph.edgeFinset]
  rw [hcard_eq, ← hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
    Nat.card_fin]
  omega

private noncomputable def rootedCayleyOfValidIDTree {n : ℕ} (T : ValidIDTree n) :
    RootedCayleyTree n :=
  ⟨(T.1.label, treeGraph T.1 T.2.1), treeGraph_isTree T⟩

private theorem cayleyDepth_rootedCayleyOfValidIDTree {n : ℕ} (T : ValidIDTree n) (v : Fin n) :
    cayleyDepth (rootedCayleyOfValidIDTree T) v = depthInTree T.1 v := by
  obtain ⟨p, hp_path, hp_len⟩ := walk_of_mem_preorder T.2.1 (mem_preorder_of_validIDTree T v)
  exact (cayleyDepth_eq_length_of_isPath (rootedCayleyOfValidIDTree T) hp_path).trans hp_len

private theorem mem_cayleyChildren_rootedCayleyOfValidIDTree_iff {n : ℕ} (T : ValidIDTree n)
    (u v : Fin n) :
    v ∈ cayleyChildren (rootedCayleyOfValidIDTree T) u ↔ isParentChild T.1 u v := by
  rw [mem_cayleyChildren_iff, cayleyDepth_rootedCayleyOfValidIDTree,
    cayleyDepth_rootedCayleyOfValidIDTree]
  refine ⟨fun ⟨hadj, hdepth⟩ ↦ ?_, fun hpc ↦
    ⟨Or.inl hpc, depthInTree_eq_succ_of_isParentChild T.2.1 hpc⟩⟩
  change isParentChild T.1 u v ∨ isParentChild T.1 v u at hadj
  exact hadj.elim id fun h1 ↦ by have hrev := depthInTree_eq_succ_of_isParentChild T.2.1 h1; omega

private theorem mem_cayleyChildren_rootedCayleyOfValidIDTree_children_iff {n : ℕ}
    (T : ValidIDTree n) (u v : Fin n) :
    v ∈ cayleyChildren (rootedCayleyOfValidIDTree T) u ↔
      v ∈ (subtreeAt T.1 u).children.map OrderedTree.label := by
  rw [mem_cayleyChildren_rootedCayleyOfValidIDTree_iff,
    isParentChild_iff_mem_subtreeAt_children T.2.1 (mem_preorder_of_validIDTree T u)]
  simp only [List.mem_map]

private theorem childOrder_len {n : ℕ} (T : ValidIDTree n) (u : Fin n) :
    ((subtreeAt T.1 u).children.map OrderedTree.label).length =
      (cayleyChildren (rootedCayleyOfValidIDTree T) u).card := by
  have hnodup := nodup_children_labels (subtreeAt_spec T.2.1 (mem_preorder_of_validIDTree T u)).2.1
  have htoFinset : ((subtreeAt T.1 u).children.map OrderedTree.label).toFinset =
      cayleyChildren (rootedCayleyOfValidIDTree T) u := by
    ext v; rw [List.mem_toFinset, mem_cayleyChildren_rootedCayleyOfValidIDTree_children_iff]
  rw [← List.toFinset_card_of_nodup hnodup, htoFinset]

private noncomputable def childOrderOfValidIDTree {n : ℕ} (T : ValidIDTree n) (u : Fin n) :
    Fin (cayleyChildren (rootedCayleyOfValidIDTree T) u).card ≃
      cayleyChildren (rootedCayleyOfValidIDTree T) u :=
  let L := (subtreeAt T.1 u).children.map OrderedTree.label
  have hnodup : L.Nodup :=
    nodup_children_labels (subtreeAt_spec T.2.1 (mem_preorder_of_validIDTree T u)).2.1
  have hlen := childOrder_len T u
  let φ : Fin (cayleyChildren (rootedCayleyOfValidIDTree T) u).card →
      cayleyChildren (rootedCayleyOfValidIDTree T) u := fun i ↦
    ⟨L[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm),
      (mem_cayleyChildren_rootedCayleyOfValidIDTree_children_iff T u _).mpr
        (List.getElem_mem (Nat.lt_of_lt_of_eq i.2 hlen.symm))⟩
  have hinj : Function.Injective φ := fun i j hij ↦ by
    rw [List.nodup_iff_injective_getElem] at hnodup
    have hidx : (⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen.symm⟩ : Fin L.length) =
        ⟨j.1, Nat.lt_of_lt_of_eq j.2 hlen.symm⟩ := hnodup (congrArg Subtype.val hij)
    exact Fin.ext ((@Fin.ext_iff L.length _ _).mp hidx)
  Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hinj, by rw [Fintype.card_fin, Fintype.card_coe]⟩)

private theorem childOrderOfValidIDTree_apply {n : ℕ} (T : ValidIDTree n) (u : Fin n)
    (i : Fin (cayleyChildren (rootedCayleyOfValidIDTree T) u).card) :
    (childOrderOfValidIDTree T u i).1 =
      ((subtreeAt T.1 u).children.map OrderedTree.label)[i.1]'(Nat.lt_of_lt_of_eq i.2
        (childOrder_len T u).symm) := rfl

private noncomputable def cayleyToIDTree {n : ℕ} (C : RootedCayleyTree n)
    (σ : ∀ v : Fin n, Fin (cayleyChildren C v).card ≃ cayleyChildren C v)
    (v : Fin n) : OrderedTree (Fin n) :=
  .node v (List.ofFn fun i : Fin (cayleyChildren C v).card ↦ cayleyToIDTree C σ (σ v i).1)
termination_by n - cayleyDepth C v
decreasing_by
  have h1 := ((mem_cayleyChildren_iff C v _).mp (σ v i).2).2
  have h2 := cayleyDepth_lt_card C (σ v i).1; omega

private theorem getVert_eq_of_mem_cayleyPath {n : ℕ} (C : RootedCayleyTree n) {u c : Fin n}
    (hc : c ∈ (cayleyPath C u).support) :
    (cayleyPath C u).getVert (cayleyDepth C c) = c := by
  have hlen : ((cayleyPath C u).takeUntil c hc).length = cayleyDepth C c :=
    (cayleyDepth_eq_length_of_isPath C ((cayleyPath_isPath C u).takeUntil hc)).symm
  have hgv := SimpleGraph.Walk.getVert_takeUntil (p := cayleyPath C u) (w := c) (hw := hc)
    (n := cayleyDepth C c) (by omega)
  rw [← hgv, ← hlen, SimpleGraph.Walk.getVert_length]

private theorem cayleyToIDTree_preorder_spec {n : ℕ} (C : RootedCayleyTree n)
    (σ : ∀ v : Fin n, Fin (cayleyChildren C v).card ≃ cayleyChildren C v) (v : Fin n) :
    (preorder (cayleyToIDTree C σ v)).Nodup ∧
      ∀ u : Fin n, u ∈ preorder (cayleyToIDTree C σ v) ↔ v ∈ (cayleyPath C u).support := by
  rw [cayleyToIDTree, preorder_node]
  have ih := fun i : Fin (cayleyChildren C v).card ↦ cayleyToIDTree_preorder_spec C σ (σ v i).1
  have hnot_v : v ∉ ((List.ofFn fun i : Fin (cayleyChildren C v).card ↦
      cayleyToIDTree C σ (σ v i).1).map preorder).flatten := fun hv ↦ by
    rcases List.mem_flatten.mp hv with ⟨_, hc_map, hvc⟩
    rcases List.mem_map.mp hc_map with ⟨t, ht, rfl⟩
    rcases List.mem_ofFn.mp ht with ⟨i, rfl⟩
    have hsup : (σ v i).1 ∈ (cayleyPath C v).support := (ih i).2 v |>.mp hvc
    have hle : cayleyDepth C (σ v i).1 ≤ cayleyDepth C v := by
      rw [cayleyDepth_eq_length_of_isPath C ((cayleyPath_isPath C v).takeUntil hsup),
        cayleyDepth_eq_length_of_isPath C (cayleyPath_isPath C v)]
      exact SimpleGraph.Walk.length_takeUntil_le_length _ hsup
    have hdep := ((mem_cayleyChildren_iff C v (σ v i).1).mp (σ v i).2).2; omega
  have hflat_nodup : ((List.ofFn fun i : Fin (cayleyChildren C v).card ↦
      cayleyToIDTree C σ (σ v i).1).map preorder).flatten.Nodup := by
    rw [List.nodup_flatten]; refine ⟨fun l hl ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hl with ⟨t, ht, rfl⟩
      rcases List.mem_ofFn.mp ht with ⟨i, rfl⟩; exact (ih i).1
    · rw [List.pairwise_map]; refine List.pairwise_ofFn.mpr fun i j hij u hui huj ↦ ?_
      have hd₁ := ((mem_cayleyChildren_iff C v (σ v i).1).mp (σ v i).2).2
      have hd₂ := ((mem_cayleyChildren_iff C v (σ v j).1).mp (σ v j).2).2
      have hgv₁ := getVert_eq_of_mem_cayleyPath C ((ih i).2 u |>.mp hui)
      have hgv₂ := getVert_eq_of_mem_cayleyPath C ((ih j).2 u |>.mp huj)
      rw [hd₁] at hgv₁; rw [hd₂] at hgv₂
      exact hij.ne ((σ v).injective (Subtype.ext (hgv₁.symm.trans hgv₂)))
  refine ⟨List.nodup_cons.mpr ⟨hnot_v, hflat_nodup⟩, fun u ↦ ?_⟩
  rw [List.mem_cons, List.mem_flatten]; constructor
  · rintro (rfl | ⟨_, hc_map, huc⟩)
    · exact SimpleGraph.Walk.end_mem_support _
    · rcases List.mem_map.mp hc_map with ⟨t, ht, rfl⟩
      rcases List.mem_ofFn.mp ht with ⟨i, rfl⟩
      have hci : (σ v i).1 ∈ (cayleyPath C u).support := (ih i).2 u |>.mp huc
      obtain ⟨_, hcat⟩ := cayleyPath_concat_of_mem_cayleyChildren C (σ v i).2
      have hv_take : v ∈ ((cayleyPath C u).takeUntil (σ v i).1 hci).support := by
        rw [cayleyPath_unique C ((cayleyPath_isPath C u).takeUntil hci), hcat,
          SimpleGraph.Walk.support_concat]
        exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
      exact SimpleGraph.Walk.support_takeUntil_subset_support _ hci hv_take
  · intro hv_sup; by_cases huv : u = v
    · exact Or.inl huv
    · right; let q := (cayleyPath C u).dropUntil v hv_sup
      have hq_nil : ¬ q.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm huv)
      let c := q.snd; have hadj : C.1.2.Adj v c := q.adj_snd hq_nil
      have htake_path := (cayleyPath_isPath C u).takeUntil hv_sup
      have hc_tail : c ∈ q.support.tail ∧ c ∈ q.support := by
        cases hq_eq : q with
        | nil => exact absurd (hq_eq ▸ SimpleGraph.Walk.Nil.nil) hq_nil
        | cons _ tail =>
          dsimp only [c]; rw [hq_eq, SimpleGraph.Walk.snd_cons, SimpleGraph.Walk.support_cons]
          exact ⟨SimpleGraph.Walk.start_mem_support _,
            List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)⟩
      have hc_not_take : c ∉ ((cayleyPath C u).takeUntil v hv_sup).support := fun hc_take ↦ by
        have hnod := (cayleyPath_isPath C u).support_nodup
        rw [← SimpleGraph.Walk.take_spec (cayleyPath C u) hv_sup,
          SimpleGraph.Walk.support_append] at hnod
        exact (List.nodup_append.mp hnod).2.2 c hc_take c hc_tail.1 rfl
      have hdepth_c : cayleyDepth C c = cayleyDepth C v + 1 := by
        rw [cayleyDepth_eq_length_of_isPath C (htake_path.concat hc_not_take hadj),
          SimpleGraph.Walk.length_concat, ← cayleyDepth_eq_length_of_isPath C htake_path]
      have hc_mem : c ∈ cayleyChildren C v :=
        (mem_cayleyChildren_iff C v c).mpr ⟨hadj, hdepth_c⟩
      let i := (σ v).symm ⟨c, hc_mem⟩
      refine ⟨preorder (cayleyToIDTree C σ (σ v i).1),
        List.mem_map_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩), ?_⟩
      rw [(ih i).2 u, congrArg Subtype.val ((σ v).apply_symm_apply ⟨c, hc_mem⟩)]
      exact SimpleGraph.Walk.support_dropUntil_subset_support _ hv_sup hc_tail.2
termination_by n - cayleyDepth C v
decreasing_by
  have h1 := ((mem_cayleyChildren_iff C v _).mp (σ v i).2).2
  have h2 := cayleyDepth_lt_card C (σ v i).1; omega

private theorem cayleyToIDTree_root_valid {n : ℕ} (C : RootedCayleyTree n)
    (σ : ∀ v : Fin n, Fin (cayleyChildren C v).card ≃ cayleyChildren C v) :
    (preorder (cayleyToIDTree C σ C.1.1)).Nodup ∧
      (preorder (cayleyToIDTree C σ C.1.1)).length = n := by
  have hspec := cayleyToIDTree_preorder_spec C σ C.1.1
  have huniv : (preorder (cayleyToIDTree C σ C.1.1)).toFinset = Finset.univ := by
    ext u; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact (hspec.2 u).mpr (SimpleGraph.Walk.start_mem_support _)
  exact ⟨hspec.1, by rw [← List.toFinset_card_of_nodup hspec.1, huniv, Finset.card_fin]⟩

private theorem cayleyToIDTree_eq_subtreeAt {n : ℕ} (T : ValidIDTree n) (v : Fin n) :
    cayleyToIDTree (rootedCayleyOfValidIDTree T) (childOrderOfValidIDTree T) v =
      subtreeAt T.1 v := by
  have ih_fn := fun i : Fin (cayleyChildren (rootedCayleyOfValidIDTree T) v).card ↦
    cayleyToIDTree_eq_subtreeAt T (childOrderOfValidIDTree T v i).1
  rw [cayleyToIDTree]; have hspec := subtreeAt_spec T.2.1 (mem_preorder_of_validIDTree T v)
  let cs_v := (subtreeAt T.1 v).children
  have hlen : cs_v.length = (cayleyChildren (rootedCayleyOfValidIDTree T) v).card := by
    simpa [cs_v] using childOrder_len T v
  have hlist :
      (List.ofFn fun i : Fin (cayleyChildren (rootedCayleyOfValidIDTree T) v).card ↦
        cayleyToIDTree (rootedCayleyOfValidIDTree T) (childOrderOfValidIDTree T)
          (childOrderOfValidIDTree T v i).1) = cs_v := by
    refine List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ ↦ ?_
    simp only [List.getElem_ofFn]; rw [ih_fn ⟨k, by simpa using hk₁⟩]
    have hval : (childOrderOfValidIDTree T v ⟨k, by simpa using hk₁⟩).1 = cs_v[k].label := by
      rw [childOrderOfValidIDTree_apply]; simp [cs_v]
    rw [hval]
    exact subtreeAt_child T.2.1 (mem_preorder_of_validIDTree T v) (List.getElem_mem hk₂)
  rw [hlist]; cases hst : subtreeAt T.1 v with
  | node r cs =>
    have hr : r = v := by simpa [hst] using hspec.1
    subst hr; simp [cs_v, hst]
termination_by n - cayleyDepth (rootedCayleyOfValidIDTree T) v
decreasing_by
  have h1 := ((mem_cayleyChildren_iff (rootedCayleyOfValidIDTree T) v _).mp
    (childOrderOfValidIDTree T v i).2).2
  have h2 := cayleyDepth_lt_card (rootedCayleyOfValidIDTree T) (childOrderOfValidIDTree T v i).1
  omega

private theorem subtreeAt_cayleyToIDTree_aux {n : ℕ} (C : RootedCayleyTree n)
    (σ : ∀ v : Fin n, Fin (cayleyChildren C v).card ≃ cayleyChildren C v)
    (w v : Fin n) (hw : w ∈ (cayleyPath C v).support) :
    subtreeAt (cayleyToIDTree C σ w) v = cayleyToIDTree C σ v := by
  by_cases hwv : w = v
  · subst hwv; conv_lhs => rw [cayleyToIDTree]
    conv_rhs => rw [cayleyToIDTree]
    simp [subtreeAt]
  · conv_lhs => rw [cayleyToIDTree]
    simp only [subtreeAt, hwv, ↓reduceIte]
    let cs := List.ofFn fun i : Fin (cayleyChildren C w).card ↦ cayleyToIDTree C σ (σ w i).1
    have hspec := cayleyToIDTree_preorder_spec C σ w
    have hflat :=
      (nodup_children_of_nodup_preorder (by rw [cayleyToIDTree] at hspec; exact hspec.1)).1
    have hv_pre : v ∈ preorder (cayleyToIDTree C σ w) := (hspec.2 v).mpr hw
    rw [cayleyToIDTree, preorder_node, List.mem_cons] at hv_pre
    obtain ⟨k, hk, hvc⟩ := mem_preorder_flatten_iff.mp (hv_pre.resolve_left (Ne.symm hwv))
    have hk' : k < (cayleyChildren C w).card := by simpa [cs] using hk
    have hk_sup : (σ w ⟨k, hk'⟩).1 ∈ (cayleyPath C v).support :=
      (cayleyToIDTree_preorder_spec C σ _).2 v |>.mp (by simpa [cs] using hvc)
    rw [subtreeAtList_eq_of_mem_getElem cs hflat hk hvc]
    simpa [cs] using subtreeAt_cayleyToIDTree_aux C σ (σ w ⟨k, hk'⟩).1 v hk_sup
termination_by n - cayleyDepth C w
decreasing_by
  have h1 := ((mem_cayleyChildren_iff C w _).mp (σ w ⟨k, hk'⟩).2).2
  have h2 := cayleyDepth_lt_card C (σ w ⟨k, hk'⟩).1; omega

private theorem subtreeAt_cayleyToIDTree {n : ℕ} (C : RootedCayleyTree n)
    (σ : ∀ v : Fin n, Fin (cayleyChildren C v).card ≃ cayleyChildren C v) (v : Fin n) :
    subtreeAt (cayleyToIDTree C σ C.1.1) v = cayleyToIDTree C σ v :=
  subtreeAt_cayleyToIDTree_aux C σ C.1.1 v (SimpleGraph.Walk.start_mem_support _)

private theorem cayleyToIDTree_children_label {n : ℕ} (C : RootedCayleyTree n)
    (σ : ∀ v : Fin n, Fin (cayleyChildren C v).card ≃ cayleyChildren C v) (v : Fin n) :
    (cayleyToIDTree C σ v).children.map OrderedTree.label =
      List.ofFn fun i : Fin (cayleyChildren C v).card ↦ (σ v i).1 := by
  conv_lhs => rw [cayleyToIDTree]
  simp only [OrderedTree.children_node, List.map_ofFn]; congr 1; funext i
  change (cayleyToIDTree C σ (σ v i).1).label = (σ v i).1
  conv_lhs => rw [cayleyToIDTree]
  rfl

private theorem cayleyOrder_heq {n : ℕ} {C₁ C₂ : RootedCayleyTree n} (hC : C₁ = C₂)
    (σ₁ : ∀ v : Fin n, Fin (cayleyChildren C₁ v).card ≃ cayleyChildren C₁ v)
    (σ₂ : ∀ v : Fin n, Fin (cayleyChildren C₂ v).card ≃ cayleyChildren C₂ v)
    (hσ : ∀ (v : Fin n) (i : Fin (cayleyChildren C₁ v).card),
      (σ₁ v i).1 = (σ₂ v (Fin.cast (by rw [hC]) i)).1) : HEq σ₁ σ₂ := by
  subst hC; exact heq_of_eq (funext fun v ↦ Equiv.ext fun i ↦ Subtype.ext (hσ v i))

private noncomputable def validIDTreeEquivCayleyOrder (n : ℕ) :
    ValidIDTree n ≃
      Σ C : RootedCayleyTree n,
        (∀ v : Fin n, Fin (cayleyChildren C v).card ≃ cayleyChildren C v) where
  toFun := fun T ↦ ⟨rootedCayleyOfValidIDTree T, childOrderOfValidIDTree T⟩
  invFun := fun ⟨C, σ⟩ ↦ ⟨cayleyToIDTree C σ C.1.1, cayleyToIDTree_root_valid C σ⟩
  left_inv := fun T ↦ Subtype.ext (by
    change cayleyToIDTree (rootedCayleyOfValidIDTree T) (childOrderOfValidIDTree T) T.1.label = T.1
    rw [cayleyToIDTree_eq_subtreeAt T T.1.label]; cases T.1; simp [subtreeAt])
  right_inv := fun ⟨C, σ⟩ ↦ by
    dsimp only
    let T : ValidIDTree n := ⟨cayleyToIDTree C σ C.1.1, cayleyToIDTree_root_valid C σ⟩
    have hpc_iff : ∀ u v : Fin n, isParentChild T.1 u v ↔ v ∈ cayleyChildren C u :=
      fun u v ↦ by
        rw [isParentChild_iff_mem_subtreeAt_children T.2.1 (mem_preorder_of_validIDTree T u)]
        change (∃ c ∈ (subtreeAt (cayleyToIDTree C σ C.1.1) u).children, c.label = v) ↔
          v ∈ cayleyChildren C u
        rw [subtreeAt_cayleyToIDTree C σ u, ← List.mem_map, cayleyToIDTree_children_label]
        simp only [List.mem_ofFn]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (σ u i).2, fun hv ↦ ⟨(σ u).symm ⟨v, hv⟩,
          congrArg Subtype.val ((σ u).apply_symm_apply ⟨v, hv⟩)⟩⟩
    have hG_eq : treeGraph T.1 T.2.1 = C.1.2 := by
      ext u v; change isParentChild T.1 u v ∨ isParentChild T.1 v u ↔ C.1.2.Adj u v
      rw [hpc_iff u v, hpc_iff v u]
      refine ⟨fun h ↦ h.elim (fun h1 ↦ ((mem_cayleyChildren_iff C u v).mp h1).1)
        fun h1 ↦ ((mem_cayleyChildren_iff C v u).mp h1).1.symm, fun hadj ↦
        (cayleyDepth_adj C hadj).elim
          (fun h1 ↦ Or.inl ((mem_cayleyChildren_iff C u v).mpr ⟨hadj, h1⟩))
          fun h1 ↦ Or.inr ((mem_cayleyChildren_iff C v u).mpr ⟨hadj.symm, h1⟩)⟩
    have hroot_eq : T.1.label = C.1.1 := by
      change (cayleyToIDTree C σ C.1.1).label = C.1.1; conv_lhs => rw [cayleyToIDTree]
      rfl
    have hC_eq : rootedCayleyOfValidIDTree T = C := Subtype.ext (Prod.ext hroot_eq hG_eq)
    refine Sigma.ext hC_eq (cayleyOrder_heq hC_eq _ _ fun v i ↦ ?_)
    rw [childOrderOfValidIDTree_apply]; dsimp only [T]
    simp only [subtreeAt_cayleyToIDTree C σ v, cayleyToIDTree_children_label C σ v,
      List.getElem_ofFn]
    exact congrArg (fun j ↦ ((σ v) j).1) (Fin.ext rfl)

/-! ### 4. Factorial-weighted plane-to-Cayley bijection and main counting identity -/

private theorem sum_map_eq_sum_toFinset {α : Type*} [DecidableEq α]
    {l : List α} (hl : l.Nodup) (f : α → ℕ) :
    (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.mpr hl.1), ih hl.2]

private theorem prod_map_eq_prod_toFinset {α : Type*} [DecidableEq α]
    {l : List α} (hl : l.Nodup) (f : α → ℕ) :
    (l.map f).prod = ∏ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons, List.toFinset_cons,
      Finset.prod_insert (List.mem_toFinset.not.mpr hl.1), ih hl.2]

private theorem hasStepIncrements_mapTree_iff {n : ℕ} (S : Set Step)
    (ℓ : Fin n → ℤ) (T : OrderedTree (Fin n)) :
    HasStepIncrements S (mapTree ℓ T) ↔
      ∀ u v : Fin n, isParentChild T u v →
        ∃ h : ℓ v - ℓ u = -1 ∨ ℓ v - ℓ u = 0 ∨ ℓ v - ℓ u = 1,
          (⟨ℓ v - ℓ u, h⟩ : Step) ∈ S := by
  induction T using OrderedTree.ind with
  | node r cs ih =>
    rw [mapTree_node, hasStepIncrements_node_iff]
    simp_rw [isParentChild_node]
    constructor
    · intro h u v huv
      rcases huv with ⟨rfl, c, hc, rfl⟩ | ⟨c, hc, hpc⟩
      · obtain ⟨hinc, _⟩ := h (mapTree ℓ c) (List.mem_map_of_mem hc)
        simpa [mapTree_label] using hinc
      · exact (ih c hc).mp (h (mapTree ℓ c) (List.mem_map_of_mem hc)).2 u v hpc
    · intro h d hd
      rcases List.mem_map.mp hd with ⟨c, hc, rfl⟩
      refine ⟨?_, (ih c hc).mpr fun u v hpc ↦ h u v (Or.inr ⟨c, hc, hpc⟩)⟩
      simpa [mapTree_label] using h r c.label (Or.inl ⟨rfl, c, hc, rfl⟩)

private theorem edgeCount_mapTree {n : ℕ} (ℓ : Fin n → ℤ) (i j : ℤ)
    {T : OrderedTree (Fin n)} (h : (preorder T).Nodup) :
    edgeCount i j (mapTree ℓ T) =
      Nat.card {p : Fin n × Fin n // isParentChild T p.1 p.2 ∧ ℓ p.1 = i ∧ ℓ p.2 = j} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at *
  induction T using OrderedTree.ind with
  | node r cs ih =>
    obtain ⟨hflat, hcs⟩ := nodup_children_of_nodup_preorder h
    have hlab_nodup := nodup_children_labels h; rw [OrderedTree.children_node] at hlab_nodup
    have hcs_nodup : cs.Nodup := List.Nodup.of_map OrderedTree.label hlab_nodup
    rw [mapTree_node, edgeCount_node]
    let R : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦
      (p.1 = r ∧ ∃ c ∈ cs, c.label = p.2) ∧ ℓ p.1 = i ∧ ℓ p.2 = j
    let Sub : OrderedTree (Fin n) → Finset (Fin n × Fin n) := fun c ↦
      Finset.univ.filter fun p ↦ isParentChild c p.1 p.2 ∧ ℓ p.1 = i ∧ ℓ p.2 = j
    have hset : (Finset.univ.filter fun p : Fin n × Fin n ↦
          isParentChild (.node r cs) p.1 p.2 ∧ ℓ p.1 = i ∧ ℓ p.2 = j) =
        R ∪ cs.toFinset.biUnion Sub := by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_biUnion, List.mem_toFinset, isParentChild_node, R, Sub]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim
          (fun ⟨hr, h3⟩ ↦ Or.inl ⟨⟨hr.symm, h3⟩, h2⟩)
          fun ⟨c, hc, hpc⟩ ↦ Or.inr ⟨c, hc, hpc, h2⟩,
        fun h ↦ h.elim (fun ⟨⟨hr, h3⟩, h2⟩ ↦ ⟨Or.inl ⟨hr.symm, h3⟩, h2⟩)
          fun ⟨c, hc, hpc, h2⟩ ↦ ⟨Or.inr ⟨c, hc, hpc⟩, h2⟩⟩
    have hdisj_R : Disjoint R (cs.toFinset.biUnion Sub) := by
      rw [Finset.disjoint_left]; rintro ⟨a, b⟩ hR hU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R] at hR
      simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ,
        true_and, Sub] at hU
      rcases hU with ⟨c, hc, hpc, _, _⟩
      exact (hcs c hc).2 (hR.1.1 ▸ (isParentChild_mem_preorder hpc).1)
    have hdisj_sub : (cs.toFinset : Set (OrderedTree (Fin n))).PairwiseDisjoint Sub := by
      intro c₁ hc₁ c₂ hc₂ hne; rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨a, b⟩ hp₁ hp₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sub] at hp₁ hp₂
      obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hc₁)
      obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hc₂)
      have hidx := preorder_idx_eq hflat hi₁ hi₂ (isParentChild_mem_preorder hp₁.1).1
        (isParentChild_mem_preorder hp₂.1).1
      subst hidx; exact hne rfl
    have hR_card :
        (cs.map (mapTree ℓ)).countP (fun d ↦ decide (ℓ r = i ∧ d.label = j)) = R.card := by
      let P : OrderedTree (Fin n) → Bool := fun c ↦ decide (ℓ r = i ∧ ℓ c.label = j)
      have hP : ((fun d ↦ decide (ℓ r = i ∧ d.label = j)) ∘ mapTree ℓ) = P := by
        funext c; simp [P, mapTree_label]
      rw [List.countP_map, hP, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (hcs_nodup.filter P)]
      refine Finset.card_bij (fun c _ ↦ (r, c.label)) ?_ ?_ ?_
      · intro c hc; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, P] at hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R]
        exact ⟨⟨c, hc.1, rfl⟩, hc.2⟩
      · intro c₁ hc₁ c₂ hc₂ heq
        simp only [List.mem_toFinset, List.mem_filter] at hc₁ hc₂
        obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hc₁.1
        obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hc₂.1
        have hidx := preorder_idx_eq hflat hi₁ hi₂ (label_mem_preorder _)
          ((Prod.mk.inj heq).2 ▸ label_mem_preorder _); subst hidx; rfl
      · rintro ⟨a, b⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, R] at hp
        rcases hp with ⟨⟨rfl, c, hc, rfl⟩, hℓ₁, hℓ₂⟩; refine ⟨c, ?_, rfl⟩
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, P]
        exact ⟨hc, hℓ₁, hℓ₂⟩
    have hsub_sum :
        ((cs.map (mapTree ℓ)).map (edgeCount i j)).sum = ∑ c ∈ cs.toFinset, (Sub c).card := by
      rw [List.map_map, sum_map_eq_sum_toFinset hcs_nodup]
      exact Finset.sum_congr rfl fun c hc ↦ ih c (List.mem_toFinset.mp hc)
        (hcs c (List.mem_toFinset.mp hc)).1
    rw [hset, Finset.card_union_of_disjoint hdisj_R, Finset.card_biUnion hdisj_sub, hR_card,
      hsub_sum]

private theorem treeOutDegFactProd_mapTree {n : ℕ} (ℓ : Fin n → ℤ)
    {T : OrderedTree (Fin n)} (h : (preorder T).Nodup) :
    treeOutDegFactProd (mapTree ℓ T) =
      ∏ v ∈ (preorder T).toFinset, (subtreeAt T v).children.length.factorial := by
  induction T using OrderedTree.ind with
  | node r cs ih =>
    obtain ⟨hflat, hcs⟩ := nodup_children_of_nodup_preorder h
    have hlab_nodup := nodup_children_labels h; rw [OrderedTree.children_node] at hlab_nodup
    have hcs_nodup : cs.Nodup := List.Nodup.of_map OrderedTree.label hlab_nodup
    rw [mapTree_node, treeOutDegFactProd_node, List.length_map, List.map_map]
    have hset : (preorder (.node r cs)).toFinset =
        insert r (cs.toFinset.biUnion fun c ↦ (preorder c).toFinset) := by
      ext v; simp only [preorder_node, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset,
        List.mem_flatten, List.mem_map, Finset.mem_biUnion]
      exact ⟨fun h ↦ h.elim Or.inl
          fun ⟨_, ⟨c, hc, rfl⟩, hv⟩ ↦ Or.inr ⟨c, hc, hv⟩,
        fun h ↦ h.elim Or.inl
          fun ⟨c, hc, hv⟩ ↦ Or.inr ⟨preorder c, ⟨c, hc, rfl⟩, hv⟩⟩
    have hr_not : r ∉ cs.toFinset.biUnion fun c ↦ (preorder c).toFinset := by
      simp only [Finset.mem_biUnion, List.mem_toFinset, not_exists, not_and]
      intro c hc hrc; exact (hcs c hc).2 hrc
    have hdisj : (cs.toFinset : Set (OrderedTree (Fin n))).PairwiseDisjoint
        fun c ↦ (preorder c).toFinset := by
      intro c₁ hc₁ c₂ hc₂ hne; rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hc₁)
      obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hc₂)
      have hidx := preorder_idx_eq hflat hi₁ hi₂ (List.mem_toFinset.mp hv₁)
        (List.mem_toFinset.mp hv₂); subst hidx; exact hne rfl
    have hsub_prod : (cs.map (treeOutDegFactProd ∘ mapTree ℓ)).prod =
        ∏ c ∈ cs.toFinset, ∏ v ∈ (preorder c).toFinset,
          (subtreeAt (.node r cs) v).children.length.factorial := by
      rw [prod_map_eq_prod_toFinset hcs_nodup]
      refine Finset.prod_congr rfl fun c hc ↦ ?_; dsimp only [Function.comp_def]
      rw [ih c (List.mem_toFinset.mp hc) (hcs c (List.mem_toFinset.mp hc)).1]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hc)
      have hrv : r ≠ v :=
        fun heq ↦ (hcs _ (List.getElem_mem hi)).2 (heq ▸ List.mem_toFinset.mp hv)
      simp only [subtreeAt, hrv, ↓reduceIte]
      rw [subtreeAtList_eq_of_mem_getElem cs hflat hi (List.mem_toFinset.mp hv)]
    rw [hset, Finset.prod_insert hr_not, Finset.prod_biUnion hdisj, ← hsub_prod]; simp [subtreeAt]

private theorem hasCayleyStepIncrements_rootedCayley_iff {n : ℕ} (S : Set Step)
    (T : ValidIDTree n) (ℓ : Fin n → ℤ) :
    HasCayleyStepIncrements S (rootedCayleyOfValidIDTree T) ℓ ↔
      HasStepIncrements S (mapTree ℓ T.1) := by
  rw [hasCayleyStepIncrements_def, hasStepIncrements_mapTree_iff]
  simp_rw [mem_cayleyChildren_rootedCayleyOfValidIDTree_iff]

private theorem hasCayleyEdgeProfile_rootedCayley_iff {n : ℕ} (x : ℤ → ℤ → ℕ)
    (T : ValidIDTree n) (ℓ : Fin n → ℤ) :
    HasCayleyEdgeProfile x (rootedCayleyOfValidIDTree T) ℓ ↔
      HasEdgeProfile x (mapTree ℓ T.1) := by
  rw [hasCayleyEdgeProfile_def, hasEdgeProfile_def]; refine forall₂_congr fun i j ↦ ?_
  rw [edgeCount_mapTree ℓ i j T.2.1]
  refine iff_of_eq (congrArg (· = x i j) (Nat.card_congr (Equiv.subtypeEquivRight fun p ↦ ?_)))
  rw [mem_cayleyChildren_rootedCayleyOfValidIDTree_iff]

private theorem treeOutDegFactProd_mapTree_validIDTree {n : ℕ} (T : ValidIDTree n)
    (ℓ : Fin n → ℤ) :
    treeOutDegFactProd (mapTree ℓ T.1) =
      ∏ v : Fin n, (cayleyChildren (rootedCayleyOfValidIDTree T) v).card.factorial := by
  have huniv : (preorder T.1).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun v ↦ List.mem_toFinset.mpr (mem_preorder_of_validIDTree T v)
  rw [treeOutDegFactProd_mapTree ℓ T.2.1, huniv]
  refine Finset.prod_congr rfl fun v _ ↦ congrArg Nat.factorial ?_
  rw [← List.length_map OrderedTree.label, childOrder_len T v]

private noncomputable def planePermEquivCayleyOrder (S : Set Step) (x : ℤ → ℤ → ℕ) :
    (SEmbeddedPlaneTrees S x × Equiv.Perm (Fin ((∑' p : ℤ × ℤ, x p.1 p.2) + 1))) ≃
      Σ p : SEmbeddedCayleyTrees S ((∑' p : ℤ × ℤ, x p.1 p.2) + 1) x,
        ∀ v : Fin ((∑' p : ℤ × ℤ, x p.1 p.2) + 1),
          Fin (cayleyChildren p.1.1 v).card ≃ cayleyChildren p.1.1 v := by
  let n := (∑' p : ℤ × ℤ, x p.1 p.2) + 1
  let P₁ : (Σ t : {t : OrderedTree ℤ // numVertices t = n},
      Fin n ≃ Fin (numVertices t.1)) → Prop :=
    fun z ↦ z.1.1.label = 0 ∧ HasStepIncrements S z.1.1 ∧ HasEdgeProfile x z.1.1
  let P₂ : (Σ C : RootedCayleyTree n,
        ∀ v : Fin n, Fin (cayleyChildren C v).card ≃ cayleyChildren C v) ×
      (Fin n → ℤ) → Prop :=
    fun w ↦ w.2 w.1.1.1.1 = 0 ∧ HasCayleyStepIncrements S w.1.1 w.2 ∧
      HasCayleyEdgeProfile x w.1.1 w.2
  let e₁ : (SEmbeddedPlaneTrees S x × Equiv.Perm (Fin n)) ≃ Subtype P₁ :=
    { toFun := fun ⟨⟨⟨t, ht⟩, hstep, _, hprof⟩, π⟩ ↦
        ⟨⟨⟨t, numVertices_eq_of_hasEdgeProfile hprof⟩,
          π.trans (finCastEquiv (numVertices_eq_of_hasEdgeProfile hprof).symm)⟩,
          ((isWellLabelled_iff 0 t).mp ht).1, hstep, hprof⟩
      invFun := fun ⟨⟨⟨t, ht⟩, π⟩, hroot, hstep, hprof⟩ ↦
        ⟨⟨⟨t, (isWellLabelled_iff 0 t).mpr
            ⟨hroot, isWellIncrement_of_hasStepIncrements hstep⟩⟩,
          hstep, allOutDegIn_univ t, hprof⟩, π.trans (finCastEquiv ht)⟩
      left_inv := fun _ ↦ Prod.ext (Subtype.ext (Subtype.ext rfl)) (Equiv.ext fun _ ↦ rfl)
      right_inv := fun _ ↦ Subtype.ext (Sigma.ext rfl
        (equiv_heq_of_symm_eq rfl _ _ fun i ↦ by simp [finCastEquiv])) }
  let e_mid := (orderedTreePermEquivValidIDTree n).trans
    (Equiv.prodCongr (validIDTreeEquivCayleyOrder n) (Equiv.refl (Fin n → ℤ)))
  have he_mid : ∀ z, P₁ z ↔ P₂ (e_mid z) := fun z ↦ by
    have hz := ((orderedTreePermEquivValidIDTree n).symm_apply_apply z).symm
    rcases htl : orderedTreePermEquivValidIDTree n z with ⟨T, ℓ⟩; rw [htl] at hz
    have hfst : z.1.1 = mapTree ℓ T.1 := by rw [hz]; rfl
    have he_mid_eq :
        e_mid z = (⟨rootedCayleyOfValidIDTree T, childOrderOfValidIDTree T⟩, ℓ) := by
      dsimp only [e_mid, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply]
      rw [htl]; rfl
    rw [he_mid_eq]; dsimp only [P₁, P₂]; rw [hfst, mapTree_label]
    exact and_congr Iff.rfl (and_congr (hasCayleyStepIncrements_rootedCayley_iff S T ℓ).symm
      (hasCayleyEdgeProfile_rootedCayley_iff x T ℓ).symm)
  let e₃ : Subtype P₂ ≃ Σ p : SEmbeddedCayleyTrees S n x,
      ∀ v : Fin n, Fin (cayleyChildren p.1.1 v).card ≃ cayleyChildren p.1.1 v :=
    { toFun := fun ⟨⟨⟨C, σ⟩, ℓ⟩, h⟩ ↦ ⟨⟨⟨C, ℓ⟩, h⟩, σ⟩
      invFun := fun ⟨⟨⟨C, ℓ⟩, h⟩, σ⟩ ↦ ⟨⟨⟨C, σ⟩, ℓ⟩, h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (e₁.trans (Equiv.subtypeEquiv e_mid he_mid)).trans e₃

private theorem planePermEquivCayleyOrder_outDegFact (S : Set Step) (x : ℤ → ℤ → ℕ)
    (a : SEmbeddedPlaneTrees S x × Equiv.Perm (Fin ((∑' p : ℤ × ℤ, x p.1 p.2) + 1))) :
    treeOutDegFactProd a.1.1.1 =
      ∏ v : Fin ((∑' p : ℤ × ℤ, x p.1 p.2) + 1),
        (cayleyChildren (planePermEquivCayleyOrder S x a).1.1.1 v).card.factorial := by
  let n := (∑' p : ℤ × ℤ, x p.1 p.2) + 1
  let z : Σ t : {t : OrderedTree ℤ // numVertices t = n}, Fin n ≃ Fin (numVertices t.1) :=
    ⟨⟨a.1.1.1, numVertices_eq_of_hasEdgeProfile a.1.2.2.2⟩,
      a.2.trans (finCastEquiv (numVertices_eq_of_hasEdgeProfile a.1.2.2.2).symm)⟩
  have hz := ((orderedTreePermEquivValidIDTree n).symm_apply_apply z).symm
  rcases htl : orderedTreePermEquivValidIDTree n z with ⟨T, ℓ⟩; rw [htl] at hz
  have hfst : a.1.1.1 = mapTree ℓ T.1 := by change z.1.1 = mapTree ℓ T.1; rw [hz]; rfl
  have hC : (planePermEquivCayleyOrder S x a).1.1.1 = rootedCayleyOfValidIDTree T := by
    dsimp only [planePermEquivCayleyOrder, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
      Equiv.prodCongr_apply]
    change ((validIDTreeEquivCayleyOrder n) ((orderedTreePermEquivValidIDTree n) z).1).1 = _
    rw [htl]; rfl
  rw [hfst, hC, treeOutDegFactProd_mapTree_validIDTree]

/-- Exact factorial-weighted bijection between $\mathcal{S}$-embedded plane trees and
$\mathcal{S}$-embedded rooted Cayley trees with vertical edge profile `x`:
$$\sum_{t \in \mathcal{T}^{\mathcal{S}}_{\text{plane}}(\underline{x})}
  \frac{1}{\prod_{v \in t} \deg^+(v)!}
= \frac{\mathrm{Card}(\mathcal{T}^{\mathcal{S}}_{\text{Cayley}}(\underline{x}))}{(N+1)!},$$
where $N = \sum_{i, j} x_{i, j}$. -/
theorem sum_plane_outDegFact_inv_eq_cayley (S : Set Step) (x : ℤ → ℤ → ℕ) :
    ∑' t : SEmbeddedPlaneTrees S x, (treeOutDegFactProd t.1.1 : ℝ)⁻¹ =
      (Nat.card (SEmbeddedCayleyTrees S ((∑' p : ℤ × ℤ, x p.1 p.2) + 1) x) : ℝ) /
        (((∑' p : ℤ × ℤ, x p.1 p.2) + 1).factorial : ℝ) := by
  let n := (∑' p : ℤ × ℤ, x p.1 p.2) + 1
  let _ : Fintype (SEmbeddedPlaneTrees S x) :=
    @Fintype.ofFinite _ (finite_sEmbeddedAaryTrees S Set.univ x)
  let _ : Fintype (SEmbeddedCayleyTrees S n x) :=
    @Fintype.ofFinite _ (finite_sEmbeddedCayleyTrees S n x)
  rw [tsum_fintype]
  have hsum :
      ∑ a : SEmbeddedPlaneTrees S x × Equiv.Perm (Fin n),
          (treeOutDegFactProd a.1.1.1 : ℝ)⁻¹ =
        ∑ b : Σ p : SEmbeddedCayleyTrees S n x,
          ∀ v : Fin n, Fin (cayleyChildren p.1.1 v).card ≃ cayleyChildren p.1.1 v,
          (∏ v : Fin n, ((cayleyChildren b.1.1.1 v).card.factorial : ℝ))⁻¹ := by
    refine Fintype.sum_equiv (planePermEquivCayleyOrder S x) _ _ fun a ↦ ?_
    rw [planePermEquivCayleyOrder_outDegFact S x a]; push_cast; rfl
  have hlhs :
      ∑ a : SEmbeddedPlaneTrees S x × Equiv.Perm (Fin n),
          (treeOutDegFactProd a.1.1.1 : ℝ)⁻¹ =
        (n.factorial : ℝ) *
          ∑ t : SEmbeddedPlaneTrees S x, (treeOutDegFactProd t.1.1 : ℝ)⁻¹ := by
    rw [Fintype.sum_prod_type_right]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hrhs :
      ∑ b : Σ p : SEmbeddedCayleyTrees S n x,
          ∀ v : Fin n, Fin (cayleyChildren p.1.1 v).card ≃ cayleyChildren p.1.1 v,
          (∏ v : Fin n, ((cayleyChildren b.1.1.1 v).card.factorial : ℝ))⁻¹ =
        (Nat.card (SEmbeddedCayleyTrees S n x) : ℝ) := by
    rw [Fintype.sum_sigma, Nat.card_eq_fintype_card]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul]
    have hcard_eq : ∀ p : SEmbeddedCayleyTrees S n x,
        ((∏ v : Fin n, Fintype.card (Fin (cayleyChildren p.1.1 v).card ≃
            cayleyChildren p.1.1 v) : ℕ) : ℝ) *
          (∏ v : Fin n, ((cayleyChildren p.1.1 v).card.factorial : ℝ))⁻¹ = 1 := fun p ↦ by
      have hprod : (∏ v : Fin n, Fintype.card (Fin (cayleyChildren p.1.1 v).card ≃
            cayleyChildren p.1.1 v) : ℕ) =
          ∏ v : Fin n, (cayleyChildren p.1.1 v).card.factorial := by
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        let e : (Fin (cayleyChildren p.1.1 v).card ≃ cayleyChildren p.1.1 v) ≃
            Equiv.Perm (Fin (cayleyChildren p.1.1 v).card) :=
          Equiv.equivCongr (Equiv.refl _)
            ((Fintype.equivFin (cayleyChildren p.1.1 v)).trans (finCastEquiv (Fintype.card_coe _)))
        rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]
      rw [hprod]; push_cast; exact mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun v _ ↦
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    simp_rw [hcard_eq]; simp
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (by rw [mul_comm]; exact hlhs.symm.trans (hsum.trans hrhs))

/-- `ENNReal` (`ℝ≥0∞`) version of `sum_plane_outDegFact_inv_eq_cayley`. -/
theorem sum_plane_outDegFact_inv_eq_cayley_ennreal (S : Set Step) (x : ℤ → ℤ → ℕ) :
    ∑' t : SEmbeddedPlaneTrees S x, (treeOutDegFactProd t.1.1 : ℝ≥0∞)⁻¹ =
      (Nat.card (SEmbeddedCayleyTrees S ((∑' p : ℤ × ℤ, x p.1 p.2) + 1) x) : ℝ≥0∞) /
        (((∑' p : ℤ × ℤ, x p.1 p.2) + 1).factorial : ℝ≥0∞) := by
  let n := (∑' p : ℤ × ℤ, x p.1 p.2) + 1
  let _ : Fintype (SEmbeddedPlaneTrees S x) :=
    @Fintype.ofFinite _ (finite_sEmbeddedAaryTrees S Set.univ x)
  let _ : Fintype (SEmbeddedCayleyTrees S n x) :=
    @Fintype.ofFinite _ (finite_sEmbeddedCayleyTrees S n x)
  have hreal := sum_plane_outDegFact_inv_eq_cayley S x; rw [tsum_fintype] at hreal ⊢
  have hcard : ∀ t : SEmbeddedPlaneTrees S x, (treeOutDegFactProd t.1.1 : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (treeOutDegFactProd t.1.1 : ℝ)⁻¹ := fun t ↦ by
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (treeOutDegFactProd_pos t.1.1)),
      ENNReal.ofReal_natCast]
  simp_rw [hcard]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)), hreal,
    ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  simp only [ENNReal.ofReal_natCast]

end Papers.arxiv_2611_12525
