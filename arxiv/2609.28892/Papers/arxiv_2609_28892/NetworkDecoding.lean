module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexuan Liu, "Trident Tableaux for
   Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux",
   arXiv:2609.28892, https://arxiv.org/abs/2609.28892v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28892.NetworkEncoding

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Decoding Trident-Shape Tableaux and Leaf Permutations into Networks

Formalizes the inverse decoding construction from Section 2.1 of
Hexuan Liu, *Trident Tableaux for Tree-Child Networks with One Reticulation Node: A Bijection with
Two-Wall Tableaux* (`arXiv:2609.28892v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): given `T : TridentShapeTableau n` and
`π : Equiv.Perm (Fin (n + 1))`, we build `decodeNetRaw T π` on `DecodeVertex T`, transport to
`decodeNet T π : OneRetTreeChild (Fin (2 * (n + 1) + 2)) (n + 1)`, and equip it with
`decodeFreeChoice T π`.

## Main declarations

- `Papers.arxiv_2609_28892.DecodeVertex`, `Papers.arxiv_2609_28892.decodeVertexEquiv`,
  `Papers.arxiv_2609_28892.compIdxT`, `Papers.arxiv_2609_28892.firstInComp`,
  `Papers.arxiv_2609_28892.nextInComp`, `Papers.arxiv_2609_28892.otherTreeTarget`,
  `Papers.arxiv_2609_28892.compPredVertex`, `Papers.arxiv_2609_28892.decodeDigraph`,
  `Papers.arxiv_2609_28892.decodeNetRaw`, `Papers.arxiv_2609_28892.decodeFreeChoiceRaw`,
  `Papers.arxiv_2609_28892.decodeNet`, `Papers.arxiv_2609_28892.decodeFreeChoice`

## Source correspondence

- `arxiv.tex` §2.1: inverse construction reconstructing `(N, ch)`
  from `(T, π)`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2609_28892

/-- Concrete vertex type for the decoded network of `T : TridentShapeTableau n`: the root,
`n + 1` leaves, `n + 1` tree nodes indexed by non-top entries of `T`, and `1` reticulation node. -/
inductive DecodeVertex {n : ℕ} (T : TridentShapeTableau n) : Type
  | /-- Unique root vertex. -/ root : DecodeVertex T
  | /-- Leaf vertex labelled by `i : Fin (n + 1)`. -/ leaf (i : Fin (n + 1)) : DecodeVertex T
  | /-- Tree node indexed by a non-top entry `p` of `T`. -/
    tree (p : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top}) : DecodeVertex T
  | /-- Unique reticulation vertex. -/ ret : DecodeVertex T
  deriving DecidableEq

private theorem cellEquiv_symm_ne_inr_inl {n : ℕ} {T : TridentShapeTableau n}
    {p : Fin (2 * n + 1)} (hp : T.rowSymbolAt p ≠ .top) (c : Fin n) :
    T.cellEquiv.symm p ≠ Sum.inr (Sum.inl c) := fun h ↦
  hp ((T.cellEquiv_symm_eq_inr_inl_iff p c).mp h ▸ T.rowSymbolAt_top c)

/-- Equivalence between non-top entries of `T` and `Fin n ⊕ Unit` (`middle` and `bottom`). -/
def nonTopEquiv {n : ℕ} (T : TridentShapeTableau n) :
    {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top} ≃ Fin n ⊕ Unit where
  toFun p := match T.cellEquiv.symm p.1 with | .inl c => .inl c | .inr _ => .inr ()
  invFun | .inl c => ⟨T.middle c, by simp⟩ | .inr () => ⟨T.bottom, by simp⟩
  left_inv p := by
    apply Subtype.ext; rcases h : T.cellEquiv.symm p.1 with c | (c | ⟨⟩)
    · dsimp only; rw [h]; exact ((T.cellEquiv_symm_eq_inl_iff p.1 c).mp h).symm
    · exact absurd h (cellEquiv_symm_ne_inr_inl p.2 c)
    · dsimp only; rw [h]; exact ((T.cellEquiv_symm_eq_inr_inr_iff p.1).mp h).symm
  right_inv x := by rcases x with c | ⟨⟩ <;> simp

/-- Equivalence decomposing `DecodeVertex T` into `Unit ⊕ Fin (n + 1) ⊕ (Fin n ⊕ Unit) ⊕ Unit`. -/
def decodeSumEquiv {n : ℕ} (T : TridentShapeTableau n) :
    DecodeVertex T ≃ Unit ⊕ Fin (n + 1) ⊕ (Fin n ⊕ Unit) ⊕ Unit where
  toFun x := match x with
    | .root => .inl () | .leaf i => .inr (.inl i)
    | .tree p => .inr (.inr (.inl (nonTopEquiv T p))) | .ret => .inr (.inr (.inr ()))
  invFun x := match x with
    | .inl () => .root | .inr (.inl i) => .leaf i
    | .inr (.inr (.inl y)) => .tree ((nonTopEquiv T).symm y) | .inr (.inr (.inr ())) => .ret
  left_inv x := by cases x <;> simp
  right_inv x := by rcases x with ⟨⟩ | i | (x | ⟨⟩) <;> simp

instance instFintypeDecodeVertex {n : ℕ} (T : TridentShapeTableau n) :
    Fintype (DecodeVertex T) := Fintype.ofEquiv _ (decodeSumEquiv T).symm

/-- `DecodeVertex T` has cardinality `2 * (n + 1) + 2`. -/
theorem card_decodeVertex {n : ℕ} (T : TridentShapeTableau n) :
    Fintype.card (DecodeVertex T) = 2 * (n + 1) + 2 := by
  rw [Fintype.card_congr (decodeSumEquiv T)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega

/-- Canonical equivalence from `DecodeVertex T` to `Fin (2 * (n + 1) + 2)`. -/
noncomputable def decodeVertexEquiv {n : ℕ} (T : TridentShapeTableau n) :
    DecodeVertex T ≃ Fin (2 * (n + 1) + 2) :=
  Fintype.equivFinOfCardEq (card_decodeVertex T)

private theorem card_fin_lt' (n : ℕ) (j : Fin n) : #{i : Fin n | i < j} = j.val := by
  rw [← Fintype.card_subtype (· < j)]
  exact (Fintype.card_congr ⟨fun x ↦ ⟨x.1.val, x.2⟩,
    fun i ↦ ⟨⟨i.val, i.isLt.trans j.isLt⟩, i.isLt⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
    (Fintype.card_fin j.val)

/-- Path-component index in `Fin (n + 1)` of entry `p : Fin (2 * n + 1)` in `T`, counting
top-row entries of `T` at or before `p`. -/
def compIdxT {n : ℕ} (T : TridentShapeTableau n) (p : Fin (2 * n + 1)) : Fin (n + 1) :=
  ⟨#{c : Fin n | T.top c ≤ p}, Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

lemma compIdxT_val {n : ℕ} (T : TridentShapeTableau n) (p : Fin (2 * n + 1)) :
    (compIdxT T p).val = #{c : Fin n | T.top c ≤ p} := by rfl
theorem compIdxT_monotone {n : ℕ} (T : TridentShapeTableau n) : Monotone (compIdxT T) :=
  fun _ _ hpq ↦ by
    rw [Fin.le_def, compIdxT_val, compIdxT_val]
    exact Finset.card_le_card fun c hc ↦ by
      simp only [mem_filter, mem_univ, true_and] at hc ⊢; exact le_trans hc hpq

/-- `compIdxT T p < c.succ` holds if and only if `p < T.top c`. -/
theorem compIdxT_lt_succ_iff {n : ℕ} (T : TridentShapeTableau n) (p : Fin (2 * n + 1))
    (c : Fin n) : compIdxT T p < c.succ ↔ p < T.top c := by
  refine ⟨fun hlt ↦ by_contra fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · rw [not_lt] at hle
    have hcard := Finset.card_le_card (s := Finset.univ.filter fun c' : Fin n ↦ c' < c)
      (t := (Finset.univ.filter fun c' : Fin n ↦ T.top c' ≤ p).erase c) fun c' hc' ↦ by
        simp only [mem_filter, mem_univ, true_and, mem_erase] at hc' ⊢
        exact ⟨ne_of_lt hc', le_trans (T.top_strictMono hc').le hle⟩
    have hmem : c ∈ Finset.univ.filter fun c' : Fin n ↦ T.top c' ≤ p := by simpa using hle
    have := Finset.card_pos.mpr ⟨c, hmem⟩
    rw [card_fin_lt', Finset.card_erase_of_mem hmem] at hcard
    rw [Fin.lt_def, compIdxT_val] at hlt; change _ < c.val + 1 at hlt; omega
  · have hcard := Finset.card_le_card (s := Finset.univ.filter fun c' : Fin n ↦ T.top c' ≤ p)
      (t := Finset.univ.filter fun c' : Fin n ↦ c' < c) fun c' hc' ↦ by
        simp only [mem_filter, mem_univ, true_and] at hc' ⊢
        exact T.top_strictMono.lt_iff_lt.mp (lt_of_le_of_lt hc' hlt)
    rw [card_fin_lt'] at hcard; rw [Fin.lt_def, compIdxT_val]; exact Nat.lt_succ_of_le hcard

theorem succ_le_compIdxT_iff {n : ℕ} (T : TridentShapeTableau n) (p : Fin (2 * n + 1))
    (c : Fin n) : c.succ ≤ compIdxT T p ↔ T.top c ≤ p := by
  rw [← not_lt, compIdxT_lt_succ_iff, not_lt]
@[simp] theorem compIdxT_top {n : ℕ} (T : TridentShapeTableau n) (c : Fin n) :
    compIdxT T (T.top c) = c.succ := by
  refine le_antisymm ?_ ((succ_le_compIdxT_iff T (T.top c) c).mpr le_rfl)
  rw [← not_lt]; intro hgt
  have hsub := Finset.card_le_card (s := Finset.univ.filter fun c' : Fin n ↦ T.top c' ≤ T.top c)
    (t := insert c (Finset.univ.filter fun c' : Fin n ↦ c' < c)) fun c' hc' ↦ by
      simp only [mem_filter, mem_univ, true_and, mem_insert, T.top_strictMono.le_iff_le] at hc' ⊢
      exact le_iff_eq_or_lt.mp hc'
  rw [Finset.card_insert_of_notMem (by simp), card_fin_lt'] at hsub
  rw [Fin.lt_def, compIdxT_val] at hgt; change c.val + 1 < _ at hgt; omega
theorem compIdxT_middle_lt {n : ℕ} (T : TridentShapeTableau n) (c : Fin n) :
    compIdxT T (T.middle c) < c.succ :=
  (compIdxT_lt_succ_iff T (T.middle c) c).mpr (T.middle_lt_top c)
theorem compIdxT_bottom_lt {n : ℕ} (T : TridentShapeTableau n) :
    compIdxT T T.bottom < T.bottomCol.succ :=
  (compIdxT_lt_succ_iff T T.bottom T.bottomCol).mpr
    (lt_trans T.bottom_lt_middle (T.middle_lt_top T.bottomCol))

/-- Non-top positions of `T` lying in path-component `i : Fin (n + 1)`. -/
def compNonTop {n : ℕ} (T : TridentShapeTableau n) (i : Fin (n + 1)) :
    Finset (Fin (2 * n + 1)) :=
  Finset.univ.filter fun p ↦ compIdxT T p = i ∧ T.rowSymbolAt p ≠ .top
@[simp] theorem mem_compNonTop {n : ℕ} (T : TridentShapeTableau n) (i : Fin (n + 1))
    (p : Fin (2 * n + 1)) :
    p ∈ compNonTop T i ↔ compIdxT T p = i ∧ T.rowSymbolAt p ≠ .top := by simp [compNonTop]

/-- Non-top positions strictly after `p` within the same path-component of `T`. -/
def nextNonTop {n : ℕ} (T : TridentShapeTableau n) (p : Fin (2 * n + 1)) :
    Finset (Fin (2 * n + 1)) :=
  (compNonTop T (compIdxT T p)).filter (fun q ↦ p < q)

@[simp] theorem mem_nextNonTop {n : ℕ} (T : TridentShapeTableau n) (p q : Fin (2 * n + 1)) :
    q ∈ nextNonTop T p ↔ p < q ∧ compIdxT T q = compIdxT T p ∧ T.rowSymbolAt q ≠ .top := by
  simp only [nextNonTop, mem_filter, mem_compNonTop]; tauto

private def minOrLeaf {n : ℕ} (T : TridentShapeTableau n) (π : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (2 * n + 1))) (hS : ∀ r ∈ S, T.rowSymbolAt r ≠ .top)
    (i : Fin (n + 1)) : DecodeVertex T :=
  if h : S.Nonempty then .tree ⟨S.min' h, hS _ (S.min'_mem h)⟩ else .leaf (π i)

private theorem minOrLeaf_ne {n : ℕ} {T : TridentShapeTableau n}
    {π : Equiv.Perm (Fin (n + 1))} {S : Finset (Fin (2 * n + 1))}
    {hS : ∀ r ∈ S, T.rowSymbolAt r ≠ .top} {i : Fin (n + 1)} :
    minOrLeaf T π S hS i ≠ .root ∧ minOrLeaf T π S hS i ≠ .ret := by
  rw [minOrLeaf]; split_ifs <;> constructor <;> intro h <;> cases h

private theorem minOrLeaf_eq_tree_iff {n : ℕ} {T : TridentShapeTableau n}
    {π : Equiv.Perm (Fin (n + 1))} {S : Finset (Fin (2 * n + 1))}
    {hS : ∀ r ∈ S, T.rowSymbolAt r ≠ .top} {i : Fin (n + 1)}
    (q : {q : Fin (2 * n + 1) // T.rowSymbolAt q ≠ .top}) :
    minOrLeaf T π S hS i = .tree q ↔ q.1 ∈ S ∧ ∀ r ∈ S, q.1 ≤ r := by
  rw [minOrLeaf]; split_ifs with h
  · refine ⟨fun heq ↦ ?_, fun ⟨hq, hmin⟩ ↦ congrArg _ (Subtype.ext
      (le_antisymm (S.min'_le q.1 hq) (hmin _ (S.min'_mem h))))⟩
    rw [congrArg Subtype.val (DecodeVertex.tree.inj heq).symm]
    exact ⟨S.min'_mem h, fun r hr ↦ S.min'_le r hr⟩
  · exact ⟨(fun hc ↦ by cases hc), (fun ⟨hq, _⟩ ↦ (h ⟨q.1, hq⟩).elim)⟩

private theorem minOrLeaf_eq_leaf_iff {n : ℕ} {T : TridentShapeTableau n}
    {π : Equiv.Perm (Fin (n + 1))} {S : Finset (Fin (2 * n + 1))}
    {hS : ∀ r ∈ S, T.rowSymbolAt r ≠ .top} {i : Fin (n + 1)} (l : Fin (n + 1)) :
    minOrLeaf T π S hS i = .leaf l ↔ S = ∅ ∧ π i = l := by
  rw [minOrLeaf]; split_ifs with h
  · exact ⟨(fun hc ↦ by cases hc), (fun ⟨he, _⟩ ↦ (Finset.not_nonempty_empty (he ▸ h)).elim)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    exact ⟨fun heq ↦ ⟨h, DecodeVertex.leaf.inj heq⟩, fun ⟨_, hl⟩ ↦ congrArg DecodeVertex.leaf hl⟩

/-- First non-root vertex along path-component `i : Fin (n + 1)` in the decoded network. -/
def firstInComp {n : ℕ} (T : TridentShapeTableau n) (π : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) : DecodeVertex T :=
  minOrLeaf T π (compNonTop T i) (fun _ hr ↦ ((mem_compNonTop T i _).mp hr).2) i

theorem firstInComp_ne_root {n : ℕ} (T : TridentShapeTableau n) (π : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) : firstInComp T π i ≠ .root := minOrLeaf_ne.1
theorem firstInComp_ne_ret {n : ℕ} (T : TridentShapeTableau n) (π : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) : firstInComp T π i ≠ .ret := minOrLeaf_ne.2
theorem firstInComp_eq_tree_iff {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1))
    (q : {q : Fin (2 * n + 1) // T.rowSymbolAt q ≠ .top}) :
    firstInComp T π i = .tree q ↔ q.1 ∈ compNonTop T i ∧ ∀ r ∈ compNonTop T i, q.1 ≤ r :=
  minOrLeaf_eq_tree_iff q
theorem firstInComp_eq_leaf_iff {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) (l : Fin (n + 1)) :
    firstInComp T π i = .leaf l ↔ compNonTop T i = ∅ ∧ π i = l := minOrLeaf_eq_leaf_iff l

/-- Next vertex along the path-component of `p` after `.tree p`. -/
def nextInComp {n : ℕ} (T : TridentShapeTableau n) (π : Equiv.Perm (Fin (n + 1)))
    (p : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top}) : DecodeVertex T :=
  minOrLeaf T π (nextNonTop T p.1) (fun _ hr ↦ ((mem_nextNonTop T p.1 _).mp hr).2.2)
    (compIdxT T p.1)

theorem nextInComp_ne_root {n : ℕ} (T : TridentShapeTableau n) (π : Equiv.Perm (Fin (n + 1)))
    (p : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top}) :
    nextInComp T π p ≠ .root := minOrLeaf_ne.1
theorem nextInComp_ne_ret {n : ℕ} (T : TridentShapeTableau n) (π : Equiv.Perm (Fin (n + 1)))
    (p : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top}) :
    nextInComp T π p ≠ .ret := minOrLeaf_ne.2
theorem nextInComp_eq_tree_iff {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (p q : {x : Fin (2 * n + 1) // T.rowSymbolAt x ≠ .top}) :
    nextInComp T π p = .tree q ↔ q.1 ∈ nextNonTop T p.1 ∧ ∀ r ∈ nextNonTop T p.1, q.1 ≤ r :=
  minOrLeaf_eq_tree_iff q
theorem nextInComp_eq_leaf_iff {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (p : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top})
    (l : Fin (n + 1)) :
    nextInComp T π p = .leaf l ↔ nextNonTop T p.1 = ∅ ∧ π (compIdxT T p.1) = l :=
  minOrLeaf_eq_leaf_iff l

theorem firstInComp_injective {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) : Injective (firstInComp T π) := by
  intro i₁ i₂ h; rcases h1 : firstInComp T π i₁ with _ | l | q | _
  · exact absurd h1 (firstInComp_ne_root T π i₁)
  · exact π.injective (((firstInComp_eq_leaf_iff T π i₁ l).mp h1).2.trans
      ((firstInComp_eq_leaf_iff T π i₂ l).mp (h.symm.trans h1)).2.symm)
  · exact ((mem_compNonTop T i₁ q.1).mp ((firstInComp_eq_tree_iff T π i₁ q).mp h1).1).1.symm.trans
      ((mem_compNonTop T i₂ q.1).mp ((firstInComp_eq_tree_iff T π i₂ q).mp (h.symm.trans h1)).1).1
  · exact absurd h1 (firstInComp_ne_ret T π i₁)

theorem firstInComp_ne_nextInComp {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1))
    (p : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top}) :
    firstInComp T π i ≠ nextInComp T π p := by
  intro h; rcases h1 : firstInComp T π i with _ | l | q | _
  · exact firstInComp_ne_root T π i h1
  · obtain ⟨hemp, hl1⟩ := (firstInComp_eq_leaf_iff T π i l).mp h1
    have hp : p.1 ∈ compNonTop T i := (mem_compNonTop T i p.1).mpr
      ⟨π.injective (((nextInComp_eq_leaf_iff T π p l).mp (h.symm.trans h1)).2.trans hl1.symm), p.2⟩
    rw [hemp] at hp; exact notMem_empty _ hp
  · obtain ⟨hq1, hmin⟩ := (firstInComp_eq_tree_iff T π i q).mp h1
    obtain ⟨hlt, hidx, _⟩ := (mem_nextNonTop T p.1 q.1).mp
      ((nextInComp_eq_tree_iff T π p q).mp (h.symm.trans h1)).1
    exact absurd (hmin p.1 ((mem_compNonTop T i p.1).mpr
      ⟨hidx.symm.trans ((mem_compNonTop T i q.1).mp hq1).1, p.2⟩)) (not_le_of_gt hlt)
  · exact firstInComp_ne_ret T π i h1

private theorem nextInComp_lt_false {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) {a b : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top}}
    (hlt : a.1 < b.1) (hidx : compIdxT T a.1 = compIdxT T b.1)
    (heq : nextInComp T π a = nextInComp T π b) : False := by
  rcases h1 : nextInComp T π a with _ | l | q | _
  · exact nextInComp_ne_root T π a h1
  · have hb : b.1 ∈ nextNonTop T a.1 := (mem_nextNonTop T a.1 b.1).mpr ⟨hlt, hidx.symm, b.2⟩
    rw [((nextInComp_eq_leaf_iff T π a l).mp h1).1] at hb; exact notMem_empty _ hb
  · obtain ⟨_, hm1⟩ := (nextInComp_eq_tree_iff T π a q).mp h1
    obtain ⟨hlt2, _, _⟩ := (mem_nextNonTop T b.1 q.1).mp
      ((nextInComp_eq_tree_iff T π b q).mp (heq.symm.trans h1)).1
    exact absurd (hm1 b.1 ((mem_nextNonTop T a.1 b.1).mpr ⟨hlt, hidx.symm, b.2⟩))
      (not_le_of_gt hlt2)
  · exact nextInComp_ne_ret T π a h1

theorem nextInComp_injective {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) : Injective (nextInComp T π) := by
  intro p₁ p₂ h
  have hidx : compIdxT T p₁.1 = compIdxT T p₂.1 := by
    rcases h1 : nextInComp T π p₁ with _ | l | q | _
    · exact absurd h1 (nextInComp_ne_root T π p₁)
    · exact π.injective (((nextInComp_eq_leaf_iff T π p₁ l).mp h1).2.trans
        ((nextInComp_eq_leaf_iff T π p₂ l).mp (h.symm.trans h1)).2.symm)
    · exact ((mem_nextNonTop T p₁.1 q.1).mp ((nextInComp_eq_tree_iff T π p₁ q).mp h1).1).2.1.symm
        |>.trans ((mem_nextNonTop T p₂.1 q.1).mp
          ((nextInComp_eq_tree_iff T π p₂ q).mp (h.symm.trans h1)).1).2.1
    · exact absurd h1 (nextInComp_ne_ret T π p₁)
  apply Subtype.ext; rcases lt_trichotomy p₁.1 p₂.1 with hlt | heq | hgt
  exacts [(nextInComp_lt_false T π hlt hidx h).elim, heq,
    (nextInComp_lt_false T π hgt hidx.symm h.symm).elim]

/-- Second outgoing target of tree node `.tree p` in `decodeDigraph T π`. -/
def otherTreeTarget {n : ℕ} (T : TridentShapeTableau n) (π : Equiv.Perm (Fin (n + 1)))
    (p : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top}) : DecodeVertex T :=
  match T.cellEquiv.symm p.1 with
  | .inl c => if c = T.bottomCol then .ret else firstInComp T π c.succ
  | .inr _ => .ret

@[simp] theorem otherTreeTarget_middle {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (c : Fin n) (hp : T.rowSymbolAt (T.middle c) ≠ .top) :
    otherTreeTarget T π ⟨T.middle c, hp⟩ =
      if c = T.bottomCol then .ret else firstInComp T π c.succ := by simp [otherTreeTarget]

@[simp] theorem otherTreeTarget_bottom {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (hp : T.rowSymbolAt T.bottom ≠ .top) :
    otherTreeTarget T π ⟨T.bottom, hp⟩ = .ret := by simp [otherTreeTarget]

theorem otherTreeTarget_eq_ret_iff {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (p : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top}) :
    otherTreeTarget T π p = .ret ↔ p.1 = T.bottom ∨ p.1 = T.middle T.bottomCol := by
  rw [otherTreeTarget]; rcases h : T.cellEquiv.symm p.1 with c | (c | ⟨⟩)
  · have hm : p.1 = T.middle c := (T.cellEquiv_symm_eq_inl_iff p.1 c).mp h
    dsimp only; split_ifs with hc
    · subst hc; exact iff_of_true rfl (.inr hm)
    · refine ⟨fun hret ↦ (firstInComp_ne_ret T π c.succ hret).elim, fun hbm ↦ ?_⟩
      exact hbm.elim (fun hb ↦ (T.bottom_ne_middle c (hb.symm.trans hm)).elim)
        fun hm' ↦ (hc (T.middle_strictMono.injective (hm.symm.trans hm'))).elim
  · exact absurd h (cellEquiv_symm_ne_inr_inl p.2 c)
  · exact iff_of_true rfl (.inl ((T.cellEquiv_symm_eq_inr_inr_iff p.1).mp h))

theorem otherTreeTarget_ne_nextInComp {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (p : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top}) :
    otherTreeTarget T π p ≠ nextInComp T π p := by
  rw [otherTreeTarget]; rcases h : T.cellEquiv.symm p.1 with c | (c | ⟨⟩)
  · dsimp only; split_ifs
    exacts [(nextInComp_ne_ret T π p).symm, firstInComp_ne_nextInComp T π c.succ p]
  · exact absurd h (cellEquiv_symm_ne_inr_inl p.2 c)
  · exact (nextInComp_ne_ret T π p).symm

/-- Unique vertex whose outgoing edge starts path-component `i : Fin (n + 1)` at `firstInComp`. -/
def compPredVertex {n : ℕ} (T : TridentShapeTableau n) (i : Fin (n + 1)) : DecodeVertex T :=
  Fin.cases .root
    (fun c ↦ if c = T.bottomCol then .ret else .tree ⟨T.middle c, by simp⟩) i

@[simp] theorem compPredVertex_zero {n : ℕ} (T : TridentShapeTableau n) :
    compPredVertex T 0 = .root := by rfl
@[simp] theorem compPredVertex_succ {n : ℕ} (T : TridentShapeTableau n) (c : Fin n) :
    compPredVertex T c.succ =
      if c = T.bottomCol then .ret else .tree ⟨T.middle c, by simp⟩ := by rfl

/-- Directed graph of the decoded network associated to `(T, π)`. -/
def decodeDigraph {n : ℕ} (T : TridentShapeTableau n) (π : Equiv.Perm (Fin (n + 1))) :
    Digraph (DecodeVertex T) where
  Adj u v := match u with
    | .root => v = firstInComp T π 0 | .leaf _ => False
    | .ret => v = firstInComp T π T.bottomCol.succ
    | .tree p => v = nextInComp T π p ∨ v = otherTreeTarget T π p

@[simp] theorem decodeDigraph_adj_root {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (v : DecodeVertex T) :
    (decodeDigraph T π).Adj .root v ↔ v = firstInComp T π 0 := by rfl
@[simp] theorem decodeDigraph_adj_leaf {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (l : Fin (n + 1)) (v : DecodeVertex T) :
    ¬ (decodeDigraph T π).Adj (.leaf l) v := id
@[simp] theorem decodeDigraph_adj_ret {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (v : DecodeVertex T) :
    (decodeDigraph T π).Adj .ret v ↔ v = firstInComp T π T.bottomCol.succ := by rfl
@[simp] theorem decodeDigraph_adj_tree {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (p : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top})
    (v : DecodeVertex T) :
    (decodeDigraph T π).Adj (.tree p) v ↔
      v = nextInComp T π p ∨ v = otherTreeTarget T π p := by rfl

private def decodeRank {n : ℕ} (T : TridentShapeTableau n) : DecodeVertex T → ℕ ×ₗ ℕ
  | .root => toLex (0, 0) | .tree p => toLex ((compIdxT T p.1).val, p.1.val + 1)
  | .ret => toLex (T.bottomCol.val + 1, 0) | .leaf _ => toLex (n + 1, 0)

private theorem decodeRank_lt_firstInComp {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) {a b : ℕ}
    (ha : a ≤ i.val) (hb : a = i.val → b = 0) :
    toLex (a, b) < decodeRank T (firstInComp T π i) := by
  rcases h : firstInComp T π i with _ | l | q | _
  · exact (firstInComp_ne_root T π i h).elim
  · rw [decodeRank, Prod.Lex.toLex_lt_toLex]; exact .inl (lt_of_le_of_lt ha i.isLt)
  · obtain ⟨hq, _⟩ := (firstInComp_eq_tree_iff T π i q).mp h
    rw [decodeRank, Prod.Lex.toLex_lt_toLex, ((mem_compNonTop T i q.1).mp hq).1]
    rcases lt_or_eq_of_le ha with hlt | rfl
    exacts [.inl hlt, .inr ⟨rfl, by rw [hb rfl]; exact Nat.succ_pos _⟩]
  · exact (firstInComp_ne_ret T π i h).elim

/-- The decoded directed graph `decodeDigraph T π` is acyclic. -/
theorem isAcyclic_decodeDigraph {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) : (decodeDigraph T π).IsAcyclic := by
  have hstep : ∀ {u v : DecodeVertex T}, (decodeDigraph T π).Adj u v →
      decodeRank T u < decodeRank T v := fun {u v} huv ↦ by
    rcases u with _ | l | p | _
    · rw [decodeDigraph_adj_root] at huv; subst huv
      exact decodeRank_lt_firstInComp T π 0 (Nat.zero_le _) (fun _ ↦ rfl)
    · exact (decodeDigraph_adj_leaf T π l v huv).elim
    · rw [decodeDigraph_adj_tree] at huv; rcases huv with rfl | hoth
      · rcases h : nextInComp T π p with _ | l | q | _
        · exact (nextInComp_ne_root T π p h).elim
        · rw [decodeRank, decodeRank, Prod.Lex.toLex_lt_toLex]; exact .inl (compIdxT T p.1).isLt
        · obtain ⟨hlt, hidx, _⟩ := (mem_nextNonTop T p.1 q.1).mp
            ((nextInComp_eq_tree_iff T π p q).mp h).1
          rw [decodeRank, decodeRank, Prod.Lex.toLex_lt_toLex, hidx]
          exact .inr ⟨rfl, Nat.succ_lt_succ hlt⟩
        · exact (nextInComp_ne_ret T π p h).elim
      · rw [otherTreeTarget] at hoth; rcases hc : T.cellEquiv.symm p.1 with c | (c | ⟨⟩)
        · have hm : p.1 = T.middle c := (T.cellEquiv_symm_eq_inl_iff p.1 c).mp hc
          rw [hc] at hoth; dsimp only at hoth; split_ifs at hoth with hc_eq
          · subst hc_eq hoth; rw [decodeRank, decodeRank, Prod.Lex.toLex_lt_toLex]
            exact .inl (hm ▸ compIdxT_middle_lt T T.bottomCol)
          · subst hoth; exact decodeRank_lt_firstInComp T π c.succ
              (le_of_lt (hm ▸ compIdxT_middle_lt T c))
              (fun heq ↦ absurd heq (ne_of_lt (hm ▸ compIdxT_middle_lt T c)))
        · exact absurd hc (cellEquiv_symm_ne_inr_inl p.2 c)
        · have hb : p.1 = T.bottom := (T.cellEquiv_symm_eq_inr_inr_iff p.1).mp hc
          rw [hc] at hoth; dsimp only at hoth; subst hoth
          rw [decodeRank, decodeRank, Prod.Lex.toLex_lt_toLex]
          exact .inl (hb ▸ compIdxT_bottom_lt T)
    · rw [decodeDigraph_adj_ret] at huv; subst huv
      exact decodeRank_lt_firstInComp T π T.bottomCol.succ le_rfl (fun _ ↦ rfl)
  have htrans : ∀ {u v : DecodeVertex T}, Relation.TransGen (decodeDigraph T π).Adj u v →
      decodeRank T u < decodeRank T v := fun {u v} huv ↦ by
    induction huv with
    | single hadj => exact hstep hadj
    | tail _ hadj ih => exact lt_trans ih (hstep hadj)
  exact fun u hu ↦ lt_irrefl _ (htrans hu)

theorem adj_compPredVertex_firstInComp {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    (decodeDigraph T π).Adj (compPredVertex T i) (firstInComp T π i) := by
  refine Fin.cases (by simp) (fun c ↦ ?_) i
  simp only [compPredVertex_succ]; split_ifs with hc <;> simp [hc]

private theorem adj_ne_ret_iff {n : ℕ} (T : TridentShapeTableau n) (π : Equiv.Perm (Fin (n + 1)))
    {u v : DecodeVertex T} (hv : v ≠ .ret) :
    (decodeDigraph T π).Adj u v ↔
      (∃ p : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top},
          u = .tree p ∧ nextInComp T π p = v) ∨
        (∃ i : Fin (n + 1), u = compPredVertex T i ∧ firstInComp T π i = v) := by
  refine ⟨fun huv ↦ ?_, ?_⟩
  · rcases u with _ | l | p | _
    · rw [decodeDigraph_adj_root] at huv; exact .inr ⟨0, rfl, huv.symm⟩
    · exact (decodeDigraph_adj_leaf T π l v huv).elim
    · rw [decodeDigraph_adj_tree] at huv; rcases huv with rfl | hoth
      · exact .inl ⟨p, rfl, rfl⟩
      · rw [otherTreeTarget] at hoth; rcases hc : T.cellEquiv.symm p.1 with c | (c | ⟨⟩)
        · have hm : p.1 = T.middle c := (T.cellEquiv_symm_eq_inl_iff p.1 c).mp hc
          rw [hc] at hoth; dsimp only at hoth; split_ifs at hoth with hc_eq
          · exact (hv hoth).elim
          · refine .inr ⟨c.succ, ?_, hoth.symm⟩
            simp only [compPredVertex_succ, hc_eq, ↓reduceIte]
            exact congrArg DecodeVertex.tree (Subtype.ext hm)
        · exact absurd hc (cellEquiv_symm_ne_inr_inl p.2 c)
        · rw [hc] at hoth; exact (hv hoth).elim
    · rw [decodeDigraph_adj_ret] at huv; exact .inr ⟨T.bottomCol.succ, by simp, huv.symm⟩
  · rintro (⟨p, rfl, rfl⟩ | ⟨i, rfl, rfl⟩); exacts [.inl rfl, adj_compPredVertex_firstInComp T π i]

@[simp] theorem decodeDigraph_outDegree_root {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) : (decodeDigraph T π).outDegree .root = 1 := by
  rw [Digraph.outDegree_def, show (decodeDigraph T π).outNeighborSet .root = {firstInComp T π 0}
    from by ext; simp, Set.ncard_singleton]
@[simp] theorem decodeDigraph_outDegree_leaf {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (l : Fin (n + 1)) :
    (decodeDigraph T π).outDegree (.leaf l) = 0 := by
  rw [Digraph.outDegree_def, show (decodeDigraph T π).outNeighborSet (.leaf l) = ∅
    from by ext; simp, Set.ncard_empty]
@[simp] theorem decodeDigraph_outDegree_ret {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) : (decodeDigraph T π).outDegree .ret = 1 := by
  rw [Digraph.outDegree_def, show (decodeDigraph T π).outNeighborSet .ret =
    {firstInComp T π T.bottomCol.succ} from by ext; simp, Set.ncard_singleton]
@[simp] theorem decodeDigraph_outDegree_tree {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (p : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top}) :
    (decodeDigraph T π).outDegree (.tree p) = 2 := by
  rw [Digraph.outDegree_def, show (decodeDigraph T π).outNeighborSet (.tree p) =
    {nextInComp T π p, otherTreeTarget T π p} from by ext; simp]
  exact Set.ncard_pair (otherTreeTarget_ne_nextInComp T π p).symm
@[simp] theorem decodeDigraph_inDegree_root {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) : (decodeDigraph T π).inDegree .root = 0 := by
  rw [Digraph.inDegree_def, show (decodeDigraph T π).inNeighborSet .root = ∅ from by
    ext u; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
    rw [adj_ne_ret_iff T π (by simp)]; rintro (⟨p, _, hp⟩ | ⟨i, _, hi⟩)
    exacts [nextInComp_ne_root T π p hp, firstInComp_ne_root T π i hi], Set.ncard_empty]
@[simp] theorem decodeDigraph_inDegree_ret {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) : (decodeDigraph T π).inDegree .ret = 2 := by
  rw [Digraph.inDegree_def]
  let p₁ : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top} := ⟨T.bottom, by simp⟩
  let p₂ : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top} := ⟨T.middle T.bottomCol, by simp⟩
  have hset : (decodeDigraph T π).inNeighborSet .ret = {.tree p₁, .tree p₂} := by
    ext u; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases u with _ | l | p | _
    · simp [eq_comm (a := DecodeVertex.ret), firstInComp_ne_ret]
    · simp
    · rw [decodeDigraph_adj_tree]; simp [eq_comm (a := DecodeVertex.ret),
        nextInComp_ne_ret T π p, otherTreeTarget_eq_ret_iff, p₁, p₂, Subtype.ext_iff]
    · simp [eq_comm (a := DecodeVertex.ret), firstInComp_ne_ret]
  rw [hset, Set.ncard_pair fun h ↦
    T.bottom_ne_middle T.bottomCol (congrArg Subtype.val (DecodeVertex.tree.inj h))]

private theorem inDegree_eq_one_of_S {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) {v : DecodeVertex T} (hv : v ≠ .ret)
    (i : Fin (n + 1)) (S : Finset (Fin (2 * n + 1)))
    (hS_sym : ∀ r ∈ S, T.rowSymbolAt r ≠ .top) (hfirst : firstInComp T π i = v ↔ S = ∅)
    (hfirst_inj : ∀ j, firstInComp T π j = v → j = i)
    (hnext : ∀ p, nextInComp T π p = v ↔ p.1 ∈ S ∧ ∀ r ∈ S, r ≤ p.1) :
    (decodeDigraph T π).inDegree v = 1 := by
  have huniq : ∀ u₀ : DecodeVertex T, (∀ u, (decodeDigraph T π).Adj u v ↔ u = u₀) →
      (decodeDigraph T π).inDegree v = 1 := fun u₀ hu₀ ↦ by
    rw [Digraph.inDegree_def, show (decodeDigraph T π).inNeighborSet v = {u₀}
      from by ext u; simp [hu₀], Set.ncard_singleton]
  have hiff (u : DecodeVertex T) := adj_ne_ret_iff T π (u := u) hv
  by_cases hne : S.Nonempty
  · let p₀ : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top} :=
      ⟨S.max' hne, hS_sym _ (S.max'_mem hne)⟩
    have hp₀ : nextInComp T π p₀ = v := (hnext p₀).mpr ⟨S.max'_mem hne, fun r hr ↦ S.le_max' r hr⟩
    refine huniq (.tree p₀) fun u ↦ ?_; rw [hiff u]; refine ⟨?_, fun hu ↦ .inl ⟨p₀, hu, hp₀⟩⟩
    rintro (⟨p, rfl, hp⟩ | ⟨j, rfl, hj⟩)
    · rw [nextInComp_injective T π (hp.trans hp₀.symm)]
    · have hemp : S = ∅ := hfirst.mp ((hfirst_inj j hj) ▸ hj)
      rw [hemp] at hne; exact (Finset.not_nonempty_empty hne).elim
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine huniq (compPredVertex T i) fun u ↦ ?_
    rw [hiff u]; refine ⟨?_, fun hu ↦ .inr ⟨i, hu, hfirst.mpr hne⟩⟩
    rintro (⟨p, rfl, hp⟩ | ⟨j, rfl, hj⟩)
    · have hpS := ((hnext p).mp hp).1; rw [hne] at hpS; exact (notMem_empty _ hpS).elim
    · rw [hfirst_inj j hj]

@[simp] theorem decodeDigraph_inDegree_tree {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (q : {q : Fin (2 * n + 1) // T.rowSymbolAt q ≠ .top}) :
    (decodeDigraph T π).inDegree (.tree q) = 1 := by
  let i := compIdxT T q.1; let S := (compNonTop T i).filter (fun p ↦ p < q.1)
  refine inDegree_eq_one_of_S T π (by simp) i S
    (fun r hr ↦ ((mem_compNonTop T i r).mp (mem_filter.mp hr).1).2) ?_ ?_ fun p ↦ ?_
  · rw [firstInComp_eq_tree_iff, Finset.eq_empty_iff_forall_notMem]
    exact ⟨fun ⟨_, hm⟩ r hr ↦ not_le_of_gt (mem_filter.mp hr).2 (hm r (mem_filter.mp hr).1),
      fun hno ↦ ⟨(mem_compNonTop T i q.1).mpr ⟨rfl, q.2⟩,
        fun r hr ↦ not_lt.mp fun hlt ↦ hno r (mem_filter.mpr ⟨hr, hlt⟩)⟩⟩
  · intro j hj
    exact ((mem_compNonTop T j q.1).mp ((firstInComp_eq_tree_iff T π j q).mp hj).1).1.symm
  · rw [nextInComp_eq_tree_iff, mem_filter, mem_compNonTop, mem_nextNonTop]
    refine ⟨fun ⟨⟨hpq, hidx, _⟩, hmin⟩ ↦ ⟨⟨⟨hidx.symm, p.2⟩, hpq⟩,
        fun r hr ↦ not_lt.mp fun hlt ↦ ?_⟩,
      fun ⟨⟨⟨hidx, _⟩, hpq⟩, hmax⟩ ↦ ⟨⟨hpq, hidx.symm, q.2⟩,
        fun r hr ↦ not_lt.mp fun hlt ↦ ?_⟩⟩
    · obtain ⟨hr_nt, hr_lt⟩ := mem_filter.mp hr
      exact not_le_of_gt hr_lt (hmin r ((mem_nextNonTop T p.1 r).mpr ⟨hlt,
        ((mem_compNonTop T i r).mp hr_nt).1.trans hidx, ((mem_compNonTop T i r).mp hr_nt).2⟩))
    · obtain ⟨hpr, hr_idx, hr_sym⟩ := (mem_nextNonTop T p.1 r).mp hr
      exact not_le_of_gt hpr
        (hmax r (mem_filter.mpr ⟨(mem_compNonTop T i r).mpr ⟨hr_idx.trans hidx, hr_sym⟩, hlt⟩))

@[simp] theorem decodeDigraph_inDegree_leaf {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (l : Fin (n + 1)) :
    (decodeDigraph T π).inDegree (.leaf l) = 1 := by
  let i := π.symm l
  refine inDegree_eq_one_of_S T π (by simp) i (compNonTop T i)
    (fun r hr ↦ ((mem_compNonTop T i r).mp hr).2) ?_ ?_ fun p ↦ ?_
  · rw [firstInComp_eq_leaf_iff]; exact and_iff_left (by simp [i])
  · intro j hj; exact π.injective (((firstInComp_eq_leaf_iff T π j l).mp hj).2.trans (by simp [i]))
  · rw [nextInComp_eq_leaf_iff, mem_compNonTop]
    refine ⟨fun ⟨he, hπ⟩ ↦ ⟨⟨π.injective (hπ.trans (by simp [i])), p.2⟩,
        fun r hr ↦ not_lt.mp fun hlt ↦ ?_⟩,
      fun ⟨⟨hidx, _⟩, hmax⟩ ↦
        ⟨Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦ ?_, by simp [i, hidx]⟩⟩
    · have hr' : r ∈ nextNonTop T p.1 := (mem_nextNonTop T p.1 r).mpr ⟨hlt,
        ((mem_compNonTop T i r).mp hr).1.trans (π.injective (hπ.trans (by simp [i]))).symm,
        ((mem_compNonTop T i r).mp hr).2⟩
      rw [he] at hr'; exact notMem_empty _ hr'
    · obtain ⟨hpr, hr_idx, hr_sym⟩ := (mem_nextNonTop T p.1 r).mp hr
      exact not_le_of_gt hpr (hmax r ((mem_compNonTop T i r).mpr ⟨hr_idx.trans hidx, hr_sym⟩))

private def decodeNetBase {n : ℕ} (T : TridentShapeTableau n) (π : Equiv.Perm (Fin (n + 1))) :
    BinaryPhylogeneticNetwork (DecodeVertex T) (Fin (n + 1)) where
  digraph := decodeDigraph T π; acyclic := isAcyclic_decodeDigraph T π
  root := .root; root_inDeg := decodeDigraph_inDegree_root T π
  root_outDeg := decodeDigraph_outDegree_root T π
  leafLabel :=
    { toFun := fun l ↦ ⟨.leaf l, decodeDigraph_outDegree_leaf T π l⟩
      invFun | ⟨.leaf l, _⟩ => l | ⟨.root, hv⟩ | ⟨.tree _, hv⟩ | ⟨.ret, hv⟩ => absurd hv (by simp)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨v, hv⟩ ↦ by rcases v with _ | l | p | _ <;> simp at hv ⊢ }
  leaf_inDeg l := decodeDigraph_inDegree_leaf T π l
  internal_deg v hv_root hv_out := by
    rcases v with _ | l | p | _
    exacts [(hv_root rfl).elim, (hv_out (decodeDigraph_outDegree_leaf T π l)).elim,
      .inl ⟨decodeDigraph_inDegree_tree T π p, decodeDigraph_outDegree_tree T π p⟩,
      .inr ⟨decodeDigraph_inDegree_ret T π, decodeDigraph_outDegree_ret T π⟩]

private theorem decodeNetBase_isRetNode_iff {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (v : DecodeVertex T) :
    (decodeNetBase T π).IsRetNode v ↔ v = .ret := by
  rw [BinaryPhylogeneticNetwork.isRetNode_iff]
  change (decodeDigraph T π).inDegree v = 2 ∧ (decodeDigraph T π).outDegree v = 1 ↔ _
  rcases v with _ | l | p | _ <;> simp

/-- Decoded one-reticulation tree-child network on `DecodeVertex T`. -/
def decodeNetRaw {n : ℕ} (T : TridentShapeTableau n) (π : Equiv.Perm (Fin (n + 1))) :
    OneRetTreeChild (DecodeVertex T) (n + 1) :=
  ⟨decodeNetBase T π, by
    rw [BinaryPhylogeneticNetwork.isTreeChild_iff]; intro v hv
    rcases v with _ | l | p | _
    · exact ⟨firstInComp T π 0, by simp [decodeNetBase],
        by simp [decodeNetBase_isRetNode_iff, firstInComp_ne_ret]⟩
    · exact (hv ((BinaryPhylogeneticNetwork.isLeaf_iff _).mpr
        (decodeDigraph_outDegree_leaf T π l))).elim
    · exact ⟨nextInComp T π p, by simp [decodeNetBase],
        by simp [decodeNetBase_isRetNode_iff, nextInComp_ne_ret]⟩
    · exact ⟨firstInComp T π T.bottomCol.succ, by simp [decodeNetBase],
        by simp [decodeNetBase_isRetNode_iff, firstInComp_ne_ret]⟩, by
    classical
    have hset : (decodeNetBase T π).retNodes = {.ret} := by
      ext v; simp [BinaryPhylogeneticNetwork.mem_retNodes_iff, decodeNetBase_isRetNode_iff]
    rw [hset, Finset.card_singleton]⟩

@[simp] theorem decodeNetRaw_digraph {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) : (decodeNetRaw T π).1.digraph = decodeDigraph T π := by rfl
@[simp] theorem decodeNetRaw_root {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) : (decodeNetRaw T π).1.root = .root := by rfl
@[simp] theorem decodeNetRaw_leafLabel_val {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (l : Fin (n + 1)) :
    ((decodeNetRaw T π).1.leafLabel l).1 = .leaf l := by rfl
@[simp] theorem decodeNetRaw_isLeaf_iff {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (v : DecodeVertex T) :
    (decodeNetRaw T π).1.IsLeaf v ↔ ∃ l : Fin (n + 1), v = .leaf l := by
  rw [BinaryPhylogeneticNetwork.isLeaf_iff, decodeNetRaw_digraph]
  rcases v with _ | l | p | _ <;> simp
@[simp] theorem decodeNetRaw_isRetNode_iff {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (v : DecodeVertex T) :
    (decodeNetRaw T π).1.IsRetNode v ↔ v = .ret := decodeNetBase_isRetNode_iff T π v
@[simp] theorem decodeNetRaw_isTreeNode_iff {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (v : DecodeVertex T) :
    (decodeNetRaw T π).1.IsTreeNode v ↔
      ∃ p : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top}, v = .tree p := by
  rw [BinaryPhylogeneticNetwork.isTreeNode_iff, decodeNetRaw_digraph]
  rcases v with _ | l | p | _ <;> simp

private def decodeNextChild {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) : DecodeVertex T → DecodeVertex T
  | .tree p => nextInComp T π p | .root => firstInComp T π 0
  | .ret => firstInComp T π T.bottomCol.succ | .leaf l => .leaf l

/-- Free-edge choice on `decodeNetRaw T π`, choosing `nextInComp T π p` at every free tree node. -/
def decodeFreeChoiceRaw {n : ℕ} (T : TridentShapeTableau n) (π : Equiv.Perm (Fin (n + 1))) :
    FreeEdgeChoice (decodeNetRaw T π).1 := fun u ↦
  ⟨decodeNextChild T π u.1, by
    obtain ⟨p, hp⟩ := (decodeNetRaw_isTreeNode_iff T π u.1).mp u.2.isTreeNode
    rw [hp, decodeNetRaw_digraph, decodeDigraph_adj_tree]; exact .inl rfl⟩

@[simp] theorem decodeFreeChoiceRaw_tree {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (p : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top})
    (hp : IsFreeTreeNode (decodeNetRaw T π).1 (.tree p)) :
    (decodeFreeChoiceRaw T π ⟨.tree p, hp⟩).1 = nextInComp T π p := by rfl

/-- Decoded one-reticulation tree-child network transported onto `Fin (2 * (n + 1) + 2)`. -/
noncomputable def decodeNet {n : ℕ} (T : TridentShapeTableau n) (π : Equiv.Perm (Fin (n + 1))) :
    OneRetTreeChild (Fin (2 * (n + 1) + 2)) (n + 1) :=
  let φ := (decodeNetRaw T π).1.isoMapEquiv (decodeVertexEquiv T)
  ⟨(decodeNetRaw T π).1.mapEquiv (decodeVertexEquiv T),
    φ.isTreeChild_iff.mpr (decodeNetRaw T π).2.1,
    φ.retNodes_card_eq.trans (decodeNetRaw T π).2.2⟩

@[simp] theorem decodeNet_val {n : ℕ} (T : TridentShapeTableau n) (π : Equiv.Perm (Fin (n + 1))) :
    (decodeNet T π).1 = (decodeNetRaw T π).1.mapEquiv (decodeVertexEquiv T) := by rfl

/-- Canonical `NetworkIso` from `(decodeNetRaw T π).1` to `(decodeNet T π).1`. -/
noncomputable def decodeNetIso {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) : NetworkIso (decodeNetRaw T π).1 (decodeNet T π).1 where
  toIso := { toEquiv := decodeVertexEquiv T, map_rel_iff' := by simp }
  map_root := (BinaryPhylogeneticNetwork.mapEquiv_root _ _).symm
  map_leaf _ := (BinaryPhylogeneticNetwork.mapEquiv_leafLabel_val _ _ _).symm

@[simp] theorem decodeNetIso_apply {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) (x : DecodeVertex T) :
    decodeNetIso T π x = decodeVertexEquiv T x := by rfl

/-- Free-edge choice on `decodeNet T π` transported from `decodeFreeChoiceRaw T π`. -/
noncomputable def decodeFreeChoice {n : ℕ} (T : TridentShapeTableau n)
    (π : Equiv.Perm (Fin (n + 1))) : FreeEdgeChoice (decodeNet T π).1 :=
  (decodeNetIso T π).freeEdgeChoiceEquiv (decodeFreeChoiceRaw T π)

lemma decodeFreeChoice_def {n : ℕ} (T : TridentShapeTableau n) (π : Equiv.Perm (Fin (n + 1))) :
    decodeFreeChoice T π = (decodeNetIso T π).freeEdgeChoiceEquiv (decodeFreeChoiceRaw T π) := by
  rfl

end Papers.arxiv_2609_28892
