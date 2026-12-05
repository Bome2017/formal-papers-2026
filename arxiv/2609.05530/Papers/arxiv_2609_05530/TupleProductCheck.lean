module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjit Singh Mehat, "Tensor constructions
   for Euler magic matrices and proper examples of orders 9, 27, 81 and 243", arXiv:2609.05530
   (v1), https://arxiv.org/abs/2609.05530. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05530.Basic

import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases

/-!
# Kernel-Computable Distinct-Product Verifier

Meet-in-the-middle, residue-partitioned 4-ary hash-trie distinctness verifier for the $9^k$
entry-square products of $k$ order-$3$ integer matrices, used to verify Proposition 6.1
(`prop:properness`) on the witnesses of Theorem 5.1 (`thm:tower`) and Proposition 7.1
(`prop:computational`) in S. S. Mehat, *Tensor constructions for Euler magic matrices and proper
examples of orders 9, 27, 81 and 243* (`arXiv:2609.05530v1`).

## Main declarations

- `Papers.«arxiv-2609.05530».SqTable9`: unboxed $9$-tuple representation of the entry squares of a
  $3 \times 3$ matrix.
- `Papers.«arxiv-2609.05530».Bucket4`, `Papers.«arxiv-2609.05530».allTupleProds`,
  `Papers.«arxiv-2609.05530».foldPairMod`: structurally recursive depth-$8$ $4$-ary hash trie
  checking pairwise products `x * y` congruent to `r` modulo `M`.
- `Papers.«arxiv-2609.05530».injective_prod_entrySquareArray_of_bucket4PairMod`: soundness
  theorem converting `∀ r : Fin M, (foldPairMod M r.val (allTupleProds rows₁ 1)
  (allTupleProds rows₂ 1) .empty).isSome = true` into injectivity of the $9^k$ entry-square
  products.
-/

public section

namespace Papers.arxiv_2609_05530

/-- Unboxed `9`-tuple storing the nine entry squares of a `3 × 3` matrix in row-major order. -/
abbrev SqTable9 : Type := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Entry lookup in `SqTable9` indexed by `Fin 9`. -/
@[expose] def SqTable9.entry (t : SqTable9) : Fin 9 → ℕ
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | 3 => t.2.2.2.1
  | 4 => t.2.2.2.2.1
  | 5 => t.2.2.2.2.2.1
  | 6 => t.2.2.2.2.2.2.1
  | 7 => t.2.2.2.2.2.2.2.1
  | 8 => t.2.2.2.2.2.2.2.2

/-- Convert `SqTable9` to a `9`-element list in row-major order. -/
@[expose] def SqTable9.toList (t : SqTable9) : List ℕ :=
  [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
   t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2]

/-- `4`-ary hash trie storing strictly ascending lists of natural numbers in leaf buckets. -/
inductive Bucket4 : Type
  | empty : Bucket4
  | leaf : List ℕ → Bucket4
  | node : Bucket4 → Bucket4 → Bucket4 → Bucket4 → Bucket4

/-- Insert `x` into a strictly ascending list `xs`, returning `none` if `x ∈ xs`. -/
@[expose] def insertSorted : ℕ → List ℕ → Option (List ℕ)
  | x, [] => some [x]
  | x, y :: ys =>
      if x < y then some (x :: y :: ys)
      else if x == y then none
      else match insertSorted x ys with
           | none => none
           | some zs => some (y :: zs)

/-- Read child `i` (`0 ≤ i < 4`, clamping `≥ 3` to child `3`) of a `Bucket4` node. -/
@[expose] def Bucket4.getChild : Bucket4 → ℕ → Bucket4
  | .node b0 _ _ _, 0 => b0
  | .node _ b1 _ _, 1 => b1
  | .node _ _ b2 _, 2 => b2
  | .node _ _ _ b3, _ => b3
  | _, _ => .empty

/-- Update child `i` (`0 ≤ i < 4`, clamping `≥ 3` to child `3`) of a `Bucket4` node, promoting
`.empty` or `.leaf` to a `4`-child node. -/
@[expose] def Bucket4.setChild : Bucket4 → ℕ → Bucket4 → Bucket4
  | .node _ b1 b2 b3, 0, c => .node c b1 b2 b3
  | .node b0 _ b2 b3, 1, c => .node b0 c b2 b3
  | .node b0 b1 _ b3, 2, c => .node b0 b1 c b3
  | .node b0 b1 b2 _, _, c => .node b0 b1 b2 c
  | _, 0, c => .node c .empty .empty .empty
  | _, 1, c => .node .empty c .empty .empty
  | _, 2, c => .node .empty .empty c .empty
  | _, _, c => .node .empty .empty .empty c

/-- Structurally recursive insertion of `x` at trie depth `d` using low `2`-bit crumbs of `key`,
returning `none` if `x` is already present in its leaf bucket. -/
@[expose] def Bucket4.insert : ℕ → ℕ → ℕ → Bucket4 → Option Bucket4
  | 0, x, _, .empty => some (.leaf [x])
  | 0, x, _, .leaf xs => (insertSorted x xs).map .leaf
  | 0, _, _, .node .. => none
  | _, _, _, .leaf _ => none
  | d + 1, x, key, t =>
      match (t.getChild (key &&& 3)).insert d x (key >>> 2) with
      | none => none
      | some c => some (t.setChild (key &&& 3) c)

/-- Enumerate all products formed by choosing one element from each list in `rows`, scaled by
`acc`. -/
@[expose] def allTupleProds : List (List ℕ) → ℕ → List ℕ
  | [], acc => [acc]
  | row :: rows, acc => (row.map (fun x ↦ allTupleProds rows (acc * x))).flatten

/-- Inner fold inserting `p := x * y` (`y ∈ ys`) with `p % M == r` into `t`. -/
@[expose] def foldInnerMod (M r x : ℕ) (ys : List ℕ) (t : Bucket4) : Option Bucket4 :=
  ys.foldlM
    (fun st' y ↦
      let p := x * y
      if p % M == r then st'.insert 8 p ((p / M) % 65537) else some st')
    t

/-- Fold over all pairs `(x, y)` in `xs × ys`, inserting `p := x * y` with `p % M == r` into a
depth-`8` `Bucket4` hash trie (`65,536` buckets) keyed by `(p / M) % 65537`. Returns `none`
immediately on any duplicate. -/
@[expose] def foldPairMod (M r : ℕ) (xs ys : List ℕ) (t : Bucket4) : Option Bucket4 :=
  xs.foldlM (fun st x ↦ foldInnerMod M r x ys st) t

private theorem insertSorted_spec (x : ℕ) :
    ∀ (xs zs : List ℕ),
      xs.Pairwise (· < ·) →
      insertSorted x xs = some zs →
      zs.Pairwise (· < ·) ∧ zs.Perm (x :: xs)
  | [], zs, _, h => by
      simp only [insertSorted, Option.some.injEq] at h
      subst h
      exact ⟨List.pairwise_singleton _ _, List.Perm.refl _⟩
  | y :: ys, zs, hxs, h => by
      simp only [insertSorted] at h
      split_ifs at h with hxy heq
      · simp only [Option.some.injEq] at h
        subst h
        refine ⟨List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hxs⟩, List.Perm.refl _⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hxy
        · exact Nat.lt_trans hxy ((List.pairwise_cons.mp hxs).1 z hz')
      · cases hi : insertSorted x ys with
        | none => simp [hi] at h
        | some ws =>
            simp only [hi, Option.some.injEq] at h
            subst h
            obtain ⟨hy_hd, hy_tl⟩ := List.pairwise_cons.mp hxs
            obtain ⟨hws_sort, hws_perm⟩ := insertSorted_spec x ys ws hy_tl hi
            refine ⟨List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hws_sort⟩, ?_⟩
            · rcases List.mem_cons.mp (hws_perm.mem_iff.mp hz) with hzx | hz'
              · subst hzx
                have hne : z ≠ y := fun h0 ↦ heq (beq_iff_eq.mpr h0)
                omega
              · exact hy_hd z hz'
            · exact (List.Perm.cons y hws_perm).trans (List.Perm.swap x y ys)

private def Bucket4.toList : Bucket4 → List ℕ
  | .empty => []
  | .leaf xs => xs
  | .node b0 b1 b2 b3 => b0.toList ++ b1.toList ++ b2.toList ++ b3.toList

private theorem node_toList_eq (b0 b1 b2 b3 : Bucket4) :
    (Bucket4.node b0 b1 b2 b3).toList =
      ((List.finRange 4).map fun j : Fin 4 ↦
        ((Bucket4.node b0 b1 b2 b3).getChild j.val).toList).flatten := by
  simp [Bucket4.toList, List.finRange, Bucket4.getChild, List.append_assoc]

private theorem getChild_setChild_eq (t : Bucket4) (idx : Fin 4) (c : Bucket4) (j : Fin 4) :
    (t.setChild idx.val c).getChild j.val = if j = idx then c else t.getChild j.val := by
  cases t <;> fin_cases idx <;> fin_cases j <;> rfl

private theorem setChild_isNode (t : Bucket4) (i : ℕ) (c : Bucket4) :
    ∃ b0 b1 b2 b3, t.setChild i c = .node b0 b1 b2 b3 := by
  cases t <;> (rcases i with _ | _ | _ | _ | n <;> exact ⟨_, _, _, _, rfl⟩)

private theorem toList_setChild_of_node (t : Bucket4) (i : ℕ) (c : Bucket4) :
    (t.setChild i c).toList =
      ((List.finRange 4).map fun j : Fin 4 ↦
        ((t.setChild i c).getChild j.val).toList).flatten := by
  obtain ⟨b0, b1, b2, b3, hnode⟩ := setChild_isNode t i c
  rw [hnode]
  exact node_toList_eq b0 b1 b2 b3

private theorem mem_erase_ne {α : Type*} [DecidableEq α] {a b : α} :
    ∀ {l : List α}, l.Nodup → a ∈ l.erase b → a ≠ b
  | [], _, h => by simp at h
  | x :: xs, hnd, h => by
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      by_cases hxb : x = b
      · subst hxb
        simp only [List.erase_cons_head] at h
        rintro rfl
        exact hx h
      · rw [List.erase_cons_tail (by simp [hxb]), List.mem_cons] at h
        rcases h with rfl | h'
        · exact hxb
        · exact mem_erase_ne hxs h'

private theorem flatten_map_perm_extract {α : Type*} [DecidableEq α]
    (f : α → List ℕ) (idx : α) :
    ∀ (js : List α), js.Nodup → idx ∈ js →
      (js.map f).flatten.Perm (f idx ++ ((js.erase idx).map f).flatten)
  | [], _, hmem => by cases hmem
  | j :: rest, hnodup, hmem => by
      obtain ⟨_, hrest_nodup⟩ := List.nodup_cons.mp hnodup
      by_cases hji : j = idx
      · subst hji
        simp [List.erase_cons_head]
      · have hidx_rest : idx ∈ rest := by
          rcases List.mem_cons.mp hmem with rfl | h'
          · exact absurd rfl hji
          · exact h'
        have ih := flatten_map_perm_extract f idx rest hrest_nodup hidx_rest
        rw [List.erase_cons_tail (by simp [hji])]
        simp only [List.map_cons, List.flatten_cons]
        refine (List.Perm.append_left (f j) ih).trans ?_
        simp only [← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm

private theorem setChild_toList_perm_of_nonLeaf (t : Bucket4) (ht : ∀ xs, t ≠ .leaf xs)
    (idx : Fin 4) (c : Bucket4) :
    ∃ rest : List ℕ,
      (t.setChild idx.val c).toList.Perm (c.toList ++ rest) ∧
      t.toList.Perm ((t.getChild idx.val).toList ++ rest) := by
  let f : Fin 4 → List ℕ := fun j ↦ (t.getChild j.val).toList
  let g : Fin 4 → List ℕ := fun j ↦ ((t.setChild idx.val c).getChild j.val).toList
  have hg_idx : g idx = c.toList := by simp [g, getChild_setChild_eq]
  have herase : ((List.finRange 4).erase idx).map g = ((List.finRange 4).erase idx).map f := by
    refine List.map_congr_left fun j hj ↦ ?_
    have hne : j ≠ idx := mem_erase_ne (List.nodup_finRange 4) hj
    simp [g, f, getChild_setChild_eq, hne]
  refine ⟨((List.finRange 4).erase idx).map f |>.flatten, ?_, ?_⟩
  · rw [toList_setChild_of_node]
    have hperm := flatten_map_perm_extract g idx (List.finRange 4)
      (List.nodup_finRange 4) (List.mem_finRange idx)
    rwa [hg_idx, herase] at hperm
  · cases t with
    | leaf xs => exact absurd rfl (ht xs)
    | empty =>
        have hflat : (((List.finRange 4).erase idx).map f).flatten = [] := by
          induction (List.finRange 4).erase idx with
          | nil => rfl
          | cons j js _ => simp [f, Bucket4.getChild, Bucket4.toList]
        simp [Bucket4.toList, Bucket4.getChild, hflat]
    | node b0 b1 b2 b3 =>
        rw [node_toList_eq]
        exact flatten_map_perm_extract f idx (List.finRange 4)
          (List.nodup_finRange 4) (List.mem_finRange idx)

private def Bucket4.AllHash (h : ℕ → ℕ) : Bucket4 → Prop
  | .empty => True
  | .leaf xs => xs.Pairwise (· < ·)
  | .node b0 b1 b2 b3 =>
      let h' := fun y ↦ h y >>> 2
      (∀ y ∈ b0.toList, h y &&& 3 = 0) ∧ Bucket4.AllHash h' b0 ∧
      (∀ y ∈ b1.toList, h y &&& 3 = 1) ∧ Bucket4.AllHash h' b1 ∧
      (∀ y ∈ b2.toList, h y &&& 3 = 2) ∧ Bucket4.AllHash h' b2 ∧
      (∀ y ∈ b3.toList, h y &&& 3 = 3) ∧ Bucket4.AllHash h' b3

private theorem node_allHash_iff (h : ℕ → ℕ) (b0 b1 b2 b3 : Bucket4) :
    Bucket4.AllHash h (.node b0 b1 b2 b3) ↔
      ∀ j : Fin 4,
        (∀ y ∈ ((Bucket4.node b0 b1 b2 b3).getChild j.val).toList, h y &&& 3 = j.val) ∧
        Bucket4.AllHash (fun y ↦ h y >>> 2) ((Bucket4.node b0 b1 b2 b3).getChild j.val) := by
  constructor
  · intro hall j
    fin_cases j <;> simp_all [Bucket4.AllHash, Bucket4.getChild]
  · intro hj
    exact ⟨(hj 0).1, (hj 0).2, (hj 1).1, (hj 1).2, (hj 2).1, (hj 2).2, (hj 3).1, (hj 3).2⟩

private theorem Bucket4.AllHash.nodup : ∀ {t : Bucket4} {h : ℕ → ℕ},
    Bucket4.AllHash h t → t.toList.Nodup
  | .empty, _, _ => by simp [Bucket4.toList]
  | .leaf _, _, hinv => List.Pairwise.nodup hinv
  | .node b0 b1 b2 b3, h, hinv => by
      rw [node_toList_eq, List.nodup_flatten]
      have hinv' := (node_allHash_iff h b0 b1 b2 b3).mp hinv
      obtain ⟨_, hb0, _, hb1, _, hb2, _, hb3⟩ := hinv
      refine ⟨?_, ?_⟩
      · intro l hl
        rcases List.mem_map.mp hl with ⟨j, _, rfl⟩
        fin_cases j
        · exact hb0.nodup
        · exact hb1.nodup
        · exact hb2.nodup
        · exact hb3.nodup
      · rw [List.pairwise_map]
        refine (List.nodup_finRange 4).imp ?_
        intro j₁ j₂ hne y hy₁ hy₂
        have h1 := (hinv' j₁).1 y hy₁
        have h2 := (hinv' j₂).1 y hy₂
        exact hne (Fin.ext (h1.symm.trans h2))

private theorem and_three_lt_four (n : ℕ) : n &&& 3 < 4 :=
  Nat.and_lt_two_pow n (by decide : 3 < 2 ^ 2)

private theorem Bucket4.insert_spec :
    ∀ (d : ℕ) (h : ℕ → ℕ) (x : ℕ) (t t' : Bucket4),
      Bucket4.AllHash h t →
      t.insert d x (h x) = some t' →
      Bucket4.AllHash h t' ∧ t'.toList.Perm (x :: t.toList)
  | 0, _, x, .empty, t', _, tins => by
      simp only [Bucket4.insert, Option.some.injEq] at tins
      subst tins
      exact ⟨List.pairwise_singleton _ _, List.Perm.refl _⟩
  | 0, _, x, .leaf xs, t', hinv, tins => by
      simp only [Bucket4.insert, Option.map_eq_some_iff] at tins
      rcases tins with ⟨zs, hsort, rfl⟩
      exact insertSorted_spec x xs zs hinv hsort
  | 0, _, _, .node .., _, _, tins => by simp [Bucket4.insert] at tins
  | d + 1, _, _, .leaf _, _, _, tins => by simp [Bucket4.insert] at tins
  | d + 1, h, x, .empty, t', _, tins => by
      simp only [Bucket4.insert] at tins
      cases hc : (Bucket4.empty.getChild (h x &&& 3)).insert d x (h x >>> 2) with
      | none => simp [hc] at tins
      | some c =>
          simp only [hc, Option.some.injEq] at tins
          subst tins
          let idx : Fin 4 := ⟨h x &&& 3, and_three_lt_four (h x)⟩
          obtain ⟨hc_inv, hc_perm⟩ :=
            Bucket4.insert_spec d (fun y ↦ h y >>> 2) x (Bucket4.empty.getChild idx.val) c
              trivial hc
          obtain ⟨rest, hperm_new, hperm_old⟩ :=
            setChild_toList_perm_of_nonLeaf .empty (by intro _ h0; cases h0) idx c
          refine ⟨?_, ?_⟩
          · obtain ⟨b0, b1, b2, b3, hnode⟩ := setChild_isNode .empty idx.val c
            rw [hnode, node_allHash_iff]
            intro j
            rw [← hnode, getChild_setChild_eq]
            split_ifs with hji
            · subst hji
              refine ⟨fun y hy ↦ ?_, hc_inv⟩
              rcases List.mem_cons.mp (hc_perm.mem_iff.mp hy) with rfl | hy'
              · rfl
              · simp [Bucket4.getChild, Bucket4.toList] at hy'
            · exact ⟨fun _ hy ↦ (by cases hy), trivial⟩
          · refine hperm_new.trans ?_
            refine (List.Perm.append_right rest hc_perm).trans ?_
            simp only [List.cons_append]
            exact List.Perm.cons x hperm_old.symm
  | d + 1, h, x, .node a0 a1 a2 a3, t', hinv, tins => by
      let t := Bucket4.node a0 a1 a2 a3
      have tins' :
          (match (t.getChild (h x &&& 3)).insert d x (h x >>> 2) with
           | none => none
           | some c => some (t.setChild (h x &&& 3) c)) = some t' := tins
      cases hc : (t.getChild (h x &&& 3)).insert d x (h x >>> 2) with
      | none => simp [hc] at tins'
      | some c =>
          simp only [hc, Option.some.injEq] at tins'
          subst tins'
          let idx : Fin 4 := ⟨h x &&& 3, and_three_lt_four (h x)⟩
          have hinv_idx := (node_allHash_iff h a0 a1 a2 a3).mp hinv idx
          obtain ⟨hc_inv, hc_perm⟩ :=
            Bucket4.insert_spec d (fun y ↦ h y >>> 2) x (t.getChild idx.val) c hinv_idx.2 hc
          obtain ⟨rest, hperm_new, hperm_old⟩ :=
            setChild_toList_perm_of_nonLeaf t (by intro xs h0; simp [t] at h0) idx c
          refine ⟨?_, ?_⟩
          · obtain ⟨b0, b1, b2, b3, hnode⟩ := setChild_isNode t idx.val c
            rw [hnode, node_allHash_iff]
            intro j
            rw [← hnode, getChild_setChild_eq]
            split_ifs with hji
            · subst hji
              refine ⟨fun y hy ↦ ?_, hc_inv⟩
              rcases List.mem_cons.mp (hc_perm.mem_iff.mp hy) with rfl | hy'
              · rfl
              · exact hinv_idx.1 y hy'
            · exact (node_allHash_iff h a0 a1 a2 a3).mp hinv j
          · refine hperm_new.trans ?_
            refine (List.Perm.append_right rest hc_perm).trans ?_
            simp only [List.cons_append]
            exact List.Perm.cons x hperm_old.symm

private theorem foldInnerMod_spec (M r x : ℕ) :
    ∀ (ys : List ℕ) (t t' : Bucket4),
      Bucket4.AllHash (fun z ↦ (z / M) % 65537) t →
      foldInnerMod M r x ys t = some t' →
      Bucket4.AllHash (fun z ↦ (z / M) % 65537) t' ∧
      t'.toList.Perm (((ys.map (x * ·)).filter (fun z ↦ z % M == r)).reverse ++ t.toList)
  | [], t, t', hinv, hfold => by
      simp only [foldInnerMod, List.foldlM_nil, pure, Option.some.injEq] at hfold
      subst hfold
      exact ⟨hinv, by simp⟩
  | y :: ys, t, t', hinv, hfold => by
      simp only [foldInnerMod, List.foldlM_cons, bind, Option.bind] at hfold
      split_ifs at hfold with hmod
      · cases hins : t.insert 8 (x * y) (((x * y) / M) % 65537) with
        | none => simp [hins] at hfold
        | some s =>
            simp only [hins] at hfold
            obtain ⟨hs_inv, hs_perm⟩ :=
              Bucket4.insert_spec 8 (fun z ↦ (z / M) % 65537) (x * y) t s hinv hins
            obtain ⟨ht'_inv, ht'_perm⟩ := foldInnerMod_spec M r x ys s t' hs_inv hfold
            refine ⟨ht'_inv, ht'_perm.trans ?_⟩
            simp only [List.map_cons, List.filter_cons, hmod, ite_true, List.reverse_cons,
              List.append_assoc]
            exact List.Perm.append_left _ hs_perm
      · obtain ⟨ht'_inv, ht'_perm⟩ := foldInnerMod_spec M r x ys t t' hinv hfold
        refine ⟨ht'_inv, ?_⟩
        simpa [hmod] using ht'_perm

private theorem foldPairMod_spec (M r : ℕ) :
    ∀ (xs ys : List ℕ) (t t' : Bucket4),
      Bucket4.AllHash (fun z ↦ (z / M) % 65537) t →
      foldPairMod M r xs ys t = some t' →
      Bucket4.AllHash (fun z ↦ (z / M) % 65537) t' ∧
      t'.toList.Perm
        ((((xs.map fun x ↦ ys.map (x * ·)).flatten).filter (fun z ↦ z % M == r)).reverse ++
          t.toList)
  | [], ys, t, t', hinv, hfold => by
      simp only [foldPairMod, List.foldlM_nil, pure, Option.some.injEq] at hfold
      subst hfold
      exact ⟨hinv, by simp⟩
  | x :: xs, ys, t, t', hinv, hfold => by
      simp only [foldPairMod, List.foldlM_cons, bind, Option.bind] at hfold
      cases hx : foldInnerMod M r x ys t with
      | none => simp [hx] at hfold
      | some s =>
          simp only [hx] at hfold
          obtain ⟨hs_inv, hs_perm⟩ := foldInnerMod_spec M r x ys t s hinv hx
          obtain ⟨ht'_inv, ht'_perm⟩ := foldPairMod_spec M r xs ys s t' hs_inv hfold
          refine ⟨ht'_inv, ht'_perm.trans ?_⟩
          simp only [List.map_cons, List.flatten_cons, List.filter_append, List.reverse_append,
            List.append_assoc]
          exact List.Perm.append_left _ hs_perm

private theorem nodup_of_forall_mod_filter_nodup (M : ℕ) [NeZero M] :
    ∀ (L : List ℕ),
      (∀ r : Fin M, (L.filter (fun y ↦ y % M == r.val)).Nodup) →
      L.Nodup
  | [], _ => List.nodup_nil
  | a :: xs, hmod => by
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro ha_mem
        let r : Fin M := ⟨a % M, Nat.mod_lt a (NeZero.pos M)⟩
        have hr := hmod r
        have ha_eq : (a % M == r.val) = true := beq_self_eq_true (a % M)
        have hfilt :
            (a :: xs).filter (fun y ↦ y % M == r.val) =
              a :: xs.filter (fun y ↦ y % M == r.val) := by
          simp [ha_eq]
        rw [hfilt, List.nodup_cons] at hr
        exact hr.1 (List.mem_filter.mpr ⟨ha_mem, ha_eq⟩)
      · refine nodup_of_forall_mod_filter_nodup M xs fun r ↦ ?_
        exact (hmod r).sublist ((List.sublist_cons_self a xs).filter _)

private theorem allTupleProds_scale :
    ∀ (rows : List (List ℕ)) (acc : ℕ),
      allTupleProds rows acc = (allTupleProds rows 1).map (acc * ·)
  | [], acc => by simp [allTupleProds]
  | row :: rows, acc => by
      simp only [allTupleProds, List.map_flatten, List.map_map]
      refine congrArg List.flatten (List.map_congr_left fun x _ ↦ ?_)
      simp only [Function.comp_apply]
      rw [allTupleProds_scale rows (acc * x), allTupleProds_scale rows (1 * x), List.map_map]
      refine List.map_congr_left fun z _ ↦ ?_
      simp [Nat.mul_assoc]

private theorem allTupleProds_append :
    ∀ (rows₁ rows₂ : List (List ℕ)),
      allTupleProds (rows₁ ++ rows₂) 1 =
        ((allTupleProds rows₁ 1).map fun x ↦ (allTupleProds rows₂ 1).map (x * ·)).flatten
  | [], rows₂ => by
      simp only [List.nil_append, allTupleProds, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, one_mul]
      exact (List.map_id _).symm
  | row :: rows₁, rows₂ => by
      induction row with
      | nil => simp [allTupleProds]
      | cons x xs ih =>
          simp only [List.cons_append, allTupleProds, List.map_cons, List.flatten_cons,
            List.map_append, List.flatten_append, one_mul] at ih ⊢
          rw [allTupleProds_scale (rows₁ ++ rows₂) x, allTupleProds_append rows₁ rows₂,
            allTupleProds_scale rows₁ x, List.map_flatten, List.map_map, List.map_map, ih]
          refine congrArg (· ++ _) (congrArg List.flatten (List.map_congr_left fun a _ ↦ ?_))
          simp only [Function.comp_apply, List.map_map]
          refine List.map_congr_left fun b _ ↦ ?_
          simp [Nat.mul_assoc]

private def allTuples : (k : ℕ) → List (Fin k → Fin 3 × Fin 3)
  | 0 => [Fin.elim0]
  | k + 1 =>
      ((List.finRange 9).map fun j ↦
        (allTuples k).map fun q ↦
          Fin.cons (⟨j.val / 3, by omega⟩, ⟨j.val % 3, by omega⟩) q).flatten

private theorem mem_allTuples : ∀ (k : ℕ) (p : Fin k → Fin 3 × Fin 3), p ∈ allTuples k
  | 0, p => by
      have hp : p = Fin.elim0 := funext fun i ↦ i.elim0
      subst hp
      simp [allTuples]
  | k + 1, p => by
      let j : Fin 9 := ⟨3 * (p 0).1.val + (p 0).2.val, by omega⟩
      rw [allTuples, List.mem_flatten]
      refine ⟨(allTuples k).map fun q ↦
        Fin.cons (⟨j.val / 3, by omega⟩, ⟨j.val % 3, by omega⟩) q,
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩,
        List.mem_map.mpr ⟨fun i ↦ p i.succ, mem_allTuples k _, ?_⟩⟩
      funext i
      refine Fin.cases ?_ (fun i' ↦ by simp) i
      ext <;> simp [j]; omega

private theorem sqTable9_toList_eq_map (t : SqTable9) :
    t.toList = (List.finRange 9).map t.entry := by
  rfl

private theorem allTupleProds_ofFn :
    ∀ (k : ℕ) (tables : Fin k → SqTable9) (acc : ℕ),
      allTupleProds (List.ofFn fun i ↦ (tables i).toList) acc =
        (allTuples k).map fun p ↦
          acc * ∏ i : Fin k, ((tables i).entry ⟨3 * (p i).1.val + (p i).2.val, by omega⟩)
  | 0, _, acc => by simp [allTupleProds, allTuples, List.ofFn_zero]
  | k + 1, tables, acc => by
      rw [List.ofFn_succ, allTupleProds, allTuples, List.map_flatten, sqTable9_toList_eq_map,
        List.map_map, List.map_map]
      refine congrArg List.flatten
        (congrArg (fun g ↦ List.map g (List.finRange 9)) (funext fun j ↦ ?_))
      simp only [Function.comp_apply]
      rw [allTupleProds_ofFn k (fun i ↦ tables i.succ) (acc * (tables 0).entry j),
        List.map_map]
      refine congrArg (fun f ↦ List.map f (allTuples k)) (funext fun q ↦ ?_)
      simp only [Function.comp_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hdiv : 3 * (j.val / 3) + j.val % 3 = j.val := Nat.div_add_mod j.val 3
      have hidx : (⟨3 * (j.val / 3) + j.val % 3, by omega⟩ : Fin 9) = j := Fin.ext hdiv
      rw [hidx, Nat.mul_assoc]

/-- Soundness of `foldPairMod`: if `rows₁ ++ rows₂` lists the entry-square tables of `tables`,
and for every residue `r : Fin M` (`M ≠ 0`), `foldPairMod M r.val (allTupleProds rows₁ 1)
(allTupleProds rows₂ 1) .empty` succeeds, then all `9^k` entry-square products of
`A_0, …, A_{k-1}` are pairwise distinct. -/
theorem injective_prod_entrySquareArray_of_bucket4PairMod {k M : ℕ} [NeZero M]
    (A : Fin k → Matrix (Fin 3) (Fin 3) ℤ) (tables : Fin k → SqTable9)
    (rows₁ rows₂ : List (List ℕ))
    (hrows : rows₁ ++ rows₂ = List.ofFn fun i ↦ (tables i).toList)
    (htab : ∀ i (x y : Fin 3),
      ((tables i).entry ⟨3 * x.val + y.val, by omega⟩ : ℤ) = entrySquareArray (A i) x y)
    (hok : ∀ r : Fin M,
      (foldPairMod M r.val (allTupleProds rows₁ 1) (allTupleProds rows₂ 1) .empty).isSome =
        true) :
    Function.Injective (fun p : Fin k → Fin 3 × Fin 3 ↦
      ∏ i : Fin k, entrySquareArray (A i) (p i).1 (p i).2) := by
  have hnodup_pair :
      (((allTupleProds rows₁ 1).map fun x ↦
        (allTupleProds rows₂ 1).map (x * ·)).flatten).Nodup := by
    refine nodup_of_forall_mod_filter_nodup M _ fun r ↦ ?_
    have hr := hok r
    cases h : foldPairMod M r.val (allTupleProds rows₁ 1) (allTupleProds rows₂ 1) .empty with
    | none => simp [h] at hr
    | some t' =>
        obtain ⟨hinv', hperm⟩ :=
          foldPairMod_spec M r.val (allTupleProds rows₁ 1) (allTupleProds rows₂ 1)
            .empty t' (by trivial) h
        have hempty : Bucket4.empty.toList = [] := rfl
        rw [hempty, List.append_nil] at hperm
        exact List.nodup_reverse.mp (hperm.nodup_iff.mp hinv'.nodup)
  rw [← allTupleProds_append, hrows, allTupleProds_ofFn] at hnodup_pair
  have hnodup :
      ((allTuples k).map fun p ↦
        ∏ i : Fin k,
          (tables i).entry ⟨3 * (p i).1.val + (p i).2.val, by omega⟩).Nodup := by
    simpa [one_mul] using hnodup_pair
  intro p q hpq
  have hpq_nat :
      (∏ i : Fin k, (tables i).entry ⟨3 * (p i).1.val + (p i).2.val, by omega⟩) =
      (∏ i : Fin k, (tables i).entry ⟨3 * (q i).1.val + (q i).2.val, by omega⟩) := by
    apply Nat.cast_injective (R := ℤ)
    simp only [Nat.cast_prod, htab]
    exact hpq
  exact ((List.nodup_map_iff_inj_on hnodup.of_map).mp hnodup)
    p (mem_allTuples k p) q (mem_allTuples k q) hpq_nat

/-- **Eight-prime extension criterion**: if the `9^k` entry-square products of `A : Fin k → M_3(ℤ)`
are pairwise distinct, and the `(k + 1)`-st positive entry-square table `B` has `8` distinct cells
`u 0, …, u 7` each divisible by a prime `p j` that divides neither any other cell of `B` nor any
cell of `A 0, …, A (k - 1)`, then all `9^(k + 1)` entry-square products of `Fin.snoc A B` are
pairwise distinct. -/
theorem injective_prod_snoc_of_eight_primes {k : ℕ}
    (A : Fin k → Matrix (Fin 3) (Fin 3) ℤ) (B : Matrix (Fin 3) (Fin 3) ℤ)
    (hf : Function.Injective (fun x : Fin k → Fin 3 × Fin 3 ↦
      ∏ i : Fin k, entrySquareArray (A i) (x i).1 (x i).2))
    (hB_pos : ∀ v : Fin 3 × Fin 3, 0 < (entrySquareArray B v.1 v.2).natAbs)
    (p : Fin 8 → ℕ) (u : Fin 8 → Fin 3 × Fin 3)
    (hp_prime : ∀ j : Fin 8, Nat.Prime (p j))
    (hu_inj : Function.Injective u)
    (hdvd_diag : ∀ j : Fin 8, p j ∣ (entrySquareArray B (u j).1 (u j).2).natAbs)
    (hndvd_off : ∀ (j : Fin 8) (v : Fin 3 × Fin 3),
      v ≠ u j → ¬ (p j ∣ (entrySquareArray B v.1 v.2).natAbs))
    (hndvd_prev : ∀ (j : Fin 8) (i : Fin k) (v : Fin 3 × Fin 3),
      ¬ (p j ∣ (entrySquareArray (A i) v.1 v.2).natAbs)) :
    Function.Injective (fun q : Fin (k + 1) → Fin 3 × Fin 3 ↦
      ∏ i : Fin (k + 1),
        entrySquareArray (Fin.snoc (α := fun _ ↦ Matrix (Fin 3) (Fin 3) ℤ) A B i)
          (q i).1 (q i).2) := by
  let f : (Fin k → Fin 3 × Fin 3) → ℕ := fun x ↦
    ∏ i : Fin k, (entrySquareArray (A i) (x i).1 (x i).2).natAbs
  let g : Fin 3 × Fin 3 → ℕ := fun v ↦ (entrySquareArray B v.1 v.2).natAbs
  have hcast_f : ∀ x, (f x : ℤ) = ∏ i : Fin k, entrySquareArray (A i) (x i).1 (x i).2 := by
    intro x
    simp only [f, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Int.natAbs_of_nonneg (sq_nonneg _)
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ hfx
    apply hf
    dsimp only
    rw [← hcast_f x₁, ← hcast_f x₂, hfx]
  have hf_ndvd : ∀ (j : Fin 8) (x : Fin k → Fin 3 × Fin 3), ¬ (p j ∣ f x) := by
    intro j x hdvd
    obtain ⟨i, _, hi⟩ := (hp_prime j).prime.exists_mem_finset_dvd hdvd
    exact hndvd_prev j i (x i) hi
  have hdvd_iff : ∀ (j : Fin 8) (q : Fin (k + 1) → Fin 3 × Fin 3),
      p j ∣ f (Fin.init q) * g (q (Fin.last k)) ↔ q (Fin.last k) = u j := by
    intro j q
    constructor
    · intro hdvd
      rcases (hp_prime j).dvd_mul.mp hdvd with h1 | h2
      · exact absurd h1 (hf_ndvd j (Fin.init q))
      · by_contra hne
        exact hndvd_off j (q (Fin.last k)) hne h2
    · intro hq
      rw [hq]
      exact dvd_mul_of_dvd_right (hdvd_diag j) _
  intro q₁ q₂ hprod
  have hprod_nat :
      f (Fin.init q₁) * g (q₁ (Fin.last k)) = f (Fin.init q₂) * g (q₂ (Fin.last k)) := by
    have h1 := congrArg Int.natAbs hprod
    simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      Int.natAbs_mul, Int.natAbs_prod] at h1
    exact h1
  have hlast : q₁ (Fin.last k) = q₂ (Fin.last k) := by
    have hiff : ∀ j : Fin 8, q₁ (Fin.last k) = u j ↔ q₂ (Fin.last k) = u j := by
      intro j
      rw [← hdvd_iff j q₁, ← hdvd_iff j q₂, hprod_nat]
    by_cases hex : ∃ j : Fin 8, q₁ (Fin.last k) = u j
    · obtain ⟨j, hj⟩ := hex
      exact hj.trans ((hiff j).mp hj).symm
    · have hex₂ : ¬ ∃ j : Fin 8, q₂ (Fin.last k) = u j := by
        rintro ⟨j, hj⟩
        exact hex ⟨j, (hiff j).mpr hj⟩
      let S : Finset (Fin 3 × Fin 3) := Finset.univ \ Finset.univ.image u
      have hcardS : S.card ≤ 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ,
          Finset.card_image_of_injective _ hu_inj]
        simp
      have hmem₁ : q₁ (Fin.last k) ∈ S := by
        simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and]
        intro h
        rcases h with ⟨a, ha⟩
        exact hex ⟨a, ha.symm⟩
      have hmem₂ : q₂ (Fin.last k) ∈ S := by
        simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and]
        intro h
        rcases h with ⟨a, ha⟩
        exact hex₂ ⟨a, ha.symm⟩
      exact Finset.card_le_one.mp hcardS _ hmem₁ _ hmem₂
  have hinit_eq : f (Fin.init q₁) = f (Fin.init q₂) := by
    rw [hlast] at hprod_nat
    exact Nat.eq_of_mul_eq_mul_right (hB_pos (q₂ (Fin.last k))) hprod_nat
  have hinit := hf_inj hinit_eq
  rw [← Fin.snoc_init_self q₁, ← Fin.snoc_init_self q₂, hinit, hlast]

/-- **Unique-prime extension criterion**: if the `9^k` entry-square products of
`A : Fin k → M_3(ℤ)` are pairwise distinct, `B` has `m` distinct cells `u 0, …, u (m-1)` each
divisible by a unique prime `p j` absent from all other cells of `B` and all cells of `A`, and
the `r · 9^k` products with the remaining cells `w 0, …, w (r-1)` of `B` are pairwise distinct,
then all `9^(k + 1)` entry-square products of `Fin.snoc A B` are pairwise distinct. -/
theorem injective_prod_snoc_of_unique_primes {k m r : ℕ}
    (A : Fin k → Matrix (Fin 3) (Fin 3) ℤ) (B : Matrix (Fin 3) (Fin 3) ℤ)
    (hf : Function.Injective (fun x : Fin k → Fin 3 × Fin 3 ↦
      ∏ i : Fin k, entrySquareArray (A i) (x i).1 (x i).2))
    (hB_pos : ∀ v : Fin 3 × Fin 3, 0 < (entrySquareArray B v.1 v.2).natAbs)
    (p : Fin m → ℕ) (u : Fin m → Fin 3 × Fin 3) (w : Fin r → Fin 3 × Fin 3)
    (hp_prime : ∀ j : Fin m, Nat.Prime (p j))
    (hw_cover : ∀ v : Fin 3 × Fin 3, (∃ j : Fin m, v = u j) ∨ (∃ l : Fin r, v = w l))
    (hdvd_diag : ∀ j : Fin m, p j ∣ (entrySquareArray B (u j).1 (u j).2).natAbs)
    (hndvd_off : ∀ (j : Fin m) (v : Fin 3 × Fin 3),
      v ≠ u j → ¬ (p j ∣ (entrySquareArray B v.1 v.2).natAbs))
    (hndvd_prev : ∀ (j : Fin m) (i : Fin k) (v : Fin 3 × Fin 3),
      ¬ (p j ∣ (entrySquareArray (A i) v.1 v.2).natAbs))
    (hrem : Function.Injective (fun s : (Fin k → Fin 3 × Fin 3) × Fin r ↦
      (∏ i : Fin k, (entrySquareArray (A i) (s.1 i).1 (s.1 i).2).natAbs) *
        (entrySquareArray B (w s.2).1 (w s.2).2).natAbs)) :
    Function.Injective (fun q : Fin (k + 1) → Fin 3 × Fin 3 ↦
      ∏ i : Fin (k + 1),
        entrySquareArray (Fin.snoc (α := fun _ ↦ Matrix (Fin 3) (Fin 3) ℤ) A B i)
          (q i).1 (q i).2) := by
  let f : (Fin k → Fin 3 × Fin 3) → ℕ := fun x ↦
    ∏ i : Fin k, (entrySquareArray (A i) (x i).1 (x i).2).natAbs
  let g : Fin 3 × Fin 3 → ℕ := fun v ↦ (entrySquareArray B v.1 v.2).natAbs
  have hcast_f : ∀ x, (f x : ℤ) = ∏ i : Fin k, entrySquareArray (A i) (x i).1 (x i).2 := by
    intro x
    simp only [f, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ ↦ Int.natAbs_of_nonneg (sq_nonneg _)
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ hfx
    apply hf
    dsimp only
    rw [← hcast_f x₁, ← hcast_f x₂, hfx]
  have hf_ndvd : ∀ (j : Fin m) (x : Fin k → Fin 3 × Fin 3), ¬ (p j ∣ f x) := by
    intro j x hdvd
    obtain ⟨i, _, hi⟩ := (hp_prime j).prime.exists_mem_finset_dvd hdvd
    exact hndvd_prev j i (x i) hi
  have hdvd_iff : ∀ (j : Fin m) (q : Fin (k + 1) → Fin 3 × Fin 3),
      p j ∣ f (Fin.init q) * g (q (Fin.last k)) ↔ q (Fin.last k) = u j := by
    intro j q
    constructor
    · intro hdvd
      rcases (hp_prime j).dvd_mul.mp hdvd with h1 | h2
      · exact absurd h1 (hf_ndvd j (Fin.init q))
      · by_contra hne
        exact hndvd_off j (q (Fin.last k)) hne h2
    · intro hq
      rw [hq]
      exact dvd_mul_of_dvd_right (hdvd_diag j) _
  intro q₁ q₂ hprod
  have hprod_nat :
      f (Fin.init q₁) * g (q₁ (Fin.last k)) = f (Fin.init q₂) * g (q₂ (Fin.last k)) := by
    have h1 := congrArg Int.natAbs hprod
    simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      Int.natAbs_mul, Int.natAbs_prod] at h1
    exact h1
  have hiff : ∀ j : Fin m, q₁ (Fin.last k) = u j ↔ q₂ (Fin.last k) = u j := by
    intro j
    rw [← hdvd_iff j q₁, ← hdvd_iff j q₂, hprod_nat]
  by_cases hex : ∃ j : Fin m, q₁ (Fin.last k) = u j
  · obtain ⟨j, hj⟩ := hex
    have hlast : q₁ (Fin.last k) = q₂ (Fin.last k) := hj.trans ((hiff j).mp hj).symm
    have hinit_eq : f (Fin.init q₁) = f (Fin.init q₂) := by
      rw [hlast] at hprod_nat
      exact Nat.eq_of_mul_eq_mul_right (hB_pos (q₂ (Fin.last k))) hprod_nat
    have hinit := hf_inj hinit_eq
    rw [← Fin.snoc_init_self q₁, ← Fin.snoc_init_self q₂, hinit, hlast]
  · have hex₂ : ¬ ∃ j : Fin m, q₂ (Fin.last k) = u j := by
      rintro ⟨j, hj⟩
      exact hex ⟨j, (hiff j).mpr hj⟩
    obtain ⟨l₁, hl₁⟩ : ∃ l : Fin r, q₁ (Fin.last k) = w l := by
      rcases hw_cover (q₁ (Fin.last k)) with h | hw
      · exact absurd h hex
      · exact hw
    obtain ⟨l₂, hl₂⟩ : ∃ l : Fin r, q₂ (Fin.last k) = w l := by
      rcases hw_cover (q₂ (Fin.last k)) with h | hw
      · exact absurd h hex₂
      · exact hw
    have hs :
        (fun s : (Fin k → Fin 3 × Fin 3) × Fin r ↦
          f s.1 * g (w s.2)) (Fin.init q₁, l₁) =
        (fun s : (Fin k → Fin 3 × Fin 3) × Fin r ↦
          f s.1 * g (w s.2)) (Fin.init q₂, l₂) := by
      dsimp only
      rw [← hl₁, ← hl₂]
      exact hprod_nat
    have heq_pair := hrem hs
    have hinit : Fin.init q₁ = Fin.init q₂ := congrArg Prod.fst heq_pair
    have hl_eq : l₁ = l₂ := congrArg Prod.snd heq_pair
    have hlast : q₁ (Fin.last k) = q₂ (Fin.last k) := by
      rw [hl₁, hl₂, hl_eq]
    rw [← Fin.snoc_init_self q₁, ← Fin.snoc_init_self q₂, hinit, hlast]

/-- Soundness of `foldPairMod` for `r · 9^k` products `(∏ i, A_i(x_i)^2) * (B (w l))^2`. -/
theorem injective_prod_cells_of_bucket4PairMod {k M r : ℕ} [NeZero M]
    (A : Fin k → Matrix (Fin 3) (Fin 3) ℤ) (tables : Fin k → SqTable9)
    (B : Matrix (Fin 3) (Fin 3) ℤ) (w : Fin r → Fin 3 × Fin 3)
    (rows : List (List ℕ)) (cells : List ℕ)
    (hrows : rows = List.ofFn fun i ↦ (tables i).toList)
    (htab : ∀ i (x y : Fin 3),
      ((tables i).entry ⟨3 * x.val + y.val, by omega⟩ : ℤ) = entrySquareArray (A i) x y)
    (hcells : List.ofFn (fun l : Fin r ↦ (entrySquareArray B (w l).1 (w l).2).natAbs) = cells)
    (hok : ∀ res : Fin M,
      (foldPairMod M res.val (allTupleProds rows 1) cells .empty).isSome = true) :
    Function.Injective (fun s : (Fin k → Fin 3 × Fin 3) × Fin r ↦
      (∏ i : Fin k, (entrySquareArray (A i) (s.1 i).1 (s.1 i).2).natAbs) *
        (entrySquareArray B (w s.2).1 (w s.2).2).natAbs) := by
  have hnodup_pair :
      (((allTupleProds rows 1).map fun x ↦ cells.map (x * ·)).flatten).Nodup := by
    refine nodup_of_forall_mod_filter_nodup M _ fun res ↦ ?_
    have hr := hok res
    cases h : foldPairMod M res.val (allTupleProds rows 1) cells .empty with
    | none => simp [h] at hr
    | some t' =>
        obtain ⟨hinv', hperm⟩ :=
          foldPairMod_spec M res.val (allTupleProds rows 1) cells .empty t' (by trivial) h
        have hempty : Bucket4.empty.toList = [] := rfl
        rw [hempty, List.append_nil] at hperm
        exact List.nodup_reverse.mp (hperm.nodup_iff.mp hinv'.nodup)
  rw [hrows, allTupleProds_ofFn, ← hcells] at hnodup_pair
  let valOf : (Fin k → Fin 3 × Fin 3) × Fin r → ℕ := fun s ↦
    (∏ i : Fin k, (entrySquareArray (A i) (s.1 i).1 (s.1 i).2).natAbs) *
      (entrySquareArray B (w s.2).1 (w s.2).2).natAbs
  let pairList : List ((Fin k → Fin 3 × Fin 3) × Fin r) :=
    ((allTuples k).map fun x ↦ (List.finRange r).map fun l ↦ (x, l)).flatten
  have hmap_eq : pairList.map valOf =
      (((allTuples k).map fun p ↦
        1 * ∏ i : Fin k, (tables i).entry ⟨3 * (p i).1.val + (p i).2.val, by omega⟩).map
          fun x ↦ (List.ofFn fun l : Fin r ↦
            (entrySquareArray B (w l).1 (w l).2).natAbs).map (x * ·)).flatten := by
    simp only [pairList, List.map_flatten, List.map_map]
    refine congrArg List.flatten (List.map_congr_left fun x _ ↦ ?_)
    have hfx :
        (∏ i : Fin k, (tables i).entry ⟨3 * (x i).1.val + (x i).2.val, by omega⟩) =
          ∏ i : Fin k, (entrySquareArray (A i) (x i).1 (x i).2).natAbs := by
      apply Nat.cast_injective (R := ℤ)
      simp only [Nat.cast_prod, htab]
      exact Finset.prod_congr rfl fun i _ ↦ (Int.natAbs_of_nonneg (sq_nonneg _)).symm
    simp only [Function.comp_apply, one_mul, hfx, List.ofFn_eq_map, List.map_map]
    rfl
  have hnodup : (pairList.map valOf).Nodup := by
    rw [hmap_eq]
    exact hnodup_pair
  have hmem : ∀ s : (Fin k → Fin 3 × Fin 3) × Fin r, s ∈ pairList := by
    rintro ⟨x, l⟩
    rw [List.mem_flatten]
    refine ⟨(List.finRange r).map fun l' ↦ (x, l'),
      List.mem_map.mpr ⟨x, mem_allTuples k x, rfl⟩,
      List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩⟩
  intro s₁ s₂ hs
  exact ((List.nodup_map_iff_inj_on hnodup.of_map).mp hnodup)
    s₁ (hmem s₁) s₂ (hmem s₂) hs

end Papers.arxiv_2609_05530
