module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Mitsuru Funakoshi, Takuya
   Mieno, Masakazu Ishihata, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda,
   "Online Computation of Palindromes and Suffix Trees on Tries", arXiv:2601.16485,
   https://arxiv.org/abs/2601.16485. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16485.ColoredPredSpec

/-!
# Definition 1 and Euler-Tour NCA Theory (Section 4.1.3)

This module formalizes **Definition 1** (`def:semi_dynamic_LCA`, `main.tex:1008-1016`) and the
combinatorial Euler-tour theory underlying **Lemma 6** (`lem:semi_dynamic_nca`,
`main.tex:1018-1068`):

- **List order relation (`BeforeIn`)**: order-theoretic characterizations of `Sublist`,
  `insertAfterList`, and `listPred` on `Nodup` lists (reused in both Section 4.1.3 and Section 4.2).
- **Definition 1** (`ColoredTree`, `SemiDynamicNCAOp`, `semiDynamicNCASpec`,
  `IncrSemiDynamicNCAOp`, `incrSemiDynamicNCASpec`): rooted colored tree with `InsertLeaf`,
  `DeleteLeaf`, and `NCA` (both inclusive and strict variants).
- **Euler-Tour NCA Theorem** (`EulerTourRep`, `eulerTour_pred_nca`, `eulerTourRep_insertLeaf`,
  `eulerTourRep_deleteLeaf`): proves that `listPred` before `(v, false)` plus one stored
  same-color strict-ancestor pointer determines `strictNCA v c`, and that Euler-tour nesting is
  preserved under leaf insertions and deletions.
-/

public section

namespace Papers.arxiv_2601_16485

open Cslib.DataStructure

section ListOrderHelpers

variable {α : Type*}

/-- `BeforeIn L a b` holds when `a` appears strictly before `b` in list `L`. -/
@[expose] def BeforeIn (L : List α) (a b : α) : Prop :=
  ∃ i j, ∃ hi : i < L.length, ∃ hj : j < L.length, i < j ∧ L[i] = a ∧ L[j] = b

/-- Left endpoint of `BeforeIn` belongs to `L`. -/
theorem BeforeIn.mem_left {L : List α} {a b : α} (h : BeforeIn L a b) : a ∈ L := by
  obtain ⟨i, _, hi, _, _, rfl, _⟩ := h
  exact List.getElem_mem hi

/-- Right endpoint of `BeforeIn` belongs to `L`. -/
theorem BeforeIn.mem_right {L : List α} {a b : α} (h : BeforeIn L a b) : b ∈ L := by
  obtain ⟨_, j, _, hj, _, _, rfl⟩ := h
  exact List.getElem_mem hj

/-- `BeforeIn` is irreflexive on a `Nodup` list. -/
theorem BeforeIn.irrefl {L : List α} (hnd : L.Nodup) {a : α} (h : BeforeIn L a a) : False := by
  obtain ⟨i, j, hi, hj, hij, hia, hja⟩ := h
  exact (List.pairwise_iff_getElem.mp hnd) i j hi hj hij (hia.trans hja.symm)

/-- `BeforeIn` is asymmetric on a `Nodup` list. -/
theorem BeforeIn.asymm {L : List α} (hnd : L.Nodup) {a b : α}
    (hab : BeforeIn L a b) (hba : BeforeIn L b a) : False := by
  obtain ⟨i, j, hi, hj, hij, hia, hjb⟩ := hab
  obtain ⟨k, l, hk, hl, hkl, hkb, hla⟩ := hba
  have hik : i = l := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hnd) i l hi hl hlt (hia.trans hla.symm)
    · exact (List.pairwise_iff_getElem.mp hnd) l i hl hi hgt (hla.trans hia.symm)
  have hjk : j = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hnd) j k hj hk hlt (hjb.trans hkb.symm)
    · exact (List.pairwise_iff_getElem.mp hnd) k j hk hj hgt (hkb.trans hjb.symm)
  omega

/-- `BeforeIn` is transitive on a `Nodup` list. -/
theorem BeforeIn.trans {L : List α} (hnd : L.Nodup) {a b c : α}
    (hab : BeforeIn L a b) (hbc : BeforeIn L b c) : BeforeIn L a c := by
  obtain ⟨i, j, hi, hj, hij, hia, hjb⟩ := hab
  obtain ⟨k, l, hk, hl, hkl, hkb, hlc⟩ := hbc
  have hjk : j = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hnd) j k hj hk hlt (hjb.trans hkb.symm)
    · exact (List.pairwise_iff_getElem.mp hnd) k j hk hj hgt (hkb.trans hjb.symm)
  exact ⟨i, l, hi, hl, by omega, hia, hlc⟩

/-- Distinct elements of `L` are comparable by `BeforeIn`. -/
theorem beforeIn_trichotomy {L : List α} {a b : α} (ha : a ∈ L) (hb : b ∈ L) :
    BeforeIn L a b ∨ a = b ∨ BeforeIn L b a := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact Or.inl ⟨i, j, hi, hj, hlt, rfl, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨j, i, hj, hi, hgt, rfl, rfl⟩)

/-- `BeforeIn` in `x :: L` decomposes into head-vs-tail or tail-vs-tail. -/
theorem beforeIn_cons_iff {x : α} {L : List α} {a b : α} :
    BeforeIn (x :: L) a b ↔ (a = x ∧ b ∈ L) ∨ BeforeIn L a b := by
  constructor
  · rintro ⟨i, j, hi, hj, hij, hia, hjb⟩
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hia hjb
        exact Or.inl ⟨hia.symm, hjb ▸ List.getElem_mem (by simp at hj; omega)⟩
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ] at hia hjb
        exact Or.inr ⟨i', j', by simp at hi; omega, by simp at hj; omega, by omega, hia, hjb⟩
  · rintro (⟨rfl, hb⟩ | ⟨i, j, hi, hj, hij, hia, hjb⟩)
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      exact ⟨0, j + 1, by simp, by simp; omega, by omega, rfl, rfl⟩
    · exact ⟨i + 1, j + 1, by simp; omega, by simp; omega, by omega, hia, hjb⟩

/-- `Sublist` preserves `BeforeIn`. -/
theorem BeforeIn.of_sublist {L₁ L₂ : List α} (hsub : L₁.Sublist L₂) {a b : α}
    (h : BeforeIn L₁ a b) : BeforeIn L₂ a b := by
  induction hsub with
  | slnil => obtain ⟨i, _, hi, _⟩ := h; simp at hi
  | cons x _ ih => exact beforeIn_cons_iff.mpr (Or.inr (ih h))
  | cons_cons x hsub' ih =>
    rcases beforeIn_cons_iff.mp h with ⟨rfl, hb⟩ | h'
    · exact beforeIn_cons_iff.mpr (Or.inl ⟨rfl, hsub'.subset hb⟩)
    · exact beforeIn_cons_iff.mpr (Or.inr (ih h'))

/-- On a `Nodup` superlist, `Sublist` preserves and reflects `BeforeIn` on elements of `L₁`. -/
theorem beforeIn_iff_of_sublist {L₁ L₂ : List α} (hsub : L₁.Sublist L₂) (hnd₂ : L₂.Nodup)
    {a b : α} (ha : a ∈ L₁) (hb : b ∈ L₁) :
    BeforeIn L₁ a b ↔ BeforeIn L₂ a b := by
  refine ⟨fun h ↦ h.of_sublist hsub, fun h ↦ ?_⟩
  rcases beforeIn_trichotomy ha hb with hab | rfl | hba
  · exact hab
  · exact absurd h (BeforeIn.irrefl hnd₂)
  · exact absurd (hba.of_sublist hsub) (fun h' ↦ BeforeIn.asymm hnd₂ h h')

/-- `L` is a sublist of `insertAfterList (some p) new L`. -/
theorem sublist_insertAfterList {α : Type} [DecidableEq α] (p new : α) (L : List α) :
    L.Sublist (insertAfterList (some p) new L) := by
  induction L with
  | nil => exact List.Sublist.slnil
  | cons x xs ih =>
    rw [insertAfterList_some_cons]
    split_ifs
    · exact List.Sublist.cons_cons x (List.Sublist.cons new (List.Sublist.refl xs))
    · exact List.Sublist.cons_cons x ih

/-- Left-side `BeforeIn` characterization for `insertAfterList (some p) new L` when `L.Nodup`,
`p ∈ L`, and `new ∉ L`. -/
theorem beforeIn_insertAfterList_left {α : Type} [DecidableEq α] {L : List α}
    (hnd : L.Nodup) {p new x : α} (hp : p ∈ L) (hfresh : new ∉ L) (hx : x ∈ L) :
    BeforeIn (insertAfterList (some p) new L) x new ↔ x = p ∨ BeforeIn L x p := by
  induction L with
  | nil => simp at hp
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.mem_cons, not_or] at hfresh
    rw [insertAfterList_some_cons]
    by_cases hxp : hd = p
    · subst hxp
      simp only [↓reduceIte]
      constructor
      · intro h
        rcases beforeIn_cons_iff.mp h with ⟨rfl, _⟩ | h1
        · exact Or.inl rfl
        · rcases beforeIn_cons_iff.mp h1 with ⟨_, hmem⟩ | h2
          · exact absurd hmem hfresh.2
          · exact absurd h2.mem_right hfresh.2
      · rintro (rfl | h)
        · exact beforeIn_cons_iff.mpr (Or.inl ⟨rfl, List.mem_cons_self⟩)
        · rcases beforeIn_cons_iff.mp h with ⟨_, hp_tl⟩ | h'
          · exact absurd hp_tl hnd.1
          · exact absurd h'.mem_right hnd.1
    · simp only [hxp, ↓reduceIte]
      have hptl : p ∈ tl := (List.mem_cons.mp hp).resolve_left (Ne.symm hxp)
      rcases List.mem_cons.mp hx with rfl | hxtl
      · constructor
        · intro _
          exact Or.inr (beforeIn_cons_iff.mpr (Or.inl ⟨rfl, hptl⟩))
        · intro _
          have hmem_new : new ∈ insertAfterList (some p) new tl :=
            (mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hptl)).mpr (Or.inl rfl)
          exact beforeIn_cons_iff.mpr (Or.inl ⟨rfl, hmem_new⟩)
      · have hxne : x ≠ hd := fun h ↦ hnd.1 (h ▸ hxtl)
        have hih := ih hnd.2 hptl hfresh.2 hxtl
        rw [beforeIn_cons_iff, beforeIn_cons_iff, hih]
        constructor
        · rintro (⟨h, _⟩ | h)
          · exact absurd h hxne
          · rcases h with rfl | h'
            · exact Or.inl rfl
            · exact Or.inr (Or.inr h')
        · rintro (rfl | ⟨h, _⟩ | h')
          · exact Or.inr (Or.inl rfl)
          · exact absurd h hxne
          · exact Or.inr (Or.inr h')

/-- Right-side `BeforeIn` characterization for `insertAfterList (some p) new L`. -/
theorem beforeIn_insertAfterList_right {α : Type} [DecidableEq α] {L : List α}
    (hnd : L.Nodup) {p new x : α} (hp : p ∈ L) (hfresh : new ∉ L) (hx : x ∈ L) :
    BeforeIn (insertAfterList (some p) new L) new x ↔ BeforeIn L p x := by
  have hnd' : (insertAfterList (some p) new L).Nodup := nodup_insertAfterList hnd hfresh
  have hmem_new : new ∈ insertAfterList (some p) new L :=
    (mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hp)).mpr (Or.inl rfl)
  have hmem_x : x ∈ insertAfterList (some p) new L :=
    (mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hp)).mpr (Or.inr hx)
  have hne : x ≠ new := fun h ↦ hfresh (h ▸ hx)
  constructor
  · intro h
    rcases beforeIn_trichotomy hp hx with hpx | rfl | hxp
    · exact hpx
    · have h1 := (beforeIn_insertAfterList_left hnd hp hfresh hp).mpr (Or.inl rfl)
      exact absurd h (fun h' ↦ BeforeIn.asymm hnd' h1 h')
    · have h1 := (beforeIn_insertAfterList_left hnd hp hfresh hx).mpr (Or.inr hxp)
      exact absurd h (fun h' ↦ BeforeIn.asymm hnd' h1 h')
  · intro hpx
    rcases beforeIn_trichotomy hmem_new hmem_x with hnx | heq | hxn
    · exact hnx
    · exact absurd heq.symm hne
    · rcases (beforeIn_insertAfterList_left hnd hp hfresh hx).mp hxn with rfl | hxp
      · exact absurd hpx (BeforeIn.irrefl hnd)
      · exact absurd hpx (fun h ↦ BeforeIn.asymm hnd h hxp)

/-- Order-theoretic characterization of `listPred = none` via `BeforeIn`. -/
theorem listPred_eq_none_iff_beforeIn {ι σ : Type} [DecidableEq ι] [DecidableEq σ]
    {L : List ι} (hnd : L.Nodup) {e : ι} (he : e ∈ L) (colors : ι → Finset σ) (c : σ) :
    listPred L colors e c = none ↔ ∀ x ∈ L, BeforeIn L x e → c ∉ colors x := by
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
  rw [listPred_eq_none_iff hnd hidx]
  constructor
  · intro h x hx hbef
    obtain ⟨i, j, hi, hj, hij, hix, hje⟩ := hbef
    have hjidx : j = idx := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hnd) j idx hj hidx hlt hje
      · exact (List.pairwise_iff_getElem.mp hnd) idx j hidx hj hgt hje.symm
    subst j
    subst hix
    exact h i hij
  · intro h j hj
    exact h L[j] (List.getElem_mem (by omega)) ⟨j, idx, by omega, hidx, hj, rfl, rfl⟩

/-- Order-theoretic characterization of `listPred = some a` via `BeforeIn`. -/
theorem listPred_eq_some_iff_beforeIn {ι σ : Type} [DecidableEq ι] [DecidableEq σ]
    {L : List ι} (hnd : L.Nodup) {e : ι} (he : e ∈ L) (colors : ι → Finset σ) (c : σ) (a : ι) :
    listPred L colors e c = some a ↔
      a ∈ L ∧ BeforeIn L a e ∧ c ∈ colors a ∧
        ∀ x ∈ L, BeforeIn L x e → c ∈ colors x → x = a ∨ BeforeIn L x a := by
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
  rw [listPred_eq_some_iff hnd hidx]
  constructor
  · rintro ⟨j, hj, rfl, hjc, hmax⟩
    refine ⟨List.getElem_mem (by omega), ⟨j, idx, by omega, hidx, hj, rfl, rfl⟩, hjc, ?_⟩
    intro x hx hbef hxc
    obtain ⟨k, l, hk, hl, hkl, rfl, hle⟩ := hbef
    have hlidx : l = idx := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hnd) l idx hl hidx hlt hle
      · exact (List.pairwise_iff_getElem.mp hnd) idx l hidx hl hgt hle.symm
    subst l
    have hkj : k ≤ j := hmax k hkl hxc
    rcases eq_or_lt_of_le hkj with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨k, j, hk, by omega, hlt, rfl, rfl⟩
  · rintro ⟨haL, hbef, hac, hmax⟩
    obtain ⟨j, l, hj, hl, hjl, hja, hle⟩ := hbef
    have hlidx : l = idx := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hnd) l idx hl hidx hlt hle
      · exact (List.pairwise_iff_getElem.mp hnd) idx l hidx hl hgt hle.symm
    subst l
    refine ⟨j, hjl, hja, hac, fun k hk hkc ↦ ?_⟩
    have hkx := hmax L[k] (List.getElem_mem (by omega))
      ⟨k, idx, by omega, hidx, hk, rfl, rfl⟩ hkc
    rcases hkx with heq | hbef_ka
    · by_contra hne
      have hkj : k ≠ j := by omega
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hnd) k j (by omega) hj hlt (heq.trans hja.symm)
      · exact (List.pairwise_iff_getElem.mp hnd) j k hj (by omega) hgt (hja.trans heq.symm)
    · by_contra hgt
      have hjk : j < k := by omega
      exact BeforeIn.asymm hnd hbef_ka ⟨j, k, hj, by omega, hjk, hja, rfl⟩

end ListOrderHelpers

section Definition1

/-- A finite rooted tree with at most one color per node (**Definition 1**, `def:semi_dynamic_LCA`,
`main.tex:1008-1016`). -/
structure ColoredTree (ν σ : Type) where
  /-- Root node of the tree. -/
  root : ν
  /-- Finite set of active nodes in the tree. -/
  nodes : Finset ν
  /-- The root always belongs to `nodes`. -/
  root_mem : root ∈ nodes
  /-- Parent pointer (`none` at the root, `some p` at non-root nodes). -/
  parent : ν → Option ν
  /-- The root has no parent. -/
  parent_root : parent root = none
  /-- Every non-root active node has an active parent. -/
  parent_mem : ∀ v ∈ nodes, v ≠ root → ∃ p ∈ nodes, parent v = some p
  /-- Depth of each active node (`0` at root, `depth p + 1` at children of `p`). -/
  depth : ν → ℕ
  /-- Root sits at depth `0`. -/
  depth_root : depth root = 0
  /-- Child depth exceeds parent depth by `1` (ensures acyclicity and termination). -/
  depth_parent : ∀ v ∈ nodes, ∀ p, parent v = some p → depth v = depth p + 1
  /-- Optional color assigned to each node (`none` if uncolored, e.g. root of suffix-link tree). -/
  color : ν → Option σ

/-- Root-only colored tree. -/
@[expose, simps] def ColoredTree.singleton {ν σ : Type} (r : ν) (c : Option σ) :
    ColoredTree ν σ where
  root := r
  nodes := {r}
  root_mem := Finset.mem_singleton_self r
  parent := fun _ ↦ none
  parent_root := rfl
  parent_mem v hv hne := absurd (Finset.mem_singleton.mp hv) hne
  depth := fun _ ↦ 0
  depth_root := rfl
  depth_parent _ _ _ h := by cases h
  color := fun _ ↦ c

/-- Fuel-bounded walk along parent pointers starting at `v`. -/
@[expose] def ancWalk {ν : Type} (parent : ν → Option ν) : ℕ → ν → List ν
  | 0, v => [v]
  | n + 1, v =>
    match parent v with
    | none => [v]
    | some p => v :: ancWalk parent n p

/-- Base case `ancWalk parent 0 v = [v]`. -/
@[simp] theorem ancWalk_zero {ν : Type} (parent : ν → Option ν) (v : ν) :
    ancWalk parent 0 v = [v] := rfl

/-- Step case for `ancWalk parent (n + 1) v`. -/
@[simp] theorem ancWalk_succ {ν : Type} (parent : ν → Option ν) (n : ℕ) (v : ν) :
    ancWalk parent (n + 1) v =
      match parent v with
      | none => [v]
      | some p => v :: ancWalk parent n p := rfl

/-- Path of ancestors from `v` up to `T.root` (inclusive of `v` and `T.root`), ordered from
deepest (`v`) to shallowest (`T.root`). -/
@[expose] def ColoredTree.ancList {ν σ : Type} (T : ColoredTree ν σ) (v : ν) : List ν :=
  ancWalk T.parent (T.depth v) v

/-- Ancestor-walk formula for `ColoredTree.ancList`. -/
theorem ColoredTree.ancList_eq_ancWalk {ν σ : Type} (T : ColoredTree ν σ) (v : ν) :
    T.ancList v = ancWalk T.parent (T.depth v) v := rfl

/-- Strict ancestors of `v` in `T` (excluding `v`), ordered from deepest to shallowest. -/
@[expose] def ColoredTree.strictAncList {ν σ : Type} (T : ColoredTree ν σ) (v : ν) : List ν :=
  (T.ancList v).tail

/-- Tail formula for `ColoredTree.strictAncList`. -/
theorem ColoredTree.strictAncList_eq_tail {ν σ : Type} (T : ColoredTree ν σ) (v : ν) :
    T.strictAncList v = (T.ancList v).tail := rfl

/-- Nearest strict ancestor of `v` (excluding `v` itself) colored by `c`. -/
@[expose] def ColoredTree.strictNCA {ν σ : Type} [DecidableEq σ]
    (T : ColoredTree ν σ) (v : ν) (c : σ) : Option ν :=
  (T.strictAncList v).find? fun u ↦ decide (T.color u = some c)

/-- List-`find?` formula for `ColoredTree.strictNCA`. -/
theorem ColoredTree.strictNCA_eq_find? {ν σ : Type} [DecidableEq σ]
    (T : ColoredTree ν σ) (v : ν) (c : σ) :
    T.strictNCA v c = (T.strictAncList v).find? fun u ↦ decide (T.color u = some c) := rfl

/-- Nearest ancestor of `v` (including `v` itself) colored by `c` (**Definition 1**,
`main.tex:1013`). -/
@[expose] def ColoredTree.inclusiveNCA {ν σ : Type} [DecidableEq σ]
    (T : ColoredTree ν σ) (v : ν) (c : σ) : Option ν :=
  (T.ancList v).find? fun u ↦ decide (T.color u = some c)

/-- List-`find?` formula for `ColoredTree.inclusiveNCA`. -/
theorem ColoredTree.inclusiveNCA_eq_find? {ν σ : Type} [DecidableEq σ]
    (T : ColoredTree ν σ) (v : ν) (c : σ) :
    T.inclusiveNCA v c = (T.ancList v).find? fun u ↦ decide (T.color u = some c) := rfl

/-- Predicate stating that `v` is a non-root leaf of `T`. -/
abbrev ColoredTree.IsLeaf {ν σ : Type} (T : ColoredTree ν σ) (v : ν) : Prop :=
  v ∈ T.nodes ∧ v ≠ T.root ∧ ∀ u ∈ T.nodes, T.parent u ≠ some v

/-- Insert a fresh leaf `new` as a child of `u` with color `c` (`main.tex:1011`). -/
@[expose, simps] def ColoredTree.insertLeaf {ν σ : Type} [DecidableEq ν]
    (T : ColoredTree ν σ) (u new : ν) (c : σ) (hu : u ∈ T.nodes) (hfresh : new ∉ T.nodes) :
    ColoredTree ν σ where
  root := T.root
  nodes := insert new T.nodes
  root_mem := Finset.mem_insert_of_mem T.root_mem
  parent := Function.update T.parent new (some u)
  parent_root := by
    have hne : T.root ≠ new := fun h ↦ hfresh (h ▸ T.root_mem)
    rw [Function.update_of_ne hne]; exact T.parent_root
  parent_mem v hv hne := by
    rcases Finset.mem_insert.mp hv with rfl | hvT
    · exact ⟨u, Finset.mem_insert_of_mem hu, by simp⟩
    · have hvn : v ≠ new := fun h ↦ hfresh (h ▸ hvT)
      obtain ⟨p, hp, hvp⟩ := T.parent_mem v hvT hne
      exact ⟨p, Finset.mem_insert_of_mem hp, by simp [Function.update_of_ne hvn, hvp]⟩
  depth := Function.update T.depth new (T.depth u + 1)
  depth_root := by
    have hne : T.root ≠ new := fun h ↦ hfresh (h ▸ T.root_mem)
    rw [Function.update_of_ne hne]; exact T.depth_root
  depth_parent v hv p hvp := by
    rcases Finset.mem_insert.mp hv with hveq | hvT
    · subst v
      simp only [Function.update_self, Option.some.injEq] at hvp
      subst hvp
      have hun : u ≠ new := fun h ↦ hfresh (h ▸ hu)
      simp [Function.update_of_ne hun]
    · have hvn : v ≠ new := fun h ↦ hfresh (h ▸ hvT)
      simp only [Function.update_of_ne hvn] at hvp ⊢
      have hpT : p ∈ T.nodes := by
        by_cases hvr : v = T.root
        · subst hvr; rw [T.parent_root] at hvp; cases hvp
        · obtain ⟨p', hp', hvp'⟩ := T.parent_mem v hvT hvr
          rw [hvp] at hvp'; cases hvp'; exact hp'
      have hpn : p ≠ new := fun h ↦ hfresh (h ▸ hpT)
      rw [Function.update_of_ne hpn]
      exact T.depth_parent v hvT p hvp
  color := Function.update T.color new (some c)

/-- Delete a non-root leaf `v` from `T` (`main.tex:1012`). -/
@[expose, simps] def ColoredTree.deleteLeaf {ν σ : Type} [DecidableEq ν]
    (T : ColoredTree ν σ) (v : ν) (hleaf : T.IsLeaf v) : ColoredTree ν σ where
  root := T.root
  nodes := T.nodes.erase v
  root_mem := Finset.mem_erase.mpr ⟨Ne.symm hleaf.2.1, T.root_mem⟩
  parent := T.parent
  parent_root := T.parent_root
  parent_mem x hx hne := by
    have hxT : x ∈ T.nodes := Finset.mem_of_mem_erase hx
    obtain ⟨p, hp, hxp⟩ := T.parent_mem x hxT hne
    have hpv : p ≠ v := fun h ↦ hleaf.2.2 x hxT (h ▸ hxp)
    exact ⟨p, Finset.mem_erase.mpr ⟨hpv, hp⟩, hxp⟩
  depth := T.depth
  depth_root := T.depth_root
  depth_parent x hx p hxp := T.depth_parent x (Finset.mem_of_mem_erase hx) p hxp
  color := T.color

section AncestorProperties

variable {ν σ : Type}

/-- `ancList` at the root is `[T.root]`. -/
theorem ColoredTree.ancList_root (T : ColoredTree ν σ) : T.ancList T.root = [T.root] := by
  simp [ColoredTree.ancList, T.depth_root]

/-- `ancList` unfolds along `parent`. -/
theorem ColoredTree.ancList_of_parent {T : ColoredTree ν σ} {v p : ν}
    (hv : v ∈ T.nodes) (hvp : T.parent v = some p) :
    T.ancList v = v :: T.ancList p := by
  unfold ColoredTree.ancList
  rw [T.depth_parent v hv p hvp]
  simp [ancWalk, hvp]

/-- `strictAncList` unfolds along `parent`. -/
theorem ColoredTree.strictAncList_of_parent {T : ColoredTree ν σ} {v p : ν}
    (hv : v ∈ T.nodes) (hvp : T.parent v = some p) :
    T.strictAncList v = T.ancList p := by
  simp [ColoredTree.strictAncList, T.ancList_of_parent hv hvp]

/-- `v` is the head of `T.ancList v`. -/
theorem ColoredTree.ancList_eq_cons (T : ColoredTree ν σ) (v : ν) :
    T.ancList v = v :: T.strictAncList v := by
  unfold ColoredTree.strictAncList ColoredTree.ancList
  cases hd : T.depth v with
  | zero => simp [ancWalk]
  | succ n =>
    cases hp : T.parent v with
    | none => simp [ancWalk, hp]
    | some p => simp [ancWalk, hp]

/-- Relation between `inclusiveNCA` and `strictNCA`. -/
theorem ColoredTree.inclusiveNCA_eq [DecidableEq σ] (T : ColoredTree ν σ) (v : ν) (c : σ) :
    T.inclusiveNCA v c = if T.color v = some c then some v else T.strictNCA v c := by
  unfold ColoredTree.inclusiveNCA ColoredTree.strictNCA
  rw [T.ancList_eq_cons v, List.find?_cons]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Every element of `T.ancList v` belongs to `T.nodes` when `v ∈ T.nodes`, and every strict
ancestor has strictly smaller depth. -/
theorem ColoredTree.mem_ancList_props {T : ColoredTree ν σ} :
    ∀ n v, T.depth v = n → v ∈ T.nodes →
      (∀ u ∈ T.ancList v, u ∈ T.nodes ∧ T.depth u ≤ T.depth v) ∧
      (∀ u ∈ T.strictAncList v, T.depth u < T.depth v) := by
  intro n
  induction n with
  | zero =>
    intro v hdv hv
    have hvr : v = T.root := by
      by_contra hne
      obtain ⟨p, _, hvp⟩ := T.parent_mem v hv hne
      have := T.depth_parent v hv p hvp
      omega
    subst hvr
    simp [T.ancList_root, ColoredTree.strictAncList, T.root_mem]
  | succ n ih =>
    intro v hdv hv
    have hvr : v ≠ T.root := fun h ↦ by subst h; rw [T.depth_root] at hdv; omega
    obtain ⟨p, hp, hvp⟩ := T.parent_mem v hv hvr
    have hdp : T.depth p = n := by have := T.depth_parent v hv p hvp; omega
    obtain ⟨ih1, ih2⟩ := ih p hdp hp
    rw [T.ancList_of_parent hv hvp, T.strictAncList_of_parent hv hvp]
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hup
      · exact ⟨hv, le_refl _⟩
      · obtain ⟨huT, hdu⟩ := ih1 u hup
        exact ⟨huT, by omega⟩
    · obtain ⟨_, hdu⟩ := ih1 u hu
      omega

/-- Every ancestor of `v` belongs to `T.nodes`. -/
theorem ColoredTree.mem_nodes_of_mem_ancList {T : ColoredTree ν σ} {u v : ν}
    (hv : v ∈ T.nodes) (hu : u ∈ T.ancList v) : u ∈ T.nodes :=
  (T.mem_ancList_props (T.depth v) v rfl hv).1 u hu |>.1

/-- Strict ancestors have strictly smaller depth. -/
theorem ColoredTree.depth_lt_of_mem_strictAncList {T : ColoredTree ν σ} {u v : ν}
    (hv : v ∈ T.nodes) (hu : u ∈ T.strictAncList v) : T.depth u < T.depth v :=
  (T.mem_ancList_props (T.depth v) v rfl hv).2 u hu

/-- `T.ancList v` is suffix-closed: if `u ∈ T.ancList v`, then `T.ancList u` is a suffix of
`T.ancList v`. -/
theorem ColoredTree.ancList_suffix_of_mem {T : ColoredTree ν σ} :
    ∀ n v, T.depth v = n → v ∈ T.nodes → ∀ u ∈ T.ancList v,
      ∃ pre, T.ancList v = pre ++ T.ancList u ∧ ∀ x ∈ pre, T.depth u < T.depth x := by
  intro n
  induction n with
  | zero =>
    intro v hdv hv u hu
    have hvr : v = T.root := by
      by_contra hne
      obtain ⟨p, _, hvp⟩ := T.parent_mem v hv hne
      have := T.depth_parent v hv p hvp; omega
    subst hvr
    rw [T.ancList_root] at hu
    have hur : u = T.root := List.mem_singleton.mp hu
    subst hur
    exact ⟨[], by simp, fun _ h ↦ by simp at h⟩
  | succ n ih =>
    intro v hdv hv u hu
    have hvr : v ≠ T.root := fun h ↦ by subst h; rw [T.depth_root] at hdv; omega
    obtain ⟨p, hp, hvp⟩ := T.parent_mem v hv hvr
    have hdp : T.depth p = n := by have := T.depth_parent v hv p hvp; omega
    rw [T.ancList_of_parent hv hvp] at hu ⊢
    rcases List.mem_cons.mp hu with rfl | hup
    · exact ⟨[], by simp [T.ancList_of_parent hv hvp], fun _ h ↦ by simp at h⟩
    · obtain ⟨pre, hpre, hgt⟩ := ih p hdp hp u hup
      have hdu : T.depth u < T.depth v := by
        have := (T.mem_ancList_props n p hdp hp).1 u hup
        omega
      refine ⟨v :: pre, by simp [hpre], fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxp
      · exact hdu
      · exact hgt x hxp

/-- Any two elements in `T.ancList v` are ordered by strictly decreasing `T.depth`. -/
theorem ColoredTree.strictAncList_pairwise_depth {T : ColoredTree ν σ} {v : ν} (hv : v ∈ T.nodes) :
    (T.ancList v).Pairwise fun a b ↦ T.depth b < T.depth a := by
  generalize hn : T.depth v = n
  induction n generalizing v with
  | zero =>
    have hvr : v = T.root := by
      by_contra hne
      obtain ⟨p, _, hvp⟩ := T.parent_mem v hv hne
      have := T.depth_parent v hv p hvp; omega
    subst hvr
    simp [T.ancList_root]
  | succ n ih =>
    have hvr : v ≠ T.root := fun h ↦ by subst h; rw [T.depth_root] at hn; omega
    obtain ⟨p, hp, hvp⟩ := T.parent_mem v hv hvr
    have hdp : T.depth p = n := by have := T.depth_parent v hv p hvp; omega
    rw [T.ancList_of_parent hv hvp, List.pairwise_cons]
    exact ⟨fun u hu ↦ by have := (T.mem_ancList_props n p hdp hp).1 u hu; omega, ih hp hdp⟩

/-- `insertLeaf` does not change `ancList` of existing nodes. -/
theorem ColoredTree.ancList_insertLeaf_old [DecidableEq ν] {T : ColoredTree ν σ}
    {u new : ν} {c : σ} (hu : u ∈ T.nodes) (hfresh : new ∉ T.nodes) :
    ∀ n v, T.depth v = n → v ∈ T.nodes →
      (T.insertLeaf u new c hu hfresh).ancList v = T.ancList v := by
  intro n
  induction n with
  | zero =>
    intro v hdv hv
    have hvr : v = T.root := by
      by_contra hne
      obtain ⟨p, _, hvp⟩ := T.parent_mem v hv hne
      have := T.depth_parent v hv p hvp; omega
    subst hvr
    rw [T.ancList_root]
    exact (T.insertLeaf u new c hu hfresh).ancList_root
  | succ n ih =>
    intro v hdv hv
    have hvr : v ≠ T.root := fun h ↦ by subst h; rw [T.depth_root] at hdv; omega
    obtain ⟨p, hp, hvp⟩ := T.parent_mem v hv hvr
    have hdp : T.depth p = n := by have := T.depth_parent v hv p hvp; omega
    have hvn : v ≠ new := fun h ↦ hfresh (h ▸ hv)
    have hvp' : (T.insertLeaf u new c hu hfresh).parent v = some p := by
      simp [ColoredTree.insertLeaf, Function.update_of_ne hvn, hvp]
    rw [ColoredTree.ancList_of_parent (Finset.mem_insert_of_mem hv) hvp',
      T.ancList_of_parent hv hvp, ih p hdp hp]

/-- `insertLeaf` preserves `strictNCA` of existing nodes. -/
theorem ColoredTree.strictNCA_insertLeaf_old [DecidableEq ν] [DecidableEq σ]
    {T : ColoredTree ν σ} {u new : ν} {c c' : σ} (hu : u ∈ T.nodes) (hfresh : new ∉ T.nodes)
    {v : ν} (hv : v ∈ T.nodes) :
    (T.insertLeaf u new c hu hfresh).strictNCA v c' = T.strictNCA v c' := by
  unfold ColoredTree.strictNCA ColoredTree.strictAncList
  rw [T.ancList_insertLeaf_old (c := c) hu hfresh (T.depth v) v rfl hv]
  have hcongr : ∀ L : List ν, (∀ x ∈ L, x ∈ T.nodes) →
      L.find? (fun x ↦ decide ((T.insertLeaf u new c hu hfresh).color x = some c')) =
      L.find? (fun x ↦ decide (T.color x = some c')) := by
    intro L hL
    induction L with
    | nil => rfl
    | cons x xs ih =>
      have hxT : x ∈ T.nodes := hL x List.mem_cons_self
      have hxn : x ≠ new := fun h ↦ hfresh (h ▸ hxT)
      simp only [List.find?_cons]
      have hcol_x : (T.insertLeaf u new c hu hfresh).color x = T.color x :=
        Function.update_of_ne hxn _ _
      rw [hcol_x]
      cases decide (T.color x = some c')
      · exact ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)
      · rfl
  exact hcongr _ fun x hx ↦
    T.mem_nodes_of_mem_ancList hv (by rw [T.ancList_eq_cons v]; exact List.mem_cons_of_mem _ hx)

/-- `deleteLeaf` does not change `ancList` of remaining nodes. -/
theorem ColoredTree.ancList_deleteLeaf [DecidableEq ν] {T : ColoredTree ν σ} {d : ν}
    (hleaf : T.IsLeaf d) (v : ν) :
    (T.deleteLeaf d hleaf).ancList v = T.ancList v := rfl

end AncestorProperties

/-- Full operations for the semi-dynamic NCA problem (**Definition 1**, `main.tex:1008-1016`). -/
inductive SemiDynamicNCAOp (ν σ : Type)
  /-- Insert fresh leaf `new` as a child of `u` with color `c`. -/
  | insertLeaf (u new : ν) (c : σ)
  /-- Delete non-root leaf `v`. -/
  | deleteLeaf (v : ν)
  /-- Nearest ancestor of `v` (including `v`) colored `c`. -/
  | nca (v : ν) (c : σ)
  /-- Nearest strict ancestor of `v` (excluding `v`) colored `c`. -/
  | strictNca (v : ν) (c : σ)

/-- Result type for `SemiDynamicNCAOp`. -/
abbrev SemiDynamicNCAOp.Result {ν σ : Type} : SemiDynamicNCAOp ν σ → Type
  | .insertLeaf _ _ _ => Unit
  | .deleteLeaf _ => Unit
  | .nca _ _ => Option ν
  | .strictNca _ _ => Option ν

/-- Validity predicate for `SemiDynamicNCAOp`. -/
@[expose] def semiDynamicNCAValid {ν σ : Type} (T : ColoredTree ν σ) :
    SemiDynamicNCAOp ν σ → Prop
  | .insertLeaf u new _ => u ∈ T.nodes ∧ new ∉ T.nodes
  | .deleteLeaf v => T.IsLeaf v
  | .nca v _ => v ∈ T.nodes
  | .strictNca v _ => v ∈ T.nodes

/-- Pure transition function for `SemiDynamicNCAOp`. -/
@[expose] def semiDynamicNCAStepFn {ν σ : Type} [DecidableEq ν] [DecidableEq σ]
    (T : ColoredTree ν σ) : (o : SemiDynamicNCAOp ν σ) → ColoredTree ν σ × o.Result
  | .insertLeaf u new c =>
    if h : u ∈ T.nodes ∧ new ∉ T.nodes then (T.insertLeaf u new c h.1 h.2, ()) else (T, ())
  | .deleteLeaf v =>
    if h : T.IsLeaf v then (T.deleteLeaf v h, ()) else (T, ())
  | .nca v c => (T, T.inclusiveNCA v c)
  | .strictNca v c => (T, T.strictNCA v c)

/-- Transition equation of `semiDynamicNCAStepFn` on `.insertLeaf`. -/
@[simp] theorem semiDynamicNCAStepFn_insertLeaf {ν σ : Type} [DecidableEq ν] [DecidableEq σ]
    (T : ColoredTree ν σ) (u new : ν) (c : σ) :
    semiDynamicNCAStepFn T (.insertLeaf u new c) =
      if h : u ∈ T.nodes ∧ new ∉ T.nodes then (T.insertLeaf u new c h.1 h.2, ()) else (T, ()) :=
  rfl

/-- Transition equation of `semiDynamicNCAStepFn` on `.deleteLeaf`. -/
@[simp] theorem semiDynamicNCAStepFn_deleteLeaf {ν σ : Type} [DecidableEq ν] [DecidableEq σ]
    (T : ColoredTree ν σ) (v : ν) :
    semiDynamicNCAStepFn T (.deleteLeaf v) =
      if h : T.IsLeaf v then (T.deleteLeaf v h, ()) else (T, ()) := rfl

/-- Transition equation of `semiDynamicNCAStepFn` on `.nca`. -/
@[simp] theorem semiDynamicNCAStepFn_nca {ν σ : Type} [DecidableEq ν] [DecidableEq σ]
    (T : ColoredTree ν σ) (v : ν) (c : σ) :
    semiDynamicNCAStepFn T (.nca v c) = (T, T.inclusiveNCA v c) := rfl

/-- Transition equation of `semiDynamicNCAStepFn` on `.strictNca`. -/
@[simp] theorem semiDynamicNCAStepFn_strictNca {ν σ : Type} [DecidableEq ν] [DecidableEq σ]
    (T : ColoredTree ν σ) (v : ν) (c : σ) :
    semiDynamicNCAStepFn T (.strictNca v c) = (T, T.strictNCA v c) := rfl

/-- Abstract `StateTransitionSpec` for the semi-dynamic NCA problem (**Definition 1**). -/
abbrev semiDynamicNCASpec (ν σ : Type) [DecidableEq ν] [DecidableEq σ] :
    StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (semiDynamicNCAStepFn (ν := ν) (σ := σ))
    (semiDynamicNCAValid (ν := ν) (σ := σ))

/-- Incremental operations for the semi-dynamic NCA problem (`InsertLeaf`, `NCA`, `strictNCA`;
**Definition 1**, `main.tex:1015`). -/
inductive IncrSemiDynamicNCAOp (ν σ : Type)
  /-- Insert fresh leaf `new` as a child of `u` with color `c`. -/
  | insertLeaf (u new : ν) (c : σ)
  /-- Nearest ancestor of `v` (including `v`) colored `c`. -/
  | nca (v : ν) (c : σ)
  /-- Nearest strict ancestor of `v` (excluding `v`) colored `c`. -/
  | strictNca (v : ν) (c : σ)

/-- Embed incremental NCA op into `SemiDynamicNCAOp`. -/
@[expose] def IncrSemiDynamicNCAOp.toFull {ν σ : Type} :
    IncrSemiDynamicNCAOp ν σ → SemiDynamicNCAOp ν σ
  | .insertLeaf u new c => .insertLeaf u new c
  | .nca v c => .nca v c
  | .strictNca v c => .strictNca v c

/-- Embedding of `.insertLeaf` into `SemiDynamicNCAOp`. -/
@[simp] theorem IncrSemiDynamicNCAOp.toFull_insertLeaf {ν σ : Type} (u new : ν) (c : σ) :
    (IncrSemiDynamicNCAOp.insertLeaf u new c).toFull = .insertLeaf u new c := rfl

/-- Embedding of `.nca` into `SemiDynamicNCAOp`. -/
@[simp] theorem IncrSemiDynamicNCAOp.toFull_nca {ν σ : Type} (v : ν) (c : σ) :
    (IncrSemiDynamicNCAOp.nca v c).toFull = .nca v c := rfl

/-- Embedding of `.strictNca` into `SemiDynamicNCAOp`. -/
@[simp] theorem IncrSemiDynamicNCAOp.toFull_strictNca {ν σ : Type} (v : ν) (c : σ) :
    (IncrSemiDynamicNCAOp.strictNca v c).toFull = .strictNca v c := rfl

/-- Result type for `IncrSemiDynamicNCAOp`. -/
abbrev IncrSemiDynamicNCAOp.Result {ν σ : Type} (o : IncrSemiDynamicNCAOp ν σ) : Type :=
  o.toFull.Result

/-- Abstract `StateTransitionSpec` for the incremental semi-dynamic NCA problem. -/
abbrev incrSemiDynamicNCASpec (ν σ : Type) [DecidableEq ν] [DecidableEq σ] :
    StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn
    (fun T (o : IncrSemiDynamicNCAOp ν σ) ↦ semiDynamicNCAStepFn T o.toFull)
    (fun T (o : IncrSemiDynamicNCAOp ν σ) ↦ semiDynamicNCAValid T o.toFull)

end Definition1

section EulerTourNCA

variable {ν σ : Type}

/-- An Euler-tour token: `(v, false)` is the preorder (entry) visit and `(v, true)` is the
postorder (exit) visit (`main.tex:1020-1029`). -/
abbrev EulerTok (ν : Type) : Type := ν × Bool

/-- Euler-tour nesting invariant relating a rooted tree `T` to a token list `L` of length
`2 * T.nodes.card`. -/
structure EulerTourRep (T : ColoredTree ν σ) (L : List (EulerTok ν)) : Prop where
  /-- All Euler-tour tokens are distinct. -/
  nodup : L.Nodup
  /-- `L` contains `(v, false)` and `(v, true)` iff `v ∈ T.nodes`. -/
  mem_iff : ∀ v b, (v, b) ∈ L ↔ v ∈ T.nodes
  /-- Preorder visit precedes postorder visit for every active node. -/
  entry_lt_exit : ∀ v ∈ T.nodes, BeforeIn L (v, false) (v, true)
  /-- Parent interval strictly encloses child interval. -/
  parent_encloses : ∀ v ∈ T.nodes, ∀ p, T.parent v = some p →
    BeforeIn L (p, false) (v, false) ∧ BeforeIn L (v, true) (p, true)
  /-- Nesting: if `v`'s entry lies strictly inside `u`'s interval, then `u` is a strict ancestor of
  `v`. -/
  nesting : ∀ u ∈ T.nodes, ∀ v ∈ T.nodes,
    BeforeIn L (u, false) (v, false) → BeforeIn L (v, false) (u, true) →
    u ∈ T.strictAncList v

/-- Length of an Euler tour equals `2 * T.nodes.card`. -/
theorem EulerTourRep.length_eq {T : ColoredTree ν σ} {L : List (EulerTok ν)}
    (he : EulerTourRep T L) : L.length = 2 * T.nodes.card := by
  classical
  have h1 : L.toFinset = T.nodes ×ˢ ({false, true} : Finset Bool) := by
    ext ⟨v, b⟩
    simp only [List.mem_toFinset, he.mem_iff, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton]
    cases b <;> simp
  rw [← List.toFinset_card_of_nodup he.nodup, h1, Finset.card_product]
  have h2 : ({false, true} : Finset Bool).card = 2 := by decide
  rw [h2]; omega

/-- Every strict ancestor's interval strictly encloses its descendant's interval. -/
theorem EulerTourRep.anc_encloses {T : ColoredTree ν σ} {L : List (EulerTok ν)}
    (he : EulerTourRep T L) :
    ∀ n v, T.depth v = n → v ∈ T.nodes → ∀ a ∈ T.strictAncList v,
      BeforeIn L (a, false) (v, false) ∧ BeforeIn L (v, true) (a, true) := by
  intro n
  induction n with
  | zero =>
    intro v hdv hv a ha
    have hvr : v = T.root := by
      by_contra hne
      obtain ⟨p, _, hvp⟩ := T.parent_mem v hv hne
      have := T.depth_parent v hv p hvp; omega
    subst hvr
    simp [ColoredTree.strictAncList, T.ancList_root] at ha
  | succ n ih =>
    intro v hdv hv a ha
    have hvr : v ≠ T.root := fun h ↦ by subst h; rw [T.depth_root] at hdv; omega
    obtain ⟨p, hp, hvp⟩ := T.parent_mem v hv hvr
    have hdp : T.depth p = n := by have := T.depth_parent v hv p hvp; omega
    rw [T.strictAncList_of_parent hv hvp, T.ancList_eq_cons p] at ha
    have hpe := he.parent_encloses v hv p hvp
    rcases List.mem_cons.mp ha with rfl | hap
    · exact hpe
    · have hae := ih p hdp hp a hap
      exact ⟨hae.1.trans he.nodup hpe.1, hpe.2.trans he.nodup hae.2⟩

/-- Helper: characterizing `List.find?` on a list of strict ancestors via `T.depth`. -/
private theorem strictNCA_eq_some_iff_max_depth [DecidableEq σ] {T : ColoredTree ν σ} {v a : ν}
    (hv : v ∈ T.nodes) (c : σ) :
    T.strictNCA v c = some a ↔
      a ∈ T.strictAncList v ∧ T.color a = some c ∧
        ∀ x ∈ T.strictAncList v, T.color x = some c → T.depth x ≤ T.depth a := by
  unfold ColoredTree.strictNCA
  have hpw : (T.strictAncList v).Pairwise fun x y ↦ T.depth y < T.depth x := by
    have h := T.strictAncList_pairwise_depth hv
    rw [T.ancList_eq_cons v, List.pairwise_cons] at h
    exact h.2
  generalize T.strictAncList v = L at hpw ⊢
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.find?_cons]
    by_cases hhd : T.color hd = some c
    · simp only [decide_eq_true hhd]
      constructor
      · intro heq
        have rfl_a : hd = a := Option.some.inj heq
        subst rfl_a
        refine ⟨List.mem_cons_self, hhd, fun x hx _ ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact le_refl _
        · exact le_of_lt (hpw.1 x hxtl)
      · rintro ⟨ha, _, hmax⟩
        rcases List.mem_cons.mp ha with rfl | hatl
        · rfl
        · have h1 := hmax hd List.mem_cons_self hhd
          have h2 := hpw.1 a hatl
          omega
    · simp only [decide_eq_false hhd]
      refine (ih hpw.2).trans ⟨?_, ?_⟩
      · rintro ⟨ha, hac, hmax⟩
        refine ⟨List.mem_cons_of_mem _ ha, hac, fun x hx hxc ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact absurd hxc hhd
        · exact hmax x hxtl hxc
      · rintro ⟨ha, hac, hmax⟩
        rcases List.mem_cons.mp ha with rfl | hatl
        · exact absurd hac hhd
        · exact ⟨hatl, hac, fun x hx hxc ↦ hmax x (List.mem_cons_of_mem _ hx) hxc⟩

/-- **Gawrychowski–Landau–Mozes–Weimann Euler-Tour NCA Theorem** (`main.tex:1025-1029`):
when every Euler-tour token `(x, b)` carries color `c` iff `T.color x = some c`, querying
`listPred L colors (v, false) c` yields:
- `none` → `T.strictNCA v c = none`,
- `some (y, false)` → `T.strictNCA v c = some y`,
- `some (y, true)` → `T.strictNCA v c = T.strictNCA y c` (and `T.color y = some c`). -/
theorem eulerTour_pred_nca [DecidableEq ν] [DecidableEq σ]
    {T : ColoredTree ν σ} {L : List (EulerTok ν)}
    (he : EulerTourRep T L) {colors : EulerTok ν → Finset σ}
    (hcol : ∀ x b c, x ∈ T.nodes → (c ∈ colors (x, b) ↔ T.color x = some c))
    {v : ν} (hv : v ∈ T.nodes) (c : σ) :
    match listPred L colors (v, false) c with
    | none => T.strictNCA v c = none
    | some (y, false) => T.strictNCA v c = some y
    | some (y, true) => y ∈ T.nodes ∧ T.color y = some c ∧ T.strictNCA v c = T.strictNCA y c := by
  have hvL : (v, false) ∈ L := (he.mem_iff v false).mpr hv
  cases hp : listPred L colors (v, false) c with
  | none =>
    dsimp only
    have hnone := (listPred_eq_none_iff_beforeIn he.nodup hvL colors c).mp hp
    unfold ColoredTree.strictNCA
    rw [List.find?_eq_none]
    intro a ha
    have haT : a ∈ T.nodes :=
      T.mem_nodes_of_mem_ancList hv (by rw [T.ancList_eq_cons v]; exact List.mem_cons_of_mem _ ha)
    have haL : (a, false) ∈ L := (he.mem_iff a false).mpr haT
    have hbef : BeforeIn L (a, false) (v, false) :=
      (he.anc_encloses (T.depth v) v rfl hv a ha).1
    have hnc : c ∉ colors (a, false) := hnone (a, false) haL hbef
    rw [hcol a false c haT] at hnc
    simp [hnc]
  | some tok =>
    obtain ⟨y, b⟩ := tok
    obtain ⟨hyL, hbef_y, hyc, hmax_y⟩ :=
      (listPred_eq_some_iff_beforeIn he.nodup hvL colors c (y, b)).mp hp
    have hyT : y ∈ T.nodes := (he.mem_iff y b).mp hyL
    have hycol : T.color y = some c := (hcol y b c hyT).mp hyc
    cases b with
    | false =>
      dsimp only
      have hv_lt_yexit : BeforeIn L (v, false) (y, true) := by
        have hy_exit_L : (y, true) ∈ L := (he.mem_iff y true).mpr hyT
        rcases beforeIn_trichotomy hvL hy_exit_L with hlt | heq | hgt
        · exact hlt
        · cases heq
        · have hy_exit_c : c ∈ colors (y, true) := (hcol y true c hyT).mpr hycol
          rcases hmax_y (y, true) hy_exit_L hgt hy_exit_c with heq | hbef'
          · cases heq
          · exact absurd hbef' (fun h ↦ BeforeIn.asymm he.nodup (he.entry_lt_exit y hyT) h)
      have hy_anc : y ∈ T.strictAncList v := he.nesting y hyT v hv hbef_y hv_lt_yexit
      rw [strictNCA_eq_some_iff_max_depth hv c]
      refine ⟨hy_anc, hycol, fun a ha hac ↦ ?_⟩
      by_contra hgt
      push Not at hgt
      have haT : a ∈ T.nodes :=
        T.mem_nodes_of_mem_ancList hv (by rw [T.ancList_eq_cons v]; exact List.mem_cons_of_mem _ ha)
      obtain ⟨pre, hpre, hpre_gt⟩ := T.ancList_suffix_of_mem (T.depth v) v rfl hv a
        (by rw [T.ancList_eq_cons v]; exact List.mem_cons_of_mem _ ha)
      have hy_in_a : y ∈ T.ancList a := by
        have hy_in_v : y ∈ T.ancList v := by
          rw [T.ancList_eq_cons v]; exact List.mem_cons_of_mem _ hy_anc
        rw [hpre, List.mem_append] at hy_in_v
        rcases hy_in_v with hy_pre | hy_a
        · have := hpre_gt y hy_pre; omega
        · exact hy_a
      have hy_strict_a : y ∈ T.strictAncList a := by
        rw [T.ancList_eq_cons a, List.mem_cons] at hy_in_a
        exact hy_in_a.resolve_left (fun h ↦ by subst h; omega)
      have hya_bef : BeforeIn L (y, false) (a, false) :=
        (he.anc_encloses (T.depth a) a rfl haT y hy_strict_a).1
      have hav_bef : BeforeIn L (a, false) (v, false) :=
        (he.anc_encloses (T.depth v) v rfl hv a ha).1
      have ha_c : c ∈ colors (a, false) := (hcol a false c haT).mpr hac
      rcases hmax_y (a, false) ((he.mem_iff a false).mpr haT) hav_bef ha_c with heq | hbef'
      · cases heq; omega
      · exact BeforeIn.asymm he.nodup hya_bef hbef'
    | true =>
      dsimp only
      refine ⟨hyT, hycol, ?_⟩
      have hv_ent_exit : BeforeIn L (v, false) (v, true) := he.entry_lt_exit v hv
      have hsame_col : ∀ a, (a ∈ T.strictAncList v ∧ T.color a = some c) ↔
          (a ∈ T.strictAncList y ∧ T.color a = some c) := by
        intro a
        constructor
        · rintro ⟨hav, hac⟩
          have haT : a ∈ T.nodes :=
            T.mem_nodes_of_mem_ancList hv
              (by rw [T.ancList_eq_cons v]; exact List.mem_cons_of_mem _ hav)
          have ha_enc := he.anc_encloses (T.depth v) v rfl hv a hav
          have hyt_lt_at : BeforeIn L (y, true) (a, true) :=
            (hbef_y.trans he.nodup hv_ent_exit).trans he.nodup ha_enc.2
          have ha_c : c ∈ colors (a, false) := (hcol a false c haT).mpr hac
          have ha_lt_yexit : BeforeIn L (a, false) (y, true) := by
            rcases hmax_y (a, false) ((he.mem_iff a false).mpr haT) ha_enc.1 ha_c with heq | h'
            · cases heq
            · exact h'
          have ha_lt_yentry : BeforeIn L (a, false) (y, false) := by
            rcases beforeIn_trichotomy ((he.mem_iff a false).mpr haT)
                ((he.mem_iff y false).mpr hyT) with hlt | heq | hgt
            · exact hlt
            · cases heq
              exact absurd hyt_lt_at (BeforeIn.irrefl he.nodup)
            · have hy_anc_a : y ∈ T.strictAncList a := he.nesting y hyT a haT hgt ha_lt_yexit
              have hay_exit := (he.anc_encloses (T.depth a) a rfl haT y hy_anc_a).2
              exact absurd (hyt_lt_at.trans he.nodup hay_exit) (BeforeIn.irrefl he.nodup)
          have hy_lt_aexit : BeforeIn L (y, false) (a, true) :=
            (he.entry_lt_exit y hyT).trans he.nodup hyt_lt_at
          exact ⟨he.nesting a haT y hyT ha_lt_yentry hy_lt_aexit, hac⟩
        · rintro ⟨hay, hac⟩
          have haT : a ∈ T.nodes :=
            T.mem_nodes_of_mem_ancList hyT
              (by rw [T.ancList_eq_cons y]; exact List.mem_cons_of_mem _ hay)
          have ha_enc := he.anc_encloses (T.depth y) y rfl hyT a hay
          have ha_lt_v : BeforeIn L (a, false) (v, false) :=
            (ha_enc.1.trans he.nodup (he.entry_lt_exit y hyT)).trans he.nodup hbef_y
          have hv_lt_aexit : BeforeIn L (v, false) (a, true) := by
            rcases beforeIn_trichotomy hvL ((he.mem_iff a true).mpr haT) with hlt | heq | hgt
            · exact hlt
            · cases heq
            · have ha_exit_c : c ∈ colors (a, true) := (hcol a true c haT).mpr hac
              rcases hmax_y (a, true) ((he.mem_iff a true).mpr haT) hgt ha_exit_c with heq | h'
              · cases heq
                exact absurd ha_enc.2 (BeforeIn.irrefl he.nodup)
              · exact absurd h' (fun h ↦ BeforeIn.asymm he.nodup ha_enc.2 h)
          exact ⟨he.nesting a haT v hv ha_lt_v hv_lt_aexit, hac⟩
      cases hny : T.strictNCA y c with
      | none =>
        unfold ColoredTree.strictNCA at hny ⊢
        rw [List.find?_eq_none] at hny ⊢
        intro a ha
        simp only [decide_eq_true_eq]
        intro hac
        have hay := (hsame_col a).mp ⟨ha, hac⟩
        have := hny a hay.1
        simp [hay.2] at this
      | some a =>
        rw [strictNCA_eq_some_iff_max_depth hyT c] at hny
        rw [strictNCA_eq_some_iff_max_depth hv c]
        refine ⟨((hsame_col a).mpr ⟨hny.1, hny.2.1⟩).1, hny.2.1, fun x hx hxc ↦ ?_⟩
        exact hny.2.2 x ((hsame_col x).mp ⟨hx, hxc⟩).1 hxc

/-- Updating an Euler tour on `insertLeaf u new c` by inserting `(new, false)` after `(u, false)`
and `(new, true)` after `(new, false)` preserves `EulerTourRep`. -/
theorem eulerTourRep_insertLeaf [DecidableEq ν] {T : ColoredTree ν σ} {L : List (EulerTok ν)}
    (he : EulerTourRep T L) {u new : ν} (c : σ) (hu : u ∈ T.nodes) (hfresh : new ∉ T.nodes) :
    let L₁ := insertAfterList (some (u, false)) (new, false) L
    let L₂ := insertAfterList (some (new, false)) (new, true) L₁
    EulerTourRep (T.insertLeaf u new c hu hfresh) L₂ := by
  intro L₁ L₂
  have huL : (u, false) ∈ L := (he.mem_iff u false).mpr hu
  have hnfL : (new, false) ∉ L := fun h ↦ hfresh ((he.mem_iff new false).mp h)
  have hntL : (new, true) ∉ L := fun h ↦ hfresh ((he.mem_iff new true).mp h)
  have hnd₁ : L₁.Nodup := nodup_insertAfterList he.nodup hnfL
  have hprev₀ : ∀ p, some (u, false) = some p → p ∈ L := fun _ h ↦ Option.some.inj h ▸ huL
  have hnfL₁ : (new, false) ∈ L₁ := (mem_insertAfterList_iff hprev₀).mpr (Or.inl rfl)
  have hprev₁ : ∀ p, some (new, false) = some p → p ∈ L₁ := fun _ h ↦ Option.some.inj h ▸ hnfL₁
  have hntL₁ : (new, true) ∉ L₁ := by
    rw [mem_insertAfterList_iff hprev₀]
    rintro (h | h)
    · cases h
    · exact hntL h
  have hnd₂ : L₂.Nodup := nodup_insertAfterList hnd₁ hntL₁
  have hsub₁ : L.Sublist L₁ := sublist_insertAfterList _ _ _
  have hsub₂ : L₁.Sublist L₂ := sublist_insertAfterList _ _ _
  have hsub : L.Sublist L₂ := hsub₁.trans hsub₂
  have hmem : ∀ v b, (v, b) ∈ L₂ ↔ v ∈ (T.insertLeaf u new c hu hfresh).nodes := by
    intro v b
    dsimp only [L₂, L₁]
    rw [mem_insertAfterList_iff hprev₁, mem_insertAfterList_iff hprev₀, he.mem_iff]
    simp only [ColoredTree.insertLeaf, Finset.mem_insert]
    cases b <;> constructor
    · rintro (h | h | hv)
      · cases h
      · cases h; exact Or.inl rfl
      · exact Or.inr hv
    · rintro (rfl | hv)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hv)
    · rintro (h | h | hv)
      · cases h; exact Or.inl rfl
      · cases h
      · exact Or.inr hv
    · rintro (rfl | hv)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hv)
  have hbef_new_f_new_t : BeforeIn L₂ (new, false) (new, true) :=
    (beforeIn_insertAfterList_left hnd₁ hnfL₁ hntL₁ hnfL₁).mpr (Or.inl rfl)
  have hbef_u_new_f : BeforeIn L₂ (u, false) (new, false) :=
    ((beforeIn_insertAfterList_left he.nodup huL hnfL huL).mpr (Or.inl rfl)).of_sublist hsub₂
  have hbef_new_t_u_t : BeforeIn L₂ (new, true) (u, true) := by
    have h1 : BeforeIn L₁ (new, false) (u, true) :=
      (beforeIn_insertAfterList_right he.nodup huL hnfL ((he.mem_iff u true).mpr hu)).mpr
        (he.entry_lt_exit u hu)
    exact (beforeIn_insertAfterList_right hnd₁ hnfL₁ hntL₁
      (hsub₁.subset ((he.mem_iff u true).mpr hu))).mpr h1
  refine ⟨hnd₂, hmem, ?_, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with hveq | hvT
    · subst v; exact hbef_new_f_new_t
    · exact (he.entry_lt_exit v hvT).of_sublist hsub
  · intro v hv p hvp
    rcases Finset.mem_insert.mp hv with hveq | hvT
    · subst v
      simp only [ColoredTree.insertLeaf, Function.update_self, Option.some.injEq] at hvp
      subst hvp
      exact ⟨hbef_u_new_f, hbef_new_t_u_t⟩
    · have hvn : v ≠ new := fun h ↦ hfresh (h ▸ hvT)
      simp only [ColoredTree.insertLeaf, Function.update_of_ne hvn] at hvp
      have hpe := he.parent_encloses v hvT p hvp
      exact ⟨hpe.1.of_sublist hsub, hpe.2.of_sublist hsub⟩
  · intro a ha b hb h1 h2
    rcases Finset.mem_insert.mp ha with haeq | haT
    · subst a
      rcases Finset.mem_insert.mp hb with hbeq | hbT
      · subst b; exact absurd h1 (BeforeIn.irrefl hnd₂)
      · have hbL₁ : (b, false) ∈ L₁ := hsub₁.subset ((he.mem_iff b false).mpr hbT)
        have h1' : BeforeIn L₁ (new, false) (b, false) :=
          (beforeIn_iff_of_sublist hsub₂ hnd₂ hnfL₁ hbL₁).mpr h1
        rcases (beforeIn_insertAfterList_left hnd₁ hnfL₁ hntL₁ hbL₁).mp h2 with heq | h2'
        · cases heq; exact absurd hbT hfresh
        · exact absurd h1' (fun h ↦ BeforeIn.asymm hnd₁ h h2')
    · rcases Finset.mem_insert.mp hb with hbeq | hbT
      · subst b
        have haL : (a, false) ∈ L := (he.mem_iff a false).mpr haT
        have hatL : (a, true) ∈ L := (he.mem_iff a true).mpr haT
        have h1' : BeforeIn L₁ (a, false) (new, false) :=
          (beforeIn_iff_of_sublist hsub₂ hnd₂ (hsub₁.subset haL) hnfL₁).mpr h1
        have h2' : BeforeIn L₁ (new, false) (a, true) :=
          (beforeIn_iff_of_sublist hsub₂ hnd₂ hnfL₁ (hsub₁.subset hatL)).mpr h2
        have h1_u := (beforeIn_insertAfterList_left he.nodup huL hnfL haL).mp h1'
        have h2_u := (beforeIn_insertAfterList_right he.nodup huL hnfL hatL).mp h2'
        have hpar : (T.insertLeaf u new c hu hfresh).parent new = some u := by
          simp [ColoredTree.insertLeaf]
        rw [ColoredTree.strictAncList_of_parent (Finset.mem_insert_self _ _) hpar,
          T.ancList_insertLeaf_old (c := c) hu hfresh (T.depth u) u rfl hu, T.ancList_eq_cons u,
          List.mem_cons]
        rcases h1_u with heq | hbef_au
        · cases heq; exact Or.inl rfl
        · exact Or.inr (he.nesting a haT u hu hbef_au h2_u)
      · have h1' := (beforeIn_iff_of_sublist hsub hnd₂
          ((he.mem_iff a false).mpr haT) ((he.mem_iff b false).mpr hbT)).mpr h1
        have h2' := (beforeIn_iff_of_sublist hsub hnd₂
          ((he.mem_iff b false).mpr hbT) ((he.mem_iff a true).mpr haT)).mpr h2
        unfold ColoredTree.strictAncList
        rw [T.ancList_insertLeaf_old (c := c) hu hfresh (T.depth b) b rfl hbT]
        exact he.nesting a haT b hbT h1' h2'

/-- Updating an Euler tour on `deleteLeaf v` by erasing `(v, false)` and `(v, true)` preserves
`EulerTourRep`. -/
theorem eulerTourRep_deleteLeaf [DecidableEq ν] {T : ColoredTree ν σ} {L : List (EulerTok ν)}
    (he : EulerTourRep T L) {v : ν} (hleaf : T.IsLeaf v) :
    EulerTourRep (T.deleteLeaf v hleaf) ((L.erase (v, false)).erase (v, true)) := by
  set L' := (L.erase (v, false)).erase (v, true)
  have hsub : L'.Sublist L := List.erase_sublist.trans List.erase_sublist
  have hnd' : L'.Nodup := (he.nodup.erase _).erase _
  have hmem : ∀ x b, (x, b) ∈ L' ↔ x ∈ (T.deleteLeaf v hleaf).nodes := by
    intro x b
    simp only [L', ColoredTree.deleteLeaf, Finset.mem_erase]
    by_cases hxv : x = v
    · subst hxv
      cases b
      · constructor
        · intro hx
          exact absurd (List.mem_of_mem_erase hx) (List.Nodup.not_mem_erase he.nodup)
        · rintro ⟨h, _⟩; exact absurd rfl h
      · constructor
        · intro hx
          exact absurd hx (List.Nodup.not_mem_erase (he.nodup.erase _))
        · rintro ⟨h, _⟩; exact absurd rfl h
    · have h1 : (x, b) ≠ (v, true) := fun h ↦ hxv (Prod.mk.inj h).1
      have h2 : (x, b) ≠ (v, false) := fun h ↦ hxv (Prod.mk.inj h).1
      rw [List.mem_erase_of_ne h1, List.mem_erase_of_ne h2, he.mem_iff]
      exact ⟨fun hx ↦ ⟨hxv, hx⟩, fun h ↦ h.2⟩
  refine ⟨hnd', hmem, ?_, ?_, ?_⟩
  · intro x hx
    exact (beforeIn_iff_of_sublist hsub he.nodup ((hmem x false).mpr hx) ((hmem x true).mpr hx)).mpr
      (he.entry_lt_exit x (Finset.mem_of_mem_erase hx))
  · intro x hx p hxp
    dsimp only [ColoredTree.deleteLeaf] at hxp
    have hxT : x ∈ T.nodes := Finset.mem_of_mem_erase hx
    have hpe := he.parent_encloses x hxT p hxp
    have hpT : p ∈ (T.deleteLeaf v hleaf).nodes := by
      have hpv : p ≠ v := fun h ↦ hleaf.2.2 x hxT (h ▸ hxp)
      have hxr : x ≠ T.root := fun h ↦ by subst h; rw [T.parent_root] at hxp; cases hxp
      obtain ⟨p', hp', hxp'⟩ := T.parent_mem x hxT hxr
      rw [hxp] at hxp'; cases hxp'
      exact Finset.mem_erase.mpr ⟨hpv, hp'⟩
    exact ⟨(beforeIn_iff_of_sublist hsub he.nodup ((hmem p false).mpr hpT)
        ((hmem x false).mpr hx)).mpr hpe.1,
      (beforeIn_iff_of_sublist hsub he.nodup ((hmem x true).mpr hx)
        ((hmem p true).mpr hpT)).mpr hpe.2⟩
  · intro a ha b hb h1 h2
    exact he.nesting a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
      (h1.of_sublist hsub) (h2.of_sublist hsub)

end EulerTourNCA

end Papers.arxiv_2601_16485
