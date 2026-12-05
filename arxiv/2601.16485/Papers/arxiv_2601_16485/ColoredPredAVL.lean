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

public import CslibFrontier.DataStructure.AVLTree.Impl
public import CslibFrontier.DataStructure.StateTransition.Resource
public import Mathlib.Algebra.Order.Field.Rat
public import Papers.arxiv_2601_16485.ColoredPredSpec
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# AVL Realization of Lemma 5(3) for Colored Predecessor (Section 2.3)

This module unconditionally proves **Lemma 5(3)** (`lem:colored_pred`, `main.tex:617-625`) on top
of `CslibFrontier.DataStructure.AVLTree`:

- **Concrete state and step function** (`AVLColoredPredState`, `avlColoredPredStep`,
  `AVLColoredPredRep`): for any general ordered alphabet `[LinearOrder σ]`, a dense `ℚ`-keyed
  order-maintenance map coupled with a master `AVLTree ℚ`, an outer color `AVLTree σ`, and
  per-color forward/negated `AVLTree ℚ`s.
- **Exact linear space** (`AVLColoredPredRep.totalNodes_le`): total AVL tree nodes `≤ 3 * m`.
- **Lemma 5(3) time bounds** (`avlColoredPredImpl`, `lemma5_part3_coloredPred_bound`,
  `avlIncrColoredPredImpl`, `lemma5_part3_incr_bound`): `O(log m)` AVL node visits per operation
  (`≤ 8 * Nat.log 2 (m + 1)` on all incremental ops and `uncolor`, and
  `≤ (1 + |C(e)|) * 8 * Nat.log 2 (m + 1)` on `delete e`).
- **Non-vacuity witness** (`lemma5_part3_nonvacuity_witness`).
-/

public section

namespace Papers.arxiv_2601_16485

open Cslib.DataStructure Cslib.DataStructure.OrderedSet

section Lemma5Part3AVL

variable {ι σ : Type} [DecidableEq ι] [LinearOrder σ]

/-- Under `AVLTree.Ordered`, `t.numNodes = (AVLTree.elements t).card`. -/
theorem avlTree_numNodes_eq_card {α : Type*} [LinearOrder α] {t : AVLTree α}
    (ho : t.Ordered) : t.numNodes = (AVLTree.elements t).card := by
  induction t with
  | nil => simp [AVLTree.numNodes, AVLTree.elements, SearchTree.elements]
  | node a h l r ihl ihr =>
    obtain ⟨hol, hor, hla, har⟩ := ho
    rw [AVLTree.numNodes_node, ihl hol, ihr hor]
    have hel : AVLTree.elements (.node a h l r) =
        insert a (AVLTree.elements l ∪ AVLTree.elements r) := by
      ext x
      simp only [AVLTree.mem_elements_node, Finset.mem_insert, Finset.mem_union]
    rw [hel]
    have ha_not : a ∉ AVLTree.elements l ∪ AVLTree.elements r := by
      rw [Finset.mem_union, not_or]
      exact ⟨fun h1 ↦ lt_irrefl a (hla a h1), fun h2 ↦ lt_irrefl a (har a h2)⟩
    have hdisj : Disjoint (AVLTree.elements l) (AVLTree.elements r) := by
      rw [Finset.disjoint_left]
      intro x hxl hxr
      exact lt_irrefl a (lt_trans (har x hxr) (hla x hxl))
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_union_of_disjoint hdisj]
    omega

/-- Concrete state for **Lemma 5(3)** (`main.tex:613-625`):
a master `AVLTree ℚ` maintaining dense rational list positions, an outer `AVLTree σ` indexing
active colors, and per-color forward (`pos e`) and negated (`- pos e`) `AVLTree ℚ`s for `O(log m)`
successor and predecessor queries using `Cslib.DataStructure.AVLTree`. -/
structure AVLColoredPredState (ι σ : Type) where
  /-- Master AVL tree of rational positions of all elements in `L`. -/
  master : AVLTree ℚ
  /-- Outer balanced BST locating all currently active colors (`main.tex:614`). -/
  activeColors : AVLTree σ
  /-- Per-color AVL tree storing `pos e` for `e` with `c ∈ C(e)` (answers `Succ`). -/
  fwd : σ → AVLTree ℚ
  /-- Per-color AVL tree storing `- pos e` for `e` with `c ∈ C(e)` (answers `Pred`). -/
  rev : σ → AVLTree ℚ
  /-- Strictly order-preserving rational position of each active element. -/
  pos : ι → ℚ
  /-- Inverse map recovering `e` from `pos e` in `O(1)`. -/
  byPos : ℚ → Option ι
  /-- Deduped list of colors currently attached to each element. -/
  elemColors : ι → List σ

/-- Initial empty concrete state. -/
@[expose] def AVLColoredPredState.empty : AVLColoredPredState ι σ where
  master := .nil
  activeColors := .nil
  fwd := fun _ ↦ .nil
  rev := fun _ ↦ .nil
  pos := fun _ ↦ 0
  byPos := fun _ ↦ none
  elemColors := fun _ ↦ []

/-- Total number of AVL tree nodes stored across `master`, `activeColors`, and all active
per-color forward/reverse trees (`O(m)` space). -/
@[expose] def AVLColoredPredState.totalNodes (st : AVLColoredPredState ι σ) : ℕ :=
  st.master.numNodes + st.activeColors.numNodes +
    (AVLTree.elements st.activeColors).sum fun c ↦ (st.fwd c).numNodes + (st.rev c).numNodes

/-- Remove a single color `c` from element `e` at position `q = st.pos e`, returning the updated
`(activeColors, fwd, rev)` and node-visit cost. -/
@[expose] def avlUncolorOne (st : AVLColoredPredState ι σ) (q : ℚ) (c : σ) :
    AVLTree σ × (σ → AVLTree ℚ) × (σ → AVLTree ℚ) × ℕ :=
  let v0 := AVLTree.searchVisits c st.activeColors
  let f' := AVLTree.erase q (st.fwd c)
  let r' := AVLTree.erase (-q) (st.rev c)
  let v1 := AVLTree.eraseVisits q (st.fwd c) + AVLTree.eraseVisits (-q) (st.rev c)
  let (ac', v2) :=
    match f' with
    | .nil => (AVLTree.erase c st.activeColors, AVLTree.eraseVisits c st.activeColors)
    | .node _ _ _ _ => (st.activeColors, 0)
  (ac', Function.update st.fwd c f', Function.update st.rev c r', v0 + v1 + v2)

/-- Remove a list of colors from element `e` at position `q`, accumulating exact AVL node visits. -/
@[expose] def avlUncolorList (st : AVLColoredPredState ι σ) (q : ℚ) :
    List σ → AVLTree σ × (σ → AVLTree ℚ) × (σ → AVLTree ℚ) × ℕ
  | [] => (st.activeColors, st.fwd, st.rev, 0)
  | c :: cs =>
    let (ac1, f1, r1, v1) := avlUncolorOne st q c
    let st1 : AVLColoredPredState ι σ := { st with activeColors := ac1, fwd := f1, rev := r1 }
    let (ac2, f2, r2, v2) := avlUncolorList st1 q cs
    (ac2, f2, r2, v1 + v2)

/-- Concrete step function for Lemma 5(3) over any `[LinearOrder σ]`, returning the next state,
answer, and exact AVL internal-node visit count. -/
@[expose] def avlColoredPredStep (st : AVLColoredPredState ι σ) :
    (o : ColoredPredOp ι σ) → StepResult (AVLColoredPredState ι σ) ℕ o.Result
  | .insertAfter prev new =>
    let (q, v_loc) :=
      match prev with
      | none =>
        match AVLTree.minimum st.master with
        | none => ((0 : ℚ), AVLTree.minimumVisits st.master)
        | some q₀ => (q₀ - 1, AVLTree.minimumVisits st.master)
      | some p =>
        let qp := st.pos p
        match AVLTree.successor qp st.master with
        | none => (qp + 1, AVLTree.successorVisits qp st.master)
        | some qn => ((qp + qn) / 2, AVLTree.successorVisits qp st.master)
    let m' := AVLTree.insert q st.master
    let v_ins := AVLTree.searchVisits q st.master
    ⟨{ st with
        master := m'
        pos := Function.update st.pos new q
        byPos := Function.update st.byPos q (some new)
        elemColors := Function.update st.elemColors new [] },
     (), v_loc + v_ins⟩
  | .delete e =>
    let q := st.pos e
    let (ac', f', r', v_col) := avlUncolorList st q (st.elemColors e)
    let m' := AVLTree.erase q st.master
    let v_er := AVLTree.eraseVisits q st.master
    ⟨{ st with
        master := m'
        activeColors := ac'
        fwd := f'
        rev := r'
        byPos := Function.update st.byPos q none
        elemColors := Function.update st.elemColors e [] },
     (), v_col + v_er⟩
  | .color e c =>
    let q := st.pos e
    let v0 := AVLTree.searchVisits c st.activeColors
    let ac' := AVLTree.insert c st.activeColors
    let f' := Function.update st.fwd c (AVLTree.insert q (st.fwd c))
    let r' := Function.update st.rev c (AVLTree.insert (-q) (st.rev c))
    let v1 := AVLTree.searchVisits q (st.fwd c) + AVLTree.searchVisits (-q) (st.rev c)
    let ec' :=
      if c ∈ st.elemColors e then st.elemColors
      else Function.update st.elemColors e (c :: st.elemColors e)
    ⟨{ st with activeColors := ac', fwd := f', rev := r', elemColors := ec' },
     (), v0 + v0 + v1⟩
  | .uncolor e c =>
    let q := st.pos e
    let (ac', f', r', v) := avlUncolorOne st q c
    let ec' := Function.update st.elemColors e ((st.elemColors e).erase c)
    ⟨{ st with activeColors := ac', fwd := f', rev := r', elemColors := ec' }, (), v⟩
  | .pred e c =>
    let q := st.pos e
    let v0 := AVLTree.searchVisits c st.activeColors
    let v1 := AVLTree.successorVisits (-q) (st.rev c)
    let ans := (AVLTree.successor (-q) (st.rev c)).bind fun r ↦ st.byPos (-r)
    ⟨st, ans, v0 + v1⟩
  | .succ e c =>
    let q := st.pos e
    let v0 := AVLTree.searchVisits c st.activeColors
    let v1 := AVLTree.successorVisits q (st.fwd c)
    let ans := (AVLTree.successor q (st.fwd c)).bind st.byPos
    ⟨st, ans, v0 + v1⟩

/-- Representation invariant coupling abstract `s : ColoredListState ι σ` with
`st : AVLColoredPredState ι σ`. -/
structure AVLColoredPredRep (s : ColoredListState ι σ) (st : AVLColoredPredState ι σ) : Prop where
  /-- Master position tree is a valid AVL tree. -/
  master_valid : st.master.Valid
  /-- Active-color index tree is a valid AVL tree. -/
  active_valid : st.activeColors.Valid
  /-- Every per-color forward tree is a valid AVL tree. -/
  fwd_valid : ∀ c, (st.fwd c).Valid
  /-- Every per-color reverse tree is a valid AVL tree. -/
  rev_valid : ∀ c, (st.rev c).Valid
  /-- Rational keys strictly preserve list order. -/
  pos_mono : ∀ i j (hi : i < s.elems.length) (hj : j < s.elems.length),
    i < j → st.pos s.elems[i] < st.pos s.elems[j]
  /-- Master tree stores exactly `{pos e | e ∈ L}`. -/
  master_elems : AVLTree.elements st.master = s.elems.toFinset.image st.pos
  /-- `byPos` is a left inverse to `pos` on active elements. -/
  byPos_pos : ∀ e ∈ s.elems, st.byPos (st.pos e) = some e
  /-- Forward color tree `fwd c` stores `{pos e | e ∈ L, c ∈ C(e)}`. -/
  fwd_elems : ∀ c, AVLTree.elements (st.fwd c) =
    (s.elems.toFinset.filter fun e ↦ c ∈ s.colors e).image st.pos
  /-- Reverse color tree `rev c` stores `{- pos e | e ∈ L, c ∈ C(e)}`. -/
  rev_elems : ∀ c, AVLTree.elements (st.rev c) =
    (s.elems.toFinset.filter fun e ↦ c ∈ s.colors e).image (fun e ↦ - st.pos e)
  /-- Active color tree stores all colors currently appearing on some element of `L`. -/
  active_elems : AVLTree.elements st.activeColors = s.elems.toFinset.biUnion s.colors
  /-- Stored per-element color lists are duplicate-free and match `s.colors`. -/
  elemColors_nodup : ∀ e ∈ s.elems, (st.elemColors e).Nodup
  /-- Stored per-element color lists have finset image equal to `s.colors`. -/
  elemColors_eq : ∀ e ∈ s.elems, (st.elemColors e).toFinset = s.colors e

/-- The empty concrete state represents `ColoredListState.empty`. -/
theorem avlColoredPredRep_empty :
    AVLColoredPredRep (ColoredListState.empty (ι := ι) (σ := σ)) AVLColoredPredState.empty :=
  ⟨AVLTree.valid_nil, AVLTree.valid_nil, fun _ ↦ AVLTree.valid_nil, fun _ ↦ AVLTree.valid_nil,
   fun _ _ hi _ _ ↦ by simp at hi,
   by simp [AVLColoredPredState.empty, AVLTree.elements, SearchTree.elements],
   fun _ h ↦ by simp at h,
   fun _ ↦ by simp [AVLColoredPredState.empty, AVLTree.elements, SearchTree.elements],
   fun _ ↦ by simp [AVLColoredPredState.empty, AVLTree.elements, SearchTree.elements],
   by simp [AVLColoredPredState.empty, AVLTree.elements, SearchTree.elements],
   fun _ h ↦ by simp at h,
   fun _ h ↦ by simp at h⟩

/-- Helper: strict order preservation implies `pos` is injective on `s.elems`. -/
theorem AVLColoredPredRep.pos_injOn {s : ColoredListState ι σ} {st : AVLColoredPredState ι σ}
    (hr : AVLColoredPredRep s st) {e₁ e₂ : ι} (h₁ : e₁ ∈ s.elems) (h₂ : e₂ ∈ s.elems)
    (heq : st.pos e₁ = st.pos e₂) : e₁ = e₂ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (hr.pos_mono i j hi hj hlt))
  · rfl
  · exact absurd heq.symm (ne_of_lt (hr.pos_mono j i hj hi hgt))

/-- Cardinality of every constituent AVL tree is bounded by `s.totalSize`. -/
theorem AVLColoredPredRep.cards_le_totalSize {s : ColoredListState ι σ}
    {st : AVLColoredPredState ι σ} (hr : AVLColoredPredRep s st) :
    (AVLTree.elements st.master).card ≤ s.totalSize ∧
    (AVLTree.elements st.activeColors).card ≤ s.totalSize ∧
    (∀ c, (AVLTree.elements (st.fwd c)).card ≤ s.totalSize) ∧
    (∀ c, (AVLTree.elements (st.rev c)).card ≤ s.totalSize) := by
  have hlen : s.elems.toFinset.card = s.elems.length := List.toFinset_card_of_nodup s.nodup
  have hm : (AVLTree.elements st.master).card ≤ s.elems.length := by
    rw [hr.master_elems]
    exact Finset.card_image_le.trans hlen.le
  have hac : (AVLTree.elements st.activeColors).card ≤
      (s.elems.map fun e ↦ (s.colors e).card).sum := by
    rw [hr.active_elems, ← list_toFinset_sum_eq_map_sum s.nodup]
    exact Finset.card_biUnion_le
  have hfwd : ∀ c, (AVLTree.elements (st.fwd c)).card ≤ s.elems.length := fun c ↦ by
    rw [hr.fwd_elems c]
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hlen.le)
  have hrev : ∀ c, (AVLTree.elements (st.rev c)).card ≤ s.elems.length := fun c ↦ by
    rw [hr.rev_elems c]
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hlen.le)
  rw [ColoredListState.totalSize_eq_add]
  exact ⟨by omega, by omega, fun c ↦ by have := hfwd c; omega, fun c ↦ by have := hrev c; omega⟩

/-- **Exact Linear Space Bound for Lemma 5(3) (`O(m)` space)**:
under `AVLColoredPredRep s st`, the total number of AVL tree nodes across the master tree, the
outer color tree, and all active per-color forward/reverse trees is at most `3 * s.totalSize`. -/
theorem AVLColoredPredRep.totalNodes_le {s : ColoredListState ι σ}
    {st : AVLColoredPredState ι σ} (hr : AVLColoredPredRep s st) :
    st.totalNodes ≤ 3 * s.totalSize := by
  unfold AVLColoredPredState.totalNodes
  rw [avlTree_numNodes_eq_card hr.master_valid.ordered,
    avlTree_numNodes_eq_card hr.active_valid.ordered]
  have hsum_eq : (AVLTree.elements st.activeColors).sum
      (fun c ↦ (st.fwd c).numNodes + (st.rev c).numNodes) ≤
      2 * s.elems.toFinset.sum (fun e ↦ (s.colors e).card) := by
    have hstep : ∀ c, (st.fwd c).numNodes + (st.rev c).numNodes ≤
        2 * (s.elems.toFinset.filter fun e ↦ c ∈ s.colors e).card := by
      intro c
      rw [avlTree_numNodes_eq_card (hr.fwd_valid c).ordered,
        avlTree_numNodes_eq_card (hr.rev_valid c).ordered, hr.fwd_elems c, hr.rev_elems c]
      have h1 : ((s.elems.toFinset.filter fun e ↦ c ∈ s.colors e).image st.pos).card ≤
          (s.elems.toFinset.filter fun e ↦ c ∈ s.colors e).card := Finset.card_image_le
      have h2 : ((s.elems.toFinset.filter fun e ↦ c ∈ s.colors e).image
          (fun e ↦ - st.pos e)).card ≤
          (s.elems.toFinset.filter fun e ↦ c ∈ s.colors e).card := Finset.card_image_le
      omega
    calc (AVLTree.elements st.activeColors).sum
            (fun c ↦ (st.fwd c).numNodes + (st.rev c).numNodes)
        ≤ (AVLTree.elements st.activeColors).sum
            (fun c ↦ 2 * (s.elems.toFinset.filter fun e ↦ c ∈ s.colors e).card) :=
          Finset.sum_le_sum fun c _ ↦ hstep c
      _ = 2 * (AVLTree.elements st.activeColors).sum
            (fun c ↦ (s.elems.toFinset.filter fun e ↦ c ∈ s.colors e).card) := by
          rw [Finset.mul_sum]
      _ = 2 * s.elems.toFinset.sum (fun e ↦ (s.colors e).card) := by
          congr 1
          have hdouble : (AVLTree.elements st.activeColors).sum
              (fun c ↦ (s.elems.toFinset.filter fun e ↦ c ∈ s.colors e).card) =
              s.elems.toFinset.sum (fun e ↦
                ((AVLTree.elements st.activeColors).filter fun c ↦ c ∈ s.colors e).card) := by
            simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
            exact Finset.sum_comm
          rw [hdouble]
          apply Finset.sum_congr rfl
          intro e he
          congr 1
          ext c
          simp only [Finset.mem_filter, hr.active_elems, Finset.mem_biUnion,
            and_iff_right_iff_imp]
          intro hc
          exact ⟨e, he, hc⟩
  have hlen : s.elems.toFinset.card = s.elems.length := List.toFinset_card_of_nodup s.nodup
  have hm : (AVLTree.elements st.master).card ≤ s.elems.length := by
    rw [hr.master_elems]; exact Finset.card_image_le.trans hlen.le
  have hac : (AVLTree.elements st.activeColors).card ≤
      (s.elems.map fun e ↦ (s.colors e).card).sum := by
    rw [hr.active_elems, ← list_toFinset_sum_eq_map_sum s.nodup]; exact Finset.card_biUnion_le
  rw [list_toFinset_sum_eq_map_sum s.nodup] at hsum_eq
  rw [ColoredListState.totalSize_eq_add]
  omega

/-- Helper: `avlUncolorOne` updates `activeColors`, `fwd`, `rev` accurately for removing `c` from
element `e ∈ s.elems` and visits `≤ 8 * Nat.log 2 (s.totalSize + 1)` nodes. -/
private theorem avlUncolorOne_spec {s : ColoredListState ι σ} {st : AVLColoredPredState ι σ}
    (hr : AVLColoredPredRep s st) {e : ι} (he : e ∈ s.elems) (c : σ) :
    let res := avlUncolorOne st (st.pos e) c
    let s' : ColoredListState ι σ := (coloredPredStepFn s (.uncolor e c)).1
    res.1.Valid ∧ (∀ c', (res.2.1 c').Valid) ∧ (∀ c', (res.2.2.1 c').Valid) ∧
    (∀ c', AVLTree.elements (res.2.1 c') =
      (s'.elems.toFinset.filter fun x ↦ c' ∈ s'.colors x).image st.pos) ∧
    (∀ c', AVLTree.elements (res.2.2.1 c') =
      (s'.elems.toFinset.filter fun x ↦ c' ∈ s'.colors x).image (fun x ↦ - st.pos x)) ∧
    AVLTree.elements res.1 = s'.elems.toFinset.biUnion s'.colors ∧
    res.2.2.2 ≤ 8 * Nat.log 2 (s.totalSize + 1) := by
  dsimp only [avlUncolorOne]
  simp only [coloredPredStepFn_uncolor]
  set f' := AVLTree.erase (st.pos e) (st.fwd c)
  set r' := AVLTree.erase (- st.pos e) (st.rev c)
  have hfv : f'.Valid := AVLTree.valid_erase (hr.fwd_valid c) (st.pos e)
  have hrv : r'.Valid := AVLTree.valid_erase (hr.rev_valid c) (- st.pos e)
  have hfe : AVLTree.elements f' =
      (s.elems.toFinset.filter fun x ↦
        c ∈ Function.update s.colors e ((s.colors e).erase c) x).image st.pos := by
    rw [AVLTree.elements_erase (hr.fwd_valid c).ordered, hr.fwd_elems c]
    ext q
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hqne, x, ⟨hxL, hxc⟩, rfl⟩
      have hxe : x ≠ e := fun h ↦ hqne (by rw [h])
      exact ⟨x, ⟨hxL, by simp [Function.update_of_ne hxe, hxc]⟩, rfl⟩
    · rintro ⟨x, ⟨hxL, hxc⟩, rfl⟩
      by_cases hxe : x = e
      · subst hxe; simp at hxc
      · simp only [Function.update_of_ne hxe] at hxc
        exact ⟨fun h ↦ hxe (hr.pos_injOn hxL he h), x, ⟨hxL, hxc⟩, rfl⟩
  have hre : AVLTree.elements r' =
      (s.elems.toFinset.filter fun x ↦
        c ∈ Function.update s.colors e ((s.colors e).erase c) x).image (fun x ↦ - st.pos x) := by
    rw [AVLTree.elements_erase (hr.rev_valid c).ordered, hr.rev_elems c]
    ext q
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hqne, x, ⟨hxL, hxc⟩, rfl⟩
      have hxe : x ≠ e := fun h ↦ hqne (by rw [h])
      exact ⟨x, ⟨hxL, by simp [Function.update_of_ne hxe, hxc]⟩, rfl⟩
    · rintro ⟨x, ⟨hxL, hxc⟩, rfl⟩
      by_cases hxe : x = e
      · subst hxe; simp at hxc
      · simp only [Function.update_of_ne hxe] at hxc
        exact ⟨fun h ↦ hxe (hr.pos_injOn hxL he (neg_inj.mp h)), x, ⟨hxL, hxc⟩, rfl⟩
  have hnil_iff : f' = .nil ↔ AVLTree.elements f' = ∅ := by
    cases f' with
    | nil => simp [AVLTree.elements, SearchTree.elements]
    | node a ht l r =>
      constructor
      · intro h; cases h
      · intro h
        have ha : a ∈ AVLTree.elements (AVLTree.node a ht l r) := by simp
        rw [h] at ha; exact absurd ha (Finset.notMem_empty _)
  have hupd_f : ∀ c', (Function.update st.fwd c f' c').Valid := fun c' ↦ by
    by_cases h : c' = c
    · subst h; simpa using hfv
    · simp [Function.update_of_ne h, hr.fwd_valid c']
  have hupd_r : ∀ c', (Function.update st.rev c r' c').Valid := fun c' ↦ by
    by_cases h : c' = c
    · subst h; simpa using hrv
    · simp [Function.update_of_ne h, hr.rev_valid c']
  have hupd_fe : ∀ c', AVLTree.elements (Function.update st.fwd c f' c') =
      (s.elems.toFinset.filter fun x ↦
        c' ∈ Function.update s.colors e ((s.colors e).erase c) x).image st.pos := by
    intro c'
    by_cases h : c' = c
    · subst h; simpa using hfe
    · simp only [Function.update_of_ne h, hr.fwd_elems c']
      congr 1; ext x
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      by_cases hxe : x = e
      · subst hxe; simp [h]
      · simp [Function.update_of_ne hxe]
  have hupd_re : ∀ c', AVLTree.elements (Function.update st.rev c r' c') =
      (s.elems.toFinset.filter fun x ↦
        c' ∈ Function.update s.colors e ((s.colors e).erase c) x).image (fun x ↦ - st.pos x) := by
    intro c'
    by_cases h : c' = c
    · subst h; simpa using hre
    · simp only [Function.update_of_ne h, hr.rev_elems c']
      congr 1; ext x
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      by_cases hxe : x = e
      · subst hxe; simp [h]
      · simp [Function.update_of_ne hxe]
  have hcards := hr.cards_le_totalSize
  have hv0 : AVLTree.searchVisits c st.activeColors ≤ 2 * Nat.log 2 (s.totalSize + 1) :=
    (AVLTree.searchVisits_le_cachedHeight hr.active_valid.heightConsistent c).trans
      (hr.active_valid.cachedHeight_le_two_mul_log.trans
        (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right hcards.2.1 1))))
  have hv1a : AVLTree.eraseVisits (st.pos e) (st.fwd c) ≤ 2 * Nat.log 2 (s.totalSize + 1) :=
    (AVLTree.eraseVisits_le_cachedHeight (hr.fwd_valid c).heightConsistent (st.pos e)).trans
      ((hr.fwd_valid c).cachedHeight_le_two_mul_log.trans
        (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right (hcards.2.2.1 c) 1))))
  have hv1b : AVLTree.eraseVisits (- st.pos e) (st.rev c) ≤ 2 * Nat.log 2 (s.totalSize + 1) :=
    (AVLTree.eraseVisits_le_cachedHeight (hr.rev_valid c).heightConsistent (- st.pos e)).trans
      ((hr.rev_valid c).cachedHeight_le_two_mul_log.trans
        (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right (hcards.2.2.2 c) 1))))
  have hv2_er : AVLTree.eraseVisits c st.activeColors ≤ 2 * Nat.log 2 (s.totalSize + 1) :=
    (AVLTree.eraseVisits_le_cachedHeight hr.active_valid.heightConsistent c).trans
      (hr.active_valid.cachedHeight_le_two_mul_log.trans
        (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right hcards.2.1 1))))
  cases hf' : f' with
  | nil =>
    have hf_empty : AVLTree.elements f' = ∅ := hnil_iff.mp hf'
    have hac_eq : AVLTree.elements (AVLTree.erase c st.activeColors) =
        s.elems.toFinset.biUnion (Function.update s.colors e ((s.colors e).erase c)) := by
      rw [AVLTree.elements_erase hr.active_valid.ordered, hr.active_elems]
      ext c'
      simp only [Finset.mem_erase, Finset.mem_biUnion]
      constructor
      · rintro ⟨hne, x, hxL, hxc'⟩
        refine ⟨x, hxL, ?_⟩
        by_cases hxe : x = e
        · subst hxe; simp [hne, hxc']
        · simp [Function.update_of_ne hxe, hxc']
      · rintro ⟨x, hxL, hxc'⟩
        have hne : c' ≠ c := by
          intro hcc; subst hcc
          have hmem : st.pos x ∈ AVLTree.elements f' := by
            rw [hfe]; exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxL, hxc'⟩, rfl⟩
          rw [hf_empty] at hmem; exact Finset.notMem_empty _ hmem
        refine ⟨hne, x, hxL, ?_⟩
        by_cases hxe : x = e
        · subst hxe; simp only [Function.update_self, Finset.mem_erase] at hxc'; exact hxc'.2
        · simpa [Function.update_of_ne hxe] using hxc'
    refine ⟨AVLTree.valid_erase hr.active_valid c, ?_, hupd_r, ?_, hupd_re, hac_eq,
      by dsimp only; omega⟩
    · intro c'; rw [← hf']; exact hupd_f c'
    · intro c'; rw [← hf']; exact hupd_fe c'
  | node a ht l r =>
    have hne_empty : AVLTree.elements f' ≠ ∅ := by
      intro hemp
      have hbad : AVLTree.node a ht l r = .nil := hf'.symm.trans (hnil_iff.mpr hemp)
      cases hbad
    have hnonempty : (AVLTree.elements f').Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_empty
    obtain ⟨q0, hq0⟩ := hnonempty
    rw [hfe] at hq0
    obtain ⟨x0, hx0, _⟩ := Finset.mem_image.mp hq0
    obtain ⟨hx0L, hx0c⟩ := Finset.mem_filter.mp hx0
    have hac_eq : AVLTree.elements st.activeColors =
        s.elems.toFinset.biUnion (Function.update s.colors e ((s.colors e).erase c)) := by
      rw [hr.active_elems]
      ext c'
      simp only [Finset.mem_biUnion]
      constructor
      · rintro ⟨x, hxL, hxc'⟩
        by_cases hcc : c' = c
        · subst hcc; exact ⟨x0, hx0L, hx0c⟩
        · refine ⟨x, hxL, ?_⟩
          by_cases hxe : x = e
          · subst hxe; simp [hcc, hxc']
          · simp [Function.update_of_ne hxe, hxc']
      · rintro ⟨x, hxL, hxc'⟩
        refine ⟨x, hxL, ?_⟩
        by_cases hxe : x = e
        · subst hxe; simp only [Function.update_self, Finset.mem_erase] at hxc'; exact hxc'.2
        · simpa [Function.update_of_ne hxe] using hxc'
    refine ⟨hr.active_valid, ?_, hupd_r, ?_, hupd_re, hac_eq, by dsimp only; omega⟩
    · intro c'; rw [← hf']; exact hupd_f c'
    · intro c'; rw [← hf']; exact hupd_fe c'

omit [DecidableEq ι] in
/-- Helper: `avlUncolorList` depends only on `(activeColors, fwd, rev)`, not on `elemColors`. -/
private theorem avlUncolorList_elemColors_indep (st : AVLColoredPredState ι σ)
    (ec : ι → List σ) (q : ℚ) (cs : List σ) :
    avlUncolorList { st with elemColors := ec } q cs = avlUncolorList st q cs := by
  induction cs generalizing st ec with
  | nil => rfl
  | cons c rest ih =>
    simp only [avlUncolorList]
    have h1 : avlUncolorOne { st with elemColors := ec } q c = avlUncolorOne st q c := rfl
    rw [h1]
    have hih := ih
      { st with activeColors := (avlUncolorOne st q c).1
                fwd := (avlUncolorOne st q c).2.1
                rev := (avlUncolorOne st q c).2.2.1 } ec
    exact congrArg
      (fun p ↦ (p.1, p.2.1, p.2.2.1, (avlUncolorOne st q c).2.2.2 + p.2.2.2)) hih

/-- Helper: `avlUncolorList` iteratively uncolors a duplicate-free list `cs` from `e`, maintaining
valid AVL trees and visiting at most `cs.length * (8 * Nat.log 2 (s.totalSize + 1))` nodes. -/
private theorem avlUncolorList_spec {s : ColoredListState ι σ} {st : AVLColoredPredState ι σ}
    (hr : AVLColoredPredRep s st) {e : ι} (he : e ∈ s.elems) (cs : List σ)
    (hnd_cs : cs.Nodup) (hcs : cs.toFinset = s.colors e) :
    let res := avlUncolorList st (st.pos e) cs
    res.1.Valid ∧ (∀ c', (res.2.1 c').Valid) ∧ (∀ c', (res.2.2.1 c').Valid) ∧
    (∀ c', AVLTree.elements (res.2.1 c') =
      ((s.elems.erase e).toFinset.filter fun x ↦ c' ∈ s.colors x).image st.pos) ∧
    (∀ c', AVLTree.elements (res.2.2.1 c') =
      ((s.elems.erase e).toFinset.filter fun x ↦ c' ∈ s.colors x).image (fun x ↦ - st.pos x)) ∧
    AVLTree.elements res.1 = (s.elems.erase e).toFinset.biUnion s.colors ∧
    res.2.2.2 ≤ cs.length * (8 * Nat.log 2 (s.totalSize + 1)) := by
  induction cs generalizing s st with
  | nil =>
    dsimp only [avlUncolorList]
    have hce : s.colors e = ∅ := by simpa using hcs.symm
    have hfilt : ∀ c', (s.elems.toFinset.filter fun x ↦ c' ∈ s.colors x) =
        ((s.elems.erase e).toFinset.filter fun x ↦ c' ∈ s.colors x) := by
      intro c'; ext x
      simp only [Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨hxL, hxc⟩
        have hxe : x ≠ e := fun h ↦ by subst h; simp [hce] at hxc
        exact ⟨(List.mem_erase_of_ne hxe).mpr hxL, hxc⟩
      · rintro ⟨hxE, hxc⟩
        exact ⟨List.mem_of_mem_erase hxE, hxc⟩
    have hbiu : s.elems.toFinset.biUnion s.colors =
        (s.elems.erase e).toFinset.biUnion s.colors := by
      ext c'; simp only [Finset.mem_biUnion, List.mem_toFinset]
      constructor
      · rintro ⟨x, hxL, hxc⟩
        have hxe : x ≠ e := fun h ↦ by subst h; simp [hce] at hxc
        exact ⟨x, (List.mem_erase_of_ne hxe).mpr hxL, hxc⟩
      · rintro ⟨x, hxE, hxc⟩
        exact ⟨x, List.mem_of_mem_erase hxE, hxc⟩
    exact ⟨hr.active_valid, hr.fwd_valid, hr.rev_valid,
      fun c' ↦ by rw [hr.fwd_elems c', hfilt c'],
      fun c' ↦ by rw [hr.rev_elems c', hfilt c'],
      by rw [hr.active_elems, hbiu], by simp⟩
  | cons c rest ih =>
    rw [List.nodup_cons] at hnd_cs
    dsimp only [avlUncolorList]
    have h1 := avlUncolorOne_spec hr he c
    set s1 : ColoredListState ι σ := (coloredPredStepFn s (.uncolor e c)).1
    let st1 : AVLColoredPredState ι σ :=
      { st with activeColors := (avlUncolorOne st (st.pos e) c).1
                fwd := (avlUncolorOne st (st.pos e) c).2.1
                rev := (avlUncolorOne st (st.pos e) c).2.2.1
                elemColors := Function.update st.elemColors e ((st.elemColors e).erase c) }
    have hs1_sz : s1.totalSize ≤ s.totalSize := by
      simp only [ColoredListState.totalSize_eq_add, s1, coloredPredStepFn_uncolor]
      rw [← list_toFinset_sum_eq_map_sum s.nodup, ← list_toFinset_sum_eq_map_sum s.nodup]
      have hle : s.elems.toFinset.sum
            (fun x ↦ (Function.update s.colors e ((s.colors e).erase c) x).card) ≤
          s.elems.toFinset.sum (fun x ↦ (s.colors x).card) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hxe : x = e
        · subst hxe; simp only [Function.update_self]; exact Finset.card_erase_le
        · simp [Function.update_of_ne hxe]
      omega
    have hr1 : AVLColoredPredRep s1 st1 :=
      ⟨hr.master_valid, h1.1, h1.2.1, h1.2.2.1, hr.pos_mono, hr.master_elems, hr.byPos_pos,
       h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
       fun x hx ↦ by
         dsimp only [st1]
         by_cases hxe : x = e
         · subst hxe; simp [(hr.elemColors_nodup x hx).erase c]
         · simp [Function.update_of_ne hxe, hr.elemColors_nodup x hx],
       fun x hx ↦ by
         dsimp only [st1, s1]; rw [coloredPredStepFn_uncolor]
         by_cases hxe : x = e
         · subst hxe
           simp only [Function.update_self]
           rw [list_toFinset_erase_of_nodup (hr.elemColors_nodup x hx), hr.elemColors_eq x hx]
         · simp [Function.update_of_ne hxe, hr.elemColors_eq x hx]⟩
    have hrest_eq : rest.toFinset = s1.colors e := by
      simp only [s1, coloredPredStepFn_uncolor, Function.update_self]
      rw [← hcs, List.toFinset_cons, Finset.erase_insert (by simp [hnd_cs.1])]
    have h2 := ih hr1 he hnd_cs.2 hrest_eq
    have hindep : avlUncolorList
        { st with activeColors := (avlUncolorOne st (st.pos e) c).1,
                  fwd := (avlUncolorOne st (st.pos e) c).2.1,
                  rev := (avlUncolorOne st (st.pos e) c).2.2.1 } (st.pos e) rest =
        avlUncolorList st1 (st.pos e) rest :=
      (avlUncolorList_elemColors_indep _ _ _ _).symm
    rw [hindep]
    have hs1_filt : ∀ c', ((s1.elems.erase e).toFinset.filter fun x ↦ c' ∈ s1.colors x) =
        ((s.elems.erase e).toFinset.filter fun x ↦ c' ∈ s.colors x) := by
      intro c'
      ext x
      rw [Finset.mem_filter, Finset.mem_filter, List.mem_toFinset, List.mem_toFinset]
      dsimp only [s1]; rw [coloredPredStepFn_uncolor]
      constructor <;> rintro ⟨hx, hxc⟩ <;>
        have hxe : x ≠ e := fun h ↦ by subst h; exact List.Nodup.not_mem_erase s.nodup hx
      · exact ⟨hx, by simpa [Function.update_of_ne hxe] using hxc⟩
      · exact ⟨hx, by simpa [Function.update_of_ne hxe] using hxc⟩
    have hs1_biu : (s1.elems.erase e).toFinset.biUnion s1.colors =
        (s.elems.erase e).toFinset.biUnion s.colors := by
      simp only [s1, coloredPredStepFn_uncolor]
      ext c'; simp only [Finset.mem_biUnion, List.mem_toFinset]
      constructor <;> rintro ⟨x, hx, hxc⟩
      · have hxe : x ≠ e := fun h ↦ by subst h; exact List.Nodup.not_mem_erase s.nodup hx
        exact ⟨x, hx, by simpa [Function.update_of_ne hxe] using hxc⟩
      · have hxe : x ≠ e := fun h ↦ by subst h; exact List.Nodup.not_mem_erase s.nodup hx
        exact ⟨x, hx, by simpa [Function.update_of_ne hxe] using hxc⟩
    have hlog : Nat.log 2 (s1.totalSize + 1) ≤ Nat.log 2 (s.totalSize + 1) :=
      Nat.log_mono_right (Nat.add_le_add_right hs1_sz 1)
    refine ⟨h2.1, h2.2.1, h2.2.2.1,
      fun c' ↦ by rw [h2.2.2.2.1 c', hs1_filt c'],
      fun c' ↦ by rw [h2.2.2.2.2.1 c', hs1_filt c'],
      by rw [h2.2.2.2.2.2.1, hs1_biu], ?_⟩
    have hc1 : (avlUncolorOne st (st.pos e) c).2.2.2 ≤ 8 * Nat.log 2 (s.totalSize + 1) :=
      h1.2.2.2.2.2.2
    have hc2 : (avlUncolorList st1 (st.pos e) rest).2.2.2 ≤
        rest.length * (8 * Nat.log 2 (s1.totalSize + 1)) := h2.2.2.2.2.2.2
    have hmul : rest.length * (8 * Nat.log 2 (s1.totalSize + 1)) ≤
        rest.length * (8 * Nat.log 2 (s.totalSize + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 8 hlog)
    change (avlUncolorOne st (st.pos e) c).2.2.2 + (avlUncolorList st1 (st.pos e) rest).2.2.2 ≤
      (c :: rest).length * (8 * Nat.log 2 (s.totalSize + 1))
    calc (avlUncolorOne st (st.pos e) c).2.2.2 + (avlUncolorList st1 (st.pos e) rest).2.2.2
        ≤ 8 * Nat.log 2 (s.totalSize + 1) + rest.length * (8 * Nat.log 2 (s1.totalSize + 1)) :=
          Nat.add_le_add hc1 hc2
      _ ≤ 8 * Nat.log 2 (s.totalSize + 1) + rest.length * (8 * Nat.log 2 (s.totalSize + 1)) :=
          Nat.add_le_add_left hmul _
      _ = (c :: rest).length * (8 * Nat.log 2 (s.totalSize + 1)) := by
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- **Full Semantic Realization of Lemma 5(3)** (`Cslib.DataStructure.StateTransitionImpl`):
`avlColoredPredStep` faithfully implements `coloredPredecessorSpec ι σ` for any
`[LinearOrder σ]`. -/
@[expose] def avlColoredPredImpl :
    StateTransitionImpl (coloredPredecessorSpec ι σ)
      (Execution.ofStep (avlColoredPredStep (ι := ι) (σ := σ))) :=
  StateTransitionImpl.ofStep (D := coloredPredecessorSpec ι σ)
    AVLColoredPredRep avlColoredPredStep fun {s st} o hr hv ↦ by
    cases o with
    | insertAfter prev new =>
      rcases hv with ⟨hfresh, hprev⟩
      have hv' : new ∉ s.elems ∧ ∀ p, prev = some p → p ∈ s.elems := ⟨hfresh, hprev⟩
      simp only [avlColoredPredStep, StateTransitionSpec.stepFn, coloredPredStepFn_insertAfter]
      rw [dite_eq_left hv']
      refine ⟨trivial, ?_⟩
      let q : ℚ :=
        (match prev with
        | none =>
          match AVLTree.minimum st.master with
          | none => ((0 : ℚ), AVLTree.minimumVisits st.master)
          | some q₀ => (q₀ - 1, AVLTree.minimumVisits st.master)
        | some p =>
          match AVLTree.successor (st.pos p) st.master with
          | none => (st.pos p + 1, AVLTree.successorVisits (st.pos p) st.master)
          | some qn => ((st.pos p + qn) / 2, AVLTree.successorVisits (st.pos p) st.master)).1
      have hq_spec :
          (match prev with
          | none => ∀ x ∈ s.elems, q < st.pos x
          | some p => st.pos p < q ∧ ∀ x ∈ s.elems, st.pos p < st.pos x → q < st.pos x) := by
        cases prev with
        | none =>
          dsimp only [q]
          have hmin := AVLTree.minimum_spec hr.master_valid.ordered
          cases hm : AVLTree.minimum st.master with
          | none =>
            rw [hm] at hmin
            intro x hx
            have hmem : st.pos x ∈ AVLTree.elements st.master := by
              rw [hr.master_elems]
              exact Finset.mem_image_of_mem st.pos (List.mem_toFinset.mpr hx)
            rw [hmin] at hmem; exact absurd hmem (Finset.notMem_empty _)
          | some q₀ =>
            rw [hm] at hmin
            intro x hx
            have hle := hmin.2 (st.pos x) (by
              rw [hr.master_elems]
              exact Finset.mem_image_of_mem st.pos (List.mem_toFinset.mpr hx))
            linarith
        | some p =>
          dsimp only [q]
          have hsuc := AVLTree.successor_spec hr.master_valid.ordered (st.pos p)
          cases hs : AVLTree.successor (st.pos p) st.master with
          | none =>
            rw [hs] at hsuc
            refine ⟨by linarith, fun x hx hlt ↦ ?_⟩
            have hmem : st.pos x ∈ (AVLTree.elements st.master).filter (st.pos p < ·) := by
              rw [Finset.mem_filter, hr.master_elems]
              exact ⟨Finset.mem_image_of_mem st.pos (List.mem_toFinset.mpr hx), hlt⟩
            rw [hsuc] at hmem; exact absurd hmem (Finset.notMem_empty _)
          | some qn =>
            rw [hs] at hsuc
            have hlt_qn : st.pos p < qn := (Finset.mem_filter.mp hsuc.1).2
            refine ⟨by linarith, fun x hx hlt ↦ ?_⟩
            have hle := hsuc.2 (st.pos x) (by
              rw [Finset.mem_filter, hr.master_elems]
              exact ⟨Finset.mem_image_of_mem st.pos (List.mem_toFinset.mpr hx), hlt⟩)
            linarith
      have hq_not : ∀ x ∈ s.elems, st.pos x ≠ q := by
        intro x hx heq
        cases prev with
        | none => exact ne_of_lt (hq_spec x hx) heq.symm
        | some p =>
          rcases lt_trichotomy (st.pos p) (st.pos x) with hlt | hpe | hgt
          · exact ne_of_lt (hq_spec.2 x hx hlt) heq.symm
          · exact ne_of_lt hq_spec.1 (hpe.trans heq)
          · exact ne_of_lt (lt_trans hgt hq_spec.1) heq
      have hpos_mono' : ∀ i j (hi : i < (insertAfterList prev new s.elems).length)
          (hj : j < (insertAfterList prev new s.elems).length),
          i < j → Function.update st.pos new q (insertAfterList prev new s.elems)[i] <
            Function.update st.pos new q (insertAfterList prev new s.elems)[j] := by
        cases prev with
        | none =>
          intro i j hi hj hij
          simp only [insertAfterList_none] at hi hj ⊢
          cases i with
          | zero =>
            cases j with
            | zero => omega
            | succ j' =>
              have hj' : j' < s.elems.length := by simp at hj; omega
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, Function.update_self]
              have hmem : s.elems[j']'hj' ∈ s.elems := List.getElem_mem hj'
              have hne : s.elems[j']'hj' ≠ new := fun h ↦ hfresh (h ▸ hmem)
              rw [Function.update_of_ne hne]
              exact hq_spec _ hmem
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              have hi' : i' < s.elems.length := by simp at hi; omega
              have hj' : j' < s.elems.length := by simp at hj; omega
              simp only [List.getElem_cons_succ]
              have hmi : s.elems[i']'hi' ∈ s.elems := List.getElem_mem hi'
              have hmj : s.elems[j']'hj' ∈ s.elems := List.getElem_mem hj'
              rw [Function.update_of_ne (fun h ↦ hfresh (by rw [← h]; exact hmi)),
                Function.update_of_ne (fun h ↦ hfresh (by rw [← h]; exact hmj))]
              exact hr.pos_mono i' j' hi' hj' (by omega)
        | some p =>
          have hpL : p ∈ s.elems := hprev p rfl
          obtain ⟨idx, hidx, hLp⟩ := List.getElem_of_mem hpL
          have hsp : s.elems = s.elems.take idx ++ p :: s.elems.drop (idx + 1) := by
            rw [← hLp, ← List.drop_eq_getElem_cons hidx, List.take_append_drop]
          have hp_not_pre : p ∉ s.elems.take idx := by
            intro hm
            obtain ⟨r, hr_lt, hreq⟩ := List.getElem_of_mem hm
            rw [List.length_take] at hr_lt
            rw [List.getElem_take] at hreq
            exact (List.pairwise_iff_getElem.mp s.nodup) r idx (by omega) hidx (by omega)
              (hreq.trans hLp.symm)
          have hins : insertAfterList (some p) new s.elems =
              s.elems.take idx ++ p :: new :: s.elems.drop (idx + 1) := by
            conv_lhs => rw [hsp]
            exact insertAfterList_append hp_not_pre
          have hlen_pre : (s.elems.take idx).length = idx := List.length_take_of_le (by omega)
          have hlen_ins : (insertAfterList (some p) new s.elems).length = s.elems.length + 1 := by
            rw [hins, List.length_append, hlen_pre, List.length_cons, List.length_cons,
              List.length_drop]
            omega
          have hget : ∀ k (hk : k < (insertAfterList (some p) new s.elems).length),
              (insertAfterList (some p) new s.elems)[k] =
                if hk1 : k ≤ idx then s.elems[k]'(by omega)
                else if k = idx + 1 then new
                else s.elems[k - 1]'(by omega) := by
            intro k hk
            have hk' : k < (s.elems.take idx ++ p :: new :: s.elems.drop (idx + 1)).length := by
              rwa [← hins]
            have hconv : (insertAfterList (some p) new s.elems)[k] =
                (s.elems.take idx ++ p :: new :: s.elems.drop (idx + 1))[k]'hk' := by
              congr 1
            rw [hconv]
            by_cases hlt : k < idx
            · rw [List.getElem_append_left (by omega), List.getElem_take,
                dite_eq_left (by omega)]
            · by_cases heq : k = idx
              · subst heq
                rw [List.getElem_append_right (by omega)]
                simp only [hlen_pre, Nat.sub_self, List.getElem_cons_zero,
                  le_refl, ↓reduceDIte, hLp]
              · rw [dite_eq_right (by omega)]
                by_cases heq1 : k = idx + 1
                · subst heq1
                  rw [List.getElem_append_right (by omega)]
                  simp only [hlen_pre, show idx + 1 - idx = 1 by omega,
                    List.getElem_cons_succ, List.getElem_cons_zero, ↓reduceIte]
                · rw [ite_eq_right heq1, List.getElem_append_right (by omega)]
                  have hsub : k - (s.elems.take idx).length = (k - idx - 2) + 2 := by omega
                  simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
                  congr 1; omega
          intro i j hi hj hij
          rw [hget i hi, hget j hj]
          by_cases hi1 : i ≤ idx <;> by_cases hj1 : j ≤ idx
          · have hi_lt : i < s.elems.length := by omega
            have hj_lt : j < s.elems.length := by omega
            rw [dite_eq_left hi1, dite_eq_left hj1,
              Function.update_of_ne (fun h ↦ hfresh (by rw [← h]; exact List.getElem_mem hi_lt)),
              Function.update_of_ne (fun h ↦ hfresh (by rw [← h]; exact List.getElem_mem hj_lt))]
            exact hr.pos_mono i j hi_lt hj_lt hij
          · have hi_lt : i < s.elems.length := by omega
            rw [dite_eq_left hi1, dite_eq_right hj1]
            have hmi : s.elems[i]'hi_lt ∈ s.elems := List.getElem_mem hi_lt
            rw [Function.update_of_ne (fun h ↦ hfresh (by rw [← h]; exact hmi))]
            by_cases hj2 : j = idx + 1
            · rw [ite_eq_left hj2, Function.update_self]
              rcases eq_or_lt_of_le hi1 with rfl | hlt
              · rw [hLp]; exact hq_spec.1
              · exact lt_trans (hLp ▸ hr.pos_mono i idx hi_lt hidx hlt) hq_spec.1
            · have hj_sub : j - 1 < s.elems.length := by omega
              rw [ite_eq_right hj2,
                Function.update_of_ne (fun h ↦ hfresh (by rw [← h]; exact List.getElem_mem hj_sub))]
              exact hr.pos_mono i (j - 1) hi_lt hj_sub (by omega)
          · omega
          · rw [dite_eq_right hi1, dite_eq_right hj1]
            have hj_ne : j ≠ idx + 1 := by omega
            have hj_sub : j - 1 < s.elems.length := by omega
            rw [ite_eq_right hj_ne]
            by_cases hi2 : i = idx + 1
            · rw [ite_eq_left hi2, Function.update_self,
                Function.update_of_ne (fun h ↦ hfresh (by rw [← h]; exact List.getElem_mem hj_sub))]
              have hmj : s.elems[j - 1]'hj_sub ∈ s.elems := List.getElem_mem hj_sub
              have hlt_p : st.pos p < st.pos (s.elems[j - 1]'hj_sub) := by
                rw [← hLp]
                exact hr.pos_mono idx (j - 1) hidx hj_sub (by omega)
              exact hq_spec.2 _ hmj hlt_p
            · have hi_sub : i - 1 < s.elems.length := by omega
              rw [ite_eq_right hi2,
                Function.update_of_ne (fun h ↦ hfresh (by rw [← h]; exact List.getElem_mem hi_sub)),
                Function.update_of_ne (fun h ↦ hfresh (by rw [← h]; exact List.getElem_mem hj_sub))]
              exact hr.pos_mono (i - 1) (j - 1) hi_sub hj_sub (by omega)
      have hnew_col : s.colors new = ∅ := s.colors_outside new hfresh
      refine ⟨AVLTree.valid_insert hr.master_valid q, hr.active_valid, hr.fwd_valid, hr.rev_valid,
        hpos_mono', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [AVLTree.elements_insert, hr.master_elems]
        ext r
        simp only [Finset.mem_insert, Finset.mem_image, List.mem_toFinset,
          mem_insertAfterList_iff hprev]
        constructor
        · rintro (rfl | ⟨x, hxL, rfl⟩)
          · exact ⟨new, Or.inl rfl, by simp⟩
          · have hne : x ≠ new := fun h ↦ hfresh (h ▸ hxL)
            exact ⟨x, Or.inr hxL, by simp [Function.update_of_ne hne]⟩
        · rintro ⟨x, rfl | hxL, rfl⟩
          · exact Or.inl (by simp)
          · have hne : x ≠ new := fun h ↦ hfresh (h ▸ hxL)
            exact Or.inr ⟨x, hxL, by simp [Function.update_of_ne hne]⟩
      · intro e he
        dsimp only at he ⊢
        rcases (mem_insertAfterList_iff hprev).mp he with rfl | heL
        · simp
        · have hne : e ≠ new := fun h ↦ hfresh (h ▸ heL)
          rw [Function.update_of_ne hne, Function.update_of_ne (hq_not e heL)]
          exact hr.byPos_pos e heL
      · intro c
        rw [hr.fwd_elems c]
        ext r
        simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset,
          mem_insertAfterList_iff hprev]
        constructor
        · rintro ⟨x, ⟨hxL, hxc⟩, rfl⟩
          have hne : x ≠ new := fun h ↦ hfresh (h ▸ hxL)
          exact ⟨x, ⟨Or.inr hxL, hxc⟩, by simp [Function.update_of_ne hne]⟩
        · rintro ⟨x, ⟨rfl | hxL, hxc⟩, rfl⟩
          · simp [hnew_col] at hxc
          · have hne : x ≠ new := fun h ↦ hfresh (h ▸ hxL)
            exact ⟨x, ⟨hxL, hxc⟩, by simp [Function.update_of_ne hne]⟩
      · intro c
        rw [hr.rev_elems c]
        ext r
        simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset,
          mem_insertAfterList_iff hprev]
        constructor
        · rintro ⟨x, ⟨hxL, hxc⟩, rfl⟩
          have hne : x ≠ new := fun h ↦ hfresh (h ▸ hxL)
          exact ⟨x, ⟨Or.inr hxL, hxc⟩, by simp [Function.update_of_ne hne]⟩
        · rintro ⟨x, ⟨rfl | hxL, hxc⟩, rfl⟩
          · simp [hnew_col] at hxc
          · have hne : x ≠ new := fun h ↦ hfresh (h ▸ hxL)
            exact ⟨x, ⟨hxL, hxc⟩, by simp [Function.update_of_ne hne]⟩
      · rw [hr.active_elems]
        ext c
        simp only [Finset.mem_biUnion, List.mem_toFinset, mem_insertAfterList_iff hprev]
        constructor
        · rintro ⟨x, hxL, hxc⟩; exact ⟨x, Or.inr hxL, hxc⟩
        · rintro ⟨x, rfl | hxL, hxc⟩
          · simp [hnew_col] at hxc
          · exact ⟨x, hxL, hxc⟩
      · intro e he
        dsimp only at he ⊢
        rcases (mem_insertAfterList_iff hprev).mp he with rfl | heL
        · simp
        · have hne : e ≠ new := fun h ↦ hfresh (h ▸ heL)
          rw [Function.update_of_ne hne]; exact hr.elemColors_nodup e heL
      · intro e he
        dsimp only at he ⊢
        rcases (mem_insertAfterList_iff hprev).mp he with rfl | heL
        · simp [hnew_col]
        · have hne : e ≠ new := fun h ↦ hfresh (h ▸ heL)
          rw [Function.update_of_ne hne]; exact hr.elemColors_eq e heL
    | delete e =>
      have he : e ∈ s.elems := hv
      simp only [avlColoredPredStep, StateTransitionSpec.stepFn, coloredPredStepFn_delete]
      refine ⟨trivial, ?_⟩
      have hun := avlUncolorList_spec hr he (st.elemColors e)
        (hr.elemColors_nodup e he) (hr.elemColors_eq e he)
      have hpos_mono' : ∀ i j (hi : i < (s.elems.erase e).length)
          (hj : j < (s.elems.erase e).length),
          i < j → st.pos (s.elems.erase e)[i] < st.pos (s.elems.erase e)[j] := by
        have hsub : (s.elems.erase e).Sublist s.elems := List.erase_sublist
        have hpw : s.elems.Pairwise (fun a b ↦ st.pos a < st.pos b) :=
          List.pairwise_iff_getElem.mpr hr.pos_mono
        exact List.pairwise_iff_getElem.mp (hpw.sublist hsub)
      have hupd_filt : ∀ c, ((s.elems.erase e).toFinset.filter fun x ↦
          c ∈ Function.update s.colors e ∅ x) =
          ((s.elems.erase e).toFinset.filter fun x ↦ c ∈ s.colors x) := by
        intro c; ext x
        simp only [Finset.mem_filter, List.mem_toFinset, and_congr_right_iff]
        intro hx
        have hxe : x ≠ e := fun h ↦ by subst h; exact List.Nodup.not_mem_erase s.nodup hx
        simp [Function.update_of_ne hxe]
      have hupd_biu : (s.elems.erase e).toFinset.biUnion (Function.update s.colors e ∅) =
          (s.elems.erase e).toFinset.biUnion s.colors := by
        ext c; simp only [Finset.mem_biUnion, List.mem_toFinset]
        constructor <;> rintro ⟨x, hx, hxc⟩
        · have hxe : x ≠ e := fun h ↦ by subst h; exact List.Nodup.not_mem_erase s.nodup hx
          exact ⟨x, hx, by simpa [Function.update_of_ne hxe] using hxc⟩
        · have hxe : x ≠ e := fun h ↦ by subst h; exact List.Nodup.not_mem_erase s.nodup hx
          exact ⟨x, hx, by simpa [Function.update_of_ne hxe] using hxc⟩
      refine ⟨AVLTree.valid_erase hr.master_valid (st.pos e), hun.1, hun.2.1, hun.2.2.1,
        hpos_mono', ?_, ?_,
        fun c ↦ by rw [hun.2.2.2.1 c, hupd_filt c],
        fun c ↦ by rw [hun.2.2.2.2.1 c, hupd_filt c],
        by rw [hun.2.2.2.2.2.1, hupd_biu], ?_, ?_⟩
      · rw [AVLTree.elements_erase hr.master_valid.ordered, hr.master_elems]
        ext q
        simp only [Finset.mem_erase, Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨hqne, x, hxL, rfl⟩
          have hxe : x ≠ e := fun h ↦ hqne (by rw [h])
          exact ⟨x, (List.mem_erase_of_ne hxe).mpr hxL, rfl⟩
        · rintro ⟨x, hxE, rfl⟩
          have hxL : x ∈ s.elems := List.mem_of_mem_erase hxE
          have hxe : x ≠ e := fun h ↦ by subst h; exact List.Nodup.not_mem_erase s.nodup hxE
          exact ⟨fun h ↦ hxe (hr.pos_injOn hxL he h), x, hxL, rfl⟩
      · intro x hx
        dsimp only
        have hxe : x ≠ e := fun h ↦ by subst h; exact List.Nodup.not_mem_erase s.nodup hx
        have hxL : x ∈ s.elems := List.mem_of_mem_erase hx
        rw [Function.update_of_ne (fun h ↦ hxe (hr.pos_injOn hxL he h))]
        exact hr.byPos_pos x hxL
      · intro x hx
        dsimp only
        have hxe : x ≠ e := fun h ↦ by subst h; exact List.Nodup.not_mem_erase s.nodup hx
        rw [Function.update_of_ne hxe]
        exact hr.elemColors_nodup x (List.mem_of_mem_erase hx)
      · intro x hx
        dsimp only
        have hxe : x ≠ e := fun h ↦ by subst h; exact List.Nodup.not_mem_erase s.nodup hx
        rw [Function.update_of_ne hxe, Function.update_of_ne hxe]
        exact hr.elemColors_eq x (List.mem_of_mem_erase hx)
    | color e c =>
      have he : e ∈ s.elems := hv
      simp only [avlColoredPredStep, StateTransitionSpec.stepFn, coloredPredStepFn_color, he,
        ↓reduceDIte]
      refine ⟨trivial, hr.master_valid, AVLTree.valid_insert hr.active_valid c,
        fun c' ↦ by
          by_cases h : c' = c
          · subst h; simpa using AVLTree.valid_insert (hr.fwd_valid c') (st.pos e)
          · simp [Function.update_of_ne h, hr.fwd_valid c'],
        fun c' ↦ by
          by_cases h : c' = c
          · subst h; simpa using AVLTree.valid_insert (hr.rev_valid c') (- st.pos e)
          · simp [Function.update_of_ne h, hr.rev_valid c'],
        hr.pos_mono, hr.master_elems, hr.byPos_pos, ?_, ?_, ?_, ?_, ?_⟩
      · intro c'
        by_cases h : c' = c
        · subst h
          simp only [Function.update_self, AVLTree.elements_insert, hr.fwd_elems c']
          ext q
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
          constructor
          · rintro (rfl | ⟨x, ⟨hxL, hxc⟩, rfl⟩)
            · exact ⟨e, ⟨he, by simp⟩, rfl⟩
            · refine ⟨x, ⟨hxL, ?_⟩, rfl⟩
              by_cases hxe : x = e
              · subst hxe; simp
              · simp [Function.update_of_ne hxe, hxc]
          · rintro ⟨x, ⟨hxL, hxc⟩, rfl⟩
            by_cases hxe : x = e
            · subst hxe; exact Or.inl rfl
            · simp only [Function.update_of_ne hxe] at hxc
              exact Or.inr ⟨x, ⟨hxL, hxc⟩, rfl⟩
        · simp only [Function.update_of_ne h, hr.fwd_elems c']
          congr 1; ext x
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro _
          by_cases hxe : x = e
          · subst hxe; simp [h]
          · simp [Function.update_of_ne hxe]
      · intro c'
        by_cases h : c' = c
        · subst h
          simp only [Function.update_self, AVLTree.elements_insert, hr.rev_elems c']
          ext q
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
          constructor
          · rintro (rfl | ⟨x, ⟨hxL, hxc⟩, rfl⟩)
            · exact ⟨e, ⟨he, by simp⟩, rfl⟩
            · refine ⟨x, ⟨hxL, ?_⟩, rfl⟩
              by_cases hxe : x = e
              · subst hxe; simp
              · simp [Function.update_of_ne hxe, hxc]
          · rintro ⟨x, ⟨hxL, hxc⟩, rfl⟩
            by_cases hxe : x = e
            · subst hxe; exact Or.inl rfl
            · simp only [Function.update_of_ne hxe] at hxc
              exact Or.inr ⟨x, ⟨hxL, hxc⟩, rfl⟩
        · simp only [Function.update_of_ne h, hr.rev_elems c']
          congr 1; ext x
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro _
          by_cases hxe : x = e
          · subst hxe; simp [h]
          · simp [Function.update_of_ne hxe]
      · rw [AVLTree.elements_insert, hr.active_elems]
        ext c'
        simp only [Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset]
        constructor
        · rintro (rfl | ⟨x, hxL, hxc'⟩)
          · exact ⟨e, he, by simp⟩
          · refine ⟨x, hxL, ?_⟩
            by_cases hxe : x = e
            · subst hxe; simp [hxc']
            · simp [Function.update_of_ne hxe, hxc']
        · rintro ⟨x, hxL, hxc'⟩
          by_cases hxe : x = e
          · subst hxe
            simp only [Function.update_self, Finset.mem_insert] at hxc'
            rcases hxc' with rfl | hxc'
            · exact Or.inl rfl
            · exact Or.inr ⟨x, hxL, hxc'⟩
          · simp only [Function.update_of_ne hxe] at hxc'
            exact Or.inr ⟨x, hxL, hxc'⟩
      · intro x hx
        split_ifs with hmem
        · exact hr.elemColors_nodup x hx
        · by_cases hxe : x = e
          · subst hxe; simp [hmem, hr.elemColors_nodup x hx]
          · simp [Function.update_of_ne hxe, hr.elemColors_nodup x hx]
      · intro x hx
        dsimp only
        split_ifs with hmem
        · by_cases hxe : x = e
          · subst hxe
            rw [hr.elemColors_eq x hx, Function.update_self]
            have hcin : c ∈ s.colors x := by
              rw [← hr.elemColors_eq x hx]; exact List.mem_toFinset.mpr hmem
            exact (Finset.insert_eq_of_mem hcin).symm
          · simp [Function.update_of_ne hxe, hr.elemColors_eq x hx]
        · by_cases hxe : x = e
          · subst hxe; simp [hr.elemColors_eq x hx]
          · simp [Function.update_of_ne hxe, hr.elemColors_eq x hx]
    | uncolor e c =>
      have he : e ∈ s.elems := hv
      simp only [avlColoredPredStep, StateTransitionSpec.stepFn, coloredPredStepFn_uncolor]
      have h1 := avlUncolorOne_spec hr he c
      exact ⟨trivial, hr.master_valid, h1.1, h1.2.1, h1.2.2.1, hr.pos_mono, hr.master_elems,
        hr.byPos_pos, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
        fun x hx ↦ by
          by_cases hxe : x = e
          · subst hxe; simp [(hr.elemColors_nodup x hx).erase c]
          · simp [Function.update_of_ne hxe, hr.elemColors_nodup x hx],
        fun x hx ↦ by
          by_cases hxe : x = e
          · subst hxe
            simp only [Function.update_self]
            rw [list_toFinset_erase_of_nodup (hr.elemColors_nodup x hx), hr.elemColors_eq x hx]
          · simp [Function.update_of_ne hxe, hr.elemColors_eq x hx]⟩
    | pred e c =>
      have he : e ∈ s.elems := hv
      simp only [avlColoredPredStep, StateTransitionSpec.stepFn, coloredPredStepFn_pred]
      refine ⟨?_, hr⟩
      obtain ⟨idx, hidx, hLe⟩ := List.getElem_of_mem he
      have hsuc := AVLTree.successor_spec (hr.rev_valid c).ordered (- st.pos e)
      cases hs : AVLTree.successor (- st.pos e) (st.rev c) with
      | none =>
        rw [hs] at hsuc
        simp only [Option.bind_none]
        symm
        rw [← hLe, listPred_eq_none_iff s.nodup hidx]
        intro j hj hcj
        have hmem : - st.pos (s.elems[j]'(by omega)) ∈
            (AVLTree.elements (st.rev c)).filter (- st.pos e < ·) := by
          rw [Finset.mem_filter, hr.rev_elems c]
          refine ⟨Finset.mem_image.mpr ⟨s.elems[j]'(by omega),
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hcj⟩, rfl⟩, ?_⟩
          have hlt := hr.pos_mono j idx (by omega) hidx hj
          rw [hLe] at hlt; linarith
        rw [hsuc] at hmem; exact absurd hmem (Finset.notMem_empty _)
      | some r =>
        rw [hs] at hsuc
        obtain ⟨hrmem, hrmin⟩ := hsuc
        obtain ⟨hr_rev, hr_gt⟩ := Finset.mem_filter.mp hrmem
        rw [hr.rev_elems c] at hr_rev
        obtain ⟨a, ha_f, rfl⟩ := Finset.mem_image.mp hr_rev
        obtain ⟨ha_L, ha_c⟩ := Finset.mem_filter.mp ha_f
        rw [List.mem_toFinset] at ha_L
        simp only [Option.bind_some, neg_neg, hr.byPos_pos a ha_L]
        symm
        rw [← hLe, listPred_eq_some_iff s.nodup hidx]
        obtain ⟨j, hjL, hja⟩ := List.getElem_of_mem ha_L
        have hj_lt : j < idx := by
          by_contra hge
          rcases eq_or_lt_of_le (show idx ≤ j by omega) with rfl | hgt
          · rw [hLe] at hja; subst hja; linarith
          · have := hr.pos_mono idx j hidx hjL hgt; rw [hLe, hja] at this; linarith
        refine ⟨j, hj_lt, hja, ha_c, fun k hk hkc ↦ ?_⟩
        by_contra hlt_k
        have hgt_k : j < k := by omega
        have hle_r := hrmin (- st.pos (s.elems[k]'(by omega))) (by
          rw [Finset.mem_filter, hr.rev_elems c]
          refine ⟨Finset.mem_image.mpr ⟨s.elems[k]'(by omega),
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hkc⟩, rfl⟩, ?_⟩
          have := hr.pos_mono k idx (by omega) hidx hk; rw [hLe] at this; linarith)
        have hlt_jk := hr.pos_mono j k hjL (by omega) hgt_k
        rw [hja] at hlt_jk; linarith
    | succ e c =>
      have he : e ∈ s.elems := hv
      simp only [avlColoredPredStep, StateTransitionSpec.stepFn, coloredPredStepFn_succ]
      refine ⟨?_, hr⟩
      obtain ⟨idx, hidx, hLe⟩ := List.getElem_of_mem he
      have hsuc := AVLTree.successor_spec (hr.fwd_valid c).ordered (st.pos e)
      cases hs : AVLTree.successor (st.pos e) (st.fwd c) with
      | none =>
        rw [hs] at hsuc
        simp only [Option.bind_none]
        symm
        rw [← hLe, listSucc_eq_none_iff s.nodup hidx]
        intro j hj hlt hcj
        have hmem : st.pos s.elems[j] ∈
            (AVLTree.elements (st.fwd c)).filter (st.pos e < ·) := by
          rw [Finset.mem_filter, hr.fwd_elems c]
          refine ⟨Finset.mem_image.mpr ⟨s.elems[j],
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hcj⟩, rfl⟩, ?_⟩
          have := hr.pos_mono idx j hidx hj hlt; rwa [hLe] at this
        rw [hsuc] at hmem; exact absurd hmem (Finset.notMem_empty _)
      | some r =>
        rw [hs] at hsuc
        obtain ⟨hrmem, hrmin⟩ := hsuc
        obtain ⟨hr_fwd, hr_gt⟩ := Finset.mem_filter.mp hrmem
        rw [hr.fwd_elems c] at hr_fwd
        obtain ⟨a, ha_f, rfl⟩ := Finset.mem_image.mp hr_fwd
        obtain ⟨ha_L, ha_c⟩ := Finset.mem_filter.mp ha_f
        rw [List.mem_toFinset] at ha_L
        simp only [Option.bind_some, hr.byPos_pos a ha_L]
        symm
        rw [← hLe, listSucc_eq_some_iff s.nodup hidx]
        obtain ⟨j, hjL, hja⟩ := List.getElem_of_mem ha_L
        have hidx_lt : idx < j := by
          by_contra hge
          rcases eq_or_lt_of_le (show j ≤ idx by omega) with rfl | hgt
          · rw [hLe] at hja; subst hja; linarith
          · have := hr.pos_mono j idx hjL hidx hgt; rw [hLe, hja] at this; linarith
        refine ⟨j, hjL, hidx_lt, hja, ha_c, fun k hk hlt hkc ↦ ?_⟩
        by_contra hgt_k
        have hlt_k : k < j := by omega
        have hle_r := hrmin (st.pos s.elems[k]) (by
          rw [Finset.mem_filter, hr.fwd_elems c]
          refine ⟨Finset.mem_image.mpr ⟨s.elems[k],
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hkc⟩, rfl⟩, ?_⟩
          have := hr.pos_mono idx k hidx hk hlt; rwa [hLe] at this)
        have hlt_kj := hr.pos_mono k j hk hjL hlt_k
        rw [hja] at hlt_kj; linarith

/-- **Lemma 5(3)** (`lem:colored_pred`, `main.tex:617-625`):
for any general ordered alphabet `[LinearOrder σ]`, `avlColoredPredImpl` supports all six colored
predecessor operations in `O(log m)` AVL node visits per operation (specifically
`≤ (1 + |C(e)|) * 8 * Nat.log 2 (m + 1)` on `delete e`, hence `≤ 16 * Nat.log 2 (m + 1)` whenever
`|C(e)| ≤ 1`, and `≤ 8 * Nat.log 2 (m + 1)` on all other five operations) and `≤ 3 * m = O(m)`
total tree nodes (`AVLColoredPredRep.totalNodes_le`). -/
theorem lemma5_part3_coloredPred_bound :
    Bound (avlColoredPredImpl (ι := ι) (σ := σ)) id
      (fun s o ↦
        (match o with | .delete e => 1 + (s.colors e).card | _ => 1) *
          (8 * Nat.log 2 (s.totalSize + 1))) := by
  intro s st o a st' cost hr hv he
  have hcost : cost = (avlColoredPredStep st o).trace := (congrArg StepResult.trace he).symm
  rw [hcost]
  have hcards := hr.cards_le_totalSize
  have hm_log : st.master.cachedHeight ≤ 2 * Nat.log 2 (s.totalSize + 1) :=
    hr.master_valid.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right hcards.1 1)))
  have hac_log : st.activeColors.cachedHeight ≤ 2 * Nat.log 2 (s.totalSize + 1) :=
    hr.active_valid.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right hcards.2.1 1)))
  have hfwd_log : ∀ c, (st.fwd c).cachedHeight ≤ 2 * Nat.log 2 (s.totalSize + 1) := fun c ↦
    (hr.fwd_valid c).cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right (hcards.2.2.1 c) 1)))
  have hrev_log : ∀ c, (st.rev c).cachedHeight ≤ 2 * Nat.log 2 (s.totalSize + 1) := fun c ↦
    (hr.rev_valid c).cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right (hcards.2.2.2 c) 1)))
  cases o with
  | insertAfter prev new =>
    simp only [avlColoredPredStep, id_eq, Nat.one_mul]
    have h2 := AVLTree.searchVisits_le_cachedHeight hr.master_valid.heightConsistent
    cases prev with
    | none =>
      have h1 := AVLTree.minimumVisits_le_cachedHeight hr.master_valid.heightConsistent
      cases AVLTree.minimum st.master with
      | none => dsimp only; have := h2 0; omega
      | some q₀ => dsimp only; have := h2 (q₀ - 1); omega
    | some p =>
      have h1 := AVLTree.successorVisits_le_cachedHeight
        hr.master_valid.heightConsistent (st.pos p)
      cases hs : AVLTree.successor (st.pos p) st.master with
      | none => simp only [hs]; have := h2 (st.pos p + 1); omega
      | some qn => simp only [hs]; have := h2 ((st.pos p + qn) / 2); omega
  | delete e =>
    have he' : e ∈ s.elems := hv
    simp only [avlColoredPredStep, id_eq]
    have hun := avlUncolorList_spec hr he' (st.elemColors e)
      (hr.elemColors_nodup e he') (hr.elemColors_eq e he')
    have hlen_ec : (st.elemColors e).length = (s.colors e).card := by
      rw [← hr.elemColors_eq e he', List.toFinset_card_of_nodup (hr.elemColors_nodup e he')]
    have her := AVLTree.eraseVisits_le_cachedHeight hr.master_valid.heightConsistent (st.pos e)
    have hcost_un : (avlUncolorList st (st.pos e) (st.elemColors e)).2.2.2 ≤
        (s.colors e).card * (8 * Nat.log 2 (s.totalSize + 1)) := by
      rw [← hlen_ec]; exact hun.2.2.2.2.2.2
    change (avlUncolorList st (st.pos e) (st.elemColors e)).2.2.2 +
        AVLTree.eraseVisits (st.pos e) st.master ≤
      (1 + (s.colors e).card) * (8 * Nat.log 2 (s.totalSize + 1))
    rw [Nat.add_mul, Nat.one_mul]
    omega
  | color e c =>
    simp only [avlColoredPredStep, id_eq, Nat.one_mul]
    have h1 := AVLTree.searchVisits_le_cachedHeight hr.active_valid.heightConsistent c
    have h2 := AVLTree.searchVisits_le_cachedHeight (hr.fwd_valid c).heightConsistent (st.pos e)
    have h3 := AVLTree.searchVisits_le_cachedHeight (hr.rev_valid c).heightConsistent (- st.pos e)
    have := hfwd_log c; have := hrev_log c; omega
  | uncolor e c =>
    have he' : e ∈ s.elems := hv
    simp only [avlColoredPredStep, id_eq, Nat.one_mul]
    exact (avlUncolorOne_spec hr he' c).2.2.2.2.2.2
  | pred e c =>
    simp only [avlColoredPredStep, id_eq, Nat.one_mul]
    have h1 := AVLTree.searchVisits_le_cachedHeight hr.active_valid.heightConsistent c
    have h2 := AVLTree.successorVisits_le_cachedHeight
      (hr.rev_valid c).heightConsistent (- st.pos e)
    have := hrev_log c; omega
  | succ e c =>
    simp only [avlColoredPredStep, id_eq, Nat.one_mul]
    have h1 := AVLTree.searchVisits_le_cachedHeight hr.active_valid.heightConsistent c
    have h2 := AVLTree.successorVisits_le_cachedHeight
      (hr.fwd_valid c).heightConsistent (st.pos e)
    have := hfwd_log c; omega

/-- Incremental restriction of `avlColoredPredStep` to `IncrColoredPredOp`. -/
@[expose] def avlIncrColoredPredStep (st : AVLColoredPredState ι σ)
    (o : IncrColoredPredOp ι σ) : StepResult (AVLColoredPredState ι σ) ℕ o.Result :=
  avlColoredPredStep st o.toFull

/-- Incremental realization of `incrColoredPredecessorSpec` (Lemma 5(3) incremental variant). -/
@[expose] def avlIncrColoredPredImpl :
    StateTransitionImpl (incrColoredPredecessorSpec ι σ)
      (Execution.ofStep (avlIncrColoredPredStep (ι := ι) (σ := σ))) :=
  StateTransitionImpl.ofStep (D := incrColoredPredecessorSpec ι σ)
    AVLColoredPredRep avlIncrColoredPredStep fun {s st} o hr hv ↦ by
    have h := (avlColoredPredImpl (ι := ι) (σ := σ)).correct hr hv
      (by rfl : Execution.ofStep (S := (coloredPredecessorSpec ι σ).signature)
        (avlColoredPredStep (ι := ι) (σ := σ)) st o.toFull _ _ _)
    obtain ⟨s', hstep, hr'⟩ := h
    have heq := ((coloredPredecessorSpec ι σ).step_iff_stepFn s o.toFull s' _).mp hstep
    rcases Prod.mk.inj heq with ⟨rfl, hans⟩
    exact ⟨hans, hr'⟩

/-- Uniform `8 * Nat.log 2 (m + 1)` bound for the incremental AVL colored predecessor structure. -/
theorem lemma5_part3_incr_bound :
    Bound (avlIncrColoredPredImpl (ι := ι) (σ := σ)) id
      (fun s _ ↦ 8 * Nat.log 2 (s.totalSize + 1)) := by
  intro s st o a st' cost hr hv he
  have h := lemma5_part3_coloredPred_bound hr hv
    (show Execution.ofStep (S := (coloredPredecessorSpec ι σ).signature)
      (avlColoredPredStep (ι := ι) (σ := σ)) st o.toFull a st' cost from he)
  cases o <;> simpa using h

/-- Non-vacuity witness for Lemma 5(3): inserts 3 ordered elements, colors them with `Fin 3`,
queries `pred` and `succ`, deletes an element, and verifies exact answers and linear space. -/
theorem lemma5_part3_nonvacuity_witness :
    let st0 : AVLColoredPredState ℕ (Fin 3) := AVLColoredPredState.empty
    let s1 := avlColoredPredStep st0 (.insertAfter none 10)
    let s2 := avlColoredPredStep s1.state (.insertAfter (some 10) 20)
    let s3 := avlColoredPredStep s2.state (.insertAfter (some 10) 15)
    let s4 := avlColoredPredStep s3.state (.color 10 1)
    let s5 := avlColoredPredStep s4.state (.color 20 1)
    let q1 := avlColoredPredStep s5.state (.pred 15 1)
    let q2 := avlColoredPredStep q1.state (.succ 15 1)
    let s6 := avlColoredPredStep q2.state (.delete 10)
    let q3 := avlColoredPredStep s6.state (.pred 15 1)
    q1.answer = some 10 ∧ q2.answer = some 20 ∧ q3.answer = none ∧ s6.state.totalNodes ≤ 9 := by
  have h0 : AVLColoredPredRep (ColoredListState.empty (ι := ℕ) (σ := Fin 3))
      AVLColoredPredState.empty := avlColoredPredRep_empty
  have hstep : ∀ {s : ColoredListState ℕ (Fin 3)} {st : AVLColoredPredState ℕ (Fin 3)}
      (o : ColoredPredOp ℕ (Fin 3)),
      AVLColoredPredRep s st → coloredPredValid s o →
      (avlColoredPredStep st o).answer = (coloredPredStepFn s o).2 ∧
        AVLColoredPredRep (coloredPredStepFn s o).1 (avlColoredPredStep st o).state := by
    intro s st o hr hv
    have h := (avlColoredPredImpl (ι := ℕ) (σ := Fin 3)).correct hr hv
      (by rfl : Execution.ofStep (S := (coloredPredecessorSpec ℕ (Fin 3)).signature)
        (avlColoredPredStep (ι := ℕ) (σ := Fin 3)) st o _ _ _)
    obtain ⟨s', hs', hr'⟩ := h
    rcases Prod.mk.inj hs' with ⟨rfl, ha⟩
    exact ⟨ha, hr'⟩
  have h1 := hstep (.insertAfter none 10) h0 ⟨by simp, by simp⟩
  have h2 := hstep (.insertAfter (some 10) 20) h1.2
    ⟨by simp, fun p hp ↦ by cases hp; simp⟩
  have h3 := hstep (.insertAfter (some 10) 15) h2.2
    ⟨by simp, fun p hp ↦ by cases hp; simp⟩
  have h4 := hstep (.color 10 1) h3.2 (by simp)
  have h5 := hstep (.color 20 1) h4.2 (by simp)
  have hq1 := hstep (.pred 15 1) h5.2 (by simp)
  have hq2 := hstep (.succ 15 1) hq1.2 (by simp)
  have h6 := hstep (.delete 10) hq2.2 (by simp)
  have hq3 := hstep (.pred 15 1) h6.2 (by simp)
  have hsp := h6.2.totalNodes_le
  have hsz : (coloredPredStepFn (coloredPredStepFn (coloredPredStepFn (coloredPredStepFn
      (coloredPredStepFn (coloredPredStepFn (coloredPredStepFn (coloredPredStepFn
        (ColoredListState.empty (ι := ℕ) (σ := Fin 3))
        (.insertAfter none 10)).1 (.insertAfter (some 10) 20)).1
        (.insertAfter (some 10) 15)).1 (.color 10 1)).1 (.color 20 1)).1
        (.pred 15 1)).1 (.succ 15 1)).1 (.delete 10)).1.totalSize = 3 := by
    simp [ColoredListState.totalSize_eq_add]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hq1.1]; simp [listPred_eq_getLast?]
  · rw [hq2.1]; simp [listSucc_eq_head?]
  · rw [hq3.1]; simp [listPred_eq_getLast?]
  · rw [hsz] at hsp; omega

end Lemma5Part3AVL

end Papers.arxiv_2601_16485
