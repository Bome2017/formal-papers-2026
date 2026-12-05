module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keigo Oka, "Counting Linear Extensions
   Faster than $2^n$", arXiv:2608.19505, https://arxiv.org/abs/2608.19505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19505.Defs
public import Papers.arxiv_2608_19505.ChainPartition
public import Papers.arxiv_2608_19505.LayeredDP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import Papers.arxiv_2608_19505.MaxAntichainTM
import Papers.arxiv_2608_19505.RadixMerge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branch 1: Layered Order-Ideal Dynamic Programming on Multi-Tape TMs

This module implements Branch 1 of the algorithm in `main.tex`
(Section 2 and Section 5, $k \ge 0.198 n$): computing $e(P)$ by dynamic programming over the
order-ideal lattice $\mathcal{O}(P)$ layer by layer using the streaming layered-DP engine from
`LayeredDP.lean`.

## Main definitions

* `idealBits`: bit-vector indicator of a subset $I \subseteq P.\mathrm{Elem}$ of length `P.n`.
* `expandBranch1`: one-element extension step emitting all order-ideal successors $I \cup \{v\}$
  with $v \notin I$ and all strict predecessors of $v$ in $I$.
* `branch1Layer`: the $m$-th DP layer of order ideals of cardinality $m$.
* `countBranch1`: Branch 1 linear-extension counter `FinitePoset → ℕ`.

## Main results

* `countBranch1_eq`: `countBranch1 P = P.numLinearExtensions` for every `FinitePoset`.
* `countBranch1_inO`: multi-tape TM time and space bound
  $O((|\mathcal{O}(P)| + 1) \cdot (n + 1)^D)$.
-/

public section

namespace Papers.arxiv_2608_19505

open Turing.MultiTapeTM

section Branch1

/-- Indicator bit vector of a finite subset `I ⊆ P.Elem` of length `P.n`. -/
def idealBits (P : FinitePoset) (I : Finset P.Elem) : List Bool :=
  (List.finRange P.n).map fun i => decide ((⟨i⟩ : P.Elem) ∈ I)

/-- Length of `idealBits P I` is `P.n`. -/
theorem length_idealBits (P : FinitePoset) (I : Finset P.Elem) :
    (idealBits P I).length = P.n := by
  simp [idealBits]

/-- Bit lookup in `idealBits P I` recovers membership in `I`. -/
theorem idealBits_getD (P : FinitePoset) (I : Finset P.Elem) (x : P.Elem) :
    (idealBits P I).getD x.val.val false = decide (x ∈ I) := by
  unfold idealBits
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [x.val.isLt]), Option.getD_some]
  simp only [List.getElem_map, List.getElem_finRange]
  cases x; rfl

/-- `idealBits P` is injective on `Finset P.Elem`. -/
theorem idealBits_injective (P : FinitePoset) : Function.Injective (idealBits P) := by
  intro I₁ I₂ h
  ext x
  have hget : (idealBits P I₁).getD x.val.val false = (idealBits P I₂).getD x.val.val false := by
    rw [h]
  rw [idealBits_getD, idealBits_getD] at hget
  constructor
  · intro hx; exact of_decide_eq_true (hget ▸ decide_eq_true hx)
  · intro hx; exact of_decide_eq_true (hget.symm ▸ decide_eq_true hx)

/-- The indicator of the empty ideal is `List.replicate P.n false`. -/
theorem idealBits_empty (P : FinitePoset) :
    idealBits P ∅ = List.replicate P.n false := by
  apply List.ext_getElem
  · simp [idealBits]
  · intro i hi _
    simp [idealBits]

/-- Setting bit `x.val.val` to `true` in `idealBits P I` yields `idealBits P (insert x I)`. -/
theorem idealBits_insert (P : FinitePoset) (I : Finset P.Elem) (x : P.Elem) :
    idealBits P (insert x I) =
      (List.range P.n).map fun j =>
        if j == x.val.val then true else (idealBits P I).getD j false := by
  apply List.ext_getElem
  · simp [idealBits]
  · intro j hj _
    have hjn : j < P.n := by simpa [idealBits] using hj
    let y : P.Elem := ⟨⟨j, hjn⟩⟩
    simp only [idealBits, List.getElem_map, List.getElem_finRange, List.getElem_range]
    have hget : ((List.finRange P.n).map fun i => decide ((⟨i⟩ : P.Elem) ∈ I)).getD j false =
        decide (y ∈ I) := idealBits_getD P I y
    rw [hget]
    by_cases hjeq : j = x.val.val
    · have hyx : y = x := by
        cases x with | mk xv =>
        cases xv with | mk v hv =>
        simp only [y] at hjeq ⊢
        subst hjeq; rfl
      subst hyx
      simp [y]
    · have hyx : y ≠ x := fun h => hjeq (by rw [← h])
      have hbeq : (j == x.val.val) = false := by simp [hjeq]
      simp [y, hbeq, Finset.mem_insert, hyx]

/-- One-element ideal extension step: given adjacency matrix `M` and entry `(I, w)`, emit
`(I ∪ {i}, w)` for every element `i ∉ I` whose strict predecessors all lie in `I`. -/
def expandBranch1 (p : List (List Bool) × Entry) : List Entry :=
  let M := p.1
  let n := M.length
  let I := p.2.1
  let w := p.2.2
  ((List.range n).filter fun i =>
    !I.getD i false &&
    (List.range n).all fun j => !(M.getD j []).getD i false || I.getD j false).map fun i =>
      ((List.range n).map fun j => if j == i then true else I.getD j false, w)

/-- Every entry emitted by `expandBranch1` has key length `M.length` and preserves weight. -/
theorem expandBranch1_mem_props {M : List (List Bool)} {e e' : Entry}
    (he' : e' ∈ expandBranch1 (M, e)) : e'.1.length = M.length ∧ e'.2 = e.2 := by
  simp only [expandBranch1, List.mem_map] at he'
  obtain ⟨i, _, rfl⟩ := he'
  simp

/-- `expandBranch1` emits at most `M.length` entries from any state. -/
theorem length_expandBranch1_le (M : List (List Bool)) (e : Entry) :
    (expandBranch1 (M, e)).length ≤ M.length := by
  simp only [expandBranch1, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- `expandBranch1` is computable in polynomial time on a multi-tape TM. -/
theorem expandBranch1_polyTime :
    ComputableInPolyTime expandBranch1
      (encPair (encList encBits) encEntry) (encList encEntry) := by
  let encIn := encPair (encList encBits) encEntry
  have hM : ComputableInPolyTime (fun p : List (List Bool) × Entry => p.1)
      encIn (encList encBits) := by fun_prop
  have hn : ComputableInPolyTime (fun p : List (List Bool) × Entry => p.1.length)
      encIn encUnary := by fun_prop
  have hI : ComputableInPolyTime (fun p : List (List Bool) × Entry => p.2.1)
      encIn encBits :=
    (ComputableInPolyTime.fst encBits encNat).comp
      (ComputableInPolyTime.snd (encList encBits) encEntry)
  have hw : ComputableInPolyTime (fun p : List (List Bool) × Entry => p.2.2)
      encIn encNat :=
    (ComputableInPolyTime.snd encBits encNat).comp
      (ComputableInPolyTime.snd (encList encBits) encEntry)
  have hRange : ComputableInPolyTime (fun p : List (List Bool) × Entry => List.range p.1.length)
      encIn (encList encUnary) := ComputableInPolyTime.range.comp hn
  have hPred : ComputableInPolyTime
      (fun q : (List (List Bool) × Entry) × ℕ =>
        !q.1.2.1.getD q.2 false &&
        (List.range q.1.1.length).all fun j =>
          !(q.1.1.getD j []).getD q.2 false || q.1.2.1.getD j false)
      (encPair encIn encUnary) encBool := by
    let encQ := encPair encIn encUnary
    have hI' : ComputableInPolyTime (fun q : (List (List Bool) × Entry) × ℕ => q.1.2.1)
        encQ encBits := hI.comp (ComputableInPolyTime.fst encIn encUnary)
    have hM' : ComputableInPolyTime (fun q : (List (List Bool) × Entry) × ℕ => q.1.1)
        encQ (encList encBits) := hM.comp (ComputableInPolyTime.fst encIn encUnary)
    have hRange' : ComputableInPolyTime
        (fun q : (List (List Bool) × Entry) × ℕ => List.range q.1.1.length)
        encQ (encList encUnary) := hRange.comp (ComputableInPolyTime.fst encIn encUnary)
    have hNotIn : ComputableInPolyTime
        (fun q : (List (List Bool) × Entry) × ℕ => !q.1.2.1.getD q.2 false)
        encQ encBool :=
      ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsGetDWithInput hI' (ComputableInPolyTime.snd encIn encUnary) false)
    have hAll : ComputableInPolyTime
        (fun q : (List (List Bool) × Entry) × ℕ =>
          (List.range q.1.1.length).all fun j =>
            !(q.1.1.getD j []).getD q.2 false || q.1.2.1.getD j false)
        encQ encBool := by
      refine ComputableInPolyTime.allWithInput hRange' ?_
      let encR := encPair encQ encUnary
      have hM'' : ComputableInPolyTime
          (fun r : ((List (List Bool) × Entry) × ℕ) × ℕ => r.1.1.1)
          encR (encList encBits) := hM'.comp (ComputableInPolyTime.fst encQ encUnary)
      have hI'' : ComputableInPolyTime
          (fun r : ((List (List Bool) × Entry) × ℕ) × ℕ => r.1.1.2.1)
          encR encBits := hI'.comp (ComputableInPolyTime.fst encQ encUnary)
      have hi'' : ComputableInPolyTime
          (fun r : ((List (List Bool) × Entry) × ℕ) × ℕ => r.1.2)
          encR encUnary :=
        (ComputableInPolyTime.snd encIn encUnary).comp (ComputableInPolyTime.fst encQ encUnary)
      have hj'' : ComputableInPolyTime
          (fun r : ((List (List Bool) × Entry) × ℕ) × ℕ => r.2)
          encR encUnary := ComputableInPolyTime.snd encQ encUnary
      have hRow : ComputableInPolyTime
          (fun r : ((List (List Bool) × Entry) × ℕ) × ℕ => r.1.1.1.getD r.2 [])
          encR encBits :=
        (ComputableInPolyTime.listGetD (encA := encBits) []).comp (hM''.prod hj'')
      have hEdge : ComputableInPolyTime
          (fun r : ((List (List Bool) × Entry) × ℕ) × ℕ => (r.1.1.1.getD r.2 []).getD r.1.2 false)
          encR encBool := ComputableInPolyTime.bitsGetDWithInput hRow hi'' false
      have hMemJ : ComputableInPolyTime
          (fun r : ((List (List Bool) × Entry) × ℕ) × ℕ => r.1.1.2.1.getD r.2 false)
          encR encBool := ComputableInPolyTime.bitsGetDWithInput hI'' hj'' false
      exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hEdge) hMemJ
    exact ComputableInPolyTime.bool_and' hNotIn hAll
  have hFilt : ComputableInPolyTime
      (fun p : List (List Bool) × Entry =>
        (List.range p.1.length).filter fun i =>
          !p.2.1.getD i false &&
          (List.range p.1.length).all fun j =>
            !(p.1.getD j []).getD i false || p.2.1.getD j false)
      encIn (encList encUnary) :=
    ComputableInPolyTime.filterWithInput hRange hPred
  refine ComputableInPolyTime.mapWithInput hFilt ?_
  let encQ := encPair encIn encUnary
  have hRange' : ComputableInPolyTime
      (fun q : (List (List Bool) × Entry) × ℕ => List.range q.1.1.length)
      encQ (encList encUnary) := hRange.comp (ComputableInPolyTime.fst encIn encUnary)
  have hI' : ComputableInPolyTime (fun q : (List (List Bool) × Entry) × ℕ => q.1.2.1)
      encQ encBits := hI.comp (ComputableInPolyTime.fst encIn encUnary)
  have hw' : ComputableInPolyTime (fun q : (List (List Bool) × Entry) × ℕ => q.1.2.2)
      encQ encNat := hw.comp (ComputableInPolyTime.fst encIn encUnary)
  have hNewBits : ComputableInPolyTime
      (fun q : (List (List Bool) × Entry) × ℕ =>
        (List.range q.1.1.length).map fun j =>
          if j == q.2 then true else q.1.2.1.getD j false)
      encQ encBits := by
    refine ComputableInPolyTime.mapToBitsWithInput hRange' ?_
    let encR := encPair encQ encUnary
    have hi'' : ComputableInPolyTime
        (fun r : ((List (List Bool) × Entry) × ℕ) × ℕ => r.1.2)
        encR encUnary :=
      (ComputableInPolyTime.snd encIn encUnary).comp (ComputableInPolyTime.fst encQ encUnary)
    have hj'' : ComputableInPolyTime
        (fun r : ((List (List Bool) × Entry) × ℕ) × ℕ => r.2)
        encR encUnary := ComputableInPolyTime.snd encQ encUnary
    have hI'' : ComputableInPolyTime
        (fun r : ((List (List Bool) × Entry) × ℕ) × ℕ => r.1.1.2.1)
        encR encBits := hI'.comp (ComputableInPolyTime.fst encQ encUnary)
    have hEq : ComputableInPolyTime
        (fun r : ((List (List Bool) × Entry) × ℕ) × ℕ => r.2 == r.1.2)
        encR encBool := ComputableInPolyTime.beq hj'' hi''
    have hOld : ComputableInPolyTime
        (fun r : ((List (List Bool) × Entry) × ℕ) × ℕ => r.1.1.2.1.getD r.2 false)
        encR encBool := ComputableInPolyTime.bitsGetDWithInput hI'' hj'' false
    exact ComputableInPolyTime.ite hEq (ComputableInPolyTime.const true) hOld
  exact hNewBits.prod hw'

/-- The `m`-th layer of the Branch 1 order-ideal layered DP. -/
def branch1Layer (P : FinitePoset) (m : ℕ) : List Entry :=
  layeredDP expandBranch1 m P.adjMatrix P.n [(List.replicate P.n false, 1)]

/-- Branch 1 linear-extension counter: iterate `P.n` layers of order-ideal DP and sum weights. -/
def countBranch1 (P : FinitePoset) : ℕ :=
  sumWeights (branch1Layer P P.n)

private theorem expandBranch1_pred_iff (P : FinitePoset) (I : Finset P.Elem) (x : P.Elem) :
    ((!((idealBits P I).getD x.val.val false) &&
      (List.range P.n).all fun j =>
        !((P.adjMatrix.getD j []).getD x.val.val false) || (idealBits P I).getD j false) = true) ↔
    (x ∉ I ∧ ∀ y : P.Elem, y < x → y ∈ I) := by
  rw [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, idealBits_getD]
  constructor
  · rintro ⟨hxnot, hall⟩
    refine ⟨by simpa [decide_eq_false_iff_not] using hxnot, fun y hyx => ?_⟩
    have hmem : y.val.val ∈ List.range P.n := List.mem_range.mpr y.val.isLt
    have h := hall y.val.val hmem
    rw [P.adjMatrix_getD y.val x.val, idealBits_getD] at h
    have hlt : P.lt (y.val, x.val) = true := (P.elem_lt_iff y x).mp hyx
    simp only [hlt, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
    exact h
  · rintro ⟨hxnot, hall⟩
    refine ⟨by simpa [decide_eq_false_iff_not] using hxnot, fun j hj => ?_⟩
    have hjn : j < P.n := List.mem_range.mp hj
    let y : P.Elem := ⟨⟨j, hjn⟩⟩
    rw [P.adjMatrix_getD y.val x.val]
    change (!P.lt (y.val, x.val) || (idealBits P I).getD y.val.val false) = true
    rw [idealBits_getD]
    by_cases hlt : P.lt (y.val, x.val) = true
    · have hyx : y < x := (P.elem_lt_iff y x).mpr hlt
      simp [hlt, hall y hyx]
    · have hf : P.lt (y.val, x.val) = false := Bool.eq_false_iff.mpr hlt
      simp [hf]

private theorem listWeight_expandBranch1_eq (P : FinitePoset) (I : Finset P.Elem)
    (w : ℕ) (k : List Bool) :
    listWeight (expandBranch1 (P.adjMatrix, (idealBits P I, w))) k =
      if ∃ x : P.Elem, x ∉ I ∧ (∀ y : P.Elem, y < x → y ∈ I) ∧ idealBits P (insert x I) = k then w
      else 0 := by
  let filt := (List.range P.n).filter fun i =>
    !((idealBits P I).getD i false) &&
    (List.range P.n).all fun j =>
      !((P.adjMatrix.getD j []).getD i false) || (idealBits P I).getD j false
  have hExp : expandBranch1 (P.adjMatrix, (idealBits P I, w)) =
      filt.map fun i =>
        ((List.range P.n).map fun j =>
          if j == i then true else (idealBits P I).getD j false, w) := by
    simp [expandBranch1, filt]
  have hFiltNodup : filt.Nodup := (List.nodup_range).filter _
  have hFiltLt : ∀ i ∈ filt, i < P.n := fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1
  have hMapInj : ∀ i₁ ∈ filt, ∀ i₂ ∈ filt,
      ((List.range P.n).map fun j =>
        if j == i₁ then true else (idealBits P I).getD j false) =
      ((List.range P.n).map fun j =>
        if j == i₂ then true else (idealBits P I).getD j false) → i₁ = i₂ := by
    intro i₁ hi₁ i₂ hi₂ heq
    let x₁ : P.Elem := ⟨⟨i₁, hFiltLt i₁ hi₁⟩⟩
    let x₂ : P.Elem := ⟨⟨i₂, hFiltLt i₂ hi₂⟩⟩
    have h1 := (expandBranch1_pred_iff P I x₁).mp (List.mem_filter.mp hi₁).2
    have h2 := (expandBranch1_pred_iff P I x₂).mp (List.mem_filter.mp hi₂).2
    rw [← idealBits_insert P I x₁, ← idealBits_insert P I x₂] at heq
    have hins : insert x₁ I = insert x₂ I := idealBits_injective P heq
    have hx1 : x₁ ∈ insert x₂ I := hins ▸ Finset.mem_insert_self x₁ I
    have hx1eq : x₁ = x₂ := (Finset.mem_insert.mp hx1).resolve_right h1.1
    exact congrArg (fun x : P.Elem => x.val.val) hx1eq
  have hWt : ∀ l : List ℕ, l.Nodup → (∀ i ∈ l, i ∈ filt) →
      listWeight (l.map fun i =>
        ((List.range P.n).map fun j =>
          if j == i then true else (idealBits P I).getD j false, w)) k =
      if ∃ i ∈ l, ((List.range P.n).map fun j =>
        if j == i then true else (idealBits P I).getD j false) = k then w else 0 := by
    intro l hnd hsub
    induction l with
    | nil => simp [listWeight_nil]
    | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      have haF : a ∈ filt := hsub a List.mem_cons_self
      have hrestF : ∀ i ∈ rest, i ∈ filt := fun i hi => hsub i (List.mem_cons_of_mem _ hi)
      rw [List.map_cons, listWeight_cons, ih hnd.2 hrestF]
      by_cases haEq : ((List.range P.n).map fun j =>
          if j == a then true else (idealBits P I).getD j false) = k
      · have hnotRest : ¬ ∃ i ∈ rest, ((List.range P.n).map fun j =>
            if j == i then true else (idealBits P I).getD j false) = k := by
          rintro ⟨i, hi, hiEq⟩
          exact hnd.1 (hMapInj a haF i (hrestF i hi) (haEq.trans hiEq.symm) ▸ hi)
        have hex : ∃ i ∈ a :: rest, ((List.range P.n).map fun j =>
            if j == i then true else (idealBits P I).getD j false) = k :=
          ⟨a, List.mem_cons_self, haEq⟩
        rw [ite_eq_left_iff.mpr fun h => (h haEq).elim,
          ite_eq_right_iff.mpr fun h => (hnotRest h).elim,
          ite_eq_left_iff.mpr fun h => (h hex).elim, Nat.add_zero]
      · rw [ite_eq_right_iff.mpr fun h => (haEq h).elim, Nat.zero_add]
        have hiff : (∃ i ∈ rest, ((List.range P.n).map fun j =>
            if j == i then true else (idealBits P I).getD j false) = k) ↔
            (∃ i ∈ a :: rest, ((List.range P.n).map fun j =>
            if j == i then true else (idealBits P I).getD j false) = k) := by
          constructor
          · rintro ⟨i, hi, hiEq⟩; exact ⟨i, List.mem_cons_of_mem _ hi, hiEq⟩
          · rintro ⟨i, hi, hiEq⟩
            rcases List.mem_cons.mp hi with rfl | hmem
            · exact (haEq hiEq).elim
            · exact ⟨i, hmem, hiEq⟩
        by_cases hr : ∃ i ∈ rest, ((List.range P.n).map fun j =>
            if j == i then true else (idealBits P I).getD j false) = k
        · rw [ite_eq_left_iff.mpr fun h => (h hr).elim,
            ite_eq_left_iff.mpr fun h => (h (hiff.mp hr)).elim]
        · rw [ite_eq_right_iff.mpr fun h => (hr h).elim,
            ite_eq_right_iff.mpr fun h => (hr (hiff.mpr h)).elim]
  rw [hExp, hWt filt hFiltNodup (fun _ h => h)]
  have hExIff : (∃ i ∈ filt, ((List.range P.n).map fun j =>
      if j == i then true else (idealBits P I).getD j false) = k) ↔
      (∃ x : P.Elem, x ∉ I ∧ (∀ y : P.Elem, y < x → y ∈ I) ∧ idealBits P (insert x I) = k) := by
    constructor
    · rintro ⟨i, hi, hiEq⟩
      let x : P.Elem := ⟨⟨i, hFiltLt i hi⟩⟩
      have hx := (expandBranch1_pred_iff P I x).mp (List.mem_filter.mp hi).2
      refine ⟨x, hx.1, hx.2, ?_⟩
      rw [idealBits_insert]
      exact hiEq
    · rintro ⟨x, hxnot, hall, hxEq⟩
      refine ⟨x.val.val, List.mem_filter.mpr ⟨List.mem_range.mpr x.val.isLt,
        (expandBranch1_pred_iff P I x).mpr ⟨hxnot, hall⟩⟩, ?_⟩
      rwa [idealBits_insert] at hxEq
  by_cases h : ∃ x : P.Elem, x ∉ I ∧ (∀ y : P.Elem, y < x → y ∈ I) ∧ idealBits P (insert x I) = k
  · rw [ite_eq_left_iff.mpr fun hn => (hn (hExIff.mpr h)).elim,
      ite_eq_left_iff.mpr fun hn => (hn h).elim]
  · rw [ite_eq_right_iff.mpr fun hp => (h (hExIff.mp hp)).elim,
      ite_eq_right_iff.mpr fun hp => (h hp).elim]

private theorem numLinearExtensionsSub_le_factorial {V : Type*} [PartialOrder V]
    (I : Finset V) : numLinearExtensionsSub I ≤ I.card.factorial := by
  classical
  have haux : ∀ m : ℕ, ∀ S : Finset V, S.card = m → numLinearExtensionsSub S ≤ m.factorial := by
    intro m
    induction m with
    | zero =>
      intro S hS
      have hEmpty : S = ∅ := Finset.card_eq_zero.mp hS
      subst hEmpty
      simp [numLinearExtensionsSub_empty]
    | succ m ih =>
      intro S hS
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      rw [numLinearExtensionsSub_eq_sum_maximal hne]
      have hle : ∑ v ∈ maximalElems S, numLinearExtensionsSub (S.erase v) ≤
          ∑ _v ∈ maximalElems S, m.factorial := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hvS : v ∈ S := (mem_maximalElems.mp hv).1
        exact ih (S.erase v) (by rw [Finset.card_erase_of_mem hvS, hS]; omega)
      have hcard : (maximalElems S).card ≤ m + 1 := by
        rw [← hS]
        exact Finset.card_le_card fun v hv => (mem_maximalElems.mp hv).1
      calc ∑ v ∈ maximalElems S, numLinearExtensionsSub (S.erase v)
          ≤ (maximalElems S).card * m.factorial := by simpa using hle
        _ ≤ (m + 1) * m.factorial := Nat.mul_le_mul_right _ hcard
        _ = (m + 1).factorial := (Nat.factorial_succ m).symm
  exact haux I.card I rfl

/-- Complete layer invariant for `branch1Layer P m`: the `m`-th layer has deduplicated order-ideal
keys of cardinality `m` with exact linear-extension weights `numLinearExtensionsSub I`. -/
theorem branch1Layer_invariant (P : FinitePoset) (m : ℕ) :
    let L := branch1Layer P m
    (L.map Prod.fst).Nodup ∧
    (∀ e ∈ L, 0 < e.2 ∧ e.1.length = P.n) ∧
    (∀ e ∈ L, ∃ I : Finset P.Elem,
      IsLowerSet (I : Set P.Elem) ∧ I.card = m ∧ e.1 = idealBits P I) ∧
    (∀ I : Finset P.Elem, IsLowerSet (I : Set P.Elem) → I.card = m →
      listWeight L (idealBits P I) = numLinearExtensionsSub I) := by
  induction m with
  | zero =>
    have hL : branch1Layer P 0 = [(List.replicate P.n false, 1)] := by
      unfold branch1Layer; exact layeredDP_zero _ _ _ _
    rw [hL]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro e he
      simp only [List.mem_singleton] at he
      subst he; simp
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      refine ⟨∅, by simp [IsLowerSet], by simp, (idealBits_empty P).symm⟩
    · intro I _ hcard
      have hE : I = ∅ := Finset.card_eq_zero.mp hcard
      subst hE
      rw [idealBits_empty, numLinearExtensionsSub_empty, listWeight_cons, listWeight_nil]
      simp
  | succ m ih =>
    obtain ⟨hnd, hpos, hmemIdeal, hwtIdeal⟩ := ih
    have hStep : branch1Layer P (m + 1) =
        dpLayerStep expandBranch1 P.adjMatrix P.n (branch1Layer P m) := by
      unfold branch1Layer
      exact layeredDP_succ _ _ _ _ _
    rw [hStep]
    have hlenExp : ∀ e ∈ branch1Layer P m, ∀ e' ∈ expandBranch1 (P.adjMatrix, e),
        e'.1.length = P.n := fun e _ e' he' => by
      simpa [FinitePoset.length_adjMatrix] using (expandBranch1_mem_props he').1
    obtain ⟨hwt', _, hnd', hpos', hmem'⟩ :=
      dpLayerStep_spec expandBranch1 P.adjMatrix P.n (branch1Layer P m) hlenExp
    refine ⟨hnd', hpos', ?_, ?_⟩
    · intro e' he'
      have hkeyMem : e'.1 ∈ (dpLayerStep expandBranch1 P.adjMatrix P.n (branch1Layer P m)).map
          Prod.fst := List.mem_map_of_mem he'
      have hsumPos : 0 < ((branch1Layer P m).map
          fun e => listWeight (expandBranch1 (P.adjMatrix, e)) e'.1).sum := (hmem' e'.1).mp hkeyMem
      have hexPos : ∃ e ∈ branch1Layer P m,
          0 < listWeight (expandBranch1 (P.adjMatrix, e)) e'.1 := by
        by_contra hall
        push Not at hall
        have hzero : ((branch1Layer P m).map
            fun e => listWeight (expandBranch1 (P.adjMatrix, e)) e'.1).sum = 0 := by
          rw [List.sum_eq_zero_iff]
          intro x hx
          rw [List.mem_map] at hx
          obtain ⟨e, he, rfl⟩ := hx
          exact Nat.le_zero.mp (hall e he)
        omega
      obtain ⟨e, he, hwtPos⟩ := hexPos
      obtain ⟨I, hIlow, hIcard, heKey⟩ := hmemIdeal e he
      have heEq : e = (idealBits P I, e.2) := Prod.ext heKey rfl
      rw [heEq, listWeight_expandBranch1_eq P I] at hwtPos
      split_ifs at hwtPos with hex
      · obtain ⟨x, hxnot, hall, hxBits⟩ := hex
        refine ⟨insert x I, (isLowerSet_insert_iff hIlow hxnot).mpr hall,
          by rw [Finset.card_insert_of_notMem hxnot, hIcard], hxBits.symm⟩
      · omega
    · intro I' hI'low hI'card
      rw [hwt' (idealBits P I')]
      have hI'ne : I'.Nonempty := Finset.card_pos.mp (by omega)
      rw [numLinearExtensionsSub_eq_sum_maximal hI'ne]
      -- Each entry `e ∈ branch1Layer P m` contributes `e.2` iff `e.1 = idealBits P (I'.erase v)`
      -- for some `v ∈ maximalElems I'`, and `0` otherwise.
      have hEntryVal : ∀ e ∈ branch1Layer P m,
          listWeight (expandBranch1 (P.adjMatrix, e)) (idealBits P I') =
            if ∃ v ∈ maximalElems I', e.1 = idealBits P (I'.erase v) then e.2 else 0 := by
        intro e he
        obtain ⟨I, hIlow, _, heKey⟩ := hmemIdeal e he
        have heEq : e = (idealBits P I, e.2) := Prod.ext heKey rfl
        rw [heEq, listWeight_expandBranch1_eq P I]
        have hiff : (∃ x : P.Elem, x ∉ I ∧ (∀ y : P.Elem, y < x → y ∈ I) ∧
            idealBits P (insert x I) = idealBits P I') ↔
            (∃ v ∈ maximalElems I', idealBits P I = idealBits P (I'.erase v)) := by
          constructor
          · rintro ⟨x, hxnot, _, hxBits⟩
            have hins : insert x I = I' := idealBits_injective P hxBits
            have hxMax : x ∈ maximalElems I' := by
              rw [mem_maximalElems]
              refine ⟨hins ▸ Finset.mem_insert_self x I, fun u hu hxu => ?_⟩
              rw [← hins, Finset.mem_insert] at hu
              rcases hu with rfl | huI
              · rfl
              · exact (hxnot (hIlow hxu huI)).elim
            refine ⟨x, hxMax, ?_⟩
            rw [← hins, Finset.erase_insert hxnot]
          · rintro ⟨v, hvMax, hBits⟩
            have hIeq : I = I'.erase v := idealBits_injective P hBits
            have hvI' : v ∈ I' := (mem_maximalElems.mp hvMax).1
            refine ⟨v, hIeq ▸ Finset.notMem_erase v I', fun y hyv => ?_, ?_⟩
            · rw [hIeq, Finset.mem_erase]
              exact ⟨hyv.ne, hI'low hyv.le hvI'⟩
            · rw [hIeq, Finset.insert_erase hvI']
        dsimp only
        by_cases h : ∃ v ∈ maximalElems I', idealBits P I = idealBits P (I'.erase v)
        · rw [ite_eq_left_iff.mpr fun hn => (hn (hiff.mpr h)).elim,
            ite_eq_left_iff.mpr fun hn => (hn h).elim]
        · rw [ite_eq_right_iff.mpr fun hp => (h (hiff.mp hp)).elim,
            ite_eq_right_iff.mpr fun hp => (h hp).elim]
      -- Rewrite the list sum via the Finset sum over `maximalElems I'`.
      have hKeyWeight : ∀ v ∈ maximalElems I',
          listWeight (branch1Layer P m) (idealBits P (I'.erase v)) =
            numLinearExtensionsSub (I'.erase v) := fun v hv =>
        hwtIdeal (I'.erase v) (isLowerSet_erase_of_mem_maximalElems hI'low hv)
          (by rw [Finset.card_erase_of_mem (mem_maximalElems.mp hv).1, hI'card]; omega)
      have hSumEq : ((branch1Layer P m).map
          fun e => listWeight (expandBranch1 (P.adjMatrix, e)) (idealBits P I')).sum =
          ∑ v ∈ maximalElems I', listWeight (branch1Layer P m) (idealBits P (I'.erase v)) := by
        have hStep1 : ((branch1Layer P m).map
            fun e => listWeight (expandBranch1 (P.adjMatrix, e)) (idealBits P I')).sum =
            ((branch1Layer P m).map fun e =>
              ∑ v ∈ maximalElems I', if e.1 = idealBits P (I'.erase v) then e.2 else 0).sum := by
          congr 1
          refine List.map_congr_left fun e he => ?_
          rw [hEntryVal e he]
          by_cases hex : ∃ v ∈ maximalElems I', e.1 = idealBits P (I'.erase v)
          · obtain ⟨v₀, hv₀, hv₀Eq⟩ := hex
            rw [ite_eq_left_iff.mpr fun hn => (hn ⟨v₀, hv₀, hv₀Eq⟩).elim]
            rw [Finset.sum_eq_single v₀]
            · simp [hv₀Eq]
            · intro v hv hne
              rw [ite_eq_right_iff]
              intro hvEq
              exfalso
              have hEraseEq : I'.erase v₀ = I'.erase v :=
                idealBits_injective P (hv₀Eq.symm.trans hvEq)
              have hvIn : v ∈ I'.erase v₀ :=
                Finset.mem_erase.mpr ⟨hne, (mem_maximalElems.mp hv).1⟩
              rw [hEraseEq] at hvIn
              exact Finset.notMem_erase v I' hvIn
            · intro hv₀not; exact (hv₀not hv₀).elim
          · rw [ite_eq_right_iff.mpr fun hp => (hex hp).elim]
            symm
            refine Finset.sum_eq_zero fun v hv =>
              ite_eq_right_iff.mpr fun hEq => (hex ⟨v, hv, hEq⟩).elim
        rw [hStep1]
        have hSwap : ∀ L : List Entry,
            (L.map fun e =>
              ∑ v ∈ maximalElems I', if e.1 = idealBits P (I'.erase v) then e.2 else 0).sum =
            ∑ v ∈ maximalElems I', listWeight L (idealBits P (I'.erase v)) := by
          intro L
          induction L with
          | nil => simp [listWeight_nil]
          | cons e rest ihL =>
            simp only [List.map_cons, List.sum_cons, listWeight_cons]
            rw [ihL, ← Finset.sum_add_distrib]
        exact hSwap (branch1Layer P m)
      rw [hSumEq]
      exact Finset.sum_congr rfl fun v hv => hKeyWeight v hv

/-- Layer size bound: every layer of Branch 1 contains at most `numOrderIdeals P.Elem` entries. -/
theorem length_branch1Layer_le (P : FinitePoset) (m : ℕ) :
    (branch1Layer P m).length ≤ numOrderIdeals P.Elem := by
  obtain ⟨hnd, _, hmemIdeal, _⟩ := branch1Layer_invariant P m
  have hlen : (branch1Layer P m).length = ((branch1Layer P m).map Prod.fst).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  rw [hlen, ← card_orderIdeals P.Elem]
  refine Finset.card_le_card_of_injOn
    (fun k => if h : ∃ I : Finset P.Elem, I ∈ orderIdeals P.Elem ∧ idealBits P I = k then
      Classical.choose h else ∅)
    (fun k hk => ?_) (fun k₁ hk₁ k₂ hk₂ heq => ?_)
  · rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hk
    obtain ⟨e, he, rfl⟩ := hk
    obtain ⟨I, hIlow, _, heKey⟩ := hmemIdeal e he
    have hex : ∃ J : Finset P.Elem, J ∈ orderIdeals P.Elem ∧ idealBits P J = e.1 :=
      ⟨I, mem_orderIdeals.mpr hIlow, heKey.symm⟩
    simp only [hex, ↓reduceDIte]
    exact (Classical.choose_spec hex).1
  · rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hk₁ hk₂
    obtain ⟨e₁, he₁, rfl⟩ := hk₁
    obtain ⟨e₂, he₂, rfl⟩ := hk₂
    obtain ⟨I₁, hI₁, _, hK₁⟩ := hmemIdeal e₁ he₁
    obtain ⟨I₂, hI₂, _, hK₂⟩ := hmemIdeal e₂ he₂
    have hex₁ : ∃ J : Finset P.Elem, J ∈ orderIdeals P.Elem ∧ idealBits P J = e₁.1 :=
      ⟨I₁, mem_orderIdeals.mpr hI₁, hK₁.symm⟩
    have hex₂ : ∃ J : Finset P.Elem, J ∈ orderIdeals P.Elem ∧ idealBits P J = e₂.1 :=
      ⟨I₂, mem_orderIdeals.mpr hI₂, hK₂.symm⟩
    simp only [hex₁, hex₂, ↓reduceDIte] at heq
    rw [← (Classical.choose_spec hex₁).2, ← (Classical.choose_spec hex₂).2, heq]

/-- Weight bound: every entry in any layer of Branch 1 has weight at most `P.n.factorial`. -/
theorem branch1Layer_weight_le (P : FinitePoset) (m : ℕ) {e : Entry}
    (he : e ∈ branch1Layer P m) : e.2 ≤ P.n.factorial := by
  obtain ⟨hnd, _, hmemIdeal, hwtIdeal⟩ := branch1Layer_invariant P m
  obtain ⟨I, hIlow, hIcard, heKey⟩ := hmemIdeal e he
  have heLe : e.2 ≤ listWeight (branch1Layer P m) e.1 := by
    rw [listWeight_eq]
    exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_filter.mpr ⟨he, by simp⟩))
  have hwtEq : listWeight (branch1Layer P m) e.1 = numLinearExtensionsSub I := by
    rw [heKey]; exact hwtIdeal I hIlow hIcard
  have hcardLe : I.card ≤ P.n := by
    have := Finset.card_le_univ I
    rwa [FinitePoset.card_elem] at this
  exact heLe.trans (hwtEq ▸ (numLinearExtensionsSub_le_factorial I).trans
    (Nat.factorial_le hcardLe))

/-- **Correctness of Branch 1:** `countBranch1 P` equals `P.numLinearExtensions` for every
`FinitePoset`. -/
theorem countBranch1_eq (P : FinitePoset) : countBranch1 P = P.numLinearExtensions := by
  unfold countBranch1
  rw [sumWeights_eq]
  obtain ⟨_, _, hmemIdeal, hwtIdeal⟩ := branch1Layer_invariant P P.n
  have hAllUniv : ∀ e ∈ branch1Layer P P.n, e.1 = idealBits P Finset.univ := by
    intro e he
    obtain ⟨I, _, hIcard, heKey⟩ := hmemIdeal e he
    have hIuniv : I = Finset.univ :=
      Finset.eq_univ_of_card I (by rw [FinitePoset.card_elem, hIcard])
    rwa [hIuniv] at heKey
  have hFilt : (branch1Layer P P.n).filter (fun e => decide (e.1 = idealBits P Finset.univ)) =
      branch1Layer P P.n := by
    rw [List.filter_eq_self]
    intro e he
    simp [hAllUniv e he]
  have hSum : ((branch1Layer P P.n).map Prod.snd).sum =
      listWeight (branch1Layer P P.n) (idealBits P Finset.univ) := by
    rw [listWeight_eq, hFilt]
  rw [hSum, hwtIdeal Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
    (by simp [FinitePoset.card_elem]), numLinearExtensionsSub_univ, P.numLinearExtensions_eq]

private theorem factorial_lt_two_pow_sq_add_one (n : ℕ) : n.factorial < 2 ^ (n * n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.factorial_succ]
    have h1 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    have hmul : (n + 1) * n.factorial < 2 ^ (n + 1) * 2 ^ (n * n + 1) :=
      Nat.mul_lt_mul'' h1 ih
    have hexp : n + 1 + (n * n + 1) ≤ (n + 1) * (n + 1) + 1 := by nlinarith
    calc (n + 1) * n.factorial
        < 2 ^ (n + 1 + (n * n + 1)) := by rwa [pow_add]
      _ ≤ 2 ^ ((n + 1) * (n + 1) + 1) := Nat.pow_le_pow_right (by omega) hexp

private theorem two_mul_lt_two_pow {d : ℕ} (hd : 3 ≤ d) : 2 * d < 2 ^ d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h3 : 3 ≤ d
    · have hih := ih h3
      rw [pow_succ]
      omega
    · have hd2 : d = 2 := by omega
      subst hd2; decide

private theorem numOrderIdeals_le_two_pow (P : FinitePoset) :
    numOrderIdeals P.Elem ≤ 2 ^ P.n := by
  rw [← card_orderIdeals P.Elem]
  calc (orderIdeals P.Elem).card
      ≤ (Finset.univ : Finset P.Elem).powerset.card :=
        Finset.card_le_card fun I _ => Finset.mem_powerset.mpr (Finset.subset_univ I)
    _ = 2 ^ P.n := by rw [Finset.card_powerset, Finset.card_univ, FinitePoset.card_elem]

/-- **Multi-tape TM time and space bound for Branch 1:** computes `countBranch1 P` in time and
space $O((|\mathcal{O}(P)| + 1) \cdot (n + 1)^D)$. -/
theorem countBranch1_inO :
    ∃ D : ℕ, ComputableInO countBranch1 encFinitePoset encNat
      (fun P => (numOrderIdeals P.Elem + 1) * (P.n + 1) ^ D)
      (fun P => (numOrderIdeals P.Elem + 1) * (P.n + 1) ^ D) := by
  -- Polytime setup components: `steps = P.n` (binary), `ctx = P.adjMatrix`, `keyLen = P.n` (unary),
  -- `initL = [(List.replicate P.n false, 1)]`.
  have hStepsPT : ComputableInPolyTime FinitePoset.n encFinitePoset encNat :=
    ComputableInPolyTime.unary_to_binary.comp n_computableInPolyTime
  have hInitPT : ComputableInPolyTime
      (fun P : FinitePoset => [(List.replicate P.n false, 1)])
      encFinitePoset (encList encEntry) :=
    ComputableInPolyTime.cons'
      (((ComputableInPolyTime.bitsReplicate false).comp n_computableInPolyTime).prod
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const [])
  obtain ⟨Ts, Ss, hTs, hSs, hStepsO⟩ := hStepsPT.exists_computableInO
  obtain ⟨Tk, Sk, hTk, hSk, hKeyO⟩ := n_computableInPolyTime.exists_computableInO
  obtain ⟨Ti, Si, hTi, hSi, hInitO⟩ := hInitPT.exists_computableInO
  obtain ⟨cs, ds, hTsLe⟩ := hTs.exists_le
  obtain ⟨css, dss, hSsLe⟩ := hSs.exists_le
  obtain ⟨ck, dk, hTkLe⟩ := hTk.exists_le
  obtain ⟨csk, dsk, hSkLe⟩ := hSk.exists_le
  obtain ⟨ci, di, hTiLe⟩ := hTi.exists_le
  obtain ⟨csi, dsi, hSiLe⟩ := hSi.exists_le
  let d0 := max 1 (max (max ds dss) (max (max dk dsk) (max di dsi)))
  let c0 := max (max cs css) (max (max ck csk) (max ci csi)) + 4
  let T0 : FinitePoset → ℕ := fun P => c0 * ((encFinitePoset P).length + 1) ^ d0 + c0
  have hd0 : 1 ≤ d0 := le_max_left _ _
  have hLift : ∀ (c d : ℕ) (P : FinitePoset), c ≤ c0 → d ≤ d0 →
      c * ((encFinitePoset P).length + 1) ^ d ≤ T0 P := fun c d P hc hd => by
    have hp : ((encFinitePoset P).length + 1) ^ d ≤ ((encFinitePoset P).length + 1) ^ d0 :=
      Nat.pow_le_pow_right (Nat.succ_pos (encFinitePoset P).length) hd
    have hm := Nat.mul_le_mul hc hp
    exact hm.trans (Nat.le_add_right _ _)
  have hSteps0 : ComputableInO FinitePoset.n encFinitePoset encNat T0 T0 :=
    hStepsO.mono 1
      (fun P => ((hTsLe P).trans (hLift cs ds P (by omega) (by omega))).trans (by omega))
      (fun P => ((hSsLe P).trans (hLift css dss P (by omega) (by omega))).trans (by omega))
  have hCtx0 : ComputableInO FinitePoset.adjMatrix encFinitePoset (encList encBits) T0 T0 :=
    (ComputableInO.of_eq (encIn := encFinitePoset) (encMid := encList encBits)
      fun _ => rfl).mono 1 (fun P => by
      have hle : (encFinitePoset P).length + 1 ≤ ((encFinitePoset P).length + 1) ^ d0 :=
        Nat.le_self_pow (by omega) _
      have hc0 : 1 ≤ c0 := by omega
      dsimp only [T0]; nlinarith) (fun P => by
      have hle : (encFinitePoset P).length + 1 ≤ ((encFinitePoset P).length + 1) ^ d0 :=
        Nat.le_self_pow (by omega) _
      have hc0 : 1 ≤ c0 := by omega
      dsimp only [T0]; nlinarith)
  have hKey0 : ComputableInO FinitePoset.n encFinitePoset encUnary T0 T0 :=
    hKeyO.mono 1
      (fun P => ((hTkLe P).trans (hLift ck dk P (by omega) (by omega))).trans (by omega))
      (fun P => ((hSkLe P).trans (hLift csk dsk P (by omega) (by omega))).trans (by omega))
  have hInit0 : ComputableInO (fun P : FinitePoset => [(List.replicate P.n false, 1)])
      encFinitePoset (encList encEntry) T0 T0 :=
    hInitO.mono 1
      (fun P => ((hTiLe P).trans (hLift ci di P (by omega) (by omega))).trans (by omega))
      (fun P => ((hSiLe P).trans (hLift csi dsi P (by omega) (by omega))).trans (by omega))
  let Smax : FinitePoset → ℕ := fun P => numOrderIdeals P.Elem
  let lMax : FinitePoset → ℕ := fun P => (encFinitePoset P).length + 3 * P.n + P.n * P.n + 20
  have hFactSize : ∀ P : FinitePoset, P.n.factorial.size ≤ P.n * P.n + 1 := fun P =>
    Nat.size_le.mpr (factorial_lt_two_pow_sq_add_one P.n)
  have hElemL : ∀ P k, maxElemLen encEntry (branch1Layer P k) ≤ lMax P := fun P k => by
    refine maxElemLen_le_of_forall encEntry fun e he => ?_
    obtain ⟨_, hpos, _, _⟩ := branch1Layer_invariant P k
    have hlen : e.1.length = P.n := (hpos e he).2
    have hwt : e.2 ≤ P.n.factorial := branch1Layer_weight_le P k he
    have hsz : e.2.size ≤ P.n * P.n + 1 := (Nat.size_le_size hwt).trans (hFactSize P)
    rw [length_encEntry_le_of_key_weight, hlen]
    dsimp only [lMax]; omega
  obtain ⟨D1, hLayerO⟩ := layeredDP_inO (encIn := encFinitePoset) (encS := encList encBits)
    expandBranch1_polyTime (T₀ := T0) (S₀ := T0) (Smax := Smax) (lMax := lMax)
    hSteps0 hCtx0 hKey0 hInit0
    (fun P k _ => length_branch1Layer_le P k)
    (fun P k _ => by
      rw [flatMapList_eq, List.length_flatMap]
      have hsumLe : ∀ L : List Entry,
          (L.map fun e => (expandBranch1 (P.adjMatrix, e)).length).sum ≤ L.length * P.n := by
        intro L
        induction L with
        | nil => simp
        | cons e rest ihL =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have h1 : (expandBranch1 (P.adjMatrix, e)).length ≤ P.n :=
            (length_expandBranch1_le P.adjMatrix e).trans (by simp)
          omega
      have hle := hsumLe (branch1Layer P k)
      have hL : (branch1Layer P k).length ≤ Smax P := length_branch1Layer_le P k
      have hPn : P.n ≤ lMax P + 1 := by dsimp only [lMax]; omega
      calc ((branch1Layer P k).map fun e => (expandBranch1 (P.adjMatrix, e)).length).sum
          ≤ (branch1Layer P k).length * P.n := hle
        _ ≤ (Smax P + 1) * (lMax P + 1) := Nat.mul_le_mul (by omega) hPn
        _ = (lMax P + 1) * (Smax P + 1) := mul_comm _ _)
    (fun P k _ => ⟨hElemL P k, by
      refine maxElemLen_le_of_forall encEntry fun e' he' => ?_
      rw [flatMapList_eq, List.mem_flatMap] at he'
      obtain ⟨e, he, he'⟩ := he'
      obtain ⟨hkey, hwtEq⟩ := expandBranch1_mem_props he'
      have hwt : e'.2 ≤ P.n.factorial := hwtEq ▸ branch1Layer_weight_le P k he
      have hsz : e'.2.size ≤ P.n * P.n + 1 := (Nat.size_le_size hwt).trans (hFactSize P)
      rw [length_encEntry_le_of_key_weight, hkey, P.length_adjMatrix]
      dsimp only [lMax]; omega⟩)
    (fun P => by
      refine ⟨by dsimp only [lMax]; change (encFinitePoset P).length ≤ _; omega,
        by dsimp only [lMax]; omega, ?_, by dsimp only [lMax]; omega⟩
      apply Nat.size_le.mpr
      have hS : Smax P + 1 ≤ 2 ^ (P.n + 1) := by
        have h1 := numOrderIdeals_le_two_pow P
        have h2 : 1 ≤ 2 ^ P.n := Nat.one_le_two_pow
        rw [pow_succ]
        dsimp only [Smax]; omega
      let d := lMax P - (P.n + 1)
      have hd3 : 3 ≤ d := by dsimp only [d, lMax]; omega
      have hAdd : d + (P.n + 1) = lMax P := by dsimp only [d, lMax]; omega
      have hL2d : lMax P + 1 ≤ 2 * d := by dsimp only [d, lMax]; omega
      have hLt : lMax P + 1 < 2 ^ d := lt_of_le_of_lt hL2d (two_mul_lt_two_pow hd3)
      calc (lMax P + 1) * (Smax P + 1)
          ≤ (lMax P + 1) * 2 ^ (P.n + 1) := Nat.mul_le_mul_left _ hS
        _ < 2 ^ d * 2 ^ (P.n + 1) := Nat.mul_lt_mul_of_pos_right hLt (by positivity)
        _ = 2 ^ (d + (P.n + 1)) := (pow_add 2 d (P.n + 1)).symm
        _ = 2 ^ lMax P := by rw [hAdd])
  obtain ⟨D2, hSumO⟩ := sumWeights_inO
  have hFinal := hSumO.comp hLayerO
  -- Bound all polynomial factors in `(P.n + 1)` cleanly.
  let D := max (2 * d0) (max (D1 + 1) (D2 + 1)) * 2 + 4
  have hEncLen : ∀ P : FinitePoset, (encFinitePoset P).length + 1 ≤ 3 * (P.n + 1) ^ 2 := fun P => by
    rw [length_encFinitePoset]
    nlinarith
  have hLMaxLe : ∀ P : FinitePoset, lMax P + 1 ≤ 25 * (P.n + 1) ^ 2 := fun P => by
    have := hEncLen P
    dsimp only [lMax]
    nlinarith
  have hT0Le : ∀ P : FinitePoset, T0 P ≤ (2 * c0 * 3 ^ d0) * (P.n + 1) ^ (2 * d0) := fun P => by
    have h1 : ((encFinitePoset P).length + 1) ^ d0 ≤ 3 ^ d0 * (P.n + 1) ^ (2 * d0) := by
      calc ((encFinitePoset P).length + 1) ^ d0
          ≤ (3 * (P.n + 1) ^ 2) ^ d0 := Nat.pow_le_pow_left (hEncLen P) d0
        _ = 3 ^ d0 * ((P.n + 1) ^ 2) ^ d0 := mul_pow _ _ _
        _ = 3 ^ d0 * (P.n + 1) ^ (2 * d0) := by rw [← pow_mul]
    have hpos : 1 ≤ 3 ^ d0 * (P.n + 1) ^ (2 * d0) :=
      Nat.mul_pos (by positivity) (by positivity)
    dsimp only [T0]
    calc c0 * ((encFinitePoset P).length + 1) ^ d0 + c0
        ≤ c0 * (3 ^ d0 * (P.n + 1) ^ (2 * d0)) + c0 * (3 ^ d0 * (P.n + 1) ^ (2 * d0)) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.le_mul_of_pos_right _ hpos)
      _ = (2 * c0 * 3 ^ d0) * (P.n + 1) ^ (2 * d0) := by ring
  let C := 2 * c0 * 3 ^ d0 + 25 ^ D1 + 25 ^ D2 * 2 ^ D2 + 200
  refine ⟨D, hFinal.mono C (fun P => ?_) (fun P => ?_)⟩
  · set L := layeredDP expandBranch1 P.n P.adjMatrix P.n [(List.replicate P.n false, 1)]
    have hLlen : L.length ≤ Smax P := length_branch1Layer_le P P.n
    have hLmax : maxElemLen encEntry L ≤ lMax P := hElemL P P.n
    have hEncL : (encList encEntry L).length ≤ Smax P * (2 * lMax P + 1) :=
      (length_encList_le encEntry L fun e he =>
        (length_le_maxElemLen_of_mem encEntry he).trans hLmax).trans
        (Nat.mul_le_mul_right _ hLlen)
    have hLsz : L.length.size ≤ lMax P := by
      have h1 : L.length ≤ (lMax P + 1) * (Smax P + 1) :=
        hLlen.trans (Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      have hS : Smax P + 1 ≤ 2 ^ (P.n + 1) := by
        have h1 := numOrderIdeals_le_two_pow P
        have h2 : 1 ≤ 2 ^ P.n := Nat.one_le_two_pow
        rw [pow_succ]; dsimp only [Smax]; omega
      let d := lMax P - (P.n + 1)
      have hd3 : 3 ≤ d := by dsimp only [d, lMax]; omega
      have hAdd : d + (P.n + 1) = lMax P := by dsimp only [d, lMax]; omega
      have hL2d : lMax P + 1 ≤ 2 * d := by dsimp only [d, lMax]; omega
      have hLt : lMax P + 1 < 2 ^ d := lt_of_le_of_lt hL2d (two_mul_lt_two_pow hd3)
      have hSzAll : ((lMax P + 1) * (Smax P + 1)).size ≤ lMax P := by
        apply Nat.size_le.mpr
        calc (lMax P + 1) * (Smax P + 1)
            ≤ (lMax P + 1) * 2 ^ (P.n + 1) := Nat.mul_le_mul_left _ hS
          _ < 2 ^ d * 2 ^ (P.n + 1) := Nat.mul_lt_mul_of_pos_right hLt (by positivity)
          _ = 2 ^ lMax P := by rw [← pow_add, hAdd]
      exact (Nat.size_le_size h1).trans hSzAll
    have hNge1 : 1 ≤ P.n + 1 := Nat.succ_pos _
    have hT0B : T0 P ≤ (2 * c0 * 3 ^ d0) * ((Smax P + 1) * (P.n + 1) ^ D) := by
      have hp : (P.n + 1) ^ (2 * d0) ≤ (P.n + 1) ^ D := Nat.pow_le_pow_right hNge1 (by omega)
      have hm : (P.n + 1) ^ D ≤ (Smax P + 1) * (P.n + 1) ^ D :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      exact (hT0Le P).trans (Nat.mul_le_mul_left _ (hp.trans hm))
    have hLayB : (P.n + 1) * (Smax P + 1) * (lMax P + 1) ^ D1 ≤
        25 ^ D1 * ((Smax P + 1) * (P.n + 1) ^ D) := by
      have h1 : (lMax P + 1) ^ D1 ≤ 25 ^ D1 * (P.n + 1) ^ (2 * D1) := by
        calc (lMax P + 1) ^ D1 ≤ (25 * (P.n + 1) ^ 2) ^ D1 := Nat.pow_le_pow_left (hLMaxLe P) D1
          _ = 25 ^ D1 * ((P.n + 1) ^ 2) ^ D1 := mul_pow _ _ _
          _ = 25 ^ D1 * (P.n + 1) ^ (2 * D1) := by rw [← pow_mul]
      have h2 : (P.n + 1) * (P.n + 1) ^ (2 * D1) ≤ (P.n + 1) ^ D := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right hNge1 (by omega)
      calc (P.n + 1) * (Smax P + 1) * (lMax P + 1) ^ D1
          ≤ (P.n + 1) * (Smax P + 1) * (25 ^ D1 * (P.n + 1) ^ (2 * D1)) :=
            Nat.mul_le_mul_left _ h1
        _ = 25 ^ D1 * ((Smax P + 1) * ((P.n + 1) * (P.n + 1) ^ (2 * D1))) := by ring
        _ ≤ 25 ^ D1 * ((Smax P + 1) * (P.n + 1) ^ D) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    have hEncLB : (encList encEntry L).length ≤ 50 * ((Smax P + 1) * (P.n + 1) ^ D) := by
      have h1 : 2 * lMax P + 1 ≤ 50 * (P.n + 1) ^ 2 := by have := hLMaxLe P; omega
      have h2 : (P.n + 1) ^ 2 ≤ (P.n + 1) ^ D := Nat.pow_le_pow_right hNge1 (by omega)
      calc (encList encEntry L).length
          ≤ Smax P * (2 * lMax P + 1) := hEncL
        _ ≤ (Smax P + 1) * (50 * (P.n + 1) ^ D) :=
            Nat.mul_le_mul (by omega) (h1.trans (Nat.mul_le_mul_left 50 h2))
        _ = 50 * ((Smax P + 1) * (P.n + 1) ^ D) := by ring
    have hSumB : (L.length + 1) * (maxElemLen encEntry L + L.length.size + 1) ^ D2 ≤
        25 ^ D2 * 2 ^ D2 * ((Smax P + 1) * (P.n + 1) ^ D) := by
      have hbase : maxElemLen encEntry L + L.length.size + 1 ≤ 2 * (lMax P + 1) := by omega
      have h1 : (maxElemLen encEntry L + L.length.size + 1) ^ D2 ≤
          2 ^ D2 * (25 ^ D2 * (P.n + 1) ^ (2 * D2)) := by
        calc _ ≤ (2 * (lMax P + 1)) ^ D2 := Nat.pow_le_pow_left hbase D2
          _ = 2 ^ D2 * (lMax P + 1) ^ D2 := mul_pow _ _ _
          _ ≤ 2 ^ D2 * ((25 * (P.n + 1) ^ 2) ^ D2) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hLMaxLe P) D2)
          _ = 2 ^ D2 * (25 ^ D2 * (P.n + 1) ^ (2 * D2)) := by rw [mul_pow, ← pow_mul]
      have h2 : (P.n + 1) ^ (2 * D2) ≤ (P.n + 1) ^ D := Nat.pow_le_pow_right hNge1 (by omega)
      calc (L.length + 1) * (maxElemLen encEntry L + L.length.size + 1) ^ D2
          ≤ (Smax P + 1) * (2 ^ D2 * (25 ^ D2 * (P.n + 1) ^ (2 * D2))) :=
            Nat.mul_le_mul (by omega) h1
        _ = 25 ^ D2 * 2 ^ D2 * ((Smax P + 1) * (P.n + 1) ^ (2 * D2)) := by ring
        _ ≤ 25 ^ D2 * 2 ^ D2 * ((Smax P + 1) * (P.n + 1) ^ D) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    set U := (Smax P + 1) * (P.n + 1) ^ D
    calc T0 P + (P.n + 1) * (Smax P + 1) * (lMax P + 1) ^ D1 +
          ((encList encEntry L).length +
            (L.length + 1) * (maxElemLen encEntry L + L.length.size + 1) ^ D2)
        ≤ 2 * c0 * 3 ^ d0 * U + 25 ^ D1 * U + (50 * U + 25 ^ D2 * 2 ^ D2 * U) :=
          Nat.add_le_add (Nat.add_le_add hT0B hLayB) (Nat.add_le_add hEncLB hSumB)
      _ = (2 * c0 * 3 ^ d0 + 25 ^ D1 + 50 + 25 ^ D2 * 2 ^ D2) * U := by ring
      _ ≤ C * (U + 1) := Nat.mul_le_mul (by dsimp only [C]; omega) (Nat.le_succ U)
  · set L := layeredDP expandBranch1 P.n P.adjMatrix P.n [(List.replicate P.n false, 1)]
    have hLlen : L.length ≤ Smax P := length_branch1Layer_le P P.n
    have hLmax : maxElemLen encEntry L ≤ lMax P := hElemL P P.n
    have hEncL : (encList encEntry L).length ≤ Smax P * (2 * lMax P + 1) :=
      (length_encList_le encEntry L fun e he =>
        (length_le_maxElemLen_of_mem encEntry he).trans hLmax).trans
        (Nat.mul_le_mul_right _ hLlen)
    have hLsz : L.length.size ≤ lMax P := by
      have h1 : L.length ≤ (lMax P + 1) * (Smax P + 1) :=
        hLlen.trans (Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      have hS : Smax P + 1 ≤ 2 ^ (P.n + 1) := by
        have h1 := numOrderIdeals_le_two_pow P
        have h2 : 1 ≤ 2 ^ P.n := Nat.one_le_two_pow
        rw [pow_succ]; dsimp only [Smax]; omega
      let d := lMax P - (P.n + 1)
      have hd3 : 3 ≤ d := by dsimp only [d, lMax]; omega
      have hAdd : d + (P.n + 1) = lMax P := by dsimp only [d, lMax]; omega
      have hL2d : lMax P + 1 ≤ 2 * d := by dsimp only [d, lMax]; omega
      have hLt : lMax P + 1 < 2 ^ d := lt_of_le_of_lt hL2d (two_mul_lt_two_pow hd3)
      have hSzAll : ((lMax P + 1) * (Smax P + 1)).size ≤ lMax P := by
        apply Nat.size_le.mpr
        calc (lMax P + 1) * (Smax P + 1)
            ≤ (lMax P + 1) * 2 ^ (P.n + 1) := Nat.mul_le_mul_left _ hS
          _ < 2 ^ d * 2 ^ (P.n + 1) := Nat.mul_lt_mul_of_pos_right hLt (by positivity)
          _ = 2 ^ lMax P := by rw [← pow_add, hAdd]
      exact (Nat.size_le_size h1).trans hSzAll
    have hNge1 : 1 ≤ P.n + 1 := Nat.succ_pos _
    have hT0B : T0 P ≤ (2 * c0 * 3 ^ d0) * ((Smax P + 1) * (P.n + 1) ^ D) := by
      have hp : (P.n + 1) ^ (2 * d0) ≤ (P.n + 1) ^ D := Nat.pow_le_pow_right hNge1 (by omega)
      have hm : (P.n + 1) ^ D ≤ (Smax P + 1) * (P.n + 1) ^ D :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      exact (hT0Le P).trans (Nat.mul_le_mul_left _ (hp.trans hm))
    have hLayS : (Smax P + 1) * (lMax P + 1) ^ D1 ≤
        25 ^ D1 * ((Smax P + 1) * (P.n + 1) ^ D) := by
      have h1 : (lMax P + 1) ^ D1 ≤ 25 ^ D1 * (P.n + 1) ^ (2 * D1) := by
        calc (lMax P + 1) ^ D1 ≤ (25 * (P.n + 1) ^ 2) ^ D1 := Nat.pow_le_pow_left (hLMaxLe P) D1
          _ = 25 ^ D1 * ((P.n + 1) ^ 2) ^ D1 := mul_pow _ _ _
          _ = 25 ^ D1 * (P.n + 1) ^ (2 * D1) := by rw [← pow_mul]
      have h2 : (P.n + 1) ^ (2 * D1) ≤ (P.n + 1) ^ D := Nat.pow_le_pow_right hNge1 (by omega)
      calc (Smax P + 1) * (lMax P + 1) ^ D1
          ≤ (Smax P + 1) * (25 ^ D1 * (P.n + 1) ^ (2 * D1)) := Nat.mul_le_mul_left _ h1
        _ = 25 ^ D1 * ((Smax P + 1) * (P.n + 1) ^ (2 * D1)) := by ring
        _ ≤ 25 ^ D1 * ((Smax P + 1) * (P.n + 1) ^ D) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    have hEncLB : (encList encEntry L).length ≤ 50 * ((Smax P + 1) * (P.n + 1) ^ D) := by
      have h1 : 2 * lMax P + 1 ≤ 50 * (P.n + 1) ^ 2 := by have := hLMaxLe P; omega
      have h2 : (P.n + 1) ^ 2 ≤ (P.n + 1) ^ D := Nat.pow_le_pow_right hNge1 (by omega)
      calc (encList encEntry L).length
          ≤ Smax P * (2 * lMax P + 1) := hEncL
        _ ≤ (Smax P + 1) * (50 * (P.n + 1) ^ D) :=
            Nat.mul_le_mul (by omega) (h1.trans (Nat.mul_le_mul_left 50 h2))
        _ = 50 * ((Smax P + 1) * (P.n + 1) ^ D) := by ring
    have hSumB : (L.length + 1) * (maxElemLen encEntry L + L.length.size + 1) ^ D2 ≤
        25 ^ D2 * 2 ^ D2 * ((Smax P + 1) * (P.n + 1) ^ D) := by
      have hbase : maxElemLen encEntry L + L.length.size + 1 ≤ 2 * (lMax P + 1) := by omega
      have h1 : (maxElemLen encEntry L + L.length.size + 1) ^ D2 ≤
          2 ^ D2 * (25 ^ D2 * (P.n + 1) ^ (2 * D2)) := by
        calc _ ≤ (2 * (lMax P + 1)) ^ D2 := Nat.pow_le_pow_left hbase D2
          _ = 2 ^ D2 * (lMax P + 1) ^ D2 := mul_pow _ _ _
          _ ≤ 2 ^ D2 * ((25 * (P.n + 1) ^ 2) ^ D2) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hLMaxLe P) D2)
          _ = 2 ^ D2 * (25 ^ D2 * (P.n + 1) ^ (2 * D2)) := by rw [mul_pow, ← pow_mul]
      have h2 : (P.n + 1) ^ (2 * D2) ≤ (P.n + 1) ^ D := Nat.pow_le_pow_right hNge1 (by omega)
      calc (L.length + 1) * (maxElemLen encEntry L + L.length.size + 1) ^ D2
          ≤ (Smax P + 1) * (2 ^ D2 * (25 ^ D2 * (P.n + 1) ^ (2 * D2))) :=
            Nat.mul_le_mul (by omega) h1
        _ = 25 ^ D2 * 2 ^ D2 * ((Smax P + 1) * (P.n + 1) ^ (2 * D2)) := by ring
        _ ≤ 25 ^ D2 * 2 ^ D2 * ((Smax P + 1) * (P.n + 1) ^ D) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    set U := (Smax P + 1) * (P.n + 1) ^ D
    calc T0 P + (Smax P + 1) * (lMax P + 1) ^ D1 +
          ((encList encEntry L).length +
            (L.length + 1) * (maxElemLen encEntry L + L.length.size + 1) ^ D2)
        ≤ 2 * c0 * 3 ^ d0 * U + 25 ^ D1 * U + (50 * U + 25 ^ D2 * 2 ^ D2 * U) :=
          Nat.add_le_add (Nat.add_le_add hT0B hLayS) (Nat.add_le_add hEncLB hSumB)
      _ = (2 * c0 * 3 ^ d0 + 25 ^ D1 + 50 + 25 ^ D2 * 2 ^ D2) * U := by ring
      _ ≤ C * (U + 1) := Nat.mul_le_mul (by dsimp only [C]; omega) (Nat.le_succ U)

end Branch1

end Papers.arxiv_2608_19505
