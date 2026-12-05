module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jabari Hastings, Marena Richter, "Optimal
   Metric Distortion for Learning-Augmented Matching on the Line", arXiv:2607.09038,
   https://arxiv.org/abs/2607.09038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2607_09038.OrderRecovery

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.FinRange

/-!
# Polynomial-Time Certificates for Order Recovery

Multi-tape Turing machine polynomial-time computability (`Turing.MultiTapeTM.ComputableInPolyTime`)
for the order-recovery algorithms in Lemma `lem:weak-item-order` and Lemma `prop:weak-agent-order`
of Hastings and Richter, *Optimal Metric Distortion for Learning-Augmented Matching on the Line*
(`arXiv:2607.09038`).

## Main definitions

* `encodeProfile`: encodes an `n`-agent preference profile `σ : Profile n` as `List (List ℕ)`.
* `recoverItemOrderList`: uniform list algorithm recovering `π_B` (`lem:weak-item-order`).
* `recoverWeakAgentOrderList`: uniform list algorithm recovering `π_A` (`prop:weak-agent-order`).

## Main results

* `recoverItemOrderList_encodeProfile`: `recoverItemOrderList (encodeProfile σ)` matches
  `(recoverItemOrder σ hn).map Fin.val` for every profile `σ`.
* `recoverItemOrderList_computableInPolyTime`: `recoverItemOrderList` runs in polynomial time.
* `recoverWeakAgentOrderList_encodeProfile`: `recoverWeakAgentOrderList` computes each agent's
  rank in `π_B`.
* `recoverWeakAgentOrderList_computableInPolyTime`: `recoverWeakAgentOrderList` runs in
  polynomial time.
-/

public section

namespace Papers.arxiv_2607_09038

open Cslib.GameTheory.RandomAssignment (Profile)
open Turing.MultiTapeTM

/-- Encode a profile `σ : Profile n` as a `List (List ℕ)` of agent preference lists. -/
def encodeProfile {n : ℕ} (σ : Profile n) : List (List ℕ) :=
  (List.finRange n).map fun a ↦ (prefList σ a).map Fin.val

/-- Pure-list preference check: `b₁` strictly precedes `b₂` in preference list `l`. -/
def listPrefers (l : List ℕ) (b₁ b₂ : ℕ) : Bool :=
  (l.filter fun x ↦ x == b₁ || x == b₂).headD b₂ == b₁ && (b₁ != b₂)

/-- Pure-list weak preference check: `b₁ = b₂` or `b₁` strictly precedes `b₂` in `l`. -/
def listWeaklyPrefers (l : List ℕ) (b₁ b₂ : ℕ) : Bool :=
  b₁ == b₂ || listPrefers l b₁ b₂

/-- List of top-choice items of all agents in an encoded profile `σ`. -/
def listTopItems (σ : List (List ℕ)) : List ℕ :=
  σ.map fun l ↦ l.headD 0

/-- List of bottom-ranked items in `B_+` across all agents in an encoded profile `σ`. -/
def listExtItems (σ : List (List ℕ)) : List ℕ :=
  let top := listTopItems σ
  σ.map fun l ↦ (l.filter fun x ↦ top.contains x).reverse.headD 0

/-- First extreme anchor computed from an encoded profile `σ`. -/
def listExtreme1 (σ : List (List ℕ)) : ℕ :=
  (listExtItems σ).headD 0

/-- Second extreme anchor computed from an encoded profile `σ`. -/
def listExtreme2 (σ : List (List ℕ)) : ℕ :=
  let b₁ := listExtreme1 σ
  ((listExtItems σ).filter fun x ↦ x != b₁).headD b₁

/-- Inlier membership predicate on an encoded profile `σ`. -/
def listIsInlier (σ : List (List ℕ)) (b : ℕ) : Bool :=
  (listExtItems σ).any fun e ↦ σ.any fun l ↦ listWeaklyPrefers l b e

/-- Left-partition membership predicate `L` on an encoded profile `σ`. -/
def listIsLeft (σ : List (List ℕ)) (b : ℕ) : Bool :=
  listIsInlier σ b && σ.all fun l ↦ listPrefers l (listExtreme1 σ) b

/-- Right-partition membership predicate `R` on an encoded profile `σ`. -/
def listIsRight (σ : List (List ℕ)) (b : ℕ) : Bool :=
  listIsInlier σ b && σ.all fun l ↦ listPrefers l (listExtreme2 σ) b

/-- Middle-partition membership predicate `M` on an encoded profile `σ`. -/
def listIsMid (σ : List (List ℕ)) (b : ℕ) : Bool :=
  listIsInlier σ b && !(listIsLeft σ b) && !(listIsRight σ b)

/-- Uniform list algorithm recovering the left-to-right ordering (or reversal) of `B_in`
(`lem:weak-item-order`). -/
def recoverItemOrderList (σ : List (List ℕ)) : List ℕ :=
  let b₁ := listExtreme1 σ
  let b₂ := listExtreme2 σ
  if b₁ == b₂ then [b₁]
  else
    let a₁List := (σ.find? fun l ↦ l.headD 0 == b₁).getD []
    let a₂List := (σ.find? fun l ↦ l.headD 0 == b₂).getD []
    let piL := (a₂List.filter (listIsLeft σ)).reverse
    let piM := a₁List.filter (listIsMid σ)
    let piR := a₁List.filter (listIsRight σ)
    piL ++ piM ++ piR

/-- Uniform list algorithm recovering the weak agent order `π_A` as a list of bucket indices in
`π_B` (`prop:weak-agent-order`). -/
def recoverWeakAgentOrderList (p : List (List ℕ) × List ℕ) : List ℕ :=
  let σ := p.1
  let πB := p.2
  let indexed := πB.zipIdx
  σ.map fun l ↦
    let top := l.headD 0
    ((indexed.find? fun q ↦ q.1 == top).map Prod.snd).getD 0

private theorem listPrefers_prefList {n : ℕ} (σ : Profile n) (a b₁ b₂ : Fin n) :
    listPrefers ((prefList σ a).map Fin.val) b₁.val b₂.val = decide (Prefers σ a b₁ b₂) := by
  have hfilt : ((prefList σ a).map Fin.val).filter (fun x ↦ x == b₁.val || x == b₂.val) =
      ((prefList σ a).filter (fun x ↦ x == b₁ || x == b₂)).map Fin.val := by
    rw [List.filter_map]
    congr 1
  by_cases hEq : b₁ = b₂
  · subst hEq
    simp [listPrefers, prefers_irrefl]
  · have hne_val : b₁.val ≠ b₂.val := fun h ↦ hEq (Fin.ext h)
    have hfilt_eq : (prefList σ a).filter (fun x ↦ x == b₁ || x == b₂) =
        if Prefers σ a b₁ b₂ then [b₁, b₂] else [b₂, b₁] := by
      let fl := (prefList σ a).filter (fun x ↦ x == b₁ || x == b₂)
      have hnd : fl.Nodup := (prefList_nodup σ a).filter _
      have hpw : fl.Pairwise (Prefers σ a) := (prefList_pairwise σ a).filter _
      have hm1 : b₁ ∈ fl := by simp [fl, mem_prefList]
      have hm2 : b₂ ∈ fl := by simp [fl, mem_prefList]
      have hsub : ∀ x ∈ fl, x = b₁ ∨ x = b₂ := by
        intro x hx
        simpa [fl] using (List.mem_filter.mp hx).2
      cases hfl : fl with
      | nil => rw [hfl] at hm1; cases hm1
      | cons x xs =>
        cases hxs : xs with
        | nil =>
          have h1 : b₁ = x := by simpa [hfl, hxs] using hm1
          have h2 : b₂ = x := by simpa [hfl, hxs] using hm2
          exact absurd (h1.trans h2.symm) hEq
        | cons y ys =>
          have hx_in : x ∈ fl := by simp [hfl]
          have hy_in : y ∈ fl := by simp [hfl, hxs]
          have hxy : x ≠ y := by
            rw [hfl, hxs, List.nodup_cons] at hnd
            exact fun h ↦ hnd.1 (by simp [h])
          have hys_nil : ys = [] := by
            cases hys : ys with
            | nil => rfl
            | cons z zs =>
              have hz_in : z ∈ fl := by simp [hfl, hxs, hys]
              rw [hfl, hxs, hys, List.nodup_cons, List.nodup_cons] at hnd
              have hxz : x ≠ z := fun h ↦ hnd.1 (by simp [h])
              have hyz : y ≠ z := fun h ↦ hnd.2.1 (by simp [h])
              rcases hsub x hx_in with rfl | rfl <;>
                rcases hsub y hy_in with rfl | rfl <;>
                rcases hsub z hz_in with rfl | rfl <;>
                first | exact absurd rfl hxy | exact absurd rfl hxz | exact absurd rfl hyz
          subst hys_nil
          rw [hfl, hxs, List.pairwise_cons] at hpw
          have hpxy : Prefers σ a x y := hpw.1 y (by simp)
          have hfl_eq : (prefList σ a).filter (fun z ↦ z == b₁ || z == b₂) = [x, y] := by
            simpa [fl, hxs] using hfl
          rw [hfl_eq]
          rcases hsub x hx_in with rfl | rfl <;> rcases hsub y hy_in with rfl | rfl
          · exact absurd rfl hxy
          · simp [hpxy]
          · simp [prefers_asymm hpxy]
          · exact absurd rfl hxy
    have hbne : (b₁.val != b₂.val) = true := bne_iff_ne.mpr hne_val
    simp only [listPrefers, hfilt, hfilt_eq, hbne, Bool.and_true]
    split_ifs with hp
    · simp [hp]
    · simp [hp, hne_val.symm]

private theorem listWeaklyPrefers_prefList {n : ℕ} (σ : Profile n) (a b₁ b₂ : Fin n) :
    listWeaklyPrefers ((prefList σ a).map Fin.val) b₁.val b₂.val =
      decide (WeaklyPrefers σ a b₁ b₂) := by
  simp only [listWeaklyPrefers, listPrefers_prefList, weaklyPrefers_iff_eq_or_prefers]
  by_cases h : b₁ = b₂
  · subst h; simp
  · have hne : b₁.val ≠ b₂.val := fun heq ↦ h (Fin.ext heq)
    simp [h, hne]

private theorem prefList_headD {n : ℕ} (σ : Profile n) (a : Fin n) :
    ((prefList σ a).map Fin.val).headD 0 = (topChoice σ a).val := by
  rw [List.headD_eq_head?_getD, List.head?_map, prefList_head?_eq]
  rfl

private theorem botItem_eq_filter_reverse_headD {n : ℕ} (σ : Profile n) (a : Fin n)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    (((prefList σ a).map Fin.val).filter (fun x ↦ (S.toList.map Fin.val).contains x)).reverse.headD
      0 = (botItem σ a S hS).val := by
  let L := (prefList σ a).filter (fun b ↦ decide (b ∈ S))
  have hfilt : ((prefList σ a).map Fin.val).filter
      (fun x ↦ (S.toList.map Fin.val).contains x) = L.map Fin.val := by
    rw [List.filter_map]
    apply congrArg (List.map Fin.val)
    refine List.filter_congr fun x _ ↦ ?_
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, List.contains_iff_mem, List.mem_map, Finset.mem_toList,
      decide_eq_true_iff]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact Fin.ext hyx ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [hfilt, ← List.map_reverse]
  have hne : L.reverse ≠ [] := by
    obtain ⟨b, hb⟩ := hS
    intro h
    have hm : b ∈ L.reverse := List.mem_reverse.mpr (by simp [L, mem_prefList, hb])
    rw [h] at hm; cases hm
  cases hrev : L.reverse with
  | nil => exact absurd hrev hne
  | cons x xs =>
    simp only [List.map_cons, List.headD_cons]
    congr 1
    apply eq_botItem_of_weaklyPrefers hS
    · have hx : x ∈ L := List.mem_reverse.mp (by simp [hrev])
      simpa [L] using (List.mem_filter.mp hx).2
    · intro c hc
      by_cases hcx : c = x
      · subst hcx; exact weaklyPrefers_refl σ a c
      · have hpw : L.reverse.Pairwise (fun u v ↦ Prefers σ a v u) :=
          List.pairwise_reverse.mpr ((prefList_pairwise σ a).filter _)
        rw [hrev, List.pairwise_cons] at hpw
        have hc_in : c ∈ x :: xs := hrev ▸ List.mem_reverse.mpr (by simp [L, mem_prefList, hc])
        rcases List.mem_cons.mp hc_in with rfl | hc_xs
        · exact absurd rfl hcx
        · exact weaklyPrefers_of_prefers (hpw.1 c hc_xs)

/-- Agreement of the uniform list algorithm `recoverItemOrderList` with `recoverItemOrder` on
every `n`-agent profile (`0 < n`). -/
theorem recoverItemOrderList_encodeProfile {n : ℕ} (σ : Profile n) (hn : 0 < n) :
    recoverItemOrderList (encodeProfile σ) = (recoverItemOrder σ hn).map Fin.val := by
  have htop_list : listTopItems (encodeProfile σ) =
      (List.finRange n).map fun a ↦ (topChoice σ a).val := by
    simp only [listTopItems, encodeProfile, List.map_map]
    refine List.map_congr_left fun a _ ↦ ?_
    exact prefList_headD σ a
  have hcontains_top : ∀ x : ℕ,
      (listTopItems (encodeProfile σ)).contains x =
        ((topChoiceSet σ).toList.map Fin.val).contains x := by
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem, htop_list, List.mem_map, List.mem_finRange, true_and,
      Finset.mem_toList, mem_topChoiceSet_iff]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨topChoice σ a, ⟨a, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
  have hext_list : listExtItems (encodeProfile σ) = (extItemsList σ).map Fin.val := by
    rw [extItemsList_map_val]
    have h1 : listExtItems (encodeProfile σ) =
        (List.finRange n).map fun a ↦
          (((prefList σ a).map Fin.val).filter
            fun x ↦ (listTopItems (encodeProfile σ)).contains x).reverse.headD 0 := by
      simp [listExtItems, encodeProfile]
    rw [h1]
    refine List.map_congr_left fun a _ ↦ ?_
    have hfun : (fun x ↦ (listTopItems (encodeProfile σ)).contains x) =
        (fun x ↦ ((topChoiceSet σ).toList.map Fin.val).contains x) :=
      funext hcontains_top
    rw [hfun]
    exact botItem_eq_filter_reverse_headD σ a (topChoiceSet σ)
      ⟨topChoice σ a, topChoice_mem_topChoiceSet σ a⟩
  have he1 : listExtreme1 (encodeProfile σ) = (extremeAnchor1 σ hn).val := by
    rw [listExtreme1, hext_list, extremeAnchor1_eq_headD]
    cases hlist : extItemsList σ with
    | nil =>
      have := extItemsList_length σ
      rw [hlist] at this; simp at this; omega
    | cons x xs => simp
  have he2 : listExtreme2 (encodeProfile σ) = (extremeAnchor2 σ hn).val := by
    rw [listExtreme2, he1, hext_list, extremeAnchor2_eq_headD]
    have hfilt : ((extItemsList σ).map Fin.val).filter (fun x ↦ x != (extremeAnchor1 σ hn).val) =
        ((extItemsList σ).filter (fun x ↦ x != extremeAnchor1 σ hn)).map Fin.val := by
      rw [List.filter_map]; congr 1
    rw [hfilt]
    cases (extItemsList σ).filter (fun x ↦ x != extremeAnchor1 σ hn) <;> simp
  have hfind_map (b : Fin n) (hb : b ∈ topChoiceSet σ) :
      ((encodeProfile σ).find? fun l ↦ l.headD 0 == b.val).getD [] =
        (prefList σ (((List.finRange n).find? fun a ↦ topChoice σ a == b).getD ⟨0, hn⟩)).map
          Fin.val := by
    simp only [encodeProfile]
    rw [List.find?_map]
    have hfn : ((fun l : List ℕ ↦ l.headD 0 == b.val) ∘
        fun a : Fin n ↦ (prefList σ a).map Fin.val) =
        (fun a : Fin n ↦ topChoice σ a == b) := by
      ext a
      simp only [Function.comp_apply, prefList_headD]
      apply Bool.eq_iff_iff.mpr
      simp [Fin.ext_iff]
    rw [hfn]
    cases hfd : (List.finRange n).find? (fun a ↦ topChoice σ a == b) with
    | none =>
      exfalso
      rcases mem_topChoiceSet_iff.mp hb with ⟨a, ha⟩
      have := List.find?_eq_none.mp hfd a (List.mem_finRange a)
      simp [ha] at this
    | some a => simp
  have hinlier : ∀ b : Fin n,
      listIsInlier (encodeProfile σ) b.val = decide (b ∈ inlierSet σ) := by
    intro b
    rw [listIsInlier, hext_list]
    simp only [encodeProfile, List.any_map]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Function.comp_apply, List.mem_finRange, true_and,
      listWeaklyPrefers_prefList, decide_eq_true_iff, mem_inlierSet_iff, mem_extItemsList_iff]
    constructor
    · rintro ⟨e, he, a, hwp⟩; exact ⟨a, e, he, hwp⟩
    · rintro ⟨a, e, he, hwp⟩; exact ⟨e, he, a, hwp⟩
  have hleft : ∀ b : Fin n,
      listIsLeft (encodeProfile σ) b.val =
        decide (b ∈ leftPartitionSet σ (extremeAnchor1 σ hn)) := by
    intro b
    rw [listIsLeft, hinlier b, he1]
    simp only [encodeProfile, List.all_map]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, List.mem_finRange,
      true_implies, Function.comp_apply, listPrefers_prefList, mem_leftPartitionSet_iff]
  have hright : ∀ b : Fin n,
      listIsRight (encodeProfile σ) b.val =
        decide (b ∈ rightPartitionSet σ (extremeAnchor2 σ hn)) := by
    intro b
    rw [listIsRight, hinlier b, he2]
    simp only [encodeProfile, List.all_map]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, List.mem_finRange,
      true_implies, Function.comp_apply, listPrefers_prefList, mem_rightPartitionSet_iff]
  have hmid : ∀ b : Fin n,
      listIsMid (encodeProfile σ) b.val =
        decide (b ∈ midPartitionSet σ (extremeAnchor1 σ hn) (extremeAnchor2 σ hn)) := by
    intro b
    rw [listIsMid, hinlier b, hleft b, hright b]
    apply Bool.eq_iff_iff.mpr
    simp [mem_midPartitionSet_iff, and_assoc]
  have he1_top : extremeAnchor1 σ hn ∈ topChoiceSet σ := by
    apply extremeItems_subset_topChoiceSet
    rw [← mem_extItemsList_iff, extremeAnchor1_eq_headD]
    cases hlist : extItemsList σ with
    | nil =>
      have := extItemsList_length σ
      rw [hlist] at this; simp at this; omega
    | cons x xs => simp
  have he2_top : extremeAnchor2 σ hn ∈ topChoiceSet σ := by
    apply extremeItems_subset_topChoiceSet
    rw [← mem_extItemsList_iff, extremeAnchor2_eq_headD]
    cases hfilt : (extItemsList σ).filter (fun x ↦ x != extremeAnchor1 σ hn) with
    | nil =>
      rw [extremeAnchor1_eq_headD]
      cases hlist : extItemsList σ with
      | nil =>
        have := extItemsList_length σ
        rw [hlist] at this; simp at this; omega
      | cons x xs => simp
    | cons x xs =>
      have hx : x ∈ (extItemsList σ).filter (fun y ↦ y != extremeAnchor1 σ hn) := by simp [hfilt]
      exact (List.mem_filter.mp hx).1
  rw [recoverItemOrderList]
  dsimp only
  rw [he1, he2]
  by_cases hEq : extremeAnchor1 σ hn = extremeAnchor2 σ hn
  · rw [recoverItemOrder_eq_singleton σ hn hEq, hEq]
    simp
  · have hEqVal : ((extremeAnchor1 σ hn).val == (extremeAnchor2 σ hn).val) = false := by
      rw [beq_eq_false_iff_ne]
      exact fun h ↦ hEq (Fin.ext h)
    rw [hEqVal, recoverItemOrder_eq_append σ hn hEq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hfind_map _ he1_top, hfind_map _ he2_top]
    simp only [List.map_append, List.map_reverse, List.filter_map]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
    · apply congrArg List.reverse
      apply congrArg (List.map Fin.val)
      exact List.filter_congr fun b _ ↦ hleft b
    · apply congrArg (List.map Fin.val)
      exact List.filter_congr fun b _ ↦ hmid b
    · apply congrArg (List.map Fin.val)
      exact List.filter_congr fun b _ ↦ hright b

/-- Agreement of `recoverWeakAgentOrderList` with the index-based weak order
`recoverWeakAgentOrder` on every `n`-agent profile and inlier list containing all top choices. -/
theorem recoverWeakAgentOrderList_encodeProfile {n : ℕ} (σ : Profile n) (πB : List (Fin n))
    (htop : ∀ a : Fin n, topChoice σ a ∈ πB) :
    recoverWeakAgentOrderList (encodeProfile σ, πB.map Fin.val) =
      (List.finRange n).map fun a ↦ πB.idxOf (topChoice σ a) := by
  have hzip : ∀ (l : List (Fin n)) (b : Fin n), b ∈ l →
      (((l.map Fin.val).zipIdx.find? fun q ↦ q.1 == b.val).map Prod.snd).getD 0 = l.idxOf b := by
    intro l b hb
    suffices ∀ (k : ℕ),
        (((l.map Fin.val).zipIdx k |>.find? fun q ↦ q.1 == b.val).map Prod.snd).getD 0 =
          k + l.idxOf b by
      simpa using this 0
    induction l with
    | nil => cases hb
    | cons x xs ih =>
      intro k
      simp only [List.map_cons, List.zipIdx_cons, List.find?_cons]
      by_cases hxb : x = b
      · subst hxb; simp
      · have hxb' : (x.val == b.val) = false := by
          rw [beq_eq_false_iff_ne]; exact fun h ↦ hxb (Fin.ext h)
        have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hxb)
        have hidx : (x :: xs).idxOf b = xs.idxOf b + 1 := by
          simp [List.idxOf_cons_ne _ hxb]
        rw [hxb', hidx]
        simp only [ih hb' (k + 1)]
        omega
  simp only [recoverWeakAgentOrderList, encodeProfile, List.map_map]
  refine List.map_congr_left fun a _ ↦ ?_
  simp only [Function.comp_apply, prefList_headD]
  exact hzip πB (topChoice σ a) (htop a)

/-- Encoding of preference profiles as framed lists of framed lists of binary natural numbers. -/
abbrev encProfile : List (List ℕ) ↪ List Bool :=
  encList (encList encNat)

private theorem computableInPolyTime_bool_and {α : Type} {enc : α ↪ List Bool}
    {f g : α → Bool} (hf : ComputableInPolyTime f enc encBool)
    (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x ↦ f x && g x) enc encBool := by
  have h := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hf)
      (ComputableInPolyTime.bool_not.comp hg))
  refine h.of_enc_eq fun x ↦ ?_
  cases hfx : f x <;> cases hgx : g x <;> simp [hfx, hgx]

private theorem computableInPolyTime_listPrefers :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ listPrefers p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encNat) encNat) encBool := by
  unfold listPrefers
  have hl : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ p.1.1)
      (encPair (encPair (encList encNat) encNat) encNat) (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) encNat).comp
      (ComputableInPolyTime.fst (encPair (encList encNat) encNat) encNat)
  have hb1 : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ p.1.2)
      (encPair (encPair (encList encNat) encNat) encNat) encNat :=
    (ComputableInPolyTime.snd (encList encNat) encNat).comp
      (ComputableInPolyTime.fst (encPair (encList encNat) encNat) encNat)
  have hb2 : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ p.2)
      (encPair (encPair (encList encNat) encNat) encNat) encNat :=
    ComputableInPolyTime.snd (encPair (encList encNat) encNat) encNat
  have hfilt : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ ↦ p.1.1.filter fun x ↦ x == p.1.2 || x == p.2)
      (encPair (encPair (encList encNat) encNat) encNat) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hl ?_
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.beq
        (ComputableInPolyTime.snd _ encNat)
        (hb1.comp (ComputableInPolyTime.fst _ encNat)))
      (ComputableInPolyTime.beq
        (ComputableInPolyTime.snd _ encNat)
        (hb2.comp (ComputableInPolyTime.fst _ encNat)))
  have hhead : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ ↦ (p.1.1.filter fun x ↦ x == p.1.2 || x == p.2).headD p.2)
      (encPair (encPair (encList encNat) encNat) encNat) encNat :=
    ComputableInPolyTime.listHeadDWithInput hfilt hb2
  exact computableInPolyTime_bool_and
    (ComputableInPolyTime.beq hhead hb1)
    (ComputableInPolyTime.bne hb1 hb2)

private theorem computableInPolyTime_listWeaklyPrefers :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ listWeaklyPrefers p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encNat) encNat) encBool := by
  unfold listWeaklyPrefers
  have hb1 : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ p.1.2)
      (encPair (encPair (encList encNat) encNat) encNat) encNat :=
    (ComputableInPolyTime.snd (encList encNat) encNat).comp
      (ComputableInPolyTime.fst (encPair (encList encNat) encNat) encNat)
  have hb2 : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ p.2)
      (encPair (encPair (encList encNat) encNat) encNat) encNat :=
    ComputableInPolyTime.snd (encPair (encList encNat) encNat) encNat
  exact ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.beq hb1 hb2)
    computableInPolyTime_listPrefers

private theorem computableInPolyTime_listTopItems :
    ComputableInPolyTime listTopItems encProfile (encList encNat) := by
  unfold listTopItems
  have hstep : ComputableInPolyTime (fun p : List (List ℕ) × List ℕ ↦ p.2.headD 0)
      (encPair encProfile (encList encNat)) encNat :=
    ComputableInPolyTime.listHeadDWithInput
      (ComputableInPolyTime.snd encProfile (encList encNat))
      (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id' ComputableInPolyTime.id'

private theorem computableInPolyTime_listExtItems :
    ComputableInPolyTime listExtItems encProfile (encList encNat) := by
  unfold listExtItems
  have hfilt : ComputableInPolyTime
      (fun p : List ℕ × List ℕ ↦ p.2.filter fun x ↦ p.1.contains x)
      (encPair (encList encNat) (encList encNat)) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.snd (encList encNat) (encList encNat)) ?_
    exact ComputableInPolyTime.contains
      ((ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp
        (ComputableInPolyTime.fst _ encNat))
      (ComputableInPolyTime.snd _ encNat)
  have hstep : ComputableInPolyTime
      (fun p : List ℕ × List ℕ ↦ (p.2.filter fun x ↦ p.1.contains x).reverse.headD 0)
      (encPair (encList encNat) (encList encNat)) encNat :=
    ComputableInPolyTime.listHeadDWithInput
      ((ComputableInPolyTime.listReverse encNat).comp hfilt)
      (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.mapWith hstep computableInPolyTime_listTopItems
    ComputableInPolyTime.id'

private theorem computableInPolyTime_listExtreme1 :
    ComputableInPolyTime listExtreme1 encProfile encNat :=
  ComputableInPolyTime.listHeadDWithInput computableInPolyTime_listExtItems
    (ComputableInPolyTime.const 0)

private theorem computableInPolyTime_listExtreme2 :
    ComputableInPolyTime listExtreme2 encProfile encNat := by
  unfold listExtreme2
  have hfilt : ComputableInPolyTime
      (fun σ : List (List ℕ) ↦ (listExtItems σ).filter fun x ↦ x != listExtreme1 σ)
      encProfile (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput computableInPolyTime_listExtItems ?_
    exact ComputableInPolyTime.bne
      (ComputableInPolyTime.snd encProfile encNat)
      (computableInPolyTime_listExtreme1.comp (ComputableInPolyTime.fst encProfile encNat))
  exact ComputableInPolyTime.listHeadDWithInput hfilt computableInPolyTime_listExtreme1

private theorem computableInPolyTime_listIsInlier :
    ComputableInPolyTime (fun p : List (List ℕ) × ℕ ↦ listIsInlier p.1 p.2)
      (encPair encProfile encNat) encBool := by
  unfold listIsInlier
  have hext : ComputableInPolyTime (fun p : List (List ℕ) × ℕ ↦ listExtItems p.1)
      (encPair encProfile encNat) (encList encNat) :=
    computableInPolyTime_listExtItems.comp (ComputableInPolyTime.fst encProfile encNat)
  refine ComputableInPolyTime.anyWithInput hext ?_
  have hσ : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ ↦ q.1.1)
      (encPair (encPair encProfile encNat) encNat) encProfile :=
    (ComputableInPolyTime.fst encProfile encNat).comp
      (ComputableInPolyTime.fst (encPair encProfile encNat) encNat)
  refine ComputableInPolyTime.anyWithInput hσ ?_
  have hl : ComputableInPolyTime
      (fun r : ((List (List ℕ) × ℕ) × ℕ) × List ℕ ↦ r.2)
      (encPair (encPair (encPair encProfile encNat) encNat) (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.snd _ (encList encNat)
  have hb : ComputableInPolyTime
      (fun r : ((List (List ℕ) × ℕ) × ℕ) × List ℕ ↦ r.1.1.2)
      (encPair (encPair (encPair encProfile encNat) encNat) (encList encNat)) encNat :=
    (ComputableInPolyTime.snd encProfile encNat).comp
      ((ComputableInPolyTime.fst (encPair encProfile encNat) encNat).comp
        (ComputableInPolyTime.fst _ (encList encNat)))
  have he : ComputableInPolyTime
      (fun r : ((List (List ℕ) × ℕ) × ℕ) × List ℕ ↦ r.1.2)
      (encPair (encPair (encPair encProfile encNat) encNat) (encList encNat)) encNat :=
    (ComputableInPolyTime.snd (encPair encProfile encNat) encNat).comp
      (ComputableInPolyTime.fst _ (encList encNat))
  exact computableInPolyTime_listWeaklyPrefers.comp ((hl.prod hb).prod he)

private theorem computableInPolyTime_listIsLeft :
    ComputableInPolyTime (fun p : List (List ℕ) × ℕ ↦ listIsLeft p.1 p.2)
      (encPair encProfile encNat) encBool := by
  unfold listIsLeft
  have htest : ComputableInPolyTime
      (fun q : (List (List ℕ) × ℕ) × List ℕ ↦ listPrefers q.2 (listExtreme1 q.1.1) q.1.2)
      (encPair (encPair encProfile encNat) (encList encNat)) encBool := by
    have hl : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × List ℕ ↦ q.2)
        (encPair (encPair encProfile encNat) (encList encNat)) (encList encNat) :=
      ComputableInPolyTime.snd _ (encList encNat)
    have he1 : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × List ℕ ↦ listExtreme1 q.1.1)
        (encPair (encPair encProfile encNat) (encList encNat)) encNat :=
      computableInPolyTime_listExtreme1.comp
        ((ComputableInPolyTime.fst encProfile encNat).comp
          (ComputableInPolyTime.fst _ (encList encNat)))
    have hb : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × List ℕ ↦ q.1.2)
        (encPair (encPair encProfile encNat) (encList encNat)) encNat :=
      (ComputableInPolyTime.snd encProfile encNat).comp
        (ComputableInPolyTime.fst _ (encList encNat))
    exact computableInPolyTime_listPrefers.comp ((hl.prod he1).prod hb)
  have hall : ComputableInPolyTime
      (fun p : List (List ℕ) × ℕ ↦ p.1.all fun l ↦ listPrefers l (listExtreme1 p.1) p.2)
      (encPair encProfile encNat) encBool :=
    ComputableInPolyTime.allWith (par := fun p ↦ p) (list := Prod.fst) htest
      ComputableInPolyTime.id' (ComputableInPolyTime.fst encProfile encNat)
  exact computableInPolyTime_bool_and computableInPolyTime_listIsInlier hall

private theorem computableInPolyTime_listIsRight :
    ComputableInPolyTime (fun p : List (List ℕ) × ℕ ↦ listIsRight p.1 p.2)
      (encPair encProfile encNat) encBool := by
  unfold listIsRight
  have htest : ComputableInPolyTime
      (fun q : (List (List ℕ) × ℕ) × List ℕ ↦ listPrefers q.2 (listExtreme2 q.1.1) q.1.2)
      (encPair (encPair encProfile encNat) (encList encNat)) encBool := by
    have hl : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × List ℕ ↦ q.2)
        (encPair (encPair encProfile encNat) (encList encNat)) (encList encNat) :=
      ComputableInPolyTime.snd _ (encList encNat)
    have he2 : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × List ℕ ↦ listExtreme2 q.1.1)
        (encPair (encPair encProfile encNat) (encList encNat)) encNat :=
      computableInPolyTime_listExtreme2.comp
        ((ComputableInPolyTime.fst encProfile encNat).comp
          (ComputableInPolyTime.fst _ (encList encNat)))
    have hb : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × List ℕ ↦ q.1.2)
        (encPair (encPair encProfile encNat) (encList encNat)) encNat :=
      (ComputableInPolyTime.snd encProfile encNat).comp
        (ComputableInPolyTime.fst _ (encList encNat))
    exact computableInPolyTime_listPrefers.comp ((hl.prod he2).prod hb)
  have hall : ComputableInPolyTime
      (fun p : List (List ℕ) × ℕ ↦ p.1.all fun l ↦ listPrefers l (listExtreme2 p.1) p.2)
      (encPair encProfile encNat) encBool :=
    ComputableInPolyTime.allWith (par := fun p ↦ p) (list := Prod.fst) htest
      ComputableInPolyTime.id' (ComputableInPolyTime.fst encProfile encNat)
  exact computableInPolyTime_bool_and computableInPolyTime_listIsInlier hall

private theorem computableInPolyTime_listIsMid :
    ComputableInPolyTime (fun p : List (List ℕ) × ℕ ↦ listIsMid p.1 p.2)
      (encPair encProfile encNat) encBool := by
  unfold listIsMid
  exact computableInPolyTime_bool_and
    (computableInPolyTime_bool_and computableInPolyTime_listIsInlier
      (ComputableInPolyTime.bool_not.comp computableInPolyTime_listIsLeft))
    (ComputableInPolyTime.bool_not.comp computableInPolyTime_listIsRight)

/-- **Lemma (`lem:weak-item-order`, polynomial-time certificate)**:
`recoverItemOrderList` is computable in polynomial time on a multi-tape Turing machine. -/
theorem recoverItemOrderList_computableInPolyTime :
    ComputableInPolyTime recoverItemOrderList encProfile (encList encNat) := by
  unfold recoverItemOrderList
  have hcond : ComputableInPolyTime (fun σ ↦ listExtreme1 σ == listExtreme2 σ)
      encProfile encBool :=
    ComputableInPolyTime.beq computableInPolyTime_listExtreme1 computableInPolyTime_listExtreme2
  have hthen : ComputableInPolyTime (fun σ ↦ [listExtreme1 σ]) encProfile (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      (computableInPolyTime_listExtreme1.prod (ComputableInPolyTime.const []))
  have ha1 : ComputableInPolyTime
      (fun σ : List (List ℕ) ↦ (σ.find? fun l ↦ l.headD 0 == listExtreme1 σ).getD [])
      encProfile (encList encNat) := by
    refine ComputableInPolyTime.optionGetDWithInput ?_ (ComputableInPolyTime.const [])
    refine ComputableInPolyTime.findWithInput ComputableInPolyTime.id' ?_
    exact ComputableInPolyTime.beq
      (ComputableInPolyTime.listHeadDWithInput
        (ComputableInPolyTime.snd encProfile (encList encNat))
        (ComputableInPolyTime.const 0))
      (computableInPolyTime_listExtreme1.comp
        (ComputableInPolyTime.fst encProfile (encList encNat)))
  have ha2 : ComputableInPolyTime
      (fun σ : List (List ℕ) ↦ (σ.find? fun l ↦ l.headD 0 == listExtreme2 σ).getD [])
      encProfile (encList encNat) := by
    refine ComputableInPolyTime.optionGetDWithInput ?_ (ComputableInPolyTime.const [])
    refine ComputableInPolyTime.findWithInput ComputableInPolyTime.id' ?_
    exact ComputableInPolyTime.beq
      (ComputableInPolyTime.listHeadDWithInput
        (ComputableInPolyTime.snd encProfile (encList encNat))
        (ComputableInPolyTime.const 0))
      (computableInPolyTime_listExtreme2.comp
        (ComputableInPolyTime.fst encProfile (encList encNat)))
  have hpiL : ComputableInPolyTime
      (fun σ ↦ (((σ.find? fun l ↦ l.headD 0 == listExtreme2 σ).getD []).filter
        (listIsLeft σ)).reverse)
      encProfile (encList encNat) :=
    (ComputableInPolyTime.listReverse encNat).comp
      (ComputableInPolyTime.filterWithInput ha2 computableInPolyTime_listIsLeft)
  have hpiM : ComputableInPolyTime
      (fun σ ↦ ((σ.find? fun l ↦ l.headD 0 == listExtreme1 σ).getD []).filter (listIsMid σ))
      encProfile (encList encNat) :=
    ComputableInPolyTime.filterWithInput ha1 computableInPolyTime_listIsMid
  have hpiR : ComputableInPolyTime
      (fun σ ↦ ((σ.find? fun l ↦ l.headD 0 == listExtreme1 σ).getD []).filter (listIsRight σ))
      encProfile (encList encNat) :=
    ComputableInPolyTime.filterWithInput ha1 computableInPolyTime_listIsRight
  have helse : ComputableInPolyTime
      (fun σ ↦ (((σ.find? fun l ↦ l.headD 0 == listExtreme2 σ).getD []).filter
        (listIsLeft σ)).reverse ++
        ((σ.find? fun l ↦ l.headD 0 == listExtreme1 σ).getD []).filter (listIsMid σ) ++
        ((σ.find? fun l ↦ l.headD 0 == listExtreme1 σ).getD []).filter (listIsRight σ))
      encProfile (encList encNat) :=
    (ComputableInPolyTime.listAppend encNat).comp
      (((ComputableInPolyTime.listAppend encNat).comp (hpiL.prod hpiM)).prod hpiR)
  exact ComputableInPolyTime.ite' hcond hthen helse

/-- **Lemma (`prop:weak-agent-order`, polynomial-time certificate)**:
`recoverWeakAgentOrderList` is computable in polynomial time on a multi-tape Turing machine. -/
theorem recoverWeakAgentOrderList_computableInPolyTime :
    ComputableInPolyTime recoverWeakAgentOrderList
      (encPair encProfile (encList encNat)) (encList encUnary) := by
  unfold recoverWeakAgentOrderList
  have hzip : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ ↦ p.2.zipIdx)
      (encPair encProfile (encList encNat)) (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp
      (ComputableInPolyTime.snd encProfile (encList encNat))
  have hstep : ComputableInPolyTime
      (fun q : List (ℕ × ℕ) × List ℕ ↦
        ((q.1.find? fun r ↦ r.1 == q.2.headD 0).map Prod.snd).getD 0)
      (encPair (encList (encPair encNat encUnary)) (encList encNat)) encUnary := by
    refine ComputableInPolyTime.optionGetDWithInput ?_ (ComputableInPolyTime.const 0)
    refine ComputableInPolyTime.optionMapWithInput (encB := encPair encNat encUnary) ?_ ?_
    · refine ComputableInPolyTime.findWithInput
        (ComputableInPolyTime.fst (encList (encPair encNat encUnary)) (encList encNat)) ?_
      exact ComputableInPolyTime.beq
        ((ComputableInPolyTime.fst encNat encUnary).comp
          (ComputableInPolyTime.snd _ (encPair encNat encUnary)))
        (ComputableInPolyTime.listHeadDWithInput
          ((ComputableInPolyTime.snd (encList (encPair encNat encUnary)) (encList encNat)).comp
            (ComputableInPolyTime.fst _ (encPair encNat encUnary)))
          (ComputableInPolyTime.const 0))
    · exact (ComputableInPolyTime.snd encNat encUnary).comp
        (ComputableInPolyTime.snd _ (encPair encNat encUnary))
  exact ComputableInPolyTime.mapWith hstep hzip
    (ComputableInPolyTime.fst encProfile (encList encNat))

end Papers.arxiv_2607_09038
