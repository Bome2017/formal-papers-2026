module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Bekos, Giordano Da Lozzo, Petr
   Hliněný, Michael Kaufmann, "Product Structure Meets Track Layouts", arXiv:2608.27096,
   https://arxiv.org/abs/2608.27096. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Structured
public import Papers.arxiv_2608_27096.Algorithm

import CslibFrontier.Computability.WordRAM.Allocation
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Linked-List Memory Layout and Word-RAM Code for Algorithm 1

This module defines the singly-linked-list representation (`HoldsLinkedList`, with head and tail
pointers as specified in Section 4, `main.tex:532`), the flat CSR input/output encodings, the
contiguous `O((2h + 1)t + p + m + n)` memory layout, and the Phase 0–1 `Cslib.WordRAM` routines
(`setupCode`, `phase1Code`) for Algorithm 1, together with their
verified execution contracts.

## Main definitions

- `HoldsLinkedList`: 1-based singly-linked list with head and tail pointers (`0 = NIL`).
- `Alg1Instance`: bundled input instance `(p, m, t, h, n, tracksH, vx, vy)` for Algorithm 1.
- `encodeAlg1Input`, `encodeAlg1Output`: flat CSR word-list encodings of the input and output.
- `MemLayout`: disjoint contiguous memory block addresses with total footprint
  `3 * (2h + 1) * t + t + 3 * p + 3 * m + 9 * n + 9`.
- `setupCode`, `phase1Code`: Phase 0–1 routines of the fixed 40-register Word-RAM program.

## Main results

- `HoldsLinkedList.nil`, `HoldsLinkedList.append_one`, `HoldsLinkedList.concat`,
  `HoldsLinkedList.frame`: constant-time linked-list append, concatenation, and framing lemmas.
- `setupCode_exec`: Phase 0 computes all layout base addresses and zero-initializes the workspace
  in `4 * (2 * numL + 2 * m + 3 * p) + 41` instructions.
- `phase1Code_exec`: Phase 1 constructs all linked lists `C_y` (`y ∈ V(H)`) in `20 * n + 4`
  instructions.
-/

public section

open Cslib.WordRAM

namespace Papers.arxiv_2608_27096

/-! ### 1. Singly Linked Lists with Head and Tail Pointers -/

section LinkedList

/-- `HoldsLinkedList nextBase hd tl xs mem` states that the 1-based singly linked list starting at
pointer `hd`, ending at tail pointer `tl`, with successor array `mem (nextBase + ·)`, realizes the
exact list of 0-based node indices `xs` (`0` represents `NIL`). -/
@[expose] def HoldsLinkedList (nextBase : ℕ) : ℕ → ℕ → List ℕ → (ℕ → ℕ) → Prop
  | hd, tl, [], _ => hd = 0 ∧ tl = 0
  | hd, tl, [v], mem => hd = v + 1 ∧ tl = v + 1 ∧ mem (nextBase + v) = 0
  | hd, tl, v :: w :: rest, mem =>
      hd = v + 1 ∧ mem (nextBase + v) = w + 1 ∧
        HoldsLinkedList nextBase (w + 1) tl (w :: rest) mem

/-- An empty linked list is represented by `(hd, tl) = (0, 0)`. -/
theorem HoldsLinkedList.nil (nextBase : ℕ) (mem : ℕ → ℕ) :
    HoldsLinkedList nextBase 0 0 [] mem :=
  ⟨rfl, rfl⟩

/-- If `HoldsLinkedList` holds for `xs`, then `hd = 0` iff `xs = []`. -/
theorem HoldsLinkedList.head_eq_zero_iff {nextBase hd tl : ℕ} {xs : List ℕ} {mem : ℕ → ℕ}
    (h : HoldsLinkedList nextBase hd tl xs mem) : hd = 0 ↔ xs = [] := by
  cases xs with
  | nil => exact ⟨fun _ ↦ rfl, fun _ ↦ h.1⟩
  | cons v rest =>
    cases rest with
    | nil =>
      obtain ⟨hhd, _, _⟩ := h
      exact ⟨fun h0 ↦ by omega, fun hnil ↦ by cases hnil⟩
    | cons w rest' =>
      obtain ⟨hhd, _, _⟩ := h
      exact ⟨fun h0 ↦ by omega, fun hnil ↦ by cases hnil⟩

/-- Head and tail properties for a nonempty linked list `xs = v :: rest`. -/
theorem HoldsLinkedList.cons_head {nextBase hd tl v : ℕ} {rest : List ℕ} {mem : ℕ → ℕ}
    (h : HoldsLinkedList nextBase hd tl (v :: rest) mem) :
    hd = v + 1 ∧
      ∃ tl', HoldsLinkedList nextBase (mem (nextBase + v)) tl' rest mem ∧
        (rest = [] → tl' = 0) ∧ (rest ≠ [] → tl' = tl) := by
  cases rest with
  | nil =>
    obtain ⟨hhd, _, hnext⟩ := h
    exact ⟨hhd, 0, by rw [hnext]; exact ⟨rfl, rfl⟩, fun _ ↦ rfl, fun hne ↦ False.elim (hne rfl)⟩
  | cons w rest' =>
    obtain ⟨hhd, hnext, htail⟩ := h
    exact ⟨hhd, tl, by rw [hnext]; exact htail, (fun hnil ↦ by cases hnil), fun _ ↦ rfl⟩

/-- A nonempty linked list ends at `tl = last + 1` with `last ∈ xs` and
`mem (nextBase + last) = 0`. -/
theorem HoldsLinkedList.tail_mem_of_ne_nil {nextBase hd tl : ℕ} {xs : List ℕ} {mem : ℕ → ℕ}
    (h : HoldsLinkedList nextBase hd tl xs mem) (hne : xs ≠ []) :
    ∃ last ∈ xs, tl = last + 1 ∧ mem (nextBase + last) = 0 := by
  induction xs generalizing hd with
  | nil => exact False.elim (hne rfl)
  | cons v rest ih =>
    cases rest with
    | nil =>
      obtain ⟨_, htl, hnext⟩ := h
      exact ⟨v, List.mem_cons_self, htl, hnext⟩
    | cons w rest' =>
      obtain ⟨_, _, htail⟩ := h
      obtain ⟨last, hmem, htl, hnext⟩ := ih htail (List.cons_ne_nil w rest')
      exact ⟨last, List.mem_cons_of_mem v hmem, htl, hnext⟩

/-- Framing: updating memory outside `{nextBase + v | v ∈ xs}` preserves `HoldsLinkedList`. -/
theorem HoldsLinkedList.frame {nextBase hd tl : ℕ} {xs : List ℕ} {mem mem' : ℕ → ℕ}
    (h : HoldsLinkedList nextBase hd tl xs mem)
    (heq : ∀ v ∈ xs, mem' (nextBase + v) = mem (nextBase + v)) :
    HoldsLinkedList nextBase hd tl xs mem' := by
  induction xs generalizing hd with
  | nil => exact h
  | cons v rest ih =>
    cases rest with
    | nil =>
      obtain ⟨hhd, htl, hnext⟩ := h
      exact ⟨hhd, htl, (heq v List.mem_cons_self).trans hnext⟩
    | cons w rest' =>
      obtain ⟨hhd, hnext, htail⟩ := h
      refine ⟨hhd, (heq v List.mem_cons_self).trans hnext,
        ih htail fun x hx ↦ heq x (List.mem_cons_of_mem v hx)⟩

/-- Constant-time append of a fresh node `u ∉ xs` to a nonempty linked list. -/
theorem HoldsLinkedList.append_one_nonempty {nextBase hd tl u : ℕ} {xs : List ℕ} {mem : ℕ → ℕ}
    (h : HoldsLinkedList nextBase hd tl xs mem) (hne : xs ≠ []) (hfresh : u ∉ xs)
    (hnodup : xs.Nodup) :
    HoldsLinkedList nextBase hd (u + 1) (xs ++ [u])
      (Function.update (Function.update mem (nextBase + u) 0) (nextBase + (tl - 1)) (u + 1)) := by
  induction xs generalizing hd with
  | nil => exact False.elim (hne rfl)
  | cons v rest ih =>
    rw [List.nodup_cons] at hnodup
    cases rest with
    | nil =>
      obtain ⟨hhd, htl, _⟩ := h
      have huv : u ≠ v := fun hEq ↦ hfresh (by simp [hEq])
      have hsub : tl - 1 = v := by omega
      rw [hsub]
      refine ⟨hhd, Function.update_self _ _ _, rfl, rfl, ?_⟩
      rw [Function.update_of_ne (by omega), Function.update_self]
    | cons w rest' =>
      obtain ⟨hhd, hnext, htail⟩ := h
      obtain ⟨last, hlast_mem, htl_eq, _⟩ :=
        htail.tail_mem_of_ne_nil (List.cons_ne_nil w rest')
      have hv_ne_last : v ≠ last := fun heq ↦ hnodup.1 (heq ▸ hlast_mem)
      have hv_ne_u : v ≠ u := fun heq ↦ hfresh (heq ▸ List.mem_cons_self)
      have hsub : tl - 1 = last := by omega
      simp only [List.cons_append, HoldsLinkedList]
      refine ⟨hhd, ?_, ih htail (List.cons_ne_nil w rest')
        (fun hm ↦ hfresh (List.mem_cons_of_mem v hm)) hnodup.2⟩
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hnext

/-- Constant-time append of a single node `u` to an empty linked list. -/
theorem HoldsLinkedList.append_one_empty {nextBase u : ℕ} (mem : ℕ → ℕ) :
    HoldsLinkedList nextBase (u + 1) (u + 1) [u] (Function.update mem (nextBase + u) 0) :=
  ⟨rfl, rfl, Function.update_self _ _ _⟩

/-- Constant-time concatenation of a nonempty linked list `(hd₂, tl₂, ys)` onto a nonempty linked
list `(hd₁, tl₁, xs)` when `xs` and `ys` are disjoint and `xs.Nodup`. -/
theorem HoldsLinkedList.concat_nonempty {nextBase hd₁ tl₁ hd₂ tl₂ : ℕ} {xs ys : List ℕ}
    {mem : ℕ → ℕ} (h₁ : HoldsLinkedList nextBase hd₁ tl₁ xs mem)
    (h₂ : HoldsLinkedList nextBase hd₂ tl₂ ys mem) (hne₁ : xs ≠ []) (hne₂ : ys ≠ [])
    (hnodup₁ : xs.Nodup) (hdisj : ∀ x ∈ xs, x ∉ ys) :
    HoldsLinkedList nextBase hd₁ tl₂ (xs ++ ys)
      (Function.update mem (nextBase + (tl₁ - 1)) hd₂) := by
  induction xs generalizing hd₁ with
  | nil => exact False.elim (hne₁ rfl)
  | cons v rest ih =>
    rw [List.nodup_cons] at hnodup₁
    cases rest with
    | nil =>
      obtain ⟨hhd₁, htl₁, _⟩ := h₁
      have hsub : tl₁ - 1 = v := by omega
      cases ys with
      | nil => exact False.elim (hne₂ rfl)
      | cons y yrest =>
        have hy_hd : hd₂ = y + 1 := (h₂.cons_head).1
        have hv_notin : v ∉ y :: yrest := hdisj v List.mem_cons_self
        have h₂' : HoldsLinkedList nextBase (y + 1) tl₂ (y :: yrest)
            (Function.update mem (nextBase + v) (y + 1)) :=
          (hy_hd ▸ h₂).frame fun z hz ↦ by
            have hzv : z ≠ v := fun heq ↦ hv_notin (heq ▸ hz)
            exact Function.update_of_ne (by omega) _ _
        simp only [List.singleton_append, HoldsLinkedList, hsub, hy_hd]
        exact ⟨hhd₁, Function.update_self _ _ _, h₂'⟩
    | cons w rest' =>
      obtain ⟨hhd₁, hnext₁, htail₁⟩ := h₁
      obtain ⟨last, hlast_mem, htl₁_eq, _⟩ :=
        htail₁.tail_mem_of_ne_nil (List.cons_ne_nil w rest')
      have hv_ne_last : v ≠ last := fun heq ↦ hnodup₁.1 (heq ▸ hlast_mem)
      have hsub : tl₁ - 1 = last := by omega
      simp only [List.cons_append, HoldsLinkedList]
      refine ⟨hhd₁, ?_, ih htail₁ (List.cons_ne_nil w rest') hnodup₁.2
        (fun x hx ↦ hdisj x (List.mem_cons_of_mem v hx))⟩
      rw [Function.update_of_ne (by omega)]
      exact hnext₁

end LinkedList

/-! ### 2. Input/Output CSR Encodings and Contiguous Memory Layout -/

section Layout

/-- Input instance for the Word-RAM realization of Algorithm 1. -/
structure Alg1Instance where
  /-- Number of vertices `p` of the path `P`. -/
  p : ℕ
  /-- Number of vertices `m` of the graph `H`. -/
  m : ℕ
  /-- Number of tracks `t` of the input track layout `L` of `H`. -/
  t : ℕ
  /-- Path power exponent `h`. -/
  h : ℕ
  /-- Number of vertices `n` of the subgraph `G ⊆ P^h ⊠ H`. -/
  n : ℕ
  /-- Ordered track-list partition `{(T_a, ≺_a) : 0 ≤ a < t}` of `V(H) = Fin m`. -/
  tracksH : OrderedTrackLists m t
  /-- Path coordinate `v.x ∈ Fin p` for each vertex `v ∈ V(G)`. -/
  vx : Fin n → Fin p
  /-- `H`-coordinate `v.y ∈ Fin m` for each vertex `v ∈ V(G)`. -/
  vy : Fin n → Fin m

/-- Cumulative CSR offset `tOff(a) = ∑_{j < a} |T_j|` of `tracksH`. -/
def csrTrackOffset {m t : ℕ} (tracks : Fin t → List (Fin m)) (a : ℕ) : ℕ :=
  (((List.finRange t).take a).map fun j ↦ (tracks j).length).sum

/-- `csrTrackOffset` at `0` is `0`. -/
@[simp]
theorem csrTrackOffset_zero {m t : ℕ} (tracks : Fin t → List (Fin m)) :
    csrTrackOffset tracks 0 = 0 := by
  simp [csrTrackOffset]

/-- Step recurrence for `csrTrackOffset`. -/
theorem csrTrackOffset_succ {m t : ℕ} (tracks : Fin t → List (Fin m)) {a : ℕ} (ha : a < t) :
    csrTrackOffset tracks (a + 1) = csrTrackOffset tracks a + (tracks ⟨a, ha⟩).length := by
  unfold csrTrackOffset
  have htake : (List.finRange t).take (a + 1) =
      (List.finRange t).take a ++ [⟨a, ha⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp [ha])]
    simp
  rw [htake, List.map_append, List.sum_append]
  simp

/-- `csrTrackOffset` at `t` equals `m` for an `OrderedTrackLists m t`. -/
theorem csrTrackOffset_end {m t : ℕ} (T : OrderedTrackLists m t) :
    csrTrackOffset T.tracks t = m := by
  unfold csrTrackOffset
  rw [List.take_of_length_le (by simp)]
  simpa [Fin.sum_univ_def] using T.sum_length_eq

/-- Flattened vertex array `tVert = T_0 ++ ... ++ T_{t-1}` (as `ℕ`). -/
def csrTrackVerts {m t : ℕ} (tracks : Fin t → List (Fin m)) : List ℕ :=
  ((List.finRange t).flatMap tracks).map Fin.val

/-- Length of `csrTrackVerts` is `m` for an `OrderedTrackLists m t`. -/
theorem length_csrTrackVerts {m t : ℕ} (T : OrderedTrackLists m t) :
    (csrTrackVerts T.tracks).length = m := by
  simp only [csrTrackVerts, List.length_map, List.length_flatMap]
  simpa [Fin.sum_univ_def] using T.sum_length_eq

/-- Reading `csrTrackVerts` at `csrTrackOffset a + j` returns `(tracks a)[j]`. -/
theorem getElem_csrTrackVerts {m t : ℕ} (tracks : Fin t → List (Fin m)) (a : Fin t) {j : ℕ}
    (hj : j < (tracks a).length)
    (hlt : csrTrackOffset tracks a.val + j < (csrTrackVerts tracks).length) :
    (csrTrackVerts tracks)[csrTrackOffset tracks a.val + j]'hlt = ((tracks a)[j]'hj).val := by
  simp only [csrTrackVerts, List.getElem_map]
  congr 1
  have hsplit : List.finRange t =
      (List.finRange t).take a.val ++ a :: (List.finRange t).drop (a.val + 1) := by
    have hlt' : a.val < (List.finRange t).length := by simp
    conv_lhs => rw [← List.take_append_drop a.val (List.finRange t),
      List.drop_eq_getElem_cons hlt']
    simp
  have hlen : (((List.finRange t).take a.val).flatMap tracks).length =
      csrTrackOffset tracks a.val := by
    simp [csrTrackOffset, List.length_flatMap]
  have hflat : (List.finRange t).flatMap tracks =
      ((List.finRange t).take a.val).flatMap tracks ++
        (tracks a ++ ((List.finRange t).drop (a.val + 1)).flatMap tracks) := by
    conv_lhs => rw [hsplit]
    simp [List.flatMap_append]
  simp only [hflat, ← hlen, List.getElem_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem_append_left hj]

/-- Flat word-list input encoding of an `Alg1Instance`:
`[p, m, t, h, n] ++ tOff[0..t] ++ tVert[0..m-1] ++ vx[0..n-1] ++ vy[0..n-1]`. -/
def encodeAlg1Input (inst : Alg1Instance) : List ℕ :=
  [inst.p, inst.m, inst.t, inst.h, inst.n] ++
    ((List.range (inst.t + 1)).map (csrTrackOffset inst.tracksH.tracks) ++
      (csrTrackVerts inst.tracksH.tracks ++
        ((List.finRange inst.n).map (fun v ↦ (inst.vx v).val) ++
          (List.finRange inst.n).map (fun v ↦ (inst.vy v).val))))

/-- Length of `encodeAlg1Input`. -/
theorem length_encodeAlg1Input (inst : Alg1Instance) :
    (encodeAlg1Input inst).length = inst.t + inst.m + 2 * inst.n + 6 := by
  simp only [encodeAlg1Input, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range, List.length_finRange, length_csrTrackVerts]
  omega

/-- Flat CSR word-list encoding of Algorithm 1's output `L_0, ..., L_{(2h+1)t - 1}`:
`outOff[0..(2h+1)t] ++ outVert[0..n-1]`. -/
def encodeAlg1Output (inst : Alg1Instance) : List ℕ :=
  let outTracks := algPathTrackLayout inst.h inst.tracksH.tracks inst.vx inst.vy
  (List.range ((2 * inst.h + 1) * inst.t + 1)).map (csrTrackOffset outTracks) ++
    csrTrackVerts outTracks

/-- Unfolding lemma for `encodeAlg1Output`. -/
theorem encodeAlg1Output_eq (inst : Alg1Instance) :
    encodeAlg1Output inst =
      (List.range ((2 * inst.h + 1) * inst.t + 1)).map
          (csrTrackOffset (algPathTrackLayout inst.h inst.tracksH.tracks inst.vx inst.vy)) ++
        csrTrackVerts (algPathTrackLayout inst.h inst.tracksH.tracks inst.vx inst.vy) := by
  rfl

/-- Length of `encodeAlg1Output`. -/
theorem length_encodeAlg1Output (inst : Alg1Instance) :
    (encodeAlg1Output inst).length = (2 * inst.h + 1) * inst.t + 1 + inst.n := by
  let T_out := algPathTrackLayoutOrderedLists inst.h inst.tracksH inst.vx inst.vy
  have hverts :
      (csrTrackVerts (algPathTrackLayout inst.h inst.tracksH.tracks inst.vx inst.vy)).length =
        inst.n := by
    simpa only [T_out, algPathTrackLayoutOrderedLists_tracks] using length_csrTrackVerts T_out
  simp only [encodeAlg1Output, List.length_append, List.length_map, List.length_range, hverts]

/-- Contiguous disjoint memory block base addresses for Algorithm 1 on `Cslib.WordRAM`. -/
structure MemLayout where
  /-- Path length `p`. -/
  p : ℕ
  /-- `|V(H)| = m`. -/
  m : ℕ
  /-- Number of input tracks `t`. -/
  t : ℕ
  /-- Path power exponent `h`. -/
  h : ℕ
  /-- `|V(G)| = n`. -/
  n : ℕ

namespace MemLayout

/-- Extract the memory layout of an `Alg1Instance`. -/
@[expose] def ofInstance (inst : Alg1Instance) : MemLayout :=
  ⟨inst.p, inst.m, inst.t, inst.h, inst.n⟩

theorem ofInstance_p (inst : Alg1Instance) : (ofInstance inst).p = inst.p := rfl
theorem ofInstance_m (inst : Alg1Instance) : (ofInstance inst).m = inst.m := rfl
theorem ofInstance_t (inst : Alg1Instance) : (ofInstance inst).t = inst.t := rfl
theorem ofInstance_h (inst : Alg1Instance) : (ofInstance inst).h = inst.h := rfl
theorem ofInstance_n (inst : Alg1Instance) : (ofInstance inst).n = inst.n := rfl

/-- Modulus `2h + 1`. -/
def modK (L : MemLayout) : ℕ := 2 * L.h + 1
/-- Number of output tracks `(2h + 1) * t`. -/
def numL (L : MemLayout) : ℕ := L.modK * L.t
/-- Base of `tOff[0..t]` (length `t + 1`). -/
def tOffBase (_L : MemLayout) : ℕ := 6
/-- Base of `tVert[0..m-1]` (length `m`). -/
def tVertBase (L : MemLayout) : ℕ := 6 + L.t + 1
/-- Base of `vx[0..n-1]` (length `n`). -/
def vxBase (L : MemLayout) : ℕ := L.tVertBase + L.m
/-- Base of `vy[0..n-1]` (length `n`). -/
def vyBase (L : MemLayout) : ℕ := L.vxBase + L.n
/-- Base of `lHead[0..numL-1]` (start of zero-initialized workspace). -/
def lHeadBase (L : MemLayout) : ℕ := L.vyBase + L.n
/-- Base of `lTail[0..numL-1]`. -/
def lTailBase (L : MemLayout) : ℕ := L.lHeadBase + L.numL
/-- Base of `cHead[0..m-1]`. -/
def cHeadBase (L : MemLayout) : ℕ := L.lTailBase + L.numL
/-- Base of `cTail[0..m-1]`. -/
def cTailBase (L : MemLayout) : ℕ := L.cHeadBase + L.m
/-- Base of `aHead[0..p-1]`. -/
def aHeadBase (L : MemLayout) : ℕ := L.cTailBase + L.m
/-- Base of `aTail[0..p-1]`. -/
def aTailBase (L : MemLayout) : ℕ := L.aHeadBase + L.p
/-- Base of `lastA[0..p-1]`. -/
def lastABase (L : MemLayout) : ℕ := L.aTailBase + L.p
/-- End of zero-initialized workspace / base of `cNext[0..n-1]`. -/
def cNextBase (L : MemLayout) : ℕ := L.lastABase + L.p
/-- Base of `vNext[0..n-1]`. -/
def vNextBase (L : MemLayout) : ℕ := L.cNextBase + L.n
/-- Base of `bTrack[0..n-1]`. -/
def bTrackBase (L : MemLayout) : ℕ := L.vNextBase + L.n
/-- Base of `bHead[0..n-1]`. -/
def bHeadBase (L : MemLayout) : ℕ := L.bTrackBase + L.n
/-- Base of `bTail[0..n-1]`. -/
def bTailBase (L : MemLayout) : ℕ := L.bHeadBase + L.n
/-- Base of `bNext[0..n-1]`. -/
def bNextBase (L : MemLayout) : ℕ := L.bTailBase + L.n
/-- Base of the length-prefixed CSR output (`outHdr`, followed by `outOff` and `outVert`). -/
def outHdrBase (L : MemLayout) : ℕ := L.bNextBase + L.n
/-- Base of `outOff[0..numL]`. -/
def outOffBase (L : MemLayout) : ℕ := L.outHdrBase + 1
/-- Base of `outVert[0..n-1]`. -/
def outVertBase (L : MemLayout) : ℕ := L.outOffBase + L.numL + 1
/-- One-past-end address of the entire memory footprint (`totalWords`). -/
def totalWords (L : MemLayout) : ℕ := L.outVertBase + L.n
/-- Upper bound on every word value and address manipulated by `alg1Code` (includes `modK` so even
the degenerate `t = 0` case satisfies `Fits w (2h + 1)`). -/
def wordBound (L : MemLayout) : ℕ := L.totalWords + L.modK

/-- Exact closed form of the total memory footprint (`O((2h + 1)t + p + m + n)` words). -/
theorem totalWords_eq (L : MemLayout) :
    L.totalWords = 3 * ((2 * L.h + 1) * L.t) + L.t + 3 * L.p + 3 * L.m + 9 * L.n + 9 := by
  simp only [totalWords, outVertBase, outOffBase, outHdrBase, bNextBase, bTailBase, bHeadBase,
    bTrackBase, vNextBase, cNextBase, lastABase, aTailBase, aHeadBase, cTailBase, cHeadBase,
    lTailBase, lHeadBase, vyBase, vxBase, tVertBase, numL, modK]
  omega

/-- Exact closed form of `wordBound`. -/
theorem wordBound_eq (L : MemLayout) :
    L.wordBound =
      3 * ((2 * L.h + 1) * L.t) + L.t + 3 * L.p + 3 * L.m + 9 * L.n + 2 * L.h + 10 := by
  simp only [wordBound, totalWords_eq, modK]
  omega

/-- Exact length of the zero-initialized block `[lHeadBase .. cNextBase)`. -/
theorem zeroBlockLen_eq (L : MemLayout) :
    L.cNextBase - L.lHeadBase = 2 * L.numL + 2 * L.m + 3 * L.p := by
  simp only [cNextBase, lastABase, aTailBase, aHeadBase, cTailBase, cHeadBase, lTailBase]
  omega

/-- `modK = 2 * h + 1`. -/
theorem modK_eq (L : MemLayout) : L.modK = 2 * L.h + 1 := by rfl
/-- `numL = modK * t`. -/
theorem numL_eq (L : MemLayout) : L.numL = L.modK * L.t := by rfl
/-- `tOffBase = 6`. -/
theorem tOffBase_eq (L : MemLayout) : L.tOffBase = 6 := by rfl
/-- `tVertBase = 6 + t + 1`. -/
theorem tVertBase_eq (L : MemLayout) : L.tVertBase = 6 + L.t + 1 := by rfl
/-- `vxBase = tVertBase + m`. -/
theorem vxBase_eq (L : MemLayout) : L.vxBase = L.tVertBase + L.m := by rfl
/-- `vyBase = vxBase + n`. -/
theorem vyBase_eq (L : MemLayout) : L.vyBase = L.vxBase + L.n := by rfl
/-- `lHeadBase = vyBase + n`. -/
theorem lHeadBase_eq (L : MemLayout) : L.lHeadBase = L.vyBase + L.n := by rfl
/-- `lTailBase = lHeadBase + numL`. -/
theorem lTailBase_eq (L : MemLayout) : L.lTailBase = L.lHeadBase + L.numL := by rfl
/-- `cHeadBase = lTailBase + numL`. -/
theorem cHeadBase_eq (L : MemLayout) : L.cHeadBase = L.lTailBase + L.numL := by rfl
/-- `cTailBase = cHeadBase + m`. -/
theorem cTailBase_eq (L : MemLayout) : L.cTailBase = L.cHeadBase + L.m := by rfl
/-- `aHeadBase = cTailBase + m`. -/
theorem aHeadBase_eq (L : MemLayout) : L.aHeadBase = L.cTailBase + L.m := by rfl
/-- `aTailBase = aHeadBase + p`. -/
theorem aTailBase_eq (L : MemLayout) : L.aTailBase = L.aHeadBase + L.p := by rfl
/-- `lastABase = aTailBase + p`. -/
theorem lastABase_eq (L : MemLayout) : L.lastABase = L.aTailBase + L.p := by rfl
/-- `cNextBase = lastABase + p`. -/
theorem cNextBase_eq (L : MemLayout) : L.cNextBase = L.lastABase + L.p := by rfl
/-- `vNextBase = cNextBase + n`. -/
theorem vNextBase_eq (L : MemLayout) : L.vNextBase = L.cNextBase + L.n := by rfl
/-- `bTrackBase = vNextBase + n`. -/
theorem bTrackBase_eq (L : MemLayout) : L.bTrackBase = L.vNextBase + L.n := by rfl
/-- `bHeadBase = bTrackBase + n`. -/
theorem bHeadBase_eq (L : MemLayout) : L.bHeadBase = L.bTrackBase + L.n := by rfl
/-- `bTailBase = bHeadBase + n`. -/
theorem bTailBase_eq (L : MemLayout) : L.bTailBase = L.bHeadBase + L.n := by rfl
/-- `bNextBase = bTailBase + n`. -/
theorem bNextBase_eq (L : MemLayout) : L.bNextBase = L.bTailBase + L.n := by rfl
/-- `outHdrBase = bNextBase + n`. -/
theorem outHdrBase_eq (L : MemLayout) : L.outHdrBase = L.bNextBase + L.n := by rfl
/-- `outOffBase = outHdrBase + 1`. -/
theorem outOffBase_eq (L : MemLayout) : L.outOffBase = L.outHdrBase + 1 := by rfl
/-- `outVertBase = outOffBase + numL + 1`. -/
theorem outVertBase_eq (L : MemLayout) : L.outVertBase = L.outOffBase + L.numL + 1 := by rfl
/-- `totalWords = outVertBase + n`. -/
theorem totalWords_def (L : MemLayout) : L.totalWords = L.outVertBase + L.n := by rfl
/-- `wordBound = totalWords + modK`. -/
theorem wordBound_def (L : MemLayout) : L.wordBound = L.totalWords + L.modK := by rfl

end MemLayout

/-! ### 3. Initial Memory Readback Lemmas for `Data.init (encodeAlg1Input inst)` -/

/-- Helper for reading `Data.init input` at `k + 1`. -/
private theorem init_mem_at {r : ℕ} (input : List ℕ) {k : ℕ} (hk : k < input.length) :
    (Data.init input : Data r).mem (k + 1) = input[k]'hk := by
  rw [Data.init_mem_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

/-- Initial memory readback of the five header parameters `(p, m, t, h, n)`. -/
theorem init_header {r : ℕ} (inst : Alg1Instance) :
    let mem := (Data.init (encodeAlg1Input inst) : Data r).mem
    mem 1 = inst.p ∧ mem 2 = inst.m ∧ mem 3 = inst.t ∧ mem 4 = inst.h ∧ mem 5 = inst.n := by
  have hlen := length_encodeAlg1Input inst
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := init_mem_at (r := r) (encodeAlg1Input inst) (k := 0) (by omega)
    simp only [encodeAlg1Input, List.cons_append, List.getElem_cons_zero] at h; exact h
  · have h := init_mem_at (r := r) (encodeAlg1Input inst) (k := 1) (by omega)
    simp only [encodeAlg1Input, List.cons_append, List.getElem_cons_succ,
      List.getElem_cons_zero] at h; exact h
  · have h := init_mem_at (r := r) (encodeAlg1Input inst) (k := 2) (by omega)
    simp only [encodeAlg1Input, List.cons_append, List.getElem_cons_succ,
      List.getElem_cons_zero] at h; exact h
  · have h := init_mem_at (r := r) (encodeAlg1Input inst) (k := 3) (by omega)
    simp only [encodeAlg1Input, List.cons_append, List.getElem_cons_succ,
      List.getElem_cons_zero] at h; exact h
  · have h := init_mem_at (r := r) (encodeAlg1Input inst) (k := 4) (by omega)
    simp only [encodeAlg1Input, List.cons_append, List.getElem_cons_succ,
      List.getElem_cons_zero] at h; exact h

/-- Initial memory readback of `tOff[a]` (`0 ≤ a ≤ t`). -/
theorem init_tOff {r : ℕ} (inst : Alg1Instance) {a : ℕ} (ha : a ≤ inst.t) :
    (Data.init (encodeAlg1Input inst) : Data r).mem
      ((MemLayout.ofInstance inst).tOffBase + a) =
        csrTrackOffset inst.tracksH.tracks a := by
  have hlen := length_encodeAlg1Input inst
  have hidx : 5 + a < (encodeAlg1Input inst).length := by omega
  have h1 := init_mem_at (r := r) (encodeAlg1Input inst) hidx
  have haddr : (MemLayout.ofInstance inst).tOffBase + a = (5 + a) + 1 := by
    simp [MemLayout.tOffBase]; omega
  rw [haddr, h1]
  simp only [encodeAlg1Input]
  rw [List.getElem_append_right (by simp)]
  have hlt1 : 5 + a - ([inst.p, inst.m, inst.t, inst.h, inst.n] : List ℕ).length <
      ((List.range (inst.t + 1)).map (csrTrackOffset inst.tracksH.tracks)).length := by
    simp; omega
  rw [List.getElem_append_left hlt1]
  simp

/-- Initial memory readback of `tVert[j]` (`j < m`). -/
theorem init_tVert {r : ℕ} (inst : Alg1Instance) {j : ℕ} (hj : j < inst.m) :
    (Data.init (encodeAlg1Input inst) : Data r).mem
      ((MemLayout.ofInstance inst).tVertBase + j) =
        (csrTrackVerts inst.tracksH.tracks)[j]'(by rw [length_csrTrackVerts]; exact hj) := by
  have hlen := length_encodeAlg1Input inst
  have hidx : 5 + (inst.t + 1) + j < (encodeAlg1Input inst).length := by omega
  have h1 := init_mem_at (r := r) (encodeAlg1Input inst) hidx
  have haddr : (MemLayout.ofInstance inst).tVertBase + j = (5 + (inst.t + 1) + j) + 1 := by
    simp [MemLayout.tVertBase, MemLayout.ofInstance]; omega
  rw [haddr, h1]
  simp only [encodeAlg1Input]
  rw [List.getElem_append_right (by simp; omega)]
  rw [List.getElem_append_right (by simp; omega)]
  have hlt2 : 5 + (inst.t + 1) + j -
      ([inst.p, inst.m, inst.t, inst.h, inst.n] : List ℕ).length -
      ((List.range (inst.t + 1)).map (csrTrackOffset inst.tracksH.tracks)).length <
      (csrTrackVerts inst.tracksH.tracks).length := by
    simp [length_csrTrackVerts]; omega
  rw [List.getElem_append_left hlt2]
  congr 1
  simp only [List.length_cons, List.length_nil, List.length_map, List.length_range]
  omega

/-- Initial memory readback of `vx[v]` (`v < n`). -/
theorem init_vx {r : ℕ} (inst : Alg1Instance) (v : Fin inst.n) :
    (Data.init (encodeAlg1Input inst) : Data r).mem
      ((MemLayout.ofInstance inst).vxBase + v.val) = (inst.vx v).val := by
  have hlen := length_encodeAlg1Input inst
  have hidx : 5 + (inst.t + 1) + inst.m + v.val < (encodeAlg1Input inst).length := by
    have := v.isLt; omega
  have h1 := init_mem_at (r := r) (encodeAlg1Input inst) hidx
  have haddr : (MemLayout.ofInstance inst).vxBase + v.val =
      (5 + (inst.t + 1) + inst.m + v.val) + 1 := by
    simp [MemLayout.vxBase, MemLayout.tVertBase, MemLayout.ofInstance]; omega
  rw [haddr, h1]
  simp only [encodeAlg1Input]
  rw [List.getElem_append_right (by simp; omega)]
  rw [List.getElem_append_right (by simp; omega)]
  rw [List.getElem_append_right (by simp [length_csrTrackVerts]; omega)]
  have hlt3 : 5 + (inst.t + 1) + inst.m + v.val -
      ([inst.p, inst.m, inst.t, inst.h, inst.n] : List ℕ).length -
      ((List.range (inst.t + 1)).map (csrTrackOffset inst.tracksH.tracks)).length -
      (csrTrackVerts inst.tracksH.tracks).length <
      ((List.finRange inst.n).map (fun x ↦ (inst.vx x).val)).length := by
    simp [length_csrTrackVerts]; have := v.isLt; omega
  rw [List.getElem_append_left hlt3]
  simp only [List.getElem_map, List.getElem_finRange]
  congr 2
  apply Fin.ext
  simp only [Fin.val_cast, List.length_cons, List.length_nil, List.length_map, List.length_range,
    length_csrTrackVerts]
  omega

/-- Initial memory readback of `vy[v]` (`v < n`). -/
theorem init_vy {r : ℕ} (inst : Alg1Instance) (v : Fin inst.n) :
    (Data.init (encodeAlg1Input inst) : Data r).mem
      ((MemLayout.ofInstance inst).vyBase + v.val) = (inst.vy v).val := by
  have hlen := length_encodeAlg1Input inst
  have hidx : 5 + (inst.t + 1) + inst.m + inst.n + v.val < (encodeAlg1Input inst).length := by
    have := v.isLt; omega
  have h1 := init_mem_at (r := r) (encodeAlg1Input inst) hidx
  have haddr : (MemLayout.ofInstance inst).vyBase + v.val =
      (5 + (inst.t + 1) + inst.m + inst.n + v.val) + 1 := by
    simp [MemLayout.vyBase, MemLayout.vxBase, MemLayout.tVertBase, MemLayout.ofInstance]; omega
  rw [haddr, h1]
  simp only [encodeAlg1Input]
  rw [List.getElem_append_right (by simp; omega)]
  rw [List.getElem_append_right (by simp; omega)]
  rw [List.getElem_append_right (by simp [length_csrTrackVerts]; omega)]
  rw [List.getElem_append_right (by simp [length_csrTrackVerts]; omega)]
  simp only [List.getElem_map, List.getElem_finRange]
  congr 2
  apply Fin.ext
  simp only [Fin.val_cast, List.length_cons, List.length_nil, List.length_map, List.length_range,
    List.length_finRange, length_csrTrackVerts]
  omega

/-- Read-only input memory predicate: `mem` matches `encodeAlg1Input inst` on all input arrays. -/
structure InputInMem (inst : Alg1Instance) (mem : ℕ → ℕ) : Prop where
  /-- `tOff[a]` holds `csrTrackOffset tracksH a` for `0 ≤ a ≤ t`. -/
  htOff : ∀ a ≤ inst.t,
    mem ((MemLayout.ofInstance inst).tOffBase + a) = csrTrackOffset inst.tracksH.tracks a
  /-- `tVert[j]` holds `(csrTrackVerts tracksH)[j]` for `j < m`. -/
  htVert : ∀ (j : ℕ) (hj : j < inst.m),
    mem ((MemLayout.ofInstance inst).tVertBase + j) =
      (csrTrackVerts inst.tracksH.tracks)[j]'(by rw [length_csrTrackVerts]; exact hj)
  /-- `vx[v]` holds `(inst.vx v).val` for `v : Fin n`. -/
  hvx : ∀ v : Fin inst.n,
    mem ((MemLayout.ofInstance inst).vxBase + v.val) = (inst.vx v).val
  /-- `vy[v]` holds `(inst.vy v).val` for `v : Fin n`. -/
  hvy : ∀ v : Fin inst.n,
    mem ((MemLayout.ofInstance inst).vyBase + v.val) = (inst.vy v).val

/-- `Data.init (encodeAlg1Input inst)` satisfies `InputInMem`. -/
theorem inputInMem_init {r : ℕ} (inst : Alg1Instance) :
    InputInMem inst (Data.init (encodeAlg1Input inst) : Data r).mem where
  htOff _ ha := init_tOff inst ha
  htVert _ hj := init_tVert inst hj
  hvx v := init_vx inst v
  hvy v := init_vy inst v

/-- Any memory agreeing with `mem` below `lHeadBase` preserves `InputInMem`. -/
theorem InputInMem.frame {inst : Alg1Instance} {mem mem' : ℕ → ℕ} (h : InputInMem inst mem)
    (heq : ∀ a < (MemLayout.ofInstance inst).lHeadBase, mem' a = mem a) :
    InputInMem inst mem' where
  htOff a ha := by
    rw [heq _ (by
      simp [MemLayout.lHeadBase, MemLayout.vyBase, MemLayout.vxBase,
        MemLayout.tVertBase, MemLayout.tOffBase, MemLayout.ofInstance]; omega)]
    exact h.htOff a ha
  htVert j hj := by
    rw [heq _ (by
      simp [MemLayout.lHeadBase, MemLayout.vyBase, MemLayout.vxBase,
        MemLayout.tVertBase, MemLayout.ofInstance]; omega)]
    exact h.htVert j hj
  hvx v := by
    rw [heq _ (by
      have := v.isLt
      simp [MemLayout.lHeadBase, MemLayout.vyBase, MemLayout.vxBase,
        MemLayout.ofInstance]; omega)]
    exact h.hvx v
  hvy v := by
    rw [heq _ (by
      have := v.isLt
      simp [MemLayout.lHeadBase, MemLayout.vyBase, MemLayout.ofInstance])]
    exact h.hvy v

end Layout

/-! ### 4. Register Bank and Structured Word-RAM Code for Algorithm 1 -/

section Program

/-- Constant `0`. -/
abbrev rZero : Fin 40 := 0
/-- Constant `1`. -/
abbrev rOne : Fin 40 := 1
/-- Path vertex count `p`. -/
abbrev rP : Fin 40 := 2
/-- `|V(H)| = m`. -/
abbrev rM : Fin 40 := 3
/-- Input track count `t`. -/
abbrev rT : Fin 40 := 4
/-- Modulus `2h + 1`. -/
abbrev rModK : Fin 40 := 5
/-- Output track count `(2h + 1) * t`. -/
abbrev rNumL : Fin 40 := 6
/-- `|V(G)| = n`. -/
abbrev rN : Fin 40 := 7
/-- Base of `tOff`. -/
abbrev rTOff : Fin 40 := 8
/-- Base of `tVert`. -/
abbrev rTVert : Fin 40 := 9
/-- Base of `vx`. -/
abbrev rVx : Fin 40 := 10
/-- Base of `vy`. -/
abbrev rVy : Fin 40 := 11
/-- Base of `lHead`. -/
abbrev rLHead : Fin 40 := 12
/-- Base of `lTail`. -/
abbrev rLTail : Fin 40 := 13
/-- Base of `cHead`. -/
abbrev rCHead : Fin 40 := 14
/-- Base of `cTail`. -/
abbrev rCTail : Fin 40 := 15
/-- Base of `aHead`. -/
abbrev rAHead : Fin 40 := 16
/-- Base of `aTail`. -/
abbrev rATail : Fin 40 := 17
/-- Base of `lastA`. -/
abbrev rLastA : Fin 40 := 18
/-- Base of `cNext`. -/
abbrev rCNext : Fin 40 := 19
/-- Base of `vNext`. -/
abbrev rVNext : Fin 40 := 20
/-- Base of `bTrack`. -/
abbrev rBTrack : Fin 40 := 21
/-- Base of `bHead`. -/
abbrev rBHead : Fin 40 := 22
/-- Base of `bTail`. -/
abbrev rBTail : Fin 40 := 23
/-- Base of `bNext`. -/
abbrev rBNext : Fin 40 := 24
/-- Base of `outHdr` (returned at halt). -/
abbrev rOutHdr : Fin 40 := 25
/-- Base of `outOff`. -/
abbrev rOutOff : Fin 40 := 26
/-- Base of `outVert`. -/
abbrev rOutVert : Fin 40 := 27
/-- Scratch register 0 (outer loop counter / cursor). -/
abbrev rS0 : Fin 40 := 28
/-- Scratch register 1 (inner loop / stop / `a + 1`). -/
abbrev rS1 : Fin 40 := 29
/-- Scratch register 2 (list scan cursor / `pos`). -/
abbrev rS2 : Fin 40 := 30
/-- Scratch register 3 (scan end / `endPos`). -/
abbrev rS3 : Fin 40 := 31
/-- Scratch register 4 (linked-list walker `cur`). -/
abbrev rS4 : Fin 40 := 32
/-- Scratch register 5 (allocated bucket count `numB` / `outPos`). -/
abbrev rS5 : Fin 40 := 33
/-- Scratch register 6 (current vertex `v` / `y`). -/
abbrev rS6 : Fin 40 := 34
/-- Scratch register 7 (path index `i` / bucket `b`). -/
abbrev rS7 : Fin 40 := 35
/-- Scratch register 8 (bucket / track index `b` / `ℓ`). -/
abbrev rS8 : Fin 40 := 36
/-- Scratch register 9 (temporary address). -/
abbrev rS9 : Fin 40 := 37
/-- Scratch register 10 (temporary value 1). -/
abbrev rS10 : Fin 40 := 38
/-- Scratch register 11 (temporary value 2). -/
abbrev rS11 : Fin 40 := 39

/-- Invariant asserting that base registers `0..27` hold the exact constants and layout bases. -/
structure BaseRegs (L : MemLayout) (x : Data 40) : Prop where
  /-- `rZero = 0`. -/
  hZero : x.regs rZero = 0
  /-- `rOne = 1`. -/
  hOne : x.regs rOne = 1
  /-- `rP = p`. -/
  hP : x.regs rP = L.p
  /-- `rM = m`. -/
  hM : x.regs rM = L.m
  /-- `rT = t`. -/
  hT : x.regs rT = L.t
  /-- `rModK = 2h + 1`. -/
  hModK : x.regs rModK = L.modK
  /-- `rNumL = (2h + 1) * t`. -/
  hNumL : x.regs rNumL = L.numL
  /-- `rN = n`. -/
  hN : x.regs rN = L.n
  /-- `rTOff = tOffBase`. -/
  hTOff : x.regs rTOff = L.tOffBase
  /-- `rTVert = tVertBase`. -/
  hTVert : x.regs rTVert = L.tVertBase
  /-- `rVx = vxBase`. -/
  hVx : x.regs rVx = L.vxBase
  /-- `rVy = vyBase`. -/
  hVy : x.regs rVy = L.vyBase
  /-- `rLHead = lHeadBase`. -/
  hLHead : x.regs rLHead = L.lHeadBase
  /-- `rLTail = lTailBase`. -/
  hLTail : x.regs rLTail = L.lTailBase
  /-- `rCHead = cHeadBase`. -/
  hCHead : x.regs rCHead = L.cHeadBase
  /-- `rCTail = cTailBase`. -/
  hCTail : x.regs rCTail = L.cTailBase
  /-- `rAHead = aHeadBase`. -/
  hAHead : x.regs rAHead = L.aHeadBase
  /-- `rATail = aTailBase`. -/
  hATail : x.regs rATail = L.aTailBase
  /-- `rLastA = lastABase`. -/
  hLastA : x.regs rLastA = L.lastABase
  /-- `rCNext = cNextBase`. -/
  hCNext : x.regs rCNext = L.cNextBase
  /-- `rVNext = vNextBase`. -/
  hVNext : x.regs rVNext = L.vNextBase
  /-- `rBTrack = bTrackBase`. -/
  hBTrack : x.regs rBTrack = L.bTrackBase
  /-- `rBHead = bHeadBase`. -/
  hBHead : x.regs rBHead = L.bHeadBase
  /-- `rBTail = bTailBase`. -/
  hBTail : x.regs rBTail = L.bTailBase
  /-- `rBNext = bNextBase`. -/
  hBNext : x.regs rBNext = L.bNextBase
  /-- `rOutHdr = outHdrBase`. -/
  hOutHdr : x.regs rOutHdr = L.outHdrBase
  /-- `rOutOff = outOffBase`. -/
  hOutOff : x.regs rOutOff = L.outOffBase
  /-- `rOutVert = outVertBase`. -/
  hOutVert : x.regs rOutVert = L.outVertBase

/-- Any register state agreeing with `x` on registers `< 28` preserves `BaseRegs`. -/
theorem BaseRegs.of_eq {L : MemLayout} {x y : Data 40} (hx : BaseRegs L x)
    (heq : ∀ i : Fin 40, i.val < 28 → y.regs i = x.regs i) : BaseRegs L y where
  hZero := (heq rZero (by decide)).trans hx.hZero
  hOne := (heq rOne (by decide)).trans hx.hOne
  hP := (heq rP (by decide)).trans hx.hP
  hM := (heq rM (by decide)).trans hx.hM
  hT := (heq rT (by decide)).trans hx.hT
  hModK := (heq rModK (by decide)).trans hx.hModK
  hNumL := (heq rNumL (by decide)).trans hx.hNumL
  hN := (heq rN (by decide)).trans hx.hN
  hTOff := (heq rTOff (by decide)).trans hx.hTOff
  hTVert := (heq rTVert (by decide)).trans hx.hTVert
  hVx := (heq rVx (by decide)).trans hx.hVx
  hVy := (heq rVy (by decide)).trans hx.hVy
  hLHead := (heq rLHead (by decide)).trans hx.hLHead
  hLTail := (heq rLTail (by decide)).trans hx.hLTail
  hCHead := (heq rCHead (by decide)).trans hx.hCHead
  hCTail := (heq rCTail (by decide)).trans hx.hCTail
  hAHead := (heq rAHead (by decide)).trans hx.hAHead
  hATail := (heq rATail (by decide)).trans hx.hATail
  hLastA := (heq rLastA (by decide)).trans hx.hLastA
  hCNext := (heq rCNext (by decide)).trans hx.hCNext
  hVNext := (heq rVNext (by decide)).trans hx.hVNext
  hBTrack := (heq rBTrack (by decide)).trans hx.hBTrack
  hBHead := (heq rBHead (by decide)).trans hx.hBHead
  hBTail := (heq rBTail (by decide)).trans hx.hBTail
  hBNext := (heq rBNext (by decide)).trans hx.hBNext
  hOutHdr := (heq rOutHdr (by decide)).trans hx.hOutHdr
  hOutOff := (heq rOutOff (by decide)).trans hx.hOutOff
  hOutVert := (heq rOutVert (by decide)).trans hx.hOutVert

/-- Phase 0a: load `(p, m, t, h, n)` and compute `modK`, `numL`, and input-array base pointers. -/
@[expose] def setupCode1 : Code .standard 40 := ram[
  rZero ← #0; rOne ← #1;
  rS9 ← #1; rP ← *rS9;
  rS9 ← #2; rM ← *rS9;
  rS9 ← #3; rT ← *rS9;
  rS9 ← #4; rS0 ← *rS9;
  rModK ← rS0 + rS0; rModK ← rModK + rOne;
  rNumL ← rModK * rT;
  rS9 ← #5; rN ← *rS9;
  rTOff ← #6;
  rTVert ← rTOff + rT; rTVert ← rTVert + rOne;
  rVx ← rTVert + rM;
  rVy ← rVx + rN
]

/-- Phase 0b: compute all workspace and output-array base pointers and initialize `[rS0, rS1)` for
`zeroFill`. -/
@[expose] def setupCode2 : Code .standard 40 := ram[
  rLHead ← rVy + rN;
  rLTail ← rLHead + rNumL;
  rCHead ← rLTail + rNumL;
  rCTail ← rCHead + rM;
  rAHead ← rCTail + rM;
  rATail ← rAHead + rP;
  rLastA ← rATail + rP;
  rCNext ← rLastA + rP;
  rVNext ← rCNext + rN;
  rBTrack ← rVNext + rN;
  rBHead ← rBTrack + rN;
  rBTail ← rBHead + rN;
  rBNext ← rBTail + rN;
  rOutHdr ← rBNext + rN;
  rOutOff ← rOutHdr + rOne;
  rOutVert ← rOutOff + rNumL; rOutVert ← rOutVert + rOne;
  rS0 ← rLHead; rS1 ← rCNext
]

/-- Phase 0: read `(p, m, t, h, n)` from addresses `1..5`, compute all contiguous base addresses,
and zero-initialize `[lHeadBase .. cNextBase)` (`L489-494`). -/
@[expose] def setupCode : Code .standard 40 :=
  .seq setupCode1 (.seq setupCode2 (zeroFill rS0 rS1 rZero rOne))

/-- Phase 1 loop body: append vertex `rS0` (`v`) to linked list `C_{vy[v]}` (`L495-496`). -/
@[expose] def phase1Body : Code .standard 40 := ram[
  rS9 ← rVy + rS0; rS6 ← *rS9;
  rS10 ← rS0 + rOne;
  rS9 ← rCNext + rS0; *rS9 ← rZero;
  rS9 ← rCHead + rS6; rS4 ← *rS9;
  if rS4 = rZero then [
    *rS9 ← rS10;
    rS9 ← rCTail + rS6; *rS9 ← rS10
  ] else [
    rS9 ← rCTail + rS6; rS11 ← *rS9;
    *rS9 ← rS10;
    rS11 ← rS11 - rOne;
    rS9 ← rCNext + rS11; *rS9 ← rS10
  ];
  rS0 ← rS0 + rOne
]

/-- Phase 1: build all lists `C_y` by scanning `v = 0, ..., n - 1` (`L495-496`). -/
@[expose] def phase1Code : Code .standard 40 :=
  ram[ rS0 ← #0; while rS0 < rN do [ ⟪phase1Body⟫ ] ]

end Program

/-! ### 5. Verification of Phase 0 (`setupCode`) and Phase 1 (`phase1Code`) -/

section Phase01Proofs

/-- Helper: `Fits` monotonicity from `L.wordBound`. -/
theorem fits_of_le_wordBound {L : MemLayout} {w v : ℕ} (hfit : Fits w L.wordBound)
    (hle : v ≤ L.wordBound) : Fits w v :=
  hfit.of_le hle

/-- Register state after `setupCode1`: registers `0..11` initialized, memory untouched. -/
private structure BaseRegs1 (L : MemLayout) (x : Data 40) : Prop where
  hZero : x.regs rZero = 0
  hOne : x.regs rOne = 1
  hP : x.regs rP = L.p
  hM : x.regs rM = L.m
  hT : x.regs rT = L.t
  hModK : x.regs rModK = L.modK
  hNumL : x.regs rNumL = L.numL
  hN : x.regs rN = L.n
  hTOff : x.regs rTOff = L.tOffBase
  hTVert : x.regs rTVert = L.tVertBase
  hVx : x.regs rVx = L.vxBase
  hVy : x.regs rVy = L.vyBase

/-- Phase 0a contract (`setupCode1`). -/
private theorem setupCode1_exec {w : ℕ} (inst : Alg1Instance)
    (hfit : Fits w (MemLayout.ofInstance inst).wordBound) :
    let L := MemLayout.ofInstance inst
    ∃ y, ExecWithin w setupCode1 (.init (encodeAlg1Input inst)) y 20 ∧
      BaseRegs1 L y ∧ y.mem = (Data.init (encodeAlg1Input inst) : Data 40).mem := by
  set L := MemLayout.ofInstance inst
  have hhdr := init_header (r := 40) inst
  have hLp : L.p = inst.p := rfl
  have hLm : L.m = inst.m := rfl
  have hLt : L.t = inst.t := rfl
  have hLh : L.h = inst.h := rfl
  have hLn : L.n = inst.n := rfl
  have eModK : inst.h + inst.h + 1 = L.modK := by rw [L.modK_eq, hLh]; omega
  have eNumL : L.modK * inst.t = L.numL := by rw [L.numL_eq, hLt]
  have eTVert : 6 + inst.t + 1 = L.tVertBase := by rw [L.tVertBase_eq, hLt]
  have eVx : L.tVertBase + inst.m = L.vxBase := by rw [L.vxBase_eq, hLm]
  have eVy : L.vxBase + inst.n = L.vyBase := by rw [L.vyBase_eq, hLn]
  have hvy_le : L.vyBase ≤ L.wordBound := by
    rw [L.wordBound_eq, L.vyBase_eq, L.vxBase_eq, L.tVertBase_eq]; omega
  have hF0 : Fits w 0 := hfit.of_le (Nat.zero_le _)
  have hF1 : Fits w 1 := hfit.of_le (by rw [L.wordBound_eq]; omega)
  have hF2 : Fits w 2 := hfit.of_le (by rw [L.wordBound_eq]; omega)
  have hF3 : Fits w 3 := hfit.of_le (by rw [L.wordBound_eq]; omega)
  have hF4 : Fits w 4 := hfit.of_le (by rw [L.wordBound_eq]; omega)
  have hF5 : Fits w 5 := hfit.of_le (by rw [L.wordBound_eq]; omega)
  have hF6 : Fits w 6 := hfit.of_le (by rw [L.wordBound_eq]; omega)
  have hF2h : Fits w (inst.h + inst.h) := hfit.of_le (by rw [L.wordBound_eq]; omega)
  have hFmodK : Fits w L.modK := hfit.of_le (by rw [L.wordBound_def]; omega)
  have hFnumL : Fits w L.numL := hfit.of_le (by
    rw [L.wordBound_eq, L.numL_eq, L.modK_eq]; omega)
  have hFvy : Fits w L.vyBase := hfit.of_le hvy_le
  have hFvx : Fits w L.vxBase := hFvy.of_le (by omega)
  have hFtVert : Fits w L.tVertBase := hFvx.of_le (by omega)
  have hF6t : Fits w (6 + inst.t) := hFtVert.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold setupCode1
  wram_exec [hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2,
    eModK, eNumL, eTVert, eVx, eVy]
  refine ⟨?_, rfl⟩
  exact
    { hZero := by wram_simp
      hOne := by wram_simp
      hP := by wram_simp [hLp]
      hM := by wram_simp [hLm]
      hT := by wram_simp [hLt]
      hModK := by wram_simp
      hNumL := by wram_simp
      hN := by wram_simp [hLn]
      hTOff := by wram_simp [L.tOffBase_eq]
      hTVert := by wram_simp
      hVx := by wram_simp
      hVy := by wram_simp }

/-- Phase 0b contract (`setupCode2`). -/
private theorem setupCode2_exec {w : ℕ} (L : MemLayout) (x : Data 40)
    (hfit : Fits w L.wordBound) (hr1 : BaseRegs1 L x) :
    ∃ y, ExecWithin w setupCode2 x y 19 ∧ BaseRegs L y ∧
      y.regs rS0 = L.lHeadBase ∧ y.regs rS1 = L.cNextBase ∧ y.mem = x.mem := by
  have eLHead : L.vyBase + L.n = L.lHeadBase := L.lHeadBase_eq.symm
  have eLTail : L.lHeadBase + L.numL = L.lTailBase := L.lTailBase_eq.symm
  have eCHead : L.lTailBase + L.numL = L.cHeadBase := L.cHeadBase_eq.symm
  have eCTail : L.cHeadBase + L.m = L.cTailBase := L.cTailBase_eq.symm
  have eAHead : L.cTailBase + L.m = L.aHeadBase := L.aHeadBase_eq.symm
  have eATail : L.aHeadBase + L.p = L.aTailBase := L.aTailBase_eq.symm
  have eLastA : L.aTailBase + L.p = L.lastABase := L.lastABase_eq.symm
  have eCNext : L.lastABase + L.p = L.cNextBase := L.cNextBase_eq.symm
  have eVNext : L.cNextBase + L.n = L.vNextBase := L.vNextBase_eq.symm
  have eBTrack : L.vNextBase + L.n = L.bTrackBase := L.bTrackBase_eq.symm
  have eBHead : L.bTrackBase + L.n = L.bHeadBase := L.bHeadBase_eq.symm
  have eBTail : L.bHeadBase + L.n = L.bTailBase := L.bTailBase_eq.symm
  have eBNext : L.bTailBase + L.n = L.bNextBase := L.bNextBase_eq.symm
  have eOutHdr : L.bNextBase + L.n = L.outHdrBase := L.outHdrBase_eq.symm
  have eOutOff : L.outHdrBase + 1 = L.outOffBase := L.outOffBase_eq.symm
  have eOutVert : L.outOffBase + L.numL + 1 = L.outVertBase := L.outVertBase_eq.symm
  have hFoutVert : Fits w L.outVertBase := hfit.of_le (by
    rw [L.wordBound_def, L.totalWords_def]; omega)
  have hFoutOffN : Fits w (L.outOffBase + L.numL) := hFoutVert.of_le (by omega)
  have hFoutOff : Fits w L.outOffBase := hFoutOffN.of_le (by omega)
  have hFoutHdr : Fits w L.outHdrBase := hFoutOff.of_le (by omega)
  have hFbNext : Fits w L.bNextBase := hFoutHdr.of_le (by omega)
  have hFbTail : Fits w L.bTailBase := hFbNext.of_le (by omega)
  have hFbHead : Fits w L.bHeadBase := hFbTail.of_le (by omega)
  have hFbTrack : Fits w L.bTrackBase := hFbHead.of_le (by omega)
  have hFvNext : Fits w L.vNextBase := hFbTrack.of_le (by omega)
  have hFcNext : Fits w L.cNextBase := hFvNext.of_le (by omega)
  have hFlastA : Fits w L.lastABase := hFcNext.of_le (by omega)
  have hFaTail : Fits w L.aTailBase := hFlastA.of_le (by omega)
  have hFaHead : Fits w L.aHeadBase := hFaTail.of_le (by omega)
  have hFcTail : Fits w L.cTailBase := hFaHead.of_le (by omega)
  have hFcHead : Fits w L.cHeadBase := hFcTail.of_le (by omega)
  have hFlTail : Fits w L.lTailBase := hFcHead.of_le (by omega)
  have hFlHead : Fits w L.lHeadBase := hFlTail.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold setupCode2
  wram_exec [hr1.hOne, hr1.hP, hr1.hM, hr1.hNumL, hr1.hN, hr1.hVy,
    eLHead, eLTail, eCHead, eCTail, eAHead, eATail, eLastA, eCNext,
    eVNext, eBTrack, eBHead, eBTail, eBNext, eOutHdr, eOutOff, eOutVert]
  refine ⟨?_, by wram_simp, by wram_simp, rfl⟩
  exact
    { hZero := by wram_simp [hr1.hZero]
      hOne := by wram_simp [hr1.hOne]
      hP := by wram_simp [hr1.hP]
      hM := by wram_simp [hr1.hM]
      hT := by wram_simp [hr1.hT]
      hModK := by wram_simp [hr1.hModK]
      hNumL := by wram_simp [hr1.hNumL]
      hN := by wram_simp [hr1.hN]
      hTOff := by wram_simp [hr1.hTOff]
      hTVert := by wram_simp [hr1.hTVert]
      hVx := by wram_simp [hr1.hVx]
      hVy := by wram_simp [hr1.hVy]
      hLHead := by wram_simp
      hLTail := by wram_simp
      hCHead := by wram_simp
      hCTail := by wram_simp
      hAHead := by wram_simp
      hATail := by wram_simp
      hLastA := by wram_simp
      hCNext := by wram_simp
      hVNext := by wram_simp
      hBTrack := by wram_simp
      hBHead := by wram_simp
      hBTail := by wram_simp
      hBNext := by wram_simp
      hOutHdr := by wram_simp
      hOutOff := by wram_simp
      hOutVert := by wram_simp }

/-- **Phase 0 contract (`setupCode`)**: starting from `Data.init (encodeAlg1Input inst)`,
`setupCode` sets all 28 base registers (`BaseRegs`), preserves all input arrays (`InputInMem`),
zero-clears `[lHeadBase .. cNextBase)`, and runs in `4 * (2 * numL + 2 * m + 3 * p) + 41`
instructions. -/
theorem setupCode_exec {w : ℕ} (inst : Alg1Instance)
    (hfit : Fits w (MemLayout.ofInstance inst).wordBound) :
    let L := MemLayout.ofInstance inst
    ∃ y, ExecWithin w setupCode (.init (encodeAlg1Input inst)) y
        (4 * (2 * L.numL + 2 * L.m + 3 * L.p) + 41) ∧
      BaseRegs L y ∧ InputInMem inst y.mem ∧
      (∀ a, L.lHeadBase ≤ a → a < L.cNextBase → y.mem a = 0) := by
  set L := MemLayout.ofInstance inst
  have hin := inputInMem_init (r := 40) inst
  have hle_zero : L.lHeadBase ≤ L.cNextBase := by
    rw [L.cNextBase_eq, L.lastABase_eq, L.aTailBase_eq, L.aHeadBase_eq, L.cTailBase_eq,
      L.cHeadBase_eq, L.lTailBase_eq]; omega
  have hFcNext : Fits w L.cNextBase := hfit.of_le (by
    rw [L.wordBound_def, L.totalWords_def, L.outVertBase_eq, L.outOffBase_eq, L.outHdrBase_eq,
      L.bNextBase_eq, L.bTailBase_eq, L.bHeadBase_eq, L.bTrackBase_eq, L.vNextBase_eq]; omega)
  refine WP.exists_execWithin ?_
  unfold setupCode
  wram_call (setupCode1_exec inst hfit) with d1 ⟨hr1, hmem1⟩
  wram_call (setupCode2_exec L d1 hfit hr1) with d2 ⟨hr2, hS0, hS1, hmem2⟩
  have hzf := (zeroFill_exec (w := w) (x := d2) (cur := rS0) (stop := rS1) (zero := rZero)
    (one := rOne) (by decide) (by decide) (by decide) hr2.hZero hr2.hOne
    (by rw [hS0, hS1]; exact hle_zero) (by rw [hS1]; exact hFcNext)).within
  wram_call hzf with y hy
  subst hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · wram_simp [hS0, hS1]
    have hgap := L.zeroBlockLen_eq
    omega
  · exact hr2.of_eq fun i hi ↦ by
      have hne : i ≠ rS0 := fun h ↦ by subst h; simp at hi
      simp [Function.update_of_ne hne]
  · refine hin.frame fun a ha ↦ ?_
    change a < L.lHeadBase at ha
    have hnot : ¬ (L.lHeadBase ≤ a ∧ a < L.lHeadBase + (L.cNextBase - L.lHeadBase)) := by omega
    simp [hS0, hS1, hmem2, hmem1, Cslib.WordRAM.clear, hnot]
  · intro a hlo hhi
    have hmem : L.lHeadBase ≤ a ∧ a < L.lHeadBase + (L.cNextBase - L.lHeadBase) := by omega
    simp [hS0, hS1, Cslib.WordRAM.clear, hmem]

/-- Prefix of `vertexList inst.vy y` after scanning the first `k` vertices `0..k-1`. -/
private def vertexListPrefix (inst : Alg1Instance) (k : ℕ) (y : Fin inst.m) : List ℕ :=
  (((List.finRange inst.n).take k).filter fun v ↦ decide (inst.vy v = y)).map Fin.val

/-- Step update of `vertexListPrefix` when processing vertex `v : Fin inst.n`. -/
private theorem vertexListPrefix_succ (inst : Alg1Instance) (v : Fin inst.n) (y : Fin inst.m) :
    vertexListPrefix inst (v.val + 1) y =
      if inst.vy v = y then vertexListPrefix inst v.val y ++ [v.val]
      else vertexListPrefix inst v.val y := by
  unfold vertexListPrefix
  have htake : (List.finRange inst.n).take (v.val + 1) =
      (List.finRange inst.n).take v.val ++ [v] := by
    rw [List.take_succ_eq_append_getElem (by simp [v.isLt])]
    simp
  rw [htake, List.filter_append, List.map_append]
  by_cases hvy : inst.vy v = y
  · simp [hvy]
  · simp [hvy]

/-- All entries in `vertexListPrefix inst k y` are strictly less than `k`. -/
private theorem vertexListPrefix_lt (inst : Alg1Instance) (k : ℕ) (y : Fin inst.m)
    {u : ℕ} (hu : u ∈ vertexListPrefix inst k y) : u < k := by
  simp only [vertexListPrefix, List.mem_map, List.mem_filter] at hu
  obtain ⟨v, ⟨hv_take, _⟩, rfl⟩ := hu
  have hget := List.mem_iff_getElem.mp hv_take
  obtain ⟨i, hi, hvi⟩ := hget
  rw [List.length_take, List.length_finRange] at hi
  rw [List.getElem_take, List.getElem_finRange] at hvi
  have hval : v.val = i := congrArg Fin.val hvi.symm
  omega

/-- `vertexListPrefix inst k y` is `Nodup`. -/
private theorem vertexListPrefix_nodup (inst : Alg1Instance) (k : ℕ) (y : Fin inst.m) :
    (vertexListPrefix inst k y).Nodup :=
  List.Nodup.map Fin.val_injective (((List.nodup_finRange inst.n).take).filter _)

/-- **Phase 1 contract (`phase1Code`)**: constructs all linked lists `C_y` (`y : Fin m`) in
`20 * n + 4` instructions, preserving base registers, input arrays, and all zeroed arrays outside
`cHead`, `cTail`, `cNext`. -/
theorem phase1Code_exec {w : ℕ} (inst : Alg1Instance) (x : Data 40)
    (hfit : Fits w (MemLayout.ofInstance inst).wordBound)
    (hregs : BaseRegs (MemLayout.ofInstance inst) x)
    (hin : InputInMem inst x.mem)
    (hzero : ∀ a, (MemLayout.ofInstance inst).lHeadBase ≤ a →
      a < (MemLayout.ofInstance inst).cNextBase → x.mem a = 0) :
    let L := MemLayout.ofInstance inst
    ∃ y, ExecWithin w phase1Code x y (20 * inst.n + 4) ∧
      BaseRegs L y ∧ InputInMem inst y.mem ∧
      (∀ yv : Fin inst.m,
        HoldsLinkedList L.cNextBase (y.mem (L.cHeadBase + yv.val))
          (y.mem (L.cTailBase + yv.val)) ((vertexList inst.vy yv).map Fin.val) y.mem) ∧
      (∀ a, L.lHeadBase ≤ a → a < L.cHeadBase → y.mem a = 0) ∧
      (∀ a, L.aHeadBase ≤ a → a < L.cNextBase → y.mem a = 0) := by
  set L := MemLayout.ofInstance inst
  have hLn : L.n = inst.n := rfl
  have h_lHead_le_cHead : L.lHeadBase ≤ L.cHeadBase := by
    rw [L.cHeadBase_eq, L.lTailBase_eq]; omega
  have h_cHead_m : L.cHeadBase + inst.m = L.cTailBase := L.cTailBase_eq.symm
  have h_cTail_m : L.cTailBase + inst.m = L.aHeadBase := L.aHeadBase_eq.symm
  have h_aHead_le_cNext : L.aHeadBase ≤ L.cNextBase := by
    rw [L.cNextBase_eq, L.lastABase_eq, L.aTailBase_eq]; omega
  have h_vy_n : L.vyBase + inst.n = L.lHeadBase := L.lHeadBase_eq.symm
  have h_cNext_n_le : L.cNextBase + inst.n ≤ L.wordBound := by
    rw [L.wordBound_def, L.totalWords_def, L.outVertBase_eq, L.outOffBase_eq, L.outHdrBase_eq,
      L.bNextBase_eq, L.bTailBase_eq, L.bHeadBase_eq, L.bTrackBase_eq, L.vNextBase_eq]; omega
  have h_n_le_wb : inst.n ≤ L.wordBound := by
    rw [L.wordBound_eq]; omega
  let P (k : ℕ) (d : Data 40) : Prop :=
    BaseRegs L d ∧ InputInMem inst d.mem ∧
    (∀ yv : Fin inst.m,
      HoldsLinkedList L.cNextBase (d.mem (L.cHeadBase + yv.val))
        (d.mem (L.cTailBase + yv.val)) (vertexListPrefix inst k yv) d.mem) ∧
    (∀ a, L.lHeadBase ≤ a → a < L.cHeadBase → d.mem a = 0) ∧
    (∀ a, L.aHeadBase ≤ a → a < L.cNextBase → d.mem a = 0)
  have hbody (d : Data 40) (hd : P (d.regs rS0) d) (hlt : d.regs rS0 < inst.n) :
      ∃ z, ExecWithin w phase1Body d z 18 ∧
        P (d.regs rS0 + 1) z ∧ z.regs rS0 = d.regs rS0 + 1 := by
    obtain ⟨hr, hdin, hC, hzL, hzA⟩ := hd
    let v : Fin inst.n := ⟨d.regs rS0, hlt⟩
    have hv_val : v.val = d.regs rS0 := rfl
    let y₀ : Fin inst.m := inst.vy v
    have hy0_lt : y₀.val < inst.m := y₀.isLt
    have hvy_read : d.mem (L.vyBase + d.regs rS0) = y₀.val := hdin.hvy v
    have hCy0 := hC y₀
    have hv_fresh : v.val ∉ vertexListPrefix inst v.val y₀ := fun hm ↦
      Nat.lt_irrefl _ (vertexListPrefix_lt inst v.val y₀ hm)
    have hfit_vy : Fits w (L.vyBase + d.regs rS0) := hfit.of_le (by omega)
    have hfit_vp1 : Fits w (d.regs rS0 + 1) := hfit.of_le (by omega)
    have hfit_cNext : Fits w (L.cNextBase + d.regs rS0) := hfit.of_le (by omega)
    have hfit_cHead : Fits w (L.cHeadBase + y₀.val) := hfit.of_le (by omega)
    have hfit_cTail : Fits w (L.cTailBase + y₀.val) := hfit.of_le (by omega)
    have hne_cHead_cNext : L.cHeadBase + y₀.val ≠ L.cNextBase + d.regs rS0 := by omega
    have hne_cTail_cNext : L.cTailBase + y₀.val ≠ L.cNextBase + d.regs rS0 := by omega
    refine WP.exists_execWithin ?_
    unfold phase1Body
    by_cases hc0 : d.mem (L.cHeadBase + y₀.val) = 0
    · -- Branch 1: `cHead[y₀] = 0` (`vertexListPrefix inst v.val y₀ = []`)
      have hempty : vertexListPrefix inst v.val y₀ = [] := (hCy0.head_eq_zero_iff).mp hc0
      have hread0 :
          Function.update d.mem (L.cNextBase + d.regs rS0) 0 (L.cHeadBase + y₀.val) = 0 := by
        rw [Function.update_of_ne hne_cHead_cNext, hc0]
      wram_exec [hr.hZero, hr.hOne, hr.hVy, hr.hCNext, hr.hCHead, hr.hCTail,
        hvy_read, hc0, hread0]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
      · exact hr.of_eq fun i hi ↦ by
          have h1 : i ≠ rS9 := fun h ↦ by subst h; simp at hi
          have h2 : i ≠ rS6 := fun h ↦ by subst h; simp at hi
          have h3 : i ≠ rS10 := fun h ↦ by subst h; simp at hi
          have h4 : i ≠ rS4 := fun h ↦ by subst h; simp at hi
          have h5 : i ≠ rS0 := fun h ↦ by subst h; simp at hi
          wram_simp [h1, h2, h3, h4, h5]
      · refine hdin.frame fun a ha ↦ ?_
        change a < L.lHeadBase at ha
        wram_simp [show a ≠ L.cNextBase + d.regs rS0 by omega,
          show a ≠ L.cHeadBase + y₀.val by omega,
          show a ≠ L.cTailBase + y₀.val by omega]
      · intro yv
        have hyv_lt : yv.val < inst.m := yv.isLt
        rw [vertexListPrefix_succ inst v yv]
        by_cases hy : y₀ = yv
        · subst hy
          simp only [y₀, ↓reduceIte, hempty, List.nil_append]
          refine ⟨by wram_simp [show L.cHeadBase + (inst.vy v).val ≠
            L.cTailBase + (inst.vy v).val by omega, hv_val], by wram_simp [hv_val],
            by wram_simp [show L.cNextBase + d.regs rS0 ≠
              L.cTailBase + (inst.vy v).val by omega,
              show L.cNextBase + d.regs rS0 ≠ L.cHeadBase + (inst.vy v).val by omega, hv_val]⟩
        · have hne_y : inst.vy v ≠ yv := hy
          have hne_val : y₀.val ≠ yv.val := fun hval ↦ hy (Fin.ext hval)
          simp only [hne_y, ↓reduceIte]
          wram_simp [show L.cHeadBase + yv.val ≠ L.cTailBase + y₀.val by omega,
            show L.cHeadBase + yv.val ≠ L.cHeadBase + y₀.val by omega,
            show L.cHeadBase + yv.val ≠ L.cNextBase + d.regs rS0 by omega,
            show L.cTailBase + yv.val ≠ L.cTailBase + y₀.val by omega,
            show L.cTailBase + yv.val ≠ L.cHeadBase + y₀.val by omega,
            show L.cTailBase + yv.val ≠ L.cNextBase + d.regs rS0 by omega]
          refine (hC yv).frame fun u hu ↦ ?_
          have hu_lt := vertexListPrefix_lt inst v.val yv hu
          rw [Function.update_of_ne (show L.cNextBase + u ≠ L.cTailBase + y₀.val by omega),
            Function.update_of_ne (show L.cNextBase + u ≠ L.cHeadBase + y₀.val by omega),
            Function.update_of_ne (show L.cNextBase + u ≠ L.cNextBase + d.regs rS0 by omega)]
      · intro a hlo hhi
        wram_simp [show a ≠ L.cTailBase + y₀.val by omega,
          show a ≠ L.cHeadBase + y₀.val by omega,
          show a ≠ L.cNextBase + d.regs rS0 by omega]
        exact hzL a hlo hhi
      · intro a hlo hhi
        wram_simp [show a ≠ L.cTailBase + y₀.val by omega,
          show a ≠ L.cHeadBase + y₀.val by omega,
          show a ≠ L.cNextBase + d.regs rS0 by omega]
        exact hzA a hlo hhi
    · -- Branch 2: `cHead[y₀] ≠ 0` (`vertexListPrefix inst v.val y₀ ≠ []`)
      have hne_list : vertexListPrefix inst v.val y₀ ≠ [] := fun hempty ↦
        hc0 ((hCy0.head_eq_zero_iff).mpr hempty)
      obtain ⟨last, hlast_mem, htl_eq, _⟩ := hCy0.tail_mem_of_ne_nil hne_list
      have hlast_lt : last < d.regs rS0 := vertexListPrefix_lt inst v.val y₀ hlast_mem
      have hread_ne : Function.update d.mem (L.cNextBase + d.regs rS0) 0 (L.cHeadBase + y₀.val) =
          d.mem (L.cHeadBase + y₀.val) := Function.update_of_ne hne_cHead_cNext _ _
      have htail_read : Function.update d.mem (L.cNextBase + d.regs rS0) 0 (L.cTailBase + y₀.val) =
          last + 1 := by rw [Function.update_of_ne hne_cTail_cNext, htl_eq]
      have hfit_last : Fits w last := hfit_vp1.of_le (by omega)
      have hfit_cNext_last : Fits w (L.cNextBase + last) := hfit_cNext.of_le (by omega)
      wram_exec [hr.hZero, hr.hOne, hr.hVy, hr.hCNext, hr.hCHead, hr.hCTail,
        hvy_read, hread_ne, hc0, htl_eq, htail_read]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
      · exact hr.of_eq fun i hi ↦ by
          have h1 : i ≠ rS9 := fun h ↦ by subst h; simp at hi
          have h2 : i ≠ rS6 := fun h ↦ by subst h; simp at hi
          have h3 : i ≠ rS10 := fun h ↦ by subst h; simp at hi
          have h4 : i ≠ rS4 := fun h ↦ by subst h; simp at hi
          have h5 : i ≠ rS11 := fun h ↦ by subst h; simp at hi
          have h6 : i ≠ rS0 := fun h ↦ by subst h; simp at hi
          wram_simp [h1, h2, h3, h4, h5, h6]
      · refine hdin.frame fun a ha ↦ ?_
        change a < L.lHeadBase at ha
        wram_simp [show a ≠ L.cNextBase + last by omega,
          show a ≠ L.cTailBase + y₀.val by omega,
          show a ≠ L.cNextBase + d.regs rS0 by omega]
      · intro yv
        have hyv_lt : yv.val < inst.m := yv.isLt
        rw [vertexListPrefix_succ inst v yv]
        by_cases hy : y₀ = yv
        · subst hy
          simp only [y₀, ↓reduceIte]
          wram_simp [show L.cHeadBase + (inst.vy v).val ≠ L.cNextBase + last by omega,
            show L.cHeadBase + (inst.vy v).val ≠ L.cTailBase + (inst.vy v).val by omega,
            show L.cTailBase + (inst.vy v).val ≠ L.cNextBase + last by omega,
            hne_cHead_cNext]
          have happ := hCy0.append_one_nonempty hne_list hv_fresh
            (vertexListPrefix_nodup inst v.val (inst.vy v))
          have hsub : d.mem (L.cTailBase + y₀.val) - 1 = last := by omega
          rw [hsub] at happ
          refine happ.frame fun u hu ↦ ?_
          have hne_u : L.cNextBase + u ≠ L.cTailBase + (inst.vy v).val := by omega
          by_cases hul : u = last
          · subst hul; simp [hv_val]
          · simp only [Function.update_of_ne (show L.cNextBase + u ≠ L.cNextBase + last by omega),
              Function.update_of_ne hne_u, hv_val]
        · have hne_y : inst.vy v ≠ yv := hy
          have hne_val : y₀.val ≠ yv.val := fun hval ↦ hy (Fin.ext hval)
          simp only [hne_y, ↓reduceIte]
          wram_simp [show L.cHeadBase + yv.val ≠ L.cNextBase + last by omega,
            show L.cHeadBase + yv.val ≠ L.cTailBase + y₀.val by omega,
            show L.cHeadBase + yv.val ≠ L.cNextBase + d.regs rS0 by omega,
            show L.cTailBase + yv.val ≠ L.cNextBase + last by omega,
            show L.cTailBase + yv.val ≠ L.cTailBase + y₀.val by omega,
            show L.cTailBase + yv.val ≠ L.cNextBase + d.regs rS0 by omega]
          refine (hC yv).frame fun u hu ↦ ?_
          have hu_lt := vertexListPrefix_lt inst v.val yv hu
          have hu_ne_last : u ≠ last := by
            intro heq
            subst heq
            simp only [vertexListPrefix, List.mem_map, List.mem_filter,
              decide_eq_true_eq] at hu hlast_mem
            obtain ⟨u₁, ⟨_, hu₁⟩, rfl⟩ := hu
            obtain ⟨u₂, ⟨_, hu₂⟩, heq'⟩ := hlast_mem
            have : u₁ = u₂ := Fin.ext heq'.symm
            subst this
            exact hne_y (hu₂.symm.trans hu₁)
          rw [Function.update_of_ne (show L.cNextBase + u ≠ L.cNextBase + last by omega),
            Function.update_of_ne (show L.cNextBase + u ≠ L.cTailBase + y₀.val by omega),
            Function.update_of_ne (show L.cNextBase + u ≠ L.cNextBase + d.regs rS0 by omega)]
      · intro a hlo hhi
        wram_simp [show a ≠ L.cNextBase + last by omega,
          show a ≠ L.cTailBase + y₀.val by omega,
          show a ≠ L.cNextBase + d.regs rS0 by omega]
        exact hzL a hlo hhi
      · intro a hlo hhi
        wram_simp [show a ≠ L.cNextBase + last by omega,
          show a ≠ L.cTailBase + y₀.val by omega,
          show a ≠ L.cNextBase + d.regs rS0 by omega]
        exact hzA a hlo hhi
  refine WP.exists_execWithin ?_
  unfold phase1Code
  wram_exec
  wram_call (ExecWithin.loop_count (N := inst.n) (T := 18) P
    (fun d hd ↦ hd.1.hN) hbody (by wram_simp; exact Nat.zero_le _)
    ⟨hregs.of_eq fun i hi ↦ by
      have hne : i ≠ rS0 := fun h ↦ by subst h; simp at hi
      wram_simp [hne],
      hin,
      fun yv ↦ by
        have hyv_lt : yv.val < inst.m := yv.isLt
        have h1 : x.mem (L.cHeadBase + yv.val) = 0 := hzero _ (by omega) (by omega)
        have h2 : x.mem (L.cTailBase + yv.val) = 0 := hzero _ (by omega) (by omega)
        wram_simp [h1, h2]
        exact HoldsLinkedList.nil _ _,
      fun a hlo hhi ↦ hzero a hlo (by omega),
      fun a hlo hhi ↦ hzero a (by omega) hhi⟩)
    with y ⟨⟨hr, hyin, hC, hzL, hzA⟩, _⟩
  refine ⟨by wram_simp; omega, hr, hyin, fun yv ↦ ?_, hzL, hzA⟩
  have htake : (List.finRange inst.n).take inst.n = List.finRange inst.n :=
    List.take_of_length_le (by simp)
  rw [vertexList_eq_filter]
  simpa only [vertexListPrefix, htake] using hC yv

end Phase01Proofs

end Papers.arxiv_2608_27096
