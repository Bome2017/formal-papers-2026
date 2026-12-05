module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Emre, Daniel C. Jerison, Ellen
   Veomett, "Connectivity of Districting Metagraphs", arXiv:2606.10152,
   https://arxiv.org/abs/2606.10152, DOI: https://doi.org/10.1007/s44007-026-00252-7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Popcount
public import Papers.arxiv_2606_10152.TriangleDefs

/-!
# Radix Tables and Kernel-Decidable Verifier Definitions for Triangular Domino Certificates

This module defines the kernel-decidable data structures and verifier functions underlying
`Papers.arxiv_2606_10152.DominoCertificate` for Section 2.3 of
`arXiv:2606.10152`:

- `Papers.arxiv_2606_10152.ArrTree`, `Papers.arxiv_2606_10152.Table256`
- `Papers.arxiv_2606_10152.SubCert`, `Papers.arxiv_2606_10152.verifyPacked`,
  `Papers.arxiv_2606_10152.verifySubCert`
- `Papers.arxiv_2606_10152.checkCoverGraph`, `Papers.arxiv_2606_10152.buildSwapMaskTable`,
  `Papers.arxiv_2606_10152.dominoSetOfMask`
-/

@[expose] public section

namespace Papers.arxiv_2606_10152

open Combinatorics.Grid SimpleGraph

/-! ### 1. Radix Lookup Tables (`ArrTree`, `Table256`) and Kernel Bitwise Verifier -/

/-- Binary radix tree for `O(log n)` kernel lookup without deep list recursion. -/
inductive ArrTree (α : Type) : Type
  | empty : ArrTree α
  | leaf : α → ArrTree α
  | node : ArrTree α → ArrTree α → ArrTree α

/-- Look up index `idx` in an `ArrTree` by least-significant-bit branching. -/
def ArrTree.get? {α : Type} : ArrTree α → Nat → Option α
  | .empty, _ => none
  | .leaf x, 0 => some x
  | .leaf _, _ + 1 => none
  | .node l r, idx =>
    match Nat.beq (Nat.land idx 1) 0 with
    | true => l.get? (Nat.shiftRight idx 1)
    | false => r.get? (Nat.shiftRight idx 1)

/-- Check that `p` holds at every leaf of an `ArrTree`. -/
def ArrTree.all {α : Type} (p : α → Bool) : ArrTree α → Bool
  | .empty => true
  | .leaf x => p x
  | .node l r => l.all p && r.all p

/-- Map `f` over every leaf of an `ArrTree`. -/
def ArrTree.map {α β : Type} (f : α → β) : ArrTree α → ArrTree β
  | .empty => .empty
  | .leaf x => .leaf (f x)
  | .node l r => .node (l.map f) (r.map f)

/-- Split a list into its even-indexed and odd-indexed elements. -/
def ArrTree.splitEO {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: r =>
    let p := splitEO r
    (x :: p.1, y :: p.2)

/-- Build a depth-`d` `ArrTree` from a short list (`length ≤ 2 ^ d`). -/
def ArrTree.ofList16 {α : Type} : Nat → List α → ArrTree α
  | _, [] => .empty
  | 0, x :: _ => .leaf x
  | d + 1, xs =>
    let p := splitEO xs
    .node (ofList16 d p.1) (ofList16 d p.2)

/-- Two-level `16 × 16` radix lookup table for up to `256` entries (`stack ≤ 16`). -/
def Table256 (α : Type) : Type := ArrTree (ArrTree α)

/-- Build a `Table256` from a list of `≤ 16` chunks of length `16` (last chunk `≤ 16`). -/
def Table256.ofChunks16 {α : Type} (chunks : List (List α)) : Table256 α :=
  ArrTree.ofList16 4 (chunks.map (ArrTree.ofList16 4))

/-- Look up flat index `idx < 256` in a `Table256`. -/
@[inline] def Table256.get? {α : Type} (t : Table256 α) (idx : Nat) : Option α :=
  match ArrTree.get? t (Nat.shiftRight idx 4) with
  | none => none
  | some sub => ArrTree.get? sub (Nat.land idx 15)

/-- Check `p` across all entries of a `Table256`. -/
def Table256.all {α : Type} (p : α → Bool) (t : Table256 α) : Bool :=
  ArrTree.all (ArrTree.all p) t

/-- Map `f` across all entries of a `Table256`. -/
def Table256.map {α β : Type} (f : α → β) (t : Table256 α) : Table256 β :=
  ArrTree.map (ArrTree.map f) t

/-- Total number of items across a list of chunks. -/
def chunksLen {α : Type} : List (List α) → Nat
  | [] => 0
  | ch :: rest => Nat.add ch.length (chunksLen rest)

/-- Check that every non-last chunk in `chunks` has exact length `16` and the last has `≤ 16`. -/
def checkChunksShape {α : Type} : List (List α) → Bool
  | [] => true
  | [last] => Nat.ble last.length 16
  | ch :: rest => Nat.beq ch.length 16 && checkChunksShape rest

lemma ArrTree.get?_map {α β : Type} (f : α → β) :
    ∀ (t : ArrTree α) (i : Nat), (t.map f).get? i = (t.get? i).map f
  | .empty, _ | .leaf _, 0 | .leaf _, _ + 1 => rfl
  | .node l r, i => by
    simp only [ArrTree.map, ArrTree.get?]
    cases Nat.beq (Nat.land i 1) 0 <;> [exact ArrTree.get?_map f r _; exact ArrTree.get?_map f l _]

lemma ArrTree.all_get? {α : Type} {p : α → Bool} :
    ∀ {t : ArrTree α}, t.all p = true → ∀ {i : Nat} {x : α}, t.get? i = some x → p x = true
  | .empty, _, _, _, hg | .leaf _, _, _ + 1, _, hg => by cases hg
  | .leaf _, h, 0, _, hg => by cases hg; exact h
  | .node l r, h, i, _, hg => by
    simp only [ArrTree.all, Bool.and_eq_true, ArrTree.get?] at h hg
    cases hb : Nat.beq (Nat.land i 1) 0 <;> rw [hb] at hg <;>
      [exact ArrTree.all_get? h.2 hg; exact ArrTree.all_get? h.1 hg]

lemma Table256.get?_map {α β : Type} (f : α → β) (t : Table256 α) (i : Nat) :
    (Table256.map f t).get? i = (t.get? i).map f := by
  unfold Table256.map Table256.get? Table256 at *; rw [ArrTree.get?_map]
  cases ArrTree.get? t (Nat.shiftRight i 4) <;> [rfl; exact ArrTree.get?_map f _ _]

lemma Table256.all_get? {α : Type} {p : α → Bool} {t : Table256 α}
    (h : Table256.all p t = true) {i : Nat} {x : α} (hg : t.get? i = some x) : p x = true := by
  simp only [Table256.all, Table256.get?] at h hg
  cases h1 : ArrTree.get? t (Nat.shiftRight i 4) <;> rw [h1] at hg
  · cases hg
  · exact ArrTree.all_get? (ArrTree.all_get? h h1) hg

private lemma splitEO_spec {α : Type} :
    ∀ (l : List α), (ArrTree.splitEO l).1.length = (l.length + 1) / 2 ∧
      (ArrTree.splitEO l).2.length = l.length / 2 ∧
      (∀ k, (ArrTree.splitEO l).1[k]? = l[2 * k]?) ∧
      (∀ k, (ArrTree.splitEO l).2[k]? = l[2 * k + 1]?)
  | [] => by simp [ArrTree.splitEO]
  | [_] => ⟨by simp [ArrTree.splitEO], by simp [ArrTree.splitEO],
      fun k ↦ by cases k <;> simp [ArrTree.splitEO],
      fun _ ↦ by simp [ArrTree.splitEO]⟩
  | _ :: _ :: r => by
    obtain ⟨hl1, hl2, hg1, hg2⟩ := splitEO_spec r
    refine ⟨by simp [ArrTree.splitEO, hl1]; omega,
      by simp [ArrTree.splitEO, hl2]; omega, ?_, ?_⟩ <;>
      (rintro (_ | k); · rfl
       simp only [ArrTree.splitEO, List.getElem?_cons_succ, hg1, hg2]
       rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]; simp)

private lemma ArrTree.get?_ofList16 {α : Type} :
    ∀ (d : Nat) (xs : List α) (i : Nat), xs.length ≤ 2 ^ d → (ArrTree.ofList16 d xs).get? i = xs[i]?
  | _, [], _, _ => by simp [ArrTree.ofList16, ArrTree.get?]
  | 0, _ :: xs, i, h => by
    obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    cases i <;> simp [ArrTree.ofList16, ArrTree.get?]
  | d + 1, x :: xs, i, h => by
    obtain ⟨hl1, hl2, hg1, hg2⟩ := splitEO_spec (x :: xs)
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    simp only [ArrTree.ofList16, ArrTree.get?,
      show Nat.land i 1 = i % 2 from Nat.and_two_pow_sub_one_eq_mod i 1,
      show Nat.shiftRight i 1 = i / 2 from Nat.shiftRight_eq_div_pow i 1]
    cases hm : Nat.beq (i % 2) 0 <;> dsimp only
    · have hne0 : i % 2 ≠ 0 := fun e ↦ by simp [Nat.beq_eq.mpr e] at hm
      rw [ArrTree.get?_ofList16 d _ _ (by rw [hl2]; omega), hg2, show 2 * (i / 2) + 1 = i by omega]
    · rw [ArrTree.get?_ofList16 d _ _ (by rw [hl1]; omega), hg1,
        show 2 * (i / 2) = i by rw [Nat.beq_eq] at hm; omega]

lemma chunksLen_eq {α : Type} : ∀ (c : List (List α)), chunksLen c = c.flatten.length
  | [] => rfl | _ :: r => by simp [chunksLen, chunksLen_eq r, Nat.add_eq]

private lemma chunksShape_spec {α : Type} :
    ∀ (cs : List (List α)), checkChunksShape cs = true →
      (∀ k, cs.flatten[k]? = (cs[k / 16]?).bind (·[k % 16]?)) ∧ ∀ c ∈ cs, c.length ≤ 16
  | [], _ => ⟨fun _ ↦ by simp, fun _ h ↦ by cases h⟩
  | [last], hs => by
    simp only [checkChunksShape, Nat.ble_eq, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.mem_singleton] at hs ⊢
    refine ⟨fun k ↦ ?_, fun _ e ↦ e ▸ hs⟩
    by_cases h16 : k < 16
    · simp [show k / 16 = 0 by omega, show k % 16 = k by omega]
    · rw [List.getElem?_eq_none (by omega),
        show ([last][k / 16]?) = none from List.getElem?_eq_none (by simp; omega)]; rfl
  | ch :: c2 :: r, hs => by
    simp only [checkChunksShape, Bool.and_eq_true, Nat.beq_eq] at hs
    obtain ⟨hf, hl⟩ := chunksShape_spec (c2 :: r) hs.2
    refine ⟨fun k ↦ ?_, fun _ h ↦ (List.mem_cons.mp h).elim (· ▸ hs.1.le) (hl _)⟩
    rw [List.flatten_cons]; by_cases h16 : k < 16
    · rw [List.getElem?_append_left (by omega), show k / 16 = 0 by omega,
        show k % 16 = k by omega]; simp
    · rw [List.getElem?_append_right (by omega), hs.1, hf (k - 16),
        show k / 16 = (k - 16) / 16 + 1 by omega, show k % 16 = (k - 16) % 16 by omega,
        List.getElem?_cons_succ]

lemma Table256.get?_ofChunks16 {α : Type} {chunks : List (List α)}
    (hsh : checkChunksShape chunks = true) (hlen : chunks.length ≤ 16) (i : Nat) :
    (Table256.ofChunks16 chunks).get? i = chunks.flatten[i]? := by
  obtain ⟨hf, hl⟩ := chunksShape_spec chunks hsh; rw [hf i]
  simp only [Table256.ofChunks16, Table256.get?,
    show Nat.shiftRight i 4 = i / 16 from Nat.shiftRight_eq_div_pow i 4,
    show Nat.land i 15 = i % 16 from Nat.and_two_pow_sub_one_eq_mod i 4]
  rw [ArrTree.get?_ofList16 4 _ _ (by simpa using hlen), List.getElem?_map]
  cases hc : chunks[i / 16]? with
  | none => rfl | some ch => exact ArrTree.get?_ofList16 4 ch _ (hl ch (List.mem_of_getElem? hc))


end Papers.arxiv_2606_10152
