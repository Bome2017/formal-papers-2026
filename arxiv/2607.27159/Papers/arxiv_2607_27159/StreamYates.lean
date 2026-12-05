module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
public import CslibFrontier.Foundations.BooleanAnalysis.CoveringProduct
public import Papers.arxiv_2607_27159.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.ZipTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.WordTransducers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Streaming multi-tape Turing machine trimmed Yates transform and subset convolution

This module provides linear-pass streaming combinators on multi-tape Turing machines,
an LSD streaming radix sort, a single-list cyclic-butterfly trimmed subset zeta and Möbius
transform engine on Hamming-weight-bounded subsets, and a complete `O*(C(n, ≤ a + b))`
multi-tape Turing-machine realization of Björklund–Husfeldt–Kaski–Koivisto trimmed subset
convolution (`Theorem lem:construct`).

## Main definitions

* `Papers.arxiv_2607_27159.streamFoldEmit`: generic single-pass streaming list fold.
* `Papers.arxiv_2607_27159.bitsAndAny`, `Papers.arxiv_2607_27159.bitsAny`,
  `Papers.arxiv_2607_27159.listBoolToBits`: linear-time zip-transducer bit primitives.
* `Papers.arxiv_2607_27159.lexBounded`: all length-`n` bitvectors of Hamming weight `≤ s` in
  strict lexicographic order.
* `Papers.arxiv_2607_27159.trimmedYates`: single-list cyclic-butterfly trimmed zeta/Möbius
  transform on `(ℕ × ℕ)` signed-integer vectors.
* `Papers.arxiv_2607_27159.TrimmedConvInput`, `Papers.arxiv_2607_27159.trimmedConvAlg`,
  `Papers.arxiv_2607_27159.familyConv`: trimmed subset convolution algorithm and specification.
* `Papers.arxiv_2607_27159.exactSizeConvTable`: exact-size subset convolution directly on
  lexicographically ordered tables (used in `Forcing`).

## Main results

* `Papers.arxiv_2607_27159.computableInO_streamFoldEmit`: generic streaming fold complexity.
* `Papers.arxiv_2607_27159.computableInO_bitsAndAny`,
  `Papers.arxiv_2607_27159.computableInO_listBoolToBits`: linear-time transducer bounds.
* `Papers.arxiv_2607_27159.length_lexBounded`: `(lexBounded n s).length = ∑ i ≤ s, C(n, i)`.
* `Papers.arxiv_2607_27159.trimmedYates_correct`: exact equivalence to
  `Cslib.BitString.subsetZeta` and `Cslib.BitString.subsetMobius`.
* `Papers.arxiv_2607_27159.theorem_trimmed_subset_convolution`: correctness and
  `O*(C(n, ≤ a + b))` multi-tape Turing-machine complexity of trimmed subset convolution
  (`Theorem lem:construct`).
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.BitString

/-! ### Generic linear-pass streaming combinators -/

/-- Convert a `ComputableInTimeAndSpace` witness with `BigOLe` time, space, and output-length
bounds into `ComputableInO`. -/
theorem computableInO_of_ts_bigO {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} {T S T' S' : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut T S)
    (hT : T ≼ T') (hS : S ≼ S') (hl : (fun a => (encOut (f a)).length) ≼ S') :
    ComputableInO f encIn encOut T' S' := by
  obtain ⟨k₁, h₁⟩ := hT
  obtain ⟨k₂, h₂⟩ := hS
  obtain ⟨k₃, h₃⟩ := hl
  exact .of_bounds h (k₁ + k₂ + k₃)
    (fun a => (h₁ a).trans (Nat.mul_le_mul_right _ (by omega)))
    (fun a => (h₂ a).trans (Nat.mul_le_mul_right _ (by omega)))
    (fun a => (h₃ a).trans (Nat.mul_le_mul_right _ (by omega)))

/-- Single-pass streaming fold over a list, updating state via `next` and emitting a list of
outputs via `emit` at each element. -/
def streamFoldEmit {α σ β : Type} (next : σ × α → σ) (emit : σ × α → List β) :
    σ → List α → List β
  | _, [] => []
  | s, a :: l => emit (s, a) ++ streamFoldEmit next emit (next (s, a)) l

@[simp] theorem streamFoldEmit_nil {α σ β : Type} (next : σ × α → σ) (emit : σ × α → List β)
    (s : σ) : streamFoldEmit next emit s [] = [] := by rfl

@[simp] theorem streamFoldEmit_cons {α σ β : Type} (next : σ × α → σ) (emit : σ × α → List β)
    (s : σ) (a : α) (l : List α) :
    streamFoldEmit next emit s (a :: l) =
      emit (s, a) ++ streamFoldEmit next emit (next (s, a)) l := by rfl

/-- Encoding of `streamFoldEmit` matches `Turing.MultiTapeTM.streamEmit`. -/
theorem encList_streamFoldEmit {α σ β : Type} (encB : β ↪ List Bool)
    (next : σ × α → σ) (emit : σ × α → List β) (s : σ) (l : List α) :
    encList encB (streamFoldEmit next emit s l) =
      streamEmit next (fun p => encList encB (emit p)) s l := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    simp only [streamFoldEmit, encList_append, streamEmit, ih]

/-- `streamFoldEmit` over an appended list threads the intermediate state via `List.foldl`. -/
theorem streamFoldEmit_append {α σ β : Type} (next : σ × α → σ) (emit : σ × α → List β)
    (s : σ) (l₁ l₂ : List α) :
    streamFoldEmit next emit s (l₁ ++ l₂) =
      streamFoldEmit next emit s l₁ ++
        streamFoldEmit next emit (l₁.foldl (fun st a => next (st, a)) s) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons a l₁ ih =>
    simp only [List.cons_append, streamFoldEmit, List.foldl_cons, List.append_assoc, ih]

/-- `streamFoldEmit` is computable in linear number of passes times polynomial in `B p`. -/
theorem computableInO_streamFoldEmit {α σ β : Type}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encB : β ↪ List Bool}
    {next : σ × α → σ} {emit : σ × α → List β}
    (hnext : ComputableInPolyTime next (encPair encS encA) encS)
    (hemit : ComputableInPolyTime emit (encPair encS encA) (encList encB))
    (B : σ × List α → ℕ)
    (hS : ∀ p j, j ≤ p.2.length → (encS (streamState p.1 next p.2 j)).length ≤ B p)
    (hA : ∀ p j (hj : j < p.2.length), (encA p.2[j]).length ≤ B p) :
    ∃ d, ComputableInO (fun p : σ × List α => streamFoldEmit next emit p.1 p.2)
      (encPair encS (encList encA)) (encList encB)
      (fun p => (encPair encS (encList encA) p).length + (p.2.length + 1) * (B p + 1) ^ d)
      (fun p => (encPair encS (encList encA) p).length + (p.2.length + 1) * (B p + 1) ^ d) := by
  obtain ⟨c, d, h⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encA := encA) (encS := encS) (encB := encB)
    (encIn := encPair encS (encList encA))
    (init := Prod.fst) (elems := Prod.snd)
    (fun _ => rfl)
    hnext hemit
    (g := fun p : σ × List α => streamFoldEmit next emit p.1 p.2)
    (fun p => encList_streamFoldEmit encB next emit p.1 p.2)
    (lMax := B) hS hA
  have hT : (fun p : σ × List α =>
      c * ((encPair encS (encList encA) p).length +
        (p.2.length + 1) * (B p + 1) ^ d + 1)) ≼
      fun p => (encPair encS (encList encA) p).length + (p.2.length + 1) * (B p + 1) ^ d :=
    ⟨2 * c, fun p => by
      have h1 : 1 ≤ (p.2.length + 1) * (B p + 1) ^ d :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
      nlinarith⟩
  have hSp : (fun p : σ × List α => c * ((B p + 1) ^ d + 1)) ≼
      fun p => (encPair encS (encList encA) p).length + (p.2.length + 1) * (B p + 1) ^ d :=
    ⟨2 * c, fun p => by
      have h1 : (B p + 1) ^ d ≤ (p.2.length + 1) * (B p + 1) ^ d :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have h2 : 1 ≤ (B p + 1) ^ d := Nat.pow_pos (Nat.succ_pos _)
      nlinarith⟩
  exact ⟨d, computableInO_of_ts_bigO h hT hSp ((BigOLe.of_le h.length_le).trans hT)⟩

/-- Stateless streaming `flatMap` with parameter `π` equals `streamFoldEmit` with constant state. -/
theorem streamFoldEmit_const_state {α π β : Type} (f : π × α → List β) (p : π) (l : List α) :
    streamFoldEmit (fun q : π × α => q.1) f p l = l.flatMap fun a => f (p, a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [streamFoldEmit, List.flatMap_cons, ih]

private theorem streamState_fst {α π : Type} (p : π) (l : List α) (j : ℕ) :
    streamState p (fun q : π × α => q.1) l j = p := by
  unfold streamState
  induction l.take j with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Linear-pass streaming `flatMap` with a polynomial-time per-element callback. -/
theorem computableInO_streamFlatMap {α π β : Type}
    {encA : α ↪ List Bool} {encP : π ↪ List Bool} {encB : β ↪ List Bool}
    {f : π × α → List β}
    (hf : ComputableInPolyTime f (encPair encP encA) (encList encB)) :
    ∃ d, ComputableInO (fun p : π × List α => p.2.flatMap fun a => f (p.1, a))
      (encPair encP (encList encA)) (encList encB)
      (fun p => (encPair encP (encList encA) p).length +
        (p.2.length + 1) *
          ((encP p.1).length + listMax (fun a => (encA a).length) p.2 + 1) ^ d)
      (fun p => (encPair encP (encList encA) p).length +
        (p.2.length + 1) *
          ((encP p.1).length + listMax (fun a => (encA a).length) p.2 + 1) ^ d) := by
  obtain ⟨d, h⟩ := computableInO_streamFoldEmit (encA := encA) (encS := encP) (encB := encB)
    (next := fun q : π × α => q.1) (emit := f)
    (fst encP encA) hf
    (fun p => (encP p.1).length + listMax (fun a => (encA a).length) p.2)
    (fun p j _ => by rw [streamState_fst]; omega)
    (fun p j hj => (le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj)).trans
      (Nat.le_add_left _ _))
  refine ⟨d, h.of_enc_eq fun p => ?_⟩
  simp only [streamFoldEmit_const_state]

/-- Linear-pass streaming `map` with a polynomial-time per-element callback. -/
theorem computableInO_streamMap {α π β : Type}
    {encA : α ↪ List Bool} {encP : π ↪ List Bool} {encB : β ↪ List Bool}
    {f : π × α → β}
    (hf : ComputableInPolyTime f (encPair encP encA) encB) :
    ∃ d, ComputableInO (fun p : π × List α => p.2.map fun a => f (p.1, a))
      (encPair encP (encList encA)) (encList encB)
      (fun p => (encPair encP (encList encA) p).length +
        (p.2.length + 1) *
          ((encP p.1).length + listMax (fun a => (encA a).length) p.2 + 1) ^ d)
      (fun p => (encPair encP (encList encA) p).length +
        (p.2.length + 1) *
          ((encP p.1).length + listMax (fun a => (encA a).length) p.2 + 1) ^ d) := by
  have hsing : ComputableInPolyTime (fun q : π × α => [f q]) (encPair encP encA) (encList encB) :=
    hf.cons' (const [])
  obtain ⟨d, h⟩ := computableInO_streamFlatMap hsing
  refine ⟨d, h.of_enc_eq fun p => ?_⟩
  congr 1
  induction p.2 with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ih]

/-- Linear-pass streaming `filter` with a polynomial-time predicate. -/
theorem computableInO_streamFilter {α π : Type}
    {encA : α ↪ List Bool} {encP : π ↪ List Bool}
    {t : π × α → Bool}
    (ht : ComputableInPolyTime t (encPair encP encA) encBool) :
    ∃ d, ComputableInO (fun p : π × List α => p.2.filter fun a => t (p.1, a))
      (encPair encP (encList encA)) (encList encA)
      (fun p => (encPair encP (encList encA) p).length +
        (p.2.length + 1) *
          ((encP p.1).length + listMax (fun a => (encA a).length) p.2 + 1) ^ d)
      (fun p => (encPair encP (encList encA) p).length +
        (p.2.length + 1) *
          ((encP p.1).length + listMax (fun a => (encA a).length) p.2 + 1) ^ d) := by
  have hf : ComputableInPolyTime (fun q : π × α => if t q then [q.2] else [])
      (encPair encP encA) (encList encA) :=
    ht.ite ((snd encP encA).cons' (const [])) (const [])
  obtain ⟨d, h⟩ := computableInO_streamFlatMap hf
  refine ⟨d, h.of_enc_eq fun p => ?_⟩
  congr 1
  induction p.2 with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.filter_cons, ih]
    cases t (p.1, a) <;> simp

/-! ### Linear-time zip-transducer bit primitives -/

/-- Test whether two bitstrings share a position where both bits are `true`. -/
def bitsAndAny (u v : List Bool) : Bool :=
  (u.zip v).any fun p => p.1 && p.2

/-- Test whether a bitstring contains at least one `true` bit. -/
def bitsAny (u : List Bool) : Bool :=
  u.any id

private def bitsAndAnyTransducer : ZipTransducer Bool where
  q₀ := false
  step q x := match x with
    | (some a, some b) => (q || (a && b), [])
    | _ => (q, [])
  final q := [q]
  length_step_le q x := by rcases x with ⟨_ | a, _ | b⟩ <;> simp
  length_final_le _ := by simp

private theorem bitsAndAnyTransducer_run (q : Bool) (u v : List Bool) :
    bitsAndAnyTransducer.run q u v = [q || bitsAndAny u v] := by
  induction u generalizing q v with
  | nil =>
    induction v generalizing q with
    | nil =>
      rw [ZipTransducer.run_nil_nil]
      simp [bitsAndAnyTransducer, bitsAndAny]
    | cons b v ihv =>
      rw [ZipTransducer.run_nil_cons]
      simpa [bitsAndAnyTransducer, bitsAndAny] using ihv q
  | cons a u ihu =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      simpa [bitsAndAnyTransducer, bitsAndAny] using ihu q []
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      change [] ++ bitsAndAnyTransducer.run (q || (a && b)) u v = _
      rw [List.nil_append, ihu]
      simp [bitsAndAny, Bool.or_assoc]

/-- `bitsAndAny` is computable in linear time via a 2-state `ZipTransducer`. -/
theorem computableInO_bitsAndAny :
    ComputableInO (fun p : List Bool × List Bool => bitsAndAny p.1 p.2)
      (encPair encBits encBits) encBool
      (fun p => (encPair encBits encBits p).length)
      (fun p => (encPair encBits encBits p).length) := by
  have h := bitsAndAnyTransducer.computableInDegree (enc₁ := encBits) (enc₂ := encBits)
    (encOut := encBool) (f := fun p : List Bool × List Bool => bitsAndAny p.1 p.2) (fun p => by
      rw [encBool_apply, bitsAndAnyTransducer_run]
      simp [bitsAndAnyTransducer])
  exact h.inO_one

private def bitsAnyTransducer : ZipTransducer Bool where
  q₀ := false
  step q x := match x with
    | (_, some b) => (q || b, [])
    | _ => (q, [])
  final q := [q]
  length_step_le q x := by rcases x with ⟨_ | a, _ | b⟩ <;> simp
  length_final_le _ := by simp

private theorem bitsAnyTransducer_run (q : Bool) (v : List Bool) :
    bitsAnyTransducer.run q [] v = [q || bitsAny v] := by
  induction v generalizing q with
  | nil =>
    rw [ZipTransducer.run_nil_nil]
    simp [bitsAnyTransducer, bitsAny]
  | cons b v ih =>
    rw [ZipTransducer.run_nil_cons]
    change [] ++ bitsAnyTransducer.run (q || b) [] v = _
    rw [List.nil_append, ih]
    simp [bitsAny, Bool.or_assoc]

/-- `bitsAny` is computable in linear time on raw bitstrings. -/
theorem computableInO_bitsAny :
    ComputableInO bitsAny encBits encBool
      (fun u => u.length) (fun u => u.length) := by
  have hpair := (bitsAnyTransducer.computableInDegree (enc₁ := encUnit) (enc₂ := encBits)
    (encOut := encBool) (f := fun p : Unit × List Bool => bitsAny p.2) (fun p => by
      rw [encBool_apply, encUnit_apply, encBits_apply, bitsAnyTransducer_run]
      simp [bitsAnyTransducer])).inO_one
  have hwrap : ComputableInO (fun u : List Bool => ((), u)) encBits (encPair encUnit encBits)
      (fun u => u.length) (fun u => u.length) := by
    have hp := (ComputableInO.const (encIn := encBits) (encMid := encUnit) ()).prod
      (ComputableInO.id' (encMid := encBits))
    exact hp.mono 2 (fun _ => by simp only [encBits_apply]; omega)
      (fun _ => by simp only [encBits_apply]; omega)
  exact (hpair.comp hwrap).mono 4 (fun u => by
    simp only [length_encPair, encUnit_apply, List.length_nil, encBits_apply]
    omega) (fun u => by
    simp only [length_encPair, encUnit_apply, List.length_nil, encBits_apply]
    omega)

/-! ### Converting framed `encList encBool` to raw `encBits` in linear time -/

/-- Decode a framed list of booleans (`encList encBool`) into a raw bitstring (`encBits`). -/
def listBoolToBits (l : List Bool) : List Bool := l

private def unframeBoolTransducer : ZipTransducer (Fin 3) where
  q₀ := 0
  step q x := match q.val, x.2 with
    | 0, some _ => (1, [])
    | 1, some b => (2, [b])
    | _, _ => (0, [])
  final _ := []
  length_step_le q x := by
    rcases q with ⟨q, hq⟩
    rcases x with ⟨_, _ | b⟩ <;> interval_cases q <;> simp
  length_final_le _ := by simp

private theorem unframeBoolTransducer_run (l : List Bool) :
    unframeBoolTransducer.run 0 [] (encList encBool l) = l := by
  induction l with
  | nil =>
    rw [encList_nil, ZipTransducer.run_nil_nil]
    rfl
  | cons b l ih =>
    rw [encList_cons, encBool_apply, frame_cons, frame_nil]
    simp only [List.cons_append, List.nil_append]
    rw [ZipTransducer.run_nil_cons, ZipTransducer.run_nil_cons, ZipTransducer.run_nil_cons]
    simpa [unframeBoolTransducer] using ih

/-- Decoding `encList encBool` to raw `encBits` takes linear time. -/
theorem computableInO_listBoolToBits :
    ComputableInO listBoolToBits (encList encBool) encBits
      (fun l => (encList encBool l).length) (fun l => (encList encBool l).length) := by
  have hpair := (unframeBoolTransducer.computableInDegree (enc₁ := encUnit)
    (enc₂ := encList encBool) (encOut := encBits)
    (f := fun p : Unit × List Bool => listBoolToBits p.2) (fun p => by
      rw [encBits_apply, encUnit_apply]
      exact (unframeBoolTransducer_run p.2).symm)).inO_one
  have hwrap : ComputableInO (fun l : List Bool => ((), l))
      (encList encBool) (encPair encUnit (encList encBool))
      (fun l => (encList encBool l).length) (fun l => (encList encBool l).length) := by
    have hp := (ComputableInO.const (encIn := encList encBool) (encMid := encUnit) ()).prod
      (ComputableInO.id' (encMid := encList encBool))
    exact hp.mono 2 (fun _ => by omega) (fun _ => by omega)
  exact (hpair.comp hwrap).mono 4 (fun l => by
    simp only [length_encPair, encUnit_apply, List.length_nil]
    omega) (fun l => by
    simp only [length_encPair, encUnit_apply, List.length_nil]
    omega)

/-! ### Lexicographic bounded-weight bitvectors -/

/-- Hamming weight (number of `true` entries) of a bitvector. -/
def bitWeight (bs : List Bool) : ℕ := bs.count true

@[simp] theorem bitWeight_nil : bitWeight [] = 0 := by rfl

@[simp] theorem bitWeight_cons (b : Bool) (bs : List Bool) :
    bitWeight (b :: bs) = (if b then 1 else 0) + bitWeight bs := by
  cases b <;> simp [bitWeight, Nat.add_comm]

theorem bitWeight_append (u v : List Bool) :
    bitWeight (u ++ v) = bitWeight u + bitWeight v := by
  simp [bitWeight, List.count_append]

/-- Subset of `Fin n` indicated by a bitvector `bs`. -/
def setOfBits (n : ℕ) (bs : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => bs.getD i.val false = true

theorem mem_setOfBits_iff {n : ℕ} {bs : List Bool} {i : Fin n} :
    i ∈ setOfBits n bs ↔ bs.getD i.val false = true := by
  simp [setOfBits]

/-- Length-`n` indicator bitvector of a subset `S : Finset (Fin n)`. -/
def bitsOfFinset {n : ℕ} (S : Finset (Fin n)) : List Bool :=
  (List.range n).map fun i => if h : i < n then decide (⟨i, h⟩ ∈ S) else false

theorem length_bitsOfFinset {n : ℕ} (S : Finset (Fin n)) :
    (bitsOfFinset S).length = n := by
  simp [bitsOfFinset]

theorem getD_bitsOfFinset {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (bitsOfFinset S).getD i.val false = decide (i ∈ S) := by
  rw [bitsOfFinset, List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map,
    List.getElem_range]
  simp [i.isLt]

theorem setOfBits_bitsOfFinset {n : ℕ} (S : Finset (Fin n)) :
    setOfBits n (bitsOfFinset S) = S := by
  ext i
  simp only [setOfBits, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [getD_bitsOfFinset]
  simp

theorem bitsOfFinset_setOfBits {n : ℕ} {bs : List Bool} (hbs : bs.length = n) :
    bitsOfFinset (setOfBits n bs) = bs := by
  refine List.ext_getElem (by rw [length_bitsOfFinset, hbs]) fun i hi₁ hi₂ => ?_
  have hi : i < n := by omega
  rw [← List.getD_eq_getElem _ false hi₁, getD_bitsOfFinset (setOfBits n bs) ⟨i, hi⟩]
  simp only [setOfBits, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [List.getD_eq_getElem _ _ hi₂]
  cases bs[i] <;> rfl

theorem bitWeight_eq_card_setOfBits {n : ℕ} {bs : List Bool} (hbs : bs.length = n) :
    bitWeight bs = (setOfBits n bs).card := by
  have haux : ∀ (m : ℕ) (l : List Bool), l.length = m →
      l.count true = (Finset.univ.filter fun i : Fin m => l.getD i.val false = true).card := by
    intro m l hl
    induction m generalizing l with
    | zero =>
      cases l with
      | nil => simp
      | cons => simp at hl
    | succ m ih =>
      cases l with
      | nil => simp at hl
      | cons b l =>
        have hl' : l.length = m := by simpa using hl
        have hsplit : (Finset.univ.filter fun i : Fin (m + 1) =>
            (b :: l).getD i.val false = true).card =
            (if b = true then 1 else 0) +
              (Finset.univ.filter fun i : Fin m => l.getD i.val false = true).card := by
          rw [Finset.card_filter, Fin.sum_univ_succ]
          simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ,
            Finset.card_filter]
        rw [hsplit, ← ih l hl']
        cases b <;> simp [Nat.add_comm]
  exact haux n bs hbs

/-- All bitvectors of length `m` and Hamming weight at most `s`, in strict lexicographic order. -/
def lexBounded : ℕ → ℕ → List (List Bool)
  | 0, _ => [[]]
  | m + 1, s =>
    (lexBounded m s).flatMap fun bs =>
      if bitWeight bs < s then [bs ++ [false], bs ++ [true]] else [bs ++ [false]]

theorem lexBounded_zero (s : ℕ) : lexBounded 0 s = [[]] := by rfl

theorem lexBounded_succ (m s : ℕ) :
    lexBounded (m + 1) s =
      (lexBounded m s).flatMap fun bs =>
        if bitWeight bs < s then [bs ++ [false], bs ++ [true]] else [bs ++ [false]] := by rfl

/-- Recursive head-bit decomposition of `lexBounded (m + 1) s`. -/
theorem lexBounded_succ_head (m s : ℕ) :
    lexBounded (m + 1) s =
      (lexBounded m s).map (false :: ·) ++
        if s = 0 then [] else (lexBounded m (s - 1)).map (true :: ·) := by
  induction m generalizing s with
  | zero =>
    cases s <;> simp [lexBounded]
  | succ m ih =>
    conv_lhs => rw [lexBounded, ih s, List.flatMap_append]
    congr 1
    · conv_rhs => rw [lexBounded]
      rw [List.flatMap_map, List.map_flatMap]
      congr 1; funext bs
      simp only [bitWeight_cons, Bool.false_eq_true, ↓reduceIte, zero_add]
      split_ifs <;> simp
    · cases s with
      | zero => simp
      | succ s' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        conv_rhs => rw [lexBounded]
        rw [List.flatMap_map, List.map_flatMap]
        congr 1; funext bs
        simp only [bitWeight_cons, ↓reduceIte]
        by_cases h : bitWeight bs < s'
        · have h' : 1 + bitWeight bs < s' + 1 := by omega
          simp [h, h']
        · have h' : ¬ 1 + bitWeight bs < s' + 1 := by omega
          simp [h, h']

/-- Membership characterization of `lexBounded n s`. -/
theorem mem_lexBounded_iff {n s : ℕ} {bs : List Bool} :
    bs ∈ lexBounded n s ↔ bs.length = n ∧ bitWeight bs ≤ s := by
  induction n generalizing s bs with
  | zero =>
    simp only [lexBounded, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ n ih =>
    rw [lexBounded_succ_head]
    cases bs with
    | nil =>
      simp only [List.mem_append, List.mem_map, List.length_nil, Nat.zero_ne_add_one, false_and,
        iff_false, not_or]
      constructor
      · rintro ⟨_, _, h⟩; exact List.cons_ne_nil _ _ h
      · intro h
        split_ifs at h
        · exact List.not_mem_nil h
        · rcases List.mem_map.mp h with ⟨_, _, heq⟩; exact List.cons_ne_nil _ _ heq
    | cons b bs =>
      cases b with
      | false =>
        simp only [List.mem_append, List.mem_map, List.cons.injEq, true_and,
          List.length_cons, Nat.add_right_cancel_iff, bitWeight_cons,
          Bool.false_eq_true, ↓reduceIte, zero_add]
        constructor
        · rintro (⟨bs', hbs', rfl⟩ | h)
          · exact ih.mp hbs'
          · split_ifs at h
            · exact absurd h List.not_mem_nil
            · rcases List.mem_map.mp h with ⟨_, _, heq⟩
              exact absurd (List.cons.inj heq).1 (by decide)
        · intro h
          exact Or.inl ⟨bs, ih.mpr h, rfl⟩
      | true =>
        simp only [List.mem_append, List.length_cons, Nat.add_right_cancel_iff, bitWeight_cons,
          ↓reduceIte]
        have hnotL : (true :: bs) ∉ (lexBounded n s).map (false :: ·) := by
          intro h
          rcases List.mem_map.mp h with ⟨_, _, heq⟩
          exact absurd (List.cons.inj heq).1 (by decide)
        simp only [hnotL, false_or]
        cases s with
        | zero => simp
        | succ s' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            List.mem_map, List.cons.injEq, true_and, exists_eq_right, ih]
          omega

/-- Strict lexicographic order on bitstrings (`false < true`). -/
def lexLt : List Bool → List Bool → Prop
  | [], [] => False
  | a :: u, b :: v => (a = false ∧ b = true) ∨ (a = b ∧ lexLt u v)
  | _, _ => False

theorem lexLt_cons_iff (a b : Bool) (u v : List Bool) :
    lexLt (a :: u) (b :: v) ↔ (a = false ∧ b = true) ∨ (a = b ∧ lexLt u v) := by rfl

/-- `bitWeight` is polynomial-time computable on raw bitvectors. -/
theorem computableInPolyTime_bitWeight :
    ComputableInPolyTime bitWeight encBits encUnary := by
  have heq : bitWeight = fun bs => (bs.filter fun b => b).length := by
    funext bs
    simp [bitWeight, List.count_eq_length_filter]
  rw [heq]
  exact (ComputableInPolyTime.length_list encBool).comp
    (ComputableInPolyTime.bitsToList.comp
      (ComputableInPolyTime.bitsFilterWithInput (by fun_prop)
        (ComputableInPolyTime.snd encBits encBool)))

theorem lexLt_irrefl (u : List Bool) : ¬ lexLt u u := by
  induction u with
  | nil => simp [lexLt]
  | cons a u ih =>
    simp only [lexLt, not_or]
    exact ⟨by cases a <;> simp, fun ⟨_, h⟩ => ih h⟩

theorem lexLt_trans {u v w : List Bool} (h1 : lexLt u v) (h2 : lexLt v w) : lexLt u w := by
  induction u generalizing v w with
  | nil => cases v <;> simp [lexLt] at h1
  | cons a u ih =>
    cases v with
    | nil => simp [lexLt] at h1
    | cons b v =>
      cases w with
      | nil => simp [lexLt] at h2
      | cons c w =>
        simp only [lexLt] at h1 h2 ⊢
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, h1⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨rfl, h2⟩
        · exact absurd h2a (by decide)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inl ⟨h2a, h2b⟩
        · exact Or.inr ⟨rfl, ih h1 h2⟩

theorem lexLt_trichotomy {u v : List Bool} (hlen : u.length = v.length) :
    lexLt u v ∨ u = v ∨ lexLt v u := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact Or.inr (Or.inl rfl)
    | cons => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have hlen' : u.length = v.length := by simpa using hlen
      cases a <;> cases b
      · rcases ih hlen' with h | rfl | h
        · exact Or.inl (Or.inr ⟨rfl, h⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · rcases ih hlen' with h | rfl | h
        · exact Or.inl (Or.inr ⟨rfl, h⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))

/-- Two strictly `lexLt`-sorted lists of equal-length bitvectors with the same elements are
equal. -/
theorem eq_of_pairwise_lexLt {L₁ L₂ : List (List Bool)} {n : ℕ}
    (hp₁ : L₁.Pairwise lexLt) (hp₂ : L₂.Pairwise lexLt)
    (hl₁ : ∀ x ∈ L₁, x.length = n) (hl₂ : ∀ x ∈ L₂, x.length = n)
    (hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons y ys => exact absurd ((hmem y).mpr List.mem_cons_self) List.not_mem_nil
  | cons x xs ih =>
    cases L₂ with
    | nil => exact absurd ((hmem x).mp List.mem_cons_self) List.not_mem_nil
    | cons y ys =>
      rw [List.pairwise_cons] at hp₁ hp₂
      have hx_in : x ∈ y :: ys := (hmem x).mp List.mem_cons_self
      have hy_in : y ∈ x :: xs := (hmem y).mpr List.mem_cons_self
      have hxy : x = y := by
        rcases List.mem_cons.mp hx_in with rfl | hx_ys
        · rfl
        · rcases List.mem_cons.mp hy_in with rfl | hy_xs
          · rfl
          · exact absurd (lexLt_trans (hp₁.1 y hy_xs) (hp₂.1 x hx_ys)) (lexLt_irrefl x)
      subst hxy
      congr 1
      refine ih hp₁.2 hp₂.2 (fun z hz => hl₁ z (List.mem_cons_of_mem _ hz))
        (fun z hz => hl₂ z (List.mem_cons_of_mem _ hz)) fun z => ?_
      have hzx : z ≠ x → (z ∈ xs ↔ z ∈ ys) := fun hne => by
        have := hmem z
        simp only [List.mem_cons, hne, false_or] at this
        exact this
      by_cases h : z = x
      · subst h
        have h1 : z ∉ xs := fun hz => lexLt_irrefl z (hp₁.1 z hz)
        have h2 : z ∉ ys := fun hz => lexLt_irrefl z (hp₂.1 z hz)
        simp [h1, h2]
      · exact hzx h

/-- `lexBounded n s` is strictly sorted under `lexLt`. -/
theorem pairwise_lexLt_lexBounded (n s : ℕ) : (lexBounded n s).Pairwise lexLt := by
  induction n generalizing s with
  | zero => simp [lexBounded]
  | succ n ih =>
    rw [lexBounded_succ_head]
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (ih s).imp fun h => Or.inr ⟨rfl, h⟩
    · split_ifs
      · simp
      · rw [List.pairwise_map]
        exact (ih (s - 1)).imp fun h => Or.inr ⟨rfl, h⟩
    · intro a ha b hb
      rcases List.mem_map.mp ha with ⟨u, _, rfl⟩
      split_ifs at hb
      · simp at hb
      · rcases List.mem_map.mp hb with ⟨v, _, rfl⟩
        exact Or.inl ⟨rfl, rfl⟩

/-- `lexBounded n s` is duplicate-free. -/
theorem nodup_lexBounded (n s : ℕ) : (lexBounded n s).Nodup :=
  (pairwise_lexLt_lexBounded n s).imp fun {a b} (h : lexLt a b) (heq : a = b) =>
    lexLt_irrefl a (heq ▸ h)

/-- Exact length of `lexBounded n s`: `∑_{i ≤ s} C(n, i)`. -/
theorem length_lexBounded (n s : ℕ) :
    (lexBounded n s).length = ∑ i ∈ Finset.range (s + 1), n.choose i := by
  have hbij : (lexBounded n s).toFinset.card =
      ((Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card ≤ s).card := by
    refine Finset.card_bij (fun bs _ => setOfBits n bs) ?_ ?_ ?_
    · intro bs hbs
      have hmem := mem_lexBounded_iff.mp (List.mem_toFinset.mp hbs)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← bitWeight_eq_card_setOfBits hmem.1]
      exact hmem.2
    · intro bs₁ hbs₁ bs₂ hbs₂ heq
      have h1 := (mem_lexBounded_iff.mp (List.mem_toFinset.mp hbs₁)).1
      have h2 := (mem_lexBounded_iff.mp (List.mem_toFinset.mp hbs₂)).1
      rw [← bitsOfFinset_setOfBits h1, ← bitsOfFinset_setOfBits h2, heq]
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      refine ⟨bitsOfFinset S, List.mem_toFinset.mpr (mem_lexBounded_iff.mpr ?_),
        setOfBits_bitsOfFinset S⟩
      refine ⟨length_bitsOfFinset S, ?_⟩
      rw [bitWeight_eq_card_setOfBits (length_bitsOfFinset S), setOfBits_bitsOfFinset]
      exact hS
  rw [← List.toFinset_card_of_nodup (nodup_lexBounded n s), hbij]
  have hpart : ((Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card ≤ s) =
      (Finset.range (s + 1)).biUnion fun i => (Finset.univ : Finset (Fin n)).powersetCard i := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h; exact ⟨S.card, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun S hSi hSj => by
      rw [Finset.mem_powersetCard] at hSi hSj
      exact hij (hSi.2.symm.trans hSj.2)

/-- Helper: `∑ i ∈ range (s + 1), m.choose i` is monotone in `m`. -/
private theorem sum_choose_mono_left {m n s : ℕ} (h : m ≤ n) :
    ∑ i ∈ Finset.range (s + 1), m.choose i ≤ ∑ i ∈ Finset.range (s + 1), n.choose i :=
  Finset.sum_le_sum fun _ _ => Nat.choose_le_choose _ h

/-! ### Streaming construction of `lexBounded n s` -/

private def lexExtendStep (p : ℕ × List (List Bool)) : ℕ × List (List Bool) :=
  (p.1, p.2.flatMap fun bs =>
    if bitWeight bs < p.1 then [bs ++ [false], bs ++ [true]] else [bs ++ [false]])

private theorem iterate_lexExtendStep (s k : ℕ) :
    lexExtendStep^[k] (s, [[]]) = (s, lexBounded k s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

private theorem computableInO_lexExtendStep :
    ∃ d, ComputableInO lexExtendStep (encPair encUnary (encList encBits))
      (encPair encUnary (encList encBits))
      (fun p => (encPair encUnary (encList encBits) p).length +
        (p.2.length + 1) * (p.1 + listMax List.length p.2 + 1) ^ d)
      (fun p => (encPair encUnary (encList encBits) p).length +
        (p.2.length + 1) * (p.1 + listMax List.length p.2 + 1) ^ d) := by
  have hcb : ComputableInPolyTime
      (fun q : ℕ × List Bool =>
        if bitWeight q.2 < q.1 then [q.2 ++ [false], q.2 ++ [true]] else [q.2 ++ [false]])
      (encPair encUnary encBits) (encList encBits) := by
    have hlt : ComputableInPolyTime (fun q : ℕ × List Bool => decide (bitWeight q.2 < q.1))
        (encPair encUnary encBits) encBool :=
      binary_lt'
        (unary_to_binary.comp (computableInPolyTime_bitWeight.comp (snd encUnary encBits)))
        (unary_to_binary.comp (fst encUnary encBits))
    have hf0 : ComputableInPolyTime (fun q : ℕ × List Bool => q.2 ++ [false])
        (encPair encUnary encBits) encBits :=
      bitsAppend (snd encUnary encBits) (const [false])
    have hf1 : ComputableInPolyTime (fun q : ℕ × List Bool => q.2 ++ [true])
        (encPair encUnary encBits) encBits :=
      bitsAppend (snd encUnary encBits) (const [true])
    exact hlt.ite_decide (hf0.cons' (hf1.cons' (const []))) (hf0.cons' (const []))
  obtain ⟨d, hf⟩ := computableInO_streamFlatMap hcb
  have hpair := (ComputableInO.fst encUnary (encList encBits)).prod hf
  refine ⟨d, hpair.mono 4 (fun p => ?_) (fun p => ?_)⟩
  all_goals
    have hlen : (encUnary p.1).length = p.1 := by simp [encUnary_apply]
    have hfst : (encUnary p.1).length ≤ (encPair encUnary (encList encBits) p).length := by
      rw [length_encPair]; omega
    have hlm : listMax (fun a => (encBits a).length) p.2 = listMax List.length p.2 := by
      simp [encBits_apply]
    rw [hlen, hlm]
    omega

/-- `lexBounded n s` is computable on a multi-tape Turing machine in time
`O*(∑_{i ≤ s} C(n, i))`. -/
theorem computableInO_lexBounded :
    ∃ d, ComputableInO (fun p : ℕ × ℕ => lexBounded p.1 p.2)
      (encPair encUnary encUnary) (encList encBits)
      (fun p => (∑ i ∈ Finset.range (p.2 + 1), p.1.choose i) * (p.1 + p.2 + 1) ^ d)
      (fun p => (∑ i ∈ Finset.range (p.2 + 1), p.1.choose i) * (p.1 + p.2 + 1) ^ d) := by
  obtain ⟨d, hstep⟩ := computableInO_lexExtendStep
  have hn_poly : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encNat :=
    unary_to_binary.comp (fst encUnary encUnary)
  obtain ⟨Tn, Sn, hTn, hSn, hn⟩ := hn_poly.exists_computableInO
  have hinit_poly : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2, [[]]))
      (encPair encUnary encUnary) (encPair encUnary (encList encBits)) :=
    (snd encUnary encUnary).prod (const [[]])
  obtain ⟨Ti, Si, hTi, hSi, hinit⟩ := hinit_poly.exists_computableInO
  let S : ℕ × ℕ → ℕ := fun p => ∑ i ∈ Finset.range (p.2 + 1), p.1.choose i
  have hS_pos : ∀ p, 1 ≤ S p := fun p => by
    have : 0 ∈ Finset.range (p.2 + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hle := Finset.single_le_sum (f := fun i => p.1.choose i) (fun _ _ => Nat.zero_le _) this
    simpa using hle
  let B : ℕ × ℕ → ℕ := fun p => 16 * S p * (p.1 + p.2 + 1) ^ (d + 2)
  have hiter_bound : ∀ p k, k ≤ p.1 →
      let st := lexExtendStep^[k] (p.2, [[]])
      (encPair encUnary (encList encBits) st).length ≤ B p ∧
      (encPair encUnary (encList encBits) st).length +
        (st.2.length + 1) * (st.1 + listMax List.length st.2 + 1) ^ d ≤ B p := by
    intro p k hk
    dsimp only
    rw [iterate_lexExtendStep]
    have hlen : (lexBounded k p.2).length ≤ S p := by
      rw [length_lexBounded]; exact sum_choose_mono_left hk
    have hmax : listMax List.length (lexBounded k p.2) ≤ p.1 :=
      listMax_le fun bs hbs => (mem_lexBounded_iff.mp hbs).1 ▸ hk
    have hlist_enc : (encList encBits (lexBounded k p.2)).length ≤
        S p * (2 * p.1 + 1) := by
      have h1 := length_encList_le encBits (lexBounded k p.2) (b := p.1) fun bs hbs => by
        simp [(mem_lexBounded_iff.mp hbs).1, hk]
      exact h1.trans (Nat.mul_le_mul_right _ hlen)
    have hpair_len : (encPair encUnary (encList encBits) (p.2, lexBounded k p.2)).length ≤
        2 * p.2 + 1 + S p * (2 * p.1 + 1) := by
      rw [length_encPair]
      dsimp only
      rw [encUnary_apply, List.length_replicate]
      omega
    have hpow_le : (p.2 + listMax List.length (lexBounded k p.2) + 1) ^ d ≤
        (p.1 + p.2 + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    have hpow_d2 : (p.1 + p.2 + 1) ^ d ≤ (p.1 + p.2 + 1) ^ (d + 2) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hlin_d2 : (p.1 + p.2 + 1) ≤ (p.1 + p.2 + 1) ^ (d + 2) :=
      Nat.le_self_pow (by omega) _
    have hS1 : 1 ≤ S p := hS_pos p
    have hpair_B : (encPair encUnary (encList encBits) (p.2, lexBounded k p.2)).length ≤
        4 * S p * (p.1 + p.2 + 1) ^ (d + 2) := by
      have h2p : 2 * p.2 + 1 ≤ 2 * (p.1 + p.2 + 1) := by omega
      have h2p1 : 2 * p.1 + 1 ≤ 2 * (p.1 + p.2 + 1) := by omega
      nlinarith
    have hterm : ((lexBounded k p.2).length + 1) *
        (p.2 + listMax List.length (lexBounded k p.2) + 1) ^ d ≤
        2 * S p * (p.1 + p.2 + 1) ^ (d + 2) := by
      have hlen2 : (lexBounded k p.2).length + 1 ≤ 2 * S p := by omega
      exact (Nat.mul_le_mul hlen2 (hpow_le.trans hpow_d2)).trans_eq (by ring)
    refine ⟨hpair_B.trans (by dsimp [B]; nlinarith),
      (Nat.add_le_add hpair_B hterm).trans (by dsimp [B]; nlinarith)⟩
  have hit := ComputableInO.iterate hn hinit hstep (R := B) (Q := B) (B := B)
    (fun p k hk => (hiter_bound p k hk).2)
    (fun p k hk => (hiter_bound p k hk).2)
    (fun p k hk => (hiter_bound p k hk).1)
  have hres : ComputableInO (fun p : ℕ × ℕ => lexBounded p.1 p.2)
      (encPair encUnary encUnary) (encList encBits)
      (fun x => Tn x + Ti x + (x.1 + 1) * (B x + B x + ((encNat x.1).length + 1) ^ 2))
      (fun x => Sn x + Si x + B x + B x + (encNat x.1).length) :=
    ((ComputableInO.snd encUnary (encList encBits)).comp_linear hit).of_enc_eq
      fun p => by simp only [Function.comp_apply, iterate_lexExtendStep]
  have hpoly : PolyBounded (fun p : ℕ × ℕ => (encPair encUnary encUnary p).length)
      (fun p => Tn p + Ti p + Sn p + Si p + ((encNat p.1).length + 1) ^ 2 +
        (encNat p.1).length) := by
    growth_poly
  obtain ⟨c, e, hce⟩ := hpoly.exists_le
  have hlen_enc : ∀ p : ℕ × ℕ, (encPair encUnary encUnary p).length + 1 ≤ 3 * (p.1 + p.2 + 1) := by
    intro p; rw [length_encPair]; simp [encUnary_apply]; omega
  refine ⟨max (d + 3) (e + 1), hres.mono (2 * c * 3 ^ e + 64) (fun p => ?_) (fun p => ?_)⟩
  all_goals
    have hpe := hce p
    have h3 : ((encPair encUnary encUnary p).length + 1) ^ e ≤
        3 ^ e * (p.1 + p.2 + 1) ^ e :=
      (Nat.pow_le_pow_left (hlen_enc p) e).trans_eq (Nat.mul_pow _ _ _)
    have hpow_e : (p.1 + p.2 + 1) ^ e ≤ (p.1 + p.2 + 1) ^ max (d + 3) (e + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hpow_e1 : (p.1 + 1) * (p.1 + p.2 + 1) ^ e ≤ (p.1 + p.2 + 1) ^ max (d + 3) (e + 1) := by
      have : (p.1 + 1) * (p.1 + p.2 + 1) ^ e ≤ (p.1 + p.2 + 1) ^ (e + 1) := by
        calc (p.1 + 1) * (p.1 + p.2 + 1) ^ e
            ≤ (p.1 + p.2 + 1) * (p.1 + p.2 + 1) ^ e := Nat.mul_le_mul_right _ (by omega)
          _ = (p.1 + p.2 + 1) ^ (e + 1) := (pow_succ' _ _).symm
      exact this.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    have hpow_d3 : (p.1 + 1) * (p.1 + p.2 + 1) ^ (d + 2) ≤
        (p.1 + p.2 + 1) ^ max (d + 3) (e + 1) := by
      have : (p.1 + 1) * (p.1 + p.2 + 1) ^ (d + 2) ≤ (p.1 + p.2 + 1) ^ (d + 3) := by
        calc (p.1 + 1) * (p.1 + p.2 + 1) ^ (d + 2)
            ≤ (p.1 + p.2 + 1) * (p.1 + p.2 + 1) ^ (d + 2) := Nat.mul_le_mul_right _ (by omega)
          _ = (p.1 + p.2 + 1) ^ (d + 3) := (pow_succ' _ _).symm
      exact this.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    have hS1 := hS_pos p
    have hB_le : (p.1 + 1) * B p ≤ 16 * S p * (p.1 + p.2 + 1) ^ max (d + 3) (e + 1) := by
      dsimp only [B]
      calc (p.1 + 1) * (16 * S p * (p.1 + p.2 + 1) ^ (d + 2))
          = 16 * S p * ((p.1 + 1) * (p.1 + p.2 + 1) ^ (d + 2)) := by ring
        _ ≤ 16 * S p * (p.1 + p.2 + 1) ^ max (d + 3) (e + 1) :=
            Nat.mul_le_mul_left _ hpow_d3
    have hB_le0 : B p ≤ 16 * S p * (p.1 + p.2 + 1) ^ max (d + 3) (e + 1) :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hB_le
    have hpoly_le : Tn p + Ti p + Sn p + Si p + ((encNat p.1).length + 1) ^ 2 +
        (encNat p.1).length ≤ c * 3 ^ e * (p.1 + p.2 + 1) ^ e := by
      calc _ ≤ c * ((encPair encUnary encUnary p).length + 1) ^ e := hpe
        _ ≤ c * (3 ^ e * (p.1 + p.2 + 1) ^ e) := Nat.mul_le_mul_left c h3
        _ = c * 3 ^ e * (p.1 + p.2 + 1) ^ e := by ring
    have hpoly_mul : (p.1 + 1) * ((encNat p.1).length + 1) ^ 2 ≤
        c * 3 ^ e * S p * (p.1 + p.2 + 1) ^ max (d + 3) (e + 1) := by
      have h1 : ((encNat p.1).length + 1) ^ 2 ≤ c * 3 ^ e * (p.1 + p.2 + 1) ^ e := by omega
      calc (p.1 + 1) * ((encNat p.1).length + 1) ^ 2
          ≤ (p.1 + 1) * (c * 3 ^ e * (p.1 + p.2 + 1) ^ e) := Nat.mul_le_mul_left _ h1
        _ = c * 3 ^ e * ((p.1 + 1) * (p.1 + p.2 + 1) ^ e) := by ring
        _ ≤ c * 3 ^ e * (p.1 + p.2 + 1) ^ max (d + 3) (e + 1) := Nat.mul_le_mul_left _ hpow_e1
        _ ≤ c * 3 ^ e * (p.1 + p.2 + 1) ^ max (d + 3) (e + 1) * S p :=
            Nat.le_mul_of_pos_right _ hS1
        _ = c * 3 ^ e * S p * (p.1 + p.2 + 1) ^ max (d + 3) (e + 1) := by ring
    have h1_le : c * 3 ^ e * (p.1 + p.2 + 1) ^ e ≤
        c * 3 ^ e * S p * (p.1 + p.2 + 1) ^ max (d + 3) (e + 1) := by
      calc c * 3 ^ e * (p.1 + p.2 + 1) ^ e
          ≤ c * 3 ^ e * (p.1 + p.2 + 1) ^ max (d + 3) (e + 1) := Nat.mul_le_mul_left _ hpow_e
        _ ≤ c * 3 ^ e * (p.1 + p.2 + 1) ^ max (d + 3) (e + 1) * S p :=
            Nat.le_mul_of_pos_right _ hS1
        _ = c * 3 ^ e * S p * (p.1 + p.2 + 1) ^ max (d + 3) (e + 1) := by ring
    change _ ≤ (2 * c * 3 ^ e + 64) * (S p * (p.1 + p.2 + 1) ^ max (d + 3) (e + 1) + 1)
    nlinarith

end Papers.arxiv_2607_27159
