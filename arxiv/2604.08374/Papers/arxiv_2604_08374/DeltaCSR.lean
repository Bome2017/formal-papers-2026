module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Hodge, Melissa Barrientos Trinanes,
   "City-Scale Visibility Graph Analysis via GPU-Accelerated HyperBall", arXiv:2604.08374,
   https://arxiv.org/abs/2604.08374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.DFS.CSR
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.InformationTheory.Coding.PrefixFree
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Delta-Compressed CSR Representation and Unsigned LEB128 Varints

This module formalizes the delta-compressed Compressed Sparse Row (`CompressedCsr`) graph format,
unsigned LEB128 variable-length integer encoding, streaming `NeighborIter` decoding, byte-length
and compression-ratio bounds, and vertex-permutation (Hilbert reordering) invariance from
Section 3.2 of Hodge and Barrientos Trinanes, *City-Scale Visibility Graph Analysis via
GPU-Accelerated HyperBall* (`arXiv:2604.08374`, `main.tex:274-360`).

## Main definitions

- `Papers.arxiv_2604_08374.leb128Encode` and `Papers.arxiv_2604_08374.leb128DecodeOne`:
  unsigned LEB128 varint encoder and single-value streaming decoder.
- `Papers.arxiv_2604_08374.deltaEncode` and `Papers.arxiv_2604_08374.deltaEncodeBytes`:
  absolute-first delta encoding of sorted neighbour lists into LEB128 byte streams.
- `Papers.arxiv_2604_08374.deltaDecodeBytes`: streaming `NeighborIter` decoder recovering a
  sorted neighbour list from a byte stream and vertex degree.
- `Papers.arxiv_2604_08374.CompressedCsr`: delta-compressed CSR structure storing byte offsets,
  vertex degrees, and the concatenated LEB128 byte stream (`main.tex:301-302`).
- `Papers.arxiv_2604_08374.permuteGraph`: vertex-permuted graph capturing optional Hilbert
  reordering (`main.tex:322-333`).

## Main results

- `Papers.arxiv_2604_08374.leb128DecodeOne_append`: exact streaming round-trip for LEB128.
- `Papers.arxiv_2604_08374.isPrefixFree_range_leb128Encode`: unsigned LEB128 is a prefix-free
  code (`InformationTheory.IsPrefixFree`).
- `Papers.arxiv_2604_08374.leb128Encode_length_eq_one_iff`,
  `Papers.arxiv_2604_08374.leb128Encode_length_eq_two_iff`, and
  `Papers.arxiv_2604_08374.leb128Encode_length_le_iff`: exact LEB128 byte-length characterizations
  (`1` byte iff `n < 128`, `2` bytes iff `128 ≤ n < 16384`, `≤ k` bytes iff `n < 128 ^ k`).
- `Papers.arxiv_2604_08374.CompressedCsr.decodeRow_ofSimpleGraph` and
  `Papers.arxiv_2604_08374.CompressedCsr.mem_decodeRow_ofSimpleGraph_iff`: lossless adjacency
  recovery from `CompressedCsr.ofSimpleGraph`.
- `Papers.arxiv_2604_08374.CompressedCsr.sum_degrees_ofAdj_eq_csrOffset`: connects degree sums
  to `Cslib.Algorithms.WordRAM.DFS.csrOffset`.
- `Papers.arxiv_2604_08374.CompressedCsr.data_length_eq_csrOffset_of_lt_128` and
  `Papers.arxiv_2604_08374.CompressedCsr.deltaEncodeBytes_length_of_lt_16384`: exact compression
  size formulas establishing `4×` compression over 32-bit CSR when deltas fit in one byte and the
  within-row/between-row byte formula from `main.tex:290-295`.
- `Papers.arxiv_2604_08374.permuteGraphIso` and
  `Papers.arxiv_2604_08374.card_closedBallFinset_permuteGraph`: vertex-permutation / Hilbert
  reordering preserves graph isomorphism, distances, and neighbourhood ball sizes.
-/

public section

namespace Papers.arxiv_2604_08374

/-! ### Unsigned LEB128 Varint Encoding -/

/-- Encodes a natural number `n : ℕ` into an unsigned LEB128 varint byte sequence: each non-final
byte carries 7 payload bits with the continuation bit (`0x80 = 128`) set, and the final byte has
continuation bit `0` (`main.tex:297-300`). -/
def leb128Encode (n : ℕ) : List UInt8 :=
  if n < 128 then
    [UInt8.ofNat n]
  else
    UInt8.ofNat (n % 128 + 128) :: leb128Encode (n / 128)
termination_by n
decreasing_by omega

/-- Equation lemma for `leb128Encode` on single-byte values `n < 128`. -/
theorem leb128Encode_of_lt {n : ℕ} (h : n < 128) :
    leb128Encode n = [UInt8.ofNat n] := by
  rw [leb128Encode]
  simp only [h, ↓reduceIte]

/-- Equation lemma for `leb128Encode` on multi-byte values `128 ≤ n`. -/
theorem leb128Encode_of_ge {n : ℕ} (h : 128 ≤ n) :
    leb128Encode n = UInt8.ofNat (n % 128 + 128) :: leb128Encode (n / 128) := by
  rw [leb128Encode]
  have hnot : ¬ n < 128 := by omega
  simp only [hnot, ↓reduceIte]

/-- Every LEB128 encoding is nonempty. -/
theorem leb128Encode_ne_nil (n : ℕ) : leb128Encode n ≠ [] := by
  by_cases h : n < 128
  · rw [leb128Encode_of_lt h]; simp
  · rw [leb128Encode_of_ge (by omega)]; simp

/-- Every LEB128 encoding uses at least one byte. -/
theorem leb128Encode_length_pos (n : ℕ) : 1 ≤ (leb128Encode n).length :=
  List.length_pos_iff.mpr (leb128Encode_ne_nil n)

/-- Streaming accumulator helper for unsigned LEB128 decoding. -/
def leb128DecodeAux (acc mult : ℕ) : List UInt8 → Option (ℕ × List UInt8)
  | [] => none
  | b :: bs =>
    if b.toNat < 128 then
      some (acc + b.toNat * mult, bs)
    else
      leb128DecodeAux (acc + (b.toNat - 128) * mult) (mult * 128) bs

/-- Decodes one unsigned LEB128 varint from the front of a byte stream, returning the decoded
natural number together with the remaining unread tail (`main.tex:303-305`). -/
def leb128DecodeOne (bs : List UInt8) : Option (ℕ × List UInt8) :=
  leb128DecodeAux 0 1 bs

private lemma uint8_ofNat_toNat_of_lt {k : ℕ} (hk : k < 256) :
    (UInt8.ofNat k).toNat = k := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]

private lemma leb128DecodeAux_append (n acc mult : ℕ) (rest : List UInt8) :
    leb128DecodeAux acc mult (leb128Encode n ++ rest) = some (acc + n * mult, rest) := by
  induction n using Nat.strong_induction_on generalizing acc mult with
  | ind n ih =>
    by_cases h : n < 128
    · rw [leb128Encode_of_lt h, List.singleton_append, leb128DecodeAux]
      have hto : (UInt8.ofNat n).toNat = n := uint8_ofNat_toNat_of_lt (by omega)
      rw [hto]
      simp only [h, ↓reduceIte]
    · have hge : 128 ≤ n := by omega
      rw [leb128Encode_of_ge hge, List.cons_append, leb128DecodeAux]
      have hto : (UInt8.ofNat (n % 128 + 128)).toNat = n % 128 + 128 :=
        uint8_ofNat_toNat_of_lt (by omega)
      rw [hto]
      have hnot : ¬ n % 128 + 128 < 128 := by omega
      simp only [hnot, ↓reduceIte]
      have hsub : n % 128 + 128 - 128 = n % 128 := by omega
      rw [hsub, ih (n / 128) (by omega)]
      refine congrArg some (Prod.ext ?_ rfl)
      have hdiv : n % 128 + 128 * (n / 128) = n := by omega
      calc
        acc + n % 128 * mult + n / 128 * (mult * 128)
            = acc + (n % 128 + 128 * (n / 128)) * mult := by ring
        _ = acc + n * mult := by rw [hdiv]

/-- Exact streaming round-trip property for unsigned LEB128 varints: decoding from
`leb128Encode n ++ rest` recovers `(n, rest)` verbatim. -/
theorem leb128DecodeOne_append (n : ℕ) (rest : List UInt8) :
    leb128DecodeOne (leb128Encode n ++ rest) = some (n, rest) := by
  simpa only [leb128DecodeOne, zero_add, mul_one] using leb128DecodeAux_append n 0 1 rest

/-- Unsigned LEB128 encoding is injective. -/
theorem leb128Encode_injective : Function.Injective leb128Encode := by
  intro m n hmn
  have h := congrArg (fun bs ↦ leb128DecodeOne (bs ++ [])) hmn
  rw [leb128DecodeOne_append, leb128DecodeOne_append] at h
  exact congrArg Prod.fst (Option.some.inj h)

/-- The set of unsigned LEB128 codewords is prefix-free (`InformationTheory.IsPrefixFree`), which
enables zero-delimiter streaming concatenation of deltas in CSR byte streams. -/
theorem isPrefixFree_range_leb128Encode :
    InformationTheory.IsPrefixFree (Set.range leb128Encode) := by
  intro w₁ hw₁ w₂ hw₂ hpref
  rcases hw₁ with ⟨n₁, rfl⟩
  rcases hw₂ with ⟨n₂, rfl⟩
  rcases hpref with ⟨rest, hcat⟩
  have hdec : leb128DecodeOne (leb128Encode n₁ ++ rest) =
      leb128DecodeOne (leb128Encode n₂ ++ []) := by
    rw [hcat, List.append_nil]
  rw [leb128DecodeOne_append, leb128DecodeOne_append] at hdec
  have hn : n₁ = n₂ := congrArg Prod.fst (Option.some.inj hdec)
  exact congrArg leb128Encode hn

/-- Exact characterization of LEB128 byte length bound: `n` fits in at most `k` bytes (`k ≥ 1`)
iff `n < 128 ^ k`. -/
theorem leb128Encode_length_le_iff (n : ℕ) :
    ∀ {k : ℕ}, 1 ≤ k → ((leb128Encode n).length ≤ k ↔ n < 128 ^ k) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k hk
    by_cases h128 : n < 128
    · rw [leb128Encode_of_lt h128, List.length_singleton]
      have hpow : 128 ≤ 128 ^ k := by
        calc
          128 = 128 ^ 1 := (pow_one 128).symm
          _ ≤ 128 ^ k := Nat.pow_le_pow_right (by omega) hk
      exact ⟨fun _ ↦ lt_of_lt_of_le h128 hpow, fun _ ↦ hk⟩
    · rw [leb128Encode_of_ge (by omega), List.length_cons]
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          have hpos := leb128Encode_length_pos (n / 128)
          constructor
          · intro hlen; omega
          · intro hlt; rw [pow_one] at hlt; omega
        | succ k'' =>
          have hstep := ih (n / 128) (by omega) (k := k'' + 1) (by omega)
          have hpow : 128 ^ (k'' + 1 + 1) = 128 * 128 ^ (k'' + 1) := by
            rw [pow_succ, mul_comm]
          rw [Nat.add_le_add_iff_right, hstep, hpow]
          omega

/-- A value encodes to exactly `1` LEB128 byte iff it is strictly less than `128`
(`main.tex:291-292`). -/
theorem leb128Encode_length_eq_one_iff (n : ℕ) :
    (leb128Encode n).length = 1 ↔ n < 128 := by
  have hle := leb128Encode_length_le_iff n (k := 1) (by omega)
  have hpos := leb128Encode_length_pos n
  rw [pow_one] at hle
  omega

/-- A value encodes to exactly `2` LEB128 bytes iff `128 ≤ n < 16384` (`main.tex:292-293`). -/
theorem leb128Encode_length_eq_two_iff (n : ℕ) :
    (leb128Encode n).length = 2 ↔ 128 ≤ n ∧ n < 16384 := by
  have hle1 := leb128Encode_length_le_iff n (k := 1) (by omega)
  have hle2 := leb128Encode_length_le_iff n (k := 2) (by omega)
  norm_num at hle1 hle2
  omega

/-! ### Delta Encoding and Streaming `NeighborIter` Decoding -/

/-- Auxiliary delta encoder emitting successive differences relative to `prev`. -/
def deltaEncodeAux (prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x - prev) :: deltaEncodeAux x xs

/-- Delta-encodes a sorted neighbour index list: the first entry is stored as an absolute index and
every subsequent entry stores the non-negative difference from the previous index
(`main.tex:298-300`). -/
def deltaEncode : List ℕ → List ℕ
  | [] => []
  | x :: xs => x :: deltaEncodeAux x xs

/-- `deltaEncodeAux` on the empty list is empty. -/
@[simp] theorem deltaEncodeAux_nil (prev : ℕ) : deltaEncodeAux prev [] = [] := by
  rfl

/-- `deltaEncodeAux` on a cons cell emits `x - prev`. -/
@[simp] theorem deltaEncodeAux_cons (prev x : ℕ) (xs : List ℕ) :
    deltaEncodeAux prev (x :: xs) = (x - prev) :: deltaEncodeAux x xs := by
  rfl

/-- `deltaEncode` on the empty list is empty. -/
@[simp] theorem deltaEncode_nil : deltaEncode [] = [] := by
  rfl

/-- `deltaEncode` on a cons cell emits `x` followed by deltas relative to `x`. -/
@[simp] theorem deltaEncode_cons (x : ℕ) (xs : List ℕ) :
    deltaEncode (x :: xs) = x :: deltaEncodeAux x xs := by
  rfl

/-- `deltaEncodeAux` preserves list length. -/
@[simp] theorem deltaEncodeAux_length (prev : ℕ) (xs : List ℕ) :
    (deltaEncodeAux prev xs).length = xs.length := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp only [deltaEncodeAux, List.length_cons, ih]

/-- `deltaEncode` preserves list length. -/
@[simp] theorem deltaEncode_length (xs : List ℕ) :
    (deltaEncode xs).length = xs.length := by
  cases xs with
  | nil => rfl
  | cons x xs => simp only [deltaEncode, List.length_cons, deltaEncodeAux_length]

/-- Encodes a sorted neighbour list into a concatenated LEB128 delta byte stream. -/
def deltaEncodeBytes (xs : List ℕ) : List UInt8 :=
  (deltaEncode xs).flatMap leb128Encode

/-- Expansion of `deltaEncodeBytes` as the `flatMap` of `leb128Encode` over `deltaEncode xs`. -/
theorem deltaEncodeBytes_eq_flatMap (xs : List ℕ) :
    deltaEncodeBytes xs = (deltaEncode xs).flatMap leb128Encode := by
  rfl

/-- Auxiliary streaming decoder for `k` remaining delta entries starting from previous value
`prev`. -/
def deltaDecodeAux (prev : ℕ) : ℕ → List UInt8 → Option (List ℕ × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs =>
    match leb128DecodeOne bs with
    | none => none
    | some (d, rest) =>
      match deltaDecodeAux (prev + d) k rest with
      | none => none
      | some (xs, rem) => some ((prev + d) :: xs, rem)

/-- Streaming `NeighborIter` decoder (`main.tex:303-305`): decodes `deg` neighbour indices from a
LEB128 delta-encoded byte stream, returning the decoded list and remaining bytes. -/
def deltaDecodeBytes : ℕ → List UInt8 → Option (List ℕ × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs =>
    match leb128DecodeOne bs with
    | none => none
    | some (x₀, rest) =>
      match deltaDecodeAux x₀ k rest with
      | none => none
      | some (xs, rem) => some (x₀ :: xs, rem)

private lemma deltaDecodeAux_append (prev : ℕ) (xs : List ℕ) (rest : List UInt8)
    (hprev : ∀ x ∈ xs, prev ≤ x) (hsorted : xs.Pairwise (· ≤ ·)) :
    deltaDecodeAux prev xs.length ((deltaEncodeAux prev xs).flatMap leb128Encode ++ rest) =
      some (xs, rest) := by
  induction xs generalizing prev with
  | nil =>
    simp only [deltaEncodeAux, List.flatMap_nil, List.nil_append, List.length_nil, deltaDecodeAux]
  | cons x xs ih =>
    have hx : prev ≤ x := hprev x List.mem_cons_self
    rcases List.pairwise_cons.mp hsorted with ⟨hx_le, hxs_sorted⟩
    simp only [deltaEncodeAux, List.flatMap_cons, List.append_assoc, List.length_cons,
      deltaDecodeAux]
    rw [leb128DecodeOne_append]
    dsimp only
    have hadd : prev + (x - prev) = x := by omega
    rw [hadd, ih x hx_le hxs_sorted]

/-- Streaming round-trip correctness for `deltaDecodeBytes`: on any non-decreasing neighbour list
`xs`, decoding `xs.length` entries from `deltaEncodeBytes xs ++ rest` recovers `(xs, rest)`. -/
theorem deltaDecodeBytes_append {xs : List ℕ} (hsorted : xs.Pairwise (· ≤ ·))
    (rest : List UInt8) :
    deltaDecodeBytes xs.length (deltaEncodeBytes xs ++ rest) = some (xs, rest) := by
  cases xs with
  | nil =>
    simp only [deltaEncodeBytes, deltaEncode, List.flatMap_nil, List.nil_append, List.length_nil,
      deltaDecodeBytes]
  | cons x xs =>
    rcases List.pairwise_cons.mp hsorted with ⟨hx_le, hxs_sorted⟩
    simp only [deltaEncodeBytes, deltaEncode, List.flatMap_cons, List.append_assoc,
      List.length_cons, deltaDecodeBytes]
    rw [leb128DecodeOne_append]
    dsimp only
    rw [deltaDecodeAux_append x xs rest hx_le hxs_sorted]

/-- Exact byte-length formula when every delta-encoded entry fits in `1` byte (`< 128`). -/
theorem deltaEncodeBytes_length_eq_length_of_lt_128 {xs : List ℕ}
    (h : ∀ y ∈ deltaEncode xs, y < 128) :
    (deltaEncodeBytes xs).length = xs.length := by
  have hsum : ∀ ys : List ℕ, (∀ y ∈ ys, y < 128) →
      (ys.flatMap leb128Encode).length = ys.length := by
    intro ys hys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 : (leb128Encode y).length = 1 :=
        (leb128Encode_length_eq_one_iff y).mpr (hys y List.mem_cons_self)
      rw [h1, ih fun z hz ↦ hys z (List.mem_cons_of_mem y hz)]
      omega
  rw [deltaEncodeBytes, hsum (deltaEncode xs) h, deltaEncode_length]

/-- Exact byte-length decomposition into 1-byte (`< 128`) and 2-byte (`128 ≤ · < 16384`) entries
(`main.tex:290-295`): when every entry in `deltaEncode xs` is `< 16384`, the byte count equals
`xs.length` plus the number of between-row jumps `≥ 128`. -/
theorem deltaEncodeBytes_length_of_lt_16384 {xs : List ℕ}
    (h : ∀ y ∈ deltaEncode xs, y < 16384) :
    (deltaEncodeBytes xs).length =
      xs.length + ((deltaEncode xs).filter (fun y ↦ decide (128 ≤ y))).length := by
  have hsum : ∀ ys : List ℕ, (∀ y ∈ ys, y < 16384) →
      (ys.flatMap leb128Encode).length =
        ys.length + (ys.filter (fun y ↦ decide (128 ≤ y))).length := by
    intro ys hys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have hy : y < 16384 := hys y List.mem_cons_self
      have iht := ih fun z hz ↦ hys z (List.mem_cons_of_mem y hz)
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.filter_cons]
      by_cases h128 : 128 ≤ y
      · have h2 : (leb128Encode y).length = 2 :=
          (leb128Encode_length_eq_two_iff y).mpr ⟨h128, hy⟩
        simp only [decide_eq_true h128, ↓reduceIte, List.length_cons]
        omega
      · have h1 : (leb128Encode y).length = 1 :=
          (leb128Encode_length_eq_one_iff y).mpr (by omega)
        simp only [decide_eq_false h128, Bool.false_eq_true, ↓reduceIte]
        omega
  rw [deltaEncodeBytes, hsum (deltaEncode xs) h, deltaEncode_length]

/-! ### Delta-Compressed CSR Structure -/

/-- Delta-compressed CSR representation of an `N`-vertex graph (`main.tex:301-302`), storing a
byte-offset array of length `N + 1`, a per-vertex degree array, and the concatenated LEB128
delta byte stream. -/
@[ext] structure CompressedCsr (N : ℕ) where
  /-- Cumulative byte offsets into `data`; vertex `v`'s bytes lie in
  `[offsets v.castSucc, offsets v.succ)`. -/
  offsets : Fin (N + 1) → ℕ
  /-- Vertex degrees (number of encoded neighbours per row). -/
  degrees : Fin N → ℕ
  /-- Concatenated unsigned LEB128 delta-encoded neighbour byte stream. -/
  data : List UInt8

/-- Sorted neighbour list of vertex `v` in a finite simple graph on `Fin N`, ordered in strictly
increasing vertex index order (`main.tex:285-289`). -/
def sortedNeighbors {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (v : Fin N) :
    List (Fin N) :=
  (List.finRange N).filter fun u ↦ decide (G.Adj v u)

/-- Explicit filter characterization of `sortedNeighbors`. -/
theorem sortedNeighbors_eq_filter {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (v : Fin N) :
    sortedNeighbors G v = (List.finRange N).filter fun u ↦ decide (G.Adj v u) := by
  rfl

/-- `sortedNeighbors G v` is sorted in non-decreasing index order. -/
theorem sortedNeighbors_pairwise {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (v : Fin N) :
    ((sortedNeighbors G v).map Fin.val).Pairwise (· ≤ ·) := by
  have hfin : (List.finRange N).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa only [List.getElem_finRange, Fin.lt_def, Fin.val_cast] using hij
  have hfilt : (sortedNeighbors G v).Pairwise (· < ·) := hfin.filter _
  exact List.pairwise_map.mpr (hfilt.imp fun hab ↦ Nat.le_of_lt hab)

/-- Membership in `sortedNeighbors G v` is equivalent to adjacency `G.Adj v u`. -/
theorem mem_sortedNeighbors_iff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {v u : Fin N} :
    u ∈ sortedNeighbors G v ↔ G.Adj v u := by
  simp only [sortedNeighbors, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

/-- Length of `sortedNeighbors G v` equals `G.degree v`. -/
@[simp] theorem sortedNeighbors_length {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (v : Fin N) :
    (sortedNeighbors G v).length = G.degree v := by
  have hnd : (sortedNeighbors G v).Nodup := (List.nodup_finRange N).filter _
  have hfinset : (sortedNeighbors G v).toFinset = G.neighborFinset v := by
    ext u
    rw [List.mem_toFinset, mem_sortedNeighbors_iff, SimpleGraph.mem_neighborFinset]
  rw [← List.toFinset_card_of_nodup hnd, hfinset, SimpleGraph.card_neighborFinset_eq_degree]

/-- Encoded LEB128 delta bytes for vertex `v`'s adjacency list. -/
def rowBytes {N : ℕ} (adj : Fin N → List (Fin N)) (v : Fin N) : List UInt8 :=
  deltaEncodeBytes ((adj v).map Fin.val)

/-- Cumulative byte offset up to vertex index `u` (mirroring
`Cslib.Algorithms.WordRAM.DFS.csrOffset` for byte-granular compressed rows). -/
def byteOffset {N : ℕ} (adj : Fin N → List (Fin N)) : ℕ → ℕ
  | 0 => 0
  | u + 1 =>
    byteOffset adj u + if h : u < N then (rowBytes adj ⟨u, h⟩).length else 0

/-- `byteOffset` at `0` is `0`. -/
@[simp] theorem byteOffset_zero {N : ℕ} (adj : Fin N → List (Fin N)) :
    byteOffset adj 0 = 0 := by
  rfl

/-- Successor recurrence for `byteOffset` on valid vertex indices `u < N`. -/
theorem byteOffset_succ {N : ℕ} (adj : Fin N → List (Fin N)) {u : ℕ} (hu : u < N) :
    byteOffset adj (u + 1) = byteOffset adj u + (rowBytes adj ⟨u, hu⟩).length := by
  simp only [byteOffset, hu, ↓reduceDIte]

/-- `byteOffset` is monotone. -/
theorem byteOffset_mono {N : ℕ} (adj : Fin N → List (Fin N)) {a b : ℕ} (hab : a ≤ b) :
    byteOffset adj a ≤ byteOffset adj b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    calc
      byteOffset adj a ≤ byteOffset adj _ := ih
      _ ≤ byteOffset adj _ + _ := Nat.le_add_right _ _

/-- Builds a `CompressedCsr` from an adjacency list `adj : Fin N → List (Fin N)`. -/
def CompressedCsr.ofAdj {N : ℕ} (adj : Fin N → List (Fin N)) : CompressedCsr N where
  offsets i := byteOffset adj i.val
  degrees v := (adj v).length
  data := (List.finRange N).flatMap (rowBytes adj)

/-- Builds a `CompressedCsr` directly from a `SimpleGraph (Fin N)` by sorting each neighbour list
and delta-encoding it with unsigned LEB128 (`main.tex:297-302`). -/
def CompressedCsr.ofSimpleGraph {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    CompressedCsr N :=
  CompressedCsr.ofAdj (sortedNeighbors G)

/-- Extracts the compressed byte slice for vertex `v`. -/
def CompressedCsr.rowSlice {N : ℕ} (csr : CompressedCsr N) (v : Fin N) : List UInt8 :=
  (csr.data.drop (csr.offsets v.castSucc)).take
    (csr.offsets v.succ - csr.offsets v.castSucc)

/-- Decodes vertex `v`'s neighbour index list from `csr` via the streaming `NeighborIter` decoder
(`main.tex:303-305`). -/
def CompressedCsr.decodeRow {N : ℕ} (csr : CompressedCsr N) (v : Fin N) : Option (List ℕ) :=
  (deltaDecodeBytes (csr.degrees v) (csr.rowSlice v)).map Prod.fst

private lemma flatMap_finRange_split {N : ℕ} (f : Fin N → List UInt8) (v : Fin N) :
    (List.finRange N).flatMap f =
      ((List.finRange N).take v.val).flatMap f ++
        f v ++ ((List.finRange N).drop (v.val + 1)).flatMap f := by
  have hsplit : List.finRange N =
      (List.finRange N).take v.val ++ v :: (List.finRange N).drop (v.val + 1) := by
    have h1 := (List.take_append_drop v.val (List.finRange N)).symm
    have hlen : v.val < (List.finRange N).length := by simp [v.isLt]
    have hv : (List.finRange N)[v.val]'hlen = v := by
      ext
      simp
    have h2 : (List.finRange N).drop v.val =
        v :: (List.finRange N).drop (v.val + 1) := by
      have hdrop := List.drop_eq_getElem_cons hlen
      rw [hv] at hdrop
      exact hdrop
    rw [h2] at h1
    exact h1
  conv_lhs => rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]

private lemma length_flatMap_take_finRange {N : ℕ} (adj : Fin N → List (Fin N)) :
    ∀ k ≤ N, (((List.finRange N).take k).flatMap (rowBytes adj)).length = byteOffset adj k := by
  intro k hk
  induction k with
  | zero => simp [byteOffset]
  | succ k ih =>
    have hkN : k < N := by omega
    have htake : (List.finRange N).take (k + 1) =
        (List.finRange N).take k ++ [⟨k, hkN⟩] := by
      rw [List.take_add_one]
      have hget : (List.finRange N)[k]? = some ⟨k, hkN⟩ := by
        rw [List.getElem?_eq_getElem (by simp [hkN])]
        simp
      rw [hget]
      rfl
    rw [htake, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih (by omega), byteOffset_succ adj hkN]

/-- Total byte length of `CompressedCsr.ofAdj adj` equals `byteOffset adj N`. -/
theorem CompressedCsr.data_length_ofAdj {N : ℕ} (adj : Fin N → List (Fin N)) :
    (CompressedCsr.ofAdj adj).data.length = byteOffset adj N := by
  have h := length_flatMap_take_finRange adj N le_rfl
  rw [List.take_of_length_le (by simp)] at h
  exact h

/-- `CompressedCsr.rowSlice` on `ofAdj` extracts the exact encoded byte range of vertex `v`. -/
theorem CompressedCsr.rowSlice_ofAdj {N : ℕ} (adj : Fin N → List (Fin N)) (v : Fin N) :
    (CompressedCsr.ofAdj adj).rowSlice v = rowBytes adj v := by
  simp only [CompressedCsr.rowSlice, CompressedCsr.ofAdj, Fin.val_castSucc, Fin.val_succ]
  rw [byteOffset_succ adj v.isLt, Nat.add_sub_cancel_left,
    flatMap_finRange_split (rowBytes adj) v]
  have hlen : (((List.finRange N).take v.val).flatMap (rowBytes adj)).length =
      byteOffset adj v.val :=
    length_flatMap_take_finRange adj v.val (Nat.le_of_lt v.isLt)
  rw [List.append_assoc, List.drop_left' hlen, List.take_left]

/-- Exact row decoding for any sorted adjacency list `adj`. -/
theorem CompressedCsr.decodeRow_ofAdj {N : ℕ} (adj : Fin N → List (Fin N)) (v : Fin N)
    (hsorted : ((adj v).map Fin.val).Pairwise (· ≤ ·)) :
    (CompressedCsr.ofAdj adj).decodeRow v = some ((adj v).map Fin.val) := by
  rw [CompressedCsr.decodeRow, CompressedCsr.rowSlice_ofAdj]
  simp only [CompressedCsr.ofAdj, rowBytes]
  have hlen : (adj v).length = ((adj v).map Fin.val).length := (List.length_map Fin.val).symm
  rw [hlen, ← List.append_nil (deltaEncodeBytes ((adj v).map Fin.val)),
    deltaDecodeBytes_append hsorted []]
  rfl

/-- Lossless CSR decoding theorem (`main.tex:297-308`): decoding row `v` of
`CompressedCsr.ofSimpleGraph G` recovers the exact sorted neighbour list of `v`. -/
theorem CompressedCsr.decodeRow_ofSimpleGraph {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (v : Fin N) :
    (CompressedCsr.ofSimpleGraph G).decodeRow v = some ((sortedNeighbors G v).map Fin.val) :=
  CompressedCsr.decodeRow_ofAdj (sortedNeighbors G) v (sortedNeighbors_pairwise G v)

/-- Adjacency faithfulness of `CompressedCsr.ofSimpleGraph`: a vertex `u` appears in the decoded
row for `v` if and only if `G.Adj v u`. -/
theorem CompressedCsr.mem_decodeRow_ofSimpleGraph_iff {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {v u : Fin N} {L : List ℕ}
    (hdec : (CompressedCsr.ofSimpleGraph G).decodeRow v = some L) :
    u.val ∈ L ↔ G.Adj v u := by
  rw [CompressedCsr.decodeRow_ofSimpleGraph] at hdec
  rcases Option.some.inj hdec with rfl
  rw [List.mem_map]
  constructor
  · rintro ⟨w, hw, hwval⟩
    have hwu : w = u := Fin.ext hwval
    subst hwu
    exact (mem_sortedNeighbors_iff G).mp hw
  · intro hadj
    exact ⟨u, (mem_sortedNeighbors_iff G).mpr hadj, rfl⟩

/-! ### Bridge to `CslibFrontier` Uncompressed CSR and Compression Ratio Bounds -/

private lemma byteOffset_eq_sum {N : ℕ} (adj : Fin N → List (Fin N)) :
    byteOffset adj N = ∑ v : Fin N, (rowBytes adj v).length := by
  rw [← CompressedCsr.data_length_ofAdj, CompressedCsr.ofAdj, List.length_flatMap,
    ← Fin.sum_univ_def]

private lemma csrOffset_eq_sum_degrees {N : ℕ} (adj : Fin N → List (Fin N)) :
    ∀ k ≤ N, Cslib.Algorithms.WordRAM.DFS.csrOffset adj k =
      ((List.finRange N).take k).foldl (fun acc v ↦ acc + (adj v).length) 0 := by
  intro k hk
  induction k with
  | zero => simp [Cslib.Algorithms.WordRAM.DFS.csrOffset_zero]
  | succ k ih =>
    have hkN : k < N := by omega
    have htake : (List.finRange N).take (k + 1) =
        (List.finRange N).take k ++ [⟨k, hkN⟩] := by
      rw [List.take_add_one]
      have hget : (List.finRange N)[k]? = some ⟨k, hkN⟩ := by
        rw [List.getElem?_eq_getElem (by simp [hkN])]
        simp
      rw [hget]
      rfl
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Cslib.Algorithms.WordRAM.DFS.csrOffset_succ adj hkN, ih (by omega)]

/-- The sum of degrees in `CompressedCsr.ofAdj adj` equals the uncompressed CSR total edge count
`Cslib.Algorithms.WordRAM.DFS.csrOffset adj N`. -/
theorem CompressedCsr.sum_degrees_ofAdj_eq_csrOffset {N : ℕ} (adj : Fin N → List (Fin N)) :
    ∑ v : Fin N, (CompressedCsr.ofAdj adj).degrees v =
      Cslib.Algorithms.WordRAM.DFS.csrOffset adj N := by
  have h := csrOffset_eq_sum_degrees adj N le_rfl
  rw [List.take_of_length_le (by simp)] at h
  rw [h]
  simp only [CompressedCsr.ofAdj]
  have hfold : ∀ (l : List (Fin N)) (a : ℕ),
      l.foldl (fun acc v ↦ acc + (adj v).length) a = a + (l.map fun v ↦ (adj v).length).sum := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  rw [hfold, zero_add, ← Fin.sum_univ_def]

/-- For a simple graph `G`, `Cslib.Algorithms.WordRAM.DFS.csrOffset (sortedNeighbors G) N` equals
twice the number of undirected edges `2 * |E|`. -/
theorem csrOffset_sortedNeighbors_eq_twice_card_edges {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    Cslib.Algorithms.WordRAM.DFS.csrOffset (sortedNeighbors G) N = 2 * G.edgeFinset.card := by
  rw [← CompressedCsr.sum_degrees_ofAdj_eq_csrOffset (sortedNeighbors G)]
  simp only [CompressedCsr.ofAdj, sortedNeighbors_length]
  exact SimpleGraph.sum_degrees_eq_twice_card_edges G

/-- Exact `4×` compression theorem (`main.tex:290-295`): when every delta-encoded entry across all
rows fits in a single byte (`< 128`), the compressed byte stream has length equal to the number of
directed edges (`csrOffset adj N`), so `4 * compressedBytes` equals the 32-bit uncompressed CSR
index array size `4 * csrOffset adj N` (exact `4×` reduction). -/
theorem CompressedCsr.data_length_eq_csrOffset_of_lt_128 {N : ℕ} (adj : Fin N → List (Fin N))
    (h : ∀ v : Fin N, ∀ y ∈ deltaEncode ((adj v).map Fin.val), y < 128) :
    (CompressedCsr.ofAdj adj).data.length = Cslib.Algorithms.WordRAM.DFS.csrOffset adj N := by
  rw [CompressedCsr.data_length_ofAdj, byteOffset_eq_sum,
    ← CompressedCsr.sum_degrees_ofAdj_eq_csrOffset]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [rowBytes, deltaEncodeBytes_length_eq_length_of_lt_128 (h v), List.length_map]
  rfl

/-- Guaranteed `≥ 2×` compression bound when all delta-encoded entries are `< 16384` (at most `2`
LEB128 bytes per entry): `2 * compressedBytes ≤ 4 * csrOffset adj N`. -/
theorem CompressedCsr.data_length_le_two_mul_csrOffset {N : ℕ} (adj : Fin N → List (Fin N))
    (h : ∀ v : Fin N, ∀ y ∈ deltaEncode ((adj v).map Fin.val), y < 16384) :
    (CompressedCsr.ofAdj adj).data.length ≤
      2 * Cslib.Algorithms.WordRAM.DFS.csrOffset adj N := by
  rw [CompressedCsr.data_length_ofAdj, byteOffset_eq_sum,
    ← CompressedCsr.sum_degrees_ofAdj_eq_csrOffset, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [rowBytes, deltaEncodeBytes_length_of_lt_16384 (h v), List.length_map]
  have hfilt : ((deltaEncode ((adj v).map Fin.val)).filter (fun y ↦ decide (128 ≤ y))).length ≤
      (adj v).length := by
    calc
      ((deltaEncode ((adj v).map Fin.val)).filter (fun y ↦ decide (128 ≤ y))).length
          ≤ (deltaEncode ((adj v).map Fin.val)).length := List.length_filter_le _ _
      _ = (adj v).length := by rw [deltaEncode_length, List.length_map]
  simp only [CompressedCsr.ofAdj]
  omega

/-! ### Optional Hilbert / Vertex Permutation Reordering Invariance -/

/-- Relabels vertex indices of `G : SimpleGraph (Fin N)` by a permutation `π : Fin N ≃ Fin N`
(such as a Hilbert space-filling curve ordering, `main.tex:322-333`). -/
def permuteGraph {N : ℕ} (G : SimpleGraph (Fin N)) (π : Fin N ≃ Fin N) :
    SimpleGraph (Fin N) :=
  G.comap π.symm

/-- Graph isomorphism between `G` and its vertex-permuted copy `permuteGraph G π`. -/
def permuteGraphIso {N : ℕ} (G : SimpleGraph (Fin N)) (π : Fin N ≃ Fin N) :
    G ≃g permuteGraph G π where
  toEquiv := π
  map_rel_iff' := by
    intro u v
    simp only [permuteGraph, SimpleGraph.comap_adj, Equiv.symm_apply_apply]

/-- Vertex permutation preserves extended shortest-path distances (`main.tex:322-333`). -/
theorem edist_permuteGraph {N : ℕ} (G : SimpleGraph (Fin N)) (π : Fin N ≃ Fin N)
    (u v : Fin N) :
    (permuteGraph G π).edist (π u) (π v) = G.edist u v :=
  (permuteGraphIso G π).edist_eq u v

/-- Vertex permutation preserves finite shortest-path distances. -/
theorem dist_permuteGraph {N : ℕ} (G : SimpleGraph (Fin N)) (π : Fin N ≃ Fin N)
    (u v : Fin N) :
    (permuteGraph G π).dist (π u) (π v) = G.dist u v :=
  (permuteGraphIso G π).dist_eq u v

/-- Vertex permutation preserves all `t`-hop neighbourhood ball cardinalities `|B(v, t)|`. -/
theorem card_closedBallFinset_permuteGraph {N : ℕ} (G : SimpleGraph (Fin N)) (π : Fin N ≃ Fin N)
    (v : Fin N) (t : ℕ) :
    ((permuteGraph G π).closedBallFinset (π v) t).card = (G.closedBallFinset v t).card :=
  (permuteGraphIso G π).card_closedBallFinset v t

/-- Applying the inverse of `permuteGraphIso G π` restores original vertex coordinates
(`main.tex:332-333`). -/
theorem restore_permuteGraph_vertex {N : ℕ} (G : SimpleGraph (Fin N)) (π : Fin N ≃ Fin N)
    (v : Fin N) :
    (permuteGraphIso G π).symm ((permuteGraphIso G π) v) = v :=
  (permuteGraphIso G π).symm_apply_apply v

end Papers.arxiv_2604_08374
