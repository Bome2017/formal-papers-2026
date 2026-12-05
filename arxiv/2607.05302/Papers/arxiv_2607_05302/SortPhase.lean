module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Clausecker, Florian Schintke,
   "Parallel $\mathcal O(\sqrt n)$ Overhead LSD Radix Sort", arXiv:2607.05302,
   https://arxiv.org/abs/2607.05302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05302.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange

/-!
# Radsort sort phase, Lemma 1, and Lemma 2 (Section 2.3.1, Algorithm 5)

This module formalizes the sort phase of Radsort from Section 2.3.1 of Clausecker & Schintke
(`arXiv:2607.05302`, `main.tex:463-552`):

* Algorithm 5 (`newBucketBlock` and `sortPhase`, `main.tex:500-529`), operating directly on the
  shared physical memory `(A, T)` via `readBlockAt` / `writeBlockAt` without buffering input
  blocks separately.
* **Lemma 1** (`main.tex:480-498`):
  * `lemma1_literal_counterexample`: refutes the literal strict inequality `i_out < i_in` at the
    final element of a full input block (e.g., `n = 4, σ = 2, b = 4`, all keys `0`, where
    `newBucketBlock` is invoked at `i_in = σ = 2, j = 3` with `i_out = 2 = i_in`).
  * `lemma1_repaired_mid_block` and `lemma1_repaired_le`: prove the sharp bounds
    `i_out ≤ σ - 1 + ⌊j' / b⌋`, giving strict `i_out < i_in` whenever unread elements remain in
    block `i_in` (`j_loop + 1 < l`) and `i_out ≤ i_in` at the final element (`j_loop + 1 = l`),
    which guarantees strict non-overwrite memory safety (`i_out ≤ i_in` before every write).
* **Lemma 2** (`main.tex:539-551`):
  * `lemma2_unallocated_blocks`: standalone arithmetic bound `n_π - (k_full + σ) ≥ σ`.
  * `sortPhase_unallocated_ge_sigma`: post-`sortPhase` bound proving at least `σ` blocks remain
    unallocated (`numBlocks n σ b - s.iOut ≥ σ`).
* `sortPhase_spec`: full functional correctness of Algorithm 5, proving that no unread input
  element is overwritten and each bucket's allocated block sequence holds the exact stable
  subsequence `expected.filter (fun x => key x = c)`.

## Main definitions

* `Papers.arxiv_2607_05302.BucketPtr`: `(physBlock, offset)` modeling `(p_next, p_end)`.
* `Papers.arxiv_2607_05302.SortPhaseState`: transient sort-phase state `(mem, B, C, U, iOut, iP)`.
* `Papers.arxiv_2607_05302.newBucketBlock`, `sortPhaseInit`, `sortElemStep`, `sortBlockStep`,
  `sortPhase`: Algorithm 5.
* `Papers.arxiv_2607_05302.bucketBlockLen`, `bucketElements`: logical contents of each output
  bucket after `sortPhase`.
* `Papers.arxiv_2607_05302.SortPhasePost`: postcondition passed to `fixupPhase`.

## Main results

* `Papers.arxiv_2607_05302.lemma1_literal_counterexample`: counterexample to literal
  `i_out < i_in` on `main.tex:481`.
* `Papers.arxiv_2607_05302.lemma1_repaired_mid_block`, `lemma1_repaired_le`: sharp Lemma 1.
* `Papers.arxiv_2607_05302.lemma2_unallocated_blocks`, `sortPhase_unallocated_ge_sigma`:
  Lemma 2 (`main.tex:539-551`).
* `Papers.arxiv_2607_05302.sortPhase_spec`: full correctness & memory safety of Algorithm 5.
-/

public section

namespace Papers.arxiv_2607_05302

/-- Bucket allocation entry `(p_next, p_end)` represented as a physical block index `physBlock`
and in-block write offset `offset` (`p_next = blockat(physBlock) + offset`,
`p_end = blockat(physBlock) + b`; `main.tex:451,465-466`). -/
@[ext] structure BucketPtr (n σ b : ℕ) where
  /-- Physical block currently assigned to the bucket. -/
  physBlock : Fin (numBlocks n σ b)
  /-- Number of elements already written into `physBlock` (`0 ≤ offset < b`). -/
  offset : ℕ

/-- Working state during Algorithm 5 (`sortPhase`, `main.tex:449-460`). -/
@[ext] structure SortPhaseState (α : Type*) (n σ b : ℕ) where
  /-- Current physical memory `(A, T)`. -/
  mem : Memory α n σ b
  /-- Bucket allocation array `B[0 .. σ - 1]`. -/
  B : Fin σ → BucketPtr n σ b
  /-- Number of blocks `C[c]` assigned to bucket `c`. -/
  C : Fin σ → ℕ
  /-- Usage array `U[0 .. iOut - 1]` recording the bucket owning each allocated output block. -/
  U : Fin (numBlocks n σ b) → Fin σ
  /-- Next logical output block index `i_out`. -/
  iOut : ℕ
  /-- Cursor `i_P` into the input partial-block table `P`. -/
  iP : ℕ

section SortPhaseDefs

variable {α : Type*} {n σ b : ℕ}

/-- `newBucketBlock(c)` (Algorithm 5, `main.tex:503-509`): assigns physical block `π[i_out]`
to bucket `c`, increments `C[c]`, records `U[i_out] ← c`, and advances `i_out`. -/
def newBucketBlock (perm : Fin (numBlocks n σ b) → Fin (numBlocks n σ b))
    (s : SortPhaseState α n σ b) (c : Fin σ) : SortPhaseState α n σ b :=
  if h : s.iOut < numBlocks n σ b then
    let idx : Fin (numBlocks n σ b) := ⟨s.iOut, h⟩
    { s with
      B := Function.update s.B c { physBlock := perm idx, offset := 0 }
      C := Function.update s.C c (s.C c + 1)
      U := Function.update s.U idx c
      iOut := s.iOut + 1 }
  else
    s

private def sortPhaseInit0 (hσ : 0 < σ) (inputSt : RadsortState α n σ b) :
    SortPhaseState α n σ b :=
  let zeroIdx : Fin (numBlocks n σ b) :=
    ⟨0, by rw [numBlocks_eq_div_add]; have := Nat.zero_le (n / b); omega⟩
  { mem := inputSt.mem
    B := fun _ => { physBlock := inputSt.perm zeroIdx, offset := 0 }
    C := fun _ => 0
    U := fun _ => ⟨0, hσ⟩
    iOut := 0
    iP := 0 }

/-- Initialization of Algorithm 5 (`main.tex:511-512`): zero `C`, `i_P`, `i_out` and call
`newBucketBlock(c)` for every `c ∈ Fin σ`. -/
def sortPhaseInit (hσ : 0 < σ) (inputSt : RadsortState α n σ b) : SortPhaseState α n σ b :=
  (List.finRange σ).foldl (newBucketBlock inputSt.perm) (sortPhaseInit0 hσ inputSt)

/-- Inner-loop element write of Algorithm 5 (`main.tex:517-524`): determine bucket `c = key x`,
write `x` at `B[c]`, and either allocate a fresh block via `newBucketBlock(c)` if full or
advance `B[c].offset`. -/
def sortElemStep (perm : Fin (numBlocks n σ b) → Fin (numBlocks n σ b))
    (key : α → Fin σ) (s : SortPhaseState α n σ b) (x : α) : SortPhaseState α n σ b :=
  let c := key x
  let ptr := s.B c
  let mem' :=
    if h : ptr.offset < b then
      writeBlockAt s.mem ptr.physBlock ⟨ptr.offset, h⟩ x
    else
      s.mem
  if ptr.offset + 1 = b then
    newBucketBlock perm { s with mem := mem' } c
  else
    { s with
      mem := mem'
      B := Function.update s.B c { ptr with offset := ptr.offset + 1 } }

/-- Inner `j = 0 .. l - 1` loop of Algorithm 5 (`main.tex:516-525`), reading each element `j`
live from the mutating memory `s.mem` at physical block `pIn`. -/
def sortBlockElems (perm : Fin (numBlocks n σ b) → Fin (numBlocks n σ b))
    (key : α → Fin σ) (pIn : Fin (numBlocks n σ b)) (l : ℕ)
    (s : SortPhaseState α n σ b) : SortPhaseState α n σ b :=
  ((List.finRange b).take l).foldl
    (fun cur j => sortElemStep perm key cur (readBlockAt cur.mem pIn j))
    s

/-- One outer-loop iteration of Algorithm 5 (`main.tex:513-526`) at logical input block `iIn`:
query `sizeOfNextBlock(iIn, i_P)`, update `i_P`, and sort the block's `l` elements. -/
def sortBlockStep (inputSt : RadsortState α n σ b) (key : α → Fin σ)
    (s : SortPhaseState α n σ b) (iIn : ℕ) : SortPhaseState α n σ b :=
  let res := sizeOfNextBlock inputSt iIn s.iP
  let s0 := { s with iP := res.2 }
  if h : iIn < numBlocks n σ b then
    sortBlockElems inputSt.perm key (inputSt.perm ⟨iIn, h⟩) res.1 s0
  else
    s0

/-- Full Algorithm 5 (`sortPhase`, `main.tex:510-527`) sorting all logical blocks `σ .. f - 1`
into interleaved bucket block sequences. -/
def sortPhase (hσ : 0 < σ) (inputSt : RadsortState α n σ b) (key : α → Fin σ) :
    SortPhaseState α n σ b :=
  ((List.range (inputSt.f - σ)).map (σ + ·)).foldl
    (sortBlockStep inputSt key)
    (sortPhaseInit hσ inputSt)

/-- Logical indices `0 .. s.iOut - 1` assigned to bucket `c`. -/
def bucketIndices (s : SortPhaseState α n σ b) (c : Fin σ) :
    List (Fin (numBlocks n σ b)) :=
  ((List.finRange (numBlocks n σ b)).take s.iOut).filter fun m => decide (s.U m = c)

/-- Number of used elements in output block `m < s.iOut`: if `π[m]` is bucket `U[m]`'s current
partial block (`B[U[m]].physBlock`), its length is `B[U[m]].offset`; otherwise it is full (`b`).
This matches Algorithm 6 line 572 (`p_end = blockat(π[i]) + b`). -/
def bucketBlockLen (perm : Fin (numBlocks n σ b) → Fin (numBlocks n σ b))
    (s : SortPhaseState α n σ b) (m : Fin (numBlocks n σ b)) : ℕ :=
  let c := s.U m
  if perm m = (s.B c).physBlock then (s.B c).offset else b

/-- Concatenation of all elements currently stored in bucket `c`'s allocated output blocks. -/
def bucketElements (perm : Fin (numBlocks n σ b) → Fin (numBlocks n σ b))
    (s : SortPhaseState α n σ b) (c : Fin σ) : List α :=
  (bucketIndices s c).flatMap fun m =>
    readBlockPrefix s.mem (perm m) (bucketBlockLen perm s m)

/-- Filter characterization of `bucketIndices`. -/
theorem bucketIndices_eq_filter (s : SortPhaseState α n σ b) (c : Fin σ) :
    bucketIndices s c =
      ((List.finRange (numBlocks n σ b)).take s.iOut).filter fun m => decide (s.U m = c) := by
  rfl

/-- Membership characterization of `bucketIndices`. -/
theorem mem_bucketIndices {s : SortPhaseState α n σ b} {c : Fin σ}
    {m : Fin (numBlocks n σ b)} :
    m ∈ bucketIndices s c ↔ m.val < s.iOut ∧ s.U m = c := by
  unfold bucketIndices
  rw [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hm, hU⟩
    rw [List.mem_iff_getElem] at hm
    rcases hm with ⟨t, ht, hEq⟩
    simp only [List.length_take, List.length_finRange, lt_min_iff] at ht
    have hv : m.val = t := by
      rw [← hEq]
      simp
    exact ⟨by omega, hU⟩
  · rintro ⟨hlt, hU⟩
    refine ⟨?_, hU⟩
    rw [List.mem_iff_getElem]
    exact ⟨m.val, by simp [hlt, m.isLt], by simp⟩

/-- Indices in `bucketIndices s c` appear in strictly increasing order. -/
theorem bucketIndices_pairwise_lt (s : SortPhaseState α n σ b) (c : Fin σ) :
    (bucketIndices s c).Pairwise (fun a d => a.val < d.val) := by
  unfold bucketIndices
  exact (((List.pairwise_lt_finRange _).imp fun h => h).take).filter _

/-- `bucketIndices s c` has no duplicate entries. -/
theorem bucketIndices_nodup (s : SortPhaseState α n σ b) (c : Fin σ) :
    (bucketIndices s c).Nodup := by
  unfold bucketIndices
  exact ((List.nodup_finRange _).take).filter _

/-- `bucketBlockLen` equals `(s.B (s.U m)).offset` on the active partial block of bucket `s.U m`. -/
theorem bucketBlockLen_of_eq (perm : Fin (numBlocks n σ b) → Fin (numBlocks n σ b))
    (s : SortPhaseState α n σ b) {m : Fin (numBlocks n σ b)}
    (h : perm m = (s.B (s.U m)).physBlock) :
    bucketBlockLen perm s m = (s.B (s.U m)).offset := by
  unfold bucketBlockLen
  simp [h]

/-- `bucketBlockLen` equals `b` on any completed (non-active) block of bucket `s.U m`. -/
theorem bucketBlockLen_of_ne (perm : Fin (numBlocks n σ b) → Fin (numBlocks n σ b))
    (s : SortPhaseState α n σ b) {m : Fin (numBlocks n σ b)}
    (h : perm m ≠ (s.B (s.U m)).physBlock) :
    bucketBlockLen perm s m = b := by
  unfold bucketBlockLen
  simp [h]

/-- FlatMap characterization of `bucketElements`. -/
theorem bucketElements_eq_flatMap (perm : Fin (numBlocks n σ b) → Fin (numBlocks n σ b))
    (s : SortPhaseState α n σ b) (c : Fin σ) :
    bucketElements perm s c =
      (bucketIndices s c).flatMap fun m =>
        readBlockPrefix s.mem (perm m) (bucketBlockLen perm s m) := by
  rfl

/-- Postcondition established by Algorithm 5 (`sortPhase`) and consumed by Algorithm 6
(`fixupPhase`). -/
structure SortPhasePost (perm : Fin (numBlocks n σ b) → Fin (numBlocks n σ b))
    (key : α → Fin σ) (expected : List α) (s : SortPhaseState α n σ b) : Prop where
  /-- `i_out` fits within `n_π` and leaves at least `σ` unallocated blocks (Lemma 2). -/
  iOut_le : s.iOut + σ ≤ numBlocks n σ b
  /-- At least the `σ` initial output blocks were allocated. -/
  sigma_le_iOut : σ ≤ s.iOut
  /-- `C[c]` equals the exact count of output blocks assigned to bucket `c` in `0 .. iOut - 1`. -/
  count_eq : ∀ c : Fin σ, s.C c = (bucketIndices s c).length
  /-- Every bucket has at least one allocated block. -/
  count_pos : ∀ c : Fin σ, 1 ≤ s.C c
  /-- Every bucket's current partial block has `offset < b`. -/
  offset_lt : ∀ c : Fin σ, (s.B c).offset < b
  /-- For each bucket `c`, its current partial block `B[c].physBlock` is `π[m]` for the last
  output logical index `m < iOut` with `U[m] = c`. -/
  active_is_last : ∀ c : Fin σ,
    ∃ m : Fin (numBlocks n σ b),
      m.val < s.iOut ∧ s.U m = c ∧ perm m = (s.B c).physBlock ∧
      ∀ m' : Fin (numBlocks n σ b), m'.val < s.iOut → s.U m' = c → m'.val ≤ m.val
  /-- Bucket `c`'s allocated blocks hold the exact stable subsequence of `expected` with key `c`. -/
  bucket_eq : ∀ c : Fin σ,
    bucketElements perm s c = expected.filter fun x => decide (key x = c)

end SortPhaseDefs

section ArithmeticLemmas

/-- Standalone arithmetic form of **Lemma 2** (`main.tex:539-551`): with `n_π = ⌊n / b⌋ + 2σ`
total blocks, `kFull` full blocks of `b` elements holding at most `n` elements (`kFull * b ≤ n`),
and `σ` partial blocks, the number of unallocated blocks is at least `σ`. -/
theorem lemma2_unallocated_blocks {n σ b kFull : ℕ} (hb : 0 < b) (hfull : kFull * b ≤ n) :
    σ ≤ numBlocks n σ b - (kFull + σ) := by
  have hk : kFull ≤ n / b := (Nat.le_div_iff_mul_le hb).mpr hfull
  rw [numBlocks_eq_div_add]
  omega

/-- Sharp arithmetic core of **Lemma 1** (`main.tex:480-498`): if `j'` elements have been
processed so far, bucket `c` has just filled a block (so there are `iOut - (σ - 1)` full blocks
among `0 .. iOut - 1` plus `σ - 1` partial blocks), then `iOut ≤ σ - 1 + ⌊j' / b⌋`. -/
theorem lemma1_iOut_bound_from_processed {σ b iOut j' : ℕ} (hσ : 0 < σ) (hb : 0 < b)
    (hge : σ ≤ iOut) (hfull : (iOut - (σ - 1)) * b ≤ j') :
    iOut ≤ σ - 1 + j' / b := by
  have hdiv : iOut - (σ - 1) ≤ j' / b := (Nat.le_div_iff_mul_le hb).mpr hfull
  omega

/-- **Repaired Lemma 1 (mid-block)**: if `j' ≤ (iIn - σ) * b + (jLoop + 1)` with `jLoop + 1 < b`
(so unread elements remain in input block `iIn`), then `iOut < iIn` strictly. -/
theorem lemma1_repaired_mid_block {σ b iOut iIn j' jLoop : ℕ} (hσ : 0 < σ) (hb : 0 < b)
    (hσIn : σ ≤ iIn) (hge : σ ≤ iOut) (hfull : (iOut - (σ - 1)) * b ≤ j')
    (hj' : j' ≤ (iIn - σ) * b + (jLoop + 1)) (hrem : jLoop + 1 < b) :
    iOut < iIn := by
  have h1 := lemma1_iOut_bound_from_processed hσ hb hge hfull
  have hlt : j' < (iIn - σ + 1) * b := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hdiv : j' / b < iIn - σ + 1 := (Nat.div_lt_iff_lt_mul hb).mpr hlt
  omega

/-- **Repaired Lemma 1 (end-of-block / general)**: even at the last element of a full block
(`jLoop + 1 ≤ b`), `iOut ≤ iIn` holds unconditionally, and `iOut < σ + completedBlocks` whenever
`j' ≤ completedBlocks * b`. -/
theorem lemma1_repaired_le {σ b iOut iIn j' jLoop : ℕ} (hσ : 0 < σ) (hb : 0 < b)
    (hσIn : σ ≤ iIn) (hge : σ ≤ iOut) (hfull : (iOut - (σ - 1)) * b ≤ j')
    (hj' : j' ≤ (iIn - σ) * b + (jLoop + 1)) (hjb : jLoop + 1 ≤ b) :
    iOut ≤ iIn := by
  have h1 := lemma1_iOut_bound_from_processed hσ hb hge hfull
  have hle : j' ≤ (iIn - σ + 1) * b := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hdiv : j' / b ≤ iIn - σ + 1 := by
    by_contra hgt
    have hgt' : iIn - σ + 2 ≤ j' / b := by omega
    have hmul := (Nat.le_div_iff_mul_le hb).mp hgt'
    rw [Nat.add_mul] at hmul
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  omega

end ArithmeticLemmas

section SortPhaseProof

variable {α : Type*} {n σ b : ℕ}

/-- Core invariant maintained throughout the element-by-element execution of `sortPhase`
(before each element write, and after each completed block). -/
private structure SortInv (inputSt : RadsortState α n σ b) (key : α → Fin σ)
    (s : SortPhaseState α n σ b) (iIn : ℕ) (processed : List α) : Prop where
  /-- `σ ≤ i_out ≤ iIn` (guarantees every active output block has logical index `< iIn`). -/
  sigma_le_iOut : σ ≤ s.iOut
  iOut_le_iIn : s.iOut ≤ iIn
  /-- Bucket block counts match `bucketIndices`. -/
  count_eq : ∀ c : Fin σ, s.C c = (bucketIndices s c).length
  count_pos : ∀ c : Fin σ, 1 ≤ s.C c
  /-- Partial offsets are `< b`. -/
  offset_lt : ∀ c : Fin σ, (s.B c).offset < b
  /-- Active block `B[c].physBlock` is `π[m]` for the last output index `m < iOut` of bucket `c`. -/
  active_is_last : ∀ c : Fin σ,
    ∃ m : Fin (numBlocks n σ b),
      m.val < s.iOut ∧ s.U m = c ∧ inputSt.perm m = (s.B c).physBlock ∧
      ∀ m' : Fin (numBlocks n σ b), m'.val < s.iOut → s.U m' = c → m'.val ≤ m.val
  /-- Each bucket holds the exact stable subsequence of `processed` with key `c`. -/
  bucket_eq : ∀ c : Fin σ,
    bucketElements inputSt.perm s c = processed.filter fun x => decide (key x = c)
  /-- Every unread logical block `i' ∈ [iIn, f)` still has its exact original contents. -/
  unread_intact : ∀ (i' : Fin (numBlocks n σ b)), iIn ≤ i'.val → i'.val < inputSt.f →
    ∀ j : Fin b, readBlockAt s.mem (inputSt.perm i') j = readBlockAt inputSt.mem (inputSt.perm i') j

private theorem sum_count_eq_iOut {s : SortPhaseState α n σ b}
    (hiOut : s.iOut ≤ numBlocks n σ b)
    (hcount : ∀ c : Fin σ, s.C c = (bucketIndices s c).length) :
    ∑ c : Fin σ, s.C c = s.iOut := by
  have hlen : ∀ (l : List (Fin (numBlocks n σ b))),
      ∑ c : Fin σ, (l.filter fun m => decide (s.U m = c)).length = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
        rw [List.length_cons, ← ih]
        have hstep : ∀ c : Fin σ,
            ((a :: t).filter fun m => decide (s.U m = c)).length =
              (t.filter fun m => decide (s.U m = c)).length + (if s.U a = c then 1 else 0) := by
          intro c
          by_cases hac : s.U a = c
          · simp [hac]
          · simp [hac]
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ (s.U a)]
        simp
  simp_rw [hcount, bucketIndices]
  rw [hlen, List.length_take, List.length_finRange, Nat.min_eq_left hiOut]

private theorem length_bucketElements {perm : Fin (numBlocks n σ b) → Fin (numBlocks n σ b)}
    (hperm : Function.Bijective perm) {s : SortPhaseState α n σ b} (c : Fin σ)
    (hoff : (s.B c).offset < b)
    (hlast : ∃ m : Fin (numBlocks n σ b),
      m.val < s.iOut ∧ s.U m = c ∧ perm m = (s.B c).physBlock ∧
      ∀ m' : Fin (numBlocks n σ b), m'.val < s.iOut → s.U m' = c → m'.val ≤ m.val) :
    (bucketElements perm s c).length = ((bucketIndices s c).length - 1) * b + (s.B c).offset := by
  rcases hlast with ⟨mLast, hmLt, hmU, hmPhys, hmMax⟩
  have hmem : mLast ∈ bucketIndices s c := by
    unfold bucketIndices
    rw [List.mem_filter]
    refine ⟨?_, by simp [hmU]⟩
    rw [List.mem_iff_getElem]
    refine ⟨mLast.val, by simp [hmLt, mLast.isLt], ?_⟩
    simp
  have hnodup : (bucketIndices s c).Nodup :=
    ((List.nodup_finRange _).take).filter _
  have hlen_each : ∀ m ∈ bucketIndices s c,
      (readBlockPrefix s.mem (perm m) (bucketBlockLen perm s m)).length =
        if m = mLast then (s.B c).offset else b := by
    intro m hm
    unfold bucketIndices at hm
    rw [List.mem_filter, decide_eq_true_eq] at hm
    unfold bucketBlockLen
    rw [hm.2, length_readBlockPrefix]
    by_cases hmm : m = mLast
    · subst hmm
      simp [hmPhys, Nat.min_eq_left (Nat.le_of_lt hoff)]
    · have hne : perm m ≠ (s.B c).physBlock := by
        intro heq
        exact hmm (hperm.1 (heq.trans hmPhys.symm))
      simp [hne, hmm]
  have hsum : ∀ (l : List (Fin (numBlocks n σ b))), l.Nodup → mLast ∈ l →
      (l.map fun m => if m = mLast then (s.B c).offset else b).sum =
        (l.length - 1) * b + (s.B c).offset := by
    intro l hnd hm
    induction l with
    | nil => cases hm
    | cons a t ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.sum_cons, List.length_cons]
        by_cases ham : a = mLast
        · subst ham
          simp only [↓reduceIte, Nat.add_sub_cancel]
          have htail : (t.map fun m => if m = a then (s.B c).offset else b).sum =
              t.length * b := by
            have hconst : (t.map fun m => if m = a then (s.B c).offset else b) =
                List.replicate t.length b := by
              apply List.ext_getElem
              · simp
              · intro idx h1 h2
                simp only [List.getElem_map, List.getElem_replicate]
                have hne : t[idx]'(by simpa using h1) ≠ a :=
                  fun heq => hnd.1 (heq ▸ List.getElem_mem _)
                simp [hne]
            rw [hconst, List.sum_replicate]
            simp
          rw [htail, Nat.add_comm]
        · simp only [ham, ↓reduceIte]
          have hm' : mLast ∈ t := List.mem_of_ne_of_mem (Ne.symm ham) hm
          have hpos : 0 < t.length := List.length_pos_of_mem hm'
          rw [ih hnd.2 hm']
          have hsub : t.length = (t.length - 1) + 1 := by omega
          conv_rhs => rw [Nat.add_sub_cancel, hsub, Nat.add_mul, Nat.one_mul]
          omega
  unfold bucketElements
  rw [List.length_flatMap]
  have hmap :
      ((bucketIndices s c).map fun m =>
        (readBlockPrefix s.mem (perm m) (bucketBlockLen perm s m)).length) =
      ((bucketIndices s c).map fun m => if m = mLast then (s.B c).offset else b) :=
    List.map_congr_left hlen_each
  rw [hmap]
  exact hsum (bucketIndices s c) hnodup hmem

private theorem sum_length_filter_eq {α : Type*} {σ : ℕ} (key : α → Fin σ) (l : List α) :
    ∑ c : Fin σ, (l.filter fun x => decide (key x = c)).length = l.length := by
  induction l with
  | nil => simp
  | cons x t ih =>
      rw [List.length_cons, ← ih]
      have hstep : ∀ c : Fin σ,
          ((x :: t).filter fun y => decide (key y = c)).length =
            (t.filter fun y => decide (key y = c)).length + (if key x = c then 1 else 0) := by
        intro c
        by_cases hxc : key x = c
        · simp [hxc]
        · simp [hxc]
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ (key x)]
      simp

/-- Key counting identity relating `s.iOut`, `s.B`, and `processed.length`:
`(s.iOut - σ) * b + ∑ c, (s.B c).offset = processed.length`. -/
private theorem full_blocks_mul_add_offsets_eq {inputSt : RadsortState α n σ b}
    {key : α → Fin σ} {s : SortPhaseState α n σ b} {iIn : ℕ} {processed : List α}
    (hperm : Function.Bijective inputSt.perm) (hiOut : s.iOut ≤ numBlocks n σ b)
    (hinv : SortInv inputSt key s iIn processed) :
    (s.iOut - σ) * b + ∑ c : Fin σ, (s.B c).offset = processed.length := by
  have h1 : ∀ c : Fin σ,
      (processed.filter fun x => decide (key x = c)).length =
        (s.C c - 1) * b + (s.B c).offset := by
    intro c
    rw [← hinv.bucket_eq c,
      length_bucketElements hperm c (hinv.offset_lt c) (hinv.active_is_last c), hinv.count_eq c]
  have hsum : ∑ c : Fin σ, ((s.C c - 1) * b + (s.B c).offset) = processed.length := by
    simp_rw [← h1]
    exact sum_length_filter_eq key processed
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have hsub_sum : ∑ c : Fin σ, (s.C c - 1) = s.iOut - σ := by
    have hadd : (∑ c : Fin σ, (s.C c - 1)) + σ = ∑ c : Fin σ, s.C c := by
      have hcard : (∑ c : Fin σ, (s.C c - 1)) + σ =
          (∑ c : Fin σ, (s.C c - 1)) + ∑ _c : Fin σ, (1 : ℕ) := by simp
      rw [hcard, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      have := hinv.count_pos c
      omega
    have htot := sum_count_eq_iOut hiOut hinv.count_eq
    omega
  rw [hsub_sum] at hsum
  exact hsum

/-- `sortPhaseInit` establishes `SortInv` at `iIn = σ` with `processed = []`. -/
private theorem sortPhaseInit_inv (hσ : 0 < σ) (hb : 0 < b) (inputSt : RadsortState α n σ b)
    (key : α → Fin σ) :
    SortInv inputSt key (sortPhaseInit hσ inputSt) σ [] := by
  have hstep : ∀ (m : ℕ) (hm : m ≤ σ),
      let s := ((List.finRange σ).take m).foldl
        (newBucketBlock inputSt.perm) (sortPhaseInit0 hσ inputSt)
      s.mem = inputSt.mem ∧
      s.iOut = m ∧
      s.iP = 0 ∧
      (∀ c : Fin σ, s.C c = if c.val < m then 1 else 0) ∧
      (∀ (idx : Fin (numBlocks n σ b)) (hidx : idx.val < m),
        s.U idx = ⟨idx.val, Nat.lt_of_lt_of_le hidx hm⟩) ∧
      (∀ c : Fin σ, c.val < m →
        s.B c = { physBlock := inputSt.perm
                    ⟨c.val, by rw [numBlocks_eq_div_add]; have := Nat.zero_le (n / b); omega⟩
                  offset := 0 }) := by
    intro m hm
    induction m with
    | zero =>
        refine ⟨rfl, rfl, rfl, fun c => by simp [sortPhaseInit0],
          fun _ h => absurd h (Nat.not_lt_zero _),
          fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
        have hm' : m < σ := Nat.lt_of_succ_le hm
        obtain ⟨ihMem, ihOut, ihP, ihC, ihU, ihB⟩ := ih (Nat.le_of_lt hm')
        have htake : (List.finRange σ).take (m + 1) =
            (List.finRange σ).take m ++ [⟨m, hm'⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hm'])]
          simp
        dsimp only
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set s₀ := ((List.finRange σ).take m).foldl
          (newBucketBlock inputSt.perm) (sortPhaseInit0 hσ inputSt)
        have hm_nb : s₀.iOut < numBlocks n σ b := by
          rw [ihOut, numBlocks_eq_div_add]
          have := Nat.zero_le (n / b)
          omega
        simp only [newBucketBlock, hm_nb, ↓reduceDIte]
        refine ⟨ihMem, by omega, ihP, ?_, ?_, ?_⟩
        · intro c
          by_cases hcm : c = ⟨m, hm'⟩
          · subst hcm
            rw [Function.update_self, ihC ⟨m, hm'⟩]
            simp
          · rw [Function.update_of_ne hcm, ihC c]
            have hne : c.val ≠ m := fun h => hcm (Fin.ext h)
            by_cases hlt : c.val < m <;> simp [hlt, hne, Nat.lt_succ_iff, Nat.le_iff_lt_or_eq]
        · intro idx hidx
          by_cases hEq : idx = ⟨s₀.iOut, hm_nb⟩
          · subst hEq
            simp [ihOut.symm]
          · rw [Function.update_of_ne hEq]
            have hne : idx.val ≠ m := fun h => hEq (Fin.ext (by dsimp only; omega))
            have hlt : idx.val < m := by omega
            exact ihU idx hlt
        · intro c hc
          by_cases hcm : c = ⟨m, hm'⟩
          · subst hcm
            rw [Function.update_self]
            congr 1
            congr 1
            apply Fin.ext
            dsimp only
            exact ihOut
          · rw [Function.update_of_ne hcm]
            have hne : c.val ≠ m := fun h => hcm (Fin.ext h)
            have hlt : c.val < m := by omega
            exact ihB c hlt
  have hall := hstep σ (le_refl σ)
  rw [List.take_of_length_le (by simp)] at hall
  change (sortPhaseInit hσ inputSt).mem = inputSt.mem ∧
      (sortPhaseInit hσ inputSt).iOut = σ ∧
      (sortPhaseInit hσ inputSt).iP = 0 ∧
      (∀ c : Fin σ, (sortPhaseInit hσ inputSt).C c = if c.val < σ then 1 else 0) ∧
      (∀ (idx : Fin (numBlocks n σ b)) (hidx : idx.val < σ),
        (sortPhaseInit hσ inputSt).U idx = ⟨idx.val, hidx⟩) ∧
      (∀ c : Fin σ, c.val < σ →
        (sortPhaseInit hσ inputSt).B c =
          { physBlock := inputSt.perm
              ⟨c.val, by rw [numBlocks_eq_div_add]; have := Nat.zero_le (n / b); omega⟩
            offset := 0 }) at hall
  obtain ⟨hMem, hOut, _, hC, hU, hB⟩ := hall
  have hbind : ∀ c : Fin σ,
      bucketIndices (sortPhaseInit hσ inputSt) c =
        [⟨c.val, by rw [numBlocks_eq_div_add]; have := Nat.zero_le (n / b); omega⟩] := by
    intro c
    unfold bucketIndices
    rw [hOut]
    have hlt : c.val < numBlocks n σ b := by
      rw [numBlocks_eq_div_add]
      have := Nat.zero_le (n / b)
      omega
    have hfilt : ∀ (k : ℕ) (hk : k ≤ σ),
        (((List.finRange (numBlocks n σ b)).take k).filter
          fun m => decide ((sortPhaseInit hσ inputSt).U m = c)) =
          if c.val < k then [⟨c.val, hlt⟩] else [] := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ihk =>
          have hk' : k < σ := Nat.lt_of_succ_le hk
          have hk_nb : k < numBlocks n σ b := by
            rw [numBlocks_eq_div_add]
            have := Nat.zero_le (n / b)
            omega
          have htake : (List.finRange (numBlocks n σ b)).take (k + 1) =
              (List.finRange (numBlocks n σ b)).take k ++ [⟨k, hk_nb⟩] := by
            rw [List.take_succ_eq_append_getElem (by simp [hk_nb])]
            simp
          rw [htake, List.filter_append, ihk (Nat.le_of_lt hk'), List.filter_cons, List.filter_nil]
          have hUk : (sortPhaseInit hσ inputSt).U ⟨k, hk_nb⟩ = ⟨k, hk'⟩ := hU ⟨k, hk_nb⟩ hk'
          by_cases hck : c.val = k
          · have hEq : (sortPhaseInit hσ inputSt).U ⟨k, hk_nb⟩ = c := by
              rw [hUk]
              exact Fin.ext hck.symm
            have hnot : ¬c.val < k := by omega
            have hlt' : c.val < k + 1 := by omega
            simp only [hnot, hlt', ↓reduceIte, hEq, decide_true, List.nil_append]
            congr 1
            exact Fin.ext hck.symm
          · have hne : (sortPhaseInit hσ inputSt).U ⟨k, hk_nb⟩ ≠ c := by
              rw [hUk]
              intro heq
              exact hck (congrArg Fin.val heq).symm
            by_cases hlt_k : c.val < k
            · have hlt' : c.val < k + 1 := by omega
              simp [hlt_k, hlt', hne]
            · have hnot' : ¬c.val < k + 1 := by omega
              simp [hlt_k, hnot', hne]
    simpa [c.isLt] using hfilt σ (le_refl σ)
  refine
    { sigma_le_iOut := by omega
      iOut_le_iIn := by omega
      count_eq := fun c => by simp [hC c, c.isLt, hbind c]
      count_pos := fun c => by simp [hC c, c.isLt]
      offset_lt := fun c => by rw [hB c c.isLt]; exact hb
      active_is_last := fun c => ?_
      bucket_eq := fun c => ?_
      unread_intact := fun i' _ _ j => by rw [hMem] }
  · have hc_nb : c.val < numBlocks n σ b := by
      rw [numBlocks_eq_div_add]
      have := Nat.zero_le (n / b)
      omega
    refine ⟨⟨c.val, hc_nb⟩, ?_, ?_, ?_, ?_⟩
    · dsimp only; omega
    · exact hU ⟨c.val, hc_nb⟩ c.isLt
    · rw [hB c c.isLt]
    · intro m' hm' hUm'
      have hm'_σ : m'.val < σ := by omega
      have hEq := hU m' hm'_σ
      rw [hUm'] at hEq
      have hv := congrArg Fin.val hEq
      dsimp only at hv ⊢
      omega
  · unfold bucketElements
    have hc_nb : c.val < numBlocks n σ b := by
      rw [numBlocks_eq_div_add]
      have := Nat.zero_le (n / b)
      omega
    rw [hbind c, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    unfold bucketBlockLen
    dsimp only
    rw [hU ⟨c.val, hc_nb⟩ c.isLt]
    simp [hB c c.isLt]

/-- Helper: `bucketIndices` after `newBucketBlock` appends the new index for `c` and leaves
all other buckets unchanged. -/
private theorem bucketIndices_newBucketBlock (perm : Fin (numBlocks n σ b) → Fin (numBlocks n σ b))
    (s : SortPhaseState α n σ b) (hiOut : s.iOut < numBlocks n σ b) (c d : Fin σ) :
    bucketIndices (newBucketBlock perm s c) d =
      if d = c then bucketIndices s c ++ [⟨s.iOut, hiOut⟩] else bucketIndices s d := by
  unfold bucketIndices
  simp only [newBucketBlock, hiOut, ↓reduceDIte]
  have htake : (List.finRange (numBlocks n σ b)).take (s.iOut + 1) =
      (List.finRange (numBlocks n σ b)).take s.iOut ++ [⟨s.iOut, hiOut⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp [hiOut])]
    simp
  rw [htake, List.filter_append, List.filter_cons, List.filter_nil, Function.update_self]
  have hprefix :
      ((List.finRange (numBlocks n σ b)).take s.iOut).filter
        (fun m => decide (Function.update s.U ⟨s.iOut, hiOut⟩ c m = d)) =
      ((List.finRange (numBlocks n σ b)).take s.iOut).filter
        (fun m => decide (s.U m = d)) := by
    apply List.filter_congr
    intro m hm
    rw [List.mem_iff_getElem] at hm
    rcases hm with ⟨idx, hidx, rfl⟩
    simp only [List.length_take, List.length_finRange, lt_min_iff] at hidx
    have hne : (⟨idx, by omega⟩ : Fin (numBlocks n σ b)) ≠ ⟨s.iOut, hiOut⟩ := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
    simp [Function.update_of_ne hne]
  rw [hprefix]
  by_cases hdc : d = c
  · subst hdc
    simp
  · have hne : c ≠ d := Ne.symm hdc
    simp [hdc, hne]

/-- One step of `sortElemStep` preserves `SortInv` (with `iOut` bounded by `iIn` when
`jLoop + 1 < l`, and by `iIn + 1` in general). -/
private theorem sortElemStep_inv (hb : 0 < b)
    {inputSt : RadsortState α n σ b} (hperm : Function.Bijective inputSt.perm)
    (hf : inputSt.f ≤ numBlocks n σ b) (key : α → Fin σ)
    {s : SortPhaseState α n σ b} {iIn nextBound : ℕ} {processed : List α}
    (hIn_lt : iIn < inputSt.f)
    (hinv : SortInv inputSt key s iIn processed)
    (x : α)
    (hbound_full : ∀ (_ : (s.B (key x)).offset + 1 = b), s.iOut + 1 ≤ nextBound)
    (hbound_keep : iIn ≤ nextBound) :
    SortInv inputSt key (sortElemStep inputSt.perm key s x) nextBound (processed ++ [x]) := by
  set c := key x
  set ptr := s.B c
  have hoff : ptr.offset < b := hinv.offset_lt c
  obtain ⟨mLast, hmLast_lt, hmLast_U, hmLast_phys, hmLast_max⟩ := hinv.active_is_last c
  have hiOut_nb : s.iOut < numBlocks n σ b := by
    have := hinv.iOut_le_iIn
    omega
  set mem1 := writeBlockAt s.mem ptr.physBlock ⟨ptr.offset, hoff⟩ x
  have hne_unread : ∀ (i' : Fin (numBlocks n σ b)), iIn ≤ i'.val →
      ptr.physBlock ≠ inputSt.perm i' := by
    intro i' hi' heq
    have h1 : inputSt.perm mLast = inputSt.perm i' := hmLast_phys.trans heq
    have h2 : mLast = i' := hperm.1 h1
    have := hinv.iOut_le_iIn
    have hv := congrArg Fin.val h2
    omega
  have hunread1 : ∀ (i' : Fin (numBlocks n σ b)), iIn ≤ i'.val → i'.val < inputSt.f →
      ∀ j : Fin b,
        readBlockAt mem1 (inputSt.perm i') j = readBlockAt inputSt.mem (inputSt.perm i') j := by
    intro i' hi' hif j
    rw [readBlockAt_writeBlockAt_of_ne_block _ (hne_unread i' hi')]
    exact hinv.unread_intact i' hi' hif j
  have hmem1_other : ∀ (m : Fin (numBlocks n σ b)), m.val < s.iOut → m ≠ mLast →
      ∀ l, readBlockPrefix mem1 (inputSt.perm m) l = readBlockPrefix s.mem (inputSt.perm m) l := by
    intro m _ hne l
    have hpne : ptr.physBlock ≠ inputSt.perm m := by
      intro heq
      exact hne (hperm.1 (heq.symm.trans hmLast_phys.symm))
    exact readBlockPrefix_writeBlockAt_of_ne s.mem hpne ⟨ptr.offset, hoff⟩ x l
  have hmem1_self :
      readBlockPrefix mem1 (inputSt.perm mLast) (ptr.offset + 1) =
        readBlockPrefix s.mem (inputSt.perm mLast) ptr.offset ++ [x] := by
    rw [hmLast_phys]
    exact readBlockPrefix_writeBlockAt_succ s.mem ptr.physBlock ⟨ptr.offset, hoff⟩ x
  have hsplit_c : ∀ (l : List (Fin (numBlocks n σ b))), l.Nodup →
      (∀ m ∈ l, m.val < s.iOut ∧ s.U m = c) → mLast ∈ l →
      (∀ m ∈ l, m.val ≤ mLast.val) →
      l.Pairwise (fun a d => a.val < d.val) →
      ∃ pref, l = pref ++ [mLast] ∧ ∀ m ∈ pref, m ≠ mLast := by
    intro l _ _ hmem hmax hpw
    cases hrev : l.reverse with
    | nil =>
        have hl : l = [] := List.reverse_eq_nil_iff.mp hrev
        subst hl
        cases hmem
    | cons lastElem revPref =>
        have hl : l = revPref.reverse ++ [lastElem] := by
          have := congrArg List.reverse hrev
          simpa using this
        have hlast_eq : lastElem = mLast := by
          have hmem_last : lastElem ∈ l := by rw [hl]; simp
          have hle1 : lastElem.val ≤ mLast.val := hmax lastElem hmem_last
          rw [hl] at hmem hpw
          rcases List.mem_append.mp hmem with hInPref | hInSing
          · have hpw_app := List.pairwise_append.mp hpw
            have hlt := hpw_app.2.2 mLast hInPref lastElem (List.mem_singleton_self _)
            omega
          · exact (List.mem_singleton.mp hInSing).symm
        subst hlast_eq
        refine ⟨revPref.reverse, hl, ?_⟩
        intro m hm hEq
        subst hEq
        rw [hl] at hpw
        have hlt := (List.pairwise_append.mp hpw).2.2 m hm m (List.mem_singleton_self _)
        omega
  have hpw_bi : (bucketIndices s c).Pairwise (fun a d => a.val < d.val) := by
    unfold bucketIndices
    have hfr : (List.finRange (numBlocks n σ b)).Pairwise (fun a d => a.val < d.val) :=
      (List.pairwise_lt_finRange _).imp fun h => h
    exact (hfr.take).filter _
  have hmem_mLast : mLast ∈ bucketIndices s c := by
    unfold bucketIndices
    rw [List.mem_filter]
    refine ⟨?_, by simp [hmLast_U]⟩
    rw [List.mem_iff_getElem]
    exact ⟨mLast.val, by simp [hmLast_lt, mLast.isLt], by simp⟩
  have hbi_props : ∀ m ∈ bucketIndices s c, m.val < s.iOut ∧ s.U m = c := by
    intro m hm
    unfold bucketIndices at hm
    rw [List.mem_filter, decide_eq_true_eq] at hm
    refine ⟨?_, hm.2⟩
    rw [List.mem_iff_getElem] at hm
    rcases hm.1 with ⟨idx, hidx, hEq⟩
    simp only [List.length_take, List.length_finRange, lt_min_iff] at hidx
    have hv : m.val = idx := by rw [← hEq]; simp
    omega
  obtain ⟨prefC, hprefC_eq, hprefC_ne⟩ := hsplit_c (bucketIndices s c)
    (((List.nodup_finRange _).take).filter _) hbi_props hmem_mLast
    (fun m hm => hmLast_max m (hbi_props m hm).1 (hbi_props m hm).2) hpw_bi
  by_cases hfull : ptr.offset + 1 = b
  · have hstep_eq : sortElemStep inputSt.perm key s x =
        newBucketBlock inputSt.perm { s with mem := mem1 } c := by
      unfold sortElemStep
      dsimp only
      simp only [show (s.B (key x)).offset < b from hoff, ↓reduceDIte,
        show (s.B (key x)).offset + 1 = b from hfull, ↓reduceIte]
      rfl
    rw [hstep_eq]
    set s' := newBucketBlock inputSt.perm { s with mem := mem1 } c
    have hiOut_nb' : ({ s with mem := mem1 } : SortPhaseState α n σ b).iOut < numBlocks n σ b :=
      hiOut_nb
    have hs'_iOut : s'.iOut = s.iOut + 1 := by simp [s', newBucketBlock, hiOut_nb']
    have hs'_mem : s'.mem = mem1 := by simp [s', newBucketBlock, hiOut_nb']
    have hs'_B_self : s'.B c = { physBlock := inputSt.perm ⟨s.iOut, hiOut_nb⟩, offset := 0 } := by
      simp [s', newBucketBlock, hiOut_nb']
    have hs'_B_other : ∀ d : Fin σ, d ≠ c → s'.B d = s.B d := by
      intro d hd
      simp [s', newBucketBlock, hiOut_nb', Function.update_of_ne hd]
    have hs'_C_self : s'.C c = s.C c + 1 := by simp [s', newBucketBlock, hiOut_nb']
    have hs'_C_other : ∀ d : Fin σ, d ≠ c → s'.C d = s.C d := by
      intro d hd
      simp [s', newBucketBlock, hiOut_nb', Function.update_of_ne hd]
    have hs'_U_new : s'.U ⟨s.iOut, hiOut_nb⟩ = c := by simp [s', newBucketBlock, hiOut_nb']
    have hs'_U_old : ∀ (m : Fin (numBlocks n σ b)), m.val < s.iOut → s'.U m = s.U m := by
      intro m hm
      have hne : m ≠ ⟨s.iOut, hiOut_nb⟩ := fun h => by
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
      simp [s', newBucketBlock, hiOut_nb', Function.update_of_ne hne]
    have hs'_bi : ∀ d : Fin σ,
        bucketIndices s' d =
          if d = c then bucketIndices s c ++ [⟨s.iOut, hiOut_nb⟩] else bucketIndices s d := by
      intro d
      simpa [s', bucketIndices] using
        bucketIndices_newBucketBlock inputSt.perm { s with mem := mem1 } hiOut_nb c d
    refine
      { sigma_le_iOut := by have := hinv.sigma_le_iOut; omega
        iOut_le_iIn := by rw [hs'_iOut]; exact hbound_full hfull
        count_eq := fun d => ?_
        count_pos := fun d => ?_
        offset_lt := fun d => ?_
        active_is_last := fun d => ?_
        bucket_eq := fun d => ?_
        unread_intact := fun i' hi' hif j => by
          rw [hs'_mem]
          exact hunread1 i' (by omega) hif j }
    · rw [hs'_bi d]
      by_cases hdc : d = c
      · subst hdc
        simp [hs'_C_self, hinv.count_eq c]
      · simp [hdc, hs'_C_other d hdc, hinv.count_eq d]
    · by_cases hdc : d = c
      · subst hdc
        have := hinv.count_pos c
        rw [hs'_C_self]
        omega
      · rw [hs'_C_other d hdc]
        exact hinv.count_pos d
    · by_cases hdc : d = c
      · subst hdc
        rw [hs'_B_self]
        exact hb
      · rw [hs'_B_other d hdc]
        exact hinv.offset_lt d
    · by_cases hdc : d = c
      · subst hdc
        refine ⟨⟨s.iOut, hiOut_nb⟩, by dsimp only; omega, hs'_U_new, by rw [hs'_B_self], ?_⟩
        intro m' hm' _
        dsimp only
        omega
      · obtain ⟨mD, hmD_lt, hmD_U, hmD_phys, hmD_max⟩ := hinv.active_is_last d
        refine ⟨mD, by omega, by rw [hs'_U_old mD hmD_lt, hmD_U],
          by rw [hs'_B_other d hdc, hmD_phys], ?_⟩
        intro m' hm' hUm'
        have hm'_lt : m'.val < s.iOut := by
          by_contra hge
          have heq : m' = ⟨s.iOut, hiOut_nb⟩ := Fin.ext (by dsimp only; omega)
          rw [heq, hs'_U_new] at hUm'
          exact hdc hUm'.symm
        rw [hs'_U_old m' hm'_lt] at hUm'
        exact hmD_max m' hm'_lt hUm'
    · by_cases hdc : d = c
      · subst hdc
        unfold bucketElements
        rw [hs'_bi c]
        simp only [↓reduceIte]
        rw [hprefC_eq, List.flatMap_append, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.append_nil]
        have hpref_eq :
            (prefC.flatMap fun m =>
              readBlockPrefix s'.mem (inputSt.perm m) (bucketBlockLen inputSt.perm s' m)) =
            (prefC.flatMap fun m =>
              readBlockPrefix s.mem (inputSt.perm m) (bucketBlockLen inputSt.perm s m)) := by
          apply List.flatMap_congr
          intro m hm
          have hm_in : m ∈ bucketIndices s c := by rw [hprefC_eq]; simp [hm]
          have hm_lt : m.val < s.iOut := (hbi_props m hm_in).1
          have hm_U : s.U m = c := (hbi_props m hm_in).2
          have hm_ne_last : m ≠ mLast := hprefC_ne m hm
          have hne_new : inputSt.perm m ≠ (s'.B c).physBlock := by
            rw [hs'_B_self]
            intro heq
            have := congrArg Fin.val (hperm.1 heq)
            dsimp only at this
            omega
          have hne_old : inputSt.perm m ≠ (s.B c).physBlock := by
            intro heq
            exact hm_ne_last (hperm.1 (heq.trans hmLast_phys.symm))
          have hlen1 : bucketBlockLen inputSt.perm s' m = b := by
            unfold bucketBlockLen
            dsimp only
            rw [hs'_U_old m hm_lt, hm_U]
            simp [hne_new]
          have hlen2 : bucketBlockLen inputSt.perm s m = b := by
            unfold bucketBlockLen
            dsimp only
            rw [hm_U]
            simp [hne_old]
          rw [hlen1, hlen2, hs'_mem]
          exact hmem1_other m hm_lt hm_ne_last b
        have hmLast_eq :
            readBlockPrefix s'.mem (inputSt.perm mLast) (bucketBlockLen inputSt.perm s' mLast) =
              readBlockPrefix s.mem (inputSt.perm mLast)
                (bucketBlockLen inputSt.perm s mLast) ++ [x] := by
          have hne_new : inputSt.perm mLast ≠ (s'.B c).physBlock := by
            rw [hs'_B_self]
            intro heq
            have := congrArg Fin.val (hperm.1 heq)
            dsimp only at this
            omega
          have hlen1 : bucketBlockLen inputSt.perm s' mLast = b := by
            unfold bucketBlockLen
            dsimp only
            rw [hs'_U_old mLast hmLast_lt, hmLast_U]
            simp [hne_new]
          have hlen2 : bucketBlockLen inputSt.perm s mLast = ptr.offset := by
            unfold bucketBlockLen
            dsimp only
            rw [hmLast_U]
            simp [hmLast_phys, ptr]
          rw [hlen1, hlen2, hs'_mem]
          simpa [hfull] using hmem1_self
        have hnew_empty :
            readBlockPrefix s'.mem (inputSt.perm ⟨s.iOut, hiOut_nb⟩)
              (bucketBlockLen inputSt.perm s' ⟨s.iOut, hiOut_nb⟩) = [] := by
          unfold bucketBlockLen
          dsimp only
          rw [hs'_U_new, hs'_B_self]
          simp
        rw [hpref_eq, hmLast_eq, hnew_empty, List.append_nil, ← List.append_assoc]
        have hold :
            (prefC.flatMap fun m =>
              readBlockPrefix s.mem (inputSt.perm m) (bucketBlockLen inputSt.perm s m)) ++
              readBlockPrefix s.mem (inputSt.perm mLast)
                (bucketBlockLen inputSt.perm s mLast) =
            bucketElements inputSt.perm s c := by
          unfold bucketElements
          rw [hprefC_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hold, hinv.bucket_eq c, List.filter_append, List.filter_cons, List.filter_nil]
        simp [c]
      · unfold bucketElements
        rw [hs'_bi d]
        simp only [hdc, ↓reduceIte]
        have hsame :
            ((bucketIndices s d).flatMap fun m =>
              readBlockPrefix s'.mem (inputSt.perm m) (bucketBlockLen inputSt.perm s' m)) =
            bucketElements inputSt.perm s d := by
          unfold bucketElements
          apply List.flatMap_congr
          intro m hm
          unfold bucketIndices at hm
          rw [List.mem_filter, decide_eq_true_eq] at hm
          have hm_lt : m.val < s.iOut := by
            rw [List.mem_iff_getElem] at hm
            rcases hm.1 with ⟨idx, hidx, hEq⟩
            simp only [List.length_take, List.length_finRange, lt_min_iff] at hidx
            have hv : m.val = idx := by rw [← hEq]; simp
            omega
          have hm_ne_last : m ≠ mLast := by
            intro hEq
            subst hEq
            exact hdc (hm.2.symm.trans hmLast_U)
          have hlen : bucketBlockLen inputSt.perm s' m = bucketBlockLen inputSt.perm s m := by
            unfold bucketBlockLen
            dsimp only
            rw [hs'_U_old m hm_lt, hm.2, hs'_B_other d hdc]
          rw [hlen, hs'_mem]
          exact hmem1_other m hm_lt hm_ne_last _
        rw [hsame, hinv.bucket_eq d, List.filter_append, List.filter_cons, List.filter_nil]
        have hne : key x ≠ d := Ne.symm hdc
        simp [hne]
  · have hstep_eq : sortElemStep inputSt.perm key s x =
        { s with
          mem := mem1
          B := Function.update s.B c { ptr with offset := ptr.offset + 1 } } := by
      unfold sortElemStep
      dsimp only
      simp only [show (s.B (key x)).offset < b from hoff, ↓reduceDIte,
        show (s.B (key x)).offset + 1 ≠ b from hfull, ↓reduceIte]
      rfl
    rw [hstep_eq]
    set s' : SortPhaseState α n σ b :=
      { s with
        mem := mem1
        B := Function.update s.B c { ptr with offset := ptr.offset + 1 } }
    have hs'_bi : ∀ d : Fin σ, bucketIndices s' d = bucketIndices s d := fun _ => rfl
    refine
      { sigma_le_iOut := hinv.sigma_le_iOut
        iOut_le_iIn := hinv.iOut_le_iIn.trans hbound_keep
        count_eq := fun d => hinv.count_eq d
        count_pos := fun d => hinv.count_pos d
        offset_lt := fun d => ?_
        active_is_last := fun d => ?_
        bucket_eq := fun d => ?_
        unread_intact := fun i' hi' hif j => hunread1 i' (by omega) hif j }
    · by_cases hdc : d = c
      · subst hdc
        simp only [s', Function.update_self]
        omega
      · simp only [s', Function.update_of_ne hdc]
        exact hinv.offset_lt d
    · by_cases hdc : d = c
      · subst hdc
        refine ⟨mLast, hmLast_lt, hmLast_U, ?_, hmLast_max⟩
        simp only [s', Function.update_self, hmLast_phys]
        rfl
      · obtain ⟨mD, hmD_lt, hmD_U, hmD_phys, hmD_max⟩ := hinv.active_is_last d
        exact ⟨mD, hmD_lt, hmD_U, by simp [s', Function.update_of_ne hdc, hmD_phys], hmD_max⟩
    · by_cases hdc : d = c
      · subst hdc
        unfold bucketElements
        rw [hs'_bi c, hprefC_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        have hpref_eq :
            (prefC.flatMap fun m =>
              readBlockPrefix s'.mem (inputSt.perm m) (bucketBlockLen inputSt.perm s' m)) =
            (prefC.flatMap fun m =>
              readBlockPrefix s.mem (inputSt.perm m) (bucketBlockLen inputSt.perm s m)) := by
          apply List.flatMap_congr
          intro m hm
          have hm_in : m ∈ bucketIndices s c := by rw [hprefC_eq]; simp [hm]
          have hm_lt : m.val < s.iOut := (hbi_props m hm_in).1
          have hm_U : s.U m = c := (hbi_props m hm_in).2
          have hm_ne_last : m ≠ mLast := hprefC_ne m hm
          have hne_old : inputSt.perm m ≠ ptr.physBlock := by
            intro heq
            exact hm_ne_last (hperm.1 (heq.trans hmLast_phys.symm))
          have hlen1 : bucketBlockLen inputSt.perm s' m = b := by
            unfold bucketBlockLen
            simp [s', hm_U, hne_old, ptr]
          have hlen2 : bucketBlockLen inputSt.perm s m = b := by
            unfold bucketBlockLen
            simp [hm_U, hne_old, ptr]
          rw [hlen1, hlen2]
          exact hmem1_other m hm_lt hm_ne_last b
        have hmLast_eq :
            readBlockPrefix s'.mem (inputSt.perm mLast) (bucketBlockLen inputSt.perm s' mLast) =
              readBlockPrefix s.mem (inputSt.perm mLast)
                (bucketBlockLen inputSt.perm s mLast) ++ [x] := by
          have hlen1 : bucketBlockLen inputSt.perm s' mLast = ptr.offset + 1 := by
            unfold bucketBlockLen
            simp [s', hmLast_U, hmLast_phys, ptr]
          have hlen2 : bucketBlockLen inputSt.perm s mLast = ptr.offset := by
            unfold bucketBlockLen
            simp [hmLast_U, hmLast_phys, ptr]
          rw [hlen1, hlen2]
          exact hmem1_self
        rw [hpref_eq, hmLast_eq, ← List.append_assoc]
        have hold :
            (prefC.flatMap fun m =>
              readBlockPrefix s.mem (inputSt.perm m) (bucketBlockLen inputSt.perm s m)) ++
              readBlockPrefix s.mem (inputSt.perm mLast)
                (bucketBlockLen inputSt.perm s mLast) =
            bucketElements inputSt.perm s c := by
          unfold bucketElements
          rw [hprefC_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hold, hinv.bucket_eq c, List.filter_append, List.filter_cons, List.filter_nil]
        simp [c]
      · unfold bucketElements
        rw [hs'_bi d]
        have hsame :
            ((bucketIndices s d).flatMap fun m =>
              readBlockPrefix s'.mem (inputSt.perm m) (bucketBlockLen inputSt.perm s' m)) =
            bucketElements inputSt.perm s d := by
          unfold bucketElements
          apply List.flatMap_congr
          intro m hm
          unfold bucketIndices at hm
          rw [List.mem_filter, decide_eq_true_eq] at hm
          have hm_lt : m.val < s.iOut := by
            rw [List.mem_iff_getElem] at hm
            rcases hm.1 with ⟨idx, hidx, hEq⟩
            simp only [List.length_take, List.length_finRange, lt_min_iff] at hidx
            have hv : m.val = idx := by rw [← hEq]; simp
            omega
          have hm_ne_last : m ≠ mLast := by
            intro hEq
            subst hEq
            exact hdc (hm.2.symm.trans hmLast_U)
          have hlen : bucketBlockLen inputSt.perm s' m = bucketBlockLen inputSt.perm s m := by
            unfold bucketBlockLen
            simp [s', hm.2, Function.update_of_ne hdc]
          rw [hlen]
          exact hmem1_other m hm_lt hm_ne_last _
        rw [hsame, hinv.bucket_eq d, List.filter_append, List.filter_cons, List.filter_nil]
        have hne : key x ≠ d := Ne.symm hdc
        simp [hne]

/-- Processing one input block `iIn` of length `l ≤ b` preserves `SortInv` and advances
`iIn` to `iIn + 1` while appending `readBlockPrefix inputSt.mem (perm iIn) l` to `processed`. -/
private theorem sortBlockElems_inv (hσ : 0 < σ) (hb : 0 < b)
    {inputSt : RadsortState α n σ b} (hperm : Function.Bijective inputSt.perm)
    (hf : inputSt.f ≤ numBlocks n σ b) (key : α → Fin σ)
    {s : SortPhaseState α n σ b} {iIn l : ℕ} {processed : List α}
    (hσIn : σ ≤ iIn) (hIn_lt : iIn < inputSt.f) (hl : l ≤ b)
    (hproc_le : processed.length ≤ (iIn - σ) * b)
    (hinv : SortInv inputSt key s iIn processed) :
    SortInv inputSt key
      (sortBlockElems inputSt.perm key (inputSt.perm ⟨iIn, by omega⟩) l s)
      (iIn + 1)
      (processed ++ readBlockPrefix inputSt.mem (inputSt.perm ⟨iIn, by omega⟩) l) := by
  have hiIn_nb : iIn < numBlocks n σ b := by omega
  have hprefix : ∀ (j : ℕ) (hj : j ≤ l),
      SortInv inputSt key
        (((List.finRange b).take j).foldl
          (fun cur idx => sortElemStep inputSt.perm key cur
            (readBlockAt cur.mem (inputSt.perm ⟨iIn, hiIn_nb⟩) idx))
          s)
        (if j < l then iIn else iIn + 1)
        (processed ++ readBlockPrefix inputSt.mem (inputSt.perm ⟨iIn, hiIn_nb⟩) j) := by
    intro j hj
    induction j with
    | zero =>
        simp only [List.take_zero, List.foldl_nil, readBlockPrefix_zero, List.append_nil]
        by_cases hl0 : 0 < l
        · simp only [hl0, ↓reduceIte]
          exact hinv
        · simp only [hl0, ↓reduceIte]
          exact
            { hinv with
              iOut_le_iIn := Nat.le_succ_of_le hinv.iOut_le_iIn
              unread_intact := fun i' hi' hif idx =>
                hinv.unread_intact i' (by omega) hif idx }
    | succ j ih =>
        have hj_lt : j < l := Nat.lt_of_succ_le hj
        have hj_b : j < b := Nat.lt_of_lt_of_le hj_lt hl
        have hih := ih (Nat.le_of_lt hj_lt)
        simp only [hj_lt, ↓reduceIte] at hih
        have htake : (List.finRange b).take (j + 1) = (List.finRange b).take j ++ [⟨j, hj_b⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hj_b])]
          simp
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set cur := ((List.finRange b).take j).foldl
          (fun cur idx => sortElemStep inputSt.perm key cur
            (readBlockAt cur.mem (inputSt.perm ⟨iIn, hiIn_nb⟩) idx)) s
        have hread :
            readBlockAt cur.mem (inputSt.perm ⟨iIn, hiIn_nb⟩) ⟨j, hj_b⟩ =
              readBlockAt inputSt.mem (inputSt.perm ⟨iIn, hiIn_nb⟩) ⟨j, hj_b⟩ :=
          hih.unread_intact ⟨iIn, hiIn_nb⟩ (by dsimp only; exact le_refl _) hIn_lt ⟨j, hj_b⟩
        rw [hread]
        rw [readBlockPrefix_succ inputSt.mem (inputSt.perm ⟨iIn, hiIn_nb⟩) ⟨j, hj_b⟩,
          ← List.append_assoc]
        set x := readBlockAt inputSt.mem (inputSt.perm ⟨iIn, hiIn_nb⟩) ⟨j, hj_b⟩
        have hcur_iOut_nb : cur.iOut ≤ numBlocks n σ b := by
          have := hih.iOut_le_iIn
          omega
        have hfull_eq :
            (cur.iOut - σ) * b + ∑ d : Fin σ, (cur.B d).offset =
              (processed ++ readBlockPrefix inputSt.mem (inputSt.perm ⟨iIn, hiIn_nb⟩) j).length :=
          full_blocks_mul_add_offsets_eq hperm hcur_iOut_nb hih
        have hlen_j :
            (processed ++ readBlockPrefix inputSt.mem (inputSt.perm ⟨iIn, hiIn_nb⟩) j).length =
              processed.length + j := by
          simp [Nat.min_eq_left (Nat.le_of_lt hj_b)]
        have hfull_bound : (cur.B (key x)).offset + 1 = b →
            (cur.iOut - (σ - 1)) * b ≤ processed.length + j + 1 := by
          intro hEq
          have hmem_sum : (cur.B (key x)).offset ≤ ∑ d : Fin σ, (cur.B d).offset :=
            Finset.single_le_sum (f := fun d => (cur.B d).offset)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ (key x))
          have hsub : cur.iOut - (σ - 1) = (cur.iOut - σ) + 1 := by
            have := hih.sigma_le_iOut
            omega
          rw [hsub, Nat.add_mul, Nat.one_mul]
          omega
        refine sortElemStep_inv hb hperm hf key hIn_lt hih x ?_ ?_
        · intro hEq
          have hfb := hfull_bound hEq
          have hj'_le : processed.length + j + 1 ≤ (iIn - σ) * b + (j + 1) := by omega
          by_cases hrem : j + 1 < l
          · simp only [hrem, ↓reduceIte]
            have hlt_iIn : cur.iOut < iIn :=
              lemma1_repaired_mid_block hσ hb hσIn hih.sigma_le_iOut hfb hj'_le (by omega)
            omega
          · simp only [hrem, ↓reduceIte]
            have hle_iIn : cur.iOut ≤ iIn :=
              lemma1_repaired_le hσ hb hσIn hih.sigma_le_iOut hfb hj'_le (by omega)
            omega
        · split_ifs <;> omega
  have hfinal := hprefix l (le_refl l)
  simpa [sortBlockElems] using hfinal

/-- Full correctness and memory-safety theorem for Algorithm 5 (`sortPhase`, `main.tex:500-529`):
given any state satisfying `DataInvariant inputSt expected`, `sortPhase` executes without
overwriting any unread input element, leaves at least `σ` blocks unallocated (**Lemma 2**),
and places every element into its bucket's output block sequence in exact stable order. -/
theorem sortPhase_spec (hσ : 0 < σ) (hb : 0 < b)
    {inputSt : RadsortState α n σ b} {expected : List α}
    (hinv : DataInvariant inputSt expected) (key : α → Fin σ) :
    SortPhasePost inputSt.perm key expected (sortPhase hσ inputSt key) := by
  obtain ⟨k, hp⟩ := hinv.exists_partial
  have houter : ∀ (m : ℕ) (hm : m ≤ inputSt.f - σ),
      let s := (((List.range (inputSt.f - σ)).map (σ + ·)).take m).foldl
        (sortBlockStep inputSt key) (sortPhaseInit hσ inputSt)
      let pref := ((List.range m).flatMap fun t =>
        if h : σ + t < numBlocks n σ b then
          readBlockPrefix inputSt.mem (inputSt.perm ⟨σ + t, h⟩) (blockLenAt inputSt (σ + t))
        else [])
      SortInv inputSt key s (σ + m) pref ∧
        PartialCursorValid inputSt k (σ + m) s.iP ∧
        pref.length ≤ m * b := by
    intro m hm
    induction m with
    | zero =>
        simp only [List.take_zero, List.foldl_nil, List.range_zero, List.flatMap_nil,
          List.length_nil, Nat.add_zero, Nat.zero_mul, le_refl, and_true]
        refine ⟨sortPhaseInit_inv hσ hb inputSt key, ?_⟩
        have hiP0 : (sortPhaseInit hσ inputSt).iP = 0 := by
          have hfold : ∀ (l : List (Fin σ)) (s : SortPhaseState α n σ b),
              (l.foldl (newBucketBlock inputSt.perm) s).iP = s.iP := by
            intro l
            induction l with
            | nil => intro s; rfl
            | cons c t ih =>
                intro s
                rw [List.foldl_cons, ih]
                unfold newBucketBlock
                split_ifs <;> rfl
          exact hfold (List.finRange σ) (sortPhaseInit0 hσ inputSt)
        rw [hiP0]
        exact hp.cursor_init
    | succ m ih =>
        have hm_lt : m < inputSt.f - σ := Nat.lt_of_succ_le hm
        obtain ⟨ihInv, ihCur, ihLen⟩ := ih (Nat.le_of_lt hm_lt)
        have htake : ((List.range (inputSt.f - σ)).map (σ + ·)).take (m + 1) =
            ((List.range (inputSt.f - σ)).map (σ + ·)).take m ++ [σ + m] := by
          rw [List.take_succ_eq_append_getElem (by simp [hm_lt])]
          simp
        dsimp only
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set s₀ := (((List.range (inputSt.f - σ)).map (σ + ·)).take m).foldl
          (sortBlockStep inputSt key) (sortPhaseInit hσ inputSt)
        set pref₀ := (List.range m).flatMap fun t =>
          if h : σ + t < numBlocks n σ b then
            readBlockPrefix inputSt.mem (inputSt.perm ⟨σ + t, h⟩) (blockLenAt inputSt (σ + t))
          else []
        have hIn_lt : σ + m < inputSt.f := by omega
        have hIn_nb : σ + m < numBlocks n σ b := Nat.lt_of_lt_of_le hIn_lt hinv.f_le_numBlocks
        obtain ⟨hres_len, hres_cur⟩ := hp.sizeOfNextBlock_step hinv.sigma_lt_f hIn_lt ihCur
        have hbl_le : blockLenAt inputSt (σ + m) ≤ b := hp.blockLenAt_le (σ + m) hIn_lt
        have hpref_next :
            ((List.range (m + 1)).flatMap fun t =>
              if h : σ + t < numBlocks n σ b then
                readBlockPrefix inputSt.mem (inputSt.perm ⟨σ + t, h⟩) (blockLenAt inputSt (σ + t))
              else []) =
            pref₀ ++ readBlockPrefix inputSt.mem (inputSt.perm ⟨σ + m, hIn_nb⟩)
              (blockLenAt inputSt (σ + m)) := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
          simp only [hIn_nb, ↓reduceDIte]
          rfl
        rw [hpref_next]
        have hs0_inv : SortInv inputSt key
            { s₀ with iP := (sizeOfNextBlock inputSt (σ + m) s₀.iP).2 } (σ + m) pref₀ :=
          { sigma_le_iOut := ihInv.sigma_le_iOut
            iOut_le_iIn := ihInv.iOut_le_iIn
            count_eq := ihInv.count_eq
            count_pos := ihInv.count_pos
            offset_lt := ihInv.offset_lt
            active_is_last := ihInv.active_is_last
            bucket_eq := ihInv.bucket_eq
            unread_intact := ihInv.unread_intact }
        have hproc_le : pref₀.length ≤ (σ + m - σ) * b := by
          simpa using ihLen
        have hblock := sortBlockElems_inv hσ hb hinv.perm_bijective hinv.f_le_numBlocks key
          (Nat.le_add_right σ m) hIn_lt hbl_le hproc_le hs0_inv
        have hiP_eq :
            (sortBlockStep inputSt key s₀ (σ + m)).iP =
              (sizeOfNextBlock inputSt (σ + m) s₀.iP).2 := by
          unfold sortBlockStep
          simp only [hIn_nb, ↓reduceDIte]
          have hfold_iP : ∀ (l : List (Fin b)) (cur : SortPhaseState α n σ b),
              (l.foldl (fun c idx => sortElemStep inputSt.perm key c
                (readBlockAt c.mem (inputSt.perm ⟨σ + m, hIn_nb⟩) idx)) cur).iP = cur.iP := by
            intro l
            induction l with
            | nil => intro cur; rfl
            | cons idx t iht =>
                intro cur
                rw [List.foldl_cons, iht]
                unfold sortElemStep newBucketBlock
                dsimp only
                split_ifs <;> rfl
          exact hfold_iP _ _
        refine ⟨?_, ?_, ?_⟩
        · unfold sortBlockStep
          simp only [hIn_nb, ↓reduceDIte, hres_len]
          have hadd : σ + (m + 1) = σ + m + 1 := by omega
          rw [hadd]
          exact hblock
        · rw [hiP_eq]
          have hadd : σ + (m + 1) = σ + m + 1 := by omega
          rw [hadd]
          exact hres_cur
        · rw [List.length_append, length_readBlockPrefix, Nat.min_eq_left hbl_le,
            Nat.add_mul, Nat.one_mul]
          omega
  have hall := houter (inputSt.f - σ) (le_refl _)
  rw [List.take_of_length_le (by simp)] at hall
  obtain ⟨hfinalInv, _, _⟩ := hall
  have hlog :
      ((List.range (inputSt.f - σ)).flatMap fun t =>
        if h : σ + t < numBlocks n σ b then
          readBlockPrefix inputSt.mem (inputSt.perm ⟨σ + t, h⟩) (blockLenAt inputSt (σ + t))
        else []) = expected := by
    rw [← hp.logicalElements_eq_flatMap hinv.sigma_lt_f, hinv.logical_eq]
  rw [hlog] at hfinalInv
  change SortInv inputSt key (sortPhase hσ inputSt key) (σ + (inputSt.f - σ)) expected at hfinalInv
  have hiOut_nb : (sortPhase hσ inputSt key).iOut ≤ numBlocks n σ b := by
    have := hfinalInv.iOut_le_iIn
    have hσf := hinv.sigma_lt_f
    have hf := hinv.f_le_numBlocks
    omega
  have hfull_eq := full_blocks_mul_add_offsets_eq hinv.perm_bijective hiOut_nb hfinalInv
  rw [hinv.expected_length] at hfull_eq
  have hfull_le : ((sortPhase hσ inputSt key).iOut - σ) * b ≤ n := by omega
  have hlemma2 := lemma2_unallocated_blocks (σ := σ) hb hfull_le
  have hσ_le := hfinalInv.sigma_le_iOut
  have hsub_add : (sortPhase hσ inputSt key).iOut - σ + σ = (sortPhase hσ inputSt key).iOut := by
    omega
  rw [hsub_add] at hlemma2
  exact
    { iOut_le := by omega
      sigma_le_iOut := hfinalInv.sigma_le_iOut
      count_eq := hfinalInv.count_eq
      count_pos := hfinalInv.count_pos
      offset_lt := hfinalInv.offset_lt
      active_is_last := hfinalInv.active_is_last
      bucket_eq := hfinalInv.bucket_eq }

/-- **Lemma 2** (`main.tex:539-551`) directly on the post-`sortPhase` state: after `sortPhase`,
at least `σ` blocks remain unallocated (`n_π - i_out ≥ σ`). -/
theorem sortPhase_unallocated_ge_sigma (hσ : 0 < σ) (hb : 0 < b)
    {inputSt : RadsortState α n σ b} {expected : List α}
    (hinv : DataInvariant inputSt expected) (key : α → Fin σ) :
    σ ≤ numBlocks n σ b - (sortPhase hσ inputSt key).iOut := by
  have hpost := sortPhase_spec hσ hb hinv key
  have := hpost.iOut_le
  omega

end SortPhaseProof

section Lemma1Counterexample

/-- Public counterexample refuting the literal strict inequality `i_out < i_in` in **Lemma 1**
(`main.tex:480-498`): for `n = 4`, `σ = 2`, `b = 4`, with all four input elements having key `0`,
the initial state after `setup` satisfies all five Data Invariants. During `sortPhase` at
`i_in = σ = 2`, after writing the first three elements (`j = 0, 1, 2`), bucket `0` holds `3`
elements (`offset = 3`) and `i_out = 2`. Writing the fourth element (`j = 3`) fills bucket `0`
(`offset + 1 = 4 = b`) and triggers `newBucketBlock(0)` while `i_out = 2 = i_in`, so strict
`i_out < i_in` is false (repaired sharp bound: `i_out ≤ i_in` at block end, `i_out < i_in`
mid-block). -/
theorem lemma1_literal_counterexample :
    ∃ (A : Fin 4 → ℕ) (initT : Fin (2 * 2 * 4) → ℕ) (key : ℕ → Fin 2),
      let st := setup A initT
      let iIn := 2
      let s0 := sortPhaseInit (by decide : 0 < 2) st
      let sBefore4th :=
        ((List.finRange 4).take 3).foldl
          (fun cur j => sortElemStep st.perm key cur
            (readBlockAt cur.mem (st.perm ⟨iIn, by decide⟩) j))
          s0
      DataInvariant st (List.ofFn A) ∧
      (sBefore4th.B 0).offset + 1 = 4 ∧
      sBefore4th.iOut = iIn ∧
      ¬ (sBefore4th.iOut < iIn) := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
  · exact setup_dataInvariant (by decide) (by decide) _ _
  · decide
  · decide
  · decide

end Lemma1Counterexample

end Papers.arxiv_2607_05302
