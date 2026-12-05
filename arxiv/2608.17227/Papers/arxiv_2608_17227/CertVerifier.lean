module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Pournader, "Completing the Boundary
   Case of the Mahmoodian-Mirzakhani Conjecture and 117 New Computational 5-Cycle Decompositions
   of Complete Tripartite Graphs", arXiv:2608.17227 (arXiv:2608.17227v1),
   https://arxiv.org/abs/2608.17227v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17227.Defs

import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.Linarith

/-!
# Independent Certificate Verifier for Tripartite 5-Cycle Decompositions

This module formalizes the independent computational certificate verifier for $5$-cycle
decompositions of complete tripartite graphs $K_{r,s,t}$, together with the edge-label matrix
consistency checker, and proves their soundness under standard Lean axioms.

Certificates are represented as balanced binary trees (`BatchTree`) whose leaves pack up to eight
five-byte cycles into a single natural number. Each cycle encodes five vertices `(p, i)` as bytes
`64 * p + i` (`p ∈ {0, 1, 2}`, `i < 64`), maps its five cross-part edges bijectively into
`0 ..< E` (`E = r * s + r * t + s * t`), and accumulates `2 ^ code` in an arbitrary-precision
natural-number bitmask using an unrolled $13$-bit power `pow2Fast`. Checking `5 * cnt = E` and
`mask + 1 = 2 ^ E` simultaneously certifies that all `E` edge occurrences are distinct and cover
every cross-part edge of $K_{r,s,t}$ by pure kernel definitional reduction (`rfl`).

## Main declarations

* `Papers.arxiv_2608_17227.BatchTree`: binary tree of packed $5$-cycle batches.
* `Papers.arxiv_2608_17227.pow2Fast`, `Papers.arxiv_2608_17227.pow2Fast_eq_two_pow`:
  unrolled $13$-bit binary power `2 ^ e` for `e < 8192` without recursive `let`-duplication.
* `Papers.arxiv_2608_17227.edgeCode`, `Papers.arxiv_2608_17227.validVert`,
  `Papers.arxiv_2608_17227.stepCycle`, `Papers.arxiv_2608_17227.evalBatch`,
  `Papers.arxiv_2608_17227.evalTree`, `Papers.arxiv_2608_17227.checkTree`: fast kernel
  evaluator for packed $5$-cycle decomposition certificates.
* `Papers.arxiv_2608_17227.isFiveCycleDecomp_of_checkTree`,
  `Papers.arxiv_2608_17227.hasFiveCycleDecomposition_of_checkTree`: soundness of `checkTree`
  producing a $5$-cycle decomposition of `completeTripartiteGraph r s t`.
* `Papers.arxiv_2608_17227.BatchTree.toCycleList`,
  `Papers.arxiv_2608_17227.checkEdgeLabelMatrices`,
  `Papers.arxiv_2608_17227.checkEdgeLabelMatrices_dims`,
  `Papers.arxiv_2608_17227.checkEdgeLabelMatrices_iff_ab`,
  `Papers.arxiv_2608_17227.checkEdgeLabelMatrices_iff_ac`,
  `Papers.arxiv_2608_17227.checkEdgeLabelMatrices_iff_bc`: boolean checker and soundness
  theorems for the three cross-part edge-label matrices $(M_{AB}, M_{AC}, M_{BC})$.

## Source correspondence

Anchored to `tripartite_5_cycle.tex` (arXiv:2608.17227v1):

* Section 5.2 (`\label{subsec:verification}`, lines 557–580) and Appendix C
  (`\label{app:verifier}`, lines 1071–1123): `BatchTree`, `pow2Fast`, `edgeCode`, `validVert`,
  `stepCycle`, `evalBatch`, `evalTree`, `checkTree`, `isFiveCycleDecomp_of_checkTree`,
  `hasFiveCycleDecomposition_of_checkTree`.
* Section 5.4 (`\label{subsec:matrix-format}`, lines 716–738) and Appendix A
  (`\label{app:k9matrix}`, lines 800–891): `BatchTree.toCycleList`, `checkEdgeLabelMatrices`,
  `checkTree_of_checkEdgeLabelMatrices`, `checkEdgeLabelMatrices_dims`,
  `checkEdgeLabelMatrices_iff_ab`, `checkEdgeLabelMatrices_iff_ac`,
  `checkEdgeLabelMatrices_iff_bc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17227

open SimpleGraph Finset

/-! ### Fast Kernel Certificate Evaluator -/

/-- Binary tree of packed $5$-cycle batches for balanced certificate evaluation.
Each `.leaf b` packs up to $8$ five-byte cycles in a base-$256$ natural number `b`
terminated by a leading sentinel byte `1`. -/
inductive BatchTree where
  /-- Leaf holding a single packed batch integer (up to $8$ cycles). -/
  | leaf : ℕ → BatchTree
  /-- Internal binary node combining two subtrees of cycle batches. -/
  | node : BatchTree → BatchTree → BatchTree

/-- Closed binary power constant `2 ^ 256` used by `pow2Fast`. -/
@[expose] def twoPow256 : ℕ :=
  0x10000000000000000000000000000000000000000000000000000000000000000

/-- Closed binary power constant `2 ^ 512` used by `pow2Fast`. -/
@[expose] def twoPow512 : ℕ := twoPow256 * twoPow256

/-- Closed binary power constant `2 ^ 1024` used by `pow2Fast`. -/
@[expose] def twoPow1024 : ℕ := twoPow512 * twoPow512

/-- Closed binary power constant `2 ^ 2048` used by `pow2Fast`. -/
@[expose] def twoPow2048 : ℕ := twoPow1024 * twoPow1024

/-- Closed binary power constant `2 ^ 4096` used by `pow2Fast`. -/
@[expose] def twoPow4096 : ℕ := twoPow2048 * twoPow2048

/-- Unrolled $13$-bit binary power computing `2 ^ e` for `e < 8192` without `let`-duplicating
recursive calls during lazy kernel reduction. -/
@[expose] def pow2Fast (e : ℕ) : ℕ :=
  let r0 := if e % 2 == 1 then 2 else 1
  let e1 := e / 2
  let r1 := if e1 % 2 == 1 then r0 * 0x4 else r0
  let e2 := e1 / 2
  let r2 := if e2 % 2 == 1 then r1 * 0x10 else r1
  let e3 := e2 / 2
  let r3 := if e3 % 2 == 1 then r2 * 0x100 else r2
  let e4 := e3 / 2
  let r4 := if e4 % 2 == 1 then r3 * 0x10000 else r3
  let e5 := e4 / 2
  let r5 := if e5 % 2 == 1 then r4 * 0x100000000 else r4
  let e6 := e5 / 2
  let r6 := if e6 % 2 == 1 then r5 * 0x10000000000000000 else r5
  let e7 := e6 / 2
  let r7 := if e7 % 2 == 1 then r6 * 0x100000000000000000000000000000000 else r6
  let e8 := e7 / 2
  let r8 := if e8 % 2 == 1 then r7 * twoPow256 else r7
  let e9 := e8 / 2
  let r9 := if e9 % 2 == 1 then r8 * twoPow512 else r8
  let e10 := e9 / 2
  let r10 := if e10 % 2 == 1 then r9 * twoPow1024 else r9
  let e11 := e10 / 2
  let r11 := if e11 % 2 == 1 then r10 * twoPow2048 else r10
  let e12 := e11 / 2
  let r12 := if e12 % 2 == 1 then r11 * twoPow4096 else r11
  r12

private lemma pow2Fast_bit_step (B r m : ℕ) :
    (if m % 2 == 1 then r * B else r) * (B * B) ^ (m / 2) = r * B ^ m := by
  have hsq : B * B = B ^ 2 := (sq B).symm
  rw [hsq, ← pow_mul]
  split_ifs with hb
  · have hm1 : m % 2 = 1 := by simpa using hb
    have hm : 2 * (m / 2) + 1 = m := by omega
    rw [mul_assoc, ← pow_succ', hm]
  · have hm0 : m % 2 = 0 := by
      simp only [beq_iff_eq] at hb
      omega
    have hm : 2 * (m / 2) = m := by omega
    rw [hm]

/-- For every exponent `e < 8192`, `pow2Fast e` equals `2 ^ e`. -/
theorem pow2Fast_eq_two_pow {e : ℕ} (he : e < 8192) : pow2Fast e = 2 ^ e := by
  dsimp only [pow2Fast]
  set r0 := if e % 2 == 1 then 2 else 1
  set e1 := e / 2
  set r1 := if e1 % 2 == 1 then r0 * 0x4 else r0
  set e2 := e1 / 2
  set r2 := if e2 % 2 == 1 then r1 * 0x10 else r1
  set e3 := e2 / 2
  set r3 := if e3 % 2 == 1 then r2 * 0x100 else r2
  set e4 := e3 / 2
  set r4 := if e4 % 2 == 1 then r3 * 0x10000 else r3
  set e5 := e4 / 2
  set r5 := if e5 % 2 == 1 then r4 * 0x100000000 else r4
  set e6 := e5 / 2
  set r6 := if e6 % 2 == 1 then r5 * 0x10000000000000000 else r5
  set e7 := e6 / 2
  set r7 := if e7 % 2 == 1 then r6 * 0x100000000000000000000000000000000 else r6
  set e8 := e7 / 2
  set r8 := if e8 % 2 == 1 then r7 * twoPow256 else r7
  set e9 := e8 / 2
  set r9 := if e9 % 2 == 1 then r8 * twoPow512 else r8
  set e10 := e9 / 2
  set r10 := if e10 % 2 == 1 then r9 * twoPow1024 else r9
  set e11 := e10 / 2
  set r11 := if e11 % 2 == 1 then r10 * twoPow2048 else r10
  set e12 := e11 / 2
  set r12 := if e12 % 2 == 1 then r11 * twoPow4096 else r11
  have he13 : e12 / 2 = 0 := by omega
  have hr0 : r0 = if e % 2 == 1 then 1 * 2 else 1 := by simp [r0]
  calc
    r12 = r12 * (twoPow4096 * twoPow4096) ^ (e12 / 2) := by rw [he13, pow_zero, mul_one]
    _ = r11 * twoPow4096 ^ e12 := pow2Fast_bit_step twoPow4096 r11 e12
    _ = r10 * twoPow2048 ^ e11 := pow2Fast_bit_step twoPow2048 r10 e11
    _ = r9 * twoPow1024 ^ e10 := pow2Fast_bit_step twoPow1024 r9 e10
    _ = r8 * twoPow512 ^ e9 := pow2Fast_bit_step twoPow512 r8 e9
    _ = r7 * twoPow256 ^ e8 := pow2Fast_bit_step twoPow256 r7 e8
    _ = r6 * 0x100000000000000000000000000000000 ^ e7 := pow2Fast_bit_step _ r6 e7
    _ = r5 * 0x10000000000000000 ^ e6 := pow2Fast_bit_step _ r5 e6
    _ = r4 * 0x100000000 ^ e5 := pow2Fast_bit_step _ r4 e5
    _ = r3 * 0x10000 ^ e4 := pow2Fast_bit_step _ r3 e4
    _ = r2 * 0x100 ^ e3 := pow2Fast_bit_step _ r2 e3
    _ = r1 * 0x10 ^ e2 := pow2Fast_bit_step _ r1 e2
    _ = r0 * 0x4 ^ e1 := pow2Fast_bit_step _ r0 e1
    _ = (if e % 2 == 1 then 1 * 2 else 1) * (2 * 2) ^ e1 := by rw [hr0]
    _ = 1 * 2 ^ e := pow2Fast_bit_step 2 1 e
    _ = 2 ^ e := one_mul (2 ^ e)

/-- Maps an unordered cross-part vertex pair `((p1, i1), (p2, i2))` of $K_{r,s,t}$ into the
contiguous edge-index range `0 ..< r * s + r * t + s * t`. -/
@[expose] def edgeCode (r s t p1 i1 p2 i2 : ℕ) : ℕ :=
  if p1 == 0 && p2 == 1 then i1 * s + i2
  else if p1 == 1 && p2 == 0 then i2 * s + i1
  else if p1 == 0 && p2 == 2 then r * s + i1 * t + i2
  else if p1 == 2 && p2 == 0 then r * s + i2 * t + i1
  else if p1 == 1 && p2 == 2 then r * s + r * t + i1 * t + i2
  else r * s + r * t + i2 * t + i1

/-- Checks whether a packed byte `b = 64 * p + i` encodes a valid vertex `(p, i)` of $K_{r,s,t}$,
with part `p ∈ {0, 1, 2}` and index `i` strictly below the corresponding part size. -/
@[expose] def validVert (r s t b : ℕ) : Bool :=
  let p := b / 64
  let i := b % 64
  (p == 0 && i < r) || (p == 1 && i < s) || (p == 2 && i < t)

/-- Pops and validates one $5$-byte cycle from the low $40$ bits of `c`, returning the remaining
packed integer `rest = c / 256 ^ 5` together with the $5$-edge `pow2Fast` bitmask sum. -/
@[expose] def stepCycle (r s t c : ℕ) : Option (ℕ × ℕ) :=
  let b0 := c % 256; let c1 := c / 256
  let b1 := c1 % 256; let c2 := c1 / 256
  let b2 := c2 % 256; let c3 := c2 / 256
  let b3 := c3 % 256; let c4 := c3 / 256
  let b4 := c4 % 256; let rest := c4 / 256
  let p0 := b0 / 64; let p1 := b1 / 64; let p2 := b2 / 64; let p3 := b3 / 64; let p4 := b4 / 64
  if !(validVert r s t b0 && validVert r s t b1 && validVert r s t b2 &&
       validVert r s t b3 && validVert r s t b4) then none
  else if p0 == p1 || p1 == p2 || p2 == p3 || p3 == p4 || p4 == p0 then none
  else if b0 == b2 || b0 == b3 || b1 == b3 || b1 == b4 || b2 == b4 then none
  else
    let e0 := edgeCode r s t p0 (b0 % 64) p1 (b1 % 64)
    let e1 := edgeCode r s t p1 (b1 % 64) p2 (b2 % 64)
    let e2 := edgeCode r s t p2 (b2 % 64) p3 (b3 % 64)
    let e3 := edgeCode r s t p3 (b3 % 64) p4 (b4 % 64)
    let e4 := edgeCode r s t p4 (b4 % 64) p0 (b0 % 64)
    some (rest, (pow2Fast e0 + pow2Fast e1) + (pow2Fast e2 + (pow2Fast e3 + pow2Fast e4)))

/-- Evaluates a single packed batch `b` using up to `fuel` cycles, requiring termination at the
sentinel value `b = 1` and returning `(cycleCount, maskSum)`. -/
@[expose] def evalBatch (r s t : ℕ) : ℕ → ℕ → Option (ℕ × ℕ)
  | 0, b => if b == 1 then some (0, 0) else none
  | fuel + 1, b =>
    if b == 1 then some (0, 0)
    else if b == 0 then none
    else match stepCycle r s t b with
      | some (b', m0) =>
        match evalBatch r s t fuel b' with
        | some (cnt, m1) => some (cnt + 1, m0 + m1)
        | none => none
      | none => none

/-- Evaluates a `BatchTree` of packed cycle batches by balanced binary aggregation of cycle counts
and bitmask sums. -/
@[expose] def evalTree (r s t : ℕ) : BatchTree → Option (ℕ × ℕ)
  | .leaf b => evalBatch r s t 8 b
  | .node l r_tr =>
    match evalTree r s t l, evalTree r s t r_tr with
    | some (c1, m1), some (c2, m2) => some (c1 + c2, m1 + m2)
    | _, _ => none

/-- Independent boolean certificate checker for a $5$-cycle decomposition of $K_{r,s,t}$ with
fewer than $8192$ edges: verifies every packed cycle and checks `5 * cnt = E` together with
`mask + 1 = 2 ^ E` (`E = r * s + r * t + s * t`). -/
@[expose] def checkTree (r s t : ℕ) (tr : BatchTree) : Bool :=
  let E := r * s + r * t + s * t
  (E < 8192) &&
    match evalTree r s t tr with
    | some (cnt, mask) => (5 * cnt == E) && (mask + 1 == pow2Fast E)
    | none => false

/-! ### Step A: Binary Power Sum Characterization -/

private lemma geom_sum_two_pow (E : ℕ) : (∑ x ∈ Finset.range E, 2 ^ x) + 1 = 2 ^ E := by
  induction E with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma finset_eq_range_of_sum_two_pow {S : Finset ℕ} {E : ℕ}
    (hsum : (∑ x ∈ S, 2 ^ x) + 1 = 2 ^ E) : S = Finset.range E := by
  have hsub : S ⊆ Finset.range E := by
    intro x hx
    rw [Finset.mem_range]
    have hle : 2 ^ x ≤ ∑ y ∈ S, 2 ^ y := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx
    have hlt : 2 ^ x < 2 ^ E := by omega
    by_contra hge
    have hpow : 2 ^ E ≤ 2 ^ x := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have hdiff_sum : (∑ x ∈ Finset.range E \ S, 2 ^ x) + ∑ x ∈ S, 2 ^ x =
      ∑ x ∈ Finset.range E, 2 ^ x := Finset.sum_sdiff hsub
  have hrange := geom_sum_two_pow E
  have hzero : ∑ x ∈ Finset.range E \ S, 2 ^ x = 0 := by omega
  have hempty : Finset.range E \ S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hx0 : (2 : ℕ) ^ x = 0 := (Finset.sum_eq_zero_iff.mp hzero) x hx
    exact (Nat.pos_of_ne_zero (by positivity)).ne' hx0
  ext x
  refine ⟨fun hx ↦ hsub hx, fun hx ↦ ?_⟩
  by_contra hnx
  have hmem : x ∈ Finset.range E \ S := Finset.mem_sdiff.mpr ⟨hx, hnx⟩
  rw [hempty] at hmem
  exact Finset.notMem_empty x hmem

private lemma multiset_exists_finset_sum_two_pow (M : Multiset ℕ) :
    ∃ S : Finset ℕ, (∑ x ∈ S, 2 ^ x) = (M.map (2 ^ ·)).sum ∧
      #S ≤ M.card ∧ (#S = M.card → M.Nodup) := by
  suffices ∀ n : ℕ, ∀ M : Multiset ℕ, M.card = n →
      ∃ S : Finset ℕ, (∑ x ∈ S, 2 ^ x) = (M.map (2 ^ ·)).sum ∧
        #S ≤ M.card ∧ (#S = M.card → M.Nodup) by
    exact this M.card M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hcard
    by_cases hnd : M.Nodup
    · refine ⟨⟨M, hnd⟩, rfl, le_rfl, fun _ ↦ hnd⟩
    · rw [Multiset.nodup_iff_count_le_one, not_forall] at hnd
      rcases hnd with ⟨a, ha⟩
      have ha1 : 0 < M.count a := by omega
      obtain ⟨M₁, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp ha1)
      rw [Multiset.count_cons_self] at ha
      have ha2 : 0 < M₁.count a := by omega
      obtain ⟨M₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp ha2)
      let M' : Multiset ℕ := (a + 1) ::ₘ M₂
      have hcard' : M'.card < n := by
        simp only [M', Multiset.card_cons] at hcard ⊢
        omega
      obtain ⟨S, hS_sum, hS_le, _⟩ := ih M'.card hcard' M' rfl
      refine ⟨S, ?_, ?_, ?_⟩
      · rw [hS_sum]
        simp only [M', Multiset.map_cons, Multiset.sum_cons, pow_succ]
        omega
      · simp only [M', Multiset.card_cons] at hS_le ⊢
        omega
      · intro heq
        simp only [M', Multiset.card_cons] at hS_le heq
        omega

private lemma list_nodup_and_mem_of_sum_two_pow {L : List ℕ} {E : ℕ}
    (hlen : L.length = E) (hsum : (L.map (2 ^ ·)).sum + 1 = 2 ^ E) :
    L.Nodup ∧ ∀ x < E, x ∈ L := by
  obtain ⟨S, hS_sum, hS_le, hS_nd⟩ := multiset_exists_finset_sum_two_pow (L : Multiset ℕ)
  have hS_eq : S = Finset.range E :=
    finset_eq_range_of_sum_two_pow (by simpa [hS_sum] using hsum)
  have hcardS : #S = E := by rw [hS_eq, Finset.card_range]
  have hndM : (L : Multiset ℕ).Nodup := hS_nd (by simpa [hlen] using hcardS)
  have hnd : L.Nodup := Multiset.coe_nodup.mp hndM
  let SL : Finset ℕ := ⟨(L : Multiset ℕ), hndM⟩
  have hSL_eq : SL = Finset.range E :=
    finset_eq_range_of_sum_two_pow (by simpa [SL] using hsum)
  refine ⟨hnd, fun x hx ↦ ?_⟩
  have hx_mem : x ∈ SL := by rw [hSL_eq, Finset.mem_range]; exact hx
  simpa [SL] using hx_mem

/-! ### Step B: Cycle Extraction and Edge-Code Bijection -/

/-- Coordinates `((p0, i0), (p1, i1), (p2, i2), (p3, i3), (p4, i4))` of a decoded $5$-cycle, where
`(pk, ik)` denotes vertex `ik` in partite set `pk ∈ {0, 1, 2}`. -/
abbrev CycleCoords : Type :=
  (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

/-- Decodes up to `fuel` packed $5$-byte cycles from a batch integer `b` into `CycleCoords`. -/
@[expose] def batchToCycleList : ℕ → ℕ → List CycleCoords
  | 0, _ => []
  | fuel + 1, b =>
    if b == 1 || b == 0 then []
    else
      let b0 := b % 256; let c1 := b / 256
      let b1 := c1 % 256; let c2 := c1 / 256
      let b2 := c2 % 256; let c3 := c2 / 256
      let b3 := c3 % 256; let c4 := c3 / 256
      let b4 := c4 % 256; let rest := c4 / 256
      ((b0 / 64, b0 % 64), (b1 / 64, b1 % 64), (b2 / 64, b2 % 64),
        (b3 / 64, b3 % 64), (b4 / 64, b4 % 64)) :: batchToCycleList fuel rest

/-- Extracts the ordered list of decoded $5$-cycles from a `BatchTree`. -/
@[expose] def BatchTree.toCycleList : BatchTree → List CycleCoords
  | .leaf b => batchToCycleList 8 b
  | .node l r_tr => l.toCycleList ++ r_tr.toCycleList

private def cycleEdgeCodes (r s t : ℕ) (c : CycleCoords) : List ℕ :=
  let (v0, v1, v2, v3, v4) := c
  [edgeCode r s t v0.1 v0.2 v1.1 v1.2,
   edgeCode r s t v1.1 v1.2 v2.1 v2.2,
   edgeCode r s t v2.1 v2.2 v3.1 v3.2,
   edgeCode r s t v3.1 v3.2 v4.1 v4.2,
   edgeCode r s t v4.1 v4.2 v0.1 v0.2]

private def ValidVertCoords (r s t : ℕ) (v : ℕ × ℕ) : Prop :=
  (v.1 = 0 ∧ v.2 < r) ∨ (v.1 = 1 ∧ v.2 < s) ∨ (v.1 = 2 ∧ v.2 < t)

private def ValidCycleCoords (r s t : ℕ) (c : CycleCoords) : Prop :=
  let (v0, v1, v2, v3, v4) := c
  ValidVertCoords r s t v0 ∧ ValidVertCoords r s t v1 ∧ ValidVertCoords r s t v2 ∧
    ValidVertCoords r s t v3 ∧ ValidVertCoords r s t v4 ∧
    v0.1 ≠ v1.1 ∧ v1.1 ≠ v2.1 ∧ v2.1 ≠ v3.1 ∧ v3.1 ≠ v4.1 ∧ v4.1 ≠ v0.1 ∧
    v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v4

private def coordsToVert {r s t : ℕ} (v : ℕ × ℕ) (hv : ValidVertCoords r s t v) :
    Σ k : Fin 3, TripartitePart r s t k :=
  if h0 : v.1 = 0 then
    ⟨0, ⟨v.2, by dsimp; rcases hv with ⟨_, hi⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩⟩
  else if h1 : v.1 = 1 then
    ⟨1, ⟨v.2, by dsimp; rcases hv with ⟨h, _⟩ | ⟨_, hi⟩ | ⟨h, _⟩ <;> omega⟩⟩
  else
    ⟨2, ⟨v.2, by dsimp; rcases hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hi⟩ <;> omega⟩⟩

private def vertCoords {r s t : ℕ} (x : Σ k : Fin 3, TripartitePart r s t k) : ℕ × ℕ :=
  (x.1.val, x.2.val)

private lemma vertCoords_coordsToVert {r s t : ℕ} (v : ℕ × ℕ) (hv : ValidVertCoords r s t v) :
    vertCoords (coordsToVert v hv) = v := by
  dsimp only [coordsToVert]
  split_ifs with h0 h1
  · exact Prod.ext h0.symm rfl
  · exact Prod.ext h1.symm rfl
  · have h2 : v.1 = 2 := by rcases hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    exact Prod.ext h2.symm rfl

private lemma vertCoords_valid {r s t : ℕ} (x : Σ k : Fin 3, TripartitePart r s t k) :
    ValidVertCoords r s t (vertCoords x) := by
  rcases x with ⟨⟨_ | _ | _ | _, hk⟩, ⟨i, hi⟩⟩
  · exact Or.inl ⟨rfl, hi⟩
  · exact Or.inr (Or.inl ⟨rfl, hi⟩)
  · exact Or.inr (Or.inr ⟨rfl, hi⟩)
  · omega

private lemma vertCoords_inj {r s t : ℕ} {x y : Σ k : Fin 3, TripartitePart r s t k}
    (h : vertCoords x = vertCoords y) : x = y := by
  rcases x with ⟨kx, ix⟩
  rcases y with ⟨ky, iy⟩
  have hk : kx = ky := Fin.ext (congrArg Prod.fst h)
  subst hk
  exact congrArg (Sigma.mk kx) (Fin.ext (congrArg Prod.snd h))

private lemma edgeCode_01 (r s t i j : ℕ) : edgeCode r s t 0 i 1 j = i * s + j := rfl

private lemma edgeCode_10 (r s t i j : ℕ) : edgeCode r s t 1 i 0 j = j * s + i := rfl

private lemma edgeCode_02 (r s t i j : ℕ) : edgeCode r s t 0 i 2 j = r * s + i * t + j := rfl

private lemma edgeCode_20 (r s t i j : ℕ) : edgeCode r s t 2 i 0 j = r * s + j * t + i := rfl

private lemma edgeCode_12 (r s t i j : ℕ) :
    edgeCode r s t 1 i 2 j = r * s + r * t + i * t + j := rfl

private lemma edgeCode_21 (r s t i j : ℕ) :
    edgeCode r s t 2 i 1 j = r * s + r * t + j * t + i := rfl

private lemma edgeCode_symm {r s t : ℕ} {u w : ℕ × ℕ}
    (hu : ValidVertCoords r s t u) (hw : ValidVertCoords r s t w) (hne : u.1 ≠ w.1) :
    edgeCode r s t u.1 u.2 w.1 w.2 = edgeCode r s t w.1 w.2 u.1 u.2 := by
  rcases hu with ⟨hu0, _⟩ | ⟨hu1, _⟩ | ⟨hu2, _⟩ <;>
    rcases hw with ⟨hw0, _⟩ | ⟨hw1, _⟩ | ⟨hw2, _⟩
  · omega
  · rw [hu0, hw1, edgeCode_01, edgeCode_10]
  · rw [hu0, hw2, edgeCode_02, edgeCode_20]
  · rw [hu1, hw0, edgeCode_10, edgeCode_01]
  · omega
  · rw [hu1, hw2, edgeCode_12, edgeCode_21]
  · rw [hu2, hw0, edgeCode_20, edgeCode_02]
  · rw [hu2, hw1, edgeCode_21, edgeCode_12]
  · omega

private lemma edgeCode_lt {r s t : ℕ} {u w : ℕ × ℕ}
    (hu : ValidVertCoords r s t u) (hw : ValidVertCoords r s t w) (hne : u.1 ≠ w.1) :
    edgeCode r s t u.1 u.2 w.1 w.2 < r * s + r * t + s * t := by
  rcases hu with ⟨hu0, hui⟩ | ⟨hu1, hui⟩ | ⟨hu2, hui⟩ <;>
    rcases hw with ⟨hw0, hwi⟩ | ⟨hw1, hwi⟩ | ⟨hw2, hwi⟩
  · omega
  · rw [hu0, hw1, edgeCode_01]
    have : (u.2 + 1) * s ≤ r * s := Nat.mul_le_mul_right s hui
    nlinarith
  · rw [hu0, hw2, edgeCode_02]
    have : (u.2 + 1) * t ≤ r * t := Nat.mul_le_mul_right t hui
    nlinarith
  · rw [hu1, hw0, edgeCode_10]
    have : (w.2 + 1) * s ≤ r * s := Nat.mul_le_mul_right s hwi
    nlinarith
  · omega
  · rw [hu1, hw2, edgeCode_12]
    have : (u.2 + 1) * t ≤ s * t := Nat.mul_le_mul_right t hui
    nlinarith
  · rw [hu2, hw0, edgeCode_20]
    have : (w.2 + 1) * t ≤ r * t := Nat.mul_le_mul_right t hwi
    nlinarith
  · rw [hu2, hw1, edgeCode_21]
    have : (w.2 + 1) * t ≤ s * t := Nat.mul_le_mul_right t hwi
    nlinarith
  · omega

private lemma mul_add_inj {a1 b1 a2 b2 m : ℕ} (hb1 : b1 < m) (hb2 : b2 < m)
    (h : a1 * m + b1 = a2 * m + b2) : a1 = a2 ∧ b1 = b2 := by
  have ha : a1 = a2 := by
    rcases lt_trichotomy a1 a2 with hlt | heq | hgt
    · have : (a1 + 1) * m ≤ a2 * m := Nat.mul_le_mul_right m hlt
      nlinarith
    · exact heq
    · have : (a2 + 1) * m ≤ a1 * m := Nat.mul_le_mul_right m hgt
      nlinarith
  subst ha
  exact ⟨rfl, by omega⟩

private lemma edgeCode_inj_ordered {r s t : ℕ} {u1 u2 w1 w2 : ℕ × ℕ}
    (hu1 : ValidVertCoords r s t u1) (hu2 : ValidVertCoords r s t u2) (hult : u1.1 < u2.1)
    (hw1 : ValidVertCoords r s t w1) (hw2 : ValidVertCoords r s t w2) (hwlt : w1.1 < w2.1)
    (heq : edgeCode r s t u1.1 u1.2 u2.1 u2.2 = edgeCode r s t w1.1 w1.2 w2.1 w2.2) :
    u1 = w1 ∧ u2 = w2 := by
  have hu_cases : (u1.1 = 0 ∧ u1.2 < r ∧ u2.1 = 1 ∧ u2.2 < s) ∨
      (u1.1 = 0 ∧ u1.2 < r ∧ u2.1 = 2 ∧ u2.2 < t) ∨
      (u1.1 = 1 ∧ u1.2 < s ∧ u2.1 = 2 ∧ u2.2 < t) := by
    rcases hu1 with ⟨h1, hi1⟩ | ⟨h1, hi1⟩ | ⟨h1, hi1⟩ <;>
      rcases hu2 with ⟨h2, hi2⟩ | ⟨h2, hi2⟩ | ⟨h2, hi2⟩ <;> omega
  have hw_cases : (w1.1 = 0 ∧ w1.2 < r ∧ w2.1 = 1 ∧ w2.2 < s) ∨
      (w1.1 = 0 ∧ w1.2 < r ∧ w2.1 = 2 ∧ w2.2 < t) ∨
      (w1.1 = 1 ∧ w1.2 < s ∧ w2.1 = 2 ∧ w2.2 < t) := by
    rcases hw1 with ⟨h1, hi1⟩ | ⟨h1, hi1⟩ | ⟨h1, hi1⟩ <;>
      rcases hw2 with ⟨h2, hi2⟩ | ⟨h2, hi2⟩ | ⟨h2, hi2⟩ <;> omega
  rcases hu_cases with ⟨hu1p, hu1i, hu2p, hu2i⟩ | ⟨hu1p, hu1i, hu2p, hu2i⟩ |
      ⟨hu1p, hu1i, hu2p, hu2i⟩ <;>
    rcases hw_cases with ⟨hw1p, hw1i, hw2p, hw2i⟩ | ⟨hw1p, hw1i, hw2p, hw2i⟩ |
      ⟨hw1p, hw1i, hw2p, hw2i⟩ <;>
    simp only [hu1p, hu2p, hw1p, hw2p, edgeCode_01, edgeCode_02, edgeCode_12] at heq
  · obtain ⟨h1, h2⟩ := mul_add_inj hu2i hw2i heq
    exact ⟨Prod.ext (hu1p.trans hw1p.symm) h1, Prod.ext (hu2p.trans hw2p.symm) h2⟩
  · have : (u1.2 + 1) * s ≤ r * s := Nat.mul_le_mul_right s hu1i
    nlinarith
  · have : (u1.2 + 1) * s ≤ r * s := Nat.mul_le_mul_right s hu1i
    nlinarith
  · have : (w1.2 + 1) * s ≤ r * s := Nat.mul_le_mul_right s hw1i
    nlinarith
  · obtain ⟨h1, h2⟩ := mul_add_inj hu2i hw2i (by omega : u1.2 * t + u2.2 = w1.2 * t + w2.2)
    exact ⟨Prod.ext (hu1p.trans hw1p.symm) h1, Prod.ext (hu2p.trans hw2p.symm) h2⟩
  · have : (u1.2 + 1) * t ≤ r * t := Nat.mul_le_mul_right t hu1i
    nlinarith
  · have : (w1.2 + 1) * s ≤ r * s := Nat.mul_le_mul_right s hw1i
    nlinarith
  · have : (w1.2 + 1) * t ≤ r * t := Nat.mul_le_mul_right t hw1i
    nlinarith
  · obtain ⟨h1, h2⟩ := mul_add_inj hu2i hw2i (by omega : u1.2 * t + u2.2 = w1.2 * t + w2.2)
    exact ⟨Prod.ext (hu1p.trans hw1p.symm) h1, Prod.ext (hu2p.trans hw2p.symm) h2⟩

private lemma edgeCode_inj {r s t : ℕ} {u1 u2 w1 w2 : ℕ × ℕ}
    (hu1 : ValidVertCoords r s t u1) (hu2 : ValidVertCoords r s t u2) (hune : u1.1 ≠ u2.1)
    (hw1 : ValidVertCoords r s t w1) (hw2 : ValidVertCoords r s t w2) (hwne : w1.1 ≠ w2.1)
    (heq : edgeCode r s t u1.1 u1.2 u2.1 u2.2 = edgeCode r s t w1.1 w1.2 w2.1 w2.2) :
    (u1 = w1 ∧ u2 = w2) ∨ (u1 = w2 ∧ u2 = w1) := by
  rcases Nat.lt_or_gt_of_ne hune with hult | hugt <;>
    rcases Nat.lt_or_gt_of_ne hwne with hwlt | hwgt
  · exact Or.inl (edgeCode_inj_ordered hu1 hu2 hult hw1 hw2 hwlt heq)
  · rw [edgeCode_symm hw1 hw2 hwne] at heq
    exact Or.inr (edgeCode_inj_ordered hu1 hu2 hult hw2 hw1 hwgt heq)
  · rw [edgeCode_symm hu1 hu2 hune] at heq
    obtain ⟨h1, h2⟩ := edgeCode_inj_ordered hu2 hu1 hugt hw1 hw2 hwlt heq
    exact Or.inr ⟨h2, h1⟩
  · rw [edgeCode_symm hu1 hu2 hune, edgeCode_symm hw1 hw2 hwne] at heq
    obtain ⟨h1, h2⟩ := edgeCode_inj_ordered hu2 hu1 hugt hw2 hw1 hwgt heq
    exact Or.inl ⟨h2, h1⟩

private lemma ite_none_eq_some_iff {α : Type*} {cond : Bool} {x : Option α} {y : α} :
    (if cond then none else x) = some y ↔ cond = false ∧ x = some y := by
  cases cond <;> simp

private lemma validVert_iff {r s t b : ℕ} :
    validVert r s t b = true ↔ ValidVertCoords r s t (b / 64, b % 64) := by
  simp only [validVert, ValidVertCoords, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, or_assoc]

private lemma byte_coords_ne_of_ne {a b : ℕ} (hab : a ≠ b) :
    (a / 64, a % 64) ≠ (b / 64, b % 64) := by
  intro heq
  have h1 : a / 64 = b / 64 := congrArg Prod.fst heq
  have h2 : a % 64 = b % 64 := congrArg Prod.snd heq
  have ha := Nat.div_add_mod a 64
  have hb := Nat.div_add_mod b 64
  omega

private lemma stepCycle_sound {r s t c rest m0 : ℕ}
    (hE : r * s + r * t + s * t < 8192)
    (hstep : stepCycle r s t c = some (rest, m0)) :
    let b0 := c % 256; let c1 := c / 256
    let b1 := c1 % 256; let c2 := c1 / 256
    let b2 := c2 % 256; let c3 := c2 / 256
    let b3 := c3 % 256; let c4 := c3 / 256
    let b4 := c4 % 256
    let cyc : CycleCoords :=
      ((b0 / 64, b0 % 64), (b1 / 64, b1 % 64), (b2 / 64, b2 % 64),
        (b3 / 64, b3 % 64), (b4 / 64, b4 % 64))
    c4 / 256 = rest ∧ ValidCycleCoords r s t cyc ∧
      ((cycleEdgeCodes r s t cyc).map (2 ^ ·)).sum = m0 := by
  dsimp only [stepCycle] at hstep
  rw [ite_none_eq_some_iff] at hstep
  rcases hstep with ⟨hvv, hstep⟩
  rw [ite_none_eq_some_iff] at hstep
  rcases hstep with ⟨hpp, hstep⟩
  rw [ite_none_eq_some_iff] at hstep
  rcases hstep with ⟨hbb, hstep⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hstep
  rcases hstep with ⟨hrest, hm0⟩
  simp only [Bool.not_eq_false', Bool.and_eq_true, validVert_iff] at hvv
  rcases hvv with ⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩, hv4⟩
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hpp hbb
  rcases hpp with ⟨⟨⟨⟨hp01, hp12⟩, hp23⟩, hp34⟩, hp40⟩
  rcases hbb with ⟨⟨⟨⟨hb02, hb03⟩, hb13⟩, hb14⟩, hb24⟩
  refine ⟨hrest, ⟨hv0, hv1, hv2, hv3, hv4, hp01, hp12, hp23, hp34, hp40,
    byte_coords_ne_of_ne hb02, byte_coords_ne_of_ne hb03, byte_coords_ne_of_ne hb13,
    byte_coords_ne_of_ne hb14, byte_coords_ne_of_ne hb24⟩, ?_⟩
  have he0 := pow2Fast_eq_two_pow (lt_trans (edgeCode_lt hv0 hv1 hp01) hE)
  have he1 := pow2Fast_eq_two_pow (lt_trans (edgeCode_lt hv1 hv2 hp12) hE)
  have he2 := pow2Fast_eq_two_pow (lt_trans (edgeCode_lt hv2 hv3 hp23) hE)
  have he3 := pow2Fast_eq_two_pow (lt_trans (edgeCode_lt hv3 hv4 hp34) hE)
  have he4 := pow2Fast_eq_two_pow (lt_trans (edgeCode_lt hv4 hv0 hp40) hE)
  dsimp only at he0 he1 he2 he3 he4
  rw [he0, he1, he2, he3, he4] at hm0
  simp only [cycleEdgeCodes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

private lemma evalBatch_sound {r s t fuel b cnt mask : ℕ}
    (hE : r * s + r * t + s * t < 8192)
    (heval : evalBatch r s t fuel b = some (cnt, mask)) :
    (batchToCycleList fuel b).length = cnt ∧
      (∀ cyc ∈ batchToCycleList fuel b, ValidCycleCoords r s t cyc) ∧
      (((batchToCycleList fuel b).flatMap (cycleEdgeCodes r s t)).map (2 ^ ·)).sum = mask := by
  induction fuel generalizing b cnt mask with
  | zero =>
    dsimp only [evalBatch, batchToCycleList] at heval ⊢
    split_ifs at heval with hb
    simp only [Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    simp
  | succ fuel ih =>
    dsimp only [evalBatch] at heval
    cases hb1 : b == 1
    · cases hb0 : b == 0
      · simp only [hb1, hb0, Bool.false_eq_true, ↓reduceIte] at heval
        cases hstep : stepCycle r s t b with
        | none =>
          rw [hstep] at heval
          cases heval
        | some rm =>
          rcases rm with ⟨b', m0⟩
          rw [hstep] at heval
          dsimp only at heval
          cases hrec : evalBatch r s t fuel b' with
          | none =>
            rw [hrec] at heval
            cases heval
          | some cm =>
            rcases cm with ⟨cnt', m1⟩
            rw [hrec] at heval
            dsimp only at heval
            simp only [Option.some.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl⟩
            obtain ⟨hrest, hvc, hm0⟩ := stepCycle_sound hE hstep
            subst hrest
            obtain ⟨hlen, hval, hsum⟩ := ih hrec
            have hbor : (b == 1 || b == 0) = false := by simp [hb1, hb0]
            simp only [batchToCycleList, hbor, Bool.false_eq_true, ↓reduceIte, List.length_cons,
              List.mem_cons, List.flatMap_cons, List.map_append, List.sum_append]
            refine ⟨by omega, ?_, by omega⟩
            rintro cyc (rfl | hmem)
            · exact hvc
            · exact hval cyc hmem
      · simp only [hb1, hb0, Bool.false_eq_true, ↓reduceIte] at heval
        cases heval
    · simp only [hb1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      simp [batchToCycleList, hb1]

private lemma evalTree_sound {r s t : ℕ} {tr : BatchTree} {cnt mask : ℕ}
    (hE : r * s + r * t + s * t < 8192)
    (heval : evalTree r s t tr = some (cnt, mask)) :
    tr.toCycleList.length = cnt ∧
      (∀ cyc ∈ tr.toCycleList, ValidCycleCoords r s t cyc) ∧
      (((tr.toCycleList.flatMap (cycleEdgeCodes r s t))).map (2 ^ ·)).sum = mask := by
  induction tr generalizing cnt mask with
  | leaf b =>
    exact evalBatch_sound hE heval
  | node l r_tr ihl ihr =>
    dsimp only [evalTree] at heval
    cases hl : evalTree r s t l with
    | none =>
      rw [hl] at heval
      cases heval
    | some cl =>
      rcases cl with ⟨c1, m1⟩
      rw [hl] at heval
      cases hr : evalTree r s t r_tr with
      | none =>
        rw [hr] at heval
        cases heval
      | some cr =>
        rcases cr with ⟨c2, m2⟩
        rw [hr] at heval
        simp only [Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl⟩
        obtain ⟨hl_len, hl_val, hl_sum⟩ := ihl hl
        obtain ⟨hr_len, hr_val, hr_sum⟩ := ihr hr
        simp only [BatchTree.toCycleList, List.length_append, List.mem_append,
          List.flatMap_append, List.map_append, List.sum_append]
        refine ⟨by omega, ?_, by omega⟩
        rintro cyc (hml | hmr)
        · exact hl_val cyc hml
        · exact hr_val cyc hmr

/-! ### Step C: Constructing the 5-Cycle Decomposition -/

private def cycleCoordsBase {r s t : ℕ} (c : CycleCoords) (hc : ValidCycleCoords r s t c) :
    Σ k : Fin 3, TripartitePart r s t k :=
  coordsToVert c.1 hc.1

private lemma adj_coordsToVert {r s t : ℕ} {u w : ℕ × ℕ}
    (hu : ValidVertCoords r s t u) (hw : ValidVertCoords r s t w) (hne : u.1 ≠ w.1) :
    (completeTripartiteGraph r s t).Adj (coordsToVert u hu) (coordsToVert w hw) := by
  rw [completeTripartiteGraph_adj]
  intro heq
  have hu_fst : (coordsToVert u hu).1.val = u.1 :=
    congrArg Prod.fst (vertCoords_coordsToVert u hu)
  have hw_fst : (coordsToVert w hw).1.val = w.1 :=
    congrArg Prod.fst (vertCoords_coordsToVert w hw)
  exact hne (hu_fst.symm.trans ((congrArg Fin.val heq).trans hw_fst))

private lemma ne_coordsToVert {r s t : ℕ} {u w : ℕ × ℕ}
    (hu : ValidVertCoords r s t u) (hw : ValidVertCoords r s t w) (hne : u ≠ w) :
    coordsToVert u hu ≠ coordsToVert w hw := by
  intro heq
  apply hne
  rw [← vertCoords_coordsToVert u hu, ← vertCoords_coordsToVert w hw, heq]

private def cycleCoordsWalk {r s t : ℕ} (c : CycleCoords) (hc : ValidCycleCoords r s t c) :
    (completeTripartiteGraph r s t).Walk (cycleCoordsBase c hc) (cycleCoordsBase c hc) :=
  let (v0, v1, v2, v3, v4) := c
  have hv0 : ValidVertCoords r s t v0 := hc.1
  have hv1 : ValidVertCoords r s t v1 := hc.2.1
  have hv2 : ValidVertCoords r s t v2 := hc.2.2.1
  have hv3 : ValidVertCoords r s t v3 := hc.2.2.2.1
  have hv4 : ValidVertCoords r s t v4 := hc.2.2.2.2.1
  have hp01 : v0.1 ≠ v1.1 := hc.2.2.2.2.2.1
  have hp12 : v1.1 ≠ v2.1 := hc.2.2.2.2.2.2.1
  have hp23 : v2.1 ≠ v3.1 := hc.2.2.2.2.2.2.2.1
  have hp34 : v3.1 ≠ v4.1 := hc.2.2.2.2.2.2.2.2.1
  have hp40 : v4.1 ≠ v0.1 := hc.2.2.2.2.2.2.2.2.2.1
  Walk.cons (adj_coordsToVert hv0 hv1 hp01)
    (Walk.cons (adj_coordsToVert hv1 hv2 hp12)
      (Walk.cons (adj_coordsToVert hv2 hv3 hp23)
        (Walk.cons (adj_coordsToVert hv3 hv4 hp34)
          (Walk.cons (adj_coordsToVert hv4 hv0 hp40) Walk.nil))))

private lemma cycleCoordsWalk_isCycle {r s t : ℕ} (c : CycleCoords)
    (hc : ValidCycleCoords r s t c) :
    (cycleCoordsWalk c hc).IsCycle ∧ (cycleCoordsWalk c hc).length = 5 := by
  rcases c with ⟨v0, v1, v2, v3, v4⟩
  rcases hc with ⟨hv0, hv1, hv2, hv3, hv4, hp01, hp12, hp23, hp34, hp40,
    hne02, hne03, hne13, hne14, hne24⟩
  dsimp only [cycleCoordsBase, cycleCoordsWalk]
  apply fiveWalk_isCycle
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨(adj_coordsToVert hv1 hv2 hp12).ne, ne_coordsToVert hv1 hv3 hne13,
    ne_coordsToVert hv1 hv4 hne14, (adj_coordsToVert hv0 hv1 hp01).symm.ne⟩,
    ⟨(adj_coordsToVert hv2 hv3 hp23).ne, ne_coordsToVert hv2 hv4 hne24,
      (ne_coordsToVert hv0 hv2 hne02).symm⟩,
    ⟨(adj_coordsToVert hv3 hv4 hp34).ne, (ne_coordsToVert hv0 hv3 hne03).symm⟩,
    (adj_coordsToVert hv4 hv0 hp40).ne⟩

private lemma sym2_eq_coordsToVert_iff {r s t : ℕ}
    {x y : Σ k : Fin 3, TripartitePart r s t k}
    (hadj : (completeTripartiteGraph r s t).Adj x y)
    {ua ub : ℕ × ℕ} (hua : ValidVertCoords r s t ua) (hub : ValidVertCoords r s t ub)
    (huab : ua.1 ≠ ub.1) :
    s(x, y) = s(coordsToVert ua hua, coordsToVert ub hub) ↔
      edgeCode r s t x.1.val x.2.val y.1.val y.2.val = edgeCode r s t ua.1 ua.2 ub.1 ub.2 := by
  have hx_val : ValidVertCoords r s t (vertCoords x) := vertCoords_valid x
  have hy_val : ValidVertCoords r s t (vertCoords y) := vertCoords_valid y
  have hxy_ne : (vertCoords x).1 ≠ (vertCoords y).1 := fun h ↦ hadj (Fin.ext h)
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have h1 := vertCoords_coordsToVert ua hua
      have h2 := vertCoords_coordsToVert ub hub
      change edgeCode r s t (vertCoords (coordsToVert ua hua)).1
        (vertCoords (coordsToVert ua hua)).2 (vertCoords (coordsToVert ub hub)).1
        (vertCoords (coordsToVert ub hub)).2 = _
      rw [h1, h2]
    · have h1 := vertCoords_coordsToVert ub hub
      have h2 := vertCoords_coordsToVert ua hua
      change edgeCode r s t (vertCoords (coordsToVert ub hub)).1
        (vertCoords (coordsToVert ub hub)).2 (vertCoords (coordsToVert ua hua)).1
        (vertCoords (coordsToVert ua hua)).2 = _
      rw [h1, h2, edgeCode_symm hub hua huab.symm]
  · intro hcode
    obtain (⟨h1, h2⟩ | ⟨h1, h2⟩) := edgeCode_inj hx_val hy_val hxy_ne hua hub huab hcode
    · exact Or.inl ⟨vertCoords_inj (h1.trans (vertCoords_coordsToVert ua hua).symm),
        vertCoords_inj (h2.trans (vertCoords_coordsToVert ub hub).symm)⟩
    · exact Or.inr ⟨vertCoords_inj (h1.trans (vertCoords_coordsToVert ub hub).symm),
        vertCoords_inj (h2.trans (vertCoords_coordsToVert ua hua).symm)⟩

private lemma mem_cycleCoordsWalk_edgeSet_iff {r s t : ℕ} (c : CycleCoords)
    (hc : ValidCycleCoords r s t c) {x y : Σ k : Fin 3, TripartitePart r s t k}
    (hadj : (completeTripartiteGraph r s t).Adj x y) :
    s(x, y) ∈ (cycleCoordsWalk c hc).edgeSet ↔
      edgeCode r s t x.1.val x.2.val y.1.val y.2.val ∈ cycleEdgeCodes r s t c := by
  rcases c with ⟨v0, v1, v2, v3, v4⟩
  rw [Walk.mem_edgeSet]
  dsimp only [cycleCoordsBase, cycleCoordsWalk, cycleEdgeCodes]
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
  rw [sym2_eq_coordsToVert_iff hadj hc.1 hc.2.1 hc.2.2.2.2.2.1,
    sym2_eq_coordsToVert_iff hadj hc.2.1 hc.2.2.1 hc.2.2.2.2.2.2.1,
    sym2_eq_coordsToVert_iff hadj hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.2.2.2.1,
    sym2_eq_coordsToVert_iff hadj hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.1,
    sym2_eq_coordsToVert_iff hadj hc.2.2.2.2.1 hc.1 hc.2.2.2.2.2.2.2.2.2.1]

private lemma length_flatMap_cycleEdgeCodes (r s t : ℕ) :
    ∀ cs : List CycleCoords, (cs.flatMap (cycleEdgeCodes r s t)).length = 5 * cs.length
  | [] => rfl
  | c :: cs => by
    simp only [List.flatMap_cons, List.length_append, length_flatMap_cycleEdgeCodes r s t cs,
      List.length_cons]
    have hc : (cycleEdgeCodes r s t c).length = 5 := rfl
    omega

private lemma flatMap_nodup_disjoint {α β : Type*} (f : α → List β) :
    ∀ {cs : List α}, (cs.flatMap f).Nodup →
      ∀ {i j : ℕ} (hi : i < cs.length) (hj : j < cs.length), i < j →
        ∀ x, x ∈ f cs[i] → x ∈ f cs[j] → False
  | [], _, _, _, hi, _, _, _, _, _ => by simp at hi
  | _ :: cs, hnd, 0, j + 1, _, hj, _, x, hxi, hxj => by
    rw [List.flatMap_cons, List.nodup_append'] at hnd
    have hj' : j < cs.length := Nat.lt_of_succ_lt_succ hj
    have hxj' : x ∈ f (cs[j]'hj') := by simpa using hxj
    exact hnd.2.2 hxi (List.mem_flatMap.mpr ⟨cs[j]'hj', List.getElem_mem hj', hxj'⟩)
  | _ :: _, _, _ + 1, 0, _, _, hij, _, _, _ => by omega
  | _ :: cs, hnd, i + 1, j + 1, hi, hj, hij, x, hxi, hxj => by
    rw [List.flatMap_cons, List.nodup_append'] at hnd
    exact flatMap_nodup_disjoint f hnd.2.1 (Nat.lt_of_succ_lt_succ hi)
      (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij) x hxi hxj

private lemma checkTree_unpack {r s t : ℕ} {tr : BatchTree} (h : checkTree r s t tr = true) :
    let E := r * s + r * t + s * t
    E < 8192 ∧ 5 * tr.toCycleList.length = E ∧
      (∀ cyc ∈ tr.toCycleList, ValidCycleCoords r s t cyc) ∧
      ((tr.toCycleList.flatMap (cycleEdgeCodes r s t)).Nodup ∧
        ∀ code < E, code ∈ tr.toCycleList.flatMap (cycleEdgeCodes r s t)) := by
  dsimp only [checkTree] at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hE_lt, hmatch⟩
  cases heval : evalTree r s t tr with
  | none =>
    rw [heval] at hmatch
    cases hmatch
  | some cm =>
    rcases cm with ⟨cnt, mask⟩
    rw [heval] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨hcnt, hmask⟩
    rw [pow2Fast_eq_two_pow hE_lt] at hmask
    obtain ⟨hlen, hval, hsum⟩ := evalTree_sound hE_lt heval
    have hcnt' : 5 * tr.toCycleList.length = r * s + r * t + s * t := by omega
    have hflat_len : (tr.toCycleList.flatMap (cycleEdgeCodes r s t)).length =
        r * s + r * t + s * t := by
      rw [length_flatMap_cycleEdgeCodes, hcnt']
    exact ⟨hE_lt, hcnt', hval, list_nodup_and_mem_of_sum_two_pow hflat_len (by omega)⟩

/-- Base vertex of the `k`-th decoded $5$-cycle in a verified `BatchTree` certificate. -/
def decodedCycleBase {r s t : ℕ} {tr : BatchTree} (h : checkTree r s t tr = true)
    (k : Fin tr.toCycleList.length) : Σ p : Fin 3, TripartitePart r s t p :=
  cycleCoordsBase tr.toCycleList[k.val]
    ((checkTree_unpack h).2.2.1 tr.toCycleList[k.val] (List.getElem_mem _))

/-- Closed $5$-cycle walk of the `k`-th decoded cycle in a verified `BatchTree` certificate. -/
def decodedCycleWalk {r s t : ℕ} {tr : BatchTree} (h : checkTree r s t tr = true)
    (k : Fin tr.toCycleList.length) :
    (completeTripartiteGraph r s t).Walk (decodedCycleBase h k) (decodedCycleBase h k) :=
  cycleCoordsWalk tr.toCycleList[k.val]
    ((checkTree_unpack h).2.2.1 tr.toCycleList[k.val] (List.getElem_mem _))

/-- Five times the number of cycles decoded from a verified `BatchTree` equals the total edge count
`r * s + r * t + s * t` of `completeTripartiteGraph r s t`. -/
theorem checkTree_cycles_length {r s t : ℕ} {tr : BatchTree} (h : checkTree r s t tr = true) :
    5 * tr.toCycleList.length = r * s + r * t + s * t :=
  (checkTree_unpack h).2.1

/-- Every `BatchTree` accepted by `checkTree r s t` decodes to an explicit indexed $5$-cycle
decomposition (`IsFiveCycleDecomp`) of `completeTripartiteGraph r s t`. -/
theorem isFiveCycleDecomp_of_checkTree {r s t : ℕ} {tr : BatchTree}
    (h : checkTree r s t tr = true) :
    IsFiveCycleDecomp (completeTripartiteGraph r s t)
      (decodedCycleBase h) (decodedCycleWalk h) := by
  obtain ⟨_, _, _, hnd, hmem_all⟩ := checkTree_unpack h
  rw [isFiveCycleDecomp_iff]
  refine ⟨fun k ↦ cycleCoordsWalk_isCycle _ _, ?_, ?_⟩
  · intro k1 k2 hk12
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : (completeTripartiteGraph r s t).Adj x y :=
        (completeTripartiteGraph r s t).mem_edgeSet.mp
          ((decodedCycleWalk h k1).edgeSet_subset_edgeSet he1)
      have hc1 := (mem_cycleCoordsWalk_edgeSet_iff _ _ hadj).mp he1
      have hc2 := (mem_cycleCoordsWalk_edgeSet_iff _ _ hadj).mp he2
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hk12) with hlt | hgt
      · exact flatMap_nodup_disjoint (cycleEdgeCodes r s t) hnd k1.isLt k2.isLt hlt _ hc1 hc2
      · exact flatMap_nodup_disjoint (cycleEdgeCodes r s t) hnd k2.isLt k1.isLt hgt _ hc2 hc1
  · ext e
    rw [Set.mem_iUnion]
    refine ⟨fun ⟨k, hek⟩ ↦ (decodedCycleWalk h k).edgeSet_subset_edgeSet hek, fun he ↦ ?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : (completeTripartiteGraph r s t).Adj x y :=
        (completeTripartiteGraph r s t).mem_edgeSet.mp he
      have hcode_lt : edgeCode r s t x.1.val x.2.val y.1.val y.2.val <
          r * s + r * t + s * t :=
        edgeCode_lt (vertCoords_valid x) (vertCoords_valid y) (fun hp ↦ hadj (Fin.ext hp))
      have hmem := hmem_all _ hcode_lt
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨cyc, hcyc_mem, hcode_mem⟩
      rw [List.mem_iff_getElem] at hcyc_mem
      rcases hcyc_mem with ⟨idx, hidx, rfl⟩
      exact ⟨⟨idx, hidx⟩, (mem_cycleCoordsWalk_edgeSet_iff _ _ hadj).mpr hcode_mem⟩

/-- If `checkTree r s t tr = true`, then `completeTripartiteGraph r s t` admits a $5$-cycle
decomposition. -/
theorem hasFiveCycleDecomposition_of_checkTree {r s t : ℕ} {tr : BatchTree}
    (h : checkTree r s t tr = true) :
    HasFiveCycleDecomposition (completeTripartiteGraph r s t) :=
  (hasFiveCycleDecomposition_iff_exists_isFiveCycleDecomp _).mpr
    ⟨tr.toCycleList.length, decodedCycleBase h, decodedCycleWalk h,
      isFiveCycleDecomp_of_checkTree h⟩

/-! ### Edge-Label Matrix Checker and Soundness -/

/-- Totalized structural lookup at index `i` in `xs`, avoiding typeclass dispatch during kernel
reduction. -/
@[expose] def listNthOpt {α : Type*} : List α → ℕ → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listNthOpt xs n

/-- Looks up row `i`, column `j` in a $2$D list matrix `m`. -/
@[expose] def listGet2D (m : List (List ℕ)) (i j : ℕ) : Option ℕ :=
  match listNthOpt m i with
  | some row => listNthOpt row j
  | none => none

/-- Checks that every row in `m` has exact length `cols`. -/
@[expose] def checkRowLengths (cols : ℕ) : List (List ℕ) → Bool
  | [] => true
  | row :: rows => (row.length == cols) && checkRowLengths cols rows

/-- Checks that `m` has `rows` rows, each of length `cols`. -/
@[expose] def checkMatrixDims (rows cols : ℕ) (m : List (List ℕ)) : Bool :=
  (m.length == rows) && checkRowLengths cols m

/-- Looks up the matrix entry corresponding to cross-part edge `((p1, i1), (p2, i2))` in the
three matrices `(mAB, mAC, mBC)`. -/
@[expose] def matrixLookup (mAB mAC mBC : List (List ℕ)) (p1 i1 p2 i2 : ℕ) : Option ℕ :=
  if p1 == 0 && p2 == 1 then listGet2D mAB i1 i2
  else if p1 == 1 && p2 == 0 then listGet2D mAB i2 i1
  else if p1 == 0 && p2 == 2 then listGet2D mAC i1 i2
  else if p1 == 2 && p2 == 0 then listGet2D mAC i2 i1
  else if p1 == 1 && p2 == 2 then listGet2D mBC i1 i2
  else if p1 == 2 && p2 == 1 then listGet2D mBC i2 i1
  else none

/-- Checks that all five edges of decoded cycle `c` carry `some label` in `(mAB, mAC, mBC)`. -/
@[expose] def checkOneCycleAgainstMatrices (mAB mAC mBC : List (List ℕ)) (label : ℕ)
    (c : CycleCoords) : Bool :=
  let (v0, v1, v2, v3, v4) := c
  (matrixLookup mAB mAC mBC v0.1 v0.2 v1.1 v1.2 == some label) &&
    (matrixLookup mAB mAC mBC v1.1 v1.2 v2.1 v2.2 == some label) &&
    (matrixLookup mAB mAC mBC v2.1 v2.2 v3.1 v3.2 == some label) &&
    (matrixLookup mAB mAC mBC v3.1 v3.2 v4.1 v4.2 == some label) &&
    (matrixLookup mAB mAC mBC v4.1 v4.2 v0.1 v0.2 == some label)

/-- Checks consecutive cycles starting at `label` against `(mAB, mAC, mBC)`. -/
@[expose] def checkCyclesAgainstMatrices (mAB mAC mBC : List (List ℕ)) :
    ℕ → List CycleCoords → Bool
  | _, [] => true
  | label, c :: cs =>
    checkOneCycleAgainstMatrices mAB mAC mBC label c &&
      checkCyclesAgainstMatrices mAB mAC mBC (label + 1) cs

/-- Boolean consistency checker for the three cross-part edge-label matrices `(mAB, mAC, mBC)`
against a `BatchTree` certificate `tr`: verifies `checkTree r s t tr`, checks the dimensions
`r × s`, `r × t`, and `s × t`, and checks that every $1$-indexed cycle in `tr.toCycleList`
matches all five of its edge cells in `(mAB, mAC, mBC)`. -/
@[expose] def checkEdgeLabelMatrices (r s t : ℕ) (tr : BatchTree)
    (mAB mAC mBC : List (List ℕ)) : Bool :=
  checkTree r s t tr &&
    checkMatrixDims r s mAB &&
    checkMatrixDims r t mAC &&
    checkMatrixDims s t mBC &&
    checkCyclesAgainstMatrices mAB mAC mBC 1 tr.toCycleList

/-- Acceptance by `checkEdgeLabelMatrices` implies `checkTree r s t tr = true`. -/
theorem checkTree_of_checkEdgeLabelMatrices {r s t : ℕ} {tr : BatchTree}
    {mAB mAC mBC : List (List ℕ)}
    (hm : checkEdgeLabelMatrices r s t tr mAB mAC mBC = true) :
    checkTree r s t tr = true := by
  simp only [checkEdgeLabelMatrices, Bool.and_eq_true] at hm
  exact hm.1.1.1.1

private lemma checkRowLengths_iff {cols : ℕ} :
    ∀ {m : List (List ℕ)}, checkRowLengths cols m = true ↔ ∀ row ∈ m, row.length = cols
  | [] => by simp [checkRowLengths]
  | row :: rows => by
    simp [checkRowLengths, checkRowLengths_iff]

/-- Acceptance by `checkEdgeLabelMatrices` guarantees that `mAB` has shape `r × s`, `mAC` has
shape `r × t`, and `mBC` has shape `s × t`. -/
theorem checkEdgeLabelMatrices_dims {r s t : ℕ} {tr : BatchTree}
    {mAB mAC mBC : List (List ℕ)}
    (hm : checkEdgeLabelMatrices r s t tr mAB mAC mBC = true) :
    mAB.length = r ∧ (∀ row ∈ mAB, row.length = s) ∧
      mAC.length = r ∧ (∀ row ∈ mAC, row.length = t) ∧
      mBC.length = s ∧ (∀ row ∈ mBC, row.length = t) := by
  simp only [checkEdgeLabelMatrices, checkMatrixDims, Bool.and_eq_true, beq_iff_eq,
    checkRowLengths_iff] at hm
  exact ⟨hm.1.1.1.2.1, hm.1.1.1.2.2, hm.1.1.2.1, hm.1.1.2.2, hm.1.2.1, hm.1.2.2⟩

private lemma checkCyclesAgainstMatrices_getElem {mAB mAC mBC : List (List ℕ)} :
    ∀ {cs : List CycleCoords} {base : ℕ},
      checkCyclesAgainstMatrices mAB mAC mBC base cs = true →
        ∀ (k : ℕ) (hk : k < cs.length),
          checkOneCycleAgainstMatrices mAB mAC mBC (base + k) cs[k] = true
  | [], _, _, _, hk => by simp at hk
  | _ :: _, _, h, 0, _ => by
    simp only [checkCyclesAgainstMatrices, Bool.and_eq_true] at h
    simpa using h.1
  | _ :: cs, base, h, k + 1, hk => by
    simp only [checkCyclesAgainstMatrices, Bool.and_eq_true] at h
    have ih := checkCyclesAgainstMatrices_getElem h.2 k (Nat.lt_of_succ_lt_succ hk)
    have heq : base + 1 + k = base + (k + 1) := by omega
    simpa [heq] using ih

private lemma matrixLookup_01 (mAB mAC mBC : List (List ℕ)) (i j : ℕ) :
    matrixLookup mAB mAC mBC 0 i 1 j = listGet2D mAB i j := rfl

private lemma matrixLookup_10 (mAB mAC mBC : List (List ℕ)) (i j : ℕ) :
    matrixLookup mAB mAC mBC 1 i 0 j = listGet2D mAB j i := rfl

private lemma matrixLookup_02 (mAB mAC mBC : List (List ℕ)) (i j : ℕ) :
    matrixLookup mAB mAC mBC 0 i 2 j = listGet2D mAC i j := rfl

private lemma matrixLookup_20 (mAB mAC mBC : List (List ℕ)) (i j : ℕ) :
    matrixLookup mAB mAC mBC 2 i 0 j = listGet2D mAC j i := rfl

private lemma matrixLookup_12 (mAB mAC mBC : List (List ℕ)) (i j : ℕ) :
    matrixLookup mAB mAC mBC 1 i 2 j = listGet2D mBC i j := rfl

private lemma matrixLookup_21 (mAB mAC mBC : List (List ℕ)) (i j : ℕ) :
    matrixLookup mAB mAC mBC 2 i 1 j = listGet2D mBC j i := rfl

private lemma matrixLookup_symm {r s t : ℕ} (mAB mAC mBC : List (List ℕ)) {u w : ℕ × ℕ}
    (hu : ValidVertCoords r s t u) (hw : ValidVertCoords r s t w) (hne : u.1 ≠ w.1) :
    matrixLookup mAB mAC mBC u.1 u.2 w.1 w.2 = matrixLookup mAB mAC mBC w.1 w.2 u.1 u.2 := by
  rcases hu with ⟨hu0, _⟩ | ⟨hu1, _⟩ | ⟨hu2, _⟩ <;>
    rcases hw with ⟨hw0, _⟩ | ⟨hw1, _⟩ | ⟨hw2, _⟩
  · omega
  · rw [hu0, hw1, matrixLookup_01, matrixLookup_10]
  · rw [hu0, hw2, matrixLookup_02, matrixLookup_20]
  · rw [hu1, hw0, matrixLookup_10, matrixLookup_01]
  · omega
  · rw [hu1, hw2, matrixLookup_12, matrixLookup_21]
  · rw [hu2, hw0, matrixLookup_20, matrixLookup_02]
  · rw [hu2, hw1, matrixLookup_21, matrixLookup_12]
  · omega

private lemma matrixLookup_coordsToVert {r s t : ℕ} (mAB mAC mBC : List (List ℕ))
    {x y : Σ k : Fin 3, TripartitePart r s t k} {ua ub : ℕ × ℕ}
    (hua : ValidVertCoords r s t ua) (hub : ValidVertCoords r s t ub) (huab : ua.1 ≠ ub.1)
    (heq : s(x, y) = s(coordsToVert ua hua, coordsToVert ub hub)) :
    matrixLookup mAB mAC mBC x.1.val x.2.val y.1.val y.2.val =
      matrixLookup mAB mAC mBC ua.1 ua.2 ub.1 ub.2 := by
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 := vertCoords_coordsToVert ua hua
    have h2 := vertCoords_coordsToVert ub hub
    change matrixLookup mAB mAC mBC (vertCoords (coordsToVert ua hua)).1
      (vertCoords (coordsToVert ua hua)).2 (vertCoords (coordsToVert ub hub)).1
      (vertCoords (coordsToVert ub hub)).2 = _
    rw [h1, h2]
  · have h1 := vertCoords_coordsToVert ub hub
    have h2 := vertCoords_coordsToVert ua hua
    change matrixLookup mAB mAC mBC (vertCoords (coordsToVert ub hub)).1
      (vertCoords (coordsToVert ub hub)).2 (vertCoords (coordsToVert ua hua)).1
      (vertCoords (coordsToVert ua hua)).2 = _
    rw [h1, h2, matrixLookup_symm mAB mAC mBC hub hua huab.symm]

private lemma matrixLookup_eq_of_mem_cycleCoordsWalk {r s t : ℕ}
    (mAB mAC mBC : List (List ℕ)) (label : ℕ) (c : CycleCoords)
    (hc : ValidCycleCoords r s t c)
    (hone : checkOneCycleAgainstMatrices mAB mAC mBC label c = true)
    {x y : Σ p : Fin 3, TripartitePart r s t p}
    (hmem : s(x, y) ∈ (cycleCoordsWalk c hc).edgeSet) :
    matrixLookup mAB mAC mBC x.1.val x.2.val y.1.val y.2.val = some label := by
  rcases c with ⟨v0, v1, v2, v3, v4⟩
  rw [Walk.mem_edgeSet] at hmem
  dsimp only [cycleCoordsBase, cycleCoordsWalk] at hmem
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
  simp only [checkOneCycleAgainstMatrices, Bool.and_eq_true, beq_iff_eq] at hone
  rcases hone with ⟨⟨⟨⟨he0, he1⟩, he2⟩, he3⟩, he4⟩
  rcases hmem with h0 | h1 | h2 | h3 | h4
  · rw [matrixLookup_coordsToVert mAB mAC mBC hc.1 hc.2.1 hc.2.2.2.2.2.1 h0, he0]
  · rw [matrixLookup_coordsToVert mAB mAC mBC hc.2.1 hc.2.2.1 hc.2.2.2.2.2.2.1 h1, he1]
  · rw [matrixLookup_coordsToVert mAB mAC mBC hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.2.2.2.1 h2, he2]
  · rw [matrixLookup_coordsToVert mAB mAC mBC hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.1 h3,
      he3]
  · rw [matrixLookup_coordsToVert mAB mAC mBC hc.2.2.2.2.1 hc.1 hc.2.2.2.2.2.2.2.2.2.1 h4, he4]

private lemma matrixLookup_eq_some_of_mem_walk {r s t : ℕ} {tr : BatchTree}
    {mAB mAC mBC : List (List ℕ)}
    (hm : checkEdgeLabelMatrices r s t tr mAB mAC mBC = true)
    (k : Fin tr.toCycleList.length)
    {x y : Σ p : Fin 3, TripartitePart r s t p}
    (hmem : s(x, y) ∈ (decodedCycleWalk (checkTree_of_checkEdgeLabelMatrices hm) k).edgeSet) :
    matrixLookup mAB mAC mBC x.1.val x.2.val y.1.val y.2.val = some (k.val + 1) := by
  have hcyc_chk : checkCyclesAgainstMatrices mAB mAC mBC 1 tr.toCycleList = true := by
    simp only [checkEdgeLabelMatrices, Bool.and_eq_true] at hm
    exact hm.2
  have hone := checkCyclesAgainstMatrices_getElem hcyc_chk k.val k.isLt
  rw [Nat.add_comm 1 k.val] at hone
  exact matrixLookup_eq_of_mem_cycleCoordsWalk mAB mAC mBC (k.val + 1)
    tr.toCycleList[k.val] _ hone hmem

private lemma matrixLookup_eq_some_iff {r s t : ℕ} {tr : BatchTree}
    {mAB mAC mBC : List (List ℕ)}
    (hm : checkEdgeLabelMatrices r s t tr mAB mAC mBC = true)
    {x y : Σ p : Fin 3, TripartitePart r s t p}
    (hadj : (completeTripartiteGraph r s t).Adj x y)
    (k : Fin tr.toCycleList.length) :
    matrixLookup mAB mAC mBC x.1.val x.2.val y.1.val y.2.val = some (k.val + 1) ↔
      s(x, y) ∈ (decodedCycleWalk (checkTree_of_checkEdgeLabelMatrices hm) k).edgeSet := by
  refine ⟨fun hlook ↦ ?_, matrixLookup_eq_some_of_mem_walk hm k⟩
  have hdec := isFiveCycleDecomp_of_checkTree (checkTree_of_checkEdgeLabelMatrices hm)
  rw [isFiveCycleDecomp_iff] at hdec
  have he : s(x, y) ∈ (completeTripartiteGraph r s t).edgeSet :=
    (completeTripartiteGraph r s t).mem_edgeSet.mpr hadj
  rw [← hdec.2.2, Set.mem_iUnion] at he
  rcases he with ⟨k', hk'⟩
  have hlook' := matrixLookup_eq_some_of_mem_walk hm k' hk'
  rw [hlook] at hlook'
  simp only [Option.some.injEq] at hlook'
  have hkeq : k = k' := Fin.ext (by omega)
  exact hkeq ▸ hk'

/-- For every `i : Fin r`, `j : Fin s`, and cycle index `k : Fin tr.toCycleList.length`, entry
`(i, j)` of `mAB` equals `k + 1` if and only if edge `{A_i, B_j}` belongs to the `k`-th decoded
cycle of `tr`. -/
theorem checkEdgeLabelMatrices_iff_ab {r s t : ℕ} {tr : BatchTree}
    {mAB mAC mBC : List (List ℕ)}
    (hm : checkEdgeLabelMatrices r s t tr mAB mAC mBC = true)
    (i : Fin r) (j : Fin s) (k : Fin tr.toCycleList.length) :
    listGet2D mAB i.val j.val = some (k.val + 1) ↔
      s((⟨0, i⟩ : Σ p : Fin 3, TripartitePart r s t p), ⟨1, j⟩) ∈
        (decodedCycleWalk (checkTree_of_checkEdgeLabelMatrices hm) k).edgeSet :=
  matrixLookup_eq_some_iff (x := ⟨0, i⟩) (y := ⟨1, j⟩) hm
    (show (0 : Fin 3) ≠ 1 by decide) k

/-- For every `i : Fin r`, `j : Fin t`, and cycle index `k : Fin tr.toCycleList.length`, entry
`(i, j)` of `mAC` equals `k + 1` if and only if edge `{A_i, C_j}` belongs to the `k`-th decoded
cycle of `tr`. -/
theorem checkEdgeLabelMatrices_iff_ac {r s t : ℕ} {tr : BatchTree}
    {mAB mAC mBC : List (List ℕ)}
    (hm : checkEdgeLabelMatrices r s t tr mAB mAC mBC = true)
    (i : Fin r) (j : Fin t) (k : Fin tr.toCycleList.length) :
    listGet2D mAC i.val j.val = some (k.val + 1) ↔
      s((⟨0, i⟩ : Σ p : Fin 3, TripartitePart r s t p), ⟨2, j⟩) ∈
        (decodedCycleWalk (checkTree_of_checkEdgeLabelMatrices hm) k).edgeSet :=
  matrixLookup_eq_some_iff (x := ⟨0, i⟩) (y := ⟨2, j⟩) hm
    (show (0 : Fin 3) ≠ 2 by decide) k

/-- For every `i : Fin s`, `j : Fin t`, and cycle index `k : Fin tr.toCycleList.length`, entry
`(i, j)` of `mBC` equals `k + 1` if and only if edge `{B_i, C_j}` belongs to the `k`-th decoded
cycle of `tr`. -/
theorem checkEdgeLabelMatrices_iff_bc {r s t : ℕ} {tr : BatchTree}
    {mAB mAC mBC : List (List ℕ)}
    (hm : checkEdgeLabelMatrices r s t tr mAB mAC mBC = true)
    (i : Fin s) (j : Fin t) (k : Fin tr.toCycleList.length) :
    listGet2D mBC i.val j.val = some (k.val + 1) ↔
      s((⟨1, i⟩ : Σ p : Fin 3, TripartitePart r s t p), ⟨2, j⟩) ∈
        (decodedCycleWalk (checkTree_of_checkEdgeLabelMatrices hm) k).edgeSet :=
  matrixLookup_eq_some_iff (x := ⟨1, i⟩) (y := ⟨2, j⟩) hm
    (show (1 : Fin 3) ≠ 2 by decide) k

end Papers.arxiv_2608_17227
