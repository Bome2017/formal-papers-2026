module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamín Guzmán, "bsort: A theoretically
   efficient non-comparison-based sorting algorithm for integer and floating-point numbers",
   arXiv:2603.08929, https://arxiv.org/abs/2603.08929. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08929.IEEE754
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Runtime and Auxiliary Space Analysis: Theorems 4 and 5 and Section 4.2 Limits

This module formalizes Section 4.1 (`main.tex:818-856`) and the analytical comparison limits of
Section 4.2 (`main.tex:973`) of arXiv:2603.08929:
- Exact operational cost and call-stack depth instrumentation (`ExecCost`: element inspections,
  in-place swaps, recursive calls, peak call-stack depth) proved extensionally faithful to
  `singlePassBSort`, `binaryQuickSort`, `bsortUnsigned`, `bsortSigned`, and `bsortFloat`.
- Literal unpruned analysis (Algorithms 2 and 5 without empty/singleton base case):
  - Exact element inspection count equals `n · w` (matching `main.tex:828-835`) and swaps `≤ n · w`.
  - Exact recursive call count equals `2^w - 1`, together with a counterexample showing that
    unpruned call overhead is not `O(nw)` jointly in `(n, w)`.
- **Theorem 4** (`theorem:bsort-runtime`, `main.tex:820-839`, repaired with early-exit pruning
  `pe ≤ ps + 1`, which preserves output identically):
  - Exact upper bounds: `inspections ≤ n · w`, `swaps ≤ n · w`, `calls ≤ n · w + 1` (and
    `calls ≤ n · w` for `n ≥ 1, w ≥ 1`), and `totalOps ≤ 3 · n · w + 1`.
  - Mathlib `Asymptotics.IsBigO` bounds: `O(nw)` jointly along `atTop ×ˢ atTop` and `O(n)` for
    fixed word size `w ≥ 1` (`main.tex:838`), for unsigned, signed, and floating-point `bsort`.
- **Theorem 5** (`theorem:bsort-space`, `main.tex:842-856`):
  - Peak call-stack depth is bounded by `w` (for both literal and pruned variants), with `O(1)`
    stack-frame size and strictly in-place array swaps, giving `O(w)` auxiliary space via
    Mathlib `Asymptotics.IsBigO`.
- Section 4.2 comparison-ratio limits (`main.tex:973`):
  `lim_{n → ∞} (w n)/(n log n) = 0` and `lim_{w → 0} (w n)/(n log n) = 0` (`n > 1`).

## Main definitions

- `Papers.arxiv_2603_08929.ExecCost`: operational trace record (`inspections`, `swaps`, `calls`,
  `maxDepth`) with `totalOps` and `auxSpace`.
- `Papers.arxiv_2603_08929.bsortUnsignedCost`, `bsortSignedCost`, `bsortFloatCost`:
  instrumented literal executions.
- `Papers.arxiv_2603_08929.bsortUnsignedPrunedCost`, `bsortSignedPrunedCost`,
  `bsortFloatPrunedCost`: instrumented pruned executions.

## Main results

- `Papers.arxiv_2603_08929.bsortSignedCost_literal_calls_exact` and
  `bsortSignedCost_literal_not_bigO_nw`: exact `2^w - 1` call count and refutation of joint
  `O(nw)` total calls for unpruned pseudocode.
- `Papers.arxiv_2603_08929.bsortSignedPrunedCost_bounds`,
  `bsortFloatPrunedCost_bounds`, and `theorem_bsort_runtime_isBigO`: Theorem 4 (`O(nw)` time).
- `Papers.arxiv_2603_08929.theorem_bsort_space_isBigO`: Theorem 5 (`O(w)` auxiliary space).
- `Papers.arxiv_2603_08929.tendsto_bsort_div_nlogn_atTop` and
  `tendsto_bsort_div_nlogn_word_zero`: Section 4.2 asymptotic ratios (`main.tex:973`).
-/

public section

namespace Papers.arxiv_2603_08929

open Filter Asymptotics

/-- Operational cost and call-stack depth trace for a `bsort` execution. -/
@[ext] structure ExecCost where
  /-- Number of element inspections (loop iterations in `singlePassBSort`). -/
  inspections : ℕ
  /-- Number of in-place element swaps performed. -/
  swaps : ℕ
  /-- Number of procedure invocations (nodes in the recursion tree). -/
  calls : ℕ
  /-- Maximum active call-stack depth reached during sequential execution. -/
  maxDepth : ℕ
deriving DecidableEq

/-- Total primitive operations: procedure calls plus element inspections plus swaps. -/
@[expose] def ExecCost.totalOps (c : ExecCost) : ℕ :=
  c.calls + c.inspections + c.swaps

/-- Auxiliary memory footprint: constant stack-frame size `frameWords` times peak stack depth
(partitioning itself operates strictly in-place with `O(1)` scalar temporaries). -/
@[expose] def ExecCost.auxSpace (frameWords : ℕ) (c : ExecCost) : ℕ :=
  frameWords * c.maxDepth

/-- Combine a parent partitioning pass cost `c₀` with two sequential recursive calls `c₁`, `c₂`.
Work counters sum while stack depth takes `1 + max c₁.maxDepth c₂.maxDepth` because the first
recursive call returns and pops its stack frames before the second call begins. -/
@[expose] def ExecCost.combineBranch (c₀ c₁ c₂ : ExecCost) : ExecCost where
  inspections := c₀.inspections + c₁.inspections + c₂.inspections
  swaps := c₀.swaps + c₁.swaps + c₂.swaps
  calls := c₀.calls + c₁.calls + c₂.calls
  maxDepth := 1 + max c₁.maxDepth c₂.maxDepth

/-- Instrumented loop body of Algorithm 1 (`singlePassBSort`), returning `(a', k, swapsDone)`. -/
@[expose] def singlePassBSortLoopCost {w : ℕ} :
    ℕ → Array (BitVec w) → BitVec w → ℕ → ℕ → Bool → Array (BitVec w) × ℕ × ℕ
  | 0, a, _, _, k, _ => (a, k, 0)
  | steps + 1, a, m, i, k, asc =>
    let x := a.getD i 0
    if passesMask x m asc then
      let res := singlePassBSortLoopCost steps (a.swapIfInBounds i k) m (i + 1) (k + 1) asc
      (res.1, res.2.1, res.2.2 + 1)
    else
      singlePassBSortLoopCost steps a m (i + 1) k asc

/-- Instrumented Algorithm 1 (`singlePassBSort`): returns `(a', k, cost)` with `pe - ps`
inspections, exact swap count `≤ pe - ps`, 1 call, and depth 1. -/
@[expose] def singlePassBSortCost {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    (ps pe : ℕ) (asc : Bool) : Array (BitVec w) × ℕ × ExecCost :=
  let res := singlePassBSortLoopCost (pe - ps) a m ps ps asc
  (res.1, res.2.1, { inspections := pe - ps, swaps := res.2.2, calls := 1, maxDepth := 1 })

/-- Semantic fidelity and exact swap bound of `singlePassBSortLoopCost`. -/
private theorem singlePassBSortLoopCost_spec {w : ℕ} (steps : ℕ) (a : Array (BitVec w))
    (m : BitVec w) (i k : ℕ) (asc : Bool) :
    let r := singlePassBSortLoopCost steps a m i k asc
    r.1 = (singlePassBSortLoop steps a m i k asc).1 ∧
    r.2.1 = (singlePassBSortLoop steps a m i k asc).2 ∧
    r.2.2 ≤ steps := by
  induction steps generalizing a i k with
  | zero => exact ⟨rfl, rfl, Nat.le_refl 0⟩
  | succ d ih =>
    dsimp only [singlePassBSortLoopCost]
    rw [singlePassBSortLoop_succ]
    split_ifs
    · rcases ih (a.swapIfInBounds i k) (i + 1) (k + 1) with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, Nat.succ_le_succ h3⟩
    · rcases ih a (i + 1) k with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, Nat.le_succ_of_le h3⟩

/-- Semantic fidelity and cost specification of `singlePassBSortCost`. -/
theorem singlePassBSortCost_spec {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    (ps pe : ℕ) (asc : Bool) :
    let r := singlePassBSortCost a m ps pe asc
    r.1 = (singlePassBSort a m ps pe asc).1 ∧
    r.2.1 = (singlePassBSort a m ps pe asc).2 ∧
    r.2.2.inspections = pe - ps ∧
    r.2.2.swaps ≤ pe - ps ∧
    r.2.2.calls = 1 ∧
    r.2.2.maxDepth = 1 := by
  rcases singlePassBSortLoopCost_spec (pe - ps) a m ps ps asc with ⟨h1, h2, h3⟩
  exact ⟨h1, h2, rfl, h3, rfl, rfl⟩

/-- Instrumented literal (unpruned) fuel-indexed Algorithm 2 (`binaryQuickSort`). -/
@[expose] def binaryQuickSortCostFuel {w : ℕ} :
    ℕ → Array (BitVec w) → BitVec w → ℕ → ℕ → Bool → Array (BitVec w) × ExecCost
  | 0, a, _, _, _, _ => (a, { inspections := 0, swaps := 0, calls := 0, maxDepth := 0 })
  | fuel + 1, a, m, ps, pe, asc =>
    let r := singlePassBSortCost a m ps pe asc
    let m' := m >>> 1
    if m' == 0 then
      (r.1, r.2.2)
    else
      let r₁ := binaryQuickSortCostFuel fuel r.1 m' ps r.2.1 asc
      let r₂ := binaryQuickSortCostFuel fuel r₁.1 m' r.2.1 pe asc
      (r₂.1, ExecCost.combineBranch r.2.2 r₁.2 r₂.2)

/-- Instrumented literal Algorithm 2 (`binaryQuickSort`). -/
@[expose] def binaryQuickSortCost {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    (ps pe : ℕ) (asc : Bool) : Array (BitVec w) × ExecCost :=
  binaryQuickSortCostFuel w a m ps pe asc

/-- Instrumented pruned (early-exit `pe ≤ ps + 1`) fuel-indexed Algorithm 2. -/
@[expose] def binaryQuickSortPrunedCostFuel {w : ℕ} :
    ℕ → Array (BitVec w) → BitVec w → ℕ → ℕ → Bool → Array (BitVec w) × ExecCost
  | 0, a, _, _, _, _ => (a, { inspections := 0, swaps := 0, calls := 0, maxDepth := 0 })
  | fuel + 1, a, m, ps, pe, asc =>
    if pe ≤ ps + 1 then
      (a, { inspections := 0, swaps := 0, calls := 1, maxDepth := 1 })
    else
      let r := singlePassBSortCost a m ps pe asc
      let m' := m >>> 1
      if m' == 0 then
        (r.1, r.2.2)
      else
        let r₁ := binaryQuickSortPrunedCostFuel fuel r.1 m' ps r.2.1 asc
        let r₂ := binaryQuickSortPrunedCostFuel fuel r₁.1 m' r.2.1 pe asc
        (r₂.1, ExecCost.combineBranch r.2.2 r₁.2 r₂.2)

/-- Instrumented pruned Algorithm 2 (`binaryQuickSortPruned`). -/
@[expose] def binaryQuickSortPrunedCost {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    (ps pe : ℕ) (asc : Bool) : Array (BitVec w) × ExecCost :=
  binaryQuickSortPrunedCostFuel w a m ps pe asc

/-- Instrumented literal top-level unsigned `bsort`. -/
@[expose] def bsortUnsignedCost {w : ℕ} (a : Array (BitVec w)) (asc : Bool) :
    Array (BitVec w) × ExecCost :=
  binaryQuickSortCost a ((1 : BitVec w) <<< (w - 1)) 0 a.size asc

/-- Instrumented pruned top-level unsigned `bsort`. -/
@[expose] def bsortUnsignedPrunedCost {w : ℕ} (a : Array (BitVec w)) (asc : Bool) :
    Array (BitVec w) × ExecCost :=
  binaryQuickSortPrunedCost a ((1 : BitVec w) <<< (w - 1)) 0 a.size asc

/-- Instrumented literal Algorithm 3 (`bsortSigned`, `main.tex:284-308`). -/
@[expose] def bsortSignedCost {w : ℕ} (a : Array (BitVec w)) (asc : Bool) :
    Array (BitVec w) × ExecCost :=
  if w = 0 then
    (a, { inspections := 0, swaps := 0, calls := 0, maxDepth := 0 })
  else
    let m : BitVec w := (1 : BitVec w) <<< (w - 1)
    let r := singlePassBSortCost a m 0 a.size (!asc)
    let m' := m >>> 1
    if m' == 0 then
      (r.1, r.2.2)
    else
      let r₁ := binaryQuickSortCost r.1 m' 0 r.2.1 asc
      let r₂ := binaryQuickSortCost r₁.1 m' r.2.1 a.size asc
      (r₂.1, ExecCost.combineBranch r.2.2 r₁.2 r₂.2)

/-- Instrumented pruned Algorithm 3 (`bsortSignedPruned`): skips the pass and recursive calls
when `a.size ≤ 1`, and uses `binaryQuickSortPrunedCost` on each sign partition. -/
@[expose] def bsortSignedPrunedCost {w : ℕ} (a : Array (BitVec w)) (asc : Bool) :
    Array (BitVec w) × ExecCost :=
  if w = 0 then
    (a, { inspections := 0, swaps := 0, calls := 0, maxDepth := 0 })
  else if a.size ≤ 1 then
    (a, { inspections := 0, swaps := 0, calls := 1, maxDepth := 1 })
  else
    let m : BitVec w := (1 : BitVec w) <<< (w - 1)
    let r := singlePassBSortCost a m 0 a.size (!asc)
    let m' := m >>> 1
    if m' == 0 then
      (r.1, r.2.2)
    else
      let r₁ := binaryQuickSortPrunedCost r.1 m' 0 r.2.1 asc
      let r₂ := binaryQuickSortPrunedCost r₁.1 m' r.2.1 a.size asc
      (r₂.1, ExecCost.combineBranch r.2.2 r₁.2 r₂.2)

/-- Instrumented literal repaired Algorithm 4 (`bsortFloat`, where `bsortF = binaryQuickSort`). -/
@[expose] def bsortFloatCost {we wm : ℕ} (a : Array (BitVec (we + wm + 1))) (asc : Bool) :
    Array (BitVec (we + wm + 1)) × ExecCost :=
  let m : BitVec (we + wm + 1) := (1 : BitVec (we + wm + 1)) <<< (we + wm)
  let r := singlePassBSortCost a m 0 a.size (!asc)
  let m' := m >>> 1
  if m' == 0 then
    (r.1, r.2.2)
  else
    let r₁ := binaryQuickSortCost r.1 m' 0 r.2.1 false
    let r₂ := binaryQuickSortCost r₁.1 m' r.2.1 a.size true
    (r₂.1, ExecCost.combineBranch r.2.2 r₁.2 r₂.2)

/-- Instrumented pruned repaired Algorithm 4 (`bsortFloatPruned`). -/
@[expose] def bsortFloatPrunedCost {we wm : ℕ} (a : Array (BitVec (we + wm + 1))) (asc : Bool) :
    Array (BitVec (we + wm + 1)) × ExecCost :=
  if a.size ≤ 1 then
    (a, { inspections := 0, swaps := 0, calls := 1, maxDepth := 1 })
  else
    let m : BitVec (we + wm + 1) := (1 : BitVec (we + wm + 1)) <<< (we + wm)
    let r := singlePassBSortCost a m 0 a.size (!asc)
    let m' := m >>> 1
    if m' == 0 then
      (r.1, r.2.2)
    else
      let r₁ := binaryQuickSortPrunedCost r.1 m' 0 r.2.1 false
      let r₂ := binaryQuickSortPrunedCost r₁.1 m' r.2.1 a.size true
      (r₂.1, ExecCost.combineBranch r.2.2 r₁.2 r₂.2)

/-- Output array of `binaryQuickSortCostFuel` equals `binaryQuickSortFuel`. -/
theorem binaryQuickSortCostFuel_fst {w : ℕ} (fuel : ℕ) (a : Array (BitVec w)) (m : BitVec w)
    (ps pe : ℕ) (asc : Bool) :
    (binaryQuickSortCostFuel fuel a m ps pe asc).1 = binaryQuickSortFuel fuel a m ps pe asc := by
  induction fuel generalizing a m ps pe with
  | zero => rfl
  | succ f ih =>
    dsimp only [binaryQuickSortCostFuel]
    rw [binaryQuickSortFuel_succ]
    dsimp only
    have hsp := singlePassBSortCost_spec a m ps pe asc
    split_ifs
    · exact hsp.1
    · rw [ih, ih, hsp.1, hsp.2.1]

/-- Output array of `binaryQuickSortPrunedCostFuel` equals `binaryQuickSortFuel`. -/
theorem binaryQuickSortPrunedCostFuel_fst {w : ℕ} (fuel : ℕ) (a : Array (BitVec w)) (m : BitVec w)
    (ps pe : ℕ) (asc : Bool) :
    (binaryQuickSortPrunedCostFuel fuel a m ps pe asc).1 =
      binaryQuickSortFuel fuel a m ps pe asc := by
  rw [← binaryQuickSortPrunedFuel_eq]
  induction fuel generalizing a m ps pe with
  | zero => rfl
  | succ f ih =>
    dsimp only [binaryQuickSortPrunedCostFuel]
    rw [binaryQuickSortPrunedFuel_succ]
    dsimp only
    split_ifs
    · rfl
    · exact (singlePassBSortCost_spec a m ps pe asc).1
    · have hsp := singlePassBSortCost_spec a m ps pe asc
      rw [ih, ih, hsp.1, hsp.2.1]

/-- Output array of `binaryQuickSortCost` equals `binaryQuickSort`. -/
private theorem binaryQuickSortCost_fst {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    (ps pe : ℕ) (asc : Bool) :
    (binaryQuickSortCost a m ps pe asc).1 = binaryQuickSort a m ps pe asc :=
  binaryQuickSortCostFuel_fst w a m ps pe asc

/-- Output array of `binaryQuickSortPrunedCost` equals `binaryQuickSort`. -/
private theorem binaryQuickSortPrunedCost_fst {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    (ps pe : ℕ) (asc : Bool) :
    (binaryQuickSortPrunedCost a m ps pe asc).1 = binaryQuickSort a m ps pe asc :=
  binaryQuickSortPrunedCostFuel_fst w a m ps pe asc

/-- Output fidelity of `bsortSignedCost` and `bsortSignedPrunedCost`. -/
theorem bsortSignedCost_fst {w : ℕ} (hw : 1 ≤ w) (a : Array (BitVec w)) (asc : Bool) :
    (bsortSignedCost a asc).1 = bsortSigned a asc ∧
    (bsortSignedPrunedCost a asc).1 = bsortSigned a asc := by
  have hw0 : w ≠ 0 := by omega
  have hsp := singlePassBSortCost_spec a ((1 : BitVec w) <<< (w - 1)) 0 a.size (!asc)
  constructor
  · unfold bsortSignedCost
    simp only [hw0, ↓reduceIte]
    split_ifs with hm'
    · have hm0 : ((1 : BitVec w) <<< (w - 1)) >>> 1 = 0 := by simpa [beq_iff_eq] using hm'
      rw [bsortSigned_of_mask_zero a asc hm0, hsp.1]
    · have hw2 : 2 ≤ w := by
        by_contra hlt
        have hw1 : w = 1 := by omega
        subst hw1
        exact hm' (by simp)
      have hshift : ((1 : BitVec w) <<< (w - 1)) >>> 1 = (1 : BitVec w) <<< (w - 2) := by
        have heq : w - 1 = (w - 2) + 1 := by omega
        rw [heq]; exact bitVec_one_shiftLeft_ushiftRight (by omega)
      rw [bsortSigned_of_two_le hw2 a asc]
      simp only [binaryQuickSortCost_fst, hshift, hsp.1, hsp.2.1]
  · unfold bsortSignedPrunedCost
    simp only [hw0, ↓reduceIte]
    split_ifs with hsz hm'
    · rw [bsortSigned_of_subsingleton a asc hsz]
    · have hm0 : ((1 : BitVec w) <<< (w - 1)) >>> 1 = 0 := by simpa [beq_iff_eq] using hm'
      rw [bsortSigned_of_mask_zero a asc hm0, hsp.1]
    · have hw2 : 2 ≤ w := by
        by_contra hlt
        have hw1 : w = 1 := by omega
        subst hw1
        exact hm' (by simp)
      have hshift : ((1 : BitVec w) <<< (w - 1)) >>> 1 = (1 : BitVec w) <<< (w - 2) := by
        have heq : w - 1 = (w - 2) + 1 := by omega
        rw [heq]; exact bitVec_one_shiftLeft_ushiftRight (by omega)
      rw [bsortSigned_of_two_le hw2 a asc]
      simp only [binaryQuickSortPrunedCost_fst, hshift, hsp.1, hsp.2.1]

/-- Output fidelity of `bsortFloatCost` and `bsortFloatPrunedCost`. -/
theorem bsortFloatCost_fst {we wm : ℕ} (a : Array (BitVec (we + wm + 1))) (asc : Bool) :
    (bsortFloatCost a asc).1 = bsortFloat a asc ∧
    (bsortFloatPrunedCost a asc).1 = bsortFloat a asc := by
  have hsp := singlePassBSortCost_spec a ((1 : BitVec (we + wm + 1)) <<< (we + wm)) 0 a.size (!asc)
  constructor
  · unfold bsortFloatCost
    dsimp only
    split_ifs with hm'
    · have hm0 : ((1 : BitVec (we + wm + 1)) <<< (we + wm)) >>> 1 = 0 := by
        simpa [beq_iff_eq] using hm'
      rw [bsortFloat_of_mask_zero a asc hm0, hsp.1]
    · have hw1 : 1 ≤ we + wm := by
        by_contra hlt
        have hwe0 : we = 0 := by omega
        have hwm0 : wm = 0 := by omega
        subst hwe0; subst hwm0
        exact hm' (by simp)
      have hshift : ((1 : BitVec (we + wm + 1)) <<< (we + wm)) >>> 1 =
          (1 : BitVec (we + wm + 1)) <<< (we + wm - 1) := by
        have heq : we + wm = (we + wm - 1) + 1 := by omega
        rw [heq]; exact bitVec_one_shiftLeft_ushiftRight (by omega)
      rw [bsortFloat_of_two_le hw1 a asc]
      simp only [binaryQuickSortCost_fst, hshift, hsp.1, hsp.2.1]
  · unfold bsortFloatPrunedCost
    dsimp only
    split_ifs with hsz hm'
    · rw [bsortFloat_of_subsingleton a asc hsz]
    · have hm0 : ((1 : BitVec (we + wm + 1)) <<< (we + wm)) >>> 1 = 0 := by
        simpa [beq_iff_eq] using hm'
      rw [bsortFloat_of_mask_zero a asc hm0, hsp.1]
    · have hw1 : 1 ≤ we + wm := by
        by_contra hlt
        have hwe0 : we = 0 := by omega
        have hwm0 : wm = 0 := by omega
        subst hwe0; subst hwm0
        exact hm' (by simp)
      have hshift : ((1 : BitVec (we + wm + 1)) <<< (we + wm)) >>> 1 =
          (1 : BitVec (we + wm + 1)) <<< (we + wm - 1) := by
        have heq : we + wm = (we + wm - 1) + 1 := by omega
        rw [heq]; exact bitVec_one_shiftLeft_ushiftRight (by omega)
      rw [bsortFloat_of_two_le hw1 a asc]
      simp only [binaryQuickSortPrunedCost_fst, hshift, hsp.1, hsp.2.1]

/-- Exact cost characterization of literal (unpruned) `binaryQuickSortCostFuel` on a single-bit
mask `m = 1 <<< b` with `b < w` and `b < fuel`:
- `inspections = (pe - ps) * (b + 1)`
- `swaps ≤ (pe - ps) * (b + 1)`
- `calls = 2 ^ (b + 1) - 1`
- `maxDepth = b + 1`. -/
theorem binaryQuickSortCostFuel_exact {w b fuel : ℕ} (hb : b < w) (hf : b < fuel)
    (a : Array (BitVec w)) {ps pe : ℕ} (asc : Bool) (hps : ps ≤ pe) (hpe : pe ≤ a.size) :
    let c := (binaryQuickSortCostFuel fuel a ((1 : BitVec w) <<< b) ps pe asc).2
    c.inspections = (pe - ps) * (b + 1) ∧
    c.swaps ≤ (pe - ps) * (b + 1) ∧
    c.calls = 2 ^ (b + 1) - 1 ∧
    c.maxDepth = b + 1 := by
  induction b generalizing fuel a ps pe with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [binaryQuickSortCostFuel]
      have h0 : (((1 : BitVec w) <<< 0) >>> 1 == 0) = true := by
        rw [BitVec.shiftLeft_zero, bitVec_one_ushiftRight_eq_zero]; rfl
      simp only [h0, ↓reduceIte]
      have hsp := singlePassBSortCost_spec a ((1 : BitVec w) <<< 0) ps pe asc
      refine ⟨by rw [hsp.2.2.1]; omega, by have := hsp.2.2.2.1; omega, hsp.2.2.2.2.1,
        hsp.2.2.2.2.2⟩
  | succ b ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [binaryQuickSortCostFuel]
      have hshift : ((1 : BitVec w) <<< (b + 1)) >>> 1 = (1 : BitVec w) <<< b :=
        bitVec_one_shiftLeft_ushiftRight hb
      have hne : ((1 : BitVec w) <<< b) ≠ 0 := bitVec_one_shiftLeft_ne_zero (by omega)
      have hbeq : (((1 : BitVec w) <<< b) == 0) = false := beq_false_of_ne hne
      simp only [hshift, hbeq, Bool.false_eq_true, ↓reduceIte]
      set r := singlePassBSortCost a ((1 : BitVec w) <<< (b + 1)) ps pe asc
      have hsp := singlePassBSortCost_spec a ((1 : BitVec w) <<< (b + 1)) ps pe asc
      have hsz : r.1.size = a.size := by
        rw [hsp.1]; exact singlePassBSort_size a _ asc hps hpe
      have hbnd : ps ≤ r.2.1 ∧ r.2.1 ≤ pe := by
        rw [hsp.2.1]; exact singlePassBSort_bounds a _ asc hps hpe
      set r₁ := binaryQuickSortCostFuel f r.1 ((1 : BitVec w) <<< b) ps r.2.1 asc
      have hsz₁ : r₁.1.size = a.size := by
        have hfst : r₁.1 = binaryQuickSortFuel f r.1 ((1 : BitVec w) <<< b) ps r.2.1 asc :=
          binaryQuickSortCostFuel_fst f r.1 _ ps r.2.1 asc
        have hlt_m : ((1 : BitVec w) <<< b).toNat < 2 ^ f := by
          rw [bitVec_one_shiftLeft_toNat (by omega)]
          exact Nat.pow_lt_pow_right (by omega) (by omega)
        have heq : binaryQuickSortFuel f r.1 ((1 : BitVec w) <<< b) ps r.2.1 asc =
            binaryQuickSort r.1 ((1 : BitVec w) <<< b) ps r.2.1 asc :=
          binaryQuickSortFuel_eq_of_lt_two_pow _ _ _ _ _ hlt_m ((1 : BitVec w) <<< b).isLt
        rw [hfst, heq, binaryQuickSort_size r.1 _ asc hbnd.1 (by omega), hsz]
      have h1 := ih (fuel := f) (by omega) (by omega) r.1 hbnd.1 (by omega)
      have h2 := ih (fuel := f) (by omega) (by omega) r₁.1 hbnd.2 (by omega)
      set r₂ := binaryQuickSortCostFuel f r₁.1 ((1 : BitVec w) <<< b) r.2.1 pe asc
      have h0_insp : r.2.2.inspections = pe - ps := hsp.2.2.1
      have h0_sw : r.2.2.swaps ≤ pe - ps := hsp.2.2.2.1
      have h0_c : r.2.2.calls = 1 := hsp.2.2.2.2.1
      have h1_insp : r₁.2.inspections = (r.2.1 - ps) * (b + 1) := h1.1
      have h1_sw : r₁.2.swaps ≤ (r.2.1 - ps) * (b + 1) := h1.2.1
      have h1_c : r₁.2.calls = 2 ^ (b + 1) - 1 := h1.2.2.1
      have h1_d : r₁.2.maxDepth = b + 1 := h1.2.2.2
      have h2_insp : r₂.2.inspections = (pe - r.2.1) * (b + 1) := h2.1
      have h2_sw : r₂.2.swaps ≤ (pe - r.2.1) * (b + 1) := h2.2.1
      have h2_c : r₂.2.calls = 2 ^ (b + 1) - 1 := h2.2.2.1
      have h2_d : r₂.2.maxDepth = b + 1 := h2.2.2.2
      have hpow_pos : 1 ≤ 2 ^ (b + 1) := Nat.one_le_two_pow
      have hpow_succ : 2 ^ (b + 1 + 1) = 2 ^ (b + 1) * 2 := Nat.pow_succ 2 (b + 1)
      have hsplit : (r.2.1 - ps) + (pe - r.2.1) = pe - ps := by omega
      have hdist : (r.2.1 - ps) * (b + 1) + (pe - r.2.1) * (b + 1) = (pe - ps) * (b + 1) := by
        rw [← Nat.add_mul, hsplit]
      have hmul : (pe - ps) * (b + 1 + 1) = (pe - ps) + (pe - ps) * (b + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [ExecCost.combineBranch]; omega
      · dsimp only [ExecCost.combineBranch]; omega
      · dsimp only [ExecCost.combineBranch]; omega
      · dsimp only [ExecCost.combineBranch]
        rw [h1_d, h2_d, max_self]
        omega

/-- Exact literal cost characterization of `bsortSignedCost` for `w ≥ 1`:
- `inspections = a.size * w` (matching `main.tex:828-835`),
- `swaps ≤ a.size * w`,
- `calls = 2 ^ w - 1` (exponential in `w` without empty/singleton pruning),
- `maxDepth = w`. -/
theorem bsortSignedCost_literal_exact {w : ℕ} (hw : 1 ≤ w) (a : Array (BitVec w)) (asc : Bool) :
    let c := (bsortSignedCost a asc).2
    c.inspections = a.size * w ∧
    c.swaps ≤ a.size * w ∧
    c.calls = 2 ^ w - 1 ∧
    c.maxDepth = w := by
  have hw0 : w ≠ 0 := by omega
  unfold bsortSignedCost
  simp only [hw0, ↓reduceIte]
  by_cases hw1 : w = 1
  · subst hw1
    have h0 : (((1 : BitVec 1) <<< 0) >>> 1 == 0) = true := by simp
    simp only [Nat.sub_self, h0, ↓reduceIte]
    have hsp := singlePassBSortCost_spec a ((1 : BitVec 1) <<< 0) 0 a.size (!asc)
    refine ⟨by rw [hsp.2.2.1]; omega, by have := hsp.2.2.2.1; omega, hsp.2.2.2.2.1,
      hsp.2.2.2.2.2⟩
  · have hw2 : 2 ≤ w := by omega
    have hshift : ((1 : BitVec w) <<< (w - 1)) >>> 1 = (1 : BitVec w) <<< (w - 2) := by
      have heq : w - 1 = (w - 2) + 1 := by omega
      rw [heq]; exact bitVec_one_shiftLeft_ushiftRight (by omega)
    have hne : ((1 : BitVec w) <<< (w - 2)) ≠ 0 := bitVec_one_shiftLeft_ne_zero (by omega)
    have hbeq : (((1 : BitVec w) <<< (w - 2)) == 0) = false := beq_false_of_ne hne
    simp only [hshift, hbeq, Bool.false_eq_true, ↓reduceIte]
    set r := singlePassBSortCost a ((1 : BitVec w) <<< (w - 1)) 0 a.size (!asc)
    have hsp := singlePassBSortCost_spec a ((1 : BitVec w) <<< (w - 1)) 0 a.size (!asc)
    have hsz : r.1.size = a.size := by
      rw [hsp.1]; exact singlePassBSort_size a _ (!asc) (Nat.zero_le _) (Nat.le_refl _)
    have hbnd : 0 ≤ r.2.1 ∧ r.2.1 ≤ a.size := by
      rw [hsp.2.1]; exact singlePassBSort_bounds a _ (!asc) (Nat.zero_le _) (Nat.le_refl _)
    set r₁ := binaryQuickSortCost r.1 ((1 : BitVec w) <<< (w - 2)) 0 r.2.1 asc
    have hsz₁ : r₁.1.size = a.size := by
      have hfst : r₁.1 = binaryQuickSort r.1 ((1 : BitVec w) <<< (w - 2)) 0 r.2.1 asc :=
        binaryQuickSortCostFuel_fst w r.1 _ 0 r.2.1 asc
      rw [hfst, binaryQuickSort_size r.1 _ asc hbnd.1 (by omega), hsz]
    have h1 := binaryQuickSortCostFuel_exact (b := w - 2) (fuel := w) (by omega) (by omega)
      r.1 asc hbnd.1 (by omega)
    have h2 := binaryQuickSortCostFuel_exact (b := w - 2) (fuel := w) (by omega) (by omega)
      r₁.1 asc hbnd.2 (by omega)
    set r₂ := binaryQuickSortCost r₁.1 ((1 : BitVec w) <<< (w - 2)) r.2.1 a.size asc
    have hw_sub : (w - 2) + 1 = w - 1 := by omega
    have h0_insp : r.2.2.inspections = a.size := by rw [hsp.2.2.1]; omega
    have h0_sw : r.2.2.swaps ≤ a.size := by have := hsp.2.2.2.1; omega
    have h0_c : r.2.2.calls = 1 := hsp.2.2.2.2.1
    have h1_insp : r₁.2.inspections = r.2.1 * (w - 1) := by
      have := h1.1; rw [Nat.sub_zero, hw_sub] at this; exact this
    have h1_sw : r₁.2.swaps ≤ r.2.1 * (w - 1) := by
      have := h1.2.1; rw [Nat.sub_zero, hw_sub] at this; exact this
    have h1_c : r₁.2.calls = 2 ^ (w - 1) - 1 := by
      have := h1.2.2.1; rw [hw_sub] at this; exact this
    have h1_d : r₁.2.maxDepth = w - 1 := by
      have := h1.2.2.2; rw [hw_sub] at this; exact this
    have h2_insp : r₂.2.inspections = (a.size - r.2.1) * (w - 1) := by
      have := h2.1; rw [hw_sub] at this; exact this
    have h2_sw : r₂.2.swaps ≤ (a.size - r.2.1) * (w - 1) := by
      have := h2.2.1; rw [hw_sub] at this; exact this
    have h2_c : r₂.2.calls = 2 ^ (w - 1) - 1 := by
      have := h2.2.2.1; rw [hw_sub] at this; exact this
    have h2_d : r₂.2.maxDepth = w - 1 := by
      have := h2.2.2.2; rw [hw_sub] at this; exact this
    have hpow_pos : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
    have hpow_eq : 2 ^ w = 2 ^ (w - 1) * 2 := by
      conv_lhs => rw [show w = (w - 1) + 1 by omega]
      exact Nat.pow_succ 2 (w - 1)
    have hdist : r.2.1 * (w - 1) + (a.size - r.2.1) * (w - 1) = a.size * (w - 1) := by
      rw [← Nat.add_mul]; congr 1; omega
    have hmul : a.size * w = a.size + a.size * (w - 1) := by
      have hw_eq : 1 + (w - 1) = w := by omega
      calc a.size * w = a.size * (1 + (w - 1)) := congrArg (a.size * ·) hw_eq.symm
        _ = a.size + a.size * (w - 1) := by rw [Nat.mul_add, Nat.mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [ExecCost.combineBranch]; omega
    · dsimp only [ExecCost.combineBranch]; omega
    · dsimp only [ExecCost.combineBranch]; omega
    · dsimp only [ExecCost.combineBranch]
      rw [h1_d, h2_d, max_self]
      omega

/-- **Counterexample to joint `O(nw)` recursive-call count for unpruned pseudocode
(`alg:binary-quicksort`, `main.tex:237-254`)**: for every constant `C : ℕ`, there exists a word
width `w ≥ 1` and a 1-element array `a : Array (BitVec w)` whose unpruned call count
`2^w - 1` strictly exceeds `C * a.size * w`. -/
theorem bsortSignedCost_literal_not_bigO_nw (C : ℕ) :
    ∃ (w : ℕ) (_hw : 1 ≤ w) (a : Array (BitVec w)),
      a.size = 1 ∧ C * a.size * w < (bsortSignedCost a true).2.calls := by
  -- Use `k * k < 2 ^ k` for all `k ≥ 5` (`5^2 = 25 < 32 = 2^5`)
  have hexp : ∀ k : ℕ, 5 ≤ k → k * k < 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm5 : m < 5
      · have hm4 : m = 4 := by omega
        subst hm4; norm_num
      · have hih := ih (by omega)
        have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
        have hsq : (m + 1) * (m + 1) ≤ 2 * (m * m) := by nlinarith
        omega
  let w := max 5 (C + 1)
  have hw1 : 1 ≤ w := by omega
  have hgt : w * w < 2 ^ w := hexp w (by omega)
  refine ⟨w, hw1, #[0], rfl, ?_⟩
  have hcalls := (bsortSignedCost_literal_exact hw1 (#[0] : Array (BitVec w)) true).2.2.1
  rw [hcalls]
  have hcw : C * 1 * w + 1 ≤ w * w := by
    have h1 : (C + 1) * w ≤ w * w := Nat.mul_le_mul_right w (by omega)
    have h2 : (C + 1) * w = C * w + w := by rw [Nat.add_mul, Nat.one_mul]
    have h3 : C * 1 * w = C * w := by simp
    omega
  change C * 1 * w < 2 ^ w - 1
  omega

/-- Sharp inductive bounds for pruned `binaryQuickSortPrunedCostFuel` on a single-bit mask
`m = 1 <<< b` (`b < w`, `b < fuel`):
- `inspections ≤ (pe - ps) * (b + 1)`
- `swaps ≤ inspections`
- `calls ≤ if pe - ps ≤ 1 then 1 else (pe - ps) * (b + 1)`
- `maxDepth ≤ b + 1`. -/
theorem binaryQuickSortPrunedCostFuel_bounds {w b fuel : ℕ} (hb : b < w) (hf : b < fuel)
    (a : Array (BitVec w)) {ps pe : ℕ} (asc : Bool) (hps : ps ≤ pe) (hpe : pe ≤ a.size) :
    let c := (binaryQuickSortPrunedCostFuel fuel a ((1 : BitVec w) <<< b) ps pe asc).2
    c.inspections ≤ (pe - ps) * (b + 1) ∧
    c.swaps ≤ c.inspections ∧
    c.calls ≤ (if pe - ps ≤ 1 then 1 else (pe - ps) * (b + 1)) ∧
    c.maxDepth ≤ b + 1 := by
  induction b generalizing fuel a ps pe with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [binaryQuickSortPrunedCostFuel]
      by_cases hsub : pe ≤ ps + 1
      · simp only [hsub, ↓reduceIte]
        have hle1 : pe - ps ≤ 1 := by omega
        simp only [hle1, ↓reduceIte]
        exact ⟨Nat.zero_le _, Nat.le_refl 0, Nat.le_refl 1, Nat.le_refl 1⟩
      · have h0 : (((1 : BitVec w) <<< 0) >>> 1 == 0) = true := by
          rw [BitVec.shiftLeft_zero, bitVec_one_ushiftRight_eq_zero]; rfl
        simp only [hsub, h0, ↓reduceIte]
        have hsp := singlePassBSortCost_spec a ((1 : BitVec w) <<< 0) ps pe asc
        have hnot1 : ¬ pe - ps ≤ 1 := by omega
        simp only [hnot1, ↓reduceIte]
        refine ⟨by rw [hsp.2.2.1]; omega, ?_, by rw [hsp.2.2.2.2.1]; omega,
          by rw [hsp.2.2.2.2.2]⟩
        rw [hsp.2.2.1]; exact hsp.2.2.2.1
  | succ b ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [binaryQuickSortPrunedCostFuel]
      by_cases hsub : pe ≤ ps + 1
      · simp only [hsub, ↓reduceIte]
        have hle1 : pe - ps ≤ 1 := by omega
        simp only [hle1, ↓reduceIte]
        exact ⟨Nat.zero_le _, Nat.le_refl 0, Nat.le_refl 1, by omega⟩
      · have hnot1 : ¬ pe - ps ≤ 1 := by omega
        have hshift : ((1 : BitVec w) <<< (b + 1)) >>> 1 = (1 : BitVec w) <<< b :=
          bitVec_one_shiftLeft_ushiftRight hb
        have hne : ((1 : BitVec w) <<< b) ≠ 0 := bitVec_one_shiftLeft_ne_zero (by omega)
        have hbeq : (((1 : BitVec w) <<< b) == 0) = false := beq_false_of_ne hne
        simp only [hsub, hshift, hbeq, Bool.false_eq_true, ↓reduceIte, hnot1]
        set r := singlePassBSortCost a ((1 : BitVec w) <<< (b + 1)) ps pe asc
        have hsp := singlePassBSortCost_spec a ((1 : BitVec w) <<< (b + 1)) ps pe asc
        have hsz : r.1.size = a.size := by
          rw [hsp.1]; exact singlePassBSort_size a _ asc hps hpe
        have hbnd : ps ≤ r.2.1 ∧ r.2.1 ≤ pe := by
          rw [hsp.2.1]; exact singlePassBSort_bounds a _ asc hps hpe
        set r₁ := binaryQuickSortPrunedCostFuel f r.1 ((1 : BitVec w) <<< b) ps r.2.1 asc
        have hsz₁ : r₁.1.size = a.size := by
          have hfst : r₁.1 = binaryQuickSortFuel f r.1 ((1 : BitVec w) <<< b) ps r.2.1 asc :=
            binaryQuickSortPrunedCostFuel_fst f r.1 _ ps r.2.1 asc
          have hlt_m : ((1 : BitVec w) <<< b).toNat < 2 ^ f := by
            rw [bitVec_one_shiftLeft_toNat (by omega)]
            exact Nat.pow_lt_pow_right (by omega) (by omega)
          have heq : binaryQuickSortFuel f r.1 ((1 : BitVec w) <<< b) ps r.2.1 asc =
              binaryQuickSort r.1 ((1 : BitVec w) <<< b) ps r.2.1 asc :=
            binaryQuickSortFuel_eq_of_lt_two_pow _ _ _ _ _ hlt_m ((1 : BitVec w) <<< b).isLt
          rw [hfst, heq, binaryQuickSort_size r.1 _ asc hbnd.1 (by omega), hsz]
        have h1 := ih (fuel := f) (by omega) (by omega) r.1 hbnd.1 (by omega)
        have h2 := ih (fuel := f) (by omega) (by omega) r₁.1 hbnd.2 (by omega)
        set r₂ := binaryQuickSortPrunedCostFuel f r₁.1 ((1 : BitVec w) <<< b) r.2.1 pe asc
        set L := pe - ps
        set L₁ := r.2.1 - ps
        set L₂ := pe - r.2.1
        have h0_insp : r.2.2.inspections = L := hsp.2.2.1
        have h0_sw : r.2.2.swaps ≤ L := hsp.2.2.2.1
        have h0_c : r.2.2.calls = 1 := hsp.2.2.2.2.1
        have h1_insp : r₁.2.inspections ≤ L₁ * (b + 1) := h1.1
        have h1_sw : r₁.2.swaps ≤ r₁.2.inspections := h1.2.1
        have h1_c : r₁.2.calls ≤ (if L₁ ≤ 1 then 1 else L₁ * (b + 1)) := h1.2.2.1
        have h1_d : r₁.2.maxDepth ≤ b + 1 := h1.2.2.2
        have h2_insp : r₂.2.inspections ≤ L₂ * (b + 1) := h2.1
        have h2_sw : r₂.2.swaps ≤ r₂.2.inspections := h2.2.1
        have h2_c : r₂.2.calls ≤ (if L₂ ≤ 1 then 1 else L₂ * (b + 1)) := h2.2.2.1
        have h2_d : r₂.2.maxDepth ≤ b + 1 := h2.2.2.2
        have hL_split : L₁ + L₂ = L := by omega
        have hL_ge2 : 2 ≤ L := by omega
        have hdist : L₁ * (b + 1) + L₂ * (b + 1) = L * (b + 1) := by
          rw [← Nat.add_mul, hL_split]
        have hmul : L * (b + 1 + 1) = L + L * (b + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only [ExecCost.combineBranch]; omega
        · dsimp only [ExecCost.combineBranch]; omega
        · -- Core call-count inductive step: `1 + c₁ + c₂ ≤ L * (b + 1 + 1)` in all 4 cases!
          dsimp only [ExecCost.combineBranch]
          by_cases hL1 : L₁ ≤ 1 <;> by_cases hL2 : L₂ ≤ 1
          · simp only [hL1, hL2, ↓reduceIte] at h1_c h2_c
            have hL_eq2 : L = 2 := by omega
            have h4 : 4 ≤ L * (b + 1 + 1) := by rw [hL_eq2]; omega
            omega
          · simp only [hL1, hL2, ↓reduceIte] at h1_c h2_c
            have hle : L₂ * (b + 1) ≤ L * (b + 1) := Nat.mul_le_mul_right (b + 1) (by omega)
            omega
          · simp only [hL1, hL2, ↓reduceIte] at h1_c h2_c
            have hle : L₁ * (b + 1) ≤ L * (b + 1) := Nat.mul_le_mul_right (b + 1) (by omega)
            omega
          · simp only [hL1, hL2, ↓reduceIte] at h1_c h2_c
            omega
        · dsimp only [ExecCost.combineBranch]; omega

/-- Helper combining the top-level sign pass and two pruned sub-calls for `bsortSignedPrunedCost`
and `bsortFloatPrunedCost`. -/
private theorem topLevel_pruned_bounds {w : ℕ} (hw : 1 ≤ w) (a : Array (BitVec w))
    (asc₀ asc₁ asc₂ : Bool) :
    let m : BitVec w := (1 : BitVec w) <<< (w - 1)
    let c : ExecCost :=
      (if a.size ≤ 1 then (a, { inspections := 0, swaps := 0, calls := 1, maxDepth := 1 })
      else
        let r := singlePassBSortCost a m 0 a.size asc₀
        let m' := m >>> 1
        if m' == 0 then (r.1, r.2.2)
        else
          let r₁ := binaryQuickSortPrunedCost r.1 m' 0 r.2.1 asc₁
          let r₂ := binaryQuickSortPrunedCost r₁.1 m' r.2.1 a.size asc₂
          (r₂.1, ExecCost.combineBranch r.2.2 r₁.2 r₂.2)).2
    c.inspections ≤ a.size * w ∧ c.swaps ≤ a.size * w ∧
    c.calls ≤ (if a.size ≤ 1 then 1 else a.size * w) ∧
    c.totalOps ≤ 3 * a.size * w + 1 ∧ c.maxDepth ≤ w := by
  dsimp only
  by_cases hsz1 : a.size ≤ 1
  · simp only [hsz1, ↓reduceIte, ExecCost.totalOps]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.le_refl 1, by omega, hw⟩
  · simp only [hsz1, ↓reduceIte]
    by_cases hw1 : w = 1
    · subst hw1
      have h0 : (((1 : BitVec 1) <<< 0) >>> 1 == 0) = true := by simp
      simp only [Nat.sub_self, h0, ↓reduceIte]
      have hsp := singlePassBSortCost_spec a ((1 : BitVec 1) <<< 0) 0 a.size asc₀
      refine ⟨by rw [hsp.2.2.1]; omega, by have := hsp.2.2.2.1; omega,
        by rw [hsp.2.2.2.2.1]; omega, ?_, by rw [hsp.2.2.2.2.2]⟩
      unfold ExecCost.totalOps
      rw [hsp.2.2.1, hsp.2.2.2.2.1]
      have := hsp.2.2.2.1; omega
    · have hw2 : 2 ≤ w := by omega
      have hshift : ((1 : BitVec w) <<< (w - 1)) >>> 1 = (1 : BitVec w) <<< (w - 2) := by
        have heq : w - 1 = (w - 2) + 1 := by omega
        rw [heq]; exact bitVec_one_shiftLeft_ushiftRight (by omega)
      have hne : ((1 : BitVec w) <<< (w - 2)) ≠ 0 := bitVec_one_shiftLeft_ne_zero (by omega)
      have hbeq : (((1 : BitVec w) <<< (w - 2)) == 0) = false := beq_false_of_ne hne
      simp only [hshift, hbeq, Bool.false_eq_true, ↓reduceIte]
      set r := singlePassBSortCost a ((1 : BitVec w) <<< (w - 1)) 0 a.size asc₀
      have hsp := singlePassBSortCost_spec a ((1 : BitVec w) <<< (w - 1)) 0 a.size asc₀
      have hsz : r.1.size = a.size := by
        rw [hsp.1]; exact singlePassBSort_size a _ asc₀ (Nat.zero_le _) (Nat.le_refl _)
      have hbnd : 0 ≤ r.2.1 ∧ r.2.1 ≤ a.size := by
        rw [hsp.2.1]; exact singlePassBSort_bounds a _ asc₀ (Nat.zero_le _) (Nat.le_refl _)
      set r₁ := binaryQuickSortPrunedCost r.1 ((1 : BitVec w) <<< (w - 2)) 0 r.2.1 asc₁
      have hsz₁ : r₁.1.size = a.size := by
        have hfst : r₁.1 = binaryQuickSort r.1 ((1 : BitVec w) <<< (w - 2)) 0 r.2.1 asc₁ :=
          binaryQuickSortPrunedCostFuel_fst w r.1 _ 0 r.2.1 asc₁
        rw [hfst, binaryQuickSort_size r.1 _ asc₁ hbnd.1 (by omega), hsz]
      have h1 := binaryQuickSortPrunedCostFuel_bounds (b := w - 2) (fuel := w) (by omega)
        (by omega) r.1 asc₁ hbnd.1 (by omega)
      have h2 := binaryQuickSortPrunedCostFuel_bounds (b := w - 2) (fuel := w) (by omega)
        (by omega) r₁.1 asc₂ hbnd.2 (by omega)
      set r₂ := binaryQuickSortPrunedCost r₁.1 ((1 : BitVec w) <<< (w - 2)) r.2.1 a.size asc₂
      set L := a.size
      set L₁ := r.2.1
      set L₂ := a.size - r.2.1
      have hw_sub : (w - 2) + 1 = w - 1 := by omega
      have h0_insp : r.2.2.inspections = L := by rw [hsp.2.2.1]; omega
      have h0_sw : r.2.2.swaps ≤ L := by have := hsp.2.2.2.1; omega
      have h0_c : r.2.2.calls = 1 := hsp.2.2.2.2.1
      have h1_insp : r₁.2.inspections ≤ L₁ * (w - 1) := by
        have := h1.1; rw [Nat.sub_zero, hw_sub] at this; exact this
      have h1_sw : r₁.2.swaps ≤ r₁.2.inspections := h1.2.1
      have h1_c : r₁.2.calls ≤ (if L₁ ≤ 1 then 1 else L₁ * (w - 1)) := by
        have := h1.2.2.1; rw [Nat.sub_zero, hw_sub] at this; exact this
      have h1_d : r₁.2.maxDepth ≤ w - 1 := by
        have := h1.2.2.2; rw [hw_sub] at this; exact this
      have h2_insp : r₂.2.inspections ≤ L₂ * (w - 1) := by
        have := h2.1; rw [hw_sub] at this; exact this
      have h2_sw : r₂.2.swaps ≤ r₂.2.inspections := h2.2.1
      have h2_c : r₂.2.calls ≤ (if L₂ ≤ 1 then 1 else L₂ * (w - 1)) := by
        have := h2.2.2.1; rw [hw_sub] at this; exact this
      have h2_d : r₂.2.maxDepth ≤ w - 1 := by
        have := h2.2.2.2; rw [hw_sub] at this; exact this
      have hL_split : L₁ + L₂ = L := by omega
      have hdist : L₁ * (w - 1) + L₂ * (w - 1) = L * (w - 1) := by
        rw [← Nat.add_mul, hL_split]
      have hmul : L * w = L + L * (w - 1) := by
        have hw_eq : 1 + (w - 1) = w := by omega
        calc L * w = L * (1 + (w - 1)) := congrArg (L * ·) hw_eq.symm
          _ = L + L * (w - 1) := by rw [Nat.mul_add, Nat.mul_one]
      have h3mul : 3 * L * w = 3 * (L * w) := Nat.mul_assoc 3 L w
      have hinsp : (ExecCost.combineBranch r.2.2 r₁.2 r₂.2).inspections ≤ L * w := by
        dsimp only [ExecCost.combineBranch]; omega
      have hswaps : (ExecCost.combineBranch r.2.2 r₁.2 r₂.2).swaps ≤ L * w := by
        dsimp only [ExecCost.combineBranch]; omega
      have hcalls : (ExecCost.combineBranch r.2.2 r₁.2 r₂.2).calls ≤ L * w := by
        dsimp only [ExecCost.combineBranch]
        by_cases hL1 : L₁ ≤ 1 <;> by_cases hL2 : L₂ ≤ 1
        · simp only [hL1, hL2, ↓reduceIte] at h1_c h2_c
          have hL_eq2 : L = 2 := by omega
          have h4 : 4 ≤ L * w := by rw [hL_eq2]; omega
          omega
        · simp only [hL1, hL2, ↓reduceIte] at h1_c h2_c
          have hle : L₂ * (w - 1) ≤ L * (w - 1) := Nat.mul_le_mul_right (w - 1) (by omega)
          omega
        · simp only [hL1, hL2, ↓reduceIte] at h1_c h2_c
          have hle : L₁ * (w - 1) ≤ L * (w - 1) := Nat.mul_le_mul_right (w - 1) (by omega)
          omega
        · simp only [hL1, hL2, ↓reduceIte] at h1_c h2_c
          omega
      have hdepth : (ExecCost.combineBranch r.2.2 r₁.2 r₂.2).maxDepth ≤ w := by
        dsimp only [ExecCost.combineBranch]; omega
      refine ⟨hinsp, hswaps, hcalls, ?_, hdepth⟩
      unfold ExecCost.totalOps
      omega

/-- Exact non-asymptotic bounds for `bsortSignedPrunedCost` (`w ≥ 1`):
`inspections ≤ n w`, `swaps ≤ n w`, `calls ≤ n w + 1`, `totalOps ≤ 3 n w + 1`, `maxDepth ≤ w`. -/
theorem bsortSignedPrunedCost_bounds {w : ℕ} (hw : 1 ≤ w) (a : Array (BitVec w)) (asc : Bool) :
    let c := (bsortSignedPrunedCost a asc).2
    c.inspections ≤ a.size * w ∧ c.swaps ≤ a.size * w ∧
    c.calls ≤ (if a.size ≤ 1 then 1 else a.size * w) ∧
    c.totalOps ≤ 3 * a.size * w + 1 ∧ c.maxDepth ≤ w := by
  have hw0 : w ≠ 0 := by omega
  have h := topLevel_pruned_bounds hw a (!asc) asc asc
  unfold bsortSignedPrunedCost
  simp only [hw0, ↓reduceIte]
  exact h

/-- Exact non-asymptotic bounds for `bsortFloatPrunedCost` (`w = we + wm + 1`):
`inspections ≤ n w`, `swaps ≤ n w`, `calls ≤ n w + 1`, `totalOps ≤ 3 n w + 1`, `maxDepth ≤ w`. -/
theorem bsortFloatPrunedCost_bounds {we wm : ℕ} (a : Array (BitVec (we + wm + 1))) (asc : Bool) :
    let w := we + wm + 1
    let c := (bsortFloatPrunedCost a asc).2
    c.inspections ≤ a.size * w ∧ c.swaps ≤ a.size * w ∧
    c.calls ≤ (if a.size ≤ 1 then 1 else a.size * w) ∧
    c.totalOps ≤ 3 * a.size * w + 1 ∧ c.maxDepth ≤ w := by
  exact topLevel_pruned_bounds (w := we + wm + 1) (by omega) a (!asc) false true

/-- Exact non-asymptotic bounds for `bsortUnsignedPrunedCost` (`w ≥ 1`). -/
theorem bsortUnsignedPrunedCost_bounds {w : ℕ} (hw : 1 ≤ w) (a : Array (BitVec w)) (asc : Bool) :
    let c := (bsortUnsignedPrunedCost a asc).2
    c.inspections ≤ a.size * w ∧ c.swaps ≤ a.size * w ∧
    c.calls ≤ (if a.size ≤ 1 then 1 else a.size * w) ∧
    c.totalOps ≤ 3 * a.size * w + 1 ∧ c.maxDepth ≤ w := by
  have h := binaryQuickSortPrunedCostFuel_bounds (b := w - 1) (fuel := w) (by omega) (by omega)
    a asc (Nat.zero_le _) (Nat.le_refl _)
  have hw_eq : w - 1 + 1 = w := by omega
  have h3mul : 3 * a.size * w = 3 * (a.size * w) := Nat.mul_assoc 3 a.size w
  rcases h with ⟨h1, h2, h3, h4⟩
  rw [Nat.sub_zero, hw_eq] at h1 h3
  rw [hw_eq] at h4
  refine ⟨h1, le_trans h2 h1, h3, ?_, h4⟩
  dsimp only [bsortUnsignedPrunedCost, binaryQuickSortPrunedCost]
  unfold ExecCost.totalOps
  split_ifs at h3 <;> omega

/-- **Theorem 4 (`theorem:bsort-runtime`, `main.tex:820-839`, joint `O(nw)` runtime)**:
for every family of input arrays `inputs n w` of length `n` and word size `w` and sort directions
`dirs n w`, the total primitive operation count of pruned `bsortSigned` is `O(n · w)` along
`Filter.atTop ×ˢ Filter.atTop`. -/
theorem theorem_bsort_runtime_isBigO
    (inputs : ∀ n w : ℕ, { a : Array (BitVec w) // a.size = n })
    (dirs : ℕ → ℕ → Bool) :
    (fun p : ℕ × ℕ => ((bsortSignedPrunedCost (inputs p.1 p.2).1 (dirs p.1 p.2)).2.totalOps : ℝ))
      =O[atTop ×ˢ atTop]
    (fun p : ℕ × ℕ => (p.1 : ℝ) * (p.2 : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨4, ?_⟩
  rw [Filter.eventually_prod_iff]
  refine ⟨fun n => 1 ≤ n, Filter.eventually_atTop.mpr ⟨1, fun _ h => h⟩,
    fun w => 1 ≤ w, Filter.eventually_atTop.mpr ⟨1, fun _ h => h⟩, ?_⟩
  intro n hn w hw
  have hb := (bsortSignedPrunedCost_bounds hw (inputs n w).1 (dirs n w)).2.2.2.1
  rw [(inputs n w).2] at hb
  have h3mul : 3 * n * w = 3 * (n * w) := Nat.mul_assoc 3 n w
  have h1 : 1 ≤ n * w := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hle : (bsortSignedPrunedCost (inputs n w).1 (dirs n w)).2.totalOps ≤ 4 * (n * w) := by omega
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hcast : ((bsortSignedPrunedCost (inputs n w).1 (dirs n w)).2.totalOps : ℝ) ≤
      4 * ((n : ℝ) * (w : ℝ)) := by
    exact_mod_cast hle
  linarith

/-- **Theorem 4 (`theorem:bsort-runtime`, `main.tex:838`, fixed word size)**: for any fixed word
size `w ≥ 1`, pruned `bsortSigned` runs in `O(n)` time along `Filter.atTop`. -/
theorem theorem_bsort_runtime_fixed_word_isBigO {w : ℕ} (hw : 1 ≤ w)
    (inputs : ∀ n : ℕ, { a : Array (BitVec w) // a.size = n })
    (dirs : ℕ → Bool) :
    (fun n : ℕ => ((bsortSignedPrunedCost (inputs n).1 (dirs n)).2.totalOps : ℝ))
      =O[atTop]
    (fun n : ℕ => (n : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨4 * (w : ℝ), Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hb := (bsortSignedPrunedCost_bounds hw (inputs n).1 (dirs n)).2.2.2.1
  rw [(inputs n).2] at hb
  have h3mul : 3 * n * w = 3 * (n * w) := Nat.mul_assoc 3 n w
  have h1 : 1 ≤ n * w := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hle : (bsortSignedPrunedCost (inputs n).1 (dirs n)).2.totalOps ≤ 4 * w * n := by
    have : 4 * w * n = 4 * (n * w) := by ring
    omega
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hcast : ((bsortSignedPrunedCost (inputs n).1 (dirs n)).2.totalOps : ℝ) ≤
      4 * (w : ℝ) * (n : ℝ) := by
    exact_mod_cast hle
  linarith

/-- **Theorem 4 for floating-point `bsortFloatPruned` (`theorem:bsort-runtime`)**: for any fixed
IEEE-754 format `(we, wm)` with word size `w = we + wm + 1`, `bsortFloatPruned` runs in `O(n)`
time (and total ops `≤ 3 * n * w + 1`). -/
theorem theorem_bsortFloat_runtime_isBigO {we wm : ℕ}
    (inputs : ∀ n : ℕ, { a : Array (BitVec (we + wm + 1)) // a.size = n })
    (dirs : ℕ → Bool) :
    (fun n : ℕ => ((bsortFloatPrunedCost (inputs n).1 (dirs n)).2.totalOps : ℝ))
      =O[atTop]
    (fun n : ℕ => (n : ℝ)) := by
  rw [isBigO_iff]
  let w : ℕ := we + wm + 1
  refine ⟨4 * (w : ℝ), Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hb := (bsortFloatPrunedCost_bounds (inputs n).1 (dirs n)).2.2.2.1
  rw [(inputs n).2] at hb
  change (bsortFloatPrunedCost (inputs n).1 (dirs n)).2.totalOps ≤ 3 * n * w + 1 at hb
  have h3mul : 3 * n * w = 3 * (n * w) := Nat.mul_assoc 3 n w
  have h1 : 1 ≤ n * w := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hle : (bsortFloatPrunedCost (inputs n).1 (dirs n)).2.totalOps ≤ 4 * w * n := by
    have : 4 * w * n = 4 * (n * w) := by ring
    omega
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hcast : ((bsortFloatPrunedCost (inputs n).1 (dirs n)).2.totalOps : ℝ) ≤
      4 * (w : ℝ) * (n : ℝ) := by
    exact_mod_cast hle
  linarith

/-- **Theorem 5 (`theorem:bsort-space`, `main.tex:842-856`, `O(w)` auxiliary space)**:
for every constant stack-frame size `frameWords : ℕ` and every input family `(inputs, dirs)`,
the auxiliary space consumed by `bsortSignedPruned` (and equally by literal `bsortSigned` and
`bsortFloatPruned`) is `O(w)` along `Filter.atTop ×ˢ Filter.atTop`, independent of `n`. -/
theorem theorem_bsort_space_isBigO (frameWords : ℕ)
    (inputs : ∀ n w : ℕ, { a : Array (BitVec w) // a.size = n })
    (dirs : ℕ → ℕ → Bool) :
    (fun p : ℕ × ℕ =>
      ((bsortSignedPrunedCost (inputs p.1 p.2).1 (dirs p.1 p.2)).2.auxSpace frameWords : ℝ))
      =O[atTop ×ˢ atTop]
    (fun p : ℕ × ℕ => (p.2 : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨(frameWords : ℝ), ?_⟩
  rw [Filter.eventually_prod_iff]
  refine ⟨fun _ => True, Filter.Eventually.of_forall (fun _ => trivial),
    fun w => 1 ≤ w, Filter.eventually_atTop.mpr ⟨1, fun _ h => h⟩, ?_⟩
  intro n _ w hw
  have hdepth := (bsortSignedPrunedCost_bounds hw (inputs n w).1 (dirs n w)).2.2.2.2
  have hsp : (bsortSignedPrunedCost (inputs n w).1 (dirs n w)).2.auxSpace frameWords ≤
      frameWords * w := Nat.mul_le_mul_left frameWords hdepth
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hsp

/-- **Theorem 5 for literal unpruned `bsortSigned` (`theorem:bsort-space`, `main.tex:842-856`)**:
even without empty/singleton pruning, peak recursion stack depth is exactly `w`, so auxiliary
space is `O(w)`. -/
theorem theorem_bsort_literal_space_isBigO (frameWords : ℕ)
    (inputs : ∀ n w : ℕ, { a : Array (BitVec w) // a.size = n })
    (dirs : ℕ → ℕ → Bool) :
    (fun p : ℕ × ℕ =>
      ((bsortSignedCost (inputs p.1 p.2).1 (dirs p.1 p.2)).2.auxSpace frameWords : ℝ))
      =O[atTop ×ˢ atTop]
    (fun p : ℕ × ℕ => (p.2 : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨(frameWords : ℝ), ?_⟩
  rw [Filter.eventually_prod_iff]
  refine ⟨fun _ => True, Filter.Eventually.of_forall (fun _ => trivial),
    fun w => 1 ≤ w, Filter.eventually_atTop.mpr ⟨1, fun _ h => h⟩, ?_⟩
  intro n _ w hw
  have hdepth := (bsortSignedCost_literal_exact hw (inputs n w).1 (dirs n w)).2.2.2
  have hsp : (bsortSignedCost (inputs n w).1 (dirs n w)).2.auxSpace frameWords =
      frameWords * w := by
    simp [ExecCost.auxSpace, hdepth]
  rw [hsp, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  push_cast
  exact le_refl _

/-- **Section 4.2 asymptotic ratio (`main.tex:973`)**: for any fixed word size `w : ℝ`,
`lim_{n → ∞} (w · n) / (n · log n) = 0`. -/
theorem tendsto_bsort_div_nlogn_atTop (w : ℝ) :
    Tendsto (fun n : ℝ => (w * n) / (n * Real.log n)) atTop (nhds 0) := by
  have hinv : Tendsto (fun n : ℝ => w * (Real.log n)⁻¹) atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℝ => (Real.log n)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    simpa [mul_zero] using h0.const_mul w
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with n hn
  have hn0 : n ≠ 0 := ne_of_gt hn
  rw [div_eq_mul_inv, mul_inv]
  calc w * (Real.log n)⁻¹
      = w * (n * n⁻¹) * (Real.log n)⁻¹ := by rw [mul_inv_cancel₀ hn0, mul_one]
    _ = w * n * (n⁻¹ * (Real.log n)⁻¹) := by ring

/-- **Section 4.2 asymptotic ratio (`main.tex:973`)**: for any fixed array size `n > 1`, the
denominator `n · log n` is strictly positive and `lim_{w → 0} (w · n) / (n · log n) = 0`. -/
theorem tendsto_bsort_div_nlogn_word_zero {n : ℝ} (hn : 1 < n) :
    0 < n * Real.log n ∧
    Tendsto (fun w : ℝ => (w * n) / (n * Real.log n)) (nhds 0) (nhds 0) := by
  refine ⟨mul_pos (by linarith) (Real.log_pos hn), ?_⟩
  have hcont : Continuous (fun w : ℝ => (w * n) / (n * Real.log n)) := by
    exact (continuous_id.mul continuous_const).div_const (n * Real.log n)
  have h0 : ((0 : ℝ) * n) / (n * Real.log n) = 0 := by simp
  simpa [h0] using hcont.tendsto 0

end Papers.arxiv_2603_08929
