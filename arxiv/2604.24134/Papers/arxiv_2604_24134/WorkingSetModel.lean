module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, John Iacono, Eva
   Rotenberg, Daniel Rutschmann, "Near-Optimal Working-Set Heaps and Dijkstra on Pointer
   Machines", arXiv:2604.24134, https://arxiv.org/abs/2604.24134. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24134.IndexStructure
public import Papers.arxiv_2604_24134.UnionFind
public import Papers.arxiv_2604_24134.BufferedFibHeap
import Mathlib.Tactic.Linarith

/-!
# Working-Set Heap: Abstract Model, Register Layout, and Representation Invariants

Defines the working-set heap register/field layout (`WorkingSetPM`), arithmetic credit/age lemmas,
abstract internal model (`WSModel α`), potential function (`WSModel.potential`), and full
pointer-machine representation invariant (`WSRep`) composing `IndexStructure`, `UnionFind`, and
`BufferedFibHeap` on `cmpModel α` / `pmLayout`.

## Main definitions

* `Papers.arxiv_2604_24134.WorkingSetPM`: dedicated pointer fields, scratch spill slots, and
  registers aligned with `FibPM`, `UFPM`, and `IndexStructPM`.
* `Papers.arxiv_2604_24134.WSBucket`, `Papers.arxiv_2604_24134.WSModel`: 0-indexed
  Bentley–Saxe buckets `H_0, …, H_{m-1}`, chronological list of length `L`, and balanced unary
  counter `(hSurplus, hDeficit)` maintaining `hSurplus.length + L = 2 * n + hDeficit.length`.
* `Papers.arxiv_2604_24134.WSRep`: full pointer-machine representation invariant linking
  `AbstractHeap α` and handle bindings to a pointer-machine heap.

## Main results

* `Papers.arxiv_2604_24134.two_mul_sq_le_sum_sq_add`: binary-counter quadratic credit identity.
* `Papers.arxiv_2604_24134.inverseAckermann_two_mul_le`, `inverseAckermann_succ_le`: step bounds
  for `Nat.inverseAckermann`.
* `Papers.arxiv_2604_24134.WSRep.bucket_age_lower_bound`, `WSRep.uf_class_card_eq`: age lower
  bound `2 ^ (i / 2) ≤ H.age j` and exact union-find class size `2 ^ (i / 2)` for bucket `B_i`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine

/-! ### Pure arithmetic lemmas for binary-counter credit, age, and inverse Ackermann -/

section WorkingSetMath

/-- Binary-counter quadratic credit identity: for every carry length `ℓ`,
`2 * (ℓ + 1) ^ 2 ≤ (∑_{j < ℓ} (j + 1) ^ 2) + 20`. -/
theorem two_mul_sq_le_sum_sq_add (ℓ : ℕ) :
    2 * (ℓ + 1) ^ 2 ≤ ((List.range ℓ).map fun j => (j + 1) ^ 2).sum + 20 := by
  induction ℓ with
  | zero => decide
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hcases : k ≤ 6 ∨ 7 ≤ k := by omega
    rcases hcases with hk | hk
    · match k with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | 3 => decide
      | 4 => decide
      | 5 => decide
      | 6 => decide
      | _ + 7 => omega
    · have hbase : ∀ m, 7 ≤ m →
          2 * (m + 1) ^ 2 ≤ ((List.range m).map fun j => (j + 1) ^ 2).sum := by
        intro m hm
        induction m with
        | zero => omega
        | succ r ihr =>
          by_cases hr : r = 6
          · subst hr; decide
          · have hr7 : 7 ≤ r := by omega
            have h1 := ihr hr7
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton]
            nlinarith
      have h7 := hbase k hk
      nlinarith

/-- Doubling an argument increases `Nat.inverseAckermann` by at most `1`. -/
theorem inverseAckermann_two_mul_le (n : ℕ) :
    Nat.inverseAckermann (2 * n) ≤ Nat.inverseAckermann n + 1 := by
  have hk1 : 1 ≤ Nat.inverseAckermann n := Nat.one_le_inverseAckermann n
  rw [Nat.inverseAckermann_le_iff (by omega)]
  have hlog_n : Nat.log 2 n + 1 < Nat.ackermann (Nat.inverseAckermann n) 1 :=
    Nat.log_add_one_lt_ackermann_inverseAckermann n
  have hlog2 : Nat.log 2 (2 * n) ≤ Nat.log 2 n + 1 := by
    by_cases hn : n = 0
    · simp [hn]
    · rw [Nat.mul_comm 2 n, Nat.log_mul_base (by omega) hn]
  have hack : Nat.ackermann (Nat.inverseAckermann n) 1 <
      Nat.ackermann (Nat.inverseAckermann n + 1) 1 :=
    Nat.ackermann_lt_succ_left (Nat.inverseAckermann n) (by omega)
  omega

/-- Incrementing an argument increases `Nat.inverseAckermann` by at most `1`. -/
theorem inverseAckermann_succ_le (n : ℕ) :
    Nat.inverseAckermann (n + 1) ≤ Nat.inverseAckermann n + 1 := by
  by_cases hn : n = 0
  · subst hn
    have h1 : Nat.inverseAckermann 1 ≤ 2 := by
      rw [Nat.inverseAckermann_le_iff (by omega)]
      have h2 : Nat.ackermann 1 1 = 3 := by simp [Nat.ackermann_one]
      have hlt : Nat.ackermann 1 1 < Nat.ackermann 2 1 := Nat.ackermann_lt_succ_left 1 (by omega)
      simp only [Nat.log_one_right]; omega
    have h0 : 1 ≤ Nat.inverseAckermann 0 := Nat.one_le_inverseAckermann 0
    simp only [Nat.zero_add]; omega
  · exact le_trans (Nat.inverseAckermann_mono (by omega : n + 1 ≤ 2 * n))
      (inverseAckermann_two_mul_le n)

/-- Bucket capacity `2 ^ (i / 2)` is strictly smaller than `Nat.fib (2 * (i / 2) + 4)`,
ensuring the buffered Fibonacci heap degree invariant `F.size < Nat.fib (D_i + 3)` for
`D_i = 2 * (i / 2) + 1`. -/
theorem two_pow_half_lt_fib_deg (i : ℕ) : 2 ^ (i / 2) < Nat.fib (2 * (i / 2) + 4) := by
  have hfib := two_pow_half_le_fib (2 * (i / 2) + 2)
  have hdiv : (2 * (i / 2) + 2) / 2 = i / 2 + 1 := by omega
  rw [hdiv, pow_succ] at hfib
  rw [show 2 * (i / 2) + 2 + 2 = 2 * (i / 2) + 4 by omega] at hfib
  have hpos : 1 ≤ 2 ^ (i / 2) := Nat.one_le_pow _ _ (by omega)
  omega

/-- Lower bound `2 ^ (i / 2) ≤ g` (`1 ≤ g`) implies `i ≤ 2 * Nat.log 2 g + 1`. -/
theorem index_le_two_log_add_one {i g : ℕ} (hg : 1 ≤ g) (hpow : 2 ^ (i / 2) ≤ g) :
    i ≤ 2 * Nat.log 2 g + 1 := by
  have hlog : i / 2 ≤ Nat.log 2 g := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hpow
  omega

/-- If `i ≤ 2 * Nat.log 2 (2 * m) + 1`, then `Nat.inverseAckermann (i + 1) ≤
Nat.inverseAckermann m + 3`. -/
theorem inverseAckermann_index_le {i m : ℕ} (hi : i ≤ 2 * Nat.log 2 (2 * m) + 1) :
    Nat.inverseAckermann (i + 1) ≤ Nat.inverseAckermann m + 3 := by
  by_cases hm : m = 0
  · subst hm
    have hi1 : i + 1 ≤ 2 := by simp at hi; omega
    have h2 : Nat.inverseAckermann 2 ≤ 4 := by
      rw [Nat.inverseAckermann_le_iff (by omega)]
      have h1 : Nat.ackermann 1 1 = 3 := by simp [Nat.ackermann_one]
      have hlt1 : Nat.ackermann 1 1 < Nat.ackermann 2 1 := Nat.ackermann_lt_succ_left 1 (by omega)
      have hlt2 : Nat.ackermann 2 1 < Nat.ackermann 3 1 := Nat.ackermann_lt_succ_left 2 (by omega)
      have hlt3 : Nat.ackermann 3 1 < Nat.ackermann 4 1 := Nat.ackermann_lt_succ_left 3 (by omega)
      have hlg : Nat.log 2 2 = 1 := by decide
      omega
    have h0 : 1 ≤ Nat.inverseAckermann 0 := Nat.one_le_inverseAckermann 0
    exact le_trans (Nat.inverseAckermann_mono hi1) (by omega)
  · have hlog_le : Nat.log 2 (2 * m) ≤ 2 * m := Nat.log_le_self 2 (2 * m)
    have hle : i + 1 ≤ 2 * (2 * (2 * m)) := by omega
    calc Nat.inverseAckermann (i + 1)
        ≤ Nat.inverseAckermann (2 * (2 * (2 * m))) := Nat.inverseAckermann_mono hle
      _ ≤ Nat.inverseAckermann (2 * (2 * m)) + 1 := inverseAckermann_two_mul_le _
      _ ≤ Nat.inverseAckermann (2 * m) + 2 := by
          have := inverseAckermann_two_mul_le (2 * m); omega
      _ ≤ Nat.inverseAckermann m + 3 := by
          have := inverseAckermann_two_mul_le m; omega

/-- Strict decrease of birth timestamps along a list implies `r + 1 ≤ pushCount - birth (xs[r]) + 1`
for every index `r < xs.length`. -/
theorem strict_dec_birth_age_bound {birth : ℕ → ℕ} {pushCount : ℕ} :
    ∀ {xs : List ℕ},
      (∀ a ∈ xs, birth a ≤ pushCount) →
      (∀ p q (hp : p < xs.length) (hq : q < xs.length), p < q →
        birth (xs[q]'hq) < birth (xs[p]'hp)) →
      ∀ r (hr : r < xs.length), r + 1 ≤ pushCount - birth (xs[r]'hr) + 1 := by
  intro xs hle hdec r hr
  have haux : ∀ k (hk : k < xs.length), birth (xs[k]'hk) + k ≤ pushCount := by
    intro k
    induction k with
    | zero => intro hk; simpa using hle _ (List.getElem_mem hk)
    | succ k ih =>
      intro hk
      have hk' : k < xs.length := by omega
      have h1 := ih hk'
      have h2 := hdec k (k + 1) hk' hk (by omega)
      omega
  have := haux r hr
  omega

/-- Sum of `2 ^ r` for `r < k` equals `2 ^ k - 1`. -/
theorem sum_two_pow_range (k : ℕ) :
    ((List.range k).map fun r => 2 ^ r).sum + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      pow_succ]
    omega

end WorkingSetMath

/-! ### Pointer-machine layout and programs (`WorkingSetPM`) -/

namespace WorkingSetPM

/-- Data-node field `6`: next older node in chronological list (and reversed live list in
rebuild). -/
abbrev fChronNext : Fin pmLayout.ptrFields := 6
/-- Data-node field `7`: liveness flag (`some a` iff live, `none` iff popped). -/
abbrev fAlive : Fin pmLayout.ptrFields := 7
/-- Data-node field `8`: pointer from UF representative `r_i` to its bucket record `B_i`. -/
abbrev fBucketPtr : Fin pmLayout.ptrFields := 8

/-- Index-leaf field `9`: pointer from index leaf `p_i` to its bucket record `B_i`. -/
abbrev fLeafBucket : Fin pmLayout.ptrFields := 9
/-- Index-leaf field `10`: back-pointer from index leaf `p_0` to master header `wsHdr`. -/
abbrev fLeafWsHdr : Fin pmLayout.ptrFields := 10

/-- Bucket-record field `0`: next bucket `B_{i+1}` (`none` at `B_{m-1}`). -/
abbrev fBktNext : Fin pmLayout.ptrFields := 0
/-- Bucket-record field `1`: Fib heap header (`none` iff bucket is vacant). -/
abbrev fBktFib : Fin pmLayout.ptrFields := 1
/-- Bucket-record field `2`: UF root representative `r_i` (`none` iff vacant). -/
abbrev fBktUfRoot : Fin pmLayout.ptrFields := 2
/-- Bucket-record field `3`: index-structure leaf `p_i`. -/
abbrev fBktLeaf : Fin pmLayout.ptrFields := 3

/-- Master header `wsHdr` field `0`: `IndexStructure` leaf-list head (`p_0`). -/
abbrev fWsIdxHead : Fin pmLayout.ptrFields := 0
/-- Master header `wsHdr` field `1`: `IndexStructure` leaf-list tail (`p_{m-1}`). -/
abbrev fWsIdxTail : Fin pmLayout.ptrFields := 1
/-- Master header `wsHdr` field `2`: `IndexStructure` tree root. -/
abbrev fWsIdxRoot : Fin pmLayout.ptrFields := 2
/-- Master header `wsHdr` field `3`: global Fib rank-chain head `G_0`. -/
abbrev fWsFibG0 : Fin pmLayout.ptrFields := 3
/-- Master header `wsHdr` field `4`: global Fib rank-chain tail `G_R`. -/
abbrev fWsFibGTail : Fin pmLayout.ptrFields := 4
/-- Master header `wsHdr` field `5`: bucket-list head `B_0`. -/
abbrev fWsBktHead : Fin pmLayout.ptrFields := 5
/-- Master header `wsHdr` field `6`: chronological-list head (length `L`). -/
abbrev fWsChronHead : Fin pmLayout.ptrFields := 6
/-- Master header `wsHdr` field `7`: unary surplus list head (`max (2n - L) 0`). -/
abbrev fWsSurplus : Fin pmLayout.ptrFields := 7
/-- Master header `wsHdr` field `8`: unary deficit list head (`max (L - 2n) 0`). -/
abbrev fWsDeficit : Fin pmLayout.ptrFields := 8
/-- Master header `wsHdr` field `9`: companion scratch spill record `wsScratch`. -/
abbrev fWsScratch : Fin pmLayout.ptrFields := 9

/-- Unary counter node field `0`: next node in surplus/deficit list. -/
abbrev fCtrNext : Fin pmLayout.ptrFields := 0

/-- Scratch spill slot `0`: saved even bucket `B_{2k}` during carry loop. -/
abbrev fScrBktEven : Fin pmLayout.ptrFields := 0
/-- Scratch spill slot `1`: saved odd bucket `B_{2k+1}` during carry loop. -/
abbrev fScrBktOdd : Fin pmLayout.ptrFields := 1
/-- Scratch spill slot `2`: saved carry Fib header `C`. -/
abbrev fScrCarryFib : Fin pmLayout.ptrFields := 2
/-- Scratch spill slot `3`: saved carry UF root `r_C`. -/
abbrev fScrCarryUf : Fin pmLayout.ptrFields := 3
/-- Scratch spill slot `4`: saved newly allocated node `x` (in `Push`) or target `x` (in `DK`). -/
abbrev fScrTargetX : Fin pmLayout.ptrFields := 4
/-- Scratch spill slot `5`: saved reversed live-list cursor `rRev` during `Rebuild`. -/
abbrev fScrRevCur : Fin pmLayout.ptrFields := 5
/-- Scratch spill slot `6`: saved bucket `B_i` during `Pop` / `DecreaseKey`. -/
abbrev fScrCurBkt : Fin pmLayout.ptrFields := 6
/-- Scratch spill slot `7`: saved popped node `m` during `Pop`. -/
abbrev fScrPopNode : Fin pmLayout.ptrFields := 7
/-- Scratch spill slot `8`: saved carry-next Fib header `C'` during carry step. -/
abbrev fScrNextFib : Fin pmLayout.ptrFields := 8
/-- Scratch spill slot `9`: saved carry-next UF root `r_{C'}` during carry step. -/
abbrev fScrNextUf : Fin pmLayout.ptrFields := 9

/-- Constant-null pointer register `0` (aligned with `FibPM`, `UFPM`, and `IndexStructPM`). -/
abbrev rWsNull : Fin pmLayout.ptrRegs := 0
/-- Input data-node pointer register `4`. -/
abbrev rWsX : Fin pmLayout.ptrRegs := 4
/-- Output pointer register `5`. -/
abbrev rWsOut : Fin pmLayout.ptrRegs := 5
/-- Working-set temporary pointer register `6`. -/
abbrev rWsTmp0 : Fin pmLayout.ptrRegs := 6
/-- Working-set temporary pointer register `7`. -/
abbrev rWsTmp1 : Fin pmLayout.ptrRegs := 7
/-- Working-set temporary pointer register `8`. -/
abbrev rWsTmp2 : Fin pmLayout.ptrRegs := 8
/-- Working-set temporary pointer register `9`. -/
abbrev rWsTmp3 : Fin pmLayout.ptrRegs := 9
/-- Working-set scratch-record pointer register `10`. -/
abbrev rWsScr : Fin pmLayout.ptrRegs := 10
/-- Master working-set header pointer register `21`. -/
abbrev rWsHdr : Fin pmLayout.ptrRegs := 21

/-- Primary data register `0` (shared with `FibPM.dFibVal`). -/
abbrev dWsVal : Fin pmLayout.dataRegs := 0
/-- Data field `0` (shared with `FibPM.fFibVal` and `IndexTreePM.dVal`). -/
abbrev fWsVal : Fin pmLayout.dataFields := 0

end WorkingSetPM

/-! ### Abstract working-set model, potential function, and pointer-machine representation -/

section WorkingSetModelDefs

open WorkingSetPM IndexTreePM IndexStructPM UFPM FibPM

variable {α : Type} [LinearOrder α]

/-- Constant for odd-bucket quadratic credit in the Bentley–Saxe binary counter (`Φ_cnt`). -/
@[expose] def cWsCnt : ℕ := 40000

/-- Constant for rebuild potential `Φ_reb = cWsReb * L` (pays for chronological scan + re-inserts
of `n < L / 2` live nodes + new core potential). -/
@[expose] def cWsReb : ℕ := 1200000

/-- Upper bound on the rebuild potential constant `cWsReb`. -/
theorem cWsReb_le : cWsReb ≤ 1200000 := le_rfl

/-- One slot in the 0-indexed Bentley–Saxe bucket array `B_0, …, B_{m-1}`. -/
structure WSBucket (α : Type) where
  /-- Heap address of the bucket record `B_i`. -/
  bktAddr : ℕ
  /-- Heap address of the corresponding index-structure leaf `p_i`. -/
  leafAddr : ℕ
  /-- `none` if vacant; `some (F, fibHdr, limNodes, ufRoot, epochBlock)` if non-vacant, where
  `epochBlock` is the exact chronological slice of `2 ^ (i / 2)` epoch nodes in `B_i`'s UF set. -/
  occupant : Option (FibForest α × ℕ × List ℕ × ℕ × List ℕ)

/-- Whether bucket `B` is vacant. -/
@[expose] def WSBucket.isVacant (B : WSBucket α) : Bool := B.occupant.isNone

omit [LinearOrder α] in
/-- A bucket literal with occupant `none` is vacant. -/
@[simp] theorem WSBucket.isVacant_none (b l : ℕ) :
    (WSBucket.mk (α := α) b l none).isVacant = true := rfl

omit [LinearOrder α] in
/-- A bucket literal with an occupant is non-vacant. -/
@[simp] theorem WSBucket.isVacant_some (b l : ℕ)
    (v : FibForest α × ℕ × List ℕ × ℕ × List ℕ) :
    (WSBucket.mk (α := α) b l (some v)).isVacant = false := rfl

omit [LinearOrder α] in
/-- `isVacant` on a bucket with `occupant = none`. -/
theorem WSBucket.isVacant_of_none {B : WSBucket α} (h : B.occupant = none) :
    B.isVacant = true := by
  simp [WSBucket.isVacant, h]

omit [LinearOrder α] in
/-- `isVacant` on a bucket with `occupant = some v`. -/
theorem WSBucket.isVacant_of_some {B : WSBucket α} {v : FibForest α × ℕ × List ℕ × ℕ × List ℕ}
    (h : B.occupant = some v) : B.isVacant = false := by
  simp [WSBucket.isVacant, h]

omit [LinearOrder α] in
/-- `isVacant` via `Option.elim` on `B.occupant`. -/
theorem WSBucket.isVacant_eq_elim (B : WSBucket α) :
    B.isVacant = B.occupant.elim true (fun _ => false) := by
  cases B with | mk _ _ occ => cases occ <;> rfl

/-- Buffered Fibonacci heap potential contributed by bucket `B`. -/
@[expose] def WSBucket.fibPotential (B : WSBucket α) : ℕ :=
  match B.occupant with
  | none => 0
  | some (F, _, _, _, _) => F.potential

omit [LinearOrder α] in
/-- A vacant bucket literal contributes `0` Fibonacci potential. -/
@[simp] theorem WSBucket.fibPotential_none (b l : ℕ) :
    (WSBucket.mk (α := α) b l none).fibPotential = 0 := rfl

omit [LinearOrder α] in
/-- An occupied bucket literal contributes its forest's Fibonacci potential. -/
@[simp] theorem WSBucket.fibPotential_some (b l : ℕ) (F : FibForest α)
    (fh : ℕ) (lm : List ℕ) (r : ℕ) (blk : List ℕ) :
    (WSBucket.mk b l (some (F, fh, lm, r, blk))).fibPotential = F.potential := rfl

omit [LinearOrder α] in
/-- Fibonacci potential of a bucket with `occupant = none`. -/
theorem WSBucket.fibPotential_of_none {B : WSBucket α} (h : B.occupant = none) :
    B.fibPotential = 0 := by
  simp [WSBucket.fibPotential, h]

omit [LinearOrder α] in
/-- Fibonacci potential of a bucket with `occupant = some (F, ...)`. -/
theorem WSBucket.fibPotential_of_some {B : WSBucket α} {F : FibForest α}
    {fh : ℕ} {lm : List ℕ} {r : ℕ} {blk : List ℕ}
    (h : B.occupant = some (F, fh, lm, r, blk)) : B.fibPotential = F.potential := by
  simp [WSBucket.fibPotential, h]

omit [LinearOrder α] in
/-- `fibPotential` via `Option.elim` on `B.occupant`. -/
theorem WSBucket.fibPotential_eq_elim (B : WSBucket α) :
    B.fibPotential = B.occupant.elim 0 (fun v => v.1.potential) := by
  cases B with | mk _ _ occ => cases occ <;> rfl

/-- Chronological epoch block stored in bucket `B` (`[]` if vacant). -/
@[expose] def WSBucket.epochBlock (B : WSBucket α) : List ℕ :=
  match B.occupant with
  | none => []
  | some (_, _, _, _, blk) => blk

omit [LinearOrder α] in
/-- A vacant bucket literal has empty epoch block. -/
@[simp] theorem WSBucket.epochBlock_none (b l : ℕ) :
    (WSBucket.mk (α := α) b l none).epochBlock = [] := rfl

omit [LinearOrder α] in
/-- An occupied bucket literal has epoch block `blk`. -/
@[simp] theorem WSBucket.epochBlock_some (b l : ℕ) (F : FibForest α)
    (fh : ℕ) (lm : List ℕ) (r : ℕ) (blk : List ℕ) :
    (WSBucket.mk b l (some (F, fh, lm, r, blk))).epochBlock = blk := rfl

omit [LinearOrder α] in
/-- Epoch block of a bucket with `occupant = none`. -/
theorem WSBucket.epochBlock_of_none {B : WSBucket α} (h : B.occupant = none) :
    B.epochBlock = [] := by
  simp [WSBucket.epochBlock, h]

omit [LinearOrder α] in
/-- Epoch block of a bucket with `occupant = some (..., blk)`. -/
theorem WSBucket.epochBlock_of_some {B : WSBucket α} {F : FibForest α}
    {fh : ℕ} {lm : List ℕ} {r : ℕ} {blk : List ℕ}
    (h : B.occupant = some (F, fh, lm, r, blk)) : B.epochBlock = blk := by
  simp [WSBucket.epochBlock, h]

omit [LinearOrder α] in
/-- `epochBlock` via `Option.elim` on `B.occupant`. -/
theorem WSBucket.epochBlock_eq_elim (B : WSBucket α) :
    B.epochBlock = B.occupant.elim [] (fun v => v.2.2.2.2) := by
  cases B with | mk _ _ occ => cases occ <;> rfl

/-- Live `(addr, key)` entries stored in bucket `B`'s Fibonacci heap (`[]` if vacant). -/
@[expose] def WSBucket.entries (B : WSBucket α) : List (ℕ × α) :=
  match B.occupant with
  | none => []
  | some (F, _, _, _, _) => F.allEntries

/-- Minimum key value (`WithTop α`) of bucket `B` (`⊤` if vacant or empty). -/
@[expose] def WSBucket.minKey (B : WSBucket α) : WithTop α :=
  match B.occupant with
  | none => ⊤
  | some (F, _, _, _, _) =>
    match F.minRoot with
    | none => ⊤
    | some m =>
      match F.allEntries.find? (fun p => p.1 == m) with
      | none => ⊤
      | some (_, k) => (k : WithTop α)

/-- Abstract internal state of the pointer-machine working-set heap. -/
structure WSModel (α : Type) where
  /-- Master header record address `wsHdr`. -/
  wsHdr : ℕ
  /-- Companion scratch spill record address `wsScratch`. -/
  wsScratch : ℕ
  /-- Active 0-indexed bucket array `B_0, …, B_{m-1}` (`m ≥ 1`). -/
  buckets : List (WSBucket α)
  /-- Global shared Fibonacci rank chain `[G_0, …, G_R]`. -/
  rankNodes : List ℕ
  /-- Union-find model over the current epoch's `L` data nodes. -/
  uf : UFModel
  /-- Union-find unary rank-list records. -/
  ufRankNodes : Finset ℕ
  /-- Chronological list of all `L` data-node addresses in the current epoch (newest first). -/
  chron : List ℕ
  /-- Unary surplus counter nodes (`max (2n - L) 0`). -/
  surplusNodes : List ℕ
  /-- Unary deficit counter nodes (`max (L - 2n) 0`). -/
  deficitNodes : List ℕ

/-- Total buffered Fibonacci heap potential across all buckets. -/
@[expose] def WSModel.fibPotential (M : WSModel α) : ℕ :=
  (M.buckets.map WSBucket.fibPotential).sum

/-- Total odd-bucket binary-counter potential `∑_{2k+1 < m, non-vacant} cWsCnt * (k + 1)^2`. -/
@[expose] def WSModel.cntPotential (M : WSModel α) : ℕ :=
  ((List.range M.buckets.length).map fun i =>
    if i % 2 = 1 ∧ !(M.buckets[i]?.map WSBucket.isVacant |>.getD true) then
      cWsCnt * (i / 2 + 1) ^ 2
    else 0).sum

/-- Total amortized potential `Φ = Φ_fib + Φ_uf + Φ_cnt + Φ_reb`. -/
@[expose] noncomputable def WSModel.potential (M : WSModel α) : ℕ :=
  M.fibPotential + M.uf.potential + M.cntPotential + cWsReb * M.chron.length

/-- Index-structure leaves list extracted from `M.buckets`. -/
@[expose] def WSModel.leaves (M : WSModel α) : List ℕ :=
  M.buckets.map WSBucket.leafAddr

/-- Bucket record addresses extracted from `M.buckets`. -/
@[expose] def WSModel.bktAddrs (M : WSModel α) : List ℕ :=
  M.buckets.map WSBucket.bktAddr

omit [LinearOrder α] in
/-- `WSModel.leaves` on a model literal. -/
@[simp] theorem WSModel.leaves_mk (h s : ℕ) (bs : List (WSBucket α)) (rk : List ℕ) (uf : UFModel)
    (ufr : Finset ℕ) (ch sp df : List ℕ) :
    (WSModel.mk h s bs rk uf ufr ch sp df).leaves = bs.map WSBucket.leafAddr := rfl

omit [LinearOrder α] in
/-- `WSModel.bktAddrs` on a model literal. -/
@[simp] theorem WSModel.bktAddrs_mk (h s : ℕ) (bs : List (WSBucket α)) (rk : List ℕ) (uf : UFModel)
    (ufr : Finset ℕ) (ch sp df : List ℕ) :
    (WSModel.mk h s bs rk uf ufr ch sp df).bktAddrs = bs.map WSBucket.bktAddr := rfl

omit [LinearOrder α] in
/-- `WSModel.fibPotential` on a model literal. -/
@[simp] theorem WSModel.fibPotential_mk (h s : ℕ) (bs : List (WSBucket α)) (rk : List ℕ)
    (uf : UFModel) (ufr : Finset ℕ) (ch sp df : List ℕ) :
    (WSModel.mk h s bs rk uf ufr ch sp df).fibPotential =
      (bs.map WSBucket.fibPotential).sum := rfl

omit [LinearOrder α] in
/-- `WSModel.cntPotential` on a model literal. -/
@[simp] theorem WSModel.cntPotential_mk (h s : ℕ) (bs : List (WSBucket α)) (rk : List ℕ)
    (uf : UFModel) (ufr : Finset ℕ) (ch sp df : List ℕ) :
    (WSModel.mk h s bs rk uf ufr ch sp df).cntPotential =
      ((List.range bs.length).map fun i =>
        if i % 2 = 1 ∧ !(bs[i]?.map WSBucket.isVacant |>.getD true) then
          cWsCnt * (i / 2 + 1) ^ 2
        else 0).sum := rfl

omit [LinearOrder α] in
/-- `WSModel.potential` on a model literal. -/
@[simp] theorem WSModel.potential_mk (h s : ℕ) (bs : List (WSBucket α)) (rk : List ℕ) (uf : UFModel)
    (ufr : Finset ℕ) (ch sp df : List ℕ) :
    (WSModel.mk h s bs rk uf ufr ch sp df).potential =
      (bs.map WSBucket.fibPotential).sum + uf.potential +
        ((List.range bs.length).map fun i =>
          if i % 2 = 1 ∧ !(bs[i]?.map WSBucket.isVacant |>.getD true) then
            cWsCnt * (i / 2 + 1) ^ 2
          else 0).sum + cWsReb * ch.length := rfl

omit [LinearOrder α] in
/-- `M.leaves` equals the mapped leaf addresses of `M.buckets`. -/
theorem WSModel.leaves_eq_map (M : WSModel α) : M.leaves = M.buckets.map WSBucket.leafAddr := rfl

omit [LinearOrder α] in
/-- `M.bktAddrs` equals the mapped bucket addresses of `M.buckets`. -/
theorem WSModel.bktAddrs_eq_map (M : WSModel α) : M.bktAddrs = M.buckets.map WSBucket.bktAddr := rfl

omit [LinearOrder α] in
/-- `M.potential` decomposes into Fibonacci, union-find, counter, and rebuild potentials. -/
theorem WSModel.potential_eq_sum (M : WSModel α) :
    M.potential = M.fibPotential + M.uf.potential + M.cntPotential + cWsReb * M.chron.length := rfl

omit [LinearOrder α] in
/-- `M.fibPotential` equals the sum of bucket Fibonacci potentials. -/
theorem WSModel.fibPotential_eq_sum (M : WSModel α) :
    M.fibPotential = (M.buckets.map WSBucket.fibPotential).sum := rfl

omit [LinearOrder α] in
/-- `M.cntPotential` equals the odd-bucket quadratic counter sum. -/
theorem WSModel.cntPotential_eq_sum (M : WSModel α) :
    M.cntPotential =
      ((List.range M.buckets.length).map fun i =>
        if i % 2 = 1 ∧ !(M.buckets[i]?.map WSBucket.isVacant |>.getD true) then
          cWsCnt * (i / 2 + 1) ^ 2
        else 0).sum := rfl

/-- Full pointer-machine representation predicate linking an abstract heap `H : AbstractHeap α`
and handle-binding list `handles : List Pointer` to a concrete pointer-machine heap `h` and model
`M : WSModel α`. -/
structure WSRep (H : AbstractHeap α) (M : WSModel α) (handles : List Pointer)
    (h : List (Record (cmpModel α) pmLayout)) : Prop where
  /-- Handle table length matches `H.nextHandle`. -/
  handles_len : handles.length = H.nextHandle
  /-- Every live abstract handle `j ∈ H.live` maps to an allocated data node in `M.chron`. -/
  live_handle : ∀ j ∈ H.live, ∃ a, handles[j]? = some (some a) ∧ a ∈ M.chron
  /-- Distinct live handles map to distinct data-node addresses. -/
  live_inj : ∀ j₁ ∈ H.live, ∀ j₂ ∈ H.live, ∀ a,
    handles[j₁]? = some (some a) → handles[j₂]? = some (some a) → j₁ = j₂
  /-- At least one bucket (`B_0`) always exists. -/
  buckets_ne_nil : M.buckets ≠ []
  /-- Master header and scratch record are allocated, distinct, and linked. -/
  wsHdr_lt : M.wsHdr < h.length
  wsScratch_lt : M.wsScratch < h.length
  wsHdr_ne_scratch : M.wsHdr ≠ M.wsScratch
  wsHdr_scratch_ptr : heapPtr h M.wsHdr fWsScratch = some M.wsScratch
  /-- `wsHdr[fWsVal]` stays `⊤` forever (used as constant `⊤` source). -/
  wsHdr_val_top : heapData h M.wsHdr fWsVal = ⊤
  /-- Global Fib rank chain has exact length `2 * ((m - 1) / 2) + 3` and clean slots. -/
  rank_len : M.rankNodes.length = 2 * ((M.buckets.length - 1) / 2) + 3
  rankChain : RankChain h M.rankNodes
  slotsEmpty : SlotsEmpty h M.rankNodes
  hdr_fibG0 : heapPtr h M.wsHdr fWsFibG0 = M.rankNodes.head?
  hdr_fibGTail : heapPtr h M.wsHdr fWsFibGTail = M.rankNodes.getLast?
  /-- Index structure over `M.leaves` is stored in `wsHdr[fWsIdxHead/Tail/Root]`. -/
  idx_state : ∃ idxRoot,
    heapPtr h M.wsHdr fWsIdxHead = M.leaves.head? ∧
    heapPtr h M.wsHdr fWsIdxTail = M.leaves.getLast? ∧
    heapPtr h M.wsHdr fWsIdxRoot = some idxRoot ∧
    IndexState M.leaves ⟨0,
      Function.update (Function.update (Function.update (Function.update (fun _ => none)
        rNull none) rLeafHead M.leaves.head?) rLeafTail M.leaves.getLast?) rRoot (some idxRoot),
      fun _ => ⊤, h⟩
  /-- `p_0[fLeafWsHdr] = some wsHdr` recovers `wsHdr` after any index-structure call. -/
  leaf0_wsHdr : ∀ p0, M.leaves.head? = some p0 → heapPtr h p0 fLeafWsHdr = some M.wsHdr
  /-- Bucket records are singly-linked along `fBktNext` from `wsHdr[fWsBktHead]` with distinct
  addresses. -/
  bkt_nodup : M.bktAddrs.Nodup
  bkt_ll : LinkedList h fBktNext (heapPtr h M.wsHdr fWsBktHead) M.bktAddrs
  /-- Chronological list is singly-linked along `fChronNext` from `wsHdr[fWsChronHead]`. -/
  chron_nodup : M.chron.Nodup
  chron_ll : LinkedList h fChronNext (heapPtr h M.wsHdr fWsChronHead) M.chron
  /-- Chronological list equals the concatenation of all bucket epoch blocks (newest to oldest). -/
  chron_eq_blocks : M.chron = M.buckets.flatMap WSBucket.epochBlock
  /-- Strictly decreasing birth timestamps on live elements along `M.chron`. -/
  chron_birth_strict :
    ∀ p q (hp : p < M.chron.length) (hq : q < M.chron.length), p < q →
      ∀ j₁ ∈ H.live, ∀ j₂ ∈ H.live,
        handles[j₁]? = some (some (M.chron[p]'hp)) →
        handles[j₂]? = some (some (M.chron[q]'hq)) →
        H.birth j₂ < H.birth j₁
  /-- Age bound for every live node in `M.chron`: `pos + 1 ≤ H.age j`. -/
  chron_age_le :
    ∀ p (hp : p < M.chron.length) (j : ℕ), j ∈ H.live →
      handles[j]? = some (some (M.chron[p]'hp)) → p + 1 ≤ H.age j
  /-- Liveness flag `fAlive` matches `H.live` on every node in `M.chron`. -/
  alive_spec : ∀ a ∈ M.chron,
    (heapPtr h a fAlive = some a ∧ ∃ j ∈ H.live, handles[j]? = some (some a)) ∨
    (heapPtr h a fAlive = none ∧ ∀ j ∈ H.live, handles[j]? ≠ some (some a))
  /-- Data field `fWsVal` on every live node equals `H.key j`. -/
  live_key_eq : ∀ j ∈ H.live, ∀ a, handles[j]? = some (some a) →
    ∀ v, H.key j = some v → heapData h a fWsVal = (v : WithTop α)
  /-- Balanced unary counter invariant: `surplus + L = 2 * n + deficit` and one list is empty. -/
  surplus_nodup : M.surplusNodes.Nodup
  deficit_nodup : M.deficitNodes.Nodup
  surplus_ll : LinkedList h fCtrNext (heapPtr h M.wsHdr fWsSurplus) M.surplusNodes
  deficit_ll : LinkedList h fCtrNext (heapPtr h M.wsHdr fWsDeficit) M.deficitNodes
  counter_disj_empty : M.surplusNodes = [] ∨ M.deficitNodes = []
  counter_balance : M.surplusNodes.length + M.chron.length = 2 * H.size + M.deficitNodes.length
  /-- Union-find invariant over `M.chron`. -/
  uf_elems_eq : M.uf.elems = M.chron.toFinset
  uf_rep : UFRep M.uf M.ufRankNodes h
  /-- Vacancy invariant: whenever `M.chron ≠ []`, every even bucket `B_{2k}` is non-vacant. -/
  even_nonvacant : M.chron ≠ [] → ∀ i (hi : i < M.buckets.length), i % 2 = 0 →
    (M.buckets[i]'hi).isVacant = false
  /-- Per-bucket pointer, Fib heap, UF set, size, and index-leaf invariants. -/
  bucket_spec : ∀ i (hi : i < M.buckets.length),
    let B := M.buckets[i]'hi
    heapPtr h B.bktAddr fBktLeaf = some B.leafAddr ∧
    heapPtr h B.leafAddr fLeafBucket = some B.bktAddr ∧
    match B.occupant with
    | none =>
      heapPtr h B.bktAddr fBktFib = none ∧
      heapPtr h B.bktAddr fBktUfRoot = none ∧
      heapData h B.leafAddr dVal = ⊤
    | some (F, fibHdr, limNodes, ufRoot, blk) =>
      blk.length = 2 ^ (i / 2) ∧
      F.maxDeg = 2 * (i / 2) + 1 ∧
      F.size ≤ 2 ^ (i / 2) ∧
      heapPtr h B.bktAddr fBktFib = some fibHdr ∧
      heapPtr h B.bktAddr fBktUfRoot = some ufRoot ∧
      ufRoot ∈ M.uf.elems ∧
      M.uf.par ufRoot = ufRoot ∧
      heapPtr h ufRoot fBucketPtr = some B.bktAddr ∧
      (∀ a ∈ M.chron, M.uf.rootOf a = ufRoot ↔ a ∈ blk) ∧
      (∀ a, a ∈ F.allAddrs ↔ a ∈ blk ∧ heapPtr h a fAlive = some a) ∧
      F.Rep fibHdr limNodes M.rankNodes h ∧
      match F.minRoot with
      | none => heapData h B.leafAddr dVal = ⊤
      | some m => ∃ v : α, (m, v) ∈ F.allEntries ∧
          (∀ p ∈ F.allEntries, v ≤ p.2) ∧ heapData h B.leafAddr dVal = (v : WithTop α)
  /-- Global footprint disjointness: active index tree nodes, master records, buckets, Fib
  headers/limits, global Fib rank chain, UF rank nodes, counter nodes, and data nodes (`M.chron`)
  are pairwise disjoint. -/
  disjoint_pools :
    ∃ T : PMTreeRep h M.leaves,
      heapPtr h M.wsHdr fWsIdxRoot = some T.root ∧
      (∀ u ∈ T.nodes, MinWitness h (T.SubtreeLeaves u) (heapPtr h u fMinLeaf)) ∧
      (∀ i (hi : i < M.leaves.length), T.depth M.leaves[i] ≤ 4 * upArrowInv (i + 1)) ∧
      (∀ i (hi : i < M.leaves.length), ∀ u, T.Anc u M.leaves[i] →
        (T.childrenOf u).length ≤ 8 * Nat.sqrt (i + 1) + 8) ∧
      -- Disjointness among all 8 active pools:
      let masterPool : Set ℕ := {M.wsHdr, M.wsScratch}
      let bktPool : Set ℕ := {a | a ∈ M.bktAddrs}
      let idxPool : Set ℕ := {a | a ∈ T.nodes}
      let rkPool : Set ℕ := {a | a ∈ M.rankNodes}
      let ufRkPool : Set ℕ := {a | a ∈ M.ufRankNodes}
      let ctrPool : Set ℕ := {a | a ∈ M.surplusNodes ∨ a ∈ M.deficitNodes}
      let dataPool : Set ℕ := {a | a ∈ M.chron}
      let fibMetaOf (B : WSBucket α) : Set ℕ :=
        match B.occupant with
        | none => ∅
        | some (_, fibHdr, limNodes, _, _) => {fibHdr} ∪ {a | a ∈ limNodes}
      let fibMetaPool : Set ℕ := ⋃ B ∈ M.buckets, fibMetaOf B
      -- Distinct buckets have disjoint `fibMetaOf`:
      (∀ i j (hi : i < M.buckets.length) (hj : j < M.buckets.length), i ≠ j →
        Disjoint (fibMetaOf (M.buckets[i]'hi)) (fibMetaOf (M.buckets[j]'hj))) ∧
      -- All 8 pools are pairwise disjoint:
      Disjoint masterPool bktPool ∧ Disjoint masterPool idxPool ∧ Disjoint masterPool rkPool ∧
      Disjoint masterPool ufRkPool ∧ Disjoint masterPool ctrPool ∧ Disjoint masterPool dataPool ∧
      Disjoint masterPool fibMetaPool ∧
      Disjoint bktPool idxPool ∧ Disjoint bktPool rkPool ∧ Disjoint bktPool ufRkPool ∧
      Disjoint bktPool ctrPool ∧ Disjoint bktPool dataPool ∧ Disjoint bktPool fibMetaPool ∧
      Disjoint idxPool rkPool ∧ Disjoint idxPool ufRkPool ∧ Disjoint idxPool ctrPool ∧
      Disjoint idxPool dataPool ∧ Disjoint idxPool fibMetaPool ∧
      Disjoint rkPool ufRkPool ∧ Disjoint rkPool ctrPool ∧ Disjoint rkPool dataPool ∧
      Disjoint rkPool fibMetaPool ∧
      Disjoint ufRkPool ctrPool ∧ Disjoint ufRkPool dataPool ∧ Disjoint ufRkPool fibMetaPool ∧
      Disjoint ctrPool dataPool ∧ Disjoint ctrPool fibMetaPool ∧
      Disjoint dataPool fibMetaPool ∧
      Disjoint {a | a ∈ M.surplusNodes} {a | a ∈ M.deficitNodes}

/-! ### Key structural consequences of `WSRep` (age lower bound and set-size bound) -/

/-- Any live element `x` (handle `j ∈ H.live`) stored in bucket `B_i` has age
`H.age j ≥ 2 ^ (i / 2)`, hence `i ≤ 2 * Nat.log 2 (H.age j) + 1` and
`|S_i| = 2 ^ (i / 2) ≤ H.age j`. -/
theorem WSRep.bucket_age_lower_bound {H : AbstractHeap α} {M : WSModel α}
    {handles : List Pointer} {h : List (Record (cmpModel α) pmLayout)}
    (hr : WSRep H M handles h) {i : ℕ} (hi : i < M.buckets.length)
    {F : FibForest α} {fibHdr : ℕ} {limNodes : List ℕ} {ufRoot : ℕ} {blk : List ℕ}
    (hocc : (M.buckets[i]'hi).occupant = some (F, fibHdr, limNodes, ufRoot, blk))
    {j a : ℕ} (hj : j ∈ H.live) (hja : handles[j]? = some (some a)) (hab : a ∈ blk) :
    2 ^ (i / 2) ≤ H.age j := by
  have hchron_ne : M.chron ≠ [] := by
    intro hnil
    have hmem : a ∈ M.chron := by
      rw [hr.chron_eq_blocks]
      refine List.mem_flatMap.mpr ⟨M.buckets[i]'hi, List.getElem_mem hi, ?_⟩
      simp [WSBucket.epochBlock, hocc, hab]
    simp [hnil] at hmem
  -- Split `M.buckets = M.buckets.take i ++ [M.buckets[i]] ++ M.buckets.drop (i + 1)`:
  have hsplit_bkt : M.buckets =
      M.buckets.take i ++ (M.buckets[i]'hi) :: M.buckets.drop (i + 1) := by
    simp
  have hsplit_chron : M.chron =
      (M.buckets.take i).flatMap WSBucket.epochBlock ++
        (blk ++ (M.buckets.drop (i + 1)).flatMap WSBucket.epochBlock) := by
    rw [hr.chron_eq_blocks, hsplit_bkt, List.flatMap_append, List.flatMap_cons]
    simp [WSBucket.epochBlock, hocc]
  -- Find position `p` of `a` in `M.chron`: `p ≥ ((M.buckets.take i).flatMap epochBlock).length`:
  obtain ⟨q, hq_lt, hq_eq⟩ := List.getElem_of_mem hab
  set pref := (M.buckets.take i).flatMap WSBucket.epochBlock
  set p := pref.length + q
  have hp_lt : p < M.chron.length := by
    rw [hsplit_chron, List.length_append, List.length_append]; omega
  have hp_eq : M.chron[p]'hp_lt = a := by
    have h1 : (pref ++ (blk ++ (M.buckets.drop (i + 1)).flatMap WSBucket.epochBlock))[p]'(by
        rw [← hsplit_chron]; exact hp_lt) = a := by
      rw [List.getElem_append_right (by omega)]
      simp only [p, Nat.add_sub_cancel_left]
      rw [List.getElem_append_left hq_lt]
      exact hq_eq
    simpa only [← hsplit_chron] using h1
  have hage_ge : p + 1 ≤ H.age j := hr.chron_age_le p hp_lt j hj (hp_eq ▸ hja)
  -- Lower bound `pref.length ≥ 2 ^ (i / 2) - 1` by summing all even buckets `2r < i`:
  have hpref_len : pref.length = ((List.range i).map fun u =>
      ((M.buckets[u]?).map (fun B => B.epochBlock.length)).getD 0).sum := by
    have hgen : ∀ (bs : List (WSBucket α)) (k : ℕ), k ≤ bs.length →
        ((bs.take k).flatMap WSBucket.epochBlock).length =
          ((List.range k).map fun u =>
            ((bs[u]?).map (fun B => B.epochBlock.length)).getD 0).sum := by
      intro bs k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.take_add_one, List.flatMap_append, List.length_append, ih (by omega),
          List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          List.getElem?_eq_getElem (by omega)]
        simp
    exact hgen M.buckets i (le_of_lt hi)
  have heven_ge : ((List.range (i / 2)).map fun r => 2 ^ r).sum ≤ pref.length := by
    rw [hpref_len]
    have haux : ∀ k : ℕ, 2 * k ≤ i →
        ((List.range k).map fun r => 2 ^ r).sum ≤
          ((List.range (2 * k)).map fun u =>
            ((M.buckets[u]?).map (fun B => B.epochBlock.length)).getD 0).sum := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hih := ih (by omega)
        have h2k_lt : 2 * k < M.buckets.length := by omega
        have hnv := hr.even_nonvacant hchron_ne (2 * k) h2k_lt (by omega)
        have hspec := hr.bucket_spec (2 * k) h2k_lt
        have hblk2k : (M.buckets[2 * k]'h2k_lt).epochBlock.length = 2 ^ k := by
          cases hocc2k : (M.buckets[2 * k]'h2k_lt).occupant with
          | none => simp [WSBucket.isVacant, hocc2k] at hnv
          | some val =>
            rcases val with ⟨F2, h2, l2, u2, blk2⟩
            simp only [hocc2k] at hspec
            simpa [WSBucket.epochBlock, hocc2k, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
              using hspec.2.2.1
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.range_succ, List.range_succ,
          List.map_append, List.map_append, List.sum_append, List.sum_append,
          List.map_singleton, List.map_singleton, List.sum_singleton, List.sum_singleton,
          List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          List.getElem?_eq_getElem h2k_lt, Option.map_some, Option.getD_some, hblk2k]
        omega
    have hmono : ∀ a b : ℕ, a ≤ b →
        ((List.range a).map fun u =>
          ((M.buckets[u]?).map (fun B => B.epochBlock.length)).getD 0).sum ≤
        ((List.range b).map fun u =>
          ((M.buckets[u]?).map (fun B => B.epochBlock.length)).getD 0).sum := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [← Nat.add_assoc, List.range_succ, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton]
        omega
    exact le_trans (haux (i / 2) (by omega)) (hmono (2 * (i / 2)) i (by omega))
  have hsum_pow := sum_two_pow_range (i / 2)
  omega

/-- Every live element's union-find set `M.uf.classOf a` has cardinality `= 2 ^ (i / 2)`,
which is `≤ H.age j` and `≤ M.chron.length`. -/
theorem WSRep.uf_class_card_eq {H : AbstractHeap α} {M : WSModel α}
    {handles : List Pointer} {h : List (Record (cmpModel α) pmLayout)}
    (hr : WSRep H M handles h) {i : ℕ} (hi : i < M.buckets.length)
    {F : FibForest α} {fibHdr : ℕ} {limNodes : List ℕ} {ufRoot : ℕ} {blk : List ℕ}
    (hocc : (M.buckets[i]'hi).occupant = some (F, fibHdr, limNodes, ufRoot, blk))
    {a : ℕ} (hab : a ∈ blk) :
    (M.uf.classOf a).card = 2 ^ (i / 2) := by
  have hspec := hr.bucket_spec i hi
  simp only [hocc] at hspec
  obtain ⟨_, _, hblk_len, _, _, _, _, _, _, _, hrt_iff, _, _, _⟩ := hspec
  have hblk_nd : blk.Nodup := by
    have hsplit : M.buckets = M.buckets.take i ++ (M.buckets[i]'hi) :: M.buckets.drop (i + 1) := by
      simp
    have hnd := hr.chron_nodup
    rw [hr.chron_eq_blocks, hsplit, List.flatMap_append, List.flatMap_cons,
      List.nodup_append, List.nodup_append] at hnd
    simpa [WSBucket.epochBlock, hocc] using hnd.2.1.1
  have ha_chron : a ∈ M.chron := by
    rw [hr.chron_eq_blocks]
    exact List.mem_flatMap.mpr ⟨M.buckets[i]'hi, List.getElem_mem hi, by
      simp [WSBucket.epochBlock, hocc, hab]⟩
  have ha_rt : M.uf.rootOf a = ufRoot := (hrt_iff a ha_chron).mpr hab
  have hset_eq : M.uf.classOf a = blk.toFinset := by
    ext z
    simp only [UFModel.mem_classOf_iff, hr.uf_elems_eq, List.mem_toFinset, ha_rt]
    exact ⟨fun ⟨hz, hzr⟩ => (hrt_iff z hz).mp hzr, fun hz => by
      have hzc : z ∈ M.chron := by
        rw [hr.chron_eq_blocks]
        exact List.mem_flatMap.mpr ⟨M.buckets[i]'hi, List.getElem_mem hi, by
          simp [WSBucket.epochBlock, hocc, hz]⟩
      exact ⟨hzc, (hrt_iff z hzc).mpr hz⟩⟩
  rw [hset_eq, List.toFinset_card_of_nodup hblk_nd, hblk_len]

end WorkingSetModelDefs

end Papers.arxiv_2604_24134
