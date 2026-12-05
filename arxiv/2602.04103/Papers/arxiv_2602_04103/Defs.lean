module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Groot Koerkamp, "QuadRank: Engineering a
   High Throughput Rank", arXiv:2602.04103, https://arxiv.org/abs/2602.04103. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.DataStructure.Dictionary.KickTree.Metadata
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Rank Specifications, Bit Primitives, and Two-Level Parameters

Core definitions and foundational lemmas for R. Groot Koerkamp,
*"QuadRank: Engineering a High Throughput Rank"* (`arXiv:2602.04103`), covering:

- General alphabet rank queries `rank(q, c)` (§1, `main.tex:172-183`) and their sum and
  interval-difference characterizations.
- Binary rank on `Cslib.BitString n` (§1, §3, `main.tex:181-183, 492-495`), bridged directly to
  `Cslib.BitString.weight` and `Cslib.DataStructure.Dictionary.KickTree.FourRussians.rank1`.
- 2-bit DNA alphabet (`Fin 4`) bit decomposition (`quadLowBit`, `quadHighBit`, `quadOfBits`)
  (§4, `main.tex:641-656`).
- `BitVec` construction (`bvOfBits`) via `Cslib.BitString.equivFin` and population count
  (`bvPopcount`) via upstream `FourRussians.popcount`, with exact bit-sum and mask-filtering APIs.
- Canonical BiRank16, QuadRank16, and Paired-Superblock parameters and a general shifted two-level
  midpoint rank reconstruction theory.
-/

public section

namespace Papers.arxiv_2602_04103

open Cslib
open Cslib.DataStructure.Dictionary.KickTree

/-! ## General Text Rank (§1, `main.tex:172-180`) -/

/-- The rank query `rank(q, c)` on a text `T` over alphabet `α`: the number of occurrences of
symbol `c` among the first `q` characters of `T` (`main.tex:172-180`). -/
def textRank {α : Type*} [DecidableEq α] (T : List α) (q : ℕ) (c : α) : ℕ :=
  (T.take q).count c

/-- Characterization of `textRank` as `List.count` on the prefix `T.take q`. -/
theorem textRank_eq_count_take {α : Type*} [DecidableEq α] (T : List α) (q : ℕ) (c : α) :
    textRank T q c = (T.take q).count c := by rfl

/-- Rank at prefix length `0` is `0`. -/
@[simp]
theorem textRank_zero {α : Type*} [DecidableEq α] (T : List α) (c : α) :
    textRank T 0 c = 0 := by
  simp [textRank]

/-- Prefix rank on an infinite/padded sequence `f : ℕ → α`: counts `i < q` with `f i = c`. -/
def seqRank {α : Type*} [DecidableEq α] (f : ℕ → α) (q : ℕ) (c : α) : ℕ :=
  ∑ i ∈ Finset.range q, if f i = c then 1 else 0

/-- Sequence rank at `0` is `0`. -/
@[simp]
theorem seqRank_zero {α : Type*} [DecidableEq α] (f : ℕ → α) (c : α) :
    seqRank f 0 c = 0 := by
  simp [seqRank]

/-- Step recurrence for `seqRank`. -/
theorem seqRank_succ {α : Type*} [DecidableEq α] (f : ℕ → α) (q : ℕ) (c : α) :
    seqRank f (q + 1) c = seqRank f q c + if f q = c then 1 else 0 := by
  rw [seqRank, seqRank, Finset.sum_range_succ]

/-- `seqRank` is bounded by the query index `q`. -/
theorem seqRank_le {α : Type*} [DecidableEq α] (f : ℕ → α) (q : ℕ) (c : α) :
    seqRank f q c ≤ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [seqRank_succ]
    split_ifs <;> omega

/-- Interval decomposition of `seqRank`: for `a ≤ b`,
`seqRank f b c = seqRank f a c + ∑ i ∈ Finset.Ico a b, [f i = c]`. -/
theorem seqRank_eq_add_sum_Ico {α : Type*} [DecidableEq α] (f : ℕ → α)
    {a b : ℕ} (hab : a ≤ b) (c : α) :
    seqRank f b c = seqRank f a c + ∑ i ∈ Finset.Ico a b, if f i = c then 1 else 0 := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [seqRank_succ, ih, Nat.add_assoc, Finset.sum_Ico_succ_top hak]

/-- `seqRank` is monotone in the query position `q`. -/
@[gcongr]
theorem seqRank_mono {α : Type*} [DecidableEq α] (f : ℕ → α)
    {a b : ℕ} (hab : a ≤ b) (c : α) :
    seqRank f a c ≤ seqRank f b c := by
  rw [seqRank_eq_add_sum_Ico f hab c]
  exact Nat.le_add_right _ _

/-- Difference bound on `seqRank`: `seqRank f b c - seqRank f a c ≤ b - a`. -/
theorem seqRank_sub_le {α : Type*} [DecidableEq α] (f : ℕ → α)
    {a b : ℕ} (hab : a ≤ b) (c : α) :
    seqRank f b c - seqRank f a c ≤ b - a := by
  rw [seqRank_eq_add_sum_Ico f hab c, Nat.add_sub_cancel_left]
  calc
    ∑ i ∈ Finset.Ico a b, (if f i = c then 1 else 0)
        ≤ ∑ _i ∈ Finset.Ico a b, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
    _ = b - a := by simp

/-- Agreement on `[0, q)` implies equal `seqRank`. -/
theorem seqRank_congr {α : Type*} [DecidableEq α] {f g : ℕ → α} {q : ℕ}
    (h : ∀ i < q, f i = g i) (c : α) :
    seqRank f q c = seqRank g q c := by
  unfold seqRank
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [h i (Finset.mem_range.mp hi)]

/-- Partition identity over a finite alphabet: summing `seqRank f q c` over all symbols
equals `q`. -/
theorem sum_seqRank_eq {α : Type*} [Fintype α] [DecidableEq α] (f : ℕ → α) (q : ℕ) :
    ∑ c : α, seqRank f q c = q := by
  unfold seqRank
  rw [Finset.sum_comm]
  have h1 : ∀ i ∈ Finset.range q, (∑ c : α, if f i = c then (1 : ℕ) else 0) = 1 := fun i _ ↦ by
    simp
  rw [Finset.sum_congr rfl h1]
  simp

/-- Zero-padding extension of a finite text `T : Fin n → α` using default symbol `d : α`. -/
def padText {α : Type*} {n : ℕ} (T : Fin n → α) (d : α) (i : ℕ) : α :=
  if h : i < n then T ⟨i, h⟩ else d

/-- `padText` agrees with `T` on in-bounds indices. -/
@[simp]
theorem padText_of_lt {α : Type*} {n : ℕ} (T : Fin n → α) (d : α) {i : ℕ} (hi : i < n) :
    padText T d i = T ⟨i, hi⟩ := by
  simp [padText, hi]

/-- `padText` equals `d` on out-of-bounds indices. -/
@[simp]
theorem padText_of_le {α : Type*} {n : ℕ} (T : Fin n → α) (d : α) {i : ℕ} (hi : n ≤ i) :
    padText T d i = d := by
  have h : ¬ i < n := Nat.not_lt.mpr hi
  simp [padText, h]

/-- `textRank` on `List.ofFn T` matches the paper's indicator sum `∑_{i < q} [t_i = c]`
(`main.tex:179`) and equals `seqRank (padText T d) q c` for every `q ≤ n` and any padding `d`. -/
theorem textRank_ofFn_eq_seqRank {α : Type*} [DecidableEq α] {n : ℕ}
    (T : Fin n → α) (d : α) {q : ℕ} (hq : q ≤ n) (c : α) :
    textRank (List.ofFn T) q c = seqRank (padText T d) q c := by
  induction q with
  | zero => simp
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_le hq
    have hlen : k < (List.ofFn T).length := by simpa using hkn
    rw [textRank, List.take_succ_eq_append_getElem hlen, List.count_append, List.count_singleton]
    have hget : (List.ofFn T)[k]'hlen = T ⟨k, hkn⟩ := List.getElem_ofFn hlen
    rw [hget, ← textRank, ih (Nat.le_of_lt hkn), seqRank_succ, padText_of_lt T d hkn]
    by_cases heq : T ⟨k, hkn⟩ = c
    · simp [heq]
    · simp [heq]

/-- Paper display equation (`main.tex:179`): for `q ≤ T.length`,
`textRank T q c = ∑ i ∈ Finset.range q, if T[i]? = some c then 1 else 0`. -/
theorem textRank_eq_sum {α : Type*} [DecidableEq α] (T : List α) {q : ℕ}
    (hq : q ≤ T.length) (c : α) :
    textRank T q c = ∑ i ∈ Finset.range q, if T[i]? = some c then 1 else 0 := by
  induction q with
  | zero => simp
  | succ k ih =>
    have hk : k < T.length := Nat.lt_of_succ_le hq
    rw [textRank, List.take_succ_eq_append_getElem hk, List.count_append, List.count_singleton,
      ← textRank, ih (Nat.le_of_lt hk), Finset.sum_range_succ, List.getElem?_eq_getElem hk]
    by_cases heq : T[k] = c
    · simp [heq]
    · simp [heq]

/-- Partition identity for `textRank` over a finite alphabet (`q ≤ T.length`). -/
theorem sum_textRank_eq {α : Type*} [Fintype α] [DecidableEq α] (T : List α)
    {q : ℕ} (hq : q ≤ T.length) :
    ∑ c : α, textRank T q c = q := by
  have hcongr : ∀ c : α,
      textRank T q c = ∑ i ∈ Finset.range q, if T[i]? = some c then 1 else 0 :=
    fun c ↦ textRank_eq_sum T hq c
  rw [Finset.sum_congr rfl fun c _ ↦ hcongr c, Finset.sum_comm]
  have h1 : ∀ i ∈ Finset.range q, (∑ c : α, if T[i]? = some c then (1 : ℕ) else 0) = 1 := by
    intro i hi
    have hlt : i < T.length := Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) hq
    rw [List.getElem?_eq_getElem hlt]
    simp
  rw [Finset.sum_congr rfl h1]
  simp

/-- `textRank` is bounded by the query index `q`. -/
theorem textRank_le {α : Type*} [DecidableEq α] (T : List α) (q : ℕ) (c : α) :
    textRank T q c ≤ q := by
  unfold textRank
  exact (List.count_le_length).trans (List.length_take_le q T)

/-- `textRank` is bounded by `T.length`. -/
theorem textRank_le_length {α : Type*} [DecidableEq α] (T : List α) (q : ℕ) (c : α) :
    textRank T q c ≤ T.length := by
  unfold textRank
  exact (List.count_le_length).trans (List.length_take_le' q T)

/-- Bit extraction for `Cslib.BitString.equivFin`: bit `i` of `equivFin n T` equals `T ⟨i, hi⟩`. -/
theorem testBit_equivFin {n : ℕ} (T : BitString n) {i : ℕ} (hi : i < n) :
    (BitString.equivFin n T).val.testBit i = T ⟨i, hi⟩ := by
  rw [BitString.val_equivFin_eq_sum]
  induction n generalizing i with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have htail :
        (∑ x : Fin m, (T x.succ).toNat * 2 ^ (x.succ : ℕ)) =
          2 * ∑ x : Fin m, (T x.succ).toNat * 2 ^ (x : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fin.val_succ, pow_succ']
      ring
    rw [Fin.val_zero, pow_zero, mul_one, htail]
    cases i with
    | zero =>
      rw [Nat.testBit_zero, Nat.add_mul_mod_self_left]
      change decide ((T 0).toNat % 2 = 1) = T 0
      cases T 0 <;> rfl
    | succ j =>
      have hj : j < m := Nat.lt_of_succ_lt_succ hi
      rw [Nat.testBit_succ]
      have hdiv :
          ((T 0).toNat + 2 * ∑ x : Fin m, (T x.succ).toNat * 2 ^ (x : ℕ)) / 2 =
            ∑ x : Fin m, (T x.succ).toNat * 2 ^ (x : ℕ) := by
        have hlt2 : (T 0).toNat < 2 := by cases T 0 <;> decide
        omega
      rw [hdiv]
      exact ih (fun x ↦ T x.succ) hj

/-- For `q ≤ n`, binary rank counts `true` bits among the first `q` positions of a
`Cslib.BitString n` (`main.tex:181-183, 492-495`). -/
def binRank {n : ℕ} (T : BitString n) (q : ℕ) : ℕ :=
  textRank (List.ofFn T) q true

/-- `binRank` equals `seqRank (padText T false) q true` for `q ≤ n`. -/
theorem binRank_eq_seqRank {n : ℕ} (T : BitString n) {q : ℕ} (hq : q ≤ n) :
    binRank T q = seqRank (padText T false) q true :=
  textRank_ofFn_eq_seqRank T false hq true

/-- `binRank` at `q = 0` is `0`. -/
@[simp]
theorem binRank_zero {n : ℕ} (T : BitString n) : binRank T 0 = 0 :=
  textRank_zero _ _

/-- `binRank` is bounded by `q`. -/
theorem binRank_le {n : ℕ} (T : BitString n) (q : ℕ) : binRank T q ≤ q :=
  textRank_le _ _ _

/-- `binRank` is bounded by `n`. -/
theorem binRank_le_length {n : ℕ} (T : BitString n) (q : ℕ) : binRank T q ≤ n := by
  unfold binRank
  simpa using textRank_le_length (List.ofFn T) q true

/-- Full-length binary rank equals `Cslib.BitString.weight T`. -/
theorem binRank_full_eq_weight {n : ℕ} (T : BitString n) :
    binRank T n = BitString.weight T := by
  unfold binRank textRank
  rw [List.take_of_length_le (by simp), BitString.count_true_ofFn]

/-- Binary rank on `Cslib.BitString n` agrees with upstream
`FourRussians.rank1 n (BitString.equivFin n T) ⟨q, _⟩`. -/
theorem binRank_eq_fourRussians_rank1 {n : ℕ} (T : BitString n) {q : ℕ} (hq : q ≤ n) :
    binRank T q =
      FourRussians.rank1 n (BitString.equivFin n T) ⟨q, Nat.lt_succ_of_le hq⟩ := by
  rw [binRank_eq_seqRank T hq, FourRussians.rank1, seqRank]
  have hsum : ∀ x : ℕ,
      ((List.range x).filter (fun i ↦ (BitString.equivFin n T).val.testBit i)).length =
        ∑ i ∈ Finset.range x, if (BitString.equivFin n T).val.testBit i = true then 1 else 0 := by
    intro x
    induction x with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
      simp only [List.filter_cons, List.filter_nil]
      cases hbit : (BitString.equivFin n T).val.testBit k <;> simp
  rw [hsum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i < n := Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) hq
  rw [padText_of_lt T false hin, testBit_equivFin T hin]

/-- Complementation for binary rank: `rank(q, false) + rank(q, true) = q` for `q ≤ n`. -/
theorem binRank_false_add_true {n : ℕ} (T : BitString n) {q : ℕ} (hq : q ≤ n) :
    textRank (List.ofFn T) q false + binRank T q = q := by
  have h := sum_textRank_eq (List.ofFn T) (by simpa using hq)
  simpa [binRank, Fintype.sum_bool, add_comm] using h

/-! ## 2-Bit DNA Alphabet (`Fin 4`) Decomposition (§4, `main.tex:641-656`) -/

/-- Low bit of a 2-bit DNA symbol `c : Fin 4` (`c & 1`). -/
def quadLowBit (c : Fin 4) : Bool :=
  c.val.testBit 0

/-- High bit of a 2-bit DNA symbol `c : Fin 4` (`c >> 1`). -/
def quadHighBit (c : Fin 4) : Bool :=
  c.val.testBit 1

/-- Explicit evaluation of `quadLowBit` on `Fin 4`. -/
theorem quadLowBit_eq_testBit (c : Fin 4) : quadLowBit c = c.val.testBit 0 := by rfl

/-- Explicit evaluation of `quadHighBit` on `Fin 4`. -/
theorem quadHighBit_eq_testBit (c : Fin 4) : quadHighBit c = c.val.testBit 1 := by rfl

/-- Reconstruct a 2-bit DNA symbol from its low and high bits. -/
def quadOfBits (lo hi : Bool) : Fin 4 :=
  ⟨lo.toNat + 2 * hi.toNat, by cases lo <;> cases hi <;> decide⟩

/-- `quadOfBits` inverts `(quadLowBit, quadHighBit)`. -/
@[simp]
theorem quadOfBits_lowBit_highBit (c : Fin 4) :
    quadOfBits (quadLowBit c) (quadHighBit c) = c := by
  fin_cases c <;> decide

/-- `quadLowBit` of `quadOfBits`. -/
@[simp]
theorem quadLowBit_ofBits (lo hi : Bool) : quadLowBit (quadOfBits lo hi) = lo := by
  cases lo <;> cases hi <;> decide

/-- `quadHighBit` of `quadOfBits`. -/
@[simp]
theorem quadHighBit_ofBits (lo hi : Bool) : quadHighBit (quadOfBits lo hi) = hi := by
  cases lo <;> cases hi <;> decide

/-- Two 2-bit symbols are equal iff both their low and high bits match. -/
theorem quad_eq_iff_bits (a c : Fin 4) :
    a = c ↔ quadLowBit a = quadLowBit c ∧ quadHighBit a = quadHighBit c := by
  fin_cases a <;> fin_cases c <;> decide

/-- Negated-transposed XOR/AND matching identity used in QuadRank (`main.tex:648-653, 908-910`):
`(xor (!low a) (low c)) && (xor (!high a) (high c)) = decide (a = c)`. -/
theorem quad_transposed_match (a c : Fin 4) :
    (xor (!quadLowBit a) (quadLowBit c) && xor (!quadHighBit a) (quadHighBit c)) =
      decide (a = c) := by
  fin_cases a <;> fin_cases c <;> decide

/-! ## `BitVec` Construction and Population Count via `Cslib` / `FourRussians` -/

/-- Construct a `BitVec w` from its `w` bits via `Cslib.BitString.equivFin`. -/
def bvOfBits {w : ℕ} (f : BitString w) : BitVec w :=
  BitVec.ofFin (BitString.equivFin w f)

/-- Bit access on `bvOfBits f`: returns `f ⟨i, hi⟩` for `i < w`. -/
theorem getLsbD_bvOfBits_of_lt {w : ℕ} (f : BitString w) {i : ℕ} (hi : i < w) :
    (bvOfBits f).getLsbD i = f ⟨i, hi⟩ := by
  unfold bvOfBits
  simp only [BitVec.getLsbD, BitVec.toNat_ofFin]
  exact testBit_equivFin f hi

/-- Out-of-bounds bit access on `bvOfBits f` is `false`. -/
theorem getLsbD_bvOfBits_of_le {w : ℕ} (f : BitString w) {i : ℕ} (hi : w ≤ i) :
    (bvOfBits f).getLsbD i = false :=
  BitVec.getLsbD_of_ge (bvOfBits f) i hi

/-- Population count of a `BitVec w`, defined directly via upstream `FourRussians.popcount`. -/
def bvPopcount {w : ℕ} (x : BitVec w) : ℕ :=
  FourRussians.popcount w x.toFin

/-- `bvPopcount` equals the sum of `x.getLsbD i` over `i ∈ Finset.range w`. -/
theorem bvPopcount_eq_sum_getLsbD {w : ℕ} (x : BitVec w) :
    bvPopcount x = ∑ i ∈ Finset.range w, (x.getLsbD i).toNat := by
  unfold bvPopcount
  rw [FourRussians.popcount_eq_sum_testBit]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [BitVec.getLsbD]

/-- `bvPopcount` equals the sum of indicators `if x.getLsbD i then 1 else 0`. -/
theorem bvPopcount_eq_sum_ite {w : ℕ} (x : BitVec w) :
    bvPopcount x = ∑ i ∈ Finset.range w, if x.getLsbD i then 1 else 0 := by
  rw [bvPopcount_eq_sum_getLsbD]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x.getLsbD i <;> simp

/-- `bvPopcount` of the zero bitvector is `0`. -/
@[simp]
theorem bvPopcount_zero (w : ℕ) : bvPopcount (0#w) = 0 := by
  simp [bvPopcount_eq_sum_ite]

/-- `bvPopcount` is bounded by the bit width `w`. -/
theorem bvPopcount_le {w : ℕ} (x : BitVec w) : bvPopcount x ≤ w := by
  rw [bvPopcount_eq_sum_ite]
  calc
    ∑ i ∈ Finset.range w, (if x.getLsbD i then 1 else 0)
        ≤ ∑ _i ∈ Finset.range w, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
    _ = w := by simp

/-- `bvPopcount` equals `Cslib.BitString.weight` of the bitvector's bit function. -/
theorem bvPopcount_eq_weight {w : ℕ} (x : BitVec w) :
    bvPopcount x = BitString.weight (fun i : Fin w ↦ x.getLsbD i.val) := by
  rw [bvPopcount_eq_sum_getLsbD, BitString.weight_eq_sum_toNat]
  exact (Fin.sum_univ_eq_sum_range (fun i ↦ (x.getLsbD i).toNat) w).symm

/-- `bvPopcount` of `bvOfBits f` equals `Cslib.BitString.weight f`. -/
theorem bvPopcount_bvOfBits {w : ℕ} (f : BitString w) :
    bvPopcount (bvOfBits f) = BitString.weight f := by
  unfold bvPopcount bvOfBits
  rw [BitVec.toFin_ofFin, FourRussians.popcount_eq_spec, Equiv.symm_apply_apply]

/-- `bvPopcount` of a bitwise-AND masked word sums only over positions where the mask bit is `1`. -/
theorem bvPopcount_and_eq_sum_filter {w : ℕ} (x mask : BitVec w) :
    bvPopcount (x &&& mask) =
      ∑ i ∈ (Finset.range w).filter (fun i ↦ mask.getLsbD i),
        if x.getLsbD i then 1 else 0 := by
  rw [bvPopcount_eq_sum_ite, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [BitVec.getLsbD_and]
  cases mask.getLsbD i <;> cases x.getLsbD i <;> simp

/-! ## Canonical BiRank16, QuadRank16, and Paired-Superblock Parameters -/

/-- BiRank16 payload bits per 512-bit cache line (`B := 512 - 16 = 496`, `main.tex:514`). -/
abbrev biBlockBits : ℕ := 496

/-- BiRank16 number of blocks per superblock (`128`, `main.tex:515, 535`). -/
abbrev biBlocksPerSuper : ℕ := 128

/-- BiRank16 bits per superblock (`S := 128 * 496 = 63488`, `main.tex:515, 535`). -/
abbrev biSuperBits : ℕ := biBlocksPerSuper * biBlockBits

/-- BiRank16 block midpoint offset (`240`, aligning `16 + 240 = 256`, `main.tex:554`). -/
abbrev biBlockMid : ℕ := 240

/-- BiRank16 superblock shift exponent (`2^11`, `main.tex:524`). -/
abbrev biShift : ℕ := 11

/-- BiRank16 inlined header bits per cache line (`16`, `main.tex:513`). -/
abbrev biHeaderBits : ℕ := 16

/-- QuadRank16 characters per 512-bit cache line (`B_4 := (512 - 4 * 16) / 2 = 224`,
`main.tex:627`). -/
abbrev quadBlockChars : ℕ := 224

/-- QuadRank16 blocks per superblock (`256`, `main.tex:628`). -/
abbrev quadBlocksPerSuper : ℕ := 256

/-- QuadRank16 characters per superblock (`S_4 := 256 * 224 = 57344`, `main.tex:628`). -/
abbrev quadSuperChars : ℕ := quadBlocksPerSuper * quadBlockChars

/-- QuadRank16 block midpoint character offset (`96`, aligning `32 + 96 = 128`,
`main.tex:675, 901, 912`). -/
abbrev quadBlockMid : ℕ := 96

/-- QuadRank16 superblock shift exponent (`2^13`, `main.tex:630`). -/
abbrev quadShift : ℕ := 13

/-- QuadRank16 characters displaced by the four 16-bit inlined deltas (`32`, `main.tex:650`). -/
abbrev quadHeaderChars : ℕ := 32

/-- Appendix B paired-superblock blocks per superblock (`256`, `main.tex:925`). -/
abbrev pairedBlocksPerSuper : ℕ := 256

/-- Appendix B paired-superblock size (`S' := 2 * S = 256 * 496 = 126976`, `main.tex:925`). -/
abbrev pairedSuperBits : ℕ := pairedBlocksPerSuper * biBlockBits

/-- Value of `biBlockBits` (`496`). -/
theorem biBlockBits_val : biBlockBits = 496 := rfl

/-- Value of `biBlocksPerSuper` (`128`). -/
theorem biBlocksPerSuper_val : biBlocksPerSuper = 128 := rfl

/-- Value of `biSuperBits` (`63488`). -/
theorem biSuperBits_val : biSuperBits = 63488 := rfl

/-- Value of `biBlockMid` (`240`). -/
theorem biBlockMid_val : biBlockMid = 240 := rfl

/-- Value of `biShift` (`11`). -/
theorem biShift_val : biShift = 11 := rfl

/-- Value of `biHeaderBits` (`16`). -/
theorem biHeaderBits_val : biHeaderBits = 16 := rfl

/-- Value of `quadBlockChars` (`224`). -/
theorem quadBlockChars_val : quadBlockChars = 224 := rfl

/-- Value of `quadBlocksPerSuper` (`256`). -/
theorem quadBlocksPerSuper_val : quadBlocksPerSuper = 256 := rfl

/-- Value of `quadSuperChars` (`57344`). -/
theorem quadSuperChars_val : quadSuperChars = 57344 := rfl

/-- Value of `quadBlockMid` (`96`). -/
theorem quadBlockMid_val : quadBlockMid = 96 := rfl

/-- Value of `quadShift` (`13`). -/
theorem quadShift_val : quadShift = 13 := rfl

/-- Value of `quadHeaderChars` (`32`). -/
theorem quadHeaderChars_val : quadHeaderChars = 32 := rfl

/-- Value of `pairedBlocksPerSuper` (`256`). -/
theorem pairedBlocksPerSuper_val : pairedBlocksPerSuper = 256 := rfl

/-- Value of `pairedSuperBits` (`126976`). -/
theorem pairedSuperBits_val : pairedSuperBits = 126976 := rfl

/-! ## General Shifted Two-Level Midpoint Rank Backbone -/

/-- Shifted L1 superblock offset `⌊rank(i * (K * B), c) / 2^d⌋`. -/
def twoLevelSuperOffset {α : Type*} [DecidableEq α] (f : ℕ → α)
    (B K d : ℕ) (i : ℕ) (c : α) : ℕ :=
  seqRank f (i * (K * B)) c / 2 ^ d

/-- Upper bound on `twoLevelSuperOffset` from the superblock starting position. -/
theorem twoLevelSuperOffset_lt_of_lt {α : Type*} [DecidableEq α] (f : ℕ → α)
    {B K d m : ℕ} {i : ℕ} (hi : i * (K * B) < m * 2 ^ d) (c : α) :
    twoLevelSuperOffset f B K d i c < m := by
  unfold twoLevelSuperOffset
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)]
  exact lt_of_le_of_lt (seqRank_le f _ c) hi

/-- Unshifted L2 midpoint block delta `rank(j * B + M, c) - 2^d * s_{⌊j / K⌋}`. -/
def twoLevelBlockDelta {α : Type*} [DecidableEq α] (f : ℕ → α)
    (B K M d : ℕ) (j : ℕ) (c : α) : ℕ :=
  seqRank f (j * B + M) c - 2 ^ d * twoLevelSuperOffset f B K d (j / K) c

/-- The superblock base `2^d * s_{⌊j / K⌋}` never exceeds `rank(j * B + M, c)`. -/
theorem twoLevelSuper_mul_le_mid {α : Type*} [DecidableEq α] (f : ℕ → α)
    (B K M d : ℕ) (j : ℕ) (c : α) :
    2 ^ d * twoLevelSuperOffset f B K d (j / K) c ≤ seqRank f (j * B + M) c := by
  have h1 : 2 ^ d * (seqRank f ((j / K) * (K * B)) c / 2 ^ d) ≤
      seqRank f ((j / K) * (K * B)) c :=
    Nat.mul_div_le _ _
  have h2 : (j / K) * (K * B) ≤ j * B + M := by
    have hdiv : (j / K) * K ≤ j := Nat.div_mul_le_self j K
    calc
      (j / K) * (K * B) = (j / K) * K * B := by ring
      _ ≤ j * B := Nat.mul_le_mul_right B hdiv
      _ ≤ j * B + M := Nat.le_add_right _ _
  exact h1.trans (seqRank_mono f h2 c)

/-- Exact midpoint reconstruction:
`2^d * s_{⌊q / (K * B)⌋} + b_{⌊q / B⌋} = rank(⌊q / B⌋ * B + M, c)`. -/
theorem twoLevel_mid_reconstruct {α : Type*} [DecidableEq α] (f : ℕ → α)
    (B K M d : ℕ) (q : ℕ) (c : α) :
    2 ^ d * twoLevelSuperOffset f B K d (q / (K * B)) c +
      twoLevelBlockDelta f B K M d (q / B) c =
      seqRank f ((q / B) * B + M) c := by
  have hdiv : q / B / K = q / (K * B) := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  unfold twoLevelBlockDelta
  rw [hdiv]
  have hle : 2 ^ d * twoLevelSuperOffset f B K d (q / (K * B)) c ≤
      seqRank f ((q / B) * B + M) c := by
    rw [← hdiv]
    exact twoLevelSuper_mul_le_mid f B K M d (q / B) c
  omega

/-- Exact upper bound on `twoLevelBlockDelta`:
`b_j ≤ (K - 1) * B + M + (2^d - 1)` whenever `0 < K`. -/
theorem twoLevelBlockDelta_le {α : Type*} [DecidableEq α] (f : ℕ → α)
    {B K M d : ℕ} (hK : 0 < K) (j : ℕ) (c : α) :
    twoLevelBlockDelta f B K M d j c ≤ (K - 1) * B + M + (2 ^ d - 1) := by
  unfold twoLevelBlockDelta twoLevelSuperOffset
  set i := j / K
  have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
  have hrem : seqRank f (i * (K * B)) c - 2 ^ d * (seqRank f (i * (K * B)) c / 2 ^ d) ≤
      2 ^ d - 1 := by
    have hmod := Nat.div_add_mod (seqRank f (i * (K * B)) c) (2 ^ d)
    have hlt := Nat.mod_lt (seqRank f (i * (K * B)) c) hpos
    omega
  have hij_le : i * (K * B) ≤ j * B + M := by
    have hdiv : i * K ≤ j := Nat.div_mul_le_self j K
    calc
      i * (K * B) = i * K * B := by ring
      _ ≤ j * B := Nat.mul_le_mul_right B hdiv
      _ ≤ j * B + M := Nat.le_add_right _ _
  have hdiff : seqRank f (j * B + M) c - seqRank f (i * (K * B)) c ≤ (K - 1) * B + M := by
    have hsub := seqRank_sub_le f hij_le c
    have hj_lt : j ≤ i * K + (K - 1) := by
      have hdm : i * K + j % K = j := by
        simpa [i, Nat.mul_comm] using Nat.div_add_mod j K
      have hml := Nat.mod_lt j hK
      omega
    have hspan : j * B + M - i * (K * B) ≤ (K - 1) * B + M := by
      have hmul : j * B ≤ (i * K + (K - 1)) * B := Nat.mul_le_mul_right B hj_lt
      have heq : (i * K + (K - 1)) * B = i * (K * B) + (K - 1) * B := by ring
      omega
    exact hsub.trans hspan
  have hmono : seqRank f (i * (K * B)) c ≤ seqRank f (j * B + M) c :=
    seqRank_mono f hij_le c
  have hmul_le : 2 ^ d * (seqRank f (i * (K * B)) c / 2 ^ d) ≤ seqRank f (i * (K * B)) c :=
    Nat.mul_div_le _ _
  omega

/-- Unsigned no-underflow theorem: when `q < ⌊q / B⌋ * B + M`, the suffix count in
`[q, ⌊q / B⌋ * B + M)` never exceeds the block delta `b_{⌊q / B⌋}`. -/
theorem twoLevel_suffix_le_blockDelta {α : Type*} [DecidableEq α] (f : ℕ → α)
    {B K M d : ℕ} (q : ℕ) (hq : q < (q / B) * B + M) (c : α) :
    (∑ k ∈ Finset.Ico q ((q / B) * B + M), if f k = c then 1 else 0) ≤
      twoLevelBlockDelta f B K M d (q / B) c := by
  have hle_q : (q / B / K) * (K * B) ≤ q := by
    have h1 : (q / B / K) * K ≤ q / B := Nat.div_mul_le_self (q / B) K
    have h2 : (q / B) * B ≤ q := Nat.div_mul_le_self q B
    calc
      (q / B / K) * (K * B) = (q / B / K) * K * B := by ring
      _ ≤ (q / B) * B := Nat.mul_le_mul_right B h1
      _ ≤ q := h2
  have hmul : 2 ^ d * twoLevelSuperOffset f B K d (q / B / K) c ≤ seqRank f q c :=
    (Nat.mul_div_le _ _).trans (seqRank_mono f hle_q c)
  have hsplit := seqRank_eq_add_sum_Ico f (Nat.le_of_lt hq) c
  unfold twoLevelBlockDelta
  omega

/-- Bidirectional two-level rank identity in `ℕ` (Eq. (1) pattern, `main.tex:566-572, 658-662`):
using `delta - suffix` when `q < j * B + M` and `delta + prefix` when `q ≥ j * B + M`. -/
theorem twoLevel_query_eq_seqRank {α : Type*} [DecidableEq α] (f : ℕ → α)
    (B K M d : ℕ) (q : ℕ) (c : α) :
    2 ^ d * twoLevelSuperOffset f B K d (q / (K * B)) c +
      (if q < (q / B) * B + M then
        twoLevelBlockDelta f B K M d (q / B) c -
          ∑ k ∈ Finset.Ico q ((q / B) * B + M), if f k = c then 1 else 0
      else
        twoLevelBlockDelta f B K M d (q / B) c +
          ∑ k ∈ Finset.Ico ((q / B) * B + M) q, if f k = c then 1 else 0) =
      seqRank f q c := by
  have hmid := twoLevel_mid_reconstruct f B K M d q c
  split_ifs with hlt
  · have hsuf := twoLevel_suffix_le_blockDelta (K := K) (d := d) f q hlt c
    have hsplit := seqRank_eq_add_sum_Ico f (Nat.le_of_lt hlt) c
    omega
  · have hge : (q / B) * B + M ≤ q := Nat.le_of_not_lt hlt
    have hsplit := seqRank_eq_add_sum_Ico f hge c
    omega

/-- Bidirectional two-level rank identity in `ℤ`, matching the signed display Eq. (1)
(`main.tex:566-572`). -/
theorem twoLevel_query_int_eq_seqRank {α : Type*} [DecidableEq α] (f : ℕ → α)
    (B K M d : ℕ) (q : ℕ) (c : α) :
    ((2 ^ d * twoLevelSuperOffset f B K d (q / (K * B)) c +
      twoLevelBlockDelta f B K M d (q / B) c : ℕ) : ℤ) +
      (if (q / B) * B + M ≤ q then
        ((∑ k ∈ Finset.Ico ((q / B) * B + M) q, if f k = c then 1 else 0 : ℕ) : ℤ)
      else
        -((∑ k ∈ Finset.Ico q ((q / B) * B + M), if f k = c then 1 else 0 : ℕ) : ℤ)) =
      (seqRank f q c : ℤ) := by
  have hmid := twoLevel_mid_reconstruct f B K M d q c
  split_ifs with hge
  · have hsplit := seqRank_eq_add_sum_Ico f hge c
    omega
  · have hlt : q < (q / B) * B + M := Nat.lt_of_not_ge hge
    have hsplit := seqRank_eq_add_sum_Ico f (Nat.le_of_lt hlt) c
    omega

end Papers.arxiv_2602_04103
