module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishant Garg, "Engineering Practical
   Succinct Bit Vectors: A Space-Time Pareto Analysis on Apple Silicon ARM64 Cores",
   arXiv:2605.25528, https://arxiv.org/abs/2605.25528. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.DataStructure.Dictionary.KickTree.Metadata
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2605_25528.Basic

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.NormNum

/-!
# RRR Block Coding: Class/Offset Bijection, Lookup Tables, and Offset Bit-Widths

Formalization of the Raman–Raman–Rao (RRR) block-level coding scheme (`b = 15`), lexicographical
class/offset bijection, precomputed lookup tables (`CLASS_TABLE`, `OFFSET_TABLE`, `DECODE_TABLE`),
offset bit-width formula `W(c) = ⌈log₂ C(15, c)⌉` (Equation (4)), zero-offset boundary bypass, and
class complement identity (Equation (8)) from Sections 3.3, 3.4, and 4.3 of Ishant Garg,
*"Engineering Practical Succinct Bit Vectors: A Space-Time Pareto Analysis on Apple Silicon ARM64
Cores"* (`arXiv:2605.25528`).

## Main definitions

* `Papers.arxiv_2605_25528.rrrClass`: popcount class `c ∈ Fin (b + 1)` of a `b`-bit block.
* `Papers.arxiv_2605_25528.lexRank` / `Papers.arxiv_2605_25528.lexUnrank`: Pascal-triangle
  lexicographical ranking and unranking among all `C(b, c)` blocks of weight `c`.
* `Papers.arxiv_2605_25528.rrrBlockEquiv`: exact bijection
  `BitString b ≃ Σ c : Fin (b + 1), Fin (Nat.choose b c.val)`.
* `Papers.arxiv_2605_25528.classTable`, `Papers.arxiv_2605_25528.offsetTable`,
  `Papers.arxiv_2605_25528.decodeTable`: the three `b = 15` lookup tables (§3.3.2).
* `Papers.arxiv_2605_25528.rrrOffsetWidth` / `Papers.arxiv_2605_25528.rrrOffsetWidth15`:
  offset bit-width `W(c) = Nat.clog 2 (Nat.choose b c)` (Equation (4)).

## Main results

* `Papers.arxiv_2605_25528.lexRank_strictMono_lex`: `lexRank` is strictly order-preserving for
  lexicographical order on each fixed-weight class.
* `Papers.arxiv_2605_25528.decodeTable_classTable_offsetTable`: universal round-trip
  correctness across all `2 ^ 15 = 32768` 15-bit blocks (§3.3.2, §4.3).
* `Papers.arxiv_2605_25528.rrrOffsetWidth_eq_ceil_logb`: Equation (4),
  `(W(c) : ℤ) = ⌈Real.logb 2 (Nat.choose b c : ℝ)⌉`.
* `Papers.arxiv_2605_25528.rrrOffsetWidth15_zero`,
  `Papers.arxiv_2605_25528.rrrOffsetWidth15_fifteen`,
  `Papers.arxiv_2605_25528.rrrOffsetWidth15_seven`,
  `Papers.arxiv_2605_25528.rrrOffsetWidth15_le_13`: boundary zeros (`W(0) = W(15) = 0`) and
  maximum width (`W(7) = W(8) = 13`).
* `Papers.arxiv_2605_25528.rank1_of_class_zero` and
  `Papers.arxiv_2605_25528.rank1_of_class_full`: boundary zero-offset bypass (§3.3.1, §5.2).
* `Papers.arxiv_2605_25528.rrrZerosInBlock_eq_sub_class`: Equation (8),
  `zeros_in_block = 15 - c`.
-/

public section

namespace Papers.arxiv_2605_25528

open Cslib
open Cslib.DataStructure.Dictionary.KickTree

/-! ### RRR Parameters -/

/-- RRR block size `b = 15` bits (`main.tex:58, 102`). -/
def rrrBlockSize : ℕ := 15

/-- Number of 15-bit blocks grouped into each RRR superblock (`16`, `main.tex:136`). -/
def rrrSuperblockBlocks : ℕ := 16

/-- RRR superblock size `16 × 15 = 240` bits (`main.tex:136`). -/
def rrrSuperblockSize : ℕ := 240

/-- Maximum binomial coefficient for `b = 15`: `C(15, 7) = C(15, 8) = 6435` (`main.tex:126, 133`).
-/
def rrrMaxChoose : ℕ := 6435

/-- `16` blocks of `15` bits form a `240`-bit superblock (`main.tex:136`). -/
theorem rrrSuperblockSize_eq :
    rrrSuperblockBlocks * rrrBlockSize = rrrSuperblockSize := by
  decide

/-- Value of `rrrBlockSize`. -/
theorem rrrBlockSize_eq : rrrBlockSize = 15 := by rfl

/-- Value of `rrrSuperblockBlocks`. -/
theorem rrrSuperblockBlocks_eq : rrrSuperblockBlocks = 16 := by rfl

/-- Value of `rrrSuperblockSize`. -/
theorem rrrSuperblockSize_eq_240 : rrrSuperblockSize = 240 := by rfl

/-- Positivity of `rrrBlockSize`. -/
theorem rrrBlockSize_pos : 0 < rrrBlockSize := by decide

/-- Positivity of `rrrSuperblockBlocks`. -/
theorem rrrSuperblockBlocks_pos : 0 < rrrSuperblockBlocks := by decide

/-- Positivity of `rrrSuperblockSize`. -/
theorem rrrSuperblockSize_pos : 0 < rrrSuperblockSize := by decide

/-! ### Block Class and Lexicographical Rank/Unrank Bijection -/

/-- The RRR class `c ∈ [0, b]` of a `b`-bit block is its popcount `BitString.weight x`
(`main.tex:107`). -/
def rrrClass {b : ℕ} (x : BitString b) : Fin (b + 1) :=
  ⟨BitString.weight x, Nat.lt_succ_of_le (BitString.weight_le_length x)⟩

/-- Numeric value of `rrrClass x` equals `BitString.weight x`. -/
@[simp]
theorem rrrClass_val {b : ℕ} (x : BitString b) : (rrrClass x).val = BitString.weight x := by
  rfl

/-- Lexicographical rank (offset `o`) of a `b`-bit block `x` among all `C(b, weight x)` blocks
with the same popcount, ordered lexicographically from index `0` to `b - 1` (`false < true`,
`main.tex:108`). -/
def lexRank : {b : ℕ} → BitString b → ℕ
  | 0, _ => 0
  | b + 1, x =>
    if x 0 then
      Nat.choose b (BitString.weight x) + lexRank (Fin.tail x)
    else
      lexRank (Fin.tail x)

/-- Inverse of `lexRank`: reconstruct the unique `b`-bit block of weight `c` and lexicographical
offset `o < C(b, c)`. -/
def lexUnrank : (b : ℕ) → ℕ → ℕ → BitString b
  | 0, _, _ => fun i ↦ i.elim0
  | b + 1, c, o =>
    if o < Nat.choose b c then
      Fin.cons false (lexUnrank b c o)
    else
      Fin.cons true (lexUnrank b (c - 1) (o - Nat.choose b c))

private theorem weight_tail_eq {b : ℕ} (x : BitString (b + 1)) :
    BitString.weight x = (x 0).toNat + BitString.weight (Fin.tail x) :=
  BitString.weight_cons_succ x

private theorem weight_cons_bool {b : ℕ} (a : Bool) (t : BitString b) :
    BitString.weight (Fin.cons a t) = a.toNat + BitString.weight t := by
  simpa [Fin.tail_cons] using BitString.weight_cons_succ (Fin.cons a t)

/-- Every `b`-bit block has lexicographical rank strictly below `C(b, weight x)`. -/
theorem lexRank_lt_choose : ∀ {b : ℕ} (x : BitString b),
    lexRank x < Nat.choose b (BitString.weight x)
  | 0, x => by
    have hw : BitString.weight x = 0 := Nat.eq_zero_of_le_zero (BitString.weight_le_length x)
    simp [lexRank, hw]
  | b + 1, x => by
    unfold lexRank
    have hwt := weight_tail_eq x
    cases hx0 : x 0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hx0, Bool.toNat_false, zero_add] at hwt
      rw [hwt]
      have hih := lexRank_lt_choose (Fin.tail x)
      cases hcw : BitString.weight (Fin.tail x) with
      | zero => simpa [hcw] using hih
      | succ k =>
        rw [hcw] at hih
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
        omega
    | true =>
      simp only [↓reduceIte]
      rw [hx0, Bool.toNat_true] at hwt
      have hih := lexRank_lt_choose (Fin.tail x)
      rw [hwt, Nat.add_comm 1, Nat.choose_succ_succ, Nat.succ_eq_add_one]
      omega

/-- Unranking a valid `(c, o)` pair with `c ≤ b` and `o < C(b, c)` produces a block of weight `c`.
-/
theorem weight_lexUnrank : ∀ (b c o : ℕ), c ≤ b → o < Nat.choose b c →
    BitString.weight (lexUnrank b c o) = c
  | 0, c, o, hcb, _ => by
    have hc : c = 0 := Nat.eq_zero_of_le_zero hcb
    subst hc
    exact Nat.eq_zero_of_le_zero (BitString.weight_le_length _)
  | b + 1, c, o, hcb, ho => by
    unfold lexUnrank
    split_ifs with hlt
    · rw [weight_cons_bool, Bool.toNat_false, zero_add]
      have hcb' : c ≤ b := by
        by_contra hgt
        have hch : Nat.choose b c = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hgt)
        omega
      exact weight_lexUnrank b c o hcb' hlt
    · rw [weight_cons_bool, Bool.toNat_true]
      have hc_pos : 1 ≤ c := by
        by_contra hc0
        have hc' : c = 0 := by omega
        subst hc'
        simp only [Nat.choose_zero_right, Nat.lt_one_iff] at hlt ho
        exact hlt ho
      have hchoose : Nat.choose (b + 1) c = Nat.choose b (c - 1) + Nat.choose b c := by
        conv_lhs => rw [← Nat.sub_add_cancel hc_pos, Nat.choose_succ_succ]
        rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hc_pos]
      have ho' : o - Nat.choose b c < Nat.choose b (c - 1) := by omega
      have hih := weight_lexUnrank b (c - 1) (o - Nat.choose b c) (by omega) ho'
      omega

/-- Left-inverse property: unranking `(weight x, lexRank x)` recovers `x` exactly. -/
theorem lexUnrank_lexRank : ∀ {b : ℕ} (x : BitString b),
    lexUnrank b (BitString.weight x) (lexRank x) = x
  | 0, x => by
    funext i
    exact i.elim0
  | b + 1, x => by
    unfold lexRank lexUnrank
    have hwt := weight_tail_eq x
    cases hx0 : x 0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hx0, Bool.toNat_false, zero_add] at hwt
      have hlt : lexRank (Fin.tail x) < Nat.choose b (BitString.weight x) := by
        rw [hwt]
        exact lexRank_lt_choose (Fin.tail x)
      simp only [hlt, ↓reduceIte]
      rw [hwt, lexUnrank_lexRank (Fin.tail x)]
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [hx0]
      · intro j; simp [Fin.tail]
    | true =>
      simp only [↓reduceIte]
      rw [hx0, Bool.toNat_true] at hwt
      have hnot : ¬ (Nat.choose b (BitString.weight x) + lexRank (Fin.tail x) <
          Nat.choose b (BitString.weight x)) := by omega
      simp only [hnot, ↓reduceIte]
      have hsub1 : BitString.weight x - 1 = BitString.weight (Fin.tail x) := by omega
      have hsub2 : Nat.choose b (BitString.weight x) + lexRank (Fin.tail x) -
          Nat.choose b (BitString.weight x) = lexRank (Fin.tail x) := by omega
      rw [hsub1, hsub2, lexUnrank_lexRank (Fin.tail x)]
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [hx0]
      · intro j; simp [Fin.tail]

/-- Right-inverse property: ranking `lexUnrank b c o` recovers `o` whenever `c ≤ b` and
`o < C(b, c)`. -/
theorem lexRank_lexUnrank : ∀ (b c o : ℕ), c ≤ b → o < Nat.choose b c →
    lexRank (lexUnrank b c o) = o
  | 0, c, o, hcb, ho => by
    have hc : c = 0 := Nat.eq_zero_of_le_zero hcb
    subst hc
    simp only [Nat.choose_self] at ho
    simp only [lexRank]
    omega
  | b + 1, c, o, hcb, ho => by
    unfold lexUnrank
    split_ifs with hlt
    · unfold lexRank
      simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, Fin.tail_cons]
      have hcb' : c ≤ b := by
        by_contra hgt
        have hch : Nat.choose b c = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hgt)
        omega
      exact lexRank_lexUnrank b c o hcb' hlt
    · have hc_pos : 1 ≤ c := by
        by_contra hc0
        have hc' : c = 0 := by omega
        subst hc'
        simp only [Nat.choose_zero_right, Nat.lt_one_iff] at hlt ho
        exact hlt ho
      have hchoose : Nat.choose (b + 1) c = Nat.choose b (c - 1) + Nat.choose b c := by
        conv_lhs => rw [← Nat.sub_add_cancel hc_pos, Nat.choose_succ_succ]
        rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hc_pos]
      have ho' : o - Nat.choose b c < Nat.choose b (c - 1) := by omega
      have hwt_tail : BitString.weight (lexUnrank b (c - 1) (o - Nat.choose b c)) = c - 1 :=
        weight_lexUnrank b (c - 1) (o - Nat.choose b c) (by omega) ho'
      have hwt_full :
          BitString.weight (Fin.cons true (lexUnrank b (c - 1) (o - Nat.choose b c))) = c := by
        rw [weight_cons_bool, Bool.toNat_true, hwt_tail]
        omega
      unfold lexRank
      simp only [Fin.cons_zero, ↓reduceIte, Fin.tail_cons]
      rw [hwt_full, lexRank_lexUnrank b (c - 1) (o - Nat.choose b c) (by omega) ho']
      omega

/-- Exact lexicographical order-preservation (`main.tex:108`): within any fixed weight class,
`lexRank x < lexRank y` iff `List.ofFn x < List.ofFn y` in lexicographical order (`false < true`).
-/
theorem lexRank_strictMono_lex : ∀ {b : ℕ} {x y : BitString b},
    BitString.weight x = BitString.weight y →
    (List.ofFn x < List.ofFn y ↔ lexRank x < lexRank y)
  | 0, _, _, _ => by
    simp [lexRank]
  | b + 1, x, y, hwt => by
    rw [List.ofFn_succ, List.ofFn_succ]
    have hwx := weight_tail_eq x
    have hwy := weight_tail_eq y
    change (x 0 :: List.ofFn (Fin.tail x) < y 0 :: List.ofFn (Fin.tail y)) ↔ _
    cases hx0 : x 0 <;> cases hy0 : y 0
    · -- both `false`
      have htail : BitString.weight (Fin.tail x) = BitString.weight (Fin.tail y) := by
        rw [hx0, Bool.toNat_false, zero_add] at hwx
        rw [hy0, Bool.toNat_false, zero_add] at hwy
        omega
      rw [lexRank, lexRank, hx0, hy0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← lexRank_strictMono_lex htail]
      constructor
      · intro h; cases h with
        | rel hlt => cases hlt
        | cons htl => exact htl
      · exact List.Lex.cons
    · -- `x 0 = false`, `y 0 = true`
      have hlhs : false :: List.ofFn (Fin.tail x) < true :: List.ofFn (Fin.tail y) :=
        List.Lex.rel (by decide)
      have hrx : lexRank x < Nat.choose b (BitString.weight x) := by
        rw [lexRank, hx0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hx0, Bool.toNat_false, zero_add] at hwx
        rw [hwx]
        exact lexRank_lt_choose (Fin.tail x)
      have hry : Nat.choose b (BitString.weight x) ≤ lexRank y := by
        rw [lexRank, hy0, hwt]
        simp only [↓reduceIte]
        exact Nat.le_add_right _ _
      exact ⟨fun _ ↦ lt_of_lt_of_le hrx hry, fun _ ↦ hlhs⟩
    · -- `x 0 = true`, `y 0 = false`
      have hlhs : ¬ (true :: List.ofFn (Fin.tail x) < false :: List.ofFn (Fin.tail y)) := by
        intro h
        cases h with
        | rel hlt => cases hlt
      have hry : lexRank y < Nat.choose b (BitString.weight y) := by
        rw [lexRank, hy0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hy0, Bool.toNat_false, zero_add] at hwy
        rw [hwy]
        exact lexRank_lt_choose (Fin.tail y)
      have hrx : Nat.choose b (BitString.weight y) ≤ lexRank x := by
        rw [lexRank, hx0, ← hwt]
        simp only [↓reduceIte]
        exact Nat.le_add_right _ _
      have hrhs : ¬ (lexRank x < lexRank y) := by omega
      exact ⟨fun h ↦ (hlhs h).elim, fun h ↦ (hrhs h).elim⟩
    · -- both `true`
      have htail : BitString.weight (Fin.tail x) = BitString.weight (Fin.tail y) := by
        rw [hx0, Bool.toNat_true] at hwx
        rw [hy0, Bool.toNat_true] at hwy
        omega
      rw [lexRank, lexRank, hx0, hy0, hwt]
      simp only [↓reduceIte, Nat.add_lt_add_iff_left]
      rw [← lexRank_strictMono_lex htail]
      constructor
      · intro h; cases h with
        | rel hlt => cases hlt
        | cons htl => exact htl
      · exact List.Lex.cons

/-- Exact RRR bijection between `b`-bit blocks and `(class, offset)` pairs
`Σ c : Fin (b + 1), Fin (Nat.choose b c.val)` (`main.tex:105-109`). -/
def rrrBlockEquiv (b : ℕ) : BitString b ≃ Σ c : Fin (b + 1), Fin (Nat.choose b c.val) where
  toFun x := ⟨rrrClass x, ⟨lexRank x, lexRank_lt_choose x⟩⟩
  invFun p := lexUnrank b p.1.val p.2.val
  left_inv x := lexUnrank_lexRank x
  right_inv p := by
    rcases p with ⟨⟨c, hc⟩, ⟨o, ho⟩⟩
    have hcb : c ≤ b := Nat.le_of_lt_succ hc
    have hw : BitString.weight (lexUnrank b c o) = c := weight_lexUnrank b c o hcb ho
    have hr : lexRank (lexUnrank b c o) = o := lexRank_lexUnrank b c o hcb ho
    refine Sigma.ext (Fin.ext hw) ?_
    exact (Fin.heq_ext_iff (by simp [rrrClass, hw])).mpr hr

/-! ### Offset Bit-Width `W(c)` (Equation (4), `main.tex:113, 126`) -/

/-- Offset bit-width `W_b(c) = ⌈log₂ C(b, c)⌉` computed via `Nat.clog 2 (Nat.choose b c)`. -/
def rrrOffsetWidth (b c : ℕ) : ℕ :=
  Nat.clog 2 (Nat.choose b c)

/-- Offset bit-width `W(c) = ⌈log₂ C(15, c)⌉` for `b = 15` (Equation (4), `main.tex:113`). -/
def rrrOffsetWidth15 (c : ℕ) : ℕ :=
  rrrOffsetWidth rrrBlockSize c

/-- **Equation (4)** (`main.tex:113`): for all `c ≤ b`, `rrrOffsetWidth b c` equals the real
ceiling `⌈log₂ C(b, c)⌉`. -/
theorem rrrOffsetWidth_eq_ceil_logb {b c : ℕ} (hcb : c ≤ b) :
    (rrrOffsetWidth b c : ℤ) = ⌈Real.logb 2 (Nat.choose b c : ℝ)⌉ := by
  unfold rrrOffsetWidth
  set n := Nat.choose b c
  have hn_pos : 0 < n := Nat.choose_pos hcb
  by_cases hn1 : n = 1
  · simp [hn1]
  · have hn_gt : 1 < n := by omega
    set k := Nat.clog 2 n
    have hk_pos : 0 < k := Nat.clog_pos (by omega) hn_gt
    have hle : n ≤ 2 ^ k := Nat.le_pow_clog (by omega) n
    have hlt : 2 ^ (k - 1) < n :=
      Nat.pow_pred_clog_lt_self 2 hn_gt
    symm
    rw [Int.ceil_eq_iff]
    constructor
    · have hcast : ((2 : ℝ) ^ (k - 1)) < (n : ℝ) := by exact_mod_cast hlt
      have hlog_lt : Real.logb 2 ((2 : ℝ) ^ (k - 1)) < Real.logb 2 (n : ℝ) :=
        Real.logb_lt_logb (by norm_num) (by positivity) hcast
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog_lt
      have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]
      rw [hsub] at hlog_lt
      exact_mod_cast hlog_lt
    · have hcast : (n : ℝ) ≤ ((2 : ℝ) ^ k) := by exact_mod_cast hle
      have hlog_le : Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ k) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hcast
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog_le
      exact_mod_cast hlog_le

/-- **Equation (4)** (`main.tex:113`) specialized to `b = 15`: for all `c ≤ 15`,
`rrrOffsetWidth15 c` equals `⌈log₂ C(15, c)⌉`. -/
theorem rrrOffsetWidth15_eq_ceil_logb {c : ℕ} (hc : c ≤ 15) :
    (rrrOffsetWidth15 c : ℤ) = ⌈Real.logb 2 (Nat.choose 15 c : ℝ)⌉ :=
  rrrOffsetWidth_eq_ceil_logb (b := 15) hc

/-- Every offset `lexRank x` fits strictly inside `W_b(weight x)` bits (`< 2 ^ W_b(weight x)`). -/
theorem lexRank_lt_two_pow_width {b : ℕ} (x : BitString b) :
    lexRank x < 2 ^ rrrOffsetWidth b (BitString.weight x) :=
  lt_of_lt_of_le (lexRank_lt_choose x) (Nat.le_pow_clog (by omega) _)

/-- Every 15-bit block offset fits strictly inside `W(weight x)` bits. -/
theorem lexRank_lt_two_pow_width15 (x : BitString rrrBlockSize) :
    lexRank x < 2 ^ rrrOffsetWidth15 (BitString.weight x) :=
  lexRank_lt_two_pow_width x

/-- Symmetry of offset bit-width: `W_b(b - c) = W_b(c)` for `c ≤ b`. -/
theorem rrrOffsetWidth_symm {b c : ℕ} (hcb : c ≤ b) :
    rrrOffsetWidth b (b - c) = rrrOffsetWidth b c := by
  unfold rrrOffsetWidth
  rw [Nat.choose_symm hcb]

/-- Symmetry of `W(c)` for `b = 15`: `W(15 - c) = W(c)` for `c ≤ 15`. -/
theorem rrrOffsetWidth15_symm {c : ℕ} (hc : c ≤ rrrBlockSize) :
    rrrOffsetWidth15 (rrrBlockSize - c) = rrrOffsetWidth15 c :=
  rrrOffsetWidth_symm hc

/-- Exact values of `C(15, 0) = C(15, 15) = 1` and `C(15, 7) = C(15, 8) = 6435`
(`main.tex:126`). -/
theorem choose_15_boundaries_and_peaks :
    Nat.choose 15 0 = 1 ∧ Nat.choose 15 15 = 1 ∧
      Nat.choose 15 7 = rrrMaxChoose ∧ Nat.choose 15 8 = rrrMaxChoose := by
  decide

/-- Every binomial coefficient `C(15, c)` is bounded above by `6435` (`main.tex:126, 133`). -/
theorem choose_15_le_max (c : ℕ) : Nat.choose 15 c ≤ rrrMaxChoose := by
  by_cases hc : c ≤ 15
  · have hfin : ∀ k : Fin 16, Nat.choose 15 k.val ≤ rrrMaxChoose := by decide
    exact hfin ⟨c, Nat.lt_succ_of_le hc⟩
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hc)]
    exact Nat.zero_le _

/-- `C(15, c) = 6435` holds if and only if `c = 7` or `c = 8` (`main.tex:126`). -/
theorem choose_15_eq_max_iff (c : ℕ) : Nat.choose 15 c = rrrMaxChoose ↔ c = 7 ∨ c = 8 := by
  by_cases hc : c ≤ 15
  · have hfin : ∀ k : Fin 16, Nat.choose 15 k.val = rrrMaxChoose ↔ k.val = 7 ∨ k.val = 8 := by
      decide
    exact hfin ⟨c, Nat.lt_succ_of_le hc⟩
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hc)]
    constructor
    · intro h; simp [rrrMaxChoose] at h
    · rintro (rfl | rfl) <;> omega

/-- Exact boundary and peak offset bit-widths (`main.tex:126`): `W(0) = W(15) = 0` and
`W(7) = W(8) = 13`. -/
theorem rrrOffsetWidth15_boundaries_and_peaks :
    rrrOffsetWidth15 0 = 0 ∧ rrrOffsetWidth15 15 = 0 ∧
      rrrOffsetWidth15 7 = 13 ∧ rrrOffsetWidth15 8 = 13 := by
  decide

/-- Exact characterization of zero-bit offsets (`main.tex:124, 126`): for `c ≤ 15`,
`W(c) = 0 ↔ c = 0 ∨ c = 15`. -/
theorem rrrOffsetWidth15_eq_zero_iff {c : ℕ} (hc : c ≤ 15) :
    rrrOffsetWidth15 c = 0 ↔ c = 0 ∨ c = 15 := by
  have hfin : ∀ k : Fin 16, rrrOffsetWidth15 k.val = 0 ↔ k.val = 0 ∨ k.val = 15 := by decide
  exact hfin ⟨c, Nat.lt_succ_of_le hc⟩

/-- Maximum offset bit-width for `b = 15` is `13` bits (`main.tex:126`). -/
theorem rrrOffsetWidth15_le_13 (c : ℕ) : rrrOffsetWidth15 c ≤ 13 := by
  by_cases hc : c ≤ 15
  · have hfin : ∀ k : Fin 16, rrrOffsetWidth15 k.val ≤ 13 := by decide
    exact hfin ⟨c, Nat.lt_succ_of_le hc⟩
  · unfold rrrOffsetWidth15 rrrOffsetWidth rrrBlockSize
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hc)]
    decide

/-- Monotonicity of `W(c)` on `[0, 7]`: `W(c) ≤ W(c + 1)` for all `c < 7` (with strict jump
`W(0) = 0 < 4 = W(1)`). -/
theorem rrrOffsetWidth15_mono_le_seven {c : ℕ} (hc : c < 7) :
    rrrOffsetWidth15 c ≤ rrrOffsetWidth15 (c + 1) := by
  have hfin : ∀ k : Fin 7, rrrOffsetWidth15 k.val ≤ rrrOffsetWidth15 (k.val + 1) := by decide
  exact hfin ⟨c, hc⟩

/-- Complete table of exact offset bit-widths `W(0), ..., W(15)`. -/
theorem rrrOffsetWidth15_table :
    List.ofFn (fun c : Fin 16 ↦ rrrOffsetWidth15 c.val) =
      [0, 4, 7, 9, 11, 12, 13, 13, 13, 13, 12, 11, 9, 7, 4, 0] := by
  decide

/-! ### Lookup Tables for `b = 15` (§3.3.2, `main.tex:129-135`, §4.3 L168) -/

/-- `CLASS_TABLE[x]` (`2 ^ 15` entries in `[0, 15]`, 1 byte / 4 bits each; `main.tex:131`). -/
def classTable (w : Fin (2 ^ rrrBlockSize)) : Fin (rrrBlockSize + 1) :=
  rrrClass ((BitString.equivFin rrrBlockSize).symm w)

/-- `OFFSET_TABLE[x]` (`2 ^ 15` entries in `[0, 6434]`, 2 bytes each = `2 ^ 16` bytes total;
`main.tex:132`). -/
def offsetTable (w : Fin (2 ^ rrrBlockSize)) : Fin rrrMaxChoose :=
  let x := (BitString.equivFin rrrBlockSize).symm w
  ⟨lexRank x, lt_of_lt_of_le (lexRank_lt_choose x) (choose_15_le_max _)⟩

/-- `DECODE_TABLE[c][o]` (`16 × 6435` half-words of 15 bits; `main.tex:133`). -/
def decodeTable (c : Fin (rrrBlockSize + 1)) (o : Fin rrrMaxChoose) : Fin (2 ^ rrrBlockSize) :=
  BitString.equivFin rrrBlockSize (lexUnrank rrrBlockSize c.val o.val)

/-- `classTable` agrees 1:1 with upstream `FourRussians.popcount 15`. -/
theorem classTable_eq_fourRussians_popcount (w : Fin (2 ^ rrrBlockSize)) :
    (classTable w).val = FourRussians.popcount rrrBlockSize w := by
  rw [FourRussians.popcount_eq_spec]
  rfl

/-- Universal round-trip correctness of the three RRR lookup tables across all `2 ^ 15 = 32768`
15-bit blocks (`main.tex:131-133, 168`). -/
theorem decodeTable_classTable_offsetTable (w : Fin (2 ^ rrrBlockSize)) :
    decodeTable (classTable w) (offsetTable w) = w := by
  unfold decodeTable classTable offsetTable rrrClass
  dsimp only
  rw [lexUnrank_lexRank, Equiv.apply_symm_apply]

/-- Table entry fit bounds (`main.tex:131-133`): classes fit in 4 bits (`< 2 ^ 4`), offsets fit in
13 bits (`< 2 ^ 13 < 2 ^ 16`, 2 bytes), and decoded blocks fit in 15 bits (`< 2 ^ 16`, half-word).
-/
theorem lookup_table_entry_bounds :
    rrrBlockSize + 1 = 2 ^ 4 ∧
      rrrMaxChoose < 2 ^ 13 ∧
      2 ^ rrrBlockSize < 2 ^ 16 ∧
      2 ^ rrrBlockSize * 2 = 2 ^ 16 := by
  decide

/-! ### Boundary Zero-Offset Bypass and Class Complement (Equation (8)) -/

/-- A block of class `0` is identically `false`. -/
theorem eq_false_of_weight_zero {b : ℕ} {x : BitString b} (h : BitString.weight x = 0) :
    x = fun _ ↦ false := by
  funext i
  by_contra hne
  have htrue : x i = true := Bool.eq_true_of_not_eq_false hne
  have hsum := BitString.weight_eq_sum_toNat x
  have hge : (x i).toNat ≤ ∑ k : Fin b, (x k).toNat :=
    Finset.single_le_sum (f := fun k : Fin b ↦ (x k).toNat) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  rw [htrue] at hge
  simp at hge
  omega

/-- A block of class `b` is identically `true`. -/
theorem eq_true_of_weight_eq_len {b : ℕ} {x : BitString b} (h : BitString.weight x = b) :
    x = fun _ ↦ true := by
  have hnot : BitString.weight (fun i ↦ !x i) = 0 := by
    have hn := BitString.weight_not x
    simp only [Fintype.card_fin] at hn
    omega
  have hall := eq_false_of_weight_zero hnot
  funext i
  have hi := congrFun hall i
  simpa using hi

/-- Boundary zero-offset rank bypass for `c = 0` (`main.tex:124, 243, 339`): prefix rank is `0`
without reading or decoding any offset. -/
theorem rank1_of_class_zero {b : ℕ} {x : BitString b} (h : BitString.weight x = 0) (i : Fin b) :
    rank1 x i = 0 := by
  rw [eq_false_of_weight_zero h, rank1_eq_card_filter]
  simp

/-- Boundary zero-offset rank bypass for `c = b` (`main.tex:124, 243`): prefix rank at position
`i` is `i + 1` without reading or decoding any offset. -/
theorem rank1_of_class_full {b : ℕ} {x : BitString b} (h : BitString.weight x = b) (i : Fin b) :
    rank1 x i = i.val + 1 := by
  have h0 : rank0 x i = 0 := by
    rw [rank0_eq_rank1_not]
    have hnot : BitString.weight (fun k ↦ !x k) = 0 := by
      have hn := BitString.weight_not x
      simp only [Fintype.card_fin] at hn
      omega
    exact rank1_of_class_zero hnot i
  have hadd := rank0_add_rank1 x i
  omega

/-- **Equation (8)** (`main.tex:148`): in a 15-bit RRR block of class `c`, the number of 0-bits
equals `15 - c`, enabling `select₀` directly from the shared class array. -/
theorem rrrZerosInBlock_eq_sub_class (x : BitString rrrBlockSize) :
    BitString.weight (fun i ↦ !x i) = rrrBlockSize - (rrrClass x).val := by
  simpa [rrrClass, Fintype.card_fin] using BitString.weight_not x

end Papers.arxiv_2605_25528
