module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "The Thue-Morse Transform",
   arXiv:2604.06243, https://arxiv.org/abs/2604.06243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Morphic
public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2604_06243.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Bitwise
import TauCeti.Computability.AutomaticSequence.PowerBase

/-!
# The Thue-Morse Transform: Morphic Structure and 2-Automaticity of Iterates

This module formalizes Section 5 of Benoit Cloitre's *The Thue-Morse Transform*
(`arXiv:2604.06243`), proving that every iterate `orbit m` (`1 ≤ m`) is the fixed point of an
explicit prolongable uniform morphism `orbitMorphism m` of block length
`B = 2^{2^{\lceil \log_2 m \rceil}}` over `{false, true}`, is therefore pure morphic and
`2`-automatic, and has balanced morphism blocks whose local signed polynomial factors cleanly with
known root multiplicity at `1`.

## Main declarations

- `clog2`, `blockExp`, `blockLen`, `one_le_blockExp`, `lt_blockExp_of_pos`, `two_le_blockLen`,
  `blockLen_ne_zero`: block parameters `k = \lceil \log_2 m \rceil`, `h = 2^k`, and `B = 2^h`.
- `activeBlockBits`, `localPattern`, `localPattern_zero`,
  `localPattern_eq_xorFinset_of_lt_blockLen`, `orbit_block_split`: the local block pattern
  `\lambda_m(r)` and the block-splitting identity
  `orbit m (B * n + r) = xor (orbit m n) (localPattern m r)`.
- `orbitMorphism`, `orbitMorphism_wordBlock_false`, `orbitMorphism_wordBlock_true`,
  `isProlongable_orbitMorphism`, `fixedPoint_orbitMorphism`, `isPureMorphic_orbit`,
  `isMorphic_orbit`, `isAutomatic_orbit`: the uniform morphism `\mu_m`, its prolongable fixed-point
  presentation of `orbit m`, pure morphicity, and `2`-automaticity.
- `localPattern_two_pow`, `orbitMorphism_wordBlock_one_false`, `orbitMorphism_wordBlock_two_false`,
  `orbitMorphism_wordBlock_four_false`, `orbitMorphism_wordBlock_three_false`: concrete blocks for
  `m = 2^k` and `m = 1, 2, 4, 3`.
- `localSignedPoly`, `localSignedPoly_eq_prod`, `rootMultiplicity_localSignedPoly_one`,
  `sum_localPattern_sign_mul_pow_eq_zero`, `card_filter_localPattern_false_eq_true`:
  factorization, root multiplicity at `1`, and signed power-sum balance of `localSignedPoly`.

## Source correspondence

- Section 5 (`\label{sec:morphic}`, lines 911–984):
  - Block decomposition and `\eqref` at line 921: `clog2`, `blockExp`, `blockLen`, `localPattern`,
    `orbit_block_split`.
  - Section 5 Proposition (lines 927–948): `orbitMorphism`, `orbitMorphism_wordBlock_false`,
    `orbitMorphism_wordBlock_true`, `isProlongable_orbitMorphism`, `fixedPoint_orbitMorphism`,
    `isPureMorphic_orbit`, `isAutomatic_orbit`.
  - Examples (lines 952–974): `localPattern_two_pow`, `orbitMorphism_wordBlock_two_pow_false`,
    `orbitMorphism_wordBlock_one_false`, `orbitMorphism_wordBlock_two_false`,
    `orbitMorphism_wordBlock_four_false`, `orbitMorphism_wordBlock_three_false`.
  - Remark on balanced morphisms and local signed polynomial (lines 976–982): `activeBlockBits`,
    `localSignedPoly`, `localSignedPoly_eq_prod`, `rootMultiplicity_localSignedPoly_one`,
    `sum_localPattern_sign_mul_pow_eq_zero`, `sum_filter_localPattern_pow_eq`,
    `card_filter_localPattern_false_eq_true`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_06243

/-! ### Block parameters -/

/-- Base-`2` ceiling logarithm `k = \lceil \log_2 m \rceil`. -/
def clog2 (m : ℕ) : ℕ :=
  Nat.clog 2 m

/-- Definitional equation for `clog2`. -/
theorem clog2_def (m : ℕ) : clog2 m = Nat.clog 2 m := rfl

/-- Dyadic exponent `h = 2 ^ clog2 m`. -/
def blockExp (m : ℕ) : ℕ :=
  2 ^ clog2 m

/-- Definitional equation for `blockExp`. -/
theorem blockExp_def (m : ℕ) : blockExp m = 2 ^ clog2 m := rfl

/-- Uniform-morphism block length `B = 2 ^ blockExp m = 2 ^ (2 ^ clog2 m)`. -/
def blockLen (m : ℕ) : ℕ :=
  2 ^ blockExp m

/-- Definitional equation for `blockLen`. -/
theorem blockLen_def (m : ℕ) : blockLen m = 2 ^ blockExp m := rfl

/-- The dyadic exponent `blockExp m` is at least `1`. -/
theorem one_le_blockExp (m : ℕ) : 1 ≤ blockExp m :=
  Nat.one_le_two_pow

/-- For `1 ≤ m`, the mask `m - 1` is strictly less than `blockExp m = 2 ^ Nat.clog 2 m`. -/
theorem lt_blockExp_of_pos {m : ℕ} (hm : 1 ≤ m) : m - 1 < blockExp m :=
  lt_of_lt_of_le (by omega) (Nat.le_pow_clog Nat.one_lt_two m)

/-- The block length `blockLen m` is at least `2`. -/
theorem two_le_blockLen (m : ℕ) : 2 ≤ blockLen m := by
  rw [blockLen_def]
  calc
    2 = 2 ^ 1 := by decide
    _ ≤ 2 ^ blockExp m := Nat.pow_le_pow_right Nat.zero_lt_two (one_le_blockExp m)

/-- The block length `blockLen m` is nonzero. -/
theorem blockLen_ne_zero (m : ℕ) : blockLen m ≠ 0 := by
  have := two_le_blockLen m
  omega

/-- Every block length `blockLen m` is nonzero as a `NeZero` instance. -/
instance instNeZeroBlockLen (m : ℕ) : NeZero (blockLen m) :=
  ⟨blockLen_ne_zero m⟩

/-- Ceiling logarithm at a power of two: `clog2 (2 ^ k) = k`. -/
@[simp, grind =]
theorem clog2_two_pow (k : ℕ) : clog2 (2 ^ k) = k :=
  Nat.clog_pow 2 k Nat.one_lt_two

/-- Block exponent at a power of two: `blockExp (2 ^ k) = 2 ^ k`. -/
@[simp, grind =]
theorem blockExp_two_pow (k : ℕ) : blockExp (2 ^ k) = 2 ^ k := by
  rw [blockExp_def, clog2_two_pow]

/-- Block length at a power of two: `blockLen (2 ^ k) = 2 ^ (2 ^ k)`. -/
@[simp, grind =]
theorem blockLen_two_pow (k : ℕ) : blockLen (2 ^ k) = 2 ^ (2 ^ k) := by
  rw [blockLen_def, blockExp_two_pow]

/-- Concrete block length at `m = 1`: `blockLen 1 = 2`. -/
theorem blockLen_one : blockLen 1 = 2 := by decide

/-- Concrete block length at `m = 2`: `blockLen 2 = 4`. -/
theorem blockLen_two : blockLen 2 = 4 := by decide

/-- Concrete block length at `m = 3`: `blockLen 3 = 16`. -/
theorem blockLen_three : blockLen 3 = 16 := by decide

/-- Concrete block length at `m = 4`: `blockLen 4 = 16`. -/
theorem blockLen_four : blockLen 4 = 16 := by decide

/-! ### Active bit positions, local pattern, and block-splitting identity -/

/-- Active bit positions below `blockExp m`: `{p < blockExp m | p &&& (m - 1) = 0}`. -/
def activeBlockBits (m : ℕ) : Finset ℕ :=
  (Finset.range (blockExp m)).filter fun p ↦ p &&& (m - 1) = 0

/-- Definitional equation for `activeBlockBits`. -/
theorem activeBlockBits_def (m : ℕ) :
    activeBlockBits m = (Finset.range (blockExp m)).filter fun p ↦ p &&& (m - 1) = 0 := rfl

/-- Bit position `0` always belongs to `activeBlockBits m`. -/
theorem zero_mem_activeBlockBits (m : ℕ) : 0 ∈ activeBlockBits m := by
  simp only [activeBlockBits_def, Finset.mem_filter, Finset.mem_range, Nat.zero_and, and_true]
  exact one_le_blockExp m

/-- There is at least one active bit position in `activeBlockBits m`. -/
theorem one_le_card_activeBlockBits (m : ℕ) : 1 ≤ (activeBlockBits m).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_activeBlockBits m⟩

/-- Local pattern `\lambda_m(r)` on a block, defined as the masked XOR `binXorMask (m - 1) r`. -/
def localPattern (m r : ℕ) : Bool :=
  binXorMask (m - 1) r

/-- Definitional equation for `localPattern`. -/
theorem localPattern_def (m r : ℕ) : localPattern m r = binXorMask (m - 1) r := rfl

/-- At `r = 0`, `localPattern m 0 = false`. -/
@[simp, grind =]
theorem localPattern_zero (m : ℕ) : localPattern m 0 = false := by
  simp [localPattern_def, binXorMask_def, xorFinset_def]

/-- For `r < blockLen m`, `localPattern m r` depends only on bit positions `p < blockExp m`
satisfying `p &&& (m - 1) = 0`. -/
theorem localPattern_eq_xorFinset_of_lt_blockLen {m r : ℕ} (hr : r < blockLen m) :
    localPattern m r =
      xorFinset ((Finset.range (blockExp m)).filter fun p ↦ p &&& (m - 1) = 0) r :=
  binXorMask_eq_xorFinset_of_lt_two_pow (by simpa [blockLen_def] using hr)

/-- For `1 ≤ m`, `localPattern m r` agrees with `orbit m r` for every `r : ℕ`. -/
theorem localPattern_eq_orbit {m : ℕ} (hm : 1 ≤ m) (r : ℕ) : localPattern m r = orbit m r :=
  (orbit_eq_binXorMask hm).symm

private lemma bool_eq_iff_zmod {a b : Bool} :
    a = b ↔ (if a then (1 : ZMod 2) else 0) = (if b then 1 else 0) := by
  cases a <;> cases b <;> decide

private lemma xor_to_zmod (a b : Bool) :
    (if xor a b then (1 : ZMod 2) else 0) =
      (if a then (1 : ZMod 2) else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> decide

private lemma decide_mod_two_to_zmod (k : ℕ) :
    (if decide (k % 2 = 1) then (1 : ZMod 2) else 0) = (k : ZMod 2) := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have h : (k : ZMod 2) = 0 := by
      rw [← Nat.div_add_mod k 2, hk, add_zero]
      push_cast
      have : (2 : ZMod 2) = 0 := rfl
      simp [this]
    simp [hk, h]
  · have h : (k : ZMod 2) = 1 := by
      rw [← Nat.div_add_mod k 2, hk]
      push_cast
      have : (2 : ZMod 2) = 0 := rfl
      simp [this]
    simp [hk, h]

private lemma xorFinset_to_zmod (S : Finset ℕ) (n : ℕ) :
    (if xorFinset S n then (1 : ZMod 2) else 0) =
      ∑ p ∈ S, if n.testBit p then (1 : ZMod 2) else 0 := by
  rw [xorFinset_def, decide_mod_two_to_zmod, Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  cases n.testBit p <;> simp

private lemma testBit_two_pow_mul_add_of_lt {h n r p : ℕ} (hp : p < h) :
    (2 ^ h * n + r).testBit p = r.testBit p := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  obtain ⟨k, hk⟩ : ∃ k, h = p + (k + 1) := ⟨h - p - 1, by omega⟩
  have hpow : 2 ^ h = 2 ^ p * (2 * 2 ^ k) := by
    rw [hk, pow_add, pow_succ']
  rw [hpow, mul_assoc, Nat.mul_add_div (Nat.two_pow_pos p), mul_assoc, Nat.mul_add_mod]

private lemma testBit_two_pow_mul_add_add {h n r q : ℕ} (hr : r < 2 ^ h) :
    (2 ^ h * n + r).testBit (h + q) = n.testBit q := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.two_pow_pos h),
    Nat.div_eq_of_lt hr, add_zero]

private lemma testBit_mod_two_pow_aux {x K i : ℕ} (hi : i < K) :
    (x % 2 ^ K).testBit i = x.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  obtain ⟨k, hk⟩ : ∃ k, K = i + (k + 1) := ⟨K - i - 1, by omega⟩
  have hx : x = x % 2 ^ K + 2 ^ i * (2 * (2 ^ k * (x / 2 ^ K))) := by
    calc
      x = x % 2 ^ K + 2 ^ K * (x / 2 ^ K) := (Nat.mod_add_div x (2 ^ K)).symm
      _ = x % 2 ^ K + 2 ^ i * (2 * (2 ^ k * (x / 2 ^ K))) := by
        rw [hk, pow_add, pow_succ']
        ring
  conv_rhs => rw [hx, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.add_mul_mod_self_left]

private lemma land_add_two_pow_left_eq_of_lt {a q K : ℕ} (ha : a < 2 ^ K) :
    (2 ^ K + q) &&& a = q &&& a := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hi : i < K
  · rw [← testBit_mod_two_pow_aux (x := 2 ^ K + q) hi, Nat.add_mod_left,
      testBit_mod_two_pow_aux hi]
  · have hlt : a < 2 ^ i := ha.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    simp [Nat.testBit_eq_false_of_lt hlt]

private lemma land_two_pow_sub_one_eq_self_aux {p K : ℕ} (hp : p < 2 ^ K) :
    p &&& (2 ^ K - 1) = p := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_and]
  by_cases hi : i < K
  · have hbit : (2 ^ K - 1).testBit i = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      obtain ⟨k, hk⟩ : ∃ k, K = i + (k + 1) := ⟨K - i - 1, by omega⟩
      have hsub : 2 ^ K - 1 = (2 ^ i - 1) + 2 ^ i * (2 ^ (k + 1) - 1) := by
        rw [hk, pow_add]
        have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
        have hpos2 : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
        zify [show 1 ≤ 2 ^ i * 2 ^ (k + 1) by nlinarith, hpos2, hpos]
        ring
      rw [hsub, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i),
        Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos i) Nat.zero_lt_one), zero_add]
      have hodd : (2 ^ (k + 1) - 1) % 2 = 1 := by
        rw [pow_succ']
        have : 0 < 2 ^ k := Nat.two_pow_pos k
        omega
      simp [hodd]
    rw [hbit, Bool.and_true]
  · have hlt : p < 2 ^ i := hp.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    simp [Nat.testBit_eq_false_of_lt hlt]

/-- **Block-splitting identity**: for `1 ≤ m` and `r < blockLen m`,
`orbit m (blockLen m * n + r) = xor (orbit m n) (localPattern m r)`. -/
theorem orbit_block_split {m n r : ℕ} (hm : 1 ≤ m) (hr : r < blockLen m) :
    orbit m (blockLen m * n + r) = xor (orbit m n) (localPattern m r) := by
  let h := blockExp m
  let N := n + 1
  have hbl : blockLen m = 2 ^ h := rfl
  have hr2 : r < 2 ^ h := hbl ▸ hr
  have hn2 : n < 2 ^ N := Nat.lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self
  have hbound : 2 ^ h * n + r < 2 ^ (h + N) := by
    calc
      2 ^ h * n + r < 2 ^ h * n + 2 ^ h := by omega
      _ = 2 ^ h * (n + 1) := by ring
      _ ≤ 2 ^ h * 2 ^ N := Nat.mul_le_mul_left (2 ^ h) (Nat.succ_le_of_lt hn2)
      _ = 2 ^ (h + N) := (pow_add 2 h N).symm
  rw [orbit_eq_binXorMask hm, hbl, binXorMask_eq_xorFinset_of_lt_two_pow hbound, bool_eq_iff_zmod,
    xorFinset_to_zmod, xor_to_zmod, Finset.sum_filter, Finset.sum_range_add]
  have hlow :
      (∑ p ∈ Finset.range h,
          if p &&& (m - 1) = 0 then if (2 ^ h * n + r).testBit p then (1 : ZMod 2) else 0
          else 0) =
        if localPattern m r then (1 : ZMod 2) else 0 := by
    rw [localPattern_eq_xorFinset_of_lt_blockLen hr, xorFinset_to_zmod, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [testBit_two_pow_mul_add_of_lt (Finset.mem_range.mp hp)]
  have hhigh :
      (∑ q ∈ Finset.range N,
          if (h + q) &&& (m - 1) = 0 then
            if (2 ^ h * n + r).testBit (h + q) then (1 : ZMod 2) else 0
          else 0) =
        if orbit m n then (1 : ZMod 2) else 0 := by
    rw [orbit_eq_binXorMask hm, binXorMask_eq_xorFinset_of_lt_two_pow hn2, xorFinset_to_zmod,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hm_lt : m - 1 < 2 ^ clog2 m := lt_blockExp_of_pos hm
    have hland : (h + q) &&& (m - 1) = q &&& (m - 1) := by
      simpa [h, blockExp_def] using land_add_two_pow_left_eq_of_lt (q := q) hm_lt
    rw [hland, testBit_two_pow_mul_add_add hr2]
  rw [hlow, hhigh, add_comm]

/-! ### Uniform morphism generating `orbit m` and `2`-automaticity -/

/-- The `(blockLen m)`-uniform morphism `\mu_m` on `Bool`, mapping `false` to the block
`\lambda_m(0)\cdots\lambda_m(B - 1)` and `true` to its bitwise complement. -/
def orbitMorphism (m : ℕ) : TauCeti.UniformMorphism (blockLen m) Bool where
  block b d := xor b (localPattern m d.val)

/-- Definitional equation for `orbitMorphism`. -/
theorem orbitMorphism_def (m : ℕ) :
    orbitMorphism m = ⟨fun b d ↦ xor b (localPattern m d.val)⟩ := rfl

/-- Evaluation of `(orbitMorphism m).block` on a Boolean letter and digit. -/
@[simp, grind =]
theorem orbitMorphism_block (m : ℕ) (b : Bool) (d : Fin (blockLen m)) :
    (orbitMorphism m).block b d = xor b (localPattern m d.val) := rfl

/-- The `false`-block of `orbitMorphism m` lists `localPattern m r` for `0 ≤ r < blockLen m`. -/
theorem orbitMorphism_wordBlock_false (m : ℕ) :
    (orbitMorphism m).wordBlock false = (List.range (blockLen m)).map (localPattern m) := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  have hi : i < blockLen m := by simpa using hi₁
  rw [(orbitMorphism m).getElem_wordBlock false i hi₁, List.getElem_map, List.getElem_range,
    orbitMorphism_block]
  simp

/-- The `true`-block of `orbitMorphism m` is the bitwise complement of its `false`-block. -/
theorem orbitMorphism_wordBlock_true (m : ℕ) :
    (orbitMorphism m).wordBlock true = ((orbitMorphism m).wordBlock false).map (!·) := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  have hi : i < blockLen m := by simpa using hi₁
  rw [(orbitMorphism m).getElem_wordBlock true i hi₁, List.getElem_map,
    (orbitMorphism m).getElem_wordBlock false i (by simpa using hi), orbitMorphism_block,
    orbitMorphism_block]
  simp

/-- The uniform morphism `orbitMorphism m` is prolongable at `false`. -/
theorem isProlongable_orbitMorphism (m : ℕ) : (orbitMorphism m).IsProlongable false := by
  simp [TauCeti.UniformMorphism.isProlongable_iff]

/-- **Section 5 morphic representation**: for every `m ≥ 1`, `orbit m` is the infinite fixed point
of `orbitMorphism m` starting at `false`. -/
theorem fixedPoint_orbitMorphism {m : ℕ} (hm : 1 ≤ m) :
    (orbitMorphism m).fixedPoint false = orbit m := by
  symm
  refine ((isProlongable_orbitMorphism m).eq_fixedPoint_iff (two_le_blockLen m)).mpr
    ⟨(inDomain_orbit m).1, fun n d ↦ ?_⟩
  rw [orbit_block_split hm d.isLt, orbitMorphism_block]

/-- Pointwise evaluation of `fixedPoint_orbitMorphism`. -/
theorem fixedPoint_orbitMorphism_apply {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (orbitMorphism m).fixedPoint false n = orbit m n :=
  congrFun (fixedPoint_orbitMorphism hm) n

/-- For every `m ≥ 1`, the iterate `orbit m` is pure morphic. -/
theorem isPureMorphic_orbit {m : ℕ} (hm : 1 ≤ m) : InfiniteWord.IsPureMorphic (orbit m) := by
  rw [← fixedPoint_orbitMorphism hm]
  exact InfiniteWord.IsPureMorphic.of_uniformMorphism
    (two_le_blockLen m) (isProlongable_orbitMorphism m)

/-- For every `m ≥ 1`, the iterate `orbit m` is morphic. -/
theorem isMorphic_orbit {m : ℕ} (hm : 1 ≤ m) : InfiniteWord.IsMorphic (orbit m) :=
  (isPureMorphic_orbit hm).isMorphic

/-- Every iterate `orbit m` (`1 ≤ m`) is `2`-automatic. -/
theorem isAutomatic_orbit {m : ℕ} (hm : 1 ≤ m) : TauCeti.IsAutomatic 2 (orbit m) := by
  have hauto : TauCeti.IsAutomatic (2 ^ blockExp m) (orbit m) := by
    rw [← fixedPoint_orbitMorphism hm]
    exact (orbitMorphism m).isAutomatic_fixedPoint false
  exact (TauCeti.isAutomatic_pow_iff le_rfl (one_le_blockExp m)).mp hauto

/-- The initial alternating word `orbit 0` is also `2`-automatic. -/
theorem isAutomatic_orbit_zero : TauCeti.IsAutomatic 2 (orbit 0) :=
  TauCeti.isAutomatic_of_eventually_periodic (N := 0) (p := 2) two_pos fun n _ ↦ by
    simp [orbit_zero]

/-! ### Examples for `m = 2^k` and `m = 1, 2, 4, 3` -/

/-- For `m = 2 ^ k` and `r < blockLen m`, the local pattern `localPattern m r` alternates
strictly as `r % 2 = 1`. -/
theorem localPattern_two_pow {m k r : ℕ} (hm : m = 2 ^ k) (hr : r < blockLen m) :
    localPattern m r = decide (r % 2 = 1) := by
  subst hm
  rw [localPattern_eq_xorFinset_of_lt_blockLen hr, blockExp_two_pow]
  have hset : ((Finset.range (2 ^ k)).filter fun p ↦ p &&& (2 ^ k - 1) = 0) = {0} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hland⟩
      rwa [land_two_pow_sub_one_eq_self_aux hp] at hland
    · rintro rfl
      exact ⟨Nat.two_pow_pos k, by simp⟩
  rw [hset, xorFinset_def]
  rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
  · have h0 : r.testBit 0 = false := by simp [Nat.testBit_zero, hmod]
    have hfilt : ({0} : Finset ℕ).filter (fun p ↦ r.testBit p = true) = ∅ := by
      simp [Finset.filter_eq_empty_iff, h0]
    simp [hfilt, hmod]
  · have h0 : r.testBit 0 = true := by simp [Nat.testBit_zero, hmod]
    have hfilt : ({0} : Finset ℕ).filter (fun p ↦ r.testBit p = true) = {0} := by
      simp [h0]
    simp [hfilt, hmod]

/-- For `m = 2 ^ k`, the `false`-block of `orbitMorphism (2 ^ k)` alternates strictly. -/
theorem orbitMorphism_wordBlock_two_pow_false (k : ℕ) :
    (orbitMorphism (2 ^ k)).wordBlock false =
      (List.range (blockLen (2 ^ k))).map fun r ↦ decide (r % 2 = 1) := by
  rw [orbitMorphism_wordBlock_false]
  refine List.map_congr_left fun r hr ↦ ?_
  exact localPattern_two_pow rfl (List.mem_range.mp hr)

/-- For `m = 2 ^ k`, the `true`-block of `orbitMorphism (2 ^ k)` is the alternating complement. -/
theorem orbitMorphism_wordBlock_two_pow_true (k : ℕ) :
    (orbitMorphism (2 ^ k)).wordBlock true =
      (List.range (blockLen (2 ^ k))).map fun r ↦ decide (r % 2 = 0) := by
  rw [orbitMorphism_wordBlock_true, orbitMorphism_wordBlock_two_pow_false, List.map_map]
  refine List.map_congr_left fun r _ ↦ ?_
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h]

/-- Explicit `false`-block of `orbitMorphism 1` (classical Thue-Morse morphism). -/
theorem orbitMorphism_wordBlock_one_false :
    (orbitMorphism 1).wordBlock false = [false, true] := by
  rw [orbitMorphism_wordBlock_false, blockLen_one]
  rw [List.map_congr_left fun r hr ↦
    localPattern_two_pow (k := 0) (by decide) (by simpa [blockLen_one] using List.mem_range.mp hr)]
  decide

/-- Explicit `true`-block of `orbitMorphism 1`. -/
theorem orbitMorphism_wordBlock_one_true :
    (orbitMorphism 1).wordBlock true = [true, false] := by
  rw [orbitMorphism_wordBlock_true, orbitMorphism_wordBlock_one_false]
  rfl

/-- Explicit `false`-block of `orbitMorphism 2` (Layman sequence morphism). -/
theorem orbitMorphism_wordBlock_two_false :
    (orbitMorphism 2).wordBlock false = [false, true, false, true] := by
  rw [orbitMorphism_wordBlock_false, blockLen_two]
  rw [List.map_congr_left fun r hr ↦
    localPattern_two_pow (k := 1) (by decide) (by simpa [blockLen_two] using List.mem_range.mp hr)]
  decide

/-- Explicit `true`-block of `orbitMorphism 2`. -/
theorem orbitMorphism_wordBlock_two_true :
    (orbitMorphism 2).wordBlock true = [true, false, true, false] := by
  rw [orbitMorphism_wordBlock_true, orbitMorphism_wordBlock_two_false]
  rfl

/-- Explicit `false`-block of `orbitMorphism 4`. -/
theorem orbitMorphism_wordBlock_four_false :
    (orbitMorphism 4).wordBlock false =
      [false, true, false, true, false, true, false, true,
       false, true, false, true, false, true, false, true] := by
  rw [orbitMorphism_wordBlock_false, blockLen_four]
  rw [List.map_congr_left fun r hr ↦
    localPattern_two_pow (k := 2) (by decide)
      (by simpa [blockLen_four] using List.mem_range.mp hr)]
  decide

/-- Explicit `true`-block of `orbitMorphism 4`. -/
theorem orbitMorphism_wordBlock_four_true :
    (orbitMorphism 4).wordBlock true =
      [true, false, true, false, true, false, true, false,
       true, false, true, false, true, false, true, false] := by
  rw [orbitMorphism_wordBlock_true, orbitMorphism_wordBlock_four_false]
  rfl

/-- For `m = 3` and `r < 16`, `localPattern 3 r` reduces to `xor (r.testBit 0) (r.testBit 1)`. -/
theorem localPattern_three_eq {r : ℕ} (hr : r < 16) :
    localPattern 3 r = xor (r.testBit 0) (r.testBit 1) := by
  have hr' : r < blockLen 3 := by simpa [blockLen_three] using hr
  rw [localPattern_eq_xorFinset_of_lt_blockLen hr']
  have hset : ((Finset.range (blockExp 3)).filter fun p ↦ p &&& (3 - 1) = 0) = {0, 1} := by
    decide
  rw [hset, bool_eq_iff_zmod, xorFinset_to_zmod, xor_to_zmod,
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton]

/-- Explicit `false`-block of `orbitMorphism 3`, repeating `0110` four times. -/
theorem orbitMorphism_wordBlock_three_false :
    (orbitMorphism 3).wordBlock false =
      [false, true, true, false, false, true, true, false,
       false, true, true, false, false, true, true, false] := by
  rw [orbitMorphism_wordBlock_false, blockLen_three]
  have hmap :
      (List.range 16).map (localPattern 3) =
        (List.range 16).map fun r ↦ xor (r.testBit 0) (r.testBit 1) :=
    List.map_congr_left fun r hr ↦ localPattern_three_eq (List.mem_range.mp hr)
  rw [hmap]
  decide

/-- Explicit `true`-block of `orbitMorphism 3`, repeating `1001` four times. -/
theorem orbitMorphism_wordBlock_three_true :
    (orbitMorphism 3).wordBlock true =
      [true, false, false, true, true, false, false, true,
       true, false, false, true, true, false, false, true] := by
  rw [orbitMorphism_wordBlock_true, orbitMorphism_wordBlock_three_false]
  rfl

/-! ### Balanced morphism, local signed polynomial, and root multiplicity -/

/-- The local signed polynomial `∑_{r=0}^{B-1} (-1)^{\lambda_m(r)} X^r` in `ℤ[X]`. -/
noncomputable def localSignedPoly (m : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (blockLen m),
    Polynomial.C (if localPattern m r then (-1 : ℤ) else 1) * Polynomial.X ^ r

/-- Definitional equation for `localSignedPoly`. -/
theorem localSignedPoly_def (m : ℕ) :
    localSignedPoly m =
      ∑ r ∈ Finset.range (blockLen m),
        Polynomial.C (if localPattern m r then (-1 : ℤ) else 1) * Polynomial.X ^ r := rfl

private lemma testBit_two_pow_add_lt {M r p : ℕ} (hp : p < M) :
    (2 ^ M + r).testBit p = r.testBit p := by
  simpa using testBit_two_pow_mul_add_of_lt (n := 1) hp

private lemma testBit_two_pow_add_self {M r : ℕ} (hr : r < 2 ^ M) :
    (2 ^ M + r).testBit M = true := by
  simpa using testBit_two_pow_mul_add_add (n := 1) (q := 0) hr

private lemma xorFinset_inter_range_succ_of_lt {S : Finset ℕ} {M r : ℕ} (hr : r < 2 ^ M) :
    xorFinset (S ∩ Finset.range (M + 1)) r = xorFinset (S ∩ Finset.range M) r := by
  have hset :
      ((S ∩ Finset.range (M + 1)).filter fun p ↦ r.testBit p) =
        (S ∩ Finset.range M).filter fun p ↦ r.testBit p := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hpS, hpM⟩, hbit⟩
      refine ⟨⟨hpS, ?_⟩, hbit⟩
      by_contra! hle
      have hpeq : p = M := by omega
      subst hpeq
      rw [Nat.testBit_eq_false_of_lt hr] at hbit
      exact absurd hbit (by decide)
    · rintro ⟨⟨hpS, hpM⟩, hbit⟩
      exact ⟨⟨hpS, by omega⟩, hbit⟩
  rw [xorFinset_def, xorFinset_def, hset]

private lemma xorFinset_inter_range_succ_add_of_mem {S : Finset ℕ} {M r : ℕ}
    (hr : r < 2 ^ M) (hM : M ∈ S) :
    xorFinset (S ∩ Finset.range (M + 1)) (2 ^ M + r) =
      !(xorFinset (S ∩ Finset.range M) r) := by
  rw [bool_eq_iff_zmod, xorFinset_to_zmod]
  have hnot : (if !(xorFinset (S ∩ Finset.range M) r) then (1 : ZMod 2) else 0) =
      1 + (if xorFinset (S ∩ Finset.range M) r then (1 : ZMod 2) else 0) := by
    cases xorFinset (S ∩ Finset.range M) r <;> decide
  rw [hnot, xorFinset_to_zmod]
  have hinter : S ∩ Finset.range (M + 1) = insert M (S ∩ Finset.range M) := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hpS, hp⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hp) with hlt | rfl
      · right; exact ⟨hpS, hlt⟩
      · left; rfl
    · rintro (hp | ⟨hpS, hp⟩)
      · subst hp; exact ⟨hM, Nat.lt_succ_self _⟩
      · exact ⟨hpS, by omega⟩
  have hnotmem : M ∉ S ∩ Finset.range M := by simp
  rw [hinter, Finset.sum_insert hnotmem, testBit_two_pow_add_self hr]
  simp only [↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpM : p < M := (Finset.mem_range.mp (Finset.mem_inter.mp hp).2)
  rw [testBit_two_pow_add_lt hpM]

private lemma xorFinset_inter_range_succ_add_of_not_mem {S : Finset ℕ} {M r : ℕ}
    (hr : r < 2 ^ M) (hM : M ∉ S) :
    xorFinset (S ∩ Finset.range (M + 1)) (2 ^ M + r) = xorFinset (S ∩ Finset.range M) r := by
  rw [bool_eq_iff_zmod, xorFinset_to_zmod, xorFinset_to_zmod]
  have hinter : S ∩ Finset.range (M + 1) = S ∩ Finset.range M := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_range]
    constructor
    · rintro ⟨hpS, hp⟩
      refine ⟨hpS, ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hp) with hlt | rfl
      · exact hlt
      · exact absurd hpS hM
    · rintro ⟨hpS, hp⟩
      exact ⟨hpS, by omega⟩
  rw [hinter]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpM : p < M := (Finset.mem_range.mp (Finset.mem_inter.mp hp).2)
  rw [testBit_two_pow_add_lt hpM]

private lemma signedPoly_xorFinset_eq_prod (S : Finset ℕ) (M : ℕ) :
    (∑ r ∈ Finset.range (2 ^ M),
        Polynomial.C (if xorFinset (S ∩ Finset.range M) r then (-1 : ℤ) else 1) *
          Polynomial.X ^ r) =
      (∏ p ∈ S ∩ Finset.range M, (1 - Polynomial.X ^ (2 ^ p))) *
        (∏ p ∈ Finset.range M \ S, (1 + Polynomial.X ^ (2 ^ p))) := by
  induction M with
  | zero => simp [xorFinset_def]
  | succ M ih =>
    rw [pow_succ', two_mul, Finset.sum_range_add]
    have hlow :
        (∑ r ∈ Finset.range (2 ^ M),
            Polynomial.C (if xorFinset (S ∩ Finset.range (M + 1)) r then (-1 : ℤ) else 1) *
              Polynomial.X ^ r) =
          ∑ r ∈ Finset.range (2 ^ M),
            Polynomial.C (if xorFinset (S ∩ Finset.range M) r then (-1 : ℤ) else 1) *
              Polynomial.X ^ r := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [xorFinset_inter_range_succ_of_lt (Finset.mem_range.mp hr)]
    by_cases hM : M ∈ S
    · have hhigh :
          (∑ r ∈ Finset.range (2 ^ M),
              Polynomial.C
                (if xorFinset (S ∩ Finset.range (M + 1)) (2 ^ M + r) then (-1 : ℤ) else 1) *
                  Polynomial.X ^ (2 ^ M + r)) =
            -(Polynomial.X ^ (2 ^ M)) *
              ∑ r ∈ Finset.range (2 ^ M),
                Polynomial.C (if xorFinset (S ∩ Finset.range M) r then (-1 : ℤ) else 1) *
                  Polynomial.X ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [xorFinset_inter_range_succ_add_of_mem (Finset.mem_range.mp hr) hM, pow_add]
        cases xorFinset (S ∩ Finset.range M) r <;> simp
      have hinter : S ∩ Finset.range (M + 1) = insert M (S ∩ Finset.range M) := by
        ext p
        simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨hpS, hp⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hp) with hlt | rfl
          · right; exact ⟨hpS, hlt⟩
          · left; rfl
        · rintro (hp | ⟨hpS, hp⟩)
          · subst hp; exact ⟨hM, Nat.lt_succ_self _⟩
          · exact ⟨hpS, by omega⟩
      have hsdiff : Finset.range (M + 1) \ S = Finset.range M \ S := by
        ext p
        simp only [Finset.mem_sdiff, Finset.mem_range]
        constructor
        · rintro ⟨hp, hpS⟩
          refine ⟨?_, hpS⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hp) with hlt | rfl
          · exact hlt
          · exact absurd hM hpS
        · rintro ⟨hp, hpS⟩
          exact ⟨by omega, hpS⟩
      rw [hlow, hhigh, ← one_add_mul, ← sub_eq_add_neg, ih, hinter,
        Finset.prod_insert (by simp), hsdiff]
      ring
    · have hhigh :
          (∑ r ∈ Finset.range (2 ^ M),
              Polynomial.C
                (if xorFinset (S ∩ Finset.range (M + 1)) (2 ^ M + r) then (-1 : ℤ) else 1) *
                  Polynomial.X ^ (2 ^ M + r)) =
            Polynomial.X ^ (2 ^ M) *
              ∑ r ∈ Finset.range (2 ^ M),
                Polynomial.C (if xorFinset (S ∩ Finset.range M) r then (-1 : ℤ) else 1) *
                  Polynomial.X ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [xorFinset_inter_range_succ_add_of_not_mem (Finset.mem_range.mp hr) hM, pow_add]
        ring
      have hinter : S ∩ Finset.range (M + 1) = S ∩ Finset.range M := by
        ext p
        simp only [Finset.mem_inter, Finset.mem_range]
        constructor
        · rintro ⟨hpS, hp⟩
          refine ⟨hpS, ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hp) with hlt | rfl
          · exact hlt
          · exact absurd hpS hM
        · rintro ⟨hpS, hp⟩
          exact ⟨hpS, by omega⟩
      have hsdiff : Finset.range (M + 1) \ S = insert M (Finset.range M \ S) := by
        ext p
        simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨hp, hpS⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hp) with hlt | rfl
          · right; exact ⟨hlt, hpS⟩
          · left; rfl
        · rintro (hp | ⟨hp, hpS⟩)
          · subst hp; exact ⟨Nat.lt_succ_self _, hM⟩
          · exact ⟨by omega, hpS⟩
      rw [hlow, hhigh, ← one_add_mul, ih, hinter, hsdiff, Finset.prod_insert (by simp)]
      ring

/-- **Factorization of the local signed polynomial**: `localSignedPoly m` factors into
`(∏ p ∈ activeBlockBits m, (1 - X ^ (2 ^ p))) *
 (∏ p ∈ range (blockExp m) \ activeBlockBits m, (1 + X ^ (2 ^ p)))`. -/
theorem localSignedPoly_eq_prod (m : ℕ) :
    localSignedPoly m =
      (∏ p ∈ activeBlockBits m, (1 - Polynomial.X ^ (2 ^ p))) *
        (∏ p ∈ Finset.range (blockExp m) \ activeBlockBits m,
          (1 + Polynomial.X ^ (2 ^ p))) := by
  let S := activeBlockBits m
  have hS : S ∩ Finset.range (blockExp m) = S := by
    ext p
    simp [S, activeBlockBits_def]
  have hdiff : Finset.range (blockExp m) \ S = Finset.range (blockExp m) \ activeBlockBits m := rfl
  have hsum : localSignedPoly m =
      ∑ r ∈ Finset.range (2 ^ blockExp m),
        Polynomial.C (if xorFinset (S ∩ Finset.range (blockExp m)) r then (-1 : ℤ) else 1) *
          Polynomial.X ^ r := by
    rw [localSignedPoly_def, blockLen_def, hS]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' : r < blockLen m := by simpa [blockLen_def] using Finset.mem_range.mp hr
    rw [localPattern_eq_xorFinset_of_lt_blockLen hr']
    rfl
  rw [hsum, signedPoly_xorFinset_eq_prod S (blockExp m), hS, hdiff]

private lemma one_sub_X_pow_ne_zero (p : ℕ) :
    (1 - Polynomial.X ^ (2 ^ p) : Polynomial ℤ) ≠ 0 := by
  intro h
  have h1 : (1 - Polynomial.X ^ (2 ^ p) : Polynomial ℤ).coeff 0 = 0 := by rw [h]; simp
  have hpow0 : (Polynomial.X ^ (2 ^ p) : Polynomial ℤ).coeff 0 = 0 := by
    rw [Polynomial.coeff_X_pow, ite_eq_right]
    intro h0
    exact Nat.ne_of_gt (Nat.two_pow_pos p) h0.symm
  simp [hpow0] at h1

private lemma one_add_X_pow_ne_zero (p : ℕ) :
    (1 + Polynomial.X ^ (2 ^ p) : Polynomial ℤ) ≠ 0 := by
  intro h
  have hev : (1 + Polynomial.X ^ (2 ^ p) : Polynomial ℤ).eval 1 = 0 := by rw [h]; simp
  simp at hev

/-- The local signed polynomial `localSignedPoly m` is nonzero. -/
theorem localSignedPoly_ne_zero (m : ℕ) : localSignedPoly m ≠ 0 := by
  rw [localSignedPoly_eq_prod]
  refine mul_ne_zero ?_ ?_
  · rw [Finset.prod_ne_zero_iff]
    intro p _
    exact one_sub_X_pow_ne_zero p
  · rw [Finset.prod_ne_zero_iff]
    intro p _
    exact one_add_X_pow_ne_zero p

private lemma rootMultiplicity_one_sub_X_pow (p : ℕ) :
    (1 - Polynomial.X ^ (2 ^ p) : Polynomial ℤ).rootMultiplicity 1 = 1 := by
  let g : Polynomial ℤ := -(∑ i ∈ Finset.range (2 ^ p), Polynomial.X ^ i)
  have hfact : (1 - Polynomial.X ^ (2 ^ p) : Polynomial ℤ) =
      (Polynomial.X - Polynomial.C 1) * g := by
    have hg := geom_sum_mul_neg (Polynomial.X : Polynomial ℤ) (2 ^ p)
    calc
      (1 - Polynomial.X ^ (2 ^ p) : Polynomial ℤ)
          = (∑ i ∈ Finset.range (2 ^ p), Polynomial.X ^ i) * (1 - Polynomial.X) := hg.symm
      _ = (Polynomial.X - Polynomial.C 1) * g := by
        simp only [g, Polynomial.C_1]
        ring
  have hsum : (∑ i ∈ Finset.range (2 ^ p), (Polynomial.X : Polynomial ℤ) ^ i).eval 1 =
      (2 ^ p : ℤ) := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp
  have hg_eval : g.eval 1 ≠ 0 := by
    simp only [g, Polynomial.eval_neg, hsum, ne_eq, neg_eq_zero]
    exact pow_ne_zero p (by decide)
  have hne : (Polynomial.X - Polynomial.C 1 : Polynomial ℤ) * g ≠ 0 :=
    hfact ▸ one_sub_X_pow_ne_zero p
  rw [hfact, Polynomial.rootMultiplicity_mul hne, Polynomial.rootMultiplicity_X_sub_C_self,
    Polynomial.rootMultiplicity_eq_zero hg_eval, add_zero]

private lemma rootMultiplicity_one_add_X_pow (p : ℕ) :
    (1 + Polynomial.X ^ (2 ^ p) : Polynomial ℤ).rootMultiplicity 1 = 0 := by
  apply Polynomial.rootMultiplicity_eq_zero
  simp

private lemma rootMultiplicity_prod_one_sub_X_pow (S : Finset ℕ) :
    (∏ p ∈ S, (1 - Polynomial.X ^ (2 ^ p) : Polynomial ℤ)).rootMultiplicity 1 = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hprod_ne : (∏ q ∈ S, (1 - Polynomial.X ^ (2 ^ q) : Polynomial ℤ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro q _
      exact one_sub_X_pow_ne_zero q
    have hmul_ne :
        (1 - Polynomial.X ^ (2 ^ p) : Polynomial ℤ) *
          (∏ q ∈ S, (1 - Polynomial.X ^ (2 ^ q))) ≠ 0 :=
      mul_ne_zero (one_sub_X_pow_ne_zero p) hprod_ne
    rw [Finset.prod_insert hp, Polynomial.rootMultiplicity_mul hmul_ne,
      rootMultiplicity_one_sub_X_pow, ih, Finset.card_insert_of_notMem hp, add_comm]

private lemma rootMultiplicity_prod_one_add_X_pow (T : Finset ℕ) :
    (∏ p ∈ T, (1 + Polynomial.X ^ (2 ^ p) : Polynomial ℤ)).rootMultiplicity 1 = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    have hprod_ne : (∏ q ∈ T, (1 + Polynomial.X ^ (2 ^ q) : Polynomial ℤ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro q _
      exact one_add_X_pow_ne_zero q
    have hmul_ne :
        (1 + Polynomial.X ^ (2 ^ p) : Polynomial ℤ) *
          (∏ q ∈ T, (1 + Polynomial.X ^ (2 ^ q))) ≠ 0 :=
      mul_ne_zero (one_add_X_pow_ne_zero p) hprod_ne
    rw [Finset.prod_insert hp, Polynomial.rootMultiplicity_mul hmul_ne,
      rootMultiplicity_one_add_X_pow, ih, zero_add]

/-- The local signed polynomial `localSignedPoly m` has root multiplicity
`(activeBlockBits m).card` at `1`. -/
theorem rootMultiplicity_localSignedPoly_one (m : ℕ) :
    (localSignedPoly m).rootMultiplicity 1 = (activeBlockBits m).card := by
  have hne := localSignedPoly_ne_zero m
  rw [localSignedPoly_eq_prod] at hne ⊢
  rw [Polynomial.rootMultiplicity_mul hne, rootMultiplicity_prod_one_sub_X_pow,
    rootMultiplicity_prod_one_add_X_pow, add_zero]

/-- In particular, `1` is a root of `localSignedPoly m` (so `orbitMorphism m` is balanced). -/
theorem eval_localSignedPoly_one (m : ℕ) : (localSignedPoly m).eval 1 = 0 := by
  have hpos : 0 < (localSignedPoly m).rootMultiplicity 1 := by
    rw [rootMultiplicity_localSignedPoly_one]
    exact one_le_card_activeBlockBits m
  exact (Polynomial.rootMultiplicity_pos (localSignedPoly_ne_zero m)).mp hpos

private noncomputable def eulerOp (f : Polynomial ℤ) : Polynomial ℤ :=
  Polynomial.X * Polynomial.derivative f

private lemma coeff_eulerOp (f : Polynomial ℤ) (r : ℕ) :
    (eulerOp f).coeff r = (r : ℤ) * f.coeff r := by
  cases r with
  | zero => simp [eulerOp]
  | succ r =>
    simp [eulerOp, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    ring

private lemma coeff_iterate_eulerOp (f : Polynomial ℤ) (d r : ℕ) :
    (eulerOp^[d] f).coeff r = (r : ℤ) ^ d * f.coeff r := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', coeff_eulerOp, ih, pow_succ', mul_assoc]

private lemma X_sub_C_pow_dvd_eulerOp {f : Polynomial ℤ} {k : ℕ}
    (h : (Polynomial.X - Polynomial.C 1) ^ (k + 1) ∣ f) :
    (Polynomial.X - Polynomial.C 1) ^ k ∣ eulerOp f := by
  rcases h with ⟨q, rfl⟩
  rw [eulerOp, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, Nat.add_sub_cancel]
  refine ⟨Polynomial.X * (Polynomial.C ((k + 1 : ℕ) : ℤ) * q +
      (Polynomial.X - Polynomial.C 1) * Polynomial.derivative q), ?_⟩
  rw [pow_succ']
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
  ring

private lemma X_sub_C_pow_dvd_iterate_eulerOp {f : Polynomial ℤ} {s d : ℕ}
    (h : (Polynomial.X - Polynomial.C 1) ^ s ∣ f) (hd : d ≤ s) :
    (Polynomial.X - Polynomial.C 1) ^ (s - d) ∣ eulerOp^[d] f := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    have hprev := ih (Nat.le_of_succ_le hd)
    have hsplit : s - d = (s - (d + 1)) + 1 := by omega
    rw [hsplit] at hprev
    exact X_sub_C_pow_dvd_eulerOp hprev

private lemma coeff_localSignedPoly (m r : ℕ) :
    (localSignedPoly m).coeff r =
      if r < blockLen m then (if localPattern m r then (-1 : ℤ) else 1) else 0 := by
  rw [localSignedPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]

private lemma natDegree_iterate_eulerOp_localSignedPoly (m d : ℕ) :
    (eulerOp^[d] (localSignedPoly m)).natDegree < blockLen m := by
  by_cases h0 : eulerOp^[d] (localSignedPoly m) = 0
  · rw [h0, Polynomial.natDegree_zero]
    exact Nat.pos_of_ne_zero (blockLen_ne_zero m)
  · refine (Polynomial.natDegree_lt_iff_degree_lt h0).mpr ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro r hr
    rw [coeff_iterate_eulerOp, coeff_localSignedPoly, ite_eq_right (not_lt.mpr hr), mul_zero]

/-- **PTE-equivalence of the morphism blocks**: for every `d < (activeBlockBits m).card`,
the signed `d`-th power sum of `localPattern m` over `0 ≤ r < blockLen m` vanishes. -/
theorem sum_localPattern_sign_mul_pow_eq_zero {m d : ℕ} (hd : d < (activeBlockBits m).card) :
    ∑ r ∈ Finset.range (blockLen m),
      (if localPattern m r then (-1 : ℤ) else 1) * (r : ℤ) ^ d = 0 := by
  have hdvd : (Polynomial.X - Polynomial.C 1) ^ (activeBlockBits m).card ∣
      localSignedPoly m := by
    simpa [rootMultiplicity_localSignedPoly_one m] using
      Polynomial.pow_rootMultiplicity_dvd (localSignedPoly m) 1
  have hdvd' := X_sub_C_pow_dvd_iterate_eulerOp hdvd hd.le
  have h1dvd : Polynomial.X - Polynomial.C 1 ∣ eulerOp^[d] (localSignedPoly m) := by
    have hpow : 1 ≤ (activeBlockBits m).card - d := by omega
    exact (pow_one (Polynomial.X - Polynomial.C (1 : ℤ)) ▸
      pow_dvd_pow (Polynomial.X - Polynomial.C (1 : ℤ)) hpow).trans hdvd'
  have hev0 : (eulerOp^[d] (localSignedPoly m)).eval 1 = 0 :=
    Polynomial.dvd_iff_isRoot.mp h1dvd
  rw [Polynomial.eval_eq_sum_range' (natDegree_iterate_eulerOp_localSignedPoly m d)] at hev0
  rw [← hev0]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr' : r < blockLen m := Finset.mem_range.mp hr
  rw [one_pow, mul_one, coeff_iterate_eulerOp, coeff_localSignedPoly, ite_eq_left hr', mul_comm]

/-- Equal `d`-th power sums over the `false` and `true` positions of the block `[0, blockLen m)`
for every `d < (activeBlockBits m).card`. -/
theorem sum_filter_localPattern_pow_eq {m d : ℕ} (hd : d < (activeBlockBits m).card) :
    ∑ r ∈ (Finset.range (blockLen m)).filter (fun r ↦ !localPattern m r), r ^ d =
      ∑ r ∈ (Finset.range (blockLen m)).filter (fun r ↦ localPattern m r), r ^ d := by
  apply Nat.cast_injective (R := ℤ)
  rw [← sub_eq_zero]
  push_cast
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans (sum_localPattern_sign_mul_pow_eq_zero hd)
  cases localPattern m r <;> simp

/-- Balancedness of `orbitMorphism m`: the `false`-block contains equally many `false` and `true`
letters. -/
theorem card_filter_localPattern_false_eq_true (m : ℕ) :
    ((Finset.range (blockLen m)).filter fun r ↦ !localPattern m r).card =
      ((Finset.range (blockLen m)).filter fun r ↦ localPattern m r).card := by
  have h := sum_filter_localPattern_pow_eq (m := m) (d := 0) (one_le_card_activeBlockBits m)
  simpa using h

end Papers.arxiv_2604_06243
