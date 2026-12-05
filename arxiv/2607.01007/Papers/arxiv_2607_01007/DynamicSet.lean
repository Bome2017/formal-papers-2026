module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Máximo
   Pérez-López, Simon R. Tarnow, "Tighter Bounds for Wheeler Determinization", arXiv:2607.01007,
   https://arxiv.org/abs/2607.01007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Computability.WordRAM.Notation
public import CslibFrontier.DataStructure.StateTransition
public import Papers.arxiv_2607_01007.Wheeler
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Word-RAM Bitvector Dynamic Set for Prefix/Suffix Families (Lemma 1)

This module formalizes Section 3.1 (`lemma:dynamic_set`, `main.tex:175–182`) of
Philip Bille, Inge Li Gørtz, Máximo Pérez-López, and Simon R. Tarnow,
*Tighter Bounds for Wheeler Determinization* (`arXiv:2607.01007`).

Given a prefix/suffix family `C` of intervals over `Fin n`, each interval `I = [lo, hi] ∈ C` is
uniquely identified by its endpoint sum `m_I + M_I ∈ {0, ..., 2n - 2}`. Packing a `2n - 1`-bit
array into `⌈(2n - 1) / w⌉` words of a `w`-bit Word RAM (`Cslib.WordRAM.Code .standard 10`),
we implement `search`, `insert`, and `delete` in `9`, `10`, and `12` worst-case instructions
respectively, using `2n - 1` active bits (`⌈(2n - 1) / w⌉` memory words, zero bits set outside
`[0, 2n - 1)`).

## Main definitions

* `Papers.arxiv_2607_01007.dynSetBits` and `Papers.arxiv_2607_01007.dynSetWords`: bit and
  word space bounds (`2n - 1` bits packed into `⌈(2n - 1) / w⌉` words).
* `Papers.arxiv_2607_01007.DynSetRep`: exact bit-level representation invariant on Word-RAM
  memory.
* `Papers.arxiv_2607_01007.dynSetSearchCode`, `Papers.arxiv_2607_01007.dynSetInsertCode`,
  `Papers.arxiv_2607_01007.dynSetDeleteCode`: structured Word-RAM subroutines.
* `Papers.arxiv_2607_01007.prefixSuffixSetSpec`: `Cslib.DataStructure.StateTransitionSpec`
  for search, insert, and delete on `C`.

## Main results

* `Papers.arxiv_2607_01007.dynSetSearch_spec`: `O(1)` (`≤ 9` instructions) worst-case search.
* `Papers.arxiv_2607_01007.dynSetInsert_spec`: `O(1)` (`≤ 10` instructions) worst-case insert.
* `Papers.arxiv_2607_01007.dynSetDelete_spec`: `O(1)` (`≤ 12` instructions) worst-case delete.
* `Papers.arxiv_2607_01007.lemma_dynamic_set`: combined statement of Lemma 1 (`main.tex:180–182`).
* `Papers.arxiv_2607_01007.dynamic_set_nonvacuous`: concrete non-degenerate witness on a
  prefix/suffix family over `Fin 4`.
-/

public section

namespace Papers.arxiv_2607_01007

open Cslib.WordRAM

/-! ### Bit-packing space and bitwise helper lemmas -/

/-- Exact number of active bits used for intervals over `Fin n`: `2 * n - 1`. -/
@[expose]
def dynSetBits (n : ℕ) : ℕ :=
  2 * n - 1

/-- Number of `w`-bit words storing `2 * n - 1` bits: `⌈(2n - 1) / w⌉`. -/
@[expose]
def dynSetWords (n w : ℕ) : ℕ :=
  (dynSetBits n + w - 1) / w

/-- Bit-level representation invariant: memory block `[base, base + dynSetWords n w)` stores
the `2n - 1`-bit indicator vector of endpoint sums of `S ⊆ Finset (Interval n)`. -/
structure DynSetRep {n : ℕ} (w base : ℕ) (mem : ℕ → ℕ) (S : Finset (Interval n)) : Prop where
  /-- Every word in the bitvector block fits in `w` bits. -/
  words_fit : ∀ q < dynSetWords n w, Fits w (mem (base + q))
  /-- Bit `k < 2n - 1` is `1` iff some interval in `S` has endpoint sum `k`. -/
  bit_iff : ∀ k < dynSetBits n,
    (mem (base + k / w)).testBit (k % w) = true ↔ ∃ I ∈ S, I.endpointSum = k
  /-- Unused padding bits `k ≥ 2n - 1` in the final word remain `0`. -/
  pad_zero : ∀ k, dynSetBits n ≤ k → k < dynSetWords n w * w →
    (mem (base + k / w)).testBit (k % w) = false

theorem dynSetWords_pos_mul_ge {n w : ℕ} (hw : 0 < w) :
    dynSetBits n ≤ dynSetWords n w * w := by
  unfold dynSetWords
  have hdiv := Nat.div_add_mod (dynSetBits n + w - 1) w
  have hmod : (dynSetBits n + w - 1) % w < w := Nat.mod_lt _ hw
  rw [Nat.mul_comm]
  omega

theorem div_lt_dynSetWords {n w k : ℕ} (hw : 0 < w) (hk : k < dynSetBits n) :
    k / w < dynSetWords n w := by
  have h1 : k < dynSetWords n w * w := lt_of_lt_of_le hk (dynSetWords_pos_mul_ge hw)
  exact (Nat.div_lt_iff_lt_mul hw).2 h1

theorem dynSetWords_le_two_mul {n w : ℕ} (hw : 0 < w) : dynSetWords n w ≤ 2 * n := by
  unfold dynSetWords dynSetBits
  have h1 : 2 * n - 1 + w - 1 < (2 * n + 1) * w := by
    have : 2 * n ≤ 2 * n * w := Nat.le_mul_of_pos_right (2 * n) hw
    rw [Nat.add_mul, one_mul]; omega
  exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hw).2 h1)

/-- Zeroed memory block represents the empty dynamic set `∅`. -/
theorem dynSetRep_empty {n w base : ℕ} {mem : ℕ → ℕ} (hw : 0 < w)
    (hzero : ∀ q < dynSetWords n w, mem (base + q) = 0) :
    DynSetRep (n := n) w base mem ∅ where
  words_fit q hq := by
    rw [hzero q hq]
    exact Nat.two_pow_pos w
  bit_iff k hk := by
    rw [hzero (k / w) (div_lt_dynSetWords hw hk)]
    simp
  pad_zero k _ hk := by
    have hq : k / w < dynSetWords n w := (Nat.div_lt_iff_lt_mul hw).2 hk
    rw [hzero (k / w) hq]
    simp

/-! ### Bit-level arithmetic lemmas for Word-RAM shifts and masks -/

private theorem fits_one_shiftLeft {w b : ℕ} (hb : b < w) : Fits w (1 <<< b) := by
  change (1 <<< b) < 2 ^ w
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.pow_lt_pow_right (by omega) hb

private theorem fits_or {w x y : ℕ} (hx : Fits w x) (hy : Fits w y) : Fits w (x ||| y) := by
  exact Nat.or_lt_two_pow hx hy

private theorem fits_xor {w x y : ℕ} (hx : Fits w x) (hy : Fits w y) : Fits w (x ^^^ y) := by
  exact Nat.xor_lt_two_pow hx hy

private theorem fits_and_one {w x : ℕ} (hw : 0 < w) : Fits w (x &&& 1) := by
  have h1 : x &&& 1 ≤ 1 := Nat.and_le_right
  have h2 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  exact lt_of_le_of_lt h1 h2

private theorem and_one_eq_toNat_testBit (x b : ℕ) :
    (x >>> b) &&& 1 = (x.testBit b).toNat := by
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ b) with h | h <;> simp [h]

private theorem testBit_or_one_shiftLeft (x b i : ℕ) :
    (x ||| (1 <<< b)).testBit i = (x.testBit i || decide (i = b)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hbi : b ≤ i
  · by_cases heq : i = b
    · subst heq; simp
    · have hgt : 1 ≤ i - b := by omega
      have htb : (1 : ℕ).testBit (i - b) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ≤ 2 ^ (i - b) := by
          calc
            2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (i - b) := Nat.pow_le_pow_right (by omega) hgt
        have hdiv : 1 / 2 ^ (i - b) = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      simp [hbi, heq, htb]
  · have hne : i ≠ b := by omega
    simp [hbi, hne]

private theorem testBit_xor_clear_bit (x b i : ℕ) :
    (x ^^^ (((x >>> b) &&& 1) <<< b)).testBit i =
      if i = b then false else x.testBit i := by
  rw [Nat.testBit_xor, and_one_eq_toNat_testBit]
  cases hx : x.testBit b
  · simp only [Bool.toNat_false, Nat.zero_shiftLeft, Nat.zero_testBit, Bool.xor_false]
    split_ifs with hi
    · subst hi; exact hx
    · rfl
  · simp only [Bool.toNat_true, Nat.testBit_shiftLeft]
    by_cases hi : i = b
    · subst hi; simp [hx]
    · simp only [hi, ↓reduceIte]
      by_cases hbi : b ≤ i
      · have hgt : 1 ≤ i - b := by omega
        have htb : (1 : ℕ).testBit (i - b) = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ≤ 2 ^ (i - b) := by
            calc
              2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ (i - b) := Nat.pow_le_pow_right (by omega) hgt
          have hdiv : 1 / 2 ^ (i - b) = 0 := Nat.div_eq_of_lt (by omega)
          simp [hdiv]
        simp [hbi, htb]
      · simp [hbi]

/-! ### Word-RAM register bank and structured programs (`Code .standard 10`) -/

/-! Register allocation for the bitvector dynamic set (`Fin 10`). -/
namespace DynSetReg

/-- Base address of the bitvector block. -/
abbrev rBase : Fin 10 := ⟨0, by decide⟩
/-- Input interval lower endpoint `lo`. -/
abbrev rLo : Fin 10 := ⟨1, by decide⟩
/-- Input interval upper endpoint `hi`. -/
abbrev rHi : Fin 10 := ⟨2, by decide⟩
/-- Output register (`1` if present, `0` if absent). -/
abbrev rRes : Fin 10 := ⟨3, by decide⟩
/-- Scratch: `idx = lo + hi`. -/
abbrev rIdx : Fin 10 := ⟨4, by decide⟩
/-- Scratch: machine word width `w`. -/
abbrev rW : Fin 10 := ⟨5, by decide⟩
/-- Scratch: word offset / memory address. -/
abbrev rAddr : Fin 10 := ⟨6, by decide⟩
/-- Scratch: bit offset `idx % w`. -/
abbrev rBit : Fin 10 := ⟨7, by decide⟩
/-- Scratch: loaded word. -/
abbrev rVal : Fin 10 := ⟨8, by decide⟩
/-- Scratch: constant `1` / bitmask. -/
abbrev rTmp : Fin 10 := ⟨9, by decide⟩

end DynSetReg

open DynSetReg

/-- `O(1)` worst-case bitvector search (`9` instructions): returns `1` in `rRes` iff bit
`rLo + rHi` is set in the bitvector at `rBase`. -/
@[expose]
def dynSetSearchCode : Code .standard 10 :=
  ram[
    rIdx ← rLo + rHi;
    rW ← width%;
    rAddr ← rIdx / rW;
    rBit ← rIdx % rW;
    rAddr ← rBase + rAddr;
    rVal ← *rAddr;
    rVal ← rVal >>> rBit;
    rTmp ← #1;
    rRes ← rVal &&& rTmp
  ]

/-- `O(1)` worst-case bitvector insertion (`10` instructions): sets bit `rLo + rHi` in the
bitvector at `rBase`. -/
@[expose]
def dynSetInsertCode : Code .standard 10 :=
  ram[
    rIdx ← rLo + rHi;
    rW ← width%;
    rAddr ← rIdx / rW;
    rBit ← rIdx % rW;
    rAddr ← rBase + rAddr;
    rVal ← *rAddr;
    rTmp ← #1;
    rTmp ← rTmp <<< rBit;
    rVal ← rVal ||| rTmp;
    *rAddr ← rVal
  ]

/-- `O(1)` worst-case bitvector deletion (`12` instructions): clears bit `rLo + rHi` in the
bitvector at `rBase`. -/
@[expose]
def dynSetDeleteCode : Code .standard 10 :=
  ram[
    rIdx ← rLo + rHi;
    rW ← width%;
    rAddr ← rIdx / rW;
    rBit ← rIdx % rW;
    rAddr ← rBase + rAddr;
    rVal ← *rAddr;
    rTmp ← rVal >>> rBit;
    rRes ← #1;
    rTmp ← rTmp &&& rRes;
    rTmp ← rTmp <<< rBit;
    rVal ← rVal ^^^ rTmp;
    *rAddr ← rVal
  ]

/-! ### Correctness and `O(1)` worst-case time specifications -/

/-- Shared word-fitting obligations for `dynSetSearch_spec`, `dynSetInsert_spec`, and
`dynSetDelete_spec`. -/
private theorem dynSet_fits_setup {n w base : ℕ} {S : Finset (Interval n)} {mem : ℕ → ℕ}
    (hw : 0 < w) (hfitIdx : Fits w (2 * n)) (hfitMem : Fits w (base + dynSetWords n w))
    (I : Interval n) (hrep : DynSetRep w base mem S) :
    I.endpointSum < dynSetBits n ∧
    I.endpointSum / w < dynSetWords n w ∧
    I.lo.val + I.hi.val = I.endpointSum ∧
    Fits w (I.lo.val + I.hi.val) ∧
    Fits w w ∧
    Fits w ((I.lo.val + I.hi.val) / w) ∧
    Fits w ((I.lo.val + I.hi.val) % w) ∧
    Fits w (base + (I.lo.val + I.hi.val) / w) ∧
    Fits w (mem (base + (I.lo.val + I.hi.val) / w)) ∧
    Fits w 1 := by
  have hk_lt : I.endpointSum < dynSetBits n := I.endpointSum_lt
  have hq_lt : I.endpointSum / w < dynSetWords n w := div_lt_dynSetWords hw hk_lt
  have hsum_eq : I.lo.val + I.hi.val = I.endpointSum := I.endpointSum_eq.symm
  have hfit_sum : Fits w (I.lo.val + I.hi.val) := hfitIdx.of_le (by
    rw [hsum_eq]; unfold dynSetBits at hk_lt; omega)
  have hfit_w : Fits w w := Nat.lt_two_pow_self
  exact ⟨hk_lt, hq_lt, hsum_eq, hfit_sum, hfit_w,
    hfit_sum.of_le (Nat.div_le_self _ _), hfit_w.of_le (Nat.mod_lt _ hw).le,
    hfitMem.of_le (by rw [hsum_eq]; omega),
    by rw [hsum_eq]; exact hrep.words_fit _ hq_lt,
    Nat.one_lt_two_pow (by omega)⟩

/-- Worst-case `O(1)` (`≤ 9` instructions) specification of `dynSetSearchCode` over any
prefix/suffix family `C`. -/
theorem dynSetSearch_spec {n w base : ℕ} {C : Set (Interval n)} {S : Finset (Interval n)}
    (hC : IsPrefixSuffixFamily C) (hSC : (S : Set (Interval n)) ⊆ C)
    (hw : 0 < w) (hfitIdx : Fits w (2 * n)) (hfitMem : Fits w (base + dynSetWords n w))
    {I : Interval n} (hIC : I ∈ C) {x : Data 10}
    (hrep : DynSetRep w base x.mem S)
    (hbase : x.regs rBase = base) (hlo : x.regs rLo = I.lo.val) (hhi : x.regs rHi = I.hi.val) :
    ∃ y, ExecWithin w dynSetSearchCode x y 9 ∧
      y.mem = x.mem ∧
      y.regs rBase = base ∧ y.regs rLo = I.lo.val ∧ y.regs rHi = I.hi.val ∧
      (y.regs rRes = 1 ↔ I ∈ S) ∧ y.regs rRes ≤ 1 := by
  obtain ⟨hk_lt, _, hsum_eq, hfit_sum, hfit_w, hfit_div, hfit_mod, hfit_addr, hfit_val,
    hfit_one⟩ := dynSet_fits_setup hw hfitIdx hfitMem I hrep
  have hfit_shr : Fits w (x.mem (base + (I.lo.val + I.hi.val) / w) >>>
      ((I.lo.val + I.hi.val) % w)) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact hfit_val.of_le (Nat.div_le_self _ _)
  have hfit_res : Fits w ((x.mem (base + (I.lo.val + I.hi.val) / w) >>>
      ((I.lo.val + I.hi.val) % w)) &&& 1) := fits_and_one hw
  refine WP.exists_execWithin (by
    dsimp only [dynSetSearchCode]
    wram_exec [hbase, hlo, hhi]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [hbase]
    · wram_simp [hlo]
    · wram_simp [hhi]
    · wram_simp
      rw [and_one_eq_toNat_testBit, hsum_eq]
      have htb := hrep.bit_iff I.endpointSum hk_lt
      constructor
      · intro h1
        have htrue : (x.mem (base + I.endpointSum / w)).testBit (I.endpointSum % w) = true := by
          cases h : (x.mem (base + I.endpointSum / w)).testBit (I.endpointSum % w) <;>
            simp_all
        obtain ⟨J, hJS, hJeq⟩ := htb.1 htrue
        have hEq : J = I := hC.endpointSum_injOn (hSC hJS) hIC hJeq
        exact hEq ▸ hJS
      · intro hIS
        have htrue : (x.mem (base + I.endpointSum / w)).testBit (I.endpointSum % w) = true :=
          htb.2 ⟨I, hIS, rfl⟩
        simp [htrue]
    · wram_simp
      exact Nat.and_le_right)

/-- Worst-case `O(1)` (`≤ 10` instructions) specification of `dynSetInsertCode`. -/
theorem dynSetInsert_spec {n w base : ℕ} {S : Finset (Interval n)}
    (hw : 0 < w) (hfitIdx : Fits w (2 * n)) (hfitMem : Fits w (base + dynSetWords n w))
    {I : Interval n} {x : Data 10}
    (hrep : DynSetRep w base x.mem S)
    (hbase : x.regs rBase = base) (hlo : x.regs rLo = I.lo.val) (hhi : x.regs rHi = I.hi.val) :
    ∃ y, ExecWithin w dynSetInsertCode x y 10 ∧
      DynSetRep w base y.mem (insert I S) ∧
      Modifies (Block.mk base (dynSetWords n w)).footprint x.mem y.mem ∧
      y.regs rBase = base ∧ y.regs rLo = I.lo.val ∧ y.regs rHi = I.hi.val := by
  obtain ⟨hk_lt, hq_lt, hsum_eq, hfit_sum, hfit_w, hfit_div, hfit_mod, hfit_addr, hfit_val,
    hfit_one⟩ := dynSet_fits_setup hw hfitIdx hfitMem I hrep
  have hfit_mask : Fits w (1 <<< ((I.lo.val + I.hi.val) % w)) :=
    fits_one_shiftLeft (Nat.mod_lt _ hw)
  have hfit_new : Fits w (x.mem (base + (I.lo.val + I.hi.val) / w) |||
      (1 <<< ((I.lo.val + I.hi.val) % w))) := fits_or hfit_val hfit_mask
  refine WP.exists_execWithin (by
    dsimp only [dynSetInsertCode]
    wram_exec [hbase, hlo, hhi]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- Prove `DynSetRep w base y.mem (insert I S)`
      constructor
      · intro q hq
        by_cases hqeq : q = I.endpointSum / w
        · subst hqeq
          wram_simp [hsum_eq]
          rw [← hsum_eq]
          exact hfit_new
        · have hne : base + q ≠ base + (I.lo.val + I.hi.val) / w := by rw [hsum_eq]; omega
          wram_simp [hne]
          exact hrep.words_fit q hq
      · intro k hk
        by_cases hqeq : k / w = I.endpointSum / w
        · have had : base + k / w = base + (I.lo.val + I.hi.val) / w := by rw [hsum_eq, hqeq]
          wram_simp [had, hsum_eq]
          rw [testBit_or_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq,
            ← hqeq, hrep.bit_iff k hk]
          constructor
          · rintro (⟨J, hJS, hJeq⟩ | hmod)
            · exact ⟨J, Finset.mem_insert_of_mem hJS, hJeq⟩
            · have hkeq : k = I.endpointSum := by
                have h1 := Nat.div_add_mod k w
                have h2 := Nat.div_add_mod I.endpointSum w
                rw [hqeq, hmod] at h1
                omega
              exact ⟨I, Finset.mem_insert_self _ _, hkeq.symm⟩
          · rintro ⟨J, hJins, hJeq⟩
            rcases Finset.mem_insert.1 hJins with rfl | hJS
            · exact Or.inr (congrArg (· % w) hJeq.symm)
            · exact Or.inl ⟨J, hJS, hJeq⟩
        · have hne : base + k / w ≠ base + (I.lo.val + I.hi.val) / w := by rw [hsum_eq]; omega
          wram_simp [hne]
          rw [hrep.bit_iff k hk]
          constructor
          · rintro ⟨J, hJS, hJeq⟩
            exact ⟨J, Finset.mem_insert_of_mem hJS, hJeq⟩
          · rintro ⟨J, hJins, hJeq⟩
            rcases Finset.mem_insert.1 hJins with rfl | hJS
            · exact absurd (congrArg (· / w) hJeq.symm) hqeq
            · exact ⟨J, hJS, hJeq⟩
      · intro k hk1 hk2
        by_cases hqeq : k / w = I.endpointSum / w
        · have had : base + k / w = base + (I.lo.val + I.hi.val) / w := by rw [hsum_eq, hqeq]
          wram_simp [had, hsum_eq]
          rw [testBit_or_one_shiftLeft, ← hqeq, hrep.pad_zero k hk1 hk2]
          have hmod_ne : k % w ≠ I.endpointSum % w := by
            intro hm
            have h1 := Nat.div_add_mod k w
            have h2 := Nat.div_add_mod I.endpointSum w
            rw [hqeq, hm] at h1
            omega
          simp [hmod_ne]
        · have hne : base + k / w ≠ base + (I.lo.val + I.hi.val) / w := by rw [hsum_eq]; omega
          wram_simp [hne]
          exact hrep.pad_zero k hk1 hk2
    · -- Prove `Modifies` footprint
      intro a ha
      have hne : a ≠ base + (I.lo.val + I.hi.val) / w := by
        intro heq
        apply ha
        rw [Block.mem_footprint, Block.Owns, heq, hsum_eq]
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hq_lt base⟩
      wram_simp [hne]
    · wram_simp [hbase]
    · wram_simp [hlo]
    · wram_simp [hhi])

/-- Worst-case `O(1)` (`≤ 12` instructions) specification of `dynSetDeleteCode` over any
prefix/suffix family `C`. -/
theorem dynSetDelete_spec {n w base : ℕ} {C : Set (Interval n)} {S : Finset (Interval n)}
    (hC : IsPrefixSuffixFamily C) (hSC : (S : Set (Interval n)) ⊆ C)
    (hw : 0 < w) (hfitIdx : Fits w (2 * n)) (hfitMem : Fits w (base + dynSetWords n w))
    {I : Interval n} (hIC : I ∈ C) {x : Data 10}
    (hrep : DynSetRep w base x.mem S)
    (hbase : x.regs rBase = base) (hlo : x.regs rLo = I.lo.val) (hhi : x.regs rHi = I.hi.val) :
    ∃ y, ExecWithin w dynSetDeleteCode x y 12 ∧
      DynSetRep w base y.mem (S.erase I) ∧
      Modifies (Block.mk base (dynSetWords n w)).footprint x.mem y.mem ∧
      y.regs rBase = base ∧ y.regs rLo = I.lo.val ∧ y.regs rHi = I.hi.val := by
  obtain ⟨hk_lt, hq_lt, hsum_eq, hfit_sum, hfit_w, hfit_div, hfit_mod, hfit_addr, hfit_val,
    hfit_one⟩ := dynSet_fits_setup hw hfitIdx hfitMem I hrep
  have hfit_shr : Fits w (x.mem (base + (I.lo.val + I.hi.val) / w) >>>
      ((I.lo.val + I.hi.val) % w)) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact hfit_val.of_le (Nat.div_le_self _ _)
  have hfit_one : Fits w 1 := Nat.one_lt_two_pow (by omega)
  have hfit_bit : Fits w ((x.mem (base + (I.lo.val + I.hi.val) / w) >>>
      ((I.lo.val + I.hi.val) % w)) &&& 1) := fits_and_one hw
  have hfit_mask : Fits w (((x.mem (base + (I.lo.val + I.hi.val) / w) >>>
      ((I.lo.val + I.hi.val) % w)) &&& 1) <<< ((I.lo.val + I.hi.val) % w)) := by
    have hle : ((x.mem (base + (I.lo.val + I.hi.val) / w) >>>
        ((I.lo.val + I.hi.val) % w)) &&& 1) ≤ 1 := Nat.and_le_right
    have hshl : (((x.mem (base + (I.lo.val + I.hi.val) / w) >>>
        ((I.lo.val + I.hi.val) % w)) &&& 1) <<< ((I.lo.val + I.hi.val) % w)) ≤
        (1 <<< ((I.lo.val + I.hi.val) % w)) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      exact Nat.mul_le_mul_right _ hle
    exact (fits_one_shiftLeft (Nat.mod_lt _ hw)).of_le hshl
  have hfit_new : Fits w (x.mem (base + (I.lo.val + I.hi.val) / w) ^^^
      (((x.mem (base + (I.lo.val + I.hi.val) / w) >>> ((I.lo.val + I.hi.val) % w)) &&& 1) <<<
        ((I.lo.val + I.hi.val) % w))) := fits_xor hfit_val hfit_mask
  refine WP.exists_execWithin (by
    dsimp only [dynSetDeleteCode]
    wram_exec [hbase, hlo, hhi]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro q hq
        by_cases hqeq : q = I.endpointSum / w
        · subst hqeq
          wram_simp [hsum_eq]
          rw [← hsum_eq]
          exact hfit_new
        · have hne : base + q ≠ base + (I.lo.val + I.hi.val) / w := by rw [hsum_eq]; omega
          wram_simp [hne]
          exact hrep.words_fit q hq
      · intro k hk
        by_cases hqeq : k / w = I.endpointSum / w
        · have had : base + k / w = base + (I.lo.val + I.hi.val) / w := by rw [hsum_eq, hqeq]
          wram_simp [had, hsum_eq]
          rw [testBit_xor_clear_bit, ← hqeq]
          by_cases hmod : k % w = I.endpointSum % w
          · have hkeq : k = I.endpointSum := by
              have h1 := Nat.div_add_mod k w
              have h2 := Nat.div_add_mod I.endpointSum w
              rw [hqeq, hmod] at h1
              omega
            simp only [hmod, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
            intro J hJer hJeq
            have hJmem := Finset.mem_erase.1 hJer
            exact hJmem.1 (hC.endpointSum_injOn (hSC hJmem.2) hIC (hJeq.trans hkeq))
          · simp only [hmod, ↓reduceIte, hrep.bit_iff k hk]
            have hne : k ≠ I.endpointSum := fun heq ↦ hmod (congrArg (· % w) heq)
            constructor
            · rintro ⟨J, hJS, hJeq⟩
              refine ⟨J, Finset.mem_erase.2 ⟨fun heq ↦ hne (heq ▸ hJeq).symm, hJS⟩, hJeq⟩
            · rintro ⟨J, hJer, hJeq⟩
              exact ⟨J, (Finset.mem_erase.1 hJer).2, hJeq⟩
        · have hne : base + k / w ≠ base + (I.lo.val + I.hi.val) / w := by rw [hsum_eq]; omega
          wram_simp [hne]
          rw [hrep.bit_iff k hk]
          have hkne : k ≠ I.endpointSum := fun heq ↦ hqeq (congrArg (· / w) heq)
          constructor
          · rintro ⟨J, hJS, hJeq⟩
            exact ⟨J, Finset.mem_erase.2 ⟨fun heq ↦ hkne (heq ▸ hJeq).symm, hJS⟩, hJeq⟩
          · rintro ⟨J, hJer, hJeq⟩
            exact ⟨J, (Finset.mem_erase.1 hJer).2, hJeq⟩
      · intro k hk1 hk2
        by_cases hqeq : k / w = I.endpointSum / w
        · have had : base + k / w = base + (I.lo.val + I.hi.val) / w := by rw [hsum_eq, hqeq]
          wram_simp [had, hsum_eq]
          rw [testBit_xor_clear_bit, ← hqeq, hrep.pad_zero k hk1 hk2]
          split_ifs <;> rfl
        · have hne : base + k / w ≠ base + (I.lo.val + I.hi.val) / w := by rw [hsum_eq]; omega
          wram_simp [hne]
          exact hrep.pad_zero k hk1 hk2
    · intro a ha
      have hne : a ≠ base + (I.lo.val + I.hi.val) / w := by
        intro heq
        apply ha
        rw [Block.mem_footprint, Block.Owns, heq, hsum_eq]
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hq_lt base⟩
      wram_simp [hne]
    · wram_simp [hbase]
    · wram_simp [hlo]
    · wram_simp [hhi])

/-! ### `Cslib.DataStructure.StateTransitionSpec` and Lemma 1 (`lemma:dynamic_set`) -/

/-- Dynamic set operations over intervals in `Interval n`. -/
inductive DynSetOp (n : ℕ) where
  /-- Search for membership of interval `I`. -/
  | search (I : Interval n)
  /-- Insert interval `I`. -/
  | insert (I : Interval n)
  /-- Delete interval `I`. -/
  | delete (I : Interval n)
  deriving DecidableEq

/-- Canonical `Cslib.DataStructure.StateTransitionSpec` for a dynamic set over a prefix/suffix
family `C` of intervals over `Fin n`. -/
def prefixSuffixSetSpec {n : ℕ} (C : Set (Interval n)) :
    Cslib.DataStructure.StateTransitionSpec where
  State := Finset (Interval n)
  Op := DynSetOp n
  Result
    | .search _ => Bool
    | .insert _ => PUnit
    | .delete _ => PUnit
  valid S
    | .search I => (S : Set (Interval n)) ⊆ C ∧ I ∈ C
    | .insert I => (S : Set (Interval n)) ⊆ C ∧ I ∈ C
    | .delete I => (S : Set (Interval n)) ⊆ C ∧ I ∈ C
  step S
    | .search I, S', b => S' = S ∧ b = decide (I ∈ S)
    | .insert I, S', _ => S' = insert I S
    | .delete I, S', _ => S' = S.erase I

/-- **Lemma 1 (`lemma:dynamic_set`, `main.tex:180–182`)**: for any prefix/suffix family `C` of
intervals over `Fin n`, the Word-RAM bitvector data structure (`dynSetSearchCode`,
`dynSetInsertCode`, `dynSetDeleteCode`) uses `2 * n - 1` active bits (`⌈(2n - 1) / w⌉` words)
and implements `search`, `insert`, and `delete` over `C` in worst-case `O(1)` time (`≤ 12`
instructions per operation). -/
theorem lemma_dynamic_set {n w base : ℕ} {C : Set (Interval n)}
    (hC : IsPrefixSuffixFamily C) (hw : 0 < w)
    (hfitIdx : Fits w (2 * n)) (hfitMem : Fits w (base + dynSetWords n w)) :
    dynSetBits n = 2 * n - 1 ∧
    (∀ {S : Finset (Interval n)} {I : Interval n} {x : Data 10},
      (S : Set (Interval n)) ⊆ C → I ∈ C →
      DynSetRep w base x.mem S →
      x.regs rBase = base → x.regs rLo = I.lo.val → x.regs rHi = I.hi.val →
      (∃ y, ExecWithin w dynSetSearchCode x y 12 ∧ y.mem = x.mem ∧
        (y.regs rRes = 1 ↔ I ∈ S)) ∧
      (∃ y, ExecWithin w dynSetInsertCode x y 12 ∧
        DynSetRep w base y.mem (insert I S) ∧
        Modifies (Block.mk base (dynSetWords n w)).footprint x.mem y.mem) ∧
      (∃ y, ExecWithin w dynSetDeleteCode x y 12 ∧
        DynSetRep w base y.mem (S.erase I) ∧
        Modifies (Block.mk base (dynSetWords n w)).footprint x.mem y.mem)) := by
  refine ⟨rfl, fun hSC hIC hrep hbase hlo hhi ↦ ?_⟩
  obtain ⟨y₁, he₁, hm₁, _, _, _, hres, _⟩ :=
    dynSetSearch_spec hC hSC hw hfitIdx hfitMem hIC hrep hbase hlo hhi
  obtain ⟨y₂, he₂, hrep₂, hmod₂, _, _, _⟩ :=
    dynSetInsert_spec hw hfitIdx hfitMem hrep hbase hlo hhi
  obtain ⟨y₃, he₃, hrep₃, hmod₃, _, _, _⟩ :=
    dynSetDelete_spec hC hSC hw hfitIdx hfitMem hIC hrep hbase hlo hhi
  exact ⟨⟨y₁, he₁.mono (by omega), hm₁, hres⟩,
    ⟨y₂, he₂.mono (by omega), hrep₂, hmod₂⟩,
    ⟨y₃, he₃, hrep₃, hmod₃⟩⟩

/-- Concrete non-degenerate joint-hypothesis witness for Lemma 1 on a 5-interval prefix/suffix
family over `Fin 4` at word width `w = 8`. -/
theorem dynamic_set_nonvacuous :
    let I₀ : Interval 4 := ⟨0, 0, by decide⟩
    let I₁ : Interval 4 := ⟨1, 1, by decide⟩
    let I₂ : Interval 4 := ⟨1, 2, by decide⟩
    let I₃ : Interval 4 := ⟨1, 3, by decide⟩
    let I₄ : Interval 4 := ⟨2, 3, by decide⟩
    let C : Set (Interval 4) := {I₀, I₁, I₂, I₃, I₄}
    IsPrefixSuffixFamily C ∧
    0 < (8 : ℕ) ∧ Fits 8 (2 * 4) ∧ Fits 8 (0 + dynSetWords 4 8) ∧
    dynSetBits 4 = 7 ∧ dynSetWords 4 8 = 1 := by
  refine ⟨?_, by omega, by decide, by decide, rfl, rfl⟩
  rw [isPrefixSuffixFamily_iff_no_strict_containment]
  intro I hI J hJ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI hJ
  rcases hI with rfl | rfl | rfl | rfl | rfl <;>
    rcases hJ with rfl | rfl | rfl | rfl | rfl <;>
    decide

end Papers.arxiv_2607_01007
