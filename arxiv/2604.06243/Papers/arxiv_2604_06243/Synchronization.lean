module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "The Thue-Morse Transform",
   arXiv:2604.06243, https://arxiv.org/abs/2604.06243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Period
public import Papers.arxiv_2604_06243.Derivative

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# The Thue-Morse Transform: Synchronization and Unconditional Complexity Recurrence

This module formalizes Section 6.1.2, Section 6.1.3, and the unconditional complexity recurrence
of Benoit Cloitre's *The Thue-Morse Transform*
(`arXiv:2604.06243`), proving that every derivative word `derivWord m` (`m ≥ 1`) is the fixed
point of an explicit `blockLen m`-uniform morphism `derivMorphism m`, synchronizes at delay
`2 * blockLen m - 1`, and yields the unconditional complexity recurrence for `wordComplexity m`.

## Main declarations

- `derivMorphism`, `derivMorphism_def`, `derivMorphism_block`, `isProlongable_derivMorphism_true`,
  `thetaWord`, `derivMorphism_wordBlock_eq`, `fixedPoint_derivMorphism`: the `(blockLen m)`-uniform
  morphism `\Theta_m` generating `derivWord m` from `true`.
- `activeBlockBits_two_pow`, `etaBit_two_pow`, `thetaPattern_two_pow`, `thetaWord_two_pow`,
  `derivMorphism_wordBlock_two_pow_true`, `derivMorphism_wordBlock_two_pow_false`,
  `fixedPoint_derivMorphism_two_pow`: explicit primary morphism blocks for `m = 2 ^ k`.
- `derivWord_two_pow_eq_false_iff`, `mod_eq_of_derivWord_two_pow_eq_false`,
  `derivWord_two_pow_consecutive_zeros`, `derivWord_two_pow_next_false_gap`,
  `exists_false_derivWord_two_pow_after`, `exists_false_derivWord_two_pow_in_window`,
  `exists_derivWord_two_pow_gap_blockLen`, `exists_derivWord_two_pow_gap_two_mul_blockLen`,
  `synchronizesAt_two_pow`: zero geometry and synchronization for primary levels `m = 2 ^ k`.
- `maxActiveBlockBit`, `thetaPeriod`, `maxActiveBlockBit_mem`, `maxActiveBlockBit_lt_blockExp`,
  `thetaPeriod_dvd_blockLen`, `thetaPeriod_lt_blockLen`, `two_mul_thetaPeriod_le_blockLen`,
  `gammaFn_eq_of_mem_Icc_maxActiveBlockBit`, `hasPeriod_thetaWord`, `minimalPeriod_thetaWord`:
  internal pattern periodicity (`P_m = 2^{\ell_m}`) and minimal period via Fine–Wilf.
- `etaBit_eq_false_of_not_two_pow`, `derivMorphism_wordBlock_of_not_two_pow`,
  `fixedPoint_derivMorphism_of_not_two_pow`, `punctured_translation_const`,
  `synchronizesAt_derivWord`: transition morphic form for non-power-of-two `m`, the punctured
  translation lemma, and general synchronization at delay `2 * blockLen m - 1`.
- `wordComplexity_recurrence_zero`, `wordComplexity_recurrence_pos`,
  `wordComplexity_one_two_mul`, `wordComplexity_one_two_mul_add_one`,
  `wordComplexity_two_four_mul`, `wordComplexity_two_four_mul_add_one`,
  `wordComplexity_two_four_mul_add_two`, `wordComplexity_two_four_mul_add_three`:
  unconditional complexity recurrence for all `m ≥ 1` and specializations to `m = 1, 2`.

## Source correspondence

- Section 6.1.2 (lines 1299–1386):
  - `\label{lem:derived-morphism-primary}`: `derivMorphism`, `etaBit_two_pow`,
    `thetaPattern_two_pow`, `thetaWord_two_pow`, `derivMorphism_wordBlock_two_pow_true`,
    `derivMorphism_wordBlock_two_pow_false`, `fixedPoint_derivMorphism_two_pow`.
  - `\label{lem:zero-geometry}`: `derivWord_two_pow_eq_false_iff`,
    `mod_eq_of_derivWord_two_pow_eq_false`, `derivWord_two_pow_consecutive_zeros`,
    `derivWord_two_pow_next_false_gap`, `exists_false_derivWord_two_pow_after`,
    `exists_false_derivWord_two_pow_in_window`, `exists_derivWord_two_pow_gap_blockLen`,
    `exists_derivWord_two_pow_gap_two_mul_blockLen`.
  - `\label{thm:dnc-primary}`: `synchronizesAt_two_pow`.
- Section 6.1.3 (lines 1388–1601):
  - `\label{lem:theta-periodicity}`: `maxActiveBlockBit`, `thetaPeriod`,
    `maxActiveBlockBit_mem`, `maxActiveBlockBit_lt_blockExp`, `thetaPeriod_dvd_blockLen`,
    `thetaPeriod_lt_blockLen`, `two_mul_thetaPeriod_le_blockLen`,
    `gammaFn_eq_of_mem_Icc_maxActiveBlockBit`, `hasPeriod_thetaWord`, `minimalPeriod_thetaWord`.
  - `\label{lem:transition-morphic}`: `etaBit_eq_false_of_not_two_pow`,
    `derivMorphism_wordBlock_of_not_two_pow`, `fixedPoint_derivMorphism_of_not_two_pow`.
  - `\label{lem:translation-perforee}`: `punctured_translation_const`.
  - `\label{thm:dnc-general}`: `synchronizesAt_derivWord`.
- `\label{thm:complexity-recurrence}` (lines 1009–1040, 1603–1608):
  `wordComplexity_recurrence_zero`, `wordComplexity_recurrence_pos`,
  `wordComplexity_one_two_mul`, `wordComplexity_one_two_mul_add_one`,
  `wordComplexity_two_four_mul`, `wordComplexity_two_four_mul_add_one`,
  `wordComplexity_two_four_mul_add_two`, `wordComplexity_two_four_mul_add_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_06243

/-! ### Local bitwise and arithmetic helpers -/

private lemma padicValNat_two_one : padicValNat 2 1 = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd (by decide)

private lemma padicValNat_lt_of_lt_two_pow {x h : ℕ} (hx_pos : 0 < x) (hx : x < 2 ^ h) :
    padicValNat 2 x < h := by
  have hdvd : 2 ^ padicValNat 2 x ∣ x := by
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd 2 x
  have hle : 2 ^ padicValNat 2 x ≤ x := Nat.le_of_dvd hx_pos hdvd
  exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (hle.trans_lt hx)

private lemma padicValNat_two_pow_self (e : ℕ) : padicValNat 2 (2 ^ e) = e := by
  rw [Nat.padicValNat_def]
  exact multiplicity_base_pow Nat.one_lt_two e

private lemma le_padicValNat_of_two_pow_dvd {x e : ℕ} (hx : 0 < x) (hdvd : 2 ^ e ∣ x) :
    e ≤ padicValNat 2 x := by
  by_contra! hlt
  have hndvd : ¬ 2 ^ (padicValNat 2 x + 1) ∣ x := by
    rw [Nat.padicValNat_def]
    exact pow_succ_multiplicity_not_dvd (p := 2) hx.ne'
  exact hndvd ((Nat.pow_dvd_pow 2 hlt).trans hdvd)

private lemma xor_lt_two_pow_of_lt {p j k : ℕ} (hp : p < 2 ^ k) (hj : j < k) :
    p ^^^ 2 ^ j < 2 ^ k :=
  Nat.xor_lt_two_pow hp (Nat.pow_lt_pow_right Nat.one_lt_two hj)

private lemma pred_mul_add_self (a b : ℕ) (ha : 1 ≤ a) : (a - 1) * b + b = a * b := by
  rw [← Nat.add_one_mul, Nat.sub_add_cancel ha]

private lemma false_of_derivWord_eq_false_succ {m q : ℕ} (hm : 1 ≤ m)
    (h0 : derivWord m q = false) (h1 : derivWord m (q + 1) = false) : False := by
  refine no_false_false_derivWord hm ⟨q, ?_⟩
  refine List.ext_getElem (by simp) fun u hu₁ _ ↦ ?_
  have hu : u < 2 := by simpa using hu₁
  rw [List.getElem_infSlice]
  rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;> simp [h0, h1]

private lemma mod_eq_of_add_mod_eq {B i j t : ℕ} (hB : 0 < B)
    (heq : (i + t) % B = (j + t) % B) : i % B = j % B := by
  have h1 := congrArg (fun z ↦ (z + (B - t % B)) % B) heq
  have ht_mod : t % B < B := Nat.mod_lt t hB
  have hcalc : ∀ w, ((w + t) % B + (B - t % B)) % B = w % B := by
    intro w
    rw [Nat.mod_add_mod]
    have hdecomp : t = B * (t / B) + t % B := (Nat.div_add_mod t B).symm
    calc
      (w + t + (B - t % B)) % B
          = (w + B * (t / B + 1)) % B := by
            congr 1
            nth_rw 1 [hdecomp]
            rw [mul_add, mul_one]
            omega
      _ = w % B := Nat.add_mul_mod_self_left w B (t / B + 1)
  rwa [hcalc i, hcalc j] at h1

private lemma derivWord_add_eq_of_infSlice_eq {m i j L t : ℕ}
    (h : InfiniteWord.infSlice (derivWord m) i L = InfiniteWord.infSlice (derivWord m) j L)
    (ht : t < L) : derivWord m (i + t) = derivWord m (j + t) := by
  have hti : t < (InfiniteWord.infSlice (derivWord m) i L).length := by simpa using ht
  have htj : t < (InfiniteWord.infSlice (derivWord m) j L).length := by simpa using ht
  have h0 := congrArg (·[t]?) h
  rw [List.getElem?_eq_getElem hti, List.getElem?_eq_getElem htj,
    InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice] at h0
  exact Option.some.inj h0

/-! ### Derivative morphism and fixed-point presentation -/

/-- The `(blockLen m)`-uniform morphism `\Theta_m` on `Bool` whose internal block prefix is
`thetaPattern m` and whose last letter is `xor (etaBit m) c`. -/
def derivMorphism (m : ℕ) : TauCeti.UniformMorphism (blockLen m) Bool where
  block c d := if d.val < blockLen m - 1 then thetaPattern m d.val else xor (etaBit m) c

/-- Definitional equation for `derivMorphism`. -/
theorem derivMorphism_def (m : ℕ) :
    derivMorphism m =
      ⟨fun c d ↦ if d.val < blockLen m - 1 then thetaPattern m d.val else xor (etaBit m) c⟩ :=
  rfl

/-- Evaluation of `(derivMorphism m).block` on a Boolean letter and digit. -/
@[simp, grind =]
theorem derivMorphism_block (m : ℕ) (c : Bool) (d : Fin (blockLen m)) :
    (derivMorphism m).block c d =
      if d.val < blockLen m - 1 then thetaPattern m d.val else xor (etaBit m) c :=
  rfl

/-- At `r = 0`, `thetaPattern m 0 = true` for every `m`. -/
@[simp, grind =]
theorem thetaPattern_zero (m : ℕ) : thetaPattern m 0 = true := by
  rw [thetaPattern_def, zero_add, padicValNat_two_one, gammaFn_zero]

/-- The uniform morphism `derivMorphism m` is prolongable at `true`. -/
theorem isProlongable_derivMorphism_true (m : ℕ) : (derivMorphism m).IsProlongable true := by
  rw [TauCeti.UniformMorphism.isProlongable_iff, derivMorphism_block]
  have hB : 2 ≤ blockLen m := two_le_blockLen m
  have h0 : ((0 : Fin (blockLen m)) : ℕ) < blockLen m - 1 := by
    change 0 < blockLen m - 1
    omega
  rw [ite_eq_left h0]
  exact thetaPattern_zero m

/-- The internal block pattern `\theta_m` as a finite word of length `blockLen m - 1`. -/
def thetaWord (m : ℕ) : List Bool :=
  (List.range (blockLen m - 1)).map (thetaPattern m)

/-- Definitional equation for `thetaWord`. -/
theorem thetaWord_def (m : ℕ) :
    thetaWord m = (List.range (blockLen m - 1)).map (thetaPattern m) := rfl

/-- Length of `thetaWord m` is `blockLen m - 1`. -/
@[simp, grind =]
theorem length_thetaWord (m : ℕ) : (thetaWord m).length = blockLen m - 1 := by
  simp [thetaWord_def]

/-- Indexing into `thetaWord m` yields `thetaPattern m r`. -/
@[simp, grind =]
theorem getElem_thetaWord (m r : ℕ) (hr : r < (thetaWord m).length) :
    (thetaWord m)[r] = thetaPattern m r := by
  simp [thetaWord_def]

/-- Single-letter block of `derivMorphism m` at `c` decomposes as
`thetaWord m ++ [xor (etaBit m) c]`. -/
theorem derivMorphism_wordBlock_eq (m : ℕ) (c : Bool) :
    (derivMorphism m).wordBlock c = thetaWord m ++ [xor (etaBit m) c] := by
  have hB : 2 ≤ blockLen m := two_le_blockLen m
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  have hi : i < blockLen m := by simpa using hi₁
  rw [(derivMorphism m).getElem_wordBlock c i hi₁, derivMorphism_block]
  by_cases hil : i < blockLen m - 1
  · have hi_theta : i < (thetaWord m).length := by simpa [length_thetaWord] using hil
    rw [ite_eq_left hil, List.getElem_append_left hi_theta, getElem_thetaWord]
  · have hi_ge : (thetaWord m).length ≤ i := by simpa [length_thetaWord] using Nat.le_of_not_lt hil
    have hi_sub : i - (thetaWord m).length = 0 := by
      rw [length_thetaWord]
      omega
    rw [ite_eq_right hil, List.getElem_append_right hi_ge]
    simp only [hi_sub, List.getElem_singleton]

/-- For every `m ≥ 1`, `derivWord m` is the fixed point of `derivMorphism m` starting at `true`. -/
theorem fixedPoint_derivMorphism {m : ℕ} (hm : 1 ≤ m) :
    (derivMorphism m).fixedPoint true = derivWord m := by
  symm
  refine ((isProlongable_derivMorphism_true m).eq_fixedPoint_iff (two_le_blockLen m)).mpr
    ⟨by simpa using derivWord_two_mul hm 0, fun n d ↦ ?_⟩
  have hB : 2 ≤ blockLen m := two_le_blockLen m
  rw [mul_comm (blockLen m) n, derivMorphism_block]
  by_cases hd : d.val < blockLen m - 1
  · rw [ite_eq_left hd]
    exact derivWord_block_internal hm (by omega)
  · have hdeq : d.val = blockLen m - 1 := by
      have hdlt := d.isLt
      omega
    rw [ite_eq_right hd, hdeq]
    exact derivWord_block_end hm n

/-- Pointwise evaluation of `fixedPoint_derivMorphism`. -/
theorem fixedPoint_derivMorphism_apply {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (derivMorphism m).fixedPoint true n = derivWord m n :=
  congrFun (fixedPoint_derivMorphism hm) n

/-- For `m = 2 ^ k`, the active block bit set is the singleton `{0}`. -/
theorem activeBlockBits_two_pow (k : ℕ) : activeBlockBits (2 ^ k) = {0} := by
  ext p
  simp only [activeBlockBits_def, Finset.mem_filter, Finset.mem_range, blockExp_two_pow,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hland⟩
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hp] at hland
    exact hland
  · rintro rfl
    exact ⟨Nat.two_pow_pos k, Nat.zero_and _⟩

/-- For `m = 2 ^ k`, the end-of-block toggle bit `etaBit (2 ^ k)` is `true`. -/
@[simp, grind =]
theorem etaBit_two_pow (k : ℕ) : etaBit (2 ^ k) = true := by
  rw [etaBit_def, activeBlockBits_two_pow, Finset.card_singleton]
  decide

/-- For `m = 2 ^ k` and `t < 2 ^ k`, `gammaFn (2 ^ k) t = true`. -/
theorem gammaFn_two_pow_of_lt {k t : ℕ} (ht : t < 2 ^ k) : gammaFn (2 ^ k) t = true := by
  have hfilt : ((Finset.range (t + 1)).filter fun s ↦ s &&& (2 ^ k - 1) = 0) = {0} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, hland⟩
      have hslt : s < 2 ^ k := by omega
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hslt] at hland
      exact hland
    · rintro rfl
      exact ⟨Nat.succ_pos t, Nat.zero_and _⟩
  rw [gammaFn_def, hfilt, Finset.card_singleton]
  decide

/-- For `m = 2 ^ k` and `r ≤ blockLen (2 ^ k) - 2`, `thetaPattern (2 ^ k) r = true`. -/
theorem thetaPattern_two_pow {r : ℕ} (k : ℕ) (hr : r ≤ blockLen (2 ^ k) - 2) :
    thetaPattern (2 ^ k) r = true := by
  have hB : 2 ≤ blockLen (2 ^ k) := two_le_blockLen (2 ^ k)
  have hr1 : r + 1 < 2 ^ (2 ^ k) := by
    rw [← blockLen_two_pow]
    omega
  have hval : padicValNat 2 (r + 1) < 2 ^ k := padicValNat_lt_of_lt_two_pow (Nat.succ_pos r) hr1
  rw [thetaPattern_def]
  exact gammaFn_two_pow_of_lt hval

/-- For `m = 2 ^ k`, `thetaWord (2 ^ k)` consists solely of `true` letters. -/
theorem thetaWord_two_pow (k : ℕ) :
    thetaWord (2 ^ k) = List.replicate (blockLen (2 ^ k) - 1) true := by
  refine List.ext_getElem (by simp) fun r hr₁ _ ↦ ?_
  have hr : r ≤ blockLen (2 ^ k) - 2 := by
    rw [length_thetaWord] at hr₁
    omega
  rw [getElem_thetaWord _ _ hr₁, List.getElem_replicate, thetaPattern_two_pow k hr]

/-- For `m = 2 ^ k`, `(derivMorphism (2 ^ k)).wordBlock true = 1^{B - 1} 0`. -/
theorem derivMorphism_wordBlock_two_pow_true (k : ℕ) :
    (derivMorphism (2 ^ k)).wordBlock true =
      List.replicate (blockLen (2 ^ k) - 1) true ++ [false] := by
  rw [derivMorphism_wordBlock_eq, thetaWord_two_pow, etaBit_two_pow]
  rfl

/-- For `m = 2 ^ k`, `(derivMorphism (2 ^ k)).wordBlock false = 1^B`. -/
theorem derivMorphism_wordBlock_two_pow_false (k : ℕ) :
    (derivMorphism (2 ^ k)).wordBlock false = List.replicate (blockLen (2 ^ k)) true := by
  have hB : 2 ≤ blockLen (2 ^ k) := two_le_blockLen (2 ^ k)
  rw [derivMorphism_wordBlock_eq, thetaWord_two_pow, etaBit_two_pow]
  change List.replicate (blockLen (2 ^ k) - 1) true ++ [true] =
    List.replicate (blockLen (2 ^ k)) true
  rw [← List.replicate_succ', Nat.sub_add_cancel (by omega)]

/-- Primary morphic characterization: for `m = 2 ^ k`, `derivWord (2 ^ k)` is the fixed point of
`derivMorphism (2 ^ k)` starting at `true`. -/
theorem fixedPoint_derivMorphism_two_pow (k : ℕ) :
    (derivMorphism (2 ^ k)).fixedPoint true = derivWord (2 ^ k) :=
  fixedPoint_derivMorphism Nat.one_le_two_pow

/-! ### Primary zero geometry and synchronization for `m = 2 ^ k` -/

/-- Exact characterization of zero (`false`) positions in `derivWord (2 ^ k)`. -/
theorem derivWord_two_pow_eq_false_iff (k n : ℕ) :
    derivWord (2 ^ k) n = false ↔
      n % blockLen (2 ^ k) = blockLen (2 ^ k) - 1 ∧
        derivWord (2 ^ k) (n / blockLen (2 ^ k)) = true := by
  have hB : 2 ≤ blockLen (2 ^ k) := two_le_blockLen (2 ^ k)
  have hdiv : n = (n / blockLen (2 ^ k)) * blockLen (2 ^ k) + n % blockLen (2 ^ k) := by
    rw [mul_comm]
    exact (Nat.div_add_mod n (blockLen (2 ^ k))).symm
  by_cases hmod : n % blockLen (2 ^ k) = blockLen (2 ^ k) - 1
  · conv_lhs => rw [hdiv, hmod]
    rw [derivWord_block_end Nat.one_le_two_pow, etaBit_two_pow]
    simp only [hmod, true_and]
    cases derivWord (2 ^ k) (n / blockLen (2 ^ k)) <;> decide
  · have hr_lt : n % blockLen (2 ^ k) < blockLen (2 ^ k) := Nat.mod_lt n (by omega)
    have hr_le : n % blockLen (2 ^ k) ≤ blockLen (2 ^ k) - 2 := by omega
    conv_lhs => rw [hdiv]
    rw [derivWord_block_internal Nat.one_le_two_pow hr_le, thetaPattern_two_pow k hr_le]
    simp only [Bool.true_eq_false, false_iff, not_and]
    intro hcontra
    exact absurd hcontra hmod

/-- Every zero (`false`) of `derivWord (2 ^ k)` lies at residue `blockLen (2 ^ k) - 1` modulo
`blockLen (2 ^ k)`. -/
theorem mod_eq_of_derivWord_two_pow_eq_false {k n : ℕ} (hn : derivWord (2 ^ k) n = false) :
    n % blockLen (2 ^ k) = blockLen (2 ^ k) - 1 :=
  ((derivWord_two_pow_eq_false_iff k n).mp hn).1

/-- For every `k : ℕ`, the first zero of `derivWord (2 ^ k)` occurs at `blockLen (2 ^ k) - 1`. -/
theorem derivWord_two_pow_blockLen_sub_one (k : ℕ) :
    derivWord (2 ^ k) (blockLen (2 ^ k) - 1) = false := by
  have hB : 2 ≤ blockLen (2 ^ k) := two_le_blockLen (2 ^ k)
  rw [derivWord_two_pow_eq_false_iff]
  refine ⟨Nat.mod_eq_of_lt (by omega), ?_⟩
  rw [Nat.div_eq_of_lt (by omega)]
  simpa using derivWord_two_mul Nat.one_le_two_pow 0

/-- After any zero `i` of `derivWord (2 ^ k)`, the next zero occurs either at distance
`blockLen (2 ^ k)` or at distance `2 * blockLen (2 ^ k)`. -/
theorem derivWord_two_pow_consecutive_zeros {k i : ℕ} (hi : derivWord (2 ^ k) i = false) :
    (derivWord (2 ^ k) (i + blockLen (2 ^ k)) = false ∧
        ∀ t, i < t → t < i + blockLen (2 ^ k) → derivWord (2 ^ k) t = true) ∨
      (derivWord (2 ^ k) (i + blockLen (2 ^ k)) = true ∧
        derivWord (2 ^ k) (i + 2 * blockLen (2 ^ k)) = false ∧
        ∀ t, i < t → t < i + 2 * blockLen (2 ^ k) → derivWord (2 ^ k) t = true) := by
  let B := blockLen (2 ^ k)
  have hB : 2 ≤ B := two_le_blockLen (2 ^ k)
  have himod : i % B = B - 1 := mod_eq_of_derivWord_two_pow_eq_false hi
  have hmod_1 : (i + B) % B = B - 1 := by
    rw [Nat.add_mod_right, himod]
  have hdiv_1 : (i + B) / B = i / B + 1 :=
    Nat.add_div_right i (by omega)
  have hmod_2 : (i + 2 * B) % B = B - 1 := by
    rw [show i + 2 * B = i + B * 2 by ring, Nat.add_mul_mod_self_left, himod]
  have hdiv_2 : (i + 2 * B) / B = i / B + 2 := by
    rw [show i + 2 * B = i + B * 2 by ring, Nat.add_mul_div_left _ _ (by omega)]
  have h_between : ∀ s t, s % B = B - 1 → s < t → t < s + B → derivWord (2 ^ k) t = true := by
    intro s t hsmod hst hts
    have htmod : t % B ≠ B - 1 := by
      have hs_eq : s = B * (s / B) + (B - 1) := by rw [← hsmod, Nat.div_add_mod]
      have ht_eq : t = B * (t / B) + t % B := (Nat.div_add_mod t B).symm
      have hts_lt : t < B * (s / B + 1) + (B - 1) := by
        calc
          t < s + B := hts
          _ = B * (s / B + 1) + (B - 1) := by nth_rw 1 [hs_eq]; ring
      have hs_lt : B * (s / B) + (B - 1) < B * (t / B) + t % B := by
        rw [← hs_eq, ← ht_eq]; exact hst
      have ht_div_ge : s / B + 1 ≤ t / B := by
        by_contra! hle
        have h1 : B * (t / B) ≤ B * (s / B) := Nat.mul_le_mul_left B (by omega)
        have ht_lt_B : t % B < B := Nat.mod_lt t (by omega)
        omega
      have ht_div_le : t / B ≤ s / B + 1 := by
        by_contra! hgt
        have h1 : B * (s / B + 2) ≤ B * (t / B) := Nat.mul_le_mul_left B (by omega)
        have h2 : B * (s / B + 1) + (B - 1) < B * (s / B + 2) := by
          rw [mul_add, mul_add]
          omega
        omega
      have hdiv_eq : t / B = s / B + 1 := le_antisymm ht_div_le ht_div_ge
      rw [ht_eq, hdiv_eq] at hts_lt
      omega
    by_contra hfalse
    have htf : derivWord (2 ^ k) t = false := Bool.eq_false_iff.mpr hfalse
    exact htmod (mod_eq_of_derivWord_two_pow_eq_false htf)
  cases hq1 : derivWord (2 ^ k) (i / B + 1)
  · right
    have hnot00 : derivWord (2 ^ k) (i / B + 2) = true := by
      by_contra hfalse
      exact false_of_derivWord_eq_false_succ Nat.one_le_two_pow hq1 (Bool.eq_false_iff.mpr hfalse)
    have hiB_true : derivWord (2 ^ k) (i + B) = true := by
      by_contra hfalse
      have hq1_true := ((derivWord_two_pow_eq_false_iff k (i + B)).mp
        (Bool.eq_false_iff.mpr hfalse)).2
      change derivWord (2 ^ k) ((i + B) / B) = true at hq1_true
      rw [hdiv_1, hq1] at hq1_true
      exact absurd hq1_true (by decide)
    have hi2B_false : derivWord (2 ^ k) (i + 2 * B) = false :=
      (derivWord_two_pow_eq_false_iff k (i + 2 * B)).mpr ⟨hmod_2, by
        change derivWord (2 ^ k) ((i + 2 * B) / B) = true
        rw [hdiv_2]
        exact hnot00⟩
    refine ⟨hiB_true, hi2B_false, fun t hlt1 hlt2 ↦ ?_⟩
    rcases lt_trichotomy t (i + B) with h1 | rfl | h3
    · exact h_between i t himod hlt1 h1
    · exact hiB_true
    · exact h_between (i + B) t hmod_1 h3 (by omega)
  · left
    have hiB_false : derivWord (2 ^ k) (i + B) = false :=
      (derivWord_two_pow_eq_false_iff k (i + B)).mpr ⟨hmod_1, by
        change derivWord (2 ^ k) ((i + B) / B) = true
        rw [hdiv_1]
        exact hq1⟩
    exact ⟨hiB_false, fun t hlt1 hlt2 ↦ h_between i t himod hlt1 hlt2⟩

/-- Any two consecutive zeros `i < j` of `derivWord (2 ^ k)` are separated by `blockLen (2 ^ k)`
or `2 * blockLen (2 ^ k)`. -/
theorem derivWord_two_pow_next_false_gap {k i j : ℕ} (hij : i < j)
    (hi : derivWord (2 ^ k) i = false) (hj : derivWord (2 ^ k) j = false)
    (hmid : ∀ t, i < t → t < j → derivWord (2 ^ k) t = true) :
    j = i + blockLen (2 ^ k) ∨ j = i + 2 * blockLen (2 ^ k) := by
  let B := blockLen (2 ^ k)
  have hB : 2 ≤ B := two_le_blockLen (2 ^ k)
  have himod : i % B = B - 1 := mod_eq_of_derivWord_two_pow_eq_false hi
  have hjmod : j % B = B - 1 := mod_eq_of_derivWord_two_pow_eq_false hj
  have hi_eq : i = B * (i / B) + (B - 1) := by rw [← himod, Nat.div_add_mod]
  have hj_eq : j = B * (j / B) + (B - 1) := by rw [← hjmod, Nat.div_add_mod]
  have hij_ge : i + B ≤ j := by
    have hdiv_lt : i / B < j / B := by
      by_contra! hle
      have h1 : B * (j / B) ≤ B * (i / B) := Nat.mul_le_mul_left B hle
      omega
    have h1 : B * (i / B + 1) ≤ B * (j / B) := Nat.mul_le_mul_left B hdiv_lt
    calc
      i + B = B * (i / B + 1) + (B - 1) := by nth_rw 1 [hi_eq]; ring
      _ ≤ B * (j / B) + (B - 1) := by omega
      _ = j := hj_eq.symm
  rcases derivWord_two_pow_consecutive_zeros hi with ⟨h1, _⟩ | ⟨hiB_true, h2, _⟩
  · left
    by_contra hne
    have hgt : i + B < j := lt_of_le_of_ne hij_ge (Ne.symm hne)
    have htrue := hmid (i + B) (by omega) hgt
    rw [h1] at htrue
    exact absurd htrue (by decide)
  · right
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hij_eq : j = i + B := by
        have hdiv_ge : i / B + 1 ≤ j / B := by
          by_contra! hle
          have h1 : B * (j / B) ≤ B * (i / B) := Nat.mul_le_mul_left B (by omega)
          omega
        have hdiv_le : j / B ≤ i / B + 1 := by
          by_contra! hgt2
          have h1 : B * (i / B + 2) ≤ B * (j / B) := Nat.mul_le_mul_left B hgt2
          have h2' : i + 2 * B = B * (i / B + 2) + (B - 1) := by nth_rw 1 [hi_eq]; ring
          omega
        have hdiv_eq : j / B = i / B + 1 := le_antisymm hdiv_le hdiv_ge
        calc
          j = B * (i / B + 1) + (B - 1) := by rw [hj_eq, hdiv_eq]
          _ = (B * (i / B) + (B - 1)) + B := by ring
          _ = i + B := by rw [← hi_eq]
      rw [hij_eq] at hj
      rw [hj] at hiB_true
      exact absurd hiB_true (by decide)
    · have htrue := hmid (i + 2 * B) (by omega) hgt
      rw [h2] at htrue
      exact absurd htrue (by decide)

/-- Every window `[i, i + 2 * blockLen (2 ^ k))` of length `2 * blockLen (2 ^ k)` contains a zero
of `derivWord (2 ^ k)`. -/
theorem exists_false_derivWord_two_pow_in_window (k i : ℕ) :
    ∃ j, i ≤ j ∧ j < i + 2 * blockLen (2 ^ k) ∧ derivWord (2 ^ k) j = false := by
  let B := blockLen (2 ^ k)
  have hB : 2 ≤ B := two_le_blockLen (2 ^ k)
  have hi_eq : B * (i / B) + i % B = i := Nat.div_add_mod i B
  have himod_lt : i % B < B := Nat.mod_lt i (by omega)
  let r₁ := B * (i / B) + (B - 1)
  by_cases hq : derivWord (2 ^ k) (i / B) = true
  · refine ⟨r₁, by omega, by omega, ?_⟩
    dsimp [r₁, B]
    rw [mul_comm (blockLen (2 ^ k)), derivWord_block_end Nat.one_le_two_pow, etaBit_two_pow, hq]
    rfl
  · have hq0 : derivWord (2 ^ k) (i / B) = false := Bool.eq_false_iff.mpr hq
    have hq1 : derivWord (2 ^ k) (i / B + 1) = true := by
      by_contra hfalse
      exact false_of_derivWord_eq_false_succ Nat.one_le_two_pow hq0 (Bool.eq_false_iff.mpr hfalse)
    let r₂ := B * (i / B + 1) + (B - 1)
    have hr₂_eq : r₂ = B * (i / B) + 2 * B - 1 := by dsimp [r₂]; rw [mul_add, mul_one]; omega
    refine ⟨r₂, by omega, by omega, ?_⟩
    dsimp [r₂, B]
    rw [mul_comm (blockLen (2 ^ k)), derivWord_block_end Nat.one_le_two_pow, etaBit_two_pow, hq1]
    rfl

/-- Every position `i` is followed by a zero of `derivWord (2 ^ k)` within distance
`2 * blockLen (2 ^ k)`. -/
theorem exists_false_derivWord_two_pow_after (k i : ℕ) :
    ∃ j, i < j ∧ j ≤ i + 2 * blockLen (2 ^ k) ∧ derivWord (2 ^ k) j = false := by
  obtain ⟨j, hj1, hj2, hval⟩ := exists_false_derivWord_two_pow_in_window k (i + 1)
  exact ⟨j, by omega, by omega, hval⟩

private lemma exists_two_consecutive_true_derivWord_two_pow (k : ℕ) :
    ∃ q, derivWord (2 ^ k) q = true ∧ derivWord (2 ^ k) (q + 1) = true := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨2, derivWord_two_mul le_rfl 1, ?_⟩
    have h1 : derivWord 1 1 = false := by
      simpa [blockLen_one] using derivWord_two_pow_blockLen_sub_one 0
    have h3 : derivWord 1 3 = xor (etaBit 1) (derivWord 1 1) := by
      simpa [blockLen_one] using derivWord_block_end le_rfl 1
    have heta1 : etaBit 1 = true := etaBit_two_pow 0
    change derivWord 1 3 = true
    rw [h3, heta1, h1]
    rfl
  · refine ⟨0, derivWord_two_mul Nat.one_le_two_pow 0, ?_⟩
    have hB : 4 ≤ blockLen (2 ^ k) := by
      rw [blockLen_two_pow]
      have h2k : 2 ≤ 2 ^ k := Nat.le_self_pow hk 2
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right Nat.zero_lt_two h2k
    have h1 : (0 + 1 : ℕ) = 0 * blockLen (2 ^ k) + 1 := by simp
    rw [h1, derivWord_block_internal Nat.one_le_two_pow (by omega),
      thetaPattern_two_pow k (by omega)]

/-- Both consecutive-zero gaps occur for `derivWord (2 ^ k)`: there exist consecutive zeros at
distance `blockLen (2 ^ k)`. -/
theorem exists_derivWord_two_pow_gap_blockLen (k : ℕ) :
    ∃ i, derivWord (2 ^ k) i = false ∧
      derivWord (2 ^ k) (i + blockLen (2 ^ k)) = false ∧
      ∀ t, i < t → t < i + blockLen (2 ^ k) → derivWord (2 ^ k) t = true := by
  obtain ⟨q, hq0, hq1⟩ := exists_two_consecutive_true_derivWord_two_pow k
  let B := blockLen (2 ^ k)
  have hB : 2 ≤ B := two_le_blockLen (2 ^ k)
  let i := q * B + (B - 1)
  have hi : derivWord (2 ^ k) i = false := by
    dsimp [i, B]; rw [derivWord_block_end Nat.one_le_two_pow, etaBit_two_pow, hq0]; rfl
  rcases derivWord_two_pow_consecutive_zeros hi with ⟨h1, hmid⟩ | ⟨h1, _, _⟩
  · exact ⟨i, hi, h1, hmid⟩
  · exfalso
    have hiB_false : derivWord (2 ^ k) (i + B) = false := by
      rw [show i + B = (q + 1) * B + (B - 1) by dsimp [i]; ring]
      dsimp [B]; rw [derivWord_block_end Nat.one_le_two_pow, etaBit_two_pow, hq1]; rfl
    rw [hiB_false] at h1
    exact absurd h1 (by decide)

/-- Both consecutive-zero gaps occur for `derivWord (2 ^ k)`: there exist consecutive zeros at
distance `2 * blockLen (2 ^ k)`. -/
theorem exists_derivWord_two_pow_gap_two_mul_blockLen (k : ℕ) :
    ∃ i, derivWord (2 ^ k) i = false ∧
      derivWord (2 ^ k) (i + 2 * blockLen (2 ^ k)) = false ∧
      ∀ t, i < t → t < i + 2 * blockLen (2 ^ k) → derivWord (2 ^ k) t = true := by
  let B := blockLen (2 ^ k)
  have hB : 2 ≤ B := two_le_blockLen (2 ^ k)
  have hq0 : derivWord (2 ^ k) (B - 2) = true := by
    have hBeven : 2 ∣ B := by
      dsimp [B]; rw [blockLen_two_pow]
      exact dvd_pow_self 2 (Nat.ne_of_gt (Nat.two_pow_pos k))
    obtain ⟨m, hm⟩ := hBeven
    rw [show B - 2 = 2 * (m - 1) by omega]
    exact derivWord_two_mul Nat.one_le_two_pow (m - 1)
  have hq1 : derivWord (2 ^ k) (B - 1) = false := derivWord_two_pow_blockLen_sub_one k
  let i := (B - 2) * B + (B - 1)
  have hi : derivWord (2 ^ k) i = false := by
    dsimp [i, B]; rw [derivWord_block_end Nat.one_le_two_pow, etaBit_two_pow, hq0]; rfl
  rcases derivWord_two_pow_consecutive_zeros hi with ⟨h1, _⟩ | ⟨_, h2, hmid⟩
  · exfalso
    have hiB_eq : i + B = (B - 1) * B + (B - 1) := by
      dsimp [i]
      rw [show B - 1 = B - 2 + 1 by omega, add_one_mul]
      ring
    rw [hiB_eq] at h1
    dsimp [B] at h1
    rw [derivWord_block_end Nat.one_le_two_pow, etaBit_two_pow, hq1] at h1
    exact absurd h1 (by decide)
  · exact ⟨i, hi, h2, hmid⟩

/-- **Primary synchronization**: for every `k : ℕ`, `derivWord (2 ^ k)` synchronizes at delay
`2 * blockLen (2 ^ k) - 1`. -/
theorem synchronizesAt_two_pow (k : ℕ) :
    SynchronizesAt (2 ^ k) (2 * blockLen (2 ^ k) - 1) := by
  rw [synchronizesAt_iff_exact]
  let B := blockLen (2 ^ k)
  have hB : 2 ≤ B := two_le_blockLen (2 ^ k)
  intro i j hij
  by_cases hzero : ∃ t < 2 * B - 1, derivWord (2 ^ k) (i + t) = false
  · obtain ⟨t, ht, hit⟩ := hzero
    have hjt : derivWord (2 ^ k) (j + t) = false :=
      (derivWord_add_eq_of_infSlice_eq hij ht).symm.trans hit
    have hi_mod : (i + t) % B = B - 1 := mod_eq_of_derivWord_two_pow_eq_false hit
    have hj_mod : (j + t) % B = B - 1 := mod_eq_of_derivWord_two_pow_eq_false hjt
    exact mod_eq_of_add_mod_eq (by omega) (hi_mod.trans hj_mod.symm)
  · push Not at hzero
    have hmod_zero_of_no_false : ∀ a : ℕ,
        (∀ t < 2 * B - 1, derivWord (2 ^ k) (a + t) = true) → a % B = 0 := by
      intro a ha
      by_contra hne
      have ha_pos : 1 ≤ a % B := Nat.pos_of_ne_zero hne
      have ha_eq : B * (a / B) + a % B = a := Nat.div_add_mod a B
      have ha_mod_lt : a % B < B := Nat.mod_lt a (by omega)
      let r₁ := (a / B) * B + (B - 1)
      let r₂ := (a / B + 1) * B + (B - 1)
      have hr₁_ge : a ≤ r₁ := by dsimp [r₁]; rw [mul_comm]; omega
      have hr₁_lt : r₁ - a < 2 * B - 1 := by dsimp [r₁]; rw [mul_comm]; omega
      have hr₂_ge : a ≤ r₂ := by dsimp [r₂]; rw [mul_comm, mul_add, mul_one]; omega
      have hr₂_lt : r₂ - a < 2 * B - 1 := by dsimp [r₂]; rw [mul_comm, mul_add, mul_one]; omega
      have hr₁_true : derivWord (2 ^ k) r₁ = true := by
        simpa [Nat.add_sub_cancel' hr₁_ge] using ha (r₁ - a) hr₁_lt
      have hr₂_true : derivWord (2 ^ k) r₂ = true := by
        simpa [Nat.add_sub_cancel' hr₂_ge] using ha (r₂ - a) hr₂_lt
      have hq0 : derivWord (2 ^ k) (a / B) = false := by
        dsimp [r₁, B] at hr₁_true
        rw [derivWord_block_end Nat.one_le_two_pow, etaBit_two_pow] at hr₁_true
        cases h : derivWord (2 ^ k) (a / B)
        · rfl
        · rw [h] at hr₁_true; exact absurd hr₁_true (by decide)
      have hq1 : derivWord (2 ^ k) (a / B + 1) = false := by
        dsimp [r₂, B] at hr₂_true
        rw [derivWord_block_end Nat.one_le_two_pow, etaBit_two_pow] at hr₂_true
        cases h : derivWord (2 ^ k) (a / B + 1)
        · rfl
        · rw [h] at hr₂_true; exact absurd hr₂_true (by decide)
      exact false_of_derivWord_eq_false_succ Nat.one_le_two_pow hq0 hq1
    have hi_true : ∀ t < 2 * B - 1, derivWord (2 ^ k) (i + t) = true :=
      fun t ht ↦ Bool.eq_true_of_not_eq_false (hzero t ht)
    have hj_true : ∀ t < 2 * B - 1, derivWord (2 ^ k) (j + t) = true := fun t ht ↦
      (derivWord_add_eq_of_infSlice_eq hij ht).symm.trans (hi_true t ht)
    rw [hmod_zero_of_no_false i hi_true, hmod_zero_of_no_false j hj_true]

/-! ### Internal pattern periodicity and punctured translations -/

/-- Largest active bit position
`\ell_m = \max\{0 \le s < \mathrm{blockExp}(m) \mid s \,\&\, (m - 1) = 0\}`. -/
def maxActiveBlockBit (m : ℕ) : ℕ :=
  (activeBlockBits m).sup id

/-- Definitional equation for `maxActiveBlockBit`. -/
theorem maxActiveBlockBit_def (m : ℕ) :
    maxActiveBlockBit m = (activeBlockBits m).sup id := rfl

/-- Period `P_m = 2^{\ell_m}` of the internal block pattern `thetaWord m`. -/
def thetaPeriod (m : ℕ) : ℕ :=
  2 ^ maxActiveBlockBit m

/-- Definitional equation for `thetaPeriod`. -/
theorem thetaPeriod_def (m : ℕ) :
    thetaPeriod m = 2 ^ maxActiveBlockBit m := rfl

/-- `maxActiveBlockBit m` belongs to `activeBlockBits m`. -/
theorem maxActiveBlockBit_mem (m : ℕ) : maxActiveBlockBit m ∈ activeBlockBits m := by
  have hne : (activeBlockBits m).Nonempty := ⟨0, zero_mem_activeBlockBits m⟩
  obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_sup (activeBlockBits m) hne id
  rw [maxActiveBlockBit_def, heq]
  exact ha

/-- Every active bit position in `activeBlockBits m` is bounded above by `maxActiveBlockBit m`. -/
theorem le_maxActiveBlockBit_of_mem {m s : ℕ} (hs : s ∈ activeBlockBits m) :
    s ≤ maxActiveBlockBit m :=
  Finset.le_sup (f := id) hs

/-- `maxActiveBlockBit m` is strictly less than `blockExp m`. -/
theorem maxActiveBlockBit_lt_blockExp (m : ℕ) : maxActiveBlockBit m < blockExp m :=
  (Finset.mem_filter.mp (maxActiveBlockBit_mem m)).1 |> Finset.mem_range.mp

/-- `thetaPeriod m` is strictly positive. -/
theorem thetaPeriod_pos (m : ℕ) : 0 < thetaPeriod m :=
  Nat.two_pow_pos (maxActiveBlockBit m)

/-- `thetaPeriod m` divides `blockLen m`. -/
theorem thetaPeriod_dvd_blockLen (m : ℕ) : thetaPeriod m ∣ blockLen m :=
  Nat.pow_dvd_pow 2 (maxActiveBlockBit_lt_blockExp m).le

/-- `thetaPeriod m` is strictly smaller than `blockLen m`. -/
theorem thetaPeriod_lt_blockLen (m : ℕ) : thetaPeriod m < blockLen m :=
  Nat.pow_lt_pow_right Nat.one_lt_two (maxActiveBlockBit_lt_blockExp m)

/-- `2 * thetaPeriod m ≤ blockLen m`. -/
theorem two_mul_thetaPeriod_le_blockLen (m : ℕ) : 2 * thetaPeriod m ≤ blockLen m := by
  rw [thetaPeriod_def, blockLen_def, ← pow_succ']
  exact Nat.pow_le_pow_right Nat.zero_lt_two (maxActiveBlockBit_lt_blockExp m)

/-- `gammaFn m` equals `gammaFn m (maxActiveBlockBit m)` throughout
`[maxActiveBlockBit m, blockExp m - 1]`. -/
theorem gammaFn_eq_maxActiveBlockBit {m t : ℕ} (ht1 : maxActiveBlockBit m ≤ t)
    (ht2 : t ≤ blockExp m - 1) : gammaFn m t = gammaFn m (maxActiveBlockBit m) := by
  have hfilt :
      ((Finset.range (t + 1)).filter fun s ↦ s &&& (m - 1) = 0) =
        (Finset.range (maxActiveBlockBit m + 1)).filter fun s ↦ s &&& (m - 1) = 0 := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hs, hland⟩
      refine ⟨?_, hland⟩
      have hs_exp : s < blockExp m := by
        have := one_le_blockExp m
        omega
      have hs_mem : s ∈ activeBlockBits m :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_exp, hland⟩
      exact Nat.lt_succ_of_le (le_maxActiveBlockBit_of_mem hs_mem)
    · rintro ⟨hs, hland⟩
      exact ⟨by omega, hland⟩
  rw [gammaFn_def, gammaFn_def, hfilt]

/-- `gammaFn m` is constant on `[maxActiveBlockBit m, blockExp m - 1]`. -/
theorem gammaFn_eq_of_mem_Icc_maxActiveBlockBit {m t₁ t₂ : ℕ}
    (ht₁ : t₁ ∈ Set.Icc (maxActiveBlockBit m) (blockExp m - 1))
    (ht₂ : t₂ ∈ Set.Icc (maxActiveBlockBit m) (blockExp m - 1)) :
    gammaFn m t₁ = gammaFn m t₂ :=
  (gammaFn_eq_maxActiveBlockBit ht₁.1 ht₁.2).trans
    (gammaFn_eq_maxActiveBlockBit ht₂.1 ht₂.2).symm

/-- `thetaWord m` is periodic with period `thetaPeriod m = 2 ^ maxActiveBlockBit m`. -/
theorem hasPeriod_thetaWord {m : ℕ} (hm : 1 ≤ m) :
    List.HasBoundedPeriod (thetaWord m) (thetaPeriod m) := by
  have hP_pos : 1 ≤ thetaPeriod m := thetaPeriod_pos m
  have h2P : 2 * thetaPeriod m ≤ blockLen m := two_mul_thetaPeriod_le_blockLen m
  have hP_len : thetaPeriod m ≤ (thetaWord m).length := by
    rw [length_thetaWord]
    omega
  refine List.hasBoundedPeriod_iff_getElem.mpr ⟨hP_pos, hP_len, fun r hr ↦ ?_⟩
  rw [length_thetaWord] at hr
  have hrP : r + thetaPeriod m < (thetaWord m).length := by
    rw [length_thetaWord]
    exact hr
  have hr_lt : r < (thetaWord m).length := lt_of_le_of_lt (Nat.le_add_right r _) hrP
  rw [getElem_thetaWord _ _ hr_lt, getElem_thetaWord _ _ hrP, thetaPattern_def, thetaPattern_def]
  have hu_lt : r + 1 < blockLen m := by omega
  have huP_lt : r + thetaPeriod m + 1 < blockLen m := by omega
  have hvu_lt : padicValNat 2 (r + 1) < blockExp m :=
    padicValNat_lt_of_lt_two_pow (Nat.succ_pos r) hu_lt
  have hvuP_lt : padicValNat 2 (r + thetaPeriod m + 1) < blockExp m :=
    padicValNat_lt_of_lt_two_pow (by omega) huP_lt
  by_cases hv : padicValNat 2 (r + 1) < maxActiveBlockBit m
  · have hv_eq : padicValNat 2 (r + thetaPeriod m + 1) = padicValNat 2 (r + 1) := by
      rw [show r + thetaPeriod m + 1 = (r + 1) + thetaPeriod m by omega]
      rw [Nat.padicValNat_def]
      have hdvd_u : 2 ^ padicValNat 2 (r + 1) ∣ r + 1 := by
        rw [Nat.padicValNat_def]
        exact pow_multiplicity_dvd 2 (r + 1)
      have hndvd_u : ¬ 2 ^ (padicValNat 2 (r + 1) + 1) ∣ r + 1 := by
        rw [Nat.padicValNat_def]
        exact pow_succ_multiplicity_not_dvd (p := 2) (Nat.succ_ne_zero r)
      have hdvd1_P : 2 ^ (padicValNat 2 (r + 1) + 1) ∣ thetaPeriod m :=
        Nat.pow_dvd_pow 2 hv
      have hdvd_P : 2 ^ padicValNat 2 (r + 1) ∣ thetaPeriod m :=
        Nat.pow_dvd_pow 2 hv.le
      exact multiplicity_eq_of_dvd_of_not_dvd (dvd_add hdvd_u hdvd_P) fun h ↦
        hndvd_u ((Nat.dvd_add_left hdvd1_P).mp h)
    rw [hv_eq]
  · have hle_u : maxActiveBlockBit m ≤ padicValNat 2 (r + 1) := Nat.le_of_not_lt hv
    have hdvd_u : thetaPeriod m ∣ r + 1 := by
      rw [thetaPeriod_def]
      refine (Nat.pow_dvd_pow 2 hle_u).trans ?_
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd 2 (r + 1)
    have hdvd_uP : thetaPeriod m ∣ r + thetaPeriod m + 1 := by
      rw [show r + thetaPeriod m + 1 = (r + 1) + thetaPeriod m by omega]
      exact dvd_add hdvd_u (dvd_refl _)
    have hle_uP : maxActiveBlockBit m ≤ padicValNat 2 (r + thetaPeriod m + 1) := by
      rw [thetaPeriod_def] at hdvd_uP
      exact le_padicValNat_of_two_pow_dvd (by omega) hdvd_uP
    have hexp : 1 ≤ blockExp m := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _)
      (lt_blockExp_of_pos hm))
    exact (gammaFn_eq_maxActiveBlockBit hle_u (by omega)).trans
      (gammaFn_eq_maxActiveBlockBit hle_uP (by omega)).symm

/-- Whenever `0 < maxActiveBlockBit m`, `thetaPeriod m` is the minimal period of `thetaWord m`. -/
theorem minimalPeriod_thetaWord {m : ℕ} (hm : 1 ≤ m) (hℓ : 0 < maxActiveBlockBit m) :
    List.minimalPeriod (thetaWord m) = thetaPeriod m := by
  have hwP : List.HasBoundedPeriod (thetaWord m) (thetaPeriod m) := hasPeriod_thetaWord hm
  have h2P : 2 * thetaPeriod m ≤ blockLen m := two_mul_thetaPeriod_le_blockLen m
  have hP2 : 2 ≤ thetaPeriod m := by
    rw [thetaPeriod_def]
    exact Nat.le_self_pow hℓ.ne' 2
  have hw_len : (thetaWord m).length = blockLen m - 1 := length_thetaWord m
  have hw_ne : thetaWord m ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [hw_len] at hlen
    simp only [List.length_nil] at hlen
    omega
  have hg₀_pos : 0 < List.minimalPeriod (thetaWord m) := List.minimalPeriod_pos hw_ne
  have hg₀_le : List.minimalPeriod (thetaWord m) ≤ thetaPeriod m := List.minimalPeriod_le hwP
  have hfw_len :
      List.minimalPeriod (thetaWord m) + thetaPeriod m -
        Nat.gcd (List.minimalPeriod (thetaWord m)) (thetaPeriod m) ≤ (thetaWord m).length := by
    have hgcd_pos : 1 ≤ Nat.gcd (List.minimalPeriod (thetaWord m)) (thetaPeriod m) :=
      Nat.gcd_pos_of_pos_left (thetaPeriod m) hg₀_pos
    rw [hw_len]
    omega
  have hg₀_dvd : List.minimalPeriod (thetaWord m) ∣ thetaPeriod m :=
    List.minimalPeriod_dvd hwP hfw_len
  refine le_antisymm hg₀_le ?_
  by_contra! hg₀_lt
  have hg₀_dvd' : List.minimalPeriod (thetaWord m) ∣ 2 ^ maxActiveBlockBit m := by
    rw [← thetaPeriod_def]
    exact hg₀_dvd
  obtain ⟨i, hi_le, hi_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hg₀_dvd'
  have hi_lt : i < maxActiveBlockBit m := by
    by_contra! hge
    have heq : i = maxActiveBlockBit m := le_antisymm hi_le hge
    subst heq
    rw [← thetaPeriod_def] at hi_eq
    omega
  have hg₀_dvd_half : List.minimalPeriod (thetaWord m) ∣ 2 ^ (maxActiveBlockBit m - 1) := by
    rw [hi_eq]
    exact Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨k, hk⟩ := hg₀_dvd_half
  have hk_pos : 1 ≤ k := by
    by_contra! hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, mul_zero] at hk
    exact absurd hk (Nat.ne_of_gt (Nat.two_pow_pos (maxActiveBlockBit m - 1)))
  have hhalf_per : List.HasBoundedPeriod (thetaWord m) (2 ^ (maxActiveBlockBit m - 1)) := by
    have hmin_per : List.HasBoundedPeriod (thetaWord m) (List.minimalPeriod (thetaWord m)) :=
      List.hasBoundedPeriod_minimalPeriod ⟨thetaPeriod m, hwP⟩
    have hle_half : 2 ^ (maxActiveBlockBit m - 1) ≤ (thetaWord m).length := by
      have h1 : 2 ^ (maxActiveBlockBit m - 1) ≤ thetaPeriod m := by
        rw [thetaPeriod_def]
        exact Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le _ 1)
      exact h1.trans hwP.le_length
    rw [hk, mul_comm] at hle_half ⊢
    exact hmin_per.of_dvd hk_pos hle_half
  let idx := 2 ^ (maxActiveBlockBit m - 1) - 1
  have hpow_half_pos : 1 ≤ 2 ^ (maxActiveBlockBit m - 1) := Nat.one_le_two_pow
  have hpow_add : idx + 2 ^ (maxActiveBlockBit m - 1) = thetaPeriod m - 1 := by
    have hpow2 : 2 * 2 ^ (maxActiveBlockBit m - 1) = thetaPeriod m := by
      rw [← pow_succ', Nat.sub_add_cancel hℓ, thetaPeriod_def]
    dsimp [idx]
    omega
  have hidx_len : idx + 2 ^ (maxActiveBlockBit m - 1) < (thetaWord m).length := by
    rw [hpow_add, hw_len]
    omega
  have hper_eq := hhalf_per.getElem_eq_add hidx_len
  have hidx_lt : idx < (thetaWord m).length := lt_of_le_of_lt (Nat.le_add_right _ _) hidx_len
  have hP_sub_lt : thetaPeriod m - 1 < (thetaWord m).length := by
    rw [← hpow_add]
    exact hidx_len
  have hper_eq' :
      (thetaWord m)[idx]'hidx_lt = (thetaWord m)[thetaPeriod m - 1]'hP_sub_lt := by
    refine hper_eq.trans ?_
    congr 1
  rw [getElem_thetaWord _ _ hidx_lt, getElem_thetaWord _ _ hP_sub_lt] at hper_eq'
  have h1 : thetaPattern m idx = gammaFn m (maxActiveBlockBit m - 1) := by
    rw [thetaPattern_def, show idx + 1 = 2 ^ (maxActiveBlockBit m - 1) by omega,
      padicValNat_two_pow_self]
  have h2 : thetaPattern m (thetaPeriod m - 1) = gammaFn m (maxActiveBlockBit m) := by
    have hP1 : 1 ≤ thetaPeriod m := thetaPeriod_pos m
    rw [thetaPattern_def, show thetaPeriod m - 1 + 1 = 2 ^ maxActiveBlockBit m by
        rw [Nat.sub_add_cancel hP1, thetaPeriod_def],
      padicValNat_two_pow_self]
  rw [h1, h2] at hper_eq'
  have hsucc : gammaFn m (maxActiveBlockBit m) =
      xor (gammaFn m (maxActiveBlockBit m - 1)) (decide (maxActiveBlockBit m &&& (m - 1) = 0)) := by
    simpa [Nat.sub_add_cancel hℓ] using gammaFn_succ m (maxActiveBlockBit m - 1)
  have hland : maxActiveBlockBit m &&& (m - 1) = 0 :=
    (Finset.mem_filter.mp (maxActiveBlockBit_mem m)).2
  rw [hsucc, hland] at hper_eq'
  cases hg : gammaFn m (maxActiveBlockBit m - 1) <;> simp [hg] at hper_eq'

/-- For `m ≥ 1` not a power of two, `etaBit m = false`. -/
theorem etaBit_eq_false_of_not_two_pow {m : ℕ} (hm : 1 ≤ m) (hpow : ∀ k, m ≠ 2 ^ k) :
    etaBit m = false := by
  let k := clog2 m
  have hm_lt : m - 1 < 2 ^ k := lt_blockExp_of_pos hm
  have hm_ne : m - 1 ≠ 2 ^ k - 1 := by
    intro heq
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    exact hpow k (by omega)
  have hex : ∃ j < k, (m - 1).testBit j = false := by
    by_contra! hall
    apply hm_ne
    refine Nat.eq_of_testBit_eq fun j ↦ ?_
    by_cases hj : j < k
    · have ht := hall j hj
      have hsub : (2 ^ k - 1).testBit j = true := by
        rw [Nat.testBit_two_pow_sub_one]
        simp [hj]
      rw [hsub]
      exact Bool.eq_true_of_not_eq_false ht
    · have hge : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      have h1 : (m - 1).testBit j = false := Nat.testBit_eq_false_of_lt (hm_lt.trans_le hge)
      have h2 : (2 ^ k - 1).testBit j = false := Nat.testBit_eq_false_of_lt (by omega)
      rw [h1, h2]
  obtain ⟨j, hj, hbit_false⟩ := hex
  let S := activeBlockBits m
  let S₀ := S.filter fun p ↦ p.testBit j = false
  let S₁ := S.filter fun p ↦ p.testBit j = true
  have hxor_land : ∀ p, (p ^^^ 2 ^ j) &&& (m - 1) = p &&& (m - 1) := by
    intro p
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor]
    by_cases hij : i = j
    · subst hij
      simp [hbit_false]
    · simp [Nat.testBit_two_pow_of_ne (Ne.symm hij)]
  have hcard_bij : S₀.card = S₁.card := by
    refine Finset.card_bij (fun p _ ↦ p ^^^ 2 ^ j) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨?_, ?_⟩
      · dsimp [S]
        rw [activeBlockBits_def, Finset.mem_filter, Finset.mem_range, blockExp_def]
        have hp' := hp.1
        dsimp [S] at hp'
        rw [activeBlockBits_def, Finset.mem_filter, Finset.mem_range, blockExp_def] at hp'
        exact ⟨xor_lt_two_pow_of_lt hp'.1 hj, by rw [hxor_land p]; exact hp'.2⟩
      · simp [Nat.testBit_xor, hp.2]
    · intro p₁ _ p₂ _ heq
      have h1 := congrArg (· ^^^ 2 ^ j) heq
      simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h1
    · intro q hq
      rw [Finset.mem_filter] at hq
      refine ⟨q ^^^ 2 ^ j, ?_, by simp [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · dsimp [S]
        rw [activeBlockBits_def, Finset.mem_filter, Finset.mem_range, blockExp_def]
        have hq' := hq.1
        dsimp [S] at hq'
        rw [activeBlockBits_def, Finset.mem_filter, Finset.mem_range, blockExp_def] at hq'
        exact ⟨xor_lt_two_pow_of_lt hq'.1 hj, by rw [hxor_land q]; exact hq'.2⟩
      · simp [Nat.testBit_xor, hq.2]
  have hpart : S.card = S₀.card + S₁.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun p ↦ p.testBit j = false)
    have heq : S.filter (fun p ↦ ¬ (p.testBit j = false)) = S₁ := by
      ext p
      simp [S₁]
    rw [heq] at h
    exact h.symm
  have heven : S.card = 2 * S₀.card := by omega
  rw [etaBit_def]
  change decide (S.card % 2 = 1) = false
  rw [heven]
  simp

/-- For `m ≥ 1` not a power of two, `(derivMorphism m).wordBlock c = thetaWord m ++ [c]`. -/
theorem derivMorphism_wordBlock_of_not_two_pow {m : ℕ} (hm : 1 ≤ m) (hpow : ∀ k, m ≠ 2 ^ k)
    (c : Bool) : (derivMorphism m).wordBlock c = thetaWord m ++ [c] := by
  rw [derivMorphism_wordBlock_eq, etaBit_eq_false_of_not_two_pow hm hpow, Bool.false_xor]

/-- For `m ≥ 1` not a power of two, `derivWord m` is the fixed point of `derivMorphism m` starting
at `true`. -/
theorem fixedPoint_derivMorphism_of_not_two_pow {m : ℕ} (hm : 1 ≤ m) (hpow : ∀ k, m ≠ 2 ^ k) :
    (derivMorphism m).fixedPoint true = derivWord m := by
  symm
  refine ((isProlongable_derivMorphism_true m).eq_fixedPoint_iff (two_le_blockLen m)).mpr
    ⟨by simpa using derivWord_two_mul hm 0, fun n d ↦ ?_⟩
  have hB : 2 ≤ blockLen m := two_le_blockLen m
  rw [mul_comm (blockLen m) n, derivMorphism_block]
  by_cases hd : d.val < blockLen m - 1
  · rw [ite_eq_left hd]
    exact derivWord_block_internal hm (by omega)
  · have hdeq : d.val = blockLen m - 1 := by
      have hdlt := d.isLt
      omega
    have heta : etaBit m = false := etaBit_eq_false_of_not_two_pow hm hpow
    rw [ite_eq_right hd, hdeq, heta, Bool.false_xor]
    simpa [heta] using derivWord_block_end hm n

private lemma const_add_mul_of_period {B P : ℕ} (f : ℕ → Bool)
    (hf : ∀ x, x + P ≤ B - 2 → f x = f (x + P)) :
    ∀ k x, x + k * P ≤ B - 2 → f x = f (x + k * P) := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have hkP : k * P ≤ (k + 1) * P := Nat.mul_le_mul_right P (Nat.le_succ k)
    have hx2 : (x + k * P) + P ≤ B - 2 := by rw [add_assoc, ← Nat.succ_mul]; exact hx
    have hstep := (ih x (by omega)).trans (hf (x + k * P) hx2)
    rwa [add_assoc, ← Nat.succ_mul] at hstep

private lemma exists_mul_mod_eq_of_coprime {q δ' : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime δ' q)
    {k : ℕ} (hk : k < q) : ∃ m < q, (m * δ') % q = k := by
  let φ : Fin q → Fin q := fun m ↦ ⟨(m.val * δ') % q, Nat.mod_lt _ (by omega)⟩
  have hinj : Function.Injective φ := by
    intro m₁ m₂ hm
    have hmod : (m₁.val * δ') % q = (m₂.val * δ') % q := congrArg Fin.val hm
    ext
    rcases le_total m₁.val m₂.val with hle | hle
    · have hdvd : q ∣ (m₂.val - m₁.val) * δ' := by
        rw [Nat.sub_mul]
        exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right δ' hle)).mp hmod
      have h0 := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_right hdvd) (by omega)
      omega
    · have hdvd : q ∣ (m₁.val - m₂.val) * δ' := by
        rw [Nat.sub_mul]
        exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right δ' hle)).mp hmod.symm
      have h0 := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_right hdvd) (by omega)
      omega
  obtain ⟨m, hm⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨k, hk⟩
  exact ⟨m.val, m.isLt, congrArg Fin.val hm⟩

private lemma punctured_cycle_const {B g' δ q δ' : ℕ}
    (hg'_pos : 0 < g') (hq3 : 3 ≤ q) (hq_mul : q * g' = B) (hδ_mul : δ' * g' = δ)
    (hcop : Nat.Coprime δ' q) (f : ℕ → Bool)
    (hf1 : ∀ x ≤ B - 2, (x + δ) % B ≠ B - 1 → f x = f ((x + δ) % B)) :
    ∀ k < q - 1, f ((g' - 1) + k * g') = f ((g' - 1) + ((q - 1 + δ') % q) * g') := by
  have hB : 3 ≤ B := by
    calc 3 ≤ q := hq3
      _ = q * 1 := (mul_one q).symm
      _ ≤ q * g' := Nat.mul_le_mul_left q hg'_pos
      _ = B := hq_mul
  let s : ℕ → ℕ := fun n ↦ (q - 1 + (n + 1) * δ') % q
  have hs_ne : ∀ n, n < q - 1 → s n ≠ q - 1 := by
    intro n hn hseq
    dsimp [s] at hseq
    have hmod : (n + 1) * δ' % q = 0 := by
      have h1 := congrArg (fun z ↦ (z + 1) % q) hseq
      have hq1 : (q - 1 + (n + 1) * δ' + 1) % q = (q + (n + 1) * δ') % q := by congr 1; omega
      have hq2 : (q - 1 + 1) % q = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      rw [Nat.mod_add_mod, hq1, Nat.add_mod_left, hq2] at h1
      exact h1
    have hdvd : q ∣ n + 1 := hcop.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hmod)
    have hle := Nat.le_of_dvd (Nat.succ_pos n) hdvd
    omega
  have hs_step : ∀ n, n + 1 < q - 1 → s (n + 1) = (s n + δ') % q := by
    intro n _; dsimp [s]; rw [Nat.mod_add_mod]; congr 1; ring
  have hbound_k : ∀ k < q - 1, (g' - 1) + k * g' ≤ B - 2 := by
    intro k hk
    have hmul_le : k * g' ≤ (q - 2) * g' := Nat.mul_le_mul_right g' (by omega)
    have hq_eq : (q - 2) * g' + g' = (q - 1) * g' := by
      have h1 := pred_mul_add_self (q - 1) g' (by omega)
      rwa [show q - 1 - 1 = q - 2 by omega] at h1
    have hq_eq2 : (q - 1) * g' + g' = B := by rw [pred_mul_add_self q g' (by omega), hq_mul]
    omega
  have hconst_s : ∀ n, n < q - 1 → f ((g' - 1) + s n * g') = f ((g' - 1) + s 0 * g') := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hn' : n < q - 1 := by omega
      have hsn_lt : s n < q - 1 := by
        have hlt_q : s n < q := Nat.mod_lt _ (by omega)
        have hne := hs_ne n hn'
        omega
      have hx_le : (g' - 1) + s n * g' ≤ B - 2 := hbound_k (s n) hsn_lt
      have hmod_step : ((g' - 1) + s n * g' + δ) % B = (g' - 1) + s (n + 1) * g' := by
        have hsum : (g' - 1) + s n * g' + δ = (g' - 1) + (s n + δ') * g' := by
          rw [← hδ_mul]; ring
        rw [hsum, hs_step n hn]
        have hdiv_mod : (g' - 1) + (s n + δ') * g' =
            ((g' - 1) + ((s n + δ') % q) * g') + B * ((s n + δ') / q) := by
          have hdiv : s n + δ' = q * ((s n + δ') / q) + (s n + δ') % q :=
            (Nat.div_add_mod (s n + δ') q).symm
          calc
            (g' - 1) + (s n + δ') * g'
                = (g' - 1) + (q * ((s n + δ') / q) + (s n + δ') % q) * g' := by congr 2
            _ = (g' - 1) + ((s n + δ') % q) * g' + q * g' * ((s n + δ') / q) := by ring
            _ = (g' - 1) + ((s n + δ') % q) * g' + B * ((s n + δ') / q) := by rw [hq_mul]
        rw [hdiv_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
        have hlt : ((s n + δ') % q) * g' ≤ (q - 1) * g' :=
          Nat.mul_le_mul_right g' (Nat.le_pred_of_lt (Nat.mod_lt _ (by omega)))
        have hq_eq : (q - 1) * g' + g' = B := by rw [pred_mul_add_self q g' (by omega), hq_mul]
        omega
      have hne_end : ((g' - 1) + s n * g' + δ) % B ≠ B - 1 := by
        rw [hmod_step]
        have hs1_lt : s (n + 1) < q - 1 := by
          have hlt_q : s (n + 1) < q := Nat.mod_lt _ (by omega)
          have hne := hs_ne (n + 1) hn
          omega
        have := hbound_k (s (n + 1)) hs1_lt
        omega
      exact ((hf1 _ hx_le hne_end).trans (by rw [hmod_step])).symm.trans (ih hn')
  intro k hk
  obtain ⟨m₀, hm₀_lt, hm₀_eq⟩ :=
    exists_mul_mod_eq_of_coprime (by omega) hcop (k := k + 1) (by omega)
  have hm₀_pos : 1 ≤ m₀ := by
    by_contra! hm₀0
    have hm₀_zero : m₀ = 0 := by omega
    rw [hm₀_zero, zero_mul, Nat.zero_mod] at hm₀_eq
    omega
  have hs_eq : s (m₀ - 1) = k := by
    dsimp [s]
    rw [Nat.sub_add_cancel hm₀_pos, Nat.add_mod, hm₀_eq, Nat.mod_add_mod,
      show q - 1 + (k + 1) = q + k by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [← hs_eq]
  simpa [s] using hconst_s (m₀ - 1) (by omega)

/-- **Punctured translation lemma**: if `f : ℕ → Bool` on
`{0, ..., B - 2}` is invariant under translation `+ δ (mod B)` away from the punctured vertex
`B - 1` and is `P_m`-periodic, then `f (δ - 1) = f (thetaPeriod m - 1)`. -/
theorem punctured_translation_const {m : ℕ} (hm : 1 ≤ m) (hpow : ∀ k, m ≠ 2 ^ k) {δ : ℕ}
    (hδ1 : 1 ≤ δ) (hδ2 : δ ≤ blockLen m - 1) (f : ℕ → Bool)
    (hf1 : ∀ x ≤ blockLen m - 2, (x + δ) % blockLen m ≠ blockLen m - 1 →
      f x = f ((x + δ) % blockLen m))
    (hf2 : ∀ x, x + thetaPeriod m ≤ blockLen m - 2 → f x = f (x + thetaPeriod m)) :
    f (δ - 1) = f (thetaPeriod m - 1) := by
  let B := blockLen m
  let P := thetaPeriod m
  have hm3 : 3 ≤ m := by
    have h1 := hpow 0
    have h2 := hpow 1
    omega
  have hclog2 : 2 ≤ clog2 m := by
    by_contra! hlt
    have hle_exp : blockExp m ≤ 2 := by
      rw [blockExp_def]
      calc 2 ^ clog2 m ≤ 2 ^ 1 := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
        _ = 2 := by decide
    have := lt_blockExp_of_pos hm
    omega
  have hB : 2 ≤ B := by
    have hexp4 : 4 ≤ blockExp m := by
      rw [blockExp_def]
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ clog2 m := Nat.pow_le_pow_right Nat.zero_lt_two hclog2
    dsimp [B]; rw [blockLen_def]
    calc 2 ≤ 2 ^ 4 := by decide
      _ ≤ 2 ^ blockExp m := Nat.pow_le_pow_right Nat.zero_lt_two hexp4
  have hP_pos : 1 ≤ P := thetaPeriod_pos m
  have hP_dvd_B : P ∣ B := thetaPeriod_dvd_blockLen m
  have hP_lt_B : P < B := thetaPeriod_lt_blockLen m
  have h2P_le_B : 2 * P ≤ B := two_mul_thetaPeriod_le_blockLen m
  let g' := Nat.gcd δ B
  have hg'_dvd_δ : g' ∣ δ := Nat.gcd_dvd_left δ B
  have hg'_dvd_B : g' ∣ B := Nat.gcd_dvd_right δ B
  have hg'_pos : 0 < g' := Nat.gcd_pos_of_pos_left B (by omega)
  have hg'_le_δ : g' ≤ δ := Nat.le_of_dvd (by omega) hg'_dvd_δ
  have hg'_lt_B : g' < B := lt_of_le_of_lt hg'_le_δ (by omega)
  have hB_pow : ∃ e, B = 2 ^ e := ⟨blockExp m, rfl⟩
  obtain ⟨e, he⟩ := hB_pow
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (he ▸ hg'_dvd_B)
  have hP_or_g' : P ∣ δ ∨ g' ∣ P := by
    by_cases hle : maxActiveBlockBit m ≤ a
    · left
      have hP_dvd_g' : P ∣ g' := by dsimp [P]; rw [thetaPeriod_def, ha]; exact Nat.pow_dvd_pow 2 hle
      exact hP_dvd_g'.trans hg'_dvd_δ
    · right
      dsimp [P]; rw [thetaPeriod_def, ha]; exact Nat.pow_dvd_pow 2 (by omega)
  rcases hP_or_g' with hP_dvd_δ | hg'_dvd_P
  · obtain ⟨k, hk⟩ := hP_dvd_δ
    have hk_pos : 1 ≤ k := by
      by_contra! hk0
      have hk_eq : k = 0 := by omega
      rw [hk_eq, mul_zero] at hk
      omega
    have hδ_eq : δ - 1 = (P - 1) + (k - 1) * P := by
      have hmul : (k - 1) * P + P = k * P := pred_mul_add_self k P hk_pos
      rw [mul_comm P k] at hk
      omega
    dsimp [P] at hδ_eq ⊢
    rw [hδ_eq]
    exact (const_add_mul_of_period f hf2 (k - 1) (thetaPeriod m - 1) (by omega)).symm
  · let q := B / g'
    let δ' := δ / g'
    have hq_mul : q * g' = B := Nat.div_mul_cancel hg'_dvd_B
    have hδ_mul : δ' * g' = δ := Nat.div_mul_cancel hg'_dvd_δ
    have hq_ge_2 : 2 ≤ q := by
      by_contra! hq_lt
      have hB_le : B ≤ g' := by
        calc B = q * g' := hq_mul.symm
          _ ≤ 1 * g' := Nat.mul_le_mul_right g' (by omega)
          _ = g' := one_mul g'
      omega
    have hq_even : 2 ∣ q := by
      have hq_dvd_B : q ∣ 2 ^ e := ⟨g', by rw [← he, ← hq_mul, mul_comm]⟩
      obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hq_dvd_B
      have hb_ne : b ≠ 0 := by intro hb0; subst hb0; rw [pow_zero] at hb; omega
      rw [hb]
      exact dvd_pow_self 2 hb_ne
    have hq_ne_2_or_3 : q = 2 ∨ 3 ≤ q := by omega
    rcases hq_ne_2_or_3 with hq2 | hq3
    · have hB_eq : B = 2 * g' := by rw [← hq_mul, hq2]
      have hδ'_pos : 1 ≤ δ' := Nat.div_pos hg'_le_δ hg'_pos
      have hδ_eq : δ = g' := by
        have hδ'_lt : δ' < 2 := by
          by_contra! hge
          have h1 : 2 * g' ≤ δ' * g' := Nat.mul_le_mul_right g' hge
          rw [hδ_mul, ← hB_eq] at h1
          omega
        have hδ'_eq : δ' = 1 := by omega
        rw [← hδ_mul, hδ'_eq, one_mul]
      have hP_le_g' : P ≤ g' := by omega
      have heq_P : P = g' := le_antisymm hP_le_g' (Nat.le_of_dvd (by omega) hg'_dvd_P)
      dsimp [P] at heq_P
      rw [hδ_eq, heq_P]
    · have hcop : Nat.Coprime δ' q := Nat.coprime_div_gcd_div_gcd hg'_pos
      have hconst_all := punctured_cycle_const hg'_pos hq3 hq_mul hδ_mul hcop f hf1
      have hδ'_pos : 1 ≤ δ' := Nat.div_pos hg'_le_δ hg'_pos
      have hδ_repr : ∃ k₁ < q - 1, δ - 1 = (g' - 1) + k₁ * g' := by
        refine ⟨δ' - 1, ?_, ?_⟩
        · have : δ' * g' < q * g' := by rw [hδ_mul, hq_mul]; omega
          have hδ'_lt : δ' < q := (Nat.mul_lt_mul_right hg'_pos).mp this
          omega
        · have h1 : (δ' - 1) * g' + g' = δ := by
            rw [pred_mul_add_self δ' g' hδ'_pos, hδ_mul]
          omega
      have hP_repr : ∃ k₂ < q - 1, P - 1 = (g' - 1) + k₂ * g' := by
        obtain ⟨P', hP'⟩ := hg'_dvd_P
        have hP'_mul : P' * g' = P := by rw [mul_comm, ← hP']
        have hP'_lt : P' < q :=
          (Nat.mul_lt_mul_right hg'_pos).mp (by rw [hP'_mul, hq_mul]; exact hP_lt_B)
        have hP'_pos : 1 ≤ P' := by
          by_contra! h0
          have : P' = 0 := by omega
          rw [this, zero_mul] at hP'_mul
          omega
        refine ⟨P' - 1, by omega, ?_⟩
        have h1 : (P' - 1) * g' + g' = P := by rw [pred_mul_add_self P' g' hP'_pos, hP'_mul]
        omega
      obtain ⟨k₁, hk₁, hδ_eq⟩ := hδ_repr
      obtain ⟨k₂, hk₂, hP_eq⟩ := hP_repr
      rw [hδ_eq, hP_eq]
      exact (hconst_all k₁ hk₁).trans (hconst_all k₂ hk₂).symm

/-- **General synchronization theorem**: for every `m ≥ 1`,
`derivWord m` synchronizes at delay `2 * blockLen m - 1`. -/
theorem synchronizesAt_derivWord {m : ℕ} (hm : 1 ≤ m) :
    SynchronizesAt m (2 * blockLen m - 1) := by
  by_cases hpow : ∃ k, m = 2 ^ k
  · rcases hpow with ⟨k, rfl⟩
    exact synchronizesAt_two_pow k
  · push Not at hpow
    rw [synchronizesAt_iff_exact]
    let B := blockLen m
    have hB : 2 ≤ B := two_le_blockLen m
    have h_absurd : ∀ i j : ℕ, i % B ≠ 0 → i % B ≠ j % B →
        InfiniteWord.infSlice (derivWord m) i (2 * B - 1) =
          InfiniteWord.infSlice (derivWord m) j (2 * B - 1) → False := by
      intro i j hi0 hij_mod hij
      let b := i % B
      have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hi0
      have hb2 : b ≤ B - 1 := Nat.le_pred_of_lt (Nat.mod_lt i (by omega))
      let δ := if b < j % B then j % B - b else B + j % B - b
      have hδ1 : 1 ≤ δ := by
        dsimp [δ]
        split_ifs <;> omega
      have hδ2 : δ ≤ B - 1 := by
        have hj_lt : j % B < B := Nat.mod_lt j (by omega)
        dsimp [δ]
        split_ifs <;> omega
      have hj_mod : (b + δ) % B = j % B := by
        have hj_lt : j % B < B := Nat.mod_lt j (by omega)
        dsimp [δ]
        split_ifs with hlt
        · rw [show b + (j % B - b) = j % B by omega, Nat.mod_eq_of_lt hj_lt]
        · rw [show b + (B + j % B - b) = j % B + B * 1 by omega, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hj_lt]
      have hget : ∀ k < 2 * B - 1, derivWord m (i + k) = derivWord m (j + k) :=
        fun _ hk ↦ derivWord_add_eq_of_infSlice_eq hij hk
      have hi_eq : B * (i / B) + b = i := Nat.div_add_mod i B
      have hj_eq : B * (j / B) + j % B = j := Nat.div_add_mod j B
      have heta : etaBit m = false := etaBit_eq_false_of_not_two_pow hm hpow
      let j₀ := B - 1 - b
      have hj₀_lt : j₀ < 2 * B - 1 := by omega
      have hj₀B_lt : j₀ + B < 2 * B - 1 := by omega
      have hi_trans0 : derivWord m (i + j₀) = derivWord m (i / B) := by
        have hidx : i + j₀ = (i / B) * B + (B - 1) := by
          nth_rw 1 [← hi_eq]
          dsimp [j₀]
          rw [mul_comm B (i / B)]
          omega
        rw [hidx, derivWord_block_end hm, heta, Bool.false_xor]
      have hi_trans1 : derivWord m (i + (j₀ + B)) = derivWord m (i / B + 1) := by
        have hidx : i + (j₀ + B) = (i / B + 1) * B + (B - 1) := by
          nth_rw 1 [← hi_eq]
          dsimp [j₀]
          rw [add_one_mul, mul_comm B (i / B)]
          omega
        rw [hidx, derivWord_block_end hm, heta, Bool.false_xor]
      have hj_trans_val : ∀ k : ℕ, (j + j₀ + k * B) % B = δ - 1 := by
        intro k
        rw [Nat.add_mul_mod_self_right, ← hj_eq,
          show B * (j / B) + j % B + j₀ = (j % B + j₀) + B * (j / B) by ring,
          Nat.add_mul_mod_self_left, ← hj_mod, Nat.mod_add_mod,
          show b + δ + j₀ = (δ - 1) + B * 1 by dsimp [j₀]; omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hj_trans0 : derivWord m (j + j₀) = thetaPattern m (δ - 1) := by
        have hmod : (j + j₀) % B = δ - 1 := by simpa using hj_trans_val 0
        have hdecomp : j + j₀ = ((j + j₀) / B) * B + (δ - 1) := by
          rw [← hmod, mul_comm, Nat.div_add_mod]
        rw [hdecomp]
        exact derivWord_block_internal hm (by omega)
      have hj_trans1 : derivWord m (j + (j₀ + B)) = thetaPattern m (δ - 1) := by
        have hmod : (j + (j₀ + B)) % B = δ - 1 := by
          simpa [add_assoc] using hj_trans_val 1
        have hdecomp : j + (j₀ + B) = ((j + (j₀ + B)) / B) * B + (δ - 1) := by
          rw [← hmod, mul_comm, Nat.div_add_mod]
        rw [hdecomp]
        exact derivWord_block_internal hm (by omega)
      have hq0 : derivWord m (i / B) = thetaPattern m (δ - 1) :=
        hi_trans0.symm.trans ((hget j₀ hj₀_lt).trans hj_trans0)
      have hq1 : derivWord m (i / B + 1) = thetaPattern m (δ - 1) :=
        hi_trans1.symm.trans ((hget (j₀ + B) hj₀B_lt).trans hj_trans1)
      have hf1 : ∀ x ≤ blockLen m - 2, (x + δ) % blockLen m ≠ blockLen m - 1 →
          thetaPattern m x = thetaPattern m ((x + δ) % blockLen m) := by
        intro x hx hne
        let jₓ := if b ≤ x then x - b else B + x - b
        have hjₓ_lt : jₓ < B := by
          dsimp [jₓ]
          split_ifs <;> omega
        have hjₓ_win : jₓ < 2 * B - 1 := by omega
        have hi_mod_x : (i + jₓ) % B = x := by
          dsimp [jₓ]
          split_ifs with hbx
          · rw [← hi_eq, show B * (i / B) + b + (x - b) = x + B * (i / B) by omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          · rw [← hi_eq, show B * (i / B) + b + (B + x - b) = x + B * (i / B + 1) by
                rw [mul_add, mul_one]; omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hj_mod_x : (j + jₓ) % B = (x + δ) % B := by
          rw [← hj_eq, show B * (j / B) + j % B + jₓ = (j % B + jₓ) + B * (j / B) by ring,
            Nat.add_mul_mod_self_left, ← hj_mod, Nat.mod_add_mod]
          dsimp [jₓ]
          split_ifs with hbx
          · rw [show b + δ + (x - b) = x + δ by omega]
          · rw [show b + δ + (B + x - b) = (x + δ) + B * 1 by omega,
              Nat.add_mul_mod_self_left]
        have hi_val : derivWord m (i + jₓ) = thetaPattern m x := by
          have hdecomp : i + jₓ = ((i + jₓ) / B) * B + x := by
            rw [← hi_mod_x, mul_comm, Nat.div_add_mod]
          rw [hdecomp]
          exact derivWord_block_internal hm hx
        have hj_val : derivWord m (j + jₓ) = thetaPattern m ((x + δ) % B) := by
          have hrem_lt : (x + δ) % B < B := Nat.mod_lt (x + δ) (by omega)
          have hrem_le : (x + δ) % B ≤ B - 2 := by
            change (x + δ) % B ≠ B - 1 at hne
            omega
          have hdecomp : j + jₓ = ((j + jₓ) / B) * B + (x + δ) % B := by
            rw [← hj_mod_x, mul_comm, Nat.div_add_mod]
          rw [hdecomp]
          exact derivWord_block_internal hm hrem_le
        exact hi_val.symm.trans ((hget jₓ hjₓ_win).trans hj_val)
      have hf2 : ∀ x, x + thetaPeriod m ≤ blockLen m - 2 →
          thetaPattern m x = thetaPattern m (x + thetaPeriod m) := by
        intro x hx
        have hlen1 : x < (thetaWord m).length := by
          rw [length_thetaWord]
          omega
        have hlen2 : x + thetaPeriod m < (thetaWord m).length := by
          rw [length_thetaWord]
          omega
        have hper := (hasPeriod_thetaWord hm).getElem_eq_add hlen2
        rwa [getElem_thetaWord _ _ hlen1, getElem_thetaWord _ _ hlen2] at hper
      have htrans_const := punctured_translation_const hm hpow hδ1 hδ2 (thetaPattern m) hf1 hf2
      have hP_val : thetaPattern m (thetaPeriod m - 1) = false := by
        have hP1 : 1 ≤ thetaPeriod m := thetaPeriod_pos m
        rw [thetaPattern_def, show thetaPeriod m - 1 + 1 = 2 ^ maxActiveBlockBit m by
            rw [Nat.sub_add_cancel hP1, thetaPeriod_def],
          padicValNat_two_pow_self]
        have hlt_exp := maxActiveBlockBit_lt_blockExp m
        rw [← gammaFn_eq_maxActiveBlockBit (by omega) le_rfl, ← etaBit_eq_gammaFn, heta]
      rw [hP_val] at htrans_const
      rw [htrans_const] at hq0 hq1
      exact false_of_derivWord_eq_false_succ hm hq0 hq1
    intro i j hij
    by_contra hne
    change i % B ≠ j % B at hne
    by_cases hi0 : i % B = 0
    · have hj0 : j % B ≠ 0 := by omega
      exact h_absurd j i hj0 (Ne.symm hne) hij.symm
    · exact h_absurd i j hi0 hne hij

/-! ### Unconditional complexity recurrence and specializations -/

/-- **Unconditional complexity recurrence (`r = 0`)**: for
every `m ≥ 1` and `n ≥ 2`, `p_m(B * n) = p_m(n) + (B - 1) * p_m(n + 1)` where `B = blockLen m`.
-/
theorem wordComplexity_recurrence_zero {m : ℕ} (hm : 1 ≤ m) :
    ∀ n ≥ 2,
      wordComplexity m (blockLen m * n) =
        wordComplexity m n + (blockLen m - 1) * wordComplexity m (n + 1) :=
  wordComplexity_recurrence_zero_of_sync hm (synchronizesAt_derivWord hm)

/-- **Unconditional complexity recurrence (`1 ≤ r ≤ B - 1`)**:
for every `m ≥ 1`, `n ≥ 2`, and `1 ≤ r ≤ B - 1`,
`p_m(B * n + r) = (B + 1 - r) * p_m(n + 1) + (r - 1) * p_m(n + 2)` where `B = blockLen m`. -/
theorem wordComplexity_recurrence_pos {m : ℕ} (hm : 1 ≤ m) :
    ∀ n ≥ 2, ∀ r, 1 ≤ r → r ≤ blockLen m - 1 →
      wordComplexity m (blockLen m * n + r) =
        (blockLen m + 1 - r) * wordComplexity m (n + 1) +
          (r - 1) * wordComplexity m (n + 2) :=
  wordComplexity_recurrence_pos_of_sync hm (synchronizesAt_derivWord hm)

/-- Brlek's recurrence at even arguments (`m = 1`):
`p_1(2 * n) = p_1(n) + p_1(n + 1)` for `n ≥ 2`. -/
theorem wordComplexity_one_two_mul {n : ℕ} (hn : 2 ≤ n) :
    wordComplexity 1 (2 * n) = wordComplexity 1 n + wordComplexity 1 (n + 1) := by
  have h := wordComplexity_recurrence_zero (m := 1) le_rfl n hn
  simpa [blockLen_one] using h

/-- Brlek's recurrence at odd arguments (`m = 1`):
`p_1(2 * n + 1) = 2 * p_1(n + 1)` for `n ≥ 2`. -/
theorem wordComplexity_one_two_mul_add_one {n : ℕ} (hn : 2 ≤ n) :
    wordComplexity 1 (2 * n + 1) = 2 * wordComplexity 1 (n + 1) := by
  have h := wordComplexity_recurrence_pos (m := 1) le_rfl n hn 1 le_rfl (by decide)
  simpa [blockLen_one] using h

/-- Complexity recurrence for `m = 2` (`B = 4`) at residue `0`:
`p_2(4 * n) = p_2(n) + 3 * p_2(n + 1)` for `n ≥ 2`. -/
theorem wordComplexity_two_four_mul {n : ℕ} (hn : 2 ≤ n) :
    wordComplexity 2 (4 * n) = wordComplexity 2 n + 3 * wordComplexity 2 (n + 1) := by
  have h := wordComplexity_recurrence_zero (m := 2) (by decide) n hn
  simpa [blockLen_two] using h

/-- Complexity recurrence for `m = 2` (`B = 4`) at residue `1`:
`p_2(4 * n + 1) = 4 * p_2(n + 1)` for `n ≥ 2`. -/
theorem wordComplexity_two_four_mul_add_one {n : ℕ} (hn : 2 ≤ n) :
    wordComplexity 2 (4 * n + 1) = 4 * wordComplexity 2 (n + 1) := by
  have h := wordComplexity_recurrence_pos (m := 2) (by decide) n hn 1 le_rfl (by decide)
  simpa [blockLen_two] using h

/-- Complexity recurrence for `m = 2` (`B = 4`) at residue `2`:
`p_2(4 * n + 2) = 3 * p_2(n + 1) + p_2(n + 2)` for `n ≥ 2`. -/
theorem wordComplexity_two_four_mul_add_two {n : ℕ} (hn : 2 ≤ n) :
    wordComplexity 2 (4 * n + 2) = 3 * wordComplexity 2 (n + 1) + wordComplexity 2 (n + 2) := by
  have h := wordComplexity_recurrence_pos (m := 2) (by decide) n hn 2 (by decide) (by decide)
  simpa [blockLen_two] using h

/-- Complexity recurrence for `m = 2` (`B = 4`) at residue `3`:
`p_2(4 * n + 3) = 2 * p_2(n + 1) + 2 * p_2(n + 2)` for `n ≥ 2`. -/
theorem wordComplexity_two_four_mul_add_three {n : ℕ} (hn : 2 ≤ n) :
    wordComplexity 2 (4 * n + 3) =
      2 * wordComplexity 2 (n + 1) + 2 * wordComplexity 2 (n + 2) := by
  have h := wordComplexity_recurrence_pos (m := 2) (by decide) n hn 3 (by decide) (by decide)
  simpa [blockLen_two] using h

end Papers.arxiv_2604_06243
