module

public import PaperLib.Combinatorics.Words.AbelianComplexity
public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring
import TauCeti.Computability.AutomaticSequence.PowerBase

/-!
# Construction of the Morphic Sequence, Binary Coding, and Parikh Recurrence (`arXiv:2610.03837v1`)

This module formalizes the foundational objects and structural lemmas from Sections 2–3 of
Allouche, Rampersad, Rigo, Shallit, and Stipulanti, *"An example of an automatic sequence with
non-regular abelian complexity"* (`arXiv:2610.03837v1`):
- the base-$4$ digit-$3$ counting sequence `Papers.arxiv_2610_03837.digitThreeCount` ($d_3(n)$),
- the ternary sequence `Papers.arxiv_2610_03837.seqS` ($s(n) = d_3(n) \bmod 3$) and its
  $0$-indicator binary coding `Papers.arxiv_2610_03837.seqB` ($b(n)$), together with initial
  evaluations and the first divergence between $d_3(n)$ and $s(n)$ at $n = 63$,
- the $4$-uniform morphism `Papers.arxiv_2610_03837.sigmaMorphism` ($a \mapsto aaa(a+1)$), its
  fixed-point identification (`Papers.arxiv_2610_03837.seqS_eq_fixedPoint`), and its incidence
  matrix `Papers.arxiv_2610_03837.sigmaMatrix`,
- occurrence of all nine $2$-letter factors in `Papers.arxiv_2610_03837.seqS`
  (`Papers.arxiv_2610_03837.mem_oneSidedLanguageOfLength_seqS_two`) and $2$-automaticity of
  `Papers.arxiv_2610_03837.seqB` (`Papers.arxiv_2610_03837.isAutomatic_two_seqB`),
- the letter-count vectors `Papers.arxiv_2610_03837.countN` ($N_m(a) = |\sigma^m(0)|_a$), their
  cyclic recurrence (`Papers.arxiv_2610_03837.countN_succ`), matrix-power representation, and
  range sequence `Papers.arxiv_2610_03837.countRange` ($g(m)$).

## Main declarations

- `Papers.arxiv_2610_03837.digitThreeCount`, `Papers.arxiv_2610_03837.seqS`,
  `Papers.arxiv_2610_03837.seqB`, `Papers.arxiv_2610_03837.digitThreeCount_63`,
  `Papers.arxiv_2610_03837.seqS_63`,
  `Papers.arxiv_2610_03837.val_seqS_eq_digitThreeCount_of_lt_63`: the digit-$3$ count
  $d_3(n)$, ternary sequence $\mathbf{s}$, binary sequence $\mathbf{b}$, and first discrepancy
  at $n = 63$.
- `Papers.arxiv_2610_03837.sigmaMorphism`, `Papers.arxiv_2610_03837.seqS_eq_fixedPoint`: the
  $4$-uniform morphism $\sigma$ and fixed-point theorem.
- `Papers.arxiv_2610_03837.sigmaMatrix`, `Papers.arxiv_2610_03837.sigmaMatrix_apply_eq`,
  `Papers.arxiv_2610_03837.sigmaMatrix_eq_matrix`: the $3 \times 3$ incidence matrix
  $\mathcal{M}_\sigma$.
- `Papers.arxiv_2610_03837.mem_oneSidedLanguageOfLength_seqS_two`: occurrence of every pair of
  letters in $\mathbf{s}$.
- `Papers.arxiv_2610_03837.isAutomatic_two_seqB`: $2$-automaticity of $\mathbf{b}$.
- `Papers.arxiv_2610_03837.countN`, `Papers.arxiv_2610_03837.countN_succ`,
  `Papers.arxiv_2610_03837.countRange`, `Papers.arxiv_2610_03837.countRange_small`: Parikh count
  vectors $N_m$, recurrence, and range $g(m)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.03837v1`):
- Section 2 (`d_3`, `\mathbf{s}`, `\mathbf{b}`, Table 1): `digitThreeCount`, `seqS`, `seqB`,
  `digitThreeCount_63`, `seqS_63`, `val_seqS_eq_digitThreeCount_of_lt_63`.
- : `seqS_eq_fixedPoint`.
- : `sigmaMatrix`, `sigmaMatrix_apply_eq`, `sigmaMatrix_eq_matrix`.
- : `mem_oneSidedLanguageOfLength_seqS_two`.
- : `isAutomatic_two_seqB`.
- Section 3: `countN`, `countN_zero`, `countN_succ`,
  `sum_countN`, `sigmaMatrix_pow_mulVec_eq_countN`, `countRange`, `countRange_small`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03837

open InfiniteWord Matrix TauCeti

private lemma eq_zero_or_one_or_two (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  have ha : a.val < 3 := ZMod.val_lt a
  have hval : (a.val : ZMod 3) = a := ZMod.natCast_zmod_val a
  rcases (show a.val = 0 ∨ a.val = 1 ∨ a.val = 2 by omega) with h | h | h
  · left; rw [← hval, h, Nat.cast_zero]
  · right; left; rw [← hval, h, Nat.cast_one]
  · right; right; rw [← hval, h]; rfl

private lemma sum_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ a : ZMod 3, f a = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

/-! ### 1. Digit-3 Count, Ternary Sequence `s`, and Binary Coding `b` -/

section Sequences

/-- Number of occurrences of the digit `3` in the base-`4` expansion of `n : ℕ`. -/
def digitThreeCount (n : ℕ) : ℕ :=
  (Nat.digits 4 n).count 3

/-- Definitional unfolding of `digitThreeCount`. -/
theorem digitThreeCount_def (n : ℕ) :
    digitThreeCount n = (Nat.digits 4 n).count 3 :=
  rfl

/-- At `n = 0`, the base-`4` expansion is empty, so `digitThreeCount 0 = 0`. -/
@[simp, grind =]
theorem digitThreeCount_zero : digitThreeCount 0 = 0 := by
  rw [digitThreeCount_def, Nat.digits_zero, List.count_nil]

/-- Appending a base-`4` digit `j < 3` preserves `digitThreeCount`. -/
theorem digitThreeCount_four_mul_add_lt {n j : ℕ} (hj : j < 3) :
    digitThreeCount (4 * n + j) = digitThreeCount n := by
  rw [digitThreeCount_def, digitThreeCount_def]
  by_cases h0 : j = 0 ∧ n = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp
  · have hdig : Nat.digits 4 (4 * n + j) = j :: Nat.digits 4 n := by
      rw [add_comm]
      exact Nat.digits_add 4 (by norm_num) j n (by omega) (not_and_or.mp h0)
    rw [hdig, List.count_cons_of_ne (by omega)]

/-- Appending the base-`4` digit `3` increments `digitThreeCount` by `1`. -/
theorem digitThreeCount_four_mul_add_three (n : ℕ) :
    digitThreeCount (4 * n + 3) = digitThreeCount n + 1 := by
  rw [digitThreeCount_def, digitThreeCount_def]
  have hdig : Nat.digits 4 (4 * n + 3) = 3 :: Nat.digits 4 n := by
    rw [add_comm]
    exact Nat.digits_add 4 (by norm_num) 3 n (by norm_num) (Or.inl (by norm_num))
  rw [hdig, List.count_cons_self]

/-- The ternary sequence `s(n) = d_3(n) mod 3` valued in `ZMod 3`. -/
def seqS (n : ℕ) : ZMod 3 :=
  (digitThreeCount n : ZMod 3)

/-- Definitional unfolding of `seqS`. -/
theorem seqS_def (n : ℕ) : seqS n = (digitThreeCount n : ZMod 3) :=
  rfl

/-- At `n = 0`, `seqS 0 = 0`. -/
@[simp, grind =]
theorem seqS_zero : seqS 0 = 0 := by
  rw [seqS_def, digitThreeCount_zero, Nat.cast_zero]

/-- For `j < 3`, `seqS (4 * n + j) = seqS n`. -/
theorem seqS_four_mul_add_lt {n j : ℕ} (hj : j < 3) : seqS (4 * n + j) = seqS n := by
  rw [seqS_def, seqS_def, digitThreeCount_four_mul_add_lt hj]

/-- For all `n : ℕ`, `seqS (4 * n + 3) = seqS n + 1`. -/
theorem seqS_four_mul_add_three (n : ℕ) : seqS (4 * n + 3) = seqS n + 1 := by
  rw [seqS_def, seqS_def, digitThreeCount_four_mul_add_three, Nat.cast_add, Nat.cast_one]

/-- The binary characteristic sequence of `0`'s in `seqS`, taking `1 : Fin 2` when `seqS n = 0`
and `0 : Fin 2` otherwise. -/
def seqB (n : ℕ) : Fin 2 :=
  if seqS n = 0 then 1 else 0

/-- Definitional unfolding of `seqB`. -/
theorem seqB_def (n : ℕ) : seqB n = if seqS n = 0 then 1 else 0 :=
  rfl

/-- At `n = 0`, `seqB 0 = 1`. -/
@[simp, grind =]
theorem seqB_zero : seqB 0 = 1 := by
  rw [seqB_def, ite_eq_left seqS_zero]

/-- Characterization of `seqB n = 1` in terms of `seqS n = 0`. -/
@[simp, grind =]
theorem seqB_eq_one_iff (n : ℕ) : seqB n = 1 ↔ seqS n = 0 := by
  rw [seqB_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Characterization of `seqB n = 0` in terms of `seqS n ≠ 0`. -/
@[simp, grind =]
theorem seqB_eq_zero_iff (n : ℕ) : seqB n = 0 ↔ seqS n ≠ 0 := by
  rw [seqB_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- At `n = 63 = 4^3 - 1`, the base-`4` expansion is `333_4`, so `digitThreeCount 63 = 3`. -/
theorem digitThreeCount_63 : digitThreeCount 63 = 3 := by
  rw [digitThreeCount_def]
  decide

/-- At `n = 63 = 4^3 - 1`, `seqS 63 = 0` (`3 mod 3 = 0`). -/
theorem seqS_63 : seqS 63 = 0 := by
  rw [seqS_def, digitThreeCount_63]
  decide

private lemma digitThreeCount_lt_three_of_lt_63 {n : ℕ} (hn : n < 63) :
    digitThreeCount n < 3 := by
  have hlt64 : n < 4 ^ 3 := by omega
  have hlen : (Nat.digits 4 n).length ≤ 3 :=
    (Nat.digits_length_le_iff (by norm_num) n).2 hlt64
  have hle : digitThreeCount n ≤ 3 :=
    (List.count_le_length (a := 3) (l := Nat.digits 4 n)).trans hlen
  by_contra hnot
  have hcnt3 : (Nat.digits 4 n).count 3 = 3 := by
    rw [digitThreeCount_def] at hle hnot
    omega
  have hlen3 : (Nat.digits 4 n).length = 3 := by
    have h1 := List.count_le_length (a := 3) (l := Nat.digits 4 n)
    omega
  have heq : Nat.digits 4 n = List.replicate 3 3 := by
    match hd : Nat.digits 4 n, hlen3, hcnt3 with
    | [d0, d1, d2], _, hcnt =>
      simp only [List.count_cons, List.count_nil, beq_iff_eq, zero_add] at hcnt
      have hd0 : d0 = 3 := by split_ifs at hcnt <;> omega
      have hd1 : d1 = 3 := by split_ifs at hcnt <;> omega
      have hd2 : d2 = 3 := by split_ifs at hcnt <;> omega
      subst hd0 hd1 hd2
      rfl
  have hn63 : n = 63 := by
    calc
      n = Nat.ofDigits 4 (Nat.digits 4 n) := (Nat.ofDigits_digits 4 n).symm
      _ = Nat.ofDigits 4 (List.replicate 3 3) := by rw [heq]
      _ = 63 := by decide
  omega

/-- For every `n < 63`, `digitThreeCount n < 3` and therefore `(seqS n).val = digitThreeCount n`,
so `n = 63` is the first index where `seqS` differs from `digitThreeCount`. -/
theorem val_seqS_eq_digitThreeCount_of_lt_63 {n : ℕ} (hn : n < 63) :
    (seqS n).val = digitThreeCount n := by
  rw [seqS_def, ZMod.val_natCast, Nat.mod_eq_of_lt (digitThreeCount_lt_three_of_lt_63 hn)]

end Sequences

/-! ### 2. The 4-Uniform Morphism `σ`, Fixed Point, Incidence Matrix, and Automaticity -/

section MorphismAndAutomaticity

/-- The `4`-uniform morphism `σ` over `ZMod 3` sending `a ↦ [a, a, a, a + 1]`. -/
def sigmaMorphism : UniformMorphism 4 (ZMod 3) where
  block a d := if (d : ℕ) = 3 then a + 1 else a

/-- Block action of `sigmaMorphism` on `a : ZMod 3` and `d : Fin 4`. -/
@[simp, grind =]
theorem sigmaMorphism_block (a : ZMod 3) (d : Fin 4) :
    sigmaMorphism.block a d = if (d : ℕ) = 3 then a + 1 else a :=
  rfl

/-- Explicit `4`-letter image word `σ(a) = [a, a, a, a + 1]`. -/
@[simp, grind =]
theorem wordBlock_sigmaMorphism (a : ZMod 3) :
    sigmaMorphism.wordBlock a = [a, a, a, a + 1] := by
  rw [UniformMorphism.wordBlock_def]
  rfl

/-- `sigmaMorphism` is prolongable at `0 : ZMod 3`. -/
theorem isProlongable_sigmaMorphism : sigmaMorphism.IsProlongable 0 := by
  rw [UniformMorphism.isProlongable_iff, sigmaMorphism_block]
  rfl

/-- **Fixed-point characterization of `seqS`**: `seqS` is the unique
infinite fixed point starting with `0` of the `4`-uniform morphism `σ`. -/
theorem seqS_eq_fixedPoint : seqS = sigmaMorphism.fixedPoint 0 := by
  refine (isProlongable_sigmaMorphism.eq_fixedPoint_iff (by norm_num)).2 ⟨seqS_zero, fun n d ↦ ?_⟩
  rw [sigmaMorphism_block]
  rcases Nat.lt_trichotomy (d : ℕ) 3 with hlt | heq | hgt
  · rw [ite_eq_right hlt.ne]
    exact seqS_four_mul_add_lt hlt
  · rw [ite_eq_left heq, heq]
    exact seqS_four_mul_add_three n
  · exfalso
    have hd : (d : ℕ) < 4 := d.isLt
    omega

/-- Pointwise evaluation of `seqS` as `sigmaMorphism.fixedPoint 0`. -/
theorem seqS_eq_fixedPoint_apply (n : ℕ) : seqS n = sigmaMorphism.fixedPoint 0 n :=
  congrFun seqS_eq_fixedPoint n

/-- The `3 × 3` incidence matrix `M_σ` over `ℕ`, with `(i, j)`-entry `|σ(j)|_i`. -/
def sigmaMatrix : Matrix (ZMod 3) (ZMod 3) ℕ :=
  Matrix.of fun i j ↦ (sigmaMorphism.wordBlock j).count i

/-- Definitional entry formula for `sigmaMatrix`. -/
theorem sigmaMatrix_apply (i j : ZMod 3) :
    sigmaMatrix i j = (sigmaMorphism.wordBlock j).count i :=
  rfl

/-- Explicit piecewise formula for the entries of `sigmaMatrix`. -/
theorem sigmaMatrix_apply_eq (i j : ZMod 3) :
    sigmaMatrix i j = if i = j then 3 else if i = j + 1 then 1 else 0 := by
  rw [sigmaMatrix_apply, wordBlock_sigmaMorphism]
  rcases eq_zero_or_one_or_two i with rfl | rfl | rfl <;>
    rcases eq_zero_or_one_or_two j with rfl | rfl | rfl <;> decide

/-- Explicit `3 × 3` matrix presentation of `sigmaMatrix`. -/
theorem sigmaMatrix_eq_matrix :
    sigmaMatrix = Matrix.of ![
      ![3, 0, 1],
      ![1, 3, 0],
      ![0, 1, 3]] := by
  ext i j
  rw [sigmaMatrix_apply_eq]
  rcases eq_zero_or_one_or_two i with rfl | rfl | rfl <;>
    rcases eq_zero_or_one_or_two j with rfl | rfl | rfl <;> decide

/-- Every `4^m`-aligned block `infSlice seqS (4^m * k) (4^m)` equals the `m`-fold morphism
iterate `σ^m(seqS k)`. -/
theorem infSlice_seqS_pow_four_mul (m k : ℕ) :
    infSlice seqS (4 ^ m * k) (4 ^ m) = sigmaMorphism.iterWord (seqS k) m := by
  have hlen : (sigmaMorphism.iterWord (seqS k) m).length = 4 ^ m :=
    sigmaMorphism.length_iterWord (seqS k) m
  refine List.ext_getElem (by simp [hlen]) fun j hj₁ hj₂ ↦ ?_
  rw [length_infSlice] at hj₁
  have hwb : (sigmaMorphism.pow m).wordBlock (seqS k) = sigmaMorphism.iterWord (seqS k) m :=
    sigmaMorphism.wordBlock_pow (seqS k) m
  have hj_wb : j < ((sigmaMorphism.pow m).wordBlock (seqS k)).length := hwb ▸ hj₂
  rw [getElem_infSlice, seqS_eq_fixedPoint_apply]
  have hfp := isProlongable_sigmaMorphism.fixedPoint_pow_mul_add (by norm_num) m k ⟨j, hj₁⟩
  change sigmaMorphism.fixedPoint 0 (4 ^ m * k + j) = (sigmaMorphism.iterWord (seqS k) m)[j]
  rw [hfp, ← seqS_eq_fixedPoint_apply]
  have hget := (sigmaMorphism.pow m).getElem_wordBlock (seqS k) j hj_wb
  have hget' : ((sigmaMorphism.pow m).wordBlock (seqS k))[j] =
      (sigmaMorphism.iterWord (seqS k) m)[j] := by
    congr 1
  rw [← hget']
  exact hget.symm

/-- Every consecutive pair of `4^m`-aligned blocks in `seqS` equals
`σ^m(seqS k) ++ σ^m(seqS (k + 1))`. -/
theorem infSlice_seqS_pow_four_mul_two (m k : ℕ) :
    infSlice seqS (4 ^ m * k) (2 * 4 ^ m) =
      sigmaMorphism.iterWord (seqS k) m ++ sigmaMorphism.iterWord (seqS (k + 1)) m := by
  rw [show 2 * 4 ^ m = 4 ^ m + 4 ^ m by omega, infSlice_add,
    show 4 ^ m * k + 4 ^ m = 4 ^ m * (k + 1) by ring,
    infSlice_seqS_pow_four_mul m k, infSlice_seqS_pow_four_mul m (k + 1)]

private lemma mem_oneSidedLanguageOfLength_seqS_one (a : ZMod 3) :
    ∃ k : ℕ, seqS k = a := by
  rcases eq_zero_or_one_or_two a with rfl | rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨15, by decide⟩

private lemma pair_self_mem_language_seqS (a : ZMod 3) :
    [a, a] ∈ oneSidedLanguageOfLength seqS 2 := by
  obtain ⟨k, hk⟩ := mem_oneSidedLanguageOfLength_seqS_one a
  refine mem_oneSidedLanguageOfLength_iff.mpr ⟨4 * k, ?_⟩
  have h4 : infSlice seqS (4 * k) 4 = [a, a, a, a + 1] := by
    have hs := infSlice_seqS_pow_four_mul 1 k
    rw [pow_one, hk, UniformMorphism.iterWord_one, wordBlock_sigmaMorphism] at hs
    exact hs
  have h2 : infSlice seqS (4 * k) 2 = (infSlice seqS (4 * k) 4).take 2 := by
    refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
    simp
  rw [h2, h4]
  rfl

private lemma pair_self_add_one_mem_language_seqS (a : ZMod 3) :
    [a, a + 1] ∈ oneSidedLanguageOfLength seqS 2 := by
  obtain ⟨k, hk⟩ := mem_oneSidedLanguageOfLength_seqS_one a
  refine mem_oneSidedLanguageOfLength_iff.mpr ⟨4 * k + 2, ?_⟩
  have h4 : infSlice seqS (4 * k) 4 = [a, a, a, a + 1] := by
    have hs := infSlice_seqS_pow_four_mul 1 k
    rw [pow_one, hk, UniformMorphism.iterWord_one, wordBlock_sigmaMorphism] at hs
    exact hs
  have h2 : infSlice seqS (4 * k + 2) 2 = ((infSlice seqS (4 * k) 4).drop 2).take 2 := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    rw [length_infSlice] at hj
    simp only [getElem_infSlice, List.getElem_take, List.getElem_drop]
    congr 1
    omega
  rw [h2, h4]
  rfl

private lemma pair_add_one_self_mem_language_seqS (a : ZMod 3) :
    [a + 1, a] ∈ oneSidedLanguageOfLength seqS 2 := by
  obtain ⟨k, hk⟩ := mem_oneSidedLanguageOfLength_seqS_one a
  refine mem_oneSidedLanguageOfLength_iff.mpr ⟨4 * (4 * k) + 3, ?_⟩
  have h4a : seqS (4 * k) = a := by
    have h0 := seqS_four_mul_add_lt (n := k) (j := 0) (by norm_num)
    simpa [hk] using h0
  have h4b : seqS (4 * k + 1) = a := by
    have h1 := seqS_four_mul_add_lt (n := k) (j := 1) (by norm_num)
    simpa [hk] using h1
  have h8 : infSlice seqS (4 * (4 * k)) 8 = [a, a, a, a + 1, a, a, a, a + 1] := by
    have hs := infSlice_seqS_pow_four_mul_two 1 (4 * k)
    rw [pow_one, show 2 * 4 = 8 by norm_num, h4a, h4b, UniformMorphism.iterWord_one,
      wordBlock_sigmaMorphism] at hs
    exact hs
  have h2 : infSlice seqS (4 * (4 * k) + 3) 2 =
      ((infSlice seqS (4 * (4 * k)) 8).drop 3).take 2 := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    rw [length_infSlice] at hj
    simp only [getElem_infSlice, List.getElem_take, List.getElem_drop]
    congr 1
    omega
  rw [h2, h8]
  rfl

/-- **All pairs of letters occur in `seqS`**: every word `[x, y]` of
length `2` over `ZMod 3` belongs to `oneSidedLanguageOfLength seqS 2`. -/
theorem mem_oneSidedLanguageOfLength_seqS_two (x y : ZMod 3) :
    [x, y] ∈ oneSidedLanguageOfLength seqS 2 := by
  have h21 : (2 + 1 : ZMod 3) = 0 := by decide
  rcases eq_zero_or_one_or_two x with rfl | rfl | rfl <;>
    rcases eq_zero_or_one_or_two y with rfl | rfl | rfl
  · exact pair_self_mem_language_seqS 0
  · exact pair_self_add_one_mem_language_seqS 0
  · have h := pair_add_one_self_mem_language_seqS 2
    rwa [h21] at h
  · exact pair_add_one_self_mem_language_seqS 0
  · exact pair_self_mem_language_seqS 1
  · exact pair_self_add_one_mem_language_seqS 1
  · have h := pair_self_add_one_mem_language_seqS 2
    rwa [h21] at h
  · exact pair_add_one_self_mem_language_seqS 1
  · exact pair_self_mem_language_seqS 2

/-- **`seqB` is `2`-automatic**: since `seqS` is the fixed point of a
`4`-uniform morphism and `seqB` is a letter-to-letter coding of `seqS`, `seqB` is `4`-automatic and
therefore `2`-automatic (`4 = 2^2`). -/
theorem isAutomatic_two_seqB : IsAutomatic 2 seqB := by
  have hs4 : IsAutomatic 4 seqS := by
    rw [seqS_eq_fixedPoint]
    exact sigmaMorphism.isAutomatic_fixedPoint 0
  have hb4 : IsAutomatic 4 seqB :=
    hs4.map fun a : ZMod 3 ↦ if a = 0 then (1 : Fin 2) else 0
  exact (isAutomatic_pow_iff (k := 2) (m := 2) (by norm_num) (by norm_num)).mp hb4

end MorphismAndAutomaticity

/-! ### 3. Letter Counts `N_m`, Recurrence, Matrix Powers, and Range `g(m)` -/

section LetterCounts

/-- The letter count `N_m(a) = |σ^m(0)|_a` for `m : ℕ` and `a : ZMod 3`. -/
def countN (m : ℕ) (a : ZMod 3) : ℕ :=
  (sigmaMorphism.iterWord 0 m).count a

/-- Definitional unfolding of `countN`. -/
theorem countN_def (m : ℕ) (a : ZMod 3) :
    countN m a = (sigmaMorphism.iterWord 0 m).count a :=
  rfl

/-- At `m = 0`, `N_0(a) = 1` for `a = 0` and `0` otherwise. -/
@[simp, grind =]
theorem countN_zero (a : ZMod 3) : countN 0 a = if a = 0 then 1 else 0 := by
  rw [countN_def, UniformMorphism.iterWord_zero]
  rcases eq_zero_or_one_or_two a with rfl | rfl | rfl <;> decide

/-- Translation equivariance of `sigmaMorphism` on iterated words:
`σ^m(x + a)` is the letterwise `+ a` shift of `σ^m(x)`. -/
theorem iterWord_sigmaMorphism_add (x a : ZMod 3) (m : ℕ) :
    sigmaMorphism.iterWord (x + a) m = (sigmaMorphism.iterWord x m).map (· + a) := by
  have hexp : ∀ w : List (ZMod 3),
      sigmaMorphism.expandWord (w.map (· + a)) = (sigmaMorphism.expandWord w).map (· + a) := by
    intro w
    induction w with
    | nil => simp
    | cons y u ih =>
      simp only [List.map_cons, UniformMorphism.expandWord_cons, ih, wordBlock_sigmaMorphism,
        List.map_append, List.map_nil]
      congr 1
      ring_nf
  induction m with
  | zero => simp
  | succ m ih =>
    rw [UniformMorphism.iterWord_succ, ih, hexp, ← UniformMorphism.iterWord_succ]

/-- For every `a : ZMod 3` and `m : ℕ`, `σ^m(a)` is the letterwise `+ a` shift of `σ^m(0)`. -/
theorem iterWord_sigmaMorphism_eq_map_add (a : ZMod 3) (m : ℕ) :
    sigmaMorphism.iterWord a m = (sigmaMorphism.iterWord 0 m).map (· + a) := by
  simpa using iterWord_sigmaMorphism_add 0 a m

private lemma count_map_add_zmod3 (w : List (ZMod 3)) (a b : ZMod 3) :
    (w.map (· + a)).count b = w.count (b - a) := by
  induction w with
  | nil => simp
  | cons y u ih =>
    have hiff : y + a = b ↔ y = b - a :=
      ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    simp only [List.map_cons, List.count_cons, ih, beq_iff_eq, hiff]

/-- Number of occurrences of `b : ZMod 3` in `σ^m(a)` equals `N_m(b - a)`. -/
theorem count_iterWord_sigmaMorphism (a b : ZMod 3) (m : ℕ) :
    (sigmaMorphism.iterWord a m).count b = countN m (b - a) := by
  rw [iterWord_sigmaMorphism_eq_map_add, count_map_add_zmod3, countN_def]

private lemma count_expandWord_sigmaMorphism (w : List (ZMod 3)) (a : ZMod 3) :
    (sigmaMorphism.expandWord w).count a = 3 * w.count a + w.count (a - 1) := by
  induction w with
  | nil => simp
  | cons x u ih =>
    rw [UniformMorphism.expandWord_cons, List.count_append, ih, wordBlock_sigmaMorphism]
    have hblock : ([x, x, x, x + 1] : List (ZMod 3)).count a =
        3 * (if x = a then 1 else 0) + (if x = a - 1 then 1 else 0) := by
      rcases eq_zero_or_one_or_two x with rfl | rfl | rfl <;>
        rcases eq_zero_or_one_or_two a with rfl | rfl | rfl <;> decide
    have hcons1 : (x :: u).count a = u.count a + if x = a then 1 else 0 := by
      simp only [List.count_cons, beq_iff_eq]
    have hcons2 : (x :: u).count (a - 1) = u.count (a - 1) + if x = a - 1 then 1 else 0 := by
      simp only [List.count_cons, beq_iff_eq]
    rw [hblock, hcons1, hcons2]
    ring

/-- **Cyclic letter-count recurrence**:
`N_{m+1}(a) = 3 * N_m(a) + N_m(a - 1)` for all `m : ℕ` and `a : ZMod 3`. -/
theorem countN_succ (m : ℕ) (a : ZMod 3) :
    countN (m + 1) a = 3 * countN m a + countN m (a - 1) := by
  rw [countN_def, UniformMorphism.iterWord_succ, count_expandWord_sigmaMorphism,
    countN_def, countN_def]

private lemma countN_step_triple {m a b c : ℕ}
    (h0 : countN m 0 = a) (h1 : countN m 1 = b) (h2 : countN m 2 = c) :
    countN (m + 1) 0 = 3 * a + c ∧ countN (m + 1) 1 = 3 * b + a ∧
      countN (m + 1) 2 = 3 * c + b := by
  have hs0 : (0 : ZMod 3) - 1 = 2 := by decide
  have hs1 : (1 : ZMod 3) - 1 = 0 := by decide
  have hs2 : (2 : ZMod 3) - 1 = 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [countN_succ, hs0, h0, h2]
  · rw [countN_succ, hs1, h1, h0]
  · rw [countN_succ, hs2, h2, h1]

/-- Small values of `countN` at `m = 1` and `m = 2` (in particular `N_2(0) = 9`). -/
theorem countN_one_and_two :
    (countN 1 0 = 3 ∧ countN 1 1 = 1 ∧ countN 1 2 = 0) ∧
      (countN 2 0 = 9 ∧ countN 2 1 = 6 ∧ countN 2 2 = 1) := by
  have h00 : countN 0 0 = 1 := by simp
  have h01 : countN 0 1 = 0 := by rw [countN_zero]; decide
  have h02 : countN 0 2 = 0 := by rw [countN_zero]; decide
  obtain ⟨h10, h11, h12⟩ := countN_step_triple h00 h01 h02
  obtain ⟨h20, h21, h22⟩ := countN_step_triple h10 h11 h12
  exact ⟨⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩⟩

/-- Sum of letter counts across `ZMod 3` equals `4^m`. -/
theorem sum_countN (m : ℕ) : ∑ a : ZMod 3, countN m a = 4 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [countN_succ, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hshift : (∑ a : ZMod 3, countN m (a - 1)) = ∑ a : ZMod 3, countN m a :=
      Fintype.sum_equiv (Equiv.subRight 1) _ _ fun _ ↦ rfl
    rw [hshift, ih, pow_succ]
    ring

/-- First-column matrix power representation: `(M_σ^m *ᵥ e_0) a = N_m(a)`. -/
theorem sigmaMatrix_pow_mulVec_eq_countN (m : ℕ) (a : ZMod 3) :
    ((sigmaMatrix ^ m) *ᵥ fun b : ZMod 3 ↦ if b = 0 then 1 else 0) a = countN m a := by
  induction m generalizing a with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, countN_zero]
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    change (∑ j : ZMod 3, sigmaMatrix a j *
      ((sigmaMatrix ^ m) *ᵥ fun b : ZMod 3 ↦ if b = 0 then 1 else 0) j) = countN (m + 1) a
    simp_rw [ih, sigmaMatrix_apply_eq]
    rw [sum_zmod3, countN_succ]
    have h01 : (0 : ZMod 3) ≠ 1 := by decide
    have h02 : (0 : ZMod 3) ≠ 2 := by decide
    have h12 : (1 : ZMod 3) ≠ 2 := by decide
    have h21 : (2 + 1 : ZMod 3) = 0 := by decide
    have hsub0 : (0 : ZMod 3) - 1 = 2 := by decide
    have hsub1 : (1 : ZMod 3) - 1 = 0 := by decide
    have hsub2 : (2 : ZMod 3) - 1 = 1 := by decide
    rcases eq_zero_or_one_or_two a with rfl | rfl | rfl <;>
      simp only [h01, h01.symm, h02, h02.symm, h12, h12.symm, h21, hsub0, hsub1, hsub2,
        ite_true, ite_false, zero_add, one_add_one_eq_two] <;>
      ring

/-- The range `g(m) = max_a N_m(a) - min_a N_m(a)`. -/
def countRange (m : ℕ) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (countN m) -
    Finset.univ.inf' Finset.univ_nonempty (countN m)

/-- Definitional unfolding of `countRange`. -/
theorem countRange_def (m : ℕ) :
    countRange m =
      Finset.univ.sup' Finset.univ_nonempty (countN m) -
        Finset.univ.inf' Finset.univ_nonempty (countN m) :=
  rfl

/-- Lower bound between the minimum and maximum of `countN m`. -/
theorem min_countN_le_max_countN (m : ℕ) :
    Finset.univ.inf' Finset.univ_nonempty (countN m) ≤
      Finset.univ.sup' Finset.univ_nonempty (countN m) :=
  (Finset.inf'_le (countN m) (Finset.mem_univ (0 : ZMod 3))).trans
    (Finset.le_sup' (countN m) (Finset.mem_univ (0 : ZMod 3)))

private lemma countRange_of_triple {m a b c : ℕ}
    (h0 : countN m 0 = a) (h1 : countN m 1 = b) (h2 : countN m 2 = c) :
    countRange m = max (max a b) c - min (min a b) c := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty (countN m) = max (max a b) c := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun x _ ↦ ?_
      rcases eq_zero_or_one_or_two x with rfl | rfl | rfl <;> omega
    · have s0 := Finset.le_sup' (countN m) (Finset.mem_univ (0 : ZMod 3))
      have s1 := Finset.le_sup' (countN m) (Finset.mem_univ (1 : ZMod 3))
      have s2 := Finset.le_sup' (countN m) (Finset.mem_univ (2 : ZMod 3))
      omega
  have hinf : Finset.univ.inf' Finset.univ_nonempty (countN m) = min (min a b) c := by
    apply le_antisymm
    · have i0 := Finset.inf'_le (countN m) (Finset.mem_univ (0 : ZMod 3))
      have i1 := Finset.inf'_le (countN m) (Finset.mem_univ (1 : ZMod 3))
      have i2 := Finset.inf'_le (countN m) (Finset.mem_univ (2 : ZMod 3))
      omega
    · refine Finset.le_inf' _ _ fun x _ ↦ ?_
      rcases eq_zero_or_one_or_two x with rfl | rfl | rfl <;> omega
  rw [countRange_def, hsup, hinf]

private lemma countN_step_triple_val {m a b c a' b' c' : ℕ}
    (h0 : countN m 0 = a) (h1 : countN m 1 = b) (h2 : countN m 2 = c)
    (ha : a' = 3 * a + c) (hb : b' = 3 * b + a) (hc : c' = 3 * c + b) :
    countN (m + 1) 0 = a' ∧ countN (m + 1) 1 = b' ∧ countN (m + 1) 2 = c' := by
  obtain ⟨h0', h1', h2'⟩ := countN_step_triple h0 h1 h2
  exact ⟨h0'.trans ha.symm, h1'.trans hb.symm, h2'.trans hc.symm⟩

/-- Initial values of the range sequence `g(m)` for `0 ≤ m ≤ 5`: `1, 3, 8, 19, 55, 149`. -/
theorem countRange_small :
    countRange 0 = 1 ∧ countRange 1 = 3 ∧ countRange 2 = 8 ∧
      countRange 3 = 19 ∧ countRange 4 = 55 ∧ countRange 5 = 149 := by
  have h00 : countN 0 0 = 1 := by simp
  have h01 : countN 0 1 = 0 := by rw [countN_zero]; decide
  have h02 : countN 0 2 = 0 := by rw [countN_zero]; decide
  obtain ⟨h10, h11, h12⟩ := countN_step_triple_val h00 h01 h02 rfl rfl rfl
  obtain ⟨h20, h21, h22⟩ := countN_step_triple_val h10 h11 h12 rfl rfl rfl
  obtain ⟨h30, h31, h32⟩ := countN_step_triple_val h20 h21 h22 rfl rfl rfl
  obtain ⟨h40, h41, h42⟩ := countN_step_triple_val h30 h31 h32 rfl rfl rfl
  obtain ⟨h50, h51, h52⟩ := countN_step_triple_val h40 h41 h42 rfl rfl rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [countRange_of_triple h00 h01 h02]; decide
  · rw [countRange_of_triple h10 h11 h12]; decide
  · rw [countRange_of_triple h20 h21 h22]; decide
  · rw [countRange_of_triple h30 h31 h32]; decide
  · rw [countRange_of_triple h40 h41 h42]; decide
  · rw [countRange_of_triple h50 h51 h52]; decide

end LetterCounts

end Papers.arxiv_2610_03837

end
