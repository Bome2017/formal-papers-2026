module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomonori Kouya,
"Ozaki Scheme II Is Fast on CPUs Too: Multiple-Precision Matrix Multiplication on Intel AMX-INT8
and Arm SVE2-i8mm", arXiv:2609.27831 (2026-08-19), https://arxiv.org/abs/2609.27831.
Original paper copyright (c) 2026 Tomonori Kouya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or licensor is implied.
See README.md. -/

public import PaperLib.Data.Int.ResidueSystem
public import PaperLib.NumericalAnalysis.FloatingPoint.ExactInteger
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.WithBot

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Five-Stage Ozaki Scheme II Pipeline, Tutorial RNS Example, and GEMM Count Formulas

This module formalizes under standard Lean axioms the core algorithmic operators, shared-exponent
conventions, worked residue-number-system (RNS) example, and GEMM count formulas for Ozaki Scheme II
multiple-precision matrix multiplication:

1. **Internal significand width and MPFR shared exponents**:
   - `Papers.arxiv_2609_27831.ozakiDefaultGuardBits` (`16`) and
     `Papers.arxiv_2609_27831.ozakiInternalWidth` (`t = p + g + ⌈log₂ K⌉`), with concrete
     evaluation `ozakiInternalWidth p 16 4096 = p + 28` and power-of-two domination bounds.
   - `Papers.arxiv_2609_27831.mpfrExp` following MPFR's strict upper-binade convention
     `2 ^ (mpfrExp x - 1) ≤ |x| < 2 ^ mpfrExp x` for `x ≠ 0`, together with row and column shared
     exponents `Papers.arxiv_2609_27831.rowSharedExp` and
     `Papers.arxiv_2609_27831.colSharedExp` satisfying unconditional entry bounds
     `|A i k| < 2 ^ rowSharedExp A i` and `|B k j| < 2 ^ colSharedExp B j`.
2. **Five-stage Ozaki Scheme II matrix multiplication pipeline**:
   - Stage 1 (`quantizeRow`, `quantizeCol`, `exactIntMatMul`, `unroundedRescale`): shared-exponent
     integerization to `t`-bit signed integer matrices and exact integer matrix multiplication.
   - Stage 2 (`residueMatrix`): entrywise symmetric centered reduction into `(-m / 2, m / 2]`.
   - Stages 3 & 4 (`crtReconstructMatrix`, `crtReconstructCorrectedMatrix`): per-modulus matrix
     products and direct Chinese Remainder Theorem (CRT) signed reconstruction, including the
     approximate-quotient corrected formulation.
   - Stage 5 (`rescaleAndRound`, `ozakiIIGemm`, `ozakiIIGemmDefault`): power-of-two rescaling and
     IEEE-754 precision-`p` round-to-nearest projection onto `FloatingPoint.IsBinaryFloat p`.
3. **Worked tutorial RNS inner-product example**:
   - Concrete vectors `tutorialVecA = ![9, -7, 5]`, `tutorialVecB = ![8, 6, -4]`, and pairwise
     coprime moduli `tutorialModuli = ![5, 7, 9]` (`P = 315`), verifying every centered residue row,
     modular inner product, direct CRT recovery of `10`, and end-to-end `ozakiIIGemmDefault` output.
4. **Ozaki Scheme I vs Ozaki Scheme II GEMM count formulas**:
   - Triangular slice-pair count `ozakiIGemmCount s = s * (s + 1) / 2` (`ozakiIGemmCount 53 = 1431`)
     and hybrid one-limb/two-limb Karatsuba AMX-INT8 count `ozakiIIAmxGemmCount`.

## Main declarations

- `Papers.arxiv_2609_27831.ozakiDefaultGuardBits`,
  `Papers.arxiv_2609_27831.ozakiInternalWidth`, `Papers.arxiv_2609_27831.mpfrExp`,
  `Papers.arxiv_2609_27831.rowSharedExp`, `Papers.arxiv_2609_27831.colSharedExp`.
- `Papers.arxiv_2609_27831.quantizeRow`, `Papers.arxiv_2609_27831.quantizeCol`,
  `Papers.arxiv_2609_27831.exactIntMatMul`, `Papers.arxiv_2609_27831.unroundedRescale`,
  `Papers.arxiv_2609_27831.residueMatrix`, `Papers.arxiv_2609_27831.crtReconstructMatrix`,
  `Papers.arxiv_2609_27831.crtReconstructCorrectedMatrix`,
  `Papers.arxiv_2609_27831.rescaleAndRound`, `Papers.arxiv_2609_27831.ozakiIIGemm`,
  `Papers.arxiv_2609_27831.ozakiIIGemmDefault`.
- `Papers.arxiv_2609_27831.tutorialVecA`, `Papers.arxiv_2609_27831.tutorialVecB`,
  `Papers.arxiv_2609_27831.tutorialModuli`.
- `Papers.arxiv_2609_27831.ozakiIGemmCount`,
  `Papers.arxiv_2609_27831.amxOneLimbModuliCap`,
  `Papers.arxiv_2609_27831.ozakiIIAmxGemmCount`.

## Source correspondence

- : `tutorialVecA`, `tutorialVecB`, `tutorialModuli`,
  `tutorialModuli_pairwise_coprime`, `rnsProd_tutorialModuli`, `tutorialVecA_centeredRem_5`,
  `tutorialVecB_centeredRem_5`, `tutorialVecA_centeredRem_7`, `tutorialVecB_centeredRem_7`,
  `tutorialVecA_centeredRem_9`, `tutorialVecB_centeredRem_9`, `directCrtSigned_tutorial_reduced`,
  `directCrtSigned_tutorial_unreduced`, `ozakiIIGemmDefault_tutorial_eq`.
- , , : `ozakiInternalWidth`,
  `mpfrExp`, `rowSharedExp`, `colSharedExp`, `quantizeRow`, `quantizeCol`, `exactIntMatMul`,
  `unroundedRescale`, `residueMatrix`, `crtReconstructMatrix`, `crtReconstructCorrectedMatrix`,
  `rescaleAndRound`, `ozakiIIGemm`, `ozakiIIGemmDefault`, `isBinaryFloat_ozakiIIGemm`.
- , : `ozakiIGemmCount`, `two_mul_ozakiIGemmCount`,
  `ozakiIGemmCount_53`, `amxOneLimbModuliCap`, `ozakiIIAmxGemmCount`,
  `ozakiIIAmxGemmCount_table_values`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27831

open PaperLib

/-- Symmetric centered remainder modulo `m`, mapping `x : ℤ` to `(x : ZMod m).valMinAbs`. -/
abbrev _root_.Int.centeredRem (x : ℤ) (m : ℕ) : ℤ := (x : ZMod m).valMinAbs

/-! ### 1. Internal significand width and MPFR shared exponents -/

section SharedExponents

/-- Default guard-bit count `g = 16` used in Ozaki Scheme II integerization. -/
def ozakiDefaultGuardBits : ℕ := 16
theorem ozakiDefaultGuardBits_def : ozakiDefaultGuardBits = 16 := by rfl

/-- Internal integerized significand width `t = p + g + ⌈log₂ K⌉` for target precision `p`,
guard bits `g`, and inner dimension `K`. -/
def ozakiInternalWidth (p g K : ℕ) : ℕ := p + g + Nat.clog 2 K
theorem ozakiInternalWidth_def (p g K : ℕ) :
    ozakiInternalWidth p g K = p + g + Nat.clog 2 K := by rfl

@[simp, grind =] theorem ozakiInternalWidth_zero_right (p g : ℕ) :
    ozakiInternalWidth p g 0 = p + g := by simp [ozakiInternalWidth]

@[simp, grind =] theorem ozakiInternalWidth_one_right (p g : ℕ) :
    ozakiInternalWidth p g 1 = p + g := by simp [ozakiInternalWidth]

/-- On an exact power-of-two inner dimension `K = 2 ^ k`, `ozakiInternalWidth p g (2 ^ k)` equals
`p + g + k`. -/
theorem ozakiInternalWidth_two_pow (p g k : ℕ) :
    ozakiInternalWidth p g (2 ^ k) = p + g + k := by
  rw [ozakiInternalWidth_def, Nat.clog_pow _ _ (by norm_num : 1 < 2)]

/-- At `g = 16` and `K = 4096 = 2 ^ 12`, the internal significand width is `p + 28`. -/
@[simp] theorem ozakiInternalWidth_16_4096 (p : ℕ) : ozakiInternalWidth p 16 4096 = p + 28 := by
  have h4096 : (4096 : ℕ) = 2 ^ 12 := by norm_num
  rw [h4096, ozakiInternalWidth_two_pow]

@[simp] theorem ozakiInternalWidth_default_4096 (p : ℕ) :
    ozakiInternalWidth p ozakiDefaultGuardBits 4096 = p + 28 := by
  rw [ozakiDefaultGuardBits_def, ozakiInternalWidth_16_4096]

/-- `ozakiInternalWidth p g K` is always at least `p + g`. -/
theorem le_ozakiInternalWidth (p g K : ℕ) : p + g ≤ ozakiInternalWidth p g K :=
  Nat.le_add_right (p + g) (Nat.clog 2 K)

/-- Power-of-two domination of the inner dimension: `K * 2 ^ (p + g) ≤ 2 ^ ozakiInternalWidth p g K`
for every `K`. -/
theorem mul_two_pow_le_two_pow_ozakiInternalWidth (p g K : ℕ) :
    K * 2 ^ (p + g) ≤ 2 ^ ozakiInternalWidth p g K := by
  rcases eq_zero_or_pos K with rfl | _
  · simp
  · rw [ozakiInternalWidth_def, Nat.pow_add 2 (p + g), mul_comm]
    exact Nat.mul_le_mul_left (2 ^ (p + g)) (Nat.le_pow_clog (by norm_num : 1 < 2) K)

/-- MPFR floating-point exponent convention: `0` at `x = 0`, and `binadeExponent x + 1` for
`x ≠ 0`, so that `2 ^ (mpfrExp x - 1) ≤ |x| < 2 ^ mpfrExp x`. -/
noncomputable def mpfrExp (x : ℝ) : ℤ :=
  if x = 0 then 0 else FloatingPoint.binadeExponent x + 1
theorem mpfrExp_def (x : ℝ) :
    mpfrExp x = if x = 0 then 0 else FloatingPoint.binadeExponent x + 1 := by rfl

@[simp, grind =] theorem mpfrExp_zero : mpfrExp 0 = 0 := by simp [mpfrExp]
/-- Evaluation of `mpfrExp` on nonzero real numbers in terms of `FloatingPoint.binadeExponent`. -/
theorem mpfrExp_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    mpfrExp x = FloatingPoint.binadeExponent x + 1 := by simp [mpfrExp, hx]
@[simp, grind =] theorem mpfrExp_neg (x : ℝ) : mpfrExp (-x) = mpfrExp x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [mpfrExp_of_ne_zero (neg_ne_zero.mpr hx), mpfrExp_of_ne_zero hx,
      FloatingPoint.binadeExponent_neg]
@[simp, grind =] theorem mpfrExp_abs (x : ℝ) : mpfrExp |x| = mpfrExp x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [mpfrExp_of_ne_zero (abs_ne_zero.mpr hx), mpfrExp_of_ne_zero hx,
      FloatingPoint.binadeExponent_abs]
@[simp, grind =] theorem mpfrExp_one : mpfrExp 1 = 1 := by
  rw [mpfrExp_of_ne_zero one_ne_zero, FloatingPoint.binadeExponent_one, zero_add]
@[simp, grind =] theorem mpfrExp_zpow_two (k : ℤ) : mpfrExp ((2 : ℝ) ^ k) = k + 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [mpfrExp_of_ne_zero hpos.ne', FloatingPoint.binadeExponent_zpow_two]

/-- Scaling a nonzero real number by `2 ^ k` shifts `mpfrExp` by `k`. -/
theorem mpfrExp_mul_zpow_two {x : ℝ} (hx : x ≠ 0) (k : ℤ) :
    mpfrExp (x * (2 : ℝ) ^ k) = mpfrExp x + k := by
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [mpfrExp_of_ne_zero (mul_ne_zero hx hkpos.ne'), mpfrExp_of_ne_zero hx,
    FloatingPoint.binadeExponent_mul_zpow_two hx k]
  ring

/-- Two-sided MPFR binade bounds: for every `x ≠ 0`,
`2 ^ (mpfrExp x - 1) ≤ |x| ∧ |x| < 2 ^ mpfrExp x`. -/
theorem mpfrExp_bounds {x : ℝ} (hx : x ≠ 0) :
    (2 : ℝ) ^ (mpfrExp x - 1) ≤ |x| ∧ |x| < (2 : ℝ) ^ mpfrExp x := by
  rw [mpfrExp_of_ne_zero hx, add_sub_cancel_right]
  exact ⟨FloatingPoint.zpow_binadeExponent_le_abs hx,
    FloatingPoint.abs_lt_zpow_binadeExponent_add_one hx⟩

/-- Lower MPFR binade bound `2 ^ (mpfrExp x - 1) ≤ |x|` for `x ≠ 0`. -/
theorem zpow_mpfrExp_sub_one_le_abs {x : ℝ} (hx : x ≠ 0) :
    (2 : ℝ) ^ (mpfrExp x - 1) ≤ |x| := (mpfrExp_bounds hx).1

/-- Strict upper MPFR binade bound `|x| < 2 ^ mpfrExp x` for `x ≠ 0`. -/
theorem abs_lt_zpow_mpfrExp {x : ℝ} (hx : x ≠ 0) : |x| < (2 : ℝ) ^ mpfrExp x :=
  (mpfrExp_bounds hx).2

/-- Exact characterization of `mpfrExp` on nonzero reals. -/
theorem mpfrExp_eq_iff {x : ℝ} (hx : x ≠ 0) {e : ℤ} :
    mpfrExp x = e ↔ (2 : ℝ) ^ (e - 1) ≤ |x| ∧ |x| < (2 : ℝ) ^ e := by
  rw [mpfrExp_of_ne_zero hx, show FloatingPoint.binadeExponent x + 1 = e ↔
    FloatingPoint.binadeExponent x = e - 1 by omega, FloatingPoint.binadeExponent_eq_iff hx,
    sub_add_cancel]

/-- For `x ≠ 0`, `mpfrExp x ≤ e` holds if and only if `|x| < 2 ^ e`. -/
theorem mpfrExp_le_iff_abs_lt_zpow {x : ℝ} (hx : x ≠ 0) {e : ℤ} :
    mpfrExp x ≤ e ↔ |x| < (2 : ℝ) ^ e := by
  have h2gt : (1 : ℝ) < 2 := by norm_num
  refine ⟨fun he ↦ lt_of_lt_of_le (abs_lt_zpow_mpfrExp hx) (zpow_le_zpow_right₀ h2gt.le he),
    fun hlt ↦ ?_⟩
  have hexp := (zpow_lt_zpow_iff_right₀ h2gt).mp
    (lt_of_le_of_lt (zpow_mpfrExp_sub_one_le_abs hx) hlt)
  omega

/-- For every `x : ℝ` (including `x = 0`), if `x ≠ 0 → mpfrExp x ≤ e`, then `|x| < 2 ^ e`. -/
theorem abs_lt_zpow_of_mpfrExp_le {x : ℝ} {e : ℤ} (h : x ≠ 0 → mpfrExp x ≤ e) :
    |x| < (2 : ℝ) ^ e := by
  by_cases hx : x = 0
  · subst hx; rw [abs_zero]; positivity
  · exact (mpfrExp_le_iff_abs_lt_zpow hx).mp (h hx)

/-- For every `x : ℝ`, if `x ≠ 0 → mpfrExp x ≤ e`, then `|x| ≤ 2 ^ e`. -/
theorem abs_le_zpow_of_mpfrExp_le {x : ℝ} {e : ℤ} (h : x ≠ 0 → mpfrExp x ≤ e) :
    |x| ≤ (2 : ℝ) ^ e := (abs_lt_zpow_of_mpfrExp_le h).le

/-- If every nonzero entry in row `i` of `A` satisfies `mpfrExp (A i k) ≤ e`, then every entry in
row `i` satisfies `|A i k| < 2 ^ e`. -/
theorem abs_entry_lt_zpow_of_mpfrExp_le {I K : Type*} (A : Matrix I K ℝ) (i : I) {e : ℤ}
    (he : ∀ k, A i k ≠ 0 → mpfrExp (A i k) ≤ e) (k : K) : |A i k| < (2 : ℝ) ^ e :=
  abs_lt_zpow_of_mpfrExp_le (he k)

/-- If every nonzero entry in row `i` of `A` satisfies `mpfrExp (A i k) ≤ e`, then every entry in
row `i` satisfies `|A i k| ≤ 2 ^ e`. -/
theorem abs_entry_le_zpow_of_mpfrExp_le {I K : Type*} (A : Matrix I K ℝ) (i : I) {e : ℤ}
    (he : ∀ k, A i k ≠ 0 → mpfrExp (A i k) ≤ e) (k : K) : |A i k| ≤ (2 : ℝ) ^ e :=
  (abs_entry_lt_zpow_of_mpfrExp_le A i he k).le

/-- Shared row exponent `e_i = max_{k : A i k ≠ 0} mpfrExp (A i k)` for row `i` of `A`, defaulting
to `0` when row `i` is identically zero. -/
noncomputable def rowSharedExp {I K : Type*} [Fintype K] (A : Matrix I K ℝ) (i : I) : ℤ :=
  WithBot.unbotD 0
    ((Finset.univ : Finset K).sup fun k ↦
      if A i k = 0 then (⊥ : WithBot ℤ) else (mpfrExp (A i k) : WithBot ℤ))

theorem rowSharedExp_def {I K : Type*} [Fintype K] (A : Matrix I K ℝ) (i : I) :
    rowSharedExp A i =
      WithBot.unbotD 0 ((Finset.univ : Finset K).sup fun k ↦
        if A i k = 0 then (⊥ : WithBot ℤ) else (mpfrExp (A i k) : WithBot ℤ)) := by rfl

/-- Shared column exponent `f_j = max_{k : B k j ≠ 0} mpfrExp (B k j)` for column `j` of `B`,
defaulting to `0` when column `j` is identically zero. -/
noncomputable def colSharedExp {K J : Type*} [Fintype K] (B : Matrix K J ℝ) (j : J) : ℤ :=
  WithBot.unbotD 0
    ((Finset.univ : Finset K).sup fun k ↦
      if B k j = 0 then (⊥ : WithBot ℤ) else (mpfrExp (B k j) : WithBot ℤ))

theorem colSharedExp_def {K J : Type*} [Fintype K] (B : Matrix K J ℝ) (j : J) :
    colSharedExp B j =
      WithBot.unbotD 0 ((Finset.univ : Finset K).sup fun k ↦
        if B k j = 0 then (⊥ : WithBot ℤ) else (mpfrExp (B k j) : WithBot ℤ)) := by rfl

/-- `colSharedExp B j` agrees with `rowSharedExp` on `Matrix.transpose B`. -/
theorem colSharedExp_eq_rowSharedExp_transpose {K J : Type*} [Fintype K]
    (B : Matrix K J ℝ) (j : J) : colSharedExp B j = rowSharedExp (Matrix.transpose B) j := by rfl

/-- When row `i` of `A` is identically zero, `rowSharedExp A i = 0`. -/
theorem rowSharedExp_of_forall_eq_zero {I K : Type*} [Fintype K] {A : Matrix I K ℝ} {i : I}
    (h : ∀ k, A i k = 0) : rowSharedExp A i = 0 := by simp [rowSharedExp, h]

@[simp, grind =] theorem rowSharedExp_zero {I K : Type*} [Fintype K] (i : I) :
    rowSharedExp (0 : Matrix I K ℝ) i = 0 := rowSharedExp_of_forall_eq_zero fun _ ↦ rfl

@[simp, grind =] theorem rowSharedExp_neg {I K : Type*} [Fintype K] (A : Matrix I K ℝ) (i : I) :
    rowSharedExp (-A) i = rowSharedExp A i := by simp [rowSharedExp]

/-- Every nonzero entry in row `i` satisfies `mpfrExp (A i k) ≤ rowSharedExp A i`. -/
theorem mpfrExp_le_rowSharedExp {I K : Type*} [Fintype K] {A : Matrix I K ℝ} {i : I} {k : K}
    (hk : A i k ≠ 0) : mpfrExp (A i k) ≤ rowSharedExp A i := by
  rw [rowSharedExp_def]
  set f : K → WithBot ℤ := fun k' ↦
    if A i k' = 0 then (⊥ : WithBot ℤ) else (mpfrExp (A i k') : WithBot ℤ)
  have hle : (mpfrExp (A i k) : WithBot ℤ) ≤ Finset.univ.sup f := by
    simpa [f, hk] using Finset.le_sup (f := f) (Finset.mem_univ k)
  cases hs : Finset.univ.sup f using WithBot.recBotCoe with
  | bot => rw [hs] at hle; exact absurd hle (by simp)
  | coe val => rw [hs] at hle; simpa using hle

/-- Least-upper-bound property of `rowSharedExp` on nonzero rows. -/
theorem rowSharedExp_le_of_forall {I K : Type*} [Fintype K] {A : Matrix I K ℝ} {i : I} {e : ℤ}
    (hne : ∃ k, A i k ≠ 0) (he : ∀ k, A i k ≠ 0 → mpfrExp (A i k) ≤ e) :
    rowSharedExp A i ≤ e := by
  rcases hne with ⟨k₀, hk₀⟩
  rw [rowSharedExp_def]
  set f : K → WithBot ℤ := fun k' ↦
    if A i k' = 0 then (⊥ : WithBot ℤ) else (mpfrExp (A i k') : WithBot ℤ)
  have hlo : (mpfrExp (A i k₀) : WithBot ℤ) ≤ Finset.univ.sup f := by
    simpa [f, hk₀] using Finset.le_sup (f := f) (Finset.mem_univ k₀)
  have hhi : Finset.univ.sup f ≤ (e : WithBot ℤ) := by
    refine Finset.sup_le fun k _ ↦ ?_
    by_cases hk : A i k = 0
    · simp [f, hk]
    · simpa [f, hk] using he k hk
  cases hs : Finset.univ.sup f using WithBot.recBotCoe with
  | bot => rw [hs] at hlo; exact absurd hlo (by simp)
  | coe val => rw [hs] at hhi; simpa using hhi

/-- Every nonzero row attains `rowSharedExp A i` at some nonzero entry `A i k`. -/
theorem exists_mpfrExp_eq_rowSharedExp {I K : Type*} [Fintype K] {A : Matrix I K ℝ} {i : I}
    (hne : ∃ k, A i k ≠ 0) : ∃ k, A i k ≠ 0 ∧ mpfrExp (A i k) = rowSharedExp A i := by
  rcases hne with ⟨k₀, hk₀⟩
  set f : K → WithBot ℤ := fun k' ↦
    if A i k' = 0 then (⊥ : WithBot ℤ) else (mpfrExp (A i k') : WithBot ℤ)
  obtain ⟨k, _, hk_eq⟩ :=
    Finset.exists_mem_eq_sup Finset.univ ⟨k₀, Finset.mem_univ k₀⟩ f
  have hk_ne : A i k ≠ 0 := by
    intro hk0
    have hbot : Finset.univ.sup f = ⊥ := by simpa [f, hk0] using hk_eq
    have hlo : (mpfrExp (A i k₀) : WithBot ℤ) ≤ Finset.univ.sup f := by
      simpa [f, hk₀] using Finset.le_sup (f := f) (Finset.mem_univ k₀)
    rw [hbot] at hlo
    exact absurd hlo (by simp)
  refine ⟨k, hk_ne, ?_⟩
  rw [rowSharedExp_def]
  change mpfrExp (A i k) = WithBot.unbotD 0 (Finset.univ.sup f)
  rw [hk_eq]
  simp [f, hk_ne]

/-- Strict entrywise upper bound `|A i k| < 2 ^ rowSharedExp A i` for every entry of `A`. -/
theorem abs_entry_lt_zpow_rowSharedExp {I K : Type*} [Fintype K]
    (A : Matrix I K ℝ) (i : I) (k : K) : |A i k| < (2 : ℝ) ^ rowSharedExp A i :=
  abs_entry_lt_zpow_of_mpfrExp_le A i (fun _ hk ↦ mpfrExp_le_rowSharedExp hk) k

/-- Entrywise upper bound `|A i k| ≤ 2 ^ rowSharedExp A i` for every entry of `A`. -/
theorem abs_entry_le_zpow_rowSharedExp {I K : Type*} [Fintype K]
    (A : Matrix I K ℝ) (i : I) (k : K) : |A i k| ≤ (2 : ℝ) ^ rowSharedExp A i :=
  (abs_entry_lt_zpow_rowSharedExp A i k).le

/-- When column `j` of `B` is identically zero, `colSharedExp B j = 0`. -/
theorem colSharedExp_of_forall_eq_zero {K J : Type*} [Fintype K] {B : Matrix K J ℝ} {j : J}
    (h : ∀ k, B k j = 0) : colSharedExp B j = 0 :=
  rowSharedExp_of_forall_eq_zero (A := Matrix.transpose B) h

@[simp, grind =] theorem colSharedExp_zero {K J : Type*} [Fintype K] (j : J) :
    colSharedExp (0 : Matrix K J ℝ) j = 0 := colSharedExp_of_forall_eq_zero fun _ ↦ rfl

@[simp, grind =] theorem colSharedExp_neg {K J : Type*} [Fintype K] (B : Matrix K J ℝ) (j : J) :
    colSharedExp (-B) j = colSharedExp B j := by simp [colSharedExp]

/-- Every nonzero entry in column `j` satisfies `mpfrExp (B k j) ≤ colSharedExp B j`. -/
theorem mpfrExp_le_colSharedExp {K J : Type*} [Fintype K] {B : Matrix K J ℝ} {k : K} {j : J}
    (hk : B k j ≠ 0) : mpfrExp (B k j) ≤ colSharedExp B j :=
  mpfrExp_le_rowSharedExp (A := Matrix.transpose B) (i := j) (k := k) hk

/-- Least-upper-bound property of `colSharedExp` on nonzero columns. -/
theorem colSharedExp_le_of_forall {K J : Type*} [Fintype K] {B : Matrix K J ℝ} {j : J} {f : ℤ}
    (hne : ∃ k, B k j ≠ 0) (hf : ∀ k, B k j ≠ 0 → mpfrExp (B k j) ≤ f) :
    colSharedExp B j ≤ f :=
  rowSharedExp_le_of_forall (A := Matrix.transpose B) hne hf

/-- Every nonzero column attains `colSharedExp B j` at some nonzero entry `B k j`. -/
theorem exists_mpfrExp_eq_colSharedExp {K J : Type*} [Fintype K] {B : Matrix K J ℝ} {j : J}
    (hne : ∃ k, B k j ≠ 0) : ∃ k, B k j ≠ 0 ∧ mpfrExp (B k j) = colSharedExp B j :=
  exists_mpfrExp_eq_rowSharedExp (A := Matrix.transpose B) hne

/-- Strict entrywise upper bound `|B k j| < 2 ^ colSharedExp B j` for every entry of `B`. -/
theorem abs_entry_lt_zpow_colSharedExp {K J : Type*} [Fintype K]
    (B : Matrix K J ℝ) (k : K) (j : J) : |B k j| < (2 : ℝ) ^ colSharedExp B j :=
  abs_entry_lt_zpow_rowSharedExp (Matrix.transpose B) j k

/-- Entrywise upper bound `|B k j| ≤ 2 ^ colSharedExp B j` for every entry of `B`. -/
theorem abs_entry_le_zpow_colSharedExp {K J : Type*} [Fintype K]
    (B : Matrix K J ℝ) (k : K) (j : J) : |B k j| ≤ (2 : ℝ) ^ colSharedExp B j :=
  (abs_entry_lt_zpow_colSharedExp B k j).le

end SharedExponents

/-! ### 2. Stage (1): Shared-exponent integerization and exact integer product -/

section StageOne

/-- Stage (1a): row-wise shared-exponent integerization `â_{ik} = roundEven (A i k * 2 ^ (t - e i))`
mapping a real matrix `A` to a signed integer matrix. -/
noncomputable def quantizeRow {I K : Type*} (t : ℕ) (e : I → ℤ) (A : Matrix I K ℝ) :
    Matrix I K ℤ :=
  Matrix.of fun i k ↦ FloatingPoint.intQuantize t (e i) (A i k)
theorem quantizeRow_def {I K : Type*} (t : ℕ) (e : I → ℤ) (A : Matrix I K ℝ) :
    quantizeRow t e A = Matrix.of fun i k ↦ FloatingPoint.intQuantize t (e i) (A i k) := by rfl
@[simp, grind =] theorem quantizeRow_apply {I K : Type*} (t : ℕ) (e : I → ℤ) (A : Matrix I K ℝ)
    (i : I) (k : K) : quantizeRow t e A i k = FloatingPoint.intQuantize t (e i) (A i k) := by rfl
@[simp, grind =] theorem quantizeRow_zero {I K : Type*} (t : ℕ) (e : I → ℤ) :
    quantizeRow t e (0 : Matrix I K ℝ) = 0 := by ext i k; simp
@[simp, grind =] theorem quantizeRow_neg {I K : Type*} (t : ℕ) (e : I → ℤ) (A : Matrix I K ℝ) :
    quantizeRow t e (-A) = -quantizeRow t e A := by ext i k; simp

/-- Stage (1b): column-wise shared-exponent integerization
`b̂_{kj} = roundEven (B k j * 2 ^ (t - f j))` mapping a real matrix `B` to a signed integer
matrix. -/
noncomputable def quantizeCol {K J : Type*} (t : ℕ) (f : J → ℤ) (B : Matrix K J ℝ) :
    Matrix K J ℤ :=
  Matrix.of fun k j ↦ FloatingPoint.intQuantize t (f j) (B k j)
theorem quantizeCol_def {K J : Type*} (t : ℕ) (f : J → ℤ) (B : Matrix K J ℝ) :
    quantizeCol t f B = Matrix.of fun k j ↦ FloatingPoint.intQuantize t (f j) (B k j) := by rfl
@[simp, grind =] theorem quantizeCol_apply {K J : Type*} (t : ℕ) (f : J → ℤ) (B : Matrix K J ℝ)
    (k : K) (j : J) : quantizeCol t f B k j = FloatingPoint.intQuantize t (f j) (B k j) := by rfl
@[simp, grind =] theorem quantizeCol_zero {K J : Type*} (t : ℕ) (f : J → ℤ) :
    quantizeCol t f (0 : Matrix K J ℝ) = 0 := by ext k j; simp
@[simp, grind =] theorem quantizeCol_neg {K J : Type*} (t : ℕ) (f : J → ℤ) (B : Matrix K J ℝ) :
    quantizeCol t f (-B) = -quantizeCol t f B := by ext k j; simp

/-- Transposing `quantizeCol t f B` agrees with `quantizeRow t f (Matrix.transpose B)`. -/
theorem transpose_quantizeCol {K J : Type*} (t : ℕ) (f : J → ℤ) (B : Matrix K J ℝ) :
    Matrix.transpose (quantizeCol t f B) = quantizeRow t f (Matrix.transpose B) := by rfl

/-- Entrywise `natAbs` bound `(quantizeRow t e A i k).natAbs ≤ 2 ^ t` under `|A i k| ≤ 2 ^ e i`. -/
theorem natAbs_quantizeRow_le {I K : Type*} {t : ℕ} {e : I → ℤ} {A : Matrix I K ℝ} {i : I} {k : K}
    (h : |A i k| ≤ (2 : ℝ) ^ e i) : (quantizeRow t e A i k).natAbs ≤ 2 ^ t := by
  rw [quantizeRow_apply]; exact FloatingPoint.natAbs_intQuantize_le h

/-- Entrywise real magnitude bound `|(quantizeRow t e A i k : ℝ)| ≤ 2 ^ t` under
`|A i k| ≤ 2 ^ e i`. -/
theorem abs_quantizeRow_le {I K : Type*} {t : ℕ} {e : I → ℤ} {A : Matrix I K ℝ} {i : I} {k : K}
    (h : |A i k| ≤ (2 : ℝ) ^ e i) : |(quantizeRow t e A i k : ℝ)| ≤ (2 : ℝ) ^ t := by
  rw [quantizeRow_apply]; exact FloatingPoint.abs_intQuantize_le h

/-- Unconditional `2 ^ t` bound on `quantizeRow` with `e := rowSharedExp A` for every real matrix
`A`. -/
theorem natAbs_quantizeRow_rowSharedExp_le {I K : Type*} [Fintype K] (t : ℕ)
    (A : Matrix I K ℝ) (i : I) (k : K) :
    (quantizeRow t (rowSharedExp A) A i k).natAbs ≤ 2 ^ t :=
  natAbs_quantizeRow_le (abs_entry_le_zpow_rowSharedExp A i k)

/-- Entrywise `natAbs` bound `(quantizeCol t f B k j).natAbs ≤ 2 ^ t` under `|B k j| ≤ 2 ^ f j`. -/
theorem natAbs_quantizeCol_le {K J : Type*} {t : ℕ} {f : J → ℤ} {B : Matrix K J ℝ} {k : K} {j : J}
    (h : |B k j| ≤ (2 : ℝ) ^ f j) : (quantizeCol t f B k j).natAbs ≤ 2 ^ t := by
  rw [quantizeCol_apply]; exact FloatingPoint.natAbs_intQuantize_le h

/-- Entrywise real magnitude bound `|(quantizeCol t f B k j : ℝ)| ≤ 2 ^ t` under
`|B k j| ≤ 2 ^ f j`. -/
theorem abs_quantizeCol_le {K J : Type*} {t : ℕ} {f : J → ℤ} {B : Matrix K J ℝ} {k : K} {j : J}
    (h : |B k j| ≤ (2 : ℝ) ^ f j) : |(quantizeCol t f B k j : ℝ)| ≤ (2 : ℝ) ^ t := by
  rw [quantizeCol_apply]; exact FloatingPoint.abs_intQuantize_le h

/-- Unconditional `2 ^ t` bound on `quantizeCol` with `f := colSharedExp B` for every real matrix
`B`. -/
theorem natAbs_quantizeCol_colSharedExp_le {K J : Type*} [Fintype K] (t : ℕ)
    (B : Matrix K J ℝ) (k : K) (j : J) :
    (quantizeCol t (colSharedExp B) B k j).natAbs ≤ 2 ^ t :=
  natAbs_quantizeCol_le (abs_entry_le_zpow_colSharedExp B k j)

/-- Exact integer matrix product `Ĉ = quantizeRow t e A * quantizeCol t f B` of the shared-exponent
quantized input matrices. -/
noncomputable def exactIntMatMul {I K J : Type*} [Fintype K] (t : ℕ) (e : I → ℤ) (f : J → ℤ)
    (A : Matrix I K ℝ) (B : Matrix K J ℝ) : Matrix I J ℤ :=
  quantizeRow t e A * quantizeCol t f B

theorem exactIntMatMul_def {I K J : Type*} [Fintype K] (t : ℕ) (e : I → ℤ) (f : J → ℤ)
    (A : Matrix I K ℝ) (B : Matrix K J ℝ) :
    exactIntMatMul t e f A B = quantizeRow t e A * quantizeCol t f B := by rfl

@[simp, grind =] theorem exactIntMatMul_apply {I K J : Type*} [Fintype K] (t : ℕ) (e : I → ℤ)
    (f : J → ℤ) (A : Matrix I K ℝ) (B : Matrix K J ℝ) (i : I) (j : J) :
    exactIntMatMul t e f A B i j =
      ∑ k : K, FloatingPoint.intQuantize t (e i) (A i k) *
        FloatingPoint.intQuantize t (f j) (B k j) := by
  simp [exactIntMatMul, Matrix.mul_apply]

private lemma natAbs_sum_le_sum_natAbs {ι : Type*} (s : Finset ι) (g : ι → ℤ) :
    (∑ k ∈ s, g k).natAbs ≤ ∑ k ∈ s, (g k).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

/-- Entrywise `natAbs` bound `(exactIntMatMul t e f A B i j).natAbs ≤ card K * 2 ^ (2 * t)` whenever
row `i` of `A` is bounded by `2 ^ e i` and column `j` of `B` is bounded by `2 ^ f j`. -/
theorem natAbs_exactIntMatMul_le {I K J : Type*} [Fintype K] {t : ℕ} {e : I → ℤ} {f : J → ℤ}
    {A : Matrix I K ℝ} {B : Matrix K J ℝ} {i : I} {j : J}
    (ha : ∀ k, |A i k| ≤ (2 : ℝ) ^ e i) (hb : ∀ k, |B k j| ≤ (2 : ℝ) ^ f j) :
    (exactIntMatMul t e f A B i j).natAbs ≤ Fintype.card K * 2 ^ (2 * t) := by
  rw [exactIntMatMul_apply]
  calc (∑ k : K, FloatingPoint.intQuantize t (e i) (A i k) *
          FloatingPoint.intQuantize t (f j) (B k j)).natAbs
      ≤ ∑ k : K, (FloatingPoint.intQuantize t (e i) (A i k) *
          FloatingPoint.intQuantize t (f j) (B k j)).natAbs := natAbs_sum_le_sum_natAbs _ _
    _ = ∑ k : K, (FloatingPoint.intQuantize t (e i) (A i k)).natAbs *
          (FloatingPoint.intQuantize t (f j) (B k j)).natAbs :=
        Finset.sum_congr rfl fun _ _ ↦ Int.natAbs_mul _ _
    _ ≤ ∑ _k : K, 2 ^ t * 2 ^ t := Finset.sum_le_sum fun k _ ↦
        Nat.mul_le_mul (FloatingPoint.natAbs_intQuantize_le (ha k))
          (FloatingPoint.natAbs_intQuantize_le (hb k))
    _ = Fintype.card K * 2 ^ (2 * t) := by simp [← pow_add, two_mul]

/-- Signed integer magnitude bound `|exactIntMatMul t e f A B i j| ≤ card K * 2 ^ (2 * t)`. -/
theorem abs_exactIntMatMul_le {I K J : Type*} [Fintype K] {t : ℕ} {e : I → ℤ} {f : J → ℤ}
    {A : Matrix I K ℝ} {B : Matrix K J ℝ} {i : I} {j : J}
    (ha : ∀ k, |A i k| ≤ (2 : ℝ) ^ e i) (hb : ∀ k, |B k j| ≤ (2 : ℝ) ^ f j) :
    |exactIntMatMul t e f A B i j| ≤ (Fintype.card K : ℤ) * 2 ^ (2 * t) := by
  have hcast : ((exactIntMatMul t e f A B i j).natAbs : ℤ) ≤
      ((Fintype.card K * 2 ^ (2 * t) : ℕ) : ℤ) := by
    exact_mod_cast natAbs_exactIntMatMul_le (t := t) ha hb
  rw [← Int.abs_eq_natAbs] at hcast
  push_cast at hcast
  exact hcast

/-- Unconditional signed integer bound on `exactIntMatMul` under canonical shared exponents
`rowSharedExp A` and `colSharedExp B`. -/
theorem abs_exactIntMatMul_sharedExp_le {I K J : Type*} [Fintype K] (t : ℕ)
    (A : Matrix I K ℝ) (B : Matrix K J ℝ) (i : I) (j : J) :
    |exactIntMatMul t (rowSharedExp A) (colSharedExp B) A B i j| ≤
      (Fintype.card K : ℤ) * 2 ^ (2 * t) :=
  abs_exactIntMatMul_le (abs_entry_le_zpow_rowSharedExp A i)
    (fun k ↦ abs_entry_le_zpow_colSharedExp B k j)

/-- Unrounded rescaled real matrix `c_{ij} = Ĉ_{ij} * 2 ^ (e_i + f_j - 2t)` prior to final
floating-point rounding. -/
noncomputable def unroundedRescale {I J : Type*} (t : ℕ) (e : I → ℤ) (f : J → ℤ)
    (Chat : Matrix I J ℤ) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ (Chat i j : ℝ) * (2 : ℝ) ^ (e i + f j - 2 * (t : ℤ))

theorem unroundedRescale_def {I J : Type*} (t : ℕ) (e : I → ℤ) (f : J → ℤ)
    (Chat : Matrix I J ℤ) : unroundedRescale t e f Chat =
      Matrix.of fun i j ↦ (Chat i j : ℝ) * (2 : ℝ) ^ (e i + f j - 2 * (t : ℤ)) := by rfl

@[simp, grind =] theorem unroundedRescale_apply {I J : Type*} (t : ℕ) (e : I → ℤ) (f : J → ℤ)
    (Chat : Matrix I J ℤ) (i : I) (j : J) :
    unroundedRescale t e f Chat i j =
      (Chat i j : ℝ) * (2 : ℝ) ^ (e i + f j - 2 * (t : ℤ)) := by rfl

@[simp, grind =] theorem unroundedRescale_zero {I J : Type*} (t : ℕ) (e : I → ℤ) (f : J → ℤ) :
    unroundedRescale t e f (0 : Matrix I J ℤ) = 0 := by ext i j; simp

@[simp, grind =] theorem unroundedRescale_neg {I J : Type*} (t : ℕ) (e : I → ℤ) (f : J → ℤ)
    (Chat : Matrix I J ℤ) :
    unroundedRescale t e f (-Chat) = -unroundedRescale t e f Chat := by ext i j; simp [neg_mul]

end StageOne

/-! ### 3. Stages (2)–(4): Centered residue matrices and direct CRT reconstruction -/

section ResidueAndCrt

/-- Stage (2): entrywise symmetric centered modulo reduction `M.map (Int.centeredRem · m)` mapping
an integer matrix into `(-m / 2, m / 2]`. -/
def residueMatrix {I K : Type*} (M : Matrix I K ℤ) (m : ℕ) : Matrix I K ℤ :=
  M.map (Int.centeredRem · m)
theorem residueMatrix_def {I K : Type*} (M : Matrix I K ℤ) (m : ℕ) :
    residueMatrix M m = M.map (Int.centeredRem · m) := by rfl
@[simp, grind =] theorem residueMatrix_apply {I K : Type*} (M : Matrix I K ℤ) (m : ℕ)
    (i : I) (k : K) : residueMatrix M m i k = Int.centeredRem (M i k) m := by rfl
@[simp, grind =] theorem residueMatrix_zero_mod {I K : Type*} (M : Matrix I K ℤ) :
    residueMatrix M 0 = M := by ext i k; rfl
@[simp, grind =] theorem residueMatrix_one_mod {I K : Type*} (M : Matrix I K ℤ) :
    residueMatrix M 1 = 0 := by
  ext i k; simp [Int.centeredRem, Subsingleton.elim (M i k : ZMod 1) 0]
@[simp, grind =] theorem residueMatrix_zero_matrix {I K : Type*} (m : ℕ) :
    residueMatrix (0 : Matrix I K ℤ) m = 0 := by ext i k; simp [Int.centeredRem]
@[simp, grind =] theorem residueMatrix_idem {I K : Type*} (M : Matrix I K ℤ) (m : ℕ) :
    residueMatrix (residueMatrix M m) m = residueMatrix M m := by
  ext i k; simp [Int.centeredRem]

/-- Entrywise modular congruence `residueMatrix M m i k ≡ M i k [ZMOD m]`. -/
theorem residueMatrix_modEq {I K : Type*} (M : Matrix I K ℤ) (m : ℕ) (i : I) (k : K) :
    residueMatrix M m i k ≡ M i k [ZMOD m] := by
  rw [residueMatrix_apply]; exact Int.valMinAbs_intCast_modEq (M i k) m

/-- Entrywise signed magnitude bound `|residueMatrix M m i k| ≤ m / 2` for `0 < m`. -/
theorem abs_residueMatrix_le {I K : Type*} (M : Matrix I K ℤ) {m : ℕ} (hm : 0 < m)
    (i : I) (k : K) : |residueMatrix M m i k| ≤ (m : ℤ) / 2 := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [residueMatrix_apply, Int.centeredRem, ZMod.valMinAbs_def_pos, abs_le]
  have hlt := ZMod.val_lt (M i k : ZMod m)
  split_ifs <;> omega

/-- Entrywise doubled signed bound `2 * |residueMatrix M m i k| ≤ m` for `0 < m`. -/
theorem two_mul_abs_residueMatrix_le {I K : Type*} (M : Matrix I K ℤ) {m : ℕ} (hm : 0 < m)
    (i : I) (k : K) : 2 * |residueMatrix M m i k| ≤ m := by
  have h := abs_residueMatrix_le M hm i k
  omega

/-- Entrywise `natAbs` bound `(residueMatrix M m i k).natAbs ≤ m / 2` for `0 < m`. -/
theorem natAbs_residueMatrix_le {I K : Type*} (M : Matrix I K ℤ) {m : ℕ} (hm : 0 < m)
    (i : I) (k : K) : (residueMatrix M m i k).natAbs ≤ m / 2 := by
  have h := abs_residueMatrix_le M hm i k
  rw [Int.abs_eq_natAbs] at h
  omega

/-- Entrywise doubled `natAbs` bound `2 * (residueMatrix M m i k).natAbs ≤ m` for `0 < m`. -/
theorem two_mul_natAbs_residueMatrix_le {I K : Type*} (M : Matrix I K ℤ) {m : ℕ} (hm : 0 < m)
    (i : I) (k : K) : 2 * (residueMatrix M m i k).natAbs ≤ m := by
  have h := two_mul_abs_residueMatrix_le M hm i k
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-- Stage (4): entrywise signed direct CRT reconstruction from per-modulus matrices
`Cmod : Fin L → Matrix I J ℤ` with respect to moduli `m : Fin L → ℕ`. -/
def crtReconstructMatrix {I J : Type*} {L : ℕ} (m : Fin L → ℕ)
    (Cmod : Fin L → Matrix I J ℤ) : Matrix I J ℤ :=
  Matrix.of fun i j ↦ Int.directCrtSigned m (fun ℓ ↦ Cmod ℓ i j)
theorem crtReconstructMatrix_def {I J : Type*} {L : ℕ} (m : Fin L → ℕ)
    (Cmod : Fin L → Matrix I J ℤ) : crtReconstructMatrix m Cmod =
      Matrix.of fun i j ↦ Int.directCrtSigned m (fun ℓ ↦ Cmod ℓ i j) := by rfl
@[simp, grind =] theorem crtReconstructMatrix_apply {I J : Type*} {L : ℕ} (m : Fin L → ℕ)
    (Cmod : Fin L → Matrix I J ℤ) (i : I) (j : J) :
    crtReconstructMatrix m Cmod i j = Int.directCrtSigned m (fun ℓ ↦ Cmod ℓ i j) := by rfl

/-- `crtReconstructMatrix` depends on each `Cmod ℓ i j` only modulo `m ℓ`. -/
theorem crtReconstructMatrix_congr_modEq {I J : Type*} {L : ℕ} (m : Fin L → ℕ)
    {Cmod₁ Cmod₂ : Fin L → Matrix I J ℤ} {i : I} {j : J}
    (h : ∀ ℓ, Cmod₁ ℓ i j ≡ Cmod₂ ℓ i j [ZMOD m ℓ]) :
    crtReconstructMatrix m Cmod₁ i j = crtReconstructMatrix m Cmod₂ i j := by
  simp only [crtReconstructMatrix_apply]
  unfold Int.directCrtSigned Int.directCrtRemExact Int.directCrtSum
  have hsum : (∑ ℓ : Fin L,
      ((Cmod₁ ℓ i j * (Int.rnsInvCofactor m ℓ : ℤ)) % (m ℓ : ℤ)) *
        (Int.rnsCofactor m ℓ : ℤ)) =
      ∑ ℓ : Fin L,
        ((Cmod₂ ℓ i j * (Int.rnsInvCofactor m ℓ : ℤ)) % (m ℓ : ℤ)) *
          (Int.rnsCofactor m ℓ : ℤ) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hmul : Cmod₁ ℓ i j * (Int.rnsInvCofactor m ℓ : ℤ) ≡
        Cmod₂ ℓ i j * (Int.rnsInvCofactor m ℓ : ℤ) [ZMOD m ℓ] := (h ℓ).mul_right _
    rw [Int.ModEq] at hmul
    rw [hmul]
  rw [hsum]

/-- Reducing per-modulus matrices via `residueMatrix · (m ℓ)` leaves `crtReconstructMatrix`
unchanged. -/
@[simp] theorem crtReconstructMatrix_residueMatrix {I J : Type*} {L : ℕ} (m : Fin L → ℕ)
    (Cmod : Fin L → Matrix I J ℤ) :
    crtReconstructMatrix m (fun ℓ ↦ residueMatrix (Cmod ℓ) (m ℓ)) =
      crtReconstructMatrix m Cmod := by
  ext i j
  exact crtReconstructMatrix_congr_modEq m fun ℓ ↦ residueMatrix_modEq (Cmod ℓ) (m ℓ) i j

/-- Stage (4, approximate-quotient variant): entrywise signed direct CRT reconstruction using
`Int.directCrtCorrected` with quotient estimates `αhat i j` followed by `Int.centeredRem` modulo
`Int.rnsProd m`. -/
def crtReconstructCorrectedMatrix {I J : Type*} {L : ℕ} (m : Fin L → ℕ)
    (Cmod : Fin L → Matrix I J ℤ) (αhat : I → J → ℤ) : Matrix I J ℤ :=
  Matrix.of fun i j ↦
    Int.centeredRem (Int.directCrtCorrected m (fun ℓ ↦ Cmod ℓ i j) (αhat i j)) (Int.rnsProd m)
theorem crtReconstructCorrectedMatrix_def {I J : Type*} {L : ℕ} (m : Fin L → ℕ)
    (Cmod : Fin L → Matrix I J ℤ) (αhat : I → J → ℤ) :
    crtReconstructCorrectedMatrix m Cmod αhat = Matrix.of fun i j ↦
      Int.centeredRem (Int.directCrtCorrected m (fun ℓ ↦ Cmod ℓ i j) (αhat i j))
        (Int.rnsProd m) := by rfl
@[simp, grind =] theorem crtReconstructCorrectedMatrix_apply {I J : Type*} {L : ℕ} (m : Fin L → ℕ)
    (Cmod : Fin L → Matrix I J ℤ) (αhat : I → J → ℤ) (i : I) (j : J) :
    crtReconstructCorrectedMatrix m Cmod αhat i j =
      Int.centeredRem (Int.directCrtCorrected m (fun ℓ ↦ Cmod ℓ i j) (αhat i j))
        (Int.rnsProd m) := by rfl

/-- Whenever each quotient estimate `αhat i j` is within `±1` of `Int.directCrtQuotExact`,
`crtReconstructCorrectedMatrix` agrees identically with `crtReconstructMatrix`. -/
theorem crtReconstructCorrectedMatrix_eq_crtReconstructMatrix {I J : Type*} {L : ℕ}
    {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) (Cmod : Fin L → Matrix I J ℤ) (αhat : I → J → ℤ)
    (hα : ∀ i j, |αhat i j - Int.directCrtQuotExact m (fun ℓ ↦ Cmod ℓ i j)| ≤ 1) :
    crtReconstructCorrectedMatrix m Cmod αhat = crtReconstructMatrix m Cmod := by
  ext i j
  rw [crtReconstructCorrectedMatrix_apply, crtReconstructMatrix_apply]
  unfold Int.directCrtSigned
  rw [Int.centeredRem, Int.directCrtCorrected_eq_directCrtRemExact hm _ (hα i j)]

/-- Exact recovery of an integer matrix product `Ahat * Bhat` by Stages (2)–(4) whenever `m`
consists of positive pairwise coprime moduli with `2 * |(Ahat * Bhat) i j| < Int.rnsProd m`. -/
theorem crtReconstructMatrix_residue_mul_eq {I K J : Type*} [Fintype K] {L : ℕ} {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (hcop : Pairwise fun i j ↦ Nat.Coprime (m i) (m j))
    (Ahat : Matrix I K ℤ) (Bhat : Matrix K J ℤ)
    (hbound : ∀ i j, 2 * |(Ahat * Bhat) i j| < Int.rnsProd m) :
    crtReconstructMatrix m
      (fun ℓ ↦ residueMatrix (residueMatrix Ahat (m ℓ) * residueMatrix Bhat (m ℓ)) (m ℓ)) =
      Ahat * Bhat := by
  rw [crtReconstructMatrix_residueMatrix]
  ext i j
  rw [crtReconstructMatrix_apply]
  simp_rw [residueMatrix_def, Int.centeredRem]
  exact Int.directCrtSigned_matrix_mul_valMinAbs hm hcop Ahat Bhat hbound i j

end ResidueAndCrt

/-! ### 4. Stage (5) and full five-stage Ozaki Scheme II pipeline -/

section FullPipeline

/-- Stage (5): power-of-two rescaling and IEEE-754 precision-`p` round-to-nearest-even projection
`rnBinade p (Ĉ_{ij} * 2 ^ (e_i + f_j - 2t))`. -/
noncomputable def rescaleAndRound {I J : Type*} (p t : ℕ) (e : I → ℤ) (f : J → ℤ)
    (Chat : Matrix I J ℤ) : Matrix I J ℝ :=
  Matrix.of fun i j ↦
    FloatingPoint.rnBinade p ((Chat i j : ℝ) * (2 : ℝ) ^ (e i + f j - 2 * (t : ℤ)))
theorem rescaleAndRound_def {I J : Type*} (p t : ℕ) (e : I → ℤ) (f : J → ℤ)
    (Chat : Matrix I J ℤ) : rescaleAndRound p t e f Chat = Matrix.of fun i j ↦
      FloatingPoint.rnBinade p ((Chat i j : ℝ) * (2 : ℝ) ^ (e i + f j - 2 * (t : ℤ))) := by rfl
@[simp, grind =] theorem rescaleAndRound_apply {I J : Type*} (p t : ℕ) (e : I → ℤ) (f : J → ℤ)
    (Chat : Matrix I J ℤ) (i : I) (j : J) : rescaleAndRound p t e f Chat i j =
      FloatingPoint.rnBinade p ((Chat i j : ℝ) * (2 : ℝ) ^ (e i + f j - 2 * (t : ℤ))) := by rfl
/-- `rescaleAndRound` is entrywise `FloatingPoint.rnBinade p` applied to `unroundedRescale`. -/
theorem rescaleAndRound_eq_map_unroundedRescale {I J : Type*} (p t : ℕ) (e : I → ℤ) (f : J → ℤ)
    (Chat : Matrix I J ℤ) :
    rescaleAndRound p t e f Chat = (unroundedRescale t e f Chat).map (FloatingPoint.rnBinade p) :=
  by rfl
@[simp, grind =] theorem rescaleAndRound_zero {I J : Type*} (p t : ℕ) (e : I → ℤ) (f : J → ℤ) :
    rescaleAndRound p t e f (0 : Matrix I J ℤ) = 0 := by ext i j; simp
@[simp, grind =] theorem rescaleAndRound_neg {I J : Type*} (p t : ℕ) (e : I → ℤ) (f : J → ℤ)
    (Chat : Matrix I J ℤ) :
    rescaleAndRound p t e f (-Chat) = -rescaleAndRound p t e f Chat := by ext i j; simp [neg_mul]

/-- Every entry of `rescaleAndRound p t e f Chat` lies on the precision-`p` binary floating-point
grid when `1 ≤ p`. -/
theorem isBinaryFloat_rescaleAndRound {I J : Type*} {p : ℕ} (hp : 1 ≤ p) (t : ℕ)
    (e : I → ℤ) (f : J → ℤ) (Chat : Matrix I J ℤ) (i : I) (j : J) :
    FloatingPoint.IsBinaryFloat p (rescaleAndRound p t e f Chat i j) := by
  rw [rescaleAndRound_apply]; exact FloatingPoint.isBinaryFloat_rnBinade hp _

/-- Full five-stage Ozaki Scheme II GEMM operator with explicit row/column shared exponents `e`
and `f`: (1) shared-exponent integerization, (2) centered residue matrices modulo each `m ℓ`,
(3) per-modulus matrix multiplication reduced modulo `m ℓ`, (4) direct signed CRT reconstruction,
and (5) rescaling and IEEE-754 precision-`p` rounding. -/
noncomputable def ozakiIIGemm {I K J : Type*} [Fintype K] (p t : ℕ) {L : ℕ} (m : Fin L → ℕ)
    (e : I → ℤ) (f : J → ℤ) (A : Matrix I K ℝ) (B : Matrix K J ℝ) : Matrix I J ℝ :=
  let Ahat := quantizeRow t e A
  let Bhat := quantizeCol t f B
  let Cmod : Fin L → Matrix I J ℤ :=
    fun ℓ ↦ residueMatrix (residueMatrix Ahat (m ℓ) * residueMatrix Bhat (m ℓ)) (m ℓ)
  rescaleAndRound p t e f (crtReconstructMatrix m Cmod)

theorem ozakiIIGemm_def {I K J : Type*} [Fintype K] (p t : ℕ) {L : ℕ} (m : Fin L → ℕ)
    (e : I → ℤ) (f : J → ℤ) (A : Matrix I K ℝ) (B : Matrix K J ℝ) :
    ozakiIIGemm p t m e f A B =
      rescaleAndRound p t e f (crtReconstructMatrix m fun ℓ ↦
        residueMatrix
          (residueMatrix (quantizeRow t e A) (m ℓ) * residueMatrix (quantizeCol t f B) (m ℓ))
          (m ℓ)) := by rfl

/-- Five-stage Ozaki Scheme II GEMM operator using the canonical MPFR shared exponents
`rowSharedExp A` and `colSharedExp B`. -/
noncomputable def ozakiIIGemmDefault {I K J : Type*} [Fintype K] (p t : ℕ) {L : ℕ}
    (m : Fin L → ℕ) (A : Matrix I K ℝ) (B : Matrix K J ℝ) : Matrix I J ℝ :=
  ozakiIIGemm p t m (rowSharedExp A) (colSharedExp B) A B

theorem ozakiIIGemmDefault_def {I K J : Type*} [Fintype K] (p t : ℕ) {L : ℕ}
    (m : Fin L → ℕ) (A : Matrix I K ℝ) (B : Matrix K J ℝ) :
    ozakiIIGemmDefault p t m A B =
      ozakiIIGemm p t m (rowSharedExp A) (colSharedExp B) A B := by rfl

/-- Every output entry of `ozakiIIGemm` lies in `FloatingPoint.IsBinaryFloat p` when `1 ≤ p`. -/
theorem isBinaryFloat_ozakiIIGemm {I K J : Type*} [Fintype K] {p : ℕ} (hp : 1 ≤ p) (t : ℕ)
    {L : ℕ} (m : Fin L → ℕ) (e : I → ℤ) (f : J → ℤ) (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    (i : I) (j : J) : FloatingPoint.IsBinaryFloat p (ozakiIIGemm p t m e f A B i j) := by
  rw [ozakiIIGemm_def]; exact isBinaryFloat_rescaleAndRound hp t e f _ i j

/-- Every output entry of `ozakiIIGemmDefault` lies in `FloatingPoint.IsBinaryFloat p` when
`1 ≤ p`. -/
theorem isBinaryFloat_ozakiIIGemmDefault {I K J : Type*} [Fintype K] {p : ℕ} (hp : 1 ≤ p) (t : ℕ)
    {L : ℕ} (m : Fin L → ℕ) (A : Matrix I K ℝ) (B : Matrix K J ℝ) (i : I) (j : J) :
    FloatingPoint.IsBinaryFloat p (ozakiIIGemmDefault p t m A B i j) := by
  rw [ozakiIIGemmDefault_def]; exact isBinaryFloat_ozakiIIGemm hp t m _ _ A B i j

end FullPipeline

/-! ### 5. Worked tutorial example (`![9, -7, 5]`, `![8, 6, -4]`, moduli `![5, 7, 9]`) -/

section TutorialExample

/-- First integer input vector `![9, -7, 5]` of the worked RNS inner-product example. -/
def tutorialVecA : Fin 3 → ℤ := ![9, -7, 5]
theorem tutorialVecA_def : tutorialVecA = ![9, -7, 5] := by rfl

/-- Second integer input vector `![8, 6, -4]` of the worked RNS inner-product example. -/
def tutorialVecB : Fin 3 → ℤ := ![8, 6, -4]
theorem tutorialVecB_def : tutorialVecB = ![8, 6, -4] := by rfl

/-- Three-modulus RNS tuple `![5, 7, 9]` of the worked tutorial example. -/
def tutorialModuli : Fin 3 → ℕ := ![5, 7, 9]
theorem tutorialModuli_def : tutorialModuli = ![5, 7, 9] := by rfl

/-- Every modulus in `tutorialModuli = ![5, 7, 9]` is strictly positive. -/
theorem tutorialModuli_pos : ∀ ℓ, 0 < tutorialModuli ℓ := by decide

/-- The moduli `![5, 7, 9]` are pairwise coprime. -/
theorem tutorialModuli_pairwise_coprime :
    Pairwise fun i j ↦ Nat.Coprime (tutorialModuli i) (tutorialModuli j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> revert hij <;> decide

/-- The modulus product of `tutorialModuli = ![5, 7, 9]` is `315`. -/
theorem rnsProd_tutorialModuli : Int.rnsProd tutorialModuli = 315 := by decide

/-- Centered residue vector of `tutorialVecA` modulo `5` (`ℓ = 0`) is `![-1, -2, 0]`. -/
theorem tutorialVecA_centeredRem_5 :
    (fun k ↦ Int.centeredRem (tutorialVecA k) (tutorialModuli 0)) = ![-1, -2, 0] := by
  ext k; fin_cases k <;> decide

/-- Centered residue vector of `tutorialVecB` modulo `5` (`ℓ = 0`) is `![-2, 1, 1]`. -/
theorem tutorialVecB_centeredRem_5 :
    (fun k ↦ Int.centeredRem (tutorialVecB k) (tutorialModuli 0)) = ![-2, 1, 1] := by
  ext k; fin_cases k <;> decide

/-- Modulo `5` (`ℓ = 0`), the centered residue inner product equals `0`. -/
theorem tutorial_residue_dot_5 :
    (∑ k : Fin 3, Int.centeredRem (tutorialVecA k) (tutorialModuli 0) *
      Int.centeredRem (tutorialVecB k) (tutorialModuli 0)) = 0 ∧
      Int.centeredRem 0 5 = 0 := by decide

/-- Centered residue vector of `tutorialVecA` modulo `7` (`ℓ = 1`) is `![2, 0, -2]`. -/
theorem tutorialVecA_centeredRem_7 :
    (fun k ↦ Int.centeredRem (tutorialVecA k) (tutorialModuli 1)) = ![2, 0, -2] := by
  ext k; fin_cases k <;> decide

/-- Centered residue vector of `tutorialVecB` modulo `7` (`ℓ = 1`) is `![1, -1, 3]`. -/
theorem tutorialVecB_centeredRem_7 :
    (fun k ↦ Int.centeredRem (tutorialVecB k) (tutorialModuli 1)) = ![1, -1, 3] := by
  ext k; fin_cases k <;> decide

/-- Modulo `7` (`ℓ = 1`), the centered residue dot product is `-4` (`≡ 3` mod `7`). -/
theorem tutorial_residue_dot_7 :
    (∑ k : Fin 3, Int.centeredRem (tutorialVecA k) (tutorialModuli 1) *
      Int.centeredRem (tutorialVecB k) (tutorialModuli 1)) = -4 ∧ (-4 : ℤ) % 7 = 3 := by decide

/-- Centered residue vector of `tutorialVecA` modulo `9` (`ℓ = 2`) is `![0, 2, -4]`. -/
theorem tutorialVecA_centeredRem_9 :
    (fun k ↦ Int.centeredRem (tutorialVecA k) (tutorialModuli 2)) = ![0, 2, -4] := by
  ext k; fin_cases k <;> decide

/-- Centered residue vector of `tutorialVecB` modulo `9` (`ℓ = 2`) is `![-1, -3, -4]`. -/
theorem tutorialVecB_centeredRem_9 :
    (fun k ↦ Int.centeredRem (tutorialVecB k) (tutorialModuli 2)) = ![-1, -3, -4] := by
  ext k; fin_cases k <;> decide

/-- Modulo `9` (`ℓ = 2`), the centered residue dot product is `10` (`≡ 1` mod `9`). -/
theorem tutorial_residue_dot_9 :
    (∑ k : Fin 3, Int.centeredRem (tutorialVecA k) (tutorialModuli 2) *
      Int.centeredRem (tutorialVecB k) (tutorialModuli 2)) = 10 ∧ (10 : ℤ) % 9 = 1 := by decide

/-- Exact integer inner product `9 * 8 + (-7) * 6 + 5 * (-4) = 10` with `2 * |10| < 315`. -/
theorem tutorial_dot_eq :
    (∑ k : Fin 3, tutorialVecA k * tutorialVecB k) = 10 ∧ 2 * |(10 : ℤ)| < 315 := by decide

/-- Signed direct CRT reconstruction from the reduced residue triple `![0, 3, 1]` recovers `10`. -/
theorem directCrtSigned_tutorial_reduced :
    Int.directCrtSigned tutorialModuli ![0, 3, 1] = 10 := by
  refine Int.directCrtSigned_eq_of_abs_lt_half tutorialModuli_pos tutorialModuli_pairwise_coprime
    (by rw [rnsProd_tutorialModuli]; decide) fun ℓ ↦ ?_
  fin_cases ℓ <;> decide

/-- Signed direct CRT reconstruction from the unreduced centered-residue dot products
`![0, -4, 10]` likewise recovers `10`. -/
theorem directCrtSigned_tutorial_unreduced :
    Int.directCrtSigned tutorialModuli ![0, -4, 10] = 10 := by
  refine Int.directCrtSigned_eq_of_abs_lt_half tutorialModuli_pos tutorialModuli_pairwise_coprime
    (by rw [rnsProd_tutorialModuli]; decide) fun ℓ ↦ ?_
  fin_cases ℓ <;> decide

private lemma mpfrExp_of_in_binade {x : ℝ} {e : ℤ} (hx : x ≠ 0)
    (hlo : (2 : ℝ) ^ (e - 1) ≤ |x|) (hhi : |x| < (2 : ℝ) ^ e) : mpfrExp x = e :=
  (mpfrExp_eq_iff hx).mpr ⟨hlo, hhi⟩

/-- End-to-end verification of the five-stage `ozakiIIGemmDefault` pipeline (automatic
`rowSharedExp`/`colSharedExp`, integerization, centered RNS GEMMs, direct CRT reconstruction, and
IEEE-754 binary64 rescaling) on the tutorial vectors `![9, -7, 5]` and `![8, 6, -4]`. -/
theorem ozakiIIGemmDefault_tutorial_eq :
    ozakiIIGemmDefault 53 4 tutorialModuli
      (Matrix.of fun (_ : Fin 1) k ↦ (tutorialVecA k : ℝ))
      (Matrix.of fun k (_ : Fin 1) ↦ (tutorialVecB k : ℝ)) 0 0 = 10 := by
  set A : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ k ↦ (tutorialVecA k : ℝ)
  set B : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun k _ ↦ (tutorialVecB k : ℝ)
  have hExpA0 : mpfrExp (A 0 0) = 4 :=
    mpfrExp_of_in_binade (by simp [A, tutorialVecA]) (by simp [A, tutorialVecA]; norm_num)
      (by simp [A, tutorialVecA]; norm_num)
  have heA : rowSharedExp A 0 = 4 := by
    refine le_antisymm (rowSharedExp_le_of_forall ⟨0, by simp [A, tutorialVecA]⟩ fun k hk ↦ ?_)
      (hExpA0 ▸ mpfrExp_le_rowSharedExp (A := A) (i := 0) (k := 0) (by simp [A, tutorialVecA]))
    rw [mpfrExp_le_iff_abs_lt_zpow hk]
    rcases k with ⟨_ | _ | _ | k, hlt⟩
    · simp [A, tutorialVecA]; norm_num
    · simp [A, tutorialVecA]; norm_num
    · simp [A, tutorialVecA]; norm_num
    · omega
  have hExpB0 : mpfrExp (B 0 0) = 4 :=
    mpfrExp_of_in_binade (by simp [B, tutorialVecB]) (by simp [B, tutorialVecB]; norm_num)
      (by simp [B, tutorialVecB]; norm_num)
  have hfB : colSharedExp B 0 = 4 := by
    refine le_antisymm (colSharedExp_le_of_forall ⟨0, by simp [B, tutorialVecB]⟩ fun k hk ↦ ?_)
      (hExpB0 ▸ mpfrExp_le_colSharedExp (B := B) (k := 0) (j := 0) (by simp [B, tutorialVecB]))
    rw [mpfrExp_le_iff_abs_lt_zpow hk]
    rcases k with ⟨_ | _ | _ | k, hlt⟩
    · simp [B, tutorialVecB]; norm_num
    · simp [B, tutorialVecB]; norm_num
    · simp [B, tutorialVecB]; norm_num
    · omega
  have hqA : quantizeRow 4 (rowSharedExp A) A = Matrix.of fun _ k ↦ tutorialVecA k := by
    ext i k; rw [Subsingleton.elim i 0]; simp [A, heA, FloatingPoint.intQuantize_def]
  have hqB : quantizeCol 4 (colSharedExp B) B = Matrix.of fun k _ ↦ tutorialVecB k := by
    ext k j; rw [Subsingleton.elim j 0]; simp [B, hfB, FloatingPoint.intQuantize_def]
  have hprod : ((Matrix.of fun (_ : Fin 1) k ↦ tutorialVecA k) *
      (Matrix.of fun k (_ : Fin 1) ↦ tutorialVecB k)) 0 0 = 10 := by
    simp [Matrix.mul_apply, Fin.sum_univ_three, tutorialVecA, tutorialVecB]
  have hcrt : crtReconstructMatrix tutorialModuli
      (fun ℓ ↦ residueMatrix
        (residueMatrix (quantizeRow 4 (rowSharedExp A) A) (tutorialModuli ℓ) *
          residueMatrix (quantizeCol 4 (colSharedExp B) B) (tutorialModuli ℓ))
        (tutorialModuli ℓ)) 0 0 = 10 := by
    rw [hqA, hqB, crtReconstructMatrix_residue_mul_eq tutorialModuli_pos
      tutorialModuli_pairwise_coprime _ _ (fun i j ↦ by
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hprod, rnsProd_tutorialModuli]
        decide), hprod]
  rw [ozakiIIGemmDefault_def, ozakiIIGemm_def, rescaleAndRound_apply, hcrt, heA, hfB]
  norm_num
  simpa using FloatingPoint.rnBinade_intCast_of_natAbs_le_two_pow (p := 53) (z := 10)
    (by omega) (by norm_num)

end TutorialExample

/-! ### 6. Ozaki Scheme I vs Ozaki Scheme II GEMM count formulas -/

section GemmCounts

/-- Number of low-precision GEMMs `s * (s + 1) / 2` required by Ozaki Scheme I with `s` significand
slices under triangular truncation. -/
def ozakiIGemmCount (s : ℕ) : ℕ := s * (s + 1) / 2
theorem ozakiIGemmCount_def (s : ℕ) : ozakiIGemmCount s = s * (s + 1) / 2 := by rfl

@[simp, grind =] theorem ozakiIGemmCount_zero : ozakiIGemmCount 0 = 0 := by rfl
@[simp, grind =] theorem ozakiIGemmCount_one : ozakiIGemmCount 1 = 1 := by rfl

/-- Exact doubling identity `2 * ozakiIGemmCount s = s * (s + 1)` for every slice count `s`. -/
theorem two_mul_ozakiIGemmCount (s : ℕ) : 2 * ozakiIGemmCount s = s * (s + 1) := by
  rw [ozakiIGemmCount_def]
  exact Nat.mul_div_cancel' (Nat.even_iff.mp (Nat.even_mul_succ_self s) |> Nat.dvd_of_mod_eq_zero)

/-- Step recurrence `ozakiIGemmCount (s + 1) = ozakiIGemmCount s + (s + 1)`. -/
theorem ozakiIGemmCount_succ (s : ℕ) :
    ozakiIGemmCount (s + 1) = ozakiIGemmCount s + (s + 1) := by
  have h1 := two_mul_ozakiIGemmCount (s + 1)
  have h2 := two_mul_ozakiIGemmCount s
  have hmul : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by ring
  omega

/-- `ozakiIGemmCount` is monotone in the slice count `s`. -/
theorem ozakiIGemmCount_mono : Monotone ozakiIGemmCount :=
  monotone_nat_of_le_succ fun s ↦ by rw [ozakiIGemmCount_succ]; omega

/-- At `53` slices (`p = 1024` bits, `K = 4096`), Ozaki Scheme I requires `1431` DGEMMs. -/
@[simp] theorem ozakiIGemmCount_53 : ozakiIGemmCount 53 = 1431 := by decide

/-- Capacity `54` of pairwise coprime prime-power moduli `≤ 255` fitting in a single signed byte
for one-limb INT8 accumulation. -/
def amxOneLimbModuliCap : ℕ := 54
theorem amxOneLimbModuliCap_def : amxOneLimbModuliCap = 54 := by rfl

/-- Hybrid INT8 GEMM count for `L` moduli given one-limb capacity `oneLimbCap`: `1` GEMM per
one-limb modulus up to `oneLimbCap`, plus `3` Karatsuba GEMMs per additional two-limb modulus. -/
def ozakiIIAmxGemmCount (oneLimbCap L : ℕ) : ℕ := min L oneLimbCap + 3 * (L - oneLimbCap)
theorem ozakiIIAmxGemmCount_def (oneLimbCap L : ℕ) :
    ozakiIIAmxGemmCount oneLimbCap L = min L oneLimbCap + 3 * (L - oneLimbCap) := by rfl

@[simp, grind =] theorem ozakiIIAmxGemmCount_zero_right (oneLimbCap : ℕ) :
    ozakiIIAmxGemmCount oneLimbCap 0 = 0 := by simp [ozakiIIAmxGemmCount]

/-- In the pure one-limb regime `L ≤ oneLimbCap`, each modulus costs exactly one INT8 GEMM. -/
theorem ozakiIIAmxGemmCount_of_le {oneLimbCap L : ℕ} (h : L ≤ oneLimbCap) :
    ozakiIIAmxGemmCount oneLimbCap L = L := by
  rw [ozakiIIAmxGemmCount_def, Nat.min_eq_left h, Nat.sub_eq_zero_of_le h]; omega

/-- In the hybrid two-limb regime `oneLimbCap ≤ L`, the total INT8 GEMM count is
`oneLimbCap + 3 * (L - oneLimbCap)`. -/
theorem ozakiIIAmxGemmCount_of_ge {oneLimbCap L : ℕ} (h : oneLimbCap ≤ L) :
    ozakiIIAmxGemmCount oneLimbCap L = oneLimbCap + 3 * (L - oneLimbCap) := by
  rw [ozakiIIAmxGemmCount_def, Nat.min_eq_right h]

/-- Linear sandwich bounds `L ≤ ozakiIIAmxGemmCount oneLimbCap L ≤ 3 * L` for all `L`. -/
theorem ozakiIIAmxGemmCount_bounds (oneLimbCap L : ℕ) :
    L ≤ ozakiIIAmxGemmCount oneLimbCap L ∧ ozakiIIAmxGemmCount oneLimbCap L ≤ 3 * L := by
  rw [ozakiIIAmxGemmCount_def]; omega

/-- `ozakiIIAmxGemmCount oneLimbCap` is monotone in the modulus count `L`. -/
theorem ozakiIIAmxGemmCount_mono (oneLimbCap : ℕ) :
    Monotone (ozakiIIAmxGemmCount oneLimbCap) := fun _ _ _ ↦ by
  simp only [ozakiIIAmxGemmCount_def]; omega

/-- Exact verification of the AMX-INT8 GEMM counts across all eight precision configurations
(`L ∈ {24, 39, 42, 64, 70, 107, 181, 329}` at `oneLimbCap = 54`), including `435` INT8 GEMMs vs
`1431` Ozaki-I DGEMMs at `p = 1024`. -/
theorem ozakiIIAmxGemmCount_table_values :
    ozakiIIAmxGemmCount amxOneLimbModuliCap 24 = 24 ∧
      ozakiIIAmxGemmCount amxOneLimbModuliCap 39 = 39 ∧
      ozakiIIAmxGemmCount amxOneLimbModuliCap 42 = 42 ∧
      ozakiIIAmxGemmCount amxOneLimbModuliCap 64 = 84 ∧
      ozakiIIAmxGemmCount amxOneLimbModuliCap 70 = 102 ∧
      ozakiIIAmxGemmCount amxOneLimbModuliCap 107 = 213 ∧
      ozakiIIAmxGemmCount amxOneLimbModuliCap 181 = 435 ∧
      ozakiIIAmxGemmCount amxOneLimbModuliCap 329 = 879 ∧
      ozakiIIAmxGemmCount amxOneLimbModuliCap 181 < ozakiIGemmCount 53 := by decide

end GemmCounts

end Papers.arxiv_2609_27831
