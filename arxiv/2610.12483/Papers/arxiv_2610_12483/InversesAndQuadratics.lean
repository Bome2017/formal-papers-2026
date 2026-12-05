module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Jesús Bermejo Valdés, "Complex
   slices, inverses, and deformations of a three-dimensional real algebra", arXiv:2610.12483,
   https://arxiv.org/abs/2610.12483. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2610_12483.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Sided Inverses, One-Sided Zero Divisors, and Quadratic Equations in `𝒜`

Formalizes Sections 5 and 6 of `arXiv:2610.12483` for the three-dimensional real unital
nonassociative algebra `AlgA ℝ`:

- Characterization and uniqueness of two-sided inverses (`IsTwoSidedInv`,
  `exists_twoSidedInv_iff`, `twoSidedInv_unique`), together with the explicit inverse formulas on
  the three complex slices (`isTwoSidedInv_sliceI`, `isTwoSidedInv_sliceJ`,
  `isTwoSidedInv_sliceK`) and the failure of cancellation for two-sided invertible elements
  (`elemI_twoSidedInv_and_zero_divisor`).
- Left and right zero-divisor loci governed by the multiplication-operator determinants
  `deltaL` and `deltaR` (`exists_right_annihilator_iff`, `exists_left_annihilator_iff`).
- Complete classification of one-sided inverses, singular affine inverse lines, and cancellation
  (`exists_right_inverse_iff`, `right_inverse_of_deltaL_ne_zero`, `exists_left_inverse_iff`,
  `left_inverse_of_deltaR_ne_zero`, `left_cancel_iff`, `right_cancel_iff`, and Table 1).
- Quadratic equations in `AlgA ℝ`: idempotents (`idempotent_iff`), square-zero elements
  (`sq_eq_zero_iff`), and the six square roots of `-1` (`sq_eq_neg_one_iff`).

## Source correspondence

- `three_dimensional_lie_admissible_algebra.tex`
  (`arXiv:2610.12483`):
  - , , ,  —
    `IsTwoSidedInv`, `exists_twoSidedInv_iff`, `twoSidedInv_unique`, `isTwoSidedInv_sliceI`,
    `isTwoSidedInv_sliceJ`, `isTwoSidedInv_sliceK`
  - Remark 5.2 — `elemI_twoSidedInv_and_zero_divisor`
  - , ,  —
    `deltaL`, `deltaR`, `exists_right_annihilator_iff`, `exists_left_annihilator_iff`
  - Remark 5.4 — `remark_distinct_one_sided_inverses`
  -  — `exists_right_inverse_iff`, `right_inverse_of_deltaL_ne_zero`,
    `exists_left_inverse_iff`, `left_inverse_of_deltaR_ne_zero`, `left_cancel_iff`,
    `right_cancel_iff`
  -  — `elemI_right_inv_iff`, `elemI_left_inv_iff`,
    `elemJ_right_inv_iff`, `elemJ_left_inv_iff`, `elemK_right_inv_iff`, `elemK_left_inv_iff`,
    `oneSubElemJ_right_inv_iff`, `oneSubElemJ_left_inv_iff`, `oneSubElemI_right_inv_iff`,
    `oneSubElemI_left_inv_iff`
  - ,  — `sq_formula`, `idempotent_iff`,
    `sq_eq_zero_iff`
  - ,  — `sq_eq_neg_one_iff`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_12483

section PrivateHelpers

private def swapIJ {R : Type*} (x : AlgA R) : AlgA R :=
  ⟨x.re, x.imJ, x.imI⟩

private theorem swapIJ_swapIJ {R : Type*} (x : AlgA R) : swapIJ (swapIJ x) = x := by
  ext <;> rfl

private theorem swapIJ_eq_zero_iff {R : Type*} [Zero R] (x : AlgA R) :
    swapIJ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext
    · change (swapIJ x).re = (0 : AlgA R).re
      exact congrArg AlgA.re h
    · change (swapIJ x).imJ = (0 : AlgA R).imJ
      exact congrArg AlgA.imJ h
    · change (swapIJ x).imI = (0 : AlgA R).imI
      exact congrArg AlgA.imI h
  · rintro rfl
    ext <;> rfl

private theorem swapIJ_zero {R : Type*} [Zero R] :
    swapIJ (0 : AlgA R) = 0 := by
  ext <;> rfl

private theorem swapIJ_one {R : Type*} [Zero R] [One R] :
    swapIJ (1 : AlgA R) = 1 := by
  ext <;> rfl

private theorem swapIJ_add {R : Type*} [Add R] (x y : AlgA R) :
    swapIJ (x + y) = swapIJ x + swapIJ y := by
  ext <;> rfl

private theorem swapIJ_sub {R : Type*} [Sub R] (x y : AlgA R) :
    swapIJ (x - y) = swapIJ x - swapIJ y := by
  ext <;> rfl

private theorem swapIJ_neg {R : Type*} [Neg R] (x : AlgA R) :
    swapIJ (-x) = -swapIJ x := by
  ext <;> rfl

private theorem swapIJ_smul {R : Type*} [CommRing R] (r : R) (x : AlgA R) :
    swapIJ (r • x) = r • swapIJ x := by
  ext <;> rfl

private theorem swapIJ_mul_swapIJ {R : Type*} [CommRing R] (x y : AlgA R) :
    swapIJ (swapIJ x * swapIJ y) = y * x := by
  ext <;> simp [swapIJ] <;> ring

private theorem swapIJ_elemI {R : Type*} [Zero R] [One R] :
    swapIJ (AlgA.elemI : AlgA R) = AlgA.elemJ := by
  ext <;> simp [swapIJ]

private theorem swapIJ_elemJ {R : Type*} [Zero R] [One R] :
    swapIJ (AlgA.elemJ : AlgA R) = AlgA.elemI := by
  ext <;> simp [swapIJ]

private theorem swapIJ_elemK {R : Type*} [AddZeroClass R] [One R] :
    swapIJ (AlgA.elemK : AlgA R) = AlgA.elemK := by
  ext <;> simp [swapIJ]

private theorem sum_sq_ne_zero_of_or {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 + b ^ 2 ≠ 0 := by
  intro heq
  rcases h with ha | hb
  · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    linarith [sq_nonneg b]
  · have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    linarith [sq_nonneg a]

private theorem sliceK_norm_ne_zero_of_or {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 + a * b + 2 * b ^ 2 ≠ 0 := by
  intro heq
  have hsq : (a + b / 2) ^ 2 + (7 / 4 : ℝ) * b ^ 2 = 0 := by
    linarith
  have hb : b = 0 := by
    nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]
  rcases h with ha | hb'
  · apply ha
    subst hb
    nlinarith
  · exact hb' hb

private def adjLCol1 (x : AlgA ℝ) : AlgA ℝ :=
  ⟨x.re * (x.re + x.imJ), -x.re * x.imI, x.imJ * (x.imI - x.re - x.imJ)⟩

end PrivateHelpers

/-! ### Section 5: Two-sided inverses and one-sided zero divisors -/

/-- `y` is a two-sided inverse of `x` in `AlgA ℝ` when `x * y = 1` and `y * x = 1`
(Section 5). -/
def IsTwoSidedInv (x y : AlgA ℝ) : Prop :=
  x * y = 1 ∧ y * x = 1

theorem isTwoSidedInv_def (x y : AlgA ℝ) :
    IsTwoSidedInv x y ↔ x * y = 1 ∧ y * x = 1 :=
  Iff.rfl

@[simp]
theorem isTwoSidedInv_iff (x y : AlgA ℝ) :
    IsTwoSidedInv x y ↔ x * y = 1 ∧ y * x = 1 :=
  Iff.rfl

/-- Explicit two-sided inverse formula on the complex slice `ℂ_i` (Theorem 5.1, `eq:inv-i`). -/
theorem isTwoSidedInv_sliceI (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) :
    IsTwoSidedInv (a • (1 : AlgA ℝ) + b • AlgA.elemI)
      ((a ^ 2 + b ^ 2)⁻¹ • (a • (1 : AlgA ℝ) - b • AlgA.elemI)) := by
  rw [isTwoSidedInv_iff]
  constructor <;>
  · ext <;> simp <;> field_simp [hab]; ring

/-- Explicit two-sided inverse formula on the complex slice `ℂ_j` (Theorem 5.1, `eq:inv-j`). -/
theorem isTwoSidedInv_sliceJ (a c : ℝ) (hac : a ^ 2 + c ^ 2 ≠ 0) :
    IsTwoSidedInv (a • (1 : AlgA ℝ) + c • AlgA.elemJ)
      ((a ^ 2 + c ^ 2)⁻¹ • (a • (1 : AlgA ℝ) - c • AlgA.elemJ)) := by
  rw [isTwoSidedInv_iff]
  constructor <;>
  · ext <;> simp <;> field_simp [hac]; ring

/-- Explicit two-sided inverse formula on the complex slice `ℂ_k` (Theorem 5.1, `eq:inv-k`). -/
theorem isTwoSidedInv_sliceK (a b : ℝ) (hab : a ^ 2 + a * b + 2 * b ^ 2 ≠ 0) :
    IsTwoSidedInv (a • (1 : AlgA ℝ) + b • AlgA.elemK)
      ((a ^ 2 + a * b + 2 * b ^ 2)⁻¹ • ((a + b) • (1 : AlgA ℝ) - b • AlgA.elemK)) := by
  have hab' : a * b + a ^ 2 + b ^ 2 * 2 ≠ 0 := by
    intro h
    apply hab
    linear_combination h
  have hinv : (a * b + a ^ 2 + b ^ 2 * 2) * (a * b + a ^ 2 + b ^ 2 * 2)⁻¹ = 1 :=
    mul_inv_cancel₀ hab'
  rw [isTwoSidedInv_iff]
  constructor <;>
  · ext
    · simp; linear_combination hinv
    · simp; ring
    · simp; ring

/-- A nonzero element `x = ⟨a, b, c⟩` of `AlgA ℝ` has a two-sided inverse if and only if
`b * c * (b - c) = 0`, i.e., `x` lies in `(ℂ_i ∪ ℂ_j ∪ ℂ_k) \ {0}` (Theorem 5.1). -/
theorem exists_twoSidedInv_iff (x : AlgA ℝ) (hx : x ≠ 0) :
    (∃ y : AlgA ℝ, IsTwoSidedInv x y) ↔ x.imI * x.imJ * (x.imI - x.imJ) = 0 := by
  constructor
  · rintro ⟨y, hxy, hyx⟩
    have hre : x.re * y.re - x.imI * y.imI - x.imJ * y.imJ = 1 := by
      simpa using congrArg AlgA.re hxy
    have him1 : x.re * y.imI + x.imI * y.re + x.imJ * y.imI = 0 := by
      simpa using congrArg AlgA.imI hxy
    have him2 : x.re * y.imJ + x.imJ * y.imI + x.imJ * y.re = 0 := by
      simpa using congrArg AlgA.imJ hxy
    have hyx1 : y.re * x.imI + y.imI * x.re + y.imJ * x.imI = 0 := by
      simpa using congrArg AlgA.imI hyx
    have hcqbr : x.imJ * y.imI = x.imI * y.imJ := by
      linear_combination him1 - hyx1
    by_cases hb : x.imI = 0
    · simp [hb]
    by_cases hc : x.imJ = 0
    · simp [hc]
    have hcomb : x.imJ * (x.imI - x.imJ) * y.imI = 0 := by
      linear_combination x.imI * him2 - x.imJ * him1 + x.re * hcqbr
    have hdiff : x.imI - x.imJ = 0 := by
      rcases mul_eq_zero.mp hcomb with h0 | hyq
      · rcases mul_eq_zero.mp h0 with hc' | hdiff'
        · exact False.elim (hc hc')
        · exact hdiff'
      · have hyr : y.imJ = 0 := by
          have : x.imI * y.imJ = 0 := by rw [← hcqbr, hyq, mul_zero]
          exact (mul_eq_zero.mp this).resolve_left hb
        have hyp : y.re = 0 := by
          have : x.imI * y.re = 0 := by linear_combination him1 - (x.re + x.imJ) * hyq
          exact (mul_eq_zero.mp this).resolve_left hb
        exfalso
        rw [hyp, hyq, hyr] at hre
        norm_num at hre
    simp [hdiff]
  · intro hpoly
    have hcases : x.imI = 0 ∨ x.imJ = 0 ∨ x.imI = x.imJ := by
      rcases mul_eq_zero.mp hpoly with h12 | h3
      · rcases mul_eq_zero.mp h12 with hb | hc
        · exact Or.inl hb
        · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
    rcases hcases with hb | hc | hbc
    · have hac : x.re ≠ 0 ∨ x.imJ ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply hx
        ext <;> simp [hcon.1, hb, hcon.2]
      refine ⟨(x.re ^ 2 + x.imJ ^ 2)⁻¹ • (x.re • (1 : AlgA ℝ) - x.imJ • AlgA.elemJ), ?_⟩
      have hx_eq : x = x.re • (1 : AlgA ℝ) + x.imJ • AlgA.elemJ := by
        ext <;> simp [hb]
      conv_lhs => rw [hx_eq]
      exact isTwoSidedInv_sliceJ x.re x.imJ (sum_sq_ne_zero_of_or hac)
    · have hab : x.re ≠ 0 ∨ x.imI ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply hx
        ext <;> simp [hcon.1, hcon.2, hc]
      refine ⟨(x.re ^ 2 + x.imI ^ 2)⁻¹ • (x.re • (1 : AlgA ℝ) - x.imI • AlgA.elemI), ?_⟩
      have hx_eq : x = x.re • (1 : AlgA ℝ) + x.imI • AlgA.elemI := by
        ext <;> simp [hc]
      conv_lhs => rw [hx_eq]
      exact isTwoSidedInv_sliceI x.re x.imI (sum_sq_ne_zero_of_or hab)
    · have hab : x.re ≠ 0 ∨ x.imI ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply hx
        ext <;> simp [hcon.1, hcon.2, ← hbc]
      refine ⟨(x.re ^ 2 + x.re * x.imI + 2 * x.imI ^ 2)⁻¹ •
        ((x.re + x.imI) • (1 : AlgA ℝ) - x.imI • AlgA.elemK), ?_⟩
      have hx_eq : x = x.re • (1 : AlgA ℝ) + x.imI • AlgA.elemK := by
        ext <;> simp [hbc]
      conv_lhs => rw [hx_eq]
      exact isTwoSidedInv_sliceK x.re x.imI (sliceK_norm_ne_zero_of_or hab)

/-- `i` has two-sided inverse `-i`, yet `i * j = 0` with `j ≠ 0` (Remark 5.2). -/
theorem elemI_twoSidedInv_and_zero_divisor :
    IsTwoSidedInv (AlgA.elemI : AlgA ℝ) (-AlgA.elemI) ∧
      (AlgA.elemI : AlgA ℝ) * AlgA.elemJ = 0 ∧ (AlgA.elemJ : AlgA ℝ) ≠ 0 := by
  refine ⟨⟨?_, ?_⟩, AlgA.elemI_mul_elemJ, ?_⟩
  · ext <;> simp
  · ext <;> simp
  · intro h
    have h1 : (AlgA.elemJ : AlgA ℝ).imJ = (0 : AlgA ℝ).imJ := congrArg AlgA.imJ h
    simp at h1

/-- Determinant `Δ_L(x)` of the left multiplication operator `L_x` on `AlgA ℝ`
(Proposition 5.3, `eq:delta-L`). -/
def deltaL (x : AlgA ℝ) : ℝ :=
  x.re ^ 3 + x.re ^ 2 * x.imJ + x.re * (x.imI ^ 2 + x.imJ ^ 2) - x.imI * x.imJ ^ 2 + x.imJ ^ 3

theorem deltaL_def :
    deltaL = fun x : AlgA ℝ ↦
      x.re ^ 3 + x.re ^ 2 * x.imJ + x.re * (x.imI ^ 2 + x.imJ ^ 2) -
        x.imI * x.imJ ^ 2 + x.imJ ^ 3 := by
  unfold deltaL
  rfl

@[simp]
theorem deltaL_apply (x : AlgA ℝ) :
    deltaL x = x.re ^ 3 + x.re ^ 2 * x.imJ + x.re * (x.imI ^ 2 + x.imJ ^ 2) -
      x.imI * x.imJ ^ 2 + x.imJ ^ 3 := by
  unfold deltaL
  rfl

/-- Determinant `Δ_R(x)` of the right multiplication operator `R_x` on `AlgA ℝ`
(Proposition 5.3, `eq:delta-R`). -/
def deltaR (x : AlgA ℝ) : ℝ :=
  x.re ^ 3 + x.re ^ 2 * x.imI + x.re * (x.imI ^ 2 + x.imJ ^ 2) + x.imI ^ 3 - x.imI ^ 2 * x.imJ

theorem deltaR_def :
    deltaR = fun x : AlgA ℝ ↦
      x.re ^ 3 + x.re ^ 2 * x.imI + x.re * (x.imI ^ 2 + x.imJ ^ 2) +
        x.imI ^ 3 - x.imI ^ 2 * x.imJ := by
  unfold deltaR
  rfl

@[simp]
theorem deltaR_apply (x : AlgA ℝ) :
    deltaR x = x.re ^ 3 + x.re ^ 2 * x.imI + x.re * (x.imI ^ 2 + x.imJ ^ 2) +
      x.imI ^ 3 - x.imI ^ 2 * x.imJ := by
  unfold deltaR
  rfl

private theorem deltaL_swapIJ (x : AlgA ℝ) : deltaL (swapIJ x) = deltaR x := by
  simp [swapIJ]
  ring

private theorem mul_adjLCol1 (x : AlgA ℝ) : x * adjLCol1 x = (deltaL x) • (1 : AlgA ℝ) := by
  ext <;> simp [adjLCol1] <;> ring

private theorem mul_eq_one_smul_deltaL {x y : AlgA ℝ} (h : x * y = 1) :
    (deltaL x) • y = adjLCol1 x := by
  have hre : x.re * y.re - x.imI * y.imI - x.imJ * y.imJ = 1 := by
    simpa using congrArg AlgA.re h
  have himI : x.re * y.imI + x.imI * y.re + x.imJ * y.imI = 0 := by
    simpa using congrArg AlgA.imI h
  have himJ : x.re * y.imJ + x.imJ * y.imI + x.imJ * y.re = 0 := by
    simpa using congrArg AlgA.imJ h
  ext
  · simp only [AlgA.smul_re, smul_eq_mul, deltaL_apply, adjLCol1]
    linear_combination (x.re ^ 2 + x.re * x.imJ) * hre +
      (x.re * x.imI - x.imJ ^ 2) * himI + (x.re * x.imJ + x.imJ ^ 2) * himJ
  · simp only [AlgA.smul_imI, smul_eq_mul, deltaL_apply, adjLCol1]
    linear_combination (-x.re * x.imI) * hre +
      (x.re ^ 2 + x.imJ ^ 2) * himI + (-x.imI * x.imJ) * himJ
  · simp only [AlgA.smul_imJ, smul_eq_mul, deltaL_apply, adjLCol1]
    linear_combination (x.imJ * (x.imI - x.re - x.imJ)) * hre +
      (-x.imJ * (x.re + x.imI)) * himI +
      (x.re ^ 2 + x.re * x.imJ + x.imI ^ 2) * himJ

private theorem mul_eq_zero_smul_deltaL {x y : AlgA ℝ} (h : x * y = 0) :
    (deltaL x) • y = 0 := by
  have hre : x.re * y.re - x.imI * y.imI - x.imJ * y.imJ = 0 := by
    simpa using congrArg AlgA.re h
  have himI : x.re * y.imI + x.imI * y.re + x.imJ * y.imI = 0 := by
    simpa using congrArg AlgA.imI h
  have himJ : x.re * y.imJ + x.imJ * y.imI + x.imJ * y.re = 0 := by
    simpa using congrArg AlgA.imJ h
  ext
  · simp only [AlgA.smul_re, smul_eq_mul, AlgA.zero_re, deltaL_apply]
    linear_combination (x.re ^ 2 + x.re * x.imJ) * hre +
      (x.re * x.imI - x.imJ ^ 2) * himI + (x.re * x.imJ + x.imJ ^ 2) * himJ
  · simp only [AlgA.smul_imI, smul_eq_mul, AlgA.zero_imI, deltaL_apply]
    linear_combination (-x.re * x.imI) * hre +
      (x.re ^ 2 + x.imJ ^ 2) * himI + (-x.imI * x.imJ) * himJ
  · simp only [AlgA.smul_imJ, smul_eq_mul, AlgA.zero_imJ, deltaL_apply]
    linear_combination (x.imJ * (x.imI - x.re - x.imJ)) * hre +
      (-x.imJ * (x.re + x.imI)) * himI +
      (x.re ^ 2 + x.re * x.imJ + x.imI ^ 2) * himJ

private theorem adjLCol1_eq_zero_iff (x : AlgA ℝ) :
    adjLCol1 x = 0 ↔
      (∃ r : ℝ, x = r • AlgA.elemI) ∨
      (∃ r : ℝ, x = r • AlgA.elemK) ∨
      (∃ r : ℝ, x = r • ((1 : AlgA ℝ) - AlgA.elemJ)) := by
  constructor
  · intro hv
    have h0 : x.re * (x.re + x.imJ) = 0 := congrArg AlgA.re hv
    have h1 : -x.re * x.imI = 0 := congrArg AlgA.imI hv
    have h2 : x.imJ * (x.imI - x.re - x.imJ) = 0 := congrArg AlgA.imJ hv
    by_cases ha : x.re = 0
    · have hc : x.imJ * (x.imI - x.imJ) = 0 := by
        simpa [ha] using h2
      rcases mul_eq_zero.mp hc with hc0 | hbc0
      · refine Or.inl ⟨x.imI, ?_⟩
        ext <;> simp [ha, hc0]
      · refine Or.inr (Or.inl ⟨x.imI, ?_⟩)
        have hbc : x.imI = x.imJ := sub_eq_zero.mp hbc0
        ext <;> simp [ha, hbc]
    · have hb : x.imI = 0 := by
        have h1' : x.re * x.imI = 0 := by linear_combination -h1
        exact (mul_eq_zero.mp h1').resolve_left ha
      have hc : x.imJ = -x.re := by
        have hsum : x.re + x.imJ = 0 := (mul_eq_zero.mp h0).resolve_left ha
        linarith
      refine Or.inr (Or.inr ⟨x.re, ?_⟩)
      ext <;> simp [hb, hc]
  · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩) <;>
    · ext <;> simp [adjLCol1]

/-- `x` annihilates a nonzero element on the right (`∃ y ≠ 0, x * y = 0`) if and only if
`deltaL x = 0` (Proposition 5.3). -/
theorem exists_right_annihilator_iff (x : AlgA ℝ) :
    (∃ y : AlgA ℝ, y ≠ 0 ∧ x * y = 0) ↔ deltaL x = 0 := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hsmul : (deltaL x) • y = 0 := mul_eq_zero_smul_deltaL hxy
    by_contra hL
    apply hy
    have h1 : ((deltaL x)⁻¹ * deltaL x) • y = 0 := by
      rw [mul_smul, hsmul, smul_zero]
    rwa [inv_mul_cancel₀ hL, one_smul] at h1
  · intro hL
    by_cases hv : adjLCol1 x = 0
    · rcases (adjLCol1_eq_zero_iff x).mp hv with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
      · refine ⟨AlgA.elemJ, ?_, ?_⟩
        · intro h
          have : (AlgA.elemJ : AlgA ℝ).imJ = (0 : AlgA ℝ).imJ := congrArg AlgA.imJ h
          simp at this
        · ext <;> simp
      · refine ⟨(1 : AlgA ℝ) - AlgA.elemI + AlgA.elemJ, ?_, ?_⟩
        · intro h
          have : ((1 : AlgA ℝ) - AlgA.elemI + AlgA.elemJ).re = (0 : AlgA ℝ).re :=
            congrArg AlgA.re h
          simp at this
        · ext <;> simp
      · refine ⟨(-1 : AlgA ℝ) + (2 : ℝ) • AlgA.elemI + AlgA.elemJ, ?_, ?_⟩
        · intro h
          have : ((-1 : AlgA ℝ) + (2 : ℝ) • AlgA.elemI + AlgA.elemJ).re = (0 : AlgA ℝ).re :=
            congrArg AlgA.re h
          simp at this
        · ext <;> simp; ring
    · refine ⟨adjLCol1 x, hv, ?_⟩
      rw [mul_adjLCol1, hL, zero_smul]

/-- `x` annihilates a nonzero element on the left (`∃ y ≠ 0, y * x = 0`) if and only if
`deltaR x = 0` (Proposition 5.3). -/
theorem exists_left_annihilator_iff (x : AlgA ℝ) :
    (∃ y : AlgA ℝ, y ≠ 0 ∧ y * x = 0) ↔ deltaR x = 0 := by
  rw [← deltaL_swapIJ, ← exists_right_annihilator_iff (swapIJ x)]
  constructor
  · rintro ⟨y, hy, hyx⟩
    refine ⟨swapIJ y, ?_, ?_⟩
    · rwa [ne_eq, swapIJ_eq_zero_iff]
    · have h := congrArg swapIJ hyx
      rw [← swapIJ_mul_swapIJ, swapIJ_swapIJ, swapIJ_zero] at h
      exact h
  · rintro ⟨y, hy, hxy⟩
    refine ⟨swapIJ y, ?_, ?_⟩
    · rwa [ne_eq, swapIJ_eq_zero_iff]
    · rw [← swapIJ_mul_swapIJ, swapIJ_swapIJ, hxy, swapIJ_zero]

/-- Explicit example of distinct unique right and left inverses for `x₀ = 1 + i + 2j`
(Remark 5.4). -/
theorem remark_distinct_one_sided_inverses :
    let x₀ : AlgA ℝ := 1 + AlgA.elemI + (2 : ℝ) • AlgA.elemJ
    let y₀ : AlgA ℝ := (1 / 4 : ℝ) • 1 - (1 / 12 : ℝ) • AlgA.elemI - (1 / 3 : ℝ) • AlgA.elemJ
    let z₀ : AlgA ℝ := (1 / 3 : ℝ) • 1 - (1 / 3 : ℝ) • AlgA.elemJ
    deltaL x₀ = 12 ∧ deltaR x₀ = 6 ∧ x₀ * y₀ = 1 ∧ z₀ * x₀ = 1 ∧ y₀ ≠ z₀ := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp; norm_num
  · simp; norm_num
  · ext <;> simp <;> norm_num
  · ext <;> simp <;> norm_num
  · intro h
    have hre := congrArg AlgA.re h
    simp at hre

/-- When `deltaL x ≠ 0`, `x` has a unique right inverse in `AlgA ℝ`, given by the first column of
the adjugate of `L_x` divided by `deltaL x` (Proposition 5.5). -/
theorem right_inverse_of_deltaL_ne_zero {x : AlgA ℝ} (hL : deltaL x ≠ 0) :
    ∃! y : AlgA ℝ, x * y = 1 := by
  refine ⟨(deltaL x)⁻¹ • adjLCol1 x, ?_, ?_⟩
  · dsimp only
    rw [mul_smul_comm, mul_adjLCol1, smul_smul, inv_mul_cancel₀ hL, one_smul]
  · intro y hy
    have hsmul := mul_eq_one_smul_deltaL hy
    calc
      y = ((deltaL x)⁻¹ * deltaL x) • y := by rw [inv_mul_cancel₀ hL, one_smul]
      _ = (deltaL x)⁻¹ • ((deltaL x) • y) := by rw [mul_smul]
      _ = (deltaL x)⁻¹ • adjLCol1 x := by rw [hsmul]

/-- Explicit formula for the unique right inverse when `deltaL x ≠ 0` (Proposition 5.5). -/
theorem right_inverse_formula_of_deltaL_ne_zero {x : AlgA ℝ} (hL : deltaL x ≠ 0) :
    x * ((deltaL x)⁻¹ •
      (⟨x.re * (x.re + x.imJ), -x.re * x.imI, x.imJ * (x.imI - x.re - x.imJ)⟩ : AlgA ℝ)) = 1 := by
  change x * ((deltaL x)⁻¹ • adjLCol1 x) = 1
  rw [mul_smul_comm, mul_adjLCol1, smul_smul, inv_mul_cancel₀ hL, one_smul]

/-- When `deltaR x ≠ 0`, `x` has a unique left inverse in `AlgA ℝ`, given by the first column of
the adjugate of `R_x` divided by `deltaR x` (Proposition 5.5). -/
theorem left_inverse_of_deltaR_ne_zero {x : AlgA ℝ} (hR : deltaR x ≠ 0) :
    ∃! y : AlgA ℝ, y * x = 1 := by
  have hL : deltaL (swapIJ x) ≠ 0 := by
    rwa [deltaL_swapIJ]
  obtain ⟨w, hw, hw_uniq⟩ := right_inverse_of_deltaL_ne_zero hL
  refine ⟨swapIJ w, ?_, ?_⟩
  · have h := congrArg swapIJ hw
    rw [← swapIJ_mul_swapIJ, swapIJ_swapIJ, swapIJ_one] at h
    exact h
  · intro y hy
    have h := congrArg swapIJ hy
    rw [← swapIJ_mul_swapIJ, swapIJ_swapIJ, swapIJ_one] at h
    have hwy : swapIJ y = w := hw_uniq (swapIJ y) h
    rw [← swapIJ_swapIJ y, hwy]

/-- Explicit formula for the unique left inverse when `deltaR x ≠ 0` (Proposition 5.5). -/
theorem left_inverse_formula_of_deltaR_ne_zero {x : AlgA ℝ} (hR : deltaR x ≠ 0) :
    ((deltaR x)⁻¹ •
      (⟨x.re * (x.re + x.imI), x.imI * (x.imJ - x.re - x.imI), -x.re * x.imJ⟩ : AlgA ℝ)) *
        x = 1 := by
  have hL : deltaL (swapIJ x) ≠ 0 := by rwa [deltaL_swapIJ]
  have h := congrArg swapIJ (right_inverse_formula_of_deltaL_ne_zero hL)
  rw [← swapIJ_mul_swapIJ, swapIJ_swapIJ, swapIJ_one] at h
  have hform : swapIJ ((deltaL (swapIJ x))⁻¹ •
      (⟨(swapIJ x).re * ((swapIJ x).re + (swapIJ x).imJ), -(swapIJ x).re * (swapIJ x).imI,
        (swapIJ x).imJ * ((swapIJ x).imI - (swapIJ x).re - (swapIJ x).imJ)⟩ : AlgA ℝ)) =
      (deltaR x)⁻¹ •
        (⟨x.re * (x.re + x.imI), x.imI * (x.imJ - x.re - x.imI), -x.re * x.imJ⟩ : AlgA ℝ) := by
    rw [swapIJ_smul, deltaL_swapIJ]
    ext <;> simp [swapIJ]
  rwa [hform] at h

/-- Complete right-inverse criterion for nonzero elements of `AlgA ℝ` (Proposition 5.5). -/
theorem exists_right_inverse_iff (x : AlgA ℝ) (hx : x ≠ 0) :
    (∃ y : AlgA ℝ, x * y = 1) ↔
      deltaL x ≠ 0 ∨
      (∃ r : ℝ, x = r • AlgA.elemI) ∨
      (∃ r : ℝ, x = r • AlgA.elemK) ∨
      (∃ r : ℝ, x = r • ((1 : AlgA ℝ) - AlgA.elemJ)) := by
  constructor
  · rintro ⟨y, hxy⟩
    by_cases hL : deltaL x = 0
    · right
      have hv : adjLCol1 x = 0 := by
        have hsmul := mul_eq_one_smul_deltaL hxy
        rwa [hL, zero_smul, eq_comm] at hsmul
      exact (adjLCol1_eq_zero_iff x).mp hv
    · exact Or.inl hL
  · rintro (hL | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩)
    · obtain ⟨y, hy, _⟩ := right_inverse_of_deltaL_ne_zero hL
      exact ⟨y, hy⟩
    · have hr : r ≠ 0 := by
        rintro rfl
        exact hx (zero_smul ℝ _)
      refine ⟨r⁻¹ • (-AlgA.elemI), ?_⟩
      ext <;> simp; field_simp [hr]
    · have hr : r ≠ 0 := by
        rintro rfl
        exact hx (zero_smul ℝ _)
      refine ⟨(2 * r)⁻¹ • ((1 : AlgA ℝ) - AlgA.elemK), ?_⟩
      ext <;> simp; field_simp [hr]; ring
    · have hr : r ≠ 0 := by
        rintro rfl
        exact hx (zero_smul ℝ _)
      refine ⟨(2 * r)⁻¹ • ((1 : AlgA ℝ) + AlgA.elemJ), ?_⟩
      ext <;> simp; field_simp [hr]; ring

/-- Complete left-inverse criterion for nonzero elements of `AlgA ℝ` (Proposition 5.5). -/
theorem exists_left_inverse_iff (x : AlgA ℝ) (hx : x ≠ 0) :
    (∃ y : AlgA ℝ, y * x = 1) ↔
      deltaR x ≠ 0 ∨
      (∃ r : ℝ, x = r • AlgA.elemJ) ∨
      (∃ r : ℝ, x = r • AlgA.elemK) ∨
      (∃ r : ℝ, x = r • ((1 : AlgA ℝ) - AlgA.elemI)) := by
  have hsx : swapIJ x ≠ 0 := by
    rwa [ne_eq, swapIJ_eq_zero_iff]
  have hiff := exists_right_inverse_iff (swapIJ x) hsx
  rw [deltaL_swapIJ] at hiff
  have hex : (∃ y : AlgA ℝ, y * x = 1) ↔ (∃ y : AlgA ℝ, swapIJ x * y = 1) := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨swapIJ y, ?_⟩
      have h := congrArg swapIJ hy
      rw [← swapIJ_mul_swapIJ, swapIJ_swapIJ, swapIJ_one] at h
      exact h
    · rintro ⟨y, hy⟩
      refine ⟨swapIJ y, ?_⟩
      rw [← swapIJ_mul_swapIJ, swapIJ_swapIJ, hy, swapIJ_one]
  rw [hex, hiff]
  have h1 : (∃ r : ℝ, swapIJ x = r • AlgA.elemI) ↔ (∃ r : ℝ, x = r • AlgA.elemJ) := by
    constructor <;> rintro ⟨r, hr⟩ <;> refine ⟨r, ?_⟩
    · have h := congrArg swapIJ hr
      rwa [swapIJ_swapIJ, swapIJ_smul, swapIJ_elemI] at h
    · rw [hr, swapIJ_smul, swapIJ_elemJ]
  have h2 : (∃ r : ℝ, swapIJ x = r • AlgA.elemK) ↔ (∃ r : ℝ, x = r • AlgA.elemK) := by
    constructor <;> rintro ⟨r, hr⟩ <;> refine ⟨r, ?_⟩
    · have h := congrArg swapIJ hr
      rwa [swapIJ_swapIJ, swapIJ_smul, swapIJ_elemK] at h
    · rw [hr, swapIJ_smul, swapIJ_elemK]
  have h3 : (∃ r : ℝ, swapIJ x = r • ((1 : AlgA ℝ) - AlgA.elemJ)) ↔
      (∃ r : ℝ, x = r • ((1 : AlgA ℝ) - AlgA.elemI)) := by
    constructor <;> rintro ⟨r, hr⟩ <;> refine ⟨r, ?_⟩
    · have h := congrArg swapIJ hr
      rwa [swapIJ_swapIJ, swapIJ_smul, swapIJ_sub, swapIJ_one, swapIJ_elemJ] at h
    · rw [hr, swapIJ_smul, swapIJ_sub, swapIJ_one, swapIJ_elemI]
  rw [h1, h2, h3]

/-- Every two-sided inverse in `AlgA ℝ` is unique (Theorem 5.1). -/
theorem twoSidedInv_unique {x y₁ y₂ : AlgA ℝ}
    (h₁ : IsTwoSidedInv x y₁) (h₂ : IsTwoSidedInv x y₂) : y₁ = y₂ := by
  by_cases hL : deltaL x = 0
  · by_cases hR : deltaR x = 0
    · have hx : x ≠ 0 := by
        rintro rfl
        have h0 := h₁.1
        rw [zero_mul] at h0
        exact zero_ne_one h0
      have hright := (exists_right_inverse_iff x hx).mp ⟨y₁, h₁.1⟩
      have hleft := (exists_left_inverse_iff x hx).mp ⟨y₁, h₁.2⟩
      rcases hright with hL' | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact False.elim (hL' hL)
      · exfalso
        rcases hleft with hR' | ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
        · exact hR' hR
        · have hi : r = 0 := by simpa using congrArg AlgA.imI hs
          exact hx (by rw [hi, zero_smul])
        · have hi : r = s := by simpa using congrArg AlgA.imI hs
          have hj : 0 = s := by simpa using congrArg AlgA.imJ hs
          have hr_zero : r = 0 := by linarith
          exact hx (by rw [hr_zero, zero_smul])
        · have hr0 : 0 = s := by simpa using congrArg AlgA.re hs
          have hi : r = -s := by simpa using congrArg AlgA.imI hs
          have hr_zero : r = 0 := by linarith
          exact hx (by rw [hr_zero, zero_smul])
      · have hr : r ≠ 0 := by
          rintro rfl
          exact hx (zero_smul ℝ _)
        have hcqbr1 : y₁.imI = y₁.imJ := by
          have him := congrArg AlgA.imI h₁.1
          have hyx := congrArg AlgA.imI h₁.2
          simp only [AlgA.mul_imI, AlgA.one_imI, AlgA.smul_re, AlgA.smul_imI, AlgA.smul_imJ,
            AlgA.elemK_re, AlgA.elemK_imI, AlgA.elemK_imJ, smul_eq_mul] at him hyx
          have hdiff : r * (y₁.imI - y₁.imJ) = 0 := by linear_combination him - hyx
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hr)
        have hcqbr2 : y₂.imI = y₂.imJ := by
          have him := congrArg AlgA.imI h₂.1
          have hyx := congrArg AlgA.imI h₂.2
          simp only [AlgA.mul_imI, AlgA.one_imI, AlgA.smul_re, AlgA.smul_imI, AlgA.smul_imJ,
            AlgA.elemK_re, AlgA.elemK_imI, AlgA.elemK_imJ, smul_eq_mul] at him hyx
          have hdiff : r * (y₂.imI - y₂.imJ) = 0 := by linear_combination him - hyx
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hr)
        have hre1 : -2 * r * y₁.imI = 1 := by
          have h := congrArg AlgA.re h₁.1
          simp only [AlgA.mul_re, AlgA.one_re, AlgA.smul_re, AlgA.smul_imI, AlgA.smul_imJ,
            AlgA.elemK_re, AlgA.elemK_imI, AlgA.elemK_imJ, smul_eq_mul, ← hcqbr1] at h
          linear_combination h
        have hre2 : -2 * r * y₂.imI = 1 := by
          have h := congrArg AlgA.re h₂.1
          simp only [AlgA.mul_re, AlgA.one_re, AlgA.smul_re, AlgA.smul_imI, AlgA.smul_imJ,
            AlgA.elemK_re, AlgA.elemK_imI, AlgA.elemK_imJ, smul_eq_mul, ← hcqbr2] at h
          linear_combination h
        have him1 : r * (y₁.re + y₁.imI) = 0 := by
          have h := congrArg AlgA.imI h₁.1
          simp only [AlgA.mul_imI, AlgA.one_imI, AlgA.smul_re, AlgA.smul_imI, AlgA.smul_imJ,
            AlgA.elemK_re, AlgA.elemK_imI, AlgA.elemK_imJ, smul_eq_mul] at h
          linear_combination h
        have him2 : r * (y₂.re + y₂.imI) = 0 := by
          have h := congrArg AlgA.imI h₂.1
          simp only [AlgA.mul_imI, AlgA.one_imI, AlgA.smul_re, AlgA.smul_imI, AlgA.smul_imJ,
            AlgA.elemK_re, AlgA.elemK_imI, AlgA.elemK_imJ, smul_eq_mul] at h
          linear_combination h
        have hi_eq : y₁.imI = y₂.imI := by
          have hsub : (-2 * r) * (y₁.imI - y₂.imI) = 0 := by linear_combination hre1 - hre2
          have hr2 : -2 * r ≠ 0 := mul_ne_zero (by norm_num) hr
          exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hr2)
        have hre_eq : y₁.re = y₂.re := by
          have hsum1 : y₁.re + y₁.imI = 0 := (mul_eq_zero.mp him1).resolve_left hr
          have hsum2 : y₂.re + y₂.imI = 0 := (mul_eq_zero.mp him2).resolve_left hr
          linarith
        ext
        · exact hre_eq
        · exact hi_eq
        · rw [← hcqbr1, ← hcqbr2, hi_eq]
      · exfalso
        rcases hleft with hR' | ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
        · exact hR' hR
        · have hr0 : r = 0 := by simpa using congrArg AlgA.re hs
          exact hx (by rw [hr0, zero_smul])
        · have hr0 : r = 0 := by simpa using congrArg AlgA.re hs
          exact hx (by rw [hr0, zero_smul])
        · have hr0 : r = s := by simpa using congrArg AlgA.re hs
          have hi : 0 = -s := by simpa using congrArg AlgA.imI hs
          have hr_zero : r = 0 := by linarith
          exact hx (by rw [hr_zero, zero_smul])
    · obtain ⟨w, _, hw_uniq⟩ := left_inverse_of_deltaR_ne_zero hR
      rw [hw_uniq y₁ h₁.2, hw_uniq y₂ h₂.2]
  · obtain ⟨w, _, hw_uniq⟩ := right_inverse_of_deltaL_ne_zero hL
    rw [hw_uniq y₁ h₁.1, hw_uniq y₂ h₂.1]

/-- Left cancellation by `x` holds if and only if `deltaL x ≠ 0` (Proposition 5.5). -/
theorem left_cancel_iff (x : AlgA ℝ) :
    (∀ y z : AlgA ℝ, x * y = x * z → y = z) ↔ deltaL x ≠ 0 := by
  constructor
  · intro hcan hL
    obtain ⟨w, hw_ne, hxw⟩ := (exists_right_annihilator_iff x).mpr hL
    apply hw_ne
    apply hcan w 0
    rwa [mul_zero]
  · intro hL y z hxy
    apply sub_eq_zero.mp
    by_contra hne
    have h0 : x * (y - z) = 0 := by rw [mul_sub, hxy, sub_self]
    exact hL ((exists_right_annihilator_iff x).mp ⟨y - z, hne, h0⟩)

/-- Right cancellation by `x` holds if and only if `deltaR x ≠ 0` (Proposition 5.5). -/
theorem right_cancel_iff (x : AlgA ℝ) :
    (∀ y z : AlgA ℝ, y * x = z * x → y = z) ↔ deltaR x ≠ 0 := by
  constructor
  · intro hcan hR
    obtain ⟨w, hw_ne, hwx⟩ := (exists_left_annihilator_iff x).mpr hR
    apply hw_ne
    apply hcan w 0
    rwa [zero_mul]
  · intro hR y z hyx
    apply sub_eq_zero.mp
    by_contra hne
    have h0 : (y - z) * x = 0 := by rw [sub_mul, hyx, sub_self]
    exact hR ((exists_left_annihilator_iff x).mp ⟨y - z, hne, h0⟩)

/-! ### Table 1: Explicit one-sided inverses for representatives of the singular lines -/

/-- All right inverses of `i` form the affine line `-i + ℝ j` (Table 1). -/
theorem elemI_right_inv_iff (y : AlgA ℝ) :
    (AlgA.elemI : AlgA ℝ) * y = 1 ↔ ∃ lam : ℝ, y = -AlgA.elemI + lam • AlgA.elemJ := by
  constructor
  · intro h
    refine ⟨y.imJ, ?_⟩
    have hre : -y.imI = 1 := by simpa using congrArg AlgA.re h
    have himI : y.re = 0 := by simpa using congrArg AlgA.imI h
    ext <;> simp [himI]; linarith
  · rintro ⟨lam, rfl⟩
    ext <;> simp

/-- The unique left inverse of `i` is `-i` (Table 1). -/
theorem elemI_left_inv_iff (y : AlgA ℝ) :
    y * (AlgA.elemI : AlgA ℝ) = 1 ↔ y = -AlgA.elemI := by
  constructor
  · intro h
    have hre : -y.imI = 1 := by simpa using congrArg AlgA.re h
    have himI : y.re + y.imJ = 0 := by simpa using congrArg AlgA.imI h
    have himJ : y.imJ = 0 := by simpa using congrArg AlgA.imJ h
    ext <;> simp [himJ] <;> linarith
  · rintro rfl
    ext <;> simp

/-- The unique right inverse of `j` is `-j` (Table 1). -/
theorem elemJ_right_inv_iff (y : AlgA ℝ) :
    (AlgA.elemJ : AlgA ℝ) * y = 1 ↔ y = -AlgA.elemJ := by
  have h := elemI_left_inv_iff (swapIJ y)
  have hmul : (AlgA.elemJ : AlgA ℝ) * y = 1 ↔ swapIJ y * (AlgA.elemI : AlgA ℝ) = 1 := by
    constructor
    · intro hy
      have hs := congrArg swapIJ hy
      rwa [← swapIJ_mul_swapIJ, swapIJ_swapIJ, swapIJ_elemJ, swapIJ_one] at hs
    · intro hy
      rw [← swapIJ_mul_swapIJ]
      simp only [swapIJ_elemJ, hy, swapIJ_one]
  rw [hmul, h]
  constructor
  · intro hs
    have hy := congrArg swapIJ hs
    rwa [swapIJ_swapIJ, swapIJ_neg, swapIJ_elemI] at hy
  · rintro rfl
    rw [swapIJ_neg, swapIJ_elemJ]

/-- All left inverses of `j` form the affine line `-j + ℝ i` (Table 1). -/
theorem elemJ_left_inv_iff (y : AlgA ℝ) :
    y * (AlgA.elemJ : AlgA ℝ) = 1 ↔ ∃ lam : ℝ, y = -AlgA.elemJ + lam • AlgA.elemI := by
  have h := elemI_right_inv_iff (swapIJ y)
  have hmul : y * (AlgA.elemJ : AlgA ℝ) = 1 ↔ (AlgA.elemI : AlgA ℝ) * swapIJ y = 1 := by
    constructor
    · intro hy
      have hs := congrArg swapIJ hy
      rwa [← swapIJ_mul_swapIJ, swapIJ_swapIJ, swapIJ_elemJ, swapIJ_one] at hs
    · intro hy
      rw [← swapIJ_mul_swapIJ]
      simp only [swapIJ_elemJ, hy, swapIJ_one]
  rw [hmul, h]
  constructor <;> rintro ⟨lam, hr⟩ <;> refine ⟨lam, ?_⟩
  · have hy := congrArg swapIJ hr
    rwa [swapIJ_swapIJ, swapIJ_add, swapIJ_neg, swapIJ_elemI, swapIJ_smul, swapIJ_elemJ] at hy
  · rw [hr, swapIJ_add, swapIJ_neg, swapIJ_elemJ, swapIJ_smul, swapIJ_elemI]

/-- All right inverses of `k` form the affine line `(1 - k)/2 + ℝ (1 - i + j)` (Table 1). -/
theorem elemK_right_inv_iff (y : AlgA ℝ) :
    (AlgA.elemK : AlgA ℝ) * y = 1 ↔
      ∃ lam : ℝ, y = (1 / 2 : ℝ) • ((1 : AlgA ℝ) - AlgA.elemK) +
        lam • ((1 : AlgA ℝ) - AlgA.elemI + AlgA.elemJ) := by
  constructor
  · intro h
    refine ⟨y.re - 1 / 2, ?_⟩
    have hre : -y.imI - y.imJ = 1 := by simpa using congrArg AlgA.re h
    have himI : y.re + y.imI = 0 := by simpa using congrArg AlgA.imI h
    ext <;> simp <;> linarith
  · rintro ⟨lam, rfl⟩
    ext <;> simp <;> ring

/-- All left inverses of `k` form the affine line `(1 - k)/2 + ℝ (1 + i - j)` (Table 1). -/
theorem elemK_left_inv_iff (y : AlgA ℝ) :
    y * (AlgA.elemK : AlgA ℝ) = 1 ↔
      ∃ lam : ℝ, y = (1 / 2 : ℝ) • ((1 : AlgA ℝ) - AlgA.elemK) +
        lam • ((1 : AlgA ℝ) + AlgA.elemI - AlgA.elemJ) := by
  have h := elemK_right_inv_iff (swapIJ y)
  have hmul : y * (AlgA.elemK : AlgA ℝ) = 1 ↔ (AlgA.elemK : AlgA ℝ) * swapIJ y = 1 := by
    constructor
    · intro hy
      have hs := congrArg swapIJ hy
      rwa [← swapIJ_mul_swapIJ, swapIJ_swapIJ, swapIJ_elemK, swapIJ_one] at hs
    · intro hy
      rw [← swapIJ_mul_swapIJ]
      simp only [swapIJ_elemK, hy, swapIJ_one]
  rw [hmul, h]
  constructor <;> rintro ⟨lam, hr⟩ <;> refine ⟨lam, ?_⟩
  · have hy := congrArg swapIJ hr
    simp only [swapIJ_swapIJ, swapIJ_add, swapIJ_smul, swapIJ_sub, swapIJ_one, swapIJ_elemK,
      swapIJ_elemI, swapIJ_elemJ] at hy
    rw [hy]
    abel
  · rw [hr]
    simp only [swapIJ_add, swapIJ_smul, swapIJ_sub, swapIJ_one, swapIJ_elemK,
      swapIJ_elemI, swapIJ_elemJ]
    abel

/-- All right inverses of `1 - j` form the affine line `(1 + j)/2 + ℝ (-1 + 2i + j)`
(Table 1). -/
theorem oneSubElemJ_right_inv_iff (y : AlgA ℝ) :
    ((1 : AlgA ℝ) - AlgA.elemJ) * y = 1 ↔
      ∃ lam : ℝ, y = (1 / 2 : ℝ) • ((1 : AlgA ℝ) + AlgA.elemJ) +
        lam • ((-1 : AlgA ℝ) + (2 : ℝ) • AlgA.elemI + AlgA.elemJ) := by
  constructor
  · intro h
    refine ⟨y.imI / 2, ?_⟩
    have hre : y.re + y.imJ = 1 := by simpa using congrArg AlgA.re h
    have himJ : y.imJ + -y.imI + -y.re = 0 := by simpa using congrArg AlgA.imJ h
    ext <;> simp <;> linarith
  · rintro ⟨lam, rfl⟩
    ext <;> simp <;> ring

/-- The unique left inverse of `1 - j` is `(1 + j)/2` (Table 1). -/
theorem oneSubElemJ_left_inv_iff (y : AlgA ℝ) :
    y * ((1 : AlgA ℝ) - AlgA.elemJ) = 1 ↔ y = (1 / 2 : ℝ) • ((1 : AlgA ℝ) + AlgA.elemJ) := by
  constructor
  · intro h
    have hre : y.re + y.imJ = 1 := by simpa using congrArg AlgA.re h
    have himI : y.imI = 0 := by simpa using congrArg AlgA.imI h
    have himJ : -y.re + y.imJ = 0 := by simpa using congrArg AlgA.imJ h
    have hyre : y.re = 1 / 2 := by linarith
    have hyimJ : y.imJ = 1 / 2 := by linarith
    ext <;> simp [hyre, himI, hyimJ]
  · rintro rfl
    ext <;> simp; norm_num

/-- The unique right inverse of `1 - i` is `(1 + i)/2` (Table 1). -/
theorem oneSubElemI_right_inv_iff (y : AlgA ℝ) :
    ((1 : AlgA ℝ) - AlgA.elemI) * y = 1 ↔ y = (1 / 2 : ℝ) • ((1 : AlgA ℝ) + AlgA.elemI) := by
  have h := oneSubElemJ_left_inv_iff (swapIJ y)
  have hmul : ((1 : AlgA ℝ) - AlgA.elemI) * y = 1 ↔
      swapIJ y * ((1 : AlgA ℝ) - AlgA.elemJ) = 1 := by
    constructor
    · intro hy
      have hs := congrArg swapIJ hy
      rw [← swapIJ_mul_swapIJ] at hs
      simpa only [swapIJ_swapIJ, swapIJ_sub, swapIJ_one, swapIJ_elemI] using hs
    · intro hy
      rw [← swapIJ_mul_swapIJ]
      simp only [swapIJ_sub, swapIJ_one, swapIJ_elemI, hy]
  rw [hmul, h]
  constructor
  · intro hs
    have hy := congrArg swapIJ hs
    simpa only [swapIJ_swapIJ, swapIJ_smul, swapIJ_add, swapIJ_one, swapIJ_elemJ] using hy
  · rintro rfl
    simp only [swapIJ_smul, swapIJ_add, swapIJ_one, swapIJ_elemI]

/-- All left inverses of `1 - i` form the affine line `(1 + i)/2 + ℝ (-1 + i + 2j)`
(Table 1). -/
theorem oneSubElemI_left_inv_iff (y : AlgA ℝ) :
    y * ((1 : AlgA ℝ) - AlgA.elemI) = 1 ↔
      ∃ lam : ℝ, y = (1 / 2 : ℝ) • ((1 : AlgA ℝ) + AlgA.elemI) +
        lam • ((-1 : AlgA ℝ) + AlgA.elemI + (2 : ℝ) • AlgA.elemJ) := by
  have h := oneSubElemJ_right_inv_iff (swapIJ y)
  have hmul : y * ((1 : AlgA ℝ) - AlgA.elemI) = 1 ↔
      ((1 : AlgA ℝ) - AlgA.elemJ) * swapIJ y = 1 := by
    constructor
    · intro hy
      have hs := congrArg swapIJ hy
      rw [← swapIJ_mul_swapIJ] at hs
      simpa only [swapIJ_swapIJ, swapIJ_sub, swapIJ_one, swapIJ_elemI] using hs
    · intro hy
      rw [← swapIJ_mul_swapIJ]
      simp only [swapIJ_sub, swapIJ_one, swapIJ_elemI, hy]
  rw [hmul, h]
  constructor <;> rintro ⟨lam, hr⟩ <;> refine ⟨lam, ?_⟩
  · have hy := congrArg swapIJ hr
    simp only [swapIJ_swapIJ, swapIJ_add, swapIJ_smul, swapIJ_one, swapIJ_elemJ,
      swapIJ_neg, swapIJ_elemI] at hy
    rw [hy]
    abel
  · rw [hr]
    simp only [swapIJ_add, swapIJ_smul, swapIJ_one, swapIJ_elemI,
      swapIJ_neg, swapIJ_elemJ]
    abel

/-! ### Section 6: Polynomial equations of degree two -/

/-- Closed coordinate formula for the square `x * x` in `AlgA R` (Section 6, `eq:square`). -/
theorem sq_formula {R : Type*} [CommRing R] (x : AlgA R) :
    x * x = ⟨x.re ^ 2 - x.imI ^ 2 - x.imJ ^ 2,
      x.imI * (2 * x.re + x.imJ), x.imJ * (2 * x.re + x.imI)⟩ := by
  ext <;> simp <;> ring

/-- The only idempotents of `AlgA ℝ` are `0` and `1` (Proposition 6.1). -/
theorem idempotent_iff (x : AlgA ℝ) : x * x = x ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    have hre : x.re ^ 2 - x.imI ^ 2 - x.imJ ^ 2 = x.re := by
      have hr := congrArg AlgA.re h
      simp only [AlgA.mul_re] at hr
      linear_combination hr
    have himI : x.imI * (2 * x.re + x.imJ - 1) = 0 := by
      have hi := congrArg AlgA.imI h
      simp only [AlgA.mul_imI] at hi
      linear_combination hi
    have himJ : x.imJ * (2 * x.re + x.imI - 1) = 0 := by
      have hj := congrArg AlgA.imJ h
      simp only [AlgA.mul_imJ] at hj
      linear_combination hj
    by_cases hb : x.imI = 0
    · by_cases hc : x.imJ = 0
      · have ha : x.re * (x.re - 1) = 0 := by
          rw [hb, hc] at hre
          linear_combination hre
        rcases mul_eq_zero.mp ha with ha0 | ha1
        · left
          ext <;> simp [ha0, hb, hc]
        · right
          ext <;> simp [sub_eq_zero.mp ha1, hb, hc]
      · exfalso
        have ha : x.re = 1 / 2 := by
          have hlin : 2 * x.re + x.imI - 1 = 0 := (mul_eq_zero.mp himJ).resolve_left hc
          linarith
        rw [ha, hb] at hre
        nlinarith [sq_nonneg x.imJ]
    · by_cases hc : x.imJ = 0
      · exfalso
        have ha : x.re = 1 / 2 := by
          have hlin : 2 * x.re + x.imJ - 1 = 0 := (mul_eq_zero.mp himI).resolve_left hb
          linarith
        rw [ha, hc] at hre
        nlinarith [sq_nonneg x.imI]
      · exfalso
        have hb_eq : x.imI = 1 - 2 * x.re := by
          have hlin : 2 * x.re + x.imI - 1 = 0 := (mul_eq_zero.mp himJ).resolve_left hc
          linarith
        have hc_eq : x.imJ = 1 - 2 * x.re := by
          have hlin : 2 * x.re + x.imJ - 1 = 0 := (mul_eq_zero.mp himI).resolve_left hb
          linarith
        rw [hb_eq, hc_eq] at hre
        nlinarith [sq_nonneg (x.re - 1 / 2)]
  · rintro (rfl | rfl) <;> simp

/-- The only square-zero element of `AlgA ℝ` is `0` (Proposition 6.1). -/
theorem sq_eq_zero_iff (x : AlgA ℝ) : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hre : x.re ^ 2 - x.imI ^ 2 - x.imJ ^ 2 = 0 := by
      have hr := congrArg AlgA.re h
      simp only [AlgA.mul_re, AlgA.zero_re] at hr
      linear_combination hr
    have himI : x.imI * (2 * x.re + x.imJ) = 0 := by
      have hi := congrArg AlgA.imI h
      simp only [AlgA.mul_imI, AlgA.zero_imI] at hi
      linear_combination hi
    have himJ : x.imJ * (2 * x.re + x.imI) = 0 := by
      have hj := congrArg AlgA.imJ h
      simp only [AlgA.mul_imJ, AlgA.zero_imJ] at hj
      linear_combination hj
    by_cases hb : x.imI = 0
    · by_cases hc : x.imJ = 0
      · have ha : x.re = 0 := by
          rw [hb, hc] at hre
          nlinarith [sq_nonneg x.re]
        ext <;> simp [ha, hb, hc]
      · exfalso
        have ha : x.re = 0 := by
          have hlin : 2 * x.re + x.imI = 0 := (mul_eq_zero.mp himJ).resolve_left hc
          linarith
        rw [ha, hb] at hre
        apply hc
        nlinarith [sq_nonneg x.imJ]
    · by_cases hc : x.imJ = 0
      · exfalso
        have ha : x.re = 0 := by
          have hlin : 2 * x.re + x.imJ = 0 := (mul_eq_zero.mp himI).resolve_left hb
          linarith
        rw [ha, hc] at hre
        apply hb
        nlinarith [sq_nonneg x.imI]
      · exfalso
        have hb_eq : x.imI = -2 * x.re := by
          have hlin : 2 * x.re + x.imI = 0 := (mul_eq_zero.mp himJ).resolve_left hc
          linarith
        have hc_eq : x.imJ = -2 * x.re := by
          have hlin : 2 * x.re + x.imJ = 0 := (mul_eq_zero.mp himI).resolve_left hb
          linarith
        rw [hb_eq, hc_eq] at hre
        apply hb
        nlinarith [sq_nonneg x.re]
  · rintro rfl
    simp

/-- The equation `x * x = -1` in `AlgA ℝ` has exactly six real solutions: `±i`, `±j`, and
`±(1 - 2i - 2j) / √7` (Proposition 6.2, `eq:roots-minus-one`). -/
theorem sq_eq_neg_one_iff (x : AlgA ℝ) :
    x * x = -1 ↔
      x = AlgA.elemI ∨ x = -AlgA.elemI ∨
      x = AlgA.elemJ ∨ x = -AlgA.elemJ ∨
      x = (Real.sqrt 7)⁻¹ • ((1 : AlgA ℝ) - (2 : ℝ) • AlgA.elemI - (2 : ℝ) • AlgA.elemJ) ∨
      x = -((Real.sqrt 7)⁻¹ • ((1 : AlgA ℝ) - (2 : ℝ) • AlgA.elemI - (2 : ℝ) • AlgA.elemJ)) := by
  have hsq7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hne7 : Real.sqrt 7 ≠ 0 := by
    intro h
    rw [h] at hsq7
    norm_num at hsq7
  constructor
  · intro h
    have hre : x.re ^ 2 - x.imI ^ 2 - x.imJ ^ 2 = -1 := by
      have hr := congrArg AlgA.re h
      simp only [AlgA.mul_re, AlgA.neg_re, AlgA.one_re] at hr
      linear_combination hr
    have himI : x.imI * (2 * x.re + x.imJ) = 0 := by
      have hi := congrArg AlgA.imI h
      simp only [AlgA.mul_imI, AlgA.neg_imI, AlgA.one_imI, neg_zero] at hi
      linear_combination hi
    have himJ : x.imJ * (2 * x.re + x.imI) = 0 := by
      have hj := congrArg AlgA.imJ h
      simp only [AlgA.mul_imJ, AlgA.neg_imJ, AlgA.one_imJ, neg_zero] at hj
      linear_combination hj
    by_cases hb : x.imI = 0
    · by_cases hc : x.imJ = 0
      · exfalso
        rw [hb, hc] at hre
        nlinarith [sq_nonneg x.re]
      · have ha : x.re = 0 := by
          have hlin : 2 * x.re + x.imI = 0 := (mul_eq_zero.mp himJ).resolve_left hc
          linarith
        rw [ha, hb] at hre
        have hc2 : (x.imJ - 1) * (x.imJ + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hc2 with hc1 | hc_neg1
        · right; right; left
          ext <;> simp [ha, hb, sub_eq_zero.mp hc1]
        · right; right; right; left
          ext <;> simp [ha, hb]; linarith
    · by_cases hc : x.imJ = 0
      · have ha : x.re = 0 := by
          have hlin : 2 * x.re + x.imJ = 0 := (mul_eq_zero.mp himI).resolve_left hb
          linarith
        rw [ha, hc] at hre
        have hb2 : (x.imI - 1) * (x.imI + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hb2 with hb1 | hb_neg1
        · left
          ext <;> simp [ha, sub_eq_zero.mp hb1, hc]
        · right; left
          ext <;> simp [ha, hc]; linarith
      · have hb_eq : x.imI = -2 * x.re := by
          have hlin : 2 * x.re + x.imI = 0 := (mul_eq_zero.mp himJ).resolve_left hc
          linarith
        have hc_eq : x.imJ = -2 * x.re := by
          have hlin : 2 * x.re + x.imJ = 0 := (mul_eq_zero.mp himI).resolve_left hb
          linarith
        rw [hb_eq, hc_eq] at hre
        have ha2 : (x.re - (Real.sqrt 7)⁻¹) * (x.re + (Real.sqrt 7)⁻¹) = 0 := by
          have hinv2 : ((Real.sqrt 7)⁻¹) ^ 2 = 1 / 7 := by
            field_simp [hne7]
            linarith
          nlinarith
        rcases mul_eq_zero.mp ha2 with ha_pos | ha_neg
        · have ha_val : x.re = (Real.sqrt 7)⁻¹ := sub_eq_zero.mp ha_pos
          right; right; right; right; left
          ext <;> simp [ha_val, hb_eq, hc_eq] <;> ring
        · have ha_val : x.re = -(Real.sqrt 7)⁻¹ := by linarith
          right; right; right; right; right
          ext <;> simp [ha_val, hb_eq, hc_eq] <;> ring
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · ext <;> simp
    · ext <;> simp
    · ext <;> simp
    · ext <;> simp
    · ext
      · simp; field_simp [hne7]; linarith
      · simp; ring
      · simp; ring
    · ext
      · simp; field_simp [hne7]; linarith
      · simp; ring
      · simp; ring

end Papers.arxiv_2610_12483
