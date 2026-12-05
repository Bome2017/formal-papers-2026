module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Whitmeyer, "What to Expect When
   You're Expecting", arXiv:2606.30400 (2026-06-29), https://arxiv.org/abs/2606.30400.
   Original paper copyright (c) 2026 Mark Whitmeyer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Finite Extension Lemma and Anomaly Sum

Lean 4 formalization of Section 1.2 of Mark Whitmeyer, *What to Expect When You're Expecting*
(`arXiv:2606.30400`, `expecting.tex`, lines 142–305).

## Main declarations

* `Papers.arxiv_2606_30400.alphabetVal`, `alphabetVal_injective`, `countLength`,
  `countLengthR`, `countWeight`, `countWeightR`, `zeroSumCountVectors`, `countTypes`,
  `countTypeTwo`, `countTypeOne`, `coeffD`, `signedPatternQ`
* `Papers.arxiv_2606_30400.choosePoly`, `choosePoly_eval_natCast`,
  `choosePoly_natDegree_le`, `choosePoly_eval_zero`, `derivative_choosePoly_eval_zero`,
  `polyPhi`, `totalDegree_polyPhi_le`
* `Papers.arxiv_2606_30400.eval_eq_zero_of_vanish_nat_slice`,
  `exists_poly_factor_countWeight_of_vanish`, `sum_signedPatternQ_mul_eq_zero_of_vanish`
* `Papers.arxiv_2606_30400.finexMap`, `exists_weights_finex`
* `Papers.arxiv_2606_30400.sum_range_neg_one_pow_sub_mul_choose`,
  `sum_mul_coeffD_eq`, `sum_mul_coeffD_ne_zero`
* `Papers.arxiv_2606_30400.finexWitnessOne`, `finexWitnessOne_spec`, `anomaly_witness_one`

## Source correspondence

* Section 1.2 (`\label{lem:finex}`, lines 146–282 of `expecting.tex`): `exists_weights_finex`
  via `eval_eq_zero_of_vanish_nat_slice`, `exists_poly_factor_countWeight_of_vanish`, and
  `sum_signedPatternQ_mul_eq_zero_of_vanish`.
* Section 1.2 (`\label{lem:anomaly}`, lines 284–304 of `expecting.tex`): `sum_mul_coeffD_eq`
  and `sum_mul_coeffD_ne_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_30400
open Finset Polynomial
open scoped Nat

/-! ### Alphabet, count vectors, and signed marginal pattern -/

/-- The five-letter alphabet `{-2, -1, 0, 1, 2}` indexed by `Fin 5`. -/
def alphabetVal : Fin 5 → ℤ := ![-2, -1, 0, 1, 2]
theorem alphabetVal_def : alphabetVal = ![-2, -1, 0, 1, 2] := by rfl
@[simp, grind =] theorem alphabetVal_zero : alphabetVal 0 = -2 := by rfl
@[simp, grind =] theorem alphabetVal_one : alphabetVal 1 = -1 := by rfl
@[simp, grind =] theorem alphabetVal_two : alphabetVal 2 = 0 := by rfl
@[simp, grind =] theorem alphabetVal_three : alphabetVal 3 = 1 := by rfl
@[simp, grind =] theorem alphabetVal_four : alphabetVal 4 = 2 := by rfl
/-- The indexing map `alphabetVal : Fin 5 → ℤ` is injective. -/
theorem alphabetVal_injective : Function.Injective alphabetVal := by decide

/-- Total word length `|N| = ∑ a, N a` of a natural count vector `N : Fin 5 → ℕ`. -/
def countLength (N : Fin 5 → ℕ) : ℕ := ∑ a, N a
theorem countLength_def (N : Fin 5 → ℕ) : countLength N = ∑ a, N a := by rfl
@[simp, grind =] theorem countLength_zero : countLength 0 = 0 := by simp [countLength]
@[simp, grind =] theorem countLength_add (N M : Fin 5 → ℕ) :
    countLength (N + M) = countLength N + countLength M := by simp [countLength, sum_add_distrib]
/-- Explicit five-coordinate expansion of `countLength`. -/
theorem countLength_eq (N : Fin 5 → ℕ) : countLength N = N 0 + N 1 + N 2 + N 3 + N 4 := by
  simp [countLength, Fin.sum_univ_five]
/-- Every coordinate count `N a` is bounded by `countLength N`. -/
theorem le_countLength (N : Fin 5 → ℕ) (a : Fin 5) : N a ≤ countLength N :=
  single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ a)

/-- Real-valued linear extension `|x| = ∑ a, x a` of `countLength` on `Fin 5 → ℝ`. -/
noncomputable def countLengthR (x : Fin 5 → ℝ) : ℝ := ∑ a, x a
theorem countLengthR_def (x : Fin 5 → ℝ) : countLengthR x = ∑ a, x a := by rfl
@[simp, grind =] theorem countLengthR_zero : countLengthR 0 = 0 := by simp [countLengthR]
@[simp, grind =] theorem countLengthR_add (x y : Fin 5 → ℝ) :
    countLengthR (x + y) = countLengthR x + countLengthR y := by
  simp [countLengthR, sum_add_distrib]
@[simp, grind =] theorem countLengthR_sub (x y : Fin 5 → ℝ) :
    countLengthR (x - y) = countLengthR x - countLengthR y := by
  simp [countLengthR, sum_sub_distrib]
@[simp, grind =] theorem countLengthR_smul (c : ℝ) (x : Fin 5 → ℝ) :
    countLengthR (c • x) = c * countLengthR x := by simp [countLengthR, mul_sum]
@[simp] theorem countLengthR_natCast (N : Fin 5 → ℕ) :
    countLengthR (fun a ↦ (N a : ℝ)) = (countLength N : ℝ) := by simp [countLengthR, countLength]
/-- Explicit five-coordinate expansion of `countLengthR`. -/
theorem countLengthR_eq (x : Fin 5 → ℝ) : countLengthR x = x 0 + x 1 + x 2 + x 3 + x 4 := by
  simp [countLengthR, Fin.sum_univ_five]

/-- Weighted letter sum `ω(N) = ∑ a, alphabetVal a * N a` of a count vector `N : Fin 5 → ℕ`. -/
def countWeight (N : Fin 5 → ℕ) : ℤ := ∑ a, alphabetVal a * (N a : ℤ)
theorem countWeight_def (N : Fin 5 → ℕ) : countWeight N = ∑ a, alphabetVal a * (N a : ℤ) := by rfl
@[simp, grind =] theorem countWeight_zero : countWeight 0 = 0 := by simp [countWeight]
@[simp, grind =] theorem countWeight_add (N M : Fin 5 → ℕ) :
    countWeight (N + M) = countWeight N + countWeight M := by
  simp [countWeight, mul_add, sum_add_distrib]
/-- Explicit coordinate formula `ω(N) = -2 N_{-2} - N_{-1} + N_1 + 2 N_2`. -/
theorem countWeight_eq (N : Fin 5 → ℕ) :
    countWeight N = -2 * (N 0 : ℤ) - (N 1 : ℤ) + (N 3 : ℤ) + 2 * (N 4 : ℤ) := by
  simp [countWeight, Fin.sum_univ_five]; ring

/-- Real-valued linear extension `ω(x) = ∑ a, alphabetVal a * x a` on `Fin 5 → ℝ`. -/
noncomputable def countWeightR (x : Fin 5 → ℝ) : ℝ := ∑ a, (alphabetVal a : ℝ) * x a
theorem countWeightR_def (x : Fin 5 → ℝ) :
    countWeightR x = ∑ a, (alphabetVal a : ℝ) * x a := by rfl
@[simp, grind =] theorem countWeightR_zero : countWeightR 0 = 0 := by simp [countWeightR]
@[simp, grind =] theorem countWeightR_add (x y : Fin 5 → ℝ) :
    countWeightR (x + y) = countWeightR x + countWeightR y := by
  simp [countWeightR, mul_add, sum_add_distrib]
@[simp, grind =] theorem countWeightR_sub (x y : Fin 5 → ℝ) :
    countWeightR (x - y) = countWeightR x - countWeightR y := by
  simp [countWeightR, mul_sub, sum_sub_distrib]
@[simp, grind =] theorem countWeightR_smul (c : ℝ) (x : Fin 5 → ℝ) :
    countWeightR (c • x) = c * countWeightR x := by
  simp only [countWeightR_def, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring
@[simp] theorem countWeightR_natCast (N : Fin 5 → ℕ) :
    countWeightR (fun a ↦ (N a : ℝ)) = (countWeight N : ℝ) := by simp [countWeightR, countWeight]
/-- Explicit coordinate formula `ω(x) = -2 x_0 - x_1 + x_3 + 2 x_4`. -/
theorem countWeightR_eq (x : Fin 5 → ℝ) : countWeightR x = -2 * x 0 - x 1 + x 3 + 2 * x 4 := by
  simp [countWeightR, Fin.sum_univ_five]; ring

/-- The finite set `Z_n` of length-`n` zero-sum count vectors over `{-2, -1, 0, 1, 2}`. -/
def zeroSumCountVectors (n : ℕ) : Finset (Fin 5 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 5 ↦ Finset.range (n + 1)).filter
    fun N ↦ countLength N = n ∧ countWeight N = 0
theorem zeroSumCountVectors_def (n : ℕ) :
    zeroSumCountVectors n = (Fintype.piFinset fun _ : Fin 5 ↦ Finset.range (n + 1)).filter
      fun N ↦ countLength N = n ∧ countWeight N = 0 := by rfl
@[simp, grind =] theorem mem_zeroSumCountVectors {n : ℕ} {N : Fin 5 → ℕ} :
    N ∈ zeroSumCountVectors n ↔ countLength N = n ∧ countWeight N = 0 := by
  simp only [zeroSumCountVectors, mem_filter, Fintype.mem_piFinset, mem_range,
    and_iff_right_iff_imp]
  exact fun h a ↦ Nat.lt_succ_of_le (h.1 ▸ le_countLength N a)

/-- The finite set `M_k` of all `k`-count types over `{-2, -1, 0, 1, 2}`. -/
def countTypes (k : ℕ) : Finset (Fin 5 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 5 ↦ Finset.range (k + 1)).filter fun m ↦ countLength m = k
theorem countTypes_def (k : ℕ) :
    countTypes k = (Fintype.piFinset fun _ : Fin 5 ↦ Finset.range (k + 1)).filter
      fun m ↦ countLength m = k := by rfl
@[simp, grind =] theorem mem_countTypes {k : ℕ} {m : Fin 5 → ℕ} :
    m ∈ countTypes k ↔ countLength m = k := by
  simp only [countTypes, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  exact fun h a ↦ Nat.lt_succ_of_le (h ▸ le_countLength m a)

/-- The `k`-count type `m_r^(2) = (0, 0, k - r, 0, r)` with `k - r` zeros and `r` copies of `2`. -/
def countTypeTwo (k r : ℕ) : Fin 5 → ℕ := ![0, 0, k - r, 0, r]
theorem countTypeTwo_def (k r : ℕ) : countTypeTwo k r = ![0, 0, k - r, 0, r] := by rfl
@[simp, grind =] theorem countTypeTwo_zero (k r : ℕ) : countTypeTwo k r 0 = 0 := by rfl
@[simp, grind =] theorem countTypeTwo_one (k r : ℕ) : countTypeTwo k r 1 = 0 := by rfl
@[simp, grind =] theorem countTypeTwo_two (k r : ℕ) : countTypeTwo k r 2 = k - r := by rfl
@[simp, grind =] theorem countTypeTwo_three (k r : ℕ) : countTypeTwo k r 3 = 0 := by rfl
@[simp, grind =] theorem countTypeTwo_four (k r : ℕ) : countTypeTwo k r 4 = r := by rfl

/-- The `k`-count type `m_r^(1) = (0, 0, k - r, r, 0)` with `k - r` zeros and `r` copies of `1`. -/
def countTypeOne (k r : ℕ) : Fin 5 → ℕ := ![0, 0, k - r, r, 0]
theorem countTypeOne_def (k r : ℕ) : countTypeOne k r = ![0, 0, k - r, r, 0] := by rfl
@[simp, grind =] theorem countTypeOne_zero (k r : ℕ) : countTypeOne k r 0 = 0 := by rfl
@[simp, grind =] theorem countTypeOne_one (k r : ℕ) : countTypeOne k r 1 = 0 := by rfl
@[simp, grind =] theorem countTypeOne_two (k r : ℕ) : countTypeOne k r 2 = k - r := by rfl
@[simp, grind =] theorem countTypeOne_three (k r : ℕ) : countTypeOne k r 3 = r := by rfl
@[simp, grind =] theorem countTypeOne_four (k r : ℕ) : countTypeOne k r 4 = 0 := by rfl

/-- For `r ≤ k`, `countTypeTwo k r` belongs to `countTypes k`. -/
theorem countTypeTwo_mem_countTypes {k r : ℕ} (hr : r ≤ k) : countTypeTwo k r ∈ countTypes k := by
  rw [mem_countTypes, countLength_eq]; simp [Nat.sub_add_cancel hr]
/-- For `r ≤ k`, `countTypeOne k r` belongs to `countTypes k`. -/
theorem countTypeOne_mem_countTypes {k r : ℕ} (hr : r ≤ k) : countTypeOne k r ∈ countTypes k := by
  rw [mem_countTypes, countLength_eq]; simp [Nat.sub_add_cancel hr]
/-- `countTypeTwo k` is injective in `r`. -/
theorem countTypeTwo_injective (k : ℕ) : Function.Injective (countTypeTwo k) :=
  fun _ _ h ↦ by simpa using congrArg (fun f ↦ f 4) h
/-- `countTypeOne k` is injective in `r`. -/
theorem countTypeOne_injective (k : ℕ) : Function.Injective (countTypeOne k) :=
  fun _ _ h ↦ by simpa using congrArg (fun f ↦ f 3) h
/-- `countTypeTwo k` is injective on `Icc 1 k`. -/
theorem countTypeTwo_injOn (k : ℕ) :
    Set.InjOn (countTypeTwo k) (Icc 1 k) := (countTypeTwo_injective k).injOn
/-- `countTypeOne k` is injective on `Icc 1 k`. -/
theorem countTypeOne_injOn (k : ℕ) :
    Set.InjOn (countTypeOne k) (Icc 1 k) := (countTypeOne_injective k).injOn
/-- `countTypeTwo k r₁` and `countTypeOne k r₂` are distinct whenever `1 ≤ r₁`. -/
theorem countTypeTwo_ne_countTypeOne {k r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) :
    countTypeTwo k r₁ ≠ countTypeOne k r₂ := fun h ↦ by
  have h4 := congrArg (fun f ↦ f 4) h; simp only [countTypeTwo_four, countTypeOne_four] at h4; omega
/-- The `Icc 1 k` images of `countTypeTwo k` and `countTypeOne k` are disjoint. -/
theorem disjoint_image_countTypeTwo_countTypeOne (k : ℕ) :
    Disjoint ((Icc 1 k).image (countTypeTwo k)) ((Icc 1 k).image (countTypeOne k)) := by
  rw [disjoint_left]; intro m hm2 hm1
  rcases mem_image.mp hm2 with ⟨r₁, hr₁, rfl⟩; rcases mem_image.mp hm1 with ⟨r₂, _, h⟩
  exact countTypeTwo_ne_countTypeOne (mem_Icc.mp hr₁).1 h.symm

/-- The signed marginal coefficient `d_r` for `1 ≤ r ≤ k`. -/
noncomputable def coeffD (k r : ℕ) : ℝ :=
  (-1 : ℝ) ^ (r - 1) * ((2 * k + 1).choose (k - r) : ℝ) /
    ((r : ℝ) * ((2 * k + 1).choose (k - 1) : ℝ))
theorem coeffD_def (k r : ℕ) :
    coeffD k r = (-1 : ℝ) ^ (r - 1) * ((2 * k + 1).choose (k - r) : ℝ) /
      ((r : ℝ) * ((2 * k + 1).choose (k - 1) : ℝ)) := by rfl
/-- The target signed measure `q` on `k`-count types. -/
noncomputable def signedPatternQ (k : ℕ) (m : Fin 5 → ℕ) : ℝ :=
  (∑ r ∈ Icc 1 k, if m = countTypeTwo k r then coeffD k r else 0) +
    (∑ r ∈ Icc 1 k, if m = countTypeOne k r then -2 * coeffD k r else 0)
theorem signedPatternQ_def (k : ℕ) (m : Fin 5 → ℕ) :
    signedPatternQ k m = (∑ r ∈ Icc 1 k, if m = countTypeTwo k r then coeffD k r else 0) +
      (∑ r ∈ Icc 1 k, if m = countTypeOne k r then -2 * coeffD k r else 0) := by rfl
@[simp, grind =] theorem signedPatternQ_countTypeTwo {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    signedPatternQ k (countTypeTwo k r) = coeffD k r := by
  rw [signedPatternQ_def, sum_eq_single r
    (fun _ _ hr' ↦ by simp [(countTypeTwo_injective k).ne hr'.symm])
    (fun hr ↦ False.elim (hr (mem_Icc.mpr ⟨hr1, hrk⟩))),
    sum_eq_zero (fun _ _ ↦ ite_eq_right (countTypeTwo_ne_countTypeOne hr1)), add_zero]; simp
@[simp, grind =] theorem signedPatternQ_countTypeOne {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    signedPatternQ k (countTypeOne k r) = -2 * coeffD k r := by
  rw [signedPatternQ_def, sum_eq_zero (fun _ hr' ↦
      ite_eq_right (countTypeTwo_ne_countTypeOne (mem_Icc.mp hr').1).symm),
    sum_eq_single r (fun _ _ hr' ↦ by simp [(countTypeOne_injective k).ne hr'.symm])
      (fun hr ↦ False.elim (hr (mem_Icc.mpr ⟨hr1, hrk⟩))), zero_add]; simp
/-- `signedPatternQ k` vanishes outside the `countTypeTwo k` and `countTypeOne k` families. -/
theorem signedPatternQ_eq_zero {k : ℕ} {m : Fin 5 → ℕ}
    (h2 : ∀ r ∈ Icc 1 k, m ≠ countTypeTwo k r) (h1 : ∀ r ∈ Icc 1 k, m ≠ countTypeOne k r) :
    signedPatternQ k m = 0 := by
  rw [signedPatternQ_def, sum_eq_zero (fun r hr ↦ ite_eq_right (h2 r hr)),
    sum_eq_zero (fun r hr ↦ ite_eq_right (h1 r hr)), add_zero]
/-- Pairing `signedPatternQ k` against any `φ` over `countTypes k`. -/
theorem sum_countTypes_signedPatternQ_mul (k : ℕ) (φ : (Fin 5 → ℕ) → ℝ) :
    ∑ m ∈ countTypes k, signedPatternQ k m * φ m =
      ∑ r ∈ Icc 1 k, coeffD k r * φ (countTypeTwo k r) -
        2 * ∑ r ∈ Icc 1 k, coeffD k r * φ (countTypeOne k r) := by
  classical
  have hsplit : ∀ m ∈ countTypes k, signedPatternQ k m * φ m =
      (∑ r ∈ Icc 1 k, if m = countTypeTwo k r then coeffD k r * φ m else 0) +
        (∑ r ∈ Icc 1 k, if m = countTypeOne k r then -2 * coeffD k r * φ m else 0) := fun m _ ↦ by
    rw [signedPatternQ_def, add_mul, sum_mul, sum_mul]
    congr 1 <;> refine sum_congr rfl fun _ _ ↦ ?_ <;> split_ifs <;> simp
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_comm, sum_comm (s := countTypes k) (t := Icc 1 k)]
  have h2 : ∑ r ∈ Icc 1 k, ∑ m ∈ countTypes k, (if m = countTypeTwo k r then coeffD k r * φ m
      else 0) = ∑ r ∈ Icc 1 k, coeffD k r * φ (countTypeTwo k r) := sum_congr rfl fun r hr ↦ by
    rw [sum_ite_eq']; simp [countTypeTwo_mem_countTypes (mem_Icc.mp hr).2]
  have h1 : ∑ r ∈ Icc 1 k, ∑ m ∈ countTypes k, (if m = countTypeOne k r then -2 * coeffD k r * φ m
      else 0) = -2 * ∑ r ∈ Icc 1 k, coeffD k r * φ (countTypeOne k r) := by
    rw [mul_sum]; refine sum_congr rfl fun r hr ↦ ?_
    rw [sum_ite_eq']; simp only [countTypeOne_mem_countTypes (mem_Icc.mp hr).2, ↓reduceIte]; ring
  rw [h2, h1]; ring

/-! ### Falling-factorial binomial polynomials and `polyPhi` -/

/-- The falling-factorial binomial polynomial `x (x - 1) ... (x - r + 1) / r !` over `ℝ`. -/
noncomputable def choosePoly (r : ℕ) : ℝ[X] := Polynomial.C ((r ! : ℝ)⁻¹) * descPochhammer ℝ r
theorem choosePoly_def (r : ℕ) :
    choosePoly r = Polynomial.C ((r ! : ℝ)⁻¹) * descPochhammer ℝ r := by rfl
@[simp, grind =] theorem choosePoly_zero : choosePoly 0 = 1 := by simp [choosePoly]
/-- Evaluating `choosePoly r` at `(n : ℝ)` recovers `(n.choose r : ℝ)`. -/
@[simp, grind =] theorem choosePoly_eval_natCast (n r : ℕ) :
    (choosePoly r).eval (n : ℝ) = (n.choose r : ℝ) := by
  rw [choosePoly_def, eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div ℝ n r, div_eq_inv_mul]
/-- `choosePoly r` has exact degree `r`. -/
theorem choosePoly_natDegree (r : ℕ) : (choosePoly r).natDegree = r :=
  (natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)))).trans
    (descPochhammer_natDegree ℝ r)
/-- `choosePoly r` has degree at most `r`. -/
theorem choosePoly_natDegree_le (r : ℕ) :
    (choosePoly r).natDegree ≤ r := (choosePoly_natDegree r).le
/-- Value of `choosePoly r` at `0`. -/
theorem choosePoly_eval_zero (r : ℕ) : (choosePoly r).eval 0 = if r = 0 then 1 else 0 := by
  rw [choosePoly_def, eval_mul, eval_C, descPochhammer_eval_zero]; split_ifs with hr <;> simp [hr]
/-- Value of `choosePoly 0` at `0`. -/
theorem choosePoly_zero_eval_zero : (choosePoly 0).eval 0 = 1 := by simp
@[simp, grind =] theorem choosePoly_ne_zero_eval_zero {r : ℕ} (hr : r ≠ 0) :
    (choosePoly r).eval 0 = 0 := by simp [choosePoly_eval_zero, hr]
/-- Derivative of `choosePoly r` at `0` equals `(-1)^(r - 1) / r` for `1 ≤ r`. -/
theorem derivative_choosePoly_eval_zero {r : ℕ} (hr : 1 ≤ r) :
    (Polynomial.derivative (choosePoly r)).eval 0 = (-1 : ℝ) ^ (r - 1) / (r : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [choosePoly_def, derivative_C_mul, eval_mul, eval_C, descPochhammer_succ_left,
    derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero,
    eval_comp, eval_sub, eval_X, eval_one, zero_sub, descPochhammer_eval_eq_prod_range]
  have hprod : (∏ j ∈ range m, (-1 - (j : ℝ))) = (-1 : ℝ) ^ m * (m ! : ℝ) := by
    have hterm : ∀ j ∈ range m, (-1 - (j : ℝ)) = (-1 : ℝ) * ((j + 1 : ℕ) : ℝ) :=
      fun _ _ ↦ by push_cast; ring
    rw [prod_congr rfl hterm, prod_mul_distrib, prod_const, card_range, ← Nat.cast_prod,
      prod_range_add_one_eq_factorial]
  rw [hprod, Nat.add_sub_cancel, Nat.factorial_succ]
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hmfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  push_cast; field_simp [hm1, hmfac]

private lemma totalDegree_eval₂_C_X {σ : Type*} (p : ℝ[X]) (a : σ) :
    (p.eval₂ MvPolynomial.C (MvPolynomial.X a)).totalDegree ≤ p.natDegree := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  change (eval₂RingHom MvPolynomial.C (MvPolynomial.X a)
    (∑ i ∈ range (p.natDegree + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i)).totalDegree ≤ _
  rw [map_sum]; refine MvPolynomial.totalDegree_finsetSum_le fun i hi ↦ ?_
  simp only [map_mul, map_pow, coe_eval₂RingHom, eval₂_C, eval₂_X]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X_pow]
    exact Nat.lt_succ_iff.mp (mem_range.mp hi))
private lemma eval_eval₂_C_X {σ : Type*} (x : σ → ℝ) (a : σ) (p : ℝ[X]) :
    MvPolynomial.eval x (p.eval₂ MvPolynomial.C (MvPolynomial.X a)) = p.eval (x a) := by
  change (MvPolynomial.eval x) ((eval₂RingHom MvPolynomial.C (MvPolynomial.X a)) p) = _
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, eval_add] | monomial n r => simp
private lemma eval_aeval_real {σ τ : Type*} (f : σ → MvPolynomial τ ℝ) (x : τ → ℝ)
    (P : MvPolynomial σ ℝ) : (MvPolynomial.aeval f P).eval x = P.eval (fun i ↦ (f i).eval x) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp | add p q hp hq => simp [hp, hq] | mul_X p i hp => simp [hp]
private lemma eval_poly_eval₂_real {σ : Type*} (f : σ → ℝ[X]) (t : ℝ) (P : MvPolynomial σ ℝ) :
    (P.eval₂ Polynomial.C f).eval t = P.eval (fun i ↦ (f i).eval t) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp | add p q hp hq => simp [hp, hq] | mul_X p i hp => simp [hp]

/-- The annihilating polynomial `P_φ(x) = ∑ m ∈ M_k, φ(m) ∏ a, choose(x_a, m_a)`. -/
noncomputable def polyPhi (k : ℕ) (φ : (Fin 5 → ℕ) → ℝ) : MvPolynomial (Fin 5) ℝ :=
  ∑ m ∈ countTypes k,
    MvPolynomial.C (φ m) * ∏ a : Fin 5, (choosePoly (m a)).eval₂ MvPolynomial.C (MvPolynomial.X a)
theorem polyPhi_def (k : ℕ) (φ : (Fin 5 → ℕ) → ℝ) :
    polyPhi k φ = ∑ m ∈ countTypes k,
      MvPolynomial.C (φ m) *
        ∏ a : Fin 5, (choosePoly (m a)).eval₂ MvPolynomial.C (MvPolynomial.X a) := by rfl
/-- Evaluating `polyPhi k φ` at `(N : Fin 5 → ℝ)` yields the hypergeometric sum `(K^* φ)(N)`. -/
theorem polyPhi_eval_natCast (k : ℕ) (φ : (Fin 5 → ℕ) → ℝ) (N : Fin 5 → ℕ) :
    (polyPhi k φ).eval (fun a ↦ (N a : ℝ)) =
      ∑ m ∈ countTypes k, φ m * ∏ a : Fin 5, ((N a).choose (m a) : ℝ) := by
  simp only [polyPhi_def, MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_prod, eval_eval₂_C_X, choosePoly_eval_natCast]
/-- The multivariate polynomial `polyPhi k φ` has total degree at most `k`. -/
theorem totalDegree_polyPhi_le (k : ℕ) (φ : (Fin 5 → ℕ) → ℝ) : (polyPhi k φ).totalDegree ≤ k := by
  rw [polyPhi_def]; refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ a : Fin 5, ((choosePoly (m a)).eval₂ MvPolynomial.C (MvPolynomial.X a)).totalDegree
      ≤ ∑ a : Fin 5, (choosePoly (m a)).natDegree :=
        sum_le_sum fun a _ ↦ totalDegree_eval₂_C_X (choosePoly (m a)) a
    _ ≤ ∑ a : Fin 5, m a := sum_le_sum fun a _ ↦ choosePoly_natDegree_le (m a)
    _ = k := mem_countTypes.mp hm

/-! ### Polynomial interpolation on odd-length integer slices -/

private lemma polynomial_eq_of_eval_eq (p q : ℝ[X]) (h : ∀ s : ℝ, p.eval s = q.eval s) : p = q :=
  sub_eq_zero.mp (eq_zero_of_infinite_isRoot _ (Set.infinite_univ.mono fun s _ ↦ by simp [h s]))
private lemma polynomial_const_of_periodic_one (F : ℝ[X])
    (hper : ∀ z : ℝ, F.eval (z + 1) = F.eval z) : ∀ z : ℝ, F.eval z = F.eval 0 := by
  have hnat : ∀ n : ℕ, F.eval (n : ℝ) = F.eval 0 := fun n ↦ by
    induction n with | zero => simp | succ n ih => rw [Nat.cast_succ, hper, ih]
  have hconst : F - Polynomial.C (F.eval 0) = 0 := eq_zero_of_infinite_isRoot _
    ((Set.infinite_range_of_injective Nat.cast_injective).mono
      (by rintro _ ⟨n, rfl⟩; simp [IsRoot, hnat n]))
  exact fun z ↦ by simpa [sub_eq_zero] using congrArg (eval z) hconst
private lemma totalDegree_aeval_le_of_totalDegree_le_one {σ τ : Type*}
    {f : σ → MvPolynomial τ ℝ} (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial σ ℝ) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod, map_prod]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ d.support, (MvPolynomial.aeval f (MvPolynomial.X i ^ d i)).totalDegree
      = ∑ i ∈ d.support, (f i ^ d i).totalDegree := by simp
    _ ≤ ∑ i ∈ d.support, d i * (f i).totalDegree :=
        sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ i ∈ d.support, d i * 1 := sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hf i)
    _ ≤ P.totalDegree := by simpa only [mul_one, Finsupp.sum] using MvPolynomial.le_totalDegree hd

private lemma totalDegree_aeval_add_C_sub_self_le {σ : Type*} (c : σ → ℝ) (P : MvPolynomial σ ℝ) :
    (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (c i)) P - P).totalDegree ≤
      P.totalDegree - 1 := by
  classical
  let T : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
    MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (c i))
  have hT_deg : ∀ Q : MvPolynomial σ ℝ, (T Q).totalDegree ≤ Q.totalDegree :=
    totalDegree_aeval_le_of_totalDegree_le_one
      fun i ↦ (MvPolynomial.totalDegree_add _ _).trans (by simp)
  have hmon : ∀ (n : ℕ) (d : σ →₀ ℕ) (r : ℝ), (d.sum fun _ e ↦ e) = n →
      (T (MvPolynomial.monomial d r) - MvPolynomial.monomial d r).totalDegree ≤ n - 1 ∧
        (n = 0 → T (MvPolynomial.monomial d r) = MvPolynomial.monomial d r) := fun n ↦ by
    induction n with
    | zero =>
      intro d r hd
      have hd0 : d = 0 := Finsupp.ext fun i ↦ by_contra fun hi ↦ by
        have hpos : 0 < d.sum fun _ e ↦ e := sum_pos' (fun _ _ ↦ Nat.zero_le _)
          ⟨i, Finsupp.mem_support_iff.mpr hi, Nat.pos_of_ne_zero hi⟩
        rw [hd] at hpos; exact Nat.not_lt_zero 0 hpos
      subst hd0; simp [T]
    | succ k ih =>
      intro d r hd; refine ⟨?_, fun h0 ↦ absurd h0 (Nat.succ_ne_zero k)⟩
      obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr
        (fun h0 : d = 0 ↦ by rw [h0, Finsupp.sum_zero_index] at hd; exact Nat.zero_ne_add_one k hd)
      have ha_pos : 1 ≤ d a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
      let d' : σ →₀ ℕ := d - Finsupp.single a 1
      have hd_eq : d' + Finsupp.single a 1 = d := by
        ext i; by_cases hi : i = a <;> simp [d', hi]; omega
      have hdk : (d'.sum fun _ e ↦ e) = k := by
        have h := congrArg (Finsupp.sum · (fun (_ : σ) (e : ℕ) ↦ e)) hd_eq
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hd,
          Finsupp.sum_single_index rfl] at h; omega
      rw [show MvPolynomial.monomial d r = MvPolynomial.monomial d' r * MvPolynomial.X a by
          rw [← hd_eq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one],
        map_mul, show T (MvPolynomial.monomial d' r) * T (MvPolynomial.X a) -
          MvPolynomial.monomial d' r * MvPolynomial.X a =
          (T (MvPolynomial.monomial d' r) - MvPolynomial.monomial d' r) * T (MvPolynomial.X a) +
            MvPolynomial.monomial d' r * (T (MvPolynomial.X a) - MvPolynomial.X a) by ring]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · by_cases hk0 : k = 0
        · simp [(ih d' r hdk).2 hk0]
        · exact (MvPolynomial.totalDegree_mul _ _).trans (by
            have := (ih d' r hdk).1
            have := (hT_deg (MvPolynomial.X a)).trans (MvPolynomial.totalDegree_X a).le; omega)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by
          have := (MvPolynomial.totalDegree_monomial_le d' r).trans
            (by simpa [Function.id_def] using hdk.le)
          have h2 : (T (MvPolynomial.X a) - MvPolynomial.X a).totalDegree = 0 := by simp [T]
          omega)
  calc (T P - P).totalDegree
      = (∑ d ∈ P.support, (T (MvPolynomial.monomial d (P.coeff d)) -
          MvPolynomial.monomial d (P.coeff d))).totalDegree := by
        conv_lhs => rw [P.as_sum, map_sum, ← sum_sub_distrib]
    _ ≤ P.totalDegree - 1 := MvPolynomial.totalDegree_finsetSum_le fun d hd ↦
        (hmon (d.sum fun _ e ↦ e) d (P.coeff d) rfl).1.trans
          (Nat.sub_le_sub_right (MvPolynomial.le_totalDegree hd) 1)

private noncomputable abbrev dirDiff (p q : Fin 5 → ℕ) : Fin 5 → ℝ := fun i ↦ (p i : ℝ) - (q i : ℝ)
private noncomputable abbrev dirU : Fin 5 → ℝ := dirDiff ![1, 0, 0, 0, 1] ![0, 0, 2, 0, 0]
private noncomputable abbrev dirV : Fin 5 → ℝ := dirDiff ![0, 1, 0, 1, 0] ![0, 0, 2, 0, 0]
private noncomputable abbrev dirW : Fin 5 → ℝ := dirDiff ![0, 1, 0, 0, 1] ![0, 0, 1, 1, 0]
private noncomputable abbrev dirW' : Fin 5 → ℝ := dirDiff ![1, 0, 0, 1, 0] ![0, 1, 1, 0, 0]
private lemma dir_props_all :
    (countLength ![1, 0, 0, 0, 1] = 2 ∧ countLength ![0, 0, 2, 0, 0] = 2 ∧
      countWeight ![1, 0, 0, 0, 1] = 0 ∧ countWeight ![0, 0, 2, 0, 0] = 0) ∧
    (countLength ![0, 1, 0, 1, 0] = 2 ∧ countLength ![0, 0, 2, 0, 0] = 2 ∧
      countWeight ![0, 1, 0, 1, 0] = 0 ∧ countWeight ![0, 0, 2, 0, 0] = 0) ∧
    (countLength ![0, 1, 0, 0, 1] = 2 ∧ countLength ![0, 0, 1, 1, 0] = 2 ∧
      countWeight ![0, 1, 0, 0, 1] = 1 ∧ countWeight ![0, 0, 1, 1, 0] = 1) ∧
    (countLength ![1, 0, 0, 1, 0] = 2 ∧ countLength ![0, 1, 1, 0, 0] = 2 ∧
      countWeight ![1, 0, 0, 1, 0] = -1 ∧ countWeight ![0, 1, 1, 0, 0] = -1) := by decide
private lemma dir_length_weight {p q : Fin 5 → ℕ} {s : ℤ}
    (h : countLength p = 2 ∧ countLength q = 2 ∧ countWeight p = s ∧ countWeight q = s) :
    countLengthR (dirDiff p q) = 0 ∧ countWeightR (dirDiff p q) = 0 := by
  rw [show dirDiff p q = (fun i ↦ (p i : ℝ)) - (fun i ↦ (q i : ℝ)) from rfl,
    countLengthR_sub, countWeightR_sub, countLengthR_natCast, countLengthR_natCast,
    countWeightR_natCast, countWeightR_natCast, h.1, h.2.1, h.2.2.1, h.2.2.2, sub_self, sub_self]
  exact ⟨rfl, rfl⟩
private lemma add_smul_lw {x d : Fin 5 → ℝ} {n b : ℝ} (hxL : countLengthR x = n)
    (hxW : countWeightR x = b) (hd : countLengthR d = 0 ∧ countWeightR d = 0) (t : ℝ) :
    countLengthR (x + t • d) = n ∧ countWeightR (x + t • d) = b :=
  ⟨by rw [countLengthR_add, countLengthR_smul, hxL, hd.1, mul_zero, add_zero],
   by rw [countWeightR_add, countWeightR_smul, hxW, hd.2, mul_zero, add_zero]⟩
private lemma exists_nat_slice_point (L : ℕ) {b : ℤ} (hb : b ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) :
    ∃ N : Fin 5 → ℕ, countLength N = 2 * L + 1 ∧ countWeight N = b := by
  have ha : ∃ a : Fin 5, alphabetVal a = b := by
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> first
      | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩
  rcases ha with ⟨a₀, rfl⟩
  exact ⟨fun i ↦ (if i = a₀ then 1 else 0) + (if i = 2 then 2 * L else 0),
    by simp [countLength, sum_add_distrib]; ring, by simp [countWeight, mul_add, sum_add_distrib]⟩
private lemma inv_along_pair {l : ℕ} (P : MvPolynomial (Fin 5) ℝ)
    (ih : ∀ Q : MvPolynomial (Fin 5) ℝ, Q.totalDegree ≤ l →
      ∀ b ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), (∀ N : Fin 5 → ℕ, countLength N = 2 * l + 1 →
        countWeight N = b → Q.eval (fun a ↦ (N a : ℝ)) = 0) →
      ∀ x : Fin 5 → ℝ, countLengthR x = (2 * l + 1 : ℝ) → countWeightR x = (b : ℝ) → Q.eval x = 0)
    {b : ℤ} (hvan : ∀ N : Fin 5 → ℕ, countLength N = 2 * (l + 1) + 1 → countWeight N = b →
      P.eval (fun a ↦ (N a : ℝ)) = 0)
    {p q : Fin 5 → ℕ} {s : ℤ}
    (hpq : countLength p = 2 ∧ countLength q = 2 ∧ countWeight p = s ∧ countWeight q = s)
    (hbs : b - s ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) (hdeg : P.totalDegree ≤ l + 1)
    {y : Fin 5 → ℝ} (hyL : countLengthR y = (2 * (l + 1) + 1 : ℝ)) (hyW : countWeightR y = (b : ℝ))
    (t : ℝ) : P.eval (y + t • fun i ↦ (p i : ℝ) - (q i : ℝ)) = P.eval y := by
  let d : Fin 5 → ℝ := fun i ↦ (p i : ℝ) - (q i : ℝ)
  have hd := dir_length_weight hpq
  let F : ℝ[X] :=
    P.eval₂ Polynomial.C (fun i ↦ Polynomial.C (y i) + Polynomial.C (d i) * Polynomial.X)
  have hF : ∀ z : ℝ, F.eval z = P.eval (y + z • d) := fun z ↦ by
    rw [eval_poly_eval₂_real]; simp only [eval_add, eval_mul, eval_C, eval_X]
    rw [show (fun i ↦ y i + d i * z) = y + z • d by ext i; simp [mul_comm (d i) z]]
  have hper : ∀ z : ℝ, F.eval (z + 1) = F.eval z := fun z ↦ by
    rw [hF (z + 1), hF z, show y + (z + 1) • d = (y + z • d) + d by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
    let w := y + z • d
    have hlw := add_smul_lw hyL hyW hd z
    let Tp := MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (p i : ℝ)) P
    let Tq := MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (q i : ℝ)) P
    let Q := Tp - Tq
    have hQ_deg : Q.totalDegree ≤ l := by
      rw [show Q = (Tp - P) - (Tq - P) by ring]
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
        ((totalDegree_aeval_add_C_sub_self_le _ P).trans (by omega))
        ((totalDegree_aeval_add_C_sub_self_le _ P).trans (by omega)))
    have hQ_eval : ∀ u : Fin 5 → ℝ, Q.eval u =
        P.eval (u + fun i ↦ (p i : ℝ)) - P.eval (u + fun i ↦ (q i : ℝ)) := fun u ↦ by
      change (MvPolynomial.eval u) (Tp - Tq) = _
      rw [map_sub, eval_aeval_real, eval_aeval_real]
      simp only [MvPolynomial.eval_add, MvPolynomial.eval_X, MvPolynomial.eval_C]; rfl
    have hQ_nat : ∀ M : Fin 5 → ℕ, countLength M = 2 * l + 1 → countWeight M = b - s →
        Q.eval (fun i ↦ (M i : ℝ)) = 0 := fun M hML hMW ↦ by
      rw [hQ_eval,
        show (fun i ↦ (M i : ℝ)) + (fun i ↦ (p i : ℝ)) = fun i ↦ ((M + p) i : ℝ) by ext i; simp,
        show (fun i ↦ (M i : ℝ)) + (fun i ↦ (q i : ℝ)) = fun i ↦ ((M + q) i : ℝ) by ext i; simp,
        hvan (M + p) (by rw [countLength_add, hML, hpq.1]; ring)
          (by rw [countWeight_add, hMW, hpq.2.2.1]; ring),
        hvan (M + q) (by rw [countLength_add, hML, hpq.2.1]; ring)
          (by rw [countWeight_add, hMW, hpq.2.2.2]; ring), sub_self]
    have hQ_real := ih Q hQ_deg (b - s) hbs hQ_nat (w - fun i ↦ (q i : ℝ))
      (by rw [countLengthR_sub, countLengthR_natCast, hlw.1, hpq.2.1]; push_cast; ring)
      (by rw [countWeightR_sub, countWeightR_natCast, hlw.2, hpq.2.2.2]; push_cast; ring)
    rw [hQ_eval, show (w - fun i ↦ (q i : ℝ)) + (fun i ↦ (p i : ℝ)) = w + d by
        ext i; simp [d]; ring,
      show (w - fun i ↦ (q i : ℝ)) + (fun i ↦ (q i : ℝ)) = w by ext i; simp] at hQ_real
    exact sub_eq_zero.mp hQ_real
  have hconst := polynomial_const_of_periodic_one F hper t
  rw [hF t, hF 0, zero_smul, add_zero] at hconst; exact hconst
/-- **Interpolation fact**: if `P : MvPolynomial (Fin 5) ℝ` has `totalDegree ≤ L` and vanishes
on all natural count vectors of length `2 * L + 1` and weight `b ∈ {-2, -1, 0, 1, 2}`, then `P`
vanishes on the entire real affine slice `{x | countLengthR x = 2 * L + 1 ∧ countWeightR x = b}`. -/
theorem eval_eq_zero_of_vanish_nat_slice :
    ∀ (L : ℕ) (P : MvPolynomial (Fin 5) ℝ), P.totalDegree ≤ L →
      ∀ b : ℤ, b ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) →
      (∀ N : Fin 5 → ℕ, countLength N = 2 * L + 1 → countWeight N = b →
        P.eval (fun a ↦ (N a : ℝ)) = 0) →
      ∀ x : Fin 5 → ℝ, countLengthR x = (2 * L + 1 : ℝ) → countWeightR x = (b : ℝ) →
        P.eval x = 0 := by
  intro L; induction L with
  | zero =>
    intro P hdeg b hb hvan x _ _; obtain ⟨N₀, hN₀L, hN₀W⟩ := exists_nat_slice_point 0 hb
    have h0 := hvan N₀ hN₀L hN₀W
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg),
      MvPolynomial.eval_C] at h0 ⊢; exact h0
  | succ l ih =>
    intro P hdeg b hb hvan x hxL hxW
    obtain ⟨N₀, hN₀L, hN₀W⟩ := exists_nat_slice_point (l + 1) hb
    let x₀ : Fin 5 → ℝ := fun i ↦ (N₀ i : ℝ)
    have hx₀L : countLengthR x₀ = (2 * (l + 1) + 1 : ℝ) := by
      rw [countLengthR_natCast, hN₀L]; push_cast; rfl
    have hx₀W : countWeightR x₀ = (b : ℝ) := by rw [countWeightR_natCast, hN₀W]
    have hyL : countLengthR (x - x₀) = 0 := by rw [countLengthR_sub, hxL, hx₀L]; push_cast; ring
    have hyW : countWeightR (x - x₀) = 0 := by rw [countWeightR_sub, hxW, hx₀W, sub_self]
    have hthird : ∃ (d₃ : Fin 5 → ℝ) (α β γ : ℝ), (∀ y, countLengthR y = (2 * (l + 1) + 1 : ℝ) →
        countWeightR y = (b : ℝ) → ∀ t : ℝ, P.eval (y + t • d₃) = P.eval y) ∧
        x - x₀ = α • dirU + β • dirV + γ • d₃ := by
      rw [countLengthR_eq] at hyL; rw [countWeightR_eq] at hyW; simp only [Pi.sub_apply] at hyL hyW
      simp only [mem_insert, mem_singleton] at hb
      by_cases hb0 : 0 ≤ b
      · have hbs : b - 1 ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
          rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp at hb0 ⊢
        refine ⟨dirW, (x - x₀) 0, (x - x₀) 1 - (x - x₀) 4 + (x - x₀) 0, (x - x₀) 4 - (x - x₀) 0,
          fun _ hyL' hyW' t ↦ inv_along_pair P ih hvan dir_props_all.2.2.1 hbs hdeg hyL' hyW' t,
          by ext i; fin_cases i <;> simp [dirU, dirV, dirW, dirDiff] <;> linarith⟩
      · have hbs : b - (-1) ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
          rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp at hb0 ⊢
        refine ⟨dirW', (x - x₀) 4, (x - x₀) 1 + (x - x₀) 0 - (x - x₀) 4, (x - x₀) 0 - (x - x₀) 4,
          fun _ hyL' hyW' t ↦ inv_along_pair P ih hvan dir_props_all.2.2.2 hbs hdeg hyL' hyW' t,
          by ext i; fin_cases i <;> simp [dirU, dirV, dirW', dirDiff] <;> linarith⟩
    rcases hthird with ⟨d₃, α, β, γ, hinv_d₃, hdecomp⟩
    have hx_eq : x = ((x₀ + α • dirU) + β • dirV) + γ • d₃ := by
      rw [show x = x₀ + (x - x₀) by ext i; simp, hdecomp]; ext i; simp [add_assoc]
    have hx1 := add_smul_lw hx₀L hx₀W (dir_length_weight dir_props_all.1) α
    have hx2 := add_smul_lw hx1.1 hx1.2 (dir_length_weight dir_props_all.2.1) β
    rw [hx_eq, hinv_d₃ _ hx2.1 hx2.2 γ,
      inv_along_pair P ih hvan dir_props_all.2.1 (by simpa using hb) hdeg hx1.1 hx1.2 β,
      inv_along_pair P ih hvan dir_props_all.1 (by simpa using hb) hdeg hx₀L hx₀W α,
      hvan N₀ hN₀L hN₀W]

/-! ### Hyperplane factorization and line derivatives -/

private noncomputable def affineCoordMap (n : ℝ) : Fin 5 → MvPolynomial (Fin 4) ℝ :=
  ![MvPolynomial.X 1, MvPolynomial.X 2,
    MvPolynomial.C n - MvPolynomial.C 3 * MvPolynomial.X 1 -
      MvPolynomial.C 2 * MvPolynomial.X 2 - MvPolynomial.X 0 + MvPolynomial.X 3,
    MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1 +
      MvPolynomial.X 2 - MvPolynomial.C 2 * MvPolynomial.X 3, MvPolynomial.X 3]
private lemma totalDegree_affineCoordMap_le_one (n : ℝ) (i : Fin 5) :
    (affineCoordMap n i).totalDegree ≤ 1 := by
  have hCX : ∀ (a : ℝ) (j : Fin 4), (MvPolynomial.C a * MvPolynomial.X j).totalDegree ≤ 1 :=
    fun a j ↦ (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  fin_cases i <;> simp only [affineCoordMap]
  · simp
  · simp
  · exact (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans
      (max_le ((MvPolynomial.totalDegree_sub _ _).trans (max_le
        ((MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (hCX 3 1))) (hCX 2 2)))
        (by simp))) (by simp))
  · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (hCX 2 1))) (by simp)))
      (hCX 2 3))
  · simp
private noncomputable def countWeightPoly : MvPolynomial (Fin 5) ℝ :=
  ∑ a : Fin 5, MvPolynomial.C (alphabetVal a : ℝ) * MvPolynomial.X a
private lemma totalDegree_countWeightPoly_le_one : countWeightPoly.totalDegree ≤ 1 :=
  MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
    (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
/-- **Hyperplane factorization**: if `P : MvPolynomial (Fin 5) ℝ` vanishes on the zero-sum slice
`{x | countLengthR x = n ∧ countWeightR x = 0}`, then on `{x | countLengthR x = n}` it factors
as `P(x) = countWeightR x * R(x)` for a polynomial `R` with `R.totalDegree ≤ P.totalDegree - 1`. -/
theorem exists_poly_factor_countWeight_of_vanish (n : ℕ) (P : MvPolynomial (Fin 5) ℝ)
    (hvan : ∀ x : Fin 5 → ℝ, countLengthR x = (n : ℝ) → countWeightR x = 0 → P.eval x = 0) :
    ∃ R : MvPolynomial (Fin 5) ℝ,
      R.totalDegree ≤ P.totalDegree - 1 ∧
        ∀ x : Fin 5 → ℝ, countLengthR x = (n : ℝ) → P.eval x = countWeightR x * R.eval x := by
  let Ptilde : MvPolynomial (Fin 4) ℝ := MvPolynomial.aeval (affineCoordMap (n : ℝ)) P
  have hPtilde_deg : Ptilde.totalDegree ≤ P.totalDegree :=
    totalDegree_aeval_le_of_totalDegree_le_one (totalDegree_affineCoordMap_le_one (n : ℝ)) P
  let G : (MvPolynomial (Fin 3) ℝ)[X] := MvPolynomial.finSuccEquiv ℝ 3 Ptilde
  have hG0 : G.coeff 0 = 0 := MvPolynomial.funext fun s ↦ by
    let x : Fin 5 → ℝ :=
      ![s 0, s 1, (n : ℝ) - 3 * s 0 - 2 * s 1 + s 2, 2 * s 0 + s 1 - 2 * s 2, s 2]
    have hPtilde_eval : Ptilde.eval (Fin.cons 0 s) = 0 := by
      rw [eval_aeval_real, show Fin.cons (0 : ℝ) s = ![0, s 0, s 1, s 2] from
          funext fun j ↦ by fin_cases j <;> rfl,
        show (fun i ↦ (affineCoordMap (n : ℝ) i).eval (![0, s 0, s 1, s 2] : Fin 4 → ℝ)) = x by
          ext i; fin_cases i <;> simp [affineCoordMap, x]]
      exact hvan x (by rw [countLengthR_eq]; simp [x]; ring)
        (by rw [countWeightR_eq]; simp [x]; ring)
    have h_ev := MvPolynomial.eval_eq_eval_mv_eval' s 0 Ptilde
    rw [hPtilde_eval, ← coeff_zero_eq_eval_zero, coeff_map] at h_ev; exact h_ev.symm
  have hG_eq : G = Polynomial.X * G.divX := by
    have h := X_mul_divX_add G; rw [hG0, C_0, add_zero] at h; exact h.symm
  let Rtilde : MvPolynomial (Fin 4) ℝ := (MvPolynomial.finSuccEquiv ℝ 3).symm G.divX
  have hPtilde_eq : Ptilde = MvPolynomial.X 0 * Rtilde :=
    (MvPolynomial.finSuccEquiv ℝ 3).injective (by
      rw [map_mul, MvPolynomial.finSuccEquiv_X_zero, AlgEquiv.apply_symm_apply]; exact hG_eq)
  have hRtilde_deg : Rtilde.totalDegree ≤ Ptilde.totalDegree - 1 := by
    rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun d hd ↦ ?_
    have hdt : d = d.tail.cons (d 0) := (Finsupp.cons_tail d).symm
    have hcoeff_eq : Rtilde.coeff (d.tail.cons (d 0)) = Ptilde.coeff (d.tail.cons (d 0 + 1)) := by
      rw [← MvPolynomial.finSuccEquiv_coeff_coeff]; dsimp only [Rtilde]
      rw [AlgEquiv.apply_symm_apply, coeff_divX, MvPolynomial.finSuccEquiv_coeff_coeff]
    have hle := MvPolynomial.le_totalDegree
      (MvPolynomial.mem_support_iff.mpr (hcoeff_eq ▸ hdt ▸ MvPolynomial.mem_support_iff.mp hd))
    rw [Finsupp.sum_cons] at hle
    have hsum0 : d.sum (fun _ e ↦ e) = d 0 + d.tail.sum (fun _ e ↦ e) := by
      conv_lhs => rw [hdt]; rw [Finsupp.sum_cons]
    omega
  let backMap : Fin 4 → MvPolynomial (Fin 5) ℝ :=
    ![countWeightPoly, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 4]
  have hback_deg : ∀ j : Fin 4, (backMap j).totalDegree ≤ 1 := fun j ↦ by
    fin_cases j <;> first | exact totalDegree_countWeightPoly_le_one | simp [backMap]
  let R : MvPolynomial (Fin 5) ℝ := MvPolynomial.aeval backMap Rtilde
  refine ⟨R, (totalDegree_aeval_le_of_totalDegree_le_one hback_deg Rtilde).trans
    (hRtilde_deg.trans (Nat.sub_le_sub_right hPtilde_deg 1)), fun x hxL ↦ ?_⟩
  let v : Fin 4 → ℝ := ![countWeightR x, x 0, x 1, x 4]
  have hv_aff : (fun i ↦ (affineCoordMap (n : ℝ) i).eval v) = x := by
    rw [countLengthR_eq] at hxL; have hv0 := countWeightR_eq x
    ext i; fin_cases i <;> simp [affineCoordMap, v] <;> linarith [hv0]
  rw [show P.eval x = Ptilde.eval v by rw [eval_aeval_real, hv_aff], hPtilde_eq,
    MvPolynomial.eval_mul, MvPolynomial.eval_X, show R.eval x = Rtilde.eval v by
      rw [eval_aeval_real, show (fun j ↦ (backMap j).eval x) = v by
        ext j; fin_cases j <;> simp [backMap, v, countWeightPoly, countWeightR_def]]]
  simp [v]

private noncomputable def lineVec (n : ℕ) (isTwo : Bool) (s : ℝ) : Fin 5 → ℝ :=
  if isTwo then ![0, 0, (n : ℝ) - s, 0, s] else ![0, 0, (n : ℝ) - s, s, 0]
private noncomputable def linePoly (n : ℕ) (isTwo : Bool) : Fin 5 → ℝ[X] :=
  if isTwo then ![0, 0, Polynomial.C (n : ℝ) - Polynomial.X, 0, Polynomial.X]
  else ![0, 0, Polynomial.C (n : ℝ) - Polynomial.X, Polynomial.X, 0]
private lemma mvEval₂_polyEval₂_C_X (f : Fin 5 → ℝ[X]) (a : Fin 5) (p : ℝ[X]) :
    (p.eval₂ MvPolynomial.C (MvPolynomial.X a)).eval₂ Polynomial.C f = p.comp (f a) := by
  change (MvPolynomial.eval₂Hom Polynomial.C f)
    ((eval₂RingHom MvPolynomial.C (MvPolynomial.X a)) p) = _
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_comp] | monomial e r => simp
private lemma choosePoly_comp_zero (r : ℕ) :
    (choosePoly r).comp (0 : ℝ[X]) = if r = 0 then 1 else 0 := by
  rw [comp_zero, choosePoly_eval_zero]; split_ifs <;> simp

private lemma countTypes_eq_filter_line (k : ℕ) (isTwo : Bool) :
    {m ∈ countTypes k | m 0 = 0 ∧ m 1 = 0 ∧ m (if isTwo then 3 else 4) = 0} =
      (range (k + 1)).image (if isTwo then countTypeTwo k else countTypeOne k) := by
  ext m; simp only [mem_filter, mem_countTypes, countLength_eq, mem_image, mem_range]
  refine ⟨fun ⟨hm, h0, h1, ho⟩ ↦ ?_, ?_⟩
  · cases isTwo <;> simp only [Bool.false_eq_true, ↓reduceIte] at ho ⊢
    · exact ⟨m 3, by omega, by ext i; fin_cases i <;> simp <;> omega⟩
    · exact ⟨m 4, by omega, by ext i; fin_cases i <;> simp <;> omega⟩
  · rintro ⟨r, hr, rfl⟩; cases isTwo <;> simp [Nat.sub_add_cancel (Nat.lt_succ_iff.mp hr)]

private lemma polyPhi_eval₂_line (k n : ℕ) (φ : (Fin 5 → ℕ) → ℝ) (isTwo : Bool) :
    (polyPhi k φ).eval₂ Polynomial.C (linePoly n isTwo) =
      ∑ r ∈ Finset.range (k + 1),
        Polynomial.C (φ (if isTwo then countTypeTwo k r else countTypeOne k r)) *
          (choosePoly r * (choosePoly (k - r)).comp (Polynomial.C (n : ℝ) - Polynomial.X)) := by
  rw [polyPhi_def, MvPolynomial.eval₂_sum]
  let idx : Fin 5 := if isTwo then 4 else 3
  let other : Fin 5 := if isTwo then 3 else 4
  have hterm : ∀ m ∈ countTypes k,
      (MvPolynomial.C (φ m) * ∏ a : Fin 5,
        (choosePoly (m a)).eval₂ MvPolynomial.C (MvPolynomial.X a)).eval₂
        Polynomial.C (linePoly n isTwo) =
      if m 0 = 0 ∧ m 1 = 0 ∧ m other = 0 then Polynomial.C (φ m) *
        (choosePoly (m idx) * (choosePoly (m 2)).comp (Polynomial.C (n : ℝ) - Polynomial.X))
      else 0 := by
    intro m _; rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_prod]
    simp_rw [mvEval₂_polyEval₂_C_X]; rw [Fin.prod_univ_five]
    cases isTwo <;> simp only [idx, other, linePoly, Bool.false_eq_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, choosePoly_comp_zero] <;> split_ifs <;> simp_all [mul_comm, mul_assoc]
  rw [sum_congr rfl hterm, ← sum_filter]
  have hsub := countTypes_eq_filter_line k isTwo
  change ∑ m ∈ {m ∈ countTypes k | m 0 = 0 ∧ m 1 = 0 ∧ m (if isTwo then 3 else 4) = 0}, _ = _
  rw [hsub, sum_image]
  · refine sum_congr rfl fun r _ ↦ ?_
    cases isTwo <;> simp [idx, countTypeOne_three, countTypeOne_two, countTypeTwo_four,
      countTypeTwo_two]
  · intro r₁ _ r₂ _ h; cases isTwo
    · exact countTypeOne_injective k h
    · exact countTypeTwo_injective k h

/-- If `polyPhi k φ` vanishes on all length-`(2k + 1)` zero-sum count vectors (`k ≥ 1`), then `φ`
annihilates `signedPatternQ k` on `countTypes k`. -/
theorem sum_signedPatternQ_mul_eq_zero_of_vanish {k : ℕ} (hk : 1 ≤ k) (φ : (Fin 5 → ℕ) → ℝ)
    (hvan : ∀ N ∈ zeroSumCountVectors (2 * k + 1),
      (polyPhi k φ).eval (fun a ↦ (N a : ℝ)) = 0) :
    ∑ m ∈ countTypes k, signedPatternQ k m * φ m = 0 := by
  let n := 2 * k + 1
  have hreal : ∀ x : Fin 5 → ℝ, countLengthR x = (n : ℝ) → countWeightR x = 0 →
      (polyPhi k φ).eval x = 0 := by
    have h0 := eval_eq_zero_of_vanish_nat_slice k (polyPhi k φ) (totalDegree_polyPhi_le k φ) 0
      (by simp) (fun N hNL hNW ↦ hvan N (mem_zeroSumCountVectors.mpr ⟨hNL, hNW⟩))
    simpa [n] using h0
  obtain ⟨R, _, hfac⟩ := exists_poly_factor_countWeight_of_vanish n (polyPhi k φ) hreal
  have hev : ∀ (isTwo : Bool) (Q : MvPolynomial (Fin 5) ℝ) (s : ℝ),
      (Q.eval₂ Polynomial.C (linePoly n isTwo)).eval s = Q.eval (lineVec n isTwo s) :=
    fun isTwo Q s ↦ by
      rw [eval_poly_eval₂_real, show (fun i ↦ (linePoly n isTwo i).eval s) = lineVec n isTwo s by
        ext i; cases isTwo <;> fin_cases i <;> simp [linePoly, lineVec]]
  have heq : ∀ isTwo : Bool, (polyPhi k φ).eval₂ Polynomial.C (linePoly n isTwo) =
      (if isTwo then (2 : ℝ[X]) else 1) * Polynomial.X *
        R.eval₂ Polynomial.C (linePoly n isTwo) := fun isTwo ↦
    polynomial_eq_of_eval_eq _ _ fun s ↦ by
      have hL : countLengthR (lineVec n isTwo s) = (n : ℝ) := by
        cases isTwo <;> (rw [countLengthR_eq]; simp [lineVec])
      have hW : countWeightR (lineVec n isTwo s) = (if isTwo then 2 else 1) * s := by
        cases isTwo <;> (rw [countWeightR_eq]; simp [lineVec])
      rw [hev, hfac _ hL, hW]
      cases isTwo <;> simp only [↓reduceIte, Bool.false_eq_true, eval_mul, eval_one, eval_ofNat,
        eval_X, hev]
  have hP₀ : (polyPhi k φ).eval (lineVec n true 0) = 0 := by
    rw [show lineVec n true 0 = fun a ↦ ((![0, 0, n, 0, 0] : Fin 5 → ℕ) a : ℝ) by
      ext a; fin_cases a <;> simp [lineVec]]
    exact hvan _ (mem_zeroSumCountVectors.mpr ⟨by rw [countLength_eq]; simp [n],
      by rw [countWeight_eq]; simp⟩)
  have hφ₀ : φ ![0, 0, k, 0, 0] = 0 := by
    have hev0 := congrArg (eval 0) (polyPhi_eval₂_line k n φ true)
    rw [hev, hP₀, ← coe_evalRingHom, map_sum,
      sum_eq_single 0 (fun r _ hr ↦ by simp [hr]) (by simp)] at hev0
    simp only [↓reduceIte, coe_evalRingHom, countTypeTwo_def, Nat.sub_zero, choosePoly_zero,
      one_mul, eval_mul, eval_C, eval_comp, eval_sub, eval_X, sub_zero,
      choosePoly_eval_natCast] at hev0
    exact (mul_eq_zero.mp hev0.symm).resolve_right
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  have hd : ∀ isTwo : Bool, ∑ r ∈ Icc 1 k,
      φ (if isTwo then countTypeTwo k r else countTypeOne k r) *
        (((-1 : ℝ) ^ (r - 1) / (r : ℝ)) * (n.choose (k - r) : ℝ)) =
      (if isTwo then 2 else 1) * R.eval ![0, 0, (n : ℝ), 0, 0] := fun isTwo ↦ by
    have hsum := (polyPhi_eval₂_line k n φ isTwo).symm.trans (heq isTwo)
    have hset : range (k + 1) = insert 0 (Icc 1 k) :=
      Finset.ext fun r ↦ by simp only [mem_range, mem_insert, mem_Icc]; omega
    have hg0 : Polynomial.C (φ (if isTwo then countTypeTwo k 0 else countTypeOne k 0)) *
        (choosePoly 0 * (choosePoly (k - 0)).comp (Polynomial.C (n : ℝ) - Polynomial.X)) = 0 := by
      cases isTwo <;> simp [countTypeOne_def, countTypeTwo_def, hφ₀]
    rw [hset, sum_insert (by simp), hg0, zero_add] at hsum
    have hderiv := congrArg (fun P ↦ (derivative P).eval 0) hsum
    rw [map_sum, ← coe_evalRingHom, map_sum] at hderiv; simp only [coe_evalRingHom] at hderiv
    have hlhs : (∑ r ∈ Icc 1 k, (derivative (Polynomial.C
        (φ (if isTwo then countTypeTwo k r else countTypeOne k r)) *
          (choosePoly r * (choosePoly (k - r)).comp (Polynomial.C (n : ℝ) - Polynomial.X)))).eval
          0) = ∑ r ∈ Icc 1 k, φ (if isTwo then countTypeTwo k r else countTypeOne k r) *
          (((-1 : ℝ) ^ (r - 1) / (r : ℝ)) * (n.choose (k - r) : ℝ)) := sum_congr rfl fun r hr ↦ by
      rw [derivative_C_mul, derivative_mul, eval_mul, eval_C, eval_add, eval_mul, eval_mul,
        choosePoly_ne_zero_eval_zero (by have := (mem_Icc.mp hr).1; omega), zero_mul, add_zero,
        derivative_choosePoly_eval_zero (mem_Icc.mp hr).1, eval_comp, eval_sub, eval_C, eval_X,
        sub_zero, choosePoly_eval_natCast]
    have hrhs : (derivative ((if isTwo then (2 : ℝ[X]) else 1) * Polynomial.X *
        R.eval₂ Polynomial.C (linePoly n isTwo))).eval 0 =
        (if isTwo then 2 else 1) * R.eval ![0, 0, (n : ℝ), 0, 0] := by
      have hvec : lineVec n isTwo 0 = ![0, 0, (n : ℝ), 0, 0] := by
        cases isTwo <;> (ext i; fin_cases i <;> simp [lineVec])
      cases isTwo
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, derivative_mul, derivative_X, eval_add,
          eval_mul, eval_X, zero_mul, add_zero, hev, hvec]
      · simp only [↓reduceIte,
          show (2 : ℝ[X]) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
          mul_assoc, derivative_mul, derivative_X, one_mul, derivative_C, eval_add, eval_mul,
          eval_C, eval_X, zero_mul, zero_add, add_zero, hev, hvec]
    rw [hlhs, hrhs] at hderiv; exact hderiv
  have hd₂ := hd true; have hd₁ := hd false
  simp only [↓reduceIte, Bool.false_eq_true, one_mul] at hd₂ hd₁
  have hcm : ∀ (f : ℕ → ℝ) (r : ℕ), coeffD k r * f r =
      (f r * (((-1 : ℝ) ^ (r - 1) / (r : ℝ)) * (n.choose (k - r) : ℝ))) /
        (n.choose (k - 1) : ℝ) := fun f r ↦ by
    rw [coeffD_def]
    change (-1 : ℝ) ^ (r - 1) * (n.choose (k - r) : ℝ) / ((r : ℝ) * (n.choose (k - 1) : ℝ)) *
      f r = _; ring
  rw [sum_countTypes_signedPatternQ_mul,
    show (∑ r ∈ Icc 1 k, coeffD k r * φ (countTypeTwo k r)) =
      2 * R.eval ![0, 0, (n : ℝ), 0, 0] / (n.choose (k - 1) : ℝ) by
      simp_rw [hcm (fun r ↦ φ (countTypeTwo k r)), ← sum_div, hd₂],
    show (∑ r ∈ Icc 1 k, coeffD k r * φ (countTypeOne k r)) =
      R.eval ![0, 0, (n : ℝ), 0, 0] / (n.choose (k - 1) : ℝ) by
      simp_rw [hcm (fun r ↦ φ (countTypeOne k r)), ← sum_div, hd₁]]; ring

/-! ### Finite extension lemma -/

/-- The `k`-marginal extension operator `K : ℝ^{Z_{2k+1}} →ₗ[ℝ] ℝ^{M_k}` mapping weights `W`
on zero-sum length-`(2k+1)` count vectors to their `k`-count marginal moments. -/
noncomputable def finexMap (k : ℕ) :
    (↥(zeroSumCountVectors (2 * k + 1)) → ℝ) →ₗ[ℝ] (↥(countTypes k) → ℝ) where
  toFun W m := ∑ N : ↥(zeroSumCountVectors (2 * k + 1)),
    W N * ∏ a : Fin 5, ((N.1 a).choose (m.1 a) : ℝ)
  map_add' _ _ := by ext; simp [add_mul, sum_add_distrib]
  map_smul' _ _ := by ext; simp [mul_sum, mul_assoc]
theorem finexMap_apply (k : ℕ) (W : ↥(zeroSumCountVectors (2 * k + 1)) → ℝ)
    (m : ↥(countTypes k)) : finexMap k W m = ∑ N : ↥(zeroSumCountVectors (2 * k + 1)),
      W N * ∏ a : Fin 5, ((N.1 a).choose (m.1 a) : ℝ) := by rfl

/-- **Finite extension lemma**: for every `k ≥ 1`, there exist signed
weights `(W N)` on `zeroSumCountVectors (2 * k + 1)` realizing `signedPatternQ k` on all
`k`-count types `m ∈ countTypes k`. -/
theorem exists_weights_finex {k : ℕ} (hk : 1 ≤ k) :
    ∃ W : (Fin 5 → ℕ) → ℝ, ∀ m ∈ countTypes k,
      signedPatternQ k m =
        ∑ N ∈ zeroSumCountVectors (2 * k + 1), W N * ∏ a : Fin 5, ((N a).choose (m a) : ℝ) := by
  classical
  let qVec : ↥(countTypes k) → ℝ := fun m ↦ signedPatternQ k m.1
  have hmem : qVec ∈ LinearMap.range (finexMap k) := by
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]; intro ψ hψ
    let φ : (Fin 5 → ℕ) → ℝ := fun m ↦
      if hm : m ∈ countTypes k then ψ (Pi.single ⟨m, hm⟩ (1 : ℝ)) else 0
    have hψ_repr : ∀ v : ↥(countTypes k) → ℝ, ψ v = ∑ m : ↥(countTypes k), v m * φ m.1 := fun v ↦ by
      conv_lhs => rw [show v = ∑ m : ↥(countTypes k), v m • Pi.single m (1 : ℝ) by
        ext x; simp [Pi.single_apply], map_sum]
      simp_rw [map_smul, smul_eq_mul]; refine sum_congr rfl fun m _ ↦ ?_
      dsimp only [φ]; split_ifs with hm <;> [rfl; exact False.elim (hm m.2)]
    have hvan : ∀ N ∈ zeroSumCountVectors (2 * k + 1),
        (polyPhi k φ).eval (fun a ↦ (N a : ℝ)) = 0 := fun N hN ↦ by
      rw [polyPhi_eval_natCast]
      have hK := (Submodule.mem_dualAnnihilator ψ).mp hψ
        (finexMap k (Pi.single ⟨N, hN⟩ (1 : ℝ))) ⟨_, rfl⟩
      rw [hψ_repr] at hK
      have hfs : ∀ m : ↥(countTypes k), finexMap k (Pi.single ⟨N, hN⟩ (1 : ℝ)) m =
          ∏ a : Fin 5, ((N a).choose (m.1 a) : ℝ) := fun m ↦ by
        rw [finexMap_apply, sum_eq_single ⟨N, hN⟩ (fun _ _ hN' ↦ by simp [hN'])
          (fun hm ↦ False.elim (hm (mem_univ _)))]; simp
      simp_rw [hfs, mul_comm (∏ a : Fin 5, ((N a).choose _ : ℝ)) (φ _)] at hK
      change (∑ m ∈ (countTypes k).attach, φ m.1 * ∏ a : Fin 5, ((N a).choose (m.1 a) : ℝ)) = 0
        at hK
      rwa [sum_attach (countTypes k) (fun m ↦ φ m * ∏ a : Fin 5, ((N a).choose (m a) : ℝ))] at hK
    have hq0 := sum_signedPatternQ_mul_eq_zero_of_vanish hk φ hvan
    rw [hψ_repr]; change (∑ m ∈ (countTypes k).attach, signedPatternQ k m.1 * φ m.1) = 0
    rwa [sum_attach (countTypes k) (fun m ↦ signedPatternQ k m * φ m)]
  rcases hmem with ⟨W₀, hW₀⟩
  let W : (Fin 5 → ℕ) → ℝ :=
    fun N ↦ if hN : N ∈ zeroSumCountVectors (2 * k + 1) then W₀ ⟨N, hN⟩ else 0
  refine ⟨W, fun m hm ↦ ?_⟩
  have hm_eq := congrArg (fun f : ↥(countTypes k) → ℝ ↦ f ⟨m, hm⟩) hW₀; rw [finexMap_apply] at hm_eq
  have h1 : (∑ N : ↥(zeroSumCountVectors (2 * k + 1)), W₀ N * ∏ a : Fin 5,
      ((N.1 a).choose (m a) : ℝ)) = ∑ N ∈ (zeroSumCountVectors (2 * k + 1)).attach,
        W N.1 * ∏ a : Fin 5, ((N.1 a).choose (m a) : ℝ) := sum_congr rfl fun N _ ↦ by
    dsimp only [W]; split_ifs with hN <;> [rfl; exact False.elim (hN N.2)]
  rw [h1, sum_attach (zeroSumCountVectors (2 * k + 1))
    (fun N ↦ W N * ∏ a : Fin 5, ((N a).choose (m a) : ℝ))] at hm_eq
  exact hm_eq.symm

/-! ### Anomaly lemma -/

/-- Alternating binomial partial sum: for `1 ≤ N`,
`∑ j ∈ range (m + 1), (-1)^(m - j) * N.choose j = (N - 1).choose m`. -/
theorem sum_range_neg_one_pow_sub_mul_choose {N m : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - j) * (N.choose j : ℝ) =
      ((N - 1).choose m : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hcast : ∑ j ∈ range (m + 1), ((-1 : ℝ) ^ j * ((n + 1).choose j : ℝ)) =
      (-1 : ℝ) ^ m * (n.choose m : ℝ) := by
    simpa [Int.cast_sum] using congrArg (Int.cast : ℤ → ℝ)
      (Int.alternating_sum_range_choose_eq_choose (n := n) (m := m))
  have hterm : ∀ j ∈ range (m + 1), (-1 : ℝ) ^ (m - j) * ((n + 1).choose j : ℝ) =
      (-1 : ℝ) ^ m * ((-1 : ℝ) ^ j * ((n + 1).choose j : ℝ)) := fun j hj ↦ by
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [← mul_assoc, show (-1 : ℝ) ^ m * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (m - j) by
      conv_lhs => rw [show m = (m - j) + j from (Nat.sub_add_cancel hjm).symm,
        pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
      simp]
  rw [sum_congr rfl hterm, ← mul_sum, hcast, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp

/-- **Anomaly lemma**: for `k ≥ 1`,
`∑ r ∈ Icc 1 k, r * d_r = (k + 2) / (2k + 1)`. -/
theorem sum_mul_coeffD_eq {k : ℕ} (hk : 1 ≤ k) :
    ∑ r ∈ Finset.Icc 1 k, (r : ℝ) * coeffD k r = ((k : ℝ) + 2) / (2 * k + 1) := by
  have hden : ((2 * k + 1).choose (k - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hterm : ∀ r ∈ Icc 1 k, (r : ℝ) * coeffD k r =
      ((-1 : ℝ) ^ (r - 1) * ((2 * k + 1).choose (k - r) : ℝ)) /
        ((2 * k + 1).choose (k - 1) : ℝ) := fun r hr ↦ by
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hr).1; omega)
    rw [coeffD_def]; field_simp [hr0, hden]
  rw [sum_congr rfl hterm, ← sum_div]
  have hreindex : ∑ r ∈ Icc 1 k, (-1 : ℝ) ^ (r - 1) * ((2 * k + 1).choose (k - r) : ℝ) =
      ∑ j ∈ range ((k - 1) + 1), (-1 : ℝ) ^ ((k - 1) - j) * ((2 * k + 1).choose j : ℝ) :=
    sum_bij (fun r _ ↦ k - r) (fun r hr ↦ by have := mem_Icc.mp hr; rw [mem_range]; omega)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by have := mem_Icc.mp hr₁; have := mem_Icc.mp hr₂; omega)
      (fun j hj ↦ by have := Nat.lt_succ_iff.mp (mem_range.mp hj); exact ⟨k - j,
        mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun r hr ↦ by have := mem_Icc.mp hr; rw [show r - 1 = k - 1 - (k - r) by omega])
  rw [hreindex, sum_range_neg_one_pow_sub_mul_choose (by omega),
    show 2 * k + 1 - 1 = 2 * k by omega]
  have hchoose_real : ((2 * k).choose (k - 1) : ℝ) * (2 * k + 1) =
      ((2 * k + 1).choose (k - 1) : ℝ) * ((k : ℝ) + 2) := by
    have h := Nat.choose_mul_succ_eq (2 * k) (k - 1)
    rw [show 2 * k + 1 - (k - 1) = k + 2 by omega] at h; exact_mod_cast h
  have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hden, h2k1]; linarith
/-- Nonvanishing of the anomaly sum for `k ≥ 1`. -/
theorem sum_mul_coeffD_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    ∑ r ∈ Finset.Icc 1 k, (r : ℝ) * coeffD k r ≠ 0 := by rw [sum_mul_coeffD_eq hk]; positivity

/-! ### Explicit `k = 1` witness -/

/-- Explicit signed weight witness on `zeroSumCountVectors 3` for `k = 1`:
`-1/3` at `(0, 0, 3, 0, 0)`, `1` at `(1, 0, 1, 0, 1)`, `-1` at `(1, 0, 0, 2, 0)`, `0` elsewhere. -/
noncomputable def finexWitnessOne (N : Fin 5 → ℕ) : ℝ :=
  if N = ![0, 0, 3, 0, 0] then -1 / 3 else if N = ![1, 0, 1, 0, 1] then 1
  else if N = ![1, 0, 0, 2, 0] then -1 else 0
theorem finexWitnessOne_def (N : Fin 5 → ℕ) :
    finexWitnessOne N = if N = ![0, 0, 3, 0, 0] then -1 / 3 else if N = ![1, 0, 1, 0, 1] then 1
      else if N = ![1, 0, 0, 2, 0] then -1 else 0 := by rfl

private lemma countTypes_one_sub : countTypes 1 ⊆
    ({![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 1]} : Finset (Fin 5 → ℕ)) := by decide
private lemma signedPatternQ_one_zero_of {m : Fin 5 → ℕ} (h3 : m 3 = 0) (h4 : m 4 = 0) :
    signedPatternQ 1 m = 0 := signedPatternQ_eq_zero
  (fun r hr h ↦ by
    have hr1 : r = 1 := by simp only [mem_Icc] at hr; omega
    subst hr1; have := congrArg (fun f ↦ f 4) h; simp [h4] at this)
  (fun r hr h ↦ by
    have hr1 : r = 1 := by simp only [mem_Icc] at hr; omega
    subst hr1; have := congrArg (fun f ↦ f 3) h; simp [h3] at this)
/-- Explicit verification of the finite extension identity for `k = 1` using `finexWitnessOne`. -/
theorem finexWitnessOne_spec :
    ∀ m ∈ countTypes 1, signedPatternQ 1 m = ∑ N ∈ zeroSumCountVectors 3,
      finexWitnessOne N * ∏ a : Fin 5, ((N a).choose (m a) : ℝ) := by
  let S : Finset (Fin 5 → ℕ) := {![0, 0, 3, 0, 0], ![1, 0, 1, 0, 1], ![1, 0, 0, 2, 0]}
  have hS_sub : S ⊆ zeroSumCountVectors 3 := fun N hN ↦ by
    simp only [S, mem_insert, mem_singleton] at hN
    rcases hN with rfl | rfl | rfl <;>
      rw [mem_zeroSumCountVectors, countLength_eq, countWeight_eq] <;> decide
  have hsum_eq : ∀ m : Fin 5 → ℕ,
      (∑ N ∈ zeroSumCountVectors 3, finexWitnessOne N * ∏ a : Fin 5, ((N a).choose (m a) : ℝ)) =
        (-1 / 3 : ℝ) * ∏ a : Fin 5, ((![0, 0, 3, 0, 0] : Fin 5 → ℕ) a).choose (m a) +
          (1 : ℝ) * ∏ a : Fin 5, ((![1, 0, 1, 0, 1] : Fin 5 → ℕ) a).choose (m a) +
          (-1 : ℝ) * ∏ a : Fin 5, ((![1, 0, 0, 2, 0] : Fin 5 → ℕ) a).choose (m a) := fun m ↦ by
    rw [← sum_subset hS_sub]
    · rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
      simp [finexWitnessOne_def, add_assoc]
    · intro N _ hNS; simp only [S, mem_insert, mem_singleton, not_or] at hNS
      simp [finexWitnessOne_def, hNS.1, hNS.2.1, hNS.2.2]
  intro m hm; have hm_mem := countTypes_one_sub hm; simp only [mem_insert, mem_singleton] at hm_mem
  rcases hm_mem with rfl | rfl | rfl | rfl | rfl <;> rw [hsum_eq]
  · rw [signedPatternQ_one_zero_of rfl rfl]; simp [Fin.prod_univ_five]
  · rw [signedPatternQ_one_zero_of rfl rfl]; simp [Fin.prod_univ_five]
  · rw [signedPatternQ_one_zero_of rfl rfl]; simp [Fin.prod_univ_five]
  · rw [show (![0, 0, 0, 1, 0] : Fin 5 → ℕ) = countTypeOne 1 1 by decide,
      signedPatternQ_countTypeOne le_rfl le_rfl, coeffD_def]; simp [Fin.prod_univ_five]
  · rw [show (![0, 0, 0, 0, 1] : Fin 5 → ℕ) = countTypeTwo 1 1 by decide,
      signedPatternQ_countTypeTwo le_rfl le_rfl, coeffD_def]; simp [Fin.prod_univ_five]
/-- Explicit verification of the anomaly sum for `k = 1`: `∑ r ∈ Icc 1 1, r * d_r = 1 ≠ 0`. -/
theorem anomaly_witness_one :
    ∑ r ∈ Finset.Icc (1 : ℕ) 1, (r : ℝ) * coeffD 1 r = ((1 : ℝ) + 2) / (2 * 1 + 1) ∧
      ∑ r ∈ Finset.Icc (1 : ℕ) 1, (r : ℝ) * coeffD 1 r ≠ 0 :=
  ⟨by simpa using sum_mul_coeffD_eq le_rfl, sum_mul_coeffD_ne_zero le_rfl⟩
end Papers.arxiv_2606_30400
