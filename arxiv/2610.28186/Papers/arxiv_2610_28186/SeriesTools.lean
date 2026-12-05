module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, "Sharp Euler-factor positivity
   for the BG-rank-refined five-core crank", arXiv:2610.28186v1, https://arxiv.org/abs/2610.28186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28186.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formal Series Algebra, Euler Products, and Coefficient Allocation Tools

Algebraic infrastructure shared across the formalization of `arXiv:2610.28186`:
closure properties of coefficientwise nonnegativity, coefficient extraction lemmas,
cancellation by $[5]_z$, infinite Euler products `eulerProd`, and the three general
formal-series lemmas of the paper:

- Lemma `lem:coefficient-allocation` (Section 6): weight-preserving injections between locally
  finite label sets give nonnegative formal series differences.
- Lemma `lem:euler-tail-allocation` (Section 9.2): absorbing finitely many defects into an
  Euler product tail via $(A_+ - P) W + P = (A_+ - P C) W + P (C W - W + 1) \ge 0$.
- Lemma `lem:residue-tail` (Appendix A.1): residue-class coefficient polynomials for
  $N(x) / \prod_{i=1}^r (1 - x^{d_i})$.

## Main declarations

- `isNonnegLaurent_*`, `isNonnegZ_*`, `isNonnegUQ_*`, `isNonnegUZQ_*`: closure API.
- `mul_left_cancel_fiveCyclotomic`, `mul_left_cancel_fiveCyclotomic_UZQ`: cancellation by $[5]_z$.
- `eulerFactorInv`, `eulerProd`: Euler factor inverses and colored-partition Euler products.
- `pair_absorption`: $(1 - x^{r+s}) / ((1 - x^r)(1 - x^s)) = 1/(1 - x^r) + x^s/(1 - x^s)$.
- `coefficient_allocation`: Lemma `lem:coefficient-allocation`.
- `euler_tail_allocation`: Lemma `lem:euler-tail-allocation`.
- `intBinom`, `residue_tail_formula`, `residue_tail_cutoff`: Lemma `lem:residue-tail`.

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`),
  Lemma `lem:coefficient-allocation` (L1206), Lemma `lem:euler-tail-allocation` (L2002),
  Equation `eq:l1-pair-absorption` (L2077), Lemma `lem:residue-tail` (L2976).
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial

/-! ### Nonnegativity closure lemmas -/

lemma laurent_coeff_sum_eq {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → LaurentPolynomial R) (d : ℤ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

lemma laurent_coeff_mul_eq {R : Type*} [CommSemiring R] (f g : LaurentPolynomial R) (d : ℤ) :
    (f * g).coeff d =
      ∑ a ∈ f.coeff.support, f.coeff a * g.coeff (d - a) := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hmem : d - a ∈ g.coeff.support
  · rw [Finset.sum_eq_single (d - a)]
    · simp
    · intro b _ hb
      have hne : a + b ≠ d := by omega
      simp [hne]
    · intro h; exact False.elim (h hmem)
  · have hzero : g.coeff (d - a) = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hzero, mul_zero]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hne : a + b ≠ d := by
      intro heq
      have : b = d - a := by omega
      exact hmem (this ▸ hb)
    simp [hne]

lemma isNonnegLaurent_zero : IsNonnegLaurent 0 :=
  isNonnegLaurent_iff.mpr fun _ ↦ by simp

lemma isNonnegLaurent_one : IsNonnegLaurent 1 :=
  isNonnegLaurent_iff.mpr fun k ↦ by
    rw [LaurentPolynomial.coeff_one]; split_ifs <;> norm_num

lemma isNonnegLaurent_C {a : ℤ} (ha : 0 ≤ a) : IsNonnegLaurent (LaurentPolynomial.C a) :=
  isNonnegLaurent_iff.mpr fun k ↦ by
    rw [LaurentPolynomial.C_apply]; split_ifs <;> linarith

lemma isNonnegLaurent_T (n : ℤ) : IsNonnegLaurent (LaurentPolynomial.T n) :=
  isNonnegLaurent_iff.mpr fun k ↦ by
    rw [LaurentPolynomial.T_apply]; split_ifs <;> norm_num

lemma isNonnegLaurent_add {p q : LaurentPolynomial ℤ}
    (hp : IsNonnegLaurent p) (hq : IsNonnegLaurent q) : IsNonnegLaurent (p + q) :=
  isNonnegLaurent_iff.mpr fun k ↦ by
    rw [AddMonoidAlgebra.coeff_add]
    exact add_nonneg (isNonnegLaurent_iff.mp hp k) (isNonnegLaurent_iff.mp hq k)

lemma isNonnegLaurent_mul {p q : LaurentPolynomial ℤ}
    (hp : IsNonnegLaurent p) (hq : IsNonnegLaurent q) : IsNonnegLaurent (p * q) :=
  isNonnegLaurent_iff.mpr fun k ↦ by
    rw [laurent_coeff_mul_eq]
    exact Finset.sum_nonneg fun a _ ↦
      mul_nonneg (isNonnegLaurent_iff.mp hp a) (isNonnegLaurent_iff.mp hq (k - a))

lemma isNonnegLaurent_pow {p : LaurentPolynomial ℤ} (hp : IsNonnegLaurent p) (n : ℕ) :
    IsNonnegLaurent (p ^ n) := by
  induction n with
  | zero => simpa using isNonnegLaurent_one
  | succ n ih => rw [pow_succ]; exact isNonnegLaurent_mul ih hp

lemma isNonnegLaurent_sum {ι : Type*} (s : Finset ι) {f : ι → LaurentPolynomial ℤ}
    (hf : ∀ i ∈ s, IsNonnegLaurent (f i)) : IsNonnegLaurent (∑ i ∈ s, f i) :=
  isNonnegLaurent_iff.mpr fun k ↦ by
    rw [laurent_coeff_sum_eq]
    exact Finset.sum_nonneg fun i hi ↦ isNonnegLaurent_iff.mp (hf i hi) k

lemma isNonnegLaurent_invert {p : LaurentPolynomial ℤ} (hp : IsNonnegLaurent p) :
    IsNonnegLaurent (LaurentPolynomial.invert p) :=
  isNonnegLaurent_iff.mpr fun k ↦ by
    rw [LaurentPolynomial.invert_apply]; exact isNonnegLaurent_iff.mp hp (-k)

lemma isNonnegLaurent_geomZ5 (s : ℕ) : IsNonnegLaurent (geomZ5 s) := by
  rw [geomZ5_def]
  exact isNonnegLaurent_sum _ fun _ _ ↦ isNonnegLaurent_T _

lemma isNonnegZ_zero : IsNonnegZ 0 :=
  isNonnegZ_iff.mpr fun _ ↦ by simp

lemma isNonnegZ_one : IsNonnegZ 1 :=
  isNonnegZ_iff.mpr fun n ↦ by
    rw [PowerSeries.coeff_one]; split_ifs <;> norm_num

lemma isNonnegZ_C {a : ℤ} (ha : 0 ≤ a) : IsNonnegZ (PowerSeries.C a) :=
  isNonnegZ_iff.mpr fun n ↦ by
    rw [PowerSeries.coeff_C]; split_ifs <;> linarith

lemma isNonnegZ_natCast (m : ℕ) : IsNonnegZ (m : SeriesZ) := by
  simpa using isNonnegZ_C (Nat.cast_nonneg m)

lemma isNonnegZ_X : IsNonnegZ PowerSeries.X :=
  isNonnegZ_iff.mpr fun n ↦ by
    rw [PowerSeries.coeff_X]; split_ifs <;> norm_num

lemma isNonnegZ_add {f g : SeriesZ} (hf : IsNonnegZ f) (hg : IsNonnegZ g) :
    IsNonnegZ (f + g) :=
  isNonnegZ_iff.mpr fun n ↦ by
    rw [map_add]; exact add_nonneg (isNonnegZ_iff.mp hf n) (isNonnegZ_iff.mp hg n)

lemma isNonnegZ_mul {f g : SeriesZ} (hf : IsNonnegZ f) (hg : IsNonnegZ g) :
    IsNonnegZ (f * g) :=
  isNonnegZ_iff.mpr fun n ↦ by
    rw [PowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun x _ ↦
      mul_nonneg (isNonnegZ_iff.mp hf x.1) (isNonnegZ_iff.mp hg x.2)

lemma isNonnegZ_pow {f : SeriesZ} (hf : IsNonnegZ f) (k : ℕ) : IsNonnegZ (f ^ k) := by
  induction k with
  | zero => simpa using isNonnegZ_one
  | succ k ih => rw [pow_succ]; exact isNonnegZ_mul ih hf

lemma isNonnegZ_X_pow (k : ℕ) : IsNonnegZ (PowerSeries.X ^ k) :=
  isNonnegZ_pow isNonnegZ_X k

lemma isNonnegZ_sum {ι : Type*} (s : Finset ι) {f : ι → SeriesZ}
    (hf : ∀ i ∈ s, IsNonnegZ (f i)) : IsNonnegZ (∑ i ∈ s, f i) :=
  isNonnegZ_iff.mpr fun n ↦ by
    rw [map_sum]; exact Finset.sum_nonneg fun i hi ↦ isNonnegZ_iff.mp (hf i hi) n

lemma isNonnegZ_expand {m : ℕ} (hm : m ≠ 0) {f : SeriesZ} (hf : IsNonnegZ f) :
    IsNonnegZ (PowerSeries.expand m hm f) :=
  isNonnegZ_iff.mpr fun n ↦ by
    by_cases h : m ∣ n
    · obtain ⟨k, rfl⟩ := h
      rw [PowerSeries.coeff_expand_mul]; exact isNonnegZ_iff.mp hf k
    · rw [PowerSeries.coeff_expand_of_not_dvd m hm _ h]

lemma isNonnegZ_of_sub {f g : SeriesZ} (hfg : IsNonnegZ (f - g)) (hg : IsNonnegZ g) :
    IsNonnegZ f := by
  have h : f = (f - g) + g := by ring
  rw [h]; exact isNonnegZ_add hfg hg

lemma isNonnegUQ_zero : IsNonnegUQ 0 :=
  isNonnegUQ_iff.mpr fun _ _ ↦ by simp

lemma isNonnegUQ_one : IsNonnegUQ 1 :=
  isNonnegUQ_iff.mpr fun n j ↦ by
    rw [PowerSeries.coeff_one]
    split_ifs
    · exact isNonnegLaurent_iff.mp isNonnegLaurent_one j
    · simp

lemma isNonnegUQ_C {p : LaurentPolynomial ℤ} (hp : IsNonnegLaurent p) :
    IsNonnegUQ (PowerSeries.C p) :=
  isNonnegUQ_iff.mpr fun n j ↦ by
    rw [PowerSeries.coeff_C]
    split_ifs
    · exact isNonnegLaurent_iff.mp hp j
    · simp

lemma isNonnegUQ_X : IsNonnegUQ PowerSeries.X :=
  isNonnegUQ_iff.mpr fun n j ↦ by
    rw [PowerSeries.coeff_X]
    split_ifs
    · exact isNonnegLaurent_iff.mp isNonnegLaurent_one j
    · simp

lemma isNonnegUQ_add {F G : SeriesUQ} (hF : IsNonnegUQ F) (hG : IsNonnegUQ G) :
    IsNonnegUQ (F + G) :=
  isNonnegUQ_iff.mpr fun n j ↦ by
    rw [map_add, AddMonoidAlgebra.coeff_add]
    exact add_nonneg (isNonnegUQ_iff.mp hF n j) (isNonnegUQ_iff.mp hG n j)

lemma isNonnegUQ_mul {F G : SeriesUQ} (hF : IsNonnegUQ F) (hG : IsNonnegUQ G) :
    IsNonnegUQ (F * G) :=
  isNonnegUQ_iff.mpr fun n j ↦ by
    rw [PowerSeries.coeff_mul, laurent_coeff_sum_eq]
    exact Finset.sum_nonneg fun x _ ↦
      isNonnegLaurent_iff.mp
        (isNonnegLaurent_mul
          (isNonnegLaurent_iff.mpr (isNonnegUQ_iff.mp hF x.1))
          (isNonnegLaurent_iff.mpr (isNonnegUQ_iff.mp hG x.2))) j

lemma isNonnegUQ_pow {F : SeriesUQ} (hF : IsNonnegUQ F) (k : ℕ) : IsNonnegUQ (F ^ k) := by
  induction k with
  | zero => simpa using isNonnegUQ_one
  | succ k ih => rw [pow_succ]; exact isNonnegUQ_mul ih hF

lemma isNonnegUQ_X_pow (k : ℕ) : IsNonnegUQ (PowerSeries.X ^ k) :=
  isNonnegUQ_pow isNonnegUQ_X k

lemma isNonnegUQ_sum {ι : Type*} (s : Finset ι) {F : ι → SeriesUQ}
    (hF : ∀ i ∈ s, IsNonnegUQ (F i)) : IsNonnegUQ (∑ i ∈ s, F i) :=
  isNonnegUQ_iff.mpr fun n j ↦ by
    rw [map_sum, laurent_coeff_sum_eq]
    exact Finset.sum_nonneg fun i hi ↦ isNonnegUQ_iff.mp (hF i hi) n j

lemma isNonnegUQ_liftZToUQ {f : SeriesZ} (hf : IsNonnegZ f) :
    IsNonnegUQ (liftZToUQ f) :=
  isNonnegUQ_iff.mpr fun n j ↦ by
    rw [coeff_liftZToUQ]
    exact isNonnegLaurent_iff.mp (isNonnegLaurent_C (isNonnegZ_iff.mp hf n)) j

lemma isNonnegUQ_invertU {F : SeriesUQ} (hF : IsNonnegUQ F) :
    IsNonnegUQ (invertU F) :=
  isNonnegUQ_iff.mpr fun n j ↦ by
    rw [coeff_coeff_invertU]; exact isNonnegUQ_iff.mp hF n (-j)

lemma isNonnegUQ_eulerDInvUQ : IsNonnegUQ eulerDInvUQ := by
  rw [eulerDInvUQ_def]
  exact isNonnegUQ_liftZToUQ isNonnegZ_eulerDInv

lemma isNonnegUQ_thetaU (d k : ℕ) : IsNonnegUQ (thetaU d k) := by
  rw [thetaU_def]
  exact isNonnegUQ_mul
    (isNonnegUQ_mul (isNonnegUQ_C (isNonnegLaurent_T _)) (isNonnegUQ_pow isNonnegUQ_thetaS _))
    (isNonnegUQ_pow isNonnegUQ_thetaSInv _)

lemma isNonnegUQ_thetaK (k : ℕ) : IsNonnegUQ (thetaK k) := by
  rw [thetaK_def]; exact isNonnegUQ_thetaU 5 k

lemma isNonnegUQ_thetaOfA (a : Fin 5 → ℤ) : IsNonnegUQ (thetaOfA a) := by
  rw [thetaOfA_def]; exact isNonnegUQ_thetaK _

lemma isNonnegUZQ_zero : IsNonnegUZQ 0 :=
  isNonnegUZQ_iff.mpr fun _ _ _ ↦ by simp [coeffQUZ_def]

lemma isNonnegUZQ_one : IsNonnegUZQ 1 :=
  isNonnegUZQ_iff.mpr fun n j k ↦ by
    rw [coeffQUZ_def, PowerSeries.coeff_one]
    split_ifs
    · rw [LaurentPolynomial.coeff_one]
      split_ifs
      · exact isNonnegLaurent_iff.mp isNonnegLaurent_one k
      · simp
    · simp

lemma isNonnegUZQ_add {F G : SeriesUZQ} (hF : IsNonnegUZQ F) (hG : IsNonnegUZQ G) :
    IsNonnegUZQ (F + G) :=
  isNonnegUZQ_iff.mpr fun n j k ↦ by
    rw [coeffQUZ_def, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← coeffQUZ_def, ← coeffQUZ_def]
    exact add_nonneg (isNonnegUZQ_iff.mp hF n j k) (isNonnegUZQ_iff.mp hG n j k)

lemma isNonnegUZQ_mul {F G : SeriesUZQ} (hF : IsNonnegUZQ F) (hG : IsNonnegUZQ G) :
    IsNonnegUZQ (F * G) :=
  isNonnegUZQ_iff.mpr fun n j k ↦ by
    rw [coeffQUZ_def, PowerSeries.coeff_mul, laurent_coeff_sum_eq, laurent_coeff_sum_eq]
    refine Finset.sum_nonneg fun x _ ↦ ?_
    rw [laurent_coeff_mul_eq, laurent_coeff_sum_eq]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    exact isNonnegLaurent_iff.mp
      (isNonnegLaurent_mul
        (isNonnegLaurent_iff.mpr fun m ↦ by
          rw [← coeffQUZ_def]; exact isNonnegUZQ_iff.mp hF x.1 a m)
        (isNonnegLaurent_iff.mpr fun m ↦ by
          rw [← coeffQUZ_def]; exact isNonnegUZQ_iff.mp hG x.2 (j - a) m)) k

lemma isNonnegUZQ_pow {F : SeriesUZQ} (hF : IsNonnegUZQ F) (k : ℕ) : IsNonnegUZQ (F ^ k) := by
  induction k with
  | zero => simpa using isNonnegUZQ_one
  | succ k ih => rw [pow_succ]; exact isNonnegUZQ_mul ih hF

lemma isNonnegUZQ_sum {ι : Type*} (s : Finset ι) {F : ι → SeriesUZQ}
    (hF : ∀ i ∈ s, IsNonnegUZQ (F i)) : IsNonnegUZQ (∑ i ∈ s, F i) :=
  isNonnegUZQ_iff.mpr fun n j k ↦ by
    rw [coeffQUZ_def, map_sum, laurent_coeff_sum_eq, laurent_coeff_sum_eq]
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [← coeffQUZ_def]
    exact isNonnegUZQ_iff.mp (hF i hi) n j k

lemma isNonnegUZQ_X : IsNonnegUZQ PowerSeries.X :=
  isNonnegUZQ_iff.mpr fun n j k ↦ by
    rw [coeffQUZ_def, PowerSeries.coeff_X]
    split_ifs
    · rw [LaurentPolynomial.coeff_one]
      split_ifs
      · exact isNonnegLaurent_iff.mp isNonnegLaurent_one k
      · simp
    · simp

lemma isNonnegUZQ_X_pow (m : ℕ) : IsNonnegUZQ (PowerSeries.X ^ m) :=
  isNonnegUZQ_pow isNonnegUZQ_X m

lemma isNonnegUZQ_liftUQToUZQ {F : SeriesUQ} (hF : IsNonnegUQ F) :
    IsNonnegUZQ (liftUQToUZQ F) :=
  isNonnegUZQ_iff.mpr fun n j k ↦ by
    rw [coeffQUZ_def, coeff_liftUQToUZQ, coeff_laurentUToUZ]
    exact isNonnegLaurent_iff.mp (isNonnegLaurent_C (isNonnegUQ_iff.mp hF n j)) k

lemma isNonnegUZQ_liftZToUZQ {f : SeriesZ} (hf : IsNonnegZ f) :
    IsNonnegUZQ (liftZToUZQ f) := by
  rw [liftZToUZQ_def, RingHom.comp_apply]
  exact isNonnegUZQ_liftUQToUZQ (isNonnegUQ_liftZToUQ hf)

lemma isNonnegUZQ_liftLaurentZToUZQ {p : LaurentPolynomial ℤ} (hp : IsNonnegLaurent p) :
    IsNonnegUZQ (liftLaurentZToUZQ p) :=
  isNonnegUZQ_iff.mpr fun n j k ↦ by
    rw [coeffQUZ_def, coeff_liftLaurentZToUZQ]
    split_ifs
    · rw [LaurentPolynomial.C_apply]
      split_ifs
      · exact isNonnegLaurent_iff.mp hp k
      · simp
    · simp

lemma isNonnegUZQ_eulerDInvUZQ : IsNonnegUZQ eulerDInvUZQ := by
  rw [eulerDInvUZQ_def]
  exact isNonnegUZQ_liftZToUZQ isNonnegZ_eulerDInv

/-! ### Coefficient extraction rules for `coeffU` and `coeffQU` -/

lemma coeffU_zero (J : ℤ) : coeffU J 0 = 0 := by ext n; simp

lemma coeffU_add (J : ℤ) (F G : SeriesUQ) :
    coeffU J (F + G) = coeffU J F + coeffU J G := by
  ext n; simp

lemma coeffU_sub (J : ℤ) (F G : SeriesUQ) :
    coeffU J (F - G) = coeffU J F - coeffU J G := by
  ext n; simp

lemma coeffU_neg (J : ℤ) (F : SeriesUQ) :
    coeffU J (-F) = -coeffU J F := by
  ext n; simp

lemma coeffU_C_T_mul (m J : ℤ) (F : SeriesUQ) :
    coeffU J (PowerSeries.C (LaurentPolynomial.T m) * F) = coeffU (J - m) F := by
  ext n
  rw [coeff_coeffU, PowerSeries.coeff_C_mul, LaurentPolynomial.coeff_T_mul, coeff_coeffU]

lemma coeffU_liftZToUQ_mul (J : ℤ) (f : SeriesZ) (F : SeriesUQ) :
    coeffU J (liftZToUQ f * F) = f * coeffU J F := by
  ext n
  rw [coeff_coeffU, PowerSeries.coeff_mul, PowerSeries.coeff_mul, laurent_coeff_sum_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coeff_liftZToUQ, LaurentPolynomial.coeff_C_mul, coeff_coeffU]

lemma coeffU_mul_liftZToUQ (J : ℤ) (F : SeriesUQ) (f : SeriesZ) :
    coeffU J (F * liftZToUQ f) = coeffU J F * f := by
  rw [mul_comm, coeffU_liftZToUQ_mul, mul_comm]

lemma coeffU_X_pow_mul (k : ℕ) (J : ℤ) (F : SeriesUQ) :
    coeffU J (PowerSeries.X ^ k * F) = PowerSeries.X ^ k * coeffU J F := by
  have h : (PowerSeries.X ^ k : SeriesUQ) = liftZToUQ (PowerSeries.X ^ k) := by
    rw [map_pow, liftZToUQ_X]
  rw [h, coeffU_liftZToUQ_mul]

lemma coeffU_invertU (J : ℤ) (F : SeriesUQ) :
    coeffU J (invertU F) = coeffU (-J) F := by
  ext n; simp

lemma coeffQU_liftLaurentZToUZQ_mul (p : LaurentPolynomial ℤ) (F : SeriesUZQ) (n : ℕ) (j : ℤ) :
    coeffQU n j (liftLaurentZToUZQ p * F) = p * coeffQU n j F := by
  rw [coeffQU_def, liftLaurentZToUZQ_def, RingHom.comp_apply, PowerSeries.coeff_C_mul,
    LaurentPolynomial.coeff_C_mul, coeffQU_def]

lemma coeffQU_add (n : ℕ) (j : ℤ) (F G : SeriesUZQ) :
    coeffQU n j (F + G) = coeffQU n j F + coeffQU n j G := by
  rw [coeffQU_def, coeffQU_def, coeffQU_def, map_add, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply]

/-! ### Integral domain cancellation for `LaurentPolynomial ℤ` and `SeriesUZQ` -/

lemma laurent_mul_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R]
    {p q : LaurentPolynomial R} : p * q = 0 ↔ p = 0 ∨ q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  obtain ⟨m, p', hp'⟩ := LaurentPolynomial.exists_T_pow p
  obtain ⟨n, q', hq'⟩ := LaurentPolynomial.exists_T_pow q
  have hmul : Polynomial.toLaurent (p' * q') = 0 := by
    rw [map_mul, hp', hq']
    calc (p * LaurentPolynomial.T m) * (q * LaurentPolynomial.T n)
        = (p * q) * (LaurentPolynomial.T m * LaurentPolynomial.T n) := by ring
      _ = 0 := by rw [h, zero_mul]
  have hpq : p' * q' = 0 := Polynomial.toLaurent_eq_zero.mp hmul
  rcases mul_eq_zero.mp hpq with rfl | rfl
  · left
    have h0 : p * LaurentPolynomial.T m = 0 := by simpa using hp'.symm
    calc p = p * LaurentPolynomial.T m * LaurentPolynomial.T (-(m : ℤ)) := by
          rw [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
      _ = 0 := by rw [h0, zero_mul]
  · right
    have h0 : q * LaurentPolynomial.T n = 0 := by simpa using hq'.symm
    calc q = q * LaurentPolynomial.T n * LaurentPolynomial.T (-(n : ℤ)) := by
          rw [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
      _ = 0 := by rw [h0, zero_mul]

lemma mul_left_cancel_laurent {R : Type*} [CommRing R] [IsDomain R]
    {c a b : LaurentPolynomial R} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have hsub : c * (a - b) = 0 := by rw [mul_sub, sub_eq_zero]; exact h
  rcases laurent_mul_eq_zero_iff.mp hsub with h0 | hab
  · exact False.elim (hc h0)
  · exact sub_eq_zero.mp hab

lemma one_sub_T_one_ne_zero : (1 - LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ≠ 0 := by
  intro h
  have h0 : (1 - LaurentPolynomial.T 1 : LaurentPolynomial ℤ).coeff 0 = 0 := by rw [h]; simp
  simp [LaurentPolynomial.T_apply] at h0

lemma mul_left_cancel_fiveCyclotomic {a b : LaurentPolynomial ℤ}
    (h : fiveCyclotomic * a = fiveCyclotomic * b) : a = b :=
  mul_left_cancel_laurent fiveCyclotomic_ne_zero h

lemma mul_left_cancel_liftLaurentZToUZQ {c : LaurentPolynomial ℤ} (hc : c ≠ 0)
    {F G : SeriesUZQ} (h : liftLaurentZToUZQ c * F = liftLaurentZToUZQ c * G) : F = G := by
  refine PowerSeries.ext fun n ↦ LaurentPolynomial.ext fun j ↦ ?_
  rw [← coeffQU_def, ← coeffQU_def]
  have hnj : coeffQU n j (liftLaurentZToUZQ c * F) = coeffQU n j (liftLaurentZToUZQ c * G) := by
    rw [h]
  rw [coeffQU_liftLaurentZToUZQ_mul, coeffQU_liftLaurentZToUZQ_mul] at hnj
  exact mul_left_cancel_laurent hc hnj

lemma mul_left_cancel_fiveCyclotomic_UZQ {F G : SeriesUZQ}
    (h : liftLaurentZToUZQ fiveCyclotomic * F = liftLaurentZToUZQ fiveCyclotomic * G) : F = G :=
  mul_left_cancel_liftLaurentZToUZQ fiveCyclotomic_ne_zero h

/-! ### Signed geometric polynomial identities (`g_v(z)`) -/

private lemma one_sub_T5_mul_geomZ5 (s : ℕ) :
    ((1 : LaurentPolynomial ℤ) - LaurentPolynomial.T 5) * geomZ5 s =
      1 - LaurentPolynomial.T (5 * (s : ℤ)) := by
  induction s with
  | zero => simp [geomZ5_def, LaurentPolynomial.T_zero]
  | succ s ih =>
    rw [geomZ5_def, Finset.sum_range_succ, mul_add, ← geomZ5_def, ih]
    have hT : (LaurentPolynomial.T 5 : LaurentPolynomial ℤ) * LaurentPolynomial.T (5 * (s : ℤ)) =
        LaurentPolynomial.T (5 * ((s + 1 : ℕ) : ℤ)) := by
      rw [← LaurentPolynomial.T_add]
      congr 1; push_cast; ring
    calc ((1 : LaurentPolynomial ℤ) - LaurentPolynomial.T (5 * (s : ℤ))) +
          ((1 : LaurentPolynomial ℤ) - LaurentPolynomial.T 5) *
            LaurentPolynomial.T (5 * (s : ℤ))
        = (1 : LaurentPolynomial ℤ) -
            LaurentPolynomial.T 5 * LaurentPolynomial.T (5 * (s : ℤ)) := by ring
      _ = (1 : LaurentPolynomial ℤ) - LaurentPolynomial.T (5 * ((s + 1 : ℕ) : ℤ)) := by rw [hT]

lemma signedGeomZ5_zero : signedGeomZ5 0 = 0 := by
  simp [signedGeomZ5_def]

lemma signedGeomZ5_of_nonneg {s : ℕ} : signedGeomZ5 (s : ℤ) = geomZ5 s := by
  simp [signedGeomZ5_def, geomZ5_def]

lemma signedGeomZ5_neg_nat {s : ℕ} (hs : 0 < s) :
    signedGeomZ5 (-(s : ℤ)) = -LaurentPolynomial.T (-5 * (s : ℤ)) * geomZ5 s := by
  have hneg : ¬ (0 ≤ -(s : ℤ)) := by omega
  rw [signedGeomZ5_def]
  simp only [hneg, ↓reduceIte, neg_neg, Int.toNat_natCast]
  rw [geomZ5_def, neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← LaurentPolynomial.T_add]
  congr 1; ring

lemma one_sub_T5_mul_signedGeomZ5 (v : ℤ) :
    ((1 : LaurentPolynomial ℤ) - LaurentPolynomial.T 5) * signedGeomZ5 v =
      1 - LaurentPolynomial.T (5 * v) := by
  by_cases hv : 0 ≤ v
  · lift v to ℕ using hv
    rw [signedGeomZ5_of_nonneg, one_sub_T5_mul_geomZ5]
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, v = -(s : ℤ) := ⟨(-v).toNat, by omega⟩
    have hs : 0 < s := by omega
    rw [signedGeomZ5_neg_nat hs]
    have hT : (LaurentPolynomial.T (-5 * (s : ℤ)) : LaurentPolynomial ℤ) *
        LaurentPolynomial.T (5 * (s : ℤ)) = 1 := by
      rw [← LaurentPolynomial.T_add, show -5 * (s : ℤ) + 5 * (s : ℤ) = 0 by ring,
        LaurentPolynomial.T_zero]
    calc ((1 : LaurentPolynomial ℤ) - LaurentPolynomial.T 5) *
          (-LaurentPolynomial.T (-5 * (s : ℤ)) * geomZ5 s)
        = -LaurentPolynomial.T (-5 * (s : ℤ)) *
            (((1 : LaurentPolynomial ℤ) - LaurentPolynomial.T 5) * geomZ5 s) := by ring
      _ = -LaurentPolynomial.T (-5 * (s : ℤ)) *
            ((1 : LaurentPolynomial ℤ) - LaurentPolynomial.T (5 * (s : ℤ))) := by
            rw [one_sub_T5_mul_geomZ5]
      _ = LaurentPolynomial.T (-5 * (s : ℤ)) * LaurentPolynomial.T (5 * (s : ℤ)) -
            LaurentPolynomial.T (-5 * (s : ℤ)) := by ring
      _ = (1 : LaurentPolynomial ℤ) - LaurentPolynomial.T (5 * -(s : ℤ)) := by
            rw [hT]; congr 2; ring

/-! ### Euler factor inverses and colored-partition Euler products -/

/-- The geometric inverse $(1 - x^d)^{-1} = \sum_{k \ge 0} x^{dk} \in \mathbb{Z}[[x]]$ for
$d \ge 1$ (and $1$ for $d = 0$). -/
noncomputable def eulerFactorInv (d : ℕ) : SeriesZ :=
  PowerSeries.mk fun n ↦
    if d = 0 then (if n = 0 then 1 else 0) else if d ∣ n then 1 else 0

/-- Definitional formula for `eulerFactorInv`. -/
lemma eulerFactorInv_def (d : ℕ) :
    eulerFactorInv d = PowerSeries.mk fun n ↦
      if d = 0 then (if n = 0 then 1 else 0) else if d ∣ n then 1 else 0 := by rfl

lemma coeff_eulerFactorInv {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (eulerFactorInv d).coeff n = if d ∣ n then 1 else 0 := by
  have hd0 : d ≠ 0 := by omega
  simp [eulerFactorInv_def, hd0]

@[simp]
lemma coeff_zero_eulerFactorInv (d : ℕ) : (eulerFactorInv d).coeff 0 = 1 := by
  by_cases hd : d = 0 <;> simp [eulerFactorInv_def, hd]

lemma isNonnegZ_eulerFactorInv (d : ℕ) : IsNonnegZ (eulerFactorInv d) :=
  isNonnegZ_iff.mpr fun n ↦ by
    rw [eulerFactorInv_def, PowerSeries.coeff_mk]
    split_ifs <;> norm_num

lemma one_sub_X_pow_mul_eulerFactorInv {d : ℕ} (hd : 1 ≤ d) :
    (1 - PowerSeries.X ^ d) * eulerFactorInv d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one,
    coeff_eulerFactorInv hd]
  by_cases hn : d ≤ n
  · have hne : n ≠ 0 := by omega
    simp only [hn, hne, ↓reduceIte]
    rw [coeff_eulerFactorInv hd]
    have hdvd : d ∣ n ↔ d ∣ n - d := by
      refine ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, ?_⟩⟩
      · have hk1 : 1 ≤ k := by nlinarith
        zify [hn, hk1]; nlinarith
      · zify [hn] at hk; nlinarith
    by_cases hdn : d ∣ n
    · simp [hdn, hdvd.mp hdn]
    · have hnd : ¬ d ∣ n - d := fun h ↦ hdn (hdvd.mpr h)
      simp [hdn, hnd]
  · simp only [hn, ↓reduceIte, sub_zero]
    by_cases h0 : n = 0
    · simp [h0]
    · have hnd : ¬ d ∣ n := fun h ↦ hn (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h)
      simp [h0, hnd]

lemma eulerFactorInv_mul_one_sub_X_pow {d : ℕ} (hd : 1 ≤ d) :
    eulerFactorInv d * (1 - PowerSeries.X ^ d) = 1 := by
  rw [mul_comm, one_sub_X_pow_mul_eulerFactorInv hd]

lemma eulerFactorInv_eq_one_add_X_pow_mul {d : ℕ} (hd : 1 ≤ d) :
    eulerFactorInv d = 1 + PowerSeries.X ^ d * eulerFactorInv d := by
  have h := one_sub_X_pow_mul_eulerFactorInv hd
  rw [sub_mul, one_mul] at h
  exact eq_add_of_sub_eq h

lemma one_sub_X_pow_mul_eulerFactorInv_dvd {d m : ℕ} (hd : 1 ≤ d) (hm : d ∣ m) :
    (1 - PowerSeries.X ^ m) * eulerFactorInv d =
      ∑ i ∈ Finset.range (m / d), PowerSeries.X ^ (i * d) := by
  obtain ⟨k, rfl⟩ := hm
  rw [Nat.mul_div_cancel_left k (by omega)]
  have hgeo : (1 - PowerSeries.X ^ (d * k) : SeriesZ) =
      (1 - PowerSeries.X ^ d) * ∑ i ∈ Finset.range k, PowerSeries.X ^ (i * d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      conv_rhs => rw [Finset.sum_range_succ, mul_add, ← ih]
      have hpow : (PowerSeries.X : SeriesZ) ^ d * PowerSeries.X ^ (k * d) =
          PowerSeries.X ^ (d * (k + 1)) := by
        rw [← pow_add]; congr 1; ring
      calc (1 : SeriesZ) - PowerSeries.X ^ (d * (k + 1))
          = (1 - PowerSeries.X ^ (d * k)) +
              (PowerSeries.X ^ (k * d) - PowerSeries.X ^ d * PowerSeries.X ^ (k * d)) := by
              rw [hpow]; ring
        _ = (1 - PowerSeries.X ^ (d * k)) +
              (1 - PowerSeries.X ^ d) * PowerSeries.X ^ (k * d) := by ring
  rw [hgeo]
  calc ((1 - PowerSeries.X ^ d) * ∑ i ∈ Finset.range k, PowerSeries.X ^ (i * d)) *
        eulerFactorInv d
      = ((1 - PowerSeries.X ^ d) * eulerFactorInv d) *
          ∑ i ∈ Finset.range k, PowerSeries.X ^ (i * d) := by ring
    _ = ∑ i ∈ Finset.range k, PowerSeries.X ^ (i * d) := by
          rw [one_sub_X_pow_mul_eulerFactorInv hd, one_mul]

/-- Pair-absorption identity (Equation `eq:l1-pair-absorption`):
$\frac{1 - x^{r+s}}{(1 - x^r)(1 - x^s)} = \frac{1}{1 - x^r} + \frac{x^s}{1 - x^s} \ge 0$. -/
lemma pair_absorption {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (1 - PowerSeries.X ^ (r + s)) * eulerFactorInv r * eulerFactorInv s =
      eulerFactorInv r + PowerSeries.X ^ s * eulerFactorInv s := by
  have h1 : (1 - PowerSeries.X ^ (r + s) : SeriesZ) =
      (1 - PowerSeries.X ^ s) + PowerSeries.X ^ s * (1 - PowerSeries.X ^ r) := by
    rw [pow_add]; ring
  rw [h1]
  calc ((1 - PowerSeries.X ^ s) + PowerSeries.X ^ s * (1 - PowerSeries.X ^ r)) *
        eulerFactorInv r * eulerFactorInv s
      = eulerFactorInv r * ((1 - PowerSeries.X ^ s) * eulerFactorInv s) +
          PowerSeries.X ^ s * eulerFactorInv s * ((1 - PowerSeries.X ^ r) * eulerFactorInv r) :=
        by ring
    _ = eulerFactorInv r + PowerSeries.X ^ s * eulerFactorInv s := by
          rw [one_sub_X_pow_mul_eulerFactorInv hs, one_sub_X_pow_mul_eulerFactorInv hr,
            mul_one, mul_one]

lemma isNonnegZ_pair_absorption {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    IsNonnegZ ((1 - PowerSeries.X ^ (r + s)) * eulerFactorInv r * eulerFactorInv s) := by
  rw [pair_absorption hr hs]
  exact isNonnegZ_add (isNonnegZ_eulerFactorInv r)
    (isNonnegZ_mul (isNonnegZ_X_pow s) (isNonnegZ_eulerFactorInv s))

/-- The formal colored-partition Euler product
$\prod_{k \ge 1} (1 - x^k)^{-c_k} \in \mathbb{Z}[[x]]$. -/
noncomputable def eulerProd (c : ℕ → ℕ) : SeriesZ :=
  PowerSeries.mk fun n ↦
    (∏ k ∈ Finset.Icc 1 n, eulerFactorInv k ^ c k).coeff n

/-- Definitional formula for `eulerProd`. -/
lemma eulerProd_def (c : ℕ → ℕ) :
    eulerProd c = PowerSeries.mk fun n ↦
      (∏ k ∈ Finset.Icc 1 n, eulerFactorInv k ^ c k).coeff n := by rfl

private lemma coeff_mul_eulerFactorInv_pow_of_lt {n k : ℕ} (hk : n < k) (m : ℕ) (f : SeriesZ) :
    (f * eulerFactorInv k ^ m).coeff n = f.coeff n := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mul_assoc]
    have h1 : (f * eulerFactorInv k).coeff n = f.coeff n := by
      have hk1 : 1 ≤ k := by omega
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (n, 0)]
      · simp
      · intro x hx hne
        have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
        have hx2 : x.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
        have hnd : ¬ k ∣ x.2 := fun hd ↦ by
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hx2) hd; omega
        rw [coeff_eulerFactorInv hk1]
        simp [hnd]
      · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr (add_zero n)))
    rw [ih, h1]

lemma coeff_eulerProd_eq_prod_of_le (c : ℕ → ℕ) {n N : ℕ} (hN : n ≤ N) :
    (eulerProd c).coeff n = (∏ k ∈ Finset.Icc 1 N, eulerFactorInv k ^ c k).coeff n := by
  rw [eulerProd_def, PowerSeries.coeff_mk]
  have hsplit :
      (∏ k ∈ Finset.Icc 1 N, eulerFactorInv k ^ c k) =
        (∏ k ∈ Finset.Icc 1 n, eulerFactorInv k ^ c k) *
          ∏ k ∈ Finset.Ioc n N, eulerFactorInv k ^ c k := by
    rw [← Finset.prod_union]
    · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2; omega
  rw [hsplit]
  suffices ∀ (s : Finset ℕ) (f : SeriesZ), (∀ k ∈ s, n < k) →
      (f * ∏ k ∈ s, eulerFactorInv k ^ c k).coeff n = f.coeff n by
    exact (this _ _ fun k hk ↦ (Finset.mem_Ioc.mp hk).1).symm
  intro s
  induction s using Finset.induction_on with
  | empty => intro f _; simp
  | insert a s ha ih =>
    intro f hlt
    rw [Finset.prod_insert ha, ← mul_assoc, ih _ fun k hk ↦ hlt k (Finset.mem_insert_of_mem hk),
      coeff_mul_eulerFactorInv_pow_of_lt (hlt a (Finset.mem_insert_self a s))]

lemma isNonnegZ_eulerProd (c : ℕ → ℕ) : IsNonnegZ (eulerProd c) :=
  isNonnegZ_iff.mpr fun n ↦ by
    rw [eulerProd_def, PowerSeries.coeff_mk]
    have hprod : IsNonnegZ (∏ k ∈ Finset.Icc 1 n, eulerFactorInv k ^ c k) := by
      induction (Finset.Icc 1 n) using Finset.induction_on with
      | empty => simpa using isNonnegZ_one
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact isNonnegZ_mul (isNonnegZ_pow (isNonnegZ_eulerFactorInv a) _) ih
    exact isNonnegZ_iff.mp hprod n

@[simp]
lemma coeff_zero_eulerProd (c : ℕ → ℕ) : (eulerProd c).coeff 0 = 1 := by
  rw [eulerProd_def, PowerSeries.coeff_mk]
  simp

lemma eulerProd_zero : eulerProd (fun _ ↦ 0) = 1 := by
  ext n
  rw [eulerProd_def, PowerSeries.coeff_mk]
  simp

lemma eulerProd_add (c₁ c₂ : ℕ → ℕ) :
    eulerProd (fun k ↦ c₁ k + c₂ k) = eulerProd c₁ * eulerProd c₂ := by
  ext n
  rw [PowerSeries.coeff_mul]
  have h1 : (eulerProd (fun k ↦ c₁ k + c₂ k)).coeff n =
      ((∏ k ∈ Finset.Icc 1 n, eulerFactorInv k ^ c₁ k) *
        (∏ k ∈ Finset.Icc 1 n, eulerFactorInv k ^ c₂ k)).coeff n := by
    rw [eulerProd_def, PowerSeries.coeff_mk, ← Finset.prod_mul_distrib]
    congr 2; ext k; rw [pow_add]
  rw [h1, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
  rw [coeff_eulerProd_eq_prod_of_le c₁ (by omega : x.1 ≤ n),
    coeff_eulerProd_eq_prod_of_le c₂ (by omega : x.2 ≤ n)]

lemma eulerProd_single {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    eulerProd (fun k ↦ if k = d then m else 0) = eulerFactorInv d ^ m := by
  ext n
  rw [coeff_eulerProd_eq_prod_of_le _ (le_max_left n d)]
  have hmem : d ∈ Finset.Icc 1 (max n d) := Finset.mem_Icc.mpr ⟨hd, le_max_right n d⟩
  rw [Finset.prod_eq_single d]
  · simp
  · intro k _ hkd; simp [hkd]
  · intro h; exact False.elim (h hmem)

lemma one_sub_X_pow_mul_eulerProd {c : ℕ → ℕ} {d : ℕ} (hd : 1 ≤ d) (hcd : 1 ≤ c d) :
    (1 - PowerSeries.X ^ d) * eulerProd c =
      eulerProd (Function.update c d (c d - 1)) := by
  have hadd : c = fun k ↦ Function.update c d (c d - 1) k + if k = d then 1 else 0 := by
    ext k
    by_cases hk : k = d
    · subst hk; simp [Function.update]; omega
    · simp [Function.update, hk]
  conv_lhs => rw [hadd, eulerProd_add, eulerProd_single hd 1, pow_one]
  calc (1 - PowerSeries.X ^ d) * (eulerProd (Function.update c d (c d - 1)) * eulerFactorInv d)
      = ((1 - PowerSeries.X ^ d) * eulerFactorInv d) *
          eulerProd (Function.update c d (c d - 1)) := by ring
    _ = eulerProd (Function.update c d (c d - 1)) := by
          rw [one_sub_X_pow_mul_eulerFactorInv hd, one_mul]

lemma eulerProd_mono {c₁ c₂ : ℕ → ℕ} (hle : ∀ k, 1 ≤ k → c₁ k ≤ c₂ k) :
    IsNonnegZ (eulerProd c₂ - eulerProd c₁) := by
  have hprod : eulerProd c₂ = eulerProd c₁ * eulerProd (fun k ↦ c₂ k - c₁ k) := by
    rw [← eulerProd_add]
    ext n
    simp only [eulerProd_def, PowerSeries.coeff_mk]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Nat.add_sub_of_le (hle k hk1)]
  rw [hprod]
  have hsub : eulerProd c₁ * eulerProd (fun k ↦ c₂ k - c₁ k) - eulerProd c₁ =
      eulerProd c₁ * (eulerProd (fun k ↦ c₂ k - c₁ k) - 1) := by ring
  rw [hsub]
  refine isNonnegZ_mul (isNonnegZ_eulerProd c₁) (isNonnegZ_iff.mpr fun n ↦ ?_)
  rw [map_sub, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte, sub_zero]
    exact isNonnegZ_iff.mp (isNonnegZ_eulerProd _) n

private lemma coeff_eulerE_eq_prod (n : ℕ) :
    eulerE.coeff n = (∏ k ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : SeriesZ) ^ k)).coeff n := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  open PowerSeries.WithPiTopology in
  have htp := PowerSeries.expand_pentagonalSeries_eq_tprod (R := ℤ) (m := 1) one_ne_zero
  rw [PowerSeries.expand_one_apply] at htp
  open PowerSeries.WithPiTopology in
  have hprod : HasProd (fun k : ℕ ↦ (1 - (PowerSeries.X : SeriesZ) ^ (k + 1)))
      (PowerSeries.mk fun n ↦
        (∏ i ∈ Finset.range n, (1 - (PowerSeries.X : SeriesZ) ^ (i + 1))).coeff n) :=
    PowerSeries.hasProd_one_sub_pow_succ (PowerSeries.constantCoeff_X (R := ℤ))
  have hEq : eulerE = PowerSeries.mk fun n ↦
      (∏ i ∈ Finset.range n, (1 - (PowerSeries.X : SeriesZ) ^ (i + 1))).coeff n := by
    rw [eulerE_def, htp]
    have hsimp : (fun k : ℕ ↦ (1 - (PowerSeries.X : SeriesZ) ^ (1 * (k + 1)))) =
        (fun k : ℕ ↦ (1 - (PowerSeries.X : SeriesZ) ^ (k + 1))) := by
      ext k; simp
    open PowerSeries.WithPiTopology in
    rw [hsimp, hprod.tprod_eq]
  rw [hEq, PowerSeries.coeff_mk]
  congr 1
  refine Finset.prod_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
      by have := Finset.mem_Icc.mp hk; omega⟩)
    (fun _ _ ↦ rfl)

lemma eulerProd_const_one : eulerProd (fun _ ↦ 1) = eulerEInv := by
  have hmul : eulerE * eulerProd (fun _ ↦ 1) = 1 := by
    ext n
    rw [PowerSeries.coeff_mul]
    have hprod_id :
        (∏ k ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : SeriesZ) ^ k)) *
          (∏ k ∈ Finset.Icc 1 n, eulerFactorInv k ^ 1) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun k hk ↦ ?_
      rw [pow_one, one_sub_X_pow_mul_eulerFactorInv (Finset.mem_Icc.mp hk).1]
    have hlhs :
        ∑ x ∈ Finset.antidiagonal n, eulerE.coeff x.1 * (eulerProd (fun _ ↦ 1)).coeff x.2 =
          ((∏ k ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : SeriesZ) ^ k)) *
            (∏ k ∈ Finset.Icc 1 n, eulerFactorInv k ^ 1)).coeff n := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
      have he1 : eulerE.coeff x.1 =
          (∏ k ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : SeriesZ) ^ k)).coeff x.1 := by
        rw [coeff_eulerE_eq_prod x.1]
        have hsplit :
            (∏ k ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : SeriesZ) ^ k)) =
              (∏ k ∈ Finset.Icc 1 x.1, (1 - (PowerSeries.X : SeriesZ) ^ k)) *
                ∏ k ∈ Finset.Ioc x.1 n, (1 - (PowerSeries.X : SeriesZ) ^ k) := by
          rw [← Finset.prod_union]
          · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
          · rw [Finset.disjoint_left]; intro k hk1 hk2
            simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2; omega
        rw [hsplit]
        suffices ∀ (s : Finset ℕ) (f : SeriesZ), (∀ k ∈ s, x.1 < k) →
            (f * ∏ k ∈ s, (1 - (PowerSeries.X : SeriesZ) ^ k)).coeff x.1 = f.coeff x.1 by
          exact (this _ _ fun k hk ↦ (Finset.mem_Ioc.mp hk).1).symm
        intro s
        induction s using Finset.induction_on with
        | empty => intro f _; simp
        | insert a s ha ih =>
          intro f hlt
          rw [Finset.prod_insert ha, ← mul_assoc,
            ih _ fun k hk ↦ hlt k (Finset.mem_insert_of_mem hk)]
          rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
          have hna : ¬ a ≤ x.1 := by have := hlt a (Finset.mem_insert_self a s); omega
          simp [hna]
      rw [he1, coeff_eulerProd_eq_prod_of_le (fun _ ↦ 1) (by omega : x.2 ≤ n)]
    rw [hlhs, hprod_id]
  calc eulerProd (fun _ ↦ 1)
      = (eulerEInv * eulerE) * eulerProd (fun _ ↦ 1) := by rw [eulerEInv_mul_eulerE, one_mul]
    _ = eulerEInv * (eulerE * eulerProd (fun _ ↦ 1)) := by ring
    _ = eulerEInv := by rw [hmul, mul_one]

lemma eulerProd_const (ℓ : ℕ) : eulerProd (fun _ ↦ ℓ) = eulerEInv ^ ℓ := by
  induction ℓ with
  | zero => simpa using eulerProd_zero
  | succ ℓ ih =>
    have h : (fun _ : ℕ ↦ ℓ + 1) = (fun k ↦ (fun _ ↦ ℓ) k + (fun _ ↦ 1) k) := rfl
    rw [h, eulerProd_add, ih, eulerProd_const_one, pow_succ]

/-! ### Lemma `lem:coefficient-allocation` (Section 6) -/

/-- **Lemma `lem:coefficient-allocation`** (Section 6, cardinal form): if $\iota : \mathcal{N} \to
\mathcal{P}$ is an injection preserving the weight $(d(a), \mathbf{v}(a)) \in \mathbb{N} \times
\mathbb{Z}^r$ between locally finite label sets, then for every weight $(d, \mathbf{v})$ the
number of positive labels is at least the number of negative labels. -/
theorem coefficient_allocation_card {r : ℕ} {P N : Type*}
    (dP : P → ℕ) (vP : P → (Fin r → ℤ))
    (dN : N → ℕ) (vN : N → (Fin r → ℤ))
    (hfinP : ∀ M : ℕ, Set.Finite {p : P | dP p ≤ M})
    (hfinN : ∀ M : ℕ, Set.Finite {n : N | dN n ≤ M})
    (ι : N → P) (hι_inj : Function.Injective ι)
    (hι_d : ∀ n : N, dP (ι n) = dN n)
    (hι_v : ∀ n : N, vP (ι n) = vN n)
    (d : ℕ) (v : Fin r → ℤ) :
    ((hfinN d).subset fun _ hn ↦ le_of_eq hn.1 :
        Set.Finite {n : N | dN n = d ∧ vN n = v}).toFinset.card ≤
      ((hfinP d).subset fun _ hp ↦ le_of_eq hp.1 :
        Set.Finite {p : P | dP p = d ∧ vP p = v}).toFinset.card := by
  classical
  refine Finset.card_le_card_of_injOn ι (fun n hn ↦ ?_) (fun a _ b _ h ↦ hι_inj h)
  rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hn ⊢
  exact ⟨(hι_d n).trans hn.1, (hι_v n).trans hn.2⟩

/-- **Lemma `lem:coefficient-allocation`** (Section 6, formal-series form in
$\mathbb{Z}[z_1^{\pm 1}, \ldots, z_r^{\pm 1}][[q]]$): under a locally finite weight-preserving
injection $\iota : \mathcal{N} \to \mathcal{P}$, the difference of the positive and negative
label generating series has nonnegative integer coefficients at every weight $(d, \mathbf{v})$. -/
theorem coefficient_allocation {r : ℕ} {P N : Type*}
    (dP : P → ℕ) (vP : P → (Fin r → ℤ))
    (dN : N → ℕ) (vN : N → (Fin r → ℤ))
    (hfinP : ∀ M : ℕ, Set.Finite {p : P | dP p ≤ M})
    (hfinN : ∀ M : ℕ, Set.Finite {n : N | dN n ≤ M})
    (ι : N → P) (hι_inj : Function.Injective ι)
    (hι_d : ∀ n : N, dP (ι n) = dN n)
    (hι_v : ∀ n : N, vP (ι n) = vN n) :
    ∀ (d : ℕ) (v : Fin r → ℤ),
      0 ≤ (((PowerSeries.mk (R := AddMonoidAlgebra ℤ (Fin r → ℤ)) fun m ↦
              ∑ p ∈ (hfinP m).toFinset.filter (fun p ↦ dP p = m),
                AddMonoidAlgebra.single (vP p) (1 : ℤ)) -
            PowerSeries.mk (R := AddMonoidAlgebra ℤ (Fin r → ℤ)) fun m ↦
              ∑ n ∈ (hfinN m).toFinset.filter (fun n ↦ dN n = m),
                AddMonoidAlgebra.single (vN n) (1 : ℤ)).coeff d).coeff v := by
  classical
  intro d v
  rw [map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]
  have hsumP :
      (∑ p ∈ (hfinP d).toFinset.filter (fun p ↦ dP p = d),
          AddMonoidAlgebra.single (vP p) (1 : ℤ)).coeff v =
        (((hfinP d).subset fun p hp ↦ le_of_eq hp.1 :
            Set.Finite {p : P | dP p = d ∧ vP p = v}).toFinset.card : ℤ) := by
    have hcoeff : ∀ (s : Finset P),
        (∑ p ∈ s, AddMonoidAlgebra.single (vP p) (1 : ℤ)).coeff v =
          ((s.filter fun p ↦ vP p = v).card : ℤ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
          Finset.filter_insert]
        by_cases hv : vP a = v
        · have hna : a ∉ s.filter fun p ↦ vP p = v := fun h ↦ ha (Finset.mem_filter.mp h).1
          simp only [hv, ↓reduceIte, Finset.card_insert_of_notMem hna,
            AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          push_cast; ring
        · simp only [hv, ↓reduceIte, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, zero_add]
    rw [hcoeff]
    congr 2
    ext p
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨le_of_eq h1, h1⟩, h2⟩⟩
  have hsumN :
      (∑ n ∈ (hfinN d).toFinset.filter (fun n ↦ dN n = d),
          AddMonoidAlgebra.single (vN n) (1 : ℤ)).coeff v =
        (((hfinN d).subset fun n hn ↦ le_of_eq hn.1 :
            Set.Finite {n : N | dN n = d ∧ vN n = v}).toFinset.card : ℤ) := by
    have hcoeff : ∀ (s : Finset N),
        (∑ n ∈ s, AddMonoidAlgebra.single (vN n) (1 : ℤ)).coeff v =
          ((s.filter fun n ↦ vN n = v).card : ℤ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
          Finset.filter_insert]
        by_cases hv : vN a = v
        · have hna : a ∉ s.filter fun n ↦ vN n = v := fun h ↦ ha (Finset.mem_filter.mp h).1
          simp only [hv, ↓reduceIte, Finset.card_insert_of_notMem hna,
            AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          push_cast; ring
        · simp only [hv, ↓reduceIte, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, zero_add]
    rw [hcoeff]
    congr 2
    ext n
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨le_of_eq h1, h1⟩, h2⟩⟩
  rw [hsumP, hsumN, sub_nonneg]
  exact_mod_cast coefficient_allocation_card dP vP dN vN hfinP hfinN ι hι_inj hι_d hι_v d v

/-! ### Lemma `lem:euler-tail-allocation` (Section 9.2) -/

private lemma euler_tail_aux_step {d : ℕ} (hd : 1 ≤ d) {C W : SeriesZ}
    (hCW : IsNonnegZ (C * W - W + 1)) (hW1 : IsNonnegZ (W - 1)) :
    IsNonnegZ ((C + PowerSeries.X ^ d) * (W * eulerFactorInv d) -
      W * eulerFactorInv d + 1) := by
  have h1 : (C + PowerSeries.X ^ d) * (W * eulerFactorInv d) - W * eulerFactorInv d + 1 =
      (C * W - W + 1) * eulerFactorInv d +
        PowerSeries.X ^ d * (W - 1) * eulerFactorInv d := by
    have hF : eulerFactorInv d - PowerSeries.X ^ d * eulerFactorInv d = 1 := by
      have := one_sub_X_pow_mul_eulerFactorInv hd
      rw [sub_mul, one_mul] at this
      exact this
    calc (C + PowerSeries.X ^ d) * (W * eulerFactorInv d) - W * eulerFactorInv d + 1
        = (C * W - W) * eulerFactorInv d + PowerSeries.X ^ d * W * eulerFactorInv d +
            (eulerFactorInv d - PowerSeries.X ^ d * eulerFactorInv d) := by rw [hF]; ring
      _ = (C * W - W + 1) * eulerFactorInv d +
            PowerSeries.X ^ d * (W - 1) * eulerFactorInv d := by ring
  rw [h1]
  exact isNonnegZ_add
    (isNonnegZ_mul hCW (isNonnegZ_eulerFactorInv d))
    (isNonnegZ_mul (isNonnegZ_mul (isNonnegZ_X_pow d) hW1) (isNonnegZ_eulerFactorInv d))

private lemma euler_tail_finprod_nonneg (s : Finset ℕ) (hs : ∀ k ∈ s, 1 ≤ k) (c : ℕ → ℕ) :
    let Cs : SeriesZ := ∑ k ∈ s, (c k : SeriesZ) * PowerSeries.X ^ k
    let Ws : SeriesZ := ∏ k ∈ s, eulerFactorInv k ^ c k
    IsNonnegZ (Cs * Ws - Ws + 1) ∧ IsNonnegZ (Ws - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simp only [Finset.sum_empty, Finset.prod_empty, zero_mul, zero_sub, neg_add_cancel]
      exact isNonnegZ_zero
    · simp only [Finset.prod_empty, sub_self]
      exact isNonnegZ_zero
  | insert a s ha ih =>
    have hs' : ∀ k ∈ s, 1 ≤ k := fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
    have ha1 : 1 ≤ a := hs a (Finset.mem_insert_self a s)
    obtain ⟨ihCW, ihW1⟩ := ih hs'
    set Cs : SeriesZ := ∑ k ∈ s, (c k : SeriesZ) * PowerSeries.X ^ k
    set Ws : SeriesZ := ∏ k ∈ s, eulerFactorInv k ^ c k
    have hstep : ∀ m : ℕ,
        IsNonnegZ ((Cs + (m : SeriesZ) * PowerSeries.X ^ a) * (Ws * eulerFactorInv a ^ m) -
          Ws * eulerFactorInv a ^ m + 1) ∧
        IsNonnegZ (Ws * eulerFactorInv a ^ m - 1) := by
      intro m
      induction m with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one]
        exact ⟨ihCW, ihW1⟩
      | succ m ihm =>
        have hstep1 := euler_tail_aux_step ha1 ihm.1 ihm.2
        refine ⟨?_, ?_⟩
        · convert hstep1 using 1
          push_cast; rw [pow_succ]; ring
        · have hdecomp :
              Ws * eulerFactorInv a ^ (m + 1) - 1 =
                (Ws * eulerFactorInv a ^ m - 1) * eulerFactorInv a +
                  PowerSeries.X ^ a * eulerFactorInv a := by
            have hF : eulerFactorInv a - 1 = PowerSeries.X ^ a * eulerFactorInv a :=
              sub_eq_of_eq_add' (eulerFactorInv_eq_one_add_X_pow_mul ha1)
            calc Ws * eulerFactorInv a ^ (m + 1) - 1
                = (Ws * eulerFactorInv a ^ m - 1) * eulerFactorInv a +
                    (eulerFactorInv a - 1) := by rw [pow_succ]; ring
              _ = (Ws * eulerFactorInv a ^ m - 1) * eulerFactorInv a +
                    PowerSeries.X ^ a * eulerFactorInv a := by rw [hF]
          rw [hdecomp]
          exact isNonnegZ_add
            (isNonnegZ_mul ihm.2 (isNonnegZ_eulerFactorInv a))
            (isNonnegZ_mul (isNonnegZ_X_pow a) (isNonnegZ_eulerFactorInv a))
    obtain ⟨h1, h2⟩ := hstep (c a)
    dsimp only
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    refine ⟨?_, ?_⟩
    · convert h1 using 1; ring
    · convert h2 using 1; ring

/-- The positivity identity $C W - W + 1 \ge 0$ for an Euler tail
$C(x) = \sum_{k \ge b} c_k x^k$ and $W(x) = \prod_{k \ge b} (1 - x^k)^{-c_k}$. -/
lemma isNonnegZ_tail_C_mul_W_sub_W_add_one {b : ℕ} (hb : 1 ≤ b) (c : ℕ → ℕ) :
    let C : SeriesZ := PowerSeries.mk fun k ↦ if b ≤ k then (c k : ℤ) else 0
    let W : SeriesZ := eulerProd (fun k ↦ if b ≤ k then c k else 0)
    IsNonnegZ (C * W - W + 1) := by
  intro C W
  rw [isNonnegZ_iff]
  intro n
  let c' : ℕ → ℕ := fun k ↦ if b ≤ k then c k else 0
  let Cs : SeriesZ := ∑ k ∈ Finset.Icc 1 n, (c' k : SeriesZ) * PowerSeries.X ^ k
  let Ws : SeriesZ := ∏ k ∈ Finset.Icc 1 n, eulerFactorInv k ^ c' k
  have hfin := isNonnegZ_iff.mp
    (euler_tail_finprod_nonneg (Finset.Icc 1 n) (fun k hk ↦ (Finset.mem_Icc.mp hk).1) c').1 n
  suffices hEq : (C * W - W + 1).coeff n = (Cs * Ws - Ws + 1).coeff n by
    rw [hEq]; exact hfin
  have hC : ∀ m ≤ n, C.coeff m = Cs.coeff m := by
    intro m hm
    rw [map_sum]
    have hcoeff : ∀ k ∈ Finset.Icc 1 n,
        ((c' k : SeriesZ) * PowerSeries.X ^ k).coeff m = if k = m then (c' k : ℤ) else 0 := by
      intro k _
      have hCcast : (c' k : SeriesZ) = PowerSeries.C (c' k : ℤ) := by simp
      rw [hCcast, PowerSeries.coeff_C_mul_X_pow]
      by_cases hkm : m = k
      · subst hkm; simp
      · have hmk : k ≠ m := fun h ↦ hkm h.symm
        simp [hkm, hmk]
    rw [Finset.sum_congr rfl hcoeff]
    by_cases hm0 : m = 0
    · subst hm0
      have h0 : ¬ b ≤ 0 := by omega
      simp only [C, PowerSeries.coeff_mk, h0, ↓reduceIte]
      refine (Finset.sum_eq_zero fun k hk ↦ ?_).symm
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simp [show k ≠ 0 by omega]
    · have hmem : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hm⟩
      rw [Finset.sum_eq_single m (fun k _ hkm ↦ by simp [hkm]) (fun h ↦ False.elim (h hmem))]
      simp only [↓reduceIte]
      by_cases hbm : b ≤ m <;> simp [C, c', hbm]
  have hW : ∀ m ≤ n, W.coeff m = Ws.coeff m := fun m hm ↦
    coeff_eulerProd_eq_prod_of_le c' hm
  rw [map_add, map_sub, map_add, map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    hW n le_rfl]
  congr 2
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
  rw [hC x.1 (by omega), hW x.2 (by omega)]

/-- **Lemma `lem:euler-tail-allocation`** (Section 9.2): absorbing finitely many defects into an
Euler tail. If $b \ge 1$, $C(x) = \sum_{k \ge b} c_k x^k$, $W(x) = \prod_{k \ge b}
(1 - x^k)^{-c_k}$, and $A_+ \ge P C$ coefficientwise with $P \ge 0$, then
$(A_+ - P) W + P = (A_+ - P C) W + P (C W - W + 1) \ge 0$. -/
theorem euler_tail_allocation {b : ℕ} (hb : 1 ≤ b) (c : ℕ → ℕ)
    {P A_plus : SeriesZ} (hP : IsNonnegZ P)
    (hcap : IsNonnegZ (A_plus - P * PowerSeries.mk fun k ↦ if b ≤ k then (c k : ℤ) else 0)) :
    let C : SeriesZ := PowerSeries.mk fun k ↦ if b ≤ k then (c k : ℤ) else 0
    let W : SeriesZ := eulerProd (fun k ↦ if b ≤ k then c k else 0)
    (A_plus - P) * W + P = (A_plus - P * C) * W + P * (C * W - W + 1) ∧
      IsNonnegZ ((A_plus - P) * W + P) := by
  intro C W
  have hid : (A_plus - P) * W + P = (A_plus - P * C) * W + P * (C * W - W + 1) := by ring
  refine ⟨hid, ?_⟩
  rw [hid]
  exact isNonnegZ_add
    (isNonnegZ_mul hcap (isNonnegZ_eulerProd _))
    (isNonnegZ_mul hP (isNonnegZ_tail_C_mul_W_sub_W_add_one hb c))

/-- Exact negative-coefficient locus corollary of Lemma `lem:euler-tail-allocation`. -/
theorem euler_tail_allocation_exact {b : ℕ} (hb : 1 ≤ b) (c : ℕ → ℕ)
    {P A_plus : SeriesZ} (hP : IsNonnegZ P)
    (hcap : IsNonnegZ (A_plus - P * PowerSeries.mk fun k ↦ if b ≤ k then (c k : ℤ) else 0))
    (hPdeg : ∀ d, b ≤ d → P.coeff d = 0)
    (hdisj : ∀ d, 0 < P.coeff d → A_plus.coeff d = 0) :
    let W : SeriesZ := eulerProd (fun k ↦ if b ≤ k then c k else 0)
    (∀ d, 0 < P.coeff d → ((A_plus - P) * W).coeff d = -P.coeff d) ∧
      (∀ d, P.coeff d = 0 → 0 ≤ ((A_plus - P) * W).coeff d) := by
  intro W
  have hmain := (euler_tail_allocation hb c hP hcap).2
  have hWbelow : ∀ m, 0 < m → m < b → W.coeff m = 0 := by
    intro m hm0 hmb
    rw [coeff_eulerProd_eq_prod_of_le _ le_rfl]
    have h1 : (∏ k ∈ Finset.Icc 1 m, eulerFactorInv k ^ (if b ≤ k then c k else 0)) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      have hnb : ¬ b ≤ k := by omega
      simp [hnb]
    rw [h1, PowerSeries.coeff_one]
    have hm0' : m ≠ 0 := by omega
    simp [hm0']
  refine ⟨fun d hd ↦ ?_, fun d hd ↦ ?_⟩
  · have hdb : d < b := by
      by_contra hge
      have := hPdeg d (by omega); omega
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (d, 0)]
    · rw [coeff_zero_eulerProd, mul_one, map_sub, hdisj d hd, zero_sub]
    · intro x hx hne
      have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
      have hx2 : 0 < x.2 := by
        by_contra h0; exact hne (Prod.ext (by omega) (by omega))
      rw [hWbelow x.2 hx2 (by omega), mul_zero]
    · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr (add_zero d)))
  · have hnn := isNonnegZ_iff.mp hmain d
    rw [map_add, hd, add_zero] at hnn
    exact hnn

/-! ### Lemma `lem:residue-tail` (Appendix A.1) -/

/-- Integer binomial polynomial $\binom{y}{k} = \frac{y (y - 1) \cdots (y - k + 1)}{k!}$ for
$y \in \mathbb{Z}$ and $k \in \mathbb{N}$ (Appendix A.1, Equation `eq:residue-tail-formula`). -/
def intBinom (y : ℤ) (k : ℕ) : ℤ :=
  (∏ i ∈ Finset.range k, (y - (i : ℤ))) / (k.factorial : ℤ)

/-- Definitional formula for `intBinom`. -/
lemma intBinom_def (y : ℤ) (k : ℕ) :
    intBinom y k = (∏ i ∈ Finset.range k, (y - (i : ℤ))) / (k.factorial : ℤ) := by rfl

@[simp]
lemma intBinom_zero (y : ℤ) : intBinom y 0 = 1 := by
  simp [intBinom_def]

lemma intBinom_natCast (n k : ℕ) : intBinom (n : ℤ) k = (Nat.choose n k : ℤ) := by
  rw [intBinom_def]
  have hprod : (∏ i ∈ Finset.range k, ((n : ℤ) - (i : ℤ))) = (n.descFactorial k : ℤ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      by_cases hkn : k ≤ n
      · push_cast [Nat.cast_sub hkn]; ring
      · have h0 : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [h0]
  have hdesc : n.descFactorial k = n.choose k * k.factorial :=
    (Nat.descFactorial_eq_factorial_mul_choose n k).trans (mul_comm _ _)
  rw [hprod, hdesc]
  push_cast
  exact Int.mul_ediv_cancel _ (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero k))

lemma intBinom_of_nonneg_of_lt {y : ℤ} {k : ℕ} (hy0 : 0 ≤ y) (hyk : y < k) :
    intBinom y k = 0 := by
  lift y to ℕ using hy0
  rw [intBinom_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private lemma coeff_eulerFactorInv_pow_one_succ (k m : ℕ) :
    ((eulerFactorInv 1) ^ (k + 1)).coeff m = (Nat.choose (m + k) k : ℤ) := by
  induction k generalizing m with
  | zero =>
    simp [coeff_eulerFactorInv le_rfl]
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hsum :
        ∑ x ∈ Finset.antidiagonal m, (eulerFactorInv 1 ^ (k + 1)).coeff x.1 *
          (eulerFactorInv 1).coeff x.2 =
          ∑ i ∈ Finset.range (m + 1), (Nat.choose (i + k) k : ℤ) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (eulerFactorInv 1 ^ (k + 1)).coeff a * (eulerFactorInv 1).coeff b)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ih i, coeff_eulerFactorInv le_rfl]
      simp
    rw [hsum]
    norm_cast
    rw [Nat.sum_range_add_choose, add_assoc]

private lemma coeff_eulerFactorInv_pow_one (r m : ℕ) (hr : 1 ≤ r) :
    ((eulerFactorInv 1) ^ r).coeff m = (Nat.choose (m + r - 1) (r - 1) : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [coeff_eulerFactorInv_pow_one_succ]
  congr 2

private lemma coeff_eulerFactorInv_pow {L r : ℕ} (hL : 1 ≤ L) (hr : 1 ≤ r) (n : ℕ) :
    ((eulerFactorInv L) ^ r).coeff n =
      if L ∣ n then (Nat.choose (n / L + r - 1) (r - 1) : ℤ) else 0 := by
  have hExp : eulerFactorInv L = PowerSeries.expand L (by omega) (eulerFactorInv 1) := by
    ext m
    rw [coeff_eulerFactorInv hL]
    by_cases h : L ∣ m
    · obtain ⟨k, rfl⟩ := h
      rw [PowerSeries.coeff_expand_mul, coeff_eulerFactorInv le_rfl]
      simp
    · rw [PowerSeries.coeff_expand_of_not_dvd L (by omega) _ h]
      simp [h]
  rw [hExp, ← map_pow]
  by_cases h : L ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [PowerSeries.coeff_expand_mul]
    have hdiv : L * m / L = m := Nat.mul_div_cancel_left m (by omega)
    simp only [dvd_mul_right, ↓reduceIte, hdiv]
    exact coeff_eulerFactorInv_pow_one r m hr
  · rw [PowerSeries.coeff_expand_of_not_dvd L (by omega) _ h]
    simp [h]

/-- **Lemma `lem:residue-tail`** (Appendix A.1): for $r \ge 1$, positive integers $d_1, \ldots, d_r$
dividing $L \ge 1$, and $N(x) \in \mathbb{Z}[x]$, putting
$F(x) = N(x) / \prod_{i=1}^r (1 - x^{d_i})$ and
$A(x) = N(x) \prod_{i=1}^r (1 + x^{d_i} + \cdots + x^{L - d_i})$, for every residue $0 \le s < L$,
every $J_s$ such that $[x^{s + L j}] A(x) = 0$ for all $j > J_s$, and every
$m \ge J_s + 1 - r$ (in $\mathbb{N}$),
$[x^{s + L m}] F(x) = \sum_{j = 0}^{J_s} [x^{s + L j}] A(x) \binom{m - j + r - 1}{r - 1}$. -/
theorem residue_tail_formula {r : ℕ} (hr : 1 ≤ r) {d : Fin r → ℕ}
    (hd : ∀ i, 1 ≤ d i) {L : ℕ} (hL : 1 ≤ L) (hdL : ∀ i, d i ∣ L)
    (N : Polynomial ℤ) :
    let F : SeriesZ := N.toPowerSeries * ∏ i : Fin r, eulerFactorInv (d i)
    let A : Polynomial ℤ :=
      N * ∏ i : Fin r, ∑ j ∈ Finset.range (L / d i), Polynomial.X ^ (j * d i)
    F = A.toPowerSeries * (eulerFactorInv L) ^ r ∧
      ∀ (s : ℕ), s < L → ∀ (Js m : ℕ),
        (∀ j, Js < j → A.coeff (s + L * j) = 0) →
        Js ≤ m + r - 1 →
        F.coeff (s + L * m) =
          ∑ j ∈ Finset.range (Js + 1),
            A.coeff (s + L * j) * intBinom ((m : ℤ) - (j : ℤ) + ((r - 1 : ℕ) : ℤ)) (r - 1) := by
  intro F A
  have hF : F = A.toPowerSeries * (eulerFactorInv L) ^ r := by
    have hfactor : ∀ i : Fin r,
        eulerFactorInv (d i) =
          (∑ j ∈ Finset.range (L / d i), (PowerSeries.X : SeriesZ) ^ (j * d i)) *
            eulerFactorInv L := by
      intro i
      rw [← one_sub_X_pow_mul_eulerFactorInv_dvd (hd i) (hdL i)]
      calc eulerFactorInv (d i)
          = eulerFactorInv (d i) * ((1 - PowerSeries.X ^ L) * eulerFactorInv L) := by
              rw [one_sub_X_pow_mul_eulerFactorInv hL, mul_one]
        _ = ((1 - PowerSeries.X ^ L) * eulerFactorInv (d i)) * eulerFactorInv L := by ring
    have hAps : A.toPowerSeries =
        N.toPowerSeries *
          ∏ i : Fin r, ∑ j ∈ Finset.range (L / d i), (PowerSeries.X : SeriesZ) ^ (j * d i) := by
      change (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) A = _
      simp only [A, map_mul, map_prod, map_sum, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X]
    calc F = N.toPowerSeries * ∏ i : Fin r,
              ((∑ j ∈ Finset.range (L / d i), (PowerSeries.X : SeriesZ) ^ (j * d i)) *
                eulerFactorInv L) := by
              simp only [F]; congr 1; exact Finset.prod_congr rfl fun i _ ↦ hfactor i
      _ = N.toPowerSeries *
            ((∏ i : Fin r, ∑ j ∈ Finset.range (L / d i), (PowerSeries.X : SeriesZ) ^ (j * d i)) *
              (eulerFactorInv L) ^ r) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = A.toPowerSeries * (eulerFactorInv L) ^ r := by rw [hAps]; ring
  refine ⟨hF, fun s hs Js m hJs hcut ↦ ?_⟩
  rw [hF, PowerSeries.coeff_mul]
  have hsum_range :
      ∑ x ∈ Finset.antidiagonal (s + L * m),
        A.toPowerSeries.coeff x.1 * ((eulerFactorInv L) ^ r).coeff x.2 =
      ∑ j ∈ Finset.range (m + 1),
        A.coeff (s + L * j) * (Nat.choose (m - j + r - 1) (r - 1) : ℤ) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ A.toPowerSeries.coeff a * ((eulerFactorInv L) ^ r).coeff b)]
    symm
    refine Finset.sum_of_injOn (fun j ↦ s + L * j)
      (fun _ _ _ _ h ↦ by nlinarith)
      (fun j hj ↦ Finset.mem_range.mpr
        (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); nlinarith))
      (fun a ha hnot ↦ ?_)
      (fun j hj ↦ ?_)
    · have ham : a ≤ s + L * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hnd : ¬ L ∣ (s + L * m - a) := by
        intro ⟨k, hk⟩
        have hlt : L * k < L * (m + 1) := by
          calc L * k = s + L * m - a := hk.symm
            _ ≤ s + L * m := Nat.sub_le _ _
            _ < L + L * m := by omega
            _ = L * (m + 1) := by ring
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
        apply hnot
        refine ⟨m - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
        dsimp only
        rw [Nat.mul_sub]
        have hlk_le : L * k ≤ L * m := Nat.mul_le_mul_left L hkm
        omega
      rw [coeff_eulerFactorInv_pow hL hr]
      simp [hnd]
    · have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : s + L * m - (s + L * j) = L * (m - j) := by
        rw [Nat.mul_sub]; omega
      have hdiv : L * (m - j) / L = m - j := Nat.mul_div_cancel_left (m - j) (by omega)
      rw [hsub, coeff_eulerFactorInv_pow hL hr]
      simp only [dvd_mul_right, ↓reduceIte, hdiv, Polynomial.coeff_coe]
  rw [hsum_range]
  have hcast :
      ∑ j ∈ Finset.range (m + 1),
          A.coeff (s + L * j) * (Nat.choose (m - j + r - 1) (r - 1) : ℤ) =
        ∑ j ∈ Finset.range (m + 1),
          A.coeff (s + L * j) *
            intBinom ((m : ℤ) - (j : ℤ) + ((r - 1 : ℕ) : ℤ)) (r - 1) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hEq : ((m - j + r - 1 : ℕ) : ℤ) = (m : ℤ) - (j : ℤ) + ((r - 1 : ℕ) : ℤ) := by omega
    rw [← intBinom_natCast, hEq]
  rw [hcast]
  let f : ℕ → ℤ := fun j ↦
    A.coeff (s + L * j) * intBinom ((m : ℤ) - (j : ℤ) + ((r - 1 : ℕ) : ℤ)) (r - 1)
  change ∑ j ∈ Finset.range (m + 1), f j = ∑ j ∈ Finset.range (Js + 1), f j
  have h1 : ∑ j ∈ Finset.range (m + 1), f j = ∑ j ∈ Finset.range (max m Js + 1), f j := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj1 hj2 ↦ ?_
    have hjm : m < j := by
      rw [Finset.mem_range] at hj2; omega
    have hjle : j ≤ Js := by
      rw [Finset.mem_range] at hj1; omega
    have hzero : intBinom ((m : ℤ) - (j : ℤ) + ((r - 1 : ℕ) : ℤ)) (r - 1) = 0 :=
      intBinom_of_nonneg_of_lt (by omega) (by omega)
    simp [f, hzero]
  have h2 : ∑ j ∈ Finset.range (Js + 1), f j = ∑ j ∈ Finset.range (max m Js + 1), f j := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj2 ↦ ?_
    have hgt : Js < j := by
      rw [Finset.mem_range] at hj2; omega
    simp [f, hJs j hgt]
  exact h1.trans h2.symm

/-- Uniform cutoff corollary of Lemma `lem:residue-tail` (Equation `eq:residue-tail-cutoff`):
$J_s = \lfloor \deg A / L \rfloor$ suffices uniformly for all residue classes $0 \le s < L$. -/
theorem residue_tail_cutoff {r : ℕ} (hr : 1 ≤ r) {d : Fin r → ℕ}
    (hd : ∀ i, 1 ≤ d i) {L : ℕ} (hL : 1 ≤ L) (hdL : ∀ i, d i ∣ L)
    (N : Polynomial ℤ) :
    let F : SeriesZ := N.toPowerSeries * ∏ i : Fin r, eulerFactorInv (d i)
    let A : Polynomial ℤ :=
      N * ∏ i : Fin r, ∑ j ∈ Finset.range (L / d i), Polynomial.X ^ (j * d i)
    ∀ (s : ℕ), s < L → ∀ (m : ℕ), A.natDegree / L ≤ m + r - 1 →
      F.coeff (s + L * m) =
        ∑ j ∈ Finset.range (A.natDegree / L + 1),
          A.coeff (s + L * j) * intBinom ((m : ℤ) - (j : ℤ) + ((r - 1 : ℕ) : ℤ)) (r - 1) := by
  intro F A s hs m hm
  refine (residue_tail_formula hr hd hL hdL N).2 s hs (A.natDegree / L) m (fun j hj ↦ ?_) hm
  refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  have hlt : A.natDegree < L * j := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < L)).mp hj
  exact lt_of_lt_of_le hlt (Nat.le_add_left _ _)

end Papers.arxiv_2610_28186
