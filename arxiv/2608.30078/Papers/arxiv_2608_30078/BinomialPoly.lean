module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Younis, "Sets whose differences
   avoid a bracket quadratic", arXiv:2608.30078, https://arxiv.org/abs/2608.30078. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NilfactorGowers.MalcevPoly
public import Papers.arxiv_2608_30078.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial-Basis Polynomial Algebra, Lemma 7.1, and Product Downward Induction

Polynomial binomial-basis infrastructure supporting Section 7 (bracket polynomials) of
Khalid Younis, *Sets whose differences avoid a bracket quadratic* (`arXiv:2608.30078`):

* The binomial-basis coefficient `binomCoeff P i = Δ^i P(0)` and its linearity, degree
  vanishing, leading-term formula `binomCoeff_natDegree_eq`, recovery `binomCoeff_choosePoly`,
  exact expansions `eval_eq_sum_binomCoeff`, `eval_eq_sum_Icc_binomCoeff`,
  `poly_eq_sum_binomCoeff`, rational-polynomial preservation (`binomCoeff_ratPoly`,
  `binomCoeff_ratPoly_eq_zero_of_gt`), and bridges to `AddCircle.binomPoly` and
  `AddCircle.smoothnessNorm` (`binomPoly_eval_addCircle`, `smoothnessNorm_poly_le_iff`).
* Upper-triangular rational change of basis between monomial coefficients `P.coeff i` and
  binomial coefficients `binomCoeff P j` (`exists_coeff_eq_div_factorial_add_rat_sum`,
  `exists_binomCoeff_eq_factorial_mul_coeff_add_rat_sum`), giving
  `isRatPoly_iff_forall_rat_binomCoeff`, `notRatPoly_iff_exists_irrational_binomCoeff`,
  `exists_irrational_binomCoeff_ge_of_irrational_coeff`, and maximal irrational binomial
  coefficients preserving irrationality-exponent upper bounds
  (`exists_max_irrational_binomCoeff_gt_with_exponent`,
  `exists_max_irrational_binomCoeff_with_exponent`).
* Lemma 7.1 (`exists_irrational_sq_binomCoeff_gt_deg`) and Lemma 7.3 characterization
  (`exists_quadIrrat_mul_ratPoly_of_sq_rat`).
* Product binomial-coefficient identities and downward induction (`binomCoeff_mul_eq`,
  `binomCoeff_mul_le`, `binomCoeff_mul_top_formula`, `exists_binomCoeff_bound_of_mul_bound`).

## Main declarations

* `Papers.«arxiv-2608.30078».binomCoeff`, `binomCoeff_def`, `binomCoeff_zero`,
  `binomCoeff_add`, `binomCoeff_sub`, `binomCoeff_neg`, `binomCoeff_C_mul`, `binomCoeff_sum`,
  `binomCoeff_eq_zero_of_gt_natDegree`, `eval_eq_sum_binomCoeff`, `eval_eq_sum_Icc_binomCoeff`,
  `poly_eq_sum_binomCoeff`, `binomCoeff_choosePoly`, `binomCoeff_natDegree_eq`,
  `binomCoeff_ratPoly`, `binomCoeff_ratPoly_eq_zero_of_gt`, `binomPoly_eval_addCircle`,
  `smoothnessNorm_poly_le_iff`.
* `Papers.«arxiv-2608.30078».exists_coeff_eq_div_factorial_add_rat_sum`,
  `exists_binomCoeff_eq_factorial_mul_coeff_add_rat_sum`,
  `isRatPoly_iff_forall_rat_binomCoeff`, `notRatPoly_iff_exists_irrational_binomCoeff`,
  `exists_irrational_binomCoeff_ge_of_irrational_coeff`,
  `exists_max_irrational_binomCoeff_gt_with_exponent`,
  `exists_max_irrational_binomCoeff_with_exponent`.
* `Papers.«arxiv-2608.30078».exists_irrational_sq_binomCoeff_gt_deg`,
  `exists_quadIrrat_mul_ratPoly_of_sq_rat`.
* `Papers.«arxiv-2608.30078».binomCoeff_mul_eq`, `binomCoeff_mul_le`,
  `binomCoeff_mul_top_formula`, `exists_binomCoeff_bound_of_mul_bound`.

## Source correspondence

* `main.tex` (`arXiv:2608.30078`):
  - Section 7.1 (line 690): `eval_eq_sum_binomCoeff`,
    `exists_max_irrational_binomCoeff_with_exponent`.
  - Section 7.2 (lines 770–788): `exists_irrational_sq_binomCoeff_gt_deg` (Lemma 7.1),
    `exists_max_irrational_binomCoeff_gt_with_exponent`, `binomCoeff_mul_le`,
    `binomCoeff_mul_top_formula`, `exists_binomCoeff_bound_of_mul_bound`.
  - Section 7.3 (line 859, Lemma 7.3): `exists_quadIrrat_mul_ratPoly_of_sq_rat`.
-/

public section

open Polynomial
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_30078

/-! ### Section 1: Binomial-Basis Expansion of Real Polynomials -/

private lemma realFwdDiff_zero_fun (k : ℕ) (n : ℤ) :
    QuotientGroup.realFwdDiff k (fun _ : ℤ ↦ (0 : ℝ)) n = 0 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [QuotientGroup.realFwdDiff_succ, ih, ih, sub_self]

private lemma realFwdDiff_add (k : ℕ) (f g : ℤ → ℝ) (n : ℤ) :
    QuotientGroup.realFwdDiff k (fun m ↦ f m + g m) n =
      QuotientGroup.realFwdDiff k f n + QuotientGroup.realFwdDiff k g n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [QuotientGroup.realFwdDiff_succ, ih]; ring

private lemma realFwdDiff_sub (k : ℕ) (f g : ℤ → ℝ) (n : ℤ) :
    QuotientGroup.realFwdDiff k (fun m ↦ f m - g m) n =
      QuotientGroup.realFwdDiff k f n - QuotientGroup.realFwdDiff k g n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [QuotientGroup.realFwdDiff_succ, ih]; ring

private lemma realFwdDiff_neg (k : ℕ) (f : ℤ → ℝ) (n : ℤ) :
    QuotientGroup.realFwdDiff k (fun m ↦ -f m) n = -QuotientGroup.realFwdDiff k f n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [QuotientGroup.realFwdDiff_succ, ih]; ring

private lemma realFwdDiff_const_mul (k : ℕ) (c : ℝ) (f : ℤ → ℝ) (n : ℤ) :
    QuotientGroup.realFwdDiff k (fun m ↦ c * f m) n = c * QuotientGroup.realFwdDiff k f n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [QuotientGroup.realFwdDiff_succ, ih]; ring

private lemma realFwdDiff_sum {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → ℤ → ℝ) (n : ℤ) :
    QuotientGroup.realFwdDiff k (fun m ↦ ∑ x ∈ s, f x m) n =
      ∑ x ∈ s, QuotientGroup.realFwdDiff k (f x) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using realFwdDiff_zero_fun k n
  | insert a s ha ih =>
    have hfun : (fun m ↦ ∑ x ∈ insert a s, f x m) = fun m ↦ f a m + ∑ x ∈ s, f x m :=
      funext fun m ↦ Finset.sum_insert ha
    rw [hfun, realFwdDiff_add, ih, Finset.sum_insert ha]

private lemma realFwdDiff_ring_choose (k j : ℕ) (n : ℤ) :
    QuotientGroup.realFwdDiff k (fun m : ℤ ↦ ((Ring.choose m j : ℤ) : ℝ)) n =
      if k ≤ j then ((Ring.choose n (j - k) : ℤ) : ℝ) else 0 := by
  induction k generalizing j n with
  | zero => simp [QuotientGroup.realFwdDiff_zero]
  | succ k ih =>
    rw [QuotientGroup.realFwdDiff_succ_eq_shift]
    cases j with
    | zero =>
      have hfun : (fun m : ℤ ↦
          ((Ring.choose (m + 1) 0 : ℤ) : ℝ) - ((Ring.choose m 0 : ℤ) : ℝ)) = fun _ ↦ 0 := by
        funext m; simp
      rw [hfun, realFwdDiff_zero_fun]; simp
    | succ j =>
      have hfun : (fun m : ℤ ↦
          ((Ring.choose (m + 1) (j + 1) : ℤ) : ℝ) - ((Ring.choose m (j + 1) : ℤ) : ℝ)) =
          fun m : ℤ ↦ ((Ring.choose m j : ℤ) : ℝ) := by
        funext m; rw [Ring.choose_succ_succ]; push_cast; ring
      rw [hfun, ih j n]; simp [Nat.succ_sub_succ_eq_sub]

private lemma realFwdDiff_ring_choose_zero (k j : ℕ) :
    QuotientGroup.realFwdDiff k (fun m : ℤ ↦ ((Ring.choose m j : ℤ) : ℝ)) 0 =
      if k = j then 1 else 0 := by
  rw [realFwdDiff_ring_choose]
  split_ifs with hle heq
  · subst heq; simp
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j - k ≠ 0)
    rw [hm, Ring.choose_zero_succ]; simp
  · omega
  · rfl

/-- The `i`-th binomial-basis coefficient of a real polynomial `P`, defined as the `i`-th
iterated forward difference of `n ↦ P(n)` evaluated at `0`. -/
noncomputable def binomCoeff (P : Polynomial ℝ) (i : ℕ) : ℝ :=
  QuotientGroup.realFwdDiff i (fun n : ℤ ↦ P.eval (n : ℝ)) 0

/-- Definitional unfolding of `binomCoeff`. -/
lemma binomCoeff_def (P : Polynomial ℝ) (i : ℕ) :
    binomCoeff P i = QuotientGroup.realFwdDiff i (fun n : ℤ ↦ P.eval (n : ℝ)) 0 := by rfl

@[simp]
theorem binomCoeff_zero (P : Polynomial ℝ) : binomCoeff P 0 = P.eval 0 := by
  rw [binomCoeff_def, QuotientGroup.realFwdDiff_zero, Int.cast_zero]

theorem binomCoeff_add (P Q : Polynomial ℝ) (i : ℕ) :
    binomCoeff (P + Q) i = binomCoeff P i + binomCoeff Q i := by
  simp only [binomCoeff_def, Polynomial.eval_add]
  exact realFwdDiff_add i _ _ 0

theorem binomCoeff_sub (P Q : Polynomial ℝ) (i : ℕ) :
    binomCoeff (P - Q) i = binomCoeff P i - binomCoeff Q i := by
  simp only [binomCoeff_def, Polynomial.eval_sub]
  exact realFwdDiff_sub i _ _ 0

theorem binomCoeff_neg (P : Polynomial ℝ) (i : ℕ) :
    binomCoeff (-P) i = -binomCoeff P i := by
  simp only [binomCoeff_def, Polynomial.eval_neg]
  exact realFwdDiff_neg i _ 0

theorem binomCoeff_C_mul (c : ℝ) (P : Polynomial ℝ) (i : ℕ) :
    binomCoeff (Polynomial.C c * P) i = c * binomCoeff P i := by
  simp only [binomCoeff_def, Polynomial.eval_mul, Polynomial.eval_C]
  exact realFwdDiff_const_mul i c _ 0

theorem binomCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (i : ℕ) :
    binomCoeff (∑ x ∈ s, f x) i = ∑ x ∈ s, binomCoeff (f x) i := by
  simp only [binomCoeff_def]
  have hfun : (fun n : ℤ ↦ (∑ x ∈ s, f x).eval (n : ℝ)) =
      fun n : ℤ ↦ ∑ x ∈ s, (f x).eval (n : ℝ) :=
    funext fun n ↦ by rw [← Polynomial.coe_evalRingHom, map_sum]
  rw [hfun]
  exact realFwdDiff_sum s i (fun x n ↦ (f x).eval (n : ℝ)) 0

/-- Recovering binomial-basis coefficients from an expansion `P(n) = ∑_{j=0}^D a_j \binom{n}{j}`
over `ℤ`. -/
theorem binomCoeff_choosePoly {P : Polynomial ℝ} {D : ℕ} {a : ℕ → ℝ}
    (h : ∀ n : ℤ,
      P.eval (n : ℝ) = ∑ j ∈ Finset.range (D + 1), ((Ring.choose n j : ℤ) : ℝ) * a j) :
    (∀ j ≤ D, binomCoeff P j = a j) ∧ (∀ j > D, binomCoeff P j = 0) := by
  have hcalc (i : ℕ) : binomCoeff P i = if i ≤ D then a i else 0 := by
    rw [binomCoeff_def]
    have hfun : (fun n : ℤ ↦ P.eval (n : ℝ)) =
        fun n : ℤ ↦ ∑ j ∈ Finset.range (D + 1), a j * ((Ring.choose n j : ℤ) : ℝ) :=
      funext fun n ↦ by rw [h n]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hfun, realFwdDiff_sum]
    have hterm (j : ℕ) :
        QuotientGroup.realFwdDiff i (fun m : ℤ ↦ a j * ((Ring.choose m j : ℤ) : ℝ)) 0 =
          if i = j then a j else 0 := by
      rw [realFwdDiff_const_mul, realFwdDiff_ring_choose_zero]; split_ifs <;> simp
    simp_rw [hterm]
    by_cases hi : i ≤ D
    · have hmem : i ∈ Finset.range (D + 1) := Finset.mem_range.mpr (by omega)
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd hi h',
        Finset.sum_eq_single i (fun j _ hj ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hj)
          (fun hn ↦ absurd hmem hn),
        ite_eq_left_iff.mpr fun h' ↦ absurd rfl h']
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hi]
      exact Finset.sum_eq_zero fun j hj ↦
        ite_eq_right_iff.mpr fun heq ↦ by have := Finset.mem_range.mp hj; omega
  exact ⟨fun j hj ↦ by rw [hcalc j, ite_eq_left_iff.mpr fun h' ↦ absurd hj h'],
    fun j hj ↦ by rw [hcalc j, ite_eq_right_iff.mpr fun h' ↦ by omega]⟩

/-- Binomial-basis coefficients strictly above the degree vanish. -/
theorem binomCoeff_eq_zero_of_gt_natDegree {P : Polynomial ℝ} {i : ℕ} (hi : P.natDegree < i) :
    binomCoeff P i = 0 := by
  obtain ⟨a, ha⟩ := QuotientGroup.exists_binom_coeffs_of_natDegree_le (s := P.natDegree) le_rfl
  exact (binomCoeff_choosePoly ha).2 i hi

/-- Exact binomial-basis evaluation identity for `P` on `ℤ`. -/
theorem eval_eq_sum_binomCoeff (P : Polynomial ℝ) (D : ℕ) (hD : P.natDegree ≤ D) (n : ℤ) :
    P.eval (n : ℝ) = ∑ j ∈ Finset.range (D + 1), ((Ring.choose n j : ℤ) : ℝ) * binomCoeff P j := by
  obtain ⟨a, ha⟩ := QuotientGroup.exists_binom_coeffs_of_natDegree_le hD
  have hrec := (binomCoeff_choosePoly ha).1
  rw [ha n]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [hrec j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- Exact binomial-basis evaluation identity on `ℤ` when `P(0) = 0`, summed over `1 ≤ j ≤ D`. -/
theorem eval_eq_sum_Icc_binomCoeff {P : Polynomial ℝ} {D : ℕ}
    (hP0 : P.eval 0 = 0) (hD : P.natDegree ≤ D) (n : ℤ) :
    P.eval (n : ℝ) = ∑ j ∈ Finset.Icc 1 D, ((Ring.choose n j : ℤ) : ℝ) * binomCoeff P j := by
  rw [eval_eq_sum_binomCoeff P D hD n]
  have hsplit : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), binomCoeff_zero, hP0, mul_zero, zero_add]

private lemma eq_of_eval_int_eq {P Q : Polynomial ℝ}
    (h : ∀ n : ℤ, P.eval (n : ℝ) = Q.eval (n : ℝ)) : P = Q := by
  by_contra hne
  let R : Polynomial ℝ := P - Q
  have hR0 : R ≠ 0 := sub_ne_zero.mpr hne
  have hsub : (Finset.range (R.natDegree + 1)).image ((↑) : ℕ → ℝ) ⊆ R.roots.toFinset := by
    intro x hx
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR0, Polynomial.IsRoot.def]
    have hn := h (n : ℤ)
    simp only [R, Polynomial.eval_sub, Int.cast_natCast] at hn ⊢
    linarith
  have hcard1 : ((Finset.range (R.natDegree + 1)).image ((↑) : ℕ → ℝ)).card = R.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hcard2 : R.roots.toFinset.card ≤ R.natDegree :=
    (Multiset.toFinset_card_le R.roots).trans (Polynomial.card_roots' R)
  have hle := Finset.card_le_card hsub
  omega

/-- Exact polynomial expansion in the binomial polynomial basis `QuotientGroup.choosePoly`. -/
theorem poly_eq_sum_binomCoeff (P : Polynomial ℝ) (D : ℕ) (hD : P.natDegree ≤ D) :
    P = ∑ j ∈ Finset.range (D + 1), Polynomial.C (binomCoeff P j) * QuotientGroup.choosePoly j := by
  refine eq_of_eval_int_eq fun n ↦ ?_
  rw [eval_eq_sum_binomCoeff P D hD n, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    QuotientGroup.choosePoly_eval_int]
  ring

private noncomputable def choosePolyRat : ℕ → Polynomial ℚ
  | 0 => 1
  | k + 1 => Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) * choosePolyRat k *
      (Polynomial.X - Polynomial.C (k : ℚ))

private lemma choosePolyRat_eval_int (k : ℕ) (n : ℤ) :
    (choosePolyRat k).eval (n : ℚ) = ((Ring.choose n k : ℤ) : ℚ) := by
  have heval : ∀ m : ℕ, (choosePolyRat m).eval (n : ℚ) =
      ((m.factorial : ℚ)⁻¹) * ∏ j ∈ Finset.range m, ((n : ℚ) - (j : ℚ)) := by
    intro m
    induction m with
    | zero => simp [choosePolyRat]
    | succ m ih =>
      rw [choosePolyRat, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ih, Finset.prod_range_succ,
        Nat.factorial_succ, Nat.cast_mul, mul_inv]
      ring
  have hsmeval : ∀ m : ℕ, (descPochhammer ℤ m).smeval n =
      ∏ j ∈ Finset.range m, (n - (j : ℤ)) := by
    intro m
    induction m with
    | zero => simp [descPochhammer_zero]
    | succ m ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ,
        Polynomial.smeval_sub, Polynomial.smeval_X, ← Polynomial.C_eq_natCast, Polynomial.smeval_C]
      simp
  have hmulZ : (k.factorial : ℤ) * Ring.choose n k = ∏ j ∈ Finset.range k, (n - (j : ℤ)) := by
    have h1 := (Ring.descPochhammer_eq_factorial_smul_choose n k).symm
    rwa [nsmul_eq_mul, hsmeval] at h1
  have hmulQ : (k.factorial : ℚ) * ((Ring.choose n k : ℤ) : ℚ) =
      ∏ j ∈ Finset.range k, ((n : ℚ) - (j : ℚ)) := by
    have h := congrArg ((↑) : ℤ → ℚ) hmulZ
    simpa [Int.cast_prod] using h
  have hfac : (k.factorial : ℚ) ≠ 0 := by positivity
  rw [heval k, ← hmulQ, inv_mul_cancel_left₀ hfac]

private lemma choosePolyRat_map (k : ℕ) :
    (choosePolyRat k).map (algebraMap ℚ ℝ) = QuotientGroup.choosePoly k := by
  refine eq_of_eval_int_eq fun n ↦ ?_
  have hev : ((choosePolyRat k).map (algebraMap ℚ ℝ)).eval (n : ℝ) =
      (((choosePolyRat k).eval (n : ℚ) : ℚ) : ℝ) := by
    rw [show (n : ℝ) = algebraMap ℚ ℝ (n : ℚ) by simp, Polynomial.eval_map_algebraMap]
    simp [Polynomial.aeval_def]
  rw [hev, choosePolyRat_eval_int, QuotientGroup.choosePoly_eval_int, Rat.cast_intCast]

private lemma natDegree_choosePolyRat_le : ∀ k : ℕ, (choosePolyRat k).natDegree ≤ k
  | 0 => by simp [choosePolyRat]
  | k + 1 => by
    rw [choosePolyRat]
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := (Polynomial.natDegree_C_mul_le (((k + 1 : ℕ) : ℚ)⁻¹) (choosePolyRat k)).trans
      (natDegree_choosePolyRat_le k)
    have h2 : (Polynomial.X - Polynomial.C (k : ℚ)).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    omega

private lemma choosePolyRat_coeff_self :
    ∀ k : ℕ, (choosePolyRat k).coeff k = ((k.factorial : ℚ)⁻¹)
  | 0 => by simp [choosePolyRat]
  | k + 1 => by
    rw [choosePolyRat]
    have hdeg : (Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) * choosePolyRat k).natDegree ≤ k :=
      (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_choosePolyRat_le k)
    have h1 : (Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) * choosePolyRat k *
        (Polynomial.X - Polynomial.C (k : ℚ))).coeff (k + 1) =
        (Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) * choosePolyRat k).coeff k := by
      rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : _ < k + 1), zero_mul, sub_zero]
    rw [h1, Polynomial.coeff_C_mul, choosePolyRat_coeff_self k, Nat.factorial_succ, Nat.cast_mul,
      mul_inv]

private lemma choosePoly_coeff_self (k : ℕ) :
    (QuotientGroup.choosePoly k).coeff k = ((k.factorial : ℝ)⁻¹) := by
  rw [← choosePolyRat_map k, Polynomial.coeff_map, choosePolyRat_coeff_self]
  simp

private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

/-- Top binomial coefficient formula: `binomCoeff P (deg P) = (deg P)! * P.leadingCoeff`. -/
theorem binomCoeff_natDegree_eq (P : Polynomial ℝ) :
    binomCoeff P P.natDegree = (P.natDegree.factorial : ℝ) * P.leadingCoeff := by
  have hcoeff := congrArg (fun q : Polynomial ℝ ↦ q.coeff P.natDegree)
    (poly_eq_sum_binomCoeff P P.natDegree le_rfl)
  rw [coeff_finset_sum] at hcoeff
  have hsum : ∑ j ∈ Finset.range (P.natDegree + 1),
      (Polynomial.C (binomCoeff P j) * QuotientGroup.choosePoly j).coeff P.natDegree =
      binomCoeff P P.natDegree * ((P.natDegree.factorial : ℝ)⁻¹) := by
    rw [Finset.sum_eq_single P.natDegree]
    · rw [Polynomial.coeff_C_mul, choosePoly_coeff_self]
    · intro j hj hne
      have hlt : j < P.natDegree := by have := Finset.mem_range.mp hj; omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (QuotientGroup.natDegree_choosePoly_le j) hlt), mul_zero]
    · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hn
  rw [hsum] at hcoeff
  have hfac_ne : (P.natDegree.factorial : ℝ) ≠ 0 := by positivity
  change P.leadingCoeff = binomCoeff P P.natDegree * (P.natDegree.factorial : ℝ)⁻¹ at hcoeff
  calc binomCoeff P P.natDegree
    _ = (P.natDegree.factorial : ℝ) *
          (binomCoeff P P.natDegree * (P.natDegree.factorial : ℝ)⁻¹) := by
        field_simp [hfac_ne]
    _ = (P.natDegree.factorial : ℝ) * P.leadingCoeff := by rw [← hcoeff]

private lemma realFwdDiff_ratCast (i : ℕ) (f : ℤ → ℚ) (n : ℤ) :
    ∃ r : ℚ, QuotientGroup.realFwdDiff i (fun m ↦ (f m : ℝ)) n = (r : ℝ) := by
  induction i generalizing n with
  | zero => exact ⟨f n, rfl⟩
  | succ i ih =>
    obtain ⟨r₁, hr₁⟩ := ih (n + 1)
    obtain ⟨r₂, hr₂⟩ := ih n
    exact ⟨r₁ - r₂, by rw [QuotientGroup.realFwdDiff_succ, hr₁, hr₂, Rat.cast_sub]⟩

/-- Every binomial-basis coefficient of a rational polynomial is rational. -/
theorem binomCoeff_ratPoly {Q : Polynomial ℚ} (i : ℕ) :
    ∃ r : ℚ, binomCoeff (Q.map (algebraMap ℚ ℝ)) i = (r : ℝ) := by
  rw [binomCoeff_def]
  have hfun : (fun m : ℤ ↦ (Q.map (algebraMap ℚ ℝ)).eval (m : ℝ)) =
      fun m : ℤ ↦ ((Q.eval (m : ℚ) : ℚ) : ℝ) := by
    funext m
    rw [show (m : ℝ) = algebraMap ℚ ℝ (m : ℚ) by simp, Polynomial.eval_map_algebraMap]
    simp [Polynomial.aeval_def]
  rw [hfun]
  exact realFwdDiff_ratCast i (fun m ↦ Q.eval (m : ℚ)) 0

/-- Binomial-basis coefficients of a rational polynomial vanish strictly above its degree. -/
theorem binomCoeff_ratPoly_eq_zero_of_gt {Q : Polynomial ℚ} {i : ℕ} (hi : Q.natDegree < i) :
    binomCoeff (Q.map (algebraMap ℚ ℝ)) i = 0 :=
  binomCoeff_eq_zero_of_gt_natDegree (lt_of_le_of_lt Polynomial.natDegree_map_le hi)

/-- Bridge from polynomial evaluation on `ℝ/ℤ` to `AddCircle.binomPoly`. -/
theorem binomPoly_eval_addCircle (P : Polynomial ℝ) (D : ℕ) (hD : P.natDegree ≤ D) (n : ℤ) :
    ((P.eval (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
      AddCircle.binomPoly D (fun j ↦ (binomCoeff P j : AddCircle (1 : ℝ))) n := by
  rw [eval_eq_sum_binomCoeff P D hD n, AddCircle.binomPoly_def]
  change QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
      (∑ j ∈ Finset.range (D + 1), ((Ring.choose n j : ℤ) : ℝ) * binomCoeff P j) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (QuotientAddGroup.mk (((Ring.choose n j : ℤ) : ℝ) * binomCoeff P j) : AddCircle (1 : ℝ)) =
    Ring.choose n j • (QuotientAddGroup.mk (binomCoeff P j) : AddCircle (1 : ℝ))
  rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]

private lemma iterFwdDiff_mk_eq_realFwdDiff (j : ℕ) (f : ℤ → ℝ) (n : ℤ) :
    AddCircle.iterFwdDiff j (fun m : ℤ ↦ (f m : AddCircle (1 : ℝ))) n =
      (QuotientGroup.realFwdDiff j f n : AddCircle (1 : ℝ)) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [AddCircle.iterFwdDiff_succ, ih, ih, QuotientGroup.realFwdDiff_succ,
      ← QuotientAddGroup.mk_sub]

/-- Smoothness norm characterization for a real polynomial viewed on `ℝ/ℤ`. -/
theorem smoothnessNorm_poly_le_iff {s N : ℕ} {P : Polynomial ℝ} {M : ℝ} (hM : 0 ≤ M) :
    AddCircle.smoothnessNorm s N (fun n : ℤ ↦ ((P.eval (n : ℝ) : ℝ) : AddCircle (1 : ℝ))) ≤ M ↔
      ∀ j ∈ Finset.Icc 1 s, (N : ℝ) ^ j * ‖(binomCoeff P j : AddCircle (1 : ℝ))‖ ≤ M := by
  rw [AddCircle.smoothnessNorm_le_iff hM]
  refine forall₂_congr fun j _ ↦ ?_
  rw [iterFwdDiff_mk_eq_realFwdDiff, binomCoeff_def]

/-! ### Section 2: Upper-Triangular Rational Basis Change and Irrationality Exponents -/

private lemma sum_range_succ_split {M : Type*} [AddCommMonoid M] {i n : ℕ} (hi : i ≤ n)
    (f : ℕ → M) :
    ∑ j ∈ Finset.range (n + 1), f j =
      ∑ j ∈ Finset.range i, f j + (f i + ∑ j ∈ Finset.Ioc i n, f j) := by
  have hsplit : Finset.range (n + 1) = Finset.range i ∪ insert i (Finset.Ioc i n) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.range i) (insert i (Finset.Ioc i n)) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc] at hj1 hj2; omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp)]

/-- Upper-triangular rational change of basis from binomial to monomial coefficients. -/
theorem exists_coeff_eq_div_factorial_add_rat_sum (P : Polynomial ℝ) (i : ℕ) :
    ∃ c : ℕ → ℚ,
      P.coeff i = binomCoeff P i / (i.factorial : ℝ) +
        ∑ j ∈ Finset.Ioc i P.natDegree, (c j : ℝ) * binomCoeff P j := by
  refine ⟨fun j ↦ (choosePolyRat j).coeff i, ?_⟩
  by_cases hi : i ≤ P.natDegree
  · have hpoly := congrArg (fun q : Polynomial ℝ ↦ q.coeff i)
      (poly_eq_sum_binomCoeff P P.natDegree le_rfl)
    rw [coeff_finset_sum, sum_range_succ_split hi] at hpoly
    rw [hpoly]
    have hlow : ∑ j ∈ Finset.range i,
        (Polynomial.C (binomCoeff P j) * QuotientGroup.choosePoly j).coeff i = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (QuotientGroup.natDegree_choosePoly_le j) (Finset.mem_range.mp hj)),
          mul_zero]
    rw [hlow, zero_add, Polynomial.coeff_C_mul, choosePoly_coeff_self, div_eq_mul_inv]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Polynomial.coeff_C_mul, ← choosePolyRat_map j, Polynomial.coeff_map, eq_ratCast, mul_comm]
  · have hgt : P.natDegree < i := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, binomCoeff_eq_zero_of_gt_natDegree hgt,
      zero_div, Finset.Ioc_eq_empty (by omega), Finset.sum_empty, add_zero]

/-- Upper-triangular rational change of basis from monomial to binomial coefficients. -/
theorem exists_binomCoeff_eq_factorial_mul_coeff_add_rat_sum (P : Polynomial ℝ) (i : ℕ) :
    ∃ d : ℕ → ℚ,
      binomCoeff P i = (i.factorial : ℝ) * P.coeff i +
        ∑ j ∈ Finset.Ioc i P.natDegree, (d j : ℝ) * P.coeff j := by
  have hrat (j : ℕ) : ∃ r : ℚ, binomCoeff (Polynomial.X ^ j : Polynomial ℝ) i = (r : ℝ) := by
    rw [show (Polynomial.X ^ j : Polynomial ℝ) = (Polynomial.X ^ j : Polynomial ℚ).map
      (algebraMap ℚ ℝ) by simp]
    exact binomCoeff_ratPoly i
  choose d hd using hrat
  refine ⟨d, ?_⟩
  by_cases hi : i ≤ P.natDegree
  · conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [binomCoeff_sum, sum_range_succ_split hi]
    have hlow : ∑ j ∈ Finset.range i, binomCoeff (Polynomial.C (P.coeff j) * Polynomial.X ^ j) i =
        0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [binomCoeff_C_mul, binomCoeff_eq_zero_of_gt_natDegree
          (by simpa using Finset.mem_range.mp hj), mul_zero]
    have hdiag : binomCoeff (Polynomial.X ^ i : Polynomial ℝ) i = (i.factorial : ℝ) := by
      simpa using binomCoeff_natDegree_eq (Polynomial.X ^ i : Polynomial ℝ)
    rw [hlow, zero_add, binomCoeff_C_mul, hdiag, mul_comm (P.coeff i)]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [binomCoeff_C_mul, hd j, mul_comm]
  · have hgt : P.natDegree < i := by omega
    rw [binomCoeff_eq_zero_of_gt_natDegree hgt, Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
      mul_zero, Finset.Ioc_eq_empty (by omega), Finset.sum_empty, add_zero]

private lemma exists_ratCast_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ s, ∃ r : ℚ, f x = (r : ℝ)) :
    ∃ r : ℚ, ∑ x ∈ s, f x = (r : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ra, hra⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨rs, hrs⟩ := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    exact ⟨ra + rs, by rw [Finset.sum_insert ha, hra, hrs, Rat.cast_add]⟩

/-- A real polynomial belongs to `ℚ[n]` iff all its binomial-basis coefficients are rational. -/
theorem isRatPoly_iff_forall_rat_binomCoeff (P : Polynomial ℝ) :
    IsRatPoly P ↔ ∀ j : ℕ, ∃ r : ℚ, binomCoeff P j = (r : ℝ) := by
  constructor
  · intro h j; rw [isRatPoly_iff] at h; obtain ⟨Q, rfl⟩ := h; exact binomCoeff_ratPoly j
  · intro h
    rw [isRatPoly_iff_forall_rat_coeff]
    intro i
    obtain ⟨c, hc⟩ := exists_coeff_eq_div_factorial_add_rat_sum P i
    obtain ⟨ri, hri⟩ := h i
    obtain ⟨rs, hrs⟩ := exists_ratCast_sum (Finset.Ioc i P.natDegree)
      (fun j ↦ (c j : ℝ) * binomCoeff P j) fun j _ ↦ by
        obtain ⟨rj, hrj⟩ := h j; exact ⟨c j * rj, by rw [hrj, Rat.cast_mul]⟩
    exact ⟨ri / (i.factorial : ℚ) + rs, by rw [hc, hri, hrs]; push_cast; rfl⟩

/-- A real polynomial is not in `ℚ[n]` iff it has at least one irrational binomial coefficient. -/
theorem notRatPoly_iff_exists_irrational_binomCoeff (P : Polynomial ℝ) :
    NotRatPoly P ↔ ∃ j : ℕ, Irrational (binomCoeff P j) := by
  rw [notRatPoly_iff, isRatPoly_iff_forall_rat_binomCoeff]
  push Not
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, fun ⟨r, hr⟩ ↦ hj r hr.symm⟩,
    fun ⟨j, hj⟩ ↦ ⟨j, fun r hr ↦ hj ⟨r, hr.symm⟩⟩⟩

/-- If `P.coeff i` is irrational, then `binomCoeff P j` is irrational for some `i ≤ j ≤ deg P`. -/
theorem exists_irrational_binomCoeff_ge_of_irrational_coeff {P : Polynomial ℝ} {i : ℕ}
    (hi : Irrational (P.coeff i)) :
    ∃ j : ℕ, i ≤ j ∧ j ≤ P.natDegree ∧ Irrational (binomCoeff P j) := by
  by_contra hall
  push Not at hall
  have hle : i ≤ P.natDegree := by
    by_contra hlt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i)] at hi
    exact hi ⟨0, by simp⟩
  have hrat_of_ge (j : ℕ) (h1 : i ≤ j) (h2 : j ≤ P.natDegree) :
      ∃ r : ℚ, binomCoeff P j = (r : ℝ) := by
    have hni := hall j h1 h2; rw [Irrational, not_not] at hni
    obtain ⟨r, hr⟩ := hni; exact ⟨r, hr.symm⟩
  obtain ⟨c, hc⟩ := exists_coeff_eq_div_factorial_add_rat_sum P i
  obtain ⟨ri, hri⟩ := hrat_of_ge i le_rfl hle
  obtain ⟨rs, hrs⟩ := exists_ratCast_sum (Finset.Ioc i P.natDegree)
    (fun j ↦ (c j : ℝ) * binomCoeff P j) fun j hj ↦ by
      have hmem := Finset.mem_Ioc.mp hj
      obtain ⟨rj, hrj⟩ := hrat_of_ge j hmem.1.le hmem.2
      exact ⟨c j * rj, by rw [hrj, Rat.cast_mul]⟩
  exact hi ⟨ri / (i.factorial : ℚ) + rs, by rw [hc, hri, hrs]; push_cast; rfl⟩

/-- Maximal irrational binomial coefficient strictly above `V`, inheriting the coefficient
irrationality-exponent upper bound `μ` (Section 7.2, line 787). -/
theorem exists_max_irrational_binomCoeff_gt_with_exponent {P : Polynomial ℝ} {V : ℕ} {μ : ℝ}
    (hex : ∃ k : ℕ, V < k ∧ Irrational (binomCoeff P k))
    (hμ : ∀ k : ℕ, TauCeti.irrationalityExponent (P.coeff k) ≤ ENNReal.ofReal μ) :
    ∃ k₀ : ℕ, V < k₀ ∧ k₀ ≤ P.natDegree ∧ Irrational (binomCoeff P k₀) ∧
      TauCeti.irrationalityExponent (binomCoeff P k₀) ≤ ENNReal.ofReal μ ∧
      ∀ j : ℕ, k₀ < j → ¬ Irrational (binomCoeff P j) := by
  classical
  let S : Finset ℕ := (Finset.range (P.natDegree + 1)).filter fun k ↦ Irrational (binomCoeff P k)
  obtain ⟨k, hkV, hkirr⟩ := hex
  have hk_le : k ≤ P.natDegree := by
    by_contra hgt
    rw [binomCoeff_eq_zero_of_gt_natDegree (P := P) (i := k) (by omega)] at hkirr
    exact hkirr ⟨0, by simp⟩
  have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkirr⟩
  let k₀ : ℕ := S.max' ⟨k, hk_mem⟩
  have hk₀_mem : k₀ ∈ S := Finset.max'_mem S ⟨k, hk_mem⟩
  have hk₀_le : k₀ ≤ P.natDegree :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1)
  have hk₀_irr : Irrational (binomCoeff P k₀) := (Finset.mem_filter.mp hk₀_mem).2
  have hk₀_gt : V < k₀ := lt_of_lt_of_le hkV (Finset.le_max' S k hk_mem)
  have hmax : ∀ j : ℕ, k₀ < j → ¬ Irrational (binomCoeff P j) := by
    intro j hj hjirr
    by_cases hjd : j ≤ P.natDegree
    · have hle := Finset.le_max' S j
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjirr⟩)
      omega
    · rw [binomCoeff_eq_zero_of_gt_natDegree (P := P) (i := j) (by omega)] at hjirr
      exact hjirr ⟨0, by simp⟩
  obtain ⟨c, hc⟩ := exists_coeff_eq_div_factorial_add_rat_sum P k₀
  obtain ⟨rs, hrs⟩ := exists_ratCast_sum (Finset.Ioc k₀ P.natDegree)
    (fun j ↦ (c j : ℝ) * binomCoeff P j) fun j hj ↦ by
      have hni := hmax j (Finset.mem_Ioc.mp hj).1; rw [Irrational, not_not] at hni
      obtain ⟨rj, hrj⟩ := hni; exact ⟨c j * rj, by rw [← hrj, Rat.cast_mul]⟩
  have hcoeff_eq : P.coeff k₀ =
      (((k₀.factorial : ℚ)⁻¹ : ℚ) : ℝ) * binomCoeff P k₀ + (rs : ℝ) := by
    rw [hc, hrs, div_eq_inv_mul]; push_cast; rfl
  have hexp_eq : TauCeti.irrationalityExponent (binomCoeff P k₀) =
      TauCeti.irrationalityExponent (P.coeff k₀) := by
    have hq_ne : ((k₀.factorial : ℚ)⁻¹ : ℚ) ≠ 0 := inv_ne_zero (by positivity)
    rw [hcoeff_eq, TauCeti.irrationalityExponent_add_ratCast,
      TauCeti.irrationalityExponent_ratCast_mul _ _ hq_ne]
  exact ⟨k₀, hk₀_gt, hk₀_le, hk₀_irr, hexp_eq.le.trans (hμ k₀), hmax⟩

/-- Maximal irrational binomial coefficient of `P` with `P(0) = 0`, inheriting the coefficient
irrationality-exponent upper bound `μ` (Section 7.1, line 690). -/
theorem exists_max_irrational_binomCoeff_with_exponent {P : Polynomial ℝ} {μ : ℝ}
    (hP0 : P.eval 0 = 0) (hnot : NotRatPoly P)
    (hμ : ∀ k : ℕ, TauCeti.irrationalityExponent (P.coeff k) ≤ ENNReal.ofReal μ) :
    ∃ i₀ : ℕ, 1 ≤ i₀ ∧ i₀ ≤ P.natDegree ∧ Irrational (binomCoeff P i₀) ∧
      TauCeti.irrationalityExponent (binomCoeff P i₀) ≤ ENNReal.ofReal μ ∧
      ∀ j : ℕ, i₀ < j → ¬ Irrational (binomCoeff P j) := by
  obtain ⟨k, hk⟩ := (notRatPoly_iff_exists_irrational_binomCoeff P).mp hnot
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, binomCoeff_zero, hP0] at hk
    exact hk ⟨0, by simp⟩
  exact exists_max_irrational_binomCoeff_gt_with_exponent ⟨k, hk_pos, hk⟩ hμ

/-! ### Section 3: Lemma 7.1 (`squarecoeff`) and Lemma 7.3 Characterization -/

private lemma coeff_sq_add_deg {R : Polynomial ℝ} (j : ℕ) :
    (R ^ 2).coeff (R.natDegree + j) =
      ∑ a ∈ Finset.Icc j R.natDegree, R.coeff a * R.coeff (R.natDegree + j - a) := by
  rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ R.coeff a * R.coeff b)]
  have hsub : Finset.Icc j R.natDegree ⊆ Finset.range (R.natDegree + j + 1) := fun a ha ↦ by
    simp only [Finset.mem_Icc, Finset.mem_range] at ha ⊢; omega
  symm
  refine Finset.sum_subset hsub fun a ha hnot ↦ ?_
  simp only [Finset.mem_range] at ha
  simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
  rcases hnot with hlt | hgt
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < R.natDegree + j - a),
      mul_zero]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]

private lemma coeff_sq_add_deg_lt {R : Polynomial ℝ} {j : ℕ} (hj : j < R.natDegree) :
    (R ^ 2).coeff (R.natDegree + j) =
      2 * R.coeff R.natDegree * R.coeff j +
        ∑ a ∈ Finset.Ioo j R.natDegree, R.coeff a * R.coeff (R.natDegree + j - a) := by
  rw [coeff_sq_add_deg j]
  have hsplit : Finset.Icc j R.natDegree =
      insert j (insert R.natDegree (Finset.Ioo j R.natDegree)) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
    show R.natDegree + j - j = R.natDegree by omega,
    show R.natDegree + j - R.natDegree = j by omega]
  ring

private theorem exists_quadIrrat_mul_ratPoly_of_sq_coeff_rat_gt {R : Polynomial ℝ}
    (hR_not_rat : NotRatPoly R) (hR0 : R.eval 0 = 0) (hdeg : 1 ≤ R.natDegree)
    (hsq : ∀ k : ℕ, R.natDegree < k → k ≤ 2 * R.natDegree → ¬ Irrational ((R ^ 2).coeff k)) :
    ∃ (β : ℝ) (R₀ : Polynomial ℚ),
      Irrational β ∧ (∃ r : ℚ, β ^ 2 = r) ∧
      R = Polynomial.C β * R₀.map (algebraMap ℚ ℝ) := by
  classical
  have hR_ne : R ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  set V : ℕ := R.natDegree
  have hlead_ne : R.coeff V ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR_ne
  let S : Finset ℕ := (Finset.range (V + 1)).filter fun i ↦ Irrational (R.coeff i)
  obtain ⟨k, hk_irr⟩ := (notRatPoly_iff_exists_irrational_coeff R).mp hR_not_rat
  have hk_le : k ≤ V := by
    by_contra hgt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < k)] at hk_irr
    exact hk_irr ⟨0, by simp⟩
  have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk_irr⟩
  let j₀ : ℕ := S.max' ⟨k, hk_mem⟩
  have hj₀_mem : j₀ ∈ S := Finset.max'_mem S ⟨k, hk_mem⟩
  have hj₀_le : j₀ ≤ V := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj₀_mem).1)
  have hj₀_irr : Irrational (R.coeff j₀) := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_pos : 1 ≤ j₀ := by
    by_contra h0
    have hj0 : j₀ = 0 := by omega
    rw [hj0, Polynomial.coeff_zero_eq_eval_zero, hR0] at hj₀_irr
    exact hj₀_irr ⟨0, by simp⟩
  have hrat_gt (a : ℕ) (ha : j₀ < a) : ∃ q : ℚ, R.coeff a = (q : ℝ) := by
    by_cases haV : a ≤ V
    · have hni : ¬ Irrational (R.coeff a) := fun hairr ↦ by
        have hle := Finset.le_max' S a
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hairr⟩)
        omega
      rw [Irrational, not_not] at hni; obtain ⟨q, hq⟩ := hni; exact ⟨q, hq.symm⟩
    · exact ⟨0, by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < a)]; simp⟩
  by_cases hj₀_lt : j₀ < V
  · exfalso
    have hcoeff := coeff_sq_add_deg_lt hj₀_lt
    obtain ⟨qV, hqV⟩ := hrat_gt V hj₀_lt
    have hqV_ne : (qV : ℝ) ≠ 0 := by rwa [← hqV]
    obtain ⟨qs, hqs⟩ := exists_ratCast_sum (Finset.Ioo j₀ V)
      (fun a ↦ R.coeff a * R.coeff (V + j₀ - a)) fun a ha ↦ by
        have hmem := Finset.mem_Ioo.mp ha
        obtain ⟨q₁, hq₁⟩ := hrat_gt a hmem.1
        obtain ⟨q₂, hq₂⟩ := hrat_gt (V + j₀ - a) (by omega)
        exact ⟨q₁ * q₂, by rw [hq₁, hq₂, Rat.cast_mul]⟩
    refine hsq (V + j₀) (by omega) (by omega) ?_
    rintro ⟨w, hw⟩
    apply hj₀_irr
    refine ⟨(w - qs) / (2 * qV), ?_⟩
    rw [hcoeff, hqV, hqs] at hw
    push_cast
    have h2qV : 2 * (qV : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hqV_ne
    field_simp [h2qV]; linarith
  · have hj₀_eq : j₀ = V := by omega
    set β : ℝ := R.coeff V
    have hβ_irr : Irrational β := by simpa [β, ← hj₀_eq] using hj₀_irr
    have hβ_ne : β ≠ 0 := hβ_irr.ne_zero
    have hsq_2V : (R ^ 2).coeff (2 * V) = β ^ 2 := by
      have h1 := coeff_sq_add_deg (R := R) V
      rw [show V + V = 2 * V by omega, Finset.Icc_self, Finset.sum_singleton,
        show 2 * V - V = V by omega] at h1
      rw [h1, sq]
    have hβ2_rat : ∃ r : ℚ, β ^ 2 = (r : ℝ) := by
      have hni := hsq (2 * V) (by omega) le_rfl
      rw [hsq_2V, Irrational, not_not] at hni
      obtain ⟨r, hr⟩ := hni; exact ⟨r, hr.symm⟩
    obtain ⟨r, hr⟩ := hβ2_rat
    have hr_ne : r ≠ 0 := fun h0 ↦ hβ_ne (sq_eq_zero_iff.mp (by rw [hr, h0]; simp))
    have hdown : ∀ d : ℕ, d < V → ∃ q : ℚ, R.coeff (V - d) = (q : ℝ) * β := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro hdV
        by_cases hd0 : d = 0
        · subst hd0; exact ⟨1, by simp [β]⟩
        · set j : ℕ := V - d
          have hj_lt : j < V := by omega
          have hcoeff := coeff_sq_add_deg_lt hj_lt
          have hni := hsq (V + j) (by omega) (by omega)
          rw [Irrational, not_not] at hni; obtain ⟨t, ht⟩ := hni
          obtain ⟨s, hs⟩ := exists_ratCast_sum (Finset.Ioo j V)
            (fun a ↦ R.coeff a * R.coeff (V + j - a)) fun a ha ↦ by
              have hmem := Finset.mem_Ioo.mp ha
              obtain ⟨q₁, hq₁⟩ := ih (V - a) (by omega) (by omega)
              obtain ⟨q₂, hq₂⟩ := ih (a - j) (by omega) (by omega)
              rw [show V - (V - a) = a by omega] at hq₁
              rw [show V - (a - j) = V + j - a by omega] at hq₂
              refine ⟨q₁ * q₂ * r, ?_⟩
              rw [hq₁, hq₂]
              calc (q₁ : ℝ) * β * ((q₂ : ℝ) * β) = (q₁ : ℝ) * (q₂ : ℝ) * β ^ 2 := by ring
                _ = ((q₁ * q₂ * r : ℚ) : ℝ) := by rw [hr]; push_cast; ring
          refine ⟨(t - s) / (2 * r), ?_⟩
          have hrR_ne : (r : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hr_ne
          have hmul_eq : (2 * β) * R.coeff j = (2 * β) * ((((t - s) / (2 * r) : ℚ) : ℝ) * β) := by
            have heq : 2 * β * R.coeff j = (t : ℝ) - (s : ℝ) := by linarith [ht, hcoeff, hs]
            rw [heq]; push_cast
            calc (t : ℝ) - (s : ℝ) = ((t : ℝ) - (s : ℝ)) / (r : ℝ) * β ^ 2 := by
                  rw [hr]; field_simp [hrR_ne]
              _ = 2 * β * (((t : ℝ) - (s : ℝ)) / (2 * (r : ℝ)) * β) := by field_simp [hrR_ne]
          exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hβ_ne) hmul_eq
    have hall : ∀ i : ℕ, ∃ q : ℚ, R.coeff i = (q : ℝ) * β := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0; exact ⟨0, by rw [Polynomial.coeff_zero_eq_eval_zero, hR0]; simp⟩
      · by_cases hiV : i ≤ V
        · obtain ⟨q, hq⟩ := hdown (V - i) (by omega)
          exact ⟨q, by rwa [show V - (V - i) = i by omega] at hq⟩
        · exact ⟨0, by
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < i)]; simp⟩
    choose q hq using hall
    refine ⟨β, ∑ i ∈ Finset.range (V + 1), Polynomial.monomial i (q i), hβ_irr, ⟨r, hr⟩, ?_⟩
    ext i
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, coeff_finset_sum]
    simp only [Polynomial.coeff_monomial]
    by_cases hiV : i ≤ V
    · have hmem : i ∈ Finset.range (V + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun hn ↦ absurd hmem hn),
        Finsupp.single_eq_same, eq_ratCast, hq i, mul_comm]
    · rw [Finset.sum_eq_zero fun j hj ↦ by
          have := Finset.mem_range.mp hj; simp [show j ≠ i by omega],
        map_zero, mul_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < i)]

/-- **Lemma 7.1** (Irrational coefficients of high degree, `main.tex:774-786`):
if $R, R^2 \in \mathbb{R}[n] \setminus \mathbb{Q}[n]$ with $R(0) = 0$ and $\deg R \ge 1$, then
some binomial coefficient $r_k^*$ of $R^2$ with $\deg R < k \le 2 \deg R$ is irrational. -/
theorem exists_irrational_sq_binomCoeff_gt_deg {R : Polynomial ℝ}
    (hR_not_rat : NotRatPoly R) (hR2_not_rat : NotRatPoly (R ^ 2))
    (hR0 : R.eval 0 = 0) (hdeg : 1 ≤ R.natDegree) :
    ∃ k : ℕ, R.natDegree < k ∧ k ≤ 2 * R.natDegree ∧ Irrational (binomCoeff (R ^ 2) k) := by
  have hmono : ∃ i : ℕ, R.natDegree < i ∧ i ≤ 2 * R.natDegree ∧ Irrational ((R ^ 2).coeff i) := by
    by_contra hall
    push Not at hall
    obtain ⟨β, R₀, _, ⟨r, hr⟩, hR_eq⟩ :=
      exists_quadIrrat_mul_ratPoly_of_sq_coeff_rat_gt hR_not_rat hR0 hdeg hall
    rw [notRatPoly_iff, isRatPoly_iff] at hR2_not_rat
    refine hR2_not_rat ⟨Polynomial.C r * R₀ ^ 2, ?_⟩
    rw [hR_eq, mul_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, eq_ratCast, ← hr,
      ← Polynomial.C_pow]
  obtain ⟨i, hi_gt, _, hi_irr⟩ := hmono
  obtain ⟨k, hk_ge, hk_deg, hk_irr⟩ := exists_irrational_binomCoeff_ge_of_irrational_coeff hi_irr
  exact ⟨k, lt_of_lt_of_le hi_gt hk_ge, hk_deg.trans Polynomial.natDegree_pow_le, hk_irr⟩

/-- **Lemma 7.3 characterization** (`main.tex:859`): if $R \in \mathbb{R}[n] \setminus
\mathbb{Q}[n]$ and $R^2 \in \mathbb{Q}[n]$ with $R(0) = 0$ and $\deg R \ge 1$, then
$R = \beta R_0$ for an irrational real $\beta$ with $\beta^2 \in \mathbb{Q}$ and a rational
polynomial $R_0$. -/
theorem exists_quadIrrat_mul_ratPoly_of_sq_rat {R : Polynomial ℝ}
    (hR_not_rat : NotRatPoly R) (hR2_rat : IsRatPoly (R ^ 2))
    (hR0 : R.eval 0 = 0) (hdeg : 1 ≤ R.natDegree) :
    ∃ (β : ℝ) (R₀ : Polynomial ℚ),
      Irrational β ∧ (∃ r : ℚ, β ^ 2 = r) ∧
      R = Polynomial.C β * R₀.map (algebraMap ℚ ℝ) := by
  refine exists_quadIrrat_mul_ratPoly_of_sq_coeff_rat_gt hR_not_rat hR0 hdeg fun k _ _ ↦ ?_
  obtain ⟨q, hq⟩ := (isRatPoly_iff_forall_rat_coeff (R ^ 2)).mp hR2_rat k
  rw [hq]
  exact fun hirr ↦ hirr ⟨q, rfl⟩

/-! ### Section 4: Product Binomial-Coefficient Bounds and Downward Induction -/

private lemma natDegree_choosePoly (k : ℕ) : (QuotientGroup.choosePoly k).natDegree = k :=
  le_antisymm (QuotientGroup.natDegree_choosePoly_le k)
    (Polynomial.le_natDegree_of_ne_zero (by
      rw [choosePoly_coeff_self]; exact inv_ne_zero (by positivity)))

private lemma choosePoly_ne_zero (k : ℕ) : QuotientGroup.choosePoly k ≠ 0 := fun h0 ↦ by
  have h := choosePoly_coeff_self k
  rw [h0, Polynomial.coeff_zero] at h
  exact (inv_ne_zero (by positivity : (k.factorial : ℝ) ≠ 0)) h.symm

private lemma binomCoeff_choosePoly_mul_top (a b : ℕ) :
    binomCoeff (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b) (a + b) =
      ((Nat.choose (a + b) a : ℕ) : ℝ) := by
  have hdeg : (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b).natDegree = a + b := by
    rw [Polynomial.natDegree_mul (choosePoly_ne_zero a) (choosePoly_ne_zero b),
      natDegree_choosePoly, natDegree_choosePoly]
  have hlead : (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b).leadingCoeff =
      (a.factorial : ℝ)⁻¹ * (b.factorial : ℝ)⁻¹ := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff, Polynomial.leadingCoeff,
      natDegree_choosePoly, natDegree_choosePoly, choosePoly_coeff_self, choosePoly_coeff_self]
  have htop := binomCoeff_natDegree_eq (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b)
  rw [hdeg, hlead] at htop
  rw [htop]
  have hnat : Nat.choose (a + b) a * a.factorial * b.factorial = (a + b).factorial := by
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  have hreal : ((Nat.choose (a + b) a : ℕ) : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ) =
      ((a + b).factorial : ℝ) := by exact_mod_cast hnat
  have ha_ne : (a.factorial : ℝ) ≠ 0 := by positivity
  have hb_ne : (b.factorial : ℝ) ≠ 0 := by positivity
  rw [← hreal]; field_simp [ha_ne, hb_ne]

private lemma binomCoeff_choosePoly_mul_eq_zero_of_gt {a b m : ℕ} (hm : a + b < m) :
    binomCoeff (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b) m = 0 :=
  binomCoeff_eq_zero_of_gt_natDegree (lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans
    (add_le_add (QuotientGroup.natDegree_choosePoly_le a)
      (QuotientGroup.natDegree_choosePoly_le b))) hm)

private lemma poly_eq_sum_Icc_binomCoeff {P : Polynomial ℝ} {D : ℕ}
    (hP0 : P.eval 0 = 0) (hD : P.natDegree ≤ D) :
    P = ∑ j ∈ Finset.Icc 1 D, Polynomial.C (binomCoeff P j) * QuotientGroup.choosePoly j := by
  conv_lhs => rw [poly_eq_sum_binomCoeff P D hD]
  have hsplit : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), binomCoeff_zero, hP0, map_zero, zero_mul, zero_add]

/-- Bilinear expansion of `binomCoeff (T * R) m` when `T(0) = R(0) = 0`. -/
theorem binomCoeff_mul_eq {T R : Polynomial ℝ} {U V : ℕ}
    (hT0 : T.eval 0 = 0) (hR0 : R.eval 0 = 0)
    (hTU : T.natDegree ≤ U) (hRV : R.natDegree ≤ V) (m : ℕ) :
    binomCoeff (T * R) m =
      ∑ a ∈ Finset.Icc 1 U, ∑ b ∈ Finset.Icc 1 V,
        binomCoeff T a * binomCoeff R b *
          binomCoeff (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b) m := by
  conv_lhs =>
    rw [poly_eq_sum_Icc_binomCoeff hT0 hTU, poly_eq_sum_Icc_binomCoeff hR0 hRV, Finset.sum_mul]
  rw [binomCoeff_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, binomCoeff_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [show Polynomial.C (binomCoeff T a) * QuotientGroup.choosePoly a *
        (Polynomial.C (binomCoeff R b) * QuotientGroup.choosePoly b) =
      Polynomial.C (binomCoeff T a * binomCoeff R b) *
        (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b) by rw [Polynomial.C_mul]; ring,
    binomCoeff_C_mul]

private lemma abs_sum_binomCoeff_mul_le (S : Finset ℕ) (V m : ℕ) (T R : Polynomial ℝ) (B : ℝ)
    (hB : ∀ a ∈ S, |binomCoeff T a| ≤ B) :
    |∑ a ∈ S, ∑ b ∈ Finset.Icc 1 V,
        binomCoeff T a * binomCoeff R b *
          binomCoeff (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b) m| ≤
      (∑ a ∈ S, ∑ b ∈ Finset.Icc 1 V,
        |binomCoeff R b| *
          |binomCoeff (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b) m|) * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [abs_mul, abs_mul, mul_assoc, mul_comm _ B]
  exact mul_le_mul_of_nonneg_right (hB a ha) (by positivity)

/-- Uniform upper bound on `|binomCoeff (T * R) m|` in terms of a bound `B` on `|binomCoeff T i|`
for `1 ≤ i ≤ U` (Section 7.2, line 788). -/
theorem binomCoeff_mul_le (U V : ℕ) (R : Polynomial ℝ)
    (hR0 : R.eval 0 = 0) (hRV : R.natDegree ≤ V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : Polynomial ℝ) (B : ℝ),
      0 ≤ B → T.eval 0 = 0 → T.natDegree ≤ U →
      (∀ i ∈ Finset.Icc 1 U, |binomCoeff T i| ≤ B) →
      ∀ m : ℕ, |binomCoeff (T * R) m| ≤ C * B := by
  let M : ℝ := ∑ m ∈ Finset.range (U + V + 1), ∑ a ∈ Finset.Icc 1 U, ∑ b ∈ Finset.Icc 1 V,
    |binomCoeff R b| * |binomCoeff (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b) m|
  have hM_nn : 0 ≤ M :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      positivity
  refine ⟨1 + M, by linarith, fun T B hB hT0 hTU hTB m ↦ ?_⟩
  by_cases hm : m ≤ U + V
  · rw [binomCoeff_mul_eq hT0 hR0 hTU hRV m]
    have hleM : (∑ a ∈ Finset.Icc 1 U, ∑ b ∈ Finset.Icc 1 V,
        |binomCoeff R b| *
          |binomCoeff (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b) m|) ≤ M :=
      Finset.single_le_sum (f := fun k ↦ ∑ a ∈ Finset.Icc 1 U, ∑ b ∈ Finset.Icc 1 V,
        |binomCoeff R b| * |binomCoeff (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b) k|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
        (Finset.mem_range.mpr (by omega))
    exact (abs_sum_binomCoeff_mul_le (Finset.Icc 1 U) V m T R B hTB).trans
      (mul_le_mul_of_nonneg_right (hleM.trans (by linarith)) hB)
  · have hdeg : (T * R).natDegree < m :=
      lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (add_le_add hTU hRV)) (by omega)
    rw [binomCoeff_eq_zero_of_gt_natDegree hdeg, abs_zero]
    positivity

/-- Upper-triangular top-slice identity for `binomCoeff (T * R) (i + V)`. -/
theorem binomCoeff_mul_top_formula {T R : Polynomial ℝ} {U V i : ℕ}
    (hT0 : T.eval 0 = 0) (hR0 : R.eval 0 = 0)
    (hTU : T.natDegree ≤ U) (hRV : R.natDegree ≤ V)
    (hV : 1 ≤ V) (hi : i ∈ Finset.Icc 1 U) :
    binomCoeff (T * R) (i + V) =
      ((Nat.choose (i + V) i : ℕ) : ℝ) * binomCoeff T i * binomCoeff R V +
      ∑ a ∈ Finset.Ioc i U, ∑ b ∈ Finset.Icc 1 V,
        binomCoeff T a * binomCoeff R b *
          binomCoeff (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b) (i + V) := by
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hiU : i ≤ U := (Finset.mem_Icc.mp hi).2
  rw [binomCoeff_mul_eq hT0 hR0 hTU hRV (i + V)]
  have hsplit : Finset.Icc 1 U = Finset.Ico 1 i ∪ insert i (Finset.Ioc i U) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert,
      Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Ico 1 i) (insert i (Finset.Ioc i U)) :=
    Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioc] at ha1 ha2; omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
  have hlow : ∑ a ∈ Finset.Ico 1 i, ∑ b ∈ Finset.Icc 1 V,
      binomCoeff T a * binomCoeff R b *
        binomCoeff (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b) (i + V) = 0 :=
    Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by
      have ha' := (Finset.mem_Ico.mp ha).2; have hb' := (Finset.mem_Icc.mp hb).2
      rw [binomCoeff_choosePoly_mul_eq_zero_of_gt (by omega), mul_zero]
  have hdiag : ∑ b ∈ Finset.Icc 1 V,
      binomCoeff T i * binomCoeff R b *
        binomCoeff (QuotientGroup.choosePoly i * QuotientGroup.choosePoly b) (i + V) =
      ((Nat.choose (i + V) i : ℕ) : ℝ) * binomCoeff T i * binomCoeff R V := by
    rw [Finset.sum_eq_single V]
    · rw [binomCoeff_choosePoly_mul_top i V]; ring
    · intro b hb hne
      have hb' := (Finset.mem_Icc.mp hb).2
      rw [binomCoeff_choosePoly_mul_eq_zero_of_gt (by omega), mul_zero]
    · intro hn; exact absurd (Finset.mem_Icc.mpr ⟨hV, le_rfl⟩) hn
  rw [hlow, zero_add, hdiag]

/-- Downward induction on binomial coefficients of a product `T * R` (Section 7.2, line 788):
bounds `|binomCoeff (T * R) m| ≤ K / X^m` for `V + 1 ≤ m ≤ U + V` imply
`|binomCoeff T i| ≤ C * K / X^(V + i)` for all `1 ≤ i ≤ U`, with `C` depending only on
`U`, `V`, and `R`. -/
theorem exists_binomCoeff_bound_of_mul_bound {U V : ℕ} (hV : 1 ≤ V)
    {R : Polynomial ℝ} (hR0 : R.eval 0 = 0) (hRV : R.natDegree = V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : Polynomial ℝ) (K X : ℝ),
      0 ≤ K → 1 ≤ X → T.eval 0 = 0 → T.natDegree ≤ U →
      (∀ m ∈ Finset.Icc (V + 1) (U + V), |binomCoeff (T * R) m| ≤ K / X ^ m) →
      ∀ i ∈ Finset.Icc 1 U, |binomCoeff T i| ≤ C * K / X ^ (V + i) := by
  have hR_ne : R ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hRV; omega
  have hrV_ne : binomCoeff R V ≠ 0 := by
    rw [← hRV, binomCoeff_natDegree_eq]
    exact mul_ne_zero (by positivity) (Polynomial.leadingCoeff_ne_zero.mpr hR_ne)
  set rV : ℝ := |binomCoeff R V|
  have hrV_pos : 0 < rV := abs_pos.mpr hrV_ne
  let M : ℝ := ∑ m ∈ Finset.Icc (V + 1) (U + V), ∑ a ∈ Finset.Icc 1 U, ∑ b ∈ Finset.Icc 1 V,
    |binomCoeff R b| * |binomCoeff (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b) m|
  let Cstep : ℕ → ℝ := Nat.rec (1 / rV) fun _ c ↦ max c ((1 + M * c) / rV)
  have hCstep_pos : ∀ d : ℕ, 0 < Cstep d := fun d ↦ by
    induction d with
    | zero => exact div_pos one_pos hrV_pos
    | succ d ih => exact lt_of_lt_of_le ih (le_max_left _ _)
  have hdiag_lb (T : Polynomial ℝ) (i : ℕ) :
      rV * |binomCoeff T i| ≤
        |((Nat.choose (i + V) i : ℕ) : ℝ) * binomCoeff T i * binomCoeff R V| := by
    have hchoose_ge : (1 : ℝ) ≤ ((Nat.choose (i + V) i : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right i V)
    have hcn : |((Nat.choose (i + V) i : ℕ) : ℝ)| = ((Nat.choose (i + V) i : ℕ) : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [abs_mul, abs_mul, hcn]
    calc rV * |binomCoeff T i| = 1 * |binomCoeff T i| * rV := by ring
      _ ≤ ((Nat.choose (i + V) i : ℕ) : ℝ) * |binomCoeff T i| * rV := by gcongr
  have hind : ∀ d : ℕ, ∀ (T : Polynomial ℝ) (K X : ℝ),
      0 ≤ K → 1 ≤ X → T.eval 0 = 0 → T.natDegree ≤ U →
      (∀ m ∈ Finset.Icc (V + 1) (U + V), |binomCoeff (T * R) m| ≤ K / X ^ m) →
      ∀ i ∈ Finset.Icc 1 U, U - i ≤ d → |binomCoeff T i| ≤ Cstep d * K / X ^ (V + i) := by
    intro d
    induction d with
    | zero =>
      intro T K X hK hX hT0 hTU hmul i hi hdiff
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hiU : i ≤ U := (Finset.mem_Icc.mp hi).2
      have hXpos : 0 < X ^ (V + i) := pow_pos (by linarith) _
      have htop := binomCoeff_mul_top_formula hT0 hR0 hTU hRV.le hV hi
      rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, add_zero] at htop
      have hmain : |binomCoeff (T * R) (i + V)| ≤ K / X ^ (V + i) := by
        rw [show V + i = i + V by omega]
        exact hmul (i + V) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hprod : rV * |binomCoeff T i| ≤ K / X ^ (V + i) :=
        (hdiag_lb T i).trans (by rw [← htop]; exact hmain)
      have hdiv : |binomCoeff T i| ≤ (K / X ^ (V + i)) / rV :=
        (le_div_iff₀ hrV_pos).mpr (by linarith)
      exact hdiv.trans_eq (by
        change (K / X ^ (V + i)) / rV = (1 / rV) * K / X ^ (V + i)
        field_simp [hrV_pos.ne', hXpos.ne'])
    | succ d ih =>
      intro T K X hK hX hT0 hTU hmul i hi hdiff
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hiU : i ≤ U := (Finset.mem_Icc.mp hi).2
      have hXpos : 0 < X ^ (V + i) := pow_pos (by linarith) _
      by_cases hle : U - i ≤ d
      · exact (ih T K X hK hX hT0 hTU hmul i hi hle).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hK) hXpos.le)
      · have htop := binomCoeff_mul_top_formula hT0 hR0 hTU hRV.le hV hi
        have hsub_le_M : ∑ a ∈ Finset.Ioc i U, ∑ b ∈ Finset.Icc 1 V,
            |binomCoeff R b| *
              |binomCoeff (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b) (i + V)| ≤ M :=
          (Finset.sum_le_sum_of_subset_of_nonneg
            (fun a ha ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp ha).1; omega,
              (Finset.mem_Ioc.mp ha).2⟩)
            (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)).trans
          (Finset.single_le_sum
            (f := fun m ↦ ∑ a ∈ Finset.Icc 1 U, ∑ b ∈ Finset.Icc 1 V,
              |binomCoeff R b| *
                |binomCoeff (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b) m|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : i + V ∈ Finset.Icc (V + 1) (U + V)))
        have htail_bd : |∑ a ∈ Finset.Ioc i U, ∑ b ∈ Finset.Icc 1 V,
            binomCoeff T a * binomCoeff R b *
              binomCoeff (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b) (i + V)| ≤
            M * (Cstep d * K / X ^ (V + i)) := by
          have ha_bd (a : ℕ) (ha : a ∈ Finset.Ioc i U) :
              |binomCoeff T a| ≤ Cstep d * K / X ^ (V + i) := by
            have ha_mem := Finset.mem_Ioc.mp ha
            have ha_ih := ih T K X hK hX hT0 hTU hmul a
              (Finset.mem_Icc.mpr ⟨by omega, ha_mem.2⟩) (by omega)
            exact ha_ih.trans (div_le_div_of_nonneg_left (mul_nonneg (hCstep_pos d).le hK)
              hXpos (pow_le_pow_right₀ hX (by omega)))
          exact (abs_sum_binomCoeff_mul_le (Finset.Ioc i U) V (i + V) T R
            (Cstep d * K / X ^ (V + i)) ha_bd).trans
            (mul_le_mul_of_nonneg_right hsub_le_M
              (div_nonneg (mul_nonneg (hCstep_pos d).le hK) hXpos.le))
        have hmain_bd : |binomCoeff (T * R) (i + V)| ≤ K / X ^ (V + i) := by
          rw [show V + i = i + V by omega]
          exact hmul (i + V) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hprod : rV * |binomCoeff T i| ≤ (1 + M * Cstep d) * (K / X ^ (V + i)) := by
          have hrew : ((Nat.choose (i + V) i : ℕ) : ℝ) * binomCoeff T i * binomCoeff R V =
              binomCoeff (T * R) (i + V) -
                ∑ a ∈ Finset.Ioc i U, ∑ b ∈ Finset.Icc 1 V,
                  binomCoeff T a * binomCoeff R b *
                    binomCoeff (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b)
                      (i + V) := by linarith
          have htri : |binomCoeff (T * R) (i + V) -
              ∑ a ∈ Finset.Ioc i U, ∑ b ∈ Finset.Icc 1 V,
                binomCoeff T a * binomCoeff R b *
                  binomCoeff (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b) (i + V)| ≤
              |binomCoeff (T * R) (i + V)| +
                |∑ a ∈ Finset.Ioc i U, ∑ b ∈ Finset.Icc 1 V,
                  binomCoeff T a * binomCoeff R b *
                    binomCoeff (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b)
                      (i + V)| := by
            simpa [Real.norm_eq_abs] using norm_sub_le (binomCoeff (T * R) (i + V))
              (∑ a ∈ Finset.Ioc i U, ∑ b ∈ Finset.Icc 1 V, binomCoeff T a * binomCoeff R b *
                binomCoeff (QuotientGroup.choosePoly a * QuotientGroup.choosePoly b) (i + V))
          have h2 := ((hdiag_lb T i).trans_eq (congrArg abs hrew)).trans htri
          have h3 : K / X ^ (V + i) + M * (Cstep d * K / X ^ (V + i)) =
              (1 + M * Cstep d) * (K / X ^ (V + i)) := by ring
          linarith
        have hdiv1 : |binomCoeff T i| ≤ ((1 + M * Cstep d) * (K / X ^ (V + i))) / rV :=
          (le_div_iff₀ hrV_pos).mpr (by linarith)
        have hdiv : |binomCoeff T i| ≤ ((1 + M * Cstep d) / rV) * K / X ^ (V + i) :=
          hdiv1.trans_eq (by field_simp [hrV_pos.ne', hXpos.ne'])
        exact hdiv.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hK) hXpos.le)
  exact ⟨Cstep U, hCstep_pos U, fun T K X hK hX hT0 hTU hmul i hi ↦
    hind U T K X hK hX hT0 hTU hmul i hi (Nat.sub_le U i)⟩

end Papers.arxiv_2608_30078
