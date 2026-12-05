module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Violetta E. Piperigou and Malvina G. Vamvakari,
"A Class of Multiparameter Signless Stirling Numbers of the First Kind and their q-Analogues",
arXiv:2606.13163 (EPTCS 445, 2026, pp. 158-163, doi:10.4204/EPTCS.445.19),
https://arxiv.org/abs/2606.13163.
Original paper copyright (c) 2026 V. E. Piperigou & M.G. Vamvakari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements, definitions, and proofs translated and formalized in
Lean 4; no endorsement by or affiliation with the original authors is implied.
See Papers/arxiv-2606.13163/README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Combinatorics.Enumerative.Stirling
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Real $q$-Numbers, $q$-Falling Factorials, and Univariate Noncentral Stirling Numbers

This module establishes the real-parameter $q$-arithmetic and classical univariate Stirling
foundations underlying the multiparameter signless Stirling numbers of the first kind and their
$q$-analogues studied in Piperigou--Vamvakari (`arXiv:2606.13163`).

## Main declarations

- `QAnalogue.qReal`: real-parameter $q$-number $[x]_q = (1 - q^x)/(1 - q)$ for $q \ne 1$ and
  $[x]_1 = x$, extending `QAnalogue.qInt` and `QAnalogue.signedQInt`, together with positivity,
  inversion, recurrence, and $q \to 1$ limit identities.
- `QAnalogue.qDescFactorial`: real $q$-falling factorial $[x]_{m, q} = \prod_{i=0}^{m-1} [x - i]_q$,
  specializing to `descPochhammer` at $q = 1$ and converging to it as $q \to 1$.
- `Combinatorics.prod_X_add_C_eq_sum`, `Combinatorics.coeff_prod_X_add_C`: general Vieta expansion
  of $\prod_{m=0}^{n-1} (X + f(m))$ over any commutative semiring in terms of elementary symmetric
  sums over `Finset.powersetCard`.
- `Combinatorics.stirlingFirst_eq_sum_powersetCard_Ico`,
  `Combinatorics.eval_descPochhammer_add_nat_sub_one`,
  `Combinatorics.eval_ascPochhammer_eq_prod_range`: combinatorial sum representation of
  `Nat.stirlingFirst` and rising/falling Pochhammer evaluation bridges.
- `Combinatorics.noncentralStirlingFirst`: classical univariate signless noncentral Stirling numbers
  of the first kind over any commutative semiring, with polynomial expansion, elementary symmetric
  sum representation, and specialization to `Nat.stirlingFirst`.
- `QAnalogue.noncentralQStirlingFirst`: classical univariate signless noncentral $q$-Stirling
  numbers of the first kind, with polynomial expansion, elementary symmetric sum formula, row-sum
  evaluation to `QAnalogue.qDescFactorial`, and $q \to 1$ limit to
  `Combinatorics.noncentralStirlingFirst`.

## Source correspondence

Source paper: V. E. Piperigou and M. G. Vamvakari, *A Class of Multiparameter Signless Stirling
Numbers of the First Kind and their $q$-Analogues* (`arXiv:2606.13163`, EPTCS 445, 2026):

- Section 2.1, univariate specialization and Pochhammer denominators:
  `Combinatorics.stirlingFirst_eq_sum_powersetCard_Ico`,
  `Combinatorics.eval_descPochhammer_add_nat_sub_one`,
  `Combinatorics.eval_ascPochhammer_eq_prod_range`.
- Section 2.2, classical univariate signless noncentral Stirling numbers of the first kind
  $|s(n, x_1; r_1)|$: `Combinatorics.noncentralStirlingFirst`,
  `Combinatorics.noncentralStirlingFirst_eq_sum_powersetCard`,
  `Combinatorics.prod_X_add_C_eq_sum_noncentralStirlingFirst`,
  `Combinatorics.sum_noncentralStirlingFirst_mul_pow`.
- Section 2.3 (Eqs. (1) and (3)), real $q$-numbers, $q$-falling factorials,
  $q^{-1}$-inversion identities, and univariate signless noncentral $q$-Stirling numbers
  $|s_q(n, x_1; r_1)|$: `QAnalogue.qReal`, `QAnalogue.qDescFactorial`,
  `QAnalogue.one_sub_one_div_qReal_add_one`, `QAnalogue.qReal_inv_left`,
  `QAnalogue.inv_rpow_sub_one_eq`, `QAnalogue.one_sub_rpow_eq_rpow_mul_qReal_inv`,
  `QAnalogue.noncentralQStirlingFirst`,
  `QAnalogue.noncentralQStirlingFirst_eq_pow_mul_sum_powersetCard`,
  `QAnalogue.sum_noncentralQStirlingFirst`, `QAnalogue.tendsto_noncentralQStirlingFirst_one`.
-/

@[expose] public section

namespace Papers.arxiv_2606_13163

/-! ### Real $q$-numbers and $q$-falling factorials -/

namespace QAnalogue

/-- Real-parameter $q$-number $[x]_q$, defined as $(1 - q^x)/(1 - q)$ for $q \ne 1$ and $x$ for
$q = 1$. -/
noncomputable def qReal (q x : ℝ) : ℝ :=
  if q = 1 then x else (1 - q ^ x) / (1 - q)

/-- Explicit unfolding of `QAnalogue.qReal`. -/
lemma qReal_def (q x : ℝ) :
    qReal q x = if q = 1 then x else (1 - q ^ x) / (1 - q) :=
  rfl

/-- Specialization $[x]_1 = x$ at $q = 1$. -/
@[simp, grind =]
lemma qReal_one_left (x : ℝ) : qReal 1 x = x := by
  simp [qReal_def]

/-- Formula $[x]_q = (1 - q^x) / (1 - q)$ when $q \ne 1$. -/
lemma qReal_of_ne_one {q : ℝ} (hq : q ≠ 1) (x : ℝ) :
    qReal q x = (1 - q ^ x) / (1 - q) := by
  simp [qReal_def, hq]

/-- Base value $[0]_q = 0$. -/
@[simp, grind =]
lemma qReal_zero (q : ℝ) : qReal q 0 = 0 := by
  by_cases hq : q = 1 <;> simp [qReal_def, hq]

/-- Evaluation $[1]_q = 1$. -/
@[simp, grind =]
lemma qReal_one_right (q : ℝ) : qReal q 1 = 1 := by
  by_cases hq : q = 1
  · simp [hq]
  · rw [qReal_of_ne_one hq, Real.rpow_one, div_self (sub_ne_zero.mpr (Ne.symm hq))]

/-- For $q > 0$ and any $m \in \mathbb{Z}$, `QAnalogue.qReal` agrees with `QAnalogue.signedQInt`. -/
lemma qReal_intCast_eq_signedQInt {q : ℝ} (hq : 0 < q) (m : ℤ) :
    qReal q (m : ℝ) = _root_.QAnalogue.signedQInt (Units.mk0 q hq.ne') m := by
  by_cases hq1 : q = 1
  · subst hq1
    have hu : Units.mk0 (1 : ℝ) hq.ne' = 1 := Units.ext rfl
    rw [qReal_one_left, hu, _root_.QAnalogue.signedQInt_one_left]
  · rw [qReal_of_ne_one hq1]
    have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    rw [div_eq_iff h1q, mul_comm]
    have htele := _root_.QAnalogue.one_sub_mul_signedQInt (Units.mk0 q hq.ne') m
    simp only [Units.val_mk0, Units.val_zpow_eq_zpow_val] at htele
    rw [htele, Real.rpow_intCast]

/-- For $q > 0$ and any $n \in \mathbb{N}$, `QAnalogue.qReal` agrees with `QAnalogue.qInt`. -/
lemma qReal_natCast_eq_qInt {q : ℝ} (hq : 0 < q) (n : ℕ) :
    qReal q (n : ℝ) = _root_.QAnalogue.qInt q n := by
  simpa [_root_.QAnalogue.signedQInt_natCast] using qReal_intCast_eq_signedQInt hq (n : ℤ)

/-- Evaluation $[-1]_q = -q^{-1}$ for $q > 0$. -/
lemma qReal_neg_one {q : ℝ} (hq : 0 < q) : qReal q (-1) = -q⁻¹ := by
  by_cases hq1 : q = 1
  · simp [hq1]
  · rw [qReal_of_ne_one hq1, Real.rpow_neg_one]
    have hq0 : q ≠ 0 := hq.ne'
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    field_simp
    ring

/-- Evaluation $[-1]_{q^{-1}} = -q$ for $q > 0$. -/
lemma qReal_inv_neg_one {q : ℝ} (hq : 0 < q) : qReal q⁻¹ (-1) = -q := by
  simpa [inv_inv] using qReal_neg_one (inv_pos.mpr hq)

/-- Addition law $[x + y]_q = [x]_q + q^x [y]_q$ for $q > 0$ and $x, y \in \mathbb{R}$. -/
lemma qReal_add {q : ℝ} (hq : 0 < q) (x y : ℝ) :
    qReal q (x + y) = qReal q x + q ^ x * qReal q y := by
  by_cases hq1 : q = 1
  · simp [hq1]
  · rw [qReal_of_ne_one hq1, qReal_of_ne_one hq1, qReal_of_ne_one hq1, Real.rpow_add hq]
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    field_simp
    ring

/-- Unit shift identity $[x + 1]_q = 1 + q [x]_q$ for $q > 0$ and $x \in \mathbb{R}$. -/
lemma qReal_add_one {q : ℝ} (hq : 0 < q) (x : ℝ) :
    qReal q (x + 1) = 1 + q * qReal q x := by
  have h := qReal_add hq 1 x
  rw [add_comm, qReal_one_right, Real.rpow_one] at h
  exact h

/-- Shifted difference $[x + 1]_q - 1 = q [x]_q$ for $q > 0$ and $x \in \mathbb{R}$. -/
lemma qReal_add_one_sub_one {q : ℝ} (hq : 0 < q) (x : ℝ) :
    qReal q (x + 1) - 1 = q * qReal q x := by
  rw [qReal_add_one hq, add_sub_cancel_left]

/-- Nonnegativity $[x]_q \ge 0$ for $0 < q < 1$ and $x \ge 0$. -/
lemma qReal_nonneg {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    0 ≤ qReal q x := by
  rw [qReal_of_ne_one hq1.ne]
  exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_one hq0.le hq1.le hx)) (sub_pos.mpr hq1).le

/-- Strict positivity $[x]_q > 0$ for $0 < q < 1$ and $x > 0$. -/
lemma qReal_pos {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    0 < qReal q x := by
  rw [qReal_of_ne_one hq1.ne]
  exact div_pos (sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 hx)) (sub_pos.mpr hq1)

/-- Lower bound $[x]_q \ge 1$ for $0 < q < 1$ and $x \ge 1$. -/
lemma one_le_qReal {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 1 ≤ x) :
    1 ≤ qReal q x := by
  rw [qReal_of_ne_one hq1.ne, one_le_div (sub_pos.mpr hq1)]
  have hpow : q ^ x ≤ q := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hx
  linarith

/-- Complementary trial probability identity
$1 - 1/[x + 1]_q = q [x]_q / [x + 1]_q$ for $0 < q < 1$ and $x \ge 0$. -/
lemma one_sub_one_div_qReal_add_one {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    1 - 1 / qReal q (x + 1) = q * qReal q x / qReal q (x + 1) := by
  have hpos : 0 < qReal q (x + 1) :=
    lt_of_lt_of_le zero_lt_one (one_le_qReal hq0 hq1 (by linarith))
  have hne : qReal q (x + 1) ≠ 0 := hpos.ne'
  rw [← qReal_add_one_sub_one hq0 x]
  field_simp

/-- Base-inversion identity $[x]_{q^{-1}} = q^{1 - x} [x]_q$ for $q > 0$ and $x \in \mathbb{R}$. -/
lemma qReal_inv_left {q : ℝ} (hq : 0 < q) (x : ℝ) :
    qReal q⁻¹ x = q ^ (1 - x) * qReal q x := by
  by_cases hq1 : q = 1
  · simp [hq1]
  · have hqinv1 : q⁻¹ ≠ 1 := by
      intro h
      exact hq1 (inv_eq_one.mp h)
    rw [qReal_of_ne_one hqinv1, qReal_of_ne_one hq1, Real.inv_rpow hq.le,
      Real.rpow_sub hq, Real.rpow_one]
    have hq0 : q ≠ 0 := hq.ne'
    have hpow0 : q ^ x ≠ 0 := (Real.rpow_pos_of_pos hq x).ne'
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    have h1qi : 1 - q⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm hqinv1)
    field_simp
    ring

/-- Power-difference identity $(q^{-1})^x - 1 = q^{-1} (1 - q) [x]_{q^{-1}}$ for $0 < q < 1$ and
$x \in \mathbb{R}$. -/
lemma inv_rpow_sub_one_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x : ℝ) :
    (q⁻¹) ^ x - 1 = q⁻¹ * (1 - q) * qReal q⁻¹ x := by
  have hqinv1 : q⁻¹ ≠ 1 := by
    intro h
    exact hq1.ne (inv_eq_one.mp h)
  have h1qi : 1 - q⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm hqinv1)
  have hqne : q ≠ 0 := hq0.ne'
  rw [qReal_of_ne_one hqinv1, Real.inv_rpow hq0.le]
  calc
    (q ^ x)⁻¹ - 1 = (-1 : ℝ) * (1 - (q ^ x)⁻¹) := by ring
    _ = ((q⁻¹ * (1 - q)) / (1 - q⁻¹)) * (1 - (q ^ x)⁻¹) := by
      congr 1
      rw [eq_div_iff h1qi]
      field_simp
      ring
    _ = q⁻¹ * (1 - q) * ((1 - (q ^ x)⁻¹) / (1 - q⁻¹)) := by ring

/-- Factorization $1 - q^x = q^x (q^{-1} (1 - q) [x]_{q^{-1}})$ for $0 < q < 1$ and
$x \in \mathbb{R}$. -/
lemma one_sub_rpow_eq_rpow_mul_qReal_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x : ℝ) :
    1 - q ^ x = q ^ x * (q⁻¹ * (1 - q) * qReal q⁻¹ x) := by
  rw [← inv_rpow_sub_one_eq hq0 hq1 x, Real.inv_rpow hq0.le, mul_sub, mul_one,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hq0 x).ne']

/-- Limit $\lim_{q \to 1} [x]_q = x$ for every $x \in \mathbb{R}$. -/
theorem tendsto_qReal_one (x : ℝ) :
    Filter.Tendsto (fun q : ℝ ↦ qReal q x) (nhds 1) (nhds x) := by
  have hderiv : HasDerivAt (fun q : ℝ ↦ q ^ x) x 1 := by
    simpa [Real.one_rpow] using Real.hasDerivAt_rpow_const (p := x) (x := (1 : ℝ))
      (Or.inl one_ne_zero)
  have hslope : Filter.Tendsto (slope (fun q : ℝ ↦ q ^ x) 1) (nhdsWithin 1 {1}ᶜ) (nhds x) :=
    hasDerivAt_iff_tendsto_slope.mp hderiv
  have hwithin : Filter.Tendsto (fun q : ℝ ↦ qReal q x) (nhdsWithin 1 {1}ᶜ) (nhds x) := by
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq1 : q ≠ 1 := Set.mem_compl_singleton_iff.mp hq
    rw [slope_def_field, Real.one_rpow, qReal_of_ne_one hq1]
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
    field_simp
    ring
  rw [← nhdsNE_sup_pure 1, Filter.tendsto_sup]
  refine ⟨hwithin, ?_⟩
  simpa [qReal_one_left] using (tendsto_pure_nhds (fun q : ℝ ↦ qReal q x) 1)

/-- The real $q$-falling factorial $[x]_{m, q} = \prod_{i = 0}^{m - 1} [x - i]_q$. -/
noncomputable def qDescFactorial (q x : ℝ) (m : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m, qReal q (x - (i : ℝ))

/-- Explicit unfolding of `QAnalogue.qDescFactorial` as a product over `Finset.range m`. -/
lemma qDescFactorial_def (q x : ℝ) (m : ℕ) :
    qDescFactorial q x m = ∏ i ∈ Finset.range m, qReal q (x - (i : ℝ)) :=
  rfl

/-- Empty product base case $[x]_{0, q} = 1$. -/
@[simp, grind =]
lemma qDescFactorial_zero (q x : ℝ) : qDescFactorial q x 0 = 1 := by
  simp [qDescFactorial_def]

/-- Right-step recurrence $[x]_{m + 1, q} = [x]_{m, q} [x - m]_q$. -/
lemma qDescFactorial_succ (q x : ℝ) (m : ℕ) :
    qDescFactorial q x (m + 1) = qDescFactorial q x m * qReal q (x - (m : ℝ)) :=
  Finset.prod_range_succ (fun i ↦ qReal q (x - (i : ℝ))) m

/-- Specialization $[x]_{m, 1} = x^{\underline{m}}$ at $q = 1$. -/
@[simp, grind =]
lemma qDescFactorial_one_left (x : ℝ) (m : ℕ) :
    qDescFactorial 1 x m = (descPochhammer ℝ m).eval x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [qDescFactorial_succ, ih, qReal_one_left, descPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]

/-- Reflected product representation $[r + m]_{m, q} = \prod_{i = 0}^{m - 1} [r + i + 1]_q$. -/
lemma qDescFactorial_add_nat (q r : ℝ) (m : ℕ) :
    qDescFactorial q (r + (m : ℝ)) m = ∏ i ∈ Finset.range m, qReal q (r + (i : ℝ) + 1) := by
  rw [qDescFactorial_def, ← Finset.prod_range_reflect (fun i ↦ qReal q (r + (i : ℝ) + 1)) m]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  have hcast : ((m - 1 - i : ℕ) : ℝ) + (i : ℝ) + 1 = (m : ℝ) := by
    exact_mod_cast (by omega : m - 1 - i + i + 1 = m)
  congr 1
  linarith

/-- Lower bound $[r + m]_{m, q} \ge 1$ for $0 < q < 1$, $r \ge 0$, and $m \in \mathbb{N}$. -/
lemma one_le_qDescFactorial_add_nat {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 ≤ r) (m : ℕ) :
    1 ≤ qDescFactorial q (r + (m : ℝ)) m := by
  rw [qDescFactorial_add_nat]
  refine Finset.one_le_prod₀ fun i _ ↦ ?_
  exact one_le_qReal hq0 hq1 (by linarith [Nat.cast_nonneg (α := ℝ) i])

/-- Strict positivity $[r + m]_{m, q} > 0$ for $0 < q < 1$, $r \ge 0$, and $m \in \mathbb{N}$. -/
lemma qDescFactorial_add_nat_pos {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 ≤ r) (m : ℕ) :
    0 < qDescFactorial q (r + (m : ℝ)) m :=
  lt_of_lt_of_le zero_lt_one (one_le_qDescFactorial_add_nat hq0 hq1 hr m)

/-- Limit $\lim_{q \to 1} [x]_{m, q} = x^{\underline{m}}$ for $x \in \mathbb{R}$ and
$m \in \mathbb{N}$. -/
theorem tendsto_qDescFactorial_one (x : ℝ) (m : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ qDescFactorial q x m) (nhds 1)
      (nhds ((descPochhammer ℝ m).eval x)) := by
  rw [← qDescFactorial_one_left x m]
  simp only [qDescFactorial_def]
  refine tendsto_finsetProd (Finset.range m) fun i _ ↦ ?_
  simpa [qReal_one_left] using tendsto_qReal_one (x - (i : ℝ))

end QAnalogue

/-! ### Elementary symmetric expansion and univariate noncentral Stirling numbers -/

namespace Combinatorics

section ElementarySymmetric

variable {A : Type*} [CommSemiring A]

private lemma sum_powersetCard_range_succ (f : ℕ → A) (n j : ℕ) :
    ∑ M ∈ (Finset.range (n + 1)).powersetCard (j + 1), ∏ m ∈ M, f m =
      (∑ M ∈ (Finset.range n).powersetCard (j + 1), ∏ m ∈ M, f m) +
        f n * ∑ M ∈ (Finset.range n).powersetCard j, ∏ m ∈ M, f m := by
  have hn : n ∉ Finset.range n := Finset.notMem_range_self
  rw [Finset.range_add_one, Finset.powersetCard_succ_insert hn]
  have hdisj :
      Disjoint ((Finset.range n).powersetCard (j + 1))
        (((Finset.range n).powersetCard j).image (insert n)) := by
    rw [Finset.disjoint_left]
    intro M hM1 hM2
    rcases Finset.mem_image.mp hM2 with ⟨N, _, rfl⟩
    exact hn ((Finset.mem_powersetCard.mp hM1).1 (Finset.mem_insert_self n N))
  rw [Finset.sum_union hdisj]
  congr 1
  rw [Finset.sum_image, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun M hM ↦ ?_
    have hnM : n ∉ M := fun h ↦ hn ((Finset.mem_powersetCard.mp hM).1 h)
    rw [Finset.prod_insert hnM]
  · intro M₁ hM₁ M₂ hM₂ hEq
    have hn₁ : n ∉ M₁ := fun h ↦ hn ((Finset.mem_powersetCard.mp hM₁).1 h)
    have hn₂ : n ∉ M₂ := fun h ↦ hn ((Finset.mem_powersetCard.mp hM₂).1 h)
    have h1 := congrArg (fun S ↦ S.erase n) hEq
    simpa [Finset.erase_insert hn₁, Finset.erase_insert hn₂] using h1

/-- General Vieta expansion of $\prod_{m = 0}^{n - 1} (X + f(m))$ in $A[X]$ over any commutative
semiring `A` in terms of elementary symmetric sums over `Finset.powersetCard`. -/
theorem prod_X_add_C_eq_sum (f : ℕ → A) (n : ℕ) :
    ∏ m ∈ Finset.range n, (Polynomial.X + Polynomial.C (f m)) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (∑ M ∈ (Finset.range n).powersetCard (n - k), ∏ m ∈ M, f m) *
          Polynomial.X ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : ℕ → ℕ → A := fun r j ↦ ∑ M ∈ (Finset.range r).powersetCard j, ∏ m ∈ M, f m
    change ∏ m ∈ Finset.range (n + 1), (Polynomial.X + Polynomial.C (f m)) =
      ∑ k ∈ Finset.range (n + 2), Polynomial.C (e (n + 1) (n + 1 - k)) * Polynomial.X ^ k
    rw [Finset.prod_range_succ, ih, Finset.sum_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc, ← pow_succ]
    have hmul :
        ∑ k ∈ Finset.range (n + 1),
            Polynomial.C (e n (n - k)) * (Polynomial.X ^ k * Polynomial.C (f n)) =
          ∑ k ∈ Finset.range (n + 1), Polynomial.C (f n * e n (n - k)) * Polynomial.X ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.C_mul]
      ring
    rw [hmul, Finset.sum_range_succ (fun k ↦ Polynomial.C (e n (n - k)) * Polynomial.X ^ (k + 1)) n,
      Finset.sum_range_succ' (fun k ↦ Polynomial.C (f n * e n (n - k)) * Polynomial.X ^ k) n]
    have htop : e (n + 1) 0 = e n 0 := by simp [e]
    have hbot : e (n + 1) (n + 1) = f n * e n n := by
      have hempty : (Finset.range n).powersetCard (n + 1) = ∅ := by
        rw [Finset.powersetCard_eq_empty]
        simp
      have hrec := sum_powersetCard_range_succ f n n
      simpa [e, hempty] using hrec
    have hmid :
        ∑ k ∈ Finset.range n, Polynomial.C (e n (n - k)) * Polynomial.X ^ (k + 1) +
          ∑ k ∈ Finset.range n, Polynomial.C (f n * e n (n - (k + 1))) * Polynomial.X ^ (k + 1) =
          ∑ k ∈ Finset.range n, Polynomial.C (e (n + 1) (n - k)) * Polynomial.X ^ (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [← add_mul, ← map_add]
      congr 2
      simpa only [hsub] using (sum_powersetCard_range_succ f n (n - (k + 1))).symm
    rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Nat.sub_self, hbot, htop]
    calc
      (∑ k ∈ Finset.range n, Polynomial.C (e n (n - k)) * Polynomial.X ^ (k + 1) +
          Polynomial.C (e n 0) * Polynomial.X ^ (n + 1)) +
        (∑ k ∈ Finset.range n, Polynomial.C (f n * e n (n - (k + 1))) * Polynomial.X ^ (k + 1) +
          Polynomial.C (f n * e n n) * Polynomial.X ^ 0)
          = ((∑ k ∈ Finset.range n, Polynomial.C (e n (n - k)) * Polynomial.X ^ (k + 1) +
                ∑ k ∈ Finset.range n,
                  Polynomial.C (f n * e n (n - (k + 1))) * Polynomial.X ^ (k + 1)) +
              Polynomial.C (e n 0) * Polynomial.X ^ (n + 1)) +
            Polynomial.C (f n * e n n) * Polynomial.X ^ 0 := by
          ac_rfl
      _ = (∑ k ∈ Finset.range n, Polynomial.C (e (n + 1) (n - k)) * Polynomial.X ^ (k + 1) +
            Polynomial.C (e n 0) * Polynomial.X ^ (n + 1)) +
          Polynomial.C (f n * e n n) * Polynomial.X ^ 0 := by
          rw [hmid]

/-- For $k \le n$, the $k$-th coefficient of $\prod_{m = 0}^{n - 1} (X + f(m))$ in $A[X]$ is the
$(n - k)$-th elementary symmetric sum of $f(0), \ldots, f(n - 1)$. -/
theorem coeff_prod_X_add_C (f : ℕ → A) {n k : ℕ} (hk : k ≤ n) :
    (∏ m ∈ Finset.range n, (Polynomial.X + Polynomial.C (f m))).coeff k =
      ∑ M ∈ (Finset.range n).powersetCard (n - k), ∏ m ∈ M, f m := by
  rw [prod_X_add_C_eq_sum, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_of_le hk) h]

end ElementarySymmetric

section StirlingPochhammerBridge

/-- Elementary symmetric sum formula for unsigned Stirling numbers of the first kind: for
$k \le n$, $\genfrac{[}{]}{0pt}{}{n}{k} = \sum_{M \in \binom{\{1, \ldots, n - 1\}}{n - k}}
\prod_{m \in M} m$. -/
theorem stirlingFirst_eq_sum_powersetCard_Ico {n k : ℕ} (hk : k ≤ n) :
    Nat.stirlingFirst n k = ∑ M ∈ (Finset.Ico 1 n).powersetCard (n - k), ∏ m ∈ M, m := by
  have hasc :
      ∀ m : ℕ, ascPochhammer ℕ m = ∏ i ∈ Finset.range m, (Polynomial.X + Polynomial.C i) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_right, ih, Finset.prod_range_succ]
      rfl
  have hrange :
      Nat.stirlingFirst n k = ∑ M ∈ (Finset.range n).powersetCard (n - k), ∏ m ∈ M, m := by
    have hcoeff := coeff_prod_X_add_C (fun m : ℕ ↦ m) hk
    rw [← hasc n, coeff_ascPochhammer, Nat.cast_id] at hcoeff
    exact hcoeff
  rw [hrange]
  have hsub : (Finset.Ico 1 n).powersetCard (n - k) ⊆ (Finset.range n).powersetCard (n - k) := by
    refine Finset.powersetCard_mono ?_
    intro m hm
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
  refine (Finset.sum_subset hsub fun M hM hMnot ↦ ?_).symm
  have hMsub : M ⊆ Finset.range n := (Finset.mem_powersetCard.mp hM).1
  have hMcard : M.card = n - k := (Finset.mem_powersetCard.mp hM).2
  have hnotSub : ¬ M ⊆ Finset.Ico 1 n := fun h ↦
    hMnot (Finset.mem_powersetCard.mpr ⟨h, hMcard⟩)
  rw [Finset.not_subset] at hnotSub
  rcases hnotSub with ⟨m, hmM, hmNot⟩
  have hmn : m < n := Finset.mem_range.mp (hMsub hmM)
  have hm0 : m = 0 := by
    simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hmNot
    omega
  exact Finset.prod_eq_zero (hm0 ▸ hmM) rfl

/-- Evaluation of the rising Pochhammer polynomial as a product over `Finset.range n` in any
commutative semiring `A`. -/
lemma eval_ascPochhammer_eq_prod_range {A : Type*} [CommSemiring A] (θ : A) (n : ℕ) :
    (ascPochhammer A n).eval θ = ∏ i ∈ Finset.range n, (θ + (i : A)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, ih, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, Finset.prod_range_succ]

private lemma eval_descPochhammer_eq_prod_range {A : Type*} [CommRing A] (x : A) (n : ℕ) :
    (descPochhammer A n).eval x = ∏ i ∈ Finset.range n, (x - (i : A)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, ih, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, Finset.prod_range_succ]

/-- Shifted duality between falling and rising Pochhammer evaluations over any commutative ring
`A`: $(\theta + n - 1)^{\underline{n}} = \theta^{\overline{n}}$. -/
lemma eval_descPochhammer_add_nat_sub_one {A : Type*} [CommRing A] (θ : A) (n : ℕ) :
    (descPochhammer A n).eval (θ + (n : A) - 1) = (ascPochhammer A n).eval θ := by
  rw [eval_descPochhammer_eq_prod_range, eval_ascPochhammer_eq_prod_range,
    ← Finset.prod_range_reflect (fun i ↦ θ + (i : A)) n]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  have hcast : ((n - 1 - i : ℕ) : A) + (i : A) + 1 = (n : A) := by
    have hnat : ((n - 1 - i + i + 1 : ℕ) : A) = (n : A) := congrArg Nat.cast (by omega)
    simpa only [Nat.cast_add, Nat.cast_one] using hnat
  calc
    θ + (n : A) - 1 - (i : A) = θ + (((n - 1 - i : ℕ) : A) + (i : A) + 1) - 1 - (i : A) := by
      rw [hcast]
    _ = θ + ((n - 1 - i : ℕ) : A) := by ring

end StirlingPochhammerBridge

section NoncentralStirlingFirst

variable {A B : Type*} [CommSemiring A] [CommSemiring B]

/-- Classical univariate signless noncentral Stirling numbers of the first kind $|s(n, k; r)|$
(Charalambides 2002) over a commutative semiring `A`. -/
def noncentralStirlingFirst (r : A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (r + (n : A)) * noncentralStirlingFirst r n 0
  | n + 1, k + 1 =>
      (r + (n : A)) * noncentralStirlingFirst r n (k + 1) + noncentralStirlingFirst r n k

/-- Pattern-matching characterization of `Combinatorics.noncentralStirlingFirst`. -/
lemma noncentralStirlingFirst_def (r : A) (n k : ℕ) :
    noncentralStirlingFirst r n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, 0 => (r + (n : A)) * noncentralStirlingFirst r n 0
      | n + 1, k + 1 =>
          (r + (n : A)) * noncentralStirlingFirst r n (k + 1) + noncentralStirlingFirst r n k := by
  cases n <;> cases k <;> rfl

/-- Base value $|s(0, 0; r)| = 1$ (specializing `noncentralStirlingFirst_self`). -/
@[simp, grind =]
lemma noncentralStirlingFirst_zero_zero (r : A) : noncentralStirlingFirst r 0 0 = 1 :=
  rfl

/-- Boundary vanishing $|s(0, k + 1; r)| = 0$. -/
@[simp, grind =]
lemma noncentralStirlingFirst_zero_succ (r : A) (k : ℕ) :
    noncentralStirlingFirst r 0 (k + 1) = 0 :=
  rfl

/-- Zero-column recurrence $|s(n + 1, 0; r)| = (r + n)\, |s(n, 0; r)|$. -/
@[simp, grind =]
lemma noncentralStirlingFirst_succ_zero (r : A) (n : ℕ) :
    noncentralStirlingFirst r (n + 1) 0 = (r + (n : A)) * noncentralStirlingFirst r n 0 :=
  rfl

/-- Triangular recurrence $|s(n + 1, k + 1; r)| = (r + n)\, |s(n, k + 1; r)| + |s(n, k; r)|$. -/
@[simp, grind =]
lemma noncentralStirlingFirst_succ_succ (r : A) (n k : ℕ) :
    noncentralStirlingFirst r (n + 1) (k + 1) =
      (r + (n : A)) * noncentralStirlingFirst r n (k + 1) + noncentralStirlingFirst r n k :=
  rfl

/-- Signless noncentral Stirling numbers of the first kind vanish above the main diagonal
($n < k$). -/
lemma noncentralStirlingFirst_eq_zero_of_lt (r : A) {n k : ℕ} (h : n < k) :
    noncentralStirlingFirst r n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ k => exact noncentralStirlingFirst_zero_succ r k
  | succ n ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ h
      rw [noncentralStirlingFirst_succ_succ, ih (Nat.lt_succ_of_lt hnk), ih hnk, mul_zero,
        add_zero]

/-- Main-diagonal evaluation $|s(n, n; r)| = 1$. -/
@[simp, grind =]
lemma noncentralStirlingFirst_self (r : A) (n : ℕ) : noncentralStirlingFirst r n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [noncentralStirlingFirst_succ_succ, noncentralStirlingFirst_eq_zero_of_lt r n.lt_succ_self,
      mul_zero, zero_add, ih]

/-- Specialization at $r = 0$ recovers unsigned Stirling numbers of the first kind. -/
@[simp, grind =]
lemma noncentralStirlingFirst_zero_left (n k : ℕ) :
    noncentralStirlingFirst (0 : A) n k = (Nat.stirlingFirst n k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [noncentralStirlingFirst_succ_zero, zero_add, ih 0]
      cases n <;> simp
    | succ k =>
      rw [noncentralStirlingFirst_succ_succ, zero_add, ih (k + 1), ih k,
        Nat.stirlingFirst_succ_succ]
      push_cast
      rfl

/-- Every ring homomorphism between commutative semirings preserves
`Combinatorics.noncentralStirlingFirst`. -/
lemma map_noncentralStirlingFirst (f : A →+* B) (r : A) (n k : ℕ) :
    f (noncentralStirlingFirst r n k) = noncentralStirlingFirst (f r) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp [noncentralStirlingFirst_succ_zero, ih]
    | succ k => simp [noncentralStirlingFirst_succ_succ, ih]

/-- Generating polynomial expansion
$\prod_{m = 0}^{n - 1} (X + r + m) = \sum_{k = 0}^n |s(n, k; r)| X^k$ in $A[X]$. -/
theorem prod_X_add_C_eq_sum_noncentralStirlingFirst (r : A) (n : ℕ) :
    ∏ m ∈ Finset.range n, (Polynomial.X + Polynomial.C (r + (m : A))) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (noncentralStirlingFirst r n k) * Polynomial.X ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Finset.sum_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc, ← pow_succ]
    have hmul :
        ∑ k ∈ Finset.range (n + 1),
            Polynomial.C (noncentralStirlingFirst r n k) *
              (Polynomial.X ^ k * Polynomial.C (r + (n : A))) =
          ∑ k ∈ Finset.range (n + 1),
            Polynomial.C ((r + (n : A)) * noncentralStirlingFirst r n k) * Polynomial.X ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.C_mul]
      ring
    have htop :
        Polynomial.C ((r + (n : A)) * noncentralStirlingFirst r n (n + 1)) *
            Polynomial.X ^ (n + 1) = 0 := by
      simp [noncentralStirlingFirst_eq_zero_of_lt r n.lt_succ_self]
    rw [hmul, ← add_zero (∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((r + (n : A)) * noncentralStirlingFirst r n k) * Polynomial.X ^ k),
      ← htop, ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ' _ (n + 1),
      Finset.sum_range_succ' _ (n + 1)]
    simp only [noncentralStirlingFirst_succ_zero, noncentralStirlingFirst_succ_succ, map_add,
      add_mul, Finset.sum_add_distrib]
    ac_rfl

/-- Elementary symmetric sum representation for $k \le n$:
$|s(n, k; r)| = \sum_{M \in \binom{\{0, \ldots, n - 1\}}{n - k}} \prod_{m \in M} (r + m)$. -/
theorem noncentralStirlingFirst_eq_sum_powersetCard (r : A) {n k : ℕ} (hk : k ≤ n) :
    noncentralStirlingFirst r n k =
      ∑ M ∈ (Finset.range n).powersetCard (n - k), ∏ m ∈ M, (r + (m : A)) := by
  have hcoeff := coeff_prod_X_add_C (fun m : ℕ ↦ r + (m : A)) hk
  rw [prod_X_add_C_eq_sum_noncentralStirlingFirst, Polynomial.finsetSum_coeff] at hcoeff
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range] at hcoeff
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_of_le hk) h] at hcoeff
  exact hcoeff

/-- Polynomial evaluation identity
$\sum_{k = 0}^n |s(n, k; r)| t^k = \prod_{m = 0}^{n - 1} (t + r + m)$ in any commutative
semiring `A`. -/
theorem sum_noncentralStirlingFirst_mul_pow (r t : A) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), noncentralStirlingFirst r n k * t ^ k =
      ∏ m ∈ Finset.range n, (t + r + (m : A)) := by
  have h := congrArg (Polynomial.eval t) (prod_X_add_C_eq_sum_noncentralStirlingFirst r n)
  rw [Polynomial.eval_prod, Polynomial.eval_finsetSum] at h
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_pow, ← add_assoc] at h
  exact h.symm

end NoncentralStirlingFirst

end Combinatorics

/-! ### Classical univariate signless noncentral $q$-Stirling numbers -/

namespace QAnalogue

/-- Classical univariate signless noncentral $q$-Stirling numbers of the first kind $|s_q(n, k; r)|$
(Charalambides 2016) with real parameters $q, r \in \mathbb{R}$. -/
noncomputable def noncentralQStirlingFirst (q r : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => q * qReal q (r + (n : ℝ)) * noncentralQStirlingFirst q r n 0
  | n + 1, k + 1 =>
      q * qReal q (r + (n : ℝ)) * noncentralQStirlingFirst q r n (k + 1) +
        noncentralQStirlingFirst q r n k

/-- Pattern-matching characterization of `QAnalogue.noncentralQStirlingFirst`. -/
lemma noncentralQStirlingFirst_def (q r : ℝ) (n k : ℕ) :
    noncentralQStirlingFirst q r n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, 0 => q * qReal q (r + (n : ℝ)) * noncentralQStirlingFirst q r n 0
      | n + 1, k + 1 =>
          q * qReal q (r + (n : ℝ)) * noncentralQStirlingFirst q r n (k + 1) +
            noncentralQStirlingFirst q r n k := by
  cases n <;> cases k <;> rfl

/-- Base value $|s_q(0, 0; r)| = 1$ (specializing `noncentralQStirlingFirst_self`). -/
@[simp, grind =]
lemma noncentralQStirlingFirst_zero_zero (q r : ℝ) :
    noncentralQStirlingFirst q r 0 0 = 1 :=
  rfl

/-- Boundary vanishing $|s_q(0, k + 1; r)| = 0$. -/
@[simp, grind =]
lemma noncentralQStirlingFirst_zero_succ (q r : ℝ) (k : ℕ) :
    noncentralQStirlingFirst q r 0 (k + 1) = 0 :=
  rfl

/-- Zero-column recurrence $|s_q(n + 1, 0; r)| = q [r + n]_q\, |s_q(n, 0; r)|$. -/
@[simp, grind =]
lemma noncentralQStirlingFirst_succ_zero (q r : ℝ) (n : ℕ) :
    noncentralQStirlingFirst q r (n + 1) 0 =
      q * qReal q (r + (n : ℝ)) * noncentralQStirlingFirst q r n 0 :=
  rfl

/-- Triangular recurrence
$|s_q(n + 1, k + 1; r)| = q [r + n]_q\, |s_q(n, k + 1; r)| + |s_q(n, k; r)|$. -/
@[simp, grind =]
lemma noncentralQStirlingFirst_succ_succ (q r : ℝ) (n k : ℕ) :
    noncentralQStirlingFirst q r (n + 1) (k + 1) =
      q * qReal q (r + (n : ℝ)) * noncentralQStirlingFirst q r n (k + 1) +
        noncentralQStirlingFirst q r n k :=
  rfl

/-- Signless noncentral $q$-Stirling numbers of the first kind vanish above the main diagonal
($n < k$). -/
lemma noncentralQStirlingFirst_eq_zero_of_lt (q r : ℝ) {n k : ℕ} (h : n < k) :
    noncentralQStirlingFirst q r n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ k => exact noncentralQStirlingFirst_zero_succ q r k
  | succ n ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ h
      rw [noncentralQStirlingFirst_succ_succ, ih (Nat.lt_succ_of_lt hnk), ih hnk, mul_zero,
        add_zero]

/-- Main-diagonal evaluation $|s_q(n, n; r)| = 1$. -/
@[simp, grind =]
lemma noncentralQStirlingFirst_self (q r : ℝ) (n : ℕ) :
    noncentralQStirlingFirst q r n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [noncentralQStirlingFirst_succ_succ,
      noncentralQStirlingFirst_eq_zero_of_lt q r n.lt_succ_self, mul_zero, zero_add, ih]

/-- Specialization at $q = 1$ recovers `Combinatorics.noncentralStirlingFirst`. -/
@[simp, grind =]
lemma noncentralQStirlingFirst_one_left (r : ℝ) (n k : ℕ) :
    noncentralQStirlingFirst 1 r n k = Combinatorics.noncentralStirlingFirst r n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp [noncentralQStirlingFirst_succ_zero, ih]
    | succ k => simp [noncentralQStirlingFirst_succ_succ, ih]

/-- Generating polynomial expansion
$\prod_{m = 0}^{n - 1} (X + q [r + m]_q) = \sum_{k = 0}^n |s_q(n, k; r)| X^k$ in $\mathbb{R}[X]$. -/
theorem prod_X_add_C_eq_sum_noncentralQStirlingFirst (q r : ℝ) (n : ℕ) :
    ∏ m ∈ Finset.range n, (Polynomial.X + Polynomial.C (q * qReal q (r + (m : ℝ)))) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (noncentralQStirlingFirst q r n k) * Polynomial.X ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Finset.sum_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc, ← pow_succ]
    have hmul :
        ∑ k ∈ Finset.range (n + 1),
            Polynomial.C (noncentralQStirlingFirst q r n k) *
              (Polynomial.X ^ k * Polynomial.C (q * qReal q (r + (n : ℝ)))) =
          ∑ k ∈ Finset.range (n + 1),
            Polynomial.C (q * qReal q (r + (n : ℝ)) * noncentralQStirlingFirst q r n k) *
              Polynomial.X ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc
        Polynomial.C (noncentralQStirlingFirst q r n k) *
            (Polynomial.X ^ k * Polynomial.C (q * qReal q (r + (n : ℝ))))
          = (Polynomial.C (noncentralQStirlingFirst q r n k) *
              Polynomial.C (q * qReal q (r + (n : ℝ)))) * Polynomial.X ^ k := by ring
        _ = Polynomial.C (q * qReal q (r + (n : ℝ)) * noncentralQStirlingFirst q r n k) *
              Polynomial.X ^ k := by
            rw [← Polynomial.C_mul, mul_comm (noncentralQStirlingFirst q r n k)]
    have htop :
        Polynomial.C (q * qReal q (r + (n : ℝ)) * noncentralQStirlingFirst q r n (n + 1)) *
            Polynomial.X ^ (n + 1) = 0 := by
      simp [noncentralQStirlingFirst_eq_zero_of_lt q r n.lt_succ_self]
    rw [hmul, ← add_zero (∑ k ∈ Finset.range (n + 1),
        Polynomial.C (q * qReal q (r + (n : ℝ)) * noncentralQStirlingFirst q r n k) *
          Polynomial.X ^ k),
      ← htop, ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ' _ (n + 1),
      Finset.sum_range_succ' _ (n + 1)]
    simp only [noncentralQStirlingFirst_succ_zero, noncentralQStirlingFirst_succ_succ, map_add,
      add_mul, Finset.sum_add_distrib]
    ac_rfl

/-- Elementary symmetric sum formula for $k \le n$:
$|s_q(n, k; r)| = q^{n - k} \sum_{M \in \binom{\{0, \ldots, n - 1\}}{n - k}}
\prod_{m \in M} [r + m]_q$. -/
theorem noncentralQStirlingFirst_eq_pow_mul_sum_powersetCard (q r : ℝ) {n k : ℕ} (hk : k ≤ n) :
    noncentralQStirlingFirst q r n k =
      q ^ (n - k) * ∑ M ∈ (Finset.range n).powersetCard (n - k),
        ∏ m ∈ M, qReal q (r + (m : ℝ)) := by
  have hcoeff := Combinatorics.coeff_prod_X_add_C (fun m : ℕ ↦ q * qReal q (r + (m : ℝ))) hk
  rw [prod_X_add_C_eq_sum_noncentralQStirlingFirst, Polynomial.finsetSum_coeff] at hcoeff
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range] at hcoeff
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_of_le hk) h] at hcoeff
  rw [hcoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hM).2]

/-- Row-sum identity $\sum_{k = 0}^n |s_q(n, k; r)| = [r + n]_{n, q}$ for $q > 0$. -/
theorem sum_noncentralQStirlingFirst {q : ℝ} (hq : 0 < q) (r : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), noncentralQStirlingFirst q r n k =
      qDescFactorial q (r + (n : ℝ)) n := by
  have h := congrArg (Polynomial.eval 1) (prod_X_add_C_eq_sum_noncentralQStirlingFirst q r n)
  rw [Polynomial.eval_prod, Polynomial.eval_finsetSum] at h
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_pow, one_pow, mul_one] at h
  rw [← h, qDescFactorial_add_nat]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  exact (qReal_add_one hq (r + (m : ℝ))).symm

/-- Limit $\lim_{q \to 1} |s_q(n, k; r)| = |s(n, k; r)|$ for all $r \in \mathbb{R}$ and
$n, k \in \mathbb{N}$. -/
theorem tendsto_noncentralQStirlingFirst_one (r : ℝ) (n k : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ noncentralQStirlingFirst q r n k) (nhds 1)
      (nhds (Combinatorics.noncentralStirlingFirst r n k)) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero =>
      have hid : Filter.Tendsto (fun q : ℝ ↦ q) (nhds 1) (nhds 1) := Filter.tendsto_id
      have h := (hid.mul (tendsto_qReal_one (r + (n : ℝ)))).mul (ih 0)
      simpa [noncentralQStirlingFirst_succ_zero, Combinatorics.noncentralStirlingFirst_succ_zero]
        using h
    | succ k =>
      have hid : Filter.Tendsto (fun q : ℝ ↦ q) (nhds 1) (nhds 1) := Filter.tendsto_id
      have h := ((hid.mul (tendsto_qReal_one (r + (n : ℝ)))).mul (ih (k + 1))).add (ih k)
      simpa [noncentralQStirlingFirst_succ_succ, Combinatorics.noncentralStirlingFirst_succ_succ]
        using h

end QAnalogue

end Papers.arxiv_2606_13163
