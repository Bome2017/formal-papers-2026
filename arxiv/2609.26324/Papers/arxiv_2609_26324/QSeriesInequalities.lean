module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Chen, "Proofs of two conjectures of
   Berkovich and Dhar on hook lengths", arXiv:2609.26324, https://arxiv.org/abs/2609.26324.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.Pringsheim
public import PaperLib.RingTheory.HabiroRing.QAnalogue

import PaperLib.NumberTheory.QSeries.JacobiTripleProduct

/-!
# Coefficientwise $q$-Series Inequalities and Analytic Proofs (`arXiv:2609.26324v1`)

Formalization under standard Lean axioms of the formal power series coefficientwise order
$A(q) \succeq B(q)$, Gaussian $q$-binomial and finite $q$-Pochhammer positivity and monotonicity
properties, the Section 3 analytic proofs of the strengthened coefficientwise hook-length
inequality and the Berkovich–Dhar coefficientwise conjecture, and the mixed odd-hook geometric
summation identities from *Proofs of two conjectures of Berkovich and Dhar on hook lengths* by
Rong Chen (`arXiv:2609.26324v1`).

## Main declarations

* `PowerSeries.CoeffLe`: coefficientwise dominance $A(q) \succeq B(q)$ (`CoeffLe B A`) on formal
  power series (`PowerSeries.coeffLe_def`, `PowerSeries.coeffLe_iff`,
  `PowerSeries.zero_coeffLe_iff`, `PowerSeries.CoeffLe.refl`, `PowerSeries.CoeffLe.trans`,
  `PowerSeries.CoeffLe.antisymm`, `PowerSeries.CoeffLe.add`,
  `PowerSeries.CoeffLe.mul_left_of_nonneg`, `PowerSeries.CoeffLe.mul_right_of_nonneg`,
  `PowerSeries.CoeffLe.mul_of_nonneg`, `PowerSeries.CoeffLe.map`,
  `PowerSeries.CoeffLe.map_intCast`).
* `PowerSeries.ringInverse_eq_inv`, `PowerSeries.map_ringInverse`,
  `PowerSeries.constantCoeff_qPochhammer_mul_X_pow`, `PowerSeries.isUnit_qPochhammer_mul_X_pow`,
  `PowerSeries.qBinom_X_pow_eq_mul_ringInverse`, `PowerSeries.qBinom_X_pow_eq_mul_inv`,
  `PowerSeries.one_sub_X_pow_mul_ringInverse`, `PowerSeries.one_sub_X_pow_mul_inv`:
  invertibility, reciprocal compatibility, Gaussian $q$-binomial quotient, and geometric sums.
* `QAnalogue.qBinom_two_right_eq_sum`: combinatorial double-sum expansion of $\binom{m}{2}_q$.
* `PowerSeries.hasNonnegCoeffs_qInt_X_pow`, `PowerSeries.hasNonnegCoeffs_qBinom_X_pow`,
  `PowerSeries.hasNonnegCoeffs_qPochhammer_neg_X_pow`,
  `PowerSeries.hasNonnegCoeffs_ringInverse_one_sub_X_pow`,
  `PowerSeries.hasNonnegCoeffs_ringInverse_qPochhammer_X_pow`,
  `PowerSeries.one_coeffLe_ringInverse_qPochhammer_X_pow`,
  `PowerSeries.one_coeffLe_inv_qPochhammer_X_pow`,
  `PowerSeries.coeffLe_ringInverse_qPochhammer_X_pow_of_le`,
  `PowerSeries.coeffLe_inv_qPochhammer_X_pow_of_le`,
  `PowerSeries.coeffLe_qBinom_X_pow_of_le`: nonnegativity and monotonicity of $q$-series factors.
* `QAnalogue.qInt_pos_identity`, `PowerSeries.pos_identity_ringInverse`,
  `PowerSeries.pos_identity_inv`, `QAnalogue.qPochhammer_neg_two_mul_mul_odd`,
  `PowerSeries.inv_qPochhammer_odd_eq`, `PowerSeries.coeffLe_inv_qPochhammer_odd`,
  `PowerSeries.qSeries_hookTwo_strengthened_ring`, `PowerSeries.qSeries_hookTwo_strengthened`,
  `PowerSeries.berkovich_dhar_coeff_conjecture_ring`,
  `PowerSeries.berkovich_dhar_coeff_conjecture`: Section 3 identities and main inequalities.
* `PowerSeries.mixedOddHookSum`, `PowerSeries.mixedOddHookSum_eq_geom_sub_ring`,
  `PowerSeries.mixedOddHookSum_eq_geom_sub`, `PowerSeries.mixedOddHookSum_eq_qBinom_three_ring`,
  `PowerSeries.mixedOddHookSum_eq_qBinom_three`, `PowerSeries.hasNonnegCoeffs_mixedOddHookSum`:
  closed-form geometric and $\binom{L}{3}_{q^2}$ identities and nonnegativity for the mixed sum.

## Source correspondence

Corresponds to `d-b_conj.tex` (`arXiv:2609.26324v1`):
* Preliminaries (lines 79–90): `PowerSeries.CoeffLe` and `R⟦X⟧`/`K⟦X⟧` reciprocal and $q$-binomial
  quotient APIs.
* Conjecture  (`\eqref{e1}`) and Corollary  (lines 95–103, 117–119,
  465–491): `PowerSeries.berkovich_dhar_coeff_conjecture_ring`,
  `PowerSeries.berkovich_dhar_coeff_conjecture`.
* Theorem  (`\eqref{e2}`) (lines 107–115, 428–463):
  `PowerSeries.qSeries_hookTwo_strengthened_ring`, `PowerSeries.qSeries_hookTwo_strengthened`.
* Section 2 Gaussian expansion (lines 178–181, 198–199): `QAnalogue.qBinom_two_right_eq_sum`.
* Section 3 `\eqref{rec}`, `\eqref{pos}`, `\eqref{prod}`, and mixed-term geometric sum
  (lines 414–509): `PowerSeries.coeffLe_qBinom_X_pow_of_le`, `QAnalogue.qInt_pos_identity`,
  `PowerSeries.pos_identity_inv`, `QAnalogue.qPochhammer_neg_two_mul_mul_odd`,
  `PowerSeries.inv_qPochhammer_odd_eq`, `PowerSeries.coeffLe_inv_qPochhammer_odd`,
  `PowerSeries.mixedOddHookSum_eq_geom_sub`, `PowerSeries.mixedOddHookSum_eq_qBinom_three`,
  `PowerSeries.hasNonnegCoeffs_mixedOddHookSum`.

## Formalization Notes

None.
-/

public section

namespace QAnalogue

/-- Combinatorial double-sum expansion $\binom{m}{2}_q = \sum_{a < m - 1} \sum_{a \le b < m - 1}
q^{a + b}$ over any semiring `A`. -/
theorem qBinom_two_right_eq_sum {A : Type*} [Semiring A] (q : A) (m : ℕ) :
    qBinom q m 2 = ∑ a ∈ Finset.range (m - 1), ∑ b ∈ Finset.Ico a (m - 1), q ^ (a + b) := by
  rcases m with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    induction k with
    | zero => rw [qBinom_eq_zero_of_lt q (by decide : 1 < 2), Finset.range_zero, Finset.sum_empty]
    | succ k ih =>
      rw [qBinom_succ_succ' q (k + 1) 1, Nat.add_sub_cancel, qBinom_one_right, ih,
        Finset.sum_range_succ]
      have htop : ∑ b ∈ Finset.Ico k (k + 1), q ^ (k + b) = q ^ (k + k) := by simp
      have hsplit : ∑ a ∈ Finset.range k, ∑ b ∈ Finset.Ico a (k + 1), q ^ (a + b) =
          (∑ a ∈ Finset.range k, ∑ b ∈ Finset.Ico a k, q ^ (a + b)) +
            ∑ a ∈ Finset.range k, q ^ (a + k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.sum_Ico_succ_top (Nat.le_of_lt (Finset.mem_range.mp ha))]
      rw [hsplit, htop, add_assoc]; congr 1
      rw [← Finset.sum_range_succ (fun a ↦ q ^ (a + k)) k, qInt_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [← pow_add, add_comm k a]

section CommRing
variable {A : Type*} [CommRing A]

/-- Characteristic-free polynomial positivity identity for $q \in A$ and $L \ge 2$:
$(1 + q)(1 + q^2)([L - 1]_{q^2} + q^3 \binom{L - 1}{2}_{q^2}) - q \binom{2L - 2}{2}_q =
[L - 1]_{q^2} (1 + q^3 + q^{2L - 2})$. -/
theorem qInt_pos_identity (q : A) {L : ℕ} (hL : 2 ≤ L) :
    (1 + q) * (1 + q ^ 2) * (qInt (q ^ 2) (L - 1) + q ^ 3 * qBinom (q ^ 2) (L - 1) 2) -
        q * qBinom q (2 * L - 2) 2 =
      qInt (q ^ 2) (L - 1) * (1 + q ^ 3 + q ^ (2 * L - 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction k with
  | zero =>
    simp only [Nat.add_zero, show 2 - 1 = 1 from rfl, show 2 * 2 - 2 = 2 from rfl, qInt_one_right,
      qBinom_eq_zero_of_lt (q ^ 2) (by decide : 1 < 2), qBinom_self]; ring
  | succ k ih =>
    have ihk := ih (Nat.le_add_right 2 k)
    rw [show 2 + k - 1 = k + 1 by omega, show 2 * (2 + k) - 2 = 2 * k + 2 by omega] at ihk
    rw [show 2 + (k + 1) - 1 = (k + 1) + 1 by omega,
      show 2 * (2 + (k + 1)) - 2 = 2 * k + 4 by omega]
    have hqInt : qInt (q ^ 2) ((k + 1) + 1) = qInt (q ^ 2) (k + 1) + q ^ (2 * k + 2) := by
      rw [qInt_succ, ← pow_mul, show 2 * (k + 1) = 2 * k + 2 by omega]
    have hqBin1 : qBinom (q ^ 2) ((k + 1) + 1) 2 =
        qBinom (q ^ 2) (k + 1) 2 + q ^ (2 * k) * qInt (q ^ 2) (k + 1) := by
      rw [qBinom_succ_succ' (q ^ 2) (k + 1) 1, Nat.add_sub_cancel, qBinom_one_right, ← pow_mul]
    have hqInt2 : qInt q (2 * (k + 1)) = (1 + q) * qInt (q ^ 2) (k + 1) := by
      rw [qInt_mul q 2 (k + 1), qInt_succ, qInt_one_right, pow_one]
    have hqBin2 : qBinom q (2 * k + 4) 2 = qBinom q (2 * k + 2) 2 +
        q ^ (2 * k + 1) * (1 + q) ^ 2 * qInt (q ^ 2) (k + 1) + q ^ (4 * k + 4) := by
      have hs1 := qBinom_succ_succ' q (2 * k + 3) 1
      have hs2 := qBinom_succ_succ' q (2 * k + 2) 1
      rw [show 2 * k + 3 + 1 = 2 * k + 4 by omega, show 2 * k + 3 - 1 = 2 * k + 2 by omega,
        qBinom_one_right, qInt_succ q (2 * k + 2)] at hs1
      rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega, show 2 * k + 2 - 1 = 2 * k + 1 by omega,
        qBinom_one_right] at hs2
      rw [hs1, hs2, show 2 * k + 2 = 2 * (k + 1) by omega, hqInt2]; ring
    have htele : qInt (q ^ 2) (k + 1) * (q ^ 2 - 1) = q ^ (2 * k + 2) - 1 := by
      rw [qInt_mul_sub_one, ← pow_mul, show 2 * (k + 1) = 2 * k + 2 by omega]
    rw [hqInt, hqBin1, hqBin2]
    linear_combination ihk + q ^ (2 * k + 2) * (q ^ 2 + q) * htele

/-- Finite $q$-Pochhammer cancellation $(-q; q)_{2M} (q; q^2)_M = (q^{2M + 2}; q^2)_M$ over any
commutative ring `A`. -/
theorem qPochhammer_neg_two_mul_mul_odd (q : A) (M : ℕ) :
    qPochhammer (-q) q (2 * M) * qPochhammer q (q ^ 2) M =
      qPochhammer (q ^ (2 * M + 2)) (q ^ 2) M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hstep_neg : qPochhammer (-q) q (2 * (M + 1)) =
        qPochhammer (-q) q (2 * M) * (1 + q ^ (2 * M + 1)) * (1 + q ^ (2 * M + 2)) := by
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, qPochhammer_succ_right,
        qPochhammer_succ_right]; ring
    have hstep_odd : qPochhammer q (q ^ 2) (M + 1) =
        qPochhammer q (q ^ 2) M * (1 - q ^ (2 * M + 1)) := by
      rw [qPochhammer_succ_right, ← pow_mul, ← pow_succ']
    have hdiff1 : (1 + q ^ (2 * M + 1)) * (1 - q ^ (2 * M + 1)) =
        1 - q ^ (2 * M + 2) * (q ^ 2) ^ M := by rw [← pow_mul, ← pow_add]; ring
    have hdiff2 : (1 - q ^ (2 * M + 2)) * (1 + q ^ (2 * M + 2)) =
        1 - q ^ (2 * (M + 1) + 2) * (q ^ 2) ^ M := by
      rw [← pow_mul, ← pow_add, show 2 * (M + 1) + 2 + 2 * M = 4 * M + 4 by omega]; ring
    calc
      qPochhammer (-q) q (2 * (M + 1)) * qPochhammer q (q ^ 2) (M + 1)
        = (qPochhammer (-q) q (2 * M) * qPochhammer q (q ^ 2) M) *
            ((1 + q ^ (2 * M + 1)) * (1 - q ^ (2 * M + 1))) * (1 + q ^ (2 * M + 2)) := by
          rw [hstep_neg, hstep_odd]; ring
      _ = qPochhammer (q ^ (2 * M + 2)) (q ^ 2) (M + 1) * (1 + q ^ (2 * M + 2)) := by
          rw [ih, hdiff1, ← qPochhammer_succ_right]
      _ = qPochhammer (q ^ (2 * M + 2) * q ^ 2) (q ^ 2) M *
            ((1 - q ^ (2 * M + 2)) * (1 + q ^ (2 * M + 2))) := by
          rw [qPochhammer_succ_left]; ring
      _ = qPochhammer (q ^ (2 * (M + 1) + 2)) (q ^ 2) (M + 1) := by
          rw [← pow_add, show 2 * M + 2 + 2 = 2 * (M + 1) + 2 by omega, hdiff2,
            ← qPochhammer_succ_right]

/-- Factorization $(-q; q)_{2L - 2} = (1 + q)(1 + q^2)(-q^3; q)_{2L - 4}$ for $L \ge 2$. -/
theorem qPochhammer_neg_two_sub_two (q : A) {L : ℕ} (hL : 2 ≤ L) :
    qPochhammer (-q) q (2 * L - 2) =
      (1 + q) * (1 + q ^ 2) * qPochhammer (-q ^ 3) q (2 * L - 4) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [show 2 * (2 + k) - 2 = 2 + (2 * (2 + k) - 4) by omega, qPochhammer_add (-q) q 2,
    qPochhammer_succ_right, qPochhammer_one, pow_one, show -q * q ^ 2 = -q ^ 3 by ring]; ring

/-- Characteristic-free geometric sum identity for the mixed odd-hook exponents ($L \ge 2$). -/
theorem qInt_mixed_geom_sum (q : A) {L : ℕ} (hL : 2 ≤ L) :
    (∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L,
        (q ^ (2 * i + 4 * j - 3) + q ^ (4 * i + 2 * j - 3))) =
      q ^ 9 * (qInt (q ^ 2) (L - 1) * qInt (q ^ 4) (L - 1) - qInt (q ^ 6) (L - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction k with
  | zero => simp [show 2 + 0 - 1 = 1 from rfl]
  | succ k ih =>
    have ihk := ih (Nat.le_add_right 2 k)
    rw [show 2 + (k + 1) = (2 + k) + 1 by omega, Finset.sum_Icc_succ_top (by omega : 2 ≤ 2 + k + 1),
      Finset.Ioc_self, Finset.sum_empty, add_zero]
    have hinner : (∑ i ∈ Finset.Icc 2 (2 + k), ∑ j ∈ Finset.Ioc i ((2 + k) + 1),
          (q ^ (2 * i + 4 * j - 3) + q ^ (4 * i + 2 * j - 3))) =
        (∑ i ∈ Finset.Icc 2 (2 + k), ∑ j ∈ Finset.Ioc i (2 + k),
            (q ^ (2 * i + 4 * j - 3) + q ^ (4 * i + 2 * j - 3))) +
          ∑ i ∈ Finset.Icc 2 (2 + k),
            (q ^ (2 * i + 4 * (2 + k + 1) - 3) + q ^ (4 * i + 2 * (2 + k + 1) - 3)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_Ioc_succ_top (Finset.mem_Icc.mp hi).2]
    have hslice : (∑ i ∈ Finset.Icc 2 (2 + k),
          (q ^ (2 * i + 4 * (2 + k + 1) - 3) + q ^ (4 * i + 2 * (2 + k + 1) - 3))) =
        q ^ 9 * (q ^ (4 * (k + 1)) * qInt (q ^ 2) (k + 1) +
          q ^ (2 * (k + 1)) * qInt (q ^ 4) (k + 1)) := by
      have hbij : (∑ i ∈ Finset.Icc 2 (2 + k),
            (q ^ (2 * i + 4 * (2 + k + 1) - 3) + q ^ (4 * i + 2 * (2 + k + 1) - 3))) =
          ∑ r ∈ Finset.range (k + 1),
            (q ^ (9 + (4 * (k + 1) + 2 * r)) + q ^ (9 + (2 * (k + 1) + 4 * r))) := by
        refine Finset.sum_nbij' (fun i ↦ i - 2) (fun r ↦ r + 2) ?_ ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
        · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
        · intro i hi; rw [Finset.mem_Icc] at hi; omega
        · intro r _; omega
        · intro i hi; rw [Finset.mem_Icc] at hi
          rw [show 2 * i + 4 * (2 + k + 1) - 3 = 9 + (4 * (k + 1) + 2 * (i - 2)) by omega,
            show 4 * i + 2 * (2 + k + 1) - 3 = 9 + (2 * (k + 1) + 4 * (i - 2)) by omega]
      rw [hbij, Finset.sum_add_distrib, qInt_def, qInt_def, Finset.mul_sum, Finset.mul_sum,
        mul_add (q ^ 9), Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by rw [← pow_mul, ← pow_add, ← pow_add]
    rw [hinner, ihk, hslice, show 2 + k - 1 = k + 1 by omega,
      show (2 + k) + 1 - 1 = (k + 1) + 1 by omega, qInt_succ (q ^ 2) (k + 1),
      qInt_succ (q ^ 4) (k + 1), qInt_succ (q ^ 6) (k + 1), ← pow_mul, ← pow_mul, ← pow_mul,
      show 6 * (k + 1) = 2 * (k + 1) + 4 * (k + 1) by omega, pow_add]; ring

/-- Cleared-denominator identity $\binom{L}{3}_q (1 - q)(1 - q^2)(1 - q^3) =
(1 - q^L)(1 - q^{L - 1})(1 - q^{L - 2})$ for $L \ge 2$. -/
theorem qBinom_three_mul_one_sub (q : A) {L : ℕ} (hL : 2 ≤ L) :
    qBinom q L 3 * (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) =
      (1 - q ^ L) * (1 - q ^ (L - 1)) * (1 - q ^ (L - 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  have h1 : qBinom q (k + 2) 3 * qInt q 3 = qInt q (k + 2) * qBinom q (k + 1) 2 :=
    qBinom_succ_mul_qInt q (k + 1) 2
  have h2 : qBinom q (k + 1) 2 * qInt q 2 = qInt q (k + 1) * qInt q k := by
    simpa only [qBinom_one_right] using qBinom_succ_mul_qInt q k 1
  rw [show 2 + k - 1 = k + 1 by omega, show 2 + k - 2 = k by omega, show 2 + k = k + 2 by omega]
  calc
    qBinom q (k + 2) 3 * (1 - q) * (1 - q ^ 2) * (1 - q ^ 3)
      = qBinom q (k + 2) 3 * (1 - q) * ((1 - q) * qInt q 2) * ((1 - q) * qInt q 3) := by
          rw [one_sub_mul_qInt, one_sub_mul_qInt]
    _ = (1 - q) ^ 3 * ((qBinom q (k + 2) 3 * qInt q 3) * qInt q 2) := by ring
    _ = ((1 - q) * qInt q (k + 2)) * ((1 - q) * qInt q (k + 1)) * ((1 - q) * qInt q k) := by
          rw [h1, mul_assoc, h2]; ring
    _ = (1 - q ^ (k + 2)) * (1 - q ^ (k + 1)) * (1 - q ^ k) := by
          rw [one_sub_mul_qInt, one_sub_mul_qInt, one_sub_mul_qInt]

end CommRing
end QAnalogue

namespace PowerSeries

/-! ### Formal Power Series Coefficientwise Inequality -/

section CoeffLeDef
variable {R : Type*} [Ring R] [LE R]

/-- Coefficientwise inequality on univariate formal power series: `CoeffLe B A` represents
$A(q) \succeq B(q)$, meaning `HasNonnegCoeffs (A - B)`. -/
def CoeffLe (B A : R⟦X⟧) : Prop := HasNonnegCoeffs (A - B)

theorem coeffLe_def {B A : R⟦X⟧} : CoeffLe B A ↔ HasNonnegCoeffs (A - B) := by delta CoeffLe; rfl

@[simp, grind =]
theorem zero_coeffLe_iff {A : R⟦X⟧} : CoeffLe 0 A ↔ HasNonnegCoeffs A := by
  rw [coeffLe_def, sub_zero]
end CoeffLeDef

section CoeffLePreorder
variable {R : Type*} [Ring R] [Preorder R]

/-- Coefficientwise dominance on formal power series is reflexive. -/
@[refl] theorem CoeffLe.refl (A : R⟦X⟧) : CoeffLe A A := by
  rw [coeffLe_def, sub_self]; infer_instance

/-- Mapping formal power series along an order-preserving ring homomorphism preserves `CoeffLe`. -/
theorem CoeffLe.map {S : Type*} [Ring S] [Preorder S] {B A : R⟦X⟧}
    (h : CoeffLe B A) (φ : R →+* S) (hφ : ∀ x : R, 0 ≤ x → 0 ≤ φ x) :
    CoeffLe (B.map φ) (A.map φ) := by
  rw [coeffLe_def] at h ⊢; rw [← map_sub]; exact HasNonnegCoeffs.map h φ hφ
end CoeffLePreorder

section CoeffLeOrderedAdd
variable {R : Type*} [Ring R] [PartialOrder R] [IsOrderedAddMonoid R]

@[simp, grind =]
theorem coeffLe_iff {B A : R⟦X⟧} : CoeffLe B A ↔ ∀ n : ℕ, coeff n B ≤ coeff n A := by
  simp only [coeffLe_def, hasNonnegCoeffs_iff, map_sub, sub_nonneg]

theorem CoeffLe.coeff_le {B A : R⟦X⟧} (h : CoeffLe B A) (n : ℕ) : coeff n B ≤ coeff n A :=
  coeffLe_iff.mp h n

/-- Coefficientwise dominance on formal power series is transitive. -/
@[trans] theorem CoeffLe.trans {B₁ B₂ B₃ : R⟦X⟧} (h₁ : CoeffLe B₁ B₂) (h₂ : CoeffLe B₂ B₃) :
    CoeffLe B₁ B₃ := coeffLe_iff.mpr fun n ↦ (h₁.coeff_le n).trans (h₂.coeff_le n)

/-- Coefficientwise dominance on formal power series is antisymmetric. -/
theorem CoeffLe.antisymm {B A : R⟦X⟧} (hBA : CoeffLe B A) (hAB : CoeffLe A B) : B = A :=
  ext fun n ↦ le_antisymm (hBA.coeff_le n) (hAB.coeff_le n)

/-- Coefficientwise dominance is preserved under addition of formal power series. -/
theorem CoeffLe.add {B₁ A₁ B₂ A₂ : R⟦X⟧} (h₁ : CoeffLe B₁ A₁) (h₂ : CoeffLe B₂ A₂) :
    CoeffLe (B₁ + B₂) (A₁ + A₂) :=
  coeffLe_iff.mpr fun n ↦ by simpa only [map_add] using add_le_add (h₁.coeff_le n) (h₂.coeff_le n)

theorem CoeffLe.add_left {B A : R⟦X⟧} (C : R⟦X⟧) (h : CoeffLe B A) : CoeffLe (C + B) (C + A) :=
  (CoeffLe.refl C).add h

theorem CoeffLe.add_right {B A : R⟦X⟧} (h : CoeffLe B A) (C : R⟦X⟧) : CoeffLe (B + C) (A + C) :=
  h.add (CoeffLe.refl C)
end CoeffLeOrderedAdd

section CoeffLeOrderedRing
variable {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]

/-- Left multiplication by a `HasNonnegCoeffs` series preserves `CoeffLe`. -/
theorem CoeffLe.mul_left_of_nonneg {C B A : R⟦X⟧} (h : CoeffLe B A) (hC : HasNonnegCoeffs C) :
    CoeffLe (C * B) (C * A) := by
  rw [coeffLe_def] at h ⊢; rw [← mul_sub]; exact @instHasNonnegCoeffsMul _ _ _ _ C (A - B) hC h

/-- Right multiplication by a `HasNonnegCoeffs` series preserves `CoeffLe`. -/
theorem CoeffLe.mul_right_of_nonneg {B A C : R⟦X⟧} (h : CoeffLe B A) (hC : HasNonnegCoeffs C) :
    CoeffLe (B * C) (A * C) := by
  rw [coeffLe_def] at h ⊢; rw [← sub_mul]; exact @instHasNonnegCoeffsMul _ _ _ _ (A - B) C h hC

/-- Cauchy product monotonicity for formal power series under `CoeffLe`. -/
theorem CoeffLe.mul_of_nonneg {B₁ A₁ B₂ A₂ : R⟦X⟧} (h₁ : CoeffLe B₁ A₁) (h₂ : CoeffLe B₂ A₂)
    (hB₁ : HasNonnegCoeffs B₁) (hA₂ : HasNonnegCoeffs A₂) : CoeffLe (B₁ * B₂) (A₁ * A₂) :=
  (h₂.mul_left_of_nonneg hB₁).trans (h₁.mul_right_of_nonneg hA₂)

/-- Casting integer formal power series into any ordered ring preserves `CoeffLe`. -/
theorem CoeffLe.map_intCast {B A : ℤ⟦X⟧} (h : CoeffLe B A) :
    CoeffLe (B.map (Int.castRingHom R)) (A.map (Int.castRingHom R)) :=
  h.map (Int.castRingHom R) fun _ hx ↦ by obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx; simp
end CoeffLeOrderedRing

/-! ### Units, Reciprocals, Gaussian $q$-Binomial Quotients, and Geometric Sums -/

/-- Over a field `K`, `Ring.inverse` on `K⟦X⟧` coincides everywhere with `(·)⁻¹`. -/
@[simp, grind =]
theorem ringInverse_eq_inv {K : Type*} [Field K] (φ : K⟦X⟧) : Ring.inverse φ = φ⁻¹ := by
  by_cases hφ : constantCoeff φ = 0
  · have hnot : ¬ IsUnit φ := by rw [isUnit_iff_constantCoeff, hφ]; exact not_isUnit_zero
    rw [Ring.inverse_non_unit φ hnot, PowerSeries.inv_eq_zero.mpr hφ]
  · exact (PowerSeries.eq_inv_iff_mul_eq_one hφ).mpr
      (Ring.inverse_mul_cancel φ (isUnit_iff_constantCoeff.mpr (IsUnit.mk0 _ hφ)))

/-- Mapping a unit formal power series along a ring homomorphism commutes with `Ring.inverse`. -/
theorem map_ringInverse {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {φ : R⟦X⟧} (hφ : IsUnit φ) :
    PowerSeries.map f (Ring.inverse φ) = Ring.inverse (PowerSeries.map f φ) := by
  obtain ⟨u, rfl⟩ := hφ
  let v : S⟦X⟧ˣ := Units.map (PowerSeries.map f).toMonoidHom u
  have hv : PowerSeries.map f u = (v : S⟦X⟧) := rfl
  have hvinv : PowerSeries.map f ↑u⁻¹ = ↑v⁻¹ := rfl
  rw [Ring.inverse_unit, hvinv, hv, Ring.inverse_unit]

section UnitsCommRing
variable {R : Type*} [CommRing R]

private lemma constantCoeff_qPochhammer_of_eq_zero {a q : R⟦X⟧} {m : ℕ}
    (ha : constantCoeff a = 0) : constantCoeff (QAnalogue.qPochhammer a q m) = 1 := by
  rw [QAnalogue.map_qPochhammer (constantCoeff (R := R)), ha, QAnalogue.qPochhammer_def]; simp

private lemma isUnit_qPochhammer_of_eq_zero {a q : R⟦X⟧} {m : ℕ} (ha : constantCoeff a = 0) :
    IsUnit (QAnalogue.qPochhammer a q m) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_qPochhammer_of_eq_zero ha]; exact isUnit_one

private lemma constantCoeff_X_pow_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    constantCoeff (X ^ k : R⟦X⟧) = 0 := by rw [map_pow, constantCoeff_X, zero_pow (Nat.ne_of_gt hk)]

private lemma ringInverse_one_sub_eq_one_add {f : R⟦X⟧} (hf0 : constantCoeff f = 0) :
    Ring.inverse (1 - f) = 1 + f * Ring.inverse (1 - f) := by
  have hu : IsUnit (1 - f) := by
    simpa only [QAnalogue.qPochhammer_one] using isUnit_qPochhammer_of_eq_zero (q := 0) (m := 1) hf0
  have hmul : (1 - f) * Ring.inverse (1 - f) = 1 := Ring.mul_inverse_cancel (1 - f) hu
  rw [sub_mul, one_mul] at hmul; exact sub_eq_iff_eq_add.mp hmul

/-- For $k \ge 1$, $(a X^k; X^d)_m \in R⟦X⟧$ has constant coefficient $1$. -/
@[simp, grind =]
theorem constantCoeff_qPochhammer_mul_X_pow {a : R⟦X⟧} {k d m : ℕ} (hk : 1 ≤ k) :
    constantCoeff (QAnalogue.qPochhammer (a * X ^ k) (X ^ d) m) = 1 :=
  constantCoeff_qPochhammer_of_eq_zero (by rw [map_mul, constantCoeff_X_pow_eq_zero hk, mul_zero])

/-- For $k \ge 1$, the finite $q$-Pochhammer series $(a X^k; X^d)_m \in R⟦X⟧$ is a unit. -/
theorem isUnit_qPochhammer_mul_X_pow {a : R⟦X⟧} {k d m : ℕ} (hk : 1 ≤ k) :
    IsUnit (QAnalogue.qPochhammer (a * X ^ k) (X ^ d) m) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_qPochhammer_mul_X_pow hk]; exact isUnit_one

/-- For $k \ge 1$, the finite $q$-Pochhammer series $(X^k; q)_m \in R⟦X⟧$ is a unit. -/
theorem isUnit_qPochhammer_X_pow {k : ℕ} {q : R⟦X⟧} {m : ℕ} (hk : 1 ≤ k) :
    IsUnit (QAnalogue.qPochhammer (X ^ k) q m) :=
  isUnit_qPochhammer_of_eq_zero (constantCoeff_X_pow_eq_zero hk)

/-- The finite $q$-Pochhammer series $(X; q)_m \in R⟦X⟧$ is a unit. -/
theorem isUnit_qPochhammer_X (q : R⟦X⟧) (m : ℕ) :
    IsUnit (QAnalogue.qPochhammer (X : R⟦X⟧) q m) := isUnit_qPochhammer_of_eq_zero constantCoeff_X

private lemma isUnit_one_sub_X_pow {k : ℕ} (hk : 1 ≤ k) : IsUnit (1 - (X : R⟦X⟧) ^ k) := by
  simpa only [QAnalogue.qPochhammer_one] using
    isUnit_qPochhammer_X_pow (R := R) (q := 0) (m := 1) hk

/-- Quotient representation of $\binom{m}{n}_{X^d}$ in `R⟦X⟧` via `Ring.inverse` ($n \le m$,
$d \ge 1$). -/
theorem qBinom_X_pow_eq_mul_ringInverse {m n d : ℕ} (hnm : n ≤ m) (hd : 1 ≤ d) :
    QAnalogue.qBinom (X ^ d : R⟦X⟧) m n =
      QAnalogue.qPochhammer (X ^ d) (X ^ d) m *
        Ring.inverse (QAnalogue.qPochhammer (X ^ d) (X ^ d) n *
          QAnalogue.qPochhammer (X ^ d) (X ^ d) (m - n)) := by
  rw [Ring.eq_mul_inverse_iff_mul_eq _ _ _
    ((isUnit_qPochhammer_X_pow hd).mul (isUnit_qPochhammer_X_pow hd)), ← mul_assoc]
  exact QAnalogue.qBinom_mul_qPochhammer_mul_qPochhammer (X ^ d) hnm

/-- Geometric sum identity $(1 - X^{dm})(1 - X^d)^{-1} = [m]_{X^d}$ in `R⟦X⟧` ($d \ge 1$). -/
theorem one_sub_X_pow_mul_ringInverse {d m : ℕ} (hd : 1 ≤ d) :
    (1 - (X : R⟦X⟧) ^ (d * m)) * Ring.inverse (1 - X ^ d) = QAnalogue.qInt (X ^ d) m := by
  symm
  rw [Ring.eq_mul_inverse_iff_mul_eq _ _ _ (isUnit_one_sub_X_pow hd), mul_comm,
    QAnalogue.one_sub_mul_qInt, ← pow_mul]

private lemma one_sub_two_mul_sub_two_ringInverse (L : ℕ) :
    (1 - (X : R⟦X⟧) ^ (2 * L - 2)) * Ring.inverse (1 - X ^ 2) = QAnalogue.qInt (X ^ 2) (L - 1) := by
  rw [show 2 * L - 2 = 2 * (L - 1) by omega]; exact one_sub_X_pow_mul_ringInverse (by decide)

/-- Power-series polynomial positivity identity in `QAnalogue.qInt` form ($L \ge 2$). -/
theorem pos_identity_qInt {L : ℕ} (hL : 2 ≤ L) :
    (1 + (X : R⟦X⟧)) * (1 + X ^ 2) *
        (QAnalogue.qInt (X ^ 2) (L - 1) + X ^ 3 * QAnalogue.qBinom (X ^ 2) (L - 1) 2) -
        X * QAnalogue.qBinom X (2 * L - 2) 2 =
      QAnalogue.qInt (X ^ 2) (L - 1) * (1 + X ^ 3 + X ^ (2 * L - 2)) :=
  QAnalogue.qInt_pos_identity (X : R⟦X⟧) hL

/-- Power-series polynomial positivity identity via `Ring.inverse (1 - X ^ 2)` ($L \ge 2$). -/
theorem pos_identity_ringInverse {L : ℕ} (hL : 2 ≤ L) :
    (1 + (X : R⟦X⟧)) * (1 + X ^ 2) *
        ((1 - X ^ (2 * L - 2)) * Ring.inverse (1 - X ^ 2) +
          X ^ 3 * QAnalogue.qBinom (X ^ 2) (L - 1) 2) -
        X * QAnalogue.qBinom X (2 * L - 2) 2 =
      (1 - X ^ (2 * L - 2)) * Ring.inverse (1 - X ^ 2) * (1 + X ^ 3 + X ^ (2 * L - 2)) := by
  rw [one_sub_two_mul_sub_two_ringInverse L]; exact pos_identity_qInt hL

/-- Finite product reciprocal identity in `R⟦X⟧` via `Ring.inverse` for $L \ge 2$. -/
theorem ringInverse_qPochhammer_odd_eq {L : ℕ} (hL : 2 ≤ L) :
    Ring.inverse (QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) (L - 1)) =
      QAnalogue.qPochhammer (-X) X (2 * L - 2) *
        Ring.inverse (QAnalogue.qPochhammer (X ^ (2 * L)) (X ^ 2) (L - 1)) := by
  have hprod := QAnalogue.qPochhammer_neg_two_mul_mul_odd (X : R⟦X⟧) (L - 1)
  rw [show 2 * (L - 1) = 2 * L - 2 by omega, show 2 * L - 2 + 2 = 2 * L by omega] at hprod
  have hu1 := isUnit_qPochhammer_X (R := R) (X ^ 2) (L - 1)
  have hu2 := isUnit_qPochhammer_X_pow (R := R) (q := X ^ 2) (m := L - 1) (by omega : 1 ≤ 2 * L)
  rw [Ring.eq_mul_inverse_iff_mul_eq _ _ _ hu2]
  calc
    Ring.inverse (QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) (L - 1)) *
        QAnalogue.qPochhammer (X ^ (2 * L)) (X ^ 2) (L - 1)
      = Ring.inverse (QAnalogue.qPochhammer X (X ^ 2) (L - 1)) *
          (QAnalogue.qPochhammer X (X ^ 2) (L - 1) *
            QAnalogue.qPochhammer (-X) X (2 * L - 2)) := by
        rw [← hprod, mul_comm (QAnalogue.qPochhammer (-X) _ _)]
    _ = QAnalogue.qPochhammer (-X) X (2 * L - 2) := Ring.inverse_mul_cancel_left _ _ hu1
end UnitsCommRing

section UnitsField
variable {K : Type*} [Field K]

/-- Quotient formula for $\binom{m}{n}_{X^d}$ in `K⟦X⟧` over a field `K` ($n \le m$, $d \ge 1$). -/
theorem qBinom_X_pow_eq_mul_inv {m n d : ℕ} (hnm : n ≤ m) (hd : 1 ≤ d) :
    QAnalogue.qBinom (X ^ d : K⟦X⟧) m n =
      QAnalogue.qPochhammer (X ^ d) (X ^ d) m *
        (QAnalogue.qPochhammer (X ^ d) (X ^ d) n *
          QAnalogue.qPochhammer (X ^ d) (X ^ d) (m - n))⁻¹ := by
  rw [← ringInverse_eq_inv]; exact qBinom_X_pow_eq_mul_ringInverse hnm hd

/-- Geometric sum identity $(1 - X^{dm})(1 - X^d)^{-1} = [m]_{X^d}$ in `K⟦X⟧` ($d \ge 1$). -/
theorem one_sub_X_pow_mul_inv {d m : ℕ} (hd : 1 ≤ d) :
    (1 - (X : K⟦X⟧) ^ (d * m)) * (1 - X ^ d)⁻¹ = QAnalogue.qInt (X ^ d) m := by
  rw [← ringInverse_eq_inv]; exact one_sub_X_pow_mul_ringInverse hd

/-- Power-series polynomial positivity identity over a field `K` for $L \ge 2$. -/
theorem pos_identity_inv {L : ℕ} (hL : 2 ≤ L) :
    (1 + (X : K⟦X⟧)) * (1 + X ^ 2) *
        ((1 - X ^ (2 * L - 2)) * (1 - X ^ 2)⁻¹ +
          X ^ 3 * QAnalogue.qBinom (X ^ 2) (L - 1) 2) -
        X * QAnalogue.qBinom X (2 * L - 2) 2 =
      (1 - X ^ (2 * L - 2)) * (1 - X ^ 2)⁻¹ * (1 + X ^ 3 + X ^ (2 * L - 2)) := by
  simpa only [ringInverse_eq_inv] using pos_identity_ringInverse (R := K) hL

/-- Finite product reciprocal identity $(X; X^2)_{L - 1}^{-1} = (-X; X)_{2L - 2}
(X^{2L}; X^2)_{L - 1}^{-1}$ in `K⟦X⟧` ($L \ge 2$). -/
theorem inv_qPochhammer_odd_eq {L : ℕ} (hL : 2 ≤ L) :
    (QAnalogue.qPochhammer (X : K⟦X⟧) (X ^ 2) (L - 1))⁻¹ =
      QAnalogue.qPochhammer (-X) X (2 * L - 2) *
        (QAnalogue.qPochhammer (X ^ (2 * L)) (X ^ 2) (L - 1))⁻¹ := by
  simpa only [ringInverse_eq_inv] using ringInverse_qPochhammer_odd_eq (R := K) hL
end UnitsField

/-! ### Nonnegativity, Monotonicity, and Section 3 Analytic Proofs -/

section OrderedSemiring
variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- If `f : R⟦X⟧` has nonnegative coefficients, then so does every $q$-integer $[m]_f$. -/
instance instHasNonnegCoeffsQInt (f : R⟦X⟧) [HasNonnegCoeffs f] (m : ℕ) :
    HasNonnegCoeffs (QAnalogue.qInt f m) := by
  rw [QAnalogue.qInt_def]; exact hasNonnegCoeffs_sum _ fun _ _ ↦ inferInstance

/-- Every power-series $q$-integer $[m]_{X^d} \in R⟦X⟧$ has nonnegative coefficients. -/
theorem hasNonnegCoeffs_qInt_X_pow (d m : ℕ) :
    HasNonnegCoeffs (QAnalogue.qInt (X ^ d : R⟦X⟧) m) := inferInstance

/-- If `f : R⟦X⟧` has nonnegative coefficients, then so does every $\binom{m}{n}_f$. -/
instance instHasNonnegCoeffsQBinom (f : R⟦X⟧) [HasNonnegCoeffs f] (m n : ℕ) :
    HasNonnegCoeffs (QAnalogue.qBinom f m n) := by
  induction m generalizing n with
  | zero => cases n <;> [rw [QAnalogue.qBinom_zero_right]; rw [QAnalogue.qBinom_zero_left_succ]] <;>
      infer_instance
  | succ m ih =>
    cases n with
    | zero => rw [QAnalogue.qBinom_zero_right]; infer_instance
    | succ n =>
      rw [QAnalogue.qBinom_succ_succ]; have h1 := ih (n + 1); have h2 := ih n; infer_instance

/-- Every Gaussian polynomial $\binom{m}{n}_{X^d} \in R⟦X⟧$ has nonnegative coefficients. -/
theorem hasNonnegCoeffs_qBinom_X_pow (d m n : ℕ) :
    HasNonnegCoeffs (QAnalogue.qBinom (X ^ d : R⟦X⟧) m n) := inferInstance
end OrderedSemiring

private lemma hasNonnegCoeffs_prod {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {ι : Type*} (s : Finset ι) {f : ι → R⟦X⟧} (hf : ∀ i ∈ s, HasNonnegCoeffs (f i)) :
    HasNonnegCoeffs (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; infer_instance
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    infer_instance

section OrderedCommRing
variable {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]

/-- Upper-index monotonicity $\binom{m_2}{n}_f \succeq \binom{m_1}{n}_f$ for $m_1 \le m_2$ when
`HasNonnegCoeffs f`. -/
theorem coeffLe_qBinom_of_le {f : R⟦X⟧} [HasNonnegCoeffs f] {m₁ m₂ n : ℕ} (hm : m₁ ≤ m₂) :
    CoeffLe (QAnalogue.qBinom f m₁ n) (QAnalogue.qBinom f m₂ n) := by
  refine Nat.le_induction (CoeffLe.refl _) (fun m _ ih ↦ ih.trans ?_) m₂ hm
  cases n with
  | zero => rw [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_zero_right]
  | succ k => rw [coeffLe_def, QAnalogue.qBinom_succ_succ', add_sub_cancel_left]; infer_instance

/-- Upper-index monotonicity $\binom{m_2}{n}_{X^d} \succeq \binom{m_1}{n}_{X^d}$ ($m_1 \le m_2$). -/
theorem coeffLe_qBinom_X_pow_of_le {m₁ m₂ d n : ℕ} (hm : m₁ ≤ m₂) :
    CoeffLe (QAnalogue.qBinom (X ^ d : R⟦X⟧) m₁ n) (QAnalogue.qBinom (X ^ d) m₂ n) :=
  coeffLe_qBinom_of_le hm

/-- For `f, g : R⟦X⟧` with nonnegative coefficients, $(-f; g)_m$ has nonnegative coefficients. -/
theorem hasNonnegCoeffs_qPochhammer_neg {f g : R⟦X⟧} (hf : HasNonnegCoeffs f)
    (hg : HasNonnegCoeffs g) (m : ℕ) : HasNonnegCoeffs (QAnalogue.qPochhammer (-f) g m) := by
  rw [QAnalogue.qPochhammer_def]
  exact hasNonnegCoeffs_prod _ fun j _ ↦ by rw [neg_mul, sub_neg_eq_add]; infer_instance

/-- Every finite $q$-Pochhammer product $(-X^k; X^d)_m \in R⟦X⟧$ has nonnegative coefficients. -/
theorem hasNonnegCoeffs_qPochhammer_neg_X_pow (k d m : ℕ) :
    HasNonnegCoeffs (QAnalogue.qPochhammer (-(X : R⟦X⟧) ^ k) (X ^ d) m) :=
  hasNonnegCoeffs_qPochhammer_neg inferInstance inferInstance m

private lemma one_coeffLe_qPochhammer_neg {f g : R⟦X⟧} (hf : HasNonnegCoeffs f)
    (hg : HasNonnegCoeffs g) (m : ℕ) : CoeffLe 1 (QAnalogue.qPochhammer (-f) g m) := by
  induction m with
  | zero => rw [QAnalogue.qPochhammer_zero]
  | succ m ih =>
    rw [QAnalogue.qPochhammer_succ_right, neg_mul, sub_neg_eq_add]
    have hstep : CoeffLe 1 (1 + f * g ^ m) := by
      rw [coeffLe_def, add_sub_cancel_left]; infer_instance
    simpa only [one_mul] using ih.mul_of_nonneg hstep inferInstance inferInstance

/-- Length monotonicity $(-f; g)_{m_2} \succeq (-f; g)_{m_1}$ for $m_1 \le m_2$ and nonnegative
`f, g`. -/
theorem coeffLe_qPochhammer_neg_of_le {f g : R⟦X⟧} (hf : HasNonnegCoeffs f)
    (hg : HasNonnegCoeffs g) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    CoeffLe (QAnalogue.qPochhammer (-f) g m₁) (QAnalogue.qPochhammer (-f) g m₂) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [QAnalogue.qPochhammer_add, neg_mul]
  have htail := one_coeffLe_qPochhammer_neg (inferInstance : HasNonnegCoeffs (f * g ^ m₁)) hg r
  simpa only [mul_one] using htail.mul_left_of_nonneg (hasNonnegCoeffs_qPochhammer_neg hf hg m₁)

private lemma hasNonnegCoeffs_ringInverse_one_sub {f : R⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf : HasNonnegCoeffs f) : HasNonnegCoeffs (Ring.inverse (1 - f)) := by
  have hrec := ringInverse_one_sub_eq_one_add hf0
  rw [hasNonnegCoeffs_iff]; refine fun n ↦ Nat.strong_induction_on n fun m ih ↦ ?_
  have hm := congr_arg (coeff m) hrec; rw [map_add, coeff_mul] at hm; rw [hm]
  refine add_nonneg (coeff_nonneg (1 : R⟦X⟧) m) (Finset.sum_nonneg fun p hp ↦ ?_)
  rw [Finset.mem_antidiagonal] at hp
  by_cases hp1 : p.1 = 0
  · rw [hp1, coeff_zero_eq_constantCoeff, hf0, zero_mul]
  · exact mul_nonneg (hf.coeff_nonneg p.1) (ih p.2 (by omega))

private lemma one_coeffLe_ringInverse_one_sub {f : R⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf : HasNonnegCoeffs f) : CoeffLe 1 (Ring.inverse (1 - f)) := by
  have hinv := hasNonnegCoeffs_ringInverse_one_sub hf0 hf; rw [coeffLe_def]
  have hsub : Ring.inverse (1 - f) - 1 = f * Ring.inverse (1 - f) := by
    conv_lhs => rw [ringInverse_one_sub_eq_one_add hf0]
    exact add_sub_cancel_left _ _
  rw [hsub]; infer_instance

/-- For $k \ge 1$, `Ring.inverse (1 - X ^ k)` in `R⟦X⟧` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_ringInverse_one_sub_X_pow {k : ℕ} (hk : 1 ≤ k) :
    HasNonnegCoeffs (Ring.inverse (1 - (X : R⟦X⟧) ^ k)) :=
  hasNonnegCoeffs_ringInverse_one_sub (constantCoeff_X_pow_eq_zero hk) inferInstance

private lemma hasNonnegCoeffs_ringInverse_qPochhammer {f q : R⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf : HasNonnegCoeffs f) (hq : HasNonnegCoeffs q) (m : ℕ) :
    HasNonnegCoeffs (Ring.inverse (QAnalogue.qPochhammer f q m)) := by
  induction m with
  | zero => rw [QAnalogue.qPochhammer_zero, Ring.inverse_one]; infer_instance
  | succ m ih =>
    have hfm0 : constantCoeff (f * q ^ m) = 0 := by rw [map_mul, hf0, zero_mul]
    rw [QAnalogue.qPochhammer_succ_right,
      Ring.inverse_mul (Or.inl (isUnit_qPochhammer_of_eq_zero hf0))]
    have hstep := hasNonnegCoeffs_ringInverse_one_sub hfm0 (inferInstance : HasNonnegCoeffs _)
    infer_instance

private lemma one_coeffLe_ringInverse_qPochhammer {f q : R⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf : HasNonnegCoeffs f) (hq : HasNonnegCoeffs q) (m : ℕ) :
    CoeffLe 1 (Ring.inverse (QAnalogue.qPochhammer f q m)) := by
  induction m with
  | zero => rw [QAnalogue.qPochhammer_zero, Ring.inverse_one]
  | succ m ih =>
    have hfm0 : constantCoeff (f * q ^ m) = 0 := by rw [map_mul, hf0, zero_mul]
    rw [QAnalogue.qPochhammer_succ_right,
      Ring.inverse_mul (Or.inl (isUnit_qPochhammer_of_eq_zero hf0))]
    have hstep := one_coeffLe_ringInverse_one_sub hfm0 (inferInstance : HasNonnegCoeffs _)
    have hpos := hasNonnegCoeffs_ringInverse_qPochhammer hf0 hf hq m
    simpa only [one_mul] using hstep.mul_of_nonneg ih inferInstance hpos

private lemma coeffLe_ringInverse_qPochhammer_of_le {f q : R⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf : HasNonnegCoeffs f) (hq : HasNonnegCoeffs q) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    CoeffLe (Ring.inverse (QAnalogue.qPochhammer f q m₁))
      (Ring.inverse (QAnalogue.qPochhammer f q m₂)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hf10 : constantCoeff (f * q ^ m₁) = 0 := by rw [map_mul, hf0, zero_mul]
  rw [QAnalogue.qPochhammer_add, Ring.inverse_mul (Or.inl (isUnit_qPochhammer_of_eq_zero hf0))]
  have htail := one_coeffLe_ringInverse_qPochhammer hf10 inferInstance hq r
  simpa only [one_mul] using
    htail.mul_right_of_nonneg (hasNonnegCoeffs_ringInverse_qPochhammer hf0 hf hq m₁)

/-- For $k \ge 1$, `Ring.inverse ((X ^ k; X ^ d)_m)` in `R⟦X⟧` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_ringInverse_qPochhammer_X_pow {k d m : ℕ} (hk : 1 ≤ k) :
    HasNonnegCoeffs (Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ k) (X ^ d) m)) :=
  hasNonnegCoeffs_ringInverse_qPochhammer (constantCoeff_X_pow_eq_zero hk) inferInstance
    inferInstance m

/-- For $k \ge 1$, `Ring.inverse ((X ^ k; X ^ d)_m) ⪰ 1` in `R⟦X⟧`. -/
theorem one_coeffLe_ringInverse_qPochhammer_X_pow {k d m : ℕ} (hk : 1 ≤ k) :
    CoeffLe 1 (Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ k) (X ^ d) m)) :=
  one_coeffLe_ringInverse_qPochhammer (constantCoeff_X_pow_eq_zero hk) inferInstance
    inferInstance m

/-- Length monotonicity `Ring.inverse ((X ^ k; X ^ d)_{m_2}) ⪰ Ring.inverse ((X ^ k; X ^ d)_{m_1})`
for $m_1 \le m_2$ and $k \ge 1$. -/
theorem coeffLe_ringInverse_qPochhammer_X_pow_of_le {m₁ m₂ k d : ℕ} (hm : m₁ ≤ m₂) (hk : 1 ≤ k) :
    CoeffLe (Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ k) (X ^ d) m₁))
      (Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ k) (X ^ d) m₂)) :=
  coeffLe_ringInverse_qPochhammer_of_le (constantCoeff_X_pow_eq_zero hk) inferInstance
    inferInstance hm

/-- Length monotonicity of `Ring.inverse ((X; X ^ d)_m)` in `R⟦X⟧` for $m_1 \le m_2$. -/
theorem coeffLe_ringInverse_qPochhammer_X_of_le {m₁ m₂ d : ℕ} (hm : m₁ ≤ m₂) :
    CoeffLe (Ring.inverse (QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ d) m₁))
      (Ring.inverse (QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ d) m₂)) :=
  coeffLe_ringInverse_qPochhammer_of_le constantCoeff_X inferInstance inferInstance hm

/-- The power series in `pos_identity_ringInverse` has nonnegative coefficients for $L \ge 2$. -/
theorem hasNonnegCoeffs_pos_identity_ringInverse {L : ℕ} (hL : 2 ≤ L) :
    HasNonnegCoeffs ((1 + (X : R⟦X⟧)) * (1 + X ^ 2) *
      ((1 - X ^ (2 * L - 2)) * Ring.inverse (1 - X ^ 2) +
        X ^ 3 * QAnalogue.qBinom (X ^ 2) (L - 1) 2) - X * QAnalogue.qBinom X (2 * L - 2) 2) := by
  rw [pos_identity_ringInverse hL, one_sub_two_mul_sub_two_ringInverse L]; infer_instance

/-- Finite product dominance `Ring.inverse ((X; X ^ 2)_{L - 1}) ⪰ (-X; X)_{2L - 2}` ($L \ge 2$). -/
theorem coeffLe_ringInverse_qPochhammer_odd {L : ℕ} (hL : 2 ≤ L) :
    CoeffLe (QAnalogue.qPochhammer (-X : R⟦X⟧) X (2 * L - 2))
      (Ring.inverse (QAnalogue.qPochhammer X (X ^ 2) (L - 1))) := by
  rw [ringInverse_qPochhammer_odd_eq hL]
  have htail := one_coeffLe_ringInverse_qPochhammer_X_pow (R := R) (d := 2) (m := L - 1)
    (by omega : 1 ≤ 2 * L)
  simpa only [mul_one] using htail.mul_left_of_nonneg
    (hasNonnegCoeffs_qPochhammer_neg (f := (X : R⟦X⟧)) (g := X) inferInstance inferInstance _)

/-- Strengthened coefficientwise $q$-series inequality over an ordered commutative ring `R`
(via `Ring.inverse`) for every integer $L \ge 2$. -/
theorem qSeries_hookTwo_strengthened_ring {L : ℕ} (hL : 2 ≤ L) :
    PowerSeries.CoeffLe
      ((PowerSeries.X : R⟦X⟧) * QAnalogue.qBinom PowerSeries.X (2 * L - 2) 2 *
        QAnalogue.qPochhammer (-PowerSeries.X ^ 3) PowerSeries.X (2 * L - 4))
      (Ring.inverse (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 2) (L - 1)) *
        ((1 - PowerSeries.X ^ (2 * L - 2)) * Ring.inverse (1 - PowerSeries.X ^ 2) +
          PowerSeries.X ^ 3 * QAnalogue.qBinom (PowerSeries.X ^ 2) (L - 1) 2)) := by
  set F : R⟦X⟧ := (1 - X ^ (2 * L - 2)) * Ring.inverse (1 - X ^ 2) +
    X ^ 3 * QAnalogue.qBinom (X ^ 2) (L - 1) 2
  have hF_nonneg : HasNonnegCoeffs F := by
    change HasNonnegCoeffs ((1 - X ^ (2 * L - 2)) * Ring.inverse (1 - X ^ 2) +
      X ^ 3 * QAnalogue.qBinom (X ^ 2) (L - 1) 2)
    rw [one_sub_two_mul_sub_two_ringInverse L]; infer_instance
  have hpos : CoeffLe (X * QAnalogue.qBinom X (2 * L - 2) 2) ((1 + X) * (1 + X ^ 2) * F) :=
    coeffLe_def.mpr (hasNonnegCoeffs_pos_identity_ringInverse hL)
  have hstep1 : CoeffLe
      (X * QAnalogue.qBinom X (2 * L - 2) 2 * QAnalogue.qPochhammer (-X ^ 3) X (2 * L - 4))
      (QAnalogue.qPochhammer (-X) X (2 * L - 2) * F) := by
    have hm := hpos.mul_right_of_nonneg (hasNonnegCoeffs_qPochhammer_neg (f := (X : R⟦X⟧) ^ 3)
      (g := X) inferInstance inferInstance (2 * L - 4))
    have hfac : (1 + (X : R⟦X⟧)) * (1 + X ^ 2) * F *
        QAnalogue.qPochhammer (-X ^ 3) X (2 * L - 4) =
          QAnalogue.qPochhammer (-X) X (2 * L - 2) * F := by
      rw [QAnalogue.qPochhammer_neg_two_sub_two (X : R⟦X⟧) hL]; ring
    rwa [hfac] at hm
  exact hstep1.trans ((coeffLe_ringInverse_qPochhammer_odd hL).mul_right_of_nonneg hF_nonneg)

/-- The Berkovich–Dhar coefficientwise inequality over an ordered commutative ring `R`
(via `Ring.inverse`) for every integer $L \ge 4$. -/
theorem berkovich_dhar_coeff_conjecture_ring {L : ℕ} (hL : 4 ≤ L) :
    PowerSeries.CoeffLe
      ((PowerSeries.X : R⟦X⟧) * QAnalogue.qBinom PowerSeries.X (L - 2) 2 *
        QAnalogue.qPochhammer (-PowerSeries.X ^ 3) PowerSeries.X (L - 4))
      (Ring.inverse (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 2) L) *
        ((1 - PowerSeries.X ^ (2 * L - 2)) * Ring.inverse (1 - PowerSeries.X ^ 2) +
          PowerSeries.X ^ 3 * QAnalogue.qBinom (PowerSeries.X ^ 2) (L - 2) 2)) := by
  have hmid := qSeries_hookTwo_strengthened_ring (R := R) (L := L - 1) (by omega : 2 ≤ L - 1)
  rw [show L - 1 - 1 = L - 2 by omega, show 2 * (L - 1) - 2 = 2 * L - 4 by omega,
    show 2 * (L - 1) - 4 = 2 * L - 6 by omega] at hmid
  have hbin := (coeffLe_qBinom_of_le (f := (X : R⟦X⟧)) (n := 2)
    (by omega : L - 2 ≤ 2 * L - 4)).mul_left_of_nonneg (inferInstance : HasNonnegCoeffs (X : R⟦X⟧))
  have hpoc := coeffLe_qPochhammer_neg_of_le (f := (X : R⟦X⟧) ^ 3) (g := X)
    inferInstance inferInstance (by omega : L - 4 ≤ 2 * L - 6)
  have hlow := hbin.mul_of_nonneg hpoc inferInstance
    (hasNonnegCoeffs_qPochhammer_neg (f := (X : R⟦X⟧) ^ 3) (g := X) inferInstance inferInstance _)
  have hinv_mono := coeffLe_ringInverse_qPochhammer_X_of_le (R := R) (d := 2) (by omega : L - 2 ≤ L)
  have hgeom1 : (1 - (X : R⟦X⟧) ^ (2 * L - 4)) * Ring.inverse (1 - X ^ 2) =
      QAnalogue.qInt (X ^ 2) (L - 2) := by
    simpa only [show 2 * (L - 1) - 2 = 2 * L - 4 by omega, show L - 1 - 1 = L - 2 by omega] using
      one_sub_two_mul_sub_two_ringInverse (R := R) (L - 1)
  have hgeom2 : (1 - (X : R⟦X⟧) ^ (2 * L - 2)) * Ring.inverse (1 - X ^ 2) =
      QAnalogue.qInt (X ^ 2) (L - 2) + X ^ (2 * L - 4) := by
    rw [one_sub_two_mul_sub_two_ringInverse L, show L - 1 = (L - 2) + 1 by omega,
      QAnalogue.qInt_succ, ← pow_mul, show 2 * (L - 2) = 2 * L - 4 by omega]
  have hsum_mono : CoeffLe
      ((1 - (X : R⟦X⟧) ^ (2 * L - 4)) * Ring.inverse (1 - X ^ 2) +
        X ^ 3 * QAnalogue.qBinom (X ^ 2) (L - 2) 2)
      ((1 - X ^ (2 * L - 2)) * Ring.inverse (1 - X ^ 2) +
        X ^ 3 * QAnalogue.qBinom (X ^ 2) (L - 2) 2) := by
    refine CoeffLe.add_right ?_ _; rw [coeffLe_def, hgeom1, hgeom2, add_sub_cancel_left]
    infer_instance
  have hsum_nonneg : HasNonnegCoeffs ((1 - (X : R⟦X⟧) ^ (2 * L - 2)) * Ring.inverse (1 - X ^ 2) +
      X ^ 3 * QAnalogue.qBinom (X ^ 2) (L - 2) 2) := by rw [hgeom2]; infer_instance
  have hinv_nonneg := hasNonnegCoeffs_ringInverse_qPochhammer (f := (X : R⟦X⟧)) (q := X ^ 2)
    constantCoeff_X inferInstance inferInstance (L - 2)
  exact (hlow.trans hmid).trans (hinv_mono.mul_of_nonneg hsum_mono hinv_nonneg hsum_nonneg)
end OrderedCommRing

section OrderedField
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- For $k \ge 1$, `(1 - X ^ k)⁻¹` in `K⟦X⟧` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_inv_one_sub_X_pow {k : ℕ} (hk : 1 ≤ k) :
    HasNonnegCoeffs ((1 - (X : K⟦X⟧) ^ k)⁻¹) := by
  rw [← ringInverse_eq_inv]; exact hasNonnegCoeffs_ringInverse_one_sub_X_pow hk

/-- For $k \ge 1$, `((X ^ k; X ^ d)_m)⁻¹` in `K⟦X⟧` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_inv_qPochhammer_X_pow {k d m : ℕ} (hk : 1 ≤ k) :
    HasNonnegCoeffs ((QAnalogue.qPochhammer ((X : K⟦X⟧) ^ k) (X ^ d) m)⁻¹) := by
  rw [← ringInverse_eq_inv]; exact hasNonnegCoeffs_ringInverse_qPochhammer_X_pow hk

/-- For $k \ge 1$, `((X ^ k; X ^ d)_m)⁻¹ ⪰ 1` in `K⟦X⟧`. -/
theorem one_coeffLe_inv_qPochhammer_X_pow {k d m : ℕ} (hk : 1 ≤ k) :
    CoeffLe 1 ((QAnalogue.qPochhammer ((X : K⟦X⟧) ^ k) (X ^ d) m)⁻¹) := by
  rw [← ringInverse_eq_inv]; exact one_coeffLe_ringInverse_qPochhammer_X_pow hk

/-- Length monotonicity `((X ^ k; X ^ d)_{m_2})⁻¹ ⪰ ((X ^ k; X ^ d)_{m_1})⁻¹` ($m_1 \le m_2$,
$k \ge 1$). -/
theorem coeffLe_inv_qPochhammer_X_pow_of_le {m₁ m₂ k d : ℕ} (hm : m₁ ≤ m₂) (hk : 1 ≤ k) :
    CoeffLe ((QAnalogue.qPochhammer ((X : K⟦X⟧) ^ k) (X ^ d) m₁)⁻¹)
      ((QAnalogue.qPochhammer ((X : K⟦X⟧) ^ k) (X ^ d) m₂)⁻¹) := by
  rw [← ringInverse_eq_inv, ← ringInverse_eq_inv]
  exact coeffLe_ringInverse_qPochhammer_X_pow_of_le hm hk

/-- Length monotonicity of `((X; X ^ d)_m)⁻¹` in `K⟦X⟧` for $m_1 \le m_2$. -/
theorem coeffLe_inv_qPochhammer_X_of_le {m₁ m₂ d : ℕ} (hm : m₁ ≤ m₂) :
    CoeffLe ((QAnalogue.qPochhammer (X : K⟦X⟧) (X ^ d) m₁)⁻¹)
      ((QAnalogue.qPochhammer (X : K⟦X⟧) (X ^ d) m₂)⁻¹) := by
  rw [← ringInverse_eq_inv, ← ringInverse_eq_inv]
  exact coeffLe_ringInverse_qPochhammer_X_of_le hm

/-- The power series in `pos_identity_inv` has nonnegative coefficients for $L \ge 2$. -/
theorem hasNonnegCoeffs_pos_identity_inv {L : ℕ} (hL : 2 ≤ L) :
    HasNonnegCoeffs ((1 + (X : K⟦X⟧)) * (1 + X ^ 2) *
      ((1 - X ^ (2 * L - 2)) * (1 - X ^ 2)⁻¹ + X ^ 3 * QAnalogue.qBinom (X ^ 2) (L - 1) 2) -
      X * QAnalogue.qBinom X (2 * L - 2) 2) := by
  simpa only [ringInverse_eq_inv] using hasNonnegCoeffs_pos_identity_ringInverse (R := K) hL

/-- Finite product dominance $(X; X^2)_{L - 1}^{-1} \succeq (-X; X)_{2L - 2}$ in `K⟦X⟧` ($L \ge 2$).
-/
theorem coeffLe_inv_qPochhammer_odd {L : ℕ} (hL : 2 ≤ L) :
    CoeffLe (QAnalogue.qPochhammer (-X : K⟦X⟧) X (2 * L - 2))
      ((QAnalogue.qPochhammer X (X ^ 2) (L - 1))⁻¹) := by
  simpa only [ringInverse_eq_inv] using coeffLe_ringInverse_qPochhammer_odd (R := K) hL

/-- Rong Chen's strengthened coefficientwise $q$-series inequality over an ordered field `K` for
$L \ge 2$. -/
theorem qSeries_hookTwo_strengthened {L : ℕ} (hL : 2 ≤ L) :
    PowerSeries.CoeffLe
      ((PowerSeries.X : K⟦X⟧) * QAnalogue.qBinom PowerSeries.X (2 * L - 2) 2 *
        QAnalogue.qPochhammer (-PowerSeries.X ^ 3) PowerSeries.X (2 * L - 4))
      ((QAnalogue.qPochhammer (PowerSeries.X : K⟦X⟧) (PowerSeries.X ^ 2) (L - 1))⁻¹ *
        ((1 - PowerSeries.X ^ (2 * L - 2)) * (1 - PowerSeries.X ^ 2)⁻¹ +
          PowerSeries.X ^ 3 * QAnalogue.qBinom (PowerSeries.X ^ 2) (L - 1) 2)) := by
  simpa only [ringInverse_eq_inv] using qSeries_hookTwo_strengthened_ring (R := K) hL

/-- Proof of the Berkovich–Dhar coefficientwise conjecture over an ordered field `K` ($L \ge 4$). -/
theorem berkovich_dhar_coeff_conjecture {L : ℕ} (hL : 4 ≤ L) :
    PowerSeries.CoeffLe
      ((PowerSeries.X : K⟦X⟧) * QAnalogue.qBinom PowerSeries.X (L - 2) 2 *
        QAnalogue.qPochhammer (-PowerSeries.X ^ 3) PowerSeries.X (L - 4))
      ((QAnalogue.qPochhammer (PowerSeries.X : K⟦X⟧) (PowerSeries.X ^ 2) L)⁻¹ *
        ((1 - PowerSeries.X ^ (2 * L - 2)) * (1 - PowerSeries.X ^ 2)⁻¹ +
          PowerSeries.X ^ 3 * QAnalogue.qBinom (PowerSeries.X ^ 2) (L - 2) 2)) := by
  simpa only [ringInverse_eq_inv] using berkovich_dhar_coeff_conjecture_ring (R := K) hL
end OrderedField

/-! ### Mixed-Term Geometric Summation Identities and Nonnegativity -/

/-- Generating series $\sum_{2 \le i < j \le L} (X^{2i + 4j - 3} + X^{4i + 2j - 3}) \in R⟦X⟧$ of
the mixed odd-hook pair terms. -/
noncomputable def mixedOddHookSum {R : Type*} [Semiring R] (L : ℕ) : R⟦X⟧ :=
  ∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L,
    (X ^ (2 * i + 4 * j - 3) + X ^ (4 * i + 2 * j - 3))

theorem mixedOddHookSum_def {R : Type*} [Semiring R] (L : ℕ) :
    (mixedOddHookSum L : R⟦X⟧) =
      ∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L,
        (X ^ (2 * i + 4 * j - 3) + X ^ (4 * i + 2 * j - 3)) := by delta mixedOddHookSum; rfl

@[simp, grind =]
theorem map_mixedOddHookSum {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (L : ℕ) :
    (mixedOddHookSum L : R⟦X⟧).map φ = mixedOddHookSum L := by simp [mixedOddHookSum_def]

/-- `mixedOddHookSum L` has nonnegative coefficients over any ordered semiring. -/
instance instHasNonnegCoeffsMixedOddHookSum {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] (L : ℕ) : HasNonnegCoeffs (mixedOddHookSum L : R⟦X⟧) := by
  rw [mixedOddHookSum_def]
  exact hasNonnegCoeffs_sum _ fun _ _ ↦ hasNonnegCoeffs_sum _ fun _ _ ↦ inferInstance

/-- Named nonnegativity theorem for `mixedOddHookSum L` over any ordered semiring. -/
theorem hasNonnegCoeffs_mixedOddHookSum {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] (L : ℕ) : HasNonnegCoeffs (mixedOddHookSum L : R⟦X⟧) := inferInstance

section MixedCommRing
variable {R : Type*} [CommRing R]

/-- Evaluation `mixedOddHookSum L = X ^ 9 * ([L - 1]_{X^2} [L - 1]_{X^4} - [L - 1]_{X^6})`
($L \ge 2$). -/
theorem mixedOddHookSum_eq_qInt_sub {L : ℕ} (hL : 2 ≤ L) :
    (mixedOddHookSum L : R⟦X⟧) =
      X ^ 9 * (QAnalogue.qInt (X ^ 2) (L - 1) * QAnalogue.qInt (X ^ 4) (L - 1) -
        QAnalogue.qInt (X ^ 6) (L - 1)) := by
  rw [mixedOddHookSum_def]; exact QAnalogue.qInt_mixed_geom_sum (X : R⟦X⟧) hL

/-- First closed-form geometric summation identity for `mixedOddHookSum L` in `R⟦X⟧` ($L \ge 2$). -/
theorem mixedOddHookSum_eq_geom_sub_ring {L : ℕ} (hL : 2 ≤ L) :
    (mixedOddHookSum L : R⟦X⟧) =
      X ^ 9 * ((1 - X ^ (2 * L - 2)) * (1 - X ^ (4 * L - 4)) *
        Ring.inverse ((1 - X ^ 2) * (1 - X ^ 4)) -
        (1 - X ^ (6 * L - 6)) * Ring.inverse (1 - X ^ 6)) := by
  have hg2 := one_sub_two_mul_sub_two_ringInverse (R := R) L
  have hg4 : (1 - (X : R⟦X⟧) ^ (4 * L - 4)) * Ring.inverse (1 - X ^ 4) =
      QAnalogue.qInt (X ^ 4) (L - 1) := by
    rw [show 4 * L - 4 = 4 * (L - 1) by omega]; exact one_sub_X_pow_mul_ringInverse (by decide)
  have hg6 : (1 - (X : R⟦X⟧) ^ (6 * L - 6)) * Ring.inverse (1 - X ^ 6) =
      QAnalogue.qInt (X ^ 6) (L - 1) := by
    rw [show 6 * L - 6 = 6 * (L - 1) by omega]; exact one_sub_X_pow_mul_ringInverse (by decide)
  have hu2 : IsUnit (1 - (X : R⟦X⟧) ^ 2) := isUnit_one_sub_X_pow (by decide : 1 ≤ 2)
  rw [mixedOddHookSum_eq_qInt_sub hL, ← hg2, ← hg4, ← hg6, Ring.inverse_mul (Or.inl hu2)]; ring

/-- Second closed-form $\binom{L}{3}_{X^2}$ identity for `mixedOddHookSum L` in `R⟦X⟧` ($L \ge 2$).
-/
theorem mixedOddHookSum_eq_qBinom_three_ring {L : ℕ} (hL : 2 ≤ L) :
    (mixedOddHookSum L : R⟦X⟧) =
      X ^ 11 * (1 - X ^ 2) * Ring.inverse (1 - X ^ (2 * L)) *
        QAnalogue.qBinom (X ^ 2) L 3 *
        ((1 + X ^ 2) * (1 + X ^ (2 * L - 2)) + X ^ 2 + X ^ (2 * L - 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  set u : R⟦X⟧ := X ^ 2
  have hu1 : IsUnit (1 - u) := isUnit_one_sub_X_pow (by decide : 1 ≤ 2)
  have hu2 : IsUnit (1 - u ^ 2) := by
    simpa only [u, ← pow_mul] using isUnit_one_sub_X_pow (R := R) (by decide : 1 ≤ 4)
  have hu3 : IsUnit (1 - u ^ 3) := by
    simpa only [u, ← pow_mul] using isUnit_one_sub_X_pow (R := R) (by decide : 1 ≤ 6)
  have huL : IsUnit (1 - u ^ (2 + k)) := by
    simpa only [u, ← pow_mul] using isUnit_one_sub_X_pow (R := R) (by omega : 1 ≤ 2 * (2 + k))
  refine ((hu1.mul hu2).mul hu3).mul_left_inj.mp ?_
  have hlhs : (mixedOddHookSum (2 + k) : R⟦X⟧) * ((1 - u) * (1 - u ^ 2) * (1 - u ^ 3)) =
      X ^ 9 * ((1 - u ^ (k + 1)) * (1 - (u ^ 2) ^ (k + 1)) * (1 - u ^ 3) -
        (1 - (u ^ 3) ^ (k + 1)) * (1 - u) * (1 - u ^ 2)) := by
    rw [mixedOddHookSum_eq_qInt_sub (Nat.le_add_right 2 k), show 2 + k - 1 = k + 1 by omega,
      show (X : R⟦X⟧) ^ 2 = u from rfl, show (X : R⟦X⟧) ^ 4 = u ^ 2 by simp only [u]; ring,
      show (X : R⟦X⟧) ^ 6 = u ^ 3 by simp only [u]; ring]
    trans X ^ 9 * (((1 - u) * QAnalogue.qInt u (k + 1)) *
        ((1 - u ^ 2) * QAnalogue.qInt (u ^ 2) (k + 1)) * (1 - u ^ 3) -
        ((1 - u ^ 3) * QAnalogue.qInt (u ^ 3) (k + 1)) * (1 - u) * (1 - u ^ 2))
    · ring
    · rw [QAnalogue.one_sub_mul_qInt, QAnalogue.one_sub_mul_qInt, QAnalogue.one_sub_mul_qInt]
  have hclear := QAnalogue.qBinom_three_mul_one_sub u (Nat.le_add_right 2 k)
  rw [show 2 + k - 1 = k + 1 by omega, show 2 + k - 2 = k by omega] at hclear
  have hrhs : X ^ 11 * (1 - (X : R⟦X⟧) ^ 2) * Ring.inverse (1 - X ^ (2 * (2 + k))) *
        QAnalogue.qBinom (X ^ 2) (2 + k) 3 *
        ((1 + X ^ 2) * (1 + X ^ (2 * (2 + k) - 2)) + X ^ 2 + X ^ (2 * (2 + k) - 2)) *
        ((1 - u) * (1 - u ^ 2) * (1 - u ^ 3)) =
      X ^ 9 * u * (1 - u) * ((1 - u ^ (k + 1)) * (1 - u ^ k)) *
        ((1 + u) * (1 + u ^ (k + 1)) + u + u ^ (k + 1)) := by
    rw [show (X : R⟦X⟧) ^ (2 * (2 + k)) = u ^ (2 + k) by simp only [u, ← pow_mul],
      show (X : R⟦X⟧) ^ (2 * (2 + k) - 2) = u ^ (k + 1) by simp only [u, ← pow_mul]; congr 1; omega,
      show (X : R⟦X⟧) ^ 2 = u from rfl, show (X : R⟦X⟧) ^ 11 = X ^ 9 * u by simp only [u]; ring]
    trans X ^ 9 * u * (1 - u) * ((QAnalogue.qBinom u (2 + k) 3 * (1 - u) * (1 - u ^ 2) *
        (1 - u ^ 3)) * Ring.inverse (1 - u ^ (2 + k))) *
        ((1 + u) * (1 + u ^ (k + 1)) + u + u ^ (k + 1))
    · ring
    · rw [hclear]
      trans X ^ 9 * u * (1 - u) * (((1 - u ^ (k + 1)) * (1 - u ^ k)) *
          ((1 - u ^ (2 + k)) * Ring.inverse (1 - u ^ (2 + k)))) *
          ((1 + u) * (1 + u ^ (k + 1)) + u + u ^ (k + 1))
      · ring
      · rw [Ring.mul_inverse_cancel _ huL, mul_one]
  rw [hlhs, hrhs, pow_right_comm u 2 (k + 1), pow_right_comm u 3 (k + 1), pow_succ' u k]; ring
end MixedCommRing

/-- First closed-form geometric summation identity for `mixedOddHookSum L` over a field `K`
($L \ge 2$). -/
theorem mixedOddHookSum_eq_geom_sub {K : Type*} [Field K] {L : ℕ} (hL : 2 ≤ L) :
    (mixedOddHookSum L : K⟦X⟧) =
      X ^ 9 * ((1 - X ^ (2 * L - 2)) * (1 - X ^ (4 * L - 4)) *
        ((1 - X ^ 2) * (1 - X ^ 4))⁻¹ -
        (1 - X ^ (6 * L - 6)) * (1 - X ^ 6)⁻¹) := by
  simpa only [ringInverse_eq_inv] using mixedOddHookSum_eq_geom_sub_ring (R := K) hL

/-- Second closed-form $\binom{L}{3}_{X^2}$ identity for `mixedOddHookSum L` over a field `K`
($L \ge 2$). -/
theorem mixedOddHookSum_eq_qBinom_three {K : Type*} [Field K] {L : ℕ} (hL : 2 ≤ L) :
    (mixedOddHookSum L : K⟦X⟧) =
      X ^ 11 * (1 - X ^ 2) * (1 - X ^ (2 * L))⁻¹ *
        QAnalogue.qBinom (X ^ 2) L 3 *
        ((1 + X ^ 2) * (1 + X ^ (2 * L - 2)) + X ^ 2 + X ^ (2 * L - 2)) := by
  simpa only [ringInverse_eq_inv] using mixedOddHookSum_eq_qBinom_three_ring (R := K) hL

/-- Nonnegativity of the closed-form $\binom{L}{3}_{X^2}$ expression over an ordered field `K`
($L \ge 2$). -/
theorem hasNonnegCoeffs_mixedOddHookSum_qBinom_three {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {L : ℕ} (hL : 2 ≤ L) :
    HasNonnegCoeffs ((X : K⟦X⟧) ^ 11 * (1 - X ^ 2) * (1 - X ^ (2 * L))⁻¹ *
      QAnalogue.qBinom (X ^ 2) L 3 *
      ((1 + X ^ 2) * (1 + X ^ (2 * L - 2)) + X ^ 2 + X ^ (2 * L - 2))) := by
  rw [← mixedOddHookSum_eq_qBinom_three hL]; infer_instance

/-- Nonnegativity of the closed-form geometric difference expression over an ordered field `K`
($L \ge 2$). -/
theorem hasNonnegCoeffs_mixedOddHookSum_geom_sub {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {L : ℕ} (hL : 2 ≤ L) :
    HasNonnegCoeffs ((X : K⟦X⟧) ^ 9 * ((1 - X ^ (2 * L - 2)) * (1 - X ^ (4 * L - 4)) *
      ((1 - X ^ 2) * (1 - X ^ 4))⁻¹ - (1 - X ^ (6 * L - 6)) * (1 - X ^ 6)⁻¹)) := by
  rw [← mixedOddHookSum_eq_geom_sub hL]; infer_instance

/-! ### Benchmark Witnesses -/

/-- Positive benchmark check: $1 + X \succeq X$ in $\mathbb{Z}[\![X]\!]$. -/
theorem coeffLe_X_one_add_X : CoeffLe (X : ℤ⟦X⟧) (1 + X) := by
  rw [coeffLe_def, add_sub_cancel_right]; infer_instance

/-- Negative benchmark check: $1 \not\succeq X$ in $\mathbb{Z}[\![X]\!]$. -/
theorem not_coeffLe_X_one : ¬ CoeffLe (X : ℤ⟦X⟧) 1 := by
  rw [coeffLe_iff]; intro h; have h1 := h 1; simp at h1

end PowerSeries
