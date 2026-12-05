module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Power series for roots of a
   trinomial and Kummer-like identities for higher order hypergeometric series",
   arXiv:2606.23750, https://arxiv.org/abs/2606.23750. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.BigOperators.Fin

/-!
# Core multinomial and majorant-series engine for trinomial roots

This module provides the paper-faithful formal power-series and analytic majorant machinery used
in Sections 3, 4, and Appendix C of S. R. Mane's trinomial-root paper (`arXiv:2606.23750`):

1. Truncated polynomials `truncPoly a k` and the multinomial partition representation
   `multinomialPartitionSum a n k` matching the paper's `M_k`, proved equal to the `X^k`
   coefficient of `(truncPoly a k)^n` (`multinomialPartitionSum_eq_coeff`), together with the
   coefficient splitting `coeff_pow_eq_nsmul_add_tail`.
2. The universal formal implicit-equation residual `implicitResidual n c₁ c₂ d₁ d₂ T` and its
   exact coefficientwise recurrence characterization (`implicitResidual_eq_zero_iff`).
3. A positive-coefficient majorant sequence `Mseq`, coefficient comparison (`abs_coeff_le_Mseq`),
   partial-sum boundedness (`sum_Mseq_mul_pow_le`), open-disc analyticity via
   `TauCeti.RingTheory.PowerSeries.OpenDisc`, and real/complex evaluation identities
   (`evalAt_implicit_eq_zero_real`, `evalAt_implicit_eq_zero_complex`).

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_23750

open scoped BigOperators Nat PowerSeries

section MultinomialExpansion

/-- Truncated polynomial `∑ m ∈ Finset.range k, C (a m) * X ^ m` of degree `< k`. -/
noncomputable def truncPoly {R : Type*} [Semiring R] (a : ℕ → R) (k : ℕ) : Polynomial R :=
  ∑ m ∈ Finset.range k, Polynomial.C (a m) * Polynomial.X ^ m

/-- Defining formula for `truncPoly`. -/
theorem truncPoly_def {R : Type*} [Semiring R] (a : ℕ → R) (k : ℕ) :
    truncPoly a k = ∑ m ∈ Finset.range k, Polynomial.C (a m) * Polynomial.X ^ m := by
  rfl

/-- Coefficient of `X ^ m` in `truncPoly a k`. -/
@[simp]
theorem coeff_truncPoly {R : Type*} [Semiring R] (a : ℕ → R) (k m : ℕ) :
    (truncPoly a k).coeff m = if m < k then a m else 0 := by
  rw [truncPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m < k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), Finset.sum_eq_single m]
    · simp
    · intro j _ hj
      exact ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hj)
    · intro hmem
      exact absurd (Finset.mem_range.mpr hm) hmem
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), Finset.sum_eq_zero]
    intro j hj
    exact ite_eq_right_iff.mpr (fun heq ↦ absurd (heq ▸ Finset.mem_range.mp hj) hm)

/-- Evaluation of `truncPoly a k` at `x`. -/
@[simp]
theorem truncPoly_apply {R : Type*} [Semiring R] (a : ℕ → R) (k : ℕ) (x : R) :
    (truncPoly a k).eval x = ∑ m ∈ Finset.range k, a m * x ^ m := by
  let ev : Polynomial R →+ R :=
    ⟨⟨fun p ↦ p.eval x, Polynomial.eval_zero⟩, fun _ _ ↦ Polynomial.eval_add⟩
  change ev (truncPoly a k) = _
  rw [truncPoly_def, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [ev]

/-- At `k = 0`, `truncPoly a 0` is zero. -/
theorem truncPoly_zero {R : Type*} [Semiring R] (a : ℕ → R) :
    truncPoly a 0 = 0 := by
  simp [truncPoly_def]

/-- At `k = 1`, `truncPoly a 1` is the constant polynomial `C (a 0)`. -/
theorem truncPoly_one {R : Type*} [Semiring R] (a : ℕ → R) :
    truncPoly a 1 = Polynomial.C (a 0) := by
  simp [truncPoly_def]

/-- Recurrence step for `truncPoly` when increasing `k` by `1`. -/
theorem truncPoly_add_one {R : Type*} [Semiring R] (a : ℕ → R) (k : ℕ) :
    truncPoly a (k + 1) = truncPoly a k + Polynomial.C (a k) * Polynomial.X ^ k := by
  rw [truncPoly_def, truncPoly_def, Finset.sum_range_succ]

/-- Congruence of `truncPoly` on the range `< k`. -/
theorem truncPoly_congr {R : Type*} [Semiring R] {a b : ℕ → R} {k : ℕ}
    (h : ∀ m < k, a m = b m) : truncPoly a k = truncPoly b k := by
  rw [truncPoly_def, truncPoly_def]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [h m (Finset.mem_range.mp hm)]

/-- The `[X ^ k]` coefficient of `(truncPoly a k) ^ n`. -/
noncomputable def multinomialTermCoeff {R : Type*} [Semiring R]
    (a : ℕ → R) (n k : ℕ) : R :=
  ((truncPoly a k) ^ n).coeff k

/-- Defining formula for `multinomialTermCoeff`. -/
theorem multinomialTermCoeff_def {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) :
    multinomialTermCoeff a n = fun k ↦ ((truncPoly a k) ^ n).coeff k := by
  rfl

/-- Application lemma for `multinomialTermCoeff`. -/
@[simp]
theorem multinomialTermCoeff_apply {R : Type*} [Semiring R] (a : ℕ → R) (n k : ℕ) :
    multinomialTermCoeff a n k = ((truncPoly a k) ^ n).coeff k := by
  rfl

/-- Congruence of `multinomialTermCoeff` on indices `< k`. -/
theorem multinomialTermCoeff_congr {R : Type*} [Semiring R] {a b : ℕ → R} {n k : ℕ}
    (h : ∀ m < k, a m = b m) : multinomialTermCoeff a n k = multinomialTermCoeff b n k := by
  simp [truncPoly_congr h]

/-- The tail multinomial coefficient `M_k` of `(1 + ∑_{m≥1} a_m X^m)^n`, zero for `k ≤ 1` and
equal to `((truncPoly a k) ^ n).coeff k` for `k ≥ 2`. -/
noncomputable def tailPowerCoeff {R : Type*} [Semiring R] (a : ℕ → R) (n k : ℕ) : R :=
  if k ≤ 1 then 0 else ((truncPoly a k) ^ n).coeff k

/-- Defining formula for `tailPowerCoeff`. -/
theorem tailPowerCoeff_def {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) :
    tailPowerCoeff a n = fun k ↦ if k ≤ 1 then 0 else ((truncPoly a k) ^ n).coeff k := by
  rfl

/-- Application lemma for `tailPowerCoeff`. -/
@[simp]
theorem tailPowerCoeff_apply {R : Type*} [Semiring R] (a : ℕ → R) (n k : ℕ) :
    tailPowerCoeff a n k = if k ≤ 1 then 0 else ((truncPoly a k) ^ n).coeff k := by
  rfl

/-- `tailPowerCoeff` vanishes at `k = 0`. -/
theorem tailPowerCoeff_zero {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) :
    tailPowerCoeff a n 0 = 0 := by
  simp

/-- `tailPowerCoeff` vanishes at `k = 1`. -/
theorem tailPowerCoeff_one {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) :
    tailPowerCoeff a n 1 = 0 := by
  simp

/-- For `k ≥ 2`, `tailPowerCoeff a n k` equals `((truncPoly a k) ^ n).coeff k`. -/
theorem tailPowerCoeff_of_two_le {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) {k : ℕ}
    (hk : 2 ≤ k) : tailPowerCoeff a n k = ((truncPoly a k) ^ n).coeff k := by
  rw [tailPowerCoeff_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

/-- Congruence of `tailPowerCoeff` on indices `< k`. -/
theorem tailPowerCoeff_congr {R : Type*} [Semiring R] {a b : ℕ → R} {n k : ℕ}
    (h : ∀ m < k, a m = b m) : tailPowerCoeff a n k = tailPowerCoeff b n k := by
  simp [truncPoly_congr h]

/-- Index set of weighted partitions `(j₁, …, j_{k-1})` with `∑ i, (i + 1) * j_i = k` and
`∑ i, j_i ≤ n`. -/
def weightedPartitions (n k : ℕ) : Finset (Fin (k - 1) → ℕ) :=
  (Fintype.piFinset fun (_ : Fin (k - 1)) ↦ Finset.range (k + 1)).filter fun j ↦
    ∑ i, (i.1 + 1) * j i = k ∧ ∑ i, j i ≤ n

/-- Defining formula for `weightedPartitions`. -/
theorem weightedPartitions_def (n k : ℕ) :
    weightedPartitions n k =
      (Fintype.piFinset fun (_ : Fin (k - 1)) ↦ Finset.range (k + 1)).filter fun j ↦
        ∑ i, (i.1 + 1) * j i = k ∧ ∑ i, j i ≤ n := by
  rfl

/-- Membership characterization for `weightedPartitions`. -/
@[simp]
theorem mem_weightedPartitions {n k : ℕ} {j : Fin (k - 1) → ℕ} :
    j ∈ weightedPartitions n k ↔ ∑ i, (i.1 + 1) * j i = k ∧ ∑ i, j i ≤ n := by
  rw [weightedPartitions_def, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨hsum, hle⟩
    refine ⟨fun i ↦ Finset.mem_range.mpr ?_, hsum, hle⟩
    have hterm : j i ≤ (i.1 + 1) * j i := Nat.le_mul_of_pos_left (j i) (Nat.succ_pos i.1)
    have hpart : (i.1 + 1) * j i ≤ ∑ m, (m.1 + 1) * j m :=
      Finset.single_le_sum (fun m _ ↦ Nat.zero_le ((m.1 + 1) * j m)) (Finset.mem_univ i)
    omega

/-- Explicit multinomial sum formula for `M_k` from the paper:
`∑_{j ∈ weightedPartitions n k} (n! / ((∏ j_i!) (n - ∑ j_i)!)) • ∏ a_{i+1}^{j_i}`. -/
def multinomialPartitionSum {R : Type*} [CommSemiring R] (a : ℕ → R) (n k : ℕ) : R :=
  ∑ j ∈ weightedPartitions n k,
    (n ! / ((∏ i, (j i)!) * (n - ∑ i, j i)!)) • ∏ i, a (i.1 + 1) ^ j i

/-- Defining formula for `multinomialPartitionSum`. -/
theorem multinomialPartitionSum_def {R : Type*} [CommSemiring R] (a : ℕ → R) (n : ℕ) :
    multinomialPartitionSum a n = fun k ↦
      ∑ j ∈ weightedPartitions n k,
        (n ! / ((∏ i, (j i)!) * (n - ∑ i, j i)!)) • ∏ i, a (i.1 + 1) ^ j i := by
  rfl

/-- Application lemma for `multinomialPartitionSum`. -/
@[simp]
theorem multinomialPartitionSum_apply {R : Type*} [CommSemiring R]
    (a : ℕ → R) (n k : ℕ) :
    multinomialPartitionSum a n k =
      ∑ j ∈ weightedPartitions n k,
        (n ! / ((∏ i, (j i)!) * (n - ∑ i, j i)!)) • ∏ i, a (i.1 + 1) ^ j i := by
  rfl

/-- Equivalence between the paper's multinomial partition sum and `((truncPoly a k) ^ n).coeff k`
for all `k ≥ 1` when `a 0 = 1`. -/
theorem multinomialPartitionSum_eq_coeff {R : Type*} [CommSemiring R]
    {a : ℕ → R} (ha0 : a 0 = 1) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    multinomialPartitionSum a n k = ((truncPoly a k) ^ n).coeff k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have htrunc :
      truncPoly a (k' + 1) =
        ∑ m : Fin (k' + 1), Polynomial.C (a m.1) * Polynomial.X ^ m.1 := by
    rw [truncPoly_def, ← Fin.sum_univ_eq_sum_range]
  rw [htrunc, Finset.sum_pow_eq_sum_piAntidiag, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hterm :
      ∀ c : Fin (k' + 1) → ℕ,
        ((Nat.multinomial Finset.univ c : Polynomial R) *
            ∏ m : Fin (k' + 1), (Polynomial.C (a m.1) * Polynomial.X ^ m.1) ^ c m).coeff
            (k' + 1) =
          if ∑ m : Fin (k' + 1), m.1 * c m = k' + 1 then
            (Nat.multinomial Finset.univ c) • ∏ m : Fin (k' + 1), a m.1 ^ c m
          else 0 := by
    intro c
    have hprod :
        ∏ m : Fin (k' + 1), (Polynomial.C (a m.1) * Polynomial.X ^ m.1) ^ c m =
          Polynomial.C (∏ m : Fin (k' + 1), a m.1 ^ c m) *
            Polynomial.X ^ (∑ m : Fin (k' + 1), m.1 * c m) := by
      simp_rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, Finset.prod_mul_distrib,
        ← map_prod Polynomial.C, Finset.prod_pow_eq_pow_sum]
    rw [hprod, ← Polynomial.C_eq_natCast, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul_X_pow]
    simp only [nsmul_eq_mul, eq_comm (a := k' + 1)]
  simp_rw [hterm]
  rw [← Finset.sum_filter, multinomialPartitionSum_apply]
  refine Finset.sum_bij' (fun j _ ↦ Fin.cons (n - ∑ i, j i) j)
    (fun c _ ↦ fun i ↦ c i.succ) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_weightedPartitions] at hj
    simp only [Nat.add_one_sub_one] at hj
    rw [Finset.mem_filter, Finset.mem_piAntidiag]
    refine ⟨⟨?_, fun m _ ↦ Finset.mem_univ m⟩, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp [Nat.sub_add_cancel hj.2]
    · rw [Fin.sum_univ_succ]
      simpa using hj.1
  · intro c hc
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at hc
    rw [mem_weightedPartitions]
    simp only [Nat.add_one_sub_one]
    have hsum : c 0 + ∑ i : Fin k', c i.succ = n := by
      simpa [Fin.sum_univ_succ] using hc.1.1
    refine ⟨?_, by omega⟩
    have hwt : ∑ i : Fin k', (i.1 + 1) * c i.succ = ∑ m : Fin (k' + 1), m.1 * c m := by
      rw [Fin.sum_univ_succ]
      simp
    exact hwt.trans hc.2
  · intro j _
    ext i
    simp
  · intro c hc
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at hc
    have hsum : c 0 + ∑ i : Fin k', c i.succ = n := by
      simpa [Fin.sum_univ_succ] using hc.1.1
    ext m
    refine Fin.cases ?_ (fun i ↦ by simp) m
    simp [show n - ∑ i : Fin k', c i.succ = c 0 by omega]
  · intro j hj
    rw [mem_weightedPartitions] at hj
    simp only [Nat.add_one_sub_one] at hj
    refine congrArg₂ (· • ·) ?_ ?_
    · rw [Nat.multinomial]
      have hsum :
          ∑ m : Fin (k' + 1), (Fin.cons (n - ∑ i, j i) j : Fin (k' + 1) → ℕ) m = n := by
        rw [Fin.sum_univ_succ]
        simp [Nat.sub_add_cancel hj.2]
      have hprod :
          ∏ m : Fin (k' + 1), ((Fin.cons (n - ∑ i, j i) j : Fin (k' + 1) → ℕ) m)! =
            (∏ i : Fin k', (j i)!) * (n - ∑ i, j i)! := by
        rw [Fin.prod_univ_succ, mul_comm]
        simp
      rw [hsum, hprod]
      rfl
    · rw [Fin.prod_univ_succ]
      simp [ha0]

/-- For `k ≥ 2`, `multinomialPartitionSum a n k` agrees with `tailPowerCoeff a n k`. -/
theorem multinomialPartitionSum_eq_tailPowerCoeff {R : Type*} [CommSemiring R]
    {a : ℕ → R} (ha0 : a 0 = 1) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    multinomialPartitionSum a n k = tailPowerCoeff a n k := by
  rw [multinomialPartitionSum_eq_coeff ha0 n hk, tailPowerCoeff_apply]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (le_refl 1) h), truncPoly_one, ← Polynomial.C_pow,
      Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

/-- Coefficient splitting for powers of a formal series `G` with constant term `1`:
for all `k ≥ 1`, `(G ^ n).coeff k = n * G.coeff k + tailPowerCoeff (coeff · G) n k`. -/
theorem coeff_pow_eq_nsmul_add_tail {R : Type*} [CommSemiring R] {G : R⟦X⟧}
    (hG : PowerSeries.constantCoeff G = 1) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff k (G ^ n) =
      (n : R) * PowerSeries.coeff k G +
        tailPowerCoeff (fun m ↦ PowerSeries.coeff m G) n k := by
  let a : ℕ → R := fun m ↦ PowerSeries.coeff m G
  let P : R⟦X⟧ := (truncPoly a k : Polynomial R)
  let H : R⟦X⟧ := PowerSeries.mk fun m ↦ a (m + k)
  have hGsplit : G = P + PowerSeries.X ^ k * H := by
    ext m
    rw [map_add, Polynomial.coeff_coe, coeff_truncPoly]
    by_cases hm : m < k
    · have hzero : PowerSeries.coeff m (PowerSeries.X ^ k * H) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hm))
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), hzero, add_zero]
    · have hmle : k ≤ m := not_lt.mp hm
      have hval : PowerSeries.coeff m (PowerSeries.X ^ k * H) = a m := by
        rw [PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd hmle h),
          PowerSeries.coeff_mk, Nat.sub_add_cancel hmle]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), zero_add, hval]
  have ha0 : a 0 = 1 := by simpa [a] using hG
  have hcP : PowerSeries.constantCoeff P = 1 := by
    rw [Polynomial.constantCoeff_coe, coeff_truncPoly,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_of_lt_of_le Nat.zero_lt_one hk) h), ha0]
  have hcH : PowerSeries.constantCoeff H = a k := by
    simp [H]
  have hcoeff0 : PowerSeries.coeff k (P ^ n) = tailPowerCoeff a n k := by
    rw [← Polynomial.coe_pow, Polynomial.coeff_coe, tailPowerCoeff_apply]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (le_refl 1) h), truncPoly_one, ← Polynomial.C_pow,
        Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, Nat.cast_zero, zero_mul, zero_add]
    have hcoeff1 : (1 : R⟦X⟧).coeff k = 0 := by
      rw [PowerSeries.coeff_one]
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))
    rw [hcoeff1, tailPowerCoeff_apply]
    split_ifs
    · rfl
    · rw [pow_zero, Polynomial.coeff_one]
      exact (ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))).symm
  · conv_lhs => rw [hGsplit, add_comm P (PowerSeries.X ^ k * H), add_pow, map_sum]
    have hterm :
        ∀ j ∈ Finset.range (n + 1),
          PowerSeries.coeff k
              ((PowerSeries.X ^ k * H) ^ j * P ^ (n - j) * ((n.choose j : ℕ) : R⟦X⟧)) =
            if j = 0 then tailPowerCoeff a n k
            else if j = 1 then (n : R) * a k
            else 0 := by
      intro j _
      by_cases hj0 : j = 0
      · subst hj0
        simp [hcoeff0]
      · by_cases hj1 : j = 1
        · subst hj1
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), pow_one, Nat.choose_one_right,
            mul_comm _ ((n : ℕ) : R⟦X⟧), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_assoc,
            show PowerSeries.coeff k (PowerSeries.X ^ k * (H * P ^ (n - 1))) =
                PowerSeries.constantCoeff (H * P ^ (n - 1)) by
              simp [PowerSeries.coeff_X_pow_mul'],
            map_mul, map_pow, hcP, one_pow, mul_one, hcH]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hj1), mul_pow, ← pow_mul,
            mul_comm _ (((n.choose j : ℕ) : R⟦X⟧)), ← nsmul_eq_mul, map_nsmul,
            mul_assoc (PowerSeries.X ^ (k * j)), PowerSeries.coeff_X_pow_mul']
          have hlt : k < k * j := lt_mul_of_one_lt_right hk (by omega)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hlt)), smul_zero]
    rw [Finset.sum_congr rfl hterm]
    have hs0 :
        (∑ j ∈ Finset.range (n + 1), if j = 0 then tailPowerCoeff a n k else 0) =
          tailPowerCoeff a n k := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)
      · intro hmem
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hmem
    have hs1 :
        (∑ j ∈ Finset.range (n + 1),
            if j = 0 then (0 : R) else if j = 1 then (n : R) * a k else 0) =
          (n : R) * a k := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro j _ hj1
        split_ifs <;> simp_all
      · intro hmem
        exact absurd (Finset.mem_range.mpr (Nat.succ_le_succ hn)) hmem
    have hsplit :
        ∀ j ∈ Finset.range (n + 1),
          (if j = 0 then tailPowerCoeff a n k
            else if j = 1 then (n : R) * a k else 0) =
            (if j = 0 then tailPowerCoeff a n k else 0) +
              (if j = 0 then 0 else if j = 1 then (n : R) * a k else 0) := by
      intro j _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hs0, hs1, add_comm]

/-- Coefficient formula for `(1 + T)^n - 1 - n • T` when `constantCoeff T = 0`. -/
theorem coeff_one_add_pow_sub_one_sub_nsmul {R : Type*} [CommRing R] {T : R⟦X⟧}
    (hT : PowerSeries.constantCoeff T = 0) (n m : ℕ) :
    PowerSeries.coeff m ((1 + T) ^ n - 1 - (n : R) • T) =
      tailPowerCoeff (fun i ↦ PowerSeries.coeff i (1 + T)) n m := by
  rcases m with _ | m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_sub, map_pow, map_add, map_one,
      hT, add_zero, one_pow, sub_self, PowerSeries.smul_eq_C_mul, map_mul,
      PowerSeries.constantCoeff_C, hT, mul_zero, sub_zero, tailPowerCoeff_zero]
  · have hG : PowerSeries.constantCoeff (1 + T) = 1 := by
      rw [map_add, map_one, hT, add_zero]
    rw [map_sub, map_sub, coeff_pow_eq_nsmul_add_tail hG n (Nat.succ_pos m),
      PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
      sub_zero, PowerSeries.coeff_smul, smul_eq_mul, map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), zero_add,
      add_sub_cancel_left]

/-- Relating `tailPowerCoeff` of `1 + T` to the piecewise sequence `(1, T₁, T₂, …)`. -/
theorem tailPowerCoeff_one_add {R : Type*} [Ring R] {T : R⟦X⟧}
    (hT : PowerSeries.constantCoeff T = 0) (n k : ℕ) :
    tailPowerCoeff (fun m ↦ PowerSeries.coeff m (1 + T)) n k =
      tailPowerCoeff (fun m ↦ if m = 0 then 1 else PowerSeries.coeff m T) n k := by
  refine tailPowerCoeff_congr fun m _ ↦ ?_
  rcases m with _ | m
  · simp [PowerSeries.coeff_zero_eq_constantCoeff, hT]
  · simp [PowerSeries.coeff_one]

end MultinomialExpansion

section ImplicitEquation

private lemma coeff_X_mul_zero {R : Type*} [Semiring R] (f : R⟦X⟧) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul']
  simp

private lemma coeff_X_mul_succ {R : Type*} [Semiring R] (f : R⟦X⟧) (m : ℕ) :
    PowerSeries.coeff (m + 1) (PowerSeries.X * f) = PowerSeries.coeff m f := by
  rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul]

/-- Formal residual `c₁ X + c₂ X T + (d₁ + d₂ X)((1 + T)^n - 1 - n T) - T` in `R⟦X⟧`. -/
noncomputable def implicitResidual {R : Type*} [CommRing R]
    (n : ℕ) (c₁ c₂ d₁ d₂ : R) (T : R⟦X⟧) : R⟦X⟧ :=
  c₁ • PowerSeries.X + c₂ • (PowerSeries.X * T) +
    (PowerSeries.C d₁ + PowerSeries.C d₂ * PowerSeries.X) *
      ((1 + T) ^ n - 1 - (n : R) • T) - T

/-- Defining formula for `implicitResidual`. -/
theorem implicitResidual_def {R : Type*} [CommRing R] (n : ℕ) (c₁ c₂ d₁ d₂ : R) :
    implicitResidual n c₁ c₂ d₁ d₂ = fun T ↦
      c₁ • PowerSeries.X + c₂ • (PowerSeries.X * T) +
        (PowerSeries.C d₁ + PowerSeries.C d₂ * PowerSeries.X) *
          ((1 + T) ^ n - 1 - (n : R) • T) - T := by
  rfl

/-- Application lemma for `implicitResidual`. -/
@[simp]
theorem implicitResidual_apply {R : Type*} [CommRing R]
    (n : ℕ) (c₁ c₂ d₁ d₂ : R) (T : R⟦X⟧) :
    implicitResidual n c₁ c₂ d₁ d₂ T =
      c₁ • PowerSeries.X + c₂ • (PowerSeries.X * T) +
        (PowerSeries.C d₁ + PowerSeries.C d₂ * PowerSeries.X) *
          ((1 + T) ^ n - 1 - (n : R) • T) - T := by
  rfl

/-- Constant term of `implicitResidual` vanishes when `constantCoeff T = 0`. -/
theorem coeff_implicitResidual_zero {R : Type*} [CommRing R] {n : ℕ} {c₁ c₂ d₁ d₂ : R}
    {T : R⟦X⟧} (hT : PowerSeries.constantCoeff T = 0) :
    PowerSeries.coeff 0 (implicitResidual n c₁ c₂ d₁ d₂ T) = 0 := by
  rw [implicitResidual_apply, PowerSeries.coeff_zero_eq_constantCoeff]
  have hS : PowerSeries.constantCoeff ((1 + T) ^ n - 1 - (n : R) • T) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_one_add_pow_sub_one_sub_nsmul hT, tailPowerCoeff_zero]
  rw [map_sub, map_add, map_add, map_mul, PowerSeries.smul_eq_C_mul,
    PowerSeries.smul_eq_C_mul, map_mul, map_mul, map_mul, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X, hT, hS]
  simp

/-- Linear coefficient of `implicitResidual` when `constantCoeff T = 0`. -/
theorem coeff_implicitResidual_one {R : Type*} [CommRing R] {n : ℕ} {c₁ c₂ d₁ d₂ : R}
    {T : R⟦X⟧} (hT : PowerSeries.constantCoeff T = 0) :
    PowerSeries.coeff 1 (implicitResidual n c₁ c₂ d₁ d₂ T) = c₁ - PowerSeries.coeff 1 T := by
  rw [implicitResidual_apply, map_sub, map_add, map_add, PowerSeries.coeff_smul, smul_eq_mul,
    PowerSeries.coeff_X]
  simp only [ite_true, mul_one]
  rw [PowerSeries.coeff_smul, smul_eq_mul,
    coeff_X_mul_succ T 0, PowerSeries.coeff_zero_eq_constantCoeff, hT, mul_zero, add_zero]
  have hS0 : PowerSeries.coeff 0 ((1 + T) ^ n - 1 - (n : R) • T) = 0 := by
    rw [coeff_one_add_pow_sub_one_sub_nsmul hT, tailPowerCoeff_zero]
  have hS1 : PowerSeries.coeff 1 ((1 + T) ^ n - 1 - (n : R) • T) = 0 := by
    rw [coeff_one_add_pow_sub_one_sub_nsmul hT, tailPowerCoeff_one]
  rw [add_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_X_mul_succ _ 0, hS0, hS1, mul_zero, mul_zero, add_zero, add_zero]

/-- Degree-`k` coefficient (`k ≥ 2`) of `implicitResidual` when `constantCoeff T = 0`. -/
theorem coeff_implicitResidual_of_two_le {R : Type*} [CommRing R] {n : ℕ} {c₁ c₂ d₁ d₂ : R}
    {T : R⟦X⟧} (hT : PowerSeries.constantCoeff T = 0) {k : ℕ} (hk : 2 ≤ k) :
    PowerSeries.coeff k (implicitResidual n c₁ c₂ d₁ d₂ T) =
      c₂ * PowerSeries.coeff (k - 1) T +
        d₁ * tailPowerCoeff (fun m ↦ PowerSeries.coeff m (1 + T)) n k +
        d₂ * tailPowerCoeff (fun m ↦ PowerSeries.coeff m (1 + T)) n (k - 1) -
        PowerSeries.coeff k T := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [implicitResidual_apply, map_sub, map_add, map_add, PowerSeries.coeff_smul, smul_eq_mul,
    PowerSeries.coeff_X, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : m + 2 ≠ 1)),
    mul_zero, zero_add, PowerSeries.coeff_smul, smul_eq_mul,
    show m + 2 - 1 = m + 1 by omega, coeff_X_mul_succ T (m + 1), add_mul, map_add, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_X_mul_succ _ (m + 1),
    coeff_one_add_pow_sub_one_sub_nsmul hT, coeff_one_add_pow_sub_one_sub_nsmul hT, add_assoc]

/-- Exact equivalence between `implicitResidual n c₁ c₂ d₁ d₂ T = 0` and the coefficient
recurrence for `T` when `constantCoeff T = 0`. -/
theorem implicitResidual_eq_zero_iff {R : Type*} [CommRing R] {n : ℕ} {c₁ c₂ d₁ d₂ : R}
    {T : R⟦X⟧} (hT : PowerSeries.constantCoeff T = 0) :
    implicitResidual n c₁ c₂ d₁ d₂ T = 0 ↔
      PowerSeries.coeff 1 T = c₁ ∧
        ∀ k, 2 ≤ k →
          PowerSeries.coeff k T =
            c₂ * PowerSeries.coeff (k - 1) T +
              d₁ * tailPowerCoeff (fun m ↦ PowerSeries.coeff m (1 + T)) n k +
              d₂ * tailPowerCoeff (fun m ↦ PowerSeries.coeff m (1 + T)) n (k - 1) := by
  rw [PowerSeries.ext_iff]
  constructor
  · intro h
    refine ⟨?_, fun k hk ↦ ?_⟩
    · have h1 := h 1
      rw [map_zero, coeff_implicitResidual_one hT, sub_eq_zero] at h1
      exact h1.symm
    · have hk' := h k
      rw [map_zero, coeff_implicitResidual_of_two_le hT hk, sub_eq_zero] at hk'
      exact hk'.symm
  · rintro ⟨h1, hk⟩ m
    rw [map_zero]
    rcases lt_trichotomy m 1 with hm0 | rfl | hm2
    · obtain rfl : m = 0 := Nat.lt_one_iff.mp hm0
      exact coeff_implicitResidual_zero hT
    · rw [coeff_implicitResidual_one hT, h1, sub_self]
    · rw [coeff_implicitResidual_of_two_le hT hm2, hk m hm2, sub_self]

/-- Convenience constructor deriving `implicitResidual n c₁ c₂ d₁ d₂ T = 0` from the
initial conditions and degree-`≥ 2` recurrence. -/
theorem implicitResidual_eq_zero_of_coeff_eq {R : Type*} [CommRing R] {n : ℕ} {c₁ c₂ d₁ d₂ : R}
    {T : R⟦X⟧} (h0 : PowerSeries.coeff 0 T = 0) (h1 : PowerSeries.coeff 1 T = c₁)
    (hk : ∀ k, 2 ≤ k →
      PowerSeries.coeff k T =
        c₂ * PowerSeries.coeff (k - 1) T +
          d₁ * tailPowerCoeff (fun m ↦ PowerSeries.coeff m (1 + T)) n k +
          d₂ * tailPowerCoeff (fun m ↦ PowerSeries.coeff m (1 + T)) n (k - 1)) :
    implicitResidual n c₁ c₂ d₁ d₂ T = 0 :=
  (implicitResidual_eq_zero_iff (by simpa using h0)).mpr ⟨h1, hk⟩

end ImplicitEquation

section MajorantAndOpenDisc

private theorem abs_coeff_mul_le {p q P Q : Polynomial ℝ}
    (hp : ∀ m, |p.coeff m| ≤ P.coeff m) (hq : ∀ m, |q.coeff m| ≤ Q.coeff m) (m : ℕ) :
    |(p * q).coeff m| ≤ (P * Q).coeff m := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul (hp i.1) (hq i.2) (abs_nonneg _) (le_trans (abs_nonneg _) (hp i.1))

private theorem abs_coeff_pow_le {p P : Polynomial ℝ}
    (h : ∀ m, |p.coeff m| ≤ P.coeff m) (n m : ℕ) :
    |(p ^ n).coeff m| ≤ (P ^ n).coeff m := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact abs_coeff_mul_le ih h m

/-- Coefficientwise triangle inequality for `(truncPoly α k) ^ n`. -/
theorem abs_coeff_truncPoly_pow_le (α : ℕ → ℝ) (k n m : ℕ) :
    |((truncPoly α k) ^ n).coeff m| ≤ ((truncPoly (fun i ↦ |α i|) k) ^ n).coeff m := by
  refine abs_coeff_pow_le (fun j ↦ ?_) n m
  rw [coeff_truncPoly, coeff_truncPoly]
  split_ifs <;> simp

/-- Triangle inequality for `tailPowerCoeff` over `ℝ`. -/
theorem abs_tailPowerCoeff_le (α : ℕ → ℝ) (n k : ℕ) :
    |tailPowerCoeff α n k| ≤ tailPowerCoeff (fun i ↦ |α i|) n k := by
  rw [tailPowerCoeff_apply, tailPowerCoeff_apply]
  split_ifs
  · simp
  · exact abs_coeff_truncPoly_pow_le α k n k

private theorem coeff_mul_nonneg {p q : Polynomial ℝ}
    (hp : ∀ m, 0 ≤ p.coeff m) (hq : ∀ m, 0 ≤ q.coeff m) (m : ℕ) :
    0 ≤ (p * q).coeff m := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i.1) (hq i.2)

private theorem coeff_pow_nonneg {p : Polynomial ℝ} (hp : ∀ m, 0 ≤ p.coeff m) (n m : ℕ) :
    0 ≤ (p ^ n).coeff m := by
  induction n generalizing m with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> linarith
  | succ n ih =>
    rw [pow_succ]
    exact coeff_mul_nonneg ih hp m

private theorem coeff_pow_mono {p q : Polynomial ℝ}
    (hp : ∀ m, 0 ≤ p.coeff m) (hpq : ∀ m, p.coeff m ≤ q.coeff m) (n m : ℕ) :
    (p ^ n).coeff m ≤ (q ^ n).coeff m := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul (ih i.1) (hpq i.2) (hp i.2) ((coeff_pow_nonneg hp n i.1).trans (ih i.1))

/-- Nonnegativity of `((truncPoly α k) ^ n).coeff m` for nonnegative `α`. -/
theorem coeff_truncPoly_pow_nonneg {α : ℕ → ℝ} {k : ℕ} (hα : ∀ i < k, 0 ≤ α i)
    (n m : ℕ) : 0 ≤ ((truncPoly α k) ^ n).coeff m := by
  refine coeff_pow_nonneg (fun j ↦ ?_) n m
  rw [coeff_truncPoly]
  split_ifs with hj
  · exact hα j hj
  · exact le_rfl

/-- Nonnegativity of `tailPowerCoeff α n k` for nonnegative `α`. -/
theorem tailPowerCoeff_nonneg {α : ℕ → ℝ} {n k : ℕ} (hα : ∀ i < k, 0 ≤ α i) :
    0 ≤ tailPowerCoeff α n k := by
  rw [tailPowerCoeff_apply]
  split_ifs
  · exact le_rfl
  · exact coeff_truncPoly_pow_nonneg hα n k

/-- Monotonicity of `tailPowerCoeff` on `0 ≤ α i ≤ β i` for `i < k`. -/
theorem tailPowerCoeff_mono {α β : ℕ → ℝ} {n k : ℕ}
    (hα : ∀ i < k, 0 ≤ α i) (hαβ : ∀ i < k, α i ≤ β i) :
    tailPowerCoeff α n k ≤ tailPowerCoeff β n k := by
  rw [tailPowerCoeff_apply, tailPowerCoeff_apply]
  split_ifs
  · exact le_rfl
  · refine coeff_pow_mono (fun j ↦ ?_) (fun j ↦ ?_) n k
    · rw [coeff_truncPoly]
      split_ifs with hj
      · exact hα j hj
      · exact le_rfl
    · rw [coeff_truncPoly, coeff_truncPoly]
      split_ifs with hj
      · exact hαβ j hj
      · exact le_rfl

/-- Recursive majorant coefficient sequence `Mseq a b u₁ u₂ n k`. -/
noncomputable def Mseq (a b u₁ u₂ : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => a
  | k + 2 =>
    b * Mseq a b u₁ u₂ n (k + 1) +
      u₁ * tailPowerCoeff
        (fun m ↦ if _ : m < k + 2 then if m = 0 then 1 else Mseq a b u₁ u₂ n m else 0)
        n (k + 2) +
      u₂ * tailPowerCoeff
        (fun m ↦ if _ : m < k + 2 then if m = 0 then 1 else Mseq a b u₁ u₂ n m else 0)
        n (k + 1)
termination_by k => k

/-- Value of `Mseq` at `k = 0`. -/
@[simp]
theorem Mseq_zero (a b u₁ u₂ : ℝ) (n : ℕ) : Mseq a b u₁ u₂ n 0 = 0 := by
  rw [Mseq]

/-- Value of `Mseq` at `k = 1`. -/
@[simp]
theorem Mseq_one (a b u₁ u₂ : ℝ) (n : ℕ) : Mseq a b u₁ u₂ n 1 = a := by
  rw [Mseq]

/-- Recurrence relation for `Mseq` at `k + 2`. -/
@[simp]
theorem Mseq_add_two (a b u₁ u₂ : ℝ) (n k : ℕ) :
    Mseq a b u₁ u₂ n (k + 2) =
      b * Mseq a b u₁ u₂ n (k + 1) +
        u₁ * tailPowerCoeff (fun m ↦ if m = 0 then 1 else Mseq a b u₁ u₂ n m) n (k + 2) +
        u₂ * tailPowerCoeff (fun m ↦ if m = 0 then 1 else Mseq a b u₁ u₂ n m) n (k + 1) := by
  rw [Mseq]
  have h1 :
      tailPowerCoeff
          (fun m ↦ if _ : m < k + 2 then if m = 0 then 1 else Mseq a b u₁ u₂ n m else 0)
          n (k + 2) =
        tailPowerCoeff (fun m ↦ if m = 0 then 1 else Mseq a b u₁ u₂ n m) n (k + 2) :=
    tailPowerCoeff_congr fun m hm ↦ by simp [hm]
  have h2 :
      tailPowerCoeff
          (fun m ↦ if _ : m < k + 2 then if m = 0 then 1 else Mseq a b u₁ u₂ n m else 0)
          n (k + 1) =
        tailPowerCoeff (fun m ↦ if m = 0 then 1 else Mseq a b u₁ u₂ n m) n (k + 1) :=
    tailPowerCoeff_congr fun m hm ↦ by simp [Nat.lt_trans hm (Nat.lt_succ_self (k + 1))]
  rw [h1, h2]

/-- Defining equation for `Mseq`. -/
theorem Mseq_def (a b u₁ u₂ : ℝ) (n k : ℕ) :
    Mseq a b u₁ u₂ n k =
      match k with
      | 0 => 0
      | 1 => a
      | m + 2 =>
        b * Mseq a b u₁ u₂ n (m + 1) +
          u₁ * tailPowerCoeff (fun i ↦ if i = 0 then 1 else Mseq a b u₁ u₂ n i) n (m + 2) +
          u₂ * tailPowerCoeff (fun i ↦ if i = 0 then 1 else Mseq a b u₁ u₂ n i) n (m + 1) := by
  rcases k with _ | _ | m <;> simp

/-- Nonnegativity of `Mseq` when `0 ≤ a, b, u₁, u₂`. -/
theorem Mseq_nonneg {a b u₁ u₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (n k : ℕ) : 0 ≤ Mseq a b u₁ u₂ n k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · simpa using ha
    · rw [Mseq_add_two]
      have hα : ∀ i < k + 2, 0 ≤ if i = 0 then (1 : ℝ) else Mseq a b u₁ u₂ n i := by
        intro i hi
        split_ifs
        · exact zero_le_one
        · exact ih i hi
      have h1 : 0 ≤ Mseq a b u₁ u₂ n (k + 1) := ih (k + 1) (Nat.lt_succ_self _)
      have h2 :
          0 ≤ tailPowerCoeff (fun i ↦ if i = 0 then 1 else Mseq a b u₁ u₂ n i) n (k + 2) :=
        tailPowerCoeff_nonneg hα
      have h3 :
          0 ≤ tailPowerCoeff (fun i ↦ if i = 0 then 1 else Mseq a b u₁ u₂ n i) n (k + 1) :=
        tailPowerCoeff_nonneg fun i hi ↦ hα i (Nat.lt_trans hi (Nat.lt_succ_self _))
      positivity

/-- Coefficient comparison between a formal solution of `implicitResidual = 0` over `ℝ` and
the majorant sequence `Mseq`. -/
theorem abs_coeff_le_Mseq {n : ℕ} {c₁ c₂ d₁ d₂ a b u₁ u₂ : ℝ} {T : ℝ⟦X⟧}
    (hT : PowerSeries.constantCoeff T = 0)
    (hres : implicitResidual n c₁ c₂ d₁ d₂ T = 0)
    (hc₁ : |c₁| ≤ a) (hc₂ : |c₂| ≤ b) (hd₁ : |d₁| ≤ u₁) (hd₂ : |d₂| ≤ u₂) (k : ℕ) :
    |PowerSeries.coeff k T| ≤ Mseq a b u₁ u₂ n k := by
  obtain ⟨h1, hk⟩ := (implicitResidual_eq_zero_iff hT).mp hres
  have ha : 0 ≤ a := (abs_nonneg c₁).trans hc₁
  have hb : 0 ≤ b := (abs_nonneg c₂).trans hc₂
  have hu₁ : 0 ≤ u₁ := (abs_nonneg d₁).trans hd₁
  have hu₂ : 0 ≤ u₂ := (abs_nonneg d₂).trans hd₂
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [PowerSeries.coeff_zero_eq_constantCoeff, hT]
    · simpa [h1] using hc₁
    · rw [hk (k + 2) (by omega), Mseq_add_two]
      simp only [Nat.add_one_sub_one]
      have hbound :
          ∀ j ≤ k + 2,
            |tailPowerCoeff (fun m ↦ PowerSeries.coeff m (1 + T)) n j| ≤
              tailPowerCoeff (fun m ↦ if m = 0 then 1 else Mseq a b u₁ u₂ n m) n j := by
        intro j hj
        rw [tailPowerCoeff_one_add hT]
        refine (abs_tailPowerCoeff_le _ n j).trans ?_
        refine tailPowerCoeff_mono (fun i _ ↦ abs_nonneg _) fun i hi ↦ ?_
        rcases i with _ | i
        · simp
        · simpa using ih (i + 1) (lt_of_lt_of_le hi hj)
      have hT1 : |PowerSeries.coeff (k + 1) T| ≤ Mseq a b u₁ u₂ n (k + 1) :=
        ih (k + 1) (Nat.lt_succ_self _)
      have ht2 := hbound (k + 2) (le_refl _)
      have ht1 := hbound (k + 1) (Nat.le_succ _)
      calc
        |c₂ * PowerSeries.coeff (k + 1) T +
            d₁ * tailPowerCoeff (fun m ↦ PowerSeries.coeff m (1 + T)) n (k + 2) +
            d₂ * tailPowerCoeff (fun m ↦ PowerSeries.coeff m (1 + T)) n (k + 1)|
          ≤ |c₂ * PowerSeries.coeff (k + 1) T| +
              |d₁ * tailPowerCoeff (fun m ↦ PowerSeries.coeff m (1 + T)) n (k + 2)| +
              |d₂ * tailPowerCoeff (fun m ↦ PowerSeries.coeff m (1 + T)) n (k + 1)| := by
            grw [abs_add_le, abs_add_le]
        _ = |c₂| * |PowerSeries.coeff (k + 1) T| +
              |d₁| * |tailPowerCoeff (fun m ↦ PowerSeries.coeff m (1 + T)) n (k + 2)| +
              |d₂| * |tailPowerCoeff (fun m ↦ PowerSeries.coeff m (1 + T)) n (k + 1)| := by
            simp only [abs_mul]
        _ ≤ b * Mseq a b u₁ u₂ n (k + 1) +
              u₁ * tailPowerCoeff (fun m ↦ if m = 0 then 1 else Mseq a b u₁ u₂ n m) n (k + 2) +
              u₂ * tailPowerCoeff (fun m ↦ if m = 0 then 1 else Mseq a b u₁ u₂ n m) n (k + 1) := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · exact mul_le_mul hc₂ hT1 (abs_nonneg _) hb
            · exact mul_le_mul hd₁ ht2 (abs_nonneg _) hu₁
            · exact mul_le_mul hd₂ ht1 (abs_nonneg _) hu₂

private theorem pow_one_add_sub_one_sub_nsmul_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ (1 + x) ^ n - 1 - (n : ℝ) * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (1 + x) ^ (n + 1) = (1 + x) ^ n * (1 + x) := pow_succ (1 + x) n
    have hnx : 0 ≤ (n : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)
    push_cast
    nlinarith

private theorem pow_one_add_sub_one_sub_nsmul_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (n : ℕ) : (1 + x) ^ n - 1 - (n : ℝ) * x ≤ (1 + y) ^ n - 1 - (n : ℝ) * y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ (1 + y) ^ n := one_le_pow₀ (by linarith)
    have h3 : (1 + x) ^ (n + 1) = (1 + x) ^ n * (1 + x) := pow_succ (1 + x) n
    have h4 : (1 + y) ^ (n + 1) = (1 + y) ^ n * (1 + y) := pow_succ (1 + y) n
    have hprod1 : 0 ≤ ((1 + y) ^ n - 1) * (y - x) :=
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hxy)
    have hprod2 : 0 ≤ (n : ℝ) * x * (y - x) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hx) (sub_nonneg.mpr hxy)
    push_cast
    nlinarith

/-- Majorant partial-sum bound: if `a R + b R M₀ + (u₁ + u₂ R) ((1 + M₀)^n - 1 - n M₀) ≤ M₀`,
then every partial sum `∑_{k=0}^N Mseq k * R^k` is bounded by `M₀`. -/
theorem sum_Mseq_mul_pow_le {a b u₁ u₂ R M₀ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hR : 0 ≤ R) (hM₀ : 0 ≤ M₀)
    (n : ℕ)
    (hmaj : a * R + b * R * M₀ + (u₁ + u₂ * R) * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀) ≤ M₀)
    (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), Mseq a b u₁ u₂ n k * R ^ k ≤ M₀ := by
  let M : ℕ → ℝ := Mseq a b u₁ u₂ n
  let α : ℕ → ℝ := fun m ↦ if m = 0 then 1 else M m
  have hMnonneg : ∀ k, 0 ≤ M k := Mseq_nonneg ha hb hu₁ hu₂ n
  have hαnonneg : ∀ k, 0 ≤ α k := fun k ↦ by
    dsimp [α]
    split_ifs
    · exact zero_le_one
    · exact hMnonneg k
  induction N with
  | zero =>
    simpa [M] using hM₀
  | succ N ih =>
    rcases N with _ | N'
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Mseq_zero, Mseq_one, zero_mul, zero_add, pow_one]
      have htail : 0 ≤ (1 + M₀) ^ n - 1 - (n : ℝ) * M₀ :=
        pow_one_add_sub_one_sub_nsmul_nonneg hM₀ n
      have hbM : 0 ≤ b * R * M₀ := by positivity
      have huM : 0 ≤ (u₁ + u₂ * R) * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀) := by positivity
      linarith
    · let K : ℕ := N' + 2
      let S : ℝ := ∑ k ∈ Finset.range K, M k * R ^ k
      have hSnonneg : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hMnonneg k) (pow_nonneg hR k)
      have hSle : S ≤ M₀ := ih
      have hsum_split :
          ∑ k ∈ Finset.range (N' + 3), M k * R ^ k =
            a * R + ∑ m ∈ Finset.range (N' + 1), M (m + 2) * R ^ (m + 2) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [M, Mseq_zero, zero_add, Mseq_one, pow_zero, mul_one, add_zero, pow_one]
        ring
      have hrec :
          ∑ m ∈ Finset.range (N' + 1), M (m + 2) * R ^ (m + 2) =
            b * R * S +
              u₁ * ∑ k ∈ Finset.Ico 2 (K + 1), tailPowerCoeff α n k * R ^ k +
              u₂ * R * ∑ k ∈ Finset.Ico 2 K, tailPowerCoeff α n k * R ^ k := by
        have hterm :
            ∀ m ∈ Finset.range (N' + 1),
              M (m + 2) * R ^ (m + 2) =
                b * R * (M (m + 1) * R ^ (m + 1)) +
                  u₁ * (tailPowerCoeff α n (m + 2) * R ^ (m + 2)) +
                  u₂ * R * (tailPowerCoeff α n (m + 1) * R ^ (m + 1)) := by
          intro m _
          dsimp [M, α]
          rw [Mseq_add_two]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        have hs1 :
            ∑ m ∈ Finset.range (N' + 1), M (m + 1) * R ^ (m + 1) = S := by
          dsimp [S, K]
          rw [Finset.sum_range_succ' (fun k ↦ M k * R ^ k) (N' + 1)]
          simp only [M, Mseq_zero, zero_mul, add_zero]
        have hs2 :
            ∑ m ∈ Finset.range (N' + 1), tailPowerCoeff α n (m + 2) * R ^ (m + 2) =
              ∑ k ∈ Finset.Ico 2 (K + 1), tailPowerCoeff α n k * R ^ k := by
          rw [Finset.sum_Ico_eq_sum_range]
          have hsub : K + 1 - 2 = N' + 1 := by omega
          rw [hsub]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [add_comm m 2]
        have hs3 :
            ∑ m ∈ Finset.range (N' + 1), tailPowerCoeff α n (m + 1) * R ^ (m + 1) =
              ∑ k ∈ Finset.Ico 2 K, tailPowerCoeff α n k * R ^ k := by
          rw [Finset.sum_range_succ', tailPowerCoeff_one, zero_mul, add_zero,
            Finset.sum_Ico_eq_sum_range]
          have hsub : K - 2 = N' := by omega
          rw [hsub]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [add_comm m 2]
        rw [hs1, hs2, hs3]
      let P : Polynomial ℝ := truncPoly α K
      let G : ℝ⟦X⟧ := (P : ℝ⟦X⟧)
      have hPeval : P.eval R = 1 + S := by
        rw [truncPoly_apply]
        dsimp [P, S]
        rw [Finset.sum_range_succ' (fun m ↦ α m * R ^ m) (N' + 1),
          Finset.sum_range_succ' (fun m ↦ M m * R ^ m) (N' + 1)]
        simp only [α, M, Mseq_zero, pow_zero, mul_one, ite_true, add_zero]
        have hcongr :
            ∑ m ∈ Finset.range (N' + 1), (if m + 1 = 0 then 1 else M (m + 1)) * R ^ (m + 1) =
              ∑ m ∈ Finset.range (N' + 1), M (m + 1) * R ^ (m + 1) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
        rw [hcongr, add_comm]
      have hPneval : (P ^ n).eval R = (1 + S) ^ n := by
        rw [Polynomial.eval_pow, hPeval]
      have hG0 : PowerSeries.constantCoeff G = 1 := by
        rw [Polynomial.constantCoeff_coe, coeff_truncPoly,
          ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 < K) h)]
        simp [α]
      have hPcoeff_nonneg : ∀ j, 0 ≤ (P ^ n).coeff j := fun j ↦
        coeff_truncPoly_pow_nonneg (fun i _ ↦ hαnonneg i) n j
      let D : ℕ := max ((P ^ n).natDegree + 1) (K + 1)
      have hPsum :
          (P ^ n).eval R = ∑ k ∈ Finset.range D, (P ^ n).coeff k * R ^ k :=
        Polynomial.eval_eq_sum_range' (p := P ^ n) (n := D)
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) R
      have hPge :
          ∑ k ∈ Finset.range (K + 1), (P ^ n).coeff k * R ^ k ≤ (1 + S) ^ n := by
        rw [← hPneval, hPsum]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (le_max_right _ _))
          fun j _ _ ↦ mul_nonneg (hPcoeff_nonneg j) (pow_nonneg hR j)
      have hP_exact :
          ∑ k ∈ Finset.range (K + 1), (P ^ n).coeff k * R ^ k =
            1 + (n : ℝ) * S + ∑ k ∈ Finset.Ico 2 (K + 1), tailPowerCoeff α n k * R ^ k := by
        have hrange_split :
            ∑ k ∈ Finset.range (K + 1), (P ^ n).coeff k * R ^ k =
              (P ^ n).coeff 0 * R ^ 0 + (P ^ n).coeff 1 * R ^ 1 +
                ∑ k ∈ Finset.Ico 2 (K + 1), (P ^ n).coeff k * R ^ k := by
          rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ K + 1),
            Finset.sum_range_succ, Finset.sum_range_one]
        have h0 : (P ^ n).coeff 0 * R ^ 0 = 1 := by
          have hc0 : (P ^ n).coeff 0 = 1 := by
            rw [← Polynomial.coeff_coe, Polynomial.coe_pow,
              PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hG0, one_pow]
          rw [hc0, pow_zero, mul_one]
        have h1 : (P ^ n).coeff 1 * R ^ 1 = (n : ℝ) * (M 1 * R ^ 1) := by
          have hc1 : (P ^ n).coeff 1 = (n : ℝ) * M 1 := by
            rw [← Polynomial.coeff_coe, Polynomial.coe_pow,
              coeff_pow_eq_nsmul_add_tail hG0 n (le_refl 1),
              tailPowerCoeff_one, add_zero, Polynomial.coeff_coe, coeff_truncPoly,
              ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 1 < K) h)]
            simp [α]
          rw [hc1, mul_assoc]
        have hIco :
            ∑ k ∈ Finset.Ico 2 (K + 1), (P ^ n).coeff k * R ^ k =
              (n : ℝ) * (∑ k ∈ Finset.Ico 2 K, M k * R ^ k) +
                ∑ k ∈ Finset.Ico 2 (K + 1), tailPowerCoeff α n k * R ^ k := by
          have hIco_split :
              ∑ k ∈ Finset.Ico 2 (K + 1), (P ^ n).coeff k * R ^ k =
                (∑ k ∈ Finset.Ico 2 K, (P ^ n).coeff k * R ^ k) + (P ^ n).coeff K * R ^ K :=
            Finset.sum_Ico_succ_top (by omega : 2 ≤ K) _
          have hmid :
              ∀ k ∈ Finset.Ico 2 K,
                (P ^ n).coeff k * R ^ k =
                  (n : ℝ) * (M k * R ^ k) + tailPowerCoeff α n k * R ^ k := by
            intro k hk
            rw [Finset.mem_Ico] at hk
            have hck : (P ^ n).coeff k = (n : ℝ) * M k + tailPowerCoeff α n k := by
              rw [← Polynomial.coeff_coe, Polynomial.coe_pow,
                coeff_pow_eq_nsmul_add_tail hG0 n (by omega),
                Polynomial.coeff_coe, coeff_truncPoly,
                ite_eq_left_iff.mpr (fun h ↦ absurd hk.2 h)]
              have htail :
                  tailPowerCoeff (fun m ↦ PowerSeries.coeff m G) n k = tailPowerCoeff α n k :=
                tailPowerCoeff_congr fun m hm ↦ by
                  rw [Polynomial.coeff_coe, coeff_truncPoly,
                    ite_eq_left_iff.mpr (fun h ↦ absurd (lt_trans hm hk.2) h)]
              rw [htail]
              simp [α, show k ≠ 0 by omega]
            rw [hck]
            ring
          have htop : (P ^ n).coeff K * R ^ K = tailPowerCoeff α n K * R ^ K := by
            rw [tailPowerCoeff_of_two_le α n (by omega)]
          rw [hIco_split, Finset.sum_congr rfl hmid, Finset.sum_add_distrib, ← Finset.mul_sum,
            add_assoc, htop, ← Finset.sum_Ico_succ_top (by omega : 2 ≤ K)]
        have hS_split : M 1 * R ^ 1 + ∑ k ∈ Finset.Ico 2 K, M k * R ^ k = S := by
          dsimp [S, K]
          rw [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ', Finset.sum_range_succ']
          simp only [M, Mseq_zero, zero_mul, add_zero]
          have hsum_tail :
              ∑ k ∈ Finset.range N', M (2 + k) * R ^ (2 + k) =
                ∑ k ∈ Finset.range N', M (k + 2) * R ^ (k + 2) := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 2 k]
          have hsub : N' + 2 - 2 = N' := by omega
          rw [hsub, hsum_tail]
          ring
        rw [hrange_split, h0, h1, hIco]
        calc
          1 + (n : ℝ) * (M 1 * R ^ 1) +
              ((n : ℝ) * ∑ k ∈ Finset.Ico 2 K, M k * R ^ k +
                ∑ k ∈ Finset.Ico 2 (K + 1), tailPowerCoeff α n k * R ^ k)
            = 1 + (n : ℝ) * (M 1 * R ^ 1 + ∑ k ∈ Finset.Ico 2 K, M k * R ^ k) +
                ∑ k ∈ Finset.Ico 2 (K + 1), tailPowerCoeff α n k * R ^ k := by ring
          _ = 1 + (n : ℝ) * S +
                ∑ k ∈ Finset.Ico 2 (K + 1), tailPowerCoeff α n k * R ^ k := by rw [hS_split]
      have htail_top :
          ∑ k ∈ Finset.Ico 2 (K + 1), tailPowerCoeff α n k * R ^ k ≤
            (1 + M₀) ^ n - 1 - (n : ℝ) * M₀ := by
        have h1 :
            ∑ k ∈ Finset.Ico 2 (K + 1), tailPowerCoeff α n k * R ^ k ≤
              (1 + S) ^ n - 1 - (n : ℝ) * S := by linarith
        exact h1.trans (pow_one_add_sub_one_sub_nsmul_mono hSnonneg hSle n)
      have htail_sub :
          ∑ k ∈ Finset.Ico 2 K, tailPowerCoeff α n k * R ^ k ≤
            ∑ k ∈ Finset.Ico 2 (K + 1), tailPowerCoeff α n k * R ^ k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.le_succ K))
          fun k _ _ ↦ ?_
        exact mul_nonneg (tailPowerCoeff_nonneg fun i _ ↦ hαnonneg i) (pow_nonneg hR k)
      have htail_sub' :
          ∑ k ∈ Finset.Ico 2 K, tailPowerCoeff α n k * R ^ k ≤
            (1 + M₀) ^ n - 1 - (n : ℝ) * M₀ := htail_sub.trans htail_top
      rw [hsum_split, hrec]
      nlinarith [mul_nonneg hb hR, hu₁, mul_nonneg hu₂ hR]

/-- Individual term bound `Mseq k * R^k ≤ M₀` deduced from `sum_Mseq_mul_pow_le`. -/
theorem Mseq_mul_pow_le {a b u₁ u₂ R M₀ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hR : 0 ≤ R) (hM₀ : 0 ≤ M₀)
    (n : ℕ)
    (hmaj : a * R + b * R * M₀ + (u₁ + u₂ * R) * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀) ≤ M₀)
    (k : ℕ) : Mseq a b u₁ u₂ n k * R ^ k ≤ M₀ := by
  have hsingle :
      Mseq a b u₁ u₂ n k * R ^ k ≤ ∑ j ∈ Finset.range (k + 1), Mseq a b u₁ u₂ n j * R ^ j :=
    Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (Mseq_nonneg ha hb hu₁ hu₂ n j) (pow_nonneg hR j))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  exact hsingle.trans (sum_Mseq_mul_pow_le ha hb hu₁ hu₂ hR hM₀ n hmaj k)

/-- Bound `|T.coeff k| * R^k ≤ M₀` for a formal solution of `implicitResidual = 0` under the
majorant inequality at `(R, M₀)`. -/
theorem abs_coeff_mul_pow_le_of_majorant {n : ℕ} {c₁ c₂ d₁ d₂ a b u₁ u₂ R M₀ : ℝ}
    {T : ℝ⟦X⟧} (hT : PowerSeries.constantCoeff T = 0)
    (hres : implicitResidual n c₁ c₂ d₁ d₂ T = 0)
    (hc₁ : |c₁| ≤ a) (hc₂ : |c₂| ≤ b) (hd₁ : |d₁| ≤ u₁) (hd₂ : |d₂| ≤ u₂)
    (hR : 0 ≤ R) (hM₀ : 0 ≤ M₀)
    (hmaj : a * R + b * R * M₀ + (u₁ + u₂ * R) * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀) ≤ M₀)
    (k : ℕ) : |PowerSeries.coeff k T| * R ^ k ≤ M₀ := by
  have hcmp := abs_coeff_le_Mseq hT hres hc₁ hc₂ hd₁ hd₂ k
  have hM := Mseq_mul_pow_le ((abs_nonneg c₁).trans hc₁) ((abs_nonneg c₂).trans hc₂)
    ((abs_nonneg d₁).trans hd₁) ((abs_nonneg d₂).trans hd₂) hR hM₀ n hmaj k
  exact (mul_le_mul_of_nonneg_right hcmp (pow_nonneg hR k)).trans hM

/-- Any power series whose weighted coefficient norms `‖coeff k f‖ * R^k` are uniformly bounded
by `M₀` lies on the open disc of radius `R`. -/
theorem onOpenDisc_of_coeff_mul_pow_le {S : Type*} [NormedRing S]
    {f : S⟦X⟧} {R M₀ : ℝ} (h : ∀ k : ℕ, ‖PowerSeries.coeff k f‖ * R ^ k ≤ M₀) :
    f.OnOpenDisc R :=
  PowerSeries.HasGaussNorm.onOpenDisc ⟨M₀, Set.forall_mem_range.mpr h⟩

/-- Open-disc analyticity of `T` from `implicitResidual = 0` and the majorant inequality. -/
theorem onOpenDisc_of_implicitResidual {n : ℕ} {c₁ c₂ d₁ d₂ a b u₁ u₂ R M₀ : ℝ}
    {T : ℝ⟦X⟧} (hT : PowerSeries.constantCoeff T = 0)
    (hres : implicitResidual n c₁ c₂ d₁ d₂ T = 0)
    (hc₁ : |c₁| ≤ a) (hc₂ : |c₂| ≤ b) (hd₁ : |d₁| ≤ u₁) (hd₂ : |d₂| ≤ u₂)
    (hR : 0 ≤ R) (hM₀ : 0 ≤ M₀)
    (hmaj : a * R + b * R * M₀ + (u₁ + u₂ * R) * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀) ≤ M₀) :
    T.OnOpenDisc R :=
  onOpenDisc_of_coeff_mul_pow_le fun k ↦ by
    simpa [Real.norm_eq_abs] using
      abs_coeff_mul_pow_le_of_majorant hT hres hc₁ hc₂ hd₁ hd₂ hR hM₀ hmaj k

/-- Open-disc analyticity of `1 + T` from `implicitResidual = 0` and the majorant inequality. -/
theorem one_add_onOpenDisc_of_implicitResidual {n : ℕ} {c₁ c₂ d₁ d₂ a b u₁ u₂ R M₀ : ℝ}
    {T : ℝ⟦X⟧} (hT : PowerSeries.constantCoeff T = 0)
    (hres : implicitResidual n c₁ c₂ d₁ d₂ T = 0)
    (hc₁ : |c₁| ≤ a) (hc₂ : |c₂| ≤ b) (hd₁ : |d₁| ≤ u₁) (hd₂ : |d₂| ≤ u₂)
    (hR : 0 ≤ R) (hM₀ : 0 ≤ M₀)
    (hmaj : a * R + b * R * M₀ + (u₁ + u₂ * R) * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀) ≤ M₀) :
    (1 + T).OnOpenDisc R :=
  PowerSeries.onOpenDisc_one.add
    (onOpenDisc_of_implicitResidual hT hres hc₁ hc₂ hd₁ hd₂ hR hM₀ hmaj)

/-- Open-disc analyticity of the complexified series `PowerSeries.map Complex.ofRealHom (1 + T)`
on the disc of radius `R`. -/
theorem map_complex_onOpenDisc_of_implicitResidual {n : ℕ} {c₁ c₂ d₁ d₂ a b u₁ u₂ R M₀ : ℝ}
    {T : ℝ⟦X⟧} (hT : PowerSeries.constantCoeff T = 0)
    (hres : implicitResidual n c₁ c₂ d₁ d₂ T = 0)
    (hc₁ : |c₁| ≤ a) (hc₂ : |c₂| ≤ b) (hd₁ : |d₁| ≤ u₁) (hd₂ : |d₂| ≤ u₂)
    (hR : 0 ≤ R) (hM₀ : 0 ≤ M₀)
    (hmaj : a * R + b * R * M₀ + (u₁ + u₂ * R) * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀) ≤ M₀) :
    (PowerSeries.map Complex.ofRealHom (1 + T)).OnOpenDisc R :=
  (one_add_onOpenDisc_of_implicitResidual hT hres hc₁ hc₂ hd₁ hd₂ hR hM₀ hmaj).map
    Complex.ofRealHom (C := 1) fun x ↦ by simp [Complex.norm_real]

/-- Evaluating `implicitResidual n c₁ c₂ d₁ d₂ T = 0` at `x` with `‖x‖ < R` in any complete
normed `S`-algebra yields the exact algebraic equation for `T.evalAt x`. -/
theorem evalAt_implicit_eq_zero {S A : Type*} [NormedCommRing S] [NormedRing A] [Algebra S A]
    [IsBoundedSMul S A] [CompleteSpace A] {n : ℕ} {c₁ c₂ d₁ d₂ : S} {R : ℝ} {T : S⟦X⟧}
    (hT : T.OnOpenDisc R) (hres : implicitResidual n c₁ c₂ d₁ d₂ T = 0) {x : A}
    (hx : ‖x‖ < R) :
    algebraMap S A c₁ * x + algebraMap S A c₂ * (x * T.evalAt x) +
        (algebraMap S A d₁ + algebraMap S A d₂ * x) *
          ((1 + T.evalAt x) ^ n - 1 - (n : A) * T.evalAt x) -
        T.evalAt x = 0 := by
  let evHom := PowerSeries.OnOpenDisc.evalAtHom S hx
  let tSub : PowerSeries.OnOpenDisc.subring S R := ⟨T, PowerSeries.OnOpenDisc.mem_subring.mpr hT⟩
  let xSub : PowerSeries.OnOpenDisc.subring S R :=
    ⟨PowerSeries.X, PowerSeries.OnOpenDisc.mem_subring.mpr PowerSeries.onOpenDisc_X⟩
  let cSub (s : S) : PowerSeries.OnOpenDisc.subring S R :=
    ⟨PowerSeries.C s, PowerSeries.OnOpenDisc.mem_subring.mpr (PowerSeries.onOpenDisc_C s)⟩
  let resSub : PowerSeries.OnOpenDisc.subring S R :=
    cSub c₁ * xSub + cSub c₂ * (xSub * tSub) +
      (cSub d₁ + cSub d₂ * xSub) * ((1 + tSub) ^ n - 1 - cSub (n : S) * tSub) - tSub
  have hcoe : (resSub : S⟦X⟧) = implicitResidual n c₁ c₂ d₁ d₂ T := by
    simp [resSub, cSub, xSub, tSub, PowerSeries.smul_eq_C_mul]
  have hresSub : resSub = 0 := Subtype.ext (hcoe.trans hres)
  have hev : evHom resSub = 0 := by rw [hresSub, map_zero]
  dsimp only [resSub] at hev
  simp only [map_sub, map_add, map_mul, map_pow, map_one] at hev
  simp only [evHom, PowerSeries.OnOpenDisc.evalAtHom_apply, cSub, xSub, tSub,
    PowerSeries.evalAt_C, PowerSeries.evalAt_X] at hev
  simpa only [map_natCast] using hev

/-- Evaluation of `(1 + T)` splits as `1 + T.evalAt x` on the open disc. -/
theorem evalAt_one_add {S A : Type*} [NormedCommRing S] [NormedRing A] [Algebra S A]
    [IsBoundedSMul S A] [CompleteSpace A] {R : ℝ} {T : S⟦X⟧} (hT : T.OnOpenDisc R)
    {x : A} (hx : ‖x‖ < R) : (1 + T).evalAt x = 1 + T.evalAt x := by
  rw [PowerSeries.OnOpenDisc.evalAt_add PowerSeries.onOpenDisc_one hT hx, PowerSeries.evalAt_one]

/-- Algebraic equation satisfied by `(1 + T).evalAt x` on the open disc `‖x‖ < R`. -/
theorem evalAt_one_add_implicit_eq_zero {S A : Type*} [NormedCommRing S] [NormedRing A]
    [Algebra S A] [IsBoundedSMul S A] [CompleteSpace A] {n : ℕ} {c₁ c₂ d₁ d₂ : S} {R : ℝ}
    {T : S⟦X⟧} (hT : T.OnOpenDisc R) (hres : implicitResidual n c₁ c₂ d₁ d₂ T = 0)
    {x : A} (hx : ‖x‖ < R) :
    algebraMap S A c₁ * x + algebraMap S A c₂ * (x * ((1 + T).evalAt x - 1)) +
        (algebraMap S A d₁ + algebraMap S A d₂ * x) *
          ((1 + T).evalAt x ^ n - 1 - (n : A) * ((1 + T).evalAt x - 1)) -
        ((1 + T).evalAt x - 1) = 0 := by
  have hev := evalAt_implicit_eq_zero hT hres hx
  have h1 : (1 + T).evalAt x - 1 = T.evalAt x := by
    rw [evalAt_one_add hT hx, add_sub_cancel_left]
  have h1' : (1 + T).evalAt x = 1 + T.evalAt x := evalAt_one_add hT hx
  simpa [h1, h1'] using hev

/-- Real evaluation equation for `(1 + T).evalAt x` when `|x| < R`. -/
theorem evalAt_implicit_eq_zero_real {n : ℕ} {c₁ c₂ d₁ d₂ R : ℝ} {T : ℝ⟦X⟧}
    (hT : T.OnOpenDisc R) (hres : implicitResidual n c₁ c₂ d₁ d₂ T = 0) {x : ℝ}
    (hx : |x| < R) :
    c₁ * x + c₂ * (x * ((1 + T).evalAt x - 1)) +
        (d₁ + d₂ * x) * ((1 + T).evalAt x ^ n - 1 - (n : ℝ) * ((1 + T).evalAt x - 1)) -
        ((1 + T).evalAt x - 1) = 0 := by
  have hx' : ‖x‖ < R := by simpa [Real.norm_eq_abs] using hx
  have hev := evalAt_one_add_implicit_eq_zero (S := ℝ) (A := ℝ) hT hres hx'
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hev

private lemma evalAt_map_ofReal_one_add (T : ℝ⟦X⟧) (z : ℂ) :
    (PowerSeries.map Complex.ofRealHom (1 + T)).evalAt z = (1 + T).evalAt z :=
  PowerSeries.evalAt_map_algebraMap (R := ℝ) (S := ℂ) (1 + T) z

/-- Complex evaluation equation for `PowerSeries.map Complex.ofRealHom (1 + T)` when `‖z‖ < R`. -/
theorem evalAt_implicit_eq_zero_complex {n : ℕ} {c₁ c₂ d₁ d₂ R : ℝ} {T : ℝ⟦X⟧}
    (hT : T.OnOpenDisc R) (hres : implicitResidual n c₁ c₂ d₁ d₂ T = 0) {z : ℂ}
    (hz : ‖z‖ < R) :
    (c₁ : ℂ) * z + (c₂ : ℂ) * (z * ((PowerSeries.map Complex.ofRealHom (1 + T)).evalAt z - 1)) +
        ((d₁ : ℂ) + (d₂ : ℂ) * z) *
          ((PowerSeries.map Complex.ofRealHom (1 + T)).evalAt z ^ n - 1 -
            (n : ℂ) * ((PowerSeries.map Complex.ofRealHom (1 + T)).evalAt z - 1)) -
        ((PowerSeries.map Complex.ofRealHom (1 + T)).evalAt z - 1) = 0 := by
  rw [evalAt_map_ofReal_one_add]
  simpa [Complex.ofRealHom_eq_coe] using evalAt_one_add_implicit_eq_zero hT hres hz

/-- Bound `|(1 + T).evalAt x - 1| ≤ M₀` on `|x| < R` for a formal solution of
`implicitResidual = 0` under the majorant inequality at `(R, M₀)`. -/
theorem abs_evalAt_sub_one_le_of_majorant {n : ℕ} {c₁ c₂ d₁ d₂ a b u₁ u₂ R M₀ : ℝ}
    {T : ℝ⟦X⟧} (hT : PowerSeries.constantCoeff T = 0)
    (hres : implicitResidual n c₁ c₂ d₁ d₂ T = 0)
    (hc₁ : |c₁| ≤ a) (hc₂ : |c₂| ≤ b) (hd₁ : |d₁| ≤ u₁) (hd₂ : |d₂| ≤ u₂)
    (hR : 0 ≤ R) (hM₀ : 0 ≤ M₀)
    (hmaj : a * R + b * R * M₀ + (u₁ + u₂ * R) * ((1 + M₀) ^ n - 1 - (n : ℝ) * M₀) ≤ M₀)
    {x : ℝ} (hx : |x| < R) :
    |(1 + T).evalAt x - 1| ≤ M₀ := by
  have hdiscT : T.OnOpenDisc R :=
    onOpenDisc_of_implicitResidual hT hres hc₁ hc₂ hd₁ hd₂ hR hM₀ hmaj
  have hx' : ‖x‖ < R := by simpa [Real.norm_eq_abs] using hx
  rw [evalAt_one_add hdiscT hx', add_sub_cancel_left]
  have hhas : HasSum (fun k ↦ PowerSeries.coeff k T * x ^ k) (T.evalAt x) := by
    simpa [smul_eq_mul] using hdiscT.hasSum_evalAt hx'
  have hs_norm : Summable (fun k ↦ ‖PowerSeries.coeff k T * x ^ k‖) := by
    simpa [smul_eq_mul] using hdiscT.summable_norm_smul_pow hx'
  have hle_tsum : |T.evalAt x| ≤ ∑' k, ‖PowerSeries.coeff k T * x ^ k‖ := by
    simpa [Real.norm_eq_abs, hhas.tsum_eq] using norm_tsum_le_tsum_norm hs_norm
  refine hle_tsum.trans (hs_norm.tsum_le_of_sum_range_le fun N ↦ ?_)
  rcases N with _ | N
  · simpa using hM₀
  · have ha : 0 ≤ a := (abs_nonneg c₁).trans hc₁
    have hb : 0 ≤ b := (abs_nonneg c₂).trans hc₂
    have hu₁ : 0 ≤ u₁ := (abs_nonneg d₁).trans hd₁
    have hu₂ : 0 ≤ u₂ := (abs_nonneg d₂).trans hd₂
    have hsum :
        ∑ k ∈ Finset.range (N + 1), ‖PowerSeries.coeff k T * x ^ k‖ ≤
          ∑ k ∈ Finset.range (N + 1), Mseq a b u₁ u₂ n k * R ^ k := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul (abs_coeff_le_Mseq hT hres hc₁ hc₂ hd₁ hd₂ k)
        (pow_le_pow_left₀ (abs_nonneg x) hx.le k) (pow_nonneg (abs_nonneg x) k)
        (Mseq_nonneg ha hb hu₁ hu₂ n k)
    exact hsum.trans (sum_Mseq_mul_pow_le ha hb hu₁ hu₂ hR hM₀ n hmaj N)

end MajorantAndOpenDisc

end Papers.arxiv_2606_23750
