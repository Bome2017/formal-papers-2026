module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "Subset sums of power values over
   Galois rings", arXiv:2610.28837, https://arxiv.org/abs/2610.28837. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Formal Power Series Cycle Sieve and Partition Identities

This module develops the formal power series generating functions, signed exponential truncation
congruences, cycle-partition expansions, modulus majorants, rising-factorial specializations, and
root-of-unity quotient identities used to count fixed-size subsets of power values over Galois
rings under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_28837.prodOneAddSeries` and `coeff_prodOneAddSeries`: finite subset-product
  power series $\prod_{y \in S} (1 + f(y) X)$ and fixed-cardinality subset coefficient expansion.
* `Papers.arxiv_2610_28837.prod_one_add_pow_rootOfUnity` and `coeff_of_one_add_X_mul_eq`: exact
  root-of-unity product and quotient coefficient identities for `(1 - (-X)^p)^m / (1 + X)`.
* `Papers.arxiv_2610_28837.expCycleSeries` and `coeff_prodOneAddSeries_eq_coeff_expCycleSeries`:
  truncated cycle exponential series and signed power-sum truncation identity up to degree $n$.
* `Papers.arxiv_2610_28837.cyclePartitions`, `cycleCount`, and
  `coeff_expCycleSeries_eq_sum_cyclePartitions`: cycle-type tuples $\mathcal{P}_n$, cycle count
  $\ell(k)$, and exact degree-$n$ partition expansion.
* `Papers.arxiv_2610_28837.norm_coeff_expCycleSeries_le` and `norm_coeff_prodOneAddSeries_le`:
  nonnegative majorant bounds for cycle and subset-product coefficients.
* `Papers.arxiv_2610_28837.coeff_expCycleSeries_const` and `sum_cyclePartitions_two_pow`:
  rising-factorial constant-weight evaluation and partition-weight sum $= n + 1$.

## Source correspondence

`manuscript.tex` (`arXiv:2610.28837`):
* Section 5, `\eqref{eq:subsetcoeff}`: `prodOneAddSeries`, `coeff_prodOneAddSeries`,
  `coeff_prodOneAddSeries_one`, `coeff_prodOneAddSeries_of_gt`.
* Section 5, `\eqref{eq:C}` and `\eqref{eq:truncate}`: `expCycleSeries`,
  `coeff_prodOneAddSeries_eq_coeff_expCycleSeries_of_le`,
  `coeff_prodOneAddSeries_eq_coeff_expCycleSeries`.
* Section 5, `\eqref{eq:majorant}`: `norm_coeff_expCycleSeries_le`,
  `norm_coeff_prodOneAddSeries_le`, `coeff_expCycleSeries_nonneg`.
* Section 6, `\eqref{eq:cycles}` and constant-weight rising factorial: `cyclePartitions`,
  `cycleCount`, `coeff_expCycleSeries_eq_sum_cyclePartitions`, `coeff_expCycleSeries_const`.
* Section 8, proof of Theorem 7 (, partition weight sum `= n + 1`):
  `sum_cyclePartitions_const_pow`, `sum_cyclePartitions_two_pow`.
* Appendix B, proof of Proposition 11:
  `prod_one_add_pow_rootOfUnity`, `coeff_of_one_add_X_mul_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_28837

open scoped PowerSeries

/-! ### Section 1: Finite subset-product generating series and root-of-unity quotients -/

/-- The finite subset-product formal power series $\prod_{y \in S} (1 + f(y) X)$ over $\mathbb{C}$
associated to a finite set $S$ and weight function $f : \alpha \to \mathbb{C}$. -/
noncomputable def prodOneAddSeries {α : Type*} (S : Finset α) (f : α → ℂ) : PowerSeries ℂ :=
  ∏ y ∈ S, (1 + PowerSeries.C (f y) * PowerSeries.X)

/-- Unfolding identity for `prodOneAddSeries`. -/
theorem prodOneAddSeries_def {α : Type*} (S : Finset α) (f : α → ℂ) :
    prodOneAddSeries S f = ∏ y ∈ S, (1 + PowerSeries.C (f y) * PowerSeries.X) := by rfl

/-- Over the empty set, `prodOneAddSeries` is the unit power series `1`. -/
@[simp, grind =]
theorem prodOneAddSeries_empty {α : Type*} (f : α → ℂ) :
    prodOneAddSeries (∅ : Finset α) f = 1 := by simp [prodOneAddSeries]

/-- Multiplicative step for `prodOneAddSeries` under `Finset.cons`. -/
theorem prodOneAddSeries_cons {α : Type*} {y : α} {S : Finset α} (hy : y ∉ S) (f : α → ℂ) :
    prodOneAddSeries (S.cons y hy) f =
      (1 + PowerSeries.C (f y) * PowerSeries.X) * prodOneAddSeries S f := by
  rw [prodOneAddSeries, Finset.prod_cons, ← prodOneAddSeries]

/-- The constant coefficient of `prodOneAddSeries S f` is always `1`. -/
@[simp, grind =]
theorem constantCoeff_prodOneAddSeries {α : Type*} (S : Finset α) (f : α → ℂ) :
    PowerSeries.constantCoeff (prodOneAddSeries S f) = 1 := by simp [prodOneAddSeries, map_prod]

/-- The degree-zero coefficient of `prodOneAddSeries S f` is `1`. -/
@[simp, grind =]
theorem coeff_zero_prodOneAddSeries {α : Type*} (S : Finset α) (f : α → ℂ) :
    PowerSeries.coeff 0 (prodOneAddSeries S f) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_prodOneAddSeries]

/-- Fixed-cardinality subset expansion of `prodOneAddSeries`: the coefficient of $X^n$ in
$\prod_{y \in S} (1 + f(y) X)$ equals $\sum_{T \subseteq S,\, |T| = n} \prod_{y \in T} f(y)$. -/
theorem coeff_prodOneAddSeries {α : Type*} (S : Finset α) (f : α → ℂ) (n : ℕ) :
    PowerSeries.coeff n (prodOneAddSeries S f) = ∑ T ∈ S.powersetCard n, ∏ y ∈ T, f y := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero => simp
    | succ n =>
      rw [prodOneAddSeries_empty, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n),
        Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]
  | insert a s ha ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hmul : prodOneAddSeries (insert a s) f =
          prodOneAddSeries s f + PowerSeries.C (f a) * (prodOneAddSeries s f * PowerSeries.X) := by
        rw [prodOneAddSeries, Finset.prod_insert ha, ← prodOneAddSeries]; ring
      rw [hmul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X, ih (n + 1), ih n,
        Finset.powersetCard_succ_insert ha]
      have hdisj : Disjoint (s.powersetCard (n + 1)) ((s.powersetCard n).image (insert a)) := by
        refine Finset.disjoint_left.mpr fun T hT1 hT2 ↦ ?_
        rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp hT1).1 (Finset.mem_insert_self a U))
      have hinj : Set.InjOn (insert a) (s.powersetCard n : Set (Finset α)) := by
        intro U₁ hU₁ U₂ hU₂ hEq
        have ha₁ : a ∉ U₁ := fun h ↦ ha ((Finset.mem_powersetCard.mp hU₁).1 h)
        have ha₂ : a ∉ U₂ := fun h ↦ ha ((Finset.mem_powersetCard.mp hU₂).1 h)
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
          congrArg (fun V ↦ V.erase a) hEq
      rw [Finset.sum_union hdisj, Finset.sum_image hinj, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun U hU ↦
        (Finset.prod_insert (fun h ↦ ha ((Finset.mem_powersetCard.mp hU).1 h))).symm

/-- At constant weight `1`, `prodOneAddSeries S (fun _ ↦ 1)` equals `(1 + X) ^ S.card`. -/
theorem prodOneAddSeries_one {α : Type*} (S : Finset α) :
    prodOneAddSeries S (fun _ ↦ 1) = (1 + PowerSeries.X) ^ S.card := by simp [prodOneAddSeries]

/-- At constant weight `1`, the degree-$n$ coefficient of `prodOneAddSeries` is $\binom{|S|}{n}$. -/
theorem coeff_prodOneAddSeries_one {α : Type*} (S : Finset α) (n : ℕ) :
    PowerSeries.coeff n (prodOneAddSeries S (fun _ ↦ 1)) = (S.card.choose n : ℂ) := by
  rw [coeff_prodOneAddSeries]; simp

/-- When $n > |S|$, the degree-$n$ coefficient of `prodOneAddSeries S f` vanishes. -/
theorem coeff_prodOneAddSeries_of_gt {α : Type*} {S : Finset α} (f : α → ℂ) {n : ℕ}
    (hn : S.card < n) : PowerSeries.coeff n (prodOneAddSeries S f) = 0 := by
  rw [coeff_prodOneAddSeries, Finset.powersetCard_eq_empty.mpr hn, Finset.sum_empty]

private lemma poly_prod_one_add_pow_rootOfUnity {p : ℕ} (hp : 1 ≤ p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) :
    (∏ k ∈ Finset.range p, (1 + Polynomial.C (ζ ^ k) * Polynomial.X)) =
      (1 - (-Polynomial.X : Polynomial ℂ) ^ p) := by
  classical
  let P : Polynomial ℂ := ∏ k ∈ Finset.range p, (1 + Polynomial.C (ζ ^ k) * Polynomial.X)
  let Q : Polynomial ℂ := 1 - (-Polynomial.X : Polynomial ℂ) ^ p
  have hp0 : p ≠ 0 := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp0
  have hP_deg : P.natDegree ≤ p := by
    refine (Polynomial.natDegree_prod_le (Finset.range p) _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ 1) fun k _ ↦ ?_).trans (by simp)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans
      (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le)
  have hQ_deg : Q.natDegree ≤ p :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp [Polynomial.natDegree_pow])
  have hPQ_deg : (P - Q).natDegree ≤ p :=
    (Polynomial.natDegree_sub_le P Q).trans (max_le hP_deg hQ_deg)
  let r : ℕ → ℂ := fun k ↦ -(ζ⁻¹ ^ k)
  let S : Finset ℂ := insert 0 ((Finset.range p).image r)
  have h0_notMem : (0 : ℂ) ∉ (Finset.range p).image r := by
    simp only [Finset.mem_image, Finset.mem_range, r, neg_eq_zero, pow_eq_zero_iff', inv_eq_zero]
    rintro ⟨_, _, hk0, _⟩; exact hζ0 hk0
  have hr_inj : Set.InjOn r (Finset.range p) :=
    fun _ hi _ hj hij ↦ hζ.inv.injOn_pow hi hj (neg_inj.mp hij)
  have hS_card : S.card = p + 1 := by
    rw [Finset.card_insert_of_notMem h0_notMem, Finset.card_image_of_injOn hr_inj,
      Finset.card_range, add_comm]
  have heval : ∀ z ∈ S, (P - Q).eval z = 0 := by
    intro z hz
    rw [Polynomial.eval_sub, sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · simp [P, Q, Polynomial.eval_prod, zero_pow hp0]
    · rcases Finset.mem_image.mp hz' with ⟨k, hk, rfl⟩
      have hPeval : P.eval (r k) = 0 := by
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero hk ?_
        simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, r]
        rw [mul_neg, ← mul_pow, mul_inv_cancel₀ hζ0, one_pow, add_neg_cancel]
      have hQeval : Q.eval (r k) = 0 := by
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
          Polynomial.eval_neg, Polynomial.eval_X, r, neg_neg]
        rw [← pow_mul, mul_comm, pow_mul, hζ.inv.pow_eq_one, one_pow, sub_self]
      rw [hPeval, hQeval]
  by_contra hne
  have hle : S.val ≤ (P - Q).roots := Finset.val_le_iff_val_subset.mpr
    fun z hz ↦ (Polynomial.mem_roots (sub_ne_zero.mpr hne)).mpr (heval z hz)
  have hcard_le : S.card ≤ (P - Q).natDegree :=
    (Multiset.card_le_card hle).trans (Polynomial.card_roots' (P - Q))
  omega

/-- If $\zeta \in \mathbb{C}$ is a primitive $p$-th root of unity ($p \ge 1$), then
$\prod_{k=0}^{p-1} (1 + \zeta^k X) = 1 - (-X)^p$ in $\mathbb{C}\llbracket X \rrbracket$. -/
theorem prod_one_add_pow_rootOfUnity {p : ℕ} (hp : 1 ≤ p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    (∏ k ∈ Finset.range p, (1 + PowerSeries.C (ζ ^ k) * PowerSeries.X)) =
      1 - (-PowerSeries.X : PowerSeries ℂ) ^ p := by
  simpa [map_prod] using congrArg Polynomial.coeToPowerSeries.ringHom
    (poly_prod_one_add_pow_rootOfUnity hp hζ)

private lemma alternating_choose_sum (k L : ℕ) :
    ∑ j ∈ Finset.range (L + 1), (-1 : ℂ) ^ j * ((k + 1).choose j : ℂ) =
      (-1 : ℂ) ^ L * (k.choose L : ℂ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ k L]; push_cast
    rw [pow_succ (-1 : ℂ) L]; ring

/-- If $(1 + X) F = (1 - (-X)^p)^m$ in $\mathbb{C}\llbracket X \rrbracket$ with $p \ge 1$ and
$m \ge 1$, then the degree-$n$ coefficient of $F$ equals
$(-1)^{n + \lfloor n / p \rfloor} \binom{m - 1}{\lfloor n / p \rfloor}$. -/
theorem coeff_of_one_add_X_mul_eq {p m : ℕ} {F : PowerSeries ℂ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hF : (1 + PowerSeries.X) * F = (1 - (-PowerSeries.X : PowerSeries ℂ) ^ p) ^ m) (n : ℕ) :
    PowerSeries.coeff n F = (-1 : ℂ) ^ (n + n / p) * ((m - 1).choose (n / p) : ℂ) := by
  let G : PowerSeries ℂ := PowerSeries.mk fun r ↦ (-1 : ℂ) ^ r
  have hG : G * (1 + PowerSeries.X) = 1 := by
    ext r; cases r with
    | zero => simp [G]
    | succ r =>
      have hr : G * (1 + PowerSeries.X) = G + G * PowerSeries.X := by ring
      rw [hr, map_add, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero r), pow_succ]; ring
  have hFG : F = G * (1 - (-PowerSeries.X : PowerSeries ℂ) ^ p) ^ m := by
    rw [← hF, ← mul_assoc, hG, one_mul]
  have hpow : (1 - (-PowerSeries.X : PowerSeries ℂ) ^ p) ^ m =
      ∑ j ∈ Finset.range (m + 1),
        PowerSeries.C ((-1 : ℂ) ^ j * (-1 : ℂ) ^ (p * j) * (m.choose j : ℂ)) *
          (PowerSeries.X : PowerSeries ℂ) ^ (p * j) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnegX : (-PowerSeries.X : PowerSeries ℂ) = PowerSeries.C (-1 : ℂ) * PowerSeries.X := by
      simp
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, hnegX, ← pow_mul, mul_pow]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
  rw [hFG, hpow, Finset.mul_sum, map_sum]
  have hterm : ∀ j,
      PowerSeries.coeff n (G * (PowerSeries.C ((-1 : ℂ) ^ j * (-1 : ℂ) ^ (p * j) *
        (m.choose j : ℂ)) * (PowerSeries.X : PowerSeries ℂ) ^ (p * j))) =
        if j ≤ n / p then (-1 : ℂ) ^ n * ((-1 : ℂ) ^ j * (m.choose j : ℂ)) else 0 := by
    intro j
    have hcomm : G * (PowerSeries.C ((-1 : ℂ) ^ j * (-1 : ℂ) ^ (p * j) * (m.choose j : ℂ)) *
        (PowerSeries.X : PowerSeries ℂ) ^ (p * j)) =
        PowerSeries.C ((-1 : ℂ) ^ j * (-1 : ℂ) ^ (p * j) * (m.choose j : ℂ)) *
          (G * (PowerSeries.X : PowerSeries ℂ) ^ (p * j)) := by ring
    rw [hcomm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
    have hle_iff : p * j ≤ n ↔ j ≤ n / p := by rw [Nat.le_div_iff_mul_le hp, mul_comm]
    by_cases hj : j ≤ n / p
    · have hpj : p * j ≤ n := hle_iff.mpr hj
      rw [ite_eq_left hpj, ite_eq_left hj, PowerSeries.coeff_mk]
      have hsign : (-1 : ℂ) ^ (p * j) * (-1 : ℂ) ^ (n - p * j) = (-1 : ℂ) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hpj]
      calc
        (-1 : ℂ) ^ j * (-1 : ℂ) ^ (p * j) * (m.choose j : ℂ) * (-1 : ℂ) ^ (n - p * j)
          = (-1 : ℂ) ^ j * (m.choose j : ℂ) * ((-1 : ℂ) ^ (p * j) * (-1 : ℂ) ^ (n - p * j)) := by
            ring
        _ = (-1 : ℂ) ^ n * ((-1 : ℂ) ^ j * (m.choose j : ℂ)) := by rw [hsign]; ring
    · have hpj : ¬p * j ≤ n := fun h ↦ hj (hle_iff.mp h)
      rw [ite_eq_right hpj, ite_eq_right hj, mul_zero]
  simp_rw [hterm]
  have hsum_eq :
      (∑ j ∈ Finset.range (m + 1),
        if j ≤ n / p then (-1 : ℂ) ^ n * ((-1 : ℂ) ^ j * (m.choose j : ℂ)) else 0) =
      ∑ j ∈ Finset.range (n / p + 1), (-1 : ℂ) ^ n * ((-1 : ℂ) ^ j * (m.choose j : ℂ)) := by
    rcases le_or_gt (n / p) m with hLm | hLm
    · rw [← Finset.sum_filter]
      have hfilt : (Finset.range (m + 1)).filter (fun j ↦ j ≤ n / p) = Finset.range (n / p + 1) :=
        by ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
    · trans ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ n * ((-1 : ℂ) ^ j * (m.choose j : ℂ))
      · exact Finset.sum_congr rfl fun j hj ↦
          ite_eq_left (Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hLm.le)
      · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hLm.le)) fun j _ hj_not ↦ ?_
        rw [Finset.mem_range, not_lt] at hj_not
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hj_not)]; simp
  rw [hsum_eq, ← Finset.mul_sum]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  rw [alternating_choose_sum k (n / p), Nat.add_sub_cancel, pow_add]; ring

/-! ### Section 2: Exponential cycle series and truncation identity -/

private noncomputable def cycleArgSeries {A : Type*} [CommRing A] [Algebra ℚ A]
    (n : ℕ) (w : ℕ → A) : PowerSeries A :=
  ∑ i ∈ Finset.Icc 1 n,
    PowerSeries.C (algebraMap ℚ A (1 / (i : ℚ))) * PowerSeries.C (w i) * PowerSeries.X ^ i

/-- The truncated cycle exponential formal power series
$\exp\bigl(\sum_{i=1}^n \frac{w_i}{i} X^i\bigr)$ over a commutative $\mathbb{Q}$-algebra $A$. -/
noncomputable def expCycleSeries {A : Type*} [CommRing A] [Algebra ℚ A]
    (n : ℕ) (w : ℕ → A) : PowerSeries A :=
  (PowerSeries.exp A).subst
    (∑ i ∈ Finset.Icc 1 n,
      PowerSeries.C (algebraMap ℚ A (1 / (i : ℚ))) * PowerSeries.C (w i) * PowerSeries.X ^ i)

/-- Unfolding identity for `expCycleSeries`. -/
theorem expCycleSeries_def {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ) (w : ℕ → A) :
    expCycleSeries n w = (PowerSeries.exp A).subst
      (∑ i ∈ Finset.Icc 1 n,
        PowerSeries.C (algebraMap ℚ A (1 / (i : ℚ))) * PowerSeries.C (w i) *
          PowerSeries.X ^ i) := by rfl

/-- Specialization of `expCycleSeries` over $\mathbb{R}$ in terms of real division $w_i / i$. -/
theorem expCycleSeries_real_eq (n : ℕ) (w : ℕ → ℝ) :
    expCycleSeries n w = (PowerSeries.exp ℝ).subst
      (∑ i ∈ Finset.Icc 1 n, PowerSeries.C (w i / (i : ℝ)) * PowerSeries.X ^ i) := by
  rw [expCycleSeries_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_mul]; congr 2; simp [div_eq_inv_mul, mul_comm]

/-- Specialization of `expCycleSeries` over $\mathbb{C}$ in terms of complex division $w_i / i$. -/
theorem expCycleSeries_complex_eq (n : ℕ) (w : ℕ → ℂ) :
    expCycleSeries n w = (PowerSeries.exp ℂ).subst
      (∑ i ∈ Finset.Icc 1 n, PowerSeries.C (w i / (i : ℂ)) * PowerSeries.X ^ i) := by
  rw [expCycleSeries_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_mul]; congr 2; simp [div_eq_inv_mul, mul_comm]

private lemma constantCoeff_cycleArgSeries {A : Type*} [CommRing A] [Algebra ℚ A]
    (n : ℕ) (w : ℕ → A) : PowerSeries.constantCoeff (cycleArgSeries n w) = 0 := by
  rw [cycleArgSeries, map_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  simp [map_pow, zero_pow (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hi).1)]

private lemma hasSubst_cycleArgSeries {A : Type*} [CommRing A] [Algebra ℚ A]
    (n : ℕ) (w : ℕ → A) : PowerSeries.HasSubst (cycleArgSeries n w) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_cycleArgSeries n w)

private lemma constantCoeff_exp_subst {A : Type*} [CommRing A] [Algebra ℚ A]
    {f : PowerSeries A} (hf : f.constantCoeff = 0) :
    PowerSeries.constantCoeff ((PowerSeries.exp A).subst f) = 1 := by
  change MvPowerSeries.constantCoeff ((PowerSeries.exp A).subst f) = 1
  rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hf,
    PowerSeries.constantCoeff_exp, map_one]

/-- At truncation degree `0`, `expCycleSeries 0 w` is `1`. -/
@[simp, grind =]
theorem expCycleSeries_zero {A : Type*} [CommRing A] [Algebra ℚ A] (w : ℕ → A) :
    expCycleSeries 0 w = 1 := by
  have hIcc : Finset.Icc 1 0 = ∅ := by decide
  rw [expCycleSeries_def, hIcc, Finset.sum_empty, PowerSeries.subst_zero_eq_C_constantCoeff,
    PowerSeries.constantCoeff_exp]; simp

/-- The constant coefficient of `expCycleSeries n w` is `1`. -/
@[simp, grind =]
theorem constantCoeff_expCycleSeries {A : Type*} [CommRing A] [Algebra ℚ A]
    (n : ℕ) (w : ℕ → A) : PowerSeries.constantCoeff (expCycleSeries n w) = 1 :=
  constantCoeff_exp_subst (constantCoeff_cycleArgSeries n w)

/-- The degree-zero coefficient of `expCycleSeries n w` is `1`. -/
@[simp, grind =]
theorem coeff_zero_expCycleSeries {A : Type*} [CommRing A] [Algebra ℚ A]
    (n : ℕ) (w : ℕ → A) : PowerSeries.coeff 0 (expCycleSeries n w) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_expCycleSeries]

private lemma mul_nat_succ_inj_ratAlgebra {A : Type*} [CommRing A] [Algebra ℚ A]
    {x y : A} (m : ℕ) (h : x * (m + 1 : A) = y * (m + 1 : A)) : x = y := by
  have hunit : ((m + 1 : A)) * algebraMap ℚ A (1 / ((m + 1 : ℕ) : ℚ)) = 1 := by
    have hcast : (m + 1 : A) = algebraMap ℚ A ((m + 1 : ℕ) : ℚ) := by push_cast; rfl
    rw [hcast, ← map_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), map_one]
  calc
    x = x * ((m + 1 : A) * algebraMap ℚ A (1 / ((m + 1 : ℕ) : ℚ))) := by rw [hunit, mul_one]
    _ = y * ((m + 1 : A) * algebraMap ℚ A (1 / ((m + 1 : ℕ) : ℚ))) := by
        rw [← mul_assoc, h, mul_assoc]
    _ = y := by rw [hunit, mul_one]

private lemma coeff_eq_of_derivative_trunc {A : Type*} [CommRing A] [Algebra ℚ A]
    {P E H : PowerSeries A} {n : ℕ}
    (h0 : PowerSeries.constantCoeff P = PowerSeries.constantCoeff E)
    (hP : ∀ m < n, PowerSeries.coeff m (d⁄dX P) = PowerSeries.coeff m (P * H))
    (hE : ∀ m < n, PowerSeries.coeff m (d⁄dX E) = PowerSeries.coeff m (E * H)) :
    ∀ k ≤ n, PowerSeries.coeff k P = PowerSeries.coeff k E := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
    | succ m =>
      have hm_lt : m < n := Nat.lt_of_succ_le hk
      have hmul_eq : PowerSeries.coeff m (P * H) = PowerSeries.coeff m (E * H) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp1 : p.1 < m + 1 := by have := Finset.mem_antidiagonal.mp hp; omega
        rw [ih p.1 hp1 (by omega)]
      have hderiv_eq : PowerSeries.coeff m (d⁄dX P) = PowerSeries.coeff m (d⁄dX E) := by
        rw [hP m hm_lt, hmul_eq, ← hE m hm_lt]
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at hderiv_eq
      exact mul_nat_succ_inj_ratAlgebra m hderiv_eq

private lemma derivative_cycleArgSeries {A : Type*} [CommRing A] [Algebra ℚ A]
    (n : ℕ) (w : ℕ → A) :
    d⁄dX (cycleArgSeries n w) =
      ∑ i ∈ Finset.Icc 1 n, PowerSeries.C (w i) * PowerSeries.X ^ (i - 1) := by
  ext m
  rw [PowerSeries.coeff_derivative, cycleArgSeries, map_sum, map_sum]
  have hL :
      (∑ i ∈ Finset.Icc 1 n, PowerSeries.coeff (m + 1)
        (PowerSeries.C (algebraMap ℚ A (1 / (i : ℚ))) * PowerSeries.C (w i) *
          PowerSeries.X ^ i)) * (m + 1 : A) =
      if m + 1 ≤ n then w (m + 1) else 0 := by
    by_cases hmn : m + 1 ≤ n
    · have hmem : m + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hmn⟩
      rw [ite_eq_left hmn, Finset.sum_eq_single (m + 1)]
      · rw [← map_mul, PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl]
        have hcast : (m + 1 : A) = algebraMap ℚ A (((m + 1 : ℕ) : ℚ)) := by push_cast; rfl
        have hne : (((m + 1 : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        calc
          algebraMap ℚ A (1 / ((m + 1 : ℕ) : ℚ)) * w (m + 1) * (m + 1 : A)
            = w (m + 1) * (algebraMap ℚ A (1 / ((m + 1 : ℕ) : ℚ)) * (m + 1 : A)) := by ring
          _ = w (m + 1) * algebraMap ℚ A ((1 / ((m + 1 : ℕ) : ℚ)) * ((m + 1 : ℕ) : ℚ)) := by
              rw [hcast, ← map_mul]
          _ = w (m + 1) := by rw [one_div_mul_cancel hne, map_one, mul_one]
      · intro i _ hi; rw [← map_mul, PowerSeries.coeff_C_mul_X_pow, ite_eq_right hi.symm]
      · intro hnot; exact (hnot hmem).elim
    · rw [ite_eq_right hmn, Finset.sum_eq_zero, zero_mul]
      intro i hi; have hi_le : i ≤ n := (Finset.mem_Icc.mp hi).2
      rw [← map_mul, PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  have hR :
      (∑ i ∈ Finset.Icc 1 n,
        PowerSeries.coeff m (PowerSeries.C (w i) * PowerSeries.X ^ (i - 1))) =
      if m + 1 ≤ n then w (m + 1) else 0 := by
    by_cases hmn : m + 1 ≤ n
    · have hmem : m + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hmn⟩
      rw [ite_eq_left hmn, Finset.sum_eq_single (m + 1)]
      · simp
      · intro i hi hne; have := (Finset.mem_Icc.mp hi).1
        rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by omega)]
      · intro hnot; exact (hnot hmem).elim
    · rw [ite_eq_right hmn]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rcases Finset.mem_Icc.mp hi with ⟨_, _⟩
      rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  rw [hL, hR]

private lemma derivative_expCycleSeries {A : Type*} [CommRing A] [Algebra ℚ A]
    (n : ℕ) (w : ℕ → A) :
    d⁄dX (expCycleSeries n w) =
      expCycleSeries n w * ∑ i ∈ Finset.Icc 1 n, PowerSeries.C (w i) * PowerSeries.X ^ (i - 1) := by
  change d⁄dX ((PowerSeries.exp A).subst (cycleArgSeries n w)) =
    (PowerSeries.exp A).subst (cycleArgSeries n w) * _
  rw [PowerSeries.derivative_subst (hasSubst_cycleArgSeries n w), PowerSeries.derivative_exp,
    derivative_cycleArgSeries]

private lemma derivative_prodOneAddSeries {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℂ) :
    d⁄dX (prodOneAddSeries S f) =
      ∑ y ∈ S, PowerSeries.C (f y) * prodOneAddSeries (S.erase y) f := by
  induction S using Finset.induction_on with
  | empty => simp [prodOneAddSeries]
  | insert a s ha ih =>
    have hprod : prodOneAddSeries (insert a s) f =
        (1 + PowerSeries.C (f a) * PowerSeries.X) * prodOneAddSeries s f := by
      rw [prodOneAddSeries, Finset.prod_insert ha, ← prodOneAddSeries]
    have hderiv_lin : d⁄dX (1 + PowerSeries.C (f a) * PowerSeries.X) = PowerSeries.C (f a) := by
      rw [Derivation.map_add, PowerSeries.derivative_one, zero_add, Derivation.leibniz,
        PowerSeries.derivative_X, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul]; ring
    rw [hprod, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hderiv_lin, ih,
      Finset.sum_insert ha, Finset.erase_insert ha, add_comm]
    congr 1
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hya : y ≠ a := fun h ↦ ha (h ▸ hy)
      have hins : prodOneAddSeries (insert a (s.erase y)) f =
          (1 + PowerSeries.C (f a) * PowerSeries.X) * prodOneAddSeries (s.erase y) f := by
        rw [prodOneAddSeries, Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h)),
          ← prodOneAddSeries]
      rw [Finset.erase_insert_of_ne hya.symm, hins]; ring

private lemma one_add_C_mul_X_geom_sum (z : ℂ) (n : ℕ) :
    (1 + PowerSeries.C z * PowerSeries.X) *
        (∑ j ∈ Finset.range n, PowerSeries.C ((-z) ^ j) * PowerSeries.X ^ j) =
      1 - PowerSeries.C ((-z) ^ n) * PowerSeries.X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ (-z) n]; simp only [map_mul, map_neg]; ring

/-- Truncation congruence up to degree $n$: for every $k \le n$, the degree-$k$ coefficient of
$\prod_{y \in S} (1 + f(y) X)$ equals the degree-$k$ coefficient of
$\exp\bigl(\sum_{i=1}^n \frac{(-1)^{i-1}}{i} (\sum_{y \in S} f(y)^i) X^i\bigr)$. -/
theorem coeff_prodOneAddSeries_eq_coeff_expCycleSeries_of_le {α : Type*}
    (S : Finset α) (f : α → ℂ) (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    PowerSeries.coeff k (prodOneAddSeries S f) =
      PowerSeries.coeff k
        (expCycleSeries n (fun i ↦ (-1 : ℂ) ^ (i - 1) * ∑ y ∈ S, f y ^ i)) := by
  classical
  let w : ℕ → ℂ := fun i ↦ (-1 : ℂ) ^ (i - 1) * ∑ y ∈ S, f y ^ i
  let H : PowerSeries ℂ := ∑ i ∈ Finset.Icc 1 n, PowerSeries.C (w i) * PowerSeries.X ^ (i - 1)
  have hH_eq : H = ∑ y ∈ S, PowerSeries.C (f y) *
      ∑ j ∈ Finset.range n, PowerSeries.C ((-f y) ^ j) * PowerSeries.X ^ j := by
    have hreindex : H = ∑ j ∈ Finset.range n, PowerSeries.C (w (j + 1)) * PowerSeries.X ^ j := by
      refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
      · intro i hi; have := Finset.mem_Icc.mp hi; rw [Finset.mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ hEq
        have := (Finset.mem_Icc.mp hi₁).1; have := (Finset.mem_Icc.mp hi₂).1; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j 1⟩
      · intro i hi; rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1]
    rw [hreindex]
    trans ∑ j ∈ Finset.range n, ∑ y ∈ S,
        PowerSeries.C (f y) * (PowerSeries.C ((-f y) ^ j) * PowerSeries.X ^ j)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [w, Nat.add_sub_cancel, Finset.mul_sum, map_sum PowerSeries.C, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hfy : (-1 : ℂ) ^ j * f y ^ (j + 1) = f y * (-f y) ^ j := by
        rw [pow_succ, neg_eq_neg_one_mul, mul_pow]; ring
      rw [hfy, map_mul, mul_assoc]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
  have hPH_diff : d⁄dX (prodOneAddSeries S f) - prodOneAddSeries S f * H =
      (∑ y ∈ S, PowerSeries.C (f y * (-f y) ^ n) * prodOneAddSeries (S.erase y) f) *
        PowerSeries.X ^ n := by
    rw [derivative_prodOneAddSeries, hH_eq, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hsplit : prodOneAddSeries S f =
        prodOneAddSeries (S.erase y) f * (1 + PowerSeries.C (f y) * PowerSeries.X) := by
      rw [prodOneAddSeries, ← Finset.prod_erase_mul S _ hy, ← prodOneAddSeries]
    calc
      PowerSeries.C (f y) * prodOneAddSeries (S.erase y) f -
          prodOneAddSeries S f * (PowerSeries.C (f y) *
            ∑ j ∈ Finset.range n, PowerSeries.C ((-f y) ^ j) * PowerSeries.X ^ j)
        = PowerSeries.C (f y) * prodOneAddSeries (S.erase y) f -
            PowerSeries.C (f y) * prodOneAddSeries (S.erase y) f *
              ((1 + PowerSeries.C (f y) * PowerSeries.X) *
                ∑ j ∈ Finset.range n, PowerSeries.C ((-f y) ^ j) * PowerSeries.X ^ j) := by
          rw [hsplit]; ring
      _ = PowerSeries.C (f y * (-f y) ^ n) * prodOneAddSeries (S.erase y) f *
            PowerSeries.X ^ n := by rw [one_add_C_mul_X_geom_sum, map_mul]; ring
  refine coeff_eq_of_derivative_trunc (H := H) (n := n) ?_ ?_ ?_ k hk
  · rw [constantCoeff_prodOneAddSeries, constantCoeff_expCycleSeries]
  · intro m hm
    have hzero :
        PowerSeries.coeff m (d⁄dX (prodOneAddSeries S f) - prodOneAddSeries S f * H) = 0 := by
      rw [hPH_diff, PowerSeries.coeff_mul_X_pow', ite_eq_right (by omega)]
    rwa [map_sub, sub_eq_zero] at hzero
  · intro m _; rw [derivative_expCycleSeries]

/-- Signed power-sum exponential truncation identity: the degree-$n$ coefficient of
$\prod_{y \in S} (1 + f(y) X)$ equals the degree-$n$ coefficient of
$\exp\bigl(\sum_{i=1}^n \frac{(-1)^{i-1}}{i} (\sum_{y \in S} f(y)^i) X^i\bigr)$. -/
theorem coeff_prodOneAddSeries_eq_coeff_expCycleSeries {α : Type*}
    (S : Finset α) (f : α → ℂ) (n : ℕ) :
    PowerSeries.coeff n (prodOneAddSeries S f) =
      PowerSeries.coeff n
        (expCycleSeries n (fun i ↦ (-1 : ℂ) ^ (i - 1) * ∑ y ∈ S, f y ^ i)) :=
  coeff_prodOneAddSeries_eq_coeff_expCycleSeries_of_le S f n le_rfl

/-! ### Section 3: Cycle partitions, finite exponential expansion, and majorant bounds -/

/-- The finite set $\mathcal{P}_n$ of cycle-type tuples $k : \mathrm{Fin}\, n \to \mathbb{N}$
satisfying $\sum_{j=0}^{n-1} (j + 1) k_j = n$. -/
def cyclePartitions (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (n + 1)).filter
    (fun k ↦ ∑ j : Fin n, (j.1 + 1) * k j = n)

/-- Unfolding identity for `cyclePartitions`. -/
theorem cyclePartitions_def (n : ℕ) :
    cyclePartitions n = (Fintype.piFinset fun _ : Fin n ↦ Finset.range (n + 1)).filter
      (fun k ↦ ∑ j : Fin n, (j.1 + 1) * k j = n) := by rfl

/-- Membership characterization for `cyclePartitions n`: a tuple
$k : \mathrm{Fin}\, n \to \mathbb{N}$ belongs to $\mathcal{P}_n$ if and only if
$\sum_{j=0}^{n-1} (j + 1) k_j = n$. -/
@[simp, grind =]
theorem mem_cyclePartitions_iff {n : ℕ} {k : Fin n → ℕ} :
    k ∈ cyclePartitions n ↔ ∑ j : Fin n, (j.1 + 1) * k j = n := by
  rw [cyclePartitions, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun hk ↦ ⟨fun j ↦ ?_, hk⟩⟩
  rw [Finset.mem_range]
  have hj : k j ≤ (j.1 + 1) * k j := Nat.le_mul_of_pos_left (k j) (Nat.succ_pos j.1)
  have hsum : (j.1 + 1) * k j ≤ ∑ i : Fin n, (i.1 + 1) * k i :=
    Finset.single_le_sum (f := fun i : Fin n ↦ (i.1 + 1) * k i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- For every $n \ge 0$, the set of cycle partitions `cyclePartitions n` is nonempty. -/
theorem cyclePartitions_nonempty (n : ℕ) : (cyclePartitions n).Nonempty := by
  refine ⟨fun j ↦ if j.1 = 0 then n else 0, ?_⟩
  rw [mem_cyclePartitions_iff]
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_eq_single ⟨0, Nat.succ_pos m⟩]
    · simp
    · intro j _ hj; simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Total number of cycles $\ell(k) = \sum_{j=0}^{n-1} k_j$ in a cycle-type tuple $k$. -/
def cycleCount {n : ℕ} (k : Fin n → ℕ) : ℕ := ∑ j : Fin n, k j

/-- Unfolding identity for `cycleCount`. -/
theorem cycleCount_def {n : ℕ} (k : Fin n → ℕ) : cycleCount k = ∑ j : Fin n, k j := by rfl

/-- Every cycle partition of $n$ has total cycle count $\ell(k) \le n$. -/
theorem cycleCount_le_of_mem {n : ℕ} {k : Fin n → ℕ} (hk : k ∈ cyclePartitions n) :
    cycleCount k ≤ n := by
  rw [mem_cyclePartitions_iff] at hk
  exact (Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left (k j) (Nat.succ_pos j.1)).trans hk.le

/-- For $n \ge 1$, every cycle partition of $n$ has at least one cycle ($\ell(k) \ge 1$). -/
theorem cycleCount_pos_of_mem {n : ℕ} {k : Fin n → ℕ} (hn : 1 ≤ n) (hk : k ∈ cyclePartitions n) :
    1 ≤ cycleCount k := by
  by_contra h0
  have hzero : cycleCount k = 0 := by omega
  rw [cycleCount, Finset.sum_eq_zero_iff] at hzero
  rw [mem_cyclePartitions_iff] at hk
  have hsum0 : ∑ j : Fin n, (j.1 + 1) * k j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hzero j hj, mul_zero]
  omega

private lemma exp_subst_add {A : Type*} [CommRing A] [Algebra ℚ A]
    {f g : PowerSeries A} (hf : f.constantCoeff = 0) (hg : g.constantCoeff = 0) :
    (PowerSeries.exp A).subst (f + g) =
      (PowerSeries.exp A).subst f * (PowerSeries.exp A).subst g := by
  have hfg : (f + g).constantCoeff = 0 := by simp [hf, hg]
  have hs_f : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf
  have hs_g : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  have hs_fg : PowerSeries.HasSubst (f + g) := PowerSeries.HasSubst.of_constantCoeff_zero' hfg
  let L : PowerSeries A := (PowerSeries.exp A).subst (f + g)
  let R : PowerSeries A := (PowerSeries.exp A).subst f * (PowerSeries.exp A).subst g
  have h0 : L.constantCoeff = R.constantCoeff := by
    simp [L, R, map_mul, constantCoeff_exp_subst, hf, hg, hfg]
  have hdL : d⁄dX L = L * (d⁄dX f + d⁄dX g) := by
    change d⁄dX ((PowerSeries.exp A).subst (f + g)) = _
    rw [PowerSeries.derivative_subst hs_fg, PowerSeries.derivative_exp, Derivation.map_add]
  have hdR : d⁄dX R = R * (d⁄dX f + d⁄dX g) := by
    change d⁄dX ((PowerSeries.exp A).subst f * (PowerSeries.exp A).subst g) = _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_subst hs_f,
      PowerSeries.derivative_subst hs_g, PowerSeries.derivative_exp]; ring
  ext k
  exact coeff_eq_of_derivative_trunc (H := d⁄dX f + d⁄dX g) (n := k) h0
    (fun m _ ↦ by rw [hdL]) (fun m _ ↦ by rw [hdR]) k le_rfl

private lemma exp_subst_sum {A : Type*} [CommRing A] [Algebra ℚ A]
    {ι : Type*} (s : Finset ι) (F : ι → PowerSeries A)
    (hF : ∀ i ∈ s, (F i).constantCoeff = 0) :
    (PowerSeries.exp A).subst (∑ i ∈ s, F i) = ∏ i ∈ s, (PowerSeries.exp A).subst (F i) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, PowerSeries.subst_zero_eq_C_constantCoeff,
      PowerSeries.constantCoeff_exp]; simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    have ha0 : (F a).constantCoeff = 0 := hF a (Finset.mem_cons_self a s)
    have hs0 : (∑ i ∈ s, F i).constantCoeff = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun i hi ↦ hF i (Finset.mem_cons_of_mem hi)
    rw [exp_subst_add ha0 hs0, ih (fun i hi ↦ hF i (Finset.mem_cons_of_mem hi))]

private lemma coeff_exp_subst_monomial {A : Type*} [CommRing A] [Algebra ℚ A]
    (c : A) {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    PowerSeries.coeff m ((PowerSeries.exp A).subst (PowerSeries.C c * PowerSeries.X ^ r)) =
      if r ∣ m then algebraMap ℚ A (1 / ((m / r).factorial : ℚ)) * c ^ (m / r) else 0 := by
  have hr0 : r ≠ 0 := by omega
  have hconst : (PowerSeries.C c * (PowerSeries.X : PowerSeries A) ^ r).constantCoeff = 0 := by
    simp [map_pow, zero_pow hr0]
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hconst)]
  have hpow : ∀ d : ℕ, (PowerSeries.C c * (PowerSeries.X : PowerSeries A) ^ r) ^ d =
      PowerSeries.C (c ^ d) * PowerSeries.X ^ (r * d) :=
    fun d ↦ by rw [mul_pow, ← map_pow, ← pow_mul]
  split_ifs with hdvd
  · rw [finsum_eq_single _ (m / r)]
    · rw [PowerSeries.coeff_exp, hpow, PowerSeries.coeff_C_mul_X_pow,
        ite_eq_left (Nat.mul_div_cancel' hdvd).symm, smul_eq_mul]
    · intro d hd
      have hne : m ≠ r * d := fun hEq ↦ hd (by rw [hEq, Nat.mul_div_cancel_left d hr])
      rw [hpow, PowerSeries.coeff_C_mul_X_pow, ite_eq_right hne, smul_zero]
  · refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    have hne : m ≠ r * d := fun hEq ↦ hdvd ⟨d, hEq⟩
    rw [hpow, PowerSeries.coeff_C_mul_X_pow, ite_eq_right hne, smul_zero]

/-- Exact cycle-partition expansion of `expCycleSeries` over any commutative $\mathbb{Q}$-algebra:
$[X^n]\exp(\sum_{i=1}^n \frac{w_i}{i} X^i) = \sum_{k \in \mathcal{P}_n} \prod_{j=0}^{n-1}
\frac{w_{j+1}^{k_j}}{(j+1)^{k_j} k_j!}$. -/
theorem coeff_expCycleSeries_eq_sum_cyclePartitions {A : Type*} [CommRing A] [Algebra ℚ A]
    (n : ℕ) (w : ℕ → A) :
    PowerSeries.coeff n (expCycleSeries n w) = ∑ k ∈ cyclePartitions n, ∏ j : Fin n,
      algebraMap ℚ A (1 / (((j.1 + 1) ^ k j * (k j).factorial : ℕ) : ℚ)) * w (j.1 + 1) ^ k j := by
  let term : Fin n → PowerSeries A := fun j ↦
    PowerSeries.C (algebraMap ℚ A (1 / ((j.1 + 1 : ℕ) : ℚ)) * w (j.1 + 1)) *
      PowerSeries.X ^ (j.1 + 1)
  have hsum_eq : cycleArgSeries n w = ∑ j : Fin n, term j := by
    rw [cycleArgSeries]
    refine Finset.sum_bij (fun i hi ↦ (⟨i - 1, by
        have := Finset.mem_Icc.mp hi; omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ hEq
      have := (Finset.mem_Icc.mp hi₁).1; have := (Finset.mem_Icc.mp hi₂).1
      have hval := congrArg Fin.val hEq; dsimp at hval; omega
    · intro j _; exact ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; simp⟩
    · intro i hi; dsimp [term]; rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1, map_mul]
  change PowerSeries.coeff n ((PowerSeries.exp A).subst (cycleArgSeries n w)) = _
  rw [hsum_eq, exp_subst_sum Finset.univ term (fun j _ ↦ by
    simp [term, map_pow, zero_pow (Nat.succ_ne_zero j.1)]), PowerSeries.coeff_prod]
  let D : Finset (Fin n →₀ ℕ) := (Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) n).filter
    (fun l ↦ ∀ j : Fin n, (j.1 + 1) ∣ l j)
  have hfilter :
      (∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) n,
        ∏ j ∈ (Finset.univ : Finset (Fin n)),
          PowerSeries.coeff (l j) ((PowerSeries.exp A).subst (term j))) =
      ∑ l ∈ D, ∏ j ∈ (Finset.univ : Finset (Fin n)),
        PowerSeries.coeff (l j) ((PowerSeries.exp A).subst (term j)) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun l hl hnot ↦ ?_
    rw [Finset.mem_filter] at hnot; push Not at hnot; obtain ⟨j, hj_ndvd⟩ := hnot hl
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [coeff_exp_subst_monomial _ (Nat.succ_le_succ (Nat.zero_le j.1)) (l j), ite_eq_right hj_ndvd]
  rw [hfilter]
  refine Finset.sum_bij' (fun l _ ↦ fun j : Fin n ↦ l j / (j.1 + 1))
    (fun k _ ↦ Finsupp.equivFunOnFinite.symm (fun j : Fin n ↦ (j.1 + 1) * k j)) ?_ ?_ ?_ ?_ ?_
  · intro l hl; rcases Finset.mem_filter.mp hl with ⟨hl_anti, hl_dvd⟩
    rw [Finset.mem_finsuppAntidiag] at hl_anti; rw [mem_cyclePartitions_iff]
    exact (Finset.sum_congr rfl fun j _ ↦ Nat.mul_div_cancel' (hl_dvd j)).trans hl_anti.1
  · intro k hk; rw [mem_cyclePartitions_iff] at hk
    refine Finset.mem_filter.mpr ⟨?_, fun _ ↦ by simp⟩
    rw [Finset.mem_finsuppAntidiag]; exact ⟨by simpa using hk, Finset.subset_univ _⟩
  · intro l hl; rcases Finset.mem_filter.mp hl with ⟨_, hl_dvd⟩
    ext j; simpa using Nat.mul_div_cancel' (hl_dvd j)
  · intro k _; ext j; simp
  · intro l hl; rcases Finset.mem_filter.mp hl with ⟨_, hl_dvd⟩
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [coeff_exp_subst_monomial _ (Nat.succ_le_succ (Nat.zero_le j.1)) (l j),
      ite_eq_left (hl_dvd j), mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
    congr 2; rw [one_div_pow, one_div_mul_one_div]; push_cast; ring

/-- Specialization of `coeff_expCycleSeries_eq_sum_cyclePartitions` to real weights. -/
theorem coeff_expCycleSeries_real_eq_sum_cyclePartitions (n : ℕ) (B : ℕ → ℝ) :
    PowerSeries.coeff n (expCycleSeries n B) = ∑ k ∈ cyclePartitions n,
      ∏ j : Fin n, B (j.1 + 1) ^ k j / (((j.1 + 1 : ℝ) ^ k j) * ((k j).factorial : ℝ)) := by
  rw [coeff_expCycleSeries_eq_sum_cyclePartitions]
  exact Finset.sum_congr rfl fun k _ ↦
    Finset.prod_congr rfl fun j _ ↦ by simp [div_eq_inv_mul, mul_comm]

/-- Specialization of `coeff_expCycleSeries_eq_sum_cyclePartitions` to complex weights. -/
theorem coeff_expCycleSeries_complex_eq_sum_cyclePartitions (n : ℕ) (w : ℕ → ℂ) :
    PowerSeries.coeff n (expCycleSeries n w) = ∑ k ∈ cyclePartitions n,
      ∏ j : Fin n, w (j.1 + 1) ^ k j / (((j.1 + 1 : ℂ) ^ k j) * ((k j).factorial : ℂ)) := by
  rw [coeff_expCycleSeries_eq_sum_cyclePartitions]
  exact Finset.sum_congr rfl fun k _ ↦
    Finset.prod_congr rfl fun j _ ↦ by simp [div_eq_inv_mul, mul_comm]

/-- Nonnegativity of `coeff n (expCycleSeries n B)` when $B_i \ge 0$ for $1 \le i \le n$. -/
theorem coeff_expCycleSeries_nonneg {n : ℕ} {B : ℕ → ℝ} (hB : ∀ i ∈ Finset.Icc 1 n, 0 ≤ B i) :
    0 ≤ PowerSeries.coeff n (expCycleSeries n B) := by
  rw [coeff_expCycleSeries_real_eq_sum_cyclePartitions]
  refine Finset.sum_nonneg fun k _ ↦ Finset.prod_nonneg fun j _ ↦ ?_
  have hB_nonneg : 0 ≤ B (j.1 + 1) := hB (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  positivity

/-- Modulus majorant inequality for `expCycleSeries` when $\|w_i\| \le B_i$ for $1 \le i \le n$. -/
theorem norm_coeff_expCycleSeries_le {n : ℕ} {w : ℕ → ℂ} {B : ℕ → ℝ}
    (hwB : ∀ i ∈ Finset.Icc 1 n, ‖w i‖ ≤ B i) :
    ‖PowerSeries.coeff n (expCycleSeries n w)‖ ≤ PowerSeries.coeff n (expCycleSeries n B) := by
  rw [coeff_expCycleSeries_complex_eq_sum_cyclePartitions,
    coeff_expCycleSeries_real_eq_sum_cyclePartitions]
  refine (norm_sum_le (cyclePartitions n) _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_prod]; gcongr with j
  have hw_le : ‖w (j.1 + 1)‖ ≤ B (j.1 + 1) :=
    hwB (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hpow_le : ‖w (j.1 + 1)‖ ^ k j ≤ B (j.1 + 1) ^ k j := pow_le_pow_left₀ (norm_nonneg _) hw_le _
  have hden_pos : (0 : ℝ) < ((j.1 + 1 : ℝ) ^ k j) * ((k j).factorial : ℝ) := by
    have : 0 < (k j).factorial := Nat.factorial_pos (k j); positivity
  have hden_norm : ‖(((j.1 + 1 : ℂ) ^ k j) * ((k j).factorial : ℂ))‖ =
      ((j.1 + 1 : ℝ) ^ k j) * ((k j).factorial : ℝ) := by
    have hcast : (((j.1 + 1 : ℂ) ^ k j) * ((k j).factorial : ℂ)) =
        ((((j.1 + 1 : ℝ) ^ k j) * ((k j).factorial : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  rw [norm_div, norm_pow, hden_norm]; exact div_le_div_of_nonneg_right hpow_le hden_pos.le

/-- Subset-product modulus majorant inequality: if $\bigl\|\sum_{y \in S} f(y)^i\bigr\| \le B_i$
for all $1 \le i \le n$, then $\bigl\|[X^n]\prod_{y \in S} (1 + f(y) X)\bigr\|$ is bounded above by
$[X^n]\exp\bigl(\sum_{i=1}^n \frac{B_i}{i} X^i\bigr)$. -/
theorem norm_coeff_prodOneAddSeries_le {α : Type*} {S : Finset α} {f : α → ℂ} {n : ℕ} {B : ℕ → ℝ}
    (hfB : ∀ i ∈ Finset.Icc 1 n, ‖∑ y ∈ S, f y ^ i‖ ≤ B i) :
    ‖PowerSeries.coeff n (prodOneAddSeries S f)‖ ≤ PowerSeries.coeff n (expCycleSeries n B) := by
  rw [coeff_prodOneAddSeries_eq_coeff_expCycleSeries]
  refine norm_coeff_expCycleSeries_le fun i hi ↦ ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact hfB i hi

/-! ### Section 4: Rising-factorial evaluation and exact partition-weight sum -/

private noncomputable def risingFactorialSeries (B : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ (∏ j ∈ Finset.range k, (B + (j : ℝ))) / (k.factorial : ℝ)

private lemma coeff_derivative_risingFactorialSeries (B : ℝ) (k : ℕ) :
    PowerSeries.coeff k (d⁄dX (risingFactorialSeries B)) =
      (B + (k : ℝ)) * PowerSeries.coeff k (risingFactorialSeries B) := by
  rw [PowerSeries.coeff_derivative, risingFactorialSeries, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, Finset.prod_range_succ, Nat.factorial_succ]
  have hfac : ((k.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsucc : ((k : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp

private lemma one_sub_X_mul_derivative_risingFactorialSeries (B : ℝ) :
    (1 - PowerSeries.X) * d⁄dX (risingFactorialSeries B) =
      PowerSeries.C B * risingFactorialSeries B := by
  ext m; cases m with
  | zero =>
    have h0 : (1 - (PowerSeries.X : PowerSeries ℝ)) * d⁄dX (risingFactorialSeries B) =
        d⁄dX (risingFactorialSeries B) - d⁄dX (risingFactorialSeries B) * PowerSeries.X := by ring
    rw [h0, map_sub, PowerSeries.coeff_zero_mul_X, sub_zero,
      coeff_derivative_risingFactorialSeries, PowerSeries.coeff_C_mul]; simp
  | succ m =>
    have h1 : (1 - (PowerSeries.X : PowerSeries ℝ)) * d⁄dX (risingFactorialSeries B) =
        d⁄dX (risingFactorialSeries B) - d⁄dX (risingFactorialSeries B) * PowerSeries.X := by ring
    rw [h1, map_sub, PowerSeries.coeff_succ_mul_X, coeff_derivative_risingFactorialSeries,
      coeff_derivative_risingFactorialSeries, PowerSeries.coeff_C_mul]
    have hrec : ((m : ℝ) + 1) * PowerSeries.coeff (m + 1) (risingFactorialSeries B) =
        (B + (m : ℝ)) * PowerSeries.coeff m (risingFactorialSeries B) := by
      rw [risingFactorialSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        Finset.prod_range_succ, Nat.factorial_succ]
      have hfac : ((m.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hsucc : ((m : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp
    push_cast; linarith

/-- At constant weight $B \in \mathbb{R}$, every coefficient of `expCycleSeries n (fun _ ↦ B)` of
degree $k \le n$ equals the rising-factorial quotient $\frac{B(B+1)\cdots(B+k-1)}{k!}$. -/
theorem coeff_expCycleSeries_const_of_le (n : ℕ) (B : ℝ) {k : ℕ} (hk : k ≤ n) :
    PowerSeries.coeff k (expCycleSeries n (fun _ ↦ B)) =
      (∏ j ∈ Finset.range k, (B + (j : ℝ))) / (k.factorial : ℝ) := by
  let U : PowerSeries ℝ := PowerSeries.mk fun _ ↦ (1 : ℝ)
  have hU : U * (1 - PowerSeries.X) = 1 := by
    ext m; cases m with
    | zero => simp [U]
    | succ m =>
      have hm : U * (1 - PowerSeries.X) = U - U * PowerSeries.X := by ring
      rw [hm, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        sub_self, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m)]
  have hdR : d⁄dX (risingFactorialSeries B) = risingFactorialSeries B * (PowerSeries.C B * U) := by
    rw [← one_mul (d⁄dX (risingFactorialSeries B)), ← hU, mul_assoc,
      one_sub_X_mul_derivative_risingFactorialSeries]; ring
  let Hn : PowerSeries ℝ := ∑ i ∈ Finset.Icc 1 n, PowerSeries.C B * PowerSeries.X ^ (i - 1)
  have hHn_coeff : ∀ j < n, PowerSeries.coeff j Hn = PowerSeries.coeff j (PowerSeries.C B * U) := by
    intro j hj
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, mul_one]; simp only [Hn, map_sum]
    have hmem : j + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (j + 1)]
    · simp
    · intro i hi hne; have := (Finset.mem_Icc.mp hi).1
      rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · intro hnot; exact (hnot hmem).elim
  have hEq := coeff_eq_of_derivative_trunc
    (P := expCycleSeries n (fun _ ↦ B)) (E := risingFactorialSeries B) (H := PowerSeries.C B * U)
    (n := n) (by simp [risingFactorialSeries])
    (fun m hm ↦ by
      rw [derivative_expCycleSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp2 : p.2 < n := by have := Finset.mem_antidiagonal.mp hp; omega
      rw [hHn_coeff p.2 hp2])
    (fun m _ ↦ by rw [hdR]) k hk
  simpa [risingFactorialSeries] using hEq

/-- Rising-factorial evaluation at constant weight $B \in \mathbb{R}$:
$[X^n]\exp(\sum_{i=1}^n \frac{B}{i} X^i) = \frac{\prod_{j=0}^{n-1} (B + j)}{n!}$. -/
theorem coeff_expCycleSeries_const (n : ℕ) (B : ℝ) :
    PowerSeries.coeff n (expCycleSeries n (fun _ ↦ B)) =
      (∏ j ∈ Finset.range n, (B + (j : ℝ))) / (n.factorial : ℝ) :=
  coeff_expCycleSeries_const_of_le n B le_rfl

/-- General constant-base partition-weight identity over $\mathcal{P}_n$:
$\sum_{k \in \mathcal{P}_n} \frac{B^{\ell(k)}}{\prod_{j=0}^{n-1} (j+1)^{k_j} k_j!}
  = \frac{\prod_{j=0}^{n-1} (B + j)}{n!}$. -/
theorem sum_cyclePartitions_const_pow (n : ℕ) (B : ℝ) :
    (∑ k ∈ cyclePartitions n,
      (B ^ cycleCount k) / (∏ j : Fin n, ((j.1 + 1 : ℝ) ^ k j) * ((k j).factorial : ℝ))) =
      (∏ j ∈ Finset.range n, (B + (j : ℝ))) / (n.factorial : ℝ) := by
  rw [← coeff_expCycleSeries_const n B, coeff_expCycleSeries_real_eq_sum_cyclePartitions]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cycleCount, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]

/-- Exact partition-weight sum at base $2$:
$\sum_{k \in \mathcal{P}_n} \frac{2^{\ell(k)}}{\prod_{j=0}^{n-1} (j+1)^{k_j} k_j!} = n + 1$. -/
theorem sum_cyclePartitions_two_pow (n : ℕ) :
    (∑ k ∈ cyclePartitions n, ((2 : ℝ) ^ cycleCount k) /
      (∏ j : Fin n, ((j.1 + 1 : ℝ) ^ k j) * ((k j).factorial : ℝ))) = (n : ℝ) + 1 := by
  rw [sum_cyclePartitions_const_pow n 2]
  have hprod : (∏ j ∈ Finset.range n, ((2 : ℝ) + (j : ℝ))) = ((n + 1).factorial : ℝ) := by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ (m + 1)]; push_cast; ring
  rw [hprod, Nat.factorial_succ n]
  have hfac : ((n.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast; field_simp

end Papers.arxiv_2610_28837

end
