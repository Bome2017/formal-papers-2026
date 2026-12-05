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
public import Papers.arxiv_2610_28186.SeriesTools
public import Papers.arxiv_2610_28186.LatticeFactorization
public import Papers.arxiv_2610_28186.Symmetries
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Papers.arxiv_2610_28186.NineFactorsPositivity
import Papers.arxiv_2610_28186.NineFactorsObstruction
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp Nine-Factor Theorem, Nine-Color Convolution, and Finite Differences

Formalization of the full iff statement of Theorem `thm:nine-factors` (Equations
`eq:sharp-nine-intro` and `eq:G9-def`) and Section 11.4 (Corollaries `cor:convolution` and
`cor:finite-differences`, Equations `eq:convolution`, `eq:finite-differences`, and
`eq:mixed-differences`) of `arXiv:2610.28186`:

- **Theorem `thm:nine-factors` (Sharp Euler-factor positivity)**:
  for every $M \in \mathbb{N}$,
  $D(q)^M \Psi(u, z, q) / [5]_z \in \mathbb{N}[u, u^{-1}, z, z^{-1}][[q]] \iff M \le 9$,
  and $\mathcal{G}_9(u, z, q) = D(q)^9 \Psi(u, z, q) / [5]_z = \Omega(u, z, q) / ([5]_z D(q))$
  has nonnegative integer coefficients.
- **Corollary `cor:convolution` (Nine-color convolution)**:
  with $p^{(9)}(m)$ counting ordered nine-tuples of partitions of total size $m$ and
  $G_{d, j}(z) = [q^d u^j] \mathcal{G}_9(u, z, q)$,
  $H_{n, j}(z) = \sum_{m = 0}^{\lfloor n / 2 \rfloor} p^{(9)}(m) G_{n + 1 - 2m, j}(z)$.
- **Corollary `cor:finite-differences` (Mixed and single-step finite differences)**:
  for any sequence $(r_d)_{d \ge 1}$ with $0 \le r_d \le 9$,
  $\prod_{d \ge 1} (1 - q^{2d})^{r_d} (\Psi(u, z, q) / [5]_z) \in
  \mathbb{N}[u, u^{-1}, z, z^{-1}][[q]]$, and specializing to a single $d \ge 1$ and $r \le 9$
  gives $\sum_{v = 0}^r (-1)^v \binom{r}{v} H_{n - 2dv, j}(z) \in \mathbb{N}[z, z^{-1}]$,
  including monotonicity $H_{n + 2d, j} \ge H_{n, j}$ and convexity
  $H_{n + 4d, j} - 2 H_{n + 2d, j} + H_{n, j} \ge 0$.

All results are proved under standard Lean axioms.

## Main declarations

- `nineFactorSeries_eq_eulerDUZQ_pow_nine_mul`,
  `fiveCyclotomic_mul_eulerDUZQ_pow_mul_quotientSeries`,
  `isNonnegUZQ_eulerDUZQ_pow_mul_quotientSeries_iff`: Theorem `thm:nine-factors`.
- `nineColorPartitionCount`, `coeff_eulerEInv_pow_nine`, `nineFactorCoeff`,
  `isNonnegLaurent_nineFactorCoeff`, `nineFactorCoeff_zero`,
  `crankQuotient_eq_nineColor_convolution`: Corollary `cor:convolution`.
- `mixedDiffProdZ`, `coeff_mixedDiffProdZ_eq_prod_of_le`, `mixedDiffProdZ_mul_eulerProd`,
  `mixedDiffProdZ_eq_eulerE_pow_nine_mul`, `mixedDiffProd`,
  `mixedDiffProd_mul_quotientSeries_eq`, `isNonnegUZQ_mixedDiffProd_mul_quotientSeries`,
  `isNonnegLaurent_finite_differences`, `isNonnegLaurent_crankQuotient_sub`,
  `isNonnegLaurent_crankQuotient_second_diff`: Corollary `cor:finite-differences` and its
  monotonicity and convexity consequences.

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`), Section 1
  (Theorem `thm:nine-factors`, Equations `eq:sharp-nine-intro` and `eq:G9-def`) and Section 11.4
  (Corollaries `cor:convolution` and `cor:finite-differences`, Equations `eq:convolution`,
  `eq:finite-differences`, and `eq:mixed-differences`).
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial

/-! ### 1. Theorem `thm:nine-factors`: sharp Euler-factor positivity -/

/-- Relation $\mathcal{G}_9(u, z, q) = D(q)^9 (\Psi(u, z, q) / [5]_z)$ (Equation `eq:G9-def`). -/
theorem nineFactorSeries_eq_eulerDUZQ_pow_nine_mul :
    nineFactorSeries = eulerDUZQ ^ 9 * quotientSeries := by
  rw [quotientSeries_def, nineFactorSeries_def]
  calc bareQuotientSeries * eulerDInvUZQ
      = bareQuotientSeries * eulerDInvUZQ * (eulerDUZQ * eulerDInvUZQ) ^ 9 := by
          rw [eulerDUZQ_mul_eulerDInvUZQ, one_pow, mul_one]
    _ = eulerDUZQ ^ 9 * (bareQuotientSeries * eulerDInvUZQ ^ 10) := by
          rw [mul_pow]; ring

/-- Relation $\Psi(u, z, q) / [5]_z = \mathcal{G}_9(u, z, q) D(q)^{-9}$ (Equation `eq:G9-def`).
-/
theorem quotientSeries_eq_nineFactorSeries_mul :
    quotientSeries = nineFactorSeries * eulerDInvUZQ ^ 9 := by
  rw [quotientSeries_def, nineFactorSeries_def]; ring

/-- Multiplicative identity $[5]_z (D(q)^M (\Psi(u, z, q) / [5]_z)) = D(q)^M \Psi(u, z, q)$
for every $M \in \mathbb{N}$ (Theorem `thm:nine-factors`). -/
theorem fiveCyclotomic_mul_eulerDUZQ_pow_mul_quotientSeries (M : ℕ) :
    liftLaurentZToUZQ fiveCyclotomic * (eulerDUZQ ^ M * quotientSeries) =
      eulerDUZQ ^ M * jointSeries := by
  calc liftLaurentZToUZQ fiveCyclotomic * (eulerDUZQ ^ M * quotientSeries)
      = eulerDUZQ ^ M * (liftLaurentZToUZQ fiveCyclotomic * quotientSeries) := by ring
    _ = eulerDUZQ ^ M * jointSeries := by rw [fiveCyclotomic_mul_quotientSeries]

/-- **Theorem `thm:nine-factors`** (Equation `eq:sharp-nine-intro`, sharp Euler-factor
positivity): for every nonnegative integer $M$,
$D(q)^M \Psi(u, z, q) / [5]_z \in \mathbb{N}[u, u^{-1}, z, z^{-1}][[q]] \iff M \le 9$. -/
theorem isNonnegUZQ_eulerDUZQ_pow_mul_quotientSeries_iff (M : ℕ) :
    IsNonnegUZQ (eulerDUZQ ^ M * quotientSeries) ↔ M ≤ 9 :=
  ⟨le_nine_of_isNonnegUZQ_eulerDUZQ_pow_mul_quotientSeries,
    isNonnegUZQ_eulerDUZQ_pow_mul_quotientSeries⟩

/-! ### 2. Corollary `cor:convolution`: nine-color convolution -/

private abbrev colorPartitions (k m : ℕ) : Type :=
  {p : Fin k → YoungDiagram // ∑ i : Fin k, (p i).card = m}

private def colorPartitionsSuccEquiv (k m : ℕ) :
    colorPartitions (k + 1) m ≃
      Σ x : Finset.antidiagonal m,
        colorPartitions k x.1.1 × {μ : YoungDiagram // μ.card = x.1.2} where
  toFun p :=
    ⟨⟨(∑ i : Fin k, (p.1 i.castSucc).card, (p.1 (Fin.last k)).card),
        Finset.mem_antidiagonal.mpr
          (by dsimp; rw [← Fin.sum_univ_castSucc (fun i ↦ (p.1 i).card)]; exact p.2)⟩,
      ⟨fun i ↦ p.1 i.castSucc, rfl⟩,
      ⟨p.1 (Fin.last k), rfl⟩⟩
  invFun q :=
    ⟨Fin.snoc (α := fun _ ↦ YoungDiagram) q.2.1.1 q.2.2.1, by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [q.2.1.2, q.2.2.2]
      exact Finset.mem_antidiagonal.mp q.1.2⟩
  left_inv p := by
    apply Subtype.ext
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv q := by
    rcases q with ⟨⟨⟨a, b⟩, hab⟩, ⟨p, hp⟩, ⟨μ, hμ⟩⟩
    have ha : (∑ i : Fin k, (Fin.snoc (α := fun _ ↦ YoungDiagram) p μ i.castSucc).card) = a := by
      simpa using hp
    have hb : (Fin.snoc (α := fun _ ↦ YoungDiagram) p μ (Fin.last k)).card = b := by
      simpa using hμ
    refine Sigma.ext (Subtype.ext (Prod.ext ha hb)) ?_
    subst ha
    subst hb
    exact heq_of_eq (Prod.ext (Subtype.ext (funext fun i ↦ by simp))
      (Subtype.ext (by simp)))

private lemma finite_and_coeff_eulerEInv_pow (k : ℕ) :
    ∀ m : ℕ, Finite (colorPartitions k m) ∧
      (eulerEInv ^ k).coeff m = (Nat.card (colorPartitions k m) : ℤ) := by
  induction k with
  | zero =>
    intro m
    by_cases hm : m = 0
    · subst hm
      have _ : Unique (colorPartitions 0 0) :=
        { default := ⟨Fin.elim0, by simp⟩
          uniq := fun p ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
      refine ⟨inferInstance, ?_⟩
      simp [PowerSeries.coeff_one]
    · have _ : IsEmpty (colorPartitions 0 m) :=
        ⟨fun p ↦ hm (by simpa using p.2.symm)⟩
      refine ⟨inferInstance, ?_⟩
      simp [PowerSeries.coeff_one, hm]
  | succ k ih =>
    intro m
    have hfin_part : ∀ n : ℕ, Finite {μ : YoungDiagram // μ.card = n} := fun n ↦
      Finite.of_equiv (Nat.Partition n) YoungDiagram.equivPartition.symm
    have hfin_fiber : ∀ x : Finset.antidiagonal m,
        Finite (colorPartitions k x.1.1 × {μ : YoungDiagram // μ.card = x.1.2}) := fun x ↦ by
      have _ := (ih x.1.1).1
      have _ := hfin_part x.1.2
      infer_instance
    have _ :
        Finite (Σ x : Finset.antidiagonal m,
          colorPartitions k x.1.1 × {μ : YoungDiagram // μ.card = x.1.2}) :=
      inferInstance
    have hfin : Finite (colorPartitions (k + 1) m) :=
      Finite.of_equiv _ (colorPartitionsSuccEquiv k m).symm
    refine ⟨hfin, ?_⟩
    rw [pow_succ, PowerSeries.coeff_mul]
    rw [Nat.card_congr (colorPartitionsSuccEquiv k m), Nat.card_sigma]
    rw [Finset.sum_coe_sort (Finset.antidiagonal m)
      (fun x ↦ Nat.card (colorPartitions k x.1 × {μ : YoungDiagram // μ.card = x.2}))]
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [(ih x.1).2, eulerEInv_def, Nat.Partition.coeff_partitionSeries,
      Nat.card_prod, Nat.cast_mul, Nat.card_congr YoungDiagram.equivPartition,
      Nat.card_eq_fintype_card (α := Nat.Partition x.2)]

/-- The nine-color partition count $p^{(9)}(m)$ counting ordered nine-tuples of partitions of
total size $m$ (Section 11.4, Corollary `cor:convolution`). -/
noncomputable def nineColorPartitionCount (m : ℕ) : ℕ :=
  Nat.card {p : Fin 9 → YoungDiagram // ∑ i : Fin 9, (p i).card = m}

/-- Definitional formula for `nineColorPartitionCount`. -/
lemma nineColorPartitionCount_def (m : ℕ) :
    nineColorPartitionCount m =
      Nat.card {p : Fin 9 → YoungDiagram // ∑ i : Fin 9, (p i).card = m} := by rfl

/-- Generating function identity $\sum_{m \ge 0} p^{(9)}(m) x^m = (x; x)_\infty^{-9}$
(Section 11.4). -/
theorem coeff_eulerEInv_pow_nine (m : ℕ) :
    (eulerEInv ^ 9).coeff m = (nineColorPartitionCount m : ℤ) :=
  (finite_and_coeff_eulerEInv_pow 9 m).2

private lemma eulerDInv_pow_eq_expand (k : ℕ) :
    eulerDInv ^ k = PowerSeries.expand 2 (NeZero.ne 2) (eulerEInv ^ k) := by
  rw [eulerDInv_def, map_pow]

private lemma coeff_eulerDInv_pow_nine_even (m : ℕ) :
    (eulerDInv ^ 9).coeff (2 * m) = (nineColorPartitionCount m : ℤ) := by
  rw [eulerDInv_pow_eq_expand, PowerSeries.coeff_expand_mul, coeff_eulerEInv_pow_nine]

private lemma coeff_eulerDInv_pow_nine_of_not_dvd {r : ℕ} (hr : ¬ 2 ∣ r) :
    (eulerDInv ^ 9).coeff r = 0 := by
  rw [eulerDInv_pow_eq_expand, PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hr]

/-- The nine-factor coefficient Laurent polynomial
$G_{d, j}(z) = [q^d u^j] \mathcal{G}_9(u, z, q)$ (Section 11.4, Corollary `cor:convolution`). -/
noncomputable def nineFactorCoeff (d : ℕ) (j : ℤ) : LaurentPolynomial ℤ :=
  (nineFactorSeries.coeff d).coeff j

/-- Definitional formula for `nineFactorCoeff`. -/
lemma nineFactorCoeff_def (d : ℕ) (j : ℤ) :
    nineFactorCoeff d j = (nineFactorSeries.coeff d).coeff j := by rfl

/-- Compatibility of `nineFactorCoeff` with `coeffQU`. -/
lemma nineFactorCoeff_eq_coeffQU (d : ℕ) (j : ℤ) :
    nineFactorCoeff d j = coeffQU d j nineFactorSeries := by
  rw [nineFactorCoeff_def, coeffQU_def]

/-- Coefficientwise nonnegativity of $G_{d, j}(z) = [q^d u^j] \mathcal{G}_9(u, z, q)$
(Section 11.4). -/
theorem isNonnegLaurent_nineFactorCoeff (d : ℕ) (j : ℤ) :
    IsNonnegLaurent (nineFactorCoeff d j) := by
  rw [nineFactorCoeff_eq_coeffQU]
  exact isNonnegUZQ_iff_forall_coeffQU.mp isNonnegUZQ_nineFactorSeries d j

/-- Vanishing of $G_{0, j}(z)$ for every $j \in \mathbb{Z}$ (Section 11.4). -/
@[simp]
theorem nineFactorCoeff_zero (j : ℤ) : nineFactorCoeff 0 j = 0 := by
  rw [nineFactorCoeff_eq_coeffQU]
  refine mul_left_cancel_fiveCyclotomic ?_
  rw [← coeffQU_liftLaurentZToUZQ_mul, fiveCyclotomic_mul_nineFactorSeries, mul_zero,
    coeffQU_def, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hj0 : jointSeries.coeff 0 = 0 := by
    rw [jointSeries_def, PowerSeries.coeff_mk]
  rw [hj0, mul_zero]
  simp

private lemma coeffQU_mul_liftZToUZQ (F : SeriesUZQ) (f : SeriesZ) (N : ℕ) (j : ℤ) :
    coeffQU N j (F * liftZToUZQ f) =
      ∑ x ∈ Finset.antidiagonal N, LaurentPolynomial.C (f.coeff x.2) * coeffQU x.1 j F := by
  rw [coeffQU_def, PowerSeries.coeff_mul, laurent_coeff_sum_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coeff_liftZToUZQ, mul_comm, LaurentPolynomial.coeff_C_mul, coeffQU_def]

/-- **Corollary `cor:convolution`** (Equation `eq:convolution`): for all $n \in \mathbb{N}$ and
$j \in \mathbb{Z}$,
$H_{n, j}(z) = \sum_{m = 0}^{\lfloor n / 2 \rfloor} p^{(9)}(m) G_{n + 1 - 2m, j}(z)$. -/
theorem crankQuotient_eq_nineColor_convolution (n : ℕ) (j : ℤ) :
    crankQuotient n j =
      ∑ m ∈ Finset.range (n / 2 + 1),
        LaurentPolynomial.C (nineColorPartitionCount m : ℤ) *
          nineFactorCoeff (n + 1 - 2 * m) j := by
  have hD : eulerDInvUZQ ^ 9 = liftZToUZQ (eulerDInv ^ 9) := by
    rw [eulerDInvUZQ_def, map_pow]
  rw [crankQuotient_def, quotientSeries_eq_nineFactorSeries_mul, hD, coeffQU_mul_liftZToUZQ]
  let f : ℕ → ℕ × ℕ := fun m ↦ (n + 1 - 2 * m, 2 * m)
  have hsub : (Finset.range (n / 2 + 1)).image f ⊆ Finset.antidiagonal (n + 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
    have hm' : m ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact Finset.mem_antidiagonal.mpr (by dsimp [f]; omega)
  have hzero :
      ∀ x ∈ Finset.antidiagonal (n + 1), x ∉ (Finset.range (n / 2 + 1)).image f →
        LaurentPolynomial.C ((eulerDInv ^ 9).coeff x.2) * coeffQU x.1 j nineFactorSeries = 0 := by
    intro x hx hnot
    have hsum : x.1 + x.2 = n + 1 := Finset.mem_antidiagonal.mp hx
    by_cases hev : 2 ∣ x.2
    · obtain ⟨m, hm⟩ := hev
      by_cases hx1 : x.1 = 0
      · rw [hx1, ← nineFactorCoeff_eq_coeffQU, nineFactorCoeff_zero, mul_zero]
      · exfalso
        apply hnot
        refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
        exact Prod.ext (by dsimp [f]; omega) (by dsimp [f]; omega)
    · rw [coeff_eulerDInv_pow_nine_of_not_dvd hev, map_zero, zero_mul]
  rw [← Finset.sum_subset hsub hzero,
    Finset.sum_image (fun a _ b _ h ↦ by
      have h2 := congrArg Prod.snd h
      dsimp [f] at h2
      omega)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp [f]
  rw [coeff_eulerDInv_pow_nine_even, nineFactorCoeff_eq_coeffQU]

/-! ### 3. Corollary `cor:finite-differences`: mixed and single-step finite differences -/

/-- The formal infinite product $\prod_{d \ge 1} (1 - x^d)^{r_d} \in \mathbb{Z}[[x]]$
for an arbitrary exponent sequence $r : \mathbb{N} \to \mathbb{N}$ (Section 11.4,
Corollary `cor:finite-differences`). -/
noncomputable def mixedDiffProdZ (r : ℕ → ℕ) : SeriesZ :=
  PowerSeries.mk fun n ↦
    (∏ d ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : SeriesZ) ^ d) ^ r d).coeff n

/-- Definitional formula for `mixedDiffProdZ`. -/
lemma mixedDiffProdZ_def (r : ℕ → ℕ) :
    mixedDiffProdZ r = PowerSeries.mk fun n ↦
      (∏ d ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : SeriesZ) ^ d) ^ r d).coeff n := by rfl

private lemma coeff_mul_one_sub_X_pow_pow_of_lt {n d : ℕ} (hd : n < d) (m : ℕ) (f : SeriesZ) :
    (f * (1 - (PowerSeries.X : SeriesZ) ^ d) ^ m).coeff n = f.coeff n := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mul_assoc, ih]
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
    have hnd : ¬ d ≤ n := by omega
    simp [hnd]

/-- Truncation stability for `mixedDiffProdZ`: for $n \le N$, the $x^n$-coefficient of
$\prod_{d \ge 1} (1 - x^d)^{r_d}$ equals that of $\prod_{d = 1}^N (1 - x^d)^{r_d}$. -/
theorem coeff_mixedDiffProdZ_eq_prod_of_le (r : ℕ → ℕ) {n N : ℕ} (hN : n ≤ N) :
    (mixedDiffProdZ r).coeff n =
      (∏ d ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : SeriesZ) ^ d) ^ r d).coeff n := by
  rw [mixedDiffProdZ_def, PowerSeries.coeff_mk]
  have hsplit :
      (∏ d ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : SeriesZ) ^ d) ^ r d) =
        (∏ d ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : SeriesZ) ^ d) ^ r d) *
          ∏ d ∈ Finset.Ioc n N, (1 - (PowerSeries.X : SeriesZ) ^ d) ^ r d := by
    rw [← Finset.prod_union]
    · congr 1; ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    · rw [Finset.disjoint_left]; intro d hd1 hd2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hd1 hd2; omega
  rw [hsplit]
  suffices ∀ (s : Finset ℕ) (f : SeriesZ), (∀ d ∈ s, n < d) →
      (f * ∏ d ∈ s, (1 - (PowerSeries.X : SeriesZ) ^ d) ^ r d).coeff n = f.coeff n by
    exact (this _ _ fun d hd ↦ (Finset.mem_Ioc.mp hd).1).symm
  intro s
  induction s using Finset.induction_on with
  | empty => intro f _; simp
  | insert a s ha ih =>
    intro f hlt
    rw [Finset.prod_insert ha, ← mul_assoc, ih _ fun d hd ↦ hlt d (Finset.mem_insert_of_mem hd),
      coeff_mul_one_sub_X_pow_pow_of_lt (hlt a (Finset.mem_insert_self a s))]

/-- Inverse product identity:
$\left(\prod_{d \ge 1} (1 - x^d)^{r_d}\right) \left(\prod_{d \ge 1} (1 - x^d)^{-r_d}\right) = 1$.
-/
theorem mixedDiffProdZ_mul_eulerProd (r : ℕ → ℕ) :
    mixedDiffProdZ r * eulerProd r = 1 := by
  ext n
  rw [PowerSeries.coeff_mul]
  have hprod_id :
      (∏ d ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : SeriesZ) ^ d) ^ r d) *
        (∏ d ∈ Finset.Icc 1 n, eulerFactorInv d ^ r d) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun d hd ↦ ?_
    rw [← mul_pow, one_sub_X_pow_mul_eulerFactorInv (Finset.mem_Icc.mp hd).1, one_pow]
  have hlhs :
      ∑ x ∈ Finset.antidiagonal n, (mixedDiffProdZ r).coeff x.1 * (eulerProd r).coeff x.2 =
        ((∏ d ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : SeriesZ) ^ d) ^ r d) *
          (∏ d ∈ Finset.Icc 1 n, eulerFactorInv d ^ r d)).coeff n := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
    rw [coeff_mixedDiffProdZ_eq_prod_of_le r (by omega : x.1 ≤ n),
      coeff_eulerProd_eq_prod_of_le r (by omega : x.2 ≤ n)]
  rw [hlhs, hprod_id]

private lemma eulerProd_congr {c₁ c₂ : ℕ → ℕ} (h : ∀ d, 1 ≤ d → c₁ d = c₂ d) :
    eulerProd c₁ = eulerProd c₂ := by
  ext n
  simp only [eulerProd_def, PowerSeries.coeff_mk]
  congr 1
  refine Finset.prod_congr rfl fun d hd ↦ ?_
  rw [h d (Finset.mem_Icc.mp hd).1]

/-- Factorization $\prod_{d \ge 1} (1 - x^d)^{r_d} = E(x)^9 \prod_{d \ge 1} (1 - x^d)^{-(9 - r_d)}$
whenever $r_d \le 9$ for all $d \ge 1$ (proof of Corollary `cor:finite-differences`). -/
theorem mixedDiffProdZ_eq_eulerE_pow_nine_mul {r : ℕ → ℕ} (hr : ∀ d, 1 ≤ d → r d ≤ 9) :
    mixedDiffProdZ r = eulerE ^ 9 * eulerProd (fun d ↦ 9 - r d) := by
  have hsum : eulerProd r * eulerProd (fun d ↦ 9 - r d) = eulerEInv ^ 9 := by
    rw [← eulerProd_add, ← eulerProd_const 9]
    refine eulerProd_congr fun d hd ↦ ?_
    exact Nat.add_sub_of_le (hr d hd)
  calc mixedDiffProdZ r
      = mixedDiffProdZ r * (eulerE * eulerEInv) ^ 9 := by
          rw [eulerE_mul_eulerEInv, one_pow, mul_one]
    _ = eulerE ^ 9 * (mixedDiffProdZ r * eulerEInv ^ 9) := by rw [mul_pow]; ring
    _ = eulerE ^ 9 * (mixedDiffProdZ r * (eulerProd r * eulerProd (fun d ↦ 9 - r d))) := by
          rw [← hsum]
    _ = eulerE ^ 9 * ((mixedDiffProdZ r * eulerProd r) * eulerProd (fun d ↦ 9 - r d)) := by ring
    _ = eulerE ^ 9 * eulerProd (fun d ↦ 9 - r d) := by
          rw [mixedDiffProdZ_mul_eulerProd, one_mul]

/-- Specialization of `mixedDiffProdZ` to a single positive index $d$:
$\prod_{k \ge 1} (1 - x^k)^{\delta_{k, d} r} = (1 - x^d)^r$. -/
lemma mixedDiffProdZ_single {d : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    mixedDiffProdZ (fun k ↦ if k = d then r else 0) = (1 - (PowerSeries.X : SeriesZ) ^ d) ^ r := by
  ext n
  rw [coeff_mixedDiffProdZ_eq_prod_of_le _ (le_max_left n d)]
  have hmem : d ∈ Finset.Icc 1 (max n d) := Finset.mem_Icc.mpr ⟨hd, le_max_right n d⟩
  rw [Finset.prod_eq_single d]
  · simp
  · intro k _ hkd; simp [hkd]
  · intro h; exact False.elim (h hmem)

/-- The dilated infinite product $\prod_{d \ge 1} (1 - q^{2d})^{r_d} \in
\mathbb{Z}[u, u^{-1}, z, z^{-1}][[q]]$ (Equation `eq:mixed-differences`). -/
noncomputable def mixedDiffProd (r : ℕ → ℕ) : SeriesUZQ :=
  liftZToUZQ (PowerSeries.expand 2 (NeZero.ne 2) (mixedDiffProdZ r))

/-- Definitional formula for `mixedDiffProd`. -/
lemma mixedDiffProd_def (r : ℕ → ℕ) :
    mixedDiffProd r = liftZToUZQ (PowerSeries.expand 2 (NeZero.ne 2) (mixedDiffProdZ r)) := by rfl

/-- Exact nine-factor factorization for Equation `eq:mixed-differences`:
$\prod_{d \ge 1} (1 - q^{2d})^{r_d} (\Psi / [5]_z) =
\mathcal{G}_9 \prod_{d \ge 1} (1 - q^{2d})^{-(9 - r_d)}$. -/
theorem mixedDiffProd_mul_quotientSeries_eq {r : ℕ → ℕ} (hr : ∀ d, 1 ≤ d → r d ≤ 9) :
    mixedDiffProd r * quotientSeries =
      nineFactorSeries *
        liftZToUZQ (PowerSeries.expand 2 (NeZero.ne 2) (eulerProd (fun d ↦ 9 - r d))) := by
  rw [mixedDiffProd_def, mixedDiffProdZ_eq_eulerE_pow_nine_mul hr, map_mul, map_pow, map_mul,
    map_pow, ← eulerD_def, ← eulerDUZQ_def]
  calc eulerDUZQ ^ 9 *
        liftZToUZQ (PowerSeries.expand 2 (NeZero.ne 2) (eulerProd (fun d ↦ 9 - r d))) *
        quotientSeries
      = (eulerDUZQ ^ 9 * quotientSeries) *
          liftZToUZQ (PowerSeries.expand 2 (NeZero.ne 2) (eulerProd (fun d ↦ 9 - r d))) := by
          ring
    _ = nineFactorSeries *
          liftZToUZQ (PowerSeries.expand 2 (NeZero.ne 2) (eulerProd (fun d ↦ 9 - r d))) := by
          rw [← nineFactorSeries_eq_eulerDUZQ_pow_nine_mul]

/-- **Corollary `cor:finite-differences`** (Equation `eq:mixed-differences`): for any sequence
$(r_d)_{d \ge 1}$ with $0 \le r_d \le 9$,
$\prod_{d \ge 1} (1 - q^{2d})^{r_d} (\Psi(u, z, q) / [5]_z) \in
\mathbb{N}[u, u^{-1}, z, z^{-1}][[q]]$. -/
theorem isNonnegUZQ_mixedDiffProd_mul_quotientSeries {r : ℕ → ℕ} (hr : ∀ d, 1 ≤ d → r d ≤ 9) :
    IsNonnegUZQ (mixedDiffProd r * quotientSeries) := by
  rw [mixedDiffProd_mul_quotientSeries_eq hr]
  exact isNonnegUZQ_mul isNonnegUZQ_nineFactorSeries
    (isNonnegUZQ_liftZToUZQ (isNonnegZ_expand (NeZero.ne 2) (isNonnegZ_eulerProd _)))

private lemma mixedDiffProd_single {d : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    mixedDiffProd (fun k ↦ if k = d then r else 0) =
      (1 - (PowerSeries.X : SeriesUZQ) ^ (2 * d)) ^ r := by
  simp only [mixedDiffProd_def, mixedDiffProdZ_single hd r, map_pow, map_sub, map_one,
    PowerSeries.expand_X, ← pow_mul, liftZToUZQ_X]

private lemma one_sub_X_pow_pow_eq_sum (k r : ℕ) :
    (1 - (PowerSeries.X : SeriesUZQ) ^ k) ^ r =
      ∑ v ∈ Finset.range (r + 1),
        liftLaurentZToUZQ (LaurentPolynomial.C ((-1 : ℤ) ^ v * (Nat.choose r v : ℤ))) *
          PowerSeries.X ^ (k * v) := by
  have hsub : (1 - (PowerSeries.X : SeriesUZQ) ^ k) = (-(PowerSeries.X ^ k)) + 1 := by ring
  rw [hsub, add_pow]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hlhs : (-((PowerSeries.X : SeriesUZQ) ^ k)) ^ v =
      (-1 : SeriesUZQ) ^ v * PowerSeries.X ^ (k * v) := by
    rw [neg_eq_neg_one_mul ((PowerSeries.X : SeriesUZQ) ^ k), mul_pow, ← pow_mul]
  rw [hlhs, one_pow, mul_one, map_mul, map_pow, map_neg, map_one, map_natCast,
    map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

private lemma coeffQU_sum {ι : Type*} (s : Finset ι) (F : ι → SeriesUZQ) (N : ℕ) (j : ℤ) :
    coeffQU N j (∑ i ∈ s, F i) = ∑ i ∈ s, coeffQU N j (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffQU_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, coeffQU_add, Finset.sum_insert ha, ih]

private lemma coeffQU_X_pow_mul_quotientSeries (n k : ℕ) (j : ℤ) :
    coeffQU (n + 1) j (PowerSeries.X ^ k * quotientSeries) =
      crankQuotientZ ((n : ℤ) - (k : ℤ)) j := by
  rw [coeffQU_def, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · by_cases hkn : k ≤ n
    · have hsub : n + 1 - k = (n - k) + 1 := by omega
      have hnn : 0 ≤ (n : ℤ) - (k : ℤ) := by omega
      have htoNat : ((n : ℤ) - (k : ℤ)).toNat = n - k := by omega
      rw [hsub, ← coeffQU_def, ← crankQuotient_def, crankQuotientZ_of_nonneg hnn, htoNat]
    · have heq : n + 1 - k = 0 := by omega
      have hneg : (n : ℤ) - (k : ℤ) < 0 := by omega
      rw [heq, ← coeffQU_def, coeffQU_zero_quotientSeries, crankQuotientZ_of_neg hneg]
  · have hneg : (n : ℤ) - (k : ℤ) < 0 := by omega
    rw [crankQuotientZ_of_neg hneg]
    simp

/-- **Corollary `cor:finite-differences`** (Equation `eq:finite-differences`): for all
$n \in \mathbb{N}$, $j \in \mathbb{Z}$, $d \ge 1$, and $r \le 9$,
$\sum_{v = 0}^r (-1)^v \binom{r}{v} H_{n - 2dv, j}(z) \in \mathbb{N}[z, z^{-1}]$,
with $H_{m, j} = 0$ for $m < 0$. -/
theorem isNonnegLaurent_finite_differences (n : ℕ) (j : ℤ) {d r : ℕ}
    (hd : 1 ≤ d) (hr : r ≤ 9) :
    IsNonnegLaurent
      (∑ v ∈ Finset.range (r + 1),
        LaurentPolynomial.C ((-1 : ℤ) ^ v * (Nat.choose r v : ℤ)) *
          crankQuotientZ ((n : ℤ) - 2 * (d : ℤ) * (v : ℤ)) j) := by
  have hseq : ∀ k, 1 ≤ k → (if k = d then r else 0) ≤ 9 := fun k _ ↦ by
    split_ifs <;> omega
  have hnn := isNonnegUZQ_iff_forall_coeffQU.mp
    (isNonnegUZQ_mixedDiffProd_mul_quotientSeries hseq) (n + 1) j
  rw [mixedDiffProd_single hd r, one_sub_X_pow_pow_eq_sum, Finset.sum_mul, coeffQU_sum] at hnn
  have hcongr :
      (∑ v ∈ Finset.range (r + 1),
        coeffQU (n + 1) j
          (liftLaurentZToUZQ (LaurentPolynomial.C ((-1 : ℤ) ^ v * (Nat.choose r v : ℤ))) *
            PowerSeries.X ^ (2 * d * v) * quotientSeries)) =
        ∑ v ∈ Finset.range (r + 1),
          LaurentPolynomial.C ((-1 : ℤ) ^ v * (Nat.choose r v : ℤ)) *
            crankQuotientZ ((n : ℤ) - 2 * (d : ℤ) * (v : ℤ)) j := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [mul_assoc, coeffQU_liftLaurentZToUZQ_mul, coeffQU_X_pow_mul_quotientSeries]
    congr 2
  rwa [hcongr] at hnn

/-- Monotonicity consequence of Corollary `cor:finite-differences` ($r = 1$):
$H_{n + 2d, j}(z) - H_{n, j}(z) \in \mathbb{N}[z, z^{-1}]$ for all $n \in \mathbb{N}$,
$j \in \mathbb{Z}$, and $d \ge 1$. -/
theorem isNonnegLaurent_crankQuotient_sub (n : ℕ) (j : ℤ) {d : ℕ} (hd : 1 ≤ d) :
    IsNonnegLaurent (crankQuotient (n + 2 * d) j - crankQuotient n j) := by
  have h := isNonnegLaurent_finite_differences (n + 2 * d) j hd (by omega : 1 ≤ 9)
  have heq :
      (∑ v ∈ Finset.range 2,
        LaurentPolynomial.C ((-1 : ℤ) ^ v * (Nat.choose 1 v : ℤ)) *
          crankQuotientZ (((n + 2 * d : ℕ) : ℤ) - 2 * (d : ℤ) * (v : ℤ)) j) =
        crankQuotient (n + 2 * d) j - crankQuotient n j := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_self, Nat.cast_zero,
      Nat.cast_one, mul_zero, sub_zero, mul_one, map_one, one_mul, map_neg, neg_one_mul]
    have hsub : ((n + 2 * d : ℕ) : ℤ) - 2 * (d : ℤ) = (n : ℤ) := by push_cast; ring
    rw [hsub, crankQuotientZ_natCast, crankQuotientZ_natCast, sub_eq_add_neg]
  rwa [heq] at h

/-- Convexity consequence of Corollary `cor:finite-differences` ($r = 2$):
$H_{n + 4d, j}(z) - 2 H_{n + 2d, j}(z) + H_{n, j}(z) \in \mathbb{N}[z, z^{-1}]$ for all
$n \in \mathbb{N}$, $j \in \mathbb{Z}$, and $d \ge 1$. -/
theorem isNonnegLaurent_crankQuotient_second_diff (n : ℕ) (j : ℤ) {d : ℕ} (hd : 1 ≤ d) :
    IsNonnegLaurent
      (crankQuotient (n + 4 * d) j - 2 * crankQuotient (n + 2 * d) j + crankQuotient n j) := by
  have h := isNonnegLaurent_finite_differences (n + 4 * d) j hd (by omega : 2 ≤ 9)
  have heq :
      (∑ v ∈ Finset.range 3,
        LaurentPolynomial.C ((-1 : ℤ) ^ v * (Nat.choose 2 v : ℤ)) *
          crankQuotientZ (((n + 4 * d : ℕ) : ℤ) - 2 * (d : ℤ) * (v : ℤ)) j) =
        crankQuotient (n + 4 * d) j - 2 * crankQuotient (n + 2 * d) j + crankQuotient n j := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hsub1 : ((n + 4 * d : ℕ) : ℤ) - 2 * (d : ℤ) * 1 = ((n + 2 * d : ℕ) : ℤ) := by
      push_cast; ring
    have hsub2 : ((n + 4 * d : ℕ) : ℤ) - 2 * (d : ℤ) * 2 = (n : ℤ) := by
      push_cast; ring
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, sub_zero,
      show Nat.choose 2 0 = 1 by decide, show Nat.choose 2 1 = 2 by decide,
      show Nat.choose 2 2 = 1 by decide]
    rw [hsub1, hsub2, crankQuotientZ_natCast, crankQuotientZ_natCast, crankQuotientZ_natCast]
    norm_num
    ring
  rwa [heq] at h

end Papers.arxiv_2610_28186
