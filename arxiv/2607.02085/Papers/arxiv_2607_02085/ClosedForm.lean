module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Wenxiang Zhu, "A Snail Race
   Problem", arXiv:2607.02085, https://arxiv.org/abs/2607.02085. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_02085/README.md.
-/

public import Papers.arxiv_2607_02085.FormalEGF
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Closed-Form Formula for $r_m(n, k)$ (Section 4)

Formalization of Section 4 (`\label{Formula}`, Theorem 10 `\label{formula1}`, `\eqref{a_n}`,
`\eqref{form01}`) of Yu Chen and Wenxiang Zhu, *A Snail Race Problem* (`arXiv:2607.02085`), built on
`PowerSeries.egf` (`PaperLib.Combinatorics.Analytic.GeneratingSeries`) and
`Finset.finAntidiagonal` under standard Lean axioms. See
`Papers.arxiv_2607_02085.SpecialCases` for Section 5 (cases $m = 1, 2$ and Examples 11–12).

## Main declarations

- `Papers.arxiv_2607_02085.boundedCompositions`, `Papers.arxiv_2607_02085.aSeq`,
  `Papers.arxiv_2607_02085.aBarSeq`, `Papers.arxiv_2607_02085.geCompositions`,
  `Papers.arxiv_2607_02085.bSeq`: combinatorial sequences and composition sets.
- `Papers.arxiv_2607_02085.invOfUnit_one_sub_expTaylorSeries_eq_aSeq`,
  `Papers.arxiv_2607_02085.invOfUnit_two_sub_expTaylorSeries_eq_aSeq`,
  `Papers.arxiv_2607_02085.snailRaceCount_zero_eq_aSeq`: series inverse and $k = 0$ formula.
- `Papers.arxiv_2607_02085.exp_sub_expTaylorSeries_mul_aSeq`,
  `Papers.arxiv_2607_02085.pow_aBarSeq_series_eq_bSeq_series`,
  `Papers.arxiv_2607_02085.snailRaceEGF_eq_bSeq_mul_aSeq`: EGF factorization in `ℚ⟦X⟧`.
- `Papers.arxiv_2607_02085.snailRaceCount_eq_sum_bSeq`,
  `Papers.arxiv_2607_02085.snailRaceCount_eq_closedForm`,
  `Papers.arxiv_2607_02085.snailRaceCount_eq_closedForm_rat`: Theorem 10 closed-form formulas in
  $\mathbb{N}$ and $\mathbb{Q}$.

## Source correspondence

- `SnailRaceProblem_with_author_details.tex` (`arXiv:2607.02085`):
  - Theorem 10 (`\label{formula1}`, `\eqref{a_n}`, `\eqref{form01}`, `lines 318–421`):
    `boundedCompositions`, `aSeq`, `aBarSeq`, `geCompositions`, `bSeq`,
    `invOfUnit_one_sub_expTaylorSeries_eq_aSeq`, `invOfUnit_two_sub_expTaylorSeries_eq_aSeq`,
    `snailRaceCount_zero_eq_aSeq`, `exp_sub_expTaylorSeries_mul_aSeq`,
    `pow_aBarSeq_series_eq_bSeq_series`, `snailRaceEGF_eq_bSeq_mul_aSeq`,
    `snailRaceCount_eq_sum_bSeq`, `snailRaceCount_eq_closedForm`,
    `snailRaceCount_eq_closedForm_rat`.

## Formalization notes

None.
-/

public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_2607_02085

/-! ### Shared Rational and Power-Series Helpers -/

/-- Rational factorial-quotient formula for `Nat.multinomial Finset.univ v` when `∑ r, v r = n`. -/
theorem rat_multinomial_eq {j n : ℕ} {v : Fin j → ℕ} (hv : ∑ r, v r = n) :
    (Nat.multinomial Finset.univ v : ℚ) =
      (n.factorial : ℚ) / ∏ r : Fin j, ((v r).factorial : ℚ) := by
  have hspec : (∏ r : Fin j, ((v r).factorial : ℚ)) * (Nat.multinomial Finset.univ v : ℚ) =
      (n.factorial : ℚ) := by
    have h := Nat.multinomial_spec (s := (Finset.univ : Finset (Fin j))) (f := v)
    rw [hv] at h; exact_mod_cast h
  have hne : (∏ r : Fin j, ((v r).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (v r))
  rw [← hspec, mul_div_cancel_left₀ _ hne]

/-- Exact integer division casts to rational division when `b ∣ a` and `b ≠ 0`. -/
theorem rat_div_of_dvd {a b : ℕ} (h : b ∣ a) (hb : b ≠ 0) :
    ((a / b : ℕ) : ℚ) = (a : ℚ) / (b : ℚ) := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hb), Nat.cast_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hb)]

private lemma prod_factorial_inv_eq_multinomial_div {j n : ℕ} {v : Fin j → ℕ}
    (hv : ∑ r, v r = n) : (∏ r : Fin j, ((v r).factorial : ℚ)⁻¹) =
      (Nat.multinomial Finset.univ v : ℚ) / (n.factorial : ℚ) := by
  have hp0 : (∏ r : Fin j, ((v r).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (v r))
  rw [Finset.prod_inv_distrib, rat_multinomial_eq hv]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), hp0]

private lemma coeff_pow_eq_sum_finAntidiagonal {R : Type*} [CommSemiring R]
    (φ : R⟦X⟧) (j n : ℕ) : PowerSeries.coeff n (φ ^ j) =
      ∑ v ∈ Finset.finAntidiagonal j n, ∏ r : Fin j, PowerSeries.coeff (v r) φ := by
  rw [PowerSeries.coeff_pow]
  let toF : (Fin j → ℕ) → ℕ →₀ ℕ := fun v ↦ Finsupp.onFinset (Finset.range j)
    (fun i ↦ if h : i < j then v ⟨i, h⟩ else 0)
    fun i hi ↦ by simp only [Finset.mem_range]; by_contra h; simp [h] at hi
  refine (Finset.sum_bij (fun v _ ↦ toF v) ?_ ?_ ?_ ?_).symm
  · intro v hv; rw [Finset.mem_finAntidiagonal] at hv; rw [Finset.mem_finsuppAntidiag]
    exact ⟨by rw [← Fin.sum_univ_eq_sum_range]; simpa [toF] using hv,
      Finsupp.support_onFinset_subset⟩
  · intro v₁ _ v₂ _ hEq; ext r
    simpa [toF, r.isLt] using congrArg (fun f : ℕ →₀ ℕ ↦ f (r : ℕ)) hEq
  · intro l hl; rw [Finset.mem_finsuppAntidiag] at hl
    refine ⟨fun r : Fin j ↦ l (r : ℕ), Finset.mem_finAntidiagonal.mpr
      (by rw [Fin.sum_univ_eq_sum_range]; exact hl.1), ?_⟩
    ext i; dsimp only [toF, Finsupp.onFinset_apply]
    by_cases hi : i < j
    · simp [hi]
    · simp [hi, Finsupp.notMem_support_iff.mp (fun h ↦ hi (Finset.mem_range.mp (hl.2 h)))]
  · intro v _; rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun r _ ↦ by simp [toF, r.isLt]

/-! ### Closed-Form Formula for $r_m(n, k)$ (Theorem 10) -/

/-- Bounded compositions $(i_1, \ldots, i_j) \in \mathbb{N}^j$ with $1 \le i_r \le m - 1$ and
$\sum_{r=1}^j i_r = n$. -/
def boundedCompositions (m n j : ℕ) : Finset (Fin j → ℕ) :=
  (Finset.finAntidiagonal j n).filter fun v ↦ ∀ r : Fin j, 1 ≤ v r ∧ v r ≤ m - 1

/-- Unfolding lemma for `boundedCompositions`. -/
theorem boundedCompositions_def (m n j : ℕ) :
    boundedCompositions m n j =
      (Finset.finAntidiagonal j n).filter fun v ↦ ∀ r : Fin j, 1 ≤ v r ∧ v r ≤ m - 1 := by
  rw [boundedCompositions]

/-- Membership characterization for `boundedCompositions`. -/
@[simp]
theorem mem_boundedCompositions_iff (m n j : ℕ) (v : Fin j → ℕ) :
    v ∈ boundedCompositions m n j ↔ (∀ r : Fin j, 1 ≤ v r ∧ v r ≤ m - 1) ∧ ∑ r, v r = n := by
  simp only [boundedCompositions_def, Finset.mem_filter, Finset.mem_finAntidiagonal, and_comm]

/-- The sequence $a_n$: $a_0 = 1$, and for $n \ge 1$,
$a_n = \sum_{j=1}^n \sum_{v \in \text{boundedCompositions}(m, n, j)} \binom{n}{v_1,\ldots,v_j}$. -/
def aSeq (m n : ℕ) : ℕ :=
  if n = 0 then 1
  else ∑ j ∈ Finset.Icc 1 n, ∑ v ∈ boundedCompositions m n j, Nat.multinomial Finset.univ v

/-- Unfolding lemma for `aSeq`. -/
theorem aSeq_def (m n : ℕ) : aSeq m n = if n = 0 then 1 else ∑ j ∈ Finset.Icc 1 n,
    ∑ v ∈ boundedCompositions m n j, Nat.multinomial Finset.univ v := by rw [aSeq]

/-- Base value $a_0 = 1$. -/
@[simp]
theorem aSeq_zero (m : ℕ) : aSeq m 0 = 1 := by simp [aSeq_def]

/-- Rational factorial-quotient form of $a_n$ for $n \ge 1$. -/
theorem aSeq_eq_rat_sum (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (aSeq m n : ℚ) = ∑ j ∈ Finset.Icc 1 n, ∑ v ∈ boundedCompositions m n j,
        (n.factorial : ℚ) / ∏ r : Fin j, ((v r).factorial : ℚ) := by
  rw [aSeq_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]; push_cast
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun v hv ↦
    rat_multinomial_eq ((mem_boundedCompositions_iff m n j v).mp hv).2

/-- The auxiliary sequence $\bar{a}_n = \sum_{i=m}^n \binom{n}{i} a_{n-i}$. -/
def aBarSeq (m n : ℕ) : ℕ := ∑ i ∈ Finset.Icc m n, n.choose i * aSeq m (n - i)

/-- Unfolding lemma for `aBarSeq`. -/
theorem aBarSeq_def (m n : ℕ) :
    aBarSeq m n = ∑ i ∈ Finset.Icc m n, n.choose i * aSeq m (n - i) := by rw [aBarSeq]

/-- Vanishing of $\bar{a}_n$ for $n < m$. -/
theorem aBarSeq_eq_zero_of_lt {m n : ℕ} (h : n < m) : aBarSeq m n = 0 := by
  rw [aBarSeq_def, Finset.Icc_eq_empty_of_lt h, Finset.sum_empty]

/-- Compositions $(l_1, \ldots, l_k) \in \mathbb{N}^k$ with $l_1 + \cdots + l_k = l$ and
$l_i \ge m$ for all $i$. -/
def geCompositions (m l k : ℕ) : Finset (Fin k → ℕ) :=
  (Finset.finAntidiagonal k l).filter fun v ↦ ∀ i : Fin k, m ≤ v i

/-- Unfolding lemma for `geCompositions`. -/
theorem geCompositions_def (m l k : ℕ) :
    geCompositions m l k = (Finset.finAntidiagonal k l).filter fun v ↦ ∀ i : Fin k, m ≤ v i := by
  rw [geCompositions]

/-- Membership characterization for `geCompositions`. -/
@[simp]
theorem mem_geCompositions_iff (m l k : ℕ) (v : Fin k → ℕ) :
    v ∈ geCompositions m l k ↔ (∀ i : Fin k, m ≤ v i) ∧ ∑ i, v i = l := by
  simp only [geCompositions_def, Finset.mem_filter, Finset.mem_finAntidiagonal, and_comm]

/-- `geCompositions m l k` is empty whenever $l < k m$. -/
theorem geCompositions_eq_empty_of_lt {m l k : ℕ} (h : l < k * m) :
    geCompositions m l k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro v hv; rw [mem_geCompositions_iff] at hv
  have hle : k * m ≤ ∑ i : Fin k, v i :=
    (by simp [Finset.sum_const, smul_eq_mul] : k * m = ∑ _ : Fin k, m).trans_le
      (Finset.sum_le_sum fun i _ ↦ hv.1 i)
  omega

/-- Auxiliary sequence
$b_n = \sum_{v \in \mathrm{geCompositions}(m, n, k)} \binom{n}{v_1,\ldots,v_k}
\prod_{i=1}^k \bar{a}_{v_i}$. -/
def bSeq (m k n : ℕ) : ℕ :=
  ∑ v ∈ geCompositions m n k, Nat.multinomial Finset.univ v * ∏ i : Fin k, aBarSeq m (v i)

/-- Unfolding lemma for `bSeq`. -/
theorem bSeq_def (m k n : ℕ) : bSeq m k n = ∑ v ∈ geCompositions m n k,
    Nat.multinomial Finset.univ v * ∏ i : Fin k, aBarSeq m (v i) := by rw [bSeq]

/-- Rational factorial-quotient form of $b_n$. -/
theorem bSeq_eq_rat_sum (m k n : ℕ) :
    (bSeq m k n : ℚ) = ∑ v ∈ geCompositions m n k,
        ((n.factorial : ℚ) / ∏ i : Fin k, ((v i).factorial : ℚ)) *
          ∏ i : Fin k, (aBarSeq m (v i) : ℚ) := by
  rw [bSeq_def]; push_cast
  exact Finset.sum_congr rfl fun v hv ↦ by
    rw [rat_multinomial_eq ((mem_geCompositions_iff m n k v).mp hv).2]

private lemma bSeq_eq_zero_of_lt {m k n : ℕ} (h : n < k * m) : bSeq m k n = 0 := by
  rw [bSeq_def, geCompositions_eq_empty_of_lt h, Finset.sum_empty]

private lemma coeff_sub_one_expTaylorSeries (m i : ℕ) :
    PowerSeries.coeff i (expTaylorSeries ℚ (m - 1) - 1) =
      if 1 ≤ i ∧ i ≤ m - 1 then ((i.factorial : ℚ)⁻¹) else 0 := by
  rw [map_sub, coeff_expTaylorSeries, PowerSeries.coeff_one, Algebra.algebraMap_self,
    RingHom.id_apply]; rcases i with _ | i <;> simp

private lemma coeff_sub_one_expTaylorSeries_pow (m j n : ℕ) :
    PowerSeries.coeff n ((expTaylorSeries ℚ (m - 1) - 1) ^ j) =
      ∑ v ∈ boundedCompositions m n j, ∏ r : Fin j, ((v r).factorial : ℚ)⁻¹ := by
  rw [coeff_pow_eq_sum_finAntidiagonal]
  have hsub : boundedCompositions m n j ⊆ Finset.finAntidiagonal j n := Finset.filter_subset _ _
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun v hv ↦ Finset.prod_congr rfl fun r _ ↦ ?_
    rw [coeff_sub_one_expTaylorSeries, ite_eq_left_iff.mpr
      (fun h ↦ absurd ((mem_boundedCompositions_iff m n j v).mp hv |>.1 r) h)]
  · intro v hv_ant hv_not
    rw [Finset.mem_finAntidiagonal] at hv_ant
    rw [mem_boundedCompositions_iff] at hv_not
    obtain ⟨r, hr⟩ : ∃ r : Fin j, ¬ (1 ≤ v r ∧ v r ≤ m - 1) := by
      by_contra hall; push Not at hall; exact hv_not ⟨hall, hv_ant⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r)
      (by rw [coeff_sub_one_expTaylorSeries, ite_eq_right_iff.mpr (absurd · hr)])

private lemma boundedCompositions_eq_empty_of_lt {m n j : ℕ} (h : n < j) :
    boundedCompositions m n j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro v hv; rw [mem_boundedCompositions_iff] at hv
  have hle : j ≤ ∑ r : Fin j, v r :=
    (by simp : j = ∑ _ : Fin j, 1).trans_le (Finset.sum_le_sum fun r _ ↦ (hv.1 r).1)
  omega

private lemma coeff_sum_pow_sub_one_expTaylorSeries (m : ℕ) {N n : ℕ} (hnN : n ≤ N) :
    PowerSeries.coeff n (∑ j ∈ Finset.range (N + 1), (expTaylorSeries ℚ (m - 1) - 1) ^ j) =
      (aSeq m n : ℚ) / (n.factorial : ℚ) := by
  rw [map_sum]; simp_rw [coeff_sub_one_expTaylorSeries_pow]
  rcases n with _ | n
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos N))]
    · rw [show boundedCompositions m 0 0 = {![]} from Finset.ext fun v ↦ by
        simp only [mem_boundedCompositions_iff, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim v ![], by rintro rfl; simp⟩]; simp
    · intro j _ hj0
      rw [boundedCompositions_eq_empty_of_lt (Nat.pos_of_ne_zero hj0), Finset.sum_empty]
  · rw [← Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (by
        rw [Finset.mem_Icc] at hj; omega) : Finset.Icc 1 (n + 1) ⊆ Finset.range (N + 1))]
    · rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun v hv ↦
          prod_factorial_inv_eq_multinomial_div
            ((mem_boundedCompositions_iff m (n + 1) j v).mp hv).2,
        aSeq_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n))]
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
    · intro j hj1 hj2; rw [Finset.mem_range] at hj1; rw [Finset.mem_Icc] at hj2
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [show boundedCompositions m (n + 1) 0 = ∅ from
          Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by simp at hv, Finset.sum_empty]
      · rw [boundedCompositions_eq_empty_of_lt (by omega), Finset.sum_empty]

/-- Power-series inverse identity in `ℚ⟦X⟧`:
$(1 - (T_{m-1}(X) - 1))^{-1} = \sum_{n=0}^\infty a_n X^n / n!$. -/
theorem invOfUnit_one_sub_expTaylorSeries_eq_aSeq (m : ℕ) :
    PowerSeries.invOfUnit (1 - (expTaylorSeries ℚ (m - 1) - 1)) 1 =
      PowerSeries.egf fun n ↦ (aSeq m n : ℚ) := by
  let p : PowerSeries ℚ := expTaylorSeries ℚ (m - 1) - 1
  let aSeries : PowerSeries ℚ := PowerSeries.egf fun n ↦ (aSeq m n : ℚ)
  have hmul : (1 - p) * aSeries = 1 := by
    ext n
    calc PowerSeries.coeff n ((1 - p) * aSeries)
        = ∑ x ∈ Finset.antidiagonal n, PowerSeries.coeff x.1 (1 - p) *
            PowerSeries.coeff x.2 (∑ j ∈ Finset.range (n + 1), p ^ j) := by
          rw [PowerSeries.coeff_mul]; refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [PowerSeries.coeff_egf, Algebra.algebraMap_self, RingHom.id_apply, one_div,
            inv_mul_eq_div, coeff_sum_pow_sub_one_expTaylorSeries m
              ((Finset.mem_antidiagonal.mp hx) ▸ Nat.le_add_left x.2 x.1)]
      _ = PowerSeries.coeff n 1 := by
          rw [← PowerSeries.coeff_mul, mul_comm (1 - p), geom_sum_mul_neg, map_sub,
            coeff_sub_one_expTaylorSeries_pow,
            boundedCompositions_eq_empty_of_lt (Nat.lt_succ_self n), Finset.sum_empty, sub_zero]
  have hinv := PowerSeries.invOfUnit_mul (1 - p) 1 (by
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_sub_one_expTaylorSeries]; simp)
  calc PowerSeries.invOfUnit (1 - p) 1
      = (PowerSeries.invOfUnit (1 - p) 1 * (1 - p)) * aSeries := by rw [mul_assoc, hmul, mul_one]
    _ = aSeries := by rw [hinv, one_mul]

/-- Power-series inverse identity in `ℚ⟦X⟧`:
$(2 - T_{m-1}(X))^{-1} = \sum_{n=0}^\infty a_n X^n / n!$. -/
theorem invOfUnit_two_sub_expTaylorSeries_eq_aSeq (m : ℕ) :
    PowerSeries.invOfUnit (2 - expTaylorSeries ℚ (m - 1)) 1 =
      PowerSeries.egf fun n ↦ (aSeq m n : ℚ) := by
  rw [show 2 - expTaylorSeries ℚ (m - 1) = 1 - (expTaylorSeries ℚ (m - 1) - 1) by ring]
  exact invOfUnit_one_sub_expTaylorSeries_eq_aSeq m

/-- Closed-form identification $r_m(n, 0) = a_n$ for all $m \ge 1$ and $n \ge 0$. -/
theorem snailRaceCount_zero_eq_aSeq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    snailRaceCount m n 0 = aSeq m n := by
  have hcoeff := congrArg (PowerSeries.coeff n) (by
    rw [snailRaceEGF_eq_invOfUnit ℚ hm 0, pow_zero, one_mul, pow_one,
      invOfUnit_two_sub_expTaylorSeries_eq_aSeq] :
    snailRaceEGF ℚ m 0 = PowerSeries.egf fun n ↦ (aSeq m n : ℚ))
  rw [coeff_snailRaceEGF, PowerSeries.coeff_egf, Algebra.algebraMap_self, RingHom.id_apply]
    at hcoeff
  simp only [RingHom.id_apply, one_div] at hcoeff
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)] at hcoeff
  exact Nat.cast_injective (R := ℚ) hcoeff

private lemma exp_sub_expTaylorSeries_eq_egf_rat {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.exp ℚ - expTaylorSeries ℚ (m - 1) =
      PowerSeries.egf fun i ↦ if m ≤ i then (1 : ℚ) else 0 := by
  ext i
  rw [map_sub, PowerSeries.coeff_exp, coeff_expTaylorSeries, PowerSeries.coeff_egf, one_div]
  by_cases him : m ≤ i
  · simp [him, show ¬ i ≤ m - 1 by omega]
  · simp [him, show i ≤ m - 1 by omega]

/-- Power-series product identity
$(e^X - T_{m-1}(X)) \sum_{n=0}^\infty a_n X^n / n! = \sum_{n=0}^\infty \bar{a}_n X^n / n!$
in `ℚ⟦X⟧` for $m \ge 1$. -/
theorem exp_sub_expTaylorSeries_mul_aSeq {m : ℕ} (hm : 1 ≤ m) :
    (PowerSeries.exp ℚ - expTaylorSeries ℚ (m - 1)) *
        (PowerSeries.egf fun n ↦ (aSeq m n : ℚ)) =
      PowerSeries.egf fun n ↦ (aBarSeq m n : ℚ) := by
  rw [exp_sub_expTaylorSeries_eq_egf_rat hm, PowerSeries.egf_mul]
  congr 1; ext n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (n.choose i : ℚ) * (if m ≤ i then (1 : ℚ) else 0) * (aSeq m j : ℚ))]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : ℚ) * (if m ≤ i then (1 : ℚ) else 0) * (aSeq m (n - i) : ℚ) =
        if i ∈ Finset.Icc m n then (n.choose i : ℚ) * (aSeq m (n - i) : ℚ) else 0 := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hmem : i ∈ Finset.Icc m n
    · rcases Finset.mem_Icc.mp hmem with ⟨h1, _⟩; simp [h1, hin]
    · rw [Finset.mem_Icc] at hmem; simp [show ¬ m ≤ i from fun h ↦ hmem ⟨h, hin⟩]
  have hfilt : (Finset.range (n + 1)).filter (· ∈ Finset.Icc m n) = Finset.Icc m n := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt, aBarSeq_def, Nat.cast_sum]
  simp only [Nat.cast_mul]

/-- Power identity
$\left(\sum_{n=0}^\infty \bar{a}_n X^n / n!\right)^k = \sum_{n=0}^\infty b_n X^n / n!$
in `ℚ⟦X⟧`. -/
theorem pow_aBarSeq_series_eq_bSeq_series (m k : ℕ) :
    (PowerSeries.egf fun n ↦ (aBarSeq m n : ℚ)) ^ k =
      PowerSeries.egf fun n ↦ (bSeq m k n : ℚ) := by
  ext n
  rw [coeff_pow_eq_sum_finAntidiagonal, PowerSeries.coeff_egf]
  have hsub : geCompositions m n k ⊆ Finset.finAntidiagonal k n := Finset.filter_subset _ _
  rw [← Finset.sum_subset hsub]
  · have hcongr : (∑ v ∈ geCompositions m n k, ∏ i : Fin k, PowerSeries.coeff (v i)
            (PowerSeries.egf fun l ↦ (aBarSeq m l : ℚ))) =
          ∑ v ∈ geCompositions m n k, (1 / (n.factorial : ℚ)) *
            ((Nat.multinomial Finset.univ v : ℚ) * ∏ i : Fin k, (aBarSeq m (v i) : ℚ)) :=
        Finset.sum_congr rfl fun v hv ↦ by
      simp_rw [PowerSeries.coeff_egf, Algebra.algebraMap_self, RingHom.id_apply, one_div,
        Finset.prod_mul_distrib,
        prod_factorial_inv_eq_multinomial_div ((mem_geCompositions_iff m n k v).mp hv).2]
      ring
    rw [hcongr, ← Finset.mul_sum, Algebra.algebraMap_self, RingHom.id_apply, bSeq_def]
    congr 1; push_cast; rfl
  · intro v hv_ant hv_not
    rw [Finset.mem_finAntidiagonal] at hv_ant
    rw [mem_geCompositions_iff] at hv_not
    obtain ⟨i, hi⟩ : ∃ i : Fin k, v i < m := by
      by_contra hall; push Not at hall; exact hv_not ⟨hall, hv_ant⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [PowerSeries.coeff_egf, aBarSeq_eq_zero_of_lt hi, Nat.cast_zero, mul_zero])

/-- Generating-function product factorization in `ℚ⟦X⟧`:
$g_{m, k}(X) = \left(\sum_{n=0}^\infty b_n X^n / n!\right)
\left(\sum_{n=0}^\infty a_n X^n / n!\right)$ for $m \ge 1$. -/
theorem snailRaceEGF_eq_bSeq_mul_aSeq {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    snailRaceEGF ℚ m k = (PowerSeries.egf fun n ↦ (bSeq m k n : ℚ)) *
        (PowerSeries.egf fun n ↦ (aSeq m n : ℚ)) := by
  rw [snailRaceEGF_eq_invOfUnit ℚ hm k, invOfUnit_two_sub_expTaylorSeries_eq_aSeq, pow_succ,
    ← mul_assoc, ← mul_pow, exp_sub_expTaylorSeries_mul_aSeq hm, pow_aBarSeq_series_eq_bSeq_series]

/-- Intermediate $b$-sequence expansion $r_m(n, k) = \sum_{l = km}^n \binom{n}{l} a_{n - l} b_l$ for
$m \ge 1$ and $k, n \ge 0$. -/
theorem snailRaceCount_eq_sum_bSeq {m : ℕ} (hm : 1 ≤ m) (k n : ℕ) :
    snailRaceCount m n k =
      ∑ l ∈ Finset.Icc (k * m) n, n.choose l * aSeq m (n - l) * bSeq m k l := by
  have hcoeff := congrArg (PowerSeries.coeff n) (by
    rw [snailRaceEGF_eq_bSeq_mul_aSeq hm k, PowerSeries.egf_mul] :
    snailRaceEGF ℚ m k = PowerSeries.egf fun j ↦
      ∑ ij ∈ Finset.antidiagonal j, (j.choose ij.1 : ℚ) * (bSeq m k ij.1 : ℚ) *
        (aSeq m ij.2 : ℚ))
  rw [coeff_snailRaceEGF, PowerSeries.coeff_egf, Algebra.algebraMap_self, RingHom.id_apply,
    one_div, div_eq_inv_mul] at hcoeff
  have hrat : (snailRaceCount m n k : ℚ) =
      ∑ ij ∈ Finset.antidiagonal n,
        (n.choose ij.1 : ℚ) * (bSeq m k ij.1 : ℚ) * (aSeq m ij.2 : ℚ) :=
    mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hcoeff
  have hnat : snailRaceCount m n k =
      ∑ ij ∈ Finset.antidiagonal n, n.choose ij.1 * bSeq m k ij.1 * aSeq m ij.2 := by
    exact_mod_cast hrat
  rw [hnat, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun l j ↦ n.choose l * bSeq m k l * aSeq m j)]
  have hterm : ∀ l ∈ Finset.range (n + 1),
      n.choose l * bSeq m k l * aSeq m (n - l) =
        if l ∈ Finset.Icc (k * m) n then n.choose l * aSeq m (n - l) * bSeq m k l else 0 := by
    intro l _
    by_cases hmem : l ∈ Finset.Icc (k * m) n
    · simp only [hmem, ↓reduceIte]; ring
    · rw [Finset.mem_Icc] at hmem
      by_cases hln : l ≤ n
      · simp [hmem, bSeq_eq_zero_of_lt (by omega : l < k * m)]
      · simp [hln, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hln)]
  have hfilt : (Finset.range (n + 1)).filter (· ∈ Finset.Icc (k * m) n) = Finset.Icc (k * m) n := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt]

/-- Closed-form formula in $\mathbb{N}$: for $m \ge 1$ and $k, n \ge 0$,
$$r_m(n, k) = \sum_{l = km}^n \binom{n}{l} a_{n - l}
\sum_{v \in \mathrm{geCompositions}(m, l, k)} \binom{l}{v_1,\ldots,v_k}
\prod_{i=1}^k \sum_{j=m}^{v_i} \binom{v_i}{j} a_{v_i - j}.$$ -/
theorem snailRaceCount_eq_closedForm {m : ℕ} (hm : 1 ≤ m) (k n : ℕ) :
    snailRaceCount m n k = ∑ l ∈ Finset.Icc (k * m) n, n.choose l * aSeq m (n - l) *
        ∑ v ∈ geCompositions m l k, Nat.multinomial Finset.univ v *
            ∏ i : Fin k, ∑ j ∈ Finset.Icc m (v i), (v i).choose j * aSeq m (v i - j) := by
  rw [snailRaceCount_eq_sum_bSeq hm k n]; simp only [bSeq_def, aBarSeq_def]

/-- Rational factorial-quotient closed-form formula in `ℚ` for all $m \ge 1$ and $k, n \ge 0$. -/
theorem snailRaceCount_eq_closedForm_rat {m : ℕ} (hm : 1 ≤ m) (k n : ℕ) :
    (snailRaceCount m n k : ℚ) =
      ∑ l ∈ Finset.Icc (k * m) n, (n.choose l : ℚ) * (aSeq m (n - l) : ℚ) *
          ∑ v ∈ geCompositions m l k, ((l.factorial : ℚ) / ∏ i : Fin k, ((v i).factorial : ℚ)) *
              ∏ i : Fin k, ∑ j ∈ Finset.Icc m (v i),
                ((v i).choose j : ℚ) * (aSeq m (v i - j) : ℚ) := by
  rw [snailRaceCount_eq_closedForm hm k n]; push_cast
  refine Finset.sum_congr rfl fun l _ ↦ ?_; congr 1
  exact Finset.sum_congr rfl fun v hv ↦ by
    rw [rat_multinomial_eq ((mem_geCompositions_iff m l k v).mp hv).2]

end Papers.arxiv_2607_02085
