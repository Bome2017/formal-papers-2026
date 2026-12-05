module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Wenxiang Zhu, "A Snail Race
   Problem", arXiv:2607.02085, https://arxiv.org/abs/2607.02085. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_02085/README.md.
-/

public import Papers.arxiv_2607_02085.Recurrence
public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import PaperLib.NumberTheory.NewtonPolygon.ExponentialTaylor
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Exponential Generating Functions in `R⟦X⟧` (Section 3)

Formal power series formulation of Theorem 7 from Section 3 of Yu Chen and Wenxiang Zhu, *A
Snail Race Problem* (`arXiv:2607.02085`), in
`R⟦X⟧` for any `ℚ`-algebra `R`, built on `PowerSeries.egf` and `Polynomial.expTaylor`:

- `snailRaceEGF R m k`: the formal EGF $\sum_{n=0}^\infty r_m(n,k) X^n / n! \in R⟦X⟧$.
- `expTaylorSeries R d`: the truncated Taylor polynomial $T_d(X) = \sum_{n=0}^d X^n / n! \in R⟦X⟧$.
- `expTaylorSeries_eq_trunc_exp`: $T_d(X) = \mathrm{trunc}_{d+1}(e^X)$.
- `snailRaceEGF_mul_two_sub_zero` (`\eqref{gfm0}`): $(2 - T_{m-1}(X))\, g_{m,0}(X) = 1$.
- `snailRaceEGF_mul_two_sub_succ` (`\eqref{gfm1}`):
  $(2 - T_{m-1}(X))\, g_{m,k+1}(X) = (e^X - T_{m-1}(X))\, g_{m,k}(X)$.
- `snailRaceEGF_eq_invOfUnit`, `snailRaceEGF_eq_div` (`\label{generating-function}`, `\eqref{gfm}`):
  $g_{m,k}(X) = (e^X - T_{m-1}(X))^k / (2 - T_{m-1}(X))^{k+1}$.

## Main declarations

- `Papers.arxiv_2607_02085.snailRaceEGF`
- `Papers.arxiv_2607_02085.expTaylorSeries`
- `Papers.arxiv_2607_02085.expTaylorSeries_eq_trunc_exp`
- `Papers.arxiv_2607_02085.snailRaceEGF_mul_two_sub_zero`
- `Papers.arxiv_2607_02085.snailRaceEGF_mul_two_sub_succ`
- `Papers.arxiv_2607_02085.snailRaceEGF_mul_two_sub_pow`
- `Papers.arxiv_2607_02085.snailRaceEGF_eq_invOfUnit`
- `Papers.arxiv_2607_02085.snailRaceEGF_eq_div`

## Source correspondence

- `SnailRaceProblem_with_author_details.tex` (`arXiv:2607.02085`):
  - EGF definition (`lines 214–217`): `snailRaceEGF`.
  - Theorem 7 (`\label{generating-function}`, `lines 219–270`): `snailRaceEGF_mul_two_sub_zero`,
    `snailRaceEGF_mul_two_sub_succ`, `snailRaceEGF_mul_two_sub_pow`, `snailRaceEGF_eq_invOfUnit`,
    `snailRaceEGF_eq_div`.

## Formalization notes

None.
-/

public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_2607_02085

/-- The formal exponential generating function $g_{m, k}(X) = \sum_{n=0}^\infty r_m(n,k) X^n / n!$
in `R⟦X⟧`. -/
noncomputable abbrev snailRaceEGF (R : Type*) [CommRing R] [Algebra ℚ R] (m k : ℕ) : R⟦X⟧ :=
  PowerSeries.egf fun n ↦ (snailRaceCount m n k : R)

theorem coeff_snailRaceEGF (R : Type*) [CommRing R] [Algebra ℚ R] (m k n : ℕ) :
    PowerSeries.coeff n (snailRaceEGF R m k) =
      algebraMap ℚ R ((snailRaceCount m n k : ℚ) / (n.factorial : ℚ)) := by
  rw [snailRaceEGF, PowerSeries.coeff_egf, one_div, div_eq_inv_mul, map_mul, map_natCast]

/-- The $d$-th order Taylor polynomial $T_d(X) = \sum_{n=0}^d X^n / n!$ of $e^X$ in `R⟦X⟧`. -/
noncomputable abbrev expTaylorSeries (R : Type*) [CommRing R] [Algebra ℚ R] (d : ℕ) : R⟦X⟧ :=
  (Polynomial.expTaylor R d : R⟦X⟧)

/-- Truncated exponential series characterization of `expTaylorSeries`:
$T_d(X) = \mathrm{trunc}_{d+1}(e^X)$ in `R⟦X⟧`. -/
theorem expTaylorSeries_eq_trunc_exp (R : Type*) [CommRing R] [Algebra ℚ R] (d : ℕ) :
    expTaylorSeries R d = (PowerSeries.trunc (d + 1) (PowerSeries.exp R) : R⟦X⟧) := by
  rw [expTaylorSeries, Polynomial.expTaylor_eq_trunc_exp]

theorem coeff_expTaylorSeries (R : Type*) [CommRing R] [Algebra ℚ R] (d n : ℕ) :
    PowerSeries.coeff n (expTaylorSeries R d) =
      if n ≤ d then algebraMap ℚ R ((n.factorial : ℚ)⁻¹) else 0 := by
  rw [expTaylorSeries, Polynomial.coeff_coe, Polynomial.coeff_expTaylor, one_div]

theorem constantCoeff_expTaylorSeries (R : Type*) [CommRing R] [Algebra ℚ R] (d : ℕ) :
    PowerSeries.constantCoeff (expTaylorSeries R d) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_expTaylorSeries]
  simp

@[simp]
theorem constantCoeff_two_sub_expTaylorSeries (R : Type*) [CommRing R] [Algebra ℚ R] (d : ℕ) :
    PowerSeries.constantCoeff (2 - expTaylorSeries R d) = 1 := by
  rw [map_sub, map_ofNat, constantCoeff_expTaylorSeries]
  norm_num

private lemma one_eq_egf (R : Type*) [CommRing R] [Algebra ℚ R] :
    (1 : R⟦X⟧) = PowerSeries.egf fun n ↦ if n = 0 then (1 : R) else 0 := by
  ext n
  rw [PowerSeries.coeff_one, PowerSeries.coeff_egf]
  rcases n with _ | n <;> simp

private lemma expTaylorSeries_sub_one_eq_egf (R : Type*) [CommRing R] [Algebra ℚ R] (d : ℕ) :
    expTaylorSeries R d - 1 = PowerSeries.egf fun i ↦ if 1 ≤ i ∧ i ≤ d then (1 : R) else 0 := by
  ext i
  rw [map_sub, coeff_expTaylorSeries, PowerSeries.coeff_one, PowerSeries.coeff_egf, one_div]
  rcases i with _ | i <;> simp

private lemma exp_sub_expTaylorSeries_eq_egf (R : Type*) [CommRing R] [Algebra ℚ R]
    {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.exp R - expTaylorSeries R (m - 1) =
      PowerSeries.egf fun i ↦ if m ≤ i then (1 : R) else 0 := by
  ext i
  rw [map_sub, PowerSeries.coeff_exp, coeff_expTaylorSeries, PowerSeries.coeff_egf, one_div]
  by_cases him : m ≤ i
  · have hnot : ¬ i ≤ m - 1 := by omega
    simp [him, hnot]
  · have hle : i ≤ m - 1 := by omega
    simp [him, hle]

private lemma expTaylorSeries_sub_one_mul_snailRaceEGF (R : Type*) [CommRing R] [Algebra ℚ R]
    (m k : ℕ) :
    (expTaylorSeries R (m - 1) - 1) * snailRaceEGF R m k =
      PowerSeries.egf fun n ↦
        ∑ i ∈ Finset.Icc 1 (m - 1), (n.choose i : R) * (snailRaceCount m (n - i) k : R) := by
  rw [expTaylorSeries_sub_one_eq_egf, snailRaceEGF, PowerSeries.egf_mul]
  congr 1; ext n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (n.choose i : R) * (if 1 ≤ i ∧ i ≤ m - 1 then (1 : R) else 0) *
      (snailRaceCount m j k : R))]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : R) * (if 1 ≤ i ∧ i ≤ m - 1 then (1 : R) else 0) *
        (snailRaceCount m (n - i) k : R) =
      if i ∈ Finset.Icc 1 (m - 1) then
        (n.choose i : R) * (snailRaceCount m (n - i) k : R)
      else 0 := by
    intro i _
    by_cases hmem : i ∈ Finset.Icc 1 (m - 1)
    · rcases Finset.mem_Icc.mp hmem with ⟨h1, h2⟩
      simp [h1, h2]
    · rw [Finset.mem_Icc] at hmem
      simp [hmem]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_subset (fun _ h ↦ (Finset.mem_filter.mp h).2) fun i hi1 hi2 ↦ ?_
  rw [Finset.mem_filter, not_and] at hi2
  have hni : n < i := by
    by_contra hle
    exact hi2 (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle))) hi1
  rw [Nat.choose_eq_zero_of_lt hni, Nat.cast_zero, zero_mul]

private lemma exp_sub_expTaylorSeries_mul_snailRaceEGF (R : Type*) [CommRing R] [Algebra ℚ R]
    {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (PowerSeries.exp R - expTaylorSeries R (m - 1)) * snailRaceEGF R m k =
      PowerSeries.egf fun n ↦
        ∑ i ∈ Finset.Icc m n, (n.choose i : R) * (snailRaceCount m (n - i) k : R) := by
  rw [exp_sub_expTaylorSeries_eq_egf R hm, snailRaceEGF, PowerSeries.egf_mul]
  congr 1; ext n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (n.choose i : R) * (if m ≤ i then (1 : R) else 0) *
      (snailRaceCount m j k : R))]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : R) * (if m ≤ i then (1 : R) else 0) *
        (snailRaceCount m (n - i) k : R) =
      if i ∈ Finset.Icc m n then
        (n.choose i : R) * (snailRaceCount m (n - i) k : R)
      else 0 := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hmem : i ∈ Finset.Icc m n
    · rcases Finset.mem_Icc.mp hmem with ⟨h1, h2⟩
      simp [h1, h2]
    · rw [Finset.mem_Icc] at hmem
      have him : ¬ m ≤ i := fun h ↦ hmem ⟨h, hin⟩
      simp [him]
  have hfilt : (Finset.range (n + 1)).filter (· ∈ Finset.Icc m n) = Finset.Icc m n := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt]

/-- Formal base identity in `R⟦X⟧`: $(2 - T_{m-1}(X))\, g_{m, 0}(X) = 1$ for $m \ge 1$. -/
theorem snailRaceEGF_mul_two_sub_zero (R : Type*) [CommRing R] [Algebra ℚ R]
    {m : ℕ} (hm : 1 ≤ m) :
    (2 - expTaylorSeries R (m - 1)) * snailRaceEGF R m 0 = 1 := by
  have h1 : snailRaceEGF R m 0 = 1 + (expTaylorSeries R (m - 1) - 1) * snailRaceEGF R m 0 := by
    rw [expTaylorSeries_sub_one_mul_snailRaceEGF, one_eq_egf, ← PowerSeries.egf_add, snailRaceEGF]
    congr 1; ext n
    rcases n with _ | n
    · simp only [Pi.add_apply, snailRaceCount_zero_zero, Nat.cast_one, ↓reduceIte, left_eq_add]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_Icc.mp hi).1, Nat.cast_zero, zero_mul]
    · simp only [Pi.add_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
      rw [snailRaceCount_recurrence_zero hm (Nat.succ_pos n), Nat.cast_sum]
      simp only [Nat.cast_mul]
  have h2 : (2 - expTaylorSeries R (m - 1)) * snailRaceEGF R m 0 =
      snailRaceEGF R m 0 - (expTaylorSeries R (m - 1) - 1) * snailRaceEGF R m 0 := by ring
  rw [h2]
  nth_rw 1 [h1]
  rw [add_sub_cancel_right]

/-- Formal recurrence step in `R⟦X⟧`:
$(2 - T_{m-1}(X))\, g_{m, k+1}(X) = (e^X - T_{m-1}(X))\, g_{m, k}(X)$ for $m \ge 1$. -/
theorem snailRaceEGF_mul_two_sub_succ (R : Type*) [CommRing R] [Algebra ℚ R]
    {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (2 - expTaylorSeries R (m - 1)) * snailRaceEGF R m (k + 1) =
      (PowerSeries.exp R - expTaylorSeries R (m - 1)) * snailRaceEGF R m k := by
  have h1 : snailRaceEGF R m (k + 1) =
      (expTaylorSeries R (m - 1) - 1) * snailRaceEGF R m (k + 1) +
        (PowerSeries.exp R - expTaylorSeries R (m - 1)) * snailRaceEGF R m k := by
    rw [expTaylorSeries_sub_one_mul_snailRaceEGF, exp_sub_expTaylorSeries_mul_snailRaceEGF R hm,
      ← PowerSeries.egf_add, snailRaceEGF]
    congr 1; ext n
    rcases n with _ | n
    · have hempty : Finset.Icc m 0 = ∅ := by
        ext i; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      simp [hempty]
    · simp only [Pi.add_apply]
      rw [snailRaceCount_recurrence_succ hm (Nat.succ_pos n) k, Nat.cast_add, Nat.cast_sum,
        Nat.cast_sum]
      simp only [Nat.cast_mul]
  have h2 : (2 - expTaylorSeries R (m - 1)) * snailRaceEGF R m (k + 1) =
      snailRaceEGF R m (k + 1) - (expTaylorSeries R (m - 1) - 1) * snailRaceEGF R m (k + 1) := by
    ring
  rw [h2]
  nth_rw 1 [h1]
  rw [add_sub_cancel_left]

/-- Cleared-denominator formal identity in `R⟦X⟧`:
$(2 - T_{m-1}(X))^{k+1}\, g_{m, k}(X) = (e^X - T_{m-1}(X))^k$ for $m \ge 1$ and $k \ge 0$. -/
theorem snailRaceEGF_mul_two_sub_pow (R : Type*) [CommRing R] [Algebra ℚ R]
    {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (2 - expTaylorSeries R (m - 1)) ^ (k + 1) * snailRaceEGF R m k =
      (PowerSeries.exp R - expTaylorSeries R (m - 1)) ^ k := by
  induction k with
  | zero => simp [snailRaceEGF_mul_two_sub_zero R hm]
  | succ k ih =>
    calc
      (2 - expTaylorSeries R (m - 1)) ^ (k + 2) * snailRaceEGF R m (k + 1)
          = (2 - expTaylorSeries R (m - 1)) ^ (k + 1) *
              ((2 - expTaylorSeries R (m - 1)) * snailRaceEGF R m (k + 1)) := by ring
      _ = (2 - expTaylorSeries R (m - 1)) ^ (k + 1) *
            ((PowerSeries.exp R - expTaylorSeries R (m - 1)) * snailRaceEGF R m k) := by
          rw [snailRaceEGF_mul_two_sub_succ R hm k]
      _ = (PowerSeries.exp R - expTaylorSeries R (m - 1)) *
            ((2 - expTaylorSeries R (m - 1)) ^ (k + 1) * snailRaceEGF R m k) := by ring
      _ = (PowerSeries.exp R - expTaylorSeries R (m - 1)) *
            (PowerSeries.exp R - expTaylorSeries R (m - 1)) ^ k := by rw [ih]
      _ = (PowerSeries.exp R - expTaylorSeries R (m - 1)) ^ (k + 1) := by ring

/-- Formal exponential generating function formula in `R⟦X⟧` using `PowerSeries.invOfUnit` at `1`
for $m \ge 1$ and $k \ge 0$. -/
theorem snailRaceEGF_eq_invOfUnit (R : Type*) [CommRing R] [Algebra ℚ R]
    {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    snailRaceEGF R m k =
      (PowerSeries.exp R - expTaylorSeries R (m - 1)) ^ k *
        (PowerSeries.invOfUnit (2 - expTaylorSeries R (m - 1)) 1) ^ (k + 1) := by
  have hinv : PowerSeries.invOfUnit (2 - expTaylorSeries R (m - 1)) 1 *
      (2 - expTaylorSeries R (m - 1)) = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by simp)
  calc
    snailRaceEGF R m k
        = (PowerSeries.invOfUnit (2 - expTaylorSeries R (m - 1)) 1 *
            (2 - expTaylorSeries R (m - 1))) ^ (k + 1) * snailRaceEGF R m k := by
          rw [hinv, one_pow, one_mul]
    _ = (PowerSeries.invOfUnit (2 - expTaylorSeries R (m - 1)) 1) ^ (k + 1) *
          ((2 - expTaylorSeries R (m - 1)) ^ (k + 1) * snailRaceEGF R m k) := by
          rw [mul_pow]; ring
    _ = (PowerSeries.exp R - expTaylorSeries R (m - 1)) ^ k *
          (PowerSeries.invOfUnit (2 - expTaylorSeries R (m - 1)) 1) ^ (k + 1) := by
        rw [snailRaceEGF_mul_two_sub_pow R hm k]; ring

/-- Formal exponential generating function formula over a field $K$ of characteristic $0$:
$g_{m, k}(X) = (e^X - T_{m-1}(X))^k / (2 - T_{m-1}(X))^{k+1}$ in `K⟦X⟧` for $m \ge 1$ and
$k \ge 0$. -/
theorem snailRaceEGF_eq_div (K : Type*) [Field K] [Algebra ℚ K]
    {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    snailRaceEGF K m k =
      (PowerSeries.exp K - expTaylorSeries K (m - 1)) ^ k *
        (2 - expTaylorSeries K (m - 1))⁻¹ ^ (k + 1) := by
  have hne : PowerSeries.constantCoeff (2 - expTaylorSeries K (m - 1)) ≠ 0 := by simp
  have hinv : (2 - expTaylorSeries K (m - 1))⁻¹ =
      PowerSeries.invOfUnit (2 - expTaylorSeries K (m - 1)) 1 := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one hne]
    exact PowerSeries.invOfUnit_mul _ 1 (by simp)
  rw [hinv]
  exact snailRaceEGF_eq_invOfUnit K hm k

end Papers.arxiv_2607_02085
