module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "Counting with Hiccup
   Sequences", arXiv:2610.13908, https://arxiv.org/abs/2610.13908v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RamseyCore
public import Papers.arxiv_2610_13908.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Ramsey Core Numbers via Hiccup Sequences

This module formalizes Section 7 of Benoît Cloitre, *Counting with Hiccup Sequences*
(`arXiv:2610.13908v1`), expressing multicolor Ramsey core numbers (`SimpleGraph.ramseyCore`) in
terms of the standard $(0, q + 2, 1, 2)$-hiccup sequences $a_q$, their complement enumerations
$c_q$, and their complement counting functions $C_q$.

For positive integer thresholds $t_1, \ldots, t_\ell \ge 1$ with shifted degree parameters
$d_i = t_i - 1$, degree sum $D = \sum_{i = 1}^\ell d_i$, and elementary symmetric pair sum
$p = \sum_{1 \le i < j \le \ell} d_i d_j$, Bickle's formula yields
$$\mathrm{rc}(t_1, \ldots, t_\ell)
  = D + \left\lceil \frac{1}{2} + \sqrt{2 p + \frac{9}{4}} \right\rceil
  = D + 1 + C_1(p + 1)
  = a_1(p + 1) + D - p - 1,$$
specializing for two colors to $\mathrm{rc}(s, t) = a_1((s - 1)(t - 1) + 1) - (s - 2)(t - 2)$ and
for forests versus $(t - 1)$-degenerate graphs to $\mathrm{rc}(2, t) = t + r + 1 = a_1(t)$, where
$\binom{r}{2} < t \le \binom{r + 1}{2}$. Fixing the sum $D = \sum_{i = 1}^q (t_i - 1)$ with
$t_i \ge 2$ ($q \ge 1$, $D \ge q$), the maximum $\mathcal{R}_q(D)$ of
$\mathrm{rc}(t_1, \ldots, t_q)$ is attained whenever the $t_i$ differ by at most $1$ and equals
$$\mathcal{R}_q(D) = D + 1 + C_1\!\left(\binom{D}{2} - c_q(D - q + 1) + 2\right).$$

## Main declarations

* `HiccupSequence.ramseyCoreDegSum`, `HiccupSequence.ramseyCorePairSum`: the shifted degree sum
  $D = \sum_{i = 1}^\ell (t_i - 1)$ and pair sum
  $p = \sum_{1 \le i < j \le \ell} (t_i - 1)(t_j - 1)$, together with
  `HiccupSequence.choose_ramseyCoreDegSum_eq` and
  `HiccupSequence.ramseyCorePairSum_eq_choose_sub`.
* `HiccupSequence.intCast_choose_ramseyCore_excess`: the complete-graph edge excess identity
  $\binom{N}{2} - \sum_{i = 1}^\ell \bigl(d_i N - \binom{t_i}{2}\bigr) = \binom{r + 1}{2} - p$ at
  $N = D + r + 1$.
* `HiccupSequence.intCast_ramseyCore_eq_degSum_add_ceil`,
  `HiccupSequence.ramseyCore_eq_degSum_add_natCeil`: Bickle's radical ceiling formula for
  $\mathrm{rc}(t_1, \ldots, t_\ell)$ in terms of $D$ and $p$.
* `HiccupSequence.hiccupComplCount_one_succ_eq_iff`,
  `HiccupSequence.choose_hiccupComplCount_one_succ_le_and_lt`: triangular-interval characterization
  of $r = C_1(p + 1)$ via $\binom{r}{2} \le p < \binom{r + 1}{2}$.
* `HiccupSequence.ramseyCore_eq_add_hiccupComplCount_one`,
  `HiccupSequence.intCast_ramseyCore_eq_stdHiccupSeq_one`,
  `HiccupSequence.intCast_ramseyCore_pair_eq_stdHiccupSeq_one`,
  `HiccupSequence.ramseyCore_pair_eq_stdHiccupSeq_one_sub`: multicolor and two-color expressions of
  Ramsey core numbers through $C_1$ and $a_1$.
* `HiccupSequence.ramseyCore_three_eq_stdHiccupSeq_one`,
  `HiccupSequence.map_ramseyCore_three_eight`: specialization
  $\mathrm{rc}(3, t) = a_1(2 t - 1) + 2 - t$ and verification of its first eight values
  $4, 6, 8, 10, 11, 13, 14, 15$.
* `HiccupSequence.existsUnique_choose_two_lt_and_le`,
  `HiccupSequence.hiccupComplCount_one_eq_iff_choose_lt_and_le`,
  `HiccupSequence.ramseyCore_two_eq_add_and_stdHiccupSeq_one`,
  `HiccupSequence.ramseyCore_two_eq_stdHiccupSeq_one`: forest Ramsey core identity
  $\mathrm{rc}(2, t) = t + r + 1 = a_1(t)$.
* `HiccupSequence.fixedSumRamseyCoreSet`, `HiccupSequence.maxRamseyCoreFixedSum`,
  `HiccupSequence.hiccupCompl_le_choose_add_one`,
  `HiccupSequence.ramseyCore_eq_maxRamseyCoreFixedSum_of_balanced`,
  `HiccupSequence.isGreatest_fixedSumRamseyCoreSet`, `HiccupSequence.maxRamseyCoreFixedSum_eq`,
  `HiccupSequence.intCast_choose_add_two_sub_hiccupCompl`: attainment on balanced tuples and closed
  formula for $\mathcal{R}_q(D)$ via $C_1$ and $c_q$.
* `HiccupSequence.hiccupCompl_three_six`, `HiccupSequence.hiccupComplCount_one_twentyTwo`,
  `HiccupSequence.maxRamseyCoreFixedSum_three_eight`, `HiccupSequence.ramseyCore_four_four_three`:
  concrete evaluation $\mathcal{R}_3(8) = 16 = \mathrm{rc}(4, 4, 3)$.

## Source correspondence

* Section 7, Subsection 7.1 (Bickle's formula, Equation `(7.1)`, and
  `\label{eq:bickle}`): `HiccupSequence.ramseyCoreDegSum`, `HiccupSequence.ramseyCorePairSum`,
  `HiccupSequence.intCast_choose_ramseyCore_excess`,
  `HiccupSequence.intCast_ramseyCore_eq_degSum_add_ceil`,
  `HiccupSequence.ramseyCore_eq_degSum_add_natCeil`,
  `HiccupSequence.hiccupComplCount_one_succ_eq_iff`,
  `HiccupSequence.choose_hiccupComplCount_one_succ_le_and_lt`.
* Section 7.1, Corollary (`\label{eq:multiramseyC}`, Equations `(7.4)`–`(7.5)`, and
  $\mathrm{rc}(3, t)$ example): `HiccupSequence.ramseyCore_eq_add_hiccupComplCount_one`,
  `HiccupSequence.intCast_ramseyCore_eq_stdHiccupSeq_one`,
  `HiccupSequence.intCast_ramseyCore_pair_eq_stdHiccupSeq_one`,
  `HiccupSequence.ramseyCore_pair_eq_stdHiccupSeq_one_sub`,
  `HiccupSequence.ramseyCore_three_eq_stdHiccupSeq_one`,
  `HiccupSequence.map_ramseyCore_three_eight`.
* Section 7.2 (Forests, Equation `(7.6)`):
  `HiccupSequence.existsUnique_choose_two_lt_and_le`,
  `HiccupSequence.hiccupComplCount_one_eq_iff_choose_lt_and_le`,
  `HiccupSequence.ramseyCore_two_eq_add_and_stdHiccupSeq_one`,
  `HiccupSequence.ramseyCore_two_eq_stdHiccupSeq_one`.
* Section 7.3 (A fixed sum, Equation `(7.7)`, and $q = 3, D = 8$ example):
  `HiccupSequence.fixedSumRamseyCoreSet`, `HiccupSequence.maxRamseyCoreFixedSum`,
  `HiccupSequence.hiccupCompl_le_choose_add_one`,
  `HiccupSequence.ramseyCore_eq_maxRamseyCoreFixedSum_of_balanced`,
  `HiccupSequence.isGreatest_fixedSumRamseyCoreSet`, `HiccupSequence.maxRamseyCoreFixedSum_eq`,
  `HiccupSequence.intCast_choose_add_two_sub_hiccupCompl`,
  `HiccupSequence.hiccupCompl_three_six`, `HiccupSequence.hiccupComplCount_one_twentyTwo`,
  `HiccupSequence.maxRamseyCoreFixedSum_three_eight`, `HiccupSequence.ramseyCore_four_four_three`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace HiccupSequence

/-! ### Private binomial and triangular-number helpers -/

private lemma choose_two_succ (a : ℕ) : (a + 1).choose 2 = a.choose 2 + a := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma choose_two_add_choose_two_succ (a : ℕ) :
    a.choose 2 + (a + 1).choose 2 = a * a := by
  induction a with
  | zero => simp
  | succ k ih =>
    have h1 := choose_two_succ k
    have h2 := choose_two_succ (k + 1)
    calc
      (k + 1).choose 2 + (k + 1 + 1).choose 2
        = (k.choose 2 + (k + 1).choose 2) + (2 * k + 1) := by omega
      _ = k * k + (2 * k + 1) := by rw [ih]
      _ = (k + 1) * (k + 1) := by ring

private lemma two_mul_choose_two_add (a : ℕ) : 2 * a.choose 2 + a = a * a := by
  have h := choose_two_add_choose_two_succ a
  rw [choose_two_succ] at h
  omega

private lemma two_mul_intCast_choose_two (a : ℕ) :
    2 * (a.choose 2 : ℤ) = (a : ℤ) * ((a : ℤ) - 1) := by
  have h : (2 * a.choose 2 + a : ℤ) = (a : ℤ) * (a : ℤ) := by
    exact_mod_cast two_mul_choose_two_add a
  linarith

private lemma choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, choose_two_succ (a + k), ih, choose_two_succ k]
    ring

private lemma choose_two_sum {ℓ : ℕ} (d : Fin ℓ → ℕ) :
    (∑ i : Fin ℓ, d i).choose 2 =
      (∑ i : Fin ℓ, (d i).choose 2) +
        ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), d i * d j := by
  induction ℓ with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, choose_two_add, ih (fun i ↦ d i.succ), Fin.sum_univ_succ,
      Fin.sum_univ_succ]
    have h0 : Finset.univ.filter ((0 : Fin (m + 1)) < ·) = Finset.univ.image Fin.succ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hj ↦ ⟨j.pred hj.ne', Fin.succ_pred j hj.ne'⟩,
        fun ⟨k, hk⟩ ↦ hk ▸ Fin.succ_pos k⟩
    have hsucc : ∀ i : Fin m,
        Finset.univ.filter (i.succ < ·) = (Finset.univ.filter (i < ·)).image Fin.succ := by
      intro i
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hj ↦ ?_, ?_⟩
      · have hj0 : j ≠ 0 := ((Fin.succ_pos i).trans hj).ne'
        refine ⟨j.pred hj0, ?_, Fin.succ_pred j hj0⟩
        exact Fin.succ_lt_succ_iff.mp (by rwa [Fin.succ_pred j hj0])
      · rintro ⟨k, hk, rfl⟩
        exact Fin.succ_lt_succ_iff.mpr hk
    rw [h0, Finset.sum_image (Fin.succ_injective _).injOn, ← Finset.mul_sum]
    have hrest : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i.succ < ·), d i.succ * d j) =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), d i.succ * d j.succ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsucc i, Finset.sum_image (Fin.succ_injective _).injOn]
    rw [hrest]
    ring

private lemma sq_sum_eq_sum_sq_add_two_mul {ℓ : ℕ} (d : Fin ℓ → ℕ) :
    (∑ i : Fin ℓ, d i) * (∑ i : Fin ℓ, d i) =
      (∑ i : Fin ℓ, d i * d i) +
        2 * ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), d i * d j := by
  have h1 := two_mul_choose_two_add (∑ i : Fin ℓ, d i)
  rw [choose_two_sum] at h1
  have h2 : (∑ i : Fin ℓ, d i * d i) = ∑ i : Fin ℓ, (2 * (d i).choose 2 + d i) :=
    Finset.sum_congr rfl fun i _ ↦ (two_mul_choose_two_add (d i)).symm
  rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  omega

private lemma mul_succ_div_two_eq_choose_succ (m : ℕ) :
    m * (m + 1) / 2 = (m + 1).choose 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private lemma hiccupCompl_one_eq_one_add_choose {j : ℕ} (hj : 1 ≤ j) :
    hiccupCompl 1 j = 1 + j.choose 2 := by
  have heq := hiccupCompl_eq_closed (q := 1) (j := j) (m := j - 1) (r := 0)
    le_rfl hj (by omega) (by decide)
  rw [heq, mul_succ_div_two_eq_choose_succ, Nat.sub_add_cancel hj]
  omega

/-! ### Subsection 7.1: Bickle's Formula and Multicolor Hiccup Expressions -/

/-- The shifted degree sum $D = \sum_{i = 1}^\ell (t_i - 1)$ associated with a Ramsey core
threshold tuple $t : \mathrm{Fin}\,\ell \to \mathbb{N}$. -/
def ramseyCoreDegSum {ℓ : ℕ} (t : Fin ℓ → ℕ) : ℕ :=
  ∑ i : Fin ℓ, (t i - 1)

/-- Definitional expansion of `HiccupSequence.ramseyCoreDegSum`. -/
theorem ramseyCoreDegSum_def {ℓ : ℕ} (t : Fin ℓ → ℕ) :
    ramseyCoreDegSum t = ∑ i : Fin ℓ, (t i - 1) := rfl

@[simp, grind =]
theorem ramseyCoreDegSum_zero (t : Fin 0 → ℕ) : ramseyCoreDegSum t = 0 := by
  simp [ramseyCoreDegSum]

@[simp, grind =]
theorem ramseyCoreDegSum_one (t : Fin 1 → ℕ) : ramseyCoreDegSum t = t 0 - 1 := by
  simp [ramseyCoreDegSum]

@[simp, grind =]
theorem ramseyCoreDegSum_pair (s t : ℕ) :
    ramseyCoreDegSum ![s, t] = (s - 1) + (t - 1) := by
  rw [ramseyCoreDegSum, Fin.sum_univ_two]
  rfl

/-- Three-color specialization of `ramseyCoreDegSum`. -/
theorem ramseyCoreDegSum_triple (a b c : ℕ) :
    ramseyCoreDegSum ![a, b, c] = (a - 1) + (b - 1) + (c - 1) := by
  rw [ramseyCoreDegSum, Fin.sum_univ_three]
  rfl

/-- The elementary symmetric pair sum
$p = \sum_{1 \le i < j \le \ell} (t_i - 1)(t_j - 1)$ associated with a Ramsey core threshold tuple
$t : \mathrm{Fin}\,\ell \to \mathbb{N}$. -/
def ramseyCorePairSum {ℓ : ℕ} (t : Fin ℓ → ℕ) : ℕ :=
  ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), (t i - 1) * (t j - 1)

/-- Definitional expansion of `HiccupSequence.ramseyCorePairSum`. -/
theorem ramseyCorePairSum_def {ℓ : ℕ} (t : Fin ℓ → ℕ) :
    ramseyCorePairSum t =
      ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), (t i - 1) * (t j - 1) := rfl

@[simp, grind =]
theorem ramseyCorePairSum_zero (t : Fin 0 → ℕ) : ramseyCorePairSum t = 0 := by
  simp [ramseyCorePairSum]

@[simp, grind =]
theorem ramseyCorePairSum_one (t : Fin 1 → ℕ) : ramseyCorePairSum t = 0 := by
  rw [ramseyCorePairSum, Fin.sum_univ_one]
  have hempty : Finset.univ.filter ((0 : Fin 1) < ·) = ∅ := by decide
  rw [hempty, Finset.sum_empty]

@[simp, grind =]
theorem ramseyCorePairSum_pair (s t : ℕ) :
    ramseyCorePairSum ![s, t] = (s - 1) * (t - 1) := by
  rw [ramseyCorePairSum, Fin.sum_univ_two]
  have h0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
  have h1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
  simp [h0, h1]

/-- Decomposition $\binom{D}{2} = \sum_{i = 1}^\ell \binom{t_i - 1}{2} + p$ relating the binomial
coefficient of `ramseyCoreDegSum t` to `ramseyCorePairSum t`. -/
theorem choose_ramseyCoreDegSum_eq {ℓ : ℕ} (t : Fin ℓ → ℕ) :
    (ramseyCoreDegSum t).choose 2 =
      (∑ i : Fin ℓ, (t i - 1).choose 2) + ramseyCorePairSum t :=
  choose_two_sum fun i ↦ t i - 1

/-- Subtracted form $p = \binom{D}{2} - \sum_{i = 1}^\ell \binom{t_i - 1}{2}$ expressing
`ramseyCorePairSum t` via `ramseyCoreDegSum t`. -/
theorem ramseyCorePairSum_eq_choose_sub {ℓ : ℕ} (t : Fin ℓ → ℕ) :
    ramseyCorePairSum t =
      (ramseyCoreDegSum t).choose 2 - ∑ i : Fin ℓ, (t i - 1).choose 2 := by
  rw [choose_ramseyCoreDegSum_eq, Nat.add_sub_cancel_left]

/-- Complete-graph edge-excess identity at $N = D + r + 1$: for positive integer thresholds
$t_i \ge 1$ with $d_i = t_i - 1$, $D = \sum_i d_i$, and $p = \sum_{i < j} d_i d_j$,
$$\binom{N}{2} - \sum_{i = 1}^\ell \left(d_i N - \binom{t_i}{2}\right)
  = \binom{r + 1}{2} - p.$$ -/
theorem intCast_choose_ramseyCore_excess {ℓ : ℕ} (t : Fin ℓ → ℕ) (ht : ∀ i, 1 ≤ t i) (r : ℕ) :
    ((ramseyCoreDegSum t + r + 1).choose 2 : ℤ) -
      ∑ i : Fin ℓ,
        (((t i - 1 : ℕ) : ℤ) * (ramseyCoreDegSum t + r + 1 : ℕ) - ((t i).choose 2 : ℤ)) =
      ((r + 1).choose 2 : ℤ) - (ramseyCorePairSum t : ℤ) := by
  let d : Fin ℓ → ℕ := fun i ↦ t i - 1
  set D : ℕ := ramseyCoreDegSum t
  set p : ℕ := ramseyCorePairSum t
  have hN_choose : (D + r + 1).choose 2 =
      (∑ i : Fin ℓ, (d i).choose 2) + p + (r + 1).choose 2 + D * (r + 1) := by
    rw [show D + r + 1 = D + (r + 1) by omega, choose_two_add D (r + 1),
      choose_ramseyCoreDegSum_eq]
  have ht_choose : (∑ i : Fin ℓ, (t i).choose 2) = ∑ i : Fin ℓ, (d i + 1).choose 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [show d i + 1 = t i from Nat.sub_add_cancel (ht i)]
  have hsum_sq : (∑ i : Fin ℓ, (d i).choose 2) + (∑ i : Fin ℓ, (t i).choose 2) =
      ∑ i : Fin ℓ, d i * d i := by
    rw [ht_choose, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ choose_two_add_choose_two_succ (d i)
  have hDN : D * (D + r + 1) = (∑ i : Fin ℓ, d i * d i) + 2 * p + D * (r + 1) := by
    rw [show D + r + 1 = D + (r + 1) by omega, mul_add]
    have hsq := sq_sum_eq_sum_sq_add_two_mul d
    change D * D = (∑ i : Fin ℓ, d i * d i) + 2 * p at hsq
    rw [hsq]
  have hsum_cast :
      (∑ i : Fin ℓ, (((d i : ℤ) * (D + r + 1 : ℕ)) - ((t i).choose 2 : ℤ))) =
        ((D * (D + r + 1) : ℕ) : ℤ) - ((∑ i : Fin ℓ, (t i).choose 2 : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    push_cast [D, ramseyCoreDegSum_def, d]
    rfl
  change ((D + r + 1).choose 2 : ℤ) -
      ∑ i : Fin ℓ, (((d i : ℤ) * (D + r + 1 : ℕ)) - ((t i).choose 2 : ℤ)) =
    ((r + 1).choose 2 : ℤ) - (p : ℤ)
  rw [hsum_cast]
  have h_nat : (D + r + 1).choose 2 + ∑ i : Fin ℓ, (t i).choose 2 + p =
      D * (D + r + 1) + (r + 1).choose 2 := by
    rw [hN_choose, hDN]
    omega
  have h_int : (((D + r + 1).choose 2 + ∑ i : Fin ℓ, (t i).choose 2 + p : ℕ) : ℤ) =
      ((D * (D + r + 1) + (r + 1).choose 2 : ℕ) : ℤ) := by
    exact_mod_cast h_nat
  push_cast at h_int ⊢
  linarith

/-- Bickle's closed-form Ramsey core formula (`ℤ`-ceiling version): for positive integer thresholds
$t_i \ge 1$ with $D = \sum_{i = 1}^\ell (t_i - 1)$ and
$p = \sum_{1 \le i < j \le \ell} (t_i - 1)(t_j - 1)$,
$$\mathrm{rc}(t_1, \ldots, t_\ell)
  = D + \left\lceil \frac{1}{2} + \sqrt{2 p + \frac{9}{4}} \right\rceil.$$ -/
theorem intCast_ramseyCore_eq_degSum_add_ceil {ℓ : ℕ} {t : Fin ℓ → ℕ} (ht : ∀ i, 1 ≤ t i) :
    (SimpleGraph.ramseyCore t : ℤ) =
      (ramseyCoreDegSum t : ℤ) +
        ⌈(1 : ℝ) / 2 + Real.sqrt (2 * (ramseyCorePairSum t : ℝ) + 9 / 4)⌉ := by
  rw [SimpleGraph.intCast_ramseyCore_eq_add_ceil ht, ← ramseyCoreDegSum_def,
    ← ramseyCorePairSum_def]

/-- Bickle's closed-form Ramsey core formula (`ℕ`-ceiling version): for positive integer thresholds
$t_i \ge 1$, $\mathrm{rc}(t_1, \ldots, t_\ell) = D + \lceil 1 / 2 + \sqrt{2 p + 9 / 4} \rceil_+$. -/
theorem ramseyCore_eq_degSum_add_natCeil {ℓ : ℕ} {t : Fin ℓ → ℕ} (ht : ∀ i, 1 ≤ t i) :
    SimpleGraph.ramseyCore t =
      ramseyCoreDegSum t +
        ⌈(1 : ℝ) / 2 + Real.sqrt (2 * (ramseyCorePairSum t : ℝ) + 9 / 4)⌉₊ := by
  rw [SimpleGraph.ramseyCore_eq_add_natCeil ht, ← ramseyCoreDegSum_def, ← ramseyCorePairSum_def]

/-- For every natural number $p$, the integer $r = C_1(p + 1)$ satisfies the half-open triangular
interval bounds $\binom{r}{2} \le p < \binom{r + 1}{2}$. -/
theorem choose_hiccupComplCount_one_succ_le_and_lt (p : ℕ) :
    (hiccupComplCount 1 (p + 1)).choose 2 ≤ p ∧
      p < (hiccupComplCount 1 (p + 1) + 1).choose 2 := by
  set r := hiccupComplCount 1 (p + 1)
  have hr : 1 ≤ r := one_le_hiccupComplCount le_rfl (by omega)
  have hlo : hiccupCompl 1 r ≤ p + 1 := (le_hiccupComplCount_iff le_rfl hr).mp le_rfl
  have hhi : p + 1 < hiccupCompl 1 (r + 1) :=
    (hiccupComplCount_lt_iff le_rfl (by omega)).mp (Nat.lt_succ_self r)
  rw [hiccupCompl_one_eq_one_add_choose hr] at hlo
  rw [hiccupCompl_one_eq_one_add_choose (by omega)] at hhi
  omega

/-- Triangular-interval characterization of $C_1(p + 1)$: for $r \ge 1$,
$C_1(p + 1) = r \iff \binom{r}{2} \le p < \binom{r + 1}{2}$. -/
theorem hiccupComplCount_one_succ_eq_iff {p r : ℕ} (hr : 1 ≤ r) :
    hiccupComplCount 1 (p + 1) = r ↔ r.choose 2 ≤ p ∧ p < (r + 1).choose 2 := by
  constructor
  · rintro rfl
    exact choose_hiccupComplCount_one_succ_le_and_lt p
  · rintro ⟨hlo, hhi⟩
    apply le_antisymm
    · rw [← Nat.lt_add_one_iff, hiccupComplCount_lt_iff le_rfl (by omega),
        hiccupCompl_one_eq_one_add_choose (by omega)]
      omega
    · rw [le_hiccupComplCount_iff le_rfl hr, hiccupCompl_one_eq_one_add_choose hr]
      omega

/-- Multicolor Ramsey core formula via the complement counting function $C_1$: for positive integer
thresholds $t_i \ge 1$, $\mathrm{rc}(t_1, \ldots, t_\ell) = D + 1 + C_1(p + 1)$. -/
theorem ramseyCore_eq_add_hiccupComplCount_one {ℓ : ℕ} {t : Fin ℓ → ℕ} (ht : ∀ i, 1 ≤ t i) :
    SimpleGraph.ramseyCore t =
      ramseyCoreDegSum t + 1 + hiccupComplCount 1 (ramseyCorePairSum t + 1) := by
  set p := ramseyCorePairSum t
  set r := hiccupComplCount 1 (p + 1)
  have hr : 1 ≤ r := one_le_hiccupComplCount le_rfl (by omega)
  obtain ⟨hlo, hhi⟩ := choose_hiccupComplCount_one_succ_le_and_lt p
  rw [SimpleGraph.ramseyCore_eq_add_of_choose_le_lt ht hr hlo hhi, ← ramseyCoreDegSum_def]
  omega

/-- Multicolor Ramsey core formula via the standard $(0, 3, 1, 2)$-hiccup sequence $a_1$: for
positive integer thresholds $t_i \ge 1$,
$\mathrm{rc}(t_1, \ldots, t_\ell) = a_1(p + 1) + D - p - 1$ in $\mathbb{Z}$. -/
theorem intCast_ramseyCore_eq_stdHiccupSeq_one {ℓ : ℕ} {t : Fin ℓ → ℕ} (ht : ∀ i, 1 ≤ t i) :
    (SimpleGraph.ramseyCore t : ℤ) =
      (stdHiccupSeq 1 (ramseyCorePairSum t + 1) : ℤ) +
        ramseyCoreDegSum t - ramseyCorePairSum t - 1 := by
  rw [ramseyCore_eq_add_hiccupComplCount_one ht,
    stdHiccupSeq_eq_add_hiccupComplCount le_rfl (by omega)]
  push_cast
  ring

/-- Two-color Ramsey core formula via $a_1$ over $\mathbb{Z}$: for $s, t \ge 1$,
$\mathrm{rc}(s, t) = a_1((s - 1)(t - 1) + 1) - (s - 2)(t - 2)$. -/
theorem intCast_ramseyCore_pair_eq_stdHiccupSeq_one {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (SimpleGraph.ramseyCore ![s, t] : ℤ) =
      (stdHiccupSeq 1 ((s - 1) * (t - 1) + 1) : ℤ) - ((s : ℤ) - 2) * ((t : ℤ) - 2) := by
  have hpos : ∀ i : Fin 2, 1 ≤ (![s, t] : Fin 2 → ℕ) i := by
    intro i; fin_cases i <;> simp [hs, ht]
  rw [intCast_ramseyCore_eq_stdHiccupSeq_one hpos, ramseyCoreDegSum_pair, ramseyCorePairSum_pair]
  have hs_sub : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
  have ht_sub : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
  push_cast
  rw [hs_sub, ht_sub]
  ring

/-- Natural-number two-color Ramsey core formula for $s, t \ge 2$:
$\mathrm{rc}(s, t) = a_1((s - 1)(t - 1) + 1) - (s - 2)(t - 2)$. -/
theorem ramseyCore_pair_eq_stdHiccupSeq_one_sub {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    SimpleGraph.ramseyCore ![s, t] =
      stdHiccupSeq 1 ((s - 1) * (t - 1) + 1) - (s - 2) * (t - 2) := by
  have hint := intCast_ramseyCore_pair_eq_stdHiccupSeq_one (by omega : 1 ≤ s) (by omega : 1 ≤ t)
  have hle_prod : (s - 2) * (t - 2) ≤ (s - 1) * (t - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hle_seq := le_stdHiccupSeq (q := 1) (n := (s - 1) * (t - 1) + 1) (by omega)
  have hs2 : ((s : ℤ) - 2) = ((s - 2 : ℕ) : ℤ) := by omega
  have ht2 : ((t : ℤ) - 2) = ((t - 2 : ℕ) : ℤ) := by omega
  rw [hs2, ht2] at hint
  omega

/-- Specialization of the two-color Ramsey core formula to $s = 3$: for $t \ge 1$,
$\mathrm{rc}(3, t) = a_1(2 t - 1) + 2 - t$. -/
theorem ramseyCore_three_eq_stdHiccupSeq_one {t : ℕ} (ht : 1 ≤ t) :
    SimpleGraph.ramseyCore ![3, t] = stdHiccupSeq 1 (2 * t - 1) + 2 - t := by
  have hint := intCast_ramseyCore_pair_eq_stdHiccupSeq_one (s := 3) (by decide) ht
  have harg : (3 - 1) * (t - 1) + 1 = 2 * t - 1 := by omega
  rw [harg] at hint
  have hle : 2 * t + 1 ≤ stdHiccupSeq 1 (2 * t - 1) := by
    have h := le_stdHiccupSeq (q := 1) (n := 2 * t - 1) (by omega)
    omega
  omega

/-! ### Subsection 7.2: Forests -/

/-- For every positive integer $t \ge 1$, $r = C_1(t)$ satisfies
$\binom{r}{2} < t \le \binom{r + 1}{2}$. -/
theorem choose_hiccupComplCount_one_lt_and_le {t : ℕ} (ht : 1 ≤ t) :
    (hiccupComplCount 1 t).choose 2 < t ∧ t ≤ (hiccupComplCount 1 t + 1).choose 2 := by
  have h := choose_hiccupComplCount_one_succ_le_and_lt (t - 1)
  rw [Nat.sub_add_cancel ht] at h
  exact ⟨by omega, by omega⟩

/-- Characterization of $C_1(t)$ via the half-open triangular interval
$(\binom{r}{2}, \binom{r + 1}{2}]$: for $t \ge 1$ and $r \ge 1$,
$C_1(t) = r \iff \binom{r}{2} < t \le \binom{r + 1}{2}$. -/
theorem hiccupComplCount_one_eq_iff_choose_lt_and_le {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) :
    hiccupComplCount 1 t = r ↔ r.choose 2 < t ∧ t ≤ (r + 1).choose 2 := by
  have h := hiccupComplCount_one_succ_eq_iff (p := t - 1) hr
  rw [Nat.sub_add_cancel ht] at h
  exact h.trans ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩⟩

/-- For every integer $t \ge 1$, there exists a unique integer $r \ge 1$ such that
$\binom{r}{2} < t \le \binom{r + 1}{2}$ (namely $r = C_1(t)$). -/
theorem existsUnique_choose_two_lt_and_le {t : ℕ} (ht : 1 ≤ t) :
    ∃! r : ℕ, 1 ≤ r ∧ r.choose 2 < t ∧ t ≤ (r + 1).choose 2 := by
  refine ⟨hiccupComplCount 1 t,
    ⟨one_le_hiccupComplCount le_rfl ht, choose_hiccupComplCount_one_lt_and_le ht⟩, ?_⟩
  rintro r ⟨hr, hlo, hhi⟩
  exact ((hiccupComplCount_one_eq_iff_choose_lt_and_le ht hr).mpr ⟨hlo, hhi⟩).symm

/-- Forest-versus-core Ramsey identity with explicit triangular-interval parameter: for $t \ge 1$
and $r \ge 1$ satisfying $\binom{r}{2} < t \le \binom{r + 1}{2}$,
$\mathrm{rc}(2, t) = t + r + 1 = a_1(t)$. -/
theorem ramseyCore_two_eq_add_and_stdHiccupSeq_one {t r : ℕ}
    (ht : 1 ≤ t) (hr : 1 ≤ r) (hlo : r.choose 2 < t) (hhi : t ≤ (r + 1).choose 2) :
    SimpleGraph.ramseyCore ![2, t] = t + r + 1 ∧ t + r + 1 = stdHiccupSeq 1 t := by
  refine ⟨SimpleGraph.ramseyCore_pair_two_left ht hr hlo hhi, ?_⟩
  have hr_eq : hiccupComplCount 1 t = r :=
    (hiccupComplCount_one_eq_iff_choose_lt_and_le ht hr).mpr ⟨hlo, hhi⟩
  rw [stdHiccupSeq_eq_add_hiccupComplCount le_rfl ht, hr_eq]
  omega

/-- Forest-versus-core Ramsey identity: for every integer $t \ge 1$, the Ramsey core number
$\mathrm{rc}(2, t)$ equals the standard $(0, 3, 1, 2)$-hiccup sequence value $a_1(t)$. -/
theorem ramseyCore_two_eq_stdHiccupSeq_one {t : ℕ} (ht : 1 ≤ t) :
    SimpleGraph.ramseyCore ![2, t] = stdHiccupSeq 1 t := by
  obtain ⟨hlo, hhi⟩ := choose_hiccupComplCount_one_lt_and_le ht
  obtain ⟨h1, h2⟩ :=
    ramseyCore_two_eq_add_and_stdHiccupSeq_one ht (one_le_hiccupComplCount le_rfl ht) hlo hhi
  exact h1.trans h2

private lemma stdHiccupSeq_one_eval_of_choose_lt_le {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hlo : r.choose 2 < n) (hhi : n ≤ (r + 1).choose 2) :
    stdHiccupSeq 1 n = n + 1 + r := by
  rw [stdHiccupSeq_eq_add_hiccupComplCount le_rfl hn,
    (hiccupComplCount_one_eq_iff_choose_lt_and_le hn hr).mpr ⟨hlo, hhi⟩]

/-- Verification of the first eight values $4, 6, 8, 10, 11, 13, 14, 15$ of $\mathrm{rc}(3, t)$ for
$1 \le t \le 8$. -/
theorem map_ramseyCore_three_eight :
    [1, 2, 3, 4, 5, 6, 7, 8].map (fun t ↦ SimpleGraph.ramseyCore ![3, t]) =
      [4, 6, 8, 10, 11, 13, 14, 15] := by
  have heval : ∀ t : ℕ, 1 ≤ t → ∀ r : ℕ, 1 ≤ r →
      r.choose 2 < 2 * t - 1 → 2 * t - 1 ≤ (r + 1).choose 2 →
      SimpleGraph.ramseyCore ![3, t] = (2 * t - 1) + 1 + r + 2 - t := by
    intro t ht r hr hlo hhi
    rw [ramseyCore_three_eq_stdHiccupSeq_one ht,
      stdHiccupSeq_one_eval_of_choose_lt_le (by omega) hr hlo hhi]
  simp only [List.map_cons, List.map_nil]
  rw [heval 1 (by decide) 1 (by decide) (by decide) (by decide),
    heval 2 (by decide) 2 (by decide) (by decide) (by decide),
    heval 3 (by decide) 3 (by decide) (by decide) (by decide),
    heval 4 (by decide) 4 (by decide) (by decide) (by decide),
    heval 5 (by decide) 4 (by decide) (by decide) (by decide),
    heval 6 (by decide) 5 (by decide) (by decide) (by decide),
    heval 7 (by decide) 5 (by decide) (by decide) (by decide),
    heval 8 (by decide) 5 (by decide) (by decide) (by decide)]

/-! ### Subsection 7.3: A Fixed Sum -/

/-- The set of Ramsey core values $\mathrm{rc}(t_1, \ldots, t_q)$ as $(t_1, \ldots, t_q)$ ranges
over integer tuples satisfying $t_i \ge 2$ for all $i$ and $\sum_{i = 1}^q (t_i - 1) = D$. -/
noncomputable def fixedSumRamseyCoreSet (q D : ℕ) : Set ℕ :=
  SimpleGraph.ramseyCore '' {t : Fin q → ℕ | (∀ i, 2 ≤ t i) ∧ ∑ i, (t i - 1) = D}

/-- Definitional expansion of `HiccupSequence.fixedSumRamseyCoreSet`. -/
theorem fixedSumRamseyCoreSet_def (q D : ℕ) :
    fixedSumRamseyCoreSet q D =
      SimpleGraph.ramseyCore '' {t : Fin q → ℕ | (∀ i, 2 ≤ t i) ∧ ∑ i, (t i - 1) = D} := rfl

@[simp, grind =]
theorem mem_fixedSumRamseyCoreSet_iff {q D N : ℕ} :
    N ∈ fixedSumRamseyCoreSet q D ↔
      ∃ t : Fin q → ℕ, ((∀ i, 2 ≤ t i) ∧ ∑ i, (t i - 1) = D) ∧ SimpleGraph.ramseyCore t = N :=
  Iff.rfl

/-- The maximum Ramsey core number $\mathcal{R}_q(D)$ over all threshold tuples
$t_1, \ldots, t_q \ge 2$ with fixed shifted degree sum $\sum_{i = 1}^q (t_i - 1) = D$. -/
noncomputable def maxRamseyCoreFixedSum (q D : ℕ) : ℕ :=
  sSup (fixedSumRamseyCoreSet q D)

/-- Definitional expansion of `HiccupSequence.maxRamseyCoreFixedSum`. -/
theorem maxRamseyCoreFixedSum_def (q D : ℕ) :
    maxRamseyCoreFixedSum q D = sSup (fixedSumRamseyCoreSet q D) := rfl

/-! #### Private discrete-convexity helpers for balanced tuples -/

private lemma two_mul_sum_choose_sub_hiccupCompl {q D : ℕ} (hq : 1 ≤ q) (hD : q ≤ D)
    {d : Fin q → ℕ} (hd_sum : ∑ i : Fin q, d i = D) :
    2 * (∑ i : Fin q, ((d i).choose 2 : ℤ)) -
        2 * ((hiccupCompl q (D - q + 1) : ℤ) - 1) =
      ∑ i : Fin q, ((d i : ℤ) - (((D - q) / q : ℕ) + 1)) *
        (((d i : ℤ) - (((D - q) / q : ℕ) + 1)) - 1) := by
  set m : ℕ := (D - q) / q
  set r : ℕ := (D - q) % q
  have hr : r < q := Nat.mod_lt _ hq
  have hdiv : (D - q + 1) - 1 = q * m + r := by
    rw [Nat.add_sub_cancel]
    exact (Nat.div_add_mod (D - q) q).symm
  have hqm : q * (m + 1) = q * m + q := by ring
  have hD_eq : D = q * (m + 1) + r := by omega
  have hc : hiccupCompl q (D - q + 1) = 1 + q * (m + 1).choose 2 + r * (m + 1) := by
    rw [hiccupCompl_eq_closed hq (by omega) hdiv hr, mul_succ_div_two_eq_choose_succ]
  let u : Fin q → ℤ := fun i ↦ (d i : ℤ) - ((m : ℤ) + 1)
  have hterm : ∀ i : Fin q,
      2 * ((d i).choose 2 : ℤ) =
        ((m : ℤ) + 1) * (m : ℤ) + (2 * ((m : ℤ) + 1)) * u i + u i * (u i - 1) := by
    intro i
    rw [two_mul_intCast_choose_two]
    dsimp only [u]
    ring
  have hsum_lhs : 2 * (∑ i : Fin q, ((d i).choose 2 : ℤ)) =
      (q : ℤ) * (((m : ℤ) + 1) * (m : ℤ)) +
        2 * ((m : ℤ) + 1) * (∑ i : Fin q, u i) + ∑ i : Fin q, u i * (u i - 1) := by
    calc
      2 * (∑ i : Fin q, ((d i).choose 2 : ℤ))
        = ∑ i : Fin q, 2 * ((d i).choose 2 : ℤ) := Finset.mul_sum _ _ _
      _ = ∑ i : Fin q,
            (((m : ℤ) + 1) * (m : ℤ) + (2 * ((m : ℤ) + 1)) * u i + u i * (u i - 1)) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = (∑ _ : Fin q, ((m : ℤ) + 1) * (m : ℤ)) +
            (∑ i : Fin q, (2 * ((m : ℤ) + 1)) * u i) + ∑ i : Fin q, u i * (u i - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (q : ℤ) * (((m : ℤ) + 1) * (m : ℤ)) +
            2 * ((m : ℤ) + 1) * (∑ i : Fin q, u i) + ∑ i : Fin q, u i * (u i - 1) := by
          rw [← Finset.mul_sum Finset.univ u (2 * ((m : ℤ) + 1))]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_u : (∑ i : Fin q, u i) = (r : ℤ) := by
    dsimp only [u]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd_int : (∑ i : Fin q, (d i : ℤ)) = (D : ℤ) := by exact_mod_cast hd_sum
    rw [hd_int, hD_eq]
    push_cast
    ring
  have hc_int : 2 * ((hiccupCompl q (D - q + 1) : ℤ) - 1) =
      (q : ℤ) * (((m : ℤ) + 1) * (m : ℤ)) + 2 * ((m : ℤ) + 1) * (r : ℤ) := by
    calc
      2 * ((hiccupCompl q (D - q + 1) : ℤ) - 1)
        = (q : ℤ) * (2 * ((m + 1).choose 2 : ℤ)) + 2 * (r : ℤ) * ((m : ℤ) + 1) := by
          rw [hc]; push_cast; ring
      _ = (q : ℤ) * (((m : ℤ) + 1) * (m : ℤ)) + 2 * ((m : ℤ) + 1) * (r : ℤ) := by
          rw [two_mul_intCast_choose_two]; push_cast; ring
  change 2 * (∑ i : Fin q, ((d i).choose 2 : ℤ)) - 2 * ((hiccupCompl q (D - q + 1) : ℤ) - 1) =
    ∑ i : Fin q, u i * (u i - 1)
  rw [hsum_lhs, hsum_u, hc_int]
  ring

private lemma hiccupCompl_le_sum_choose_add_one {q D : ℕ} (hq : 1 ≤ q) (hD : q ≤ D)
    {d : Fin q → ℕ} (hd_sum : ∑ i : Fin q, d i = D) :
    hiccupCompl q (D - q + 1) ≤ (∑ i : Fin q, (d i).choose 2) + 1 := by
  have hid := two_mul_sum_choose_sub_hiccupCompl hq hD hd_sum
  rw [← Nat.cast_sum] at hid
  have hnonneg : (0 : ℤ) ≤ ∑ i : Fin q,
      ((d i : ℤ) - (((D - q) / q : ℕ) + 1)) *
        (((d i : ℤ) - (((D - q) / q : ℕ) + 1)) - 1) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    set z : ℤ := (d i : ℤ) - (((D - q) / q : ℕ) + 1)
    rcases le_or_gt z 0 with hz | hz <;> nlinarith
  omega

private lemma sum_choose_add_one_eq_hiccupCompl_of_balanced {q D : ℕ} (hq : 1 ≤ q) (hD : q ≤ D)
    {d : Fin q → ℕ} (hd_sum : ∑ i : Fin q, d i = D) (hbal : ∀ i j : Fin q, d i ≤ d j + 1) :
    (∑ i : Fin q, (d i).choose 2) + 1 = hiccupCompl q (D - q + 1) := by
  classical
  set m : ℕ := (D - q) / q
  set r : ℕ := (D - q) % q
  have hr : r < q := Nat.mod_lt _ hq
  have hdiv : D - q = q * m + r := (Nat.div_add_mod (D - q) q).symm
  have hqm_base : q * (m + 1) = q * m + q := by ring
  have hD_eq : D = q * (m + 1) + r := by omega
  have hbounds : ∀ i : Fin q, m + 1 ≤ d i ∧ d i ≤ m + 2 := by
    intro i₀
    constructor
    · by_contra hlt
      have hi₀_le : d i₀ ≤ m := by omega
      have hall_le : ∀ j : Fin q, d j ≤ m + 1 := fun j ↦ (hbal j i₀).trans (by omega)
      have herase : D = d i₀ + ∑ j ∈ Finset.univ.erase i₀, d j := by
        rw [← hd_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hsum_erase : (∑ j ∈ Finset.univ.erase i₀, d j) ≤ (q - 1) * (m + 1) := by
        calc
          (∑ j ∈ Finset.univ.erase i₀, d j)
            ≤ #(Finset.univ.erase i₀) • (m + 1) :=
              Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ hall_le j
          _ = (q - 1) * (m + 1) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
                Fintype.card_fin, smul_eq_mul]
      have hqm : (q - 1) * (m + 1) + (m + 1) = q * (m + 1) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hq]
      omega
    · by_contra hgt
      have hi₀_ge : m + 3 ≤ d i₀ := by omega
      have hall_ge : ∀ j : Fin q, m + 2 ≤ d j := fun j ↦ by
        have := hbal i₀ j; omega
      have herase : D = d i₀ + ∑ j ∈ Finset.univ.erase i₀, d j := by
        rw [← hd_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hsum_erase : (q - 1) * (m + 2) ≤ ∑ j ∈ Finset.univ.erase i₀, d j := by
        calc
          (q - 1) * (m + 2)
            = #(Finset.univ.erase i₀) • (m + 2) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
                Fintype.card_fin, smul_eq_mul]
          _ ≤ ∑ j ∈ Finset.univ.erase i₀, d j :=
              Finset.card_nsmul_le_sum _ _ _ fun j _ ↦ hall_ge j
      have hqm : (q - 1) * (m + 2) + (m + 2) = q * (m + 1) + q := by
        calc
          (q - 1) * (m + 2) + (m + 2) = q * (m + 2) := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hq]
          _ = q * (m + 1) + q := by ring
      omega
  have hid := two_mul_sum_choose_sub_hiccupCompl hq hD hd_sum
  have hzero : (∑ i : Fin q,
      ((d i : ℤ) - (m + 1)) * (((d i : ℤ) - (m + 1)) - 1)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨h1, h2⟩ := hbounds i
    have hcases : (d i : ℤ) - (m + 1) = 0 ∨ (d i : ℤ) - (m + 1) = 1 := by omega
    rcases hcases with h0 | h1'
    · rw [h0]; simp
    · rw [h1']; simp
  change 2 * (∑ i : Fin q, ((d i).choose 2 : ℤ)) - 2 * ((hiccupCompl q (D - q + 1) : ℤ) - 1) =
    ∑ i : Fin q, ((d i : ℤ) - (m + 1)) * (((d i : ℤ) - (m + 1)) - 1) at hid
  rw [hzero, ← Nat.cast_sum] at hid
  omega

private lemma exists_balanced_tuple_fixedSum {q D : ℕ} (hq : 1 ≤ q) (hD : q ≤ D) :
    ∃ t : Fin q → ℕ,
      (∀ i, 2 ≤ t i) ∧ (∑ i, (t i - 1) = D) ∧ ∀ i j, t i ≤ t j + 1 := by
  obtain ⟨m, r, hr, hdiv⟩ : ∃ m r : ℕ, r < q ∧ q * m + r = D - q :=
    ⟨(D - q) / q, (D - q) % q, Nat.mod_lt _ hq, Nat.div_add_mod (D - q) q⟩
  let t : Fin q → ℕ := fun i ↦ if i.1 < r then m + 3 else m + 2
  refine ⟨t, fun i ↦ ?_, ?_, fun i j ↦ ?_⟩
  · dsimp only [t]; split_ifs <;> omega
  · have hsub : ∀ i : Fin q, t i - 1 = (m + 1) + if i.1 < r then 1 else 0 := by
      intro i; dsimp only [t]; split_ifs <;> omega
    simp only [hsub, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_boole, Nat.cast_id]
    have hcard : #(Finset.univ.filter fun i : Fin q ↦ i.1 < r) = r := by
      conv_rhs => rw [← Fintype.card_fin r, ← Finset.card_univ]
      symm
      refine Finset.card_bij (fun (k : Fin r) _ ↦ (⟨k.1, k.2.trans hr⟩ : Fin q)) ?_ ?_ ?_
      · intro k _; simp [k.2]
      · intro k₁ _ k₂ _ heq; exact Fin.ext (congrArg (fun x : Fin q ↦ x.1) heq)
      · intro i hi
        exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
    rw [hcard]
    have hqm : q * (m + 1) = q * m + q := by ring
    omega
  · dsimp only [t]; split_ifs <;> omega

/-! #### Public fixed-sum Ramsey core theorems -/

/-- Upper bound $c_q(D - q + 1) \le \binom{D}{2} + 1$ for $q \ge 1$ and $D \ge q$, ensuring that
$\binom{D}{2} + 2 - c_q(D - q + 1) \ge 1$ without natural-number subtraction underflow. -/
theorem hiccupCompl_le_choose_add_one {q D : ℕ} (hq : 1 ≤ q) (hD : q ≤ D) :
    hiccupCompl q (D - q + 1) ≤ D.choose 2 + 1 := by
  obtain ⟨t, _, hsum, hbal⟩ := exists_balanced_tuple_fixedSum hq hD
  have hbal_d : ∀ i j : Fin q, t i - 1 ≤ (t j - 1) + 1 := fun i j ↦ by
    have := hbal i j; omega
  have hc := sum_choose_add_one_eq_hiccupCompl_of_balanced hq hD hsum hbal_d
  have hch := choose_ramseyCoreDegSum_eq t
  rw [ramseyCoreDegSum_def, hsum] at hch
  omega

/-- Cast compatibility confirming that the natural-number argument
$\binom{D}{2} + 2 - c_q(D - q + 1)$ coincides in $\mathbb{Z}$ with
$\binom{D}{2} - c_q(D - q + 1) + 2$ whenever $q \ge 1$ and $D \ge q$. -/
theorem intCast_choose_add_two_sub_hiccupCompl {q D : ℕ} (hq : 1 ≤ q) (hD : q ≤ D) :
    ((D.choose 2 + 2 - hiccupCompl q (D - q + 1) : ℕ) : ℤ) =
      (D.choose 2 : ℤ) - hiccupCompl q (D - q + 1) + 2 := by
  have hle := hiccupCompl_le_choose_add_one hq hD
  omega

private lemma isGreatest_fixedSumRamseyCoreSet_val {q D : ℕ} (hq : 1 ≤ q) (hD : q ≤ D) :
    IsGreatest (fixedSumRamseyCoreSet q D)
      (D + 1 + hiccupComplCount 1 (D.choose 2 + 2 - hiccupCompl q (D - q + 1))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht, hsum, hbal⟩ := exists_balanced_tuple_fixedSum hq hD
    refine ⟨t, ⟨ht, hsum⟩, ?_⟩
    have ht1 : ∀ i, 1 ≤ t i := fun i ↦ by have := ht i; omega
    have hbal_d : ∀ i j : Fin q, t i - 1 ≤ (t j - 1) + 1 := fun i j ↦ by
      have := hbal i j; have := ht j; omega
    have hc := sum_choose_add_one_eq_hiccupCompl_of_balanced hq hD hsum hbal_d
    have hch := choose_ramseyCoreDegSum_eq t
    rw [ramseyCoreDegSum_def, hsum] at hch
    have hp : ramseyCorePairSum t + 1 = D.choose 2 + 2 - hiccupCompl q (D - q + 1) := by omega
    rw [ramseyCore_eq_add_hiccupComplCount_one ht1, ramseyCoreDegSum_def, hsum, hp]
  · rintro _ ⟨t, ⟨ht, hsum⟩, rfl⟩
    have ht1 : ∀ i, 1 ≤ t i := fun i ↦ by have := ht i; omega
    have hc_le := hiccupCompl_le_sum_choose_add_one hq hD hsum
    have hch := choose_ramseyCoreDegSum_eq t
    rw [ramseyCoreDegSum_def, hsum] at hch
    have hp_le : ramseyCorePairSum t + 1 ≤ D.choose 2 + 2 - hiccupCompl q (D - q + 1) := by omega
    rw [ramseyCore_eq_add_hiccupComplCount_one ht1, ramseyCoreDegSum_def, hsum]
    exact Nat.add_le_add_left (monotone_hiccupComplCount 1 hp_le) (D + 1)

/-- For integers $q \ge 1$ and $D \ge q$, the supremum $\mathcal{R}_q(D)$ is the greatest element
of `fixedSumRamseyCoreSet q D`. -/
theorem isGreatest_fixedSumRamseyCoreSet {q D : ℕ} (hq : 1 ≤ q) (hD : q ≤ D) :
    IsGreatest (fixedSumRamseyCoreSet q D) (maxRamseyCoreFixedSum q D) := by
  have hg := isGreatest_fixedSumRamseyCoreSet_val hq hD
  rw [maxRamseyCoreFixedSum_def, hg.csSup_eq]
  exact hg

/-- Closed formula for the maximum fixed-sum Ramsey core number $\mathcal{R}_q(D)$: for integers
$q \ge 1$ and $D \ge q$,
$$\mathcal{R}_q(D) = D + 1 + C_1\!\left(\binom{D}{2} + 2 - c_q(D - q + 1)\right).$$ -/
theorem maxRamseyCoreFixedSum_eq {q D : ℕ} (hq : 1 ≤ q) (hD : q ≤ D) :
    maxRamseyCoreFixedSum q D =
      D + 1 + hiccupComplCount 1 (D.choose 2 + 2 - hiccupCompl q (D - q + 1)) :=
  (isGreatest_fixedSumRamseyCoreSet_val hq hD).csSup_eq

/-- For integers $q \ge 1$ and $D \ge q$, every balanced threshold tuple
$t : \mathrm{Fin}\,q \to \mathbb{N}$ satisfying $t_i \ge 2$ for all $i$,
$\sum_{i = 1}^q (t_i - 1) = D$, and $|t_i - t_j| \le 1$ attains the maximum fixed-sum Ramsey core
number $\mathcal{R}_q(D)$. -/
theorem ramseyCore_eq_maxRamseyCoreFixedSum_of_balanced {q D : ℕ} (hq : 1 ≤ q) (hD : q ≤ D)
    {t : Fin q → ℕ} (ht : ∀ i, 2 ≤ t i) (hsum : ∑ i, (t i - 1) = D)
    (hbal : ∀ i j, t i ≤ t j + 1) :
    SimpleGraph.ramseyCore t = maxRamseyCoreFixedSum q D := by
  have ht1 : ∀ i, 1 ≤ t i := fun i ↦ by have := ht i; omega
  have hbal_d : ∀ i j : Fin q, t i - 1 ≤ (t j - 1) + 1 := fun i j ↦ by
    have := hbal i j; have := ht j; omega
  have hc := sum_choose_add_one_eq_hiccupCompl_of_balanced hq hD hsum hbal_d
  have hch := choose_ramseyCoreDegSum_eq t
  rw [ramseyCoreDegSum_def, hsum] at hch
  have hp : ramseyCorePairSum t + 1 = D.choose 2 + 2 - hiccupCompl q (D - q + 1) := by omega
  rw [maxRamseyCoreFixedSum_eq hq hD, ramseyCore_eq_add_hiccupComplCount_one ht1,
    ramseyCoreDegSum_def, hsum, hp]

/-! #### Concrete example: `q = 3`, `D = 8`, and `rc(4, 4, 3) = 16` -/

/-- Evaluation $c_3(6) = 8$ used in the fixed-sum Ramsey core example at $q = 3, D = 8$. -/
theorem hiccupCompl_three_six : hiccupCompl 3 6 = 8 := by
  rw [hiccupCompl_eq_closed (q := 3) (j := 6) (m := 1) (r := 2)
    (by decide) (by decide) (by decide) (by decide)]

/-- Evaluation $C_1(22) = 7$ used in the fixed-sum Ramsey core example at $q = 3, D = 8$. -/
theorem hiccupComplCount_one_twentyTwo : hiccupComplCount 1 22 = 7 :=
  (hiccupComplCount_one_eq_iff_choose_lt_and_le (by decide) (by decide)).mpr (by decide)

/-- Concrete fixed-sum Ramsey core evaluation $\mathcal{R}_3(8) = 16$. -/
theorem maxRamseyCoreFixedSum_three_eight : maxRamseyCoreFixedSum 3 8 = 16 := by
  rw [maxRamseyCoreFixedSum_eq (by decide) (by decide)]
  change 8 + 1 + hiccupComplCount 1 (Nat.choose 8 2 + 2 - hiccupCompl 3 6) = 16
  rw [hiccupCompl_three_six]
  change 8 + 1 + hiccupComplCount 1 22 = 16
  rw [hiccupComplCount_one_twentyTwo]

/-- Concrete three-color Ramsey core evaluation $\mathrm{rc}(4, 4, 3) = 16 = \mathcal{R}_3(8)$. -/
theorem ramseyCore_four_four_three : SimpleGraph.ramseyCore ![4, 4, 3] = 16 := by
  have ht : ∀ i : Fin 3, 2 ≤ (![4, 4, 3] : Fin 3 → ℕ) i := by
    intro i; fin_cases i <;> decide
  have hsum : (∑ i : Fin 3, ((![4, 4, 3] : Fin 3 → ℕ) i - 1)) = 8 := by
    rw [← ramseyCoreDegSum_def, ramseyCoreDegSum_triple]
  have hbal : ∀ i j : Fin 3, (![4, 4, 3] : Fin 3 → ℕ) i ≤ (![4, 4, 3] : Fin 3 → ℕ) j + 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  rw [ramseyCore_eq_maxRamseyCoreFixedSum_of_balanced (by decide) (by decide) ht hsum hbal,
    maxRamseyCoreFixedSum_three_eight]

end HiccupSequence
