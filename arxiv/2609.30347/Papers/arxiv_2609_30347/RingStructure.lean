module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Treisman, "Loop content of bond
   percolation on hyperbolic triangulations: an exact identity and a $1/\lambda$ expansion",
   arXiv:2609.30347 (v1), https://arxiv.org/abs/2609.30347v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ring Structure and Growth Rate of $\{3, q\}$ Hyperbolic Triangulations

Formalizes the combinatorial ring recursion, growth rate $\lambda(q)$, boundary-edge fraction,
and vertex-type substitution system for regular hyperbolic triangle tilings $\{3, q\}$ ($q \ge 7$)
from Section 3 of `arXiv:2609.30347v1`.

## Main declarations

* `ringCount`, `diskVertexCount`, `growthRate`, `conjGrowthRate`: ring vertex counts $r_n$,
  total disk vertex count $V_N = 1 + \sum_{n=1}^N r_n$, and characteristic roots
  $\lambda(q), \lambda(q)^{-1}$ of $x^2 - (q - 4) x + 1 = 0$.
* `ringCount_cast_eq`, `tendsto_ringCount_ratio`, `tendsto_boundary_fraction`: Binet closed form
  for $r_n$, asymptotic ratio $r_{n+1} / r_n \to \lambda(q)$, and boundary-edge fraction limit
  $r_N / V_N \to 1 - 1/\lambda(q)$.
* `RingVertexType`, `ringSubst`, `ringWordSubst`, `singleSectorWord`, `ringWord`: the two-letter
  substitution $\sigma(e) = V e^{q-5}$, $\sigma(V) = V e^{q-6}$ generating each ring word from
  $e^q$.
* `ringWord_eq_iterate`, `ringWord_qfold_symmetry`, `ringWord_count_vType`, `ringWord_length`,
  `tendsto_vType_fraction`: $q$-fold rotational symmetry, exact $v$-type count $v_n = r_{n-1}$,
  total ring length $|w_n| = r_n$, and asymptotic $v$-type fraction $v_n / r_n \to 1/\lambda(q)$.
* `growthRate_seven`, `growthRate_eight`, `growthRate_twelve`, `growthRate_twenty`,
  `table_ladder_twelve_refuted`, `table_ladder_twenty_refuted`: closed forms, tight decimal
  enclosures, and Table 1 discrepancy refutations for $\lambda(q)$.
* `growthRate_six`, `ringCount_six`, `diskVertexCount_six`, `tendsto_boundary_fraction_six`:
  degenerate flat lattice $q = 6$ with $\lambda(6) = 1$, linear ring growth $r_n = 6n$,
  quadratic vertex growth $V_N = 1 + 3N(N + 1)$, and vanishing boundary fraction $r_N / V_N \to 0$.

## Source correspondence

* `curvature-percolation-homology.tex`, Section 3, including `\label{tab:ladder}`, and
  `\label{eq:substitution}`.

## Formalization notes

* Table 1 (`\label{tab:ladder}`, `curvature-percolation-homology.tex:81-82`, `arXiv:2609.30347v1`):
  prints $\lambda(12) = 8.873$ and $\lambda(20) = 17.944$, whereas
  $\lambda(12) = 4 + \sqrt{15} \approx 7.873$ and $\lambda(20) = 8 + \sqrt{63} \approx 15.937$
  (values used correctly in Table 3; `17.944` corresponds to $q = 22$). Verified and repaired by
  `table_ladder_twelve_refuted` and `table_ladder_twenty_refuted`; see `README.md`.
-/

public section

namespace Papers.arxiv_2609_30347

open Filter Topology

/-- Number of vertices $r_n$ in ring $n$ of the regular $\{3, q\}$ triangulation, with
$r_0 = 1$, $r_1 = q$, $r_2 = q(q - 4)$, and $r_n = (q - 4) r_{n-1} - r_{n-2}$ for $n \ge 3$. -/
def ringCount (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => q
  | 2 => q * (q - 4)
  | n + 3 => (q - 4) * ringCount q (n + 2) - ringCount q (n + 1)

@[simp]
theorem ringCount_zero (q : ℕ) : ringCount q 0 = 1 := by simp [ringCount]

@[simp]
theorem ringCount_one (q : ℕ) : ringCount q 1 = q := by simp [ringCount]

@[simp]
theorem ringCount_two (q : ℕ) : ringCount q 2 = q * (q - 4) := by simp [ringCount]

theorem ringCount_succ_three (q n : ℕ) :
    ringCount q (n + 3) = (q - 4) * ringCount q (n + 2) - ringCount q (n + 1) := by
  simp [ringCount]

/-- Total number of vertices $V_N = 1 + \sum_{n=1}^N r_n$ in the $\{3, q\}$ disk up to ring $N$. -/
def diskVertexCount (q N : ℕ) : ℕ :=
  1 + ∑ n ∈ Finset.Icc 1 N, ringCount q n

theorem diskVertexCount_def (q N : ℕ) :
    diskVertexCount q N = 1 + ∑ n ∈ Finset.Icc 1 N, ringCount q n := by
  unfold diskVertexCount; rfl

/-- Dominant root $\lambda(q) = \frac{(q - 4) + \sqrt{(q - 4)^2 - 4}}{2}$ of the characteristic
equation $x^2 - (q - 4) x + 1 = 0$ governing the ring growth of $\{3, q\}$. -/
noncomputable def growthRate (q : ℕ) : ℝ :=
  ((q - 4 : ℝ) + Real.sqrt ((q - 4 : ℝ) ^ 2 - 4)) / 2

/-- Subdominant root $\frac{(q - 4) - \sqrt{(q - 4)^2 - 4}}{2} = \lambda(q)^{-1}$ of
$x^2 - (q - 4) x + 1 = 0$. -/
noncomputable def conjGrowthRate (q : ℕ) : ℝ :=
  ((q - 4 : ℝ) - Real.sqrt ((q - 4 : ℝ) ^ 2 - 4)) / 2

private lemma disc_pos {q : ℕ} (hq : 7 ≤ q) : 0 < (q - 4 : ℝ) ^ 2 - 4 := by
  have hq' : (7 : ℝ) ≤ q := by exact_mod_cast hq
  nlinarith

private lemma sqrt_disc_sq {q : ℕ} (hq : 7 ≤ q) :
    (Real.sqrt ((q - 4 : ℝ) ^ 2 - 4)) ^ 2 = (q - 4 : ℝ) ^ 2 - 4 :=
  Real.sq_sqrt (le_of_lt (disc_pos hq))

private lemma sub_six_lt_sqrt_disc {q : ℕ} (hq : 7 ≤ q) :
    (q - 6 : ℝ) < Real.sqrt ((q - 4 : ℝ) ^ 2 - 4) := by
  have hq' : (7 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 0 ≤ (q - 6 : ℝ) := by linarith
  have h2 : (q - 6 : ℝ) ^ 2 < (q - 4 : ℝ) ^ 2 - 4 := by nlinarith
  calc (q - 6 : ℝ) = Real.sqrt ((q - 6 : ℝ) ^ 2) := (Real.sqrt_sq h1).symm
    _ < Real.sqrt ((q - 4 : ℝ) ^ 2 - 4) := Real.sqrt_lt_sqrt (sq_nonneg _) h2

private lemma sqrt_disc_lt_sub_four {q : ℕ} (hq : 7 ≤ q) :
    Real.sqrt ((q - 4 : ℝ) ^ 2 - 4) < (q - 4 : ℝ) := by
  have hq' : (7 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 0 ≤ (q - 4 : ℝ) := by linarith
  have h2 : (q - 4 : ℝ) ^ 2 - 4 < (q - 4 : ℝ) ^ 2 := by linarith
  calc Real.sqrt ((q - 4 : ℝ) ^ 2 - 4) < Real.sqrt ((q - 4 : ℝ) ^ 2) :=
        Real.sqrt_lt_sqrt (le_of_lt (disc_pos hq)) h2
    _ = (q - 4 : ℝ) := Real.sqrt_sq h1

/-- For $q \ge 7$, $\lambda(q) > q - 5$. -/
theorem sub_five_lt_growthRate {q : ℕ} (hq : 7 ≤ q) : (q - 5 : ℝ) < growthRate q := by
  unfold growthRate
  have h := sub_six_lt_sqrt_disc hq
  linarith

/-- For $q \ge 7$, $\lambda(q) < q - 4$. -/
theorem growthRate_lt_sub_four {q : ℕ} (hq : 7 ≤ q) : growthRate q < (q - 4 : ℝ) := by
  unfold growthRate
  have h := sqrt_disc_lt_sub_four hq
  linarith

/-- For $q \ge 7$, $\lambda(q) > 1$. -/
theorem one_lt_growthRate {q : ℕ} (hq : 7 ≤ q) : 1 < growthRate q := by
  have hq' : (7 : ℝ) ≤ q := by exact_mod_cast hq
  have h := sub_five_lt_growthRate hq
  linarith

theorem growthRate_pos {q : ℕ} (hq : 7 ≤ q) : 0 < growthRate q :=
  zero_lt_one.trans (one_lt_growthRate hq)

theorem conjGrowthRate_pos {q : ℕ} (hq : 7 ≤ q) : 0 < conjGrowthRate q := by
  unfold conjGrowthRate
  have h := sqrt_disc_lt_sub_four hq
  linarith

theorem conjGrowthRate_lt_one {q : ℕ} (hq : 7 ≤ q) : conjGrowthRate q < 1 := by
  unfold conjGrowthRate
  have hq' : (7 : ℝ) ≤ q := by exact_mod_cast hq
  have h := sub_six_lt_sqrt_disc hq
  linarith

theorem growthRate_add_conjGrowthRate (q : ℕ) :
    growthRate q + conjGrowthRate q = (q - 4 : ℝ) := by
  unfold growthRate conjGrowthRate
  ring

theorem growthRate_sub_conjGrowthRate (q : ℕ) :
    growthRate q - conjGrowthRate q = Real.sqrt ((q - 4 : ℝ) ^ 2 - 4) := by
  unfold growthRate conjGrowthRate
  ring

theorem growthRate_sub_conjGrowthRate_pos {q : ℕ} (hq : 7 ≤ q) :
    0 < growthRate q - conjGrowthRate q := by
  rw [growthRate_sub_conjGrowthRate q]
  exact Real.sqrt_pos.mpr (disc_pos hq)

theorem growthRate_mul_conjGrowthRate {q : ℕ} (hq : 7 ≤ q) :
    growthRate q * conjGrowthRate q = 1 := by
  unfold growthRate conjGrowthRate
  have hsq := sqrt_disc_sq hq
  linear_combination -hsq / 4

theorem conjGrowthRate_eq_inv {q : ℕ} (hq : 7 ≤ q) :
    conjGrowthRate q = (growthRate q)⁻¹ :=
  eq_inv_of_mul_eq_one_right (growthRate_mul_conjGrowthRate hq)

theorem growthRate_sq {q : ℕ} (hq : 7 ≤ q) :
    (growthRate q) ^ 2 = (q - 4 : ℝ) * growthRate q - 1 := by
  have hmul := growthRate_mul_conjGrowthRate hq
  have hadd := growthRate_add_conjGrowthRate q
  linear_combination growthRate q * hadd - hmul

theorem conjGrowthRate_sq {q : ℕ} (hq : 7 ≤ q) :
    (conjGrowthRate q) ^ 2 = (q - 4 : ℝ) * conjGrowthRate q - 1 := by
  have hmul := growthRate_mul_conjGrowthRate hq
  have hadd := growthRate_add_conjGrowthRate q
  linear_combination conjGrowthRate q * hadd - hmul

theorem ringCount_monotone {q : ℕ} (hq : 7 ≤ q) (n : ℕ) :
    ringCount q (n + 1) ≤ ringCount q (n + 2) := by
  induction n with
  | zero =>
    rw [ringCount_one, ringCount_two]
    have hq3 : 3 ≤ q - 4 := by omega
    nlinarith
  | succ k ih =>
    rw [ringCount_succ_three]
    have hq3 : 3 ≤ q - 4 := by omega
    have hmul : 3 * ringCount q (k + 2) ≤ (q - 4) * ringCount q (k + 2) :=
      Nat.mul_le_mul_right _ hq3
    have hstep : ringCount q (k + 2) ≤ 3 * ringCount q (k + 2) - ringCount q (k + 1) := by omega
    exact hstep.trans (Nat.sub_le_sub_right hmul _)

private lemma ringCount_cast_succ_three {q : ℕ} (hq : 7 ≤ q) (n : ℕ) :
    (ringCount q (n + 3) : ℝ) =
      (q - 4 : ℝ) * (ringCount q (n + 2) : ℝ) - (ringCount q (n + 1) : ℝ) := by
  rw [ringCount_succ_three]
  have hle : ringCount q (n + 1) ≤ (q - 4) * ringCount q (n + 2) :=
    (ringCount_monotone hq n).trans (Nat.le_mul_of_pos_left _ (by omega))
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub (by omega : 4 ≤ q)]
  norm_num

/-- Binet-type closed form for $r_n$ ($n \ge 1$):
$$r_n = \frac{q}{\lambda(q) - \lambda(q)^{-1}} \bigl(\lambda(q)^n - \lambda(q)^{-n}\bigr).$$ -/
theorem ringCount_cast_eq {q : ℕ} (hq : 7 ≤ q) {n : ℕ} (hn : 1 ≤ n) :
    (ringCount q n : ℝ) =
      (q : ℝ) / (growthRate q - conjGrowthRate q) *
        ((growthRate q) ^ n - (conjGrowthRate q) ^ n) := by
  have hdiff : growthRate q - conjGrowthRate q ≠ 0 :=
    ne_of_gt (growthRate_sub_conjGrowthRate_pos hq)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp only [Nat.succ_eq_add_one, zero_add, ringCount_one, pow_one]
      field_simp [hdiff]
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, ringCount_two]
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 4 ≤ q), Nat.cast_ofNat]
      have hadd := growthRate_add_conjGrowthRate q
      have hsq : (growthRate q) ^ 2 - (conjGrowthRate q) ^ 2 =
          (growthRate q - conjGrowthRate q) * (growthRate q + conjGrowthRate q) := by ring
      rw [hsq, hadd]
      field_simp [hdiff]
    · simp only [Nat.succ_eq_add_one] at hn ih ⊢
      have hrec := ringCount_cast_succ_three hq k
      rw [show k + 1 + 1 + 1 = k + 3 by omega, hrec]
      rw [ih k (by omega) (by omega), ih (k + 1) (by omega) (by omega)]
      have hlam := growthRate_sq hq
      have hmu := conjGrowthRate_sq hq
      have hpow1 : (growthRate q) ^ (k + 3) =
          (q - 4 : ℝ) * (growthRate q) ^ (k + 2) - (growthRate q) ^ (k + 1) := by
        calc (growthRate q) ^ (k + 3)
            = (growthRate q) ^ 2 * (growthRate q) ^ (k + 1) := by ring
          _ = ((q - 4 : ℝ) * growthRate q - 1) * (growthRate q) ^ (k + 1) := by rw [hlam]
          _ = (q - 4 : ℝ) * (growthRate q) ^ (k + 2) - (growthRate q) ^ (k + 1) := by ring
      have hpow2 : (conjGrowthRate q) ^ (k + 3) =
          (q - 4 : ℝ) * (conjGrowthRate q) ^ (k + 2) - (conjGrowthRate q) ^ (k + 1) := by
        calc (conjGrowthRate q) ^ (k + 3)
            = (conjGrowthRate q) ^ 2 * (conjGrowthRate q) ^ (k + 1) := by ring
          _ = ((q - 4 : ℝ) * conjGrowthRate q - 1) * (conjGrowthRate q) ^ (k + 1) := by rw [hmu]
          _ = (q - 4 : ℝ) * (conjGrowthRate q) ^ (k + 2) - (conjGrowthRate q) ^ (k + 1) := by ring
      rw [hpow1, hpow2]
      ring

theorem ringCount_pos {q : ℕ} (hq : 7 ≤ q) (n : ℕ) : 0 < ringCount q n := by
  cases n with
  | zero => simp
  | succ k =>
    have hcast : (0 : ℝ) < (ringCount q (k + 1) : ℝ) := by
      rw [ringCount_cast_eq hq (by omega)]
      have hqpos : (0 : ℝ) < q := by positivity
      have hdiff := growthRate_sub_conjGrowthRate_pos hq
      have hlt : conjGrowthRate q < growthRate q := sub_pos.mp hdiff
      have hpow : (conjGrowthRate q) ^ (k + 1) < (growthRate q) ^ (k + 1) :=
        pow_lt_pow_left₀ hlt (le_of_lt (conjGrowthRate_pos hq)) (by omega)
      exact mul_pos (div_pos hqpos hdiff) (sub_pos.mpr hpow)
    exact_mod_cast hcast

/-- Asymptotic per-ring growth rate: $r_{n+1} / r_n \to \lambda(q)$ as $n \to \infty$. -/
theorem tendsto_ringCount_ratio {q : ℕ} (hq : 7 ≤ q) :
    Tendsto (fun n : ℕ ↦ (ringCount q (n + 1) : ℝ) / (ringCount q n : ℝ))
      atTop (𝓝 (growthRate q)) := by
  have hlam0 : growthRate q ≠ 0 := ne_of_gt (growthRate_pos hq)
  have hqne : (q : ℝ) ≠ 0 := by positivity
  have hdiff : growthRate q - conjGrowthRate q ≠ 0 :=
    ne_of_gt (growthRate_sub_conjGrowthRate_pos hq)
  have hratio_lt : conjGrowthRate q / growthRate q < 1 := by
    rw [div_lt_one (growthRate_pos hq)]
    exact sub_pos.mp (growthRate_sub_conjGrowthRate_pos hq)
  have hr_nonneg : 0 ≤ conjGrowthRate q / growthRate q :=
    div_nonneg (le_of_lt (conjGrowthRate_pos hq)) (le_of_lt (growthRate_pos hq))
  have ht : Tendsto (fun n : ℕ ↦ (conjGrowthRate q / growthRate q) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hratio_lt
  have ht1 : Tendsto (fun n : ℕ ↦ (conjGrowthRate q / growthRate q) ^ (n + 1)) atTop (𝓝 0) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have hlim :
      Tendsto (fun n : ℕ ↦
        growthRate q * ((1 - (conjGrowthRate q / growthRate q) ^ (n + 1)) /
          (1 - (conjGrowthRate q / growthRate q) ^ n)))
        atTop (𝓝 (growthRate q * ((1 - 0) / (1 - 0)))) :=
    tendsto_const_nhds.mul
      ((tendsto_const_nhds.sub ht1).div (tendsto_const_nhds.sub ht) (by norm_num))
  rw [show growthRate q * ((1 - 0) / (1 - 0)) = growthRate q by ring] at hlim
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [ringCount_cast_eq hq (by omega : 1 ≤ n + 1), ringCount_cast_eq hq hn]
  have hpow_ne : (growthRate q) ^ n ≠ 0 := pow_ne_zero n hlam0
  have h1 : (growthRate q) ^ (n + 1) - (conjGrowthRate q) ^ (n + 1) =
      (growthRate q) ^ n * (growthRate q * (1 - (conjGrowthRate q / growthRate q) ^ (n + 1))) := by
    rw [div_pow, pow_succ']
    field_simp [hlam0]
  have h2 : (growthRate q) ^ n - (conjGrowthRate q) ^ n =
      (growthRate q) ^ n * (1 - (conjGrowthRate q / growthRate q) ^ n) := by
    rw [div_pow]
    field_simp [hlam0]
  rw [h1, h2]
  field_simp [hqne, hdiff, hpow_ne]

/-- Closed form for total vertex count $V_N = 1 + \sum_{n=1}^N r_n$ ($N \ge 1$):
$$(q - 6) V_N + 6 = r_{N+1} - r_N.$$ -/
theorem diskVertexCount_relation {q : ℕ} (hq : 7 ≤ q) {N : ℕ} (hN : 1 ≤ N) :
    (q - 6) * diskVertexCount q N + 6 = ringCount q (N + 1) - ringCount q N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  induction m with
  | zero =>
    simp only [Nat.succ_eq_add_one, zero_add] at hN ⊢
    have h1 : diskVertexCount q 1 = 1 + q := by
      unfold diskVertexCount
      simp [Finset.Icc_self]
    rw [h1, ringCount_two, ringCount_one]
    have hle : q ≤ q * (q - 4) := by
      have : 3 ≤ q - 4 := by omega
      nlinarith
    zify [hle]
    have hq4z : ((q - 4 : ℕ) : ℤ) = (q : ℤ) - 4 := by omega
    have hq6z : ((q - 6 : ℕ) : ℤ) = (q : ℤ) - 6 := by omega
    nlinarith
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 2 ∉ Finset.Icc 1 (k + 1) := by simp
    have hV : diskVertexCount q (k + 2) = diskVertexCount q (k + 1) + ringCount q (k + 2) := by
      unfold diskVertexCount
      rw [hIcc, Finset.sum_insert hnotmem]
      ring
    rw [hV]
    have hrec : ringCount q (k + 3) = (q - 4) * ringCount q (k + 2) - ringCount q (k + 1) :=
      ringCount_succ_three q k
    have hle1 : ringCount q (k + 1) ≤ ringCount q (k + 2) := ringCount_monotone hq k
    have hle2 : ringCount q (k + 1) ≤ (q - 4) * ringCount q (k + 2) :=
      hle1.trans (Nat.le_mul_of_pos_left _ (by omega))
    have hle3 : ringCount q (k + 2) ≤ ringCount q (k + 3) := ringCount_monotone hq (k + 1)
    have ih' := ih (by omega)
    change (q - 6) * (diskVertexCount q (k + 1) + ringCount q (k + 2)) + 6 =
      ringCount q (k + 3) - ringCount q (k + 2)
    zify [hle1, hle2, hle3] at ih' hrec ⊢
    have hq4z : ((q - 4 : ℕ) : ℤ) = ((q - 6 : ℕ) : ℤ) + 2 := by omega
    nlinarith

private lemma ringCount_ge_self {q : ℕ} (hq : 7 ≤ q) (k : ℕ) : k ≤ ringCount q k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | m
    · simp
    · simp; omega
    · simp only [Nat.reduceAdd, ringCount_two]
      have hq3 : 3 ≤ q - 4 := by omega
      nlinarith
    · have hm1 := ih (m + 1) (by omega)
      have hm2 := ih (m + 2) (by omega)
      have hrec := ringCount_succ_three q m
      have hmul : 3 * ringCount q (m + 2) ≤ (q - 4) * ringCount q (m + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      have hmono := ringCount_monotone hq m
      change m + 3 ≤ ringCount q (m + 3)
      omega

/-- Boundary-edge fraction limit: as ring depth $N \to \infty$,
the fraction $r_N / V_N$ of vertices on the outermost ring converges to $1 - 1/\lambda(q)$. -/
theorem tendsto_boundary_fraction {q : ℕ} (hq : 7 ≤ q) :
    Tendsto (fun N : ℕ ↦ (ringCount q N : ℝ) / (diskVertexCount q N : ℝ))
      atTop (𝓝 (1 - 1 / growthRate q)) := by
  have hlam1 := one_lt_growthRate hq
  have hlam0 : growthRate q ≠ 0 := ne_of_gt (growthRate_pos hq)
  have hq6_pos : (0 : ℝ) < (q - 6 : ℝ) := by
    have : (7 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hq6_ne : (q - 6 : ℝ) ≠ 0 := ne_of_gt hq6_pos
  have hratio := tendsto_ringCount_ratio hq
  have hrN_tendsto : Tendsto (fun N : ℕ ↦ (ringCount q N : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max b 0)
    refine ⟨N₀ + 1, fun N hN ↦ ?_⟩
    have hle : (N : ℝ) ≤ (ringCount q N : ℝ) := by exact_mod_cast ringCount_ge_self hq N
    have hN' : (N₀ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [le_max_left b 0]
  have hsix_div : Tendsto (fun N : ℕ ↦ (6 : ℝ) / (ringCount q N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hrN_tendsto
  have hden :
      Tendsto (fun N : ℕ ↦ (q - 6 : ℝ) * ((diskVertexCount q N : ℝ) / (ringCount q N : ℝ)))
        atTop (𝓝 (growthRate q - 1 - 0)) := by
    have h := (hratio.sub (tendsto_const_nhds (x := (1 : ℝ)))).sub hsix_div
    refine Filter.Tendsto.congr' ?_ h
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hrel := diskVertexCount_relation hq hN
    have hle : ringCount q N ≤ ringCount q (N + 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      exact ringCount_monotone hq m
    have hrelR : (q - 6 : ℝ) * (diskVertexCount q N : ℝ) + 6 =
        (ringCount q (N + 1) : ℝ) - (ringCount q N : ℝ) := by
      have hcast : (((q - 6) * diskVertexCount q N + 6 : ℕ) : ℝ) =
          ((ringCount q (N + 1) - ringCount q N : ℕ) : ℝ) := by exact_mod_cast hrel
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 6 ≤ q), Nat.cast_sub hle] at hcast
      push_cast at hcast
      exact hcast
    have hrpos : (ringCount q N : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast ringCount_pos hq N)
    field_simp [hrpos]
    linarith
  have hden' :
      Tendsto (fun N : ℕ ↦ (diskVertexCount q N : ℝ) / (ringCount q N : ℝ))
        atTop (𝓝 ((growthRate q - 1) / (q - 6 : ℝ))) := by
    have h := hden.div_const (q - 6 : ℝ)
    simp only [sub_zero] at h
    refine Filter.Tendsto.congr ?_ h
    intro N
    field_simp [hq6_ne]
  have hlim_ne : (growthRate q - 1) / (q - 6 : ℝ) ≠ 0 :=
    div_ne_zero (by linarith) hq6_ne
  have hfinal := hden'.inv₀ hlim_ne
  have halg : ((growthRate q - 1) / (q - 6 : ℝ))⁻¹ = 1 - 1 / growthRate q := by
    have hsq := growthRate_sq hq
    have hsub1 : growthRate q - 1 ≠ 0 := by linarith
    field_simp [hlam0, hq6_ne, hsub1]
    linear_combination -hsq
  rw [halg] at hfinal
  refine Filter.Tendsto.congr ?_ hfinal
  intro N
  simp only [inv_div]

/-- Classification of ring vertices: `eType` vertices have one
inward spoke to ring $n - 1$, while `vType` vertices have two inward spokes shared between
adjacent parents in ring $n - 1$. -/
inductive RingVertexType where
  | eType
  | vType
  deriving DecidableEq, Repr

/-- Ring-growth substitution $\sigma : \{e, V\} \to \{e, V\}^*$:
$$\sigma(e) = V e^{q - 5}, \qquad \sigma(V) = V e^{q - 6}.$$ -/
@[expose]
def ringSubst (q : ℕ) : RingVertexType → List RingVertexType
  | .eType => .vType :: List.replicate (q - 5) .eType
  | .vType => .vType :: List.replicate (q - 6) .eType

@[simp]
theorem ringSubst_eType (q : ℕ) :
    ringSubst q .eType = .vType :: List.replicate (q - 5) .eType := rfl

@[simp]
theorem ringSubst_vType (q : ℕ) :
    ringSubst q .vType = .vType :: List.replicate (q - 6) .eType := rfl

/-- Extension of $\sigma$ to cyclic ring words by concatenation. -/
@[expose]
def ringWordSubst (q : ℕ) (w : List RingVertexType) : List RingVertexType :=
  w.flatMap (ringSubst q)

theorem ringWordSubst_def (q : ℕ) (w : List RingVertexType) :
    ringWordSubst q w = w.flatMap (ringSubst q) := rfl

@[simp]
theorem ringWordSubst_nil (q : ℕ) : ringWordSubst q [] = [] := by
  rw [ringWordSubst_def, List.flatMap_nil]

@[simp]
theorem ringWordSubst_cons (q : ℕ) (x : RingVertexType) (xs : List RingVertexType) :
    ringWordSubst q (x :: xs) = ringSubst q x ++ ringWordSubst q xs := by
  rw [ringWordSubst_def, List.flatMap_cons, ringWordSubst_def]

/-- Single-sector word generated from a single `eType` vertex in ring 1. -/
def singleSectorWord (q : ℕ) : ℕ → List RingVertexType
  | 0 => []
  | 1 => [.eType]
  | n + 2 => ringWordSubst q (singleSectorWord q (n + 1))

/-- Full ring word $w_n$ of ring $n \ge 1$, starting from $w_1 = e^q$ and applying
$w_{n+1} = \sigma(w_n)$. -/
def ringWord (q : ℕ) : ℕ → List RingVertexType
  | 0 => []
  | 1 => List.replicate q .eType
  | n + 2 => ringWordSubst q (ringWord q (n + 1))

@[simp]
theorem ringWord_one (q : ℕ) : ringWord q 1 = List.replicate q .eType := by simp [ringWord]

theorem ringWord_succ_two (q n : ℕ) :
    ringWord q (n + 2) = ringWordSubst q (ringWord q (n + 1)) := by simp [ringWord]

/-- Ring $n + 1$ is obtained by iterating $\sigma$ $n$ times on $e^q$. -/
theorem ringWord_eq_iterate (q n : ℕ) :
    ringWord q (n + 1) = (ringWordSubst q)^[n] (List.replicate q .eType) := by
  induction n with
  | zero => simp [ringWord]
  | succ k ih =>
    rw [ringWord_succ_two, ih, Function.iterate_succ_apply']

theorem ringWordSubst_append (q : ℕ) (w₁ w₂ : List RingVertexType) :
    ringWordSubst q (w₁ ++ w₂) = ringWordSubst q w₁ ++ ringWordSubst q w₂ :=
  List.flatMap_append

theorem ringWordSubst_replicate (q k : ℕ) (w : List RingVertexType) :
    ringWordSubst q (List.replicate k w).flatten =
      (List.replicate k (ringWordSubst q w)).flatten := by
  induction k with
  | zero => simp [ringWordSubst]
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons, ringWordSubst_append, ih]

/-- $q$-fold rotational symmetry: every ring word $w_n$ ($n \ge 1$)
is $q$ concatenated copies of the single-sector word. -/
theorem ringWord_qfold_symmetry (q n : ℕ) :
    ringWord q (n + 1) = (List.replicate q (singleSectorWord q (n + 1))).flatten := by
  induction n with
  | zero =>
    simp [ringWord, singleSectorWord]
  | succ k ih =>
    rw [ringWord_succ_two, ih, ringWordSubst_replicate]
    rfl

theorem ringSubst_count_vType (q : ℕ) (x : RingVertexType) :
    (ringSubst q x).count .vType = 1 := by
  cases x <;> simp [ringSubst, List.count_replicate]

theorem ringSubst_count_eType (q : ℕ) (x : RingVertexType) :
    (ringSubst q x).count .eType = match x with | .eType => q - 5 | .vType => q - 6 := by
  cases x <;> simp [ringSubst]

theorem ringWordSubst_count_vType (q : ℕ) (w : List RingVertexType) :
    (ringWordSubst q w).count .vType = w.length := by
  induction w with
  | nil => simp [ringWordSubst]
  | cons x xs ih =>
    simp only [ringWordSubst, List.flatMap_cons, List.count_append, List.length_cons] at ih ⊢
    rw [ringSubst_count_vType, ih]
    omega

theorem ringWordSubst_count_eType (q : ℕ) (w : List RingVertexType) :
    (ringWordSubst q w).count .eType =
      (q - 5) * w.count .eType + (q - 6) * w.count .vType := by
  induction w with
  | nil => simp [ringWordSubst]
  | cons x xs ih =>
    simp only [ringWordSubst, List.flatMap_cons, List.count_append] at ih ⊢
    rw [ringSubst_count_eType, ih]
    cases x <;> simp <;> ring

private lemma list_length_eq_count_add (w : List RingVertexType) :
    w.length = w.count .eType + w.count .vType := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    cases x <;> simp only [List.length_cons, List.count_cons, beq_self_eq_true,
      ↓reduceIte] <;> simp [ih] <;> omega

/-- Exact length and letter counts of ring words $w_n$ ($n \ge 1$) for $q \ge 7$:
$|w_n| = r_n$, $v_{n+1} = r_n$, and $e_{n+1} = r_{n+1} - r_n$. -/
theorem ringWord_counts {q : ℕ} (hq : 7 ≤ q) (n : ℕ) :
    (ringWord q (n + 1)).length = ringCount q (n + 1) ∧
      (ringWord q (n + 2)).count .vType = ringCount q (n + 1) ∧
      (ringWord q (n + 2)).count .eType = ringCount q (n + 2) - ringCount q (n + 1) := by
  induction n with
  | zero =>
    have hlen1 : (ringWord q 1).length = q := by simp [ringWord]
    have hv2 : (ringWord q 2).count .vType = q := by
      rw [ringWord_succ_two, ringWordSubst_count_vType, hlen1]
    have he2 : (ringWord q 2).count .eType = q * (q - 4) - q := by
      rw [ringWord_succ_two, ringWordSubst_count_eType, ringWord_one]
      have hneq : (RingVertexType.eType == RingVertexType.vType) = false :=
        decide_eq_false (by decide)
      simp only [List.count_replicate, beq_self_eq_true, ↓reduceIte, hneq,
        Bool.false_eq_true, mul_zero, add_zero]
      have hle : q ≤ q * (q - 4) := by
        have hq3 : 3 ≤ q - 4 := by omega
        nlinarith
      zify [hle]
      have hq5z : ((q - 5 : ℕ) : ℤ) = ((q - 4 : ℕ) : ℤ) - 1 := by omega
      rw [hq5z]
      ring
    exact ⟨hlen1, hv2, he2⟩
  | succ k ih =>
    rcases ih with ⟨hlen1, hv2, he2⟩
    have hlen2 : (ringWord q (k + 2)).length = ringCount q (k + 2) := by
      rw [list_length_eq_count_add, he2, hv2]
      have hle : ringCount q (k + 1) ≤ ringCount q (k + 2) := ringCount_monotone hq k
      omega
    have hv3 : (ringWord q (k + 3)).count .vType = ringCount q (k + 2) := by
      rw [ringWord_succ_two, ringWordSubst_count_vType, hlen2]
    have he3 : (ringWord q (k + 3)).count .eType =
        ringCount q (k + 3) - ringCount q (k + 2) := by
      rw [ringWord_succ_two, ringWordSubst_count_eType, he2, hv2, ringCount_succ_three]
      have hle1 : ringCount q (k + 1) ≤ ringCount q (k + 2) := ringCount_monotone hq k
      have hle2 : ringCount q (k + 2) ≤ (q - 4) * ringCount q (k + 2) - ringCount q (k + 1) := by
        have hq3 : 3 * ringCount q (k + 2) ≤ (q - 4) * ringCount q (k + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      zify [hle1, hle2, show ringCount q (k + 1) ≤ (q - 4) * ringCount q (k + 2) by
        exact hle1.trans (Nat.le_mul_of_pos_left _ (by omega))]
      have hq5z : ((q - 5 : ℕ) : ℤ) = ((q - 4 : ℕ) : ℤ) - 1 := by omega
      have hq6z : ((q - 6 : ℕ) : ℤ) = ((q - 4 : ℕ) : ℤ) - 2 := by omega
      rw [hq5z, hq6z]
      ring
    exact ⟨hlen2, hv3, he3⟩

theorem ringWord_length {q : ℕ} (hq : 7 ≤ q) (n : ℕ) :
    (ringWord q (n + 1)).length = ringCount q (n + 1) :=
  (ringWord_counts hq n).1

theorem ringWord_count_vType {q : ℕ} (hq : 7 ≤ q) (n : ℕ) :
    (ringWord q (n + 2)).count .vType = ringCount q (n + 1) :=
  (ringWord_counts hq n).2.1

theorem ringWord_count_eType {q : ℕ} (hq : 7 ≤ q) (n : ℕ) :
    (ringWord q (n + 2)).count .eType = ringCount q (n + 2) - ringCount q (n + 1) :=
  (ringWord_counts hq n).2.2

/-- Asymptotic $v$-type vertex fraction:
$v_n / r_n = r_{n-1} / r_n \to 1 / \lambda(q)$ as $n \to \infty$. -/
theorem tendsto_vType_fraction {q : ℕ} (hq : 7 ≤ q) :
    Tendsto (fun n : ℕ ↦
      ((ringWord q (n + 1)).count .vType : ℝ) / ((ringWord q (n + 1)).length : ℝ))
      atTop (𝓝 (1 / growthRate q)) := by
  have hlam0 : growthRate q ≠ 0 := ne_of_gt (growthRate_pos hq)
  have hinv :
      Tendsto (fun m : ℕ ↦ (ringCount q (m + 1) : ℝ) / (ringCount q (m + 2) : ℝ))
        atTop (𝓝 (1 / growthRate q)) := by
    have h1 := (tendsto_ringCount_ratio hq).comp (tendsto_add_atTop_nat 1)
    have h := h1.inv₀ hlam0
    rw [inv_eq_one_div] at h
    refine Filter.Tendsto.congr ?_ h
    intro m
    simp [inv_div]
  have hshift := hinv.comp (tendsto_sub_atTop_nat 1)
  refine Filter.Tendsto.congr' ?_ hshift
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Function.comp_apply, Nat.succ_sub_one]
  rw [ringWord_count_vType hq m, ringWord_length hq (m + 1)]

/-- At $q = 6$ (the flat triangular lattice), the characteristic equation has repeated root
$\lambda(6) = 1$. -/
theorem growthRate_six : growthRate 6 = 1 := by
  unfold growthRate
  norm_num

/-- At $q = 6$, the subdominant characteristic root also equals $1$. -/
theorem conjGrowthRate_six : conjGrowthRate 6 = 1 := by
  unfold conjGrowthRate
  norm_num

/-- At $q = 6$, ring sizes grow linearly: $r_n = 6n$ for all $n \ge 1$. -/
theorem ringCount_six {n : ℕ} (hn : 1 ≤ n) : ringCount 6 n = 6 * n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp [ringCount_one]
    · simp [ringCount_two]
    · have hk1 := ih k (by omega) (by omega)
      have hk2 := ih (k + 1) (by omega) (by omega)
      change ringCount 6 (k + 3) = 6 * (k + 3)
      rw [ringCount_succ_three, show k + 1 + 1 = k + 2 by omega, hk2, hk1]
      omega

/-- At $q = 6$, total disk vertex counts grow quadratically: $V_N = 1 + 3N(N + 1)$. -/
theorem diskVertexCount_six (N : ℕ) : diskVertexCount 6 N = 1 + 3 * N * (N + 1) := by
  rw [diskVertexCount_def]
  induction N with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ringCount_six (by omega)]
    linarith

/-- Boundary-edge fraction decay at $q = 6$: $r_N / V_N \to 0$
as $N \to \infty$, explaining why the $1/\lambda$ expansion breaks down for the flat lattice. -/
theorem tendsto_boundary_fraction_six :
    Tendsto (fun N : ℕ ↦ (ringCount 6 N : ℝ) / (diskVertexCount 6 N : ℝ)) atTop (𝓝 0) := by
  have h2div : Tendsto (fun N : ℕ ↦ (2 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2div ?_ ?_
  · filter_upwards with N
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    rw [ringCount_six hN, diskVertexCount_six N]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hden : (0 : ℝ) < 1 + 3 * (N : ℝ) * ((N : ℝ) + 1) := by positivity
    push_cast
    rw [div_le_div_iff₀ hden hNpos]
    nlinarith

private lemma sqrt_bounds_of_sq {d lo hi : ℝ} (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo : lo ^ 2 < d) (hhi : d < hi ^ 2) :
    lo < Real.sqrt d ∧ Real.sqrt d < hi :=
  ⟨calc lo = Real.sqrt (lo ^ 2) := (Real.sqrt_sq hlo0).symm
    _ < Real.sqrt d := Real.sqrt_lt_sqrt (sq_nonneg _) hlo,
   calc Real.sqrt d < Real.sqrt (hi ^ 2) := Real.sqrt_lt_sqrt (le_trans (sq_nonneg _) hlo.le) hhi
    _ = hi := Real.sqrt_sq hhi0⟩

private lemma one_sub_inv_growthRate_bounds {q : ℕ} {lo hi : ℝ}
    (hlo0 : 0 < lo) (hlo : lo < growthRate q) (hhi : growthRate q < hi) :
    1 - 1 / lo < 1 - 1 / growthRate q ∧ 1 - 1 / growthRate q < 1 - 1 / hi := by
  have hg : 0 < growthRate q := lt_trans hlo0 hlo
  have hhi0 : 0 < hi := lt_trans hg hhi
  have h1 : 1 / growthRate q < 1 / lo := by rw [div_lt_div_iff₀ hg hlo0]; linarith
  have h2 : 1 / hi < 1 / growthRate q := by rw [div_lt_div_iff₀ hhi0 hg]; linarith
  constructor <;> linarith

/-- Closed form $\lambda(7) = (3 + \sqrt{5}) / 2$. -/
theorem growthRate_seven : growthRate 7 = (3 + Real.sqrt 5) / 2 := by
  unfold growthRate
  norm_num

/-- Decimal enclosure $2.6180 < \lambda(7) < 2.6181$ matching Table 1. -/
theorem growthRate_seven_bounds :
    26180 / 10000 < growthRate 7 ∧ growthRate 7 < 26181 / 10000 := by
  rw [growthRate_seven]
  have hs := sqrt_bounds_of_sq (d := 5) (lo := 22360 / 10000) (hi := 22362 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Boundary limit enclosure for $q = 7$:
$0.61795 < 1 - 1/\lambda(7) < 0.61805$. -/
theorem one_sub_inv_growthRate_seven_bounds :
    61795 / 100000 < 1 - 1 / growthRate 7 ∧ 1 - 1 / growthRate 7 < 61805 / 100000 := by
  have h := one_sub_inv_growthRate_bounds (by norm_num)
    growthRate_seven_bounds.1 growthRate_seven_bounds.2
  constructor <;> linarith

/-- Closed form $\lambda(8) = 2 + \sqrt{3}$. -/
theorem growthRate_eight : growthRate 8 = 2 + Real.sqrt 3 := by
  unfold growthRate
  norm_num
  rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

/-- Decimal enclosure $3.73205 < \lambda(8) < 3.73206$ matching Table 1. -/
theorem growthRate_eight_bounds :
    373205 / 100000 < growthRate 8 ∧ growthRate 8 < 373206 / 100000 := by
  rw [growthRate_eight]
  have hs := sqrt_bounds_of_sq (d := 3) (lo := 173205 / 100000) (hi := 173206 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Boundary limit enclosure for $q = 8$:
$0.73205 < 1 - 1/\lambda(8) < 0.73215$. -/
theorem one_sub_inv_growthRate_eight_bounds :
    73205 / 100000 < 1 - 1 / growthRate 8 ∧ 1 - 1 / growthRate 8 < 73215 / 100000 := by
  have h := one_sub_inv_growthRate_bounds (by norm_num)
    growthRate_eight_bounds.1 growthRate_eight_bounds.2
  constructor <;> linarith

/-- Closed form $\lambda(9) = (5 + \sqrt{21}) / 2$. -/
theorem growthRate_nine : growthRate 9 = (5 + Real.sqrt 21) / 2 := by
  unfold growthRate
  norm_num

/-- Decimal enclosure $4.7912 < \lambda(9) < 4.7913$. -/
theorem growthRate_nine_bounds :
    47912 / 10000 < growthRate 9 ∧ growthRate 9 < 47913 / 10000 := by
  rw [growthRate_nine]
  have hs := sqrt_bounds_of_sq (d := 21) (lo := 45824 / 10000) (hi := 45826 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Boundary limit enclosure for $q = 9$:
$0.79125 < 1 - 1/\lambda(9) < 0.79135$. -/
theorem one_sub_inv_growthRate_nine_bounds :
    79125 / 100000 < 1 - 1 / growthRate 9 ∧ 1 - 1 / growthRate 9 < 79135 / 100000 := by
  have h := one_sub_inv_growthRate_bounds (by norm_num)
    growthRate_nine_bounds.1 growthRate_nine_bounds.2
  constructor <;> linarith

/-- Closed form $\lambda(12) = 4 + \sqrt{15}$. -/
theorem growthRate_twelve : growthRate 12 = 4 + Real.sqrt 15 := by
  unfold growthRate
  norm_num
  rw [show (60 : ℝ) = 2 ^ 2 * 15 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

/-- Sharp decimal enclosure $7.8729 < \lambda(12) < 7.8730$ (rounded `7.873` in Table 3,
correcting `8.873` in Table 1). -/
theorem growthRate_twelve_bounds :
    78729 / 10000 < growthRate 12 ∧ growthRate 12 < 78730 / 10000 := by
  rw [growthRate_twelve]
  have hs := sqrt_bounds_of_sq (d := 15) (lo := 38729 / 10000) (hi := 38730 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Verification of the Table 1 discrepancy (`\label{tab:ladder}`,
`curvature-percolation-homology.tex:81`, `arXiv:2609.30347v1`): Table 1 prints
$\lambda(12) = 8.873$, whereas $\lambda(12) \neq 8.873$, $|\lambda(12) - 8.873| > 1$, and
$|\lambda(12) - 7.873| < 10^{-4}$ (matching Table 3 line 238). -/
theorem table_ladder_twelve_refuted :
    growthRate 12 ≠ 8873 / 1000 ∧
      1 < |growthRate 12 - 8873 / 1000| ∧
      |growthRate 12 - 7873 / 1000| < 1 / 10000 := by
  obtain ⟨hlo, hhi⟩ := growthRate_twelve_bounds
  refine ⟨by linarith, ?_, ?_⟩
  · rw [abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_neg (by linarith)]
    linarith

/-- Boundary limit enclosure for $q = 12$:
$0.87295 < 1 - 1/\lambda(12) < 0.87305$. -/
theorem one_sub_inv_growthRate_twelve_bounds :
    87295 / 100000 < 1 - 1 / growthRate 12 ∧ 1 - 1 / growthRate 12 < 87305 / 100000 := by
  have h := one_sub_inv_growthRate_bounds (by norm_num)
    growthRate_twelve_bounds.1 growthRate_twelve_bounds.2
  constructor <;> linarith

/-- Closed form $\lambda(16) = 6 + \sqrt{35}$. -/
theorem growthRate_sixteen : growthRate 16 = 6 + Real.sqrt 35 := by
  unfold growthRate
  norm_num
  rw [show (140 : ℝ) = 2 ^ 2 * 35 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

/-- Decimal enclosure $11.9160 < \lambda(16) < 11.9161$. -/
theorem growthRate_sixteen_bounds :
    119160 / 10000 < growthRate 16 ∧ growthRate 16 < 119161 / 10000 := by
  rw [growthRate_sixteen]
  have hs := sqrt_bounds_of_sq (d := 35) (lo := 59160 / 10000) (hi := 59161 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Boundary limit enclosure for $q = 16$:
$0.91605 < 1 - 1/\lambda(16) < 0.91615$. -/
theorem one_sub_inv_growthRate_sixteen_bounds :
    91605 / 100000 < 1 - 1 / growthRate 16 ∧ 1 - 1 / growthRate 16 < 91615 / 100000 := by
  have h := one_sub_inv_growthRate_bounds (by norm_num)
    growthRate_sixteen_bounds.1 growthRate_sixteen_bounds.2
  constructor <;> linarith

/-- Closed form $\lambda(20) = 8 + \sqrt{63}$. -/
theorem growthRate_twenty : growthRate 20 = 8 + Real.sqrt 63 := by
  unfold growthRate
  norm_num
  rw [show (252 : ℝ) = 2 ^ 2 * 63 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

/-- Sharp decimal enclosure $15.9372 < \lambda(20) < 15.9373$ (rounded `15.937` in Table 3,
correcting `17.944` in Table 1). -/
theorem growthRate_twenty_bounds :
    159372 / 10000 < growthRate 20 ∧ growthRate 20 < 159373 / 10000 := by
  rw [growthRate_twenty]
  have hs := sqrt_bounds_of_sq (d := 63) (lo := 79372 / 10000) (hi := 79373 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Verification of the Table 1 discrepancy (`\label{tab:ladder}`,
`curvature-percolation-homology.tex:82`, `arXiv:2609.30347v1`): Table 1 prints
$\lambda(20) = 17.944$, whereas $\lambda(20) \neq 17.944$, $|\lambda(20) - 17.944| > 2$, and
$|\lambda(20) - 15.937| < 5 \cdot 10^{-4}$ (matching Table 3 line 243). -/
theorem table_ladder_twenty_refuted :
    growthRate 20 ≠ 17944 / 1000 ∧
      2 < |growthRate 20 - 17944 / 1000| ∧
      |growthRate 20 - 15937 / 1000| < 1 / 2000 := by
  obtain ⟨hlo, hhi⟩ := growthRate_twenty_bounds
  refine ⟨by linarith, ?_, ?_⟩
  · rw [abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_pos (by linarith)]
    linarith

/-- Boundary limit enclosure for $q = 20$:
$0.93725 < 1 - 1/\lambda(20) < 0.93735$. -/
theorem one_sub_inv_growthRate_twenty_bounds :
    93725 / 100000 < 1 - 1 / growthRate 20 ∧ 1 - 1 / growthRate 20 < 93735 / 100000 := by
  have h := one_sub_inv_growthRate_bounds (by norm_num)
    growthRate_twenty_bounds.1 growthRate_twenty_bounds.2
  constructor <;> linarith

/-- Closed form $\lambda(22) = 9 + \sqrt{80}$ (`17.944...`, explaining the `17.944` value
printed on the $q = 20$ row of Table 1). -/
theorem growthRate_twentytwo : growthRate 22 = 9 + Real.sqrt 80 := by
  unfold growthRate
  norm_num
  rw [show (320 : ℝ) = 2 ^ 2 * 80 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

/-- Decimal enclosure $17.9442 < \lambda(22) < 17.9443$. -/
theorem growthRate_twentytwo_bounds :
    179442 / 10000 < growthRate 22 ∧ growthRate 22 < 179443 / 10000 := by
  rw [growthRate_twentytwo]
  have hs := sqrt_bounds_of_sq (d := 80) (lo := 89442 / 10000) (hi := 89443 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith

end Papers.arxiv_2609_30347
