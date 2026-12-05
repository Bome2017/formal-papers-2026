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

public import Papers.arxiv_2609_30347.RingStructure
public import Papers.arxiv_2609_30347.BulkExpansion
public import Papers.arxiv_2609_30347.WheelBridging

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Ring-Growth, Lipschitz, and Finite-Wheel Asymptotic Bounds

Formalizes quantitative finite-$N$, finite-$M$, and finite-$r$ bounds supporting the $1/\lambda(q)$
expansion of `arXiv:2609.30347v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Ring-growth and boundary-fraction estimates**: exact
   difference $r_{n+1} - \lambda(q) r_n = q \lambda(q)^{-n}$, geometric domination bounds for
   $r_n$ and $V_m$, uniform-in-$N$ error bounds for $r_N / V_N$, $r_{N-1} / V_N$, and
   $r_{N-1} / r_N$, and the subleading-$v$-type bound in ring $N - 1$.
2. **Wheel-integrand Lipschitz bounds**: uniform Lipschitz bound
   $|c(p; \alpha_1) - c(p; \alpha_2)| \le 4 |\alpha_1 - \alpha_2|$ on $[0, 1]$ and
   $|\mu_{\mathrm{wheel}}(\alpha) - \mu_{\mathrm{wheel}}(0)| \le 4 \alpha$.
3. **Effective bridging and finite-ring wheel bounds**:
   range and product bounds ($\le 4/5$) for `effGadgetRimProb` and `effRimProb`, quantitative
   perturbation bounds for `expectedWheelComponents`, and integrated $O(1/M + (4/5)^r)$
   approximation to $\mu_{\mathrm{wheel}}(0) - B_1$.

## Source correspondence

* `curvature-percolation-homology.tex`, Sections 3 and 4.3–4.4.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_30347

open Filter Topology MeasureTheory intervalIntegral

/-! ### 1. Exact Ring Difference and Uniform-in-`N` Fraction Bounds -/

/-- Exact discrepancy between $r_{n+1}$ and $\lambda(q) r_n$ for $n \ge 1$ and $q \ge 7$:
$r_{n+1} - \lambda(q) r_n = q \lambda(q)^{-n}$. -/
theorem ringCount_succ_sub_growthRate_mul {q : ℕ} (hq : 7 ≤ q) {n : ℕ} (hn : 1 ≤ n) :
    (ringCount q (n + 1) : ℝ) - growthRate q * (ringCount q n : ℝ) =
      (q : ℝ) * (conjGrowthRate q) ^ n := by
  have hdiff : growthRate q - conjGrowthRate q ≠ 0 :=
    ne_of_gt (growthRate_sub_conjGrowthRate_pos hq)
  rw [ringCount_cast_eq hq (by omega : 1 ≤ n + 1), ringCount_cast_eq hq hn, pow_succ, pow_succ]
  field_simp [hdiff]
  ring

/-- Strict geometric growth of ring sizes for all $n \ge 0$ and $q \ge 7$:
$\lambda(q) r_n < r_{n+1}$. -/
theorem growthRate_mul_ringCount_lt {q : ℕ} (hq : 7 ≤ q) (n : ℕ) :
    growthRate q * (ringCount q n : ℝ) < (ringCount q (n + 1) : ℝ) := by
  cases n with
  | zero =>
    rw [ringCount_zero, ringCount_one, Nat.cast_one, mul_one]
    have hq' : (7 : ℝ) ≤ q := by exact_mod_cast hq
    exact (growthRate_lt_sub_four hq).trans (by linarith)
  | succ k =>
    have hsub := ringCount_succ_sub_growthRate_mul hq (by omega : 1 ≤ k + 1)
    have hpos : 0 < (q : ℝ) * (conjGrowthRate q) ^ (k + 1) :=
      mul_pos (by exact_mod_cast (by omega : 0 < q)) (pow_pos (conjGrowthRate_pos hq) (k + 1))
    linarith

/-- One-step ring growth bound: $r_n \le r_{n+1} / \lambda(q)$ for all $n \ge 0$ and $q \ge 7$. -/
theorem ringCount_le_div_growthRate {q : ℕ} (hq : 7 ≤ q) (n : ℕ) :
    (ringCount q n : ℝ) ≤ (ringCount q (n + 1) : ℝ) / growthRate q := by
  rw [le_div_iff₀ (growthRate_pos hq), mul_comm]
  exact (growthRate_mul_ringCount_lt hq n).le

/-- Two-step ring growth bound: $r_n \le r_{n+2} / \lambda(q)^2$ for all $n \ge 0$ and $q \ge 7$. -/
theorem ringCount_le_div_growthRate_sq {q : ℕ} (hq : 7 ≤ q) (n : ℕ) :
    (ringCount q n : ℝ) ≤ (ringCount q (n + 2) : ℝ) / growthRate q ^ 2 := by
  have h1 := ringCount_le_div_growthRate hq n
  have h2 := ringCount_le_div_growthRate hq (n + 1)
  have hlam : 0 ≤ growthRate q := (growthRate_pos hq).le
  calc (ringCount q n : ℝ) ≤ (ringCount q (n + 1) : ℝ) / growthRate q := h1
    _ ≤ ((ringCount q (n + 2) : ℝ) / growthRate q) / growthRate q :=
      div_le_div_of_nonneg_right h2 hlam
    _ = (ringCount q (n + 2) : ℝ) / growthRate q ^ 2 := by ring

private lemma diskVertexCount_zero (q : ℕ) : diskVertexCount q 0 = 1 := by
  rw [diskVertexCount_def]; simp

private lemma diskVertexCount_succ (q m : ℕ) :
    diskVertexCount q (m + 1) = diskVertexCount q m + ringCount q (m + 1) := by
  rw [diskVertexCount_def, diskVertexCount_def]
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]; ring

private lemma ringCount_le_diskVertexCount (q : ℕ) {k N : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ringCount q k ≤ diskVertexCount q N := by
  rw [diskVertexCount_def]
  have hle := Finset.single_le_sum (f := fun n ↦ ringCount q n)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hk1, hkN⟩)
  omega

private lemma ringCount_two_le {q : ℕ} (hq : 7 ≤ q) {n : ℕ} (hn : 2 ≤ n) :
    ringCount q 2 ≤ ringCount q n := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact ih.trans (ringCount_monotone hq m)

/-- Geometric domination of total disk vertex count by the outermost ring size: $V_m \le
\frac{\lambda(q)}{\lambda(q) - 1} r_m$ for all
$m \ge 0$ and $q \ge 7$. -/
theorem diskVertexCount_le_ringCount_mul {q : ℕ} (hq : 7 ≤ q) (m : ℕ) :
    (diskVertexCount q m : ℝ) ≤ (growthRate q / (growthRate q - 1)) * (ringCount q m : ℝ) := by
  have hsub_pos : 0 < growthRate q - 1 := sub_pos.mpr (one_lt_growthRate hq)
  have hlam0 : 0 < growthRate q := growthRate_pos hq
  induction m with
  | zero =>
    rw [diskVertexCount_zero, ringCount_zero, Nat.cast_one, mul_one, le_div_iff₀ hsub_pos]
    linarith
  | succ k ih =>
    have hstep := ringCount_le_div_growthRate hq k
    have hcoeff : 0 ≤ growthRate q / (growthRate q - 1) := by positivity
    calc (diskVertexCount q (k + 1) : ℝ)
        = (diskVertexCount q k : ℝ) + (ringCount q (k + 1) : ℝ) := by
          exact_mod_cast diskVertexCount_succ q k
      _ ≤ (growthRate q / (growthRate q - 1)) * (ringCount q k : ℝ) +
            (ringCount q (k + 1) : ℝ) := by linarith
      _ ≤ (growthRate q / (growthRate q - 1)) * ((ringCount q (k + 1) : ℝ) / growthRate q) +
            (ringCount q (k + 1) : ℝ) := by gcongr
      _ = (growthRate q / (growthRate q - 1)) * (ringCount q (k + 1) : ℝ) := by
          field_simp [hsub_pos.ne', hlam0.ne']; ring

/-- Interior rings up to $N - 2$ hold at most $2 V_N / \lambda(q)^2$ vertices for $N \ge 2$ and
$q \ge 7$. -/
theorem diskVertexCount_sub_two_le {q N : ℕ} (hq : 7 ≤ q) (hN : 2 ≤ N) :
    (diskVertexCount q (N - 2) : ℝ) - 1 ≤ 2 * (diskVertexCount q N : ℝ) / growthRate q ^ 2 := by
  have hlam2 : 2 < growthRate q := by
    have hq' : (7 : ℝ) ≤ q := by exact_mod_cast hq
    linarith [sub_five_lt_growthRate hq]
  have hratio : growthRate q / (growthRate q - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hV := diskVertexCount_le_ringCount_mul hq (N - 2)
  have hr : (ringCount q (N - 2) : ℝ) ≤ (ringCount q N : ℝ) / growthRate q ^ 2 := by
    simpa only [Nat.sub_add_cancel hN] using ringCount_le_div_growthRate_sq hq (N - 2)
  have hleN : (ringCount q N : ℝ) ≤ (diskVertexCount q N : ℝ) := by
    exact_mod_cast ringCount_le_diskVertexCount q (by omega : 1 ≤ N) le_rfl
  calc (diskVertexCount q (N - 2) : ℝ) - 1
      ≤ (diskVertexCount q (N - 2) : ℝ) := by linarith
    _ ≤ (growthRate q / (growthRate q - 1)) * (ringCount q (N - 2) : ℝ) := hV
    _ ≤ 2 * (ringCount q (N - 2) : ℝ) := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
    _ ≤ 2 * (ringCount q N : ℝ) / growthRate q ^ 2 := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hr (by norm_num)
    _ ≤ 2 * (diskVertexCount q N : ℝ) / growthRate q ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Two-step ring count domination by disk size: $r_{N-2} \le V_N / \lambda(q)^2$ for $N \ge 2$
and $q \ge 7$ (in particular giving the $v$-type count bound in ring $N - 1$ for $N \ge 3$). -/
theorem ringCount_sub_two_le {q N : ℕ} (hq : 7 ≤ q) (hN : 2 ≤ N) :
    (ringCount q (N - 2) : ℝ) ≤ (diskVertexCount q N : ℝ) / growthRate q ^ 2 := by
  have hr : (ringCount q (N - 2) : ℝ) ≤ (ringCount q N : ℝ) / growthRate q ^ 2 := by
    simpa only [Nat.sub_add_cancel hN] using ringCount_le_div_growthRate_sq hq (N - 2)
  have hleN : (ringCount q N : ℝ) ≤ (diskVertexCount q N : ℝ) := by
    exact_mod_cast ringCount_le_diskVertexCount q (by omega : 1 ≤ N) le_rfl
  exact hr.trans (div_le_div_of_nonneg_right hleN (sq_nonneg _))

/-- Number of `vType` vertices in ring $N - 1$ is at most $V_N / \lambda(q)^2$ for all $N \ge 2$
and $q \ge 7$ (since ring $1$ has zero `vType` vertices and ring $N - 1$ has $r_{N-2}$ for
$N \ge 3$). -/
theorem ringWord_prev_count_vType_le {q N : ℕ} (hq : 7 ≤ q) (hN : 2 ≤ N) :
    ((ringWord q (N - 1)).count .vType : ℝ) ≤ (diskVertexCount q N : ℝ) / growthRate q ^ 2 := by
  rcases eq_or_lt_of_le hN with rfl | hN3
  · simp only [Nat.reduceSub, ringWord_one, List.count_replicate,
      show (RingVertexType.eType == RingVertexType.vType) = false by decide,
      Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]
    positivity
  · obtain ⟨m, hm⟩ : ∃ m, N - 1 = m + 2 := ⟨N - 3, by omega⟩
    rw [hm, ringWord_count_vType hq m, show m + 1 = N - 2 by omega]
    exact ringCount_sub_two_le hq hN

private lemma growthRate_ringCount_sub_diskVertexCount_eq {q N : ℕ} (hq : 7 ≤ q) (hN : 2 ≤ N) :
    growthRate q * (ringCount q N : ℝ) - (growthRate q - 1) * (diskVertexCount q N : ℝ) =
      1 + (q : ℝ) - growthRate q + (q : ℝ) * ∑ k ∈ Finset.Ico 1 N, (conjGrowthRate q) ^ k := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hV2 : diskVertexCount q 2 = 1 + q + ringCount q 2 := by
      rw [diskVertexCount_succ, diskVertexCount_succ, diskVertexCount_zero, ringCount_one]
    have hIco : Finset.Ico 1 2 = {1} := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    have hdiff := ringCount_succ_sub_growthRate_mul hq (n := 1) le_rfl
    rw [hV2, hIco, Finset.sum_singleton, pow_one, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    rw [ringCount_one] at hdiff
    linear_combination hdiff
  | succ k hk ih =>
    have hdiff := ringCount_succ_sub_growthRate_mul hq (by omega : 1 ≤ k)
    have hIco := Finset.sum_Ico_succ_top (by omega : 1 ≤ k) (fun j ↦ (conjGrowthRate q) ^ j)
    rw [diskVertexCount_succ, Nat.cast_add, hIco]
    linear_combination ih + hdiff

private lemma sum_Ico_conjGrowthRate_le {q : ℕ} (hq : 7 ≤ q) (N : ℕ) :
    ∑ k ∈ Finset.Ico 1 N, (conjGrowthRate q) ^ k ≤ 1 := by
  set μ : ℝ := conjGrowthRate q
  have hμ_pos : 0 < μ := conjGrowthRate_pos hq
  have hlam2 : 2 < growthRate q := by
    have hq' : (7 : ℝ) ≤ q := by exact_mod_cast hq
    linarith [sub_five_lt_growthRate hq]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have htel : ∀ M : ℕ, 1 ≤ M → (1 - μ) * ∑ k ∈ Finset.Ico 1 M, μ ^ k = μ - μ ^ M := by
      intro M hM; induction M, hM using Nat.le_induction with
      | base => simp
      | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, mul_add, ih]; ring
    have hprod : (1 - μ) * ∑ k ∈ Finset.Ico 1 N, μ ^ k ≤ μ := by
      rw [htel N hN]; linarith [pow_pos hμ_pos N]
    have hscaled := mul_le_mul_of_nonneg_left hprod (growthRate_pos hq).le
    have hlhs : growthRate q * ((1 - μ) * ∑ k ∈ Finset.Ico 1 N, μ ^ k) =
        (growthRate q - 1) * ∑ k ∈ Finset.Ico 1 N, μ ^ k := by
      dsimp [μ]
      linear_combination
        -(∑ k ∈ Finset.Ico 1 N, (conjGrowthRate q) ^ k) * growthRate_mul_conjGrowthRate hq
    have hmul1 : growthRate q * μ = 1 := growthRate_mul_conjGrowthRate hq
    rw [hlhs, hmul1] at hscaled
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Ico 1 N, μ ^ k :=
      Finset.sum_nonneg fun k _ ↦ pow_nonneg hμ_pos.le k
    nlinarith

/-- Uniform-in-$N$ boundary-fraction error bound: for all $N \ge 2$
and $q \ge 7$,
$$\left|\frac{r_N}{V_N} - \left(1 - \frac{1}{\lambda(q)}\right)\right| \le
  \frac{8}{\lambda(q)^2}.$$ -/
theorem abs_ringCount_div_diskVertexCount_sub_le {q N : ℕ} (hq : 7 ≤ q) (hN : 2 ≤ N) :
    |(ringCount q N : ℝ) / (diskVertexCount q N : ℝ) - (1 - 1 / growthRate q)| ≤
      8 / growthRate q ^ 2 := by
  have hlam_pos : 0 < growthRate q := growthRate_pos hq
  have hlam2 : 2 < growthRate q := by
    have hq' : (7 : ℝ) ≤ q := by exact_mod_cast hq
    linarith [sub_five_lt_growthRate hq]
  have hV_ge_r2 : (ringCount q 2 : ℝ) ≤ (diskVertexCount q N : ℝ) := by
    exact_mod_cast ringCount_le_diskVertexCount q (by omega) hN
  have hr2_pos : (0 : ℝ) < (ringCount q 2 : ℝ) := by exact_mod_cast ringCount_pos hq 2
  have hV_pos : (0 : ℝ) < (diskVertexCount q N : ℝ) := lt_of_lt_of_le hr2_pos hV_ge_r2
  have hrew :
      (ringCount q N : ℝ) / (diskVertexCount q N : ℝ) - (1 - 1 / growthRate q) =
        (growthRate q * (ringCount q N : ℝ) - (growthRate q - 1) * (diskVertexCount q N : ℝ)) /
          (growthRate q * (diskVertexCount q N : ℝ)) := by
    field_simp [hlam_pos.ne', hV_pos.ne']
  have hid := growthRate_ringCount_sub_diskVertexCount_eq hq hN
  have hsum_le := sum_Ico_conjGrowthRate_le hq N
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Ico 1 N, (conjGrowthRate q) ^ k :=
    Finset.sum_nonneg fun k _ ↦ pow_nonneg (conjGrowthRate_pos hq).le k
  have hlam_lt : growthRate q < (q - 4 : ℝ) := growthRate_lt_sub_four hq
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hnum_pos :
      0 < growthRate q * (ringCount q N : ℝ) - (growthRate q - 1) * (diskVertexCount q N : ℝ) := by
    rw [hid]; nlinarith
  have hnum_le :
      growthRate q * (ringCount q N : ℝ) - (growthRate q - 1) * (diskVertexCount q N : ℝ) ≤
        2 * (q : ℝ) := by
    rw [hid]; nlinarith
  have hden_ge : (q : ℝ) * growthRate q ^ 2 ≤ growthRate q * (diskVertexCount q N : ℝ) := by
    have hr2_eq : (ringCount q 2 : ℝ) = (q : ℝ) * (q - 4 : ℝ) := by
      rw [ringCount_two, Nat.cast_mul, Nat.cast_sub (by omega : 4 ≤ q), Nat.cast_ofNat]
    have hq_lam : (q : ℝ) * growthRate q ≤ (ringCount q 2 : ℝ) := by
      rw [hr2_eq]; exact mul_le_mul_of_nonneg_left hlam_lt.le hq_pos.le
    calc (q : ℝ) * growthRate q ^ 2 = growthRate q * ((q : ℝ) * growthRate q) := by ring
      _ ≤ growthRate q * (ringCount q 2 : ℝ) := mul_le_mul_of_nonneg_left hq_lam hlam_pos.le
      _ ≤ growthRate q * (diskVertexCount q N : ℝ) :=
        mul_le_mul_of_nonneg_left hV_ge_r2 hlam_pos.le
  rw [hrew, abs_div, abs_of_pos hnum_pos, abs_of_pos (mul_pos hlam_pos hV_pos)]
  calc (growthRate q * (ringCount q N : ℝ) - (growthRate q - 1) * (diskVertexCount q N : ℝ)) /
        (growthRate q * (diskVertexCount q N : ℝ))
      ≤ (2 * (q : ℝ)) / ((q : ℝ) * growthRate q ^ 2) :=
        div_le_div₀ (by positivity) hnum_le (mul_pos hq_pos (sq_pos_of_pos hlam_pos)) hden_ge
    _ = 2 / growthRate q ^ 2 := by field_simp [hq_pos.ne']
    _ ≤ 8 / growthRate q ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- Uniform-in-$N$ convergence rate for the ring-size ratio $r_{N-1} / r_N$:
for all $N \ge 2$ and $q \ge 7$,
$$\left|\frac{r_{N-1}}{r_N} - \frac{1}{\lambda(q)}\right| \le \frac{4}{\lambda(q)^3}.$$ -/
theorem abs_ringRatio_sub_inv_growthRate_le {q N : ℕ} (hq : 7 ≤ q) (hN : 2 ≤ N) :
    |(ringCount q (N - 1) : ℝ) / (ringCount q N : ℝ) - 1 / growthRate q| ≤
      4 / growthRate q ^ 3 := by
  have hlam_pos : 0 < growthRate q := growthRate_pos hq
  have hrN_pos : (0 : ℝ) < (ringCount q N : ℝ) := by exact_mod_cast ringCount_pos hq N
  have hdiff := ringCount_succ_sub_growthRate_mul hq (by omega : 1 ≤ N - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at hdiff
  have hrew :
      (ringCount q (N - 1) : ℝ) / (ringCount q N : ℝ) - 1 / growthRate q =
        -((q : ℝ) * (conjGrowthRate q) ^ (N - 1)) / (growthRate q * (ringCount q N : ℝ)) := by
    field_simp [hrN_pos.ne', hlam_pos.ne']
    linear_combination -hdiff
  have hμ_pos : 0 < conjGrowthRate q := conjGrowthRate_pos hq
  have hμ_le : (conjGrowthRate q) ^ (N - 1) ≤ (growthRate q)⁻¹ := by
    have hpow_le : (conjGrowthRate q) ^ (N - 1) ≤ (conjGrowthRate q) ^ 1 :=
      pow_le_pow_of_le_one hμ_pos.le (conjGrowthRate_lt_one hq).le (by omega : 1 ≤ N - 1)
    rw [pow_one] at hpow_le
    exact hpow_le.trans_eq (conjGrowthRate_eq_inv hq)
  have hrN_ge : (ringCount q 2 : ℝ) ≤ (ringCount q N : ℝ) := by
    exact_mod_cast ringCount_two_le hq hN
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hden_ge : (q : ℝ) * growthRate q ^ 2 ≤ growthRate q * (ringCount q N : ℝ) := by
    have hr2_eq : (ringCount q 2 : ℝ) = (q : ℝ) * (q - 4 : ℝ) := by
      rw [ringCount_two, Nat.cast_mul, Nat.cast_sub (by omega : 4 ≤ q), Nat.cast_ofNat]
    have hq_lam : (q : ℝ) * growthRate q ≤ (ringCount q 2 : ℝ) := by
      rw [hr2_eq]; exact mul_le_mul_of_nonneg_left (growthRate_lt_sub_four hq).le hq_pos.le
    calc (q : ℝ) * growthRate q ^ 2 = growthRate q * ((q : ℝ) * growthRate q) := by ring
      _ ≤ growthRate q * (ringCount q 2 : ℝ) := mul_le_mul_of_nonneg_left hq_lam hlam_pos.le
      _ ≤ growthRate q * (ringCount q N : ℝ) := mul_le_mul_of_nonneg_left hrN_ge hlam_pos.le
  rw [hrew, abs_div, abs_neg, abs_of_pos (mul_pos hq_pos (pow_pos hμ_pos _)),
    abs_of_pos (mul_pos hlam_pos hrN_pos)]
  calc (q : ℝ) * (conjGrowthRate q) ^ (N - 1) / (growthRate q * (ringCount q N : ℝ))
      ≤ ((q : ℝ) * (growthRate q)⁻¹) / ((q : ℝ) * growthRate q ^ 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hμ_le hq_pos.le)
          (mul_pos hq_pos (sq_pos_of_pos hlam_pos)) hden_ge
    _ = 1 / growthRate q ^ 3 := by field_simp [hq_pos.ne', hlam_pos.ne']
    _ ≤ 4 / growthRate q ^ 3 :=
      div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hlam_pos.le 3)

/-- Uniform-in-$N$ error bound for $r_{N-1} / V_N$: for all
$N \ge 2$ and $q \ge 7$,
$$\left|\frac{r_{N-1}}{V_N} - \frac{1}{\lambda(q)}\right| \le \frac{10}{\lambda(q)^2}.$$ -/
theorem abs_prevRingCount_div_diskVertexCount_sub_le {q N : ℕ} (hq : 7 ≤ q) (hN : 2 ≤ N) :
    |(ringCount q (N - 1) : ℝ) / (diskVertexCount q N : ℝ) - 1 / growthRate q| ≤
      10 / growthRate q ^ 2 := by
  have hlam_pos : 0 < growthRate q := growthRate_pos hq
  have hlam2 : 2 < growthRate q := by
    have hq' : (7 : ℝ) ≤ q := by exact_mod_cast hq
    linarith [sub_five_lt_growthRate hq]
  have hrN_pos : (0 : ℝ) < (ringCount q N : ℝ) := by exact_mod_cast ringCount_pos hq N
  have hV_pos : (0 : ℝ) < (diskVertexCount q N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (ringCount_pos hq N)
      (ringCount_le_diskVertexCount q (by omega : 1 ≤ N) le_rfl)
  set a : ℝ := (ringCount q (N - 1) : ℝ) / (ringCount q N : ℝ)
  set b : ℝ := (ringCount q N : ℝ) / (diskVertexCount q N : ℝ)
  have hprod : (ringCount q (N - 1) : ℝ) / (diskVertexCount q N : ℝ) = a * b := by
    dsimp [a, b]; field_simp [hrN_pos.ne']
  have hid : a * b - 1 / growthRate q =
      (a - 1 / growthRate q) * b +
        (1 / growthRate q) * (b - (1 - 1 / growthRate q)) - 1 / growthRate q ^ 2 := by
    field_simp [hlam_pos.ne']; ring
  have hb_abs : |b| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hrN_pos.le hV_pos.le), div_le_one hV_pos]
    exact_mod_cast ringCount_le_diskVertexCount q (by omega : 1 ≤ N) le_rfl
  have ha := abs_ringRatio_sub_inv_growthRate_le hq hN
  have hb := abs_ringCount_div_diskVertexCount_sub_le hq hN
  have ht1 : |a - 1 / growthRate q| * |b| ≤ 2 / growthRate q ^ 2 := by
    have h4 : 4 / growthRate q ≤ 2 := by rw [div_le_iff₀ hlam_pos]; linarith
    calc |a - 1 / growthRate q| * |b| ≤ (4 / growthRate q ^ 3) * 1 :=
          mul_le_mul ha hb_abs (abs_nonneg b) (by positivity)
      _ = (4 / growthRate q) / growthRate q ^ 2 := by ring
      _ ≤ 2 / growthRate q ^ 2 := div_le_div_of_nonneg_right h4 (sq_nonneg _)
  have ht2 : |1 / growthRate q| * |b - (1 - 1 / growthRate q)| ≤ 4 / growthRate q ^ 2 := by
    rw [abs_of_pos (one_div_pos.mpr hlam_pos)]
    have hinv : 1 / growthRate q ≤ 1 / 2 := by rw [div_le_div_iff₀ hlam_pos (by norm_num)]; linarith
    calc (1 / growthRate q) * |b - (1 - 1 / growthRate q)|
        ≤ (1 / 2) * (8 / growthRate q ^ 2) := mul_le_mul hinv hb (abs_nonneg _) (by norm_num)
      _ = 4 / growthRate q ^ 2 := by ring
  have htri : |a * b - 1 / growthRate q| ≤
      |a - 1 / growthRate q| * |b| + |1 / growthRate q| * |b - (1 - 1 / growthRate q)| +
        |1 / growthRate q ^ 2| := by
    rw [hid]
    have h1 := abs_sub ((a - 1 / growthRate q) * b +
      (1 / growthRate q) * (b - (1 - 1 / growthRate q))) (1 / growthRate q ^ 2)
    have h2 := abs_add_le ((a - 1 / growthRate q) * b)
      ((1 / growthRate q) * (b - (1 - 1 / growthRate q)))
    rw [abs_mul, abs_mul] at h2
    linarith
  have ht3 : |1 / growthRate q ^ 2| = 1 / growthRate q ^ 2 :=
    abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hlam_pos))
  have h7_10 : 7 / growthRate q ^ 2 ≤ 10 / growthRate q ^ 2 :=
    div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hsum : 2 / growthRate q ^ 2 + 4 / growthRate q ^ 2 + 1 / growthRate q ^ 2 =
      7 / growthRate q ^ 2 := by ring
  rw [hprod]
  linarith

/-! ### 2. Lipschitz Bounds for `wheelIntegrand` and `muWheel` -/

private lemma wheelIntegrand_den_ge {α p : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    3 / 4 ≤ 1 - p * (1 - p) * (1 - α * p) := by
  have hp1p_nonneg : 0 ≤ p * (1 - p) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have hp1p_le : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hαp_nonneg : 0 ≤ α * p := mul_nonneg hα.1 hp.1
  have hαp_le : α * p ≤ 1 := by nlinarith [hα.1, hα.2, hp.1, hp.2]
  nlinarith

/-- Uniform Lipschitz bound on `[0, 1]` for the one-ring wheel integrand $c(p; \alpha)$: for
$\alpha_1, \alpha_2, p \in [0, 1]$,
$|c(p; \alpha_1) - c(p; \alpha_2)| \le 4 |\alpha_1 - \alpha_2|$. -/
theorem abs_wheelIntegrand_sub_le {α₁ α₂ p : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |wheelIntegrand α₁ p - wheelIntegrand α₂ p| ≤ 4 * |α₁ - α₂| := by
  have hd1_ge := wheelIntegrand_den_ge hα₁ hp
  have hd2_ge := wheelIntegrand_den_ge hα₂ hp
  have hd1_pos : 0 < 1 - p * (1 - p) * (1 - α₁ * p) := by linarith
  have hd2_pos : 0 < 1 - p * (1 - p) * (1 - α₂ * p) := by linarith
  have hprod_ge : 9 / 16 ≤
      (1 - p * (1 - p) * (1 - α₁ * p)) * (1 - p * (1 - p) * (1 - α₂ * p)) := by nlinarith
  have hprod_pos : 0 < (1 - p * (1 - p) * (1 - α₁ * p)) * (1 - p * (1 - p) * (1 - α₂ * p)) :=
    mul_pos hd1_pos hd2_pos
  have hid :
      wheelIntegrand α₁ p - wheelIntegrand α₂ p =
        -((1 - p) ^ 3 * p * (α₁ - α₂)) /
          ((1 - p * (1 - p) * (1 - α₁ * p)) * (1 - p * (1 - p) * (1 - α₂ * p))) := by
    rw [wheelIntegrand_apply, wheelIntegrand_apply,
      div_sub_div _ _ hd1_pos.ne' hd2_pos.ne',
      div_eq_div_iff (mul_ne_zero hd1_pos.ne' hd2_pos.ne') hprod_pos.ne']
    ring
  have h1p₀ : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hpoly_nonneg : 0 ≤ (1 - p) ^ 3 * p := mul_nonneg (pow_nonneg h1p₀ 3) hp.1
  have hpoly_le : (1 - p) ^ 3 * p ≤ 1 := by
    have hpow_le : (1 - p) ^ 3 ≤ 1 := pow_le_one₀ h1p₀ (by linarith [hp.1])
    nlinarith [hp.1, hp.2]
  rw [hid, abs_div, abs_neg, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos, abs_mul,
    abs_of_nonneg hpoly_nonneg]
  nlinarith [abs_nonneg (α₁ - α₂)]

private lemma intervalIntegrable_wheelIntegrand {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (wheelIntegrand α) volume 0 1 := by
  have hcont : ContinuousOn (wheelIntegrand α) (Set.Icc 0 1) := by
    have hfun : wheelIntegrand α =
        fun p ↦ (1 - p) ^ 3 * (1 - α * p) / (1 - p * (1 - p) * (1 - α * p)) :=
      funext (wheelIntegrand_apply α)
    rw [hfun]
    intro p hp
    refine ContinuousAt.continuousWithinAt (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
    linarith [wheelIntegrand_den_ge hα hp]
  exact hcont.intervalIntegrable_of_Icc zero_le_one

/-- Global Lipschitz bound at $\alpha = 0$ for the integrated wheel density
$\mu_{\mathrm{wheel}}(\alpha)$: for $\alpha \in [0, 1]$,
$|\mu_{\mathrm{wheel}}(\alpha) - \mu_{\mathrm{wheel}}(0)| \le 4 \alpha$. -/
theorem abs_muWheel_sub_muWheel_zero_le {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    |muWheel α - muWheel 0| ≤ 4 * α := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hint_α := intervalIntegrable_wheelIntegrand hα
  have hint_0 := intervalIntegrable_wheelIntegrand h0
  rw [muWheel_apply, muWheel_apply, ← intervalIntegral.integral_sub hint_α hint_0]
  calc |∫ p in (0 : ℝ)..1, (wheelIntegrand α p - wheelIntegrand 0 p)|
      ≤ ∫ p in (0 : ℝ)..1, |wheelIntegrand α p - wheelIntegrand 0 p| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _p in (0 : ℝ)..1, (4 * α) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hint_α.sub hint_0).abs intervalIntegrable_const fun p hp ↦ ?_
        simpa [sub_zero, abs_of_nonneg hα.1] using abs_wheelIntegrand_sub_le hα h0 hp
    _ = 4 * α := by simp

/-! ### 3. Bridging Effective Rim Probability and Finite-`r` Wheel Bounds -/

/-- Effective rim connectivity probability $p_{\mathrm{eff}, M}(p) = p + (1 - p)\beta_M(p)$
using the finite outer-ring bridging gadget of half-width `M`. -/
@[expose]
noncomputable def effGadgetRimProb (M : ℕ) (p : ℝ) : ℝ :=
  p + (1 - p) * bridgingGadgetProb M p

@[simp]
theorem effGadgetRimProb_apply (M : ℕ) (p : ℝ) :
    effGadgetRimProb M p = p + (1 - p) * bridgingGadgetProb M p := by
  rfl

private lemma oneSideBridgeProb_eq_geom_sum_aux (M : ℕ) (p : ℝ) :
    oneSideBridgeProb M p = p * ∑ j ∈ Finset.range (M + 1), (p * (1 - p)) ^ j := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hprev : (∑ L ∈ Finset.range k, (1 - p) * p ^ L * (1 - (1 - p) ^ (L + 1))) =
        oneSideBridgeProb k p - p ^ k * (1 - (1 - p) ^ (k + 1)) := by
      rw [oneSideBridgeProb_apply]; ring
    rw [oneSideBridgeProb_apply, Finset.sum_range_succ, hprev,
      Finset.sum_range_succ (fun j ↦ (p * (1 - p)) ^ j) (k + 1), mul_add, ← ih, mul_pow]
    ring

private lemma geom_sum_range_mul_aux (x : ℝ) (m : ℕ) :
    (1 - x) * (∑ j ∈ Finset.range m, x ^ j) = 1 - x ^ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma quad_den_pos_aux (p : ℝ) : 0 < 1 - p + p ^ 2 := by
  nlinarith [sq_nonneg (p - 1 / 2)]

/-- Upper bound `oneSideBridgeProb M p ≤ p * (2 - p)` for `p ∈ [0, 1]`. -/
theorem oneSideBridgeProb_le_mul_two_sub (M : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    oneSideBridgeProb M p ≤ p * (2 - p) := by
  have h1p₀ : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hden_pos : 0 < 1 - p + p ^ 2 := quad_den_pos_aux p
  have hsum_le : ∑ j ∈ Finset.range (M + 1), (p * (1 - p)) ^ j ≤ 1 / (1 - p + p ^ 2) := by
    rw [le_div_iff₀ hden_pos, mul_comm, show 1 - p + p ^ 2 = 1 - p * (1 - p) by ring,
      geom_sum_range_mul_aux]
    linarith [pow_nonneg (mul_nonneg hp.1 h1p₀) (M + 1)]
  have hdiv_le : p / (1 - p + p ^ 2) ≤ p * (2 - p) := by
    rw [div_le_iff₀ hden_pos]
    have hfac : p * (2 - p) * (1 - p + p ^ 2) - p = p * (1 - p) ^ 3 := by ring
    linarith [mul_nonneg hp.1 (pow_nonneg h1p₀ 3)]
  rw [oneSideBridgeProb_eq_geom_sum_aux]
  calc p * ∑ j ∈ Finset.range (M + 1), (p * (1 - p)) ^ j
      ≤ p * (1 / (1 - p + p ^ 2)) := mul_le_mul_of_nonneg_left hsum_le hp.1
    _ = p / (1 - p + p ^ 2) := by ring
    _ ≤ p * (2 - p) := hdiv_le

/-- For `p ∈ [0, 1]`, `oneSideBridgeProb M p ∈ [0, 1]`. -/
theorem oneSideBridgeProb_mem_Icc (M : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    oneSideBridgeProb M p ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [oneSideBridgeProb_eq_geom_sum_aux]
    exact mul_nonneg hp.1 (Finset.sum_nonneg fun j _ ↦
      pow_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2)) j)
  · exact (oneSideBridgeProb_le_mul_two_sub M hp).trans (by nlinarith [sq_nonneg (1 - p)])

/-- For `p ∈ [0, 1]`, `bridgingGadgetProb M p ∈ [0, 1]`. -/
theorem bridgingGadgetProb_mem_Icc (M : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    bridgingGadgetProb M p ∈ Set.Icc (0 : ℝ) 1 := by
  have hside := oneSideBridgeProb_mem_Icc M hp
  rw [bridgingGadgetProb_eq]
  exact ⟨sq_nonneg _, by nlinarith [hside.1, hside.2]⟩

/-- For `p ∈ [0, 1]`, `effGadgetRimProb M p ∈ [0, 1]`. -/
theorem effGadgetRimProb_mem_Icc (M : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    effGadgetRimProb M p ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hbg₀, hbg₁⟩ := bridgingGadgetProb_mem_Icc M hp
  have h1p₀ : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  rw [effGadgetRimProb_apply]
  exact ⟨add_nonneg hp.1 (mul_nonneg h1p₀ hbg₀), by nlinarith [hp.1]⟩

/-- For `p ∈ [0, 1]`, `effRimProb p ∈ [0, 1]`. -/
theorem effRimProb_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    effRimProb p ∈ Set.Icc (0 : ℝ) 1 := by
  have h1p₀ : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hden_pos : 0 < 1 - p + p ^ 2 := quad_den_pos_aux p
  have hdiv : 0 ≤ p / (1 - p + p ^ 2) ∧ p / (1 - p + p ^ 2) ≤ 1 :=
    ⟨div_nonneg hp.1 hden_pos.le, (div_le_one hden_pos).mpr (by nlinarith [sq_nonneg (1 - p)])⟩
  have hsq : (p / (1 - p + p ^ 2)) ^ 2 ≤ 1 := by nlinarith [hdiv.1, hdiv.2]
  rw [effRimProb_apply, bridgingProb_apply]
  exact ⟨add_nonneg hp.1 (mul_nonneg h1p₀ (sq_nonneg _)), by nlinarith [h1p₀, hsq]⟩

private lemma mul_one_sub_le_four_fifths {p β : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hβ_le : β ≤ (p * (2 - p)) ^ 2) :
    (p + (1 - p) * β) * (1 - p) ≤ 4 / 5 := by
  set t : ℝ := 1 - p
  have ht₀ : 0 ≤ t := sub_nonneg.mpr hp.2
  have ht₁ : t ≤ 1 := by dsimp [t]; linarith [hp.1]
  have hpoly : (p + (1 - p) * β) * (1 - p) ≤ t - 2 * t ^ 4 + t ^ 6 := by
    calc (p + (1 - p) * β) * (1 - p)
        ≤ (p + (1 - p) * (p * (2 - p)) ^ 2) * (1 - p) := by gcongr
      _ = t - 2 * t ^ 4 + t ^ 6 := by dsimp [t]; ring
  by_cases ht45 : t ≤ 4 / 5
  · have ht46 : t ^ 6 ≤ t ^ 4 := by nlinarith [sq_nonneg (t ^ 2), show t ^ 2 ≤ 1 by nlinarith]
    linarith [show 0 ≤ t ^ 4 by positivity]
  · have hge : 4 / 5 ≤ t := le_of_not_ge ht45
    have ht4_ge : (4 / 5 : ℝ) ^ 4 ≤ t ^ 4 := by
      nlinarith [show (4 / 5 : ℝ) ^ 2 ≤ t ^ 2 by nlinarith]
    have hfac : t ^ 4 * (2 - t ^ 2) ≥ (4 / 5 : ℝ) ^ 4 := by
      nlinarith [show 1 ≤ 2 - t ^ 2 by nlinarith]
    have hid : t - 2 * t ^ 4 + t ^ 6 = t - t ^ 4 * (2 - t ^ 2) := by ring
    linarith

/-- Uniform contraction bound `effGadgetRimProb M p * (1 - p) ≤ 4 / 5` for all `M : ℕ` and
`p ∈ [0, 1]`. -/
theorem effGadgetRimProb_mul_one_sub_le (M : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    effGadgetRimProb M p * (1 - p) ≤ 4 / 5 := by
  rw [effGadgetRimProb_apply, bridgingGadgetProb_eq]
  have hside := oneSideBridgeProb_mem_Icc M hp
  have hle := oneSideBridgeProb_le_mul_two_sub M hp
  exact mul_one_sub_le_four_fifths hp (by nlinarith [hside.1])

/-- Uniform contraction bound `effRimProb p * (1 - p) ≤ 4 / 5` for all `p ∈ [0, 1]`. -/
theorem effRimProb_mul_one_sub_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    effRimProb p * (1 - p) ≤ 4 / 5 := by
  rw [effRimProb_apply, bridgingProb_apply]
  have hden_pos : 0 < 1 - p + p ^ 2 := quad_den_pos_aux p
  have h1p₀ : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hdiv_le : p / (1 - p + p ^ 2) ≤ p * (2 - p) := by
    rw [div_le_iff₀ hden_pos]
    have hfac : p * (2 - p) * (1 - p + p ^ 2) - p = p * (1 - p) ^ 3 := by ring
    linarith [mul_nonneg hp.1 (pow_nonneg h1p₀ 3)]
  exact mul_one_sub_le_four_fifths hp (by nlinarith [div_nonneg hp.1 hden_pos.le])

/-- Explicit geometric error bound between finite-gadget and infinite-gadget effective rim
probabilities for `p ∈ [0, 1)`:
`|effGadgetRimProb M p - effRimProb p| ≤ 2 * (1 - p) * p ^ M`. -/
theorem abs_effGadgetRimProb_sub_effRimProb_le (M : ℕ) {p : ℝ}
    (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    |effGadgetRimProb M p - effRimProb p| ≤ 2 * (1 - p) * p ^ M := by
  have h1p₀ : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
  have hbg := abs_bridgingGadgetProb_sub_bridgingProb_le M hp
  rw [effGadgetRimProb_apply, effRimProb_apply,
    show p + (1 - p) * bridgingGadgetProb M p - (p + (1 - p) * bridgingProb p) =
      (1 - p) * (bridgingGadgetProb M p - bridgingProb p) by ring,
    abs_mul, abs_of_nonneg h1p₀]
  calc (1 - p) * |bridgingGadgetProb M p - bridgingProb p|
      ≤ (1 - p) * (2 * p ^ M) := mul_le_mul_of_nonneg_left hbg h1p₀
    _ = 2 * (1 - p) * p ^ M := by ring

private lemma expectedWheelComponents_succ_div_aux (m : ℕ) (q s : ℝ) (h : 1 - q * s ≠ 0) :
    expectedWheelComponents (m + 1) q s / ((m + 1 : ℕ) : ℝ) =
      ((1 - q) ^ 2 * s + (1 - q) * (1 - s) * (q * s) ^ (m + 1)) / (1 - q * s) +
        (q * s) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsum : (∑ k ∈ Finset.Icc 1 m, (1 - q) ^ 2 * q ^ (k - 1) * s ^ k) =
      (1 - q) ^ 2 * s * (∑ j ∈ Finset.range m, (q * s) ^ j) := by
    have hbij : ∑ k ∈ Finset.Icc 1 m, (1 - q) ^ 2 * q ^ (k - 1) * s ^ k =
        ∑ j ∈ Finset.range m, (1 - q) ^ 2 * q ^ j * s ^ (j + 1) := by
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hk; omega))
        (fun k₁ hk₁ k₂ hk₂ _ ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩, by omega⟩)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega])
    rw [hbij, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [expectedWheelComponents_apply, Nat.add_sub_cancel, hsum]
  have halg : (1 - q * s) * ((1 - q) ^ 2 * s * (∑ j ∈ Finset.range m, (q * s) ^ j) +
        (1 - q) * q ^ m * s ^ (m + 1)) =
      (1 - q) ^ 2 * s + (1 - q) * (1 - s) * (q * s) ^ (m + 1) := by
    calc (1 - q * s) * ((1 - q) ^ 2 * s * (∑ j ∈ Finset.range m, (q * s) ^ j) +
            (1 - q) * q ^ m * s ^ (m + 1))
        = (1 - q) ^ 2 * s * ((1 - q * s) * (∑ j ∈ Finset.range m, (q * s) ^ j)) +
            (1 - q * s) * (1 - q) * q ^ m * s ^ (m + 1) := by ring
      _ = (1 - q) ^ 2 * s * (1 - (q * s) ^ m) +
            (1 - q * s) * (1 - q) * q ^ m * s ^ (m + 1) := by rw [geom_sum_range_mul_aux]
      _ = (1 - q) ^ 2 * s + (1 - q) * (1 - s) * (q * s) ^ (m + 1) := by ring
  field_simp [hm1, h]
  linear_combination ((m + 1 : ℕ) : ℝ) * halg

private lemma abs_expectedWheelComponents_div_sub_limit {r : ℕ} (hr : 1 ≤ r) {q s : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hqs : q * s ≤ 4 / 5) :
    |expectedWheelComponents r q s / (r : ℝ) - (1 - q) ^ 2 * s / (1 - q * s)| ≤
      5 * (4 / 5 : ℝ) ^ (r - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hden_ge : 1 / 5 ≤ 1 - q * s := by linarith
  have hden_pos : 0 < 1 - q * s := by linarith
  have hqs_nonneg : 0 ≤ q * s := mul_nonneg hq.1 hs.1
  have h1q : 0 ≤ 1 - q ∧ 1 - q ≤ 1 := ⟨sub_nonneg.mpr hq.2, by linarith [hq.1]⟩
  have h1s : 0 ≤ 1 - s ∧ 1 - s ≤ 1 := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
  have hpow_le : (q * s) ^ (m + 1) ≤ (4 / 5 : ℝ) ^ (m + 1) :=
    pow_le_pow_left₀ hqs_nonneg hqs (m + 1)
  have hrew : expectedWheelComponents (m + 1) q s / ((m + 1 : ℕ) : ℝ) -
        (1 - q) ^ 2 * s / (1 - q * s) =
      (1 - q) * (1 - s) * (q * s) ^ (m + 1) / (1 - q * s) +
        (q * s) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
    rw [expectedWheelComponents_succ_div_aux m q s hden_pos.ne']; ring
  have hnonneg : 0 ≤ (1 - q) * (1 - s) * (q * s) ^ (m + 1) / (1 - q * s) +
      (q * s) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) :=
    add_nonneg (div_nonneg (mul_nonneg (mul_nonneg h1q.1 h1s.1) (pow_nonneg hqs_nonneg _))
      hden_pos.le) (div_nonneg (pow_nonneg hqs_nonneg _) (by positivity))
  have ht1 : (1 - q) * (1 - s) * (q * s) ^ (m + 1) / (1 - q * s) ≤
      5 * (4 / 5 : ℝ) ^ (m + 1) := by
    have hnum_le : (1 - q) * (1 - s) * (q * s) ^ (m + 1) ≤ (4 / 5 : ℝ) ^ (m + 1) := by
      have h1qs : (1 - q) * (1 - s) ≤ 1 := by nlinarith
      nlinarith [pow_nonneg hqs_nonneg (m + 1)]
    calc (1 - q) * (1 - s) * (q * s) ^ (m + 1) / (1 - q * s)
        ≤ (4 / 5 : ℝ) ^ (m + 1) / (1 / 5) :=
          div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
      _ = 5 * (4 / 5 : ℝ) ^ (m + 1) := by ring
  have ht2 : (q * s) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) ≤ (4 / 5 : ℝ) ^ (m + 1) :=
    (div_le_div₀ (by positivity) hpow_le zero_lt_one
      (by exact_mod_cast (by omega : 1 ≤ m + 1))).trans_eq (div_one _)
  rw [hrew, abs_of_nonneg hnonneg, Nat.succ_sub_one]
  calc (1 - q) * (1 - s) * (q * s) ^ (m + 1) / (1 - q * s) +
        (q * s) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)
      ≤ 5 * (4 / 5 : ℝ) ^ (m + 1) + (4 / 5 : ℝ) ^ (m + 1) := add_le_add ht1 ht2
    _ = (24 / 5 : ℝ) * (4 / 5 : ℝ) ^ m := by rw [pow_succ]; ring
    _ ≤ 5 * (4 / 5 : ℝ) ^ m := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private lemma wheelLimit_lipschitz {s q₁ q₂ : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1)
    (h1 : q₁ * s < 1) (h2 : q₂ * s < 1) :
    |(1 - q₁) ^ 2 * s / (1 - q₁ * s) - (1 - q₂) ^ 2 * s / (1 - q₂ * s)| ≤ |q₁ - q₂| := by
  have hd1 : 0 < 1 - q₁ * s := sub_pos.mpr h1
  have hd2 : 0 < 1 - q₂ * s := sub_pos.mpr h2
  have hnum_le : (1 - s) ^ 2 ≤ (1 - q₁ * s) * (1 - q₂ * s) := by
    rw [sq]
    exact mul_le_mul (by nlinarith [hs.1, hq₁.2]) (by nlinarith [hs.1, hq₂.2])
      (sub_nonneg.mpr hs.2) hd1.le
  have hfrac_nonneg : 0 ≤ (1 - s) ^ 2 / ((1 - q₁ * s) * (1 - q₂ * s)) :=
    div_nonneg (sq_nonneg _) (mul_pos hd1 hd2).le
  have hfrac_le : (1 - s) ^ 2 / ((1 - q₁ * s) * (1 - q₂ * s)) ≤ 1 :=
    (div_le_one (mul_pos hd1 hd2)).mpr hnum_le
  have hfac_abs : |(1 - s) ^ 2 / ((1 - q₁ * s) * (1 - q₂ * s)) - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hid :
      (1 - q₁) ^ 2 * s / (1 - q₁ * s) - (1 - q₂) ^ 2 * s / (1 - q₂ * s) =
        (q₁ - q₂) * ((1 - s) ^ 2 / ((1 - q₁ * s) * (1 - q₂ * s)) - 1) := by
    have h12 : (1 - q₁ * s) * (1 - q₂ * s) ≠ 0 := mul_ne_zero hd1.ne' hd2.ne'
    calc (1 - q₁) ^ 2 * s / (1 - q₁ * s) - (1 - q₂) ^ 2 * s / (1 - q₂ * s)
        = ((1 - q₁) ^ 2 * s * (1 - q₂ * s) - (1 - q₁ * s) * ((1 - q₂) ^ 2 * s)) /
            ((1 - q₁ * s) * (1 - q₂ * s)) := div_sub_div _ _ hd1.ne' hd2.ne'
      _ = (q₁ - q₂) * ((1 - s) ^ 2 - (1 - q₁ * s) * (1 - q₂ * s)) /
            ((1 - q₁ * s) * (1 - q₂ * s)) := by congr 1; ring
      _ = (q₁ - q₂) * ((1 - s) ^ 2 / ((1 - q₁ * s) * (1 - q₂ * s)) - 1) := by
            rw [mul_div_assoc, sub_div, div_self h12]
  rw [hid, abs_mul]
  exact (mul_le_mul_of_nonneg_left hfac_abs (abs_nonneg _)).trans_eq (mul_one _)

/-- Quantitative perturbation bound for finite-`r` wheel component expectations: for `r ≥ 3`, `s
∈ [0, 1]`, and `rim₁, rim₂ ∈ [0, 1]` with `rim₁ * s ≤ 4 / 5`
and `rim₂ * s ≤ 4 / 5`,
`|expectedWheelComponents r rim₁ s / r - expectedWheelComponents r rim₂ s / r| ≤`
`30 * |rim₁ - rim₂| + 20 * (4 / 5) ^ (r - 1)`. -/
theorem abs_expectedWheelComponents_div_sub_le {r : ℕ} (hr : 3 ≤ r) {s rim₁ rim₂ : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hrim₁ : rim₁ ∈ Set.Icc (0 : ℝ) 1) (hrim₂ : rim₂ ∈ Set.Icc (0 : ℝ) 1)
    (hprod₁ : rim₁ * s ≤ 4 / 5) (hprod₂ : rim₂ * s ≤ 4 / 5) :
    |expectedWheelComponents r rim₁ s / (r : ℝ) -
        expectedWheelComponents r rim₂ s / (r : ℝ)| ≤
      30 * |rim₁ - rim₂| + 20 * (4 / 5 : ℝ) ^ (r - 1) := by
  have hb₁ := abs_expectedWheelComponents_div_sub_limit (by omega : 1 ≤ r) hrim₁ hs hprod₁
  have hb₂ := abs_expectedWheelComponents_div_sub_limit (by omega : 1 ≤ r) hrim₂ hs hprod₂
  have hlip := wheelLimit_lipschitz hs hrim₁ hrim₂ (by linarith) (by linarith)
  have h1 := abs_sub_le (expectedWheelComponents r rim₁ s / (r : ℝ))
    ((1 - rim₁) ^ 2 * s / (1 - rim₁ * s)) (expectedWheelComponents r rim₂ s / (r : ℝ))
  have h2 := abs_sub_le ((1 - rim₁) ^ 2 * s / (1 - rim₁ * s))
    ((1 - rim₂) ^ 2 * s / (1 - rim₂ * s)) (expectedWheelComponents r rim₂ s / (r : ℝ))
  rw [abs_sub_comm ((1 - rim₂) ^ 2 * s / (1 - rim₂ * s))] at h2
  have hpow_nonneg : 0 ≤ (4 / 5 : ℝ) ^ (r - 1) := by positivity
  linarith [abs_nonneg (rim₁ - rim₂)]

/-- Geometric convergence rate of the finite-`r` effective-rim wheel model to `cEff p`: for `r ≥
3` and `p ∈ [0, 1]`,
`|expectedWheelComponents r (effRimProb p) (1 - p) / r - cEff p| ≤ 10 * (4 / 5) ^ (r - 1)`. -/
theorem abs_expectedWheelComponents_cEff_div_le {r : ℕ} (hr : 3 ≤ r) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |expectedWheelComponents r (effRimProb p) (1 - p) / (r : ℝ) - cEff p| ≤
      10 * (4 / 5 : ℝ) ^ (r - 1) := by
  have hs : 1 - p ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp.2, by linarith [hp.1]⟩
  have hb := abs_expectedWheelComponents_div_sub_limit (by omega : 1 ≤ r)
    (effRimProb_mem_Icc hp) hs (effRimProb_mul_one_sub_le hp)
  rw [← cEff_apply] at hb
  linarith [show (0 : ℝ) ≤ (4 / 5 : ℝ) ^ (r - 1) by positivity]

private lemma continuousOn_cEff_Icc : ContinuousOn cEff (Set.Icc (0 : ℝ) 1) := by
  have hcont_eff : Continuous effRimProb := by
    have hfun : effRimProb = fun p ↦ p + (1 - p) * (p / (1 - p + p ^ 2)) ^ 2 := by
      ext p; rw [effRimProb_apply, bridgingProb_apply]
    rw [hfun]
    refine continuous_id.add ((continuous_const.sub continuous_id).mul ?_)
    exact (Continuous.div continuous_id (by fun_prop) fun p ↦ (quad_den_pos_aux p).ne').pow 2
  rw [show cEff = fun p ↦ (1 - effRimProb p) ^ 2 * (1 - p) / (1 - effRimProb p * (1 - p)) from
    funext cEff_apply]
  intro p hp
  refine ContinuousAt.continuousWithinAt
    (ContinuousAt.div ?_ ?_ (by linarith [effRimProb_mul_one_sub_le hp]))
  · exact (((continuous_const.sub hcont_eff).pow 2).mul
      (continuous_const.sub continuous_id)).continuousAt
  · exact (continuous_const.sub (hcont_eff.mul (continuous_const.sub continuous_id))).continuousAt

private lemma intervalIntegrable_expectedWheelComponents_effGadget (M r : ℕ) :
    IntervalIntegrable
      (fun p : ℝ ↦ expectedWheelComponents r (effGadgetRimProb M p) (1 - p) / (r : ℝ))
      volume 0 1 := by
  have hcont_side : Continuous (oneSideBridgeProb M) := by
    rw [show oneSideBridgeProb M = fun p ↦
        ∑ L ∈ Finset.range M, (1 - p) * p ^ L * (1 - (1 - p) ^ (L + 1)) +
          p ^ M * (1 - (1 - p) ^ (M + 1)) from funext (oneSideBridgeProb_apply M)]
    fun_prop
  have hcont_eff : Continuous (effGadgetRimProb M) := by
    rw [show effGadgetRimProb M = fun p ↦ p + (1 - p) * (oneSideBridgeProb M p) ^ 2 from
      funext fun p ↦ by rw [effGadgetRimProb_apply, bridgingGadgetProb_eq]]
    fun_prop
  have hcont_wheel : Continuous
      (fun p : ℝ ↦ expectedWheelComponents r (effGadgetRimProb M p) (1 - p) / (r : ℝ)) := by
    rw [show (fun p : ℝ ↦ expectedWheelComponents r (effGadgetRimProb M p) (1 - p) / (r : ℝ)) =
        fun p ↦ ((r : ℝ) *
          (∑ k ∈ Finset.Icc 1 (r - 1),
            (1 - effGadgetRimProb M p) ^ 2 * (effGadgetRimProb M p) ^ (k - 1) * (1 - p) ^ k) +
          (r : ℝ) * (1 - effGadgetRimProb M p) *
            (effGadgetRimProb M p) ^ (r - 1) * (1 - p) ^ r +
          (effGadgetRimProb M p) ^ r * (1 - p) ^ r) / (r : ℝ) from
      funext fun p ↦ by rw [expectedWheelComponents_apply]]
    fun_prop
  exact hcont_wheel.intervalIntegrable 0 1

/-- Integrated approximation of $\mu_{\mathrm{wheel}}(0) - B_1$ by the finite-`M` bridging
gadget in the finite-`r` wheel model: for all `M : ℕ` and
`r ≥ 3`,
$$\left|\int_0^1 \frac{\mathrm{expectedWheelComponents}(r, p_{\mathrm{eff}, M}(p), 1 - p)}{r}\,dp
  - (\mu_{\mathrm{wheel}}(0) - B_1)\right| \le
  \frac{60}{M + 1} + 20 \left(\frac{4}{5}\right)^{r - 1}.$$ -/
theorem abs_integral_expectedWheelComponents_effGadget_sub_le (M : ℕ) {r : ℕ} (hr : 3 ≤ r) :
    |(∫ p in (0 : ℝ)..1,
        expectedWheelComponents r (effGadgetRimProb M p) (1 - p) / (r : ℝ)) -
        (muWheel 0 - bridgeCorrectionB1)| ≤
      60 / (M + 1 : ℝ) + 20 * (4 / 5 : ℝ) ^ (r - 1) := by
  have hint_w : IntervalIntegrable (wheelIntegrand 0) volume 0 1 :=
    intervalIntegrable_wheelIntegrand ⟨le_rfl, zero_le_one⟩
  have hint_c : IntervalIntegrable cEff volume 0 1 :=
    continuousOn_cEff_Icc.intervalIntegrable_of_Icc zero_le_one
  have hsub_eq : muWheel 0 - bridgeCorrectionB1 = ∫ p in (0 : ℝ)..1, cEff p := by
    rw [muWheel_apply, bridgeCorrectionB1_apply,
      ← intervalIntegral.integral_sub hint_w (hint_w.sub hint_c)]
    exact intervalIntegral.integral_congr fun p _ ↦ by ring
  have hint_g := intervalIntegrable_expectedWheelComponents_effGadget M r
  have hpt : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      |expectedWheelComponents r (effGadgetRimProb M p) (1 - p) / (r : ℝ) - cEff p| ≤
        60 * p ^ M + 20 * (4 / 5 : ℝ) ^ (r - 1) := by
    intro p hp
    have hs : 1 - p ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp.2, by linarith [hp.1]⟩
    have hgm := effGadgetRimProb_mem_Icc M hp
    have hem := effRimProb_mem_Icc hp
    have hgp := effGadgetRimProb_mul_one_sub_le M hp
    have hep := effRimProb_mul_one_sub_le hp
    have hrem := abs_expectedWheelComponents_div_sub_limit (by omega : 1 ≤ r) hgm hs hgp
    have hlip := wheelLimit_lipschitz hs hgm hem (by linarith) (by linarith)
    rw [← cEff_apply] at hlip
    have hdiff_rim : |effGadgetRimProb M p - effRimProb p| ≤ 2 * p ^ M := by
      rcases eq_or_lt_of_le hp.2 with rfl | hp1
      · simp [effGadgetRimProb_apply, effRimProb_apply]
      · have h1p_le : 1 - p ≤ 1 := by linarith [hp.1]
        have hbg := abs_effGadgetRimProb_sub_effRimProb_le M ⟨hp.1, hp1⟩
        have hpow_nonneg : 0 ≤ p ^ M := pow_nonneg hp.1 M
        nlinarith
    have htri := abs_sub_le (expectedWheelComponents r (effGadgetRimProb M p) (1 - p) / (r : ℝ))
      ((1 - effGadgetRimProb M p) ^ 2 * (1 - p) / (1 - effGadgetRimProb M p * (1 - p))) (cEff p)
    have hpow_nonneg : 0 ≤ p ^ M := pow_nonneg hp.1 M
    have hrpow_nonneg : 0 ≤ (4 / 5 : ℝ) ^ (r - 1) := by positivity
    linarith
  have hint_pow : IntervalIntegrable (fun p : ℝ ↦ p ^ M) volume 0 1 :=
    (continuous_pow M).intervalIntegrable 0 1
  have hint_rhs :
      IntervalIntegrable (fun p : ℝ ↦ 60 * p ^ M + 20 * (4 / 5 : ℝ) ^ (r - 1)) volume 0 1 :=
    (hint_pow.const_mul 60).add intervalIntegrable_const
  have hint_rhs_eq :
      ∫ p in (0 : ℝ)..1, (60 * p ^ M + 20 * (4 / 5 : ℝ) ^ (r - 1)) =
        60 / (M + 1 : ℝ) + 20 * (4 / 5 : ℝ) ^ (r - 1) := by
    rw [intervalIntegral.integral_add (hint_pow.const_mul 60) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero M)]
    simp only [sub_zero, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hsub_eq, ← intervalIntegral.integral_sub hint_g hint_c]
  calc |∫ p in (0 : ℝ)..1,
          (expectedWheelComponents r (effGadgetRimProb M p) (1 - p) / (r : ℝ) - cEff p)|
      ≤ ∫ p in (0 : ℝ)..1,
          |expectedWheelComponents r (effGadgetRimProb M p) (1 - p) / (r : ℝ) - cEff p| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ p in (0 : ℝ)..1, (60 * p ^ M + 20 * (4 / 5 : ℝ) ^ (r - 1)) :=
        intervalIntegral.integral_mono_on zero_le_one (hint_g.sub hint_c).abs hint_rhs hpt
    _ = 60 / (M + 1 : ℝ) + 20 * (4 / 5 : ℝ) ^ (r - 1) := hint_rhs_eq

end Papers.arxiv_2609_30347
