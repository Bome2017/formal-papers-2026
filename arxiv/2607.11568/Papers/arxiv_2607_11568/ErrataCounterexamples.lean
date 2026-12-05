module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Bernhard Heim, Markus
   Neuhauser, Błażej Żmija, "Submultiplicative Polynomials in Combinatorics", arXiv:2607.11568,
   https://arxiv.org/abs/2607.11568. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11568.BoundedSigmaCriterion
public import Papers.arxiv_2607_11568.DivisorAndPartitionApplications

/-!
# Source Discrepancy Witnesses, Repairs, and Intended-Domain Non-Vacuity

This module provides compiling witnesses, counterexamples, and sharp repairs for the three
compiled-source statement discrepancies identified in Krystian Gajdzica, Bernhard Heim,
Markus Neuhauser, and Błażej Żmija, *Submultiplicative Polynomials in Combinatorics*
(`arXiv:2607.11568`), together with joint intended-domain non-vacuity and sharpness witnesses for
the main submultiplicativity theorems (`thm:main` and `thm:main 2`).

## Main declarations

- **Bryan--Fulman index shift (Section 4.1, line 643)**:
  - `Combinatorics.errata_bryan_fulman_shift_counterexample`: concrete mismatches at
    `(\ell, n) = (1, 2)` and `(\ell, n) = (2, 2)`.
  - `Combinatorics.errata_bryan_fulman_shift_repaired`: sharp identity
    `#C_{\ell, n} / n! = P_n^{\lambda_{\ell - 1}}(1)` for all `1 \le \ell` and `n : \mathbb{N}`.
- **Strict power-sum integral bound at `n = 1` (Section 4.1, line 670)**:
  - `Combinatorics.errata_sigma_strict_at_one_counterexample`: equality at `n = 1` for every
    `2 \le d`, refuting strict `<`.
  - `Combinatorics.errata_sigma_integral_bound_repaired`: non-strict integral upper bound for
    `2 \le d` and `1 \le n` with strict inequality for `2 \le n`, alongside
    `sigma_le_pow_succ` and `sigma_lt_pow_succ`.
- **Fixed-`n` vs. global equality for `P_n^g(x) = P_n^{\psi_0}(x)` (Section 2.1, Lemma 2.3)**:
  - `Combinatorics.errata_lemma_psi_zero_fixed_n_counterexample`: explicit sequence satisfying
    `g 1 = 1`, `1 \le g k`, and `P_n^g(x) = P_n^{\psi_0}(x)` at fixed `1 \le n`, `0 < x`, with
    `g (n + 1) = 2 \ne \psi_0 (n + 1)`.
  - `Combinatorics.errata_lemma_psi_zero_repaired_prefix`: fixed-`n` characterization on
    `1 \le k \le n`.
  - `Combinatorics.errata_lemma_psi_zero_repaired_global`: global characterization across all
    `1 \le n`.
- **Joint intended-domain non-vacuity and sharpness witnesses**:
  - `Combinatorics.intended_domain_joint_witness_theorem_main`: concrete inhabitation of all
    hypotheses of Theorem 1.1 (`thm:main`) on `\sigma_1`, `\sigma_2`, `\lambda_2`, `\psi_1`, and
    `\hat{\sigma}`, together with explicit evaluation inequalities.
  - `Combinatorics.intended_domain_joint_witness_theorem_main_two`: concrete inhabitation of
    Theorem 1.2 (`thm:main 2`) and Remark 1.3 on `kRegularWeight 2` and `kRegularWeight 3` for
    `3`-colored regular partitions, plus a bounded-sigma sharpness witness violating condition
    `(1.4)` while remaining submultiplicative for `4 \le x`.

## Source correspondence

`GHNZ_09072026.tex`:

- Section 1, Theorem 1.1 (`\label{thm:main}`, lines 193–204):
  `Combinatorics.intended_domain_joint_witness_theorem_main`.
- Section 1, Theorem 1.2 (`\label{thm:main 2}`, Eq. `\eqref{condition3}`, lines 207–227) and
  Remark 1.3 (lines 229–241):
  `Combinatorics.intended_domain_joint_witness_theorem_main_two`.
- Section 2.1, Lemma 2.3 (`\label{Lemma: P_n^g>f_{g_1,n}}`, lines 313–320):
  `Combinatorics.errata_lemma_psi_zero_fixed_n_counterexample`,
  `Combinatorics.errata_lemma_psi_zero_repaired_prefix`,
  `Combinatorics.errata_lemma_psi_zero_repaired_global`.
- Section 4.1 (lines 636–643):
  `Combinatorics.errata_bryan_fulman_shift_counterexample`,
  `Combinatorics.errata_bryan_fulman_shift_repaired`.
- Section 4.1 (lines 667–676):
  `Combinatorics.errata_sigma_strict_at_one_counterexample`,
  `Combinatorics.errata_sigma_integral_bound_repaired`.

-/

public section

open Finset Polynomial
open scoped Nat

namespace Papers.«arxiv_2607_11568»

open Combinatorics

/-! ### Erratum 1: Bryan--Fulman Index Shift (Section 4.1, line 643) -/

section BryanFulmanShift

/-- Concrete counterexamples at `(\ell, n) = (1, 2)` and `(\ell, n) = (2, 2)` to the unshifted
Bryan--Fulman identity `P_n^{\lambda_\ell}(1) = #C_{\ell, n} / n!`:
`#C_{1, 2} / 2! = 1 \ne 2 = P_2^{\lambda_1}(1)` and
`#C_{2, 2} / 2! = 2 \ne 4 = P_2^{\lambda_2}(1)`. -/
theorem errata_bryan_fulman_shift_counterexample :
    ((#(commutingPermTuples 1 2) : ℝ) / ((2 : ℕ)! : ℝ) = 1 ∧
      (darcaisPoly (fun j ↦ (iteratedDivisorSum 1 j : ℝ)) 2).eval 1 = 2 ∧
      (#(commutingPermTuples 1 2) : ℝ) / ((2 : ℕ)! : ℝ) ≠
        (darcaisPoly (fun j ↦ (iteratedDivisorSum 1 j : ℝ)) 2).eval 1) ∧
    ((#(commutingPermTuples 2 2) : ℝ) / ((2 : ℕ)! : ℝ) = 2 ∧
      (darcaisPoly (fun j ↦ (iteratedDivisorSum 2 j : ℝ)) 2).eval 1 = 4 ∧
      (#(commutingPermTuples 2 2) : ℝ) / ((2 : ℕ)! : ℝ) ≠
        (darcaisPoly (fun j ↦ (iteratedDivisorSum 2 j : ℝ)) 2).eval 1) := by
  refine ⟨card_commutingPermTuples_one_two_div_factorial_ne_darcaisPoly_one, ?_⟩
  have hc2 : (#(commutingPermTuples 2 2) : ℝ) / ((2 : ℕ)! : ℝ) = 2 := by
    rw [card_commutingPermTuples_two_two]
    norm_num [Nat.factorial]
  have hp2 : (darcaisPoly (fun j ↦ (iteratedDivisorSum 2 j : ℝ)) 2).eval 1 = 4 := by
    rw [darcaisPoly_two]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eq_ratCast, mul_one, one_pow,
      iteratedDivisorSum_one_right, iteratedDivisorSum_two_right]
    norm_num
  refine ⟨hc2, hp2, ?_⟩
  rw [hc2, hp2]
  norm_num

/-- Sharp Bryan--Fulman identity for commuting permutation tuples: for all `1 \le \ell` and
`n : \mathbb{N}`, `#(commutingPermTuples \ell n) / n! = P_n^{\lambda_{\ell - 1}}(1)`. -/
theorem errata_bryan_fulman_shift_repaired {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    (#(commutingPermTuples ℓ n) : ℝ) / (n ! : ℝ) =
      (darcaisPoly (fun j ↦ (iteratedDivisorSum (ℓ - 1) j : ℝ)) n).eval 1 :=
  card_commutingPermTuples_div_factorial_eq_darcaisPoly hℓ n

end BryanFulmanShift

/-! ### Erratum 2: Strict Integral Bound on `\sigma_d` at `n = 1` (Section 4.1, line 670) -/

section SigmaIntegralBound

/-- Counterexample at `n = 1` for every `2 \le d` to the strict inequality
`\frac{n}{d - 1}(d n^{d - 1} - 1) < n^{d + 1}`: both the integral bound and `\sigma_d(1)` equal
`1 = 1^{d + 1}`. -/
theorem errata_sigma_strict_at_one_counterexample {d : ℕ} (hd : 2 ≤ d) :
    ((1 : ℝ) / ((d : ℝ) - 1)) * ((d : ℝ) * (1 : ℝ) ^ (d - 1) - 1) = (1 : ℝ) ^ (d + 1) ∧
    ¬ (((1 : ℝ) / ((d : ℝ) - 1)) * ((d : ℝ) * (1 : ℝ) ^ (d - 1) - 1) < (1 : ℝ) ^ (d + 1)) ∧
    (ArithmeticFunction.sigma d 1 : ℝ) = (1 : ℝ) ^ (d + 1) ∧
    ¬ ((ArithmeticFunction.sigma d 1 : ℝ) < (1 : ℝ) ^ (d + 1)) := by
  have hd_ne : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hbound : ((1 : ℝ) / ((d : ℝ) - 1)) * ((d : ℝ) * (1 : ℝ) ^ (d - 1) - 1) =
      (1 : ℝ) ^ (d + 1) := by
    rw [one_pow, one_pow, mul_one, one_div, inv_mul_cancel₀ hd_ne]
  have hsig : (ArithmeticFunction.sigma d 1 : ℝ) = (1 : ℝ) ^ (d + 1) := by
    simp
  refine ⟨hbound, ?_, hsig, ?_⟩
  · rw [hbound]
    exact lt_irrefl _
  · rw [hsig]
    exact lt_irrefl _

private lemma sum_Icc_two_sub_inv_pow_telescope (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 2 n, ((((j : ℝ) - 1) ^ r)⁻¹ - ((j : ℝ) ^ r)⁻¹) =
      1 - ((n : ℝ) ^ r)⁻¹ := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    push_cast
    ring

private lemma pow_sub_pred_pow_ge (j : ℝ) (hj : 1 ≤ j) (r : ℕ) :
    ((r + 1 : ℕ) : ℝ) * (j - 1) ^ r ≤ j ^ (r + 1) - (j - 1) ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hid : j ^ (k + 2) - (j - 1) ^ (k + 2) =
        j * (j ^ (k + 1) - (j - 1) ^ (k + 1)) + (j - 1) ^ (k + 1) := by ring
    have hmul : (j - 1) * (((k + 1 : ℕ) : ℝ) * (j - 1) ^ k) ≤
        j * (j ^ (k + 1) - (j - 1) ^ (k + 1)) :=
      mul_le_mul (by linarith) ih (by positivity) (by positivity)
    have hcalc : ((k + 2 : ℕ) : ℝ) * (j - 1) ^ (k + 1) =
        (j - 1) * (((k + 1 : ℕ) : ℝ) * (j - 1) ^ k) + (j - 1) ^ (k + 1) := by
      rw [pow_succ']
      push_cast
      ring
    linarith [hid, hmul, hcalc]

private lemma sigma_real_le_integral_bound {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (ArithmeticFunction.sigma d n : ℝ) ≤
      ((n : ℝ) / ((d : ℝ) - 1)) * ((d : ℝ) * (n : ℝ) ^ (d - 1) - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hd_gt : (1 : ℝ) < ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < r + 2)
  have hd_sub_pos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) - 1 := sub_pos.mpr hd_gt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [sigma_eq_mul_sum_divisors_inv_pow]
  have h1mem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hsub : n.divisors.erase 1 ⊆ Finset.Icc 2 n := fun j hj ↦ by
    rw [Finset.mem_erase] at hj
    exact Finset.mem_Icc.mpr ⟨by have := Nat.pos_of_mem_divisors hj.2; omega, Nat.divisor_le hj.2⟩
  have hsum_split : ∑ j ∈ n.divisors, ((j : ℝ) ^ (r + 2))⁻¹ ≤
      1 + ∑ j ∈ Finset.Icc 2 n, ((j : ℝ) ^ (r + 2))⁻¹ := by
    rw [← Finset.add_sum_erase _ _ h1mem]
    simp only [Nat.cast_one, one_pow, inv_one, add_le_add_iff_left]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hterm_le : ∀ j ∈ Finset.Icc 2 n,
      (((r + 2 : ℕ) : ℝ) - 1) * ((j : ℝ) ^ (r + 2))⁻¹ ≤
        (((j : ℝ) - 1) ^ (r + 1))⁻¹ - ((j : ℝ) ^ (r + 1))⁻¹ := by
    intro j hj
    have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
    have hj_pos : (0 : ℝ) < j := by linarith
    have hpow_diff :
        (((r + 2 : ℕ) : ℝ) - 1) * ((j : ℝ) - 1) ^ r ≤
          (j : ℝ) ^ (r + 1) - ((j : ℝ) - 1) ^ (r + 1) := by
      have hdr : (((r + 2 : ℕ) : ℝ) - 1) = ((r + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hdr]
      exact pow_sub_pred_pow_ge (j : ℝ) (by linarith) r
    have hden_pos : (0 : ℝ) < ((j : ℝ) - 1) ^ (r + 1) * (j : ℝ) ^ (r + 1) := by positivity
    have hj_le : (j : ℝ) - 1 ≤ (j : ℝ) := by linarith
    have hj_pow_le : ((j : ℝ) - 1) * (j : ℝ) ^ (r + 1) ≤ (j : ℝ) ^ (r + 2) := by
      rw [pow_succ (j : ℝ) (r + 1), mul_comm _ (j : ℝ)]
      exact mul_le_mul_of_nonneg_right hj_le (pow_nonneg hj_pos.le (r + 1))
    have hdiff_eq : (((j : ℝ) - 1) ^ (r + 1))⁻¹ - ((j : ℝ) ^ (r + 1))⁻¹ =
        ((j : ℝ) ^ (r + 1) - ((j : ℝ) - 1) ^ (r + 1)) /
          (((j : ℝ) - 1) ^ (r + 1) * (j : ℝ) ^ (r + 1)) := by
      field_simp [hj1_pos.ne', hj_pos.ne']
    rw [hdiff_eq, le_div_iff₀ hden_pos]
    calc (((r + 2 : ℕ) : ℝ) - 1) * ((j : ℝ) ^ (r + 2))⁻¹ *
          (((j : ℝ) - 1) ^ (r + 1) * (j : ℝ) ^ (r + 1))
        = (((r + 2 : ℕ) : ℝ) - 1) * ((j : ℝ) - 1) ^ r *
            (((j : ℝ) - 1) * (j : ℝ) ^ (r + 1) * ((j : ℝ) ^ (r + 2))⁻¹) := by
          rw [pow_succ']
          ring
      _ ≤ (((r + 2 : ℕ) : ℝ) - 1) * ((j : ℝ) - 1) ^ r *
            ((j : ℝ) ^ (r + 2) * ((j : ℝ) ^ (r + 2))⁻¹) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hj_pow_le (by positivity)) (by positivity)
      _ = (((r + 2 : ℕ) : ℝ) - 1) * ((j : ℝ) - 1) ^ r := by
          rw [mul_inv_cancel₀ (pow_ne_zero (r + 2) hj_pos.ne'), mul_one]
      _ ≤ (j : ℝ) ^ (r + 1) - ((j : ℝ) - 1) ^ (r + 1) := hpow_diff
  have hsum_scaled : (((r + 2 : ℕ) : ℝ) - 1) * ∑ j ∈ Finset.Icc 2 n, ((j : ℝ) ^ (r + 2))⁻¹ ≤
      1 - ((n : ℝ) ^ (r + 1))⁻¹ := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hterm_le).trans_eq (sum_Icc_two_sub_inv_pow_telescope (r + 1) hn)
  have hsum_le : ∑ j ∈ Finset.Icc 2 n, ((j : ℝ) ^ (r + 2))⁻¹ ≤
      (1 - ((n : ℝ) ^ (r + 1))⁻¹) / (((r + 2 : ℕ) : ℝ) - 1) :=
    (le_div_iff₀ hd_sub_pos).mpr (by linarith [hsum_scaled])
  have hrhs_eq :
      (n : ℝ) ^ (r + 2) * (1 + (1 - ((n : ℝ) ^ (r + 1))⁻¹) / (((r + 2 : ℕ) : ℝ) - 1)) =
      ((n : ℝ) / (((r + 2 : ℕ) : ℝ) - 1)) * (((r + 2 : ℕ) : ℝ) * (n : ℝ) ^ (r + 1) - 1) := by
    have hn_pow_ne : (n : ℝ) ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) hn_pos.ne'
    rw [pow_succ]
    field_simp [hd_sub_pos.ne', hn_pow_ne]
    ring
  have hsub_eq : r + 2 - 1 = r + 1 := by omega
  rw [hsub_eq]
  calc (n : ℝ) ^ (r + 2) * ∑ j ∈ n.divisors, ((j : ℝ) ^ (r + 2))⁻¹
      ≤ (n : ℝ) ^ (r + 2) * (1 + ∑ j ∈ Finset.Icc 2 n, ((j : ℝ) ^ (r + 2))⁻¹) :=
        mul_le_mul_of_nonneg_left hsum_split (by positivity)
    _ ≤ (n : ℝ) ^ (r + 2) * (1 + (1 - ((n : ℝ) ^ (r + 1))⁻¹) / (((r + 2 : ℕ) : ℝ) - 1)) := by
        gcongr
    _ = ((n : ℝ) / (((r + 2 : ℕ) : ℝ) - 1)) * (((r + 2 : ℕ) : ℝ) * (n : ℝ) ^ (r + 1) - 1) :=
        hrhs_eq

/-- Sharp integral and power-sum divisor bounds: for `2 \le d` and `1 \le n`,
`\sigma_d(n) \le \frac{n}{d - 1}(d n^{d - 1} - 1) \le n^{d + 1}`, with strict inequality on both
the integral bound and `\sigma_d(n) < n^{d + 1}` whenever `2 \le n`. -/
theorem errata_sigma_integral_bound_repaired {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    ((ArithmeticFunction.sigma d n : ℝ) ≤
        ((n : ℝ) / ((d : ℝ) - 1)) * ((d : ℝ) * (n : ℝ) ^ (d - 1) - 1) ∧
      ((n : ℝ) / ((d : ℝ) - 1)) * ((d : ℝ) * (n : ℝ) ^ (d - 1) - 1) ≤ (n : ℝ) ^ (d + 1) ∧
      ArithmeticFunction.sigma d n ≤ n ^ (d + 1)) ∧
    (2 ≤ n →
      ((n : ℝ) / ((d : ℝ) - 1)) * ((d : ℝ) * (n : ℝ) ^ (d - 1) - 1) < (n : ℝ) ^ (d + 1) ∧
      ArithmeticFunction.sigma d n < n ^ (d + 1)) := by
  have hd_gt : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.mpr hd_gt
  have hdiff_id : ((d : ℝ) - 1) * ((n : ℝ) ^ (d + 1) -
      ((n : ℝ) / ((d : ℝ) - 1)) * ((d : ℝ) * (n : ℝ) ^ (d - 1) - 1)) =
      (n : ℝ) * ((n : ℝ) ^ (d - 1) * (((d : ℝ) - 1) * (n : ℝ) - (d : ℝ)) + 1) := by
    have hpow_split : (n : ℝ) ^ d = (n : ℝ) * (n : ℝ) ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
    field_simp [hd_sub_pos.ne']
    rw [pow_succ', hpow_split]
    ring
  have hlt_aux : ∀ m : ℕ, 2 ≤ m →
      ((m : ℝ) / ((d : ℝ) - 1)) * ((d : ℝ) * (m : ℝ) ^ (d - 1) - 1) < (m : ℝ) ^ (d + 1) := by
    intro m hm
    have hdiff_m : ((d : ℝ) - 1) * ((m : ℝ) ^ (d + 1) -
        ((m : ℝ) / ((d : ℝ) - 1)) * ((d : ℝ) * (m : ℝ) ^ (d - 1) - 1)) =
        (m : ℝ) * ((m : ℝ) ^ (d - 1) * (((d : ℝ) - 1) * (m : ℝ) - (d : ℝ)) + 1) := by
      have hpow_split : (m : ℝ) ^ d = (m : ℝ) * (m : ℝ) ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
      field_simp [hd_sub_pos.ne']
      rw [pow_succ', hpow_split]
      ring
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hlin : 0 ≤ ((d : ℝ) - 1) * (m : ℝ) - (d : ℝ) := by nlinarith
    have hpos_rhs :
        0 < (m : ℝ) * ((m : ℝ) ^ (d - 1) * (((d : ℝ) - 1) * (m : ℝ) - (d : ℝ)) + 1) := by
      have h1 : 0 ≤ (m : ℝ) ^ (d - 1) * (((d : ℝ) - 1) * (m : ℝ) - (d : ℝ)) := by positivity
      positivity
    rw [← hdiff_m] at hpos_rhs
    have hsub_pos : 0 < (m : ℝ) ^ (d + 1) -
        ((m : ℝ) / ((d : ℝ) - 1)) * ((d : ℝ) * (m : ℝ) ^ (d - 1) - 1) :=
      (mul_pos_iff_of_pos_left hd_sub_pos).mp hpos_rhs
    linarith
  have hle_integral : ((n : ℝ) / ((d : ℝ) - 1)) * ((d : ℝ) * (n : ℝ) ^ (d - 1) - 1) ≤
      (n : ℝ) ^ (d + 1) := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simpa using (errata_sigma_strict_at_one_counterexample hd).1.le
    · exact (hlt_aux n hn2).le
  refine ⟨⟨sigma_real_le_integral_bound hd hn, hle_integral,
    sigma_le_pow_succ (by omega : 1 ≤ d) hn⟩, fun hn2 ↦ ?_⟩
  exact ⟨hlt_aux n hn2, sigma_lt_pow_succ hd hn2⟩

end SigmaIntegralBound

/-! ### Erratum 3: Fixed-`n` vs. Global Equality in Lemma 2.3 (Section 2.1, line 318) -/

section LemmaPsiZeroEquality

/-- Counterexample for any `1 \le n` and `0 < x` showing fixed-`n` equality
`P_n^g(x) = P_n^{\psi_0}(x)` does not imply global equality `g = \psi_0`:
`g(k) = if k = n + 1 then 2 else 1` satisfies `g(1) = 1`, `1 \le g(k)` for all `k \ge 1`, and
`P_n^g(x) = P_n^{\psi_0}(x)`, yet `g(n + 1) = 2 \ne \psi_0(n + 1)`. -/
theorem errata_lemma_psi_zero_fixed_n_counterexample {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : 0 < x) :
    let g : ℕ → ℝ := fun k ↦ if k = n + 1 then (2 : ℝ) else 1
    g 1 = 1 ∧ (∀ k : ℕ, 1 ≤ k → 1 ≤ g k) ∧
      (darcaisPoly g n).eval x = (darcaisPoly (psiSeq 0 : ℕ → ℝ) n).eval x ∧
      g (n + 1) = 2 ∧ g (n + 1) ≠ psiSeq 0 (n + 1) := by
  intro g
  have hg1 : g 1 = 1 := ite_eq_right (by omega)
  have hg_ge : ∀ k : ℕ, 1 ≤ k → 1 ≤ g k := fun k _ ↦ by
    dsimp only [g]
    split_ifs <;> norm_num
  have heq : (darcaisPoly g n).eval x = (darcaisPoly (psiSeq 0 : ℕ → ℝ) n).eval x :=
    (eval_darcaisPoly_eq_psiSeq_zero_iff hn (fun k hk ↦ hg_ge k (Finset.mem_Icc.mp hk).1) hx).mpr
      fun k hk ↦ ite_eq_right (by have := (Finset.mem_Icc.mp hk).2; omega)
  have hg_succ : g (n + 1) = 2 := ite_eq_left rfl
  refine ⟨hg1, hg_ge, heq, hg_succ, ?_⟩
  rw [hg_succ, psiSeq_zero]
  norm_num

/-- Sharp fixed-`n` equality characterization: for `1 \le n`, `0 < x`, and `1 \le g(k)` on
`k \ge 1`, `P_n^{\psi_0}(x) \le P_n^g(x)` with equality if and only if `g(k) = 1` for all
`k \in [1, n]`. -/
theorem errata_lemma_psi_zero_repaired_prefix {g : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hg : ∀ k : ℕ, 1 ≤ k → 1 ≤ g k) {x : ℝ} (hx : 0 < x) :
    (darcaisPoly (psiSeq 0 : ℕ → ℝ) n).eval x ≤ (darcaisPoly g n).eval x ∧
      ((darcaisPoly g n).eval x = (darcaisPoly (psiSeq 0 : ℕ → ℝ) n).eval x ↔
        ∀ k ∈ Finset.Icc 1 n, g k = 1) :=
  ⟨darcaisPoly_psiSeq_zero_le (fun k hk ↦ hg k (Finset.mem_Icc.mp hk).1) hx,
    eval_darcaisPoly_eq_psiSeq_zero_iff hn (fun k hk ↦ hg k (Finset.mem_Icc.mp hk).1) hx⟩

/-- Global equality characterization: for `0 < x` and `1 \le g(k)` on `k \ge 1`,
`P_n^g(x) = P_n^{\psi_0}(x)` holds for all `n \ge 1` if and only if `g(k) = 1` for all `k \ge 1`. -/
theorem errata_lemma_psi_zero_repaired_global {g : ℕ → ℝ} (hg : ∀ k : ℕ, 1 ≤ k → 1 ≤ g k)
    {x : ℝ} (hx : 0 < x) :
    (∀ n : ℕ, 1 ≤ n →
        (darcaisPoly (psiSeq 0 : ℕ → ℝ) n).eval x ≤ (darcaisPoly g n).eval x) ∧
      ((∀ n : ℕ, 1 ≤ n →
          (darcaisPoly g n).eval x = (darcaisPoly (psiSeq 0 : ℕ → ℝ) n).eval x) ↔
        ∀ k : ℕ, 1 ≤ k → g k = 1) :=
  ⟨fun _ _ ↦ darcaisPoly_psiSeq_zero_le (fun k hk ↦ hg k (Finset.mem_Icc.mp hk).1) hx,
    forall_eval_darcaisPoly_eq_psiSeq_zero_iff hg hx⟩

end LemmaPsiZeroEquality

/-! ### Joint Intended-Domain Non-Vacuity Witnesses (`thm:main` and `thm:main 2`) -/

section NonVacuityWitnesses

private def loopSumNat (t : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => loopSumNat t k + t (k + 1)

private lemma loopSumNat_eq (t : ℕ → ℕ) (n : ℕ) :
    loopSumNat t n = ∑ k ∈ Finset.Icc 1 n, t k := by
  induction n with
  | zero => simp [loopSumNat]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [loopSumNat, ih, hIcc, Finset.sum_insert (by simp), add_comm]

private def dvdSumNat (t : ℕ → ℕ) (n : ℕ) : ℕ :=
  loopSumNat (fun k ↦ if n % k = 0 then t k else 0) n

private lemma dvdSumNat_eq (t : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    dvdSumNat t n = ∑ k ∈ n.divisors, t k := by
  rw [dvdSumNat, loopSumNat_eq, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, ← Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun ⟨_, hk⟩ ↦ ⟨hk, by omega⟩,
    fun ⟨hk, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hk hn, Nat.le_of_dvd hn hk⟩, hk⟩⟩

private def lamNat : ℕ → ℕ → ℕ
  | 0, _ => 1
  | ℓ + 1, n => dvdSumNat (fun k ↦ k * lamNat ℓ k) n

private lemma lamNat_eq (ℓ : ℕ) : ∀ n : ℕ, 1 ≤ n → lamNat ℓ n = iteratedDivisorSum ℓ n := by
  induction ℓ with
  | zero => intro _ _; rw [lamNat, iteratedDivisorSum_zero_left]
  | succ ℓ ih =>
    intro n hn
    rw [lamNat, dvdSumNat_eq _ hn, iteratedDivisorSum_succ]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Nat.pos_of_mem_divisors hk)]

private def halfOverNat (n : ℕ) : ℕ :=
  (2 * dvdSumNat (fun j ↦ j) n -
    if n % 2 = 0 then 2 * dvdSumNat (fun j ↦ j) (n / 2) else 0) / 2

private lemma halfOverNat_eq {n : ℕ} (hn : 1 ≤ n) :
    halfOverNat n = halfOverpartitionDivisorWeight n := by
  have hdvd : n % 2 = 0 ↔ 2 ∣ n := Nat.dvd_iff_mod_eq_zero.symm
  rw [halfOverNat, halfOverpartitionDivisorWeight_def, overpartitionDivisorWeight_def,
    ite_eq_right (by omega : n ≠ 0), dvdSumNat_eq _ hn, ← ArithmeticFunction.sigma_one_apply]
  by_cases h2 : 2 ∣ n
  · have hdiv : 1 ≤ n / 2 := Nat.div_pos (Nat.le_of_dvd hn h2) (by decide)
    rw [ite_eq_left (hdvd.mpr h2), ite_eq_left h2, dvdSumNat_eq _ hdiv,
      ← ArithmeticFunction.sigma_one_apply]
  · rw [ite_eq_right (fun h ↦ h2 (hdvd.mp h)), ite_eq_right h2]

private def scaledDot (f : ℕ → ℕ) (m k : ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: vs => m.descFactorial k * f (k + 1) * v + scaledDot f m (k + 1) vs

private lemma scaledDot_eq (f : ℕ → ℕ) (m k : ℕ) (l : List ℕ) :
    (scaledDot f m k l : ℝ) =
      ∑ i ∈ Finset.range l.length,
        (m.descFactorial (k + i) : ℝ) * (f (k + 1 + i) : ℝ) * (l.getD i 0 : ℝ) := by
  induction l generalizing k with
  | nil => simp [scaledDot]
  | cons v vs ih =>
    rw [scaledDot, Nat.cast_add, ih (k + 1), List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero]
    push_cast
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_assoc k 1 i, add_comm 1 i, ← add_assoc,
      add_assoc (k + 1) 1 i, add_comm 1 i, ← add_assoc]

private def scaledRevList (f : ℕ → ℕ) (x₀ : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | m + 1 =>
    let prev := scaledRevList f x₀ m
    (x₀ * scaledDot f m 0 prev) :: prev

private lemma descFactorial_mul_sub_factorial (m r : ℕ) (hr : r ≤ m) :
    m.descFactorial r * (m - r)! = m ! := by
  have h := Nat.choose_mul_factorial_mul_factorial hr
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  nlinarith

private lemma scaledRevList_spec (f : ℕ → ℕ) (x₀ n : ℕ) :
    (scaledRevList f x₀ n).length = n + 1 ∧
      ∀ i ≤ n, ((scaledRevList f x₀ n).getD i 0 : ℝ) =
        ((n - i)! : ℝ) * (darcaisPoly (fun k ↦ (f k : ℝ)) (n - i)).eval (x₀ : ℝ) := by
  induction n with
  | zero =>
    refine ⟨rfl, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    simp [scaledRevList]
  | succ m ih =>
    obtain ⟨hlen, hget⟩ := ih
    set prev := scaledRevList f x₀ m
    have hhead : ((x₀ * scaledDot f m 0 prev : ℕ) : ℝ) =
        ((m + 1)! : ℝ) * (darcaisPoly (fun k ↦ (f k : ℝ)) (m + 1)).eval (x₀ : ℝ) := by
      rw [Nat.cast_mul, scaledDot_eq, hlen]
      have hfac_succ : ((m + 1)! : ℝ) = ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hinv : ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℚ)⁻¹ : ℝ) = 1 := by
        push_cast
        exact mul_inv_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0)
      have hsum :
          ∑ i ∈ Finset.range (m + 1),
              (m.descFactorial (0 + i) : ℝ) * (f (0 + 1 + i) : ℝ) * (prev.getD i 0 : ℝ) =
            (m ! : ℝ) * ∑ k ∈ Finset.Icc 1 (m + 1),
              (C (f k : ℝ) * darcaisPoly (fun j ↦ (f j : ℝ)) (m + 1 - k)).eval (x₀ : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_Icc.mpr ⟨Nat.succ_pos i, Finset.mem_range.mp hi⟩
        · intro _ _ _ _ h
          omega
        · intro k hk
          obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hfac_id : (m.descFactorial i : ℝ) * ((m - i)! : ℝ) = (m ! : ℝ) := by
            exact_mod_cast descFactorial_mul_sub_factorial m i him
          rw [zero_add, zero_add, add_comm 1 i, hget i him, eval_mul, eval_C,
            show m + 1 - (i + 1) = m - i by omega]
          calc (m.descFactorial i : ℝ) * (f (i + 1) : ℝ) *
                (((m - i)! : ℝ) * (darcaisPoly (fun j ↦ (f j : ℝ)) (m - i)).eval (x₀ : ℝ))
              = ((m.descFactorial i : ℝ) * ((m - i)! : ℝ)) *
                  ((f (i + 1) : ℝ) * (darcaisPoly (fun j ↦ (f j : ℝ)) (m - i)).eval (x₀ : ℝ)) := by
                ring
            _ = (m ! : ℝ) *
                  ((f (i + 1) : ℝ) * (darcaisPoly (fun j ↦ (f j : ℝ)) (m - i)).eval (x₀ : ℝ)) := by
                rw [hfac_id]
      rw [hsum, darcaisPoly_succ, eval_mul, eval_mul, eval_C, eval_X, eval_finsetSum, eq_ratCast,
        hfac_succ]
      push_cast at hinv ⊢
      calc (x₀ : ℝ) * ((m ! : ℝ) * ∑ k ∈ Finset.Icc 1 (m + 1),
              (C (f k : ℝ) * darcaisPoly (fun j ↦ (f j : ℝ)) (m + 1 - k)).eval (x₀ : ℝ))
          = ((m : ℝ) + 1) * (((m : ℝ) + 1)⁻¹) * (m ! : ℝ) * ((x₀ : ℝ) *
              ∑ k ∈ Finset.Icc 1 (m + 1),
                (C (f k : ℝ) * darcaisPoly (fun j ↦ (f j : ℝ)) (m + 1 - k)).eval (x₀ : ℝ)) := by
            rw [hinv, one_mul]; ring
        _ = ((m : ℝ) + 1) * (m ! : ℝ) * (((m : ℝ) + 1)⁻¹ * (x₀ : ℝ) *
              ∑ k ∈ Finset.Icc 1 (m + 1),
                (C (f k : ℝ) * darcaisPoly (fun j ↦ (f j : ℝ)) (m + 1 - k)).eval (x₀ : ℝ)) := by
            ring
    refine ⟨by simp [scaledRevList, prev, hlen], fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      simp only [scaledRevList, List.getD_cons_zero, Nat.sub_zero]
      exact hhead
    | succ j =>
      simp only [scaledRevList, List.getD_cons_succ, Nat.succ_sub_succ]
      exact hget j (by omega)

private lemma scaledRevList_headD_eq (f : ℕ → ℕ) (x₀ n : ℕ) :
    ((scaledRevList f x₀ n).headD 0 : ℝ) =
      ((n ! : ℝ) * (darcaisPoly (fun k ↦ (f k : ℝ)) n).eval (x₀ : ℝ)) := by
  obtain ⟨hlen, hget⟩ := scaledRevList_spec f x₀ n
  have h0 := hget 0 (Nat.zero_le n)
  cases h : scaledRevList f x₀ n with
  | nil => rw [h] at hlen; simp at hlen
  | cons a as => simpa [h] using h0

private def checkStepNat (f : ℕ → ℕ) (n qn : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkStepNat f n qn k && decide (n ! * f (n + (k + 1)) ≤ qn * f (k + 1))

private lemma checkStepNat_spec {f : ℕ → ℕ} {n qn M : ℕ} (h : checkStepNat f n qn M = true) :
    ∀ k : ℕ, 1 ≤ k → k ≤ M → n ! * f (n + k) ≤ qn * f k := by
  induction M with
  | zero => intro k hk1 hk0; omega
  | succ m ih =>
    simp only [checkStepNat, Bool.and_eq_true, decide_eq_true_eq] at h
    intro k hk1 hkm
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact h.2
    · exact ih h.1 k hk1 (by omega)

private def checkPrefixListNat (f : ℕ → ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | 0, _ => true
  | n + 1, qn :: rest => checkStepNat f (n + 1) qn (n + 1) && checkPrefixListNat f n rest

private lemma checkPrefixListNat_spec {f : ℕ → ℕ} {x₀ N : ℕ}
    (h : checkPrefixListNat f N (scaledRevList f x₀ N) = true) :
    ∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ k : ℕ, 1 ≤ k → k ≤ n →
      n ! * f (n + k) ≤ (scaledRevList f x₀ n).headD 0 * f k := by
  induction N with
  | zero => intro n hn1 hn0; omega
  | succ m ih =>
    change checkPrefixListNat f (m + 1)
      ((x₀ * scaledDot f m 0 (scaledRevList f x₀ m)) :: scaledRevList f x₀ m) = true at h
    simp only [checkPrefixListNat, Bool.and_eq_true] at h
    intro n hn1 hnm k hk1 hkn
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · simpa [scaledRevList] using checkStepNat_spec h.1 k hk1 hkn
    · exact ih h.2 n hn1 (by omega) k hk1 hkn

private lemma satisfiesMaxQuotientBound_of_nat_check {g_nat f : ℕ → ℕ} {x₀ N : ℕ}
    (h_eq : ∀ k : ℕ, 1 ≤ k → f k = g_nat k) (h_pos : ∀ k : ℕ, 1 ≤ k → 0 < g_nat k)
    (h_dec : checkPrefixListNat f N (scaledRevList f x₀ N) = true) :
    ∀ n : ℕ, 1 ≤ n → n ≤ N → SatisfiesMaxQuotientBound (fun k ↦ (g_nat k : ℝ)) (x₀ : ℝ) n := by
  have hspec := checkPrefixListNat_spec h_dec
  intro n hn1 hnN
  rw [satisfiesMaxQuotientBound_iff, maxQuotientRatio_le_iff hn1]
  intro k hk
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  have hnat : n ! * f (n + k) ≤ (scaledRevList f x₀ n).headD 0 * f k :=
    hspec n hn1 hnN k hk1 hkn
  have hreal : (n ! : ℝ) * (f (n + k) : ℝ) ≤
      ((scaledRevList f x₀ n).headD 0 : ℝ) * (f k : ℝ) := by
    exact_mod_cast hnat
  rw [scaledRevList_headD_eq, h_eq (n + k) (by omega), h_eq k hk1] at hreal
  have hcongr : darcaisPoly (fun j ↦ (f j : ℝ)) n = darcaisPoly (fun j ↦ (g_nat j : ℝ)) n :=
    darcaisPoly_congr fun j hj ↦ by rw [h_eq j (Finset.mem_Icc.mp hj).1]
  rw [hcongr] at hreal
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hgk_pos : (0 : ℝ) < (g_nat k : ℝ) := Nat.cast_pos.mpr (h_pos k hk1)
  have hmul : (g_nat (n + k) : ℝ) ≤
      (darcaisPoly (fun j ↦ (g_nat j : ℝ)) n).eval (x₀ : ℝ) * (g_nat k : ℝ) :=
    le_of_mul_le_mul_left (by linarith) hfac_pos
  exact (div_le_iff₀ hgk_pos).mpr hmul

private lemma scaledRevList_eval_eq_real {g_nat f : ℕ → ℕ} {x₀ n val : ℕ}
    (h_eq : ∀ k : ℕ, 1 ≤ k → f k = g_nat k)
    (hval : (scaledRevList f x₀ n).headD 0 = n ! * val) :
    (darcaisPoly (fun k ↦ (g_nat k : ℝ)) n).eval (x₀ : ℝ) = (val : ℝ) := by
  have hreal : ((scaledRevList f x₀ n).headD 0 : ℝ) = (n ! : ℝ) * (val : ℝ) := by
    exact_mod_cast hval
  rw [scaledRevList_headD_eq] at hreal
  have hcongr : darcaisPoly (fun k ↦ (f k : ℝ)) n = darcaisPoly (fun k ↦ (g_nat k : ℝ)) n :=
    darcaisPoly_congr fun k hk ↦ by rw [h_eq k (Finset.mem_Icc.mp hk).1]
  rw [hcongr] at hreal
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero) hreal

private lemma sigma_pow_bounds (d : ℕ) (hd : 1 ≤ d) :
    ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ d ≤ (ArithmeticFunction.sigma d n : ℝ) ∧
        (ArithmeticFunction.sigma d n : ℝ) ≤ (n : ℝ) ^ (d + 1) := fun n hn ↦
  ⟨by exact_mod_cast pow_le_sigma hd hn, by exact_mod_cast sigma_le_pow_succ hd hn⟩

/-- Joint intended-domain non-vacuity witness for the consecutive-power submultiplicativity
criterion (`darcaisPoly_submultiplicative_of_pow_bounds`): inhabits all hypotheses (`g 1 = 1`,
`n^\ell \le g(n) \le n^{\ell + 1}`, and `SatisfiesMaxQuotientBound g (g 2) n` for
`1 \le n \le mainSubmultiplicativeCutoff \ell`) simultaneously on `\sigma_1` (`\ell = 1`),
`\sigma_2` (`\ell = 2`), `\lambda_2` (`\ell = 2`), `\psi_1` (`\ell = 1`), and `\hat{\sigma}`
(`\ell = 1`), together with the resulting submultiplicativity conclusions and concrete evaluation
inequalities. -/
theorem intended_domain_joint_witness_theorem_main :
    let gSigma1 : ℕ → ℝ := fun k ↦ (ArithmeticFunction.sigma 1 k : ℝ)
    let gSigma2 : ℕ → ℝ := fun k ↦ (ArithmeticFunction.sigma 2 k : ℝ)
    let gLam2 : ℕ → ℝ := fun k ↦ (iteratedDivisorSum 2 k : ℝ)
    let gPsi1 : ℕ → ℝ := (psiSeq 1 : ℕ → ℝ)
    let gHalfOver : ℕ → ℝ := fun k ↦ (halfOverpartitionDivisorWeight k : ℝ)
    (gSigma1 1 = 1 ∧ (∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 1 ≤ gSigma1 n ∧ gSigma1 n ≤ (n : ℝ) ^ 2) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ mainSubmultiplicativeCutoff 1 →
        SatisfiesMaxQuotientBound gSigma1 (gSigma1 2) n) ∧
      IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly gSigma1 n).eval 3) ∧
      (darcaisPoly gSigma1 4).eval 3 ≤
        (darcaisPoly gSigma1 2).eval 3 * (darcaisPoly gSigma1 2).eval 3) ∧
    (gSigma2 1 = 1 ∧ (∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 ≤ gSigma2 n ∧ gSigma2 n ≤ (n : ℝ) ^ 3) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ mainSubmultiplicativeCutoff 2 →
        SatisfiesMaxQuotientBound gSigma2 (gSigma2 2) n) ∧
      IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly gSigma2 n).eval 5) ∧
      (darcaisPoly gSigma2 2).eval 5 = 25 ∧ (darcaisPoly gSigma2 4).eval 5 = 370 ∧
      (darcaisPoly gSigma2 4).eval 5 ≤
        (darcaisPoly gSigma2 2).eval 5 * (darcaisPoly gSigma2 2).eval 5) ∧
    (gLam2 1 = 1 ∧ (∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 ≤ gLam2 n ∧ gLam2 n ≤ (n : ℝ) ^ 3) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ mainSubmultiplicativeCutoff 2 →
        SatisfiesMaxQuotientBound gLam2 (gLam2 2) n) ∧
      IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly gLam2 n).eval 7) ∧
      (darcaisPoly gLam2 4).eval 7 ≤
        (darcaisPoly gLam2 2).eval 7 * (darcaisPoly gLam2 2).eval 7) ∧
    (gPsi1 1 = 1 ∧ (∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 1 ≤ gPsi1 n ∧ gPsi1 n ≤ (n : ℝ) ^ 2) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ mainSubmultiplicativeCutoff 1 →
        SatisfiesMaxQuotientBound gPsi1 (gPsi1 2) n) ∧
      IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly gPsi1 n).eval 2) ∧
      (darcaisPoly gPsi1 4).eval 2 ≤
        (darcaisPoly gPsi1 2).eval 2 * (darcaisPoly gPsi1 2).eval 2) ∧
    (gHalfOver 1 = 1 ∧ (∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 1 ≤ gHalfOver n ∧ gHalfOver n ≤ (n : ℝ) ^ 2) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ mainSubmultiplicativeCutoff 1 →
        SatisfiesMaxQuotientBound gHalfOver (gHalfOver 2) n) ∧
      IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly gHalfOver n).eval 2) ∧
      (darcaisPoly gHalfOver 4).eval 2 ≤
        (darcaisPoly gHalfOver 2).eval 2 * (darcaisPoly gHalfOver 2).eval 2 ∧
      IsSubmultiplicativeSeq
        (fun n ↦ (darcaisPoly (fun k ↦ (overpartitionDivisorWeight k : ℝ)) n).eval 1)) := by
  intro gSigma1 gSigma2 gLam2 gPsi1 gHalfOver
  have hsig1_eq : ∀ k : ℕ, 1 ≤ k → dvdSumNat (fun j ↦ j ^ 1) k = ArithmeticFunction.sigma 1 k :=
    fun k hk ↦ by rw [dvdSumNat_eq _ hk, ArithmeticFunction.sigma_apply]
  have hsig2_eq : ∀ k : ℕ, 1 ≤ k → dvdSumNat (fun j ↦ j ^ 2) k = ArithmeticFunction.sigma 2 k :=
    fun k hk ↦ by rw [dvdSumNat_eq _ hk, ArithmeticFunction.sigma_apply]
  have hsig1_2 : gSigma1 2 = ((3 : ℕ) : ℝ) := by
    norm_num [gSigma1, show ArithmeticFunction.sigma 1 2 = 3 by decide]
  have hsig1_star : ∀ n : ℕ, 1 ≤ n → n ≤ mainSubmultiplicativeCutoff 1 →
      SatisfiesMaxQuotientBound gSigma1 (gSigma1 2) n := by
    rw [hsig1_2, mainSubmultiplicativeCutoff_one]
    exact satisfiesMaxQuotientBound_of_nat_check hsig1_eq
      (fun k hk ↦ ArithmeticFunction.sigma_pos 1 k (by omega)) (by decide)
  have hsig1_sub : IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly gSigma1 n).eval 3) :=
    darcaisPoly_submultiplicative_of_pow_bounds le_rfl (by simp)
      (sigma_pow_bounds 1 le_rfl) hsig1_star (by rw [hsig1_2]; norm_num : gSigma1 2 ≤ 3)
  have hsig2_2 : gSigma2 2 = ((5 : ℕ) : ℝ) := by
    norm_num [gSigma2, show ArithmeticFunction.sigma 2 2 = 5 by decide]
  have hsig2_star : ∀ n : ℕ, 1 ≤ n → n ≤ mainSubmultiplicativeCutoff 2 →
      SatisfiesMaxQuotientBound gSigma2 (gSigma2 2) n := by
    rw [hsig2_2, mainSubmultiplicativeCutoff_two]
    exact satisfiesMaxQuotientBound_of_nat_check hsig2_eq
      (fun k hk ↦ ArithmeticFunction.sigma_pos 2 k (by omega)) (by decide)
  have hsig2_sub : IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly gSigma2 n).eval 5) :=
    darcaisPoly_submultiplicative_of_pow_bounds (by decide) (by simp)
      (sigma_pow_bounds 2 (by decide)) hsig2_star (by rw [hsig2_2]; norm_num : gSigma2 2 ≤ 5)
  have hsig2_e2 : (darcaisPoly gSigma2 2).eval 5 = 25 :=
    scaledRevList_eval_eq_real hsig2_eq (x₀ := 5) (n := 2) (val := 25) (by decide)
  have hsig2_e4 : (darcaisPoly gSigma2 4).eval 5 = 370 :=
    scaledRevList_eval_eq_real hsig2_eq (x₀ := 5) (n := 4) (val := 370) (by decide)
  have hlam2_2 : gLam2 2 = ((7 : ℕ) : ℝ) := by
    norm_num [gLam2, iteratedDivisorSum_two_right]
  have hlam2_bounds : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 ≤ gLam2 n ∧ gLam2 n ≤ (n : ℝ) ^ 3 :=
    fun n hn ↦ by
      dsimp only [gLam2]
      exact ⟨by exact_mod_cast pow_le_iteratedDivisorSum 2 hn,
        by exact_mod_cast iteratedDivisorSum_le_pow_succ 2 hn⟩
  have hlam2_star : ∀ n : ℕ, 1 ≤ n → n ≤ mainSubmultiplicativeCutoff 2 →
      SatisfiesMaxQuotientBound gLam2 (gLam2 2) n := by
    rw [hlam2_2, mainSubmultiplicativeCutoff_two]
    exact satisfiesMaxQuotientBound_of_nat_check (lamNat_eq 2)
      (fun _ hk ↦ iteratedDivisorSum_pos 2 hk) (by decide)
  have hlam2_sub : IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly gLam2 n).eval 7) :=
    darcaisPoly_submultiplicative_of_pow_bounds (by decide) (by simp [gLam2])
      hlam2_bounds hlam2_star (by rw [hlam2_2]; norm_num : gLam2 2 ≤ 7)
  have hpsi1_2 : gPsi1 2 = ((2 : ℕ) : ℝ) := by simp [gPsi1]
  have hpsi1_star : ∀ n : ℕ, 1 ≤ n → n ≤ mainSubmultiplicativeCutoff 1 →
      SatisfiesMaxQuotientBound gPsi1 (gPsi1 2) n := by
    rw [hpsi1_2, mainSubmultiplicativeCutoff_one]
    intro n hn1 hn8
    have hraw := satisfiesMaxQuotientBound_of_nat_check (g_nat := fun k ↦ k) (f := fun k ↦ k)
      (x₀ := 2) (N := 8) (fun _ _ ↦ rfl) (fun _ hk ↦ hk) (by decide) n hn1 hn8
    rw [satisfiesMaxQuotientBound_iff] at hraw ⊢
    have hcongr_eq : ∀ k ∈ Finset.Icc 1 (2 * n), (k : ℝ) = gPsi1 k := fun k _ ↦ by
      simp [gPsi1]
    rw [← maxQuotientRatio_congr hcongr_eq]
    have hpoly : darcaisPoly (fun k ↦ (k : ℝ)) n = darcaisPoly gPsi1 n :=
      darcaisPoly_congr fun k hk ↦ hcongr_eq k (Finset.Icc_subset_Icc_right (by omega) hk)
    rwa [← hpoly]
  have hpsi1_sub : IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly gPsi1 n).eval 2) :=
    darcaisPoly_psiSeq_submultiplicative 1 (by norm_num)
  have hhalf_2 : gHalfOver 2 = ((2 : ℕ) : ℝ) := by simp [gHalfOver]
  have hhalf_bounds : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 1 ≤ gHalfOver n ∧ gHalfOver n ≤ (n : ℝ) ^ 2 :=
    fun n _ ↦ by
      dsimp only [gHalfOver]
      refine ⟨?_, by exact_mod_cast halfOverpartitionDivisorWeight_le_sq n⟩
      simpa using (by exact_mod_cast le_halfOverpartitionDivisorWeight n :
        (n : ℝ) ≤ (halfOverpartitionDivisorWeight n : ℝ))
  have hhalf_star : ∀ n : ℕ, 1 ≤ n → n ≤ mainSubmultiplicativeCutoff 1 →
      SatisfiesMaxQuotientBound gHalfOver (gHalfOver 2) n := by
    rw [hhalf_2, mainSubmultiplicativeCutoff_one]
    exact satisfiesMaxQuotientBound_of_nat_check (fun _ hn ↦ halfOverNat_eq hn)
      (fun k hk ↦ lt_of_lt_of_le hk (le_halfOverpartitionDivisorWeight k)) (by decide)
  have hhalf_sub : IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly gHalfOver n).eval 2) :=
    darcaisPoly_submultiplicative_of_pow_bounds le_rfl (by simp [gHalfOver])
      hhalf_bounds hhalf_star (by rw [hhalf_2]; norm_num : gHalfOver 2 ≤ 2)
  refine ⟨⟨by simp [gSigma1], sigma_pow_bounds 1 le_rfl, hsig1_star, hsig1_sub,
      (isSubmultiplicativeSeq_iff _).mp hsig1_sub 2 2 (by decide) (by decide)⟩,
    ⟨by simp [gSigma2], sigma_pow_bounds 2 (by decide), hsig2_star, hsig2_sub,
      hsig2_e2, hsig2_e4,
      (isSubmultiplicativeSeq_iff _).mp hsig2_sub 2 2 (by decide) (by decide)⟩,
    ⟨by simp [gLam2], hlam2_bounds, hlam2_star, hlam2_sub,
      (isSubmultiplicativeSeq_iff _).mp hlam2_sub 2 2 (by decide) (by decide)⟩,
    ⟨by simp [gPsi1], fun n hn ↦ by
        dsimp only [gPsi1]
        rw [psiSeq_one]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        exact ⟨by simp, by nlinarith⟩,
      hpsi1_star, hpsi1_sub,
      (isSubmultiplicativeSeq_iff _).mp hpsi1_sub 2 2 (by decide) (by decide)⟩,
    ⟨by simp [gHalfOver], hhalf_bounds, hhalf_star, hhalf_sub,
      (isSubmultiplicativeSeq_iff _).mp hhalf_sub 2 2 (by decide) (by decide),
      darcaisPoly_overpartition_submultiplicative le_rfl⟩⟩

private def kRegNat (k n : ℕ) : ℕ :=
  dvdSumNat (fun j ↦ j) n - if n % k = 0 then k * dvdSumNat (fun j ↦ j) (n / k) else 0

private lemma kRegNat_eq (k : ℕ) (hk : 1 < k) {n : ℕ} (hn : 1 ≤ n) :
    kRegNat k n = kRegularWeight k n := by
  have hdvd : n % k = 0 ↔ k ∣ n := Nat.dvd_iff_mod_eq_zero.symm
  rw [kRegNat, kRegularWeight_def, dvdSumNat_eq _ hn, ← ArithmeticFunction.sigma_one_apply]
  by_cases hkn : k ∣ n
  · have hdiv : 1 ≤ n / k := Nat.div_pos (Nat.le_of_dvd hn hkn) (by omega)
    rw [ite_eq_left (hdvd.mpr hkn), ite_eq_left hkn, dvdSumNat_eq _ hdiv,
      ← ArithmeticFunction.sigma_one_apply]
  · rw [ite_eq_right (fun h ↦ hkn (hdvd.mp h)), ite_eq_right hkn]

/-- Joint intended-domain non-vacuity and sharpness witness for the bounded-sigma
submultiplicativity criteria (`darcaisPoly_submultiplicative_of_le_sigma_ge_three`,
`darcaisPoly_submultiplicative_of_le_sigma_ge_four`, and
`satisfiesSmallSigmaConditions_of_two_ge_two_or`):
- `kRegularWeight 2` satisfies `g(4) \le 6 \land g(6) \le 10` and gives submultiplicativity of
  `2`-regular `3`-colored partitions;
- `kRegularWeight 3` satisfies `2 \le g(2)` and gives submultiplicativity of `3`-regular
  `3`-colored partitions;
- `g_sharp(n) = if n = 4 then 7 else 1` satisfies `1 \le g_sharp(n) \le \sigma_1(n)` everywhere,
  violates `SatisfiesSmallSigmaConditions` and `SatisfiesMaxQuotientBound g_sharp 3 2`, yet remains
  submultiplicative for all `4 \le x`. -/
theorem intended_domain_joint_witness_theorem_main_two :
    let g2 : ℕ → ℝ := fun n ↦ (kRegularWeight 2 n : ℝ)
    let g3 : ℕ → ℝ := fun n ↦ (kRegularWeight 3 n : ℝ)
    let gSharp : ℕ → ℝ := fun n ↦ if n = 4 then (7 : ℝ) else 1
    (g2 1 = 1 ∧
      (∀ n : ℕ, 1 ≤ n → 1 ≤ g2 n ∧ g2 n ≤ (ArithmeticFunction.sigma 1 n : ℝ)) ∧
      (g2 4 ≤ 6 ∧ g2 6 ≤ 10) ∧
      SatisfiesSmallSigmaConditions g2 ∧
      IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly g2 n).eval 3) ∧
      IsSubmultiplicativeSeq
        (fun n ↦ (Fintype.card (ColoredPartition (fun m ↦ if 2 ∣ m then 0 else 3) n) : ℝ)) ∧
      (darcaisPoly g2 2).eval 3 = 6 ∧ (darcaisPoly g2 4).eval 3 = 24 ∧
      Fintype.card (ColoredPartition (fun m ↦ if 2 ∣ m then 0 else 3) 4) ≤
        Fintype.card (ColoredPartition (fun m ↦ if 2 ∣ m then 0 else 3) 2) *
          Fintype.card (ColoredPartition (fun m ↦ if 2 ∣ m then 0 else 3) 2)) ∧
    (g3 1 = 1 ∧
      (∀ n : ℕ, 1 ≤ n → 1 ≤ g3 n ∧ g3 n ≤ (ArithmeticFunction.sigma 1 n : ℝ)) ∧
      2 ≤ g3 2 ∧
      SatisfiesSmallSigmaConditions g3 ∧
      IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly g3 n).eval 3) ∧
      IsSubmultiplicativeSeq
        (fun n ↦ (Fintype.card (ColoredPartition (fun m ↦ if 3 ∣ m then 0 else 3) n) : ℝ)) ∧
      (darcaisPoly g3 2).eval 3 = 9 ∧ (darcaisPoly g3 4).eval 3 = 42 ∧
      Fintype.card (ColoredPartition (fun m ↦ if 3 ∣ m then 0 else 3) 4) ≤
        Fintype.card (ColoredPartition (fun m ↦ if 3 ∣ m then 0 else 3) 2) *
          Fintype.card (ColoredPartition (fun m ↦ if 3 ∣ m then 0 else 3) 2)) ∧
    (gSharp 1 = 1 ∧
      (∀ n : ℕ, 1 ≤ n → 1 ≤ gSharp n ∧ gSharp n ≤ (ArithmeticFunction.sigma 1 n : ℝ)) ∧
      ¬ SatisfiesSmallSigmaConditions gSharp ∧
      ¬ SatisfiesMaxQuotientBound gSharp 3 2 ∧
      (∀ x : ℝ, 4 ≤ x → IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly gSharp n).eval x)) ∧
      (darcaisPoly gSharp 4).eval 4 ≤
        (darcaisPoly gSharp 2).eval 4 * (darcaisPoly gSharp 2).eval 4) := by
  intro g2 g3 gSharp
  have hg2_bounds : ∀ n : ℕ, 1 ≤ n → 1 ≤ g2 n ∧ g2 n ≤ (ArithmeticFunction.sigma 1 n : ℝ) :=
    fun n hn ↦ by
      dsimp only [g2]
      exact ⟨by exact_mod_cast one_le_kRegularWeight (by decide : 1 < 2) hn,
        by exact_mod_cast kRegularWeight_le_sigma 2 n⟩
  have hg2_small : g2 4 ≤ 6 ∧ g2 6 ≤ 10 := by
    dsimp only [g2]
    exact ⟨by exact_mod_cast (by decide : kRegularWeight 2 4 ≤ 6),
      by exact_mod_cast (by decide : kRegularWeight 2 6 ≤ 10)⟩
  have hg2_cond : SatisfiesSmallSigmaConditions g2 :=
    satisfiesSmallSigmaConditions_of_two_ge_two_or hg2_bounds (Or.inr hg2_small)
  have hg2_e2 : (darcaisPoly g2 2).eval 3 = 6 :=
    scaledRevList_eval_eq_real (fun _ hn ↦ kRegNat_eq 2 (by decide) hn)
      (x₀ := 3) (n := 2) (val := 6) (by decide)
  have hg2_e4 : (darcaisPoly g2 4).eval 3 = 24 :=
    scaledRevList_eval_eq_real (fun _ hn ↦ kRegNat_eq 2 (by decide) hn)
      (x₀ := 3) (n := 4) (val := 24) (by decide)
  have hg2_card :
      Fintype.card (ColoredPartition (fun m ↦ if 2 ∣ m then 0 else 3) 4) ≤
        Fintype.card (ColoredPartition (fun m ↦ if 2 ∣ m then 0 else 3) 2) *
          Fintype.card (ColoredPartition (fun m ↦ if 2 ∣ m then 0 else 3) 2) := by
    have h4 : (Fintype.card (ColoredPartition (fun m ↦ if 2 ∣ m then 0 else 3) 4) : ℝ) = 24 := by
      rw [← eval_natCast_darcaisPoly_kRegularWeight_eq_card 2 3 4]
      simpa [g2] using hg2_e4
    have h2 : (Fintype.card (ColoredPartition (fun m ↦ if 2 ∣ m then 0 else 3) 2) : ℝ) = 6 := by
      rw [← eval_natCast_darcaisPoly_kRegularWeight_eq_card 2 3 2]
      simpa [g2] using hg2_e2
    have hreal : (Fintype.card (ColoredPartition (fun m ↦ if 2 ∣ m then 0 else 3) 4) : ℝ) ≤
        (Fintype.card (ColoredPartition (fun m ↦ if 2 ∣ m then 0 else 3) 2) : ℝ) *
          (Fintype.card (ColoredPartition (fun m ↦ if 2 ∣ m then 0 else 3) 2) : ℝ) := by
      rw [h4, h2]
      norm_num
    exact_mod_cast hreal
  have hg3_bounds : ∀ n : ℕ, 1 ≤ n → 1 ≤ g3 n ∧ g3 n ≤ (ArithmeticFunction.sigma 1 n : ℝ) :=
    fun n hn ↦ by
      dsimp only [g3]
      exact ⟨by exact_mod_cast one_le_kRegularWeight (by decide : 1 < 3) hn,
        by exact_mod_cast kRegularWeight_le_sigma 3 n⟩
  have hg3_two : 2 ≤ g3 2 := by
    dsimp only [g3]
    exact_mod_cast (by decide : 2 ≤ kRegularWeight 3 2)
  have hg3_cond : SatisfiesSmallSigmaConditions g3 :=
    satisfiesSmallSigmaConditions_of_two_ge_two_or hg3_bounds (Or.inl hg3_two)
  have hg3_e2 : (darcaisPoly g3 2).eval 3 = 9 :=
    scaledRevList_eval_eq_real (fun _ hn ↦ kRegNat_eq 3 (by decide) hn)
      (x₀ := 3) (n := 2) (val := 9) (by decide)
  have hg3_e4 : (darcaisPoly g3 4).eval 3 = 42 :=
    scaledRevList_eval_eq_real (fun _ hn ↦ kRegNat_eq 3 (by decide) hn)
      (x₀ := 3) (n := 4) (val := 42) (by decide)
  have hg3_card :
      Fintype.card (ColoredPartition (fun m ↦ if 3 ∣ m then 0 else 3) 4) ≤
        Fintype.card (ColoredPartition (fun m ↦ if 3 ∣ m then 0 else 3) 2) *
          Fintype.card (ColoredPartition (fun m ↦ if 3 ∣ m then 0 else 3) 2) := by
    have h4 : (Fintype.card (ColoredPartition (fun m ↦ if 3 ∣ m then 0 else 3) 4) : ℝ) = 42 := by
      rw [← eval_natCast_darcaisPoly_kRegularWeight_eq_card 3 3 4]
      simpa [g3] using hg3_e4
    have h2 : (Fintype.card (ColoredPartition (fun m ↦ if 3 ∣ m then 0 else 3) 2) : ℝ) = 9 := by
      rw [← eval_natCast_darcaisPoly_kRegularWeight_eq_card 3 3 2]
      simpa [g3] using hg3_e2
    have hreal : (Fintype.card (ColoredPartition (fun m ↦ if 3 ∣ m then 0 else 3) 4) : ℝ) ≤
        (Fintype.card (ColoredPartition (fun m ↦ if 3 ∣ m then 0 else 3) 2) : ℝ) *
          (Fintype.card (ColoredPartition (fun m ↦ if 3 ∣ m then 0 else 3) 2) : ℝ) := by
      rw [h4, h2]
      norm_num
    exact_mod_cast hreal
  have hgs1 : gSharp 1 = 1 := ite_eq_right (by decide)
  have hgs_bounds : ∀ n : ℕ, 1 ≤ n →
      1 ≤ gSharp n ∧ gSharp n ≤ (ArithmeticFunction.sigma 1 n : ℝ) := by
    intro n hn
    dsimp only [gSharp]
    split_ifs with h4
    · subst h4
      norm_num [show ArithmeticFunction.sigma 1 4 = 7 by decide]
    · refine ⟨le_rfl, ?_⟩
      have hsig : n ≤ ArithmeticFunction.sigma 1 n := by
        simpa using pow_le_sigma (d := 1) le_rfl hn
      exact_mod_cast hn.trans hsig
  have hgs_not_cond : ¬ SatisfiesSmallSigmaConditions gSharp := by
    rw [satisfiesSmallSigmaConditions_iff]
    rintro ⟨h1, _⟩
    have hg2v : gSharp 2 = 1 := ite_eq_right (by decide)
    have hg4v : gSharp 4 = 7 := ite_eq_left rfl
    rw [hg2v, hg4v] at h1
    linarith
  have hgs_not_star : ¬ SatisfiesMaxQuotientBound gSharp 3 2 := by
    rw [satisfiesMaxQuotientBound_iff]
    intro hle
    have hp2 : (darcaisPoly gSharp 2).eval 3 = 6 := by
      rw [darcaisPoly_two]
      have hg2v : gSharp 2 = 1 := ite_eq_right (by decide)
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eq_ratCast, hgs1, hg2v]
      norm_num
    have hq : gSharp (2 + 2) / gSharp 2 ≤ maxQuotientRatio gSharp 2 :=
      le_maxQuotientRatio (Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩)
    have h7 : gSharp (2 + 2) / gSharp 2 = 7 := by
      have hg2v : gSharp 2 = 1 := ite_eq_right (by decide)
      have hg4v : gSharp 4 = 7 := ite_eq_left rfl
      rw [show (2 + 2 : ℕ) = 4 by rfl, hg4v, hg2v, div_one]
    linarith [hq.trans hle]
  have hgs_ge4 : ∀ x : ℝ, 4 ≤ x → IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly gSharp n).eval x) :=
    fun _ hx ↦ darcaisPoly_submultiplicative_of_le_sigma_ge_four hgs1 hgs_bounds hx
  have hg2_1 : g2 1 = 1 := by
    dsimp only [g2]
    exact_mod_cast kRegularWeight_one (by decide : 1 < 2)
  have hg3_1 : g3 1 = 1 := by
    dsimp only [g3]
    exact_mod_cast kRegularWeight_one (by decide : 1 < 3)
  refine ⟨⟨hg2_1, hg2_bounds, hg2_small, hg2_cond,
      darcaisPoly_submultiplicative_of_le_sigma_ge_three hg2_1 hg2_bounds hg2_cond le_rfl,
      kRegularColoredPartition_submultiplicative (by decide : 1 < 2) le_rfl,
      hg2_e2, hg2_e4, hg2_card⟩,
    ⟨hg3_1, hg3_bounds, hg3_two, hg3_cond,
      darcaisPoly_submultiplicative_of_le_sigma_ge_three hg3_1 hg3_bounds hg3_cond le_rfl,
      kRegularColoredPartition_submultiplicative (by decide : 1 < 3) le_rfl,
      hg3_e2, hg3_e4, hg3_card⟩,
    ⟨hgs1, hgs_bounds, hgs_not_cond, hgs_not_star, hgs_ge4,
      (isSubmultiplicativeSeq_iff _).mp (hgs_ge4 4 le_rfl) 2 2 (by decide) (by decide)⟩⟩

end NonVacuityWitnesses

end Papers.«arxiv_2607_11568»
