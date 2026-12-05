module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongshen Chua, "Some Expressions involving
   Bernoulli, Harmonic, and Stirling Numbers", arXiv:2610.33073 (v1),
   https://arxiv.org/abs/2610.33073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.NumberTheory.Bernoulli
public import Papers.arxiv_2610_33073.MainRecurrence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential Generating Function Identities for Stirling and Bernoulli Numbers

This module formalizes the exponential generating function calculations in Section 3 of Hongshen
Chua, *Some Expressions involving Bernoulli, Harmonic, and Stirling Numbers*
(`arXiv:2610.33073v1`):

- the general Stirling transformation coefficient formula extracting
  $\sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} a_k$ from $g(e^X - 1)$;
- Graham--Knuth--Patashnik Eq. (6.100) (lines 143--145, with the $(-1)^{n-j}$ sign required by the
  paper's $B_1 = -1/2$ convention, together with a compiling counterexample at $(n, j) = (2, 1)$);
- `Lemma 2` (`\label{Th: Lemma 2}`, lines 179--183):
  $\sum_{k=j}^{n} (-1)^{k-j} \genfrac{\{}{\}}{0pt}{}{n}{k} \genfrac{[}{]}{0pt}{}{k}{j} k =
  (-1)^{n-j} \binom{n}{j-1}$ for $1 \le j \le n$;
- the remark identity after `Theorem 3` (line 234):
  $n!\, H_n = \sum_{k=1}^{n} k \genfrac{[}{]}{0pt}{}{n}{k}$ for $n \ge 1$.

## Main declarations

- `Papers.arxiv_2610_33073.factorial_mul_coeff_subst_exp_sub_one`: Stirling transformation
  coefficient extraction for $g(e^X - 1)$.
- `Papers.arxiv_2610_33073.sum_stirlingSecond_mul_signedStirlingFirst_div`: GKP Eq. (6.100)
  over $\mathbb{Q}$ (`\label{Eq: 2}` helper, line 144 repaired).
- `Papers.arxiv_2610_33073.errata_gkp_eq_6_100_sign_at_two_one`: counterexample at
  $(n, j) = (2, 1)$ to the unadjusted $B_1 = -1/2$ sign in line 144.
- `Papers.arxiv_2610_33073.sum_stirlingSecond_mul_signedStirlingFirst_mul_self`: `Lemma 2`
  (`\label{Th: Lemma 2}`, lines 179--183).
- `Papers.arxiv_2610_33073.factorial_mul_harmonic_eq_sum_stirlingFirst`: remark identity
  $n!\, H_n = \sum_{k=1}^{n} k \genfrac{[}{]}{0pt}{}{n}{k}$ (line 234).

## Source correspondence

- `Some_Expressions_involving_Bernoulli,_Harmonic_and_Stirling_Numbers_arXiv.tex`, Section 3.1
  (lines 143--145): `sum_stirlingSecond_mul_signedStirlingFirst_div`,
  `errata_gkp_eq_6_100_sign_at_two_one`.
- `Some_Expressions_involving_Bernoulli,_Harmonic_and_Stirling_Numbers_arXiv.tex`, Section 3.2
  (`\label{Th: Lemma 2}`, lines 179--207): `sum_stirlingSecond_mul_signedStirlingFirst_mul_self`.
- `Some_Expressions_involving_Bernoulli,_Harmonic_and_Stirling_Numbers_arXiv.tex`, Section 3.2
  (lines 232--235): `factorial_mul_harmonic_eq_sum_stirlingFirst`.

## Formalization Notes

- At line 144 of `Some_Expressions_involving_Bernoulli,_Harmonic_and_Stirling_Numbers_arXiv.tex`
  (`arXiv:2610.33073v1`), Graham--Knuth--Patashnik Eq. (6.100) is cited with $B_{n-j}$ in place of
  $(-1)^{n-j} B_{n-j}$; under the paper's convention $B_1 = -1/2$, the two expressions differ by a
  sign when $n = j + 1$ (`errata_gkp_eq_6_100_sign_at_two_one`).
-/

namespace Papers.arxiv_2610_33073

@[expose] public section

open Finset PowerSeries

/-! ### Stirling transformation coefficient extraction -/

/-- Coefficient extraction for the formal Stirling transformation $g(e^X - 1)$ over $\mathbb{Q}$:
$$n!\, [X^n]\, g(e^X - 1) = \sum_{k = 0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k}\, k!\, [X^k] g.$$ -/
theorem factorial_mul_coeff_subst_exp_sub_one (g : PowerSeries ℚ) (n : ℕ) :
    (n.factorial : ℚ) * coeff n (g.subst (exp ℚ - 1)) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : ℚ) * ((k.factorial : ℚ) * coeff k g) := by
  have hsub : HasSubst (exp ℚ - 1) := HasSubst.exp_sub_one
  rw [coeff_subst' hsub]
  have hsupp :
      (fun d ↦ coeff d g • coeff n ((exp ℚ - 1) ^ d)).support ⊆ Finset.range (n + 1) := by
    intro d hd
    rw [Function.mem_support] at hd
    refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
    by_contra! hle
    have hpow : (exp ℚ - 1) ^ d = (d.factorial : ℚ) • stirlingSecondPow ℚ d :=
      exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow d
    apply hd
    rw [hpow, coeff_smul, coeff_stirlingSecondPow, Nat.stirlingSecond_eq_zero_of_lt hle]
    simp
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : (exp ℚ - 1) ^ k = (k.factorial : ℚ) • stirlingSecondPow ℚ k :=
    exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow k
  rw [hpow, coeff_smul, coeff_stirlingSecondPow, smul_eq_mul, smul_eq_mul,
    Algebra.algebraMap_self, RingHom.id_apply]
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma exp_sub_one_rat_ne_zero : (exp ℚ - 1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h1 := congrArg (coeff 1) h
  simp [coeff_exp] at h1

private lemma exp_mul_rescale_neg_one_exp :
    (exp ℚ : PowerSeries ℚ) * rescale (-1 : ℚ) (exp ℚ) = 1 := by
  simpa using exp_mul_exp_eq_exp_add (1 : ℚ) (-1 : ℚ)

private lemma neg_one_pow_mul_self_rat (k : ℕ) : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
  rw [← mul_pow]
  norm_num

/-! ### Graham--Knuth--Patashnik Eq. (6.100) -/

private noncomputable def stirlingFirstDivSeries (j : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦
    if k = 0 then 0 else (Nat.signedStirlingFirst k j : ℚ) / ((k : ℚ) * (k.factorial : ℚ))

private lemma X_mul_derivative_stirlingFirstDivSeries {j : ℕ} (hj : 1 ≤ j) :
    (X : PowerSeries ℚ) * d⁄dX (stirlingFirstDivSeries j) = stirlingFirstPow ℚ j := by
  ext k
  cases k with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative, stirlingFirstDivSeries, coeff_mk,
      coeff_stirlingFirstPow, Algebra.algebraMap_self, RingHom.id_apply]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    field_simp

/-- **Graham--Knuth--Patashnik Eq. (6.100)** (Section 3.1, line 144, with the $(-1)^{n-j}$ sign
matching $B_1 = -1/2$): for all $1 \le j < n$,
$$\sum_{k = j}^{n} (-1)^{k - j} \genfrac{\{}{\}}{0pt}{}{n}{k} \genfrac{[}{]}{0pt}{}{k}{j}
  \frac{1}{k} = (-1)^{n - j} \binom{n - 1}{j} \frac{B_{n - j}}{n - j}.$$ -/
theorem sum_stirlingSecond_mul_signedStirlingFirst_div {n j : ℕ} (hj : 1 ≤ j) (hjn : j < n) :
    stirlingOp n j (fun k ↦ (k : ℚ)⁻¹) =
      ((n - 1).choose j : ℚ) * ((-1 : ℚ) ^ (n - j) * bernoulli (n - j) / ((n : ℚ) - (j : ℚ))) := by
  have hsub : HasSubst (exp ℚ - 1) := HasSubst.exp_sub_one
  let G : PowerSeries ℚ := stirlingFirstDivSeries j
  let F : PowerSeries ℚ := G.subst (exp ℚ - 1)
  have hderiv_mul :
      (exp ℚ - 1) * d⁄dX F =
        (exp ℚ - 1) *
          ((1 / (j.factorial : ℚ)) • (X : PowerSeries ℚ) ^ (j - 1) *
            bernoulli'PowerSeries ℚ) := by
    have h1 : (exp ℚ - 1) * d⁄dX F =
        ((X * d⁄dX G).subst (exp ℚ - 1)) * exp ℚ := by
      dsimp [F]
      rw [derivative_subst hsub, map_sub, derivative_exp, derivative_one, sub_zero,
        ← mul_assoc, subst_mul hsub, subst_X (R := ℚ) hsub]
    have h2 : (X * d⁄dX G).subst (exp ℚ - 1) =
        (1 / (j.factorial : ℚ)) • (X : PowerSeries ℚ) ^ j := by
      dsimp [G]
      rw [X_mul_derivative_stirlingFirstDivSeries hj]
      simpa using subst_stirlingFirstPow_exp_sub_one (R := ℚ) j
    have h3 : (X : PowerSeries ℚ) ^ j = (X : PowerSeries ℚ) ^ (j - 1) * X := by
      have hj1 : j = (j - 1) + 1 := by omega
      conv_lhs => rw [hj1, pow_succ]
    rw [h1, h2, h3, smul_mul_assoc, mul_assoc ((X : PowerSeries ℚ) ^ (j - 1)),
      ← bernoulli'PowerSeries_mul_exp_sub_one ℚ, smul_mul_assoc, smul_eq_C_mul, smul_eq_C_mul]
    ring
  have hderiv :
      d⁄dX F =
        (1 / (j.factorial : ℚ)) • (X : PowerSeries ℚ) ^ (j - 1) * bernoulli'PowerSeries ℚ :=
    mul_left_cancel₀ exp_sub_one_rat_ne_zero hderiv_mul
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hcoeff_F :
      ((m + 1).factorial : ℚ) * coeff (m + 1) F = stirlingOp (m + 1) j (fun k ↦ (k : ℚ)⁻¹) := by
    dsimp [F]
    rw [factorial_mul_coeff_subst_exp_sub_one, stirlingOp_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with
    | zero =>
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
      simp [G, stirlingFirstDivSeries]
    | succ k =>
      dsimp [G, stirlingFirstDivSeries]
      rw [coeff_mk]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hk1 : ((k + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
      field_simp
  have hcoeff_dF := congrArg (coeff m) hderiv
  rw [coeff_derivative, smul_mul_assoc, coeff_smul, coeff_X_pow_mul'] at hcoeff_dF
  have hjm : j - 1 ≤ m := by omega
  simp only [hjm, ↓reduceIte, smul_eq_mul, bernoulli'PowerSeries, coeff_mk,
    Algebra.algebraMap_self, RingHom.id_apply] at hcoeff_dF
  have hsub_idx : m - (j - 1) = m + 1 - j := by omega
  rw [hsub_idx] at hcoeff_dF
  have hstep :
      ((m + 1).factorial : ℚ) * coeff (m + 1) F =
        (m.factorial : ℚ) * (coeff (m + 1) F * ((m : ℚ) + 1)) := by
    rw [Nat.factorial_succ m]
    push_cast
    ring
  rw [← hcoeff_F, hstep, hcoeff_dF, bernoulli'_eq_bernoulli]
  have hchoose := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ m)
  have hfact_sub : (m + 1 - j).factorial = (m + 1 - j) * (m - j).factorial := by
    have hpos : m + 1 - j = (m - j) + 1 := by omega
    rw [hpos, Nat.factorial_succ]
  have hchoose_q : ((m.choose j : ℚ) * (j.factorial : ℚ) * ((m - j).factorial : ℚ)) =
      (m.factorial : ℚ) := by
    exact_mod_cast hchoose
  have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hmj0 : ((m + 1 : ℚ) - (j : ℚ)) ≠ 0 := by
    have : (j : ℚ) < (m : ℚ) + 1 := by exact_mod_cast hjn
    linarith
  have hmj_nat : ((m + 1 - j : ℕ) : ℚ) = (m + 1 : ℚ) - (j : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hmjf : ((m - j).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
  rw [add_tsub_cancel_right, hfact_sub, Nat.cast_mul, hmj_nat, ← hchoose_q]
  field_simp [hjf, hmj0, hmjf]
  push_cast
  ring

/-- Compiling counterexample to the unadjusted sign in Graham--Knuth--Patashnik Eq. (6.100) as
printed at line 144 of `arXiv:2610.33073v1`: for $n = 2$ and $j = 1$ (under $B_1 = -1/2$),
$$\sum_{k=1}^{2} (-1)^{k-1} \genfrac{\{}{\}}{0pt}{}{2}{k} \genfrac{[}{]}{0pt}{}{k}{1} \frac{1}{k}
  = \frac{1}{2} \ne -\frac{1}{2} = \binom{2 - 1}{1} \frac{B_{2 - 1}}{2 - 1}.$$ -/
theorem errata_gkp_eq_6_100_sign_at_two_one :
    stirlingOp 2 1 (fun k ↦ (k : ℚ)⁻¹) = 1 / 2 ∧
      ((2 - 1).choose 1 : ℚ) * (bernoulli (2 - 1) / ((2 : ℚ) - (1 : ℚ))) = -1 / 2 ∧
      stirlingOp 2 1 (fun k ↦ (k : ℚ)⁻¹) ≠
        ((2 - 1).choose 1 : ℚ) * (bernoulli (2 - 1) / ((2 : ℚ) - (1 : ℚ))) := by
  have hlhs : stirlingOp 2 1 (fun k ↦ (k : ℚ)⁻¹) = 1 / 2 := by
    rw [stirlingOp_def, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2)]
    simp [Nat.stirlingSecond, Nat.stirlingFirst]
    norm_num
  have hrhs : ((2 - 1).choose 1 : ℚ) * (bernoulli (2 - 1) / ((2 : ℚ) - (1 : ℚ))) = -1 / 2 := by
    norm_num
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-! ### `Lemma 2` -/

/-- **Lemma 2** (`\label{Th: Lemma 2}`, lines 179--183): for all integers $1 \le j \le n$,
$$\sum_{k = j}^{n} (-1)^{k - j} \genfrac{\{}{\}}{0pt}{}{n}{k} \genfrac{[}{]}{0pt}{}{k}{j} k =
  (-1)^{n - j} \binom{n}{j - 1}.$$ -/
theorem sum_stirlingSecond_mul_signedStirlingFirst_mul_self {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    stirlingOp n j (fun k ↦ (k : ℚ)) = (-1 : ℚ) ^ (n - j) * (n.choose (j - 1) : ℚ) := by
  have hsub : HasSubst (exp ℚ - 1) := HasSubst.exp_sub_one
  let g : PowerSeries ℚ := (X : PowerSeries ℚ) * d⁄dX (stirlingFirstPow ℚ j)
  have hode : (1 + X) * d⁄dX (stirlingFirstPow ℚ j) = stirlingFirstPow ℚ (j - 1) := by
    have hj1 : j = (j - 1) + 1 := by omega
    conv_lhs => rw [hj1]
    exact one_add_X_mul_derivative_stirlingFirstPow_succ (j - 1)
  have hg_subst :
      g.subst (exp ℚ - 1) =
        (1 / ((j - 1).factorial : ℚ)) • (X : PowerSeries ℚ) ^ (j - 1) *
          (1 - rescale (-1 : ℚ) (exp ℚ)) := by
    have h1 : exp ℚ * ((d⁄dX (stirlingFirstPow ℚ j)).subst (exp ℚ - 1)) =
        (1 / ((j - 1).factorial : ℚ)) • (X : PowerSeries ℚ) ^ (j - 1) := by
      have hsub_ode := congrArg (fun p : PowerSeries ℚ ↦ p.subst (exp ℚ - 1)) hode
      rw [← coe_substAlgHom hsub (R := ℚ), map_mul, map_add, map_one,
        coe_substAlgHom hsub (R := ℚ), subst_X (R := ℚ) hsub, add_sub_cancel] at hsub_ode
      simpa using hsub_ode.trans (subst_stirlingFirstPow_exp_sub_one (R := ℚ) (j - 1))
    calc
      g.subst (exp ℚ - 1)
          = (exp ℚ - 1) * ((d⁄dX (stirlingFirstPow ℚ j)).subst (exp ℚ - 1)) := by
        dsimp [g]
        rw [subst_mul hsub, subst_X (R := ℚ) hsub]
      _ = (exp ℚ * ((d⁄dX (stirlingFirstPow ℚ j)).subst (exp ℚ - 1))) *
            ((exp ℚ - 1) * rescale (-1 : ℚ) (exp ℚ)) := by
        calc
          (exp ℚ - 1) * ((d⁄dX (stirlingFirstPow ℚ j)).subst (exp ℚ - 1))
              = (exp ℚ * rescale (-1 : ℚ) (exp ℚ)) *
                  ((exp ℚ - 1) * ((d⁄dX (stirlingFirstPow ℚ j)).subst (exp ℚ - 1))) := by
                rw [exp_mul_rescale_neg_one_exp, one_mul]
          _ = (exp ℚ * ((d⁄dX (stirlingFirstPow ℚ j)).subst (exp ℚ - 1))) *
                ((exp ℚ - 1) * rescale (-1 : ℚ) (exp ℚ)) := by ring
      _ = (1 / ((j - 1).factorial : ℚ)) • (X : PowerSeries ℚ) ^ (j - 1) *
            (1 - rescale (-1 : ℚ) (exp ℚ)) := by
        rw [h1, sub_mul, exp_mul_rescale_neg_one_exp, one_mul]
  have hcoeff_g :
      (n.factorial : ℚ) * coeff n (g.subst (exp ℚ - 1)) = stirlingOp n j (fun k ↦ (k : ℚ)) := by
    rw [factorial_mul_coeff_subst_exp_sub_one, stirlingOp_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with
    | zero => simp [g]
    | succ k =>
      dsimp [g]
      rw [coeff_succ_X_mul, coeff_derivative, coeff_stirlingFirstPow,
        Algebra.algebraMap_self, RingHom.id_apply]
      have hk1 : ((k + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
      push_cast
      field_simp
  rw [← hcoeff_g, hg_subst, smul_mul_assoc, coeff_smul, coeff_X_pow_mul']
  have hj1n : j - 1 ≤ n := by omega
  have hsub_idx : n - (j - 1) = (n - j) + 1 := by omega
  simp only [hj1n, ↓reduceIte, map_sub, coeff_one, coeff_rescale, coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, hsub_idx,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_sub, pow_succ]
  have hchoose := Nat.choose_mul_factorial_mul_factorial hj1n
  rw [hsub_idx] at hchoose
  have hchoose_q :
      ((n.choose (j - 1) : ℚ) * ((j - 1).factorial : ℚ) * (((n - j + 1).factorial) : ℚ)) =
        (n.factorial : ℚ) := by
    exact_mod_cast hchoose
  have hjf : (((j - 1).factorial) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - 1))
  have hnjf : (((n - j + 1).factorial) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j + 1))
  field_simp [hjf, hnjf]
  linear_combination hchoose_q.symm

/-! ### Remark identity after `Theorem 3` -/

/-- Classical identity mentioned in the remark following `Theorem 3` (line 234):
$$n!\, H_n = \sum_{k = 1}^{n} k \genfrac{[}{]}{0pt}{}{n}{k}$$
for all $n \ge 1$. -/
theorem factorial_mul_harmonic_eq_sum_stirlingFirst {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℚ) * harmonic n =
      ∑ k ∈ Finset.Icc 1 n, (k : ℚ) * (Nat.stirlingFirst n k : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp [Nat.stirlingFirst]
  | succ m ih =>
    have hsplit (N : ℕ) :
        ∑ k ∈ Finset.range (N + 1), (k : ℚ) * (Nat.stirlingFirst N k : ℚ) =
          ∑ k ∈ Finset.Icc 1 N, (k : ℚ) * (Nat.stirlingFirst N k : ℚ) := by
      rw [← Finset.sum_subset (fun k hk ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))]
      intro k hk hnot
      rw [Finset.mem_Icc, not_and_or] at hnot
      rcases hnot with hlt | hgt
      · have hk0 : k = 0 := by omega
        simp [hk0]
      · exfalso
        exact hgt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have h1 :
        ∑ x ∈ Finset.range (m + 2),
            ((x : ℚ) + 1) * ((m + 1 : ℚ) * (Nat.stirlingFirst (m + 1) (x + 1) : ℚ)) =
          (m + 1 : ℚ) *
            ∑ k ∈ Finset.Icc 1 (m + 1), (k : ℚ) * (Nat.stirlingFirst (m + 1) k : ℚ) := by
      calc
        ∑ x ∈ Finset.range (m + 2),
            ((x : ℚ) + 1) * ((m + 1 : ℚ) * (Nat.stirlingFirst (m + 1) (x + 1) : ℚ))
            = (m + 1 : ℚ) *
                ∑ x ∈ Finset.range (m + 2),
                  ((x : ℚ) + 1) * (Nat.stirlingFirst (m + 1) (x + 1) : ℚ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = (m + 1 : ℚ) *
                ∑ k ∈ Finset.range (m + 2), (k : ℚ) * (Nat.stirlingFirst (m + 1) k : ℚ) := by
              congr 1
              rw [Finset.sum_range_succ, Nat.stirlingFirst_eq_zero_of_lt (m + 1).lt_succ_self,
                Nat.cast_zero, mul_zero, add_zero,
                Finset.sum_range_succ'
                  (fun k ↦ (k : ℚ) * (Nat.stirlingFirst (m + 1) k : ℚ)) (m + 1)]
              simp [Nat.cast_add, Nat.cast_one]
        _ = (m + 1 : ℚ) *
                ∑ k ∈ Finset.Icc 1 (m + 1), (k : ℚ) * (Nat.stirlingFirst (m + 1) k : ℚ) := by
              rw [hsplit (m + 1)]
    have h2 :
        ∑ x ∈ Finset.range (m + 2), ((x : ℚ) + 1) * (Nat.stirlingFirst (m + 1) x : ℚ) =
          (∑ k ∈ Finset.Icc 1 (m + 1), (k : ℚ) * (Nat.stirlingFirst (m + 1) k : ℚ)) +
            ((m + 1).factorial : ℚ) := by
      have hrow :
          (∑ x ∈ Finset.range (m + 2), (Nat.stirlingFirst (m + 1) x : ℚ)) =
            ((m + 1).factorial : ℚ) := by
        exact_mod_cast Nat.sum_stirlingFirst (m + 1)
      rw [← hrow, ← hsplit (m + 1), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    have hrec_sum :
        ∑ x ∈ Finset.range (m + 2),
            ((x : ℚ) + 1) * (Nat.stirlingFirst (m + 2) (x + 1) : ℚ) =
          ∑ x ∈ Finset.range (m + 2),
              ((x : ℚ) + 1) * ((m + 1 : ℚ) * (Nat.stirlingFirst (m + 1) (x + 1) : ℚ)) +
            ∑ x ∈ Finset.range (m + 2),
              ((x : ℚ) + 1) * (Nat.stirlingFirst (m + 1) x : ℚ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Nat.stirlingFirst_succ_succ (m + 1) x]
      push_cast
      ring
    rw [← hsplit (m + 2),
      Finset.sum_range_succ' (fun k ↦ (k : ℚ) * (Nat.stirlingFirst (m + 2) k : ℚ)) (m + 2)]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
    rw [hrec_sum, h1, h2, ← ih, Nat.factorial_succ (m + 1), harmonic_succ]
    push_cast
    have hm1 : (m : ℚ) + 2 ≠ 0 := by positivity
    field_simp
    ring

end

end Papers.arxiv_2610_33073
