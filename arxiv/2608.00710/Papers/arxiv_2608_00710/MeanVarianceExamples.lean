module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dudley Stark, "Poisson approximations of
   the number of fixed points in random multiset permutations", arXiv:2608.00710,
   https://arxiv.org/abs/2608.00710. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00710.MeanVariance

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 Asymptotic Examples for Multiset Fixed Points

Formalization of the Section 2 asymptotic examples (`lines 499–512`) from Dudley Stark,
*Poisson approximations of the number of fixed points in random multiset permutations*
(`arXiv:2608.00710`), covering the cube-root example (literal `⌈n^(1/3)⌉` construction and
the repaired `⌈n^(2/3)⌉` construction attaining $\sigma^2 \sim \lambda \sim n^{1/3}$) and the
linear-proportion families $a_i(n) = c_i n$ and $a_i(n) - c_i n = O(1)$.

## Main declarations

- **Cube-root asymptotic examples**:
  - `Papers.arxiv_2608_00710.cbrtLiteralExampleDim`,
    `Papers.arxiv_2608_00710.cbrtLiteralExampleSeq`,
    `Papers.arxiv_2608_00710.cbrtLiteralExampleSeq_pos`,
    `Papers.arxiv_2608_00710.sum_cbrtLiteralExampleSeq`,
    `Papers.arxiv_2608_00710.tendsto_multisetFixedMean_cbrtLiteralExampleSeq`,
    `Papers.arxiv_2608_00710.not_isEquivalent_multisetFixedMean_cbrtLiteralExampleSeq_rpow`,
    `Papers.arxiv_2608_00710.cbrtLiteralExampleSeq_at_8`: literal `⌈n ^ (1 / 3)⌉`
    construction and disproof of $\lambda_n \sim n^{1/3}$.
  - `Papers.arxiv_2608_00710.cbrtMeanExampleDim`,
    `Papers.arxiv_2608_00710.cbrtMeanExampleSeq`,
    `Papers.arxiv_2608_00710.cbrtMeanExampleSeq_pos`,
    `Papers.arxiv_2608_00710.sum_cbrtMeanExampleSeq`,
    `Papers.arxiv_2608_00710.multisetFixedMean_cbrtMeanExampleSeq_isEquivalent`,
    `Papers.arxiv_2608_00710.variance_cbrtMeanExampleSeq_isEquivalent`: repaired
    `⌈n ^ (2 / 3)⌉` construction satisfying $\sigma^2 \sim \lambda \sim n^{1/3}$.
- **Linear-proportion examples ($\lambda \asymp n$, $\sigma^2 \asymp n$)**:
  - `Papers.arxiv_2608_00710.multisetFixedMean_eq_mul_sum_sq_of_eq_mul`,
    `Papers.arxiv_2608_00710.isBigO_multisetFixedMean_sub_mul_of_sub_isBigO`,
    `Papers.arxiv_2608_00710.isBigO_variance_sub_mul_of_sub_isBigO`,
    `Papers.arxiv_2608_00710.isBigO_variance_sub_mul_of_eq_mul`,
    `Papers.arxiv_2608_00710.exactLinearPropWitnessSeq`,
    `Papers.arxiv_2608_00710.sum_exactLinearPropWitnessSeq`,
    `Papers.arxiv_2608_00710.isBigO_variance_exactLinearPropWitnessSeq`,
    `Papers.arxiv_2608_00710.linearPropWitnessSeq`,
    `Papers.arxiv_2608_00710.sum_linearPropWitnessSeq`,
    `Papers.arxiv_2608_00710.isBigO_variance_linearPropWitnessSeq`.

## Source correspondence

- `multiset_fixed-f2.tex` (`arXiv:2608.00710`):
  - Section 2 examples (`lines 499–512`).

## Formalization Notes

- `multiset_fixed-f2.tex` (`lines 499–501`, `arXiv:2608.00710`):
  the example with $a_1 = \lceil n^{1/3} \rceil$ and
  $a_2 = \dots = a_{n - \lceil n^{1/3} \rceil + 1} = 1$ is stated to satisfy
  $\sigma^2 \sim \lambda \sim n^{1/3}$. In fact, for this sequence
  $\lambda_n = (\lceil n^{1/3} \rceil^2 + n - \lceil n^{1/3} \rceil) / n \to 1$ as $n \to \infty$,
  so $\lambda_n$ is not asymptotic to $n^{1/3}$. Taking $a_1 = \lceil n^{2/3} \rceil$ with
  remaining entries equal to $1$ yields $\sigma^2 \sim \lambda \sim n^{1/3}$.
-/

@[expose] public section

namespace Papers.arxiv_2608_00710

open ProbabilityTheory
open scoped Asymptotics BigOperators Finset Nat

section AsymptoticExamples

private lemma sum_ite_zero_fin_succ (m v : ℕ) :
    (∑ i : Fin (m + 1), if i.1 = 0 then v else 1) = v + m := by
  rw [Fin.sum_univ_succ]; simp

private lemma sum_sq_ite_zero_fin_succ (m v : ℕ) :
    (∑ i : Fin (m + 1), ((if i.1 = 0 then v else 1 : ℕ) : ℝ) ^ 2) = (v : ℝ) ^ 2 + (m : ℝ) := by
  rw [Fin.sum_univ_succ]; simp

private lemma rpowExample_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ Nat.ceil ((n : ℝ) ^ p) ∧ Nat.ceil ((n : ℝ) ^ p) ≤ n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨Nat.one_le_ceil_iff.mpr (lt_of_lt_of_le zero_lt_one (Real.one_le_rpow hn1 hp0.le)), ?_⟩
  rw [Nat.ceil_le]; exact (Real.rpow_le_rpow_of_exponent_le hn1 hp1).trans_eq (Real.rpow_one _)

private lemma rpowExample_props {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    {k : ℕ} (hk : k = n - Nat.ceil ((n : ℝ) ^ p) + 1) (a : Fin k → ℕ)
    (ha : ∀ i : Fin k, a i = if i.1 = 0 then Nat.ceil ((n : ℝ) ^ p) else 1) :
    (∀ i : Fin k, 0 < a i) ∧ ∑ i : Fin k, a i = n ∧ multisetFixedMean a =
      ((Nat.ceil ((n : ℝ) ^ p) : ℝ) ^ 2 + ((n : ℝ) - (Nat.ceil ((n : ℝ) ^ p) : ℝ))) /
        (n : ℝ) := by
  subst hk
  have hfun : a = fun i : Fin (n - Nat.ceil ((n : ℝ) ^ p) + 1) ↦
      if i.1 = 0 then Nat.ceil ((n : ℝ) ^ p) else 1 := funext ha
  subst hfun
  obtain ⟨h1, hmn⟩ := rpowExample_bounds hp0 hp1 hn
  have hsum : (∑ i : Fin (n - Nat.ceil ((n : ℝ) ^ p) + 1),
      if i.1 = 0 then Nat.ceil ((n : ℝ) ^ p) else 1) = n := by rw [sum_ite_zero_fin_succ]; omega
  refine ⟨fun i ↦ by dsimp only; split_ifs <;> omega, hsum, ?_⟩
  rw [multisetFixedMean_def, ← Finset.sum_div, show ∑ j : Fin (n - Nat.ceil ((n : ℝ) ^ p) + 1),
      ((if j.1 = 0 then Nat.ceil ((n : ℝ) ^ p) else 1 : ℕ) : ℝ) = n from by exact_mod_cast hsum,
    sum_sq_ite_zero_fin_succ, Nat.cast_sub hmn]

private lemma rpow_isLittleO_rpow {p q : ℝ} (hpq : p < q) :
    (fun n : ℕ ↦ (n : ℝ) ^ p) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ q) := by
  refine Asymptotics.isLittleO_of_tendsto'
    (Filter.eventually_atTop.mpr ⟨1, fun _ hn h0 ↦ absurd h0 (by positivity)⟩) ?_
  have hdiv : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ p / (n : ℝ) ^ q = (n : ℝ) ^ (-(q - p)) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      rw [← Real.rpow_sub (by exact_mod_cast hn), neg_sub]⟩
  exact ((_root_.tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).comp
    tendsto_natCast_atTop_atTop).congr' (hdiv.mono fun _ h ↦ h.symm)

/-- Dimension `n - ⌈n ^ (1 / 3)⌉₊ + 1` of the literal cube-root example (`lines 499–501`). -/
noncomputable def cbrtLiteralExampleDim (n : ℕ) : ℕ := n - Nat.ceil ((n : ℝ) ^ (1 / 3 : ℝ)) + 1

/-- Definitional unfolding of `Papers.arxiv_2608_00710.cbrtLiteralExampleDim`. -/
theorem cbrtLiteralExampleDim_def (n : ℕ) :
    cbrtLiteralExampleDim n = n - Nat.ceil ((n : ℝ) ^ (1 / 3 : ℝ)) + 1 := rfl

/-- Literal cube-root sequence (`lines 499–501`): $a_0 = \lceil n^{1/3} \rceil$, others $1$. -/
noncomputable def cbrtLiteralExampleSeq (n : ℕ) : Fin (cbrtLiteralExampleDim n) → ℕ :=
  fun i ↦ if i.1 = 0 then Nat.ceil ((n : ℝ) ^ (1 / 3 : ℝ)) else 1

/-- Definitional unfolding of `Papers.arxiv_2608_00710.cbrtLiteralExampleSeq`. -/
theorem cbrtLiteralExampleSeq_def (n : ℕ) (i : Fin (cbrtLiteralExampleDim n)) :
    cbrtLiteralExampleSeq n i = if i.1 = 0 then Nat.ceil ((n : ℝ) ^ (1 / 3 : ℝ)) else 1 := rfl

/-- Every multiplicity in `cbrtLiteralExampleSeq n` is positive for `1 ≤ n`. -/
theorem cbrtLiteralExampleSeq_pos {n : ℕ} (hn : 1 ≤ n) (i : Fin (cbrtLiteralExampleDim n)) :
    0 < cbrtLiteralExampleSeq n i :=
  (rpowExample_props (p := 1 / 3) (by norm_num) (by norm_num) hn rfl _ fun _ ↦ rfl).1 i

/-- For `1 ≤ n`, `∑ i, cbrtLiteralExampleSeq n i = n`. -/
theorem sum_cbrtLiteralExampleSeq {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin (cbrtLiteralExampleDim n), cbrtLiteralExampleSeq n i = n :=
  (rpowExample_props (p := 1 / 3) (by norm_num) (by norm_num) hn rfl _ fun _ ↦ rfl).2.1

/-- For the literal `⌈n^(1/3)⌉₊` construction (`lines 499–501`), $\lambda_n \to 1$. -/
theorem tendsto_multisetFixedMean_cbrtLiteralExampleSeq :
    Filter.Tendsto (fun n : ℕ ↦ multisetFixedMean (cbrtLiteralExampleSeq n))
      Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 + 4 * (n : ℝ) ^ (-(1 / 3 : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (((_root_.tendsto_rpow_neg_atTop
      (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop).const_mul 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ one_le_multisetFixedMean
      (by rw [sum_cbrtLiteralExampleSeq hn]; omega)⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmean : multisetFixedMean (cbrtLiteralExampleSeq n) =
      ((Nat.ceil ((n : ℝ) ^ (1 / 3 : ℝ)) : ℝ) ^ 2 +
        ((n : ℝ) - (Nat.ceil ((n : ℝ) ^ (1 / 3 : ℝ)) : ℝ))) / (n : ℝ) :=
    (rpowExample_props (p := 1 / 3) (by norm_num) (by norm_num) hn rfl _ fun _ ↦ rfl).2.2
  have hpow_ge : 1 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hm_le : (Nat.ceil ((n : ℝ) ^ (1 / 3 : ℝ)) : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ))]
  have hm2 : (Nat.ceil ((n : ℝ) ^ (1 / 3 : ℝ)) : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 2
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hn_pos.le] at hsq
    norm_num at hsq ⊢; exact hsq
  have hdiv : (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [show (-(1 / 3 : ℝ)) = (2 / 3 : ℝ) - 1 by norm_num, Real.rpow_sub hn_pos, Real.rpow_one]
  rw [hmean]; calc _ ≤ (4 * (n : ℝ) ^ (2 / 3 : ℝ) + (n : ℝ)) / (n : ℝ) :=
      div_le_div_of_nonneg_right (add_le_add hm2 (sub_le_self _ (Nat.cast_nonneg _))) hn_pos.le
    _ = 1 + 4 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [← hdiv]; field_simp; ring

/-- Disproof of the literal `lines 499–501` claim: $\lambda_n$ is not asymptotic to $n^{1/3}$. -/
theorem not_isEquivalent_multisetFixedMean_cbrtLiteralExampleSeq_rpow :
    ¬ (fun n : ℕ ↦ multisetFixedMean (cbrtLiteralExampleSeq n)) ~[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ)) := fun hequiv ↦
  not_tendsto_atTop_of_tendsto_nhds tendsto_multisetFixedMean_cbrtLiteralExampleSeq
    (hequiv.tendsto_atTop_iff.mpr ((_root_.tendsto_rpow_atTop
      (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop))

/-- Witness at $n = 8$ for the literal `⌈n^(1/3)⌉₊` sequence: $\lambda_8 = 5/4 \ne 2 = 8^{1/3}$. -/
theorem cbrtLiteralExampleSeq_at_8 :
    (∀ i : Fin (cbrtLiteralExampleDim 8), 0 < cbrtLiteralExampleSeq 8 i) ∧
      (∑ i : Fin (cbrtLiteralExampleDim 8), cbrtLiteralExampleSeq 8 i) = 8 ∧
      multisetFixedMean (cbrtLiteralExampleSeq 8) = 5 / 4 ∧ (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
  have hr : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]; norm_num
  have hmean : multisetFixedMean (cbrtLiteralExampleSeq 8) =
      ((Nat.ceil ((8 : ℝ) ^ (1 / 3 : ℝ)) : ℝ) ^ 2 +
        ((8 : ℝ) - (Nat.ceil ((8 : ℝ) ^ (1 / 3 : ℝ)) : ℝ))) / (8 : ℝ) :=
    (rpowExample_props (p := 1 / 3) (by norm_num) (by norm_num) (by decide : 1 ≤ 8) rfl
      _ fun _ ↦ rfl).2.2
  refine ⟨cbrtLiteralExampleSeq_pos (by decide), sum_cbrtLiteralExampleSeq (by decide), ?_, hr⟩
  rw [hmean, hr]; norm_num

/-- Dimension `n - ⌈n ^ (2 / 3)⌉₊ + 1` of the repaired $n^{1/3}$-mean construction. -/
noncomputable def cbrtMeanExampleDim (n : ℕ) : ℕ := n - Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ)) + 1

/-- Definitional unfolding of `Papers.arxiv_2608_00710.cbrtMeanExampleDim`. -/
theorem cbrtMeanExampleDim_def (n : ℕ) :
    cbrtMeanExampleDim n = n - Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ)) + 1 := rfl

/-- Repaired sequence attaining $\sigma^2 \sim \lambda \sim n^{1/3}$:
$a_0 = \lceil n^{2/3} \rceil$, others $1$. -/
noncomputable def cbrtMeanExampleSeq (n : ℕ) : Fin (cbrtMeanExampleDim n) → ℕ :=
  fun i ↦ if i.1 = 0 then Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ)) else 1

/-- Definitional unfolding of `Papers.arxiv_2608_00710.cbrtMeanExampleSeq`. -/
theorem cbrtMeanExampleSeq_def (n : ℕ) (i : Fin (cbrtMeanExampleDim n)) :
    cbrtMeanExampleSeq n i = if i.1 = 0 then Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ)) else 1 := rfl

/-- Every multiplicity in `cbrtMeanExampleSeq n` is positive for `1 ≤ n`. -/
theorem cbrtMeanExampleSeq_pos {n : ℕ} (hn : 1 ≤ n) (i : Fin (cbrtMeanExampleDim n)) :
    0 < cbrtMeanExampleSeq n i :=
  (rpowExample_props (p := 2 / 3) (by norm_num) (by norm_num) hn rfl _ fun _ ↦ rfl).1 i

/-- For `1 ≤ n`, `∑ i, cbrtMeanExampleSeq n i = n`. -/
theorem sum_cbrtMeanExampleSeq {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin (cbrtMeanExampleDim n), cbrtMeanExampleSeq n i = n :=
  (rpowExample_props (p := 2 / 3) (by norm_num) (by norm_num) hn rfl _ fun _ ↦ rfl).2.1

/-- For `cbrtMeanExampleSeq n` ($a_0 = \lceil n^{2/3} \rceil$), $\lambda_n \sim n^{1/3}$. -/
theorem multisetFixedMean_cbrtMeanExampleSeq_isEquivalent :
    (fun n : ℕ ↦ multisetFixedMean (cbrtMeanExampleSeq n)) ~[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ)) := by
  have hbound : (fun n : ℕ ↦ multisetFixedMean (cbrtMeanExampleSeq n) - (n : ℝ) ^ (1 / 3 : ℝ))
      =O[Filter.atTop] (1 : ℕ → ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨4, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmn := (rpowExample_bounds (p := 2 / 3) (by norm_num) (by norm_num) hn).2
    have hmean : multisetFixedMean (cbrtMeanExampleSeq n) =
        ((Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ)) : ℝ) ^ 2 +
          ((n : ℝ) - (Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ)) : ℝ))) / (n : ℝ) :=
      (rpowExample_props (p := 2 / 3) (by norm_num) (by norm_num) hn rfl _ fun _ ↦ rfl).2.2
    let m : ℕ := Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ))
    have hpow_nn : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    have hm_ge : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    have hm_lt : (m : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) + 1 := Nat.ceil_lt_add_one hpow_nn
    have hpow_sq : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
    have hpow_div : (n : ℝ) ^ (4 / 3 : ℝ) / (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (1 / 3 : ℝ) = (4 / 3 : ℝ) - 1 by norm_num, Real.rpow_sub hn_pos, Real.rpow_one]
    have h3 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le h1n (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)
    have h1 : 0 ≤ (m : ℝ) ^ 2 - (n : ℝ) ^ (4 / 3 : ℝ) := by rw [← hpow_sq]; nlinarith
    have h2 : (m : ℝ) ^ 2 - (n : ℝ) ^ (4 / 3 : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) + 1 := by
      rw [← hpow_sq]; nlinarith
    have h4 : 0 ≤ (n : ℝ) - (m : ℝ) := sub_nonneg.mpr (by exact_mod_cast hmn)
    rw [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs,
      show multisetFixedMean (cbrtMeanExampleSeq n) - (n : ℝ) ^ (1 / 3 : ℝ) =
        (((m : ℝ) ^ 2 - (n : ℝ) ^ (4 / 3 : ℝ)) + ((n : ℝ) - (m : ℝ))) / (n : ℝ) by
        rw [hmean, ← hpow_div]; ring,
      abs_of_nonneg (div_nonneg (add_nonneg h1 h4) hn_pos.le), div_le_iff₀ hn_pos]; linarith
  have ho : (1 : ℕ → ℝ) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ)) :=
    (rpow_isLittleO_rpow (by norm_num : (0 : ℝ) < 1 / 3)).congr_left fun _ ↦ by simp
  exact (hbound.trans_isLittleO ho).isEquivalent

/-- For `cbrtMeanExampleSeq n` ($a_0 = \lceil n^{2/3} \rceil$),
$\sigma^2 \sim \lambda \sim n^{1/3}$. -/
theorem variance_cbrtMeanExampleSeq_isEquivalent :
    (fun n : ℕ ↦ Var[fun w : MultisetPerm (cbrtMeanExampleSeq n) ↦ (w.fixedPointCount : ℝ);
        multisetUniformMeasure (cbrtMeanExampleSeq n)]) ~[Filter.atTop]
      (fun n : ℕ ↦ multisetFixedMean (cbrtMeanExampleSeq n)) ∧
    (fun n : ℕ ↦ Var[fun w : MultisetPerm (cbrtMeanExampleSeq n) ↦ (w.fixedPointCount : ℝ);
        multisetUniformMeasure (cbrtMeanExampleSeq n)]) ~[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ)) := by
  have hsim := variance_fixedPointCount_isEquivalent_mean
    (Filter.eventually_atTop.mpr ⟨1, fun _ hn ↦ sum_cbrtMeanExampleSeq hn⟩)
    (multisetFixedMean_cbrtMeanExampleSeq_isEquivalent.trans_isLittleO
      ((rpow_isLittleO_rpow (by norm_num : (1 / 3 : ℝ) < 1)).congr_right fun _ ↦ by simp))
  exact ⟨hsim, hsim.trans multisetFixedMean_cbrtMeanExampleSeq_isEquivalent⟩

/-- Exact formula (`lines 503–507`): if $a_i = c_i n$ with $\sum_i c_i = 1$, then
$\lambda = n \sum_i c_i^2$. -/
theorem multisetFixedMean_eq_mul_sum_sq_of_eq_mul {k : ℕ} {a : Fin k → ℕ} {c : Fin k → ℝ}
    {n : ℕ} (hn : 0 < n) (hc : ∑ i : Fin k, c i = 1) (ha : ∀ i : Fin k, (a i : ℝ) = c i * n) :
    multisetFixedMean a = (n : ℝ) * ∑ i : Fin k, c i ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [multisetFixedMean_def, ← Finset.sum_div, show (∑ j : Fin k, (a j : ℝ)) = (n : ℝ) by
    simp_rw [ha, ← Finset.sum_mul, hc, one_mul]]
  simp_rw [ha, mul_pow, ← Finset.sum_mul]; field_simp

private lemma uniform_bound_sub_mul {k : ℕ} {a : ℕ → Fin k → ℕ} {c : Fin k → ℝ}
    (hdev : ∀ i : Fin k, (fun n : ℕ ↦ (a n i : ℝ) - c i * n) =O[Filter.atTop] (1 : ℕ → ℝ)) :
    ∃ M > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ i : Fin k, |(a n i : ℝ) - c i * n| ≤ M := by
  have hfin : ∀ i : Fin k, ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop, |(a n i : ℝ) - c i * n| ≤ C := by
    intro i; obtain ⟨C, hCp, hCi⟩ := (hdev i).exists_pos; rw [Asymptotics.isBigOWith_iff] at hCi
    exact ⟨C, hCp, hCi.mono fun _ hn ↦ by simpa [Real.norm_eq_abs] using hn⟩
  choose C hCp hCb using hfin
  refine ⟨(∑ i : Fin k, C i) + 1, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hCp i).le)
    one_pos, (Filter.eventually_all.mpr hCb).mono fun _ hn i ↦ (hn i).trans
      ((Finset.single_le_sum (fun j _ ↦ (hCp j).le) (Finset.mem_univ i)).trans (by linarith))⟩

private lemma abs_sq_mul_sq_sub_le_of_le {x y u v n M : ℝ} (hn1 : 1 ≤ n)
    (hx0 : 0 ≤ x) (hxn : x ≤ n) (hy0 : 0 ≤ y) (hyn : y ≤ n)
    (hxu : |x - u| ≤ M) (hyv : |y - v| ≤ M) :
    |x ^ 2 * y ^ 2 - u ^ 2 * v ^ 2| ≤ 4 * M * ((1 + M) * n) ^ 3 := by
  have hn0 : 0 ≤ n := hx0.trans hxn; have hM : 0 ≤ M := (abs_nonneg _).trans hxu
  let R : ℝ := (1 + M) * n
  have hR : n + M ≤ R := by dsimp [R]; nlinarith
  have hbd : ∀ (a b : ℝ), 0 ≤ a → a ≤ n → |a - b| ≤ M →
      |a| ≤ R ∧ |b| ≤ R ∧ |a ^ 2 - b ^ 2| ≤ 2 * M * R := fun a b ha0 han hab ↦ by
    have haR : |a| ≤ R := (abs_of_nonneg ha0).trans_le (han.trans (by linarith))
    have hbR : |b| ≤ R := by
      rw [show b = a - (a - b) by ring]
      exact (abs_sub _ _).trans ((add_le_add ((abs_of_nonneg ha0).trans_le han) hab).trans hR)
    rw [sq_sub_sq, abs_mul]
    exact ⟨haR, hbR, (mul_le_mul ((abs_add_le _ _).trans (add_le_add haR hbR)) hab
      (abs_nonneg _) (by positivity)).trans_eq (by ring)⟩
  obtain ⟨_, huR, hx2⟩ := hbd x u hx0 hxn hxu; obtain ⟨hyR, _, hy2⟩ := hbd y v hy0 hyn hyv
  calc |x ^ 2 * y ^ 2 - u ^ 2 * v ^ 2|
      = |(x ^ 2 - u ^ 2) * y ^ 2 + u ^ 2 * (y ^ 2 - v ^ 2)| := by ring_nf
    _ ≤ |x ^ 2 - u ^ 2| * |y| ^ 2 + |u| ^ 2 * |y ^ 2 - v ^ 2| :=
        (abs_add_le _ _).trans_eq (by simp only [abs_mul, abs_pow])
    _ ≤ (2 * M * R) * R ^ 2 + R ^ 2 * (2 * M * R) := add_le_add
        (mul_le_mul hx2 (pow_le_pow_left₀ (abs_nonneg y) hyR 2) (by positivity) (by positivity))
        (mul_le_mul (pow_le_pow_left₀ (abs_nonneg u) huR 2) hy2 (by positivity) (by positivity))
    _ = 4 * M * R ^ 3 := by ring

/-- Bounded-rounding linear-proportion mean (`lines 503–507`): if $\sum_i a_i(n) = n$ and
$a_i(n) - c_i n = O(1)$, then $\lambda(a(n)) - n \sum_i c_i^2 = O(1)$. -/
theorem isBigO_multisetFixedMean_sub_mul_of_sub_isBigO {k : ℕ} {a : ℕ → Fin k → ℕ}
    {c : Fin k → ℝ} (hsum : ∀ᶠ n in Filter.atTop, ∑ i : Fin k, a n i = n)
    (hdev : ∀ i : Fin k, (fun n : ℕ ↦ (a n i : ℝ) - c i * n) =O[Filter.atTop] (1 : ℕ → ℝ)) :
    (fun n : ℕ ↦ multisetFixedMean (a n) - (n : ℝ) * ∑ i : Fin k, c i ^ 2) =O[Filter.atTop]
      (1 : ℕ → ℝ) := by
  obtain ⟨M, hMp, hM⟩ := uniform_bound_sub_mul hdev
  refine Asymptotics.isBigO_iff.mpr ⟨(k : ℝ) * M * (2 + M), ?_⟩
  filter_upwards [hsum, hM, Filter.eventually_ge_atTop 1] with n hsn hdn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hsnR : (∑ j : Fin k, (a n j : ℝ)) = (n : ℝ) := by exact_mod_cast hsn
  have hterm : ∀ i : Fin k, |(a n i : ℝ) ^ 2 - (c i * n) ^ 2| ≤ M * (2 + M) * (n : ℝ) := fun i ↦ by
    have hai_le : (a n i : ℝ) ≤ (n : ℝ) := hsnR ▸
      Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (a n j)) (Finset.mem_univ i)
    have habs_ai : |(a n i : ℝ)| = (a n i : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    have hci : |c i * n| ≤ (n : ℝ) + M := by
      rw [show c i * (n : ℝ) = (a n i : ℝ) - ((a n i : ℝ) - c i * (n : ℝ)) by ring]
      exact (abs_sub _ _).trans (by rw [habs_ai]; linarith [hdn i])
    have hadd : |(a n i : ℝ) + c i * n| ≤ (2 + M) * (n : ℝ) :=
      (abs_add_le _ _).trans (by rw [habs_ai]; nlinarith)
    rw [sq_sub_sq, abs_mul]
    exact (mul_le_mul hadd (hdn i) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs,
    show multisetFixedMean (a n) - (n : ℝ) * ∑ i : Fin k, c i ^ 2 =
      (∑ i : Fin k, ((a n i : ℝ) ^ 2 - (c i * n) ^ 2)) / (n : ℝ) by
      rw [multisetFixedMean_def, ← Finset.sum_div, hsnR, Finset.sum_sub_distrib]
      simp_rw [mul_pow, ← Finset.sum_mul]; field_simp,
    abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
    (by simp; ring))

private lemma variance_sub_mul_bound_of_abs_le {k : ℕ} {a : Fin k → ℕ} {c : Fin k → ℝ}
    {n : ℕ} {M : ℝ} (hn2 : 2 ≤ n) (hMp : 0 < M) (hsn : ∑ i : Fin k, a i = n)
    (hdn : ∀ i : Fin k, |(a i : ℝ) - c i * n| ≤ M) :
    |Var[fun w : MultisetPerm a ↦ (w.fixedPointCount : ℝ); multisetUniformMeasure a] -
      (n : ℝ) * (∑ i : Fin k, c i ^ 2 * (1 - c i) ^ 2 +
        2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, c i ^ 2 * c j ^ 2)| ≤
      2 * (((k : ℝ) + 2 * (k : ℝ) ^ 2) * (4 * M * (1 + M) ^ 3)) +
        2 * |∑ i : Fin k, c i ^ 2 * (1 - c i) ^ 2 +
          2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, c i ^ 2 * c j ^ 2| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsnR : (∑ j : Fin k, (a j : ℝ)) = (n : ℝ) := by exact_mod_cast hsn
  let A : Fin k → ℝ := fun i ↦ (a i : ℝ); let U : Fin k → ℝ := fun i ↦ c i * (n : ℝ)
  let K : ℝ := ∑ i : Fin k, c i ^ 2 * (1 - c i) ^ 2 +
    2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, c i ^ 2 * c j ^ 2
  let R : ℝ := (1 + M) * (n : ℝ)
  have hA_le : ∀ i, A i ≤ (n : ℝ) := fun i ↦ hsnR ▸
    Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (a j)) (Finset.mem_univ i)
  have ht1 : ∀ i, |A i ^ 2 * ((n : ℝ) - A i) ^ 2 - U i ^ 2 * ((n : ℝ) - U i) ^ 2| ≤
      4 * M * R ^ 3 := fun i ↦ abs_sq_mul_sq_sub_le_of_le (by linarith) (Nat.cast_nonneg _)
    (hA_le i) (sub_nonneg.mpr (hA_le i)) (sub_le_self _ (Nat.cast_nonneg _)) (hdn i) (by
      simpa only [show ((n : ℝ) - A i) - ((n : ℝ) - U i) = -(A i - U i) by ring, abs_neg]
        using hdn i)
  have ht2 : ∀ i j, |A i ^ 2 * A j ^ 2 - U i ^ 2 * U j ^ 2| ≤ 4 * M * R ^ 3 := fun i j ↦
    abs_sq_mul_sq_sub_le_of_le (by linarith) (Nat.cast_nonneg _) (hA_le i) (Nat.cast_nonneg _)
      (hA_le j) (hdn i) (hdn j)
  let Num : ℝ := ∑ i : Fin k, A i ^ 2 * ((n : ℝ) - A i) ^ 2 +
    2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, A i ^ 2 * A j ^ 2
  have hKc : (n : ℝ) ^ 4 * K = ∑ i : Fin k, U i ^ 2 * ((n : ℝ) - U i) ^ 2 +
      2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, U i ^ 2 * U j ^ 2 := by
    dsimp [K, U]; rw [mul_add, Finset.mul_sum, mul_left_comm ((n : ℝ) ^ 4) 2 _, Finset.mul_sum]
    refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
      (congr_arg (2 * ·) (Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring))
  have hnum_diff : |Num - (n : ℝ) ^ 4 * K| ≤
      ((k : ℝ) + 2 * (k : ℝ) ^ 2) * (4 * M * (1 + M) ^ 3) * (n : ℝ) ^ 3 := by
    have hS1 : |∑ i : Fin k, (A i ^ 2 * ((n : ℝ) - A i) ^ 2 - U i ^ 2 * ((n : ℝ) - U i) ^ 2)| ≤
        (k : ℝ) * (4 * M * R ^ 3) := (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ ht1 i).trans_eq (by simp))
    have hS2 : |∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (A i ^ 2 * A j ^ 2 - U i ^ 2 * U j ^ 2)| ≤
        (k : ℝ) ^ 2 * (4 * M * R ^ 3) := (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ ht2 i j).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun _ _ _ ↦ by positivity))).trans_eq (by simp; ring))
    have h2S : |2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (A i ^ 2 * A j ^ 2 - U i ^ 2 * U j ^ 2)| =
        2 * |∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (A i ^ 2 * A j ^ 2 - U i ^ 2 * U j ^ 2)| := by
      rw [abs_mul, abs_of_pos two_pos]
    rw [show Num - (n : ℝ) ^ 4 * K =
        (∑ i : Fin k, (A i ^ 2 * ((n : ℝ) - A i) ^ 2 - U i ^ 2 * ((n : ℝ) - U i) ^ 2)) +
          2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (A i ^ 2 * A j ^ 2 - U i ^ 2 * U j ^ 2) by
      dsimp [Num]; rw [hKc]; simp only [Finset.sum_sub_distrib]; ring]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (k : ℝ) * (4 * M * R ^ 3) + 2 * ((k : ℝ) ^ 2 * (4 * M * R ^ 3)) := by
          rw [h2S]; exact add_le_add hS1 (mul_le_mul_of_nonneg_left hS2 two_pos.le)
      _ = ((k : ℝ) + 2 * (k : ℝ) ^ 2) * (4 * M * (1 + M) ^ 3) * (n : ℝ) ^ 3 := by
          dsimp [R]; rw [mul_pow]; ring
  have h1_bound : |(Num - (n : ℝ) ^ 4 * K) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))| ≤
      2 * (((k : ℝ) + 2 * (k : ℝ) ^ 2) * (4 * M * (1 + M) ^ 3)) := by
    rw [abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hn_pos) hn1_pos),
      div_le_iff₀ (mul_pos (sq_pos_of_pos hn_pos) hn1_pos)]
    exact hnum_diff.trans (mul_le_mul_of_nonneg_left (by nlinarith :
      (n : ℝ) ^ 3 / 2 ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1)) (by positivity) |>.trans_eq' (by ring))
  have h2_bound : |(n : ℝ) / ((n : ℝ) - 1) * K| ≤ 2 * |K| := by
    rw [abs_mul, abs_div, abs_of_pos hn_pos, abs_of_pos hn1_pos]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hn1_pos).mpr (by linarith)) (abs_nonneg K)
  have hvar := (variance_fixedPointCount a).trans (multisetFixedVar_eq_div (by omega))
  dsimp only at hvar; rw [hsnR] at hvar
  change |Var[fun w : MultisetPerm a ↦ (w.fixedPointCount : ℝ); multisetUniformMeasure a] -
    (n : ℝ) * K| ≤ _; rw [hvar]
  change |Num / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) - (n : ℝ) * K| ≤ _
  rw [show Num / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) - (n : ℝ) * K =
      (Num - (n : ℝ) ^ 4 * K) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) +
        ((n : ℝ) / ((n : ℝ) - 1) * K) by field_simp; ring]
  exact (abs_add_le _ _).trans (add_le_add h1_bound h2_bound)

/-- Bounded-rounding linear-proportion variance (`lines 508–512`): if $\sum_i a_i(n) = n$ and
$a_i(n) - c_i n = O(1)$, then
$\mathrm{Var}(W) - n(\sum_i c_i^2(1 - c_i)^2 + 2\sum_{i < j} c_i^2 c_j^2) = O(1)$. -/
theorem isBigO_variance_sub_mul_of_sub_isBigO {k : ℕ} {a : ℕ → Fin k → ℕ} {c : Fin k → ℝ}
    (hsum : ∀ᶠ n in Filter.atTop, ∑ i : Fin k, a n i = n)
    (hdev : ∀ i : Fin k, (fun n : ℕ ↦ (a n i : ℝ) - c i * n) =O[Filter.atTop] (1 : ℕ → ℝ)) :
    (fun n : ℕ ↦ Var[fun w : MultisetPerm (a n) ↦ (w.fixedPointCount : ℝ);
        multisetUniformMeasure (a n)] -
      (n : ℝ) * (∑ i : Fin k, c i ^ 2 * (1 - c i) ^ 2 +
        2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, c i ^ 2 * c j ^ 2)) =O[Filter.atTop] (1 : ℕ → ℝ) := by
  obtain ⟨M, hMp, hM⟩ := uniform_bound_sub_mul hdev
  let K : ℝ := ∑ i : Fin k, c i ^ 2 * (1 - c i) ^ 2 +
    2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, c i ^ 2 * c j ^ 2
  refine Asymptotics.isBigO_iff.mpr
    ⟨2 * (((k : ℝ) + 2 * (k : ℝ) ^ 2) * (4 * M * (1 + M) ^ 3)) + 2 * |K|, ?_⟩
  filter_upwards [hsum, hM, Filter.eventually_ge_atTop 2] with n hsn hdn hn2
  rw [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs]
  exact variance_sub_mul_bound_of_abs_le hn2 hMp hsn hdn

/-- Exact linear-proportion variance (`lines 508–512`): along a diverging size sequence $n_m \to
\infty$ on which $a_i(m) = c_i n_m$ holds exactly with $\sum_i c_i = 1$,
$\mathrm{Var}(W_m) - n_m(\sum_i c_i^2(1 - c_i)^2 + 2\sum_{i < j} c_i^2 c_j^2) = O(1)$. -/
theorem isBigO_variance_sub_mul_of_eq_mul {k : ℕ} {a : ℕ → Fin k → ℕ} {n : ℕ → ℕ}
    {c : Fin k → ℝ} (hc : ∑ i : Fin k, c i = 1)
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (heq : ∀ᶠ m : ℕ in Filter.atTop, ∀ i : Fin k, (a m i : ℝ) = c i * (n m : ℝ)) :
    (fun m : ℕ ↦ Var[fun w : MultisetPerm (a m) ↦ (w.fixedPointCount : ℝ);
        multisetUniformMeasure (a m)] -
      (n m : ℝ) * (∑ i : Fin k, c i ^ 2 * (1 - c i) ^ 2 +
        2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, c i ^ 2 * c j ^ 2)) =O[Filter.atTop]
      (1 : ℕ → ℝ) := by
  let K : ℝ := ∑ i : Fin k, c i ^ 2 * (1 - c i) ^ 2 +
    2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, c i ^ 2 * c j ^ 2
  refine Asymptotics.isBigO_iff.mpr
    ⟨2 * (((k : ℝ) + 2 * (k : ℝ) ^ 2) * (4 * (1 : ℝ) * (1 + (1 : ℝ)) ^ 3)) + 2 * |K|, ?_⟩
  filter_upwards [heq, hn.eventually_ge_atTop 2] with m hm hn2
  rw [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs]
  have hsn : ∑ i : Fin k, a m i = n m := by
    exact_mod_cast (by simp_rw [hm, ← Finset.sum_mul, hc, one_mul] :
      (∑ i : Fin k, (a m i : ℝ)) = (n m : ℝ))
  exact variance_sub_mul_bound_of_abs_le hn2 one_pos hsn fun i ↦ by simp [hm i]

/-- Exact rational linear-proportion witness (`lines 503–512`) for $k = 2$, $c = (1/2, 1/2)$ along
the even size sequence $n_m = 2(m + 1)$: $a_m = (m + 1, m + 1)$. -/
def exactLinearPropWitnessSeq (m : ℕ) : Fin 2 → ℕ := ![m + 1, m + 1]

/-- Definitional unfolding of `Papers.arxiv_2608_00710.exactLinearPropWitnessSeq`. -/
theorem exactLinearPropWitnessSeq_def (m : ℕ) :
    exactLinearPropWitnessSeq m = ![m + 1, m + 1] := rfl

/-- `∑ i, exactLinearPropWitnessSeq m i = 2 * (m + 1)` for all `m : ℕ`. -/
theorem sum_exactLinearPropWitnessSeq (m : ℕ) :
    ∑ i : Fin 2, exactLinearPropWitnessSeq m i = 2 * (m + 1) := by
  rw [Fin.sum_univ_two, exactLinearPropWitnessSeq_def]; simp; omega

/-- Exact linear-proportion variance asymptotics for `exactLinearPropWitnessSeq` (`c = (1/2, 1/2)`,
`n_m = 2(m + 1)`): $\mathrm{Var}(W_m) - 2(m + 1) \cdot (1 / 4) = O(1)$. -/
theorem isBigO_variance_exactLinearPropWitnessSeq :
    (fun m : ℕ ↦ Var[fun w : MultisetPerm (exactLinearPropWitnessSeq m) ↦
          (w.fixedPointCount : ℝ); multisetUniformMeasure (exactLinearPropWitnessSeq m)] -
      ((2 * (m + 1) : ℕ) : ℝ) * (1 / 4 : ℝ)) =O[Filter.atTop] (1 : ℕ → ℝ) := by
  let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hc : ∑ i : Fin 2, c i = 1 := by
    rw [Fin.sum_univ_two]; simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hn : Filter.Tendsto (fun m : ℕ ↦ 2 * (m + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun m ↦ by dsimp; omega) Filter.tendsto_id
  have heq : ∀ᶠ m : ℕ in Filter.atTop,
      ∀ i : Fin 2, (exactLinearPropWitnessSeq m i : ℝ) = c i * ((2 * (m + 1) : ℕ) : ℝ) :=
    Filter.Eventually.of_forall fun m i ↦ by
      fin_cases i <;> (simp only [exactLinearPropWitnessSeq_def, c]; push_cast; ring)
  have hKc : (∑ i : Fin 2, c i ^ 2 * (1 - c i) ^ 2 +
      2 * ∑ i : Fin 2, ∑ j ∈ Finset.Ioi i, c i ^ 2 * c j ^ 2) = 1 / 4 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, show (Finset.Ioi (0 : Fin 2)) = {1} by decide,
      show (Finset.Ioi (1 : Fin 2)) = ∅ by decide, Finset.sum_singleton, Finset.sum_empty, add_zero]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  simpa only [hKc] using isBigO_variance_sub_mul_of_eq_mul hc hn heq

/-- Bounded-rounding witness (`lines 503–512`) for $k = 2$, $c = (1/2, 1/2)$:
$a(n) = (\lfloor n / 2 \rfloor, \lceil n / 2 \rceil)$. -/
def linearPropWitnessSeq (n : ℕ) : Fin 2 → ℕ := ![n / 2, n - n / 2]

/-- Definitional unfolding of `Papers.arxiv_2608_00710.linearPropWitnessSeq`. -/
theorem linearPropWitnessSeq_def (n : ℕ) : linearPropWitnessSeq n = ![n / 2, n - n / 2] := rfl

/-- `∑ i, linearPropWitnessSeq n i = n` for all `n : ℕ`. -/
theorem sum_linearPropWitnessSeq (n : ℕ) : ∑ i : Fin 2, linearPropWitnessSeq n i = n := by
  rw [Fin.sum_univ_two, linearPropWitnessSeq_def]; simp; omega

/-- Bounded-rounding variance asymptotics for `linearPropWitnessSeq`:
$\mathrm{Var}(W) - n / 4 = O(1)$. -/
theorem isBigO_variance_linearPropWitnessSeq :
    (fun n : ℕ ↦ Var[fun w : MultisetPerm (linearPropWitnessSeq n) ↦ (w.fixedPointCount : ℝ);
        multisetUniformMeasure (linearPropWitnessSeq n)] - (n : ℝ) * (1 / 4 : ℝ)) =O[Filter.atTop]
      (1 : ℕ → ℝ) := by
  let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hdev : ∀ i : Fin 2,
      (fun n : ℕ ↦ (linearPropWitnessSeq n i : ℝ) - c i * n) =O[Filter.atTop] (1 : ℕ → ℝ) := by
    intro i; refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun n ↦ ?_⟩
    rw [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs]
    have h1 : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
    have h2 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    fin_cases i
    · change |((n / 2 : ℕ) : ℝ) - (1 / 2 : ℝ) * (n : ℝ)| ≤ 1; rw [abs_le]; constructor <;> linarith
    · change |((n - n / 2 : ℕ) : ℝ) - (1 / 2 : ℝ) * (n : ℝ)| ≤ 1
      rw [Nat.cast_sub (Nat.div_le_self n 2), abs_le]; constructor <;> linarith
  have hKc : (∑ i : Fin 2, c i ^ 2 * (1 - c i) ^ 2 +
      2 * ∑ i : Fin 2, ∑ j ∈ Finset.Ioi i, c i ^ 2 * c j ^ 2) = 1 / 4 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, show (Finset.Ioi (0 : Fin 2)) = {1} by decide,
      show (Finset.Ioi (1 : Fin 2)) = ∅ by decide, Finset.sum_singleton, Finset.sum_empty, add_zero]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  simpa only [hKc] using isBigO_variance_sub_mul_of_sub_isBigO
    (Filter.Eventually.of_forall sum_linearPropWitnessSeq) hdev

end AsymptoticExamples

end Papers.arxiv_2608_00710
