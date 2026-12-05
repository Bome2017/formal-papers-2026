module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Rusu, Gabriela Ileana Sebe,
   "Hausdorff Dimension of Growth Rate Level Sets in $\theta$-expansions",
   arXiv:2604.00587 (arXiv:2604.00587v1), https://arxiv.org/abs/2604.00587v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Convergents
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Sparse Digit Insertion Sequence and Level Set Inclusion

This module formalizes the digit growth rate level sets $E_\theta(\alpha)$ in
$\theta$-expansions, the super-exponential sparse insertion sequence
$n_k = \lfloor \exp(k^{3/4}) \rfloor$, the technical threshold conditions (A), (B), and (C), the
constructed subsets $E_{M,\theta}(\alpha)$ and admissible prefixes, the monotonicity of inserted
digits, and the level set inclusion $E_{M,\theta}(\alpha) \subseteq E_\theta(\alpha)$ from
Andreas Rusu and Gabriela Ileana Sebe, "Hausdorff Dimension of Growth Rate Level Sets in
$\theta$-expansions" (`arXiv:2604.00587v1`).

## Main declarations

* `sumDigits`, `maxDigit`, `growthRatio`, `levelSet`: partial digit sums $S_{n,\theta}(x)$,
  running maxima $L_{n,\theta}(x)$, relative growth ratio $R_{n,\theta}(x)$, and level sets
  $E_\theta(\alpha)$ of irrational numbers in $[0, \theta]$ with prescribed asymptotic digit
  growth rate $\alpha$, together with `_def` and `@[simp]` unfolding lemmas.
* `sparseSeq`, `strictMono_sparseSeq`, `tendsto_sparseSeq_atTop`, `sparseSeq_pos`,
  `tendsto_sparseSeq_diff_div`, `tendsto_log_sparseSeq_diff`,
  `tendsto_log_log_sparseSeq_diff`: definition and asymptotic properties of
  $n_k = \lfloor \exp(k^{3/4}) \rfloor$.
* `CondA`, `CondB`, `CondC`, `exists_technical_threshold`, `exists_strong_threshold`: technical
  conditions (A), (B), and (C) and existence of thresholds $N_0$.
* `IsInsertedIndex`, `insertedFormula`, `rawConstructedSubset`, `constructedSubset`,
  `IsAdmissiblePrefix`, `isAdmissiblePrefix_iff_exists_mem`: sparse digit insertion subsets and
  cylinder prefix admissibility characterization.
* `lem_monotonicity_a`, `lem_monotonicity_b`, `lem_inclusion`: lower bound and monotonicity of
  inserted digits, and the inclusion $E_{M,\theta}(\alpha) \subseteq E_\theta(\alpha)$.

## Source correspondence

* `Rusu_Sebe_DCDS-S_v4.tex`:
  - Section 1 & Section 3.1: `sumDigits`, `maxDigit`, `growthRatio`, `levelSet`.
  - Section 3.2.1 (Lemma 3.2): `sparseSeq`, `sparseSeq_pos`,
    `strictMono_sparseSeq`, `tendsto_sparseSeq_atTop`, `tendsto_sparseSeq_diff_div`,
    `tendsto_log_sparseSeq_diff`, `tendsto_log_log_sparseSeq_diff`.
  - Section 3.2.2 (Definitions 3.4 & 3.5): `CondA`, `CondB`, `CondC`, `exists_technical_threshold`,
    `exists_strong_threshold`, `rawConstructedSubset`, `constructedSubset`, `IsAdmissiblePrefix`,
    `isAdmissiblePrefix_iff_exists_mem`.
  - Section 3.2.2, Lemma 3.6: `lem_monotonicity_a`,
    `lem_monotonicity_b`.
  - Section 3.3, Lemma 3.7: `lem_inclusion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_00587

/-! ### Digit Sums, Maxima, Growth Ratio, and Level Sets -/

/-- Sum of the first `n` $\theta$-expansion digits of `x`:
$S_{n,\theta}(x) = \sum_{k=1}^n \ell_k(x)$. -/
noncomputable def sumDigits (θ x : ℝ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, ThetaExpansion.natDigit θ x (k + 1)

/-- Definitional unfolding of `sumDigits`. -/
theorem sumDigits_def (θ x : ℝ) (n : ℕ) :
    sumDigits θ x n = ∑ k ∈ Finset.range n, ThetaExpansion.natDigit θ x (k + 1) := rfl

/-- The empty digit sum `sumDigits θ x 0` equals `0`. -/
@[simp] theorem sumDigits_zero (θ x : ℝ) : sumDigits θ x 0 = 0 := by simp [sumDigits]

/-- Successor recurrence for `sumDigits`. -/
@[simp] theorem sumDigits_succ (θ x : ℝ) (n : ℕ) :
    sumDigits θ x (n + 1) = sumDigits θ x n + ThetaExpansion.natDigit θ x (n + 1) := by
  simp [sumDigits, Finset.sum_range_succ]

/-- Maximum of the first `n` $\theta$-expansion digits of `x`:
$L_{n,\theta}(x) = \max_{1 \le k \le n} \ell_k(x)$ (with $L_{0,\theta}(x) = 0$). -/
noncomputable def maxDigit (θ x : ℝ) (n : ℕ) : ℕ :=
  (Finset.range n).sup fun k ↦ ThetaExpansion.natDigit θ x (k + 1)

/-- Definitional unfolding of `maxDigit`. -/
theorem maxDigit_def (θ x : ℝ) (n : ℕ) :
    maxDigit θ x n = (Finset.range n).sup fun k ↦ ThetaExpansion.natDigit θ x (k + 1) := rfl

/-- The empty digit maximum `maxDigit θ x 0` equals `0`. -/
@[simp] theorem maxDigit_zero (θ x : ℝ) : maxDigit θ x 0 = 0 := by simp [maxDigit]

/-- Successor recurrence for `maxDigit`. -/
@[simp] theorem maxDigit_succ (θ x : ℝ) (n : ℕ) :
    maxDigit θ x (n + 1) = max (maxDigit θ x n) (ThetaExpansion.natDigit θ x (n + 1)) := by
  simp [maxDigit, Finset.range_add_one, sup_comm]

/-- Relative digit growth ratio
$R_{n,\theta}(x) = \frac{L_{n,\theta}(x) \log n \log \log n}{S_{n,\theta}(x) - L_{n,\theta}(x)}$. -/
noncomputable def growthRatio (θ x : ℝ) (n : ℕ) : ℝ :=
  ((maxDigit θ x n : ℝ) * Real.log n * Real.log (Real.log n)) /
    ((sumDigits θ x n : ℝ) - (maxDigit θ x n : ℝ))

/-- Definitional unfolding of `growthRatio`. -/
theorem growthRatio_def (θ x : ℝ) (n : ℕ) :
    growthRatio θ x n =
      ((maxDigit θ x n : ℝ) * Real.log n * Real.log (Real.log n)) /
        ((sumDigits θ x n : ℝ) - (maxDigit θ x n : ℝ)) := rfl

/-- Growth rate level set $E_\theta(\alpha)$ of irrational numbers $x \in [0, \theta]$ with
non-terminating $\theta$-expansion and $\lim_{n \to \infty} R_{n,\theta}(x) = \alpha$. -/
def levelSet (θ α : ℝ) : Set ℝ :=
  {x ∈ Set.Icc 0 θ | Irrational x ∧ ThetaExpansion.InfiniteExpansion θ x ∧
    Filter.Tendsto (growthRatio θ x) Filter.atTop (nhds α)}

/-- Definitional unfolding of `levelSet`. -/
theorem levelSet_def (θ α : ℝ) :
    levelSet θ α = {x ∈ Set.Icc 0 θ | Irrational x ∧ ThetaExpansion.InfiniteExpansion θ x ∧
      Filter.Tendsto (growthRatio θ x) Filter.atTop (nhds α)} := rfl

/-- Membership characterization for `levelSet`. -/
@[simp] theorem mem_levelSet_iff {θ α x : ℝ} :
    x ∈ levelSet θ α ↔ (0 ≤ x ∧ x ≤ θ) ∧ Irrational x ∧ ThetaExpansion.InfiniteExpansion θ x ∧
      Filter.Tendsto (growthRatio θ x) Filter.atTop (nhds α) := by
  simp [levelSet]

/-! ### Sparse Insertion Sequence $n_k = \lfloor \exp(k^{3/4}) \rfloor$ -/

/-- Sparse insertion index sequence $n_k = \lfloor \exp(k^{3/4}) \rfloor$. -/
noncomputable def sparseSeq (k : ℕ) : ℕ :=
  Nat.floor (Real.exp ((k : ℝ) ^ ((3 : ℝ) / 4)))

/-- Definitional unfolding of `sparseSeq`. -/
theorem sparseSeq_def (k : ℕ) :
    sparseSeq k = Nat.floor (Real.exp ((k : ℝ) ^ ((3 : ℝ) / 4))) := rfl

private lemma rpow_fourth_four {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 4)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma rpow_fourth_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 4)) ^ 3 = x ^ ((3 : ℝ) / 4) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma rpow_three_fourths_sub_bounds {k : ℕ} (hk : 1 ≤ k) :
    3 / (4 * ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ≤
        ((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - (k : ℝ) ^ ((3 : ℝ) / 4) ∧
      ((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - (k : ℝ) ^ ((3 : ℝ) / 4) ≤
        3 / (4 * (k : ℝ) ^ ((1 : ℝ) / 4)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  set a : ℝ := (k : ℝ) ^ ((1 : ℝ) / 4); set b : ℝ := ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hk_pos _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hk1_pos _
  have hb4_sub : b ^ 4 - a ^ 4 = 1 := by
    rw [rpow_fourth_four hk1_pos.le, rpow_fourth_four hk_pos.le]; push_cast; ring
  rw [← rpow_fourth_three hk_pos.le, ← rpow_fourth_three hk1_pos.le]
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have hid : 4 * b * (b ^ 3 - a ^ 3) =
        3 * (b ^ 4 - a ^ 4) + (b - a) ^ 2 * (b ^ 2 + 2 * b * a + 3 * a ^ 2) := by ring
    have hsq : 0 ≤ (b - a) ^ 2 * (b ^ 2 + 2 * b * a + 3 * a ^ 2) := by positivity
    linarith
  · rw [le_div_iff₀ (by positivity)]
    have hid : 3 * (b ^ 4 - a ^ 4) - 4 * a * (b ^ 3 - a ^ 3) =
        (b - a) ^ 2 * (3 * b ^ 2 + 2 * b * a + a ^ 2) := by ring
    have hsq : 0 ≤ (b - a) ^ 2 * (3 * b ^ 2 + 2 * b * a + a ^ 2) := by positivity
    linarith

private lemma eight_mul_div_three_le_exp {u : ℝ} (hu : 1 ≤ u) :
    8 / 3 * u < Real.exp u := by
  have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ u) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hsum
  norm_num [Nat.factorial] at hsum
  nlinarith [sq_nonneg (u - 1), mul_nonneg (by linarith : 0 ≤ u - 1) (sq_nonneg (u - 1))]

private lemma succ_rpow_le_two_mul {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((k + 1 : ℕ) : ℝ) ^ p ≤ 2 * (k : ℝ) ^ p := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : k + 1 ≤ 2 * k)
  have h2 : (2 : ℝ) ^ p ≤ 2 := by
    calc (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
      _ = 2 := Real.rpow_one 2
  calc ((k + 1 : ℕ) : ℝ) ^ p ≤ (2 * (k : ℝ)) ^ p := Real.rpow_le_rpow (by positivity) hk1_le hp0
    _ = (2 : ℝ) ^ p * (k : ℝ) ^ p := Real.mul_rpow (by norm_num) hk_pos.le
    _ ≤ 2 * (k : ℝ) ^ p := by gcongr

/-- The sparse insertion sequence `sparseSeq` is strictly increasing. -/
theorem strictMono_sparseSeq : StrictMono sparseSeq := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : sparseSeq 0 = 1 := by simp [sparseSeq]
    have h1 : 2 ≤ sparseSeq 1 := by
      rw [sparseSeq_def]; refine Nat.le_floor ?_; simp only [Nat.cast_one, Real.one_rpow]
      simpa using (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1)
    change sparseSeq 0 < sparseSeq 1; omega
  · rw [sparseSeq_def, sparseSeq_def]
    set u : ℝ := (k : ℝ) ^ ((3 : ℝ) / 4); set v : ℝ := ((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_ge : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hu1 : 1 ≤ u := Real.one_le_rpow hk1_ge (by norm_num)
    have hdiff_ge := (rpow_three_fourths_sub_bounds hk).1
    have hb_le := succ_rpow_le_two_mul hk (p := (1 : ℝ) / 4) (by norm_num) (by norm_num)
    have ha_le_u : (k : ℝ) ^ ((1 : ℝ) / 4) ≤ u :=
      Real.rpow_le_rpow_of_exponent_le hk1_ge (by norm_num)
    have hb_pos : 0 < ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by positivity) _
    have hexp_nn : 0 ≤ Real.exp u := (Real.exp_pos u).le
    have huv_prod : 1 ≤ Real.exp u * (v - u) := by
      calc (1 : ℝ) = (8 / 3 * u) * (3 / (4 * (2 * u))) := by
            have hu0 : u ≠ 0 := by positivity
            field_simp; ring
        _ ≤ Real.exp u * (3 / (4 * ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4))) := by
            have h1 := (eight_mul_div_three_le_exp hu1).le
            have h2 : 3 / (4 * (2 * u)) ≤ 3 / (4 * ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
              gcongr; linarith
            gcongr
        _ ≤ Real.exp u * (v - u) := by gcongr
    have hexp_diff : 1 ≤ Real.exp v - Real.exp u := by
      have hsub : v - u ≤ Real.exp (v - u) - 1 := by linarith [Real.add_one_le_exp (v - u)]
      calc (1 : ℝ) ≤ Real.exp u * (v - u) := huv_prod
        _ ≤ Real.exp u * (Real.exp (v - u) - 1) := mul_le_mul_of_nonneg_left hsub hexp_nn
        _ = Real.exp v - Real.exp u := by rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    have hfl_le : ((Nat.floor (Real.exp u) + 1 : ℕ) : ℝ) ≤ Real.exp v := by
      have h1 : (Nat.floor (Real.exp u) : ℝ) ≤ Real.exp u := Nat.floor_le hexp_nn
      push_cast; linarith
    exact Nat.lt_of_succ_le (Nat.le_floor hfl_le)

/-- Lower bound `k + 1 ≤ sparseSeq k` for all `k : ℕ`. -/
theorem succ_le_sparseSeq (k : ℕ) : k + 1 ≤ sparseSeq k := by
  induction k with
  | zero => simp [sparseSeq]
  | succ k ih =>
    have hlt : sparseSeq k < sparseSeq (k + 1) := strictMono_sparseSeq (Nat.lt_succ_self k)
    omega

/-- Every value `sparseSeq k` is strictly positive. -/
theorem sparseSeq_pos (k : ℕ) : 0 < sparseSeq k :=
  Nat.lt_of_lt_of_le (Nat.succ_pos k) (succ_le_sparseSeq k)

/-- For `k ≥ 2`, `3 ≤ sparseSeq k`. -/
theorem three_le_sparseSeq {k : ℕ} (hk : 2 ≤ k) : 3 ≤ sparseSeq k :=
  le_trans (by omega) (succ_le_sparseSeq k)

/-- `sparseSeq k` diverges to `+∞` as `k → ∞`. -/
theorem tendsto_sparseSeq_atTop :
    Filter.Tendsto sparseSeq Filter.atTop Filter.atTop :=
  strictMono_sparseSeq.tendsto_atTop

private lemma sparseSeq_diff_div_le {k : ℕ} (hk : 1 ≤ k) :
    ((sparseSeq (k + 1) - sparseSeq k : ℕ) : ℝ) / (sparseSeq k : ℝ) ≤
      8 / (k : ℝ) ^ ((1 : ℝ) / 4) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_ge : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hle : sparseSeq k ≤ sparseSeq (k + 1) := strictMono_sparseSeq.monotone (Nat.le_succ k)
  have hpos : (0 : ℝ) < sparseSeq k := Nat.cast_pos.mpr (sparseSeq_pos k)
  set u : ℝ := (k : ℝ) ^ ((3 : ℝ) / 4); set v : ℝ := ((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4)
  have hu1 : 1 ≤ u := Real.one_le_rpow hk1_ge (by norm_num)
  have heu_gt2 : 2 < Real.exp u := by
    have h1 : Real.exp 1 ≤ Real.exp u := Real.exp_le_exp.mpr hu1; linarith [Real.exp_one_gt_d9]
  have hnk_gt : Real.exp u - 1 < (sparseSeq k : ℝ) := by
    rw [sparseSeq_def]; linarith [Nat.lt_floor_add_one (Real.exp u)]
  have hnk_half : Real.exp u / 2 < (sparseSeq k : ℝ) := by linarith
  have hnk1_le : (sparseSeq (k + 1) : ℝ) ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
  have hδ_le := (rpow_three_fourths_sub_bounds hk).2
  have ha1 : 1 ≤ (k : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hk1_ge (by norm_num)
  have hδ_lt1 : v - u ≤ 3 / 4 := by
    calc v - u ≤ 3 / (4 * (k : ℝ) ^ ((1 : ℝ) / 4)) := hδ_le
      _ ≤ 3 / (4 * 1) := by gcongr
      _ = 3 / 4 := by norm_num
  have hexp_δ : Real.exp (v - u) - 1 ≤ 3 / (k : ℝ) ^ ((1 : ℝ) / 4) := by
    have hneg := Real.add_one_le_exp (-(v - u)); have hpos_sub : 0 < 1 - (v - u) := by linarith
    have hexp_inv : Real.exp (v - u) ≤ 1 / (1 - (v - u)) := by
      rw [Real.exp_neg] at hneg; rw [le_div_iff₀ hpos_sub]
      have hexp_pos : 0 < Real.exp (v - u) := Real.exp_pos _
      calc Real.exp (v - u) * (1 - (v - u))
          ≤ Real.exp (v - u) * (Real.exp (v - u))⁻¹ := by gcongr; linarith
        _ = 1 := mul_inv_cancel₀ hexp_pos.ne'
    calc Real.exp (v - u) - 1 ≤ 1 / (1 - (v - u)) - 1 := by linarith
      _ = (v - u) / (1 - (v - u)) := by have hne := hpos_sub.ne'; field_simp; ring
      _ ≤ (3 / (4 * (k : ℝ) ^ ((1 : ℝ) / 4))) / (1 / 4) := by
        have hquarter : (1 : ℝ) / 4 ≤ 1 - (v - u) := by linarith
        gcongr
      _ = 3 / (k : ℝ) ^ ((1 : ℝ) / 4) := by
        have ha0 : (k : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
        field_simp
  have heu_ge_a : (k : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.exp u := by
    have ha_le_u : (k : ℝ) ^ ((1 : ℝ) / 4) ≤ u :=
      Real.rpow_le_rpow_of_exponent_le hk1_ge (by norm_num)
    linarith [Real.add_one_le_exp u]
  have hnum_le : ((sparseSeq (k + 1) - sparseSeq k : ℕ) : ℝ) ≤
      Real.exp u * (3 / (k : ℝ) ^ ((1 : ℝ) / 4)) + 1 := by
    rw [Nat.cast_sub hle]
    have hexp_eq : Real.exp v - Real.exp u = Real.exp u * (Real.exp (v - u) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    have hexp_nn : 0 ≤ Real.exp u := (Real.exp_pos u).le
    calc (sparseSeq (k + 1) : ℝ) - (sparseSeq k : ℝ) ≤ Real.exp v - (Real.exp u - 1) := by linarith
      _ = Real.exp u * (Real.exp (v - u) - 1) + 1 := by rw [← hexp_eq]; ring
      _ ≤ Real.exp u * (3 / (k : ℝ) ^ ((1 : ℝ) / 4)) + 1 := by gcongr
  have hnum_nn : 0 ≤ ((sparseSeq (k + 1) - sparseSeq k : ℕ) : ℝ) := Nat.cast_nonneg _
  have heu_half_pos : 0 < Real.exp u / 2 := by positivity
  calc ((sparseSeq (k + 1) - sparseSeq k : ℕ) : ℝ) / (sparseSeq k : ℝ)
      ≤ (Real.exp u * (3 / (k : ℝ) ^ ((1 : ℝ) / 4)) + 1) / (Real.exp u / 2) := by gcongr
    _ = 6 / (k : ℝ) ^ ((1 : ℝ) / 4) + 2 / Real.exp u := by
        have heu0 : Real.exp u ≠ 0 := (Real.exp_pos u).ne'; field_simp; ring
    _ ≤ 6 / (k : ℝ) ^ ((1 : ℝ) / 4) + 2 / (k : ℝ) ^ ((1 : ℝ) / 4) := by
        have ha_pos : 0 < (k : ℝ) ^ ((1 : ℝ) / 4) := by positivity
        gcongr
    _ = 8 / (k : ℝ) ^ ((1 : ℝ) / 4) := by ring

private lemma tendsto_natCast_rpow_neg {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ p)⁻¹) Filter.atTop (nhds 0) :=
  (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop |>.inv_tendsto_atTop

/-- Relative gap `(n_{k+1} - n_k) / n_k` tends to `0` as `k → ∞`. -/
theorem tendsto_sparseSeq_diff_div :
    Filter.Tendsto
      (fun k : ℕ ↦ ((sparseSeq (k + 1) - sparseSeq k : ℕ) : ℝ) / (sparseSeq k : ℝ))
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [div_eq_mul_inv] using
      (tendsto_natCast_rpow_neg (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 8)
    (Filter.Eventually.of_forall fun k ↦ by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  simpa [div_eq_mul_inv] using sparseSeq_diff_div_le hk

private lemma log_sparseSeq_diff_le {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ Real.log (sparseSeq (k + 1)) - Real.log (sparseSeq k) ∧
      Real.log (sparseSeq (k + 1)) - Real.log (sparseSeq k) ≤ 8 / (k : ℝ) ^ ((1 : ℝ) / 4) := by
  have hk_pos : (0 : ℝ) < sparseSeq k := Nat.cast_pos.mpr (sparseSeq_pos k)
  have hk1_pos : (0 : ℝ) < sparseSeq (k + 1) := Nat.cast_pos.mpr (sparseSeq_pos (k + 1))
  have hle : sparseSeq k ≤ sparseSeq (k + 1) := strictMono_sparseSeq.monotone (Nat.le_succ k)
  refine ⟨sub_nonneg.mpr (Real.log_le_log hk_pos (Nat.cast_le.mpr hle)), ?_⟩
  rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
  calc Real.log ((sparseSeq (k + 1) : ℝ) / (sparseSeq k : ℝ))
      ≤ (sparseSeq (k + 1) : ℝ) / (sparseSeq k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    _ = ((sparseSeq (k + 1) - sparseSeq k : ℕ) : ℝ) / (sparseSeq k : ℝ) := by
        rw [Nat.cast_sub hle]; have hne : (sparseSeq k : ℝ) ≠ 0 := hk_pos.ne'; field_simp
    _ ≤ 8 / (k : ℝ) ^ ((1 : ℝ) / 4) := sparseSeq_diff_div_le hk

/-- Difference `log n_{k+1} - log n_k` tends to `0` as `k → ∞`. -/
theorem tendsto_log_sparseSeq_diff :
    Filter.Tendsto (fun k : ℕ ↦ Real.log (sparseSeq (k + 1)) - Real.log (sparseSeq k))
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [div_eq_mul_inv] using
      (tendsto_natCast_rpow_neg (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 8) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk; exact (log_sparseSeq_diff_le hk).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    simpa [div_eq_mul_inv] using (log_sparseSeq_diff_le hk).2

private lemma log_sparseSeq_pos {k : ℕ} (hk : 2 ≤ k) : 1 < Real.log (sparseSeq k) := by
  have h3 : (3 : ℝ) ≤ sparseSeq k := Nat.cast_le.mpr (three_le_sparseSeq hk)
  have hexp : Real.exp 1 < sparseSeq k := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) h3
  rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hexp

private lemma log_log_sparseSeq_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < Real.log (Real.log (sparseSeq k)) :=
  Real.log_pos (log_sparseSeq_pos hk)

private lemma log_sparseSeq_le_rpow (k : ℕ) :
    Real.log (sparseSeq k) ≤ (k : ℝ) ^ ((3 : ℝ) / 4) := by
  have hpos : (0 : ℝ) < sparseSeq k := Nat.cast_pos.mpr (sparseSeq_pos k)
  calc Real.log (sparseSeq k) ≤ Real.log (Real.exp ((k : ℝ) ^ ((3 : ℝ) / 4))) :=
        Real.log_le_log hpos (Nat.floor_le (Real.exp_pos _).le)
    _ = (k : ℝ) ^ ((3 : ℝ) / 4) := Real.log_exp _

private lemma log_le_eight_rpow_one_eighth {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 8 * y ^ ((1 : ℝ) / 8) := by
  have hy8 : 0 < y ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hy _
  have hpow : (y ^ ((1 : ℝ) / 8)) ^ 8 = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num
  have hlog : Real.log y = 8 * Real.log (y ^ ((1 : ℝ) / 8)) := by
    conv_lhs => rw [← hpow]
    rw [Real.log_pow]; norm_num
  rw [hlog]; linarith [Real.log_le_sub_one_of_pos hy8]

private lemma log_log_sparseSeq_diff_le {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ Real.log (sparseSeq (k + 1)) * Real.log (Real.log (sparseSeq (k + 1))) -
        Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)) ∧
      Real.log (sparseSeq (k + 1)) * Real.log (Real.log (sparseSeq (k + 1))) -
        Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)) ≤
        136 / (k : ℝ) ^ ((1 : ℝ) / 8) := by
  have hk1 : 1 ≤ k := by omega
  have hkk1 : 2 ≤ k + 1 := by omega
  set u : ℝ := Real.log (sparseSeq k); set v : ℝ := Real.log (sparseSeq (k + 1))
  have hu1 : 1 < u := log_sparseSeq_pos hk; have hv1 : 1 < v := log_sparseSeq_pos hkk1
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hlv_pos : 0 < Real.log v := log_log_sparseSeq_pos hkk1
  have huv_diff := log_sparseSeq_diff_le hk1
  have hluv_le : Real.log u ≤ Real.log v := Real.log_le_log hu_pos (by linarith [huv_diff.1])
  refine ⟨?_, ?_⟩
  · have hid : v * Real.log v - u * Real.log u =
        (v - u) * Real.log v + u * (Real.log v - Real.log u) := by ring
    have h1 := mul_nonneg huv_diff.1 hlv_pos.le
    have h2 := mul_nonneg hu_pos.le (sub_nonneg.mpr hluv_le); linarith
  · have hterm2 : u * (Real.log v - Real.log u) ≤ v - u := by
      rw [← Real.log_div hv_pos.ne' hu_pos.ne']
      calc u * Real.log (v / u) ≤ u * (v / u - 1) := by
            gcongr; exact Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
        _ = v - u := by have hu0 : u ≠ 0 := hu_pos.ne'; field_simp
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_ge : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
    have hlv_le : Real.log v ≤ 16 * (k : ℝ) ^ ((1 : ℝ) / 8) := by
      have hv_le_k1 : v ≤ ((k + 1 : ℕ) : ℝ) := by
        calc v ≤ ((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := log_sparseSeq_le_rpow (k + 1)
          _ ≤ ((k + 1 : ℕ) : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by push_cast; linarith) (by norm_num)
          _ = ((k + 1 : ℕ) : ℝ) := Real.rpow_one _
      have hlog_v := Real.log_le_log hv_pos hv_le_k1
      have hlog_k1 := log_le_eight_rpow_one_eighth (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))
      have hrpow_k1 := succ_rpow_le_two_mul hk1 (p := (1 : ℝ) / 8) (by norm_num) (by norm_num)
      linarith
    have hk_eighth : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 8) := Real.one_le_rpow hk1_ge (by norm_num)
    have hrpow_mul : (k : ℝ) ^ ((1 : ℝ) / 8) * (k : ℝ) ^ ((1 : ℝ) / 8) =
        (k : ℝ) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hk_pos]; norm_num
    calc v * Real.log v - u * Real.log u
        = (v - u) * (Real.log v + 1) - ((v - u) - u * (Real.log v - Real.log u)) := by ring
      _ ≤ (v - u) * (Real.log v + 1) := by linarith
      _ ≤ (8 / (k : ℝ) ^ ((1 : ℝ) / 4)) * (16 * (k : ℝ) ^ ((1 : ℝ) / 8) + 1) := by
        gcongr; exact huv_diff.2
      _ ≤ (8 / (k : ℝ) ^ ((1 : ℝ) / 4)) * (17 * (k : ℝ) ^ ((1 : ℝ) / 8)) := by gcongr; linarith
      _ = 136 / (k : ℝ) ^ ((1 : ℝ) / 8) := by
        have h1 : (k : ℝ) ^ ((1 : ℝ) / 8) ≠ 0 := by positivity
        rw [← hrpow_mul]; field_simp; norm_num

/-- Difference `log n_{k+1} log log n_{k+1} - log n_k log log n_k` tends to `0` as `k → ∞`. -/
theorem tendsto_log_log_sparseSeq_diff :
    Filter.Tendsto
      (fun k : ℕ ↦
        Real.log (sparseSeq (k + 1)) * Real.log (Real.log (sparseSeq (k + 1))) -
          Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)))
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [div_eq_mul_inv] using
      (tendsto_natCast_rpow_neg (by norm_num : (0 : ℝ) < 1 / 8)).const_mul 136) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with k hk; exact (log_log_sparseSeq_diff_le hk).1
  · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    simpa [div_eq_mul_inv] using (log_log_sparseSeq_diff_le hk).2

/-! ### Technical Threshold Conditions (A), (B), and (C) -/

/-- Technical condition (A):
$M + 1 < \frac{\alpha m (n_k - 1)}{\log n_k \log \log n_k}$. -/
def CondA (m M : ℕ) (α : ℝ) (k : ℕ) : Prop :=
  (M : ℝ) + 1 < α * (m : ℝ) * ((sparseSeq k : ℝ) - 1) /
    (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)))

/-- Definitional unfolding of `CondA`. -/
theorem condA_def (m M : ℕ) (α : ℝ) (k : ℕ) :
    CondA m M α k =
      ((M : ℝ) + 1 < α * (m : ℝ) * ((sparseSeq k : ℝ) - 1) /
        (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)))) := rfl

/-- Technical condition (B):
$\log n_{k+1} \log \log n_{k+1} - \log n_k \log \log n_k < \alpha / 2$. -/
def CondB (α : ℝ) (k : ℕ) : Prop :=
  Real.log (sparseSeq (k + 1)) * Real.log (Real.log (sparseSeq (k + 1))) -
    Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)) < α / 2

/-- Definitional unfolding of `CondB`. -/
theorem condB_def (α : ℝ) (k : ℕ) :
    CondB α k =
      (Real.log (sparseSeq (k + 1)) * Real.log (Real.log (sparseSeq (k + 1))) -
        Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)) < α / 2) := rfl

/-- Technical condition (C):
$n_{k+1} - n_k < n_k / k^{1/8}$. -/
def CondC (k : ℕ) : Prop :=
  ((sparseSeq (k + 1) - sparseSeq k : ℕ) : ℝ) <
    (sparseSeq k : ℝ) / ((k : ℝ) ^ ((1 : ℝ) / 8))

/-- Definitional unfolding of `CondC`. -/
theorem condC_def (k : ℕ) :
    CondC k =
      (((sparseSeq (k + 1) - sparseSeq k : ℕ) : ℝ) <
        (sparseSeq k : ℝ) / ((k : ℝ) ^ ((1 : ℝ) / 8))) := rfl

private lemma log_mul_log_log_le_sq {k : ℕ} (hk : 2 ≤ k) :
    Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)) ≤ (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1_ge : (1 : ℝ) ≤ k := by norm_cast; omega
  have hu1 : 1 < Real.log (sparseSeq k) := log_sparseSeq_pos hk
  have hlog_le : Real.log (sparseSeq k) ≤ k := by
    calc Real.log (sparseSeq k) ≤ (k : ℝ) ^ ((3 : ℝ) / 4) := log_sparseSeq_le_rpow k
      _ ≤ (k : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1_ge (by norm_num)
      _ = k := Real.rpow_one k
  have hloglog_le : Real.log (Real.log (sparseSeq k)) ≤ k :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hll_pos : 0 < Real.log (Real.log (sparseSeq k)) := log_log_sparseSeq_pos hk
  calc Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)) ≤ (k : ℝ) * (k : ℝ) := by gcongr
    _ = (k : ℝ) ^ 2 := by ring

private lemma cube_div_24_lt_sparseSeq_sub_one {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ 3 / 24 < (sparseSeq k : ℝ) - 1 := by
  set u : ℝ := (k : ℝ) ^ ((3 : ℝ) / 4)
  have hk1_ge : (1 : ℝ) ≤ k := by norm_cast; omega
  have hu1 : 1 ≤ u := Real.one_le_rpow hk1_ge (by norm_num)
  have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ u) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hsum
  norm_num [Nat.factorial] at hsum
  have hu4 : u ^ 4 = (k : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hu2_nn : 0 ≤ u ^ 2 / 2 := by positivity
  have hu3_nn : 0 ≤ u ^ 3 / 6 := by positivity
  have hexp_gt : 2 + (k : ℝ) ^ 3 / 24 ≤ Real.exp u := by rw [← hu4]; linarith
  have hfl : Real.exp u - 1 < (sparseSeq k : ℝ) := by
    rw [sparseSeq_def]; linarith [Nat.lt_floor_add_one (Real.exp u)]
  linarith

private lemma log_mul_log_log_div_sumDigits_tendsto {m : ℕ} (hm : 0 < m) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k))) /
          ((m : ℝ) * ((sparseSeq k : ℝ) - 1)))
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [div_eq_mul_inv] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul 24) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have h1 : 0 < Real.log (sparseSeq k) := by linarith [log_sparseSeq_pos hk]
    have h2 : 0 < Real.log (Real.log (sparseSeq k)) := log_log_sparseSeq_pos hk
    have h3 : (3 : ℝ) ≤ sparseSeq k := Nat.cast_le.mpr (three_le_sparseSeq hk)
    have hsub : 0 < (sparseSeq k : ℝ) - 1 := by linarith
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hk_pos : (0 : ℝ) < k := by positivity
    have hnum_le := log_mul_log_log_le_sq hk; have h1 := cube_div_24_lt_sparseSeq_sub_one hk
    have hsub_nn : 0 ≤ (sparseSeq k : ℝ) - 1 := by
      have h3 : (3 : ℝ) ≤ sparseSeq k := Nat.cast_le.mpr (three_le_sparseSeq hk); linarith
    have hden_gt : (k : ℝ) ^ 3 / 24 < (m : ℝ) * ((sparseSeq k : ℝ) - 1) := by
      have h2 := le_mul_of_one_le_left hsub_nn hm1; linarith
    have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hdiv := (div_le_div₀ (by positivity) hnum_le (by positivity) hden_gt.le).trans_eq
      (by field_simp : (k : ℝ) ^ 2 / ((k : ℝ) ^ 3 / 24) = 24 / (k : ℝ))
    simpa [div_eq_mul_inv] using hdiv

/-- Existence of a threshold `N₀ ≥ 2` from which technical conditions (A), (B), and (C) all hold
simultaneously. -/
theorem exists_technical_threshold {m : ℕ} (hm : 0 < m) (M : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ k, N₀ ≤ k → CondA m M α k ∧ CondB α k ∧ CondC k := by
  have hA_ev : ∀ᶠ k in Filter.atTop, CondA m M α k := by
    have ht := log_mul_log_log_div_sumDigits_tendsto hm
    filter_upwards [ht.eventually (gt_mem_nhds (by positivity : 0 < α / ((M : ℝ) + 1))),
      Filter.eventually_ge_atTop 2] with k hlt hk
    rw [condA_def]
    have hD_pos := mul_pos (by linarith [log_sparseSeq_pos hk] : 0 < Real.log (sparseSeq k))
      (log_log_sparseSeq_pos hk)
    have h3 : (3 : ℝ) ≤ sparseSeq k := Nat.cast_le.mpr (three_le_sparseSeq hk)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hden_pos : 0 < (m : ℝ) * ((sparseSeq k : ℝ) - 1) := by
      have : 0 < (sparseSeq k : ℝ) - 1 := by linarith
      positivity
    rw [lt_div_iff₀ hD_pos]
    have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ hden_pos hM1] at hlt; nlinarith
  have hB_ev : ∀ᶠ k in Filter.atTop, CondB α k :=
    tendsto_log_log_sparseSeq_diff.eventually (gt_mem_nhds (by linarith : 0 < α / 2))
  have hC_ev : ∀ᶠ k in Filter.atTop, CondC k := by
    have ht : Filter.Tendsto (fun k : ℕ ↦ (8 : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 8))
        Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_natCast_rpow_neg (by norm_num : (0 : ℝ) < 1 / 8)).const_mul 8
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), Filter.eventually_ge_atTop 1]
      with k hlt hk
    rw [condC_def]
    have hk_pos : (0 : ℝ) < k := by positivity
    have hnk_pos : (0 : ℝ) < sparseSeq k := Nat.cast_pos.mpr (sparseSeq_pos k)
    have h8_pos : 0 < (k : ℝ) ^ ((1 : ℝ) / 8) := by positivity
    have hrpow_mul : (k : ℝ) ^ ((1 : ℝ) / 8) * (k : ℝ) ^ ((1 : ℝ) / 8) =
        (k : ℝ) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hk_pos]; norm_num
    have hlt_div : ((sparseSeq (k + 1) - sparseSeq k : ℕ) : ℝ) / (sparseSeq k : ℝ) <
        1 / (k : ℝ) ^ ((1 : ℝ) / 8) := by
      calc ((sparseSeq (k + 1) - sparseSeq k : ℕ) : ℝ) / (sparseSeq k : ℝ)
          ≤ 8 / (k : ℝ) ^ ((1 : ℝ) / 4) := sparseSeq_diff_div_le hk
        _ = (8 / (k : ℝ) ^ ((1 : ℝ) / 8)) / (k : ℝ) ^ ((1 : ℝ) / 8) := by
          have h0 : (k : ℝ) ^ ((1 : ℝ) / 8) ≠ 0 := h8_pos.ne'; rw [← hrpow_mul]; field_simp
        _ < 1 / (k : ℝ) ^ ((1 : ℝ) / 8) := by gcongr
    rwa [div_lt_iff₀ hnk_pos, one_div_mul_eq_div] at hlt_div
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop 2).and (hA_ev.and (hB_ev.and hC_ev)))
  exact ⟨N₀, (hN₀ N₀ le_rfl).1, fun k hk ↦ (hN₀ k hk).2⟩

private lemma half_sqrt_le_log_mul_log_log {k : ℕ} (hk : 16 ≤ k) :
    (1 / 2 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) ≤
      Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk16 : (16 : ℝ) ≤ k := by norm_cast
  have hu_ge8 : (8 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 4) := by
    calc (8 : ℝ) = (16 : ℝ) ^ ((3 : ℝ) / 4) := by norm_num
      _ ≤ (k : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) hk16 (by norm_num)
  set u : ℝ := (k : ℝ) ^ ((3 : ℝ) / 4)
  have hexp_ge : 2 * Real.exp (u - 1) ≤ Real.exp u := by
    have he1 : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc 2 * Real.exp (u - 1) ≤ Real.exp 1 * Real.exp (u - 1) := by gcongr
      _ = Real.exp u := by rw [← Real.exp_add]; ring_nf
  have hfl : Real.exp u - 1 < (sparseSeq k : ℝ) := by
    rw [sparseSeq_def]; linarith [Nat.lt_floor_add_one (Real.exp u)]
  have heu_gt2 : 2 < Real.exp u := by linarith [Real.add_one_le_exp u]
  have hnk_ge : Real.exp (u - 1) ≤ (sparseSeq k : ℝ) := by linarith
  have hlog_nk : u - 1 ≤ Real.log (sparseSeq k) := by
    rw [← Real.log_exp (u - 1)]; exact Real.log_le_log (Real.exp_pos _) hnk_ge
  have hlog_nk_half : (1 / 2 : ℝ) * u ≤ Real.log (sparseSeq k) := by linarith
  have hlog_nk_ge4 : (4 : ℝ) ≤ Real.log (sparseSeq k) := by linarith
  have hloglog_ge1 : (1 : ℝ) ≤ Real.log (Real.log (sparseSeq k)) := by
    have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (he1.trans hlog_nk_ge4)
  have hhalf_le_u : (k : ℝ) ^ ((1 : ℝ) / 2) ≤ u :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  calc (1 / 2 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) ≤ (1 / 2 : ℝ) * u := by gcongr
    _ ≤ Real.log (sparseSeq k) := hlog_nk_half
    _ = Real.log (sparseSeq k) * 1 := (mul_one _).symm
    _ ≤ Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)) := by gcongr

/-- Existence of a strong threshold `N₀ ≥ 16` satisfying (A), (B), (C) for all `k ≥ N₀` together
with `α * max M 1 ≤ log n_{N₀} * log log n_{N₀}`. -/
theorem exists_strong_threshold {m : ℕ} (hm : 0 < m) (M : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ (∀ k, N₀ ≤ k → CondA m M α k ∧ CondB α k ∧ CondC k) ∧
      α * max (M : ℝ) 1 ≤ Real.log (sparseSeq N₀) * Real.log (Real.log (sparseSeq N₀)) := by
  obtain ⟨N₁, _, hN₁⟩ := exists_technical_threshold hm M hα
  set C : ℝ := 2 * (α * max (M : ℝ) 1); obtain ⟨N₂, hN₂⟩ := exists_nat_gt (C ^ 2)
  set N₀ : ℕ := max (max N₁ 16) N₂
  have hN₀_1 : N₁ ≤ N₀ := le_trans (le_max_left N₁ 16) (le_max_left _ N₂)
  have hN₀_16 : 16 ≤ N₀ := le_trans (le_max_right N₁ 16) (le_max_left _ N₂)
  have hN₀_2 : N₂ ≤ N₀ := le_max_right _ N₂
  refine ⟨N₀, hN₀_16, fun k hk ↦ hN₁ k (hN₀_1.trans hk), ?_⟩
  have hC_nn : 0 ≤ C := by positivity
  have hC_le_sqrt : C ≤ (N₀ : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : C ^ 2 < N₀ := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hN₀_2)
    rw [← Real.sqrt_sq hC_nn, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (by positivity) h1.le (by norm_num)
  have hbound := half_sqrt_le_log_mul_log_log hN₀_16; linarith

/-! ### Constructed Subsets and Admissible Prefixes -/

/-- Predicate asserting that index `i` belongs to the sparse insertion sequence
`{n_k}_{k ≥ N₀}`. -/
def IsInsertedIndex (N₀ i : ℕ) : Prop :=
  ∃ k : ℕ, N₀ ≤ k ∧ sparseSeq k = i

/-- Definitional unfolding of `IsInsertedIndex`. -/
theorem isInsertedIndex_def (N₀ i : ℕ) :
    IsInsertedIndex N₀ i = (∃ k : ℕ, N₀ ≤ k ∧ sparseSeq k = i) := rfl

/-- Inserted digit formula at position `n_k`:
$\lfloor \alpha (\sum_{j=1}^{n_k - 1} \ell_j(x)) / (\log n_k \log \log n_k) \rfloor$. -/
noncomputable def insertedFormula (θ x : ℝ) (α : ℝ) (k : ℕ) : ℕ :=
  Nat.floor (α * (sumDigits θ x (sparseSeq k - 1) : ℝ) /
    (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k))))

/-- Definitional unfolding of `insertedFormula`. -/
theorem insertedFormula_def (θ x : ℝ) (α : ℝ) (k : ℕ) :
    insertedFormula θ x α k =
      Nat.floor (α * (sumDigits θ x (sparseSeq k - 1) : ℝ) /
        (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)))) := rfl

/-- Constructed subset of points in `[0, θ]` having non-terminating $\theta$-expansions,
inserted digits given by `insertedFormula θ x α k` at `{n_k}_{k ≥ N₀}`, and digits in `[m, M]`
elsewhere (without yet intersecting with `Irrational`). -/
def rawConstructedSubset (θ : ℝ) (m M N₀ : ℕ) (α : ℝ) : Set ℝ :=
  {x ∈ Set.Icc 0 θ | ThetaExpansion.InfiniteExpansion θ x ∧
    (∀ k, N₀ ≤ k → ThetaExpansion.natDigit θ x (sparseSeq k) = insertedFormula θ x α k) ∧
    (∀ i, 1 ≤ i → ¬ IsInsertedIndex N₀ i →
      m ≤ ThetaExpansion.natDigit θ x i ∧ ThetaExpansion.natDigit θ x i ≤ M)}

/-- Definitional unfolding of `rawConstructedSubset`. -/
theorem rawConstructedSubset_def (θ : ℝ) (m M N₀ : ℕ) (α : ℝ) :
    rawConstructedSubset θ m M N₀ α =
      {x ∈ Set.Icc 0 θ | ThetaExpansion.InfiniteExpansion θ x ∧
        (∀ k, N₀ ≤ k → ThetaExpansion.natDigit θ x (sparseSeq k) = insertedFormula θ x α k) ∧
        (∀ i, 1 ≤ i → ¬ IsInsertedIndex N₀ i →
          m ≤ ThetaExpansion.natDigit θ x i ∧ ThetaExpansion.natDigit θ x i ≤ M)} := rfl

/-- Constructed subset $E_{M,\theta}(\alpha)$ obtained by intersecting `rawConstructedSubset` with
the irrational numbers. -/
def constructedSubset (θ : ℝ) (m M N₀ : ℕ) (α : ℝ) : Set ℝ :=
  {x ∈ rawConstructedSubset θ m M N₀ α | Irrational x}

/-- Definitional unfolding of `constructedSubset`. -/
theorem constructedSubset_def (θ : ℝ) (m M N₀ : ℕ) (α : ℝ) :
    constructedSubset θ m M N₀ α =
      {x ∈ rawConstructedSubset θ m M N₀ α | Irrational x} := rfl

/-- Membership characterization for `constructedSubset`. -/
@[simp] theorem mem_constructedSubset_iff {θ : ℝ} {m M N₀ : ℕ} {α x : ℝ} :
    x ∈ constructedSubset θ m M N₀ α ↔
      x ∈ rawConstructedSubset θ m M N₀ α ∧ Irrational x := Iff.rfl

/-- Admissibility predicate for a finite prefix `(a 1, ..., a n)` of length `n` with respect to
`E_{M,\theta}(\alpha)`. -/
def IsAdmissiblePrefix (m M N₀ : ℕ) (α : ℝ) (n : ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ k, N₀ ≤ k → sparseSeq k ≤ n →
    a (sparseSeq k) = Nat.floor
      (α * ((∑ i ∈ Finset.range (sparseSeq k - 1), a (i + 1) : ℕ) : ℝ) /
        (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k))))) ∧
  (∀ i, 1 ≤ i → i ≤ n → ¬ IsInsertedIndex N₀ i → m ≤ a i ∧ a i ≤ M)

/-- Definitional unfolding of `IsAdmissiblePrefix`. -/
theorem isAdmissiblePrefix_def (m M N₀ : ℕ) (α : ℝ) (n : ℕ) (a : ℕ → ℕ) :
    IsAdmissiblePrefix m M N₀ α n a =
      ((∀ k, N₀ ≤ k → sparseSeq k ≤ n →
        a (sparseSeq k) = Nat.floor
          (α * ((∑ i ∈ Finset.range (sparseSeq k - 1), a (i + 1) : ℕ) : ℝ) /
            (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k))))) ∧
      (∀ i, 1 ≤ i → i ≤ n → ¬ IsInsertedIndex N₀ i → m ≤ a i ∧ a i ≤ M)) := rfl

private lemma not_isInsertedIndex_one {N₀ : ℕ} (hN₀ : 2 ≤ N₀) : ¬ IsInsertedIndex N₀ 1 := by
  rintro ⟨k, hk, hsp⟩; have h3 := three_le_sparseSeq (hN₀.trans hk); omega

private lemma alpha_pos_of_condA {m M N₀ k : ℕ} (hN₀ : 2 ≤ N₀) (hk : N₀ ≤ k)
    {α : ℝ} (hA : CondA m M α k) : 0 < α := by
  have hk2 : 2 ≤ k := hN₀.trans hk
  have hD_pos := mul_pos (by linarith [log_sparseSeq_pos hk2] : 0 < Real.log (sparseSeq k))
    (log_log_sparseSeq_pos hk2)
  rw [condA_def] at hA; by_contra hle; push Not at hle
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : (3 : ℝ) ≤ sparseSeq k := Nat.cast_le.mpr (three_le_sparseSeq hk2)
  have hnum_np : α * (m : ℝ) * ((sparseSeq k : ℝ) - 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hle hm_nn) (by linarith)
  have hdiv_np := div_nonpos_of_nonpos_of_nonneg hnum_np hD_pos.le
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  linarith

private lemma floor_formula_ge_of_condA {m M N₀ k : ℕ} (hN₀ : 2 ≤ N₀) (hk : N₀ ≤ k)
    {α : ℝ} (hA : CondA m M α k) {S : ℕ} (hS : (sparseSeq k - 1) * m ≤ S) :
    M + 1 ≤ Nat.floor (α * (S : ℝ) /
      (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)))) := by
  have hk2 : 2 ≤ k := hN₀.trans hk
  have hD_pos := mul_pos (by linarith [log_sparseSeq_pos hk2] : 0 < Real.log (sparseSeq k))
    (log_log_sparseSeq_pos hk2)
  have hα_pos := alpha_pos_of_condA hN₀ hk hA; rw [condA_def] at hA
  have hS_real : ((sparseSeq k - 1 : ℕ) : ℝ) * (m : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hcast : ((sparseSeq k - 1 : ℕ) : ℝ) = (sparseSeq k : ℝ) - 1 := by
    rw [Nat.cast_sub (sparseSeq_pos k)]; simp
  have hmul : α * (m : ℝ) * ((sparseSeq k : ℝ) - 1) ≤ α * (S : ℝ) := by rw [← hcast]; nlinarith
  have hdiv : α * (m : ℝ) * ((sparseSeq k : ℝ) - 1) /
      (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k))) ≤
      α * (S : ℝ) / (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k))) := by gcongr
  refine Nat.le_floor ?_; push_cast; linarith

private lemma iterate_gaussMap_mobiusEval {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (w : ℕ → ℕ) :
    ∀ k : ℕ, (∀ i, 1 ≤ i → i ≤ k → m ≤ w i) →
      ∀ u : ℝ, 0 < u → u < θ →
        (ThetaExpansion.gaussMap θ)^[k] (ThetaExpansion.mobiusEval θ w k u) = u
  | 0, _, u, _, _ => by simp
  | k + 1, hw, u, hu0, huθ => by
    have hk1 : m ≤ w (k + 1) := hw (k + 1) (Nat.succ_pos k) le_rfl
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
    have hmθ_eq : (m : ℝ) * θ = 1 / θ := by
      have h1 : (m : ℝ) * θ ^ 2 = 1 := by rw [hθm, mul_one_div_cancel hm_ne]
      have hθ_ne : θ ≠ 0 := hθ0.ne'; field_simp; linarith
    have hw_real : (m : ℝ) ≤ (w (k + 1) : ℝ) := Nat.cast_le.mpr hk1
    have hden_gt : 1 / θ < (w (k + 1) : ℝ) * θ + u := by
      have hmul : (m : ℝ) * θ ≤ (w (k + 1) : ℝ) * θ := by gcongr
      linarith
    have hden_pos : 0 < (w (k + 1) : ℝ) * θ + u := by
      have : 0 < 1 / θ := by positivity
      linarith
    set v : ℝ := 1 / ((w (k + 1) : ℝ) * θ + u)
    have hv0 : 0 < v := by positivity
    have hvθ : v < θ := by
      rw [div_lt_iff₀ hden_pos]
      have h1 : 1 = θ * (1 / θ) := (mul_one_div_cancel hθ0.ne').symm
      have h2 : θ * (1 / θ) < θ * ((w (k + 1) : ℝ) * θ + u) := by gcongr
      linarith
    rw [ThetaExpansion.mobiusEval_succ θ w k hden_pos, Function.iterate_succ_apply',
      iterate_gaussMap_mobiusEval hθ0 hm0 hθm w k
        (fun i hi1 hik ↦ hw i hi1 (Nat.le_succ_of_le hik)) v hv0 hvθ,
      ThetaExpansion.gaussMap_of_mem ⟨hv0, hvθ.le⟩]
    have hinv_v : 1 / v = (w (k + 1) : ℝ) * θ + u := one_div_one_div _
    have htheta_v : 1 / (θ * v) = (w (k + 1) : ℝ) + u / θ := by
      have hθ_ne : θ ≠ 0 := hθ0.ne'; have hv_ne : v ≠ 0 := hv0.ne'
      rw [show 1 / (θ * v) = (1 / v) / θ by ring, hinv_v]; field_simp
    have hfl_eq : ⌊1 / (θ * v)⌋ = (w (k + 1) : ℤ) := by
      rw [htheta_v, Int.floor_eq_iff, Int.cast_natCast]
      exact ⟨by linarith [div_pos hu0 hθ0], by linarith [(div_lt_one hθ0).mpr huθ]⟩
    rw [hinv_v, hfl_eq, Int.cast_natCast]; ring

private lemma continuousOn_mobiusEval {θ : ℝ} (hθ0 : 0 < θ) {w : ℕ → ℕ} {n : ℕ}
    (hw : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ w i) :
    ContinuousOn (ThetaExpansion.mobiusEval θ w n) (Set.uIcc 0 θ) := by
  rw [Set.uIcc_of_le hθ0.le]
  change ContinuousOn
    (fun y ↦ (ThetaExpansion.convNum θ w n + y * ThetaExpansion.convNumPrev θ w n) /
      (ThetaExpansion.convDen θ w n + y * ThetaExpansion.convDenPrev θ w n))
    (Set.Icc 0 θ)
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ ?_
  have hq := ThetaExpansion.convDen_pos hθ0 hw
  have hqp := ThetaExpansion.convDenPrev_nonneg hθ0 hw
  have hy0 : 0 ≤ y := hy.1; positivity

private lemma inv_linear_le_theta {θ : ℝ} (hθ0 : 0 < θ) {m d : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hmd : m ≤ d) {y : ℝ} (hy : 0 ≤ y) :
    0 < (d : ℝ) * θ + y ∧ 0 < 1 / ((d : ℝ) * θ + y) ∧ 1 / ((d : ℝ) * θ + y) ≤ θ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have h1 : (m : ℝ) * θ ^ 2 = 1 := by rw [hθm, mul_one_div_cancel hm_ne]
  have hd_ge : (m : ℝ) ≤ d := Nat.cast_le.mpr hmd
  have hden : 0 < (d : ℝ) * θ + y := by
    have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (le_trans hm0 hmd); positivity
  refine ⟨hden, by positivity, ?_⟩
  rw [div_le_iff₀ hden]; have h2 : (m : ℝ) * θ ^ 2 ≤ (d : ℝ) * θ ^ 2 := by gcongr
  nlinarith

private lemma inv_linear_lt_theta {θ : ℝ} (hθ0 : 0 < θ) {m d : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hmd : m ≤ d) {y : ℝ} (hy : 0 < y) :
    0 < (d : ℝ) * θ + y ∧ 0 < 1 / ((d : ℝ) * θ + y) ∧ 1 / ((d : ℝ) * θ + y) < θ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have h1 : (m : ℝ) * θ ^ 2 = 1 := by rw [hθm, mul_one_div_cancel hm_ne]
  have hd_ge : (m : ℝ) ≤ d := Nat.cast_le.mpr hmd
  have hden : 0 < (d : ℝ) * θ + y := by positivity
  refine ⟨hden, by positivity, ?_⟩
  rw [div_lt_iff₀ hden]; have h2 : (m : ℝ) * θ ^ 2 ≤ (d : ℝ) * θ ^ 2 := by gcongr
  nlinarith

private lemma exists_real_of_digits {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (w : ℕ → ℕ) (hw : ∀ i, 1 ≤ i → m ≤ w i) :
    ∃ x ∈ Set.Icc 0 θ, ThetaExpansion.InfiniteExpansion θ x ∧
      ∀ i, 1 ≤ i → ThetaExpansion.natDigit θ x i = w i := by
  have hw1 : ∀ i, 1 ≤ i → 1 ≤ w i := fun i hi ↦ le_trans hm0 (hw i hi)
  let f : ℕ → ℝ → ℝ := fun n y ↦ ThetaExpansion.mobiusEval θ w n y
  let J : ℕ → Set ℝ := fun n ↦ Set.uIcc (f n 0) (f n θ)
  have hJ_mem : ∀ n : ℕ, ∀ y ∈ Set.Icc 0 θ, f n y ∈ J n := by
    intro n y hy
    have hwa : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ w i := fun i hi _ ↦ hw1 i hi
    change f n y ∈ Set.uIcc (f n 0) (f n θ)
    rcases Nat.even_or_odd n with hn | hn
    · have h0y : f n 0 ≤ f n y := (eq_or_lt_of_le hy.1).elim (fun h ↦ h ▸ le_rfl)
        (fun h ↦ (ThetaExpansion.mobiusEval_strictMono_of_even hθ0 hn hwa le_rfl h).le)
      have hyθ : f n y ≤ f n θ := (eq_or_lt_of_le hy.2).elim (fun h ↦ h ▸ le_rfl)
        (fun h ↦ (ThetaExpansion.mobiusEval_strictMono_of_even hθ0 hn hwa hy.1 h).le)
      rw [Set.uIcc_of_le (h0y.trans hyθ)]; exact ⟨h0y, hyθ⟩
    · have hy0 : f n y ≤ f n 0 := (eq_or_lt_of_le hy.1).elim (fun h ↦ h ▸ le_rfl)
        (fun h ↦ (ThetaExpansion.mobiusEval_strictAnti_of_odd hθ0 hn hwa le_rfl h).le)
      have hθy : f n θ ≤ f n y := (eq_or_lt_of_le hy.2).elim (fun h ↦ h ▸ le_rfl)
        (fun h ↦ (ThetaExpansion.mobiusEval_strictAnti_of_odd hθ0 hn hwa hy.1 h).le)
      rw [Set.uIcc_of_ge (hθy.trans hy0)]; exact ⟨hθy, hy0⟩
  have hJ_anti : ∀ n : ℕ, J (n + 1) ⊆ J n := by
    intro n; refine Set.uIcc_subset_uIcc ?_ ?_
    · have h1 := inv_linear_le_theta hθ0 hm0 hθm (hw _ (Nat.succ_pos n)) le_rfl
      rw [show f (n + 1) 0 = f n (1 / ((w (n + 1) : ℝ) * θ + 0)) from
        ThetaExpansion.mobiusEval_succ θ w n h1.1]; exact hJ_mem n _ ⟨h1.2.1.le, h1.2.2⟩
    · have h1 := inv_linear_le_theta hθ0 hm0 hθm (hw _ (Nat.succ_pos n)) hθ0.le
      rw [show f (n + 1) θ = f n (1 / ((w (n + 1) : ℝ) * θ + θ)) from
        ThetaExpansion.mobiusEval_succ θ w n h1.1]; exact hJ_mem n _ ⟨h1.2.1.le, h1.2.2⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed J
    hJ_anti (fun _ ↦ Set.nonempty_uIcc) isCompact_uIcc (fun _ ↦ isClosed_uIcc)
  rw [Set.mem_iInter] at hx
  have hx_icc : x ∈ Set.Icc 0 θ := by
    have hx0 := hx 0; have hf00 : f 0 0 = 0 := ThetaExpansion.mobiusEval_zero θ w 0
    have hf0θ : f 0 θ = θ := ThetaExpansion.mobiusEval_zero θ w θ
    rwa [show J 0 = Set.Icc 0 θ by simp [J, hf00, hf0θ, Set.uIcc_of_le hθ0.le]] at hx0
  have hstep_orbit : ∀ n : ℕ,
      (ThetaExpansion.gaussMap θ)^[n] x ∈
        Set.Ioo (1 / (((w (n + 1) : ℝ) + 1) * θ)) (1 / ((w (n + 1) : ℝ) * θ)) := by
    intro n
    obtain ⟨z, hz_uicc, hfz⟩ := intermediate_value_uIcc
      (continuousOn_mobiusEval hθ0 (fun i hi _ ↦ hw1 i hi)) (hx (n + 3))
    rw [Set.uIcc_of_le hθ0.le] at hz_uicc
    have hy1 := inv_linear_le_theta hθ0 hm0 hθm (hw (n + 3) (Nat.succ_pos _)) hz_uicc.1
    set y₁ : ℝ := 1 / ((w (n + 3) : ℝ) * θ + z)
    have hy2 := inv_linear_lt_theta hθ0 hm0 hθm (hw (n + 2) (Nat.succ_pos _)) hy1.2.1
    set y₂ : ℝ := 1 / ((w (n + 2) : ℝ) * θ + y₁)
    have hy3 := inv_linear_lt_theta hθ0 hm0 hθm (hw (n + 1) (Nat.succ_pos _)) hy2.2.1
    set y₃ : ℝ := 1 / ((w (n + 1) : ℝ) * θ + y₂)
    have hxfn : x = f n y₃ := by
      rw [← hfz]; simp only [f]
      rw [ThetaExpansion.mobiusEval_succ θ w (n + 2) hy1.1,
        ThetaExpansion.mobiusEval_succ θ w (n + 1) hy2.1,
        ThetaExpansion.mobiusEval_succ θ w n hy3.1]
    rw [hxfn, iterate_gaussMap_mobiusEval hθ0 hm0 hθm w n (fun i hi _ ↦ hw i hi)
      y₃ hy3.2.1 hy3.2.2]
    have hw_pos : (0 : ℝ) < w (n + 1) := Nat.cast_pos.mpr (hw1 (n + 1) (Nat.succ_pos _))
    exact ⟨by rw [div_lt_div_iff₀ (by positivity) hy3.1]; linarith [hy2.2.2],
      by rw [div_lt_div_iff₀ hy3.1 (by positivity)]; linarith [hy2.2.1]⟩
  have hinf : ThetaExpansion.InfiniteExpansion θ x := by
    rw [ThetaExpansion.infiniteExpansion_iff_iterate_ne_zero]; intro n
    have hw_pos : (0 : ℝ) < w (n + 1) := Nat.cast_pos.mpr (hw1 (n + 1) (Nat.succ_pos _))
    linarith [(hstep_orbit n).1, show (0 : ℝ) < 1 / (((w (n + 1) : ℝ) + 1) * θ) by positivity]
  refine ⟨x, hx_icc, hinf, fun i hi ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, (Nat.sub_add_cancel hi).symm⟩
  have hk_orbit := hstep_orbit k
  have hdig := (ThetaExpansion.digit_eq_iff_iterate_mem hθ0 hx_icc k
    (hw1 (k + 1) (Nat.succ_pos k))).mpr ⟨hk_orbit.1, hk_orbit.2.le⟩
  rw [← ThetaExpansion.coe_natDigit_eq_digit hinf hi, Nat.cast_inj] at hdig; exact hdig

private noncomputable def insertedIndexOf (N₀ i : ℕ) : ℕ := by
  classical exact if h : IsInsertedIndex N₀ i then Nat.find h else 0

private lemma insertedIndexOf_spec {N₀ i : ℕ} (h : IsInsertedIndex N₀ i) :
    N₀ ≤ insertedIndexOf N₀ i ∧ sparseSeq (insertedIndexOf N₀ i) = i := by
  classical unfold insertedIndexOf; rw [dite_eq_left h]; exact Nat.find_spec h

private lemma insertedIndexOf_eq {N₀ k : ℕ} (hk : N₀ ≤ k) :
    insertedIndexOf N₀ (sparseSeq k) = k :=
  strictMono_sparseSeq.injective (insertedIndexOf_spec ⟨k, hk, rfl⟩).2

private noncomputable def prefixStep (m N₀ n : ℕ) (α : ℝ) (a prev : ℕ → ℕ) (i : ℕ) : ℕ := by
  classical
  exact if i ≤ n then a i
  else if IsInsertedIndex N₀ i then
    let k := insertedIndexOf N₀ i
    Nat.floor (α * ((∑ j ∈ Finset.range (sparseSeq k - 1), prev (j + 1) : ℕ) : ℝ) /
      (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k))))
  else m

private lemma prefixStep_of_le {m N₀ n : ℕ} {α : ℝ} {a prev : ℕ → ℕ} {i : ℕ} (hi : i ≤ n) :
    prefixStep m N₀ n α a prev i = a i := by
  classical unfold prefixStep; exact ite_eq_left_iff.mpr fun h ↦ absurd hi h

private lemma prefixStep_of_inserted {m N₀ n : ℕ} {α : ℝ} {a prev : ℕ → ℕ} {i : ℕ}
    (hni : ¬ (i ≤ n)) (h : IsInsertedIndex N₀ i) :
    prefixStep m N₀ n α a prev i =
      let k := insertedIndexOf N₀ i
      Nat.floor (α * ((∑ j ∈ Finset.range (sparseSeq k - 1), prev (j + 1) : ℕ) : ℝ) /
        (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)))) := by
  unfold prefixStep; rw [ite_eq_right_iff.mpr fun hi ↦ absurd hi hni]; split_ifs; rfl

private lemma prefixStep_of_not_inserted {m N₀ n : ℕ} {α : ℝ} {a prev : ℕ → ℕ} {i : ℕ}
    (hni : ¬ (i ≤ n)) (h : ¬ IsInsertedIndex N₀ i) :
    prefixStep m N₀ n α a prev i = m := by
  unfold prefixStep; rw [ite_eq_right_iff.mpr fun hi ↦ absurd hi hni]; split_ifs; rfl

private noncomputable def prefixChain (m N₀ n : ℕ) (α : ℝ) (a : ℕ → ℕ) : ℕ → (ℕ → ℕ)
  | 0 => a
  | N + 1 => fun i ↦
      if i = N + 1 then prefixStep m N₀ n α a (prefixChain m N₀ n α a N) (N + 1)
      else prefixChain m N₀ n α a N i

private lemma prefixChain_le {m N₀ n : ℕ} {α : ℝ} {a : ℕ → ℕ} :
    ∀ {M N i : ℕ}, N ≤ M → i ≤ N →
      prefixChain m N₀ n α a M i = prefixChain m N₀ n α a N i
  | M, N, i, hNM, hiN => by
    obtain ⟨d, rfl⟩ : ∃ d, M = N + d := ⟨M - N, (Nat.add_sub_cancel' hNM).symm⟩
    induction d with
    | zero => rfl
    | succ d ih =>
      have hne : i ≠ N + d + 1 := by omega
      rw [← Nat.add_assoc, prefixChain]; simp [hne, ih (by omega)]

/-- Characterization of admissible finite prefixes of length `n`: `(a 1, ..., a n)` is admissible
for `E_{M,\theta}(\alpha)` if and only if it is the prefix of some `x ∈ rawConstructedSubset`. -/
theorem isAdmissiblePrefix_iff_exists_mem {θ : ℝ} (hθ0 : 0 < θ) {m M N₀ : ℕ}
    (hm0 : 0 < m) (hmM : m ≤ M) (hθm : θ ^ 2 = 1 / (m : ℝ)) (hN₀ : 2 ≤ N₀)
    {α : ℝ} (hA : ∀ k, N₀ ≤ k → CondA m M α k) (n : ℕ) (a : ℕ → ℕ) :
    IsAdmissiblePrefix m M N₀ α n a ↔
      ∃ x ∈ rawConstructedSubset θ m M N₀ α,
        ∀ i, 1 ≤ i → i ≤ n → ThetaExpansion.natDigit θ x i = a i := by
  classical
  constructor
  · intro hadm
    let w : ℕ → ℕ := fun i ↦ prefixChain m N₀ n α a i i
    have hw_prefix : ∀ i, 1 ≤ i → i ≤ n → w i = a i := by
      intro i hi1 hin
      obtain ⟨N, rfl⟩ : ∃ N, i = N + 1 := ⟨i - 1, (Nat.sub_add_cancel hi1).symm⟩
      change (if N + 1 = N + 1 then prefixStep m N₀ n α a (prefixChain m N₀ n α a N) (N + 1)
        else prefixChain m N₀ n α a N (N + 1)) = a (N + 1)
      rw [ite_eq_left rfl, prefixStep_of_le hin]
    have hw_step : ∀ i, n < i → w i = prefixStep m N₀ n α a w i := by
      intro i hni
      obtain ⟨N, rfl⟩ : ∃ N, i = N + 1 := ⟨i - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      have hnot : ¬ (N + 1 ≤ n) := by omega
      change (if N + 1 = N + 1 then prefixStep m N₀ n α a (prefixChain m N₀ n α a N) (N + 1)
        else prefixChain m N₀ n α a N (N + 1)) = prefixStep m N₀ n α a w (N + 1)
      rw [ite_eq_left rfl]
      by_cases hins : IsInsertedIndex N₀ (N + 1)
      · rw [prefixStep_of_inserted hnot hins, prefixStep_of_inserted hnot hins]; dsimp only
        have hsum_w : (∑ j ∈ Finset.range (sparseSeq (insertedIndexOf N₀ (N + 1)) - 1),
            prefixChain m N₀ n α a N (j + 1)) =
            ∑ j ∈ Finset.range (sparseSeq (insertedIndexOf N₀ (N + 1)) - 1), w (j + 1) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj; have hk_eq := (insertedIndexOf_spec hins).2
          exact prefixChain_le (by omega) le_rfl
        rw [hsum_w]
      · rw [prefixStep_of_not_inserted hnot hins, prefixStep_of_not_inserted hnot hins]
    have hmul_sum : ∀ (f : ℕ → ℕ) (k : ℕ),
        (∀ j, j < sparseSeq k - 1 → m ≤ f (j + 1)) →
        (sparseSeq k - 1) * m ≤ ∑ j ∈ Finset.range (sparseSeq k - 1), f (j + 1) := by
      intro f k hf
      calc (sparseSeq k - 1) * m = ∑ _j ∈ Finset.range (sparseSeq k - 1), m := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range (sparseSeq k - 1), f (j + 1) :=
            Finset.sum_le_sum fun j hj ↦ hf j (Finset.mem_range.mp hj)
    have hw_ge_m : ∀ i : ℕ, 1 ≤ i → m ≤ w i := by
      intro i; induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi1
        by_cases hin : i ≤ n
        · rw [hw_prefix i hi1 hin]
          by_cases hins : IsInsertedIndex N₀ i
          · obtain ⟨k, hkN, rfl⟩ := hins; rw [hadm.1 k hkN hin]
            have hsum_ge := hmul_sum a k fun j hj ↦ by
              have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
              rw [← hw_prefix (j + 1) hj1 (by omega)]; exact ih (j + 1) (by omega) hj1
            exact le_trans (by omega) (floor_formula_ge_of_condA hN₀ hkN (hA k hkN) hsum_ge)
          · exact (hadm.2 i hi1 hin hins).1
        · have hni : n < i := Nat.lt_of_not_ge hin; rw [hw_step i hni]
          by_cases hins : IsInsertedIndex N₀ i
          · rw [prefixStep_of_inserted hin hins]
            set k := insertedIndexOf N₀ i; obtain ⟨hkN, hk_eq⟩ := insertedIndexOf_spec hins
            have hki : sparseSeq k = i := hk_eq; have hsp := sparseSeq_pos k
            have hsum_ge := hmul_sum w k fun j hj ↦ ih (j + 1) (by omega) (Nat.succ_pos j)
            exact le_trans (by omega) (floor_formula_ge_of_condA hN₀ hkN (hA k hkN) hsum_ge)
          · rw [prefixStep_of_not_inserted hin hins]
    obtain ⟨x, hx_icc, hx_inf, hx_dig⟩ := exists_real_of_digits hθ0 hm0 hθm w hw_ge_m
    refine ⟨x, ⟨hx_icc, hx_inf, ?_, ?_⟩, ?_⟩
    · intro k hk; have hsp_pos : 1 ≤ sparseSeq k := sparseSeq_pos k
      rw [hx_dig (sparseSeq k) hsp_pos]
      have hsum_eq : sumDigits θ x (sparseSeq k - 1) =
          ∑ j ∈ Finset.range (sparseSeq k - 1), w (j + 1) := by
        rw [sumDigits_def]; exact Finset.sum_congr rfl fun j _ ↦ hx_dig (j + 1) (Nat.succ_pos j)
      rw [insertedFormula_def, hsum_eq]
      by_cases hle_n : sparseSeq k ≤ n
      · rw [hw_prefix (sparseSeq k) hsp_pos hle_n, hadm.1 k hk hle_n]
        have hsum_a : (∑ i ∈ Finset.range (sparseSeq k - 1), a (i + 1)) =
            ∑ j ∈ Finset.range (sparseSeq k - 1), w (j + 1) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
          exact (hw_prefix (j + 1) (Nat.succ_pos j) (by omega)).symm
        rw [hsum_a]
      · rw [hw_step (sparseSeq k) (Nat.lt_of_not_ge hle_n),
          prefixStep_of_inserted hle_n ⟨k, hk, rfl⟩, insertedIndexOf_eq hk]
    · intro i hi1 hnot_ins; rw [hx_dig i hi1]
      by_cases hin : i ≤ n
      · rw [hw_prefix i hi1 hin]; exact hadm.2 i hi1 hin hnot_ins
      · rw [hw_step i (Nat.lt_of_not_ge hin), prefixStep_of_not_inserted hin hnot_ins]
        exact ⟨le_rfl, hmM⟩
    · intro i hi1 hin; rw [hx_dig i hi1, hw_prefix i hi1 hin]
  · rintro ⟨x, hx_raw, hx_eq⟩; obtain ⟨_, _, hx_ins, hx_non⟩ := hx_raw
    refine ⟨?_, ?_⟩
    · intro k hk hle_n; have hsp_pos : 1 ≤ sparseSeq k := sparseSeq_pos k
      rw [← hx_eq (sparseSeq k) hsp_pos hle_n, hx_ins k hk, insertedFormula_def]
      have hsum_eq : sumDigits θ x (sparseSeq k - 1) =
          ∑ i ∈ Finset.range (sparseSeq k - 1), a (i + 1) := by
        rw [sumDigits_def]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj; exact hx_eq (j + 1) (Nat.succ_pos j) (by omega)
      rw [hsum_eq]
    · intro i hi1 hin hnot_ins; rw [← hx_eq i hi1 hin]; exact hx_non i hi1 hnot_ins

/-- Characterization of admissible finite prefixes of positive length `1 ≤ n` without requiring
`m ≤ M` upfront. -/
theorem isAdmissiblePrefix_iff_exists_mem_of_pos {θ : ℝ} (hθ0 : 0 < θ) {m M N₀ : ℕ}
    (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) (hN₀ : 2 ≤ N₀)
    {α : ℝ} (hA : ∀ k, N₀ ≤ k → CondA m M α k) {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℕ) :
    IsAdmissiblePrefix m M N₀ α n a ↔
      ∃ x ∈ rawConstructedSubset θ m M N₀ α,
        ∀ i, 1 ≤ i → i ≤ n → ThetaExpansion.natDigit θ x i = a i := by
  constructor
  · intro hadm
    have hmM : m ≤ M := by have h1 := hadm.2 1 le_rfl hn (not_isInsertedIndex_one hN₀); omega
    exact (isAdmissiblePrefix_iff_exists_mem hθ0 hm0 hmM hθm hN₀ hA n a).mp hadm
  · rintro ⟨x, hx_raw, hx_eq⟩
    have hmM : m ≤ M := by
      have h1 := hx_raw.2.2.2 1 le_rfl (not_isInsertedIndex_one hN₀); omega
    exact (isAdmissiblePrefix_iff_exists_mem hθ0 hm0 hmM hθm hN₀ hA n a).mpr ⟨x, hx_raw, hx_eq⟩

/-! ### Monotonicity of Inserted Digits and Level Set Inclusion -/

private lemma le_M_of_mem_raw {θ : ℝ} {m M N₀ : ℕ} (hN₀ : 2 ≤ N₀) {α x : ℝ}
    (hx : x ∈ rawConstructedSubset θ m M N₀ α) : m ≤ M := by
  have h1 := hx.2.2.2 1 le_rfl (not_isInsertedIndex_one hN₀); omega

private lemma sumDigits_ge_mul {θ x : ℝ} {m : ℕ}
    (hdig : ∀ i : ℕ, 1 ≤ i → m ≤ ThetaExpansion.natDigit θ x i) (n : ℕ) :
    n * m ≤ sumDigits θ x n := by
  rw [sumDigits_def]
  calc n * m = ∑ _j ∈ Finset.range n, m := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range n, ThetaExpansion.natDigit θ x (j + 1) :=
        Finset.sum_le_sum fun j _ ↦ hdig (j + 1) (Nat.succ_pos j)

private lemma sumDigits_mono {θ x : ℝ} (a d : ℕ) :
    sumDigits θ x a ≤ sumDigits θ x (a + d) := by
  induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc, sumDigits_succ]; exact le_trans ih (Nat.le_add_right _ _)

/-- Lower bound `M ≤ natDigit θ x (sparseSeq k)` for `x ∈ rawConstructedSubset` and `k ≥ N₀`. -/
theorem lem_monotonicity_a {θ : ℝ} (hθ0 : 0 < θ) {m M N₀ : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hN₀ : 2 ≤ N₀) {α : ℝ}
    (hA : ∀ k, N₀ ≤ k → CondA m M α k) {x : ℝ}
    (hx : x ∈ rawConstructedSubset θ m M N₀ α) {k : ℕ} (hk : N₀ ≤ k) :
    M ≤ ThetaExpansion.natDigit θ x (sparseSeq k) := by
  have hdig_ge_m : ∀ i : ℕ, 1 ≤ i → m ≤ ThetaExpansion.natDigit θ x i :=
    fun i hi ↦ ThetaExpansion.le_natDigit_of_infiniteExpansion hθ0 hm0 hθm hx.1 hx.2.1 hi
  have hsum_ge := sumDigits_ge_mul hdig_ge_m (sparseSeq k - 1)
  rw [hx.2.2.1 k hk, insertedFormula_def]
  exact le_trans (Nat.le_succ M) (floor_formula_ge_of_condA hN₀ hk (hA k hk) hsum_ge)

/-- Monotonicity of inserted digits `natDigit θ x (sparseSeq k) ≤ natDigit θ x (sparseSeq (k + 1))`
for `x ∈ rawConstructedSubset` and `k ≥ N₀`. -/
theorem lem_monotonicity_b {θ : ℝ} (hθ0 : 0 < θ) {m M N₀ : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hN₀ : 2 ≤ N₀) {α : ℝ}
    (hA : ∀ k, N₀ ≤ k → CondA m M α k) (hα : 0 < α)
    (hB : ∀ k, N₀ ≤ k → CondB α k) {x : ℝ}
    (hx : x ∈ rawConstructedSubset θ m M N₀ α) {k : ℕ} (hk : N₀ ≤ k) :
    ThetaExpansion.natDigit θ x (sparseSeq k) ≤
      ThetaExpansion.natDigit θ x (sparseSeq (k + 1)) := by
  have hmM : m ≤ M := le_M_of_mem_raw hN₀ hx
  have hk2 : 2 ≤ k := hN₀.trans hk
  have hkk1 : 2 ≤ k + 1 := by omega
  set Dk : ℝ := Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k))
  set Dk1 : ℝ := Real.log (sparseSeq (k + 1)) * Real.log (Real.log (sparseSeq (k + 1)))
  have hDk_pos := mul_pos (by linarith [log_sparseSeq_pos hk2] : 0 < Real.log (sparseSeq k))
    (log_log_sparseSeq_pos hk2)
  have hDk1_pos := mul_pos (by linarith [log_sparseSeq_pos hkk1] : 0 < Real.log (sparseSeq (k + 1)))
    (log_log_sparseSeq_pos hkk1)
  set Ak : ℕ := sumDigits θ x (sparseSeq k - 1)
  set Ak1 : ℕ := sumDigits θ x (sparseSeq (k + 1) - 1)
  have hdig_ge_m : ∀ i : ℕ, 1 ≤ i → m ≤ ThetaExpansion.natDigit θ x i :=
    fun i hi ↦ ThetaExpansion.le_natDigit_of_infiniteExpansion hθ0 hm0 hθm hx.1 hx.2.1 hi
  have hAk_ge : (sparseSeq k - 1) * m ≤ Ak := sumDigits_ge_mul hdig_ge_m (sparseSeq k - 1)
  have hAk_pos : (0 : ℝ) < Ak := by
    have h3 : 3 ≤ sparseSeq k := three_le_sparseSeq hk2
    exact Nat.cast_pos.mpr (le_trans (Nat.mul_pos (by omega) hm0) hAk_ge)
  have hsp_lt : sparseSeq k < sparseSeq (k + 1) := strictMono_sparseSeq (Nat.lt_succ_self k)
  have hsp_pos : 1 ≤ sparseSeq k := sparseSeq_pos k
  have hAk1_ge : Ak + ThetaExpansion.natDigit θ x (sparseSeq k) ≤ Ak1 := by
    have hsum_nk :
        sumDigits θ x (sparseSeq k) = Ak + ThetaExpansion.natDigit θ x (sparseSeq k) := by
      conv_lhs => rw [← Nat.sub_add_cancel hsp_pos]
      rw [sumDigits_succ, Nat.sub_add_cancel hsp_pos]
    dsimp only [Ak1]
    rw [← hsum_nk, show sparseSeq (k + 1) - 1 =
      sparseSeq k + (sparseSeq (k + 1) - 1 - sparseSeq k) by omega]
    exact sumDigits_mono (sparseSeq k) _
  have hcondA := hA k hk; rw [condA_def] at hcondA
  have h2Dk : 2 * Dk < α * (Ak : ℝ) := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ M + 1)
    have hcast : ((sparseSeq k - 1 : ℕ) : ℝ) = (sparseSeq k : ℝ) - 1 := by
      rw [Nat.cast_sub hsp_pos]; simp
    have hAk_real : ((sparseSeq k - 1 : ℕ) : ℝ) * (m : ℝ) ≤ (Ak : ℝ) := by exact_mod_cast hAk_ge
    have hmul_le : (m : ℝ) * ((sparseSeq k : ℝ) - 1) ≤ (Ak : ℝ) := by rw [← hcast]; linarith
    have hlt_div : (2 : ℝ) < α * (m : ℝ) * ((sparseSeq k : ℝ) - 1) / Dk := by linarith
    rw [lt_div_iff₀ hDk_pos] at hlt_div
    have hα_mul : α * ((m : ℝ) * ((sparseSeq k : ℝ) - 1)) ≤ α * (Ak : ℝ) := by gcongr
    linarith
  have hlnk_gt : α * (Ak : ℝ) / Dk - 1 < (ThetaExpansion.natDigit θ x (sparseSeq k) : ℝ) := by
    rw [hx.2.2.1 k hk, insertedFormula_def]; linarith [Nat.lt_floor_add_one (α * (Ak : ℝ) / Dk)]
  have hcondB := hB k hk; rw [condB_def] at hcondB
  have hDk1_lt : Dk1 < Dk + α / 2 := by change Dk1 - Dk < α / 2 at hcondB; linarith
  have hcross : Dk1 * (Ak : ℝ) < Dk * (Ak1 : ℝ) := by
    have hAk1_real : (Ak : ℝ) + (ThetaExpansion.natDigit θ x (sparseSeq k) : ℝ) ≤ (Ak1 : ℝ) := by
      exact_mod_cast hAk1_ge
    have hstep1 : Dk * (α * (Ak : ℝ) / Dk - 1) = α * (Ak : ℝ) - Dk := by
      have h0 : Dk ≠ 0 := hDk_pos.ne'; field_simp
    have hmul : Dk * (α * (Ak : ℝ) / Dk - 1) <
        Dk * (ThetaExpansion.natDigit θ x (sparseSeq k) : ℝ) := by gcongr
    have hstep3 : Dk1 * (Ak : ℝ) < (Dk + α / 2) * (Ak : ℝ) := by gcongr
    have hstep4 :
        Dk * ((Ak : ℝ) + (ThetaExpansion.natDigit θ x (sparseSeq k) : ℝ)) ≤ Dk * (Ak1 : ℝ) := by
      gcongr
    linarith
  have hratio : α * (Ak : ℝ) / Dk ≤ α * (Ak1 : ℝ) / Dk1 := by
    rw [div_le_div_iff₀ hDk_pos hDk1_pos]
    have : (Ak : ℝ) * Dk1 < (Ak1 : ℝ) * Dk := by linarith
    nlinarith
  rw [hx.2.2.1 k hk, hx.2.2.1 (k + 1) (by omega), insertedFormula_def, insertedFormula_def]
  exact Nat.floor_mono hratio

private lemma monotonicity_between {θ : ℝ} (hθ0 : 0 < θ) {m M N₀ : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hN₀ : 2 ≤ N₀) {α : ℝ}
    (hA : ∀ k, N₀ ≤ k → CondA m M α k) (hα : 0 < α)
    (hB : ∀ k, N₀ ≤ k → CondB α k) {x : ℝ}
    (hx : x ∈ rawConstructedSubset θ m M N₀ α) {j k : ℕ} (hj : N₀ ≤ j) (hjk : j ≤ k) :
    ThetaExpansion.natDigit θ x (sparseSeq j) ≤
      ThetaExpansion.natDigit θ x (sparseSeq k) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, (Nat.add_sub_cancel' hjk).symm⟩
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact le_trans (ih (by omega)) (lem_monotonicity_b hθ0 hm0 hθm hN₀ hA hα hB hx (by omega))

private lemma maxDigit_eq_of_between {θ : ℝ} (hθ0 : 0 < θ) {m M N₀ : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hN₀ : 2 ≤ N₀) {α : ℝ}
    (hA : ∀ k, N₀ ≤ k → CondA m M α k) (hα : 0 < α)
    (hB : ∀ k, N₀ ≤ k → CondB α k) {x : ℝ}
    (hx : x ∈ rawConstructedSubset θ m M N₀ α) {k n : ℕ} (hk : N₀ ≤ k)
    (hkn : sparseSeq k ≤ n) (hnk1 : n < sparseSeq (k + 1)) :
    maxDigit θ x n = ThetaExpansion.natDigit θ x (sparseSeq k) := by
  have hsp_pos : 1 ≤ sparseSeq k := sparseSeq_pos k
  refine le_antisymm ?_ ?_
  · rw [maxDigit_def, Finset.sup_le_iff]; intro j hj; rw [Finset.mem_range] at hj
    set i : ℕ := j + 1; have hi1 : 1 ≤ i := Nat.succ_pos j; have hin : i ≤ n := by omega
    by_cases hins : IsInsertedIndex N₀ i
    · obtain ⟨k', hk'N, hk'⟩ := hins; rw [← hk'] at hin ⊢
      have hk'_lt : k' < k + 1 := strictMono_sparseSeq.lt_iff_lt.mp (lt_of_le_of_lt hin hnk1)
      exact monotonicity_between hθ0 hm0 hθm hN₀ hA hα hB hx hk'N (by omega)
    · exact le_trans (hx.2.2.2 i hi1 hins).2 (lem_monotonicity_a hθ0 hm0 hθm hN₀ hA hx hk)
  · rw [maxDigit_def]
    have hmem : sparseSeq k - 1 ∈ Finset.range n := by rw [Finset.mem_range]; omega
    have hle := Finset.le_sup (f := fun j ↦ ThetaExpansion.natDigit θ x (j + 1)) hmem
    rwa [Nat.sub_add_cancel hsp_pos] at hle

private lemma log_mul_log_log_mono {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    Real.log a * Real.log (Real.log a) ≤ Real.log b * Real.log (Real.log b) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hab_real : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  have ha_gt_e : Real.exp 1 < a := by
    have h3 : (3 : ℝ) ≤ a := Nat.cast_le.mpr ha; linarith [Real.exp_one_lt_d9]
  have hla_gt1 : 1 < Real.log a := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) ha_gt_e
  have hlla_pos : 0 < Real.log (Real.log a) := Real.log_pos hla_gt1
  have hla_le : Real.log a ≤ Real.log b := Real.log_le_log ha_pos hab_real
  have hlla_le : Real.log (Real.log a) ≤ Real.log (Real.log b) :=
    Real.log_le_log (by linarith) hla_le
  exact mul_le_mul hla_le hlla_le hlla_pos.le (by linarith)

private lemma sumDigits_sub_maxDigit_eq {θ x : ℝ} {k n : ℕ} (hsp : 1 ≤ sparseSeq k)
    (hkn : sparseSeq k ≤ n)
    (hmax : maxDigit θ x n = ThetaExpansion.natDigit θ x (sparseSeq k)) :
    (sumDigits θ x n : ℝ) - (maxDigit θ x n : ℝ) =
      (sumDigits θ x (sparseSeq k - 1) : ℝ) +
        ((∑ j ∈ Finset.Ico (sparseSeq k) n, ThetaExpansion.natDigit θ x (j + 1) : ℕ) : ℝ) := by
  have hsum_decomp : sumDigits θ x n = sumDigits θ x (sparseSeq k - 1) +
      ThetaExpansion.natDigit θ x (sparseSeq k) +
      ∑ j ∈ Finset.Ico (sparseSeq k) n, ThetaExpansion.natDigit θ x (j + 1) := by
    rw [sumDigits_def, sumDigits_def, ← Finset.sum_range_add_sum_Ico _ hkn]
    have hsum_nk : sumDigits θ x (sparseSeq k) =
        sumDigits θ x (sparseSeq k - 1) + ThetaExpansion.natDigit θ x (sparseSeq k) := by
      conv_lhs => rw [← Nat.sub_add_cancel hsp]
      rw [sumDigits_succ, Nat.sub_add_cancel hsp]
    rw [sumDigits_def, sumDigits_def] at hsum_nk; rw [hsum_nk]
  rw [hmax, hsum_decomp]; push_cast; ring

private lemma tendsto_log_mul_log_log_ratio :
    Filter.Tendsto
      (fun k : ℕ ↦
        (Real.log (sparseSeq (k + 1)) * Real.log (Real.log (sparseSeq (k + 1)))) /
          (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k))))
      Filter.atTop (nhds 1) := by
  let D : ℕ → ℝ := fun m ↦ Real.log m * Real.log (Real.log m)
  have hD_ge1 : ∀ᶠ k in Filter.atTop, 1 ≤ D (sparseSeq k) := by
    filter_upwards [Filter.eventually_ge_atTop 16] with k hk
    have hsq : (2 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := by
      calc (2 : ℝ) ≤ (16 : ℝ) ^ ((1 : ℝ) / 2) := by norm_num
        _ ≤ (k : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hk) (by norm_num)
    exact (by linarith : (1 : ℝ) ≤ (1 / 2 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2)).trans
      (half_sqrt_le_log_mul_log_log hk)
  have hdiff_div : Filter.Tendsto
      (fun k : ℕ ↦ (D (sparseSeq (k + 1)) - D (sparseSeq k)) / D (sparseSeq k))
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_log_log_sparseSeq_diff ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      have hD_pos := mul_pos (by linarith [log_sparseSeq_pos hk] : 0 < Real.log (sparseSeq k))
        (log_log_sparseSeq_pos hk)
      exact div_nonneg (log_log_sparseSeq_diff_le hk).1 hD_pos.le
    · filter_upwards [Filter.eventually_ge_atTop 16, hD_ge1] with k hk16 hk1
      exact div_le_self (sub_nonneg.mpr (log_mul_log_log_mono (three_le_sparseSeq (by omega))
        (strictMono_sparseSeq.monotone (Nat.le_succ k)))) hk1
  have heq : (fun k : ℕ ↦ D (sparseSeq (k + 1)) / D (sparseSeq k)) =ᶠ[Filter.atTop]
      (fun k : ℕ ↦ 1 + (D (sparseSeq (k + 1)) - D (sparseSeq k)) / D (sparseSeq k)) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hD0 : D (sparseSeq k) ≠ 0 :=
      (mul_pos (by linarith [log_sparseSeq_pos hk]) (log_log_sparseSeq_pos hk)).ne'
    field_simp; ring
  rw [Filter.tendsto_congr' heq]; simpa using tendsto_const_nhds.add hdiff_div

private lemma tendsto_D_div_sumDigits {θ x : ℝ} {m N₀ : ℕ} (hm0 : 0 < m) (hN₀ : 2 ≤ N₀)
    (hA_ge : ∀ k : ℕ, N₀ ≤ k → (sparseSeq k - 1) * m ≤ sumDigits θ x (sparseSeq k - 1)) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k))) /
          (sumDigits θ x (sparseSeq k - 1) : ℝ))
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [div_eq_mul_inv] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul 24) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop N₀] with k hk
    have hk2 : 2 ≤ k := hN₀.trans hk
    have hD_pos := mul_pos (by linarith [log_sparseSeq_pos hk2] : 0 < Real.log (sparseSeq k))
      (log_log_sparseSeq_pos hk2)
    positivity
  · filter_upwards [Filter.eventually_ge_atTop N₀] with k hk
    have hk2 : 2 ≤ k := hN₀.trans hk; have hk_pos : (0 : ℝ) < k := by positivity
    have hD_le := log_mul_log_log_le_sq hk2; have h1 := cube_div_24_lt_sparseSeq_sub_one hk2
    have hA_real : ((sparseSeq k - 1 : ℕ) : ℝ) * (m : ℝ) ≤
        (sumDigits θ x (sparseSeq k - 1) : ℝ) := by exact_mod_cast hA_ge k hk
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm0
    have hsub_nn : 0 ≤ ((sparseSeq k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hA_gt : (k : ℝ) ^ 3 / 24 < (sumDigits θ x (sparseSeq k - 1) : ℝ) := by
      have hcast : ((sparseSeq k - 1 : ℕ) : ℝ) = (sparseSeq k : ℝ) - 1 := by
        rw [Nat.cast_sub (sparseSeq_pos k)]; simp
      have hmul : ((sparseSeq k - 1 : ℕ) : ℝ) * 1 ≤ ((sparseSeq k - 1 : ℕ) : ℝ) * (m : ℝ) := by
        gcongr
      linarith
    have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hdiv := (div_le_div₀ (by positivity) hD_le (by positivity) hA_gt.le).trans_eq
      (by field_simp : (k : ℝ) ^ 2 / ((k : ℝ) ^ 3 / 24) = 24 / (k : ℝ))
    simpa [div_eq_mul_inv] using hdiv

private lemma bracket_sparseSeq {N₀ : ℕ} (n : ℕ) :
    ∃ k : ℕ, N₀ ≤ k ∧ (sparseSeq N₀ ≤ n → sparseSeq k ≤ n ∧ n < sparseSeq (k + 1)) := by
  by_cases hn : sparseSeq N₀ ≤ n
  · obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (tendsto_sparseSeq_atTop.eventually_gt_atTop n)
    have hex : ∃ j : ℕ, n < sparseSeq j := ⟨J, hJ J le_rfl⟩
    let j₀ := Nat.find hex
    have hgt : n < sparseSeq j₀ := Nat.find_spec hex
    have hj₀_pos : 1 ≤ j₀ := by
      by_contra h0
      have hj0 : j₀ = 0 := by omega
      rw [hj0] at hgt
      have hle := strictMono_sparseSeq.monotone (Nat.zero_le N₀); omega
    refine ⟨j₀ - 1, ?_, fun _ ↦ ⟨?_, ?_⟩⟩
    · by_contra hlt
      have hle := strictMono_sparseSeq.monotone (by omega : j₀ ≤ N₀); omega
    · by_contra hlt; push Not at hlt; exact Nat.find_min hex (by omega : j₀ - 1 < j₀) hlt
    · simpa [Nat.sub_add_cancel hj₀_pos] using hgt
  · exact ⟨N₀, le_rfl, fun h ↦ absurd h hn⟩

/-- Inclusion of the constructed subset $E_{M,\theta}(\alpha)$ inside the growth rate level set
$E_\theta(\alpha)$ when technical conditions (A), (B), and (C) hold from `N₀`. -/
theorem lem_inclusion {θ : ℝ} (hθ0 : 0 < θ) {m M N₀ : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hN₀ : 2 ≤ N₀) {α : ℝ} (hα : 0 < α)
    (hcond : ∀ k, N₀ ≤ k → CondA m M α k ∧ CondB α k ∧ CondC k) :
    constructedSubset θ m M N₀ α ⊆ levelSet θ α := by
  classical
  rintro x ⟨hx_raw, hx_irr⟩
  have ⟨hx_icc, hx_inf, hx_ins, hx_non⟩ := hx_raw
  refine ⟨hx_icc, hx_irr, hx_inf, ?_⟩
  have hA : ∀ k, N₀ ≤ k → CondA m M α k := fun k hk ↦ (hcond k hk).1
  have hB : ∀ k, N₀ ≤ k → CondB α k := fun k hk ↦ (hcond k hk).2.1
  have hdig_ge_m : ∀ i : ℕ, 1 ≤ i → m ≤ ThetaExpansion.natDigit θ x i :=
    fun i hi ↦ ThetaExpansion.le_natDigit_of_infiniteExpansion hθ0 hm0 hθm hx_icc hx_inf hi
  let idx : ℕ → ℕ := fun n ↦ Classical.choose (bracket_sparseSeq (N₀ := N₀) n)
  have hidx_ge : ∀ n : ℕ, N₀ ≤ idx n := fun n ↦ (Classical.choose_spec (bracket_sparseSeq n)).1
  have hidx_le : ∀ n : ℕ, sparseSeq N₀ ≤ n → sparseSeq (idx n) ≤ n :=
    fun n hn ↦ ((Classical.choose_spec (bracket_sparseSeq n)).2 hn).1
  have hidx_lt : ∀ n : ℕ, sparseSeq N₀ ≤ n → n < sparseSeq (idx n + 1) :=
    fun n hn ↦ ((Classical.choose_spec (bracket_sparseSeq n)).2 hn).2
  have hidx_tendsto : Filter.Tendsto idx Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro K
    refine ⟨max (sparseSeq N₀) (sparseSeq K), fun n hn ↦ ?_⟩
    have hlt := hidx_lt n (le_trans (le_max_left _ _) hn)
    have hk_lt := strictMono_sparseSeq.lt_iff_lt.mp
      (lt_of_le_of_lt (le_trans (le_max_right _ _) hn) hlt)
    omega
  let D : ℕ → ℝ := fun m ↦ Real.log m * Real.log (Real.log m)
  let A : ℕ → ℕ := fun k ↦ sumDigits θ x (sparseSeq k - 1)
  let B : ℕ → ℕ := fun n ↦
    ∑ j ∈ Finset.Ico (sparseSeq (idx n)) n, ThetaExpansion.natDigit θ x (j + 1)
  have hA_ge : ∀ k : ℕ, N₀ ≤ k → (sparseSeq k - 1) * m ≤ A k :=
    fun k _ ↦ sumDigits_ge_mul hdig_ge_m (sparseSeq k - 1)
  have hA_pos_nat : ∀ k : ℕ, N₀ ≤ k → 1 ≤ A k := fun k hk ↦ by
    have h3 : 3 ≤ sparseSeq k := three_le_sparseSeq (hN₀.trans hk)
    exact le_trans (Nat.mul_pos (by omega) hm0) (hA_ge k hk)
  have hB_le : ∀ n : ℕ, sparseSeq N₀ ≤ n →
      B n ≤ M * (sparseSeq (idx n + 1) - sparseSeq (idx n)) := by
    intro n hn; set k := idx n
    have hkn : sparseSeq k ≤ n := hidx_le n hn; have hnk1 : n < sparseSeq (k + 1) := hidx_lt n hn
    calc B n = ∑ j ∈ Finset.Ico (sparseSeq k) n, ThetaExpansion.natDigit θ x (j + 1) := rfl
      _ ≤ ∑ _j ∈ Finset.Ico (sparseSeq k) n, M := by
          refine Finset.sum_le_sum fun j hj ↦ ?_; rw [Finset.mem_Ico] at hj
          have hnot_ins : ¬ IsInsertedIndex N₀ (j + 1) := by
            rintro ⟨k', _, hk'⟩
            have h1 := strictMono_sparseSeq.lt_iff_lt.mp (by omega : sparseSeq k < sparseSeq k')
            have h2 := strictMono_sparseSeq.lt_iff_lt.mp
              (by omega : sparseSeq k' < sparseSeq (k + 1))
            omega
          exact (hx_non (j + 1) (Nat.succ_pos j) hnot_ins).2
      _ = (n - sparseSeq k) * M := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      _ ≤ (sparseSeq (k + 1) - sparseSeq k) * M := by gcongr
      _ = M * (sparseSeq (k + 1) - sparseSeq k) := mul_comm _ _
  have hBA_tendsto : Filter.Tendsto (fun n : ℕ ↦ (B n : ℝ) / (A (idx n) : ℝ))
      Filter.atTop (nhds 0) := by
    have hlim_k : Filter.Tendsto
        (fun k : ℕ ↦ ((2 * M : ℕ) : ℝ) / (m : ℝ) *
          (((sparseSeq (k + 1) - sparseSeq k : ℕ) : ℝ) / (sparseSeq k : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_sparseSeq_diff_div.const_mul (((2 * M : ℕ) : ℝ) / (m : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hlim_k.comp hidx_tendsto) (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop (sparseSeq N₀)] with n hn
    set k := idx n; have hk : N₀ ≤ k := hidx_ge n
    have h3 : 3 ≤ sparseSeq k := three_le_sparseSeq (hN₀.trans hk)
    have hB_real : (B n : ℝ) ≤ (M : ℝ) * ((sparseSeq (k + 1) - sparseSeq k : ℕ) : ℝ) := by
      exact_mod_cast hB_le n hn
    have hA_real : ((sparseSeq k - 1 : ℕ) : ℝ) * (m : ℝ) ≤ (A k : ℝ) := by exact_mod_cast hA_ge k hk
    have hA_pos : (0 : ℝ) < A k := Nat.cast_pos.mpr (hA_pos_nat k hk)
    have hnk_pos : (0 : ℝ) < sparseSeq k := Nat.cast_pos.mpr (sparseSeq_pos k)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
    have hA_half : (m : ℝ) * (sparseSeq k : ℝ) / 2 ≤ (A k : ℝ) := by
      have hhalf_nk : (sparseSeq k : ℝ) / 2 ≤ ((sparseSeq k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (sparseSeq_pos k)]
        have h3r : (3 : ℝ) ≤ sparseSeq k := Nat.cast_le.mpr h3; linarith
      calc (m : ℝ) * (sparseSeq k : ℝ) / 2 = ((sparseSeq k : ℝ) / 2) * (m : ℝ) := by ring
        _ ≤ ((sparseSeq k - 1 : ℕ) : ℝ) * (m : ℝ) := by gcongr
        _ ≤ (A k : ℝ) := hA_real
    calc (B n : ℝ) / (A k : ℝ)
        ≤ ((M : ℝ) * ((sparseSeq (k + 1) - sparseSeq k : ℕ) : ℝ)) /
            ((m : ℝ) * (sparseSeq k : ℝ) / 2) := by gcongr
      _ = ((2 * M : ℕ) : ℝ) / (m : ℝ) *
            (((sparseSeq (k + 1) - sparseSeq k : ℕ) : ℝ) / (sparseSeq k : ℝ)) := by
          push_cast; have hm0' := hm_pos.ne'; have hnk0 := hnk_pos.ne'; field_simp
  have hDA_tendsto : Filter.Tendsto (fun k : ℕ ↦ D (sparseSeq k) / (A k : ℝ))
      Filter.atTop (nhds 0) := tendsto_D_div_sumDigits hm0 hN₀ hA_ge
  have hlow_lim : Filter.Tendsto
      (fun n : ℕ ↦ (α - D (sparseSeq (idx n)) / (A (idx n) : ℝ)) /
        (1 + (B n : ℝ) / (A (idx n) : ℝ)))
      Filter.atTop (nhds α) := by
    have hnum : Filter.Tendsto (fun n ↦ α - D (sparseSeq (idx n)) / (A (idx n) : ℝ))
        Filter.atTop (nhds (α - 0)) := tendsto_const_nhds.sub (hDA_tendsto.comp hidx_tendsto)
    have hden : Filter.Tendsto (fun n ↦ 1 + (B n : ℝ) / (A (idx n) : ℝ))
        Filter.atTop (nhds (1 + 0)) := tendsto_const_nhds.add hBA_tendsto
    convert hnum.div hden (by norm_num) using 1; norm_num
  have hhigh_lim : Filter.Tendsto
      (fun n : ℕ ↦ α * (D (sparseSeq (idx n + 1)) / D (sparseSeq (idx n))))
      Filter.atTop (nhds α) := by
    simpa using (tendsto_log_mul_log_log_ratio.comp hidx_tendsto).const_mul α
  have hpt : ∀ n : ℕ, sparseSeq N₀ ≤ n →
      (α - D (sparseSeq (idx n)) / (A (idx n) : ℝ)) / (1 + (B n : ℝ) / (A (idx n) : ℝ)) ≤
        growthRatio θ x n ∧
      growthRatio θ x n ≤ α * (D (sparseSeq (idx n + 1)) / D (sparseSeq (idx n))) := by
    intro n hn; set k := idx n; have hk : N₀ ≤ k := hidx_ge n; have hk2 : 2 ≤ k := hN₀.trans hk
    have hkn : sparseSeq k ≤ n := hidx_le n hn; have hnk1 : n < sparseSeq (k + 1) := hidx_lt n hn
    have hmax := maxDigit_eq_of_between hθ0 hm0 hθm hN₀ hA hα hB hx_raw hk hkn hnk1
    have hden_eq := sumDigits_sub_maxDigit_eq (sparseSeq_pos k) hkn hmax
    have hDk_pos := mul_pos (by linarith [log_sparseSeq_pos hk2] : 0 < Real.log (sparseSeq k))
      (log_log_sparseSeq_pos hk2)
    have h3 : 3 ≤ sparseSeq k := three_le_sparseSeq hk2
    have hDk_le_Dn : D (sparseSeq k) ≤ D n := log_mul_log_log_mono h3 hkn
    have hDn_le_Dk1 : D n ≤ D (sparseSeq (k + 1)) := log_mul_log_log_mono (le_trans h3 hkn) hnk1.le
    have hDn_nn : 0 ≤ D n := hDk_pos.le.trans hDk_le_Dn
    have hA_pos : (0 : ℝ) < A k := Nat.cast_pos.mpr (hA_pos_nat k hk)
    have hlnk_nn : (0 : ℝ) ≤ ThetaExpansion.natDigit θ x (sparseSeq k) := Nat.cast_nonneg _
    rw [growthRatio_def, hden_eq, hmax, mul_assoc]
    change (α - D (sparseSeq k) / (A k : ℝ)) / (1 + (B n : ℝ) / (A k : ℝ)) ≤
        ((ThetaExpansion.natDigit θ x (sparseSeq k) : ℝ) * D n) / ((A k : ℝ) + (B n : ℝ)) ∧
      ((ThetaExpansion.natDigit θ x (sparseSeq k) : ℝ) * D n) / ((A k : ℝ) + (B n : ℝ)) ≤
        α * (D (sparseSeq (k + 1)) / D (sparseSeq k))
    refine ⟨?_, ?_⟩
    · have hlnk_gt : α * (A k : ℝ) / D (sparseSeq k) - 1 <
          (ThetaExpansion.natDigit θ x (sparseSeq k) : ℝ) := by
        rw [hx_ins k hk, insertedFormula_def]
        linarith [Nat.lt_floor_add_one (α * (A k : ℝ) / D (sparseSeq k))]
      have hnum_ge : (α - D (sparseSeq k) / (A k : ℝ)) * (A k : ℝ) ≤
          (ThetaExpansion.natDigit θ x (sparseSeq k) : ℝ) * D n := by
        have h1 : (α - D (sparseSeq k) / (A k : ℝ)) * (A k : ℝ) =
            (α * (A k : ℝ) / D (sparseSeq k) - 1) * D (sparseSeq k) := by
          have hA0 : (A k : ℝ) ≠ 0 := hA_pos.ne'
          have hD0 : D (sparseSeq k) ≠ 0 := hDk_pos.ne'
          field_simp
        have h2 : (α * (A k : ℝ) / D (sparseSeq k) - 1) * D (sparseSeq k) ≤
            (ThetaExpansion.natDigit θ x (sparseSeq k) : ℝ) * D n := by
          calc (α * (A k : ℝ) / D (sparseSeq k) - 1) * D (sparseSeq k)
              ≤ (ThetaExpansion.natDigit θ x (sparseSeq k) : ℝ) * D (sparseSeq k) := by gcongr
            _ ≤ (ThetaExpansion.natDigit θ x (sparseSeq k) : ℝ) * D n := by gcongr
        linarith
      rw [show (α - D (sparseSeq k) / (A k : ℝ)) / (1 + (B n : ℝ) / (A k : ℝ)) =
          ((α - D (sparseSeq k) / (A k : ℝ)) * (A k : ℝ)) / ((A k : ℝ) + (B n : ℝ)) by
        have hA0 : (A k : ℝ) ≠ 0 := hA_pos.ne'; field_simp]
      exact div_le_div_of_nonneg_right hnum_ge (by positivity)
    · have hlnk_le : (ThetaExpansion.natDigit θ x (sparseSeq k) : ℝ) ≤
          α * (A k : ℝ) / D (sparseSeq k) := by
        rw [hx_ins k hk, insertedFormula_def]; exact Nat.floor_le (by positivity)
      have hnum : (ThetaExpansion.natDigit θ x (sparseSeq k) : ℝ) * D n ≤
          (α * (A k : ℝ) / D (sparseSeq k)) * D (sparseSeq (k + 1)) := by gcongr
      calc ((ThetaExpansion.natDigit θ x (sparseSeq k) : ℝ) * D n) / ((A k : ℝ) + (B n : ℝ))
          ≤ ((α * (A k : ℝ) / D (sparseSeq k)) * D (sparseSeq (k + 1))) / (A k : ℝ) :=
            div_le_div₀ (le_trans (mul_nonneg hlnk_nn hDn_nn) hnum) hnum hA_pos (by linarith)
        _ = α * (D (sparseSeq (k + 1)) / D (sparseSeq k)) := by
            have hA0 : (A k : ℝ) ≠ 0 := hA_pos.ne'; field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim
    (Filter.eventually_ge_atTop (sparseSeq N₀) |>.mono fun n hn ↦ (hpt n hn).1)
    (Filter.eventually_ge_atTop (sparseSeq N₀) |>.mono fun n hn ↦ (hpt n hn).2)

end Papers.arxiv_2604_00587

end
