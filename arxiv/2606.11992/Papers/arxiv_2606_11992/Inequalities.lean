module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Wang, "On the hitting time of
   Hamiltonicity in bipartite Dirac graphs", arXiv:2606.11992v1, https://arxiv.org/abs/2606.11992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.SetBernoulli.Janson
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import PaperLib.Probability.Distributions.BinomialMedian

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.Tail

/-!
# Binomial Estimates, Chernoff Tail Bounds, and Hypergeometric Janson Inequality

This module formalizes the elementary combinatorial estimates and probabilistic concentration
inequalities of Sections 2.3 and 2.4 of arXiv:2606.11992v1 (*On the hitting time of Hamiltonicity
in bipartite Dirac graphs*, Yiting Wang):

1. **Binomial and exponential estimates** (Proposition 2.4):
   `choose_le_exp_mul_div_pow`, `one_sub_le_exp_neg`, `choose_sub_left_le_choose_mul_exp`, and
   `choose_sub_both_le_choose_mul_pow`.
2. **Binomial tail inequalities and sharpness check** (Proposition 2.5):
   `binomial_real_ge_le_choose_mul_pow`,
   `binomial_real_le_le_succ_mul_pmf`, and the sharp counterexample
   `binomial_real_le_not_le_mul_pmf_counterexample` at `(n, p, t) = (2, 2/3, 1)`.
3. **Multiplicative and large-deviation Chernoff bounds** (Propositions 2.6–2.7):
   `binomial_chernoff_upper`,
   `binomial_chernoff_lower`, and `binomial_chernoff_large`.
4. **Hypergeometric Janson inequality** (Proposition 2.8):
   `hypergeometric_janson_bound` on uniform `m`-subsets `Ω.powersetCard m`.

## Main declarations

* `Papers.«arxiv-2606.11992».choose_le_exp_mul_div_pow`,
  `Papers.«arxiv-2606.11992».one_sub_le_exp_neg`,
  `Papers.«arxiv-2606.11992».choose_sub_left_le_choose_mul_exp`,
  `Papers.«arxiv-2606.11992».choose_sub_both_le_choose_mul_pow`: the four binomial and
  exponential estimates of Proposition 2.4.
* `Papers.«arxiv-2606.11992».binomial_real_ge_le_choose_mul_pow`,
  `Papers.«arxiv-2606.11992».binomial_real_le_le_succ_mul_pmf`,
  `Papers.«arxiv-2606.11992».binomial_real_le_not_le_mul_pmf_counterexample`: binomial upper-
  and lower-tail bounds and off-by-one sharpness witness at `(2, 2/3, 1)`.
* `Papers.«arxiv-2606.11992».binomial_chernoff_upper`,
  `Papers.«arxiv-2606.11992».binomial_chernoff_lower`,
  `Papers.«arxiv-2606.11992».binomial_chernoff_large`: multiplicative and large-deviation
  Chernoff bounds for `Bin(n, p)`.
* `Papers.«arxiv-2606.11992».hypergeometric_janson_bound`: Janson's lower-tail inequality for
  uniform `m`-subsets of a finite universe `Ω`.

## Source correspondence

* `arxiv__1_.tex`: Proposition 2.4 (lines 307–315),
  Proposition 2.5 (lines 319–327), Proposition 2.6 (lines 329–335), Proposition 2.7
  (lines 337–339), Proposition 2.8 (lines 341–347).

## Formalization notes

* In Proposition 2.5 (line 320), the lower-tail bound is stated as
  `\Pr(X \le t) \le t \binom{n}{t} p^t (1-p)^{n-t}` for `t < np`; because `{0, \dots, t}` has
  `t + 1` integers rather than `t`, the sharp factor is `t + 1`
  (`binomial_real_le_le_succ_mul_pmf`), as witnessed by `(n, p, t) = (2, 2/3, 1)` (`1 < 4/3`)
  where `5/9 > 4/9` (`binomial_real_le_not_le_mul_pmf_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2606_11992

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory unitInterval

/-! ### 1. Basic Binomial and Exponential Estimates (Proposition 2.4) -/

section BasicEstimates

/-- **Proposition 2.4 (1)**: For `n, t : ℕ` with `1 ≤ t`, `n.choose t ≤ (e * n / t) ^ t`. -/
theorem choose_le_exp_mul_div_pow (n : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (n.choose t : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (t : ℝ)) ^ t := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  by_cases hnt : n < t
  · rw [Nat.choose_eq_zero_of_lt hnt, Nat.cast_zero]
    positivity
  · push Not at hnt
    have hterm : (t : ℝ) ^ t / (t.factorial : ℝ) ≤ Real.exp (t : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg t) (t + 1)
      have hmem : t ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.lt_succ_self t)
      exact (Finset.single_le_sum (fun k _ ↦ by positivity) hmem).trans hsum
    have hexp_t : Real.exp (t : ℝ) = (Real.exp 1) ^ t := by
      rw [← Real.exp_nat_mul, mul_one]
    have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    have ht_pow : (t : ℝ) ^ t ≤ (Real.exp 1) ^ t * (t.factorial : ℝ) := by
      rw [hexp_t, div_le_iff₀ hfac_pos] at hterm
      exact hterm
    have hdesc : (n.choose t : ℝ) * (t.factorial : ℝ) ≤ (n : ℝ) ^ t := by
      have hnat : n.choose t * t.factorial ≤ n ^ t := by
        rw [Nat.choose_eq_descFactorial_div_factorial]
        exact (Nat.div_mul_le_self _ _).trans (Nat.descFactorial_le_pow n t)
      exact_mod_cast hnat
    rw [div_pow, mul_pow, le_div_iff₀ (pow_pos ht_pos t)]
    calc
      (n.choose t : ℝ) * (t : ℝ) ^ t
          ≤ (n.choose t : ℝ) * ((Real.exp 1) ^ t * (t.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left ht_pow (Nat.cast_nonneg _)
      _ = (Real.exp 1) ^ t * ((n.choose t : ℝ) * (t.factorial : ℝ)) := by ring
      _ ≤ (Real.exp 1) ^ t * (n : ℝ) ^ t :=
            mul_le_mul_of_nonneg_left hdesc (by positivity)

/-- **Proposition 2.4 (2)**: For all `p : ℝ`, `1 - p ≤ exp (-p)`. -/
theorem one_sub_le_exp_neg (p : ℝ) : 1 - p ≤ Real.exp (-p) := by
  linarith [Real.add_one_le_exp (-p)]

/-- **Proposition 2.4 (3)**: For `1 ≤ n` and `s + t ≤ n`,
`((n - s).choose t : ℝ) ≤ (n.choose t : ℝ) * exp (-s * t / n)`. -/
theorem choose_sub_left_le_choose_mul_exp {n s t : ℕ} (hn : 1 ≤ n) (hst : s + t ≤ n) :
    ((n - s).choose t : ℝ) ≤ (n.choose t : ℝ) * Real.exp (-(s : ℝ) * (t : ℝ) / (n : ℝ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hst' : s + t ≤ n := by omega
    have hns_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by
      have : (1 : ℕ) ≤ n - t := by omega
      exact (Nat.cast_pos (α := ℝ)).mpr this
    have hn_pos : (0 : ℝ) < (n : ℝ) := (Nat.cast_pos (α := ℝ)).mpr hn
    have hstep_nat : (n - s).choose (t + 1) * (t + 1) = (n - s).choose t * (n - s - t) := by
      have := Nat.choose_succ_right_eq (n - s) t
      omega
    have hstep_nat' : n.choose (t + 1) * (t + 1) = n.choose t * (n - t) := by
      have := Nat.choose_succ_right_eq n t
      omega
    have hratio : ((n - s - t : ℕ) : ℝ) / ((n - t : ℕ) : ℝ) ≤
        Real.exp (-(s : ℝ) * (1 : ℝ) / (n : ℝ)) := by
      rw [mul_one]
      have hcast1 : ((n - s - t : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) - (t : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have hcast2 : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := Nat.cast_sub (by omega)
      have hsub_le : ((n - s - t : ℕ) : ℝ) / ((n - t : ℕ) : ℝ) ≤ 1 - (s : ℝ) / (n : ℝ) := by
        have hns_pos' : (0 : ℝ) < (n : ℝ) - (t : ℝ) := by rwa [← hcast2]
        rw [hcast1, hcast2, div_le_iff₀ hns_pos']
        have : (s : ℝ) / (n : ℝ) * (t : ℝ) ≥ 0 := by positivity
        calc
          (n : ℝ) - (s : ℝ) - (t : ℝ)
              ≤ (n : ℝ) - (s : ℝ) - (t : ℝ) + (s : ℝ) / (n : ℝ) * (t : ℝ) := by linarith
          _ = (1 - (s : ℝ) / (n : ℝ)) * ((n : ℝ) - (t : ℝ)) := by
              field_simp [hn_pos.ne']
              ring
      have hexp_eq : -(s : ℝ) / (n : ℝ) = -((s : ℝ) / (n : ℝ)) := by ring
      rw [hexp_eq]
      exact hsub_le.trans (one_sub_le_exp_neg ((s : ℝ) / (n : ℝ)))
    have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos t)
    have h1 : ((n - s).choose (t + 1) : ℝ) =
        ((n - s).choose t : ℝ) * ((n - s - t : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) := by
      have hcast : ((n - s).choose (t + 1) : ℝ) * ((t + 1 : ℕ) : ℝ) =
          ((n - s).choose t : ℝ) * ((n - s - t : ℕ) : ℝ) := by exact_mod_cast hstep_nat
      exact (eq_div_iff ht1_pos.ne').mpr hcast
    have h2 : (n.choose (t + 1) : ℝ) =
        (n.choose t : ℝ) * ((n - t : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) := by
      have hcast : (n.choose (t + 1) : ℝ) * ((t + 1 : ℕ) : ℝ) =
          (n.choose t : ℝ) * ((n - t : ℕ) : ℝ) := by exact_mod_cast hstep_nat'
      exact (eq_div_iff ht1_pos.ne').mpr hcast
    rw [h1, h2]
    have h_ih := ih hst'
    calc
      ((n - s).choose t : ℝ) * ((n - s - t : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)
          = ((n - s).choose t : ℝ) * (((n - s - t : ℕ) : ℝ) / ((n - t : ℕ) : ℝ)) *
              (((n - t : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
            rw [mul_assoc, div_mul_div_cancel₀ hns_pos.ne', mul_div_assoc]
      _ ≤ ((n.choose t : ℝ) * Real.exp (-(s : ℝ) * (t : ℝ) / (n : ℝ))) *
            Real.exp (-(s : ℝ) * 1 / (n : ℝ)) *
            (((n - t : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
            gcongr
      _ = (n.choose t : ℝ) * ((n - t : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) *
            Real.exp (-(s : ℝ) * ((t + 1 : ℕ) : ℝ) / (n : ℝ)) := by
            have hexp_eq : -(s : ℝ) * (t : ℝ) / (n : ℝ) + -(s : ℝ) * 1 / (n : ℝ) =
                -(s : ℝ) * ((t + 1 : ℕ) : ℝ) / (n : ℝ) := by
              push_cast; ring
            rw [mul_assoc (n.choose t : ℝ), ← Real.exp_add, hexp_eq]
            ring

/-- **Proposition 2.4 (4)**: For `1 ≤ n` and `s ≤ t ≤ n`,
`((n - s).choose (t - s) : ℝ) ≤ (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ s`. -/
theorem choose_sub_both_le_choose_mul_pow {n s t : ℕ} (hn : 1 ≤ n) (hst : s ≤ t) (htn : t ≤ n) :
    ((n - s).choose (t - s) : ℝ) ≤ (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hst' : s ≤ t := by omega
    have hns_pos : (0 : ℝ) < ((n - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnat : (n - (s + 1)).choose (t - (s + 1)) * (n - s) =
        (n - s).choose (t - s) * (t - s) := by
      have h1 : n - s = (n - (s + 1)) + 1 := by omega
      have h2 : t - s = (t - (s + 1)) + 1 := by omega
      have h2' := Nat.choose_succ_right_eq (n - (s + 1)) (t - (s + 1))
      have h3' := Nat.choose_succ_succ (n - (s + 1)) (t - (s + 1))
      simp only [Nat.succ_eq_add_one] at h3'
      rw [← h1, ← h2] at h3'
      rw [← h2] at h2'
      have h4 : (n - (s + 1)) - (t - (s + 1)) = n - t := by omega
      rw [h4] at h2'
      have hts : t - s + (n - t) = n - s := by omega
      nlinarith
    have hratio : ((t - s : ℕ) : ℝ) / ((n - s : ℕ) : ℝ) ≤ (t : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hns_pos hn_pos, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have hst_r : (s : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hst'
      have htn_r : (t : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr htn
      nlinarith
    have hstep : ((n - (s + 1)).choose (t - (s + 1)) : ℝ) =
        ((n - s).choose (t - s) : ℝ) * (((t - s : ℕ) : ℝ) / ((n - s : ℕ) : ℝ)) := by
      have hcast : ((n - (s + 1)).choose (t - (s + 1)) : ℝ) * ((n - s : ℕ) : ℝ) =
          ((n - s).choose (t - s) : ℝ) * ((t - s : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [mul_div_assoc']
      exact (eq_div_iff hns_pos.ne').mpr hcast
    rw [hstep, pow_succ]
    calc
      ((n - s).choose (t - s) : ℝ) * (((t - s : ℕ) : ℝ) / ((n - s : ℕ) : ℝ))
          ≤ ((n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ s) * ((t : ℝ) / (n : ℝ)) := by
            gcongr
            exact ih hst'
      _ = (n.choose t : ℝ) * (((t : ℝ) / (n : ℝ)) ^ s * ((t : ℝ) / (n : ℝ))) := by ring

end BasicEstimates

/-! ### 2. Binomial Tail Inequalities (Proposition 2.5) -/

section BinomialTails

/-- **Proposition 2.5 (upper tail)**: For `X ~ Bin(n, p)` and `t : ℕ`,
`ℙ(X ≥ t) ≤ n.choose t * p ^ t`. -/
theorem binomial_real_ge_le_choose_mul_pow (n t : ℕ) (p : unitInterval) :
    Bin(n, p).real (Set.Ici t) ≤ (n.choose t : ℝ) * (p : ℝ) ^ t := by
  by_cases hnt : n < t
  · have hempty : (Set.Ici t ∩ Set.Iic n : Set ℕ) = ∅ := by
      ext k; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic, Set.mem_empty_iff_false,
        iff_false]; omega
    have hzero : Bin(n, p).real (Set.Ici t) = 0 := by
      have hsupp : Bin(n, p).real (Set.Iic n) = 1 := by
        have hbin := add_pow (p : ℝ) (1 - (p : ℝ)) n
        rw [add_sub_cancel, one_pow] at hbin
        rw [binomial_real_Iic_eq_sum n n p]
        calc
          ∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)
              = ∑ k ∈ Finset.range (n + 1),
                  (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * (n.choose k : ℝ) :=
                Finset.sum_congr rfl fun k _ ↦ by ring
          _ = 1 := hbin.symm
      have hle : Bin(n, p).real (Set.Ici t) ≤ Bin(n, p).real (Set.Ici t ∩ Set.Iic n) := by
        have hdiff : Bin(n, p).real (Set.Iic n)ᶜ = 0 := by
          rw [probReal_compl_eq_one_sub measurableSet_Iic, hsupp, sub_self]
        calc
          Bin(n, p).real (Set.Ici t)
              ≤ Bin(n, p).real ((Set.Ici t ∩ Set.Iic n) ∪ (Set.Iic n)ᶜ) :=
                measureReal_mono (fun k hk ↦ by
                  by_cases hkn : k ≤ n
                  · exact Or.inl ⟨hk, hkn⟩
                  · exact Or.inr hkn) (measure_ne_top _ _)
          _ ≤ Bin(n, p).real (Set.Ici t ∩ Set.Iic n) + Bin(n, p).real (Set.Iic n)ᶜ :=
                measureReal_union_le _ _
          _ = Bin(n, p).real (Set.Ici t ∩ Set.Iic n) := by rw [hdiff, add_zero]
      rw [hempty, measureReal_empty] at hle
      exact le_antisymm hle measureReal_nonneg
    rw [hzero]
    have hp_nn : 0 ≤ (p : ℝ) := p.2.1
    positivity
  · push Not at hnt
    have hsum_Ici : Bin(n, p).real (Set.Ici t) =
        ∑ k ∈ Finset.Icc t n, (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
      change Bin(n, p).real {k | t ≤ k} = _
      rw [TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta p,
        ← TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta p]
    have hterm : ∀ k ∈ Finset.Icc t n,
        (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) ≤
          (n.choose t : ℝ) * (p : ℝ) ^ t *
            (((n - t).choose (k - t) : ℝ) * (p : ℝ) ^ (k - t) *
              (1 - (p : ℝ)) ^ ((n - t) - (k - t))) := by
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨htk, hkn⟩
      have hch_le : n.choose k ≤ n.choose t * (n - t).choose (k - t) := by
        have hmul := @Nat.choose_mul n k t htk
        calc
          n.choose k ≤ n.choose k * k.choose t :=
            Nat.le_mul_of_pos_right _ (Nat.choose_pos htk)
          _ = n.choose t * (n - t).choose (k - t) := hmul
      have hch_r : (n.choose k : ℝ) ≤ (n.choose t : ℝ) * ((n - t).choose (k - t) : ℝ) := by
        exact_mod_cast hch_le
      have hp_eq : (p : ℝ) ^ k = (p : ℝ) ^ t * (p : ℝ) ^ (k - t) := by
        rw [← pow_add, Nat.add_sub_of_le htk]
      have hq_eq : (1 - (p : ℝ)) ^ (n - k) = (1 - (p : ℝ)) ^ ((n - t) - (k - t)) := by
        congr 1; omega
      rw [hp_eq, hq_eq]
      have hp_nn : 0 ≤ (p : ℝ) := p.2.1
      have hq_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
      calc
        (n.choose k : ℝ) * ((p : ℝ) ^ t * (p : ℝ) ^ (k - t)) *
            (1 - (p : ℝ)) ^ ((n - t) - (k - t))
            ≤ ((n.choose t : ℝ) * ((n - t).choose (k - t) : ℝ)) *
                ((p : ℝ) ^ t * (p : ℝ) ^ (k - t)) *
                (1 - (p : ℝ)) ^ ((n - t) - (k - t)) := by gcongr
        _ = (n.choose t : ℝ) * (p : ℝ) ^ t *
              (((n - t).choose (k - t) : ℝ) * (p : ℝ) ^ (k - t) *
                (1 - (p : ℝ)) ^ ((n - t) - (k - t))) := by ring
    have hreindex : ∑ k ∈ Finset.Icc t n,
        ((n - t).choose (k - t) : ℝ) * (p : ℝ) ^ (k - t) *
          (1 - (p : ℝ)) ^ ((n - t) - (k - t)) =
        Bin(n - t, p).real (Set.Iic (n - t)) := by
      rw [binomial_real_Iic_eq_sum (n - t) (n - t) p, Nat.range_succ_eq_Iic]
      refine Finset.sum_nbij (fun k ↦ k - t)
        (fun k hk ↦ Finset.mem_Iic.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          dsimp only at h
          have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1; omega)
        (fun j hj ↦ ⟨j + t, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_Iic.mp hj; omega⟩,
          by dsimp only; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_Ici]
    calc
      ∑ k ∈ Finset.Icc t n, (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)
          ≤ ∑ k ∈ Finset.Icc t n, (n.choose t : ℝ) * (p : ℝ) ^ t *
              (((n - t).choose (k - t) : ℝ) * (p : ℝ) ^ (k - t) *
                (1 - (p : ℝ)) ^ ((n - t) - (k - t))) := Finset.sum_le_sum hterm
      _ = (n.choose t : ℝ) * (p : ℝ) ^ t *
            ∑ k ∈ Finset.Icc t n,
              ((n - t).choose (k - t) : ℝ) * (p : ℝ) ^ (k - t) *
                (1 - (p : ℝ)) ^ ((n - t) - (k - t)) := (Finset.mul_sum ..).symm
      _ = (n.choose t : ℝ) * (p : ℝ) ^ t * Bin(n - t, p).real (Set.Iic (n - t)) := by
            rw [hreindex]
      _ ≤ (n.choose t : ℝ) * (p : ℝ) ^ t * 1 := by
            have : 0 ≤ (n.choose t : ℝ) * (p : ℝ) ^ t := by
              have : 0 ≤ (p : ℝ) := p.2.1; positivity
            have hle1 : Bin(n - t, p).real (Set.Iic (n - t)) ≤ 1 :=
              (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
            exact mul_le_mul_of_nonneg_left hle1 this
      _ = (n.choose t : ℝ) * (p : ℝ) ^ t := mul_one _

/-- **Proposition 2.5 (lower tail, sharp `(t + 1)` form)**: For `X ~ Bin(n, p)` and `t : ℕ` with
`t ≤ n * p`, `ℙ(X ≤ t) ≤ (t + 1) * n.choose t * p ^ t * (1 - p) ^ (n - t)`. -/
theorem binomial_real_le_le_succ_mul_pmf (n t : ℕ) (p : unitInterval)
    (ht : (t : ℝ) ≤ (n : ℝ) * (p : ℝ)) :
    Bin(n, p).real (Set.Iic t) ≤
      ((t + 1 : ℕ) : ℝ) * ((n.choose t : ℝ) * (p : ℝ) ^ t * (1 - (p : ℝ)) ^ (n - t)) := by
  let f : ℕ → ℝ := fun l ↦ (n.choose l : ℝ) * (p : ℝ) ^ l * (1 - (p : ℝ)) ^ (n - l)
  have hmono : ∀ l : ℕ, ((l + 1 : ℕ) : ℝ) ≤ (n : ℝ) * (p : ℝ) → f l ≤ f (l + 1) := by
    intro l hlt_np
    have hln : l + 1 ≤ n := by
      by_contra! hgt
      have hp1 : (p : ℝ) ≤ 1 := p.2.2
      have hnp_le : (n : ℝ) * (p : ℝ) ≤ (n : ℝ) := by
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
      have hn_lt : (n : ℝ) < ((l + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hgt
      linarith
    have hstep_nat : n.choose (l + 1) * (l + 1) = n.choose l * (n - l) := by
      have := Nat.choose_succ_right_eq n l
      omega
    have hstep_r : (n.choose (l + 1) : ℝ) * ((l + 1 : ℕ) : ℝ) =
        (n.choose l : ℝ) * ((n - l : ℕ) : ℝ) := by
      have h := congrArg (fun x : ℕ ↦ (x : ℝ)) hstep_nat
      push_cast at h ⊢
      exact h
    have hpow_p : (p : ℝ) ^ (l + 1) = (p : ℝ) ^ l * (p : ℝ) := pow_succ _ _
    have hpow_q : (1 - (p : ℝ)) ^ (n - l) =
        (1 - (p : ℝ)) ^ (n - (l + 1)) * (1 - (p : ℝ)) := by
      rw [show n - l = (n - (l + 1)) + 1 by omega, pow_succ]
    have hp_nn : 0 ≤ (p : ℝ) := p.2.1
    have hq_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have hmul_ineq : ((l + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ≤ ((n - l : ℕ) : ℝ) * (p : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast at hlt_np ⊢
      linarith
    have hpos : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos l)
    have hscaled : f l * ((l + 1 : ℕ) : ℝ) ≤ f (l + 1) * ((l + 1 : ℕ) : ℝ) := by
      dsimp only [f]
      calc
        (n.choose l : ℝ) * (p : ℝ) ^ l * (1 - (p : ℝ)) ^ (n - l) * ((l + 1 : ℕ) : ℝ)
            = (n.choose l : ℝ) * (p : ℝ) ^ l * (1 - (p : ℝ)) ^ (n - (l + 1)) *
                (((l + 1 : ℕ) : ℝ) * (1 - (p : ℝ))) := by
              rw [hpow_q]; ring
        _ ≤ (n.choose l : ℝ) * (p : ℝ) ^ l * (1 - (p : ℝ)) ^ (n - (l + 1)) *
              (((n - l : ℕ) : ℝ) * (p : ℝ)) := by
              have : 0 ≤ (n.choose l : ℝ) * (p : ℝ) ^ l * (1 - (p : ℝ)) ^ (n - (l + 1)) := by
                positivity
              exact mul_le_mul_of_nonneg_left hmul_ineq this
        _ = ((n.choose l : ℝ) * ((n - l : ℕ) : ℝ)) * ((p : ℝ) ^ l * (p : ℝ)) *
              (1 - (p : ℝ)) ^ (n - (l + 1)) := by ring
        _ = ((n.choose (l + 1) : ℝ) * ((l + 1 : ℕ) : ℝ)) * ((p : ℝ) ^ l * (p : ℝ)) *
              (1 - (p : ℝ)) ^ (n - (l + 1)) := by rw [hstep_r]
        _ = (n.choose (l + 1) : ℝ) * (p : ℝ) ^ (l + 1) *
              (1 - (p : ℝ)) ^ (n - (l + 1)) * ((l + 1 : ℕ) : ℝ) := by
              rw [hpow_p]; ring
    exact le_of_mul_le_mul_right hscaled hpos
  have hle_ft : ∀ l ∈ Finset.Iic t, f l ≤ f t := by
    intro l hl
    have hlt : l ≤ t := Finset.mem_Iic.mp hl
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt
    have hstep_d : ∀ d : ℕ, ((l + d : ℕ) : ℝ) ≤ (n : ℝ) * (p : ℝ) → f l ≤ f (l + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hnp_succ
        have hnp_d : ((l + d : ℕ) : ℝ) ≤ (n : ℝ) * (p : ℝ) := by
          have : ((l + d : ℕ) : ℝ) ≤ ((l + (d + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          linarith
        exact (ih hnp_d).trans (hmono (l + d) hnp_succ)
    subst hd
    exact hstep_d d ht
  rw [binomial_real_Iic_eq_sum n t p, Nat.range_succ_eq_Iic]
  calc
    ∑ l ∈ Finset.Iic t, f l ≤ ∑ _l ∈ Finset.Iic t, f t := Finset.sum_le_sum hle_ft
    _ = ((t + 1 : ℕ) : ℝ) * f t := by
      rw [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul]

/-- **Sharpness counterexample for Proposition 2.5**: at `(n, p, t) = (2, 2/3, 1)` (where
`0 < t`, `0 < p < 1`, and `t = 1 < 4/3 = n * p`),
`ℙ(Bin(2, 2/3) ≤ 1) = 5/9 > 1 * 2.choose 1 * (2/3)^1 * (1/3)^1 = 4/9`, showing that the factor
`t + 1` in `binomial_real_le_le_succ_mul_pmf` cannot be tightened to `t`. -/
theorem binomial_real_le_not_le_mul_pmf_counterexample :
    ∃ (n t : ℕ) (p : unitInterval),
      0 < t ∧ (0 : ℝ) < (p : ℝ) ∧ (p : ℝ) < 1 ∧ (t : ℝ) < (n : ℝ) * (p : ℝ) ∧
        ((t : ℝ) * ((n.choose t : ℝ) * (p : ℝ) ^ t * (1 - (p : ℝ)) ^ (n - t))) <
          Bin(n, p).real (Set.Iic t) := by
  let p₀ : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  refine ⟨2, 1, p₀, Nat.one_pos, by norm_num [p₀], by norm_num [p₀], by norm_num [p₀], ?_⟩
  rw [binomial_real_Iic_eq_sum 2 1 p₀, Nat.range_succ_eq_Iic]
  have hIic : (Finset.Iic 1 : Finset ℕ) = {0, 1} := by decide
  rw [hIic, Finset.sum_pair (by decide)]
  norm_num [p₀]

end BinomialTails

/-! ### 3. Multiplicative and Large-Deviation Chernoff Bounds (Propositions 2.6–2.7) -/

section ChernoffBounds

/-- **Proposition 2.6 (1) (Multiplicative Chernoff upper tail)**: For `X ~ Bin(n, p)` and
`ε ∈ (0, 1)`, `ℙ(X ≥ (1 + ε) n p) ≤ exp (-ε^2 n p / 3)`. -/
theorem binomial_chernoff_upper (n : ℕ) (p : unitInterval) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Bin(n, p).real {k : ℕ | (1 + ε) * ((n : ℝ) * (p : ℝ)) ≤ (k : ℝ)} ≤
      Real.exp (-ε ^ 2 * ((n : ℝ) * (p : ℝ)) / 3) := by
  have h := binomial_real_ge_one_add_mul_le_exp_div_three n p hε0 hε1
  have hset : {k : ℕ | (1 + ε) * ((n : ℝ) * (p : ℝ)) ≤ (k : ℝ)} =
      {k : ℕ | (1 + ε) * ((p : ℝ) * (n : ℝ)) ≤ (k : ℝ)} := by
    ext k; simp only [Set.mem_ofPred_eq]; rw [mul_comm (n : ℝ) (p : ℝ)]
  rw [hset]
  exact h.trans_eq (by congr 1; ring)

/-- **Proposition 2.6 (2) (Multiplicative Chernoff lower tail)**: For `X ~ Bin(n, p)` and
`ε ≥ 0`, `ℙ(X ≤ (1 - ε) n p) ≤ exp (-ε^2 n p / 2)`. -/
theorem binomial_chernoff_lower (n : ℕ) (p : unitInterval) {ε : ℝ} (hε0 : 0 ≤ ε) :
    Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (1 - ε) * ((n : ℝ) * (p : ℝ))} ≤
      Real.exp (-ε ^ 2 * ((n : ℝ) * (p : ℝ)) / 2) := by
  have h := binomial_real_le_one_sub_mul_le_exp n p hε0
  have hset : {k : ℕ | (k : ℝ) ≤ (1 - ε) * ((n : ℝ) * (p : ℝ))} =
      {k : ℕ | (k : ℝ) ≤ (1 - ε) * ((p : ℝ) * (n : ℝ))} := by
    ext k; simp only [Set.mem_ofPred_eq]; rw [mul_comm (n : ℝ) (p : ℝ)]
  rw [hset]
  exact h.trans_eq (by congr 1; ring)

/-- **Proposition 2.7 (Large-deviation Chernoff bound)**: For `X ~ Bin(n, p)` and `t ≥ 2 e n p`,
`ℙ(X ≥ t) ≤ 2 ^ (-t)`. -/
theorem binomial_chernoff_large (n : ℕ) (p : unitInterval) {t : ℝ}
    (ht : 2 * Real.exp 1 * ((n : ℝ) * (p : ℝ)) ≤ t) :
    Bin(n, p).real {k : ℕ | t ≤ (k : ℝ)} ≤ (2 : ℝ) ^ (-t) := by
  by_cases ht_pos : 0 < t
  · let k₀ : ℕ := ⌈t⌉₊
    have hk₀_ge : t ≤ (k₀ : ℝ) := Nat.le_ceil t
    have hk₀_pos : 1 ≤ k₀ := Nat.ceil_pos.mpr ht_pos
    have hk₀_rpos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk₀_pos
    have heq : {k : ℕ | t ≤ (k : ℝ)} = Set.Ici k₀ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_Ici, k₀]
      exact Nat.ceil_le.symm
    rw [heq]
    have hbase : Real.exp 1 * (n : ℝ) * (p : ℝ) / (k₀ : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hk₀_rpos (by norm_num)]
      linarith
    have hp_nn : 0 ≤ (p : ℝ) := p.2.1
    have hbase_nn : 0 ≤ Real.exp 1 * (n : ℝ) * (p : ℝ) / (k₀ : ℝ) := by positivity
    calc
      Bin(n, p).real (Set.Ici k₀)
          ≤ (n.choose k₀ : ℝ) * (p : ℝ) ^ k₀ := binomial_real_ge_le_choose_mul_pow n k₀ p
      _ ≤ (Real.exp 1 * (n : ℝ) / (k₀ : ℝ)) ^ k₀ * (p : ℝ) ^ k₀ :=
          mul_le_mul_of_nonneg_right (choose_le_exp_mul_div_pow n hk₀_pos) (by positivity)
      _ = (Real.exp 1 * (n : ℝ) * (p : ℝ) / (k₀ : ℝ)) ^ k₀ := by
          rw [← mul_pow]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) ^ k₀ := pow_le_pow_left₀ hbase_nn hbase k₀
      _ = (2 : ℝ) ^ (-(k₀ : ℝ)) := by
          rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_neg (by norm_num)]
      _ ≤ (2 : ℝ) ^ (-t) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hk₀_ge)
  · push Not at ht_pos
    have hp_nn : 0 ≤ (p : ℝ) := p.2.1
    have hnp_nn : 0 ≤ 2 * Real.exp 1 * ((n : ℝ) * (p : ℝ)) := by positivity
    have ht0 : t = 0 := le_antisymm ht_pos (hnp_nn.trans ht)
    subst ht0
    simp only [neg_zero, Real.rpow_zero]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ

end ChernoffBounds

/-! ### 4. Hypergeometric Janson Inequality (Proposition 2.8) -/

section HypergeometricJanson

private lemma sum_powerset_bern {α : Type*} (s : Finset α) (q : ℝ) :
    ∑ K ∈ s.powerset, q ^ #K * (1 - q) ^ (#s - #K) = 1 := by
  have hbin := add_pow q (1 - q) #s
  rw [add_sub_cancel, one_pow] at hbin
  rw [Finset.sum_powerset]
  calc
    ∑ m ∈ Finset.range (#s + 1), ∑ K ∈ s.powersetCard m, q ^ #K * (1 - q) ^ (#s - #K)
        = ∑ m ∈ Finset.range (#s + 1), q ^ m * (1 - q) ^ (#s - m) * ((#s).choose m : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hconst : ∀ K ∈ s.powersetCard k,
              q ^ #K * (1 - q) ^ (#s - #K) = q ^ k * (1 - q) ^ (#s - k) := fun K hK ↦ by
            rw [(Finset.mem_powersetCard.mp hK).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
            nsmul_eq_mul, mul_comm]
    _ = 1 := hbin.symm

private lemma sum_powerset_mem {α : Type*} [DecidableEq α] (s : Finset α)
    (g : Finset α → α → ℝ) :
    ∑ J ∈ s.powerset, ∑ i ∈ J, g J i = ∑ i ∈ s, ∑ J ∈ s.powerset with i ∈ J, g J i := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hJ, hiJ⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mp hJ hiJ,
      Finset.mem_filter.mpr ⟨hJ, hiJ⟩⟩
  · intro p₁ _ p₂ _ h
    cases p₁; cases p₂
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨_, hJ⟩
    rcases Finset.mem_filter.mp hJ with ⟨hJpow, hiJ⟩
    exact ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨hJpow, hiJ⟩, rfl⟩
  · intro _ _
    rfl

/-- **Proposition 2.8 (Hypergeometric Janson inequality)**: For a family `(B_i)_{i ∈ s}` of
subsets of a finite universe `Ω` with `#Ω = n`, `m ≤ n`, `p = m / n`, and `q ∈ [0, 1]`, a
uniformly chosen `m`-element subset `R ∈ Ω.powersetCard m` avoids every `B_i` with probability
at most `2 * exp (-q μ + q^2 Δ / 2)`. -/
theorem hypergeometric_janson_bound {Ω α : Type*} [DecidableEq Ω]
    [MeasurableSpace (Finset Ω)] [MeasurableSingletonClass (Finset Ω)] (U : Finset Ω)
    {m : ℕ} (hm : m ≤ #U) (s : Finset α) (B : α → Finset Ω) (hBU : ∀ i ∈ s, B i ⊆ U)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let p : unitInterval := ⟨(m : ℝ) / (#U : ℝ), by positivity, by
      by_cases hU0 : #U = 0
      · simp [hU0]
      · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hU0))).mpr (Nat.cast_le.mpr hm)⟩
    let μ : ℝ := ∑ i ∈ s, (p : ℝ) ^ #(B i)
    let Δ : ℝ := by
      classical
      exact ∑ i ∈ s, ∑ j ∈ s,
        if j ≠ i ∧ ¬ Disjoint (B i) (B j) then (p : ℝ) ^ #(B i ∪ B j) else 0
    (ProbabilityTheory.uniformOn (U.powersetCard m : Set (Finset Ω))).real
        {R : Finset Ω | ∀ i ∈ s, ¬ B i ⊆ R} ≤
      2 * Real.exp (-q * μ + q ^ 2 * Δ / 2) := by
  classical
  intro p μ Δ
  by_cases hU0 : #U = 0
  · have hm0 : m = 0 := by omega
    have hU_empty : U = ∅ := Finset.card_eq_zero.mp hU0
    subst hm0 hU_empty
    by_cases hs : s = ∅
    · subst hs
      simp only [Finset.sum_empty, mul_zero, zero_div, add_zero, Real.exp_zero, mul_one, μ, Δ]
      have hS_fin : (((∅ : Finset Ω).powersetCard 0 : Finset (Finset Ω)) : Set (Finset Ω)).Finite :=
        Set.toFinite _
      have hS_ne : (((∅ : Finset Ω).powersetCard 0 : Finset (Finset Ω)) :
          Set (Finset Ω)).Nonempty :=
        ⟨∅, by simp⟩
      have _ : IsProbabilityMeasure
          (ProbabilityTheory.uniformOn
            (((∅ : Finset Ω).powersetCard 0 : Finset (Finset Ω)) : Set (Finset Ω))) :=
        ProbabilityTheory.isProbabilityMeasure_uniformOn hS_fin hS_ne
      have h1 : (ProbabilityTheory.uniformOn
          (((∅ : Finset Ω).powersetCard 0 : Finset (Finset Ω)) : Set (Finset Ω))).real
          Set.univ = 1 := probReal_univ
      exact ((measureReal_mono
        (μ := ProbabilityTheory.uniformOn
          (((∅ : Finset Ω).powersetCard 0 : Finset (Finset Ω)) : Set (Finset Ω)))
        (Set.subset_univ _)).trans_eq h1).trans (by norm_num)
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      have hBi₀ : B i₀ = ∅ := Finset.subset_empty.mp (hBU i₀ hi₀)
      have hempty_event : {R : Finset Ω | ∀ i ∈ s, ¬ B i ⊆ R} = ∅ := by
        ext R; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨i₀, hi₀, by simp [hBi₀]⟩
      rw [hempty_event, measureReal_empty]
      positivity
  · have hU_pos : 0 < #U := Nat.pos_of_ne_zero hU0
    let w : Finset α → ℝ := fun J ↦ q ^ #J * (1 - q) ^ (#s - #J)
    let fJ : Finset α → ℝ := fun J ↦
      -jansonMean (U : Set Ω) p J B + jansonDelta (U : Set Ω) p J B / 2
    have hw_nn : ∀ J ∈ s.powerset, 0 ≤ w J := fun J _ ↦ by
      have : 0 ≤ 1 - q := sub_nonneg.mpr hq1
      positivity
    have hw_sum : ∑ J ∈ s.powerset, w J = 1 := sum_powerset_bern s q
    have hmean_sum : ∑ J ∈ s.powerset, w J * jansonMean (U : Set Ω) p J B = q * μ := by
      have hmean_rw : ∑ J ∈ s.powerset, w J * jansonMean (U : Set Ω) p J B =
          ∑ J ∈ s.powerset, w J * ∑ i ∈ J, (p : ℝ) ^ #(B i) :=
        Finset.sum_congr rfl fun J hJ ↦ by
          rw [jansonMean_eq_sum_pow p (fun i hi ↦ Finset.coe_subset.mpr
            (hBU i (Finset.mem_powerset.mp hJ hi)))]
      rw [hmean_rw]
      have hterm : ∀ i ∈ s,
          (∑ J ∈ s.powerset with i ∈ J, w J * (p : ℝ) ^ #(B i)) = q * (p : ℝ) ^ #(B i) := by
        intro i hi
        rw [← Finset.sum_mul]
        congr 1
        let s' := s.erase i
        have hs'_card : #s' = #s - 1 := Finset.card_erase_of_mem hi
        have hbij : ∑ J ∈ s.powerset with i ∈ J, w J =
            ∑ K ∈ s'.powerset, q * (q ^ #K * (1 - q) ^ (#s' - #K)) := by
          refine Finset.sum_nbij (fun J ↦ J.erase i) ?_ ?_ ?_ ?_
          · intro J hJ
            rw [Finset.mem_filter, Finset.mem_powerset] at hJ
            rw [Finset.mem_powerset]
            exact Finset.erase_subset_erase i hJ.1
          · intro J₁ hJ₁ J₂ hJ₂ h
            dsimp only at h
            have hi₁ := (Finset.mem_filter.mp hJ₁).2
            have hi₂ := (Finset.mem_filter.mp hJ₂).2
            rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, h]
          · intro K hK
            have hKs : K ⊆ s' := Finset.mem_powerset.mp hK
            have hiK : i ∉ K := fun h ↦ (Finset.mem_erase.mp (hKs h)).1 rfl
            refine ⟨insert i K, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              (Finset.insert_subset hi (hKs.trans (Finset.erase_subset _ _))),
              Finset.mem_insert_self i K⟩, Finset.erase_insert hiK⟩
          · intro J hJ
            have hiJ := (Finset.mem_filter.mp hJ).2
            have hcardJ : #J = #(J.erase i) + 1 := (Finset.card_erase_add_one hiJ).symm
            have hleJ : #J ≤ #s := Finset.card_le_card
              (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1)
            dsimp only [w]
            rw [hcardJ, hs'_card, show #s - (#(J.erase i) + 1) = (#s - 1) - #(J.erase i) by omega,
              pow_succ']
            ring
        rw [hbij, ← Finset.mul_sum, sum_powerset_bern s' q, mul_one]
      have hrewrite : (∑ J ∈ s.powerset, w J * ∑ i ∈ J, (p : ℝ) ^ #(B i)) =
          ∑ i ∈ s, ∑ J ∈ s.powerset with i ∈ J, w J * (p : ℝ) ^ #(B i) := by
        simp_rw [Finset.mul_sum]
        exact sum_powerset_mem s (fun J i ↦ w J * (p : ℝ) ^ #(B i))
      rw [hrewrite, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hdelta_sum : ∑ J ∈ s.powerset, w J * jansonDelta (U : Set Ω) p J B = q ^ 2 * Δ := by
      let term : α → α → ℝ := fun i j ↦
        if j ≠ i ∧ ¬ Disjoint (B i) (B j) then (p : ℝ) ^ #(B i ∪ B j) else 0
      have hdelta_rw : ∑ J ∈ s.powerset, w J * jansonDelta (U : Set Ω) p J B =
          ∑ J ∈ s.powerset, w J * ∑ i ∈ J, ∑ j ∈ J, term i j :=
        Finset.sum_congr rfl fun J hJ ↦ by
          rw [jansonDelta_eq_sum_pow p (fun i hi ↦ Finset.coe_subset.mpr
            (hBU i (Finset.mem_powerset.mp hJ hi)))]
      rw [hdelta_rw]
      have hterm2 : ∀ i ∈ s, ∀ j ∈ s, j ≠ i →
          (∑ J ∈ s.powerset with i ∈ J ∧ j ∈ J, w J) = q ^ 2 := by
        intro i hi j hj hji
        let s'' := (s.erase i).erase j
        have hj_s' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hji, hj⟩
        have hs''_card : #s'' = #s - 2 := by
          rw [Finset.card_erase_of_mem hj_s', Finset.card_erase_of_mem hi]; omega
        have hbij : ∑ J ∈ s.powerset with i ∈ J ∧ j ∈ J, w J =
            ∑ K ∈ s''.powerset, q ^ 2 * (q ^ #K * (1 - q) ^ (#s'' - #K)) := by
          refine Finset.sum_nbij (fun J ↦ (J.erase i).erase j) ?_ ?_ ?_ ?_
          · intro J hJ
            rw [Finset.mem_filter, Finset.mem_powerset] at hJ
            rw [Finset.mem_powerset]
            exact Finset.erase_subset_erase j (Finset.erase_subset_erase i hJ.1)
          · intro J₁ hJ₁ J₂ hJ₂ h
            dsimp only at h
            rcases (Finset.mem_filter.mp hJ₁).2 with ⟨hi₁, hj₁⟩
            rcases (Finset.mem_filter.mp hJ₂).2 with ⟨hi₂, hj₂⟩
            have hj₁' : j ∈ J₁.erase i := Finset.mem_erase.mpr ⟨hji, hj₁⟩
            have hj₂' : j ∈ J₂.erase i := Finset.mem_erase.mpr ⟨hji, hj₂⟩
            rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hj₁', h,
              Finset.insert_erase hj₂', Finset.insert_erase hi₂]
          · intro K hK
            have hKs : K ⊆ s'' := Finset.mem_powerset.mp hK
            have hjK : j ∉ K := fun h ↦ (Finset.mem_erase.mp (hKs h)).1 rfl
            have hiK : i ∉ K := fun h ↦
              (Finset.mem_erase.mp (Finset.mem_erase.mp (hKs h)).2).1 rfl
            refine ⟨insert i (insert j K), Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              (Finset.insert_subset hi (Finset.insert_subset hj
                (hKs.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))))),
              Finset.mem_insert_self i _,
              Finset.mem_insert_of_mem (Finset.mem_insert_self j _)⟩, ?_⟩
            dsimp only
            rw [Finset.erase_insert (by simp [hji.symm, hiK]), Finset.erase_insert hjK]
          · intro J hJ
            rcases (Finset.mem_filter.mp hJ).2 with ⟨hiJ, hjJ⟩
            have hjJ' : j ∈ J.erase i := Finset.mem_erase.mpr ⟨hji, hjJ⟩
            have hcardJ : #J = #((J.erase i).erase j) + 2 := by
              rw [← Finset.card_erase_add_one hiJ, ← Finset.card_erase_add_one hjJ', Nat.add_assoc]
            have hleJ : #J ≤ #s := Finset.card_le_card
              (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1)
            dsimp only [w]
            rw [hcardJ, hs''_card,
              show #s - (#((J.erase i).erase j) + 2) = (#s - 2) - #((J.erase i).erase j) by omega,
              pow_add]
            ring
        rw [hbij, ← Finset.mul_sum, sum_powerset_bern s'' q, mul_one]
      have hrewrite2 : (∑ J ∈ s.powerset, w J * ∑ i ∈ J, ∑ j ∈ J, term i j) =
          ∑ i ∈ s, ∑ j ∈ s, (∑ J ∈ s.powerset with i ∈ J ∧ j ∈ J, w J) * term i j := by
        calc
          (∑ J ∈ s.powerset, w J * ∑ i ∈ J, ∑ j ∈ J, term i j)
              = ∑ J ∈ s.powerset, ∑ i ∈ J, ∑ j ∈ J, w J * term i j := by
                refine Finset.sum_congr rfl fun J _ ↦ ?_
                simp_rw [Finset.mul_sum]
          _ = ∑ i ∈ s, ∑ J ∈ s.powerset with i ∈ J, ∑ j ∈ J, w J * term i j :=
                sum_powerset_mem s (fun J i ↦ ∑ j ∈ J, w J * term i j)
          _ = ∑ i ∈ s, ∑ j ∈ s,
                ∑ J ∈ s.powerset with i ∈ J ∧ j ∈ J, w J * term i j := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hinner : (∑ J ∈ s.powerset with i ∈ J, ∑ j ∈ J, w J * term i j) =
                    ∑ J ∈ s.powerset, ∑ j ∈ J, if i ∈ J then w J * term i j else 0 := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun J _ ↦ ?_
                  split_ifs <;> simp
                rw [hinner, sum_powerset_mem s (fun J j ↦ if i ∈ J then w J * term i j else 0)]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.sum_filter, Finset.sum_filter]
                refine Finset.sum_congr rfl fun J _ ↦ ?_
                by_cases hiJ : i ∈ J <;> by_cases hjJ : j ∈ J <;> simp [hiJ, hjJ]
          _ = ∑ i ∈ s, ∑ j ∈ s, (∑ J ∈ s.powerset with i ∈ J ∧ j ∈ J, w J) * term i j := by
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                rw [← Finset.sum_mul]
      rw [hrewrite2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      dsimp only [term]
      split_ifs with hc
      · rw [hterm2 i hi j hj hc.1]
      · simp
    have hfJ_sum : ∑ J ∈ s.powerset, w J * fJ J = -q * μ + q ^ 2 * Δ / 2 := by
      dsimp only [fJ]
      have hsplit : ∑ J ∈ s.powerset, w J * (-jansonMean (U : Set Ω) p J B +
          jansonDelta (U : Set Ω) p J B / 2) =
          -(∑ J ∈ s.powerset, w J * jansonMean (U : Set Ω) p J B) +
            (∑ J ∈ s.powerset, w J * jansonDelta (U : Set Ω) p J B) / 2 := by
        rw [Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        ring
      rw [hsplit, hmean_sum, hdelta_sum]
      ring
    obtain ⟨J, hJ_mem, hJ_le⟩ : ∃ J ∈ s.powerset, fJ J ≤ -q * μ + q ^ 2 * Δ / 2 := by
      by_contra! hall
      have hstrict : (∑ J ∈ s.powerset, w J * (-q * μ + q ^ 2 * Δ / 2)) <
          ∑ J ∈ s.powerset, w J * fJ J := by
        refine Finset.sum_lt_sum (fun J hJ ↦ mul_le_mul_of_nonneg_left (hall J hJ).le (hw_nn J hJ))
          ⟨∅, Finset.empty_mem_powerset s, ?_⟩
        have hw0_pos : 0 < w ∅ := by
          by_cases hq1' : q = 1
          · subst hq1'
            exfalso
            have hws_pos : 0 < w s := by simp [w]
            have h1 : (∑ J ∈ s.powerset, w J * (-1 * μ + 1 ^ 2 * Δ / 2)) <
                ∑ J ∈ s.powerset, w J * fJ J :=
              Finset.sum_lt_sum (fun J hJ ↦ mul_le_mul_of_nonneg_left (hall J hJ).le (hw_nn J hJ))
                ⟨s, Finset.mem_powerset_self s,
                  mul_lt_mul_of_pos_left (hall s (Finset.mem_powerset_self s)) hws_pos⟩
            rw [← Finset.sum_mul, hw_sum, one_mul, hfJ_sum] at h1
            linarith
          · have h1q_pos : 0 < 1 - q := sub_pos.mpr (lt_of_le_of_ne hq1 hq1')
            simp only [w, Finset.card_empty, pow_zero, one_mul, tsub_zero]
            exact pow_pos h1q_pos #s
        exact mul_lt_mul_of_pos_left (hall ∅ (Finset.empty_mem_powerset s)) hw0_pos
      rw [← Finset.sum_mul, hw_sum, one_mul, hfJ_sum] at hstrict
      exact lt_irrefl _ hstrict
    have hJs : J ⊆ s := Finset.mem_powerset.mp hJ_mem
    let ber := setBer((U : Set Ω), p)
    let badSet : Set (Set Ω) := ⋂ i ∈ s, {S : Set Ω | (B i : Set Ω) ⊆ S}ᶜ
    have hber_le : ber.real badSet ≤ Real.exp (-q * μ + q ^ 2 * Δ / 2) := by
      have hmono : ber.real badSet ≤ ber.real (⋂ i ∈ J, {S : Set Ω | (B i : Set Ω) ⊆ S}ᶜ) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro S hS; simp only [badSet, Set.mem_iInter] at hS ⊢
        exact fun i hi ↦ hS i (hJs hi)
      exact hmono.trans ((janson_exp_sub_half_delta_le (U : Set Ω) p J B).trans
        (Real.exp_le_exp.mpr hJ_le))
    let goodM := (U.powersetCard m).filter fun R ↦ ∀ i ∈ s, ¬ B i ⊆ R
    have hunif_real :
        (ProbabilityTheory.uniformOn (U.powersetCard m : Set (Finset Ω))).real
          {R : Finset Ω | ∀ i ∈ s, ¬ B i ⊆ R} = (#goodM : ℝ) / ((#U).choose m : ℝ) := by
      have hinter_set : (U.powersetCard m : Set (Finset Ω)) ∩
          {R : Finset Ω | ∀ i ∈ s, ¬ B i ⊆ R} = (goodM : Set (Finset Ω)) := by
        ext R; simp [goodM]
      have hinter_fin : U.powersetCard m ∩ goodM = goodM :=
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
      rw [measureReal_def, ← ProbabilityTheory.uniformOn_inter_self (Set.toFinite _), hinter_set,
        ProbabilityTheory.uniformOn_apply_finset, ENNReal.toReal_div,
        hinter_fin, Finset.card_powersetCard]
      simp
    have hdown_ratio : ∀ k : ℕ, k ≤ m →
        (#goodM : ℝ) / ((#U).choose m : ℝ) ≤
          (#((U.powersetCard k).filter fun R ↦ ∀ i ∈ s, ¬ B i ⊆ R) : ℝ) / ((#U).choose k : ℝ) := by
      intro k hkm
      let goodK := (U.powersetCard k).filter fun R ↦ ∀ i ∈ s, ¬ B i ⊆ R
      have hch_m_pos : (0 : ℝ) < ((#U).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
      have hch_k_pos : (0 : ℝ) < ((#U).choose k : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (hkm.trans hm))
      rw [div_le_div_iff₀ hch_m_pos hch_k_pos]
      let pairs := (goodK ×ˢ goodM).filter fun p_pair ↦ p_pair.1 ⊆ p_pair.2
      have hcount_m : #pairs = #goodM * (m.choose k) := by
        have hfib : pairs = goodM.biUnion fun R_m ↦
            (R_m.powersetCard k).image fun R_k ↦ (R_k, R_m) := by
          ext ⟨R_k, R_m⟩
          simp only [pairs, goodK, goodM, Finset.mem_filter, Finset.mem_product,
            Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard, Prod.mk.injEq]
          refine ⟨fun ⟨⟨⟨⟨_, hRk_card⟩, _⟩, hRm⟩, hsub⟩ ↦
            ⟨R_m, hRm, R_k, ⟨hsub, hRk_card⟩, rfl, rfl⟩,
            fun ⟨R_m', hRm', R_k', ⟨hsub, hRk_card⟩, h1, h2⟩ ↦ ?_⟩
          subst h1 h2
          exact ⟨⟨⟨⟨hsub.trans hRm'.1.1, hRk_card⟩,
            fun i hi hBi ↦ hRm'.2 i hi (hBi.trans hsub)⟩, hRm'⟩, hsub⟩
        rw [hfib, Finset.card_biUnion]
        · have hterm : ∀ R_m ∈ goodM,
              #((R_m.powersetCard k).image fun R_k ↦ (R_k, R_m)) = m.choose k := by
            intro R_m hRm
            rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
              Finset.card_powersetCard,
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hRm).1).2]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
        · intro R₁ _ R₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hx₂ with ⟨_, _, h2⟩
          exact hne (Prod.mk.inj h2).2.symm
      have hcount_k : #pairs ≤ #goodK * ((#U - k).choose (m - k)) := by
        have hsub_pairs : pairs ⊆ goodK.biUnion fun R_k ↦
            ((U \ R_k).powersetCard (m - k)).image fun D ↦ (R_k, R_k ∪ D) := by
          intro ⟨R_k, R_m⟩ hp_mem
          simp only [pairs, Finset.mem_filter, Finset.mem_product] at hp_mem
          rw [Finset.mem_biUnion]
          refine ⟨R_k, hp_mem.1.1, Finset.mem_image.mpr ⟨R_m \ R_k, ?_, ?_⟩⟩
          · rw [Finset.mem_powersetCard]
            refine ⟨Finset.sdiff_subset_sdiff
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp_mem.1.2).1).1
              (Finset.Subset.refl _), ?_⟩
            rw [Finset.card_sdiff_of_subset hp_mem.2,
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp_mem.1.2).1).2,
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp_mem.1.1).1).2]
          · rw [Finset.union_sdiff_of_subset hp_mem.2]
        calc
          #pairs ≤ #(goodK.biUnion fun R_k ↦
              ((U \ R_k).powersetCard (m - k)).image fun D ↦ (R_k, R_k ∪ D)) :=
            Finset.card_le_card hsub_pairs
          _ ≤ ∑ R_k ∈ goodK,
              #(((U \ R_k).powersetCard (m - k)).image fun D ↦ (R_k, R_k ∪ D)) :=
            Finset.card_biUnion_le
          _ = ∑ _R_k ∈ goodK, (#U - k).choose (m - k) := by
            refine Finset.sum_congr rfl fun R_k hRk ↦ ?_
            rw [Finset.card_image_of_injOn (fun D₁ hD₁ D₂ hD₂ h ↦ ?_), Finset.card_powersetCard,
              Finset.card_sdiff_of_subset
                (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hRk).1).1,
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hRk).1).2]
            have h1 := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hD₁)
            have h2 := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hD₂)
            have hdisj₁ : Disjoint R_k D₁ := Finset.disjoint_sdiff.mono_right h1.1
            have hdisj₂ : Disjoint R_k D₂ := Finset.disjoint_sdiff.mono_right h2.1
            have hu : R_k ∪ D₁ = R_k ∪ D₂ := (Prod.mk.inj h).2
            ext x
            have hx : x ∈ R_k ∪ D₁ ↔ x ∈ R_k ∪ D₂ := by rw [hu]
            simp only [Finset.mem_union] at hx
            exact ⟨fun hD₁ ↦ (hx.mp (Or.inr hD₁)).resolve_left
              (Finset.disjoint_right.mp hdisj₁ hD₁),
              fun hD₂ ↦ (hx.mpr (Or.inr hD₂)).resolve_left
              (Finset.disjoint_right.mp hdisj₂ hD₂)⟩
          _ = #goodK * ((#U - k).choose (m - k)) := by
            rw [Finset.sum_const, smul_eq_mul]
      have hchoose_id : (#U).choose k * (#U - k).choose (m - k) = (#U).choose m * m.choose k :=
        (Nat.choose_mul hkm).symm
      have hnat_ineq : #goodM * ((#U).choose k) ≤ #goodK * ((#U).choose m) := by
        have h1 : #goodM * (m.choose k) * ((#U).choose k) ≤
            #goodK * ((#U - k).choose (m - k)) * ((#U).choose k) :=
          Nat.mul_le_mul_right _ (hcount_m ▸ hcount_k)
        have h2 : #goodM * ((#U).choose k) * (m.choose k) ≤
            #goodK * ((#U).choose m) * (m.choose k) := by
          calc
            #goodM * ((#U).choose k) * (m.choose k)
                = #goodM * (m.choose k) * ((#U).choose k) := by ring
            _ ≤ #goodK * ((#U - k).choose (m - k)) * ((#U).choose k) := h1
            _ = #goodK * ((#U).choose k * (#U - k).choose (m - k)) := by ring
            _ = #goodK * ((#U).choose m * m.choose k) := by rw [hchoose_id]
            _ = #goodK * ((#U).choose m) * (m.choose k) := by ring
        exact Nat.le_of_mul_le_mul_right h2 (Nat.choose_pos hkm)
      exact_mod_cast hnat_ineq
    let cyl : Finset Ω → Set (Set Ω) := fun R ↦
      {S : Set Ω | (R : Set Ω) ⊆ S ∧ Disjoint ((U \ R : Finset Ω) : Set Ω) S}
    have hcyl_meas : ∀ R : Finset Ω, MeasurableSet (cyl R) := fun R ↦
      (measurableSet_subset_finset R).inter (measurableSet_disjoint_finset (U \ R))
    have hcyl_prob : ∀ R ∈ U.powerset,
        ber.real (cyl R) = (p : ℝ) ^ #R * (1 - (p : ℝ)) ^ (#U - #R) := by
      intro R hR
      have hRU : R ⊆ U := Finset.mem_powerset.mp hR
      rw [setBernoulli_real_subset_inter_disjoint_finset p (Finset.coe_subset.mpr hRU)
        (Finset.coe_subset.mpr Finset.sdiff_subset) Finset.disjoint_sdiff,
        Finset.card_sdiff_of_subset hRU]
    have hcyl_disj : ∀ R₁ ∈ U.powerset, ∀ R₂ ∈ U.powerset,
        R₁ ≠ R₂ → Disjoint (cyl R₁) (cyl R₂) := by
      intro R₁ hR₁ R₂ hR₂ hne
      rw [Set.disjoint_left]
      intro S hS₁ hS₂
      apply hne
      ext x
      refine ⟨fun hx₁ ↦ ?_, fun hx₂ ↦ ?_⟩
      · by_contra hx₂
        have hxU : x ∈ U \ R₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hR₁ hx₁, hx₂⟩
        exact Set.disjoint_left.mp hS₂.2 hxU (hS₁.1 hx₁)
      · by_contra hx₁
        have hxU : x ∈ U \ R₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hR₂ hx₂, hx₁⟩
        exact Set.disjoint_left.mp hS₁.2 hxU (hS₂.1 hx₂)
    let allGood : Finset (Finset Ω) :=
      (Finset.Iic m).biUnion fun k ↦ (U.powersetCard k).filter fun R ↦ ∀ i ∈ s, ¬ B i ⊆ R
    have hallGood_sub : allGood ⊆ U.powerset := by
      intro R hR
      rcases Finset.mem_biUnion.mp hR with ⟨k, _, hRk⟩
      exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hRk).1).1
    have hallGood_bad : (⋃ R ∈ allGood, cyl R) ⊆ badSet := by
      intro S hS
      rcases Set.mem_iUnion₂.mp hS with ⟨R, hR, hSR⟩
      rcases Finset.mem_biUnion.mp hR with ⟨k, _, hRk⟩
      simp only [badSet, Set.mem_iInter, Set.mem_compl_iff]
      intro i hi hBiS
      apply (Finset.mem_filter.mp hRk).2 i hi
      intro x hxB
      have hxU : x ∈ U := hBU i hi hxB
      by_contra hxR
      exact Set.disjoint_left.mp hSR.2 (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hxU, hxR⟩))
        (hBiS hxB)
    have hsum_Iic_le : ((#goodM : ℝ) / ((#U).choose m : ℝ)) * Bin(#U, p).real (Set.Iic m) ≤
        ber.real badSet := by
      rw [binomial_real_Iic_eq_sum #U m p, Nat.range_succ_eq_Iic, Finset.mul_sum]
      calc
        ∑ k ∈ Finset.Iic m,
            (#goodM : ℝ) / ((#U).choose m : ℝ) *
              (((#U).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (#U - k))
            ≤ ∑ k ∈ Finset.Iic m,
                (#((U.powersetCard k).filter fun R ↦ ∀ i ∈ s, ¬ B i ⊆ R) : ℝ) *
                  ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (#U - k)) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkm : k ≤ m := Finset.mem_Iic.mp hk
              have hch_k_pos : (0 : ℝ) < ((#U).choose k : ℝ) :=
                Nat.cast_pos.mpr (Nat.choose_pos (hkm.trans hm))
              have hr := hdown_ratio k hkm
              have hr' : (#goodM : ℝ) / ((#U).choose m : ℝ) * ((#U).choose k : ℝ) ≤
                  (#((U.powersetCard k).filter fun R ↦ ∀ i ∈ s, ¬ B i ⊆ R) : ℝ) :=
                (le_div_iff₀ hch_k_pos).mp hr
              calc
                (#goodM : ℝ) / ((#U).choose m : ℝ) *
                    (((#U).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (#U - k))
                    = ((#goodM : ℝ) / ((#U).choose m : ℝ) * ((#U).choose k : ℝ)) *
                        ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (#U - k)) := by ring
                _ ≤ (#((U.powersetCard k).filter fun R ↦ ∀ i ∈ s, ¬ B i ⊆ R) : ℝ) *
                      ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (#U - k)) := by
                      have : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
                      have : 0 ≤ (p : ℝ) := p.2.1
                      exact mul_le_mul_of_nonneg_right hr' (by positivity)
        _ = ∑ R ∈ allGood, ber.real (cyl R) := by
              rw [Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦ by
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro R h1 h2
                have c1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).2
                have c2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2
                exact hne (c1.symm.trans c2))]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hconst : ∀ R ∈ (U.powersetCard k).filter (fun R ↦ ∀ i ∈ s, ¬ B i ⊆ R),
                  ber.real (cyl R) = (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (#U - k) := by
                intro R hR
                have hRU := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1
                rw [hcyl_prob R (Finset.mem_powerset.mpr hRU.1), hRU.2]
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        _ = ber.real (⋃ R ∈ allGood, cyl R) := by
              rw [measureReal_biUnion_finset
                (fun R₁ h1 R₂ h2 hne ↦ hcyl_disj R₁ (hallGood_sub h1) R₂ (hallGood_sub h2) hne)
                (fun R _ ↦ hcyl_meas R)]
        _ ≤ ber.real badSet := measureReal_mono hallGood_bad (measure_ne_top _ _)
    have hhalf_le : (1 / 2 : ℝ) ≤ Bin(#U, p).real (Set.Iic m) := by
      by_cases hm0 : m = 0
      · subst hm0
        rw [binomial_real_Iic_eq_sum #U 0 p, Nat.range_succ_eq_Iic]
        have hIic0 : (Finset.Iic 0 : Finset ℕ) = {0} := by decide
        have hp0 : (p : ℝ) = 0 := by simp [p]
        rw [hIic0, Finset.sum_singleton, hp0]
        norm_num
      · by_cases hmU : m = #U
        · subst hmU
          have hbin := add_pow (p : ℝ) (1 - (p : ℝ)) #U
          rw [add_sub_cancel, one_pow] at hbin
          rw [binomial_real_Iic_eq_sum #U #U p]
          have hsum1 : ∑ k ∈ Finset.range (#U + 1),
              ((#U).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (#U - k) = 1 := by
            calc
              ∑ k ∈ Finset.range (#U + 1),
                  ((#U).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (#U - k)
                  = ∑ k ∈ Finset.range (#U + 1),
                      (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (#U - k) * ((#U).choose k : ℝ) :=
                    Finset.sum_congr rfl fun k _ ↦ by ring
              _ = 1 := hbin.symm
          rw [hsum1]
          norm_num
        · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          have hm_lt : m < #U := lt_of_le_of_ne hm hmU
          exact (one_half_lt_binomial_real_Iic_of_eq_div hm_pos hm_lt rfl).le
    rw [hunif_real]
    have hratio_nn : 0 ≤ (#goodM : ℝ) / ((#U).choose m : ℝ) := by positivity
    calc
      (#goodM : ℝ) / ((#U).choose m : ℝ)
          = 2 * ((1 / 2 : ℝ) * ((#goodM : ℝ) / ((#U).choose m : ℝ))) := by ring
      _ ≤ 2 * (Bin(#U, p).real (Set.Iic m) * ((#goodM : ℝ) / ((#U).choose m : ℝ))) := by gcongr
      _ = 2 * (((#goodM : ℝ) / ((#U).choose m : ℝ)) * Bin(#U, p).real (Set.Iic m)) := by ring
      _ ≤ 2 * ber.real badSet := by gcongr
      _ ≤ 2 * Real.exp (-q * μ + q ^ 2 * Δ / 2) := by gcongr

end HypergeometricJanson

end Papers.arxiv_2606_11992
