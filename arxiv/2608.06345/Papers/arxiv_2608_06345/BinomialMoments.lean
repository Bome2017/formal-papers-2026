module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Granha Jeronimo, Qizhao Huang,
   Lenny Liu, "Dimension-Free Polylogarithmic Quantum Shadow Tomography", arXiv:2608.06345,
   https://arxiv.org/abs/2608.06345. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial Moment Bounds and Tail-Integral Estimates

This module formalizes Appendix A (`lem:binomial-moments`, `lem: binomial-coefficient-bound`)
and the shifted quadratic Hoeffding tail estimate used in Section 4 (`eq:inlier-comparator-risk`)
of *Dimension-Free Polylogarithmic Quantum Shadow Tomography* (`arXiv:2608.06345`).

## Main definitions

* `Papers.arxiv_2608_06345.binomialCount`: count of `true` outcomes in `Fin n → Bool`.
* `Papers.arxiv_2608_06345.binomialExpect`: expectation `𝔼_{K ~ Bin(n, x)}[f(K)]`.
* `Papers.arxiv_2608_06345.tailMass`: total weight of `{ω | t ≤ Z ω}` on a finite space.
* `Papers.arxiv_2608_06345.binomialMomentConst`: the numerical constant `b_q` (`b_2 = 1/4`,
  `b_q = 2 q ∫_0^∞ t^{q-1} exp(-2 t²) dt` for `q > 2`).

## Main results

* `Papers.arxiv_2608_06345.binomialExpect_eq_sum_pi_coin`: equivalence between the binomial
  sum and the product Bernoulli `PMF.pi` expectation.
* `Papers.arxiv_2608_06345.binomial_variance_eq` and
  `Papers.arxiv_2608_06345.binomial_variance_le`: exact variance `x(1 - x)/n ≤ 1/(4n)`.
* `Papers.arxiv_2608_06345.binomial_moments_bound`: Lemma A.1 (`lem:binomial-moments`),
  `𝔼_x |K/n - x|^q ≤ b_q n^{-q/2}`.
* `Papers.arxiv_2608_06345.binomial_moment_const_le` and
  `Papers.arxiv_2608_06345.binomial_moments_explicit_bound`: Lemma A.2
  (`lem: binomial-coefficient-bound`), `b_q ≤ (q/2)^{q/2}`.
* `Papers.arxiv_2608_06345.binomial_shifted_tail_sq_le`: shifted squared tail estimate
  `𝔼_x[(|K/n - x| - γ/2)_+²] ≤ n⁻¹ exp(-n γ² / 2)`.
-/

public section

namespace Papers.arxiv_2608_06345

open Finset MeasureTheory Set
open scoped unitInterval

/-! ### Binomial Expectation and Product-Coin Bridge -/

/-- Number of `true` entries in a Boolean vector `ω : Fin n → Bool`. -/
def binomialCount {n : ℕ} (ω : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ ω i = true).card

/-- Real indicator sum equals `binomialCount`. -/
theorem sum_bool_indicator_eq_binomialCount {n : ℕ} (ω : Fin n → Bool) :
    (∑ i : Fin n, if ω i then (1 : ℝ) else 0) = (binomialCount ω : ℝ) := by
  simp [binomialCount, Finset.sum_boole]

/-- Expectation `𝔼_{K ~ Bin(n, x)}[f(K)] = ∑_{k=0}^n C(n,k) x^k (1-x)^{n-k} f(k)`. -/
noncomputable def binomialExpect (n : ℕ) (x : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (Nat.choose n k : ℝ) * x ^ k * (1 - x) ^ (n - k) * f k

/-- Monotonicity of `binomialExpect` for `x ∈ [0, 1]`. -/
theorem binomialExpect_mono {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {f g : ℕ → ℝ}
    (hfg : ∀ k ≤ n, f k ≤ g k) : binomialExpect n x f ≤ binomialExpect n x g := by
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hwt : 0 ≤ (Nat.choose n k : ℝ) * x ^ k * (1 - x) ^ (n - k) := by
    have h1 := hx.1
    have h2 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    positivity
  exact mul_le_mul_of_nonneg_left (hfg k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hwt

/-- The product Bernoulli expectation over `Fin n → Bool` equals `binomialExpect`. -/
theorem binomialExpect_eq_sum_pi_coin (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (f : ℕ → ℝ) :
    ∑ ω : Fin n → Bool,
      (Cslib.Probability.PMF.pi (fun _ : Fin n ↦ Cslib.Probability.PMF.coin ⟨x, hx⟩) ω).toReal *
        f (binomialCount ω) =
    binomialExpect n x f := by
  classical
  have hpi : ∀ ω : Fin n → Bool,
      (Cslib.Probability.PMF.pi (fun _ : Fin n ↦ Cslib.Probability.PMF.coin ⟨x, hx⟩) ω).toReal =
        x ^ binomialCount ω * (1 - x) ^ (n - binomialCount ω) := by
    intro ω
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    simp_rw [Cslib.Probability.PMF.coin_apply_toReal]
    let S := Finset.univ.filter fun i : Fin n ↦ ω i = true
    have hsplit := (Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n ↦ ω i = true)
      (f := fun i : Fin n ↦ if ω i = true then x else 1 - x)).symm
    rw [hsplit]
    have h1 : ∏ i ∈ S, (if ω i = true then x else 1 - x) = x ^ S.card := by
      calc ∏ i ∈ S, (if ω i = true then x else 1 - x)
          = ∏ _i ∈ S, x :=
            Finset.prod_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2
        _ = x ^ S.card := Finset.prod_const x
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ω i = true),
        (if ω i = true then x else 1 - x) = (1 - x) ^ (n - S.card) := by
      have hcard : (Finset.univ.filter (fun i : Fin n ↦ ¬ω i = true)).card = n - S.card := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ ω i = true)
        rw [Finset.card_univ, Fintype.card_fin] at htot
        change S.card + (Finset.univ.filter (fun i : Fin n ↦ ¬ω i = true)).card = n at htot
        omega
      calc ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ω i = true),
            (if ω i = true then x else 1 - x)
          = ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ω i = true), (1 - x) :=
            Finset.prod_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_filter.mp hi).2
        _ = (1 - x) ^ (Finset.univ.filter (fun i : Fin n ↦ ¬ω i = true)).card :=
            Finset.prod_const (1 - x)
        _ = (1 - x) ^ (n - S.card) := by rw [hcard]
    rw [h1, h2]
    rfl
  simp_rw [hpi]
  rw [binomialExpect]
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n → Bool)))
    (t := Finset.range (n + 1))
    (g := fun ω : Fin n → Bool ↦ binomialCount ω)
    (fun ω _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le <|
      (Finset.card_filter_le _ _).trans_eq (by simp)))
    (fun ω ↦ x ^ binomialCount ω * (1 - x) ^ (n - binomialCount ω) * f (binomialCount ω))
  rw [← hfiber]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool ↦ binomialCount ω = k),
        x ^ binomialCount ω * (1 - x) ^ (n - binomialCount ω) * f (binomialCount ω) =
      ∑ _ω ∈ Finset.univ.filter (fun ω : Fin n → Bool ↦ binomialCount ω = k),
        (x ^ k * (1 - x) ^ (n - k) * f k) :=
    Finset.sum_congr rfl fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard :
      (Finset.univ.filter (fun ω : Fin n → Bool ↦ binomialCount ω = k)).card = Nat.choose n k := by
    have hbij :
        (Finset.univ.filter (fun ω : Fin n → Bool ↦ binomialCount ω = k)).card =
        ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
      refine Finset.card_bij
        (fun ω _ ↦ Finset.univ.filter (fun i : Fin n ↦ ω i = true)) ?_ ?_ ?_
      · intro ω hω
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hω).2⟩
      · intro ω₁ _ ω₂ _ heq
        funext i
        have hi : i ∈ Finset.univ.filter (fun j : Fin n ↦ ω₁ j = true) ↔
            i ∈ Finset.univ.filter (fun j : Fin n ↦ ω₂ j = true) := by rw [heq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases h1 : ω₁ i <;> cases h2 : ω₂ i <;> simp_all
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        refine ⟨fun i ↦ decide (i ∈ s), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hfilt : Finset.univ.filter (fun i : Fin n ↦ decide (i ∈ s) = true) = s := by
            ext i
            simp
          rw [binomialCount, hfilt, hs.2]
        · ext i
          simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  ring

/-! ### Exact Variance and Hoeffding Tail Bound -/

/-- Exact variance of the empirical binomial frequency `K / n`: `𝔼_x[(K/n - x)²] = x(1 - x)/n`. -/
theorem binomial_variance_eq {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    binomialExpect n x (fun k ↦ ((k : ℝ) / n - x) ^ 2) = x * (1 - x) / n := by
  classical
  rw [← binomialExpect_eq_sum_pi_coin n hx]
  let p : PMF Bool := Cslib.Probability.PMF.coin ⟨x, hx⟩
  let d : Bool → ℝ := fun b ↦ (if b then (1 : ℝ) else 0) - x
  have hmean : ∑ b : Bool, (p b).toReal * d b = 0 := by
    rw [Fintype.sum_bool]
    simp only [p, d, Cslib.Probability.PMF.coin_apply_toReal, ↓reduceIte, Bool.false_eq_true]
    ring
  have hvar : ∑ b : Bool, (p b).toReal * (d b) ^ 2 = x * (1 - x) := by
    rw [Fintype.sum_bool]
    simp only [p, d, Cslib.Probability.PMF.coin_apply_toReal, ↓reduceIte, Bool.false_eq_true]
    ring
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : ∀ ω : Fin n → Bool,
      ((binomialCount ω : ℝ) / n - x) ^ 2 =
        ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, d (ω i) * d (ω j) := by
    intro ω
    have hdiff : (binomialCount ω : ℝ) / n - x = (n : ℝ)⁻¹ * ∑ i : Fin n, d (ω i) := by
      rw [← sum_bool_indicator_eq_binomialCount]
      simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hnR]
    rw [hdiff, mul_pow, inv_pow, sq (∑ i : Fin n, d (ω i)), Finset.sum_mul_sum]
  simp_rw [hrew]
  have hpull :
      ∑ ω : Fin n → Bool, (Cslib.Probability.PMF.pi (fun _ : Fin n ↦ p) ω).toReal *
          (((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, d (ω i) * d (ω j)) =
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
          ∑ ω : Fin n → Bool,
            (Cslib.Probability.PMF.pi (fun _ : Fin n ↦ p) ω).toReal * (d (ω i) * d (ω j)) := by
    have h1 :
        ∑ ω : Fin n → Bool, (Cslib.Probability.PMF.pi (fun _ : Fin n ↦ p) ω).toReal *
            (((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, d (ω i) * d (ω j)) =
        ((n : ℝ) ^ 2)⁻¹ * ∑ ω : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
            (Cslib.Probability.PMF.pi (fun _ : Fin n ↦ p) ω).toReal * (d (ω i) * d (ω j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [← mul_assoc, mul_comm _ ((n : ℝ) ^ 2)⁻¹, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [h1]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hpull]
  have hpair : ∀ i j : Fin n,
      ∑ ω : Fin n → Bool,
        (Cslib.Probability.PMF.pi (fun _ : Fin n ↦ p) ω).toReal * (d (ω i) * d (ω j)) =
      if i = j then x * (1 - x) else 0 := by
    intro i j
    have hprod : ∀ ω : Fin n → Bool,
        (Cslib.Probability.PMF.pi (fun _ : Fin n ↦ p) ω).toReal * (d (ω i) * d (ω j)) =
        ∏ k : Fin n, (p (ω k)).toReal *
          (if k = i then d (ω k) else 1) * (if k = j then d (ω k) else 1) := by
      intro ω
      rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib]
      have hfi : ∏ k : Fin n, (if k = i then d (ω k) else 1) = d (ω i) := by
        rw [Finset.prod_ite_eq']
        simp
      have hfj : ∏ k : Fin n, (if k = j then d (ω k) else 1) = d (ω j) := by
        rw [Finset.prod_ite_eq']
        simp
      rw [hfi, hfj, mul_assoc]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun k b ↦
      (p b).toReal * (if k = i then d b else 1) * (if k = j then d b else 1))]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have hterm : ∀ k : Fin n,
          ∑ b : Bool, (p b).toReal * (if k = i then d b else 1) * (if k = i then d b else 1) =
          if k = i then x * (1 - x) else 1 := by
        intro k
        by_cases hki : k = i
        · subst hki
          simp only [↓reduceIte]
          calc ∑ b : Bool, (p b).toReal * d b * d b
              = ∑ b : Bool, (p b).toReal * (d b) ^ 2 :=
                Finset.sum_congr rfl fun b _ ↦ by ring
            _ = x * (1 - x) := hvar
        · simp only [hki, ↓reduceIte, mul_one, Cslib.Probability.PMF.sum_toReal]
      simp_rw [hterm]
      rw [Finset.prod_ite_eq']
      simp
    · rw [ite_eq_right hij]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [↓reduceIte, hij, mul_one]
      exact hmean
  simp_rw [hpair]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hnR]

/-- The variance of `K / n` is at most `1 / (4 n)`. -/
theorem binomial_variance_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    binomialExpect n x (fun k ↦ ((k : ℝ) / n - x) ^ 2) ≤ 1 / (4 * n) := by
  rw [binomial_variance_eq hn hx]
  have h1 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * x - 1)]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hdiv := div_le_div_of_nonneg_right h1 hnpos.le
  linarith [show (1 / 4 : ℝ) / n = 1 / (4 * n) by ring]

/-- Total weight of `{ω | t ≤ Z ω}` on a finite sample space `Ω`. -/
noncomputable def tailMass {Ω : Type*} [Fintype Ω] (w Z : Ω → ℝ) (t : ℝ) : ℝ :=
  have := Classical.decPred (fun ω : Ω ↦ t ≤ Z ω)
  ∑ ω with t ≤ Z ω, w ω

/-- Two-sided Hoeffding tail bound for `K ~ Bin(n, x)` in `PMF.pi` form. -/
theorem binomial_hoeffding_tail {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    tailMass
      (fun ω : Fin n → Bool ↦
        (Cslib.Probability.PMF.pi (fun _ : Fin n ↦ Cslib.Probability.PMF.coin ⟨x, hx⟩) ω).toReal)
      (fun ω : Fin n → Bool ↦ |(binomialCount ω : ℝ) / n - x|) t ≤
    2 * Real.exp (-2 * n * t ^ 2) := by
  classical
  let p : Fin n → PMF Bool := fun _ ↦ Cslib.Probability.PMF.coin ⟨x, hx⟩
  let score : Fin n → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hhoeff := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul p score
    (fun _ b _ ↦ by cases b <;> simp [score]) ht
  have hmean : ∀ i : Fin n, ∑ b : Bool, (p i b).toReal * score i b = x := by
    intro i
    rw [Fintype.sum_bool]
    simp [p, score, Cslib.Probability.PMF.coin_apply_toReal]
  have hsum_mean : ∑ i : Fin n, ∑ b : Bool, (p i b).toReal * score i b = (n : ℝ) * x := by
    simp_rw [hmean]
    simp
  have hcard : (Fintype.card (Fin n) : ℝ) = (n : ℝ) := by simp
  rw [hcard, hsum_mean] at hhoeff
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hevent :
      {ω : Fin n → Bool | (n : ℝ) * t ≤ |(∑ i : Fin n, score i (ω i)) - (n : ℝ) * x|} =
      {ω : Fin n → Bool | t ≤ |(binomialCount ω : ℝ) / n - x|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, score, sum_bool_indicator_eq_binomialCount]
    have hmul : (binomialCount ω : ℝ) - (n : ℝ) * x =
        (n : ℝ) * ((binomialCount ω : ℝ) / n - x) := by
      field_simp [hnpos.ne']
    rw [hmul, abs_mul, abs_of_pos hnpos]
    exact mul_le_mul_iff_right₀ hnpos
  rw [hevent] at hhoeff
  have hsum_eq :
      ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω : Fin n → Bool | t ≤ |(binomialCount ω : ℝ) / n - x|}).toReal =
      tailMass (fun ω : Fin n → Bool ↦ (Cslib.Probability.PMF.pi p ω).toReal)
        (fun ω : Fin n → Bool ↦ |(binomialCount ω : ℝ) / n - x|) t := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype, tailMass]
    rw [ENNReal.toReal_sum (fun ω _ ↦ by
      by_cases hω : ω ∈ {ω : Fin n → Bool | t ≤ |(binomialCount ω : ℝ) / n - x|}
      · rw [Set.indicator_of_mem hω]
        exact PMF.apply_ne_top _ _
      · rw [Set.indicator_of_notMem hω]
        exact ENNReal.zero_ne_top)]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : t ≤ |(binomialCount ω : ℝ) / n - x|
    · simp [Set.indicator_of_mem, hω]
    · simp [Set.indicator_of_notMem, hω]
  rwa [hsum_eq] at hhoeff

/-! ### Finite Layer-Cake Tail-Integral Identity -/

/-- Finite-sum integrability helper on `Set.Ioi 0`. -/
private theorem integrableOn_sum {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ a ∈ s, IntegrableOn (f a) (Set.Ioi 0) volume) :
    IntegrableOn (fun t : ℝ ↦ ∑ a ∈ s, f a t) (Set.Ioi 0) volume := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (integrableOn_zero : IntegrableOn (0 : ℝ → ℝ) _ _)
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hadd := h1.add h2
    refine hadd.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.add_apply, Finset.sum_insert ha]

/-- Finite-sum integral linearity helper on `Set.Ioi 0`. -/
private theorem setIntegral_sum {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ a ∈ s, IntegrableOn (f a) (Set.Ioi 0) volume) :
    ∫ t in Set.Ioi (0 : ℝ), ∑ a ∈ s, f a t = ∑ a ∈ s, ∫ t in Set.Ioi (0 : ℝ), f a t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrableOn_sum s f fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hrew : (fun t : ℝ ↦ ∑ b ∈ insert a s, f b t) = fun t ↦ f a t + ∑ b ∈ s, f b t := by
      funext t
      exact Finset.sum_insert ha
    rw [hrew, integral_add h1 h2, Finset.sum_insert ha,
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- Integrability of `t ↦ t^k * tailMass w Z t` on `(0, ∞)`. -/
private theorem integrableOn_pow_mul_tailMass {Ω : Type*} [Fintype Ω]
    (w Z : Ω → ℝ) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * tailMass w Z t) (Set.Ioi 0) volume := by
  classical
  have hrew : (fun t : ℝ ↦ t ^ k * tailMass w Z t) =
      fun t : ℝ ↦ ∑ ω : Ω,
        Set.indicator (Set.Iic (Z ω)) (fun s : ℝ ↦ s ^ k * w ω) t := by
    funext t
    rw [tailMass, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : t ≤ Z ω
    · simp [Set.indicator_of_mem, h]
    · simp [Set.indicator_of_notMem, h]
  rw [hrew]
  refine integrableOn_sum _ _ fun ω _ ↦ ?_
  have hmeas : MeasurableSet (Set.Iic (Z ω)) := measurableSet_Iic
  rw [integrableOn_indicator_iff hmeas.nullMeasurableSet, Set.inter_comm]
  exact ((continuous_pow k).mul continuous_const).integrableOn_Ioc

/-- Layer-cake identity on a finite space:
`∑ ω, w ω * (Z ω)^q = q * ∫ t in (0, ∞), t^(q-1) * tailMass w Z t`. -/
theorem finite_expect_pow_eq_tail_integral {Ω : Type*} [Fintype Ω]
    (w Z : Ω → ℝ) (hZ : ∀ ω, 0 ≤ Z ω) {q : ℕ} (hq : 1 ≤ q) :
    ∑ ω : Ω, w ω * (Z ω) ^ q =
      (q : ℝ) * ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * tailMass w Z t := by
  classical
  have hterm : ∀ ω : Ω,
      IntegrableOn (Set.indicator (Set.Iic (Z ω)) (fun t : ℝ ↦ t ^ (q - 1) * w ω))
        (Set.Ioi 0) volume ∧
      (q : ℝ) * ∫ t in Set.Ioi (0 : ℝ),
          Set.indicator (Set.Iic (Z ω)) (fun t : ℝ ↦ t ^ (q - 1) * w ω) t =
        w ω * (Z ω) ^ q := by
    intro ω
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Iic (Z ω) = Set.Ioc 0 (Z ω) := rfl
    have hint_ioc : IntegrableOn (fun t : ℝ ↦ t ^ (q - 1) * w ω) (Set.Ioc 0 (Z ω)) volume :=
      ((continuous_pow (q - 1)).mul continuous_const).integrableOn_Ioc
    have hmeas : MeasurableSet (Set.Iic (Z ω)) := measurableSet_Iic
    constructor
    · rw [integrableOn_indicator_iff hmeas.nullMeasurableSet, Set.inter_comm, hinter]
      exact hint_ioc
    · rw [setIntegral_indicator hmeas, hinter,
        ← intervalIntegral.integral_of_le (hZ ω), intervalIntegral.integral_mul_const,
        integral_pow]
      have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq
      have hcast : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by
        rw [Nat.cast_sub hq, Nat.cast_one]
        ring
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hq1, hcast, zero_pow (by omega), sub_zero]
      field_simp [hqR]
  have hrew : (fun t : ℝ ↦ t ^ (q - 1) * tailMass w Z t) =
      fun t : ℝ ↦ ∑ ω : Ω, Set.indicator (Set.Iic (Z ω)) (fun s : ℝ ↦ s ^ (q - 1) * w ω) t := by
    funext t
    rw [tailMass, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : t ≤ Z ω
    · simp [Set.indicator_of_mem, h]
    · simp [Set.indicator_of_notMem, h]
  rw [hrew, setIntegral_sum _ _ (fun ω _ ↦ (hterm ω).1), Finset.mul_sum]
  exact (Finset.sum_congr rfl fun ω _ ↦ (hterm ω).2).symm

/-! ### Appendix A: Binomial Moment Constants `b_q` and Bounds -/

/-- The numerical constant `b_q` of Appendix A: `b_2 = 1/4` and
`b_q = 2 q ∫_0^∞ t^{q-1} exp(-2 t²) dt` for `q > 2`. -/
noncomputable def binomialMomentConst (q : ℕ) : ℝ :=
  if q ≤ 2 then 1 / 4
  else 2 * (q : ℝ) * ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-2 * t ^ 2)

/-- `b_2 = 1/4`. -/
theorem binomialMomentConst_two : binomialMomentConst 2 = 1 / 4 := by
  simp [binomialMomentConst]

/-- Integrability of `t ↦ t^k * exp(-a * t²)` on `(0, ∞)` for `a > 0`. -/
private theorem integrableOn_pow_mul_exp_neg_mul_sq (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-a * t ^ 2)) (Set.Ioi 0) volume := by
  have h1 : IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-a * t ^ 2)) (Set.Ioc 0 1) volume :=
    Continuous.integrableOn_Ioc (by fun_prop)
  have htail : IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-a * t ^ 2)) (Set.Ioi 1) volume := by
    let C : ℝ := ((Nat.factorial (k + 1) : ℝ) / a ^ (k + 1))
    have hdom : IntegrableOn (fun t : ℝ ↦ C * t ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C
    refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    have htpos : 0 < t := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp := Real.pow_div_factorial_le_exp (a * t ^ 2) (by positivity) (k + 1)
    have hpos_lhs : 0 < (a * t ^ 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by positivity
    have hinv : Real.exp (-a * t ^ 2) ≤ (Nat.factorial (k + 1) : ℝ) / (a * t ^ 2) ^ (k + 1) := by
      rw [show -a * t ^ 2 = -(a * t ^ 2) by ring, Real.exp_neg]
      have h1 := inv_anti₀ hpos_lhs hexp
      rwa [inv_div] at h1
    have hmul : t ^ k * Real.exp (-a * t ^ 2) ≤
        t ^ k * ((Nat.factorial (k + 1) : ℝ) / (a * t ^ 2) ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    refine hmul.trans ?_
    have hpow_ge : t ^ (k + 2) ≤ (t ^ 2) ^ (k + 1) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ ht1.le (by omega)
    have hrewrite :
        t ^ k * ((Nat.factorial (k + 1) : ℝ) / (a * t ^ 2) ^ (k + 1)) ≤
        C * t ^ (-2 : ℝ) := by
      rw [mul_pow, show t ^ (-2 : ℝ) = (t ^ 2)⁻¹ by
        rw [Real.rpow_neg htpos.le, Real.rpow_two]]
      dsimp only [C]
      have hdenom : a ^ (k + 1) * t ^ (k + 2) ≤ a ^ (k + 1) * (t ^ 2) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      have hdiv : (Nat.factorial (k + 1) : ℝ) / (a ^ (k + 1) * (t ^ 2) ^ (k + 1)) ≤
          (Nat.factorial (k + 1) : ℝ) / (a ^ (k + 1) * t ^ (k + 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom
      have hstep := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ t ^ k)
      refine hstep.trans_eq ?_
      have hpow_split : t ^ (k + 2) = t ^ k * t ^ 2 := by rw [pow_add]
      rw [hpow_split]
      field_simp [ha.ne', htpos.ne']
    exact hrewrite
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht
      by_cases h : t ≤ 1
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · linarith
  rw [hunion]
  exact h1.union htail

/-- Change of variables `t ↦ n^(-1/2) * u` scaling `∫_0^∞ t^(q-1) exp(-2 n t²) dt`. -/
private theorem integral_pow_mul_exp_neg_two_mul_sq {q : ℕ} (hq : 1 ≤ q) {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-2 * (n : ℝ) * t ^ 2) =
      (n : ℝ) ^ (-(q : ℝ) / 2) *
        ∫ u in Set.Ioi (0 : ℝ), u ^ (q - 1) * Real.exp (-2 * u ^ 2) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let c : ℝ := Real.sqrt n
  have hcpos : 0 < c := Real.sqrt_pos.mpr hnpos
  have hc2 : c ^ 2 = (n : ℝ) := Real.sq_sqrt hnpos.le
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ u ^ (q - 1) * Real.exp (-2 * u ^ 2)) (0 : ℝ) hcpos
  rw [mul_zero] at hcomp
  have hlhs :
      (∫ t in Set.Ioi (0 : ℝ), (c * t) ^ (q - 1) * Real.exp (-2 * (c * t) ^ 2)) =
      c ^ (q - 1) * ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-2 * (n : ℝ) * t ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [mul_pow, mul_pow, hc2]
    rw [show -2 * ((n : ℝ) * t ^ 2) = -2 * (n : ℝ) * t ^ 2 by ring]
    ring
  rw [hlhs, smul_eq_mul] at hcomp
  have hsolve :
      ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-2 * (n : ℝ) * t ^ 2) =
        (c ^ q)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), u ^ (q - 1) * Real.exp (-2 * u ^ 2) := by
    have hcq : c ^ (q - 1) * c = c ^ q := by
      rw [← pow_succ, Nat.sub_add_cancel hq]
    have hmul :
        c ^ q * ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-2 * (n : ℝ) * t ^ 2) =
          ∫ u in Set.Ioi (0 : ℝ), u ^ (q - 1) * Real.exp (-2 * u ^ 2) := by
      calc c ^ q * ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-2 * (n : ℝ) * t ^ 2)
          = c * (c ^ (q - 1) *
              ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-2 * (n : ℝ) * t ^ 2)) := by
            rw [← hcq]; ring
        _ = c * (c⁻¹ * ∫ u in Set.Ioi (0 : ℝ), u ^ (q - 1) * Real.exp (-2 * u ^ 2)) := by
            rw [hcomp]
        _ = ∫ u in Set.Ioi (0 : ℝ), u ^ (q - 1) * Real.exp (-2 * u ^ 2) := by
            rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]
    calc ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-2 * (n : ℝ) * t ^ 2)
        = (c ^ q)⁻¹ * (c ^ q *
            ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-2 * (n : ℝ) * t ^ 2)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero q hcpos.ne'), one_mul]
      _ = (c ^ q)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), u ^ (q - 1) * Real.exp (-2 * u ^ 2) := by
          rw [hmul]
  rw [hsolve]
  congr 1
  dsimp only [c]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le, ← Real.rpow_neg hnpos.le]
  congr 1
  ring

/-- Lemma A.1 (`lem:binomial-moments`): for every integer `q ≥ 2`, `n ≥ 1`, and `x ∈ [0, 1]`,
`𝔼_x |K/n - x|^q ≤ b_q n^{-q/2}`. -/
theorem binomial_moments_bound {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    binomialExpect n x (fun k ↦ |(k : ℝ) / n - x| ^ q) ≤
      binomialMomentConst q * (n : ℝ) ^ (-(q : ℝ) / 2) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · rw [binomialMomentConst_two]
    have hexp : (-(2 : ℝ) / 2 : ℝ) = -1 := by norm_num
    rw [Nat.cast_ofNat, hexp, Real.rpow_neg_one]
    have habs : (fun k : ℕ ↦ |(k : ℝ) / n - x| ^ 2) = fun k : ℕ ↦ ((k : ℝ) / n - x) ^ 2 := by
      funext k
      exact sq_abs _
    rw [habs]
    refine (binomial_variance_le hn hx).trans_eq ?_
    ring
  · have hq1 : 1 ≤ q := by omega
    let w : (Fin n → Bool) → ℝ := fun ω ↦
      (Cslib.Probability.PMF.pi (fun _ : Fin n ↦ Cslib.Probability.PMF.coin ⟨x, hx⟩) ω).toReal
    let Z : (Fin n → Bool) → ℝ := fun ω ↦ |(binomialCount ω : ℝ) / n - x|
    rw [← binomialExpect_eq_sum_pi_coin n hx]
    change ∑ ω : Fin n → Bool, w ω * (Z ω) ^ q ≤ _
    rw [finite_expect_pow_eq_tail_integral w Z (fun _ ↦ abs_nonneg _) hq1]
    have hint_lhs : IntegrableOn (fun t : ℝ ↦ t ^ (q - 1) * tailMass w Z t)
        (Set.Ioi 0) volume := integrableOn_pow_mul_tailMass w Z (q - 1)
    have hint_rhs : IntegrableOn
        (fun t : ℝ ↦ t ^ (q - 1) * (2 * Real.exp (-2 * (n : ℝ) * t ^ 2)))
        (Set.Ioi 0) volume := by
      have h : IntegrableOn (fun t : ℝ ↦ 2 * (t ^ (q - 1) * Real.exp (-(2 * (n : ℝ)) * t ^ 2)))
          (Set.Ioi 0) volume :=
        (integrableOn_pow_mul_exp_neg_mul_sq (q - 1) (a := 2 * (n : ℝ)) (by positivity)).const_mul 2
      refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [show -(2 * (n : ℝ)) * t ^ 2 = -2 * (n : ℝ) * t ^ 2 by ring]
      ring
    have hle_int :
        ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * tailMass w Z t ≤
        ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * (2 * Real.exp (-2 * (n : ℝ) * t ^ 2)) := by
      refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun t ht ↦ ?_
      exact mul_le_mul_of_nonneg_left (binomial_hoeffding_tail hn hx ht.le)
        (pow_nonneg ht.le _)
    have hcalc :
        (q : ℝ) * ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * (2 * Real.exp (-2 * (n : ℝ) * t ^ 2)) =
        binomialMomentConst q * (n : ℝ) ^ (-(q : ℝ) / 2) := by
      have hnotle : ¬ q ≤ 2 := by omega
      rw [binomialMomentConst, ite_eq_right hnotle]
      have hpull :
          ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * (2 * Real.exp (-2 * (n : ℝ) * t ^ 2)) =
          2 * ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-2 * (n : ℝ) * t ^ 2) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
      rw [hpull, integral_pow_mul_exp_neg_two_mul_sq hq1 hn]
      ring
    calc (q : ℝ) * ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * tailMass w Z t
        ≤ (q : ℝ) * ∫ t in Set.Ioi (0 : ℝ),
            t ^ (q - 1) * (2 * Real.exp (-2 * (n : ℝ) * t ^ 2)) :=
          mul_le_mul_of_nonneg_left hle_int (Nat.cast_nonneg q)
      _ = binomialMomentConst q * (n : ℝ) ^ (-(q : ℝ) / 2) := hcalc

/-- Supremum form of Lemma A.1 (`lem:binomial-moments`). -/
theorem sSup_binomial_moments_bound {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    sSup ((fun x : ℝ ↦ binomialExpect n x (fun k ↦ |(k : ℝ) / n - x| ^ q)) ''
        Set.Icc (0 : ℝ) 1) ≤
      binomialMomentConst q * (n : ℝ) ^ (-(q : ℝ) / 2) := by
  refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact binomial_moments_bound hq hn hx

/-- Gamma inequality `Γ(q/2 + 1) ≤ (q/2)^(q/2)` for every integer `q ≥ 2`. -/
private theorem gamma_half_add_one_le : ∀ q : ℕ, 2 ≤ q →
    Real.Gamma ((q : ℝ) / 2 + 1) ≤ ((q : ℝ) / 2) ^ ((q : ℝ) / 2) := by
  intro q hq
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases h2 : q = 2
    · subst h2
      have hg2 : Real.Gamma ((2 : ℕ) / 2 + 1) = 1 := by
        rw [show ((2 : ℕ) : ℝ) / 2 + 1 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
          Real.Gamma_one, mul_one]
      rw [hg2]
      norm_num
    by_cases h3 : q = 3
    · subst h3
      have hgam52 : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
        rw [Real.Gamma_add_one (by norm_num : (3 : ℝ) / 2 ≠ 0),
          show (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 by norm_num,
          Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0),
          Real.Gamma_one_half_eq]
        ring
      have hrhs : ((3 : ℝ) / 2) ^ ((3 : ℝ) / 2) = (3 / 2 : ℝ) * Real.sqrt (3 / 2) := by
        rw [show (3 : ℝ) / 2 = (1 : ℝ) + 1 / 2 by norm_num,
          Real.rpow_add (by norm_num : (0 : ℝ) < (1 + 1 / 2)),
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      simp only [Nat.cast_ofNat]
      rw [hgam52, hrhs]
      have hpi : Real.sqrt Real.pi < Real.sqrt 6 :=
        Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_le_four])
      have hsq6 : (3 / 4 : ℝ) * Real.sqrt 6 = (3 / 2 : ℝ) * Real.sqrt (3 / 2) := by
        have h6 : (6 : ℝ) = 4 * (3 / 2) := by norm_num
        have hsq4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h6, Real.sqrt_mul (by norm_num), hsq4]
        ring
      linarith
    · have hprev := ih (q - 2) (by omega) (by omega)
      have hcast : ((q - 2 : ℕ) : ℝ) / 2 + 1 = (q : ℝ) / 2 := by
        have : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_ofNat]
        rw [this]
        ring
      have hqpos : (0 : ℝ) < (q : ℝ) / 2 := by positivity
      have hprev_pos : (0 : ℝ) < ((q - 2 : ℕ) : ℝ) / 2 := by
        have : (2 : ℕ) ≤ q - 2 := by omega
        positivity
      rw [Real.Gamma_add_one hqpos.ne']
      have hstep : ((q - 2 : ℕ) : ℝ) / 2 ≤ (q : ℝ) / 2 := by linarith
      calc (q : ℝ) / 2 * Real.Gamma ((q : ℝ) / 2)
          = (q : ℝ) / 2 * Real.Gamma (((q - 2 : ℕ) : ℝ) / 2 + 1) := by rw [hcast]
        _ ≤ (q : ℝ) / 2 * (((q - 2 : ℕ) : ℝ) / 2) ^ (((q - 2 : ℕ) : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hprev hqpos.le
        _ ≤ (q : ℝ) / 2 * ((q : ℝ) / 2) ^ (((q - 2 : ℕ) : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hprev_pos.le hstep hprev_pos.le) hqpos.le
        _ = ((q : ℝ) / 2) ^ (1 + ((q - 2 : ℕ) : ℝ) / 2) := by
            rw [Real.rpow_add hqpos, Real.rpow_one]
        _ = ((q : ℝ) / 2) ^ ((q : ℝ) / 2) := by
            congr 1
            linarith

/-- Gamma representation of `b_q` for `q > 2`: `b_q = 2^{1 - q/2} Γ(q/2 + 1)`. -/
private theorem binomialMomentConst_eq_gamma {q : ℕ} (hq : 2 < q) :
    binomialMomentConst q = 2 ^ (1 - (q : ℝ) / 2) * Real.Gamma ((q : ℝ) / 2 + 1) := by
  have hnotle : ¬ q ≤ 2 := by omega
  rw [binomialMomentConst, ite_eq_right hnotle]
  have hqpos : (0 : ℝ) < (q : ℝ) / 2 := by positivity
  have hgam : Real.Gamma ((q : ℝ) / 2) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ ((q : ℝ) / 2 - 1) :=
    Real.Gamma_eq_integral hqpos
  let f : ℝ → ℝ := fun t ↦ 2 * t ^ 2
  have hf_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (4 * t) (Set.Ioi 0) t := by
    intro t _
    have hd : HasDerivAt f (4 * t) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert h1.const_mul 2 using 1
      ring
    exact hd.hasDerivWithinAt
  have hf_inj : Set.InjOn f (Set.Ioi 0) := by
    intro a ha b hb hab
    have hsq : a ^ 2 = b ^ 2 := by linarith [show 2 * a ^ 2 = 2 * b ^ 2 from hab]
    have ha0 : 0 ≤ a := le_of_lt ha
    have hb0 : 0 ≤ b := le_of_lt hb
    nlinarith
  have hf_img : f '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, f]
    constructor
    · rintro ⟨t, ht, rfl⟩
      positivity
    · intro hu
      refine ⟨Real.sqrt (u / 2), Real.sqrt_pos.mpr (by positivity), ?_⟩
      rw [Real.sq_sqrt (by positivity)]
      ring
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hf_deriv hf_inj (fun u : ℝ ↦ Real.exp (-u) * u ^ ((q : ℝ) / 2 - 1))
  rw [hf_img, ← hgam] at hcov
  have hsimp :
      (∫ t in Set.Ioi (0 : ℝ), |4 * t| • (Real.exp (-f t) * (f t) ^ ((q : ℝ) / 2 - 1))) =
      2 ^ ((q : ℝ) / 2 + 1) * ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-2 * t ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have htpos : 0 < t := ht
    rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 4 * t)]
    have hft : (2 * t ^ 2) ^ ((q : ℝ) / 2 - 1) =
        2 ^ ((q : ℝ) / 2 - 1) * t ^ ((q : ℝ) - 2) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast t 2,
        ← Real.rpow_mul htpos.le]
      congr 2
      ring
    have htpow : t * t ^ ((q : ℝ) - 2) = t ^ (q - 1) := by
      rw [← Real.rpow_natCast t (q - 1), ← Real.rpow_one_add' htpos.le (by
        have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 3 ≤ q)
        linarith)]
      congr 1
      have hsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      linarith
    have h2pow : (4 : ℝ) * 2 ^ ((q : ℝ) / 2 - 1) = 2 ^ ((q : ℝ) / 2 + 1) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    dsimp only [f]
    rw [hft, show -(2 * t ^ 2) = -2 * t ^ 2 by ring]
    calc 4 * t * (Real.exp (-2 * t ^ 2) * (2 ^ ((q : ℝ) / 2 - 1) * t ^ ((q : ℝ) - 2)))
        = (4 * 2 ^ ((q : ℝ) / 2 - 1)) * ((t * t ^ ((q : ℝ) - 2)) * Real.exp (-2 * t ^ 2)) := by
          ring
      _ = 2 ^ ((q : ℝ) / 2 + 1) * (t ^ (q - 1) * Real.exp (-2 * t ^ 2)) := by
          rw [h2pow, htpow]
  rw [hsimp] at hcov
  rw [Real.Gamma_add_one hqpos.ne', hcov]
  have hpow : (2 : ℝ) ^ (1 - (q : ℝ) / 2) * ((q : ℝ) / 2) * 2 ^ ((q : ℝ) / 2 + 1) =
      2 * (q : ℝ) := by
    have hmul : (2 : ℝ) ^ (1 - (q : ℝ) / 2) * 2 ^ ((q : ℝ) / 2 + 1) = 4 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (1 - (q : ℝ) / 2) + ((q : ℝ) / 2 + 1) = 2 by ring]
      norm_num
    calc (2 : ℝ) ^ (1 - (q : ℝ) / 2) * ((q : ℝ) / 2) * 2 ^ ((q : ℝ) / 2 + 1)
        = ((2 : ℝ) ^ (1 - (q : ℝ) / 2) * 2 ^ ((q : ℝ) / 2 + 1)) * ((q : ℝ) / 2) := by ring
      _ = 4 * ((q : ℝ) / 2) := by rw [hmul]
      _ = 2 * (q : ℝ) := by ring
  calc 2 * (q : ℝ) * ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-2 * t ^ 2)
      = ((2 : ℝ) ^ (1 - (q : ℝ) / 2) * ((q : ℝ) / 2) * 2 ^ ((q : ℝ) / 2 + 1)) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-2 * t ^ 2) := by rw [hpow]
    _ = 2 ^ (1 - (q : ℝ) / 2) * ((q : ℝ) / 2 *
          (2 ^ ((q : ℝ) / 2 + 1) *
            ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-2 * t ^ 2))) := by ring

/-- Lemma A.2 (`lem: binomial-coefficient-bound`), part 1:
for every integer `q ≥ 2`, `b_q ≤ (q / 2)^{q / 2}`. -/
theorem binomial_moment_const_le {q : ℕ} (hq : 2 ≤ q) :
    binomialMomentConst q ≤ ((q : ℝ) / 2) ^ ((q : ℝ) / 2) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · rw [binomialMomentConst_two]
    norm_num
  · rw [binomialMomentConst_eq_gamma hq2]
    have hpow : (2 : ℝ) ^ (1 - (q : ℝ) / 2) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hgam_nn : 0 ≤ Real.Gamma ((q : ℝ) / 2 + 1) :=
      Real.Gamma_nonneg_of_nonneg (by positivity)
    calc (2 : ℝ) ^ (1 - (q : ℝ) / 2) * Real.Gamma ((q : ℝ) / 2 + 1)
        ≤ 1 * Real.Gamma ((q : ℝ) / 2 + 1) := mul_le_mul_of_nonneg_right hpow hgam_nn
      _ = Real.Gamma ((q : ℝ) / 2 + 1) := one_mul _
      _ ≤ ((q : ℝ) / 2) ^ ((q : ℝ) / 2) := gamma_half_add_one_le q hq

/-- Lemma A.2 (`lem: binomial-coefficient-bound`), part 2:
for every integer `q ≥ 2` and `n ≥ 1`, `𝔼_x |K/n - x|^q ≤ (q / (2n))^{q/2}`. -/
theorem binomial_moments_explicit_bound {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    binomialExpect n x (fun k ↦ |(k : ℝ) / n - x| ^ q) ≤
      ((q : ℝ) / (2 * n)) ^ ((q : ℝ) / 2) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine (binomial_moments_bound hq hn hx).trans ?_
  calc binomialMomentConst q * (n : ℝ) ^ (-(q : ℝ) / 2)
      ≤ ((q : ℝ) / 2) ^ ((q : ℝ) / 2) * (n : ℝ) ^ (-(q : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (binomial_moment_const_le hq) (by positivity)
    _ = ((q : ℝ) / (2 * n)) ^ ((q : ℝ) / 2) := by
        rw [show -(q : ℝ) / 2 = -((q : ℝ) / 2) by ring, Real.rpow_neg hnpos.le,
          ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hnpos.le, div_div]

/-- Nonnegativity of `b_q` for all `q : ℕ`. -/
theorem binomialMomentConst_nonneg (q : ℕ) : 0 ≤ binomialMomentConst q := by
  unfold binomialMomentConst
  split_ifs
  · norm_num
  · refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_)
    exact mul_nonneg (pow_nonneg ht.le _) (Real.exp_nonneg _)

/-! ### Shifted Squared-Tail Bound for Posterior Localization (Eq. `eq:inlier-comparator-risk`) -/

/-- For `K ~ Bin(n, x)` (`n ≥ 1`, `x ∈ [0, 1]`) and `γ > 0`,
`𝔼_x[(|K/n - x| - γ/2)_+²] ≤ n⁻¹ exp(-n γ² / 2)`. -/
theorem binomial_shifted_tail_sq_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ : 0 < γ) :
    binomialExpect n x (fun k ↦ (max (|(k : ℝ) / n - x| - γ / 2) 0) ^ 2) ≤
      (1 / (n : ℝ)) * Real.exp (-(n : ℝ) * γ ^ 2 / 2) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let w : (Fin n → Bool) → ℝ := fun ω ↦
    (Cslib.Probability.PMF.pi (fun _ : Fin n ↦ Cslib.Probability.PMF.coin ⟨x, hx⟩) ω).toReal
  let Z : (Fin n → Bool) → ℝ := fun ω ↦ max (|(binomialCount ω : ℝ) / n - x| - γ / 2) 0
  rw [← binomialExpect_eq_sum_pi_coin n hx]
  change ∑ ω : Fin n → Bool, w ω * (Z ω) ^ 2 ≤ _
  rw [finite_expect_pow_eq_tail_integral w Z (fun _ ↦ le_max_right _ _) (by norm_num : 1 ≤ 2)]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have htail : ∀ t : ℝ, 0 < t →
      tailMass w Z t ≤ 2 * Real.exp (-2 * (n : ℝ) * (γ / 2 + t) ^ 2) := by
    intro t ht
    have heq_mass :
        tailMass w Z t =
        tailMass w (fun ω : Fin n → Bool ↦ |(binomialCount ω : ℝ) / n - x|) (γ / 2 + t) := by
      classical
      rw [tailMass, tailMass]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z, le_max_iff]
      constructor
      · rintro (h | h) <;> linarith
      · intro h
        exact Or.inl (by linarith)
    rw [heq_mass]
    exact binomial_hoeffding_tail hn hx (by positivity)
  have hint_lhs : IntegrableOn (fun t : ℝ ↦ t * tailMass w Z t) (Set.Ioi 0) volume := by
    simpa only [pow_one] using integrableOn_pow_mul_tailMass w Z 1
  have hint_rhs : IntegrableOn
      (fun t : ℝ ↦ (2 * Real.exp (-(n : ℝ) * γ ^ 2 / 2)) *
        (t * Real.exp (-2 * (n : ℝ) * t ^ 2)))
      (Set.Ioi 0) volume := by
    have h : IntegrableOn
        (fun t : ℝ ↦ (2 * Real.exp (-(n : ℝ) * γ ^ 2 / 2)) *
          (t ^ 1 * Real.exp (-(2 * (n : ℝ)) * t ^ 2)))
        (Set.Ioi 0) volume :=
      (integrableOn_pow_mul_exp_neg_mul_sq 1 (a := 2 * (n : ℝ)) (by positivity)).const_mul
        (2 * Real.exp (-(n : ℝ) * γ ^ 2 / 2))
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [pow_one, show -(2 * (n : ℝ)) * t ^ 2 = -2 * (n : ℝ) * t ^ 2 by ring]
  have hle_int :
      ∫ t in Set.Ioi (0 : ℝ), t * tailMass w Z t ≤
      ∫ t in Set.Ioi (0 : ℝ), (2 * Real.exp (-(n : ℝ) * γ ^ 2 / 2)) *
        (t * Real.exp (-2 * (n : ℝ) * t ^ 2)) := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun t ht ↦ ?_
    have hexp_le : Real.exp (-2 * (n : ℝ) * (γ / 2 + t) ^ 2) ≤
        Real.exp (-(n : ℝ) * γ ^ 2 / 2) * Real.exp (-2 * (n : ℝ) * t ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hnt : 0 ≤ 2 * (n : ℝ) * γ * t :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hnpos.le) hγ.le) ht.le
      linarith [show -2 * (n : ℝ) * (γ / 2 + t) ^ 2 =
        (-(n : ℝ) * γ ^ 2 / 2 + -2 * (n : ℝ) * t ^ 2) - 2 * (n : ℝ) * γ * t by ring]
    calc t * tailMass w Z t
        ≤ t * (2 * Real.exp (-2 * (n : ℝ) * (γ / 2 + t) ^ 2)) :=
          mul_le_mul_of_nonneg_left (htail t ht) ht.le
      _ ≤ t * (2 * (Real.exp (-(n : ℝ) * γ ^ 2 / 2) * Real.exp (-2 * (n : ℝ) * t ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) ht.le
      _ = (2 * Real.exp (-(n : ℝ) * γ ^ 2 / 2)) * (t * Real.exp (-2 * (n : ℝ) * t ^ 2)) := by ring
  have hgauss : ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-2 * (n : ℝ) * t ^ 2) = 1 / (4 * n) := by
    let F : ℝ → ℝ := fun t ↦ -(1 / (4 * (n : ℝ))) * Real.exp (-2 * (n : ℝ) * t ^ 2)
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt F (t * Real.exp (-2 * (n : ℝ) * t ^ 2)) t := by
      intro t _
      have hd1 : HasDerivAt (fun s : ℝ ↦ -2 * (n : ℝ) * s ^ 2) (-4 * (n : ℝ) * t) t := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        convert hsq.const_mul (-2 * (n : ℝ)) using 1
        ring
      have hd2 := (Real.hasDerivAt_exp _).comp t hd1
      have hd3 := hd2.const_mul (-(1 / (4 * (n : ℝ))))
      refine hd3.congr_deriv ?_
      field_simp [hnpos.ne']
    have htend_inf : Filter.Tendsto F Filter.atTop (nhds 0) := by
      have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-2 * (n : ℝ) * t ^ 2))
          Filter.atTop (nhds 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have hsq : Filter.Tendsto (fun t : ℝ ↦ t ^ 2) Filter.atTop Filter.atTop :=
          Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        have hmul := Filter.Tendsto.const_mul_atTop_of_neg (show -2 * (n : ℝ) < 0 by linarith) hsq
        simpa [mul_assoc] using hmul
      simpa [F] using hexp.const_mul (-(1 / (4 * (n : ℝ))))
    have hint1 : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-2 * (n : ℝ) * t ^ 2))
        (Set.Ioi 0) volume := by
      have h : IntegrableOn (fun t : ℝ ↦ t ^ 1 * Real.exp (-(2 * (n : ℝ)) * t ^ 2))
          (Set.Ioi 0) volume :=
        integrableOn_pow_mul_exp_neg_mul_sq 1 (a := 2 * (n : ℝ)) (by positivity)
      refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [pow_one, show -(2 * (n : ℝ)) * t ^ 2 = -2 * (n : ℝ) * t ^ 2 by ring]
    have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint1 htend_inf
    simpa [F] using heval
  rw [integral_const_mul, hgauss] at hle_int
  calc 2 * ∫ t in Set.Ioi (0 : ℝ), t * tailMass w Z t
      ≤ 2 * (2 * Real.exp (-(n : ℝ) * γ ^ 2 / 2) * (1 / (4 * n))) :=
        mul_le_mul_of_nonneg_left hle_int (by norm_num)
    _ = (1 / (n : ℝ)) * Real.exp (-(n : ℝ) * γ ^ 2 / 2) := by ring

end Papers.arxiv_2608_06345
