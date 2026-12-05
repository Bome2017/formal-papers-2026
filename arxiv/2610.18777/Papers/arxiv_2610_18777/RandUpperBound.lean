module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mehra, Sagnik Mukhopadhyay, Vihan
   Shah, "Bipartite Matching with Few Rounds of Demand Queries", arXiv:2610.18777,
   https://arxiv.org/abs/2610.18777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18777.RandUpperBoundHigh
public import Papers.arxiv_2610_18777.RandUpperBoundLow

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomised Upper Bounds: Main Guarantees, Constant Approximation, Vertex Cover, and Long Rounds

Formalizes Sections 4.3–4.5 (`k-round-ub.tex`) of "Bipartite Matching with Few Rounds of Demand
Queries" (`arXiv:2610.18777`):

- `indep_nbr_greedy_expected_size` & `indep_nbr_greedy_prob_high` (`ub:thm:main`): expected-size
  guarantee for all `q ≥ 1`, constant-error (`2/3`) guarantee for `q ≥ n`, and approximation factor
  bound `O(max {1, n^{1/(k+1)} / (k s)^{k/(k+1)}})`.
- `indep_nbr_greedy_explicit_one_sample` (`ub:eq:explicit-one-sample`): explicit bound
  `E[|M|] ≥ μ / (2 + (μ + 1)^{1/k} / k)` for `q = n`.
- `indep_nbr_greedy_constant_approx` (`ub:thm:constant-approximation`): `(2 + ε)`-approximate
  matching with failure probability `≤ exp(-Ω_ε(k²)) = n^{-ω(1)}` in `⌈2 log n / log log n⌉` rounds
  using `n` demand queries per round.
- `rand_vertex_cover_approx` (`ub:cor:vertex-cover`): `(2 + ε)`-approximate minimum vertex cover
  with high probability in `⌈2 log n / log log n⌉ + 1` rounds using `≤ n` demand queries per round.
- `single_edge_obstruction` (`prop:single-edge-obstruction`): single-edge distribution upper bound
  for any randomised demand-query algorithm.
- `long_rounds_small_budget` (`ub:thm:long-rounds`): tight expected-size tradeoff
  `Θ(max {1, n / (k q)})` for `1 ≤ q ≤ n` and `k ≥ 2 log(n + 1)`.
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Probability.PMF

/-! ### Elementary real-analytic helpers -/

section AnalyticHelpers

/-- Lower bound `1 - e⁻¹ ≥ 1 / 2`. -/
theorem one_sub_inv_exp_ge_half : (1 / 2 : ℝ) ≤ 1 - (Real.exp 1)⁻¹ := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hinv : (Real.exp 1)⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) he2
  linarith

/-- For `x ≥ 1` and `k ≥ 1`, `x ^ (1 / k) ≤ x`. -/
theorem rpow_inv_nat_le_self {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    x ^ ((1 : ℝ) / k) ≤ x := by
  calc
    x ^ ((1 : ℝ) / k) ≤ x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx
        (div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity))
    _ = x := Real.rpow_one x

private lemma rpow_inv_nat_ge_one {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    1 ≤ x ^ ((1 : ℝ) / k) :=
  Real.one_le_rpow hx (by positivity)

private lemma rpow_frac_ge_self {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (k : ℕ) :
    c ≤ c ^ ((k : ℝ) / (k + 1 : ℝ)) := by
  calc
    c = c ^ (1 : ℝ) := (Real.rpow_one c).symm
    _ ≤ c ^ ((k : ℝ) / (k + 1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hc0 hc1
        (div_le_one_of_le₀ (by linarith) (by positivity))

private lemma rpow_one_plus_inv_mul_frac {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    (x * x ^ ((1 : ℝ) / k)) ^ ((k : ℝ) / (k + 1 : ℝ)) = x := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  by_cases hx0 : x = 0
  · subst hx0
    have h2 : (k : ℝ) / (k + 1 : ℝ) ≠ 0 := by positivity
    simp [Real.zero_rpow h2]
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hmul : x * x ^ ((1 : ℝ) / k) = x ^ (1 + (1 : ℝ) / k) := by
      rw [Real.rpow_add hxpos, Real.rpow_one]
    rw [hmul, ← Real.rpow_mul hx]
    have hexp : (1 + (1 : ℝ) / k) * ((k : ℝ) / (k + 1 : ℝ)) = 1 := by
      field_simp
    rw [hexp, Real.rpow_one]

/-- Markov upper-tail inequality on a finite `PMF`: for `X ≥ 0` and `t > 0`,
`Pr[X ≥ t] ≤ E[X] / t`. -/
private lemma pmfProb_ge_le_expect_div {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ)
    (hX : ∀ ω, 0 ≤ X ω) {t : ℝ} (ht : 0 < t) :
    pmfProb p {ω | t ≤ X ω} ≤ pmfExpect p X / t := by
  classical
  rw [le_div_iff₀ ht, pmfProb_eq_expect, pmfExpect_eq_sum, pmfExpect_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases h : ω ∈ ({ω | t ≤ X ω} : Set Ω)
  · simp only [h, ↓reduceIte, mul_one]
    have hle : t ≤ X ω := h
    exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
  · simp only [h, ↓reduceIte, mul_zero, zero_mul]
    exact mul_nonneg ENNReal.toReal_nonneg (hX ω)

/-- Strict Markov bound: for `X ≥ 0` and `m = E[X] > 0`, `Pr[X ≤ 2 m] ≥ 1 / 2`. -/
theorem pmfProb_le_two_expect {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ)
    (hX : ∀ ω, 0 ≤ X ω) (hm : 0 < pmfExpect p X) :
    (1 / 2 : ℝ) ≤ pmfProb p {ω | X ω ≤ 2 * pmfExpect p X} := by
  classical
  set m := pmfExpect p X
  have hlt : pmfProb p {ω | 2 * m < X ω} ≤ 1 / 2 := by
    have hsub : pmfProb p {ω | 2 * m < X ω} ≤ pmfProb p {ω | 2 * m ≤ X ω} := by
      rw [pmfProb_eq_sum, pmfProb_eq_sum]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      by_cases h : ω ∈ ({ω | 2 * m < X ω} : Set Ω)
      · have hle : ω ∈ ({ω | 2 * m ≤ X ω} : Set Ω) := le_of_lt (Set.mem_ofPred_eq.mp h)
        simp [h, hle]
      · simp only [h, ↓reduceIte]
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have hmarkov := pmfProb_ge_le_expect_div p X hX (show 0 < 2 * m by linarith)
    have hdiv : m / (2 * m) = 1 / 2 := by field_simp
    exact hsub.trans (by simpa [m, hdiv] using hmarkov)
  have hcomp := pmfProb_compl p {ω | 2 * m < X ω}
  have hset : ({ω | 2 * m < X ω} : Set Ω)ᶜ = {ω | X ω ≤ 2 * m} := by
    ext ω; simp [not_lt]
  rw [hset] at hcomp
  linarith

/-- Lower-tail bound from `E[exp(-X + (1 - e⁻¹) A)] ≤ 1`: if an event `E` implies
`-X + (1 - e⁻¹) A ≥ c`, then `Pr[E] ≤ exp(-c)`. -/
theorem pmfProb_le_exp_neg_of_mgf {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X A : Ω → ℝ)
    (hmgf : pmfExpect p (fun ω ↦ Real.exp (-X ω + (1 - Real.exp (-1)) * A ω)) ≤ 1)
    (E : Set Ω) {c : ℝ}
    (hE : ∀ ω ∈ E, c ≤ -X ω + (1 - Real.exp (-1)) * A ω) :
    pmfProb p E ≤ Real.exp (-c) := by
  classical
  have hpos : 0 < Real.exp c := Real.exp_pos c
  have hle : pmfProb p E * Real.exp c ≤
      pmfExpect p (fun ω ↦ Real.exp (-X ω + (1 - Real.exp (-1)) * A ω)) := by
    rw [pmfProb_eq_expect, pmfExpect_eq_sum, pmfExpect_eq_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    by_cases h : ω ∈ E
    · simp only [h, ↓reduceIte, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hE ω h)) ENNReal.toReal_nonneg
    · simp only [h, ↓reduceIte, mul_zero, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have h1 : pmfProb p E * Real.exp c ≤ 1 := hle.trans hmgf
  rw [Real.exp_neg, ← one_div]
  exact (le_div_iff₀ hpos).mpr h1

end AnalyticHelpers

/-! ### Theorem `ub:thm:main`: Expected-size and constant-error guarantees -/

section MainTheorem

/-- Abstract expected-size deduction from the pathwise progress inequality (`ub:lem:progress`) and
`E[X] = E[A]` (`ub:eq:equal-expectations`): yields `E[X] ≥ (1/48) min {μ, μ z, (μ z)^{k/(k+1)}}`. -/
private theorem expected_size_of_progress {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X A : Ω → ℝ)
    {k : ℕ} (hk : 1 ≤ k) {μ z : ℝ} (hμ : 0 ≤ μ) (hz : 0 < z)
    (hXnn : ∀ ω, 0 ≤ X ω) (hAnn : ∀ ω, 0 ≤ A ω)
    (heq : pmfExpect p X = pmfExpect p A)
    (hprog : ∀ ω,
      (1 / 4 : ℝ) * max (μ - 2 * X ω) 0 * min 1 (z / (X ω + 1) ^ ((1 : ℝ) / k)) ≤ A ω) :
    (1 / 48 : ℝ) * min μ (min (μ * z) ((μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)))) ≤ pmfExpect p X := by
  classical
  set m := pmfExpect p X
  have hm_nn : 0 ≤ m := pmfExpect_nonneg p hXnn
  by_cases hμ0 : μ = 0
  · subst hμ0
    have hmin : min (0 : ℝ) (min (0 * z) ((0 * z) ^ ((k : ℝ) / (k + 1 : ℝ)))) ≤ 0 := min_le_left _ _
    linarith
  have hμpos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ0)
  by_cases hbig : μ / 8 ≤ m
  · have hmin : min μ (min (μ * z) ((μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)))) ≤ μ := min_le_left _ _
    linarith
  push Not at hbig
  -- Show `0 < m`: otherwise `X = 0` on the support of `p`, forcing `E[A] > 0 = E[X]`.
  have hm_pos : 0 < m := by
    by_contra hle
    push Not at hle
    have hm0 : m = 0 := le_antisymm hle hm_nn
    have hXzero : ∀ ω, (p ω).toReal ≠ 0 → X ω = 0 := by
      intro ω hω
      by_contra hXne
      have hXpos : 0 < X ω := lt_of_le_of_ne (hXnn ω) (Ne.symm hXne)
      have hpos_term : 0 < (p ω).toReal * X ω :=
        mul_pos (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hω)) hXpos
      have hsum_pos : 0 < m := by
        dsimp only [m]
        rw [pmfExpect_eq_sum]
        refine lt_of_lt_of_le hpos_term
          (Finset.single_le_sum (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hXnn x))
            (Finset.mem_univ ω))
      linarith
    have hA_lb : (1 / 4 : ℝ) * μ * min 1 z ≤ pmfExpect p A := by
      have hconst : (1 / 4 : ℝ) * μ * min 1 z = pmfExpect p (fun _ ↦ (1 / 4 : ℝ) * μ * min 1 z) :=
        (pmfExpect_const p _).symm
      rw [hconst, pmfExpect_eq_sum, pmfExpect_eq_sum]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      by_cases hω : (p ω).toReal = 0
      · simp [hω]
      · have hX0 := hXzero ω hω
        have h1 := hprog ω
        simp only [hX0, mul_zero, sub_zero, zero_add, Real.one_rpow, div_one,
          max_eq_left hμpos.le] at h1
        exact mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
    have hpos_lb : 0 < (1 / 4 : ℝ) * μ * min 1 z := by positivity
    linarith [heq, hm0, hA_lb]
  -- Apply Markov on `E = {ω | X ω ≤ 2 m}` to get `m ≥ (1/16) μ min {1, z / (2m+1)^{1/k}}`.
  have hmarkov := pmfProb_le_two_expect p X hXnn hm_pos
  have hm_prog : (1 / 16 : ℝ) * μ * min 1 (z / (2 * m + 1) ^ ((1 : ℝ) / k)) ≤ m := by
    have hE_lb : ∀ ω ∈ ({ω | X ω ≤ 2 * m} : Set Ω),
        (1 / 8 : ℝ) * μ * min 1 (z / (2 * m + 1) ^ ((1 : ℝ) / k)) ≤ A ω := by
      intro ω hω
      have hXle : X ω ≤ 2 * m := hω
      have hμ2 : μ / 2 ≤ max (μ - 2 * X ω) 0 := le_max_of_le_left (by linarith)
      have hpow_le : (X ω + 1) ^ ((1 : ℝ) / k) ≤ (2 * m + 1) ^ ((1 : ℝ) / k) :=
        Real.rpow_le_rpow (by linarith [hXnn ω]) (by linarith) (by positivity)
      have hpow_pos : 0 < (X ω + 1) ^ ((1 : ℝ) / k) := Real.rpow_pos_of_pos (by linarith [hXnn ω]) _
      have hdiv_le : z / (2 * m + 1) ^ ((1 : ℝ) / k) ≤ z / (X ω + 1) ^ ((1 : ℝ) / k) :=
        div_le_div_of_nonneg_left hz.le hpow_pos hpow_le
      have hmin_le : min 1 (z / (2 * m + 1) ^ ((1 : ℝ) / k)) ≤
          min 1 (z / (X ω + 1) ^ ((1 : ℝ) / k)) := min_le_min_left 1 hdiv_le
      have hmin_nn : 0 ≤ min 1 (z / (2 * m + 1) ^ ((1 : ℝ) / k)) :=
        le_min zero_le_one (by positivity)
      calc
        (1 / 8 : ℝ) * μ * min 1 (z / (2 * m + 1) ^ ((1 : ℝ) / k))
            = (1 / 4 : ℝ) * (μ / 2) * min 1 (z / (2 * m + 1) ^ ((1 : ℝ) / k)) := by ring
        _ ≤ (1 / 4 : ℝ) * max (μ - 2 * X ω) 0 * min 1 (z / (X ω + 1) ^ ((1 : ℝ) / k)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hμ2 (by norm_num)) hmin_le hmin_nn
              (by positivity)
        _ ≤ A ω := hprog ω
    have hExpA : ((1 / 8 : ℝ) * μ * min 1 (z / (2 * m + 1) ^ ((1 : ℝ) / k))) *
        pmfProb p {ω | X ω ≤ 2 * m} ≤ pmfExpect p A := by
      rw [pmfProb_eq_expect, pmfExpect_eq_sum, pmfExpect_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      by_cases h : ω ∈ ({ω | X ω ≤ 2 * m} : Set Ω)
      · simp only [h, ↓reduceIte, mul_one]
        calc
          ((1 / 8 : ℝ) * μ * min 1 (z / (2 * m + 1) ^ ((1 : ℝ) / k))) * (p ω).toReal
              = (p ω).toReal * ((1 / 8 : ℝ) * μ * min 1 (z / (2 * m + 1) ^ ((1 : ℝ) / k))) :=
            mul_comm _ _
          _ ≤ (p ω).toReal * A ω := mul_le_mul_of_nonneg_left (hE_lb ω h) ENNReal.toReal_nonneg
      · simp only [h, ↓reduceIte, mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (hAnn ω)
    have hmin_nn : 0 ≤ min 1 (z / (2 * m + 1) ^ ((1 : ℝ) / k)) :=
      le_min zero_le_one (by positivity)
    have hhalf := mul_le_mul_of_nonneg_left hmarkov
      (show 0 ≤ (1 / 8 : ℝ) * μ * min 1 (z / (2 * m + 1) ^ ((1 : ℝ) / k)) by positivity)
    linarith [heq, hExpA, hhalf]
  -- Split on `m < 1` vs `1 ≤ m`.
  by_cases hm1 : m < 1
  · have h3 : (2 * m + 1) ^ ((1 : ℝ) / k) ≤ 3 :=
      (Real.rpow_le_rpow (by linarith) (by linarith : 2 * m + 1 ≤ 3) (by positivity)).trans
        (rpow_inv_nat_le_self (by norm_num) hk)
    have hz3 : z / 3 ≤ z / (2 * m + 1) ^ ((1 : ℝ) / k) :=
      div_le_div_of_nonneg_left hz.le (Real.rpow_pos_of_pos (by linarith) _) h3
    have hmin3 : (1 / 3 : ℝ) * min 1 z ≤ min 1 (z / (2 * m + 1) ^ ((1 : ℝ) / k)) := by
      refine le_min ?_ ?_
      · have : min 1 z ≤ 1 := min_le_left _ _; linarith
      · have : min 1 z ≤ z := min_le_right _ _; linarith
    have hm_lb : (1 / 48 : ℝ) * (μ * min 1 z) ≤ m := by
      have := mul_le_mul_of_nonneg_left hmin3 (show 0 ≤ (1 / 16 : ℝ) * μ by positivity)
      linarith
    have hmin_eq : min μ (μ * z) = μ * min 1 z := by
      rw [mul_min_of_nonneg _ _ hμpos.le, mul_one]
    have hmin_le : min μ (min (μ * z) ((μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)))) ≤ min μ (μ * z) :=
      min_le_min_left μ (min_le_left _ _)
    linarith
  · push Not at hm1
    by_cases hzbig : (2 * m + 1) ^ ((1 : ℝ) / k) ≤ z
    · have h1le : 1 ≤ z / (2 * m + 1) ^ ((1 : ℝ) / k) :=
        (one_le_div (Real.rpow_pos_of_pos (by linarith) _)).mpr hzbig
      rw [min_eq_left h1le, mul_one] at hm_prog
      have hmin_le : min μ (min (μ * z) ((μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)))) ≤ μ :=
        min_le_left _ _
      linarith
    · push Not at hzbig
      have hlt1 : z / (2 * m + 1) ^ ((1 : ℝ) / k) ≤ 1 :=
        (div_le_one (Real.rpow_pos_of_pos (by linarith) _)).mpr hzbig.le
      rw [min_eq_right hlt1] at hm_prog
      have h3m : (2 * m + 1) ^ ((1 : ℝ) / k) ≤ 3 * m ^ ((1 : ℝ) / k) := by
        calc
          (2 * m + 1) ^ ((1 : ℝ) / k) ≤ (3 * m) ^ ((1 : ℝ) / k) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
          _ = 3 ^ ((1 : ℝ) / k) * m ^ ((1 : ℝ) / k) :=
            Real.mul_rpow (by norm_num) (by linarith)
          _ ≤ 3 * m ^ ((1 : ℝ) / k) :=
            mul_le_mul_of_nonneg_right (rpow_inv_nat_le_self (by norm_num) hk) (by positivity)
      have hdiv3 : z / (3 * m ^ ((1 : ℝ) / k)) ≤ z / (2 * m + 1) ^ ((1 : ℝ) / k) :=
        div_le_div_of_nonneg_left hz.le (Real.rpow_pos_of_pos (by linarith) _) h3m
      have hm_div : (1 / 48 : ℝ) * (μ * z) / m ^ ((1 : ℝ) / k) ≤ m := by
        have := mul_le_mul_of_nonneg_left hdiv3 (show 0 ≤ (1 / 16 : ℝ) * μ by positivity)
        have heq_l : (1 / 16 : ℝ) * μ * (z / (3 * m ^ ((1 : ℝ) / k))) =
            (1 / 48 : ℝ) * (μ * z) / m ^ ((1 : ℝ) / k) := by ring
        linarith
      have hmpow_pos : 0 < m ^ ((1 : ℝ) / k) := Real.rpow_pos_of_pos hm_pos _
      rw [div_le_iff₀ hmpow_pos] at hm_div
      have hrpow := Real.rpow_le_rpow (by positivity) hm_div
        (show 0 ≤ (k : ℝ) / (k + 1 : ℝ) by positivity)
      rw [rpow_one_plus_inv_mul_frac hm_nn hk,
        Real.mul_rpow (by norm_num) (by positivity)] at hrpow
      have hc : (1 / 48 : ℝ) ≤ (1 / 48 : ℝ) ^ ((k : ℝ) / (k + 1 : ℝ)) :=
        rpow_frac_ge_self (by norm_num) (by norm_num) k
      have hm_rpow : (1 / 48 : ℝ) * (μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)) ≤ m :=
        (mul_le_mul_of_nonneg_right hc (by positivity)).trans hrpow
      have hmin_le : min μ (min (μ * z) ((μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)))) ≤
          (μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith

/-- **Theorem `ub:thm:main` (expected-size guarantee, `q ≥ n`)** (`k-round-ub.tex:43`):
for `n ≥ 1`, `k ≥ 1`, `q ≥ n`, `indepNbrGreedyHigh` is always-valid and returns a matching of
expected size at least `(1/48) min {μ, μ k s, (μ k s)^{k/(k+1)}}`, where `s = q / n`. -/
theorem indep_nbr_greedy_expected_size_high {n k q : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hnq : n ≤ q)
    (G : BipartiteGraph n) :
    let μ : ℝ := (maxMatchingSize G : ℝ)
    let z : ℝ := (k : ℝ) * ((q : ℝ) / (n : ℝ))
    (1 / 48 : ℝ) * min μ (min (μ * z) ((μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)))) ≤
      (indepNbrGreedyHigh (k := k) hn hnq).expectedMatchingSize G := by
  set t := q / n
  have ht : 1 ≤ t := Nat.div_pos hnq hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (le_trans hn hnq)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ht_ge : (q : ℝ) / (2 * (n : ℝ)) ≤ (t : ℝ) := by
    have hlt : q < (t + 1) * n := by
      have hdm := Nat.div_add_mod q n
      have hmod := Nat.mod_lt q hn
      have hmul : (t + 1) * n = n * (q / n) + n := by dsimp only [t]; ring
      omega
    have h2t : t + 1 ≤ 2 * t := by omega
    have hle : q ≤ 2 * t * n := le_trans hlt.le (Nat.mul_le_mul_right n h2t)
    rw [div_le_iff₀ (by positivity)]
    have hle_r : (q : ℝ) ≤ (2 * t * n : ℕ) := by exact_mod_cast hle
    push_cast at hle_r
    linarith
  set p := fun _ : Fin (k * n) ↦ pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n))
  set X : HighTape n k t → ℝ :=
    runStepSum (highStepUpd hn G) (highStepVal hn G) (GreedyState.init n)
  set A : HighTape n k t → ℝ :=
    runStepComp p (highStepUpd hn G) (highStepVal hn G) (GreedyState.init n)
  have hX_eq : ∀ ω, X ω = ((highStateAt hn G ω (k * n) le_rfl).M.card : ℝ) :=
    highStepSum_eq_card hn G
  have hexp_eq : (indepNbrGreedyHigh (k := k) hn hnq).expectedMatchingSize G =
      pmfExpect (pi p) X := by
    rw [RandDemandAlg.expectedMatchingSize_eq, indepNbrGreedyHigh_dist]
    congr 1
    funext ω
    rw [indepNbrGreedyHigh_alg, DetDemandAlg.eval_weakenBudget]
    have h0 : highStateAt hn G ω (0 * n) (by omega) = GreedyState.init n := by
      simpa using highStateAt_zero hn G ω (by omega)
    rw [← h0, highDetAlgCore_eval_eq_highStateAt hn G ω k 0 (Nat.zero_add k),
      validMatchingSize_eq_card (highStateAt_inv hn G ω (k * n) le_rfl).1, ← hX_eq ω]
  rw [hexp_eq]
  refine expected_size_of_progress (pi p) X A hk (Nat.cast_nonneg _)
    (mul_pos hkpos (div_pos hqpos hnpos))
    (fun ω ↦ by rw [hX_eq ω]; exact Nat.cast_nonneg _)
    (fun ω ↦ by
      dsimp only [A]
      rw [highStepComp_eq_sum]
      refine Finset.sum_nonneg fun j _ ↦ pmfExpect_nonneg _ fun πs ↦ ?_
      rcases highStepVal_zero_or_one hn G j (highStateAt hn G ω j.1 j.isLt.le) πs with h0 | h1 <;>
        linarith)
    (pmfExpect_runStepSum_eq_comp p (highStepUpd hn G) (highStepVal hn G) (GreedyState.init n))
    fun ω ↦ ?_
  have hprog := (indep_nbr_progress_high hn hk ht G ω).1
  rw [← hX_eq ω] at hprog
  have hmin_le : (1 / 2 : ℝ) * min 1 ((k : ℝ) * ((q : ℝ) / (n : ℝ)) / (X ω + 1) ^ ((1 : ℝ) / k)) ≤
      min 1 ((k : ℝ) * (t : ℝ) / (X ω + 1) ^ ((1 : ℝ) / k)) := by
    refine le_min ?_ ?_
    · have : min 1 ((k : ℝ) * ((q : ℝ) / (n : ℝ)) / (X ω + 1) ^ ((1 : ℝ) / k)) ≤ 1 :=
        min_le_left _ _
      linarith
    · have h1 : min 1 ((k : ℝ) * ((q : ℝ) / (n : ℝ)) / (X ω + 1) ^ ((1 : ℝ) / k)) ≤
          (k : ℝ) * ((q : ℝ) / (n : ℝ)) / (X ω + 1) ^ ((1 : ℝ) / k) := min_le_right _ _
      have h2 : (1 / 2 : ℝ) * ((k : ℝ) * ((q : ℝ) / (n : ℝ)) / (X ω + 1) ^ ((1 : ℝ) / k)) ≤
          (k : ℝ) * (t : ℝ) / (X ω + 1) ^ ((1 : ℝ) / k) := by
        have hXpos : 0 < (X ω + 1) ^ ((1 : ℝ) / k) :=
          Real.rpow_pos_of_pos (by rw [hX_eq ω]; positivity) _
        have hmul : (1 / 2 : ℝ) * ((k : ℝ) * ((q : ℝ) / (n : ℝ))) ≤ (k : ℝ) * (t : ℝ) := by
          have hkt := mul_le_mul_of_nonneg_left ht_ge (Nat.cast_nonneg k)
          have heq : (1 / 2 : ℝ) * ((k : ℝ) * ((q : ℝ) / (n : ℝ))) =
              (k : ℝ) * ((q : ℝ) / (2 * (n : ℝ))) := by ring
          linarith
        calc
          (1 / 2 : ℝ) * ((k : ℝ) * ((q : ℝ) / (n : ℝ)) / (X ω + 1) ^ ((1 : ℝ) / k))
              = ((1 / 2 : ℝ) * ((k : ℝ) * ((q : ℝ) / (n : ℝ)))) / (X ω + 1) ^ ((1 : ℝ) / k) := by
            ring
          _ ≤ (k : ℝ) * (t : ℝ) / (X ω + 1) ^ ((1 : ℝ) / k) :=
            div_le_div_of_nonneg_right hmul hXpos.le
      linarith
  have hehalf := one_sub_inv_exp_ge_half
  have hmax_nn : 0 ≤ max ((maxMatchingSize G : ℝ) - 2 * X ω) 0 := le_max_right _ _
  have hmin_nn : 0 ≤ min 1 ((k : ℝ) * ((q : ℝ) / (n : ℝ)) / (X ω + 1) ^ ((1 : ℝ) / k)) :=
    le_min zero_le_one (by rw [hX_eq ω]; positivity)
  calc
    (1 / 4 : ℝ) * max ((maxMatchingSize G : ℝ) - 2 * X ω) 0 *
        min 1 ((k : ℝ) * ((q : ℝ) / (n : ℝ)) / (X ω + 1) ^ ((1 : ℝ) / k))
        = (1 / 2 : ℝ) * max ((maxMatchingSize G : ℝ) - 2 * X ω) 0 *
            ((1 / 2 : ℝ) * min 1 ((k : ℝ) * ((q : ℝ) / (n : ℝ)) / (X ω + 1) ^ ((1 : ℝ) / k))) := by
      ring
    _ ≤ (1 - (Real.exp 1)⁻¹) * max ((maxMatchingSize G : ℝ) - 2 * X ω) 0 *
          min 1 ((k : ℝ) * (t : ℝ) / (X ω + 1) ^ ((1 : ℝ) / k)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hehalf hmax_nn) hmin_le (by positivity) (by positivity)
    _ ≤ A ω := hprog

/-- **Theorem `ub:thm:main` (expected-size guarantee, `1 ≤ q < n`)** (`k-round-ub.tex:43`):
for `1 ≤ q < n` and `k ≥ 1`, `indepNbrGreedyLow` is always-valid and returns a matching of expected
size at least `(1/48) min {μ, μ k s, (μ k s)^{k/(k+1)}}`, where `s = q / n`. -/
theorem indep_nbr_greedy_expected_size_low {n k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (hqn : q < n)
    (G : BipartiteGraph n) :
    let μ : ℝ := (maxMatchingSize G : ℝ)
    let z : ℝ := (k : ℝ) * ((q : ℝ) / (n : ℝ))
    (1 / 48 : ℝ) * min μ (min (μ * z) ((μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)))) ≤
      (indepNbrGreedyLow (k := k) hq hqn).expectedMatchingSize G := by
  let p := fun j : Fin (k * q) ↦
    @uniformOfFintype (LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩ × Equiv.Perm (Fin n)) _
      ⟨(⟨⟨j.1 % q, lt_trans (Nat.mod_lt j.1 hq) hqn⟩, Nat.mod_eq_of_lt (Nat.mod_lt j.1 hq)⟩,
        Equiv.refl _)⟩
  set X : LowTape n k q hq → ℝ :=
    runStepSum (lowStepUpd hq G) (lowStepVal hq G) (GreedyState.init n)
  set A : LowTape n k q hq → ℝ :=
    runStepComp p (lowStepUpd hq G) (lowStepVal hq G) (GreedyState.init n)
  have hX_eq : ∀ ω, X ω = ((lowStateAt hq G ω (k * q) le_rfl).M.card : ℝ) :=
    lowStepSum_eq_card hq G
  have hexp_eq : (indepNbrGreedyLow (k := k) hq hqn).expectedMatchingSize G =
      pmfExpect (pi p) X := by
    rw [RandDemandAlg.expectedMatchingSize_eq, indepNbrGreedyLow_dist]
    congr 1
    funext ω
    rw [indepNbrGreedyLow_alg]
    have h0 : lowStateAt hq G ω (0 * q) (by omega) = GreedyState.init n := by
      simpa using lowStateAt_zero hq G ω (by omega)
    rw [← h0, lowDetAlgCore_eval_eq_lowStateAt hq G ω k 0 (Nat.zero_add k),
      validMatchingSize_eq_card (lowStateAt_inv hq G ω (k * q) le_rfl).1, ← hX_eq ω]
  rw [hexp_eq]
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine expected_size_of_progress (pi p) X A hk (Nat.cast_nonneg _)
    (mul_pos hkpos (div_pos hqpos hnpos))
    (fun ω ↦ by rw [hX_eq ω]; exact Nat.cast_nonneg _)
    (fun ω ↦ by
      dsimp only [A]
      rw [lowStepComp_eq_sum hq hqn G ω]
      refine Finset.sum_nonneg fun j _ ↦ pmfExpect_nonneg _ fun x ↦ ?_
      rcases lowStepVal_zero_or_one hq G j (lowStateAt hq G ω j.1 j.isLt.le) x with h0 | h1 <;>
        linarith)
    (pmfExpect_runStepSum_eq_comp p (lowStepUpd hq G) (lowStepVal hq G) (GreedyState.init n))
    fun ω ↦ ?_
  have hprog := indep_nbr_progress_low hk hq hqn G ω
  rw [← hX_eq ω] at hprog
  have hmax_nn : 0 ≤ max ((maxMatchingSize G : ℝ) - 2 * X ω) 0 := le_max_right _ _
  have hmin_le : min 1 ((k : ℝ) * ((q : ℝ) / (n : ℝ)) / (X ω + 1) ^ ((1 : ℝ) / k)) ≤
      (k : ℝ) * ((q : ℝ) / (n : ℝ)) / (X ω + 1) ^ ((1 : ℝ) / k) := min_le_right _ _
  have hle1 : (1 / 4 : ℝ) * max ((maxMatchingSize G : ℝ) - 2 * X ω) 0 *
        min 1 ((k : ℝ) * ((q : ℝ) / (n : ℝ)) / (X ω + 1) ^ ((1 : ℝ) / k)) ≤
      (1 / 2 : ℝ) * max ((maxMatchingSize G : ℝ) - 2 * X ω) 0 *
        ((k : ℝ) * ((q : ℝ) / (n : ℝ)) / (X ω + 1) ^ ((1 : ℝ) / k)) := by
    have hmin_nn : 0 ≤ min 1 ((k : ℝ) * ((q : ℝ) / (n : ℝ)) / (X ω + 1) ^ ((1 : ℝ) / k)) :=
      le_min zero_le_one (by rw [hX_eq ω]; positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) hmax_nn) hmin_le hmin_nn
      (by positivity)
  have heq_r : (1 / 2 : ℝ) * max ((maxMatchingSize G : ℝ) - 2 * X ω) 0 *
        ((k : ℝ) * ((q : ℝ) / (n : ℝ)) / (X ω + 1) ^ ((1 : ℝ) / k)) =
      (k : ℝ) * ((q : ℝ) / (n : ℝ)) * max ((maxMatchingSize G : ℝ) - 2 * X ω) 0 /
        (2 * (X ω + 1) ^ ((1 : ℝ) / k)) := by ring
  linarith [hle1, heq_r, hprog]

/-- Approximation-factor reformulation (`ub:eq:approximation`) of the expected-size guarantee:
`μ ≤ 48 * max {1, n^{1/(k+1)} / (k s)^{k/(k+1)}} * E[|M|]` whenever `k q ≥ 1` and `μ ≤ n`. -/
theorem approx_factor_of_expected_size {n k q : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hq : 1 ≤ q)
    {μ m : ℝ} (hμ0 : 0 ≤ μ) (hμn : μ ≤ n)
    (hm : (1 / 48 : ℝ) * min μ (min (μ * ((k : ℝ) * ((q : ℝ) / (n : ℝ))))
        ((μ * ((k : ℝ) * ((q : ℝ) / (n : ℝ)))) ^ ((k : ℝ) / (k + 1 : ℝ)))) ≤ m) :
    let s : ℝ := (q : ℝ) / (n : ℝ)
    μ ≤ 48 * max 1 ((n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) /
          (((k : ℝ) * s) ^ ((k : ℝ) / (k + 1 : ℝ)))) * m := by
  set s : ℝ := (q : ℝ) / (n : ℝ)
  set z : ℝ := (k : ℝ) * s
  have hzpos : 0 < z := by positivity
  have hα_ge1 : 1 ≤ max 1 ((n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) /
      (z ^ ((k : ℝ) / (k + 1 : ℝ)))) := le_max_left _ _
  have hα_ge2 : (n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) / (z ^ ((k : ℝ) / (k + 1 : ℝ))) ≤
      max 1 ((n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) / (z ^ ((k : ℝ) / (k + 1 : ℝ)))) := le_max_right _ _
  -- Show `μ / max 1 (n^{1/(k+1)} / z^{k/(k+1)}) ≤ min μ (min (μ z) ((μ z)^{k/(k+1)}))`.
  set α := max 1 ((n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) / (z ^ ((k : ℝ) / (k + 1 : ℝ))))
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge1
  have hle_min : μ / α ≤ min μ (min (μ * z) ((μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)))) := by
    refine le_min (div_le_self hμ0 hα_ge1) (le_min ?_ ?_)
    · -- `μ / α ≤ μ * z`, since `1 / z ≤ n^{1/(k+1)} / z^{k/(k+1)} ≤ α` (using `n z = k q ≥ 1`).
      have hnz : (1 : ℝ) ≤ (n : ℝ) * z := by
        have hkq1 : (1 : ℝ) ≤ (k : ℝ) * (q : ℝ) := by
          have : 1 ≤ k * q := Nat.mul_pos hk hq
          exact_mod_cast this
        have heq : (n : ℝ) * z = (k : ℝ) * (q : ℝ) := by
          dsimp only [z, s]
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp
        linarith
      have h1z : 1 / z ≤ (n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) / (z ^ ((k : ℝ) / (k + 1 : ℝ))) := by
        rw [div_le_div_iff₀ hzpos (by positivity)]
        have hnz_rpow : (1 : ℝ) ≤ ((n : ℝ) * z) ^ ((1 : ℝ) / (k + 1 : ℝ)) :=
          Real.one_le_rpow hnz (by positivity)
        rw [Real.mul_rpow (Nat.cast_nonneg n) hzpos.le] at hnz_rpow
        have hz_eq : z ^ ((k : ℝ) / (k + 1 : ℝ)) * z ^ ((1 : ℝ) / (k + 1 : ℝ)) = z := by
          rw [← Real.rpow_add hzpos]
          have : (k : ℝ) / (k + 1 : ℝ) + (1 : ℝ) / (k + 1 : ℝ) = 1 := by field_simp
          rw [this, Real.rpow_one]
        have hmul := mul_le_mul_of_nonneg_left hnz_rpow (show 0 ≤ z ^ ((k : ℝ) / (k + 1 : ℝ)) by
          positivity)
        calc
          1 * z ^ ((k : ℝ) / (k + 1 : ℝ)) = z ^ ((k : ℝ) / (k + 1 : ℝ)) := one_mul _
          _ ≤ z ^ ((k : ℝ) / (k + 1 : ℝ)) *
                ((n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) * z ^ ((1 : ℝ) / (k + 1 : ℝ))) := by
            simpa using hmul
          _ = (n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) *
                (z ^ ((k : ℝ) / (k + 1 : ℝ)) * z ^ ((1 : ℝ) / (k + 1 : ℝ))) := by ring
          _ = (n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) * z := by rw [hz_eq]
      have h1zα : 1 / z ≤ α := h1z.trans hα_ge2
      rw [div_le_iff₀ hαpos]
      have := mul_le_mul_of_nonneg_left h1zα (show 0 ≤ μ * z by positivity)
      have hsimp : μ * z * (1 / z) = μ := by field_simp
      linarith
    · -- `μ / α ≤ (μ z)^{k/(k+1)}` since `μ^{1/(k+1)} ≤ n^{1/(k+1)}`.
      by_cases hμ0' : μ = 0
      · subst hμ0'; simp [Real.zero_rpow (by positivity : (k : ℝ) / (k + 1 : ℝ) ≠ 0)]
      have hμpos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμ0')
      rw [div_le_iff₀ hαpos]
      have hμ_rpow : μ ^ ((1 : ℝ) / (k + 1 : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) :=
        Real.rpow_le_rpow hμ0 hμn (by positivity)
      have hμ_split : μ = μ ^ ((k : ℝ) / (k + 1 : ℝ)) * μ ^ ((1 : ℝ) / (k + 1 : ℝ)) := by
        rw [← Real.rpow_add hμpos]
        have : (k : ℝ) / (k + 1 : ℝ) + (1 : ℝ) / (k + 1 : ℝ) = 1 := by field_simp
        rw [this, Real.rpow_one]
      rw [Real.mul_rpow hμ0 hzpos.le]
      calc
        μ = μ ^ ((k : ℝ) / (k + 1 : ℝ)) * μ ^ ((1 : ℝ) / (k + 1 : ℝ)) := hμ_split
        _ ≤ μ ^ ((k : ℝ) / (k + 1 : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hμ_rpow (by positivity)
        _ = (μ ^ ((k : ℝ) / (k + 1 : ℝ)) * z ^ ((k : ℝ) / (k + 1 : ℝ))) *
              ((n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) / z ^ ((k : ℝ) / (k + 1 : ℝ))) := by
          have hzpow0 : z ^ ((k : ℝ) / (k + 1 : ℝ)) ≠ 0 := by positivity
          field_simp
        _ ≤ (μ ^ ((k : ℝ) / (k + 1 : ℝ)) * z ^ ((k : ℝ) / (k + 1 : ℝ))) * α :=
          mul_le_mul_of_nonneg_left hα_ge2 (by positivity)
  have h1 : (1 / 48 : ℝ) * (μ / α) ≤ m := (mul_le_mul_of_nonneg_left hle_min (by norm_num)).trans hm
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 48 * α by positivity)
  have hleft : 48 * α * ((1 / 48 : ℝ) * (μ / α)) = μ := by field_simp
  linarith

/-- Helper: on any graph with a nonempty matching (`μ ≥ 1`), one round of `indepNbrGreedyHigh`
(`t ≥ 1`) deterministically adds at least one edge (`|M| ≥ 1`). -/
theorem highStateAt_card_ge_one_of_pos {n k t : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (ht : 1 ≤ t)
    (G : BipartiteGraph n) (ω : HighTape n k t) (hμ : 1 ≤ maxMatchingSize G) :
    1 ≤ (highStateAt hn G ω (k * n) le_rfl).M.card := by
  by_contra h0
  push Not at h0
  have hM0 : (highStateAt hn G ω (k * n) le_rfl).M.card = 0 := by omega
  have hMempty : (highStateAt hn G ω (k * n) le_rfl).M = ∅ := Finset.card_eq_zero.mp hM0
  have hinv := highStateAt_inv hn G ω (k * n) le_rfl
  have hLuniv : (highStateAt hn G ω (k * n) le_rfl).L = Finset.univ := by
    rw [hinv.2.1, hMempty]; simp
  have hRuniv : (highStateAt hn G ω (k * n) le_rfl).R = Finset.univ := by
    rw [hinv.2.2.1, hMempty]; simp
  -- Pick an edge `(u, v)` of a maximum matching `Mstar`.
  obtain ⟨Mstar, hMstar, hMstar_card⟩ := exists_isMaxMatching G
  have hMstar_ne : Mstar.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨⟨u, v⟩, huv_mem⟩ := hMstar_ne
  have huv : G (u, v) = true := hMstar.1.1 (u, v) huv_mem
  -- At step `u.1` (round 0), `u ∈ L` and `R = Rstart = univ`, so `sampleNbr` returns some `w ∈ R`!
  have hu_lt : u.1 < k * n := by
    have : 1 * n ≤ k * n := Nat.mul_le_mul_right n hk
    omega
  have hL_u : u ∈ (highStateAt hn G ω u.1 hu_lt.le).L :=
    highStateAt_L_anti hn G ω hu_lt.le le_rfl hu_lt.le (by rw [hLuniv]; exact Finset.mem_univ u)
  have hR_u : (highStateAt hn G ω u.1 hu_lt.le).R = Finset.univ :=
    Finset.univ_subset_iff.mp (hRuniv ▸ highStateAt_R_anti hn G ω hu_lt.le le_rfl hu_lt.le)
  have hRs_u : (highStateAt hn G ω u.1 hu_lt.le).Rstart = Finset.univ := by
    have hRs := highStateAt_Rstart_eq hn G ω ⟨0, hk⟩ u
    simp only [Nat.zero_mul, zero_add] at hRs
    rw [hRs]
    exact Finset.univ_subset_iff.mp
      (hRuniv ▸ highStateAt_R_anti hn G ω (Nat.zero_le _) le_rfl (Nat.zero_le _))
  -- Step `u.1 + 1` has `|M| ≥ 1`, contradicting `|M_final| = 0` via `highStateAt_M_mono`!
  have hcard_u1 : 1 ≤ (highStateAt hn G ω (u.1 + 1) hu_lt).M.card := by
    rw [highStateAt_succ, highStepUpd_eq]
    dsimp only
    have hmod : (⟨u.1 % n, Nat.mod_lt u.1 hn⟩ : Fin n) = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
    have hfa : (firstAvail (highStateAt hn G ω u.1 hu_lt.le).R
        (fun i ↦ sampleNbr G (highStateAt hn G ω u.1 hu_lt.le).Rstart
          ⟨u.1 % n, Nat.mod_lt u.1 hn⟩ (ω ⟨u.1, hu_lt⟩ i))).isSome := by
      rw [hmod, firstAvail_isSome_iff]
      cases hsn : sampleNbr G (highStateAt hn G ω u.1 hu_lt.le).Rstart u
          (ω ⟨u.1, hu_lt⟩ ⟨0, ht⟩) with
      | none =>
        rw [sampleNbr_eq_none_iff] at hsn
        exact absurd hsn (Finset.Nonempty.ne_empty
          ⟨v, mem_leftNeighborsIn.mpr ⟨by rw [hRs_u]; exact Finset.mem_univ v, huv⟩⟩)
      | some w =>
        exact ⟨⟨0, ht⟩, w, by rw [hR_u]; exact Finset.mem_univ w, hsn⟩
    cases hfa_eq : firstAvail (highStateAt hn G ω u.1 hu_lt.le).R
        (fun i ↦ sampleNbr G (highStateAt hn G ω u.1 hu_lt.le).Rstart
          ⟨u.1 % n, Nat.mod_lt u.1 hn⟩ (ω ⟨u.1, hu_lt⟩ i)) with
    | none => simp [hfa_eq] at hfa
    | some w =>
      have huL' : (⟨u.1 % n, Nat.mod_lt u.1 hn⟩ : Fin n) ∈ (highStateAt hn G ω u.1 hu_lt.le).L := by
        rw [hmod]; exact hL_u
      have hM_end : ∀ s : GreedyState n,
          (if u.1 % n + 1 = n then { s with Rstart := s.R } else s).M = s.M := by
        intro s; split_ifs <;> rfl
      rw [hM_end]
      simp only [huL', ↓reduceIte]
      exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨_, Finset.mem_insert_self _ _⟩)
  have hmono := highStateAt_M_mono hn G ω hu_lt le_rfl hu_lt
  have hge1 : 1 ≤ (highStateAt hn G ω (k * n) le_rfl).M.card := hcard_u1.trans hmono
  omega

/-- **Theorem `ub:thm:main` (constant-error `2/3` guarantee for `q ≥ n`)** (`k-round-ub.tex:43`):
for `n ≥ 1`, `k ≥ 1`, `q ≥ n`, `indepNbrGreedyHigh` returns a matching of size at least
`(1/128) min {μ, (μ k s)^{k/(k+1)}}` with probability at least `2/3`, where `s = q / n`. -/
theorem indep_nbr_greedy_prob_high {n k q : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hnq : n ≤ q)
    (G : BipartiteGraph n) :
    let μ : ℝ := (maxMatchingSize G : ℝ)
    let z : ℝ := (k : ℝ) * ((q : ℝ) / (n : ℝ))
    (2 / 3 : ℝ) ≤ (indepNbrGreedyHigh (k := k) hn hnq).probMatchingGe G
      ((1 / 128 : ℝ) * min μ ((μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)))) := by
  classical
  dsimp only
  set μ : ℝ := (maxMatchingSize G : ℝ)
  set z : ℝ := (k : ℝ) * ((q : ℝ) / (n : ℝ))
  set B : ℝ := min μ ((μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)))
  set x : ℝ := (1 / 128 : ℝ) * B
  set t := q / n
  have ht : 1 ≤ t := Nat.div_pos hnq hn
  set p := fun _ : Fin (k * n) ↦ pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n))
  set X : HighTape n k t → ℝ :=
    runStepSum (highStepUpd hn G) (highStepVal hn G) (GreedyState.init n)
  set A : HighTape n k t → ℝ :=
    runStepComp p (highStepUpd hn G) (highStepVal hn G) (GreedyState.init n)
  have hX_eq : ∀ ω, X ω = ((highStateAt hn G ω (k * n) le_rfl).M.card : ℝ) :=
    highStepSum_eq_card hn G
  have hprob_eq : (indepNbrGreedyHigh (k := k) hn hnq).probMatchingGe G x =
      pmfProb (pi p) {ω | x ≤ X ω} := by
    rw [RandDemandAlg.probMatchingGe_eq, indepNbrGreedyHigh_dist]
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, indepNbrGreedyHigh_alg]
    rw [DetDemandAlg.eval_weakenBudget]
    have h0 : highStateAt hn G ω (0 * n) (by omega) = GreedyState.init n := by
      simpa using highStateAt_zero hn G ω (by omega)
    rw [← h0, highDetAlgCore_eval_eq_highStateAt hn G ω k 0 (Nat.zero_add k),
      validMatchingSize_eq_card (highStateAt_inv hn G ω (k * n) le_rfl).1, ← hX_eq ω]
    rfl
  rw [hprob_eq]
  by_cases hμ0 : maxMatchingSize G = 0
  · have hB0 : B = 0 := by
      have : μ = 0 := by simp [μ, hμ0]
      simp [B, this, Real.zero_rpow (by positivity : (k : ℝ) / (k + 1 : ℝ) ≠ 0)]
    have hx0 : x = 0 := by simp [x, hB0]
    have hall : ({ω | x ≤ X ω} : Set (HighTape n k t)) = Set.univ := by
      ext ω; simp [hx0, hX_eq ω]
    rw [hall, pmfProb_eq_expect]
    simp only [Set.mem_univ, ↓reduceIte, pmfExpect_const]
    norm_num
  have hμ1 : 1 ≤ maxMatchingSize G := Nat.pos_of_ne_zero hμ0
  have hμpos : 0 < μ := by
    dsimp only [μ]
    exact_mod_cast hμ1
  -- Case `x < 1`: `X ≥ 1 > x` deterministically!
  by_cases hx1 : x < 1
  · have hall : ({ω | x ≤ X ω} : Set (HighTape n k t)) = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have h1 : (1 : ℝ) ≤ X ω := by
        rw [hX_eq ω]; exact_mod_cast highStateAt_card_ge_one_of_pos hn hk ht G ω hμ1
      linarith
    rw [hall, pmfProb_eq_expect]
    simp only [Set.mem_univ, ↓reduceIte, pmfExpect_const]
    norm_num
  push Not at hx1
  -- Case `x ≥ 1`: apply exponential supermartingale bound with `θ = 1`.
  have hfail : pmfProb (pi p) {ω | X ω < x} ≤ 1 / 3 := by
    have hmgf := pmfExpect_exp_neg_runStepSum_le_one p (highStepUpd hn G) (highStepVal hn G)
      (fun j st πs ↦ highStepVal_zero_or_one hn G j st πs) (GreedyState.init n) 1
    have hmgf' : pmfExpect (pi p) (fun ω ↦ Real.exp (-X ω + (1 - Real.exp (-1)) * A ω)) ≤ 1 := by
      simpa [X, A, neg_one_mul] using hmgf
    have hE : ∀ ω ∈ ({ω | X ω < x} : Set (HighTape n k t)),
        3 * x ≤ -X ω + (1 - Real.exp (-1)) * A ω := by
      intro ω hω
      have hXlt : X ω < x := hω
      have hB_le_μ : B ≤ μ := min_le_left _ _
      have hBnn : 0 ≤ B := le_min hμpos.le (by positivity)
      have hx_le_B : x ≤ B := by dsimp only [x]; linarith
      have hx_le_B128 : x ≤ B / 128 := by dsimp only [x]; linarith
      have hμ2 : μ / 2 ≤ max (μ - 2 * X ω) 0 := le_max_of_le_left (by linarith)
      have hX1 : X ω + 1 ≤ 2 * x := by linarith
      have hpow_le : (X ω + 1) ^ ((1 : ℝ) / k) ≤ 2 * x ^ ((1 : ℝ) / k) := by
        calc
          (X ω + 1) ^ ((1 : ℝ) / k) ≤ (2 * x) ^ ((1 : ℝ) / k) :=
            Real.rpow_le_rpow (by rw [hX_eq ω]; positivity) hX1 (by positivity)
          _ = 2 ^ ((1 : ℝ) / k) * x ^ ((1 : ℝ) / k) := Real.mul_rpow (by norm_num) (by linarith)
          _ ≤ 2 * x ^ ((1 : ℝ) / k) :=
            mul_le_mul_of_nonneg_right (rpow_inv_nat_le_self (by norm_num) hk) (by positivity)
      have ht_ge : (q : ℝ) / (2 * (n : ℝ)) ≤ (t : ℝ) := by
        have hlt : q < (t + 1) * n := by
          have hdm := Nat.div_add_mod q n
          have hmod := Nat.mod_lt q hn
          have hmul : (t + 1) * n = n * (q / n) + n := by dsimp only [t]; ring
          omega
        have hle : q ≤ 2 * t * n := le_trans hlt.le (Nat.mul_le_mul_right n (by omega))
        rw [div_le_iff₀ (by positivity)]
        have hle_r : (q : ℝ) ≤ (2 * t * n : ℕ) := by exact_mod_cast hle
        push_cast at hle_r; linarith
      have hkt_ge : z / 2 ≤ (k : ℝ) * (t : ℝ) := by
        have hkt := mul_le_mul_of_nonneg_left ht_ge (Nat.cast_nonneg k)
        have hzeq : z / 2 = (k : ℝ) * ((q : ℝ) / (2 * (n : ℝ))) := by dsimp only [z]; ring
        linarith
      have hmin_ge : (1 / 4 : ℝ) * min 1 (z / x ^ ((1 : ℝ) / k)) ≤
          min 1 ((k : ℝ) * (t : ℝ) / (X ω + 1) ^ ((1 : ℝ) / k)) := by
        refine le_min ?_ ?_
        · have : min 1 (z / x ^ ((1 : ℝ) / k)) ≤ 1 := min_le_left _ _; linarith
        · have h1 : min 1 (z / x ^ ((1 : ℝ) / k)) ≤ z / x ^ ((1 : ℝ) / k) := min_le_right _ _
          have h2 : (1 / 4 : ℝ) * (z / x ^ ((1 : ℝ) / k)) ≤
              (k : ℝ) * (t : ℝ) / (X ω + 1) ^ ((1 : ℝ) / k) := by
            have hXpos : 0 < (X ω + 1) ^ ((1 : ℝ) / k) :=
              Real.rpow_pos_of_pos (by rw [hX_eq ω]; positivity) _
            calc
              (1 / 4 : ℝ) * (z / x ^ ((1 : ℝ) / k))
                  = (z / 2) / (2 * x ^ ((1 : ℝ) / k)) := by ring
              _ ≤ ((k : ℝ) * (t : ℝ)) / (2 * x ^ ((1 : ℝ) / k)) :=
                div_le_div_of_nonneg_right hkt_ge (by positivity)
              _ ≤ ((k : ℝ) * (t : ℝ)) / (X ω + 1) ^ ((1 : ℝ) / k) :=
                div_le_div_of_nonneg_left (by positivity) hXpos hpow_le
          linarith
      -- Show `B ≤ μ * min 1 (z / x^{1/k})`.
      have hB_le_prod : B ≤ μ * min 1 (z / x ^ ((1 : ℝ) / k)) := by
        rw [mul_min_of_nonneg _ _ hμpos.le, mul_one]
        refine le_min hB_le_μ ?_
        have hB_le_rpow : B ≤ (μ * z) ^ ((k : ℝ) / (k + 1 : ℝ)) := min_le_right _ _
        have hBpos : 0 < B := by linarith
        have hxpow_le : x ^ ((1 : ℝ) / k) ≤ B ^ ((1 : ℝ) / k) :=
          Real.rpow_le_rpow (by linarith) hx_le_B (by positivity)
        have hB1k : B * B ^ ((1 : ℝ) / k) ≤ μ * z := by
          have hpow := Real.rpow_le_rpow hBpos.le hB_le_rpow
            (show 0 ≤ (1 : ℝ) + (1 : ℝ) / k by positivity)
          rw [← Real.rpow_mul (by positivity)] at hpow
          have hexp : (k : ℝ) / (k + 1 : ℝ) * (1 + (1 : ℝ) / k) = 1 := by
            have hk0 : (k : ℝ) ≠ 0 := by positivity
            field_simp
          rw [hexp, Real.rpow_one] at hpow
          have hL : B * B ^ ((1 : ℝ) / k) = B ^ (1 + (1 : ℝ) / k) := by
            rw [Real.rpow_add hBpos, Real.rpow_one]
          linarith
        rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
        calc
          B * x ^ ((1 : ℝ) / k) ≤ B * B ^ ((1 : ℝ) / k) :=
            mul_le_mul_of_nonneg_left hxpow_le hBpos.le
          _ ≤ μ * z := hB1k
      have hA_ge : 8 * x ≤ A ω := by
        have hprog := (indep_nbr_progress_high hn hk ht G ω).1
        rw [← hX_eq ω] at hprog
        have hehalf := one_sub_inv_exp_ge_half
        have hmin_nn : 0 ≤ min 1 (z / x ^ ((1 : ℝ) / k)) := le_min zero_le_one (by positivity)
        have hstep1 : (1 / 16 : ℝ) * B ≤ A ω := by
          calc
            (1 / 16 : ℝ) * B ≤ (1 / 16 : ℝ) * (μ * min 1 (z / x ^ ((1 : ℝ) / k))) :=
              mul_le_mul_of_nonneg_left hB_le_prod (by norm_num)
            _ = (1 / 2 : ℝ) * (μ / 2) * ((1 / 4 : ℝ) * min 1 (z / x ^ ((1 : ℝ) / k))) := by ring
            _ ≤ (1 - (Real.exp 1)⁻¹) * max (μ - 2 * X ω) 0 *
                  min 1 ((k : ℝ) * (t : ℝ) / (X ω + 1) ^ ((1 : ℝ) / k)) :=
              mul_le_mul (mul_le_mul hehalf hμ2 (by positivity) (by linarith))
                hmin_ge (by positivity) (by positivity)
            _ ≤ A ω := hprog
        dsimp only [x] at hstep1 ⊢
        linarith
      have he1 : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1) := by
        rw [Real.exp_neg 1]; exact one_sub_inv_exp_ge_half
      nlinarith
    have hprob := pmfProb_le_exp_neg_of_mgf (pi p) X A hmgf' {ω | X ω < x} hE
    have hexp3 : Real.exp (-(3 * x)) ≤ 1 / 3 := by
      have h1 : Real.exp (-(3 * x)) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-3) ≤ 1 / 3 := by
        rw [Real.exp_neg, one_div]
        refine inv_anti₀ (by norm_num) ?_
        have h := Real.add_one_le_exp (3 : ℝ)
        linarith
      exact h1.trans h2
    exact hprob.trans hexp3
  have hcomp := pmfProb_compl (pi p) {ω | X ω < x}
  have hset : ({ω | X ω < x} : Set (HighTape n k t))ᶜ = {ω | x ≤ X ω} := by
    ext ω; simp [not_lt]
  rw [hset] at hcomp
  linarith

/-- **Equation `ub:eq:explicit-one-sample`** (`k-round-ub.tex:456`):
with `q = n` (`t = 1`), `E[|M|] ≥ μ / (2 + (μ + 1)^{1/k} / k)`. -/
theorem indep_nbr_greedy_explicit_one_sample {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : BipartiteGraph n) :
    let μ : ℝ := (maxMatchingSize G : ℝ)
    μ / (2 + (μ + 1) ^ ((1 : ℝ) / k) / (k : ℝ)) ≤
      (indepNbrGreedyHigh (k := k) hn le_rfl).expectedMatchingSize G := by
  dsimp only
  set μ : ℝ := (maxMatchingSize G : ℝ)
  have ht1 : n / n = 1 := Nat.div_self hn
  set p := fun _ : Fin (k * n) ↦ pi fun _ : Fin (n / n) ↦ uniformOfFintype (Equiv.Perm (Fin n))
  set X : HighTape n k (n / n) → ℝ :=
    runStepSum (highStepUpd hn G) (highStepVal hn G) (GreedyState.init n)
  set A : HighTape n k (n / n) → ℝ :=
    runStepComp p (highStepUpd hn G) (highStepVal hn G) (GreedyState.init n)
  have hX_eq : ∀ ω, X ω = ((highStateAt hn G ω (k * n) le_rfl).M.card : ℝ) :=
    highStepSum_eq_card hn G
  have hexp_eq : (indepNbrGreedyHigh (k := k) hn le_rfl).expectedMatchingSize G =
      pmfExpect (pi p) X := by
    rw [RandDemandAlg.expectedMatchingSize_eq, indepNbrGreedyHigh_dist]
    congr 1; funext ω
    rw [indepNbrGreedyHigh_alg, DetDemandAlg.eval_weakenBudget]
    have h0 : highStateAt hn G ω (0 * n) (by omega) = GreedyState.init n := by
      simpa using highStateAt_zero hn G ω (by omega)
    rw [← h0, highDetAlgCore_eval_eq_highStateAt hn G ω k 0 (Nat.zero_add k),
      validMatchingSize_eq_card (highStateAt_inv hn G ω (k * n) le_rfl).1, ← hX_eq ω]
  rw [hexp_eq]
  have hpw : ∀ ω, (k : ℝ) * (μ - 2 * X ω) / (μ + 1) ^ ((1 : ℝ) / k) ≤ A ω := by
    intro ω
    have hprog := (indep_nbr_progress_high hn hk (by omega : 1 ≤ n / n) G ω).2.1 ht1
    rw [← hX_eq ω] at hprog
    by_cases hμ2 : 0 ≤ μ - 2 * X ω
    · have hXleμ : X ω ≤ μ := by
        rw [hX_eq ω]
        dsimp only [μ]
        exact_mod_cast card_le_maxMatchingSize_of_isMatching
          (highStateAt_inv hn G ω (k * n) le_rfl).1
      have hpow_le : (X ω + 1) ^ ((1 : ℝ) / k) ≤ (μ + 1) ^ ((1 : ℝ) / k) :=
        Real.rpow_le_rpow (by rw [hX_eq ω]; positivity) (by linarith) (by positivity)
      have hdiv : (k : ℝ) * (μ - 2 * X ω) / (μ + 1) ^ ((1 : ℝ) / k) ≤
          (k : ℝ) * (μ - 2 * X ω) / (X ω + 1) ^ ((1 : ℝ) / k) :=
        div_le_div_of_nonneg_left (by positivity)
          (Real.rpow_pos_of_pos (by rw [hX_eq ω]; positivity) _) hpow_le
      rw [max_eq_left hμ2] at hprog
      exact hdiv.trans hprog
    · push Not at hμ2
      have hAnn : 0 ≤ A ω := by
        dsimp only [A]
        rw [highStepComp_eq_sum]
        refine Finset.sum_nonneg fun j _ ↦ pmfExpect_nonneg _ fun πs ↦ ?_
        rcases highStepVal_zero_or_one hn G j (highStateAt hn G ω j.1 j.isLt.le) πs with h0 | h1 <;>
          linarith
      have hneg : (k : ℝ) * (μ - 2 * X ω) / (μ + 1) ^ ((1 : ℝ) / k) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hμ2.le)
          (by positivity)
      exact hneg.trans hAnn
  have hA_eq := pmfExpect_runStepSum_eq_comp p (highStepUpd hn G) (highStepVal hn G)
    (GreedyState.init n)
  have hmono := pmfExpect_mono (pi p) hpw
  set C : ℝ := (k : ℝ) / (μ + 1) ^ ((1 : ℝ) / k)
  have hCpos : 0 < C := by positivity
  have hlin : pmfExpect (pi p) (fun ω ↦ (k : ℝ) * (μ - 2 * X ω) / (μ + 1) ^ ((1 : ℝ) / k)) =
      C * μ - 2 * C * pmfExpect (pi p) X := by
    have hfun : (fun ω ↦ (k : ℝ) * (μ - 2 * X ω) / (μ + 1) ^ ((1 : ℝ) / k)) =
        (fun ω ↦ C * μ + (-2 * C) * X ω) := by
      funext ω; dsimp only [C]; ring
    rw [hfun, pmfExpect_add, pmfExpect_const, pmfExpect_smul]
    ring
  rw [hlin, ← hA_eq] at hmono
  have hden_pos : 0 < 2 + (μ + 1) ^ ((1 : ℝ) / k) / (k : ℝ) := by positivity
  rw [div_le_iff₀ hden_pos]
  have hCinv : (μ + 1) ^ ((1 : ℝ) / k) / (k : ℝ) = C⁻¹ := by
    dsimp only [C]; rw [inv_div]
  rw [hCinv]
  have hmul := mul_le_mul_of_nonneg_left (show C * μ ≤ (1 + 2 * C) * pmfExpect (pi p) X by linarith)
    (inv_nonneg.mpr hCpos.le)
  have hL : C⁻¹ * (C * μ) = μ := by field_simp
  have hR : C⁻¹ * ((1 + 2 * C) * pmfExpect (pi p) X) =
      pmfExpect (pi p) X * (2 + C⁻¹) := by field_simp; ring
  linarith

end MainTheorem

/-! ### Theorem `ub:thm:constant-approximation` and Corollary `ub:cor:vertex-cover` -/

section ConstantApproximation

/-- Helper: if `k ≥ 1` and `n ≥ 1`, whenever `2 * |M| < μ` after `k` rounds of one-sample greedy,
every round added at least one edge, so `|M| ≥ k`. -/
theorem highStateAt_card_ge_rounds_of_lt_half_opt {n k : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : HighTape n k 1)
    (hlt : 2 * (highStateAt hn G ω (k * n) le_rfl).M.card < maxMatchingSize G) :
    k ≤ (highStateAt hn G ω (k * n) le_rfl).M.card := by
  have hind : ∀ (r : ℕ) (hr : r ≤ k),
      r ≤ (highStateAt hn G ω (r * n) (Nat.mul_le_mul_right n hr)).M.card := by
    intro r
    induction r with
    | zero => intro _; omega
    | succ r ih =>
      intro hr
      have hrk : r ≤ k := Nat.le_of_succ_le hr
      have hprev := ih hrk
      have hrn : r * n ≤ k * n := Nat.mul_le_mul_right n hrk
      have hr1n : (r + 1) * n ≤ k * n := Nat.mul_le_mul_right n hr
      have hrn_le : r * n ≤ (r + 1) * n := Nat.mul_le_mul_right n (Nat.le_succ r)
      by_contra hnot
      push Not at hnot
      have hcard_eq : (highStateAt hn G ω ((r + 1) * n) hr1n).M.card =
          (highStateAt hn G ω (r * n) hrn).M.card := by
        have hmono := highStateAt_M_mono hn G ω hrn hr1n hrn_le
        omega
      obtain ⟨Mstar, hMstar, hMstar_card⟩ := exists_isMaxMatching G
      have hinvR1 := highStateAt_inv hn G ω ((r + 1) * n) hr1n
      have hsurv := card_surviving_opt_edges hinvR1.1 hMstar.1
      rw [hMstar_card] at hsurv
      have hle_fin := highStateAt_M_mono hn G ω hr1n le_rfl hr1n
      have hsurv_pos : 0 < (Mstar.filter fun e ↦
          e.1 ∉ (highStateAt hn G ω ((r + 1) * n) hr1n).M.image Prod.fst ∧
          e.2 ∉ (highStateAt hn G ω ((r + 1) * n) hr1n).M.image Prod.snd).card := by
        omega
      obtain ⟨⟨u, v⟩, huv_f⟩ := Finset.card_pos.mp hsurv_pos
      simp only [Finset.mem_filter] at huv_f
      have huv : G (u, v) = true := hMstar.1.1 (u, v) huv_f.1
      have hu_end : u ∈ (highStateAt hn G ω ((r + 1) * n) hr1n).L := by
        rw [hinvR1.2.1, Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, huv_f.2.1⟩
      have hv_end : v ∈ (highStateAt hn G ω ((r + 1) * n) hr1n).R := by
        rw [hinvR1.2.2.1, Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, huv_f.2.2⟩
      have hj_lt : r * n + u.1 < (r + 1) * n := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left u.isLt (r * n)
      have hj_le : r * n + u.1 ≤ k * n := le_trans hj_lt.le hr1n
      have hj1_le : r * n + u.1 + 1 ≤ k * n := le_trans hj_lt hr1n
      -- Since `|M|` did not change in round `r`, `R` is unchanged across round `r`.
      have hR_eq : (highStateAt hn G ω (r * n + u.1) hj_le).R =
          (highStateAt hn G ω (r * n) hrn).R := by
        refine Finset.eq_of_subset_of_card_le
          (highStateAt_R_anti hn G ω hrn hj_le (Nat.le_add_right _ _)) ?_
        have hc1 := (highStateAt_card_add_M hn G ω hrn).2
        have hc2 := (highStateAt_card_add_M hn G ω hr1n).2
        have hRle := Finset.card_le_card (highStateAt_R_anti hn G ω hj_le hr1n hj_lt.le)
        omega
      have hRs_eq : (highStateAt hn G ω (r * n + u.1) hj_le).Rstart =
          (highStateAt hn G ω (r * n + u.1) hj_le).R := by
        rw [highStateAt_Rstart_eq hn G ω ⟨r, by omega⟩ u, hR_eq]
      have hv_ru : v ∈ (highStateAt hn G ω (r * n + u.1) hj_le).R :=
        highStateAt_R_anti hn G ω hj_le hr1n hj_lt.le hv_end
      have hu_ru : u ∈ (highStateAt hn G ω (r * n + u.1) hj_le).L :=
        highStateAt_L_anti hn G ω hj_le hr1n hj_lt.le hu_end
      -- Step `r * n + u.1` adds an edge, contradicting `hcard_eq`!
      have hinc : (highStateAt hn G ω (r * n + u.1) hj_le).M.card + 1 =
          (highStateAt hn G ω (r * n + u.1 + 1) hj1_le).M.card := by
        set j := r * n + u.1
        set st := highStateAt hn G ω j hj_le
        have hmod : (⟨j % n, Nat.mod_lt j hn⟩ : Fin n) = u := by
          ext; simp [j, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
        have hne : (leftNeighborsIn G st.Rstart u).Nonempty :=
          ⟨v, mem_leftNeighborsIn.mpr ⟨by rw [hRs_eq]; exact hv_ru, huv⟩⟩
        have hfa : (firstAvail st.R (fun i ↦ sampleNbr G st.Rstart ⟨j % n, Nat.mod_lt j hn⟩
            (ω ⟨j, hj1_le⟩ i))).isSome := by
          rw [hmod, firstAvail_isSome_iff]
          cases hsn : sampleNbr G st.Rstart u (ω ⟨j, hj1_le⟩ ⟨0, Nat.zero_lt_one⟩) with
          | none =>
            rw [sampleNbr_eq_none_iff] at hsn; exact absurd hsn hne.ne_empty
          | some w =>
            have hwRs := ((sampleNbr_eq_some_iff G st.Rstart u w _).mp hsn).1
            exact ⟨⟨0, Nat.zero_lt_one⟩, w, by rw [← hRs_eq]; exact (mem_leftNeighborsIn.mp hwRs).1,
              hsn⟩
        cases hfa_eq : firstAvail st.R (fun i ↦ sampleNbr G st.Rstart ⟨j % n, Nat.mod_lt j hn⟩
            (ω ⟨j, hj1_le⟩ i)) with
        | none => simp [hfa_eq] at hfa
        | some w =>
          have hnotmem : (u, w) ∉ st.M := by
            intro hm
            have hinv_j := highStateAt_inv hn G ω j hj_le
            have huM : u ∈ st.M.image Prod.fst := Finset.mem_image.mpr ⟨(u, w), hm, rfl⟩
            rw [hinv_j.2.1, Finset.mem_sdiff] at hu_ru
            exact hu_ru.2 huM
          rw [highStateAt_succ, highStepUpd_eq]
          dsimp only
          have huL' : (⟨j % n, Nat.mod_lt j hn⟩ : Fin n) ∈ st.L := by rw [hmod]; exact hu_ru
          have hM_end : ∀ s : GreedyState n,
              (if j % n + 1 = n then { s with Rstart := s.R } else s).M = s.M := by
            intro s; split_ifs <;> rfl
          rw [hM_end]
          change st.M.card + 1 =
            (if (⟨j % n, Nat.mod_lt j hn⟩ : Fin n) ∈ st.L then
              match firstAvail st.R (fun i ↦ sampleNbr G st.Rstart ⟨j % n, Nat.mod_lt j hn⟩
                  (ω ⟨j, hj1_le⟩ i)) with
              | some v => GreedyState.mk (insert (⟨j % n, Nat.mod_lt j hn⟩, v) st.M)
                  (st.L.erase ⟨j % n, Nat.mod_lt j hn⟩) (st.R.erase v) st.Rstart
              | none => st
            else st).M.card
          rw [hmod] at hfa_eq
          simp only [hmod, hu_ru, ↓reduceIte, hfa_eq, Finset.card_insert_of_notMem hnotmem]
      have h1 := highStateAt_M_mono hn G ω hrn hj_le (Nat.le_add_right _ _)
      have h2 := highStateAt_M_mono hn G ω hj1_le hr1n hj_lt
      omega
  exact hind k le_rfl

/-- Asymptotic helper: for `k = ⌈2 log n / log log n⌉` and `M ≥ 0`, for all large `n`,
`1 ≤ k`, `k / (n + 1)^{1/k} ≥ M`, `k² ≥ M log n`, `((2 + M) k + 1)^{1/k} ≤ 2`, and
`k² ≥ M (n + 1)^{1/k} log n`. -/
theorem log_div_loglog_asymptotics {M : ℝ} (hM : 0 ≤ M) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let k := ⌈2 * Real.log n / Real.log (Real.log n)⌉₊
      1 ≤ k ∧
        M ≤ (k : ℝ) / ((n : ℝ) + 1) ^ ((1 : ℝ) / k) ∧
        M * Real.log n ≤ (k : ℝ) ^ 2 ∧
        ((2 + M) * (k : ℝ) + 1) ^ ((1 : ℝ) / k) ≤ 2 ∧
        M * ((n : ℝ) + 1) ^ ((1 : ℝ) / k) * Real.log n ≤ (k : ℝ) ^ 2 := by
  set B : ℝ := max (max M 1) 4
  set T : ℝ := Real.exp (36 * B ^ 2)
  refine ⟨⌈Real.exp (max T 16)⌉₊ + 4, fun n hn ↦ ?_⟩
  have hB1 : 1 ≤ B := le_trans (le_max_right M 1) (le_max_left _ 4)
  have hB4 : 4 ≤ B := le_max_right _ 4
  have hBM : M ≤ B := le_trans (le_max_left M 1) (le_max_left _ 4)
  have hn_ge_exp : Real.exp (max T 16) ≤ (n : ℝ) := by
    have h1 : (⌈Real.exp (max T 16)⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : ⌈Real.exp (max T 16)⌉₊ ≤ n)
    exact (Nat.le_ceil _).trans h1
  have hlogn_ge : max T 16 ≤ Real.log n := by
    rw [← Real.log_exp (max T 16)]
    exact Real.log_le_log (Real.exp_pos _) hn_ge_exp
  have hlogn_ge_T : T ≤ Real.log n := le_trans (le_max_left _ _) hlogn_ge
  have hlogn_ge_16 : 16 ≤ Real.log n := le_trans (le_max_right _ _) hlogn_ge
  have hloglog_ge36 : 36 * B ^ 2 ≤ Real.log (Real.log n) := by
    rw [← Real.log_exp (36 * B ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hlogn_ge_T
  have hloglog_ge : 16 * B ^ 2 ≤ Real.log (Real.log n) := by nlinarith
  have hloglog_pos : 0 < Real.log (Real.log n) := by nlinarith
  have hloglog_le_sqrt : Real.log (Real.log n) ≤ 2 * Real.sqrt (Real.log n) := by
    have hsq : Real.log n = Real.sqrt (Real.log n) ^ 2 := (Real.sq_sqrt (by linarith)).symm
    have hsqrt_pos : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr (by linarith)
    have h1 : Real.log (Real.sqrt (Real.log n)) ≤ Real.sqrt (Real.log n) := by
      have := Real.log_le_sub_one_of_pos hsqrt_pos; linarith
    calc
      Real.log (Real.log n) = Real.log (Real.sqrt (Real.log n) ^ 2) := by rw [← hsq]
      _ = 2 * Real.log (Real.sqrt (Real.log n)) := by rw [Real.log_pow]; ring
      _ ≤ 2 * Real.sqrt (Real.log n) := by linarith
  have hloglog_le_fourth : Real.log (Real.log n) ≤ 4 * (Real.log n) ^ ((1 : ℝ) / 4) := by
    set u := (Real.log n) ^ ((1 : ℝ) / 4)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos (by linarith) _
    have hu4 : u ^ 4 = Real.log n := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have hlu : Real.log u ≤ u := by have := Real.log_le_sub_one_of_pos hu_pos; linarith
    calc
      Real.log (Real.log n) = Real.log (u ^ 4) := by rw [hu4]
      _ = 4 * Real.log u := by rw [Real.log_pow]; ring
      _ ≤ 4 * u := by linarith
  have hloglog_le_sixth : Real.log (Real.log n) ≤ 6 * (Real.log n) ^ ((1 : ℝ) / 6) := by
    set u := (Real.log n) ^ ((1 : ℝ) / 6)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos (by linarith) _
    have hu6 : u ^ 6 = Real.log n := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have hlu : Real.log u ≤ u := by have := Real.log_le_sub_one_of_pos hu_pos; linarith
    calc
      Real.log (Real.log n) = Real.log (u ^ 6) := by rw [hu6]
      _ = 6 * Real.log u := by rw [Real.log_pow]; ring
      _ ≤ 6 * u := by linarith
  set k := ⌈2 * Real.log n / Real.log (Real.log n)⌉₊
  have hk_ge_real : 2 * Real.log n / Real.log (Real.log n) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_ge_sqrt : Real.sqrt (Real.log n) ≤ (k : ℝ) := by
    have h1 : Real.sqrt (Real.log n) ≤ 2 * Real.log n / Real.log (Real.log n) := by
      rw [le_div_iff₀ hloglog_pos]
      have hsq : Real.sqrt (Real.log n) * Real.sqrt (Real.log n) = Real.log n :=
        Real.mul_self_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg (Real.log n)]
    exact h1.trans hk_ge_real
  have hk1 : 1 ≤ k := by
    have h4 : (4 : ℝ) ≤ (k : ℝ) := by
      have : (4 : ℝ) ≤ Real.sqrt (Real.log n) := by
        rw [show (4 : ℝ) = Real.sqrt 16 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hlogn_ge_16
      linarith
    exact_mod_cast (show (1 : ℝ) ≤ (k : ℝ) by linarith)
  have hn1_pow : ((n : ℝ) + 1) ^ ((1 : ℝ) / k) ≤ 2 * Real.sqrt (Real.log n) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hlog_n1 : Real.log ((n : ℝ) + 1) ≤ Real.log n + Real.log 2 := by
      rw [← Real.log_mul hn_pos.ne' (by norm_num)]
      exact Real.log_le_log (by positivity) (by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        linarith)
    have hlogn_div_k : Real.log n / (k : ℝ) ≤ (1 / 2 : ℝ) * Real.log (Real.log n) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))]
      have := (div_le_iff₀ hloglog_pos).mp hk_ge_real
      linarith
    have hlog2_div_k : Real.log 2 / (k : ℝ) ≤ Real.log 2 :=
      div_le_self (Real.log_nonneg (by norm_num)) (by exact_mod_cast hk1)
    have hlog_pow : Real.log (((n : ℝ) + 1) ^ ((1 : ℝ) / k)) ≤
        Real.log (2 * Real.sqrt (Real.log n)) := by
      rw [Real.log_rpow (by positivity), Real.log_mul (by norm_num)
        (Real.sqrt_pos.mpr (by linarith)).ne', Real.log_sqrt (by linarith)]
      have h1 : (1 : ℝ) / k * Real.log ((n : ℝ) + 1) = Real.log ((n : ℝ) + 1) / k := by ring
      rw [h1]
      have h2 : Real.log ((n : ℝ) + 1) / k ≤ Real.log n / k + Real.log 2 / k := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right hlog_n1 (by positivity)
      linarith
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos (by positivity) _)
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith)))).mp hlog_pow
  have h4B4_le_logn : (4 * B) ^ 4 ≤ Real.log n := by
    have hlog4B : Real.log (4 * B) ≤ 4 * B := by
      have := Real.log_le_sub_one_of_pos (show 0 < 4 * B by positivity); linarith
    have hlog_le : Real.log ((4 * B) ^ 4) ≤ Real.log (Real.log n) := by
      rw [Real.log_pow]
      push_cast
      have : (4 : ℝ) * Real.log (4 * B) ≤ 16 * B ^ 2 := by nlinarith
      linarith
    exact (Real.log_le_log_iff (by positivity) (by linarith)).mp hlog_le
  have h4B_le_fourth : 4 * B ≤ (Real.log n) ^ ((1 : ℝ) / 4) := by
    have := Real.rpow_le_rpow (by positivity) h4B4_le_logn (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (4 * B) 4, ← Real.rpow_mul (by positivity)] at this
    simpa using this
  have h18B_le_sixth : 18 * B ≤ (Real.log n) ^ ((1 : ℝ) / 6) := by
    have h18B6 : (18 * B) ^ 6 ≤ Real.log n := by
      have hlog18B : Real.log (18 * B) ≤ 18 * B := by
        have := Real.log_le_sub_one_of_pos (show 0 < 18 * B by positivity); linarith
      have hlog_le : Real.log ((18 * B) ^ 6) ≤ Real.log (Real.log n) := by
        rw [Real.log_pow]
        push_cast
        have : (6 : ℝ) * Real.log (18 * B) ≤ 36 * B ^ 2 := by nlinarith
        linarith
      exact (Real.log_le_log_iff (by positivity) (by linarith)).mp hlog_le
    have := Real.rpow_le_rpow (by positivity) h18B6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast (18 * B) 6, ← Real.rpow_mul (by positivity)] at this
    simpa using this
  have hk_div_n1 : B ≤ (k : ℝ) / ((n : ℝ) + 1) ^ ((1 : ℝ) / k) := by
    have hsqrt_eq : Real.sqrt (Real.log n) = (Real.log n) ^ ((1 : ℝ) / 4) *
        (Real.log n) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]; norm_num
    have h1 : B * (2 * Real.sqrt (Real.log n)) ≤ 2 * Real.log n / Real.log (Real.log n) := by
      rw [le_div_iff₀ hloglog_pos]
      have hsq : Real.sqrt (Real.log n) * Real.sqrt (Real.log n) = Real.log n :=
        Real.mul_self_sqrt (by linarith)
      have hprod : 4 * B * (Real.log n) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (Real.log n) := by
        rw [hsqrt_eq]
        exact mul_le_mul_of_nonneg_right h4B_le_fourth (by positivity)
      calc
        B * (2 * Real.sqrt (Real.log n)) * Real.log (Real.log n)
            ≤ B * (2 * Real.sqrt (Real.log n)) * (4 * (Real.log n) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hloglog_le_fourth (by positivity)
        _ = 2 * Real.sqrt (Real.log n) * (4 * B * (Real.log n) ^ ((1 : ℝ) / 4)) := by ring
        _ ≤ 2 * Real.sqrt (Real.log n) * Real.sqrt (Real.log n) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = 2 * Real.log n := by rw [mul_assoc, hsq]
    have h2 : B * (2 * Real.sqrt (Real.log n)) ≤ (k : ℝ) := h1.trans hk_ge_real
    have h3 : B * ((n : ℝ) + 1) ^ ((1 : ℝ) / k) ≤ (k : ℝ) :=
      (mul_le_mul_of_nonneg_left hn1_pow (by positivity)).trans h2
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mpr h3
  have hk2_n1_ge : M * ((n : ℝ) + 1) ^ ((1 : ℝ) / k) * Real.log n ≤ (k : ℝ) ^ 2 := by
    have h1 : (2 * Real.log n / Real.log (Real.log n)) ^ 2 ≤ (k : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hk_ge_real 2
    have h2 : B * (2 * Real.sqrt (Real.log n)) * Real.log n ≤
        (2 * Real.log n / Real.log (Real.log n)) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have hsq1 : Real.log (Real.log n) ^ 2 ≤ 36 * (Real.log n) ^ ((1 : ℝ) / 3) := by
        have h := pow_le_pow_left₀ hloglog_pos.le hloglog_le_sixth 2
        have hu2 : ((Real.log n) ^ ((1 : ℝ) / 6)) ^ 2 = (Real.log n) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          norm_num
        calc
          Real.log (Real.log n) ^ 2 ≤ (6 * (Real.log n) ^ ((1 : ℝ) / 6)) ^ 2 := h
          _ = 36 * ((Real.log n) ^ ((1 : ℝ) / 6)) ^ 2 := by ring
          _ = 36 * (Real.log n) ^ ((1 : ℝ) / 3) := by rw [hu2]
      have h72 : 72 * B * (Real.sqrt (Real.log n) * (Real.log n) ^ ((1 : ℝ) / 3)) ≤
          4 * Real.log n := by
        have hpow_prod : (Real.log n) ^ ((1 : ℝ) / 6) *
            (Real.sqrt (Real.log n) * (Real.log n) ^ ((1 : ℝ) / 3)) = Real.log n := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
          norm_num
        have hmul := mul_le_mul_of_nonneg_right h18B_le_sixth
          (show 0 ≤ Real.sqrt (Real.log n) * (Real.log n) ^ ((1 : ℝ) / 3) by positivity)
        linarith
      calc
        B * (2 * Real.sqrt (Real.log n)) * Real.log n * Real.log (Real.log n) ^ 2
            ≤ B * (2 * Real.sqrt (Real.log n)) * Real.log n *
                (36 * (Real.log n) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hsq1 (by positivity)
        _ = (72 * B * (Real.sqrt (Real.log n) * (Real.log n) ^ ((1 : ℝ) / 3))) * Real.log n := by
          ring
        _ ≤ (4 * Real.log n) * Real.log n :=
          mul_le_mul_of_nonneg_right h72 (by linarith)
        _ = (2 * Real.log n) ^ 2 := by ring
    have h3 : M * ((n : ℝ) + 1) ^ ((1 : ℝ) / k) * Real.log n ≤
        B * (2 * Real.sqrt (Real.log n)) * Real.log n := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      exact mul_le_mul hBM hn1_pow (Real.rpow_nonneg (by positivity) _) (by positivity)
    linarith
  have hk2_ge : M * Real.log n ≤ (k : ℝ) ^ 2 := by
    have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / k) :=
      rpow_inv_nat_ge_one (by linarith) k
    have h1 : M * Real.log n ≤ M * ((n : ℝ) + 1) ^ ((1 : ℝ) / k) * Real.log n := by
      have hmul := mul_le_mul_of_nonneg_left hge1 hM
      have hmul2 := mul_le_mul_of_nonneg_right hmul (show 0 ≤ Real.log n by linarith)
      linarith
    exact h1.trans hk2_n1_ge
  have hpow2 : ((2 + M) * (k : ℝ) + 1) ^ ((1 : ℝ) / k) ≤ 2 := by
    have hk_ge_16B2 : 16 * B ^ 2 ≤ (k : ℝ) := by
      have hsqrt_ge : 16 * B ^ 2 ≤ Real.sqrt (Real.log n) := by
        have h := pow_le_pow_left₀ (by positivity) h4B_le_fourth 2
        have hu2 : ((Real.log n) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (Real.log n) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          norm_num
        rw [hu2] at h; nlinarith
      exact hsqrt_ge.trans hk_ge_sqrt
    have hbase_le : (2 + M) * (k : ℝ) + 1 ≤ (k : ℝ) ^ 2 := by
      have h3M : 3 + M ≤ (k : ℝ) := by nlinarith [hB4, hBM, hk_ge_16B2]
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      calc
        (2 + M) * (k : ℝ) + 1 ≤ (2 + M) * (k : ℝ) + (k : ℝ) := by linarith
        _ = (3 + M) * (k : ℝ) := by ring
        _ ≤ (k : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right h3M (by linarith)
        _ = (k : ℝ) ^ 2 := by ring
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have he3 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hexp : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2)]
      rw [← Real.log_exp (1 / 2)]
      exact Real.log_le_log (Real.exp_pos _) hexp
    have hlog_k2 : Real.log ((k : ℝ) ^ 2) ≤ (k : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
      push_cast
      have hkpos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hlk : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
        have hsq : (k : ℝ) = Real.sqrt (k : ℝ) ^ 2 := (Real.sq_sqrt hkpos_r.le).symm
        have h1 : Real.log (Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) := by
          have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hkpos_r); linarith
        calc
          Real.log (k : ℝ) = Real.log (Real.sqrt (k : ℝ) ^ 2) := by rw [← hsq]
          _ = 2 * Real.log (Real.sqrt (k : ℝ)) := by rw [Real.log_pow]; push_cast; ring
          _ ≤ 2 * Real.sqrt (k : ℝ) := by linarith
      have hsqrt_k : 8 * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
        have h64 : (64 : ℝ) ≤ (k : ℝ) := by nlinarith [hB4, hk_ge_16B2]
        have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
          Real.mul_self_sqrt hkpos_r.le
        have h8 : (8 : ℝ) ≤ Real.sqrt (k : ℝ) := by
          rw [show (8 : ℝ) = Real.sqrt 64 by
            rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt h64
        calc
          8 * Real.sqrt (k : ℝ) ≤ Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
            mul_le_mul_of_nonneg_right h8 (Real.sqrt_nonneg _)
          _ = (k : ℝ) := hsq
      have h4 : (2 : ℝ) * Real.log (k : ℝ) ≤ (1 / 2 : ℝ) * (k : ℝ) := by linarith
      have h5 : (1 / 2 : ℝ) * (k : ℝ) ≤ (k : ℝ) * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left hlog2 hkpos_r.le
        linarith
      linarith
    have hlog_pos : 0 < (2 + M) * (k : ℝ) + 1 := by positivity
    have hlog_rpow : Real.log (((2 + M) * (k : ℝ) + 1) ^ ((1 : ℝ) / k)) ≤ Real.log 2 := by
      rw [Real.log_rpow hlog_pos]
      have h1 : Real.log ((2 + M) * (k : ℝ) + 1) ≤ Real.log ((k : ℝ) ^ 2) :=
        Real.log_le_log hlog_pos hbase_le
      have h2 : Real.log ((2 + M) * (k : ℝ) + 1) ≤ (k : ℝ) * Real.log 2 := h1.trans hlog_k2
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1 : ℝ) / k by positivity)
      have hR : (1 : ℝ) / k * ((k : ℝ) * Real.log 2) = Real.log 2 := by
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        field_simp
      linarith
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hlog_pos _) (by norm_num)).mp hlog_rpow
  refine ⟨hk1, le_trans hBM hk_div_n1, hk2_ge, hpow2, hk2_n1_ge⟩

/-- Helper: `y ↦ y / (y + 1)^{1/k}` is monotone increasing for `y > 0` and `k ≥ 1`. -/
theorem div_add_one_rpow_mono {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a / (a + 1) ^ ((1 : ℝ) / k) ≤ b / (b + 1) ^ ((1 : ℝ) / k) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)]
  have hfrac : (b + 1) / (a + 1) ≤ b / a := by
    rw [div_le_div_iff₀ (by linarith) ha]; nlinarith
  have hba1 : 1 ≤ b / a := (one_le_div ha).mpr hab
  have hrpow : ((b + 1) / (a + 1)) ^ ((1 : ℝ) / k) ≤ b / a :=
    (Real.rpow_le_rpow (by positivity) hfrac (by positivity)).trans
      (rpow_inv_nat_le_self hba1 hk)
  rw [Real.div_rpow (by linarith) (by linarith),
    div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _) ha] at hrpow
  linarith

end ConstantApproximation

end Papers.arxiv_2610_18777
