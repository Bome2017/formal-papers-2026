module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleonora Agostinelli, Keith L. Chambers,
   Helen M. Byrne, Mohit P. Dalwadi, "A multiscale discrete-to-continuum framework for
   structured population models", arXiv:2603.15217 (v3), https://arxiv.org/abs/2603.15217.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2603_15217.ParadigmProblem

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 2 (Part II): Exact Discrete Steady State, Decay Rates & Asymptotic Matching

This module formalizes the second half of Section 2 ("A paradigm problem") of `arXiv:2603.15217v3`
(Agostinelli, Chambers, Byrne, and Dalwadi, 2026):

1. **Exact discrete steady state and decay-rate non-equivalence**: the closed-form discrete steady
   state `paradigmDiscreteSteady` with ratio `paradigmRatio a b = (2 * b - a) / (2 * b + a)`,
   verification of its boundary conditions, three-term difference equation, and uniqueness
   (`paradigmDiscreteSteady_solves`, `paradigmField_paradigmDiscreteSteady_eq_zero`), its
   exponential form for `2 * b > a` (`paradigmDiscreteSteady_exp_form`), the strict decay-rate
   inequality `a / b < Real.log ((2 * b + a) / (2 * b - a))` (`paradigm_decay_rate_strict_gt`)
   showing non-equivalence as `ε → 0⁺` (`paradigm_decay_rates_not_asymptotic`) versus recovery in
   the vanishing-advection limit `a → 0⁺` (`paradigm_decay_rate_ratio_tendsto_one`), and
   oscillatory sign alternation when `2 * b < a` (`paradigm_oscillatory_when_advection_dominates`).
2. **Inner boundary-layer rescaling and matched asymptotic composite solution**: the inner
   coordinate derivative identity `paradigm_inner_rescaling_identity` showing all derivative orders
   enter at `O(ε⁻¹)` in the boundary layer, the constant outer transport solution
   `paradigm_outer_transport_const`, general discrete inner solution and asymptotic matching as
   `n → ∞` (`paradigm_inner_general_solution_and_matching`), and the uniform error estimate for
   `paradigmComposite` (`paradigmComposite_sub_discreteSteady_le`).

## Main declarations

* `Papers.«arxiv-2603.15217».paradigmRatio`, `Papers.«arxiv-2603.15217».paradigmRatio_def`,
  `Papers.«arxiv-2603.15217».abs_paradigmRatio_lt_one`,
  `Papers.«arxiv-2603.15217».paradigmRatio_pos_of_lt`,
  `Papers.«arxiv-2603.15217».paradigmRatio_neg_of_gt`,
  `Papers.«arxiv-2603.15217».paradigmDiscreteSteady`,
  `Papers.«arxiv-2603.15217».paradigmDiscreteSteady_solves`,
  `Papers.«arxiv-2603.15217».paradigmField_paradigmDiscreteSteady_eq_zero`,
  `Papers.«arxiv-2603.15217».paradigmDiscreteSteady_exp_form`,
  `Papers.«arxiv-2603.15217».paradigm_decay_rate_strict_gt`,
  `Papers.«arxiv-2603.15217».paradigm_decay_rates_not_asymptotic`,
  `Papers.«arxiv-2603.15217».paradigm_decay_rate_ratio_tendsto_one`,
  `Papers.«arxiv-2603.15217».paradigm_oscillatory_when_advection_dominates`.
* `Papers.«arxiv-2603.15217».paradigm_inner_rescaling_identity`,
  `Papers.«arxiv-2603.15217».paradigm_outer_transport_const`,
  `Papers.«arxiv-2603.15217».paradigmComposite`,
  `Papers.«arxiv-2603.15217».paradigmComposite_sub_discreteSteady_le`,
  `Papers.«arxiv-2603.15217».paradigm_inner_general_solution_and_matching`.

## Source correspondence

* Section 2 ("A paradigm problem") of `arXiv:2603.15217v3`:
  - `\label{eq:toy problem discrete solution}`: `paradigmRatio`, `paradigmDiscreteSteady`,
    `paradigmDiscreteSteady_solves`, `paradigmField_paradigmDiscreteSteady_eq_zero`,
    `paradigmDiscreteSteady_exp_form`, `paradigm_decay_rate_strict_gt`,
    `paradigm_decay_rates_not_asymptotic`, `paradigm_decay_rate_ratio_tendsto_one`,
    `paradigm_oscillatory_when_advection_dominates`.
  - `\label{eq:toy ex outer problem}`–`\label{eq:toy ex inner solution}`:
    `paradigm_inner_rescaling_identity`, `paradigm_outer_transport_const`, `paradigmComposite`,
    `paradigmComposite_sub_discreteSteady_le`, `paradigm_inner_general_solution_and_matching`.
-/

public section

namespace Papers.arxiv_2603_15217

open Filter Function Metric Real Set
open scoped Nat NNReal Topology

noncomputable section

/-! ### 1. Exact Discrete Steady State & Decay-Rate Non-Equivalence -/

section DiscreteSteadyAndDecayRates

/-- Discrete decay ratio `(2 * b - a) / (2 * b + a)` governing the exact steady state of the
paradigm discrete advection-diffusion system. -/
def paradigmRatio (a b : ℝ) : ℝ := (2 * b - a) / (2 * b + a)

/-- Defining equality for `paradigmRatio`. -/
theorem paradigmRatio_def (a b : ℝ) : paradigmRatio a b = (2 * b - a) / (2 * b + a) := by rfl

/-- Negating both parameters leaves `paradigmRatio` invariant. -/
@[simp, grind =]
theorem paradigmRatio_neg (a b : ℝ) : paradigmRatio (-a) (-b) = paradigmRatio a b := by
  rw [paradigmRatio_def, paradigmRatio_def, ← neg_div_neg_eq]
  congr 1 <;> ring

/-- For all `a > 0` and `b > 0`, the discrete decay ratio satisfies `|paradigmRatio a b| < 1`. -/
theorem abs_paradigmRatio_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |paradigmRatio a b| < 1 := by
  rw [paradigmRatio_def]
  have hden : 0 < 2 * b + a := by linarith
  rw [abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
  constructor <;> linarith

/-- When `0 < a`, `0 < b`, and `a < 2 * b`, the discrete decay ratio lies strictly in `(0, 1)`. -/
theorem paradigmRatio_pos_of_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a < 2 * b) :
    0 < paradigmRatio a b ∧ paradigmRatio a b < 1 :=
  ⟨div_pos (sub_pos.mpr hab) (by linarith), (abs_lt.mp (abs_paradigmRatio_lt_one ha hb)).2⟩

/-- When `0 < a`, `0 < b`, and `2 * b < a`, the discrete decay ratio lies strictly in `(-1, 0)`. -/
theorem paradigmRatio_neg_of_gt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : 2 * b < a) :
    -1 < paradigmRatio a b ∧ paradigmRatio a b < 0 :=
  ⟨(abs_lt.mp (abs_paradigmRatio_lt_one ha hb)).1,
    div_neg_of_neg_of_pos (sub_neg.mpr hba) (by linarith)⟩

/-- Exact steady-state solution `x*_n` of the discrete paradigm advection-diffusion system on
`0, 1, ..., N`, handling both the degenerate critical case `2 * b = a` and the generic case
`2 * b ≠ a`. -/
def paradigmDiscreteSteady (N : ℕ) (a b : ℝ) (n : ℕ) : ℝ :=
  if 2 * b = a then (if n = 0 then 0 else 1)
  else (1 - paradigmRatio a b ^ n) / (1 - paradigmRatio a b ^ N)

/-- Defining equality for `paradigmDiscreteSteady`. -/
theorem paradigmDiscreteSteady_def (N : ℕ) (a b : ℝ) (n : ℕ) :
    paradigmDiscreteSteady N a b n =
      if 2 * b = a then (if n = 0 then 0 else 1)
      else (1 - paradigmRatio a b ^ n) / (1 - paradigmRatio a b ^ N) := by rfl

/-- Left Dirichlet boundary value `paradigmDiscreteSteady N a b 0 = 0`. -/
@[simp, grind =]
theorem paradigmDiscreteSteady_zero (N : ℕ) (a b : ℝ) :
    paradigmDiscreteSteady N a b 0 = 0 := by
  by_cases h : 2 * b = a <;> simp [paradigmDiscreteSteady_def, h]

/-- Right Dirichlet boundary value `paradigmDiscreteSteady N a b N = 1` for `N ≥ 1`, `a > 0`,
`b > 0`. -/
theorem paradigmDiscreteSteady_self {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    paradigmDiscreteSteady N a b N = 1 := by
  rw [paradigmDiscreteSteady_def]
  split_ifs with h h0
  · omega
  · rfl
  · have hpow_lt : |paradigmRatio a b ^ N| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg _) (abs_paradigmRatio_lt_one ha hb) (Nat.pos_iff_ne_zero.mp hN)
    have hne : 1 - paradigmRatio a b ^ N ≠ 0 :=
      sub_ne_zero.mpr (ne_of_lt (abs_lt.mp hpow_lt).2).symm
    exact div_self hne

private lemma discrete_recurrence_eq_geom_sum {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {y : ℕ → ℝ} (hy0 : y 0 = 0) {M : ℕ}
    (hrec : ∀ n : ℕ, n + 1 < M →
      (2 * b + a) * y (n + 2) - 4 * b * y (n + 1) + (2 * b - a) * y n = 0)
    {k : ℕ} (hk : k ≤ M) :
    y k = (y 1 / (1 - paradigmRatio a b)) * (1 - paradigmRatio a b ^ k) := by
  set r : ℝ := paradigmRatio a b
  have hden : 2 * b + a ≠ 0 := by linarith
  have hdiff : ∀ n : ℕ, n + 1 ≤ M → y (n + 1) - y n = r ^ n * y 1 := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [hy0]
    | succ n ih =>
      intro hn
      have hstep := hrec n hn
      have hrel : (2 * b + a) * (y (n + 2) - y (n + 1)) = (2 * b - a) * (y (n + 1) - y n) := by
        linarith
      have hdiv : y (n + 2) - y (n + 1) = r * (y (n + 1) - y n) := by
        simp only [r, paradigmRatio_def]
        field_simp
        linarith
      rw [hdiv, ih (Nat.le_of_succ_le hn), pow_succ']
      ring
  have hsum : y k = (∑ j ∈ Finset.range k, r ^ j) * y 1 := by
    have htel : y k - y 0 = ∑ j ∈ Finset.range k, (y (j + 1) - y j) :=
      (Finset.sum_range_sub y k).symm
    rw [hy0, sub_zero] at htel
    rw [htel, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact hdiff j (Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hk)
  have hr_ne_one : r ≠ 1 := fun heq ↦ by
    have hsub : 1 - r = (2 * a) / (2 * b + a) := by
      simp only [r, paradigmRatio_def]
      field_simp
      ring
    rw [heq, sub_self] at hsub
    exact (div_ne_zero (by linarith) hden) hsub.symm
  have hgeom : ∑ j ∈ Finset.range k, r ^ j = (1 - r ^ k) / (1 - r) := by
    rw [geom_sum_eq hr_ne_one k, ← neg_div_neg_eq, neg_sub, neg_sub]
  rw [hsum, hgeom]
  ring

private lemma geom_three_term_recurrence (a b : ℝ) (hb_den : 2 * b + a ≠ 0) (m : ℕ) :
    (2 * b + a) * paradigmRatio a b ^ (m + 2) - 4 * b * paradigmRatio a b ^ (m + 1) +
      (2 * b - a) * paradigmRatio a b ^ m = 0 := by
  set r : ℝ := paradigmRatio a b
  have hquad : (2 * b + a) * r ^ 2 - 4 * b * r + (2 * b - a) = 0 := by
    simp only [r, paradigmRatio_def]
    field_simp
    ring
  calc (2 * b + a) * r ^ (m + 2) - 4 * b * r ^ (m + 1) + (2 * b - a) * r ^ m
    _ = r ^ m * ((2 * b + a) * r ^ 2 - 4 * b * r + (2 * b - a)) := by ring
    _ = r ^ m * 0 := by rw [hquad]
    _ = 0 := mul_zero _

/-- Complete characterization and uniqueness of the exact discrete steady state
`paradigmDiscreteSteady`: for `N ≥ 1`, `a > 0`, `b > 0`, it satisfies the Dirichlet boundary
conditions at `0` and `N`, solves the homogeneous three-term recurrence at every `n ≥ 1`, and is
the unique function on `Fin (N + 1)` satisfying these boundary conditions and interior recurrence
equations. -/
theorem paradigmDiscreteSteady_solves {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    paradigmDiscreteSteady N a b 0 = 0 ∧
      paradigmDiscreteSteady N a b N = 1 ∧
      (∀ n : ℕ, 1 ≤ n →
        (2 * b + a) * paradigmDiscreteSteady N a b (n + 1) -
          4 * b * paradigmDiscreteSteady N a b n +
          (2 * b - a) * paradigmDiscreteSteady N a b (n - 1) = 0) ∧
      ∀ v : Fin (N + 1) → ℝ,
        v 0 = 0 →
        v (Fin.last N) = 1 →
        (∀ n : ℕ, (hn1 : 1 ≤ n) → (hnN : n < N) →
          (2 * b + a) * v ⟨n + 1, Nat.succ_lt_succ hnN⟩ -
            4 * b * v ⟨n, Nat.lt_succ_of_lt hnN⟩ +
            (2 * b - a) * v ⟨n - 1, Nat.lt_trans (Nat.pred_lt (Nat.pos_iff_ne_zero.mp hn1))
              (Nat.lt_succ_of_lt hnN)⟩ = 0) →
        ∀ n : Fin (N + 1), v n = paradigmDiscreteSteady N a b n.val := by
  have hrec : ∀ n : ℕ, 1 ≤ n →
      (2 * b + a) * paradigmDiscreteSteady N a b (n + 1) -
        4 * b * paradigmDiscreteSteady N a b n +
        (2 * b - a) * paradigmDiscreteSteady N a b (n - 1) = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    rw [Nat.add_sub_cancel, paradigmDiscreteSteady_def, paradigmDiscreteSteady_def,
      paradigmDiscreteSteady_def]
    by_cases h : 2 * b = a
    · simp only [ite_eq_left h]
      split_ifs <;> first | omega | linarith
    · simp only [ite_eq_right h]
      have hden : 2 * b + a ≠ 0 := by linarith
      set D : ℝ := 1 - paradigmRatio a b ^ N
      have hgeom := geom_three_term_recurrence a b hden m
      calc (2 * b + a) * ((1 - paradigmRatio a b ^ (m + 1 + 1)) / D) -
            4 * b * ((1 - paradigmRatio a b ^ (m + 1)) / D) +
            (2 * b - a) * ((1 - paradigmRatio a b ^ m) / D)
        _ = -((2 * b + a) * paradigmRatio a b ^ (m + 2) -
            4 * b * paradigmRatio a b ^ (m + 1) +
            (2 * b - a) * paradigmRatio a b ^ m) / D := by ring
        _ = -0 / D := by rw [hgeom]
        _ = 0 := by ring
  refine ⟨paradigmDiscreteSteady_zero N a b, paradigmDiscreteSteady_self hN ha hb, hrec, ?_⟩
  intro v hv0 hvN hvrec n
  let w : ℕ → ℝ := fun k ↦
    if hk : k ≤ N then v ⟨k, Nat.lt_succ_of_le hk⟩ - paradigmDiscreteSteady N a b k else 0
  have hw0 : w 0 = 0 := by
    have h0le : 0 ≤ N := Nat.zero_le N
    simp [w, h0le, hv0]
  have hwrec : ∀ m : ℕ, m + 1 < N →
      (2 * b + a) * w (m + 2) - 4 * b * w (m + 1) + (2 * b - a) * w m = 0 := by
    intro m hm
    have hm1 : m + 1 ≤ N := Nat.le_of_lt hm
    have hm2 : m + 2 ≤ N := hm
    have hm0 : m ≤ N := Nat.le_trans (Nat.le_succ m) hm1
    simp only [w, hm2, hm1, hm0, ↓reduceDIte]
    have hv_step := hvrec (m + 1) (Nat.succ_pos m) hm
    have hs_step := hrec (m + 1) (Nat.succ_pos m)
    simp only [Nat.add_sub_cancel] at hv_step hs_step
    calc (2 * b + a) * (v ⟨m + 2, Nat.succ_lt_succ hm⟩ - paradigmDiscreteSteady N a b (m + 2)) -
          4 * b * (v ⟨m + 1, Nat.lt_succ_of_lt hm⟩ - paradigmDiscreteSteady N a b (m + 1)) +
          (2 * b - a) * (v ⟨m, Nat.lt_trans (Nat.pred_lt (Nat.succ_ne_zero m))
            (Nat.lt_succ_of_lt hm)⟩ - paradigmDiscreteSteady N a b m)
      _ = ((2 * b + a) * v ⟨m + 2, Nat.succ_lt_succ hm⟩ -
            4 * b * v ⟨m + 1, Nat.lt_succ_of_lt hm⟩ +
            (2 * b - a) * v ⟨m, Nat.lt_trans (Nat.pred_lt (Nat.succ_ne_zero m))
              (Nat.lt_succ_of_lt hm)⟩) -
          ((2 * b + a) * paradigmDiscreteSteady N a b (m + 1 + 1) -
            4 * b * paradigmDiscreteSteady N a b (m + 1) +
            (2 * b - a) * paradigmDiscreteSteady N a b m) := by ring
      _ = 0 - 0 := by rw [hv_step, hs_step]
      _ = 0 := sub_zero 0
  have hwN : w N = 0 := by
    simp only [w, le_rfl, ↓reduceDIte]
    have hlast : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N := rfl
    rw [hlast, hvN, paradigmDiscreteSteady_self hN ha hb, sub_self]
  have hw_formula_N := discrete_recurrence_eq_geom_sum ha hb hw0 hwrec (le_rfl : N ≤ N)
  rw [hwN] at hw_formula_N
  have hpow_lt : |paradigmRatio a b ^ N| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) (abs_paradigmRatio_lt_one ha hb) (Nat.pos_iff_ne_zero.mp hN)
  have h1rN : 1 - paradigmRatio a b ^ N ≠ 0 :=
    sub_ne_zero.mpr (ne_of_lt (abs_lt.mp hpow_lt).2).symm
  have hcoeff : w 1 / (1 - paradigmRatio a b) = 0 :=
    (mul_eq_zero.mp hw_formula_N.symm).resolve_right h1rN
  have hn_le : n.val ≤ N := Nat.lt_succ_iff.mp n.isLt
  have hw_n := discrete_recurrence_eq_geom_sum ha hb hw0 hwrec hn_le
  rw [hcoeff, zero_mul] at hw_n
  simp only [w, hn_le, ↓reduceDIte, Fin.eta] at hw_n
  exact sub_eq_zero.mp hw_n

/-- The vector of discrete steady-state values `fun n ↦ paradigmDiscreteSteady N a b n.val` is an
equilibrium point of `paradigmField N a b` for `N ≥ 1`, `a > 0`, `b > 0`. -/
theorem paradigmField_paradigmDiscreteSteady_eq_zero {N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    paradigmField N a b
        (WithLp.toLp 2 fun n : Fin (N + 1) ↦ paradigmDiscreteSteady N a b n.val) = 0 := by
  have hrec := (paradigmDiscreteSteady_solves hN ha hb).2.2.1
  ext n
  simp only [PiLp.zero_apply]
  by_cases hn0 : n.val = 0
  · have hn_eq : n = 0 := Fin.ext hn0
    rw [hn_eq, paradigmField_zero]
  · by_cases hnN : n.val = N
    · have hn_eq : n = Fin.last N := Fin.ext hnN
      rw [hn_eq, paradigmField_last]
    · have hpos : 0 < n.val := Nat.pos_of_ne_zero hn0
      have hlt : n.val < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp n.isLt) hnN
      rw [paradigmField_interior a b _ hpos hlt]
      have hstep := hrec n.val hpos
      have hcomb :
          a * ((paradigmDiscreteSteady N a b (n.val + 1) -
              paradigmDiscreteSteady N a b (n.val - 1)) / 2) +
            b * (paradigmDiscreteSteady N a b (n.val + 1) -
              2 * paradigmDiscreteSteady N a b n.val +
              paradigmDiscreteSteady N a b (n.val - 1)) =
            ((2 * b + a) * paradigmDiscreteSteady N a b (n.val + 1) -
              4 * b * paradigmDiscreteSteady N a b n.val +
              (2 * b - a) * paradigmDiscreteSteady N a b (n.val - 1)) / 2 := by
        ring
      change (N : ℝ) * _ = 0
      rw [hcomb, hstep, zero_div, mul_zero]

/-- Exponential representation of the exact discrete steady state when `2 * b > a` (`0 < N`,
`ε = (N : ℝ)⁻¹`, `s = ε * n`): `paradigmDiscreteSteady N a b n` equals
`(1 - Real.exp (-s * Real.log ((2 * b + a) / (2 * b - a)) / ε)) /`
`(1 - Real.exp (-Real.log ((2 * b + a) / (2 * b - a)) / ε))`. -/
theorem paradigmDiscreteSteady_exp_form {N : ℕ} (hN : 0 < N) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a < 2 * b) (n : ℕ) {ε s : ℝ} (hε : ε = (N : ℝ)⁻¹)
    (hs : s = ε * n) :
    paradigmDiscreteSteady N a b n =
      (1 - Real.exp (-s * Real.log ((2 * b + a) / (2 * b - a)) / ε)) /
        (1 - Real.exp (-Real.log ((2 * b + a) / (2 * b - a)) / ε)) := by
  subst hε hs
  have h2ba : 2 * b ≠ a := ne_of_gt hab
  rw [paradigmDiscreteSteady_def, ite_eq_right h2ba]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hr_pos : 0 < paradigmRatio a b := (paradigmRatio_pos_of_lt ha hb hab).1
  have hinv_ratio : ((2 * b + a) / (2 * b - a))⁻¹ = paradigmRatio a b := by
    rw [paradigmRatio_def, inv_div]
  have hlog_eq : -Real.log ((2 * b + a) / (2 * b - a)) = Real.log (paradigmRatio a b) := by
    rw [← Real.log_inv, hinv_ratio]
  have hexp_n :
      Real.exp (-((N : ℝ)⁻¹ * (n : ℝ)) * Real.log ((2 * b + a) / (2 * b - a)) / (N : ℝ)⁻¹) =
        paradigmRatio a b ^ n := by
    have harg :
        -((N : ℝ)⁻¹ * (n : ℝ)) * Real.log ((2 * b + a) / (2 * b - a)) / (N : ℝ)⁻¹ =
          (n : ℝ) * Real.log (paradigmRatio a b) := by
      rw [← hlog_eq]
      field_simp
    rw [harg, Real.exp_nat_mul, Real.exp_log hr_pos]
  have hexp_N :
      Real.exp (-Real.log ((2 * b + a) / (2 * b - a)) / (N : ℝ)⁻¹) =
        paradigmRatio a b ^ N := by
    have harg :
        -Real.log ((2 * b + a) / (2 * b - a)) / (N : ℝ)⁻¹ =
          (N : ℝ) * Real.log (paradigmRatio a b) := by
      rw [← hlog_eq]
      field_simp
    rw [harg, Real.exp_nat_mul, Real.exp_log hr_pos]
  rw [hexp_n, hexp_N]

/-- Strict decay-rate inequality: for all `a > 0` and `b > 0` with `2 * b > a`, the discrete
boundary-layer exponential decay rate exceeds the second-order continuum decay rate:
`a / b < Real.log ((2 * b + a) / (2 * b - a))`. -/
theorem paradigm_decay_rate_strict_gt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a < 2 * b) :
    a / b < Real.log ((2 * b + a) / (2 * b - a)) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - Real.log (1 - x) - 2 * x
  have hg_cont : ContinuousOn g (Ico 0 1) := by
    intro x hx
    have h1p : 1 + x ≠ 0 := by linarith [hx.1]
    have h1m : 1 - x ≠ 0 := by linarith [hx.2]
    exact ((continuousAt_id.const_add 1).log h1p |>.sub
      ((continuousAt_const.sub continuousAt_id).log h1m) |>.sub
      (continuousAt_id.const_mul 2)).continuousWithinAt
  have hg_deriv : ∀ x ∈ Ioo 0 1, 0 < deriv g x := by
    intro x hx
    have h1p : 1 + x ≠ 0 := by linarith [hx.1]
    have h1m : 1 - x ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1p
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - x)) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).log h1m
    have hd3 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hdg : HasDerivAt g (1 / (1 + x) - -1 / (1 - x) - 2) x := (hd1.sub hd2).sub hd3
    rw [hdg.deriv]
    have hpos : 1 / (1 + x) - -1 / (1 - x) - 2 = 2 * x ^ 2 / ((1 + x) * (1 - x)) := by
      field_simp
      ring
    rw [hpos]
    exact div_pos (mul_pos two_pos (sq_pos_of_pos hx.1))
      (mul_pos (by linarith [hx.1]) (by linarith [hx.2]))
  have hg_mono : StrictMonoOn g (Ico 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 1) hg_cont
      (by simpa [interior_Ico] using hg_deriv)
  set x : ℝ := a / (2 * b)
  have hx0 : 0 < x := div_pos ha (by linarith)
  have hx1 : x < 1 := (div_lt_one (by linarith)).mpr hab
  have hlt := hg_mono ⟨le_rfl, zero_lt_one⟩ ⟨hx0.le, hx1⟩ hx0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hlt
  have h1px : 0 < 1 + x := by linarith
  have h1mx : 0 < 1 - x := by linarith
  have hlog_eq : Real.log (1 + x) - Real.log (1 - x) =
      Real.log ((2 * b + a) / (2 * b - a)) := by
    rw [← Real.log_div h1px.ne' h1mx.ne']
    congr 1
    simp only [x]
    field_simp
  have h2x : 2 * x = a / b := by
    simp only [x]
    field_simp
  linarith [hlt, hlog_eq, h2x]

/-- Non-equivalence of discrete and second-order continuum decay rates as `ε → 0⁺`: for fixed
`a > 0` and `b > 0` with `2 * b > a`, the ratio `(log ((2*b+a)/(2*b-a)) / ε) / (a / (ε * b))` is
constant and strictly greater than `1` for all `ε > 0`, and therefore does not converge to `1` as
`ε → 0⁺`. -/
theorem paradigm_decay_rates_not_asymptotic {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a < 2 * b) :
    (∀ {ε : ℝ}, 0 < ε →
      (Real.log ((2 * b + a) / (2 * b - a)) / ε) / (a / (ε * b)) =
        Real.log ((2 * b + a) / (2 * b - a)) / (a / b)) ∧
      1 < Real.log ((2 * b + a) / (2 * b - a)) / (a / b) ∧
      ¬ Tendsto
        (fun ε : ℝ ↦ (Real.log ((2 * b + a) / (2 * b - a)) / ε) / (a / (ε * b)))
        (𝓝[>] 0) (𝓝 1) := by
  have hratio : ∀ {ε : ℝ}, 0 < ε →
      (Real.log ((2 * b + a) / (2 * b - a)) / ε) / (a / (ε * b)) =
        Real.log ((2 * b + a) / (2 * b - a)) / (a / b) := by
    intro ε hε
    have hε0 : ε ≠ 0 := hε.ne'
    have ha0 : a ≠ 0 := ha.ne'
    have hb0 : b ≠ 0 := hb.ne'
    field_simp
  have hgt : 1 < Real.log ((2 * b + a) / (2 * b - a)) / (a / b) :=
    (one_lt_div (div_pos ha hb)).mpr (paradigm_decay_rate_strict_gt ha hb hab)
  refine ⟨hratio, hgt, fun htend ↦ ?_⟩
  have hev :
      (fun ε : ℝ ↦ (Real.log ((2 * b + a) / (2 * b - a)) / ε) / (a / (ε * b))) =ᶠ[𝓝[>] 0]
        fun _ ↦ Real.log ((2 * b + a) / (2 * b - a)) / (a / b) :=
    eventually_of_mem self_mem_nhdsWithin fun _ hε ↦ hratio hε
  have hconst :
      Tendsto (fun _ : ℝ ↦ Real.log ((2 * b + a) / (2 * b - a)) / (a / b))
        (𝓝[>] 0) (𝓝 1) := htend.congr' hev
  have heq := tendsto_nhds_unique hconst tendsto_const_nhds
  linarith

/-- Vanishing-advection limit `a → 0⁺`: for fixed `b > 0`, the ratio of the discrete boundary-layer
decay rate to the continuum decay rate converges to `1` as `a → 0⁺`. -/
theorem paradigm_decay_rate_ratio_tendsto_one {b : ℝ} (hb : 0 < b) :
    Tendsto (fun a : ℝ ↦ Real.log ((2 * b + a) / (2 * b - a)) / (a / b))
      (𝓝[>] 0) (𝓝 1) := by
  let f : ℝ → ℝ := fun a ↦ Real.log (2 * b + a) - Real.log (2 * b - a)
  have h2bp : 2 * b + (0 : ℝ) ≠ 0 := by linarith
  have h2bm : 2 * b - (0 : ℝ) ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun a : ℝ ↦ Real.log (2 * b + a)) (1 / (2 * b)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (2 * b)).log h2bp
  have hd2 : HasDerivAt (fun a : ℝ ↦ Real.log (2 * b - a)) (-1 / (2 * b)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_sub (2 * b)).log h2bm
  have hdf : HasDerivAt f (1 / b) 0 := by
    have hsub := hd1.sub hd2
    have hrate : 1 / (2 * b) - -1 / (2 * b) = 1 / b := by
      field_simp
      ring
    rwa [hrate] at hsub
  have hslope : Tendsto (fun a : ℝ ↦ f a / a) (𝓝[>] 0) (𝓝 (1 / b)) := by
    have hs := hdf.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ show x ≠ 0 from ne_of_gt hx)
    have hf0 : f 0 = 0 := by simp [f]
    simpa only [slope_def_field, hf0, sub_zero, zero_add, smul_eq_mul, div_eq_inv_mul,
      one_div] using hs
  have hmul : Tendsto (fun a : ℝ ↦ (f a / a) * b) (𝓝[>] 0) (𝓝 1) := by
    have hb1 : (1 / b) * b = 1 := div_mul_cancel₀ 1 hb.ne'
    rw [← hb1]
    exact hslope.mul_const b
  have hev : (fun a : ℝ ↦ (f a / a) * b) =ᶠ[𝓝[>] 0]
      fun a : ℝ ↦ Real.log ((2 * b + a) / (2 * b - a)) / (a / b) := by
    have hmem : Ioo 0 (2 * b) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < 2 * b)
    refine eventually_of_mem hmem fun a ha ↦ ?_
    have hpa : 0 < 2 * b + a := by linarith [ha.1]
    have hma : 0 < 2 * b - a := by linarith [ha.2]
    dsimp only
    have hdiv : (f a / a) * b = (Real.log (2 * b + a) - Real.log (2 * b - a)) / (a / b) := by
      simp only [f]
      field_simp
    rw [hdiv, Real.log_div hpa.ne' hma.ne']
  exact hmul.congr' hev

/-- Oscillatory breakdown of exponential decay when advection dominates (`0 < 2 * b < a`, `N ≥ 1`):
`paradigmRatio a b < 0`, and the discrete steady-state residual alternates strictly in sign across
indices `n : ℕ`. -/
theorem paradigm_oscillatory_when_advection_dominates {N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    (hb : 0 < b) (hba : 2 * b < a) (n : ℕ) :
    paradigmRatio a b < 0 ∧
      0 < (-1 : ℝ) ^ n * (1 - paradigmDiscreteSteady N a b n * (1 - paradigmRatio a b ^ N)) := by
  have ha : 0 < a := by linarith
  have hr_neg : paradigmRatio a b < 0 := (paradigmRatio_neg_of_gt ha hb hba).2
  have h2ba : 2 * b ≠ a := ne_of_lt hba
  have hpow_lt : |paradigmRatio a b ^ N| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) (abs_paradigmRatio_lt_one ha hb) (Nat.pos_iff_ne_zero.mp hN)
  have h1rN : 1 - paradigmRatio a b ^ N ≠ 0 :=
    sub_ne_zero.mpr (ne_of_lt (abs_lt.mp hpow_lt).2).symm
  have hres : 1 - paradigmDiscreteSteady N a b n * (1 - paradigmRatio a b ^ N) =
      paradigmRatio a b ^ n := by
    rw [paradigmDiscreteSteady_def, ite_eq_right h2ba, div_mul_cancel₀ _ h1rN]
    ring
  refine ⟨hr_neg, ?_⟩
  rw [hres, ← mul_pow, neg_one_mul]
  exact pow_pos (neg_pos.mpr hr_neg) n

end DiscreteSteadyAndDecayRates

/-! ### 2. Inner Boundary-Layer Scaling & Matched Asymptotic Composite Solution -/

section InnerLayerAndMatching

/-- Inner boundary-layer rescaling identity: under `s = ε * sTilde` and `xInner y = x (ε * y)`
for `k ≥ 1`, `ContDiff ℝ k x`, and `ε ≠ 0`, every `k`-th outer derivative enters at `O(ε⁻¹)` in
the inner coordinate:
`ε ^ (k - 1) * iteratedDeriv k x (ε * sTilde) = ε⁻¹ * iteratedDeriv k xInner sTilde`. -/
theorem paradigm_inner_rescaling_identity {k : ℕ} (hk : 1 ≤ k) {x xInner : ℝ → ℝ}
    (hx : ContDiff ℝ k x) {ε : ℝ} (hε : ε ≠ 0)
    (hxInner : ∀ y : ℝ, xInner y = x (ε * y)) (sTilde : ℝ) :
    ε ^ (k - 1) * iteratedDeriv k x (ε * sTilde) = ε⁻¹ * iteratedDeriv k xInner sTilde := by
  have hfn : xInner = fun y ↦ x (ε * y) := funext hxInner
  rw [hfn, iteratedDeriv_comp_const_mul hx ε]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [Nat.succ_sub_one, pow_succ ε m]
  field_simp

/-- Constant outer transport solution: `xOuter (s t : ℝ) := 1` solves the leading-order outer
advection equation `deriv (fun τ ↦ xOuter s τ) t = a * deriv (fun y ↦ xOuter y t) s` together
with the right boundary condition `xOuter 1 t = 1` and initial condition `xOuter s 0 = 1`. -/
theorem paradigm_outer_transport_const (a s t : ℝ) :
    let xOuter : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    deriv (fun τ ↦ xOuter s τ) t = a * deriv (fun y ↦ xOuter y t) s ∧
      xOuter 1 t = 1 ∧ xOuter s 0 = 1 := by
  simp only [deriv_const, mul_zero, and_self]

/-- Leading-order matched asymptotic composite solution `1 - paradigmRatio a b ^ n` combining the
outer unit state with the discrete left boundary layer. -/
def paradigmComposite (a b : ℝ) (n : ℕ) : ℝ := 1 - paradigmRatio a b ^ n

/-- Defining equality for `paradigmComposite`. -/
theorem paradigmComposite_def (a b : ℝ) (n : ℕ) :
    paradigmComposite a b n = 1 - paradigmRatio a b ^ n := by rfl

/-- Left boundary evaluation `paradigmComposite a b 0 = 0`. -/
@[simp, grind =]
theorem paradigmComposite_zero (a b : ℝ) : paradigmComposite a b 0 = 0 := by
  simp [paradigmComposite_def]

/-- Successor evaluation formula for `paradigmComposite`. -/
@[simp, grind =]
theorem paradigmComposite_succ (a b : ℝ) (n : ℕ) :
    paradigmComposite a b (n + 1) = 1 - paradigmRatio a b ^ (n + 1) := by rfl

/-- Sharp uniform error bound between the matched asymptotic composite solution
`paradigmComposite a b n` and the exact discrete steady state `paradigmDiscreteSteady N a b n` in
the diffusive regime `0 < a`, `0 < b`, `a < 2 * b`: for all `N : ℕ` and `n ≤ N`,
`|paradigmComposite a b n - paradigmDiscreteSteady N a b n| ≤`
`|paradigmRatio a b| ^ N / (1 - |paradigmRatio a b| ^ N)`. -/
theorem paradigmComposite_sub_discreteSteady_le {N : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a < 2 * b) {n : ℕ} (hn : n ≤ N) :
    |paradigmComposite a b n - paradigmDiscreteSteady N a b n| ≤
      |paradigmRatio a b| ^ N / (1 - |paradigmRatio a b| ^ N) := by
  set r : ℝ := paradigmRatio a b
  have h2ba : 2 * b ≠ a := ne_of_gt hab
  rw [paradigmComposite_def, paradigmDiscreteSteady_def, ite_eq_right h2ba]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst hn0
    simp
  · obtain ⟨hr_pos, hr_lt⟩ := paradigmRatio_pos_of_lt ha hb hab
    have hrN_pos : 0 < r ^ N := pow_pos hr_pos N
    have hrN_lt : r ^ N < 1 := pow_lt_one₀ hr_pos.le hr_lt hN.ne'
    have h1rN : 0 < 1 - r ^ N := sub_pos.mpr hrN_lt
    have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
    have hrn_le : r ^ n ≤ 1 := pow_le_one₀ hr_pos.le hr_lt.le
    have hdiff : (1 - r ^ n) - (1 - r ^ n) / (1 - r ^ N) =
        -((1 - r ^ n) * r ^ N) / (1 - r ^ N) := by
      field_simp
      ring
    rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hrn_le),
      abs_of_pos hrN_pos, abs_of_pos hr_pos, abs_of_pos h1rN]
    calc (1 - r ^ n) * r ^ N / (1 - r ^ N)
      _ ≤ 1 * r ^ N / (1 - r ^ N) := by
        gcongr
        exact sub_le_self 1 hrn_pos.le
      _ = r ^ N / (1 - r ^ N) := by rw [one_mul]

/-- Discrete inner boundary-layer general solution, asymptotic matching, and composite accuracy for
`a > 0`, `b > 0`, `2 * b ≠ a`:
1. A sequence `y : ℕ → ℝ` satisfies `y 0 = 0` and
   `(2 * b + a) * y (n + 1) - 4 * b * y n + (2 * b - a) * y (n - 1) = 0` for all `n ≥ 1` if and
   only if `∃ A : ℝ, ∀ n : ℕ, y n = A * (1 - paradigmRatio a b ^ n)`.
2. Since `|paradigmRatio a b| < 1`, `A * (1 - paradigmRatio a b ^ n) → A` as `n → ∞`, so matching
   `y n → 1` uniquely selects `A = 1`.
3. For all `N : ℕ` and `n ≤ N`, `|paradigmComposite a b n - paradigmDiscreteSteady N a b n| ≤
   2 * |paradigmRatio a b| ^ N / (1 - |paradigmRatio a b| ^ N)`, sharpening to
   `|paradigmRatio a b| ^ N / (1 - |paradigmRatio a b| ^ N)` whenever `a < 2 * b`. -/
theorem paradigm_inner_general_solution_and_matching {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h2ba : 2 * b ≠ a) :
    (∀ y : ℕ → ℝ,
      (y 0 = 0 ∧ ∀ n : ℕ, 1 ≤ n →
        (2 * b + a) * y (n + 1) - 4 * b * y n + (2 * b - a) * y (n - 1) = 0) ↔
      ∃ A : ℝ, ∀ n : ℕ, y n = A * (1 - paradigmRatio a b ^ n)) ∧
    ((∀ A : ℝ, Tendsto (fun n : ℕ ↦ A * (1 - paradigmRatio a b ^ n)) atTop (𝓝 A)) ∧
      (∀ A : ℝ, Tendsto (fun n : ℕ ↦ A * (1 - paradigmRatio a b ^ n)) atTop (𝓝 1) → A = 1)) ∧
    (∀ N n : ℕ, n ≤ N →
      |paradigmComposite a b n - paradigmDiscreteSteady N a b n| ≤
        2 * |paradigmRatio a b| ^ N / (1 - |paradigmRatio a b| ^ N) ∧
      (a < 2 * b →
        |paradigmComposite a b n - paradigmDiscreteSteady N a b n| ≤
          |paradigmRatio a b| ^ N / (1 - |paradigmRatio a b| ^ N))) := by
  set r : ℝ := paradigmRatio a b
  have hden : 2 * b + a ≠ 0 := by linarith
  have hpart1 : ∀ y : ℕ → ℝ,
      (y 0 = 0 ∧ ∀ n : ℕ, 1 ≤ n →
        (2 * b + a) * y (n + 1) - 4 * b * y n + (2 * b - a) * y (n - 1) = 0) ↔
      ∃ A : ℝ, ∀ n : ℕ, y n = A * (1 - r ^ n) := by
    intro y
    constructor
    · rintro ⟨hy0, hyrec⟩
      refine ⟨y 1 / (1 - r), fun n ↦ ?_⟩
      exact discrete_recurrence_eq_geom_sum ha hb hy0
        (fun m _ ↦ by simpa only [Nat.add_sub_cancel] using hyrec (m + 1) (Nat.succ_pos m))
        (le_rfl : n ≤ n)
    · rintro ⟨A, hyA⟩
      refine ⟨by simp [hyA 0], fun n hn ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
      rw [Nat.succ_sub_one]
      simp only [hyA]
      have hgeom := geom_three_term_recurrence a b hden m
      calc (2 * b + a) * (A * (1 - r ^ (m + 1 + 1))) - 4 * b * (A * (1 - r ^ (m + 1))) +
            (2 * b - a) * (A * (1 - r ^ m))
        _ = -A * ((2 * b + a) * r ^ (m + 2) - 4 * b * r ^ (m + 1) + (2 * b - a) * r ^ m) := by
          ring
        _ = -A * 0 := by rw [hgeom]
        _ = 0 := mul_zero _
  have hr_abs : |r| < 1 := abs_paradigmRatio_lt_one ha hb
  have htend : ∀ A : ℝ, Tendsto (fun n : ℕ ↦ A * (1 - r ^ n)) atTop (𝓝 A) := by
    intro A
    have hpow : Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr_abs
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul A
  have hpart2 :
      (∀ A : ℝ, Tendsto (fun n : ℕ ↦ A * (1 - r ^ n)) atTop (𝓝 A)) ∧
        (∀ A : ℝ, Tendsto (fun n : ℕ ↦ A * (1 - r ^ n)) atTop (𝓝 1) → A = 1) :=
    ⟨htend, fun A hA ↦ tendsto_nhds_unique (htend A) hA⟩
  have hpart3 : ∀ N n : ℕ, n ≤ N →
      |paradigmComposite a b n - paradigmDiscreteSteady N a b n| ≤
        2 * |r| ^ N / (1 - |r| ^ N) ∧
      (a < 2 * b →
        |paradigmComposite a b n - paradigmDiscreteSteady N a b n| ≤
          |r| ^ N / (1 - |r| ^ N)) := by
    intro N n hn
    refine ⟨?_, fun hab ↦ paradigmComposite_sub_discreteSteady_le ha hb hab hn⟩
    rw [paradigmComposite_def, paradigmDiscreteSteady_def, ite_eq_right h2ba]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
      subst hn0
      simp
    · have hrN_lt : |r| ^ N < 1 := pow_lt_one₀ (abs_nonneg _) hr_abs hN.ne'
      have h1rN_pos : 0 < 1 - |r| ^ N := sub_pos.mpr hrN_lt
      have hden_ge : 1 - |r| ^ N ≤ |1 - r ^ N| := by
        simpa [abs_pow] using abs_sub_abs_le_abs_sub (1 : ℝ) (r ^ N)
      have hden_ne : 1 - r ^ N ≠ 0 := by
        intro heq
        rw [heq, abs_zero] at hden_ge
        linarith
      have hdiff : (1 - r ^ n) - (1 - r ^ n) / (1 - r ^ N) =
          -((1 - r ^ n) * r ^ N) / (1 - r ^ N) := by
        field_simp
        ring
      have hnum : |1 - r ^ n| ≤ 2 := by
        have hrn_le : |r ^ n| ≤ 1 := by
          rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg _) hr_abs.le
        have habs1 : |(1 : ℝ)| = 1 := abs_one
        linarith [abs_sub (1 : ℝ) (r ^ n)]
      rw [hdiff, abs_div, abs_neg, abs_mul, abs_pow]
      calc |1 - r ^ n| * |r| ^ N / |1 - r ^ N|
        _ ≤ 2 * |r| ^ N / |1 - r ^ N| := by gcongr
        _ ≤ 2 * |r| ^ N / (1 - |r| ^ N) := by gcongr
  exact ⟨hpart1, hpart2, hpart3⟩

end InnerLayerAndMatching

end

end Papers.arxiv_2603_15217
