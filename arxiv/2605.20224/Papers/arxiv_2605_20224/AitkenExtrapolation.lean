module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akiva Groskin, "High-Precision
   Approximation of Riemann Zeros via the Truncated Weil Form", arXiv:2605.20224v4,
   https://arxiv.org/abs/2605.20224v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Prime.Nth

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Bertrand

/-!
# Aitken Acceleration, Connes Continuum Asymptotic, and Prime-Gap Power-Law Dichotomy

This module formalizes, under standard Lean axioms, the sequence-extrapolation, continuum
asymptotic, Paley–Wiener strip-scaling, and prime-cutoff step-size dichotomy results underlying
the out-of-sample $c = 100$ analysis and structural convergence analysis of `arXiv:2605.20224v4`.

## Main declarations

* `Papers.arxiv_2605_20224.aitkenTriple` and `Papers.arxiv_2605_20224.aitkenSeq`: Aitken's
  $\Delta^2$ sequence transformation on three points and along an indexed sequence.
* `Papers.arxiv_2605_20224.aitkenTriple_geometric` and
  `Papers.arxiv_2605_20224.aitkenTriple_geometric_step`: exactness of Aitken extrapolation on
  geometric error sequences $x_N = x_\infty + C r^N$.
* `Papers.arxiv_2605_20224.existsUnique_geometric_of_triple`: three-point universality, showing
  that any triple with nonzero, unequal consecutive differences is uniquely fit by a geometric
  model whose limit parameter is `aitkenTriple x₀ x₁ x₂`.
* `Papers.arxiv_2605_20224.aitkenTriple_sub_aitkenTriple`,
  `Papers.arxiv_2605_20224.exists_geometric_quadruple_iff`, and
  `Papers.arxiv_2605_20224.aitkenTriple_lt_aitkenTriple_of_ratio_lt`: four-point
  over-determination, exact difference of consecutive overlapping Aitken anchors, and strict
  upward monotonicity when the signed consecutive gap ratio decreases.
* `Papers.arxiv_2605_20224.tendsto_aitkenSeq_sub_div_zero` and
  `Papers.arxiv_2605_20224.tendsto_aitkenSeq`: Aitken's superlinear convergence acceleration
  theorem for linearly convergent sequences.
* `Papers.arxiv_2605_20224.connesProlatePrefactor`,
  `Papers.arxiv_2605_20224.connesAsymptotic`,
  `Papers.arxiv_2605_20224.logb_ten_connesAsymptotic_log`,
  `Papers.arxiv_2605_20224.logb_ten_connesAsymptotic_log_hundred_mem_Ioo`, and
  `Papers.arxiv_2605_20224.tendsto_neg_logb_connesAsymptotic_sub_rpow_atTop`: Fuchs–Connes
  continuum asymptotic $(2^{14}/3)\sqrt{2}\pi^5 e^{-4\pi e^L + 9L/2}$, its base-$10$ logarithmic
  decomposition, rigorous enclosure in $(-530.40, -530.36)$ at $c = 100$, and dominance over any
  sublinear power law $A c^B$ ($B < 1$).
* `Papers.arxiv_2605_20224.paleyWienerExponent` and
  `Papers.arxiv_2605_20224.paleyWienerExponent_two_mul_right`: algebraic Paley–Wiener Sobolev
  exponent $\sigma_{\mathrm{eff}} T / (2\pi)$ and slope doubling under $T \mapsto 2T$ (where $T$
  is the archimedean integration cutoff, distinct from the Galerkin interval $[0, L]$; note that
  `arXiv:2605.20224v4` withdrew the Paley–Wiener $T$-scaling mechanism).
* `Papers.arxiv_2605_20224.sum_range_gap_mul_rpow_le`,
  `Papers.arxiv_2605_20224.err_floor_of_logb_step_le`,
  `Papers.arxiv_2605_20224.lateRegimeTailBound_mem_Ioo`,
  `Papers.arxiv_2605_20224.tendsto_sum_range_gap_mul_rpow_atTop`,
  `Papers.arxiv_2605_20224.tendsto_err_zero_of_logb_step_ge`,
  `Papers.arxiv_2605_20224.primeCutoffSeq`, and
  `Papers.arxiv_2605_20224.summable_primeGap_rpow_iff`: integral-test dichotomy for step-size
  power laws $\sum (c_{n+1} - c_n) c_{n+1}^{-\alpha}$ at $\alpha = 1$, certification of the
  $\sim 106$-order-of-magnitude tail integral bound from $c_0 = 67$ at $K = 381, \alpha = 1.48$,
  and unconditional specialization to the prime sequence via Bertrand's postulate.

## Source correspondence

* Out-of-sample $c = 100$ setup and Fuchs–Connes heuristic continuum prediction:
  `connesProlatePrefactor`, `connesProlatePrefactor_pos`, `connesAsymptotic`,
  `connesAsymptotic_pos`, `connesAsymptotic_log`, `connesAsymptotic_two_mul_log`,
  `logb_ten_connesAsymptotic_log`, `nine_mul_log_hundred_div_two_mul_log_ten`,
  `logb_ten_connesAsymptotic_log_hundred`, `logb_ten_connesAsymptotic_log_hundred_mem_Ioo`,
  `logb_ten_connesAsymptotic_log_hundred_bounds`.
* Aitken $\Delta^2$ sequence extrapolation, three-point universality, four-point ratio
  consistency, and overlapping-triple anchor comparison: `aitkenTriple`, `aitkenSeq`,
  `aitkenTriple_eq_div`, `aitkenTriple_geometric`, `aitkenTriple_geometric_step`,
  `geometric_triple_eq`, `existsUnique_geometric_of_triple`, `aitkenTriple_sub_aitkenTriple`,
  `aitkenTriple_sub_aitkenTriple_eq_mul_ratio_sub`, `exists_geometric_quadruple_iff_ratio_eq`,
  `aitkenTriple_eq_aitkenTriple_iff_ratio_eq`, `exists_geometric_quadruple_iff`,
  `geometric_quadruple_tfae`, `aitkenTriple_lt_aitkenTriple_of_ratio_lt`,
  `aitkenTriple_lt_on_hundred_stencil`, `tendsto_aitkenSeq_sub_div_zero`,
  `tendsto_aitkenSeq`, `tendsto_aitkenSeq_of_abs_lt_one`.
* Continuum dominance over finite-$N$ sublinear power-law fits:
  `tendsto_neg_logb_connesAsymptotic_sub_rpow_atTop`.
* Paley–Wiener strip-width scaling and truncation doubling (`\label{sec:sobolev-pw}`; mechanism
  withdrawn in `arXiv:2605.20224v4`, Note added August 2026):
  `paleyWienerExponent`, `paleyWienerExponent_two_mul_right`, `paleyWienerExponent_mul_right`.
* Step-size power-law convergence/divergence dichotomy on prime cutoffs:
  `sum_range_gap_mul_rpow_le`, `summable_gap_mul_rpow`,
  `tsum_gap_mul_rpow_le`, `err_floor_of_logb_step_le`, `not_tendsto_err_zero_of_logb_step_le`,
  `lateRegimeTailBound_mem_Ioo`, `mul_integral_le_gap_mul_rpow`,
  `tendsto_sum_range_gap_mul_rpow_atTop`, `not_summable_gap_mul_rpow_of_le_one`,
  `tendsto_err_zero_of_logb_step_ge`, `primeCutoffSeq`, `strictMono_primeCutoffSeq`,
  `primeCutoffSeq_zero_pos`, `tendsto_primeCutoffSeq_atTop`, `primeCutoffSeq_succ_le_two_mul`,
  `summable_primeGap_rpow_iff`.
-/

@[expose] public section

noncomputable section

open scoped Topology Interval

namespace Papers.arxiv_2605_20224

/-! ### Part 1: Aitken $\Delta^2$ Extrapolation, Universality, and Four-Point Consistency -/

/-- Aitken's $\Delta^2$ extrapolation formula applied to a three-point stencil $(x_0, x_1, x_2)$,
defined by $x_0 - (x_1 - x_0)^2 / ((x_2 - x_1) - (x_1 - x_0))$. -/
def aitkenTriple (x₀ x₁ x₂ : ℝ) : ℝ :=
  x₀ - (x₁ - x₀) ^ 2 / ((x₂ - x₁) - (x₁ - x₀))

/-- Definitional expansion of `aitkenTriple`. -/
theorem aitkenTriple_def (x₀ x₁ x₂ : ℝ) :
    aitkenTriple x₀ x₁ x₂ = x₀ - (x₁ - x₀) ^ 2 / ((x₂ - x₁) - (x₁ - x₀)) :=
  rfl

/-- Constant-stencil identity `aitkenTriple c c c = c`. -/
@[simp, grind =]
theorem aitkenTriple_const (c : ℝ) : aitkenTriple c c c = c := by
  simp [aitkenTriple]

/-- Translation covariance of `aitkenTriple` under uniform additive shifts. -/
@[simp, grind =]
theorem aitkenTriple_add_const (x₀ x₁ x₂ c : ℝ) :
    aitkenTriple (x₀ + c) (x₁ + c) (x₂ + c) = aitkenTriple x₀ x₁ x₂ + c := by
  simp only [aitkenTriple, add_sub_add_right_eq_sub]
  ring

/-- Oddness of `aitkenTriple` under simultaneous negation of all three stencil points. -/
@[simp, grind =]
theorem aitkenTriple_neg (x₀ x₁ x₂ : ℝ) :
    aitkenTriple (-x₀) (-x₁) (-x₂) = -aitkenTriple x₀ x₁ x₂ := by
  have h1 : (-x₁ - -x₀) ^ 2 = (x₁ - x₀) ^ 2 := by ring
  have h2 : (-x₂ - -x₁) - (-x₁ - -x₀) = -((x₂ - x₁) - (x₁ - x₀)) := by ring
  rw [aitkenTriple, aitkenTriple, h1, h2, div_neg]
  ring

/-- Aitken's $\Delta^2$ transformed sequence
$n \mapsto \mathrm{aitkenTriple}(x_n, x_{n+1}, x_{n+2})$ for $x : \mathbb{N} \to \mathbb{R}$. -/
def aitkenSeq (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  aitkenTriple (x n) (x (n + 1)) (x (n + 2))

/-- Definitional expansion of `aitkenSeq`. -/
theorem aitkenSeq_def (x : ℕ → ℝ) (n : ℕ) :
    aitkenSeq x n = aitkenTriple (x n) (x (n + 1)) (x (n + 2)) :=
  rfl

/-- Constant-sequence fixed-point identity for `aitkenSeq`. -/
@[simp]
theorem aitkenSeq_const (c : ℝ) (n : ℕ) : aitkenSeq (fun _ ↦ c) n = c :=
  aitkenTriple_const c

/-- Symmetric rational expression $(x_0 x_2 - x_1^2) / (x_2 - 2 x_1 + x_0)$ for `aitkenTriple`
whenever the second difference $(x_2 - x_1) - (x_1 - x_0)$ is nonzero. -/
theorem aitkenTriple_eq_div {x₀ x₁ x₂ : ℝ} (h : (x₂ - x₁) - (x₁ - x₀) ≠ 0) :
    aitkenTriple x₀ x₁ x₂ = (x₀ * x₂ - x₁ ^ 2) / (x₂ - 2 * x₁ + x₀) := by
  have hd : x₂ - 2 * x₁ + x₀ = (x₂ - x₁) - (x₁ - x₀) := by ring
  rw [aitkenTriple, hd]
  field_simp [h]
  ring

/-- Exactness of `aitkenTriple` on a non-degenerate three-point geometric sequence
$(x_\infty + C, x_\infty + C q, x_\infty + C q^2)$ with $C \neq 0$ and $q \neq 1$. -/
theorem aitkenTriple_geometric {x_inf C q : ℝ} (hC : C ≠ 0) (hq : q ≠ 1) :
    aitkenTriple (x_inf + C) (x_inf + C * q) (x_inf + C * q ^ 2) = x_inf := by
  have hqm1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  have hd : ((x_inf + C * q ^ 2) - (x_inf + C * q)) - ((x_inf + C * q) - (x_inf + C)) =
      C * (q - 1) ^ 2 := by ring
  have hd_ne : C * (q - 1) ^ 2 ≠ 0 := mul_ne_zero hC (pow_ne_zero 2 hqm1)
  rw [aitkenTriple, hd]
  have hnum : ((x_inf + C * q) - (x_inf + C)) ^ 2 = C ^ 2 * (q - 1) ^ 2 := by ring
  rw [hnum]
  field_simp [hC, hqm1, hd_ne]
  ring

/-- Exactness of `aitkenTriple` on a geometric sequence $x(N) = x_\infty + C r^N$ sampled at an
equally spaced three-point grid $(N_0, N_0 + h, N_0 + 2h)$ with $C \neq 0$, $0 < r$, $r \neq 1$,
and $0 < h$. -/
theorem aitkenTriple_geometric_step {x_inf C r : ℝ} {N₀ h : ℕ}
    (hC : C ≠ 0) (hr : 0 < r) (hr1 : r ≠ 1) (hh : 0 < h) :
    aitkenTriple (x_inf + C * r ^ N₀) (x_inf + C * r ^ (N₀ + h))
      (x_inf + C * r ^ (N₀ + 2 * h)) = x_inf := by
  have hCN : C * r ^ N₀ ≠ 0 := mul_ne_zero hC (pow_ne_zero N₀ hr.ne')
  have hrh : r ^ h ≠ 1 := by
    intro h_eq
    exact hr1 ((pow_eq_one_iff_of_nonneg hr.le hh.ne').mp h_eq)
  have h1 : C * r ^ (N₀ + h) = (C * r ^ N₀) * r ^ h := by rw [pow_add]; ring
  have h2 : C * r ^ (N₀ + 2 * h) = (C * r ^ N₀) * (r ^ h) ^ 2 := by
    rw [pow_add, mul_comm 2 h, pow_mul]
    ring
  rw [h1, h2]
  exact aitkenTriple_geometric hCN hrh

/-- Any geometric representation $(x_\infty + C, x_\infty + C q, x_\infty + C q^2)$ of
$(x_0, x_1, x_2)$ with $C \neq 0$ and $q \neq 1$ necessarily has
$x_\infty = \mathrm{aitkenTriple}(x_0, x_1, x_2)$,
$C = (x_1 - x_0)^2 / ((x_2 - x_1) - (x_1 - x_0))$, and $q = (x_2 - x_1) / (x_1 - x_0)$. -/
theorem geometric_triple_eq {x₀ x₁ x₂ x_inf C q : ℝ}
    (hC : C ≠ 0) (hq : q ≠ 1)
    (hx₀ : x₀ = x_inf + C) (hx₁ : x₁ = x_inf + C * q) (hx₂ : x₂ = x_inf + C * q ^ 2) :
    x_inf = aitkenTriple x₀ x₁ x₂ ∧
      C = (x₁ - x₀) ^ 2 / ((x₂ - x₁) - (x₁ - x₀)) ∧
      q = (x₂ - x₁) / (x₁ - x₀) := by
  have hqm1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  have hx_inf : x_inf = aitkenTriple x₀ x₁ x₂ := by
    rw [hx₀, hx₁, hx₂, aitkenTriple_geometric hC hq]
  have hΔ₁ : x₁ - x₀ = C * (q - 1) := by rw [hx₀, hx₁]; ring
  have hΔ₂ : x₂ - x₁ = C * q * (q - 1) := by rw [hx₁, hx₂]; ring
  have hd : (x₂ - x₁) - (x₁ - x₀) = C * (q - 1) ^ 2 := by rw [hΔ₁, hΔ₂]; ring
  refine ⟨hx_inf, ?_, ?_⟩
  · rw [hd, hΔ₁]
    field_simp [hC, hqm1]
  · rw [hΔ₁, hΔ₂]
    field_simp [hC, hqm1]

/-- Three-point universality: any triple $(x_0, x_1, x_2)$ whose consecutive differences
$x_1 - x_0$ and $x_2 - x_1$ are nonzero and distinct admits a unique geometric-model representation
$(x_\infty, C, q)$ with $C \neq 0$, $q \neq 0$, and $q \neq 1$. -/
theorem existsUnique_geometric_of_triple {x₀ x₁ x₂ : ℝ}
    (h₁ : x₁ - x₀ ≠ 0) (h₂ : x₂ - x₁ ≠ 0) (h₁₂ : x₂ - x₁ ≠ x₁ - x₀) :
    ∃! p : ℝ × ℝ × ℝ,
      p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧ p.2.2 ≠ 1 ∧
        x₀ = p.1 + p.2.1 ∧ x₁ = p.1 + p.2.1 * p.2.2 ∧ x₂ = p.1 + p.2.1 * p.2.2 ^ 2 := by
  have hd : (x₂ - x₁) - (x₁ - x₀) ≠ 0 := sub_ne_zero.mpr h₁₂
  refine ⟨(aitkenTriple x₀ x₁ x₂,
      (x₁ - x₀) ^ 2 / ((x₂ - x₁) - (x₁ - x₀)),
      (x₂ - x₁) / (x₁ - x₀)), ?_, ?_⟩
  · dsimp only
    refine ⟨div_ne_zero (pow_ne_zero 2 h₁) hd, div_ne_zero h₂ h₁, ?_, ?_, ?_, ?_⟩
    · intro hq1
      exact h₁₂ ((div_eq_one_iff_eq h₁).mp hq1)
    · rw [aitkenTriple]
      ring
    · rw [aitkenTriple]
      field_simp [h₁, hd]
      ring
    · rw [aitkenTriple]
      field_simp [h₁, hd]
      ring
  · rintro ⟨x_inf, C, q⟩ ⟨hC, _, hq1, hx₀, hx₁, hx₂⟩
    obtain ⟨rfl, rfl, rfl⟩ := geometric_triple_eq hC hq1 hx₀ hx₁ hx₂
    rfl

/-- Exact algebraic difference between consecutive overlapping Aitken extrapolations on
$(x_0, x_1, x_2)$ and $(x_1, x_2, x_3)$. -/
theorem aitkenTriple_sub_aitkenTriple {x₀ x₁ x₂ x₃ : ℝ}
    (h₁₂ : (x₂ - x₁) - (x₁ - x₀) ≠ 0) (h₂₃ : (x₃ - x₂) - (x₂ - x₁) ≠ 0) :
    aitkenTriple x₁ x₂ x₃ - aitkenTriple x₀ x₁ x₂ =
      (x₂ - x₁) * ((x₁ - x₀) * (x₃ - x₂) - (x₂ - x₁) ^ 2) /
        (((x₂ - x₁) - (x₁ - x₀)) * ((x₃ - x₂) - (x₂ - x₁))) := by
  rw [aitkenTriple, aitkenTriple]
  field_simp [h₁₂, h₂₃]
  ring

/-- Consecutive-ratio factorization of the difference between overlapping Aitken anchors,
expressing $\mathrm{aitkenTriple}(x_1, x_2, x_3) - \mathrm{aitkenTriple}(x_0, x_1, x_2)$ as a
nonzero multiple of the consecutive gap-ratio discrepancy
$(x_3 - x_2)/(x_2 - x_1) - (x_2 - x_1)/(x_1 - x_0)$. -/
theorem aitkenTriple_sub_aitkenTriple_eq_mul_ratio_sub {x₀ x₁ x₂ x₃ : ℝ}
    (h₁ : x₁ - x₀ ≠ 0) (h₂ : x₂ - x₁ ≠ 0)
    (h₁₂ : (x₂ - x₁) - (x₁ - x₀) ≠ 0) (h₂₃ : (x₃ - x₂) - (x₂ - x₁) ≠ 0) :
    aitkenTriple x₁ x₂ x₃ - aitkenTriple x₀ x₁ x₂ =
      ((x₁ - x₀) * (x₂ - x₁) ^ 2 / (((x₂ - x₁) - (x₁ - x₀)) * ((x₃ - x₂) - (x₂ - x₁)))) *
        ((x₃ - x₂) / (x₂ - x₁) - (x₂ - x₁) / (x₁ - x₀)) := by
  rw [aitkenTriple_sub_aitkenTriple h₁₂ h₂₃]
  field_simp [h₁, h₂, h₁₂, h₂₃]

/-- Four-point ratio characterization: for non-degenerate first differences, a quadruple
$(x_0, x_1, x_2, x_3)$ lies on a single geometric curve $x_k = x_\infty + C q^k$ ($C \neq 0$,
$q \notin \{0, 1\}$) if and only if its consecutive gap ratios agree. -/
theorem exists_geometric_quadruple_iff_ratio_eq {x₀ x₁ x₂ x₃ : ℝ}
    (h₁ : x₁ - x₀ ≠ 0) (h₂ : x₂ - x₁ ≠ 0) (h₁₂ : x₂ - x₁ ≠ x₁ - x₀) :
    (∃ x_inf C q : ℝ, C ≠ 0 ∧ q ≠ 0 ∧ q ≠ 1 ∧
      x₀ = x_inf + C ∧ x₁ = x_inf + C * q ∧
      x₂ = x_inf + C * q ^ 2 ∧ x₃ = x_inf + C * q ^ 3) ↔
      (x₂ - x₁) / (x₁ - x₀) = (x₃ - x₂) / (x₂ - x₁) := by
  constructor
  · rintro ⟨x_inf, C, q, hC, hq0, hq1, hx₀, hx₁, hx₂, hx₃⟩
    have hqm1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
    have hΔ₁ : x₁ - x₀ = C * (q - 1) := by rw [hx₀, hx₁]; ring
    have hΔ₂ : x₂ - x₁ = C * q * (q - 1) := by rw [hx₁, hx₂]; ring
    have hΔ₃ : x₃ - x₂ = C * q ^ 2 * (q - 1) := by rw [hx₂, hx₃]; ring
    rw [hΔ₁, hΔ₂, hΔ₃]
    field_simp [hC, hq0, hqm1]
  · intro hratio
    obtain ⟨⟨x_inf, C, q⟩, hspec, _⟩ :=
      existsUnique_geometric_of_triple h₁ h₂ h₁₂
    dsimp only at hspec
    obtain ⟨hC, hq0, hq1, hx₀, hx₁, hx₂⟩ := hspec
    refine ⟨x_inf, C, q, hC, hq0, hq1, hx₀, hx₁, hx₂, ?_⟩
    obtain ⟨_, _, hq_eq⟩ := geometric_triple_eq hC hq1 hx₀ hx₁ hx₂
    have hΔ₃ : x₃ - x₂ = (x₂ - x₁) * q := by
      rw [hq_eq, hratio, mul_div_cancel₀ _ h₂]
    calc
      x₃ = x₂ + (x₃ - x₂) := by ring
      _ = (x_inf + C * q ^ 2) + ((x_inf + C * q ^ 2) - (x_inf + C * q)) * q := by
        rw [← hx₂, ← hx₁, hΔ₃]
      _ = x_inf + C * q ^ 3 := by ring

/-- Agreement of the two consecutive overlapping Aitken anchors on $(x_0, x_1, x_2, x_3)$ is
equivalent to equality of the consecutive gap ratios $(x_2 - x_1)/(x_1 - x_0)$ and
$(x_3 - x_2)/(x_2 - x_1)$. -/
theorem aitkenTriple_eq_aitkenTriple_iff_ratio_eq {x₀ x₁ x₂ x₃ : ℝ}
    (h₁ : x₁ - x₀ ≠ 0) (h₂ : x₂ - x₁ ≠ 0)
    (h₁₂ : x₂ - x₁ ≠ x₁ - x₀) (h₂₃ : x₃ - x₂ ≠ x₂ - x₁) :
    aitkenTriple x₀ x₁ x₂ = aitkenTriple x₁ x₂ x₃ ↔
      (x₂ - x₁) / (x₁ - x₀) = (x₃ - x₂) / (x₂ - x₁) := by
  have hd₁₂ : (x₂ - x₁) - (x₁ - x₀) ≠ 0 := sub_ne_zero.mpr h₁₂
  have hd₂₃ : (x₃ - x₂) - (x₂ - x₁) ≠ 0 := sub_ne_zero.mpr h₂₃
  have hpref :
      (x₁ - x₀) * (x₂ - x₁) ^ 2 / (((x₂ - x₁) - (x₁ - x₀)) * ((x₃ - x₂) - (x₂ - x₁))) ≠ 0 :=
    div_ne_zero (mul_ne_zero h₁ (pow_ne_zero 2 h₂)) (mul_ne_zero hd₁₂ hd₂₃)
  calc
    aitkenTriple x₀ x₁ x₂ = aitkenTriple x₁ x₂ x₃ ↔
        aitkenTriple x₁ x₂ x₃ = aitkenTriple x₀ x₁ x₂ := eq_comm
    _ ↔ aitkenTriple x₁ x₂ x₃ - aitkenTriple x₀ x₁ x₂ = 0 := sub_eq_zero.symm
    _ ↔ (x₃ - x₂) / (x₂ - x₁) - (x₂ - x₁) / (x₁ - x₀) = 0 := by
      rw [aitkenTriple_sub_aitkenTriple_eq_mul_ratio_sub h₁ h₂ hd₁₂ hd₂₃, mul_eq_zero]
      exact or_iff_right hpref
    _ ↔ (x₂ - x₁) / (x₁ - x₀) = (x₃ - x₂) / (x₂ - x₁) := by
      rw [sub_eq_zero, eq_comm]

/-- Four-point over-determination equivalence: for non-degenerate first and second differences,
$(x_0, x_1, x_2, x_3)$ admits an exact geometric model $x_k = x_\infty + C q^k$ ($C \neq 0$,
$q \notin \{0, 1\}$) if and only if the two consecutive overlapping Aitken extrapolations
$\mathrm{aitkenTriple}(x_0, x_1, x_2)$ and $\mathrm{aitkenTriple}(x_1, x_2, x_3)$ coincide. -/
theorem exists_geometric_quadruple_iff {x₀ x₁ x₂ x₃ : ℝ}
    (h₁ : x₁ - x₀ ≠ 0) (h₂ : x₂ - x₁ ≠ 0)
    (h₁₂ : x₂ - x₁ ≠ x₁ - x₀) (h₂₃ : x₃ - x₂ ≠ x₂ - x₁) :
    (∃ x_inf C q : ℝ, C ≠ 0 ∧ q ≠ 0 ∧ q ≠ 1 ∧
      x₀ = x_inf + C ∧ x₁ = x_inf + C * q ∧
      x₂ = x_inf + C * q ^ 2 ∧ x₃ = x_inf + C * q ^ 3) ↔
      aitkenTriple x₀ x₁ x₂ = aitkenTriple x₁ x₂ x₃ :=
  (exists_geometric_quadruple_iff_ratio_eq h₁ h₂ h₁₂).trans
    (aitkenTriple_eq_aitkenTriple_iff_ratio_eq h₁ h₂ h₁₂ h₂₃).symm

/-- Three-way equivalence (`List.TFAE`) between exact four-point geometric structure, equality of
consecutive gap ratios, and agreement of consecutive overlapping Aitken extrapolations. -/
theorem geometric_quadruple_tfae {x₀ x₁ x₂ x₃ : ℝ}
    (h₁ : x₁ - x₀ ≠ 0) (h₂ : x₂ - x₁ ≠ 0)
    (h₁₂ : x₂ - x₁ ≠ x₁ - x₀) (h₂₃ : x₃ - x₂ ≠ x₂ - x₁) :
    [∃ x_inf C q : ℝ, C ≠ 0 ∧ q ≠ 0 ∧ q ≠ 1 ∧
        x₀ = x_inf + C ∧ x₁ = x_inf + C * q ∧
        x₂ = x_inf + C * q ^ 2 ∧ x₃ = x_inf + C * q ^ 3,
      (x₂ - x₁) / (x₁ - x₀) = (x₃ - x₂) / (x₂ - x₁),
      aitkenTriple x₀ x₁ x₂ = aitkenTriple x₁ x₂ x₃].TFAE := by
  tfae_have 1 ↔ 2 := exists_geometric_quadruple_iff_ratio_eq h₁ h₂ h₁₂
  tfae_have 3 ↔ 2 := aitkenTriple_eq_aitkenTriple_iff_ratio_eq h₁ h₂ h₁₂ h₂₃
  tfae_finish

/-- Monotone upward anchor shift: for a strictly decreasing convex four-point sequence
($x_1 - x_0 < 0$, $x_2 - x_1 < 0$, $0 < (x_2 - x_1) - (x_1 - x_0)$,
$0 < (x_3 - x_2) - (x_2 - x_1)$) whose positive gap ratio strictly decreases from the first pair to
the second ($(x_3 - x_2)/(x_2 - x_1) < (x_2 - x_1)/(x_1 - x_0)$), the deeper Aitken anchor lies
strictly above the shallower anchor. -/
theorem aitkenTriple_lt_aitkenTriple_of_ratio_lt {x₀ x₁ x₂ x₃ : ℝ}
    (h₁ : x₁ - x₀ < 0) (h₂ : x₂ - x₁ < 0)
    (h₁₂ : 0 < (x₂ - x₁) - (x₁ - x₀)) (h₂₃ : 0 < (x₃ - x₂) - (x₂ - x₁))
    (hratio : (x₃ - x₂) / (x₂ - x₁) < (x₂ - x₁) / (x₁ - x₀)) :
    aitkenTriple x₀ x₁ x₂ < aitkenTriple x₁ x₂ x₃ := by
  rw [← sub_pos, aitkenTriple_sub_aitkenTriple_eq_mul_ratio_sub h₁.ne h₂.ne h₁₂.ne' h₂₃.ne']
  have hpref :
      (x₁ - x₀) * (x₂ - x₁) ^ 2 / (((x₂ - x₁) - (x₁ - x₀)) * ((x₃ - x₂) - (x₂ - x₁))) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h₁ (sq_pos_of_ne_zero h₂.ne)) (mul_pos h₁₂ h₂₃)
  exact mul_pos_of_neg_of_neg hpref (sub_neg.mpr hratio)

/-- Concrete verification of `aitkenTriple_lt_aitkenTriple_of_ratio_lt` on the four-point
$N$-sweep log-eigenvalue stencil $(-190.92, -247.19, -294.31, -333.68)$ at $c = 100$. -/
theorem aitkenTriple_lt_on_hundred_stencil :
    aitkenTriple (-190.92) (-247.19) (-294.31) <
      aitkenTriple (-247.19) (-294.31) (-333.68) := by
  apply aitkenTriple_lt_aitkenTriple_of_ratio_lt <;> norm_num

/-- Aitken's superlinear error-ratio theorem: if $x_n \neq x_\infty$ for all $n$ and the consecutive
error ratios $(x_{n+1} - x_\infty) / (x_n - x_\infty)$ converge to $q \neq 1$, then the relative
error $((\mathrm{aitkenSeq}\;x)_n - x_\infty) / (x_n - x_\infty)$ converges to $0$. -/
theorem tendsto_aitkenSeq_sub_div_zero {x : ℕ → ℝ} {x_inf q : ℝ}
    (hne : ∀ n, x n ≠ x_inf)
    (hr : Filter.Tendsto (fun n ↦ (x (n + 1) - x_inf) / (x n - x_inf)) Filter.atTop (nhds q))
    (hq : q ≠ 1) :
    Filter.Tendsto (fun n ↦ (aitkenSeq x n - x_inf) / (x n - x_inf)) Filter.atTop (nhds 0) := by
  let e : ℕ → ℝ := fun n ↦ x n - x_inf
  let r : ℕ → ℝ := fun n ↦ e (n + 1) / e n
  have he : ∀ n, e n ≠ 0 := fun n ↦ sub_ne_zero.mpr (hne n)
  have hr_shift : Filter.Tendsto (fun n ↦ r (n + 1)) Filter.atTop (nhds q) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hr
  have hden_lim :
      Filter.Tendsto (fun n ↦ r (n + 1) * r n - 2 * r n + 1) Filter.atTop (nhds ((q - 1) ^ 2)) := by
    have hq_eq : q * q - 2 * q + 1 = (q - 1) ^ 2 := by ring
    rw [← hq_eq]
    exact ((hr_shift.mul hr).sub (tendsto_const_nhds.mul hr)).add tendsto_const_nhds
  have hqm1_sq : (q - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hq)
  have hlim : Filter.Tendsto
      (fun n ↦ 1 - (r n - 1) ^ 2 / (r (n + 1) * r n - 2 * r n + 1))
      Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = 1 - (q - 1) ^ 2 / (q - 1) ^ 2 := by rw [div_self hqm1_sq, sub_self]
    rw [h0]
    exact tendsto_const_nhds.sub (((hr.sub tendsto_const_nhds).pow 2).div hden_lim hqm1_sq)
  refine hlim.congr' ?_
  filter_upwards [hden_lim.eventually_ne hqm1_sq] with n hden_ne
  have he0 : e n ≠ 0 := he n
  have he1 : e (n + 1) ≠ 0 := he (n + 1)
  have he1_eq : e (n + 1) = r n * e n := (div_mul_cancel₀ (e (n + 1)) he0).symm
  have he2_eq : e (n + 2) = r (n + 1) * r n * e n := by
    calc
      e (n + 2) = r (n + 1) * e (n + 1) := (div_mul_cancel₀ (e (n + 2)) he1).symm
      _ = r (n + 1) * r n * e n := by rw [he1_eq, mul_assoc]
  have hx10 : x (n + 1) - x n = (r n - 1) * e n := by
    calc
      x (n + 1) - x n = e (n + 1) - e n := by dsimp [e]; ring
      _ = (r n - 1) * e n := by rw [he1_eq]; ring
  have hx210 : (x (n + 2) - x (n + 1)) - (x (n + 1) - x n) =
      (r (n + 1) * r n - 2 * r n + 1) * e n := by
    calc
      (x (n + 2) - x (n + 1)) - (x (n + 1) - x n) = e (n + 2) - 2 * e (n + 1) + e n := by
        dsimp [e]; ring
      _ = (r (n + 1) * r n - 2 * r n + 1) * e n := by rw [he2_eq, he1_eq]; ring
  change 1 - (r n - 1) ^ 2 / (r (n + 1) * r n - 2 * r n + 1) =
    (aitkenSeq x n - x_inf) / e n
  rw [aitkenSeq, aitkenTriple, hx210, hx10]
  field_simp [he0, hden_ne]
  dsimp [e]
  ring

/-- Aitken's convergence theorem: under the hypotheses of `tendsto_aitkenSeq_sub_div_zero`, if
$x_n \to x_\infty$ as $n \to \infty$, then $(\mathrm{aitkenSeq}\;x)_n \to x_\infty$ as well. -/
theorem tendsto_aitkenSeq {x : ℕ → ℝ} {x_inf q : ℝ}
    (hx : Filter.Tendsto x Filter.atTop (nhds x_inf))
    (hne : ∀ n, x n ≠ x_inf)
    (hr : Filter.Tendsto (fun n ↦ (x (n + 1) - x_inf) / (x n - x_inf)) Filter.atTop (nhds q))
    (hq : q ≠ 1) :
    Filter.Tendsto (aitkenSeq x) Filter.atTop (nhds x_inf) := by
  have hrel := tendsto_aitkenSeq_sub_div_zero hne hr hq
  have herr : Filter.Tendsto (fun n ↦ x n - x_inf) Filter.atTop (nhds 0) := by
    simpa [sub_self] using hx.sub_const x_inf
  have hprod : Filter.Tendsto
      (fun n ↦ x_inf + ((aitkenSeq x n - x_inf) / (x n - x_inf)) * (x n - x_inf))
      Filter.atTop (nhds x_inf) := by
    simpa using tendsto_const_nhds.add (hrel.mul herr)
  refine hprod.congr fun n ↦ ?_
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (hne n)), add_sub_cancel]

/-- Aitken convergence from a contractive asymptotic error ratio $|q| < 1$ alone, deriving
$x_n \to x_\infty$ automatically from the ratio test before accelerating via `tendsto_aitkenSeq`. -/
theorem tendsto_aitkenSeq_of_abs_lt_one {x : ℕ → ℝ} {x_inf q : ℝ}
    (hne : ∀ n, x n ≠ x_inf)
    (hr : Filter.Tendsto (fun n ↦ (x (n + 1) - x_inf) / (x n - x_inf)) Filter.atTop (nhds q))
    (hq : |q| < 1) :
    Filter.Tendsto (aitkenSeq x) Filter.atTop (nhds x_inf) := by
  have hq_ne_one : q ≠ 1 := by
    rintro rfl
    norm_num at hq
  let ρ : ℝ := (|q| + 1) / 2
  have hρ_gt : |q| < ρ := by dsimp [ρ]; linarith
  have hρ_nonneg : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ_lt_one : ρ < 1 := by dsimp [ρ]; linarith
  have habs : Filter.Tendsto (fun n ↦ |x (n + 1) - x_inf| / |x n - x_inf|)
      Filter.atTop (nhds |q|) := by
    simpa [abs_div] using hr.abs
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (habs.eventually (gt_mem_nhds hρ_gt))
  have hstep : ∀ k, |x (N + k) - x_inf| ≤ ρ ^ k * |x N - x_inf| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpos : 0 < |x (N + k) - x_inf| := abs_pos.mpr (sub_ne_zero.mpr (hne (N + k)))
      have hk := (div_lt_iff₀ hpos).mp (hN (N + k) (Nat.le_add_right N k))
      calc
        |x (N + (k + 1)) - x_inf| = |x (N + k + 1) - x_inf| := by ring_nf
        _ ≤ ρ * |x (N + k) - x_inf| := hk.le
        _ ≤ ρ * (ρ ^ k * |x N - x_inf|) := mul_le_mul_of_nonneg_left ih hρ_nonneg
        _ = ρ ^ (k + 1) * |x N - x_inf| := by rw [pow_succ', mul_assoc]
  have hbound : Filter.Tendsto (fun k ↦ ρ ^ k * |x N - x_inf|) Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt_one).mul_const (|x N - x_inf|)
  have hshift_zero : Filter.Tendsto (fun k ↦ x (k + N) - x_inf) Filter.atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound
    simpa [Real.norm_eq_abs, Nat.add_comm] using hstep k
  have hx : Filter.Tendsto x Filter.atTop (nhds x_inf) := by
    rw [← Filter.tendsto_add_atTop_iff_nat N]
    simpa using hshift_zero.add_const x_inf
  exact tendsto_aitkenSeq hx hne hr hq_ne_one

/-! ### Part 2: Connes Continuum Asymptotic and Rigorous $c = 100$ Enclosure -/

/-- Fuchs's prolate-spheroidal continuum prefactor $(2^{14}/3)\sqrt{2}\pi^5$. -/
def connesProlatePrefactor : ℝ :=
  (2 ^ 14 / 3 : ℝ) * Real.sqrt 2 * Real.pi ^ 5

/-- Definitional expansion of `connesProlatePrefactor`. -/
theorem connesProlatePrefactor_def :
    connesProlatePrefactor = (2 ^ 14 / 3 : ℝ) * Real.sqrt 2 * Real.pi ^ 5 :=
  rfl

/-- Strict positivity of Fuchs's prolate-spheroidal continuum prefactor `connesProlatePrefactor`. -/
theorem connesProlatePrefactor_pos : 0 < connesProlatePrefactor := by
  unfold connesProlatePrefactor
  positivity

/-- The Fuchs–Connes continuum asymptotic $(2^{14}/3)\sqrt{2}\pi^5 \exp(-4\pi e^L + 9L/2)$ as a
function of the logarithmic support length $L$. -/
def connesAsymptotic (L : ℝ) : ℝ :=
  connesProlatePrefactor * Real.exp (-4 * Real.pi * Real.exp L + 9 * L / 2)

/-- Definitional expansion of `connesAsymptotic`. -/
theorem connesAsymptotic_def (L : ℝ) :
    connesAsymptotic L =
      connesProlatePrefactor * Real.exp (-4 * Real.pi * Real.exp L + 9 * L / 2) :=
  rfl

/-- Strict positivity of `connesAsymptotic L` for every logarithmic support length $L$. -/
theorem connesAsymptotic_pos (L : ℝ) : 0 < connesAsymptotic L :=
  mul_pos connesProlatePrefactor_pos (Real.exp_pos _)

/-- Cutoff specialization of `connesAsymptotic` at $L = \log c$ for $0 < c$, yielding
`connesProlatePrefactor * c ^ (9 / 2) * exp (-4 * π * c)`. -/
theorem connesAsymptotic_log {c : ℝ} (hc : 0 < c) :
    connesAsymptotic (Real.log c) =
      connesProlatePrefactor * c ^ (9 / 2 : ℝ) * Real.exp (-4 * Real.pi * c) := by
  rw [connesAsymptotic, Real.exp_log hc, Real.rpow_def_of_pos hc]
  have hexp :
      Real.exp (-4 * Real.pi * c + 9 * Real.log c / 2) =
        Real.exp (Real.log c * (9 / 2)) * Real.exp (-4 * Real.pi * c) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- Support-cutoff equivalence $L = 2 \log \lambda = \log(\lambda^2)$ and explicit $\lambda$-form
for $0 < \lambda$. -/
theorem connesAsymptotic_two_mul_log {lam : ℝ} (hlam : 0 < lam) :
    connesAsymptotic (2 * Real.log lam) = connesAsymptotic (Real.log (lam ^ 2)) ∧
      connesAsymptotic (2 * Real.log lam) =
        connesProlatePrefactor * lam ^ (9 : ℕ) * Real.exp (-4 * Real.pi * lam ^ 2) := by
  have hlog : Real.log (lam ^ 2) = 2 * Real.log lam := by rw [Real.log_pow, Nat.cast_ofNat]
  refine ⟨by rw [hlog], ?_⟩
  rw [← hlog, connesAsymptotic_log (sq_pos_of_pos hlam)]
  have hrpow : (lam ^ 2) ^ (9 / 2 : ℝ) = lam ^ (9 : ℕ) := by
    rw [← Real.rpow_natCast lam 2, ← Real.rpow_mul hlam.le]
    norm_num
  rw [hrpow]

/-- Exact base-$10$ logarithmic decomposition of `connesAsymptotic (Real.log c)` for $0 < c$. -/
theorem logb_ten_connesAsymptotic_log {c : ℝ} (hc : 0 < c) :
    Real.logb 10 (connesAsymptotic (Real.log c)) =
      Real.logb 10 connesProlatePrefactor - 4 * Real.pi * c / Real.log 10 +
        9 * Real.log c / (2 * Real.log 10) := by
  rw [connesAsymptotic, Real.logb_mul connesProlatePrefactor_pos.ne' (Real.exp_pos _).ne',
    Real.logb, Real.logb, Real.log_exp, Real.exp_log hc]
  ring

/-- Exact evaluation of the logarithmic polynomial correction term at $c = 100$:
$9 \log(100) / (2 \log 10) = 9$. -/
theorem nine_mul_log_hundred_div_two_mul_log_ten :
    9 * Real.log 100 / (2 * Real.log 10) = 9 := by
  have h100 : (100 : ℝ) = (10 : ℝ) ^ 2 := by norm_num
  have hlog10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [h100, Real.log_pow, Nat.cast_ofNat]
  field_simp [hlog10]

/-- Simplified base-$10$ logarithm formula for `connesAsymptotic (Real.log 100)`. -/
theorem logb_ten_connesAsymptotic_log_hundred :
    Real.logb 10 (connesAsymptotic (Real.log 100)) =
      Real.logb 10 connesProlatePrefactor - 400 * Real.pi / Real.log 10 + 9 := by
  rw [logb_ten_connesAsymptotic_log (by norm_num : (0 : ℝ) < 100),
    nine_mul_log_hundred_div_two_mul_log_ten]
  ring

private lemma log_connesProlatePrefactor_eq :
    Real.log connesProlatePrefactor =
      (29 / 2 : ℝ) * Real.log 2 + 4 * Real.log 3 + 5 * Real.log (Real.pi / 3) := by
  have hpref : connesProlatePrefactor =
      (2 : ℝ) ^ (14 : ℕ) * Real.sqrt 2 * (3 : ℝ) ^ (4 : ℕ) * (Real.pi / 3) ^ (5 : ℕ) := by
    unfold connesProlatePrefactor
    ring
  have hsqrt : Real.log (Real.sqrt 2) = Real.log 2 / 2 := Real.log_sqrt (by norm_num)
  have hpi3 : 0 < Real.pi / 3 := div_pos Real.pi_pos (by norm_num)
  rw [hpref,
    Real.log_mul (by positivity) (pow_pos hpi3 5).ne',
    Real.log_mul (by positivity) (by norm_num),
    Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, hsqrt]
  push_cast
  ring

/-- Rigorous two-sided enclosure certifying that
$\log_{10}(\mathrm{connesAsymptotic}(\log 100)) \in (-530.40, -530.36)$ around $-530.38$. -/
theorem logb_ten_connesAsymptotic_log_hundred_mem_Ioo :
    Real.logb 10 (connesAsymptotic (Real.log 100)) ∈ Set.Ioo (-530.40) (-530.36) := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog3_lo : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
  have hlog3_hi : Real.log 3 < 1.0986122888 := Real.log_three_lt_d9
  have hlog5_lo : (1.6094379123 : ℝ) < Real.log 5 := Real.log_five_gt_d9
  have hlog5_hi : Real.log 5 < 1.6094379126 := Real.log_five_lt_d9
  have hlog10_eq : Real.log 10 = Real.log 2 + Real.log 5 := Real.log_ten_eq
  have hlog10_lo : (2.3025850926 : ℝ) < Real.log 10 := by linarith
  have hlog10_hi : Real.log 10 < 2.3025850934 := by linarith
  have hlog10_pos : 0 < Real.log 10 := by linarith
  have hlog_pi3_lo : 1 - 3 / 3.141592 < Real.log (Real.pi / 3) := by
    have h1 : Real.log (3 / 3.141592) ≤ 3 / 3.141592 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : Real.log (3.141592 / 3) = -Real.log (3 / 3.141592) := by
      rw [← Real.log_inv]
      congr 1
      norm_num
    have h3 : Real.log (3.141592 / 3) < Real.log (Real.pi / 3) :=
      Real.log_lt_log (by norm_num) (by linarith)
    linarith
  have hlog_pi3_hi : Real.log (Real.pi / 3) < 3.141593 / 3 - 1 := by
    have h1 : Real.log (Real.pi / 3) < Real.log (3.141593 / 3) :=
      Real.log_lt_log (div_pos Real.pi_pos (by norm_num)) (by linarith)
    have h2 : Real.log (3.141593 / 3) ≤ 3.141593 / 3 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hrewrite :
      Real.logb 10 (connesAsymptotic (Real.log 100)) =
        (Real.log connesProlatePrefactor - 400 * Real.pi) / Real.log 10 + 9 := by
    rw [logb_ten_connesAsymptotic_log_hundred, Real.logb, sub_div]
  rw [Set.mem_Ioo, hrewrite, log_connesProlatePrefactor_eq]
  constructor
  · rw [← sub_lt_iff_lt_add, lt_div_iff₀ hlog10_pos]
    nlinarith
  · rw [← lt_sub_iff_add_lt, div_lt_iff₀ hlog10_pos]
    nlinarith

/-- Conjunction form of `logb_ten_connesAsymptotic_log_hundred_mem_Ioo`. -/
theorem logb_ten_connesAsymptotic_log_hundred_bounds :
    -530.40 < Real.logb 10 (connesAsymptotic (Real.log 100)) ∧
      Real.logb 10 (connesAsymptotic (Real.log 100)) < -530.36 :=
  logb_ten_connesAsymptotic_log_hundred_mem_Ioo

private lemma tendsto_log_div_id_atTop :
    Filter.Tendsto (fun c : ℝ ↦ Real.log c / c) Filter.atTop (nhds 0) := by
  have hbound : Filter.Tendsto (fun c : ℝ ↦ 2 * c ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_rpow_neg_atTop (y := (1 / 2 : ℝ)) (by norm_num))
  refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun c hc ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun c hc ↦ ?_⟩) hbound
  · exact div_nonneg (Real.log_nonneg hc) (by linarith)
  · have hc_pos : 0 < c := by linarith
    have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
    have hlog : Real.log c ≤ 2 * Real.sqrt c := by
      have h1 : Real.log (Real.sqrt c) ≤ Real.sqrt c - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
      have h2 : Real.log c = 2 * Real.log (Real.sqrt c) := by
        rw [Real.log_sqrt hc_pos.le]
        ring
      linarith
    calc
      Real.log c / c ≤ 2 * Real.sqrt c / c := div_le_div_of_nonneg_right hlog hc_pos.le
      _ = 2 * c ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, mul_assoc]
        congr 1
        rw [← Real.rpow_neg_one c, ← Real.rpow_add hc_pos]
        norm_num

/-- Continuum dominance over any sublinear power-law fit: for any $A \in \mathbb{R}$ and any
exponent $B < 1$, the continuum decay depth $-\log_{10}(\mathrm{connesAsymptotic}(\log c))$ exceeds
$A c^B$ by an arbitrarily large margin as $c \to \infty$. -/
theorem tendsto_neg_logb_connesAsymptotic_sub_rpow_atTop (A : ℝ) {B : ℝ} (hB : B < 1) :
    Filter.Tendsto
      (fun c : ℝ ↦ -Real.logb 10 (connesAsymptotic (Real.log c)) - A * c ^ B)
      Filter.atTop Filter.atTop := by
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hslope_pos : 0 < 4 * Real.pi / Real.log 10 := div_pos (by positivity) hlog10_pos
  have hrpow_zero : Filter.Tendsto (fun c : ℝ ↦ c ^ (B - 1)) Filter.atTop (nhds 0) := by
    have hBm1 : B - 1 = -(1 - B) := by ring
    rw [hBm1]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr hB)
  have hfactor : Filter.Tendsto
      (fun c : ℝ ↦ 4 * Real.pi / Real.log 10 -
        (9 / (2 * Real.log 10)) * (Real.log c / c) - A * c ^ (B - 1))
      Filter.atTop (nhds (4 * Real.pi / Real.log 10)) := by
    have h0 : 4 * Real.pi / Real.log 10 =
        4 * Real.pi / Real.log 10 - (9 / (2 * Real.log 10)) * 0 - A * 0 := by ring
    conv_rhs => rw [h0]
    exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_log_div_id_atTop)).sub
      (tendsto_const_nhds.mul hrpow_zero)
  have hmain : Filter.Tendsto
      (fun c : ℝ ↦ c * (4 * Real.pi / Real.log 10 -
        (9 / (2 * Real.log 10)) * (Real.log c / c) - A * c ^ (B - 1)) -
        Real.logb 10 connesProlatePrefactor)
      Filter.atTop Filter.atTop :=
    (Filter.Tendsto.atTop_mul_pos hslope_pos Filter.tendsto_id hfactor).atTop_add
      tendsto_const_nhds
  refine hmain.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c hc
  rw [logb_ten_connesAsymptotic_log hc]
  have hcB : c * c ^ (B - 1) = c ^ B := by
    calc
      c * c ^ (B - 1) = c ^ (1 : ℝ) * c ^ (B - 1) := by rw [Real.rpow_one]
      _ = c ^ ((1 : ℝ) + (B - 1)) := (Real.rpow_add hc 1 (B - 1)).symm
      _ = c ^ B := by ring_nf
  have hlogc : c * (Real.log c / c) = Real.log c := mul_div_cancel₀ _ hc.ne'
  calc
    c * (4 * Real.pi / Real.log 10 - (9 / (2 * Real.log 10)) * (Real.log c / c) -
        A * c ^ (B - 1)) - Real.logb 10 connesProlatePrefactor
      = c * (4 * Real.pi / Real.log 10) - (9 / (2 * Real.log 10)) * (c * (Real.log c / c)) -
          A * (c * c ^ (B - 1)) - Real.logb 10 connesProlatePrefactor := by ring
    _ = -(Real.logb 10 connesProlatePrefactor - 4 * Real.pi * c / Real.log 10 +
          9 * Real.log c / (2 * Real.log 10)) - A * c ^ B := by
      rw [hlogc, hcB]
      ring

/-! ### Part 3: Paley–Wiener Strip Scaling and Step-Size Power-Law Dichotomy on Primes -/

/-- Algebraic Paley–Wiener Sobolev decay exponent $\sigma_{\mathrm{eff}} T / (2\pi)$ associated to
an effective analyticity strip half-width $\sigma_{\mathrm{eff}}$ and archimedean integration
cutoff $T$ (note that the Galerkin interval is $[0, L]$ with $L = \log c$, not $[0, T]$; in
`arXiv:2605.20224v4`, the Note added in August 2026 withdrew this Paley–Wiener $T$-scaling
mechanism after the pre-registered $T$-variation test at $c = 23$ refuted proportionality in
$T$). -/
def paleyWienerExponent (σ_eff T : ℝ) : ℝ :=
  σ_eff * T / (2 * Real.pi)

/-- Definitional expansion of `paleyWienerExponent`. -/
theorem paleyWienerExponent_def (σ_eff T : ℝ) :
    paleyWienerExponent σ_eff T = σ_eff * T / (2 * Real.pi) :=
  rfl

/-- Doubling the truncation length $T \mapsto 2T$ doubles `paleyWienerExponent`. -/
theorem paleyWienerExponent_two_mul_right (σ_eff T : ℝ) :
    paleyWienerExponent σ_eff (2 * T) = 2 * paleyWienerExponent σ_eff T := by
  unfold paleyWienerExponent
  ring

/-- Scalar linearity of `paleyWienerExponent` in the archimedean integration cutoff $T$. -/
@[simp, grind =]
theorem paleyWienerExponent_mul_right (σ_eff k T : ℝ) :
    paleyWienerExponent σ_eff (k * T) = k * paleyWienerExponent σ_eff T := by
  unfold paleyWienerExponent
  ring

private lemma intervalIntegrable_rpow_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ p) MeasureTheory.volume a b := by
  refine (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_).intervalIntegrable
  exact ne_of_mem_of_not_mem hx (Set.notMem_uIcc_of_lt ha hb)

private lemma gap_mul_rpow_le_integral {a b α : ℝ} (ha : 0 < a) (hab : a ≤ b) (hα : 0 ≤ α) :
    (b - a) * b ^ (-α) ≤ ∫ x in a..b, x ^ (-α) := by
  have hb : 0 < b := ha.trans_le hab
  have hconst : (b - a) * b ^ (-α) = ∫ _ in a..b, b ^ (-α) := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst]
  refine intervalIntegral.integral_mono_on hab continuousOn_const.intervalIntegrable
    (intervalIntegrable_rpow_of_pos ha hb (-α)) fun x hx ↦ ?_
  exact Real.rpow_le_rpow_of_nonpos (ha.trans_le hx.1) hx.2 (neg_nonpos.mpr hα)

/-- Uniform partial-sum bound in the convergent regime $1 < \alpha$: for any strictly increasing
sequence $c : \mathbb{N} \to \mathbb{R}$ with $0 < c_0$,
$\sum_{n < N} (c_{n+1} - c_n) c_{n+1}^{-\alpha} \le c_0^{1 - \alpha} / (\alpha - 1)$. -/
theorem sum_range_gap_mul_rpow_le {c : ℕ → ℝ} (hc_mono : StrictMono c) (hc₀ : 0 < c 0)
    {α : ℝ} (hα : 1 < α) (N : ℕ) :
    ∑ n ∈ Finset.range N, (c (n + 1) - c n) * (c (n + 1)) ^ (-α) ≤
      (c 0) ^ (1 - α) / (α - 1) := by
  have hc_pos : ∀ n, 0 < c n := fun n ↦ hc₀.trans_le (hc_mono.monotone (Nat.zero_le n))
  have hstep : ∀ n, (c (n + 1) - c n) * (c (n + 1)) ^ (-α) ≤
      ((c n) ^ (1 - α) - (c (n + 1)) ^ (1 - α)) / (α - 1) := by
    intro n
    have hn : 0 < c n := hc_pos n
    have hn1 : 0 < c (n + 1) := hc_pos (n + 1)
    have hle : c n ≤ c (n + 1) := (hc_mono (Nat.lt_succ_self n)).le
    calc
      (c (n + 1) - c n) * (c (n + 1)) ^ (-α) ≤ ∫ x in c n..c (n + 1), x ^ (-α) :=
        gap_mul_rpow_le_integral hn hle (by linarith)
      _ = ((c (n + 1)) ^ (-α + 1) - (c n) ^ (-α + 1)) / (-α + 1) :=
        integral_rpow (Or.inr ⟨by linarith, Set.notMem_uIcc_of_lt hn hn1⟩)
      _ = ((c n) ^ (1 - α) - (c (n + 1)) ^ (1 - α)) / (α - 1) := by
        have h1 : -α + 1 = 1 - α := by ring
        have h2 : -α + 1 = -(α - 1) := by ring
        have hswap : ((c (n + 1)) ^ (-α + 1) - (c n) ^ (-α + 1)) / (-α + 1) =
            ((c (n + 1)) ^ (1 - α) - (c n) ^ (1 - α)) / (-(α - 1)) := by
          rw [← h1, ← h2]
        rw [hswap, div_neg]
        ring
  calc
    ∑ n ∈ Finset.range N, (c (n + 1) - c n) * (c (n + 1)) ^ (-α)
      ≤ ∑ n ∈ Finset.range N, ((c n) ^ (1 - α) - (c (n + 1)) ^ (1 - α)) / (α - 1) :=
      Finset.sum_le_sum fun n _ ↦ hstep n
    _ = (∑ n ∈ Finset.range N, ((c n) ^ (1 - α) - (c (n + 1)) ^ (1 - α))) / (α - 1) :=
      (Finset.sum_div _ _ _).symm
    _ = ((c 0) ^ (1 - α) - (c N) ^ (1 - α)) / (α - 1) := by
      rw [Finset.sum_range_sub']
    _ ≤ (c 0) ^ (1 - α) / (α - 1) := by
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      linarith [Real.rpow_pos_of_pos (hc_pos N) (1 - α)]

/-- Summability of the step-size power-law series $\sum_n (c_{n+1} - c_n) c_{n+1}^{-\alpha}$ in the
convergent regime $1 < \alpha$. -/
theorem summable_gap_mul_rpow {c : ℕ → ℝ} (hc_mono : StrictMono c) (hc₀ : 0 < c 0)
    {α : ℝ} (hα : 1 < α) :
    Summable (fun n ↦ (c (n + 1) - c n) * (c (n + 1)) ^ (-α)) := by
  refine summable_of_sum_range_le (fun n ↦ ?_) (sum_range_gap_mul_rpow_le hc_mono hc₀ hα)
  have hc_pos : 0 < c (n + 1) := hc₀.trans_le (hc_mono.monotone (Nat.zero_le (n + 1)))
  exact mul_nonneg (sub_nonneg.mpr (hc_mono (Nat.lt_succ_self n)).le)
    (Real.rpow_nonneg hc_pos.le (-α))

/-- Total infinite-series tail bound $\sum_{n=0}^\infty (c_{n+1} - c_n) c_{n+1}^{-\alpha} \le
c_0^{1-\alpha} / (\alpha - 1)$ for $1 < \alpha$. -/
theorem tsum_gap_mul_rpow_le {c : ℕ → ℝ} (hc_mono : StrictMono c) (hc₀ : 0 < c 0)
    {α : ℝ} (hα : 1 < α) :
    ∑' n, (c (n + 1) - c n) * (c (n + 1)) ^ (-α) ≤ (c 0) ^ (1 - α) / (α - 1) :=
  (summable_gap_mul_rpow hc_mono hc₀ hα).tsum_le_of_sum_range_le
    (sum_range_gap_mul_rpow_le hc_mono hc₀ hα)

/-- Positive asymptotic error floor in the convergent regime $1 < \alpha$: if each step reduces
$\log_{10}(\mathrm{err}_n)$ by at most $K (c_{n+1} - c_n) c_{n+1}^{-\alpha}$ with $0 \le K$, then
$\mathrm{err}_n$ is bounded below uniformly for all $n$ by
$\mathrm{err}_0 \cdot 10^{-K c_0^{1-\alpha}/(\alpha - 1)}$. -/
theorem err_floor_of_logb_step_le {c err : ℕ → ℝ} (hc_mono : StrictMono c) (hc₀ : 0 < c 0)
    {K α : ℝ} (hK : 0 ≤ K) (hα : 1 < α) (herr : ∀ n, 0 < err n)
    (hstep : ∀ n, Real.logb 10 (err n) - Real.logb 10 (err (n + 1)) ≤
      K * ((c (n + 1) - c n) * (c (n + 1)) ^ (-α))) (n : ℕ) :
    err 0 * (10 : ℝ) ^ (-K * (c 0) ^ (1 - α) / (α - 1)) ≤ err n := by
  have hsum : Real.logb 10 (err 0) - Real.logb 10 (err n) ≤
      K * ((c 0) ^ (1 - α) / (α - 1)) := by
    calc
      Real.logb 10 (err 0) - Real.logb 10 (err n)
        = ∑ k ∈ Finset.range n, (Real.logb 10 (err k) - Real.logb 10 (err (k + 1))) :=
        (Finset.sum_range_sub' (fun k ↦ Real.logb 10 (err k)) n).symm
      _ ≤ ∑ k ∈ Finset.range n, K * ((c (k + 1) - c k) * (c (k + 1)) ^ (-α)) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
      _ = K * ∑ k ∈ Finset.range n, (c (k + 1) - c k) * (c (k + 1)) ^ (-α) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ K * ((c 0) ^ (1 - α) / (α - 1)) :=
        mul_le_mul_of_nonneg_left (sum_range_gap_mul_rpow_le hc_mono hc₀ hα n) hK
  have hlog : Real.logb 10 (err 0) + (-K * (c 0) ^ (1 - α) / (α - 1)) ≤ Real.logb 10 (err n) := by
    have heq : -K * (c 0) ^ (1 - α) / (α - 1) = -(K * ((c 0) ^ (1 - α) / (α - 1))) := by ring
    linarith
  have hrpow := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 10)).mpr hlog
  rwa [Real.rpow_add (by norm_num : (0 : ℝ) < 10),
    Real.rpow_logb (by norm_num) (by norm_num) (herr 0),
    Real.rpow_logb (by norm_num) (by norm_num) (herr n)] at hrpow

/-- Under the hypotheses of `err_floor_of_logb_step_le`, the positive error sequence `err` cannot
converge to $0$. -/
theorem not_tendsto_err_zero_of_logb_step_le {c err : ℕ → ℝ}
    (hc_mono : StrictMono c) (hc₀ : 0 < c 0)
    {K α : ℝ} (hK : 0 ≤ K) (hα : 1 < α) (herr : ∀ n, 0 < err n)
    (hstep : ∀ n, Real.logb 10 (err n) - Real.logb 10 (err (n + 1)) ≤
      K * ((c (n + 1) - c n) * (c (n + 1)) ^ (-α))) :
    ¬ Filter.Tendsto err Filter.atTop (nhds 0) := by
  intro htend
  have hfloor_pos : 0 < err 0 * (10 : ℝ) ^ (-K * (c 0) ^ (1 - α) / (α - 1)) :=
    mul_pos (herr 0) (Real.rpow_pos_of_pos (by norm_num) _)
  have hle : err 0 * (10 : ℝ) ^ (-K * (c 0) ^ (1 - α) / (α - 1)) ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend
      (err_floor_of_logb_step_le hc_mono hc₀ hK hα herr hstep)
  exact hfloor_pos.not_ge hle

/-- Numerical enclosure certifying that the integral tail estimate
$381 \cdot 67^{1 - 1.48} / (1.48 - 1)$ for remaining orders of magnitude beyond $c_0 = 67$ lies
strictly in $(105, 106)$ ($\approx 105.48$). -/
theorem lateRegimeTailBound_mem_Ioo :
    381 * (67 : ℝ) ^ (1 - (37 / 25 : ℝ)) / ((37 / 25 : ℝ) - 1) ∈ Set.Ioo (105 : ℝ) 106 := by
  have hrpow_pos : 0 < (67 : ℝ) ^ (12 / 25 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow25 : ((67 : ℝ) ^ (12 / 25 : ℝ)) ^ (25 : ℕ) = (67 : ℝ) ^ (12 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 67)]
    norm_num
  have hlo67 : (15 / 2 : ℝ) < (67 : ℝ) ^ (12 / 25 : ℝ) := by
    by_contra! hle
    have hp : ((67 : ℝ) ^ (12 / 25 : ℝ)) ^ (25 : ℕ) ≤ (15 / 2 : ℝ) ^ (25 : ℕ) :=
      pow_le_pow_left₀ hrpow_pos.le hle 25
    rw [hpow25] at hp
    norm_num at hp
  have hhi67 : (67 : ℝ) ^ (12 / 25 : ℝ) < 151 / 20 := by
    by_contra! hge
    have hp : (151 / 20 : ℝ) ^ (25 : ℕ) ≤ ((67 : ℝ) ^ (12 / 25 : ℝ)) ^ (25 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hge 25
    rw [hpow25] at hp
    norm_num at hp
  have hsimp :
      381 * (67 : ℝ) ^ (1 - (37 / 25 : ℝ)) / ((37 / 25 : ℝ) - 1) =
        (3175 / 4 : ℝ) / (67 : ℝ) ^ (12 / 25 : ℝ) := by
    have hneg : (67 : ℝ) ^ (1 - (37 / 25 : ℝ)) = ((67 : ℝ) ^ (12 / 25 : ℝ))⁻¹ := by
      have hexp : (1 : ℝ) - 37 / 25 = -(12 / 25) := by ring
      rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 67)]
    rw [hneg]
    ring
  rw [Set.mem_Ioo, hsimp]
  constructor
  · rw [lt_div_iff₀ hrpow_pos]
    linarith
  · rw [div_lt_iff₀ hrpow_pos]
    linarith

/-- Single-step lower integral comparison under bounded multiplicative step ratio $b \le M a$:
for $0 < a \le b$, $0 < M$, and $0 < \alpha$,
$M^{-\alpha} \int_a^b x^{-\alpha}\,dx \le (b - a) b^{-\alpha}$. -/
theorem mul_integral_le_gap_mul_rpow {a b M α : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hM_pos : 0 < M) (hbM : b ≤ M * a) (hα : 0 < α) :
    M ^ (-α) * (∫ x in a..b, x ^ (-α)) ≤ (b - a) * b ^ (-α) := by
  have hb : 0 < b := ha.trans_le hab
  rw [← intervalIntegral.integral_const_mul]
  have hconst : (b - a) * b ^ (-α) = ∫ _ in a..b, b ^ (-α) := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst]
  refine intervalIntegral.integral_mono_on hab
    ((intervalIntegrable_rpow_of_pos ha hb (-α)).const_mul _)
    continuousOn_const.intervalIntegrable fun x hx ↦ ?_
  have hx_pos : 0 < x := ha.trans_le hx.1
  have hMx : b ≤ M * x := hbM.trans (mul_le_mul_of_nonneg_left hx.1 hM_pos.le)
  calc
    M ^ (-α) * x ^ (-α) = (M * x) ^ (-α) := (Real.mul_rpow hM_pos.le hx_pos.le).symm
    _ ≤ b ^ (-α) := Real.rpow_le_rpow_of_nonpos hb hMx (neg_nonpos.mpr hα.le)

private lemma sum_range_integral_rpow_eq {c : ℕ → ℝ} (hc_mono : StrictMono c) (hc₀ : 0 < c 0)
    (α : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, ∫ x in c n..c (n + 1), x ^ (-α) = ∫ x in c 0..c N, x ^ (-α) := by
  have hc_pos : ∀ k, 0 < c k := fun k ↦ hc₀.trans_le (hc_mono.monotone (Nat.zero_le k))
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih,
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_rpow_of_pos (hc_pos 0) (hc_pos N) (-α))
        (intervalIntegrable_rpow_of_pos (hc_pos N) (hc_pos (N + 1)) (-α))]

/-- Divergence of partial sums in the regime $0 < \alpha \le 1$: if $c$ is strictly increasing with
$0 < c_0$, $c_n \to \infty$, and $c_{n+1} \le M c_n$ for some $M > 1$, then
$\sum_{n < N} (c_{n+1} - c_n) c_{n+1}^{-\alpha} \to \infty$ as $N \to \infty$. -/
theorem tendsto_sum_range_gap_mul_rpow_atTop {c : ℕ → ℝ}
    (hc_mono : StrictMono c) (hc₀ : 0 < c 0)
    (hc_top : Filter.Tendsto c Filter.atTop Filter.atTop)
    (hM : ∃ M > 1, ∀ n, c (n + 1) ≤ M * c n)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    Filter.Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (c (n + 1) - c n) * (c (n + 1)) ^ (-α))
      Filter.atTop Filter.atTop := by
  obtain ⟨M, hM1, hcM⟩ := hM
  have hM_pos : 0 < M := by linarith
  have hc_pos : ∀ n, 0 < c n := fun n ↦ hc₀.trans_le (hc_mono.monotone (Nat.zero_le n))
  have hint_top : Filter.Tendsto (fun N ↦ ∫ x in c 0..c N, x ^ (-α)) Filter.atTop Filter.atTop := by
    rcases hα_le.eq_or_lt with rfl | hα_lt
    · have hlog_top :
          Filter.Tendsto (fun N ↦ Real.log (c N) - Real.log (c 0)) Filter.atTop Filter.atTop :=
        (Real.tendsto_log_atTop.comp hc_top).atTop_add tendsto_const_nhds
      refine hlog_top.congr fun N ↦ ?_
      have hcongr : ∫ x in c 0..c N, x ^ (-(1 : ℝ)) = ∫ x in c 0..c N, x⁻¹ :=
        intervalIntegral.integral_congr fun x _ ↦ Real.rpow_neg_one x
      rw [hcongr, integral_inv_of_pos hc₀ (hc_pos N), Real.log_div (hc_pos N).ne' hc₀.ne']
    · have hp_pos : 0 < 1 - α := sub_pos.mpr hα_lt
      have hrpow_top :
          Filter.Tendsto (fun N ↦ ((c N) ^ (1 - α) - (c 0) ^ (1 - α)) / (1 - α))
            Filter.atTop Filter.atTop :=
        (((tendsto_rpow_atTop hp_pos).comp hc_top).atTop_add
          tendsto_const_nhds).atTop_div_const hp_pos
      refine hrpow_top.congr fun N ↦ ?_
      rw [integral_rpow (Or.inr ⟨by linarith, Set.notMem_uIcc_of_lt hc₀ (hc_pos N)⟩)]
      have h1 : -α + 1 = 1 - α := by ring
      rw [h1]
  have hscaled_top :
      Filter.Tendsto (fun N ↦ M ^ (-α) * ∫ x in c 0..c N, x ^ (-α)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hM_pos (-α)) hint_top
  refine Filter.tendsto_atTop_mono (fun N ↦ ?_) hscaled_top
  rw [← sum_range_integral_rpow_eq hc_mono hc₀ α N, Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ ↦
    mul_integral_le_gap_mul_rpow (hc_pos n) (hc_mono (Nat.lt_succ_self n)).le hM_pos (hcM n) hα_pos

/-- Non-summability of $\sum_n (c_{n+1} - c_n) c_{n+1}^{-\alpha}$ in the regime $0 < \alpha \le 1$
under bounded multiplicative step ratio. -/
theorem not_summable_gap_mul_rpow_of_le_one {c : ℕ → ℝ}
    (hc_mono : StrictMono c) (hc₀ : 0 < c 0)
    (hc_top : Filter.Tendsto c Filter.atTop Filter.atTop)
    (hM : ∃ M > 1, ∀ n, c (n + 1) ≤ M * c n)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    ¬ Summable (fun n ↦ (c (n + 1) - c n) * (c (n + 1)) ^ (-α)) := by
  intro hsum
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_sum_range_gap_mul_rpow_atTop hc_mono hc₀ hc_top hM hα_pos hα_le) _
    hsum.hasSum.tendsto_sum_nat

/-- Full convergence $\mathrm{err}_n \to 0$ in the divergent regime $0 < \alpha \le 1$: if each
step reduces $\log_{10}(\mathrm{err}_n)$ by at least $K (c_{n+1} - c_n) c_{n+1}^{-\alpha}$ with
$0 < K$, then $\mathrm{err}_n \to 0$ as $n \to \infty$. -/
theorem tendsto_err_zero_of_logb_step_ge {c err : ℕ → ℝ}
    (hc_mono : StrictMono c) (hc₀ : 0 < c 0)
    (hc_top : Filter.Tendsto c Filter.atTop Filter.atTop)
    (hM : ∃ M > 1, ∀ n, c (n + 1) ≤ M * c n)
    {K α : ℝ} (hK : 0 < K) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (herr : ∀ n, 0 < err n)
    (hstep : ∀ n, K * ((c (n + 1) - c n) * (c (n + 1)) ^ (-α)) ≤
      Real.logb 10 (err n) - Real.logb 10 (err (n + 1))) :
    Filter.Tendsto err Filter.atTop (nhds 0) := by
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, (c (k + 1) - c k) * (c (k + 1)) ^ (-α)
  have hS_top : Filter.Tendsto S Filter.atTop Filter.atTop :=
    tendsto_sum_range_gap_mul_rpow_atTop hc_mono hc₀ hc_top hM hα_pos hα_le
  have hexp_bot :
      Filter.Tendsto (fun n ↦ Real.logb 10 (err 0) - K * S n) Filter.atTop Filter.atBot := by
    have hKS_top : Filter.Tendsto (fun n ↦ K * S n) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hK hS_top
    simpa [sub_eq_add_neg] using
      tendsto_const_nhds.add_atBot (Filter.tendsto_neg_atTop_atBot.comp hKS_top)
  have hbound_zero : Filter.Tendsto
      (fun n ↦ (10 : ℝ) ^ (Real.logb 10 (err 0) - K * S n)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_atBot_of_base_gt_one 10 (by norm_num)).comp hexp_bot
  refine squeeze_zero (fun n ↦ (herr n).le) (fun n ↦ ?_) hbound_zero
  have hsum : K * S n ≤ Real.logb 10 (err 0) - Real.logb 10 (err n) := by
    calc
      K * S n = ∑ k ∈ Finset.range n, K * ((c (k + 1) - c k) * (c (k + 1)) ^ (-α)) :=
        Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range n, (Real.logb 10 (err k) - Real.logb 10 (err (k + 1))) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
      _ = Real.logb 10 (err 0) - Real.logb 10 (err n) :=
        Finset.sum_range_sub' (fun k ↦ Real.logb 10 (err k)) n
  have hlog : Real.logb 10 (err n) ≤ Real.logb 10 (err 0) - K * S n := by linarith
  have hrpow := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 10)).mpr hlog
  rwa [Real.rpow_logb (by norm_num) (by norm_num) (herr n)] at hrpow

/-! #### Unconditional Specialization to the Sequence of Prime Numbers -/

private lemma infinite_setOfPred_prime : (Set.ofPred Nat.Prime).Infinite :=
  fun hf ↦ Nat.not_bddAbove_setOfPred_prime hf.bddAbove

/-- The sequence of prime cutoffs $n \mapsto p_{k_0 + n}$ (cast to $\mathbb{R}$) starting at prime
index $k_0$. -/
def primeCutoffSeq (k₀ n : ℕ) : ℝ :=
  (Nat.nth Nat.Prime (k₀ + n) : ℝ)

/-- Definitional expansion of `primeCutoffSeq`. -/
theorem primeCutoffSeq_def (k₀ n : ℕ) :
    primeCutoffSeq k₀ n = (Nat.nth Nat.Prime (k₀ + n) : ℝ) :=
  rfl

/-- Strict monotonicity of `primeCutoffSeq k₀`. -/
theorem strictMono_primeCutoffSeq (k₀ : ℕ) : StrictMono (primeCutoffSeq k₀) := by
  intro m n hmn
  exact Nat.cast_lt.mpr
    ((Nat.nth_strictMono infinite_setOfPred_prime) (Nat.add_lt_add_left hmn k₀))

/-- Positivity of the initial prime cutoff `primeCutoffSeq k₀ 0`. -/
theorem primeCutoffSeq_zero_pos (k₀ : ℕ) : 0 < primeCutoffSeq k₀ 0 := by
  rw [primeCutoffSeq, Nat.add_zero]
  exact Nat.cast_pos.mpr (Nat.nth_mem_of_infinite infinite_setOfPred_prime k₀).pos

/-- Unbounded growth `primeCutoffSeq k₀ n → ∞` as $n \to \infty$. -/
theorem tendsto_primeCutoffSeq_atTop (k₀ : ℕ) :
    Filter.Tendsto (primeCutoffSeq k₀) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
  rw [primeCutoffSeq]
  exact Nat.cast_le.mpr ((Nat.le_add_left n k₀).trans
    ((Nat.nth_strictMono infinite_setOfPred_prime).id_le (k₀ + n)))

/-- Bertrand's postulate bound $p_{k_0 + n + 1} \le 2 p_{k_0 + n}$ on consecutive prime cutoffs. -/
theorem primeCutoffSeq_succ_le_two_mul (k₀ n : ℕ) :
    primeCutoffSeq k₀ (n + 1) ≤ 2 * primeCutoffSeq k₀ n := by
  let m := k₀ + n
  have hm_prime : Nat.Prime (Nat.nth Nat.Prime m) :=
    Nat.nth_mem_of_infinite infinite_setOfPred_prime m
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime m) hm_prime.ne_zero
  have hnth_le_q : Nat.nth Nat.Prime (m + 1) ≤ q := by
    refine (Nat.isLeast_nth_of_infinite infinite_setOfPred_prime (m + 1)).2 ⟨hq_prime, ?_⟩
    intro k hk
    exact ((Nat.nth_strictMono infinite_setOfPred_prime).monotone
      (Nat.lt_succ_iff.mp hk)).trans_lt hq_gt
  have hnat : Nat.nth Nat.Prime (k₀ + (n + 1)) ≤ 2 * Nat.nth Nat.Prime (k₀ + n) := by
    simpa [m, Nat.add_assoc] using hnth_le_q.trans hq_le
  rw [primeCutoffSeq, primeCutoffSeq]
  exact_mod_cast hnat

/-- Exact power-law summability threshold for prime gaps: for any $\alpha > 0$ and any starting
prime index $k_0$, the series
$\sum_{n=0}^\infty (p_{k_0 + n + 1} - p_{k_0 + n}) p_{k_0 + n + 1}^{-\alpha}$ is summable if and
only if $1 < \alpha$. -/
theorem summable_primeGap_rpow_iff {α : ℝ} (hα : 0 < α) (k₀ : ℕ) :
    Summable (fun n ↦ (primeCutoffSeq k₀ (n + 1) - primeCutoffSeq k₀ n) *
      (primeCutoffSeq k₀ (n + 1)) ^ (-α)) ↔ 1 < α := by
  constructor
  · intro hsum
    by_contra! hle
    exact not_summable_gap_mul_rpow_of_le_one
      (strictMono_primeCutoffSeq k₀)
      (primeCutoffSeq_zero_pos k₀)
      (tendsto_primeCutoffSeq_atTop k₀)
      ⟨2, by norm_num, primeCutoffSeq_succ_le_two_mul k₀⟩
      hα hle hsum
  · exact summable_gap_mul_rpow (strictMono_primeCutoffSeq k₀) (primeCutoffSeq_zero_pos k₀)

end Papers.arxiv_2605_20224
