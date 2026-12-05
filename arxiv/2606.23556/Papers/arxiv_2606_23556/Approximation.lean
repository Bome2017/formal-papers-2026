module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Barvinok, "Computing Gaussian and exponential integrals in R^n", arXiv:2606.23556
(v3), https://arxiv.org/abs/2606.23556. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.23556/README.md. -/

public import PaperLib.Analysis.Complex.LipschitzLogBranch
public import Papers.arxiv_2606_23556.Defs

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Quantitative Complex Taylor Approximation and MGF Bounds

This module formalizes the relative-error predicate, additive and relative complex Taylor
approximation on closed discs and holomorphic images, parametric expectation differentiation and
moment formulas, and exponential moment-generating bounds under the standard Gaussian and symmetric
exponential product measures from Alexander Barvinok, *Computing Gaussian and exponential
integrals in $\mathbb{R}^n$* (`arXiv:2606.23556v3`).

## Main declarations

* `Papers.«arxiv-2606.23556».RelApprox`, `Papers.«arxiv-2606.23556».relApprox_def`,
  `Papers.«arxiv-2606.23556».relApprox_iff`, `Papers.«arxiv-2606.23556».RelApprox.refl`,
  `Papers.«arxiv-2606.23556».RelApprox.symm`,
  `Papers.«arxiv-2606.23556».RelApprox.ne_zero_left`,
  `Papers.«arxiv-2606.23556».RelApprox.ne_zero_right`,
  `Papers.«arxiv-2606.23556».RelApprox.const_mul`,
  `Papers.«arxiv-2606.23556».RelApprox.mono`,
  `Papers.«arxiv-2606.23556».RelApprox.norm_sub_le`: multiplicative complex relative-error
  predicate and its algebraic and metric API.
* `Papers.«arxiv-2606.23556».cauchy_coeff_bound`,
  `Papers.«arxiv-2606.23556».additive_taylor_approx_closedDisc`,
  `Papers.«arxiv-2606.23556».additive_taylor_approx_of_nat_ceil`: Cauchy coefficient bounds and
  additive Taylor polynomial approximation on closed discs.
* `Papers.«arxiv-2606.23556».holomorphic_log_branch_borelCaratheodory`,
  `Papers.«arxiv-2606.23556».relative_taylor_approx_closedDisc`,
  `Papers.«arxiv-2606.23556».log_deriv_triangular_recurrence`,
  `Papers.«arxiv-2606.23556».iteratedDeriv_log_branch_eq`,
  `Papers.«arxiv-2606.23556».relative_taylor_approx_domain`: Borel–Carathéodory logarithm-branch
  bounds, logarithmic-degree relative Taylor approximation, triangular derivative recurrence for
  `log ∘ g`, and holomorphic domain reduction.
* `Papers.«arxiv-2606.23556».expectationParam`,
  `Papers.«arxiv-2606.23556».expectationParam_def`,
  `Papers.«arxiv-2606.23556».expectationParam_zero`,
  `Papers.«arxiv-2606.23556».differentiableOn_expectationParam`,
  `Papers.«arxiv-2606.23556».iteratedDeriv_expectationParam_zero`,
  `Papers.«arxiv-2606.23556».relative_approx_expectationParam`: parameterized exponential
  expectations, holomorphicity on closed discs, moment formulas at zero, and relative Taylor
  approximation from moments.
* `Papers.«arxiv-2606.23556».gaussian_norm_integral_exp_le`,
  `Papers.«arxiv-2606.23556».gaussian_norm_integral_exp_le_of_isL2Lipschitz`,
  `Papers.«arxiv-2606.23556».integrable_exp_mul_sum_norm_stdGaussianPi`,
  `Papers.«arxiv-2606.23556».integrable_exp_mul_sum_norm_stdGaussianPi_of_family`,
  `Papers.«arxiv-2606.23556».gaussian_expectationParam_holomorphic_and_bound`: Gaussian MGF
  upper bounds, global exponential integrability, entire holomorphicity, and moment identities.
* `Papers.«arxiv-2606.23556».exponential_norm_integral_exp_le_of_isL1Lipschitz`,
  `Papers.«arxiv-2606.23556».exponential_norm_integral_exp_le`,
  `Papers.«arxiv-2606.23556».exponential_norm_integral_exp_le_of_family`,
  `Papers.«arxiv-2606.23556».exponential_expectationParam_holomorphic_and_bound`,
  `Papers.«arxiv-2606.23556».exponential_expectationParam_holomorphic_and_bound_of_family`:
  symmetric exponential MGF upper bound `2^n`, disc holomorphicity, and moment identities.

## Source correspondence

Corresponds to Section 1.1 (lines 42–43) and Section 2 (lines 164–309) of
`lipschitz.tex` (`arXiv:2606.23556v3`):

* Relative error definition (lines 42–43): `Papers.«arxiv-2606.23556».RelApprox` and its API.
* Section 2.1 (`(2.1.1)`, lines 170–183): `Papers.«arxiv-2606.23556».cauchy_coeff_bound`,
  `Papers.«arxiv-2606.23556».additive_taylor_approx_closedDisc`,
  `Papers.«arxiv-2606.23556».additive_taylor_approx_of_nat_ceil`.
* Section 2.2 (`(2.2.1)`–`(2.2.4)`, lines 185–210):
  `Papers.«arxiv-2606.23556».holomorphic_log_branch_borelCaratheodory`,
  `Papers.«arxiv-2606.23556».relative_taylor_approx_closedDisc`,
  `Papers.«arxiv-2606.23556».log_deriv_triangular_recurrence`,
  `Papers.«arxiv-2606.23556».iteratedDeriv_log_branch_eq`,
  `Papers.«arxiv-2606.23556».relative_taylor_approx_domain`.
* Section 2.3 (`(2.3.1)`–`(2.3.3)`, lines 212–227):
  `Papers.«arxiv-2606.23556».expectationParam`,
  `Papers.«arxiv-2606.23556».differentiableOn_expectationParam`,
  `Papers.«arxiv-2606.23556».iteratedDeriv_expectationParam_zero`,
  `Papers.«arxiv-2606.23556».relative_approx_expectationParam`.
* Section 2.4 (`(2.4.1)`, lines 228–254):
  `Papers.«arxiv-2606.23556».gaussian_norm_integral_exp_le`,
  `Papers.«arxiv-2606.23556».gaussian_norm_integral_exp_le_of_isL2Lipschitz`,
  `Papers.«arxiv-2606.23556».gaussian_expectationParam_holomorphic_and_bound`.
* Section 2.6 (`(2.6.1)`, lines 276–289):
  `Papers.«arxiv-2606.23556».exponential_norm_integral_exp_le_of_isL1Lipschitz`,
  `Papers.«arxiv-2606.23556».exponential_norm_integral_exp_le`,
  `Papers.«arxiv-2606.23556».exponential_norm_integral_exp_le_of_family`,
  `Papers.«arxiv-2606.23556».exponential_expectationParam_holomorphic_and_bound`,
  `Papers.«arxiv-2606.23556».exponential_expectationParam_holomorphic_and_bound_of_family`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2606_23556

/-! ### Relative error predicate -/

/-- Two complex numbers `z₁` and `z₂` approximate each other within relative error `ε` if there
exist complex logarithms `w₁` and `w₂` with `z₁ = Complex.exp w₁`, `z₂ = Complex.exp w₂`, and
`‖w₁ - w₂‖ ≤ ε`. -/
def RelApprox (ε : ℝ) (z₁ z₂ : ℂ) : Prop :=
  ∃ w₁ w₂ : ℂ, z₁ = Complex.exp w₁ ∧ z₂ = Complex.exp w₂ ∧ ‖w₁ - w₂‖ ≤ ε

theorem relApprox_def (ε : ℝ) (z₁ z₂ : ℂ) :
    RelApprox ε z₁ z₂ =
      (∃ w₁ w₂ : ℂ, z₁ = Complex.exp w₁ ∧ z₂ = Complex.exp w₂ ∧ ‖w₁ - w₂‖ ≤ ε) :=
  rfl

@[simp, grind =]
theorem relApprox_iff (ε : ℝ) (z₁ z₂ : ℂ) :
    RelApprox ε z₁ z₂ ↔
      ∃ w₁ w₂ : ℂ, z₁ = Complex.exp w₁ ∧ z₂ = Complex.exp w₂ ∧ ‖w₁ - w₂‖ ≤ ε :=
  Iff.rfl

theorem RelApprox.refl {ε : ℝ} {z : ℂ} (hz : z ≠ 0) (hε : 0 ≤ ε) : RelApprox ε z z :=
  ⟨Complex.log z, Complex.log z, (Complex.exp_log hz).symm, (Complex.exp_log hz).symm, by
    simpa only [sub_self, norm_zero] using hε⟩

theorem RelApprox.symm {ε : ℝ} {z₁ z₂ : ℂ} (h : RelApprox ε z₁ z₂) : RelApprox ε z₂ z₁ := by
  obtain ⟨w₁, w₂, h1, h2, hle⟩ := h
  exact ⟨w₂, w₁, h2, h1, by rw [norm_sub_rev]; exact hle⟩

theorem RelApprox.ne_zero_left {ε : ℝ} {z₁ z₂ : ℂ} (h : RelApprox ε z₁ z₂) : z₁ ≠ 0 := by
  obtain ⟨w₁, _, rfl, _, _⟩ := h
  exact Complex.exp_ne_zero w₁

theorem RelApprox.ne_zero_right {ε : ℝ} {z₁ z₂ : ℂ} (h : RelApprox ε z₁ z₂) : z₂ ≠ 0 :=
  h.symm.ne_zero_left

theorem RelApprox.mono {ε₁ ε₂ : ℝ} {z₁ z₂ : ℂ} (h : RelApprox ε₁ z₁ z₂) (hε : ε₁ ≤ ε₂) :
    RelApprox ε₂ z₁ z₂ := by
  obtain ⟨w₁, w₂, h1, h2, hle⟩ := h
  exact ⟨w₁, w₂, h1, h2, hle.trans hε⟩

theorem RelApprox.const_mul {ε : ℝ} {z₁ z₂ c : ℂ} (h : RelApprox ε z₁ z₂) (hc : c ≠ 0) :
    RelApprox ε (c * z₁) (c * z₂) := by
  obtain ⟨w₁, w₂, rfl, rfl, hle⟩ := h
  refine ⟨Complex.log c + w₁, Complex.log c + w₂, ?_, ?_, ?_⟩
  · rw [Complex.exp_add, Complex.exp_log hc]
  · rw [Complex.exp_add, Complex.exp_log hc]
  · simpa only [add_sub_add_left_eq_sub] using hle

/-- If `z₁` and `z₂` approximate each other within relative error `ε ≤ 1`, then
`‖z₁ - z₂‖ ≤ 2 * ε * ‖z₂‖`. -/
theorem RelApprox.norm_sub_le {ε : ℝ} {z₁ z₂ : ℂ} (h : RelApprox ε z₁ z₂) (hε : ε ≤ 1) :
    ‖z₁ - z₂‖ ≤ 2 * ε * ‖z₂‖ := by
  obtain ⟨w₁, w₂, rfl, rfl, hle⟩ := h
  have hfactor : Complex.exp w₁ - Complex.exp w₂ =
      (Complex.exp (w₁ - w₂) - 1) * Complex.exp w₂ := by
    rw [Complex.exp_sub, sub_mul, div_mul_cancel₀ _ (Complex.exp_ne_zero w₂), one_mul]
  rw [hfactor, norm_mul]
  have h1 : ‖Complex.exp (w₁ - w₂) - 1‖ ≤ 2 * ε :=
    (Complex.norm_exp_sub_one_le (hle.trans hε)).trans (by gcongr)
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-! ### Section 2.1: Additive Taylor approximation on a closed disc -/

/-- Cauchy coefficient estimate on `Metric.closedBall 0 ρ`: if `0 < ρ`, `f` is complex
differentiable on `Metric.closedBall 0 ρ`, and `‖f z‖ ≤ M` for all `z ∈ Metric.closedBall 0 ρ`,
then `‖iteratedDeriv l f 0 / (Nat.factorial l : ℂ)‖ ≤ M / ρ ^ l`. -/
theorem cauchy_coeff_bound {f : ℂ → ℂ} {ρ M : ℝ} (l : ℕ)
    (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (Metric.closedBall 0 ρ))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, ‖f z‖ ≤ M) :
    ‖iteratedDeriv l f 0 / (Nat.factorial l : ℂ)‖ ≤ M / ρ ^ l :=
  Complex.norm_iteratedDeriv_div_factorial_le_of_differentiableOn l hρ hf hM

/-- Additive Taylor remainder bound at `1` on `Metric.closedBall 0 ρ`: for `1 < ρ`, if `f` is
complex differentiable on `Metric.closedBall 0 ρ` and bounded in norm by `M`, then
`‖f 1 - Complex.taylorSum k f 0 1‖ ≤ M / ((ρ - 1) * ρ ^ k)`. -/
theorem additive_taylor_approx_closedDisc {f : ℂ → ℂ} {ρ M : ℝ} (k : ℕ)
    (hρ : 1 < ρ) (hf : DifferentiableOn ℂ f (Metric.closedBall 0 ρ))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, ‖f z‖ ≤ M) :
    ‖f 1 - Complex.taylorSum k f 0 1‖ ≤ M / ((ρ - 1) * ρ ^ k) := by
  have hρ_pos : 0 < ρ := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 (Metric.mem_closedBall_self hρ_pos.le))
  have hcl : DiffContOnCl ℂ f (Metric.ball 0 ρ) :=
    ⟨hf.mono Metric.ball_subset_closedBall,
      hf.continuousOn.mono (by rw [closure_ball (0 : ℂ) hρ_pos.ne'])⟩
  exact Complex.norm_sub_taylorSum_le_of_closedBall k hρ hM0 hcl hM

/-- Logarithmic degree bound for additive Taylor approximation at `1`: for `1 < ρ`, `0 < M`, and
`0 < ε`, any degree `k ≥ Nat.ceil (Real.log (M / ((ρ - 1) * ε)) / Real.log ρ)` satisfies
`‖f 1 - Complex.taylorSum k f 0 1‖ ≤ ε`. -/
theorem additive_taylor_approx_of_nat_ceil {f : ℂ → ℂ} {ρ M ε : ℝ} {k : ℕ}
    (hρ : 1 < ρ) (hM0 : 0 < M) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 ρ))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, ‖f z‖ ≤ M)
    (hk : Nat.ceil (Real.log (M / ((ρ - 1) * ε)) / Real.log ρ) ≤ k) :
    ‖f 1 - Complex.taylorSum k f 0 1‖ ≤ ε := by
  have hρ_pos : 0 < ρ := by linarith
  have hcl : DiffContOnCl ℂ f (Metric.ball 0 ρ) :=
    ⟨hf.mono Metric.ball_subset_closedBall,
      hf.continuousOn.mono (by rw [closure_ball (0 : ℂ) hρ_pos.ne'])⟩
  exact Complex.exists_nat_norm_sub_taylorSum_le hρ hM0 hε hcl hM hk

/-! ### Section 2.2: Relative Taylor approximation, triangular recurrence, and domain reduction -/

/-- Holomorphic logarithm branch with Borel–Carathéodory bound on
`Metric.closedBall 0 ((ρ + 1) / 2)`: for `1 < ρ` and `1 < M`, if `g` is complex differentiable and
nonvanishing on `Metric.closedBall 0 ρ` with `g 0 = 1` and `‖g z‖ ≤ M`, then there exists `f`
complex differentiable on `Metric.ball 0 ρ` with `f 0 = 0`,
`Set.EqOn (Complex.exp ∘ f) g (Metric.ball 0 ρ)`, and
`‖f z‖ ≤ (2 * ρ + 2) / (ρ - 1) * Real.log M` for all `z ∈ Metric.closedBall 0 ((ρ + 1) / 2)`. -/
theorem holomorphic_log_branch_borelCaratheodory {g : ℂ → ℂ} {ρ M : ℝ}
    (hρ : 1 < ρ) (hM1 : 1 < M)
    (hg : DifferentiableOn ℂ g (Metric.closedBall 0 ρ)) (hg0 : g 0 = 1)
    (hg_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, g z ≠ 0 ∧ ‖g z‖ ≤ M) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 ρ) ∧ f 0 = 0 ∧
      Set.EqOn (Complex.exp ∘ f) g (Metric.ball 0 ρ) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) ((ρ + 1) / 2),
        ‖f z‖ ≤ (2 * ρ + 2) / (ρ - 1) * Real.log M :=
  Complex.exists_holomorphic_log_branch_borelCaratheodory hρ hM1 hg hg0 hg_bound

/-- Relative Taylor approximation of a nonvanishing holomorphic function on `Metric.closedBall 0 ρ`:
for `1 < ρ`, `1 < M`, and `0 < ε`, the normalized holomorphic logarithm branch `f` of `g` on
`Metric.ball 0 ρ` admits
`k ≤ Nat.ceil (Real.log ((4 * (ρ + 1) * Real.log M) / ((ρ - 1) ^ 2 * ε)) /`
`Real.log ((ρ + 1) / 2))` such that
`RelApprox ε (Complex.exp (Complex.taylorSum k f 0 1)) (g 1)`. -/
theorem relative_taylor_approx_closedDisc {g : ℂ → ℂ} {ρ M ε : ℝ}
    (hρ : 1 < ρ) (hM1 : 1 < M) (hε : 0 < ε)
    (hg : DifferentiableOn ℂ g (Metric.closedBall 0 ρ)) (hg0 : g 0 = 1)
    (hg_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, g z ≠ 0 ∧ ‖g z‖ ≤ M) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 ρ) ∧ f 0 = 0 ∧
      Set.EqOn (Complex.exp ∘ f) g (Metric.ball 0 ρ) ∧
      ∃ k : ℕ,
        k ≤ Nat.ceil (Real.log ((4 * (ρ + 1) * Real.log M) / ((ρ - 1) ^ 2 * ε)) /
          Real.log ((ρ + 1) / 2)) ∧
        RelApprox ε (Complex.exp (Complex.taylorSum k f 0 1)) (g 1) := by
  obtain ⟨f, hf_diff, hf0, hf_eq, k, hk_le, happrox⟩ :=
    Complex.exists_taylorSum_relApprox_of_nonvanishing hρ hM1 hε hg hg0 hg_bound
  have h1_ball : (1 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
    simpa [Metric.mem_ball, dist_zero_right] using hρ
  refine ⟨f, hf_diff, hf0, hf_eq, k, hk_le,
    ⟨Complex.taylorSum k f 0 1, f 1, rfl, (hf_eq h1_ball).symm, ?_⟩⟩
  rw [norm_sub_rev]
  exact happrox

/-- Triangular recurrence for iterated derivatives of `g = Complex.exp ∘ f` at `0` on an open
neighborhood `U` of `0`. -/
theorem log_deriv_triangular_recurrence {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hfg : Set.EqOn (Complex.exp ∘ f) g U) (k : ℕ) :
    iteratedDeriv (k + 1) g 0 =
      ∑ l ∈ Finset.range (k + 1),
        (Nat.choose k l : ℂ) * iteratedDeriv (k + 1 - l) f 0 * iteratedDeriv l g 0 :=
  Complex.iteratedDeriv_comp_exp_succ hU h0 hf hg (fun _ hz ↦ hfg hz) k

/-- Explicit triangular back-substitution for the `(k + 1)`-th derivative of a logarithm branch
`f` at `0` when `g 0 = 1`. -/
theorem iteratedDeriv_log_branch_eq {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hfg : Set.EqOn (Complex.exp ∘ f) g U) (hg0 : g 0 = 1) (k : ℕ) :
    iteratedDeriv (k + 1) f 0 =
      iteratedDeriv (k + 1) g 0 -
        ∑ l ∈ Finset.Ico 1 (k + 1),
          (Nat.choose k l : ℂ) * iteratedDeriv (k + 1 - l) f 0 * iteratedDeriv l g 0 := by
  have hrec := log_deriv_triangular_recurrence hU h0 hf hg hfg k
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ k)] at hrec
  have hbot :
      (Nat.choose k 0 : ℂ) * iteratedDeriv (k + 1 - 0) f 0 * iteratedDeriv 0 g 0 =
        iteratedDeriv (k + 1) f 0 := by
    simp [hg0]
  rw [hbot] at hrec
  exact eq_sub_of_add_eq hrec.symm

/-- Relative Taylor approximation of `g 1` via a holomorphic map `φ` sending
`Metric.closedBall 0 ρ` into a domain `U` on which `g` is complex differentiable, nonvanishing,
normalized by `g 0 = 1`, and bounded in norm by `M > 1`. -/
theorem relative_taylor_approx_domain {U : Set ℂ} {g φ : ℂ → ℂ} {ρ M ε : ℝ}
    (hρ : 1 < ρ) (hM1 : 1 < M) (hε : 0 < ε)
    (hg : DifferentiableOn ℂ g U) (hg0 : g 0 = 1)
    (hg_bound : ∀ w ∈ U, g w ≠ 0 ∧ ‖g w‖ ≤ M)
    (hφ : DifferentiableOn ℂ φ (Metric.closedBall 0 ρ))
    (hmap : Set.MapsTo φ (Metric.closedBall 0 ρ) U)
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 ρ) ∧ f 0 = 0 ∧
      Set.EqOn (Complex.exp ∘ f) (g ∘ φ) (Metric.ball 0 ρ) ∧
      ∃ k : ℕ,
        k ≤ Nat.ceil (Real.log ((4 * (ρ + 1) * Real.log M) / ((ρ - 1) ^ 2 * ε)) /
          Real.log ((ρ + 1) / 2)) ∧
        RelApprox ε (Complex.exp (Complex.taylorSum k f 0 1)) (g 1) := by
  obtain ⟨f, hf_diff, hf0, hf_eq, hf1_eq, k, hk_le, happrox⟩ :=
    Complex.exists_taylorSum_relApprox_comp_closedBall
      hρ hM1 hε hg hg0 hg_bound hφ hmap hφ0 hφ1
  refine ⟨f, hf_diff, hf0, hf_eq, k, hk_le,
    ⟨Complex.taylorSum k f 0 1, f 1, rfl, hf1_eq.symm, ?_⟩⟩
  rw [norm_sub_rev]
  exact happrox

/-! ### Section 2.3: Approximating expectations from moments -/

/-- Parameterized exponential expectation
`F(lam) = ∫ x, Complex.exp (lam * ∑ i : Fin m, ϕ i x) ∂μ`. -/
noncomputable def expectationParam {n m : ℕ} (μ : Measure (Fin n → ℝ))
    (ϕ : Fin m → (Fin n → ℝ) → ℂ) (lam : ℂ) : ℂ :=
  ∫ x, Complex.exp (lam * ∑ i : Fin m, ϕ i x) ∂μ

theorem expectationParam_def {n m : ℕ} (μ : Measure (Fin n → ℝ))
    (ϕ : Fin m → (Fin n → ℝ) → ℂ) (lam : ℂ) :
    expectationParam μ ϕ lam = ∫ x, Complex.exp (lam * ∑ i : Fin m, ϕ i x) ∂μ :=
  rfl

@[simp]
theorem expectationParam_zero {n m : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (ϕ : Fin m → (Fin n → ℝ) → ℂ) :
    expectationParam μ ϕ 0 = 1 := by
  simp [expectationParam_def]

private lemma integrable_sum_pow_of_integrable_exp_sum_norm {n m : ℕ}
    {μ : Measure (Fin n → ℝ)} {ϕ : Fin m → (Fin n → ℝ) → ℂ} {R : ℝ} (hR : 0 < R)
    (hϕ_meas : ∀ i : Fin m, AEStronglyMeasurable (ϕ i) μ)
    (hint : Integrable (fun x ↦ Real.exp (R * ∑ i : Fin m, ‖ϕ i x‖)) μ) (k : ℕ) :
    Integrable (fun x ↦ (∑ i : Fin m, ϕ i x) ^ k) μ := by
  have hS_meas : AEStronglyMeasurable (fun x ↦ ∑ i : Fin m, ϕ i x) μ :=
    (Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ hϕ_meas i).congr
      (.of_forall fun x ↦ Finset.sum_apply x Finset.univ ϕ)
  refine (hint.const_mul ((Nat.factorial k : ℝ) / R ^ k)).mono' (hS_meas.pow k)
    (.of_forall fun x ↦ ?_)
  set N : ℝ := ∑ i : Fin m, ‖ϕ i x‖
  have hN_nonneg : 0 ≤ N := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hRN_nonneg : 0 ≤ R * N := mul_nonneg hR.le hN_nonneg
  have hpow_le : (R * N) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (R * N) :=
    Real.pow_div_factorial_le_exp (R * N) hRN_nonneg k
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hNk_le : N ^ k ≤ ((Nat.factorial k : ℝ) / R ^ k) * Real.exp (R * N) := by
    rw [mul_pow, mul_div_assoc] at hpow_le
    calc N ^ k
        = ((Nat.factorial k : ℝ) / R ^ k) * (R ^ k * (N ^ k / (Nat.factorial k : ℝ))) := by
          rw [← mul_div_assoc, div_mul_div_comm, mul_comm (R ^ k) (N ^ k),
            ← mul_assoc, mul_comm (Nat.factorial k : ℝ) (N ^ k), mul_assoc (N ^ k),
            mul_comm (Nat.factorial k : ℝ) (R ^ k),
            mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero k hR.ne') hfac_pos.ne')]
      _ ≤ ((Nat.factorial k : ℝ) / R ^ k) * Real.exp (R * N) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
  calc ‖(∑ i : Fin m, ϕ i x) ^ k‖
      = ‖∑ i : Fin m, ϕ i x‖ ^ k := norm_pow _ k
    _ ≤ N ^ k := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) k
    _ ≤ ((Nat.factorial k : ℝ) / R ^ k) * Real.exp (R * N) := hNk_le

private lemma hasFPowerSeriesOnBall_expectationParam {n m : ℕ}
    {μ : Measure (Fin n → ℝ)} {ϕ : Fin m → (Fin n → ℝ) → ℂ} {lam : ℂ} {R r₀ : ℝ}
    (hR : 0 < R) (hr₀ : 0 < r₀) (hbound : ‖lam‖ * r₀ < R)
    (hϕ_meas : ∀ i : Fin m, AEStronglyMeasurable (ϕ i) μ)
    (hint : Integrable (fun x ↦ Real.exp (R * ∑ i : Fin m, ‖ϕ i x‖)) μ) :
    HasFPowerSeriesOnBall (fun z ↦ expectationParam μ ϕ (lam * z))
      (FormalMultilinearSeries.ofScalars ℂ fun k ↦
        lam ^ k * (∫ x, (∑ i : Fin m, ϕ i x) ^ k ∂μ) / (Nat.factorial k : ℂ))
      0 (ENNReal.ofReal r₀) := by
  let S : (Fin n → ℝ) → ℂ := fun x ↦ ∑ i : Fin m, ϕ i x
  let N : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin m, ‖ϕ i x‖
  let c : ℕ → ℂ := fun k ↦ lam ^ k * (∫ x, (S x) ^ k ∂μ) / (Nat.factorial k : ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  let rNN : ℝ≥0 := ⟨r₀, hr₀.le⟩
  have hr_eq : (rNN : ℝ≥0∞) = ENNReal.ofReal r₀ := (ENNReal.ofReal_eq_coe_nnreal hr₀.le).symm
  have hN_meas : AEStronglyMeasurable N μ :=
    (Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ (hϕ_meas i).norm).congr
      (.of_forall fun x ↦ Finset.sum_apply x Finset.univ (fun i y ↦ ‖ϕ i y‖))
  have hN_nonneg : ∀ x, 0 ≤ N x := fun x ↦ Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hS_le_N : ∀ x, ‖S x‖ ≤ N x := fun x ↦ norm_sum_le _ _
  have hSk_int : ∀ k : ℕ, Integrable (fun x ↦ (S x) ^ k) μ :=
    integrable_sum_pow_of_integrable_exp_sum_norm hR hϕ_meas hint
  have hR0 : R ≠ 0 := hR.ne'
  have hterm_int : ∀ k : ℕ,
      Integrable (fun x ↦ ((‖lam‖ * r₀) * N x) ^ k / (Nat.factorial k : ℝ)) μ := by
    intro k
    have h1 : (fun x ↦ ((‖lam‖ * r₀) * N x) ^ k / (Nat.factorial k : ℝ)) =
        fun x ↦ (((‖lam‖ * r₀) / R) ^ k) * ((R * N x) ^ k * (Nat.factorial k : ℝ)⁻¹) := by
      ext x
      rw [div_pow, mul_pow, mul_pow, ← div_eq_mul_inv, div_mul_div_comm,
        mul_pow R (N x) k, ← mul_assoc (‖lam‖ ^ k * r₀ ^ k),
        mul_comm (‖lam‖ ^ k * r₀ ^ k) (R ^ k), mul_assoc (R ^ k),
        mul_div_mul_left _ _ (pow_ne_zero k hR0)]
    rw [h1]
    have hasm : AEStronglyMeasurable
        (fun x ↦ (((‖lam‖ * r₀) / R) ^ k) * ((R * N x) ^ k * (Nat.factorial k : ℝ)⁻¹)) μ :=
      (((hN_meas.const_mul R).pow k).mul_const (Nat.factorial k : ℝ)⁻¹).const_mul _
    refine (hint.const_mul (((‖lam‖ * r₀) / R) ^ k)).mono' hasm (.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ ((‖lam‖ * r₀) / R) ^ k * ((R * N x) ^ k * (Nat.factorial k : ℝ)⁻¹) := by
      positivity
    rw [Real.norm_of_nonneg hnn, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (Real.pow_div_factorial_le_exp (R * N x) (mul_nonneg hR.le (hN_nonneg x)) k)
      (by positivity)
  have hrad : (rNN : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound (∫ x, Real.exp (R * N x) ∂μ) fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hnorm_c : ‖c k‖ * r₀ ^ k ≤
        ∫ x, ((‖lam‖ * r₀) * N x) ^ k / (Nat.factorial k : ℝ) ∂μ := by
      calc ‖c k‖ * r₀ ^ k
          = (‖lam‖ ^ k * ‖∫ x, (S x) ^ k ∂μ‖ / (Nat.factorial k : ℝ)) * r₀ ^ k := by
            simp only [c, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
        _ ≤ (‖lam‖ ^ k * (∫ x, ‖(S x) ^ k‖ ∂μ) / (Nat.factorial k : ℝ)) * r₀ ^ k := by
            gcongr
            exact norm_integral_le_integral_norm _
        _ = ((‖lam‖ * r₀) ^ k / (Nat.factorial k : ℝ)) * ∫ x, ‖S x‖ ^ k ∂μ := by
            simp_rw [norm_pow]
            ring_nf
        _ = ∫ x, ((‖lam‖ * r₀) ^ k / (Nat.factorial k : ℝ)) * ‖S x‖ ^ k ∂μ :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ x, ((‖lam‖ * r₀) ^ k / (Nat.factorial k : ℝ)) * (N x) ^ k ∂μ := by
            have hleft_int : Integrable
                (fun x ↦ ((‖lam‖ * r₀) ^ k / (Nat.factorial k : ℝ)) * ‖S x‖ ^ k) μ :=
              ((hSk_int k).norm.const_mul ((‖lam‖ * r₀) ^ k / (Nat.factorial k : ℝ))).congr
                (.of_forall fun x ↦ by simp [norm_pow])
            have hright_int : Integrable
                (fun x ↦ ((‖lam‖ * r₀) ^ k / (Nat.factorial k : ℝ)) * (N x) ^ k) μ :=
              (hterm_int k).congr (.of_forall fun x ↦ by ring_nf)
            refine integral_mono hleft_int hright_int fun x ↦ ?_
            gcongr
            exact hS_le_N x
        _ = ∫ x, ((‖lam‖ * r₀) * N x) ^ k / (Nat.factorial k : ℝ) ∂μ := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            ring_nf
    refine hnorm_c.trans (integral_mono (hterm_int k) hint fun x ↦ ?_)
    have h1 : ((‖lam‖ * r₀) * N x) ^ k / (Nat.factorial k : ℝ) ≤
        (R * N x) ^ k / (Nat.factorial k : ℝ) := by
      gcongr
    exact h1.trans (Real.pow_div_factorial_le_exp (R * N x) (mul_nonneg hR.le (hN_nonneg x)) k)
  rw [← hr_eq]
  have hrNN_pos : (0 : ℝ≥0) < rNN := hr₀
  refine ⟨hrad, ENNReal.coe_pos.mpr hrNN_pos, ?_⟩
  intro z hz
  rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right] at hz
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  let F : ℕ → (Fin n → ℝ) → ℂ := fun k x ↦
    ((lam * S x) ^ k / (Nat.factorial k : ℂ)) * z ^ k
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦ by
    have hrew : F k = fun x ↦ (lam ^ k / (Nat.factorial k : ℂ) * z ^ k) * (S x) ^ k := by
      ext x
      simp only [F]
      ring
    rw [hrew]
    exact (hSk_int k).const_mul _
  let θ : ℝ := (‖lam‖ * r₀) / R
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one hR).mpr hbound
  have hF_sum : Summable (fun k : ℕ ↦ ∫ x, ‖F k x‖ ∂μ) := by
    have hgeom : Summable (fun k : ℕ ↦ θ ^ k * ∫ x, Real.exp (R * N x) ∂μ) :=
      (summable_geometric_of_lt_one hθ0 hθ1).mul_right _
    refine Summable.of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
    rw [← integral_const_mul]
    refine integral_mono (hF_int k).norm (hint.const_mul (θ ^ k)) fun x ↦ ?_
    calc ‖F k x‖
        = ((‖lam‖ * ‖z‖) * ‖S x‖) ^ k / (Nat.factorial k : ℝ) := by
          simp only [F, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
          ring_nf
      _ ≤ ((‖lam‖ * r₀) * N x) ^ k / (Nat.factorial k : ℝ) := by
          gcongr
          · exact hz.le
          · exact hS_le_N x
      _ = θ ^ k * ((R * N x) ^ k / (Nat.factorial k : ℝ)) := by
          simp only [θ]
          rw [div_pow, mul_pow, mul_pow, div_mul_div_comm,
            mul_pow R (N x) k, ← mul_assoc (‖lam‖ ^ k * r₀ ^ k),
            mul_comm (‖lam‖ ^ k * r₀ ^ k) (R ^ k), mul_assoc (R ^ k),
            mul_div_mul_left _ _ (pow_ne_zero k hR0)]
      _ ≤ θ ^ k * Real.exp (R * N x) :=
          mul_le_mul_of_nonneg_left
            (Real.pow_div_factorial_le_exp (R * N x) (mul_nonneg hR.le (hN_nonneg x)) k)
            (by positivity)
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hterm_eq : (fun k : ℕ ↦ ∫ x, F k x ∂μ) = fun k : ℕ ↦ c k * z ^ k := by
    ext k
    have hrew : F k = fun x ↦ (lam ^ k / (Nat.factorial k : ℂ) * z ^ k) * (S x) ^ k := by
      ext x
      simp only [F]
      ring_nf
    rw [hrew, integral_const_mul]
    simp only [c]
    ring_nf
  have htsum_eq : (∫ x, ∑' k : ℕ, F k x ∂μ) = expectationParam μ ϕ (lam * z) := by
    rw [expectationParam_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hexp : ∑' k : ℕ, F k x = ∑' k : ℕ, ((lam * z) * S x) ^ k / (Nat.factorial k : ℂ) := by
      refine tsum_congr fun k ↦ ?_
      simp only [F]
      ring
    dsimp only
    rw [hexp, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [hterm_eq, htsum_eq] at hsum_int
  exact hsum_int

/-- Holomorphicity of `z ↦ expectationParam μ ϕ (lam * z)` on `Metric.closedBall 0 ρ` under
dominated exponential integrability `Integrable (fun x ↦ Real.exp (R * ∑ i, ‖ϕ i x‖)) μ`
with `‖lam‖ * ρ < R` (`0 < R`). -/
theorem differentiableOn_expectationParam {n m : ℕ}
    (μ : Measure (Fin n → ℝ)) (ϕ : Fin m → (Fin n → ℝ) → ℂ) (lam : ℂ) {ρ R : ℝ}
    (hR : 0 < R) (hρ : ‖lam‖ * ρ < R)
    (hϕ_meas : ∀ i : Fin m, AEStronglyMeasurable (ϕ i) μ)
    (hint : Integrable (fun x ↦ Real.exp (R * ∑ i : Fin m, ‖ϕ i x‖)) μ) :
    DifferentiableOn ℂ (fun z ↦ expectationParam μ ϕ (lam * z)) (Metric.closedBall 0 ρ) := by
  by_cases hρ0 : ρ < 0
  · intro z hz
    exfalso
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    linarith [norm_nonneg z]
  · push Not at hρ0
    let r₀ : ℝ := if lam = 0 then ρ + 1 else (ρ + R / ‖lam‖) / 2
    have hr₀_pos : 0 < r₀ := by
      by_cases hlam : lam = 0
      · simp [r₀, hlam]; linarith
      · have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
        have hlt : ρ < R / ‖lam‖ := (lt_div_iff₀' hlam_pos).mpr hρ
        simp only [r₀, hlam, ↓reduceIte]
        linarith
    have hρ_lt_r₀ : ρ < r₀ := by
      by_cases hlam : lam = 0
      · simp [r₀, hlam]
      · have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
        have hlt : ρ < R / ‖lam‖ := (lt_div_iff₀' hlam_pos).mpr hρ
        simp only [r₀, hlam, ↓reduceIte]
        linarith
    have hbound : ‖lam‖ * r₀ < R := by
      by_cases hlam : lam = 0
      · simp [r₀, hlam, hR]
      · have hlam_ne : ‖lam‖ ≠ 0 := norm_ne_zero_iff.mpr hlam
        simp only [r₀, hlam, ↓reduceIte]
        have heq : ‖lam‖ * ((ρ + R / ‖lam‖) / 2) = (‖lam‖ * ρ + R) / 2 := by
          rw [← mul_div_assoc, mul_add, mul_div_cancel₀ _ hlam_ne]
        linarith
    have hp := hasFPowerSeriesOnBall_expectationParam hR hr₀_pos hbound hϕ_meas hint
    have hball_eq : Metric.eball (0 : ℂ) (ENNReal.ofReal r₀) = Metric.ball (0 : ℂ) r₀ := by
      rw [ENNReal.ofReal_eq_coe_nnreal hr₀_pos.le, Metric.eball_coe]
      rfl
    have hdiff_ball : DifferentiableOn ℂ (fun z ↦ expectationParam μ ϕ (lam * z))
        (Metric.ball 0 r₀) := by
      simpa [hball_eq] using hp.differentiableOn
    exact hdiff_ball.mono (Metric.closedBall_subset_ball hρ_lt_r₀)

/-- Iterated derivative moment identity at `0`: under dominated exponential integrability
`Integrable (fun x ↦ Real.exp (R * ∑ i, ‖ϕ i x‖)) μ` (`0 < R`),
`iteratedDeriv k (fun z ↦ expectationParam μ ϕ (lam * z)) 0 =`
`lam ^ k * ∫ x, (∑ i, ϕ i x) ^ k ∂μ`. -/
theorem iteratedDeriv_expectationParam_zero {n m : ℕ}
    (μ : Measure (Fin n → ℝ)) (ϕ : Fin m → (Fin n → ℝ) → ℂ) (lam : ℂ) {R : ℝ}
    (hR : 0 < R) (hϕ_meas : ∀ i : Fin m, AEStronglyMeasurable (ϕ i) μ)
    (hint : Integrable (fun x ↦ Real.exp (R * ∑ i : Fin m, ‖ϕ i x‖)) μ) (k : ℕ) :
    iteratedDeriv k (fun z ↦ expectationParam μ ϕ (lam * z)) 0 =
      lam ^ k * ∫ x, (∑ i : Fin m, ϕ i x) ^ k ∂μ := by
  let r₀ : ℝ := if lam = 0 then 1 else R / (2 * ‖lam‖)
  have hr₀_pos : 0 < r₀ := by
    by_cases hlam : lam = 0
    · simp [r₀, hlam]
    · have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
      simp only [r₀, hlam, ↓reduceIte]
      positivity
  have hbound : ‖lam‖ * r₀ < R := by
    by_cases hlam : lam = 0
    · simp [r₀, hlam, hR]
    · have hlam_ne : ‖lam‖ ≠ 0 := norm_ne_zero_iff.mpr hlam
      simp only [r₀, hlam, ↓reduceIte]
      have heq : ‖lam‖ * (R / (2 * ‖lam‖)) = R / 2 := by
        rw [← mul_div_assoc, mul_comm ‖lam‖ R, mul_div_mul_right R 2 hlam_ne]
      linarith
  have hp := hasFPowerSeriesOnBall_expectationParam hR hr₀_pos hbound hϕ_meas hint
  have hq := hp.analyticAt.hasFPowerSeriesAt
  have heq_series := HasFPowerSeriesAt.eq_formalMultilinearSeries hp.hasFPowerSeriesAt hq
  have hcoeff :
      lam ^ k * (∫ x, (∑ i : Fin m, ϕ i x) ^ k ∂μ) / (Nat.factorial k : ℂ) =
        iteratedDeriv k (fun z ↦ expectationParam μ ϕ (lam * z)) 0 / (Nat.factorial k : ℂ) :=
    congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ heq_series) k
  have hfac_ne : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  exact (div_left_inj₀ hfac_ne).mp hcoeff.symm

/-- Relative Taylor approximation of `expectationParam μ ϕ lam` from moments: under dominated
exponential integrability on radius `R > ‖lam‖ * ρ` (`1 < ρ`) and nonvanishing upper bound
`0 < ‖expectationParam μ ϕ w‖ ≤ M` (`1 < M`) on `Metric.closedBall 0 (‖lam‖ * ρ)`, there exists
a holomorphic logarithm branch `f` on `Metric.ball 0 ρ` whose derivatives at `0` satisfy the
triangular system with `lam ^ l * ∫ (∑ ϕ_i)^l ∂μ` and whose degree-`k` Taylor polynomial
approximates `expectationParam μ ϕ lam` within `RelApprox ε`. -/
theorem relative_approx_expectationParam {n m : ℕ}
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (ϕ : Fin m → (Fin n → ℝ) → ℂ) (lam : ℂ) {ρ M R ε : ℝ}
    (hρ : 1 < ρ) (hM1 : 1 < M) (hε : 0 < ε) (hR : 0 < R) (hlamR : ‖lam‖ * ρ < R)
    (hϕ_meas : ∀ i : Fin m, AEStronglyMeasurable (ϕ i) μ)
    (hint : Integrable (fun x ↦ Real.exp (R * ∑ i : Fin m, ‖ϕ i x‖)) μ)
    (hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) (‖lam‖ * ρ),
      expectationParam μ ϕ w ≠ 0 ∧ ‖expectationParam μ ϕ w‖ ≤ M) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 ρ) ∧ f 0 = 0 ∧
      Set.EqOn (Complex.exp ∘ f) (fun z ↦ expectationParam μ ϕ (lam * z)) (Metric.ball 0 ρ) ∧
      (∀ j : ℕ,
        iteratedDeriv (j + 1) f 0 =
          lam ^ (j + 1) * ∫ x, (∑ i : Fin m, ϕ i x) ^ (j + 1) ∂μ -
            ∑ l ∈ Finset.Ico 1 (j + 1),
              (Nat.choose j l : ℂ) * iteratedDeriv (j + 1 - l) f 0 *
                (lam ^ l * ∫ x, (∑ i : Fin m, ϕ i x) ^ l ∂μ)) ∧
      ∃ k : ℕ,
        k ≤ Nat.ceil (Real.log ((4 * (ρ + 1) * Real.log M) / ((ρ - 1) ^ 2 * ε)) /
          Real.log ((ρ + 1) / 2)) ∧
        RelApprox ε (Complex.exp (Complex.taylorSum k f 0 1)) (expectationParam μ ϕ lam) := by
  let g : ℂ → ℂ := fun z ↦ expectationParam μ ϕ (lam * z)
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall 0 ρ) :=
    differentiableOn_expectationParam μ ϕ lam hR hlamR hϕ_meas hint
  have hg0 : g 0 = 1 := by simp [g]
  have hg_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, g z ≠ 0 ∧ ‖g z‖ ≤ M := by
    intro z hz
    have hz_norm : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hmem : lam * z ∈ Metric.closedBall (0 : ℂ) (‖lam‖ * ρ) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul]
      exact mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _)
    exact hbound (lam * z) hmem
  obtain ⟨f, hf_diff, hf0, hf_eq, k, hk_le, hrel⟩ :=
    relative_taylor_approx_closedDisc hρ hM1 hε hg_diff hg0 hg_bound
  have hρ_pos : 0 < ρ := by linarith
  refine ⟨f, hf_diff, hf0, hf_eq, fun j ↦ ?_, k, hk_le, ?_⟩
  · have hrec := iteratedDeriv_log_branch_eq Metric.isOpen_ball (Metric.mem_ball_self hρ_pos)
      hf_diff (hg_diff.mono Metric.ball_subset_closedBall) hf_eq hg0 j
    rw [hrec, iteratedDeriv_expectationParam_zero μ ϕ lam hR hϕ_meas hint (j + 1)]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [iteratedDeriv_expectationParam_zero μ ϕ lam hR hϕ_meas hint l]
  · simpa [g] using hrel

/-! ### Section 2.4: Gaussian MGF bound -/

private lemma integral_exp_mul_l2Norm_stdGaussianPi_le_real (n : ℕ) (L : ℝ) :
    ∫ x, Real.exp (L * l2Norm x) ∂stdGaussianPi n ≤
      Real.exp (L ^ 2) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
  let μ₀ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)
  let f : (Fin n → ℝ) → ℝ := fun x ↦ Real.exp (L * l2Norm x)
  let w : (Fin n → ℝ) → ℝ :=
    fun x ↦ (2 * π) ^ (-(n : ℝ) / 2) * Real.exp (-(∑ j : Fin n, x j ^ 2) / 2)
  have hf_int : Integrable f (stdGaussianPi n) :=
    integrable_exp_mul_l2Norm_stdGaussianPi n L
  have hf_meas : Measurable f :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_l2Norm n)) |>.measurable
  have hw_meas : Measurable (fun x ↦ ENNReal.ofReal (w x)) := by fun_prop
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x ↦ by positivity
  have h1d_int : Integrable (fun y : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * y ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h1d_lint : (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * y ^ 2)) ∂volume) =
      ENNReal.ofReal (√(π / (1 / 4))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal h1d_int (.of_forall fun _ ↦ (Real.exp_pos _).le),
      integral_gaussian (1 / 4 : ℝ)]
  have hle_lint : ENNReal.ofReal (∫ x, f x ∂stdGaussianPi n) ≤
      ENNReal.ofReal ((2 * π) ^ (-(n : ℝ) / 2) * Real.exp (L ^ 2) *
        (√(π / (1 / 4))) ^ n) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall fun _ ↦ (Real.exp_pos _).le),
      stdGaussianPi_eq_withDensity n,
      lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable
        hf_meas.ennreal_ofReal.aemeasurable]
    have hpt : ∀ x : Fin n → ℝ,
        ENNReal.ofReal (w x) * ENNReal.ofReal (f x) ≤
          ENNReal.ofReal ((2 * π) ^ (-(n : ℝ) / 2) * Real.exp (L ^ 2)) *
            ∏ j : Fin n, ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * x j ^ 2)) := by
      intro x
      rw [← ENNReal.ofReal_mul (hw_nonneg x),
        ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      set s : ℝ := ∑ j : Fin n, x j ^ 2
      have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hl2_eq : l2Norm x = √s := l2Norm_def x
      have hsq_sqrt : (√s) ^ 2 = s := Real.sq_sqrt hs_nonneg
      have hexp_arg : L * √s - s / 2 ≤ L ^ 2 - s / 4 := by
        have hcomp : L ^ 2 - s / 4 - (L * √s - s / 2) = (L - √s / 2) ^ 2 := by
          calc L ^ 2 - s / 4 - (L * √s - s / 2)
              = L ^ 2 - L * √s + (√s) ^ 2 / 4 := by rw [hsq_sqrt]; ring
            _ = (L - √s / 2) ^ 2 := by ring
        linarith [sq_nonneg (L - √s / 2)]
      have hprod_exp : (∏ j : Fin n, Real.exp (-(1 / 4 : ℝ) * x j ^ 2)) =
          Real.exp (-s / 4) := by
        rw [← Real.exp_sum]
        congr 1
        simp only [s, ← Finset.mul_sum]
        ring
      calc w x * f x
          = (2 * π) ^ (-(n : ℝ) / 2) * (Real.exp (-s / 2) * Real.exp (L * √s)) := by
            simp only [w, f, hl2_eq, s, mul_assoc]
        _ = (2 * π) ^ (-(n : ℝ) / 2) * Real.exp (L * √s - s / 2) := by
            rw [← Real.exp_add]
            congr 2
            ring
        _ ≤ (2 * π) ^ (-(n : ℝ) / 2) * Real.exp (L ^ 2 - s / 4) := by
            gcongr
        _ = (2 * π) ^ (-(n : ℝ) / 2) * Real.exp (L ^ 2) *
              ∏ j : Fin n, Real.exp (-(1 / 4 : ℝ) * x j ^ 2) := by
            rw [hprod_exp, sub_eq_add_neg, Real.exp_add, mul_assoc]
            ring_nf
    calc ∫⁻ x, ENNReal.ofReal (w x) * ENNReal.ofReal (f x) ∂μ₀
        ≤ ∫⁻ x, ENNReal.ofReal ((2 * π) ^ (-(n : ℝ) / 2) * Real.exp (L ^ 2)) *
            ∏ j : Fin n, ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * x j ^ 2)) ∂μ₀ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal ((2 * π) ^ (-(n : ℝ) / 2) * Real.exp (L ^ 2)) *
            ∫⁻ x, ∏ j : Fin n, ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * x j ^ 2)) ∂μ₀ :=
          lintegral_const_mul _ (Finset.measurable_prod _ fun _ _ ↦ by fun_prop)
      _ = ENNReal.ofReal ((2 * π) ^ (-(n : ℝ) / 2) * Real.exp (L ^ 2)) *
            ∏ _j : Fin n, ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * y ^ 2)) ∂volume := by
          congr 1
          exact TauCeti.lintegral_fintype_prod_eq_prod
            (fun _ : Fin n ↦ (volume : Measure ℝ))
            (f := fun _ (y : ℝ) ↦ ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * y ^ 2)))
            fun _ ↦ by fun_prop
      _ = ENNReal.ofReal ((2 * π) ^ (-(n : ℝ) / 2) * Real.exp (L ^ 2) *
            (√(π / (1 / 4))) ^ n) := by
          simp_rw [h1d_lint, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) n, ← ENNReal.ofReal_mul (by positivity)]
  have hreal_eq : (2 * π) ^ (-(n : ℝ) / 2) * Real.exp (L ^ 2) * (√(π / (1 / 4))) ^ n =
      Real.exp (L ^ 2) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
    have hsqrt : √(π / (1 / 4)) = 2 * √π := by
      rw [div_div_eq_mul_div, div_one, mul_comm π 4, Real.sqrt_mul (by norm_num),
        show √(4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hpow_sqrt : (√π) ^ n = π ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
      congr 1
      ring
    have h2pi : (2 * π) ^ (-(n : ℝ) / 2) =
        (2 : ℝ) ^ (-(n : ℝ) / 2) * π ^ (-(n : ℝ) / 2) :=
      Real.mul_rpow (by norm_num) Real.pi_nonneg
    have h2pow : (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    have hpipow : π ^ (-(n : ℝ) / 2) * π ^ ((n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add Real.pi_pos, show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    rw [hsqrt, mul_pow, hpow_sqrt, h2pi]
    calc ((2 : ℝ) ^ (-(n : ℝ) / 2) * π ^ (-(n : ℝ) / 2)) * Real.exp (L ^ 2) *
          ((2 : ℝ) ^ n * π ^ ((n : ℝ) / 2))
        = Real.exp (L ^ 2) * ((2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ n) *
            (π ^ (-(n : ℝ) / 2) * π ^ ((n : ℝ) / 2)) := by ring
      _ = Real.exp (L ^ 2) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
          rw [h2pow, hpipow, mul_one]
  rw [hreal_eq] at hle_lint
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_lint

private lemma integral_exp_mul_l2Norm_stdGaussianPi_le (n m : ℕ) :
    ∫ x, Real.exp ((m : ℝ) * l2Norm x) ∂stdGaussianPi n ≤
      Real.exp ((m : ℝ) ^ 2) * (2 : ℝ) ^ ((n : ℝ) / 2) :=
  integral_exp_mul_l2Norm_stdGaussianPi_le_real n (m : ℝ)

/-- General Gaussian MGF bound for a function `ψ : (Fin n → ℝ) → ℂ` that is `L`-Lipschitz in
`ℓ²` with `ψ 0 = 0`: `∫ x, ‖Complex.exp (ψ x)‖ ∂stdGaussianPi n ≤ Real.exp (L ^ 2) * 2^(n/2)`. -/
theorem gaussian_norm_integral_exp_le_of_isL2Lipschitz {n : ℕ} {L : ℝ}
    {ψ : (Fin n → ℝ) → ℂ} (hψ : IsL2Lipschitz L ψ) (hψ0 : ψ 0 = 0) :
    ∫ x, ‖Complex.exp (ψ x)‖ ∂stdGaussianPi n ≤
      Real.exp (L ^ 2) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
  have hcont : Continuous (fun x ↦ ‖Complex.exp (ψ x)‖) :=
    Continuous.norm (Complex.continuous_exp.comp hψ.continuous)
  have hpt : ∀ x : Fin n → ℝ, ‖Complex.exp (ψ x)‖ ≤ Real.exp (L * l2Norm x) := fun x ↦ by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    calc (ψ x).re ≤ ‖ψ x‖ := Complex.re_le_norm _
      _ = ‖ψ x - ψ 0‖ := by rw [hψ0, sub_zero]
      _ ≤ L * l2Norm (x - 0) := hψ x 0
      _ = L * l2Norm x := by simp
  have hint_dom : Integrable (fun x ↦ Real.exp (L * l2Norm x)) (stdGaussianPi n) :=
    integrable_exp_mul_l2Norm_stdGaussianPi n L
  exact (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint_dom
    (.of_forall hpt)).trans (integral_exp_mul_l2Norm_stdGaussianPi_le_real n L)

/-- Gaussian MGF bound: if `ϕ₁, ..., ϕₘ : (Fin n → ℝ) → ℂ` are `1`-Lipschitz in `ℓ²` with
`ϕ i 0 = 0` and `‖lam‖ ≤ 1`, then
`∫ x, ‖Complex.exp (lam * ∑ i : Fin m, ϕ i x)‖ ∂stdGaussianPi n ≤`
`Real.exp ((m : ℝ) ^ 2) * (2 : ℝ) ^ ((n : ℝ) / 2)`. -/
theorem gaussian_norm_integral_exp_le {n m : ℕ} {ϕ : Fin m → (Fin n → ℝ) → ℂ}
    (hϕ : ∀ i : Fin m, IsL2Lipschitz 1 (ϕ i)) (hϕ0 : ∀ i : Fin m, ϕ i 0 = 0)
    (lam : ℂ) (hlam : ‖lam‖ ≤ 1) :
    ∫ x, ‖Complex.exp (lam * ∑ i : Fin m, ϕ i x)‖ ∂stdGaussianPi n ≤
      Real.exp ((m : ℝ) ^ 2) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
  have hϕ_cont : ∀ i : Fin m, Continuous (ϕ i) := fun i ↦ (hϕ i).continuous
  have hcont : Continuous (fun x ↦ ‖Complex.exp (lam * ∑ i : Fin m, ϕ i x)‖) := by fun_prop
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖Complex.exp (lam * ∑ i : Fin m, ϕ i x)‖)
      (stdGaussianPi n) :=
    hcont.aestronglyMeasurable
  have hpt : ∀ x : Fin n → ℝ,
      ‖Complex.exp (lam * ∑ i : Fin m, ϕ i x)‖ ≤ Real.exp ((m : ℝ) * l2Norm x) := by
    intro x
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hsum_le : ∑ i : Fin m, ‖ϕ i x‖ ≤ (m : ℝ) * l2Norm x := by
      calc ∑ i : Fin m, ‖ϕ i x‖
          = ∑ i : Fin m, ‖ϕ i x - ϕ i 0‖ := by simp [hϕ0]
        _ ≤ ∑ _i : Fin m, 1 * l2Norm (x - 0) :=
            Finset.sum_le_sum fun i _ ↦ hϕ i x 0
        _ = (m : ℝ) * l2Norm x := by simp
    calc (lam * ∑ i : Fin m, ϕ i x).re
        ≤ ‖lam * ∑ i : Fin m, ϕ i x‖ := Complex.re_le_norm _
      _ = ‖lam‖ * ‖∑ i : Fin m, ϕ i x‖ := norm_mul _ _
      _ ≤ 1 * ∑ i : Fin m, ‖ϕ i x‖ :=
          mul_le_mul hlam (norm_sum_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ (m : ℝ) * l2Norm x := by simpa using hsum_le
  have hint_dom : Integrable (fun x ↦ Real.exp ((m : ℝ) * l2Norm x)) (stdGaussianPi n) :=
    integrable_exp_mul_l2Norm_stdGaussianPi n (m : ℝ)
  exact (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint_dom
    (.of_forall hpt)).trans (integral_exp_mul_l2Norm_stdGaussianPi_le n m)

/-- For any `R : ℝ` and `L i`-Lipschitz functions `ϕ₁, ..., ϕₘ` in `ℓ²` with `ϕ i 0 = 0`,
`fun x ↦ Real.exp (R * ∑ i : Fin m, ‖ϕ i x‖)` is integrable under `stdGaussianPi n`. -/
theorem integrable_exp_mul_sum_norm_stdGaussianPi_of_family (n : ℕ) {m : ℕ} {L : Fin m → ℝ}
    {ϕ : Fin m → (Fin n → ℝ) → ℂ} (hϕ : ∀ i : Fin m, IsL2Lipschitz (L i) (ϕ i))
    (hϕ0 : ∀ i : Fin m, ϕ i 0 = 0) (R : ℝ) :
    Integrable (fun x ↦ Real.exp (R * ∑ i : Fin m, ‖ϕ i x‖)) (stdGaussianPi n) := by
  have hϕ_cont : ∀ i : Fin m, Continuous (ϕ i) := fun i ↦ (hϕ i).continuous
  have hcont : Continuous (fun x ↦ Real.exp (R * ∑ i : Fin m, ‖ϕ i x‖)) := by fun_prop
  refine (integrable_exp_mul_l2Norm_stdGaussianPi n (max R 0 * ∑ i : Fin m, L i)).mono'
    hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  have hsum_nonneg : 0 ≤ ∑ i : Fin m, ‖ϕ i x‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsum_le : ∑ i : Fin m, ‖ϕ i x‖ ≤ (∑ i : Fin m, L i) * l2Norm x := by
    calc ∑ i : Fin m, ‖ϕ i x‖
        = ∑ i : Fin m, ‖ϕ i x - ϕ i 0‖ := by simp [hϕ0]
      _ ≤ ∑ i : Fin m, L i * l2Norm (x - 0) := Finset.sum_le_sum fun i _ ↦ hϕ i x 0
      _ = (∑ i : Fin m, L i) * l2Norm x := by simp [Finset.sum_mul]
  calc R * ∑ i : Fin m, ‖ϕ i x‖
      ≤ max R 0 * ∑ i : Fin m, ‖ϕ i x‖ :=
        mul_le_mul_of_nonneg_right (le_max_left R 0) hsum_nonneg
    _ ≤ max R 0 * ((∑ i : Fin m, L i) * l2Norm x) :=
        mul_le_mul_of_nonneg_left hsum_le (le_max_right R 0)
    _ = (max R 0 * ∑ i : Fin m, L i) * l2Norm x := by ring

/-- For any `R : ℝ` and `1`-Lipschitz functions `ϕ₁, ..., ϕₘ` in `ℓ²` with `ϕ i 0 = 0`,
`fun x ↦ Real.exp (R * ∑ i : Fin m, ‖ϕ i x‖)` is integrable under `stdGaussianPi n`. -/
theorem integrable_exp_mul_sum_norm_stdGaussianPi (n : ℕ) {m : ℕ}
    {ϕ : Fin m → (Fin n → ℝ) → ℂ} (hϕ : ∀ i : Fin m, IsL2Lipschitz 1 (ϕ i))
    (hϕ0 : ∀ i : Fin m, ϕ i 0 = 0) (R : ℝ) :
    Integrable (fun x ↦ Real.exp (R * ∑ i : Fin m, ‖ϕ i x‖)) (stdGaussianPi n) := by
  simpa using integrable_exp_mul_sum_norm_stdGaussianPi_of_family n hϕ hϕ0 R

/-- For `1`-Lipschitz functions `ϕ₁, ..., ϕₘ` in `ℓ²` with `ϕ i 0 = 0`,
`fun z ↦ expectationParam (stdGaussianPi n) ϕ (lam * z)` is entire, bounded in norm by
`Real.exp ((m : ℝ) ^ 2) * (2 : ℝ) ^ ((n : ℝ) / 2)` on `Metric.closedBall 0 ρ` whenever
`‖lam‖ * ρ ≤ 1`, and satisfies the `k`-th derivative moment identity at `0`. -/
theorem gaussian_expectationParam_holomorphic_and_bound {n m : ℕ}
    {ϕ : Fin m → (Fin n → ℝ) → ℂ} (hϕ : ∀ i : Fin m, IsL2Lipschitz 1 (ϕ i))
    (hϕ0 : ∀ i : Fin m, ϕ i 0 = 0) (lam : ℂ) {ρ : ℝ} (hlam : ‖lam‖ * ρ ≤ 1) :
    Differentiable ℂ (fun z ↦ expectationParam (stdGaussianPi n) ϕ (lam * z)) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) ρ,
        ‖expectationParam (stdGaussianPi n) ϕ (lam * z)‖ ≤
          Real.exp ((m : ℝ) ^ 2) * (2 : ℝ) ^ ((n : ℝ) / 2)) ∧
      (∀ k : ℕ,
        iteratedDeriv k (fun z ↦ expectationParam (stdGaussianPi n) ϕ (lam * z)) 0 =
          lam ^ k * ∫ x, (∑ i : Fin m, ϕ i x) ^ k ∂stdGaussianPi n) := by
  have hϕ_meas : ∀ i : Fin m, AEStronglyMeasurable (ϕ i) (stdGaussianPi n) :=
    fun i ↦ (hϕ i).continuous.aestronglyMeasurable
  refine ⟨?_, ?_, ?_⟩
  · intro z₀
    let r₀ : ℝ := ‖z₀‖ + 1
    let R : ℝ := (‖lam‖ + 1) * (r₀ + 1)
    have hR : 0 < R := by positivity
    have hlt : ‖lam‖ * r₀ < R := by
      dsimp only [R]
      nlinarith [norm_nonneg lam, norm_nonneg z₀]
    have hint := integrable_exp_mul_sum_norm_stdGaussianPi n hϕ hϕ0 R
    have hdiff_cb := differentiableOn_expectationParam (stdGaussianPi n) ϕ lam hR hlt hϕ_meas hint
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    exact (hdiff_cb.mono Metric.ball_subset_closedBall).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz₀_ball)
  · intro z hz
    have hz_norm : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hlamz : ‖lam * z‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _)).trans hlam
    exact (norm_integral_le_integral_norm _).trans
      (gaussian_norm_integral_exp_le hϕ hϕ0 (lam * z) hlamz)
  · intro k
    have hint := integrable_exp_mul_sum_norm_stdGaussianPi n hϕ hϕ0 1
    exact iteratedDeriv_expectationParam_zero (stdGaussianPi n) ϕ lam zero_lt_one hϕ_meas hint k

/-! ### Section 2.6: Exponential MGF bound -/

private lemma integral_exp_mul_abs_laplaceMeasure {t : ℝ} (ht : t < 1) :
    ∫ y : ℝ, Real.exp (t * |y|) ∂(TauCeti.Probability.laplaceMeasure 0 1) = (1 - t)⁻¹ := by
  rw [TauCeti.Probability.integral_laplaceMeasure_eq]
  simp_rw [smul_eq_mul]
  have heq : (fun y : ℝ ↦ TauCeti.Probability.laplacePDFReal 0 1 y * Real.exp (t * |y|)) =
      fun y : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-(1 - t) * |y|) := by
    ext y
    rw [TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one, sub_zero]
    have h1 : (2 * (1 : ℝ))⁻¹ * Real.exp (-|y| / 1) * Real.exp (t * |y|) =
        (1 / 2 : ℝ) * (Real.exp (-|y|) * Real.exp (t * |y|)) := by ring_nf
    rw [h1, ← Real.exp_add]
    congr 2
    ring
  rw [heq, integral_comp_abs (f := fun u : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-(1 - t) * u)),
    integral_const_mul, integral_exp_mul_Ioi (show -(1 - t) < 0 by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  rw [← mul_assoc, mul_one_div_cancel (by norm_num), one_mul, neg_div_neg_eq, one_div]

private lemma integral_exp_mul_l1Norm_stdExponentialPi_eq (n : ℕ) {t : ℝ} (ht : t < 1) :
    ∫ x, Real.exp (t * l1Norm x) ∂stdExponentialPi n = (1 - t)⁻¹ ^ n := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have hint_tot := integrable_exp_mul_l1Norm_stdExponentialPi n ht
  have h1d_lint : (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (t * |y|))
      ∂(TauCeti.Probability.laplaceMeasure 0 1)) = ENNReal.ofReal ((1 - t)⁻¹) := by
    have h1d_int : Integrable (fun y : ℝ ↦ Real.exp (t * |y|))
        (TauCeti.Probability.laplaceMeasure 0 1) := by
      have h1 : Integrable (fun x : Fin 1 → ℝ ↦ Real.exp (t * l1Norm x)) (stdExponentialPi 1) :=
        integrable_exp_mul_l1Norm_stdExponentialPi 1 ht
      rw [stdExponentialPi_def] at h1
      have hmp := (measurePreserving_piUnique fun _ : Fin 1 ↦
        TauCeti.Probability.laplaceMeasure 0 1).symm
      have hcomp := hmp.integrable_comp_of_integrable h1
      refine hcomp.congr (.of_forall fun y ↦ ?_)
      simp [l1Norm_def]
    rw [← ofReal_integral_eq_lintegral_ofReal h1d_int (.of_forall fun _ ↦ (Real.exp_pos _).le),
      integral_exp_mul_abs_laplaceMeasure ht]
  have h1t_nonneg : 0 ≤ (1 - t)⁻¹ := inv_nonneg.mpr (by linarith)
  have h_eq : ENNReal.ofReal (∫ x, Real.exp (t * l1Norm x) ∂stdExponentialPi n) =
      ENNReal.ofReal ((1 - t)⁻¹ ^ n) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_tot (.of_forall fun _ ↦ (Real.exp_pos _).le),
      stdExponentialPi_def]
    have hprod : (fun x : Fin n → ℝ ↦ ENNReal.ofReal (Real.exp (t * l1Norm x))) =
        fun x : Fin n → ℝ ↦ ∏ j : Fin n, ENNReal.ofReal (Real.exp (t * |x j|)) := by
      ext x
      rw [l1Norm_def, Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
    rw [hprod, TauCeti.lintegral_fintype_prod_eq_prod
      (fun _ : Fin n ↦ TauCeti.Probability.laplaceMeasure 0 1)
      (f := fun _ (y : ℝ) ↦ ENNReal.ofReal (Real.exp (t * |y|)))
      fun _ ↦ by fun_prop]
    simp_rw [h1d_lint, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow h1t_nonneg]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (pow_nonneg h1t_nonneg n)).mp h_eq

/-- Symmetric exponential MGF bound for a `(1 / 2)`-Lipschitz function in `ℓ¹` vanishing at `0`:
`∫ x, ‖Complex.exp (ψ x)‖ ∂stdExponentialPi n ≤ (2 : ℝ) ^ n`. -/
theorem exponential_norm_integral_exp_le_of_isL1Lipschitz {n : ℕ}
    {ψ : (Fin n → ℝ) → ℂ} (hψ : IsL1Lipschitz (1 / 2) ψ) (hψ0 : ψ 0 = 0) :
    ∫ x, ‖Complex.exp (ψ x)‖ ∂stdExponentialPi n ≤ (2 : ℝ) ^ n := by
  have hcont : Continuous (fun x ↦ ‖Complex.exp (ψ x)‖) :=
    Continuous.norm (Complex.continuous_exp.comp hψ.continuous)
  have hint_dom : Integrable (fun x ↦ Real.exp ((1 / 2 : ℝ) * l1Norm x)) (stdExponentialPi n) :=
    integrable_exp_mul_l1Norm_stdExponentialPi n (by norm_num)
  have hle : ∫ x, ‖Complex.exp (ψ x)‖ ∂stdExponentialPi n ≤
      ∫ x, Real.exp ((1 / 2 : ℝ) * l1Norm x) ∂stdExponentialPi n := by
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint_dom
      (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    calc (ψ x).re
        ≤ ‖ψ x‖ := Complex.re_le_norm _
      _ = ‖ψ x - ψ 0‖ := by rw [hψ0, sub_zero]
      _ ≤ (1 / 2 : ℝ) * l1Norm (x - 0) := hψ x 0
      _ = (1 / 2 : ℝ) * l1Norm x := by simp
  have heq : ∫ x, Real.exp ((1 / 2 : ℝ) * l1Norm x) ∂stdExponentialPi n = (2 : ℝ) ^ n := by
    rw [integral_exp_mul_l1Norm_stdExponentialPi_eq n (by norm_num)]
    norm_num
  exact hle.trans_eq heq

private lemma sum_norm_le_weight_mul_l1Norm {n m : ℕ} {L : Fin m → ℝ}
    {ϕ : Fin m → (Fin n → ℝ) → ℂ} (hL : ∀ i : Fin m, 0 ≤ L i)
    (hϕ : ∀ i : Fin m, IsL1Lipschitz (L i) (ϕ i)) (hϕ0 : ∀ i : Fin m, ϕ i 0 = 0)
    {c : ℝ} (hc : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i), L i) ≤ c)
    (x : Fin n → ℝ) :
    ∑ i : Fin m, ‖ϕ i x‖ ≤ c * l1Norm x := by
  classical
  have h1 : ∀ i : Fin m, ‖ϕ i x‖ ≤ L i * ∑ j ∈ coordSupport (ϕ i), |x j| := fun i ↦ by
    have hsub := norm_sub_le_of_isL1Lipschitz_coordSupport (hL i) (hϕ i) x 0
    simpa [hϕ0 i] using hsub
  calc ∑ i : Fin m, ‖ϕ i x‖
      ≤ ∑ i : Fin m, L i * ∑ j ∈ coordSupport (ϕ i), |x j| :=
        Finset.sum_le_sum fun i _ ↦ h1 i
    _ = ∑ i : Fin m, ∑ j : Fin n, (if j ∈ coordSupport (ϕ i) then L i * |x j| else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    _ = ∑ j : Fin n, ∑ i : Fin m, (if j ∈ coordSupport (ϕ i) then L i * |x j| else 0) :=
        Finset.sum_comm
    _ = ∑ j : Fin n,
          (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i), L i) * |x j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_filter, ← Finset.sum_mul]
    _ ≤ ∑ j : Fin n, c * |x j| :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hc j) (abs_nonneg _)
    _ = c * l1Norm x := by
        rw [← Finset.mul_sum, l1Norm_def]

private lemma sum_norm_le_degree_mul_l1Norm {n m : ℕ} {ϕ : Fin m → (Fin n → ℝ) → ℂ}
    (hϕ : ∀ i : Fin m, IsL1Lipschitz 1 (ϕ i)) (hϕ0 : ∀ i : Fin m, ϕ i 0 = 0)
    {c : ℝ} (hc : ∀ j : Fin n,
      ((Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i)).card : ℝ) ≤ c)
    (x : Fin n → ℝ) :
    ∑ i : Fin m, ‖ϕ i x‖ ≤ c * l1Norm x :=
  sum_norm_le_weight_mul_l1Norm (fun _ ↦ zero_le_one) hϕ hϕ0 (fun j ↦ by
    simpa [nsmul_eq_mul, mul_one] using hc j) x

/-- General symmetric exponential MGF bound for `L i`-Lipschitz functions `ϕ₁, ..., ϕₘ` in `ℓ¹`
with `ϕ i 0 = 0`, coordinate weight sum at most `c`, and `‖lam‖ * c ≤ 1 / 2`:
`∫ x, ‖Complex.exp (lam * ∑ i : Fin m, ϕ i x)‖ ∂stdExponentialPi n ≤ (2 : ℝ) ^ n`. -/
theorem exponential_norm_integral_exp_le_of_family {n m : ℕ} {L : Fin m → ℝ}
    {ϕ : Fin m → (Fin n → ℝ) → ℂ} (hL : ∀ i : Fin m, 0 ≤ L i)
    (hϕ : ∀ i : Fin m, IsL1Lipschitz (L i) (ϕ i)) (hϕ0 : ∀ i : Fin m, ϕ i 0 = 0)
    {c : ℝ} (hc : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i), L i) ≤ c)
    (lam : ℂ) (hlam : ‖lam‖ * c ≤ 1 / 2) :
    ∫ x, ‖Complex.exp (lam * ∑ i : Fin m, ϕ i x)‖ ∂stdExponentialPi n ≤ (2 : ℝ) ^ n := by
  have hϕ_cont : ∀ i : Fin m, Continuous (ϕ i) := fun i ↦ (hϕ i).continuous
  have hcont : Continuous (fun x ↦ ‖Complex.exp (lam * ∑ i : Fin m, ϕ i x)‖) := by fun_prop
  have hint_dom : Integrable (fun x ↦ Real.exp ((1 / 2 : ℝ) * l1Norm x)) (stdExponentialPi n) :=
    integrable_exp_mul_l1Norm_stdExponentialPi n (by norm_num)
  have hle : ∫ x, ‖Complex.exp (lam * ∑ i : Fin m, ϕ i x)‖ ∂stdExponentialPi n ≤
      ∫ x, Real.exp ((1 / 2 : ℝ) * l1Norm x) ∂stdExponentialPi n := by
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint_dom
      (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hsum_le : ∑ i : Fin m, ‖ϕ i x‖ ≤ c * l1Norm x :=
      sum_norm_le_weight_mul_l1Norm hL hϕ hϕ0 hc x
    calc (lam * ∑ i : Fin m, ϕ i x).re
        ≤ ‖lam * ∑ i : Fin m, ϕ i x‖ := Complex.re_le_norm _
      _ = ‖lam‖ * ‖∑ i : Fin m, ϕ i x‖ := norm_mul _ _
      _ ≤ ‖lam‖ * ∑ i : Fin m, ‖ϕ i x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ ≤ ‖lam‖ * (c * l1Norm x) :=
          mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
      _ = (‖lam‖ * c) * l1Norm x := by ring
      _ ≤ (1 / 2 : ℝ) * l1Norm x :=
          mul_le_mul_of_nonneg_right hlam (l1Norm_nonneg x)
  have heq : ∫ x, Real.exp ((1 / 2 : ℝ) * l1Norm x) ∂stdExponentialPi n = (2 : ℝ) ^ n := by
    rw [integral_exp_mul_l1Norm_stdExponentialPi_eq n (by norm_num)]
    norm_num
  exact hle.trans_eq heq

/-- Symmetric exponential MGF bound for `1`-Lipschitz functions `ϕ₁, ..., ϕₘ` in `ℓ¹` with
`ϕ i 0 = 0`, coordinate degree at most `c`, and `‖lam‖ * c ≤ 1 / 2`:
`∫ x, ‖Complex.exp (lam * ∑ i : Fin m, ϕ i x)‖ ∂stdExponentialPi n ≤ (2 : ℝ) ^ n`. -/
theorem exponential_norm_integral_exp_le {n m : ℕ} {ϕ : Fin m → (Fin n → ℝ) → ℂ}
    (hϕ : ∀ i : Fin m, IsL1Lipschitz 1 (ϕ i)) (hϕ0 : ∀ i : Fin m, ϕ i 0 = 0)
    {c : ℝ} (hc : ∀ j : Fin n,
      ((Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i)).card : ℝ) ≤ c)
    (lam : ℂ) (hlam : ‖lam‖ * c ≤ 1 / 2) :
    ∫ x, ‖Complex.exp (lam * ∑ i : Fin m, ϕ i x)‖ ∂stdExponentialPi n ≤ (2 : ℝ) ^ n :=
  exponential_norm_integral_exp_le_of_family (fun _ ↦ zero_le_one) hϕ hϕ0
    (fun j ↦ by simpa [nsmul_eq_mul, mul_one] using hc j) lam hlam

/-- General holomorphicity and `2^n` bound for `L i`-Lipschitz functions `ϕ₁, ..., ϕₘ` in `ℓ¹`
with `ϕ i 0 = 0`, coordinate weight sum at most `c`, and `‖lam‖ * ρ * c ≤ 1 / 2` (`1 < ρ`). -/
theorem exponential_expectationParam_holomorphic_and_bound_of_family {n m : ℕ} {L : Fin m → ℝ}
    {ϕ : Fin m → (Fin n → ℝ) → ℂ} (hL : ∀ i : Fin m, 0 ≤ L i)
    (hϕ : ∀ i : Fin m, IsL1Lipschitz (L i) (ϕ i)) (hϕ0 : ∀ i : Fin m, ϕ i 0 = 0)
    {c : ℝ} (hc : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i), L i) ≤ c)
    (lam : ℂ) {ρ : ℝ} (hρ : 1 < ρ) (hlam : ‖lam‖ * ρ * c ≤ 1 / 2) :
    DifferentiableOn ℂ (fun z ↦ expectationParam (stdExponentialPi n) ϕ (lam * z))
        (Metric.closedBall 0 ρ) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) ρ,
        ‖expectationParam (stdExponentialPi n) ϕ (lam * z)‖ ≤ (2 : ℝ) ^ n) ∧
      (∀ k : ℕ,
        iteratedDeriv k (fun z ↦ expectationParam (stdExponentialPi n) ϕ (lam * z)) 0 =
          lam ^ k * ∫ x, (∑ i : Fin m, ϕ i x) ^ k ∂stdExponentialPi n) := by
  have hϕ_cont : ∀ i : Fin m, Continuous (ϕ i) := fun i ↦ (hϕ i).continuous
  have hϕ_meas : ∀ i : Fin m, AEStronglyMeasurable (ϕ i) (stdExponentialPi n) :=
    fun i ↦ (hϕ_cont i).aestronglyMeasurable
  have hexists_R : ∃ R : ℝ, 0 < R ∧ ‖lam‖ * ρ < R ∧
      Integrable (fun x ↦ Real.exp (R * ∑ i : Fin m, ‖ϕ i x‖)) (stdExponentialPi n) := by
    by_cases hc_pos : 0 < c
    · refine ⟨3 / (4 * c), by positivity, ?_, ?_⟩
      · have h1 : ‖lam‖ * ρ ≤ 1 / (2 * c) :=
          ((le_div_iff₀ hc_pos).mpr hlam).trans_eq (div_div 1 2 c)
        have h2 : 1 / (2 * c) < 3 / (4 * c) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith
        exact h1.trans_lt h2
      · have hcont : Continuous (fun x ↦ Real.exp ((3 / (4 * c)) * ∑ i : Fin m, ‖ϕ i x‖)) := by
          fun_prop
        have hint_34 : Integrable (fun x : Fin n → ℝ ↦ Real.exp ((3 / 4 : ℝ) * l1Norm x))
            (stdExponentialPi n) :=
          integrable_exp_mul_l1Norm_stdExponentialPi n (by norm_num)
        refine hint_34.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        refine Real.exp_le_exp.mpr ?_
        have hsum_le := sum_norm_le_weight_mul_l1Norm hL hϕ hϕ0 hc x
        calc (3 / (4 * c)) * ∑ i : Fin m, ‖ϕ i x‖
            ≤ (3 / (4 * c)) * (c * l1Norm x) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = (3 / 4 : ℝ) * l1Norm x := by
              have hc_ne : c ≠ 0 := hc_pos.ne'
              rw [← mul_assoc, div_mul_eq_mul_div, mul_div_mul_right 3 4 hc_ne]
    · push Not at hc_pos
      have hρ_nonneg : 0 ≤ ρ := by linarith
      have hsum_zero : ∀ x : Fin n → ℝ, ∑ i : Fin m, ‖ϕ i x‖ = 0 := by
        intro x
        have hle := (sum_norm_le_weight_mul_l1Norm hL hϕ hϕ0 hc x).trans
          (mul_nonpos_of_nonpos_of_nonneg hc_pos (l1Norm_nonneg x))
        exact le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      refine ⟨‖lam‖ * ρ + 1, add_pos_of_nonneg_of_pos
        (mul_nonneg (norm_nonneg lam) hρ_nonneg) zero_lt_one, by linarith, ?_⟩
      have h1 : (fun x : Fin n → ℝ ↦ Real.exp ((‖lam‖ * ρ + 1) * ∑ i : Fin m, ‖ϕ i x‖)) =
          fun _ ↦ (1 : ℝ) := by
        ext x
        simp [hsum_zero x]
      rw [h1]
      exact integrable_const 1
  obtain ⟨R, hR, hlt, hint⟩ := hexists_R
  refine ⟨differentiableOn_expectationParam (stdExponentialPi n) ϕ lam hR hlt hϕ_meas hint,
    fun z hz ↦ ?_,
    fun k ↦ iteratedDeriv_expectationParam_zero (stdExponentialPi n) ϕ lam hR hϕ_meas hint k⟩
  by_cases hn : n = 0
  · subst hn
    have h0 : expectationParam (stdExponentialPi 0) ϕ (lam * z) = 1 := by
      simp only [expectationParam_def]
      have hcongr : (fun x : Fin 0 → ℝ ↦ Complex.exp ((lam * z) * ∑ i : Fin m, ϕ i x)) =
          fun _ ↦ (1 : ℂ) := by
        ext x
        have hzero : (∑ i : Fin m, ϕ i x) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [Subsingleton.elim x 0, hϕ0 i]
        rw [hzero, mul_zero, Complex.exp_zero]
      simp [hcongr]
    rw [h0]
    norm_num
  · have hz_norm : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hc0 : 0 ≤ c :=
      (Finset.sum_nonneg fun i _ ↦ hL i).trans (hc ⟨0, hn_pos⟩)
    have hlamz : ‖lam * z‖ * c ≤ 1 / 2 := by
      calc ‖lam * z‖ * c
          = (‖lam‖ * ‖z‖) * c := by rw [norm_mul]
        _ ≤ (‖lam‖ * ρ) * c := by gcongr
        _ = ‖lam‖ * ρ * c := by ring
        _ ≤ 1 / 2 := hlam
    exact (norm_integral_le_integral_norm _).trans
      (exponential_norm_integral_exp_le_of_family hL hϕ hϕ0 hc (lam * z) hlamz)

/-- For `1`-Lipschitz functions `ϕ₁, ..., ϕₘ` in `ℓ¹` with `ϕ i 0 = 0`, coordinate degree at most
`c`, and `‖lam‖ * ρ * c ≤ 1 / 2` (`1 < ρ`),
`fun z ↦ expectationParam (stdExponentialPi n) ϕ (lam * z)` is complex differentiable on
`Metric.closedBall 0 ρ`, bounded in norm by `(2 : ℝ) ^ n`, and satisfies the `k`-th derivative
moment identity at `0`. -/
theorem exponential_expectationParam_holomorphic_and_bound {n m : ℕ}
    {ϕ : Fin m → (Fin n → ℝ) → ℂ} (hϕ : ∀ i : Fin m, IsL1Lipschitz 1 (ϕ i))
    (hϕ0 : ∀ i : Fin m, ϕ i 0 = 0)
    {c : ℝ} (hc : ∀ j : Fin n,
      ((Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i)).card : ℝ) ≤ c)
    (lam : ℂ) {ρ : ℝ} (hρ : 1 < ρ) (hlam : ‖lam‖ * ρ * c ≤ 1 / 2) :
    DifferentiableOn ℂ (fun z ↦ expectationParam (stdExponentialPi n) ϕ (lam * z))
        (Metric.closedBall 0 ρ) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) ρ,
        ‖expectationParam (stdExponentialPi n) ϕ (lam * z)‖ ≤ (2 : ℝ) ^ n) ∧
      (∀ k : ℕ,
        iteratedDeriv k (fun z ↦ expectationParam (stdExponentialPi n) ϕ (lam * z)) 0 =
          lam ^ k * ∫ x, (∑ i : Fin m, ϕ i x) ^ k ∂stdExponentialPi n) :=
  exponential_expectationParam_holomorphic_and_bound_of_family (fun _ ↦ zero_le_one) hϕ hϕ0
    (fun j ↦ by simpa [nsmul_eq_mul, mul_one] using hc j) lam hρ hlam

end Papers.arxiv_2606_23556
