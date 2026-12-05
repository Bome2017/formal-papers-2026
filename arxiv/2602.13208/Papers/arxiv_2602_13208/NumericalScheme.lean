module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Yurtoğlu, Dilara Yapışkan, Ebenezer
   Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres, "Dynamic Analysis and
   Optimal Prevention Strategies for Monkeypox Spread Modeled via the Mittag--Leffler Kernel",
   arXiv:2602.13208 (v1), https://arxiv.org/abs/2602.13208, DOI:
   https://doi.org/10.3390/fractalfract10010044. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13208.OptimalControl
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Adams Predictor–Corrector Discretization, Forward–Backward Sweep, and Strategy Lattice

Formalizes Section 7 of Yurtoğlu et al. (`arXiv:2602.13208v1`) under standard Lean axioms:

1. **Adams–Bashforth–Moulton predictor–corrector weights**: defines the predictor weights
   $b_{j, n+1}$ and repaired corrector weights $a_{j, n+1}$, proves strict positivity for
   $\alpha > 0$ and $j \le n$, exhibits a counterexample for the literal printed
   $j \ge 1$ corrector weight `literalCorrectorWeight` with its reversed sign, and establishes the
   exact quadrature sum identities on constant functions.
2. **Literal Caputo-style vs. repaired Atangana–Baleanu forward–backward sweep schemes**: proves
   the time-reversal bridge between right-sided and left-sided ABC derivatives; formalizes both
   the literal printed Caputo-style Adams–Bashforth–Moulton formulas `\eqref{bbie1}`
   (`discreteStateSweep`) and `\eqref{bbie2}` (`discreteCostateSweep`, with $\Lambda(t_N) = 0$)
   and the repaired Atangana–Baleanu-adjusted schemes (`abDiscreteStateSweep`,
   `abDiscreteCostateSweep`, `abFbsmStep`) restoring the instantaneous $(1-\alpha)/B$ algebraic
   term, the $\alpha/B$ scaling on the Riemann–Liouville memory sum, and the nonzero Volterra
   terminal fixed-point equation $\Lambda(t_N) = \frac{1-\alpha}{B} \nabla_x \mathcal{H}(x(t_N),
   u(t_N), \Lambda(t_N))$; proves exact recovery of the Caputo/ODE scheme at $\alpha = 1, B = 1$
   and explicit Caputo-vs-AB discrepancy counterexamples.
3. **Prevention strategy inclusion lattice and optimal cost monotonicity**: defines the
   uncontrolled baseline, single-control strategies (1.1–1.3), double-control strategies (2.1–2.3),
   and triple-control strategy (3), proves nonemptiness, convexity, the complete inclusion lattice,
   and monotonicity of the infimal nonnegative-trajectory objective functional `optimalCost`.

## Main declarations

- `Papers.«arxiv-2602.13208».predictorWeight`,
  `Papers.«arxiv-2602.13208».correctorWeight`,
  `Papers.«arxiv-2602.13208».literalCorrectorWeight`,
  `Papers.«arxiv-2602.13208».literalCorrectorWeight_neg_example`,
  `Papers.«arxiv-2602.13208».predictorWeight_pos`,
  `Papers.«arxiv-2602.13208».correctorWeight_pos`,
  `Papers.«arxiv-2602.13208».sum_predictorWeight`,
  `Papers.«arxiv-2602.13208».predictor_quadrature_const`,
  `Papers.«arxiv-2602.13208».one_add_sum_correctorWeight`,
  `Papers.«arxiv-2602.13208».corrector_quadrature_const`:
  predictor–corrector quadrature weights, Section 7 printed-sign counterexample, positivity, and
  exact quadrature consistency identities.
- `Papers.«arxiv-2602.13208».abcDerivRight_eq_abcDeriv_timeRev`,
  `Papers.«arxiv-2602.13208».discreteStatePredictor`,
  `Papers.«arxiv-2602.13208».discreteStateSweep`,
  `Papers.«arxiv-2602.13208».discreteCostatePredictor`,
  `Papers.«arxiv-2602.13208».discreteCostateSweep`,
  `Papers.«arxiv-2602.13208».fbsmStep`,
  `Papers.«arxiv-2602.13208».fbsmStep_mem_controlBox`:
  time-reversal identity, literal Caputo-style forward–backward sweeps
  (`\eqref{bbie1}`–`\eqref{bbie2}`), and box-admissible control updates.
- `Papers.«arxiv-2602.13208».abDiscreteStatePredictor`,
  `Papers.«arxiv-2602.13208».abDiscreteStateSweep`,
  `Papers.«arxiv-2602.13208».abDiscreteStateSweep_one_one`,
  `Papers.«arxiv-2602.13208».abTerminalCostate`,
  `Papers.«arxiv-2602.13208».abDiscreteCostatePredictor`,
  `Papers.«arxiv-2602.13208».abDiscreteCostateSweep`,
  `Papers.«arxiv-2602.13208».abFbsmStep`,
  `Papers.«arxiv-2602.13208».caputo_vs_ab_costate_end_discrepancy`,
  `Papers.«arxiv-2602.13208».caputo_vs_ab_section7_costate_discrepancy`,
  `Papers.«arxiv-2602.13208».caputo_vs_ab_state_sweep_discrepancy`:
  repaired Atangana–Baleanu forward–backward predictor–corrector sweeps, terminal Volterra
  fixed-point co-state, $\alpha = B = 1$ ODE recovery, and Caputo-vs-AB discrepancy counterexamples.
- `Papers.«arxiv-2602.13208».uncontrolledSet`,
  `Papers.«arxiv-2602.13208».strategy1_1Controls`–`strategy1_3Controls`,
  `Papers.«arxiv-2602.13208».strategy2_1Controls`–`strategy2_3Controls`,
  `Papers.«arxiv-2602.13208».strategy3Controls`,
  `Papers.«arxiv-2602.13208».optimalCost`,
  `Papers.«arxiv-2602.13208».optimalCost_antitone`:
  control strategy inclusion lattice, convexity, and infimal cost monotonicity.

## Source correspondence

* `Monkeypox-Spread-Control-preprint.tex`, Section 7
  (`\label{sec:7}`, lines 1709–1916): forward state scheme `\label{bbie1}` (lines 1725–1740),
  time-reversal relation (lines 1745–1748), backward co-state scheme `\label{bbie2}`
  (lines 1751–1773), predictor–corrector weights $a_{j, n+1}, b_{j, n+1}$ (lines 1776–1787),
  Algorithm 1 `\label{algorithm1}` (lines 1799–1808), and Strategies 1–3 (lines 1818–1906).
-/

public section

namespace Papers.arxiv_2602_13208

open Filter MeasureTheory Set
open scoped Topology NNReal

/-! ### Part 1: Predictor–Corrector Quadrature Weights and Exact Consistency -/

/-- Predictor quadrature weight $b_{j, n+1} = (n + 1 - j)^\alpha - (n - j)^\alpha$. -/
noncomputable def predictorWeight (α : ℝ) (j n : ℕ) : ℝ :=
  ((n + 1 - j : ℕ) : ℝ) ^ α - ((n - j : ℕ) : ℝ) ^ α

/-- Unapplied definitional equality for `predictorWeight`. -/
theorem predictorWeight_def :
    predictorWeight = fun (α : ℝ) (j n : ℕ) ↦
      ((n + 1 - j : ℕ) : ℝ) ^ α - ((n - j : ℕ) : ℝ) ^ α := by rfl

/-- Pointwise evaluation of `predictorWeight`. -/
@[simp] theorem predictorWeight_apply (α : ℝ) (j n : ℕ) :
    predictorWeight α j n = ((n + 1 - j : ℕ) : ℝ) ^ α - ((n - j : ℕ) : ℝ) ^ α := by rfl

/-- Repaired corrector quadrature weight $a_{j, n+1}$ for the fractional Adams–Bashforth–Moulton
method, fixing the sign before $(n - j)^{\alpha+1}$ when $1 \le j \le n$. -/
noncomputable def correctorWeight (α : ℝ) (j n : ℕ) : ℝ :=
  if j = 0 then (n : ℝ) ^ (α + 1) - ((n : ℝ) - α) * ((n + 1 : ℕ) : ℝ) ^ α
  else ((n - j + 2 : ℕ) : ℝ) ^ (α + 1) + ((n - j : ℕ) : ℝ) ^ (α + 1) -
    2 * ((n - j + 1 : ℕ) : ℝ) ^ (α + 1)

/-- Unapplied definitional equality for `correctorWeight`. -/
theorem correctorWeight_def :
    correctorWeight = fun (α : ℝ) (j n : ℕ) ↦
      if j = 0 then (n : ℝ) ^ (α + 1) - ((n : ℝ) - α) * ((n + 1 : ℕ) : ℝ) ^ α
      else ((n - j + 2 : ℕ) : ℝ) ^ (α + 1) + ((n - j : ℕ) : ℝ) ^ (α + 1) -
        2 * ((n - j + 1 : ℕ) : ℝ) ^ (α + 1) := by rfl

/-- Evaluation of `correctorWeight` at $j = 0$. -/
@[simp] theorem correctorWeight_zero (α : ℝ) (n : ℕ) :
    correctorWeight α 0 n = (n : ℝ) ^ (α + 1) - ((n : ℝ) - α) * ((n + 1 : ℕ) : ℝ) ^ α := by
  simp [correctorWeight_def]

/-- Evaluation of `correctorWeight` at $j = k + 1$. -/
@[simp] theorem correctorWeight_succ (α : ℝ) (k n : ℕ) :
    correctorWeight α (k + 1) n =
      ((n - (k + 1) + 2 : ℕ) : ℝ) ^ (α + 1) + ((n - (k + 1) : ℕ) : ℝ) ^ (α + 1) -
        2 * ((n - (k + 1) + 1 : ℕ) : ℝ) ^ (α + 1) := by
  simp [correctorWeight_def]

/-- Literal $j \ge 1$ corrector weight printed in Section 7 of the preprint
with the erroneous sign $- (n - j)^{\alpha+1}$. -/
noncomputable def literalCorrectorWeight (α : ℝ) (j n : ℕ) : ℝ :=
  ((n - j + 2 : ℕ) : ℝ) ^ (α + 1) - ((n - j : ℕ) : ℝ) ^ (α + 1) -
    2 * ((n - j + 1 : ℕ) : ℝ) ^ (α + 1)

/-- Counterexample showing the literal printed $j \ge 1$ corrector weight is negative and violates
positive quadrature on constants (e.g., at $\alpha = 1/2$, $j = 1$, $n = 2$). -/
theorem literalCorrectorWeight_neg_example :
    literalCorrectorWeight (1 / 2) 1 2 < 0 := by
  dsimp [literalCorrectorWeight]
  norm_num
  have hsqrt3 : (3 : ℝ) ^ (3 / 2 : ℝ) < 11 / 2 := by
    have h1 : ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = 27 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (3 / 2 : ℝ)]
  have hsqrt2 : (11 / 2 : ℝ) < 2 * (2 : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
  linarith

/-- Strict positivity of `predictorWeight α j n` whenever $\alpha > 0$ and $j \le n$. -/
theorem predictorWeight_pos {α : ℝ} (hα : 0 < α) {j n : ℕ} (hjn : j ≤ n) :
    0 < predictorWeight α j n := by
  rw [predictorWeight_apply, sub_pos]
  refine Real.rpow_lt_rpow (Nat.cast_nonneg _) ?_ hα
  exact_mod_cast (by omega : n - j < n + 1 - j)

/-- Exact telescoping sum of the predictor weights:
$\sum_{j=0}^{n} b_{j, n+1} = (n + 1)^\alpha$. -/
theorem sum_predictorWeight {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), predictorWeight α j n = ((n + 1 : ℕ) : ℝ) ^ α := by
  have heq : ∑ j ∈ Finset.range (n + 1), predictorWeight α j n =
      ∑ k ∈ Finset.range (n + 1), (((k + 1 : ℕ) : ℝ) ^ α - ((k : ℕ) : ℝ) ^ α) := by
    refine Finset.sum_bij (fun j _ ↦ n - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun k hk ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.mem_range] at hj ⊢; omega
    · rw [Finset.mem_range] at hj₁ hj₂; omega
    · rw [Finset.mem_range] at hk; exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
    · rw [Finset.mem_range] at hj
      rw [predictorWeight_apply, show n + 1 - j = n - j + 1 by omega]
  rw [heq, Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ α) (n + 1), Nat.cast_zero,
    Real.zero_rpow hα.ne', sub_zero]

/-- Exact predictor quadrature consistency on constant integrands. -/
theorem predictor_quadrature_const {α h : ℝ} (hα : 0 < α) (hh : 0 ≤ h) (n : ℕ) :
    h ^ α / Real.Gamma (α + 1) * ∑ j ∈ Finset.range (n + 1), predictorWeight α j n =
      (((n + 1 : ℕ) : ℝ) * h) ^ α / Real.Gamma (α + 1) := by
  rw [sum_predictorWeight hα n, Real.mul_rpow (Nat.cast_nonneg _) hh]; ring

/-- Exact telescoping sum of the corrector weights:
$1 + \sum_{j=0}^{n} a_{j, n+1} = (\alpha + 1) (n + 1)^\alpha$. -/
theorem one_add_sum_correctorWeight {α : ℝ} (hα : 0 < α) (n : ℕ) :
    1 + ∑ j ∈ Finset.range (n + 1), correctorWeight α j n =
      (α + 1) * ((n + 1 : ℕ) : ℝ) ^ α := by
  rw [Finset.sum_range_succ', correctorWeight_zero]
  have hsum : ∑ k ∈ Finset.range n, correctorWeight α (k + 1) n =
      ((n + 1 : ℕ) : ℝ) ^ (α + 1) - (1 : ℝ) ^ (α + 1) - ((n : ℕ) : ℝ) ^ (α + 1) +
        (0 : ℝ) ^ (α + 1) := by
    have hrew : ∑ k ∈ Finset.range n, correctorWeight α (k + 1) n =
        ∑ m ∈ Finset.range n,
          ((((m + 2 : ℕ) : ℝ) ^ (α + 1) - ((m + 1 : ℕ) : ℝ) ^ (α + 1)) -
            (((m + 1 : ℕ) : ℝ) ^ (α + 1) - ((m : ℕ) : ℝ) ^ (α + 1))) := by
      refine Finset.sum_bij (fun k _ ↦ n - (k + 1)) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
        (fun m hm ↦ ?_) (fun k hk ↦ ?_)
      · rw [Finset.mem_range] at hk ⊢; omega
      · rw [Finset.mem_range] at hk₁ hk₂; omega
      · rw [Finset.mem_range] at hm; exact ⟨n - 1 - m, Finset.mem_range.mpr (by omega), by omega⟩
      · rw [Finset.mem_range] at hk
        rw [correctorWeight_succ, show n - (k + 1) + 2 = n - (k + 1) + 1 + 1 by omega]
        ring
    rw [hrew, Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (α + 1)) n,
      Finset.sum_range_sub (fun m : ℕ ↦ (m : ℝ) ^ (α + 1)) n, Nat.zero_add, Nat.cast_one]
    ring
  rw [hsum, Real.one_rpow, Real.zero_rpow (by linarith), Real.rpow_add_one (by positivity)]
  push_cast; ring

/-- Exact corrector quadrature consistency on constant integrands. -/
theorem corrector_quadrature_const {α h : ℝ} (hα : 0 < α) (hh : 0 ≤ h) (n : ℕ) :
    h ^ α / Real.Gamma (α + 2) * (1 + ∑ j ∈ Finset.range (n + 1), correctorWeight α j n) =
      (((n + 1 : ℕ) : ℝ) * h) ^ α / Real.Gamma (α + 1) := by
  rw [one_add_sum_correctorWeight hα n, show α + 2 = (α + 1) + 1 by ring,
    Real.Gamma_add_one (by linarith), Real.mul_rpow (Nat.cast_nonneg _) hh]
  field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne',
    (by linarith : α + 1 ≠ 0)]

/-- Strict positivity of `correctorWeight α j n` whenever $0 < \alpha$ and $j \le n$. -/
theorem correctorWeight_pos {α : ℝ} (hα0 : 0 < α) {j n : ℕ} (_ : j ≤ n) :
    0 < correctorWeight α j n := by
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [correctorWeight_zero, sub_pos]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.cast_zero, zero_sub, neg_mul, Real.zero_rpow (by linarith : α + 1 ≠ 0)]
      have h1 : (0 : ℝ) < α * ((0 + 1 : ℕ) : ℝ) ^ α := by positivity
      linarith
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hmvt : ∃ c ∈ Set.Ioo (n : ℝ) (n + 1 : ℝ),
          ((n + 1 : ℕ) : ℝ) ^ (α + 1) - (n : ℝ) ^ (α + 1) =
            (α + 1) * c ^ α * (((n + 1 : ℕ) : ℝ) - n) := by
        have hdiff : ∀ y ∈ Set.Ioo (n : ℝ) (n + 1 : ℝ),
            HasDerivAt (fun z : ℝ ↦ z ^ (α + 1)) ((α + 1) * y ^ α) y := fun y hy ↦ by
          have := Real.hasDerivAt_rpow_const (x := y) (p := α + 1)
            (Or.inl (hn_pos.trans hy.1).ne')
          simpa [add_sub_cancel_right] using this
        have hcont : ContinuousOn (fun z : ℝ ↦ z ^ (α + 1)) (Set.Icc (n : ℝ) (n + 1 : ℝ)) :=
          ContinuousOn.rpow_const continuousOn_id fun z hz ↦ Or.inl (hn_pos.trans_le hz.1).ne'
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ (α + 1))
          (fun y ↦ (α + 1) * y ^ α) (by linarith : (n : ℝ) < n + 1) hcont
          (fun y hy ↦ hdiff y hy)
        refine ⟨c, hc, ?_⟩
        have hden : (((n + 1 : ℕ) : ℝ) - (n : ℝ)) = 1 := by push_cast; ring
        have hce' : (α + 1) * c ^ α = (((n + 1 : ℕ) : ℝ) ^ (α + 1) - (n : ℝ) ^ (α + 1)) /
            (((n + 1 : ℕ) : ℝ) - n) := by push_cast at hce ⊢; exact hce
        rw [hden, div_one] at hce'
        rw [hden, mul_one, hce']
      obtain ⟨c, hc, hslope⟩ := hmvt
      have hsub1 : (((n + 1 : ℕ) : ℝ) - n) = 1 := by push_cast; ring
      rw [hsub1, mul_one] at hslope
      have hc_lt : c ^ α < ((n + 1 : ℕ) : ℝ) ^ α :=
        Real.rpow_lt_rpow (hn_pos.trans hc.1).le (by push_cast; exact hc.2) hα0
      have hlt : ((n + 1 : ℕ) : ℝ) ^ (α + 1) - (n : ℝ) ^ (α + 1) <
          (α + 1) * ((n + 1 : ℕ) : ℝ) ^ α := by
        calc ((n + 1 : ℕ) : ℝ) ^ (α + 1) - (n : ℝ) ^ (α + 1)
            = (α + 1) * c ^ α := hslope
          _ < (α + 1) * ((n + 1 : ℕ) : ℝ) ^ α := mul_lt_mul_of_pos_left hc_lt (by linarith)
      rw [Real.rpow_add_one (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)] at hlt
      push_cast at hlt ⊢; linarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    rw [correctorWeight_succ]
    let m : ℕ := n - (k + 1)
    change 0 < ((m + 2 : ℕ) : ℝ) ^ (α + 1) + ((m : ℕ) : ℝ) ^ (α + 1) -
      2 * ((m + 1 : ℕ) : ℝ) ^ (α + 1)
    have hconv := strictConvexOn_rpow (by linarith : 1 < α + 1)
    have hmem1 : ((m : ℕ) : ℝ) ∈ Set.Ici (0 : ℝ) := Nat.cast_nonneg _
    have hmem2 : ((m + 2 : ℕ) : ℝ) ∈ Set.Ici (0 : ℝ) := Nat.cast_nonneg _
    have hne : ((m : ℕ) : ℝ) ≠ ((m + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m ≠ m + 2)
    have hlt := hconv.2 hmem1 hmem2 hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hmid : (1 / 2 : ℝ) • ((m : ℕ) : ℝ) + (1 / 2 : ℝ) • ((m + 2 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hmid] at hlt
    simp only [smul_eq_mul] at hlt
    linarith

/-! ### Part 2: Time-Reversal Bridge, Adams Forward–Backward Sweep, and Algorithm 1 -/

/-- Exact time-reversal bridge relating the right-sided and left-sided Atangana–Baleanu–Caputo
fractional derivatives on $[0, t_f]$:
$\prescript{\mathrm{ABC}}{t}D_{t_f}^\alpha \lambda(t) =
\prescript{\mathrm{ABC}}{0}D_{t_f - t}^\alpha (s \mapsto \lambda(t_f - s))(t_f - t)$. -/
theorem abcDerivRight_eq_abcDeriv_timeRev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α B tf : ℝ) (lam : ℝ → E) (t : ℝ) :
    MeasureTheory.abcDerivRight α B tf lam t =
      MeasureTheory.abcDeriv α B 0 (fun s ↦ lam (tf - s)) (tf - t) := by
  simpa only [zero_add] using MeasureTheory.abcDerivRight_eq_left_comp_sub α B 0 tf lam t

/-- Explicit Adams–Bashforth fractional predictor state $\mathbf{X}^p(t_{n+1})$ from
`\eqref{bbie1}`. -/
noncomputable def discreteStatePredictor (p : MonkeypoxRates) (α h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ)
    (X : ℕ → EuclideanSpace ℝ (Fin 8)) (n : ℕ) : EuclideanSpace ℝ (Fin 8) :=
  x₀ + (h ^ α / Real.Gamma (α + 1)) • ∑ j ∈ Finset.range (n + 1),
    predictorWeight α j n • controlledDrift p α (U j) (X j)

/-- Unapplied definitional equality for `discreteStatePredictor`. -/
theorem discreteStatePredictor_def (p : MonkeypoxRates) (α h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ)
    (X : ℕ → EuclideanSpace ℝ (Fin 8)) (n : ℕ) :
    discreteStatePredictor p α h x₀ U X n =
      x₀ + (h ^ α / Real.Gamma (α + 1)) • ∑ j ∈ Finset.range (n + 1),
        predictorWeight α j n • controlledDrift p α (U j) (X j) := by rfl

/-- Forward Adams predictor–corrector state sweep (`\eqref{bbie1}`) generating the discrete
state trajectory $\mathbf{X}(t_0), \mathbf{X}(t_1), \dots$ from $\mathbf{X}(t_0) = x_0$. -/
noncomputable def discreteStateSweep (p : MonkeypoxRates) (α h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) : ℕ → EuclideanSpace ℝ (Fin 8)
  | 0 => x₀
  | n + 1 =>
    let Xprev : ℕ → EuclideanSpace ℝ (Fin 8) := fun j ↦
      if _ : j ≤ n then discreteStateSweep p α h x₀ U j else 0
    let Xp := discreteStatePredictor p α h x₀ U Xprev n
    x₀ + (h ^ α / Real.Gamma (α + 2)) •
      (controlledDrift p α (U (n + 1)) Xp +
        ∑ j ∈ Finset.range (n + 1), correctorWeight α j n • controlledDrift p α (U j) (Xprev j))

/-- Initial condition $\mathbf{X}(t_0) = x_0$ for `discreteStateSweep`. -/
@[simp] theorem discreteStateSweep_zero (p : MonkeypoxRates) (α h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) :
    discreteStateSweep p α h x₀ U 0 = x₀ := by simp [discreteStateSweep]

/-- Corrector step identity (`\eqref{bbie1}`) for `discreteStateSweep` at step $n + 1$. -/
theorem discreteStateSweep_succ (p : MonkeypoxRates) (α h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) (n : ℕ) :
    discreteStateSweep p α h x₀ U (n + 1) =
      x₀ + (h ^ α / Real.Gamma (α + 2)) •
        (controlledDrift p α (U (n + 1))
          (discreteStatePredictor p α h x₀ U (discreteStateSweep p α h x₀ U) n) +
        ∑ j ∈ Finset.range (n + 1),
          correctorWeight α j n •
            controlledDrift p α (U j) (discreteStateSweep p α h x₀ U j)) := by
  have hcongr : ∑ j ∈ Finset.range (n + 1),
      correctorWeight α j n • controlledDrift p α (U j)
        (if _ : j ≤ n then discreteStateSweep p α h x₀ U j else 0) =
      ∑ j ∈ Finset.range (n + 1),
        correctorWeight α j n • controlledDrift p α (U j) (discreteStateSweep p α h x₀ U j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [hjn]
  have hp_congr : discreteStatePredictor p α h x₀ U
      (fun j ↦ if _ : j ≤ n then discreteStateSweep p α h x₀ U j else 0) n =
      discreteStatePredictor p α h x₀ U (discreteStateSweep p α h x₀ U) n := by
    dsimp [discreteStatePredictor]
    congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [hjn]
  conv_lhs => rw [discreteStateSweep]
  dsimp only
  rw [hp_congr, hcongr]

/-- Explicit Adams–Bashforth fractional predictor co-state $\mathbf{\Lambda}^p(t_{N - n - 1})$
from `\eqref{bbie2}` indexed in backward steps $n$ (so index $k$ in the helper denotes
$\mathbf{\Lambda}(t_{N - k})$). -/
noncomputable def discreteCostatePredictor (p : MonkeypoxRates) (α h : ℝ) (N : ℕ)
    (X : ℕ → EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ)
    (Λrev : ℕ → EuclideanSpace ℝ (Fin 8)) (n : ℕ) : EuclideanSpace ℝ (Fin 8) :=
  (h ^ α / Real.Gamma (α + 1)) • ∑ j ∈ Finset.range (n + 1),
    predictorWeight α j n • costateRHS p α (X (N - j)) (U (N - j)) (Λrev j)

private noncomputable def discreteCostateRev (p : MonkeypoxRates) (α h : ℝ) (N : ℕ)
    (X : ℕ → EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin 8)
  | 0 => 0
  | n + 1 =>
    let Λprev : ℕ → EuclideanSpace ℝ (Fin 8) := fun j ↦
      if _ : j ≤ n then discreteCostateRev p α h N X U j else 0
    let Λp := discreteCostatePredictor p α h N X U Λprev n
    (h ^ α / Real.Gamma (α + 2)) •
      (costateRHS p α (X (N - n - 1)) (U (N - n - 1)) Λp +
        ∑ j ∈ Finset.range (n + 1),
          correctorWeight α j n • costateRHS p α (X (N - j)) (U (N - j)) (Λprev j))

/-- Backward Adams predictor–corrector co-state sweep (`\eqref{bbie2}`) returning
$\mathbf{\Lambda}(t_m)$ on grid nodes $0 \le m \le N$ (with $\mathbf{\Lambda}(t_N) = 0$ at the
terminal index $N$). -/
noncomputable def discreteCostateSweep (p : MonkeypoxRates) (α h : ℝ) (N : ℕ)
    (X : ℕ → EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) (m : ℕ) :
    EuclideanSpace ℝ (Fin 8) :=
  discreteCostateRev p α h N X U (N - m)

/-- Terminal condition $\mathbf{\Lambda}(t_N) = 0$ of `discreteCostateSweep`. -/
@[simp] theorem discreteCostateSweep_end (p : MonkeypoxRates) (α h : ℝ) (N : ℕ)
    (X : ℕ → EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) :
    discreteCostateSweep p α h N X U N = 0 := by
  simp [discreteCostateSweep, discreteCostateRev]

/-- Corrector step identity (`\eqref{bbie2}`) for `discreteCostateSweep` at node $N - n - 1$ for
$n < N$. -/
theorem discreteCostateSweep_backward_step (p : MonkeypoxRates) (α h : ℝ) (N n : ℕ)
    (hn : n < N) (X : ℕ → EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) :
    discreteCostateSweep p α h N X U (N - n - 1) =
      (h ^ α / Real.Gamma (α + 2)) •
        (costateRHS p α (X (N - n - 1)) (U (N - n - 1))
          (discreteCostatePredictor p α h N X U
            (fun j ↦ discreteCostateSweep p α h N X U (N - j)) n) +
        ∑ j ∈ Finset.range (n + 1), correctorWeight α j n •
          costateRHS p α (X (N - j)) (U (N - j))
            (discreteCostateSweep p α h N X U (N - j))) := by
  have hidx : N - (N - n - 1) = n + 1 := by omega
  simp only [discreteCostateSweep, hidx]
  conv_lhs => rw [discreteCostateRev]
  dsimp only
  have heq : ∀ j ∈ Finset.range (n + 1),
      (if _ : j ≤ n then discreteCostateRev p α h N X U j else 0) =
        discreteCostateRev p α h N X U (N - (N - j)) := fun j hj ↦ by
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjj : N - (N - j) = j := by omega
    simp [hjn, hjj]
  have hsum : ∑ j ∈ Finset.range (n + 1), correctorWeight α j n •
        costateRHS p α (X (N - j)) (U (N - j))
          (if _ : j ≤ n then discreteCostateRev p α h N X U j else 0) =
      ∑ j ∈ Finset.range (n + 1), correctorWeight α j n •
        costateRHS p α (X (N - j)) (U (N - j))
          (discreteCostateRev p α h N X U (N - (N - j))) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [heq j hj]
  have hpred : discreteCostatePredictor p α h N X U
        (fun j ↦ if _ : j ≤ n then discreteCostateRev p α h N X U j else 0) n =
      discreteCostatePredictor p α h N X U
        (fun j ↦ discreteCostateRev p α h N X U (N - (N - j))) n := by
    dsimp [discreteCostatePredictor]
    refine congrArg ((h ^ α / Real.Gamma (α + 1)) • ·)
      (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjj : N - (N - j) = j := by omega
    simp [hjn, hjj]
  rw [hpred, hsum]

/-- One iteration of the forward–backward sweep method (`\label{algorithm1}`): given weights $w$
and current discrete controls $U$, compute the forward state sweep $\mathbf{X}$, backward co-state
sweep $\mathbf{\Lambda}$, and updated discrete control vector via `optimalControlProjection`. -/
noncomputable def fbsmStep (p : MonkeypoxRates) (α h : ℝ) (w : Fin 3 → ℝ) (N : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) (m : ℕ) : Fin 3 → ℝ :=
  let X := discreteStateSweep p α h x₀ U
  let Λ := discreteCostateSweep p α h N X U
  optimalControlProjection w (X m) (Λ m)

/-- Unapplied definitional equality for `fbsmStep`. -/
theorem fbsmStep_def (p : MonkeypoxRates) (α h : ℝ) (w : Fin 3 → ℝ) (N : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) :
    fbsmStep p α h w N x₀ U = fun m ↦
      optimalControlProjection w (discreteStateSweep p α h x₀ U m)
        (discreteCostateSweep p α h N (discreteStateSweep p α h x₀ U) U m) := by rfl

/-- Every iterate produced by `fbsmStep` takes values pointwise in `controlBox`. -/
theorem fbsmStep_mem_controlBox (p : MonkeypoxRates) (α h : ℝ) (w : Fin 3 → ℝ) (N : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) (m : ℕ) :
    fbsmStep p α h w N x₀ U m ∈ controlBox :=
  optimalControlProjection_mem_controlBox w _ _

/-! ### Part 2B: Repaired Atangana–Baleanu Predictor–Corrector Forward–Backward Sweep -/

/-- Explicit Atangana–Baleanu fractional Adams–Bashforth predictor state
$\mathbf{X}^p_{\mathrm{AB}}(t_{n+1})$, restoring the instantaneous $(1-\alpha)/B$ algebraic term
and the $\alpha/B$ scaling on the Riemann–Liouville predictor sum. -/
noncomputable def abDiscreteStatePredictor (p : MonkeypoxRates) (α B h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ)
    (X : ℕ → EuclideanSpace ℝ (Fin 8)) (n : ℕ) : EuclideanSpace ℝ (Fin 8) :=
  x₀ + ((1 - α) / B) • controlledDrift p α (U n) (X n) +
    (α * h ^ α / (B * Real.Gamma (α + 1))) • ∑ j ∈ Finset.range (n + 1),
      predictorWeight α j n • controlledDrift p α (U j) (X j)

/-- Definitional unfolding of `abDiscreteStatePredictor`. -/
theorem abDiscreteStatePredictor_def (p : MonkeypoxRates) (α B h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ)
    (X : ℕ → EuclideanSpace ℝ (Fin 8)) (n : ℕ) :
    abDiscreteStatePredictor p α B h x₀ U X n =
      x₀ + ((1 - α) / B) • controlledDrift p α (U n) (X n) +
        (α * h ^ α / (B * Real.Gamma (α + 1))) • ∑ j ∈ Finset.range (n + 1),
          predictorWeight α j n • controlledDrift p α (U j) (X j) := by rfl

/-- Repaired Atangana–Baleanu forward Adams predictor–corrector state sweep generating the
discrete trajectory $\mathbf{X}_{\mathrm{AB}}(t_n)$ from $\mathbf{X}_{\mathrm{AB}}(t_0) = x_0$. -/
noncomputable def abDiscreteStateSweep (p : MonkeypoxRates) (α B h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) : ℕ → EuclideanSpace ℝ (Fin 8)
  | 0 => x₀
  | n + 1 =>
    let Xprev : ℕ → EuclideanSpace ℝ (Fin 8) := fun j ↦
      if _ : j ≤ n then abDiscreteStateSweep p α B h x₀ U j else 0
    let Xp := abDiscreteStatePredictor p α B h x₀ U Xprev n
    x₀ + ((1 - α) / B) • controlledDrift p α (U (n + 1)) Xp +
      (α * h ^ α / (B * Real.Gamma (α + 2))) •
        (controlledDrift p α (U (n + 1)) Xp +
          ∑ j ∈ Finset.range (n + 1),
            correctorWeight α j n • controlledDrift p α (U j) (Xprev j))

/-- Initial condition $\mathbf{X}_{\mathrm{AB}}(t_0) = x_0$ for `abDiscreteStateSweep`. -/
@[simp] theorem abDiscreteStateSweep_zero (p : MonkeypoxRates) (α B h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) :
    abDiscreteStateSweep p α B h x₀ U 0 = x₀ := by simp [abDiscreteStateSweep]

/-- Corrector step identity for `abDiscreteStateSweep` at step $n + 1$. -/
theorem abDiscreteStateSweep_succ (p : MonkeypoxRates) (α B h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) (n : ℕ) :
    abDiscreteStateSweep p α B h x₀ U (n + 1) =
      x₀ + ((1 - α) / B) • controlledDrift p α (U (n + 1))
          (abDiscreteStatePredictor p α B h x₀ U (abDiscreteStateSweep p α B h x₀ U) n) +
        (α * h ^ α / (B * Real.Gamma (α + 2))) •
          (controlledDrift p α (U (n + 1))
            (abDiscreteStatePredictor p α B h x₀ U (abDiscreteStateSweep p α B h x₀ U) n) +
          ∑ j ∈ Finset.range (n + 1),
            correctorWeight α j n •
              controlledDrift p α (U j) (abDiscreteStateSweep p α B h x₀ U j)) := by
  have hmem : ∀ j ∈ Finset.range (n + 1),
      (if _ : j ≤ n then abDiscreteStateSweep p α B h x₀ U j else 0) =
        abDiscreteStateSweep p α B h x₀ U j := fun j hj ↦ by
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); simp [hjn]
  have hcongr : ∑ j ∈ Finset.range (n + 1), correctorWeight α j n • controlledDrift p α (U j)
        (if _ : j ≤ n then abDiscreteStateSweep p α B h x₀ U j else 0) =
      ∑ j ∈ Finset.range (n + 1), correctorWeight α j n •
        controlledDrift p α (U j) (abDiscreteStateSweep p α B h x₀ U j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hmem j hj]
  have hp_congr : abDiscreteStatePredictor p α B h x₀ U
      (fun j ↦ if _ : j ≤ n then abDiscreteStateSweep p α B h x₀ U j else 0) n =
      abDiscreteStatePredictor p α B h x₀ U (abDiscreteStateSweep p α B h x₀ U) n := by
    dsimp [abDiscreteStatePredictor]
    have hnn : n ≤ n := le_rfl; simp only [hnn]
    congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); simp [hjn]
  conv_lhs => rw [abDiscreteStateSweep]
  dsimp only
  rw [hp_congr, hcongr]

/-- At $\alpha = 1, B = 1$, `abDiscreteStatePredictor` recovers `discreteStatePredictor`. -/
theorem abDiscreteStatePredictor_one_one (p : MonkeypoxRates) (h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ)
    (X : ℕ → EuclideanSpace ℝ (Fin 8)) (n : ℕ) :
    abDiscreteStatePredictor p 1 1 h x₀ U X n = discreteStatePredictor p 1 h x₀ U X n := by
  simp [abDiscreteStatePredictor, discreteStatePredictor]

/-- At $\alpha = 1, B = 1$, `abDiscreteStateSweep` recovers the classical Caputo/ODE scheme
`discreteStateSweep p 1 h x₀ U`. -/
theorem abDiscreteStateSweep_one_one (p : MonkeypoxRates) (h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) :
    abDiscreteStateSweep p 1 1 h x₀ U = discreteStateSweep p 1 h x₀ U := by
  funext n; induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | n
    · simp
    · rw [abDiscreteStateSweep_succ, discreteStateSweep_succ]
      have hpred : abDiscreteStatePredictor p 1 1 h x₀ U
            (abDiscreteStateSweep p 1 1 h x₀ U) n =
          discreteStatePredictor p 1 h x₀ U (discreteStateSweep p 1 h x₀ U) n := by
        rw [abDiscreteStatePredictor_one_one, discreteStatePredictor_def,
          discreteStatePredictor_def]
        refine congrArg (_ + ·)
          (congrArg _ (Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj)]))
      have hsum : ∑ j ∈ Finset.range (n + 1), correctorWeight 1 j n •
            controlledDrift p 1 (U j) (abDiscreteStateSweep p 1 1 h x₀ U j) =
          ∑ j ∈ Finset.range (n + 1), correctorWeight 1 j n •
            controlledDrift p 1 (U j) (discreteStateSweep p 1 h x₀ U j) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj)]
      rw [hpred, hsum]; simp

private lemma costateRHS_eq_add_adjoint (p : MonkeypoxRates) (α : ℝ)
    {x : EuclideanSpace ℝ (Fin 8)} (u : Fin 3 → ℝ) (lam : EuclideanSpace ℝ (Fin 8))
    (hNh : totalHuman x ≠ 0) (hNr : totalRodent x ≠ 0) :
    costateRHS p α x u lam = mkCompartments 0 1 1 0 0 0 0 0 +
      ContinuousLinearMap.adjoint (fderiv ℝ (controlledDrift p α u) x) lam := by
  apply ext_inner_right (𝕜 := ℝ); intro dx
  rw [inner_add_left, inner_costateRHS_eq p α u lam dx hNh hNr,
    ContinuousLinearMap.adjoint_inner_left]
  congr 1; rw [inner_euclidean8_eq]; simp; ring

private lemma contractingWith_abTerminalMap (p : MonkeypoxRates) {α B : ℝ}
    {x : EuclideanSpace ℝ (Fin 8)} {u : Fin 3 → ℝ}
    (hα1 : α ≤ 1) (hB : 0 < B) (hNh : totalHuman x ≠ 0) (hNr : totalRodent x ≠ 0)
    (hsmall : ((1 - α) / B) * ‖fderiv ℝ (controlledDrift p α u) x‖ < 1) :
    ∃ K : ℝ≥0, ContractingWith K
      (fun lam ↦ ((1 - α) / B) • costateRHS p α x u lam) := by
  have hcoef : 0 ≤ (1 - α) / B := div_nonneg (sub_nonneg.mpr hα1) hB.le
  let K : ℝ≥0 := ⟨((1 - α) / B) * ‖fderiv ℝ (controlledDrift p α u) x‖,
    mul_nonneg hcoef (norm_nonneg _)⟩
  refine ⟨K, NNReal.coe_lt_coe.mp hsmall, LipschitzWith.of_dist_le_mul fun l₁ l₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub,
    costateRHS_eq_add_adjoint p α u l₁ hNh hNr,
    costateRHS_eq_add_adjoint p α u l₂ hNh hNr,
    add_sub_add_left_eq_sub, ← map_sub, norm_smul, Real.norm_of_nonneg hcoef]
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hcoef).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map]; exact (mul_assoc _ _ _).symm

/-- Terminal fixed-point co-state $\Lambda_{\mathrm{AB}}(t_N)$ solving
$\Lambda = \frac{1-\alpha}{B} \nabla_x \mathcal{H}(x, u, \Lambda)$ via Banach's contraction
mapping theorem when the terminal algebraic operator is contractive (and defaulting to `0`
outside the contracting regime, e.g., at $\alpha = 1$). -/
noncomputable def abTerminalCostate (p : MonkeypoxRates) (α B : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (u : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 8) := by
  classical
  exact if h : ∃ K : ℝ≥0, ContractingWith K
      (fun lam ↦ ((1 - α) / B) • costateRHS p α x u lam)
    then h.choose_spec.fixedPoint (fun lam ↦ ((1 - α) / B) • costateRHS p α x u lam)
    else 0

/-- Exact terminal Volterra fixed-point equation for `abTerminalCostate` under the AB algebraic
contraction condition $\frac{1-\alpha}{B} \|D_x f(u, x)\| < 1$. -/
theorem abTerminalCostate_eq {p : MonkeypoxRates} {α B : ℝ}
    {x : EuclideanSpace ℝ (Fin 8)} {u : Fin 3 → ℝ}
    (hα1 : α ≤ 1) (hB : 0 < B) (hNh : totalHuman x ≠ 0) (hNr : totalRodent x ≠ 0)
    (hsmall : ((1 - α) / B) * ‖fderiv ℝ (controlledDrift p α u) x‖ < 1) :
    abTerminalCostate p α B x u =
      ((1 - α) / B) • costateRHS p α x u (abTerminalCostate p α B x u) := by
  classical
  have hex : ∃ K : ℝ≥0, ContractingWith K
      (fun lam ↦ ((1 - α) / B) • costateRHS p α x u lam) :=
    contractingWith_abTerminalMap p hα1 hB hNh hNr hsmall
  have hdef : abTerminalCostate p α B x u = hex.choose_spec.fixedPoint
      (fun lam ↦ ((1 - α) / B) • costateRHS p α x u lam) := by
    simp only [abTerminalCostate, hex, ↓reduceDIte]
  rw [hdef]
  exact hex.choose_spec.fixedPoint_isFixedPt.symm

/-- Non-vanishing of `abTerminalCostate` whenever $\alpha < 1$, $B > 0$, $N_h(x) \ne 0$,
$N_r(x) \ne 0$, and the algebraic map is contractive (because the $E_h$-component of
`costateRHS` at `0` equals $1$). -/
theorem abTerminalCostate_ne_zero {p : MonkeypoxRates} {α B : ℝ}
    {x : EuclideanSpace ℝ (Fin 8)} {u : Fin 3 → ℝ}
    (hα1 : α < 1) (hB : 0 < B) (hNh : totalHuman x ≠ 0) (hNr : totalRodent x ≠ 0)
    (hsmall : ((1 - α) / B) * ‖fderiv ℝ (controlledDrift p α u) x‖ < 1) :
    abTerminalCostate p α B x u ≠ 0 := by
  intro h0
  have heq := abTerminalCostate_eq hα1.le hB hNh hNr hsmall
  have heh := congrArg eh heq
  rw [h0, eh_zero, eh_smul, costateRHS_def, eh_mkCompartments] at heh
  simp only [sh_zero, eh_zero, ih_zero, qh_zero, zero_mul, add_zero, sub_zero, mul_one] at heh
  exact div_ne_zero (sub_pos.mpr hα1).ne' hB.ne' heh.symm

/-- At $\alpha = 1$, the terminal algebraic fixed-point co-state vanishes identically. -/
@[simp] theorem abTerminalCostate_one (p : MonkeypoxRates) (B : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (u : Fin 3 → ℝ) :
    abTerminalCostate p 1 B x u = 0 := by
  classical
  have hT0 : (fun lam ↦ ((1 - (1 : ℝ)) / B) • costateRHS p 1 x u lam) = fun _ ↦ 0 := by
    ext lam; simp
  have hex : ∃ K : ℝ≥0, ContractingWith K
      (fun lam ↦ ((1 - (1 : ℝ)) / B) • costateRHS p 1 x u lam) :=
    ⟨0, zero_lt_one, by rw [hT0]; exact LipschitzWith.const 0⟩
  have hdef : abTerminalCostate p 1 B x u = hex.choose_spec.fixedPoint
      (fun lam ↦ ((1 - (1 : ℝ)) / B) • costateRHS p 1 x u lam) := by
    simp only [abTerminalCostate, hex, ↓reduceDIte]
  rw [hdef]
  exact (hex.choose_spec.fixedPoint_unique (by simp [Function.IsFixedPt])).symm

/-- Repaired Atangana–Baleanu fractional Adams–Bashforth predictor co-state
$\mathbf{\Lambda}^p_{\mathrm{AB}}(t_{N - n - 1})$ indexed in backward steps $n$. -/
noncomputable def abDiscreteCostatePredictor (p : MonkeypoxRates) (α B h : ℝ) (N : ℕ)
    (X : ℕ → EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ)
    (Λrev : ℕ → EuclideanSpace ℝ (Fin 8)) (n : ℕ) : EuclideanSpace ℝ (Fin 8) :=
  ((1 - α) / B) • costateRHS p α (X (N - n)) (U (N - n)) (Λrev n) +
    (α * h ^ α / (B * Real.Gamma (α + 1))) • ∑ j ∈ Finset.range (n + 1),
      predictorWeight α j n • costateRHS p α (X (N - j)) (U (N - j)) (Λrev j)

/-- Definitional unfolding of `abDiscreteCostatePredictor`. -/
theorem abDiscreteCostatePredictor_def (p : MonkeypoxRates) (α B h : ℝ) (N : ℕ)
    (X : ℕ → EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ)
    (Λrev : ℕ → EuclideanSpace ℝ (Fin 8)) (n : ℕ) :
    abDiscreteCostatePredictor p α B h N X U Λrev n =
      ((1 - α) / B) • costateRHS p α (X (N - n)) (U (N - n)) (Λrev n) +
        (α * h ^ α / (B * Real.Gamma (α + 1))) • ∑ j ∈ Finset.range (n + 1),
          predictorWeight α j n • costateRHS p α (X (N - j)) (U (N - j)) (Λrev j) := by rfl

private noncomputable def abDiscreteCostateRev (p : MonkeypoxRates) (α B h : ℝ) (N : ℕ)
    (X : ℕ → EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin 8)
  | 0 => abTerminalCostate p α B (X N) (U N)
  | n + 1 =>
    let Λprev : ℕ → EuclideanSpace ℝ (Fin 8) := fun j ↦
      if _ : j ≤ n then abDiscreteCostateRev p α B h N X U j else 0
    let Λp := abDiscreteCostatePredictor p α B h N X U Λprev n
    ((1 - α) / B) • costateRHS p α (X (N - n - 1)) (U (N - n - 1)) Λp +
      (α * h ^ α / (B * Real.Gamma (α + 2))) •
        (costateRHS p α (X (N - n - 1)) (U (N - n - 1)) Λp +
          ∑ j ∈ Finset.range (n + 1),
            correctorWeight α j n • costateRHS p α (X (N - j)) (U (N - j)) (Λprev j))

/-- Repaired Atangana–Baleanu backward Adams predictor–corrector co-state sweep returning
$\mathbf{\Lambda}_{\mathrm{AB}}(t_m)$ on grid nodes $0 \le m \le N$, initialized at the
Volterra terminal fixed point `abTerminalCostate p α B (X N) (U N)`. -/
noncomputable def abDiscreteCostateSweep (p : MonkeypoxRates) (α B h : ℝ) (N : ℕ)
    (X : ℕ → EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) (m : ℕ) :
    EuclideanSpace ℝ (Fin 8) :=
  abDiscreteCostateRev p α B h N X U (N - m)

/-- Terminal value $\mathbf{\Lambda}_{\mathrm{AB}}(t_N) = \mathrm{abTerminalCostate}$ of
`abDiscreteCostateSweep`. -/
@[simp] theorem abDiscreteCostateSweep_end (p : MonkeypoxRates) (α B h : ℝ) (N : ℕ)
    (X : ℕ → EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) :
    abDiscreteCostateSweep p α B h N X U N = abTerminalCostate p α B (X N) (U N) := by
  simp [abDiscreteCostateSweep, abDiscreteCostateRev]

/-- The terminal value of `abDiscreteCostateSweep` satisfies the Volterra algebraic fixed-point
equation when $\alpha \le 1$, $B > 0$, $N_h(X_N) \ne 0$, $N_r(X_N) \ne 0$, and
$\frac{1-\alpha}{B} \|D_x f(U_N, X_N)\| < 1$. -/
theorem abDiscreteCostateSweep_end_eq (p : MonkeypoxRates) {α B : ℝ} (h : ℝ) (N : ℕ)
    {X : ℕ → EuclideanSpace ℝ (Fin 8)} {U : ℕ → Fin 3 → ℝ}
    (hα1 : α ≤ 1) (hB : 0 < B) (hNh : totalHuman (X N) ≠ 0) (hNr : totalRodent (X N) ≠ 0)
    (hsmall : ((1 - α) / B) * ‖fderiv ℝ (controlledDrift p α (U N)) (X N)‖ < 1) :
    abDiscreteCostateSweep p α B h N X U N =
      ((1 - α) / B) • costateRHS p α (X N) (U N) (abDiscreteCostateSweep p α B h N X U N) := by
  rw [abDiscreteCostateSweep_end]
  exact abTerminalCostate_eq hα1 hB hNh hNr hsmall

/-- The terminal value of `abDiscreteCostateSweep` is nonzero whenever $\alpha < 1$, $B > 0$,
$N_h(X_N) \ne 0$, $N_r(X_N) \ne 0$, and $\frac{1-\alpha}{B} \|D_x f(U_N, X_N)\| < 1$. -/
theorem abDiscreteCostateSweep_end_ne_zero (p : MonkeypoxRates) {α B : ℝ} (h : ℝ) (N : ℕ)
    {X : ℕ → EuclideanSpace ℝ (Fin 8)} {U : ℕ → Fin 3 → ℝ}
    (hα1 : α < 1) (hB : 0 < B) (hNh : totalHuman (X N) ≠ 0) (hNr : totalRodent (X N) ≠ 0)
    (hsmall : ((1 - α) / B) * ‖fderiv ℝ (controlledDrift p α (U N)) (X N)‖ < 1) :
    abDiscreteCostateSweep p α B h N X U N ≠ 0 := by
  rw [abDiscreteCostateSweep_end]
  exact abTerminalCostate_ne_zero hα1 hB hNh hNr hsmall

/-- Backward corrector step identity for `abDiscreteCostateSweep` at node $N - n - 1$ for
$n < N$. -/
theorem abDiscreteCostateSweep_backward_step (p : MonkeypoxRates) (α B h : ℝ) (N n : ℕ)
    (hn : n < N) (X : ℕ → EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) :
    abDiscreteCostateSweep p α B h N X U (N - n - 1) =
      ((1 - α) / B) • costateRHS p α (X (N - n - 1)) (U (N - n - 1))
          (abDiscreteCostatePredictor p α B h N X U
            (fun j ↦ abDiscreteCostateSweep p α B h N X U (N - j)) n) +
        (α * h ^ α / (B * Real.Gamma (α + 2))) •
          (costateRHS p α (X (N - n - 1)) (U (N - n - 1))
            (abDiscreteCostatePredictor p α B h N X U
              (fun j ↦ abDiscreteCostateSweep p α B h N X U (N - j)) n) +
          ∑ j ∈ Finset.range (n + 1), correctorWeight α j n •
            costateRHS p α (X (N - j)) (U (N - j))
              (abDiscreteCostateSweep p α B h N X U (N - j))) := by
  have hidx : N - (N - n - 1) = n + 1 := by omega
  simp only [abDiscreteCostateSweep, hidx]
  conv_lhs => rw [abDiscreteCostateRev]
  dsimp only
  have hsum : ∑ j ∈ Finset.range (n + 1), correctorWeight α j n •
        costateRHS p α (X (N - j)) (U (N - j))
          (if _ : j ≤ n then abDiscreteCostateRev p α B h N X U j else 0) =
      ∑ j ∈ Finset.range (n + 1), correctorWeight α j n •
        costateRHS p α (X (N - j)) (U (N - j))
          (abDiscreteCostateRev p α B h N X U (N - (N - j))) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjj : N - (N - j) = j := by omega
    simp [hjn, hjj]
  have hpred : abDiscreteCostatePredictor p α B h N X U
        (fun j ↦ if _ : j ≤ n then abDiscreteCostateRev p α B h N X U j else 0) n =
      abDiscreteCostatePredictor p α B h N X U
        (fun j ↦ abDiscreteCostateRev p α B h N X U (N - (N - j))) n := by
    dsimp [abDiscreteCostatePredictor]
    have hnn : n ≤ n := le_rfl
    have hjjn : N - (N - n) = n := by omega
    simp only [hnn, hjjn]
    congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjj : N - (N - j) = j := by omega
    simp [hjn, hjj]
  rw [hpred, hsum]

/-- At $\alpha = 1, B = 1$, `abDiscreteCostateSweep` recovers the classical Caputo/ODE backward
sweep `discreteCostateSweep p 1 h N X U`. -/
theorem abDiscreteCostateSweep_one_one (p : MonkeypoxRates) (h : ℝ) (N : ℕ)
    (X : ℕ → EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) :
    abDiscreteCostateSweep p 1 1 h N X U = discreteCostateSweep p 1 h N X U := by
  have hrev : ∀ k, abDiscreteCostateRev p 1 1 h N X U k =
      discreteCostateRev p 1 h N X U k := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | n
      · simp [abDiscreteCostateRev, discreteCostateRev]
      · rw [abDiscreteCostateRev, discreteCostateRev]
        have hprev : ∀ j ∈ Finset.range (n + 1),
            (if _ : j ≤ n then abDiscreteCostateRev p 1 1 h N X U j else 0) =
              if _ : j ≤ n then discreteCostateRev p 1 h N X U j else 0 := fun j hj ↦ by
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simp [hjn, ih j (Finset.mem_range.mp hj)]
        have hsum : ∑ j ∈ Finset.range (n + 1), correctorWeight 1 j n •
              costateRHS p 1 (X (N - j)) (U (N - j))
                (if _ : j ≤ n then abDiscreteCostateRev p 1 1 h N X U j else 0) =
            ∑ j ∈ Finset.range (n + 1), correctorWeight 1 j n •
              costateRHS p 1 (X (N - j)) (U (N - j))
                (if _ : j ≤ n then discreteCostateRev p 1 h N X U j else 0) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hprev j hj]
        have hpred : abDiscreteCostatePredictor p 1 1 h N X U
              (fun j ↦ if _ : j ≤ n then abDiscreteCostateRev p 1 1 h N X U j else 0) n =
            discreteCostatePredictor p 1 h N X U
              (fun j ↦ if _ : j ≤ n then discreteCostateRev p 1 h N X U j else 0) n := by
          simp only [abDiscreteCostatePredictor, discreteCostatePredictor, sub_self, zero_div,
            zero_smul, zero_add, one_mul]
          refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ by rw [hprev j hj])
        dsimp only; rw [hpred, hsum]; simp
  funext m; exact hrev (N - m)

/-- One iteration of the repaired Atangana–Baleanu forward–backward sweep method: compute the
forward AB state sweep $\mathbf{X}_{\mathrm{AB}}$, backward AB co-state sweep
$\mathbf{\Lambda}_{\mathrm{AB}}$, and updated discrete control vector via
`optimalControlProjection`. -/
noncomputable def abFbsmStep (p : MonkeypoxRates) (α B h : ℝ) (w : Fin 3 → ℝ) (N : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) (m : ℕ) : Fin 3 → ℝ :=
  let X := abDiscreteStateSweep p α B h x₀ U
  let Λ := abDiscreteCostateSweep p α B h N X U
  optimalControlProjection w (X m) (Λ m)

/-- Unapplied definitional equality for `abFbsmStep`. -/
theorem abFbsmStep_def (p : MonkeypoxRates) (α B h : ℝ) (w : Fin 3 → ℝ) (N : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) :
    abFbsmStep p α B h w N x₀ U = fun m ↦
      optimalControlProjection w (abDiscreteStateSweep p α B h x₀ U m)
        (abDiscreteCostateSweep p α B h N (abDiscreteStateSweep p α B h x₀ U) U m) := by rfl

/-- Every iterate produced by `abFbsmStep` takes values pointwise in `controlBox`. -/
theorem abFbsmStep_mem_controlBox (p : MonkeypoxRates) (α B h : ℝ) (w : Fin 3 → ℝ) (N : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (U : ℕ → Fin 3 → ℝ) (m : ℕ) :
    abFbsmStep p α B h w N x₀ U m ∈ controlBox :=
  optimalControlProjection_mem_controlBox w _ _

/-! ### Part 2C: Caputo-vs-AB Sweep Discrepancy Counterexamples -/

/-- General terminal co-state discrepancy between the literal Caputo-style scheme
`discreteCostateSweep` (`\eqref{bbie2}`, which forces $\Lambda(t_N) = 0$) and the repaired AB
scheme `abDiscreteCostateSweep` (which solves $\Lambda(t_N) = \frac{1-\alpha}{B} \nabla_x
\mathcal{H}(X_N, U_N, \Lambda(t_N)) \ne 0$) for any $\alpha < 1$, $B > 0$, nonzero populations,
and contractive terminal algebraic gain (in particular all $0 < \alpha < 1$). -/
theorem caputo_vs_ab_costate_end_discrepancy (p : MonkeypoxRates) {α B : ℝ} (h : ℝ) (N : ℕ)
    {X : ℕ → EuclideanSpace ℝ (Fin 8)} {U : ℕ → Fin 3 → ℝ}
    (hα1 : α < 1) (hB : 0 < B) (hNh : totalHuman (X N) ≠ 0) (hNr : totalRodent (X N) ≠ 0)
    (hsmall : ((1 - α) / B) * ‖fderiv ℝ (controlledDrift p α (U N)) (X N)‖ < 1) :
    discreteCostateSweep p α h N X U N = 0 ∧
      abDiscreteCostateSweep p α B h N X U N ≠ 0 ∧
      discreteCostateSweep p α h N X U N ≠ abDiscreteCostateSweep p α B h N X U N := by
  have h0 : discreteCostateSweep p α h N X U N = 0 := discreteCostateSweep_end p α h N X U
  have hne : abDiscreteCostateSweep p α B h N X U N ≠ 0 :=
    abDiscreteCostateSweep_end_ne_zero p h N hα1 hB hNh hNr hsmall
  exact ⟨h0, hne, fun heq ↦ hne (heq.symm.trans h0)⟩

private lemma rpow_nine_tenths_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlt : a ^ (9 : ℕ) < b ^ (10 : ℕ)) : a ^ (9 / 10 : ℝ) < b := by
  refine lt_of_pow_lt_pow_left₀ 10 hb ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num; exact hlt

private lemma rpow_half_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlt : a < b ^ (2 : ℕ)) : a ^ (1 / 2 : ℝ) < b := by
  refine lt_of_pow_lt_pow_left₀ 2 hb ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num; exact hlt

private lemma lt_rpow_half {a b : ℝ} (hb : 0 ≤ b) (hlt : a ^ (2 : ℕ) < b) :
    a < b ^ (1 / 2 : ℝ) := by
  refine lt_of_pow_lt_pow_left₀ 2 (Real.rpow_nonneg hb _) ?_
  rw [← Real.rpow_natCast (b ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hb]; norm_num; exact hlt

private lemma sq_lin5_le {a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 A0 A1 A2 A3 A4 : ℝ}
    (ha0 : |a0| ≤ A0) (ha1 : |a1| ≤ A1) (ha2 : |a2| ≤ A2) (ha3 : |a3| ≤ A3) (ha4 : |a4| ≤ A4) :
    (a0 * x0 + a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4) ^ 2 ≤
      (A0 ^ 2 + A1 ^ 2 + A2 ^ 2 + A3 ^ 2 + A4 ^ 2) *
        (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) := by
  have hcs : (a0 * x0 + a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4) ^ 2 ≤
      (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) *
        (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) := by
    simpa [Fin.sum_univ_five] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      ![a0, a1, a2, a3, a4] ![x0, x1, x2, x3, x4]
  have hsq {a A : ℝ} (h : |a| ≤ A) : a ^ 2 ≤ A ^ 2 :=
    (sq_abs a).symm.trans_le (pow_le_pow_left₀ (abs_nonneg a) h 2)
  have ha : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 ≤
      A0 ^ 2 + A1 ^ 2 + A2 ^ 2 + A3 ^ 2 + A4 ^ 2 := by
    linarith only [hsq ha0, hsq ha1, hsq ha2, hsq ha3, hsq ha4]
  exact hcs.trans (mul_le_mul_of_nonneg_right ha (by positivity))

private lemma sq_lin3_le {a0 a1 a2 x0 x1 x2 A0 A1 A2 : ℝ}
    (ha0 : |a0| ≤ A0) (ha1 : |a1| ≤ A1) (ha2 : |a2| ≤ A2) :
    (a0 * x0 + a1 * x1 + a2 * x2) ^ 2 ≤
      (A0 ^ 2 + A1 ^ 2 + A2 ^ 2) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := by
  simpa only [zero_mul, add_zero, zero_pow two_ne_zero] using
    sq_lin5_le ha0 ha1 ha2 (x0 := x0) (x1 := x1) (x2 := x2) (a3 := 0) (A3 := 0) (x3 := 0)
      (a4 := 0) (A4 := 0) (x4 := 0) (by norm_num) (by norm_num)

private lemma sq_lin2_le {a0 a1 x0 x1 A0 A1 : ℝ} (ha0 : |a0| ≤ A0) (ha1 : |a1| ≤ A1) :
    (a0 * x0 + a1 * x1) ^ 2 ≤ (A0 ^ 2 + A1 ^ 2) * (x0 ^ 2 + x1 ^ 2) := by
  simpa only [zero_mul, add_zero, zero_pow two_ne_zero] using
    sq_lin3_le ha0 ha1 (x0 := x0) (x1 := x1) (a2 := 0) (A2 := 0) (x2 := 0) (by norm_num)

private lemma section7_nine_tenths_bounds :
    let α : ℝ := 9 / 10
    (0 ≤ section7Rates.β1 ^ α ∧ section7Rates.β1 ^ α < 1 / 100) ∧
    (0 ≤ section7Rates.β2 ^ α ∧ section7Rates.β2 ^ α < 73 / 10) ∧
    (0 ≤ section7Rates.β3 ^ α ∧ section7Rates.β3 ^ α < 51 / 10) ∧
    (0 ≤ section7Rates.α1 ^ α ∧ section7Rates.α1 ^ α < 1 / 2) ∧
    (0 ≤ section7Rates.α2 ^ α ∧ section7Rates.α2 ^ α < 19 / 10) ∧
    (0 ≤ section7Rates.α3 ^ α ∧ section7Rates.α3 ^ α < 1 / 2) ∧
    (0 ≤ section7Rates.φ ^ α ∧ section7Rates.φ ^ α < 19 / 10) ∧
    (0 ≤ section7Rates.τ ^ α ∧ section7Rates.τ ^ α ≤ 1) ∧
    (0 ≤ section7Rates.γ ^ α ∧ section7Rates.γ ^ α ≤ 1) ∧
    (0 ≤ section7Rates.μh ^ α ∧ section7Rates.μh ^ α < 1 / 10) ∧
    (0 ≤ section7Rates.μr ^ α ∧ section7Rates.μr ^ α ≤ 3 / 2) ∧
    (0 ≤ section7Rates.δh ^ α ∧ section7Rates.δh ^ α < 1 / 2) ∧
    (0 ≤ section7Rates.δr ^ α ∧ section7Rates.δr ^ α ≤ 1) := by
  have bnd {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (h : x ^ (9 : ℕ) < u ^ (10 : ℕ)) :
      0 ≤ x ^ (9 / 10 : ℝ) ∧ x ^ (9 / 10 : ℝ) < u :=
    ⟨Real.rpow_nonneg hx _, rpow_nine_tenths_lt hx hu h⟩
  have le1 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
      0 ≤ x ^ (9 / 10 : ℝ) ∧ x ^ (9 / 10 : ℝ) ≤ 1 :=
    ⟨Real.rpow_nonneg hx0 _, Real.rpow_le_one hx0 hx1 (by norm_num)⟩
  refine ⟨bnd (by norm_num) (by norm_num) (by norm_num),
    bnd (by norm_num) (by norm_num) (by norm_num), bnd (by norm_num) (by norm_num) (by norm_num),
    bnd (by norm_num) (by norm_num) (by norm_num), bnd (by norm_num) (by norm_num) (by norm_num),
    bnd (by norm_num) (by norm_num) (by norm_num), bnd (by norm_num) (by norm_num) (by norm_num),
    le1 (by norm_num) (by norm_num), le1 (by norm_num) (by norm_num),
    bnd (by norm_num) (by norm_num) (by norm_num),
    ⟨Real.rpow_nonneg (by norm_num) _, by
      simpa using Real.rpow_le_self_of_one_le (x := (3 / 2 : ℝ)) (y := (9 / 10 : ℝ))
        (by norm_num) (by norm_num)⟩,
    bnd (by norm_num) (by norm_num) (by norm_num), le1 (by norm_num) (by norm_num)⟩

private lemma section7_basis_inner (lam dx : EuclideanSpace ℝ (Fin 8)) :
    inner ℝ lam (fderiv ℝ (controlledDrift section7Rates (9 / 10) 0)
        section7InitialPoint dx) =
      inner ℝ (costateRHS section7Rates (9 / 10) section7InitialPoint 0 lam) dx -
        ih dx - eh dx := by
  have hi := inner_costateRHS_eq section7Rates (9 / 10) 0 (x := section7InitialPoint) lam dx
    (by simp) (by simp)
  linarith

private lemma opNorm_fderiv_controlledDrift_section7_lt_ten :
    ‖fderiv ℝ (controlledDrift section7Rates (9 / 10) 0) section7InitialPoint‖ < 10 := by
  obtain ⟨hb1, hb2, hb3, ha1, ha2, ha3, hφ, hτ, hγ, hμh, hμr, hδh, hδr⟩ :=
    section7_nine_tenths_bounds
  have hop : ‖fderiv ℝ (controlledDrift section7Rates (9 / 10) 0) section7InitialPoint‖ ≤
      98 / 10 + 1 / 50 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun dx ↦ ?_
    let b1 := section7Rates.β1 ^ (9 / 10 : ℝ)
    let b2 := section7Rates.β2 ^ (9 / 10 : ℝ)
    let b3 := section7Rates.β3 ^ (9 / 10 : ℝ)
    let μh := section7Rates.μh ^ (9 / 10 : ℝ)
    let μr := section7Rates.μr ^ (9 / 10 : ℝ)
    set L := fderiv ℝ (controlledDrift section7Rates (9 / 10) 0) section7InitialPoint
    set cCross : ℝ := b1 * (4 / 5)
    set vOff : EuclideanSpace ℝ (Fin 8) :=
      mkCompartments (-cCross * ir dx) (cCross * ir dx) 0 0 0 0 0 0
    set vBlk : EuclideanSpace ℝ (Fin 8) := L dx - vOff
    have hi0 := section7_basis_inner (mkCompartments 1 0 0 0 0 0 0 0) dx
    have hi1 := section7_basis_inner (mkCompartments 0 1 0 0 0 0 0 0) dx
    have hi2 := section7_basis_inner (mkCompartments 0 0 1 0 0 0 0 0) dx
    have hi3 := section7_basis_inner (mkCompartments 0 0 0 1 0 0 0 0) dx
    have hi4 := section7_basis_inner (mkCompartments 0 0 0 0 1 0 0 0) dx
    have hi5 := section7_basis_inner (mkCompartments 0 0 0 0 0 1 0 0) dx
    have hi6 := section7_basis_inner (mkCompartments 0 0 0 0 0 0 1 0) dx
    have hi7 := section7_basis_inner (mkCompartments 0 0 0 0 0 0 0 1) dx
    simp only [inner_euclidean8_eq, costateRHS_def, section7InitialPoint_def, sh_mkCompartments,
      eh_mkCompartments, ih_mkCompartments, qh_mkCompartments, rh_mkCompartments,
      sr_mkCompartments, er_mkCompartments, ir_mkCompartments, totalHuman_mkCompartments,
      totalRodent_mkCompartments, Pi.zero_apply, one_mul, zero_mul, add_zero, zero_add]
      at hi0 hi1 hi2 hi3 hi4 hi5 hi6 hi7
    rw [← section7InitialPoint_def] at hi0 hi1 hi2 hi3 hi4 hi5 hi6 hi7
    have hsh : sh vBlk = (-(b1 * (1 / 20) + b2 * (1 / 10)) * (1 / 5) - μh) * sh dx +
        ((b1 * (1 / 20) + b2 * (1 / 10)) * (4 / 5)) * eh dx +
        (-(4 / 5) * (b2 * (9 / 10) - b1 * (1 / 20))) * ih dx +
        ((b1 * (1 / 20) + b2 * (1 / 10)) * (4 / 5) + section7Rates.φ ^ (9 / 10 : ℝ)) * qh dx +
        ((b1 * (1 / 20) + b2 * (1 / 10)) * (4 / 5)) * rh dx := by
      simp only [vBlk, sh_sub, vOff, sh_mkCompartments, L, hi0, cCross]; ring
    have heh : eh vBlk = ((b1 * (1 / 20) + b2 * (1 / 10)) * (1 / 5)) * sh dx +
        (-((b1 * (1 / 20) + b2 * (1 / 10)) * (4 / 5) + section7Rates.α1 ^ (9 / 10 : ℝ) +
          section7Rates.α2 ^ (9 / 10 : ℝ) + μh)) * eh dx +
        ((4 / 5) * (b2 * (9 / 10) - b1 * (1 / 20))) * ih dx +
        (-((b1 * (1 / 20) + b2 * (1 / 10)) * (4 / 5))) * qh dx +
        (-((b1 * (1 / 20) + b2 * (1 / 10)) * (4 / 5))) * rh dx := by
      simp only [vBlk, eh_sub, vOff, eh_mkCompartments, L, hi1, cCross]; ring
    have hih : ih vBlk = section7Rates.α1 ^ (9 / 10 : ℝ) * eh dx +
        (-(μh + section7Rates.δh ^ (9 / 10 : ℝ) + section7Rates.γ ^ (9 / 10 : ℝ))) * ih dx := by
      simp only [vBlk, ih_sub, vOff, ih_mkCompartments, L, hi2]; ring
    have hqh : qh vBlk = section7Rates.α2 ^ (9 / 10 : ℝ) * eh dx +
        (-(section7Rates.φ ^ (9 / 10 : ℝ) + section7Rates.τ ^ (9 / 10 : ℝ) + μh +
          section7Rates.δh ^ (9 / 10 : ℝ))) * qh dx := by
      simp only [vBlk, qh_sub, vOff, qh_mkCompartments, L, hi3]; ring
    have hrh : rh vBlk = section7Rates.γ ^ (9 / 10 : ℝ) * ih dx +
        section7Rates.τ ^ (9 / 10 : ℝ) * qh dx + (-μh) * rh dx := by
      simp only [vBlk, rh_sub, vOff, rh_mkCompartments, L, hi4]; ring
    have hsr : sr vBlk = (-(b3 * (1 / 20) * (1 / 5) + μr)) * sr dx +
        (b3 * (4 / 5) * (1 / 20)) * er dx + (-(b3 * (4 / 5) * (19 / 20))) * ir dx := by
      simp only [vBlk, sr_sub, vOff, sr_mkCompartments, L, hi5]; ring
    have her : er vBlk = (b3 * (1 / 20) * (1 / 5)) * sr dx +
        (-(b3 * (4 / 5) * (1 / 20) + μr + section7Rates.α3 ^ (9 / 10 : ℝ))) * er dx +
        (b3 * (4 / 5) * (19 / 20)) * ir dx := by
      simp only [vBlk, er_sub, vOff, er_mkCompartments, L, hi6]; ring
    have hir : ir vBlk = section7Rates.α3 ^ (9 / 10 : ℝ) * er dx +
        (-(μr + section7Rates.δr ^ (9 / 10 : ℝ))) * ir dx := by
      simp only [vBlk, ir_sub, vOff, ir_mkCompartments, L, hi7]; ring
    clear hi0 hi1 hi2 hi3 hi4 hi5 hi6 hi7
    let SH : ℝ := (sh dx) ^ 2 + (eh dx) ^ 2 + (ih dx) ^ 2 + (qh dx) ^ 2 + (rh dx) ^ 2
    let SR : ℝ := (sr dx) ^ 2 + (er dx) ^ 2 + (ir dx) ^ 2
    have hlam : 0 ≤ b1 * (1 / 20) + b2 * (1 / 10) ∧ b1 * (1 / 20) + b2 * (1 / 10) ≤ 3 / 4 :=
      ⟨by dsimp only [b1, b2]; linarith only [hb1.1, hb2.1],
        by dsimp only [b1, b2]; linarith only [hb1.2, hb2.2]⟩
    have h45 : |(b1 * (1 / 20) + b2 * (1 / 10)) * (4 / 5)| ≤ 3 / 5 :=
      abs_le.mpr ⟨by linarith only [hlam.1], by linarith only [hlam.2]⟩
    have h45n : |-((b1 * (1 / 20) + b2 * (1 / 10)) * (4 / 5))| ≤ 3 / 5 := by rw [abs_neg]; exact h45
    have hcross : |(4 / 5 : ℝ) * (b2 * (9 / 10) - b1 * (1 / 20))| ≤ 53 / 10 :=
      abs_le.mpr ⟨by dsimp only [b1, b2]; linarith only [hb1.2, hb2.1],
        by dsimp only [b1, b2]; linarith only [hb1.1, hb2.2]⟩
    have hcross_n : |-(4 / 5 : ℝ) * (b2 * (9 / 10) - b1 * (1 / 20))| ≤ 53 / 10 := by
      rw [neg_mul, abs_neg]; exact hcross
    have h0 : sh vBlk ^ 2 ≤
        ((1 / 4 : ℝ) ^ 2 + (3 / 5) ^ 2 + (53 / 10) ^ 2 + (5 / 2) ^ 2 + (3 / 5) ^ 2) * SH := by
      rw [hsh]; refine sq_lin5_le (abs_le.mpr ⟨by dsimp only [μh]; linarith only [hlam.2, hμh.2],
        by dsimp only [μh]; linarith only [hlam.1, hμh.1]⟩) h45 hcross_n
        (abs_le.mpr ⟨by linarith only [hlam.1, hφ.1], by linarith only [hlam.2, hφ.2]⟩) h45
    have h1 : eh vBlk ^ 2 ≤
        ((3 / 20 : ℝ) ^ 2 + (31 / 10) ^ 2 + (53 / 10) ^ 2 + (3 / 5) ^ 2 + (3 / 5) ^ 2) * SH := by
      rw [heh]; refine sq_lin5_le
        (abs_le.mpr ⟨by linarith only [hlam.1], by linarith only [hlam.2]⟩)
        (abs_le.mpr ⟨by dsimp only [μh]; linarith only [hlam.2, ha1.2, ha2.2, hμh.2],
          by dsimp only [μh]; linarith only [hlam.1, ha1.1, ha2.1, hμh.1]⟩) hcross h45n h45n
    have h2 : ih vBlk ^ 2 ≤ ((1 / 2 : ℝ) ^ 2 + (16 / 10 : ℝ) ^ 2) * (eh dx ^ 2 + ih dx ^ 2) := by
      rw [hih]; exact sq_lin2_le (abs_le.mpr ⟨by linarith only [ha1.1], by linarith only [ha1.2]⟩)
        (abs_le.mpr ⟨by dsimp only [μh]; linarith only [hμh.2, hδh.2, hγ.2],
          by dsimp only [μh]; linarith only [hμh.1, hδh.1, hγ.1]⟩)
    have h3 : qh vBlk ^ 2 ≤ ((19 / 10 : ℝ) ^ 2 + (35 / 10 : ℝ) ^ 2) * (eh dx ^ 2 + qh dx ^ 2) := by
      rw [hqh]; exact sq_lin2_le (abs_le.mpr ⟨by linarith only [ha2.1], by linarith only [ha2.2]⟩)
        (abs_le.mpr ⟨by dsimp only [μh]; linarith only [hφ.2, hτ.2, hμh.2, hδh.2],
          by dsimp only [μh]; linarith only [hφ.1, hτ.1, hμh.1, hδh.1]⟩)
    have h4 : rh vBlk ^ 2 ≤ ((1 : ℝ) ^ 2 + 1 ^ 2 + (1 / 10) ^ 2) *
        (ih dx ^ 2 + qh dx ^ 2 + rh dx ^ 2) := by
      rw [hrh]; exact sq_lin3_le (abs_le.mpr ⟨by linarith only [hγ.1], by linarith only [hγ.2]⟩)
        (abs_le.mpr ⟨by linarith only [hτ.1], by linarith only [hτ.2]⟩)
        (abs_le.mpr ⟨by dsimp only [μh]; linarith only [hμh.2],
          by dsimp only [μh]; linarith only [hμh.1]⟩)
    have hc52 : |b3 * (4 / 5) * (19 / 20)| ≤ 39 / 10 :=
      abs_le.mpr ⟨by dsimp only [b3]; linarith only [hb3.1],
        by dsimp only [b3]; linarith only [hb3.2]⟩
    have h5 : sr vBlk ^ 2 ≤ ((16 / 10 : ℝ) ^ 2 + (1 / 4) ^ 2 + (39 / 10) ^ 2) * SR := by
      rw [hsr]; exact sq_lin3_le (abs_le.mpr ⟨by dsimp only [b3, μr]; linarith only [hb3.2, hμr.2],
          by dsimp only [b3, μr]; linarith only [hb3.1, hμr.1]⟩)
        (abs_le.mpr ⟨by dsimp only [b3]; linarith only [hb3.1],
          by dsimp only [b3]; linarith only [hb3.2]⟩) (by rw [abs_neg]; exact hc52)
    have h6 : er vBlk ^ 2 ≤ ((1 / 10 : ℝ) ^ 2 + (23 / 10) ^ 2 + (39 / 10) ^ 2) * SR := by
      rw [her]; exact sq_lin3_le (abs_le.mpr ⟨by dsimp only [b3]; linarith only [hb3.1],
          by dsimp only [b3]; linarith only [hb3.2]⟩)
        (abs_le.mpr ⟨by dsimp only [b3, μr]; linarith only [hb3.2, hμr.2, ha3.2],
          by dsimp only [b3, μr]; linarith only [hb3.1, hμr.1, ha3.1]⟩) hc52
    have h7 : ir vBlk ^ 2 ≤ ((1 / 2 : ℝ) ^ 2 + (5 / 2 : ℝ) ^ 2) * (er dx ^ 2 + ir dx ^ 2) := by
      rw [hir]; exact sq_lin2_le (abs_le.mpr ⟨by linarith only [ha3.1], by linarith only [ha3.2]⟩)
        (abs_le.mpr ⟨by dsimp only [μr]; linarith only [hμr.2, hδr.2],
          by dsimp only [μr]; linarith only [hμr.1, hδr.1]⟩)
    have hH : sh vBlk ^ 2 + eh vBlk ^ 2 + ih vBlk ^ 2 + qh vBlk ^ 2 + rh vBlk ^ 2 ≤
        (98 / 10 : ℝ) ^ 2 * SH := by
      dsimp only [SH] at h0 h1 ⊢
      linarith only [h0, h1, h2, h3, h4, sq_nonneg (sh dx), sq_nonneg (eh dx), sq_nonneg (ih dx),
        sq_nonneg (qh dx), sq_nonneg (rh dx)]
    have hR : sr vBlk ^ 2 + er vBlk ^ 2 + ir vBlk ^ 2 ≤ (98 / 10 : ℝ) ^ 2 * SR := by
      dsimp only [SR] at h5 h6 ⊢
      linarith only [h5, h6, h7, sq_nonneg (sr dx), sq_nonneg (er dx), sq_nonneg (ir dx)]
    have hdx_sq : ‖dx‖ ^ 2 = SH + SR := by
      rw [← real_inner_self_eq_norm_sq, inner_euclidean8_eq]; dsimp only [SH, SR]; ring
    have hvBlk_bd : ‖vBlk‖ ≤ (98 / 10 : ℝ) * ‖dx‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [← real_inner_self_eq_norm_sq, inner_euclidean8_eq]
      calc _ = (sh vBlk ^ 2 + eh vBlk ^ 2 + ih vBlk ^ 2 + qh vBlk ^ 2 + rh vBlk ^ 2) +
              (sr vBlk ^ 2 + er vBlk ^ 2 + ir vBlk ^ 2) := by ring
        _ ≤ (98 / 10 : ℝ) ^ 2 * SH + (98 / 10 : ℝ) ^ 2 * SR := add_le_add hH hR
        _ = ((98 / 10 : ℝ) * ‖dx‖) ^ 2 := by rw [mul_pow, hdx_sq]; ring
    have hvOff_bd : ‖vOff‖ ≤ (1 / 50 : ℝ) * ‖dx‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [← real_inner_self_eq_norm_sq, inner_euclidean8_eq]
      simp only [vOff, sh_mkCompartments, eh_mkCompartments, ih_mkCompartments, qh_mkCompartments,
        rh_mkCompartments, sr_mkCompartments, er_mkCompartments, ir_mkCompartments]
      have hc : cCross ^ 2 ≤ (1 / 100 : ℝ) ^ 2 :=
        sq_le_sq' (by dsimp only [cCross, b1]; linarith only [hb1.1])
          (by dsimp only [cCross, b1]; linarith only [hb1.2])
      have hir_sq : (ir dx) ^ 2 ≤ ‖dx‖ ^ 2 := by
        rw [hdx_sq]; dsimp only [SH, SR]; linarith only [sq_nonneg (sh dx), sq_nonneg (eh dx),
          sq_nonneg (ih dx), sq_nonneg (qh dx), sq_nonneg (rh dx), sq_nonneg (sr dx),
          sq_nonneg (er dx)]
      calc _ = 2 * cCross ^ 2 * (ir dx) ^ 2 := by ring
        _ ≤ 2 * (1 / 100 : ℝ) ^ 2 * ‖dx‖ ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc zero_le_two) hir_sq (sq_nonneg _)
              (by positivity)
        _ ≤ ((1 / 50 : ℝ) * ‖dx‖) ^ 2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    rw [show L dx = vBlk + vOff by simp [vBlk]]
    calc ‖vBlk + vOff‖ ≤ ‖vBlk‖ + ‖vOff‖ := norm_add_le _ _
      _ ≤ (98 / 10 : ℝ) * ‖dx‖ + (1 / 50 : ℝ) * ‖dx‖ := add_le_add hvBlk_bd hvOff_bd
      _ = (98 / 10 + 1 / 50) * ‖dx‖ := by ring
  linarith

/-- Concrete `section7Rates` witness at $\alpha = 9/10$ and $B = 1$ (evaluated at
`section7InitialPoint`) showing that `discreteCostateSweep` vanishes at $t_N$ while
`abDiscreteCostateSweep` is strictly nonzero. -/
theorem caputo_vs_ab_section7_costate_discrepancy (N : ℕ) (h : ℝ) :
    let X : ℕ → EuclideanSpace ℝ (Fin 8) := fun _ ↦ section7InitialPoint
    let U : ℕ → Fin 3 → ℝ := 0
    discreteCostateSweep section7Rates (9 / 10) h N X U N = 0 ∧
      abDiscreteCostateSweep section7Rates (9 / 10) 1 h N X U N ≠ 0 ∧
      discreteCostateSweep section7Rates (9 / 10) h N X U N ≠
        abDiscreteCostateSweep section7Rates (9 / 10) 1 h N X U N := by
  dsimp only
  have hsmall : ((1 - (9 / 10 : ℝ)) / 1) *
      ‖fderiv ℝ (controlledDrift section7Rates (9 / 10) 0) section7InitialPoint‖ < 1 := by
    linarith [opNorm_fderiv_controlledDrift_section7_lt_ten]
  exact caputo_vs_ab_costate_end_discrepancy section7Rates h N (by norm_num) (by norm_num)
    (by simp) (by simp) hsmall

private lemma rpow_half_mem {x l u : ℝ} (hx : 0 ≤ x) (hu0 : 0 ≤ u) (hl : l ^ (2 : ℕ) < x)
    (hu : x < u ^ (2 : ℕ)) : l < x ^ (1 / 2 : ℝ) ∧ x ^ (1 / 2 : ℝ) < u :=
  ⟨lt_rpow_half hx hl, rpow_half_lt hx hu0 hu⟩

private lemma section7_half_drift_bounds :
    let f0 := controlledDrift section7Rates (1 / 2) 0 section7InitialPoint
    ih f0 ≤ 0 ∧ (-1 / 20 : ℝ) ≤ ih f0 ∧ (7 / 50 : ℝ) < qh f0 ∧ qh f0 < 3 / 20 ∧
      0 < rh f0 ∧ rh f0 < 1 / 40 ∧
      (1 / 5 : ℝ) < section7Rates.γ ^ (1 / 2 : ℝ) ∧ section7Rates.γ ^ (1 / 2 : ℝ) < 1 / 4 ∧
      (7 / 10 : ℝ) < section7Rates.τ ^ (1 / 2 : ℝ) ∧ section7Rates.τ ^ (1 / 2 : ℝ) < 3 / 4 ∧
      section7Rates.μh ^ (1 / 2 : ℝ) < 1 / 6 := by
  have ⟨hγ_lo, hγ_hi⟩ := rpow_half_mem (x := section7Rates.γ) (l := 1 / 5) (u := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ⟨hτ_lo, hτ_hi⟩ := rpow_half_mem (x := section7Rates.τ) (l := 7 / 10) (u := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ⟨hμh_lo, hμh_hi⟩ := rpow_half_mem (x := section7Rates.μh) (l := 1 / 8) (u := 1 / 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ⟨hα1_lo, hα1_hi⟩ := rpow_half_mem (x := section7Rates.α1) (l := 1 / 2) (u := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ⟨hα2_lo, hα2_hi⟩ := rpow_half_mem (x := section7Rates.α2) (l := 7 / 5) (u := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ⟨hδh_lo, hδh_hi⟩ := rpow_half_mem (x := section7Rates.δh) (l := 2 / 5) (u := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hih : ih (controlledDrift section7Rates (1 / 2) 0 section7InitialPoint) =
      (section7Rates.α1 ^ (1 / 2 : ℝ) - (section7Rates.μh ^ (1 / 2 : ℝ) +
        section7Rates.δh ^ (1 / 2 : ℝ) + section7Rates.γ ^ (1 / 2 : ℝ))) * (1 / 10) := by
    simp only [ih_controlledDrift, section7InitialPoint_def, eh_mkCompartments, ih_mkCompartments,
      Pi.zero_apply]; ring
  have hqh : qh (controlledDrift section7Rates (1 / 2) 0 section7InitialPoint) =
      section7Rates.α2 ^ (1 / 2 : ℝ) * (1 / 10) := by
    simp only [qh_controlledDrift, section7InitialPoint_def, eh_mkCompartments, qh_mkCompartments,
      ih_mkCompartments, Pi.zero_apply]; ring
  have hrh : rh (controlledDrift section7Rates (1 / 2) 0 section7InitialPoint) =
      section7Rates.γ ^ (1 / 2 : ℝ) * (1 / 10) := by
    simp only [rh_controlledDrift, section7InitialPoint_def, ih_mkCompartments, qh_mkCompartments,
      rh_mkCompartments, sh_mkCompartments, Pi.zero_apply]; ring
  exact ⟨by rw [hih]; linarith, by rw [hih]; linarith, by rw [hqh]; linarith,
    by rw [hqh]; linarith, by rw [hrh]; linarith, by rw [hrh]; linarith,
    hγ_lo, hγ_hi, hτ_lo, hτ_hi, hμh_hi⟩

private lemma section7_half_step_coeff_bounds :
    let h := (1 / 10 : ℝ)
    let α := (1 / 2 : ℝ)
    let c1 := h ^ α / Real.Gamma (α + 1)
    let c2 := (1 - α) / 1 + α * h ^ α / (1 * Real.Gamma (α + 1))
    let d1 := h ^ α / Real.Gamma (α + 2)
    let d2 := α * h ^ α / (1 * Real.Gamma (α + 2))
    (3 / 10 : ℝ) < c1 ∧ c1 < 4 / 9 ∧ (13 / 20 : ℝ) < c2 ∧ c2 < 13 / 18 ∧
      0 < d1 ∧ d1 < 8 / 27 ∧ 0 < d2 := by
  dsimp only
  have hpi_gt : (3 / 2 : ℝ) < √Real.pi := (lt_rpow_half Real.pi_pos.le
    (by nlinarith [Real.pi_gt_three])).trans_eq (Real.sqrt_eq_rpow _).symm
  have hpi_lt : √Real.pi < 2 := by
    simpa only [Real.sqrt_eq_rpow] using rpow_half_lt Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 2)
      (by nlinarith [Real.pi_lt_four])
  have hG32 : Real.Gamma ((1 / 2 : ℝ) + 1) = √Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have hG52 : Real.Gamma ((1 / 2 : ℝ) + 2) = 3 * √Real.pi / 4 := by
    rw [show (1 / 2 : ℝ) + 2 = ((1 / 2 : ℝ) + 1) + 1 by ring,
      Real.Gamma_add_one (by norm_num), hG32]; ring
  have ⟨hh_lo, hh_hi⟩ := rpow_half_mem (x := (1 / 10 : ℝ)) (l := 3 / 10) (u := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hG32_pos : 0 < Real.Gamma ((1 / 2 : ℝ) + 1) := Real.Gamma_pos_of_pos (by norm_num)
  have hG52_pos : 0 < Real.Gamma ((1 / 2 : ℝ) + 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hc1_lo : (3 / 10 : ℝ) < (1 / 10 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma ((1 / 2 : ℝ) + 1) := by
    rw [lt_div_iff₀ hG32_pos, hG32]; nlinarith
  have hc1_hi : (1 / 10 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma ((1 / 2 : ℝ) + 1) < 4 / 9 := by
    rw [div_lt_iff₀ hG32_pos, hG32]; nlinarith
  have hc2_eq : (1 - (1 / 2 : ℝ)) / 1 + (1 / 2 : ℝ) * (1 / 10 : ℝ) ^ (1 / 2 : ℝ) /
      (1 * Real.Gamma ((1 / 2 : ℝ) + 1)) =
      1 / 2 + (1 / 2) * ((1 / 10 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma ((1 / 2 : ℝ) + 1)) := by ring
  have hd1_hi : (1 / 10 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma ((1 / 2 : ℝ) + 2) < 8 / 27 := by
    rw [div_lt_iff₀ hG52_pos, hG52]; nlinarith
  exact ⟨hc1_lo, hc1_hi, by rw [hc2_eq]; linarith, by rw [hc2_eq]; linarith,
    div_pos (by linarith) hG52_pos, hd1_hi, by positivity⟩

private lemma predictorWeight_half_zero : predictorWeight (1 / 2) 0 0 = 1 := by
  rw [predictorWeight_apply]; norm_num

private lemma correctorWeight_half_zero : correctorWeight (1 / 2) 0 0 = 1 / 2 := by
  rw [correctorWeight_zero]
  simp only [Nat.cast_zero, Nat.cast_one, zero_sub, Real.one_rpow, mul_one, zero_add]
  rw [Real.zero_rpow (by norm_num)]; ring

private lemma rh_controlledDrift_section7_add_smul (c : ℝ) :
    let f0 := controlledDrift section7Rates (1 / 2) 0 section7InitialPoint
    rh (controlledDrift section7Rates (1 / 2) 0 (section7InitialPoint + c • f0)) =
      section7Rates.γ ^ (1 / 2 : ℝ) * (1 / 10 + c * ih f0) +
        section7Rates.τ ^ (1 / 2 : ℝ) * (c * qh f0) -
        section7Rates.μh ^ (1 / 2 : ℝ) * (c * rh f0) := by
  simp only [rh_controlledDrift, ih_add, qh_add, rh_add, ih_smul, qh_smul, rh_smul,
    Pi.zero_apply, zero_mul, add_zero, section7InitialPoint_def, ih_mkCompartments,
    qh_mkCompartments, rh_mkCompartments]
  ring

private lemma rh_discreteStateSweep_section7_lt :
    rh (discreteStateSweep section7Rates (1 / 2) (1 / 10) section7InitialPoint 0 1) < 3 / 100 := by
  obtain ⟨hih_neg, _, hqh_lo, hqh_hi, hrh_pos, hrh_hi, hγ_lo, hγ_hi, hτ_lo, hτ_hi, _⟩ :=
    section7_half_drift_bounds
  obtain ⟨hc1_lo, hc1_hi, _, _, hd1_pos, hd1_hi, _⟩ := section7_half_step_coeff_bounds
  set c1 := (1 / 10 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma ((1 / 2 : ℝ) + 1)
  set d1 := (1 / 10 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma ((1 / 2 : ℝ) + 2)
  set f0 := controlledDrift section7Rates (1 / 2) 0 section7InitialPoint
  have hxp : discreteStatePredictor section7Rates (1 / 2) (1 / 10) section7InitialPoint 0
      (discreteStateSweep section7Rates (1 / 2) (1 / 10) section7InitialPoint 0) 0 =
      section7InitialPoint + c1 • f0 := by
    rw [discreteStatePredictor_def, zero_add, Finset.sum_range_one, predictorWeight_half_zero,
      one_smul]; simp [c1, f0]
  rw [discreteStateSweep_succ, hxp, zero_add, Finset.sum_range_one, correctorWeight_half_zero,
    discreteStateSweep_zero, rh_add, show rh section7InitialPoint = 0 by
      simp [section7InitialPoint_def], zero_add, rh_smul, rh_add, rh_smul]
  change d1 * (rh (controlledDrift section7Rates (1 / 2) 0 (section7InitialPoint + c1 • f0)) +
    (1 / 2 : ℝ) * rh f0) < 3 / 100
  rw [rh_controlledDrift_section7_add_smul c1]
  have h1 : section7Rates.γ ^ (1 / 2 : ℝ) * (1 / 10 + c1 * ih f0) ≤ (1 / 4 : ℝ) * (1 / 10) := by
    have hci : c1 * ih f0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hih_neg
    exact (mul_le_mul_of_nonneg_left (by linarith : 1 / 10 + c1 * ih f0 ≤ 1 / 10)
      (by linarith)).trans (by linarith)
  have h2 : section7Rates.τ ^ (1 / 2 : ℝ) * (c1 * qh f0) ≤
      (3 / 4 : ℝ) * ((4 / 9 : ℝ) * (3 / 20)) :=
    mul_le_mul hτ_hi.le (mul_le_mul hc1_hi.le hqh_hi.le (by linarith) (by norm_num))
      (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have h3 : 0 ≤ section7Rates.μh ^ (1 / 2 : ℝ) * (c1 * rh f0) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (mul_nonneg (by linarith) hrh_pos.le)
  have hsum : section7Rates.γ ^ (1 / 2 : ℝ) * (1 / 10 + c1 * ih f0) +
      section7Rates.τ ^ (1 / 2 : ℝ) * (c1 * qh f0) -
      section7Rates.μh ^ (1 / 2 : ℝ) * (c1 * rh f0) + (1 / 2 : ℝ) * rh f0 ≤ 7 / 80 := by
    linarith
  calc d1 * _ ≤ d1 * (7 / 80) := mul_le_mul_of_nonneg_left hsum hd1_pos.le
    _ < (8 / 27 : ℝ) * (7 / 80) := mul_lt_mul_of_pos_right hd1_hi (by norm_num)
    _ < 3 / 100 := by norm_num

private lemma rh_abDiscreteStateSweep_section7_gt :
    (3 / 100 : ℝ) <
      rh (abDiscreteStateSweep section7Rates (1 / 2) 1 (1 / 10) section7InitialPoint 0 1) := by
  obtain ⟨_, hih_lo, hqh_lo, _, hrh_pos, hrh_hi, hγ_lo, _, hτ_lo, _, hμh_hi⟩ :=
    section7_half_drift_bounds
  obtain ⟨_, _, hc2_lo, hc2_hi, _, _, hd2_pos⟩ := section7_half_step_coeff_bounds
  set c2 := (1 - (1 / 2 : ℝ)) / 1 + (1 / 2 : ℝ) * (1 / 10 : ℝ) ^ (1 / 2 : ℝ) /
    (1 * Real.Gamma ((1 / 2 : ℝ) + 1))
  set d2 := (1 / 2 : ℝ) * (1 / 10 : ℝ) ^ (1 / 2 : ℝ) / (1 * Real.Gamma ((1 / 2 : ℝ) + 2))
  set f0 := controlledDrift section7Rates (1 / 2) 0 section7InitialPoint
  have hxp : abDiscreteStatePredictor section7Rates (1 / 2) 1 (1 / 10) section7InitialPoint 0
      (abDiscreteStateSweep section7Rates (1 / 2) 1 (1 / 10) section7InitialPoint 0) 0 =
      section7InitialPoint + c2 • f0 := by
    rw [abDiscreteStatePredictor_def, zero_add, Finset.sum_range_one, predictorWeight_half_zero,
      one_smul, abDiscreteStateSweep_zero, Pi.zero_apply]
    change section7InitialPoint + ((1 - (1 / 2 : ℝ)) / 1) • f0 +
      ((1 / 2 : ℝ) * (1 / 10 : ℝ) ^ (1 / 2 : ℝ) / (1 * Real.Gamma ((1 / 2 : ℝ) + 1))) • f0 = _
    rw [add_assoc, ← add_smul]
  rw [abDiscreteStateSweep_succ, hxp, zero_add, Finset.sum_range_one, correctorWeight_half_zero,
    abDiscreteStateSweep_zero, rh_add, rh_add, show rh section7InitialPoint = 0 by
      simp [section7InitialPoint_def], zero_add, rh_smul, rh_smul, rh_add, rh_smul]
  change (3 / 100 : ℝ) < (1 - (1 / 2 : ℝ)) / 1 *
      rh (controlledDrift section7Rates (1 / 2) 0 (section7InitialPoint + c2 • f0)) +
    d2 * (rh (controlledDrift section7Rates (1 / 2) 0 (section7InitialPoint + c2 • f0)) +
      (1 / 2 : ℝ) * rh f0)
  rw [rh_controlledDrift_section7_add_smul c2]
  have h1_lo : (1 / 5 : ℝ) * (1 / 10 + (13 / 18 : ℝ) * (-1 / 20)) ≤
      section7Rates.γ ^ (1 / 2 : ℝ) * (1 / 10 + c2 * ih f0) := by
    have hci : (13 / 18 : ℝ) * (-1 / 20) ≤ c2 * ih f0 :=
      (by linarith : (13 / 18 : ℝ) * (-1 / 20) ≤ c2 * (-1 / 20)).trans
        (mul_le_mul_of_nonneg_left hih_lo (by linarith))
    exact mul_le_mul hγ_lo.le (by linarith) (by norm_num) (by linarith)
  have h2_lo : (7 / 10 : ℝ) * ((13 / 20 : ℝ) * (7 / 50)) ≤
      section7Rates.τ ^ (1 / 2 : ℝ) * (c2 * qh f0) :=
    mul_le_mul hτ_lo.le (mul_le_mul hc2_lo.le hqh_lo.le (by norm_num) (by linarith))
      (by norm_num) (by linarith)
  have h3_hi : section7Rates.μh ^ (1 / 2 : ℝ) * (c2 * rh f0) ≤
      (1 / 6 : ℝ) * ((13 / 18 : ℝ) * (1 / 40)) :=
    mul_le_mul hμh_hi.le (mul_le_mul hc2_hi.le hrh_hi.le hrh_pos.le (by norm_num))
      (mul_nonneg (by linarith) hrh_pos.le) (by norm_num)
  have hsum_pos : 0 ≤ d2 * (section7Rates.γ ^ (1 / 2 : ℝ) * (1 / 10 + c2 * ih f0) +
      section7Rates.τ ^ (1 / 2 : ℝ) * (c2 * qh f0) -
      section7Rates.μh ^ (1 / 2 : ℝ) * (c2 * rh f0) + (1 / 2 : ℝ) * rh f0) :=
    mul_nonneg hd2_pos.le (by linarith)
  linarith

/-- Concrete state-sweep discrepancy counterexample on `section7Rates` and `section7InitialPoint`
at $\alpha = 1/2$, $B = 1$, $h = 1/10$, $U \equiv 0$, and step $n = 1$: the recovered human
compartment satisfies `rh (discreteStateSweep ...) < 3/100 < rh (abDiscreteStateSweep ...)`,
so the literal Caputo formula `\eqref{bbie1}` and the repaired AB scheme differ at step $1$. -/
theorem caputo_vs_ab_state_sweep_discrepancy :
    discreteStateSweep section7Rates (1 / 2) (1 / 10) section7InitialPoint 0 1 ≠
      abDiscreteStateSweep section7Rates (1 / 2) 1 (1 / 10) section7InitialPoint 0 1 := by
  intro heq
  have hr := congrArg rh heq
  linarith [rh_discreteStateSweep_section7_lt, rh_abDiscreteStateSweep_section7_gt]

/-! ### Part 3: Prevention Strategies 1.1–3 Inclusion Lattice and Optimal Cost Monotonicity -/

/-- Uncontrolled baseline strategy ($u_1 = u_2 = u_3 = 0$ on $[0, t_f]$). -/
def uncontrolledSet (tf : ℝ) : Set (ℝ → Fin 3 → ℝ) :=
  {u ∈ admissibleControls tf | ∀ t ∈ Set.Icc 0 tf, u t 0 = 0 ∧ u t 1 = 0 ∧ u t 2 = 0}

/-- Strategy 1.1: vaccination-only control ($u_2 = 0$, $u_3 = 0$ on $[0, t_f]$). -/
def strategy1_1Controls (tf : ℝ) : Set (ℝ → Fin 3 → ℝ) :=
  {u ∈ admissibleControls tf | ∀ t ∈ Set.Icc 0 tf, u t 1 = 0 ∧ u t 2 = 0}

/-- Strategy 1.2: treatment-only control ($u_1 = 0$, $u_3 = 0$ on $[0, t_f]$). -/
def strategy1_2Controls (tf : ℝ) : Set (ℝ → Fin 3 → ℝ) :=
  {u ∈ admissibleControls tf | ∀ t ∈ Set.Icc 0 tf, u t 0 = 0 ∧ u t 2 = 0}

/-- Strategy 1.3: quarantine-only control ($u_1 = 0$, $u_2 = 0$ on $[0, t_f]$). -/
def strategy1_3Controls (tf : ℝ) : Set (ℝ → Fin 3 → ℝ) :=
  {u ∈ admissibleControls tf | ∀ t ∈ Set.Icc 0 tf, u t 0 = 0 ∧ u t 1 = 0}

/-- Strategy 2.1: vaccination and treatment controls ($u_3 = 0$ on $[0, t_f]$). -/
def strategy2_1Controls (tf : ℝ) : Set (ℝ → Fin 3 → ℝ) :=
  {u ∈ admissibleControls tf | ∀ t ∈ Set.Icc 0 tf, u t 2 = 0}

/-- Strategy 2.2: vaccination and quarantine controls ($u_2 = 0$ on $[0, t_f]$). -/
def strategy2_2Controls (tf : ℝ) : Set (ℝ → Fin 3 → ℝ) :=
  {u ∈ admissibleControls tf | ∀ t ∈ Set.Icc 0 tf, u t 1 = 0}

/-- Strategy 2.3: treatment and quarantine controls ($u_1 = 0$ on $[0, t_f]$). -/
def strategy2_3Controls (tf : ℝ) : Set (ℝ → Fin 3 → ℝ) :=
  {u ∈ admissibleControls tf | ∀ t ∈ Set.Icc 0 tf, u t 0 = 0}

/-- Strategy 3: simultaneous vaccination, treatment, and quarantine controls. -/
def strategy3Controls (tf : ℝ) : Set (ℝ → Fin 3 → ℝ) :=
  admissibleControls tf

/-- Membership in `uncontrolledSet`. -/
@[simp] theorem mem_uncontrolledSet_iff {tf : ℝ} {u : ℝ → Fin 3 → ℝ} :
    u ∈ uncontrolledSet tf ↔
      u ∈ admissibleControls tf ∧ ∀ t ∈ Set.Icc 0 tf, u t 0 = 0 ∧ u t 1 = 0 ∧ u t 2 = 0 := by rfl

/-- Membership in `strategy1_1Controls`. -/
@[simp] theorem mem_strategy1_1Controls_iff {tf : ℝ} {u : ℝ → Fin 3 → ℝ} :
    u ∈ strategy1_1Controls tf ↔
      u ∈ admissibleControls tf ∧ ∀ t ∈ Set.Icc 0 tf, u t 1 = 0 ∧ u t 2 = 0 := by rfl

/-- Membership in `strategy1_2Controls`. -/
@[simp] theorem mem_strategy1_2Controls_iff {tf : ℝ} {u : ℝ → Fin 3 → ℝ} :
    u ∈ strategy1_2Controls tf ↔
      u ∈ admissibleControls tf ∧ ∀ t ∈ Set.Icc 0 tf, u t 0 = 0 ∧ u t 2 = 0 := by rfl

/-- Membership in `strategy1_3Controls`. -/
@[simp] theorem mem_strategy1_3Controls_iff {tf : ℝ} {u : ℝ → Fin 3 → ℝ} :
    u ∈ strategy1_3Controls tf ↔
      u ∈ admissibleControls tf ∧ ∀ t ∈ Set.Icc 0 tf, u t 0 = 0 ∧ u t 1 = 0 := by rfl

/-- Membership in `strategy2_1Controls`. -/
@[simp] theorem mem_strategy2_1Controls_iff {tf : ℝ} {u : ℝ → Fin 3 → ℝ} :
    u ∈ strategy2_1Controls tf ↔
      u ∈ admissibleControls tf ∧ ∀ t ∈ Set.Icc 0 tf, u t 2 = 0 := by rfl

/-- Membership in `strategy2_2Controls`. -/
@[simp] theorem mem_strategy2_2Controls_iff {tf : ℝ} {u : ℝ → Fin 3 → ℝ} :
    u ∈ strategy2_2Controls tf ↔
      u ∈ admissibleControls tf ∧ ∀ t ∈ Set.Icc 0 tf, u t 1 = 0 := by rfl

/-- Membership in `strategy2_3Controls`. -/
@[simp] theorem mem_strategy2_3Controls_iff {tf : ℝ} {u : ℝ → Fin 3 → ℝ} :
    u ∈ strategy2_3Controls tf ↔
      u ∈ admissibleControls tf ∧ ∀ t ∈ Set.Icc 0 tf, u t 0 = 0 := by rfl

/-- Membership in `strategy3Controls`. -/
@[simp] theorem mem_strategy3Controls_iff {tf : ℝ} {u : ℝ → Fin 3 → ℝ} :
    u ∈ strategy3Controls tf ↔ u ∈ admissibleControls tf := by rfl

/-- Complete inclusion lattice from the uncontrolled baseline through Strategies 1.1–1.3 and
2.1–2.3 up to the full triple-control Strategy 3. -/
theorem strategy_inclusion_lattice (tf : ℝ) :
    (uncontrolledSet tf ⊆ strategy1_1Controls tf ∧
      uncontrolledSet tf ⊆ strategy1_2Controls tf ∧
      uncontrolledSet tf ⊆ strategy1_3Controls tf) ∧
    (strategy1_1Controls tf ⊆ strategy2_1Controls tf ∧
      strategy1_1Controls tf ⊆ strategy2_2Controls tf ∧
      strategy1_2Controls tf ⊆ strategy2_1Controls tf ∧
      strategy1_2Controls tf ⊆ strategy2_3Controls tf ∧
      strategy1_3Controls tf ⊆ strategy2_2Controls tf ∧
      strategy1_3Controls tf ⊆ strategy2_3Controls tf) ∧
    (strategy2_1Controls tf ⊆ strategy3Controls tf ∧
      strategy2_2Controls tf ⊆ strategy3Controls tf ∧
      strategy2_3Controls tf ⊆ strategy3Controls tf) := by
  refine ⟨⟨fun u hu ↦ ⟨hu.1, fun t ht ↦ ⟨(hu.2 t ht).2.1, (hu.2 t ht).2.2⟩⟩,
      fun u hu ↦ ⟨hu.1, fun t ht ↦ ⟨(hu.2 t ht).1, (hu.2 t ht).2.2⟩⟩,
      fun u hu ↦ ⟨hu.1, fun t ht ↦ ⟨(hu.2 t ht).1, (hu.2 t ht).2.1⟩⟩⟩,
    ⟨fun u hu ↦ ⟨hu.1, fun t ht ↦ (hu.2 t ht).2⟩,
      fun u hu ↦ ⟨hu.1, fun t ht ↦ (hu.2 t ht).1⟩,
      fun u hu ↦ ⟨hu.1, fun t ht ↦ (hu.2 t ht).2⟩,
      fun u hu ↦ ⟨hu.1, fun t ht ↦ (hu.2 t ht).1⟩,
      fun u hu ↦ ⟨hu.1, fun t ht ↦ (hu.2 t ht).2⟩,
      fun u hu ↦ ⟨hu.1, fun t ht ↦ (hu.2 t ht).1⟩⟩,
    ⟨fun _ hu ↦ hu.1, fun _ hu ↦ hu.1, fun _ hu ↦ hu.1⟩⟩

/-- Every prevention strategy set contains the identically zero control triple. -/
theorem zero_mem_all_strategies (tf : ℝ) :
    (0 : ℝ → Fin 3 → ℝ) ∈ uncontrolledSet tf ∧
    (0 : ℝ → Fin 3 → ℝ) ∈ strategy1_1Controls tf ∧
    (0 : ℝ → Fin 3 → ℝ) ∈ strategy1_2Controls tf ∧
    (0 : ℝ → Fin 3 → ℝ) ∈ strategy1_3Controls tf ∧
    (0 : ℝ → Fin 3 → ℝ) ∈ strategy2_1Controls tf ∧
    (0 : ℝ → Fin 3 → ℝ) ∈ strategy2_2Controls tf ∧
    (0 : ℝ → Fin 3 → ℝ) ∈ strategy2_3Controls tf ∧
    (0 : ℝ → Fin 3 → ℝ) ∈ strategy3Controls tf := by
  have hz : (0 : ℝ → Fin 3 → ℝ) ∈ uncontrolledSet tf :=
    ⟨zero_mem_admissibleControls tf, fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩
  have hlat := strategy_inclusion_lattice tf
  have h11 := hlat.1.1 hz
  have h12 := hlat.1.2.1 hz
  have h13 := hlat.1.2.2 hz
  have h21 := hlat.2.1.1 h11
  have h22 := hlat.2.1.2.1 h11
  have h23 := hlat.2.1.2.2.2.1 h12
  exact ⟨hz, h11, h12, h13, h21, h22, h23, hlat.2.2.1 h21⟩

/-- Convexity of every prevention strategy control set. -/
theorem convex_all_strategies (tf : ℝ) :
    Convex ℝ (uncontrolledSet tf) ∧
    Convex ℝ (strategy1_1Controls tf) ∧
    Convex ℝ (strategy1_2Controls tf) ∧
    Convex ℝ (strategy1_3Controls tf) ∧
    Convex ℝ (strategy2_1Controls tf) ∧
    Convex ℝ (strategy2_2Controls tf) ∧
    Convex ℝ (strategy2_3Controls tf) ∧
    Convex ℝ (strategy3Controls tf) := by
  refine ⟨fun u hu v hv a b ha hb hab ↦ ⟨convex_admissibleControls tf hu.1 hv.1 ha hb hab,
      fun t ht ↦ ?_⟩,
    fun u hu v hv a b ha hb hab ↦ ⟨convex_admissibleControls tf hu.1 hv.1 ha hb hab,
      fun t ht ↦ ?_⟩,
    fun u hu v hv a b ha hb hab ↦ ⟨convex_admissibleControls tf hu.1 hv.1 ha hb hab,
      fun t ht ↦ ?_⟩,
    fun u hu v hv a b ha hb hab ↦ ⟨convex_admissibleControls tf hu.1 hv.1 ha hb hab,
      fun t ht ↦ ?_⟩,
    fun u hu v hv a b ha hb hab ↦ ⟨convex_admissibleControls tf hu.1 hv.1 ha hb hab,
      fun t ht ↦ ?_⟩,
    fun u hu v hv a b ha hb hab ↦ ⟨convex_admissibleControls tf hu.1 hv.1 ha hb hab,
      fun t ht ↦ ?_⟩,
    fun u hu v hv a b ha hb hab ↦ ⟨convex_admissibleControls tf hu.1 hv.1 ha hb hab,
      fun t ht ↦ ?_⟩,
    convex_admissibleControls tf⟩
  · rcases hu.2 t ht with ⟨hu0, hu1, hu2⟩; rcases hv.2 t ht with ⟨hv0, hv1, hv2⟩
    simp [hu0, hu1, hu2, hv0, hv1, hv2]
  · rcases hu.2 t ht with ⟨hu1, hu2⟩; rcases hv.2 t ht with ⟨hv1, hv2⟩
    simp [hu1, hu2, hv1, hv2]
  · rcases hu.2 t ht with ⟨hu0, hu2⟩; rcases hv.2 t ht with ⟨hv0, hv2⟩
    simp [hu0, hu2, hv0, hv2]
  · rcases hu.2 t ht with ⟨hu0, hu1⟩; rcases hv.2 t ht with ⟨hv0, hv1⟩
    simp [hu0, hu1, hv0, hv1]
  · simp [hu.2 t ht, hv.2 t ht]
  · simp [hu.2 t ht, hv.2 t ht]
  · simp [hu.2 t ht, hv.2 t ht]

/-- Infimal prevention cost functional over nonnegative controlled Atangana–Baleanu Volterra
trajectories with control $u \in S$. -/
noncomputable def optimalCost (p : MonkeypoxRates) (α B tf : ℝ) (w : Fin 3 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (S : Set (ℝ → Fin 3 → ℝ)) : ℝ :=
  sInf {J : ℝ | ∃ u ∈ S, ∃ x : ℝ → EuclideanSpace ℝ (Fin 8),
    IsControlledABVolterraSolution p α B tf u x₀ x ∧
    (∀ t ∈ Set.Icc 0 tf, ∀ i : Fin 8, 0 ≤ x t i) ∧
    J = objectiveFunctional tf w x u}

/-- Antitonicity of `optimalCost` across nested prevention strategies: enlarging the strategy
set $S_1 \subseteq S_2$ cannot increase the infimal prevention cost whenever the feasible
trajectory set over $S_1$ is nonempty and weights are nonnegative. -/
theorem optimalCost_antitone {p : MonkeypoxRates} {α B tf : ℝ} {w : Fin 3 → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 8)} {S₁ S₂ : Set (ℝ → Fin 3 → ℝ)}
    (htf : 0 ≤ tf) (hw : ∀ k : Fin 3, 0 ≤ w k) (hsub : S₁ ⊆ S₂)
    (hne : ∃ u ∈ S₁, ∃ x : ℝ → EuclideanSpace ℝ (Fin 8),
      IsControlledABVolterraSolution p α B tf u x₀ x ∧
      ∀ t ∈ Set.Icc 0 tf, ∀ i : Fin 8, 0 ≤ x t i) :
    optimalCost p α B tf w x₀ S₂ ≤ optimalCost p α B tf w x₀ S₁ := by
  rcases hne with ⟨u₀, hu₀, x₀', hx₀', hx_nn⟩
  refine csInf_le_csInf ?_ ⟨objectiveFunctional tf w x₀' u₀, u₀, hu₀, x₀', hx₀', hx_nn, rfl⟩ ?_
  · refine ⟨0, fun J hJ ↦ ?_⟩
    rcases hJ with ⟨u, _, x, _, hnn, rfl⟩
    exact objectiveFunctional_nonneg htf hw fun t ht ↦
      ⟨by rw [eh_apply]; exact hnn t ht 1, by rw [ih_apply]; exact hnn t ht 2⟩
  · rintro J ⟨u, hu, x, hx, hnn, rfl⟩
    exact ⟨u, hsub hu, x, hx, hnn, rfl⟩

end Papers.arxiv_2602_13208
