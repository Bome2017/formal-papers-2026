module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabrizio Colombo, Irene Sabadini, and
Daniele C. Struppa, "On the approximation of Weierstrass function via superoscillations",
arXiv:2603.05580 (v1), https://arxiv.org/abs/2603.05580.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Prototypical Superoscillating Sequences and the Complex Weierstrass Function

Definitions, basic algebraic and analytic APIs, and introductory identities for Colombo,
Sabadini, and Struppa (arXiv:2603.05580v1), *On the approximation of Weierstrass function
via superoscillations*.

## Main declarations

- `superoscillatingSeq`, `superoscillatingCoeff`, `superoscillatingFreq`,
  `superoscillatingSeq_eq_sum_exp`:
  the prototypical superoscillating sequence $F_n(x; \alpha)$ and its Fourier-exponential
  superposition formula with frequencies $\lambda_{j,n} = 1 - 2j/n \in [-1, 1]$.
- `localWaveNumber`, `hasDerivAt_phase_eq_localWaveNumber`, `one_lt_localWaveNumber_iff`:
  Berry's local wave number $k_{\mathrm{loc}}(x)$ as the phase gradient and the exact
  superoscillation region $|x| < n \arctan(1/\sqrt{\alpha})$ within $|x| < n \pi / 2$.
- `weierstrassFreq`, `weierstrassTerm`, `weierstrassFn`, `truncatedWeierstrass`,
  `superWeierstrassApprox`:
  the complex Weierstrass function $W(x)$, its $N$-th partial sum $W_N(x)$, and its
  superoscillating approximant $\mathcal{W}_{N,n}(x)$.
- `summable_weierstrassTerm`, `norm_truncatedWeierstrass_sub_weierstrassFn_le`,
  `tendstoUniformly_truncatedWeierstrass`, `continuous_weierstrassFn`:
  Weierstrass M-test convergence, explicit geometric tail bound, and continuity of $W$.
- `carnotModConst`, `carnotPhaseConst`, `globalErrorS1`, `globalErrorS2`,
  `supercriticalScaleSeq`:
  error constants $K(\alpha)$, $J(\alpha)$, closed-form geometric error sums $\mathcal{S}_1$,
  $\mathcal{S}_2$, and the supercritical scaling sequence $n_N = \lceil (N+1)(ab^3)^N \rceil$.

## Source correspondence

- Section 1: `superoscillatingSeq`, `superoscillatingCoeff`,
  `superoscillatingFreq`, `superoscillatingSeq_eq_sum_exp`.
- Section 1 (local wave number, Eq. (4)): `localWaveNumber`,
  `hasDerivAt_phase_eq_localWaveNumber`, `one_lt_localWaveNumber_iff`.
- Section 1 and Section 2:
  `weierstrassFreq`, `weierstrassTerm`, `weierstrassFn`, `truncatedWeierstrass`,
  `superWeierstrassApprox`.
- Section 2: `carnotModConst`, `carnotPhaseConst`,
  `globalErrorS1`, `globalErrorS2`.
- Section 4.1: `supercriticalScaleSeq`.

## Formalization notes

None in the declarations of this module; see `Papers/arxiv_2603_05580/README.md`
(`## Formalization Notes`) for the domain clarification $\gamma \ge 1$ on Lemma 2.1 formalized in
`CarnotEstimate.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2603_05580

open Complex Filter Finset
open scoped Topology

/-! ### 1. Prototypical superoscillating sequence and local wave number -/

/-- Prototypical superoscillating sequence
$F_n(x; \alpha) = (\cos(x/n) + i \alpha \sin(x/n))^n$. -/
noncomputable def superoscillatingSeq (n : ℕ) (x α : ℝ) : ℂ :=
  ((Real.cos (x / n) : ℂ) + I * (α : ℂ) * (Real.sin (x / n) : ℂ)) ^ n

lemma superoscillatingSeq_def (n : ℕ) (x α : ℝ) :
    superoscillatingSeq n x α =
      ((Real.cos (x / n) : ℂ) + I * (α : ℂ) * (Real.sin (x / n) : ℂ)) ^ n :=
  rfl

@[simp]
lemma superoscillatingSeq_zero_x (n : ℕ) (α : ℝ) :
    superoscillatingSeq n 0 α = 1 := by
  simp [superoscillatingSeq]

@[simp]
lemma superoscillatingSeq_zero_n (x α : ℝ) :
    superoscillatingSeq 0 x α = 1 := by
  simp [superoscillatingSeq]

/-- Continuity of $x \mapsto F_n(x; \alpha)$ on $\mathbb{R}$. -/
theorem continuous_superoscillatingSeq (n : ℕ) (α : ℝ) :
    Continuous (fun x : ℝ ↦ superoscillatingSeq n x α) := by
  unfold superoscillatingSeq
  fun_prop

/-- Binomial Fourier coefficient
$C_j(n; \alpha) = \binom{n}{j} \left(\frac{\alpha+1}{2}\right)^{n-j}
\left(\frac{1-\alpha}{2}\right)^j$. -/
noncomputable def superoscillatingCoeff (n j : ℕ) (α : ℝ) : ℂ :=
  (Nat.choose n j : ℂ) * (((α : ℂ) + 1) / 2) ^ (n - j) * ((1 - (α : ℂ)) / 2) ^ j

lemma superoscillatingCoeff_def (n j : ℕ) (α : ℝ) :
    superoscillatingCoeff n j α =
      (Nat.choose n j : ℂ) * (((α : ℂ) + 1) / 2) ^ (n - j) * ((1 - (α : ℂ)) / 2) ^ j :=
  rfl

/-- Fourier frequency $\lambda_{j,n} = 1 - \frac{2j}{n} \in [-1, 1]$ for $0 \le j \le n$. -/
noncomputable def superoscillatingFreq (n j : ℕ) : ℝ :=
  1 - 2 * (j : ℝ) / (n : ℝ)

lemma superoscillatingFreq_def (n j : ℕ) :
    superoscillatingFreq n j = 1 - 2 * (j : ℝ) / (n : ℝ) :=
  rfl

/-- Bounds $-1 \le \lambda_{j,n} \le 1$ for $0 \le j \le n$ with $n > 0$. -/
theorem abs_superoscillatingFreq_le_one {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    |superoscillatingFreq n j| ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hj_le : (j : ℝ) ≤ n := Nat.cast_le.mpr hj
  rw [superoscillatingFreq_def, abs_le]
  constructor
  · have hdiv : 2 * (j : ℝ) / (n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hn_pos]
      linarith
    linarith
  · rw [sub_le_self_iff]
    positivity

/-- Fourier-exponential superposition identity for the prototypical superoscillating sequence:
for $n > 0$, $F_n(x; \alpha) = \sum_{j=0}^n C_j(n; \alpha) e^{i x \lambda_{j,n}}$. -/
theorem superoscillatingSeq_eq_sum_exp {n : ℕ} (hn : 0 < n) (x α : ℝ) :
    superoscillatingSeq n x α =
      ∑ j ∈ Finset.range (n + 1),
        superoscillatingCoeff n j α *
          exp (I * (x : ℂ) * (superoscillatingFreq n j : ℂ)) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set u : ℝ := x / n
  have h1 : exp ((u : ℂ) * I) = (Real.cos u : ℂ) + (Real.sin u : ℂ) * I :=
    exp_ofReal_mul_I u
  have h2 : exp (-(u : ℂ) * I) = (Real.cos u : ℂ) - (Real.sin u : ℂ) * I := by
    calc
      exp (-(u : ℂ) * I) = exp (((-u : ℝ) : ℂ) * I) := by push_cast; ring_nf
      _ = (Real.cos (-u) : ℂ) + (Real.sin (-u) : ℂ) * I := exp_ofReal_mul_I (-u)
      _ = (Real.cos u : ℂ) - (Real.sin u : ℂ) * I := by
        rw [Real.cos_neg, Real.sin_neg]
        push_cast
        ring
  have hcos : (Real.cos u : ℂ) = (exp ((u : ℂ) * I) + exp (-(u : ℂ) * I)) / 2 := by
    linear_combination -(h1 + h2) / 2
  have hIsin : I * (Real.sin u : ℂ) = (exp ((u : ℂ) * I) - exp (-(u : ℂ) * I)) / 2 := by
    linear_combination -(h1 - h2) / 2
  have hbase :
      (Real.cos u : ℂ) + I * (α : ℂ) * (Real.sin u : ℂ) =
        ((1 - (α : ℂ)) / 2) * exp (-(u : ℂ) * I) +
          ((α : ℂ) + 1) / 2 * exp ((u : ℂ) * I) := by
    calc
      (Real.cos u : ℂ) + I * (α : ℂ) * (Real.sin u : ℂ)
          = (Real.cos u : ℂ) + (α : ℂ) * (I * (Real.sin u : ℂ)) := by ring
      _ = (exp ((u : ℂ) * I) + exp (-(u : ℂ) * I)) / 2 +
            (α : ℂ) * ((exp ((u : ℂ) * I) - exp (-(u : ℂ) * I)) / 2) := by
          rw [hcos, hIsin]
      _ = ((1 - (α : ℂ)) / 2) * exp (-(u : ℂ) * I) +
            ((α : ℂ) + 1) / 2 * exp ((u : ℂ) * I) := by ring
  rw [superoscillatingSeq_def]
  change ((Real.cos u : ℂ) + I * (α : ℂ) * (Real.sin u : ℂ)) ^ n = _
  rw [hbase, add_pow]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp :
      exp (-(u : ℂ) * I) ^ j * exp ((u : ℂ) * I) ^ (n - j) =
        exp (I * (x : ℂ) * (superoscillatingFreq n j : ℂ)) := by
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    congr 1
    rw [superoscillatingFreq_def]
    push_cast [u]
    rw [Nat.cast_sub hj_le]
    field_simp [hn_ne]
    ring
  rw [mul_pow, mul_pow, superoscillatingCoeff_def, ← hexp]
  ring

/-- Berry's local wave number
$k_{\mathrm{loc}}(x) = \frac{\alpha}{\cos^2(x/n) + \alpha^2 \sin^2(x/n)}$
for the prototypical superoscillating sequence $F_n(x; \alpha)$. -/
noncomputable def localWaveNumber (n : ℕ) (α x : ℝ) : ℝ :=
  α / (Real.cos (x / n) ^ 2 + α ^ 2 * Real.sin (x / n) ^ 2)

lemma localWaveNumber_def (n : ℕ) (α x : ℝ) :
    localWaveNumber n α x = α / (Real.cos (x / n) ^ 2 + α ^ 2 * Real.sin (x / n) ^ 2) :=
  rfl

/-- Derivative of the phase function $t \mapsto n \arctan(\alpha \tan(t/n))$ equals the
local wave number $k_{\mathrm{loc}}(x)$ whenever $n > 0$ and $|x/n| < \pi/2$. -/
theorem hasDerivAt_phase_eq_localWaveNumber {n : ℕ} (hn : 0 < n) (α x : ℝ)
    (hx : |x / n| < Real.pi / 2) :
    HasDerivAt (fun t : ℝ ↦ (n : ℝ) * Real.arctan (α * Real.tan (t / n)))
      (localWaveNumber n α x) x := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hx_Ioo : x / n ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.mp hx
  have hcos_pos : 0 < Real.cos (x / n) := Real.cos_pos_of_mem_Ioo hx_Ioo
  have hcos_ne : Real.cos (x / n) ≠ 0 := hcos_pos.ne'
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / (n : ℝ)) (1 / (n : ℝ)) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const ((n : ℝ)⁻¹)
  have htan : HasDerivAt (fun t : ℝ ↦ Real.tan (t / (n : ℝ)))
      ((1 / Real.cos (x / n) ^ 2) * (1 / (n : ℝ))) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_tan hcos_ne).comp x hdiv
  have harctan :
      HasDerivAt (fun t : ℝ ↦ Real.arctan (α * Real.tan (t / (n : ℝ))))
        ((1 / (1 + (α * Real.tan (x / n)) ^ 2)) *
          (α * ((1 / Real.cos (x / n) ^ 2) * (1 / (n : ℝ))))) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_arctan _).comp x (htan.const_mul α)
  have hmul :
      HasDerivAt (fun t : ℝ ↦ (n : ℝ) * Real.arctan (α * Real.tan (t / (n : ℝ))))
        ((n : ℝ) * ((1 / (1 + (α * Real.tan (x / n)) ^ 2)) *
          (α * ((1 / Real.cos (x / n) ^ 2) * (1 / (n : ℝ)))))) x :=
    harctan.const_mul (n : ℝ)
  have hval :
      (n : ℝ) * ((1 / (1 + (α * Real.tan (x / n)) ^ 2)) *
          (α * ((1 / Real.cos (x / n) ^ 2) * (1 / (n : ℝ))))) =
        localWaveNumber n α x := by
    rw [localWaveNumber_def, Real.tan_eq_sin_div_cos]
    field_simp [hn_ne, hcos_ne]
  exact hval ▸ hmul

/-- Within the fundamental branch $|x| < n \pi / 2$, for $\alpha > 1$ the superoscillation
condition $k_{\mathrm{loc}}(x) > 1$ holds if and only if $|x| < n \arctan(1/\sqrt{\alpha})$. -/
theorem one_lt_localWaveNumber_iff {n : ℕ} (hn : 0 < n) {α x : ℝ} (hα : 1 < α)
    (hx : |x| < (n : ℝ) * Real.pi / 2) :
    1 < localWaveNumber n α x ↔ |x| < (n : ℝ) * Real.arctan (1 / Real.sqrt α) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα1_pos : 0 < α + 1 := by linarith
  have hxn_lt : |x / n| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
    linarith
  have hcos_pos : 0 < Real.cos (x / n) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hxn_lt)
  have hdenom_pos : 0 < Real.cos (x / n) ^ 2 + α ^ 2 * Real.sin (x / n) ^ 2 := by
    positivity
  have hsc : Real.cos (x / n) ^ 2 + Real.sin (x / n) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have h1 :
      1 < localWaveNumber n α x ↔ Real.sin (x / n) ^ 2 < 1 / (α + 1) := by
    rw [localWaveNumber_def, one_lt_div hdenom_pos]
    have hEq :
        Real.cos (x / n) ^ 2 + α ^ 2 * Real.sin (x / n) ^ 2 =
          1 + (α ^ 2 - 1) * Real.sin (x / n) ^ 2 := by linarith
    rw [hEq, lt_div_iff₀ hα1_pos]
    constructor
    · intro hlt
      have hsub : (α - 1) * (Real.sin (x / n) ^ 2 * (α + 1)) < (α - 1) * 1 := by nlinarith
      exact lt_of_mul_lt_mul_left hsub (sub_nonneg.mpr hα.le)
    · intro hlt
      have hmul : (α - 1) * (Real.sin (x / n) ^ 2 * (α + 1)) < (α - 1) * 1 :=
        mul_lt_mul_of_pos_left hlt (sub_pos.mpr hα)
      nlinarith
  have h2 :
      Real.sin (x / n) ^ 2 < 1 / (α + 1) ↔ Real.tan (x / n) ^ 2 < 1 / α := by
    have htan_sq :
        Real.tan (x / n) ^ 2 = Real.sin (x / n) ^ 2 / (1 - Real.sin (x / n) ^ 2) := by
      rw [Real.tan_eq_sin_div_cos, div_pow]
      congr 1
      linarith
    have hone_sub_pos : 0 < 1 - Real.sin (x / n) ^ 2 := by
      have : 1 - Real.sin (x / n) ^ 2 = Real.cos (x / n) ^ 2 := by linarith
      rw [this]
      positivity
    rw [htan_sq, lt_div_iff₀ hα1_pos, div_lt_div_iff₀ hone_sub_pos hα_pos]
    constructor
    · intro hlt; nlinarith
    · intro hlt; nlinarith
  have h3 :
      Real.tan (x / n) ^ 2 < 1 / α ↔ |Real.tan (x / n)| < 1 / Real.sqrt α := by
    have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
    have hinv_sq : (1 / Real.sqrt α) ^ 2 = 1 / α := by
      rw [div_pow, one_pow, Real.sq_sqrt hα_pos.le]
    rw [← hinv_sq, sq_lt_sq, abs_of_pos (div_pos one_pos hsqrt_pos)]
  have h4 :
      |Real.tan (x / n)| < 1 / Real.sqrt α ↔
        |x| < (n : ℝ) * Real.arctan (1 / Real.sqrt α) := by
    have htan_abs : |Real.tan (x / n)| = Real.tan (|x / n|) := by
      rcases le_total 0 (x / n) with hnonneg | hnonpos
      · rw [abs_of_nonneg hnonneg, abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two
          hnonneg (abs_lt.mp hxn_lt).2.le)]
      · have hpos : 0 ≤ -(x / n) := neg_nonneg.mpr hnonpos
        have hle : -(x / n) ≤ Real.pi / 2 := by linarith [(abs_lt.mp hxn_lt).1]
        have htan_neg_nonneg : 0 ≤ Real.tan (-(x / n)) :=
          Real.tan_nonneg_of_nonneg_of_le_pi_div_two hpos hle
        rw [abs_of_nonpos hnonpos, ← abs_neg, ← Real.tan_neg, abs_of_nonneg htan_neg_nonneg]
    rw [htan_abs]
    have hmem : |x / n| ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [abs_nonneg (x / n), Real.pi_pos], hxn_lt⟩
    calc
      Real.tan (|x / n|) < 1 / Real.sqrt α
          ↔ Real.arctan (Real.tan (|x / n|)) < Real.arctan (1 / Real.sqrt α) :=
        Real.arctan_strictMono.lt_iff_lt.symm
      _ ↔ |x / n| < Real.arctan (1 / Real.sqrt α) := by
        rw [Real.arctan_tan hmem.1 hmem.2]
      _ ↔ |x| < (n : ℝ) * Real.arctan (1 / Real.sqrt α) := by
        rw [abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos, mul_comm]
  exact h1.trans (h2.trans (h3.trans h4))

/-! ### 2. Complex Weierstrass function, truncation, and superoscillating approximant -/

/-- Frequency $\alpha_m = b^m \pi$ of the $m$-th Weierstrass harmonic. -/
noncomputable def weierstrassFreq (b : ℝ) (m : ℕ) : ℝ :=
  b ^ m * Real.pi

lemma weierstrassFreq_def (b : ℝ) (m : ℕ) :
    weierstrassFreq b m = b ^ m * Real.pi :=
  rfl

/-- $m$-th complex exponential term $a^m e^{i b^m \pi x}$ of the Weierstrass series. -/
noncomputable def weierstrassTerm (a b x : ℝ) (m : ℕ) : ℂ :=
  (a : ℂ) ^ m * exp (I * (weierstrassFreq b m : ℂ) * (x : ℂ))

lemma weierstrassTerm_def (a b x : ℝ) (m : ℕ) :
    weierstrassTerm a b x m = (a : ℂ) ^ m * exp (I * (weierstrassFreq b m : ℂ) * (x : ℂ)) :=
  rfl

/-- Complex-valued Weierstrass function $W(x) = \sum_{m=0}^{\infty} a^m e^{i b^m \pi x}$. -/
noncomputable def weierstrassFn (a b x : ℝ) : ℂ :=
  ∑' m : ℕ, weierstrassTerm a b x m

lemma weierstrassFn_def (a b x : ℝ) :
    weierstrassFn a b x = ∑' m : ℕ, weierstrassTerm a b x m :=
  rfl

/-- $N$-th truncated Weierstrass function $W_N(x) = \sum_{m=0}^N a^m e^{i b^m \pi x}$. -/
noncomputable def truncatedWeierstrass (a b : ℝ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (N + 1), weierstrassTerm a b x m

lemma truncatedWeierstrass_def (a b : ℝ) (N : ℕ) (x : ℝ) :
    truncatedWeierstrass a b N x = ∑ m ∈ Finset.range (N + 1), weierstrassTerm a b x m :=
  rfl

/-- Continuity of $x \mapsto W_N(x)$ on $\mathbb{R}$. -/
theorem continuous_truncatedWeierstrass (a b : ℝ) (N : ℕ) :
    Continuous (truncatedWeierstrass a b N) := by
  unfold truncatedWeierstrass weierstrassTerm
  fun_prop

/-- Superoscillating approximant
$\mathcal{W}_{N,n}(x) = \sum_{m=0}^N a^m F_n(x; b^m \pi)$. -/
noncomputable def superWeierstrassApprox (a b : ℝ) (N n : ℕ) (x : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (N + 1), (a : ℂ) ^ m * superoscillatingSeq n x (weierstrassFreq b m)

lemma superWeierstrassApprox_def (a b : ℝ) (N n : ℕ) (x : ℝ) :
    superWeierstrassApprox a b N n x =
      ∑ m ∈ Finset.range (N + 1), (a : ℂ) ^ m * superoscillatingSeq n x (weierstrassFreq b m) :=
  rfl

/-- Continuity of $x \mapsto \mathcal{W}_{N,n}(x)$ on $\mathbb{R}$. -/
theorem continuous_superWeierstrassApprox (a b : ℝ) (N n : ℕ) :
    Continuous (superWeierstrassApprox a b N n) := by
  unfold superWeierstrassApprox superoscillatingSeq
  fun_prop

@[simp]
lemma superWeierstrassApprox_zero_x (a b : ℝ) (N n : ℕ) :
    superWeierstrassApprox a b N n 0 = ∑ m ∈ Finset.range (N + 1), (a : ℂ) ^ m := by
  simp [superWeierstrassApprox_def]

/-- Norm of the $m$-th Weierstrass term for $a \ge 0$. -/
lemma norm_weierstrassTerm {a : ℝ} (ha : 0 ≤ a) (b x : ℝ) (m : ℕ) :
    ‖weierstrassTerm a b x m‖ = a ^ m := by
  rw [weierstrassTerm_def, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ha]
  have hunit : ‖exp (I * (weierstrassFreq b m : ℂ) * (x : ℂ))‖ = 1 := by
    have hmul : I * (weierstrassFreq b m : ℂ) * (x : ℂ) =
        ((weierstrassFreq b m * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [hmul, norm_exp_ofReal_mul_I]
  rw [hunit, mul_one]

/-- Summability of the Weierstrass series for $0 \le a < 1$. -/
theorem summable_weierstrassTerm {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (b x : ℝ) :
    Summable (weierstrassTerm a b x) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one ha0 ha1) ?_
  intro m
  rw [norm_weierstrassTerm ha0]

/-- `HasSum` witness for the Weierstrass series when $0 \le a < 1$. -/
theorem hasSum_weierstrassTerm {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (b x : ℝ) :
    HasSum (weierstrassTerm a b x) (weierstrassFn a b x) :=
  (summable_weierstrassTerm ha0 ha1 b x).hasSum

/-- Explicit truncation tail bound
$\lvert W_N(x) - W(x)\rvert \le \frac{a^{N+1}}{1-a}$ for $0 \le a < 1$ and $x \in \mathbb{R}$. -/
theorem norm_truncatedWeierstrass_sub_weierstrassFn_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (b : ℝ) (N : ℕ) (x : ℝ) :
    ‖truncatedWeierstrass a b N x - weierstrassFn a b x‖ ≤ a ^ (N + 1) / (1 - a) := by
  have hs := summable_weierstrassTerm ha0 ha1 b x
  have hsum_eq :
      truncatedWeierstrass a b N x - weierstrassFn a b x =
        - ∑' k : ℕ, weierstrassTerm a b x (k + (N + 1)) := by
    rw [truncatedWeierstrass_def, weierstrassFn_def, ← hs.sum_add_tsum_nat_add (N + 1)]
    ring
  rw [hsum_eq, norm_neg]
  have hnorm_eq :
      (fun k : ℕ ↦ ‖weierstrassTerm a b x (k + (N + 1))‖) =
        fun k : ℕ ↦ a ^ (N + 1) * a ^ k := by
    ext k
    rw [norm_weierstrassTerm ha0, pow_add, mul_comm (a ^ k)]
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖weierstrassTerm a b x (k + (N + 1))‖) := by
    rw [hnorm_eq]
    exact (summable_geometric_of_lt_one ha0 ha1).mul_left _
  calc
    ‖∑' k : ℕ, weierstrassTerm a b x (k + (N + 1))‖
        ≤ ∑' k : ℕ, ‖weierstrassTerm a b x (k + (N + 1))‖ :=
      norm_tsum_le_tsum_norm hnorm_sum
    _ = ∑' k : ℕ, a ^ (N + 1) * a ^ k := by rw [hnorm_eq]
    _ = a ^ (N + 1) * ∑' k : ℕ, a ^ k := tsum_mul_left
    _ = a ^ (N + 1) / (1 - a) := by
      rw [tsum_geometric_of_lt_one ha0 ha1, div_eq_mul_inv]

/-- Pointwise convergence $W_N(x) \to W(x)$ as $N \to \infty$ for $0 \le a < 1$. -/
theorem tendsto_truncatedWeierstrass {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (b x : ℝ) :
    Tendsto (fun N ↦ truncatedWeierstrass a b N x) atTop (𝓝 (weierstrassFn a b x)) := by
  have hbound :
      Tendsto (fun N ↦ a ^ (N + 1) / (1 - a)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ ↦ a ^ (N + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).comp (tendsto_add_atTop_nat 1)
    simpa using hpow.div_const (1 - a)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun N ↦ norm_truncatedWeierstrass_sub_weierstrassFn_le ha0 ha1 b N x) hbound

/-- Uniform convergence $W_N \to W$ on all of $\mathbb{R}$ for $0 \le a < 1$. -/
theorem tendstoUniformly_truncatedWeierstrass {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (b : ℝ) :
    TendstoUniformly (fun N x ↦ truncatedWeierstrass a b N x) (weierstrassFn a b) atTop := by
  have hu : TendstoUniformly (fun N x ↦ ∑ m ∈ Finset.range N, weierstrassTerm a b x m)
      (weierstrassFn a b) atTop := by
    have hfun : weierstrassFn a b = fun x ↦ ∑' m, weierstrassTerm a b x m :=
      funext (weierstrassFn_def a b)
    rw [hfun]
    exact tendstoUniformly_tsum_nat (summable_geometric_of_lt_one ha0 ha1)
      (fun m x ↦ (norm_weierstrassTerm ha0 b x m).le)
  intro u hu_mem
  exact (tendsto_add_atTop_nat 1).eventually (hu u hu_mem)

/-- Continuity of the complex Weierstrass function $W$ on $\mathbb{R}$ for $0 \le a < 1$. -/
theorem continuous_weierstrassFn {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (b : ℝ) :
    Continuous (weierstrassFn a b) := by
  unfold weierstrassFn
  exact continuous_tsum (fun m ↦ by unfold weierstrassTerm; fun_prop)
    (summable_geometric_of_lt_one ha0 ha1) (fun m x ↦ (norm_weierstrassTerm ha0 b x m).le)

/-! ### 3. Carnot error constants and closed-form geometric error sums -/

/-- Modulus error constant $K(\alpha) = \frac{|\alpha^2 - 1| M^2}{2}$. -/
noncomputable def carnotModConst (M α : ℝ) : ℝ :=
  |α ^ 2 - 1| * M ^ 2 / 2

lemma carnotModConst_def (M α : ℝ) :
    carnotModConst M α = |α ^ 2 - 1| * M ^ 2 / 2 :=
  rfl

lemma carnotModConst_nonneg (M α : ℝ) : 0 ≤ carnotModConst M α := by
  rw [carnotModConst_def]
  positivity

/-- Phase error constant $J(\alpha) = 2 |\alpha (1 - \alpha^2)| M^3$. -/
noncomputable def carnotPhaseConst (M α : ℝ) : ℝ :=
  2 * |α * (1 - α ^ 2)| * M ^ 3

lemma carnotPhaseConst_def (M α : ℝ) :
    carnotPhaseConst M α = 2 * |α * (1 - α ^ 2)| * M ^ 3 :=
  rfl

lemma carnotPhaseConst_nonneg {M : ℝ} (hM : 0 ≤ M) (α : ℝ) :
    0 ≤ carnotPhaseConst M α := by
  rw [carnotPhaseConst_def]
  positivity

/-- Closed-form value of $K(\alpha_m)$ for $\alpha_m = b^m \pi$ when $b \ge 1$. -/
lemma carnotModConst_weierstrassFreq_eq {b : ℝ} (hb : 1 ≤ b) (M : ℝ) (m : ℕ) :
    carnotModConst M (weierstrassFreq b m) = M ^ 2 / 2 * (Real.pi ^ 2 * (b ^ 2) ^ m - 1) := by
  have hfreq_gt : 1 < weierstrassFreq b m := by
    rw [weierstrassFreq_def]
    calc
      (1 : ℝ) < Real.pi := lt_of_lt_of_le one_lt_two Real.two_le_pi
      _ = 1 * Real.pi := (one_mul _).symm
      _ ≤ b ^ m * Real.pi := by gcongr; exact one_le_pow₀ hb
  have hsq_pos : 0 < weierstrassFreq b m ^ 2 - 1 := by nlinarith
  rw [carnotModConst_def, abs_of_pos hsq_pos, weierstrassFreq_def]
  ring

/-- Monotonicity of $m \mapsto K(\alpha_m)$ for $b \ge 1$. -/
lemma carnotModConst_weierstrassFreq_mono {b : ℝ} (hb : 1 ≤ b) (M : ℝ) {m N : ℕ}
    (hm : m ≤ N) :
    carnotModConst M (weierstrassFreq b m) ≤ carnotModConst M (weierstrassFreq b N) := by
  have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb
  rw [carnotModConst_weierstrassFreq_eq hb, carnotModConst_weierstrassFreq_eq hb]
  gcongr

/-- Closed-form value of $J(\alpha_m)$ for $\alpha_m = b^m \pi$ when $b \ge 1$. -/
lemma carnotPhaseConst_weierstrassFreq_eq {b : ℝ} (hb : 1 ≤ b) (M : ℝ) (m : ℕ) :
    carnotPhaseConst M (weierstrassFreq b m) =
      2 * M ^ 3 * (Real.pi ^ 3 * (b ^ 3) ^ m - Real.pi * b ^ m) := by
  have hfreq_gt : 1 < weierstrassFreq b m := by
    rw [weierstrassFreq_def]
    calc
      (1 : ℝ) < Real.pi := lt_of_lt_of_le one_lt_two Real.two_le_pi
      _ = 1 * Real.pi := (one_mul _).symm
      _ ≤ b ^ m * Real.pi := by gcongr; exact one_le_pow₀ hb
  have hneg : weierstrassFreq b m * (1 - weierstrassFreq b m ^ 2) < 0 := by nlinarith
  rw [carnotPhaseConst_def, abs_of_neg hneg, weierstrassFreq_def]
  ring

/-- Maximal modulus constant $K_{\max} = \frac{(\alpha_N^2 - 1) M^2}{2}$ from Theorem 2.5. -/
noncomputable def carnotMaxConst (b M : ℝ) (N : ℕ) : ℝ :=
  (weierstrassFreq b N ^ 2 - 1) * M ^ 2 / 2

lemma carnotMaxConst_def (b M : ℝ) (N : ℕ) :
    carnotMaxConst b M N = (weierstrassFreq b N ^ 2 - 1) * M ^ 2 / 2 :=
  rfl

/-- Agreement of $K_{\max}$ with $K(\alpha_N)$ whenever $b \ge 1$. -/
lemma carnotMaxConst_eq_carnotModConst {b : ℝ} (hb : 1 ≤ b) (M : ℝ) (N : ℕ) :
    carnotMaxConst b M N = carnotModConst M (weierstrassFreq b N) := by
  have hfreq_gt : 1 < weierstrassFreq b N := by
    rw [weierstrassFreq_def]
    calc
      (1 : ℝ) < Real.pi := lt_of_lt_of_le one_lt_two Real.two_le_pi
      _ = 1 * Real.pi := (one_mul _).symm
      _ ≤ b ^ N * Real.pi := by gcongr; exact one_le_pow₀ hb
  have hsq_pos : 0 < weierstrassFreq b N ^ 2 - 1 := by nlinarith
  rw [carnotMaxConst_def, carnotModConst_def, abs_of_pos hsq_pos]

/-- First global error sum
$\mathcal{S}_1(N) = \frac{M^2}{2}\left[\pi^2 \frac{(ab^2)^{N+1}-1}{ab^2-1} -
\frac{1-a^{N+1}}{1-a}\right]$. -/
noncomputable def globalErrorS1 (a b M : ℝ) (N : ℕ) : ℝ :=
  M ^ 2 / 2 * (Real.pi ^ 2 * ((a * b ^ 2) ^ (N + 1) - 1) / (a * b ^ 2 - 1) -
    (1 - a ^ (N + 1)) / (1 - a))

lemma globalErrorS1_def (a b M : ℝ) (N : ℕ) :
    globalErrorS1 a b M N =
      M ^ 2 / 2 * (Real.pi ^ 2 * ((a * b ^ 2) ^ (N + 1) - 1) / (a * b ^ 2 - 1) -
        (1 - a ^ (N + 1)) / (1 - a)) :=
  rfl

/-- Second global error sum
$\mathcal{S}_2(N) = 2M^3\left[\pi^3 \frac{(ab^3)^{N+1}-1}{ab^3-1} -
\pi \frac{(ab)^{N+1}-1}{ab-1}\right]$. -/
noncomputable def globalErrorS2 (a b M : ℝ) (N : ℕ) : ℝ :=
  2 * M ^ 3 * (Real.pi ^ 3 * ((a * b ^ 3) ^ (N + 1) - 1) / (a * b ^ 3 - 1) -
    Real.pi * ((a * b) ^ (N + 1) - 1) / (a * b - 1))

lemma globalErrorS2_def (a b M : ℝ) (N : ℕ) :
    globalErrorS2 a b M N =
      2 * M ^ 3 * (Real.pi ^ 3 * ((a * b ^ 3) ^ (N + 1) - 1) / (a * b ^ 3 - 1) -
        Real.pi * ((a * b) ^ (N + 1) - 1) / (a * b - 1)) :=
  rfl

/-- General geometric-sum identity for $\mathcal{S}_1(N)$ under $b \ge 1$, $a \ne 1$, and
$a b^2 \ne 1$. -/
theorem globalErrorS1_eq_sum_of_ne_one {a b : ℝ} (ha : a ≠ 1) (hb : 1 ≤ b)
    (hab2 : a * b ^ 2 ≠ 1) (M : ℝ) (N : ℕ) :
    globalErrorS1 a b M N =
      ∑ m ∈ Finset.range (N + 1), a ^ m * carnotModConst M (weierstrassFreq b m) := by
  have hgeom1 : ∑ m ∈ Finset.range (N + 1), (a * b ^ 2) ^ m =
      ((a * b ^ 2) ^ (N + 1) - 1) / (a * b ^ 2 - 1) :=
    geom_sum_eq hab2 (N + 1)
  have hgeom2 : ∑ m ∈ Finset.range (N + 1), a ^ m = (1 - a ^ (N + 1)) / (1 - a) := by
    rw [geom_sum_eq ha (N + 1), ← neg_div_neg_eq]
    ring_nf
  calc
    globalErrorS1 a b M N
        = M ^ 2 / 2 * (Real.pi ^ 2 * ∑ m ∈ Finset.range (N + 1), (a * b ^ 2) ^ m -
            ∑ m ∈ Finset.range (N + 1), a ^ m) := by
          rw [globalErrorS1_def, hgeom1, hgeom2, mul_div_assoc']
    _ = ∑ m ∈ Finset.range (N + 1),
          a ^ m * (M ^ 2 / 2 * (Real.pi ^ 2 * (b ^ 2) ^ m - 1)) := by
          simp_rw [mul_sub, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mul_pow]
          ring
    _ = ∑ m ∈ Finset.range (N + 1), a ^ m * carnotModConst M (weierstrassFreq b m) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [carnotModConst_weierstrassFreq_eq hb]

/-- Equivalence between $\mathcal{S}_1(N)$ and $\sum_{m=0}^N a^m K(\alpha_m)$. -/
theorem globalErrorS1_eq_sum {a b : ℝ} (ha1 : a < 1) (hb : 1 < b) (hab : 1 < a * b)
    (M : ℝ) (N : ℕ) :
    globalErrorS1 a b M N =
      ∑ m ∈ Finset.range (N + 1), a ^ m * carnotModConst M (weierstrassFreq b m) := by
  have hab2 : 1 < a * b ^ 2 := by nlinarith
  exact globalErrorS1_eq_sum_of_ne_one ha1.ne hb.le hab2.ne' M N

/-- General geometric-sum identity for $\mathcal{S}_2(N)$ under $b \ge 1$, $a b \ne 1$, and
$a b^3 \ne 1$. -/
theorem globalErrorS2_eq_sum_of_ne_one {a b : ℝ} (hb : 1 ≤ b) (hab : a * b ≠ 1)
    (hab3 : a * b ^ 3 ≠ 1) (M : ℝ) (N : ℕ) :
    globalErrorS2 a b M N =
      ∑ m ∈ Finset.range (N + 1), a ^ m * carnotPhaseConst M (weierstrassFreq b m) := by
  have hgeom1 : ∑ m ∈ Finset.range (N + 1), (a * b ^ 3) ^ m =
      ((a * b ^ 3) ^ (N + 1) - 1) / (a * b ^ 3 - 1) :=
    geom_sum_eq hab3 (N + 1)
  have hgeom2 : ∑ m ∈ Finset.range (N + 1), (a * b) ^ m =
      ((a * b) ^ (N + 1) - 1) / (a * b - 1) :=
    geom_sum_eq hab (N + 1)
  calc
    globalErrorS2 a b M N
        = 2 * M ^ 3 * (Real.pi ^ 3 * ∑ m ∈ Finset.range (N + 1), (a * b ^ 3) ^ m -
            Real.pi * ∑ m ∈ Finset.range (N + 1), (a * b) ^ m) := by
          rw [globalErrorS2_def, hgeom1, hgeom2, mul_div_assoc', mul_div_assoc']
    _ = ∑ m ∈ Finset.range (N + 1),
          a ^ m * (2 * M ^ 3 * (Real.pi ^ 3 * (b ^ 3) ^ m - Real.pi * b ^ m)) := by
          simp_rw [mul_sub, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mul_pow, mul_pow]
          ring
    _ = ∑ m ∈ Finset.range (N + 1), a ^ m * carnotPhaseConst M (weierstrassFreq b m) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [carnotPhaseConst_weierstrassFreq_eq hb]

/-- Equivalence between $\mathcal{S}_2(N)$ and $\sum_{m=0}^N a^m J(\alpha_m)$. -/
theorem globalErrorS2_eq_sum {a b : ℝ} (hb : 1 < b) (hab : 1 < a * b)
    (M : ℝ) (N : ℕ) :
    globalErrorS2 a b M N =
      ∑ m ∈ Finset.range (N + 1), a ^ m * carnotPhaseConst M (weierstrassFreq b m) := by
  have hab3 : 1 < a * b ^ 3 := by nlinarith [sq_nonneg b]
  exact globalErrorS2_eq_sum_of_ne_one hb.le hab.ne' hab3.ne' M N

/-- Nonnegativity of $\mathcal{S}_1(N)$ for $0 \le a < 1 < b$ and $1 < ab$. -/
lemma globalErrorS1_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 1 < b) (hab : 1 < a * b)
    (M : ℝ) (N : ℕ) : 0 ≤ globalErrorS1 a b M N := by
  rw [globalErrorS1_eq_sum ha1 hb hab]
  exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (pow_nonneg ha0 m) (carnotModConst_nonneg M _)

/-- Nonnegativity of $\mathcal{S}_2(N)$ for $a \ge 0$, $b > 1$, $ab > 1$, and $M \ge 0$. -/
lemma globalErrorS2_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (hb : 1 < b) (hab : 1 < a * b)
    {M : ℝ} (hM : 0 ≤ M) (N : ℕ) : 0 ≤ globalErrorS2 a b M N := by
  rw [globalErrorS2_eq_sum hb hab]
  exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (pow_nonneg ha0 m) (carnotPhaseConst_nonneg hM _)

/-- Asymptotic upper bound $\mathcal{S}_1(N) \le \frac{M^2 \pi^2 ab^2}{2(ab^2 - 1)} (ab^2)^N$. -/
theorem globalErrorS1_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 1 < b) (hab : 1 < a * b)
    (M : ℝ) (N : ℕ) :
    globalErrorS1 a b M N ≤ M ^ 2 * Real.pi ^ 2 * (a * b ^ 2) / (2 * (a * b ^ 2 - 1)) *
      (a * b ^ 2) ^ N := by
  have hab2 : 1 < a * b ^ 2 := by nlinarith
  have h1 : 0 ≤ (1 - a ^ (N + 1)) / (1 - a) := by
    have : a ^ (N + 1) ≤ 1 := pow_le_one₀ ha0 ha1.le
    exact div_nonneg (by linarith) (by linarith)
  have hnum :
      Real.pi ^ 2 * ((a * b ^ 2) ^ (N + 1) - 1) / (a * b ^ 2 - 1) -
        (1 - a ^ (N + 1)) / (1 - a) ≤
      Real.pi ^ 2 * (a * b ^ 2) ^ (N + 1) / (a * b ^ 2 - 1) := by
    have hdiv :
        Real.pi ^ 2 * ((a * b ^ 2) ^ (N + 1) - 1) / (a * b ^ 2 - 1) ≤
          Real.pi ^ 2 * (a * b ^ 2) ^ (N + 1) / (a * b ^ 2 - 1) :=
      div_le_div_of_nonneg_right (by gcongr; linarith) (by linarith)
    linarith
  rw [globalErrorS1_def]
  have hdrop := mul_le_mul_of_nonneg_left hnum (by positivity : 0 ≤ M ^ 2 / 2)
  refine hdrop.trans_eq ?_
  rw [pow_succ']
  field_simp
  ring

/-- Asymptotic upper bound $\mathcal{S}_2(N) \le \frac{2 M^3 \pi^3 ab^3}{ab^3 - 1} (ab^3)^N$. -/
theorem globalErrorS2_le {a b : ℝ} (hb : 1 < b) (hab : 1 < a * b)
    {M : ℝ} (hM : 0 ≤ M) (N : ℕ) :
    globalErrorS2 a b M N ≤ 2 * M ^ 3 * Real.pi ^ 3 * (a * b ^ 3) / (a * b ^ 3 - 1) *
      (a * b ^ 3) ^ N := by
  have hab3 : 1 < a * b ^ 3 := by nlinarith [sq_nonneg b]
  have h1 : 0 ≤ Real.pi * ((a * b) ^ (N + 1) - 1) / (a * b - 1) := by
    have : 1 ≤ (a * b) ^ (N + 1) := one_le_pow₀ hab.le
    exact div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (by linarith)
  have hnum :
      Real.pi ^ 3 * ((a * b ^ 3) ^ (N + 1) - 1) / (a * b ^ 3 - 1) -
        Real.pi * ((a * b) ^ (N + 1) - 1) / (a * b - 1) ≤
      Real.pi ^ 3 * (a * b ^ 3) ^ (N + 1) / (a * b ^ 3 - 1) := by
    have hdiv :
        Real.pi ^ 3 * ((a * b ^ 3) ^ (N + 1) - 1) / (a * b ^ 3 - 1) ≤
          Real.pi ^ 3 * (a * b ^ 3) ^ (N + 1) / (a * b ^ 3 - 1) :=
      div_le_div_of_nonneg_right (by gcongr; linarith) (by linarith)
    linarith
  rw [globalErrorS2_def]
  have hdrop := mul_le_mul_of_nonneg_left hnum (by positivity : 0 ≤ 2 * M ^ 3)
  refine hdrop.trans_eq ?_
  rw [pow_succ']
  field_simp
  ring

/-- Supercritical scaling sequence $n_N = \lceil (N + 1)(ab^3)^N \rceil$ from Section 4.1. -/
noncomputable def supercriticalScaleSeq (a b : ℝ) (N : ℕ) : ℕ :=
  Nat.ceil (((N : ℝ) + 1) * (a * b ^ 3) ^ N)

lemma supercriticalScaleSeq_def (a b : ℝ) (N : ℕ) :
    supercriticalScaleSeq a b N = Nat.ceil (((N : ℝ) + 1) * (a * b ^ 3) ^ N) :=
  rfl

/-- Unconditional non-degenerate joint-hypothesis witness showing that the standing Weierstrass
conditions ($0 < a < 1$, $b$ odd, $ab > 1 + \frac{3}{2}\pi$) and the superoscillation region
($k_{\mathrm{loc}}(x) > 1$ with $\alpha > 1$ and $\lvert x \rvert < n \pi / 2$) are jointly
satisfied on concrete parameters $(a, b) = (1/2, 15)$ and $(n, \alpha, x) = (2, 4, 1/2)$. -/
theorem witness_standing_weierstrass_and_superoscillation :
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ Odd (15 : ℤ) ∧
      1 + 3 / 2 * Real.pi < (1 / 2 : ℝ) * ((15 : ℤ) : ℝ)) ∧
    (0 < (2 : ℕ) ∧ (1 : ℝ) < 4 ∧ |(1 / 2 : ℝ)| < ((2 : ℕ) : ℝ) * Real.pi / 2 ∧
      1 < localWaveNumber 2 4 (1 / 2)) := by
  refine ⟨⟨by norm_num, by norm_num, ⟨7, by norm_num⟩, ?_⟩,
    ⟨by norm_num, by norm_num, ?_, ?_⟩⟩
  · have hpi := Real.pi_lt_four
    norm_num at *
    linarith
  · have hpi := Real.pi_gt_three
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
    linarith
  · rw [localWaveNumber_def]
    have hsin : Real.sin ((1 / 2 : ℝ) / ((2 : ℕ) : ℝ)) ^ 2 ≤ ((1 / 2 : ℝ) / ((2 : ℕ) : ℝ)) ^ 2 :=
      Real.sin_sq_le_sq
    have hden_pos :
        0 < Real.cos ((1 / 2 : ℝ) / ((2 : ℕ) : ℝ)) ^ 2 +
          (4 : ℝ) ^ 2 * Real.sin ((1 / 2 : ℝ) / ((2 : ℕ) : ℝ)) ^ 2 := by
      have hsc := Real.cos_sq_add_sin_sq ((1 / 2 : ℝ) / ((2 : ℕ) : ℝ))
      nlinarith [sq_nonneg (Real.sin ((1 / 2 : ℝ) / ((2 : ℕ) : ℝ)))]
    rw [one_lt_div hden_pos]
    norm_num at hsin ⊢
    have hcos2 : Real.cos (1 / 4 : ℝ) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    linarith

end Papers.arxiv_2603_05580
