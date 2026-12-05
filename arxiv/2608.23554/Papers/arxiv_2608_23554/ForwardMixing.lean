module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Dmitriev, Zhihan Huang, Yuting Wei,
   "Provably adaptive sampling with uniform and remasking discrete diffusion models",
   arXiv:2608.23554 (v1), https://arxiv.org/abs/2608.23554. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23554.Discretization
public import Papers.arxiv_2608_23554.ErrorDecomp

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Forward Mixing KL Bounds and Adaptive Time-Discretization Schedule

This module formalizes the stationary/noise reference distributions, the forward mixing KL
convergence bound $\mathrm{KL}(q_T \| q_{\mathrm{noise}}) \le e^{-T} d \log S$, and the explicit
piecewise exponential-linear adaptive time-discretization schedule from Section 4 (`results.tex`,
lines 7–26) and Appendix C.1 (`appendix/proofs_main.tex`, lines 28–67) of `arXiv:2608.23554v1`:

1. **Noise initialization distributions** (`results.tex`, line 20 footnote;
   `appendix/proofs_main.tex`, lines 28–31):
   `uniformNoiseDist`, `remaskNoiseCoord`, and `remaskNoiseDist`, with nonnegativity, strict
   positivity, and normalization $\sum_x q_{\mathrm{noise}}(x) = 1$.
2. **Forward mixing bound $\mathrm{KL}(q_T \| q_{\mathrm{noise}}) \le e^{-T} d \log S$**
   (`appendix/proofs_main.tex`, Equations `\eqref{eq:kl_qT_noise_1}`–`\eqref{eq:kl_qT_noise_5}`,
   lines 33–66):
   - `kl_eq_totalCorrelation_add_sum_coordKL`
   - `coordKL_uniform_noise_le` and `coordKL_remask_noise_le`
   - `totalCorrelation_forwardMarginal_le_sum_coordMI`
   - `channelMutualInfo_le_jumpAugChannel`
   - `channelMutualInfo_jumpAugChannel_eq`
   - `kl_uniform_forwardMarginal_le` and `kl_remask_forwardMarginal_le`
3. **Explicit adaptive discretization grid** (`results.tex`, lines 9 and 20–25;
   `appendix/proofs_main.tex`, line 28):
   `adaptivePsi`, `adaptiveGrid`, `adaptiveGrid_zero`, `adaptiveGrid_last`,
   `strictMono_adaptiveGrid`, and `adaptiveGrid_step_le` establishing
   $\kappa = \frac{3(T - 1 + \log \delta^{-1})}{N}$.

## Main declarations

- `Papers.arxiv_2608_23554.uniformNoiseDist`, `Papers.arxiv_2608_23554.remaskNoiseCoord`,
  `Papers.arxiv_2608_23554.remaskNoiseDist`.
- `Papers.arxiv_2608_23554.kl_eq_totalCorrelation_add_sum_coordKL`,
  `Papers.arxiv_2608_23554.coordKL_uniform_noise_le`,
  `Papers.arxiv_2608_23554.coordKL_remask_noise_le`,
  `Papers.arxiv_2608_23554.totalCorrelation_forwardMarginal_le_sum_coordMI`,
  `Papers.arxiv_2608_23554.channelMutualInfo_le_jumpAugChannel`,
  `Papers.arxiv_2608_23554.channelMutualInfo_jumpAugChannel_eq`,
  `Papers.arxiv_2608_23554.kl_uniform_forwardMarginal_le`,
  `Papers.arxiv_2608_23554.kl_remask_forwardMarginal_le`.
- `Papers.arxiv_2608_23554.adaptivePsi`, `Papers.arxiv_2608_23554.adaptiveGrid`,
  `Papers.arxiv_2608_23554.adaptiveGrid_zero`, `Papers.arxiv_2608_23554.adaptiveGrid_last`,
  `Papers.arxiv_2608_23554.strictMono_adaptiveGrid`,
  `Papers.arxiv_2608_23554.adaptiveGrid_step_le`.

## Source correspondence

- `results.tex` (lines 9 and 20–25):
  adaptive step-size condition, noise distributions, and step complexity.
- `appendix/proofs_main.tex` (lines 28–67):
  `\label{eq:kl_qT_noise_1}`–`\label{eq:kl_qT_noise_5}` and adaptive $\kappa$ choice.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset InformationTheory Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_23554

/-! ### 1. Noise Distributions (`uniformNoiseDist`, `remaskNoiseCoord`, `remaskNoiseDist`) -/

section NoiseDistributions

/-- Uniform noise initialization distribution $q_{\mathrm{noise}}(x) = S^{-d}$ on $[S]^d$
(`results.tex`, line 20 footnote). -/
def uniformNoiseDist (d S : ℕ) : (Fin d → Fin S) → ℝ :=
  fun _ ↦ ((S : ℝ)⁻¹) ^ d

/-- Definitional unfolding of `uniformNoiseDist`. -/
lemma uniformNoiseDist_def (d S : ℕ) :
    uniformNoiseDist d S = fun _ ↦ ((S : ℝ)⁻¹) ^ d := by
  unfold uniformNoiseDist; rfl

@[simp, grind =]
lemma uniformNoiseDist_apply (d S : ℕ) (x : Fin d → Fin S) :
    uniformNoiseDist d S x = ((S : ℝ)⁻¹) ^ d := by
  rw [uniformNoiseDist_def]

theorem uniformNoiseDist_eq_prod (d S : ℕ) (x : Fin d → Fin S) :
    uniformNoiseDist d S x = ∏ _i : Fin d, (S : ℝ)⁻¹ := by
  simp [uniformNoiseDist_apply]

theorem uniformNoiseDist_nonneg (d S : ℕ) (x : Fin d → Fin S) :
    0 ≤ uniformNoiseDist d S x := by
  rw [uniformNoiseDist_apply]
  positivity

theorem uniformNoiseDist_pos (d S : ℕ) [NeZero S] (x : Fin d → Fin S) :
    0 < uniformNoiseDist d S x := by
  rw [uniformNoiseDist_apply]
  have hS : 0 < (S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne S))
  positivity

theorem sum_uniformNoiseDist (d S : ℕ) [NeZero S] :
    ∑ x : Fin d → Fin S, uniformNoiseDist d S x = 1 := by
  have hS : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne S)
  simp only [uniformNoiseDist_apply, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  rw [← mul_pow, mul_inv_cancel₀ hS, one_pow]

private lemma remaskNu_nonneg_of_pos (S : ℕ) {pM T : ℝ}
    (hp0 : 0 ≤ pM) (hp1 : pM ≤ 1) (hT : 0 < T) (b : RemaskState S) :
    0 ≤ remaskNu S pM T b := by
  set ρ := Real.sqrt (1 - pM)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_sq : ρ ^ 2 = 1 - pM := Real.sq_sqrt (sub_nonneg.mpr hp1)
  have h1T_pos : 0 < 1 - Real.exp (-T) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  cases b with
  | token c =>
    rw [remaskNu_token]
    have hc : 0 ≤ Real.cosh (T * ρ) - 1 := sub_nonneg.mpr (Real.one_le_cosh _)
    positivity
  | remask =>
    rw [remaskNu_remask]
    have hsh : 0 ≤ Real.sinh (T * ρ) := Real.sinh_nonneg_iff.mpr (mul_nonneg hT.le hρ_nn)
    positivity
  | mask =>
    rw [remaskNu_mask]
    refine mul_nonneg (inv_nonneg.mpr h1T_pos.le) ?_
    let f : ℝ → ℝ := fun s ↦ Real.exp (-s) * (Real.cosh (s * ρ) + ρ * Real.sinh (s * ρ))
    have hcont : ContinuousOn f (Set.Icc 0 T) := by dsimp [f]; fun_prop
    have hderiv : ∀ s ∈ interior (Set.Icc 0 T),
        HasDerivAt f (-pM * Real.exp (-s) * Real.cosh (s * ρ)) s := by
      intro s _
      have he : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_neg s).exp
      have hlin : HasDerivAt (fun r : ℝ ↦ r * ρ) ρ s := by
        simpa using (hasDerivAt_id s).mul_const ρ
      have hc : HasDerivAt (fun r : ℝ ↦ Real.cosh (r * ρ)) (Real.sinh (s * ρ) * ρ) s :=
        hlin.cosh
      have hs : HasDerivAt (fun r : ℝ ↦ ρ * Real.sinh (r * ρ))
          (ρ * (Real.cosh (s * ρ) * ρ)) s :=
        (hlin.sinh).const_mul ρ
      refine (he.mul (hc.add hs)).congr_deriv ?_
      dsimp only [Pi.add_apply]
      have hpM : pM = 1 - ρ ^ 2 := by linarith
      rw [hpM]
      ring
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont
      (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hderiv s hs).deriv]
        have hpos : 0 ≤ pM * Real.exp (-s) * Real.cosh (s * ρ) :=
          mul_nonneg (mul_nonneg hp0 (Real.exp_pos _).le) (Real.cosh_pos _).le
        linarith)
    have hle : f T ≤ f 0 := hanti (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT.le
    dsimp [f] at hle
    simp only [neg_zero, Real.exp_zero, zero_mul, Real.cosh_zero, Real.sinh_zero, mul_zero,
      add_zero, one_mul] at hle
    linarith

private lemma remaskNu_pos_of_lt_one_noise (S : ℕ) [NeZero S] {pM T : ℝ}
    (hp0 : 0 < pM) (hp1 : pM < 1) (hT : 0 < T) (b : RemaskState S) :
    0 < remaskNu S pM T b := by
  set ρ := Real.sqrt (1 - pM)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hρ_lt : ρ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have h1T_pos : 0 < 1 - Real.exp (-T) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hTρ_pos : 0 < T * ρ := mul_pos hT hρ_pos
  have hS_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne S))
  cases b with
  | token c =>
    rw [remaskNu_token]
    have hc : 0 < Real.cosh (T * ρ) - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hTρ_pos.ne')
    positivity
  | remask =>
    rw [remaskNu_remask]
    have hsh : 0 < Real.sinh (T * ρ) := Real.sinh_pos_iff.mpr hTρ_pos
    positivity
  | mask =>
    rw [remaskNu_mask]
    refine mul_pos (inv_pos.mpr h1T_pos) ?_
    have hsh_pos : 0 < Real.sinh (T * ρ) := Real.sinh_pos_iff.mpr hTρ_pos
    have hlt1 : Real.cosh (T * ρ) + ρ * Real.sinh (T * ρ) < Real.exp (T * ρ) := by
      rw [← Real.cosh_add_sinh (T * ρ)]
      nlinarith
    have hlt2 : Real.exp (T * ρ) < Real.exp T := Real.exp_lt_exp.mpr (by nlinarith)
    have hprod : Real.exp (-T) * Real.exp T = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-T)]

/-- Single-coordinate noise distribution $\mu(b) = \mathbf{1}\{b \in [S]\} \frac{e^{-T}}{S} +
\nu(T, b)(1 - e^{-T})$ of the remasking process (`results.tex`, line 20 footnote;
`appendix/proofs_main.tex`, lines 29–31). -/
def remaskNoiseCoord (S : ℕ) (pM T : ℝ) : RemaskState S → ℝ :=
  estTimeCondProb (remaskTokenLift (fun _ ↦ (S : ℝ)⁻¹)) (remaskNu S pM T) T

/-- Definitional unfolding of `remaskNoiseCoord`. -/
lemma remaskNoiseCoord_def (S : ℕ) (pM T : ℝ) :
    remaskNoiseCoord S pM T =
      estTimeCondProb (remaskTokenLift (fun _ ↦ (S : ℝ)⁻¹)) (remaskNu S pM T) T := by
  unfold remaskNoiseCoord; rfl

@[simp, grind =]
lemma remaskNoiseCoord_apply (S : ℕ) (pM T : ℝ) (b : RemaskState S) :
    remaskNoiseCoord S pM T b =
      remaskTokenLift (fun _ ↦ (S : ℝ)⁻¹) b * Real.exp (-T) +
        remaskNu S pM T b * (1 - Real.exp (-T)) := by
  rw [remaskNoiseCoord_def, estTimeCondProb_apply]

theorem remaskNoiseCoord_nonneg (S : ℕ) {pM T : ℝ}
    (hp0 : 0 ≤ pM) (hp1 : pM ≤ 1) (hT : 0 < T) (b : RemaskState S) :
    0 ≤ remaskNoiseCoord S pM T b :=
  estTimeCondProb_nonneg hT.le
    (remaskTokenLift_nonneg fun _ ↦ by positivity)
    (remaskNu_nonneg_of_pos S hp0 hp1 hT) b

theorem remaskNoiseCoord_pos (S : ℕ) [NeZero S] {pM T : ℝ}
    (hp0 : 0 < pM) (hp1 : pM < 1) (hT : 0 < T) (b : RemaskState S) :
    0 < remaskNoiseCoord S pM T b := by
  rw [remaskNoiseCoord_apply]
  have h1T : 0 < 1 - Real.exp (-T) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (remaskTokenLift_nonneg (fun _ ↦ by positivity) b) (Real.exp_pos _).le)
    (mul_pos (remaskNu_pos_of_lt_one_noise S hp0 hp1 hT b) h1T)

theorem sum_remaskNoiseCoord (S : ℕ) [NeZero S] (pM : ℝ) {T : ℝ} (hT : T ≠ 0) :
    ∑ b : RemaskState S, remaskNoiseCoord S pM T b = 1 := by
  have hS : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne S)
  have hu : ∑ b : RemaskState S, remaskTokenLift (fun _ : Fin S ↦ (S : ℝ)⁻¹) b = 1 := by
    rw [sum_remaskTokenLift]
    simp [hS]
  exact sum_estTimeCondProb hu (sum_remaskNu S pM hT) T

/-- Product noise initialization distribution $q_{\mathrm{noise}} = \mu^{\otimes d}$ on
$(\mathrm{RemaskState}\, S)^d$ (`results.tex`, line 20 footnote; `appendix/proofs_main.tex`,
line 28). -/
def remaskNoiseDist (d S : ℕ) (pM T : ℝ) : (Fin d → RemaskState S) → ℝ :=
  fun x ↦ ∏ i : Fin d, remaskNoiseCoord S pM T (x i)

/-- Definitional unfolding of `remaskNoiseDist`. -/
lemma remaskNoiseDist_def (d S : ℕ) (pM T : ℝ) :
    remaskNoiseDist d S pM T = fun x ↦ ∏ i : Fin d, remaskNoiseCoord S pM T (x i) := by
  unfold remaskNoiseDist; rfl

@[simp, grind =]
lemma remaskNoiseDist_apply (d S : ℕ) (pM T : ℝ) (x : Fin d → RemaskState S) :
    remaskNoiseDist d S pM T x = ∏ i : Fin d, remaskNoiseCoord S pM T (x i) := by
  rw [remaskNoiseDist_def]

theorem remaskNoiseDist_nonneg (d S : ℕ) {pM T : ℝ}
    (hp0 : 0 ≤ pM) (hp1 : pM ≤ 1) (hT : 0 < T) (x : Fin d → RemaskState S) :
    0 ≤ remaskNoiseDist d S pM T x :=
  prod_nonneg fun i _ ↦ remaskNoiseCoord_nonneg S hp0 hp1 hT (x i)

theorem remaskNoiseDist_pos (d S : ℕ) [NeZero S] {pM T : ℝ}
    (hp0 : 0 < pM) (hp1 : pM < 1) (hT : 0 < T) (x : Fin d → RemaskState S) :
    0 < remaskNoiseDist d S pM T x :=
  prod_pos fun i _ ↦ remaskNoiseCoord_pos S hp0 hp1 hT (x i)

theorem sum_remaskNoiseDist (d S : ℕ) [NeZero S] (pM : ℝ) {T : ℝ} (hT : T ≠ 0) :
    ∑ x : Fin d → RemaskState S, remaskNoiseDist d S pM T x = 1 := by
  simp only [remaskNoiseDist_apply]
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun _ _ ↦ sum_remaskNoiseCoord S pM hT

end NoiseDistributions

/-! ### 2. Forward Mixing Bound $\mathrm{KL}(q_T \| q_{\mathrm{noise}}) \le e^{-T} d \log S$ -/

section ForwardMixingBounds

variable {d : ℕ} {U V : Type*}

/-- **Equation `\eqref{eq:kl_qT_noise_1}` (`appendix/proofs_main.tex`, lines 33–36)**:
for any distribution $q$ on $\mathcal{V}^d$ ($q \ge 0$) and single-coordinate reference $\mu$
strictly positive on the support of every coordinate marginal $q^i$,
$$\mathrm{KL}(q \| \mu^{\otimes d}) = \mathrm{TC}(q) + \sum_{i \in [d]} \mathrm{KL}(q^i \| \mu).$$
-/
theorem kl_eq_totalCorrelation_add_sum_coordKL [Fintype V]
    {q : (Fin d → V) → ℝ} {μ : V → ℝ}
    (hq_nn : ∀ x, 0 ≤ q x)
    (hsupp : ∀ (i : Fin d) (b : V), coordMarginal q i b ≠ 0 → 0 < μ b) :
    InformationTheory.discreteKLDiv q (fun x ↦ ∏ i : Fin d, μ (x i)) =
      totalCorrelation q +
        ∑ i : Fin d, InformationTheory.discreteKLDiv (coordMarginal q i) μ := by
  have hlhs : InformationTheory.discreteKLDiv q (fun x ↦ ∏ i : Fin d, μ (x i)) =
      -shannonEntropy q - ∑ i : Fin d, ∑ b : V, coordMarginal q i b * Real.log (μ b) := by
    rw [InformationTheory.discreteKLDiv_eq_sum, shannonEntropy_def, neg_neg]
    have hpt : ∀ x : Fin d → V,
        q x * Real.log (q x / ∏ i : Fin d, μ (x i)) =
          q x * Real.log (q x) - ∑ i : Fin d, q x * Real.log (μ (x i)) := by
      intro x
      rcases eq_or_lt_of_le (hq_nn x) with hx0 | hx_pos
      · simp [← hx0]
      · have hμ_pos : ∀ i : Fin d, 0 < μ (x i) := fun i ↦ by
          have hm_pos : 0 < coordMarginal q i (x i) :=
            lt_of_lt_of_le hx_pos (le_coordMarginal hq_nn x i)
          exact hsupp i (x i) hm_pos.ne'
        have hprod_pos : 0 < ∏ i : Fin d, μ (x i) := prod_pos fun i _ ↦ hμ_pos i
        rw [Real.log_div hx_pos.ne' hprod_pos.ne',
          Real.log_prod (fun i _ ↦ (hμ_pos i).ne'), mul_sub, mul_sum]
    simp_rw [hpt, sum_sub_distrib]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_equivCoordSplit i, sum_comm]
    refine sum_congr rfl fun b _ ↦ ?_
    simp only [insertCoord_same, ← sum_mul, ← coordMarginal_def]
  have hrhs : totalCorrelation q +
        ∑ i : Fin d, InformationTheory.discreteKLDiv (coordMarginal q i) μ =
      -shannonEntropy q - ∑ i : Fin d, ∑ b : V, coordMarginal q i b * Real.log (μ b) := by
    rw [totalCorrelation_def]
    have hcoord : ∀ i : Fin d,
        coordEntropy q i + InformationTheory.discreteKLDiv (coordMarginal q i) μ =
          -∑ b : V, coordMarginal q i b * Real.log (μ b) := by
      intro i
      rw [coordEntropy_def, shannonEntropy_def, InformationTheory.discreteKLDiv_eq_sum,
        ← sum_neg_distrib, ← sum_add_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun b _ ↦ ?_
      rcases eq_or_lt_of_le (coordMarginal_nonneg hq_nn i b) with hb0 | hb_pos
      · simp [← hb0]
      · have hμb : 0 < μ b := hsupp i b hb_pos.ne'
        rw [Real.log_div hb_pos.ne' hμb.ne']
        ring
    have hsum : (∑ i : Fin d, coordEntropy q i) - shannonEntropy q +
        (∑ i : Fin d, InformationTheory.discreteKLDiv (coordMarginal q i) μ) =
        -shannonEntropy q +
          ∑ i : Fin d,
            (coordEntropy q i + InformationTheory.discreteKLDiv (coordMarginal q i) μ) := by
      rw [sum_add_distrib]; ring
    rw [hsum]
    simp_rw [hcoord, sum_neg_distrib, sub_eq_add_neg]
  rw [hlhs, hrhs]

/-- Pointwise subadditivity (log-sum inequality) for $\varphi(u, v) = u \log(u / v) - u + v$ on the
nonnegative orthant under $u_k \neq 0 \implies v_k > 0$. -/
private lemma phi_add_le {α₁ α₂ β₁ β₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hs₁ : α₁ ≠ 0 → 0 < β₁) (hs₂ : α₂ ≠ 0 → 0 < β₂) :
    (α₁ + α₂) * Real.log ((α₁ + α₂) / (β₁ + β₂)) - (α₁ + α₂) + (β₁ + β₂) ≤
      (α₁ * Real.log (α₁ / β₁) - α₁ + β₁) + (α₂ * Real.log (α₂ / β₂) - α₂ + β₂) := by
  rcases eq_or_lt_of_le hα₁ with rfl | hα₁_pos
  · rcases eq_or_lt_of_le hα₂ with rfl | hα₂_pos
    · simp
    · have hβ₂_pos : 0 < β₂ := hs₂ hα₂_pos.ne'
      have hB_pos : 0 < β₁ + β₂ := by linarith
      simp only [zero_add, zero_div, Real.log_zero, mul_zero, sub_zero]
      have hlog : Real.log (α₂ / (β₁ + β₂)) ≤ Real.log (α₂ / β₂) :=
        Real.log_le_log (div_pos hα₂_pos hB_pos)
          (div_le_div_of_nonneg_left hα₂_pos.le hβ₂_pos (by linarith))
      linarith [mul_le_mul_of_nonneg_left hlog hα₂_pos.le]
  · rcases eq_or_lt_of_le hα₂ with rfl | hα₂_pos
    · have hβ₁_pos : 0 < β₁ := hs₁ hα₁_pos.ne'
      have hB_pos : 0 < β₁ + β₂ := by linarith
      simp only [add_zero, zero_div, Real.log_zero, mul_zero, sub_zero]
      have hlog : Real.log (α₁ / (β₁ + β₂)) ≤ Real.log (α₁ / β₁) :=
        Real.log_le_log (div_pos hα₁_pos hB_pos)
          (div_le_div_of_nonneg_left hα₁_pos.le hβ₁_pos (by linarith))
      linarith [mul_le_mul_of_nonneg_left hlog hα₁_pos.le]
    · have hβ₁_pos : 0 < β₁ := hs₁ hα₁_pos.ne'
      have hβ₂_pos : 0 < β₂ := hs₂ hα₂_pos.ne'
      set A := α₁ + α₂
      set B := β₁ + β₂
      have hA_pos : 0 < A := by dsimp [A]; linarith
      have hB_pos : 0 < B := by dsimp [B]; linarith
      let v₁ := β₁ * A / (α₁ * B)
      let v₂ := β₂ * A / (α₂ * B)
      have hv₁_pos : 0 < v₁ := by dsimp [v₁]; positivity
      have hv₂_pos : 0 < v₂ := by dsimp [v₂]; positivity
      have hlog₁ : Real.log v₁ = Real.log (A / B) - Real.log (α₁ / β₁) := by
        have hrew : v₁ = (A / B) / (α₁ / β₁) := by
          dsimp [v₁]; field_simp [hα₁_pos.ne', hβ₁_pos.ne', hB_pos.ne']
        rw [hrew, Real.log_div (div_pos hA_pos hB_pos).ne' (div_pos hα₁_pos hβ₁_pos).ne']
      have hlog₂ : Real.log v₂ = Real.log (A / B) - Real.log (α₂ / β₂) := by
        have hrew : v₂ = (A / B) / (α₂ / β₂) := by
          dsimp [v₂]; field_simp [hα₂_pos.ne', hβ₂_pos.ne', hB_pos.ne']
        rw [hrew, Real.log_div (div_pos hA_pos hB_pos).ne' (div_pos hα₂_pos hβ₂_pos).ne']
      have hub₁ : α₁ * Real.log v₁ ≤ α₁ * (v₁ - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hv₁_pos) hα₁_pos.le
      have hub₂ : α₂ * Real.log v₂ ≤ α₂ * (v₂ - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hv₂_pos) hα₂_pos.le
      have hsum_zero : α₁ * (v₁ - 1) + α₂ * (v₂ - 1) = 0 := by
        dsimp [v₁, v₂]
        have hAB : (β₁ + β₂) * A / B - (α₁ + α₂) = 0 := by
          change B * A / B - A = 0
          rw [mul_div_cancel_left₀ A hB_pos.ne', sub_self]
        calc α₁ * (β₁ * A / (α₁ * B) - 1) + α₂ * (β₂ * A / (α₂ * B) - 1)
            = (α₁ * (β₁ * A)) / (α₁ * B) - α₁ + ((α₂ * (β₂ * A)) / (α₂ * B) - α₂) := by ring
          _ = β₁ * A / B - α₁ + (β₂ * A / B - α₂) := by
              rw [mul_div_mul_left _ _ hα₁_pos.ne', mul_div_mul_left _ _ hα₂_pos.ne']
          _ = (β₁ + β₂) * A / B - (α₁ + α₂) := by ring
          _ = 0 := hAB
      have hlog_sum : A * Real.log (A / B) ≤
          α₁ * Real.log (α₁ / β₁) + α₂ * Real.log (α₂ / β₂) := by
        have hcomb : α₁ * Real.log v₁ + α₂ * Real.log v₂ =
            A * Real.log (A / B) - (α₁ * Real.log (α₁ / β₁) + α₂ * Real.log (α₂ / β₂)) := by
          rw [hlog₁, hlog₂]; dsimp [A]; ring
        linarith
      dsimp [A, B] at hlog_sum ⊢
      linarith

/-- Joint convexity contraction of `discreteKLDiv` under `estTimeCondProb` with shared jump law
`nu`. -/
private lemma discreteKLDiv_estTimeCondProb_le_priv [Fintype V]
    {p1 u1 nu : V → ℝ} {T : ℝ}
    (hT : 0 ≤ T)
    (hp1_nn : ∀ b, 0 ≤ p1 b) (hp1_sum : ∑ b, p1 b = 1)
    (hu1_nn : ∀ b, 0 ≤ u1 b) (hu1_sum : ∑ b, u1 b = 1)
    (hnu_nn : ∀ b, 0 ≤ nu b) (hnu_sum : ∑ b, nu b = 1)
    (hsupp : ∀ b, p1 b ≠ 0 → 0 < u1 b) :
    InformationTheory.discreteKLDiv (estTimeCondProb p1 nu T) (estTimeCondProb u1 nu T) ≤
      Real.exp (-T) * InformationTheory.discreteKLDiv p1 u1 := by
  have h1T_nn : 0 ≤ 1 - Real.exp (-T) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hexp_pos : 0 < Real.exp (-T) := Real.exp_pos (-T)
  have hsum_pT : ∑ b : V, estTimeCondProb p1 nu T b = 1 := sum_estTimeCondProb hp1_sum hnu_sum T
  have hsum_uT : ∑ b : V, estTimeCondProb u1 nu T b = 1 := sum_estTimeCondProb hu1_sum hnu_sum T
  have hlhs : InformationTheory.discreteKLDiv (estTimeCondProb p1 nu T) (estTimeCondProb u1 nu T) =
      ∑ b : V,
        (estTimeCondProb p1 nu T b *
          Real.log (estTimeCondProb p1 nu T b / estTimeCondProb u1 nu T b) -
          estTimeCondProb p1 nu T b + estTimeCondProb u1 nu T b) := by
    simp_rw [sum_add_distrib, sum_sub_distrib, hsum_pT, hsum_uT,
      InformationTheory.discreteKLDiv_eq_sum]
    ring
  have hrhs : Real.exp (-T) * InformationTheory.discreteKLDiv p1 u1 =
      ∑ b : V,
        ((p1 b * Real.exp (-T)) * Real.log ((p1 b * Real.exp (-T)) / (u1 b * Real.exp (-T))) -
          p1 b * Real.exp (-T) + u1 b * Real.exp (-T)) := by
    have hpt : ∀ b : V,
        (p1 b * Real.exp (-T)) * Real.log ((p1 b * Real.exp (-T)) / (u1 b * Real.exp (-T))) =
          Real.exp (-T) * (p1 b * Real.log (p1 b / u1 b)) := fun b ↦ by
      rw [mul_div_mul_right _ _ hexp_pos.ne']
      ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hp1_sum, hu1_sum,
      InformationTheory.discreteKLDiv_eq_sum]
    ring
  rw [hlhs, hrhs]
  refine sum_le_sum fun b _ ↦ ?_
  rw [estTimeCondProb_apply, estTimeCondProb_apply]
  set γ := nu b * (1 - Real.exp (-T))
  have hγ_nn : 0 ≤ γ := mul_nonneg (hnu_nn b) h1T_nn
  have hγ_term : γ * Real.log (γ / γ) - γ + γ = 0 := by
    by_cases hγ0 : γ = 0
    · simp [hγ0]
    · simp [div_self hγ0]
  have hineq := phi_add_le
    (mul_nonneg (hp1_nn b) hexp_pos.le) hγ_nn
    (mul_nonneg (hu1_nn b) hexp_pos.le) hγ_nn
    (fun hne ↦ mul_pos (hsupp b fun hp0 ↦ hne (by simp [hp0])) hexp_pos)
    (fun hne ↦ lt_of_le_of_ne hγ_nn (Ne.symm hne))
  linarith

private lemma discreteKLDiv_uniform_fin_eq (S : ℕ) [NeZero S]
    {p : Fin S → ℝ} (hp_nn : ∀ c, 0 ≤ p c) (hp_sum : ∑ c, p c = 1) :
    InformationTheory.discreteKLDiv p (fun _ ↦ (S : ℝ)⁻¹) =
      Real.log (S : ℝ) - shannonEntropy p := by
  have hS_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne S))
  have hinv_pos : 0 < (S : ℝ)⁻¹ := inv_pos.mpr hS_pos
  rw [InformationTheory.discreteKLDiv_eq_sum, shannonEntropy_def]
  have hpt : ∀ c : Fin S,
      p c * Real.log (p c / (S : ℝ)⁻¹) = p c * Real.log (p c) + p c * Real.log (S : ℝ) := by
    intro c
    rcases eq_or_lt_of_le (hp_nn c) with hc0 | hc_pos
    · simp [← hc0]
    · rw [Real.log_div hc_pos.ne' hinv_pos.ne', Real.log_inv]
      ring
  simp_rw [hpt, sum_add_distrib, ← sum_mul, hp_sum, one_mul]
  ring

/-- **Equation `\eqref{eq:kl_qT_noise_2}` for the uniform process (`appendix/proofs_main.tex`,
lines 38–41)**:
$$\mathrm{KL}\bigl(q_T^i \,\big\|\, \mathrm{Unif}([S])\bigr) \le
  e^{-T} \bigl(\log S - \mathcal{H}(q_0^i)\bigr).$$ -/
theorem coordKL_uniform_noise_le (S : ℕ) [NeZero S]
    {q0_i : Fin S → ℝ} (hq_nn : ∀ c, 0 ≤ q0_i c) (hq_sum : ∑ c, q0_i c = 1)
    {T : ℝ} (hT : 0 ≤ T) :
    InformationTheory.discreteKLDiv
        (estTimeCondProb q0_i (uniformNu S T) T) (fun _ ↦ (S : ℝ)⁻¹) ≤
      Real.exp (-T) * (Real.log (S : ℝ) - shannonEntropy q0_i) := by
  have hS_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne S))
  have hinv_pos : 0 < (S : ℝ)⁻¹ := inv_pos.mpr hS_pos
  have hu_sum : ∑ _c : Fin S, (S : ℝ)⁻¹ = 1 := by simp [hS_pos.ne']
  have heq : (fun _ : Fin S ↦ (S : ℝ)⁻¹) =
      estTimeCondProb (fun _ : Fin S ↦ (S : ℝ)⁻¹) (uniformNu S T) T := by
    ext b; rw [estTimeCondProb_apply, uniformNu_apply]; ring
  conv_lhs => rw [heq]
  refine (discreteKLDiv_estTimeCondProb_le_priv hT hq_nn hq_sum
    (fun _ ↦ hinv_pos.le) hu_sum (fun _ ↦ hinv_pos.le) (sum_uniformNu S T)
    (fun _ _ ↦ hinv_pos)).trans ?_
  rw [discreteKLDiv_uniform_fin_eq S hq_nn hq_sum]

/-- **Equation `\eqref{eq:kl_qT_noise_2}` for the remasking process (`appendix/proofs_main.tex`,
lines 38–41)**:
$$\mathrm{KL}\bigl(q_T^i \,\big\|\, \mu\bigr) \le
  e^{-T} \bigl(\log S - \mathcal{H}(q_0^i)\bigr).$$ -/
theorem coordKL_remask_noise_le (S : ℕ) [NeZero S]
    {q0_i : Fin S → ℝ} (hq_nn : ∀ c, 0 ≤ q0_i c) (hq_sum : ∑ c, q0_i c = 1)
    {pM T : ℝ} (hp0 : 0 ≤ pM) (hp1 : pM ≤ 1) (hT : 0 < T) :
    InformationTheory.discreteKLDiv
        (estTimeCondProb (remaskTokenLift q0_i) (remaskNu S pM T) T)
        (remaskNoiseCoord S pM T) ≤
      Real.exp (-T) * (Real.log (S : ℝ) - shannonEntropy q0_i) := by
  have hS_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne S))
  have hinv_pos : 0 < (S : ℝ)⁻¹ := inv_pos.mpr hS_pos
  have hu_sum : ∑ b : RemaskState S, remaskTokenLift (fun _ : Fin S ↦ (S : ℝ)⁻¹) b = 1 := by
    rw [sum_remaskTokenLift]; simp [hS_pos.ne']
  rw [remaskNoiseCoord_def]
  have hle := discreteKLDiv_estTimeCondProb_le_priv hT.le
    (remaskTokenLift_nonneg hq_nn) ((sum_remaskTokenLift q0_i).trans hq_sum)
    (remaskTokenLift_nonneg fun _ ↦ hinv_pos.le) hu_sum
    (remaskNu_nonneg_of_pos S hp0 hp1 hT) (sum_remaskNu S pM hT.ne')
    (fun b hb ↦ by
      cases b with
      | token c => simpa using hinv_pos
      | remask => exact absurd rfl hb
      | mask => exact absurd rfl hb)
  have hkl_lift : InformationTheory.discreteKLDiv
      (remaskTokenLift q0_i) (remaskTokenLift (fun _ : Fin S ↦ (S : ℝ)⁻¹)) =
      InformationTheory.discreteKLDiv q0_i (fun _ : Fin S ↦ (S : ℝ)⁻¹) := by
    rw [InformationTheory.discreteKLDiv_eq_sum, InformationTheory.discreteKLDiv_eq_sum,
      sum_remaskState]
    simp
  rw [hkl_lift, discreteKLDiv_uniform_fin_eq S hq_nn hq_sum] at hle
  exact hle

/-- Conditional Shannon entropy $\mathcal{H}(Y \mid X) = \sum_c p_0(c) \mathcal{H}(P(c, \cdot))$ of
a discrete channel $P : U \to V \to \mathbb{R}$ driven by input distribution $p_0$. -/
def channelCondEntropy [Fintype U] [Fintype V] (p0 : U → ℝ) (P : U → V → ℝ) : ℝ :=
  ∑ c : U, p0 c * shannonEntropy (P c)

/-- Definitional unfolding of `channelCondEntropy`. -/
lemma channelCondEntropy_def [Fintype U] [Fintype V] (p0 : U → ℝ) (P : U → V → ℝ) :
    channelCondEntropy p0 P = ∑ c : U, p0 c * shannonEntropy (P c) := by
  unfold channelCondEntropy; rfl

@[simp, grind =]
lemma channelCondEntropy_apply [Fintype U] [Fintype V] (p0 : U → ℝ) (P : U → V → ℝ) :
    channelCondEntropy p0 P = ∑ c : U, p0 c * shannonEntropy (P c) := by
  rw [channelCondEntropy_def]

/-- Mutual information $\mathrm{I}(X \,;\, Y) = \mathcal{H}(Y) - \mathcal{H}(Y \mid X)$ across a
discrete channel $P : U \to V \to \mathbb{R}$ with input distribution $p_0$. -/
def channelMutualInfo [Fintype U] [Fintype V] (p0 : U → ℝ) (P : U → V → ℝ) : ℝ :=
  shannonEntropy (fun b ↦ ∑ c : U, p0 c * P c b) - channelCondEntropy p0 P

/-- Definitional unfolding of `channelMutualInfo`. -/
lemma channelMutualInfo_def [Fintype U] [Fintype V] (p0 : U → ℝ) (P : U → V → ℝ) :
    channelMutualInfo p0 P =
      shannonEntropy (fun b ↦ ∑ c : U, p0 c * P c b) - channelCondEntropy p0 P := by
  unfold channelMutualInfo; rfl

@[simp, grind =]
lemma channelMutualInfo_apply [Fintype U] [Fintype V] (p0 : U → ℝ) (P : U → V → ℝ) :
    channelMutualInfo p0 P =
      shannonEntropy (fun b ↦ ∑ c : U, p0 c * P c b) - channelCondEntropy p0 P := by
  rw [channelMutualInfo_def]

/-- `channelMutualInfo` equals the joint-vs-product `discreteKLDiv` on $U \times V$. -/
private lemma channelMutualInfo_eq_discreteKLDiv [Fintype U] [Fintype V]
    {p0 : U → ℝ} {P : U → V → ℝ}
    (hp0_nn : ∀ c, 0 ≤ p0 c) (hP_nn : ∀ c b, 0 ≤ P c b) :
    channelMutualInfo p0 P =
      InformationTheory.discreteKLDiv
        (fun cb : U × V ↦ p0 cb.1 * P cb.1 cb.2)
        (fun cb : U × V ↦ p0 cb.1 * ∑ c' : U, p0 c' * P c' cb.2) := by
  let m : V → ℝ := fun b ↦ ∑ c' : U, p0 c' * P c' b
  rw [channelMutualInfo_def, channelCondEntropy_def, shannonEntropy_def,
    InformationTheory.discreteKLDiv_eq_sum, Fintype.sum_prod_type]
  dsimp only
  have hm : -∑ b : V, m b * Real.log (m b) =
      ∑ c : U, ∑ b : V, -(p0 c * P c b * Real.log (m b)) := by
    dsimp [m]
    simp_rw [sum_mul]
    rw [sum_comm, ← sum_neg_distrib]
    exact sum_congr rfl fun c _ ↦ (sum_neg_distrib _).symm
  have hc : -∑ c : U, p0 c * shannonEntropy (P c) =
      ∑ c : U, ∑ b : V, p0 c * P c b * Real.log (P c b) := by
    simp_rw [shannonEntropy_def, mul_neg, sum_neg_distrib, neg_neg, mul_sum]
    exact sum_congr rfl fun c _ ↦ sum_congr rfl fun b _ ↦ (mul_assoc _ _ _).symm
  rw [sub_eq_add_neg, hm, hc, ← sum_add_distrib]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  rcases eq_or_lt_of_le (hp0_nn c) with hc0 | hc_pos
  · simp [← hc0]
  · rcases eq_or_lt_of_le (hP_nn c b) with hb0 | hb_pos
    · simp [← hb0]
    · have hm_pos : 0 < m b :=
        lt_of_lt_of_le (mul_pos hc_pos hb_pos)
          (single_le_sum (fun c' _ ↦ mul_nonneg (hp0_nn c') (hP_nn c' b)) (Finset.mem_univ c))
      rw [mul_div_mul_left _ _ hc_pos.ne', Real.log_div hb_pos.ne' hm_pos.ne']
      ring

private lemma channelMutualInfo_nonneg [Fintype U] [Fintype V]
    {p0 : U → ℝ} {P : U → V → ℝ}
    (hp0_nn : ∀ c, 0 ≤ p0 c) (hp0_sum : ∑ c, p0 c = 1)
    (hP_nn : ∀ c b, 0 ≤ P c b) (hP_sum : ∀ c, ∑ b, P c b = 1) :
    0 ≤ channelMutualInfo p0 P := by
  rw [channelMutualInfo_eq_discreteKLDiv hp0_nn hP_nn]
  let m : V → ℝ := fun b ↦ ∑ c' : U, p0 c' * P c' b
  have hm_nn : ∀ b, 0 ≤ m b := fun b ↦ sum_nonneg fun c' _ ↦ mul_nonneg (hp0_nn c') (hP_nn c' b)
  have hm_sum : ∑ b : V, m b = 1 := by
    dsimp [m]; rw [sum_comm]; simp_rw [← mul_sum, hP_sum, mul_one, hp0_sum]
  refine InformationTheory.discreteKLDiv_nonneg
    (fun cb ↦ mul_nonneg (hp0_nn cb.1) (hP_nn cb.1 cb.2))
    (fun cb ↦ mul_nonneg (hp0_nn cb.1) (hm_nn cb.2))
    (by rw [Fintype.sum_prod_type]; dsimp only; simp_rw [← mul_sum, hP_sum, mul_one, hp0_sum])
    (by rw [Fintype.sum_prod_type]; simp_rw [← mul_sum]; rw [← sum_mul, hp0_sum, hm_sum, one_mul])
    fun ⟨c, b⟩ h0 ↦ ?_
  rcases mul_eq_zero.mp h0 with hc0 | hmb0
  · rw [hc0, zero_mul]
  · exact (sum_eq_zero_iff_of_nonneg
      (fun c' _ ↦ mul_nonneg (hp0_nn c') (hP_nn c' b))).mp hmb0 c (Finset.mem_univ c)

/-- Single-coordinate marginal of `forwardMarginal q0 P` equals the 1D channel pushforward of
`coordMarginal q0 i` along `P i`. -/
theorem coordMarginal_forwardMarginal [Fintype V]
    (q0 : (Fin d → V) → ℝ) {P : Fin d → Matrix V V ℝ}
    (hP_sum : ∀ (j : Fin d) (c : V), ∑ b : V, P j c b = 1)
    (i : Fin d) (b : V) :
    coordMarginal (forwardMarginal q0 P) i b =
      ∑ c : V, coordMarginal q0 i c * P i c b := by
  rw [coordMarginal_def]
  simp_rw [forwardMarginal_def]
  rw [sum_comm]
  have hinner : ∀ x0 : Fin d → V,
      (∑ yMinus : {j : Fin d // j ≠ i} → V,
        q0 x0 * productTransition P x0 (insertCoord i yMinus b)) =
        q0 x0 * P i (x0 i) b := fun x0 ↦ by
    have hpt : ∀ yMinus : {j : Fin d // j ≠ i} → V,
        productTransition P x0 (insertCoord i yMinus b) =
          P i (x0 i) b * ∏ j : {j : Fin d // j ≠ i}, P j.1 (x0 j.1) (yMinus j) := fun yMinus ↦ by
      rw [productTransition_eq_mul_erase P x0 (insertCoord i yMinus b) i, insertCoord_same]
      congr 1
      exact prod_congr rfl fun j _ ↦ by rw [insertCoord_other i yMinus b j.2]
    simp_rw [hpt, ← mul_assoc, ← mul_sum]
    rw [← Fintype.prod_sum (fun (j : {j : Fin d // j ≠ i}) (b' : V) ↦ P j.1 (x0 j.1) b')]
    have hp1 : (∏ j : {j : Fin d // j ≠ i}, ∑ b' : V, P j.1 (x0 j.1) b') = 1 :=
      prod_eq_one fun j _ ↦ hP_sum j.1 (x0 j.1)
    rw [hp1, mul_one]
  simp_rw [hinner]
  rw [sum_equivCoordSplit i, sum_comm]
  refine sum_congr rfl fun c _ ↦ ?_
  simp only [insertCoord_same, ← sum_mul, ← coordMarginal_def]

private lemma shannonEntropy_prod_eq_sum [Fintype V]
    {r : Fin d → V → ℝ}
    (_hr_nn : ∀ i b, 0 ≤ r i b) (hr_sum : ∀ i, ∑ b : V, r i b = 1) :
    shannonEntropy (fun y : Fin d → V ↦ ∏ i : Fin d, r i (y i)) =
      ∑ i : Fin d, shannonEntropy (r i) := by
  rw [shannonEntropy_def]
  have hpt : ∀ y : Fin d → V,
      (∏ j : Fin d, r j (y j)) * Real.log (∏ j : Fin d, r j (y j)) =
        ∑ i : Fin d, (∏ j : Fin d, r j (y j)) * Real.log (r i (y i)) := by
    intro y
    by_cases h0 : (∏ j : Fin d, r j (y j)) = 0
    · simp [h0]
    · have hne : ∀ j ∈ (univ : Finset (Fin d)), r j (y j) ≠ 0 :=
        fun j _ hj ↦ h0 (prod_eq_zero (Finset.mem_univ j) hj)
      rw [Real.log_prod hne, mul_sum]
  simp_rw [hpt]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [shannonEntropy_def]
  refine congrArg Neg.neg ?_
  rw [sum_equivCoordSplit i, sum_comm]
  refine sum_congr rfl fun b _ ↦ ?_
  have hsplit : ∀ yMinus : {j : Fin d // j ≠ i} → V,
      (∏ j : Fin d, r j (insertCoord i yMinus b j)) * Real.log (r i (insertCoord i yMinus b i)) =
        (r i b * Real.log (r i b)) * ∏ j : {j : Fin d // j ≠ i}, r j.1 (yMinus j) :=
    fun yMinus ↦ by
      rw [← mul_prod_erase univ (fun j ↦ r j (insertCoord i yMinus b j)) (Finset.mem_univ i),
        insertCoord_same]
      have herase : (∏ j ∈ univ.erase i, r j (insertCoord i yMinus b j)) =
          ∏ j : {j : Fin d // j ≠ i}, r j.1 (yMinus j) := by
        rw [Finset.prod_subtype (p := fun j ↦ j ≠ i) (univ.erase i)
          (fun j ↦ by simp [Finset.mem_erase])
          (fun j : Fin d ↦ r j (insertCoord i yMinus b j))]
        exact prod_congr rfl fun j _ ↦ by rw [insertCoord_other i yMinus b j.2]
      rw [herase]
      ring
  simp_rw [hsplit, ← mul_sum]
  rw [← Fintype.prod_sum (fun (j : {j : Fin d // j ≠ i}) (b' : V) ↦ r j.1 b')]
  have hp1 : (∏ j : {j : Fin d // j ≠ i}, ∑ b' : V, r j.1 b') = 1 :=
    prod_eq_one fun j _ ↦ hr_sum j.1
  rw [hp1, mul_one]

/-- **Equation `\eqref{eq:kl_qT_noise_3}` (`appendix/proofs_main.tex`, lines 44–51)**:
for any initial distribution $q_0$ on $\mathcal{V}^d$ and product channel
$P : \mathrm{Fin}\, d \to \mathrm{Matrix}\, \mathcal{V}\, \mathcal{V}\, \mathbb{R}$,
$$\mathrm{TC}(q_T) \le \sum_{i \in [d]} \mathrm{I}(X_0^i \,;\, X_T^i).$$ -/
theorem totalCorrelation_forwardMarginal_le_sum_coordMI [Fintype V]
    {q0 : (Fin d → V) → ℝ} (hq0_nn : ∀ x, 0 ≤ q0 x) (hq0_sum : ∑ x, q0 x = 1)
    {P : Fin d → Matrix V V ℝ}
    (hP_nn : ∀ i a b, 0 ≤ P i a b) (hP_sum : ∀ i a, ∑ b : V, P i a b = 1) :
    totalCorrelation (forwardMarginal q0 P) ≤
      ∑ i : Fin d, channelMutualInfo (coordMarginal q0 i) (fun a b ↦ P i a b) := by
  have hmi_nn : 0 ≤ channelMutualInfo q0 (fun x y ↦ productTransition P x y) :=
    channelMutualInfo_nonneg hq0_nn hq0_sum
      (fun x y ↦ productTransition_nonneg hP_nn x y)
      (fun x ↦ sum_productTransition_row hP_sum x)
  rw [channelMutualInfo_def] at hmi_nn
  have hfm_eq : (fun y : Fin d → V ↦ ∑ x0 : Fin d → V, q0 x0 * productTransition P x0 y) =
      forwardMarginal q0 P := by
    ext y; exact (forwardMarginal_def q0 P y).symm
  rw [hfm_eq] at hmi_nn
  have hcond_eq : channelCondEntropy q0 (fun x y ↦ productTransition P x y) =
      ∑ i : Fin d, channelCondEntropy (coordMarginal q0 i) (fun a b ↦ P i a b) := by
    rw [channelCondEntropy_def]
    have hprod_ent : ∀ x0 : Fin d → V,
        shannonEntropy (fun y : Fin d → V ↦ productTransition P x0 y) =
          ∑ i : Fin d, shannonEntropy (fun b : V ↦ P i (x0 i) b) := fun x0 ↦
      shannonEntropy_prod_eq_sum (fun i b ↦ hP_nn i (x0 i) b) (fun i ↦ hP_sum i (x0 i))
    simp_rw [hprod_ent, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [channelCondEntropy_def, sum_equivCoordSplit i, sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [insertCoord_same, ← sum_mul, ← coordMarginal_def]
  have hmarg_ent : ∀ i : Fin d,
      coordEntropy (forwardMarginal q0 P) i =
        shannonEntropy (fun b : V ↦ ∑ a : V, coordMarginal q0 i a * P i a b) := fun i ↦ by
    rw [coordEntropy_def]
    congr 1
    ext b
    exact coordMarginal_forwardMarginal q0 hP_sum i b
  rw [totalCorrelation_def]
  simp_rw [hmarg_ent, channelMutualInfo_def, sum_sub_distrib, ← hcond_eq]
  linarith

/-- Augmented jump-indicator channel $W : U \to (V \times \mathrm{Bool}) \to \mathbb{R}$ encoding
the joint conditional law of $(X_T^i, B_i)$ given $X_0^i = c$, where
$B_i \sim \mathrm{Bern}(1 - e^{-T})$ indicates whether coordinate $i$ jumped on $[0, T]$
(`appendix/proofs_main.tex`, lines 54–57). -/
def jumpAugChannel [DecidableEq V] (ι : U → V) (nu : V → ℝ) (T : ℝ) :
    U → V × Bool → ℝ :=
  fun c bf ↦
    match bf.2 with
    | false => Real.exp (-T) * (if bf.1 = ι c then 1 else 0)
    | true => (1 - Real.exp (-T)) * nu bf.1

/-- Definitional unfolding of `jumpAugChannel`. -/
lemma jumpAugChannel_def [DecidableEq V] (ι : U → V) (nu : V → ℝ) (T : ℝ) :
    jumpAugChannel ι nu T = fun c bf ↦
      match bf.2 with
      | false => Real.exp (-T) * (if bf.1 = ι c then 1 else 0)
      | true => (1 - Real.exp (-T)) * nu bf.1 := by
  unfold jumpAugChannel; rfl

@[simp, grind =]
lemma jumpAugChannel_false [DecidableEq V] (ι : U → V) (nu : V → ℝ) (T : ℝ) (c : U) (b : V) :
    jumpAugChannel ι nu T c (b, false) = Real.exp (-T) * (if b = ι c then 1 else 0) := by
  rw [jumpAugChannel_def]

@[simp, grind =]
lemma jumpAugChannel_true [DecidableEq V] (ι : U → V) (nu : V → ℝ) (T : ℝ) (c : U) (b : V) :
    jumpAugChannel ι nu T c (b, true) = (1 - Real.exp (-T)) * nu b := by
  rw [jumpAugChannel_def]

/-- **Equation `\eqref{eq:kl_qT_noise_4}` (`appendix/proofs_main.tex`, lines 54–57)**:
data-processing / mutual information monotonicity
$$\mathrm{I}(X_0^i \,;\, X_T^i) \le \mathrm{I}\bigl(X_0^i \,;\, (X_T^i, B_i)\bigr)$$
for any jump-refresh channel $P_T(c, b) = e^{-T} \mathbf{1}_{b = \iota(c)} + (1 - e^{-T})\nu(b)$. -/
theorem channelMutualInfo_le_jumpAugChannel [Fintype U] [Fintype V] [DecidableEq V]
    {ι : U → V} {nu : V → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hnu_nn : ∀ b, 0 ≤ nu b) (hnu_sum : ∑ b, nu b = 1)
    {p0 : U → ℝ} (hp0_nn : ∀ c, 0 ≤ p0 c) (hp0_sum : ∑ c, p0 c = 1)
    {PT : U → V → ℝ}
    (hPT : ∀ c b,
      PT c b = Real.exp (-T) * (if b = ι c then 1 else 0) + (1 - Real.exp (-T)) * nu b) :
    channelMutualInfo p0 PT ≤ channelMutualInfo p0 (jumpAugChannel ι nu T) := by
  have h1T_nn : 0 ≤ 1 - Real.exp (-T) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hW_nn : ∀ c bf, 0 ≤ jumpAugChannel ι nu T c bf := by
    rintro c ⟨b, (_ | _)⟩
    · rw [jumpAugChannel_false]
      refine mul_nonneg (Real.exp_pos _).le ?_
      split_ifs <;> norm_num
    · rw [jumpAugChannel_true]
      exact mul_nonneg h1T_nn (hnu_nn b)
  have hPT_eq_sum : ∀ c b,
      PT c b = jumpAugChannel ι nu T c (b, false) + jumpAugChannel ι nu T c (b, true) :=
    fun c b ↦ by rw [jumpAugChannel_false, jumpAugChannel_true, hPT c b]
  have hPT_nn : ∀ c b, 0 ≤ PT c b := fun c b ↦ by
    rw [hPT_eq_sum]; exact add_nonneg (hW_nn c (b, false)) (hW_nn c (b, true))
  have hPT_row : ∀ c, ∑ b : V, PT c b = 1 := fun c ↦ by
    have hite : ∑ b : V, (if b = ι c then (1 : ℝ) else 0) = 1 := by simp
    simp_rw [hPT c, sum_add_distrib, ← mul_sum, hite, hnu_sum, mul_one]
    ring
  rw [channelMutualInfo_eq_discreteKLDiv hp0_nn hPT_nn,
    channelMutualInfo_eq_discreteKLDiv hp0_nn hW_nn]
  let mY : V → ℝ := fun b ↦ ∑ c' : U, p0 c' * PT c' b
  let mYB : V × Bool → ℝ := fun bf ↦ ∑ c' : U, p0 c' * jumpAugChannel ι nu T c' bf
  have hmY_eq : ∀ b : V, mY b = mYB (b, false) + mYB (b, true) := fun b ↦ by
    dsimp [mY, mYB]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun c' _ ↦ by rw [← mul_add, ← hPT_eq_sum]
  have hmYB_nn : ∀ bf, 0 ≤ mYB bf := fun bf ↦
    sum_nonneg fun c' _ ↦ mul_nonneg (hp0_nn c') (hW_nn c' bf)
  have hmY_sum : ∑ b : V, mY b = 1 := by
    dsimp [mY]; rw [sum_comm]; simp_rw [← mul_sum, hPT_row, mul_one, hp0_sum]
  have hmYB_sum : ∑ bf : V × Bool, mYB bf = 1 := by
    rw [Fintype.sum_prod_type]
    have hb : ∀ b : V, (∑ flag : Bool, mYB (b, flag)) = mY b := fun b ↦ by
      rw [Fintype.sum_bool, add_comm, hmY_eq b]
    simp_rw [hb, hmY_sum]
  have hW_row : ∀ c, ∑ bf : V × Bool, jumpAugChannel ι nu T c bf = 1 := fun c ↦ by
    rw [Fintype.sum_prod_type]
    have hb : ∀ b : V, (∑ flag : Bool, jumpAugChannel ι nu T c (b, flag)) = PT c b := fun b ↦ by
      rw [Fintype.sum_bool, add_comm, hPT_eq_sum c b]
    simp_rw [hb, hPT_row c]
  have hlhs : InformationTheory.discreteKLDiv
      (fun cb : U × V ↦ p0 cb.1 * PT cb.1 cb.2)
      (fun cb : U × V ↦ p0 cb.1 * mY cb.2) =
      ∑ c : U, ∑ b : V,
        ((p0 c * PT c b) * Real.log ((p0 c * PT c b) / (p0 c * mY b)) -
          p0 c * PT c b + p0 c * mY b) := by
    rw [InformationTheory.discreteKLDiv_eq_sum, Fintype.sum_prod_type]
    dsimp only
    simp_rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hPT_row, hmY_sum, mul_one]
    ring
  have hrhs : InformationTheory.discreteKLDiv
      (fun cbf : U × (V × Bool) ↦ p0 cbf.1 * jumpAugChannel ι nu T cbf.1 cbf.2)
      (fun cbf : U × (V × Bool) ↦ p0 cbf.1 * mYB cbf.2) =
      ∑ c : U, ∑ b : V,
        (((p0 c * jumpAugChannel ι nu T c (b, false)) *
            Real.log ((p0 c * jumpAugChannel ι nu T c (b, false)) / (p0 c * mYB (b, false))) -
            p0 c * jumpAugChannel ι nu T c (b, false) + p0 c * mYB (b, false)) +
          ((p0 c * jumpAugChannel ι nu T c (b, true)) *
            Real.log ((p0 c * jumpAugChannel ι nu T c (b, true)) / (p0 c * mYB (b, true))) -
            p0 c * jumpAugChannel ι nu T c (b, true) + p0 c * mYB (b, true))) := by
    rw [InformationTheory.discreteKLDiv_eq_sum, Fintype.sum_prod_type]
    dsimp only
    have hsum1 : ∑ c : U, ∑ bf : V × Bool,
        p0 c * jumpAugChannel ι nu T c bf *
          Real.log ((p0 c * jumpAugChannel ι nu T c bf) / (p0 c * mYB bf)) =
        ∑ c : U, ∑ b : V,
          (p0 c * jumpAugChannel ι nu T c (b, false) *
              Real.log ((p0 c * jumpAugChannel ι nu T c (b, false)) / (p0 c * mYB (b, false))) +
            p0 c * jumpAugChannel ι nu T c (b, true) *
              Real.log ((p0 c * jumpAugChannel ι nu T c (b, true)) / (p0 c * mYB (b, true)))) := by
      refine sum_congr rfl fun c _ ↦ ?_
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun b _ ↦ by rw [Fintype.sum_bool, add_comm]
    rw [hsum1]
    simp_rw [sum_add_distrib, sum_sub_distrib, ← add_assoc]
    have htot1 : ∑ c : U, ∑ b : V, p0 c * jumpAugChannel ι nu T c (b, false) +
        ∑ c : U, ∑ b : V, p0 c * jumpAugChannel ι nu T c (b, true) = 1 := by
      rw [← sum_add_distrib]
      have h1 : ∀ c : U, ∑ b : V, p0 c * jumpAugChannel ι nu T c (b, false) +
          ∑ b : V, p0 c * jumpAugChannel ι nu T c (b, true) = p0 c := fun c ↦ by
        rw [← sum_add_distrib]
        simp_rw [← mul_add, ← hPT_eq_sum, ← mul_sum, hPT_row, mul_one]
      simp_rw [h1, hp0_sum]
    have htot2 : ∑ c : U, ∑ b : V, p0 c * mYB (b, false) +
        ∑ c : U, ∑ b : V, p0 c * mYB (b, true) = 1 := by
      rw [← sum_add_distrib]
      have h2 : ∀ c : U, ∑ b : V, p0 c * mYB (b, false) +
          ∑ b : V, p0 c * mYB (b, true) = p0 c := fun c ↦ by
        rw [← sum_add_distrib]
        simp_rw [← mul_add, ← hmY_eq, ← mul_sum, hmY_sum, mul_one]
      simp_rw [h2, hp0_sum]
    linarith
  rw [hlhs, hrhs]
  refine sum_le_sum fun c _ ↦ sum_le_sum fun b _ ↦ ?_
  have hsupp_bf : ∀ bf : V × Bool,
      p0 c * jumpAugChannel ι nu T c bf ≠ 0 → 0 < p0 c * mYB bf := by
    intro bf hne
    have hp_pos : 0 < p0 c := lt_of_le_of_ne (hp0_nn c) fun h0 ↦ hne (by rw [← h0, zero_mul])
    have hw_pos : 0 < jumpAugChannel ι nu T c bf :=
      lt_of_le_of_ne (hW_nn c bf) fun h0 ↦ hne (by rw [← h0, mul_zero])
    have hm_pos : 0 < mYB bf := lt_of_lt_of_le (mul_pos hp_pos hw_pos)
      (single_le_sum (fun c' _ ↦ mul_nonneg (hp0_nn c') (hW_nn c' bf)) (Finset.mem_univ c))
    exact mul_pos hp_pos hm_pos
  have hsum_p : p0 c * PT c b =
      p0 c * jumpAugChannel ι nu T c (b, false) + p0 c * jumpAugChannel ι nu T c (b, true) := by
    rw [hPT_eq_sum, mul_add]
  have hsum_m : p0 c * mY b = p0 c * mYB (b, false) + p0 c * mYB (b, true) := by
    rw [hmY_eq, mul_add]
  rw [hsum_p, hsum_m]
  exact phi_add_le
    (mul_nonneg (hp0_nn c) (hW_nn c (b, false)))
    (mul_nonneg (hp0_nn c) (hW_nn c (b, true)))
    (mul_nonneg (hp0_nn c) (hmYB_nn (b, false)))
    (mul_nonneg (hp0_nn c) (hmYB_nn (b, true)))
    (hsupp_bf (b, false)) (hsupp_bf (b, true))

/-- **Equation `\eqref{eq:kl_qT_noise_5}` (`appendix/proofs_main.tex`, lines 58–61)**:
when $\iota : U \to V$ is injective and $B_i \sim \mathrm{Bern}(1 - e^{-T})$ is independent of
$X_0^i$,
$$\mathrm{I}\bigl(X_0^i \,;\, (X_T^i, B_i)\bigr) = e^{-T} \mathcal{H}(X_0^i).$$ -/
theorem channelMutualInfo_jumpAugChannel_eq [Fintype U] [Fintype V] [DecidableEq V]
    {ι : U → V} (hι : Function.Injective ι)
    {nu : V → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hnu_nn : ∀ b, 0 ≤ nu b)
    {p0 : U → ℝ} (hp0_nn : ∀ c, 0 ≤ p0 c) (hp0_sum : ∑ c, p0 c = 1) :
    channelMutualInfo p0 (jumpAugChannel ι nu T) = Real.exp (-T) * shannonEntropy p0 := by
  have h1T_nn : 0 ≤ 1 - Real.exp (-T) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hW_nn : ∀ c bf, 0 ≤ jumpAugChannel ι nu T c bf := by
    rintro c ⟨b, (_ | _)⟩
    · rw [jumpAugChannel_false]
      refine mul_nonneg (Real.exp_pos _).le ?_
      split_ifs <;> norm_num
    · rw [jumpAugChannel_true]
      exact mul_nonneg h1T_nn (hnu_nn b)
  rw [channelMutualInfo_eq_discreteKLDiv hp0_nn hW_nn,
    InformationTheory.discreteKLDiv_eq_sum, Fintype.sum_prod_type]
  dsimp only
  let mYB : V × Bool → ℝ := fun bf ↦ ∑ c' : U, p0 c' * jumpAugChannel ι nu T c' bf
  have hm_true : ∀ b : V, mYB (b, true) = (1 - Real.exp (-T)) * nu b := fun b ↦ by
    dsimp [mYB]
    simp_rw [jumpAugChannel_true, ← sum_mul, hp0_sum, one_mul]
  have hm_false : ∀ c : U, mYB (ι c, false) = p0 c * Real.exp (-T) := fun c ↦ by
    dsimp [mYB]
    rw [sum_eq_single c]
    · rw [jumpAugChannel_false, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    · intro c' _ hne
      have hne_ι : ι c ≠ ι c' := fun h ↦ hne (hι h).symm
      rw [jumpAugChannel_false, ite_eq_right_iff.mpr fun h ↦ absurd h hne_ι, mul_zero, mul_zero]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  rw [shannonEntropy_def, mul_neg, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have htrue_zero : ∀ b : V,
      p0 c * jumpAugChannel ι nu T c (b, true) *
        Real.log ((p0 c * jumpAugChannel ι nu T c (b, true)) / (p0 c * mYB (b, true))) = 0 := by
    intro b
    rw [jumpAugChannel_true, hm_true b]
    by_cases hz : p0 c * ((1 - Real.exp (-T)) * nu b) = 0
    · rw [hz, zero_div, Real.log_zero, mul_zero]
    · rw [div_self hz, Real.log_one, mul_zero]
  have hsum_b : (∑ b : V, ∑ flag : Bool,
      p0 c * jumpAugChannel ι nu T c (b, flag) *
        Real.log ((p0 c * jumpAugChannel ι nu T c (b, flag)) / (p0 c * mYB (b, flag)))) =
      ∑ b : V, p0 c * jumpAugChannel ι nu T c (b, false) *
        Real.log ((p0 c * jumpAugChannel ι nu T c (b, false)) / (p0 c * mYB (b, false))) := by
    refine sum_congr rfl fun b _ ↦ ?_
    rw [Fintype.sum_bool, htrue_zero b, zero_add]
  rw [hsum_b, sum_eq_single (ι c)]
  · rw [jumpAugChannel_false, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, hm_false c]
    rcases eq_or_lt_of_le (hp0_nn c) with hc0 | hc_pos
    · simp [← hc0]
    · have hprod_ne : p0 c * Real.exp (-T) ≠ 0 := (mul_pos hc_pos (Real.exp_pos (-T))).ne'
      have hdiv : (p0 c * Real.exp (-T)) / (p0 c * (p0 c * Real.exp (-T))) = (p0 c)⁻¹ := by
        field_simp [hc_pos.ne', hprod_ne]
      rw [hdiv, Real.log_inv]
      ring
  · intro b _ hb
    rw [jumpAugChannel_false, ite_eq_right_iff.mpr fun h ↦ absurd h hb,
      mul_zero, mul_zero, zero_div, Real.log_zero, mul_zero]
  · intro hc; exact absurd (Finset.mem_univ (ι c)) hc

/-- **Forward mixing KL bound for the uniform process (`appendix/proofs_main.tex`,
lines 33–65)**:
for any initial data distribution $q_0$ on $[S]^d$ and horizon $T \ge 0$,
$$\mathrm{KL}(q_T \| q_{\mathrm{noise}}) \le e^{-T} d \log S.$$ -/
theorem kl_uniform_forwardMarginal_le (S : ℕ) [NeZero S] {d : ℕ}
    {q0 : (Fin d → Fin S) → ℝ} (hq0_nn : ∀ x, 0 ≤ q0 x) (hq0_sum : ∑ x, q0 x = 1)
    {T : ℝ} (hT : 0 ≤ T) :
    InformationTheory.discreteKLDiv
        (forwardMarginal q0 (fun _ ↦ uniformTransition S T))
        (uniformNoiseDist d S) ≤
      Real.exp (-T) * (d : ℝ) * Real.log (S : ℝ) := by
  let P : Fin d → Matrix (Fin S) (Fin S) ℝ := fun _ ↦ uniformTransition S T
  let qT := forwardMarginal q0 P
  have hS_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne S))
  have hinv_pos : 0 < (S : ℝ)⁻¹ := inv_pos.mpr hS_pos
  have hqT_nn : ∀ x, 0 ≤ qT x :=
    forwardMarginal_nonneg hq0_nn (fun _ a b ↦ uniformTransition_nonneg S hT a b)
  have hnoise_eq : uniformNoiseDist d S = fun x : Fin d → Fin S ↦ ∏ _i : Fin d, (S : ℝ)⁻¹ := by
    ext x; exact uniformNoiseDist_eq_prod d S x
  rw [hnoise_eq, kl_eq_totalCorrelation_add_sum_coordKL hqT_nn (fun _ _ _ ↦ hinv_pos)]
  have hTC : totalCorrelation qT ≤
      ∑ i : Fin d, Real.exp (-T) * shannonEntropy (coordMarginal q0 i) := by
    refine (totalCorrelation_forwardMarginal_le_sum_coordMI hq0_nn hq0_sum
      (fun _ a b ↦ uniformTransition_nonneg S hT a b)
      (fun _ a ↦ sum_uniformTransition_row S T a)).trans ?_
    refine sum_le_sum fun i _ ↦ ?_
    have hqi_nn : ∀ c, 0 ≤ coordMarginal q0 i c := coordMarginal_nonneg hq0_nn i
    have hqi_sum : ∑ c, coordMarginal q0 i c = 1 := (sum_coordMarginal q0 i).trans hq0_sum
    have hPT_form : ∀ c b : Fin S,
        uniformTransition S T c b =
          Real.exp (-T) * (if b = id c then 1 else 0) +
            (1 - Real.exp (-T)) * uniformNu S T b := fun c b ↦ by
      rw [uniformTransition_apply, uniformNu_apply]
      by_cases hbc : c = b <;> simp [hbc, eq_comm]
    exact (channelMutualInfo_le_jumpAugChannel hT (fun _ ↦ hinv_pos.le) (sum_uniformNu S T)
      hqi_nn hqi_sum hPT_form).trans_eq
      (channelMutualInfo_jumpAugChannel_eq Function.injective_id hT (fun _ ↦ hinv_pos.le)
        hqi_nn hqi_sum)
  have hCoord : (∑ i : Fin d,
      InformationTheory.discreteKLDiv (coordMarginal qT i) (fun _ ↦ (S : ℝ)⁻¹)) ≤
      ∑ i : Fin d, Real.exp (-T) * (Real.log (S : ℝ) - shannonEntropy (coordMarginal q0 i)) := by
    refine sum_le_sum fun i _ ↦ ?_
    have hqi_nn : ∀ c, 0 ≤ coordMarginal q0 i c := coordMarginal_nonneg hq0_nn i
    have hqi_sum : ∑ c, coordMarginal q0 i c = 1 := (sum_coordMarginal q0 i).trans hq0_sum
    have hmarg : coordMarginal qT i =
        estTimeCondProb (coordMarginal q0 i) (uniformNu S T) T := by
      ext b
      rw [coordMarginal_forwardMarginal q0 (fun _ a ↦ sum_uniformTransition_row S T a) i b,
        estTimeCondProb_uniform_eq S T hqi_sum b]
    rw [hmarg]
    exact coordKL_uniform_noise_le S hqi_nn hqi_sum hT
  have hcancel : (∑ i : Fin d, Real.exp (-T) * shannonEntropy (coordMarginal q0 i)) +
      (∑ i : Fin d,
        Real.exp (-T) * (Real.log (S : ℝ) - shannonEntropy (coordMarginal q0 i))) =
      Real.exp (-T) * (d : ℝ) * Real.log (S : ℝ) := by
    rw [← sum_add_distrib]
    have hpt : ∀ i : Fin d,
        Real.exp (-T) * shannonEntropy (coordMarginal q0 i) +
          Real.exp (-T) * (Real.log (S : ℝ) - shannonEntropy (coordMarginal q0 i)) =
          Real.exp (-T) * Real.log (S : ℝ) := fun _ ↦ by ring
    simp_rw [hpt, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

/-- **Forward mixing KL bound for the remasking process (`appendix/proofs_main.tex`,
lines 28–65)**:
for any initial data distribution $q_0$ on $[S]^d$, remasking parameter $p_M \in [0, 1]$, and
horizon $T > 0$,
$$\mathrm{KL}(q_T \| q_{\mathrm{noise}}) \le e^{-T} d \log S.$$ -/
theorem kl_remask_forwardMarginal_le (S : ℕ) [NeZero S] {d : ℕ}
    {q0 : (Fin d → Fin S) → ℝ} (hq0_nn : ∀ x, 0 ≤ q0 x) (hq0_sum : ∑ x, q0 x = 1)
    {pM T : ℝ} (hp0 : 0 ≤ pM) (hp1 : pM ≤ 1) (hT : 0 < T) :
    InformationTheory.discreteKLDiv
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM T))
        (remaskNoiseDist d S pM T) ≤
      Real.exp (-T) * (d : ℝ) * Real.log (S : ℝ) := by
  let qLift := remaskLiftDist q0
  let P : Fin d → Matrix (RemaskState S) (RemaskState S) ℝ := fun _ ↦ remaskTransition S pM T
  let qT := forwardMarginal qLift P
  have hS_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne S))
  have hinv_pos : 0 < (S : ℝ)⁻¹ := inv_pos.mpr hS_pos
  have hnu_nn : ∀ b, 0 ≤ remaskNu S pM T b := remaskNu_nonneg_of_pos S hp0 hp1 hT
  have h1T_pos : 0 < 1 - Real.exp (-T) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hP_tok_nn : ∀ (c : Fin S) (b : RemaskState S),
      0 ≤ remaskTransition S pM T (.token c) b := fun c b ↦ by
    rw [remaskTransition_token_eq_nu S pM hT.ne' c b]
    refine add_nonneg (mul_nonneg ?_ (Real.exp_pos _).le) (mul_nonneg (hnu_nn b) h1T_pos.le)
    split_ifs <;> norm_num
  have hqT_nn : ∀ x, 0 ≤ qT x := fun x ↦ by
    dsimp [qT]
    rw [forwardMarginal_remaskLiftDist]
    exact sum_nonneg fun x0 _ ↦ mul_nonneg (hq0_nn x0)
      (prod_nonneg fun i _ ↦ hP_tok_nn (x0 i) (x i))
  have hlift_eq : ∀ i : Fin d,
      remaskTokenLift (coordMarginal q0 i) =
        fun x : RemaskState S ↦
          match x with
          | .token c => coordMarginal q0 i c
          | _ => 0 := fun i ↦ by
    ext x; cases x <;> simp
  have hmarg_lift : ∀ i : Fin d,
      coordMarginal qLift i = remaskTokenLift (coordMarginal q0 i) := by
    intro i
    ext b
    cases b with
    | token c =>
      rw [remaskTokenLift_token, coordMarginal_def, coordMarginal_def]
      let emb : ({j : Fin d // j ≠ i} → Fin S) → ({j : Fin d // j ≠ i} → RemaskState S) :=
        fun xMinus j ↦ .token (xMinus j)
      have hemb_inj : Function.Injective emb := fun x₁ x₂ h ↦
        funext fun j ↦ RemaskState.token.inj (congrFun h j)
      have hsub : (∑ yMinus : {j : Fin d // j ≠ i} → RemaskState S,
          qLift (insertCoord i yMinus (.token c))) =
          ∑ xMinus : {j : Fin d // j ≠ i} → Fin S,
            qLift (insertCoord i (emb xMinus) (.token c)) := by
        rw [← sum_image (f := fun yMinus ↦ qLift (insertCoord i yMinus (.token c)))
          (fun _ _ _ _ h ↦ hemb_inj h)]
        refine (sum_subset (subset_univ _) fun yMinus _ hnot ↦ ?_).symm
        by_cases hall : ∀ j : {j : Fin d // j ≠ i}, ∃ a : Fin S, yMinus j = .token a
        · exfalso; apply hnot
          choose xMinus hxMinus using hall
          exact mem_image.mpr ⟨xMinus, mem_univ _, funext fun j ↦ (hxMinus j).symm⟩
        · push Not at hall
          obtain ⟨j, hj⟩ := hall
          refine remaskLiftDist_of_exists_nonToken q0 j.1 fun a ↦ ?_
          rw [insertCoord_other i yMinus (.token c) j.2]
          exact hj a
      rw [hsub]
      refine sum_congr rfl fun xMinus _ ↦ ?_
      have hins : insertCoord i (emb xMinus) (.token c) =
          fun k ↦ RemaskState.token (insertCoord i xMinus c k) := by
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [emb, hk]
      dsimp [qLift]
      rw [hins, remaskLiftDist_token]
    | remask =>
      rw [remaskTokenLift_remask, coordMarginal_def]
      refine sum_eq_zero fun yMinus _ ↦
        remaskLiftDist_of_exists_nonToken q0 i fun a ↦ ?_
      rw [insertCoord_same]; rintro ⟨⟩
    | mask =>
      rw [remaskTokenLift_mask, coordMarginal_def]
      refine sum_eq_zero fun yMinus _ ↦
        remaskLiftDist_of_exists_nonToken q0 i fun a ↦ ?_
      rw [insertCoord_same]; rintro ⟨⟩
  have hmarg_qT : ∀ i : Fin d,
      coordMarginal qT i =
        estTimeCondProb (remaskTokenLift (coordMarginal q0 i)) (remaskNu S pM T) T := by
    intro i
    have hqi_sum : ∑ c, coordMarginal q0 i c = 1 := (sum_coordMarginal q0 i).trans hq0_sum
    ext b
    rw [coordMarginal_forwardMarginal qLift (fun _ a ↦ sum_remaskTransition_row S pM T a) i b,
      hmarg_lift i, sum_remaskState]
    simp only [remaskTokenLift_token, remaskTokenLift_remask, remaskTokenLift_mask, zero_mul,
      add_zero]
    rw [hlift_eq i]
    exact (estTimeCondProb_remask_eq S pM hT.ne' hqi_sum b).symm
  have hsupp_noise : ∀ (i : Fin d) (b : RemaskState S),
      coordMarginal qT i b ≠ 0 → 0 < remaskNoiseCoord S pM T b := by
    intro i b hne
    rw [hmarg_qT i] at hne
    cases b with
    | token c =>
      rw [remaskNoiseCoord_apply, remaskTokenLift_token]
      exact add_pos_of_pos_of_nonneg (mul_pos hinv_pos (Real.exp_pos (-T)))
        (mul_nonneg (hnu_nn (.token c)) h1T_pos.le)
    | remask =>
      have heq : remaskNoiseCoord S pM T .remask =
          estTimeCondProb (remaskTokenLift (coordMarginal q0 i)) (remaskNu S pM T) T .remask := by
        simp [remaskNoiseCoord_apply]
      rw [heq]
      have hnn := estTimeCondProb_nonneg hT.le
        (remaskTokenLift_nonneg (coordMarginal_nonneg hq0_nn i)) hnu_nn .remask
      exact lt_of_le_of_ne hnn (Ne.symm hne)
    | mask =>
      have heq : remaskNoiseCoord S pM T .mask =
          estTimeCondProb (remaskTokenLift (coordMarginal q0 i)) (remaskNu S pM T) T .mask := by
        simp [remaskNoiseCoord_apply]
      rw [heq]
      have hnn := estTimeCondProb_nonneg hT.le
        (remaskTokenLift_nonneg (coordMarginal_nonneg hq0_nn i)) hnu_nn .mask
      exact lt_of_le_of_ne hnn (Ne.symm hne)
  rw [remaskNoiseDist_def, kl_eq_totalCorrelation_add_sum_coordKL hqT_nn hsupp_noise]
  -- Bound TC(qT) via the effective Fin S → RemaskState S product channel P_eff
  let P_eff : Fin S → RemaskState S → ℝ :=
    fun c b ↦ remaskTransition S pM T (.token c) b
  have hP_eff_row : ∀ c : Fin S, ∑ b : RemaskState S, P_eff c b = 1 :=
    fun c ↦ sum_remaskTransition_row S pM T (.token c)
  have hTC : totalCorrelation qT ≤
      ∑ i : Fin d, Real.exp (-T) * shannonEntropy (coordMarginal q0 i) := by
    have hTC_le_MI : totalCorrelation qT ≤
        ∑ i : Fin d, channelMutualInfo (coordMarginal q0 i) P_eff := by
      let W : (Fin d → Fin S) → (Fin d → RemaskState S) → ℝ :=
        fun x0 y ↦ ∏ i : Fin d, P_eff (x0 i) (y i)
      have hW_nn : ∀ (x0 : Fin d → Fin S) (y : Fin d → RemaskState S), 0 ≤ W x0 y :=
        fun x0 y ↦ prod_nonneg fun i _ ↦ hP_tok_nn (x0 i) (y i)
      have hW_row : ∀ x0 : Fin d → Fin S, ∑ y : Fin d → RemaskState S, W x0 y = 1 := fun x0 ↦ by
        dsimp [W]
        rw [← Fintype.prod_sum (fun (i : Fin d) (b : RemaskState S) ↦ P_eff (x0 i) b)]
        exact prod_eq_one fun i _ ↦ hP_eff_row (x0 i)
      have hmi_nn : 0 ≤ channelMutualInfo q0 W :=
        channelMutualInfo_nonneg hq0_nn hq0_sum hW_nn hW_row
      rw [channelMutualInfo_def] at hmi_nn
      have hfm : (fun y : Fin d → RemaskState S ↦ ∑ x0 : Fin d → Fin S, q0 x0 * W x0 y) = qT := by
        ext y
        exact (forwardMarginal_remaskLiftDist q0 P y).symm
      rw [hfm] at hmi_nn
      have hcond_eq : channelCondEntropy q0 W =
          ∑ i : Fin d, channelCondEntropy (coordMarginal q0 i) P_eff := by
        rw [channelCondEntropy_def]
        have hprod_ent : ∀ x0 : Fin d → Fin S,
            shannonEntropy (W x0) =
              ∑ i : Fin d, shannonEntropy (P_eff (x0 i)) :=
          fun x0 ↦ shannonEntropy_prod_eq_sum
            (fun i b ↦ hP_tok_nn (x0 i) b) (fun i ↦ hP_eff_row (x0 i))
        simp_rw [hprod_ent, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [channelCondEntropy_def, sum_equivCoordSplit i, sum_comm]
        refine sum_congr rfl fun c _ ↦ ?_
        simp only [insertCoord_same, ← sum_mul, ← coordMarginal_def]
      have hmarg_ent : ∀ i : Fin d,
          coordEntropy qT i =
            shannonEntropy
              (fun b : RemaskState S ↦ ∑ c : Fin S, coordMarginal q0 i c * P_eff c b) :=
        fun i ↦ by
          have hqi_sum : ∑ c, coordMarginal q0 i c = 1 := (sum_coordMarginal q0 i).trans hq0_sum
          rw [coordEntropy_def, hmarg_qT i, hlift_eq i]
          congr 1; ext b
          exact estTimeCondProb_remask_eq S pM hT.ne' hqi_sum b
      rw [totalCorrelation_def]
      simp_rw [hmarg_ent, channelMutualInfo_def, sum_sub_distrib, ← hcond_eq]
      linarith
    refine hTC_le_MI.trans (sum_le_sum fun i _ ↦ ?_)
    have hqi_nn : ∀ c, 0 ≤ coordMarginal q0 i c := coordMarginal_nonneg hq0_nn i
    have hqi_sum : ∑ c, coordMarginal q0 i c = 1 := (sum_coordMarginal q0 i).trans hq0_sum
    have hPT_form : ∀ (c : Fin S) (b : RemaskState S),
        P_eff c b =
          Real.exp (-T) * (if b = RemaskState.token c then 1 else 0) +
            (1 - Real.exp (-T)) * remaskNu S pM T b := fun c b ↦ by
      dsimp [P_eff]
      rw [remaskTransition_token_eq_nu S pM hT.ne' c b]
      rcases eq_or_ne b (RemaskState.token c) with rfl | hbc
      · simp; ring
      · simp [hbc, Ne.symm hbc]; ring
    exact (channelMutualInfo_le_jumpAugChannel hT.le hnu_nn (sum_remaskNu S pM hT.ne')
      hqi_nn hqi_sum hPT_form).trans_eq
      (channelMutualInfo_jumpAugChannel_eq (fun _ _ ↦ RemaskState.token.inj) hT.le hnu_nn
        hqi_nn hqi_sum)
  have hCoord : (∑ i : Fin d,
      InformationTheory.discreteKLDiv (coordMarginal qT i) (remaskNoiseCoord S pM T)) ≤
      ∑ i : Fin d, Real.exp (-T) * (Real.log (S : ℝ) - shannonEntropy (coordMarginal q0 i)) := by
    refine sum_le_sum fun i _ ↦ ?_
    rw [hmarg_qT i]
    exact coordKL_remask_noise_le S
      (coordMarginal_nonneg hq0_nn i) ((sum_coordMarginal q0 i).trans hq0_sum) hp0 hp1 hT
  have hcancel : (∑ i : Fin d, Real.exp (-T) * shannonEntropy (coordMarginal q0 i)) +
      (∑ i : Fin d,
        Real.exp (-T) * (Real.log (S : ℝ) - shannonEntropy (coordMarginal q0 i))) =
      Real.exp (-T) * (d : ℝ) * Real.log (S : ℝ) := by
    rw [← sum_add_distrib]
    have hpt : ∀ _i : Fin d,
        Real.exp (-T) * shannonEntropy (coordMarginal q0 _i) +
          Real.exp (-T) * (Real.log (S : ℝ) - shannonEntropy (coordMarginal q0 _i)) =
          Real.exp (-T) * Real.log (S : ℝ) := fun _ ↦ by ring
    simp_rw [hpt, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

end ForwardMixingBounds

/-! ### 3. Explicit Adaptive Discretization Schedule (`adaptivePsi`, `adaptiveGrid`) -/

section AdaptiveGrid

/-- Piecewise exponential-linear schedule profile
$\psi_\delta(s) = \delta e^s$ for $s \le -\log \delta$ and
$\psi_\delta(s) = 1 + (s + \log \delta)$ for $s > -\log \delta$, which transitions smoothly ($C^1$)
from geometric spacing near $t = T - \delta$ to unit-scale linear spacing on $[0, T - 1]$. -/
def adaptivePsi (δ s : ℝ) : ℝ :=
  if s ≤ -Real.log δ then δ * Real.exp s else 1 + (s + Real.log δ)

/-- Definitional unfolding of `adaptivePsi`. -/
lemma adaptivePsi_def (δ s : ℝ) :
    adaptivePsi δ s = if s ≤ -Real.log δ then δ * Real.exp s else 1 + (s + Real.log δ) := by
  unfold adaptivePsi; rfl

@[simp, grind =]
lemma adaptivePsi_apply (δ s : ℝ) :
    adaptivePsi δ s = if s ≤ -Real.log δ then δ * Real.exp s else 1 + (s + Real.log δ) := by
  rw [adaptivePsi_def]

/-- Explicit $N$-step adaptive reverse-time discretization grid
$t_k = T - \psi_\delta\!\left(\frac{N - k}{N}(T - 1 - \log \delta)\right)$ for
$k \in \{0, \dots, N\}$ (`results.tex`, lines 9 and 20–25; `appendix/proofs_main.tex`, line 28). -/
def adaptiveGrid (T δ : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  T - adaptivePsi δ (((N - (k : ℕ) : ℕ) : ℝ) / (N : ℝ) * (T - 1 - Real.log δ))

/-- Definitional unfolding of `adaptiveGrid`. -/
lemma adaptiveGrid_def (T δ : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    adaptiveGrid T δ N k =
      T - adaptivePsi δ (((N - (k : ℕ) : ℕ) : ℝ) / (N : ℝ) * (T - 1 - Real.log δ)) := by
  unfold adaptiveGrid; rfl

@[simp, grind =]
lemma adaptiveGrid_apply (T δ : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    adaptiveGrid T δ N k =
      T - adaptivePsi δ (((N - (k : ℕ) : ℕ) : ℝ) / (N : ℝ) * (T - 1 - Real.log δ)) := by
  rw [adaptiveGrid_def]

/-- At $k = 0$, the adaptive discretization grid starts at $t_0 = 0$. -/
theorem adaptiveGrid_zero {T δ : ℝ} {N : ℕ} (hT : 1 ≤ T) (hδ0 : 0 < δ) (hN : 1 ≤ N) :
    adaptiveGrid T δ N 0 = 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [adaptiveGrid_apply, Fin.val_zero, Nat.sub_zero, div_self hN_ne, one_mul, adaptivePsi_apply]
  split_ifs with hle
  · have hT1 : T = 1 := by linarith
    subst hT1
    rw [sub_self, zero_sub, Real.exp_neg, Real.exp_log hδ0, mul_inv_cancel₀ hδ0.ne', sub_self]
  · ring

/-- At $k = N$, the adaptive discretization grid stops at the early-stopping time
$t_N = T - \delta$. -/
theorem adaptiveGrid_last (T : ℝ) {δ : ℝ} (N : ℕ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    adaptiveGrid T δ N (Fin.last N) = T - δ := by
  have hlog : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  have h0_le : (0 : ℝ) ≤ -Real.log δ := by linarith
  rw [adaptiveGrid_apply, Fin.val_last, Nat.sub_self, Nat.cast_zero, zero_div, zero_mul,
    adaptivePsi_apply, ite_eq_left_iff.mpr fun h ↦ absurd h0_le h, Real.exp_zero, mul_one]

private lemma strictMono_adaptivePsi {δ : ℝ} (hδ0 : 0 < δ) :
    StrictMono (adaptivePsi δ) := by
  intro s₁ s₂ hs
  simp only [adaptivePsi_apply]
  have hbreak : δ * Real.exp (-Real.log δ) = 1 := by
    rw [Real.exp_neg, Real.exp_log hδ0, mul_inv_cancel₀ hδ0.ne']
  split_ifs with h1 h2 h2
  · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hs) hδ0
  · have hle1 : δ * Real.exp s₁ ≤ 1 := by
      rw [← hbreak]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hδ0.le
    linarith
  · exfalso; linarith
  · linarith

/-- Strict monotonicity $t_0 < t_1 < \dots < t_N$ of `adaptiveGrid T δ N` for $T \ge 1$ and
$0 < \delta < 1$. -/
theorem strictMono_adaptiveGrid {T δ : ℝ} {N : ℕ}
    (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    StrictMono (adaptiveGrid T δ N) := by
  intro k₁ k₂ hk
  have hlog : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  have hL_pos : 0 < T - 1 - Real.log δ := by linarith
  have hk₂_le : (k₂ : ℕ) ≤ N := Nat.lt_succ_iff.mp k₂.2
  have hk₁₂ : (k₁ : ℕ) < (k₂ : ℕ) := hk
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_lt : ((N - (k₂ : ℕ) : ℕ) : ℝ) < ((N - (k₁ : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N - (k₂ : ℕ) < N - (k₁ : ℕ))
  have hs_lt :
      ((N - (k₂ : ℕ) : ℕ) : ℝ) / (N : ℝ) * (T - 1 - Real.log δ) <
        ((N - (k₁ : ℕ) : ℕ) : ℝ) / (N : ℝ) * (T - 1 - Real.log δ) :=
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hsub_lt hN_pos) hL_pos
  have hpsi_lt := strictMono_adaptivePsi hδ0 hs_lt
  rw [adaptiveGrid_apply, adaptiveGrid_apply]
  linarith

/-- **Adaptive grid step-size guarantee (`results.tex`, lines 9 and 20–25;
`appendix/proofs_main.tex`, line 28)**:
when $1 \le T$, $0 < \delta < 1$, and $N > 3 (T - 1 - \log \delta)$, setting
$$\kappa = \frac{3 (T - 1 - \log \delta)}{N} \in (0, 1)$$
ensures $t_{k+1} - t_k \le \kappa \min(1, T - t_{k+1})$ for every $k \in \{0, \dots, N - 1\}$. -/
theorem adaptiveGrid_step_le {T δ : ℝ} {N : ℕ}
    (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : 3 * (T - 1 - Real.log δ) < (N : ℝ)) :
    let κ := 3 * (T - 1 - Real.log δ) / (N : ℝ)
    0 < κ ∧ κ < 1 ∧
      ∀ k : Fin N,
        adaptiveGrid T δ N k.succ - adaptiveGrid T δ N k.castSucc ≤
          κ * min 1 (T - adaptiveGrid T δ N k.succ) := by
  intro κ
  set L := T - 1 - Real.log δ
  have hlog : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hN_pos : 0 < (N : ℝ) := by linarith
  have hκ_pos : 0 < κ := div_pos (by linarith) hN_pos
  have hκ_lt : κ < 1 := (div_lt_one hN_pos).mpr hN
  refine ⟨hκ_pos, hκ_lt, fun k ↦ ?_⟩
  let h := L / (N : ℝ)
  have hh_pos : 0 < h := div_pos hL_pos hN_pos
  have hh_lt : h < 1 / 3 := by
    dsimp [h]
    rw [div_lt_iff₀ hN_pos]
    linarith
  have hκ_eq : κ = 3 * h := by dsimp [κ, h]; ring
  let s₀ := ((N - (k.succ : ℕ) : ℕ) : ℝ) / (N : ℝ) * L
  let s₁ := ((N - (k.castSucc : ℕ) : ℕ) : ℝ) / (N : ℝ) * L
  have hs_diff : s₁ - s₀ = h := by
    have hnat : (N - (k.castSucc : ℕ) : ℕ) = (N - (k.succ : ℕ) : ℕ) + 1 := by
      have hk_lt : (k : ℕ) < N := k.2
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    dsimp only [s₁, s₀, h]
    rw [hnat, Nat.cast_add, Nat.cast_one]
    field_simp [hN_pos.ne']
    ring
  have hs₁_eq : s₁ = s₀ + h := by linarith
  rw [adaptiveGrid_apply, adaptiveGrid_apply]
  change (T - adaptivePsi δ s₀) - (T - adaptivePsi δ s₁) ≤
    κ * min 1 (T - (T - adaptivePsi δ s₀))
  have hsub1 : (T - adaptivePsi δ s₀) - (T - adaptivePsi δ s₁) =
      adaptivePsi δ s₁ - adaptivePsi δ s₀ := by ring
  have hsub2 : T - (T - adaptivePsi δ s₀) = adaptivePsi δ s₀ := by ring
  rw [hsub1, hsub2, hκ_eq]
  have hbreak : δ * Real.exp (-Real.log δ) = 1 := by
    rw [Real.exp_neg, Real.exp_log hδ0, mul_inv_cancel₀ hδ0.ne']
  by_cases hs₁_le : s₁ ≤ -Real.log δ
  · -- Case 1: both s₀ and s₁ lie in the exponential regime (≤ -log δ)
    have hs₀_le : s₀ ≤ -Real.log δ := by linarith
    have hpsi₀ : adaptivePsi δ s₀ = δ * Real.exp s₀ := by
      rw [adaptivePsi_apply, ite_eq_left_iff.mpr fun hn ↦ absurd hs₀_le hn]
    have hpsi₁ : adaptivePsi δ s₁ = δ * Real.exp s₁ := by
      rw [adaptivePsi_apply, ite_eq_left_iff.mpr fun hn ↦ absurd hs₁_le hn]
    have hpsi₀_le_one : adaptivePsi δ s₀ ≤ 1 := by
      rw [hpsi₀, ← hbreak]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs₀_le) hδ0.le
    rw [min_eq_right hpsi₀_le_one, hpsi₁, hpsi₀, hs₁_eq, Real.exp_add]
    have hexp_bound : Real.exp h - 1 ≤ 3 * h := by
      have h1 : 1 - h ≤ Real.exp (-h) := by linarith [Real.add_one_le_exp (-h)]
      have hprod : Real.exp h * Real.exp (-h) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h2 : (1 - h) * Real.exp h ≤ 1 := by nlinarith [Real.exp_pos h]
      nlinarith [Real.exp_pos h]
    have hpos₀ : 0 ≤ δ * Real.exp s₀ := mul_nonneg hδ0.le (Real.exp_pos _).le
    calc δ * (Real.exp s₀ * Real.exp h) - δ * Real.exp s₀
        = (Real.exp h - 1) * (δ * Real.exp s₀) := by ring
      _ ≤ (3 * h) * (δ * Real.exp s₀) := mul_le_mul_of_nonneg_right hexp_bound hpos₀
  · push Not at hs₁_le
    by_cases hs₀_le : s₀ ≤ -Real.log δ
    · -- Case 2: s₀ ≤ -log δ < s₁ straddles the transition point -log δ
      let h₁ := -Real.log δ - s₀
      let h₂ := s₁ - (-Real.log δ)
      have hh₁_nn : 0 ≤ h₁ := sub_nonneg.mpr hs₀_le
      have hh₂_pos : 0 < h₂ := sub_pos.mpr hs₁_le
      have hh₁₂ : h₁ + h₂ = h := by dsimp [h₁, h₂]; linarith
      have hh₁_lt : h₁ < 1 / 3 := by linarith
      have hpsi₀ : adaptivePsi δ s₀ = Real.exp (-h₁) := by
        rw [adaptivePsi_apply, ite_eq_left_iff.mpr fun hn ↦ absurd hs₀_le hn]
        have hs₀_eq : s₀ = -Real.log δ - h₁ := by dsimp [h₁]; ring
        rw [hs₀_eq, sub_eq_add_neg, Real.exp_add, ← mul_assoc, hbreak, one_mul]
      have hpsi₁ : adaptivePsi δ s₁ = 1 + h₂ := by
        rw [adaptivePsi_apply, ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_le.mpr hs₁_le)]
        dsimp [h₂]; ring
      have hpsi₀_le_one : adaptivePsi δ s₀ ≤ 1 := by
        rw [hpsi₀]; exact Real.exp_le_one_iff.mpr (by linarith)
      rw [min_eq_right hpsi₀_le_one, hpsi₁, hpsi₀]
      have hexp_ge : 1 - h₁ ≤ Real.exp (-h₁) := by linarith [Real.add_one_le_exp (-h₁)]
      nlinarith
    · -- Case 3: both s₀ and s₁ lie in the linear regime (> -log δ)
      have hpsi₀ : adaptivePsi δ s₀ = 1 + (s₀ + Real.log δ) := by
        rw [adaptivePsi_apply, ite_eq_right_iff.mpr fun hp ↦ absurd hp hs₀_le]
      have hpsi₁ : adaptivePsi δ s₁ = 1 + (s₁ + Real.log δ) := by
        rw [adaptivePsi_apply, ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_le.mpr hs₁_le)]
      have hone_le : 1 ≤ adaptivePsi δ s₀ := by
        rw [hpsi₀]; push Not at hs₀_le; linarith
      rw [min_eq_left hone_le, hpsi₁, hpsi₀]
      linarith

end AdaptiveGrid

end Papers.arxiv_2608_23554
