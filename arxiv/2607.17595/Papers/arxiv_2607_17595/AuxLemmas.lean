module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, "Concentration and
   Mean-Square Bounds for Contractive Stochastic Approximation: A Unified Elementary Approach",
   arXiv:2607.17595 (v1), https://arxiv.org/abs/2607.17595v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Auxiliary Lemmas, Iterates, and One-Step Lyapunov Drift for Contractive SA

Core recursion definitions, finite-dimensional norm-equivalence constants, elementary numerical
product and sum inequalities, the one-step Lyapunov drift inequality for the auxiliary iterates
$z_k = x_k - \xi_k$, and the second-moment bound for the averaged martingale-difference noise
sequence $\xi_k$ from Siddharth Chandak, *Concentration and Mean-Square Bounds for Contractive
Stochastic Approximation: A Unified Elementary Approach* (`arXiv:2607.17595v1`).

## Indexing convention for martingale-difference noise

In the paper's 1-indexed noise notation, the stochastic approximation recursion is written
$x_{k+1} = x_k + \beta_k (f(x_k) - x_k + M_{k+1})$ where $M_{k+1}$ is $\mathcal{F}_{k+1}$-measurable
and satisfies $\mathbb{E}[M_{k+1} \mid \mathcal{F}_k] = 0$. To align directly with
`MeasureTheory.IsMartingaleDifference M ℱ μ` (where `M k` is strongly `ℱ (k + 1)`-measurable and
satisfies `μ[M k | ℱ k] =ᵐ[μ] 0`), we index the noise sequence `M : ℕ → E` (or `M : ℕ → Ω → E`)
by the step index `k : ℕ`, so `M k` denotes the noise increment entering at step `k` (written
$M_{k+1}$ in the paper).

## Main declarations

* `Papers.arxiv_2607_17595.stepsize`: the decaying stepsize $\beta_k = \beta / (k + h)$.
* `Papers.arxiv_2607_17595.saIter`: the stochastic approximation iterate sequence $x_k$.
* `Papers.arxiv_2607_17595.xi`: the averaged noise sequence
  $\xi_{k+1} = (1 - \beta_k)\xi_k + \beta_k M_{k+1}$ with $\xi_0 = 0$, together with its unrolled
  weighted-sum representation `xi_eq_sum`.
* `Papers.arxiv_2607_17595.auxIter`: the auxiliary iterate sequence $z_k = x_k - \xi_k$.
* `Papers.arxiv_2607_17595.lemma_aux1`, `Papers.arxiv_2607_17595.lemma_aux2`,
  `Papers.arxiv_2607_17595.lemma_aux2_sq`: elementary product and weighted-sum decay bounds.
* `Papers.arxiv_2607_17595.normEquivEuclidean`, `Papers.arxiv_2607_17595.normEquivPi`,
  `Papers.arxiv_2607_17595.zeta1`, `Papers.arxiv_2607_17595.zeta2`: finite-dimensional
  norm-equivalence constants $\zeta_1(\|\cdot\|_c, d) = u_{2,c}^2 / \ell_{2,c}^2$ and
  $\zeta_2(\|\cdot\|_c, d) = u_{\infty,c}^2 / \ell_{\infty,c}^2$.
* `Papers.arxiv_2607_17595.lemma_drift_part_a`,
  `Papers.arxiv_2607_17595.lemma_drift_delta_norm_le`,
  `Papers.arxiv_2607_17595.lemma_drift_part_b`,
  `Papers.arxiv_2607_17595.lemma_drift_unrolled`: rearrangement of the SA recursion in terms of
  $z_k$ and the one-step and unrolled Lyapunov drift inequalities.
* `Papers.arxiv_2607_17595.lemma_xi_k_bound`: mean-square upper bound on
  $\mathbb{E}[\|\xi_k\|_c^2]$ via Euclidean norm equivalence and Hilbert-space
  martingale-difference orthogonality.

## Source correspondence

* Equation `\eqref{SA-iter}` and Section 2 problem formulation: `stepsize`, `saIter`, `xi`,
  `xi_eq_sum`, `auxIter`.
* Lemma `\label{lemma-drift}` (Section 3 and Appendix A.1): `lemma_drift_part_a`,
  `lemma_drift_delta_norm_le`, `lemma_drift_part_b`, `lemma_drift_unrolled`.
* Lemma `\label{lemma:xi_k_bound}` (Section 3.1 and Appendix A.2): `zeta1`, `lemma_xi_k_bound`.
* Lemma `\label{lemma:aux1}` (Appendix D): `lemma_aux1`, `lemma_aux1_of_le`.
* Lemma `\label{lemma:aux2}` (Appendix D): `lemma_aux2`, `lemma_aux2_sq`.

## Formalization Notes

None.
-/

public section

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2607_17595

/-! ### Stepsize sequence $\beta_k = \beta / (k + h)$ -/

/-- The decaying stepsize sequence $\beta_k = \beta / (k + h)$ at step $k \in \mathbb{N}$. -/
noncomputable def stepsize (β h : ℝ) (k : ℕ) : ℝ :=
  β / ((k : ℝ) + h)

/-- Definitional expansion of `stepsize`. -/
theorem stepsize_def (β h : ℝ) (k : ℕ) :
    stepsize β h k = β / ((k : ℝ) + h) := by rfl

/-- Evaluation formula for `stepsize β h k`. -/
@[simp, grind =] theorem stepsize_apply (β h : ℝ) (k : ℕ) :
    stepsize β h k = β / ((k : ℝ) + h) := by rfl

private lemma add_offset_pos {h : ℝ} (hh : 0 < h) (k : ℕ) : 0 < (k : ℝ) + h := by
  positivity

/-- For $\beta > 0$ and $h > 0$, the stepsize $\beta_k = \beta / (k + h)$ is strictly positive. -/
theorem stepsize_pos {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) (k : ℕ) :
    0 < stepsize β h k := by
  rw [stepsize_def]
  exact div_pos hβ (add_offset_pos hh k)

/-- For $\beta \ge 0$ and $h \ge 0$, the stepsize $\beta_k = \beta / (k + h)$ is nonnegative. -/
theorem stepsize_nonneg {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) (k : ℕ) :
    0 ≤ stepsize β h k := by
  rw [stepsize_def]
  positivity

/-- The stepsize sequence $k \mapsto \beta / (k + h)$ is antitone for $\beta \ge 0$ and $h > 0$. -/
theorem stepsize_antitone {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 < h) :
    Antitone (stepsize β h) := by
  intro i j hij
  rw [stepsize_def, stepsize_def]
  exact div_le_div_of_nonneg_left hβ (add_offset_pos hh i)
    (add_le_add_left (Nat.cast_le.mpr hij) h)

/-- Every stepsize $\beta_k$ is bounded above by the initial stepsize $\beta_0 = \beta / h$ when
$\beta \ge 0$ and $h > 0$. -/
theorem stepsize_le_stepsize_zero {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 < h) (k : ℕ) :
    stepsize β h k ≤ stepsize β h 0 :=
  stepsize_antitone hβ hh (Nat.zero_le k)

/-- If $h > 0$ and $c \beta \le h$, then $c \beta_k \le 1$ for all $k \ge 0$. -/
theorem stepsize_le_of_mul_le {β h c : ℝ} (hh : 0 < h) (hc : c * β ≤ h) (k : ℕ) :
    c * stepsize β h k ≤ 1 := by
  rw [stepsize_def, ← mul_div_assoc, div_le_one (add_offset_pos hh k)]
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

/-- If $\beta \ge 0$, $h > 0$, and $\beta \le c h$, then $\beta_k \le c$ for all $k \ge 0$. -/
theorem stepsize_le_of_le {β h c : ℝ} (hβ : 0 ≤ β) (hh : 0 < h)
    (hc : β ≤ c * h) (k : ℕ) :
    stepsize β h k ≤ c := by
  rw [stepsize_def, div_le_iff₀ (add_offset_pos hh k)]
  have hc_nonneg : 0 ≤ c := by
    by_contra hlt
    push Not at hlt
    have : c * h < 0 := mul_neg_of_neg_of_pos hlt hh
    linarith
  have hk : 0 ≤ c * (k : ℝ) := mul_nonneg hc_nonneg (Nat.cast_nonneg k)
  linarith

/-- If $h > 0$ and $\beta \le h$, then $\beta_k \le 1$ for all $k \ge 0$. -/
theorem stepsize_le_one {β h : ℝ} (hh : 0 < h) (hβh : β ≤ h) (k : ℕ) :
    stepsize β h k ≤ 1 := by
  simpa only [one_mul] using stepsize_le_of_mul_le (c := 1) hh (by linarith) k

/-- If $0 \le \beta$, $h > 0$, and $2 \beta \le h$, then $\beta_k \le 1 / 2$ for all $k \ge 0$. -/
theorem stepsize_le_half {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 < h) (hβh : 2 * β ≤ h) (k : ℕ) :
    stepsize β h k ≤ 1 / 2 :=
  stepsize_le_of_le hβ hh (by linarith) k

/-! ### Stochastic approximation recursion, averaged noise, and auxiliary iterates -/

/-- The stochastic approximation iterate sequence $x_k$ driven by operator $f : E \to E$, stepsize
parameters $(\beta, h)$, noise sequence $M : \mathbb{N} \to E$ (where `M k` represents the noise
increment $M_{k+1}$ entering at step $k$), and initial iterate $x_0$:
$x_0 = x_0$ and $x_{k+1} = x_k + \beta_k (f(x_k) - x_k + M_k)$. -/
noncomputable def saIter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (β h : ℝ) (M : ℕ → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 =>
      saIter f β h M x₀ k +
        stepsize β h k • (f (saIter f β h M x₀ k) - saIter f β h M x₀ k + M k)

/-- Definitional equation for `saIter` at step `0`. -/
@[simp, grind =] theorem saIter_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (β h : ℝ) (M : ℕ → E) (x₀ : E) :
    saIter f β h M x₀ 0 = x₀ := by rfl

/-- One-step recursion for `saIter` at step `k + 1`. -/
@[simp, grind =] theorem saIter_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (β h : ℝ) (M : ℕ → E) (x₀ : E) (k : ℕ) :
    saIter f β h M x₀ (k + 1) =
      saIter f β h M x₀ k +
        stepsize β h k • (f (saIter f β h M x₀ k) - saIter f β h M x₀ k + M k) := by rfl

/-- Definitional unfolding of `saIter` via `Nat.rec`. -/
theorem saIter_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (β h : ℝ) (M : ℕ → E) (x₀ : E) (k : ℕ) :
    saIter f β h M x₀ k =
      Nat.rec x₀ (fun i x ↦ x + stepsize β h i • (f x - x + M i)) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [saIter_succ, ih]

/-- The averaged noise sequence $\xi_k$ defined recursively by $\xi_0 = 0$ and
$\xi_{k+1} = (1 - \beta_k) \xi_k + \beta_k M_k$, where `M k` denotes the paper's $M_{k+1}$. -/
noncomputable def xi {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β h : ℝ) (M : ℕ → E) : ℕ → E
  | 0 => 0
  | k + 1 => (1 - stepsize β h k) • xi β h M k + stepsize β h k • M k

/-- At index `0`, the averaged noise sequence `xi` vanishes: $\xi_0 = 0$. -/
@[simp, grind =] theorem xi_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β h : ℝ) (M : ℕ → E) :
    xi β h M 0 = 0 := by rfl

/-- One-step recursion for the averaged noise sequence `xi` at step `k + 1`. -/
@[simp, grind =] theorem xi_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β h : ℝ) (M : ℕ → E) (k : ℕ) :
    xi β h M (k + 1) = (1 - stepsize β h k) • xi β h M k + stepsize β h k • M k := by rfl

/-- Definitional unfolding of `xi` via `Nat.rec`. -/
theorem xi_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β h : ℝ) (M : ℕ → E) (k : ℕ) :
    xi β h M k =
      Nat.rec 0 (fun i x ↦ (1 - stepsize β h i) • x + stepsize β h i • M i) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [xi_succ, ih]

/-- Deterministic weight $w_{k, i} = \beta_i \prod_{j = i + 1}^{k - 1} (1 - \beta_j)$ appearing in
the unrolled formula for $\xi_k$. -/
noncomputable def xiWeight (β h : ℝ) (k i : ℕ) : ℝ :=
  stepsize β h i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)

/-- Definitional expansion of `xiWeight`. -/
theorem xiWeight_def (β h : ℝ) (k i : ℕ) :
    xiWeight β h k i = stepsize β h i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) := by
  rfl

/-- At `i = k`, the product over `Finset.Ico (k + 1) k` is empty, so `xiWeight β h k k = β_k`. -/
@[simp, grind =] theorem xiWeight_self (β h : ℝ) (k : ℕ) :
    xiWeight β h k k = stepsize β h k := by
  simp [xiWeight_def]

/-- For `i < k`, advancing the horizon from `k` to `k + 1` multiplies `xiWeight β h k i` by
`1 - stepsize β h k`. -/
theorem xiWeight_succ_of_lt (β h : ℝ) {k i : ℕ} (hi : i < k) :
    xiWeight β h (k + 1) i = (1 - stepsize β h k) * xiWeight β h k i := by
  rw [xiWeight_def, xiWeight_def, Finset.prod_Ico_succ_top (Nat.succ_le_of_lt hi)]
  ring

/-- Unrolled closed-form formula for the averaged noise sequence:
$\xi_k = \sum_{i=0}^{k-1} \left(\beta_i \prod_{j=i+1}^{k-1} (1 - \beta_j)\right) M_i$. -/
theorem xi_eq_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β h : ℝ) (M : ℕ → E) (k : ℕ) :
    xi β h M k =
      ∑ i ∈ Finset.range k,
        (stepsize β h i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) • M i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [xi_succ, ih, Finset.sum_range_succ, Finset.smul_sum]
    simp only [Nat.lt_irrefl, not_false_eq_true, Finset.Ico_eq_empty, Finset.prod_empty, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt hi), smul_smul]
    congr 1
    ring

/-- Identification of the random averaged noise $\xi_k(\omega)$ with
`MeasureTheory.weightedNoiseSum` using deterministic weights `xiWeight β h k`. -/
theorem xi_eq_weightedNoiseSum {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (β h : ℝ) (M : ℕ → Ω → E) (k : ℕ) (ω : Ω) :
    xi β h (fun i ↦ M i ω) k =
      weightedNoiseSum (fun i _ ↦ xiWeight β h k i) M k ω := by
  rw [xi_eq_sum, weightedNoiseSum_def]
  rfl

/-- The auxiliary iterate sequence $z_k = x_k - \xi_k$. -/
noncomputable def auxIter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (β h : ℝ) (M : ℕ → E) (x₀ : E) (k : ℕ) : E :=
  saIter f β h M x₀ k - xi β h M k

/-- Definitional expansion of `auxIter` as `saIter - xi`. -/
theorem auxIter_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (β h : ℝ) (M : ℕ → E) (x₀ : E) (k : ℕ) :
    auxIter f β h M x₀ k = saIter f β h M x₀ k - xi β h M k := by rfl

/-- At step `0`, the auxiliary iterate equals the initial iterate: $z_0 = x_0$. -/
@[simp, grind =] theorem auxIter_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (β h : ℝ) (M : ℕ → E) (x₀ : E) :
    auxIter f β h M x₀ 0 = x₀ := by
  simp [auxIter_def]

/-- The difference $x_k - z_k$ equals the averaged noise $\xi_k$. -/
@[simp, grind =] theorem saIter_sub_auxIter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (β h : ℝ) (M : ℕ → E) (x₀ : E) (k : ℕ) :
    saIter f β h M x₀ k - auxIter f β h M x₀ k = xi β h M k := by
  rw [auxIter_def, sub_sub_cancel]

/-- Adding $\xi_k$ to the auxiliary iterate $z_k$ recovers the SA iterate $x_k$. -/
@[simp, grind =] theorem auxIter_add_xi {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (β h : ℝ) (M : ℕ → E) (x₀ : E) (k : ℕ) :
    auxIter f β h M x₀ k + xi β h M k = saIter f β h M x₀ k := by
  rw [auxIter_def, sub_add_cancel]

/-- Triangle inequality relating $\|x_k - x^*\|$ to $\|z_k - x^*\|$ and $\|\xi_k\|$. -/
theorem norm_saIter_sub_le {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (f : E → E) (β h : ℝ) (M : ℕ → E) (x₀ xStar : E) (k : ℕ) :
    ‖saIter f β h M x₀ k - xStar‖ ≤
      ‖auxIter f β h M x₀ k - xStar‖ + ‖xi β h M k‖ := by
  have hsplit : saIter f β h M x₀ k - xStar =
      (auxIter f β h M x₀ k - xStar) + xi β h M k := by
    rw [auxIter_def]; abel
  rw [hsplit]
  exact norm_add_le _ _

/-- Squared-norm Cauchy–Schwarz inequality
$\|x_k - x^*\|^2 \le 2 \|z_k - x^*\|^2 + 2 \|\xi_k\|^2$. -/
theorem norm_saIter_sub_sq_le {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (f : E → E) (β h : ℝ) (M : ℕ → E) (x₀ xStar : E) (k : ℕ) :
    ‖saIter f β h M x₀ k - xStar‖ ^ 2 ≤
      2 * ‖auxIter f β h M x₀ k - xStar‖ ^ 2 + 2 * ‖xi β h M k‖ ^ 2 := by
  have h1 := norm_saIter_sub_le f β h M x₀ xStar k
  have h0 : 0 ≤ ‖saIter f β h M x₀ k - xStar‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖auxIter f β h M x₀ k - xStar‖ - ‖xi β h M k‖)]

/-! ### Adaptedness and $L^2$ integrability of `saIter`, `xi`, and `auxIter` -/

/-- If `f` is continuous, `x₀` is strongly `ℱ 0`-measurable, and each `M k` is strongly
`ℱ (k + 1)`-measurable, then `saIter` is strongly adapted to `ℱ`. -/
theorem stronglyAdapted_saIter {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [AddCommGroup E] [ContinuousAdd E] [ContinuousSub E]
    [Module ℝ E] [ContinuousConstSMul ℝ E]
    {f : E → E} (hf : Continuous f) (β h : ℝ) {M : ℕ → Ω → E} {x₀ : Ω → E}
    {ℱ : Filtration ℕ mΩ} (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hM : ∀ k, StronglyMeasurable[ℱ (k + 1)] (M k)) :
    StronglyAdapted ℱ (fun k ω ↦ saIter f β h (fun i ↦ M i ω) (x₀ ω) k) := by
  intro k
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    change StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ saIter f β h (fun i ↦ M i ω) (x₀ ω) k +
        stepsize β h k • (f (saIter f β h (fun i ↦ M i ω) (x₀ ω) k) -
          saIter f β h (fun i ↦ M i ω) (x₀ ω) k + M k ω))
    have ih' : StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ saIter f β h (fun i ↦ M i ω) (x₀ ω) k) :=
      ih.mono (ℱ.mono (Nat.le_succ k))
    exact ih'.add (((hf.comp_stronglyMeasurable ih').sub ih').add (hM k) |>.const_smul _)

/-- If each `M k` is strongly `ℱ (k + 1)`-measurable, then `xi` is strongly adapted to `ℱ`. -/
theorem stronglyAdapted_xi {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [AddCommGroup E] [ContinuousAdd E]
    [Module ℝ E] [ContinuousConstSMul ℝ E]
    (β h : ℝ) {M : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ}
    (hM : ∀ k, StronglyMeasurable[ℱ (k + 1)] (M k)) :
    StronglyAdapted ℱ (fun k ω ↦ xi β h (fun i ↦ M i ω) k) := by
  intro k
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    change StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ (1 - stepsize β h k) • xi β h (fun i ↦ M i ω) k +
        stepsize β h k • M k ω)
    exact ((ih.mono (ℱ.mono (Nat.le_succ k))).const_smul _).add ((hM k).const_smul _)

/-- If `f` is continuous, `x₀` is strongly `ℱ 0`-measurable, and each `M k` is strongly
`ℱ (k + 1)`-measurable, then `auxIter` is strongly adapted to `ℱ`. -/
theorem stronglyAdapted_auxIter {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [AddCommGroup E] [ContinuousAdd E] [ContinuousSub E]
    [Module ℝ E] [ContinuousConstSMul ℝ E]
    {f : E → E} (hf : Continuous f) (β h : ℝ) {M : ℕ → Ω → E} {x₀ : Ω → E}
    {ℱ : Filtration ℕ mΩ} (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hM : ∀ k, StronglyMeasurable[ℱ (k + 1)] (M k)) :
    StronglyAdapted ℱ (fun k ω ↦ auxIter f β h (fun i ↦ M i ω) (x₀ ω) k) :=
  fun k ↦ (stronglyAdapted_saIter hf β h hx₀ hM k).sub (stronglyAdapted_xi β h hM k)

/-- On a finite measure space, composing a Lipschitz map `f : E → E` with an `L^p` random vector
`Y : Ω → E` preserves `MemLp`. -/
theorem memLp_comp_lipschitz {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f) {Y : Ω → E} {p : ℝ≥0∞}
    (hY : MemLp Y p μ) :
    MemLp (fun ω ↦ f (Y ω)) p μ := by
  have hsub : MemLp (fun ω ↦ f (Y ω) - f 0) p μ := by
    refine MemLp.mono' (hY.norm.const_mul (K : ℝ))
      ((hf.continuous.comp_aestronglyMeasurable hY.aestronglyMeasurable).sub
        aestronglyMeasurable_const)
      (ae_of_all _ fun ω ↦ ?_)
    simpa only [sub_zero] using hf.norm_sub_le (Y ω) 0
  have hadd := hsub.add (memLp_const (f 0))
  convert hadd using 1
  ext ω
  simp

/-- If `f` is Lipschitz, `x₀ ∈ L^2(μ)`, and `M k ∈ L^2(μ)` for all `k`, then every iterate
`saIter f β h M x₀ k` belongs to `L^2(μ)`. -/
theorem memLp_two_saIter {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f) (β h : ℝ)
    {M : ℕ → Ω → E} {x₀ : Ω → E} (hx₀ : MemLp x₀ 2 μ) (hM : ∀ k, MemLp (M k) 2 μ) (k : ℕ) :
    MemLp (fun ω ↦ saIter f β h (fun i ↦ M i ω) (x₀ ω) k) 2 μ := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    change MemLp (fun ω ↦ saIter f β h (fun i ↦ M i ω) (x₀ ω) k +
      stepsize β h k • (f (saIter f β h (fun i ↦ M i ω) (x₀ ω) k) -
        saIter f β h (fun i ↦ M i ω) (x₀ ω) k + M k ω)) 2 μ
    exact ih.add ((((memLp_comp_lipschitz hf ih).sub ih).add (hM k)).const_smul (stepsize β h k))

/-- If `M k ∈ L^2(μ)` for all `k`, then every averaged noise term `xi β h M k` belongs to
`L^2(μ)`. -/
theorem memLp_two_xi {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}
    (β h : ℝ) {M : ℕ → Ω → E} (hM : ∀ k, MemLp (M k) 2 μ) (k : ℕ) :
    MemLp (fun ω ↦ xi β h (fun i ↦ M i ω) k) 2 μ := by
  induction k with
  | zero => exact MemLp.zero
  | succ k ih =>
    change MemLp (fun ω ↦ (1 - stepsize β h k) • xi β h (fun i ↦ M i ω) k +
      stepsize β h k • M k ω) 2 μ
    exact (ih.const_smul (1 - stepsize β h k)).add ((hM k).const_smul (stepsize β h k))

/-- If `f` is Lipschitz, `x₀ ∈ L^2(μ)`, and `M k ∈ L^2(μ)` for all `k`, then every auxiliary
iterate `auxIter f β h M x₀ k` belongs to `L^2(μ)`. -/
theorem memLp_two_auxIter {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f) (β h : ℝ)
    {M : ℕ → Ω → E} {x₀ : Ω → E} (hx₀ : MemLp x₀ 2 μ) (hM : ∀ k, MemLp (M k) 2 μ) (k : ℕ) :
    MemLp (fun ω ↦ auxIter f β h (fun i ↦ M i ω) (x₀ ω) k) 2 μ :=
  (memLp_two_saIter hf β h hx₀ hM k).sub (memLp_two_xi β h hM k)

/-! ### Auxiliary numerical lemmas (`lemma_aux1` and `lemma_aux2`) -/

private lemma log_div_le_harmonic_sum {h : ℝ} (hh : 0 < h) (k : ℕ) :
    Real.log (((k : ℝ) + h) / h) ≤ ∑ i ∈ Finset.range k, (1 / ((i : ℝ) + h)) := by
  induction k with
  | zero => simp [div_self hh.ne']
  | succ k ih =>
    rw [Finset.sum_range_succ]
    let u : ℝ := (k : ℝ) + h
    have hu : 0 < u := add_offset_pos hh k
    have hu1 : 0 < 1 + 1 / u := by positivity
    have hsplit : (((k + 1 : ℕ) : ℝ) + h) / h = (1 + 1 / u) * (u / h) := by
      dsimp only [u]
      push_cast
      field_simp [hu.ne', hh.ne']
      ring
    rw [hsplit, Real.log_mul hu1.ne' (div_pos hu hh).ne']
    have hlog_step : Real.log (1 + 1 / u) ≤ 1 / u := by
      rw [Real.log_le_iff_le_exp hu1]
      linarith [Real.add_one_le_exp (1 / u)]
    dsimp only [u] at hlog_step ⊢
    linarith

/-- Product decay inequality for harmonic stepsizes: if $h > 0$, $\phi \ge 1$, and
$\phi / (i + h) \le 1$ for all $i < k$, then
$\prod_{i=0}^{k-1} (1 - \phi / (i + h)) \le h / (k + h)$. -/
theorem lemma_aux1 {φ h : ℝ} (hh : 0 < h) (hφ : 1 ≤ φ) (k : ℕ)
    (hle : ∀ i < k, φ / ((i : ℝ) + h) ≤ 1) :
    ∏ i ∈ Finset.range k, (1 - φ / ((i : ℝ) + h)) ≤ h / ((k : ℝ) + h) := by
  have hprod_exp :
      ∏ i ∈ Finset.range k, (1 - φ / ((i : ℝ) + h)) ≤
        ∏ i ∈ Finset.range k, Real.exp (-(1 / ((i : ℝ) + h))) := by
    gcongr with i hi
    · intro i hi
      linarith [hle i (Finset.mem_range.mp hi)]
    · have hi_pos : 0 < (i : ℝ) + h := add_offset_pos hh i
      have h1 : 1 / ((i : ℝ) + h) ≤ φ / ((i : ℝ) + h) :=
        div_le_div_of_nonneg_right hφ hi_pos.le
      have h2 : 1 - φ / ((i : ℝ) + h) ≤ Real.exp (-(φ / ((i : ℝ) + h))) := by
        linarith [Real.add_one_le_exp (-(φ / ((i : ℝ) + h)))]
      exact h2.trans (Real.exp_le_exp.mpr (by linarith))
  rw [← Real.exp_sum] at hprod_exp
  have hsum_neg :
      ∑ i ∈ Finset.range k, -(1 / ((i : ℝ) + h)) ≤ -Real.log (((k : ℝ) + h) / h) := by
    rw [Finset.sum_neg_distrib, neg_le_neg_iff]
    exact log_div_le_harmonic_sum hh k
  have hexp_log : Real.exp (-Real.log (((k : ℝ) + h) / h)) = h / ((k : ℝ) + h) := by
    have hkh : 0 < (k : ℝ) + h := add_offset_pos hh k
    rw [← Real.log_inv, inv_div, Real.exp_log (div_pos hh hkh)]
  exact hprod_exp.trans ((Real.exp_le_exp.mpr hsum_neg).trans_eq hexp_log)

/-- Specialization of `lemma_aux1` when $\phi \le h$, which automatically guarantees
$\phi / (i + h) \le 1$ for all $i \ge 0$. -/
theorem lemma_aux1_of_le {φ h : ℝ} (hh : 0 < h) (hφ : 1 ≤ φ) (hφh : φ ≤ h) (k : ℕ) :
    ∏ i ∈ Finset.range k, (1 - φ / ((i : ℝ) + h)) ≤ h / ((k : ℝ) + h) :=
  lemma_aux1 hh hφ k fun i _ ↦ stepsize_le_one hh hφh i

/-- Weighted-sum decay inequality for polynomial-step inputs: if $\phi > 0$, $h > 0$,
$\epsilon \ge 0$, $\mathfrak{e} > 1$, $2(\mathfrak{e} - 1) \le \phi$, and
$\phi / (i + h) \le 1$ for all $i < k$, then
$\sum_{i=0}^{k-1} \frac{\epsilon}{(i+h)^{\mathfrak{e}}}
  \prod_{j=i+1}^{k-1} \left(1 - \frac{\phi}{j+h}\right)
  \le 2 \frac{\epsilon / (k+h)^{\mathfrak{e}}}{\phi / (k+h)}$. -/
theorem lemma_aux2 {φ h ε e : ℝ} (hφ_pos : 0 < φ) (hh : 0 < h) (hε : 0 ≤ ε)
    (he : 1 < e) (hφe : 2 * (e - 1) ≤ φ) (k : ℕ)
    (hle : ∀ i < k, φ / ((i : ℝ) + h) ≤ 1) :
    ∑ i ∈ Finset.range k,
        (ε / ((i : ℝ) + h) ^ e) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ / ((j : ℝ) + h)) ≤
      2 * ((ε / ((k : ℝ) + h) ^ e) / (φ / ((k : ℝ) + h))) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add]
    have : 0 ≤ (ε / h ^ e) / (φ / h) :=
      div_nonneg (div_nonneg hε (Real.rpow_nonneg hh.le e)) (div_pos hφ_pos hh).le
    linarith
  | succ k ih =>
    have ih' := ih (fun i hi ↦ hle i (Nat.lt_succ_of_lt hi))
    let φ_k : ℝ := φ / ((k : ℝ) + h)
    let ε_k : ℝ := ε / ((k : ℝ) + h) ^ e
    let φ_succ : ℝ := φ / (((k + 1 : ℕ) : ℝ) + h)
    let ε_succ : ℝ := ε / (((k + 1 : ℕ) : ℝ) + h) ^ e
    have hrec :
        ∑ i ∈ Finset.range (k + 1),
            (ε / ((i : ℝ) + h) ^ e) *
              ∏ j ∈ Finset.Ico (i + 1) (k + 1), (1 - φ / ((j : ℝ) + h)) =
          (1 - φ_k) *
            (∑ i ∈ Finset.range k,
              (ε / ((i : ℝ) + h) ^ e) *
                ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ / ((j : ℝ) + h))) + ε_k := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.lt_irrefl, not_false_eq_true, Finset.Ico_eq_empty, Finset.prod_empty, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt hi)]
      dsimp only [φ_k]
      ring
    rw [hrec]
    have h1m : 0 ≤ 1 - φ_k := by
      dsimp only [φ_k]
      linarith [hle k (Nat.lt_succ_self k)]
    have hstep1 :
        (1 - φ_k) *
            (∑ i ∈ Finset.range k,
              (ε / ((i : ℝ) + h) ^ e) *
                ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ / ((j : ℝ) + h))) + ε_k ≤
          (1 - φ_k) * (2 * (ε_k / φ_k)) + ε_k :=
      add_le_add_left (mul_le_mul_of_nonneg_left ih' h1m) ε_k
    have hu : 0 < (k : ℝ) + h := add_offset_pos hh k
    have hφk_pos : 0 < φ_k := div_pos hφ_pos hu
    have hcancel : (1 - φ_k) * (2 * (ε_k / φ_k)) + ε_k = 2 * (ε_k / φ_k) - ε_k := by
      have : φ_k * (ε_k / φ_k) = ε_k := mul_div_cancel₀ ε_k hφk_pos.ne'
      linarith
    rw [hcancel] at hstep1
    suffices hdiff : 2 * (ε_k / φ_k) - ε_k ≤ 2 * (ε_succ / φ_succ) by
      exact hstep1.trans hdiff
    let u : ℝ := (k : ℝ) + h
    have hu_pos : 0 < u := hu
    have hu1_pos : 0 < u + 1 := by linarith
    have hcast : ((k + 1 : ℕ) : ℝ) + h = u + 1 := by
      dsimp only [u]; push_cast; ring
    have hratio_k : ε_k / φ_k = (ε / φ) * u ^ (-(e - 1)) := by
      dsimp only [ε_k, φ_k, u]
      have hpow : u ^ e = u ^ (e - 1) * u := by
        rw [← Real.rpow_add_one hu_pos.ne' (e - 1), sub_add_cancel]
      change (ε / u ^ e) / (φ / u) = (ε / φ) * u ^ (-(e - 1))
      rw [hpow, Real.rpow_neg hu_pos.le]
      field_simp [hu_pos.ne', hφ_pos.ne', (Real.rpow_pos_of_pos hu_pos (e - 1)).ne']
    have hratio_succ : ε_succ / φ_succ = (ε / φ) * (u + 1) ^ (-(e - 1)) := by
      dsimp only [ε_succ, φ_succ]
      rw [hcast]
      have hpow : (u + 1) ^ e = (u + 1) ^ (e - 1) * (u + 1) := by
        rw [← Real.rpow_add_one hu1_pos.ne' (e - 1), sub_add_cancel]
      rw [hpow, Real.rpow_neg hu1_pos.le]
      field_simp [hu1_pos.ne', hφ_pos.ne', (Real.rpow_pos_of_pos hu1_pos (e - 1)).ne']
    have hmul_u1 : (u + 1) ^ (-(e - 1)) = u ^ (-(e - 1)) * (1 + 1 / u) ^ (-(e - 1)) := by
      have : u + 1 = u * (1 + 1 / u) := by field_simp [hu_pos.ne']
      rw [this, Real.mul_rpow hu_pos.le (by positivity)]
    have hexp_bound : 1 - (e - 1) / u ≤ (1 + 1 / u) ^ (-(e - 1)) := by
      have h1 : 1 + 1 / u ≤ Real.exp (1 / u) := by
        linarith [Real.add_one_le_exp (1 / u)]
      have h2 : (Real.exp (1 / u)) ^ (-(e - 1)) ≤ (1 + 1 / u) ^ (-(e - 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      have h3 : (Real.exp (1 / u)) ^ (-(e - 1)) = Real.exp (-((e - 1) / u)) := by
        rw [← Real.exp_mul]
        congr 1
        ring
      have h4 : 1 - (e - 1) / u ≤ Real.exp (-((e - 1) / u)) := by
        linarith [Real.add_one_le_exp (-((e - 1) / u))]
      exact h4.trans (h3 ▸ h2)
    have hu_rpow_pos : 0 < u ^ (-(e - 1)) := Real.rpow_pos_of_pos hu_pos _
    have hstep2 :
        u ^ (-(e - 1)) - (e - 1) * u ^ (-e) ≤ (u + 1) ^ (-(e - 1)) := by
      have hprod : u ^ (-(e - 1)) * ((e - 1) / u) = (e - 1) * u ^ (-e) := by
        have : u ^ (-e) = u ^ (-(e - 1)) / u := by
          rw [show -e = -(e - 1) - 1 by ring, Real.rpow_sub_one hu_pos.ne']
        rw [this]
        ring
      have hmul := mul_le_mul_of_nonneg_left hexp_bound hu_rpow_pos.le
      rw [hmul_u1]
      linarith
    have hεk_eq : ε_k = ε * u ^ (-e) := by
      dsimp only [ε_k, u]
      rw [Real.rpow_neg hu_pos.le, div_eq_mul_inv]
    have h2 : 2 * (e - 1) / φ ≤ 1 := (div_le_one hφ_pos).mpr hφe
    have hεk_nonneg : 0 ≤ ε_k := div_nonneg hε (Real.rpow_nonneg hu_pos.le e)
    have hstep3 :
        2 * (ε_k / φ_k) - (2 * (e - 1) / φ) * ε_k ≤ 2 * (ε_succ / φ_succ) := by
      rw [hratio_k, hratio_succ, hεk_eq]
      have hmul := mul_le_mul_of_nonneg_left hstep2
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (div_nonneg hε hφ_pos.le))
      calc 2 * ((ε / φ) * u ^ (-(e - 1))) - (2 * (e - 1) / φ) * (ε * u ^ (-e))
          = 2 * (ε / φ) * (u ^ (-(e - 1)) - (e - 1) * u ^ (-e)) := by ring
        _ ≤ 2 * (ε / φ) * (u + 1) ^ (-(e - 1)) := hmul
        _ = 2 * ((ε / φ) * (u + 1) ^ (-(e - 1))) := by ring
    have hstep4 : (2 * (e - 1) / φ) * ε_k ≤ 1 * ε_k :=
      mul_le_mul_of_nonneg_right h2 hεk_nonneg
    linarith

/-- Specialization of `lemma_aux2` to quadratic stepsizes $\epsilon_i = \epsilon / (i + h)^2$
($\mathfrak{e} = 2$) under $2 \le \phi \le h$ and $h > 0$:
$\sum_{i=0}^{k-1} \frac{\epsilon}{(i+h)^2} \prod_{j=i+1}^{k-1} (1 - \frac{\phi}{j+h})
  \le \frac{2 \epsilon}{\phi (k + h)}$. -/
theorem lemma_aux2_sq {φ h ε : ℝ} (hh : 0 < h) (hε : 0 ≤ ε)
    (hφ : 2 ≤ φ) (hφh : φ ≤ h) (k : ℕ) :
    ∑ i ∈ Finset.range k,
        (ε / ((i : ℝ) + h) ^ 2) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ / ((j : ℝ) + h)) ≤
      2 * (ε / (φ * ((k : ℝ) + h))) := by
  have hφ_pos : 0 < φ := by linarith
  have h1 :
      ∑ i ∈ Finset.range k,
          (ε / ((i : ℝ) + h) ^ 2) *
            ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ / ((j : ℝ) + h)) =
        ∑ i ∈ Finset.range k,
          (ε / ((i : ℝ) + h) ^ (2 : ℝ)) *
            ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ / ((j : ℝ) + h)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_two]
  rw [h1]
  have h2 := lemma_aux2 (e := 2) hφ_pos hh hε (by norm_num) (by linarith) k
    (fun i _ ↦ stepsize_le_one hh hφh i)
  have hkh : 0 < (k : ℝ) + h := add_offset_pos hh k
  have h3 : 2 * ((ε / ((k : ℝ) + h) ^ (2 : ℝ)) / (φ / ((k : ℝ) + h))) =
      2 * (ε / (φ * ((k : ℝ) + h))) := by
    rw [Real.rpow_two]
    field_simp [hkh.ne', hφ_pos.ne']
  exact h3 ▸ h2

/-! ### Finite-dimensional norm-equivalence constants $\zeta_1$ and $\zeta_2$ -/

/-- Canonical continuous linear equivalence between a finite-dimensional real normed space `E` and
`EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`. -/
noncomputable def normEquivEuclidean (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  (LinearEquiv.ofFinrankEq E (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := Module.finrank ℝ E)).symm).toContinuousLinearEquiv

/-- Upper Euclidean norm-comparison constant $u_{2,c} = \max(\|e_2^{-1}\|, 1) \ge 1$. -/
noncomputable def u2Const (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ℝ :=
  max ‖(normEquivEuclidean E).symm.toContinuousLinearMap‖ 1

/-- Lower Euclidean norm-comparison constant $\ell_{2,c} = \max(\|e_2\|, 1)^{-1} > 0$. -/
noncomputable def l2Const (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ℝ :=
  (max ‖(normEquivEuclidean E).toContinuousLinearMap‖ 1)⁻¹

/-- The Euclidean norm-equivalence factor $\zeta_1(\|\cdot\|_c, d) = u_{2,c}^2 / \ell_{2,c}^2$. -/
noncomputable def zeta1 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ℝ :=
  u2Const E ^ 2 / l2Const E ^ 2

/-- Definitional expansion of `zeta1`. -/
theorem zeta1_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    zeta1 E = u2Const E ^ 2 / l2Const E ^ 2 := by rfl

/-- $1 \le u_{2,c}$. -/
theorem one_le_u2Const (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : 1 ≤ u2Const E :=
  le_max_right _ _

/-- $u_{2,c} > 0$. -/
theorem u2Const_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : 0 < u2Const E :=
  zero_lt_one.trans_le (one_le_u2Const E)

/-- $\ell_{2,c} > 0$. -/
theorem l2Const_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : 0 < l2Const E :=
  inv_pos.mpr (zero_lt_one.trans_le (le_max_right _ _))

/-- $\zeta_1(\|\cdot\|_c, d) \ge 1$. -/
theorem one_le_zeta1 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : 1 ≤ zeta1 E := by
  rw [zeta1_def, l2Const, inv_pow, div_inv_eq_mul]
  have h1 : 1 ≤ u2Const E ^ 2 := by nlinarith [one_le_u2Const E]
  have h2 : 1 ≤ max ‖(normEquivEuclidean E).toContinuousLinearMap‖ 1 ^ 2 := by
    have : (1 : ℝ) ≤ max ‖(normEquivEuclidean E).toContinuousLinearMap‖ 1 := le_max_right _ _
    nlinarith
  nlinarith

/-- $\zeta_1(\|\cdot\|_c, d) > 0$. -/
theorem zeta1_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : 0 < zeta1 E :=
  zero_lt_one.trans_le (one_le_zeta1 E)

/-- Lower Euclidean norm comparison: $\ell_{2,c} \|e_2(x)\|_2 \le \|x\|_c$. -/
theorem l2Const_mul_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E) :
    l2Const E * ‖normEquivEuclidean E x‖ ≤ ‖x‖ := by
  rw [l2Const, inv_mul_le_iff₀ (zero_lt_one.trans_le (le_max_right _ _))]
  calc ‖normEquivEuclidean E x‖
      ≤ ‖(normEquivEuclidean E).toContinuousLinearMap‖ * ‖x‖ :=
        (normEquivEuclidean E).toContinuousLinearMap.le_opNorm x
    _ ≤ max ‖(normEquivEuclidean E).toContinuousLinearMap‖ 1 * ‖x‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)

/-- Upper Euclidean norm comparison: $\|x\|_c \le u_{2,c} \|e_2(x)\|_2$. -/
theorem norm_le_u2Const_mul_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E) :
    ‖x‖ ≤ u2Const E * ‖normEquivEuclidean E x‖ := by
  calc ‖x‖
      = ‖(normEquivEuclidean E).symm (normEquivEuclidean E x)‖ := by
        rw [(normEquivEuclidean E).symm_apply_apply]
    _ ≤ ‖(normEquivEuclidean E).symm.toContinuousLinearMap‖ * ‖normEquivEuclidean E x‖ :=
        (normEquivEuclidean E).symm.toContinuousLinearMap.le_opNorm _
    _ ≤ u2Const E * ‖normEquivEuclidean E x‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

/-- Squared Euclidean norm upper bound: $\|e_2(x)\|_2^2 \le \ell_{2,c}^{-2} \|x\|_c^2$. -/
theorem norm_normEquivEuclidean_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E) :
    ‖normEquivEuclidean E x‖ ^ 2 ≤ (l2Const E)⁻¹ ^ 2 * ‖x‖ ^ 2 := by
  have hl : 0 < l2Const E := l2Const_pos E
  have h1 : ‖normEquivEuclidean E x‖ ≤ (l2Const E)⁻¹ * ‖x‖ := by
    rw [← div_eq_inv_mul, le_div_iff₀' hl]
    exact l2Const_mul_norm_le x
  nlinarith [norm_nonneg (normEquivEuclidean E x)]

/-- Squared norm upper bound via Euclidean norm: $\|x\|_c^2 \le u_{2,c}^2 \|e_2(x)\|_2^2$. -/
theorem norm_sq_le_u2Const_sq_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E) :
    ‖x‖ ^ 2 ≤ u2Const E ^ 2 * ‖normEquivEuclidean E x‖ ^ 2 := by
  have h1 := norm_le_u2Const_mul_norm x
  nlinarith [norm_nonneg x]

/-- Canonical continuous linear equivalence between a finite-dimensional real normed space `E` and
`(Fin (Module.finrank ℝ E) → ℝ)` equipped with the supremum ($\ell_\infty$) norm. -/
noncomputable def normEquivPi (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  (LinearEquiv.ofFinrankEq E (Fin (Module.finrank ℝ E) → ℝ)
    (Module.finrank_fin_fun ℝ).symm).toContinuousLinearEquiv

/-- Coordinate continuous linear functional $x \mapsto (e_\infty(x))_q$ for
$q \in \mathrm{Fin}(\mathrm{finrank}_{\mathbb{R}}(E))$. -/
noncomputable def coordCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj q).comp (normEquivPi E).toContinuousLinearMap

/-- Evaluation of `coordCLM E q x` as the $q$-th coordinate of `normEquivPi E x`. -/
@[simp, grind =] theorem coordCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q : Fin (Module.finrank ℝ E)) (x : E) :
    coordCLM E q x = normEquivPi E x q := by rfl

/-- Upper $\ell_\infty$ norm-comparison constant
$u_{\infty,c} = \max(\|e_\infty^{-1}\|, 1) \ge 1$. -/
noncomputable def uInfConst (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ℝ :=
  max ‖(normEquivPi E).symm.toContinuousLinearMap‖ 1

/-- Lower $\ell_\infty$ norm-comparison constant
$\ell_{\infty,c} = \max(\|e_\infty\|, 1)^{-1} > 0$. -/
noncomputable def lInfConst (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ℝ :=
  (max ‖(normEquivPi E).toContinuousLinearMap‖ 1)⁻¹

/-- The $\ell_\infty$ norm-equivalence factor
$\zeta_2(\|\cdot\|_c, d) = u_{\infty,c}^2 / \ell_{\infty,c}^2$. -/
noncomputable def zeta2 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ℝ :=
  uInfConst E ^ 2 / lInfConst E ^ 2

/-- Definitional expansion of `zeta2`. -/
theorem zeta2_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    zeta2 E = uInfConst E ^ 2 / lInfConst E ^ 2 := by rfl

/-- $1 \le u_{\infty,c}$. -/
theorem one_le_uInfConst (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : 1 ≤ uInfConst E :=
  le_max_right _ _

/-- $u_{\infty,c} > 0$. -/
theorem uInfConst_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : 0 < uInfConst E :=
  zero_lt_one.trans_le (one_le_uInfConst E)

/-- $\ell_{\infty,c} > 0$. -/
theorem lInfConst_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : 0 < lInfConst E :=
  inv_pos.mpr (zero_lt_one.trans_le (le_max_right _ _))

/-- $\zeta_2(\|\cdot\|_c, d) \ge 1$. -/
theorem one_le_zeta2 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : 1 ≤ zeta2 E := by
  rw [zeta2_def, lInfConst, inv_pow, div_inv_eq_mul]
  have h1 : 1 ≤ uInfConst E ^ 2 := by nlinarith [one_le_uInfConst E]
  have h2 : 1 ≤ max ‖(normEquivPi E).toContinuousLinearMap‖ 1 ^ 2 := by
    have : (1 : ℝ) ≤ max ‖(normEquivPi E).toContinuousLinearMap‖ 1 := le_max_right _ _
    nlinarith
  nlinarith

/-- $\zeta_2(\|\cdot\|_c, d) > 0$. -/
theorem zeta2_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : 0 < zeta2 E :=
  zero_lt_one.trans_le (one_le_zeta2 E)

/-- Lower $\ell_\infty$ norm comparison: $\ell_{\infty,c} \|e_\infty(x)\|_\infty \le \|x\|_c$. -/
theorem lInfConst_mul_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E) :
    lInfConst E * ‖normEquivPi E x‖ ≤ ‖x‖ := by
  rw [lInfConst, inv_mul_le_iff₀ (zero_lt_one.trans_le (le_max_right _ _))]
  calc ‖normEquivPi E x‖
      ≤ ‖(normEquivPi E).toContinuousLinearMap‖ * ‖x‖ :=
        (normEquivPi E).toContinuousLinearMap.le_opNorm x
    _ ≤ max ‖(normEquivPi E).toContinuousLinearMap‖ 1 * ‖x‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)

/-- Upper $\ell_\infty$ norm comparison: $\|x\|_c \le u_{\infty,c} \|e_\infty(x)\|_\infty$. -/
theorem norm_le_uInfConst_mul_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E) :
    ‖x‖ ≤ uInfConst E * ‖normEquivPi E x‖ := by
  calc ‖x‖
      = ‖(normEquivPi E).symm (normEquivPi E x)‖ := by
        rw [(normEquivPi E).symm_apply_apply]
    _ ≤ ‖(normEquivPi E).symm.toContinuousLinearMap‖ * ‖normEquivPi E x‖ :=
        (normEquivPi E).symm.toContinuousLinearMap.le_opNorm _
    _ ≤ uInfConst E * ‖normEquivPi E x‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

/-- Every coordinate functional `coordCLM E q` satisfies
$|e_\infty(x)_q| \le \ell_{\infty,c}^{-1} \|x\|_c$. -/
theorem abs_coordCLM_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q : Fin (Module.finrank ℝ E)) (x : E) :
    |coordCLM E q x| ≤ (lInfConst E)⁻¹ * ‖x‖ := by
  have hl : 0 < lInfConst E := lInfConst_pos E
  have h1 : |coordCLM E q x| ≤ ‖normEquivPi E x‖ := by
    simpa only [coordCLM_apply, Real.norm_eq_abs] using norm_le_pi_norm (normEquivPi E x) q
  have h2 : ‖normEquivPi E x‖ ≤ (lInfConst E)⁻¹ * ‖x‖ := by
    rw [← div_eq_inv_mul, le_div_iff₀' hl]
    exact lInfConst_mul_norm_le x
  exact h1.trans h2

/-- Squared coordinate upper bound:
$(e_\infty(x)_q)^2 \le \ell_{\infty,c}^{-2} \|x\|_c^2$. -/
theorem coordCLM_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q : Fin (Module.finrank ℝ E)) (x : E) :
    (coordCLM E q x) ^ 2 ≤ (lInfConst E)⁻¹ ^ 2 * ‖x‖ ^ 2 := by
  have h1 := abs_coordCLM_le q x
  have h2 : (coordCLM E q x) ^ 2 = |coordCLM E q x| ^ 2 := (sq_abs _).symm
  rw [h2]
  nlinarith [abs_nonneg (coordCLM E q x)]

/-- If $\|x\|_c^2 > R$ with $R \ge 0$, then at least one coordinate $q$ satisfies
$(e_\infty(x)_q)^2 > R / u_{\infty,c}^2$. -/
theorem exists_coordCLM_sq_gt_of_norm_sq_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : E} {R : ℝ} (hR : 0 ≤ R) (hx : R < ‖x‖ ^ 2) :
    ∃ q : Fin (Module.finrank ℝ E), R / uInfConst E ^ 2 < (coordCLM E q x) ^ 2 := by
  by_contra! hle
  have hu : 0 < uInfConst E := uInfConst_pos E
  have hpi : ‖normEquivPi E x‖ ≤ Real.sqrt (R / uInfConst E ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro q
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hle q)
  have hpi_sq : ‖normEquivPi E x‖ ^ 2 ≤ R / uInfConst E ^ 2 := by
    calc ‖normEquivPi E x‖ ^ 2
        ≤ Real.sqrt (R / uInfConst E ^ 2) ^ 2 := by
          nlinarith [norm_nonneg (normEquivPi E x)]
      _ = R / uInfConst E ^ 2 := Real.sq_sqrt (div_nonneg hR (sq_nonneg _))
  have hnorm_sq : ‖x‖ ^ 2 ≤ uInfConst E ^ 2 * ‖normEquivPi E x‖ ^ 2 := by
    have := norm_le_uInfConst_mul_norm x
    nlinarith [norm_nonneg x]
  have hle_R : ‖x‖ ^ 2 ≤ R := by
    calc ‖x‖ ^ 2
        ≤ uInfConst E ^ 2 * (R / uInfConst E ^ 2) :=
          hnorm_sq.trans (mul_le_mul_of_nonneg_left hpi_sq (sq_nonneg _))
      _ = R := mul_div_cancel₀ R (pow_ne_zero 2 hu.ne')
  linarith

/-! ### One-step Lyapunov drift inequality (`lemma_drift`) -/

/-- Rearrangement of the SA recursion in terms of the auxiliary iterates $z_k = x_k - \xi_k$:
$z_{k+1} = z_k + \beta_k (f(z_k) - z_k + (f(x_k) - f(z_k)))$. -/
theorem lemma_drift_part_a {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (β h : ℝ) (M : ℕ → E) (x₀ : E) (k : ℕ) :
    auxIter f β h M x₀ (k + 1) =
      auxIter f β h M x₀ k +
        stepsize β h k •
          (f (auxIter f β h M x₀ k) - auxIter f β h M x₀ k +
            (f (saIter f β h M x₀ k) - f (auxIter f β h M x₀ k))) := by
  simp only [auxIter_def, saIter_succ, xi_succ, sub_smul, one_smul, smul_add, smul_sub]
  abel

/-- Under `ContractingWith lam f`, the perturbation $\Delta_k = f(x_k) - f(z_k)$ in the auxiliary
recursion satisfies $\|\Delta_k\| \le \lambda \|\xi_k\|$. -/
theorem lemma_drift_delta_norm_le_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    (β h : ℝ) (M : ℕ → E) (x₀ : E) (k : ℕ) :
    ‖f (saIter f β h M x₀ k) - f (auxIter f β h M x₀ k)‖ ≤
      (lam : ℝ) * ‖xi β h M k‖ := by
  simpa only [saIter_sub_auxIter] using
    hlam.2.norm_sub_le (saIter f β h M x₀ k) (auxIter f β h M x₀ k)

/-- Under `ContractingWith lam f`, the perturbation $\Delta_k = f(x_k) - f(z_k)$ satisfies
$\|\Delta_k\| \le \|\xi_k\|$. -/
theorem lemma_drift_delta_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    (β h : ℝ) (M : ℕ → E) (x₀ : E) (k : ℕ) :
    ‖f (saIter f β h M x₀ k) - f (auxIter f β h M x₀ k)‖ ≤ ‖xi β h M k‖ := by
  have h1 := lemma_drift_delta_norm_le_mul hlam β h M x₀ k
  have hlam_le : (lam : ℝ) ≤ 1 := le_of_lt hlam.1
  calc ‖f (saIter f β h M x₀ k) - f (auxIter f β h M x₀ k)‖
      ≤ (lam : ℝ) * ‖xi β h M k‖ := h1
    _ ≤ 1 * ‖xi β h M k‖ := mul_le_mul_of_nonneg_right hlam_le (norm_nonneg _)
    _ = ‖xi β h M k‖ := one_mul _

/-- One-step norm contraction inequality for $z_k - x^*$: if $f(x^*) = x^*$ and
$0 \le \beta_k \le 1$, then
$\|z_{k+1} - x^*\| \le (1 - (1 - \lambda)\beta_k)\|z_k - x^*\| + \beta_k \|\xi_k\|$. -/
theorem lemma_drift_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    {xStar : E} (hfix : f xStar = xStar)
    (β h : ℝ) (M : ℕ → E) (x₀ : E) (k : ℕ)
    (hβ_nonneg : 0 ≤ stepsize β h k) (hβ_le_one : stepsize β h k ≤ 1) :
    ‖auxIter f β h M x₀ (k + 1) - xStar‖ ≤
      (1 - (1 - (lam : ℝ)) * stepsize β h k) * ‖auxIter f β h M x₀ k - xStar‖ +
        stepsize β h k * ‖xi β h M k‖ := by
  let z_k := auxIter f β h M x₀ k
  let β_k := stepsize β h k
  let Δ_k := f (saIter f β h M x₀ k) - f z_k
  have hsplit :
      auxIter f β h M x₀ (k + 1) - xStar =
        ((1 - β_k) • (z_k - xStar) + β_k • (f z_k - f xStar)) + β_k • Δ_k := by
    rw [lemma_drift_part_a]
    dsimp only [z_k, β_k, Δ_k]
    rw [hfix]
    simp only [sub_smul, one_smul, smul_add, smul_sub]
    abel
  rw [hsplit]
  have h1m : 0 ≤ 1 - β_k := by dsimp only [β_k]; linarith
  have hnorm1 : ‖(1 - β_k) • (z_k - xStar)‖ = (1 - β_k) * ‖z_k - xStar‖ := by
    rw [norm_smul, Real.norm_of_nonneg h1m]
  have hnorm2 : ‖β_k • (f z_k - f xStar)‖ ≤ β_k * ((lam : ℝ) * ‖z_k - xStar‖) := by
    rw [norm_smul, Real.norm_of_nonneg hβ_nonneg]
    exact mul_le_mul_of_nonneg_left (hlam.2.norm_sub_le z_k xStar) hβ_nonneg
  have hnorm3 : ‖β_k • Δ_k‖ ≤ β_k * ‖xi β h M k‖ := by
    rw [norm_smul, Real.norm_of_nonneg hβ_nonneg]
    exact mul_le_mul_of_nonneg_left (lemma_drift_delta_norm_le hlam β h M x₀ k) hβ_nonneg
  have htri1 := norm_add_le ((1 - β_k) • (z_k - xStar) + β_k • (f z_k - f xStar)) (β_k • Δ_k)
  have htri2 := norm_add_le ((1 - β_k) • (z_k - xStar)) (β_k • (f z_k - f xStar))
  dsimp only [z_k, β_k] at htri1 htri2 hnorm1 hnorm2 hnorm3
  linarith

/-- One-step squared Lyapunov drift inequality for the auxiliary iterates $z_k = x_k - \xi_k$:
if $f$ is $\lambda$-contractive with fixed point $x^*$ and $0 \le \beta_k \le 1 / 2$, then
$\|z_{k+1} - x^*\|^2 \le (1 - (1 - \lambda)\beta_k)\|z_k - x^*\|^2
  + \frac{3}{1 - \lambda} \beta_k \|\xi_k\|^2$. -/
theorem lemma_drift_part_b {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    {xStar : E} (hfix : f xStar = xStar)
    (β h : ℝ) (M : ℕ → E) (x₀ : E) (k : ℕ)
    (hβ_nonneg : 0 ≤ stepsize β h k) (hβ_le_half : stepsize β h k ≤ 1 / 2) :
    ‖auxIter f β h M x₀ (k + 1) - xStar‖ ^ 2 ≤
      (1 - (1 - (lam : ℝ)) * stepsize β h k) * ‖auxIter f β h M x₀ k - xStar‖ ^ 2 +
        3 / (1 - (lam : ℝ)) * stepsize β h k * ‖xi β h M k‖ ^ 2 := by
  let lam' : ℝ := 1 - (lam : ℝ)
  let β_k : ℝ := stepsize β h k
  let a : ℝ := ‖auxIter f β h M x₀ k - xStar‖
  let b : ℝ := ‖xi β h M k‖
  have hlam_lt : (lam : ℝ) < 1 := mod_cast hlam.1
  have hlam_nonneg : 0 ≤ (lam : ℝ) := lam.coe_nonneg
  have hlam'_pos : 0 < lam' := by dsimp only [lam']; linarith
  have hlam'_le_one : lam' ≤ 1 := by dsimp only [lam']; linarith
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have h1m_pos : 0 ≤ 1 - lam' * β_k := by
    have : lam' * β_k ≤ 1 * (1 / 2) :=
      mul_le_mul hlam'_le_one hβ_le_half hβ_nonneg zero_le_one
    linarith
  have h1m_le_one : 1 - lam' * β_k ≤ 1 := by
    have : 0 ≤ lam' * β_k := mul_nonneg hlam'_pos.le hβ_nonneg
    linarith
  have hnorm := lemma_drift_norm_le hlam hfix β h M x₀ k hβ_nonneg (by linarith)
  have hsq :
      ‖auxIter f β h M x₀ (k + 1) - xStar‖ ^ 2 ≤
        (1 - lam' * β_k) ^ 2 * a ^ 2 + b ^ 2 * β_k ^ 2 + 2 * (1 - lam' * β_k) * β_k * a * b := by
    have h0 : 0 ≤ ‖auxIter f β h M x₀ (k + 1) - xStar‖ := norm_nonneg _
    have h1 : ‖auxIter f β h M x₀ (k + 1) - xStar‖ ≤ (1 - lam' * β_k) * a + β_k * b := hnorm
    nlinarith
  have hterm1 : (1 - lam' * β_k) ^ 2 * a ^ 2 ≤ (1 - 3 / 2 * (lam' * β_k)) * a ^ 2 := by
    have : lam' * β_k ≤ 1 / 2 := by nlinarith
    have hcoeff : (1 - lam' * β_k) ^ 2 ≤ 1 - 3 / 2 * (lam' * β_k) := by nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg a)
  have hterm2 : b ^ 2 * β_k ^ 2 ≤ (1 / lam') * β_k * b ^ 2 := by
    have hβ1 : β_k ≤ 1 := by linarith
    have h1lam : 1 ≤ 1 / lam' := (one_le_div hlam'_pos).mpr hlam'_le_one
    have hβ_sq : β_k ^ 2 ≤ (1 / lam') * β_k := by
      calc β_k ^ 2 ≤ 1 * β_k := by nlinarith
        _ ≤ (1 / lam') * β_k := mul_le_mul_of_nonneg_right h1lam hβ_nonneg
    nlinarith [sq_nonneg b]
  have hterm3 :
      2 * (1 - lam' * β_k) * β_k * a * b ≤
        (lam' / 2) * β_k * a ^ 2 + (2 / lam') * β_k * b ^ 2 := by
    have hle1 : 2 * (1 - lam' * β_k) * β_k * a * b ≤ 2 * β_k * a * b := by
      have : 0 ≤ β_k * a * b := by positivity
      nlinarith
    have hamgm : 2 * a * b ≤ (lam' / 2) * a ^ 2 + (2 / lam') * b ^ 2 := by
      have hsq_nonneg : 0 ≤ ((lam' / 2) * a - b) ^ 2 := sq_nonneg _
      have hdiv := div_nonneg hsq_nonneg (half_pos hlam'_pos).le
      have hident :
          ((lam' / 2) * a - b) ^ 2 / (lam' / 2) =
            (lam' / 2) * a ^ 2 + (2 / lam') * b ^ 2 - 2 * a * b := by
        field_simp [hlam'_pos.ne']
        ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hamgm hβ_nonneg
    linarith
  calc ‖auxIter f β h M x₀ (k + 1) - xStar‖ ^ 2
      ≤ (1 - 3 / 2 * (lam' * β_k)) * a ^ 2 + (1 / lam') * β_k * b ^ 2 +
          ((lam' / 2) * β_k * a ^ 2 + (2 / lam') * β_k * b ^ 2) := by
        linarith
    _ = (1 - lam' * β_k) * a ^ 2 + 3 / lam' * β_k * b ^ 2 := by ring

/-- Unrolled Lyapunov drift inequality over $k$ steps: if $f$ is $\lambda$-contractive with fixed
point $x^*$ and $0 \le \beta_i \le 1 / 2$ for all $i < k$, then
$\|z_k - x^*\|^2 \le \|x_0 - x^*\|^2 \prod_{i=0}^{k-1} (1 - (1 - \lambda)\beta_i)
  + \frac{3}{1 - \lambda} \sum_{i=0}^{k-1} \beta_i \|\xi_i\|^2
    \prod_{j=i+1}^{k-1} (1 - (1 - \lambda)\beta_j)$. -/
theorem lemma_drift_unrolled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    {xStar : E} (hfix : f xStar = xStar)
    (β h : ℝ) (M : ℕ → E) (x₀ : E) (k : ℕ)
    (hβ_nonneg : ∀ i < k, 0 ≤ stepsize β h i)
    (hβ_le_half : ∀ i < k, stepsize β h i ≤ 1 / 2) :
    ‖auxIter f β h M x₀ k - xStar‖ ^ 2 ≤
      (∏ i ∈ Finset.range k, (1 - (1 - (lam : ℝ)) * stepsize β h i)) * ‖x₀ - xStar‖ ^ 2 +
        (3 / (1 - (lam : ℝ))) *
          ∑ i ∈ Finset.range k,
            (stepsize β h i * ‖xi β h M i‖ ^ 2) *
              ∏ j ∈ Finset.Ico (i + 1) k, (1 - (1 - (lam : ℝ)) * stepsize β h j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (fun i hi ↦ hβ_nonneg i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hβ_le_half i (Nat.lt_succ_of_lt hi))
    have hstep := lemma_drift_part_b hlam hfix β h M x₀ k
      (hβ_nonneg k (Nat.lt_succ_self k)) (hβ_le_half k (Nat.lt_succ_self k))
    let lam' : ℝ := 1 - (lam : ℝ)
    have hlam'_le_one : lam' ≤ 1 := by
      dsimp only [lam']; linarith [lam.coe_nonneg]
    have hlam_lt : (lam : ℝ) < 1 := mod_cast hlam.1
    have h1m_nonneg : 0 ≤ 1 - lam' * stepsize β h k := by
      have : lam' * stepsize β h k ≤ 1 * (1 / 2) :=
        mul_le_mul hlam'_le_one (hβ_le_half k (Nat.lt_succ_self k))
          (hβ_nonneg k (Nat.lt_succ_self k)) zero_le_one
      linarith
    have hprod_succ :
        (1 - lam' * stepsize β h k) *
            ((∏ i ∈ Finset.range k, (1 - lam' * stepsize β h i)) * ‖x₀ - xStar‖ ^ 2) =
          (∏ i ∈ Finset.range (k + 1), (1 - lam' * stepsize β h i)) * ‖x₀ - xStar‖ ^ 2 := by
      rw [Finset.prod_range_succ]
      ring
    have hsum_succ :
        (1 - lam' * stepsize β h k) *
            ((3 / lam') *
              ∑ i ∈ Finset.range k,
                (stepsize β h i * ‖xi β h M i‖ ^ 2) *
                  ∏ j ∈ Finset.Ico (i + 1) k, (1 - lam' * stepsize β h j)) +
          3 / lam' * stepsize β h k * ‖xi β h M k‖ ^ 2 =
          (3 / lam') *
            ∑ i ∈ Finset.range (k + 1),
              (stepsize β h i * ‖xi β h M i‖ ^ 2) *
                ∏ j ∈ Finset.Ico (i + 1) (k + 1), (1 - lam' * stepsize β h j) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.lt_irrefl, not_false_eq_true, Finset.Ico_eq_empty, Finset.prod_empty, mul_one]
      have hinner :
          (1 - lam' * stepsize β h k) *
              ∑ i ∈ Finset.range k,
                (stepsize β h i * ‖xi β h M i‖ ^ 2) *
                  ∏ j ∈ Finset.Ico (i + 1) k, (1 - lam' * stepsize β h j) =
            ∑ i ∈ Finset.range k,
              (stepsize β h i * ‖xi β h M i‖ ^ 2) *
                ∏ j ∈ Finset.Ico (i + 1) (k + 1), (1 - lam' * stepsize β h j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt hi)]
        ring
      rw [← hinner]
      ring
    have hmul := mul_le_mul_of_nonneg_left ih' h1m_nonneg
    dsimp only [lam'] at hstep hprod_succ hsum_succ ⊢
    linarith

/-! ### Mean-square bound on the averaged noise (`lemma_xi_k_bound`) -/

/-- Applying a continuous linear map `L : E →L[ℝ] F` between Banach spaces to a
martingale-difference sequence `M` preserves `MeasureTheory.IsMartingaleDifference`. -/
theorem isMartingaleDifference_comp_clm
    {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {M : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    (hM : IsMartingaleDifference M ℱ μ) (L : E →L[ℝ] F) :
    IsMartingaleDifference (fun k ω ↦ L (M k ω)) ℱ μ := by
  rw [isMartingaleDifference_iff]
  refine ⟨fun k ↦ L.continuous.comp_stronglyMeasurable (hM.stronglyMeasurable_succ k),
    fun k ↦ L.integrable_comp (hM.integrable k), fun k ↦ ?_⟩
  filter_upwards [(L.comp_condExp_comm (m := ℱ k) (hM.integrable k)).symm,
    hM.condExp_ae_eq_zero k] with ω hcomm hz
  change μ[L ∘ M k | ℱ k] ω = 0
  rw [hcomm]
  change L (μ[M k | ℱ k] ω) = 0
  rw [hz, Pi.zero_apply, map_zero]

/-- Applying a continuous linear map `L : E →L[ℝ] F` to an `L^p` random vector preserves `MemLp`. -/
theorem memLp_comp_clm
    {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Ω} (L : E →L[ℝ] F) {X : Ω → E} {p : ℝ≥0∞} (hX : MemLp X p μ) :
    MemLp (fun ω ↦ L (X ω)) p μ :=
  MemLp.mono' (hX.norm.const_mul ‖L‖)
    (L.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ L.le_opNorm (X ω))

/-- Second-moment upper bound for the averaged noise sequence $\xi_k$:
for any square-integrable martingale-difference sequence $M$ in a finite-dimensional real normed
space $E$, if $0 \le \beta_j \le 1$ for all $j < k$, then
$\mathbb{E}[\|\xi_k\|_c^2] \le \zeta_1(\|\cdot\|_c, d)
  \sum_{i=0}^{k-1} \mathbb{E}[\|M_i\|_c^2] \beta_i^2 \prod_{j=i+1}^{k-1} (1 - \beta_j)$. -/
theorem lemma_xi_k_bound
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ k, MemLp (M k) 2 μ)
    (β h : ℝ) (k : ℕ)
    (hβ_nonneg : ∀ j < k, 0 ≤ stepsize β h j)
    (hβ_le_one : ∀ j < k, stepsize β h j ≤ 1) :
    ∫ ω, ‖xi β h (fun i ↦ M i ω) k‖ ^ 2 ∂μ ≤
      zeta1 E *
        ∑ i ∈ Finset.range k,
          (∫ ω, ‖M i ω‖ ^ 2 ∂μ) * stepsize β h i ^ 2 *
            ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) := by
  let e₂ := normEquivEuclidean E
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have he₂_M : IsMartingaleDifference (fun i ω ↦ e₂ (M i ω)) ℱ μ :=
    isMartingaleDifference_comp_clm hM e₂.toContinuousLinearMap
  have he₂_L2 : ∀ i, MemLp (fun ω ↦ e₂ (M i ω)) 2 μ :=
    fun i ↦ memLp_comp_clm e₂.toContinuousLinearMap (hM_L2 i)
  have hw_adp : StronglyAdapted ℱ (fun i (_ : Ω) ↦ xiWeight β h k i) :=
    fun _ ↦ stronglyMeasurable_const
  have hw_L2 : ∀ i, MemLp (fun ω ↦ xiWeight β h k i • e₂ (M i ω)) 2 μ :=
    fun i ↦ (he₂_L2 i).const_smul (xiWeight β h k i)
  have hxi_map : ∀ ω,
      e₂ (xi β h (fun i ↦ M i ω) k) =
        weightedNoiseSum (fun i _ ↦ xiWeight β h k i) (fun i ω' ↦ e₂ (M i ω')) k ω := by
    intro ω
    rw [xi_eq_sum, weightedNoiseSum_def, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, xiWeight_def]
  have hxi_L2 : MemLp (fun ω ↦ xi β h (fun i ↦ M i ω) k) 2 μ := memLp_two_xi β h hM_L2 k
  have he₂_xi_L2 : MemLp (fun ω ↦ e₂ (xi β h (fun i ↦ M i ω) k)) 2 μ :=
    memLp_comp_clm e₂.toContinuousLinearMap hxi_L2
  have hstep1 :
      ∫ ω, ‖xi β h (fun i ↦ M i ω) k‖ ^ 2 ∂μ ≤
        u2Const E ^ 2 * ∫ ω, ‖e₂ (xi β h (fun i ↦ M i ω) k)‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hxi_L2.integrable_norm_pow (by norm_num))
      ((he₂_xi_L2.integrable_norm_pow (by norm_num)).const_mul (u2Const E ^ 2))
      (fun ω ↦ norm_sq_le_u2Const_sq_mul (xi β h (fun i ↦ M i ω) k))
  have hpyth := he₂_M.integral_norm_weightedNoiseSum_sq_eq hw_adp hw_L2 k
  have hstep2 :
      ∫ ω, ‖e₂ (xi β h (fun i ↦ M i ω) k)‖ ^ 2 ∂μ =
        ∑ i ∈ Finset.range k,
          xiWeight β h k i ^ 2 * ∫ ω, ‖e₂ (M i ω)‖ ^ 2 ∂μ := by
    simp_rw [hxi_map, hpyth, integral_const_mul]
  rw [hstep2] at hstep1
  have hprod_le_one : ∀ i < k,
      0 ≤ ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) ∧
        ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) ≤ 1 := by
    intro i _
    refine ⟨Finset.prod_nonneg fun j hj ↦ ?_, ?_⟩
    · linarith [hβ_le_one j (Finset.mem_Ico.mp hj).2]
    · calc ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)
          ≤ ∏ _j ∈ Finset.Ico (i + 1) k, (1 : ℝ) := by
            gcongr with j hj
            · intro j hj
              linarith [hβ_le_one j (Finset.mem_Ico.mp hj).2]
            · linarith [hβ_nonneg j (Finset.mem_Ico.mp hj).2]
        _ = 1 := Finset.prod_const_one
  have hsum_bound :
      ∑ i ∈ Finset.range k, xiWeight β h k i ^ 2 * ∫ ω, ‖e₂ (M i ω)‖ ^ 2 ∂μ ≤
        (l2Const E)⁻¹ ^ 2 *
          ∑ i ∈ Finset.range k,
            (∫ ω, ‖M i ω‖ ^ 2 ∂μ) * stepsize β h i ^ 2 *
              ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    obtain ⟨hP_nonneg, hP_le_one⟩ := hprod_le_one i hi
    have hxiW_sq :
        xiWeight β h k i ^ 2 ≤
          stepsize β h i ^ 2 * ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) := by
      rw [xiWeight_def, mul_pow, sq (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j))]
      have hP_sq :
          (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) *
              (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) ≤
            (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) * 1 :=
        mul_le_mul_of_nonneg_left hP_le_one hP_nonneg
      rw [mul_one] at hP_sq
      exact mul_le_mul_of_nonneg_left hP_sq (sq_nonneg _)
    have hint_le :
        ∫ ω, ‖e₂ (M i ω)‖ ^ 2 ∂μ ≤ (l2Const E)⁻¹ ^ 2 * ∫ ω, ‖M i ω‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono ((he₂_L2 i).integrable_norm_pow (by norm_num))
        (((hM_L2 i).integrable_norm_pow (by norm_num)).const_mul ((l2Const E)⁻¹ ^ 2))
        (fun ω ↦ norm_normEquivEuclidean_sq_le (M i ω))
    have hint_nonneg : 0 ≤ ∫ ω, ‖e₂ (M i ω)‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hprod_nonneg :
        0 ≤ stepsize β h i ^ 2 * ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) :=
      mul_nonneg (sq_nonneg _) hP_nonneg
    calc xiWeight β h k i ^ 2 * ∫ ω, ‖e₂ (M i ω)‖ ^ 2 ∂μ
        ≤ (stepsize β h i ^ 2 * ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) *
            ((l2Const E)⁻¹ ^ 2 * ∫ ω, ‖M i ω‖ ^ 2 ∂μ) :=
          mul_le_mul hxiW_sq hint_le hint_nonneg hprod_nonneg
      _ = (l2Const E)⁻¹ ^ 2 *
            ((∫ ω, ‖M i ω‖ ^ 2 ∂μ) * stepsize β h i ^ 2 *
              ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) := by
          ring
  calc ∫ ω, ‖xi β h (fun i ↦ M i ω) k‖ ^ 2 ∂μ
      ≤ u2Const E ^ 2 *
          ((l2Const E)⁻¹ ^ 2 *
            ∑ i ∈ Finset.range k,
              (∫ ω, ‖M i ω‖ ^ 2 ∂μ) * stepsize β h i ^ 2 *
                ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hsum_bound (sq_nonneg _))
    _ = zeta1 E *
          ∑ i ∈ Finset.range k,
            (∫ ω, ‖M i ω‖ ^ 2 ∂μ) * stepsize β h i ^ 2 *
              ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) := by
        rw [zeta1_def, inv_pow, div_eq_mul_inv, mul_assoc]

end Papers.arxiv_2607_17595
