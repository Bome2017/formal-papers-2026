module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Dent, Jared Tanner, "How Controlling
   the Variance can Improve Training Stability of Sparsely Activated DNNs and CNNs",
   arXiv:2602.05779 (v2), https://arxiv.org/abs/2602.05779. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Quantile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sparsity-Inducing Activations and Sparsity Thresholds

This module formalizes the foundational activation functions and Gaussian sparsity thresholds from
Sections 1–2, Appendix C, and Appendix G.2.1 of Emily Dent and Jared Tanner, *"How Controlling the
Variance can Improve Training Stability of Sparsely Activated DNNs and CNNs"*
(`arXiv:2602.05779v2`) under standard Lean axioms (reusing canonical
`NeuralNetwork.AffineLayer.eval` and `NeuralNetwork.multidimAct` from
`PaperLib.NumericalAnalysis.NeuralNetwork.Defs` for hidden-layer maps in
`JacobianSpectrum.lean`):

1. **Sparsity-inducing activation functions**:
   - The shifted and clipped rectified linear unit `crelu` ($\mathrm{CReLU}_{\tau,m}$), its
     $\min(\max(x-\tau,0),m)$ representation, dead-zone vanishing on $[-\tau,\tau]$, range bounds
     $[0,m]$, continuity, monotonicity, zero-set characterization, piecewise derivatives on
     $(-\infty,\tau)$, $(\tau,\tau+m)$, and $(\tau+m,\infty)$, and representative evaluations at
     $(\tau,m) = (1,1)$.
   - The clipped soft thresholding activation `cst` ($\mathrm{CST}_{\tau,m}$), its odd symmetry,
     dead-zone vanishing on $[-\tau,\tau]$, decomposition
     `cst τ m x = crelu τ m x - crelu τ m (-x)`, orthogonal square identity
     `(cst τ m x) ^ 2 = (crelu τ m x) ^ 2 + (crelu τ m (-x)) ^ 2`, continuity, zero-set
     characterization, and piecewise derivatives on $(-\tau,\tau)$, $(\tau,\tau+m)$,
     $(-(\tau+m),-\tau)$, and $|x| > \tau+m$.
2. **Standard Gaussian density bridges and sparsity thresholds**:
   - Explicit density evaluation, antiderivative $\mathrm{erf}(z/\sqrt{2})/2$, and interval
     integrals for canonical `ProbabilityTheory.gaussianPDFReal 0 1`.
   - Sparsity thresholds `creluSparsityThreshold` ($\hat{\tau} = \sqrt{q^*}\Phi^{-1}(s)$) using
     canonical `(ProbabilityTheory.gaussianReal 0 1).quantile` and `cstSparsityThreshold`
     ($\hat{\tau} = \sqrt{2q^*}\mathrm{erf}^{-1}(s)$), together with proofs that under
     $z \sim \mathcal{N}(0,1)$ (`ProbabilityTheory.gaussianReal 0 1`), the dead-zone probability
     of $\mathrm{CReLU}_{\hat{\tau},m}(\sqrt{q^*}z) = 0$ and
     $\mathrm{CST}_{\hat{\tau},m}(\sqrt{q^*}z) = 0$ equals $s$.

## Main declarations

* `Papers.arxiv_2602_05779.crelu`, `Papers.arxiv_2602_05779.crelu_eq_min_max`
* `Papers.arxiv_2602_05779.cst`, `Papers.arxiv_2602_05779.cst_eq_crelu_sub_crelu_neg`,
  `Papers.arxiv_2602_05779.cst_sq_eq_crelu_sq_add_crelu_neg_sq`
* `Papers.arxiv_2602_05779.creluSparsityThreshold`,
  `Papers.arxiv_2602_05779.gaussianReal_crelu_eq_zero`,
  `Papers.arxiv_2602_05779.cstSparsityThreshold`,
  `Papers.arxiv_2602_05779.gaussianReal_cst_eq_zero`

## Source correspondence

* Section 1 (`crelu_eq`), Appendix C (`app:var_map_cst`, `cst_eq`, `fig:cst_fig`): `crelu`,
  `crelu_eq_min_max`, `cst`, `cst_eq_crelu_sub_crelu_neg`, `cst_sq_eq_crelu_sq_add_crelu_neg_sq`,
  `crelu_one_one_eval`, `cst_one_one_eval`.
* Section 2 (sparsity threshold $\hat{\tau} = \sqrt{q^*}\Phi^{-1}(s)$):
  `creluSparsityThreshold`, `gaussianReal_crelu_eq_zero` (with `\eqref{hidden_layer}` formalized
  via `NeuralNetwork.AffineLayer.eval` and `NeuralNetwork.multidimAct` in `JacobianSpectrum.lean`).
* Appendix G.2.1 (`table_cst_dnn` text): `cstSparsityThreshold`, `erf_cstSparsityThreshold`,
  `gaussianReal_cst_eq_zero`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology NNReal

namespace Papers.arxiv_2602_05779

/-! ### Sparsity-inducing activations: $\mathrm{CReLU}_{\tau,m}$ and $\mathrm{CST}_{\tau,m}$ -/

/-- The shifted and clipped ReLU activation function $\mathrm{CReLU}_{\tau,m}(x)$, which vanishes
for $x < \tau$, increases linearly with unit slope on $[\tau, \tau + m]$, and saturates at $m$
for $x > \tau + m$. -/
def crelu (τ m x : ℝ) : ℝ :=
  if x < τ then 0 else if x ≤ τ + m then x - τ else m

/-- Unapplied defining equation for `crelu`. -/
theorem crelu_def (τ m : ℝ) :
    crelu τ m = fun x ↦ if x < τ then 0 else if x ≤ τ + m then x - τ else m := by
  rfl

/-- Pointwise piecewise formula for `crelu`. -/
theorem crelu_apply (τ m x : ℝ) :
    crelu τ m x = if x < τ then 0 else if x ≤ τ + m then x - τ else m := by
  rfl

/-- For $m \ge 0$, the shifted and clipped ReLU satisfies
$\mathrm{CReLU}_{\tau,m}(x) = \min(\max(x - \tau, 0), m)$. -/
theorem crelu_eq_min_max {τ m : ℝ} (hm : 0 ≤ m) (x : ℝ) :
    crelu τ m x = min (max (x - τ) 0) m := by
  rw [crelu_apply]
  split_ifs with h1 h2
  · rw [max_eq_right (by linarith), min_eq_left hm]
  · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  · rw [max_eq_left (by linarith), min_eq_right (by linarith)]

/-- On $(-\infty, \tau)$, $\mathrm{CReLU}_{\tau,m}$ evaluates to $0$. -/
@[simp]
theorem crelu_of_lt {τ m x : ℝ} (h : x < τ) : crelu τ m x = 0 := by
  rw [crelu_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

/-- On $(-\infty, \tau]$ with $m \ge 0$, $\mathrm{CReLU}_{\tau,m}$ evaluates to $0$. -/
theorem crelu_of_le {τ m x : ℝ} (hm : 0 ≤ m) (h : x ≤ τ) : crelu τ m x = 0 := by
  rw [crelu_eq_min_max hm, max_eq_right (by linarith), min_eq_left hm]

/-- For $m \ge 0$ and $|z| \le \tau$, $\mathrm{CReLU}_{\tau,m}(z) = 0$. -/
theorem crelu_eq_zero_of_abs_le {τ m z : ℝ} (hm : 0 ≤ m) (hz : |z| ≤ τ) :
    crelu τ m z = 0 :=
  crelu_of_le hm (le_of_abs_le hz)

/-- On the active interval $[\tau, \tau + m]$, $\mathrm{CReLU}_{\tau,m}(x) = x - \tau$. -/
theorem crelu_of_mem_Icc {τ m x : ℝ} (h1 : τ ≤ x) (h2 : x ≤ τ + m) :
    crelu τ m x = x - τ := by
  rw [crelu_apply, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr h1)),
    ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]

/-- Above $\tau + m$ (with $m \ge 0$), $\mathrm{CReLU}_{\tau,m}$ saturates at $m$. -/
@[simp]
theorem crelu_of_gt {τ m x : ℝ} (hm : 0 ≤ m) (h : τ + m < x) : crelu τ m x = m := by
  have h1 : ¬ x < τ := by linarith
  have h2 : ¬ x ≤ τ + m := not_le.mpr h
  rw [crelu_apply, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt h1),
    ite_eq_right_iff.mpr (fun hle ↦ absurd hle h2)]

/-- For $m \ge 0$, $\mathrm{CReLU}_{\tau,m}(x)$ is everywhere nonnegative. -/
theorem crelu_nonneg {τ m : ℝ} (hm : 0 ≤ m) (x : ℝ) : 0 ≤ crelu τ m x := by
  rw [crelu_eq_min_max hm]
  exact le_min (le_max_right _ _) hm

/-- For $m \ge 0$, $\mathrm{CReLU}_{\tau,m}(x)$ is bounded above by $m$. -/
theorem crelu_le {τ m : ℝ} (hm : 0 ≤ m) (x : ℝ) : crelu τ m x ≤ m := by
  rw [crelu_eq_min_max hm]
  exact min_le_right _ _

/-- For $m > 0$, $\mathrm{CReLU}_{\tau,m}(x) = 0$ if and only if $x \le \tau$. -/
theorem crelu_eq_zero_iff {τ m x : ℝ} (hm : 0 < m) : crelu τ m x = 0 ↔ x ≤ τ := by
  constructor
  · intro hx
    by_contra hlt
    push Not at hlt
    rcases le_or_gt x (τ + m) with hle | hgt
    · rw [crelu_of_mem_Icc hlt.le hle] at hx
      linarith
    · rw [crelu_of_gt hm.le hgt] at hx
      linarith
  · exact crelu_of_le hm.le

/-- For $m \ge 0$, $\mathrm{CReLU}_{\tau,m}$ is monotone on $\mathbb{R}$. -/
theorem monotone_crelu {τ m : ℝ} (hm : 0 ≤ m) : Monotone (crelu τ m) := by
  intro x y hxy
  rw [crelu_eq_min_max hm, crelu_eq_min_max hm]
  exact min_le_min_right m (max_le_max_right 0 (sub_le_sub_right hxy τ))

/-- For $m \ge 0$, $\mathrm{CReLU}_{\tau,m}$ is continuous on $\mathbb{R}$. -/
theorem continuous_crelu {τ m : ℝ} (hm : 0 ≤ m) : Continuous (crelu τ m) := by
  have h : crelu τ m = fun x ↦ min (max (x - τ) 0) m := funext (crelu_eq_min_max hm)
  rw [h]
  fun_prop

/-- Representative evaluations of $\mathrm{CReLU}_{1,1}$ across its dead, linear, and saturated
regions. -/
theorem crelu_one_one_eval :
    crelu 1 1 0 = 0 ∧ crelu 1 1 (3 / 2) = 1 / 2 ∧ crelu 1 1 3 = 1 := by
  refine ⟨crelu_of_lt (by norm_num), ?_, crelu_of_gt (by norm_num) (by norm_num)⟩
  rw [crelu_of_mem_Icc (by norm_num) (by norm_num)]
  norm_num

/-- Strictly below the threshold $\tau$, $\mathrm{CReLU}_{\tau,m}$ has derivative $0$. -/
theorem hasDerivAt_crelu_of_lt {τ m x : ℝ} (h : x < τ) : HasDerivAt (crelu τ m) 0 x := by
  refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds h] with y hy
  exact crelu_of_lt hy

/-- Strictly below the threshold $\tau$, `deriv (crelu τ m) x = 0`. -/
theorem deriv_crelu_of_lt {τ m x : ℝ} (h : x < τ) : deriv (crelu τ m) x = 0 :=
  (hasDerivAt_crelu_of_lt h).deriv

/-- On the open active interval $(\tau, \tau + m)$, $\mathrm{CReLU}_{\tau,m}$ has derivative $1$. -/
theorem hasDerivAt_crelu_of_mem_Ioo {τ m x : ℝ} (h1 : τ < x) (h2 : x < τ + m) :
    HasDerivAt (crelu τ m) 1 x := by
  refine ((hasDerivAt_id x).sub_const τ).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h1 h2] with y hy
  exact crelu_of_mem_Icc hy.1.le hy.2.le

/-- On the open active interval $(\tau, \tau + m)$, `deriv (crelu τ m) x = 1`. -/
theorem deriv_crelu_of_mem_Ioo {τ m x : ℝ} (h1 : τ < x) (h2 : x < τ + m) :
    deriv (crelu τ m) x = 1 :=
  (hasDerivAt_crelu_of_mem_Ioo h1 h2).deriv

/-- Strictly above $\tau + m$ (with $m \ge 0$), $\mathrm{CReLU}_{\tau,m}$ has derivative $0$. -/
theorem hasDerivAt_crelu_of_gt {τ m x : ℝ} (hm : 0 ≤ m) (h : τ + m < x) :
    HasDerivAt (crelu τ m) 0 x := by
  refine (hasDerivAt_const x m).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds h] with y hy
  exact crelu_of_gt hm hy

/-- Strictly above $\tau + m$ (with $m \ge 0$), `deriv (crelu τ m) x = 0`. -/
theorem deriv_crelu_of_gt {τ m x : ℝ} (hm : 0 ≤ m) (h : τ + m < x) :
    deriv (crelu τ m) x = 0 :=
  (hasDerivAt_crelu_of_gt hm h).deriv

/-- The clipped soft thresholding activation function $\mathrm{CST}_{\tau,m}(x)$, which vanishes
for $|x| < \tau$, equals $x - \mathrm{sign}(x)\tau$ for $\tau \le |x| \le \tau + m$, and saturates
at $\mathrm{sign}(x)m$ for $|x| > \tau + m$. -/
def cst (τ m x : ℝ) : ℝ :=
  if |x| < τ then 0 else if |x| ≤ τ + m then x - Real.sign x * τ else Real.sign x * m

/-- Unapplied defining equation for `cst`. -/
theorem cst_def (τ m : ℝ) :
    cst τ m = fun x ↦
      if |x| < τ then 0 else if |x| ≤ τ + m then x - Real.sign x * τ else Real.sign x * m := by
  rfl

/-- Pointwise piecewise formula for `cst`. -/
theorem cst_apply (τ m x : ℝ) :
    cst τ m x =
      if |x| < τ then 0 else if |x| ≤ τ + m then x - Real.sign x * τ else Real.sign x * m := by
  rfl

/-- Inside the dead zone $|x| < \tau$, $\mathrm{CST}_{\tau,m}(x) = 0$. -/
@[simp]
theorem cst_of_abs_lt {τ m x : ℝ} (h : |x| < τ) : cst τ m x = 0 := by
  rw [cst_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

/-- In the active zone $\tau \le |x| \le \tau + m$,
$\mathrm{CST}_{\tau,m}(x) = x - \mathrm{sign}(x)\tau$. -/
theorem cst_of_abs_mem_Icc {τ m x : ℝ} (h1 : τ ≤ |x|) (h2 : |x| ≤ τ + m) :
    cst τ m x = x - Real.sign x * τ := by
  rw [cst_apply, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr h1)),
    ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]

/-- In the saturation zone $|x| > \tau + m$ (with $m \ge 0$),
$\mathrm{CST}_{\tau,m}(x) = \mathrm{sign}(x)m$. -/
@[simp]
theorem cst_of_abs_gt {τ m x : ℝ} (hm : 0 ≤ m) (h : τ + m < |x|) :
    cst τ m x = Real.sign x * m := by
  have h1 : ¬ |x| < τ := by linarith
  have h2 : ¬ |x| ≤ τ + m := not_le.mpr h
  rw [cst_apply, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt h1),
    ite_eq_right_iff.mpr (fun hle ↦ absurd hle h2)]

/-- The clipped soft thresholding activation $\mathrm{CST}_{\tau,m}$ is an odd function. -/
@[simp]
theorem cst_neg (τ m x : ℝ) : cst τ m (-x) = -cst τ m x := by
  simp only [cst_apply, abs_neg, Real.sign_neg]
  split_ifs <;> ring

/-- For $\tau \ge 0$ and $m \ge 0$, $\mathrm{CST}_{\tau,m}$ decomposes into two copies of
$\mathrm{CReLU}_{\tau,m}$ via
$\mathrm{CST}_{\tau,m}(x) = \mathrm{CReLU}_{\tau,m}(x) - \mathrm{CReLU}_{\tau,m}(-x)$. -/
theorem cst_eq_crelu_sub_crelu_neg {τ m : ℝ} (hτ : 0 ≤ τ) (hm : 0 ≤ m) (x : ℝ) :
    cst τ m x = crelu τ m x - crelu τ m (-x) := by
  obtain hx | rfl | hx := lt_trichotomy x 0
  · rw [cst_apply, abs_of_neg hx, Real.sign_of_neg hx, crelu_of_lt (hx.trans_le hτ), crelu_apply]
    split_ifs <;> ring
  · rw [neg_zero, sub_self, cst_apply, abs_zero, Real.sign_zero]
    split_ifs with h1 h2
    · rfl
    · ring
    · linarith
  · rw [cst_apply, abs_of_pos hx, Real.sign_of_pos hx,
      crelu_of_lt (by linarith : -x < τ), crelu_apply]
    split_ifs <;> ring

/-- For $\tau \ge 0$ and $m \ge 0$, $\mathrm{CST}_{\tau,m}(z) = 0$ throughout $|z| \le \tau$. -/
theorem cst_eq_zero_of_abs_le {τ m z : ℝ} (hτ : 0 ≤ τ) (hm : 0 ≤ m) (hz : |z| ≤ τ) :
    cst τ m z = 0 := by
  rw [cst_eq_crelu_sub_crelu_neg hτ hm, crelu_of_le hm (le_of_abs_le hz),
    crelu_of_le hm (neg_le.mp (neg_le_of_abs_le hz)), sub_self]

/-- For $\tau \ge 0$ and $m > 0$, $\mathrm{CST}_{\tau,m}(x) = 0$ if and only if $|x| \le \tau$. -/
theorem cst_eq_zero_iff {τ m x : ℝ} (hτ : 0 ≤ τ) (hm : 0 < m) :
    cst τ m x = 0 ↔ |x| ≤ τ := by
  constructor
  · intro hx
    rw [cst_eq_crelu_sub_crelu_neg hτ hm.le] at hx
    have heq : crelu τ m x = crelu τ m (-x) := sub_eq_zero.mp hx
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have hpos : crelu τ m x = 0 := crelu_of_lt (by linarith)
      have hneg_zero : crelu τ m (-x) = 0 := by linarith
      have hle := (crelu_eq_zero_iff hm).mp hneg_zero
      linarith
    · by_contra hgt
      push Not at hgt
      have hneg : crelu τ m (-x) = 0 := crelu_of_lt (by linarith)
      have hpos_zero : crelu τ m x = 0 := by linarith
      have hle := (crelu_eq_zero_iff hm).mp hpos_zero
      linarith
  · exact cst_eq_zero_of_abs_le hτ hm.le

/-- For $\tau \ge 0$ and $m \ge 0$, the positive and negative branches of $\mathrm{CST}_{\tau,m}$
have disjoint support, so
$\mathrm{CST}_{\tau,m}(x)^2 = \mathrm{CReLU}_{\tau,m}(x)^2 + \mathrm{CReLU}_{\tau,m}(-x)^2$. -/
theorem cst_sq_eq_crelu_sq_add_crelu_neg_sq {τ m : ℝ} (hτ : 0 ≤ τ) (hm : 0 ≤ m) (x : ℝ) :
    (cst τ m x) ^ 2 = (crelu τ m x) ^ 2 + (crelu τ m (-x)) ^ 2 := by
  rw [cst_eq_crelu_sub_crelu_neg hτ hm]
  obtain hx | hx := lt_or_ge x 0
  · rw [crelu_of_lt (hx.trans_le hτ)]
    ring
  · rw [crelu_of_le hm (by linarith : -x ≤ τ)]
    ring

/-- For $\tau \ge 0$ and $m \ge 0$, $|\mathrm{CST}_{\tau,m}(x)| \le m$. -/
theorem abs_cst_le {τ m : ℝ} (hτ : 0 ≤ τ) (hm : 0 ≤ m) (x : ℝ) : |cst τ m x| ≤ m := by
  rw [cst_eq_crelu_sub_crelu_neg hτ hm]
  obtain hx | hx := lt_or_ge x 0
  · rw [crelu_of_lt (hx.trans_le hτ), zero_sub, abs_neg, abs_of_nonneg (crelu_nonneg hm (-x))]
    exact crelu_le hm (-x)
  · rw [crelu_of_le hm (by linarith : -x ≤ τ), sub_zero, abs_of_nonneg (crelu_nonneg hm x)]
    exact crelu_le hm x

/-- For $\tau \ge 0$ and $m \ge 0$, $\mathrm{CST}_{\tau,m}$ is continuous on $\mathbb{R}$. -/
theorem continuous_cst {τ m : ℝ} (hτ : 0 ≤ τ) (hm : 0 ≤ m) : Continuous (cst τ m) := by
  have h : cst τ m = fun x ↦ crelu τ m x - crelu τ m (-x) :=
    funext (cst_eq_crelu_sub_crelu_neg hτ hm)
  rw [h]
  exact (continuous_crelu hm).sub ((continuous_crelu hm).comp continuous_neg)

/-- Representative evaluations of $\mathrm{CST}_{1,1}$ across its dead, active, and saturated
regions. -/
theorem cst_one_one_eval :
    cst 1 1 0 = 0 ∧ cst 1 1 (3 / 2) = 1 / 2 ∧ cst 1 1 (-3 / 2) = -1 / 2 ∧
      cst 1 1 3 = 1 ∧ cst 1 1 (-3) = -1 := by
  have h1 : cst 1 1 (3 / 2) = 1 / 2 := by
    rw [cst_eq_crelu_sub_crelu_neg (by norm_num) (by norm_num),
      crelu_of_mem_Icc (by norm_num) (by norm_num), crelu_of_lt (by norm_num)]
    norm_num
  have h2 : cst 1 1 3 = 1 := by
    rw [cst_eq_crelu_sub_crelu_neg (by norm_num) (by norm_num),
      crelu_of_gt (by norm_num) (by norm_num), crelu_of_lt (by norm_num)]
    norm_num
  refine ⟨cst_of_abs_lt (by norm_num), h1, ?_, h2, ?_⟩
  · rw [show (-3 / 2 : ℝ) = -(3 / 2) by ring, cst_neg, h1]
    ring
  · rw [cst_neg, h2]

/-- Inside the open dead zone $|x| < \tau$, $\mathrm{CST}_{\tau,m}$ has derivative $0$. -/
theorem hasDerivAt_cst_of_abs_lt {τ m x : ℝ} (h : |x| < τ) : HasDerivAt (cst τ m) 0 x := by
  rw [abs_lt] at h
  refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h.1 h.2] with y hy
  exact cst_of_abs_lt (abs_lt.mpr hy)

/-- Inside the open dead zone $|x| < \tau$, `deriv (cst τ m) x = 0`. -/
theorem deriv_cst_of_abs_lt {τ m x : ℝ} (h : |x| < τ) : deriv (cst τ m) x = 0 :=
  (hasDerivAt_cst_of_abs_lt h).deriv

/-- On the positive open active interval $(\tau, \tau + m)$ with $\tau \ge 0$,
$\mathrm{CST}_{\tau,m}$ has derivative $1$. -/
theorem hasDerivAt_cst_of_mem_Ioo_pos {τ m x : ℝ} (hτ : 0 ≤ τ) (h1 : τ < x) (h2 : x < τ + m) :
    HasDerivAt (cst τ m) 1 x := by
  refine ((hasDerivAt_id x).sub_const τ).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h1 h2] with y hy
  have hy_pos : 0 < y := hτ.trans_lt hy.1
  rw [cst_of_abs_mem_Icc (by rw [abs_of_pos hy_pos]; exact hy.1.le)
    (by rw [abs_of_pos hy_pos]; exact hy.2.le), Real.sign_of_pos hy_pos, one_mul, id]

/-- On the positive open active interval $(\tau, \tau + m)$ with $\tau \ge 0$,
`deriv (cst τ m) x = 1`. -/
theorem deriv_cst_of_mem_Ioo_pos {τ m x : ℝ} (hτ : 0 ≤ τ) (h1 : τ < x) (h2 : x < τ + m) :
    deriv (cst τ m) x = 1 :=
  (hasDerivAt_cst_of_mem_Ioo_pos hτ h1 h2).deriv

/-- On the negative open active interval $(-(\tau + m), -\tau)$ with $\tau \ge 0$,
$\mathrm{CST}_{\tau,m}$ has derivative $1$. -/
theorem hasDerivAt_cst_of_mem_Ioo_neg {τ m x : ℝ} (hτ : 0 ≤ τ) (h1 : -(τ + m) < x)
    (h2 : x < -τ) : HasDerivAt (cst τ m) 1 x := by
  refine ((hasDerivAt_id x).sub_const (-1 * τ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h1 h2] with y hy
  have hy_neg : y < 0 := hy.2.trans_le (by linarith)
  rw [cst_of_abs_mem_Icc (by rw [abs_of_neg hy_neg]; linarith [hy.2])
    (by rw [abs_of_neg hy_neg]; linarith [hy.1]), Real.sign_of_neg hy_neg, id]

/-- On the negative open active interval $(-(\tau + m), -\tau)$ with $\tau \ge 0$,
`deriv (cst τ m) x = 1`. -/
theorem deriv_cst_of_mem_Ioo_neg {τ m x : ℝ} (hτ : 0 ≤ τ) (h1 : -(τ + m) < x) (h2 : x < -τ) :
    deriv (cst τ m) x = 1 :=
  (hasDerivAt_cst_of_mem_Ioo_neg hτ h1 h2).deriv

/-- In the open saturation region $|x| > \tau + m$ with $\tau, m \ge 0$, $\mathrm{CST}_{\tau,m}$
has derivative $0$. -/
theorem hasDerivAt_cst_of_abs_gt {τ m x : ℝ} (hτ : 0 ≤ τ) (hm : 0 ≤ m) (h : τ + m < |x|) :
    HasDerivAt (cst τ m) 0 x := by
  rcases lt_abs.mp h with hx | hx
  · refine (hasDerivAt_const x m).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hy_pos : 0 < y := (add_nonneg hτ hm).trans_lt hy
    rw [cst_of_abs_gt hm (lt_abs.mpr (Or.inl hy)), Real.sign_of_pos hy_pos, one_mul]
  · refine (hasDerivAt_const x (-1 * m)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (lt_neg.mp hx)] with y hy
    have hy_neg : y < 0 := hy.trans_le (by linarith)
    rw [cst_of_abs_gt hm (lt_abs.mpr (Or.inr (lt_neg.mpr hy))), Real.sign_of_neg hy_neg]

/-- In the open saturation region $|x| > \tau + m$ with $\tau, m \ge 0$,
`deriv (cst τ m) x = 0`. -/
theorem deriv_cst_of_abs_gt {τ m x : ℝ} (hτ : 0 ≤ τ) (hm : 0 ≤ m) (h : τ + m < |x|) :
    deriv (cst τ m) x = 0 :=
  (hasDerivAt_cst_of_abs_gt hτ hm h).deriv

/-! ### Standard Gaussian density bridges and sparsity thresholds -/

/-- Explicit formula $\gamma(z) = e^{-z^2/2} / \sqrt{2\pi}$ for Mathlib's standard Gaussian
density `ProbabilityTheory.gaussianPDFReal 0 1`. -/
theorem gaussianPDFReal_zero_one_apply (z : ℝ) :
    gaussianPDFReal 0 1 z = Real.exp (-z ^ 2 / 2) / √(2 * Real.pi) := by
  rw [gaussianPDFReal_def]
  simp [div_eq_inv_mul, mul_comm]

/-- Even symmetry of the standard Gaussian density `gaussianPDFReal 0 1`. -/
@[scoped simp]
theorem gaussianPDFReal_zero_one_neg (z : ℝ) :
    gaussianPDFReal 0 1 (-z) = gaussianPDFReal 0 1 z := by
  simp [gaussianPDFReal_zero_one_apply]

/-- Continuity of the standard Gaussian density `gaussianPDFReal 0 1`. -/
theorem continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  rw [funext gaussianPDFReal_zero_one_apply]
  fun_prop

/-- Derivative $\gamma'(z) = -z\,\gamma(z)$ of the standard Gaussian density. -/
theorem hasDerivAt_gaussianPDFReal_zero_one (z : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z := by
  have hfn : gaussianPDFReal 0 1 = fun t ↦ Real.exp (-t ^ 2 / 2) / √(2 * Real.pi) :=
    funext gaussianPDFReal_zero_one_apply
  rw [hfn]
  have hquad : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-z) z := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z) z := by
      simpa using hasDerivAt_pow 2 z
    refine (hpow.neg.div_const 2).congr_deriv ?_
    ring
  refine ((Real.hasDerivAt_exp _).scomp z hquad).div_const √(2 * Real.pi) |>.congr_deriv ?_
  simp only [smul_eq_mul]
  ring

/-- The function $t \mapsto \mathrm{erf}(t / \sqrt{2}) / 2$ is an antiderivative of the standard
Gaussian density `gaussianPDFReal 0 1`. -/
theorem hasDerivAt_erf_div_sqrt_two (z : ℝ) :
    HasDerivAt (fun t ↦ TauCeti.Real.erf (t / √2) / 2) (gaussianPDFReal 0 1 z) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t / √2) (1 / √2) z := (hasDerivAt_id z).div_const √2
  have h2 := ((TauCeti.Real.hasDerivAt_erf (z / √2)).scomp z h1).div_const 2
  refine h2.congr_deriv ?_
  rw [gaussianPDFReal_zero_one_apply, smul_eq_mul, div_pow, Real.sq_sqrt (by positivity),
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2), ← neg_div]
  have hpi : √Real.pi ≠ 0 := by positivity
  have h2ne : (√2 : ℝ) ≠ 0 := by positivity
  field_simp

/-- The interval integral of `gaussianPDFReal 0 1` over $[a, b]$ in terms of the Gauss error
function: $\int_a^b \gamma(z)\,dz = (\mathrm{erf}(b/\sqrt{2}) - \mathrm{erf}(a/\sqrt{2})) / 2$. -/
theorem intervalIntegral_gaussianPDFReal_zero_one (a b : ℝ) :
    (∫ z in a..b, gaussianPDFReal 0 1 z) =
      (TauCeti.Real.erf (b / √2) - TauCeti.Real.erf (a / √2)) / 2 := by
  rw [sub_div]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ ↦ hasDerivAt_erf_div_sqrt_two z)
    (continuous_gaussianPDFReal_zero_one.intervalIntegrable a b)

/-- The threshold parameter $\hat{\tau} = \sqrt{q^*}\,\Phi^{-1}(s)$ for $\mathrm{CReLU}_{\tau,m}$
that induces hidden-layer activation sparsity level $s \in (0, 1)$ at limiting pre-activation
variance $q^*$, expressed via canonical `(ProbabilityTheory.gaussianReal 0 1).quantile`. -/
def creluSparsityThreshold (qStar s : ℝ) : ℝ :=
  √qStar * (gaussianReal 0 1).quantile s

/-- Defining formula for `creluSparsityThreshold`. -/
theorem creluSparsityThreshold_def (qStar s : ℝ) :
    creluSparsityThreshold qStar s = √qStar * (gaussianReal 0 1).quantile s := by
  rfl

/-- Inverse-error-function representation of `creluSparsityThreshold` for $q^* \ge 0$ and
$s \in (0, 1)$. -/
theorem creluSparsityThreshold_eq_erfInv {qStar s : ℝ} (hq : 0 ≤ qStar) (hs : s ∈ Set.Ioo 0 1) :
    creluSparsityThreshold qStar s = √(2 * qStar) * Real.erfInv (2 * s - 1) := by
  rw [creluSparsityThreshold_def, TauCeti.Probability.quantile_gaussianReal_zero_one hs,
    ← mul_assoc, ← Real.sqrt_mul hq, mul_comm qStar 2]

/-- For $q^* > 0$ and $s \in (0, 1)$, the normalized $\mathrm{CReLU}_{\tau,m}$ threshold satisfies
$\Phi(\hat{\tau} / \sqrt{q^*}) = s$ for the canonical standard normal CDF
`cdf (gaussianReal 0 1)`. -/
@[simp]
theorem cdf_gaussianReal_creluSparsityThreshold {qStar s : ℝ} (hq : 0 < qStar)
    (hs : s ∈ Set.Ioo 0 1) :
    cdf (gaussianReal 0 1) (creluSparsityThreshold qStar s / √qStar) = s := by
  have hq' : √qStar ≠ 0 := by positivity
  rw [creluSparsityThreshold_def, mul_div_cancel_left₀ _ hq',
    TauCeti.Probability.quantile_gaussianReal_zero_one hs,
    TauCeti.Probability.cdf_gaussianReal_zero_one,
    mul_div_cancel_left₀ _ (by positivity),
    Real.erf_erfInv ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  ring

/-- Under $z \sim \mathcal{N}(0, 1)$ (`gaussianReal 0 1`), for $q^* > 0$, $m > 0$, and
$s \in (0, 1)$, the probability that $\mathrm{CReLU}_{\hat{\tau},m}(\sqrt{q^*}\,z) = 0$ at
$\hat{\tau} = \mathrm{creluSparsityThreshold}\;q^*\;s$ equals the target sparsity $s$. -/
theorem gaussianReal_crelu_eq_zero {qStar m s : ℝ} (hq : 0 < qStar) (hm : 0 < m)
    (hs : s ∈ Set.Ioo 0 1) :
    (gaussianReal 0 1).real
      {z : ℝ | crelu (creluSparsityThreshold qStar s) m (√qStar * z) = 0} = s := by
  have hsqrt_pos : 0 < √qStar := Real.sqrt_pos.mpr hq
  have hset :
      {z : ℝ | crelu (creluSparsityThreshold qStar s) m (√qStar * z) = 0} =
        Set.Iic (creluSparsityThreshold qStar s / √qStar) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, crelu_eq_zero_iff hm]
    rw [le_div_iff₀ hsqrt_pos, mul_comm]
  rw [hset, ← cdf_eq_real, cdf_gaussianReal_creluSparsityThreshold hq hs]

/-- The threshold parameter $\hat{\tau} = \sqrt{2q^*}\,\mathrm{erf}^{-1}(s)$ for
$\mathrm{CST}_{\tau,m}$ that induces hidden-layer activation sparsity level $s \in (0, 1)$ at
limiting pre-activation variance $q^*$. -/
def cstSparsityThreshold (qStar s : ℝ) : ℝ :=
  √(2 * qStar) * Real.erfInv s

/-- Defining formula for `cstSparsityThreshold`. -/
theorem cstSparsityThreshold_def (qStar s : ℝ) :
    cstSparsityThreshold qStar s = √(2 * qStar) * Real.erfInv s := by
  rfl

/-- For $q^* > 0$ and $s \in (-1, 1)$, the normalized $\mathrm{CST}_{\tau,m}$ threshold satisfies
$\mathrm{erf}(\hat{\tau} / \sqrt{2q^*}) = s$. -/
theorem erf_cstSparsityThreshold {qStar s : ℝ} (hq : 0 < qStar) (hs : s ∈ Set.Ioo (-1) 1) :
    TauCeti.Real.erf (cstSparsityThreshold qStar s / √(2 * qStar)) = s := by
  have hq' : √(2 * qStar) ≠ 0 := by positivity
  rw [cstSparsityThreshold_def, mul_div_cancel_left₀ _ hq', Real.erf_erfInv hs]

/-- For $q^* > 0$ and $s \in (-1, 1)$, the standard Gaussian integral over
$[-\hat{\tau}/\sqrt{q^*}, \hat{\tau}/\sqrt{q^*}]$ for $\mathrm{CST}_{\hat{\tau},m}$ equals $s$. -/
theorem intervalIntegral_gaussianPDFReal_cstSparsityThreshold {qStar s : ℝ} (hq : 0 < qStar)
    (hs : s ∈ Set.Ioo (-1) 1) :
    (∫ z in (-cstSparsityThreshold qStar s / √qStar)..(cstSparsityThreshold qStar s / √qStar),
      gaussianPDFReal 0 1 z) = s := by
  rw [intervalIntegral_gaussianPDFReal_zero_one]
  have hdiv : cstSparsityThreshold qStar s / √qStar / √2 =
      cstSparsityThreshold qStar s / √(2 * qStar) := by
    rw [div_div, ← Real.sqrt_mul hq.le, mul_comm qStar 2]
  have hndiv : -cstSparsityThreshold qStar s / √qStar / √2 =
      -(cstSparsityThreshold qStar s / √(2 * qStar)) := by
    rw [neg_div, neg_div, hdiv]
  rw [hdiv, hndiv, TauCeti.Real.erf_neg, erf_cstSparsityThreshold hq hs]
  ring

/-- Under $z \sim \mathcal{N}(0, 1)$ (`gaussianReal 0 1`), for $q^* > 0$, $m > 0$, and
$s \in (0, 1)$, the probability that $\mathrm{CST}_{\hat{\tau},m}(\sqrt{q^*}\,z) = 0$ at
$\hat{\tau} = \mathrm{cstSparsityThreshold}\;q^*\;s$ equals the target sparsity $s$. -/
theorem gaussianReal_cst_eq_zero {qStar m s : ℝ} (hq : 0 < qStar) (hm : 0 < m)
    (hs : s ∈ Set.Ioo 0 1) :
    (gaussianReal 0 1).real
      {z : ℝ | cst (cstSparsityThreshold qStar s) m (√qStar * z) = 0} = s := by
  have hsqrt_pos : 0 < √qStar := Real.sqrt_pos.mpr hq
  have herf_pos : 0 < Real.erfInv s := Real.erfInv_pos_iff.mpr hs
  have hτ_pos : 0 < cstSparsityThreshold qStar s := by
    rw [cstSparsityThreshold_def]
    positivity
  set b := cstSparsityThreshold qStar s / √qStar
  have hb_nonneg : 0 ≤ b := div_nonneg hτ_pos.le hsqrt_pos.le
  have hset :
      {z : ℝ | cst (cstSparsityThreshold qStar s) m (√qStar * z) = 0} = Set.Icc (-b) b := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, cst_eq_zero_iff hτ_pos.le hm]
    rw [abs_mul, abs_of_pos hsqrt_pos, mul_comm, ← le_div_iff₀ hsqrt_pos, abs_le]
  rw [hset, Measure.real_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      (fun x _ ↦ gaussianPDFReal_nonneg 0 1 x)),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -b ≤ b)]
  simp only [b, ← neg_div]
  exact intervalIntegral_gaussianPDFReal_cstSparsityThreshold hq
    ⟨by linarith [hs.1], hs.2⟩

end Papers.arxiv_2602_05779

end

end
