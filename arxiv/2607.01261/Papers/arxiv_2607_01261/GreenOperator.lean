module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Fabiano, Zouaoui Bekri, "A
   Restatement of Fixed Point Existence: From Banach to Singh Contractions", arXiv:2607.01261,
   https://arxiv.org/abs/2607.01261v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.C1ClosedInterval
public import PaperLib.Topology.FixedPoint.SinghContraction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.OrderClosed
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Dirichlet Green's Function, Integral Estimates, and BVP Solution Operators

This module formalizes the contraction parameter equivalences (Section 2), the Dirichlet Green's
function $G(\tau, s)$ and its partial derivative $\frac{\partial G}{\partial \tau}(\tau, s)$ on
$[\zeta, \eta]$, the sharp $L^1$ integral bounds (Lemmas 7 and 8), classical $C^2[\zeta, \eta]$
Dirichlet boundary value problem predicates, and the nonlinear integral operators on
$C^1[\zeta, \eta]$ (Lemma 6) and $C[\zeta, \eta]$ from Nicola Fabiano and Zouaoui Bekri,
*A Restatement of Fixed Point Existence: From Banach to Singh Contractions* (`arXiv:2607.01261v1`).

All theorems are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_01261.exists_pos_contractingWith_iff`,
  `Papers.arxiv_2607_01261.exists_pos_isKannanContraction_iff`,
  `Papers.arxiv_2607_01261.exists_pos_isSinghContraction_iff`: positive-parameter contraction
  bridges for Banach, Kannan, and Singh contractions.
* `Papers.arxiv_2607_01261.greenKernel`, `Papers.arxiv_2607_01261.greenKernelDeriv`,
  `Papers.arxiv_2607_01261.hasDerivAt_greenKernel_of_ne`: the Dirichlet Green's function and its
  $\tau$-partial derivative for $\tau \neq s$.
* `Papers.arxiv_2607_01261.sSup_integral_abs_greenKernel`,
  `Papers.arxiv_2607_01261.sSup_integral_abs_greenKernelDeriv`: Lemmas 7 and 8.
* `Papers.arxiv_2607_01261.IsVectorBVPSolution`, `Papers.arxiv_2607_01261.IsScalarBVPSolution`,
  `Papers.arxiv_2607_01261.greenForcingC1`, `Papers.arxiv_2607_01261.vectorGreenOp`,
  `Papers.arxiv_2607_01261.scalarGreenOp`: $C^2[\zeta, \eta]$ BVP predicates and Green operators.
-/

public section

namespace Papers.arxiv_2607_01261

open Filter MeasureTheory Topology
open scoped NNReal

/-! ### 1. Section 2 Contraction Parameter Bridges -/

/-- Equivalence between the positive Banach parameter $\alpha \in (0, 1)$ and `ContractingWith`. -/
theorem exists_pos_contractingWith_iff {X : Type*} [MetricSpace X] {T : X → X} :
    (∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ x y, dist (T x) (T y) ≤ α * dist x y) ↔
      ∃ K : ℝ≥0, ContractingWith K T := by
  refine ⟨fun ⟨α, hα₀, hα₁, hT⟩ ↦ ⟨⟨α, hα₀.le⟩, NNReal.coe_lt_coe.mp hα₁,
    lipschitzWith_iff_dist_le_mul.mpr hT⟩, fun ⟨K, hK₁, hLip⟩ ↦ ?_⟩
  refine ⟨max (K : ℝ) (1 / 2), lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    max_lt (NNReal.coe_lt_coe.mpr hK₁) (by norm_num), fun x y ↦ ?_⟩
  exact (lipschitzWith_iff_dist_le_mul.mp hLip x y).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

/-- Equivalence between the positive Kannan parameter $\alpha \in (0, 1/2)$ and
`IsKannanContraction`. -/
theorem exists_pos_isKannanContraction_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    (∃ α : ℝ, 0 < α ∧ α < 1 / 2 ∧
      ∀ x y, dist (T x) (T y) ≤ α * (dist x (T x) + dist y (T y))) ↔
      ∃ α : ℝ, IsKannanContraction α T := by
  refine ⟨fun ⟨α, hα₀, hα₁, hT⟩ ↦ ⟨α, isKannanContraction_iff.mpr ⟨hα₀.le, hα₁, hT⟩⟩, ?_⟩
  rintro ⟨α, hα⟩
  rcases isKannanContraction_iff.mp hα with ⟨_, hα₁, hT⟩
  refine ⟨max α (1 / 4), lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    max_lt hα₁ (by norm_num), fun x y ↦ (hT x y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg dist_nonneg dist_nonneg)

/-- Equivalence between the positive Singh parameter $a \in (0, 1/2)$ and
`FixedPoint.IsSinghContraction` for $p > 0$. -/
theorem exists_pos_isSinghContraction_iff {X : Type*} [PseudoMetricSpace X] {p : ℕ}
    (hp : 0 < p) {T : X → X} :
    (∃ a : ℝ, 0 < a ∧ a < 1 / 2 ∧
      ∀ x y, dist (T^[p] x) (T^[p] y) ≤ a * (dist x (T^[p] x) + dist y (T^[p] y))) ↔
      ∃ a : ℝ, FixedPoint.IsSinghContraction p a T := by
  refine ⟨fun ⟨a, ha₀, ha₁, hT⟩ ↦ ⟨a, FixedPoint.isSinghContraction_iff.mpr ⟨hp, ha₀.le, ha₁, hT⟩⟩,
    fun ⟨a, ha⟩ ↦ ?_⟩
  have ha' := FixedPoint.isSinghContraction_iff.mp
    (ha.mono (le_max_left _ _) (max_lt ha.lt_half (by norm_num : (1 / 4 : ℝ) < 1 / 2)))
  exact ⟨max a (1 / 4), lt_of_lt_of_le (by norm_num) (le_max_right _ _), ha'.2.2.1, ha'.2.2.2⟩

/-! ### 2. Dirichlet Green's Function and Partial Derivative -/

/-- The Dirichlet Green's function $G(\tau, s)$ on $[\zeta, \eta]$. -/
noncomputable def greenKernel (ζ η τ s : ℝ) : ℝ :=
  if τ ≤ s then (τ - ζ) * (η - s) / (η - ζ) else (η - τ) * (s - ζ) / (η - ζ)

/-- Definitional formula for `greenKernel`. -/
theorem greenKernel_def (ζ η τ s : ℝ) :
    greenKernel ζ η τ s =
      if τ ≤ s then (τ - ζ) * (η - s) / (η - ζ) else (η - τ) * (s - ζ) / (η - ζ) := by
  rw [greenKernel]

/-- Upper-triangular formula for `greenKernel` when $\tau \le s$. -/
theorem greenKernel_of_le {ζ η τ s : ℝ} (h : τ ≤ s) :
    greenKernel ζ η τ s = (τ - ζ) * (η - s) / (η - ζ) := by
  rw [greenKernel_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

/-- Lower-triangular formula for `greenKernel` when $s \le \tau$; both branches agree at
$\tau = s$. -/
theorem greenKernel_of_ge {ζ η τ s : ℝ} (h : s ≤ τ) :
    greenKernel ζ η τ s = (η - τ) * (s - ζ) / (η - ζ) := by
  rw [greenKernel_def]; split_ifs with hle
  · rw [le_antisymm hle h]; ring
  · rfl

/-- Nonnegativity of `greenKernel` on $[\zeta, \eta] \times [\zeta, \eta]$ when $\zeta < \eta$. -/
theorem greenKernel_nonneg {ζ η τ s : ℝ} (hζη : ζ < η) (hτ : τ ∈ Set.Icc ζ η)
    (hs : s ∈ Set.Icc ζ η) : 0 ≤ greenKernel ζ η τ s := by
  rw [greenKernel_def]; split_ifs
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hτ.1) (sub_nonneg.mpr hs.2))
      (sub_nonneg.mpr hζη.le)
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hτ.2) (sub_nonneg.mpr hs.1))
      (sub_nonneg.mpr hζη.le)

/-- Left homogeneous boundary value $G(\zeta, s) = 0$ for $\zeta \le s$. -/
theorem greenKernel_left_endpoint {ζ η s : ℝ} (hs : ζ ≤ s) : greenKernel ζ η ζ s = 0 := by
  rw [greenKernel_of_le hs]; ring

/-- Right homogeneous boundary value $G(\eta, s) = 0$ for $s \le \eta$. -/
theorem greenKernel_right_endpoint {ζ η s : ℝ} (hs : s ≤ η) : greenKernel ζ η η s = 0 := by
  rw [greenKernel_of_ge hs]; ring

/-- Joint continuity of $(\tau, s) \mapsto G(\tau, s)$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_greenKernel (ζ η : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ greenKernel ζ η p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ greenKernel ζ η p.1 p.2) = fun p ↦
      if p.1 ≤ p.2 then (p.1 - ζ) * (η - p.2) / (η - ζ) else (η - p.1) * (p.2 - ζ) / (η - ζ) :=
    funext fun p ↦ greenKernel_def ζ η p.1 p.2
  rw [heq]
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_fst continuous_snd fun p hp ↦ ?_
  rw [hp]; ring

/-- Continuity of $\tau \mapsto G(\tau, s)$ for fixed $s$. -/
theorem continuous_greenKernel_left (ζ η s : ℝ) : Continuous (fun τ ↦ greenKernel ζ η τ s) :=
  (continuous_greenKernel ζ η).comp (continuous_id.prodMk continuous_const)

/-- Continuity of $s \mapsto G(\tau, s)$ for fixed $\tau$. -/
theorem continuous_greenKernel_right (ζ η τ : ℝ) : Continuous (greenKernel ζ η τ) :=
  (continuous_greenKernel ζ η).comp (continuous_const.prodMk continuous_id)

/-- Interval integrability of $s \mapsto G(\tau, s)$ on any interval. -/
theorem intervalIntegrable_greenKernel (ζ η τ a b : ℝ) :
    IntervalIntegrable (greenKernel ζ η τ) volume a b :=
  (continuous_greenKernel_right ζ η τ).intervalIntegrable a b

/-- Interval integrability of $s \mapsto |G(\tau, s)|$ on any interval. -/
theorem intervalIntegrable_abs_greenKernel (ζ η τ a b : ℝ) :
    IntervalIntegrable (fun s ↦ |greenKernel ζ η τ s|) volume a b :=
  (continuous_greenKernel_right ζ η τ).abs.intervalIntegrable a b

/-- Interval integrability of $s \mapsto G(\tau, s) g(s)$ for continuous $g$. -/
theorem intervalIntegrable_greenKernel_mul {g : ℝ → ℝ} (hg : Continuous g) (ζ η τ a b : ℝ) :
    IntervalIntegrable (fun s ↦ greenKernel ζ η τ s * g s) volume a b :=
  ((continuous_greenKernel_right ζ η τ).mul hg).intervalIntegrable a b

/-- The $\tau$-partial derivative $\frac{\partial G}{\partial \tau}(\tau, s)$ of $G(\tau, s)$,
extended by $0$ along the diagonal $\tau = s$. -/
noncomputable def greenKernelDeriv (ζ η τ s : ℝ) : ℝ :=
  if τ < s then (η - s) / (η - ζ) else if s < τ then -(s - ζ) / (η - ζ) else 0

/-- Definitional formula for `greenKernelDeriv`. -/
theorem greenKernelDeriv_def (ζ η τ s : ℝ) :
    greenKernelDeriv ζ η τ s =
      if τ < s then (η - s) / (η - ζ) else if s < τ then -(s - ζ) / (η - ζ) else 0 := by
  rw [greenKernelDeriv]

/-- Formula for `greenKernelDeriv` when $\tau < s$. -/
theorem greenKernelDeriv_of_lt {ζ η τ s : ℝ} (h : τ < s) :
    greenKernelDeriv ζ η τ s = (η - s) / (η - ζ) := by
  rw [greenKernelDeriv_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

/-- Formula for `greenKernelDeriv` when $s < \tau$. -/
theorem greenKernelDeriv_of_gt {ζ η τ s : ℝ} (h : s < τ) :
    greenKernelDeriv ζ η τ s = -(s - ζ) / (η - ζ) := by
  rw [greenKernelDeriv_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt_of_gt h),
    ite_eq_left_iff.mpr fun h' ↦ absurd h h']

/-- Diagonal value `greenKernelDeriv ζ η s s = 0`. -/
@[simp]
theorem greenKernelDeriv_self (ζ η s : ℝ) : greenKernelDeriv ζ η s s = 0 := by
  simp [greenKernelDeriv_def]

/-- For $\tau \neq s$, $\tau \mapsto G(\tau, s)$ has derivative `greenKernelDeriv ζ η τ s`. -/
theorem hasDerivAt_greenKernel_of_ne {ζ η τ s : ℝ} (hne : τ ≠ s) :
    HasDerivAt (fun t ↦ greenKernel ζ η t s) (greenKernelDeriv ζ η τ s) τ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [greenKernelDeriv_of_lt hlt]
    have hd : HasDerivAt (fun t ↦ (t - ζ) * (η - s) / (η - ζ)) ((η - s) / (η - ζ)) τ := by
      simpa using (((hasDerivAt_id τ).sub_const ζ).mul_const (η - s)).div_const (η - ζ)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with t ht using greenKernel_of_le ht.le
  · rw [greenKernelDeriv_of_gt hgt]
    have h1 : HasDerivAt (fun t ↦ η - t) (-1) τ := by simpa using (hasDerivAt_id τ).const_sub η
    have hd : HasDerivAt (fun t ↦ (η - t) * (s - ζ) / (η - ζ)) (-(s - ζ) / (η - ζ)) τ := by
      simpa [neg_mul] using (h1.mul_const (s - ζ)).div_const (η - ζ)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with t ht using greenKernel_of_ge ht.le

private lemma intervalIntegrable_greenKernelDeriv_mul_to_tau {g : ℝ → ℝ} (hg : Continuous g)
    (ζ η τ a : ℝ) :
    IntervalIntegrable (fun s ↦ greenKernelDeriv ζ η τ s * g s) volume a τ := by
  rcases le_total a τ with ha | ha
  · refine ((by fun_prop : Continuous (fun s ↦ (-(s - ζ) / (η - ζ)) * g s)).intervalIntegrable
      a τ).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ s ∂volume, s ≠ τ)] with s hs hmem
    rw [Set.uIoc_of_le ha] at hmem
    rw [greenKernelDeriv_of_gt (lt_of_le_of_ne hmem.2 hs)]
  · refine (((by fun_prop : Continuous (fun s ↦ ((η - s) / (η - ζ)) * g s)).intervalIntegrable
      τ a).congr fun s hs ↦ ?_).symm
    rw [Set.uIoc_of_le ha] at hs
    rw [greenKernelDeriv_of_lt hs.1]

/-- Interval integrability of $s \mapsto \frac{\partial G}{\partial \tau}(\tau, s) g(s)$ for
continuous $g$. -/
theorem intervalIntegrable_greenKernelDeriv_mul {g : ℝ → ℝ} (hg : Continuous g)
    (ζ η τ a b : ℝ) :
    IntervalIntegrable (fun s ↦ greenKernelDeriv ζ η τ s * g s) volume a b :=
  (intervalIntegrable_greenKernelDeriv_mul_to_tau hg ζ η τ a).trans
    (intervalIntegrable_greenKernelDeriv_mul_to_tau hg ζ η τ b).symm

/-- Interval integrability of $s \mapsto \frac{\partial G}{\partial \tau}(\tau, s)$ on any
interval. -/
theorem intervalIntegrable_greenKernelDeriv (ζ η τ a b : ℝ) :
    IntervalIntegrable (greenKernelDeriv ζ η τ) volume a b := by
  simpa using intervalIntegrable_greenKernelDeriv_mul continuous_const ζ η τ a b (g := fun _ ↦ 1)

/-- Interval integrability of $s \mapsto |\frac{\partial G}{\partial \tau}(\tau, s)|$ on any
interval. -/
theorem intervalIntegrable_abs_greenKernelDeriv (ζ η τ a b : ℝ) :
    IntervalIntegrable (fun s ↦ |greenKernelDeriv ζ η τ s|) volume a b :=
  (intervalIntegrable_greenKernelDeriv ζ η τ a b).norm

/-! ### 3. Key Integral Estimates on the Green's Function (Lemmas 7 and 8) -/

private lemma integral_sub_left_div (ζ c a b : ℝ) :
    ∫ s in a..b, (s - ζ) / c = ((b - ζ) ^ 2 - (a - ζ) ^ 2) / (2 * c) := by
  have hd : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ (t - ζ) * (t - ζ) / (2 * c)) ((s - ζ) / c) s := fun s _ ↦ by
    have h0 : HasDerivAt (fun t ↦ t - ζ) 1 s := (hasDerivAt_id s).sub_const ζ
    have h1 := (h0.mul h0).div_const (2 * c)
    exact h1.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun s ↦ (s - ζ) / c)).intervalIntegrable a b)]; ring

private lemma integral_sub_right_div (η c a b : ℝ) :
    ∫ s in a..b, (η - s) / c = ((η - a) ^ 2 - (η - b) ^ 2) / (2 * c) := by
  have hd : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ -((η - t) * (η - t)) / (2 * c)) ((η - s) / c) s := fun s _ ↦ by
    have h0 : HasDerivAt (fun t ↦ η - t) (-1) s := by simpa using (hasDerivAt_id s).const_sub η
    have h1 := (h0.mul h0).neg.div_const (2 * c)
    exact h1.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun s ↦ (η - s) / c)).intervalIntegrable a b)]; ring

/-- Exact evaluation $\int_\zeta^\eta G(\tau, s)\,ds = \frac{(\tau - \zeta)(\eta - \tau)}{2}$ for
$\tau \in [\zeta, \eta]$. -/
theorem integral_greenKernel {ζ η τ : ℝ} (hζη : ζ < η) (hτ : τ ∈ Set.Icc ζ η) :
    ∫ s in ζ..η, greenKernel ζ η τ s = (τ - ζ) * (η - τ) / 2 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_greenKernel ζ η τ ζ τ) (intervalIntegrable_greenKernel ζ η τ τ η)]
  have h1 : ∫ s in ζ..τ, greenKernel ζ η τ s = (η - τ) * (∫ s in ζ..τ, (s - ζ) / (η - ζ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hτ.1] at hs; rw [greenKernel_of_ge hs.2]; ring
  have h2 : ∫ s in τ..η, greenKernel ζ η τ s = (τ - ζ) * (∫ s in τ..η, (η - s) / (η - ζ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hτ.2] at hs; rw [greenKernel_of_le hs.1]; ring
  rw [h1, h2, integral_sub_left_div, integral_sub_right_div]
  have hne : η - ζ ≠ 0 := sub_ne_zero.mpr hζη.ne'
  field_simp [hne]; ring

/-- Exact evaluation $\int_\zeta^\eta |G(\tau, s)|\,ds = \frac{(\tau - \zeta)(\eta - \tau)}{2}$ for
$\tau \in [\zeta, \eta]$. -/
theorem integral_abs_greenKernel {ζ η τ : ℝ} (hζη : ζ < η) (hτ : τ ∈ Set.Icc ζ η) :
    ∫ s in ζ..η, |greenKernel ζ η τ s| = (τ - ζ) * (η - τ) / 2 := by
  rw [← integral_greenKernel hζη hτ]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hζη.le] at hs
  exact abs_of_nonneg (greenKernel_nonneg hζη hτ hs)

/-- Pointwise upper bound $\int_\zeta^\eta |G(\tau, s)|\,ds \le \frac{(\eta - \zeta)^2}{8}$. -/
theorem integral_abs_greenKernel_le {ζ η τ : ℝ} (hζη : ζ < η) (hτ : τ ∈ Set.Icc ζ η) :
    ∫ s in ζ..η, |greenKernel ζ η τ s| ≤ (η - ζ) ^ 2 / 8 := by
  rw [integral_abs_greenKernel hζη hτ]; nlinarith [sq_nonneg (2 * τ - (ζ + η))]

/-- Attainment of the bound $\frac{(\eta - \zeta)^2}{8}$ at the midpoint
$\frac{\zeta + \eta}{2}$. -/
theorem integral_abs_greenKernel_midpoint {ζ η : ℝ} (hζη : ζ < η) :
    ∫ s in ζ..η, |greenKernel ζ η ((ζ + η) / 2) s| = (η - ζ) ^ 2 / 8 := by
  rw [integral_abs_greenKernel hζη ⟨by linarith, by linarith⟩]; ring

/-- Lemma 7 (`IsGreatest` form): maximum of $\tau \mapsto \int_\zeta^\eta |G(\tau, s)|\,ds$ on
$[\zeta, \eta]$. -/
theorem isGreatest_integral_abs_greenKernel {ζ η : ℝ} (hζη : ζ < η) :
    IsGreatest ((fun τ : ℝ ↦ ∫ s in ζ..η, |greenKernel ζ η τ s|) '' Set.Icc ζ η)
      ((η - ζ) ^ 2 / 8) :=
  ⟨⟨(ζ + η) / 2, ⟨by linarith, by linarith⟩, integral_abs_greenKernel_midpoint hζη⟩,
    by rintro _ ⟨τ, hτ, rfl⟩; exact integral_abs_greenKernel_le hζη hτ⟩

/-- Lemma 7 (`sSup` form):
$\sup_{\tau \in [\zeta, \eta]} \int_\zeta^\eta |G(\tau, s)|\,ds = \frac{(\eta - \zeta)^2}{8}$. -/
theorem sSup_integral_abs_greenKernel {ζ η : ℝ} (hζη : ζ < η) :
    sSup ((fun τ : ℝ ↦ ∫ s in ζ..η, |greenKernel ζ η τ s|) '' Set.Icc ζ η) =
      (η - ζ) ^ 2 / 8 :=
  (isGreatest_integral_abs_greenKernel hζη).csSup_eq

/-- Exact evaluation $\int_\zeta^\eta |\frac{\partial G}{\partial \tau}(\tau, s)|\,ds =
\frac{(\tau - \zeta)^2 + (\eta - \tau)^2}{2(\eta - \zeta)}$ for $\tau \in [\zeta, \eta]$. -/
theorem integral_abs_greenKernelDeriv {ζ η τ : ℝ} (hζη : ζ < η) (hτ : τ ∈ Set.Icc ζ η) :
    ∫ s in ζ..η, |greenKernelDeriv ζ η τ s| =
      ((τ - ζ) ^ 2 + (η - τ) ^ 2) / (2 * (η - ζ)) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_abs_greenKernelDeriv ζ η τ ζ τ)
    (intervalIntegrable_abs_greenKernelDeriv ζ η τ τ η)]
  have hden : 0 ≤ η - ζ := sub_nonneg.mpr hζη.le
  have h1 : ∫ s in ζ..τ, |greenKernelDeriv ζ η τ s| = ∫ s in ζ..τ, (s - ζ) / (η - ζ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ s ∂volume, s ≠ τ)] with s hs hmem
    rw [Set.uIoc_of_le hτ.1] at hmem
    rw [greenKernelDeriv_of_gt (lt_of_le_of_ne hmem.2 hs), neg_div, abs_neg]
    exact abs_of_nonneg (div_nonneg (sub_nonneg.mpr hmem.1.le) hden)
  have h2 : ∫ s in τ..η, |greenKernelDeriv ζ η τ s| = ∫ s in τ..η, (η - s) / (η - ζ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hmem
    rw [Set.uIoc_of_le hτ.2] at hmem; rw [greenKernelDeriv_of_lt hmem.1]
    exact abs_of_nonneg (div_nonneg (sub_nonneg.mpr hmem.2) hden)
  rw [h1, h2, integral_sub_left_div, integral_sub_right_div]; ring

/-- Pointwise upper bound
$\int_\zeta^\eta |\frac{\partial G}{\partial \tau}(\tau, s)|\,ds \le \frac{\eta - \zeta}{2}$. -/
theorem integral_abs_greenKernelDeriv_le {ζ η τ : ℝ} (hζη : ζ < η) (hτ : τ ∈ Set.Icc ζ η) :
    ∫ s in ζ..η, |greenKernelDeriv ζ η τ s| ≤ (η - ζ) / 2 := by
  rw [integral_abs_greenKernelDeriv hζη hτ]
  have hnum : (τ - ζ) ^ 2 + (η - τ) ^ 2 ≤ (η - ζ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hτ.1) (sub_nonneg.mpr hτ.2)]
  refine (div_le_div_of_nonneg_right hnum (by linarith)).trans_eq ?_
  have hne : η - ζ ≠ 0 := sub_ne_zero.mpr hζη.ne'
  field_simp [hne]

/-- Attainment of the Green derivative bound $\frac{\eta - \zeta}{2}$ at $\tau = \zeta$. -/
theorem integral_abs_greenKernelDeriv_left_endpoint {ζ η : ℝ} (hζη : ζ < η) :
    ∫ s in ζ..η, |greenKernelDeriv ζ η ζ s| = (η - ζ) / 2 := by
  rw [integral_abs_greenKernelDeriv hζη (Set.left_mem_Icc.mpr hζη.le)]
  have hne : η - ζ ≠ 0 := sub_ne_zero.mpr hζη.ne'
  field_simp [hne]; ring

/-- Attainment of the Green derivative bound $\frac{\eta - \zeta}{2}$ at $\tau = \eta$. -/
theorem integral_abs_greenKernelDeriv_right_endpoint {ζ η : ℝ} (hζη : ζ < η) :
    ∫ s in ζ..η, |greenKernelDeriv ζ η η s| = (η - ζ) / 2 := by
  rw [integral_abs_greenKernelDeriv hζη (Set.right_mem_Icc.mpr hζη.le)]
  have hne : η - ζ ≠ 0 := sub_ne_zero.mpr hζη.ne'
  field_simp [hne]; ring

/-- Lemma 8 (`IsGreatest` form): maximum of
$\tau \mapsto \int_\zeta^\eta |\frac{\partial G}{\partial \tau}(\tau, s)|\,ds$ on
$[\zeta, \eta]$. -/
theorem isGreatest_integral_abs_greenKernelDeriv {ζ η : ℝ} (hζη : ζ < η) :
    IsGreatest ((fun τ : ℝ ↦ ∫ s in ζ..η, |greenKernelDeriv ζ η τ s|) '' Set.Icc ζ η)
      ((η - ζ) / 2) :=
  ⟨⟨ζ, Set.left_mem_Icc.mpr hζη.le, integral_abs_greenKernelDeriv_left_endpoint hζη⟩,
    by rintro _ ⟨τ, hτ, rfl⟩; exact integral_abs_greenKernelDeriv_le hζη hτ⟩

/-- Lemma 8 (`sSup` form):
$\sup_{\tau \in [\zeta, \eta]} \int_\zeta^\eta |\frac{\partial G}{\partial \tau}(\tau, s)|\,ds =
\frac{\eta - \zeta}{2}$. -/
theorem sSup_integral_abs_greenKernelDeriv {ζ η : ℝ} (hζη : ζ < η) :
    sSup ((fun τ : ℝ ↦ ∫ s in ζ..η, |greenKernelDeriv ζ η τ s|) '' Set.Icc ζ η) =
      (η - ζ) / 2 :=
  (isGreatest_integral_abs_greenKernelDeriv hζη).csSup_eq

/-! ### 4. Classical $C^2[\zeta, \eta]$ Dirichlet BVP Predicates -/

/-- Classical $C^2[\zeta, \eta]$ solution predicate for the derivative-dependent Dirichlet BVP
$\psi''(\tau) = -j(\tau, \psi(\tau), \psi'(\tau))$, $\psi(\zeta) = \xi_1$, $\psi(\eta) = \xi_2$. -/
def IsVectorBVPSolution (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (j : Set.Icc ζ η × ℝ × ℝ → ℝ) (ψ : Set.Icc ζ η → ℝ) : Prop :=
  ContDiffOn ℝ 2 (fun s ↦ ψ (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) ∧
    (∀ τ : Set.Icc ζ η,
      iteratedDerivWithin 2 (fun s ↦ ψ (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) τ =
        -j (τ, ψ τ,
          derivWithin (fun s ↦ ψ (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) τ)) ∧
    ψ ⟨ζ, Set.left_mem_Icc.mpr hζη.le⟩ = ξ₁ ∧
    ψ ⟨η, Set.right_mem_Icc.mpr hζη.le⟩ = ξ₂

/-- Definitional formula for `IsVectorBVPSolution`. -/
theorem isVectorBVPSolution_def (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (j : Set.Icc ζ η × ℝ × ℝ → ℝ) (ψ : Set.Icc ζ η → ℝ) :
    IsVectorBVPSolution ζ η hζη ξ₁ ξ₂ j ψ =
      (ContDiffOn ℝ 2 (fun s ↦ ψ (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) ∧
        (∀ τ : Set.Icc ζ η,
          iteratedDerivWithin 2 (fun s ↦ ψ (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) τ =
            -j (τ, ψ τ,
              derivWithin (fun s ↦ ψ (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) τ)) ∧
        ψ ⟨ζ, Set.left_mem_Icc.mpr hζη.le⟩ = ξ₁ ∧
        ψ ⟨η, Set.right_mem_Icc.mpr hζη.le⟩ = ξ₂) := by
  rw [IsVectorBVPSolution]

/-- Logical equivalence unfolding `IsVectorBVPSolution`. -/
@[simp]
theorem isVectorBVPSolution_iff {ζ η : ℝ} {hζη : ζ < η} {ξ₁ ξ₂ : ℝ}
    {j : Set.Icc ζ η × ℝ × ℝ → ℝ} {ψ : Set.Icc ζ η → ℝ} :
    IsVectorBVPSolution ζ η hζη ξ₁ ξ₂ j ψ ↔
      ContDiffOn ℝ 2 (fun s ↦ ψ (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) ∧
        (∀ τ : Set.Icc ζ η,
          iteratedDerivWithin 2 (fun s ↦ ψ (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) τ =
            -j (τ, ψ τ,
              derivWithin (fun s ↦ ψ (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) τ)) ∧
        ψ ⟨ζ, Set.left_mem_Icc.mpr hζη.le⟩ = ξ₁ ∧
        ψ ⟨η, Set.right_mem_Icc.mpr hζη.le⟩ = ξ₂ := by
  rw [isVectorBVPSolution_def]

/-- Classical $C^2[\zeta, \eta]$ solution predicate for the scalar Dirichlet BVP
$\psi''(\tau) = -j(\tau, \psi(\tau))$, $\psi(\zeta) = \xi_1$, $\psi(\eta) = \xi_2$. -/
def IsScalarBVPSolution (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (j : Set.Icc ζ η × ℝ → ℝ) (ψ : Set.Icc ζ η → ℝ) : Prop :=
  ContDiffOn ℝ 2 (fun s ↦ ψ (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) ∧
    (∀ τ : Set.Icc ζ η,
      iteratedDerivWithin 2 (fun s ↦ ψ (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) τ =
        -j (τ, ψ τ)) ∧
    ψ ⟨ζ, Set.left_mem_Icc.mpr hζη.le⟩ = ξ₁ ∧
    ψ ⟨η, Set.right_mem_Icc.mpr hζη.le⟩ = ξ₂

/-- Definitional formula for `IsScalarBVPSolution`. -/
theorem isScalarBVPSolution_def (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (j : Set.Icc ζ η × ℝ → ℝ) (ψ : Set.Icc ζ η → ℝ) :
    IsScalarBVPSolution ζ η hζη ξ₁ ξ₂ j ψ =
      (ContDiffOn ℝ 2 (fun s ↦ ψ (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) ∧
        (∀ τ : Set.Icc ζ η,
          iteratedDerivWithin 2 (fun s ↦ ψ (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) τ =
            -j (τ, ψ τ)) ∧
        ψ ⟨ζ, Set.left_mem_Icc.mpr hζη.le⟩ = ξ₁ ∧
        ψ ⟨η, Set.right_mem_Icc.mpr hζη.le⟩ = ξ₂) := by
  rw [IsScalarBVPSolution]

/-- Logical equivalence unfolding `IsScalarBVPSolution`. -/
@[simp]
theorem isScalarBVPSolution_iff {ζ η : ℝ} {hζη : ζ < η} {ξ₁ ξ₂ : ℝ}
    {j : Set.Icc ζ η × ℝ → ℝ} {ψ : Set.Icc ζ η → ℝ} :
    IsScalarBVPSolution ζ η hζη ξ₁ ξ₂ j ψ ↔
      ContDiffOn ℝ 2 (fun s ↦ ψ (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) ∧
        (∀ τ : Set.Icc ζ η,
          iteratedDerivWithin 2 (fun s ↦ ψ (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) τ =
            -j (τ, ψ τ)) ∧
        ψ ⟨ζ, Set.left_mem_Icc.mpr hζη.le⟩ = ξ₁ ∧
        ψ ⟨η, Set.right_mem_Icc.mpr hζη.le⟩ = ξ₂ := by
  rw [isScalarBVPSolution_def]

private lemma deriv_and_second_deriv_eq_of_eqOn_Icc {ζ η : ℝ} {u v : ℝ → ℝ}
    (heq : Set.EqOn u v (Set.Icc ζ η)) {τ : ℝ} (hτ : τ ∈ Set.Ioo ζ η) :
    deriv u τ = deriv v τ ∧
      deriv v τ = derivWithin v (Set.Icc ζ η) τ ∧
      deriv (deriv u) τ = iteratedDerivWithin 2 v (Set.Icc ζ η) τ := by
  have huv : u =ᶠ[𝓝 τ] v := by filter_upwards [Icc_mem_nhds hτ.1 hτ.2] with s hs using heq hs
  have hd1 : deriv u =ᶠ[𝓝 τ] deriv v := huv.deriv
  have hdw : deriv v =ᶠ[𝓝 τ] derivWithin v (Set.Icc ζ η) := by
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)).symm
  refine ⟨hd1.eq_of_nhds, hdw.eq_of_nhds, ?_⟩
  rw [hd1.deriv_eq, hdw.deriv_eq, ← derivWithin_of_mem_nhds (Icc_mem_nhds hτ.1 hτ.2),
    iteratedDerivWithin_succ, iteratedDerivWithin_one]

/-- Ambient-$C^2$ and interior-ODE characterization of `IsVectorBVPSolution`. -/
theorem isVectorBVPSolution_iff_eqOn_contDiffOn {ζ η : ℝ} (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (j : Set.Icc ζ η × ℝ × ℝ → ℝ) (hj : Continuous j) {ψ : Set.Icc ζ η → ℝ}
    {u : ℝ → ℝ} (hu : ∀ τ : Set.Icc ζ η, u τ = ψ τ) :
    IsVectorBVPSolution ζ η hζη ξ₁ ξ₂ j ψ ↔
      ContDiffOn ℝ 2 u (Set.Icc ζ η) ∧
        (∀ τ (hτ : τ ∈ Set.Ioo ζ η),
          deriv (deriv u) τ = -j (⟨τ, Set.Ioo_subset_Icc_self hτ⟩, u τ, deriv u τ)) ∧
        u ζ = ξ₁ ∧ u η = ξ₂ := by
  let ψExt : ℝ → ℝ := fun s ↦ ψ (Set.projIcc ζ η hζη.le s)
  have heq : Set.EqOn u ψExt (Set.Icc ζ η) := fun s hs ↦ by
    simpa [ψExt, Set.projIcc_of_mem hζη.le hs] using hu ⟨s, hs⟩
  rw [isVectorBVPSolution_iff]
  constructor
  · rintro ⟨hc2, hode, hζ, hη⟩
    refine ⟨hc2.congr heq, fun τ hτ ↦ ?_, ?_, ?_⟩
    · obtain ⟨hd1, hdw, hd2⟩ := deriv_and_second_deriv_eq_of_eqOn_Icc heq hτ
      rw [hd2, hode ⟨τ, Set.Ioo_subset_Icc_self hτ⟩, hd1, hdw, hu ⟨τ, Set.Ioo_subset_Icc_self hτ⟩]
    · rw [hu ⟨ζ, Set.left_mem_Icc.mpr hζη.le⟩, hζ]
    · rw [hu ⟨η, Set.right_mem_Icc.mpr hζη.le⟩, hη]
  · rintro ⟨hc2, hode, hζ, hη⟩
    have hc2' : ContDiffOn ℝ 2 ψExt (Set.Icc ζ η) := hc2.congr heq.symm
    refine ⟨hc2', ?_, ?_, ?_⟩
    · have hcont_lhs : ContinuousOn (iteratedDerivWithin 2 ψExt (Set.Icc ζ η)) (Set.Icc ζ η) :=
        hc2'.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hζη)
      have hcont_ψ : Continuous ψ :=
        (hc2'.continuousOn.comp_continuous continuous_subtype_val Subtype.prop).congr fun τ ↦ by
          simp [ψExt]
      have hcont_dψ : Continuous (fun τ : Set.Icc ζ η ↦ derivWithin ψExt (Set.Icc ζ η) τ) :=
        (hc2'.continuousOn_derivWithin (uniqueDiffOn_Icc hζη)
          (by norm_num)).comp_continuous continuous_subtype_val Subtype.prop
      have hsub : Continuous (fun τ : Set.Icc ζ η ↦
          -j (τ, ψ τ, derivWithin ψExt (Set.Icc ζ η) τ)) :=
        (hj.comp (continuous_id.prodMk (hcont_ψ.prodMk hcont_dψ))).neg
      have hcont_rhs : ContinuousOn
          (fun s ↦ -j (Set.projIcc ζ η hζη.le s, ψExt s, derivWithin ψExt (Set.Icc ζ η) s))
          (Set.Icc ζ η) :=
        (hsub.comp (continuous_projIcc (h := hζη.le))).continuousOn.congr fun s hs ↦ by
          simp [ψExt, Set.projIcc_of_mem hζη.le hs]
      have heq_Ioo : Set.EqOn (iteratedDerivWithin 2 ψExt (Set.Icc ζ η))
          (fun s ↦ -j (Set.projIcc ζ η hζη.le s, ψExt s, derivWithin ψExt (Set.Icc ζ η) s))
          (Set.Ioo ζ η) := fun s hs ↦ by
        have hs_Icc : s ∈ Set.Icc ζ η := Set.Ioo_subset_Icc_self hs
        obtain ⟨hd1, hdw, hd2⟩ := deriv_and_second_deriv_eq_of_eqOn_Icc heq hs
        dsimp only
        rw [← hd2, hode s hs, Set.projIcc_of_mem hζη.le hs_Icc, heq hs_Icc, hd1, hdw]
      have heq_Icc := heq_Ioo.of_subset_closure hcont_lhs hcont_rhs Set.Ioo_subset_Icc_self
        (by rw [closure_Ioo hζη.ne])
      exact fun τ ↦ by simpa [ψExt, Set.projIcc_val] using heq_Icc τ.property
    · rw [← hu ⟨ζ, Set.left_mem_Icc.mpr hζη.le⟩, hζ]
    · rw [← hu ⟨η, Set.right_mem_Icc.mpr hζη.le⟩, hη]

/-- Existential ambient-$C^2$ characterization of `IsVectorBVPSolution`. -/
theorem isVectorBVPSolution_iff_exists_contDiffOn {ζ η : ℝ} (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (j : Set.Icc ζ η × ℝ × ℝ → ℝ) (hj : Continuous j) {ψ : Set.Icc ζ η → ℝ} :
    IsVectorBVPSolution ζ η hζη ξ₁ ξ₂ j ψ ↔
      ∃ u : ℝ → ℝ, (∀ τ : Set.Icc ζ η, u τ = ψ τ) ∧
        ContDiffOn ℝ 2 u (Set.Icc ζ η) ∧
        (∀ τ (hτ : τ ∈ Set.Ioo ζ η),
          deriv (deriv u) τ = -j (⟨τ, Set.Ioo_subset_Icc_self hτ⟩, u τ, deriv u τ)) ∧
        u ζ = ξ₁ ∧ u η = ξ₂ :=
  ⟨fun h ↦ ⟨fun s ↦ ψ (Set.projIcc ζ η hζη.le s), fun _ ↦ by simp,
    (isVectorBVPSolution_iff_eqOn_contDiffOn hζη ξ₁ ξ₂ j hj (fun _ ↦ by simp)).mp h⟩,
    fun ⟨_, hu, hrest⟩ ↦ (isVectorBVPSolution_iff_eqOn_contDiffOn hζη ξ₁ ξ₂ j hj hu).mpr hrest⟩

/-- Ambient-$C^2$ and interior-ODE characterization of `IsScalarBVPSolution`. -/
theorem isScalarBVPSolution_iff_eqOn_contDiffOn {ζ η : ℝ} (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (j : Set.Icc ζ η × ℝ → ℝ) (hj : Continuous j) {ψ : Set.Icc ζ η → ℝ}
    {u : ℝ → ℝ} (hu : ∀ τ : Set.Icc ζ η, u τ = ψ τ) :
    IsScalarBVPSolution ζ η hζη ξ₁ ξ₂ j ψ ↔
      ContDiffOn ℝ 2 u (Set.Icc ζ η) ∧
        (∀ τ (hτ : τ ∈ Set.Ioo ζ η),
          deriv (deriv u) τ = -j (⟨τ, Set.Ioo_subset_Icc_self hτ⟩, u τ)) ∧
        u ζ = ξ₁ ∧ u η = ξ₂ := by
  have hj' : Continuous (fun p : Set.Icc ζ η × ℝ × ℝ ↦ j (p.1, p.2.1)) :=
    hj.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  simpa [isScalarBVPSolution_iff, isVectorBVPSolution_iff] using
    isVectorBVPSolution_iff_eqOn_contDiffOn hζη ξ₁ ξ₂ (fun p ↦ j (p.1, p.2.1)) hj' hu

/-- Existential ambient-$C^2$ characterization of `IsScalarBVPSolution`. -/
theorem isScalarBVPSolution_iff_exists_contDiffOn {ζ η : ℝ} (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (j : Set.Icc ζ η × ℝ → ℝ) (hj : Continuous j) {ψ : Set.Icc ζ η → ℝ} :
    IsScalarBVPSolution ζ η hζη ξ₁ ξ₂ j ψ ↔
      ∃ u : ℝ → ℝ, (∀ τ : Set.Icc ζ η, u τ = ψ τ) ∧
        ContDiffOn ℝ 2 u (Set.Icc ζ η) ∧
        (∀ τ (hτ : τ ∈ Set.Ioo ζ η),
          deriv (deriv u) τ = -j (⟨τ, Set.Ioo_subset_Icc_self hτ⟩, u τ)) ∧
        u ζ = ξ₁ ∧ u η = ξ₂ :=
  ⟨fun h ↦ ⟨fun s ↦ ψ (Set.projIcc ζ η hζη.le s), fun _ ↦ by simp,
    (isScalarBVPSolution_iff_eqOn_contDiffOn hζη ξ₁ ξ₂ j hj (fun _ ↦ by simp)).mp h⟩,
    fun ⟨_, hu, hrest⟩ ↦ (isScalarBVPSolution_iff_eqOn_contDiffOn hζη ξ₁ ξ₂ j hj hu).mpr hrest⟩

/-! ### 5. Linear and Nonlinear Green Integral Operators -/

private noncomputable def greenRawVal (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (f : C(Set.Icc ζ η, ℝ)) (τ : ℝ) : ℝ :=
  ξ₁ * ((η - τ) / (η - ζ)) + ξ₂ * ((τ - ζ) / (η - ζ)) +
    ((η - τ) / (η - ζ)) * (∫ s in ζ..τ, (s - ζ) * f (Set.projIcc ζ η hζη.le s)) +
    ((τ - ζ) / (η - ζ)) * (∫ s in τ..η, (η - s) * f (Set.projIcc ζ η hζη.le s))

private noncomputable def greenRawDeriv (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (f : C(Set.Icc ζ η, ℝ)) (τ : ℝ) : ℝ :=
  (ξ₂ - ξ₁) / (η - ζ) -
    (1 / (η - ζ)) * (∫ s in ζ..τ, (s - ζ) * f (Set.projIcc ζ η hζη.le s)) +
    (1 / (η - ζ)) * (∫ s in τ..η, (η - s) * f (Set.projIcc ζ η hζη.le s))

private lemma hasDerivAt_integral_lower {g : ℝ → ℝ} (hg : Continuous g) (b τ : ℝ) :
    HasDerivAt (fun t ↦ ∫ s in t..b, g s) (-g τ) τ := by
  have heq : (fun t ↦ ∫ s in t..b, g s) = fun t ↦ -(∫ s in b..t, g s) :=
    funext fun t ↦ intervalIntegral.integral_symm b t
  rw [heq]; exact (hg.integral_hasStrictDerivAt b τ).hasDerivAt.neg

private lemma hasDerivAt_greenRawVal (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (f : C(Set.Icc ζ η, ℝ)) (τ : ℝ) :
    HasDerivAt (greenRawVal ζ η hζη ξ₁ ξ₂ f) (greenRawDeriv ζ η hζη ξ₁ ξ₂ f τ) τ := by
  let fExt : ℝ → ℝ := fun s ↦ f (Set.projIcc ζ η hζη.le s)
  have hfExt : Continuous fExt := f.continuous.comp (continuous_projIcc (h := hζη.le))
  have hg1 : Continuous (fun s ↦ (s - ζ) * fExt s) := by fun_prop
  have hg2 : Continuous (fun s ↦ (η - s) * fExt s) := by fun_prop
  have hd_aff1 : HasDerivAt (fun t ↦ (η - t) / (η - ζ)) (-1 / (η - ζ)) τ := by
    simpa using ((hasDerivAt_id τ).const_sub η).div_const (η - ζ)
  have hd_aff2 : HasDerivAt (fun t ↦ (t - ζ) / (η - ζ)) (1 / (η - ζ)) τ := by
    simpa using ((hasDerivAt_id τ).sub_const ζ).div_const (η - ζ)
  have hd := (((hd_aff1.const_mul ξ₁).add (hd_aff2.const_mul ξ₂)).add
    (hd_aff1.mul (hg1.integral_hasStrictDerivAt ζ τ).hasDerivAt)).add
    (hd_aff2.mul (hasDerivAt_integral_lower hg2 η τ))
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  simp only [greenRawDeriv, fExt]; ring

private lemma hasDerivAt_greenRawDeriv (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (f : C(Set.Icc ζ η, ℝ)) (τ : ℝ) :
    HasDerivAt (greenRawDeriv ζ η hζη ξ₁ ξ₂ f) (-f (Set.projIcc ζ η hζη.le τ)) τ := by
  let fExt : ℝ → ℝ := fun s ↦ f (Set.projIcc ζ η hζη.le s)
  have hfExt : Continuous fExt := f.continuous.comp (continuous_projIcc (h := hζη.le))
  have hg1 : Continuous (fun s ↦ (s - ζ) * fExt s) := by fun_prop
  have hg2 : Continuous (fun s ↦ (η - s) * fExt s) := by fun_prop
  have hd := ((hasDerivAt_const τ ((ξ₂ - ξ₁) / (η - ζ))).sub
    ((hg1.integral_hasStrictDerivAt ζ τ).hasDerivAt.const_mul (1 / (η - ζ)))).add
    ((hasDerivAt_integral_lower hg2 η τ).const_mul (1 / (η - ζ)))
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hne : η - ζ ≠ 0 := sub_ne_zero.mpr hζη.ne'
  simp only [fExt]; field_simp [hne]; ring

private lemma continuous_greenRawVal (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (f : C(Set.Icc ζ η, ℝ)) : Continuous (greenRawVal ζ η hζη ξ₁ ξ₂ f) :=
  continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_greenRawVal ζ η hζη ξ₁ ξ₂ f τ).continuousAt

private lemma continuous_greenRawDeriv (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (f : C(Set.Icc ζ η, ℝ)) : Continuous (greenRawDeriv ζ η hζη ξ₁ ξ₂ f) :=
  continuous_iff_continuousAt.mpr fun τ ↦
    (hasDerivAt_greenRawDeriv ζ η hζη ξ₁ ξ₂ f τ).continuousAt

/-- Linear Green solution operator sending a continuous forcing term $f \in C[\zeta, \eta]$ and
Dirichlet boundary values $\xi_1, \xi_2$ to the unique $C^1[\zeta, \eta]$ solution of
$u'' = -f$, $u(\zeta) = \xi_1$, $u(\eta) = \xi_2$. -/
noncomputable def greenForcingC1 (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (f : C(Set.Icc ζ η, ℝ)) : Calculus.C1IccMap ζ η hζη ℝ :=
  Calculus.C1IccMap.mkOfInterior hζη
    (continuous_greenRawVal ζ η hζη ξ₁ ξ₂ f).continuousOn
    (continuous_greenRawDeriv ζ η hζη ξ₁ ξ₂ f).continuousOn
    (fun x _ ↦ hasDerivAt_greenRawVal ζ η hζη ξ₁ ξ₂ f x)

/-- Pointwise integral characterization of `greenForcingC1`. -/
theorem greenForcingC1_def (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ) (f : C(Set.Icc ζ η, ℝ)) :
    ∀ τ : Set.Icc ζ η,
      greenForcingC1 ζ η hζη ξ₁ ξ₂ f τ =
        ξ₁ * ((η - τ.1) / (η - ζ)) + ξ₂ * ((τ.1 - ζ) / (η - ζ)) +
          ∫ s in ζ..η, greenKernel ζ η τ.1 s * f (Set.projIcc ζ η hζη.le s) := by
  intro τ
  rw [greenForcingC1, Calculus.C1IccMap.mkOfInterior_apply, greenRawVal]
  let fExt : ℝ → ℝ := fun s ↦ f (Set.projIcc ζ η hζη.le s)
  have hfExt : Continuous fExt := f.continuous.comp (continuous_projIcc (h := hζη.le))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_greenKernel_mul hfExt ζ η τ.1 ζ τ.1)
    (intervalIntegrable_greenKernel_mul hfExt ζ η τ.1 τ.1 η)]
  have h1 : ((η - τ.1) / (η - ζ)) * (∫ s in ζ..τ.1, (s - ζ) * fExt s) =
      ∫ s in ζ..τ.1, greenKernel ζ η τ.1 s * fExt s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le τ.property.1] at hs; rw [greenKernel_of_ge hs.2]; ring
  have h2 : ((τ.1 - ζ) / (η - ζ)) * (∫ s in τ.1..η, (η - s) * fExt s) =
      ∫ s in τ.1..η, greenKernel ζ η τ.1 s * fExt s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le τ.property.2] at hs; rw [greenKernel_of_le hs.1]; ring
  change _ + _ + ((η - τ.1) / (η - ζ)) * (∫ s in ζ..τ.1, (s - ζ) * fExt s) +
      ((τ.1 - ζ) / (η - ζ)) * (∫ s in τ.1..η, (η - s) * fExt s) =
    _ + _ + ((∫ s in ζ..τ.1, greenKernel ζ η τ.1 s * fExt s) +
      (∫ s in τ.1..η, greenKernel ζ η τ.1 s * fExt s))
  rw [h1, h2, add_assoc]

/-- Pointwise integral formula for `greenForcingC1`. -/
@[simp]
theorem greenForcingC1_apply (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (f : C(Set.Icc ζ η, ℝ)) (τ : Set.Icc ζ η) :
    greenForcingC1 ζ η hζη ξ₁ ξ₂ f τ =
      ξ₁ * ((η - τ.1) / (η - ζ)) + ξ₂ * ((τ.1 - ζ) / (η - ζ)) +
        ∫ s in ζ..η, greenKernel ζ η τ.1 s * f (Set.projIcc ζ η hζη.le s) :=
  greenForcingC1_def ζ η hζη ξ₁ ξ₂ f τ

/-- Pointwise derivative formula for `greenForcingC1` in terms of `greenKernelDeriv`. -/
@[simp]
theorem derivMap_greenForcingC1_apply (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (f : C(Set.Icc ζ η, ℝ)) (τ : Set.Icc ζ η) :
    (greenForcingC1 ζ η hζη ξ₁ ξ₂ f).derivMap τ =
      (ξ₂ - ξ₁) / (η - ζ) +
        ∫ s in ζ..η, greenKernelDeriv ζ η τ.1 s * f (Set.projIcc ζ η hζη.le s) := by
  rw [greenForcingC1, Calculus.C1IccMap.derivMap_mkOfInterior_apply, greenRawDeriv]
  let fExt : ℝ → ℝ := fun s ↦ f (Set.projIcc ζ η hζη.le s)
  have hfExt : Continuous fExt := f.continuous.comp (continuous_projIcc (h := hζη.le))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_greenKernelDeriv_mul hfExt ζ η τ.1 ζ τ.1)
    (intervalIntegrable_greenKernelDeriv_mul hfExt ζ η τ.1 τ.1 η)]
  have h1 : -((1 / (η - ζ)) * (∫ s in ζ..τ.1, (s - ζ) * fExt s)) =
      ∫ s in ζ..τ.1, greenKernelDeriv ζ η τ.1 s * fExt s := by
    rw [← neg_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ s ∂volume, s ≠ τ.1)] with s hs hmem
    rw [Set.uIoc_of_le τ.property.1] at hmem
    rw [greenKernelDeriv_of_gt (lt_of_le_of_ne hmem.2 hs)]; ring
  have h2 : (1 / (η - ζ)) * (∫ s in τ.1..η, (η - s) * fExt s) =
      ∫ s in τ.1..η, greenKernelDeriv ζ η τ.1 s * fExt s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hmem
    rw [Set.uIoc_of_le τ.property.2] at hmem; rw [greenKernelDeriv_of_lt hmem.1]; ring
  change (ξ₂ - ξ₁) / (η - ζ) - (1 / (η - ζ)) * (∫ s in ζ..τ.1, (s - ζ) * fExt s) +
      (1 / (η - ζ)) * (∫ s in τ.1..η, (η - s) * fExt s) =
    (ξ₂ - ξ₁) / (η - ζ) + ((∫ s in ζ..τ.1, greenKernelDeriv ζ η τ.1 s * fExt s) +
      (∫ s in τ.1..η, greenKernelDeriv ζ η τ.1 s * fExt s))
  linarith [h1, h2]

/-- Left boundary value of `greenForcingC1`. -/
theorem greenForcingC1_left_endpoint (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (f : C(Set.Icc ζ η, ℝ)) :
    greenForcingC1 ζ η hζη ξ₁ ξ₂ f ⟨ζ, Set.left_mem_Icc.mpr hζη.le⟩ = ξ₁ := by
  rw [greenForcingC1, Calculus.C1IccMap.mkOfInterior_apply, greenRawVal]
  simp only [intervalIntegral.integral_same, mul_zero, zero_mul, sub_self, zero_div, add_zero]
  have hne : η - ζ ≠ 0 := sub_ne_zero.mpr hζη.ne'
  field_simp [hne]

/-- Right boundary value of `greenForcingC1`. -/
theorem greenForcingC1_right_endpoint (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (f : C(Set.Icc ζ η, ℝ)) :
    greenForcingC1 ζ η hζη ξ₁ ξ₂ f ⟨η, Set.right_mem_Icc.mpr hζη.le⟩ = ξ₂ := by
  rw [greenForcingC1, Calculus.C1IccMap.mkOfInterior_apply, greenRawVal]
  simp only [intervalIntegral.integral_same, mul_zero, zero_mul, sub_self, zero_div, add_zero,
    zero_add]
  have hne : η - ζ ≠ 0 := sub_ne_zero.mpr hζη.ne'
  field_simp [hne]

/-- $C^2$ regularity of the canonical `Set.projIcc` extension of `greenForcingC1` on
$[\zeta, \eta]$ and exact second within-interval derivative $-f(\tau)$. -/
theorem contDiffOn_two_and_iteratedDerivWithin_greenForcingC1 (ζ η : ℝ) (hζη : ζ < η)
    (ξ₁ ξ₂ : ℝ) (f : C(Set.Icc ζ η, ℝ)) :
    ContDiffOn ℝ 2
      (fun s ↦ greenForcingC1 ζ η hζη ξ₁ ξ₂ f (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) ∧
      ∀ τ : Set.Icc ζ η,
        iteratedDerivWithin 2
          (fun s ↦ greenForcingC1 ζ η hζη ξ₁ ξ₂ f (Set.projIcc ζ η hζη.le s))
          (Set.Icc ζ η) τ = -f τ := by
  let J : ℕ → ℝ → ℝ := fun k ↦ match k with
    | 0 => greenRawVal ζ η hζη ξ₁ ξ₂ f
    | 1 => greenRawDeriv ζ η hζη ξ₁ ξ₂ f
    | _ => fun s ↦ -f (Set.projIcc ζ η hζη.le s)
  have hzero : Set.EqOn (J 0)
      (fun s ↦ greenForcingC1 ζ η hζη ξ₁ ξ₂ f (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) :=
    fun s hs ↦ by simp [J, greenForcingC1, Set.projIcc_of_mem hζη.le hs]
  have hc : ∀ k ≤ 2, ContinuousOn (J k) (Set.Icc ζ η) := fun k hk ↦ match k with
    | 0 => (continuous_greenRawVal ζ η hζη ξ₁ ξ₂ f).continuousOn
    | 1 => (continuous_greenRawDeriv ζ η hζη ξ₁ ξ₂ f).continuousOn
    | 2 => (f.continuous.comp (continuous_projIcc (h := hζη.le))).neg.continuousOn
  have hd : ∀ k < 2, ∀ x ∈ Set.Ioo ζ η, HasDerivAt (J k) (J (k + 1) x) x := fun k hk x _ ↦
    match k with
    | 0 => hasDerivAt_greenRawVal ζ η hζη ξ₁ ξ₂ f x
    | 1 => hasDerivAt_greenRawDeriv ζ η hζη ξ₁ ξ₂ f x
  refine ⟨TauCeti.contDiffOn_Icc_of_continuous_jet hzero hc hd, fun τ ↦ ?_⟩
  simpa [J, Set.projIcc_val] using TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet
    hζη hzero hc hd (le_rfl : 2 ≤ 2) τ.property

private lemma differentiableAt_and_deriv_of_contDiffOn_two {ζ η : ℝ} (hζη : ζ < η) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Set.Icc ζ η)) {x : ℝ} (hx : x ∈ Set.Ioo ζ η) :
    DifferentiableAt ℝ v x ∧ DifferentiableAt ℝ (deriv v) x := by
  have hv1 : ContDiffOn ℝ 1 v (Set.Icc ζ η) := hv.of_le (by norm_num)
  have hdv : ContDiffOn ℝ 1 (derivWithin v (Set.Icc ζ η)) (Set.Icc ζ η) :=
    hv.derivWithin (uniqueDiffOn_Icc hζη) le_rfl
  have hmem : Set.Icc ζ η ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  refine ⟨(hv1.differentiableOn one_ne_zero x (Set.Ioo_subset_Icc_self hx)).differentiableAt hmem,
    ((hdv.differentiableOn one_ne_zero x (Set.Ioo_subset_Icc_self hx)).differentiableAt
      hmem).congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact (derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)).symm

private lemma eq_zero_on_Icc_of_second_deriv_eq_zero {ζ η : ℝ} (hζη : ζ < η) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Set.Icc ζ η)) (hw2 : ∀ x ∈ Set.Ioo ζ η, deriv (deriv w) x = 0)
    (hζ : w ζ = 0) (hη : w η = 0) {x : ℝ} (hx : x ∈ Set.Icc ζ η) : w x = 0 := by
  have hw_diff1 : DifferentiableOn ℝ w (Set.Ioo ζ η) := fun y hy ↦
    (differentiableAt_and_deriv_of_contDiffOn_two hζη hw hy).1.differentiableWithinAt
  have hw_diff2 : DifferentiableOn ℝ (deriv w) (Set.Ioo ζ η) := fun y hy ↦
    (differentiableAt_and_deriv_of_contDiffOn_two hζη hw hy).2.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope w hζη hw.continuousOn hw_diff1
  rw [hζ, hη, sub_self, zero_div] at hslope
  have hderiv0 : ∀ y ∈ Set.Ioo ζ η, deriv w y = 0 := fun y hy ↦ by
    rw [IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo hw_diff2 hw2 hy hc, hslope]
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · exact hζ
  · obtain ⟨d, hd, hd_slope⟩ := exists_deriv_eq_slope w hgt
      (hw.continuousOn.mono (Set.Icc_subset_Icc_right hx.2))
      (hw_diff1.mono (Set.Ioo_subset_Ioo_right hx.2))
    rw [hderiv0 d ⟨hd.1, lt_of_lt_of_le hd.2 hx.2⟩, hζ, sub_zero] at hd_slope
    exact (div_eq_zero_iff.mp hd_slope.symm).resolve_right (sub_ne_zero.mpr hgt.ne')

/-- Uniqueness for the linear Dirichlet BVP: any $C^2[\zeta, \eta]$ solution of $u'' = -f$ with
$u(\zeta) = \xi_1$ and $u(\eta) = \xi_2$ coincides with `greenForcingC1` on $[\zeta, \eta]$. -/
theorem eq_greenForcingC1_of_contDiffOn_two {ζ η : ℝ} (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (f : C(Set.Icc ζ η, ℝ)) {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc ζ η))
    (hode : ∀ τ : Set.Icc ζ η, iteratedDerivWithin 2 u (Set.Icc ζ η) τ = -f τ)
    (hζ : u ζ = ξ₁) (hη : u η = ξ₂) (τ : Set.Icc ζ η) :
    u τ = greenForcingC1 ζ η hζη ξ₁ ξ₂ f τ := by
  let gExt : ℝ → ℝ := fun s ↦ greenForcingC1 ζ η hζη ξ₁ ξ₂ f (Set.projIcc ζ η hζη.le s)
  obtain ⟨hg_c2, hg_ode⟩ := contDiffOn_two_and_iteratedDerivWithin_greenForcingC1 ζ η hζη ξ₁ ξ₂ f
  have hw2 : ∀ x ∈ Set.Ioo ζ η, deriv (deriv (fun s ↦ u s - gExt s)) x = 0 := fun x hx ↦ by
    obtain ⟨_, _, hdu2⟩ := deriv_and_second_deriv_eq_of_eqOn_Icc (Set.eqOn_refl u _) hx
    obtain ⟨_, _, hdg2⟩ := deriv_and_second_deriv_eq_of_eqOn_Icc (Set.eqOn_refl gExt _) hx
    have hd_sub : deriv (fun s ↦ u s - gExt s) =ᶠ[𝓝 x] deriv u - deriv gExt := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact deriv_sub (differentiableAt_and_deriv_of_contDiffOn_two hζη hu hy).1
        (differentiableAt_and_deriv_of_contDiffOn_two hζη hg_c2 hy).1
    rw [hd_sub.deriv_eq, deriv_sub (differentiableAt_and_deriv_of_contDiffOn_two hζη hu hx).2
      (differentiableAt_and_deriv_of_contDiffOn_two hζη hg_c2 hx).2, hdu2, hdg2,
      hode ⟨x, Set.Ioo_subset_Icc_self hx⟩, hg_ode ⟨x, Set.Ioo_subset_Icc_self hx⟩, sub_self]
  have hwζ : u ζ - gExt ζ = 0 := by
    dsimp only [gExt]
    rw [Set.projIcc_of_mem hζη.le (Set.left_mem_Icc.mpr hζη.le), hζ,
      greenForcingC1_left_endpoint, sub_self]
  have hwη : u η - gExt η = 0 := by
    dsimp only [gExt]
    rw [Set.projIcc_of_mem hζη.le (Set.right_mem_Icc.mpr hζη.le), hη,
      greenForcingC1_right_endpoint, sub_self]
  have hzero := eq_zero_on_Icc_of_second_deriv_eq_zero hζη (hu.sub hg_c2) hw2 hwζ hwη τ.property
  change u τ - greenForcingC1 ζ η hζη ξ₁ ξ₂ f (Set.projIcc ζ η hζη.le τ) = 0 at hzero
  rw [Set.projIcc_val] at hzero
  exact sub_eq_zero.mp hzero

/-! #### Vector Green Operator on `C1IccMap` (Lemma 6) -/

/-- The nonlinear Green integral operator $T : C^1[\zeta, \eta] \to C^1[\zeta, \eta]$ associated
with $\psi''(\tau) = -j(\tau, \psi(\tau), \psi'(\tau))$, $\psi(\zeta) = \xi_1$,
$\psi(\eta) = \xi_2$ (Lemma 6). -/
noncomputable def vectorGreenOp (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (j : Set.Icc ζ η × ℝ × ℝ → ℝ) (hj : Continuous j)
    (ψ : Calculus.C1IccMap ζ η hζη ℝ) : Calculus.C1IccMap ζ η hζη ℝ :=
  greenForcingC1 ζ η hζη ξ₁ ξ₂
    ⟨fun t ↦ j (t, ψ t, ψ.derivMap t),
      hj.comp (continuous_id.prodMk (ψ.continuous.prodMk ψ.continuous_derivMap))⟩

/-- Definitional expression of `vectorGreenOp` in terms of `greenForcingC1`. -/
theorem vectorGreenOp_def (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (j : Set.Icc ζ η × ℝ × ℝ → ℝ) (hj : Continuous j) (ψ : Calculus.C1IccMap ζ η hζη ℝ) :
    vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj ψ =
      greenForcingC1 ζ η hζη ξ₁ ξ₂
        ⟨fun t ↦ j (t, ψ t, ψ.derivMap t),
          hj.comp (continuous_id.prodMk (ψ.continuous.prodMk ψ.continuous_derivMap))⟩ := by
  rw [vectorGreenOp]

/-- Pointwise integral formula for `vectorGreenOp`. -/
@[simp]
theorem vectorGreenOp_apply (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (j : Set.Icc ζ η × ℝ × ℝ → ℝ) (hj : Continuous j)
    (ψ : Calculus.C1IccMap ζ η hζη ℝ) (τ : Set.Icc ζ η) :
    vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj ψ τ =
      ξ₁ * ((η - τ.1) / (η - ζ)) + ξ₂ * ((τ.1 - ζ) / (η - ζ)) +
        ∫ s in ζ..η, greenKernel ζ η τ.1 s *
          j (Set.projIcc ζ η hζη.le s, ψ (Set.projIcc ζ η hζη.le s),
            ψ.derivMap (Set.projIcc ζ η hζη.le s)) := by
  rw [vectorGreenOp_def, greenForcingC1_apply]; rfl

/-- Pointwise derivative formula for `vectorGreenOp` (Lemma 6). -/
@[simp]
theorem derivMap_vectorGreenOp_apply (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (j : Set.Icc ζ η × ℝ × ℝ → ℝ) (hj : Continuous j)
    (ψ : Calculus.C1IccMap ζ η hζη ℝ) (τ : Set.Icc ζ η) :
    (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj ψ).derivMap τ =
      (ξ₂ - ξ₁) / (η - ζ) +
        ∫ s in ζ..η, greenKernelDeriv ζ η τ.1 s *
          j (Set.projIcc ζ η hζη.le s, ψ (Set.projIcc ζ η hζη.le s),
            ψ.derivMap (Set.projIcc ζ η hζη.le s)) := by
  rw [vectorGreenOp_def, derivMap_greenForcingC1_apply]; rfl

/-- Every fixed point of `vectorGreenOp` in `C1IccMap` solves `IsVectorBVPSolution`. -/
theorem isVectorBVPSolution_of_isFixedPt_vectorGreenOp {ζ η : ℝ} {hζη : ζ < η} {ξ₁ ξ₂ : ℝ}
    {j : Set.Icc ζ η × ℝ × ℝ → ℝ} {hj : Continuous j} {ψ : Calculus.C1IccMap ζ η hζη ℝ}
    (hfp : Function.IsFixedPt (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj) ψ) :
    IsVectorBVPSolution ζ η hζη ξ₁ ξ₂ j ψ := by
  let f : C(Set.Icc ζ η, ℝ) := ⟨fun t ↦ j (t, ψ t, ψ.derivMap t),
    hj.comp (continuous_id.prodMk (ψ.continuous.prodMk ψ.continuous_derivMap))⟩
  have hgf : greenForcingC1 ζ η hζη ξ₁ ξ₂ f = ψ := by
    simpa only [Function.IsFixedPt, vectorGreenOp_def] using hfp
  obtain ⟨hc2, hode⟩ := contDiffOn_two_and_iteratedDerivWithin_greenForcingC1 ζ η hζη ξ₁ ξ₂ f
  rw [hgf] at hc2 hode
  rw [isVectorBVPSolution_iff]
  refine ⟨hc2, fun τ ↦ ?_, ?_, ?_⟩
  · have hext : (fun s ↦ ψ (Set.projIcc ζ η hζη.le s)) = ψ.extend :=
      funext fun s ↦ (ψ.extend_def s).symm
    have hd :
        derivWithin (fun s ↦ ψ (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) τ = ψ.derivMap τ := by
      rw [hext, ψ.derivWithin_extend_eq τ.property, ψ.derivExtend_coe]
    rw [hd]; exact hode τ
  · rw [← hgf]; exact greenForcingC1_left_endpoint ζ η hζη ξ₁ ξ₂ f
  · rw [← hgf]; exact greenForcingC1_right_endpoint ζ η hζη ξ₁ ξ₂ f

/-- Every classical $C^2[\zeta, \eta]$ solution of `IsVectorBVPSolution` lifts to a fixed point
of `vectorGreenOp` in `C1IccMap`. -/
theorem exists_isFixedPt_vectorGreenOp_of_isVectorBVPSolution {ζ η : ℝ} {hζη : ζ < η}
    {ξ₁ ξ₂ : ℝ} {j : Set.Icc ζ η × ℝ × ℝ → ℝ} (hj : Continuous j) {φ : Set.Icc ζ η → ℝ}
    (hφ : IsVectorBVPSolution ζ η hζη ξ₁ ξ₂ j φ) :
    ∃ ψ : Calculus.C1IccMap ζ η hζη ℝ,
      ⇑ψ = φ ∧ Function.IsFixedPt (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj) ψ := by
  rcases isVectorBVPSolution_iff.mp hφ with ⟨hc2, hode, hζ, hη⟩
  have hc1 : ContDiffOn ℝ 1 (fun s ↦ φ (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) :=
    hc2.of_le (by norm_num)
  let ψ : Calculus.C1IccMap ζ η hζη ℝ := Calculus.C1IccMap.ofContDiffOn hζη hc1
  have hψ_coe : ⇑ψ = φ := funext fun τ ↦ by simp [ψ]
  refine ⟨ψ, hψ_coe, ?_⟩
  ext τ
  let f : C(Set.Icc ζ η, ℝ) := ⟨fun t ↦ j (t, ψ t, ψ.derivMap t),
    hj.comp (continuous_id.prodMk (ψ.continuous.prodMk ψ.continuous_derivMap))⟩
  have hode' : ∀ t : Set.Icc ζ η,
      iteratedDerivWithin 2 (fun s ↦ φ (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) t = -f t :=
    fun t ↦ by
      have hd := Calculus.C1IccMap.derivMap_ofContDiffOn_apply (hab := hζη) hc1 t
      have hval : ψ t = φ t := congrFun hψ_coe t
      change iteratedDerivWithin 2 (fun s ↦ φ (Set.projIcc ζ η hζη.le s)) (Set.Icc ζ η) t =
        -j (t, ψ t, (Calculus.C1IccMap.ofContDiffOn hζη hc1).derivMap t)
      rw [hd, hval]
      exact hode t
  have heq := eq_greenForcingC1_of_contDiffOn_two hζη ξ₁ ξ₂ f hc2 hode'
    (by simpa using hζ) (by simpa using hη) τ
  rw [vectorGreenOp_def, ← heq]; simp [ψ]

/-! #### Scalar Green Operator on `C(Set.Icc ζ η, ℝ)` -/

/-- The nonlinear Green integral operator $T : C[\zeta, \eta] \to C[\zeta, \eta]$ associated with
the scalar Dirichlet BVP $\psi''(\tau) = -j(\tau, \psi(\tau))$, $\psi(\zeta) = \xi_1$,
$\psi(\eta) = \xi_2$. -/
noncomputable def scalarGreenOp (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (j : Set.Icc ζ η × ℝ → ℝ) (hj : Continuous j)
    (ψ : C(Set.Icc ζ η, ℝ)) : C(Set.Icc ζ η, ℝ) :=
  (greenForcingC1 ζ η hζη ξ₁ ξ₂
    ⟨fun t ↦ j (t, ψ t), hj.comp (continuous_id.prodMk ψ.continuous)⟩).toContinuousMap

/-- Definitional expression of `scalarGreenOp` in terms of `greenForcingC1`. -/
theorem scalarGreenOp_def (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (j : Set.Icc ζ η × ℝ → ℝ) (hj : Continuous j) (ψ : C(Set.Icc ζ η, ℝ)) :
    scalarGreenOp ζ η hζη ξ₁ ξ₂ j hj ψ =
      (greenForcingC1 ζ η hζη ξ₁ ξ₂
        ⟨fun t ↦ j (t, ψ t), hj.comp (continuous_id.prodMk ψ.continuous)⟩).toContinuousMap := by
  rw [scalarGreenOp]

/-- Pointwise integral formula for `scalarGreenOp`. -/
@[simp]
theorem scalarGreenOp_apply (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (j : Set.Icc ζ η × ℝ → ℝ) (hj : Continuous j)
    (ψ : C(Set.Icc ζ η, ℝ)) (τ : Set.Icc ζ η) :
    scalarGreenOp ζ η hζη ξ₁ ξ₂ j hj ψ τ =
      ξ₁ * ((η - τ.1) / (η - ζ)) + ξ₂ * ((τ.1 - ζ) / (η - ζ)) +
        ∫ s in ζ..η,
          greenKernel ζ η τ.1 s * j (Set.projIcc ζ η hζη.le s, ψ (Set.projIcc ζ η hζη.le s)) := by
  rw [scalarGreenOp_def, Calculus.C1IccMap.toContinuousMap_apply, greenForcingC1_apply]; rfl

/-- Every fixed point of `scalarGreenOp` in $C[\zeta, \eta]$ solves `IsScalarBVPSolution`. -/
theorem isScalarBVPSolution_of_isFixedPt_scalarGreenOp {ζ η : ℝ} {hζη : ζ < η} {ξ₁ ξ₂ : ℝ}
    {j : Set.Icc ζ η × ℝ → ℝ} {hj : Continuous j} {ψ : C(Set.Icc ζ η, ℝ)}
    (hfp : Function.IsFixedPt (scalarGreenOp ζ η hζη ξ₁ ξ₂ j hj) ψ) :
    IsScalarBVPSolution ζ η hζη ξ₁ ξ₂ j ψ := by
  let f : C(Set.Icc ζ η, ℝ) := ⟨fun t ↦ j (t, ψ t), hj.comp (continuous_id.prodMk ψ.continuous)⟩
  have hfun : (fun s ↦ ψ (Set.projIcc ζ η hζη.le s)) =
      fun s ↦ greenForcingC1 ζ η hζη ξ₁ ξ₂ f (Set.projIcc ζ η hζη.le s) := by
    ext s
    have hval := DFunLike.congr_fun hfp (Set.projIcc ζ η hζη.le s)
    rw [scalarGreenOp_def, Calculus.C1IccMap.toContinuousMap_apply] at hval
    exact hval.symm
  obtain ⟨hc2, hode⟩ := contDiffOn_two_and_iteratedDerivWithin_greenForcingC1 ζ η hζη ξ₁ ξ₂ f
  rw [isScalarBVPSolution_iff, hfun]
  refine ⟨hc2, hode, ?_, ?_⟩
  · have h := DFunLike.congr_fun hfp ⟨ζ, Set.left_mem_Icc.mpr hζη.le⟩
    rw [← h, scalarGreenOp_def, Calculus.C1IccMap.toContinuousMap_apply,
      greenForcingC1_left_endpoint]
  · have h := DFunLike.congr_fun hfp ⟨η, Set.right_mem_Icc.mpr hζη.le⟩
    rw [← h, scalarGreenOp_def, Calculus.C1IccMap.toContinuousMap_apply,
      greenForcingC1_right_endpoint]

/-- Every classical $C^2[\zeta, \eta]$ solution of `IsScalarBVPSolution` lifts to a fixed point
of `scalarGreenOp` in $C[\zeta, \eta]$. -/
theorem exists_isFixedPt_scalarGreenOp_of_isScalarBVPSolution {ζ η : ℝ} {hζη : ζ < η}
    {ξ₁ ξ₂ : ℝ} {j : Set.Icc ζ η × ℝ → ℝ} (hj : Continuous j) {φ : Set.Icc ζ η → ℝ}
    (hφ : IsScalarBVPSolution ζ η hζη ξ₁ ξ₂ j φ) :
    ∃ ψ : C(Set.Icc ζ η, ℝ),
      ⇑ψ = φ ∧ Function.IsFixedPt (scalarGreenOp ζ η hζη ξ₁ ξ₂ j hj) ψ := by
  rcases isScalarBVPSolution_iff.mp hφ with ⟨hc2, hode, hζ, hη⟩
  have hcont_φ : Continuous φ :=
    (hc2.continuousOn.comp_continuous continuous_subtype_val Subtype.prop).congr fun τ ↦ by simp
  let ψ : C(Set.Icc ζ η, ℝ) := ⟨φ, hcont_φ⟩
  refine ⟨ψ, rfl, ?_⟩
  ext τ
  let f : C(Set.Icc ζ η, ℝ) := ⟨fun t ↦ j (t, ψ t), hj.comp (continuous_id.prodMk ψ.continuous)⟩
  have heq := eq_greenForcingC1_of_contDiffOn_two hζη ξ₁ ξ₂ f hc2 hode
    (by simpa using hζ) (by simpa using hη) τ
  rw [scalarGreenOp_def, Calculus.C1IccMap.toContinuousMap_apply, ← heq]; simp [ψ]

end Papers.arxiv_2607_01261
