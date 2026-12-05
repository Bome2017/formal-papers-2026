module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Dong, Prakirt Raj Jhunjhunwala, Yash
   Kanoria, "Right-Sizing Communication and Recommendation Set Size in AI-Assisted Search",
   arXiv:2605.23944 (v1), https://arxiv.org/abs/2605.23944v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
/-!
# Large-Deviations Rate Function and Asymptotic Utility

Deterministic theory and calculus of $I_\rho(w, x)$, $V_\rho(w, x)$, $f(\rho, \alpha)$, and
$J_\rho(t)$ from Jing Dong, Prakirt Raj Jhunjhunwala, and Yash Kanoria, *Right-Sizing
Communication and Recommendation Set Size in AI-Assisted Search*, `arXiv:2605.23944v1`
(Sections 3.2, 4, and Appendix proofs), proved under standard Lean axioms.
-/
public section
noncomputable section
namespace Papers.arxiv_2605_23944
open Set Filter
open scoped Topology
/-! ### Core Definitions -/
/-- Simplified product utility $V_\rho(w, x) = \rho w + \sqrt{1-\rho^2}\sqrt{1-w^2} x$. -/
def simplifiedUtil (ρ w x : ℝ) : ℝ := ρ * w + Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - w ^ 2) * x
theorem simplifiedUtil_def : simplifiedUtil =
    fun ρ w x ↦ ρ * w + Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - w ^ 2) * x := by rfl
@[simp] theorem simplifiedUtil_apply (ρ w x : ℝ) :
    simplifiedUtil ρ w x = ρ * w + Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - w ^ 2) * x := by rfl
/-- One-dimensional fidelity rate function component in $w$. -/
def rateFun1D (ρ w : ℝ) : ℝ := -(ρ * (w - ρ)) / (1 - ρ ^ 2) -
  (1 / 2 : ℝ) * Real.log (1 - w ^ 2) + (1 / 2 : ℝ) * Real.log (1 - ρ ^ 2)
theorem rateFun1D_def : rateFun1D = fun ρ w ↦ -(ρ * (w - ρ)) / (1 - ρ ^ 2) -
    (1 / 2 : ℝ) * Real.log (1 - w ^ 2) + (1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) := by rfl
@[simp] theorem rateFun1D_apply (ρ w : ℝ) : rateFun1D ρ w = -(ρ * (w - ρ)) / (1 - ρ ^ 2) -
    (1 / 2 : ℝ) * Real.log (1 - w ^ 2) + (1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) := by rfl
/-- Orthogonal rate function $I(x) = -\frac{1}{2}\log(1 - x^2)$. -/
def orthRateFun (x : ℝ) : ℝ := -(1 / 2 : ℝ) * Real.log (1 - x ^ 2)
theorem orthRateFun_def : orthRateFun = fun x ↦ -(1 / 2 : ℝ) * Real.log (1 - x ^ 2) := by rfl
@[simp] theorem orthRateFun_apply (x : ℝ) :
    orthRateFun x = -(1 / 2 : ℝ) * Real.log (1 - x ^ 2) := by rfl
/-- Joint large-deviations rate function $I_\rho(w, x)$ on $(-1, 1)^2$. -/
def rateFun (ρ w x : ℝ) : ℝ := -(ρ * (w - ρ)) / (1 - ρ ^ 2) -
  (1 / 2 : ℝ) * Real.log (1 - w ^ 2) - (1 / 2 : ℝ) * Real.log (1 - x ^ 2) +
  (1 / 2 : ℝ) * Real.log (1 - ρ ^ 2)
theorem rateFun_def : rateFun = fun ρ w x ↦ -(ρ * (w - ρ)) / (1 - ρ ^ 2) -
    (1 / 2 : ℝ) * Real.log (1 - w ^ 2) - (1 / 2 : ℝ) * Real.log (1 - x ^ 2) +
    (1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) := by rfl
@[simp] theorem rateFun_apply (ρ w x : ℝ) : rateFun ρ w x = -(ρ * (w - ρ)) / (1 - ρ ^ 2) -
    (1 / 2 : ℝ) * Real.log (1 - w ^ 2) - (1 / 2 : ℝ) * Real.log (1 - x ^ 2) +
    (1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) := by rfl
/-- Asymptotic product utility $f(\rho, \alpha)$ over $\{I_\rho \le \alpha\}$ in $(-1, 1)^2$. -/
def asympUtility (ρ α : ℝ) : ℝ := sSup ((fun p : ℝ × ℝ ↦ simplifiedUtil ρ p.1 p.2) ''
  {p : ℝ × ℝ | p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧ rateFun ρ p.1 p.2 ≤ α})
theorem asympUtility_def : asympUtility = fun ρ α ↦
    sSup ((fun p : ℝ × ℝ ↦ simplifiedUtil ρ p.1 p.2) ''
      {p : ℝ × ℝ | p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧ rateFun ρ p.1 p.2 ≤ α}) := by rfl
/-- Minimum rate $J_\rho(t)$ required for simplified utility at least $t$ on $(-1, 1)^2$. -/
def minRate (ρ t : ℝ) : ℝ := sInf ((fun p : ℝ × ℝ ↦ rateFun ρ p.1 p.2) ''
  {p : ℝ × ℝ | p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧ t ≤ simplifiedUtil ρ p.1 p.2})
theorem minRate_def : minRate = fun ρ t ↦ sInf ((fun p : ℝ × ℝ ↦ rateFun ρ p.1 p.2) ''
    {p : ℝ × ℝ | p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧ t ≤ simplifiedUtil ρ p.1 p.2}) := by rfl
/-- Branch-free optimal transverse coordinate $q^*(\rho, v)$ in the rotated unit disk. -/
def qOpt (ρ v : ℝ) : ℝ := 2 * (1 - v ^ 2) * (ρ / Real.sqrt (1 - ρ ^ 2)) /
  (Real.sqrt (1 + 4 * (ρ ^ 2 / (1 - ρ ^ 2)) * (1 - v ^ 2)) + 1)
theorem qOpt_def : qOpt = fun ρ v ↦ 2 * (1 - v ^ 2) * (ρ / Real.sqrt (1 - ρ ^ 2)) /
    (Real.sqrt (1 + 4 * (ρ ^ 2 / (1 - ρ ^ 2)) * (1 - v ^ 2)) + 1) := by rfl
/-- Explicit closed-form minimum rate $J_\rho^{\mathrm{exp}}(v)$ for $v \in [\rho^2, 1)$. -/
def minRateExplicit (ρ v : ℝ) : ℝ :=
  (ρ ^ 2 / (1 - ρ ^ 2)) * (1 - v) - (ρ / Real.sqrt (1 - ρ ^ 2)) * qOpt ρ v -
    (1 / 2 : ℝ) * Real.log (1 - v ^ 2 - qOpt ρ v ^ 2) + (1 / 2 : ℝ) * Real.log (1 - ρ ^ 2)
theorem minRateExplicit_def : minRateExplicit = fun ρ v ↦ (ρ ^ 2 / (1 - ρ ^ 2)) * (1 - v) -
    (ρ / Real.sqrt (1 - ρ ^ 2)) * qOpt ρ v - (1 / 2 : ℝ) * Real.log (1 - v ^ 2 - qOpt ρ v ^ 2) +
    (1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) := by rfl
/-- Unique boundary minimizer $(w_t, x_t) \in (-1, 1)^2$ at utility level $t \in [\rho^2, 1)$. -/
def optBoundaryPt (ρ t : ℝ) : ℝ × ℝ :=
  let w := ρ * t + Real.sqrt (1 - ρ ^ 2) * qOpt ρ t
  (w, (Real.sqrt (1 - ρ ^ 2) * t - ρ * qOpt ρ t) / Real.sqrt (1 - w ^ 2))
theorem optBoundaryPt_def : optBoundaryPt = fun ρ t ↦
    let w := ρ * t + Real.sqrt (1 - ρ ^ 2) * qOpt ρ t
    (w, (Real.sqrt (1 - ρ ^ 2) * t - ρ * qOpt ρ t) / Real.sqrt (1 - w ^ 2)) := by rfl
/-! ### Nonnegativity, Zero Locus, and Utility Bounds -/
/-- The joint rate function splits additively into `rateFun1D` and `orthRateFun`. -/
theorem rateFun_eq_add (ρ w x : ℝ) : rateFun ρ w x = rateFun1D ρ w + orthRateFun x := by
  simp only [rateFun_apply, rateFun1D_apply, orthRateFun_apply]; ring
private lemma one_sub_sq_pos {u : ℝ} (hu : u ∈ Ioo (-1) 1) : 0 < 1 - u ^ 2 := by
  nlinarith [hu.1, hu.2]
private lemma one_sub_sq_pos_of_Ico {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) : 0 < 1 - ρ ^ 2 := by
  nlinarith [hρ.1, hρ.2]
/-- `orthRateFun` is nonnegative on $(-1, 1)$. -/
theorem orthRateFun_nonneg {x : ℝ} (hx : x ∈ Ioo (-1) 1) : 0 ≤ orthRateFun x := by
  have hlog := Real.log_nonpos (one_sub_sq_pos hx).le (by nlinarith)
  simp only [orthRateFun_apply]; linarith
/-- On $(-1, 1)$, `orthRateFun x = 0` holds if and only if `x = 0`. -/
theorem orthRateFun_eq_zero_iff {x : ℝ} (hx : x ∈ Ioo (-1) 1) : orthRateFun x = 0 ↔ x = 0 := by
  have h1 := one_sub_sq_pos hx; simp only [orthRateFun_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have heq := congrArg Real.exp (show Real.log (1 - x ^ 2) = 0 by linarith)
  rw [Real.exp_log h1, Real.exp_zero] at heq; nlinarith
private lemma sq_div_le_rateFun1D {ρ w : ℝ} (hρ : ρ ∈ Ico 0 1) (hw : w ∈ Ioo (-1) 1) :
    (w - ρ) ^ 2 / (2 * (1 - ρ ^ 2)) ≤ rateFun1D ρ w := by
  have h1ρ := one_sub_sq_pos_of_Ico hρ; have h1w := one_sub_sq_pos hw
  have hlog := Real.log_le_sub_one_of_pos (div_pos h1w h1ρ)
  rw [Real.log_div h1w.ne' h1ρ.ne'] at hlog
  have hdiff : -(ρ * (w - ρ)) / (1 - ρ ^ 2) - (1 / 2 : ℝ) * ((1 - w ^ 2) / (1 - ρ ^ 2) - 1) =
      (w - ρ) ^ 2 / (2 * (1 - ρ ^ 2)) := by field_simp [h1ρ.ne']; ring
  simp only [rateFun1D_apply]; linarith
/-- `rateFun1D` is nonnegative for $\rho \in [0, 1)$ and $w \in (-1, 1)$. -/
theorem rateFun1D_nonneg {ρ w : ℝ} (hρ : ρ ∈ Ico 0 1) (hw : w ∈ Ioo (-1) 1) :
    0 ≤ rateFun1D ρ w := by
  have := one_sub_sq_pos_of_Ico hρ
  exact (by positivity : 0 ≤ (w - ρ) ^ 2 / (2 * (1 - ρ ^ 2))).trans (sq_div_le_rateFun1D hρ hw)
/-- For $\rho \in [0, 1)$ and $w \in (-1, 1)$, `rateFun1D ρ w = 0` iff `w = ρ`. -/
theorem rateFun1D_eq_zero_iff {ρ w : ℝ} (hρ : ρ ∈ Ico 0 1) (hw : w ∈ Ioo (-1) 1) :
    rateFun1D ρ w = 0 ↔ w = ρ := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by simp [h, rateFun1D_apply]⟩
  linarith [sq_div_le_rateFun1D hρ hw, div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    (by linarith [one_sub_sq_pos_of_Ico hρ] : 0 < 2 * (1 - ρ ^ 2))]
/-- `rateFun` is nonnegative on $(-1, 1)^2$ for $\rho \in [0, 1)$. -/
theorem rateFun_nonneg {ρ w x : ℝ} (hρ : ρ ∈ Ico 0 1) (hw : w ∈ Ioo (-1) 1)
    (hx : x ∈ Ioo (-1) 1) : 0 ≤ rateFun ρ w x := by
  rw [rateFun_eq_add]; exact add_nonneg (rateFun1D_nonneg hρ hw) (orthRateFun_nonneg hx)
/-- On $(-1, 1)^2$ with $\rho \in [0, 1)$, `rateFun ρ w x = 0` iff `w = ρ ∧ x = 0`. -/
theorem rateFun_eq_zero_iff {ρ w x : ℝ} (hρ : ρ ∈ Ico 0 1) (hw : w ∈ Ioo (-1) 1)
    (hx : x ∈ Ioo (-1) 1) : rateFun ρ w x = 0 ↔ w = ρ ∧ x = 0 := by
  rw [rateFun_eq_add, add_eq_zero_iff_of_nonneg (rateFun1D_nonneg hρ hw) (orthRateFun_nonneg hx),
    rateFun1D_eq_zero_iff hρ hw, orthRateFun_eq_zero_iff hx]
/-- At $(w, x) = (\rho, 0)$, the joint rate function vanishes. -/
theorem rateFun_self_zero (ρ : ℝ) : rateFun ρ ρ 0 = 0 := by simp [rateFun_apply]
/-- At $(w, x) = (\rho, 0)$, the simplified utility equals $\rho^2$. -/
theorem simplifiedUtil_self_zero (ρ : ℝ) : simplifiedUtil ρ ρ 0 = ρ ^ 2 := by
  simp [simplifiedUtil_apply, sq]
private lemma rotated_sq_sum_eq_one {ρ w x : ℝ} (hρ : ρ ∈ Ico 0 1) (hw : w ∈ Ioo (-1) 1) :
    (simplifiedUtil ρ w x) ^ 2 +
      (Real.sqrt (1 - ρ ^ 2) * w - ρ * Real.sqrt (1 - w ^ 2) * x) ^ 2 +
      (1 - w ^ 2) * (1 - x ^ 2) = 1 := by
  have hsρ := Real.sq_sqrt (one_sub_sq_pos_of_Ico hρ).le
  have hsw := Real.sq_sqrt (one_sub_sq_pos hw).le; simp only [simplifiedUtil_apply]
  linear_combination (w ^ 2 + Real.sqrt (1 - w ^ 2) ^ 2 * x ^ 2) * hsρ + x ^ 2 * hsw
/-- On $(-1, 1)^2$ for $\rho \in [0, 1)$, simplified utility satisfies $|V_\rho(w, x)| < 1$. -/
theorem simplifiedUtil_abs_lt_one {ρ w x : ℝ} (hρ : ρ ∈ Ico 0 1) (hw : w ∈ Ioo (-1) 1)
    (hx : x ∈ Ioo (-1) 1) : |simplifiedUtil ρ w x| < 1 := by
  have hsq := rotated_sq_sum_eq_one (x := x) hρ hw
  have hpos := mul_pos (one_sub_sq_pos hw) (one_sub_sq_pos hx)
  have hnn := sq_nonneg (Real.sqrt (1 - ρ ^ 2) * w - ρ * Real.sqrt (1 - w ^ 2) * x)
  rw [abs_lt]; constructor <;> nlinarith
/-! ### Sublevel Compactness and Attainment -/
/-- Sublevel sets $\{I_\rho(w, x) \le \alpha\}$ in $(-1, 1)^2$ lie in $[-r, r]^2$ ($r < 1$). -/
theorem rateFun_sublevel_subset_closed_box {ρ α : ℝ} (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) :
    ∃ r ∈ Ico 0 1, ∀ w ∈ Ioo (-1) 1, ∀ x ∈ Ioo (-1) 1,
      rateFun ρ w x ≤ α → w ∈ Icc (-r) r ∧ x ∈ Icc (-r) r := by
  have h1ρ := one_sub_sq_pos_of_Ico hρ; have h1ρ_le : 1 - ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
  let δ : ℝ := (1 - ρ ^ 2) * Real.exp (-2 * (α + 1)); let r : ℝ := Real.sqrt (1 - δ)
  have hexp_pos := Real.exp_pos (-2 * (α + 1)); have hδ_pos : 0 < δ := mul_pos h1ρ hexp_pos
  have hexp_le : Real.exp (-2 * (α + 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hδ_le : δ ≤ 1 := (mul_le_of_le_one_left hexp_pos.le h1ρ_le).trans hexp_le
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _; have hr_sq : r ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  refine ⟨r, ⟨hr0, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)⟩,
    fun w hw x hx hI ↦ ?_⟩
  rw [rateFun_eq_add] at hI
  have hlin := (div_le_one h1ρ).mpr (show ρ * (w - ρ) ≤ 1 - ρ ^ 2 by
    nlinarith [hρ.1, hρ.2, hw.1, hw.2])
  have hw_b : δ ≤ 1 - w ^ 2 := by
    have hIw : rateFun1D ρ w ≤ α := by linarith [orthRateFun_nonneg hx]
    have h := Real.exp_le_exp.mpr (show Real.log (1 - ρ ^ 2) + (-2 * (α + 1)) ≤
      Real.log (1 - w ^ 2) by simp only [rateFun1D_apply, neg_div] at hIw; linarith)
    rwa [Real.exp_add, Real.exp_log h1ρ, Real.exp_log (one_sub_sq_pos hw)] at h
  have hx_b : δ ≤ 1 - x ^ 2 := by
    have hIx : orthRateFun x ≤ α := by linarith [rateFun1D_nonneg hρ hw]
    have h := Real.exp_le_exp.mpr (show -2 * (α + 1) ≤ Real.log (1 - x ^ 2) by
      simp only [orthRateFun_apply] at hIx; linarith)
    rw [Real.exp_log (one_sub_sq_pos hx)] at h
    exact (mul_le_of_le_one_left hexp_pos.le h1ρ_le).trans h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (by_contra!; nlinarith)
/-- For $\rho \in [0, 1)$ and $\alpha \ge 0$, the sublevel set of `rateFun` is nonempty. -/
theorem rateFun_sublevel_nonempty {ρ α : ℝ} (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) :
    {p : ℝ × ℝ | p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧ rateFun ρ p.1 p.2 ≤ α}.Nonempty :=
  ⟨(ρ, 0), ⟨by linarith [hρ.1], hρ.2⟩, ⟨by norm_num, by norm_num⟩, by simp [hα]⟩
/-- For $\rho \in [0, 1)$ and $\alpha \ge 0$, the sublevel set of `rateFun` is compact. -/
theorem isCompact_rateFun_sublevel {ρ α : ℝ} (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) :
    IsCompact {p : ℝ × ℝ | p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧ rateFun ρ p.1 p.2 ≤ α} := by
  obtain ⟨r, ⟨hr0, hr1⟩, hbox⟩ := rateFun_sublevel_subset_closed_box hρ hα
  let K : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-r) r
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have heq : {p : ℝ × ℝ | p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧ rateFun ρ p.1 p.2 ≤ α} =
      K ∩ (fun p : ℝ × ℝ ↦ rateFun ρ p.1 p.2) ⁻¹' Iic α := by
    ext ⟨w, x⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Icc, mem_Ioo, mem_preimage, mem_Iic, K]
    exact ⟨fun ⟨hw, hx, hI⟩ ↦ ⟨hbox w hw x hx hI, hI⟩,
      fun ⟨⟨hw, hx⟩, hI⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hI⟩⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ rateFun ρ p.1 p.2) K := by
    refine continuousOn_of_forall_continuousAt fun p hp ↦ ?_
    have hρ0 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_Ico hρ).ne'
    have hw0 : 1 - p.1 ^ 2 ≠ 0 := by nlinarith [hp.1.1, hp.1.2]
    have hx0 : 1 - p.2 ^ 2 ≠ 0 := by nlinarith [hp.2.1, hp.2.2]
    have hc1 := (show DifferentiableAt ℝ (rateFun1D ρ) p.1 by rw [rateFun1D_def]; fun_prop
      ).continuousAt.comp (f := Prod.fst) continuous_fst.continuousAt
    have hc2 := (show DifferentiableAt ℝ orthRateFun p.2 by rw [orthRateFun_def]; fun_prop
      ).continuousAt.comp (f := Prod.snd) continuous_snd.continuousAt
    rw [show (fun q : ℝ × ℝ ↦ rateFun ρ q.1 q.2) = fun q ↦ rateFun1D ρ q.1 + orthRateFun q.2
      by ext; exact rateFun_eq_add _ _ _]
    exact hc1.add hc2
  rw [heq]; exact hK.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic) inter_subset_left
private lemma continuous_simplifiedUtil_uncurry (ρ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ simplifiedUtil ρ p.1 p.2) := by
  simp only [simplifiedUtil_def]; fun_prop
/-- The supremum defining `asympUtility ρ α` is attained on $\{I_\rho \le \alpha\}$. -/
theorem asympUtility_attained {ρ α : ℝ} (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) :
    ∃ p : ℝ × ℝ, p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧ rateFun ρ p.1 p.2 ≤ α ∧
      simplifiedUtil ρ p.1 p.2 = asympUtility ρ α := by
  obtain ⟨p, hp, hsup, -⟩ := (isCompact_rateFun_sublevel hρ hα).exists_sSup_image_eq_and_ge
    (rateFun_sublevel_nonempty hρ hα) (continuous_simplifiedUtil_uncurry ρ).continuousOn
  exact ⟨p, hp.1, hp.2.1, hp.2.2, hsup.symm⟩
/-- For $\rho \in [0, 1)$ and $\alpha \ge 0$, `asympUtility ρ α` lies in $[\rho^2, 1)$. -/
theorem asympUtility_mem_Ico {ρ α : ℝ} (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) :
    asympUtility ρ α ∈ Ico (ρ ^ 2) 1 := by
  have hbdd := (isCompact_rateFun_sublevel hρ hα).bddAbove_image
    (continuous_simplifiedUtil_uncurry ρ).continuousOn
  refine ⟨?_, ?_⟩
  · rw [asympUtility_def, ← simplifiedUtil_self_zero ρ]
    exact le_csSup hbdd ⟨(ρ, 0),
      ⟨⟨by linarith [hρ.1], hρ.2⟩, ⟨by norm_num, by norm_num⟩, by simp [hα]⟩, rfl⟩
  · obtain ⟨p, hp1, hp2, -, hval⟩ := asympUtility_attained hρ hα
    rw [← hval]; exact (abs_lt.mp (simplifiedUtil_abs_lt_one hρ hp1 hp2)).2
/-! ### Rotated Disk Representation and Transverse Optimality -/
private def qOptDenom (ρ v : ℝ) : ℝ := Real.sqrt (1 + 4 * (ρ ^ 2 / (1 - ρ ^ 2)) * (1 - v ^ 2)) + 1
private lemma qOptDenom_pos {ρ v : ℝ} (hρ : ρ ∈ Ico 0 1) (hv : v ∈ Ioo (-1) 1) :
    0 < qOptDenom ρ v := by
  have := one_sub_sq_pos_of_Ico hρ; have := one_sub_sq_pos hv; dsimp [qOptDenom]; positivity
private lemma one_sub_sq_sub_qOpt_sq_eq {ρ v : ℝ} (hρ : ρ ∈ Ico 0 1) (hv : v ∈ Ioo (-1) 1) :
    1 - v ^ 2 - qOpt ρ v ^ 2 = 2 * (1 - v ^ 2) / qOptDenom ρ v := by
  have h1ρ := one_sub_sq_pos_of_Ico hρ; have h1v := one_sub_sq_pos hv
  have hD := qOptDenom_pos hρ hv; have hsρ := Real.sq_sqrt h1ρ.le
  have hrad : 0 ≤ 1 + 4 * (ρ ^ 2 / (1 - ρ ^ 2)) * (1 - v ^ 2) := by positivity
  have hident : qOptDenom ρ v * (qOptDenom ρ v - 2) =
      4 * (ρ ^ 2 / (1 - ρ ^ 2)) * (1 - v ^ 2) := by
    have h := Real.sq_sqrt hrad; dsimp [qOptDenom]; linear_combination h
  have hsq : qOpt ρ v ^ 2 = (1 - v ^ 2) * (qOptDenom ρ v - 2) / qOptDenom ρ v := by
    have hnum : (2 * (1 - v ^ 2) * (ρ / Real.sqrt (1 - ρ ^ 2))) ^ 2 =
        (1 - v ^ 2) * (4 * (ρ ^ 2 / (1 - ρ ^ 2)) * (1 - v ^ 2)) := by
      rw [mul_pow, div_pow, hsρ]; ring
    change (2 * (1 - v ^ 2) * (ρ / Real.sqrt (1 - ρ ^ 2)) / qOptDenom ρ v) ^ 2 = _
    rw [div_pow, hnum, ← hident]; field_simp [hD.ne']
  rw [hsq]; field_simp [hD.ne']; ring
/-- `qOpt ρ v` is nonnegative for $\rho \in [0, 1)$ and $v \in (-1, 1)$. -/
theorem qOpt_nonneg {ρ v : ℝ} (hρ : ρ ∈ Ico 0 1) (hv : v ∈ Ioo (-1) 1) : 0 ≤ qOpt ρ v := by
  have := hρ.1; have := one_sub_sq_pos_of_Ico hρ
  have := one_sub_sq_pos hv; have := qOptDenom_pos hρ hv
  change 0 ≤ 2 * (1 - v ^ 2) * (ρ / Real.sqrt (1 - ρ ^ 2)) / qOptDenom ρ v; positivity
/-- For $\rho \in [0, 1)$ and $v \in (-1, 1)$, $(v, q^*(\rho, v))$ lies inside the open disk. -/
theorem one_sub_sq_sub_qOpt_sq_pos {ρ v : ℝ} (hρ : ρ ∈ Ico 0 1) (hv : v ∈ Ioo (-1) 1) :
    0 < 1 - v ^ 2 - qOpt ρ v ^ 2 := by
  rw [one_sub_sq_sub_qOpt_sq_eq hρ hv]
  exact div_pos (by linarith [one_sub_sq_pos hv]) (qOptDenom_pos hρ hv)
/-- First-order optimality identity satisfied by `qOpt ρ v`. -/
theorem qOpt_foc {ρ v : ℝ} (hρ : ρ ∈ Ico 0 1) (hv : v ∈ Ioo (-1) 1) :
    ρ / Real.sqrt (1 - ρ ^ 2) * (1 - v ^ 2 - qOpt ρ v ^ 2) = qOpt ρ v := by
  rw [one_sub_sq_sub_qOpt_sq_eq hρ hv, qOpt_def]; dsimp [qOptDenom]; ring
private lemma rot_inv {ρ a b : ℝ} (hρ : ρ ∈ Ico 0 1) :
    let s := Real.sqrt (1 - ρ ^ 2)
    ρ * (ρ * a + s * b) + s * (s * a - ρ * b) = a ∧
      s * (ρ * a + s * b) - ρ * (s * a - ρ * b) = b := by
  have hs := Real.sq_sqrt (one_sub_sq_pos_of_Ico hρ).le
  exact ⟨by linear_combination a * hs, by linear_combination b * hs⟩
/-- Representation of `rateFun` in the rotated disk coordinates $(v, q)$. -/
theorem rateFun_eq_rotated {ρ w x : ℝ} (hρ : ρ ∈ Ico 0 1) (hw : w ∈ Ioo (-1) 1)
    (hx : x ∈ Ioo (-1) 1) :
    let v := simplifiedUtil ρ w x
    let q := Real.sqrt (1 - ρ ^ 2) * w - ρ * Real.sqrt (1 - w ^ 2) * x
    v ^ 2 + q ^ 2 < 1 ∧
      rateFun ρ w x = (ρ ^ 2 / (1 - ρ ^ 2)) * (1 - v) - (ρ / Real.sqrt (1 - ρ ^ 2)) * q -
        (1 / 2 : ℝ) * Real.log (1 - v ^ 2 - q ^ 2) + (1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) := by
  intro v q; have h1ρ := one_sub_sq_pos_of_Ico hρ; have h1w := one_sub_sq_pos hw
  have h1x := one_sub_sq_pos hx; set s := Real.sqrt (1 - ρ ^ 2)
  have hs : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1ρ.le; have hs_pos := Real.sqrt_pos.mpr h1ρ
  have hsum : v ^ 2 + q ^ 2 + (1 - w ^ 2) * (1 - x ^ 2) = 1 := rotated_sq_sum_eq_one hρ hw
  refine ⟨by nlinarith [mul_pos h1w h1x], ?_⟩
  have hw_rec : w = ρ * v + s * q := by
    simpa only [v, q, s, simplifiedUtil_apply, mul_assoc] using
      (rot_inv (a := w) (b := Real.sqrt (1 - w ^ 2) * x) hρ).1.symm
  have hlin : -(ρ * (w - ρ)) / (1 - ρ ^ 2) = (ρ ^ 2 / (1 - ρ ^ 2)) * (1 - v) - (ρ / s) * q := by
    rw [hw_rec, ← hs]; field_simp [hs_pos.ne']; ring
  have hlog : Real.log (1 - v ^ 2 - q ^ 2) = Real.log (1 - w ^ 2) + Real.log (1 - x ^ 2) := by
    rw [show 1 - v ^ 2 - q ^ 2 = (1 - w ^ 2) * (1 - x ^ 2) by linarith,
      Real.log_mul h1w.ne' h1x.ne']
  rw [rateFun_apply, hlin, hlog]; ring
/-- Transverse optimality of `qOpt ρ v` on $\{q \mid v^2 + q^2 < 1\}$. -/
theorem minRateExplicit_le_of_sq_add_sq_lt_one {ρ v q : ℝ} (hρ : ρ ∈ Ico 0 1)
    (hvq : v ^ 2 + q ^ 2 < 1) :
    minRateExplicit ρ v ≤ (ρ ^ 2 / (1 - ρ ^ 2)) * (1 - v) - (ρ / Real.sqrt (1 - ρ ^ 2)) * q -
      (1 / 2 : ℝ) * Real.log (1 - v ^ 2 - q ^ 2) + (1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) ∧
      (((ρ ^ 2 / (1 - ρ ^ 2)) * (1 - v) - (ρ / Real.sqrt (1 - ρ ^ 2)) * q -
        (1 / 2 : ℝ) * Real.log (1 - v ^ 2 - q ^ 2) + (1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) =
          minRateExplicit ρ v) ↔ q = qOpt ρ v) := by
  have hv : v ∈ Ioo (-1) 1 := by constructor <;> nlinarith [sq_nonneg q]
  have hu0 := one_sub_sq_sub_qOpt_sq_pos hρ hv; have hu1 : 0 < 1 - v ^ 2 - q ^ 2 := by linarith
  have hfoc : ρ / Real.sqrt (1 - ρ ^ 2) = qOpt ρ v / (1 - v ^ 2 - qOpt ρ v ^ 2) :=
    (eq_div_iff hu0.ne').mpr (qOpt_foc hρ hv)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hu1 hu0)
  rw [Real.log_div hu1.ne' hu0.ne'] at hlog
  have halg : -(qOpt ρ v / (1 - v ^ 2 - qOpt ρ v ^ 2)) * (q - qOpt ρ v) -
      (1 / 2 : ℝ) * ((1 - v ^ 2 - q ^ 2) / (1 - v ^ 2 - qOpt ρ v ^ 2) - 1) =
      (q - qOpt ρ v) ^ 2 / (2 * (1 - v ^ 2 - qOpt ρ v ^ 2)) := by field_simp [hu0.ne']; ring
  have hge : (q - qOpt ρ v) ^ 2 / (2 * (1 - v ^ 2 - qOpt ρ v ^ 2)) ≤
      ((ρ ^ 2 / (1 - ρ ^ 2)) * (1 - v) - (ρ / Real.sqrt (1 - ρ ^ 2)) * q -
        (1 / 2 : ℝ) * Real.log (1 - v ^ 2 - q ^ 2) + (1 / 2 : ℝ) * Real.log (1 - ρ ^ 2)) -
        minRateExplicit ρ v := by rw [minRateExplicit_def]; dsimp only; rw [hfoc]; linarith
  have hnn : 0 ≤ (q - qOpt ρ v) ^ 2 / (2 * (1 - v ^ 2 - qOpt ρ v ^ 2)) := by positivity
  refine ⟨by linarith, ⟨fun heq ↦ by_contra fun hne ↦ ?_, fun h ↦ by rw [h, minRateExplicit_def]⟩⟩
  linarith [div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    (by linarith : 0 < 2 * (1 - v ^ 2 - qOpt ρ v ^ 2))]
/-! ### Calculus, Monotonicity, and Quadratic Growth of `minRateExplicit` -/
private lemma qOpt_at_sq {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    qOpt ρ (ρ ^ 2) = ρ * Real.sqrt (1 - ρ ^ 2) := by
  have h1ρ := one_sub_sq_pos_of_Ico hρ; have hs := Real.sq_sqrt h1ρ.le
  have hs_ne := (Real.sqrt_pos.mpr h1ρ).ne'; have hden : (1 + 2 * ρ ^ 2) + 1 ≠ 0 := by positivity
  have hrad : 1 + 4 * (ρ ^ 2 / (1 - ρ ^ 2)) * (1 - (ρ ^ 2) ^ 2) = (1 + 2 * ρ ^ 2) ^ 2 := by
    field_simp [h1ρ.ne']; ring
  rw [qOpt_def]; dsimp only; rw [hrad, Real.sqrt_sq (by positivity), div_eq_iff hden,
    ← mul_div_assoc, div_eq_iff hs_ne]
  rw [show ρ * Real.sqrt (1 - ρ ^ 2) * (1 + 2 * ρ ^ 2 + 1) * Real.sqrt (1 - ρ ^ 2) =
    ρ * (1 + 2 * ρ ^ 2 + 1) * Real.sqrt (1 - ρ ^ 2) ^ 2 by ring, hs]; ring
private lemma one_sub_sq_sub_qOpt_sq_at_sq {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    1 - (ρ ^ 2) ^ 2 - qOpt ρ (ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := by
  rw [qOpt_at_sq hρ, mul_pow, Real.sq_sqrt (one_sub_sq_pos_of_Ico hρ).le]; ring
private lemma minRateExplicit_at_sq {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    minRateExplicit ρ (ρ ^ 2) = 0 := by
  have h1ρ := one_sub_sq_pos_of_Ico hρ; have hs_pos := Real.sqrt_pos.mpr h1ρ
  rw [minRateExplicit_def]; dsimp only
  rw [one_sub_sq_sub_qOpt_sq_at_sq hρ, qOpt_at_sq hρ]; field_simp [h1ρ.ne', hs_pos.ne']; ring
private lemma differentiableAt_qOpt {ρ v : ℝ} (hρ : ρ ∈ Ico 0 1) (hv : v ∈ Ioo (-1) 1) :
    DifferentiableAt ℝ (qOpt ρ) v := by
  have := one_sub_sq_pos_of_Ico hρ; have := one_sub_sq_pos hv
  have hrad : 1 + 4 * (ρ ^ 2 / (1 - ρ ^ 2)) * (1 - v ^ 2) ≠ 0 := by positivity
  have hden : Real.sqrt (1 + 4 * (ρ ^ 2 / (1 - ρ ^ 2)) * (1 - v ^ 2)) + 1 ≠ 0 :=
    (qOptDenom_pos hρ hv).ne'
  rw [qOpt_def]; fun_prop
private lemma hasDerivAt_one_sub_sq_sub_qOpt_sq {ρ v : ℝ} (hρ : ρ ∈ Ico 0 1)
    (hv : v ∈ Ioo (-1) 1) :
    HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2 - qOpt ρ y ^ 2)
      (-2 * v - 2 * qOpt ρ v * deriv (qOpt ρ) v) v :=
  (((hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_pow 2 v)).fun_sub
    (((differentiableAt_qOpt hρ hv).hasDerivAt).fun_pow 2)).congr_deriv (by ring)
/-- Derivative of `minRateExplicit ρ` on $(-1, 1)$, via envelope cancellation of `qOpt_foc`. -/
theorem hasDerivAt_minRateExplicit {ρ v : ℝ} (hρ : ρ ∈ Ico 0 1) (hv : v ∈ Ioo (-1) 1) :
    HasDerivAt (minRateExplicit ρ) (-ρ ^ 2 / (1 - ρ ^ 2) + v / (1 - v ^ 2 - qOpt ρ v ^ 2)) v := by
  have hu0 := one_sub_sq_sub_qOpt_sq_pos hρ hv; set q' := deriv (qOpt ρ) v
  set a := ρ / Real.sqrt (1 - ρ ^ 2); set b := ρ ^ 2 / (1 - ρ ^ 2)
  have h1 := ((hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id' v)).const_mul b
  have h2 := (differentiableAt_qOpt hρ hv).hasDerivAt.const_mul a
  have hlog := ((hasDerivAt_one_sub_sq_sub_qOpt_sq hρ hv).log hu0.ne').const_mul (1 / 2 : ℝ)
  have htot := ((h1.fun_sub h2).fun_sub hlog).add_const ((1 / 2 : ℝ) * Real.log (1 - ρ ^ 2))
  have hq_div : qOpt ρ v / (1 - v ^ 2 - qOpt ρ v ^ 2) = a :=
    (div_eq_iff hu0.ne').mpr (qOpt_foc hρ hv).symm
  rw [minRateExplicit_def]; refine htot.congr_deriv ?_
  calc b * (0 - 1) - a * q' -
        (1 / 2 : ℝ) * ((-2 * v - 2 * qOpt ρ v * q') / (1 - v ^ 2 - qOpt ρ v ^ 2))
      = -b + v / (1 - v ^ 2 - qOpt ρ v ^ 2) +
          (qOpt ρ v / (1 - v ^ 2 - qOpt ρ v ^ 2) - a) * q' := by ring
    _ = -ρ ^ 2 / (1 - ρ ^ 2) + v / (1 - v ^ 2 - qOpt ρ v ^ 2) := by rw [hq_div]; dsimp [b]; ring
/-- At $v = \rho^2$, the derivative of `minRateExplicit ρ` vanishes. -/
theorem deriv_minRateExplicit_eq_zero_at_sq {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    -ρ ^ 2 / (1 - ρ ^ 2) + ρ ^ 2 / (1 - (ρ ^ 2) ^ 2 - qOpt ρ (ρ ^ 2) ^ 2) = 0 := by
  rw [one_sub_sq_sub_qOpt_sq_at_sq hρ]; ring
private def minRateSecondDeriv (ρ v : ℝ) : ℝ :=
  let u0 := 1 - v ^ 2 - qOpt ρ v ^ 2
  (1 * u0 - v * (-2 * v - 2 * qOpt ρ v * deriv (qOpt ρ) v)) / u0 ^ 2
private lemma hasDerivAt_slope_and_ge_one {ρ v : ℝ} (hρ : ρ ∈ Ico 0 1) (hv : v ∈ Ioo (-1) 1) :
    1 ≤ minRateSecondDeriv ρ v ∧
      HasDerivAt (fun y : ℝ ↦ -ρ ^ 2 / (1 - ρ ^ 2) + y / (1 - y ^ 2 - qOpt ρ y ^ 2))
        (minRateSecondDeriv ρ v) v := by
  set a := ρ / Real.sqrt (1 - ρ ^ 2); set u0 : ℝ → ℝ := fun y ↦ 1 - y ^ 2 - qOpt ρ y ^ 2
  have hu0_pos : 0 < u0 v := one_sub_sq_sub_qOpt_sq_pos hρ hv
  have hu0_d := hasDerivAt_one_sub_sq_sub_qOpt_sq hρ hv
  have hu0_le : u0 v ≤ 1 := by dsimp [u0]; nlinarith [sq_nonneg v, sq_nonneg (qOpt ρ v)]
  set u0' := -2 * v - 2 * qOpt ρ v * deriv (qOpt ρ) v
  have hev : (fun y ↦ a * u0 y) =ᶠ[𝓝 v] qOpt ρ :=
    eventuallyEq_of_mem (Ioo_mem_nhds hv.1 hv.2) fun y hy ↦ qOpt_foc hρ hy
  have hq := (differentiableAt_qOpt hρ hv).hasDerivAt
  have hq' : deriv (qOpt ρ) v = a * u0' :=
    (hq.congr_of_eventuallyEq hev).unique (hu0_d.const_mul a)
  have hu0'_id : (1 + 2 * a * qOpt ρ v) * u0' = -2 * v := by
    have : u0' = -2 * v - 2 * qOpt ρ v * (a * u0') := by rw [← hq']
    linarith
  have hden_pos : 0 < 1 + 2 * a * qOpt ρ v := by
    have : 0 ≤ a := by dsimp [a]; have := hρ.1; have := one_sub_sq_pos_of_Ico hρ; positivity
    have := qOpt_nonneg hρ hv; positivity
  have hvu0' : 0 ≤ -v * u0' := by
    have : (1 + 2 * a * qOpt ρ v) * (-v * u0') = 2 * v ^ 2 := by linear_combination -v * hu0'_id
    nlinarith [sq_nonneg v]
  refine ⟨?_, ((hasDerivAt_id' v).fun_div hu0_d hu0_pos.ne').const_add (-ρ ^ 2 / (1 - ρ ^ 2))⟩
  dsimp [minRateSecondDeriv, u0, u0'] at *; rw [one_le_div (sq_pos_of_pos hu0_pos)]
  nlinarith [mul_le_of_le_one_left hu0_pos.le hu0_le]
private lemma deriv_minRateExplicit_sub_ge {ρ v₁ v₂ : ℝ} (hρ : ρ ∈ Ico 0 1)
    (hv₁ : v₁ ∈ Ioo (-1) 1) (hv₂ : v₂ ∈ Ioo (-1) 1) (h12 : v₁ ≤ v₂) :
    v₂ - v₁ ≤ (-ρ ^ 2 / (1 - ρ ^ 2) + v₂ / (1 - v₂ ^ 2 - qOpt ρ v₂ ^ 2)) -
      (-ρ ^ 2 / (1 - ρ ^ 2) + v₁ / (1 - v₁ ^ 2 - qOpt ρ v₁ ^ 2)) := by
  let f : ℝ → ℝ := fun y ↦ (-ρ ^ 2 / (1 - ρ ^ 2) + y / (1 - y ^ 2 - qOpt ρ y ^ 2)) - y
  have hdf : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (minRateSecondDeriv ρ y - 1) y := fun y hy ↦
    (hasDerivAt_slope_and_ge_one hρ hy).2.fun_sub (hasDerivAt_id' y)
  have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo (-1) 1)
    (fun y hy ↦ (hdf y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hdf y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy ↦ sub_nonneg.mpr (hasDerivAt_slope_and_ge_one hρ (interior_subset hy)).1)
    hv₁ hv₂ h12
  dsimp [f] at hle; linarith
/-- On $(\rho^2, 1)$, the derivative of `minRateExplicit ρ` is strictly positive. -/
theorem deriv_minRateExplicit_pos {ρ v : ℝ} (hρ : ρ ∈ Ico 0 1) (hv : v ∈ Ioo (ρ ^ 2) 1) :
    0 < -ρ ^ 2 / (1 - ρ ^ 2) + v / (1 - v ^ 2 - qOpt ρ v ^ 2) := by
  have hρ2 : ρ ^ 2 ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith [sq_nonneg ρ], by nlinarith [hρ.1, hρ.2]⟩
  have h := deriv_minRateExplicit_sub_ge hρ hρ2 ⟨by linarith [hρ2.1, hv.1], hv.2⟩ hv.1.le
  rw [deriv_minRateExplicit_eq_zero_at_sq hρ, sub_zero] at h; linarith [hv.1]
private lemma minRateExplicit_sub_ge_half_sq {ρ t₁ t₂ : ℝ} (hρ : ρ ∈ Ico 0 1)
    (ht₁ : ρ ^ 2 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < 1) :
    (1 / 2 : ℝ) * (t₂ - t₁) ^ 2 ≤ minRateExplicit ρ t₂ - minRateExplicit ρ t₁ := by
  have hρ2 : ρ ^ 2 ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith [sq_nonneg ρ], by nlinarith [hρ.1, hρ.2]⟩
  let h : ℝ → ℝ := fun y ↦ minRateExplicit ρ y - (1 / 2 : ℝ) * (y - t₁) ^ 2
  let h' : ℝ → ℝ := fun y ↦ (-ρ ^ 2 / (1 - ρ ^ 2) + y / (1 - y ^ 2 - qOpt ρ y ^ 2)) - (y - t₁)
  have hdh : ∀ y ∈ Ico t₁ 1, HasDerivAt h (h' y) y ∧ 0 ≤ h' y := fun y hy ↦ by
    have hy' : y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hρ2.1, ht₁, hy.1], hy.2⟩
    have hq : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * (z - t₁) ^ 2) (y - t₁) y :=
      ((((hasDerivAt_id' y).sub_const t₁).fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hge := deriv_minRateExplicit_sub_ge hρ hρ2 hy' (ht₁.trans hy.1)
    rw [deriv_minRateExplicit_eq_zero_at_sq hρ, sub_zero] at hge
    exact ⟨(hasDerivAt_minRateExplicit hρ hy').fun_sub hq, by dsimp [h']; linarith [hy.1]⟩
  have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico t₁ 1)
    (fun y hy ↦ (hdh y hy).1.continuousAt.continuousWithinAt)
    (fun y hy ↦ (hdh y (interior_subset hy)).1.hasDerivWithinAt)
    (fun y hy ↦ (hdh y (interior_subset hy)).2) ⟨le_rfl, ht₁₂.trans_lt ht₂⟩ ⟨ht₁₂, ht₂⟩ ht₁₂
  dsimp [h] at hle; linarith
private lemma strictMonoOn_minRateExplicit {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    StrictMonoOn (minRateExplicit ρ) (Ico (ρ ^ 2) 1) := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
  linarith [minRateExplicit_sub_ge_half_sq hρ ht₁.1 hlt.le ht₂.2,
    mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (sq_pos_of_pos (sub_pos.mpr hlt))]
/-! ### Boundary Minimizer and Explicit Formula for `minRate` -/
/-- For $\rho \in [0, 1)$ and $t \in [\rho^2, 1)$, `optBoundaryPt ρ t` lies in $(-1, 1)^2$. -/
theorem optBoundaryPt_mem_Ioo {ρ t : ℝ} (hρ : ρ ∈ Ico 0 1) (ht : t ∈ Ico (ρ ^ 2) 1) :
    (optBoundaryPt ρ t).1 ∈ Ioo (-1) 1 ∧ (optBoundaryPt ρ t).2 ∈ Ioo (-1) 1 := by
  have hsρ := Real.sq_sqrt (one_sub_sq_pos_of_Ico hρ).le
  have hu0 := one_sub_sq_sub_qOpt_sq_pos hρ ⟨by nlinarith [sq_nonneg ρ, ht.1], ht.2⟩
  let w := ρ * t + Real.sqrt (1 - ρ ^ 2) * qOpt ρ t
  let z2 := Real.sqrt (1 - ρ ^ 2) * t - ρ * qOpt ρ t
  have hsum : w ^ 2 + z2 ^ 2 = t ^ 2 + qOpt ρ t ^ 2 := by
    dsimp [w, z2]; linear_combination (t ^ 2 + qOpt ρ t ^ 2) * hsρ
  have h1w : 0 < 1 - w ^ 2 := by nlinarith [sq_nonneg z2]
  have hx_sq : (z2 / Real.sqrt (1 - w ^ 2)) ^ 2 < 1 := by
    rw [div_pow, Real.sq_sqrt h1w.le, div_lt_one h1w]; linarith
  rw [optBoundaryPt_def]; exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
/-- `optBoundaryPt ρ t` achieves simplified utility exactly $t$. -/
theorem simplifiedUtil_optBoundaryPt {ρ t : ℝ} (hρ : ρ ∈ Ico 0 1) (ht : t ∈ Ico (ρ ^ 2) 1) :
    simplifiedUtil ρ (optBoundaryPt ρ t).1 (optBoundaryPt ρ t).2 = t := by
  have hsw := (Real.sqrt_pos.mpr (one_sub_sq_pos (optBoundaryPt_mem_Ioo hρ ht).1)).ne'
  rw [optBoundaryPt_def] at hsw; dsimp only at hsw
  rw [simplifiedUtil_apply, optBoundaryPt_def]; dsimp only; rw [mul_assoc, mul_div_cancel₀ _ hsw]
  exact (rot_inv (a := t) (b := qOpt ρ t) hρ).1
private lemma rateFun_optBoundaryPt_eq_explicit {ρ t : ℝ} (hρ : ρ ∈ Ico 0 1)
    (ht : t ∈ Ico (ρ ^ 2) 1) :
    rateFun ρ (optBoundaryPt ρ t).1 (optBoundaryPt ρ t).2 = minRateExplicit ρ t := by
  have hmem := optBoundaryPt_mem_Ioo hρ ht
  have hsw := (Real.sqrt_pos.mpr (one_sub_sq_pos hmem.1)).ne'
  rw [optBoundaryPt_def] at hsw; dsimp only at hsw
  have hq : Real.sqrt (1 - ρ ^ 2) * (optBoundaryPt ρ t).1 -
      ρ * Real.sqrt (1 - (optBoundaryPt ρ t).1 ^ 2) * (optBoundaryPt ρ t).2 = qOpt ρ t := by
    rw [optBoundaryPt_def]; dsimp only; rw [mul_assoc ρ, mul_div_cancel₀ _ hsw]
    exact (rot_inv (a := t) (b := qOpt ρ t) hρ).2
  rw [(rateFun_eq_rotated hρ hmem.1 hmem.2).2, simplifiedUtil_optBoundaryPt hρ ht, hq,
    minRateExplicit_def]
/-- For $t \le \rho^2$, `minRate ρ t` vanishes since $(\rho, 0)$ is feasible with zero rate. -/
theorem minRate_eq_zero_of_le {ρ t : ℝ} (hρ : ρ ∈ Ico 0 1) (ht : t ≤ ρ ^ 2) :
    minRate ρ t = 0 := by
  let S := (fun p : ℝ × ℝ ↦ rateFun ρ p.1 p.2) ''
    {p : ℝ × ℝ | p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧ t ≤ simplifiedUtil ρ p.1 p.2}
  have hmem0 : (0 : ℝ) ∈ S := ⟨(ρ, 0), ⟨⟨by linarith [hρ.1], hρ.2⟩, ⟨by norm_num, by norm_num⟩,
    by rw [simplifiedUtil_self_zero]; exact ht⟩, rateFun_self_zero ρ⟩
  have hlb : ∀ y ∈ S, 0 ≤ y := fun _ ⟨p, ⟨hp1, hp2, _⟩, hp⟩ ↦ hp ▸ rateFun_nonneg hρ hp1 hp2
  rw [minRate_def]; exact le_antisymm (csInf_le ⟨0, hlb⟩ hmem0) (le_csInf ⟨0, hmem0⟩ hlb)
/-- On $[\rho^2, 1)$, `minRate ρ t` equals `minRateExplicit ρ t`. -/
theorem minRate_eq_explicit {ρ t : ℝ} (hρ : ρ ∈ Ico 0 1) (ht : t ∈ Ico (ρ ^ 2) 1) :
    minRate ρ t = minRateExplicit ρ t := by
  let S := (fun p : ℝ × ℝ ↦ rateFun ρ p.1 p.2) ''
    {p : ℝ × ℝ | p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧ t ≤ simplifiedUtil ρ p.1 p.2}
  have hpt := optBoundaryPt_mem_Ioo hρ ht
  have hmem : minRateExplicit ρ t ∈ S :=
    ⟨optBoundaryPt ρ t, ⟨hpt.1, hpt.2, (simplifiedUtil_optBoundaryPt hρ ht).ge⟩,
      rateFun_optBoundaryPt_eq_explicit hρ ht⟩
  have hlb : ∀ y ∈ S, minRateExplicit ρ t ≤ y := by
    rintro _ ⟨⟨w, x⟩, ⟨hw, hx, hV⟩, rfl⟩; have hrot := rateFun_eq_rotated hρ hw hx
    linarith [(minRateExplicit_le_of_sq_add_sq_lt_one hρ hrot.1).1,
      (strictMonoOn_minRateExplicit hρ).monotoneOn ht
        ⟨ht.1.trans hV, (abs_lt.mp (simplifiedUtil_abs_lt_one hρ hw hx)).2⟩ hV, hrot.2]
  rw [minRate_def]; exact le_antisymm (csInf_le ⟨_, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)
/-- `optBoundaryPt ρ t` achieves the minimum rate `minRate ρ t` for $t \in [\rho^2, 1)$. -/
theorem rateFun_optBoundaryPt {ρ t : ℝ} (hρ : ρ ∈ Ico 0 1) (ht : t ∈ Ico (ρ ^ 2) 1) :
    rateFun ρ (optBoundaryPt ρ t).1 (optBoundaryPt ρ t).2 = minRate ρ t := by
  rw [rateFun_optBoundaryPt_eq_explicit hρ ht, minRate_eq_explicit hρ ht]
/-- For $t < 1$ and $\rho \in [0, 1)$, the infimum defining `minRate ρ t` is attained. -/
theorem minRate_attained {ρ t : ℝ} (hρ : ρ ∈ Ico 0 1) (ht : t < 1) :
    ∃ p : ℝ × ℝ, p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧ t ≤ simplifiedUtil ρ p.1 p.2 ∧
      rateFun ρ p.1 p.2 = minRate ρ t := by
  rcases le_or_gt t (ρ ^ 2) with hle | hgt
  · exact ⟨(ρ, 0), ⟨by linarith [hρ.1], hρ.2⟩, ⟨by norm_num, by norm_num⟩,
      by rw [simplifiedUtil_self_zero]; exact hle, by simp [minRate_eq_zero_of_le hρ hle]⟩
  · have ht' : t ∈ Ico (ρ ^ 2) 1 := ⟨hgt.le, ht⟩
    exact ⟨optBoundaryPt ρ t, (optBoundaryPt_mem_Ioo hρ ht').1, (optBoundaryPt_mem_Ioo hρ ht').2,
      (simplifiedUtil_optBoundaryPt hρ ht').ge, rateFun_optBoundaryPt hρ ht'⟩
/-- `optBoundaryPt ρ t` uniquely minimizes `rateFun ρ` on $\{V_\rho \ge t\}$ ($t \ge \rho^2$). -/
theorem optBoundaryPt_unique_min {ρ t w x : ℝ} (hρ : ρ ∈ Ico 0 1) (ht : t ∈ Ico (ρ ^ 2) 1)
    (hw : w ∈ Ioo (-1) 1) (hx : x ∈ Ioo (-1) 1) (hV : t ≤ simplifiedUtil ρ w x) :
    rateFun ρ w x = minRate ρ t ↔ (w, x) = optBoundaryPt ρ t := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rcases h with ⟨rfl, rfl⟩; exact rateFun_optBoundaryPt hρ ht⟩
  rw [minRate_eq_explicit hρ ht] at heq; have hrot := rateFun_eq_rotated hρ hw hx
  have hv_lt := (abs_lt.mp (simplifiedUtil_abs_lt_one hρ hw hx)).2
  have hq_opt := minRateExplicit_le_of_sq_add_sq_lt_one hρ hrot.1
  have hv_mono := (strictMonoOn_minRateExplicit hρ).monotoneOn ht ⟨ht.1.trans hV, hv_lt⟩ hV
  have hvt : simplifiedUtil ρ w x = t := (strictMonoOn_minRateExplicit hρ).injOn
    ⟨ht.1.trans hV, hv_lt⟩ ht (by dsimp only at hrot; linarith [hrot.2, hq_opt.1])
  have hqt : Real.sqrt (1 - ρ ^ 2) * w - ρ * Real.sqrt (1 - w ^ 2) * x = qOpt ρ t := by
    rw [← hvt]; exact hq_opt.2.mp (by dsimp only at hrot; rw [← hrot.2, heq, hvt])
  have hrec := rot_inv (a := w) (b := Real.sqrt (1 - w ^ 2) * x) hρ
  have hw_eq : w = ρ * t + Real.sqrt (1 - ρ ^ 2) * qOpt ρ t := by
    rw [← hqt, ← hvt]; simpa only [simplifiedUtil_apply, mul_assoc] using hrec.1.symm
  have hx_eq : x = (Real.sqrt (1 - ρ ^ 2) * t - ρ * qOpt ρ t) / Real.sqrt (1 - w ^ 2) := by
    rw [eq_div_iff (Real.sqrt_pos.mpr (one_sub_sq_pos hw)).ne', mul_comm, ← hqt, ← hvt]
    simpa only [simplifiedUtil_apply, mul_assoc] using hrec.2.symm
  rw [optBoundaryPt_def]; dsimp only; rw [← hw_eq, ← hx_eq]
/-! ### Monotonicity, Continuity, Coercivity, and Inverse Relation -/
/-- `minRate ρ` is strictly increasing on $[\rho^2, 1)$. -/
theorem strictMonoOn_minRate {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    StrictMonoOn (minRate ρ) (Ico (ρ ^ 2) 1) := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
  rw [minRate_eq_explicit hρ ht₁, minRate_eq_explicit hρ ht₂]
  exact strictMonoOn_minRateExplicit hρ ht₁ ht₂ hlt
private lemma monotoneOn_minRate_Iio {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    MonotoneOn (minRate ρ) (Iio 1) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
  rcases le_or_gt t₂ (ρ ^ 2) with h2 | h2
  · rw [minRate_eq_zero_of_le hρ (h12.trans h2), minRate_eq_zero_of_le hρ h2]
  · rcases le_or_gt t₁ (ρ ^ 2) with h1 | h1
    · rw [minRate_eq_zero_of_le hρ h1, ← minRate_eq_zero_of_le hρ le_rfl]
      exact (strictMonoOn_minRate hρ).monotoneOn ⟨le_rfl, by nlinarith [hρ.1, hρ.2]⟩ ⟨h2.le, ht₂⟩
        h2.le
    · exact (strictMonoOn_minRate hρ).monotoneOn ⟨h1.le, ht₁⟩ ⟨h2.le, ht₂⟩ h12
/-- `minRate ρ` is continuous on $(-\infty, 1)$. -/
theorem continuousOn_minRate {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) : ContinuousOn (minRate ρ) (Iio 1) := by
  refine continuousOn_of_forall_continuousAt fun t (ht : t < 1) ↦ ?_
  rcases lt_trichotomy t (ρ ^ 2) with hlt | rfl | hgt
  · exact continuousAt_const.congr (eventuallyEq_of_mem (Iio_mem_nhds hlt)
      fun y hy ↦ minRate_eq_zero_of_le hρ (le_of_lt hy)).symm
  · rw [continuousAt_iff_continuous_left_right]
    refine ⟨continuousWithinAt_const.congr (fun y hy ↦ minRate_eq_zero_of_le hρ hy)
      (minRate_eq_zero_of_le hρ le_rfl), ?_⟩
    have hc := (hasDerivAt_minRateExplicit hρ ⟨by nlinarith [sq_nonneg ρ], ht⟩).continuousAt
    have hev : minRate ρ =ᶠ[𝓝[Ici (ρ ^ 2)] (ρ ^ 2)] minRateExplicit ρ := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht)] with y hy1 hy2
      exact minRate_eq_explicit hρ ⟨hy1, hy2⟩
    exact hc.continuousWithinAt.congr_of_eventuallyEq hev
      ((minRate_eq_zero_of_le hρ le_rfl).trans (minRateExplicit_at_sq hρ).symm)
  · exact (hasDerivAt_minRateExplicit hρ ⟨by nlinarith [sq_nonneg ρ], ht⟩).continuousAt.congr
      (eventuallyEq_of_mem (Ioo_mem_nhds hgt ht)
        fun y hy ↦ minRate_eq_explicit hρ ⟨hy.1.le, hy.2⟩).symm
/-- As $t \to 1^-$, `minRate ρ t` diverges to $+\infty$. -/
theorem tendsto_minRate_atTop {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    Tendsto (minRate ρ) (𝓝[<] 1) atTop := by
  let c : ℝ := -(ρ / Real.sqrt (1 - ρ ^ 2)) + (1 / 2 : ℝ) * Real.log (1 - ρ ^ 2)
  have hlim_sub : Tendsto (fun t : ℝ ↦ 1 - t ^ 2) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hcont : Continuous (fun t : ℝ ↦ 1 - t ^ 2) := by fun_prop
      rw [show (0 : ℝ) = 1 - 1 ^ 2 by norm_num]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with t ht
         exact one_sub_sq_pos ht⟩
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hlim_neg : Tendsto (fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 - t ^ 2)) (𝓝[<] 1) atTop := by
    simpa only [Function.comp_def, neg_mul] using tendsto_neg_atBot_atTop.comp
      ((Real.tendsto_log_nhdsGT_zero.comp hlim_sub).const_mul_atBot hhalf)
  refine tendsto_atTop_mono' (𝓝[<] 1) ?_ (hlim_neg.atTop_add (tendsto_const_nhds (x := c)))
  filter_upwards [Ioo_mem_nhdsLT (by nlinarith [hρ.1, hρ.2] : ρ ^ 2 < 1)] with t ht
  rw [minRate_eq_explicit hρ ⟨ht.1.le, ht.2⟩, minRateExplicit_def]; dsimp only
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith [sq_nonneg ρ, ht.1], ht.2⟩
  have hu0 := one_sub_sq_sub_qOpt_sq_pos hρ ht'; have h1ρ := one_sub_sq_pos_of_Ico hρ
  have hlog_le := Real.log_le_log hu0 (by nlinarith [sq_nonneg (qOpt ρ t)] : _ ≤ 1 - t ^ 2)
  have hq_nn := qOpt_nonneg hρ ht'; have hq_le : qOpt ρ t ≤ 1 := by nlinarith
  have hterm1 : 0 ≤ (ρ ^ 2 / (1 - ρ ^ 2)) * (1 - t) := by have := ht.2; positivity
  have ha : 0 ≤ ρ / Real.sqrt (1 - ρ ^ 2) := by have := hρ.1; positivity
  dsimp [c]; nlinarith
/-- Left-inverse identity: `asympUtility ρ (minRate ρ t) = t` for $t \in [\rho^2, 1)$. -/
theorem asympUtility_minRate {ρ t : ℝ} (hρ : ρ ∈ Ico 0 1) (ht : t ∈ Ico (ρ ^ 2) 1) :
    asympUtility ρ (minRate ρ t) = t := by
  set α := minRate ρ t; have hpt := optBoundaryPt_mem_Ioo hρ ht
  have hα : 0 ≤ α := by
    rw [← minRate_eq_zero_of_le hρ le_rfl]
    exact (strictMonoOn_minRate hρ).monotoneOn ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht ht.1
  have hbdd := (isCompact_rateFun_sublevel hρ hα).bddAbove_image
    (continuous_simplifiedUtil_uncurry ρ).continuousOn
  refine le_antisymm ?_ (by rw [asympUtility_def]; exact le_csSup hbdd ⟨optBoundaryPt ρ t,
    ⟨hpt.1, hpt.2, (rateFun_optBoundaryPt hρ ht).le⟩, simplifiedUtil_optBoundaryPt hρ ht⟩)
  obtain ⟨⟨w, x⟩, hw, hx, hI, hval⟩ := asympUtility_attained hρ hα
  dsimp only at hw hx hI hval; by_contra! hlt
  have hv_le_I : minRate ρ (asympUtility ρ α) ≤ rateFun ρ w x := by
    rw [minRate_def]
    exact csInf_le ⟨0, fun _ ⟨p, ⟨hp1, hp2, _⟩, hp⟩ ↦ hp ▸ rateFun_nonneg hρ hp1 hp2⟩
      ⟨(w, x), ⟨hw, hx, hval.symm.le⟩, rfl⟩
  linarith [strictMonoOn_minRate hρ ht ⟨ht.1.trans hlt.le, (asympUtility_mem_Ico hρ hα).2⟩ hlt]
/-- Right-inverse identity: `minRate ρ (asympUtility ρ α) = α` for $\alpha \ge 0$. -/
theorem minRate_asympUtility {ρ α : ℝ} (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) :
    minRate ρ (asympUtility ρ α) = α := by
  obtain ⟨t₁, ht₁_ge, ht₁_Ioo⟩ := ((tendsto_minRate_atTop hρ).eventually (eventually_ge_atTop α)
    |>.and (Ioo_mem_nhdsLT (by nlinarith [hρ.1, hρ.2] : ρ ^ 2 < 1))).exists
  have h0 : minRate ρ (ρ ^ 2) = 0 := minRate_eq_zero_of_le hρ le_rfl
  obtain ⟨t, ht_Icc, hJt⟩ := intermediate_value_Icc ht₁_Ioo.1.le
    ((continuousOn_minRate hρ).mono fun y hy ↦ hy.2.trans_lt ht₁_Ioo.2) ⟨by linarith, ht₁_ge⟩
  rw [← hJt, asympUtility_minRate hρ ⟨ht_Icc.1, ht_Icc.2.trans_lt ht₁_Ioo.2⟩]
/-- At zero search exponent $\alpha = 0$, the asymptotic utility equals $\rho^2$. -/
theorem asympUtility_zero_right {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) : asympUtility ρ 0 = ρ ^ 2 := by
  rw [← minRate_eq_zero_of_le hρ le_rfl,
    asympUtility_minRate hρ ⟨le_rfl, by nlinarith [hρ.1, hρ.2]⟩]
/-- At zero message precision $\rho = 0$, $f(0, \alpha) = \sqrt{1 - e^{-2\alpha}}$. -/
theorem asympUtility_zero_left {α : ℝ} (hα : 0 ≤ α) :
    asympUtility 0 α = Real.sqrt (1 - Real.exp (-2 * α)) := by
  let t : ℝ := Real.sqrt (1 - Real.exp (-2 * α)); have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hexp_pos := Real.exp_pos (-2 * α); have hq0 : qOpt 0 t = 0 := by rw [qOpt_def]; simp
  have hexp_le : Real.exp (-2 * α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have ht1 : t < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have ht_sq : 1 - t ^ 2 = Real.exp (-2 * α) := by
    dsimp [t]; rw [Real.sq_sqrt (by linarith)]; ring
  have hJ : minRate 0 t = α := by
    rw [minRate_eq_explicit ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num [ht0], ht1⟩, minRateExplicit_def]
    dsimp only; rw [hq0]; norm_num; rw [ht_sq, Real.log_exp]; ring
  calc asympUtility 0 α = asympUtility 0 (minRate 0 t) := by rw [hJ]
    _ = t := asympUtility_minRate ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num [ht0], ht1⟩
/-- Upper bound $f(\rho, \alpha) \le \sqrt{1 - (1 - \rho^2) e^{-2\alpha}}$ vs tilted sampling. -/
theorem asympUtility_le_tilted_bound {ρ α : ℝ} (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) :
    asympUtility ρ α ≤ Real.sqrt (1 - (1 - ρ ^ 2) * Real.exp (-2 * α)) := by
  obtain ⟨⟨w, x⟩, hw, hx, hI, hval⟩ := asympUtility_attained hρ hα
  dsimp only at hw hx hI hval; rw [← hval]; rw [rateFun_eq_add] at hI
  have h1ρ := one_sub_sq_pos_of_Ico hρ; have h1w := one_sub_sq_pos hw
  have hIx : orthRateFun x ≤ α := by linarith [rateFun1D_nonneg hρ hw]
  have hexpx : Real.exp (-2 * α) ≤ 1 - x ^ 2 := by
    have h := Real.exp_le_exp.mpr (show -2 * α ≤ Real.log (1 - x ^ 2) by
      simp only [orthRateFun_apply] at hIx; linarith)
    rwa [Real.exp_log (one_sub_sq_pos hx)] at h
  have hlagrange : (simplifiedUtil ρ w x) ^ 2 +
      (ρ * Real.sqrt (1 - w ^ 2) - Real.sqrt (1 - ρ ^ 2) * x * w) ^ 2 =
      ρ ^ 2 + (1 - ρ ^ 2) * x ^ 2 := by
    have hsρ := Real.sq_sqrt h1ρ.le; have hsw := Real.sq_sqrt h1w.le
    simp only [simplifiedUtil_apply]
    linear_combination x ^ 2 * hsρ + (ρ ^ 2 + Real.sqrt (1 - ρ ^ 2) ^ 2 * x ^ 2) * hsw
  have hnn := sq_nonneg (ρ * Real.sqrt (1 - w ^ 2) - Real.sqrt (1 - ρ ^ 2) * x * w)
  have hmul := mul_le_mul_of_nonneg_left (show x ^ 2 ≤ 1 - Real.exp (-2 * α) by linarith) h1ρ.le
  exact Real.le_sqrt_of_sq_le (by linarith)
/-- `asympUtility ρ` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_asympUtility {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    StrictMonoOn (asympUtility ρ) (Ici 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have hbdd := (isCompact_rateFun_sublevel hρ hα₂).bddAbove_image
    (continuous_simplifiedUtil_uncurry ρ).continuousOn
  have hle : asympUtility ρ α₁ ≤ asympUtility ρ α₂ := by
    obtain ⟨p₁, hp11, hp12, hI₁, hval₁⟩ := asympUtility_attained hρ hα₁
    rw [← hval₁, asympUtility_def]; exact le_csSup hbdd ⟨p₁, ⟨hp11, hp12, hI₁.trans hlt.le⟩, rfl⟩
  refine lt_of_le_of_ne hle fun heq ↦ hlt.ne ?_; have := congrArg (minRate ρ) heq
  rwa [minRate_asympUtility hρ hα₁, minRate_asympUtility hρ hα₂] at this
private lemma continuousAt_minRateExplicit_fst {ρ₀ t : ℝ} (hρ₀ : ρ₀ ∈ Ico 0 1)
    (ht : t ∈ Ioo (-1) 1) : ContinuousAt (fun ρ : ℝ ↦ minRateExplicit ρ t) ρ₀ := by
  have h1ρ₀ := one_sub_sq_pos_of_Ico hρ₀; have h1t := one_sub_sq_pos ht
  have h1ρ₀_ne : 1 - ρ₀ ^ 2 ≠ 0 := h1ρ₀.ne'; have hsρ₀ := (Real.sqrt_pos.mpr h1ρ₀).ne'
  have hrad : 1 + 4 * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2)) * (1 - t ^ 2) ≠ 0 := by positivity
  have hden : Real.sqrt (1 + 4 * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2)) * (1 - t ^ 2)) + 1 ≠ 0 :=
    (qOptDenom_pos hρ₀ ht).ne'
  have hu0 : 1 - t ^ 2 - qOpt ρ₀ t ^ 2 ≠ 0 := (one_sub_sq_sub_qOpt_sq_pos hρ₀ ht).ne'
  have hdq : DifferentiableAt ℝ (fun ρ : ℝ ↦ qOpt ρ t) ρ₀ := by rw [qOpt_def]; fun_prop
  exact (show DifferentiableAt ℝ (fun ρ : ℝ ↦ minRateExplicit ρ t) ρ₀ by
    rw [minRateExplicit_def]; fun_prop).continuousAt
/-- Joint continuity of `asympUtility` on $[0, 1) \times [0, \infty)$. -/
theorem continuousOn_asympUtility_uncurry :
    ContinuousOn (fun p : ℝ × ℝ ↦ asympUtility p.1 p.2) (Ico 0 1 ×ˢ Ici 0) := by
  rintro ⟨ρ₀, α₀⟩ ⟨hρ₀, hα₀⟩; set t₀ := asympUtility ρ₀ α₀
  have ht₀ : t₀ ∈ Ico (ρ₀ ^ 2) 1 := asympUtility_mem_Ico hρ₀ hα₀
  have hJt₀ : minRate ρ₀ t₀ = α₀ := minRate_asympUtility hρ₀ hα₀
  have hsq_c : Continuous (fun p : ℝ × ℝ ↦ p.1 ^ 2) := by fun_prop
  rw [ContinuousWithinAt, tendsto_order]; refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rcases eq_or_lt_of_le ht₀.1 with h_eq | h_gt
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (hsq_c.continuousAt.eventually (Ioi_mem_nhds (show b < ρ₀ ^ 2 by linarith)))] with p hp h2
      exact lt_of_lt_of_le h2 (asympUtility_mem_Ico hp.1 hp.2).1
    · let t₂ : ℝ := (max b (ρ₀ ^ 2) + t₀) / 2
      have hbt₂ : b < t₂ := by have := le_max_left b (ρ₀ ^ 2); dsimp [t₂]; linarith
      have hρt₂ : ρ₀ ^ 2 < t₂ := by have := le_max_right b (ρ₀ ^ 2); dsimp [t₂]; linarith
      have ht₂t₀ : t₂ < t₀ := by have := max_lt hb h_gt; dsimp [t₂]; linarith
      have ht₂_lt1 : t₂ < 1 := ht₂t₀.trans ht₀.2
      have hlt_α : minRateExplicit ρ₀ t₂ - α₀ < 0 := by
        rw [sub_neg, ← minRate_eq_explicit hρ₀ ⟨hρt₂.le, ht₂_lt1⟩, ← hJt₀]
        exact strictMonoOn_minRate hρ₀ ⟨hρt₂.le, ht₂_lt1⟩ ht₀ ht₂t₀
      have hc : ContinuousAt (fun p : ℝ × ℝ ↦ minRateExplicit p.1 t₂ - p.2) (ρ₀, α₀) :=
        ((continuousAt_minRateExplicit_fst hρ₀ ⟨by nlinarith [sq_nonneg ρ₀], ht₂_lt1⟩).comp
          continuous_fst.continuousAt).sub continuous_snd.continuousAt
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hsq_c.continuousAt.eventually (Iio_mem_nhds hρt₂)),
        nhdsWithin_le_nhds (hc.eventually (Iio_mem_nhds hlt_α))] with p hp hp_sq hp_neg
      have hJ_lt : minRate p.1 t₂ < minRate p.1 (asympUtility p.1 p.2) := by
        rw [minRate_eq_explicit hp.1 ⟨hp_sq.le, ht₂_lt1⟩, minRate_asympUtility hp.1 hp.2]
        exact sub_neg.mp hp_neg
      refine hbt₂.trans (by_contra fun hge ↦ not_le_of_gt hJ_lt ?_)
      exact monotoneOn_minRate_Iio hp.1 (asympUtility_mem_Ico hp.1 hp.2).2 ht₂_lt1 (by linarith)
  · let t₁ : ℝ := min b ((t₀ + 1) / 2); have ht₁b : t₁ ≤ b := min_le_left _ _
    have ht₀t₁ : t₀ < t₁ := lt_min hb (by linarith [ht₀.2]); have hρt₁ := ht₀.1.trans_lt ht₀t₁
    have ht₁_lt1 : t₁ < 1 := (min_le_right _ _).trans_lt (by linarith [ht₀.2])
    have hgt_α : 0 < minRateExplicit ρ₀ t₁ - α₀ := by
      rw [sub_pos, ← minRate_eq_explicit hρ₀ ⟨hρt₁.le, ht₁_lt1⟩, ← hJt₀]
      exact strictMonoOn_minRate hρ₀ ht₀ ⟨hρt₁.le, ht₁_lt1⟩ ht₀t₁
    have hc : ContinuousAt (fun p : ℝ × ℝ ↦ minRateExplicit p.1 t₁ - p.2) (ρ₀, α₀) :=
      ((continuousAt_minRateExplicit_fst hρ₀ ⟨by nlinarith [sq_nonneg ρ₀], ht₁_lt1⟩).comp
        continuous_fst.continuousAt).sub continuous_snd.continuousAt
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hsq_c.continuousAt.eventually (Iio_mem_nhds hρt₁)),
      nhdsWithin_le_nhds (hc.eventually (Ioi_mem_nhds hgt_α))] with p hp hp_sq hp_pos
    have hJ_lt : minRate p.1 (asympUtility p.1 p.2) < minRate p.1 t₁ := by
      rw [minRate_eq_explicit hp.1 ⟨hp_sq.le, ht₁_lt1⟩, minRate_asympUtility hp.1 hp.2]
      exact sub_pos.mp hp_pos
    refine lt_of_lt_of_le (by_contra fun hge ↦ not_le_of_gt hJ_lt ?_) ht₁b
    exact monotoneOn_minRate_Iio hp.1 ht₁_lt1 (asympUtility_mem_Ico hp.1 hp.2).2 (by linarith)
/-- For fixed $\rho \in [0, 1)$, `asympUtility ρ` is continuous on $[0, \infty)$. -/
theorem continuousOn_asympUtility {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    ContinuousOn (asympUtility ρ) (Ici 0) := by
  have hg : ContinuousOn (fun α : ℝ ↦ (ρ, α)) (Ici 0) := by fun_prop
  exact (continuousOn_asympUtility_uncurry.comp hg fun _ hα ↦ ⟨hρ, hα⟩).congr fun _ _ ↦ rfl
/-! ### Uniform Quadratic Growth and $1/2$-Hölder Continuity -/
/-- Uniform quadratic growth $J_\rho(t_2) - J_\rho(t_1) \ge \frac{1}{2}(t_2 - t_1)^2$. -/
theorem minRate_sub_ge_half_sq {ρ t₁ t₂ : ℝ} (hρ : ρ ∈ Ico 0 1) (ht₁ : ρ ^ 2 ≤ t₁)
    (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < 1) :
    (1 / 2 : ℝ) * (t₂ - t₁) ^ 2 ≤ minRate ρ t₂ - minRate ρ t₁ := by
  rw [minRate_eq_explicit hρ ⟨ht₁.trans ht₁₂, ht₂⟩,
    minRate_eq_explicit hρ ⟨ht₁, ht₁₂.trans_lt ht₂⟩]
  exact minRateExplicit_sub_ge_half_sq hρ ht₁ ht₁₂ ht₂
/-- Uniform $1/2$-Hölder bound on `asympUtility ρ` with constant $\sqrt{2}$. -/
theorem asympUtility_holder {ρ α β : ℝ} (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) (hαβ : α ≤ β) :
    0 ≤ asympUtility ρ β - asympUtility ρ α ∧
      asympUtility ρ β - asympUtility ρ α ≤ Real.sqrt (2 * (β - α)) := by
  have hβ : 0 ≤ β := hα.trans hαβ; have hle := (strictMonoOn_asympUtility hρ).monotoneOn hα hβ hαβ
  have ht₁ := asympUtility_mem_Ico hρ hα; have ht₂ := asympUtility_mem_Ico hρ hβ
  have hquad := minRate_sub_ge_half_sq hρ ht₁.1 hle ht₂.2
  rw [minRate_asympUtility hρ hβ, minRate_asympUtility hρ hα] at hquad
  exact ⟨sub_nonneg.mpr hle, Real.le_sqrt_of_sq_le (by linarith)⟩
end Papers.arxiv_2605_23944
end
end
