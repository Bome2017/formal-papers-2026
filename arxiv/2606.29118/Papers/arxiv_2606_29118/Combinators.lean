module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Keith-Norambuena, "An
   Information-Geometric Justification for Composite Coherence in Event-Based Narrative
   Extraction", arXiv:2606.29118 (v1), https://arxiv.org/abs/2606.29118v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Compensability Spectrum, Log-Additivity, and Ordering of Coherence Combinators

Candidate two-channel narrative coherence combinators, parametric power-mean compensability
spectrum $M_\alpha$, continuity at $\alpha = 0$ and limits at $\pm\infty$, strict monotonicity in
$\alpha$, edge- and path-level log-additive cost decomposition for $C_{\mathrm{GM}}$ and
impossibility for other combinators, compensability ordering chain, position of $C_{\mathrm{Quad}}$,
and Figure 2 balanced vs. imbalanced benchmark evaluations.

## Main declarations

- `Papers.arxiv_2606_29118.coherenceAM`, `coherenceHM`, `coherenceGM`, `coherenceQuad`,
  `coherenceMin`, `coherenceMax`, `powerMean`: candidate combinators and power-mean spectrum.
- `Papers.arxiv_2606_29118.tendsto_powerMean_zero`, `tendsto_powerMean_atTop`,
  `tendsto_powerMean_atBot`, `powerMean_neg_mul`, `powerMean_strictMonoOn`: limits, reflection,
  and strict monotonicity.
- `Papers.arxiv_2606_29118.neg_log_coherenceGM`, `sum_neg_log_coherenceGM_path`,
  `not_log_additive_powerMean`, `not_log_additive_coherenceMax`, `not_log_additive_coherenceMin`,
  `not_log_additive_coherenceQuad`: log-additivity and impossibility.
- `Papers.arxiv_2606_29118.coherenceMin_le_coherenceHM`, `coherenceHM_le_coherenceGM`,
  `coherenceGM_le_coherenceAM`, `coherenceAM_le_coherenceMax`, `coherenceMin_eq_coherenceMax_iff`,
  `coherenceMin_lt_coherenceHM`, `coherenceHM_lt_coherenceGM`, `coherenceGM_lt_coherenceAM`,
  `coherenceAM_lt_coherenceMax`, `coherenceQuad_sub_coherenceAM`, `coherenceAM_le_coherenceQuad`,
  `coherenceAM_eq_coherenceQuad_iff`, `coherenceQuad_le_coherenceMax_iff`,
  `coherenceMax_lt_coherenceQuad_self`, `not_exists_powerMean_eq_coherenceQuad`,
  `compensability_balanced_benchmark`, `compensability_imbalanced_benchmark`.

## Source correspondence

In `coherence_metric_paper_arxiv.tex` (`arXiv:2606.29118v1`):
- Section 4.1: candidate
  combinators, power-mean spectrum, and balanced/imbalanced evaluations.
- Section 4.2: log-additivity uniqueness and path decomposition.
- Section 5:
  compensability ordering chain and position of the Quad combinator.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2606_29118

/-! ### Section 1: Candidate Combinators and Power-Mean Compensability Spectrum -/

/-- Arithmetic-mean coherence combinator $C_{\mathrm{AM}}(a, t) = (a + t) / 2$. -/
def coherenceAM (a t : ℝ) : ℝ := (a + t) / 2

theorem coherenceAM_def (a t : ℝ) : coherenceAM a t = (a + t) / 2 := by rfl
theorem coherenceAM_comm (a t : ℝ) : coherenceAM a t = coherenceAM t a := by
  rw [coherenceAM_def, coherenceAM_def, add_comm]
@[simp] theorem coherenceAM_self (a : ℝ) : coherenceAM a a = a := by rw [coherenceAM_def]; ring

/-- Harmonic-mean coherence combinator $C_{\mathrm{HM}}(a, t) = 2at / (a + t)$ ($0$ at
$a + t = 0$). -/
def coherenceHM (a t : ℝ) : ℝ := if a + t = 0 then 0 else 2 * a * t / (a + t)

theorem coherenceHM_def (a t : ℝ) :
    coherenceHM a t = if a + t = 0 then 0 else 2 * a * t / (a + t) := by rfl

theorem coherenceHM_of_add_ne_zero {a t : ℝ} (hsum : a + t ≠ 0) :
    coherenceHM a t = 2 * a * t / (a + t) := by
  rw [coherenceHM_def]; split_ifs with h
  · exact False.elim (hsum h)
  · rfl

theorem coherenceHM_comm (a t : ℝ) : coherenceHM a t = coherenceHM t a := by
  rw [coherenceHM_def, coherenceHM_def, add_comm a t]; split_ifs with h
  · rfl
  · ring

@[simp] theorem coherenceHM_zero_left (t : ℝ) : coherenceHM 0 t = 0 := by simp [coherenceHM]
@[simp] theorem coherenceHM_zero_right (a : ℝ) : coherenceHM a 0 = 0 := by simp [coherenceHM]

theorem coherenceHM_self {a : ℝ} (ha : 0 ≤ a) : coherenceHM a a = a := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp
  · rw [coherenceHM_of_add_ne_zero (by linarith)]; field_simp [hpos.ne']; ring

/-- Geometric-mean coherence combinator $C_{\mathrm{GM}}(a, t) = \sqrt{a \cdot t}$. -/
def coherenceGM (a t : ℝ) : ℝ := √(a * t)

theorem coherenceGM_def (a t : ℝ) : coherenceGM a t = √(a * t) := by rfl
theorem coherenceGM_comm (a t : ℝ) : coherenceGM a t = coherenceGM t a := by
  rw [coherenceGM_def, coherenceGM_def, mul_comm]
@[simp] theorem coherenceGM_zero_left (t : ℝ) : coherenceGM 0 t = 0 := by simp [coherenceGM]
@[simp] theorem coherenceGM_zero_right (a : ℝ) : coherenceGM a 0 = 0 := by simp [coherenceGM]
@[simp] theorem coherenceGM_one_one : coherenceGM 1 1 = 1 := by simp [coherenceGM]
theorem coherenceGM_self {a : ℝ} (ha : 0 ≤ a) : coherenceGM a a = a := by
  rw [coherenceGM_def, Real.sqrt_mul_self ha]
theorem coherenceGM_nonneg (a t : ℝ) : 0 ≤ coherenceGM a t := Real.sqrt_nonneg _
theorem coherenceGM_pos {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : 0 < coherenceGM a t :=
  Real.sqrt_pos.mpr (mul_pos ha ht)

/-- Veto characterization: for $a, t \ge 0$, $C_{\mathrm{GM}}(a, t) = 0 \iff a = 0 \vee t = 0$. -/
theorem coherenceGM_eq_zero_iff {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    coherenceGM a t = 0 ↔ a = 0 ∨ t = 0 := by
  rw [coherenceGM_def, Real.sqrt_eq_zero (mul_nonneg ha ht), mul_eq_zero]

/-- Metric-squared complement combinator $C_{\mathrm{Quad}}(a, t) = (a(2 - a) + t(2 - t)) / 2$. -/
def coherenceQuad (a t : ℝ) : ℝ := (a * (2 - a) + t * (2 - t)) / 2

theorem coherenceQuad_def (a t : ℝ) :
    coherenceQuad a t = (a * (2 - a) + t * (2 - t)) / 2 := by rfl
theorem coherenceQuad_comm (a t : ℝ) : coherenceQuad a t = coherenceQuad t a := by
  rw [coherenceQuad_def, coherenceQuad_def]; ring
@[simp] theorem coherenceQuad_zero_zero : coherenceQuad 0 0 = 0 := by norm_num [coherenceQuad]
@[simp] theorem coherenceQuad_one_one : coherenceQuad 1 1 = 1 := by norm_num [coherenceQuad]

/-- Minimum coherence combinator $C_{\min}(a, t) = \min(a, t)$. -/
def coherenceMin (a t : ℝ) : ℝ := min a t

theorem coherenceMin_def (a t : ℝ) : coherenceMin a t = min a t := by rfl
theorem coherenceMin_comm (a t : ℝ) : coherenceMin a t = coherenceMin t a := min_comm a t
@[simp] theorem coherenceMin_self (a : ℝ) : coherenceMin a a = a := min_self a

/-- Maximum coherence combinator $C_{\max}(a, t) = \max(a, t)$. -/
def coherenceMax (a t : ℝ) : ℝ := max a t

theorem coherenceMax_def (a t : ℝ) : coherenceMax a t = max a t := by rfl
theorem coherenceMax_comm (a t : ℝ) : coherenceMax a t = coherenceMax t a := max_comm a t
@[simp] theorem coherenceMax_self (a : ℝ) : coherenceMax a a = a := max_self a

/-- Parametric power-mean combinator $M_\alpha(a, t)$ across the compensability spectrum
$\alpha \in \mathbb{R}$, with $M_0(a, t) = \sqrt{a \cdot t}$. -/
def powerMean (α a t : ℝ) : ℝ :=
  if α = 0 then √(a * t)
  else if a ≤ 0 ∨ t ≤ 0 then
    if 0 < α then ((max a 0 ^ α + max t 0 ^ α) / 2) ^ (1 / α) else 0
  else ((a ^ α + t ^ α) / 2) ^ (1 / α)

theorem powerMean_def (α a t : ℝ) :
    powerMean α a t =
      if α = 0 then √(a * t)
      else if a ≤ 0 ∨ t ≤ 0 then
        if 0 < α then ((max a 0 ^ α + max t 0 ^ α) / 2) ^ (1 / α) else 0
      else ((a ^ α + t ^ α) / 2) ^ (1 / α) := by rfl

theorem powerMean_of_ne_zero_of_pos {α a t : ℝ} (hα : α ≠ 0) (ha : 0 < a) (ht : 0 < t) :
    powerMean α a t = ((a ^ α + t ^ α) / 2) ^ (1 / α) := by
  simp [powerMean, hα, not_or.mpr ⟨not_le.mpr ha, not_le.mpr ht⟩]

theorem powerMean_of_neg_of_nonpos {α a t : ℝ} (hα : α < 0) (h0 : a ≤ 0 ∨ t ≤ 0) :
    powerMean α a t = 0 := by simp [powerMean, hα.ne, h0, not_lt.mpr hα.le]

@[simp] theorem powerMean_zero (a t : ℝ) : powerMean 0 a t = coherenceGM a t := by
  simp [powerMean, coherenceGM]

/-- At $\alpha = 1$, `powerMean` coincides with `coherenceAM` on $[0, \infty)^2$. -/
theorem powerMean_one {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    powerMean 1 a t = coherenceAM a t := by
  rw [powerMean_def, coherenceAM_def]; split_ifs with h1 h2 h3
  · norm_num at h1
  · simp [max_eq_left ha, max_eq_left ht]
  · norm_num at h3
  · simp

/-- At $\alpha = -1$, `powerMean` coincides with `coherenceHM` on $[0, \infty)^2$. -/
theorem powerMean_neg_one {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    powerMean (-1) a t = coherenceHM a t := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [powerMean_def]
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [powerMean_def]
    · have hsum : a + t ≠ 0 := by linarith
      rw [powerMean_of_ne_zero_of_pos (by norm_num) ha_pos ht_pos,
        coherenceHM_of_add_ne_zero hsum, show (1 : ℝ) / -1 = -1 by norm_num,
        Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg_one]
      field_simp [ha_pos.ne', ht_pos.ne', hsum]; ring

/-- Symmetry of `powerMean α` in its two channel arguments. -/
theorem powerMean_comm (α a t : ℝ) : powerMean α a t = powerMean α t a := by
  by_cases h1 : α = 0
  · simp [powerMean_def, h1, mul_comm]
  · by_cases h2 : a ≤ 0 ∨ t ≤ 0
    · by_cases h3 : 0 < α <;> simp [powerMean_def, h1, h2, h2.symm, h3, add_comm]
    · simp [powerMean_def, h1, h2, show ¬ (t ≤ 0 ∨ a ≤ 0) from fun h ↦ h2 h.symm, add_comm]

theorem coherenceAM_mem_Icc {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : coherenceAM a t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [coherenceAM_def, Set.mem_Icc]; constructor <;> linarith [ha.1, ha.2, ht.1, ht.2]

theorem coherenceHM_mem_Icc {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : coherenceHM a t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [coherenceHM_def]; split_ifs with hsum
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < a + t := lt_of_le_of_ne (add_nonneg ha.1 ht.1) (Ne.symm hsum)
    refine ⟨div_nonneg (by positivity [ha.1, ht.1]) hpos.le,
      (div_le_one hpos).mpr (by nlinarith [ha.1, ha.2, ht.1, ht.2])⟩

theorem coherenceGM_mem_Icc {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : coherenceGM a t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [ha.1, ha.2, ht.1, ht.2]⟩⟩

theorem coherenceQuad_mem_Icc {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : coherenceQuad a t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [coherenceQuad_def, Set.mem_Icc]; constructor <;> nlinarith [ha.1, ha.2, ht.1, ht.2]

theorem coherenceMin_mem_Icc {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : coherenceMin a t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min ha.1 ht.1, min_le_of_left_le ha.2⟩

theorem coherenceMax_mem_Icc {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : coherenceMax a t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_of_le_left ha.1, max_le ha.2 ht.2⟩

/-- On $[0, 1]^2$, `powerMean α` takes values in $[0, 1]$ for every $\alpha \in \mathbb{R}$. -/
theorem powerMean_mem_Icc (α : ℝ) {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : powerMean α a t ∈ Set.Icc (0 : ℝ) 1 := by
  rcases eq_or_ne α 0 with rfl | hα
  · simpa using coherenceGM_mem_Icc ha ht
  · rw [powerMean_def]; split_ifs with h0 hle hpos
    · exact False.elim (hα h0)
    · rw [max_eq_left ha.1, max_eq_left ht.1]
      have ha_le : a ^ α ≤ 1 := Real.rpow_le_one ha.1 ha.2 hpos.le
      have ht_le : t ^ α ≤ 1 := Real.rpow_le_one ht.1 ht.2 hpos.le
      have havg_nonneg : 0 ≤ (a ^ α + t ^ α) / 2 := by
        positivity [Real.rpow_nonneg ha.1 α, Real.rpow_nonneg ht.1 α]
      exact ⟨Real.rpow_nonneg havg_nonneg _,
        Real.rpow_le_one havg_nonneg (by linarith) (by positivity)⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · push Not at hle
      rcases lt_or_gt_of_ne hα with hneg | hpos
      · have ha_ge : 1 ≤ a ^ α := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hle.1 ha.2 hneg.le
        have ht_ge : 1 ≤ t ^ α := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hle.2 ht.2 hneg.le
        exact ⟨Real.rpow_nonneg (by linarith) _,
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
            (div_nonpos_of_nonneg_of_nonpos zero_le_one hneg.le)⟩
      · have ha_le : a ^ α ≤ 1 := Real.rpow_le_one ha.1 ha.2 hpos.le
        have ht_le : t ^ α ≤ 1 := Real.rpow_le_one ht.1 ht.2 hpos.le
        have havg_nonneg : 0 ≤ (a ^ α + t ^ α) / 2 := by positivity [hle.1, hle.2]
        exact ⟨Real.rpow_nonneg havg_nonneg _,
          Real.rpow_le_one havg_nonneg (by linarith) (by positivity)⟩

/-- Positivity of `powerMean α a t` whenever `0 < a` and `0 < t`. -/
theorem powerMean_pos (α : ℝ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    0 < powerMean α a t := by
  rcases eq_or_ne α 0 with rfl | hα
  · rw [powerMean_zero]; exact coherenceGM_pos ha ht
  · rw [powerMean_of_ne_zero_of_pos hα ha ht]; positivity

/-- On $(0, 1)^2$, `powerMean α a t < 1` for every $\alpha \in \mathbb{R}$. -/
theorem powerMean_lt_one_of_mem_Ioo (α : ℝ) {a t : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : powerMean α a t < 1 := by
  rcases eq_or_ne α 0 with rfl | hα
  · rw [powerMean_zero, coherenceGM_def, Real.sqrt_lt' zero_lt_one]
    nlinarith [ha.1, ha.2, ht.1, ht.2]
  · rw [powerMean_of_ne_zero_of_pos hα ha.1 ht.1]
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · have ha_gt : 1 < a ^ α := Real.one_lt_rpow_of_pos_of_lt_one_of_neg ha.1 ha.2 hneg
      have ht_gt : 1 < t ^ α := Real.one_lt_rpow_of_pos_of_lt_one_of_neg ht.1 ht.2 hneg
      exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (one_div_neg.mpr hneg)
    · have ha_lt : a ^ α < 1 := Real.rpow_lt_one ha.1.le ha.2 hpos
      have ht_lt : t ^ α < 1 := Real.rpow_lt_one ht.1.le ht.2 hpos
      exact Real.rpow_lt_one (by positivity [ha.1, ht.1]) (by linarith) (one_div_pos.mpr hpos)

/-- Diagonal normalization of `powerMean α`: for `0 ≤ x`, `powerMean α x x = x`. -/
theorem powerMean_self (α : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    powerMean α x x = x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rcases lt_trichotomy α 0 with hneg | rfl | hpos
    · exact powerMean_of_neg_of_nonpos hneg (Or.inl le_rfl)
    · simp
    · simp [powerMean_def, hpos.ne', hpos, Real.zero_rpow hpos.ne']
  · rcases eq_or_ne α 0 with rfl | hα
    · rw [powerMean_zero, coherenceGM_self hx_pos.le]
    · rw [powerMean_of_ne_zero_of_pos hα hx_pos hx_pos]
      have hhalf : (x ^ α + x ^ α) / 2 = x ^ α := by ring
      rw [hhalf, ← Real.rpow_mul hx_pos.le, mul_one_div_cancel hα, Real.rpow_one]

/-- Continuity of $\alpha \mapsto M_\alpha(a, t)$ at $\alpha = 0$ for positive channels:
$\lim_{\alpha \to 0} M_\alpha(a, t) = \sqrt{a \cdot t}$. -/
theorem tendsto_powerMean_zero {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Tendsto (fun α ↦ powerMean α a t) (𝓝 0) (𝓝 (coherenceGM a t)) := by
  let g : ℝ → ℝ :=
    fun α ↦ Real.log ((Real.exp (α * Real.log a) + Real.exp (α * Real.log t)) / 2)
  have hda : HasDerivAt (fun α ↦ Real.exp (α * Real.log a)) (Real.log a) 0 := by
    have h := (Real.hasDerivAt_exp (0 * Real.log a)).comp 0
      ((hasDerivAt_id 0).mul_const (Real.log a))
    rwa [zero_mul, Real.exp_zero, one_mul, one_mul] at h
  have hdt : HasDerivAt (fun α ↦ Real.exp (α * Real.log t)) (Real.log t) 0 := by
    have h := (Real.hasDerivAt_exp (0 * Real.log t)).comp 0
      ((hasDerivAt_id 0).mul_const (Real.log t))
    rwa [zero_mul, Real.exp_zero, one_mul, one_mul] at h
  have hd_avg : HasDerivAt
      (fun α ↦ (Real.exp (α * Real.log a) + Real.exp (α * Real.log t)) / 2)
      ((Real.log a + Real.log t) / 2) 0 := (hda.add hdt).div_const 2
  have hval0 : (Real.exp (0 * Real.log a) + Real.exp (0 * Real.log t)) / 2 = 1 := by norm_num
  have hdg : HasDerivAt g ((Real.log a + Real.log t) / 2) 0 := by
    have hlog := hd_avg.log (by rw [hval0]; norm_num)
    rwa [hval0, div_one] at hlog
  have hg0 : g 0 = 0 := by simp [g]
  have hslope : Tendsto (fun α ↦ (1 / α) * g α) (𝓝[≠] (0 : ℝ))
      (𝓝 ((Real.log a + Real.log t) / 2)) := by
    refine ((hasDerivAt_iff_tendsto_slope_zero).mp hdg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α _
    simp only [hg0, sub_zero, zero_add, smul_eq_mul, inv_eq_one_div]
  have hexp_lim : Real.exp ((Real.log a + Real.log t) / 2) = coherenceGM a t := by
    rw [coherenceGM_def, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (mul_pos ha ht),
      Real.log_mul ha.ne' ht.ne']; ring_nf
  have hpunct : Tendsto (fun α ↦ powerMean α a t) (𝓝[≠] (0 : ℝ)) (𝓝 (coherenceGM a t)) := by
    have hexp_tend : Tendsto (fun α ↦ Real.exp ((1 / α) * g α)) (𝓝[≠] (0 : ℝ))
        (𝓝 (coherenceGM a t)) := by
      have h := Real.continuous_exp.continuousAt.tendsto.comp hslope
      rwa [hexp_lim] at h
    refine hexp_tend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    rw [powerMean_of_ne_zero_of_pos hα ha ht]
    have hpos_avg : 0 < (a ^ α + t ^ α) / 2 := by positivity
    rw [Real.rpow_def_of_pos hpos_avg, mul_comm]
    simp only [g, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ht]
    simp_rw [mul_comm α]
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hpunct ε hε
  refine ⟨δ, hδ, fun {α} hdist ↦ ?_⟩
  rcases eq_or_ne α 0 with rfl | hα
  · simpa [powerMean_zero] using hε
  · exact hball hα hdist

private lemma tendsto_powerMean_atTop_of_le {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) :
    Tendsto (fun α ↦ powerMean α a t) atTop (𝓝 t) := by
  have ht : 0 < t := lt_of_lt_of_le ha hat
  have h_lower : Tendsto (fun α : ℝ ↦ t * (1 / 2 : ℝ) ^ (1 / α)) atTop (𝓝 t) := by
    have h1 : Tendsto (fun α : ℝ ↦ (1 : ℝ) / α) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun α : ℝ ↦ (1 / 2 : ℝ) ^ (1 / α)) atTop (𝓝 ((1 / 2 : ℝ) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow (by norm_num)).tendsto.comp h1
    simpa using tendsto_const_nhds.mul h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    rw [powerMean_of_ne_zero_of_pos hα.ne' ha ht]
    have ha_nonneg : 0 ≤ a ^ α := by positivity
    have h1 : (t ^ α / 2) ^ (1 / α) ≤ ((a ^ α + t ^ α) / 2) ^ (1 / α) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have h2 : (t ^ α / 2) ^ (1 / α) = t * (1 / 2 : ℝ) ^ (1 / α) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul ht.le, mul_one_div_cancel hα.ne', Real.rpow_one, ← one_div]
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    rw [powerMean_of_ne_zero_of_pos hα.ne' ha ht]
    have hpow : a ^ α ≤ t ^ α := Real.rpow_le_rpow ha.le hat hα.le
    have h1 : ((a ^ α + t ^ α) / 2) ^ (1 / α) ≤ (t ^ α) ^ (1 / α) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    rwa [← Real.rpow_mul ht.le, mul_one_div_cancel hα.ne', Real.rpow_one] at h1

/-- Upper compensability limit: $\lim_{\alpha \to +\infty} M_\alpha(a, t) = \max(a, t)$ for
positive channels. -/
theorem tendsto_powerMean_atTop {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Tendsto (fun α ↦ powerMean α a t) atTop (𝓝 (coherenceMax a t)) := by
  rw [coherenceMax_def]
  rcases le_total a t with hat | hta
  · rw [max_eq_right hat]; exact tendsto_powerMean_atTop_of_le ha hat
  · rw [max_eq_left hta]
    simpa only [powerMean_comm _ a t] using tendsto_powerMean_atTop_of_le ht hta

private lemma tendsto_powerMean_atBot_of_le {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) :
    Tendsto (fun α ↦ powerMean α a t) atBot (𝓝 a) := by
  have ht : 0 < t := lt_of_lt_of_le ha hat
  have h_upper : Tendsto (fun α : ℝ ↦ a * (1 / 2 : ℝ) ^ (1 / α)) atBot (𝓝 a) := by
    have h1 : Tendsto (fun α : ℝ ↦ (1 : ℝ) / α) atBot (𝓝 0) :=
      tendsto_const_nhds.div_atBot tendsto_id
    have h2 : Tendsto (fun α : ℝ ↦ (1 / 2 : ℝ) ^ (1 / α)) atBot (𝓝 ((1 / 2 : ℝ) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow (by norm_num)).tendsto.comp h1
    simpa using tendsto_const_nhds.mul h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with α hα
    rw [powerMean_of_ne_zero_of_pos hα.ne ha ht]
    have hpow : t ^ α ≤ a ^ α := Real.rpow_le_rpow_of_nonpos ha hat hα.le
    have hexp : 1 / α ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hα.le
    have h1 : (a ^ α) ^ (1 / α) ≤ ((a ^ α + t ^ α) / 2) ^ (1 / α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hexp
    rwa [← Real.rpow_mul ha.le, mul_one_div_cancel hα.ne, Real.rpow_one] at h1
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with α hα
    rw [powerMean_of_ne_zero_of_pos hα.ne ha ht]
    have ht_pos : 0 < t ^ α := by positivity
    have hexp : 1 / α ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hα.le
    have h1 : ((a ^ α + t ^ α) / 2) ^ (1 / α) ≤ (a ^ α / 2) ^ (1 / α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hexp
    have h2 : (a ^ α / 2) ^ (1 / α) = a * (1 / 2 : ℝ) ^ (1 / α) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul ha.le, mul_one_div_cancel hα.ne, Real.rpow_one, ← one_div]
    linarith

/-- Lower compensability limit: $\lim_{\alpha \to -\infty} M_\alpha(a, t) = \min(a, t)$ for
positive channels. -/
theorem tendsto_powerMean_atBot {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Tendsto (fun α ↦ powerMean α a t) atBot (𝓝 (coherenceMin a t)) := by
  rw [coherenceMin_def]
  rcases le_total a t with hat | hta
  · rw [min_eq_left hat]; exact tendsto_powerMean_atBot_of_le ha hat
  · rw [min_eq_right hta]
    simpa only [powerMean_comm _ a t] using tendsto_powerMean_atBot_of_le ht hta

/-- Reflection identity $M_{-\alpha}(a, t) \cdot M_\alpha(a, t) = a \cdot t$ for positive
channels. -/
theorem powerMean_neg_mul (α : ℝ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    powerMean (-α) a t * powerMean α a t = a * t := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [powerMean_zero, coherenceGM_def, Real.mul_self_sqrt (mul_pos ha ht).le]
  · rw [powerMean_of_ne_zero_of_pos (neg_ne_zero.mpr hα) ha ht,
      powerMean_of_ne_zero_of_pos hα ha ht]
    have ha_pos : 0 < a ^ α := Real.rpow_pos_of_pos ha α
    have ht_pos : 0 < t ^ α := Real.rpow_pos_of_pos ht α
    have hsum_eq : (a ^ (-α) + t ^ (-α)) / 2 =
        ((a ^ α + t ^ α) / 2) * ((a * t) ^ α)⁻¹ := by
      rw [Real.rpow_neg ha.le, Real.rpow_neg ht.le, Real.mul_rpow ha.le ht.le]
      field_simp [ha_pos.ne', ht_pos.ne']; ring
    have hexp : (1 : ℝ) / -α = -(1 / α) := by ring
    rw [hsum_eq, hexp, Real.rpow_neg (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_mul (mul_pos ha ht).le, mul_one_div_cancel hα, Real.rpow_one]
    have hden_pos : 0 < ((a ^ α + t ^ α) / 2) ^ (1 / α) := by positivity
    field_simp [hden_pos.ne']

private lemma powerMean_zero_lt {q a t : ℝ} (hq : 0 < q) (ha : 0 < a) (ht : 0 < t)
    (hat : a ≠ t) : powerMean 0 a t < powerMean q a t := by
  rw [powerMean_zero, coherenceGM_def, powerMean_of_ne_zero_of_pos hq.ne' ha ht]
  have hxy : a ^ q ≠ t ^ q := fun h ↦
    hat ((Real.rpow_left_injOn hq.ne').eq_iff ha.le ht.le |>.mp h)
  have hdiff : √(a ^ q) ≠ √(t ^ q) := fun h ↦
    hxy ((Real.sqrt_inj (by positivity) (by positivity)).mp h)
  have hsq : 0 < (√(a ^ q) - √(t ^ q)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hdiff)
  have hsqrt_mul : √(a ^ q) * √(t ^ q) = √((a * t) ^ q) := by
    rw [← Real.sqrt_mul (by positivity), Real.mul_rpow ha.le ht.le]
  have hamgm : √((a * t) ^ q) < (a ^ q + t ^ q) / 2 := by
    nlinarith [Real.mul_self_sqrt (by positivity : 0 ≤ a ^ q),
      Real.mul_self_sqrt (by positivity : 0 ≤ t ^ q)]
  have hpow_lt : (√(a * t)) ^ q < (a ^ q + t ^ q) / 2 := by
    rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos ha ht).le, mul_comm (1 / 2 : ℝ) q,
      Real.rpow_mul (mul_pos ha ht).le, ← Real.sqrt_eq_rpow]
  calc
    √(a * t) = ((√(a * t)) ^ q) ^ (1 / q) := by
      rw [← Real.rpow_mul (Real.sqrt_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one]
    _ < ((a ^ q + t ^ q) / 2) ^ (1 / q) :=
      Real.rpow_lt_rpow (by positivity) hpow_lt (by positivity)

private lemma powerMean_lt_of_pos {p q a t : ℝ} (hp : 0 < p) (hpq : p < q) (ha : 0 < a)
    (ht : 0 < t) (hat : a ≠ t) : powerMean p a t < powerMean q a t := by
  have hq : 0 < q := lt_trans hp hpq
  rw [powerMean_of_ne_zero_of_pos hp.ne' ha ht, powerMean_of_ne_zero_of_pos hq.ne' ha ht]
  have hr : 1 < q / p := (one_lt_div hp).mpr hpq
  have hxy : a ^ p ≠ t ^ p := fun h ↦
    hat ((Real.rpow_left_injOn hp.ne').eq_iff ha.le ht.le |>.mp h)
  have hconv := (strictConvexOn_rpow hr).2 (Set.mem_Ici.mpr (by positivity : 0 ≤ a ^ p))
    (Set.mem_Ici.mpr (by positivity : 0 ≤ t ^ p)) hxy
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hconv' : ((a ^ p + t ^ p) / 2) ^ (q / p) < (a ^ q + t ^ q) / 2 := by
    have h1 : (1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * t ^ p = (a ^ p + t ^ p) / 2 := by ring
    have h2 : (1 / 2 : ℝ) * (a ^ p) ^ (q / p) + (1 / 2 : ℝ) * (t ^ p) ^ (q / p) =
        (a ^ q + t ^ q) / 2 := by
      rw [← Real.rpow_mul ha.le, ← Real.rpow_mul ht.le, mul_div_cancel₀ q hp.ne']; ring
    rwa [h1, h2] at hconv
  calc
    ((a ^ p + t ^ p) / 2) ^ (1 / p)
        = (((a ^ p + t ^ p) / 2) ^ (q / p)) ^ (1 / q) := by
      rw [← Real.rpow_mul (by positivity)]
      have hexp : (q / p) * (1 / q) = 1 / p := by field_simp [hp.ne', hq.ne']
      rw [hexp]
    _ < ((a ^ q + t ^ q) / 2) ^ (1 / q) :=
      Real.rpow_lt_rpow (by positivity) hconv' (by positivity)

/-- Strict monotonicity of the compensability spectrum $\alpha \mapsto M_\alpha(a, t)$ on
$\mathbb{R}$ whenever $0 < a$, $0 < t$, and $a \ne t$. -/
theorem powerMean_strictMonoOn {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (hat : a ≠ t) :
    StrictMonoOn (fun α ↦ powerMean α a t) Set.univ := by
  intro p _ q _ hpq
  rcases lt_trichotomy p 0 with hp_neg | rfl | hp_pos
  · have h_neg_zero : powerMean p a t < powerMean 0 a t := by
      have h0q : powerMean 0 a t < powerMean (-p) a t :=
        powerMean_zero_lt (neg_pos.mpr hp_neg) ha ht hat
      have hmul := powerMean_neg_mul (-p) ha ht
      rw [neg_neg] at hmul
      have hp_pos' : 0 < powerMean p a t := powerMean_pos p ha ht
      have hsqrt_pos : 0 < √(a * t) := Real.sqrt_pos.mpr (mul_pos ha ht)
      rw [powerMean_zero, coherenceGM_def] at h0q ⊢
      have hmul_lt : powerMean p a t * √(a * t) < √(a * t) * √(a * t) := by
        calc
          powerMean p a t * √(a * t) < powerMean p a t * powerMean (-p) a t :=
            mul_lt_mul_of_pos_left h0q hp_pos'
          _ = a * t := hmul
          _ = √(a * t) * √(a * t) := (Real.mul_self_sqrt (mul_pos ha ht).le).symm
      exact lt_of_mul_lt_mul_right hmul_lt hsqrt_pos.le
    rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
    · have h_opp : powerMean (-q) a t < powerMean (-p) a t :=
        powerMean_lt_of_pos (neg_pos.mpr hq_neg) (neg_lt_neg hpq) ha ht hat
      have hmulp := powerMean_neg_mul (-p) ha ht
      have hmulq := powerMean_neg_mul (-q) ha ht
      rw [neg_neg] at hmulp hmulq
      have hp_pos' : 0 < powerMean p a t := powerMean_pos p ha ht
      have hmq_pos : 0 < powerMean (-q) a t := powerMean_pos (-q) ha ht
      have hmul_lt : powerMean p a t * powerMean (-q) a t <
          powerMean q a t * powerMean (-q) a t := by
        calc
          powerMean p a t * powerMean (-q) a t < powerMean p a t * powerMean (-p) a t :=
            mul_lt_mul_of_pos_left h_opp hp_pos'
          _ = a * t := hmulp
          _ = powerMean q a t * powerMean (-q) a t := hmulq.symm
      exact lt_of_mul_lt_mul_right hmul_lt hmq_pos.le
    · exact h_neg_zero
    · exact lt_trans h_neg_zero (powerMean_zero_lt hq_pos ha ht hat)
  · exact powerMean_zero_lt hpq ha ht hat
  · exact powerMean_lt_of_pos hp_pos hpq ha ht hat

/-! ### Section 2: Log-Additivity and Impossibility Across the Spectrum -/

/-- Exact additive log-cost decomposition of the geometric mean:
$-\log C_{\mathrm{GM}}(a, t) = -\frac{1}{2} \log a - \frac{1}{2} \log t$ on $(0, 1]^2$. -/
theorem neg_log_coherenceGM {a t : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    -Real.log (coherenceGM a t) = -(1 / 2 : ℝ) * Real.log a - (1 / 2 : ℝ) * Real.log t := by
  rw [coherenceGM_def, Real.sqrt_eq_rpow, Real.log_rpow (mul_pos ha.1 ht.1),
    Real.log_mul ha.1.ne' ht.1.ne']; ring

/-- Impossibility of an additive log-cost decomposition for any nonzero finite exponent
$\alpha \ne 0$. -/
theorem not_log_additive_powerMean {α : ℝ} (hα : α ≠ 0) :
    ¬ ∃ f g : ℝ → ℝ, ∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      -Real.log (powerMean α a t) = f (-Real.log a) + g (-Real.log t) := by
  rintro ⟨f, g, hfg⟩
  let F : ℝ → ℝ := fun a ↦ Real.exp (-α * f (-Real.log a))
  let G : ℝ → ℝ := fun t ↦ Real.exp (-α * g (-Real.log t))
  have hprod : ∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      a ^ α + t ^ α = 2 * F a * G t := by
    intro a ha t ht
    have hlog := hfg a ha t ht
    rw [powerMean_of_ne_zero_of_pos hα ha.1 ht.1] at hlog
    have havg_pos : 0 < (a ^ α + t ^ α) / 2 := by positivity [ha.1, ht.1]
    rw [Real.log_rpow havg_pos] at hlog
    have hlog_avg : Real.log ((a ^ α + t ^ α) / 2) =
        (-α * f (-Real.log a)) + (-α * g (-Real.log t)) := by
      calc
        Real.log ((a ^ α + t ^ α) / 2)
            = (-α) * (-(1 / α * Real.log ((a ^ α + t ^ α) / 2))) := by field_simp [hα]
        _ = (-α) * (f (-Real.log a) + g (-Real.log t)) := by rw [hlog]
        _ = (-α * f (-Real.log a)) + (-α * g (-Real.log t)) := by ring
    have hexp := congrArg Real.exp hlog_avg
    rw [Real.exp_log havg_pos, Real.exp_add] at hexp
    change (a ^ α + t ^ α) / 2 = F a * G t at hexp
    linarith
  have h1_mem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h11 : (2 : ℝ) = 2 * F 1 * G 1 := by
    have h := hprod 1 h1_mem 1 h1_mem; norm_num at h; exact h
  have hh1 : (1 / 2 : ℝ) ^ α + 1 = 2 * F (1 / 2) * G 1 := by
    simpa using hprod (1 / 2) hhalf_mem 1 h1_mem
  have h1h : 1 + (1 / 2 : ℝ) ^ α = 2 * F 1 * G (1 / 2) := by
    simpa using hprod 1 h1_mem (1 / 2) hhalf_mem
  have hhh : (1 / 2 : ℝ) ^ α + (1 / 2 : ℝ) ^ α = 2 * F (1 / 2) * G (1 / 2) :=
    hprod (1 / 2) hhalf_mem (1 / 2) hhalf_mem
  set u : ℝ := (1 / 2 : ℝ) ^ α
  have hu_sq : (u - 1) ^ 2 = 0 := by
    calc
      (u - 1) ^ 2 = (u + 1) * (1 + u) - 4 * u := by ring
      _ = (2 * F (1 / 2) * G 1) * (2 * F 1 * G (1 / 2)) -
          2 * (2 * F (1 / 2) * G (1 / 2)) := by rw [hh1, h1h]; linarith [hhh]
      _ = (2 * F 1 * G 1 - 2) * (2 * F (1 / 2) * G (1 / 2)) := by ring
      _ = 0 := by rw [← h11]; ring
  have hu1 : u = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hu_sq)
  have hlog_u := congrArg Real.log hu1
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 1 / 2), Real.log_one] at hlog_u
  have hlog_half : Real.log (1 / 2 : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  exact hα ((mul_eq_zero.mp hlog_u).resolve_right hlog_half)

private lemma not_log_additive_of_four_points {C : ℝ → ℝ → ℝ}
    (h11_pos : 0 < C 1 1) (hh1_pos : 0 < C (1 / 2) 1)
    (h1h_pos : 0 < C 1 (1 / 2)) (hhh_pos : 0 < C (1 / 2) (1 / 2))
    (hne : C 1 1 * C (1 / 2) (1 / 2) ≠ C (1 / 2) 1 * C 1 (1 / 2)) :
    ¬ ∃ f g : ℝ → ℝ, ∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      -Real.log (C a t) = f (-Real.log a) + g (-Real.log t) := by
  rintro ⟨f, g, hfg⟩
  have h1_mem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlog : Real.log (C 1 1) + Real.log (C (1 / 2) (1 / 2)) =
      Real.log (C (1 / 2) 1) + Real.log (C 1 (1 / 2)) := by
    linarith [hfg 1 h1_mem 1 h1_mem, hfg (1 / 2) hhalf_mem 1 h1_mem,
      hfg 1 h1_mem (1 / 2) hhalf_mem, hfg (1 / 2) hhalf_mem (1 / 2) hhalf_mem]
  rw [← Real.log_mul h11_pos.ne' hhh_pos.ne', ← Real.log_mul hh1_pos.ne' h1h_pos.ne'] at hlog
  exact hne (Real.log_injOn_pos (Set.mem_Ioi.mpr (mul_pos h11_pos hhh_pos))
    (Set.mem_Ioi.mpr (mul_pos hh1_pos h1h_pos)) hlog)

/-- Impossibility of an additive log-cost decomposition for `coherenceMax` ($M_{+\infty}$). -/
theorem not_log_additive_coherenceMax :
    ¬ ∃ f g : ℝ → ℝ, ∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      -Real.log (coherenceMax a t) = f (-Real.log a) + g (-Real.log t) := by
  refine not_log_additive_of_four_points ?_ ?_ ?_ ?_ ?_ <;>
    simp only [coherenceMax_def] <;> norm_num

/-- Impossibility of an additive log-cost decomposition for `coherenceMin` ($M_{-\infty}$). -/
theorem not_log_additive_coherenceMin :
    ¬ ∃ f g : ℝ → ℝ, ∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      -Real.log (coherenceMin a t) = f (-Real.log a) + g (-Real.log t) := by
  refine not_log_additive_of_four_points ?_ ?_ ?_ ?_ ?_ <;>
    simp only [coherenceMin_def] <;> norm_num

/-- Path-level additive log-cost decomposition of the geometric mean along any finite sequence
of edges with channel values in $(0, 1]^2$. -/
theorem sum_neg_log_coherenceGM_path (edges : List (ℝ × ℝ))
    (hedges : ∀ e ∈ edges, e.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ e.2 ∈ Set.Ioc (0 : ℝ) 1) :
    (edges.map (fun e ↦ -Real.log (coherenceGM e.1 e.2))).sum =
      (1 / 2 : ℝ) * (edges.map (fun e ↦ -Real.log e.1)).sum +
      (1 / 2 : ℝ) * (edges.map (fun e ↦ -Real.log e.2)).sum := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    have he := hedges e List.mem_cons_self
    have hes := fun x hx ↦ hedges x (List.mem_cons_of_mem e hx)
    simp only [List.map_cons, List.sum_cons]
    linarith [neg_log_coherenceGM he.1 he.2, ih hes]

/-- Impossibility of an additive log-cost decomposition for `coherenceQuad` on $(0, 1]^2$. -/
theorem not_log_additive_coherenceQuad :
    ¬ ∃ f g : ℝ → ℝ, ∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      -Real.log (coherenceQuad a t) = f (-Real.log a) + g (-Real.log t) := by
  refine not_log_additive_of_four_points ?_ ?_ ?_ ?_ ?_ <;>
    simp only [coherenceQuad_def] <;> norm_num

/-! ### Section 3: Compensability Ordering Chain, Position of Quad, and Benchmarks -/

/-- Lower order-statistic bound: $C_{\min}(a, t) \le C_{\mathrm{HM}}(a, t)$ on $[0, 1]^2$. -/
theorem coherenceMin_le_coherenceHM {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : coherenceMin a t ≤ coherenceHM a t := by
  rw [coherenceMin_def, coherenceHM_def]; split_ifs with hsum
  · have ha0 : a = 0 := by linarith [ha.1, ht.1]
    subst ha0; simp [ht.1]
  · have hpos : 0 < a + t := lt_of_le_of_ne (add_nonneg ha.1 ht.1) (Ne.symm hsum)
    rw [le_div_iff₀ hpos]
    rcases le_total a t with hat | hta
    · rw [min_eq_left hat]; nlinarith [ha.1]
    · rw [min_eq_right hta]; nlinarith [ht.1]

/-- Harmonic--geometric inequality: $C_{\mathrm{HM}}(a, t) \le C_{\mathrm{GM}}(a, t)$ on
$[0, 1]^2$. -/
theorem coherenceHM_le_coherenceGM {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : coherenceHM a t ≤ coherenceGM a t := by
  rw [coherenceHM_def, coherenceGM_def]; split_ifs with hsum
  · exact Real.sqrt_nonneg _
  · have hpos : 0 < a + t := lt_of_le_of_ne (add_nonneg ha.1 ht.1) (Ne.symm hsum)
    rw [div_le_iff₀ hpos]
    have hsqrt_nonneg : 0 ≤ √(a * t) := Real.sqrt_nonneg _
    have hsq : (2 * √(a * t)) ^ 2 ≤ (a + t) ^ 2 := by
      calc
        (2 * √(a * t)) ^ 2 = 4 * (√(a * t) * √(a * t)) := by ring
        _ = 4 * (a * t) := by rw [Real.mul_self_sqrt (mul_nonneg ha.1 ht.1)]
        _ ≤ (a + t) ^ 2 := by nlinarith [sq_nonneg (a - t)]
    have h2sqrt : 2 * √(a * t) ≤ a + t := by nlinarith
    calc
      2 * a * t = 2 * (√(a * t) * √(a * t)) := by
        rw [Real.mul_self_sqrt (mul_nonneg ha.1 ht.1)]; ring
      _ = (2 * √(a * t)) * √(a * t) := by ring
      _ ≤ (a + t) * √(a * t) := mul_le_mul_of_nonneg_right h2sqrt hsqrt_nonneg
      _ = √(a * t) * (a + t) := mul_comm _ _

/-- Geometric--arithmetic inequality: $C_{\mathrm{GM}}(a, t) \le C_{\mathrm{AM}}(a, t)$ on
$[0, 1]^2$. -/
theorem coherenceGM_le_coherenceAM {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : coherenceGM a t ≤ coherenceAM a t := by
  rw [coherenceGM_def, coherenceAM_def, Real.sqrt_le_iff]
  exact ⟨by linarith [ha.1, ht.1], by nlinarith [sq_nonneg (a - t)]⟩

/-- Arithmetic--maximum inequality: $C_{\mathrm{AM}}(a, t) \le C_{\max}(a, t)$ for all
$a, t \in \mathbb{R}$. -/
theorem coherenceAM_le_coherenceMax (a t : ℝ) :
    coherenceAM a t ≤ coherenceMax a t := by
  rw [coherenceAM_def, coherenceMax_def]; linarith [le_max_left a t, le_max_right a t]

/-- Equality across the compensability chain holds if and only if $a = t$. -/
theorem coherenceMin_eq_coherenceMax_iff (a t : ℝ) :
    coherenceMin a t = coherenceMax a t ↔ a = t := by
  rw [coherenceMin_def, coherenceMax_def]
  rcases le_total a t with hat | hta
  · rw [min_eq_left hat, max_eq_right hat]
  · rw [min_eq_right hta, max_eq_left hta, eq_comm]

/-- Strict inequality $C_{\min}(a, t) < C_{\mathrm{HM}}(a, t)$ for distinct positive
channels. -/
theorem coherenceMin_lt_coherenceHM {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (hat : a ≠ t) :
    coherenceMin a t < coherenceHM a t := by
  have hsum : 0 < a + t := add_pos ha ht
  rw [coherenceMin_def, coherenceHM_of_add_ne_zero hsum.ne', lt_div_iff₀ hsum]
  rcases lt_or_gt_of_ne hat with hlt | hgt
  · rw [min_eq_left hlt.le]; nlinarith
  · rw [min_eq_right hgt.le]; nlinarith

/-- Strict inequality $C_{\mathrm{HM}}(a, t) < C_{\mathrm{GM}}(a, t)$ for distinct positive
channels. -/
theorem coherenceHM_lt_coherenceGM {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (hat : a ≠ t) :
    coherenceHM a t < coherenceGM a t := by
  have hsum : 0 < a + t := add_pos ha ht
  rw [coherenceHM_of_add_ne_zero hsum.ne', coherenceGM_def, div_lt_iff₀ hsum]
  have hsqrt_pos : 0 < √(a * t) := Real.sqrt_pos.mpr (mul_pos ha ht)
  have hsq : (2 * √(a * t)) ^ 2 < (a + t) ^ 2 := by
    calc
      (2 * √(a * t)) ^ 2 = 4 * (√(a * t) * √(a * t)) := by ring
      _ = 4 * (a * t) := by rw [Real.mul_self_sqrt (mul_pos ha ht).le]
      _ < (a + t) ^ 2 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hat)]
  have h2sqrt : 2 * √(a * t) < a + t := by nlinarith
  calc
    2 * a * t = 2 * (√(a * t) * √(a * t)) := by
      rw [Real.mul_self_sqrt (mul_pos ha ht).le]; ring
    _ = (2 * √(a * t)) * √(a * t) := by ring
    _ < (a + t) * √(a * t) := mul_lt_mul_of_pos_right h2sqrt hsqrt_pos
    _ = √(a * t) * (a + t) := mul_comm _ _

/-- Strict inequality $C_{\mathrm{GM}}(a, t) < C_{\mathrm{AM}}(a, t)$ for distinct positive
channels. -/
theorem coherenceGM_lt_coherenceAM {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (hat : a ≠ t) :
    coherenceGM a t < coherenceAM a t := by
  rw [coherenceGM_def, coherenceAM_def, Real.sqrt_lt' (by linarith)]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hat)]

/-- Strict inequality $C_{\mathrm{AM}}(a, t) < C_{\max}(a, t)$ for distinct channels $a \ne t$. -/
theorem coherenceAM_lt_coherenceMax {a t : ℝ} (hat : a ≠ t) :
    coherenceAM a t < coherenceMax a t := by
  rw [coherenceAM_def, coherenceMax_def]
  rcases lt_or_gt_of_ne hat with hlt | hgt
  · rw [max_eq_right hlt.le]; linarith
  · rw [max_eq_left hgt.le]; linarith

/-- Exact excess of `coherenceQuad` over `coherenceAM`:
$C_{\mathrm{Quad}}(a, t) - C_{\mathrm{AM}}(a, t) = \frac{1}{2}(a(1 - a) + t(1 - t))$. -/
theorem coherenceQuad_sub_coherenceAM (a t : ℝ) :
    coherenceQuad a t - coherenceAM a t = (1 / 2 : ℝ) * (a * (1 - a) + t * (1 - t)) := by
  rw [coherenceQuad_def, coherenceAM_def]; ring

/-- On $[0, 1]^2$, `coherenceQuad` dominates `coherenceAM`. -/
theorem coherenceAM_le_coherenceQuad {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : coherenceAM a t ≤ coherenceQuad a t := by
  linarith [coherenceQuad_sub_coherenceAM a t, mul_nonneg ha.1 (sub_nonneg.mpr ha.2),
    mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]

/-- On $[0, 1]^2$, $C_{\mathrm{AM}}(a, t) = C_{\mathrm{Quad}}(a, t)$ if and only if
$a, t \in \{0, 1\}$. -/
theorem coherenceAM_eq_coherenceQuad_iff {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    coherenceAM a t = coherenceQuad a t ↔ (a = 0 ∨ a = 1) ∧ (t = 0 ∨ t = 1) := by
  rw [eq_comm, ← sub_eq_zero, coherenceQuad_sub_coherenceAM]
  have ha_nonneg : 0 ≤ a * (1 - a) := mul_nonneg ha.1 (sub_nonneg.mpr ha.2)
  have ht_nonneg : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  constructor
  · intro h
    obtain ⟨ha0, ht0⟩ := (add_eq_zero_iff_of_nonneg ha_nonneg ht_nonneg).mp (by linarith)
    exact ⟨(mul_eq_zero.mp ha0).imp_right fun h1 ↦ (sub_eq_zero.mp h1).symm,
      (mul_eq_zero.mp ht0).imp_right fun h1 ↦ (sub_eq_zero.mp h1).symm⟩
  · rintro ⟨rfl | rfl, rfl | rfl⟩ <;> norm_num

/-- Comparison between `coherenceQuad` and `coherenceMax`:
$C_{\mathrm{Quad}}(a, t) \le C_{\max}(a, t)$ iff $\max(a, t)^2 + (1 - \min(a, t))^2 \ge 1$. -/
theorem coherenceQuad_le_coherenceMax_iff (a t : ℝ) :
    coherenceQuad a t ≤ coherenceMax a t ↔ (max a t) ^ 2 + (1 - min a t) ^ 2 ≥ 1 := by
  rw [coherenceQuad_def, coherenceMax_def]
  rcases le_total a t with hat | hta
  · rw [max_eq_right hat, min_eq_left hat]
    have hid : t - (a * (2 - a) + t * (2 - t)) / 2 = (t ^ 2 + (1 - a) ^ 2 - 1) / 2 := by ring
    constructor <;> intro h <;> linarith
  · rw [max_eq_left hta, min_eq_right hta]
    have hid : a - (a * (2 - a) + t * (2 - t)) / 2 = (a ^ 2 + (1 - t) ^ 2 - 1) / 2 := by ring
    constructor <;> intro h <;> linarith

/-- On any balanced interior pair $a \in (0, 1)$, `coherenceQuad` strictly exceeds
`coherenceMax`. -/
theorem coherenceMax_lt_coherenceQuad_self {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    coherenceMax a a < coherenceQuad a a := by
  rw [coherenceMax_def, max_self, coherenceQuad_def]; nlinarith [ha.1, ha.2]

/-- `coherenceQuad` does not coincide on $[0, 1]^2$ with `powerMean α` for any
$\alpha \in \mathbb{R}$, nor with `coherenceMin`, nor with `coherenceMax`. -/
theorem not_exists_powerMean_eq_coherenceQuad :
    (¬ ∃ α : ℝ, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      powerMean α a t = coherenceQuad a t) ∧
    (¬ ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      coherenceMin a t = coherenceQuad a t) ∧
    (¬ ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      coherenceMax a t = coherenceQuad a t) := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hquad : coherenceQuad (1 / 2) (1 / 2) = 3 / 4 := by rw [coherenceQuad_def]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨α, hα⟩
    have hval := hα (1 / 2) hmem (1 / 2) hmem
    rw [powerMean_self α (by norm_num), hquad] at hval; norm_num at hval
  · intro hmin
    have hval := hmin (1 / 2) hmem (1 / 2) hmem
    rw [coherenceMin_def, min_self, hquad] at hval; norm_num at hval
  · intro hmax
    have hval := hmax (1 / 2) hmem (1 / 2) hmem
    rw [coherenceMax_def, max_self, hquad] at hval; norm_num at hval

/-- Balanced benchmark evaluation at $(A, T) = (0.6, 0.5)$: all named combinators lie in the
narrow band $[0.50, 0.60]$ with $C_{\min} = 0.50$, $C_{\mathrm{HM}} = 6/11$,
$0.54 < C_{\mathrm{GM}} < 0.55$, $C_{\mathrm{AM}} = 0.55$, and $C_{\max} = 0.60$. -/
theorem compensability_balanced_benchmark :
    coherenceMin (3 / 5) (1 / 2) = 1 / 2 ∧
    coherenceHM (3 / 5) (1 / 2) = 6 / 11 ∧
    (54 / 100 : ℝ) < coherenceGM (3 / 5) (1 / 2) ∧
    coherenceGM (3 / 5) (1 / 2) < 55 / 100 ∧
    coherenceAM (3 / 5) (1 / 2) = 11 / 20 ∧
    coherenceMax (3 / 5) (1 / 2) = 3 / 5 := by
  refine ⟨by rw [coherenceMin_def]; norm_num, by rw [coherenceHM_def]; norm_num, ?_, ?_,
    by rw [coherenceAM_def]; norm_num, by rw [coherenceMax_def]; norm_num⟩
  · rw [coherenceGM_def, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [coherenceGM_def, Real.sqrt_lt' (by norm_num)]; norm_num

/-- Imbalanced benchmark evaluation at $(A, T) = (0.9, 0.1)$: the spectrum sweeps $[0.10, 0.90]$
with $C_{\min} = 0.10$, $C_{\mathrm{HM}} = 0.18$, $C_{\mathrm{GM}} = 0.30$,
$C_{\mathrm{AM}} = 0.50$, and $C_{\max} = 0.90$. -/
theorem compensability_imbalanced_benchmark :
    coherenceMin (9 / 10) (1 / 10) = 1 / 10 ∧
    coherenceHM (9 / 10) (1 / 10) = 9 / 50 ∧
    coherenceGM (9 / 10) (1 / 10) = 3 / 10 ∧
    coherenceAM (9 / 10) (1 / 10) = 1 / 2 ∧
    coherenceMax (9 / 10) (1 / 10) = 9 / 10 := by
  refine ⟨by rw [coherenceMin_def]; norm_num, by rw [coherenceHM_def]; norm_num, ?_,
    by rw [coherenceAM_def]; norm_num, by rw [coherenceMax_def]; norm_num⟩
  rw [coherenceGM_def, show (9 / 10 : ℝ) * (1 / 10) = (3 / 10) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

end Papers.arxiv_2606_29118
