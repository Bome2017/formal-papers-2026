module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Bing, Chao Wang, "Adaptive Kernel Ridge
   Regression with Linear Structure: Sharp Oracle Inequalities and Minimax Optimality",
   arXiv:2605.11806, https://arxiv.org/abs/2605.11806. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Order

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sub-Root Functions, Kernel Complexity, and Critical Radius (`arXiv:2605.11806`)

Sub-root functions, repaired `lem_subroot_monotone` (continuity on `(0, ∞)`, unique positive
fixed point, and fixed-point ordering equivalence), kernel complexity $R(\lambda)$, right-continuity
at $0$, lower bound `lem_lb_delta_n`, and explicit critical-radius decay rates for polynomial and
exponential kernel spectra (`rem_var`).

## Main declarations

* `IsSubRoot`, `IsNontrivialSubRoot`, `IsSubRoot.continuousOn_Ioi`,
  `IsSubRoot.continuousOn_Ici_of_tendsto_zero`, `existsUnique_fixedPoint_of_isNontrivialSubRoot`,
  `subRootFixedPoint`, `le_subRootFixedPoint_iff`, `subRootFixedPoint_le_iff`: sub-root theory
  and fixed-point characterization (Lemma 4 / `lem_subroot_monotone`, repaired to `(0, ∞)`).
* `indicator_Ioi_isNontrivialSubRoot_not_continuousAt_zero`: nontrivial sub-root witness
  discontinuous at `0`.
* `kernelComplexity`, `summable_min_eigenvalue`, `isSubRoot_kernelComplexity`,
  `continuousOn_kernelComplexity_Ici`, `criticalRadius`, `criticalRadius_ge_min_div`: kernel
  complexity $R(\lambda)$ (`\eqref{kernel_complexity}`), critical radius $\delta_n$, and Lemma 3
  (`lem_lb_delta_n`).
* `criticalRadius_polynomial_rate`, `criticalRadius_exponential_rate`: non-asymptotic bounds
  $\delta_n \asymp n^{-2\beta/(2\beta+1)}$ and $\delta_n \asymp (\log n)/n$ from Remark 5.
-/

@[expose] public section

namespace Papers.arxiv_2605_11806

open Filter Topology
open scoped BigOperators

/-! ### Sub-root functions and repaired Lemma 4 (`lem_subroot_monotone`) -/

section SubRoot

/-- A function `ψ : ℝ → ℝ` is a sub-root function on `[0, ∞)` if it is nonnegative on `[0, ∞)`,
monotone on `[0, ∞)`, and `δ ↦ ψ δ / √δ` is antitone on `(0, ∞)`. -/
def IsSubRoot (ψ : ℝ → ℝ) : Prop :=
  (∀ δ, 0 ≤ δ → 0 ≤ ψ δ) ∧
    MonotoneOn ψ (Set.Ici 0) ∧
    AntitoneOn (fun δ ↦ ψ δ / Real.sqrt δ) (Set.Ioi 0)

theorem isSubRoot_def (ψ : ℝ → ℝ) :
    IsSubRoot ψ ↔
      (∀ δ, 0 ≤ δ → 0 ≤ ψ δ) ∧
        MonotoneOn ψ (Set.Ici 0) ∧
        AntitoneOn (fun δ ↦ ψ δ / Real.sqrt δ) (Set.Ioi 0) :=
  Iff.rfl

@[simp]
theorem isSubRoot_iff (ψ : ℝ → ℝ) :
    IsSubRoot ψ ↔
      (∀ δ, 0 ≤ δ → 0 ≤ ψ δ) ∧
        MonotoneOn ψ (Set.Ici 0) ∧
        AntitoneOn (fun δ ↦ ψ δ / Real.sqrt δ) (Set.Ioi 0) :=
  Iff.rfl

/-- A sub-root function is nontrivial on `[0, ∞)` if it does not vanish identically on `[0, ∞)`. -/
def IsNontrivialSubRoot (ψ : ℝ → ℝ) : Prop :=
  IsSubRoot ψ ∧ ∃ δ, 0 ≤ δ ∧ ψ δ ≠ 0

theorem isNontrivialSubRoot_def (ψ : ℝ → ℝ) :
    IsNontrivialSubRoot ψ ↔ IsSubRoot ψ ∧ ∃ δ, 0 ≤ δ ∧ ψ δ ≠ 0 := Iff.rfl

theorem IsSubRoot.nonneg {ψ : ℝ → ℝ} (hψ : IsSubRoot ψ) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ ψ δ :=
  hψ.1 δ hδ

theorem IsSubRoot.monotoneOn {ψ : ℝ → ℝ} (hψ : IsSubRoot ψ) : MonotoneOn ψ (Set.Ici 0) :=
  hψ.2.1

theorem IsSubRoot.antitoneOn_div_sqrt {ψ : ℝ → ℝ} (hψ : IsSubRoot ψ) :
    AntitoneOn (fun δ ↦ ψ δ / Real.sqrt δ) (Set.Ioi 0) :=
  hψ.2.2

/-- Every nontrivial sub-root function is strictly positive on `(0, ∞)`. -/
theorem IsNontrivialSubRoot.pos_of_pos {ψ : ℝ → ℝ} (hψ : IsNontrivialSubRoot ψ) {δ : ℝ}
    (hδ : 0 < δ) : 0 < ψ δ := by
  obtain ⟨hsub, δ₀, hδ₀, hne⟩ := hψ
  have hpos₀ : 0 < ψ δ₀ := lt_of_le_of_ne (hsub.nonneg hδ₀) (Ne.symm hne)
  rcases le_or_gt δ₀ δ with hle | hlt
  · exact lt_of_lt_of_le hpos₀ (hsub.monotoneOn hδ₀ hδ.le hle)
  · have hδ₀_pos : 0 < δ₀ := lt_trans hδ hlt
    have hanti := hsub.antitoneOn_div_sqrt hδ hδ₀_pos hlt.le
    have hq : 0 < ψ δ₀ / Real.sqrt δ₀ := div_pos hpos₀ (Real.sqrt_pos.mpr hδ₀_pos)
    have hq' : 0 < ψ δ / Real.sqrt δ := lt_of_lt_of_le hq hanti
    exact (div_pos_iff_of_pos_right (Real.sqrt_pos.mpr hδ)).mp hq'

/-- Quantitative local modulus bound for a sub-root function on `(0, ∞)`. -/
private lemma isSubRoot_sub_le_of_pos_le {ψ : ℝ → ℝ} (hψ : IsSubRoot ψ) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    ψ b - ψ a ≤ (Real.sqrt b - Real.sqrt a) * (ψ a / Real.sqrt a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hanti : ψ b / Real.sqrt b ≤ ψ a / Real.sqrt a := hψ.antitoneOn_div_sqrt ha hb hab
  have hmul : ψ b ≤ Real.sqrt b * (ψ a / Real.sqrt a) := by
    have hsr : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    calc ψ b = (ψ b / Real.sqrt b) * Real.sqrt b := (div_mul_cancel₀ _ hsr.ne').symm
      _ ≤ (ψ a / Real.sqrt a) * Real.sqrt b := mul_le_mul_of_nonneg_right hanti hsr.le
      _ = Real.sqrt b * (ψ a / Real.sqrt a) := mul_comm _ _
  have ha_eq : ψ a = Real.sqrt a * (ψ a / Real.sqrt a) := by
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr ha).ne']
  linarith

/-- Every sub-root function is continuous on `(0, ∞)`. (It need not be continuous at `0`, as shown
by `Set.indicator (Set.Ioi 0) 1`.) -/
theorem IsSubRoot.continuousOn_Ioi {ψ : ℝ → ℝ} (hψ : IsSubRoot ψ) :
    ContinuousOn ψ (Set.Ioi 0) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  change 0 < x at hx
  let L : ℝ := ψ (2 * x) / (2 * (x / 2)) + 1
  have hL : 0 < L := by
    have hnn : 0 ≤ ψ (2 * x) / (2 * (x / 2)) := div_nonneg (hψ.nonneg (by linarith)) (by positivity)
    dsimp only [L]
    linarith
  refine ⟨min (x / 2) (ε / (2 * L)), lt_min (half_pos hx) (by positivity), fun y hy hxy ↦ ?_⟩
  change 0 < y at hy
  rw [Real.dist_eq] at hxy ⊢
  have hlo : x / 2 < min x y := by
    refine lt_min (by linarith) ?_
    have h1 := (abs_lt.mp (lt_of_lt_of_le hxy (min_le_left _ _))).1
    linarith
  have hhi : max x y < 2 * x := by
    refine max_lt (by linarith) ?_
    have h2 := (abs_lt.mp (lt_of_lt_of_le hxy (min_le_left _ _))).2
    linarith
  let a := min x y
  let b := max x y
  have ha : 0 < a := lt_trans (half_pos hx) hlo
  have hab : a ≤ b := min_le_max
  have hdiff_eq : |ψ y - ψ x| = ψ b - ψ a := by
    dsimp only [a, b]
    rcases le_total x y with hxy_le | hyx_le
    · rw [min_eq_left hxy_le, max_eq_right hxy_le, abs_of_nonneg]
      exact sub_nonneg.mpr (hψ.monotoneOn hx.le hy.le hxy_le)
    · rw [min_eq_right hyx_le, max_eq_left hyx_le, abs_sub_comm, abs_of_nonneg]
      exact sub_nonneg.mpr (hψ.monotoneOn hy.le hx.le hyx_le)
  have hsub_sqrt : Real.sqrt b - Real.sqrt a ≤ (b - a) / (2 * Real.sqrt (x / 2)) := by
    have hmul : (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) = b - a := by
      have ha0 : 0 ≤ a := ha.le
      have hb0 : 0 ≤ b := ha.le.trans hab
      nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hb0]
    have hden : 2 * Real.sqrt (x / 2) ≤ Real.sqrt b + Real.sqrt a := by
      have ha_ge : Real.sqrt (x / 2) ≤ Real.sqrt a := Real.sqrt_le_sqrt hlo.le
      have hb_ge : Real.sqrt (x / 2) ≤ Real.sqrt b := Real.sqrt_le_sqrt (hlo.le.trans hab)
      linarith
    have hden_pos : 0 < Real.sqrt b + Real.sqrt a := by
      have := Real.sqrt_pos.mpr ha
      have := Real.sqrt_pos.mpr (lt_of_lt_of_le ha hab)
      linarith
    calc Real.sqrt b - Real.sqrt a
        = (b - a) / (Real.sqrt b + Real.sqrt a) := (eq_div_iff hden_pos.ne').mpr hmul
      _ ≤ (b - a) / (2 * Real.sqrt (x / 2)) :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity) hden
  have hψa_le : ψ a ≤ ψ (2 * x) :=
    hψ.monotoneOn ha.le (Set.mem_Ici.mpr (by linarith)) (hab.trans hhi.le)
  have hsqrt_a : Real.sqrt (x / 2) ≤ Real.sqrt a := Real.sqrt_le_sqrt hlo.le
  have hrate : ψ a / Real.sqrt a ≤ ψ (2 * x) / Real.sqrt (x / 2) :=
    div_le_div₀ (hψ.nonneg (by linarith)) hψa_le (Real.sqrt_pos.mpr (half_pos hx)) hsqrt_a
  have hba_eq : b - a = |y - x| := by
    dsimp only [a, b]
    rcases le_total x y with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    · rw [min_eq_right hle, max_eq_left hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  have h1 : (ψ (2 * x) / Real.sqrt (x / 2)) / (2 * Real.sqrt (x / 2)) ≤ L := by
    have heq : (ψ (2 * x) / Real.sqrt (x / 2)) / (2 * Real.sqrt (x / 2)) =
        ψ (2 * x) / (2 * (Real.sqrt (x / 2) ^ 2)) := by
      rw [div_div]
      congr 1
      ring
    rw [heq, Real.sq_sqrt (half_pos hx).le]
    dsimp only [L]
    linarith
  calc |ψ y - ψ x| = ψ b - ψ a := hdiff_eq
    _ ≤ (Real.sqrt b - Real.sqrt a) * (ψ a / Real.sqrt a) := isSubRoot_sub_le_of_pos_le hψ ha hab
    _ ≤ ((b - a) / (2 * Real.sqrt (x / 2))) * (ψ (2 * x) / Real.sqrt (x / 2)) :=
        mul_le_mul hsub_sqrt hrate (div_nonneg (hψ.nonneg ha.le) (Real.sqrt_nonneg _))
          (by positivity)
    _ = (b - a) * ((ψ (2 * x) / Real.sqrt (x / 2)) / (2 * Real.sqrt (x / 2))) := by ring
    _ ≤ (b - a) * L := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hab)
    _ = |y - x| * L := by rw [hba_eq]
    _ < (ε / (2 * L)) * L :=
        mul_lt_mul_of_pos_right (lt_of_lt_of_le hxy (min_le_right _ _)) hL
    _ = ε / 2 := by field_simp [hL.ne']
    _ < ε := half_lt_self hε

/-- A sub-root function that is right-continuous at `0` is continuous on all of `[0, ∞)`. -/
theorem IsSubRoot.continuousOn_Ici_of_tendsto_zero {ψ : ℝ → ℝ} (hψ : IsSubRoot ψ)
    (h0 : Tendsto ψ (𝓝[>] 0) (𝓝 (ψ 0))) :
    ContinuousOn ψ (Set.Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (hx : 0 ≤ x) with rfl | hx_pos
  · rw [← continuousWithinAt_Ioi_iff_Ici]
    exact h0
  · exact (hψ.continuousOn_Ioi.continuousAt (isOpen_Ioi.mem_nhds hx_pos)).continuousWithinAt

/-- **Repaired Lemma 4 (`lem_subroot_monotone`, Bartlett et al. 2005 Lemma 3.2)**:
Every nontrivial sub-root function `ψ` on `[0, ∞)` has a unique positive fixed point `δ⋆ > 0`,
and for all `δ > 0`, `δ ≥ ψ δ ↔ δ⋆ ≤ δ`. -/
theorem existsUnique_fixedPoint_of_isNontrivialSubRoot {ψ : ℝ → ℝ}
    (hψ : IsNontrivialSubRoot ψ) :
    ∃! δStar : ℝ, 0 < δStar ∧ ψ δStar = δStar := by
  have h1 : 0 < ψ 1 := hψ.pos_of_pos zero_lt_one
  let a : ℝ := min 1 ((ψ 1 / 2) ^ 2)
  let b : ℝ := max 1 ((2 * ψ 1) ^ 2)
  have ha : 0 < a := lt_min zero_lt_one (sq_pos_of_pos (half_pos h1))
  have hb1 : 1 ≤ b := le_max_left _ _
  have hab : a ≤ b := (min_le_left _ _).trans hb1
  have hψa : a ≤ ψ a := by
    have ha1 : a ≤ 1 := min_le_left _ _
    have hanti := hψ.1.antitoneOn_div_sqrt ha zero_lt_one ha1
    dsimp only at hanti
    rw [Real.sqrt_one, div_one] at hanti
    have hsr : Real.sqrt a ≤ ψ 1 / 2 := by
      calc Real.sqrt a ≤ Real.sqrt ((ψ 1 / 2) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = ψ 1 / 2 := Real.sqrt_sq (half_pos h1).le
    have hmul : Real.sqrt a * ψ 1 ≤ ψ a := by
      have hsr_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
      exact (le_div_iff₀' hsr_pos).mp hanti
    nlinarith [Real.sq_sqrt ha.le, Real.sqrt_nonneg a]
  have hψb : ψ b ≤ b := by
    have hanti := hψ.1.antitoneOn_div_sqrt zero_lt_one (lt_of_lt_of_le zero_lt_one hb1) hb1
    dsimp only at hanti
    rw [Real.sqrt_one, div_one] at hanti
    have hsr : 2 * ψ 1 ≤ Real.sqrt b := by
      calc 2 * ψ 1 = Real.sqrt ((2 * ψ 1) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt b := Real.sqrt_le_sqrt (le_max_right _ _)
    have hmul : ψ b ≤ ψ 1 * Real.sqrt b := by
      have hsr_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hb1)
      exact (div_le_iff₀ hsr_pos).mp hanti
    nlinarith [Real.sq_sqrt (lt_of_lt_of_le zero_lt_one hb1).le]
  have hcont : ContinuousOn (fun t ↦ t - ψ t) (Set.Icc a b) :=
    continuousOn_id.sub (hψ.1.continuousOn_Ioi.mono fun t ht ↦ lt_of_lt_of_le ha ht.1)
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (a - ψ a) (b - ψ b) := ⟨by linarith, by linarith⟩
  obtain ⟨δStar, hδ_mem, hδ_eq⟩ := intermediate_value_Icc hab hcont hzero_mem
  have hδ_pos : 0 < δStar := lt_of_lt_of_le ha hδ_mem.1
  have hδ_fix : ψ δStar = δStar := by linarith
  refine ⟨δStar, ⟨hδ_pos, hδ_fix⟩, ?_⟩
  rintro δ' ⟨hδ'_pos, hδ'_fix⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti := hψ.1.antitoneOn_div_sqrt hδ'_pos hδ_pos hlt.le
    dsimp only at hanti
    rw [hδ'_fix, hδ_fix] at hanti
    have hsr_lt : Real.sqrt δ' < Real.sqrt δStar := Real.sqrt_lt_sqrt hδ'_pos.le hlt
    have h1' : δ' / Real.sqrt δ' = Real.sqrt δ' :=
      (div_eq_iff (Real.sqrt_pos.mpr hδ'_pos).ne').mpr (Real.mul_self_sqrt hδ'_pos.le).symm
    have h2' : δStar / Real.sqrt δStar = Real.sqrt δStar :=
      (div_eq_iff (Real.sqrt_pos.mpr hδ_pos).ne').mpr (Real.mul_self_sqrt hδ_pos.le).symm
    linarith
  · have hanti := hψ.1.antitoneOn_div_sqrt hδ_pos hδ'_pos hgt.le
    dsimp only at hanti
    rw [hδ'_fix, hδ_fix] at hanti
    have hsr_lt : Real.sqrt δStar < Real.sqrt δ' := Real.sqrt_lt_sqrt hδ_pos.le hgt
    have h1' : δ' / Real.sqrt δ' = Real.sqrt δ' :=
      (div_eq_iff (Real.sqrt_pos.mpr hδ'_pos).ne').mpr (Real.mul_self_sqrt hδ'_pos.le).symm
    have h2' : δStar / Real.sqrt δStar = Real.sqrt δStar :=
      (div_eq_iff (Real.sqrt_pos.mpr hδ_pos).ne').mpr (Real.mul_self_sqrt hδ_pos.le).symm
    linarith

/-- The unique positive fixed point `δ⋆ > 0` of a nontrivial sub-root function `ψ`. -/
noncomputable def subRootFixedPoint {ψ : ℝ → ℝ} (hψ : IsNontrivialSubRoot ψ) : ℝ :=
  Classical.choose (existsUnique_fixedPoint_of_isNontrivialSubRoot hψ).exists

theorem subRootFixedPoint_pos {ψ : ℝ → ℝ} (hψ : IsNontrivialSubRoot ψ) :
    0 < subRootFixedPoint hψ :=
  (Classical.choose_spec (existsUnique_fixedPoint_of_isNontrivialSubRoot hψ).exists).1

theorem apply_subRootFixedPoint {ψ : ℝ → ℝ} (hψ : IsNontrivialSubRoot ψ) :
    ψ (subRootFixedPoint hψ) = subRootFixedPoint hψ :=
  (Classical.choose_spec (existsUnique_fixedPoint_of_isNontrivialSubRoot hψ).exists).2

/-- For all `δ > 0`, `ψ δ ≤ δ ↔ subRootFixedPoint hψ ≤ δ`. -/
theorem subRootFixedPoint_le_iff {ψ : ℝ → ℝ} (hψ : IsNontrivialSubRoot ψ) {δ : ℝ}
    (hδ : 0 < δ) :
    subRootFixedPoint hψ ≤ δ ↔ ψ δ ≤ δ := by
  set δStar := subRootFixedPoint hψ
  have hStar_pos : 0 < δStar := subRootFixedPoint_pos hψ
  have hStar_fix : ψ δStar = δStar := apply_subRootFixedPoint hψ
  have hsq_div : ∀ t > 0, t / Real.sqrt t = Real.sqrt t := fun t ht ↦
    (div_eq_iff (Real.sqrt_pos.mpr ht).ne').mpr (Real.mul_self_sqrt ht.le).symm
  constructor
  · intro hle
    have hanti := hψ.1.antitoneOn_div_sqrt hStar_pos hδ hle
    dsimp only at hanti
    rw [hStar_fix, hsq_div δStar hStar_pos] at hanti
    have h1 : ψ δ ≤ Real.sqrt δStar * Real.sqrt δ :=
      (div_le_iff₀ (Real.sqrt_pos.mpr hδ)).mp hanti
    have h2 : Real.sqrt δStar ≤ Real.sqrt δ := Real.sqrt_le_sqrt hle
    calc ψ δ ≤ Real.sqrt δStar * Real.sqrt δ := h1
      _ ≤ Real.sqrt δ * Real.sqrt δ := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      _ = δ := Real.mul_self_sqrt hδ.le
  · intro hle
    by_contra hlt
    rw [not_le] at hlt
    have hanti := hψ.1.antitoneOn_div_sqrt hδ hStar_pos hlt.le
    dsimp only at hanti
    rw [hStar_fix, hsq_div δStar hStar_pos] at hanti
    have hq : ψ δ / Real.sqrt δ ≤ Real.sqrt δ :=
      (div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)).trans_eq (hsq_div δ hδ)
    have hsr : Real.sqrt δ < Real.sqrt δStar := Real.sqrt_lt_sqrt hδ.le hlt
    linarith

/-- For all `δ > 0`, `δ ≤ ψ δ ↔ δ ≤ subRootFixedPoint hψ`. -/
theorem le_subRootFixedPoint_iff {ψ : ℝ → ℝ} (hψ : IsNontrivialSubRoot ψ) {δ : ℝ}
    (hδ : 0 < δ) :
    δ ≤ subRootFixedPoint hψ ↔ δ ≤ ψ δ := by
  set δStar := subRootFixedPoint hψ
  have hStar_pos : 0 < δStar := subRootFixedPoint_pos hψ
  have hStar_fix : ψ δStar = δStar := apply_subRootFixedPoint hψ
  have hsq_div : ∀ t > 0, t / Real.sqrt t = Real.sqrt t := fun t ht ↦
    (div_eq_iff (Real.sqrt_pos.mpr ht).ne').mpr (Real.mul_self_sqrt ht.le).symm
  constructor
  · intro hle
    have hanti := hψ.1.antitoneOn_div_sqrt hδ hStar_pos hle
    dsimp only at hanti
    rw [hStar_fix, hsq_div δStar hStar_pos] at hanti
    have hmul : Real.sqrt δStar * Real.sqrt δ ≤ ψ δ :=
      (le_div_iff₀ (Real.sqrt_pos.mpr hδ)).mp hanti
    have hsr : Real.sqrt δ ≤ Real.sqrt δStar := Real.sqrt_le_sqrt hle
    calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ.le).symm
      _ ≤ Real.sqrt δStar * Real.sqrt δ := mul_le_mul_of_nonneg_right hsr (Real.sqrt_nonneg _)
      _ ≤ ψ δ := hmul
  · intro hle
    by_contra hlt
    rw [not_le] at hlt
    have hanti := hψ.1.antitoneOn_div_sqrt hStar_pos hδ hlt.le
    dsimp only at hanti
    rw [hStar_fix, hsq_div δStar hStar_pos] at hanti
    have hq : Real.sqrt δ ≤ ψ δ / Real.sqrt δ :=
      (hsq_div δ hδ).symm.trans_le (div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _))
    have hsr : Real.sqrt δStar < Real.sqrt δ := Real.sqrt_lt_sqrt hStar_pos.le hlt
    linarith

/-- Discontinuity-at-`0` witness refuting the `[0, ∞)` continuity claim in Lemma 4
(`lem_subroot_monotone`, line 1296): `1_{(0, ∞)}` is a nontrivial sub-root function that is
discontinuous at `0`. -/
theorem indicator_Ioi_isNontrivialSubRoot_not_continuousAt_zero :
    let ψ : ℝ → ℝ := Set.indicator (Set.Ioi 0) 1
    IsNontrivialSubRoot ψ ∧ ¬ ContinuousWithinAt ψ (Set.Ici 0) 0 := by
  intro ψ
  refine ⟨⟨⟨fun δ _ ↦ ?_, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩,
      ⟨1, zero_le_one, by simp [ψ]⟩⟩, ?_⟩
  · simp only [ψ, Set.indicator_apply]; split_ifs <;> norm_num
  · dsimp [ψ]
    by_cases hx0 : (0 : ℝ) < x
    · have hy0 : (0 : ℝ) < y := lt_of_lt_of_le hx0 hxy
      simp [hx0, hy0]
    · simp only [Set.indicator_apply, Set.mem_Ioi, hx0, ↓reduceIte, Pi.one_apply]
      split_ifs <;> norm_num
  · change 0 < x at hx; change 0 < y at hy
    simp only [ψ, Set.indicator_of_mem (Set.mem_Ioi.mpr hx),
      Set.indicator_of_mem (Set.mem_Ioi.mpr hy), Pi.one_apply]
    exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hx) (Real.sqrt_le_sqrt hxy)
  · intro hcont
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    rw [ContinuousWithinAt, hψ0] at hcont
    have h1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      (hcont.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)).congr'
        (eventually_nhdsWithin_of_forall fun t ht ↦ by simp [ψ, ht])
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h1)

end SubRoot

/-! ### Kernel complexity `R(λ)` and critical radius `δ_n` -/

section KernelComplexity

/-- Kernel complexity function
$R(\lambda) = (n^{-1} \sum_{j=1}^\infty \min\{\lambda, \mu_j\})^{1/2}$
(`\eqref{kernel_complexity}`). -/
noncomputable def kernelComplexity (n : ℕ) (μ : ℕ → ℝ) (lam : ℝ) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * ∑' j : ℕ, min lam (μ j))

theorem kernelComplexity_def (n : ℕ) (μ : ℕ → ℝ) (lam : ℝ) :
    kernelComplexity n μ lam = Real.sqrt ((n : ℝ)⁻¹ * ∑' j : ℕ, min lam (μ j)) := rfl

theorem kernelComplexity_nonneg (n : ℕ) (μ : ℕ → ℝ) (lam : ℝ) :
    0 ≤ kernelComplexity n μ lam := Real.sqrt_nonneg _

theorem summable_min_eigenvalue {μ : ℕ → ℝ} (hμ_nn : ∀ j, 0 ≤ μ j) (hμ_sum : Summable μ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Summable (fun j : ℕ ↦ min lam (μ j)) :=
  Summable.of_nonneg_of_le (fun j ↦ le_min hlam (hμ_nn j)) (fun _ ↦ min_le_right _ _) hμ_sum

theorem kernelComplexity_sq {n : ℕ} {μ : ℕ → ℝ} (hμ_nn : ∀ j, 0 ≤ μ j)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    kernelComplexity n μ lam ^ 2 = (n : ℝ)⁻¹ * ∑' j : ℕ, min lam (μ j) := by
  rw [kernelComplexity_def, Real.sq_sqrt]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (tsum_nonneg fun j ↦ le_min hlam (hμ_nn j))

theorem isSubRoot_kernelComplexity {n : ℕ} {μ : ℕ → ℝ} (hμ_nn : ∀ j, 0 ≤ μ j)
    (hμ_sum : Summable μ) :
    IsSubRoot (kernelComplexity n μ) := by
  refine ⟨fun δ _ ↦ kernelComplexity_nonneg n μ δ, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [kernelComplexity_def, kernelComplexity_def]
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n)))
    exact (summable_min_eigenvalue hμ_nn hμ_sum hx).tsum_le_tsum
      (fun j ↦ min_le_min hxy le_rfl) (summable_min_eigenvalue hμ_nn hμ_sum hy)
  · intro x hx y hy hxy
    change 0 < x at hx; change 0 < y at hy
    have hsq_le : (kernelComplexity n μ y / Real.sqrt y) ^ 2 ≤
        (kernelComplexity n μ x / Real.sqrt x) ^ 2 := by
      rw [div_pow, div_pow, kernelComplexity_sq hμ_nn hy.le, kernelComplexity_sq hμ_nn hx.le,
        Real.sq_sqrt hx.le, Real.sq_sqrt hy.le, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
        mul_assoc, ← tsum_mul_right, ← tsum_mul_right]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
      have hsum_y : Summable (fun j ↦ min y (μ j) * y⁻¹) :=
        (summable_min_eigenvalue hμ_nn hμ_sum hy.le).mul_right _
      have hsum_x : Summable (fun j ↦ min x (μ j) * x⁻¹) :=
        (summable_min_eigenvalue hμ_nn hμ_sum hx.le).mul_right _
      refine hsum_y.tsum_le_tsum (fun j ↦ ?_) hsum_x
      rw [min_mul_of_nonneg _ _ (inv_nonneg.mpr hy.le), mul_inv_cancel₀ hy.ne',
        min_mul_of_nonneg _ _ (inv_nonneg.mpr hx.le), mul_inv_cancel₀ hx.ne']
      exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (inv_anti₀ hx hxy) (hμ_nn j))
    exact nonneg_le_nonneg_of_sq_le_sq
      (div_nonneg (kernelComplexity_nonneg _ _ _) (Real.sqrt_nonneg _))
      (by simpa only [sq] using hsq_le)

theorem isNontrivialSubRoot_kernelComplexity {n : ℕ} (hn : 0 < n) {μ : ℕ → ℝ}
    (hμ_nn : ∀ j, 0 ≤ μ j) (hμ_sum : Summable μ) (hμ_pos : 0 < μ 0) :
    IsNontrivialSubRoot (kernelComplexity n μ) := by
  refine ⟨isSubRoot_kernelComplexity hμ_nn hμ_sum, μ 0, (hμ_nn 0), ?_⟩
  have hpos : 0 < (n : ℝ)⁻¹ * ∑' j : ℕ, min (μ 0) (μ j) := by
    refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) ?_
    have hle : min (μ 0) (μ 0) ≤ ∑' j : ℕ, min (μ 0) (μ j) :=
      (summable_min_eigenvalue hμ_nn hμ_sum (hμ_nn 0)).le_tsum 0
        fun j _ ↦ le_min (hμ_nn 0) (hμ_nn j)
    rw [min_self] at hle
    exact lt_of_lt_of_le hμ_pos hle
  rw [kernelComplexity_def]
  exact (Real.sqrt_pos.mpr hpos).ne'

/-- `kernelComplexity n μ` is right-continuous at `0` (hence continuous on `[0, ∞)`). -/
theorem tendsto_kernelComplexity_zero {n : ℕ} {μ : ℕ → ℝ} (hμ_nn : ∀ j, 0 ≤ μ j)
    (hμ_sum : Summable μ) :
    Tendsto (kernelComplexity n μ) (𝓝[>] 0) (𝓝 0) := by
  have hsum_tend : Tendsto (fun lam : ℝ ↦ ∑' j : ℕ, min lam (μ j)) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hμ_sum.hasSum.tendsto_sum_nat) (ε / 2)
      (half_pos hε)
    have hN' := hN N le_rfl
    have hsplit_μ := hμ_sum.sum_add_tsum_nat_add N
    have htail_lt : ∑' k : ℕ, μ (k + N) < ε / 2 := by
      have hnn : 0 ≤ ∑' k : ℕ, μ (k + N) := tsum_nonneg fun k ↦ hμ_nn (k + N)
      have heq : ∑' k : ℕ, μ (k + N) = dist (∑ j ∈ Finset.range N, μ j) (∑' j : ℕ, μ j) := by
        rw [Real.dist_eq, ← hsplit_μ, abs_of_nonpos (by linarith)]
        ring
      linarith
    refine ⟨ε / (2 * ((N : ℝ) + 1)), by positivity, fun lam hlam_mem hlam_dist ↦ ?_⟩
    have hlam_pos : 0 < lam := hlam_mem
    have hlam_lt : lam < ε / (2 * ((N : ℝ) + 1)) := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hlam_pos] using hlam_dist
    have hs_min := summable_min_eigenvalue hμ_nn hμ_sum hlam_pos.le
    have hsplit_min := hs_min.sum_add_tsum_nat_add N
    have hhead_le : ∑ j ∈ Finset.range N, min lam (μ j) ≤ (N : ℝ) * lam := by
      calc ∑ j ∈ Finset.range N, min lam (μ j)
          ≤ ∑ _j ∈ Finset.range N, lam := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
        _ = (N : ℝ) * lam := by simp [nsmul_eq_mul]
    have htail_le : ∑' k : ℕ, min lam (μ (k + N)) ≤ ∑' k : ℕ, μ (k + N) :=
      ((summable_nat_add_iff N).mpr hs_min).tsum_le_tsum (fun k ↦ min_le_right _ _)
        ((summable_nat_add_iff N).mpr hμ_sum)
    have hN_lt : (N : ℝ) * lam < ε / 2 := by
      have h1 : (N : ℝ) * lam ≤ (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hlam_lt.le (Nat.cast_nonneg N)
      have h2 : (N : ℝ) / ((N : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      calc (N : ℝ) * lam ≤ ((N : ℝ) / ((N : ℝ) + 1)) * (ε / 2) := by
            refine h1.trans_eq ?_
            have : (N : ℝ) + 1 ≠ 0 := by positivity
            field_simp
        _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right h2 (half_pos hε)
        _ = ε / 2 := one_mul _
    have hsum_nn : 0 ≤ ∑' j : ℕ, min lam (μ j) :=
      tsum_nonneg fun j ↦ le_min hlam_pos.le (hμ_nn j)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn, ← hsplit_min]
    linarith
  have hmul : Tendsto (fun lam : ℝ ↦ (n : ℝ)⁻¹ * ∑' j : ℕ, min lam (μ j)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hsum_tend
  change Tendsto (fun lam : ℝ ↦ Real.sqrt ((n : ℝ)⁻¹ * ∑' j : ℕ, min lam (μ j))) (𝓝[>] 0) (𝓝 0)
  simpa only [Real.sqrt_zero] using hmul.sqrt

theorem continuousOn_kernelComplexity_Ici {n : ℕ} {μ : ℕ → ℝ}
    (hμ_nn : ∀ j, 0 ≤ μ j) (hμ_sum : Summable μ) :
    ContinuousOn (kernelComplexity n μ) (Set.Ici 0) := by
  refine (isSubRoot_kernelComplexity hμ_nn hμ_sum).continuousOn_Ici_of_tendsto_zero ?_
  have h0 : kernelComplexity n μ 0 = 0 := by
    simp [kernelComplexity_def, min_eq_left (hμ_nn _)]
  rw [h0]
  exact tendsto_kernelComplexity_zero hμ_nn hμ_sum

/-- The critical radius $\delta_n > 0$ satisfying $R(\delta_n) = \delta_n$. -/
noncomputable def criticalRadius {n : ℕ} (hn : 0 < n) {μ : ℕ → ℝ} (hμ_nn : ∀ j, 0 ≤ μ j)
    (hμ_sum : Summable μ) (hμ_pos : 0 < μ 0) : ℝ :=
  subRootFixedPoint (isNontrivialSubRoot_kernelComplexity hn hμ_nn hμ_sum hμ_pos)

theorem criticalRadius_pos {n : ℕ} (hn : 0 < n) {μ : ℕ → ℝ} (hμ_nn : ∀ j, 0 ≤ μ j)
    (hμ_sum : Summable μ) (hμ_pos : 0 < μ 0) :
    0 < criticalRadius hn hμ_nn hμ_sum hμ_pos :=
  subRootFixedPoint_pos _

theorem kernelComplexity_criticalRadius {n : ℕ} (hn : 0 < n) {μ : ℕ → ℝ} (hμ_nn : ∀ j, 0 ≤ μ j)
    (hμ_sum : Summable μ) (hμ_pos : 0 < μ 0) :
    kernelComplexity n μ (criticalRadius hn hμ_nn hμ_sum hμ_pos) =
      criticalRadius hn hμ_nn hμ_sum hμ_pos :=
  apply_subRootFixedPoint _

theorem criticalRadius_le_iff {n : ℕ} (hn : 0 < n) {μ : ℕ → ℝ} (hμ_nn : ∀ j, 0 ≤ μ j)
    (hμ_sum : Summable μ) (hμ_pos : 0 < μ 0) {δ : ℝ} (hδ : 0 < δ) :
    criticalRadius hn hμ_nn hμ_sum hμ_pos ≤ δ ↔ kernelComplexity n μ δ ≤ δ :=
  subRootFixedPoint_le_iff _ hδ

theorem le_criticalRadius_iff {n : ℕ} (hn : 0 < n) {μ : ℕ → ℝ} (hμ_nn : ∀ j, 0 ≤ μ j)
    (hμ_sum : Summable μ) (hμ_pos : 0 < μ 0) {δ : ℝ} (hδ : 0 < δ) :
    δ ≤ criticalRadius hn hμ_nn hμ_sum hμ_pos ↔ δ ≤ kernelComplexity n μ δ :=
  le_subRootFixedPoint_iff _ hδ

/-- **Lemma 3 (`lem_lb_delta_n`)**: If `μ 0 ≥ c / n` with `0 < c`, then
`min c 1 / n ≤ δ_n`. -/
theorem criticalRadius_ge_min_div {n : ℕ} (hn : 0 < n) {μ : ℕ → ℝ} (hμ_nn : ∀ j, 0 ≤ μ j)
    (hμ_sum : Summable μ) (hμ_pos : 0 < μ 0) {c : ℝ} (hc : 0 < c)
    (hμ₀ : c / (n : ℝ) ≤ μ 0) :
    min c 1 / (n : ℝ) ≤ criticalRadius hn hμ_nn hμ_sum hμ_pos := by
  let δn := criticalRadius hn hμ_nn hμ_sum hμ_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases lt_or_ge (c / (n : ℝ)) δn with hgt | hle
  · calc min c 1 / (n : ℝ) ≤ c / (n : ℝ) := div_le_div_of_nonneg_right (min_le_left _ _) hn_pos.le
      _ ≤ δn := hgt.le
  · have hcn_pos : 0 < c / (n : ℝ) := div_pos hc hn_pos
    have hR_sq : c / (n : ℝ) ^ 2 ≤ kernelComplexity n μ (c / (n : ℝ)) ^ 2 := by
      rw [kernelComplexity_sq hμ_nn hcn_pos.le]
      have hterm : min (c / (n : ℝ)) (μ 0) ≤ ∑' j : ℕ, min (c / (n : ℝ)) (μ j) :=
        (summable_min_eigenvalue hμ_nn hμ_sum hcn_pos.le).le_tsum 0
          fun j _ ↦ le_min hcn_pos.le (hμ_nn j)
      rw [min_eq_left hμ₀] at hterm
      calc c / (n : ℝ) ^ 2 = (n : ℝ)⁻¹ * (c / (n : ℝ)) := by ring
        _ ≤ (n : ℝ)⁻¹ * ∑' j : ℕ, min (c / (n : ℝ)) (μ j) :=
            mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hn_pos.le)
    have hanti := (isSubRoot_kernelComplexity (n := n) hμ_nn hμ_sum).antitoneOn_div_sqrt
      (criticalRadius_pos hn hμ_nn hμ_sum hμ_pos) hcn_pos hle
    dsimp only at hanti
    rw [kernelComplexity_criticalRadius] at hanti
    have hdn_pos : 0 < δn := criticalRadius_pos hn hμ_nn hμ_sum hμ_pos
    have hsq_dn : δn / Real.sqrt δn = Real.sqrt δn :=
      (div_eq_iff (Real.sqrt_pos.mpr hdn_pos).ne').mpr (Real.mul_self_sqrt hdn_pos.le).symm
    rw [hsq_dn] at hanti
    have hR_ge : Real.sqrt (c / (n : ℝ) ^ 2) ≤ kernelComplexity n μ (c / (n : ℝ)) :=
      (Real.sqrt_le_sqrt hR_sq).trans_eq (Real.sqrt_sq (kernelComplexity_nonneg _ _ _))
    have hquot : 1 / Real.sqrt (n : ℝ) ≤
        kernelComplexity n μ (c / (n : ℝ)) / Real.sqrt (c / (n : ℝ)) := by
      calc 1 / Real.sqrt (n : ℝ)
          = Real.sqrt (c / (n : ℝ) ^ 2) / Real.sqrt (c / (n : ℝ)) := by
              rw [Real.sqrt_div hc.le, Real.sqrt_sq hn_pos.le, Real.sqrt_div hc.le]
              field_simp [(Real.sqrt_pos.mpr hc).ne', (Real.sqrt_pos.mpr hn_pos).ne', hn_pos.ne']
              rw [Real.sq_sqrt hn_pos.le]
        _ ≤ kernelComplexity n μ (c / (n : ℝ)) / Real.sqrt (c / (n : ℝ)) :=
            div_le_div_of_nonneg_right hR_ge (Real.sqrt_nonneg _)
    have hsr_dn : 1 / Real.sqrt (n : ℝ) ≤ Real.sqrt δn := hquot.trans hanti
    have hinv_n : (1 : ℝ) / (n : ℝ) ≤ δn := by
      calc (1 : ℝ) / (n : ℝ) = (1 / Real.sqrt (n : ℝ)) ^ 2 := by
            rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]
        _ ≤ (Real.sqrt δn) ^ 2 := pow_le_pow_left₀ (by positivity) hsr_dn 2
        _ = δn := Real.sq_sqrt hdn_pos.le
    exact (div_le_div_of_nonneg_right (min_le_right c 1) hn_pos.le).trans hinv_n

end KernelComplexity

end Papers.arxiv_2605_11806
