module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raúl Fierro, Gastón Vergara-Hermosilla,
   "Remarks on a Liouville-type theorem by Chae and Wolf for stationary Navier-Stokes
   equations", arXiv:2609.06013v1, https://arxiv.org/abs/2609.06013. Original paper copyright
   (c) 2026 Raúl Fierro, Gaston Vergara-Hermosilla, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06013.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Analytic Properties and Integrability Criteria for Admissible Weights

This module develops the analytic properties of admissible weight functions
$\omega : (0, +\infty) \to (0, +\infty)$ satisfying `IsAdmissibleWeight`:
strong measurability of $x \mapsto \|v(x)\|^p \omega(\|v(x)\|)$, the small-argument power-gain
decay $t^\alpha \omega(t)^{-1} \to 0$ as $t \to 0^+$ and uniform bound on $(0, 1]$, the
positive-right-limit sufficient condition for the inverse-logarithmic hypothesis, admissibility of
constant-tail truncated extensions `truncatedWeight`, general bounded-weight $L^p$ domination, and
the two-sided $L^{9/2}$ comparison and equivalence when $\lim_{t \to 0^+} \omega(t) > 0$.

All declarations in this module rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_06013.IsAdmissibleWeight.aestronglyMeasurable_rpow_mul`: strong
  measurability of $x \mapsto \|v(x)\|^p \omega(\|v(x)\|)$ for $p > 0$.
* `Papers.arxiv_2609_06013.IsAdmissibleWeight.tendsto_rpow_inv_zero`,
  `Papers.arxiv_2609_06013.IsAdmissibleWeight.exists_rpow_inv_le_on_Ioo`,
  `Papers.arxiv_2609_06013.IsAdmissibleWeight.exists_rpow_inv_le_on_Ioc`: power-gain decay at
  $0^+$ and uniform bounds $t^\alpha \omega(t)^{-1} \le C_\alpha$ on $(0, 1)$ and $(0, 1]$.
* `Papers.arxiv_2609_06013.h3_of_tendsto_nhdsGT_pos`: inverse-logarithmic control near $0^+$
  from a finite positive right limit $\lim_{t \to 0^+} \omega(t) = L > 0$.
* `Papers.arxiv_2609_06013.isAdmissibleWeight_truncatedWeight`: admissibility of
  `truncatedWeight η δ` when $\eta$ has a positive right limit at $0^+$ and is continuous and
  nondecreasing on $(0, \delta]$.
* `Papers.arxiv_2609_06013.IsAdmissibleWeight.integrable_weighted_of_integrable_rpow`: bounded
  admissible weights preserve integrability of $\|v\|^p$ with linear integral bound.
* `Papers.arxiv_2609_06013.IsAdmissibleWeight.lower_bound_of_tendsto_pos`,
  `Papers.arxiv_2609_06013.setIntegral_weighted_l92_bounds_of_tendsto_pos`,
  `Papers.arxiv_2609_06013.weighted_l92_integrable_iff_of_tendsto_pos`: equivalence between
  weighted and unweighted $L^{9/2}$ integrability when $\lim_{t \to 0^+} \omega(t) > 0$.
* `Papers.arxiv_2609_06013.isAdmissibleWeight_const_one`,
  `Papers.arxiv_2609_06013.isBoundedMonotoneWeight_inv_log_sq`,
  `Papers.arxiv_2609_06013.not_isAdmissibleWeight_inv_log_sq`: positive and negative
  admissibility witnesses.

## Source correspondence

* `v1.tex` (`arXiv:2609.06013v1`):
  * Section 1, bounded-weight domination of unweighted $L^p$ (lines 263–270):
    `IsAdmissibleWeight.integrable_weighted_of_integrable_rpow`.
  * Section 1, `Remark \ref{rmk33}` (lines 385–432):
    `IsAdmissibleWeight.lower_bound_of_tendsto_pos`,
    `setIntegral_weighted_l92_bounds_of_tendsto_pos`,
    `weighted_l92_integrable_iff_of_tendsto_pos`.
  * Section 2, `Remark \ref{rkm17}` (lines 471–500):
    `IsAdmissibleWeight.tendsto_rpow_inv_zero`,
    `IsAdmissibleWeight.exists_rpow_inv_le_on_Ioo`,
    `IsAdmissibleWeight.exists_rpow_inv_le_on_Ioc`.
  * Section 4.3 (`\ref{subsec.4.3}`), `Lemma \ref{forexamples}` (lines 970–992):
    `h3_of_tendsto_nhdsGT_pos`.
  * Section 4.4 (`\ref{subsec.4new}`), `Lemma \ref{forexamples}` (lines 1034–1058):
    `isAdmissibleWeight_truncatedWeight`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06013

open Filter MeasureTheory Set Topology

namespace IsAdmissibleWeight

/-! ### Strong Measurability and Small-Argument Power Gain -/

/-- Almost-everywhere strong measurability of $x \mapsto \|v(x)\|^p \omega(\|v(x)\|)$ for any
$p > 0$ and a.e.-strongly-measurable vector field $v$. -/
theorem aestronglyMeasurable_rpow_mul {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    {μ : Measure E} {ω : ℝ → ℝ} (hω : IsAdmissibleWeight ω) {p : ℝ} (hp : 0 < p)
    {v : E → F} (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun x ↦ ‖v x‖ ^ p * ω ‖v x‖) μ := by
  let g : ℝ → ℝ := fun t ↦ if 0 < t then t ^ p * ω t else 0
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : g =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds (show t < 0 from ht)] with s (hs : s < 0)
        simp [g, not_lt.mpr hs.le]
      exact continuousAt_const.congr hev.symm
    · rw [ContinuousAt, show g 0 = 0 by simp [g]]
      obtain ⟨Cω, hCω, hbdd⟩ := hω.bddAbove
      have h0 : Tendsto (fun s : ℝ ↦ Cω * max s 0 ^ p) (𝓝 0) (𝓝 0) := by
        have hmax : Tendsto (fun s : ℝ ↦ max s (0 : ℝ)) (𝓝 0) (𝓝 0) := by
          have h := (continuous_id.max (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))).tendsto
            (0 : ℝ)
          simpa using h
        have hrp : Tendsto (fun s : ℝ ↦ max s (0 : ℝ) ^ p) (𝓝 0) (𝓝 0) := by
          have h := (Real.continuousAt_rpow_const (0 : ℝ) p (Or.inr hp.le)).tendsto.comp hmax
          rw [Real.zero_rpow hp.ne'] at h
          exact h
        simpa using hrp.const_mul Cω
      refine squeeze_zero_norm' (Filter.Eventually.of_forall fun s ↦ ?_) h0
      by_cases hs : 0 < s
      · have hw0 : 0 ≤ ω s := hω.nonneg hs
        have hsp : 0 ≤ s ^ p := Real.rpow_nonneg hs.le p
        have hwC : ω s ≤ Cω := hbdd hs
        simp only [g, hs, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hsp hw0),
          max_eq_left hs.le]
        rw [mul_comm Cω]
        exact mul_le_mul_of_nonneg_left hwC hsp
      · simp only [g, hs, ↓reduceIte, norm_zero]
        positivity
    · have hcont_rpow : ContinuousAt (fun s : ℝ ↦ s ^ p * ω s) t :=
        (Real.continuousAt_rpow_const t p (Or.inl ht.ne')).mul (hω.continuousAt ht)
      have hev : (fun s ↦ s ^ p * ω s) =ᶠ[𝓝 t] g := by
        filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
        simp [g, hs]
      exact hcont_rpow.congr hev
  have heq : (fun x ↦ ‖v x‖ ^ p * ω ‖v x‖) = fun x ↦ g ‖v x‖ := by
    ext x
    by_cases hx : 0 < ‖v x‖
    · simp [g, hx]
    · have h0 : ‖v x‖ = 0 := le_antisymm (not_lt.mp hx) (norm_nonneg _)
      simp [g, h0, Real.zero_rpow hp.ne']
  rw [heq]
  exact hg_cont.comp_aestronglyMeasurable hv.norm

/-- For every admissible weight $\omega$ and exponent $\alpha > 0$, the product
$t^\alpha \omega(t)^{-1}$ converges to $0$ as $t \to 0^+$. -/
theorem tendsto_rpow_inv_zero {ω : ℝ → ℝ} (hω : IsAdmissibleWeight ω) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t ↦ t ^ α * (ω t)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, t₀, hC, ht₀, hg⟩ := hω.growthNearOrigin
  have hlog : Tendsto (fun t : ℝ ↦ C * (Real.log t⁻¹ * t ^ α)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_log_mul_rpow_nhdsGT_zero hα
    have h2 : Tendsto (fun t : ℝ ↦ Real.log t⁻¹ * t ^ α) (𝓝[>] 0) (𝓝 0) := by
      have heq : (fun t : ℝ ↦ Real.log t⁻¹ * t ^ α) =
          fun t ↦ -(Real.log t * t ^ α) := by
        ext t
        rw [Real.log_inv]
        ring
      rw [heq]
      simpa using h1.neg
    simpa using h2.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog ?_ ?_
  · refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_
    exact mul_nonneg (Real.rpow_nonneg ht.le α) (inv_nonneg.mpr (hω.nonneg ht))
  · refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [Iio_mem_nhds ht₀.1] with t htt₀ (ht : 0 < t)
    have hle : (ω t)⁻¹ ≤ C * Real.log (1 / t) := hg ht htt₀
    have hrp : 0 ≤ t ^ α := Real.rpow_nonneg ht.le α
    calc t ^ α * (ω t)⁻¹
        ≤ t ^ α * (C * Real.log (1 / t)) := mul_le_mul_of_nonneg_left hle hrp
      _ = C * (Real.log t⁻¹ * t ^ α) := by rw [one_div]; ring

/-- For every admissible weight $\omega$ and $\alpha > 0$, there exists $C_\alpha > 0$ such that
$t^\alpha \omega(t)^{-1} \le C_\alpha$ for all $t \in (0, 1)$. -/
theorem exists_rpow_inv_le_on_Ioo {ω : ℝ → ℝ} (hω : IsAdmissibleWeight ω) {α : ℝ} (hα : 0 < α) :
    ∃ Cα : ℝ, 0 < Cα ∧ ∀ ⦃t : ℝ⦄, 0 < t → t < 1 → t ^ α * (ω t)⁻¹ ≤ Cα := by
  have htend := (hω.tendsto_rpow_inv_zero hα).eventually (Iio_mem_nhds one_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at htend
  obtain ⟨δ, hδ_pos, hδ⟩ := htend
  let t₁ : ℝ := min (δ / 2) (1 / 2)
  have ht₁_pos : 0 < t₁ := lt_min (half_pos hδ_pos) (by norm_num)
  have ht₁_lt_δ : t₁ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  refine ⟨max 1 (ω t₁)⁻¹, lt_of_lt_of_le one_pos (le_max_left _ _), fun t ht0 ht1 ↦ ?_⟩
  by_cases htt₁ : t < t₁
  · have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact htt₁.trans ht₁_lt_δ
    exact (hδ hdist ht0).le.trans (le_max_left _ _)
  · have ht₁t : t₁ ≤ t := not_lt.mp htt₁
    have hω_le : ω t₁ ≤ ω t := hω.monotoneOn ht₁_pos ht0 ht₁t
    have hinv_le : (ω t)⁻¹ ≤ (ω t₁)⁻¹ := inv_anti₀ (hω.pos ht₁_pos) hω_le
    have hrp_le : t ^ α ≤ 1 := Real.rpow_le_one ht0.le ht1.le hα.le
    calc t ^ α * (ω t)⁻¹
        ≤ 1 * (ω t)⁻¹ := mul_le_mul_of_nonneg_right hrp_le (inv_nonneg.mpr (hω.nonneg ht0))
      _ = (ω t)⁻¹ := one_mul _
      _ ≤ (ω t₁)⁻¹ := hinv_le
      _ ≤ max 1 (ω t₁)⁻¹ := le_max_right _ _

/-- Uniform power-gain bound on $(0, 1]$: for every admissible weight $\omega$ and $\alpha > 0$,
there exists $C_\alpha > 0$ such that $t^\alpha \omega(t)^{-1} \le C_\alpha$ for all
$t \in (0, 1]$. -/
theorem exists_rpow_inv_le_on_Ioc {ω : ℝ → ℝ} (hω : IsAdmissibleWeight ω) {α : ℝ} (hα : 0 < α) :
    ∃ Cα : ℝ, 0 < Cα ∧ ∀ ⦃t : ℝ⦄, 0 < t → t ≤ 1 → t ^ α * (ω t)⁻¹ ≤ Cα := by
  obtain ⟨Cα, hCα, hbd⟩ := hω.exists_rpow_inv_le_on_Ioo hα
  refine ⟨max Cα (ω 1)⁻¹, lt_of_lt_of_le hCα (le_max_left _ _), fun t ht0 ht1 ↦ ?_⟩
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · simp [Real.one_rpow]
  · exact (hbd ht0 hlt).trans (le_max_left _ _)

end IsAdmissibleWeight

/-! ### Positive-Limit Inverse-Logarithmic Criterion and Truncated Extensions -/

/-- Any function $\omega : \mathbb{R} \to \mathbb{R}$ admitting a finite positive right limit
$\lim_{t \to 0^+} \omega(t) = L > 0$ satisfies the inverse-logarithmic growth bound
$\omega(t)^{-1} \le C \log(1 / t)$ on $(0, t_0)$ for some $C > 0$ and $t_0 \in (0, 1)$. -/
theorem h3_of_tendsto_nhdsGT_pos {ω : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (htend : Tendsto ω (𝓝[>] 0) (𝓝 L)) :
    ∃ C t₀ : ℝ, 0 < C ∧ t₀ ∈ Set.Ioo 0 1 ∧
      ∀ ⦃t : ℝ⦄, 0 < t → t < t₀ → (ω t)⁻¹ ≤ C * Real.log (1 / t) := by
  have hinv : Tendsto (fun t ↦ (ω t)⁻¹) (𝓝[>] 0) (𝓝 L⁻¹) := htend.inv₀ hL.ne'
  let M : ℝ := L⁻¹ + 1
  have hM : 0 < M := by positivity
  have h1 : ∀ᶠ t in 𝓝[>] 0, (ω t)⁻¹ ≤ M := by
    filter_upwards [hinv.eventually (Iio_mem_nhds (lt_add_one L⁻¹))] with t ht
    exact ht.le
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨t₁, ht₁, hbt₁⟩ := h1
  let t₀ : ℝ := min (min t₁ (Real.exp (-M))) (1 / 2)
  have ht₀_pos : 0 < t₀ := lt_min (lt_min ht₁ (Real.exp_pos (-M))) (by norm_num)
  have ht₀_lt_one : t₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨1, t₀, one_pos, ⟨ht₀_pos, ht₀_lt_one⟩, fun t ht_pos ht_lt ↦ ?_⟩
  have htt₁ : dist t 0 < t₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ht_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have htt_exp : t < Real.exp (-M) :=
    ht_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hlog : M ≤ Real.log (1 / t) := by
    rw [one_div, Real.log_inv, le_neg]
    exact (Real.log_lt_log ht_pos htt_exp).le.trans_eq (Real.log_exp (-M))
  simpa only [one_mul] using (hbt₁ htt₁ ht_pos).trans hlog

/-- If $\eta : (0, +\infty) \to (0, +\infty)$ has a finite positive right limit at $0^+$ and is
continuous and nondecreasing on $(0, \delta]$ for some $\delta \in (0, 1)$, then its constant-tail
truncation `truncatedWeight η δ` satisfies `IsAdmissibleWeight`. -/
theorem isAdmissibleWeight_truncatedWeight {η : ℝ → ℝ} {L δ : ℝ} (hL : 0 < L)
    (hpos : ∀ ⦃t : ℝ⦄, 0 < t → 0 < η t) (htend : Tendsto η (𝓝[>] 0) (𝓝 L))
    (hδ : δ ∈ Set.Ioo 0 1) (hmono : MonotoneOn η (Set.Ioc 0 δ))
    (hcont : ContinuousOn η (Set.Ioc 0 δ)) :
    IsAdmissibleWeight (truncatedWeight η δ) := by
  have hω_cont : ContinuousOn (truncatedWeight η δ) (Set.Ioi 0) := by
    intro t (ht : 0 < t)
    rcases lt_trichotomy t δ with hlt | rfl | hgt
    · have hev : truncatedWeight η δ =ᶠ[𝓝 t] η := by
        filter_upwards [Iio_mem_nhds hlt] with s (hs : s < δ)
        exact truncatedWeight_of_le hs.le
      have hcont_at : ContinuousWithinAt η (Set.Ioc 0 δ) t := hcont t ⟨ht, hlt.le⟩
      have hnhds : 𝓝[Set.Ioc 0 δ] t = 𝓝 t :=
        nhdsWithin_eq_nhds.mpr
          (mem_nhds_iff.mpr ⟨Set.Ioo 0 δ, Set.Ioo_subset_Ioc_self, isOpen_Ioo, ⟨ht, hlt⟩⟩)
      rw [ContinuousWithinAt, hnhds] at hcont_at
      have hcont_at' : ContinuousAt η t := hcont_at
      exact (hcont_at'.congr hev.symm).continuousWithinAt
    · have hleft : Tendsto (truncatedWeight η t) (𝓝[≤] t) (𝓝 (truncatedWeight η t t)) := by
        rw [truncatedWeight_of_le le_rfl]
        have heq : Set.EqOn (truncatedWeight η t) η (Set.Ioc 0 t) :=
          fun s hs ↦ truncatedWeight_of_le hs.2
        have htend_ioc : Tendsto η (𝓝[Set.Ioc 0 t] t) (𝓝 (η t)) := hcont t ⟨ht, le_rfl⟩
        have hnhds_eq : 𝓝[Set.Ioc 0 t] t = 𝓝[≤] t := by
          refine le_antisymm (nhdsWithin_mono t Set.Ioc_subset_Iic_self) ?_
          rw [nhdsWithin_le_iff]
          exact mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, ht, fun s ⟨hs0, hsle⟩ ↦ ⟨hs0, hsle⟩⟩
        rw [hnhds_eq] at htend_ioc
        refine htend_ioc.congr' (eventually_nhdsWithin_iff.mpr ?_)
        filter_upwards [Ioi_mem_nhds ht] with s (hs0 : 0 < s) (hsle : s ≤ t)
        exact (heq ⟨hs0, hsle⟩).symm
      have hright : Tendsto (truncatedWeight η t) (𝓝[>] t) (𝓝 (truncatedWeight η t t)) := by
        rw [truncatedWeight_of_le le_rfl]
        refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s (hs : t < s) ↦ ?_)
        exact (truncatedWeight_of_gt hs).symm
      have hsup : Tendsto (truncatedWeight η t) (𝓝[≤] t ⊔ 𝓝[>] t) (𝓝 (truncatedWeight η t t)) :=
        hleft.sup hright
      rw [← nhdsWithin_union, Set.Iic_union_Ioi, nhdsWithin_univ] at hsup
      exact ContinuousAt.continuousWithinAt hsup
    · have hev : truncatedWeight η δ =ᶠ[𝓝 t] fun _ ↦ η δ := by
        filter_upwards [Ioi_mem_nhds hgt] with s (hs : δ < s)
        exact truncatedWeight_of_gt hs
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hω_pos : ∀ ⦃t : ℝ⦄, 0 < t → 0 < truncatedWeight η δ t := by
    intro t ht
    by_cases htd : t ≤ δ
    · rw [truncatedWeight_of_le htd]; exact hpos ht
    · rw [truncatedWeight_of_gt (not_le.mp htd)]; exact hpos hδ.1
  have hω_mono : MonotoneOn (truncatedWeight η δ) (Set.Ioi 0) := by
    intro a ha b hb hab
    by_cases had : a ≤ δ <;> by_cases hbd : b ≤ δ
    · rw [truncatedWeight_of_le had, truncatedWeight_of_le hbd]
      exact hmono ⟨ha, had⟩ ⟨hb, hbd⟩ hab
    · rw [truncatedWeight_of_le had, truncatedWeight_of_gt (not_le.mp hbd)]
      exact hmono ⟨ha, had⟩ ⟨hδ.1, le_rfl⟩ had
    · exact absurd (hbd.trans' hab) had
    · rw [truncatedWeight_of_gt (not_le.mp had), truncatedWeight_of_gt (not_le.mp hbd)]
  have hω_bdd : ∃ Cω : ℝ, 0 < Cω ∧ ∀ ⦃t : ℝ⦄, 0 < t → truncatedWeight η δ t ≤ Cω := by
    refine ⟨η δ, hpos hδ.1, fun t ht ↦ ?_⟩
    by_cases htd : t ≤ δ
    · rw [truncatedWeight_of_le htd]; exact hmono ⟨ht, htd⟩ ⟨hδ.1, le_rfl⟩ htd
    · rw [truncatedWeight_of_gt (not_le.mp htd)]
  have hω_tend : Tendsto (truncatedWeight η δ) (𝓝[>] 0) (𝓝 L) := by
    refine htend.congr' (eventually_nhdsWithin_iff.mpr ?_)
    filter_upwards [Iio_mem_nhds hδ.1] with t htd _
    exact (truncatedWeight_of_le htd.le).symm
  exact ⟨hω_cont, hω_pos, hω_mono, hω_bdd, h3_of_tendsto_nhdsGT_pos hL hω_tend⟩

/-! ### Bounded-Weight $L^p$ Domination and Positive-Limit $L^{9/2}$ Equivalence -/

/-- General bounded-weight domination: if $\omega$ is an admissible weight, $p > 0$, and
$\|v\|^p$ is integrable, then $x \mapsto \|v(x)\|^p \omega(\|v(x)\|)$ is integrable and bounded in
integral by $C_\omega \int \|v(x)\|^p\,d\mu(x)$ for some $C_\omega > 0$. -/
theorem IsAdmissibleWeight.integrable_weighted_of_integrable_rpow {E F : Type*}
    [MeasurableSpace E] [NormedAddCommGroup F] {μ : Measure E} {ω : ℝ → ℝ}
    (hω : IsAdmissibleWeight ω) {p : ℝ} (hp : 0 < p) {v : E → F}
    (hv : AEStronglyMeasurable v μ) (hint : Integrable (fun x ↦ ‖v x‖ ^ p) μ) :
    Integrable (fun x ↦ ‖v x‖ ^ p * ω ‖v x‖) μ ∧
      ∃ Cω : ℝ, 0 < Cω ∧
        ∫ x, ‖v x‖ ^ p * ω ‖v x‖ ∂μ ≤ Cω * ∫ x, ‖v x‖ ^ p ∂μ := by
  obtain ⟨Cω, hCω, hbdd⟩ := hω.bddAbove
  have hm : AEStronglyMeasurable (fun x ↦ ‖v x‖ ^ p * ω ‖v x‖) μ :=
    hω.aestronglyMeasurable_rpow_mul hp hv
  have hint_w : Integrable (fun x ↦ ‖v x‖ ^ p * ω ‖v x‖) μ := by
    refine (hint.const_mul Cω).mono' hm (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : 0 < ‖v x‖
    · have hnn : 0 ≤ ‖v x‖ ^ p := Real.rpow_nonneg hx.le p
      rw [Real.norm_of_nonneg (mul_nonneg hnn (hω.nonneg hx)), mul_comm Cω]
      exact mul_le_mul_of_nonneg_left (hbdd hx) hnn
    · have h0 : ‖v x‖ = 0 := le_antisymm (not_lt.mp hx) (norm_nonneg _)
      simp [h0, Real.zero_rpow hp.ne']
  refine ⟨hint_w, Cω, hCω, ?_⟩
  rw [← integral_const_mul]
  refine integral_mono hint_w (hint.const_mul Cω) fun x ↦ ?_
  by_cases hx : 0 < ‖v x‖
  · rw [mul_comm Cω]
    exact mul_le_mul_of_nonneg_left (hbdd hx) (Real.rpow_nonneg hx.le p)
  · have h0 : ‖v x‖ = 0 := le_antisymm (not_lt.mp hx) (norm_nonneg _)
    simp [h0, Real.zero_rpow hp.ne']

/-- If an admissible weight $\omega$ satisfies $\lim_{t \to 0^+} \omega(t) = L$, then
$L \le \omega(t)$ for all $t > 0$. -/
theorem IsAdmissibleWeight.lower_bound_of_tendsto_pos {ω : ℝ → ℝ} (hω : IsAdmissibleWeight ω)
    {L : ℝ} (htend : Tendsto ω (𝓝[>] 0) (𝓝 L)) :
    ∀ ⦃t : ℝ⦄, 0 < t → L ≤ ω t := by
  intro t ht
  refine le_of_tendsto htend ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds ht] with s hst hs0
  exact hω.monotoneOn hs0 ht hst.le

/-- Two-sided integral comparison when $\lim_{t \to 0^+} \omega(t) = L$: if $\|v\|^{9/2}$ is
integrable, then $\|v\|^{9/2}\omega(\|v\|)$ is integrable and satisfies
$L \int \|v\|^{9/2}\,d\mu \le \int \|v\|^{9/2}\omega(\|v\|)\,d\mu$ and
$\int \|v\|^{9/2}\omega(\|v\|)\,d\mu \le C_\omega \int \|v\|^{9/2}\,d\mu$. -/
theorem setIntegral_weighted_l92_bounds_of_tendsto_pos {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {ω : ℝ → ℝ} (hω : IsAdmissibleWeight ω)
    {L : ℝ} (htend : Tendsto ω (𝓝[>] 0) (𝓝 L)) {v : E → F}
    (hv : AEStronglyMeasurable v μ)
    (hint : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ)) μ) :
    Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) μ ∧
      ∃ Cω : ℝ, 0 < Cω ∧
        L * ∫ x, ‖v x‖ ^ (9 / 2 : ℝ) ∂μ ≤ ∫ x, ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖ ∂μ ∧
        ∫ x, ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖ ∂μ ≤ Cω * ∫ x, ‖v x‖ ^ (9 / 2 : ℝ) ∂μ := by
  obtain ⟨hint_w, Cω, hCω, hub⟩ :=
    hω.integrable_weighted_of_integrable_rpow (by norm_num : (0 : ℝ) < 9 / 2) hv hint
  have hlower := hω.lower_bound_of_tendsto_pos htend
  refine ⟨hint_w, Cω, hCω, ?_, hub⟩
  rw [← integral_const_mul]
  refine integral_mono (hint.const_mul L) hint_w fun x ↦ ?_
  by_cases hx : 0 < ‖v x‖
  · rw [mul_comm L]
    exact mul_le_mul_of_nonneg_left (hlower hx) (Real.rpow_nonneg hx.le _)
  · have h0 : ‖v x‖ = 0 := le_antisymm (not_lt.mp hx) (norm_nonneg _)
    simp [h0, Real.zero_rpow (by norm_num : (9 / 2 : ℝ) ≠ 0)]

/-- Equivalence between weighted and unweighted $L^{9/2}$ integrability whenever an admissible
weight $\omega$ has a strictly positive right limit $\lim_{t \to 0^+} \omega(t) = L > 0$. -/
theorem weighted_l92_integrable_iff_of_tendsto_pos {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {ω : ℝ → ℝ} (hω : IsAdmissibleWeight ω)
    {L : ℝ} (hL : 0 < L) (htend : Tendsto ω (𝓝[>] 0) (𝓝 L))
    {v : E → F} (hv : AEStronglyMeasurable v μ) :
    Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) μ ↔
      Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ)) μ := by
  constructor
  · intro hint_w
    have hlower := hω.lower_bound_of_tendsto_pos htend
    have hm : AEStronglyMeasurable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ)) μ :=
      (continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num))).comp_aestronglyMeasurable hv.norm
    refine (hint_w.const_mul L⁻¹).mono' hm (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : 0 < ‖v x‖
    · have hnn : 0 ≤ ‖v x‖ ^ (9 / 2 : ℝ) := Real.rpow_nonneg hx.le _
      rw [Real.norm_of_nonneg hnn]
      calc ‖v x‖ ^ (9 / 2 : ℝ)
          = L⁻¹ * (‖v x‖ ^ (9 / 2 : ℝ) * L) := by field_simp [hL.ne']
        _ ≤ L⁻¹ * (‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) := by
            gcongr
            exact hlower hx
    · have h0 : ‖v x‖ = 0 := le_antisymm (not_lt.mp hx) (norm_nonneg _)
      simp [h0, Real.zero_rpow (by norm_num : (9 / 2 : ℝ) ≠ 0)]
  · intro hint
    exact (setIntegral_weighted_l92_bounds_of_tendsto_pos hω htend hv hint).1

/-! ### Positive and Negative Admissibility Witnesses -/

/-- The constant weight $\omega \equiv 1$ satisfies `IsAdmissibleWeight`. -/
theorem isAdmissibleWeight_const_one : IsAdmissibleWeight (fun _ ↦ (1 : ℝ)) :=
  ⟨continuousOn_const, fun _ _ ↦ one_pos, monotoneOn_const, ⟨1, one_pos, fun _ _ ↦ le_rfl⟩,
    h3_of_tendsto_nhdsGT_pos one_pos tendsto_const_nhds⟩

/-- The squared-inverse-logarithm weight $t \mapsto (\log(1 / t))^{-2}$ truncated to $1$ above
$e^{-1}$ satisfies `(H1)`–`(H2)` (`IsBoundedMonotoneWeight`), even though it violates `(H3)`. -/
theorem isBoundedMonotoneWeight_inv_log_sq :
    IsBoundedMonotoneWeight
      (fun t ↦ if t < Real.exp (-1) then (Real.log (1 / t))⁻¹ ^ 2 else 1) := by
  let w : ℝ → ℝ := fun t ↦ if t < Real.exp (-1) then (Real.log (1 / t))⁻¹ ^ 2 else 1
  let f : ℝ → ℝ := fun t ↦ (Real.log (1 / t))⁻¹ ^ 2
  have hexp_lt_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h_log_gt_one : ∀ {t : ℝ}, 0 < t → t < Real.exp (-1) → 1 < Real.log (1 / t) :=
    fun {t} ht0 htexp ↦ by
      have hlt : Real.exp 1 < 1 / t := by
        rw [lt_div_iff₀ ht0]
        calc Real.exp 1 * t < Real.exp 1 * Real.exp (-1) :=
              mul_lt_mul_of_pos_left htexp (Real.exp_pos 1)
          _ = 1 := by rw [← Real.exp_add]; simp
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (1 / t) := Real.log_lt_log (Real.exp_pos 1) hlt
  have h_log_ge_one : ∀ {t : ℝ}, 0 < t → t ≤ Real.exp (-1) → 1 ≤ Real.log (1 / t) :=
    fun {t} ht0 htle ↦ by
      rcases eq_or_lt_of_le htle with rfl | hlt
      · rw [one_div, Real.log_inv, Real.log_exp]; norm_num
      · exact (h_log_gt_one ht0 hlt).le
  have hf_at_exp : f (Real.exp (-1)) = 1 := by
    dsimp only [f]
    rw [one_div, Real.log_inv, Real.log_exp]; norm_num
  have hf_cont : ∀ {t : ℝ}, 0 < t → t ≤ Real.exp (-1) → ContinuousAt f t :=
    fun {t} ht0 htle ↦ by
      have hlog_pos : 0 < Real.log (1 / t) := lt_of_lt_of_le one_pos (h_log_ge_one ht0 htle)
      have hdiv : ContinuousAt (fun s : ℝ ↦ 1 / s) t :=
        continuousAt_const.div continuousAt_id ht0.ne'
      have hlog : ContinuousAt (fun s : ℝ ↦ Real.log (1 / s)) t :=
        (Real.continuousAt_log (one_div_pos.mpr ht0).ne').comp hdiv
      exact (hlog.inv₀ hlog_pos.ne').pow 2
  have hw_cont : ContinuousOn w (Set.Ioi 0) := by
    intro t (ht0 : 0 < t)
    rcases lt_trichotomy t (Real.exp (-1)) with hlt | rfl | hgt
    · have hev : w =ᶠ[𝓝 t] f := by
        filter_upwards [Iio_mem_nhds hlt] with s (hs : s < Real.exp (-1))
        simp [w, f, hs]
      exact ((hf_cont ht0 hlt.le).congr hev.symm).continuousWithinAt
    · have hleft : Tendsto w (𝓝[<] Real.exp (-1)) (𝓝 1) := by
        have ht_f : Tendsto f (𝓝[<] Real.exp (-1)) (𝓝 1) := by
          have h := (hf_cont (Real.exp_pos (-1)) le_rfl).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Iio (Real.exp (-1))))
          rwa [hf_at_exp] at h
        refine ht_f.congr' (eventually_nhdsWithin_of_forall fun s (hs : s < Real.exp (-1)) ↦ ?_)
        simp [w, f, hs]
      have hright : Tendsto w (𝓝[≥] Real.exp (-1)) (𝓝 1) := by
        refine tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall fun s (hs : Real.exp (-1) ≤ s) ↦ ?_)
        simp [w, not_lt.mpr hs]
      have hsup : Tendsto w (𝓝[<] Real.exp (-1) ⊔ 𝓝[≥] Real.exp (-1)) (𝓝 1) :=
        hleft.sup hright
      rw [← nhdsWithin_union, Set.Iio_union_Ici, nhdsWithin_univ] at hsup
      have hw1 : w (Real.exp (-1)) = 1 := by simp [w]
      exact ContinuousAt.continuousWithinAt (by change Tendsto w (𝓝 (Real.exp (-1))) _; rwa [hw1])
    · have hev : w =ᶠ[𝓝 t] fun _ ↦ 1 := by
        filter_upwards [Ioi_mem_nhds hgt] with s (hs : Real.exp (-1) < s)
        simp [w, not_lt.mpr hs.le]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hw_pos : ∀ ⦃t : ℝ⦄, 0 < t → 0 < w t := fun t ht0 ↦ by
    by_cases hlt : t < Real.exp (-1)
    · have hlog : 0 < Real.log (1 / t) := one_pos.trans (h_log_gt_one ht0 hlt)
      simp only [w, hlt, ↓reduceIte]
      positivity
    · simp [w, hlt]
  have hw_le_one : ∀ ⦃t : ℝ⦄, 0 < t → w t ≤ 1 := fun t ht0 ↦ by
    by_cases hlt : t < Real.exp (-1)
    · have hlog : 1 ≤ Real.log (1 / t) := h_log_ge_one ht0 hlt.le
      have hinv_le : (Real.log (1 / t))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlog
      have hinv_nn : 0 ≤ (Real.log (1 / t))⁻¹ := inv_nonneg.mpr (zero_le_one.trans hlog)
      simp only [w, hlt, ↓reduceIte]
      exact pow_le_one₀ hinv_nn hinv_le
    · simp [w, hlt]
  have hw_mono : MonotoneOn w (Set.Ioi 0) := fun a (ha0 : 0 < a) b (hb0 : 0 < b) hab ↦ by
    by_cases ha : a < Real.exp (-1) <;> by_cases hb : b < Real.exp (-1)
    · simp only [w, ha, hb, ↓reduceIte]
      have hlogb : 0 < Real.log (1 / b) := one_pos.trans (h_log_gt_one hb0 hb)
      have hlog_le : Real.log (1 / b) ≤ Real.log (1 / a) :=
        Real.log_le_log (one_div_pos.mpr hb0) (one_div_le_one_div_of_le ha0 hab)
      have hinv_le : (Real.log (1 / a))⁻¹ ≤ (Real.log (1 / b))⁻¹ := inv_anti₀ hlogb hlog_le
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hlogb.trans_le hlog_le).le) hinv_le 2
    · calc w a ≤ 1 := hw_le_one ha0
        _ = w b := by simp [w, hb]
    · exact absurd (hab.trans_lt hb) ha
    · simp [w, ha, hb]
  exact ⟨hw_cont, hw_pos, hw_mono, ⟨1, one_pos, hw_le_one⟩⟩

/-- The squared-inverse-logarithm weight $t \mapsto (\log(1 / t))^{-2}$ near $0^+$ violates the
inverse-logarithmic growth bound and therefore does not satisfy `IsAdmissibleWeight`. -/
theorem not_isAdmissibleWeight_inv_log_sq :
    ¬ IsAdmissibleWeight (fun t ↦ if t < Real.exp (-1) then (Real.log (1 / t))⁻¹ ^ 2 else 1) := by
  intro hω
  obtain ⟨C, t₀, hC, ht₀, hg⟩ := hω.growthNearOrigin
  let t : ℝ := min (min (t₀ / 2) (Real.exp (-1) / 2)) (Real.exp (-(C + 2)))
  have ht_pos : 0 < t :=
    lt_min (lt_min (half_pos ht₀.1) (half_pos (Real.exp_pos _))) (Real.exp_pos _)
  have ht_lt_t₀ : t < t₀ :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self ht₀.1))
  have ht_lt_exp1 : t < Real.exp (-1) :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self (Real.exp_pos _)))
  have ht_le_expC : t ≤ Real.exp (-(C + 2)) := min_le_right _ _
  have hlog_ge : C + 2 ≤ Real.log (1 / t) := by
    rw [one_div, Real.log_inv, le_neg]
    exact (Real.log_le_log ht_pos ht_le_expC).trans_eq (Real.log_exp _)
  have hlog_pos : 0 < Real.log (1 / t) := by linarith
  have hbd := hg ht_pos ht_lt_t₀
  simp only [ht_lt_exp1, ↓reduceIte, inv_pow, inv_inv] at hbd
  nlinarith [sq_nonneg (Real.log (1 / t) - C)]

end Papers.arxiv_2609_06013
