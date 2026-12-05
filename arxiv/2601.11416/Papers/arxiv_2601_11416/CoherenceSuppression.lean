module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey A. Ponomarenko, Morteza Hajati,
   "Wigner picture of partially coherent accelerating beams", arXiv:2601.11416 (v1),
   https://arxiv.org/abs/2601.11416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11416.GaussianNoiseBeam

import PaperLib.Analysis.SpecialFunctions.AiryAsymptotics
import PaperLib.Analysis.SpecialFunctions.AiryLaplace

/-!
# Coherence-Induced Negative-Region Shrinkage and Peak Suppression (Figs. 1–2)

This module proves the phase-space coherence suppression laws accompanying Eq. (21) and
Figs. 1–2 of S. A. Ponomarenko and M. Hajati,
*Wigner picture of partially coherent accelerating beams*, `arXiv:2601.11416v1`:

1. Exact sign equivalence and parabolic containment of the negative-Wigner region (`< 0`),
   strict monotone shrinkage of the bounding parabolic half-space as coherence $\xi_c$ decreases,
   non-emptiness of the negative locus for every $\xi_c > 0$, and full evacuation from any
   bounded window $[-R, R]^2$ for sufficiently small $\xi_c > 0$.
2. Exponential suppression $\exp(-1/(3\xi_c^3))$ across the oscillatory region
   $2X - z^2 + (k - z)^2 \le -1/\xi_c^2$, global uniform peak bound
   $O(\sqrt{\xi_c})$ via integration by parts, and global $\xi_c$-independent boundedness.

## Main declarations

* `Papers.arxiv_2601_11416.gaussianIdealWigner_lt_zero_iff`,
  `Papers.arxiv_2601_11416.negBoundingRegion`,
  `Papers.arxiv_2601_11416.gaussianIdealWigner_neg_locus_subset`,
  `Papers.arxiv_2601_11416.negBoundingRegion_ssubset`,
  `Papers.arxiv_2601_11416.exists_gaussianIdealWigner_lt_zero`,
  `Papers.arxiv_2601_11416.gaussianIdealWigner_pos_on_box_of_small_coherence`: negative-locus
  containment, non-emptiness, strict shrinkage, and bounded-window evacuation as $\xi_c$ shrinks.
* `Papers.arxiv_2601_11416.abs_gaussianIdealWigner_le_exp_oscillatory`,
  `Papers.arxiv_2601_11416.exists_abs_gaussianIdealWigner_le_sqrt`,
  `Papers.arxiv_2601_11416.exists_abs_gaussianIdealWigner_le`: oscillatory exponential and
  uniform $O(\sqrt{\xi_c})$ peak suppression.

## Source correspondence

* `Wigner_picture_of_partially_coherent_accelerating_beams.tex`:
  - Eq. (21) (, lines 149–158) & Figs. 1–2:
    negative-locus shrinkage, oscillatory damping, and peak amplitude reduction with decreasing
    $\xi_c$.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Eqs. 4, 8, and 14).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2601_11416

/-! ### 1. Negative-Value Locus Containment, Non-Emptiness, and Shrinkage -/

/-- Sign equivalence for `gaussianIdealWigner` (`ξc > 0`): negative values occur precisely where
the shifted Airy argument lies in the negative locus of `Real.airyAi`. -/
theorem gaussianIdealWigner_lt_zero_iff {ξc : ℝ} (hξ : 0 < ξc) (X k z : ℝ) :
    gaussianIdealWigner ξc X k z < 0 ↔
      Real.airyAi (2 * X - z ^ 2 + 1 / ξc ^ 2 + (k - z) ^ 2) < 0 := by
  rw [gaussianIdealWigner_def, Real.exp_add]
  have hexp2 : 1 < Real.exp (2 / (3 * ξc ^ 3)) :=
    Real.one_lt_exp_iff.mpr (div_pos two_pos (mul_pos (by norm_num) (pow_pos hξ 3)))
  have hpos : 0 < (2 : ℝ) ^ (1 / 3 : ℝ) *
      (Real.exp ((2 * X - z ^ 2 + (k - z) ^ 2) / ξc) * Real.exp (2 / (3 * ξc ^ 3))) :=
    mul_pos (by positivity) (mul_pos (Real.exp_pos _) (zero_lt_one.trans hexp2))
  exact ⟨fun h ↦ lt_of_not_ge fun hge ↦ h.not_ge (mul_nonneg hpos.le hge),
    fun h ↦ mul_neg_of_pos_of_neg hpos h⟩

/-- `Real.airyAi u > 0` for every `u > -Real.airyAiNegZero 1`. -/
theorem airyAi_pos_of_gt_neg_airyAiNegZero {u : ℝ} (hu : -Real.airyAiNegZero 1 < u) :
    0 < Real.airyAi u := by
  rcases le_or_gt 0 u with hu0 | hu0
  · exact Real.airyAi_pos_of_nonneg hu0
  · have hne : ∀ t ∈ Set.Icc u 0, Real.airyAi t ≠ 0 := fun t ht h0 ↦ by
      have hneg : Real.airyAi (-(-t)) = 0 := by simpa using h0
      obtain ⟨m, hm1, htm⟩ := (Real.airyAi_neg_eq_zero_iff (-t)).mp hneg
      have h1m : Real.airyAiNegZero 1 ≤ Real.airyAiNegZero m :=
        Real.strictMono_airyAiNegZero.monotone hm1
      linarith [ht.1]
    by_contra! hle
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hu0.le Real.continuous_airyAi.continuousOn
      ⟨hle, (Real.airyAi_pos_of_nonneg le_rfl).le⟩
    exact hne c hc hc0

/-- Parabolic bounding region `{ (X, k) | 2 X - z² + (k - z)² < -(a₁ + 1 / ξc²) }` containing
all negative values of `gaussianIdealWigner ξc · · z`. -/
def negBoundingRegion (ξc z : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 2 * q.1 - z ^ 2 + (q.2 - z) ^ 2 < -(Real.airyAiNegZero 1 + 1 / ξc ^ 2)}

theorem mem_negBoundingRegion_iff (ξc z X k : ℝ) :
    (X, k) ∈ negBoundingRegion ξc z ↔
      2 * X - z ^ 2 + (k - z) ^ 2 < -(Real.airyAiNegZero 1 + 1 / ξc ^ 2) := by
  rfl

/-- Any point `(X, k)` where `gaussianIdealWigner ξc X k z < 0` lies inside
`negBoundingRegion ξc z` (for `ξc > 0`). -/
theorem gaussianIdealWigner_neg_locus_subset {ξc : ℝ} (hξ : 0 < ξc) (z : ℝ) :
    {q : ℝ × ℝ | gaussianIdealWigner ξc q.1 q.2 z < 0} ⊆ negBoundingRegion ξc z := by
  intro ⟨X, k⟩ hneg
  rw [Set.mem_ofPred_eq, gaussianIdealWigner_lt_zero_iff hξ] at hneg
  have hlt : 2 * X - z ^ 2 + 1 / ξc ^ 2 + (k - z) ^ 2 ≤ -Real.airyAiNegZero 1 := by
    by_contra! hgt
    exact hneg.not_ge (airyAi_pos_of_gt_neg_airyAiNegZero hgt).le
  have hne : 2 * X - z ^ 2 + 1 / ξc ^ 2 + (k - z) ^ 2 ≠ -Real.airyAiNegZero 1 := by
    intro heq
    rw [heq, Real.airyAi_neg_airyAiNegZero le_rfl] at hneg
    exact (lt_irrefl 0) hneg
  rw [mem_negBoundingRegion_iff]
  linarith [lt_of_le_of_ne hlt hne]

/-- **Shrinkage of the negative-Wigner region as coherence `ξc` decreases**: for `0 < ξc₁ < ξc₂`,
`negBoundingRegion ξc₁ z ⊂ negBoundingRegion ξc₂ z`. -/
theorem negBoundingRegion_ssubset {ξc₁ ξc₂ : ℝ} (h₁ : 0 < ξc₁) (hlt : ξc₁ < ξc₂) (z : ℝ) :
    negBoundingRegion ξc₁ z ⊂ negBoundingRegion ξc₂ z := by
  have h₂ : 0 < ξc₂ := h₁.trans hlt
  have hinv : 1 / ξc₂ ^ 2 < 1 / ξc₁ ^ 2 := by
    rw [one_div, one_div, inv_lt_inv₀ (sq_pos_of_pos h₂) (sq_pos_of_pos h₁)]
    exact sq_lt_sq' (by linarith) hlt
  refine ⟨fun ⟨X, k⟩ hmem ↦ ?_, fun hsub ↦ ?_⟩
  · rw [mem_negBoundingRegion_iff] at hmem ⊢
    linarith
  · let mid : ℝ := -(Real.airyAiNegZero 1 + (1 / ξc₁ ^ 2 + 1 / ξc₂ ^ 2) / 2)
    let X₀ : ℝ := (mid + z ^ 2) / 2
    have hmem2 : (X₀, z) ∈ negBoundingRegion ξc₂ z := by
      rw [mem_negBoundingRegion_iff]
      dsimp only [X₀, mid]
      linarith
    have hmem1 := hsub hmem2
    rw [mem_negBoundingRegion_iff] at hmem1
    dsimp only [X₀, mid] at hmem1
    linarith

/-- For every `ξc > 0`, `k`, and `z`, `gaussianIdealWigner ξc X k z` assumes strictly negative
values at some `X : ℝ` (coherent interference persists for any positive coherence). -/
theorem exists_gaussianIdealWigner_lt_zero {ξc : ℝ} (hξ : 0 < ξc) (k z : ℝ) :
    ∃ X : ℝ, gaussianIdealWigner ξc X k z < 0 := by
  have hderiv : deriv Real.airyAi (-Real.airyAiNegZero 1) ≠ 0 :=
    Real.deriv_airyAi_neg_airyAiNegZero_ne_zero le_rfl
  have hzero : Real.airyAi (-Real.airyAiNegZero 1) = 0 :=
    Real.airyAi_neg_airyAiNegZero le_rfl
  have hneg_u : ∃ u : ℝ, Real.airyAi u < 0 := by
    rcases lt_or_gt_of_ne hderiv with hd | hd
    · have ht := eventually_nhdsWithin_iff.mp ((hasDerivAt_iff_tendsto_slope.mp
        (Real.differentiable_airyAi (-Real.airyAiNegZero 1)).hasDerivAt).eventually
        (Iio_mem_nhds hd))
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ht
      let u : ℝ := -Real.airyAiNegZero 1 + δ / 2
      have hu_lt : slope Real.airyAi (-Real.airyAiNegZero 1) u < 0 := by
        apply hball
        · rw [Real.dist_eq]; dsimp only [u]
          rw [show -Real.airyAiNegZero 1 + δ / 2 - -Real.airyAiNegZero 1 = δ / 2 by ring,
            abs_of_pos (half_pos hδ)]
          linarith
        · dsimp only [u]
          rw [Set.mem_compl_singleton_iff]
          linarith
      rw [slope_def_field, hzero, sub_zero, show u - -Real.airyAiNegZero 1 = δ / 2 by
        dsimp only [u]; ring, div_neg_iff] at hu_lt
      rcases hu_lt with ⟨_, hden⟩ | ⟨hnum, _⟩
      · exact False.elim (by linarith)
      · exact ⟨u, hnum⟩
    · have ht := eventually_nhdsWithin_iff.mp ((hasDerivAt_iff_tendsto_slope.mp
        (Real.differentiable_airyAi (-Real.airyAiNegZero 1)).hasDerivAt).eventually
        (Ioi_mem_nhds hd))
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ht
      let u : ℝ := -Real.airyAiNegZero 1 - δ / 2
      have hu_gt : 0 < slope Real.airyAi (-Real.airyAiNegZero 1) u := by
        apply hball
        · rw [Real.dist_eq]; dsimp only [u]
          rw [show -Real.airyAiNegZero 1 - δ / 2 - -Real.airyAiNegZero 1 = -(δ / 2) by ring,
            abs_neg, abs_of_pos (half_pos hδ)]
          linarith
        · dsimp only [u]
          rw [Set.mem_compl_singleton_iff]
          linarith
      rw [slope_def_field, hzero, sub_zero, show u - -Real.airyAiNegZero 1 = -(δ / 2) by
        dsimp only [u]; ring, div_pos_iff] at hu_gt
      rcases hu_gt with ⟨_, hden⟩ | ⟨hnum, _⟩
      · exact False.elim (by linarith)
      · exact ⟨u, hnum⟩
  obtain ⟨u, hu⟩ := hneg_u
  refine ⟨(u + z ^ 2 - 1 / ξc ^ 2 - (k - z) ^ 2) / 2, ?_⟩
  rw [gaussianIdealWigner_lt_zero_iff hξ,
    show 2 * ((u + z ^ 2 - 1 / ξc ^ 2 - (k - z) ^ 2) / 2) - z ^ 2 + 1 / ξc ^ 2 +
      (k - z) ^ 2 = u by ring]
  exact hu

/-- **Negative-locus evacuation from any bounded window**: for any `R, z : ℝ`, there exists
`ξ₀ > 0` such that `gaussianIdealWigner ξc X k z > 0` on the entire box `[-R, R]²` whenever
`0 < ξc < ξ₀`. -/
theorem gaussianIdealWigner_pos_on_box_of_small_coherence (R z : ℝ) :
    ∃ ξ₀ > 0, ∀ ξc ∈ Set.Ioo 0 ξ₀, ∀ X ∈ Set.Icc (-R) R, ∀ k ∈ Set.Icc (-R) R,
      0 < gaussianIdealWigner ξc X k z := by
  let B : ℝ := 2 * |R| + z ^ 2 + Real.airyAiNegZero 1 + 1
  have hB : 0 < B := by
    have ha1 := Real.airyAiNegZero_pos (m := 1) le_rfl
    dsimp only [B]; positivity
  refine ⟨1 / Real.sqrt B, by positivity, fun ξc hξc X hX k hk ↦ ?_⟩
  have hξ_pos : 0 < ξc := hξc.1
  have hlt : ξc ^ 2 < 1 / B := by
    have h1 := sq_lt_sq' (by linarith [hξ_pos, show 0 < 1 / Real.sqrt B by positivity]) hξc.2
    rwa [div_pow, one_pow, Real.sq_sqrt hB.le] at h1
  have hlt' : B * ξc ^ 2 < 1 := by
    rwa [lt_div_iff₀ hB, mul_comm] at hlt
  have hsq : B < 1 / ξc ^ 2 := by
    rwa [lt_div_iff₀ (sq_pos_of_pos hξ_pos)]
  have hR : 0 ≤ R := by linarith [hX.1, hX.2]
  have hX_bd : -|R| ≤ X := by
    rw [abs_of_nonneg hR]; exact hX.1
  have harg : -Real.airyAiNegZero 1 < 2 * X - z ^ 2 + 1 / ξc ^ 2 + (k - z) ^ 2 := by
    have hsq_k : 0 ≤ (k - z) ^ 2 := sq_nonneg _
    have ha1 := Real.airyAiNegZero_pos (m := 1) le_rfl
    dsimp only [B] at hsq
    linarith
  rw [gaussianIdealWigner_def]
  exact mul_pos (mul_pos (by positivity) (Real.exp_pos _))
    (airyAi_pos_of_gt_neg_airyAiNegZero harg)

/-! ### 2. Exponential Oscillatory Suppression and Global O(√ξc) Peak Bound -/

/-- **Oscillatory exponential suppression (Eq. 21)**: throughout the region
`2X - z² + (k - z)² ≤ -1 / ξc²` (covering all oscillatory fringes),
`|gaussianIdealWigner ξc X k z| ≤ 2^(1/3) * C₀ * exp(-1 / (3 ξc³))`. -/
theorem abs_gaussianIdealWigner_le_exp_oscillatory :
    ∃ C₀ > 0, ∀ {ξc : ℝ}, 0 < ξc → ∀ X k z : ℝ,
      2 * X - z ^ 2 + (k - z) ^ 2 ≤ -1 / ξc ^ 2 →
      |gaussianIdealWigner ξc X k z| ≤
        (2 : ℝ) ^ (1 / 3 : ℝ) * C₀ * Real.exp (-1 / (3 * ξc ^ 3)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := Real.exists_abs_airyAi_le
  refine ⟨C₀, hC₀_pos, fun {ξc} hξ X k z hloc ↦ ?_⟩
  rw [gaussianIdealWigner_def, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ)),
    abs_of_pos (Real.exp_pos _)]
  have hexp_arg : (2 * X - z ^ 2 + (k - z) ^ 2) / ξc + 2 / (3 * ξc ^ 3) ≤ -1 / (3 * ξc ^ 3) := by
    have h1 : (2 * X - z ^ 2 + (k - z) ^ 2) / ξc ≤ (-1 / ξc ^ 2) / ξc :=
      div_le_div_of_nonneg_right hloc hξ.le
    have h2 : (-1 / ξc ^ 2) / ξc + 2 / (3 * ξc ^ 3) = -1 / (3 * ξc ^ 3) := by
      field_simp [hξ.ne']; ring
    linarith
  calc (2 : ℝ) ^ (1 / 3 : ℝ) *
        Real.exp ((2 * X - z ^ 2 + (k - z) ^ 2) / ξc + 2 / (3 * ξc ^ 3)) *
        |Real.airyAi (2 * X - z ^ 2 + 1 / ξc ^ 2 + (k - z) ^ 2)|
      ≤ (2 : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-1 / (3 * ξc ^ 3)) * C₀ := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by positivity))
          (hC₀ _) (abs_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ (1 / 3 : ℝ) * C₀ * Real.exp (-1 / (3 * ξc ^ 3)) := by ring

/-- **Global peak suppression for reduced coherence**: for every `ξc > 0` and all `(X, k, z) ∈ ℝ³`,
`|gaussianIdealWigner ξc X k z| ≤ 2^(1/3) * M * √(ξc / π)`, showing `O(√ξc)` peak decay
as `ξc → 0+`. -/
theorem exists_abs_gaussianIdealWigner_le_sqrt :
    ∃ M > 0, ∀ {ξc : ℝ}, 0 < ξc → ∀ X k z : ℝ,
      |gaussianIdealWigner ξc X k z| ≤
        (2 : ℝ) ^ (1 / 3 : ℝ) * M * Real.sqrt (ξc / Real.pi) := by
  obtain ⟨M, hM_pos, hM_bd⟩ := Real.exists_abs_intervalIntegral_airyAi_le
  refine ⟨M, hM_pos, fun {ξc} hξ X k z ↦ ?_⟩
  let η : ℝ := 2 * X - z ^ 2 + (k - z) ^ 2
  let P : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, Real.airyAi u
  have hP_bd (t : ℝ) : |P t| ≤ M := hM_bd 0 t
  have hP_deriv (ε : ℝ) :
      HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * P (η - 2 * t)) (Real.airyAi (η - 2 * ε)) ε := by
    have hP0 (y : ℝ) : HasDerivAt P (Real.airyAi y) y :=
      intervalIntegral.integral_hasDerivAt_right (Real.continuous_airyAi.intervalIntegrable 0 y)
        (Real.continuous_airyAi.stronglyMeasurableAtFilter _ _)
        Real.continuous_airyAi.continuousAt
    have hlin : HasDerivAt (fun t : ℝ ↦ η - 2 * t) (-2) ε := by
      simpa using ((hasDerivAt_id ε).const_mul 2).const_sub η
    refine (((hP0 (η - 2 * ε)).comp ε hlin).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
    ring
  have hv_deriv (ε : ℝ) :
      HasDerivAt (fun t : ℝ ↦ Real.exp (-ξc * t ^ 2)) (-2 * ξc * ε * Real.exp (-ξc * ε ^ 2)) ε := by
    have ha : HasDerivAt (fun t : ℝ ↦ -ξc * t ^ 2) (-2 * ξc * ε) ε := by
      simpa using ((hasDerivAt_pow 2 ε).const_mul (-ξc)).congr_deriv (by ring)
    exact ha.exp.congr_deriv (by ring)
  have h_ibp (R : ℝ) (hR : 0 ≤ R) :
      |∫ ε in (-R)..R, Real.exp (-ξc * ε ^ 2) * Real.airyAi (η - 2 * ε)| ≤
        M * Real.exp (-ξc * R ^ 2) + M := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R) (b := R)
      (u := fun t : ℝ ↦ Real.exp (-ξc * t ^ 2))
      (u' := fun t : ℝ ↦ -2 * ξc * t * Real.exp (-ξc * t ^ 2))
      (v := fun t : ℝ ↦ -(1 / 2 : ℝ) * P (η - 2 * t))
      (v' := fun t : ℝ ↦ Real.airyAi (η - 2 * t))
      (fun t _ ↦ hv_deriv t) (fun t _ ↦ hP_deriv t)
      ((by fun_prop : Continuous fun t : ℝ ↦
        -2 * ξc * t * Real.exp (-ξc * t ^ 2)).intervalIntegrable _ _)
      ((Real.continuous_airyAi.comp (by fun_prop)).intervalIntegrable _ _)
    have hrewrite :
        (∫ ε in (-R)..R, Real.exp (-ξc * ε ^ 2) * Real.airyAi (η - 2 * ε)) =
          (-(1 / 2 : ℝ) * Real.exp (-ξc * R ^ 2) * P (η - 2 * R) +
            (1 / 2 : ℝ) * Real.exp (-ξc * R ^ 2) * P (η - 2 * (-R))) -
          ∫ ε in (-R)..R, ξc * ε * Real.exp (-ξc * ε ^ 2) * P (η - 2 * ε) := by
      rw [hibp]
      simp only [neg_sq]
      have hid_int : (∫ ε in (-R)..R, (-2 * ξc * ε * Real.exp (-ξc * ε ^ 2)) *
          (-(1 / 2 : ℝ) * P (η - 2 * ε))) =
          ∫ ε in (-R)..R, ξc * ε * Real.exp (-ξc * ε ^ 2) * P (η - 2 * ε) := by
        refine intervalIntegral.integral_congr fun ε _ ↦ ?_; ring
      rw [hid_int]; ring
    have hpos_half :
        ∫ ε in (0 : ℝ)..R, ξc * |ε| * Real.exp (-ξc * ε ^ 2) =
          1 / 2 * (1 - Real.exp (-ξc * R ^ 2)) := by
      have hcon : ∫ ε in (0 : ℝ)..R, ξc * |ε| * Real.exp (-ξc * ε ^ 2) =
          ∫ ε in (0 : ℝ)..R, ξc * ε * Real.exp (-ξc * ε ^ 2) := by
        refine intervalIntegral.integral_congr fun ε hε ↦ ?_
        rw [Set.uIcc_of_le hR] at hε
        rw [abs_of_nonneg hε.1]
      rw [hcon]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-ξc * t ^ 2)) (a := 0) (b := R)
        (fun t _ ↦ by
          have ha : HasDerivAt (fun s : ℝ ↦ -ξc * s ^ 2) (-2 * ξc * t) t := by
            simpa using ((hasDerivAt_pow 2 t).const_mul (-ξc)).congr_deriv (by ring)
          refine (ha.exp.const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
          ring)
        ((by fun_prop : Continuous fun t : ℝ ↦ ξc * t * Real.exp (-ξc * t ^ 2)).intervalIntegrable
          _ _)
      rw [hftc]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Real.exp_zero, mul_one]
      ring
    have hneg_half :
        ∫ ε in (-R)..(0 : ℝ), ξc * |ε| * Real.exp (-ξc * ε ^ 2) =
          1 / 2 * (1 - Real.exp (-ξc * R ^ 2)) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun ε : ℝ ↦ ξc * |ε| * Real.exp (-ξc * ε ^ 2)) (a := (0 : ℝ)) (b := R)
      rw [neg_zero] at hcomp
      have heven : (fun ε : ℝ ↦ ξc * |-ε| * Real.exp (-ξc * (-ε) ^ 2)) =
          fun ε : ℝ ↦ ξc * |ε| * Real.exp (-ξc * ε ^ 2) := by
        ext ε; simp only [abs_neg, neg_sq]
      rw [heven] at hcomp
      rw [← hcomp, hpos_half]
    have hfull_abs :
        ∫ ε in (-R)..R, ξc * |ε| * Real.exp (-ξc * ε ^ 2) = 1 - Real.exp (-ξc * R ^ 2) := by
      have hc : Continuous (fun ε : ℝ ↦ ξc * |ε| * Real.exp (-ξc * ε ^ 2)) := by fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (-R) 0) (hc.intervalIntegrable 0 R), hneg_half, hpos_half]
      ring
    have hint_le : |∫ ε in (-R)..R, ξc * ε * Real.exp (-ξc * ε ^ 2) * P (η - 2 * ε)| ≤ M := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs
        (f := fun ε : ℝ ↦ ξc * ε * Real.exp (-ξc * ε ^ 2) * P (η - 2 * ε))
        (a := -R) (b := R) (μ := volume) (by linarith)
      have h2 : ∫ ε in (-R)..R, |ξc * ε * Real.exp (-ξc * ε ^ 2) * P (η - 2 * ε)| ≤
          ∫ ε in (-R)..R, M * (ξc * |ε| * Real.exp (-ξc * ε ^ 2)) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((by fun_prop : Continuous fun _ ↦ _).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun _ ↦ _).intervalIntegrable _ _) fun ε _ ↦ ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hξ, abs_of_pos (Real.exp_pos _)]
        calc ξc * |ε| * Real.exp (-ξc * ε ^ 2) * |P (η - 2 * ε)|
            ≤ (ξc * |ε| * Real.exp (-ξc * ε ^ 2)) * M :=
              mul_le_mul_of_nonneg_left (hP_bd _) (by positivity)
          _ = M * (ξc * |ε| * Real.exp (-ξc * ε ^ 2)) := mul_comm _ _
      rw [intervalIntegral.integral_const_mul, hfull_abs] at h2
      have hexp_le : 1 - Real.exp (-ξc * R ^ 2) ≤ 1 := by
        linarith [(Real.exp_pos (-ξc * R ^ 2)).le]
      calc |∫ ε in (-R)..R, ξc * ε * Real.exp (-ξc * ε ^ 2) * P (η - 2 * ε)|
          ≤ M * (1 - Real.exp (-ξc * R ^ 2)) := h1.trans h2
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left hexp_le hM_pos.le
        _ = M := mul_one M
    have hbd1 : |-(1 / 2 : ℝ) * Real.exp (-ξc * R ^ 2) * P (η - 2 * R) +
        (1 / 2 : ℝ) * Real.exp (-ξc * R ^ 2) * P (η - 2 * (-R))| ≤
        M * Real.exp (-ξc * R ^ 2) := by
      calc |-(1 / 2 : ℝ) * Real.exp (-ξc * R ^ 2) * P (η - 2 * R) +
            (1 / 2 : ℝ) * Real.exp (-ξc * R ^ 2) * P (η - 2 * (-R))|
          ≤ |-(1 / 2 : ℝ) * Real.exp (-ξc * R ^ 2) * P (η - 2 * R)| +
              |(1 / 2 : ℝ) * Real.exp (-ξc * R ^ 2) * P (η - 2 * (-R))| := abs_add_le _ _
        _ = (1 / 2 : ℝ) * Real.exp (-ξc * R ^ 2) * |P (η - 2 * R)| +
              (1 / 2 : ℝ) * Real.exp (-ξc * R ^ 2) * |P (η - 2 * (-R))| := by
            simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
              abs_of_pos (Real.exp_pos _)]
        _ ≤ (1 / 2 : ℝ) * Real.exp (-ξc * R ^ 2) * M +
              (1 / 2 : ℝ) * Real.exp (-ξc * R ^ 2) * M := by gcongr <;> exact hP_bd _
        _ = M * Real.exp (-ξc * R ^ 2) := by ring
    rw [hrewrite]
    exact (abs_sub _ _).trans (add_le_add hbd1 hint_le)
  have hint_full : Integrable (fun ε : ℝ ↦ Real.exp (-ξc * ε ^ 2) * Real.airyAi (η - 2 * ε)) :=
    Real.integrable_exp_neg_sq_mul_airyAi_sub hξ η 2
  have hlim_lhs :
      Tendsto (fun R : ℝ ↦ |∫ ε in (-R)..R, Real.exp (-ξc * ε ^ 2) * Real.airyAi (η - 2 * ε)|)
        atTop (𝓝 |∫ ε : ℝ, Real.exp (-ξc * ε ^ 2) * Real.airyAi (η - 2 * ε)|) :=
    (intervalIntegral_tendsto_integral hint_full tendsto_neg_atTop_atBot tendsto_id).abs
  have hlim_rhs :
      Tendsto (fun R : ℝ ↦ M * Real.exp (-ξc * R ^ 2) + M) atTop (𝓝 M) := by
    have h0 : Tendsto (fun R : ℝ ↦ Real.exp (-ξc * R ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg (neg_lt_zero.mpr hξ))
    simpa using (h0.const_mul M).add tendsto_const_nhds
  have hbound_int : |∫ ε : ℝ, Real.exp (-ξc * ε ^ 2) * Real.airyAi (η - 2 * ε)| ≤ M :=
    le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun R ↦ by
      rcases le_or_gt 0 R with hR | hR
      · exact h_ibp R hR
      · have hneg := h_ibp (-R) (by linarith)
        rw [neg_neg, intervalIntegral.integral_symm (-R) R, abs_neg, neg_sq] at hneg
        exact hneg
  have hrep : gaussianIdealWigner ξc X k z =
      (2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt (ξc / Real.pi) *
        ∫ ε : ℝ, Real.exp (-ξc * ε ^ 2) * Real.airyAi (η - 2 * ε) := by
    rw [← accelWigner_gaussianNoiseSpectrum_eq hξ X k z, accelWigner_def]
    have hfun : (fun ε : ℝ ↦ gaussianNoiseSpectrum ξc ε *
        airyBeamWigner (X - z ^ 2 / 2 - ε) (k - z)) =
        fun ε : ℝ ↦ ((2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt (ξc / Real.pi)) *
          (Real.exp (-ξc * ε ^ 2) * Real.airyAi (η - 2 * ε)) := by
      ext ε
      rw [gaussianNoiseSpectrum_def, airyBeamWigner_def]
      have harg : 2 * (X - z ^ 2 / 2 - ε) + (k - z) ^ 2 = η - 2 * ε := by
        dsimp only [η]; ring
      rw [harg]; ring
    rw [hfun, integral_const_mul]
  rw [hrep, abs_mul, abs_of_nonneg (by positivity)]
  calc (2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt (ξc / Real.pi) *
        |∫ ε : ℝ, Real.exp (-ξc * ε ^ 2) * Real.airyAi (η - 2 * ε)|
      ≤ (2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt (ξc / Real.pi) * M := by gcongr
    _ = (2 : ℝ) ^ (1 / 3 : ℝ) * M * Real.sqrt (ξc / Real.pi) := by ring

/-- Global uniform bound independent of `ξc > 0`:
`|gaussianIdealWigner ξc X k z| ≤ 2^(1/3) * C₀`. -/
theorem exists_abs_gaussianIdealWigner_le :
    ∃ C > 0, ∀ {ξc : ℝ}, 0 < ξc → ∀ X k z : ℝ, |gaussianIdealWigner ξc X k z| ≤ C := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := Real.exists_abs_airyAi_le
  refine ⟨(2 : ℝ) ^ (1 / 3 : ℝ) * C₀, by positivity, fun {ξc} hξ X k z ↦ ?_⟩
  rw [← accelWigner_gaussianNoiseSpectrum_eq hξ X k z, accelWigner_def]
  have hint : Integrable (fun ε : ℝ ↦
      gaussianNoiseSpectrum ξc ε * airyBeamWigner (X - z ^ 2 / 2 - ε) (k - z)) := by
    refine ((integrable_gaussianNoiseSpectrum hξ).const_mul ((2 : ℝ) ^ (1 / 3 : ℝ) * C₀)).mono'
      ((continuous_gaussianNoiseSpectrum ξc).mul
        (continuous_airyBeamWigner.comp
          ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
      (Eventually.of_forall fun ε ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianNoiseSpectrum_nonneg hξ ε),
      airyBeamWigner_def, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ))]
    calc gaussianNoiseSpectrum ξc ε * ((2 : ℝ) ^ (1 / 3 : ℝ) * |Real.airyAi _|)
        ≤ gaussianNoiseSpectrum ξc ε * ((2 : ℝ) ^ (1 / 3 : ℝ) * C₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC₀ _) (by positivity))
            (gaussianNoiseSpectrum_nonneg hξ ε)
      _ = (2 : ℝ) ^ (1 / 3 : ℝ) * C₀ * gaussianNoiseSpectrum ξc ε := by ring
  calc |∫ ε : ℝ, gaussianNoiseSpectrum ξc ε * airyBeamWigner (X - z ^ 2 / 2 - ε) (k - z)|
      ≤ ∫ ε : ℝ, |gaussianNoiseSpectrum ξc ε * airyBeamWigner (X - z ^ 2 / 2 - ε) (k - z)| := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _))
    _ ≤ ∫ ε : ℝ, (2 : ℝ) ^ (1 / 3 : ℝ) * C₀ * gaussianNoiseSpectrum ξc ε := by
        refine integral_mono hint.abs ((integrable_gaussianNoiseSpectrum hξ).const_mul _) fun ε ↦ ?_
        rw [abs_mul, abs_of_nonneg (gaussianNoiseSpectrum_nonneg hξ ε), airyBeamWigner_def,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ))]
        calc gaussianNoiseSpectrum ξc ε * ((2 : ℝ) ^ (1 / 3 : ℝ) * |Real.airyAi _|)
            ≤ gaussianNoiseSpectrum ξc ε * ((2 : ℝ) ^ (1 / 3 : ℝ) * C₀) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC₀ _) (by positivity))
                (gaussianNoiseSpectrum_nonneg hξ ε)
          _ = (2 : ℝ) ^ (1 / 3 : ℝ) * C₀ * gaussianNoiseSpectrum ξc ε := by ring
    _ = (2 : ℝ) ^ (1 / 3 : ℝ) * C₀ := by
        rw [integral_const_mul, integral_gaussianNoiseSpectrum hξ, mul_one]

end Papers.arxiv_2601_11416
