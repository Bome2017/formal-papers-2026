module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lind, "On the $p$-variation of
   Riemann's "nondifferentiable'' function", arXiv:2608.21146, https://arxiv.org/abs/2608.21146.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2608_21146.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Hausdorff
import Papers.arxiv_2608_21146.ConjugateVariation
import Papers.arxiv_2608_21146.HardyOscillation
import Papers.arxiv_2608_21146.IntegralSmoothness

/-!
# Main Theorems for `arXiv:2608.21146`

This module brings together the main theorems of Martin Lind, *On the $p$-variation of Riemann's
"nondifferentiable'' function* (`arXiv:2608.21146`), under standard Lean axioms, including
direct oscillation-variation (`eDisjointIntervalPVar` / `disjointIntervalPVar`) formulations,
the full `riemannR` and `riemannPhi` variation dichotomies, the critical-exponent equivalence
at `p = 4 / 3`, and concrete non-vacuity checks on `riemannPhi` and `riemannR`.

## Main declarations

- `eDisjointIntervalPVar_riemannPhi_ne_top_iff_riemannR`,
  `eDisjointIntervalPVar_riemannPhi_lt_top_iff_riemannR`: Theorem 1.1 (`\label{phi-r-relationTeo}`,
  Eq. `(1.6)`) stated directly in terms of the oscillation $p$-variation `(1.2)` for `1 ≤ p`.
- `disjointIntervalPVar_riemannPhi_eq_pVariationSeminorm`,
  `disjointIntervalPVar_riemannR_eq_pVariationSeminorm`: exact agreement of `(1.2)` with
  `pVariationSeminorm` for `riemannPhi` and `riemannR`.
- `not_hasFinitePVariationOn_riemannR_of_lt_four_thirds`,
  `hasFinitePVariationOn_riemannR_of_four_thirds_lt`, `riemannPhi_pVariation_dichotomy`,
  `riemannR_pVariation_dichotomy`, `hasFinitePVariationOn_riemannPhi_iff_of_ne_four_thirds`,
  `hasFinitePVariationOn_riemannR_iff_of_ne_four_thirds`: Theorem 1.2
  and its counterparts for Riemann's function `riemannR`, plus direct `eDisjointIntervalPVar`
  formulations (`eDisjointIntervalPVar_riemannPhi_eq_top_of_lt_four_thirds`,
  `eDisjointIntervalPVar_riemannPhi_lt_top_of_four_thirds_lt`,
  `eDisjointIntervalPVar_riemannR_eq_top_of_lt_four_thirds`,
  `eDisjointIntervalPVar_riemannR_lt_top_of_four_thirds_lt`).
- `criticalPVariationConjecture_iff_riemannR`,
  `hasFinitePVariationOn_riemannPhi_and_riemannR_of_le_of_critical`: equivalence of the open
  conjecture at `p = 4 / 3` between `riemannPhi` and `riemannR` and conditional consequences for
  `4 / 3 ≤ p`.
- `dimH_riemannR_image_Icc_le_one`, `one_le_riemannR_half`,
  `one_div_pi_le_dist_riemannPhi_half_zero`, `ePVariationOn_riemannR_pos`,
  `eDisjointIntervalPVar_riemannR_pos`, `ePVariationOn_riemannPhi_pos`,
  `eDisjointIntervalPVar_riemannPhi_pos`, `pVariationSeminorm_riemannR_pos`,
  `disjointIntervalPVar_riemannR_pos`, `pVariationSeminorm_riemannPhi_pos`,
  `disjointIntervalPVar_riemannPhi_pos`, `riemannPhi_and_riemannR_concrete_samples`: Hausdorff
  dimension bound for `riemannR` and concrete non-vacuity checks confirming non-degeneracy of
  `riemannR` and `riemannPhi` on `[0, 2]`.

## Source correspondence

Corresponds to `main__6_.tex`, Abstract and Section 1:
- Theorem 1.1 (`\label{phi-r-relationTeo}`, Eq. `(1.6)`):
  `hasFinitePVariationOn_riemannPhi_iff_riemannR` (`ConjugateVariation`) and
  `eDisjointIntervalPVar_riemannPhi_lt_top_iff_riemannR`.
- Theorem 1.2 (`\label{simpleResult}`, items (a)–(b) and Abstract):
  `not_hasFinitePVariationOn_riemannPhi_of_lt_four_thirds` (`HardyOscillation`),
  `hasFinitePVariationOn_riemannPhi_of_four_thirds_lt` (`IntegralSmoothness`),
  `riemannPhi_pVariation_dichotomy`, `riemannR_pVariation_dichotomy`.
- Critical-exponent conjecture (`p = 4 / 3`): `CriticalPVariationConjecture` (`Defs`),
  `criticalPVariationConjecture_iff_riemannR`.
- Eceizabarrena upper bound Eq. `(1.8)`: `dimH_riemannPhi_image_Icc_le`
  (`IntegralSmoothness`).

## Formalization Notes

None for the headline statements in this module; see `README.md#formalization-notes` for
statement discrepancies in auxiliary Section 2 invariance claims and the Section 3 `liminf > 0`
citation.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_21146

/-! ### Direct oscillation-variation formulations of Theorem 1.1 -/

section TheoremOnePointOne

/-- Equivalence of finite disjoint-interval oscillation $p$-variation on `[0, 2]` between
`riemannPhi` and `riemannR` for `1 ≤ p` (expressed via `≠ ⊤`). -/
theorem eDisjointIntervalPVar_riemannPhi_ne_top_iff_riemannR {p : ℝ} (hp : 1 ≤ p) :
    eDisjointIntervalPVar p riemannPhi 0 2 ≠ ⊤ ↔ eDisjointIntervalPVar p riemannR 0 2 ≠ ⊤ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [eDisjointIntervalPVar_ne_top_iff_hasFinitePVariationOn hp0,
    eDisjointIntervalPVar_ne_top_iff_hasFinitePVariationOn hp0]
  exact hasFinitePVariationOn_riemannPhi_iff_riemannR hp

/-- Equivalence of finite disjoint-interval oscillation $p$-variation on `[0, 2]` between
`riemannPhi` and `riemannR` for `1 ≤ p` (expressed via `< ⊤`). -/
theorem eDisjointIntervalPVar_riemannPhi_lt_top_iff_riemannR {p : ℝ} (hp : 1 ≤ p) :
    eDisjointIntervalPVar p riemannPhi 0 2 < ⊤ ↔ eDisjointIntervalPVar p riemannR 0 2 < ⊤ := by
  simp only [lt_top_iff_ne_top]
  exact eDisjointIntervalPVar_riemannPhi_ne_top_iff_riemannR hp

/-- For every `0 < p`, the real disjoint-interval oscillation $p$-variation of `riemannPhi` on
`[0, 2]` coincides with `pVariationSeminorm p riemannPhi (Set.Icc 0 2)`. -/
theorem disjointIntervalPVar_riemannPhi_eq_pVariationSeminorm {p : ℝ} (hp : 0 < p) :
    disjointIntervalPVar p riemannPhi 0 2 = pVariationSeminorm p riemannPhi (Set.Icc 0 2) :=
  disjointIntervalPVar_eq_pVariationSeminorm_of_continuousOn hp continuous_riemannPhi.continuousOn

/-- For every `0 < p`, the real disjoint-interval oscillation $p$-variation of `riemannR` on
`[0, 2]` coincides with `pVariationSeminorm p riemannR (Set.Icc 0 2)`. -/
theorem disjointIntervalPVar_riemannR_eq_pVariationSeminorm {p : ℝ} (hp : 0 < p) :
    disjointIntervalPVar p riemannR 0 2 = pVariationSeminorm p riemannR (Set.Icc 0 2) :=
  disjointIntervalPVar_eq_pVariationSeminorm_of_continuousOn hp continuous_riemannR.continuousOn

end TheoremOnePointOne

/-! ### Non-critical variation dichotomy for `riemannPhi` and `riemannR` -/

section TheoremOnePointTwo

/-- For `0 < p < 4 / 3`, Riemann's function `riemannR` does not have finite $p$-variation on
`[0, 2]`. -/
theorem not_hasFinitePVariationOn_riemannR_of_lt_four_thirds {p : ℝ} (hp0 : 0 < p)
    (hp : p < 4 / 3) : ¬ HasFinitePVariationOn p riemannR (Set.Icc 0 2) := by
  rcases le_or_gt 1 p with hp1 | hp1
  · rw [← hasFinitePVariationOn_riemannPhi_iff_riemannR hp1]
    exact not_hasFinitePVariationOn_riemannPhi_of_lt_four_thirds hp0 hp
  · intro hR
    exact not_hasFinitePVariationOn_one_riemannR (hR.of_le hp0 hp1.le)

/-- For `4 / 3 < p`, Riemann's function `riemannR` has finite $p$-variation on `[0, 2]`. -/
theorem hasFinitePVariationOn_riemannR_of_four_thirds_lt {p : ℝ} (hp : 4 / 3 < p) :
    HasFinitePVariationOn p riemannR (Set.Icc 0 2) :=
  (hasFinitePVariationOn_riemannPhi_iff_riemannR (by linarith)).mp
    (hasFinitePVariationOn_riemannPhi_of_four_thirds_lt hp)

/-- Non-critical $p$-variation dichotomy for `riemannPhi`: infinite $p$-variation on `[0, 2]`
for `0 < p < 4 / 3` and finite $p$-variation on `[0, 2]` for `4 / 3 < p`. -/
theorem riemannPhi_pVariation_dichotomy :
    (∀ {p : ℝ}, 0 < p → p < 4 / 3 → ¬ HasFinitePVariationOn p riemannPhi (Set.Icc 0 2)) ∧
      (∀ {p : ℝ}, 4 / 3 < p → HasFinitePVariationOn p riemannPhi (Set.Icc 0 2)) :=
  ⟨fun hp0 hp ↦ not_hasFinitePVariationOn_riemannPhi_of_lt_four_thirds hp0 hp,
    fun hp ↦ hasFinitePVariationOn_riemannPhi_of_four_thirds_lt hp⟩

/-- Non-critical $p$-variation dichotomy for `riemannR`: infinite $p$-variation on `[0, 2]` for
`0 < p < 4 / 3` and finite $p$-variation on `[0, 2]` for `4 / 3 < p`. -/
theorem riemannR_pVariation_dichotomy :
    (∀ {p : ℝ}, 0 < p → p < 4 / 3 → ¬ HasFinitePVariationOn p riemannR (Set.Icc 0 2)) ∧
      (∀ {p : ℝ}, 4 / 3 < p → HasFinitePVariationOn p riemannR (Set.Icc 0 2)) :=
  ⟨fun hp0 hp ↦ not_hasFinitePVariationOn_riemannR_of_lt_four_thirds hp0 hp,
    fun hp ↦ hasFinitePVariationOn_riemannR_of_four_thirds_lt hp⟩

/-- Non-critical equivalence for `riemannPhi`: for `0 < p` and `p ≠ 4 / 3`,
`HasFinitePVariationOn p riemannPhi (Set.Icc 0 2) ↔ 4 / 3 < p`. -/
theorem hasFinitePVariationOn_riemannPhi_iff_of_ne_four_thirds {p : ℝ} (hp0 : 0 < p)
    (hne : p ≠ 4 / 3) :
    HasFinitePVariationOn p riemannPhi (Set.Icc 0 2) ↔ 4 / 3 < p := by
  refine ⟨fun hfin ↦ ?_, hasFinitePVariationOn_riemannPhi_of_four_thirds_lt⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd hfin (not_hasFinitePVariationOn_riemannPhi_of_lt_four_thirds hp0 hlt)
  · exact hgt

/-- Non-critical equivalence for `riemannR`: for `0 < p` and `p ≠ 4 / 3`,
`HasFinitePVariationOn p riemannR (Set.Icc 0 2) ↔ 4 / 3 < p`. -/
theorem hasFinitePVariationOn_riemannR_iff_of_ne_four_thirds {p : ℝ} (hp0 : 0 < p)
    (hne : p ≠ 4 / 3) :
    HasFinitePVariationOn p riemannR (Set.Icc 0 2) ↔ 4 / 3 < p := by
  refine ⟨fun hfin ↦ ?_, hasFinitePVariationOn_riemannR_of_four_thirds_lt⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd hfin (not_hasFinitePVariationOn_riemannR_of_lt_four_thirds hp0 hlt)
  · exact hgt

/-- Infinite disjoint-interval oscillation $p$-variation of `riemannPhi` on `[0, 2]` for
`0 < p < 4 / 3`. -/
theorem eDisjointIntervalPVar_riemannPhi_eq_top_of_lt_four_thirds {p : ℝ} (hp0 : 0 < p)
    (hp : p < 4 / 3) : eDisjointIntervalPVar p riemannPhi 0 2 = ⊤ := by
  by_contra hne
  exact not_hasFinitePVariationOn_riemannPhi_of_lt_four_thirds hp0 hp
    ((eDisjointIntervalPVar_ne_top_iff_hasFinitePVariationOn hp0 riemannPhi 0 2).mp hne)

/-- Finite disjoint-interval oscillation $p$-variation of `riemannPhi` on `[0, 2]` for
`4 / 3 < p`. -/
theorem eDisjointIntervalPVar_riemannPhi_lt_top_of_four_thirds_lt {p : ℝ} (hp : 4 / 3 < p) :
    eDisjointIntervalPVar p riemannPhi 0 2 < ⊤ := by
  rw [lt_top_iff_ne_top, eDisjointIntervalPVar_ne_top_iff_hasFinitePVariationOn (by linarith)]
  exact hasFinitePVariationOn_riemannPhi_of_four_thirds_lt hp

/-- Infinite disjoint-interval oscillation $p$-variation of `riemannR` on `[0, 2]` for
`0 < p < 4 / 3`. -/
theorem eDisjointIntervalPVar_riemannR_eq_top_of_lt_four_thirds {p : ℝ} (hp0 : 0 < p)
    (hp : p < 4 / 3) : eDisjointIntervalPVar p riemannR 0 2 = ⊤ := by
  by_contra hne
  exact not_hasFinitePVariationOn_riemannR_of_lt_four_thirds hp0 hp
    ((eDisjointIntervalPVar_ne_top_iff_hasFinitePVariationOn hp0 riemannR 0 2).mp hne)

/-- Finite disjoint-interval oscillation $p$-variation of `riemannR` on `[0, 2]` for
`4 / 3 < p`. -/
theorem eDisjointIntervalPVar_riemannR_lt_top_of_four_thirds_lt {p : ℝ} (hp : 4 / 3 < p) :
    eDisjointIntervalPVar p riemannR 0 2 < ⊤ := by
  rw [lt_top_iff_ne_top, eDisjointIntervalPVar_ne_top_iff_hasFinitePVariationOn (by linarith)]
  exact hasFinitePVariationOn_riemannR_of_four_thirds_lt hp

end TheoremOnePointTwo

/-! ### Critical-exponent conjecture equivalence and Hausdorff dimension bound for `riemannR` -/

section CriticalAndDimension

/-- At the critical exponent `p = 4 / 3`, `CriticalPVariationConjecture` is equivalent to
`HasFinitePVariationOn (4 / 3) riemannR (Set.Icc 0 2)`. -/
theorem criticalPVariationConjecture_iff_riemannR :
    CriticalPVariationConjecture ↔ HasFinitePVariationOn (4 / 3) riemannR (Set.Icc 0 2) := by
  rw [criticalPVariationConjecture_iff]
  exact hasFinitePVariationOn_riemannPhi_iff_riemannR (by norm_num)

/-- Under the open conjecture `CriticalPVariationConjecture`, both `riemannPhi` and `riemannR`
have finite $p$-variation on `[0, 2]` for every `4 / 3 ≤ p`. -/
theorem hasFinitePVariationOn_riemannPhi_and_riemannR_of_le_of_critical
    (hconj : CriticalPVariationConjecture) {p : ℝ} (hp : 4 / 3 ≤ p) :
    HasFinitePVariationOn p riemannPhi (Set.Icc 0 2) ∧
      HasFinitePVariationOn p riemannR (Set.Icc 0 2) := by
  have hphi43 : HasFinitePVariationOn (4 / 3) riemannPhi (Set.Icc 0 2) :=
    criticalPVariationConjecture_iff.mp hconj
  have hphi : HasFinitePVariationOn p riemannPhi (Set.Icc 0 2) :=
    hphi43.of_le (by norm_num) hp
  exact ⟨hphi, (hasFinitePVariationOn_riemannPhi_iff_riemannR (by linarith)).mp hphi⟩

/-- The Hausdorff dimension of the real image `riemannR '' Set.Icc 0 2` is at most `1`. -/
theorem dimH_riemannR_image_Icc_le_one : dimH (riemannR '' Set.Icc 0 2) ≤ 1 := by
  calc dimH (riemannR '' Set.Icc 0 2)
      ≤ dimH (Set.univ : Set ℝ) := dimH_mono (Set.subset_univ _)
    _ = Module.finrank ℝ ℝ := Real.dimH_univ_eq_finrank ℝ
    _ = 1 := by simp

end CriticalAndDimension

/-! ### Non-vacuity and concrete evaluation witnesses on `[0, 2]` -/

section Witnesses

/-- Exact evaluation witness at `x = 1 / 2`: `1 ≤ riemannR (1 / 2)`, showing `riemannR` is
genuinely non-constant on `[0, 2]`. -/
theorem one_le_riemannR_half : 1 ≤ riemannR (1 / 2) := by
  have hdiff := riemannR_add_half_sub_sub_half 0
  rw [zero_add, zero_sub, riemannR_neg, sub_neg_eq_add, ← two_mul] at hdiff
  have hcos : ∀ k : ℕ,
      Real.cos (Real.pi * ((2 * k + 1 : ℝ) ^ 2) * 0) / ((2 * k + 1 : ℝ) ^ 2) =
        1 / ((2 * k + 1 : ℝ) ^ 2) := fun k ↦ by simp
  simp_rw [hcos] at hdiff
  have hhalf : riemannR (1 / 2) = ∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℝ) ^ 2) :=
    mul_left_cancel₀ two_ne_zero hdiff
  have hs_nat : Summable fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 2) := by
    have h2 : Summable fun k : ℕ ↦ ((k : ℝ) ^ (2 : ℕ))⁻¹ :=
      Real.summable_nat_pow_inv.mpr one_lt_two
    simpa only [Nat.cast_add, Nat.cast_one, one_div] using (summable_nat_add_iff 1).mpr h2
  have hs_odd : Summable fun k : ℕ ↦ (1 : ℝ) / ((2 * k + 1 : ℝ) ^ 2) := by
    refine hs_nat.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hle := hs_odd.le_tsum (0 : ℕ) fun _ _ ↦ by positivity
  simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, div_one] at hle
  rwa [hhalf]

/-- Non-degeneracy witness for `riemannPhi` on `[0, 2]`:
`1 / Real.pi ≤ dist (riemannPhi (1 / 2)) (riemannPhi 0)`. -/
theorem one_div_pi_le_dist_riemannPhi_half_zero :
    1 / Real.pi ≤ dist (riemannPhi (1 / 2)) (riemannPhi 0) := by
  have hre : ((Real.pi : ℂ) * (riemannPhi (1 / 2) - riemannPhi 0)).re = riemannR (1 / 2) := by
    rw [mul_sub, Complex.sub_re, re_pi_mul_riemannPhi, re_pi_mul_riemannPhi, riemannR_zero,
      sub_zero]
  have hnorm_pi : Real.pi * dist (riemannPhi (1 / 2)) (riemannPhi 0) =
      ‖(Real.pi : ℂ) * (riemannPhi (1 / 2) - riemannPhi 0)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg, Complex.dist_eq]
  have hle : 1 ≤ Real.pi * dist (riemannPhi (1 / 2)) (riemannPhi 0) := by
    calc (1 : ℝ) ≤ riemannR (1 / 2) := one_le_riemannR_half
      _ ≤ |riemannR (1 / 2)| := le_abs_self _
      _ = |((Real.pi : ℂ) * (riemannPhi (1 / 2) - riemannPhi 0)).re| := by rw [hre]
      _ ≤ ‖(Real.pi : ℂ) * (riemannPhi (1 / 2) - riemannPhi 0)‖ := Complex.abs_re_le_norm _
      _ = Real.pi * dist (riemannPhi (1 / 2)) (riemannPhi 0) := hnorm_pi.symm
  rw [div_le_iff₀ Real.pi_pos]
  linarith

/-- For every `p > 0`, `riemannR` has strictly positive extended $p$-variation
(`1 ≤ ePVariationOn p riemannR (Set.Icc 0 2)`). -/
theorem ePVariationOn_riemannR_pos {p : ℝ} (hp : 0 < p) :
    0 < ePVariationOn p riemannR (Set.Icc 0 2) := by
  have hdist1 : (1 : ℝ≥0∞) ≤ edist (riemannR (1 / 2)) (riemannR 0) := by
    rw [edist_dist, Real.dist_eq, riemannR_zero, sub_zero,
      abs_of_nonneg (zero_le_one.trans one_le_riemannR_half)]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal one_le_riemannR_half
  have hpow : (1 : ℝ≥0∞) ≤ edist (riemannR (1 / 2)) (riemannR 0) ^ p := by
    simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow hdist1 hp.le
  exact zero_lt_one.trans_le <| hpow.trans <|
    edist_rpow_le_ePVariationOn (show (1 / 2 : ℝ) ∈ Set.Icc 0 2 by norm_num)
      (show (0 : ℝ) ∈ Set.Icc 0 2 by norm_num)

/-- For every `p > 0`, `riemannR` has strictly positive extended disjoint-interval oscillation
$p$-variation on `[0, 2]`. -/
theorem eDisjointIntervalPVar_riemannR_pos {p : ℝ} (hp : 0 < p) :
    0 < eDisjointIntervalPVar p riemannR 0 2 := by
  rw [eDisjointIntervalPVar_eq_ePVariationOn_of_continuousOn hp continuous_riemannR.continuousOn]
  exact ePVariationOn_riemannR_pos hp

/-- For every `p > 0`, `riemannPhi` has strictly positive extended $p$-variation on `[0, 2]`. -/
theorem ePVariationOn_riemannPhi_pos {p : ℝ} (hp : 0 < p) :
    0 < ePVariationOn p riemannPhi (Set.Icc 0 2) := by
  have hpi_pos : 0 < 1 / Real.pi := one_div_pos.mpr Real.pi_pos
  have hdist : ENNReal.ofReal (1 / Real.pi) ≤ edist (riemannPhi (1 / 2)) (riemannPhi 0) := by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal one_div_pi_le_dist_riemannPhi_half_zero
  have hpow : ENNReal.ofReal ((1 / Real.pi) ^ p) ≤
      edist (riemannPhi (1 / 2)) (riemannPhi 0) ^ p := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hpi_pos.le hp.le]
    exact ENNReal.rpow_le_rpow hdist hp.le
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / Real.pi) ^ p) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hpi_pos p)
  exact hpos.trans_le <| hpow.trans <|
    edist_rpow_le_ePVariationOn (show (1 / 2 : ℝ) ∈ Set.Icc 0 2 by norm_num)
      (show (0 : ℝ) ∈ Set.Icc 0 2 by norm_num)

/-- For every `p > 0`, `riemannPhi` has strictly positive extended disjoint-interval oscillation
$p$-variation on `[0, 2]`. -/
theorem eDisjointIntervalPVar_riemannPhi_pos {p : ℝ} (hp : 0 < p) :
    0 < eDisjointIntervalPVar p riemannPhi 0 2 := by
  rw [eDisjointIntervalPVar_eq_ePVariationOn_of_continuousOn hp continuous_riemannPhi.continuousOn]
  exact ePVariationOn_riemannPhi_pos hp

/-- In the finite-variation regime `4 / 3 < p`, `riemannR` has strictly positive real
`pVariationSeminorm` on `[0, 2]`. -/
theorem pVariationSeminorm_riemannR_pos {p : ℝ} (hp : 4 / 3 < p) :
    0 < pVariationSeminorm p riemannR (Set.Icc 0 2) := by
  have hp0 : 0 < p := by linarith
  have hfin := hasFinitePVariationOn_riemannR_of_four_thirds_lt hp
  have hdist := hfin.dist_le_pVariationSeminorm hp0
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 2 by norm_num) (show (0 : ℝ) ∈ Set.Icc 0 2 by norm_num)
  rw [Real.dist_eq, riemannR_zero, sub_zero,
    abs_of_nonneg (zero_le_one.trans one_le_riemannR_half)] at hdist
  exact zero_lt_one.trans_le (one_le_riemannR_half.trans hdist)

/-- In the finite-variation regime `4 / 3 < p`, `riemannR` has strictly positive real
`disjointIntervalPVar` on `[0, 2]`. -/
theorem disjointIntervalPVar_riemannR_pos {p : ℝ} (hp : 4 / 3 < p) :
    0 < disjointIntervalPVar p riemannR 0 2 := by
  rw [disjointIntervalPVar_riemannR_eq_pVariationSeminorm (by linarith)]
  exact pVariationSeminorm_riemannR_pos hp

/-- In the finite-variation regime `4 / 3 < p`, `riemannPhi` has strictly positive real
`pVariationSeminorm` on `[0, 2]`. -/
theorem pVariationSeminorm_riemannPhi_pos {p : ℝ} (hp : 4 / 3 < p) :
    0 < pVariationSeminorm p riemannPhi (Set.Icc 0 2) := by
  have hp0 : 0 < p := by linarith
  have hfin := hasFinitePVariationOn_riemannPhi_of_four_thirds_lt hp
  have hdist := hfin.dist_le_pVariationSeminorm hp0
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 2 by norm_num) (show (0 : ℝ) ∈ Set.Icc 0 2 by norm_num)
  exact (one_div_pos.mpr Real.pi_pos).trans_le (one_div_pi_le_dist_riemannPhi_half_zero.trans hdist)

/-- In the finite-variation regime `4 / 3 < p`, `riemannPhi` has strictly positive real
`disjointIntervalPVar` on `[0, 2]`. -/
theorem disjointIntervalPVar_riemannPhi_pos {p : ℝ} (hp : 4 / 3 < p) :
    0 < disjointIntervalPVar p riemannPhi 0 2 := by
  rw [disjointIntervalPVar_riemannPhi_eq_pVariationSeminorm (by linarith)]
  exact pVariationSeminorm_riemannPhi_pos hp

/-- Concrete sample checks across all exponent regimes (`1`, `5 / 4`, `3 / 2`, `2`) confirming
joint non-vacuity and non-degeneracy of the `riemannPhi` and `riemannR` results. -/
theorem riemannPhi_and_riemannR_concrete_samples :
    HasFinitePVariationOn (3 / 2 : ℝ) riemannPhi (Set.Icc 0 2) ∧
      HasFinitePVariationOn (3 / 2 : ℝ) riemannR (Set.Icc 0 2) ∧
      HasFinitePVariationOn 2 riemannR (Set.Icc 0 2) ∧
      ¬ HasFinitePVariationOn (5 / 4 : ℝ) riemannPhi (Set.Icc 0 2) ∧
      ¬ HasFinitePVariationOn (5 / 4 : ℝ) riemannR (Set.Icc 0 2) ∧
      ¬ HasFinitePVariationOn 1 riemannPhi (Set.Icc 0 2) ∧
      ¬ HasFinitePVariationOn 1 riemannR (Set.Icc 0 2) ∧
      0 < disjointIntervalPVar 2 riemannPhi 0 2 ∧
      0 < disjointIntervalPVar 2 riemannR 0 2 := by
  refine ⟨hasFinitePVariationOn_riemannPhi_of_four_thirds_lt (by norm_num),
    hasFinitePVariationOn_riemannR_of_four_thirds_lt (by norm_num),
    hasFinitePVariationOn_riemannR_of_four_thirds_lt (by norm_num),
    not_hasFinitePVariationOn_riemannPhi_of_lt_four_thirds (by norm_num) (by norm_num),
    not_hasFinitePVariationOn_riemannR_of_lt_four_thirds (by norm_num) (by norm_num),
    not_hasFinitePVariationOn_one_riemannPhi,
    not_hasFinitePVariationOn_one_riemannR,
    disjointIntervalPVar_riemannPhi_pos (by norm_num),
    disjointIntervalPVar_riemannR_pos (by norm_num)⟩

end Witnesses

end Papers.arxiv_2608_21146
