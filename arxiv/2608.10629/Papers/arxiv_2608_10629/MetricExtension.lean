module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitesh Kumar, Kamal Lochan Patra, "Spectral
   gap of the normalized distance Laplacian", arXiv:2608.10629,
   https://arxiv.org/abs/2608.10629. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.MetricLaplacian
public import PaperLib.Combinatorics.DistanceSpectrum.NormalizedLaplacian
import PaperLib.Analysis.Matrix.Interlacing
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectral Gap of the Normalized Distance Laplacian on Finite Metric Spaces

This module formalizes the finite metric space extension of the spectral gap lower bound for the
normalized distance Laplacian, together with sharpness benchmarks and the specialization back to
connected finite simple graphs via their shortest-path metric, all under standard Lean axioms.

## Main declarations

- **Metric quadratic-form inequality**:
  `four_mul_minSepDist_mul_le_sub_three_distMatrix_of_ne_zero`,
  `four_mul_minSepDist_mul_le_sub_three_distMatrix`.
- **Finite metric space spectral gap lower bound**:
  `le_metric_normDistLapEigenvalue_one`, `metric_spectral_gap_lower_bound`,
  `two_div_three_lt_metric_normDistLapSpectralGap`.
- **Sharpness and concrete benchmarks**:
  `metric_spectral_gap_eq_bound_of_card_eq_two`,
  `ten_div_nine_le_metric_normDistLapSpectralGap_collinearThreeSet`.
- **Graph-metric bridge**:
  `GraphMetric`, `transmission_graphMetric`, `maxTransmission_graphMetric`,
  `minSepDist_graphMetric`, `normDistLapMatrix_graphMetric`,
  `normDistLapEigenvalue_graphMetric`, `normDistLapSpectralGap_graphMetric`,
  `le_normDistLapEigenvalue_one_of_metric`.
-/

public section

namespace Papers.arxiv_2608_10629

open Matrix

/-! ### 1. Metric Quadratic-Form Inequality -/

section MetricQuadraticInequality

variable {X : Type*} [Fintype X]

private lemma dotProduct_distMatrix_comm [PseudoMetricSpace X] (f g : X → ℝ) :
    dotProduct g (Metric.distMatrix X *ᵥ f) = dotProduct f (Metric.distMatrix X *ᵥ g) := by
  calc dotProduct g (Metric.distMatrix X *ᵥ f)
      = dotProduct (g ᵥ* Metric.distMatrix X) f := Matrix.dotProduct_mulVec g _ f
    _ = dotProduct (Metric.distMatrix X *ᵥ g) f := by
        rw [← Matrix.mulVec_transpose]
        have hsymm : (Metric.distMatrix X)ᵀ = Metric.distMatrix X := by
          ext u v
          simp only [Matrix.transpose_apply, Metric.distMatrix_apply]
          exact dist_comm v u
        rw [hsymm]
    _ = dotProduct f (Metric.distMatrix X *ᵥ g) := dotProduct_comm _ _

private lemma dotProduct_distMatrix_eq_sum [PseudoMetricSpace X] (f g : X → ℝ) :
    dotProduct f (Metric.distMatrix X *ᵥ g) = ∑ u : X, ∑ v : X, f u * (dist u v * g v) := by
  simp only [dotProduct, Matrix.mulVec, Metric.distMatrix_apply, Finset.mul_sum]

private lemma metric_quad_decomposition [DecidableEq X] [PseudoMetricSpace X] (y : X → ℝ) :
    let p : X → ℝ := fun u ↦ max (y u) 0
    let q : X → ℝ := fun u ↦ max (-y u) 0
    let a : X → ℝ := fun u ↦ |y u|
    dotProduct y (Metric.transmissionMatrix X *ᵥ y) - 3 * dotProduct y (Metric.distMatrix X *ᵥ y) =
      dotProduct a (Metric.distLapMatrix X *ᵥ a) +
        2 * (2 * dotProduct p (Metric.distMatrix X *ᵥ q) -
          dotProduct p (Metric.distMatrix X *ᵥ p)) +
        2 * (2 * dotProduct p (Metric.distMatrix X *ᵥ q) -
          dotProduct q (Metric.distMatrix X *ᵥ q)) := by
  intro p q a
  have hy : y = p - q := by
    funext u
    simp only [Pi.sub_apply, p, q]
    rcases le_total (y u) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have ha : a = p + q := by
    funext u
    simp only [Pi.add_apply, p, q, a]
    rcases le_total (y u) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]; ring
  have hcomm : dotProduct q (Metric.distMatrix X *ᵥ p) =
      dotProduct p (Metric.distMatrix X *ᵥ q) := dotProduct_distMatrix_comm p q
  have hyD : dotProduct y (Metric.distMatrix X *ᵥ y) =
      dotProduct p (Metric.distMatrix X *ᵥ p) + dotProduct q (Metric.distMatrix X *ᵥ q) -
        2 * dotProduct p (Metric.distMatrix X *ᵥ q) := by
    rw [hy, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hcomm]
    ring
  have haD : dotProduct a (Metric.distMatrix X *ᵥ a) =
      dotProduct p (Metric.distMatrix X *ᵥ p) + dotProduct q (Metric.distMatrix X *ᵥ q) +
        2 * dotProduct p (Metric.distMatrix X *ᵥ q) := by
    rw [ha, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hcomm]
    ring
  have hyT : dotProduct y (Metric.transmissionMatrix X *ᵥ y) =
      dotProduct a (Metric.transmissionMatrix X *ᵥ a) := by
    simp only [dotProduct, Metric.transmissionMatrix_mulVec_apply, a]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsq : |y u| * |y u| = y u * y u := by rw [← sq, sq_abs, sq]
    linear_combination Metric.transmission X u * (-hsq)
  have haL : dotProduct a (Metric.distLapMatrix X *ᵥ a) =
      dotProduct a (Metric.transmissionMatrix X *ᵥ a) -
        dotProduct a (Metric.distMatrix X *ᵥ a) := by
    rw [Metric.distLapMatrix_def, Matrix.sub_mulVec, dotProduct_sub]
  linarith

private lemma metric_scaled_excess_eq [DecidableEq X] [PseudoMetricSpace X]
    {f g : X → ℝ} {s : ℝ} (hfs : ∑ u : X, f u = s) (hgs : ∑ v : X, g v = s) :
    s * (2 * dotProduct f (Metric.distMatrix X *ᵥ g) - dotProduct f (Metric.distMatrix X *ᵥ f) -
        2 * Metric.minSepDist X * dotProduct f f) =
      2 * ∑ u : X, ∑ v : X, f u ^ 2 * g v * (dist u v - Metric.minSepDist X) +
        ∑ u : X, ∑ w ∈ Finset.univ.erase u, ∑ v : X,
          f u * f w * g v * (dist u v + dist v w - dist u w) := by
  have h1 : s * dotProduct f (Metric.distMatrix X *ᵥ g) =
      ∑ u : X, ∑ w : X, ∑ v : X, f u * f w * g v * dist u v := by
    rw [← hfs, dotProduct_distMatrix_eq_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦
      Finset.sum_congr rfl fun v _ ↦ by ring
  have h2 : s * dotProduct f (Metric.distMatrix X *ᵥ g) =
      ∑ u : X, ∑ w : X, ∑ v : X, f u * f w * g v * dist v w := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦
      Finset.sum_congr rfl fun v _ ↦ by rw [dist_comm]; ring
  have h3 : s * dotProduct f (Metric.distMatrix X *ᵥ f) =
      ∑ u : X, ∑ w : X, ∑ v : X, f u * f w * g v * dist u w := by
    rw [← hgs, dotProduct_distMatrix_eq_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  have htriple : s * (2 * dotProduct f (Metric.distMatrix X *ᵥ g) -
        dotProduct f (Metric.distMatrix X *ᵥ f)) =
      ∑ u : X, ∑ w : X, ∑ v : X,
        f u * f w * g v * (dist u v + dist v w - dist u w) := by
    have hsplit : s * (2 * dotProduct f (Metric.distMatrix X *ᵥ g) -
          dotProduct f (Metric.distMatrix X *ᵥ f)) =
        s * dotProduct f (Metric.distMatrix X *ᵥ g) +
          s * dotProduct f (Metric.distMatrix X *ᵥ g) -
          s * dotProduct f (Metric.distMatrix X *ᵥ f) := by ring
    rw [hsplit]
    conv_lhs =>
      arg 1; arg 1; rw [h1]
    conv_lhs =>
      arg 1; arg 2; rw [h2]
    rw [h3]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦
      Finset.sum_congr rfl fun v _ ↦ by ring
  have hdiag : ∑ u : X, ∑ w : X, ∑ v : X,
        f u * f w * g v * (dist u v + dist v w - dist u w) =
      2 * ∑ u : X, ∑ v : X, f u ^ 2 * g v * dist u v +
        ∑ u : X, ∑ w ∈ Finset.univ.erase u, ∑ v : X,
          f u * f w * g v * (dist u v + dist v w - dist u w) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [dist_self, dist_comm v u]
    ring
  have hnorm : s * (2 * Metric.minSepDist X * dotProduct f f) =
      2 * ∑ u : X, ∑ v : X, f u ^ 2 * g v * Metric.minSepDist X := by
    rw [← hgs, dotProduct, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  have hsub : 2 * ∑ u : X, ∑ v : X, f u ^ 2 * g v * dist u v -
        2 * ∑ u : X, ∑ v : X, f u ^ 2 * g v * Metric.minSepDist X =
      2 * ∑ u : X, ∑ v : X, f u ^ 2 * g v * (dist u v - Metric.minSepDist X) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  calc s * (2 * dotProduct f (Metric.distMatrix X *ᵥ g) - dotProduct f (Metric.distMatrix X *ᵥ f) -
          2 * Metric.minSepDist X * dotProduct f f)
      = s * (2 * dotProduct f (Metric.distMatrix X *ᵥ g) -
          dotProduct f (Metric.distMatrix X *ᵥ f)) -
          s * (2 * Metric.minSepDist X * dotProduct f f) := by ring
    _ = (2 * ∑ u : X, ∑ v : X, f u ^ 2 * g v * dist u v +
          ∑ u : X, ∑ w ∈ Finset.univ.erase u, ∑ v : X,
            f u * f w * g v * (dist u v + dist v w - dist u w)) -
          2 * ∑ u : X, ∑ v : X, f u ^ 2 * g v * Metric.minSepDist X := by
          rw [htriple, hdiag, hnorm]
    _ = 2 * ∑ u : X, ∑ v : X, f u ^ 2 * g v * (dist u v - Metric.minSepDist X) +
          ∑ u : X, ∑ w ∈ Finset.univ.erase u, ∑ v : X,
            f u * f w * g v * (dist u v + dist v w - dist u w) := by
          linarith

private lemma metric_part_bound [PseudoMetricSpace X]
    {f g : X → ℝ} {s : ℝ} (hf : ∀ u, 0 ≤ f u) (hg : ∀ v, 0 ≤ g v) (hfg : ∀ u, f u * g u = 0)
    (hs : 0 < s) (hfs : ∑ u : X, f u = s) (hgs : ∑ v : X, g v = s) :
    2 * Metric.minSepDist X * dotProduct f f ≤
      2 * dotProduct f (Metric.distMatrix X *ᵥ g) - dotProduct f (Metric.distMatrix X *ᵥ f) := by
  classical
  have hexcess : 0 ≤ s * (2 * dotProduct f (Metric.distMatrix X *ᵥ g) -
      dotProduct f (Metric.distMatrix X *ᵥ f) - 2 * Metric.minSepDist X * dotProduct f f) := by
    rw [metric_scaled_excess_eq hfs hgs]
    refine add_nonneg ?_ ?_
    · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_)
      by_cases huv : u = v
      · subst huv
        have h0 : f u ^ 2 * g u = 0 := by rw [sq, mul_assoc, hfg u, mul_zero]
        rw [h0, zero_mul]
      · exact mul_nonneg (mul_nonneg (sq_nonneg _) (hg v))
          (sub_nonneg.mpr (Metric.minSepDist_le_dist huv))
    · refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
      exact mul_nonneg (mul_nonneg (mul_nonneg (hf u) (hf w)) (hg v))
        (sub_nonneg.mpr (dist_triangle u v w))
  have hdiff : 0 ≤ 2 * dotProduct f (Metric.distMatrix X *ᵥ g) -
      dotProduct f (Metric.distMatrix X *ᵥ f) - 2 * Metric.minSepDist X * dotProduct f f :=
    nonneg_of_mul_nonneg_right hexcess hs
  linarith

end MetricQuadraticInequality

section MetricQuadraticMain

/-- Quadratic-form lower bound comparing the transmission and distance matrices of a finite metric
space on any nonzero zero-sum vector. -/
theorem four_mul_minSepDist_mul_le_sub_three_distMatrix_of_ne_zero
    (X : Type*) [Fintype X] [DecidableEq X] [MetricSpace X]
    {y : X → ℝ} (hy0 : y ≠ 0) (hy : ∑ u : X, y u = 0) :
    4 * Metric.minSepDist X * dotProduct y y ≤
      dotProduct y (Metric.transmissionMatrix X *ᵥ y) -
        3 * dotProduct y (Metric.distMatrix X *ᵥ y) := by
  let p : X → ℝ := fun u ↦ max (y u) 0
  let q : X → ℝ := fun u ↦ max (-y u) 0
  let a : X → ℝ := fun u ↦ |y u|
  have hp : ∀ u, 0 ≤ p u := fun u ↦ le_max_right _ _
  have hq : ∀ u, 0 ≤ q u := fun u ↦ le_max_right _ _
  have hpq : ∀ u, p u * q u = 0 := fun u ↦ by
    simp only [p, q]
    rcases le_total (y u) 0 with h | h
    · rw [max_eq_right h, zero_mul]
    · rw [max_eq_right (neg_nonpos.mpr h), mul_zero]
  have hqp : ∀ u, q u * p u = 0 := fun u ↦ by rw [mul_comm, hpq u]
  have hsub : ∀ u, p u - q u = y u := fun u ↦ by
    simp only [p, q]
    rcases le_total (y u) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have hadd : ∀ u, p u + q u = a u := fun u ↦ by
    simp only [p, q, a]
    rcases le_total (y u) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]; ring
  set s := ∑ u : X, p u
  have hqs : ∑ v : X, q v = s := by
    have hdiff : ∑ u : X, p u - ∑ u : X, q u = 0 := by
      rw [← Finset.sum_sub_distrib]
      simpa only [hsub] using hy
    linarith
  have hs : 0 < s := by
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hy0
    have ha_pos : 0 < ∑ u : X, a u :=
      lt_of_lt_of_le (abs_pos.mpr hu₀)
        (Finset.single_le_sum (f := a) (fun u _ ↦ abs_nonneg (y u)) (Finset.mem_univ u₀))
    have hsum_add : ∑ u : X, a u = 2 * s := by
      calc ∑ u : X, a u = ∑ u : X, (p u + q u) := Finset.sum_congr rfl fun u _ ↦ (hadd u).symm
        _ = ∑ u : X, p u + ∑ u : X, q u := Finset.sum_add_distrib
        _ = 2 * s := by rw [hqs]; ring
    linarith
  have hp_bound := metric_part_bound hp hq hpq hs rfl hqs
  have hq_bound := metric_part_bound hq hp hqp hs hqs rfl
  rw [dotProduct_distMatrix_comm p q] at hq_bound
  have haL : 0 ≤ dotProduct a (Metric.distLapMatrix X *ᵥ a) :=
    Metric.dotProduct_distLapMatrix_mulVec_nonneg a
  have hdot : dotProduct p p + dotProduct q q = dotProduct y y := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← hsub u]
    linear_combination 2 * hpq u
  have hdecomp :
      dotProduct y (Metric.transmissionMatrix X *ᵥ y) -
          3 * dotProduct y (Metric.distMatrix X *ᵥ y) =
        dotProduct a (Metric.distLapMatrix X *ᵥ a) +
          2 * (2 * dotProduct p (Metric.distMatrix X *ᵥ q) -
            dotProduct p (Metric.distMatrix X *ᵥ p)) +
          2 * (2 * dotProduct p (Metric.distMatrix X *ᵥ q) -
            dotProduct q (Metric.distMatrix X *ᵥ q)) := metric_quad_decomposition y
  rw [← hdot]
  linarith

/-- Quadratic-form lower bound comparing the transmission and distance matrices of a finite metric
space on any zero-sum vector (including the zero vector). -/
theorem four_mul_minSepDist_mul_le_sub_three_distMatrix
    (X : Type*) [Fintype X] [DecidableEq X] [MetricSpace X]
    {y : X → ℝ} (hy : ∑ u : X, y u = 0) :
    4 * Metric.minSepDist X * dotProduct y y ≤
      dotProduct y (Metric.transmissionMatrix X *ᵥ y) -
        3 * dotProduct y (Metric.distMatrix X *ᵥ y) := by
  by_cases hy0 : y = 0
  · subst hy0
    simp
  · exact four_mul_minSepDist_mul_le_sub_three_distMatrix_of_ne_zero X hy0 hy

end MetricQuadraticMain

/-! ### 2. Finite Metric Space Spectral Gap Lower Bound -/

section MetricSpectralGapBound

private lemma dotProduct_sqrtTransmission_self {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (y : X → ℝ) :
    dotProduct (Metric.sqrtTransmissionMatrix X *ᵥ y) (Metric.sqrtTransmissionMatrix X *ᵥ y) =
      dotProduct y (Metric.transmissionMatrix X *ᵥ y) := by
  simp only [dotProduct, Metric.sqrtTransmissionMatrix_mulVec_apply,
    Metric.transmissionMatrix_mulVec_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hsq : Real.sqrt (Metric.transmission X u) * Real.sqrt (Metric.transmission X u) =
      Metric.transmission X u := Real.mul_self_sqrt (Metric.transmission_nonneg u)
  calc Real.sqrt (Metric.transmission X u) * y u * (Real.sqrt (Metric.transmission X u) * y u)
      = (Real.sqrt (Metric.transmission X u) * Real.sqrt (Metric.transmission X u)) *
          (y u * y u) := by ring
    _ = Metric.transmission X u * (y u * y u) := by rw [hsq]
    _ = y u * (Metric.transmission X u * y u) := by ring

private lemma dotProduct_transmissionMatrix_le {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (y : X → ℝ) :
    dotProduct y (Metric.transmissionMatrix X *ᵥ y) ≤
      Metric.maxTransmission X * dotProduct y y := by
  simp only [dotProduct, Metric.transmissionMatrix_mulVec_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hle : Metric.transmission X u ≤ Metric.maxTransmission X :=
    Metric.transmission_le_maxTransmission u
  have hsq : 0 ≤ y u * y u := mul_self_nonneg (y u)
  calc y u * (Metric.transmission X u * y u)
      = Metric.transmission X u * (y u * y u) := by ring
    _ ≤ Metric.maxTransmission X * (y u * y u) := mul_le_mul_of_nonneg_right hle hsq

private lemma dotProduct_transmissionMatrix_pos {X : Type*} [Fintype X] [DecidableEq X]
    [MetricSpace X] [Nontrivial X] {y : X → ℝ} (hy0 : y ≠ 0) :
    0 < dotProduct y (Metric.transmissionMatrix X *ᵥ y) := by
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hy0
  simp only [dotProduct, Metric.transmissionMatrix_mulVec_apply]
  have hterm : 0 < y u₀ * (Metric.transmission X u₀ * y u₀) := by
    have ht : 0 < Metric.transmission X u₀ := Metric.transmission_pos u₀
    have hsq : 0 < y u₀ * y u₀ := mul_self_pos.mpr hu₀
    nlinarith
  exact lt_of_lt_of_le hterm <| Finset.single_le_sum
    (f := fun u ↦ y u * (Metric.transmission X u * y u))
    (fun u _ ↦ by
      have ht : 0 ≤ Metric.transmission X u := Metric.transmission_nonneg u
      have hsq : 0 ≤ y u * y u := mul_self_nonneg (y u)
      nlinarith)
    (Finset.mem_univ u₀)

private lemma rayleighQuotient_metric_lower_bound {X : Type*} [Fintype X] [DecidableEq X]
    [MetricSpace X] [Nontrivial X] {y : X → ℝ} (hy0 : y ≠ 0) (hy : ∑ u : X, y u = 0) :
    2 / 3 + 4 * Metric.minSepDist X / (3 * Metric.maxTransmission X) ≤
      Matrix.rayleighQuotient (Metric.normDistLapMatrix X)
        (Metric.sqrtTransmissionMatrix X *ᵥ y) := by
  set t := dotProduct y (Metric.transmissionMatrix X *ᵥ y)
  set d := dotProduct y (Metric.distMatrix X *ᵥ y)
  set n2 := dotProduct y y
  have ht_pos : 0 < t := dotProduct_transmissionMatrix_pos hy0
  have hn2_pos : 0 < n2 := by
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hy0
    exact lt_of_lt_of_le (mul_self_pos.mpr hu₀) <|
      Finset.single_le_sum (f := fun u ↦ y u * y u) (fun u _ ↦ mul_self_nonneg (y u))
        (Finset.mem_univ u₀)
  have htmax_pos : 0 < Metric.maxTransmission X := Metric.maxTransmission_pos X
  have hdelta_nonneg : 0 ≤ Metric.minSepDist X := Metric.minSepDist_nonneg X
  have hquad : 4 * Metric.minSepDist X * n2 ≤ t - 3 * d :=
    four_mul_minSepDist_mul_le_sub_three_distMatrix_of_ne_zero X hy0 hy
  have ht_le : t ≤ Metric.maxTransmission X * n2 := dotProduct_transmissionMatrix_le y
  have hnum : dotProduct (Metric.sqrtTransmissionMatrix X *ᵥ y)
      (Metric.normDistLapMatrix X *ᵥ (Metric.sqrtTransmissionMatrix X *ᵥ y)) = t - d := by
    rw [Metric.dotProduct_normDistLapMatrix_mulVec_sqrtTransmission, Metric.distLapMatrix_def,
      Matrix.sub_mulVec, dotProduct_sub]
  have hden : dotProduct (Metric.sqrtTransmissionMatrix X *ᵥ y)
      (Metric.sqrtTransmissionMatrix X *ᵥ y) = t := dotProduct_sqrtTransmission_self y
  rw [Matrix.rayleighQuotient_def, hnum, hden]
  have hsplit : (t - d) / t = 2 / 3 + (t - 3 * d) / (3 * t) := by
    field_simp [ht_pos.ne']
    ring
  rw [hsplit]
  refine add_le_add le_rfl ?_
  have hstep1 : 4 * Metric.minSepDist X * n2 / (3 * t) ≤ (t - 3 * d) / (3 * t) :=
    div_le_div_of_nonneg_right hquad (by positivity)
  have hstep2 : 4 * Metric.minSepDist X / (3 * Metric.maxTransmission X) ≤
      4 * Metric.minSepDist X * n2 / (3 * t) := by
    have hEq : 4 * Metric.minSepDist X / (3 * Metric.maxTransmission X) =
        4 * Metric.minSepDist X * n2 / (3 * (Metric.maxTransmission X * n2)) := by
      field_simp [htmax_pos.ne', hn2_pos.ne']
    rw [hEq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left ht_le (by norm_num))
  exact hstep2.trans hstep1

/-- Lower bound for the second smallest eigenvalue of the normalized distance Laplacian on any
finite metric space with at least two points. -/
theorem le_metric_normDistLapEigenvalue_one (X : Type*) [Fintype X] [MetricSpace X]
    (hn : 2 ≤ Fintype.card X) :
    2 / 3 + 4 * Metric.minSepDist X / (3 * Metric.maxTransmission X) ≤
      Metric.normDistLapEigenvalue X ⟨1, hn⟩ := by
  classical
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp hn
  have hA := Metric.isHermitian_normDistLapMatrix X
  rw [Metric.normDistLapEigenvalue_def, hA.eigenvaluesInc_eq_maxMinFunctional ⟨1, hn⟩,
    Matrix.maxMinFunctional_def]
  set f : (X → ℝ) → ℝ := Matrix.rayleighQuotient (Metric.normDistLapMatrix X)
  let sumLin : (X → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ ∑ u : X, y u
      map_add' := fun y z ↦ Finset.sum_add_distrib
      map_smul' := fun r y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
  have hsum_surj : Function.Surjective sumLin := by
    intro r
    obtain ⟨u₀⟩ := (inferInstance : Nonempty X)
    refine ⟨Pi.single u₀ r, ?_⟩
    simp [sumLin]
  have hker_rank : Module.finrank ℝ (LinearMap.ker sumLin) = Fintype.card X - 1 := by
    have hnull := LinearMap.finrank_range_add_finrank_ker sumLin
    have hrange : LinearMap.range sumLin = ⊤ := LinearMap.range_eq_top.mpr hsum_surj
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi] at hnull
    omega
  let Tlin : (X → ℝ) →ₗ[ℝ] (X → ℝ) := Matrix.mulVecLin (Metric.sqrtTransmissionMatrix X)
  have hT_inj : Function.Injective Tlin := by
    intro y₁ y₂ hEq
    funext u
    have hu := congrFun hEq u
    simp only [Tlin, Matrix.mulVecLin_apply, Metric.sqrtTransmissionMatrix_mulVec_apply] at hu
    have hpos : 0 < Real.sqrt (Metric.transmission X u) :=
      Real.sqrt_pos.mpr (Metric.transmission_pos u)
    exact mul_left_cancel₀ hpos.ne' hu
  let U : Submodule ℝ (X → ℝ) := (LinearMap.ker sumLin).map Tlin
  have hU_rank : Module.finrank ℝ U = Fintype.card X - 1 := by
    rw [← (Submodule.equivMapOfInjective Tlin hT_inj (LinearMap.ker sumLin)).finrank_eq, hker_rank]
  have hbdd : BddAbove {r : ℝ | ∃ F : Submodule ℝ (X → ℝ),
      Module.finrank ℝ F = Fintype.card X - 1 ∧ Matrix.subspaceInfNonZero f F = r} := by
    refine ⟨2, ?_⟩
    rintro r ⟨F, hFrank, rfl⟩
    have hF_ne_bot : F ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hFrank
      omega
    obtain ⟨x, hxF, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF_ne_bot
    rw [Matrix.subspaceInfNonZero_def]
    refine (csInf_le (hA.bddBelow_rayleighQuotient F) ⟨x, hxF, hx0, rfl⟩).trans ?_
    exact (Matrix.rayleighQuotient_le_iff hx0).mpr
      (Metric.dotProduct_normDistLapMatrix_mulVec_le_two_mul x)
  refine le_trans ?_ (le_csSup hbdd ⟨U, hU_rank, rfl⟩)
  rw [Matrix.subspaceInfNonZero_def]
  have hU_ne_bot : U ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hU_rank
    omega
  obtain ⟨x₀, hx₀U, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne_bot
  refine le_csInf ⟨f x₀, x₀, hx₀U, hx₀0, rfl⟩ ?_
  rintro r ⟨x, hxU, hx0, rfl⟩
  obtain ⟨y, hyker, rfl⟩ := Submodule.mem_map.mp hxU
  have hy0 : y ≠ 0 := by
    intro h0
    apply hx0
    simp [h0]
  have hysum : ∑ u : X, y u = 0 := by simpa [sumLin] using LinearMap.mem_ker.mp hyker
  exact rayleighQuotient_metric_lower_bound hy0 hysum

/-- Spectral gap lower bound for the normalized distance Laplacian on any nontrivial finite metric
space. -/
theorem metric_spectral_gap_lower_bound (X : Type*) [Fintype X] [MetricSpace X] [Nontrivial X] :
    2 / 3 + 4 * Metric.minSepDist X / (3 * Metric.maxTransmission X) ≤
      Metric.normDistLapSpectralGap X := by
  have hn : 2 ≤ Fintype.card X := Fintype.one_lt_card_iff_nontrivial.mpr ‹_›
  rw [Metric.normDistLapSpectralGap_eq_eigenvalue_one hn]
  exact le_metric_normDistLapEigenvalue_one X hn

/-- Strict `2 / 3` spectral gap lower bound on any nontrivial finite metric space. -/
theorem two_div_three_lt_metric_normDistLapSpectralGap
    (X : Type*) [Fintype X] [MetricSpace X] [Nontrivial X] :
    (2 / 3 : ℝ) < Metric.normDistLapSpectralGap X := by
  have hpos : 0 < 4 * Metric.minSepDist X / (3 * Metric.maxTransmission X) :=
    div_pos (mul_pos (by norm_num) (Metric.minSepDist_pos X))
      (mul_pos (by norm_num) (Metric.maxTransmission_pos X))
  linarith [metric_spectral_gap_lower_bound X]

end MetricSpectralGapBound

/-! ### 3. Concrete Benchmarks and Sharpness -/

section Benchmarks

/-- On every two-point finite metric space, the metric spectral gap lower bound is attained with
equality. -/
theorem metric_spectral_gap_eq_bound_of_card_eq_two (X : Type*) [Fintype X] [MetricSpace X]
    (hcard : Fintype.card X = 2) :
    Metric.normDistLapSpectralGap X =
      2 / 3 + 4 * Metric.minSepDist X / (3 * Metric.maxTransmission X) := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [Metric.normDistLapSpectralGap_of_card_eq_two X hcard,
    Metric.minSepDist_eq_maxTransmission_of_card_eq_two X hcard]
  have ht : Metric.maxTransmission X ≠ 0 := (Metric.maxTransmission_pos X).ne'
  field_simp [ht]
  ring

/-- Concrete lower bound `10 / 9` on the normalized distance Laplacian spectral gap of the
collinear three-point metric space `{0, 1, 2} ⊆ ℝ`. -/
theorem ten_div_nine_le_metric_normDistLapSpectralGap_collinearThreeSet :
    (10 / 9 : ℝ) ≤ Metric.normDistLapSpectralGap Metric.collinearThreeSet := by
  have : Nontrivial Metric.collinearThreeSet :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Metric.fintype_card_collinearThreeSet]; decide)
  have h := metric_spectral_gap_lower_bound Metric.collinearThreeSet
  rw [Metric.minSepDist_collinearThreeSet, Metric.maxTransmission_collinearThreeSet] at h
  linarith

end Benchmarks

/-! ### 4. Graph-Metric Bridge -/

section GraphMetricBridge

open SimpleGraph

/-- Wrapper equipping the vertex set of a connected simple graph `G` with its shortest-path
metric. -/
@[ext]
structure GraphMetric {V : Type*} (G : SimpleGraph V) (hG : G.Connected) where
  /-- The underlying vertex in `V`. -/
  toVertex : V

/-- Equivalence between vertices of `G` and points of `GraphMetric G hG`. -/
def equivGraphMetric {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    V ≃ GraphMetric G hG where
  toFun := GraphMetric.mk
  invFun := GraphMetric.toVertex
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `equivGraphMetric` in the forward direction. -/
@[simp] theorem equivGraphMetric_apply {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (v : V) : equivGraphMetric hG v = GraphMetric.mk v := by rfl

/-- Evaluation of the inverse of `equivGraphMetric`. -/
@[simp] theorem equivGraphMetric_symm_apply {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (u : GraphMetric G hG) : (equivGraphMetric hG).symm u = u.toVertex := by rfl

instance instFintypeGraphMetric {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    Fintype (GraphMetric G hG) :=
  Fintype.ofEquiv V (equivGraphMetric hG)

instance instDecidableEqGraphMetric {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) : DecidableEq (GraphMetric G hG) :=
  (equivGraphMetric hG).symm.decidableEq

instance instNontrivialGraphMetric {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : Nontrivial (GraphMetric G hG) :=
  (equivGraphMetric hG).injective.nontrivial

/-- Shortest-path metric space structure on `GraphMetric G hG`. -/
noncomputable instance instMetricSpaceGraphMetric {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) : MetricSpace (GraphMetric G hG) where
  dist u v := (G.dist u.toVertex v.toVertex : ℝ)
  dist_self u := by simp
  dist_comm u v := by simp [G.dist_comm]
  dist_triangle u v w := by exact_mod_cast hG.dist_triangle
  eq_of_dist_eq_zero {u v} h := by
    apply GraphMetric.ext
    exact hG.dist_eq_zero_iff.mp (Nat.cast_eq_zero.mp h)

/-- Distance in `GraphMetric G hG` equals the graph shortest-path distance cast to `ℝ`. -/
@[simp] theorem dist_graphMetric {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (u v : GraphMetric G hG) : dist u v = (G.dist u.toVertex v.toVertex : ℝ) := by rfl

/-- Cardinality of `GraphMetric G hG` equals the cardinality of the vertex set `V`. -/
@[simp] theorem card_graphMetric {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    Fintype.card (GraphMetric G hG) = Fintype.card V :=
  Fintype.card_congr (equivGraphMetric hG).symm

/-- Metric transmission on `GraphMetric G hG` agrees with graph transmission. -/
theorem transmission_graphMetric {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (u : GraphMetric G hG) :
    Metric.transmission (GraphMetric G hG) u = (G.transmission u.toVertex : ℝ) := by
  rw [Metric.transmission_def, G.transmission_def, Nat.cast_sum]
  exact Fintype.sum_equiv (equivGraphMetric hG).symm _ _ fun v ↦ rfl

/-- Maximum metric transmission on `GraphMetric G hG` agrees with maximum graph transmission. -/
theorem maxTransmission_graphMetric {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    Metric.maxTransmission (GraphMetric G hG) = (G.maxTransmission : ℝ) := by
  have : Nonempty V := hG.nonempty
  have : Nonempty (GraphMetric G hG) := ⟨⟨hG.nonempty.some⟩⟩
  apply le_antisymm
  · obtain ⟨u, hu⟩ := Metric.exists_transmission_eq_maxTransmission (GraphMetric G hG)
    rw [← hu, transmission_graphMetric]
    exact_mod_cast G.transmission_le_maxTransmission u.toVertex
  · obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty G.transmission
    rw [G.maxTransmission_def, hv, ← transmission_graphMetric hG ⟨v⟩]
    exact Metric.transmission_le_maxTransmission (⟨v⟩ : GraphMetric G hG)

/-- Minimum separation distance of the shortest-path metric on a connected finite graph of order at
least two is `1`. -/
theorem minSepDist_graphMetric {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    Metric.minSepDist (GraphMetric G hG) = 1 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  apply le_antisymm
  · obtain ⟨u, v, huv⟩ := exists_pair_ne V
    obtain ⟨p⟩ := hG u v
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ w _ hadj _ =>
      have huw : (⟨u⟩ : GraphMetric G hG) ≠ ⟨w⟩ := fun h ↦
        G.ne_of_adj hadj (congrArg GraphMetric.toVertex h)
      calc Metric.minSepDist (GraphMetric G hG)
          ≤ dist (⟨u⟩ : GraphMetric G hG) ⟨w⟩ := Metric.minSepDist_le_dist huw
        _ = (G.dist u w : ℝ) := by rfl
        _ = 1 := by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj, Nat.cast_one]
  · rw [Metric.le_minSepDist_iff]
    intro u v huv
    have huv' : u.toVertex ≠ v.toVertex := fun h ↦ huv (GraphMetric.ext h)
    rw [dist_graphMetric]
    exact_mod_cast hG.pos_dist_of_ne huv'

/-- Entrywise agreement between the metric and graph normalized distance Laplacian matrices. -/
theorem normDistLapMatrix_graphMetric_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (u v : GraphMetric G hG) :
    Metric.normDistLapMatrix (GraphMetric G hG) u v =
      G.normDistLapMatrix u.toVertex v.toVertex := by
  by_cases huv : u = v
  · subst huv
    simp only [Metric.normDistLapMatrix_apply_self, G.normDistLapMatrix_apply_self,
      transmission_graphMetric, Nat.cast_eq_zero]
  · have huv' : u.toVertex ≠ v.toVertex := fun h ↦ huv (GraphMetric.ext h)
    rw [Metric.normDistLapMatrix_apply_of_ne (GraphMetric G hG) huv,
      G.normDistLapMatrix_apply_of_ne huv', dist_graphMetric, transmission_graphMetric,
      transmission_graphMetric]

/-- Reindexing the metric normalized distance Laplacian matrix on `GraphMetric G hG` recovers the
graph normalized distance Laplacian matrix. -/
theorem normDistLapMatrix_graphMetric {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) :
    (Metric.normDistLapMatrix (GraphMetric G hG)).reindex
        (equivGraphMetric hG).symm (equivGraphMetric hG).symm = G.normDistLapMatrix := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    equivGraphMetric_apply]
  exact normDistLapMatrix_graphMetric_apply hG ⟨u⟩ ⟨v⟩

/-- The eigenvalues of the metric normalized distance Laplacian on `GraphMetric G hG` coincide with
those of the graph normalized distance Laplacian of `G`. -/
theorem normDistLapEigenvalue_graphMetric {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (i : Fin (Fintype.card V)) :
    Metric.normDistLapEigenvalue (GraphMetric G hG) (Fin.cast (card_graphMetric hG).symm i) =
      G.normDistLapEigenvalue i := by
  classical
  rw [Metric.normDistLapEigenvalue_def, G.normDistLapEigenvalue_def]
  have hre := (Metric.isHermitian_normDistLapMatrix (GraphMetric G hG)).eigenvaluesInc_reindex
    (equivGraphMetric hG).symm i
  have hmat : (Metric.normDistLapMatrix (GraphMetric G hG)).reindex
      (equivGraphMetric hG).symm (equivGraphMetric hG).symm = G.normDistLapMatrix :=
    normDistLapMatrix_graphMetric hG
  rw [← hre]
  congr 1

/-- The metric spectral gap of `GraphMetric G hG` equals the second smallest normalized distance
Laplacian eigenvalue of `G`. -/
theorem normDistLapSpectralGap_graphMetric {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    Metric.normDistLapSpectralGap (GraphMetric G hG) = G.normDistLapEigenvalue ⟨1, hn⟩ := by
  have hn' : 2 ≤ Fintype.card (GraphMetric G hG) := by rwa [card_graphMetric]
  rw [Metric.normDistLapSpectralGap_eq_eigenvalue_one hn']
  exact normDistLapEigenvalue_graphMetric hG ⟨1, hn⟩

/-- Direct specialization of the finite metric space spectral gap lower bound to connected finite
simple graphs via the shortest-path metric. -/
theorem le_normDistLapEigenvalue_one_of_metric {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    2 / 3 + 4 / (3 * (G.maxTransmission : ℝ)) ≤ G.normDistLapEigenvalue ⟨1, hn⟩ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  have h := metric_spectral_gap_lower_bound (GraphMetric G hG)
  rw [minSepDist_graphMetric hG hn, maxTransmission_graphMetric hG,
    normDistLapSpectralGap_graphMetric hG hn, mul_one] at h
  exact h

end GraphMetricBridge

end Papers.arxiv_2608_10629
