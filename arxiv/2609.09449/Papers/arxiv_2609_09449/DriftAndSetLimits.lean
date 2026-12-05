module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Afterimage Slow
   Regions in First-Order Methods for Linear Conic Programming", arXiv:2609.09449v1,
   https://arxiv.org/abs/2609.09449v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Perturbation
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Metric Forward Drift, Painlevé–Kuratowski Set Convergence, and Proper Faces

Operator-theoretic and variational-analytic foundations for afterimage slow regions in first-order
methods for linear conic programming (`arXiv:2609.09449v1`), proved under standard Lean axioms:

1. **Weighted-metric averagedness, nonexpansiveness, cocoercivity, and fixed-point convexity**:
   for a metric operator $M : H \to_L H$, $\alpha$-averagedness of $T : H \to H$ implies
   $M$-nonexpansiveness and Lipschitz continuity, admits quadratic and $(1/(2\alpha))$-cocoercive
   characterizations, and yields closed convex fixed-point sets.
2. **Pazy convexity and Baillon–Bruck–Reich forward drift in weighted Hilbert metrics**:
   $\mathrm{cl}(\mathrm{ran}(T - \mathrm{Id}))$ is convex for any $M$-nonexpansive map on a real
   Hilbert space, so $v = \Pi_{\mathrm{cl}(\mathrm{ran}(T - \mathrm{Id}))}^M(0)$ is well-defined;
   for $M$-averaged $T$, $T^{k+1}(z_0) - T^k(z_0) \to v$ strongly with nonincreasing $M$-norms,
   ray invariance holds along $v$ when attained, and fixed-point-free maps in finite dimensions
   admit escaping sequences whose displacements converge to $v$.
3. **Filter-indexed Painlevé–Kuratowski set convergence, distance uniformity, and proper faces**:
   inner and outer set limits along an arbitrary filter, Painlevé–Kuratowski set convergence,
   uniform convergence of infimal distance functions on bounded subsets of proper metric spaces,
   convergence of infima of distances over nonempty bounded sets, and proper faces of convex sets.

## Main declarations

- Weighted-metric averagedness & fixed-point sets: `IsMetricAveraged.isMetricNonexpansive`,
  `lipschitzWith_of_isMetricNonexpansive`, `continuous_of_isMetricNonexpansive`,
  `IsMetricAveraged.lipschitzWith`, `IsMetricAveraged.continuous`,
  `isMetricAveraged_iff_metricNorm_sub_sq_add_div_le`, `isMetricAveraged_iff_cocoercive`,
  `isClosed_fixedPoints_of_isMetricNonexpansive`, `convex_fixedPoints_of_isMetricNonexpansive`.
- Forward drift & asymptotics: `convex_closure_range_displacement_of_isMetricNonexpansive`,
  `metricForwardDrift`, `metricForwardDrift_def`, `antitone_metricNorm_displacement_iterate`,
  `tendsto_displacement_iterate`, `tendsto_metricNorm_displacement_iterate`,
  `displacement_add_smul_metricForwardDrift`, `exists_norm_tendsto_atTop_and_displacement_tendsto`,
  `metricForwardDrift_eq_zero_and_mem_range_iff_fixedPoints_nonempty`.
- Painlevé–Kuratowski set limits, distance convergence, & proper faces: `setInnerLimit`,
  `setOuterLimit`, `PainleveKuratowskiTendsto`, `eventually_nonempty_of_painleveKuratowskiTendsto`,
  `tendsto_infDist_of_painleveKuratowskiTendsto`,
  `tendstoUniformlyOn_infDist_of_painleveKuratowskiTendsto`,
  `tendsto_sInf_infDist_of_painleveKuratowskiTendsto`, `IsProperFace`,
  `isProperFace_singleton_right_segment`.

## Source correspondence

Anchored to `arXiv:2609.09449`:
- `\label{lem:app:asr:fix-cc}` (Appendix A.2, Lemma A.3):
  `isClosed_fixedPoints_of_isMetricNonexpansive`, `convex_fixedPoints_of_isMetricNonexpansive`.
- `\label{prop:asr:forward-drift}` (Section 2.2, Proposition 2.6 & Appendix A.2 proof):
  `convex_closure_range_displacement_of_isMetricNonexpansive`, `metricForwardDrift`,
  `antitone_metricNorm_displacement_iterate`, `tendsto_displacement_iterate`,
  `tendsto_metricNorm_displacement_iterate`, `displacement_add_smul_metricForwardDrift`,
  `exists_norm_tendsto_atTop_and_displacement_tendsto`,
  `metricForwardDrift_eq_zero_and_mem_range_iff_fixedPoints_nonempty`.
- `\label{thm:asr:face-selection}` (Section 2.2, Theorem 2.7 variational-analytic ingredients):
  `setInnerLimit`, `setOuterLimit`, `PainleveKuratowskiTendsto`,
  `tendstoUniformlyOn_infDist_of_painleveKuratowskiTendsto`,
  `tendsto_sInf_infDist_of_painleveKuratowskiTendsto`, `IsProperFace`,
  `isProperFace_singleton_right_segment`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Function MonotoneOperator Set Topology
open scoped Convex InnerProductSpace NNReal

namespace Papers.arxiv_2609_09449

/-! ### Weighted-Metric Averagedness, Nonexpansiveness, Cocoercivity, and Fixed-Point Convexity -/

section WeightedAveragedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {M : H →L[ℝ] H} {lMin lMax α : ℝ} {T : H → H}

private lemma metricNorm_affine_comb_sq (hM : IsMetricOperator M lMin lMax)
    {a b : ℝ} (hab : a + b = 1) (u v : H) :
    metricNorm M (a • u + b • v) ^ 2 =
      a * metricNorm M u ^ 2 + b * metricNorm M v ^ 2 - a * b * metricNorm M (u - v) ^ 2 := by
  have h1 := metricNorm_add_sq hM (a • u) (b • v)
  rw [metricNorm_smul, metricNorm_smul, mul_pow, mul_pow, sq_abs, sq_abs,
    map_smul, real_inner_smul_left, real_inner_smul_right] at h1
  rw [h1, metricNorm_sub_sq hM u v, show a = 1 - b by linarith]; ring

/-- Every $\alpha$-averaged operator in the $M$-metric is $M$-nonexpansive. -/
theorem IsMetricAveraged.isMetricNonexpansive (hM : IsMetricOperator M lMin lMax)
    (hT : IsMetricAveraged M α T) :
    ∀ x y : H, metricNorm M (T x - T y) ≤ metricNorm M (x - y) := by
  rcases hT with ⟨⟨hα₀, hα₁⟩, R, hR, hTR⟩; intro x y
  calc metricNorm M (T x - T y)
      ≤ metricNorm M ((1 - α) • (x - y)) + metricNorm M (α • (R x - R y)) := by
        rw [show T x - T y = (1 - α) • (x - y) + α • (R x - R y) by
          rw [hTR x, hTR y, smul_sub, smul_sub]; abel]
        exact metricNorm_add_le hM _ _
    _ = (1 - α) * metricNorm M (x - y) + α * metricNorm M (R x - R y) := by
        rw [metricNorm_smul, metricNorm_smul, abs_of_pos (sub_pos.mpr hα₁), abs_of_pos hα₀]
    _ ≤ (1 - α) * metricNorm M (x - y) + α * metricNorm M (x - y) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (hR x y) hα₀.le) _
    _ = metricNorm M (x - y) := by ring

/-- An $M$-nonexpansive map on a real inner product space is Euclidean Lipschitz with constant
$\sqrt{l_{\max} / l_{\min}}$. -/
theorem lipschitzWith_of_isMetricNonexpansive (hM : IsMetricOperator M lMin lMax)
    (hT : ∀ x y : H, metricNorm M (T x - T y) ≤ metricNorm M (x - y)) :
    LipschitzWith (Real.toNNReal (Real.sqrt (lMax / lMin))) T := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  have hsp : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hM.pos_lower
  by_cases hxy : x = y
  · simp [hxy]
  · have hnx : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hmax_nn : 0 ≤ lMax := nonneg_of_mul_nonneg_left
      ((mul_pos hM.pos_lower (sq_pos_of_pos hnx)).le.trans
        ((hM.lower_le (x - y)).trans (hM.le_upper (x - y)))) (sq_pos_of_pos hnx)
    have hbound := (sqrt_lower_mul_norm_le_metricNorm hM (T x - T y)).trans
      ((hT x y).trans (metricNorm_le_sqrt_upper_mul_norm hM (x - y)))
    rw [Real.sqrt_div hmax_nn lMin, div_mul_eq_mul_div, le_div_iff₀ hsp]; linarith

/-- Every $M$-nonexpansive map on a real inner product space is continuous. -/
theorem continuous_of_isMetricNonexpansive (hM : IsMetricOperator M lMin lMax)
    (hT : ∀ x y : H, metricNorm M (T x - T y) ≤ metricNorm M (x - y)) : Continuous T :=
  (lipschitzWith_of_isMetricNonexpansive hM hT).continuous

/-- Every $\alpha$-averaged map in the $M$-metric is Euclidean Lipschitz with constant
$\sqrt{l_{\max} / l_{\min}}$. -/
theorem IsMetricAveraged.lipschitzWith (hM : IsMetricOperator M lMin lMax)
    (hT : IsMetricAveraged M α T) :
    LipschitzWith (Real.toNNReal (Real.sqrt (lMax / lMin))) T :=
  lipschitzWith_of_isMetricNonexpansive hM (IsMetricAveraged.isMetricNonexpansive hM hT)

/-- Every $\alpha$-averaged map in the $M$-metric is continuous. -/
theorem IsMetricAveraged.continuous (hM : IsMetricOperator M lMin lMax)
    (hT : IsMetricAveraged M α T) : Continuous T :=
  (IsMetricAveraged.lipschitzWith hM hT).continuous

/-- Quadratic displacement characterization of $M$-metric $\alpha$-averagedness for
$\alpha \in (0, 1)$. -/
theorem isMetricAveraged_iff_metricNorm_sub_sq_add_div_le (hM : IsMetricOperator M lMin lMax)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsMetricAveraged M α T ↔ ∀ x y : H, metricNorm M (T x - T y) ^ 2 +
      (1 - α) / α * metricNorm M ((T x - x) - (T y - y)) ^ 2 ≤ metricNorm M (x - y) ^ 2 := by
  rcases hα with ⟨hα₀, hα₁⟩; constructor
  · rintro ⟨_, R, hR, hTR⟩ x y
    have hsubT : T x - T y = (1 - α) • (x - y) + α • (R x - R y) := by
      rw [hTR x, hTR y, smul_sub, smul_sub]; abel
    have haff := metricNorm_affine_comb_sq hM (a := 1 - α) (b := α) (by ring) (x - y) (R x - R y)
    have hdisp : (T x - x) - (T y - y) = α • ((R x - R y) - (x - y)) := by
      rw [hTR x, hTR y]; simp only [sub_smul, one_smul, smul_sub]; abel
    have hterm : (1 - α) / α * metricNorm M ((T x - x) - (T y - y)) ^ 2 =
        (1 - α) * α * metricNorm M ((x - y) - (R x - R y)) ^ 2 := by
      rw [hdisp, metricNorm_smul, abs_of_pos hα₀, mul_pow,
        show (R x - R y) - (x - y) = -((x - y) - (R x - R y)) by abel, metricNorm_neg]
      field_simp [hα₀.ne']
    rw [← hsubT] at haff
    rw [haff, hterm]; nlinarith [pow_le_pow_left₀ (metricNorm_nonneg M _) (hR x y) 2]
  · intro hquad
    refine ⟨⟨hα₀, hα₁⟩, fun x ↦ x + α⁻¹ • (T x - x), fun x y ↦ ?_, fun x ↦ ?_⟩
    · set u := x - y; set d := (T x - x) - (T y - y)
      have hRdiff : (x + α⁻¹ • (T x - x)) - (y + α⁻¹ • (T y - y)) = u + α⁻¹ • d := by
        simp only [u, d, smul_sub]; abel
      have hpolT := metricNorm_add_sq hM u d; have hpolR := metricNorm_add_sq hM u (α⁻¹ • d)
      rw [map_smul, real_inner_smul_right, metricNorm_smul,
        abs_of_pos (inv_pos.mpr hα₀), mul_pow] at hpolR
      have hq := hquad x y; rw [show T x - T y = u + d by dsimp only [u, d]; abel, hpolT] at hq
      have h2in : 2 * ⟪u, M d⟫_ℝ ≤ -(1 / α) * metricNorm M d ^ 2 := by
        have hsum : 1 + (1 - α) / α = 1 / α := by field_simp [hα₀.ne']; ring
        linarith [show metricNorm M d ^ 2 + (1 - α) / α * metricNorm M d ^ 2 =
          (1 / α) * metricNorm M d ^ 2 by rw [← hsum]; ring]
      have hR_sq : metricNorm M (u + α⁻¹ • d) ^ 2 ≤ metricNorm M u ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left h2in (inv_nonneg.mpr hα₀.le)
        have hcoef : α⁻¹ * (-(1 / α) * metricNorm M d ^ 2) + α⁻¹ ^ 2 * metricNorm M d ^ 2 = 0 := by
          field_simp [hα₀.ne']; ring
        linarith
      rw [hRdiff]; have habs := sq_le_sq.mp hR_sq
      rwa [abs_of_nonneg (metricNorm_nonneg M _), abs_of_nonneg (metricNorm_nonneg M _)] at habs
    · rw [smul_add, smul_smul, mul_inv_cancel₀ hα₀.ne', one_smul, sub_smul, one_smul]; abel

/-- Cocoercivity characterization of $M$-metric $\alpha$-averagedness for $\alpha \in (0, 1)$:
$T$ is $\alpha$-averaged in the $M$-metric if and only if $\mathrm{Id} - T$ is
$(1 / (2\alpha))$-cocoercive in the $M$-inner product. -/
theorem isMetricAveraged_iff_cocoercive (hM : IsMetricOperator M lMin lMax)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsMetricAveraged M α T ↔ ∀ x y : H,
      (1 / (2 * α)) * metricNorm M ((T x - x) - (T y - y)) ^ 2 ≤
        ⟪x - y, M ((T y - y) - (T x - x))⟫_ℝ := by
  rw [isMetricAveraged_iff_metricNorm_sub_sq_add_div_le hM hα]
  rcases hα with ⟨hα₀, -⟩; refine forall₂_congr fun x y ↦ ?_
  set u := x - y; set d := (T x - x) - (T y - y)
  have hsum : metricNorm M d ^ 2 + (1 - α) / α * metricNorm M d ^ 2 =
      (1 / α) * metricNorm M d ^ 2 := by
    have : 1 + (1 - α) / α = 1 / α := by field_simp [hα₀.ne']; ring
    rw [← this]; ring
  rw [show T x - T y = u + d by dsimp only [u, d]; abel, metricNorm_add_sq hM u d,
    show (T y - y) - (T x - x) = -d by dsimp only [d]; abel, map_neg, inner_neg_right]
  constructor <;> intro h
  · have h2 := mul_le_mul_of_nonneg_left (show (1 / α) * metricNorm M d ^ 2 ≤ -2 * ⟪u, M d⟫_ℝ
      by linarith) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    linarith [show (1 / 2 : ℝ) * ((1 / α) * metricNorm M d ^ 2) =
      (1 / (2 * α)) * metricNorm M d ^ 2 by ring]
  · have hmul := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 by norm_num)
    have hsimp : 2 * (1 / (2 * α) * metricNorm M d ^ 2) = (1 / α) * metricNorm M d ^ 2 := by
      field_simp [hα₀.ne']
    linarith

/-- The fixed-point set of an $M$-nonexpansive map on a real inner product space is closed. -/
theorem isClosed_fixedPoints_of_isMetricNonexpansive (hM : IsMetricOperator M lMin lMax)
    (hT : ∀ x y : H, metricNorm M (T x - T y) ≤ metricNorm M (x - y)) :
    IsClosed (Function.fixedPoints T) :=
  isClosed_fixedPoints (continuous_of_isMetricNonexpansive hM hT)

/-- The fixed-point set of an $M$-nonexpansive map on a real inner product space is convex. -/
theorem convex_fixedPoints_of_isMetricNonexpansive (hM : IsMetricOperator M lMin lMax)
    (hT : ∀ x y : H, metricNorm M (T x - T y) ≤ metricNorm M (x - y)) :
    Convex ℝ (Function.fixedPoints T) := by
  intro x hx y hy a b ha hb hab; change T (a • x + b • y) = a • x + b • y
  set z : H := a • x + b • y
  have hzx : z - x = b • (y - x) := by
    dsimp only [z]; rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
  have hzy : z - y = -(a • (y - x)) := by
    dsimp only [z]; rw [show b = 1 - a by linarith, sub_smul, one_smul, smul_sub]; abel
  have hTx : metricNorm M (T z - x) ^ 2 ≤ b ^ 2 * metricNorm M (y - x) ^ 2 := by
    have h1 : metricNorm M (T z - x) ≤ b * metricNorm M (y - x) := by
      simpa [hx.eq, hzx, metricNorm_smul, abs_of_nonneg hb] using hT z x
    simpa [mul_pow] using pow_le_pow_left₀ (metricNorm_nonneg M _) h1 2
  have hTy : metricNorm M (T z - y) ^ 2 ≤ a ^ 2 * metricNorm M (y - x) ^ 2 := by
    have h1 : metricNorm M (T z - y) ≤ a * metricNorm M (y - x) := by
      simpa [hy.eq, hzy, metricNorm_neg, metricNorm_smul, abs_of_nonneg ha] using hT z y
    simpa [mul_pow] using pow_le_pow_left₀ (metricNorm_nonneg M _) h1 2
  have hcomb : T z - z = a • (T z - x) + b • (T z - y) := by
    calc T z - z = (a + b) • T z - (a • x + b • y) := by rw [hab, one_smul]
      _ = a • (T z - x) + b • (T z - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  have haff := metricNorm_affine_comb_sq hM hab (T z - x) (T z - y)
  rw [← hcomb, show (T z - x) - (T z - y) = y - x by abel] at haff
  have hcoef : a * b ^ 2 + b * a ^ 2 - a * b = 0 := by
    calc a * b ^ 2 + b * a ^ 2 - a * b = a * b * (a + b - 1) := by ring
      _ = 0 := by rw [hab, sub_self, mul_zero]
  exact sub_eq_zero.mp ((metricNorm_eq_zero_iff hM).mp (sq_eq_zero_iff.mp
    (le_antisymm (by nlinarith) (sq_nonneg _))))

end WeightedAveragedness

/-! ### Pazy Convexity and Baillon–Bruck–Reich Forward Drift in Weighted Hilbert Metrics -/

section ForwardDrift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma exists_fixedPoint_of_metric_contraction [CompleteSpace H]
    {M : H →L[ℝ] H} {lMin lMax q : ℝ} (hM : IsMetricOperator M lMin lMax)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) {S : H → H}
    (hS : ∀ x y : H, metricNorm M (S x - S y) ≤ q * metricNorm M (x - y)) :
    ∃ x : H, S x = x := by
  have hsp : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hM.pos_lower
  have hstep_m : ∀ n : ℕ,
      metricNorm M (S^[n + 1] (0 : H) - S^[n] (0 : H)) ≤ q ^ n * metricNorm M (S 0) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      calc metricNorm M (S^[n + 2] (0 : H) - S^[n + 1] (0 : H))
          = metricNorm M (S (S^[n + 1] 0) - S (S^[n] 0)) := by
            rw [Function.iterate_succ_apply' S (n + 1), Function.iterate_succ_apply' S n]
        _ ≤ q * metricNorm M (S^[n + 1] 0 - S^[n] 0) := hS _ _
        _ ≤ q * (q ^ n * metricNorm M (S 0)) := mul_le_mul_of_nonneg_left ih hq₀
        _ = q ^ (n + 1) * metricNorm M (S 0) := by rw [pow_succ']; ring
  have hcau : CauchySeq (fun n : ℕ ↦ S^[n] (0 : H)) :=
    cauchySeq_of_le_geometric q (metricNorm M (S 0) / Real.sqrt lMin) hq₁ fun n ↦ by
      rw [dist_eq_norm, norm_sub_rev]
      calc ‖S^[n + 1] (0 : H) - S^[n] (0 : H)‖
          ≤ metricNorm M (S^[n + 1] 0 - S^[n] 0) / Real.sqrt lMin :=
            (le_div_iff₀' hsp).mpr (sqrt_lower_mul_norm_le_metricNorm hM _)
        _ ≤ (q ^ n * metricNorm M (S 0)) / Real.sqrt lMin :=
            div_le_div_of_nonneg_right (hstep_m n) hsp.le
        _ = metricNorm M (S 0) / Real.sqrt lMin * q ^ n := by ring
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcau
  exact ⟨x, isFixedPt_of_tendsto_iterate hx (continuous_of_isMetricNonexpansive hM fun u v ↦
    (hS u v).trans (mul_le_of_le_one_left (metricNorm_nonneg M _) hq₁.le)).continuousAt⟩

/-- **Pazy's convexity theorem in weighted Hilbert metrics**: for any $M$-nonexpansive map
$T : H \to H$ on a real Hilbert space, $\mathrm{cl}(\mathrm{ran}(T - \mathrm{Id}))$ is convex. -/
theorem convex_closure_range_displacement_of_isMetricNonexpansive [CompleteSpace H]
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax) {T : H → H}
    (hT : ∀ x y : H, metricNorm M (T x - T y) ≤ metricNorm M (x - y)) :
    Convex ℝ (closure (Set.range (fun z : H ↦ T z - z))) := by
  let δ : H → H := fun z ↦ T z - z; let F : H → H := fun z ↦ z - T z
  have hF_mono : ∀ x y : H, 0 ≤ ⟪x - y, M (F x - F y)⟫_ℝ := fun x y ↦ by
    have hcs := (le_abs_self _).trans (abs_inner_metric_le hM (x - y) (T x - T y))
    have hle : metricNorm M (x - y) * metricNorm M (T x - T y) ≤ metricNorm M (x - y) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (hT x y) (metricNorm_nonneg M _)
    have hexp : ⟪x - y, M (F x - F y)⟫_ℝ =
        metricNorm M (x - y) ^ 2 - ⟪x - y, M (T x - T y)⟫_ℝ := by
      dsimp only [F]; rw [show (x - T x) - (y - T y) = (x - y) - (T x - T y) by abel,
        map_sub, inner_sub_right, metricNorm_sq hM]
    linarith
  have hconv_range : ∀ z₁ z₂ : H, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • δ z₁ + b • δ z₂ ∈ closure (Set.range δ) := by
    intro z₁ z₂ a b ha hb hab; set u : H := a • F z₁ + b • F z₂
    have hu_neg : a • δ z₁ + b • δ z₂ = -u := by
      dsimp only [u, δ, F]; rw [smul_sub, smul_sub, smul_sub, smul_sub]; abel
    suffices hu_cl : u ∈ closure (Set.range F) by
      rw [Metric.mem_closure_iff] at hu_cl ⊢; intro r hr
      obtain ⟨_, ⟨z, rfl⟩, hw⟩ := hu_cl r hr; refine ⟨δ z, ⟨z, rfl⟩, ?_⟩
      rw [hu_neg, dist_eq_norm, show -u - δ z = -(u - F z) by dsimp only [δ, F]; abel, norm_neg]
      simpa [dist_eq_norm] using hw
    rw [Metric.mem_closure_iff]; intro r hr; set w₀ : H := a • z₁ + b • z₂
    set C : ℝ := |a * ⟪z₁, M (u - F z₁)⟫_ℝ + b * ⟪z₂, M (u - F z₂)⟫_ℝ|
    have hC_nn : 0 ≤ C := abs_nonneg _
    have hsp : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hM.pos_lower
    set η : ℝ := r * Real.sqrt lMin / 2; have hη : 0 < η := by positivity
    have hden_pos : 0 < metricNorm M w₀ ^ 2 + 2 * C + 1 := by positivity
    set μ₀ : ℝ := min 1 ((η ^ 2 / 2) / (metricNorm M w₀ ^ 2 + 2 * C + 1))
    have hμ₀_pos : 0 < μ₀ := lt_min zero_lt_one (div_pos (by positivity) hden_pos)
    have hμ₀_le1 : μ₀ ≤ 1 := min_le_left _ _
    set ε : ℝ := μ₀ / (1 + μ₀); have hε₁ : ε < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hμ_eq : ε / (1 - ε) = μ₀ := by
      dsimp only [ε]; have h1 : 1 + μ₀ ≠ 0 := by linarith
      field_simp [h1]; ring
    let S : H → H := fun x ↦ (1 - ε) • (T x + u)
    have hS_contr : ∀ x y : H, metricNorm M (S x - S y) ≤ (1 - ε) * metricNorm M (x - y) := by
      intro x y
      rw [show S x - S y = (1 - ε) • (T x - T y) by dsimp only [S]; rw [← smul_sub]; congr 1; abel,
        metricNorm_smul, abs_of_pos (sub_pos.mpr hε₁)]
      exact mul_le_mul_of_nonneg_left (hT x y) (sub_pos.mpr hε₁).le
    obtain ⟨xε, hxε⟩ := exists_fixedPoint_of_metric_contraction hM (sub_pos.mpr hε₁).le
      (by linarith [div_pos hμ₀_pos (show (0 : ℝ) < 1 + μ₀ by linarith)]) hS_contr
    have hFxε : F xε = u - μ₀ • xε := by
      have h1 : (1 - ε)⁻¹ • xε = T xε + u := by
        have h := congrArg (fun v : H ↦ (1 - ε)⁻¹ • v) hxε.symm; dsimp only [S] at h
        rwa [smul_smul, inv_mul_cancel₀ (sub_pos.mpr hε₁).ne', one_smul] at h
      have h2 : (1 - ε)⁻¹ - 1 = μ₀ := by rw [← hμ_eq]; field_simp [(sub_pos.mpr hε₁).ne']; ring
      calc F xε = xε - ((1 - ε)⁻¹ • xε - u) := by dsimp only [F]; rw [eq_sub_of_add_eq h1.symm]
        _ = u - ((1 - ε)⁻¹ - 1) • xε := by rw [sub_smul, one_smul]; abel
        _ = u - μ₀ • xε := by rw [h2]
    have hmono_comb : 0 ≤ a * ⟪xε - z₁, M (F xε - F z₁)⟫_ℝ + b * ⟪xε - z₂, M (F xε - F z₂)⟫_ℝ :=
      add_nonneg (mul_nonneg ha (hF_mono xε z₁)) (mul_nonneg hb (hF_mono xε z₂))
    have hvanish : a • (u - F z₁) + b • (u - F z₂) = 0 := by
      calc a • (u - F z₁) + b • (u - F z₂)
          = (a + b) • u - (a • F z₁ + b • F z₂) := by simp only [smul_sub, add_smul]; abel
        _ = 0 := by rw [hab, one_smul]; dsimp only [u]; abel
    have hexpand : a * ⟪xε - z₁, M (F xε - F z₁)⟫_ℝ + b * ⟪xε - z₂, M (F xε - F z₂)⟫_ℝ =
        -μ₀ * ⟪xε, M xε⟫_ℝ + μ₀ * ⟪w₀, M xε⟫_ℝ -
          (a * ⟪z₁, M (u - F z₁)⟫_ℝ + b * ⟪z₂, M (u - F z₂)⟫_ℝ) := by
      have hid : ∀ z : H, ⟪xε - z, M (F xε - F z)⟫_ℝ =
          ⟪xε, M (u - F z)⟫_ℝ - μ₀ * ⟪xε, M xε⟫_ℝ - ⟪z, M (u - F z)⟫_ℝ + μ₀ * ⟪z, M xε⟫_ℝ := by
        intro z; rw [hFxε, show u - μ₀ • xε - F z = (u - F z) - μ₀ • xε by abel,
          map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_right, real_inner_smul_right]; ring
      have hx_comb : a * ⟪xε, M (u - F z₁)⟫_ℝ + b * ⟪xε, M (u - F z₂)⟫_ℝ = 0 := by
        rw [← real_inner_smul_right, ← real_inner_smul_right, ← map_smul, ← map_smul,
          ← inner_add_right, ← map_add, hvanish, map_zero, inner_zero_right]
      have hw_comb : a * ⟪z₁, M xε⟫_ℝ + b * ⟪z₂, M xε⟫_ℝ = ⟪w₀, M xε⟫_ℝ := by
        dsimp only [w₀]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hab0 : a + b - 1 = 0 := by linarith
      rw [hid z₁, hid z₂]; linear_combination hx_comb - hab0 * (μ₀ * ⟪xε, M xε⟫_ℝ) + μ₀ * hw_comb
    have hsq_le : metricNorm M (μ₀ • xε) ^ 2 ≤ η ^ 2 / 2 := by
      have hmul := mul_nonneg hμ₀_pos.le hmono_comb; rw [hexpand] at hmul
      have hmx : metricNorm M (μ₀ • xε) ^ 2 = μ₀ ^ 2 * ⟪xε, M xε⟫_ℝ := by
        rw [metricNorm_smul, abs_of_pos hμ₀_pos, mul_pow, metricNorm_sq hM]
      have hcs : μ₀ ^ 2 * ⟪w₀, M xε⟫_ℝ ≤ metricNorm M (μ₀ • xε) * (μ₀ * metricNorm M w₀) := by
        have h1 := (le_abs_self _).trans (abs_inner_metric_le hM w₀ (μ₀ • xε))
        rw [map_smul, real_inner_smul_right] at h1
        linarith [mul_le_mul_of_nonneg_left h1 hμ₀_pos.le]
      have hCmul : μ₀ * -(a * ⟪z₁, M (u - F z₁)⟫_ℝ + b * ⟪z₂, M (u - F z₂)⟫_ℝ) ≤ μ₀ * C :=
        mul_le_mul_of_nonneg_left (neg_le_abs _) hμ₀_pos.le
      have hμ₀_bd : μ₀ * (metricNorm M w₀ ^ 2 + 2 * C + 1) ≤ η ^ 2 / 2 :=
        (le_div_iff₀ hden_pos).mp (min_le_right _ _)
      have hμ_sq : μ₀ ^ 2 * metricNorm M w₀ ^ 2 ≤ μ₀ * metricNorm M w₀ ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      nlinarith [sq_nonneg (metricNorm M (μ₀ • xε) - μ₀ * metricNorm M w₀)]
    have hm_le_η : metricNorm M (μ₀ • xε) ≤ η := by
      have hlt_η : η ^ 2 / 2 ≤ η ^ 2 := by linarith [sq_pos_of_pos hη]
      have habs := sq_le_sq.mp (hsq_le.trans hlt_η)
      rwa [abs_of_nonneg (metricNorm_nonneg M _), abs_of_pos hη] at habs
    refine ⟨F xε, ⟨xε, rfl⟩, ?_⟩
    rw [dist_eq_norm, hFxε, show u - (u - μ₀ • xε) = μ₀ • xε by abel]
    have hnorm_le : ‖μ₀ • xε‖ ≤ η / Real.sqrt lMin :=
      (le_div_iff₀' hsp).mpr ((sqrt_lower_mul_norm_le_metricNorm hM _).trans hm_le_η)
    have hη_div : η / Real.sqrt lMin = r / 2 := by dsimp only [η]; field_simp [hsp.ne']
    linarith
  intro x hx y hy a b ha hb hab
  have h1 : ∀ z₁ : H, a • δ z₁ + b • y ∈ closure (Set.range δ) := fun z₁ ↦
    closure_minimal (by rintro _ ⟨z₂, rfl⟩; exact hconv_range z₁ z₂ a b ha hb hab)
      (isClosed_closure.preimage (continuous_const.add (continuous_const.smul continuous_id))) hy
  exact closure_minimal (by rintro _ ⟨z₁, rfl⟩; exact h1 z₁)
    (isClosed_closure.preimage ((continuous_const.smul continuous_id).add continuous_const)) hx

/-- The **$M$-metric forward drift** of an operator $T : H \to H$, defined as the $M$-metric
projection of $0$ onto $\mathrm{cl}(\mathrm{ran}(T - \mathrm{Id}))$. -/
noncomputable def metricForwardDrift (M : H →L[ℝ] H) (T : H → H) : H :=
  metricProj M (closure (Set.range (fun z : H ↦ T z - z))) 0

/-- Definitional unfolding of `metricForwardDrift`. -/
theorem metricForwardDrift_def (M : H →L[ℝ] H) (T : H → H) :
    metricForwardDrift M T = metricProj M (closure (Set.range (fun z : H ↦ T z - z))) 0 := rfl

section AveragedForwardDrift

variable {M : H →L[ℝ] H} {lMin lMax α : ℝ} {T : H → H}

/-- Along any Picard orbit $z_{k+1} = T(z_k)$ of an $M$-averaged operator $T$, the weighted
displacement norms $\|T(z_k) - z_k\|_M$ are nonincreasing. -/
theorem antitone_metricNorm_displacement_iterate (hM : IsMetricOperator M lMin lMax)
    (hT : IsMetricAveraged M α T) (z₀ : H) :
    Antitone (fun k : ℕ ↦ metricNorm M (T (T^[k] z₀) - T^[k] z₀)) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact IsMetricAveraged.isMetricNonexpansive hM hT (T (T^[k] z₀)) (T^[k] z₀)

/-- **Baillon–Bruck–Reich strong displacement convergence in weighted Hilbert metrics**: for any
$\alpha$-averaged operator $T$ in the $M$-metric on a real Hilbert space and any $z_0 \in H$, the
successive displacements $T(T^k(z_0)) - T^k(z_0)$ converge strongly to `metricForwardDrift M T`. -/
theorem tendsto_displacement_iterate [CompleteSpace H] (hM : IsMetricOperator M lMin lMax)
    (hT : IsMetricAveraged M α T) (z₀ : H) :
    Tendsto (fun k : ℕ ↦ T (T^[k] z₀) - T^[k] z₀) atTop (𝓝 (metricForwardDrift M T)) := by
  let δ : H → H := fun z ↦ T z - z; set C : Set H := closure (Set.range δ)
  have hne : C.Nonempty := ⟨δ 0, subset_closure ⟨0, rfl⟩⟩
  have hconv : Convex ℝ C := convex_closure_range_displacement_of_isMetricNonexpansive hM
    (IsMetricAveraged.isMetricNonexpansive hM hT)
  set v : H := metricForwardDrift M T
  obtain ⟨hv_mem, hv_vi⟩ := metricProj_spec hM hne isClosed_closure hconv 0; change v ∈ C at hv_mem
  have hv_vi' : ∀ y ∈ C, 0 ≤ ⟪v, M (y - v)⟫_ℝ := fun y hy ↦ by
    have h := hv_vi y hy; change ⟪M (0 - v), y - v⟫_ℝ ≤ 0 at h
    rw [zero_sub, map_neg, inner_neg_left, hM.inner_symm] at h; linarith
  have ⟨hα₀, hα₁⟩ := hT.1
  have hquad := (isMetricAveraged_iff_metricNorm_sub_sq_add_div_le hM ⟨hα₀, hα₁⟩).mp hT
  have htele : ∀ (y : H) (n : ℕ),
      ((1 - α) / α) * ∑ k ∈ Finset.range n, metricNorm M (δ (T^[k] z₀) - δ (T^[k] y)) ^ 2 ≤
        metricNorm M (z₀ - y) ^ 2 := fun y n ↦ by
    have hsum : ((1 - α) / α) *
          ∑ k ∈ Finset.range n, metricNorm M (δ (T^[k] z₀) - δ (T^[k] y)) ^ 2 +
        metricNorm M (T^[n] z₀ - T^[n] y) ^ 2 ≤ metricNorm M (z₀ - y) ^ 2 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, Function.iterate_succ_apply',
          Function.iterate_succ_apply']
        linarith [hquad (T^[n] z₀) (T^[n] y)]
    nlinarith [sq_nonneg (metricNorm M (T^[n] z₀ - T^[n] y))]
  let a : ℕ → ℝ := fun k ↦ metricNorm M (δ (T^[k] z₀))
  have ha_anti : Antitone a := antitone_metricNorm_displacement_iterate hM hT z₀
  have ha_upper : ∀ (y : H) {n : ℕ}, 1 ≤ n → a n ≤ metricNorm M (δ y) +
      Real.sqrt (α / (1 - α)) * metricNorm M (z₀ - y) / Real.sqrt n := fun y {n} hn ↦ by
    by_cases hle : a n ≤ metricNorm M (δ y)
    · linarith [div_nonneg (mul_nonneg (Real.sqrt_nonneg (α / (1 - α)))
        (metricNorm_nonneg M (z₀ - y))) (Real.sqrt_nonneg (n : ℝ))]
    · push Not at hle
      have hterm_ge : ∀ k ∈ Finset.range n,
          (a n - metricNorm M (δ y)) ^ 2 ≤ metricNorm M (δ (T^[k] z₀) - δ (T^[k] y)) ^ 2 := by
        intro k hk
        have hak : a n ≤ a k := ha_anti (Finset.mem_range.mp hk).le
        have hyk : metricNorm M (δ (T^[k] y)) ≤ metricNorm M (δ y) :=
          antitone_metricNorm_displacement_iterate hM hT y (Nat.zero_le k)
        have htri : a k ≤ metricNorm M (δ (T^[k] z₀) - δ (T^[k] y)) + metricNorm M (δ (T^[k] y)) :=
          by simpa [a, sub_add_cancel] using
            metricNorm_add_le hM (δ (T^[k] z₀) - δ (T^[k] y)) (δ (T^[k] y))
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      have hsum_ge : (n : ℝ) * (a n - metricNorm M (δ y)) ^ 2 ≤
          ∑ k ∈ Finset.range n, metricNorm M (δ (T^[k] z₀) - δ (T^[k] y)) ^ 2 := by
        simpa using Finset.sum_le_sum hterm_ge
      have hcomb := (mul_le_mul_of_nonneg_left hsum_ge
        (div_pos (sub_pos.mpr hα₁) hα₀).le).trans (htele y n)
      have hsq_le : (a n - metricNorm M (δ y)) ^ 2 ≤
          (Real.sqrt (α / (1 - α)) * metricNorm M (z₀ - y) / Real.sqrt n) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (div_pos hα₀ (sub_pos.mpr hα₁)).le,
          Real.sq_sqrt hn_pos.le, le_div_iff₀ hn_pos]
        have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg hα₀.le (sub_pos.mpr hα₁).le)
        have h1 : α / (1 - α) * ((1 - α) / α * ((n : ℝ) * (a n - metricNorm M (δ y)) ^ 2)) =
            (a n - metricNorm M (δ y)) ^ 2 * n := by field_simp [hα₀.ne', (sub_pos.mpr hα₁).ne']
        linarith
      have habs := sq_le_sq.mp hsq_le
      rw [abs_of_pos (sub_pos.mpr hle), abs_of_nonneg (div_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (metricNorm_nonneg M _)) (Real.sqrt_nonneg _))] at habs
      linarith
  have ha_ge_v : ∀ k : ℕ,
      metricNorm M (δ (T^[k] z₀) - v) ^ 2 ≤ a k ^ 2 - metricNorm M v ^ 2 := fun k ↦ by
    have hpol := metricNorm_add_sq hM v (δ (T^[k] z₀) - v)
    rw [show v + (δ (T^[k] z₀) - v) = δ (T^[k] z₀) by abel] at hpol
    linarith [hv_vi' (δ (T^[k] z₀)) (subset_closure ⟨T^[k] z₀, rfl⟩)]
  have ha_tendsto : Tendsto a atTop (𝓝 (metricNorm M v)) := by
    refine tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall fun k ↦ hb.trans_le ?_, fun b hb ↦ ?_⟩
    · have habs := sq_le_sq.mp (show metricNorm M v ^ 2 ≤ a k ^ 2 by
        nlinarith [ha_ge_v k, sq_nonneg (metricNorm M (δ (T^[k] z₀) - v))])
      rwa [abs_of_nonneg (metricNorm_nonneg M _), abs_of_nonneg (metricNorm_nonneg M _)] at habs
    · set ε : ℝ := (b - metricNorm M v) / 2; have hε : 0 < ε := half_pos (sub_pos.mpr hb)
      have h2ε : metricNorm M v + ε + ε = b := by dsimp only [ε]; ring
      have hsp_max : 0 < Real.sqrt lMax + 1 := by positivity
      obtain ⟨_, ⟨y, rfl⟩, hy_dist⟩ :=
        Metric.mem_closure_iff.mp hv_mem (ε / (Real.sqrt lMax + 1)) (div_pos hε hsp_max)
      have hδy_le : metricNorm M (δ y) < metricNorm M v + ε := by
        have htri : metricNorm M (δ y) ≤ metricNorm M v + metricNorm M (δ y - v) := by
          simpa [add_sub_cancel] using metricNorm_add_le hM v (δ y - v)
        have hcmp : metricNorm M (δ y - v) ≤ Real.sqrt lMax * ‖v - δ y‖ := by
          rw [norm_sub_rev]; exact metricNorm_le_sqrt_upper_mul_norm hM (δ y - v)
        rw [dist_eq_norm] at hy_dist
        have hmul : Real.sqrt lMax * ‖v - δ y‖ < ε :=
          calc Real.sqrt lMax * ‖v - δ y‖
              ≤ (Real.sqrt lMax + 1) * ‖v - δ y‖ :=
                mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            _ < (Real.sqrt lMax + 1) * (ε / (Real.sqrt lMax + 1)) :=
                mul_lt_mul_of_pos_left hy_dist hsp_max
            _ = ε := mul_div_cancel₀ _ hsp_max.ne'
        linarith
      have hsqrt_inv : Tendsto (fun n : ℕ ↦
          Real.sqrt (α / (1 - α)) * metricNorm M (z₀ - y) / Real.sqrt n) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul _
      filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hsqrt_inv).2 ε hε] with n hn1 hnε
      linarith [ha_upper y hn1]
  have hlim_sq : Tendsto (fun k : ℕ ↦ a k ^ 2 - metricNorm M v ^ 2) atTop (𝓝 0) := by
    have h := (ha_tendsto.pow 2).sub_const (metricNorm M v ^ 2); rwa [sub_self] at h
  have hdiff_m : Tendsto (fun k : ℕ ↦ metricNorm M (δ (T^[k] z₀) - v)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp
      (squeeze_zero (fun _ ↦ sq_nonneg _) ha_ge_v hlim_sq)
    rw [Real.sqrt_zero] at h; exact h.congr fun k ↦ Real.sqrt_sq (metricNorm_nonneg M _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsp : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hM.pos_lower
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ (le_div_iff₀' hsp).mpr (sqrt_lower_mul_norm_le_metricNorm hM (δ (T^[k] z₀) - v)))
    (by simpa using hdiff_m.div_const (Real.sqrt lMin))

/-- Along any Picard orbit of an $M$-averaged operator $T$, the weighted displacement norms
$\|T(T^k(z_0)) - T^k(z_0)\|_M$ converge to $\|v\|_M$, where $v = \mathrm{metricForwardDrift}\,M\,T$.
-/
theorem tendsto_metricNorm_displacement_iterate [CompleteSpace H]
    (hM : IsMetricOperator M lMin lMax) (hT : IsMetricAveraged M α T) (z₀ : H) :
    Tendsto (fun k : ℕ ↦ metricNorm M (T (T^[k] z₀) - T^[k] z₀)) atTop
      (𝓝 (metricNorm M (metricForwardDrift M T))) :=
  ((continuous_metricNorm M).tendsto _).comp (tendsto_displacement_iterate hM hT z₀)

/-- **Ray invariance of attained forward drift**: if $T$ is $M$-averaged and $T(z) - z$ attains
`metricForwardDrift M T`, then $T(z + t v) - (z + t v) = v$ for every $t \ge 0$. -/
theorem displacement_add_smul_metricForwardDrift [CompleteSpace H]
    (hM : IsMetricOperator M lMin lMax) (hT : IsMetricAveraged M α T) {z : H}
    (hz : T z - z = metricForwardDrift M T) {t : ℝ} (ht : 0 ≤ t) :
    T (z + t • metricForwardDrift M T) - (z + t • metricForwardDrift M T) =
      metricForwardDrift M T := by
  let δ : H → H := fun x ↦ T x - x; set C : Set H := closure (Set.range δ)
  set v : H := metricForwardDrift M T; have hne : C.Nonempty := ⟨δ 0, subset_closure ⟨0, rfl⟩⟩
  have hconv : Convex ℝ C := convex_closure_range_displacement_of_isMetricNonexpansive hM
    (IsMetricAveraged.isMetricNonexpansive hM hT)
  have hvi := (metricProj_spec hM hne isClosed_closure hconv 0).2 (δ (z + t • v))
    (subset_closure ⟨z + t • v, rfl⟩)
  change ⟪M (0 - v), δ (z + t • v) - v⟫_ℝ ≤ 0 at hvi
  rw [zero_sub, map_neg, inner_neg_left, hM.inner_symm] at hvi
  have hcoco := (isMetricAveraged_iff_cocoercive hM hT.1).mp hT (z + t • v) z
  rw [show (z + t • v) - z = t • v by abel, real_inner_smul_left,
    show (T z - z) - (T (z + t • v) - (z + t • v)) = -(δ (z + t • v) - v) by
      dsimp only [δ]; rw [hz]; abel, map_neg, inner_neg_right] at hcoco
  have hrhs_le : t * -⟪v, M (δ (z + t • v) - v)⟫_ℝ ≤ 0 := by nlinarith
  have hpos : 0 < 1 / (2 * α) := one_div_pos.mpr (mul_pos zero_lt_two hT.1.1)
  have heq := sub_eq_zero.mp ((metricNorm_eq_zero_iff hM).mp (sq_eq_zero_iff.mp
    (le_antisymm (by nlinarith) (sq_nonneg _))))
  rwa [hz] at heq

/-- **Characterization of zero attained forward drift**: for an $M$-averaged operator $T$ on a real
Hilbert space, `metricForwardDrift M T = 0` and `metricForwardDrift M T ∈ range (T - id)` hold
simultaneously if and only if $\mathrm{Fix}(T) \ne \emptyset$. -/
theorem metricForwardDrift_eq_zero_and_mem_range_iff_fixedPoints_nonempty [CompleteSpace H]
    (hM : IsMetricOperator M lMin lMax) (hT : IsMetricAveraged M α T) :
    metricForwardDrift M T = 0 ∧ metricForwardDrift M T ∈ Set.range (fun z : H ↦ T z - z) ↔
      (Function.fixedPoints T).Nonempty := by
  constructor
  · rintro ⟨hv0, z, hz⟩; rw [hv0] at hz; exact ⟨z, sub_eq_zero.mp hz⟩
  · rintro ⟨z, hz⟩
    have h0_range : (0 : H) ∈ Set.range (fun w : H ↦ T w - w) :=
      ⟨z, by dsimp only; rw [hz.eq, sub_self]⟩
    set C : Set H := closure (Set.range (fun w : H ↦ T w - w))
    have h0C : (0 : H) ∈ C := subset_closure h0_range
    have hconv : Convex ℝ C := convex_closure_range_displacement_of_isMetricNonexpansive hM
      (IsMetricAveraged.isMetricNonexpansive hM hT)
    have hnorm := metricNorm_sub_metricProj_eq_metricInfDist hM ⟨0, h0C⟩ isClosed_closure hconv 0
    rw [metricInfDist_of_mem M h0C, zero_sub, metricNorm_neg] at hnorm
    have hv0 : metricForwardDrift M T = 0 := (metricNorm_eq_zero_iff hM).mp hnorm
    exact ⟨hv0, hv0 ▸ h0_range⟩

/-- **Unbounded approximate-drift sequence when $\mathrm{Fix}(T) = \emptyset$**: in a
finite-dimensional real Hilbert space, if $T$ is $M$-averaged and has no fixed points, there exists
a sequence $(z_j)$ with $\|z_j\| \to \infty$ and
$T(z_j) - z_j \to \mathrm{metricForwardDrift}\,M\,T$. -/
theorem exists_norm_tendsto_atTop_and_displacement_tendsto [FiniteDimensional ℝ H]
    (hM : IsMetricOperator M lMin lMax) (hT : IsMetricAveraged M α T)
    (hfix : Function.fixedPoints T = ∅) :
    ∃ z : ℕ → H, Tendsto (fun j ↦ ‖z j‖) atTop atTop ∧
      Tendsto (fun j ↦ T (z j) - z j) atTop (𝓝 (metricForwardDrift M T)) := by
  let δ : H → H := fun x ↦ T x - x; set v : H := metricForwardDrift M T
  by_cases hatt : v ∈ Set.range δ
  · obtain ⟨z₀, hz₀⟩ := hatt
    have hv_ne : v ≠ 0 := fun hv0 ↦
      ((metricForwardDrift_eq_zero_and_mem_range_iff_fixedPoints_nonempty hM hT).mp
        ⟨hv0, ⟨z₀, hz₀⟩⟩).ne_empty hfix
    refine ⟨fun j : ℕ ↦ z₀ + (j : ℝ) • v, tendsto_atTop_atTop.mpr fun R ↦ ?_,
      tendsto_const_nhds.congr fun j ↦
        (displacement_add_smul_metricForwardDrift hM hT hz₀ (Nat.cast_nonneg j)).symm⟩
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    obtain ⟨N, hN⟩ := exists_nat_gt ((R + ‖z₀‖) / ‖v‖); refine ⟨N, fun j hj ↦ ?_⟩
    have hmul : R + ‖z₀‖ ≤ (j : ℝ) * ‖v‖ :=
      (div_le_iff₀ hv_pos).mp (hN.le.trans (Nat.cast_le.mpr hj))
    have htri : (j : ℝ) * ‖v‖ ≤ ‖z₀ + (j : ℝ) • v‖ + ‖z₀‖ := by
      simpa [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg j)] using
        norm_sub_le (z₀ + (j : ℝ) • v) z₀
    linarith
  · set C : Set H := closure (Set.range δ)
    have hne : C.Nonempty := ⟨δ 0, subset_closure ⟨0, rfl⟩⟩
    have hconv : Convex ℝ C := convex_closure_range_displacement_of_isMetricNonexpansive hM
      (IsMetricAveraged.isMetricNonexpansive hM hT)
    have hv_cl : v ∈ C := metricProj_mem hM hne isClosed_closure hconv 0
    have hδ_cont : Continuous δ := (IsMetricAveraged.continuous hM hT).sub continuous_id
    have hex_outside : ∀ j : ℕ, ∃ w : H, (j : ℝ) ≤ ‖w‖ ∧ ‖δ w - v‖ < 1 / ((j : ℝ) + 1) := by
      intro j; by_contra hnone; push Not at hnone
      have hsub_ball : ∀ n : ℕ, ∃ w ∈ Metric.closedBall (0 : H) j,
          ‖δ w - v‖ < 1 / ((j : ℝ) + 1) / ((n : ℝ) + 1) := fun n ↦ by
        obtain ⟨_, ⟨w, rfl⟩, hw_dist⟩ := Metric.mem_closure_iff.mp hv_cl
          (1 / ((j : ℝ) + 1) / ((n : ℝ) + 1)) (by positivity)
        rw [dist_eq_norm, norm_sub_rev] at hw_dist
        have hlt1 : ‖δ w - v‖ < 1 / ((j : ℝ) + 1) := hw_dist.trans_le
          (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        have hw_le : ‖w‖ < (j : ℝ) := by
          by_contra hge; push Not at hge; exact not_le_of_gt hlt1 (hnone w hge)
        exact ⟨w, by rw [Metric.mem_closedBall, dist_zero_right]; exact hw_le.le, hw_dist⟩
      choose u hu_ball hu_dist using hsub_ball
      obtain ⟨wStar, _, φ, hφ_mono, hφ_lim⟩ :=
        (isCompact_closedBall (0 : H) j).tendsto_subseq hu_ball
      have hδ_lim2 : Tendsto (fun n ↦ δ (u (φ n))) atTop (𝓝 v) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hu_dist (φ n)).le) ?_
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
          ((tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).comp
            hφ_mono.tendsto_atTop)).const_mul (1 / ((j : ℝ) + 1))
      exact hatt ⟨wStar, tendsto_nhds_unique ((hδ_cont.tendsto wStar).comp hφ_lim) hδ_lim2⟩
    choose z hz_norm hz_dist using hex_outside
    refine ⟨z, tendsto_atTop_atTop.mpr fun R ↦ ?_, tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ (hz_dist j).le)
        ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
          tendsto_natCast_atTop_atTop)).congr fun j ↦ (one_div ((j : ℝ) + 1)).symm)⟩
    obtain ⟨N, hN⟩ := exists_nat_ge R
    exact ⟨N, fun j hj ↦ hN.trans ((Nat.cast_le.mpr hj).trans (hz_norm j))⟩

end AveragedForwardDrift

end ForwardDrift

/-! ### Filter-Indexed Painlevé–Kuratowski Set Convergence, Distance Uniformity, and Proper Faces -/

section PainleveKuratowskiAndFaces

section TopologicalSetLimits

variable {X ι : Type*} [TopologicalSpace X]

/-- The **Painlevé–Kuratowski inner limit** $\liminf_l C_i$ of a set family along a filter $l$. -/
def setInnerLimit (C : ι → Set X) (l : Filter ι) : Set X :=
  {x | ∀ V ∈ 𝓝 x, ∀ᶠ i in l, (V ∩ C i).Nonempty}

/-- Definitional unfolding of `setInnerLimit`. -/
theorem setInnerLimit_def (C : ι → Set X) (l : Filter ι) :
    setInnerLimit C l = {x | ∀ V ∈ 𝓝 x, ∀ᶠ i in l, (V ∩ C i).Nonempty} := rfl

/-- Membership characterization for `setInnerLimit`. -/
@[simp, grind =]
theorem mem_setInnerLimit_iff {C : ι → Set X} {l : Filter ι} {x : X} :
    x ∈ setInnerLimit C l ↔ ∀ V ∈ 𝓝 x, ∀ᶠ i in l, (V ∩ C i).Nonempty := Iff.rfl

/-- The Painlevé–Kuratowski inner limit is always closed. -/
theorem isClosed_setInnerLimit (C : ι → Set X) (l : Filter ι) : IsClosed (setInnerLimit C l) := by
  rw [← closure_subset_iff_isClosed]; intro x hx V hV
  obtain ⟨U, hUV, hU_open, hxU⟩ := mem_nhds_iff.mp hV
  obtain ⟨y, hyU, hy_mem⟩ := mem_closure_iff.mp hx U hU_open hxU
  exact (hy_mem U (hU_open.mem_nhds hyU)).mono fun i ⟨w, hwU, hwC⟩ ↦ ⟨w, hUV hwU, hwC⟩

/-- The **Painlevé–Kuratowski outer limit** $\limsup_l C_i$ of a set family along a filter $l$. -/
def setOuterLimit (C : ι → Set X) (l : Filter ι) : Set X :=
  {x | ∀ V ∈ 𝓝 x, ∃ᶠ i in l, (V ∩ C i).Nonempty}

/-- Definitional unfolding of `setOuterLimit`. -/
theorem setOuterLimit_def (C : ι → Set X) (l : Filter ι) :
    setOuterLimit C l = {x | ∀ V ∈ 𝓝 x, ∃ᶠ i in l, (V ∩ C i).Nonempty} := rfl

/-- Membership characterization for `setOuterLimit`. -/
@[simp, grind =]
theorem mem_setOuterLimit_iff {C : ι → Set X} {l : Filter ι} {x : X} :
    x ∈ setOuterLimit C l ↔ ∀ V ∈ 𝓝 x, ∃ᶠ i in l, (V ∩ C i).Nonempty := Iff.rfl

/-- The Painlevé–Kuratowski outer limit is always closed. -/
theorem isClosed_setOuterLimit (C : ι → Set X) (l : Filter ι) : IsClosed (setOuterLimit C l) := by
  rw [← closure_subset_iff_isClosed]; intro x hx V hV
  obtain ⟨U, hUV, hU_open, hxU⟩ := mem_nhds_iff.mp hV
  obtain ⟨y, hyU, hy_mem⟩ := mem_closure_iff.mp hx U hU_open hxU
  exact (hy_mem U (hU_open.mem_nhds hyU)).mono fun i ⟨w, hwU, hwC⟩ ↦ ⟨w, hUV hwU, hwC⟩

/-- Along any nontrivial filter $l$, the inner limit is contained in the outer limit. -/
theorem setInnerLimit_subset_setOuterLimit (C : ι → Set X) (l : Filter ι) [l.NeBot] :
    setInnerLimit C l ⊆ setOuterLimit C l := fun _ hx V hV ↦ (hx V hV).frequently

/-- **Painlevé–Kuratowski set convergence** $C_i \to F$ along a filter $l$. -/
def PainleveKuratowskiTendsto (C : ι → Set X) (l : Filter ι) (F : Set X) : Prop :=
  setInnerLimit C l = F ∧ setOuterLimit C l = F

/-- Definitional unfolding of `PainleveKuratowskiTendsto`. -/
theorem painleveKuratowskiTendsto_def (C : ι → Set X) (l : Filter ι) (F : Set X) :
    PainleveKuratowskiTendsto C l F ↔ setInnerLimit C l = F ∧ setOuterLimit C l = F := Iff.rfl

/-- Unfolding characterization of `PainleveKuratowskiTendsto`. -/
@[simp, grind =]
theorem painleveKuratowskiTendsto_iff {C : ι → Set X} {l : Filter ι} {F : Set X} :
    PainleveKuratowskiTendsto C l F ↔ setInnerLimit C l = F ∧ setOuterLimit C l = F := Iff.rfl

/-- Every Painlevé–Kuratowski limit set is closed. -/
theorem PainleveKuratowskiTendsto.isClosed {C : ι → Set X} {l : Filter ι} {F : Set X}
    (h : PainleveKuratowskiTendsto C l F) : IsClosed F := h.1 ▸ isClosed_setInnerLimit C l

/-- Sandwich criterion for Painlevé–Kuratowski set convergence along a nontrivial filter. -/
theorem painleveKuratowskiTendsto_of_subset {C : ι → Set X} {l : Filter ι} [l.NeBot] {F : Set X}
    (hF_sub : F ⊆ setInnerLimit C l) (hsub_F : setOuterLimit C l ⊆ F) :
    PainleveKuratowskiTendsto C l F := by
  have hin_out := setInnerLimit_subset_setOuterLimit C l
  exact ⟨Subset.antisymm (hin_out.trans hsub_F) hF_sub,
    Subset.antisymm hsub_F (hF_sub.trans hin_out)⟩

/-- A constant closed set converges to itself in the Painlevé–Kuratowski sense along any
nontrivial filter. -/
theorem painleveKuratowskiTendsto_const {l : Filter ι} [l.NeBot] {F : Set X} (hF : IsClosed F) :
    PainleveKuratowskiTendsto (fun _ ↦ F) l F := by
  refine painleveKuratowskiTendsto_of_subset
    (fun x hx _ hV ↦ Eventually.of_forall fun _ ↦ ⟨x, mem_of_mem_nhds hV, hx⟩) fun x hx ↦ ?_
  rw [← hF.closure_eq, mem_closure_iff_nhds]; exact fun V hV ↦ (hx V hV).exists.choose_spec

/-- Singleton sets $\{p_i\}$ converge to $\{x\}$ in the Painlevé–Kuratowski sense along a
nontrivial Hausdorff-space filter whenever $p_i \to x$. -/
theorem painleveKuratowskiTendsto_singleton [T2Space X] {p : ι → X} {l : Filter ι} [l.NeBot]
    {x : X} (hp : Tendsto p l (𝓝 x)) : PainleveKuratowskiTendsto (fun i ↦ {p i}) l {x} := by
  refine painleveKuratowskiTendsto_of_subset
    (by rintro _ rfl V hV; exact (hp.eventually hV).mono fun i hi ↦ ⟨p i, hi, rfl⟩) fun y hy ↦ ?_
  rw [mem_singleton_iff]; by_contra hne
  obtain ⟨U, V, hU_open, hV_open, hyU, hxV, hdisj⟩ := t2_separation hne
  obtain ⟨i, ⟨_, hwU, rfl⟩, hiV⟩ :=
    ((hy U (hU_open.mem_nhds hyU)).and_eventually (hp.eventually (hV_open.mem_nhds hxV))).exists
  exact Set.disjoint_left.mp hdisj hwU hiV

end TopologicalSetLimits

section MetricDistanceConvergence

variable {X ι : Type*} [PseudoMetricSpace X]

/-- If $C_i \to F$ in the Painlevé–Kuratowski sense with $F \ne \emptyset$, then $C_i$ is
eventually nonempty along $l$. -/
theorem eventually_nonempty_of_painleveKuratowskiTendsto {C : ι → Set X} {l : Filter ι}
    {F : Set X} (hPK : PainleveKuratowskiTendsto C l F) (hF : F.Nonempty) :
    ∀ᶠ i in l, (C i).Nonempty := by
  obtain ⟨x, hx⟩ := hF; rw [← hPK.1] at hx
  exact (hx Set.univ univ_mem).mono fun i ⟨w, _, hw⟩ ↦ ⟨w, hw⟩

/-- **Pointwise distance convergence under Painlevé–Kuratowski convergence**: in a proper
pseudometric space, if $C_i \to F$ in the Painlevé–Kuratowski sense and $F \ne \emptyset$, then
$\mathrm{dist}(z, C_i) \to \mathrm{dist}(z, F)$ for every $z \in X$. -/
theorem tendsto_infDist_of_painleveKuratowskiTendsto [ProperSpace X] {C : ι → Set X}
    {l : Filter ι} {F : Set X} (hPK : PainleveKuratowskiTendsto C l F) (hF : F.Nonempty) (z : X) :
    Tendsto (fun i ↦ Metric.infDist z (C i)) l (𝓝 (Metric.infDist z F)) := by
  set d := Metric.infDist z F
  obtain ⟨y₀, hy₀F, hd_eq⟩ := hPK.isClosed.exists_infDist_eq_dist hF z
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · by_cases ha0 : a < 0
    · exact Eventually.of_forall fun _ ↦ ha0.trans_le Metric.infDist_nonneg
    · push Not at ha0; set ε : ℝ := (d - a) / 2
      have hε : 0 < ε := half_pos (sub_pos.mpr ha)
      have haε_lt : a + ε < d := by dsimp only [ε]; linarith
      set K : Set X := Metric.closedBall z (a + ε)
      have hmiss : ∀ x : X, ∃ r > 0, x ∈ K → ∀ᶠ i in l, Metric.ball x r ∩ C i = ∅ := fun x ↦ by
        by_cases hxK : x ∈ K
        · have hx_notF : x ∉ F := fun hxF ↦ by
            rw [Metric.mem_closedBall, dist_comm] at hxK
            linarith [Metric.infDist_le_dist_of_mem (x := z) hxF]
          rw [← hPK.2] at hx_notF
          simp only [mem_setOuterLimit_iff, not_forall, Filter.not_frequently,
            Set.not_nonempty_iff_eq_empty] at hx_notF
          obtain ⟨V, hV_nhds, hV_ev⟩ := hx_notF
          obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
          exact ⟨r, hr_pos, fun _ ↦ hV_ev.mono fun i hi ↦
            Set.eq_empty_of_subset_empty ((Set.inter_subset_inter_left _ hr_sub).trans hi.subset)⟩
        · exact ⟨1, zero_lt_one, fun h ↦ (hxK h).elim⟩
      choose r hr_pos hr_ev using hmiss
      obtain ⟨t, htK, hcover_K⟩ := (isCompact_closedBall z (a + ε)).elim_nhds_subcover
        (fun x ↦ Metric.ball x (r x)) fun x _ ↦ Metric.ball_mem_nhds x (hr_pos x)
      filter_upwards [eventually_nonempty_of_painleveKuratowskiTendsto hPK hF,
        (Filter.eventually_all_finset t).mpr fun x hx ↦ hr_ev x (htK x hx)] with i hi_ne hi_miss
      have hge : a + ε ≤ Metric.infDist z (C i) := by
        rw [Metric.le_infDist hi_ne]; intro w hwC; by_contra hlt; push Not at hlt
        have hw_cov := hcover_K (by rw [Metric.mem_closedBall, dist_comm]; exact hlt.le)
        rw [Set.mem_iUnion₂] at hw_cov; obtain ⟨x, hxt, hwx⟩ := hw_cov
        exact Set.eq_empty_iff_forall_notMem.mp (hi_miss x hxt) w ⟨hwx, hwC⟩
      linarith
  · set ε : ℝ := b - d; have hy₀_in : y₀ ∈ setInnerLimit C l := hPK.1.symm ▸ hy₀F
    filter_upwards [hy₀_in (Metric.ball y₀ ε) (Metric.ball_mem_nhds y₀ (sub_pos.mpr hb))]
      with i ⟨w, hwB, hwC⟩
    rw [Metric.mem_ball, dist_comm] at hwB
    calc Metric.infDist z (C i) ≤ dist z w := Metric.infDist_le_dist_of_mem hwC
      _ ≤ dist z y₀ + dist y₀ w := dist_triangle z y₀ w
      _ < d + ε := by rw [← hd_eq]; linarith
      _ = b := by dsimp only [ε]; ring

/-- **Rockafellar–Wets uniform distance convergence on bounded sets**: in a proper pseudometric
space, if $C_i \to F$ in the Painlevé–Kuratowski sense with $F \ne \emptyset$, then
$z \mapsto \mathrm{dist}(z, C_i)$ converges uniformly to $z \mapsto \mathrm{dist}(z, F)$ on every
bounded set $S \subseteq X$. -/
theorem tendstoUniformlyOn_infDist_of_painleveKuratowskiTendsto [ProperSpace X]
    {C : ι → Set X} {l : Filter ι} {F : Set X}
    (hPK : PainleveKuratowskiTendsto C l F) (hF : F.Nonempty)
    {S : Set X} (hS : Bornology.IsBounded S) :
    TendstoUniformlyOn (fun i z ↦ Metric.infDist z (C i)) (fun z ↦ Metric.infDist z F) l S := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨t, ht_fin, hcov⟩ :=
    Metric.totallyBounded_iff.mp hS.isCompact_closure.totallyBounded (ε / 3) (by positivity)
  have hev_pts : ∀ᶠ i in l, ∀ y ∈ t,
      dist (Metric.infDist y F) (Metric.infDist y (C i)) < ε / 3 :=
    ht_fin.eventually_all.mpr fun y _ ↦ ((Metric.tendsto_nhds.mp
      (tendsto_infDist_of_painleveKuratowskiTendsto hPK hF y)) (ε / 3) (by positivity)).mono
      fun _ hi ↦ by rwa [dist_comm]
  refine hev_pts.mono fun i hi x hxS ↦ ?_
  have hx_cov := hcov (subset_closure hxS); rw [Set.mem_iUnion₂] at hx_cov
  obtain ⟨y, hyt, hxy⟩ := hx_cov; rw [Metric.mem_ball] at hxy
  have hlipF : |Metric.infDist x F - Metric.infDist y F| ≤ dist x y := by
    simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt F).dist_le_mul x y
  have hlipC : |Metric.infDist y (C i) - Metric.infDist x (C i)| ≤ dist x y := by
    rw [dist_comm]; simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt (C i)).dist_le_mul y x
  have hmid : |Metric.infDist y F - Metric.infDist y (C i)| < ε / 3 := by
    simpa [Real.dist_eq] using hi y hyt
  rw [Real.dist_eq]
  have h1 := abs_add_le (Metric.infDist x F - Metric.infDist y F)
    (Metric.infDist y F - Metric.infDist x (C i))
  have h2 := abs_add_le (Metric.infDist y F - Metric.infDist y (C i))
    (Metric.infDist y (C i) - Metric.infDist x (C i))
  simp only [sub_add_sub_cancel] at h1 h2; linarith

/-- **Convergence of infimal distance over a nonempty bounded set**: under the assumptions of
`tendstoUniformlyOn_infDist_of_painleveKuratowskiTendsto`, if $S$ is nonempty and bounded, then
$\inf_{z \in S} \mathrm{dist}(z, C_i) \to \inf_{z \in S} \mathrm{dist}(z, F)$. -/
theorem tendsto_sInf_infDist_of_painleveKuratowskiTendsto [ProperSpace X]
    {C : ι → Set X} {l : Filter ι} {F : Set X}
    (hPK : PainleveKuratowskiTendsto C l F) (hF : F.Nonempty)
    {S : Set X} (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S) :
    Tendsto (fun i ↦ sInf ((fun z ↦ Metric.infDist z (C i)) '' S)) l
      (𝓝 (sInf ((fun z ↦ Metric.infDist z F) '' S))) := by
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_infDist_of_painleveKuratowskiTendsto hPK hF hS_bdd)
  rw [Metric.tendsto_nhds]; intro ε hε
  refine (hunif (ε / 2) (half_pos hε)).mono fun i hi ↦ ?_
  have hbddC : BddBelow ((fun z ↦ Metric.infDist z (C i)) '' S) :=
    ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ Metric.infDist_nonneg⟩
  have hbddF : BddBelow ((fun z ↦ Metric.infDist z F) '' S) :=
    ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ Metric.infDist_nonneg⟩
  have h1 : sInf ((fun z ↦ Metric.infDist z (C i)) '' S) - ε / 2 ≤
      sInf ((fun z ↦ Metric.infDist z F) '' S) := by
    refine le_csInf (hS_ne.image _) ?_; rintro _ ⟨z, hzS, rfl⟩; dsimp only
    have hz := hi z hzS; rw [Real.dist_eq] at hz
    have hle : sInf ((fun z ↦ Metric.infDist z (C i)) '' S) ≤ Metric.infDist z (C i) :=
      csInf_le hbddC ⟨z, hzS, rfl⟩
    linarith [(abs_lt.mp hz).1]
  have h2 : sInf ((fun z ↦ Metric.infDist z F) '' S) - ε / 2 ≤
      sInf ((fun z ↦ Metric.infDist z (C i)) '' S) := by
    refine le_csInf (hS_ne.image _) ?_; rintro _ ⟨z, hzS, rfl⟩; dsimp only
    have hz := hi z hzS; rw [Real.dist_eq] at hz
    have hle : sInf ((fun z ↦ Metric.infDist z F) '' S) ≤ Metric.infDist z F :=
      csInf_le hbddF ⟨z, hzS, rfl⟩
    linarith [(abs_lt.mp hz).2]
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end MetricDistanceConvergence

section ProperFaces

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset $F \subseteq E$ is a **proper face** of $C \subseteq E$ if $F$ is nonempty, strictly
contained in $C$, convex, and an extreme subset of $C$. -/
def IsProperFace (C F : Set E) : Prop := F.Nonempty ∧ F ⊂ C ∧ Convex ℝ F ∧ IsExtreme ℝ C F

/-- Definitional unfolding of `IsProperFace`. -/
theorem isProperFace_def (C F : Set E) :
    IsProperFace C F ↔ F.Nonempty ∧ F ⊂ C ∧ Convex ℝ F ∧ IsExtreme ℝ C F := Iff.rfl

/-- Unfolding characterization of `IsProperFace`. -/
@[simp, grind =]
theorem isProperFace_iff {C F : Set E} :
    IsProperFace C F ↔ F.Nonempty ∧ F ⊂ C ∧ Convex ℝ F ∧ IsExtreme ℝ C F := Iff.rfl

/-- Nonemptiness projection for `IsProperFace`. -/
theorem IsProperFace.nonempty {C F : Set E} (h : IsProperFace C F) : F.Nonempty := h.1

/-- Strict-inclusion projection for `IsProperFace`. -/
theorem IsProperFace.ssubset {C F : Set E} (h : IsProperFace C F) : F ⊂ C := h.2.1

/-- Convexity projection for `IsProperFace`. -/
theorem IsProperFace.convex {C F : Set E} (h : IsProperFace C F) : Convex ℝ F := h.2.2.1

/-- Extremality projection for `IsProperFace`. -/
theorem IsProperFace.isExtreme {C F : Set E} (h : IsProperFace C F) : IsExtreme ℝ C F := h.2.2.2

/-- For distinct points $a \ne b$ in a real vector space, the singleton endpoint $\{b\}$ is a
proper face of the closed segment $[a, b]$. -/
theorem isProperFace_singleton_right_segment {a b : E} (hab : a ≠ b) :
    IsProperFace (segment ℝ a b) {b} := by
  have hinj : ∀ {θ₁ θ₂ : ℝ}, a + θ₁ • (b - a) = a + θ₂ • (b - a) → θ₁ = θ₂ := fun {θ₁ θ₂} heq ↦ by
    have h1 : (θ₁ - θ₂) • (b - a) = 0 := by
      rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel heq)
    exact (smul_eq_zero.mp h1).elim sub_eq_zero.mp fun hba ↦ (hab (sub_eq_zero.mp hba).symm).elim
  refine ⟨singleton_nonempty b, ssubset_iff_subset_ne.mpr
    ⟨singleton_subset_iff.mpr (right_mem_segment ℝ a b), fun heq ↦
      hab (mem_singleton_iff.mp (heq ▸ left_mem_segment ℝ a b))⟩, convex_singleton b, ?_⟩
  rw [isExtreme_singleton, (convex_segment a b).mem_extremePoints_iff_convex_sdiff]
  refine ⟨right_mem_segment ℝ a b, fun x ⟨hx_seg, hxb⟩ y ⟨hy_seg, hyb⟩ u v hu hv huv ↦ ?_⟩
  rw [segment_eq_image'] at hx_seg hy_seg
  obtain ⟨θ₁, ⟨hθ₁_0, hθ₁_1⟩, rfl⟩ := hx_seg; obtain ⟨θ₂, ⟨hθ₂_0, hθ₂_1⟩, rfl⟩ := hy_seg
  have hθ₁_lt : θ₁ < 1 := lt_of_le_of_ne hθ₁_1 fun h1 ↦ hxb <| by simp [h1]
  have hθ₂_lt : θ₂ < 1 := lt_of_le_of_ne hθ₂_1 fun h1 ↦ hyb <| by simp [h1]
  have hcomb : u • (a + θ₁ • (b - a)) + v • (a + θ₂ • (b - a)) =
      a + (u * θ₁ + v * θ₂) • (b - a) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
    calc u • a + (u * θ₁) • (b - a) + (v • a + (v * θ₂) • (b - a))
        = (u + v) • a + ((u * θ₁) • (b - a) + (v * θ₂) • (b - a)) := by rw [add_smul]; abel
      _ = a + ((u * θ₁) • (b - a) + (v * θ₂) • (b - a)) := by rw [huv, one_smul]
  have hθ_lt : u * θ₁ + v * θ₂ < 1 := by
    by_cases hu0 : u = 0
    · have hv1 : v = 1 := by linarith
      subst hu0; subst hv1; linarith
    · linarith [mul_lt_mul_of_pos_left hθ₁_lt (lt_of_le_of_ne hu (Ne.symm hu0)),
        mul_le_mul_of_nonneg_left hθ₂_lt.le hv]
  refine ⟨(convex_segment a b) (by rw [segment_eq_image']; exact ⟨θ₁, ⟨hθ₁_0, hθ₁_1⟩, rfl⟩)
    (by rw [segment_eq_image']; exact ⟨θ₂, ⟨hθ₂_0, hθ₂_1⟩, rfl⟩) hu hv huv, ?_⟩
  rw [mem_singleton_iff, hcomb]
  exact fun heq ↦ hθ_lt.ne (hinj (heq.trans (by rw [one_smul]; abel)))

end ProperFaces

end PainleveKuratowskiAndFaces

end Papers.arxiv_2609_09449
