module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Millen Kanabar, Michael Gastpar, "Minimax
   bounds for watermarked and masked recursive discrete distribution estimation",
   arXiv:2608.31091 (v1), https://arxiv.org/abs/2608.31091v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_31091.LinearEstimators
public import Papers.arxiv_2608_31091.Discussion

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Deterministic Watermark Estimator and Conditional MSE Bound (Theorem 2 Preliminaries)

Formalizes the per-stage and cumulative watermarked effective sample sizes (`watermarkStageWeight`,
`watermarkCumWeight`), the debiased watermark-weighted intermediate estimator `watermarkIntVec`,
the deterministic recursive watermarked estimator `watermarkDetEst`, batch disintegration over
watermarks, and the single-stage conditional $\ell_2^2$ risk recursion.

## Main declarations

* `Papers.arxiv_2608_31091.watermarkStageWeight`,
  `Papers.arxiv_2608_31091.watermarkCumWeight`: per-stage and cumulative watermarked effective
  sample sizes $n_i \alpha_i^2 (1 + \chi^2(Q_1 \Vert \bar{Q}_{\alpha_i}))$.
* `Papers.arxiv_2608_31091.watermarkIntVec`,
  `Papers.arxiv_2608_31091.watermarkDetEst`: deterministic recursive watermarked estimator
  combining the previous estimate with the debiased watermark-weighted intermediate estimate and
  projecting onto $\Delta_k$ via `simplexProj`.
* `Papers.arxiv_2608_31091.integral_watermarkBatchMeasure_eq_pi`,
  `Papers.arxiv_2608_31091.integral_watermarkIntVec_apply`,
  `Papers.arxiv_2608_31091.integral_l2Sq_watermarkIntVec_le`,
  `Papers.arxiv_2608_31091.watermarkDetEst_succ_cond_mse_le`: batch disintegration over
  watermarks, unbiasedness and conditional variance of `watermarkIntVec`, and single-stage
  conditional $\ell_2^2$ risk recursion.

## Source correspondence

* `watermarking_arxiv.tex` (`arXiv:2608.31091v1`):
  Appendix B.2 (lines 413–445).

## Formalization Notes

None for the projected adaptive recursion formalized here; see
`Papers/arxiv_2608_31091/WatermarkErrata.lean` and `README.md#formalization-notes` for
counterexamples to the unprojected fallback estimator in the source proof.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators unitInterval

namespace Papers.arxiv_2608_31091

/-! ### Stage weights, cumulative weights, and deterministic watermark estimator -/

section DeterministicEstimator

/-- Per-stage watermarked effective sample weight
$n_i \alpha_i^2 (1 + \chi^2(Q_1 \Vert \bar{Q}_{\alpha_i}))$. -/
noncomputable def watermarkStageWeight (n : ℕ → ℕ) (α : ℕ → unitInterval) {kW : ℕ}
    (Q₀ Q₁ : Simplex kW) (i : ℕ) : ℝ :=
  (n i : ℝ) * (α i : ℝ) ^ 2 *
    (1 + (chiSqSimplex Q₁ (watermarkMarginal (α i) Q₀ Q₁)).toReal)

/-- Unfolding formula for `watermarkStageWeight`. -/
lemma watermarkStageWeight_def (n : ℕ → ℕ) (α : ℕ → unitInterval) {kW : ℕ}
    (Q₀ Q₁ : Simplex kW) (i : ℕ) :
    watermarkStageWeight n α Q₀ Q₁ i =
      (n i : ℝ) * (α i : ℝ) ^ 2 *
        (1 + (chiSqSimplex Q₁ (watermarkMarginal (α i) Q₀ Q₁)).toReal) := by rfl

/-- Every per-stage watermarked weight is nonnegative. -/
lemma watermarkStageWeight_nonneg (n : ℕ → ℕ) (α : ℕ → unitInterval) {kW : ℕ}
    (Q₀ Q₁ : Simplex kW) (i : ℕ) : 0 ≤ watermarkStageWeight n α Q₀ Q₁ i :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (add_nonneg zero_le_one ENNReal.toReal_nonneg)

/-- When `(α 0 : ℝ) = 1`, the stage-`0` watermarked weight equals `(n 0 : ℝ)`. -/
lemma watermarkStageWeight_zero_of_alpha_one (n : ℕ → ℕ) (α : ℕ → unitInterval) {kW : ℕ}
    (Q₀ Q₁ : Simplex kW) (hα0 : (α 0 : ℝ) = 1) :
    watermarkStageWeight n α Q₀ Q₁ 0 = (n 0 : ℝ) := by
  have hm0 : watermarkMarginal (α 0) Q₀ Q₁ = Q₁ := Subtype.ext (funext fun w ↦ by
    rw [watermarkMarginal_apply, hα0]; ring)
  have hchi0 : (chiSqSimplex Q₁ (watermarkMarginal (α 0) Q₀ Q₁)).toReal = 0 := by
    rw [hm0, chiSqSimplex_def, chiSqDiv_self, ENNReal.toReal_zero]
  rw [watermarkStageWeight_def, hα0, hchi0]; ring

/-- When `(α i : ℝ) = 0`, the stage-`i` watermarked weight vanishes. -/
lemma watermarkStageWeight_eq_zero_of_alpha_zero (n : ℕ → ℕ) (α : ℕ → unitInterval) {kW : ℕ}
    (Q₀ Q₁ : Simplex kW) {i : ℕ} (hα : (α i : ℝ) = 0) :
    watermarkStageWeight n α Q₀ Q₁ i = 0 := by
  rw [watermarkStageWeight_def, hα]; ring

/-- Cumulative watermarked effective sample weight up to stage `t`,
$\sum_{i=0}^t n_i \alpha_i^2 (1 + \chi^2(Q_1 \Vert \bar{Q}_{\alpha_i}))$. -/
noncomputable def watermarkCumWeight (n : ℕ → ℕ) (α : ℕ → unitInterval) {kW : ℕ}
    (Q₀ Q₁ : Simplex kW) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (t + 1), watermarkStageWeight n α Q₀ Q₁ i

/-- Unfolding formula for `watermarkCumWeight`. -/
lemma watermarkCumWeight_def (n : ℕ → ℕ) (α : ℕ → unitInterval) {kW : ℕ}
    (Q₀ Q₁ : Simplex kW) (t : ℕ) :
    watermarkCumWeight n α Q₀ Q₁ t =
      ∑ i ∈ Finset.range (t + 1), watermarkStageWeight n α Q₀ Q₁ i := by rfl

/-- Base-stage evaluation of `watermarkCumWeight`. -/
lemma watermarkCumWeight_zero (n : ℕ → ℕ) (α : ℕ → unitInterval) {kW : ℕ}
    (Q₀ Q₁ : Simplex kW) :
    watermarkCumWeight n α Q₀ Q₁ 0 = watermarkStageWeight n α Q₀ Q₁ 0 := by
  rw [watermarkCumWeight_def, Finset.sum_range_one]

/-- Successor recurrence for `watermarkCumWeight`. -/
lemma watermarkCumWeight_succ (n : ℕ → ℕ) (α : ℕ → unitInterval) {kW : ℕ}
    (Q₀ Q₁ : Simplex kW) (t : ℕ) :
    watermarkCumWeight n α Q₀ Q₁ (t + 1) =
      watermarkCumWeight n α Q₀ Q₁ t + watermarkStageWeight n α Q₀ Q₁ (t + 1) := by
  rw [watermarkCumWeight_def, watermarkCumWeight_def, Finset.sum_range_succ]

/-- Cumulative watermarked weights are nonnegative. -/
lemma watermarkCumWeight_nonneg (n : ℕ → ℕ) (α : ℕ → unitInterval) {kW : ℕ}
    (Q₀ Q₁ : Simplex kW) (t : ℕ) : 0 ≤ watermarkCumWeight n α Q₀ Q₁ t :=
  Finset.sum_nonneg fun i _ ↦ watermarkStageWeight_nonneg n α Q₀ Q₁ i

/-- Under `(α 0 : ℝ) = 1`, `watermarkCumWeight ... t` is at least `(n 0 : ℝ)`. -/
lemma le_watermarkCumWeight (n : ℕ → ℕ) (α : ℕ → unitInterval) {kW : ℕ}
    (Q₀ Q₁ : Simplex kW) (hα0 : (α 0 : ℝ) = 1) (t : ℕ) :
    (n 0 : ℝ) ≤ watermarkCumWeight n α Q₀ Q₁ t := by
  rw [← watermarkStageWeight_zero_of_alpha_one n α Q₀ Q₁ hα0, watermarkCumWeight_def]
  exact Finset.single_le_sum (fun i _ ↦ watermarkStageWeight_nonneg n α Q₀ Q₁ i)
    (Finset.mem_range.mpr (Nat.zero_lt_succ t))

/-- Under `0 < n 0` and `(α 0 : ℝ) = 1`, `1 ≤ watermarkCumWeight ... t`. -/
lemma one_le_watermarkCumWeight (n : ℕ → ℕ) (α : ℕ → unitInterval) {kW : ℕ}
    (Q₀ Q₁ : Simplex kW) (hn0 : 0 < n 0) (hα0 : (α 0 : ℝ) = 1) (t : ℕ) :
    1 ≤ watermarkCumWeight n α Q₀ Q₁ t :=
  ((by exact_mod_cast hn0 : (1 : ℝ) ≤ (n 0 : ℝ))).trans (le_watermarkCumWeight n α Q₀ Q₁ hα0 t)

/-- Debiased watermark-weighted intermediate estimator vector at stage `i + 1`. -/
noncomputable def watermarkIntVec {k kW m : ℕ} (α : unitInterval) (Q₀ Q₁ : Simplex kW)
    (prev : Simplex k) (x : Fin m → Fin k) (w : Fin m → Fin kW) : Fin k → ℝ :=
  let S_N := ∑ r : Fin m, tildeAlpha α Q₀ Q₁ (w r) ^ 2
  fun j ↦ (1 / S_N) * ∑ r : Fin m,
    tildeAlpha α Q₀ Q₁ (w r) * (indicatorVec (x r) j - (1 - tildeAlpha α Q₀ Q₁ (w r)) * prev.1 j)

/-- Unfolding formula for `watermarkIntVec`. -/
lemma watermarkIntVec_def {k kW m : ℕ} (α : unitInterval) (Q₀ Q₁ : Simplex kW)
    (prev : Simplex k) (x : Fin m → Fin k) (w : Fin m → Fin kW) :
    watermarkIntVec α Q₀ Q₁ prev x w =
      let S_N := ∑ r : Fin m, tildeAlpha α Q₀ Q₁ (w r) ^ 2
      fun j ↦ (1 / S_N) * ∑ r : Fin m,
        tildeAlpha α Q₀ Q₁ (w r) *
          (indicatorVec (x r) j - (1 - tildeAlpha α Q₀ Q₁ (w r)) * prev.1 j) := by rfl

/-- Pointwise evaluation of `watermarkIntVec`. -/
@[simp, grind =]
lemma watermarkIntVec_apply {k kW m : ℕ} (α : unitInterval) (Q₀ Q₁ : Simplex kW)
    (prev : Simplex k) (x : Fin m → Fin k) (w : Fin m → Fin kW) (j : Fin k) :
    watermarkIntVec α Q₀ Q₁ prev x w j =
      (1 / (∑ r : Fin m, tildeAlpha α Q₀ Q₁ (w r) ^ 2)) * ∑ r : Fin m,
        tildeAlpha α Q₀ Q₁ (w r) *
          (indicatorVec (x r) j - (1 - tildeAlpha α Q₀ Q₁ (w r)) * prev.1 j) := by rfl

/-- Deterministic recursive watermarked estimator: uses the empirical distribution at stage `0`,
and at stage `i + 1` combines `prev` with `watermarkIntVec` using weights `(D_prev / 3, S_N)`
and projects onto `Simplex k` via `simplexProj` (returning `prev` when `S_N = 0`). -/
noncomputable def watermarkDetEst {k kW : ℕ} [NeZero k] (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (Q₀ Q₁ : Simplex kW) (hn0 : 0 < n 0) :
    ∀ i, WDataHist n k kW i → Simplex k
  | 0 => fun h ↦ empiricalDist hn0 h.1
  | i + 1 => fun h ↦
      let prev := watermarkDetEst n α Q₀ Q₁ hn0 i h.1
      let x := h.2.1
      let w := h.2.2
      let S_N := ∑ r : Fin (n (i + 1)), tildeAlpha (α (i + 1)) Q₀ Q₁ (w r) ^ 2
      if S_N = 0 then prev
      else
        let p_int := watermarkIntVec (α (i + 1)) Q₀ Q₁ prev x w
        let D_prev := watermarkCumWeight n α Q₀ Q₁ i
        let wt := (D_prev / 3) / (D_prev / 3 + S_N)
        simplexProj (fun j ↦ wt * prev.1 j + (1 - wt) * p_int j)

/-- Stage-`0` evaluation of `watermarkDetEst`. -/
lemma watermarkDetEst_zero {k kW : ℕ} [NeZero k] (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (Q₀ Q₁ : Simplex kW) (hn0 : 0 < n 0)
    (h : WDataHist n k kW 0) :
    watermarkDetEst n α Q₀ Q₁ hn0 0 h = empiricalDist hn0 h.1 := by rfl

/-- Successor-stage evaluation of `watermarkDetEst`. -/
lemma watermarkDetEst_succ {k kW : ℕ} [NeZero k] (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (Q₀ Q₁ : Simplex kW) (hn0 : 0 < n 0) (i : ℕ)
    (h : WDataHist n k kW (i + 1)) :
    watermarkDetEst n α Q₀ Q₁ hn0 (i + 1) h =
      let prev := watermarkDetEst n α Q₀ Q₁ hn0 i h.1
      let x := h.2.1
      let w := h.2.2
      let S_N := ∑ r : Fin (n (i + 1)), tildeAlpha (α (i + 1)) Q₀ Q₁ (w r) ^ 2
      if S_N = 0 then prev
      else
        let p_int := watermarkIntVec (α (i + 1)) Q₀ Q₁ prev x w
        let D_prev := watermarkCumWeight n α Q₀ Q₁ i
        let wt := (D_prev / 3) / (D_prev / 3 + S_N)
        simplexProj (fun j ↦ wt * prev.1 j + (1 - wt) * p_int j) := by rfl

private lemma watermarkDetEst_succ_mk {k kW : ℕ} [NeZero k] (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (Q₀ Q₁ : Simplex kW) (hn0 : 0 < n 0) (i : ℕ)
    (h₁ : WDataHist n k kW i) (x : Fin (n (i + 1)) → Fin k)
    (w : Fin (n (i + 1)) → Fin kW) :
    watermarkDetEst n α Q₀ Q₁ hn0 (i + 1) (h₁, (x, w)) =
      let prev := watermarkDetEst n α Q₀ Q₁ hn0 i h₁
      let S_N := ∑ r : Fin (n (i + 1)), tildeAlpha (α (i + 1)) Q₀ Q₁ (w r) ^ 2
      if S_N = 0 then prev
      else
        let p_int := watermarkIntVec (α (i + 1)) Q₀ Q₁ prev x w
        let D_prev := watermarkCumWeight n α Q₀ Q₁ i
        let wt := (D_prev / 3) / (D_prev / 3 + S_N)
        simplexProj (fun j ↦ wt * prev.1 j + (1 - wt) * p_int j) := by rfl

end DeterministicEstimator

/-! ### Batch disintegration and conditional MSE bound -/

section ConditionalMSE

/-- Fubini swap for iterated Bochner integrals over finite finite-measure spaces. -/
lemma integral_fubini_finite {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (F : α → β → ℝ) :
    ∫ a, (∫ b, F a b ∂ν) ∂μ = ∫ b, (∫ a, F a b ∂μ) ∂ν := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp_rw [integral_fintype Integrable.of_finite, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Real singleton mass of a product measure `Measure.pi μ` factors as a finite product. -/
lemma measureReal_pi_singleton {m : ℕ} {β : Type*} [MeasurableSpace β]
    (μ : Fin m → Measure β) [∀ r, IsFiniteMeasure (μ r)] (x : Fin m → β) :
    (Measure.pi μ).real {x} = ∏ r : Fin m, (μ r).real {x r} := by
  have hset : ({x} : Set (Fin m → β)) = Set.univ.pi fun r ↦ {x r} := by
    ext y; simp [funext_iff]
  rw [Measure.real, hset, Measure.pi_pi, ENNReal.toReal_prod]; rfl

/-- Real singleton probability under `watermarkBatchMeasure` at `(x, w)`. -/
lemma measureReal_watermarkBatchMeasure_singleton {k kW m : ℕ} (p : Simplex k)
    (α : unitInterval) (Q₀ Q₁ : Simplex kW) (prev : Simplex k)
    (x : Fin m → Fin k) (w : Fin m → Fin kW) :
    (watermarkBatchMeasure m p α Q₀ Q₁ prev).real {(x, w)} =
      ∏ r : Fin m, ((α : ℝ) * p.1 (x r) * Q₁.1 (w r) +
        (1 - (α : ℝ)) * prev.1 (x r) * Q₀.1 (w r)) := by
  rw [Measure.real, watermarkBatchMeasure_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [watermarkSingleSample_singleton, ENNReal.toReal_ofReal]
  have h1 : 0 ≤ (α : ℝ) * p.1 (x r) * Q₁.1 (w r) :=
    mul_nonneg (mul_nonneg (unitInterval.nonneg α) (p.2.nonneg _)) (Q₁.2.nonneg _)
  have h2 : 0 ≤ (1 - (α : ℝ)) * prev.1 (x r) * Q₀.1 (w r) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one α)) (prev.2.nonneg _))
      (Q₀.2.nonneg _)
  exact add_nonneg h1 h2

/-- Disintegration of any expectation under `watermarkBatchMeasure` into an outer expectation over
watermarks `w ~ barQ_alpha^m` and an inner conditional expectation over samples
`x ~ prod_r watermarkPosteriorX(w_r)`. -/
lemma integral_watermarkBatchMeasure_eq_pi {k kW : ℕ} (m : ℕ) (p : Simplex k)
    (α : unitInterval) (Q₀ Q₁ : Simplex kW) (prev : Simplex k)
    (f : (Fin m → Fin k) → (Fin m → Fin kW) → ℝ) :
    ∫ xw, f xw.1 xw.2 ∂(watermarkBatchMeasure m p α Q₀ Q₁ prev) =
      ∫ w, (∫ x, f x w
          ∂(Measure.pi fun r ↦ (watermarkPosteriorX p α Q₀ Q₁ prev (w r)).toMeasure))
        ∂(Measure.pi fun _ : Fin m ↦ (watermarkMarginal α Q₀ Q₁).toMeasure) := by
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [integral_fintype Integrable.of_finite, measureReal_pi_singleton, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [measureReal_watermarkBatchMeasure_singleton, measureReal_pi_singleton, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp only [Simplex.toMeasure_real_singleton, watermarkPosteriorX_apply]
  rw [mul_add, ← mul_assoc, watermarkMarginal_mul_tildeAlpha,
    ← mul_assoc, watermarkMarginal_mul_one_sub_tildeAlpha]; ring

/-- Conditional expectation of `watermarkIntVec` under the posterior product measure equals `p`. -/
lemma integral_watermarkIntVec_apply {k kW m : ℕ} (p : Simplex k) (α : unitInterval)
    (Q₀ Q₁ : Simplex kW) (prev : Simplex k) (w : Fin m → Fin kW)
    (hS : ∑ r : Fin m, tildeAlpha α Q₀ Q₁ (w r) ^ 2 ≠ 0) (j : Fin k) :
    ∫ x, watermarkIntVec α Q₀ Q₁ prev x w j
        ∂(Measure.pi fun r ↦ (watermarkPosteriorX p α Q₀ Q₁ prev (w r)).toMeasure) = p.1 j := by
  let S_N := ∑ r : Fin m, tildeAlpha α Q₀ Q₁ (w r) ^ 2
  have hrew : ∀ x : Fin m → Fin k,
      watermarkIntVec α Q₀ Q₁ prev x w j =
        (1 / S_N) * ((∑ r : Fin m, tildeAlpha α Q₀ Q₁ (w r) * indicatorVec (x r) j) -
          ∑ r : Fin m, tildeAlpha α Q₀ Q₁ (w r) * (1 - tildeAlpha α Q₀ Q₁ (w r)) * prev.1 j) :=
    fun x ↦ by
      rw [watermarkIntVec_apply]; dsimp only [S_N]; congr 1
      have hsub : ∀ r : Fin m,
          tildeAlpha α Q₀ Q₁ (w r) * (indicatorVec (x r) j -
            (1 - tildeAlpha α Q₀ Q₁ (w r)) * prev.1 j) =
          tildeAlpha α Q₀ Q₁ (w r) * indicatorVec (x r) j -
            tildeAlpha α Q₀ Q₁ (w r) * (1 - tildeAlpha α Q₀ Q₁ (w r)) * prev.1 j := fun _ ↦ by ring
      simp_rw [hsub, Finset.sum_sub_distrib]
  simp_rw [hrew]
  rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _),
    integral_weighted_indicatorVec_apply, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hsum : (∑ r : Fin m, tildeAlpha α Q₀ Q₁ (w r) *
      (watermarkPosteriorX p α Q₀ Q₁ prev (w r)).1 j) -
      ∑ r : Fin m, tildeAlpha α Q₀ Q₁ (w r) * (1 - tildeAlpha α Q₀ Q₁ (w r)) * prev.1 j =
      S_N * p.1 j := by
    have hterm : ∀ r : Fin m,
        tildeAlpha α Q₀ Q₁ (w r) * (watermarkPosteriorX p α Q₀ Q₁ prev (w r)).1 j -
          tildeAlpha α Q₀ Q₁ (w r) * (1 - tildeAlpha α Q₀ Q₁ (w r)) * prev.1 j =
          tildeAlpha α Q₀ Q₁ (w r) ^ 2 * p.1 j := fun r ↦ by
      rw [watermarkPosteriorX_apply]; ring
    rw [← Finset.sum_sub_distrib]; simp_rw [hterm, ← Finset.sum_mul]; rfl
  rw [hsum, one_div, inv_mul_cancel_left₀ hS]

/-- Conditional coordinate variance of `watermarkIntVec` under the posterior product measure. -/
lemma integral_sq_sub_watermarkIntVec_apply {k kW m : ℕ} (p : Simplex k) (α : unitInterval)
    (Q₀ Q₁ : Simplex kW) (prev : Simplex k) (w : Fin m → Fin kW)
    (hS : ∑ r : Fin m, tildeAlpha α Q₀ Q₁ (w r) ^ 2 ≠ 0) (j : Fin k) :
    ∫ x, (watermarkIntVec α Q₀ Q₁ prev x w j - p.1 j) ^ 2
        ∂(Measure.pi fun r ↦ (watermarkPosteriorX p α Q₀ Q₁ prev (w r)).toMeasure) =
      ∑ r : Fin m, (tildeAlpha α Q₀ Q₁ (w r) /
          (∑ s : Fin m, tildeAlpha α Q₀ Q₁ (w s) ^ 2)) ^ 2 *
        ((watermarkPosteriorX p α Q₀ Q₁ prev (w r)).1 j *
          (1 - (watermarkPosteriorX p α Q₀ Q₁ prev (w r)).1 j)) := by
  let S_N := ∑ r : Fin m, tildeAlpha α Q₀ Q₁ (w r) ^ 2
  let q := fun r : Fin m ↦ watermarkPosteriorX p α Q₀ Q₁ prev (w r)
  have hrew : ∀ x : Fin m → Fin k,
      watermarkIntVec α Q₀ Q₁ prev x w j - p.1 j =
        ∑ r : Fin m, (tildeAlpha α Q₀ Q₁ (w r) / S_N) *
          (indicatorVec (x r) j - (q r).1 j) := fun x ↦ by
    rw [watermarkIntVec_apply]
    have hp : p.1 j = (1 / S_N) * ∑ r : Fin m, tildeAlpha α Q₀ Q₁ (w r) ^ 2 * p.1 j := by
      rw [← Finset.sum_mul, one_div, inv_mul_cancel_left₀ hS]
    conv_lhs => rw [hp]
    dsimp only [S_N]; rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [q, watermarkPosteriorX_apply]; field_simp [hS]; ring
  simp_rw [hrew]
  exact integral_sq_sub_weighted_indicatorVec_apply q (fun r ↦ tildeAlpha α Q₀ Q₁ (w r) / S_N) j

/-- Conditional expected $\ell_2^2$ risk bound `≤ 1 / S_N` for `watermarkIntVec`. -/
lemma integral_l2Sq_watermarkIntVec_le {k kW m : ℕ} (p : Simplex k) (α : unitInterval)
    (Q₀ Q₁ : Simplex kW) (prev : Simplex k) (w : Fin m → Fin kW)
    (hS : ∑ r : Fin m, tildeAlpha α Q₀ Q₁ (w r) ^ 2 ≠ 0) :
    ∫ x, l2Sq (watermarkIntVec α Q₀ Q₁ prev x w) p.1
        ∂(Measure.pi fun r ↦ (watermarkPosteriorX p α Q₀ Q₁ prev (w r)).toMeasure) ≤
      1 / (∑ r : Fin m, tildeAlpha α Q₀ Q₁ (w r) ^ 2) := by
  let S_N := ∑ r : Fin m, tildeAlpha α Q₀ Q₁ (w r) ^ 2
  have hSpos : 0 < S_N := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hS)
  simp only [l2Sq_def]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_sq_sub_watermarkIntVec_apply p α Q₀ Q₁ prev w hS]
  rw [Finset.sum_comm]
  calc
    ∑ r : Fin m, ∑ j : Fin k, (tildeAlpha α Q₀ Q₁ (w r) / S_N) ^ 2 *
        ((watermarkPosteriorX p α Q₀ Q₁ prev (w r)).1 j *
          (1 - (watermarkPosteriorX p α Q₀ Q₁ prev (w r)).1 j))
      = ∑ r : Fin m, (tildeAlpha α Q₀ Q₁ (w r) / S_N) ^ 2 *
          (∑ j : Fin k, (watermarkPosteriorX p α Q₀ Q₁ prev (w r)).1 j *
            (1 - (watermarkPosteriorX p α Q₀ Q₁ prev (w r)).1 j)) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum]
    _ ≤ ∑ r : Fin m, (tildeAlpha α Q₀ Q₁ (w r) / S_N) ^ 2 * 1 := by
        refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        let qr := watermarkPosteriorX p α Q₀ Q₁ prev (w r)
        exact (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (qr.2.nonneg j)
          (sub_le_self 1 (qr.2.nonneg j))).trans_eq qr.2.sum_eq_one
    _ = 1 / S_N := by
        have hsum : ∑ r : Fin m, (tildeAlpha α Q₀ Q₁ (w r) / S_N) ^ 2 * 1 = S_N / S_N ^ 2 := by
          simp_rw [mul_one, div_pow, ← Finset.sum_div]; rfl
        rw [hsum]; field_simp [hSpos.ne']

/-- Single-stage conditional $\ell_2^2$ risk recursion for `watermarkDetEst` given previous history
`h_prev` and stage watermarks `w`. -/
lemma watermarkDetEst_succ_cond_mse_le {k kW : ℕ} [NeZero k] (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (Q₀ Q₁ : Simplex kW) (hn0 : 0 < n 0) (i : ℕ)
    (hD_pos : 0 < watermarkCumWeight n α Q₀ Q₁ i)
    (h_prev : WDataHist n k kW i) (w : Fin (n (i + 1)) → Fin kW) (p : Simplex k) :
    let prev := watermarkDetEst n α Q₀ Q₁ hn0 i h_prev
    let S_N := ∑ r : Fin (n (i + 1)), tildeAlpha (α (i + 1)) Q₀ Q₁ (w r) ^ 2
    let D_prev := watermarkCumWeight n α Q₀ Q₁ i
    let wt := (D_prev / 3) / (D_prev / 3 + S_N)
    ∫ x, l2Sq (watermarkDetEst n α Q₀ Q₁ hn0 (i + 1) (h_prev, (x, w))).1 p.1
        ∂(Measure.pi fun r ↦ (watermarkPosteriorX p (α (i + 1)) Q₀ Q₁ prev (w r)).toMeasure) ≤
      wt ^ 2 * l2Sq prev.1 p.1 + (1 - wt) ^ 2 * (if S_N = 0 then 0 else 1 / S_N) := by
  intro prev S_N D_prev wt
  let μx := Measure.pi fun r : Fin (n (i + 1)) ↦
    (watermarkPosteriorX p (α (i + 1)) Q₀ Q₁ prev (w r)).toMeasure
  by_cases hS : S_N = 0
  · have hest : ∀ x : Fin (n (i + 1)) → Fin k,
        watermarkDetEst n α Q₀ Q₁ hn0 (i + 1) (h_prev, (x, w)) = prev := fun x ↦ by
      rw [watermarkDetEst_succ_mk]; dsimp only [S_N] at hS; simp only [hS, ↓reduceIte]; rfl
    have hwt : wt = 1 := by dsimp [wt]; rw [hS, add_zero]; exact div_self (by linarith)
    simp_rw [hest, hwt]; simp [hS]
  · have hSpos : 0 < S_N :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hS)
    have hden_pos : 0 < D_prev / 3 + S_N := by linarith
    have hwt0 : 0 ≤ wt := div_nonneg (by linarith) hden_pos.le
    have hwt1 : wt ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    have hproj : ∀ x : Fin (n (i + 1)) → Fin k,
        l2Sq (watermarkDetEst n α Q₀ Q₁ hn0 (i + 1) (h_prev, (x, w))).1 p.1 ≤
          l2Sq (fun j ↦ wt * prev.1 j + (1 - wt) *
            watermarkIntVec (α (i + 1)) Q₀ Q₁ prev x w j) p.1 := fun x ↦ by
      rw [watermarkDetEst_succ_mk]; dsimp only [S_N] at hS; simp only [hS, ↓reduceIte]
      exact l2Sq_simplexProj_le _ p
    have hcross : ∫ x, (∑ j : Fin k,
        (prev.1 j - p.1 j) * (watermarkIntVec (α (i + 1)) Q₀ Q₁ prev x w j - p.1 j))
        ∂μx ≤ 0 := by
      rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      have hterm : ∀ j : Fin k,
          ∫ x, (prev.1 j - p.1 j) * (watermarkIntVec (α (i + 1)) Q₀ Q₁ prev x w j - p.1 j)
            ∂μx = 0 := fun j ↦ by
        rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _),
          integral_watermarkIntVec_apply p (α (i + 1)) Q₀ Q₁ prev w hS j,
          integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]
      simp_rw [hterm, Finset.sum_const_zero, le_rfl]
    have hconv := (l2Sq_convexCombine_integral_le μx (fun _ ↦ prev.1)
      (fun x ↦ watermarkIntVec (α (i + 1)) Q₀ Q₁ prev x w) p.1 hwt0 hwt1
      Integrable.of_finite Integrable.of_finite Integrable.of_finite hcross).2
    have hvar := integral_l2Sq_watermarkIntVec_le p (α (i + 1)) Q₀ Q₁ prev w hS
    simp only [hS, ↓reduceIte]
    calc
      ∫ x, l2Sq (watermarkDetEst n α Q₀ Q₁ hn0 (i + 1) (h_prev, (x, w))).1 p.1 ∂μx
        ≤ ∫ x, l2Sq (fun j ↦ wt * prev.1 j + (1 - wt) *
            watermarkIntVec (α (i + 1)) Q₀ Q₁ prev x w j) p.1 ∂μx :=
          integral_mono Integrable.of_finite Integrable.of_finite hproj
      _ ≤ wt ^ 2 * ∫ _x, l2Sq prev.1 p.1 ∂μx +
            (1 - wt) ^ 2 * ∫ x, l2Sq (watermarkIntVec (α (i + 1)) Q₀ Q₁ prev x w) p.1 ∂μx :=
          hconv
      _ ≤ wt ^ 2 * l2Sq prev.1 p.1 + (1 - wt) ^ 2 * (1 / S_N) := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hvar (sq_nonneg _))

end ConditionalMSE

end Papers.arxiv_2608_31091
