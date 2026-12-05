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

public import Papers.arxiv_2608_31091.MaskingEstimator

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.ProductMeasure

/-!
# Performance of the Masked Estimator (Theorem 3)

Formalizes the conditional MSE bounds and Theorem 3 of
`arXiv:2608.31091v1` (*Minimax bounds for watermarked and masked recursive discrete distribution
estimation* by Millen Kanabar and Michael Gastpar), proving both the concrete worst-case risk
upper bound `maskingEst_integral_l2Sq_le` and the existential minimax bound
`masking_minimaxRisk_upper_bound`.

## Main declarations

* `Papers.arxiv_2608_31091.maskingEst_integral_l2Sq_le`: concrete Theorem 3 risk upper bound
  $\mathbb{E}[\ell_2^2(\hat{P}_t, p)] \le 2 \sigma_t^2 (1 + c)$ for `maskingEst` under
  `maskingAuxMeasure μB`.
* `Papers.arxiv_2608_31091.masking_minimaxRisk_upper_bound`: existential statement of
  Theorem 3.
* `Papers.arxiv_2608_31091.masking_unassistedMinimaxRisk_le`: specialization bounding
  `unassistedMinimaxRisk` by `ENNReal.ofReal (2 * maskingSigmaSq k n α μB t * (1 + c))`.

## Source correspondence

* `watermarking_arxiv.tex` (`arXiv:2608.31091v1`):
  Section 3.2 (lines 230–252) and Appendix B.3 (lines 449–489).

## Formalization Notes

See `Papers/arxiv_2608_31091/MaskingErrata.lean` and `README.md#formalization-notes` for
explicit counterexamples to the unprojected pre-release estimator in Appendix B.3 and Eq. (12) in
Section 4.2.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators unitInterval

namespace Papers.arxiv_2608_31091

/-! ### Conditional MSE lemmas and Theorem 3 upper bound -/

section MaskingTheorem3

private lemma measurable_l2Sq_right {k : ℕ} (p : Fin k → ℝ) : Measurable (fun q ↦ l2Sq q p) :=
  measurable_l2Sq.comp (measurable_id.prodMk measurable_const)

private lemma one_div_le_sum_sq_simplex {k : ℕ} [NeZero k] (p : Simplex k) :
    1 / (k : ℝ) ≤ ∑ j : Fin k, p.1 j ^ 2 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hnonneg : 0 ≤ ∑ j : Fin k, (p.1 j - 1 / (k : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ j : Fin k, (p.1 j - 1 / (k : ℝ)) ^ 2 =
      ∑ j : Fin k, p.1 j ^ 2 - 2 * (1 / (k : ℝ)) * ∑ j : Fin k, p.1 j +
        ∑ _j : Fin k, (1 / (k : ℝ)) ^ 2 := by
    simp_rw [show ∀ j : Fin k, (p.1 j - 1 / (k : ℝ)) ^ 2 =
        p.1 j ^ 2 - 2 * (1 / (k : ℝ)) * p.1 j + (1 / (k : ℝ)) ^ 2 from fun j ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, p.2.sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    at hnonneg
  have hsimp : 2 * (1 / (k : ℝ)) * 1 - (k : ℝ) * (1 / (k : ℝ)) ^ 2 = 1 / (k : ℝ) := by
    field_simp [hk0]; ring
  linarith

private lemma one_sub_one_div_nat_nonneg' (k : ℕ) : 0 ≤ 1 - 1 / (k : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · norm_num
  · exact sub_nonneg.mpr
      (div_le_one_of_le₀ (by exact_mod_cast Nat.pos_of_ne_zero hk) (by positivity))

private lemma integral_indicator_mix_var {k : ℕ} (p : Simplex k) (a : ℝ) (j : Fin k) :
    ∫ s, (a * p.1 j + (1 - a) * indicatorVec s j) *
        (1 - (a * p.1 j + (1 - a) * indicatorVec s j)) ∂p.toMeasure =
      a * (2 - a) * (p.1 j * (1 - p.1 j)) := by
  have hpoly : ∀ s : Fin k,
      (a * p.1 j + (1 - a) * indicatorVec s j) *
          (1 - (a * p.1 j + (1 - a) * indicatorVec s j)) =
        a * p.1 j * (1 - a * p.1 j) +
          (a * (1 - a) - 2 * a * (1 - a) * p.1 j) * indicatorVec s j := fun s ↦ by
    have hind_sq : indicatorVec s j ^ 2 = indicatorVec s j := by
      simp only [indicatorVec_apply]; split_ifs <;> norm_num
    linear_combination -(1 - a) ^ 2 * hind_sq
  simp_rw [hpoly]
  rw [integral_add (integrable_const _) (Integrable.of_finite.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    integral_indicatorVec_apply]
  ring

private lemma integral_l2Sq_intermediateEst_indicatorVec_le {k n' : ℕ} [NeZero k]
    (hn : 0 < n') {α : unitInterval} (hα : 0 < (α : ℝ)) (p : Simplex k) :
    ∫ s, (∫ X', l2Sq (intermediateEst hn α ⟨indicatorVec s, isProbDist_indicatorVec s⟩ X') p.1
        ∂(unassistedBatchMeasure n' p α ⟨indicatorVec s, isProbDist_indicatorVec s⟩))
        ∂p.toMeasure ≤
      (1 - 1 / (k : ℝ)) / ((n' : ℝ) * (α : ℝ) / 2) := by
  have hinner : ∀ s : Fin k,
      ∫ X', l2Sq (intermediateEst hn α ⟨indicatorVec s, isProbDist_indicatorVec s⟩ X') p.1
          ∂(unassistedBatchMeasure n' p α ⟨indicatorVec s, isProbDist_indicatorVec s⟩) =
        ∑ j : Fin k, ((α : ℝ) * p.1 j + (1 - (α : ℝ)) * indicatorVec s j) *
          (1 - ((α : ℝ) * p.1 j + (1 - (α : ℝ)) * indicatorVec s j)) /
            ((n' : ℝ) * (α : ℝ) ^ 2) := fun s ↦ by
    simp only [l2Sq_def]; rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    exact Finset.sum_congr rfl fun j _ ↦ integral_sq_sub_intermediateEst_apply hn hα p _ j
  simp_rw [hinner]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have hn0' : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcoord : ∀ j : Fin k,
      ∫ s, ((α : ℝ) * p.1 j + (1 - (α : ℝ)) * indicatorVec s j) *
          (1 - ((α : ℝ) * p.1 j + (1 - (α : ℝ)) * indicatorVec s j)) /
            ((n' : ℝ) * (α : ℝ) ^ 2) ∂p.toMeasure ≤
        2 * (p.1 j * (1 - p.1 j)) / ((n' : ℝ) * (α : ℝ)) := fun j ↦ by
    rw [integral_div, integral_indicator_mix_var p (α : ℝ) j,
      show (α : ℝ) * (2 - (α : ℝ)) * (p.1 j * (1 - p.1 j)) / ((n' : ℝ) * (α : ℝ) ^ 2) =
        (2 - (α : ℝ)) * (p.1 j * (1 - p.1 j)) / ((n' : ℝ) * (α : ℝ)) by
          field_simp [hα.ne', hn0']]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [unitInterval.nonneg α])
      (mul_nonneg (p.2.nonneg j) (sub_nonneg.mpr (p.2.le_one j))))
      (mul_nonneg (Nat.cast_nonneg _) hα.le)
  calc ∑ j : Fin k, _ ≤ ∑ j : Fin k, 2 * (p.1 j * (1 - p.1 j)) / ((n' : ℝ) * (α : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = (1 - ∑ j : Fin k, p.1 j ^ 2) / ((n' : ℝ) * (α : ℝ) / 2) := by
        rw [← Finset.sum_div, ← Finset.mul_sum,
          show ∑ j : Fin k, p.1 j * (1 - p.1 j) = 1 - ∑ j : Fin k, p.1 j ^ 2 by
            rw [show ∑ j : Fin k, p.1 j * (1 - p.1 j) = ∑ j : Fin k, (p.1 j - p.1 j ^ 2) from
              Finset.sum_congr rfl fun j _ ↦ by ring, Finset.sum_sub_distrib, p.2.sum_eq_one]]
        field_simp [hn0', hα.ne']
    _ ≤ (1 - 1 / (k : ℝ)) / ((n' : ℝ) * (α : ℝ) / 2) :=
        div_le_div_of_nonneg_right (sub_le_sub_left (one_div_le_sum_sq_simplex p) 1) (by positivity)

private lemma map_stage0X_unassistedDataKernel {k : ℕ} [NeZero k] (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (hn0 : 0 < n 0) (p : Simplex k) :
    ∀ (t : ℕ) (u : (j : Fin (t + 1)) → maskingAuxType j.1),
      (unassistedDataKernel n α (maskingEst n α hn0) (measurable_maskingEst n α hn0)
        t (p, u)).map (stage0X t) = unassistedStage0Measure (n 0) p
  | 0, u => by
      rw [unassistedDataKernel_zero, Measure.map_map (measurable_of_countable _)
        (uHistZeroEquiv n k).measurable]
      exact Measure.map_id
  | t + 1, u => by
      rw [unassistedDataKernel_succ, Measure.map_map (measurable_of_countable _)
        (uHistSuccEquiv n k t).measurable]
      have hκ : IsMarkovKernel (Kernel.mk (fun h : UDataHist n k t ↦
          unassistedBatchMeasure (n (t + 1)) p (α (t + 1))
            (maskingEst n α hn0 t (fun j ↦ u j.castSucc) h)) (measurable_of_countable _)) :=
        ⟨fun _ ↦ by simp only [Kernel.coe_mk]; infer_instance⟩
      rw [show stage0X (n := n) (k := k) (t + 1) ∘ (uHistSuccEquiv n k t) =
          stage0X (n := n) (k := k) t ∘ Prod.fst from rfl,
        ← Measure.map_map (measurable_of_countable _) measurable_fst,
        show Measure.map Prod.fst _ = Measure.fst _ from rfl, Measure.fst_compProd]
      exact map_stage0X_unassistedDataKernel n α hn0 p t (fun j ↦ u j.castSucc)

private lemma integral_sampleFromSimplex_stage0X {k : ℕ} [NeZero k] (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (hn0 : 0 < n 0) (p : Simplex k) (b : ℕ → Bool)
    (t : ℕ) (g : Fin k → ℝ) :
    ∫ v, (∫ h, g (sampleFromSimplex (empiricalDist hn0 (stage0X t h)) (v t))
        ∂(unassistedDataKernel n α (maskingEst n α hn0) (measurable_maskingEst n α hn0)
          t (p, fun j ↦ (b j.1, v j.1)))) ∂uniform01Pi =
      ∫ s, g s ∂p.toMeasure := by
  have hinner : ∀ v : ℕ → ℝ,
      ∫ h, g (sampleFromSimplex (empiricalDist hn0 (stage0X t h)) (v t))
          ∂(unassistedDataKernel n α (maskingEst n α hn0) (measurable_maskingEst n α hn0)
            t (p, fun j ↦ (b j.1, v j.1))) =
        ∫ x0, g (sampleFromSimplex (empiricalDist hn0 x0) (v t))
          ∂(unassistedStage0Measure (n 0) p) := fun v ↦ by
    rw [← map_stage0X_unassistedDataKernel n α hn0 p t (fun j ↦ (b j.1, v j.1)),
      integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
  simp_rw [hinner]
  have hfint : ∀ v : ℕ → ℝ,
      ∫ x0, g (sampleFromSimplex (empiricalDist hn0 x0) (v t))
          ∂(unassistedStage0Measure (n 0) p) =
        ∑ x0 : Fin (n 0) → Fin k,
          (unassistedStage0Measure (n 0) p).real {x0} *
            g (sampleFromSimplex (empiricalDist hn0 x0) (v t)) := fun v ↦ by
    rw [integral_fintype Integrable.of_finite]; simp [smul_eq_mul]
  simp_rw [hfint]
  have hint_term : ∀ x0 : Fin (n 0) → Fin k,
      Integrable (fun v : ℕ → ℝ ↦ (unassistedStage0Measure (n 0) p).real {x0} *
        g (sampleFromSimplex (empiricalDist hn0 x0) (v t))) uniform01Pi := fun x0 ↦ by
    have hm : Measurable (fun v : ℕ → ℝ ↦
        g (sampleFromSimplex (empiricalDist hn0 x0) (v t))) :=
      (measurable_of_countable _).comp
        ((measurable_sampleFromSimplex_apply _).comp (measurable_pi_apply t))
    exact (Integrable.of_bound hm.aestronglyMeasurable
      (Finset.univ.sup' Finset.univ_nonempty (fun s : Fin k ↦ ‖g s‖))
      (ae_of_all _ fun v ↦ Finset.le_sup' (fun s : Fin k ↦ ‖g s‖) (Finset.mem_univ _))).const_mul _
  rw [integral_finsetSum Finset.univ fun x0 _ ↦ hint_term x0]
  have hterm : ∀ x0 : Fin (n 0) → Fin k,
      ∫ v, (unassistedStage0Measure (n 0) p).real {x0} *
          g (sampleFromSimplex (empiricalDist hn0 x0) (v t)) ∂uniform01Pi =
        (unassistedStage0Measure (n 0) p).real {x0} *
          ∑ s : Fin k, (empiricalDist hn0 x0).1 s * g s := fun x0 ↦ by
    rw [integral_const_mul]; congr 1
    have hev : ∫ v, g (sampleFromSimplex (empiricalDist hn0 x0) (v t)) ∂uniform01Pi =
        ∫ u, g (sampleFromSimplex (empiricalDist hn0 x0) u) ∂uniform01 := by
      rw [← map_eval_uniform01Pi t, integral_map (measurable_pi_apply t).aemeasurable
        ((measurable_of_countable g).comp
          (measurable_sampleFromSimplex_apply _)).aestronglyMeasurable]
    rw [hev, integral_sampleFromSimplex_uniform01, integral_fintype Integrable.of_finite]
    simp [Simplex.toMeasure_real_singleton, smul_eq_mul]
  simp_rw [hterm, Finset.mul_sum]; rw [Finset.sum_comm]
  have hcol : ∀ s : Fin k,
      ∑ x0 : Fin (n 0) → Fin k, (unassistedStage0Measure (n 0) p).real {x0} *
          ((empiricalDist hn0 x0).1 s * g s) = p.1 s * g s := fun s ↦ by
    rw [show (∑ x0 : Fin (n 0) → Fin k, (unassistedStage0Measure (n 0) p).real {x0} *
          ((empiricalDist hn0 x0).1 s * g s)) =
        (∑ x0 : Fin (n 0) → Fin k, (unassistedStage0Measure (n 0) p).real {x0} *
          (empiricalDist hn0 x0).1 s) * g s by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x0 _ ↦ by ring]
    congr 1
    have hint : ∫ x0, (empiricalDist hn0 x0).1 s ∂(unassistedStage0Measure (n 0) p) = p.1 s := by
      rw [unassistedStage0Measure_def]; exact integral_empiricalDist_apply hn0 p s
    rw [← hint, integral_fintype Integrable.of_finite]; simp [smul_eq_mul]
  simp_rw [hcol]
  rw [integral_fintype Integrable.of_finite]; simp [Simplex.toMeasure_real_singleton, smul_eq_mul]

private lemma measurable_dataKernel_eval {k : ℕ} (p : Simplex k) (b : ℕ → Bool) (t : ℕ) :
    Measurable (fun v : ℕ → ℝ ↦
      (p, (fun j : Fin (t + 1) ↦ (b j.1, v j.1) : (j : Fin (t + 1)) → maskingAuxType j.1))) :=
  measurable_const.prodMk (Measurable.of_eval fun j ↦
    measurable_const.prodMk (measurable_pi_apply j.1))

private noncomputable def maskingPathKernel {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (hn0 : 0 < n 0) (p : Simplex k) (b : ℕ → Bool) (t : ℕ) :
    Kernel (ℕ → ℝ) (UDataHist n k t) :=
  (unassistedDataKernel n α (maskingEst n α hn0) (measurable_maskingEst n α hn0) t).comap
    (fun v ↦ (p, fun j : Fin (t + 1) ↦ (b j.1, v j.1)))
    (measurable_dataKernel_eval p b t)

private instance instIsMarkovMaskingPathKernel {k : ℕ} [NeZero k] (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (hn0 : 0 < n 0) (p : Simplex k) (b : ℕ → Bool) (t : ℕ) :
    IsMarkovKernel (maskingPathKernel n α hn0 p b t) := by
  dsimp [maskingPathKernel]; infer_instance

private lemma maskingPathKernel_apply {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (hn0 : 0 < n 0) (p : Simplex k) (b : ℕ → Bool) (t : ℕ) (v : ℕ → ℝ) :
    maskingPathKernel n α hn0 p b t v =
      unassistedDataKernel n α (maskingEst n α hn0) (measurable_maskingEst n α hn0) t
        (p, fun j : Fin (t + 1) ↦ (b j.1, v j.1)) := rfl

private lemma measurable_prod_maskingPreEst {k : ℕ} [NeZero k] (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (hn0 : 0 < n 0) (b : ℕ → Bool) (t : ℕ) :
    Measurable (fun vh : (ℕ → ℝ) × UDataHist n k t ↦
      maskingPreEst n α hn0 t (fun j ↦ (b j.1, vh.1 j.1)) vh.2) := by
  let φ : (ℕ → ℝ) → (j : Fin (t + 1)) → maskingAuxType j.1 := fun v j ↦ (b j.1, v j.1)
  have hφ : Measurable φ :=
    Measurable.of_eval fun j ↦ measurable_const.prodMk (measurable_pi_apply j.1)
  have hproj : ∀ h : UDataHist n k t,
      Measurable (fun v : ℕ → ℝ ↦ maskingPreEst n α hn0 t (φ v) h) :=
    fun h ↦ (measurable_maskingPreEst n α hn0 t h).comp hφ
  exact measurable_from_prod_countable_left hproj

private lemma measurable_prod_maskingEst {k : ℕ} [NeZero k] (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (hn0 : 0 < n 0) (b : ℕ → Bool) (t : ℕ) :
    Measurable (fun vh : (ℕ → ℝ) × UDataHist n k t ↦
      maskingEst n α hn0 t (fun j ↦ (b j.1, vh.1 j.1)) vh.2) := by
  let φ : (ℕ → ℝ) → (j : Fin (t + 1)) → maskingAuxType j.1 := fun v j ↦ (b j.1, v j.1)
  have hφ : Measurable φ :=
    Measurable.of_eval fun j ↦ measurable_const.prodMk (measurable_pi_apply j.1)
  have hproj : ∀ h : UDataHist n k t,
      Measurable (fun v : ℕ → ℝ ↦ maskingEst n α hn0 t (φ v) h) :=
    fun h ↦ (measurable_maskingEst n α hn0 t h).comp hφ
  exact measurable_from_prod_countable_left hproj

private lemma integral_maskingPathKernel_succ {k : ℕ} [NeZero k] (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (hn0 : 0 < n 0) (p : Simplex k) (b : ℕ → Bool) (t : ℕ) (v : ℕ → ℝ)
    (F : UDataHist n k (t + 1) → ℝ) :
    ∫ h, F h ∂(maskingPathKernel n α hn0 p b (t + 1) v) =
      ∫ h₁, (∫ x', F (h₁, x') ∂(unassistedBatchMeasure (n (t + 1)) p (α (t + 1))
          (maskingEst n α hn0 t (fun j ↦ (b j.1, v j.1)) h₁)))
        ∂(unassistedDataKernel n α (maskingEst n α hn0) (measurable_maskingEst n α hn0)
          t (p, fun j ↦ (b j.1, v j.1))) := by
  rw [maskingPathKernel_apply, unassistedDataKernel_succ]; dsimp only
  simp_rw [Fin.val_castSucc]
  rw [integral_map (uHistSuccEquiv n k t).measurable.aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  have hκ : IsMarkovKernel (Kernel.mk (fun h : UDataHist n k t ↦
      unassistedBatchMeasure (n (t + 1)) p (α (t + 1))
        (maskingEst n α hn0 t (fun j ↦ (b j.1, v j.1)) h)) (measurable_of_countable _)) :=
    ⟨fun _ ↦ by simp only [Kernel.coe_mk]; infer_instance⟩
  rw [Measure.integral_compProd Integrable.of_finite]
  rfl

private lemma maskingPreEst_step_f1_eq {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (hn0 : 0 < n 0) (p : Simplex k) (b : ℕ → Bool) (t : ℕ)
    (f₁ : (ℕ → ℝ) × UDataHist n k (t + 1) → Fin k → ℝ)
    (hf₁_def : ∀ vh, f₁ vh =
      (maskingPreEst n α hn0 t (fun j ↦ (b j.1, vh.1 j.1)) vh.2.1).1)
    (hf₁_int : Integrable (fun vh ↦ l2Sq (f₁ vh) p.1)
      (uniform01Pi ⊗ₘ maskingPathKernel n α hn0 p b (t + 1))) :
    ∫ vh, l2Sq (f₁ vh) p.1 ∂(uniform01Pi ⊗ₘ maskingPathKernel n α hn0 p b (t + 1)) =
      ∫ v, (∫ h, l2Sq (maskingPreEst n α hn0 t (fun j ↦ (b j.1, v j.1)) h).1 p.1
        ∂(unassistedDataKernel n α (maskingEst n α hn0) (measurable_maskingEst n α hn0)
          t (p, fun j ↦ (b j.1, v j.1)))) ∂uniform01Pi := by
  rw [Measure.integral_compProd hf₁_int]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  dsimp only
  rw [integral_maskingPathKernel_succ n α hn0 p b t v (fun h ↦ l2Sq (f₁ (v, h)) p.1)]
  simp_rw [hf₁_def, integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma maskingPreEst_step_cross_le {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (hn0 : 0 < n 0) (p : Simplex k) (b : ℕ → Bool) (t : ℕ)
    (hna : 0 < n (t + 1) ∧ 0 < (α (t + 1) : ℝ))
    (f₁ f₂ : (ℕ → ℝ) × UDataHist n k (t + 1) → Fin k → ℝ)
    (hf₁_def : ∀ vh, f₁ vh =
      (maskingPreEst n α hn0 t (fun j ↦ (b j.1, vh.1 j.1)) vh.2.1).1)
    (hf₂_def : ∀ vh, f₂ vh =
      intermediateEst hna.1 (α (t + 1))
        (maskingEst n α hn0 t (fun j ↦ (b j.1, vh.1 j.1)) vh.2.1) vh.2.2)
    (hcross_int : Integrable (fun vh ↦ ∑ x : Fin k, (f₁ vh x - p.1 x) * (f₂ vh x - p.1 x))
      (uniform01Pi ⊗ₘ maskingPathKernel n α hn0 p b (t + 1))) :
    ∫ vh, (∑ x : Fin k, (f₁ vh x - p.1 x) * (f₂ vh x - p.1 x))
      ∂(uniform01Pi ⊗ₘ maskingPathKernel n α hn0 p b (t + 1)) ≤ 0 := by
  have hcross_eq : ∫ vh, (∑ x : Fin k, (f₁ vh x - p.1 x) * (f₂ vh x - p.1 x))
      ∂(uniform01Pi ⊗ₘ maskingPathKernel n α hn0 p b (t + 1)) = 0 := by
    rw [Measure.integral_compProd hcross_int]
    have hinner : ∀ v : ℕ → ℝ,
        ∫ h, (∑ x : Fin k, (f₁ (v, h) x - p.1 x) * (f₂ (v, h) x - p.1 x))
            ∂(maskingPathKernel n α hn0 p b (t + 1) v) = 0 := fun v ↦ by
      rw [integral_maskingPathKernel_succ n α hn0 p b t v
        (fun h ↦ ∑ x : Fin k, (f₁ (v, h) x - p.1 x) * (f₂ (v, h) x - p.1 x))]
      have hbatch : ∀ h₁ : UDataHist n k t,
          ∫ x', ∑ x : Fin k,
              (f₁ (v, (h₁, x')) x - p.1 x) * (f₂ (v, (h₁, x')) x - p.1 x)
              ∂(unassistedBatchMeasure (n (t + 1)) p (α (t + 1))
                (maskingEst n α hn0 t (fun j ↦ (b j.1, v j.1)) h₁)) = 0 := fun h₁ ↦ by
        simp_rw [hf₁_def, hf₂_def]
        rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _),
          integral_intermediateEst_apply hna.1 hna.2 p _ x,
          integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]
      simp_rw [hbatch, integral_zero]
    simp_rw [hinner, integral_zero]
  exact hcross_eq.le

private lemma maskingPreEst_step_f2_le {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (hn0 : 0 < n 0) (p : Simplex k) (b : ℕ → Bool) (t : ℕ)
    (hna : 0 < n (t + 1) ∧ 0 < (α (t + 1) : ℝ))
    (f₂ : (ℕ → ℝ) × UDataHist n k (t + 1) → Fin k → ℝ)
    (hf₂_def : ∀ vh, f₂ vh =
      intermediateEst hna.1 (α (t + 1))
        (maskingEst n α hn0 t (fun j ↦ (b j.1, vh.1 j.1)) vh.2.1) vh.2.2)
    (hf₂_int : Integrable (fun vh ↦ l2Sq (f₂ vh) p.1)
      (uniform01Pi ⊗ₘ maskingPathKernel n α hn0 p b (t + 1))) :
    ∫ vh, l2Sq (f₂ vh) p.1 ∂(uniform01Pi ⊗ₘ maskingPathKernel n α hn0 p b (t + 1)) ≤
      (1 - 1 / (k : ℝ)) / maskingStepWeight n α b (t + 1) := by
  rw [Measure.integral_compProd hf₂_int]
  have hstep : ∀ v : ℕ → ℝ,
      ∫ h, l2Sq (f₂ (v, h)) p.1 ∂(maskingPathKernel n α hn0 p b (t + 1) v) =
        ∫ h₁, (∫ x', l2Sq (intermediateEst hna.1 (α (t + 1))
            (maskingEst n α hn0 t (fun j ↦ (b j.1, v j.1)) h₁) x') p.1
          ∂(unassistedBatchMeasure (n (t + 1)) p (α (t + 1))
            (maskingEst n α hn0 t (fun j ↦ (b j.1, v j.1)) h₁)))
          ∂(unassistedDataKernel n α (maskingEst n α hn0) (measurable_maskingEst n α hn0)
            t (p, fun j ↦ (b j.1, v j.1))) := fun v ↦ by
    rw [integral_maskingPathKernel_succ n α hn0 p b t v (fun h ↦ l2Sq (f₂ (v, h)) p.1)]
    simp_rw [hf₂_def]
  cases hbt : b t
  · rw [show maskingStepWeight n α b (t + 1) = (n (t + 1) : ℝ) * (α (t + 1) : ℝ) ^ 2 by
      simp [maskingStepWeight_def, hbt]]
    have hpt : ∀ v : ℕ → ℝ,
        ∫ h, l2Sq (f₂ (v, h)) p.1 ∂(maskingPathKernel n α hn0 p b (t + 1) v) ≤
          (1 - 1 / (k : ℝ)) / ((n (t + 1) : ℝ) * (α (t + 1) : ℝ) ^ 2) := fun v ↦ by
      rw [hstep v]
      calc ∫ h₁, _ ∂_ ≤ ∫ _h₁ : UDataHist n k t,
            (1 - 1 / (k : ℝ)) / ((n (t + 1) : ℝ) * (α (t + 1) : ℝ) ^ 2) ∂_ :=
            integral_mono Integrable.of_finite (integrable_const _) fun h₁ ↦
              integral_l2Sq_intermediateEst_le hna.1 hna.2 p _
        _ = (1 - 1 / (k : ℝ)) / ((n (t + 1) : ℝ) * (α (t + 1) : ℝ) ^ 2) := by simp
    exact (integral_mono hf₂_int.integral_compProd (integrable_const _) hpt).trans_eq (by simp)
  · rw [show maskingStepWeight n α b (t + 1) = (n (t + 1) : ℝ) * (α (t + 1) : ℝ) / 2 by
      simp [maskingStepWeight_def, hbt]]
    let g : Fin k → ℝ := fun s ↦
      ∫ x', l2Sq (intermediateEst hna.1 (α (t + 1))
        ⟨indicatorVec s, isProbDist_indicatorVec s⟩ x') p.1
        ∂(unassistedBatchMeasure (n (t + 1)) p (α (t + 1))
          ⟨indicatorVec s, isProbDist_indicatorVec s⟩)
    have hrew : ∀ (v : ℕ → ℝ) (h₁ : UDataHist n k t),
        (∫ x', l2Sq (intermediateEst hna.1 (α (t + 1))
            (maskingEst n α hn0 t (fun j ↦ (b j.1, v j.1)) h₁) x') p.1
          ∂(unassistedBatchMeasure (n (t + 1)) p (α (t + 1))
            (maskingEst n α hn0 t (fun j ↦ (b j.1, v j.1)) h₁))) =
          g (sampleFromSimplex (empiricalDist hn0 (stage0X t h₁)) (v t)) := fun v h₁ ↦ by
      rw [show maskingEst n α hn0 t (fun j ↦ (b j.1, v j.1)) h₁ =
          ⟨indicatorVec (sampleFromSimplex (empiricalDist hn0 (stage0X t h₁)) (v t)),
            isProbDist_indicatorVec _⟩ by simp [maskingEst_def, hbt]]
    simp_rw [hstep, hrew]
    rw [integral_sampleFromSimplex_stage0X n α hn0 p b t g]
    exact integral_l2Sq_intermediateEst_indicatorVec_le hna.1 hna.2 p

private lemma intermediateEst_l2Sq_bound {k n' : ℕ} (hn : 0 < n') {α : unitInterval}
    (hα : 0 < (α : ℝ)) (p qhat : Simplex k) (x' : Fin n' → Fin k) :
    l2Sq (intermediateEst hn α qhat x') p.1 ≤ (k : ℝ) * (2 / (α : ℝ) + 1) ^ 2 := by
  rw [l2Sq_def]
  calc ∑ x : Fin k, (intermediateEst hn α qhat x' x - p.1 x) ^ 2
      ≤ ∑ _x : Fin k, (2 / (α : ℝ) + 1) ^ 2 := Finset.sum_le_sum fun x _ ↦ by
        have h1a := unitInterval.le_one α
        have h1a0 := unitInterval.nonneg α
        have he := Set.mem_Icc.mp ((empiricalDist hn x').2.mem_Icc x)
        have hq := Set.mem_Icc.mp (qhat.2.mem_Icc x)
        have hprod_le : (1 - (α : ℝ)) * qhat.1 x ≤ 1 :=
          (mul_le_of_le_one_left hq.1 (by linarith)).trans hq.2
        have hprod_nn : 0 ≤ (1 - (α : ℝ)) * qhat.1 x := mul_nonneg (by linarith) hq.1
        have hab : |(empiricalDist hn x').1 x - (1 - (α : ℝ)) * qhat.1 x| ≤ 2 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        have hf2x : |intermediateEst hn α qhat x' x| ≤ 2 / (α : ℝ) := by
          rw [intermediateEst_apply, abs_mul, abs_of_pos (one_div_pos.mpr hα)]
          exact (mul_le_mul_of_nonneg_left hab (one_div_pos.mpr hα).le).trans_eq (by ring)
        have hp := Set.mem_Icc.mp (p.2.mem_Icc x)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add hf2x (abs_le.mpr ⟨by linarith, by linarith⟩))) 2
    _ = (k : ℝ) * (2 / (α : ℝ) + 1) ^ 2 := by simp

private lemma integral_l2Sq_maskingPreEst_succ {k : ℕ} [NeZero k] (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (hn0 : 0 < n 0) (p : Simplex k) (b : ℕ → Bool) (t : ℕ)
    (ih : ∫ v, (∫ h, l2Sq (maskingPreEst n α hn0 t (fun j ↦ (b j.1, v j.1)) h).1 p.1
        ∂(unassistedDataKernel n α (maskingEst n α hn0) (measurable_maskingEst n α hn0)
          t (p, fun j ↦ (b j.1, v j.1)))) ∂uniform01Pi ≤
      (1 - 1 / (k : ℝ)) / maskingWeightSum n α b t) :
    ∫ v, (∫ h, l2Sq (maskingPreEst n α hn0 (t + 1) (fun j ↦ (b j.1, v j.1)) h).1 p.1
        ∂(unassistedDataKernel n α (maskingEst n α hn0) (measurable_maskingEst n α hn0)
          (t + 1) (p, fun j ↦ (b j.1, v j.1)))) ∂uniform01Pi ≤
      (1 - 1 / (k : ℝ)) / maskingWeightSum n α b (t + 1) := by
  let μPath := uniform01Pi ⊗ₘ maskingPathKernel n α hn0 p b (t + 1)
  let u : (ℕ → ℝ) → (j : Fin (t + 2)) → maskingAuxType j.1 := fun v j ↦ (b j.1, v j.1)
  have hpre_meas : Measurable (fun vh : (ℕ → ℝ) × UDataHist n k (t + 1) ↦
      l2Sq (maskingPreEst n α hn0 (t + 1) (u vh.1) vh.2).1 p.1) :=
    (measurable_l2Sq_right p.1).comp
      (measurable_subtype_coe.comp (measurable_prod_maskingPreEst n α hn0 b (t + 1)))
  have hpre_int : Integrable (fun vh : (ℕ → ℝ) × UDataHist n k (t + 1) ↦
      l2Sq (maskingPreEst n α hn0 (t + 1) (u vh.1) vh.2).1 p.1) μPath :=
    Integrable.of_bound hpre_meas.aestronglyMeasurable 2 (ae_of_all _ fun vh ↦ by
      rw [Real.norm_of_nonneg (l2Sq_nonneg _ _)]; exact l2Sq_le_two _ p)
  have hpath_eq : ∫ vh, l2Sq (maskingPreEst n α hn0 (t + 1) (u vh.1) vh.2).1 p.1 ∂μPath =
      ∫ v, (∫ h, l2Sq (maskingPreEst n α hn0 (t + 1) (u v) h).1 p.1
        ∂(unassistedDataKernel n α (maskingEst n α hn0) (measurable_maskingEst n α hn0)
          (t + 1) (p, u v))) ∂uniform01Pi := by
    dsimp [μPath]; rw [Measure.integral_compProd hpre_int]; rfl
  rw [← hpath_eq]
  let f₁ : (ℕ → ℝ) × UDataHist n k (t + 1) → Fin k → ℝ :=
    fun vh ↦ (maskingPreEst n α hn0 t (fun j ↦ (b j.1, vh.1 j.1)) vh.2.1).1
  have hf₁_meas : Measurable f₁ := measurable_subtype_coe.comp
    ((measurable_prod_maskingPreEst n α hn0 b t).comp (measurable_fst.prodMk
      ((measurable_of_countable Prod.fst).comp measurable_snd)))
  have hf₁_int : Integrable (fun vh ↦ l2Sq (f₁ vh) p.1) μPath :=
    Integrable.of_bound ((measurable_l2Sq_right p.1).comp hf₁_meas).aestronglyMeasurable 2
      (ae_of_all _ fun vh ↦ by rw [Real.norm_of_nonneg (l2Sq_nonneg _ _)]; exact l2Sq_le_two _ p)
  have hf₁_eq := maskingPreEst_step_f1_eq n α hn0 p b t f₁ (fun _ ↦ rfl) hf₁_int
  by_cases hna : 0 < n (t + 1) ∧ 0 < (α (t + 1) : ℝ)
  · rcases eq_or_ne k 1 with rfl | hk1
    · have hk0 : ∀ vh : (ℕ → ℝ) × UDataHist n 1 (t + 1),
          l2Sq (maskingPreEst n α hn0 (t + 1) (u vh.1) vh.2).1 p.1 = 0 := fun vh ↦ by
        simp only [l2Sq_def, Fin.sum_univ_one]
        have hq := (maskingPreEst n α hn0 (t + 1) (u vh.1) vh.2).2.sum_eq_one
        have hp1 := p.2.sum_eq_one
        simp only [Fin.sum_univ_one] at hq hp1; rw [hq, hp1]; ring
      simp_rw [hk0, integral_zero]; norm_num
    · have hk2 : 2 ≤ k := by have := NeZero.pos k; omega
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
      have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
        have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        linarith
      have hC_pos : 0 < 1 - 1 / (k : ℝ) := by
        have : 1 / (k : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk2)
        linarith
      let w_new := maskingStepWeight n α b (t + 1)
      let W_prev := maskingWeightSum n α b t
      have hW_pos : 0 < W_prev := maskingWeightSum_pos hn0 α b t
      have hw_pos : 0 < w_new := by
        dsimp [w_new]; rw [maskingStepWeight_def]; split_ifs
        · exact div_pos (mul_pos (Nat.cast_pos.mpr hna.1) hna.2) zero_lt_two
        · exact mul_pos (Nat.cast_pos.mpr hna.1) (sq_pos_of_pos hna.2)
      let v₁ := (1 - 1 / (k : ℝ)) / W_prev
      let v₂ := (1 - 1 / (k : ℝ)) / w_new
      let f₂ : (ℕ → ℝ) × UDataHist n k (t + 1) → Fin k → ℝ := fun vh ↦
        intermediateEst hna.1 (α (t + 1))
          (maskingEst n α hn0 t (fun j ↦ (b j.1, vh.1 j.1)) vh.2.1) vh.2.2
      have hf₂_meas : Measurable f₂ := (measurable_intermediateEst hna.1 (α (t + 1))).comp
        (((measurable_prod_maskingEst n α hn0 b t).comp (measurable_fst.prodMk
          ((measurable_of_countable Prod.fst).comp measurable_snd))).prodMk
          ((measurable_of_countable Prod.snd).comp measurable_snd))
      have hf₂_int : Integrable (fun vh ↦ l2Sq (f₂ vh) p.1) μPath :=
        Integrable.of_bound ((measurable_l2Sq_right p.1).comp hf₂_meas).aestronglyMeasurable
          ((k : ℝ) * (2 / (α (t + 1) : ℝ) + 1) ^ 2) (ae_of_all _ fun vh ↦ by
            rw [Real.norm_of_nonneg (l2Sq_nonneg _ _)]
            exact intermediateEst_l2Sq_bound hna.1 hna.2 p _ vh.2.2)
      have hcross_int := integrable_cross_of_integrable_l2Sq μPath f₁ f₂ p.1
        (fun x ↦ ((measurable_pi_apply x).comp hf₁_meas).aestronglyMeasurable)
        (fun x ↦ ((measurable_pi_apply x).comp hf₂_meas).aestronglyMeasurable)
        hf₁_int hf₂_int
      have hcomb := l2Sq_inverseVarCombine_integral_le μPath f₁ f₂ p.1
        (div_pos hC_pos hW_pos).le (div_pos hC_pos hw_pos).le
        (add_pos (div_pos hC_pos hW_pos) (div_pos hC_pos hw_pos)) hf₁_int hf₂_int hcross_int
        (hf₁_eq.symm ▸ ih)
        (maskingPreEst_step_f2_le n α hn0 p b t hna f₂ (fun _ ↦ rfl) hf₂_int)
        (maskingPreEst_step_cross_le n α hn0 p b t hna f₁ f₂ (fun _ ↦ rfl)
          (fun _ ↦ rfl) hcross_int)
      have hw_lam : v₂ / (v₁ + v₂) = W_prev / (W_prev + w_new) := by
        dsimp [v₁, v₂]; field_simp [hk_ne, hk1_ne, hW_pos.ne', hw_pos.ne']; ring
      have hprod_eq : (v₁ * v₂) / (v₁ + v₂) =
          (1 - 1 / (k : ℝ)) / maskingWeightSum n α b (t + 1) := by
        have hW_ne : maskingWeightSum n α b t ≠ 0 := hW_pos.ne'
        have hw_ne : maskingStepWeight n α b (t + 1) ≠ 0 := hw_pos.ne'
        rw [maskingWeightSum_succ]; dsimp [v₁, v₂, W_prev, w_new]
        field_simp [hk_ne, hk1_ne, hW_ne, hw_ne]; ring
      calc ∫ vh, l2Sq (maskingPreEst n α hn0 (t + 1) (u vh.1) vh.2).1 p.1 ∂μPath
          ≤ ∫ vh, l2Sq (fun x ↦ (v₂ / (v₁ + v₂)) * f₁ vh x +
              (1 - v₂ / (v₁ + v₂)) * f₂ vh x) p.1 ∂μPath :=
            integral_mono hpre_int hcomb.1 fun vh ↦ by
              rw [maskingPreEst_eval_eq, dite_eq_left_of_eq_true (eq_true hna), hw_lam]
              exact l2Sq_simplexProj_le _ p
        _ ≤ (v₁ * v₂) / (v₁ + v₂) := hcomb.2
        _ = (1 - 1 / (k : ℝ)) / maskingWeightSum n α b (t + 1) := hprod_eq
  · have hw_zero : maskingStepWeight n α b (t + 1) = 0 := by
      rw [maskingStepWeight_def]
      have h0 : n (t + 1) = 0 ∨ (α (t + 1) : ℝ) = 0 := by
        by_cases hn' : 0 < n (t + 1)
        · right; exact le_antisymm (not_lt.mp fun hα' ↦ hna ⟨hn', hα'⟩) (unitInterval.nonneg _)
        · left; omega
      rcases h0 with hn0' | hα0' <;> split_ifs <;> simp_all
    rw [show maskingWeightSum n α b (t + 1) = maskingWeightSum n α b t by
      rw [maskingWeightSum_succ, hw_zero, add_zero]]
    simp_rw [show ∀ vh : (ℕ → ℝ) × UDataHist n k (t + 1),
        l2Sq (maskingPreEst n α hn0 (t + 1) (u vh.1) vh.2).1 p.1 = l2Sq (f₁ vh) p.1 from
      fun vh ↦ by rw [maskingPreEst_eval_eq, dite_eq_right_of_eq_false (eq_false hna)]; rfl]
    exact hf₁_eq.symm ▸ ih

private lemma integral_l2Sq_maskingPreEst_le {k : ℕ} [NeZero k] (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (hn0 : 0 < n 0) (p : Simplex k) (b : ℕ → Bool) :
    ∀ t : ℕ,
      ∫ v, (∫ h, l2Sq (maskingPreEst n α hn0 t (fun j ↦ (b j.1, v j.1)) h).1 p.1
          ∂(unassistedDataKernel n α (maskingEst n α hn0) (measurable_maskingEst n α hn0)
            t (p, fun j ↦ (b j.1, v j.1)))) ∂uniform01Pi ≤
        (1 - 1 / (k : ℝ)) / maskingWeightSum n α b t
  | 0 => by
      have hinner : ∀ v : ℕ → ℝ,
          ∫ h, l2Sq (maskingPreEst n α hn0 0 (fun j ↦ (b j.1, v j.1)) h).1 p.1
              ∂(unassistedDataKernel n α (maskingEst n α hn0) (measurable_maskingEst n α hn0)
                0 (p, fun j ↦ (b j.1, v j.1))) =
            ∫ x0, l2Sq (empiricalDist hn0 x0).1 p.1 ∂(Measure.pi fun _ : Fin (n 0) ↦ p.toMeasure) :=
        fun v ↦ by
          rw [unassistedDataKernel_zero, integral_map (uHistZeroEquiv n k).measurable.aemeasurable
            (measurable_of_countable _).aestronglyMeasurable, unassistedStage0Measure_def]
          simp_rw [maskingPreEst_zero]; rfl
      simp_rw [hinner, integral_const, probReal_univ, smul_eq_mul, one_mul, maskingWeightSum_zero]
      exact integral_l2Sq_empiricalDist_le hn0 p
  | t + 1 =>
      integral_l2Sq_maskingPreEst_succ n α hn0 p b t
        (integral_l2Sq_maskingPreEst_le n α hn0 p b t)

private lemma integral_l2Sq_indicatorVec_le_one {k : ℕ} (p : Simplex k) :
    ∫ s, l2Sq (indicatorVec s) p.1 ∂p.toMeasure ≤ 1 := by
  have heq : ∫ s, l2Sq (indicatorVec s) p.1 ∂p.toMeasure = 1 - ∑ x : Fin k, p.1 x ^ 2 := by
    simp only [l2Sq_def]
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    simp_rw [integral_sq_sub_indicatorVec_apply]
    rw [show ∑ x : Fin k, p.1 x * (1 - p.1 x) = ∑ x : Fin k, (p.1 x - p.1 x ^ 2) from
        Finset.sum_congr rfl fun x _ ↦ by ring, Finset.sum_sub_distrib, p.2.sum_eq_one]
  rw [heq]
  linarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) ↦ sq_nonneg (p.1 x)]

private lemma integral_l2Sq_maskingEst_conditional_le {k : ℕ} [NeZero k] (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (hn0 : 0 < n 0) (p : Simplex k) (b : ℕ → Bool) (t : ℕ) :
    ∫ v, (∫ h, l2Sq (maskingEst n α hn0 t (fun j ↦ (b j.1, v j.1)) h).1 p.1
        ∂(unassistedDataKernel n α (maskingEst n α hn0) (measurable_maskingEst n α hn0)
          t (p, fun j ↦ (b j.1, v j.1)))) ∂uniform01Pi ≤
      2 * ((1 - 1 / (k : ℝ)) / maskingDenom n α b t) + (if b t then 1 else 0) := by
  have hden_le : (1 - 1 / (k : ℝ)) / maskingWeightSum n α b t ≤
      2 * ((1 - 1 / (k : ℝ)) / maskingDenom n α b t) := by
    rw [show (1 - 1 / (k : ℝ)) / maskingWeightSum n α b t =
      2 * ((1 - 1 / (k : ℝ)) / (2 * maskingWeightSum n α b t)) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (one_sub_one_div_nat_nonneg' k)
      (maskingDenom_pos hn0 α b t) (maskingDenom_le_two_mul_maskingWeightSum n α b t)) zero_le_two
  cases hbt : b t
  · simp_rw [show ∀ (v : ℕ → ℝ) (h : UDataHist n k t),
        maskingEst n α hn0 t (fun j ↦ (b j.1, v j.1)) h =
          maskingPreEst n α hn0 t (fun j ↦ (b j.1, v j.1)) h from
        fun v h ↦ by simp [maskingEst_def, hbt]]
    simpa [hbt] using (integral_l2Sq_maskingPreEst_le n α hn0 p b t).trans hden_le
  · simp_rw [show ∀ (v : ℕ → ℝ) (h : UDataHist n k t),
        maskingEst n α hn0 t (fun j ↦ (b j.1, v j.1)) h =
          ⟨indicatorVec (sampleFromSimplex (empiricalDist hn0 (stage0X t h)) (v t)),
            isProbDist_indicatorVec _⟩ from fun v h ↦ by simp [maskingEst_def, hbt]]
    rw [integral_sampleFromSimplex_stage0X n α hn0 p b t (fun s ↦ l2Sq (indicatorVec s) p.1)]
    simpa [hbt] using add_le_add (mul_nonneg zero_le_two
      (div_nonneg (one_sub_one_div_nat_nonneg' k) (maskingDenom_nonneg n α b t)))
      (integral_l2Sq_indicatorVec_le_one p)

private lemma unassistedKernel_apply_eq_compProd {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    [IsProbabilityMeasure μU]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) (p : Simplex k) :
    unassistedKernel n α μU est hest t p =
      (μU.map (auxPrefix t)) ⊗ₘ
        ((unassistedDataKernel n α est hest t).comap (Prod.mk p) measurable_prodMk_left) := by
  rw [unassistedKernel_def]
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
  simp only [Kernel.const_apply, Kernel.comap_apply]

/-- Concrete worst-case expected $\ell_2^2$ risk upper bound $2 \sigma_t^2 (1 + c)$ for
`maskingAuxType`, `maskingAuxMeasure μB`, and `maskingEst`. -/
theorem maskingEst_integral_l2Sq_le {k : ℕ} [NeZero k] (n : ℕ → ℕ) (hn0 : 0 < n 0)
    (α : ℕ → unitInterval) (μB : Measure (ℕ → Bool)) [IsProbabilityMeasure μB] {c : ℝ}
    (hc : 0 < c) (hb : ∀ i : ℕ, μB.real {b | b i = true} ≤ c * maskingSigmaSq k n α μB i)
    (t : ℕ) (p : Simplex k) :
    ∫ uh, l2Sq (maskingEst n α hn0 t uh.1 uh.2).1 p.1
        ∂(unassistedKernel n α (maskingAuxMeasure μB) (maskingEst n α hn0)
          (measurable_maskingEst n α hn0) t p) ≤
      2 * maskingSigmaSq k n α μB t * (1 + c) := by
  let est := maskingEst (k := k) n α hn0
  let hest := measurable_maskingEst (k := k) n α hn0
  have hest_joint : Measurable (fun uh : ((j : Fin (t + 1)) → maskingAuxType j.1) ×
      UDataHist n k t ↦ l2Sq (est t uh.1 uh.2).1 p.1) :=
    (measurable_l2Sq_right p.1).comp
      (measurable_subtype_coe.comp (measurable_from_prod_countable_left (hest t)))
  have hest_int : Integrable (fun uh : ((j : Fin (t + 1)) → maskingAuxType j.1) ×
      UDataHist n k t ↦ l2Sq (est t uh.1 uh.2).1 p.1)
      (unassistedKernel n α (maskingAuxMeasure μB) est hest t p) :=
    Integrable.of_bound hest_joint.aestronglyMeasurable 2 (ae_of_all _ fun uh ↦ by
      rw [Real.norm_of_nonneg (l2Sq_nonneg _ _)]; exact l2Sq_le_two _ p)
  have h1 : ∫ uh, l2Sq (est t uh.1 uh.2).1 p.1
        ∂(unassistedKernel n α (maskingAuxMeasure μB) est hest t p) =
      ∫ u', (∫ h, l2Sq (est t u' h).1 p.1 ∂(unassistedDataKernel n α est hest t (p, u')))
        ∂((maskingAuxMeasure μB).map (auxPrefix t)) := by
    rw [unassistedKernel_apply_eq_compProd]
    exact Measure.integral_compProd (by rwa [← unassistedKernel_apply_eq_compProd])
  have hinner_meas : Measurable (fun u' : (j : Fin (t + 1)) → maskingAuxType j.1 ↦
      ∫ h, l2Sq (est t u' h).1 p.1 ∂(unassistedDataKernel n α est hest t (p, u'))) := by
    rw [show (fun u' : (j : Fin (t + 1)) → maskingAuxType j.1 ↦
        ∫ h, l2Sq (est t u' h).1 p.1 ∂(unassistedDataKernel n α est hest t (p, u'))) =
        fun u' ↦ ∑ h : UDataHist n k t,
          (unassistedDataKernel n α est hest t (p, u') {h}).toReal * l2Sq (est t u' h).1 p.1 by
      ext u'; rw [integral_fintype Integrable.of_finite]; simp [Measure.real, smul_eq_mul]]
    refine Finset.measurable_sum _ fun h _ ↦ Measurable.mul
      (((unassistedDataKernel n α est hest t).measurable_coe
        (measurableSet_singleton h)).comp measurable_prodMk_left |>.ennreal_toReal)
      ((measurable_l2Sq_right p.1).comp (measurable_subtype_coe.comp (hest t h)))
  have h2 : ∫ u', (∫ h, l2Sq (est t u' h).1 p.1
        ∂(unassistedDataKernel n α est hest t (p, u')))
        ∂((maskingAuxMeasure μB).map (auxPrefix t)) =
      ∫ bv, (∫ h, l2Sq (est t (fun j ↦ (bv.1 j.1, bv.2 j.1)) h).1 p.1
        ∂(unassistedDataKernel n α est hest t (p, fun j ↦ (bv.1 j.1, bv.2 j.1))))
        ∂(μB.prod uniform01Pi) :=
    integral_auxPrefix_maskingAuxMeasure μB t _ hinner_meas
  have hbv_meas : Measurable (fun bv : (ℕ → Bool) × (ℕ → ℝ) ↦
      ∫ h, l2Sq (est t (fun j ↦ (bv.1 j.1, bv.2 j.1)) h).1 p.1
        ∂(unassistedDataKernel n α est hest t (p, fun j ↦ (bv.1 j.1, bv.2 j.1)))) :=
    hinner_meas.comp (Measurable.of_eval fun j ↦
      ((measurable_pi_apply j.1).comp measurable_fst).prodMk
        ((measurable_pi_apply j.1).comp measurable_snd))
  have hbv_int : Integrable (fun bv : (ℕ → Bool) × (ℕ → ℝ) ↦
      ∫ h, l2Sq (est t (fun j ↦ (bv.1 j.1, bv.2 j.1)) h).1 p.1
        ∂(unassistedDataKernel n α est hest t (p, fun j ↦ (bv.1 j.1, bv.2 j.1))))
      (μB.prod uniform01Pi) := by
    refine Integrable.of_bound hbv_meas.aestronglyMeasurable 2 (ae_of_all _ fun bv ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun h ↦ l2Sq_nonneg _ _)]
    calc ∫ h, l2Sq (est t (fun j ↦ (bv.1 j.1, bv.2 j.1)) h).1 p.1
          ∂(unassistedDataKernel n α est hest t (p, fun j ↦ (bv.1 j.1, bv.2 j.1)))
        ≤ ∫ _h : UDataHist n k t, (2 : ℝ)
            ∂(unassistedDataKernel n α est hest t (p, fun j ↦ (bv.1 j.1, bv.2 j.1))) :=
          integral_mono Integrable.of_finite (integrable_const _) fun h ↦ l2Sq_le_two _ p
      _ = 2 := by simp
  have hbit : MeasurableSet {b : ℕ → Bool | b t = true} := by
    change MeasurableSet ((fun b : ℕ → Bool ↦ b t) ⁻¹' {true})
    exact (measurable_pi_apply t) (measurableSet_singleton true)
  have hind : (fun b : ℕ → Bool ↦ if b t then (1 : ℝ) else 0) =
      {b : ℕ → Bool | b t = true}.indicator 1 := by
    ext b; by_cases hbt : b t = true <;> simp [hbt]
  have hi2 : Integrable (fun b : ℕ → Bool ↦ if b t then (1 : ℝ) else 0) μB := by
    rw [hind]; exact (integrable_const 1).indicator hbit
  have hcond_int : Integrable (fun b : ℕ → Bool ↦
      2 * ((1 - 1 / (k : ℝ)) / maskingDenom n α b t) + (if b t then (1 : ℝ) else 0)) μB :=
    ((integrable_maskingSigmaSq_integrand k hn0 α μB t).const_mul 2).add hi2
  have hrhs : ∫ b, (2 * ((1 - 1 / (k : ℝ)) / maskingDenom n α b t) +
      (if b t then (1 : ℝ) else 0)) ∂μB =
      2 * maskingSigmaSq k n α μB t + μB.real {b | b t = true} := by
    rw [integral_add ((integrable_maskingSigmaSq_integrand k hn0 α μB t).const_mul 2) hi2,
      integral_const_mul, ← maskingSigmaSq_def, hind, integral_indicator_one hbit]
  calc ∫ uh, l2Sq (est t uh.1 uh.2).1 p.1
        ∂(unassistedKernel n α (maskingAuxMeasure μB) est hest t p)
      = ∫ b, (∫ v, (∫ h, l2Sq (est t (fun j ↦ (b j.1, v j.1)) h).1 p.1
          ∂(unassistedDataKernel n α est hest t (p, fun j ↦ (b j.1, v j.1))))
          ∂uniform01Pi) ∂μB := h1.trans (h2.trans (MeasureTheory.integral_prod _ hbv_int))
    _ ≤ ∫ b, (2 * ((1 - 1 / (k : ℝ)) / maskingDenom n α b t) +
          (if b t then (1 : ℝ) else 0)) ∂μB :=
        integral_mono hbv_int.integral_prod_left hcond_int fun b ↦
          integral_l2Sq_maskingEst_conditional_le n α hn0 p b t
    _ = 2 * maskingSigmaSq k n α μB t + μB.real {b | b t = true} := hrhs
    _ ≤ 2 * maskingSigmaSq k n α μB t + c * maskingSigmaSq k n α μB t := by linarith [hb t]
    _ ≤ 2 * maskingSigmaSq k n α μB t + 2 * (c * maskingSigmaSq k n α μB t) := by
        linarith [mul_nonneg hc.le (maskingSigmaSq_nonneg k n α μB t)]
    _ = 2 * maskingSigmaSq k n α μB t * (1 + c) := by ring

/-- Existence of a randomized estimator sequence in the unassisted setting achieving worst-case
expected $\ell_2^2$ risk at most $2 \sigma_t^2 (1 + c)$ whenever
$\mathbb{P}(B_i = 1) \le c \sigma_i^2$. -/
theorem masking_minimaxRisk_upper_bound {k : ℕ} [NeZero k] (n : ℕ → ℕ) (hn0 : 0 < n 0)
    (α : ℕ → unitInterval) (μB : Measure (ℕ → Bool)) [IsProbabilityMeasure μB] {c : ℝ}
    (hc : 0 < c) (hb : ∀ i : ℕ, μB.real {b | b i = true} ≤ c * maskingSigmaSq k n α μB i) :
    ∃ (U : ℕ → Type) (_ : ∀ i, MeasurableSpace (U i)) (μU : Measure (∀ i, U i))
      (_ : IsProbabilityMeasure μU)
      (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
      (hest : ∀ i h, Measurable (fun u ↦ est i u h)),
      ∀ (t : ℕ) (p : Simplex k),
        ∫ uh, l2Sq (est t uh.1 uh.2).1 p.1 ∂(unassistedKernel n α μU est hest t p) ≤
          2 * maskingSigmaSq k n α μB t * (1 + c) :=
  ⟨maskingAuxType, fun _ ↦ inferInstance, maskingAuxMeasure μB, inferInstance,
    maskingEst n α hn0, measurable_maskingEst n α hn0,
    fun t p ↦ maskingEst_integral_l2Sq_le n hn0 α μB hc hb t p⟩

/-- Minimax risk specialization on `maskingAuxMeasure μB` and `maskingEst`. -/
theorem masking_unassistedMinimaxRisk_le {k : ℕ} [NeZero k] (n : ℕ → ℕ) (hn0 : 0 < n 0)
    (α : ℕ → unitInterval) (μB : Measure (ℕ → Bool)) [IsProbabilityMeasure μB] {c : ℝ}
    (hc : 0 < c) (hb : ∀ i : ℕ, μB.real {b | b i = true} ≤ c * maskingSigmaSq k n α μB i)
    (t : ℕ) :
    unassistedMinimaxRisk n α (maskingAuxMeasure μB) (maskingEst (k := k) n α hn0)
      (measurable_maskingEst (k := k) n α hn0) t ≤
      ENNReal.ofReal (2 * maskingSigmaSq k n α μB t * (1 + c)) := by
  let est := maskingEst (k := k) n α hn0
  let hest := measurable_maskingEst (k := k) n α hn0
  let P := unassistedKernel n α (maskingAuxMeasure μB) est hest t
  let f : (((j : Fin (t + 1)) → maskingAuxType j.1) × UDataHist n k t) → Simplex k :=
    fun uh ↦ est t uh.1 uh.2
  have hf_meas : Measurable f := measurable_from_prod_countable_left (hest t)
  let κ : Kernel (((j : Fin (t + 1)) → maskingAuxType j.1) × UDataHist n k t) (Simplex k) :=
    Kernel.deterministic f hf_meas
  have hκ : IsMarkovKernel κ := by dsimp [κ]; infer_instance
  rw [unassistedMinimaxRisk_def]
  refine (minimaxRisk_le_iSup_estimatorRisk (l2Loss (k := k)) P κ).trans (iSup_le fun p ↦ ?_)
  rw [estimatorRisk_def, Kernel.lintegral_comp _ _ _ (measurable_l2Loss_left p)]
  have hdirac : (∫⁻ uh, ∫⁻ q, l2Loss p q ∂(κ uh) ∂(P p)) =
      ∫⁻ uh, ENNReal.ofReal (l2Sq (f uh).1 p.1) ∂(P p) := by
    refine lintegral_congr_ae (ae_of_all _ fun uh ↦ ?_)
    dsimp [κ]
    rw [Kernel.deterministic_apply, lintegral_dirac' _ (measurable_l2Loss_left p), l2Loss_def,
      l2Sq_comm]
  have hf_int : Integrable (fun uh ↦ l2Sq (f uh).1 p.1) (P p) := by
    refine Integrable.of_bound
      ((measurable_l2Sq_right p.1).comp (measurable_subtype_coe.comp hf_meas)).aestronglyMeasurable
      2 (ae_of_all _ fun uh ↦ ?_)
    rw [Real.norm_of_nonneg (l2Sq_nonneg _ _)]; exact l2Sq_le_two _ p
  rw [hdirac, ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun uh ↦ l2Sq_nonneg _ _)]
  exact ENNReal.ofReal_le_ofReal (maskingEst_integral_l2Sq_le n hn0 α μB hc hb t p)

end MaskingTheorem3

end Papers.arxiv_2608_31091
