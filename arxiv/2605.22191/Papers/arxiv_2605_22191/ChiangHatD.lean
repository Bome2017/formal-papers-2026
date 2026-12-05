module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuche Wang, Adarsh Barik, Vincent Y. F.
   Tan, "Bandit Convex Optimization with Gradient Prediction Adaptivity", arXiv:2605.22191 (v1),
   https://arxiv.org/abs/2605.22191v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2605_22191.ChiangDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration

/-!
# Expected Residual and Coordinate Drift Bounds (`arXiv:2605.22191v1`)

Expected squared estimator residual bound and unconditional proof of the cumulative coordinate
gradient drift inequality in terms of gradient variation $D_T$ and center movement
$\sum_{t < T - 1} \mathbb{E}[\|y_{t+1} - y_t\|^2]$.

## Main declarations
* `sum_integral_chiangGrad_sub_pred_sq_le`: cumulative expected squared residual bound
  $\sum_{t < T} \mathbb{E}[\|\widehat g_t - m_t\|^2] \le 3 d^2 \sum_{t < T} \mathbb{E}[\widehat D_t]
  + \frac{3}{2} d^2 \beta^2 \delta^2 T$.
* `integral_eval_indep_uniform`: expectation decoupling for evaluating an adapted coordinate
  family at an independent uniform coordinate draw.
* `sum_integral_hatD_le`: unconditional proof of the cumulative coordinate drift bound via
  coordinatewise persistence recurrence, uniform coordinate independence, and Young's inequality.

## Source correspondence
* Appendix B.3 (`app:comp_chiang`, `app_two_point.tex:488-527`, including `eq:hatD` at
  `app_two_point.tex:526`) of `arXiv:2605.22191v1`.

## Formalization Notes
None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_22191

/-! ### Cumulative Estimator Residual Bound -/

section ResidualBound

private lemma integrable_sq_real_of_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : Ω → ℝ} (hφ : Measurable[mΩ] φ) {C : ℝ}
    (hbdd : ∀ ω, |φ ω| ≤ C) : Integrable (fun ω ↦ φ ω ^ 2) P :=
  Integrable.of_bound (hφ.pow_const 2).aestronglyMeasurable (C ^ 2)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbdd ω) 2)

/-- Cumulative expected squared residual bound between `chiangGrad` and `chiangPred` in terms of
expected coordinate drift `hatD` and exploration bias `(3/2) d^2 β^2 δ^2 T`. -/
theorem sum_integral_chiangGrad_sub_pred_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (F : Filtration ℕ mΩ) (dom : BcoDomain d)
    {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) {i : ℕ → Ω → Fin d}
    (hi_adapt : ∀ t, Measurable[F (t + 1)] (i t))
    (y0 : EuclideanSpace ℝ (Fin d)) {η δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ dom.r) (T : ℕ) :
    let y := chiangCenter dom (fun t ↦ (f t).fn) i y0 η δ
    let m := chiangPred dom (fun t ↦ (f t).fn) i y0 η δ
    let gHat := chiangGrad dom (fun t ↦ (f t).fn) i y0 η δ
    ∑ t ∈ Finset.range T, ∫ ω, ‖gHat t ω - m t ω‖ ^ 2 ∂P ≤
      3 * (d : ℝ) ^ 2 * ∑ t ∈ Finset.range T, ∫ ω,
          hatD (fun s ↦ (f s).grad) (fun s ↦ y s ω) (fun s ↦ i s ω) t ∂P +
        (3 / 2 : ℝ) * (d : ℝ) ^ 2 * β ^ 2 * δ ^ 2 * T := by
  intro y m gHat
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hzero : ∀ t ω, gHat t ω - m t ω = 0 := fun _ _ ↦ Subsingleton.elim _ _
    simp [hzero]
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hβ : 0 ≤ β := (f 0).nonneg_beta_of_domain dom
  have hf_meas : ∀ t, Measurable (f t).fn := fun t ↦ (f t).measurable_fn
  have hy_adapt : ∀ t, Measurable[F t] (y t) :=
    measurable_chiangCenter F dom hf_meas hi_adapt y0 η δ
  have hα0 : 0 ≤ δ / dom.r := div_nonneg hδ0.le dom.r_pos.le
  have hα1 : δ / dom.r ≤ 1 := (div_le_one dom.r_pos).2 hδr
  have hy_X : ∀ t ω, y t ω ∈ dom.X := fun t ω ↦
    dom.shrunkSet_subset_X hα0 hα1 (chiangCenter_mem_shrunkSet dom _ i y0 η δ t ω)
  have hterm : ∀ t ∈ Finset.range T,
      ∫ ω, ‖gHat t ω - m t ω‖ ^ 2 ∂P ≤
        3 * (d : ℝ) ^ 2 * ∫ ω,
            hatD (fun s ↦ (f s).grad) (fun s ↦ y s ω) (fun s ↦ i s ω) t ∂P +
          (3 / 2 : ℝ) * (d : ℝ) ^ 2 * β ^ 2 * δ ^ 2 := fun t _ ↦ by
    have hlhs_meas : Measurable[mΩ] (fun ω ↦ ‖gHat t ω - m t ω‖ ^ 2) :=
      ((((measurable_chiangGrad F dom hf_meas hi_adapt y0 η δ t).mono (F.le (t + 1)) le_rfl).sub
        ((measurable_chiangPred F dom hf_meas hi_adapt y0 η δ t).mono (F.le t) le_rfl)).norm
        ).pow_const 2
    have hlhs_int : Integrable (fun ω ↦ ‖gHat t ω - m t ω‖ ^ 2) P :=
      Integrable.of_bound hlhs_meas.aestronglyMeasurable ((d : ℝ) ^ 2 * (2 * L) ^ 2)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          dsimp only [gHat, m]; rw [norm_sq_chiangGrad_sub_pred]
          have hv := abs_coordSlope_le dom (f t) hL (i t ω) hδ0 hδr
            (chiangCenter_mem_shrunkSet dom (fun s ↦ (f s).fn) i y0 η δ t ω)
          have hm := abs_chiangPred_apply_le dom f hL i y0 η hδ0 hδr t ω (i t ω)
          have hdiff : |coordSlope d (f t).fn (chiangCenter dom (fun t ↦ (f t).fn) i y0 η δ t ω)
              (i t ω) δ - chiangPred dom (fun t ↦ (f t).fn) i y0 η δ t ω (i t ω)| ≤ 2 * L := by
            linarith [abs_sub (coordSlope d (f t).fn
              (chiangCenter dom (fun t ↦ (f t).fn) i y0 η δ t ω) (i t ω) δ)
              (chiangPred dom (fun t ↦ (f t).fn) i y0 η δ t ω (i t ω))]
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
          rw [sq_abs] at hsq
          exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
    have hD_int : Integrable _ P := integrable_hatD F f hL hy_adapt hy_X hi_adapt t
    have hmono := integral_mono hlhs_int
      ((hD_int.const_mul (3 * (d : ℝ) ^ 2)).add (integrable_const _))
      (fun ω ↦ chiangGrad_sub_pred_sq_le_hatD dom f hβ i y0 η hδ0 hδr t ω)
    simpa only [Pi.add_apply, integral_add (hD_int.const_mul (3 * (d : ℝ) ^ 2))
      (integrable_const _), integral_const_mul, integral_const, smul_eq_mul, probReal_univ,
      one_mul] using hmono
  calc ∑ t ∈ Finset.range T, ∫ ω, ‖gHat t ω - m t ω‖ ^ 2 ∂P
      ≤ ∑ t ∈ Finset.range T, (3 * (d : ℝ) ^ 2 *
          ∫ ω, hatD (fun s ↦ (f s).grad) (fun s ↦ y s ω) (fun s ↦ i s ω) t ∂P +
          (3 / 2 : ℝ) * (d : ℝ) ^ 2 * β ^ 2 * δ ^ 2) := Finset.sum_le_sum hterm
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_comm (T : ℝ)]

end ResidualBound

/-! ### Unconditional Proof of the Cumulative Coordinate Drift Bound -/

section EqHatD

private lemma one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 :=
  (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).2 (Real.exp_one_lt_d9.trans (by norm_num))

private lemma add_sq_le_young {a b ε : ℝ} (hε : 0 < ε) :
    (a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 := by
  have h1 : 0 ≤ (ε * a - b) ^ 2 := sq_nonneg _
  have h2 : ε * ((1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 - (a + b) ^ 2) = (ε * a - b) ^ 2 := by
    field_simp [hε.ne']; ring
  nlinarith

/-- Expectation of `g (i ω) ω` equals `(1 / d) * ∑ j, ∫ ω, g j ω ∂P` when each `g j` is
`m`-measurable and `i` is uniformly distributed on `Fin d` and independent of `m`. -/
lemma integral_eval_indep_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} [NeZero d] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {i : Ω → Fin d} (hi_meas : Measurable[mΩ] i)
    (hi_law : HasLaw i (PMF.uniformFintype (Fin d)).toMeasure P)
    (hi_indep : Indep m (MeasurableSpace.comap i inferInstance) P)
    {g : Fin d → Ω → ℝ} (hg_meas : ∀ j, Measurable[m] (g j))
    (hg_int : ∀ j, Integrable (g j) P) :
    ∫ ω, g (i ω) ω ∂P = (1 / (d : ℝ)) * ∑ j : Fin d, ∫ ω, g j ω ∂P := by
  let ind : Fin d → Ω → ℝ := fun j ω ↦ if i ω = j then (1 : ℝ) else 0
  have heq : (fun ω ↦ g (i ω) ω) = fun ω ↦ ∑ j : Fin d, ind j ω * g j ω := by
    ext ω; simp [ind]
  have hind_meas : ∀ j, Measurable[MeasurableSpace.comap i inferInstance] (ind j) := fun j ↦
    Measurable.ite ((measurableSet_singleton j).preimage (comap_measurable i))
      measurable_const measurable_const
  have hprod_int : ∀ j, Integrable (fun ω ↦ ind j ω * g j ω) P := fun j ↦
    Integrable.mono' (hg_int j).norm
      (((hind_meas j).mono hi_meas.comap_le le_rfl).aestronglyMeasurable.mul
        ((hg_meas j).mono hm le_rfl).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |ind j ω| ≤ 1 := by dsimp [ind]; split_ifs <;> norm_num
        exact mul_le_of_le_one_left (abs_nonneg _) h1)
  have hterm : ∀ j, ∫ ω, ind j ω * g j ω ∂P = (1 / (d : ℝ)) * ∫ ω, g j ω ∂P := fun j ↦ by
    have hifun : (ind j) ⟂ᵢ[P] (g j) :=
      indep_of_indep_of_le hi_indep.symm (hind_meas j).comap_le (hg_meas j).comap_le
    have hmul := IndepFun.integral_fun_mul_eq_mul_integral hifun
      ((hind_meas j).mono hi_meas.comap_le le_rfl).aestronglyMeasurable
      ((hg_meas j).mono hm le_rfl).aestronglyMeasurable
    have hind_exp : ∫ ω, ind j ω ∂P = 1 / (d : ℝ) := by
      let φ : Fin d → ℝ := ({j} : Set (Fin d)).indicator 1
      have hcomp : ind j = φ ∘ i := by
        ext ω; dsimp [ind, φ]; rw [Set.indicator_apply]; by_cases h : i ω = j <;> simp [h]
      rw [hcomp, hi_law.integral_comp (measurable_of_finite φ).aestronglyMeasurable]
      dsimp [φ]
      rw [integral_indicator_one (MeasurableSet.singleton j), measureReal_def,
        PMF.toMeasure_apply_singleton _ j (MeasurableSet.singleton j), PMF.uniformFintype_apply,
        Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
    rw [hmul, hind_exp]
  rw [heq, integral_finsetSum Finset.univ fun j _ ↦ hprod_int j]
  simp_rw [hterm, ← Finset.mul_sum]

private lemma integral_ite_ne_indep_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} [NeZero d] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {i : Ω → Fin d} (hi_meas : Measurable[mΩ] i)
    (hi_law : HasLaw i (PMF.uniformFintype (Fin d)).toMeasure P)
    (hi_indep : Indep m (MeasurableSpace.comap i inferInstance) P)
    (j : Fin d) {g : Ω → ℝ} (hg_meas : Measurable[m] g) :
    ∫ ω, (if i ω = j then (0 : ℝ) else g ω) ∂P = (1 - 1 / (d : ℝ)) * ∫ ω, g ω ∂P := by
  let ind : Ω → ℝ := fun ω ↦ if i ω = j then (0 : ℝ) else 1
  have heq : (fun ω ↦ if i ω = j then (0 : ℝ) else g ω) = fun ω ↦ ind ω * g ω := by
    ext ω; dsimp [ind]; split_ifs <;> ring
  have hind_meas : Measurable[MeasurableSpace.comap i inferInstance] ind :=
    Measurable.ite ((measurableSet_singleton j).preimage (comap_measurable i))
      measurable_const measurable_const
  have hifun : ind ⟂ᵢ[P] g :=
    indep_of_indep_of_le hi_indep.symm hind_meas.comap_le hg_meas.comap_le
  have hmul := IndepFun.integral_fun_mul_eq_mul_integral hifun
    (hind_meas.mono hi_meas.comap_le le_rfl).aestronglyMeasurable
    (hg_meas.mono hm le_rfl).aestronglyMeasurable
  have hind_exp : ∫ ω, ind ω ∂P = 1 - 1 / (d : ℝ) := by
    let φ : Fin d → ℝ := fun k ↦ 1 - ({j} : Set (Fin d)).indicator 1 k
    have hcomp : ind = φ ∘ i := by
      ext ω; dsimp [ind, φ]; rw [Set.indicator_apply]; by_cases h : i ω = j <;> simp [h]
    rw [hcomp, hi_law.integral_comp (measurable_of_finite φ).aestronglyMeasurable]
    have hint1 : Integrable (fun _ : Fin d ↦ (1 : ℝ)) (PMF.uniformFintype (Fin d)).toMeasure :=
      integrable_const _
    have hint2 : Integrable (({j} : Set (Fin d)).indicator (1 : Fin d → ℝ))
        (PMF.uniformFintype (Fin d)).toMeasure := Integrable.of_finite
    dsimp [φ]
    rw [integral_sub hint1 hint2, integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_indicator_one (MeasurableSet.singleton j), measureReal_def,
      PMF.toMeasure_apply_singleton _ j (MeasurableSet.singleton j), PMF.uniformFintype_apply,
      Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  rw [heq, hmul, hind_exp]

private def coordGradStepVar {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {L β : ℝ}
    (f : ℕ → SmoothConvexLoss X L β) (y : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → Fin d → ℝ
  | 0, j => |(f 0).grad (y 0) j|
  | s + 1, j =>
      |(f (s + 1)).grad (y (s + 1)) j - (f s).grad (y (s + 1)) j| +
        |(f s).grad (y (s + 1)) j - (f s).grad (y s) j|

private def coordPersistRec {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {L β : ℝ}
    (f : ℕ → SmoothConvexLoss X L β) (y : ℕ → EuclideanSpace ℝ (Fin d))
    (i : ℕ → Fin d) : ℕ → Fin d → ℝ
  | 0, j => coordGradStepVar f y 0 j
  | t + 1, j =>
      (if i t = j then 0 else coordPersistRec f y i t j) + coordGradStepVar f y (t + 1) j

private lemma coordGradStepVar_nonneg {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {L β : ℝ}
    (f : ℕ → SmoothConvexLoss X L β) (y : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (j : Fin d) :
    0 ≤ coordGradStepVar f y t j := by
  cases t with
  | zero => exact abs_nonneg _
  | succ s => exact add_nonneg (abs_nonneg _) (abs_nonneg _)

private lemma coordPersistRec_nonneg {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {L β : ℝ}
    (f : ℕ → SmoothConvexLoss X L β) (y : ℕ → EuclideanSpace ℝ (Fin d))
    (i : ℕ → Fin d) (t : ℕ) (j : Fin d) : 0 ≤ coordPersistRec f y i t j := by
  induction t with
  | zero => exact coordGradStepVar_nonneg f y 0 j
  | succ t ih =>
      dsimp only [coordPersistRec]
      refine add_nonneg ?_ (coordGradStepVar_nonneg f y (t + 1) j)
      split_ifs
      · exact le_rfl
      · exact ih

private lemma abs_grad_sub_prevCoordGrad_le_rec {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {L β : ℝ} (f : ℕ → SmoothConvexLoss X L β) (y : ℕ → EuclideanSpace ℝ (Fin d))
    (i : ℕ → Fin d) (t : ℕ) (j : Fin d) :
    |(f t).grad (y t) j - prevCoordGrad (fun s ↦ (f s).grad) y i t j| ≤
      coordPersistRec f y i t j := by
  induction t with
  | zero => simp [coordPersistRec, coordGradStepVar]
  | succ t ih =>
      rw [prevCoordGrad_succ]
      dsimp only [coordPersistRec, coordGradStepVar]
      have htri2 : |(f (t + 1)).grad (y (t + 1)) j - (f t).grad (y t) j| ≤
          |(f (t + 1)).grad (y (t + 1)) j - (f t).grad (y (t + 1)) j| +
            |(f t).grad (y (t + 1)) j - (f t).grad (y t) j| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          ((f (t + 1)).grad (y (t + 1)) j - (f t).grad (y (t + 1)) j)
          ((f t).grad (y (t + 1)) j - (f t).grad (y t) j)
      split_ifs with h
      · simpa using htri2
      · have htri1 : |(f (t + 1)).grad (y (t + 1)) j -
            prevCoordGrad (fun s ↦ (f s).grad) y i t j| ≤
            |(f (t + 1)).grad (y (t + 1)) j - (f t).grad (y t) j| +
              |(f t).grad (y t) j - prevCoordGrad (fun s ↦ (f s).grad) y i t j| := by
          simpa [sub_add_sub_cancel] using abs_add_le
            ((f (t + 1)).grad (y (t + 1)) j - (f t).grad (y t) j)
            ((f t).grad (y t) j - prevCoordGrad (fun s ↦ (f s).grad) y i t j)
        linarith

private lemma measurable_coordGradStepVar {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (F : Filtration ℕ mΩ) {X : Set (EuclideanSpace ℝ (Fin d))} {L β : ℝ}
    (f : ℕ → SmoothConvexLoss X L β) {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hy : ∀ t, Measurable[F t] (y t)) :
    ∀ t (j : Fin d), Measurable[F t] (fun ω ↦ coordGradStepVar f (fun s ↦ y s ω) t j)
  | 0, j =>
      continuous_abs.measurable.comp ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j
        ).measurable.comp ((f 0).measurable_grad.comp (hy 0)))
  | s + 1, j => by
      have hy1 := hy (s + 1)
      have hy0 := (hy s).mono (F.mono (Nat.le_succ s)) le_rfl
      have hcoord : ∀ t (z : Ω → EuclideanSpace ℝ (Fin d)), Measurable[F (s + 1)] z →
          Measurable[F (s + 1)] (fun ω ↦ (f t).grad (z ω) j) := fun t z hz ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp
          ((f t).measurable_grad.comp hz)
      exact (continuous_abs.measurable.comp
        ((hcoord (s + 1) (y (s + 1)) hy1).sub (hcoord s (y (s + 1)) hy1))).add
        (continuous_abs.measurable.comp ((hcoord s (y (s + 1)) hy1).sub (hcoord s (y s) hy0)))

private lemma measurable_coordPersistRec {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (F : Filtration ℕ mΩ) {X : Set (EuclideanSpace ℝ (Fin d))} {L β : ℝ}
    (f : ℕ → SmoothConvexLoss X L β) {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hy : ∀ t, Measurable[F t] (y t)) {i : ℕ → Ω → Fin d}
    (hi : ∀ t, Measurable[F (t + 1)] (i t)) (t : ℕ) (j : Fin d) :
    Measurable[F t] (fun ω ↦ coordPersistRec f (fun s ↦ y s ω) (fun s ↦ i s ω) t j) := by
  induction t with
  | zero => exact measurable_coordGradStepVar F f hy 0 j
  | succ t ih =>
      have ih' := ih.mono (F.mono (Nat.le_succ t)) le_rfl
      have hite : Measurable[F (t + 1)] (fun ω ↦
          if i t ω = j then (0 : ℝ)
          else coordPersistRec f (fun s ↦ y s ω) (fun s ↦ i s ω) t j) :=
        Measurable.ite ((measurableSet_singleton j).preimage (hi t)) measurable_const ih'
      exact hite.add (measurable_coordGradStepVar F f hy (t + 1) j)

private lemma coordGradStepVar_le {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {L β : ℝ}
    (f : ℕ → SmoothConvexLoss X L β) (hL : 0 ≤ L) {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hy : ∀ t, y t ∈ X) (t : ℕ) (j : Fin d) :
    coordGradStepVar f y t j ≤ 4 * L := by
  have hnorm : ∀ s r, |(f s).grad (y r) j| ≤ L := fun s r ↦
    (PiLp.norm_apply_le _ _).trans ((f s).grad_norm_le _ (hy r))
  cases t with
  | zero => dsimp [coordGradStepVar]; linarith [hnorm 0 0]
  | succ s =>
      dsimp [coordGradStepVar]
      linarith [abs_sub ((f (s + 1)).grad (y (s + 1)) j) ((f s).grad (y (s + 1)) j),
        abs_sub ((f s).grad (y (s + 1)) j) ((f s).grad (y s) j),
        hnorm (s + 1) (s + 1), hnorm s (s + 1), hnorm s s]

private lemma coordPersistRec_le {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {L β : ℝ}
    (f : ℕ → SmoothConvexLoss X L β) (hL : 0 ≤ L) {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hy : ∀ t, y t ∈ X) (i : ℕ → Fin d) (t : ℕ) (j : Fin d) :
    coordPersistRec f y i t j ≤ ((t + 1 : ℕ) : ℝ) * (4 * L) := by
  induction t with
  | zero => dsimp only [coordPersistRec]; simpa using coordGradStepVar_le f hL hy 0 j
  | succ t ih =>
      dsimp only [coordPersistRec]
      have h1 : (if i t = j then (0 : ℝ) else coordPersistRec f y i t j) ≤
          ((t + 1 : ℕ) : ℝ) * (4 * L) := by
        split_ifs
        · positivity
        · exact ih
      have h2 := coordGradStepVar_le f hL hy (t + 1) j
      push_cast at h1 ⊢
      linarith

private lemma sum_integral_coordGradStepVar_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β)
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hy_mem : ∀ t ω, y t ω ∈ dom.X)
    (hz_int : ∀ t j, Integrable (fun ω ↦ coordGradStepVar f (fun s ↦ y s ω) t j ^ 2) P)
    (hydiff_int : ∀ s, Integrable (fun ω ↦ ‖y (s + 1) ω - y s ω‖ ^ 2) P) :
    (∑ j : Fin d, ∫ ω, coordGradStepVar f (fun s ↦ y s ω) 0 j ^ 2 ∂P ≤ gradVarRound dom.X f 0) ∧
    (∀ s, ∑ j : Fin d, ∫ ω, coordGradStepVar f (fun r ↦ y r ω) (s + 1) j ^ 2 ∂P ≤
      2 * gradVarRound dom.X f (s + 1) + 2 * β ^ 2 * ∫ ω, ‖y (s + 1) ω - y s ω‖ ^ 2 ∂P) := by
  refine ⟨?_, fun s ↦ ?_⟩
  · have hpw : ∀ ω, ∑ j : Fin d, coordGradStepVar f (fun s ↦ y s ω) 0 j ^ 2 ≤
        gradVarRound dom.X f 0 := fun ω ↦ by
      have hsq : ∑ j : Fin d, coordGradStepVar f (fun s ↦ y s ω) 0 j ^ 2 =
          ‖(f 0).grad (y 0 ω)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [coordGradStepVar, Real.norm_eq_abs]
      rw [hsq]; exact norm_grad_zero_sq_le_gradVarRound dom.X f (hy_mem 0 ω)
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hz_int 0 j]
    simpa [probReal_univ] using integral_mono
      (integrable_finsetSum Finset.univ fun j _ ↦ hz_int 0 j) (integrable_const _) hpw
  · have hpw : ∀ ω, ∑ j : Fin d, coordGradStepVar f (fun r ↦ y r ω) (s + 1) j ^ 2 ≤
        2 * gradVarRound dom.X f (s + 1) + 2 * β ^ 2 * ‖y (s + 1) ω - y s ω‖ ^ 2 := fun ω ↦ by
      have hsq : ∑ j : Fin d, coordGradStepVar f (fun r ↦ y r ω) (s + 1) j ^ 2 ≤
          2 * ‖(f (s + 1)).grad (y (s + 1) ω) - (f s).grad (y (s + 1) ω)‖ ^ 2 +
            2 * ‖(f s).grad (y (s + 1) ω) - (f s).grad (y s ω)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        dsimp [coordGradStepVar]
        change (|(f (s + 1)).grad (y (s + 1) ω) j - (f s).grad (y (s + 1) ω) j| +
            |(f s).grad (y (s + 1) ω) j - (f s).grad (y s ω) j|) ^ 2 ≤
          2 * |(f (s + 1)).grad (y (s + 1) ω) j - (f s).grad (y (s + 1) ω) j| ^ 2 +
            2 * |(f s).grad (y (s + 1) ω) j - (f s).grad (y s ω) j| ^ 2
        nlinarith [sq_nonneg (|(f (s + 1)).grad (y (s + 1) ω) j - (f s).grad (y (s + 1) ω) j| -
          |(f s).grad (y (s + 1) ω) j - (f s).grad (y s ω) j|)]
      have hvar := norm_grad_succ_sub_sq_le_gradVarRound dom.X f s (hy_mem (s + 1) ω)
      have hsm : ‖(f s).grad (y (s + 1) ω) - (f s).grad (y s ω)‖ ^ 2 ≤
          β ^ 2 * ‖y (s + 1) ω - y s ω‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
          ((f s).smoothOn _ (hy_mem (s + 1) ω) _ (hy_mem s ω)) 2
      linarith
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hz_int (s + 1) j]
    have hmono := integral_mono (integrable_finsetSum Finset.univ fun j _ ↦ hz_int (s + 1) j)
      ((integrable_const (2 * gradVarRound dom.X f (s + 1))).add
        ((hydiff_int s).const_mul (2 * β ^ 2))) hpw
    simpa only [Pi.add_apply, integral_add (integrable_const _)
      ((hydiff_int s).const_mul (2 * β ^ 2)), integral_const_mul, integral_const, smul_eq_mul,
      probReal_univ, one_mul] using hmono

/-- Unconditional bound on cumulative expected coordinate gradient drift:
`∑_{t < T} E[hatD_t] ≤ 4 d^2 D_T + 8 d β^2 log T ∑_{t < T - 1} E[‖y_{t+1} - y_t‖^2]`. -/
theorem sum_integral_hatD_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {i : ℕ → Ω → Fin d} (hi_adapt : ∀ t, Measurable[F (t + 1)] (i t))
    (hi_law : ∀ t, HasLaw (i t) (PMF.uniformFintype (Fin d)).toMeasure P)
    (hi_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (i t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β)
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hy_meas : ∀ t, Measurable[F t] (y t))
    (hy_mem : ∀ t ω, y t ω ∈ dom.X) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ∫ ω, hatD (fun s ↦ (f s).grad) (fun s ↦ y s ω) (fun s ↦ i s ω) t ∂P ≤
      4 * (d : ℝ) ^ 2 * gradVariation dom.X f T +
        8 * (d : ℝ) * β ^ 2 * Real.log T *
          ∑ t ∈ Finset.range (T - 1), ∫ ω, ‖y (t + 1) ω - y t ω‖ ^ 2 ∂P := by
  by_cases hT0 : T = 0
  · subst hT0; simp
  have hT1 : 1 ≤ T := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hT0)
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  let z : ℕ → Fin d → Ω → ℝ := fun t j ω ↦ coordGradStepVar f (fun s ↦ y s ω) t j
  let U : ℕ → Fin d → Ω → ℝ :=
    fun t j ω ↦ coordPersistRec f (fun s ↦ y s ω) (fun s ↦ i s ω) t j
  have hz_meas : ∀ t j, Measurable[F t] (z t j) := fun t j ↦
    measurable_coordGradStepVar F f hy_meas t j
  have hU_meas : ∀ t j, Measurable[F t] (U t j) := fun t j ↦
    measurable_coordPersistRec F f hy_meas hi_adapt t j
  have hz_int : ∀ t j, Integrable (fun ω ↦ z t j ω ^ 2) P := fun t j ↦
    integrable_sq_real_of_bound ((hz_meas t j).mono (F.le t) le_rfl) fun ω ↦ by
      rw [abs_of_nonneg (coordGradStepVar_nonneg _ _ _ _)]
      exact coordGradStepVar_le f hL (fun s ↦ hy_mem s ω) t j
  have hU_int : ∀ t j, Integrable (fun ω ↦ U t j ω ^ 2) P := fun t j ↦
    integrable_sq_real_of_bound ((hU_meas t j).mono (F.le t) le_rfl) fun ω ↦ by
      rw [abs_of_nonneg (coordPersistRec_nonneg _ _ _ _ _)]
      exact coordPersistRec_le f hL (fun s ↦ hy_mem s ω) (fun s ↦ i s ω) t j
  have hU_indep_int : ∀ t, Integrable (fun ω ↦ U t (i t ω) ω ^ 2) P := fun t ↦ by
    have hm1 : Measurable[mΩ] (fun ω ↦ U t (i t ω) ω) := by
      have heq : (fun ω ↦ U t (i t ω) ω) =
          fun ω ↦ ∑ j : Fin d, if i t ω = j then U t j ω else 0 := by ext ω; simp
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite ?_ ?_ measurable_const
      · exact (measurableSet_singleton j).preimage ((hi_adapt t).mono (F.le (t + 1)) le_rfl)
      · exact (hU_meas t j).mono (F.le t) le_rfl
    refine integrable_sq_real_of_bound hm1 (C := ((t + 1 : ℕ) : ℝ) * (4 * L)) fun ω ↦ ?_
    rw [abs_of_nonneg (coordPersistRec_nonneg _ _ _ _ _)]
    exact coordPersistRec_le f hL (fun s ↦ hy_mem s ω) (fun s ↦ i s ω) t (i t ω)
  have hydiff_int : ∀ s, Integrable (fun ω ↦ ‖y (s + 1) ω - y s ω‖ ^ 2) P := fun s ↦
    integrable_sq_real_of_bound
      ((((hy_meas (s + 1)).mono (F.le (s + 1)) le_rfl).sub
        ((hy_meas s).mono (F.le s) le_rfl)).norm)
      fun ω ↦ by
        rw [abs_of_nonneg (norm_nonneg _)]
        exact dom.norm_sub_le_D (hy_mem (s + 1) ω) (hy_mem s ω)
  let u : ℕ → ℝ := fun t ↦ ∑ j : Fin d, ∫ ω, U t j ω ^ 2 ∂P
  let ζ : ℕ → ℝ := fun t ↦ ∑ j : Fin d, ∫ ω, z t j ω ^ 2 ∂P
  have hu_nn : ∀ t, 0 ≤ u t := fun t ↦
    Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hζ_nn : ∀ t, 0 ≤ ζ t := fun t ↦
    Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hD_le_u : ∀ t,
      ∫ ω, hatD (fun s ↦ (f s).grad) (fun s ↦ y s ω) (fun s ↦ i s ω) t ∂P ≤
        (1 / (d : ℝ)) * u t := fun t ↦ by
    have hpw : ∀ ω,
        hatD (fun s ↦ (f s).grad) (fun s ↦ y s ω) (fun s ↦ i s ω) t ≤ U t (i t ω) ω ^ 2 :=
      fun ω ↦ by
        rw [hatD_def, ← sq_abs ((f t).grad (y t ω) (i t ω) - _)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_grad_sub_prevCoordGrad_le_rec f (fun s ↦ y s ω) (fun s ↦ i s ω) t (i t ω)) 2
    have h1 := integral_mono (integrable_hatD F f hL hy_meas hy_mem hi_adapt t)
      (hU_indep_int t) hpw
    have h2 : ∫ ω, U t (i t ω) ω ^ 2 ∂P = (1 / (d : ℝ)) * u t :=
      integral_eval_indep_uniform (F.le t) ((hi_adapt t).mono (F.le (t + 1)) le_rfl)
        (hi_law t) (hi_indep t) (fun j ↦ (hU_meas t j).pow_const 2) (fun j ↦ hU_int t j)
    exact h1.trans_eq h2
  obtain ⟨hζ0_le, hζ_succ_le⟩ :=
    sum_integral_coordGradStepVar_sq_le dom f y hy_mem hz_int hydiff_int
  have hζ_sum_le : ∑ t ∈ Finset.range T, ζ t ≤
      2 * gradVariation dom.X f T +
        2 * β ^ 2 * ∑ s ∈ Finset.range (T - 1), ∫ ω, ‖y (s + 1) ω - y s ω‖ ^ 2 ∂P := by
    have hsplit : T = (T - 1) + 1 := (Nat.sub_add_cancel hT1).symm
    rw [hsplit, Finset.sum_range_succ', gradVariation_def, Finset.sum_range_succ']
    have htail : ∑ s ∈ Finset.range (T - 1), ζ (s + 1) ≤
        2 * ∑ s ∈ Finset.range (T - 1), gradVarRound dom.X f (s + 1) +
          2 * β ^ 2 * ∑ s ∈ Finset.range (T - 1), ∫ ω, ‖y (s + 1) ω - y s ω‖ ^ 2 ∂P := by
      calc ∑ s ∈ Finset.range (T - 1), ζ (s + 1)
          ≤ ∑ s ∈ Finset.range (T - 1), (2 * gradVarRound dom.X f (s + 1) +
              2 * β ^ 2 * ∫ ω, ‖y (s + 1) ω - y s ω‖ ^ 2 ∂P) :=
            Finset.sum_le_sum fun s _ ↦ hζ_succ_le s
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h0nn : 0 ≤ gradVarRound dom.X f 0 := gradVarRound_nonneg dom.X f 0
    simp only [Nat.add_sub_cancel] at htail ⊢
    linarith
  have hu_step_young : ∀ (t : ℕ) {ε : ℝ}, 0 < ε →
      u (t + 1) ≤ (1 + ε) * (1 - 1 / (d : ℝ)) * u t + (1 + 1 / ε) * ζ (t + 1) := by
    intro t ε hε
    have hterm : ∀ j : Fin d, ∫ ω, U (t + 1) j ω ^ 2 ∂P ≤
        (1 + ε) * (1 - 1 / (d : ℝ)) * ∫ ω, U t j ω ^ 2 ∂P +
          (1 + 1 / ε) * ∫ ω, z (t + 1) j ω ^ 2 ∂P := fun j ↦ by
      have hpw : ∀ ω, U (t + 1) j ω ^ 2 ≤
          (1 + ε) * (if i t ω = j then (0 : ℝ) else U t j ω ^ 2) +
            (1 + 1 / ε) * z (t + 1) j ω ^ 2 := fun ω ↦ by
        have hrec : U (t + 1) j ω =
            (if i t ω = j then 0 else U t j ω) + z (t + 1) j ω := rfl
        have hite_sq : (if i t ω = j then (0 : ℝ) else U t j ω) ^ 2 =
            if i t ω = j then 0 else U t j ω ^ 2 := by split_ifs <;> simp
        rw [hrec, ← hite_sq]; exact add_sq_le_young hε
      have hite_meas : Measurable[mΩ]
          (fun ω ↦ if i t ω = j then (0 : ℝ) else U t j ω ^ 2) :=
        Measurable.ite
          ((measurableSet_singleton j).preimage ((hi_adapt t).mono (F.le (t + 1)) le_rfl))
          measurable_const (((hU_meas t j).mono (F.le t) le_rfl).pow_const 2)
      have hite_int : Integrable (fun ω ↦ if i t ω = j then (0 : ℝ) else U t j ω ^ 2) P :=
        Integrable.mono' (hU_int t j) hite_meas.aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
            split_ifs
            · exact sq_nonneg _
            · exact le_rfl)
      have hmono := integral_mono (hU_int (t + 1) j)
        ((hite_int.const_mul (1 + ε)).add ((hz_int (t + 1) j).const_mul (1 + 1 / ε))) hpw
      have hide := integral_ite_ne_indep_uniform (F.le t)
        ((hi_adapt t).mono (F.le (t + 1)) le_rfl) (hi_law t) (hi_indep t) j
        ((hU_meas t j).pow_const 2)
      simpa only [Pi.add_apply, integral_add (hite_int.const_mul (1 + ε))
        ((hz_int (t + 1) j).const_mul (1 + 1 / ε)), integral_const_mul, hide,
        mul_assoc] using hmono
    calc u (t + 1)
        ≤ ∑ j : Fin d, ((1 + ε) * (1 - 1 / (d : ℝ)) * ∫ ω, U t j ω ^ 2 ∂P +
            (1 + 1 / ε) * ∫ ω, z (t + 1) j ω ^ 2 ∂P) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rcases eq_or_lt_of_le hT1 with rfl | hT2
  · have hD0 := hD_le_u 0
    have hu0 : u 0 = ζ 0 := rfl
    have hinv : (1 / (d : ℝ)) * ζ 0 ≤ 4 * (d : ℝ) ^ 2 * gradVarRound dom.X f 0 := by
      have hle1 : (1 / (d : ℝ)) ≤ 1 := div_le_one_of_le₀ hd1 hd_pos.le
      have hle2 : (1 : ℝ) ≤ 4 * (d : ℝ) ^ 2 := by nlinarith
      calc (1 / (d : ℝ)) * ζ 0 ≤ (1 / (d : ℝ)) * gradVarRound dom.X f 0 :=
            mul_le_mul_of_nonneg_left hζ0_le (by positivity)
        _ ≤ 4 * (d : ℝ) ^ 2 * gradVarRound dom.X f 0 :=
            mul_le_mul_of_nonneg_right (hle1.trans hle2) (gradVarRound_nonneg dom.X f 0)
    simpa [hu0] using hD0.trans hinv
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hT2) with rfl | hT3
    · have hu0 : u 0 = ζ 0 := rfl
      have hu1 : u 1 ≤ 2 * (1 - 1 / (d : ℝ)) * u 0 + 2 * ζ 1 := by
        simpa [one_add_one_eq_two, div_one] using hu_step_young 0 zero_lt_one
      have h1md : 1 - 1 / (d : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity]
      have hu1' : u 1 ≤ 2 * ζ 0 + 2 * ζ 1 := by nlinarith [hu_nn 0, hu0]
      have hsumD : ∑ t ∈ Finset.range 2,
          ∫ ω, hatD (fun s ↦ (f s).grad) (fun s ↦ y s ω) (fun s ↦ i s ω) t ∂P ≤
          (3 / (d : ℝ)) * ζ 0 + (2 / (d : ℝ)) * ζ 1 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        have h0 := hD_le_u 0
        have h1 := (hD_le_u 1).trans (mul_le_mul_of_nonneg_left hu1' (by positivity))
        rw [hu0] at h0
        linarith [show (1 / (d : ℝ)) * ζ 0 + (1 / (d : ℝ)) * (2 * ζ 0 + 2 * ζ 1) =
          (3 / (d : ℝ)) * ζ 0 + (2 / (d : ℝ)) * ζ 1 by ring]
      have hζ1' := hζ_succ_le 0
      have hvar0 := gradVarRound_nonneg dom.X f 0
      have hvar1 := gradVarRound_nonneg dom.X f 1
      have hD_coef1 : (3 / (d : ℝ)) ≤ 4 * (d : ℝ) ^ 2 := by
        have : (3 / (d : ℝ)) ≤ 3 := div_le_self (by norm_num) hd1
        nlinarith
      have hD_coef2 : (4 / (d : ℝ)) ≤ 4 * (d : ℝ) ^ 2 := by
        have : (4 / (d : ℝ)) ≤ 4 := div_le_self (by norm_num) hd1
        nlinarith
      have hlog_coef : (4 / (d : ℝ)) ≤ 8 * (d : ℝ) * Real.log ((2 : ℕ) : ℝ) := by
        have h4d : (4 / (d : ℝ)) ≤ 4 := div_le_self (by norm_num) hd1
        have h48 : (4 : ℝ) ≤ 8 * Real.log 2 := by linarith [one_half_lt_log_two]
        have h8d : 8 * Real.log 2 ≤ 8 * (d : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hd1)
            (by linarith [one_half_lt_log_two])
        simpa using h4d.trans (h48.trans h8d)
      have hy0_nn : 0 ≤ ∫ ω, ‖y 1 ω - y 0 ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have hstep1 : (3 / (d : ℝ)) * ζ 0 + (2 / (d : ℝ)) * ζ 1 ≤
          (3 / (d : ℝ)) * gradVarRound dom.X f 0 + (4 / (d : ℝ)) * gradVarRound dom.X f 1 +
            (4 / (d : ℝ)) * β ^ 2 * ∫ ω, ‖y 1 ω - y 0 ω‖ ^ 2 ∂P := by
        have ha := mul_le_mul_of_nonneg_left hζ0_le (show 0 ≤ 3 / (d : ℝ) by positivity)
        have hb := mul_le_mul_of_nonneg_left hζ1' (show 0 ≤ 2 / (d : ℝ) by positivity)
        linarith [show (2 / (d : ℝ)) * (2 * gradVarRound dom.X f 1 +
          2 * β ^ 2 * ∫ ω, ‖y 1 ω - y 0 ω‖ ^ 2 ∂P) =
          (4 / (d : ℝ)) * gradVarRound dom.X f 1 +
            (4 / (d : ℝ)) * β ^ 2 * ∫ ω, ‖y 1 ω - y 0 ω‖ ^ 2 ∂P by ring]
      have hstep2 : (3 / (d : ℝ)) * gradVarRound dom.X f 0 +
          (4 / (d : ℝ)) * gradVarRound dom.X f 1 ≤ 4 * (d : ℝ) ^ 2 * gradVariation dom.X f 2 := by
        rw [gradVariation_succ, gradVariation_succ, gradVariation_zero, zero_add]
        nlinarith
      have hstep3 : (4 / (d : ℝ)) * β ^ 2 * ∫ ω, ‖y 1 ω - y 0 ω‖ ^ 2 ∂P ≤
          8 * (d : ℝ) * β ^ 2 * Real.log ((2 : ℕ) : ℝ) * ∫ ω, ‖y 1 ω - y 0 ω‖ ^ 2 ∂P := by
        calc (4 / (d : ℝ)) * β ^ 2 * ∫ ω, ‖y 1 ω - y 0 ω‖ ^ 2 ∂P
            = (4 / (d : ℝ)) * (β ^ 2 * ∫ ω, ‖y 1 ω - y 0 ω‖ ^ 2 ∂P) := by ring
          _ ≤ (8 * (d : ℝ) * Real.log ((2 : ℕ) : ℝ)) *
                (β ^ 2 * ∫ ω, ‖y 1 ω - y 0 ω‖ ^ 2 ∂P) :=
              mul_le_mul_of_nonneg_right hlog_coef (mul_nonneg (sq_nonneg _) hy0_nn)
          _ = _ := by ring
      have hstep23 : (3 / (d : ℝ)) * gradVarRound dom.X f 0 +
          (4 / (d : ℝ)) * gradVarRound dom.X f 1 +
            (4 / (d : ℝ)) * β ^ 2 * ∫ ω, ‖y 1 ω - y 0 ω‖ ^ 2 ∂P ≤
          4 * (d : ℝ) ^ 2 * gradVariation dom.X f 2 +
            8 * (d : ℝ) * β ^ 2 * Real.log ((2 : ℕ) : ℝ) * ∫ ω, ‖y 1 ω - y 0 ω‖ ^ 2 ∂P := by
        linarith
      have hcomb := hsumD.trans (hstep1.trans hstep23)
      change ∑ t ∈ Finset.range 2,
          ∫ ω, hatD (fun s ↦ (f s).grad) (fun s ↦ y s ω) (fun s ↦ i s ω) t ∂P ≤
        4 * (d : ℝ) ^ 2 * gradVariation dom.X f 2 +
          8 * (d : ℝ) * β ^ 2 * Real.log ((2 : ℕ) : ℝ) *
            ∑ t ∈ Finset.range 1, ∫ ω, ‖y (t + 1) ω - y t ω‖ ^ 2 ∂P
      rw [Finset.range_one, Finset.sum_singleton]
      exact hcomb
    · have hlogT : (1 : ℝ) ≤ Real.log (T : ℝ) :=
        one_lt_log_three.le.trans
          (Real.log_le_log (by norm_num) (by exact_mod_cast Nat.succ_le_of_lt hT3))
      have hysum_nn : 0 ≤ ∑ s ∈ Finset.range (T - 1), ∫ ω, ‖y (s + 1) ω - y s ω‖ ^ 2 ∂P :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hhat_sum_u : ∑ t ∈ Finset.range T,
          ∫ ω, hatD (fun s ↦ (f s).grad) (fun s ↦ y s ω) (fun s ↦ i s ω) t ∂P ≤
          (1 / (d : ℝ)) * ∑ t ∈ Finset.range T, u t := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ ↦ hD_le_u t
      have hrec_bound : (1 / (d : ℝ)) * ∑ t ∈ Finset.range T, u t ≤
          (4 * (d : ℝ) - 2) * ∑ t ∈ Finset.range T, ζ t := by
        rcases Nat.eq_or_lt_of_le (NeZero.pos d) with hd1_nat | hd2_nat
        · have hd1' : d = 1 := hd1_nat.symm
          have hu_eq : ∀ t, u t = ζ t := fun t ↦ Finset.sum_congr rfl fun j _ ↦ by
            cases t with
            | zero => rfl
            | succ s =>
                have hpt : ∀ ω, U (s + 1) j ω = z (s + 1) j ω := fun ω ↦ by
                  have hij : i s ω = j := by
                    have : Subsingleton (Fin d) := by rw [hd1']; infer_instance
                    exact Subsingleton.elim _ _
                  simp [U, coordPersistRec, hij, z]
                simp_rw [hpt]
          have hsum_u : ∑ t ∈ Finset.range T, u t = ∑ t ∈ Finset.range T, ζ t :=
            Finset.sum_congr rfl fun t _ ↦ hu_eq t
          rw [hd1', Nat.cast_one, one_div_one, one_mul, hsum_u]
          nlinarith [Finset.sum_nonneg (s := Finset.range T) fun t _ ↦ hζ_nn t]
        · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2_nat
          let ε : ℝ := 1 / (2 * (d : ℝ) - 2)
          have h2dm2 : 0 < 2 * (d : ℝ) - 2 := by linarith
          have hε : 0 < ε := div_pos one_pos h2dm2
          have hcoef1 : (1 + ε) * (1 - 1 / (d : ℝ)) = 1 - 1 / (2 * (d : ℝ)) := by
            have hA : (2 * (d : ℝ) - 2) * (1 + ε) = 2 * (d : ℝ) - 1 := by
              dsimp [ε]; rw [mul_add, mul_one, mul_one_div_cancel h2dm2.ne']; ring
            have hB : (2 * (d : ℝ)) * (1 - 1 / (d : ℝ)) = 2 * (d : ℝ) - 2 := by
              rw [mul_sub, mul_one,
                show (2 * (d : ℝ)) * (1 / (d : ℝ)) = 2 * ((d : ℝ) * (1 / (d : ℝ))) by ring,
                mul_one_div_cancel hd_pos.ne']; ring
            have hC : (2 * (d : ℝ)) * (1 - 1 / (2 * (d : ℝ))) = 2 * (d : ℝ) - 1 := by
              rw [mul_sub, mul_one, mul_one_div_cancel (by positivity)]
            have h0 : (2 * (d : ℝ)) * (2 * (d : ℝ) - 2) *
                ((1 + ε) * (1 - 1 / (d : ℝ)) - (1 - 1 / (2 * (d : ℝ)))) = 0 := by
              calc (2 * (d : ℝ)) * (2 * (d : ℝ) - 2) *
                    ((1 + ε) * (1 - 1 / (d : ℝ)) - (1 - 1 / (2 * (d : ℝ))))
                  = ((2 * (d : ℝ) - 2) * (1 + ε)) * ((2 * (d : ℝ)) * (1 - 1 / (d : ℝ))) -
                      (2 * (d : ℝ) - 2) * ((2 * (d : ℝ)) * (1 - 1 / (2 * (d : ℝ)))) := by ring
                _ = (2 * (d : ℝ) - 1) * (2 * (d : ℝ) - 2) -
                      (2 * (d : ℝ) - 2) * (2 * (d : ℝ) - 1) := by rw [hA, hB, hC]
                _ = 0 := by ring
            have hne : (2 * (d : ℝ)) * (2 * (d : ℝ) - 2) ≠ 0 := by positivity
            exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hne)
          have hcoef2 : 1 + 1 / ε = 2 * (d : ℝ) - 1 := by
            dsimp [ε]; rw [one_div_one_div]; ring
          have hstep : ∀ t, (1 / (2 * (d : ℝ))) * u t ≤
              u t - u (t + 1) + (2 * (d : ℝ) - 1) * ζ (t + 1) := fun t ↦ by
            have hy := hu_step_young t hε; rw [hcoef1, hcoef2] at hy; linarith
          have htele : ∑ t ∈ Finset.range (T - 1), (u t - u (t + 1)) = u 0 - u (T - 1) := by
            induction (T - 1) with
            | zero => simp
            | succ n ih => rw [Finset.sum_range_succ, ih]; ring
          have hsum1 : (1 / (2 * (d : ℝ))) * ∑ t ∈ Finset.range (T - 1), u t ≤
              u 0 - u (T - 1) + (2 * (d : ℝ) - 1) * ∑ t ∈ Finset.range (T - 1), ζ (t + 1) := by
            rw [Finset.mul_sum]
            calc ∑ t ∈ Finset.range (T - 1), (1 / (2 * (d : ℝ))) * u t
                ≤ ∑ t ∈ Finset.range (T - 1),
                    (u t - u (t + 1) + (2 * (d : ℝ) - 1) * ζ (t + 1)) :=
                  Finset.sum_le_sum fun t _ ↦ hstep t
              _ = u 0 - u (T - 1) +
                    (2 * (d : ℝ) - 1) * ∑ t ∈ Finset.range (T - 1), ζ (t + 1) := by
                  rw [Finset.sum_add_distrib, htele, ← Finset.mul_sum]
          have hlast : (1 / (2 * (d : ℝ))) * u (T - 1) - u (T - 1) ≤ 0 := by
            have h12d : 1 / (2 * (d : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            nlinarith [hu_nn (T - 1)]
          have hsplit : T = (T - 1) + 1 := (Nat.sub_add_cancel hT1).symm
          have hsum2 : (1 / (2 * (d : ℝ))) * ∑ t ∈ Finset.range T, u t ≤
              ζ 0 + (2 * (d : ℝ) - 1) * ∑ t ∈ Finset.range (T - 1), ζ (t + 1) := by
            conv_lhs => rw [hsplit, Finset.sum_range_succ, mul_add]
            have hu0 : u 0 = ζ 0 := rfl
            linarith
          have h2dm1 : (1 : ℝ) ≤ 2 * (d : ℝ) - 1 := by linarith
          have hsum3 : (1 / (2 * (d : ℝ))) * ∑ t ∈ Finset.range T, u t ≤
              (2 * (d : ℝ) - 1) * ∑ t ∈ Finset.range T, ζ t := by
            have hfac : ζ 0 + (2 * (d : ℝ) - 1) * ∑ t ∈ Finset.range (T - 1), ζ (t + 1) ≤
                (2 * (d : ℝ) - 1) * (ζ 0 + ∑ t ∈ Finset.range (T - 1), ζ (t + 1)) := by
              nlinarith [hζ_nn 0]
            have hrange : ζ 0 + ∑ t ∈ Finset.range (T - 1), ζ (t + 1) =
                ∑ t ∈ Finset.range T, ζ t := by
              conv_rhs => rw [hsplit, Finset.sum_range_succ']
              exact add_comm _ _
            rw [hrange] at hfac; exact hsum2.trans hfac
          nlinarith [show (1 / (d : ℝ)) * ∑ t ∈ Finset.range T, u t =
            2 * ((1 / (2 * (d : ℝ))) * ∑ t ∈ Finset.range T, u t) by ring,
            show 2 * ((2 * (d : ℝ) - 1) * ∑ t ∈ Finset.range T, ζ t) =
              (4 * (d : ℝ) - 2) * ∑ t ∈ Finset.range T, ζ t by ring]
      have h4dm2_nn : 0 ≤ 4 * (d : ℝ) - 2 := by linarith
      have hfinal1 : (4 * (d : ℝ) - 2) * ∑ t ∈ Finset.range T, ζ t ≤
          (8 * (d : ℝ) - 4) * gradVariation dom.X f T +
            (8 * (d : ℝ) - 4) * β ^ 2 *
              ∑ s ∈ Finset.range (T - 1), ∫ ω, ‖y (s + 1) ω - y s ω‖ ^ 2 ∂P := by
        have hmul := mul_le_mul_of_nonneg_left hζ_sum_le h4dm2_nn
        linarith
      have h8d_sq : 8 * (d : ℝ) - 4 ≤ 4 * (d : ℝ) ^ 2 := by nlinarith [sq_nonneg ((d : ℝ) - 1)]
      have h8d_log : 8 * (d : ℝ) - 4 ≤ 8 * (d : ℝ) * Real.log (T : ℝ) :=
        (by linarith : 8 * (d : ℝ) - 4 ≤ 8 * (d : ℝ)).trans
          (le_mul_of_one_le_right (by positivity) hlogT)
      have hdt_nn : 0 ≤ gradVariation dom.X f T := gradVariation_nonneg dom.X f T
      calc ∑ t ∈ Finset.range T,
              ∫ ω, hatD (fun s ↦ (f s).grad) (fun s ↦ y s ω) (fun s ↦ i s ω) t ∂P
          ≤ (1 / (d : ℝ)) * ∑ t ∈ Finset.range T, u t := hhat_sum_u
        _ ≤ (4 * (d : ℝ) - 2) * ∑ t ∈ Finset.range T, ζ t := hrec_bound
        _ ≤ (8 * (d : ℝ) - 4) * gradVariation dom.X f T +
              (8 * (d : ℝ) - 4) * β ^ 2 *
                ∑ s ∈ Finset.range (T - 1), ∫ ω, ‖y (s + 1) ω - y s ω‖ ^ 2 ∂P := hfinal1
        _ ≤ 4 * (d : ℝ) ^ 2 * gradVariation dom.X f T +
              8 * (d : ℝ) * β ^ 2 * Real.log (T : ℝ) *
                ∑ s ∈ Finset.range (T - 1), ∫ ω, ‖y (s + 1) ω - y s ω‖ ^ 2 ∂P := by
            have hA := mul_le_mul_of_nonneg_right h8d_sq hdt_nn
            have hB : (8 * (d : ℝ) - 4) * (β ^ 2 *
                ∑ s ∈ Finset.range (T - 1), ∫ ω, ‖y (s + 1) ω - y s ω‖ ^ 2 ∂P) ≤
                (8 * (d : ℝ) * Real.log (T : ℝ)) * (β ^ 2 *
                  ∑ s ∈ Finset.range (T - 1), ∫ ω, ‖y (s + 1) ω - y s ω‖ ^ 2 ∂P) :=
              mul_le_mul_of_nonneg_right h8d_log (mul_nonneg (sq_nonneg _) hysum_nn)
            linarith

end EqHatD

end Papers.arxiv_2605_22191

end
