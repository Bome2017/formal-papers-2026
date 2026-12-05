module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "The derived set of multiple
   star polylogarithms", arXiv:2609.03653, https://arxiv.org/abs/2609.03653. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.EulerSum
public import PaperLib.NumberTheory.MultipleZeta.MultiVarPolylog
public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2609_03653.Defs
public import Papers.arxiv_2609_03653.HarmonicLimits

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cube Integral Representation, Power Series, and Analytic Continuation

This module formalizes Proposition `equ` (`\eqref{cubeint}`, `\eqref{Hseries}`) from Section 2
of Jiangtao Li's paper *The derived set of multiple star polylogarithms* (`arXiv:2609.03653`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Recurrences for the shifted polylogarithm Taylor coefficients `coeffA` and iterated cube
  integrals `finH`.
* Holomorphy and analyticity of `finH k` on the cut plane `slitOne` via dominated differentiation
  under the cube integral, together with preconnectedness of `slitOne`.
* Power-series expansion `hasSum_finH_ball` and `finH_eq_tsum_ball` on `unitDiscU`, plus the
  analytic-continuation uniqueness theorem `eqOn_finH_of_eqOn_unitDiscU`.
* Bridges to `MultipleZeta.mvHarmonicStarSum`, `MultipleZeta.mvPolylogStar`, and
  `MultipleZeta.multipleZetaStar` at `z = 1`.

## Source correspondence

Corresponds to Proposition `equ` and equations `\eqref{cubeint}`, `\eqref{Hseries}` in Section 2 of
`The_derived_set_of_multiple_star_polylogarithms.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped unitInterval BigOperators

namespace Papers.arxiv_2609_03653

section PropositionEqu

private lemma continuous_integrable {α E : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → E} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- At a singleton index `[p]`, the coefficient `coeffA [p] n` equals `1 / (n + 1) ^ p`. -/
theorem coeffA_singleton (p : ℕ+) (n : ℕ) : coeffA [p] n = 1 / (n + 1 : ℝ) ^ (p : ℕ) := by
  rw [coeffA_cons]
  let _ := Equiv.unique (MultipleZeta.boundedAntitoneZeroEquiv n)
  rw [Fintype.sum_unique]; simp

/-- At `[1]`, the coefficient `coeffA [1] n` equals `1 / (n + 1)`. -/
theorem coeffA_singleton_one (n : ℕ) : coeffA [1] n = 1 / (n + 1 : ℝ) := by
  simp [coeffA_singleton]

/-- Incrementing the head exponent divides `coeffA (p :: ks) n` by `n + 1`. -/
theorem coeffA_cons_add_one (p : ℕ+) (ks : List ℕ+) (n : ℕ) :
    coeffA ((p + 1) :: ks) n = (1 / (n + 1 : ℝ)) * coeffA (p :: ks) n := by
  rw [coeffA_cons, coeffA_cons, ← mul_assoc]; congr 1
  have hp : ((p + 1 : ℕ+) : ℕ) = (p : ℕ) + 1 := rfl
  rw [hp, pow_succ']; field_simp

/-- Prepending `1` to a nonempty index averages the partial sums of `coeffA ks`. -/
theorem coeffA_one_cons {ks : List ℕ+} (hks : ks ≠ []) (n : ℕ) :
    coeffA (1 :: ks) n = (1 / (n + 1 : ℝ)) * ∑ j ∈ Finset.range (n + 1), coeffA ks j := by
  rcases ks with _ | ⟨k₂, ks'⟩
  · exact (hks rfl).elim
  · rw [coeffA_cons, show ((1 : ℕ+) : ℕ) = 1 from rfl, pow_one]; congr 1
    change (∑ m : MultipleZeta.BoundedAntitone (ks'.length + 1) n,
      ∏ i : Fin (ks'.length + 1),
        1 / (((m.1 i : ℕ) + 1 : ℝ) ^ ((k₂ :: ks')[i] : ℕ))) = _
    rw [← (MultipleZeta.boundedAntitoneSuccEquiv ks'.length n).symm.sum_comp, Fintype.sum_sigma]
    simp_rw [Fin.prod_univ_succ, MultipleZeta.boundedAntitoneSuccEquiv_symm_apply_zero,
      MultipleZeta.boundedAntitoneSuccEquiv_symm_apply_succ, one_div]
    let g : ℕ → ℝ := fun j ↦ ∑ m : MultipleZeta.BoundedAntitone ks'.length j,
      ((j + 1 : ℝ) ^ ((k₂ :: ks')[(0 : Fin (ks'.length + 1))] : ℕ))⁻¹ *
        ∏ i : Fin ks'.length, (((m.1 i : ℕ) + 1 : ℝ) ^ ((k₂ :: ks')[i.succ] : ℕ))⁻¹
    change (∑ x : Fin (n + 1), g x) = _
    rw [Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g]; rw [coeffA_cons, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [Fin.getElem_fin, one_div]

/-- At the empty index `[]`, the cube integral `finH [] z` is identically `1`. -/
theorem finH_nil (z : ℂ) : finH [] z = 1 := by
  rw [finH_def]
  have hker : cubeKernel [] z = fun _ ↦ (1 : ℂ) := funext fun t ↦ by rw [cubeKernel_def]; simp
  rw [hker, integral_const]; simp

/-- Scaling a point of the cut plane `slitOne` by `p ∈ [0, 1]` remains in `slitOne`. -/
theorem mul_unitInterval_mem_slitOne {z : ℂ} (hz : z ∈ slitOne) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : z * (p : ℂ) ∈ slitOne := by
  rw [mem_slitOne_iff] at hz ⊢
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · right; simp
  · rcases hz with him | hre
    · left; simp [him, hp_pos.ne']
    · right; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rcases le_or_gt z.re 0 with hz0 | hz0
      · linarith [mul_nonpos_of_nonpos_of_nonneg hz0 hp0]
      · linarith [mul_le_mul_of_nonneg_left hp1 hz0.le]

/-- For `z ∈ slitOne` and `p ∈ [0, 1]`, the factor `1 - z * p` is nonzero. -/
theorem one_sub_mul_ne_zero_of_mem_slitOne {z : ℂ} (hz : z ∈ slitOne) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 1 - z * (p : ℂ) ≠ 0 := fun h ↦ by
  have hmem := mul_unitInterval_mem_slitOne hz p hp0 hp1
  rw [(sub_eq_zero.mp h).symm, mem_slitOne_iff] at hmem; norm_num at hmem

/-- Every partial cube block product `cubeBlockProd k t j` is nonnegative. -/
theorem cubeBlockProd_nonneg (k : List ℕ+) (t : Fin (cubeWeight k) → unitInterval)
    (j : Fin k.length) : 0 ≤ cubeBlockProd k t j := by
  rw [cubeBlockProd_def]
  exact Finset.prod_nonneg fun l _ ↦ by split_ifs; exacts [(t l).2.1, zero_le_one]

/-- Every partial cube block product `cubeBlockProd k t j` is at most `1`. -/
theorem cubeBlockProd_le_one (k : List ℕ+) (t : Fin (cubeWeight k) → unitInterval)
    (j : Fin k.length) : cubeBlockProd k t j ≤ 1 := by
  rw [cubeBlockProd_def]
  exact Finset.prod_le_one₀ (fun l _ ↦ by split_ifs; exacts [(t l).2.1, zero_le_one])
    fun l _ ↦ by split_ifs; exacts [(t l).2.2, le_rfl]

/-- For each block index `j`, `t ↦ cubeBlockProd k t j` is continuous on the unit cube. -/
theorem continuous_cubeBlockProd (k : List ℕ+) (j : Fin k.length) :
    Continuous (fun t : Fin (cubeWeight k) → unitInterval ↦ cubeBlockProd k t j) := by
  simp_rw [cubeBlockProd_def]
  refine continuous_finsetProd _ fun l _ ↦ ?_
  by_cases hlt : (l : ℕ) < finPartialSum k (j + 1)
  · simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    exact continuous_subtype_val.comp (continuous_apply l)
  · simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]; exact continuous_const

/-- For `z ∈ slitOne`, the cube integrand `t ↦ cubeKernel k z t` is continuous on the cube. -/
theorem continuous_cubeKernel_of_mem_slitOne (k : List ℕ+) {z : ℂ} (hz : z ∈ slitOne) :
    Continuous (fun t : Fin (cubeWeight k) → unitInterval ↦ cubeKernel k z t) := by
  simp_rw [cubeKernel_def]
  exact continuous_finsetProd _ fun j _ ↦ Continuous.inv₀ (continuous_const.sub
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_cubeBlockProd k j))))
    fun t ↦ one_sub_mul_ne_zero_of_mem_slitOne hz _
      (cubeBlockProd_nonneg k t j) (cubeBlockProd_le_one k t j)

/-- For real `r < 1`, each denominator factor `1 - r * cubeBlockProd k t j` is positive. -/
theorem one_sub_mul_block_pos {r : ℝ} (hr : r < 1) (k : List ℕ+)
    (t : Fin (cubeWeight k) → unitInterval) (j : Fin k.length) :
    0 < 1 - r * cubeBlockProd k t j := by
  have hlt : r * cubeBlockProd k t j < 1 := by
    rcases eq_or_lt_of_le (cubeBlockProd_nonneg k t j) with h0 | h0
    · rw [← h0, mul_zero]; exact zero_lt_one
    · exact (mul_lt_of_lt_one_left h0 hr).trans_le (cubeBlockProd_le_one k t j)
  linarith

/-- Fubini factorization of the cube integral `finH (a :: ks) z` for `z ∈ slitOne`. -/
theorem finH_cons (a : ℕ+) (ks : List ℕ+) {z : ℂ} (hz : z ∈ slitOne) :
    finH (a :: ks) z =
      ∫ t : Fin a → unitInterval,
        (1 - z * Complex.ofReal (∏ i : Fin a, (t i : ℝ)))⁻¹ *
          finH ks (z * Complex.ofReal (∏ i : Fin a, (t i : ℝ))) := by
  rw [finH_def]
  let eIdx : Fin (cubeWeight (a :: ks)) ≃ Fin a ⊕ Fin (cubeWeight ks) :=
    (finCongr (cubeWeight_cons a ks)).trans finSumFinEquiv.symm
  let E : (Fin a → unitInterval) × (Fin (cubeWeight ks) → unitInterval) ≃ᵐ
      (Fin (cubeWeight (a :: ks)) → unitInterval) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ unitInterval)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ ↦ unitInterval) eIdx.symm)
  have hE : MeasurePreserving E volume volume :=
    (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ unitInterval) eIdx.symm).comp
      (MeasureTheory.volume_measurePreserving_sumPiEquivProdPi_symm (fun _ ↦ unitInterval))
  change (∫ u, cubeKernel (a :: ks) z u ∂volume) = _
  rw [← hE.integral_comp']
  have hker_eq : ∀ p : (Fin a → unitInterval) × (Fin (cubeWeight ks) → unitInterval),
      cubeKernel (a :: ks) z (E p) =
        (1 - z * Complex.ofReal (∏ i : Fin a, (p.1 i : ℝ)))⁻¹ *
          cubeKernel ks (z * Complex.ofReal (∏ i : Fin a, (p.1 i : ℝ))) p.2 := by
    rintro ⟨t, s⟩
    have hE_inl (i : Fin a) : E (t, s) (eIdx.symm (Sum.inl i)) = t i := by
      simp [E, MeasurableEquiv.piCongrLeft_apply_apply,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm]
    have hE_inr (m : Fin (cubeWeight ks)) : E (t, s) (eIdx.symm (Sum.inr m)) = s m := by
      simp [E, MeasurableEquiv.piCongrLeft_apply_apply,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm]
    have hinl (i : Fin a) : (eIdx.symm (Sum.inl i) : ℕ) = (i : ℕ) := by simp [eIdx]
    have hinr (m : Fin (cubeWeight ks)) : (eIdx.symm (Sum.inr m) : ℕ) = (a : ℕ) + m := by
      simp [eIdx]
    have hblk0 : cubeBlockProd (a :: ks) (E (t, s)) (0 : Fin (ks.length + 1)) =
        ∏ i : Fin a, (t i : ℝ) := by
      rw [cubeBlockProd_def, ← eIdx.symm.prod_comp, Fintype.prod_sum_type]
      simp only [Fin.val_zero, zero_add, finPartialSum_cons_succ, finPartialSum_zero, add_zero]
      rw [Finset.prod_congr rfl (fun i _ ↦ by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by rw [hinl]; exact i.isLt) h, hE_inl]),
        Finset.prod_eq_one (fun m _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [hinr]; omega)), mul_one]
    have hblk_succ (j : Fin ks.length) : cubeBlockProd (a :: ks) (E (t, s)) j.succ =
        (∏ i : Fin a, (t i : ℝ)) * cubeBlockProd ks s j := by
      rw [cubeBlockProd_def, cubeBlockProd_def, ← eIdx.symm.prod_comp, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ by
          have hlt : (eIdx.symm (Sum.inl i) : ℕ) < finPartialSum (a :: ks) (j.succ + 1) := by
            rw [hinl, Fin.val_succ, finPartialSum_cons_succ]
            exact lt_of_lt_of_le i.isLt (by omega)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, hE_inl]
      · refine Finset.prod_congr rfl fun m _ ↦ ?_
        have hiff : (eIdx.symm (Sum.inr m) : ℕ) < finPartialSum (a :: ks) (j.succ + 1) ↔
            (m : ℕ) < finPartialSum ks (j + 1) := by
          rw [hinr, Fin.val_succ, finPartialSum_cons_succ, add_lt_add_iff_left]
        by_cases hm : (m : ℕ) < finPartialSum ks (j + 1)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hm) h,
            ite_eq_left_iff.mpr fun h ↦ absurd hm h, hE_inr]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (mt hiff.mp hm),
            ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    rw [cubeKernel_def]
    change (∏ j : Fin (ks.length + 1),
      (1 - z * (cubeBlockProd (a :: ks) (E (t, s)) j : ℝ))⁻¹) = _
    rw [Fin.prod_univ_succ, hblk0]
    congr 1; rw [cubeKernel_def]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hblk_succ j, Complex.ofReal_mul, mul_assoc]
  have hint : Integrable (fun p ↦ cubeKernel (a :: ks) z (E p))
      ((volume : Measure (Fin a → unitInterval)).prod
        (volume : Measure (Fin (cubeWeight ks) → unitInterval))) :=
    hE.integrable_comp_of_integrable
      (continuous_integrable (continuous_cubeKernel_of_mem_slitOne (a :: ks) hz))
  have hprod_eq : (volume : Measure ((Fin a → unitInterval) ×
      (Fin (cubeWeight ks) → unitInterval))) =
      (volume : Measure (Fin a → unitInterval)).prod
        (volume : Measure (Fin (cubeWeight ks) → unitInterval)) := rfl
  rw [hprod_eq, MeasureTheory.integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp_rw [hker_eq (t, _), integral_const_mul, finH_def]; rfl

/-- One-step integral recurrence for `finH (1 :: ks) z` when `z ∈ slitOne`. -/
theorem finH_one_cons (ks : List ℕ+) {z : ℂ} (hz : z ∈ slitOne) :
    finH (1 :: ks) z =
      ∫ t : unitInterval, (1 - z * (t : ℝ))⁻¹ * finH ks (z * (t : ℝ)) := by
  rw [finH_cons 1 ks hz]
  let eC : Fin ((1 : ℕ+) : ℕ) ≃ Fin 1 := finCongr rfl
  let E : (Fin ((1 : ℕ+) : ℕ) → unitInterval) ≃ᵐ unitInterval :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ unitInterval) eC).symm.trans
      (MeasurableEquiv.funUnique (Fin 1) unitInterval)
  have hE : MeasurePreserving E volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) unitInterval).comp
      (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ unitInterval) eC).symm
  change (∫ u : Fin ((1 : ℕ+) : ℕ) → unitInterval, _) = ∫ t : unitInterval, _
  rw [← hE.symm.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  have hprod : (∏ i : Fin ((1 : ℕ+) : ℕ), ((E.symm t i : unitInterval) : ℝ)) = (t : ℝ) := by
    rw [← eC.symm.prod_comp, Fin.prod_univ_one]; rfl
  dsimp only; rw [hprod]

private lemma exists_ball_lower_bound_of_mem_slitOne {z₀ : ℂ} (hz₀ : z₀ ∈ slitOne) :
    ∃ δ > 0, ∀ w ∈ ball z₀ δ, ∀ p ∈ Set.Icc (0 : ℝ) 1, δ ≤ ‖1 - w * (p : ℂ)‖ := by
  let φ : ℝ → ℝ := fun p ↦ ‖1 - z₀ * (p : ℂ)‖
  have hcont : ContinuousOn φ (Set.Icc 0 1) := (Continuous.norm (continuous_const.sub
    (continuous_const.mul Complex.continuous_ofReal))).continuousOn
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ hcont
  have hc_pos : 0 < φ p₀ :=
    norm_pos_iff.mpr (one_sub_mul_ne_zero_of_mem_slitOne hz₀ p₀ hp₀_mem.1 hp₀_mem.2)
  refine ⟨φ p₀ / 2, half_pos hc_pos, fun w hw p hp ↦ ?_⟩
  have hdist : ‖w - z₀‖ < φ p₀ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hdiff : ‖(1 - z₀ * (p : ℂ)) - (1 - w * (p : ℂ))‖ ≤ ‖w - z₀‖ := by
    rw [show (1 - z₀ * (p : ℂ)) - (1 - w * (p : ℂ)) = (w - z₀) * (p : ℂ) by ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr ⟨by linarith [hp.1], hp.2⟩)
  have hmin : φ p₀ ≤ ‖1 - z₀ * (p : ℂ)‖ := hp₀_min hp
  linarith [norm_sub_norm_le (1 - z₀ * (p : ℂ)) (1 - w * (p : ℂ))]

/-- For every finite positive index `k`, `finH k` is complex-differentiable on `slitOne`. -/
theorem differentiableOn_finH_slitOne (k : List ℕ+) : DifferentiableOn ℂ (finH k) slitOne := by
  intro z₀ hz₀
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_ball_lower_bound_of_mem_slitOne hz₀
  let μ : Measure (Fin (cubeWeight k) → unitInterval) :=
    Measure.pi fun _ ↦ (volume : Measure unitInterval)
  let F : ℂ → (Fin (cubeWeight k) → unitInterval) → ℂ := fun w t ↦ cubeKernel k w t
  let F' : ℂ → (Fin (cubeWeight k) → unitInterval) → ℂ := fun w t ↦
    ∑ j : Fin k.length, (∏ i ∈ Finset.univ.erase j, (1 - w * (cubeBlockProd k t i : ℝ))⁻¹) *
      ((cubeBlockProd k t j : ℂ) / (1 - w * (cubeBlockProd k t j : ℝ)) ^ 2)
  let B : ℝ := (k.length : ℝ) * (δ⁻¹) ^ (k.length + 1)
  have hne : ∀ w ∈ ball z₀ δ, ∀ t (j : Fin k.length),
      1 - w * (cubeBlockProd k t j : ℝ) ≠ 0 := fun w hw t j ↦
    norm_pos_iff.mp (hδ_pos.trans_le
      (hδ w hw _ ⟨cubeBlockProd_nonneg k t j, cubeBlockProd_le_one k t j⟩))
  have hF_cont (w : ℂ) (hw : w ∈ ball z₀ δ) : Continuous (F w) := by
    simp only [F, cubeKernel_def]
    exact continuous_finsetProd _ fun j _ ↦ Continuous.inv₀ (continuous_const.sub
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_cubeBlockProd k j))))
      (fun t ↦ hne w hw t j)
  have hF_meas : ∀ᶠ w in 𝓝 z₀, AEStronglyMeasurable (F w) μ := by
    filter_upwards [ball_mem_nhds z₀ hδ_pos] with w hw; exact (hF_cont w hw).aestronglyMeasurable
  have hF'_cont : Continuous (F' z₀) := by
    simp only [F']
    refine continuous_finsetSum _ fun j _ ↦ Continuous.mul ?_ ?_
    · exact continuous_finsetProd _ fun i _ ↦ Continuous.inv₀ (continuous_const.sub
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_cubeBlockProd k i))))
        (fun t ↦ hne z₀ (mem_ball_self hδ_pos) t i)
    · exact Continuous.div (Complex.continuous_ofReal.comp (continuous_cubeBlockProd k j))
        ((continuous_const.sub (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_cubeBlockProd k j)))).pow 2)
        fun t ↦ pow_ne_zero 2 (hne z₀ (mem_ball_self hδ_pos) t j)
  have hbound : ∀ᵐ t ∂μ, ∀ w ∈ ball z₀ δ, ‖F' w t‖ ≤ B := by
    refine Eventually.of_forall fun t w hw ↦ (norm_sum_le _ _).trans ?_
    have hterm (j : Fin k.length) :
        ‖(∏ i ∈ Finset.univ.erase j, (1 - w * (cubeBlockProd k t i : ℝ))⁻¹) *
          ((cubeBlockProd k t j : ℂ) / (1 - w * (cubeBlockProd k t j : ℝ)) ^ 2)‖ ≤
          (δ⁻¹) ^ (k.length + 1) := by
      have hinv (i : Fin k.length) : ‖(1 - w * (cubeBlockProd k t i : ℝ))⁻¹‖ ≤ δ⁻¹ := by
        rw [norm_inv]
        exact inv_anti₀ hδ_pos
          (hδ w hw _ ⟨cubeBlockProd_nonneg k t i, cubeBlockProd_le_one k t i⟩)
      rw [norm_mul, norm_prod, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      have hprod_le := (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        (fun i _ ↦ hinv i) (s := Finset.univ.erase j)).trans_eq (by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin])
      have hsq : δ ^ 2 ≤ ‖1 - w * (cubeBlockProd k t j : ℝ)‖ ^ 2 := pow_le_pow_left₀ hδ_pos.le
        (hδ w hw _ ⟨cubeBlockProd_nonneg k t j, cubeBlockProd_le_one k t j⟩) 2
      have hblk : |cubeBlockProd k t j| ≤ 1 :=
        abs_le.mpr ⟨by linarith [cubeBlockProd_nonneg k t j], cubeBlockProd_le_one k t j⟩
      have hdiv_le : |cubeBlockProd k t j| / ‖1 - w * (cubeBlockProd k t j : ℝ)‖ ^ 2 ≤
          (δ⁻¹) ^ 2 :=
        (div_le_div₀ zero_le_one hblk (pow_pos hδ_pos 2) hsq).trans_eq (by rw [one_div, inv_pow])
      have hkpos : 1 ≤ k.length := Nat.succ_le_of_lt (Fin.pos j)
      exact (mul_le_mul hprod_le hdiv_le (by positivity) (by positivity)).trans_eq
        (by rw [← pow_add]; congr 1; omega)
    exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
      (by simp [B, Finset.sum_const, nsmul_eq_mul])
  have hdiff : ∀ᵐ t ∂μ, ∀ w ∈ ball z₀ δ, HasDerivAt (F · t) (F' w t) w := by
    refine Eventually.of_forall fun t w hw ↦ ?_
    simp only [F, F', cubeKernel_def]
    have hfactor : ∀ j ∈ (Finset.univ : Finset (Fin k.length)),
        HasDerivAt (fun x : ℂ ↦ (1 - x * ((cubeBlockProd k t j : ℝ) : ℂ))⁻¹)
          (((cubeBlockProd k t j : ℝ) : ℂ) /
            (1 - w * ((cubeBlockProd k t j : ℝ) : ℂ)) ^ 2) w := fun j _ ↦ by
      let c : ℂ := ((cubeBlockProd k t j : ℝ) : ℂ)
      have hlin : HasDerivAt (fun x : ℂ ↦ 1 - x * c) (-c) w := by
        convert ((hasDerivAt_id w).mul_const c).const_sub (1 : ℂ) using 1
        · funext x; simp
        · ring
      convert hlin.inv (hne w hw t j) using 1; ring
    simpa using HasDerivAt.fun_finsetProd hfactor
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z₀ hδ_pos)
    hF_meas (continuous_integrable (hF_cont z₀ (mem_ball_self hδ_pos)))
    hF'_cont.aestronglyMeasurable hbound (integrable_const B) hdiff).2
  have hfinH : (fun w ↦ ∫ t, F w t ∂μ) = finH k := funext fun w ↦ (finH_def k w).symm
  rw [hfinH] at hderiv; exact hderiv.differentiableAt.differentiableWithinAt

/-- For every finite positive index `k`, `finH k` is analytic on `slitOne`. -/
theorem analyticOnNhd_finH_slitOne (k : List ℕ+) : AnalyticOnNhd ℂ (finH k) slitOne :=
  (Complex.analyticOnNhd_iff_differentiableOn isOpen_slitOne).2 (differentiableOn_finH_slitOne k)

/-- The cut plane `slitOne` is star-convex at `0`, hence path-connected and preconnected. -/
theorem isPreconnected_slitOne : IsPreconnected slitOne := by
  have hstar : StarConvex ℝ (0 : ℂ) slitOne := by
    intro z hz a b ha hb hab
    have hsmul : a • (0 : ℂ) + b • z = z * (b : ℂ) := by
      simp only [smul_zero, zero_add, Complex.real_smul, mul_comm]
    rw [hsmul]
    exact mul_unitInterval_mem_slitOne hz b hb (by linarith)
  exact (hstar.isPathConnected (mem_slitOne_iff.mpr (Or.inr (by simp)))).isConnected.isPreconnected

/-- Incrementing the head exponent in `finH ((p + 1) :: ks) z` integrates `finH (p :: ks) (z * t)`
over `t ∈ [0, 1]` for `z ∈ slitOne`. -/
theorem finH_cons_add_one (p : ℕ+) (ks : List ℕ+) {z : ℂ} (hz : z ∈ slitOne) :
    finH ((p + 1) :: ks) z = ∫ t : unitInterval, finH (p :: ks) (z * (t : ℝ)) := by
  rw [finH_cons (p + 1) ks hz]
  let eC : Fin ((p + 1 : ℕ+) : ℕ) ≃ Fin ((p : ℕ) + 1) := finCongr rfl
  let E : (Fin ((p + 1 : ℕ+) : ℕ) → unitInterval) ≃ᵐ
      unitInterval × (Fin (p : ℕ) → unitInterval) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ unitInterval) eC).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ unitInterval) 0)
  have hE : MeasurePreserving E volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ ↦ unitInterval) 0).comp
      (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ unitInterval) eC).symm
  change (∫ u : Fin ((p + 1 : ℕ+) : ℕ) → unitInterval, _) = _
  rw [← hE.symm.integral_comp']
  let g : (Fin ((p + 1 : ℕ+) : ℕ) → unitInterval) → ℂ := fun u ↦
    (1 - z * Complex.ofReal (∏ i : Fin ((p + 1 : ℕ+) : ℕ), (u i : ℝ)))⁻¹ *
      finH ks (z * Complex.ofReal (∏ i : Fin ((p + 1 : ℕ+) : ℕ), (u i : ℝ)))
  have hg_cont : Continuous g := by
    have hmap : Continuous (fun u : Fin ((p + 1 : ℕ+) : ℕ) → unitInterval ↦
        z * Complex.ofReal (∏ i : Fin ((p + 1 : ℕ+) : ℕ), (u i : ℝ))) := by fun_prop
    refine Continuous.mul (Continuous.inv₀ (continuous_const.sub hmap) fun u ↦ ?_) ?_
    · exact one_sub_mul_ne_zero_of_mem_slitOne hz _ (Finset.prod_nonneg fun i _ ↦ (u i).2.1)
        (Finset.prod_le_one₀ (fun i _ ↦ (u i).2.1) fun i _ ↦ (u i).2.2)
    · exact (differentiableOn_finH_slitOne ks).continuousOn.comp_continuous hmap fun u ↦
        mul_unitInterval_mem_slitOne hz _ (Finset.prod_nonneg fun i _ ↦ (u i).2.1)
          (Finset.prod_le_one₀ (fun i _ ↦ (u i).2.1) fun i _ ↦ (u i).2.2)
  have hint : Integrable (fun q ↦ g (E.symm q))
      ((volume : Measure unitInterval).prod (volume : Measure (Fin (p : ℕ) → unitInterval))) :=
    hE.symm.integrable_comp_of_integrable (continuous_integrable hg_cont)
  have hprod_eq : (volume : Measure (unitInterval × (Fin (p : ℕ) → unitInterval))) =
      (volume : Measure unitInterval).prod (volume : Measure (Fin (p : ℕ) → unitInterval)) :=
    rfl
  change (∫ q, g (E.symm q) ∂volume) = _
  rw [hprod_eq, MeasureTheory.integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [finH_cons p ks (mul_unitInterval_mem_slitOne hz t t.2.1 t.2.2)]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  have hsplit : (∏ i : Fin ((p + 1 : ℕ+) : ℕ), (E.symm (t, s) i : ℝ)) =
      (t : ℝ) * ∏ j : Fin (p : ℕ), (s j : ℝ) := by
    rw [← eC.symm.prod_comp, Fin.prod_univ_succ]; rfl
  dsimp only [g]; rw [hsplit, Complex.ofReal_mul, mul_assoc]

private lemma integral_unitInterval_pow (n : ℕ) :
    (∫ t : unitInterval, (t : ℝ) ^ n) = 1 / (n + 1 : ℝ) := by
  rw [unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
    (fun x : ℝ ↦ x ^ n), MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  norm_num

private lemma hasSum_integral_unitInterval_mul_pow (c : ℕ → ℂ) {B : ℕ → ℝ}
    (hB_sum : Summable B) (hc : ∀ n, ‖c n‖ ≤ B n) :
    HasSum (fun n : ℕ ↦ c n / (n + 1 : ℂ))
      (∫ t : unitInterval, ∑' n : ℕ, c n * ((t : ℝ) ^ n : ℂ)) := by
  let F : ℕ → unitInterval → ℂ := fun n t ↦ c n * ((t : ℝ) ^ n : ℂ)
  have hF_int (n : ℕ) : Integrable (F n) volume := continuous_integrable (by fun_prop)
  have hF_sum : Summable fun n ↦ ∫ t : unitInterval, ‖F n t‖ :=
    hB_sum.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ by
      have hle := integral_mono (hF_int n).norm (integrable_const (B n)) fun t ↦ by
        simp only [F, norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg t.2.1]
        exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ t.2.1 t.2.2)).trans (hc n)
      simpa using hle
  refine (hasSum_integral_of_summable_integral_norm hF_int hF_sum).congr_fun fun n ↦ ?_
  have hint : (∫ t : unitInterval, F n t) =
      c n * ∫ t : unitInterval, Complex.ofReal ((t : ℝ) ^ n) := by simp [F, integral_const_mul]
  rw [hint, integral_complex_ofReal, integral_unitInterval_pow]; push_cast; rw [mul_one_div]

/-- On the open unit disc `unitDiscU`, the power series `∑' n, (coeffA k n : ℂ) * z ^ n` has sum
`finH k z` for every nonempty finite index `k`. -/
theorem hasSum_finH_ball {k : List ℕ+} (hk : k ≠ []) {z : ℂ} (hz : z ∈ unitDiscU) :
    HasSum (fun n : ℕ ↦ (coeffA k n : ℂ) * z ^ n) (finH k z) := by
  suffices h : ∀ w : ℕ, ∀ k : List ℕ+, cubeWeight k = w → k ≠ [] → ∀ z ∈ unitDiscU,
      HasSum (fun n : ℕ ↦ (coeffA k n : ℂ) * z ^ n) (finH k z) from
    h (cubeWeight k) k rfl hk z hz
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro k hw hk z hz
    rcases k with _ | ⟨k₁, ks⟩
    · exact (hk rfl).elim
    have hz_slit : z ∈ slitOne := halfPlaneD_subset_slitOne (unitDiscU_subset_halfPlaneD hz)
    have hz_norm : ‖z‖ < 1 := mem_unitDiscU_iff.mp hz
    have hzt_ball (t : unitInterval) : z * (t : ℝ) ∈ unitDiscU := by
      rw [mem_unitDiscU_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
      exact (mul_le_of_le_one_right (norm_nonneg z) t.2.2).trans_lt hz_norm
    rcases pnat_eq_one_or_exists_succ k₁ with rfl | ⟨p, rfl⟩
    · rw [finH_one_cons ks hz_slit]
      rcases ks with _ | ⟨k₂, ks'⟩
      · simp_rw [finH_nil, mul_one]
        have hgeom (t : unitInterval) :
            (1 - z * (t : ℝ))⁻¹ = ∑' n : ℕ, z ^ n * ((t : ℝ) ^ n : ℂ) := by
          rw [← (hasSum_geometric_of_norm_lt_one (mem_unitDiscU_iff.mp (hzt_ball t))).tsum_eq]
          congr 1; funext n; rw [mul_pow]
        simp_rw [hgeom]
        refine (hasSum_integral_unitInterval_mul_pow (fun n ↦ z ^ n)
          (summable_geometric_of_lt_one (norm_nonneg z) hz_norm) (fun n ↦ by simp)).congr_fun
          fun n ↦ ?_
        rw [coeffA_singleton_one]; push_cast; ring
      · have hw_lt : cubeWeight (k₂ :: ks') < w := by
          simp only [← hw, cubeWeight_cons, PNat.val_ofNat]; omega
        have htsum (t : unitInterval) : (1 - z * (t : ℝ))⁻¹ * finH (k₂ :: ks') (z * (t : ℝ)) =
            ∑' n : ℕ, (∑ j ∈ Finset.range (n + 1), (coeffA (k₂ :: ks') j : ℂ)) *
              z ^ n * ((t : ℝ) ^ n : ℂ) := by
          have h1 := (hasSum_geometric_of_norm_lt_one (mem_unitDiscU_iff.mp (hzt_ball t))).tsum_eq
          have h2 := (ih _ hw_lt (k₂ :: ks') rfl (List.cons_ne_nil _ _) _ (hzt_ball t)).tsum_eq
          rw [← h1, ← h2, mul_comm]
          have hgz :=
            summable_geometric_of_lt_one (norm_nonneg _) (mem_unitDiscU_iff.mp (hzt_ball t))
          have hs1 : Summable fun m : ℕ ↦ ‖(coeffA (k₂ :: ks') m : ℂ) * (z * (t : ℝ)) ^ m‖ :=
            hgz.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (coeffA_nonneg _ _), norm_pow]
              exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (coeffA_le_one _ _)
          have hs2 : Summable fun m : ℕ ↦ ‖(z * (t : ℝ)) ^ m‖ := by
            simpa only [norm_pow] using hgz
          rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs1 hs2]
          congr 1; funext n; rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjn : j + (n - j) = n :=
            Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          rw [mul_assoc, ← pow_add, hjn, mul_pow]; ring
        simp_rw [htsum]
        have hB : Summable fun n : ℕ ↦ ((n : ℝ) + 1) * ‖z‖ ^ n := by
          simpa [pow_one, add_mul] using
            (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
              (by simpa using hz_norm)).add (summable_geometric_of_lt_one (norm_nonneg z) hz_norm)
        refine (hasSum_integral_unitInterval_mul_pow
          (fun n ↦ (∑ j ∈ Finset.range (n + 1), (coeffA (k₂ :: ks') j : ℂ)) * z ^ n)
          hB fun n ↦ ?_).congr_fun fun n ↦ ?_
        · rw [norm_mul, norm_pow]
          refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_)
            (pow_nonneg (norm_nonneg _) _)
          exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun j _ ↦ by
            rw [Complex.norm_real, Real.norm_of_nonneg (coeffA_nonneg _ _)]
            exact coeffA_le_one _ _).trans_eq (by simp)
        · rw [coeffA_one_cons (List.cons_ne_nil k₂ ks') n]; push_cast; ring
    · have hw_lt : cubeWeight (p :: ks) < w := by
        rw [← hw, cubeWeight_cons, cubeWeight_cons]
        have : ((p + 1 : ℕ+) : ℕ) = (p : ℕ) + 1 := rfl; omega
      rw [finH_cons_add_one p ks hz_slit]
      have htsum (t : unitInterval) : finH (p :: ks) (z * (t : ℝ)) =
          ∑' n : ℕ, ((coeffA (p :: ks) n : ℂ) * z ^ n) * ((t : ℝ) ^ n : ℂ) := by
        rw [← (ih _ hw_lt (p :: ks) rfl (List.cons_ne_nil _ _) _ (hzt_ball t)).tsum_eq]
        congr 1; funext n; rw [mul_pow]; ring
      simp_rw [htsum]
      refine (hasSum_integral_unitInterval_mul_pow (fun n ↦ (coeffA (p :: ks) n : ℂ) * z ^ n)
        (summable_geometric_of_lt_one (norm_nonneg z) hz_norm) fun n ↦ ?_).congr_fun
        fun n ↦ ?_
      · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (coeffA_nonneg _ _)]
        exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (coeffA_le_one _ _)
      · rw [coeffA_cons_add_one]; push_cast; ring

/-- On `unitDiscU`, `finH k z` equals the power series `∑' n, (coeffA k n : ℂ) * z ^ n`. -/
theorem finH_eq_tsum_ball {k : List ℕ+} (hk : k ≠ []) {z : ℂ} (hz : z ∈ unitDiscU) :
    finH k z = ∑' n : ℕ, (coeffA k n : ℂ) * z ^ n :=
  (hasSum_finH_ball hk hz).tsum_eq.symm

/-- Analytic continuation uniqueness on `slitOne`: any function holomorphic on `slitOne` agreeing
with `∑' n, (coeffA k n : ℂ) * z ^ n` on `unitDiscU` equals `finH k` throughout `slitOne`. -/
theorem eqOn_finH_of_eqOn_unitDiscU {k : List ℕ+} (hk : k ≠ []) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g slitOne)
    (hball : ∀ z ∈ unitDiscU, g z = ∑' n : ℕ, (coeffA k n : ℂ) * z ^ n) :
    Set.EqOn g (finH k) slitOne := by
  have hg_an : AnalyticOnNhd ℂ g slitOne :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_slitOne).2 hg
  have h0 : (0 : ℂ) ∈ slitOne := mem_slitOne_iff.mpr (Or.inr (by simp))
  have hev : g =ᶠ[𝓝 (0 : ℂ)] finH k :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) fun z hz ↦ by
      have hzu : z ∈ unitDiscU := mem_unitDiscU_iff.mpr (by simpa [Metric.mem_ball] using hz)
      rw [hball z hzu, finH_eq_tsum_ball hk hzu]
  exact hg_an.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_finH_slitOne k)
    isPreconnected_slitOne h0 hev

/-- The partial sums `partialStarSum k z` converge to `finH k z` on `unitDiscU`. -/
theorem tendsto_partialStarSum_unitDiscU {k : List ℕ+} (hk : k ≠ []) {z : ℂ}
    (hz : z ∈ unitDiscU) :
    Tendsto (partialStarSum k z) atTop (𝓝 (finH k z)) := by
  have hfun : partialStarSum k z = fun N ↦ ∑ n ∈ Finset.range N, (coeffA k n : ℂ) * z ^ n :=
    funext (partialStarSum_def k z)
  rw [hfun]; exact (hasSum_finH_ball hk hz).tendsto_sum_nat

private lemma coeffA_cons_eq_div_mul_unsignedHarmonicStar (k₁ : ℕ+) (ks : List ℕ+) (N : ℕ) :
    coeffA (k₁ :: ks) N =
      (1 / ((N + 1 : ℝ) ^ (k₁ : ℕ))) *
        MultipleZeta.unsignedHarmonicStar (N + 1) (ks.map PNat.val) := by
  rw [coeffA_cons, MultipleZeta.unsignedHarmonicStar_def]; congr 1
  exact sum_boundedAntitone_congr (List.length_map _).symm
    (fun i x ↦ 1 / ((x + 1 : ℝ) ^ (ks[i] : ℕ)))
    (fun i x ↦ 1 / ((x + 1 : ℝ) ^ (ks.map PNat.val)[i])) fun _ _ ↦ by simp

/-- Identification of `z * partialStarSum k z N` with `MultipleZeta.mvHarmonicStarSum`. -/
theorem partialStarSum_eq_mvHarmonicStarSum {k : List ℕ+} (hk : k ≠ []) (z : ℂ) (N : ℕ) :
    z * partialStarSum k z N =
      MultipleZeta.mvHarmonicStarSum N (k.map PNat.val)
        (z :: List.replicate (k.length - 1) 1) := by
  rcases k with _ | ⟨k₁, ks⟩
  · exact (hk rfl).elim
  · simp only [List.length_cons, Nat.succ_sub_one, List.map_cons]
    induction N with
    | zero =>
      rw [partialStarSum_def, Finset.range_zero, Finset.sum_empty, mul_zero,
        MultipleZeta.mvHarmonicStarSum_zero_of_ne_nil (List.cons_ne_nil _ _)
          (List.cons_ne_nil _ _)]
    | succ N ih =>
      rw [partialStarSum_def, Finset.sum_range_succ, ← partialStarSum_def, mul_add, ih,
        MultipleZeta.mvHarmonicStarSum_succ]
      congr 1
      have hrep : (List.replicate ks.length (1 : ℂ)) =
          List.replicate (ks.map PNat.val).length 1 := by simp
      rw [hrep, MultipleZeta.mvHarmonicStarSum_replicate_one,
        coeffA_cons_eq_div_mul_unsignedHarmonicStar]
      push_cast; ring

/-- At `z = 1`, the real part of `partialStarSum k 1 N` equals `unsignedHarmonicStar`. -/
theorem partialStarSum_one_eq_unsignedHarmonicStar {k : List ℕ+} (hk : k ≠ []) (N : ℕ) :
    (partialStarSum k 1 N).re = MultipleZeta.unsignedHarmonicStar N (k.map PNat.val) := by
  have h := partialStarSum_eq_mvHarmonicStarSum hk 1 N
  rw [one_mul] at h
  have hrep : (1 : ℂ) :: List.replicate (k.length - 1) 1 =
      List.replicate (k.map PNat.val).length 1 := by
    cases k with | nil => exact (hk rfl).elim | cons _ _ => simp [List.replicate_succ]
  rw [h, hrep, MultipleZeta.mvHarmonicStarSum_replicate_one, Complex.ofReal_re]

/-- Identification of `finLi k z` with `MultipleZeta.mvPolylogStar` on `unitDiscU`. -/
theorem finLi_eq_mvPolylogStar {k : List ℕ+} (hk : k ≠ []) {z : ℂ} (hz : z ∈ unitDiscU) :
    finLi k z = MultipleZeta.mvPolylogStar (k.map PNat.val)
      (z :: List.replicate (k.length - 1) 1) := by
  rw [finLi_def]
  have ht1 : Tendsto (fun N ↦ z * partialStarSum k z N) atTop (𝓝 (z * finH k z)) :=
    tendsto_const_nhds.mul (tendsto_partialStarSum_unitDiscU hk hz)
  have hlen : (k.map PNat.val).length = (z :: List.replicate (k.length - 1) 1).length := by
    cases k with | nil => exact (hk rfl).elim | cons _ _ => simp
  have hpref : ∀ j < (z :: List.replicate (k.length - 1) 1).length,
      ‖((z :: List.replicate (k.length - 1) 1).take (j + 1)).prod‖ < 1 := fun j _ ↦ by
    rw [List.take_succ_cons, List.prod_cons, List.take_replicate, List.prod_replicate,
      one_pow, mul_one]
    exact mem_unitDiscU_iff.mp hz
  have ht2 := MultipleZeta.tendsto_mvHarmonicStarSum_of_norm_prod_take_lt_one hlen hpref
  simp_rw [← partialStarSum_eq_mvHarmonicStarSum hk z] at ht2
  exact tendsto_nhds_unique ht1 ht2

/-- On `unitDiscU \ {0}`, `finH k z` equals `MultipleZeta.mvPolylogStar / z`. -/
theorem finH_eq_mvPolylogStar_div_of_ball {k : List ℕ+} (hk : k ≠ []) {z : ℂ}
    (hz : z ∈ unitDiscU) (hz0 : z ≠ 0) :
    finH k z = MultipleZeta.mvPolylogStar (k.map PNat.val)
      (z :: List.replicate (k.length - 1) 1) / z := by
  rw [← finLi_eq_mvPolylogStar hk hz, finLi_def, mul_div_cancel_left₀ _ hz0]

/-- At `z = 1`, when `2 ≤ k.head`, `finH k 1` equals `MultipleZeta.multipleZetaStar`. -/
theorem finH_one_eq_multipleZetaStar {k : List ℕ+} (hk : k ≠ [])
    (hk2 : 2 ≤ (k.head hk : ℕ)) :
    finH k 1 = (MultipleZeta.multipleZetaStar (k.map PNat.val) : ℂ) := by
  let μ : Measure (Fin (cubeWeight k) → unitInterval) :=
    Measure.pi fun _ ↦ (volume : Measure unitInterval)
  let fInf : (Fin (cubeWeight k) → unitInterval) → ℝ := fun t ↦
    ∏ j : Fin k.length, (1 - cubeBlockProd k t j)⁻¹
  have hfInf_nonneg : ∀ t, 0 ≤ fInf t := fun t ↦
    Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (sub_nonneg.mpr (cubeBlockProd_le_one k t j))
  have hfInf_meas : Measurable fInf := Finset.measurable_prod _ fun j _ ↦
    (measurable_const.sub (continuous_cubeBlockProd k j).measurable).inv
  have hsum_A : Summable (coeffA k) :=
    summable_of_sum_range_le (c := MultipleZeta.multipleZetaStar (k.map PNat.val))
      (coeffA_nonneg k) fun N ↦ by
      have hps : ∑ n ∈ Finset.range N, coeffA k n = (partialStarSum k 1 N).re := by
        simp [partialStarSum_def]
      rw [hps, partialStarSum_one_eq_unsignedHarmonicStar hk N]
      exact MultipleZeta.unsignedHarmonicStar_le_multipleZetaStar
        (pnat_map_ge_one k) (pnat_map_head_ge_two hk hk2) N
  have hhasSum_A : HasSum (coeffA k) (MultipleZeta.multipleZetaStar (k.map PNat.val)) := by
    have ht1 : Tendsto (fun N ↦ MultipleZeta.unsignedHarmonicStar N (k.map PNat.val))
        atTop (𝓝 (∑' n, coeffA k n)) :=
      hsum_A.hasSum.tendsto_sum_nat.congr fun N ↦ by
        rw [← partialStarSum_one_eq_unsignedHarmonicStar hk N, partialStarSum_def]; simp
    have ht2 := MultipleZeta.tendsto_unsignedHarmonicStar
      (pnat_map_ge_one k) (pnat_map_head_ge_two hk hk2)
    rw [← tendsto_nhds_unique ht1 ht2]; exact hsum_A.hasSum
  let r : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hr0 (m : ℕ) : 0 ≤ r m := sub_nonneg.mpr ((div_le_one (by positivity)).2 (by linarith))
  have hr1 (m : ℕ) : r m < 1 := sub_lt_self 1 (by positivity)
  have hr_mono : Monotone r := fun m₁ m₂ h ↦ sub_le_sub_left
    (one_div_le_one_div_of_le (by positivity) (by gcongr)) 1
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    simpa [r] using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  let f : ℕ → (Fin (cubeWeight k) → unitInterval) → ℝ := fun m t ↦
    ∏ j : Fin k.length, (1 - r m * cubeBlockProd k t j)⁻¹
  have hf_mono (t) : Monotone (fun m ↦ f m t) := fun m₁ m₂ hm ↦
    Finset.prod_le_prod₀ (fun j _ ↦ inv_nonneg.mpr (one_sub_mul_block_pos (hr1 m₁) k t j).le)
      fun j _ ↦ inv_anti₀ (one_sub_mul_block_pos (hr1 m₂) k t j)
        (sub_le_sub_left (mul_le_mul_of_nonneg_right (hr_mono hm) (cubeBlockProd_nonneg k t j)) 1)
  have hk_wpos : 0 < cubeWeight k := by
    cases k with | nil => exact (hk rfl).elim | cons a _ => simp [cubeWeight_cons]
  let i₀ : Fin (cubeWeight k) := ⟨0, hk_wpos⟩
  have hf_ae_lim : ∀ᵐ t ∂μ, Tendsto (fun m ↦ f m t) atTop (𝓝 (fInf t)) := by
    filter_upwards [Measure.ae_eval_ne
      (fun _ : Fin (cubeWeight k) ↦ (volume : Measure unitInterval)) i₀ 1] with t ht
    have ht_lt : (t i₀ : ℝ) < 1 := lt_of_le_of_ne (t i₀).2.2 fun h ↦ ht (Subtype.ext h)
    refine tendsto_finsetProd _ fun j _ ↦ Tendsto.inv₀
      (by simpa only [one_mul] using
        tendsto_const_nhds.sub (hr_lim.mul_const (cubeBlockProd k t j))) ?_
    have hlt0 : (i₀ : ℕ) < finPartialSum k (j + 1) := by
      cases k with | nil => exact (hk rfl).elim | cons a _ => simp [i₀, finPartialSum_cons_succ]
    have hblk_le : cubeBlockProd k t j ≤ (t i₀ : ℝ) := by
      rw [cubeBlockProd_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
        ite_eq_left_iff.mpr fun h ↦ absurd hlt0 h]
      exact mul_le_of_le_one_right (t i₀).2.1 (Finset.prod_le_one₀
        (fun l _ ↦ by split_ifs; exacts [(t l).2.1, zero_le_one])
        fun l _ ↦ by split_ifs; exacts [(t l).2.2, le_rfl])
    linarith
  have h1 := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
    (fun m ↦ (Measurable.ennreal_ofReal (Finset.measurable_prod _ fun j _ ↦
      (measurable_const.sub (measurable_const.mul
        (continuous_cubeBlockProd k j).measurable)).inv)).aemeasurable)
    (Eventually.of_forall fun t _ _ hm ↦ ENNReal.ofReal_le_ofReal (hf_mono t hm))
    (hf_ae_lim.mono fun _ ht ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)
  have h2 : Tendsto (fun m ↦ ∫⁻ t, ENNReal.ofReal (f m t) ∂μ) atTop
      (𝓝 (ENNReal.ofReal (MultipleZeta.multipleZetaStar (k.map PNat.val)))) := by
    have hm_eq (m : ℕ) : (∫⁻ t, ENNReal.ofReal (f m t) ∂μ) =
        ENNReal.ofReal (∑' n : ℕ, coeffA k n * r m ^ n) := by
      have hf_cont : Continuous (f m) := continuous_finsetProd _ fun j _ ↦
        Continuous.inv₀
          (continuous_const.sub (continuous_const.mul (continuous_cubeBlockProd k j)))
          fun t ↦ (one_sub_mul_block_pos (hr1 m) k t j).ne'
      rw [← ofReal_integral_eq_lintegral_ofReal (continuous_integrable hf_cont)
        (Eventually.of_forall fun t ↦ Finset.prod_nonneg fun j _ ↦
          inv_nonneg.mpr (one_sub_mul_block_pos (hr1 m) k t j).le)]
      have hre : ∫ t, f m t ∂μ = (finH k (r m : ℂ)).re := by
        have hker (t) : cubeKernel k (r m : ℂ) t = Complex.ofReal (f m t) := by
          simp [cubeKernel_def, f]
        dsimp only [μ]; simp_rw [finH_def, hker, integral_complex_ofReal, Complex.ofReal_re]
      have hball : (r m : ℂ) ∈ unitDiscU := by
        rw [mem_unitDiscU_iff, Complex.norm_real, Real.norm_of_nonneg (hr0 m)]; exact hr1 m
      have hhs_re : HasSum (fun n ↦ coeffA k n * r m ^ n) (finH k (r m : ℂ)).re := by
        rw [hasSum_iff_tendsto_nat_of_nonneg
          (fun n ↦ mul_nonneg (coeffA_nonneg k n) (pow_nonneg (hr0 m) n))]
        simpa [Function.comp_def, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.re_sum,
          Complex.ofReal_re] using
          Complex.continuous_re.continuousAt.tendsto.comp
            (hasSum_finH_ball hk hball).tendsto_sum_nat
      rw [hre, hhs_re.tsum_eq]
    simp_rw [hm_eq]
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    rw [← hhasSum_A.tsum_eq]
    refine tendsto_tsum_of_dominated_convergence hsum_A
      (fun n ↦ by simpa using (tendsto_const_nhds.mul (hr_lim.pow n)))
      (Eventually.of_forall fun m n ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (coeffA_nonneg k n) (pow_nonneg (hr0 m) n))]
    exact mul_le_of_le_one_right (coeffA_nonneg k n) (pow_le_one₀ (hr0 m) (hr1 m).le)
  have hint_real : ∫ t, fInf t ∂μ = MultipleZeta.multipleZetaStar (k.map PNat.val) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hfInf_nonneg)
      hfInf_meas.aestronglyMeasurable, tendsto_nhds_unique h1 h2, ENNReal.toReal_ofReal]
    exact hhasSum_A.nonneg (coeffA_nonneg k)
  have hker1 : ∀ t, cubeKernel k 1 t = Complex.ofReal (fInf t) := fun t ↦ by
    simp [cubeKernel_def, fInf]
  rw [finH_def]; change (∫ t, cubeKernel k 1 t ∂μ) = _
  simp_rw [hker1, integral_complex_ofReal, hint_real]

end PropositionEqu

end Papers.arxiv_2609_03653

end
