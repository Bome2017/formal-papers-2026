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

public import Papers.arxiv_2609_03653.MomentDensities

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4: Strict Monotone Likelihood Ratio and First-Moment Ordering

Formalizes the strict monotone likelihood ratio property (`Proposition \ref{strictMLR}`,
`\eqref{MLRratio}`) and strict first-moment ordering (`Corollary \ref{firstmomentstrict}`) from
Section 4 of Jiangtao Li's *The derived set of multiple star polylogarithms* (`arXiv:2609.03653`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Fundamental theorem of calculus derivatives `hasDerivAt_MOp` and `hasDerivAt_COp` on `(0, 1)`,
  implying differentiability of `sigmaDensity k`, strict antitonicity `strictAntiOn_MOp`, and
  strict monotonicity `strictMonoOn_COp`.
* Derivative formulas `hasDerivAt_div_COp` and `hasDerivAt_div_MOp` for ratios under `COp` and
  `MOp`, and preservation of `MonotoneOn` and `StrictMonoOn` ratios under `COp`, `MOp`, and
  iterates `MOp^[m]`.
* Proposition `strictMLR` (`sigmaDensity_strictMonoOn_div`): if `revLexFinite k l` and `l ≠ []`,
  then `t ↦ sigmaDensity k t / sigmaDensity l t` is strictly increasing on `(0, 1)`.
* Double-integral covariance identity `integral_mul_sub_mul_eq_double_integral` and covariance
  inequalities `cov_pos_of_strictMonoOn` and `cov_nonpos_of_antitoneOn_monotoneOn` on `(0, 1)`.
* Corollary `firstmomentstrict` (`coeffA_one_lt_of_revLexFinite`): if `revLexFinite k l` and
  `l ≠ []`, then `coeffA l 1 < coeffA k 1`.

## Source correspondence

Corresponds to Section 4 (`Proposition \ref{strictMLR}`, `\eqref{MLRratio}`, and
`Corollary \ref{firstmomentstrict}`) of
`The_derived_set_of_multiple_star_polylogarithms.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2609_03653

/-! ### 1. FTC Derivatives and Strict Monotonicity of `MOp`, `COp`, and `sigmaDensity` -/

section OperatorsFTC

private lemma integrableOn_div_id_Ioo {u : ℝ → ℝ} (hu_int : IntegrableOn u (Ioo 0 1) volume)
    {a : ℝ} (ha0 : 0 < a) : IntegrableOn (fun v ↦ u v / v) (Ioo a 1) volume := by
  have hc : ContinuousOn (fun v : ℝ ↦ v⁻¹) (Ioo a 1) :=
    ContinuousOn.inv₀ continuousOn_id fun v hv ↦ (ha0.trans hv.1).ne'
  have hb : ∀ᵐ (v : ℝ) ∂(volume.restrict (Ioo a 1)), ‖v⁻¹‖ ≤ a⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (ha0.trans hv.1).le)]
    exact inv_anti₀ ha0 hv.1.le
  exact ((hu_int.mono_set (Ioo_subset_Ioo_left ha0.le)).bdd_mul
    (hc.aestronglyMeasurable measurableSet_Ioo) hb).congr
    (ae_of_all _ fun _ ↦ (div_eq_inv_mul _ _).symm)

private lemma integrableOn_div_one_sub_Ioc {u : ℝ → ℝ} (hu_int : IntegrableOn u (Ioo 0 1) volume)
    {b : ℝ} (hb1 : b < 1) : IntegrableOn (fun v ↦ u v / (1 - v)) (Ioc 0 b) volume := by
  have hsub : Ioc (0 : ℝ) b ⊆ Ioo 0 1 := fun _ hv ↦ ⟨hv.1, hv.2.trans_lt hb1⟩
  have hc : ContinuousOn (fun v : ℝ ↦ (1 - v)⁻¹) (Ioc 0 b) :=
    ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) fun v hv ↦
      sub_ne_zero.mpr (hv.2.trans_lt hb1).ne'
  have hb : ∀ᵐ (v : ℝ) ∂(volume.restrict (Ioc 0 b)), ‖(1 - v)⁻¹‖ ≤ (1 - b)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr (hv.2.trans_lt hb1)).le)]
    exact inv_anti₀ (sub_pos.mpr hb1) (sub_le_sub_left hv.2 1)
  exact ((hu_int.mono_set hsub).bdd_mul (hc.aestronglyMeasurable measurableSet_Ioc) hb).congr
    (ae_of_all _ fun _ ↦ (div_eq_inv_mul _ _).symm)

private lemma setIntegral_Ioo_pos_of_posOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_pos : ∀ t ∈ Ioo a b, 0 < f t) (hf_int : IntegrableOn f (Ioo a b) volume) :
    0 < ∫ t in Ioo a b, f t := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ (hf_pos t ht).le) hf_int).mpr ?_
  exact lt_of_lt_of_le (by simp [hab]) (measure_mono (fun t ht ↦ ⟨(hf_pos t ht).ne', ht⟩ :
    Ioo a b ⊆ Function.support f ∩ Ioo a b))

private lemma integrableOn_id_mul {u : ℝ → ℝ} (hu_int : IntegrableOn u (Ioo (0 : ℝ) 1) volume) :
    IntegrableOn (fun t : ℝ ↦ t * u t) (Ioo 0 1) volume := by
  have hb : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖t‖ ≤ (1 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg ht.1.le]
    exact ht.2.le
  exact hu_int.bdd_mul continuous_id.aestronglyMeasurable hb

private lemma iterate_MOp_props (m : ℕ) {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ioo 0 1))
    (hu_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < u t) (hu_int : IntegrableOn u (Ioo 0 1) volume) :
    ContinuousOn (MOp^[m] u) (Ioo 0 1) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, 0 < MOp^[m] u t) ∧
      IntegrableOn (MOp^[m] u) (Ioo 0 1) volume := by
  induction m with
  | zero => exact ⟨hu_cont, hu_pos, hu_int⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨MOp_continuousOn ih.2.2, MOp_pos ih.2.1 ih.2.2, MOp_integrableOn ih.2.1 ih.2.2⟩

/-- For `u` continuous and integrable on `(0, 1)`, `MOp u` has derivative `-(u t / t)` at every
`t ∈ (0, 1)`. -/
theorem hasDerivAt_MOp {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ioo 0 1))
    (hu_int : IntegrableOn u (Ioo 0 1) volume) :
    ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (MOp u) (-(u t / t)) t := fun t ht ↦ by
  have hg_cont : ContinuousOn (fun v : ℝ ↦ u v / v) (Ioo 0 1) :=
    hu_cont.div continuousOn_id fun v hv ↦ hv.1.ne'
  have hint : IntervalIntegrable (fun v : ℝ ↦ u v / v) volume t 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2.le).mpr
      ((integrableOn_div_id_Ioo hu_int ht.1).congr_set_ae Ioo_ae_eq_Ioc.symm)
  have hderiv := intervalIntegral.integral_hasDerivAt_left hint
    (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hg_cont.continuousAt (isOpen_Ioo.mem_nhds ht))
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  rw [MOp_def, ← intervalIntegral.integral_of_le hx.2.le]

/-- For `u` continuous and integrable on `(0, 1)`, `COp u` has derivative `u t / (1 - t)` at every
`t ∈ (0, 1)`. -/
theorem hasDerivAt_COp {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ioo 0 1))
    (hu_int : IntegrableOn u (Ioo 0 1) volume) :
    ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (COp u) (u t / (1 - t)) t := fun t ht ↦ by
  have hg_cont : ContinuousOn (fun v : ℝ ↦ u v / (1 - v)) (Ioo 0 1) :=
    hu_cont.div (continuousOn_const.sub continuousOn_id) fun v hv ↦ sub_ne_zero.mpr hv.2.ne'
  have hint : IntervalIntegrable (fun v : ℝ ↦ u v / (1 - v)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr
      (integrableOn_div_one_sub_Ioc hu_int ht.2)
  have hderiv := intervalIntegral.integral_hasDerivAt_right hint
    (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hg_cont.continuousAt (isOpen_Ioo.mem_nhds ht))
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  rw [COp_def, intervalIntegral.integral_of_le hx.1.le]

/-- If `u` is continuous and integrable on `(0, 1)`, then `MOp u` is differentiable on `(0, 1)`. -/
theorem differentiableOn_MOp {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ioo 0 1))
    (hu_int : IntegrableOn u (Ioo 0 1) volume) : DifferentiableOn ℝ (MOp u) (Ioo 0 1) :=
  fun t ht ↦ (hasDerivAt_MOp hu_cont hu_int t ht).differentiableAt.differentiableWithinAt

/-- If `u` is continuous and integrable on `(0, 1)`, then `COp u` is differentiable on `(0, 1)`. -/
theorem differentiableOn_COp {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ioo 0 1))
    (hu_int : IntegrableOn u (Ioo 0 1) volume) : DifferentiableOn ℝ (COp u) (Ioo 0 1) :=
  fun t ht ↦ (hasDerivAt_COp hu_cont hu_int t ht).differentiableAt.differentiableWithinAt

/-- If `u` is continuous, strictly positive, and integrable on `(0, 1)`, then `MOp u` is strictly
decreasing on `(0, 1)`. -/
theorem strictAntiOn_MOp {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ioo 0 1))
    (hu_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < u t) (hu_int : IntegrableOn u (Ioo 0 1) volume) :
    StrictAntiOn (MOp u) (Ioo 0 1) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo 0 1) (f' := fun t ↦ -(u t / t))
    (MOp_continuousOn hu_int) (fun t ht ↦ ?_) fun t ht ↦ ?_
  · rw [isOpen_Ioo.interior_eq] at ht
    exact (hasDerivAt_MOp hu_cont hu_int t ht).hasDerivWithinAt
  · rw [isOpen_Ioo.interior_eq] at ht
    exact neg_neg_of_pos (div_pos (hu_pos t ht) ht.1)

/-- If `u` is continuous, strictly positive, and integrable on `(0, 1)`, then `COp u` is strictly
increasing on `(0, 1)`. -/
theorem strictMonoOn_COp {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ioo 0 1))
    (hu_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < u t) (hu_int : IntegrableOn u (Ioo 0 1) volume) :
    StrictMonoOn (COp u) (Ioo 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 1) (f' := fun t ↦ u t / (1 - t))
    (COp_continuousOn hu_int) (fun t ht ↦ ?_) fun t ht ↦ ?_
  · rw [isOpen_Ioo.interior_eq] at ht
    exact (hasDerivAt_COp hu_cont hu_int t ht).hasDerivWithinAt
  · rw [isOpen_Ioo.interior_eq] at ht
    exact div_pos (hu_pos t ht) (sub_pos.mpr ht.2)

/-- Iterating `MOp` preserves continuity on `(0, 1)`. -/
theorem iterate_MOp_continuousOn (m : ℕ) {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ioo 0 1))
    (hu_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < u t) (hu_int : IntegrableOn u (Ioo 0 1) volume) :
    ContinuousOn (MOp^[m] u) (Ioo 0 1) :=
  (iterate_MOp_props m hu_cont hu_pos hu_int).1

/-- Iterating `MOp` preserves strict positivity on `(0, 1)`. -/
theorem iterate_MOp_pos (m : ℕ) {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ioo 0 1))
    (hu_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < u t) (hu_int : IntegrableOn u (Ioo 0 1) volume) :
    ∀ t ∈ Ioo (0 : ℝ) 1, 0 < MOp^[m] u t :=
  (iterate_MOp_props m hu_cont hu_pos hu_int).2.1

/-- Iterating `MOp` preserves integrability on `(0, 1)`. -/
theorem iterate_MOp_integrableOn (m : ℕ) {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ioo 0 1))
    (hu_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < u t) (hu_int : IntegrableOn u (Ioo 0 1) volume) :
    IntegrableOn (MOp^[m] u) (Ioo 0 1) volume :=
  (iterate_MOp_props m hu_cont hu_pos hu_int).2.2

/-- Every positive iterate `MOp^[m] u` (`1 ≤ m`) of a continuous, strictly positive, integrable
function `u` on `(0, 1)` is strictly decreasing on `(0, 1)`. -/
theorem iterate_MOp_strictAntiOn {m : ℕ} (hm : 1 ≤ m) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ioo 0 1)) (hu_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < u t)
    (hu_int : IntegrableOn u (Ioo 0 1) volume) : StrictAntiOn (MOp^[m] u) (Ioo 0 1) := by
  rw [← Nat.sub_add_cancel hm, Function.iterate_succ_apply']
  exact strictAntiOn_MOp (iterate_MOp_continuousOn (m - 1) hu_cont hu_pos hu_int)
    (iterate_MOp_pos (m - 1) hu_cont hu_pos hu_int)
    (iterate_MOp_integrableOn (m - 1) hu_cont hu_pos hu_int)

/-- For every nonempty finite index `k`, the representing density `sigmaDensity k` is
differentiable on `(0, 1)`. -/
theorem sigmaDensity_differentiableOn : ∀ {k : List ℕ+}, k ≠ [] →
    DifferentiableOn ℝ (sigmaDensity k) (Ioo 0 1)
  | [], hk => (hk rfl).elim
  | [k₁], _ => by
    induction k₁ using pnat_induction with
    | h1 =>
      rw [sigmaDensity_singleton_one]
      exact differentiableOn_const _
    | hsucc p _ =>
      rw [sigmaDensity_singleton_add_one]
      exact differentiableOn_MOp (sigmaDensity_continuousOn (List.cons_ne_nil p []))
        (sigmaDensity_integrableOn (List.cons_ne_nil p []))
  | k₁ :: k₂ :: ks, _ => by
    induction k₁ using pnat_induction with
    | h1 =>
      rw [sigmaDensity_one_cons_cons]
      exact differentiableOn_COp (sigmaDensity_continuousOn (List.cons_ne_nil k₂ ks))
        (sigmaDensity_integrableOn (List.cons_ne_nil k₂ ks))
    | hsucc p _ =>
      rw [sigmaDensity_add_one_cons_cons]
      exact differentiableOn_MOp (sigmaDensity_continuousOn (List.cons_ne_nil p (k₂ :: ks)))
        (sigmaDensity_integrableOn (List.cons_ne_nil p (k₂ :: ks)))

end OperatorsFTC

/-! ### 2. Preservation of Ratio Monotonicity under `COp` and `MOp` -/

section RatioPreservation

/-- Derivative formula for `COp u / COp v` on `(0, 1)`. -/
theorem hasDerivAt_div_COp {u v : ℝ → ℝ} (hu_cont : ContinuousOn u (Ioo 0 1))
    (hu_int : IntegrableOn u (Ioo 0 1) volume) (hv_cont : ContinuousOn v (Ioo 0 1))
    (hv_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < v t) (hv_int : IntegrableOn v (Ioo 0 1) volume) :
    ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun x ↦ COp u x / COp v x)
        ((v t / ((1 - t) * COp v t)) * (u t / v t - COp u t / COp v t)) t := fun t ht ↦ by
  have hCu := hasDerivAt_COp hu_cont hu_int t ht
  have hCv := hasDerivAt_COp hv_cont hv_int t ht
  have hCv_ne : COp v t ≠ 0 := (COp_pos hv_pos hv_int t ht).ne'
  have hvt_ne : v t ≠ 0 := (hv_pos t ht).ne'
  have h1t_ne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
  convert hCu.div hCv hCv_ne using 1
  field_simp [hCv_ne, hvt_ne, h1t_ne]

/-- Derivative formula for `MOp u / MOp v` on `(0, 1)`. -/
theorem hasDerivAt_div_MOp {u v : ℝ → ℝ} (hu_cont : ContinuousOn u (Ioo 0 1))
    (hu_int : IntegrableOn u (Ioo 0 1) volume) (hv_cont : ContinuousOn v (Ioo 0 1))
    (hv_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < v t) (hv_int : IntegrableOn v (Ioo 0 1) volume) :
    ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun x ↦ MOp u x / MOp v x)
        ((v t / (t * MOp v t)) * (MOp u t / MOp v t - u t / v t)) t := fun t ht ↦ by
  have hMu := hasDerivAt_MOp hu_cont hu_int t ht
  have hMv := hasDerivAt_MOp hv_cont hv_int t ht
  have hMv_ne : MOp v t ≠ 0 := (MOp_pos hv_pos hv_int t ht).ne'
  have hvt_ne : v t ≠ 0 := (hv_pos t ht).ne'
  have ht_ne : t ≠ 0 := ht.1.ne'
  convert hMu.div hMv hMv_ne using 1
  field_simp [hMv_ne, hvt_ne, ht_ne]
  ring

/-- The operator `COp` preserves nondecreasing ratios `u / v` on `(0, 1)`. -/
theorem monotoneOn_div_COp {u v : ℝ → ℝ} (hu_cont : ContinuousOn u (Ioo 0 1))
    (hu_int : IntegrableOn u (Ioo 0 1) volume) (hv_cont : ContinuousOn v (Ioo 0 1))
    (hv_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < v t) (hv_int : IntegrableOn v (Ioo 0 1) volume)
    (huv : MonotoneOn (fun t ↦ u t / v t) (Ioo 0 1)) :
    MonotoneOn (fun t ↦ COp u t / COp v t) (Ioo 0 1) := by
  have hcont : ContinuousOn (fun t ↦ COp u t / COp v t) (Ioo 0 1) :=
    (COp_continuousOn hu_int).div (COp_continuousOn hv_int) fun t ht ↦
      (COp_pos hv_pos hv_int t ht).ne'
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
    (f' := fun t ↦ (v t / ((1 - t) * COp v t)) * (u t / v t - COp u t / COp v t))
    hcont (fun t ht ↦ ?_) fun t ht ↦ ?_
  · rw [isOpen_Ioo.interior_eq] at ht
    exact (hasDerivAt_div_COp hu_cont hu_int hv_cont hv_pos hv_int t ht).hasDerivWithinAt
  · rw [isOpen_Ioo.interior_eq] at ht
    have hCv_pos : 0 < COp v t := COp_pos hv_pos hv_int t ht
    have hu_t : IntegrableOn (fun s ↦ u s / (1 - s)) (Ioo 0 t) volume :=
      (integrableOn_div_one_sub_Ioc hu_int ht.2).mono_set Ioo_subset_Ioc_self
    have hv_t : IntegrableOn (fun s ↦ v s / (1 - s)) (Ioo 0 t) volume :=
      (integrableOn_div_one_sub_Ioc hv_int ht.2).mono_set Ioo_subset_Ioc_self
    have hle : COp u t ≤ (u t / v t) * COp v t := by
      rw [COp_def, COp_def, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_mono_on hu_t (hv_t.const_mul _) measurableSet_Ioo fun s hs ↦ ?_
      have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      have hratio : u s / v s ≤ u t / v t := huv hs01 ht hs.2.le
      have hvs_pos : 0 < v s := hv_pos s hs01
      have h1s_pos : 0 < 1 - s := sub_pos.mpr hs01.2
      calc u s / (1 - s)
          = (u s / v s) * (v s / (1 - s)) := by field_simp [hvs_pos.ne']
        _ ≤ (u t / v t) * (v s / (1 - s)) :=
            mul_le_mul_of_nonneg_right hratio (div_pos hvs_pos h1s_pos).le
    have hdiff : 0 ≤ u t / v t - COp u t / COp v t :=
      sub_nonneg.mpr ((div_le_iff₀ hCv_pos).mpr hle)
    exact mul_nonneg (div_pos (hv_pos t ht) (mul_pos (sub_pos.mpr ht.2) hCv_pos)).le hdiff

/-- The operator `COp` preserves strictly increasing ratios `u / v` on `(0, 1)`. -/
theorem strictMonoOn_div_COp {u v : ℝ → ℝ} (hu_cont : ContinuousOn u (Ioo 0 1))
    (hu_int : IntegrableOn u (Ioo 0 1) volume) (hv_cont : ContinuousOn v (Ioo 0 1))
    (hv_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < v t) (hv_int : IntegrableOn v (Ioo 0 1) volume)
    (huv : StrictMonoOn (fun t ↦ u t / v t) (Ioo 0 1)) :
    StrictMonoOn (fun t ↦ COp u t / COp v t) (Ioo 0 1) := by
  have hcont : ContinuousOn (fun t ↦ COp u t / COp v t) (Ioo 0 1) :=
    (COp_continuousOn hu_int).div (COp_continuousOn hv_int) fun t ht ↦
      (COp_pos hv_pos hv_int t ht).ne'
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 1)
    (f' := fun t ↦ (v t / ((1 - t) * COp v t)) * (u t / v t - COp u t / COp v t))
    hcont (fun t ht ↦ ?_) fun t ht ↦ ?_
  · rw [isOpen_Ioo.interior_eq] at ht
    exact (hasDerivAt_div_COp hu_cont hu_int hv_cont hv_pos hv_int t ht).hasDerivWithinAt
  · rw [isOpen_Ioo.interior_eq] at ht
    have hCv_pos : 0 < COp v t := COp_pos hv_pos hv_int t ht
    have hu_t : IntegrableOn (fun s ↦ u s / (1 - s)) (Ioo 0 t) volume :=
      (integrableOn_div_one_sub_Ioc hu_int ht.2).mono_set Ioo_subset_Ioc_self
    have hv_t : IntegrableOn (fun s ↦ v s / (1 - s)) (Ioo 0 t) volume :=
      (integrableOn_div_one_sub_Ioc hv_int ht.2).mono_set Ioo_subset_Ioc_self
    have hlt : COp u t < (u t / v t) * COp v t := by
      rw [← sub_pos, COp_def, COp_def, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
        ← integral_sub (hv_t.const_mul _) hu_t]
      refine setIntegral_Ioo_pos_of_posOn ht.1 (fun s hs ↦ ?_) ((hv_t.const_mul _).sub hu_t)
      have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      have hratio : u s / v s < u t / v t := huv hs01 ht hs.2
      have hvs_pos : 0 < v s := hv_pos s hs01
      have h1s_pos : 0 < 1 - s := sub_pos.mpr hs01.2
      have heq : (u t / v t) * (v s / (1 - s)) - u s / (1 - s) =
          (u t / v t - u s / v s) * (v s / (1 - s)) := by
        field_simp [hvs_pos.ne']
      rw [heq]
      exact mul_pos (sub_pos.mpr hratio) (div_pos hvs_pos h1s_pos)
    have hdiff : 0 < u t / v t - COp u t / COp v t :=
      sub_pos.mpr ((div_lt_iff₀ hCv_pos).mpr hlt)
    exact mul_pos (div_pos (hv_pos t ht) (mul_pos (sub_pos.mpr ht.2) hCv_pos)) hdiff

/-- The operator `MOp` preserves nondecreasing ratios `u / v` on `(0, 1)`. -/
theorem monotoneOn_div_MOp {u v : ℝ → ℝ} (hu_cont : ContinuousOn u (Ioo 0 1))
    (hu_int : IntegrableOn u (Ioo 0 1) volume) (hv_cont : ContinuousOn v (Ioo 0 1))
    (hv_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < v t) (hv_int : IntegrableOn v (Ioo 0 1) volume)
    (huv : MonotoneOn (fun t ↦ u t / v t) (Ioo 0 1)) :
    MonotoneOn (fun t ↦ MOp u t / MOp v t) (Ioo 0 1) := by
  have hcont : ContinuousOn (fun t ↦ MOp u t / MOp v t) (Ioo 0 1) :=
    (MOp_continuousOn hu_int).div (MOp_continuousOn hv_int) fun t ht ↦
      (MOp_pos hv_pos hv_int t ht).ne'
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
    (f' := fun t ↦ (v t / (t * MOp v t)) * (MOp u t / MOp v t - u t / v t))
    hcont (fun t ht ↦ ?_) fun t ht ↦ ?_
  · rw [isOpen_Ioo.interior_eq] at ht
    exact (hasDerivAt_div_MOp hu_cont hu_int hv_cont hv_pos hv_int t ht).hasDerivWithinAt
  · rw [isOpen_Ioo.interior_eq] at ht
    have hMv_pos : 0 < MOp v t := MOp_pos hv_pos hv_int t ht
    have hu_t : IntegrableOn (fun s ↦ u s / s) (Ioo t 1) volume :=
      integrableOn_div_id_Ioo hu_int ht.1
    have hv_t : IntegrableOn (fun s ↦ v s / s) (Ioo t 1) volume :=
      integrableOn_div_id_Ioo hv_int ht.1
    have hle : (u t / v t) * MOp v t ≤ MOp u t := by
      rw [MOp_def, MOp_def, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_mono_on (hv_t.const_mul _) hu_t measurableSet_Ioo fun s hs ↦ ?_
      have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.trans hs.1, hs.2⟩
      have hratio : u t / v t ≤ u s / v s := huv ht hs01 hs.1.le
      have hvs_pos : 0 < v s := hv_pos s hs01
      calc (u t / v t) * (v s / s)
          ≤ (u s / v s) * (v s / s) :=
            mul_le_mul_of_nonneg_right hratio (div_pos hvs_pos hs01.1).le
        _ = u s / s := by field_simp [hvs_pos.ne']
    have hdiff : 0 ≤ MOp u t / MOp v t - u t / v t :=
      sub_nonneg.mpr ((le_div_iff₀ hMv_pos).mpr hle)
    exact mul_nonneg (div_pos (hv_pos t ht) (mul_pos ht.1 hMv_pos)).le hdiff

/-- The operator `MOp` preserves strictly increasing ratios `u / v` on `(0, 1)`. -/
theorem strictMonoOn_div_MOp {u v : ℝ → ℝ} (hu_cont : ContinuousOn u (Ioo 0 1))
    (hu_int : IntegrableOn u (Ioo 0 1) volume) (hv_cont : ContinuousOn v (Ioo 0 1))
    (hv_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < v t) (hv_int : IntegrableOn v (Ioo 0 1) volume)
    (huv : StrictMonoOn (fun t ↦ u t / v t) (Ioo 0 1)) :
    StrictMonoOn (fun t ↦ MOp u t / MOp v t) (Ioo 0 1) := by
  have hcont : ContinuousOn (fun t ↦ MOp u t / MOp v t) (Ioo 0 1) :=
    (MOp_continuousOn hu_int).div (MOp_continuousOn hv_int) fun t ht ↦
      (MOp_pos hv_pos hv_int t ht).ne'
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 1)
    (f' := fun t ↦ (v t / (t * MOp v t)) * (MOp u t / MOp v t - u t / v t))
    hcont (fun t ht ↦ ?_) fun t ht ↦ ?_
  · rw [isOpen_Ioo.interior_eq] at ht
    exact (hasDerivAt_div_MOp hu_cont hu_int hv_cont hv_pos hv_int t ht).hasDerivWithinAt
  · rw [isOpen_Ioo.interior_eq] at ht
    have hMv_pos : 0 < MOp v t := MOp_pos hv_pos hv_int t ht
    have hu_t : IntegrableOn (fun s ↦ u s / s) (Ioo t 1) volume :=
      integrableOn_div_id_Ioo hu_int ht.1
    have hv_t : IntegrableOn (fun s ↦ v s / s) (Ioo t 1) volume :=
      integrableOn_div_id_Ioo hv_int ht.1
    have hlt : (u t / v t) * MOp v t < MOp u t := by
      rw [← sub_pos, MOp_def, MOp_def, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
        ← integral_sub hu_t (hv_t.const_mul _)]
      refine setIntegral_Ioo_pos_of_posOn ht.2 (fun s hs ↦ ?_) (hu_t.sub (hv_t.const_mul _))
      have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.trans hs.1, hs.2⟩
      have hratio : u t / v t < u s / v s := huv ht hs01 hs.1
      have hvs_pos : 0 < v s := hv_pos s hs01
      have heq : u s / s - (u t / v t) * (v s / s) =
          (u s / v s - u t / v t) * (v s / s) := by
        field_simp [hvs_pos.ne']
      rw [heq]
      exact mul_pos (sub_pos.mpr hratio) (div_pos hvs_pos hs01.1)
    have hdiff : 0 < MOp u t / MOp v t - u t / v t :=
      sub_pos.mpr ((lt_div_iff₀ hMv_pos).mpr hlt)
    exact mul_pos (div_pos (hv_pos t ht) (mul_pos ht.1 hMv_pos)) hdiff

/-- Every iterate `MOp^[m]` preserves nondecreasing ratios `u / v` on `(0, 1)`. -/
theorem iterate_MOp_monotoneOn_div (m : ℕ) {u v : ℝ → ℝ} (hu_cont : ContinuousOn u (Ioo 0 1))
    (hu_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < u t) (hu_int : IntegrableOn u (Ioo 0 1) volume)
    (hv_cont : ContinuousOn v (Ioo 0 1)) (hv_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < v t)
    (hv_int : IntegrableOn v (Ioo 0 1) volume)
    (huv : MonotoneOn (fun t ↦ u t / v t) (Ioo 0 1)) :
    MonotoneOn (fun t ↦ (MOp^[m] u t) / (MOp^[m] v t)) (Ioo 0 1) := by
  induction m with
  | zero => simpa using huv
  | succ m ih =>
    simp_rw [Function.iterate_succ_apply']
    exact monotoneOn_div_MOp
      (iterate_MOp_continuousOn m hu_cont hu_pos hu_int)
      (iterate_MOp_integrableOn m hu_cont hu_pos hu_int)
      (iterate_MOp_continuousOn m hv_cont hv_pos hv_int)
      (iterate_MOp_pos m hv_cont hv_pos hv_int)
      (iterate_MOp_integrableOn m hv_cont hv_pos hv_int) ih

/-- Every iterate `MOp^[m]` preserves strictly increasing ratios `u / v` on `(0, 1)`. -/
theorem iterate_MOp_strictMonoOn_div (m : ℕ) {u v : ℝ → ℝ} (hu_cont : ContinuousOn u (Ioo 0 1))
    (hu_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < u t) (hu_int : IntegrableOn u (Ioo 0 1) volume)
    (hv_cont : ContinuousOn v (Ioo 0 1)) (hv_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < v t)
    (hv_int : IntegrableOn v (Ioo 0 1) volume)
    (huv : StrictMonoOn (fun t ↦ u t / v t) (Ioo 0 1)) :
    StrictMonoOn (fun t ↦ (MOp^[m] u t) / (MOp^[m] v t)) (Ioo 0 1) := by
  induction m with
  | zero => simpa using huv
  | succ m ih =>
    simp_rw [Function.iterate_succ_apply']
    exact strictMonoOn_div_MOp
      (iterate_MOp_continuousOn m hu_cont hu_pos hu_int)
      (iterate_MOp_integrableOn m hu_cont hu_pos hu_int)
      (iterate_MOp_continuousOn m hv_cont hv_pos hv_int)
      (iterate_MOp_pos m hv_cont hv_pos hv_int)
      (iterate_MOp_integrableOn m hv_cont hv_pos hv_int) ih

end RatioPreservation

/-! ### 3. Proposition `\ref{strictMLR}` (`\eqref{MLRratio}`): Strict Monotone Likelihood Ratio -/

section PropositionStrictMLR

private def sigmaHeadInput : List ℕ+ → ℝ → ℝ
  | [] => fun _ ↦ 1
  | a :: as => COp (sigmaDensity (a :: as))

private lemma sigmaHeadInput_props : ∀ α : List ℕ+,
    ContinuousOn (sigmaHeadInput α) (Ioo 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < sigmaHeadInput α t) ∧
      IntegrableOn (sigmaHeadInput α) (Ioo 0 1) volume ∧
      MonotoneOn (sigmaHeadInput α) (Ioo 0 1)
  | [] => by
    refine ⟨continuousOn_const, fun _ _ ↦ zero_lt_one, ?_, monotoneOn_const⟩
    exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
  | a :: as => by
    have hc := sigmaDensity_continuousOn (List.cons_ne_nil a as)
    have hp := sigmaDensity_pos (List.cons_ne_nil a as)
    have hi := sigmaDensity_integrableOn (List.cons_ne_nil a as)
    exact ⟨COp_continuousOn hi, COp_pos hp hi, COp_integrableOn hp hi,
      (strictMonoOn_COp hc hp hi).monotoneOn⟩

private lemma sigmaDensity_cons_eq_iterate_MOp (p : ℕ+) (α : List ℕ+) :
    sigmaDensity (p :: α) = MOp^[p.val - 1] (sigmaHeadInput α) := by
  cases α with
  | nil => rw [sigmaDensity_singleton, sigmaHeadInput]
  | cons a as => rw [sigmaDensity_cons_cons, sigmaHeadInput]

private lemma monotoneOn_div_strictAntiOn {u v : ℝ → ℝ}
    (hu_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < u t) (hv_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < v t)
    (hu_mono : MonotoneOn u (Ioo 0 1)) (hv_anti : StrictAntiOn v (Ioo 0 1)) :
    StrictMonoOn (fun t ↦ u t / v t) (Ioo 0 1) := by
  intro s hs t ht hst
  have h1 : u s * v t ≤ u t * v t := mul_le_mul_of_nonneg_right (hu_mono hs ht hst.le)
    (hv_pos t ht).le
  have h2 : u t * v t < u t * v s := mul_lt_mul_of_pos_left (hv_anti hs ht hst) (hu_pos t ht)
  exact (div_lt_div_iff₀ (hv_pos s hs) (hv_pos t ht)).mpr (h1.trans_lt h2)

/-- Proposition `\ref{strictMLR}` (`\eqref{MLRratio}`): if `revLexFinite k l` and `l ≠ []`, then
the density ratio `t ↦ sigmaDensity k t / sigmaDensity l t` is strictly increasing on `(0, 1)`. -/
theorem sigmaDensity_strictMonoOn_div : ∀ {k l : List ℕ+}, revLexFinite k l → l ≠ [] →
    StrictMonoOn (fun t ↦ sigmaDensity k t / sigmaDensity l t) (Ioo 0 1)
  | [], _, hkl, _ => (revLexFinite_nil_left _ |>.mp hkl).elim
  | _, [], _, hl => (hl rfl).elim
  | p :: α, q :: γ, hkl, _ => by
    rw [revLexFinite_cons_cons] at hkl
    rcases hkl with hpq | ⟨rfl, hαγ⟩
    · have hpq' : (p : ℕ) < (q : ℕ) := hpq
      have hsplit : (q : ℕ) - 1 = ((p : ℕ) - 1) + ((q : ℕ) - (p : ℕ)) := by
        have hp1 : 1 ≤ (p : ℕ) := p.pos
        omega
      have hqm_pos : 1 ≤ (q : ℕ) - (p : ℕ) := by omega
      obtain ⟨hu_c, hu_p, hu_i, hu_m⟩ := sigmaHeadInput_props α
      obtain ⟨hv_c, hv_p, hv_i, _⟩ := sigmaHeadInput_props γ
      let v := MOp^[(q : ℕ) - (p : ℕ)] (sigmaHeadInput γ)
      have hv_anti : StrictAntiOn v (Ioo 0 1) := iterate_MOp_strictAntiOn hqm_pos hv_c hv_p hv_i
      have hratio : StrictMonoOn (fun t ↦ sigmaHeadInput α t / v t) (Ioo 0 1) :=
        monotoneOn_div_strictAntiOn hu_p
          (iterate_MOp_pos ((q : ℕ) - (p : ℕ)) hv_c hv_p hv_i) hu_m hv_anti
      rw [sigmaDensity_cons_eq_iterate_MOp p α, sigmaDensity_cons_eq_iterate_MOp q γ, hsplit]
      simp_rw [Function.iterate_add_apply]
      exact iterate_MOp_strictMonoOn_div ((p : ℕ) - 1) hu_c hu_p hu_i
        (iterate_MOp_continuousOn ((q : ℕ) - (p : ℕ)) hv_c hv_p hv_i)
        (iterate_MOp_pos ((q : ℕ) - (p : ℕ)) hv_c hv_p hv_i)
        (iterate_MOp_integrableOn ((q : ℕ) - (p : ℕ)) hv_c hv_p hv_i) hratio
    · cases γ with
      | nil =>
        cases α with
        | nil => simp at hαγ
        | cons a as =>
          have hc := sigmaDensity_continuousOn (List.cons_ne_nil a as)
          have hp := sigmaDensity_pos (List.cons_ne_nil a as)
          have hi := sigmaDensity_integrableOn (List.cons_ne_nil a as)
          have hC_mono : StrictMonoOn (fun t ↦ COp (sigmaDensity (a :: as)) t / (1 : ℝ))
              (Ioo 0 1) := by
            simpa only [div_one] using strictMonoOn_COp hc hp hi
          rw [sigmaDensity_cons_cons, sigmaDensity_singleton]
          exact iterate_MOp_strictMonoOn_div ((p : ℕ) - 1) (COp_continuousOn hi) (COp_pos hp hi)
            (COp_integrableOn hp hi) continuousOn_const (fun _ _ ↦ zero_lt_one)
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hC_mono
      | cons b bs =>
        have hα_ne : α ≠ [] := by
          intro hnil
          rw [hnil] at hαγ
          simp at hαγ
        have hrec : StrictMonoOn (fun t ↦ sigmaDensity α t / sigmaDensity (b :: bs) t)
            (Ioo 0 1) := sigmaDensity_strictMonoOn_div hαγ (List.cons_ne_nil b bs)
        have hC : StrictMonoOn
            (fun t ↦ COp (sigmaDensity α) t / COp (sigmaDensity (b :: bs)) t) (Ioo 0 1) :=
          strictMonoOn_div_COp (sigmaDensity_continuousOn hα_ne) (sigmaDensity_integrableOn hα_ne)
            (sigmaDensity_continuousOn (List.cons_ne_nil b bs))
            (sigmaDensity_pos (List.cons_ne_nil b bs))
            (sigmaDensity_integrableOn (List.cons_ne_nil b bs)) hrec
        have hα_eq : sigmaDensity (p :: α) = MOp^[p.val - 1] (COp (sigmaDensity α)) := by
          cases α with
          | nil => exact (hα_ne rfl).elim
          | cons a as => rw [sigmaDensity_cons_cons]
        rw [hα_eq, sigmaDensity_cons_cons]
        exact iterate_MOp_strictMonoOn_div ((p : ℕ) - 1)
          (COp_continuousOn (sigmaDensity_integrableOn hα_ne))
          (COp_pos (sigmaDensity_pos hα_ne) (sigmaDensity_integrableOn hα_ne))
          (COp_integrableOn (sigmaDensity_pos hα_ne) (sigmaDensity_integrableOn hα_ne))
          (COp_continuousOn (sigmaDensity_integrableOn (List.cons_ne_nil b bs)))
          (COp_pos (sigmaDensity_pos (List.cons_ne_nil b bs))
            (sigmaDensity_integrableOn (List.cons_ne_nil b bs)))
          (COp_integrableOn (sigmaDensity_pos (List.cons_ne_nil b bs))
            (sigmaDensity_integrableOn (List.cons_ne_nil b bs))) hC

/-- Corollary of `sigmaDensity_strictMonoOn_div`: if `revLexFinite k l` and `l ≠ []`, then
`t ↦ sigmaDensity k t / sigmaDensity l t` is nondecreasing on `(0, 1)`. -/
theorem sigmaDensity_monotoneOn_div {k l : List ℕ+} (hkl : revLexFinite k l) (hl : l ≠ []) :
    MonotoneOn (fun t ↦ sigmaDensity k t / sigmaDensity l t) (Ioo 0 1) :=
  (sigmaDensity_strictMonoOn_div hkl hl).monotoneOn

end PropositionStrictMLR

/-! ### 4. Double-Integral Covariance Identity and Inequalities on `(0, 1)` -/

section CovarianceInequalities

private lemma inner_cov_integral_eq {φ r w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Ioo (0 : ℝ) 1) volume)
    (hφw_int : IntegrableOn (fun t ↦ φ t * w t) (Ioo (0 : ℝ) 1) volume)
    (hrw_int : IntegrableOn (fun t ↦ r t * w t) (Ioo (0 : ℝ) 1) volume)
    (hφrw_int : IntegrableOn (fun t ↦ φ t * r t * w t) (Ioo (0 : ℝ) 1) volume) (s : ℝ) :
    (∫ t in Ioo (0 : ℝ) 1, (φ t - φ s) * (r t - r s) * (w t * w s)) =
      (∫ t in Ioo (0 : ℝ) 1, φ t * r t * w t) * w s -
        (∫ t in Ioo (0 : ℝ) 1, φ t * w t) * (r s * w s) -
        (∫ t in Ioo (0 : ℝ) 1, r t * w t) * (φ s * w s) +
        (∫ t in Ioo (0 : ℝ) 1, w t) * (φ s * r s * w s) := by
  have h1 : IntegrableOn (fun t ↦ φ t * r t * w t * w s) (Ioo 0 1) volume :=
    hφrw_int.mul_const (w s)
  have h2 : IntegrableOn (fun t ↦ φ t * w t * (r s * w s)) (Ioo 0 1) volume :=
    hφw_int.mul_const (r s * w s)
  have h3 : IntegrableOn (fun t ↦ r t * w t * (φ s * w s)) (Ioo 0 1) volume :=
    hrw_int.mul_const (φ s * w s)
  have h4 : IntegrableOn (fun t ↦ w t * (φ s * r s * w s)) (Ioo 0 1) volume :=
    hw_int.mul_const (φ s * r s * w s)
  have h12 : IntegrableOn (fun t ↦ φ t * r t * w t * w s - φ t * w t * (r s * w s))
      (Ioo 0 1) volume := h1.sub h2
  have h123 : IntegrableOn
      (fun t ↦ φ t * r t * w t * w s - φ t * w t * (r s * w s) - r t * w t * (φ s * w s))
      (Ioo 0 1) volume := h12.sub h3
  have hexpand : (fun t ↦ (φ t - φ s) * (r t - r s) * (w t * w s)) =
      fun t ↦ φ t * r t * w t * w s - φ t * w t * (r s * w s) -
        r t * w t * (φ s * w s) + w t * (φ s * r s * w s) := by
    ext t; ring
  rw [hexpand, integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
    integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const]

/-- Double-integral covariance identity on `(0, 1)` with respect to a unit-mass density `w`. -/
theorem integral_mul_sub_mul_eq_double_integral {φ r w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Ioo (0 : ℝ) 1) volume) (hw_one : (∫ t in Ioo (0 : ℝ) 1, w t) = 1)
    (hφw_int : IntegrableOn (fun t ↦ φ t * w t) (Ioo (0 : ℝ) 1) volume)
    (hrw_int : IntegrableOn (fun t ↦ r t * w t) (Ioo (0 : ℝ) 1) volume)
    (hφrw_int : IntegrableOn (fun t ↦ φ t * r t * w t) (Ioo (0 : ℝ) 1) volume) :
    (∫ t in Ioo (0 : ℝ) 1, φ t * r t * w t) -
        (∫ t in Ioo (0 : ℝ) 1, φ t * w t) * (∫ t in Ioo (0 : ℝ) 1, r t * w t) =
      (1 / 2 : ℝ) *
        ∫ s in Ioo (0 : ℝ) 1, ∫ t in Ioo (0 : ℝ) 1, (φ t - φ s) * (r t - r s) * (w t * w s) := by
  simp_rw [inner_cov_integral_eq hw_int hφw_int hrw_int hφrw_int, hw_one, one_mul]
  let Iφr := ∫ t in Ioo (0 : ℝ) 1, φ t * r t * w t
  let Iφ := ∫ t in Ioo (0 : ℝ) 1, φ t * w t
  let Ir := ∫ t in Ioo (0 : ℝ) 1, r t * w t
  have h1 : IntegrableOn (fun s ↦ Iφr * w s) (Ioo 0 1) volume := hw_int.const_mul Iφr
  have h2 : IntegrableOn (fun s ↦ Iφ * (r s * w s)) (Ioo 0 1) volume := hrw_int.const_mul Iφ
  have h3 : IntegrableOn (fun s ↦ Ir * (φ s * w s)) (Ioo 0 1) volume := hφw_int.const_mul Ir
  have h12 : IntegrableOn (fun s ↦ Iφr * w s - Iφ * (r s * w s)) (Ioo 0 1) volume := h1.sub h2
  have h123 : IntegrableOn (fun s ↦ Iφr * w s - Iφ * (r s * w s) - Ir * (φ s * w s))
      (Ioo 0 1) volume := h12.sub h3
  rw [integral_add h123 hφrw_int, integral_sub h12 h3, integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul, hw_one]
  dsimp only [Iφr, Iφ, Ir]
  ring

/-- Strict positivity of covariance for two strictly increasing functions against a strictly
positive unit-mass density `w` on `(0, 1)`. -/
theorem cov_pos_of_strictMonoOn {φ r w : ℝ → ℝ}
    (hφ : StrictMonoOn φ (Ioo 0 1)) (hr : StrictMonoOn r (Ioo 0 1))
    (hw_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < w t) (hw_int : IntegrableOn w (Ioo (0 : ℝ) 1) volume)
    (hw_one : (∫ t in Ioo (0 : ℝ) 1, w t) = 1)
    (hφw_int : IntegrableOn (fun t ↦ φ t * w t) (Ioo (0 : ℝ) 1) volume)
    (hrw_int : IntegrableOn (fun t ↦ r t * w t) (Ioo (0 : ℝ) 1) volume)
    (hφrw_int : IntegrableOn (fun t ↦ φ t * r t * w t) (Ioo (0 : ℝ) 1) volume) :
    0 < (∫ t in Ioo (0 : ℝ) 1, φ t * r t * w t) -
      (∫ t in Ioo (0 : ℝ) 1, φ t * w t) * (∫ t in Ioo (0 : ℝ) 1, r t * w t) := by
  rw [integral_mul_sub_mul_eq_double_integral hw_int hw_one hφw_int hrw_int hφrw_int]
  refine mul_pos (by norm_num) ?_
  let g : ℝ → ℝ := fun s ↦ ∫ t in Ioo (0 : ℝ) 1, (φ t - φ s) * (r t - r s) * (w t * w s)
  have hg_int : IntegrableOn g (Ioo 0 1) volume := by
    simp_rw [g, inner_cov_integral_eq hw_int hφw_int hrw_int hφrw_int]
    exact (((hw_int.const_mul _).sub (hrw_int.const_mul _)).sub (hφw_int.const_mul _)).add
      (hφrw_int.const_mul _)
  refine setIntegral_Ioo_pos_of_posOn zero_lt_one (fun s hs ↦ ?_) hg_int
  have hinner_int : IntegrableOn (fun t ↦ (φ t - φ s) * (r t - r s) * (w t * w s))
      (Ioo 0 1) volume := by
    have hexp : (fun t ↦ (φ t - φ s) * (r t - r s) * (w t * w s)) =
        fun t ↦ φ t * r t * w t * w s - φ t * w t * (r s * w s) -
          r t * w t * (φ s * w s) + w t * (φ s * r s * w s) := by
      ext t; ring
    rw [hexp]
    exact (((hφrw_int.mul_const _).sub (hφw_int.mul_const _)).sub
      (hrw_int.mul_const _)).add (hw_int.mul_const _)
  have hinner_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (φ t - φ s) * (r t - r s) * (w t * w s) :=
    fun t ht ↦ by
      have hw_mul_nn : 0 ≤ w t * w s := mul_nonneg (hw_pos t ht).le (hw_pos s hs).le
      rcases le_total s t with hst | hts
      · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hφ.monotoneOn hs ht hst))
          (sub_nonneg.mpr (hr.monotoneOn hs ht hst))) hw_mul_nn
      · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hφ.monotoneOn ht hs hts))
          (sub_nonpos.mpr (hr.monotoneOn ht hs hts))) hw_mul_nn
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo hinner_nn) hinner_int).mpr ?_
  have hsub : Ioo s 1 ⊆
      Function.support (fun t ↦ (φ t - φ s) * (r t - r s) * (w t * w s)) ∩ Ioo 0 1 := by
    intro t ht
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans ht.1, ht.2⟩
    have hpos : 0 < (φ t - φ s) * (r t - r s) * (w t * w s) :=
      mul_pos (mul_pos (sub_pos.mpr (hφ hs ht01 ht.1)) (sub_pos.mpr (hr hs ht01 ht.1)))
        (mul_pos (hw_pos t ht01) (hw_pos s hs))
    exact ⟨hpos.ne', ht01⟩
  exact lt_of_lt_of_le (by simp [hs.2]) (measure_mono hsub)

/-- Nonpositivity of covariance for an antitone function and a monotone function against a
nonnegative unit-mass density `w` on `(0, 1)`. -/
theorem cov_nonpos_of_antitoneOn_monotoneOn {φ r w : ℝ → ℝ}
    (hφ : AntitoneOn φ (Ioo 0 1)) (hr : MonotoneOn r (Ioo 0 1))
    (hw_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ w t) (hw_int : IntegrableOn w (Ioo (0 : ℝ) 1) volume)
    (hw_one : (∫ t in Ioo (0 : ℝ) 1, w t) = 1)
    (hφw_int : IntegrableOn (fun t ↦ φ t * w t) (Ioo (0 : ℝ) 1) volume)
    (hrw_int : IntegrableOn (fun t ↦ r t * w t) (Ioo (0 : ℝ) 1) volume)
    (hφrw_int : IntegrableOn (fun t ↦ φ t * r t * w t) (Ioo (0 : ℝ) 1) volume) :
    (∫ t in Ioo (0 : ℝ) 1, φ t * r t * w t) -
        (∫ t in Ioo (0 : ℝ) 1, φ t * w t) * (∫ t in Ioo (0 : ℝ) 1, r t * w t) ≤ 0 := by
  rw [integral_mul_sub_mul_eq_double_integral hw_int hw_one hφw_int hrw_int hφrw_int]
  refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
  refine setIntegral_nonpos measurableSet_Ioo fun s hs ↦ ?_
  refine setIntegral_nonpos measurableSet_Ioo fun t ht ↦ ?_
  have hw_mul_nn : 0 ≤ w t * w s := mul_nonneg (hw_nn t ht) (hw_nn s hs)
  refine mul_nonpos_of_nonpos_of_nonneg ?_ hw_mul_nn
  rcases le_total s t with hst | hts
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hφ hs ht hst))
      (sub_nonneg.mpr (hr hs ht hst))
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hφ ht hs hts))
      (sub_nonpos.mpr (hr ht hs hts))

end CovarianceInequalities

/-! ### 5. Corollary `\ref{firstmomentstrict}`: Strict Ordering of First Moments -/

section CorollaryFirstMomentStrict

/-- Corollary `\ref{firstmomentstrict}`: if `revLexFinite k l` and `l ≠ []`, then
`coeffA l 1 < coeffA k 1`. -/
theorem coeffA_one_lt_of_revLexFinite {k l : List ℕ+} (hkl : revLexFinite k l) (hl : l ≠ []) :
    coeffA l 1 < coeffA k 1 := by
  have hk : k ≠ [] := by
    intro hnil
    rw [hnil] at hkl
    exact (revLexFinite_nil_left l).mp hkl
  let φ : ℝ → ℝ := fun t ↦ t
  let r : ℝ → ℝ := fun t ↦ sigmaDensity k t / sigmaDensity l t
  let w : ℝ → ℝ := sigmaDensity l
  have hφ_mono : StrictMonoOn φ (Ioo 0 1) := fun _ _ _ _ h ↦ h
  have hr_mono : StrictMonoOn r (Ioo 0 1) := sigmaDensity_strictMonoOn_div hkl hl
  have hw_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < w t := sigmaDensity_pos hl
  have hw_int : IntegrableOn w (Ioo 0 1) volume := sigmaDensity_integrableOn hl
  have hw_one : (∫ t in Ioo (0 : ℝ) 1, w t) = 1 := integral_sigmaDensity_eq_one hl
  have hφw_int : IntegrableOn (fun t ↦ φ t * w t) (Ioo 0 1) volume :=
    integrableOn_id_mul hw_int
  have hrw_ae : EqOn (fun t ↦ r t * w t) (sigmaDensity k) (Ioo 0 1) := fun t ht ↦
    div_mul_cancel₀ _ (hw_pos t ht).ne'
  have hrw_int : IntegrableOn (fun t ↦ r t * w t) (Ioo 0 1) volume :=
    (sigmaDensity_integrableOn hk).congr_fun hrw_ae.symm measurableSet_Ioo
  have hφrw_ae : EqOn (fun t ↦ φ t * r t * w t) (fun t ↦ t * sigmaDensity k t) (Ioo 0 1) :=
    fun t ht ↦ by dsimp only [φ, r, w]; rw [mul_assoc, div_mul_cancel₀ _ (hw_pos t ht).ne']
  have hφrw_int : IntegrableOn (fun t ↦ φ t * r t * w t) (Ioo 0 1) volume :=
    (integrableOn_id_mul (sigmaDensity_integrableOn hk)).congr_fun hφrw_ae.symm measurableSet_Ioo
  have hcov := cov_pos_of_strictMonoOn hφ_mono hr_mono hw_pos hw_int hw_one hφw_int hrw_int
    hφrw_int
  have hI1 : (∫ t in Ioo (0 : ℝ) 1, φ t * r t * w t) = coeffA k 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioo hφrw_ae]
    simpa only [pow_one] using (coeffA_eq_integral_sigmaDensity hk 1).symm
  have hI2 : (∫ t in Ioo (0 : ℝ) 1, φ t * w t) = coeffA l 1 := by
    simpa only [φ, w, pow_one] using (coeffA_eq_integral_sigmaDensity hl 1).symm
  have hI3 : (∫ t in Ioo (0 : ℝ) 1, r t * w t) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioo hrw_ae, integral_sigmaDensity_eq_one hk]
  rw [hI1, hI2, hI3, mul_one, sub_pos] at hcov
  exact hcov

end CorollaryFirstMomentStrict

end Papers.arxiv_2609_03653

end
