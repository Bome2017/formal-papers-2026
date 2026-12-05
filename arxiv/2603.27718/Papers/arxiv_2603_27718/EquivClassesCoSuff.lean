module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2603_27718.AdditivePairs
public import Papers.arxiv_2603_27718.Defs
import Papers.arxiv_2603_27718.CondUniformBridge
import Papers.arxiv_2603_27718.PairMeasures
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Co-Sufficiency Instantiations and Equivalence Classes (`k = 1, 2`)

This module formalizes the co-sufficiency parts of Section 6.1 (`propPairs` and the repaired
joint-law form of its Corollary, `inducedRepl20261115.tex`, lines 566–589) and Appendices D–E
(`secEquiv`, `inducedRepl20261115.tex`, lines 1053–1118) from H. S. Battey and N. Reid, *Induced
replication and the assessment of models* (`arXiv:2603.27718v3`), under standard Lean axioms:
* Concrete instantiations `isCoSufficientStat_additiveExp` and `isParamCoSufficientStat_propExp`.
* Joint-law and Kullback--Leibler equivalence-class characterizations
  `jointLaw_replicate1_iff_mem_equivClass1`, `hasLaw_replicate1_of_mem_equivClass1`,
  `jointLaw_replicate1_model_iff`, `mem_equivClass1_iff_klDiv_eq_zero`, and their `k = 2`
  counterparts.
* Repaired joint-law multi-pair Section 6.1 Corollary theorems
  `forall_jointLaw_replicate1_iff_forall_mem_equivClass1`,
  `not_forall_jointLaw_replicate1_of_exists_notMem`,
  `forall_jointLaw_replicate2_iff_forall_mem_equivClass2`, and
  `not_forall_jointLaw_replicate2_of_exists_notMem` (noting that marginal uniformity alone fails
  for Structures 1–2, as shown in `PairCounterexamples`, whereas joint independence `(U_j, S_j)`
  characterizes `g_star j ∈ equivClass{1,2} ... ψ₀`).
* Parameter uniqueness `hasLaw_additiveExpReplicate_iff` for `additiveExpReplicate`.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Filter InformationTheory
open scoped ENNReal Topology

/-! ### Co-sufficiency instantiations and equivalence classes (`k = 1, 2`) -/

private theorem one_sub_exp_neg_mul_div_pos {Δ s : ℝ} (hΔ : Δ ≠ 0) (hs : 0 < s) :
    0 < (1 - Real.exp (-Δ * s)) / Δ := by
  rcases lt_or_gt_of_ne hΔ with hlt | hgt
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by nlinarith))) hlt
  · exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))) hgt

private theorem uniformMeasure_zero_one_eq_restrict_Icc :
    uniformMeasure 0 1 = volume.restrict (Icc (0 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc

/-- Concrete instantiation of `IsCoSufficientStat` on `additiveExpPairDensity`. -/
theorem isCoSufficientStat_additiveExp {c : ℝ} (hc : 0 ≤ c) :
    IsCoSufficientStat (Γ := {γ : ℝ // c < γ}) (Ψ := {Δ : ℝ // -c ≤ Δ})
      (Ioi 0 ×ˢ Ioi 0) (fun γ ψ ↦ additiveExpPairDensity γ.1 ψ.1) pairSumStat
      (fun sv y₁ ↦ sv - y₁) (fun _ _ ↦ -1) (Ioi 0) (fun sv ↦ Ioo 0 sv)
      (fun ψ sv y₁ ↦ additiveExpCondPDF ψ.1 sv y₁)
      (fun ψ sv y₁ ↦ additiveExpCondCDF ψ.1 sv y₁) where
  isSupportedDensity γ ψ :=
    isSupportedJointDensity_additiveExpPairDensity (lt_of_le_of_lt hc γ.2) (by linarith [γ.2, ψ.2])
  measurable_stat := by rw [pairSumStat_def]; fun_prop
  measurable_condCDF ψ := by
    rw [show (fun p : ℝ × ℝ ↦ additiveExpCondCDF ψ.1 p.2 p.1) = fun p ↦
        if p.1 ≤ 0 then 0 else if p.2 ≤ p.1 then 1 else if ψ.1 = 0 then p.1 / p.2
          else (1 - Real.exp (-ψ.1 * p.1)) / (1 - Real.exp (-ψ.1 * p.2)) by
        ext p; rw [additiveExpCondCDF_def]]
    refine .ite (measurableSet_le measurable_fst measurable_const) measurable_const
      (.ite (measurableSet_le measurable_snd measurable_fst) measurable_const ?_)
    by_cases hψ : ψ.1 = 0 <;> simp only [hψ, ↓reduceIte] <;> fun_prop
  integral_stat_change g hg h hh hnn hle := additiveExp_integral_stat_change_bdd hg hh hnn hle
  measurableSet_suppS := measurableSet_Ioi
  fCond_nonneg ψ sv y₁ := by
    rw [additiveExpCondPDF_apply]; split_ifs with hy hψ
    · exact inv_nonneg.mpr (lt_trans hy.1 hy.2).le
    · rw [mul_div_right_comm]; exact mul_nonneg (by simpa [inv_div] using
        (inv_pos.mpr (one_sub_exp_neg_mul_div_pos hψ (lt_trans hy.1 hy.2))).le) (Real.exp_pos _).le
    · exact le_rfl
  fCond_eq_zero_of_notMem ψ sv y₁ hy₁ := by
    rw [additiveExpCondPDF_apply, ite_eq_right_iff.mpr fun h ↦ (hy₁ h).elim]
  condDensity_eq γ ψ sv hsv :=
    additiveExp_condDensity_eq (lt_of_le_of_lt hc γ.2) (by linarith [γ.2, ψ.2]) hsv
  condCDF_eq_integral ψ sv hsv y₁ := additiveExpCondCDF_eq_integral ψ.1 hsv y₁
  continuous_condCDF ψ sv hsv := continuous_additiveExpCondCDF ψ.1 hsv
  monotone_condCDF ψ sv hsv := (monotone_and_bijOn_additiveExpCondCDF ψ.1 hsv).1
  preimage_Ioo_eq ψ sv hsv := (monotone_and_bijOn_additiveExpCondCDF ψ.1 hsv).2.1
  bijOn_supp ψ sv hsv := (monotone_and_bijOn_additiveExpCondCDF ψ.1 hsv).2.2
  suppS_pos := isOpen_Ioi.measure_pos volume ⟨(1 : ℝ), zero_lt_one⟩
  isOpen_suppY₁ sv hsv := ⟨isOpen_Ioo, sv / 2, by linarith [mem_Ioi.mp hsv],
    by linarith [mem_Ioi.mp hsv]⟩
  injective_param sv hsv y₁ hy₁ ψ₁ ψ₂ heq :=
    Subtype.ext ((strictMono_param_additiveExpCondCDF hsv hy₁).injective heq)

/-- Concrete instantiation of `IsParamCoSufficientStat` on `propExpPairDensity`. -/
theorem isParamCoSufficientStat_propExp :
    IsParamCoSufficientStat (Γ := {γ : ℝ // 0 < γ}) (Ψ := {ψ : ℝ // 0 < ψ})
      (Ioi 0 ×ˢ Ioi 0) (fun γ ψ ↦ propExpPairDensity γ.1 ψ.1)
      (fun ψ₀ ↦ propExpSuffStat ψ₀.1) (fun ψ₀ sv y₁ ↦ sv - y₁ * ψ₀.1) (fun _ _ _ ↦ 1)
      (fun _ ↦ Ioi 0) (fun ψ₀ sv ↦ Ioo 0 (sv / ψ₀.1))
      (fun ψ₀ sv y₁ ↦ if y₁ ∈ Ioo 0 (sv / ψ₀.1) then ψ₀.1 / sv else 0)
      (fun ψ₀ sv y₁ ↦ if y₁ ≤ 0 then 0 else if sv / ψ₀.1 ≤ y₁ then 1 else y₁ * ψ₀.1 / sv) where
  isSupportedDensity γ ψ := isSupportedJointDensity_propExpPairDensity γ.2 ψ.2
  measurable_stat ψ₀ := by rw [propExpSuffStat_def]; fun_prop
  measurable_condCDF _ := .ite (measurableSet_le measurable_fst measurable_const) measurable_const
    (.ite (measurableSet_le (measurable_snd.div_const _) measurable_fst) measurable_const
      (by fun_prop))
  integral_stat_change ψ₀ g hg h hh hnn hle := propExp_integral_stat_change_bdd ψ₀.2 hg hh hnn hle
  measurableSet_suppS _ := measurableSet_Ioi
  fCond_nonneg ψ₀ sv _ := by
    split_ifs with hy
    · exact (div_pos ψ₀.2 ((div_pos_iff_of_pos_right ψ₀.2).mp (lt_trans hy.1 hy.2))).le
    · exact le_rfl
  fCond_eq_zero_of_notMem _ _ _ hy₁ := ite_eq_right_iff.mpr fun h ↦ (hy₁ h).elim
  condDensity_diag γ ψ₀ sv hsv := by
    obtain ⟨hint, hratio⟩ := propExp_condDensity_eq γ.2 ψ₀.2 hsv
    simp only [abs_one, mul_one]; refine ⟨?_, fun y₁ hy₁ ↦ ?_⟩
    · rw [hint, gammaPDFReal_two (mem_Ioi.mp hsv).le]; have hγ := γ.2; have hsv' : 0 < sv := hsv
      positivity
    · rw [hratio y₁ hy₁, ite_eq_left_iff.mpr fun h ↦ (h hy₁).elim]
  condCDF_eq_integral ψ₀ sv hsv y₁ := by
    have hψ := ψ₀.2; have hsv' : 0 < sv := hsv; have hden_pos : 0 < sv / ψ₀.1 := div_pos hsv' hψ
    by_cases hy0 : y₁ ≤ 0
    · simp only [hy0, ↓reduceIte]; symm
      exact setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦
        ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr (le_trans hw hy0) h.1).elim
    · push Not at hy0; simp only [not_le.mpr hy0, ↓reduceIte]
      by_cases hsy : sv / ψ₀.1 ≤ y₁
      · simp only [hsy, ↓reduceIte]
        have hsub : ∫ w in Iic y₁, (if w ∈ Ioo 0 (sv / ψ₀.1) then ψ₀.1 / sv else 0) =
            ∫ w in Ioo 0 (sv / ψ₀.1), ψ₀.1 / sv := by
          rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioo]
          congr 1 with w; by_cases hw : w ∈ Ioo 0 (sv / ψ₀.1)
          · rw [indicator_of_mem (hw.2.le.trans hsy), indicator_of_mem hw,
              ite_eq_left_iff.mpr fun h ↦ (h hw).elim]
          · by_cases hyw : w ≤ y₁
            · rw [indicator_of_mem hyw, indicator_of_notMem hw,
                ite_eq_right_iff.mpr fun h ↦ (hw h).elim]
            · rw [indicator_of_notMem hyw, indicator_of_notMem hw]
        rw [hsub, setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hden_pos.le, smul_eq_mul]; field_simp [hψ.ne', hsv'.ne']
      · push Not at hsy; simp only [not_le.mpr hsy, ↓reduceIte]
        have hsub : ∫ w in Iic y₁, (if w ∈ Ioo 0 (sv / ψ₀.1) then ψ₀.1 / sv else 0) =
            ∫ w in Ioc 0 y₁, ψ₀.1 / sv := by
          rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioc]
          congr 1 with w; by_cases hw : w ∈ Ioc 0 y₁
          · rw [indicator_of_mem hw.2, indicator_of_mem hw,
              ite_eq_left_iff.mpr fun h ↦ (h ⟨hw.1, hw.2.trans_lt hsy⟩).elim]
          · rw [indicator_of_notMem hw]; by_cases hyw : w ≤ y₁
            · have hw' : w ∉ Ioo 0 (sv / ψ₀.1) := fun h ↦ hw ⟨h.1, hyw⟩
              rw [indicator_of_mem hyw, ite_eq_right_iff.mpr fun h ↦ (hw' h).elim]
            · rw [indicator_of_notMem hyw]
        rw [hsub, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hy0.le, smul_eq_mul]; ring
  continuous_condCDF ψ₀ sv hsv := by
    have hψ := ψ₀.2; have hsv' : 0 < sv := hsv
    refine continuous_if_le continuous_id continuous_const continuousOn_const
      (continuous_if_le continuous_const continuous_id continuousOn_const (by fun_prop)
        fun y hy ↦ ?_).continuousOn fun y hy ↦ ?_
    · subst hy; field_simp [hψ.ne', hsv'.ne']
    · subst hy; simp [not_le.mpr (div_pos hsv' hψ)]
  monotone_condCDF ψ₀ sv hsv a b hab := by
    have hψ := ψ₀.2; have hsv' : 0 < sv := hsv
    by_cases ha0 : a ≤ 0
    · simp only [ha0, ↓reduceIte]; split_ifs with hb0 hbs
      exacts [le_rfl, zero_le_one, div_nonneg (mul_nonneg (not_le.mp hb0).le hψ.le) hsv'.le]
    · push Not at ha0
      simp only [not_le.mpr ha0, not_le.mpr (lt_of_lt_of_le ha0 hab), ↓reduceIte]
      by_cases has : sv / ψ₀.1 ≤ a
      · simp [has, le_trans has hab]
      · push Not at has; simp only [not_le.mpr has, ↓reduceIte]; split_ifs
        · rw [div_le_one hsv']; exact (le_div_iff₀ hψ).mp has.le
        · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab hψ.le) hsv'.le
  preimage_Ioo_eq ψ₀ sv hsv := by
    have hψ := ψ₀.2; have hsv' : 0 < sv := hsv
    ext y₁; simp only [mem_preimage, mem_Ioo]; constructor
    · intro h; refine ⟨not_le.mp fun hy0 ↦ by simp [hy0] at h, not_le.mp fun hsy ↦ ?_⟩
      simp [not_le.mpr (lt_of_lt_of_le (div_pos hsv' hψ) hsy), hsy] at h
    · intro hy; simp only [not_le.mpr hy.1, not_le.mpr hy.2, ↓reduceIte]
      exact ⟨div_pos (mul_pos hy.1 hψ) hsv', (div_lt_one hsv').mpr ((lt_div_iff₀ hψ).mp hy.2)⟩
  bijOn_supp ψ₀ sv hsv := by
    have hψ := ψ₀.2; have hsv' : 0 < sv := hsv
    refine ⟨fun y₁ hy₁ ↦ ?_, fun y₁ hy₁ y₂ hy₂ heq ↦ ?_, fun u hu ↦ ?_⟩
    · simp only [mem_Ioo, not_le.mpr hy₁.1, not_le.mpr hy₁.2, ↓reduceIte]
      exact ⟨div_pos (mul_pos hy₁.1 hψ) hsv', (div_lt_one hsv').mpr ((lt_div_iff₀ hψ).mp hy₁.2)⟩
    · simp only [not_le.mpr hy₁.1, not_le.mpr hy₁.2, not_le.mpr hy₂.1, not_le.mpr hy₂.2,
        ↓reduceIte] at heq; exact mul_right_cancel₀ hψ.ne' ((div_left_inj₀ hsv'.ne').mp heq)
    · have hyu : u * sv / ψ₀.1 ∈ Ioo 0 (sv / ψ₀.1) := ⟨div_pos (mul_pos hu.1 hsv') hψ,
        div_lt_div_of_pos_right (mul_lt_of_lt_one_left hsv' hu.2) hψ⟩
      refine ⟨u * sv / ψ₀.1, hyu, ?_⟩
      simp only [not_le.mpr hyu.1, not_le.mpr hyu.2, ↓reduceIte]; field_simp [hψ.ne', hsv'.ne']
  identifiable_param γ ψ_star ψ₀ hae := Subtype.ext <|
    propExp_identifiable_param γ.2 ψ_star.2 ψ₀.2 <| by
      filter_upwards [hae] with sv hsv hpos
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hsv hpos] with y₁ hy₁ hEq
      simpa [hy₁] using hEq

private theorem hasLaw_fst_of_map_prod_eq {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {u s₀ : ℝ × ℝ → ℝ} (hu : Measurable u) (hs₀ : Measurable s₀)
    (hprod : μ.map (fun y ↦ (u y, s₀ y)) = (uniformMeasure 0 1).prod (μ.map s₀)) :
    HasLaw u (uniformMeasure 0 1) μ := by
  refine ⟨hu.aemeasurable, ?_⟩
  have hfst := congrArg (Measure.map Prod.fst) hprod
  have _ : IsProbabilityMeasure (μ.map s₀) :=
    ⟨by rw [Measure.map_apply hs₀ .univ, preimage_univ, measure_univ]⟩
  rwa [Measure.map_map measurable_fst (hu.prodMk hs₀), Measure.map_fst_prod, measure_univ,
    one_smul] at hfst

/-- Joint-law independence equivalence characterization for `replicate1` and `equivClass1`. -/
theorem jointLaw_replicate1_iff_mem_equivClass1 {Γ Ψ : Type*} {dom : Set (ℝ × ℝ)}
    {f : Γ → Ψ → ℝ × ℝ → ℝ} {s : ℝ × ℝ → ℝ} {y₀Inv jac : ℝ → ℝ → ℝ}
    {suppS : Set ℝ} {suppY₁ : ℝ → Set ℝ} {fCond FCond : Ψ → ℝ → ℝ → ℝ}
    (H : IsCoSufficientStat dom f s y₀Inv jac suppS suppY₁ fCond FCond) (ψ₀ : Ψ)
    {g_star : ℝ × ℝ → ℝ} (hg : IsSupportedJointDensity dom g_star) :
    (pairLaw g_star).map (fun y ↦ (replicate1 s FCond ψ₀ y, s y)) =
        (uniformMeasure 0 1).prod ((pairLaw g_star).map s) ↔
      g_star ∈ equivClass1 dom y₀Inv jac suppS suppY₁ fCond ψ₀ := by
  rw [replicate1_def, mem_equivClass1_iff, and_iff_right hg]
  symm; exact condUniform_iff_ae_condDensity hg H.measurable_stat
    H.measurableSet_suppS.nullMeasurableSet (H.measurable_condCDF ψ₀)
    (H.integral_stat_change g_star hg) (H.fCond_nonneg ψ₀) (H.fCond_eq_zero_of_notMem ψ₀)
    (H.condCDF_eq_integral ψ₀) (H.monotone_condCDF ψ₀) (H.preimage_Ioo_eq ψ₀) (H.bijOn_supp ψ₀)

/-- Marginal uniformity of `replicate1` on `equivClass1`. -/
theorem hasLaw_replicate1_of_mem_equivClass1 {Γ Ψ : Type*} {dom : Set (ℝ × ℝ)}
    {f : Γ → Ψ → ℝ × ℝ → ℝ} {s : ℝ × ℝ → ℝ} {y₀Inv jac : ℝ → ℝ → ℝ}
    {suppS : Set ℝ} {suppY₁ : ℝ → Set ℝ} {fCond FCond : Ψ → ℝ → ℝ → ℝ}
    (H : IsCoSufficientStat dom f s y₀Inv jac suppS suppY₁ fCond FCond) (ψ₀ : Ψ)
    {g_star : ℝ × ℝ → ℝ} (hmem : g_star ∈ equivClass1 dom y₀Inv jac suppS suppY₁ fCond ψ₀) :
    HasLaw (replicate1 s FCond ψ₀) (uniformMeasure 0 1) (pairLaw g_star) := by
  rw [mem_equivClass1_iff] at hmem; have hg := hmem.1
  have _ := isProbabilityMeasure_pairLaw ((isSupportedJointDensity_iff dom g_star).mp hg).1
  have hm_rep : Measurable (replicate1 s FCond ψ₀) := by
    rw [replicate1_def]
    exact (H.measurable_condCDF ψ₀).comp (measurable_fst.prodMk H.measurable_stat)
  refine hasLaw_fst_of_map_prod_eq hm_rep H.measurable_stat ?_
  rw [replicate1_def]
  exact (condUniform_iff_ae_condDensity hg H.measurable_stat H.measurableSet_suppS.nullMeasurableSet
    (H.measurable_condCDF ψ₀) (H.integral_stat_change g_star hg) (H.fCond_nonneg ψ₀)
    (H.fCond_eq_zero_of_notMem ψ₀) (H.condCDF_eq_integral ψ₀) (H.monotone_condCDF ψ₀)
    (H.preimage_Ioo_eq ψ₀) (H.bijOn_supp ψ₀)).mp hmem.2

/-- Within `f γ ψ_star`, `(replicate1 s FCond ψ₀, s)` has independent uniform marginal iff
`ψ_star = ψ₀`. -/
theorem jointLaw_replicate1_model_iff {Γ Ψ : Type*} {dom : Set (ℝ × ℝ)}
    {f : Γ → Ψ → ℝ × ℝ → ℝ} {s : ℝ × ℝ → ℝ} {y₀Inv jac : ℝ → ℝ → ℝ}
    {suppS : Set ℝ} {suppY₁ : ℝ → Set ℝ} {fCond FCond : Ψ → ℝ → ℝ → ℝ}
    (H : IsCoSufficientStat dom f s y₀Inv jac suppS suppY₁ fCond FCond)
    (γ : Γ) (ψ_star ψ₀ : Ψ) :
    (pairLaw (f γ ψ_star)).map (fun y ↦ (replicate1 s FCond ψ₀ y, s y)) =
        (uniformMeasure 0 1).prod ((pairLaw (f γ ψ_star)).map s) ↔
      ψ_star = ψ₀ := by
  have hg := H.isSupportedDensity γ ψ_star
  rw [jointLaw_replicate1_iff_mem_equivClass1 H ψ₀ hg, mem_equivClass1_iff, and_iff_right hg]
  constructor
  · intro hae
    let m : ℝ → ℝ := fun sv ↦ ∫ w in suppY₁ sv, f γ ψ_star (w, y₀Inv sv w) * |jac sv w|
    have hg_jd := ((isSupportedJointDensity_iff dom (f γ ψ_star)).mp hg).1
    have hm_nn : ∀ sv, 0 ≤ m sv := fun sv ↦
      integral_nonneg fun w ↦ mul_nonneg (((isJointDensity_iff _).mp hg_jd).2.1 _) (abs_nonneg _)
    have hint1 := H.integral_stat_change (f γ ψ_star) hg (fun _ ↦ 1) measurable_const
      (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    simp only [one_mul] at hint1; rw [((isJointDensity_iff _).mp hg_jd).2.2] at hint1
    have hex : ∃ sv ∈ suppS, 0 < m sv ∧
        ∀ᵐ y₁ ∂(volume.restrict (suppY₁ sv)),
          (f γ ψ_star (y₁, y₀Inv sv y₁) * |jac sv y₁|) / m sv = fCond ψ₀ sv y₁ := by
      by_contra hnone; push Not at hnone
      have hm_ae0 : m =ᵐ[volume.restrict suppS] 0 := by
        filter_upwards [ae_restrict_mem H.measurableSet_suppS, hae] with sv hsv himp
        by_contra hne; have hm_pos := lt_of_le_of_ne (hm_nn sv) (Ne.symm hne)
        exact hnone sv hsv hm_pos (by simpa [m] using himp hm_pos)
      have h0 : ∫ sv in suppS, m sv = 0 := by rw [integral_congr_ae hm_ae0]; simp
      linarith
    rcases hex with ⟨sv, hsv, _, hae_y₁⟩
    have hmeasY₁ : MeasurableSet (suppY₁ sv) := (H.isOpen_suppY₁ sv hsv).1.measurableSet
    have hae_restr : fCond ψ_star sv =ᵐ[volume.restrict (suppY₁ sv)] fCond ψ₀ sv := by
      filter_upwards [ae_restrict_mem hmeasY₁, hae_y₁] with y₁ hy₁ hEq
      rw [← (H.condDensity_eq γ ψ_star sv hsv).2 y₁ hy₁, hEq]
    have hae_vol : fCond ψ_star sv =ᵐ[volume] fCond ψ₀ sv := by
      rw [EventuallyEq, ae_iff] at hae_restr ⊢; rw [Measure.restrict_apply' hmeasY₁] at hae_restr
      have hsub : {x | ¬fCond ψ_star sv x = fCond ψ₀ sv x} ⊆
          {x | ¬fCond ψ_star sv x = fCond ψ₀ sv x} ∩ suppY₁ sv := fun x hx ↦
        ⟨hx, not_not.mp fun hx' ↦ hx ((H.fCond_eq_zero_of_notMem ψ_star sv x hx').trans
          (H.fCond_eq_zero_of_notMem ψ₀ sv x hx').symm)⟩
      exact measure_mono_null hsub hae_restr
    obtain ⟨y₁, hy₁⟩ := (H.isOpen_suppY₁ sv hsv).2
    refine H.injective_param sv hsv y₁ hy₁ ?_
    dsimp only
    rw [H.condCDF_eq_integral ψ_star sv hsv y₁, H.condCDF_eq_integral ψ₀ sv hsv y₁]
    exact integral_congr_ae hae_vol.restrict
  · rintro rfl
    filter_upwards [ae_restrict_mem H.measurableSet_suppS] with sv hsv _
    filter_upwards [ae_restrict_mem (H.isOpen_suppY₁ sv hsv).1.measurableSet] with y₁ hy₁
    exact (H.condDensity_eq γ ψ_star sv hsv).2 y₁ hy₁

/-- Kullback--Leibler divergence characterization of `equivClass1`. -/
theorem mem_equivClass1_iff_klDiv_eq_zero {Γ Ψ : Type*} {dom : Set (ℝ × ℝ)}
    {f : Γ → Ψ → ℝ × ℝ → ℝ} {s : ℝ × ℝ → ℝ} {y₀Inv jac : ℝ → ℝ → ℝ}
    {suppS : Set ℝ} {suppY₁ : ℝ → Set ℝ} {fCond FCond : Ψ → ℝ → ℝ → ℝ}
    (H : IsCoSufficientStat dom f s y₀Inv jac suppS suppY₁ fCond FCond) (ψ₀ : Ψ)
    {g_star : ℝ × ℝ → ℝ} (hg : IsSupportedJointDensity dom g_star) :
    g_star ∈ equivClass1 dom y₀Inv jac suppS suppY₁ fCond ψ₀ ↔
      klDiv ((pairLaw g_star).map (fun y ↦ (replicate1 s FCond ψ₀ y, s y)))
        ((uniformMeasure 0 1).prod ((pairLaw g_star).map s)) = 0 := by
  have _ := isProbabilityMeasure_pairLaw ((isSupportedJointDensity_iff dom g_star).mp hg).1
  have hm_pair : Measurable (fun y ↦ (replicate1 s FCond ψ₀ y, s y)) := by
    rw [replicate1_def]
    exact ((H.measurable_condCDF ψ₀).comp (measurable_fst.prodMk H.measurable_stat)).prodMk
      H.measurable_stat
  have _ : IsProbabilityMeasure ((pairLaw g_star).map (fun y ↦ (replicate1 s FCond ψ₀ y, s y))) :=
    ⟨by rw [Measure.map_apply hm_pair .univ, preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure ((pairLaw g_star).map s) :=
    ⟨by rw [Measure.map_apply H.measurable_stat .univ, preimage_univ, measure_univ]⟩
  rw [klDiv_eq_zero_iff, jointLaw_replicate1_iff_mem_equivClass1 H ψ₀ hg]

/-- Joint-law independence equivalence characterization for `replicate2` and `equivClass2`. -/
theorem jointLaw_replicate2_iff_mem_equivClass2 {Γ Ψ : Type*} {dom : Set (ℝ × ℝ)}
    {f : Γ → Ψ → ℝ × ℝ → ℝ} {s : Ψ → ℝ × ℝ → ℝ} {y₀Inv jac : Ψ → ℝ → ℝ → ℝ}
    {suppS : Ψ → Set ℝ} {suppY₁ : Ψ → ℝ → Set ℝ} {fCond FCond : Ψ → ℝ → ℝ → ℝ}
    (H : IsParamCoSufficientStat dom f s y₀Inv jac suppS suppY₁ fCond FCond) (ψ₀ : Ψ)
    {g_star : ℝ × ℝ → ℝ} (hg : IsSupportedJointDensity dom g_star) :
    (pairLaw g_star).map (fun y ↦ (replicate2 s FCond ψ₀ y, s ψ₀ y)) =
        (uniformMeasure 0 1).prod ((pairLaw g_star).map (s ψ₀)) ↔
      g_star ∈ equivClass2 dom y₀Inv jac suppS suppY₁ fCond ψ₀ := by
  rw [replicate2_def, mem_equivClass2_iff, and_iff_right hg]
  symm; exact condUniform_iff_ae_condDensity hg (H.measurable_stat ψ₀)
    (H.measurableSet_suppS ψ₀).nullMeasurableSet (H.measurable_condCDF ψ₀)
    (H.integral_stat_change ψ₀ g_star hg) (H.fCond_nonneg ψ₀) (H.fCond_eq_zero_of_notMem ψ₀)
    (H.condCDF_eq_integral ψ₀) (H.monotone_condCDF ψ₀) (H.preimage_Ioo_eq ψ₀) (H.bijOn_supp ψ₀)

/-- Marginal uniformity of `replicate2` on `equivClass2`. -/
theorem hasLaw_replicate2_of_mem_equivClass2 {Γ Ψ : Type*} {dom : Set (ℝ × ℝ)}
    {f : Γ → Ψ → ℝ × ℝ → ℝ} {s : Ψ → ℝ × ℝ → ℝ} {y₀Inv jac : Ψ → ℝ → ℝ → ℝ}
    {suppS : Ψ → Set ℝ} {suppY₁ : Ψ → ℝ → Set ℝ} {fCond FCond : Ψ → ℝ → ℝ → ℝ}
    (H : IsParamCoSufficientStat dom f s y₀Inv jac suppS suppY₁ fCond FCond) (ψ₀ : Ψ)
    {g_star : ℝ × ℝ → ℝ} (hmem : g_star ∈ equivClass2 dom y₀Inv jac suppS suppY₁ fCond ψ₀) :
    HasLaw (replicate2 s FCond ψ₀) (uniformMeasure 0 1) (pairLaw g_star) := by
  rw [mem_equivClass2_iff] at hmem; have hg := hmem.1
  have _ := isProbabilityMeasure_pairLaw ((isSupportedJointDensity_iff dom g_star).mp hg).1
  have hm_rep : Measurable (replicate2 s FCond ψ₀) := by
    rw [replicate2_def]
    exact (H.measurable_condCDF ψ₀).comp (measurable_fst.prodMk (H.measurable_stat ψ₀))
  refine hasLaw_fst_of_map_prod_eq hm_rep (H.measurable_stat ψ₀) ?_
  rw [replicate2_def]
  exact (condUniform_iff_ae_condDensity hg (H.measurable_stat ψ₀)
    (H.measurableSet_suppS ψ₀).nullMeasurableSet (H.measurable_condCDF ψ₀)
    (H.integral_stat_change ψ₀ g_star hg) (H.fCond_nonneg ψ₀) (H.fCond_eq_zero_of_notMem ψ₀)
    (H.condCDF_eq_integral ψ₀) (H.monotone_condCDF ψ₀) (H.preimage_Ioo_eq ψ₀)
    (H.bijOn_supp ψ₀)).mp hmem.2

/-- Within `f γ ψ_star`, `(replicate2 s FCond ψ₀, s ψ₀)` has independent uniform marginal iff
`ψ_star = ψ₀`. -/
theorem jointLaw_replicate2_model_iff {Γ Ψ : Type*} {dom : Set (ℝ × ℝ)}
    {f : Γ → Ψ → ℝ × ℝ → ℝ} {s : Ψ → ℝ × ℝ → ℝ} {y₀Inv jac : Ψ → ℝ → ℝ → ℝ}
    {suppS : Ψ → Set ℝ} {suppY₁ : Ψ → ℝ → Set ℝ} {fCond FCond : Ψ → ℝ → ℝ → ℝ}
    (H : IsParamCoSufficientStat dom f s y₀Inv jac suppS suppY₁ fCond FCond)
    (γ : Γ) (ψ_star ψ₀ : Ψ) :
    (pairLaw (f γ ψ_star)).map (fun y ↦ (replicate2 s FCond ψ₀ y, s ψ₀ y)) =
        (uniformMeasure 0 1).prod ((pairLaw (f γ ψ_star)).map (s ψ₀)) ↔
      ψ_star = ψ₀ := by
  have hg := H.isSupportedDensity γ ψ_star
  rw [jointLaw_replicate2_iff_mem_equivClass2 H ψ₀ hg, mem_equivClass2_iff, and_iff_right hg]
  refine ⟨H.identifiable_param γ ψ_star ψ₀, ?_⟩
  rintro rfl
  filter_upwards [ae_restrict_mem (H.measurableSet_suppS ψ_star)] with sv hsv _
  have hmeasY₁ : MeasurableSet (suppY₁ ψ_star sv) := by
    rw [← H.preimage_Ioo_eq ψ_star sv hsv]
    exact ((H.measurable_condCDF ψ_star).comp (measurable_id.prodMk measurable_const))
      measurableSet_Ioo
  filter_upwards [ae_restrict_mem hmeasY₁] with y₁ hy₁
  exact (H.condDensity_diag γ ψ_star sv hsv).2 y₁ hy₁

/-- Kullback--Leibler divergence characterization of `equivClass2`. -/
theorem mem_equivClass2_iff_klDiv_eq_zero {Γ Ψ : Type*} {dom : Set (ℝ × ℝ)}
    {f : Γ → Ψ → ℝ × ℝ → ℝ} {s : Ψ → ℝ × ℝ → ℝ} {y₀Inv jac : Ψ → ℝ → ℝ → ℝ}
    {suppS : Ψ → Set ℝ} {suppY₁ : Ψ → ℝ → Set ℝ} {fCond FCond : Ψ → ℝ → ℝ → ℝ}
    (H : IsParamCoSufficientStat dom f s y₀Inv jac suppS suppY₁ fCond FCond) (ψ₀ : Ψ)
    {g_star : ℝ × ℝ → ℝ} (hg : IsSupportedJointDensity dom g_star) :
    g_star ∈ equivClass2 dom y₀Inv jac suppS suppY₁ fCond ψ₀ ↔
      klDiv ((pairLaw g_star).map (fun y ↦ (replicate2 s FCond ψ₀ y, s ψ₀ y)))
        ((uniformMeasure 0 1).prod ((pairLaw g_star).map (s ψ₀))) = 0 := by
  have _ := isProbabilityMeasure_pairLaw ((isSupportedJointDensity_iff dom g_star).mp hg).1
  have hm_pair : Measurable (fun y ↦ (replicate2 s FCond ψ₀ y, s ψ₀ y)) := by
    rw [replicate2_def]
    exact ((H.measurable_condCDF ψ₀).comp (measurable_fst.prodMk (H.measurable_stat ψ₀))).prodMk
      (H.measurable_stat ψ₀)
  have _ : IsProbabilityMeasure
      ((pairLaw g_star).map (fun y ↦ (replicate2 s FCond ψ₀ y, s ψ₀ y))) :=
    ⟨by rw [Measure.map_apply hm_pair .univ, preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure ((pairLaw g_star).map (s ψ₀)) :=
    ⟨by rw [Measure.map_apply (H.measurable_stat ψ₀) .univ, preimage_univ, measure_univ]⟩
  rw [klDiv_eq_zero_iff, jointLaw_replicate2_iff_mem_equivClass2 H ψ₀ hg]

/-- Uniformity characterization `HasLaw (additiveExpReplicate Δ₀) (uniformMeasure 0 1) ... ↔
Δ₀ = Δ*`. -/
theorem hasLaw_additiveExpReplicate_iff {γ Δ_star Δ₀ : ℝ} (hγ : 0 < γ) (hγΔ : 0 < γ + Δ_star) :
    HasLaw (additiveExpReplicate Δ₀) (uniformMeasure 0 1) (additiveExpPairMeasure γ Δ_star) ↔
      Δ₀ = Δ_star := by
  have htrue : HasLaw (additiveExpReplicate Δ_star) (uniformMeasure 0 1)
      (additiveExpPairMeasure γ Δ_star) := by
    set c : ℝ := max 0 (-Δ_star)
    let H := isCoSufficientStat_additiveExp (c := c) (le_max_left 0 (-Δ_star))
    let γ' : {g : ℝ // c < g} := ⟨γ, max_lt hγ (by linarith)⟩
    let Δ' : {d : ℝ // -c ≤ d} := ⟨Δ_star, by linarith [le_max_right 0 (-Δ_star)]⟩
    have hmem : additiveExpPairDensity γ Δ_star ∈
        equivClass1 (Ioi 0 ×ˢ Ioi 0) (fun sv y₁ ↦ sv - y₁) (fun _ _ ↦ -1) (Ioi 0)
          (fun sv ↦ Ioo 0 sv)
          (fun (ψ : {d : ℝ // -c ≤ d}) sv y₁ ↦ additiveExpCondPDF ψ.1 sv y₁) Δ' := by
      rw [mem_equivClass1_iff]; refine ⟨H.isSupportedDensity γ' Δ', ?_⟩
      filter_upwards [ae_restrict_mem H.measurableSet_suppS] with sv hsv _
      filter_upwards [ae_restrict_mem (H.isOpen_suppY₁ sv hsv).1.measurableSet] with y₁ hy₁
      exact (H.condDensity_eq γ' Δ' sv hsv).2 y₁ hy₁
    have hlaw := hasLaw_replicate1_of_mem_equivClass1 H Δ' hmem
    rw [pairLaw_additiveExpPairDensity hγ hγΔ] at hlaw
    convert hlaw using 1; ext y; simp [additiveExpReplicate_apply, replicate1_apply, Δ']
  refine ⟨fun hhl ↦ ?_, fun h ↦ h ▸ htrue⟩
  let μ := additiveExpPairMeasure γ Δ_star
  have _ : IsProbabilityMeasure μ := by
    rw [show μ = pairLaw (additiveExpPairDensity γ Δ_star) from
      (pairLaw_additiveExpPairDensity hγ hγΔ).symm]
    exact isProbabilityMeasure_pairLaw ((isSupportedJointDensity_iff _ _).mp
      (isSupportedJointDensity_additiveExpPairDensity hγ hγΔ)).1
  have hid_int : Integrable (id : ℝ → ℝ) (uniformMeasure 0 1) := by
    rw [uniformMeasure_zero_one_eq_restrict_Icc]; exact continuous_id.continuousOn.integrableOn_Icc
  have hint_of : ∀ {Δ}, HasLaw (additiveExpReplicate Δ) (uniformMeasure 0 1) μ →
      Integrable (additiveExpReplicate Δ) μ := fun h ↦
    (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable h.aemeasurable).mp
      (by rwa [h.map_eq])
  have hint_eq : ∀ {Δ}, HasLaw (additiveExpReplicate Δ) (uniformMeasure 0 1) μ →
      ∫ y, additiveExpReplicate Δ y ∂μ = ∫ u, u ∂(uniformMeasure 0 1) := fun h ↦ by
    simpa [h.map_eq] using
      (integral_map h.aemeasurable stronglyMeasurable_id.aestronglyMeasurable).symm
  have hae_pos : ∀ᵐ y ∂μ, y ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    change ∀ᵐ y ∂(additiveExpPairMeasure γ Δ_star), y ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
    rw [additiveExpPairMeasure_def]
    exact ae_mem_prod_Ioi_gammaMeasure (a := 1) (r := γ + Δ_star) (b := 1) (s := γ)
  have hcontra : ∀ {a b : ℝ}, a < b → HasLaw (additiveExpReplicate a) (uniformMeasure 0 1) μ →
      HasLaw (additiveExpReplicate b) (uniformMeasure 0 1) μ → False := fun {a b} hab ha hb ↦ by
    have hdiff0 : ∫ y, (additiveExpReplicate b - additiveExpReplicate a) y ∂μ = 0 := by
      change (∫ y, additiveExpReplicate b y - additiveExpReplicate a y ∂μ) = 0
      rw [integral_sub (hint_of hb) (hint_of ha), hint_eq hb, hint_eq ha, sub_self]
    have hpos_ae : ∀ᵐ y ∂μ, (0 : ℝ) < (additiveExpReplicate b - additiveExpReplicate a) y := by
      filter_upwards [hae_pos] with y hy
      rw [Pi.sub_apply, sub_pos, additiveExpReplicate_apply, additiveExpReplicate_apply]
      exact strictMono_param_additiveExpCondCDF (add_pos hy.1 hy.2)
        ⟨hy.1, lt_add_of_pos_right y.1 hy.2⟩ hab
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (hpos_ae.mono fun _ h ↦ h.le)
      ((hint_of hb).sub (hint_of ha))).mp hdiff0
    obtain ⟨_, hy⟩ := (hpos_ae.and hae0).exists; simp only [Pi.zero_apply] at hy; linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  exacts [hcontra hlt hhl htrue, hcontra hgt htrue hhl]

/-! ### Section 6.1 Corollary (repaired joint-law form) for Structures 1 and 2 -/

/-- Repaired joint-law Section 6.1 Corollary (`inducedRepl20261115.tex:587-589`) for Structure 1
(`IsCoSufficientStat`): whereas marginal uniformity alone fails to characterize `equivClass1`
(`PairCounterexamples`), joint independence with `s` and uniform marginal holds across all
`j : Fin m` if and only if `g_star j ∈ equivClass1 dom y₀Inv jac suppS suppY₁ fCond ψ₀` for every
`j`. -/
theorem forall_jointLaw_replicate1_iff_forall_mem_equivClass1 {Γ Ψ : Type*} {dom : Set (ℝ × ℝ)}
    {f : Γ → Ψ → ℝ × ℝ → ℝ} {s : ℝ × ℝ → ℝ} {y₀Inv jac : ℝ → ℝ → ℝ}
    {suppS : Set ℝ} {suppY₁ : ℝ → Set ℝ} {fCond FCond : Ψ → ℝ → ℝ → ℝ}
    (H : IsCoSufficientStat dom f s y₀Inv jac suppS suppY₁ fCond FCond) {m : ℕ}
    {g_star : Fin m → ℝ × ℝ → ℝ} (hg : ∀ j, IsSupportedJointDensity dom (g_star j)) (ψ₀ : Ψ) :
    (∀ j, (pairLaw (g_star j)).map (fun y ↦ (replicate1 s FCond ψ₀ y, s y)) =
        (uniformMeasure 0 1).prod ((pairLaw (g_star j)).map s)) ↔
      (∀ j, g_star j ∈ equivClass1 dom y₀Inv jac suppS suppY₁ fCond ψ₀) :=
  forall_congr' fun j ↦ jointLaw_replicate1_iff_mem_equivClass1 H ψ₀ (hg j)

/-- Contrapositive of the repaired joint-law Section 6.1 Corollary
(`inducedRepl20261115.tex:587-589`) for Structure 1 (`IsCoSufficientStat`): if some pair
`g_star j` lies outside `equivClass1 dom y₀Inv jac suppS suppY₁ fCond ψ₀`, then `(U_j, s)`
cannot be jointly independent with `U_j ~ U(0, 1)` across all pairs. -/
theorem not_forall_jointLaw_replicate1_of_exists_notMem {Γ Ψ : Type*} {dom : Set (ℝ × ℝ)}
    {f : Γ → Ψ → ℝ × ℝ → ℝ} {s : ℝ × ℝ → ℝ} {y₀Inv jac : ℝ → ℝ → ℝ}
    {suppS : Set ℝ} {suppY₁ : ℝ → Set ℝ} {fCond FCond : Ψ → ℝ → ℝ → ℝ}
    (H : IsCoSufficientStat dom f s y₀Inv jac suppS suppY₁ fCond FCond) {m : ℕ}
    {g_star : Fin m → ℝ × ℝ → ℝ} (hg : ∀ j, IsSupportedJointDensity dom (g_star j)) (ψ₀ : Ψ)
    (hex : ∃ j, g_star j ∉ equivClass1 dom y₀Inv jac suppS suppY₁ fCond ψ₀) :
    ¬ ∀ j, (pairLaw (g_star j)).map (fun y ↦ (replicate1 s FCond ψ₀ y, s y)) =
        (uniformMeasure 0 1).prod ((pairLaw (g_star j)).map s) := by
  intro h
  obtain ⟨j, hj⟩ := hex
  exact hj ((forall_jointLaw_replicate1_iff_forall_mem_equivClass1 H hg ψ₀).mp h j)

/-- Repaired joint-law Section 6.1 Corollary (`inducedRepl20261115.tex:587-589`) for Structure 2
(`IsParamCoSufficientStat`): joint independence `(replicate2 s FCond ψ₀, s ψ₀)` with uniform
marginal holds across all `j : Fin m` if and only if
`g_star j ∈ equivClass2 dom y₀Inv jac suppS suppY₁ fCond ψ₀` for every `j`. -/
theorem forall_jointLaw_replicate2_iff_forall_mem_equivClass2 {Γ Ψ : Type*} {dom : Set (ℝ × ℝ)}
    {f : Γ → Ψ → ℝ × ℝ → ℝ} {s : Ψ → ℝ × ℝ → ℝ} {y₀Inv jac : Ψ → ℝ → ℝ → ℝ}
    {suppS : Ψ → Set ℝ} {suppY₁ : Ψ → ℝ → Set ℝ} {fCond FCond : Ψ → ℝ → ℝ → ℝ}
    (H : IsParamCoSufficientStat dom f s y₀Inv jac suppS suppY₁ fCond FCond) {m : ℕ}
    {g_star : Fin m → ℝ × ℝ → ℝ} (hg : ∀ j, IsSupportedJointDensity dom (g_star j)) (ψ₀ : Ψ) :
    (∀ j, (pairLaw (g_star j)).map (fun y ↦ (replicate2 s FCond ψ₀ y, s ψ₀ y)) =
        (uniformMeasure 0 1).prod ((pairLaw (g_star j)).map (s ψ₀))) ↔
      (∀ j, g_star j ∈ equivClass2 dom y₀Inv jac suppS suppY₁ fCond ψ₀) :=
  forall_congr' fun j ↦ jointLaw_replicate2_iff_mem_equivClass2 H ψ₀ (hg j)

/-- Contrapositive of the repaired joint-law Section 6.1 Corollary
(`inducedRepl20261115.tex:587-589`) for Structure 2 (`IsParamCoSufficientStat`): if some pair
`g_star j` lies outside `equivClass2 dom y₀Inv jac suppS suppY₁ fCond ψ₀`, then
`(replicate2 s FCond ψ₀, s ψ₀)` cannot be jointly independent with `U_j ~ U(0, 1)` across all
pairs. -/
theorem not_forall_jointLaw_replicate2_of_exists_notMem {Γ Ψ : Type*} {dom : Set (ℝ × ℝ)}
    {f : Γ → Ψ → ℝ × ℝ → ℝ} {s : Ψ → ℝ × ℝ → ℝ} {y₀Inv jac : Ψ → ℝ → ℝ → ℝ}
    {suppS : Ψ → Set ℝ} {suppY₁ : Ψ → ℝ → Set ℝ} {fCond FCond : Ψ → ℝ → ℝ → ℝ}
    (H : IsParamCoSufficientStat dom f s y₀Inv jac suppS suppY₁ fCond FCond) {m : ℕ}
    {g_star : Fin m → ℝ × ℝ → ℝ} (hg : ∀ j, IsSupportedJointDensity dom (g_star j)) (ψ₀ : Ψ)
    (hex : ∃ j, g_star j ∉ equivClass2 dom y₀Inv jac suppS suppY₁ fCond ψ₀) :
    ¬ ∀ j, (pairLaw (g_star j)).map (fun y ↦ (replicate2 s FCond ψ₀ y, s ψ₀ y)) =
        (uniformMeasure 0 1).prod ((pairLaw (g_star j)).map (s ψ₀)) := by
  intro h
  obtain ⟨j, hj⟩ := hex
  exact hj ((forall_jointLaw_replicate2_iff_forall_mem_equivClass2 H hg ψ₀).mp h j)

end Papers.arxiv_2603_27718
