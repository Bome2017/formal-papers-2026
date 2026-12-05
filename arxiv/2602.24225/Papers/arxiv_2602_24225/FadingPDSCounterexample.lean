module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Weighted Unequal Error
   Protection over a Rayleigh Fading Channel", arXiv:2602.24225 (v2),
   https://arxiv.org/abs/2602.24225v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24225.FadingPDSSIC

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Genuine-Carrier Counterexample to Theorem 1 under Unscaled SIC

This module formalizes the genuine-carrier counterexample refuting Theorem 1
(`\label{PDSfiniteblocklengthbound}`, `main.tex:737`) under the literal unscaled SIC subtraction
formula (`main.tex:546`), `pdsOperationalObj_unscaled_lt_sSup_pdsFiniteObj_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2602.24225v2`):
  - Section I (line 546): literal unscaled SIC subtraction omitting channel fade $H_0$.
  - Section III (`\label{PDS_results}`, lines 734--769): Theorem 1.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_24225

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

section UnscaledCounterexample

private lemma awgn1_converse_bound (m : ℕ) (c : ℂ) {σW R₀ : ℝ}
    (hσ : 0 < σW) (hR₀ : 0 < R₀) (hc : ‖c‖ ^ 2 ≤ 2 * σW)
    (g : (Fin (2 ^ m) → Fin 1 → ℂ) → (Fin 1 → ℂ) → Fin (2 ^ m))
    (hg : Measurable (Function.uncurry g)) :
    let μP : Measure ((Fin (2 ^ m) → Fin 1 → ℂ) × (Fin 1 → ℂ)) :=
      (Measure.pi fun _ : Fin (2 ^ m) ↦ awgnInputMeasure 1 1).prod (awgnInputMeasure 1 σW)
    ((unifMsgMeasure m).prod μP).real
      {bcw : Fin (2 ^ m) × ((Fin (2 ^ m) → Fin 1 → ℂ) × (Fin 1 → ℂ)) |
        g bcw.2.1 (c • bcw.2.1 bcw.1 + bcw.2.2) = bcw.1} ≤
      4 * R₀ ^ 2 / (Real.pi * ((2 ^ m : ℕ) : ℝ) * σW) + 3 * σW / R₀ ^ 2 := by
  intro μP
  let M : ℕ := 2 ^ m
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let μC : Measure (Fin M → Fin 1 → ℂ) := Measure.pi fun _ : Fin M ↦ awgnInputMeasure 1 1
  let μW : Measure (Fin 1 → ℂ) := awgnInputMeasure 1 σW
  let μB : Measure (Fin M) := unifMsgMeasure m
  have : IsProbabilityMeasure μC := by dsimp [μC]; infer_instance
  have : IsProbabilityMeasure μW := by dsimp [μW]; infer_instance
  have : IsProbabilityMeasure μB := by dsimp [μB]; infer_instance
  have : IsProbabilityMeasure μP := by
    change IsProbabilityMeasure
      ((Measure.pi fun _ : Fin (2 ^ m) ↦ awgnInputMeasure 1 1).prod (awgnInputMeasure 1 σW))
    infer_instance
  let Box : Set (Fin 1 → ℂ) := {y : Fin 1 → ℂ | |(y 0).re| ≤ R₀ ∧ |(y 0).im| ≤ R₀}
  have hBox_meas : MeasurableSet Box :=
    (measurableSet_le (continuous_abs.measurable.comp
      (Complex.continuous_re.measurable.comp (measurable_pi_apply 0))) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp
        (Complex.continuous_im.measurable.comp (measurable_pi_apply 0))) measurable_const)
  have hvol_Box : (volume : Measure (Fin 1 → ℂ)).real Box = 4 * R₀ ^ 2 := by
    let e0 := (MeasurableEquiv.funUnique (Fin 1) ℂ).trans Complex.measurableEquivRealProd
    have hmp : MeasurePreserving e0 (volume : Measure (Fin 1 → ℂ)) (volume : Measure (ℝ × ℝ)) :=
      Complex.volume_preserving_equiv_real_prod.comp
        (measurePreserving_funUnique (volume : Measure ℂ) (Fin 1))
    have hpre : Box = e0 ⁻¹' (Icc (-R₀) R₀ ×ˢ Icc (-R₀) R₀) := by
      ext y; simp [Box, e0, abs_le, Complex.measurableEquivRealProd_apply]; tauto
    rw [hpre, hmp.measureReal_preimage
      ((measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet),
      Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hdec_in : ∀ (b : Fin M) (C : Fin M → Fin 1 → ℂ),
      μW.real {w : Fin 1 → ℂ | c • C b + w ∈ Box ∧ g C (c • C b + w) = b} ≤
        (Real.pi * σW)⁻¹ *
          (volume : Measure (Fin 1 → ℂ)).real {y : Fin 1 → ℂ | y ∈ Box ∧ g C y = b} := by
    intro b C
    let D : Set (Fin 1 → ℂ) := {y : Fin 1 → ℂ | y ∈ Box ∧ g C y = b}
    have hgC : Measurable (g C) := by
      change Measurable (Function.uncurry g ∘ fun y : Fin 1 → ℂ ↦ (C, y))
      exact hg.comp (measurable_const.prodMk measurable_id)
    have hD_meas : MeasurableSet D := hBox_meas.inter ((measurableSet_singleton b).preimage hgC)
    have hpre_D : {w : Fin 1 → ℂ | c • C b + w ∈ Box ∧ g C (c • C b + w) = b} =
        (fun w ↦ c • C b + w) ⁻¹' D := rfl
    rw [hpre_D]
    have hW_dens : μW = (volume : Measure (Fin 1 → ℂ)).withDensity fun w ↦
        ENNReal.ofReal (Real.exp (-‖w 0‖ ^ 2 / σW) / (Real.pi * σW)) := by
      rw [show μW = awgnInputMeasure 1 σW from rfl, awgnInputMeasure_def]
      have hpd : ((σW : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosDef := by
        rw [show (σW : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
          σW • (1 : Matrix (Fin 1) (Fin 1) ℂ) by ext i j; simp [Complex.real_smul]]
        exact Matrix.PosDef.one.smul hσ
      rw [properComplexGaussianMeasure_eq_withDensity 0 hpd, properComplexGaussianPDF_eq_ofReal]
      congr 1; ext w
      rw [properComplexGaussianPDFReal_smul_one 0 w hσ]
      simp
    have h_meas_pre : MeasurableSet ((fun w : Fin 1 → ℂ ↦ c • C b + w) ⁻¹' D) :=
      hD_meas.preimage (measurable_const_add _)
    rw [hW_dens, Measure.real, withDensity_apply _ h_meas_pre]
    have hle_lint : (∫⁻ w in (fun w : Fin 1 → ℂ ↦ c • C b + w) ⁻¹' D,
        ENNReal.ofReal (Real.exp (-‖w 0‖ ^ 2 / σW) / (Real.pi * σW)) ∂volume) ≤
        ∫⁻ _w in (fun w : Fin 1 → ℂ ↦ c • C b + w) ⁻¹' D,
          ENNReal.ofReal ((Real.pi * σW)⁻¹) ∂volume := by
      refine setLIntegral_mono' h_meas_pre fun w _ ↦ ENNReal.ofReal_le_ofReal ?_
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (mul_pos Real.pi_pos hσ).le)
        (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hσ.le))
    have h_shift : (volume : Measure (Fin 1 → ℂ)) ((fun w : Fin 1 → ℂ ↦ c • C b + w) ⁻¹' D) =
        (volume : Measure (Fin 1 → ℂ)) D := by
      rw [← Measure.map_apply (measurable_const_add _) hD_meas, map_add_left_eq_self]
    refine (ENNReal.toReal_mono (by
      rw [setLIntegral_const, h_shift]
      have hD_fin : (volume : Measure (Fin 1 → ℂ)) D < ⊤ := by
        refine (measure_mono (show D ⊆ Box from fun y hy ↦ hy.1)).trans_lt ?_
        have hvol_top : (volume : Measure (Fin 1 → ℂ)) Box < ⊤ := by
          have : (volume : Measure (Fin 1 → ℂ)).real Box = 4 * R₀ ^ 2 := hvol_Box
          by_contra htop; rw [not_lt, top_le_iff] at htop; simp [Measure.real, htop] at this
          linarith [sq_pos_of_pos hR₀]
        exact hvol_top
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD_fin).ne) hle_lint).trans_eq ?_
    rw [setLIntegral_const, h_shift, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (inv_nonneg.mpr (mul_pos Real.pi_pos hσ).le), Measure.real]
  have hC_in : ∀ C : Fin M → Fin 1 → ℂ,
      (∑ b : Fin M, μW.real {w : Fin 1 → ℂ | c • C b + w ∈ Box ∧ g C (c • C b + w) = b}) ≤
        4 * R₀ ^ 2 / (Real.pi * σW) := fun C ↦ by
    have hsum_disj : ∑ b : Fin M,
        (volume : Measure (Fin 1 → ℂ)).real {y : Fin 1 → ℂ | y ∈ Box ∧ g C y = b} ≤
        (volume : Measure (Fin 1 → ℂ)).real Box := by
      have hgC : Measurable (g C) := by
        change Measurable (Function.uncurry g ∘ fun y : Fin 1 → ℂ ↦ (C, y))
        exact hg.comp (measurable_const.prodMk measurable_id)
      have hmeas_b : ∀ b : Fin M,
          MeasurableSet {y : Fin 1 → ℂ | y ∈ Box ∧ g C y = b} := fun b ↦
        hBox_meas.inter ((measurableSet_singleton b).preimage hgC)
      have hdisj : Pairwise (Function.onFun Disjoint
          fun b : Fin M ↦ {y : Fin 1 → ℂ | y ∈ Box ∧ g C y = b}) := by
        intro b₁ b₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro y hy₁ hy₂
        exact hne (hy₁.2.symm.trans hy₂.2)
      have hvol_Box_ne : (volume : Measure (Fin 1 → ℂ)) Box ≠ ⊤ := by
        by_contra htop; have := hvol_Box; simp [Measure.real, htop] at this
        linarith [sq_pos_of_pos hR₀]
      have hsub_u : (⋃ b ∈ (Finset.univ : Finset (Fin M)),
          {y : Fin 1 → ℂ | y ∈ Box ∧ g C y = b}) ⊆ Box :=
        Set.iUnion₂_subset fun _ _ _ hy ↦ hy.1
      have h_fin_b : ∀ b : Fin M, (volume : Measure (Fin 1 → ℂ))
          {y : Fin 1 → ℂ | y ∈ Box ∧ g C y = b} ≠ ⊤ := fun b ↦
        ((measure_mono (show {y : Fin 1 → ℂ | y ∈ Box ∧ g C y = b} ⊆ Box from
          fun _ hy ↦ hy.1)).trans_lt hvol_Box_ne.lt_top).ne
      rw [← measureReal_biUnion_finset (fun b _ b' _ h ↦ hdisj h) (fun b _ ↦ hmeas_b b)
        (fun b _ ↦ h_fin_b b)]
      exact measureReal_mono hsub_u hvol_Box_ne
    calc ∑ b : Fin M, μW.real {w : Fin 1 → ℂ | c • C b + w ∈ Box ∧ g C (c • C b + w) = b}
        ≤ ∑ b : Fin M, (Real.pi * σW)⁻¹ *
            (volume : Measure (Fin 1 → ℂ)).real {y : Fin 1 → ℂ | y ∈ Box ∧ g C y = b} :=
          Finset.sum_le_sum fun b _ ↦ hdec_in b C
      _ = (Real.pi * σW)⁻¹ * ∑ b : Fin M,
            (volume : Measure (Fin 1 → ℂ)).real {y : Fin 1 → ℂ | y ∈ Box ∧ g C y = b} := by
          rw [← Finset.mul_sum]
      _ ≤ (Real.pi * σW)⁻¹ * (volume : Measure (Fin 1 → ℂ)).real Box :=
          mul_le_mul_of_nonneg_left hsum_disj (inv_nonneg.mpr (mul_pos Real.pi_pos hσ).le)
      _ = 4 * R₀ ^ 2 / (Real.pi * σW) := by rw [hvol_Box, inv_mul_eq_div]
  have hout_b : ∀ b : Fin M, μP.real {cw : (Fin M → Fin 1 → ℂ) × (Fin 1 → ℂ) |
      c • cw.1 b + cw.2 ∉ Box} ≤ 3 * σW / R₀ ^ 2 := by
    intro b
    let Smap : (Fin M → Fin 1 → ℂ) × (Fin 1 → ℂ) → Fin 1 → ℂ := fun cw ↦ c • cw.1 b + cw.2
    have hm_Smap : Measurable Smap :=
      ((measurable_const_smul c).comp ((measurable_pi_apply b).comp measurable_fst)).add
        measurable_snd
    have hlaw_S : μP.map Smap = awgnInputMeasure 1 (‖c‖ ^ 2 + σW) := by
      let f1 : (Fin M → Fin 1 → ℂ) × (Fin 1 → ℂ) → (Fin 1 → ℂ) × (Fin 1 → ℂ) :=
        fun cw ↦ (c • cw.1 b, cw.2)
      have hm_f1 : Measurable f1 :=
        ((measurable_const_smul c).comp ((measurable_pi_apply b).comp measurable_fst)).prodMk
          measurable_snd
      have hcomp_S : Smap = (fun xz : (Fin 1 → ℂ) × (Fin 1 → ℂ) ↦ xz.1 + xz.2) ∘ f1 := rfl
      have hf1_law : μP.map f1 = (awgnInputMeasure 1 (‖c‖ ^ 2)).prod (awgnInputMeasure 1 σW) := by
        let g1 : (Fin M → Fin 1 → ℂ) → Fin 1 → ℂ := fun C ↦ c • C b
        have hm_g1 : Measurable g1 := (measurable_const_smul c).comp (measurable_pi_apply b)
        have hg1_law : μC.map g1 = awgnInputMeasure 1 (‖c‖ ^ 2) := by
          have hmp := measurePreserving_eval (fun _ : Fin M ↦ awgnInputMeasure 1 1) b
          rw [show g1 = (c • ·) ∘ Function.eval b from rfl,
            ← Measure.map_map (measurable_const_smul c) hmp.measurable, hmp.map_eq,
            map_smul_awgnInputMeasure 1 zero_le_one c, mul_one]
        dsimp only [μP]
        rw [show f1 = Prod.map g1 id from rfl,
          ← Measure.map_prod_map _ _ hm_g1 measurable_id, Measure.map_id, hg1_law]
      rw [hcomp_S, ← Measure.map_map (by fun_prop) hm_f1, hf1_law,
        map_add_awgnInputMeasure 1 (sq_nonneg _) hσ]
    have hmarkov_S : (awgnInputMeasure 1 (‖c‖ ^ 2 + σW)).real Boxᶜ ≤
        (‖c‖ ^ 2 + σW) / R₀ ^ 2 := by
      have hσ_tot_nn : 0 ≤ ‖c‖ ^ 2 + σW := by positivity
      have hmat_eq : (((‖c‖ ^ 2 + σW : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
          (‖c‖ ^ 2 + σW) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        ext i j; simp [Complex.real_smul]
      have hpsd : ((‖c‖ ^ 2 + σW) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef :=
        Matrix.PosSemidef.one.smul hσ_tot_nn
      have hint_nsq : Integrable (fun y : Fin 1 → ℂ ↦ ‖y 0‖ ^ 2)
          (awgnInputMeasure 1 (‖c‖ ^ 2 + σW)) := by
        rw [awgnInputMeasure_def, hmat_eq]
        simpa using integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0
          ((‖c‖ ^ 2 + σW) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0
      have hval_nsq : (∫ y : Fin 1 → ℂ, ‖y 0‖ ^ 2 ∂awgnInputMeasure 1 (‖c‖ ^ 2 + σW)) =
          ‖c‖ ^ 2 + σW := by
        rw [awgnInputMeasure_def, hmat_eq]
        simpa [Complex.real_smul, ← Complex.ofReal_pow, Complex.ofReal_re] using
          integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hpsd 0
      have hR_le_nsq : ∀ y ∈ Boxᶜ, R₀ ^ 2 ≤ ‖y 0‖ ^ 2 := by
        intro y hy
        simp only [mem_compl_iff, Box, Set.mem_ofPred_eq, not_and, not_le] at hy
        have hsq_sum : (y 0).re ^ 2 + (y 0).im ^ 2 = ‖y 0‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        by_cases hre : |(y 0).re| ≤ R₀
        · have him := hy hre
          have h1 : R₀ ^ 2 ≤ (y 0).im ^ 2 := by
            rw [← sq_abs (y 0).im]; exact sq_le_sq' (by linarith [abs_nonneg (y 0).im]) him.le
          nlinarith [sq_nonneg (y 0).re]
        · have hre' : R₀ < |(y 0).re| := lt_of_not_ge hre
          have h1 : R₀ ^ 2 ≤ (y 0).re ^ 2 := by
            rw [← sq_abs (y 0).re]; exact sq_le_sq' (by linarith [abs_nonneg (y 0).re]) hre'.le
          nlinarith [sq_nonneg (y 0).im]
      have hmul := calc R₀ ^ 2 * (awgnInputMeasure 1 (‖c‖ ^ 2 + σW)).real Boxᶜ
          = (awgnInputMeasure 1 (‖c‖ ^ 2 + σW)).real Boxᶜ * R₀ ^ 2 := mul_comm _ _
        _ = ∫ _y in Boxᶜ, R₀ ^ 2 ∂awgnInputMeasure 1 (‖c‖ ^ 2 + σW) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ y in Boxᶜ, ‖y 0‖ ^ 2 ∂awgnInputMeasure 1 (‖c‖ ^ 2 + σW) :=
            setIntegral_mono_on (integrable_const _).integrableOn hint_nsq.integrableOn
              hBox_meas.compl hR_le_nsq
        _ ≤ ∫ y, ‖y 0‖ ^ 2 ∂awgnInputMeasure 1 (‖c‖ ^ 2 + σW) :=
            setIntegral_le_integral hint_nsq (ae_of_all _ fun _ ↦ sq_nonneg _)
        _ = ‖c‖ ^ 2 + σW := hval_nsq
      exact (le_div_iff₀' (sq_pos_of_pos hR₀)).mpr hmul
    rw [show {cw : (Fin M → Fin 1 → ℂ) × (Fin 1 → ℂ) | c • cw.1 b + cw.2 ∉ Box} =
        Smap ⁻¹' Boxᶜ from rfl,
      show μP.real (Smap ⁻¹' Boxᶜ) = (μP.map Smap).real Boxᶜ by
        simp [Measure.real, Measure.map_apply hm_Smap hBox_meas.compl], hlaw_S]
    exact hmarkov_S.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  let E : Set (Fin M × ((Fin M → Fin 1 → ℂ) × (Fin 1 → ℂ))) :=
    {bcw | g bcw.2.1 (c • bcw.2.1 bcw.1 + bcw.2.2) = bcw.1}
  let EIn : Set (Fin M × ((Fin M → Fin 1 → ℂ) × (Fin 1 → ℂ))) :=
    {bcw | c • bcw.2.1 bcw.1 + bcw.2.2 ∈ Box ∧ g bcw.2.1 (c • bcw.2.1 bcw.1 + bcw.2.2) = bcw.1}
  let EOut : Set (Fin M × ((Fin M → Fin 1 → ℂ) × (Fin 1 → ℂ))) :=
    {bcw | c • bcw.2.1 bcw.1 + bcw.2.2 ∉ Box}
  have hY_meas : Measurable fun bcw : Fin M × ((Fin M → Fin 1 → ℂ) × (Fin 1 → ℂ)) ↦
      c • bcw.2.1 bcw.1 + bcw.2.2 := by
    have hev : Measurable fun bcw : Fin M × ((Fin M → Fin 1 → ℂ) × (Fin 1 → ℂ)) ↦
        bcw.2.1 bcw.1 :=
      measurable_eval_code (f := fun bcw : Fin M × ((Fin M → Fin 1 → ℂ) × (Fin 1 → ℂ)) ↦ bcw.2.1)
        (g := Prod.fst) (measurable_fst.comp measurable_snd) measurable_fst
    exact ((measurable_const_smul c).comp hev).add (measurable_snd.comp measurable_snd)
  have hg_meas : Measurable fun bcw : Fin M × ((Fin M → Fin 1 → ℂ) × (Fin 1 → ℂ)) ↦
      g bcw.2.1 (c • bcw.2.1 bcw.1 + bcw.2.2) := by
    change Measurable (Function.uncurry g ∘
      fun bcw : Fin M × ((Fin M → Fin 1 → ℂ) × (Fin 1 → ℂ)) ↦
        (bcw.2.1, c • bcw.2.1 bcw.1 + bcw.2.2))
    exact hg.comp ((measurable_fst.comp measurable_snd).prodMk hY_meas)
  have hE_meas : MeasurableSet E := measurableSet_eq_fun hg_meas measurable_fst
  have hEIn_meas : MeasurableSet EIn := (hBox_meas.preimage hY_meas).inter hE_meas
  have hEOut_meas : MeasurableSet EOut := hBox_meas.compl.preimage hY_meas
  have hE_sub : E ⊆ EIn ∪ EOut := fun bcw hbcw ↦ by
    by_cases hbox : c • bcw.2.1 bcw.1 + bcw.2.2 ∈ Box
    · exact Or.inl ⟨hbox, hbcw⟩
    · exact Or.inr hbox
  have hsplit : (μB.prod μP).real E ≤ (μB.prod μP).real EIn + (μB.prod μP).real EOut :=
    (measureReal_mono hE_sub).trans (measureReal_union_le _ _)
  have hEIn_bound : (μB.prod μP).real EIn ≤ 4 * R₀ ^ 2 / (Real.pi * (M : ℝ) * σW) := by
    have heq : (μB.prod μP).real EIn =
        (M : ℝ)⁻¹ * ∑ b : Fin M, μP.real (Prod.mk b ⁻¹' EIn) := by
      rw [Measure.real, Measure.prod_apply hEIn_meas]
      dsimp only [μB]
      rw [unifMsgMeasure_def, lintegral_smul_measure, lintegral_count, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_inv,
        show (2 ^ m : ℝ≥0∞) = (M : ℝ≥0∞) by simp [M], ENNReal.toReal_natCast, tsum_fintype,
        ENNReal.toReal_sum fun b _ ↦ (measure_lt_top _ _).ne]
      rfl
    have hslice_P : ∀ b : Fin M,
        μP.real (Prod.mk b ⁻¹' EIn) =
          ∫ C : Fin M → Fin 1 → ℂ,
            μW.real {w : Fin 1 → ℂ | c • C b + w ∈ Box ∧ g C (c • C b + w) = b} ∂μC := fun b ↦ by
      have hm_b : MeasurableSet (Prod.mk b ⁻¹' EIn) := hEIn_meas.preimage measurable_prodMk_left
      rw [Measure.real, Measure.prod_apply hm_b,
        ← integral_toReal (measurable_measure_prodMk_left hm_b).aemeasurable
          (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
      rfl
    rw [heq]
    simp_rw [hslice_P]
    have hint_C : ∀ b : Fin M, Integrable (fun C : Fin M → Fin 1 → ℂ ↦
        μW.real {w : Fin 1 → ℂ | c • C b + w ∈ Box ∧ g C (c • C b + w) = b}) μC := fun b ↦ by
      have hm_b : MeasurableSet (Prod.mk b ⁻¹' EIn) := hEIn_meas.preimage measurable_prodMk_left
      refine (integrable_const (1 : ℝ)).mono'
        ((measurable_measure_prodMk_left hm_b).ennreal_toReal).aestronglyMeasurable
        (ae_of_all _ fun C ↦ ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    rw [← integral_finsetSum _ fun b _ ↦ hint_C b]
    have hint_bd : (∫ C : Fin M → Fin 1 → ℂ, ∑ b : Fin M,
        μW.real {w : Fin 1 → ℂ | c • C b + w ∈ Box ∧ g C (c • C b + w) = b} ∂μC) ≤
        4 * R₀ ^ 2 / (Real.pi * σW) := by
      refine (integral_mono (integrable_finsetSum _ fun b _ ↦ hint_C b) (integrable_const _)
        hC_in).trans_eq ?_
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    calc (M : ℝ)⁻¹ * (∫ C : Fin M → Fin 1 → ℂ, ∑ b : Fin M,
          μW.real {w : Fin 1 → ℂ | c • C b + w ∈ Box ∧ g C (c • C b + w) = b} ∂μC)
        ≤ (M : ℝ)⁻¹ * (4 * R₀ ^ 2 / (Real.pi * σW)) :=
          mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hM_pos.le)
      _ = 4 * R₀ ^ 2 / (Real.pi * (M : ℝ) * σW) := by
          field_simp [hM_pos.ne', Real.pi_ne_zero, hσ.ne']
  have hEOut_bound : (μB.prod μP).real EOut ≤ 3 * σW / R₀ ^ 2 := by
    have heq : (μB.prod μP).real EOut =
        (M : ℝ)⁻¹ * ∑ b : Fin M, μP.real (Prod.mk b ⁻¹' EOut) := by
      rw [Measure.real, Measure.prod_apply hEOut_meas]
      dsimp only [μB]
      rw [unifMsgMeasure_def, lintegral_smul_measure, lintegral_count, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_inv,
        show (2 ^ m : ℝ≥0∞) = (M : ℝ≥0∞) by simp [M], ENNReal.toReal_natCast, tsum_fintype,
        ENNReal.toReal_sum fun b _ ↦ (measure_lt_top _ _).ne]
      rfl
    rw [heq]
    calc (M : ℝ)⁻¹ * ∑ b : Fin M, μP.real (Prod.mk b ⁻¹' EOut)
        ≤ (M : ℝ)⁻¹ * ∑ _b : Fin M, (3 * σW / R₀ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ hout_b b)
            (inv_nonneg.mpr hM_pos.le)
      _ = 3 * σW / R₀ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
  exact hsplit.trans (add_le_add hEIn_bound hEOut_bound)

private lemma pdsUnscaled_joint_layer_bound {m : ℕ} (hm : m = 8) {P : ℝ} (hP : 0 < P)
    (α : Fin 2 → ℝ) (hα : α ∈ probSimplex 2)
    {dec : ℂ → Fin 2 → (Fin (2 ^ m) → Fin 1 → ℂ) → (Fin 1 → ℂ) → Fin (2 ^ m)}
    (hdec : ∀ i : Fin 2, Measurable fun hcy : ℂ × (Fin (2 ^ m) → Fin 1 → ℂ) × (Fin 1 → ℂ) ↦
      dec hcy.1 i hcy.2.1 hcy.2.2)
    {h : ℂ} (hh : 2 ≤ ‖h‖) :
    ((unifMsgTupleMeasure 2 m).prod
      ((pdsCodebooksMeasure 2 m 1).prod (awgnInputMeasure 1 1))).real
      {bcz | pdsSICDecodeUnscaled P α dec bcz.2.1 h
        (h • pdsTransmitSignal P α bcz.2.1 bcz.1 + bcz.2.2) 0 = bcz.1 0 ∧
        pdsSICDecodeUnscaled P α dec bcz.2.1 h
          (h • pdsTransmitSignal P α bcz.2.1 bcz.1 + bcz.2.2) 1 = bcz.1 1} < 1 / 2 := by
  subst hm
  obtain ⟨hα_nn, hα_sum⟩ := mem_probSimplex_iff.mp hα
  let μB := unifMsgTupleMeasure 2 8
  let μC := pdsCodebooksMeasure 2 8 1
  let μZ := awgnInputMeasure 1 1
  let μBCZ := μB.prod (μC.prod μZ)
  have : IsProbabilityMeasure μB := by dsimp [μB]; infer_instance
  have : IsProbabilityMeasure μC := by dsimp [μC]; infer_instance
  have : IsProbabilityMeasure μZ := by dsimp [μZ]; infer_instance
  have : IsProbabilityMeasure μBCZ := by dsimp [μBCZ]; infer_instance
  let E0 : Set ((Fin 2 → Fin (2 ^ 8)) × ((Fin 2 → Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ))) :=
    {bcz | pdsSICDecodeUnscaled P α dec bcz.2.1 h
      (h • pdsTransmitSignal P α bcz.2.1 bcz.1 + bcz.2.2) 0 = bcz.1 0}
  let E1 : Set ((Fin 2 → Fin (2 ^ 8)) × ((Fin 2 → Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ))) :=
    {bcz | pdsSICDecodeUnscaled P α dec bcz.2.1 h
      (h • pdsTransmitSignal P α bcz.2.1 bcz.1 + bcz.2.2) 1 = bcz.1 1}
  have hconv_lt : ∀ (c : ℂ) (σW : ℝ) (hσ : 0 < σW) (hc : ‖c‖ ^ 2 ≤ 2 * σW)
      (g : (Fin (2 ^ 8) → Fin 1 → ℂ) → (Fin 1 → ℂ) → Fin (2 ^ 8))
      (hg : Measurable (Function.uncurry g)),
      ((unifMsgMeasure 8).prod
        ((Measure.pi fun _ : Fin (2 ^ 8) ↦ awgnInputMeasure 1 1).prod (awgnInputMeasure 1 σW))).real
        {bcw | g bcw.2.1 (c • bcw.2.1 bcw.1 + bcw.2.2) = bcw.1} < 1 / 2 := by
    intro c σW hσ hc g hg
    let R₀ : ℝ := Real.sqrt (8 * σW)
    have hR₀ : 0 < R₀ := Real.sqrt_pos.mpr (by positivity)
    have hR₀_sq : R₀ ^ 2 = 8 * σW := Real.sq_sqrt (by positivity)
    have hbd := awgn1_converse_bound 8 c hσ hR₀ hc g hg
    dsimp only at hbd
    rw [hR₀_sq] at hbd
    have hterm1 : 4 * (8 * σW) / (Real.pi * ((2 ^ 8 : ℕ) : ℝ) * σW) < 1 / 8 := by
      have hpi_gt : 1 < Real.pi := by linarith [Real.two_le_pi]
      rw [show 4 * (8 * σW) / (Real.pi * ((2 ^ 8 : ℕ) : ℝ) * σW) =
        1 / (8 * Real.pi) by push_cast; field_simp [Real.pi_ne_zero, hσ.ne']; ring]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hterm2 : 3 * σW / (8 * σW) = 3 / 8 := by field_simp [hσ.ne']
    linarith
  by_cases hsplit : α 0 ≤ 2 * α 1
  · refine (measureReal_mono (Set.inter_subset_left : E0 ∩ E1 ⊆ E0)).trans_lt ?_
    let c : ℂ := h * ((Real.sqrt (α 0 * P) : ℝ) : ℂ)
    let ak1 : ℂ := h * ((Real.sqrt (α 1 * P) : ℝ) : ℂ)
    set σW : ℝ := 1 + ‖ak1‖ ^ 2
    have hσW : 0 < σW := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
    have hc_le : ‖c‖ ^ 2 ≤ 2 * σW := by
      have hc0 : ‖c‖ ^ 2 = ‖h‖ ^ 2 * (α 0 * P) := by
        dsimp [c]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (mul_nonneg (hα_nn 0) hP.le)]
      have hak1 : ‖ak1‖ ^ 2 = ‖h‖ ^ 2 * (α 1 * P) := by
        dsimp [ak1]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (mul_nonneg (hα_nn 1) hP.le)]
      have h1 : ‖h‖ ^ 2 * (α 0 * P) ≤ ‖h‖ ^ 2 * (2 * α 1 * P) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsplit hP.le) (sq_nonneg ‖h‖)
      dsimp [σW]; rw [hc0, hak1]; linarith
    let g0 : (Fin (2 ^ 8) → Fin 1 → ℂ) → (Fin 1 → ℂ) → Fin (2 ^ 8) := dec h 0
    have hg0 : Measurable (Function.uncurry g0) := by
      change Measurable ((fun hcy : ℂ × (Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ) ↦
        dec hcy.1 0 hcy.2.1 hcy.2.2) ∘ fun cy ↦ (h, cy))
      exact (hdec 0).comp (measurable_const.prodMk measurable_id)
    let proj0 : (Fin 2 → Fin (2 ^ 8)) × ((Fin 2 → Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ)) →
        Fin (2 ^ 8) × ((Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ)) :=
      fun bcz ↦ (bcz.1 0, (bcz.2.1 0, ak1 • bcz.2.1 1 (bcz.1 1) + bcz.2.2))
    have hm_proj0 : Measurable proj0 :=
      ((measurable_pi_apply 0).comp measurable_fst).prodMk
        (((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)).prodMk
          (((measurable_const_smul ak1).comp (measurable_eval_code
            (f := fun bcz : (Fin 2 → Fin (2 ^ 8)) ×
              ((Fin 2 → Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ)) ↦ bcz.2.1 1)
            (g := fun bcz ↦ bcz.1 1)
            ((measurable_pi_apply 1).comp (measurable_fst.comp measurable_snd))
            ((measurable_pi_apply 1).comp measurable_fst))).add
            (measurable_snd.comp measurable_snd)))
    have hE0_pre : E0 = proj0 ⁻¹' {bcw | g0 bcw.2.1 (c • bcw.2.1 bcw.1 + bcw.2.2) = bcw.1} := by
      ext ⟨B, C, Z⟩
      simp only [E0, Set.mem_ofPred_eq, mem_preimage, proj0, g0, pdsSICDecodeUnscaled_def,
        Fin.val_zero, pdsSICResidualUnscaled_zero, pdsTransmitSignal_def, Fin.sum_univ_two,
        Fin.isValue, smul_add, smul_smul, c, ak1]
      rw [add_assoc]
    have hlaw_proj0 : μBCZ.map proj0 =
        (unifMsgMeasure 8).prod
          ((Measure.pi fun _ : Fin (2 ^ 8) ↦ awgnInputMeasure 1 1).prod
            (awgnInputMeasure 1 σW)) := by
      let μCode := Measure.pi fun _ : Fin (2 ^ 8) ↦ awgnInputMeasure 1 1
      ext S hS
      rw [Measure.map_apply hm_proj0 hS, Measure.prod_apply (hS.preimage hm_proj0),
        Measure.prod_apply hS]
      have hB_slice : ∀ B : Fin 2 → Fin (2 ^ 8),
          (μC.prod μZ) (Prod.mk B ⁻¹' (proj0 ⁻¹' S)) =
            (μCode.prod (awgnInputMeasure 1 σW)) (Prod.mk (B 0) ⁻¹' S) := fun B ↦ by
        let subP : (Fin 2 → Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ) →
            (Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ) :=
          fun cz ↦ (cz.1 0, (∑ k ∈ ({1} : Finset (Fin 2)),
            (![ak1, ak1] k) • cz.1 k (B k)) + cz.2)
        have hsubP_eq : subP = fun cz ↦ (cz.1 0, ak1 • cz.1 1 (B 1) + cz.2) := by
          ext cz : 1; simp [subP]
        have hlaw_subP : (μC.prod μZ).map subP = μCode.prod (awgnInputMeasure 1 σW) := by
          have := map_codeAndInterference (K := 2) (m := 8) (n := 1) B 0
            (S := ({1} : Finset (Fin 2))) (by decide) ![ak1, ak1]
          simpa [subP, σW, μC, μZ, μCode] using this
        have hm_subP : Measurable subP := by
          rw [hsubP_eq]
          have hfst : Measurable fun cz : (Fin 2 → Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ) ↦
              cz.1 := measurable_fst
          have h1 : Measurable fun cz : (Fin 2 → Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ) ↦
              ak1 • cz.1 1 (B 1) :=
            (measurable_const_smul ak1).comp
              ((measurable_pi_apply (B 1)).comp ((measurable_pi_apply (1 : Fin 2)).comp hfst))
          exact ((measurable_pi_apply (0 : Fin 2)).comp hfst).prodMk (h1.add measurable_snd)
        have hm_S0 : MeasurableSet (Prod.mk (B 0) ⁻¹' S) := hS.preimage measurable_prodMk_left
        rw [← hlaw_subP, Measure.map_apply hm_subP hm_S0]
        congr 1; ext ⟨C, Z⟩; simp [subP, proj0]
      simp_rw [hB_slice]
      have hm_eval0 : MeasurePreserving (Function.eval (0 : Fin 2)) μB (unifMsgMeasure 8) := by
        dsimp only [μB]; rw [unifMsgTupleMeasure_def]
        exact measurePreserving_eval (fun _ : Fin 2 ↦ unifMsgMeasure 8) 0
      let F : Fin (2 ^ 8) → ℝ≥0∞ :=
        fun b₀ ↦ (μCode.prod (awgnInputMeasure 1 σW)) (Prod.mk b₀ ⁻¹' S)
      have hF_meas : Measurable F := measurable_measure_prodMk_left hS
      rw [show (fun B : Fin 2 → Fin (2 ^ 8) ↦
          (μCode.prod (awgnInputMeasure 1 σW)) (Prod.mk (B 0) ⁻¹' S)) =
        F ∘ Function.eval (0 : Fin 2) from rfl,
        ← hm_eval0.lintegral_comp hF_meas]
      rfl
    let E0' : Set (Fin (2 ^ 8) × ((Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ))) :=
      {bcw | g0 bcw.2.1 (c • bcw.2.1 bcw.1 + bcw.2.2) = bcw.1}
    have hE0_meas : MeasurableSet E0' := by
      refine measurableSet_eq_fun ?_ measurable_fst
      have hev : Measurable fun bcw : Fin (2 ^ 8) × ((Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ)) ↦
          bcw.2.1 bcw.1 :=
        measurable_eval_code (f := fun bcw : Fin (2 ^ 8) ×
            ((Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ)) ↦ bcw.2.1) (g := Prod.fst)
          (measurable_fst.comp measurable_snd) measurable_fst
      have hY : Measurable fun bcw : Fin (2 ^ 8) × ((Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ)) ↦
          c • bcw.2.1 bcw.1 + bcw.2.2 :=
        ((measurable_const_smul c).comp hev).add (measurable_snd.comp measurable_snd)
      change Measurable (Function.uncurry g0 ∘
        fun bcw : Fin (2 ^ 8) × ((Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ)) ↦
          (bcw.2.1, c • bcw.2.1 bcw.1 + bcw.2.2))
      exact hg0.comp ((measurable_fst.comp measurable_snd).prodMk hY)
    rw [show E0 = proj0 ⁻¹' E0' from hE0_pre,
      show μBCZ.real (proj0 ⁻¹' E0') = (μBCZ.map proj0).real E0' by
        simp [Measure.real, Measure.map_apply hm_proj0 hE0_meas], hlaw_proj0]
    exact hconv_lt c σW hσW hc_le g0 hg0
  · push Not at hsplit
    let s0 : ℂ := ((Real.sqrt (α 0 * P) : ℝ) : ℂ)
    let ak0' : ℂ := (h - 1) * s0
    let c : ℂ := h * ((Real.sqrt (α 1 * P) : ℝ) : ℂ)
    set σW : ℝ := 1 + ‖ak0'‖ ^ 2
    have hσW : 0 < σW := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
    have hc_le : ‖c‖ ^ 2 ≤ 2 * σW := by
      have hh_sub : ‖h‖ / 2 ≤ ‖h - 1‖ := by
        have htri : ‖h‖ - ‖(1 : ℂ)‖ ≤ ‖h - 1‖ := norm_sub_norm_le h 1
        simp only [norm_one] at htri
        linarith
      have hsq_sub : ‖h‖ ^ 2 / 4 ≤ ‖h - 1‖ ^ 2 := by
        have := sq_le_sq' (by linarith [norm_nonneg h, norm_nonneg (h - 1)]) hh_sub
        linarith
      have hak0_eq : ‖ak0'‖ ^ 2 = ‖h - 1‖ ^ 2 * (α 0 * P) := by
        dsimp [ak0', s0]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (mul_nonneg (hα_nn 0) hP.le)]
      have hc_eq : ‖c‖ ^ 2 = ‖h‖ ^ 2 * (α 1 * P) := by
        dsimp [c]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (mul_nonneg (hα_nn 1) hP.le)]
      have hcomp : ‖h‖ ^ 2 * (α 1 * P) ≤ 2 * (‖h - 1‖ ^ 2 * (α 0 * P)) := by
        have h1 : ‖h‖ ^ 2 * (α 1 * P) ≤ ‖h‖ ^ 2 * ((α 0 / 2) * P) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) hP.le) (sq_nonneg ‖h‖)
        have h2 : 2 * ((‖h‖ ^ 2 / 4) * (α 0 * P)) ≤ 2 * (‖h - 1‖ ^ 2 * (α 0 * P)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsq_sub (mul_nonneg (hα_nn 0) hP.le)) (by norm_num)
        linarith [show ‖h‖ ^ 2 * ((α 0 / 2) * P) = 2 * ((‖h‖ ^ 2 / 4) * (α 0 * P)) by ring]
      dsimp [σW]; rw [hc_eq, hak0_eq]; linarith
    let g1 : (Fin (2 ^ 8) → Fin 1 → ℂ) → (Fin 1 → ℂ) → Fin (2 ^ 8) := dec h 1
    have hg1 : Measurable (Function.uncurry g1) := by
      change Measurable ((fun hcy : ℂ × (Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ) ↦
        dec hcy.1 1 hcy.2.1 hcy.2.2) ∘ fun cy ↦ (h, cy))
      exact (hdec 1).comp (measurable_const.prodMk measurable_id)
    let proj1 : (Fin 2 → Fin (2 ^ 8)) × ((Fin 2 → Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ)) →
        Fin (2 ^ 8) × ((Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ)) :=
      fun bcz ↦ (bcz.1 1, (bcz.2.1 1, ak0' • bcz.2.1 0 (bcz.1 0) + bcz.2.2))
    have hm_proj1 : Measurable proj1 :=
      ((measurable_pi_apply 1).comp measurable_fst).prodMk
        (((measurable_pi_apply 1).comp (measurable_fst.comp measurable_snd)).prodMk
          (((measurable_const_smul ak0').comp (measurable_eval_code
            (f := fun bcz : (Fin 2 → Fin (2 ^ 8)) ×
              ((Fin 2 → Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ)) ↦ bcz.2.1 0)
            (g := fun bcz ↦ bcz.1 0)
            ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))
            ((measurable_pi_apply 0).comp measurable_fst))).add
            (measurable_snd.comp measurable_snd)))
    let E1' : Set (Fin (2 ^ 8) × ((Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ))) :=
      {bcw | g1 bcw.2.1 (c • bcw.2.1 bcw.1 + bcw.2.2) = bcw.1}
    have hE1'_meas : MeasurableSet E1' := by
      refine measurableSet_eq_fun ?_ measurable_fst
      have hev : Measurable fun bcw : Fin (2 ^ 8) × ((Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ)) ↦
          bcw.2.1 bcw.1 :=
        measurable_eval_code (f := fun bcw : Fin (2 ^ 8) ×
            ((Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ)) ↦ bcw.2.1) (g := Prod.fst)
          (measurable_fst.comp measurable_snd) measurable_fst
      have hY : Measurable fun bcw : Fin (2 ^ 8) × ((Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ)) ↦
          c • bcw.2.1 bcw.1 + bcw.2.2 :=
        ((measurable_const_smul c).comp hev).add (measurable_snd.comp measurable_snd)
      change Measurable (Function.uncurry g1 ∘
        fun bcw : Fin (2 ^ 8) × ((Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ)) ↦
          (bcw.2.1, c • bcw.2.1 bcw.1 + bcw.2.2))
      exact hg1.comp ((measurable_fst.comp measurable_snd).prodMk hY)
    have hsub_1 : E0 ∩ E1 ⊆ proj1 ⁻¹' E1' := by
      rintro ⟨B, C, Z⟩ ⟨h0, h1⟩
      simp only [E0, Set.mem_ofPred_eq, pdsSICDecodeUnscaled_def, Fin.val_zero,
        pdsSICResidualUnscaled_zero] at h0
      simp only [E1, Set.mem_ofPred_eq, pdsSICDecodeUnscaled_def, Fin.val_one] at h1
      change dec h 1 (C 1) (pdsSICResidualUnscaled P α dec C h
        (h • pdsTransmitSignal P α C B + Z) (0 + 1)) = B 1 at h1
      rw [pdsSICResidualUnscaled_succ P α dec C h _ (by decide : 0 < 2),
        pdsSICResidualUnscaled_zero] at h1
      have hdec0 : pdsSICDecodeUnscaled P α dec C h
          (h • pdsTransmitSignal P α C B + Z) ⟨0, by decide⟩ = B 0 := by
        simp only [pdsSICDecodeUnscaled_def, pdsSICResidualUnscaled_zero]
        exact h0
      rw [hdec0] at h1
      have hres_eq : (h • pdsTransmitSignal P α C B + Z) - s0 • C 0 (B 0) =
          c • C 1 (B 1) + (ak0' • C 0 (B 0) + Z) := by
        rw [pdsTransmitSignal_def, Fin.sum_univ_two, smul_add, smul_smul, smul_smul]
        ext t
        simp only [Fin.isValue, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          s0, ak0', c]
        ring
      simp only [mem_preimage, E1', Set.mem_ofPred_eq, proj1, g1]
      rwa [← hres_eq]
    have hlaw_proj1 : μBCZ.map proj1 =
        (unifMsgMeasure 8).prod
          ((Measure.pi fun _ : Fin (2 ^ 8) ↦ awgnInputMeasure 1 1).prod
            (awgnInputMeasure 1 σW)) := by
      let μCode := Measure.pi fun _ : Fin (2 ^ 8) ↦ awgnInputMeasure 1 1
      ext S hS
      rw [Measure.map_apply hm_proj1 hS, Measure.prod_apply (hS.preimage hm_proj1),
        Measure.prod_apply hS]
      have hB_slice : ∀ B : Fin 2 → Fin (2 ^ 8),
          (μC.prod μZ) (Prod.mk B ⁻¹' (proj1 ⁻¹' S)) =
            (μCode.prod (awgnInputMeasure 1 σW)) (Prod.mk (B 1) ⁻¹' S) := fun B ↦ by
        let subP : (Fin 2 → Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ) →
            (Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ) :=
          fun cz ↦ (cz.1 1, (∑ k ∈ ({0} : Finset (Fin 2)),
            (![ak0', ak0'] k) • cz.1 k (B k)) + cz.2)
        have hsubP_eq : subP = fun cz ↦ (cz.1 1, ak0' • cz.1 0 (B 0) + cz.2) := by
          ext cz : 1; simp [subP]
        have hlaw_subP : (μC.prod μZ).map subP = μCode.prod (awgnInputMeasure 1 σW) := by
          have := map_codeAndInterference (K := 2) (m := 8) (n := 1) B 1
            (S := ({0} : Finset (Fin 2))) (by decide) ![ak0', ak0']
          simpa [subP, σW, μC, μZ, μCode] using this
        have hm_subP : Measurable subP := by
          rw [hsubP_eq]
          have hfst : Measurable fun cz : (Fin 2 → Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ) ↦
              cz.1 := measurable_fst
          have h0 : Measurable fun cz : (Fin 2 → Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ) ↦
              ak0' • cz.1 0 (B 0) :=
            (measurable_const_smul ak0').comp
              ((measurable_pi_apply (B 0)).comp ((measurable_pi_apply (0 : Fin 2)).comp hfst))
          exact ((measurable_pi_apply (1 : Fin 2)).comp hfst).prodMk (h0.add measurable_snd)
        have hm_S1 : MeasurableSet (Prod.mk (B 1) ⁻¹' S) := hS.preimage measurable_prodMk_left
        rw [← hlaw_subP, Measure.map_apply hm_subP hm_S1]
        congr 1; ext ⟨C, Z⟩; simp [subP, proj1]
      simp_rw [hB_slice]
      have hm_eval1 : MeasurePreserving (Function.eval (1 : Fin 2)) μB (unifMsgMeasure 8) := by
        dsimp only [μB]; rw [unifMsgTupleMeasure_def]
        exact measurePreserving_eval (fun _ : Fin 2 ↦ unifMsgMeasure 8) 1
      let F : Fin (2 ^ 8) → ℝ≥0∞ :=
        fun b₁ ↦ (μCode.prod (awgnInputMeasure 1 σW)) (Prod.mk b₁ ⁻¹' S)
      have hF_meas : Measurable F := measurable_measure_prodMk_left hS
      rw [show (fun B : Fin 2 → Fin (2 ^ 8) ↦
          (μCode.prod (awgnInputMeasure 1 σW)) (Prod.mk (B 1) ⁻¹' S)) =
        F ∘ Function.eval (1 : Fin 2) from rfl,
        ← hm_eval1.lintegral_comp hF_meas]
      rfl
    refine (measureReal_mono hsub_1).trans_lt ?_
    rw [show μBCZ.real (proj1 ⁻¹' E1') = (μBCZ.map proj1).real E1' by
        simp [Measure.real, Measure.map_apply hm_proj1 hE1'_meas], hlaw_proj1]
    exact hconv_lt c σW hσW hc_le g1 hg1

private lemma exp_neg_lt_one_sub_of_pos {x : ℝ} (hx : 0 < x) : 1 - x < Real.exp (-x) := by
  linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')]

private lemma exp_neg_one_tenth_gt : 9 / 10 < Real.exp (-(1 / 10 : ℝ)) := by
  have := exp_neg_lt_one_sub_of_pos (by norm_num : (0 : ℝ) < 1 / 10)
  linarith

private lemma exp_neg_four_thousandths_gt : 99 / 100 < Real.exp (-(4 / 1000 : ℝ)) := by
  have := exp_neg_lt_one_sub_of_pos (by norm_num : (0 : ℝ) < 4 / 1000)
  linarith

/-- **Genuine-Carrier Counterexample to Theorem 1 under literal unscaled SIC (`main.tex:546`)**:
On canonical carriers satisfying **all** standing assumptions (`K = 2`, `n = 1`, `m = 8`,
`R = 8`, `P = 10^6`, `σ^2 = 1000`, normalized strictly decreasing importance vector
`d = ![51/100, 49/100]`), the operational objective `pdsOperationalObj` of **every** measurable
unscaled SIC decoder `pdsUnscaledDecodedMsg P α dec` and **every** power split `α ∈ probSimplex 2`
is strictly less than both `pdsFiniteObj 1 8 (10^6) 1000 d α*` (at `α* = ![4095/4096, 1/4096]`)
and the supremum `sSup (pdsFiniteObj 1 8 (10^6) 1000 d '' probSimplex 2)`. -/
theorem pdsOperationalObj_unscaled_lt_sSup_pdsFiniteObj_counterexample :
    let K : ℕ := 2
    let m : ℕ := 8
    let n : ℕ := 1
    let P : ℝ := 10 ^ 6
    let σSq : ℝ := 1000
    let d : Fin 2 → ℝ := ![51 / 100, 49 / 100]
    let αStar : Fin 2 → ℝ := ![4095 / 4096, 1 / 4096]
    (0 < P ∧ 0 < σSq ∧ IsNormalizedImportanceVec d ∧ αStar ∈ probSimplex 2) ∧
      (∀ (α : Fin 2 → ℝ)
        (dec : ℂ → Fin 2 → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m)),
        α ∈ probSimplex 2 → IsPDSSICDecoderFamily P α dec →
          pdsOperationalObj σSq d (pdsUnscaledDecodedMsg P α dec) <
            pdsFiniteObj n ((m : ℝ) / (n : ℝ)) P σSq d αStar ∧
          pdsOperationalObj σSq d (pdsUnscaledDecodedMsg P α dec) <
            sSup (pdsFiniteObj n ((m : ℝ) / (n : ℝ)) P σSq d '' probSimplex K)) := by
  intro K m n P σSq d αStar
  have hP : 0 < P := by dsimp [P]; norm_num
  have hσ : 0 < σSq := by dsimp [σSq]; norm_num
  have hd_norm : IsNormalizedImportanceVec d := by
    refine ⟨⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [d]; norm_num
    · fin_cases i <;> simp [d]
    · simp [d]; norm_num
  have hαStar : αStar ∈ probSimplex 2 := by
    rw [mem_probSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [αStar]; norm_num
    · simp [αStar]; norm_num
  refine ⟨⟨hP, hσ, hd_norm, hαStar⟩, fun α dec hα hdec ↦ ?_⟩
  obtain ⟨hdec_meas, _⟩ := (isPDSSICDecoderFamily_iff P α dec).mp hdec
  have hlow : 76 / 100 < pdsFiniteObj 1 ((m : ℝ) / (n : ℝ)) P σSq d αStar := by
    have hR : ((m : ℝ) / (n : ℝ)) = 8 := by dsimp [m, n]; norm_num
    rw [hR, pdsFiniteObj_def, Fin.sum_univ_two]
    have hmono0 : ∀ {γ : ℝ}, 100 ≤ γ →
        (6 / 7 : ℝ) ≤ 1 - blockErrorBound (1 : ℝ) 8 (pdsSINR P αStar 0 γ) := by
      intro γ hγ
      have hρ_ge : 3600 ≤ pdsSINR P αStar 0 γ := by
        rw [pdsSINR_def]
        have hβ0 : residualPower αStar 0 = 1 / 4096 := by
          have hfilt : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
          rw [residualPower_def, hfilt, Finset.sum_singleton]; simp [αStar]
        rw [hβ0]
        have hnum : αStar 0 = 4095 / 4096 := by simp [αStar]
        rw [hnum]
        have hden : 0 < 1 + γ * P * (1 / 4096) := by dsimp [P]; positivity
        rw [le_div_iff₀ hden]
        dsimp [P]; linarith
      have hgall : Real.log (1 + 3600 / (1 + 1)) - 8 * Real.log 2 ≤
          gallagerExp 8 (pdsSINR P αStar 0 γ) := by
        refine le_trans ?_ (gallagerObj_le_gallagerExp (R := 8)
          (by linarith : 0 ≤ pdsSINR P αStar 0 γ) ⟨zero_le_one, le_rfl⟩)
        rw [gallagerObj_def]
        have hpos : 0 < 1 + (3600 : ℝ) / (1 + 1) := by norm_num
        have hle : Real.log (1 + 3600 / (1 + 1)) ≤
            Real.log (1 + pdsSINR P αStar 0 γ / (1 + 1)) :=
          Real.log_le_log hpos (by gcongr)
        linarith
      have hlog_ge : Real.log (7 : ℝ) ≤
          Real.log (1 + 3600 / (1 + 1)) - 8 * Real.log 2 := by
        rw [show (8 : ℝ) * Real.log 2 = ((8 : ℕ) : ℝ) * Real.log 2 by norm_num,
          ← Real.log_pow, ← Real.log_div (by norm_num) (by positivity)]
        apply Real.log_le_log (by norm_num)
        norm_num
      have hexp_lt : Real.exp (-(1 : ℝ) * gallagerExp 8 (pdsSINR P αStar 0 γ)) ≤ 1 / 7 := by
        have hle : Real.exp (-(1 : ℝ) * gallagerExp 8 (pdsSINR P αStar 0 γ)) ≤
            Real.exp (-Real.log (7 : ℝ)) := by
          apply Real.exp_le_exp.mpr
          rw [neg_mul, one_mul]
          linarith [hlog_ge.trans hgall]
        rw [Real.exp_neg, Real.exp_log (by norm_num)] at hle
        linarith
      have hb_le : blockErrorBound (1 : ℝ) 8 (pdsSINR P αStar 0 γ) ≤ 1 / 7 := by
        refine (min_le_right _ _).trans ?_
        rw [expErrorBound_of_pos one_pos (by linarith)]
        exact hexp_lt
      linarith
    have hmono1 : ∀ {γ : ℝ}, 100 ≤ γ →
        (39 / 40 : ℝ) ≤ 1 - blockErrorBound (1 : ℝ) 8 (pdsSINR P αStar 1 γ) := by
      intro γ hγ
      have hρ_ge : 24000 ≤ pdsSINR P αStar 1 γ := by
        rw [pdsSINR_def]
        have hβ1 : residualPower αStar 1 = 0 := by
          rw [show (1 : Fin 2) = Fin.last 1 from rfl, residualPower_last]
        rw [hβ1, mul_zero, add_zero, div_one]
        have h1 : αStar 1 = 1 / 4096 := by simp [αStar]
        rw [h1]; dsimp [P]; linarith
      have hgall : Real.log (1 + 24000 / (1 + 1)) - 8 * Real.log 2 ≤
          gallagerExp 8 (pdsSINR P αStar 1 γ) := by
        refine le_trans ?_ (gallagerObj_le_gallagerExp (R := 8)
          (by linarith : 0 ≤ pdsSINR P αStar 1 γ) ⟨zero_le_one, le_rfl⟩)
        rw [gallagerObj_def]
        have hpos : 0 < 1 + (24000 : ℝ) / (1 + 1) := by norm_num
        have hle : Real.log (1 + 24000 / (1 + 1)) ≤
            Real.log (1 + pdsSINR P αStar 1 γ / (1 + 1)) :=
          Real.log_le_log hpos (by gcongr)
        linarith
      have hlog_ge : Real.log (40 : ℝ) ≤ Real.log (1 + 24000 / (1 + 1)) - 8 * Real.log 2 := by
        rw [show (8 : ℝ) * Real.log 2 = ((8 : ℕ) : ℝ) * Real.log 2 by norm_num,
          ← Real.log_pow, ← Real.log_div (by norm_num) (by positivity)]
        apply Real.log_le_log (by norm_num)
        norm_num
      have hexp_lt : Real.exp (-(1 : ℝ) * gallagerExp 8 (pdsSINR P αStar 1 γ)) ≤ 1 / 40 := by
        have hle : Real.exp (-(1 : ℝ) * gallagerExp 8 (pdsSINR P αStar 1 γ)) ≤
            Real.exp (-Real.log (40 : ℝ)) := by
          apply Real.exp_le_exp.mpr
          rw [neg_mul, one_mul]
          linarith [hlog_ge.trans hgall]
        rw [Real.exp_neg, Real.exp_log (by norm_num)] at hle
        linarith
      have hb_le : blockErrorBound (1 : ℝ) 8 (pdsSINR P αStar 1 γ) ≤ 1 / 40 := by
        refine (min_le_right _ _).trans ?_
        rw [expErrorBound_of_pos one_pos (by linarith)]
        exact hexp_lt
      linarith
    have : IsProbabilityMeasure (expMeasure (1 / σSq)) :=
      isProbabilityMeasure_expMeasure (one_div_pos.mpr hσ)
    have hterm_ge : ∀ (i : Fin 2) (c₀ : ℝ) (hc₀ : 0 ≤ c₀),
        (∀ γ, 100 ≤ γ → c₀ ≤ ∏ j ∈ Finset.univ.filter (· ≤ i),
          (1 - blockErrorBound (1 : ℝ) 8 (pdsSINR P αStar j γ))) →
        c₀ * (expMeasure (1 / σSq)).real (Ioi 100) ≤
          ∫ γ, (∏ j ∈ Finset.univ.filter (· ≤ i),
            (1 - blockErrorBound (1 : ℝ) 8 (pdsSINR P αStar j γ)))
            ∂expMeasure (1 / σSq) := by
      intro i c₀ hc₀ hbound
      let f : ℝ → ℝ := fun γ ↦ ∏ j ∈ Finset.univ.filter (· ≤ i),
        (1 - blockErrorBound (1 : ℝ) 8 (pdsSINR P αStar j γ))
      have hf_meas : Measurable f := Finset.measurable_prod _ fun j _ ↦
        measurable_const.sub (by
          rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num]
          exact (measurable_blockErrorBound_right 1 8).comp (measurable_pdsSINR P αStar j))
      have hf_int : Integrable f (expMeasure (1 / σSq)) :=
        (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun γ ↦ by
          rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦
            sub_nonneg.mpr (blockErrorBound_le_one _ _ _))]
          exact Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (blockErrorBound_le_one _ _ _))
            fun j _ ↦ sub_le_self 1 (blockErrorBound_nonneg _ _ _))
      have hf_nn : ∀ γ, 0 ≤ f γ := fun γ ↦
        Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (blockErrorBound_le_one _ _ _)
      calc c₀ * (expMeasure (1 / σSq)).real (Ioi 100)
          = (expMeasure (1 / σSq)).real (Ioi 100) * c₀ := mul_comm _ _
        _ = ∫ _γ in Ioi 100, c₀ ∂expMeasure (1 / σSq) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ γ in Ioi 100, f γ ∂expMeasure (1 / σSq) :=
            setIntegral_mono_on (integrable_const _).integrableOn hf_int.integrableOn
              measurableSet_Ioi fun γ hγ ↦ hbound γ (le_of_lt (mem_Ioi.mp hγ))
        _ ≤ ∫ γ, f γ ∂expMeasure (1 / σSq) :=
            setIntegral_le_integral hf_int (ae_of_all _ hf_nn)
    have hprob_tail : 9 / 10 < (expMeasure (1 / σSq)).real (Ioi 100) := by
      rw [measureReal_Ioi_expMeasure (one_div_pos.mpr hσ) 100]
      simp only [show (0 : ℝ) ≤ 100 by norm_num, ↓reduceIte]
      have harg : (1 / σSq) * 100 = 1 / 10 := by dsimp [σSq]; norm_num
      rw [harg]
      exact exp_neg_one_tenth_gt
    have hi0 := hterm_ge 0 (6 / 7) (by norm_num) fun γ hγ ↦ by
      rw [show Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} by decide, Finset.prod_singleton]
      exact hmono0 hγ
    have hi1 := hterm_ge 1 ((6 / 7) * (39 / 40)) (by norm_num) fun γ hγ ↦ by
      rw [show Finset.univ.filter (· ≤ (1 : Fin 2)) = {0, 1} by decide,
        Finset.prod_pair (by decide)]
      exact mul_le_mul (hmono0 hγ) (hmono1 hγ) (by norm_num)
        (sub_nonneg.mpr (blockErrorBound_le_one _ _ _))
    have hi0' : (6 / 7 : ℝ) * (9 / 10) <
        ∫ γ, (∏ j ∈ Finset.univ.filter (· ≤ (0 : Fin 2)),
          (1 - blockErrorBound (1 : ℝ) 8 (pdsSINR P αStar j γ))) ∂expMeasure (1 / σSq) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hprob_tail (by norm_num)) hi0
    have hi1' : ((6 / 7 : ℝ) * (39 / 40)) * (9 / 10) <
        ∫ γ, (∏ j ∈ Finset.univ.filter (· ≤ (1 : Fin 2)),
          (1 - blockErrorBound (1 : ℝ) 8 (pdsSINR P αStar j γ))) ∂expMeasure (1 / σSq) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hprob_tail (by norm_num)) hi1
    have hd0 : d 0 = 51 / 100 := by simp [d]
    have hd1 : d 1 = 49 / 100 := by simp [d]
    rw [hd0, hd1]
    linarith
  have hup : pdsOperationalObj σSq d (pdsUnscaledDecodedMsg P α dec) < 76 / 100 := by
    rw [pdsOperationalObj_def, Fin.sum_univ_two]
    have : IsProbabilityMeasure (pdsEnsembleMeasure 2 8 1 σSq) := by infer_instance
    have hp0_le : (pdsEnsembleMeasure 2 8 1 σSq).real
        {ω | ω.1 0 = pdsUnscaledDecodedMsg P α dec ω 0} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    let S0 : Set (PDSSample 2 8 1) := {ω | ω.1 0 = pdsUnscaledDecodedMsg P α dec ω 0}
    let S1 : Set (PDSSample 2 8 1) := {ω | ω.1 1 = pdsUnscaledDecodedMsg P α dec ω 1}
    have hS0_meas : MeasurableSet S0 :=
      measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_fst)
        (measurable_pdsUnscaledDecodedMsg P α hdec_meas 0)
    have hS1_meas : MeasurableSet S1 :=
      measurableSet_eq_fun ((measurable_pi_apply 1).comp measurable_fst)
        (measurable_pdsUnscaledDecodedMsg P α hdec_meas 1)
    have h_inter_lt : (pdsEnsembleMeasure 2 8 1 σSq).real (S0 ∩ S1) < 51 / 100 := by
      rw [probReal_pdsEnsemble_eq_integral_fading σSq (hS0_meas.inter hS1_meas)]
      let μB := unifMsgTupleMeasure 2 8
      let μC := pdsCodebooksMeasure 2 8 1
      let μZ := awgnInputMeasure 1 1
      let μBCZ := μB.prod (μC.prod μZ)
      have : IsProbabilityMeasure μB := by dsimp [μB]; infer_instance
      have : IsProbabilityMeasure μC := by dsimp [μC]; infer_instance
      have : IsProbabilityMeasure μZ := by dsimp [μZ]; infer_instance
      have : IsProbabilityMeasure μBCZ := by dsimp [μBCZ]; infer_instance
      let F : (Fin 1 → ℂ) → ℝ := fun h ↦
        μBCZ.real {bcz | (bcz.1, (bcz.2.1, (h, bcz.2.2))) ∈ S0 ∩ S1}
      have hF_meas : Measurable F := by
        let S2 : Set ((Fin 1 → ℂ) × ((Fin 2 → Fin (2 ^ 8)) ×
            ((Fin 2 → Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ)))) :=
          {q | (q.2.1, (q.2.2.1, (q.1, q.2.2.2))) ∈ S0 ∩ S1}
        have hS2 : MeasurableSet S2 := (hS0_meas.inter hS1_meas).preimage
          ((measurable_fst.comp measurable_snd).prodMk
            (((measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
              (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
        exact (measurable_measure_prodMk_left hS2).ennreal_toReal
      have hF_int : Integrable F (fadingCoeffMeasure σSq) :=
        (integrable_const (1 : ℝ)).mono' hF_meas.aestronglyMeasurable (ae_of_all _ fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
      let A : Set (Fin 1 → ℂ) := {h | 2 ≤ ‖h 0‖}
      have hA_meas : MeasurableSet A :=
        measurableSet_le measurable_const (continuous_norm.measurable.comp (measurable_pi_apply 0))
      have hF_on_A : ∀ h ∈ A, F h ≤ 1 / 2 := fun h hh ↦ by
        have hlt := pdsUnscaled_joint_layer_bound rfl hP α hα hdec_meas hh
        have heq_set : {bcz : (Fin 2 → Fin (2 ^ 8)) ×
            ((Fin 2 → Fin (2 ^ 8) → Fin 1 → ℂ) × (Fin 1 → ℂ)) |
            (bcz.1, (bcz.2.1, (h, bcz.2.2))) ∈ S0 ∩ S1} =
            {bcz | pdsSICDecodeUnscaled P α dec bcz.2.1 (h 0)
              (h 0 • pdsTransmitSignal P α bcz.2.1 bcz.1 + bcz.2.2) 0 = bcz.1 0 ∧
              pdsSICDecodeUnscaled P α dec bcz.2.1 (h 0)
                (h 0 • pdsTransmitSignal P α bcz.2.1 bcz.1 + bcz.2.2) 1 = bcz.1 1} := by
          ext bcz
          simp only [mem_inter_iff, Set.mem_ofPred_eq, S0, S1, pdsUnscaledDecodedMsg_def,
            fadingChannelOutput_def]
          exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0.symm, h1.symm⟩, fun ⟨h0, h1⟩ ↦ ⟨h0.symm, h1.symm⟩⟩
        rw [show F h = μBCZ.real {bcz | (bcz.1, (bcz.2.1, (h, bcz.2.2))) ∈ S0 ∩ S1} from rfl,
          heq_set]
        exact hlt.le
      have hF_on_Ac : ∀ h ∈ Aᶜ, F h ≤ 1 := fun _ _ ↦
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hAc_prob : (fadingCoeffMeasure σSq).real Aᶜ < 1 / 100 := by
        have hpre : Aᶜ = (fun h : Fin 1 → ℂ ↦ ‖h 0‖ ^ 2) ⁻¹' Iio 4 := by
          ext h; simp only [mem_compl_iff, A, Set.mem_ofPred_eq, mem_preimage, mem_Iio, not_le]
          constructor
          · intro hlt; nlinarith [norm_nonneg (h 0)]
          · intro hlt; by_contra hge; nlinarith
        have hnsq_meas : Measurable fun h : Fin 1 → ℂ ↦ ‖h 0‖ ^ 2 := by fun_prop
        rw [hpre, show (fadingCoeffMeasure σSq).real ((fun h : Fin 1 → ℂ ↦ ‖h 0‖ ^ 2) ⁻¹' Iio 4) =
            ((fadingCoeffMeasure σSq).map fun h : Fin 1 → ℂ ↦ ‖h 0‖ ^ 2).real (Iio 4) by
            simp [Measure.real, Measure.map_apply hnsq_meas measurableSet_Iio],
          map_norm_sq_fadingCoeffMeasure hσ]
        have : IsProbabilityMeasure (expMeasure (1 / σSq)) :=
          isProbabilityMeasure_expMeasure (one_div_pos.mpr hσ)
        rw [show Iio (4 : ℝ) = (Ici (4 : ℝ))ᶜ by ext x; simp,
          probReal_compl_eq_one_sub measurableSet_Ici]
        have h_le : (expMeasure (1 / σSq)).real (Ioi 4) ≤ (expMeasure (1 / σSq)).real (Ici 4) :=
          measureReal_mono Ioi_subset_Ici_self
        rw [measureReal_Ioi_expMeasure (one_div_pos.mpr hσ) 4] at h_le
        simp only [show (0 : ℝ) ≤ 4 by norm_num, ↓reduceIte] at h_le
        have harg : (1 / σSq) * 4 = 4 / 1000 := by dsimp [σSq]; norm_num
        rw [harg] at h_le
        linarith [exp_neg_four_thousandths_gt]
      rw [← integral_add_compl hA_meas hF_int]
      have h1 : (∫ h in A, F h ∂fadingCoeffMeasure σSq) ≤ 1 / 2 := by
        calc (∫ h in A, F h ∂fadingCoeffMeasure σSq)
            ≤ ∫ _h in A, (1 / 2 : ℝ) ∂fadingCoeffMeasure σSq :=
              setIntegral_mono_on hF_int.integrableOn (integrable_const _).integrableOn
                hA_meas hF_on_A
          _ = (fadingCoeffMeasure σSq).real A * (1 / 2 : ℝ) := by
              rw [setIntegral_const, smul_eq_mul]
          _ = (1 / 2 : ℝ) * (fadingCoeffMeasure σSq).real A := mul_comm _ _
          _ ≤ (1 / 2 : ℝ) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
          _ = 1 / 2 := mul_one _
      have h2 : (∫ h in Aᶜ, F h ∂fadingCoeffMeasure σSq) < 1 / 100 := by
        calc (∫ h in Aᶜ, F h ∂fadingCoeffMeasure σSq)
            ≤ ∫ _h in Aᶜ, (1 : ℝ) ∂fadingCoeffMeasure σSq :=
              setIntegral_mono_on hF_int.integrableOn (integrable_const _).integrableOn
                hA_meas.compl hF_on_Ac
          _ = (fadingCoeffMeasure σSq).real Aᶜ := by rw [setIntegral_const, smul_eq_mul, mul_one]
          _ < 1 / 100 := hAc_prob
      linarith
    have hp_sum_le :
        (pdsEnsembleMeasure 2 8 1 σSq).real S0 + (pdsEnsembleMeasure 2 8 1 σSq).real S1 ≤
        1 + (pdsEnsembleMeasure 2 8 1 σSq).real (S0 ∩ S1) := by
      have hunion_le : (pdsEnsembleMeasure 2 8 1 σSq).real (S0 ∪ S1) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hie := measureReal_union_add_inter (s := S0) hS1_meas
        (μ := pdsEnsembleMeasure 2 8 1 σSq)
      linarith
    have hd0 : d 0 = 51 / 100 := by simp [d]
    have hd1 : d 1 = 49 / 100 := by simp [d]
    change (pdsEnsembleMeasure 2 8 1 σSq).real S0 * d 0 +
        (pdsEnsembleMeasure 2 8 1 σSq).real S1 * d 1 < 76 / 100
    rw [hd0, hd1]
    nlinarith
  have hbdd : BddAbove (pdsFiniteObj 1 ((m : ℝ) / (n : ℝ)) P σSq d '' probSimplex 2) := by
    refine ⟨∑ i : Fin 2, d i, ?_⟩
    rintro _ ⟨α', -, rfl⟩
    rw [pdsFiniteObj_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have : IsProbabilityMeasure (expMeasure (1 / σSq)) :=
      isProbabilityMeasure_expMeasure (one_div_pos.mpr hσ)
    let f : ℝ → ℝ := fun γ ↦ ∏ j ∈ Finset.univ.filter (· ≤ i),
      (1 - blockErrorBound ((1 : ℕ) : ℝ) ((m : ℝ) / (n : ℝ)) (pdsSINR P α' j γ))
    have hf_meas : Measurable f := Finset.measurable_prod _ fun j _ ↦
      measurable_const.sub
        (show Measurable fun γ ↦
            blockErrorBound ((1 : ℕ) : ℝ) ((m : ℝ) / (n : ℝ)) (pdsSINR P α' j γ) from
          (measurable_blockErrorBound_right 1 _).comp (measurable_pdsSINR P α' j))
    have hf_int : Integrable f (expMeasure (1 / σSq)) :=
      (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun γ ↦ by
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦
          sub_nonneg.mpr (blockErrorBound_le_one _ _ _))]
        exact Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (blockErrorBound_le_one _ _ _))
          fun j _ ↦ sub_le_self 1 (blockErrorBound_nonneg _ _ _))
    have hint_le : (∫ γ, f γ ∂expMeasure (1 / σSq)) ≤ 1 :=
      (integral_mono hf_int (integrable_const _) fun γ ↦
        Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (blockErrorBound_le_one _ _ _))
          fun j _ ↦ sub_le_self 1 (blockErrorBound_nonneg _ _ _)).trans_eq
        (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
    dsimp only [f] at hint_le
    exact (mul_le_mul_of_nonneg_right hint_le (hd_norm.1.nonneg i)).trans_eq (one_mul _)
  exact ⟨hup.trans hlow, hup.trans (hlow.trans_le (le_csSup hbdd ⟨αStar, hαStar, rfl⟩))⟩

end UnscaledCounterexample

end Papers.arxiv_2602_24225
