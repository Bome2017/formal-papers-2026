module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustín Muñoz González, "Complex Markets
   and Mean Field Games: Beyond Basic Models", arXiv:2603.17539 (v1),
   https://arxiv.org/abs/2603.17539. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_17539.MajorMinorWitnessSetup

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.Process.TimeIntegral

/-!
# Representative Trader and Mean-Field Consistency Witnesses on `MultiWienerSpace (Fin 5)`

Constructs genuinely non-degenerate intended-domain witnesses on `MultiWienerSpace (Fin 5)` for
Section 5 (`MFG_with_Dominating_Player.tex`) of Agustín Muñoz González, *Complex Markets and
Mean Field Games: Beyond Basic Models* (`arXiv:2603.17539v1`), covering conditional joint laws
and repaired and printed Problems 1--2 (representative trader optimality and mean-field
consistency).

## Main declarations

* `Papers.«arxiv-2603.17539».exists_nonDirac_condJointLaw_multiWienerSpace`: `condJointLaw` matching
  `condJointProb` `P`-a.e. with `P`-a.s. non-Dirac state marginal.
* `Papers.«arxiv-2603.17539».exists_repAgentTrueOptimal_and_fixedPoint_multiWienerSpace`: repaired
  Problem 1 + Problem 2 consistency witness (`σ = 1 ≠ 0`, `σ₁ = 1 ≠ 0`, `u₁ ≡ 1/2`).
* `Papers.«arxiv-2603.17539».exists_repAgentOptimal_and_fixedPoint_multiWienerSpace`: printed
  Problem 1 + Problem 2 consistency witness (`σ = 1 ≠ 0`, `σ₁ = 1 ≠ 0`, `u₁(s) = (1/2) exp(-3s)`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2603_17539

/-! ### 1. Private Helpers for Representative Trader Witnesses -/

private abbrev Ω5 := MultiWienerSpace (Fin 5)
private noncomputable abbrev P5 : Measure Ω5 := multiWienerMeasure (Fin 5)
private noncomputable abbrev ℱ5 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω5) :=
  multiWienerFiltration (Fin 5)
private abbrev A1 : Set ℝ := Set.Icc (-1 : ℝ) 1
private abbrev aHalf : A1 := ⟨1 / 2, by norm_num, by norm_num⟩
private abbrev uHalf : ℝ≥0 → Ω5 → ℝ := fun _ _ ↦ 1 / 2
private abbrev XHalf : ℝ≥0 → Ω5 → EuclideanSpace ℝ (Fin 1) :=
  fun t ω ↦ realToEuclidOne (baseTraderEth (fun _ ↦ 1) uHalf 1 (multiWienerCoord 1) t ω)
private abbrev UHalf : ℝ≥0 → Ω5 → A1 := fun _ _ ↦ aHalf

private lemma isStronglyProgressive_timeFn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    IsStronglyProgressive ℱ (fun s _ ↦ f s) := fun T ↦ by
  let _ : MeasurableSpace Ω := ℱ T
  exact ((hf.comp continuous_subtype_val).measurable.comp measurable_fst).stronglyMeasurable

private lemma exp_neg_three_half_mem (s : ℝ≥0) :
    (1 / 2 : ℝ) * Real.exp (-3 * (s : ℝ)) ∈ A1 := by
  have hp : 0 ≤ (1 / 2 : ℝ) * Real.exp (-3 * (s : ℝ)) := by positivity
  have hl : (1 / 2 : ℝ) * Real.exp (-3 * (s : ℝ)) ≤ 1 := by
    linarith [Real.exp_le_one_iff.mpr (by linarith [s.coe_nonneg] : -3 * (s : ℝ) ≤ 0)]
  exact ⟨by linarith, hl⟩

private lemma integrable_sq_integral_Ioc_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {u v : ℝ≥0 → Ω → ℝ}
    (hu : IsAdmissibleControl ℱ A1 u) (hv : IsAdmissibleControl ℱ A1 v) :
    Integrable (fun ω ↦ ∫ s in Set.Ioc 0 (1 : ℝ≥0), (u s ω - v s ω) ^ 2 ∂nnvolume) P := by
  have hsub_p := isStronglyProgressive_pow (hu.1.sub hv.1) 2
  have hb : ∀ t ∈ Set.Ioc 0 (1 : ℝ≥0), ∀ ω, |(u t ω - v t ω) ^ 2| ≤ (4 : ℝ) := fun t _ ω ↦ by
    rw [abs_pow]
    have hle : |u t ω - v t ω| ≤ 2 := (abs_sub _ _).trans
      (by linarith [abs_le.mpr (hu.2 t ω), abs_le.mpr (hv.2 t ω)])
    nlinarith [abs_nonneg (u t ω - v t ω)]
  refine (integrable_const (4 : ℝ)).mono'
    (stronglyMeasurable_integral_Ioc_progressive hsub_p 1).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)]
  calc ∫ s in Set.Ioc 0 (1 : ℝ≥0), (u s ω - v s ω) ^ 2 ∂nnvolume
      ≤ ∫ _ in Set.Ioc 0 (1 : ℝ≥0), (4 : ℝ) ∂nnvolume :=
        setIntegral_mono_on (integrableOn_Ioc_of_progressive_bounded hsub_p 4 hb ω)
          (integrableOn_const (hs := by simp)) measurableSet_Ioc fun s hs ↦ by
            have h := hb s hs ω; rwa [abs_of_nonneg (sq_nonneg _)] at h
    _ = 4 := setIntegral_Ioc_zero_one_const 4

private lemma integral_Ioc_exp_neg_three (a b : ℝ≥0) (hab : a ≤ b) :
    (∫ t in Set.Ioc a b, Real.exp (-3 * (t : ℝ)) ∂nnvolume) =
      (Real.exp (-3 * (a : ℝ)) - Real.exp (-3 * (b : ℝ))) / 3 := by
  have hI (t : ℝ≥0) : (∫ s in Set.Ioc 0 t, Real.exp (-3 * (s : ℝ)) ∂nnvolume) =
      (1 - Real.exp (-3 * (t : ℝ))) / 3 := by
    rw [integral_Ioc_nnvolume_eq_intervalIntegral]
    have hcongr : (∫ x in (0 : ℝ)..(t : ℝ), Real.exp (-3 * (x.toNNReal : ℝ))) =
        ∫ x in (0 : ℝ)..(t : ℝ), Real.exp (-3 * x) := by
      refine intervalIntegral.integral_congr_ae (.of_forall fun x hx ↦ ?_)
      rw [Set.uIoc_of_le t.coe_nonneg] at hx
      rw [Real.coe_toNNReal x hx.1.le]
    have hD : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ -Real.exp (-3 * y) / 3)
        (Real.exp (-3 * x)) x :=
      fun x ↦ (((Real.hasDerivAt_exp (-3 * x)).comp x
        ((hasDerivAt_id x).const_mul (-3 : ℝ))).neg.div_const 3).congr_deriv (by ring)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (t : ℝ))
      (fun x _ ↦ hD x)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    rw [hcongr, hint]; simp only [mul_zero, Real.exp_zero]; ring
  have hunion : Set.Ioc (0 : ℝ≥0) b = Set.Ioc 0 a ∪ Set.Ioc a b :=
    (Set.Ioc_union_Ioc_eq_Ioc zero_le hab).symm
  have hint_b : IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (-3 * (s : ℝ)))
      (Set.Ioc 0 b) nnvolume :=
    ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).continuousOn
      ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsplit := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hint_b.mono_set (Set.Ioc_subset_Ioc_right hab))
    (hint_b.mono_set (Set.Ioc_subset_Ioc_left zero_le))
  rw [← hunion, hI b, hI a] at hsplit
  linarith

private lemma integral_Ioc_prod_swap_det_admissible {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {A : Set ℝ} {u : ℝ≥0 → Ω → ℝ}
    (hu : IsAdmissibleControl ℱ A u) (hA : Bornology.IsBounded A)
    {w : ℝ≥0 → ℝ} (hw : Continuous w) (ω : Ω) :
    (∫ t in Set.Ioc 0 (1 : ℝ≥0),
        w t * (∫ s in Set.Ioc 0 t, u s ω ∂nnvolume) ∂nnvolume) =
      ∫ s in Set.Ioc 0 (1 : ℝ≥0),
        (∫ t in Set.Ioc s (1 : ℝ≥0), w t ∂nnvolume) * u s ω ∂nnvolume := by
  let μ : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc 0 1)
  have hfin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  obtain ⟨C_u, hCu0, hCu⟩ := hu.exists_abs_le_of_isBounded hA
  obtain ⟨C_w, hCw⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).exists_bound_of_continuousOn
    hw.continuousOn
  let M_w : ℝ := max C_w 0
  have hMw0 : 0 ≤ M_w := le_max_right C_w 0
  let F : ℝ≥0 × ℝ≥0 → ℝ := fun p ↦ if p.2 ≤ p.1 then w p.1 * u p.2 ω else 0
  let Fc : ℝ≥0 × ℝ≥0 → ℝ := fun p ↦ if p.2 ≤ p.1 then w p.1 * u (min p.2 1) ω else 0
  have hFc_sm : StronglyMeasurable Fc := by
    let m1 : MeasurableSpace Ω := ℱ 1
    have hconst : @Measurable ℝ≥0 Ω inferInstance m1 (fun _ ↦ ω) := measurable_const
    have hclamp : Measurable (fun s : ℝ≥0 ↦ (⟨min s 1, min_le_right s 1⟩ : Set.Iic (1 : ℝ≥0))) :=
      (measurable_id.min measurable_const).subtype_mk
    have hprod_sm : StronglyMeasurable (fun p : ℝ≥0 × ℝ≥0 ↦ w p.1 * u (min p.2 1) ω) :=
      (hw.comp continuous_fst).stronglyMeasurable.mul
        (((hu.1 1).comp_measurable (hclamp.prodMk hconst)).comp_measurable measurable_snd)
    rw [show Fc = Set.indicator {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1}
      (fun p : ℝ≥0 × ℝ≥0 ↦ w p.1 * u (min p.2 1) ω) from
      funext fun ⟨t, s⟩ ↦ by simp [Fc, Set.indicator_apply]]
    exact hprod_sm.indicator (measurableSet_le measurable_snd measurable_fst)
  have hae_prod : ∀ᵐ p : ℝ≥0 × ℝ≥0 ∂(μ.prod μ),
      p.1 ∈ Set.Ioc (0 : ℝ≥0) 1 ∧ p.2 ∈ Set.Ioc (0 : ℝ≥0) 1 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ⟨ht, hs⟩
  have hF_int : Integrable F (μ.prod μ) := by
    refine (integrable_const (M_w * C_u)).mono'
      (hFc_sm.aestronglyMeasurable.congr (hae_prod.mono fun ⟨t, s⟩ hs ↦ by
        simp [F, Fc, min_eq_left hs.2.2])) (hae_prod.mono fun ⟨t, s⟩ ht ↦ ?_)
    change ‖F (t, s)‖ ≤ M_w * C_u
    dsimp only [F]; split_ifs
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hCw t ⟨zero_le, ht.1.2⟩).trans (le_max_left C_w 0))
        (hCu s ω) (abs_nonneg _) hMw0
    · rw [norm_zero]; exact mul_nonneg hMw0 hCu0
  have hlhs : (∫ t, (∫ s, F (t, s) ∂μ) ∂μ) =
      ∫ t in Set.Ioc 0 (1 : ℝ≥0), w t * (∫ s in Set.Ioc 0 t, u s ω ∂nnvolume) ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [show (fun s ↦ F (t, s)) = (Set.Iic t).indicator (fun s ↦ w t * u s ω) from
      funext fun s ↦ by simp [F, Set.indicator_apply],
      integral_indicator measurableSet_Iic, integral_const_mul]
    congr 1
    have hIic : Set.Iic t ∩ Set.Ioc 0 (1 : ℝ≥0) = Set.Ioc 0 t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ht.2⟩⟩
    rw [Measure.restrict_restrict measurableSet_Iic, hIic]
  have hrhs : (∫ s, (∫ t, F (t, s) ∂μ) ∂μ) =
      ∫ s in Set.Ioc 0 (1 : ℝ≥0), (∫ t in Set.Ioc s (1 : ℝ≥0),
        w t ∂nnvolume) * u s ω ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [show (fun t ↦ F (t, s)) = (Set.Ici s).indicator (fun t ↦ w t * u s ω) from
      funext fun t ↦ by simp [F, Set.indicator_apply],
      integral_indicator measurableSet_Ici, integral_mul_const]
    congr 1
    have hIci : Set.Ici s ∩ Set.Ioc 0 (1 : ℝ≥0) = Set.Icc s 1 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hs.1.trans_le h1, h2⟩⟩
    rw [Measure.restrict_restrict measurableSet_Ici, hIci,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  exact hlhs.symm.trans ((integral_integral_swap hF_int).trans hrhs)

private lemma hasFiniteMoment_diracProba {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (p : ℝ≥0∞) (x : α) :
    HasFiniteMoment p ((diracProba x : ProbabilityMeasure α) : Measure α) :=
  hasFiniteMoment_dirac p x

private lemma repAgent_printedCost_eq_quad
    (jointLaw : ℝ≥0 → Ω5 → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1) × A1))
    (hq_all : ∀ t ω, jointLawControlMarginal (jointLaw t ω) =
      diracProba ⟨(1 / 2 : ℝ) * Real.exp (-3 * (t : ℝ)), exp_neg_three_half_mem t⟩)
    (u₁' : ℝ≥0 → Ω5 → ℝ) (hu₁' : IsAdmissibleControl ℱ5 A1 u₁') :
    let u₁ : ℝ≥0 → Ω5 → ℝ := fun s _ ↦ (1 / 2 : ℝ) * Real.exp (-3 * (s : ℝ))
    let price : ℝ≥0 → Ω5 → ℝ := fun s _ ↦ Real.exp (-6 * (s : ℝ))
    let l : ℝ → ℝ := fun x ↦ (-(3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.exp (-3)) * x
    let c₀ : ℝ := -(7 / 8 : ℝ) - (1 / 8 : ℝ) *
      ∫ s in Set.Ioc 0 (1 : ℝ≥0), ((1 / 2 : ℝ) * Real.exp (-3 * (s : ℝ))) ^ 2 ∂nnvolume
    repAgentExpectedCost P5 1 4 2 (1 / 2) 1 (cpmmPoolValue 4) A1 (fun _ ↦ 1) 1
        (multiWienerCoord 1) (fun _ _ ↦ 0) price
        (fun t ω ↦ jointLawControlMarginal (jointLaw t ω)) l u₁' =
      c₀ + (1 / 8 : ℝ) * ∫ ω, (∫ s in Set.Ioc 0 (1 : ℝ≥0),
        (u₁' s ω - u₁ s ω) ^ 2 ∂nnvolume) ∂P5 := by
  dsimp only
  let u₁ : ℝ≥0 → Ω5 → ℝ := fun s _ ↦ (1 / 2 : ℝ) * Real.exp (-3 * (s : ℝ))
  let price : ℝ≥0 → Ω5 → ℝ := fun s _ ↦ Real.exp (-6 * (s : ℝ))
  let l : ℝ → ℝ := fun x ↦ (-(3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.exp (-3)) * x
  let c₀ : ℝ := -(7 / 8 : ℝ) - (1 / 8 : ℝ) *
    ∫ s in Set.Ioc 0 (1 : ℝ≥0), ((1 / 2 : ℝ) * Real.exp (-3 * (s : ℝ))) ^ 2 ∂nnvolume
  have hw_cont : Continuous (fun s : ℝ≥0 ↦ (1 / 2 : ℝ) * Real.exp (-3 * (s : ℝ))) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
  have hu₁_adm : IsAdmissibleControl ℱ5 A1 u₁ :=
    ⟨isStronglyProgressive_timeFn ℱ5 hw_cont, fun s _ ↦ exp_neg_three_half_mem s⟩
  have hlvr_eq : ∀ s ω, lvrIntensity 1 (cpmmPoolValue 4) (price s ω) =
      (1 / 2 : ℝ) * Real.exp (-3 * (s : ℝ)) := fun s _ ↦ by
    rw [lvrIntensity_cpmmPoolValue (by norm_num) (Real.exp_pos _)]
    have h4 : (4 : ℝ) * Real.exp (-6 * (s : ℝ)) = (2 * Real.exp (-3 * (s : ℝ))) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    change (1 ^ 2 / 4 : ℝ) * Real.sqrt (4 * Real.exp (-6 * (s : ℝ))) = _
    rw [h4, Real.sqrt_sq (by positivity)]; ring
  let W_term : Ω5 → ℝ := fun ω ↦
    (∫ t in Set.Ioc 0 (1 : ℝ≥0), -(3 / 4 : ℝ) * u₁ t ω * multiWienerCoord 1 t ω ∂nnvolume) +
    (-(3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.exp (-3)) * multiWienerCoord (κ := Fin 5) 1 1 ω
  have hrunner (ω : Ω5) : (∫ t in Set.Ioc 0 (1 : ℝ≥0),
      traderPrintedRunningPayoff 4 (1 / 2)
        (baseTraderEth (fun _ ↦ 1) u₁' 1 (multiWienerCoord 1) t ω)
        (lpAdjustedEthReserve 2 (fun _ _ ↦ 0) t ω) 0
        (meanFieldReserveImpact A1 1 (cpmmPoolValue 4) price
          (fun t ω ↦ jointLawControlMarginal (jointLaw t ω)) t ω)
        (controlMean A1 (jointLawControlMarginal (jointLaw t ω))) (u₁' t ω)
        (ammSlippage (u₁' t ω)
          (meanFieldPoolEthReserve A1 2 1 (cpmmPoolValue 4) (fun _ _ ↦ 0) price
            (fun t ω ↦ jointLawControlMarginal (jointLaw t ω)) t ω)) ∂nnvolume) +
      l (baseTraderEth (fun _ ↦ 1) u₁' 1 (multiWienerCoord 1) 1 ω) =
      c₀ + (1 / 8 : ℝ) * (∫ s in Set.Ioc 0 (1 : ℝ≥0), (u₁' s ω - u₁ s ω) ^ 2 ∂nnvolume) +
        W_term ω + 0 + 0 := by
    have hq_val (t : ℝ≥0) : controlMean A1 (jointLawControlMarginal (jointLaw t ω)) = u₁ t ω := by
      rw [hq_all t ω, controlMean_dirac]
    have hH0 (t : ℝ≥0) : meanFieldReserveImpact A1 1 (cpmmPoolValue 4) price
        (fun t ω ↦ jointLawControlMarginal (jointLaw t ω)) t ω = 0 := by
      rw [meanFieldReserveImpact_def, lvrProcess_apply]; simp_rw [hlvr_eq, hq_val]; ring
    have hswap := integral_Ioc_prod_swap_det_admissible hu₁' (Metric.isBounded_Icc (-1 : ℝ) 1)
      hw_cont ω
    have hint_exp : IntegrableOn (fun t ↦ -(3 / 4 : ℝ) * u₁ t ω) (Set.Ioc 0 (1 : ℝ≥0)) nnvolume :=
      (hw_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _
    have hint_S : IntegrableOn (fun t ↦ -(3 / 4 : ℝ) * (u₁ t ω *
        (∫ s in Set.Ioc 0 t, u₁' s ω ∂nnvolume))) (Set.Ioc 0 (1 : ℝ≥0)) nnvolume :=
      integrableOn_Ioc_of_progressive_bounded
        ((isStronglyProgressive_const ℱ5 (-(3 / 4 : ℝ))).mul
          (hu₁_adm.1.mul (hu₁'.1.integral_Ioc nnvolume 0))) (3 / 4 : ℝ)
        (fun t ht ω' ↦ by
          have h01 : (0 : ℝ) ≤ 1 := by norm_num
          have h034 : (0 : ℝ) ≤ 3 / 4 := by norm_num
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg h034]
          calc 3 / 4 * (|u₁ t ω'| * |∫ s in Set.Ioc 0 t, u₁' s ω' ∂nnvolume|)
              ≤ 3 / 4 * (1 * 1) := mul_le_mul_of_nonneg_left
                (mul_le_mul (abs_le.mpr (hu₁_adm.2 t ω'))
                  (abs_integral_Ioc_le_one hu₁' ht ω') (abs_nonneg _) h01) h034
            _ = 3 / 4 := by norm_num) ω
    have hint_W : IntegrableOn (fun t ↦ -(3 / 4 : ℝ) * u₁ t ω * multiWienerCoord 1 t ω)
        (Set.Ioc 0 (1 : ℝ≥0)) nnvolume :=
      ((continuous_const.mul hw_cont).mul
        (continuous_multiWienerCoord (κ := Fin 5) 1 ω)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hint_u1'_Ioc : IntegrableOn (fun s ↦ u₁' s ω) (Set.Ioc 0 (1 : ℝ≥0)) nnvolume :=
      hu₁'.integrableOn_Ioc (Metric.isBounded_Icc (-1 : ℝ) 1) 1 ω
    have hint_q : IntegrableOn (fun t ↦ (3 / 4 : ℝ) * u₁' t ω + (1 / 8 : ℝ) * (u₁' t ω) ^ 2)
        (Set.Ioc 0 (1 : ℝ≥0)) nnvolume :=
      (hint_u1'_Ioc.const_mul (3 / 4 : ℝ)).add
        ((integrableOn_Ioc_of_progressive_bounded (isStronglyProgressive_pow hu₁'.1 2) 1
          (fun t _ ω' ↦ by
            rw [abs_pow]
            nlinarith [abs_nonneg (u₁' t ω'), abs_le.mpr (hu₁'.2 t ω'), sq_abs (u₁' t ω')])
          ω).const_mul _)
    have hint_1 : (∫ t in Set.Ioc 0 (1 : ℝ≥0), -(3 / 4 : ℝ) * u₁ t ω ∂nnvolume) =
        -(1 / 8 : ℝ) + (1 / 8 : ℝ) * Real.exp (-3) := by
      change (∫ t in Set.Ioc 0 (1 : ℝ≥0),
        -(3 / 4 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-3 * (t : ℝ))) ∂nnvolume) = _
      rw [integral_const_mul, integral_const_mul, integral_Ioc_exp_neg_three 0 1 zero_le_one]
      simp only [NNReal.coe_zero, mul_zero, Real.exp_zero, NNReal.coe_one, mul_one]; ring
    have hint_2 : (∫ t in Set.Ioc 0 (1 : ℝ≥0),
        -(3 / 4 : ℝ) * (u₁ t ω * (∫ s in Set.Ioc 0 t, u₁' s ω ∂nnvolume)) ∂nnvolume) =
        ∫ s in Set.Ioc 0 (1 : ℝ≥0),
          (-(1 / 8 : ℝ) * Real.exp (-3 * (s : ℝ)) + (1 / 8 : ℝ) * Real.exp (-3)) *
            u₁' s ω ∂nnvolume := by
      rw [integral_const_mul, hswap, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      change -(3 / 4 : ℝ) * ((∫ t in Set.Ioc s (1 : ℝ≥0),
        (1 / 2 : ℝ) * Real.exp (-3 * (t : ℝ)) ∂nnvolume) * u₁' s ω) = _
      rw [integral_const_mul, integral_Ioc_exp_neg_three s 1 hs.2]
      simp only [NNReal.coe_one, mul_one]; ring
    have hint_lin2 : IntegrableOn (fun s : ℝ≥0 ↦
        (-(1 / 8 : ℝ) * Real.exp (-3 * (s : ℝ)) + (1 / 8 : ℝ) * Real.exp (-3)) * u₁' s ω)
        (Set.Ioc 0 (1 : ℝ≥0)) nnvolume :=
      (hint_u1'_Ioc.norm.const_mul (1 / 4 : ℝ)).mono'
        (((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul NNReal.continuous_coe))).add
          continuous_const).aestronglyMeasurable.mul hint_u1'_Ioc.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ by
          have h1p : 0 ≤ (1 / 2 : ℝ) * Real.exp (-3 * (s : ℝ)) := by positivity
          have h2p : 0 ≤ (1 / 2 : ℝ) * Real.exp (-3) := by positivity
          have h1 := (exp_neg_three_half_mem s).2
          have h2 := (exp_neg_three_half_mem 1).2
          simp only [NNReal.coe_one, mul_one] at h2
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          have hcoeff : |-(1 / 8 : ℝ) * Real.exp (-3 * (s : ℝ)) + (1 / 8 : ℝ) * Real.exp (-3)| ≤
              (1 / 4 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
          exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _))
    have hint_sub1 : IntegrableOn (fun s ↦ (u₁' s ω - u₁ s ω) ^ 2)
        (Set.Ioc 0 (1 : ℝ≥0)) nnvolume :=
      integrableOn_Ioc_of_progressive_bounded (isStronglyProgressive_pow (hu₁'.1.sub hu₁_adm.1) 2) 4
        (fun s _ ω' ↦ by
          rw [abs_pow]
          have hle : |u₁' s ω' - u₁ s ω'| ≤ 2 := (abs_sub _ _).trans
            (by linarith [abs_le.mpr (hu₁'.2 s ω'), abs_le.mpr (hu₁_adm.2 s ω')])
          nlinarith [abs_nonneg (u₁' s ω' - u₁ s ω')]) ω
    have hint_u1_sq : IntegrableOn (fun s ↦ -(1 / 8 : ℝ) * (u₁ s ω) ^ 2)
        (Set.Ioc 0 (1 : ℝ≥0)) nnvolume :=
      ((hw_cont.pow 2).const_mul (-(1 / 8 : ℝ))).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have heq_quad : (∫ s in Set.Ioc 0 (1 : ℝ≥0),
          (-(1 / 8 : ℝ) * Real.exp (-3 * (s : ℝ)) + (1 / 8 : ℝ) * Real.exp (-3)) *
            u₁' s ω ∂nnvolume) +
        (∫ t in Set.Ioc 0 (1 : ℝ≥0), (3 / 4 : ℝ) * u₁' t ω +
          (1 / 8 : ℝ) * (u₁' t ω) ^ 2 ∂nnvolume) +
        (-(3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.exp (-3)) *
          (∫ s in Set.Ioc 0 (1 : ℝ≥0), u₁' s ω ∂nnvolume) =
        -(1 / 8 : ℝ) * (∫ s in Set.Ioc 0 (1 : ℝ≥0), (u₁ s ω) ^ 2 ∂nnvolume) +
          (1 / 8 : ℝ) * ∫ s in Set.Ioc 0 (1 : ℝ≥0), (u₁' s ω - u₁ s ω) ^ 2 ∂nnvolume := by
      have ha12 : (∫ s in Set.Ioc 0 (1 : ℝ≥0),
            (-(1 / 8 : ℝ) * Real.exp (-3 * (s : ℝ)) + (1 / 8 : ℝ) * Real.exp (-3)) *
              u₁' s ω ∂nnvolume) +
          (∫ t in Set.Ioc 0 (1 : ℝ≥0), (3 / 4 : ℝ) * u₁' t ω +
            (1 / 8 : ℝ) * (u₁' t ω) ^ 2 ∂nnvolume) +
          (-(3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.exp (-3)) *
            (∫ s in Set.Ioc 0 (1 : ℝ≥0), u₁' s ω ∂nnvolume) =
          ∫ s in Set.Ioc 0 (1 : ℝ≥0),
            ((-(1 / 8 : ℝ) * Real.exp (-3 * (s : ℝ)) + (1 / 8 : ℝ) * Real.exp (-3)) * u₁' s ω +
              ((3 / 4 : ℝ) * u₁' s ω + (1 / 8 : ℝ) * (u₁' s ω) ^ 2) +
              (-(3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.exp (-3)) * u₁' s ω) ∂nnvolume := by
        rw [← integral_const_mul]
        exact (setIntegral_Ioc_add3 hint_lin2 hint_q
          (hint_u1'_Ioc.const_mul (-(3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.exp (-3)))
          (fun _ _ ↦ rfl)).symm
      have hrhs : -(1 / 8 : ℝ) * (∫ s in Set.Ioc 0 (1 : ℝ≥0), (u₁ s ω) ^ 2 ∂nnvolume) +
          (1 / 8 : ℝ) * (∫ s in Set.Ioc 0 (1 : ℝ≥0), (u₁' s ω - u₁ s ω) ^ 2 ∂nnvolume) =
          ∫ s in Set.Ioc 0 (1 : ℝ≥0),
            (-(1 / 8 : ℝ) * (u₁ s ω) ^ 2 + (1 / 8 : ℝ) * (u₁' s ω - u₁ s ω) ^ 2) ∂nnvolume := by
        rw [← integral_const_mul, ← integral_const_mul]
        exact (integral_add hint_u1_sq (hint_sub1.const_mul (1 / 8 : ℝ))).symm
      rw [ha12, hrhs]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      dsimp only [u₁]; ring
    have hsplit_run : (∫ t in Set.Ioc 0 (1 : ℝ≥0),
        traderPrintedRunningPayoff 4 (1 / 2)
          (baseTraderEth (fun _ ↦ 1) u₁' 1 (multiWienerCoord 1) t ω)
          (lpAdjustedEthReserve 2 (fun _ _ ↦ 0) t ω) 0
          (meanFieldReserveImpact A1 1 (cpmmPoolValue 4) price
            (fun t ω ↦ jointLawControlMarginal (jointLaw t ω)) t ω)
          (controlMean A1 (jointLawControlMarginal (jointLaw t ω))) (u₁' t ω)
          (ammSlippage (u₁' t ω)
            (meanFieldPoolEthReserve A1 2 1 (cpmmPoolValue 4) (fun _ _ ↦ 0) price
              (fun t ω ↦ jointLawControlMarginal (jointLaw t ω)) t ω)) ∂nnvolume) =
        (∫ t in Set.Ioc 0 (1 : ℝ≥0), -(3 / 4 : ℝ) * u₁ t ω ∂nnvolume) +
        (∫ t in Set.Ioc 0 (1 : ℝ≥0),
          -(3 / 4 : ℝ) * (u₁ t ω * (∫ s in Set.Ioc 0 t, u₁' s ω ∂nnvolume)) ∂nnvolume) +
        (∫ t in Set.Ioc 0 (1 : ℝ≥0),
          (-(3 / 4 : ℝ) * u₁ t ω * multiWienerCoord 1 t ω +
            ((3 / 4 : ℝ) * u₁' t ω + (1 / 8 : ℝ) * (u₁' t ω) ^ 2)) ∂nnvolume) := by
      refine setIntegral_Ioc_add3 hint_exp hint_S (hint_W.add hint_q) fun t _ ↦ ?_
      have hXadj2 : lpAdjustedEthReserve 2 (fun _ _ ↦ 0) t ω = 2 := by
        simp [lpAdjustedEthReserve_def]
      have hpool2 : meanFieldPoolEthReserve A1 2 1 (cpmmPoolValue 4)
          (fun _ _ ↦ 0) price (fun t ω ↦ jointLawControlMarginal (jointLaw t ω)) t ω = 2 := by
        rw [meanFieldPoolEthReserve_def, hXadj2, hH0 t, add_zero]
      rw [hq_val t, hH0 t, hXadj2, hpool2, traderPrintedRunningPayoff_def,
        lpPriceKernel_def, ammSlippage_def, ammMidPriceFactor_def, baseTraderEth_def]
      dsimp only [u₁]; ring
    have hsplit_Wq : (∫ t in Set.Ioc 0 (1 : ℝ≥0),
        (-(3 / 4 : ℝ) * u₁ t ω * multiWienerCoord 1 t ω +
          ((3 / 4 : ℝ) * u₁' t ω + (1 / 8 : ℝ) * (u₁' t ω) ^ 2)) ∂nnvolume) =
        (∫ t in Set.Ioc 0 (1 : ℝ≥0), -(3 / 4 : ℝ) * u₁ t ω * multiWienerCoord 1 t ω ∂nnvolume) +
        (∫ t in Set.Ioc 0 (1 : ℝ≥0),
          (3 / 4 : ℝ) * u₁' t ω + (1 / 8 : ℝ) * (u₁' t ω) ^ 2 ∂nnvolume) :=
      integral_add hint_W hint_q
    have hl : l (baseTraderEth (fun _ ↦ 1) u₁' 1 (multiWienerCoord 1) 1 ω) =
        (-(3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.exp (-3)) +
          (-(3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.exp (-3)) *
            (∫ s in Set.Ioc 0 (1 : ℝ≥0), u₁' s ω ∂nnvolume) +
          (-(3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.exp (-3)) * multiWienerCoord 1 1 ω := by
      simp only [l, baseTraderEth_def, one_mul]; ring
    rw [hsplit_run, hsplit_Wq, hint_1, hint_2, hl]
    have hre : (-(1 / 8 : ℝ) + (1 / 8 : ℝ) * Real.exp (-3)) +
        (∫ s in Set.Ioc 0 (1 : ℝ≥0),
          (-(1 / 8 : ℝ) * Real.exp (-3 * (s : ℝ)) + (1 / 8 : ℝ) * Real.exp (-3)) *
            u₁' s ω ∂nnvolume) +
        ((∫ t in Set.Ioc 0 (1 : ℝ≥0), -(3 / 4 : ℝ) * u₁ t ω * multiWienerCoord 1 t ω ∂nnvolume) +
          (∫ t in Set.Ioc 0 (1 : ℝ≥0),
            (3 / 4 : ℝ) * u₁' t ω + (1 / 8 : ℝ) * (u₁' t ω) ^ 2 ∂nnvolume)) +
        ((-(3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.exp (-3)) +
          (-(3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.exp (-3)) *
            (∫ s in Set.Ioc 0 (1 : ℝ≥0), u₁' s ω ∂nnvolume) +
          (-(3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.exp (-3)) * multiWienerCoord 1 1 ω) =
        -(7 / 8 : ℝ) + ((∫ s in Set.Ioc 0 (1 : ℝ≥0),
            (-(1 / 8 : ℝ) * Real.exp (-3 * (s : ℝ)) + (1 / 8 : ℝ) * Real.exp (-3)) *
              u₁' s ω ∂nnvolume) +
          (∫ t in Set.Ioc 0 (1 : ℝ≥0),
            (3 / 4 : ℝ) * u₁' t ω + (1 / 8 : ℝ) * (u₁' t ω) ^ 2 ∂nnvolume) +
          (-(3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.exp (-3)) *
            (∫ s in Set.Ioc 0 (1 : ℝ≥0), u₁' s ω ∂nnvolume)) + W_term ω := by
      dsimp only [W_term]; ring
    rw [hre, heq_quad]; dsimp only [c₀, u₁]; ring
  have hW_int := integral_Ioc_mul_wienerCoord_eq_zero_gen (k₀ := 1)
    (f := fun t _ ↦ -(3 / 4 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-3 * (t : ℝ))))
    (isStronglyProgressive_timeFn ℱ5 (continuous_const.mul hw_cont))
    (fun t _ _ ↦ by
      have hp : 0 ≤ (1 / 2 : ℝ) * Real.exp (-3 * (t : ℝ)) := by positivity
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4), abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (exp_neg_three_half_mem t).2 (by norm_num))
    (fun t _ ↦ by
      rw [integral_mul_const,
        (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 5) 1).integral_eval t, zero_mul])
  have hW1_int : Integrable (fun ω ↦ ∫ t in Set.Ioc 0 (1 : ℝ≥0),
      -(3 / 4 : ℝ) * u₁ t ω * multiWienerCoord (κ := Fin 5) 1 t ω ∂nnvolume) P5 :=
    hW_int.1.congr (.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Ioc fun t _ ↦
      mul_comm _ _)
  have hW2_int : Integrable (fun ω ↦ (-(3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.exp (-3)) *
      multiWienerCoord (κ := Fin 5) 1 1 ω) P5 :=
    ((isFilteredPreBrownianReal_multiWienerCoord 1).integrable_eval 1).const_mul _
  have hEW_term : (∫ ω, W_term ω ∂P5) = 0 := by
    have h1_eq : (∫ ω, (∫ t in Set.Ioc 0 (1 : ℝ≥0),
        -(3 / 4 : ℝ) * u₁ t ω * multiWienerCoord (κ := Fin 5) 1 t ω ∂nnvolume) ∂P5) = 0 := by
      rw [show (fun ω ↦ ∫ t in Set.Ioc 0 (1 : ℝ≥0),
          -(3 / 4 : ℝ) * u₁ t ω * multiWienerCoord (κ := Fin 5) 1 t ω ∂nnvolume) =
          fun ω ↦ ∫ t in Set.Ioc 0 (1 : ℝ≥0), multiWienerCoord (κ := Fin 5) 1 t ω *
            (-(3 / 4 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-3 * (t : ℝ)))) ∂nnvolume from
          funext fun ω ↦ setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ mul_comm _ _]
      exact hW_int.2
    have h2_eq : (∫ ω, (-(3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.exp (-3)) *
        multiWienerCoord (κ := Fin 5) 1 1 ω ∂P5) = 0 := by
      rw [integral_const_mul, (isFilteredPreBrownianReal_multiWienerCoord 1).integral_eval 1,
        mul_zero]
    exact (integral_add hW1_int hW2_int).trans (by rw [h1_eq, h2_eq, add_zero])
  change ∫ ω, _ ∂P5 = _
  rw [integral_add_four_eq_const_add P5 c₀ hrunner
    ((integrable_sq_integral_Ioc_sub (P := P5) hu₁' hu₁_adm).const_mul (1 / 8 : ℝ))
    (hW1_int.add hW2_int) (integrable_zero _ _ _) (integrable_zero _ _ _)
    hEW_term (integral_zero (G := ℝ) (μ := P5)) (integral_zero (G := ℝ) (μ := P5)),
    integral_const_mul]

/-! ### 2. Representative Trader and Mean-Field Consistency Witness Theorems -/

/-- **Witness 4: Non-Dirac conditional joint and state laws on `MultiWienerSpace (Fin 5)`**. -/
theorem exists_nonDirac_condJointLaw_multiWienerSpace :
    let Ω := MultiWienerSpace (Fin 5); let P := multiWienerMeasure (Fin 5)
    let ℱ := multiWienerFiltration (Fin 5); let ℱ₀ := wienerMajorFiltration
    let A : Set ℝ := Set.Icc (-1 : ℝ) 1
    let a₁ : A := ⟨1 / 2, by norm_num, by norm_num⟩
    let u₁ : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1 / 2
    let X₁_real : ℝ≥0 → Ω → ℝ := baseTraderEth (fun _ ↦ 1) u₁ 1 (multiWienerCoord 1)
    let X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ realToEuclidOne (X₁_real t ω)
    let U₁ : ℝ≥0 → Ω → A := fun _ _ ↦ a₁
    ∃ (hX : ∀ t, Measurable (X₁ t)) (hU : ∀ t, Measurable (U₁ t)),
      Nontrivial Ω ∧ StandardBorelSpace Ω ∧ IsProbabilityMeasure P ∧
        (∀ t, ℱ₀ t ≤ ℱ t) ∧ IsAdmissibleControl ℱ A u₁ ∧
        (∀ t, ∀ᵐ ω ∂P,
          (condJointLaw P ℱ₀ a₁ X₁ U₁ hX hU t ω :
            ProbabilityMeasure (EuclideanSpace ℝ (Fin 1) × A)) =
              condJointProb P ℱ₀ X₁ U₁ hX hU t ω) ∧
        ∀ᵐ ω ∂P, ∀ y : EuclideanSpace ℝ (Fin 1),
          ((jointLawStateMarginal (condJointLaw P ℱ₀ a₁ X₁ U₁ hX hU 1 ω) :
            ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1))) ≠ Measure.dirac y := by
  dsimp only
  have hnt : Nontrivial Ω5 := ⟨fun _ _ ↦ 0, fun _ _ ↦ 1, fun h ↦ by
    have h01 := congrArg (fun ω : Ω5 ↦ ω 0 0 0) h; norm_num at h01⟩
  obtain ⟨hjl, -, -, -, hnd⟩ := w_jointLaw_facts
  exact ⟨witness_baseTraderEth_measurable _ (fun _ _ ↦ rfl), fun _ ↦ measurable_const,
    hnt, inferInstance, inferInstance, wienerMajorFiltration_le_multi,
    IsAdmissibleControl.const aHalf.2, hjl, hnd⟩

/-- **Witness 5: Repaired Problem 1 + Problem 2 consistency witness on `MultiWienerSpace (Fin 5)`**
with `σ = 1 ≠ 0`, `σ₁ = 1 ≠ 0`, `u₁ ≡ 1/2`, `lvrProcess = 1/2 > 0`, Dirac control marginal, and
`P`-a.s. non-Dirac state law. -/
theorem exists_repAgentTrueOptimal_and_fixedPoint_multiWienerSpace :
    let Ω := MultiWienerSpace (Fin 5)
    let P := multiWienerMeasure (Fin 5)
    let ℱ := multiWienerFiltration (Fin 5); let ℱ₀ := wienerMajorFiltration
    let A : Set ℝ := Set.Icc (-1 : ℝ) 1
    let a₁ : A := ⟨1 / 2, by norm_num, by norm_num⟩
    let u₀ : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 0
    let price : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1
    let l : ℝ → ℝ := fun x ↦ -(3 / 8 : ℝ) * x
    let u₁ : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1 / 2
    let X₁_real : ℝ≥0 → Ω → ℝ := baseTraderEth (fun _ ↦ 1) u₁ 1 (multiWienerCoord 1)
    let X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ realToEuclidOne (X₁_real t ω)
    let U₁ : ℝ≥0 → Ω → A := fun _ _ ↦ a₁
    ∃ (hX : ∀ t, Measurable (X₁ t)) (hU : ∀ t, Measurable (U₁ t)),
      let jointLaw := condJointLaw P ℱ₀ a₁ X₁ U₁ hX hU
      IsMeanFieldTrueConsistency P ℱ ℱ₀ 1 4 2 (1 / 2) 1 (cpmmPoolValue 4) A
        (fun _ ↦ 1) 1 (multiWienerCoord 1) u₀ price l u₁ jointLaw ∧
        (∀ ω, 0 < lvrProcess 1 (cpmmPoolValue 4) price 1 ω) ∧
        (∀ t ω, jointLawControlMarginal (jointLaw t ω) = diracProba a₁) ∧
        ∀ᵐ ω ∂P, ∀ y : EuclideanSpace ℝ (Fin 1),
          ((jointLawStateMarginal (jointLaw 1 ω) :
            ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1))) ≠ Measure.dirac y := by
  dsimp only
  let u₀ : ℝ≥0 → Ω5 → ℝ := fun _ _ ↦ 0
  let price : ℝ≥0 → Ω5 → ℝ := fun _ _ ↦ 1
  let l : ℝ → ℝ := fun x ↦ -(3 / 8 : ℝ) * x
  have hX : ∀ t : ℝ≥0, Measurable (XHalf t) :=
    witness_baseTraderEth_measurable uHalf (fun _ _ ↦ rfl)
  have hU : ∀ _t : ℝ≥0, Measurable (UHalf _t) := fun _ ↦ measurable_const
  let jl := condJointLaw P5 wienerMajorFiltration aHalf XHalf UHalf hX hU
  obtain ⟨hjl, hq, hmean, hH0, hnd⟩ := w_jointLaw_facts
  have hcost_eq (u₁' : ℝ≥0 → Ω5 → ℝ) (hu₁' : IsAdmissibleControl ℱ5 A1 u₁') :
      repAgentTrueExpectedCost P5 1 4 2 (1 / 2) 1 (cpmmPoolValue 4) A1 (fun _ ↦ 1) 1
        (multiWienerCoord 1) u₀ price (fun t ω ↦ jointLawControlMarginal (jl t ω)) l u₁' =
        -(17 / 32 : ℝ) +
          (5 / 8 : ℝ) * ∫ ω, (∫ s in Set.Ioc 0 (1 : ℝ≥0), (u₁' s ω - 1 / 2) ^ 2 ∂nnvolume) ∂P5 :=
    by
    have hrunner (ω : Ω5) : (∫ t in Set.Ioc 0 (1 : ℝ≥0),
        traderTrueRunningPayoff 4 (1 / 2)
          (baseTraderEth (fun _ ↦ 1) u₁' 1 (multiWienerCoord 1) t ω)
          (lpAdjustedEthReserve 2 u₀ t ω) (u₀ t ω)
          (meanFieldReserveImpact A1 1 (cpmmPoolValue 4) price
            (fun t ω ↦ jointLawControlMarginal (jl t ω)) t ω)
          (controlMean A1 (jointLawControlMarginal (jl t ω)))
          (lvrIntensity 1 (cpmmPoolValue 4) (price t ω)) (u₁' t ω)
          (ammSlippage (u₁' t ω)
            (meanFieldPoolEthReserve A1 2 1 (cpmmPoolValue 4) u₀ price
              (fun t ω ↦ jointLawControlMarginal (jl t ω)) t ω)) ∂nnvolume) +
        l (baseTraderEth (fun _ ↦ 1) u₁' 1 (multiWienerCoord 1) 1 ω) =
        -(17 / 32 : ℝ) +
          (5 / 8 : ℝ) * (∫ s in Set.Ioc 0 (1 : ℝ≥0), (u₁' s ω - 1 / 2) ^ 2 ∂nnvolume) +
          -(3 / 8 : ℝ) * multiWienerCoord 1 1 ω + 0 + 0 := by
      have hint_sub_sq : IntegrableOn (fun s ↦ (u₁' s ω - 1 / 2) ^ 2)
          (Set.Ioc 0 (1 : ℝ≥0)) nnvolume :=
        integrableOn_Ioc_of_progressive_bounded
          (isStronglyProgressive_pow (hu₁'.1.sub (isStronglyProgressive_const ℱ5 (1 / 2))) 2) 4
          (fun s _ ω' ↦ by
            have hhalf : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
            rw [abs_pow]
            have hle : |u₁' s ω' - 1 / 2| ≤ 2 := (abs_sub _ _).trans
              (by linarith [abs_le.mpr (hu₁'.2 s ω'), hhalf])
            nlinarith [abs_nonneg (u₁' s ω' - 1 / 2), sq_abs (u₁' s ω' - 1 / 2)]) ω
      have hint_c : IntegrableOn (fun _ : ℝ≥0 ↦ -(5 / 32 : ℝ)) (Set.Ioc 0 (1 : ℝ≥0)) nnvolume :=
        integrableOn_const (hs := by simp)
      have hint_u : IntegrableOn (fun s ↦ (3 / 8 : ℝ) * u₁' s ω) (Set.Ioc 0 (1 : ℝ≥0)) nnvolume :=
        (hu₁'.integrableOn_Ioc (Metric.isBounded_Icc (-1 : ℝ) 1) 1 ω).const_mul _
      have hsplit : (∫ t in Set.Ioc 0 (1 : ℝ≥0),
          traderTrueRunningPayoff 4 (1 / 2)
            (baseTraderEth (fun _ ↦ 1) u₁' 1 (multiWienerCoord 1) t ω)
            (lpAdjustedEthReserve 2 u₀ t ω) (u₀ t ω)
            (meanFieldReserveImpact A1 1 (cpmmPoolValue 4) price
              (fun t ω ↦ jointLawControlMarginal (jl t ω)) t ω)
            (controlMean A1 (jointLawControlMarginal (jl t ω)))
            (lvrIntensity 1 (cpmmPoolValue 4) (price t ω)) (u₁' t ω)
            (ammSlippage (u₁' t ω)
              (meanFieldPoolEthReserve A1 2 1 (cpmmPoolValue 4) u₀ price
                (fun t ω ↦ jointLawControlMarginal (jl t ω)) t ω)) ∂nnvolume) =
          (∫ _ in Set.Ioc 0 (1 : ℝ≥0), -(5 / 32 : ℝ) ∂nnvolume) +
          (∫ s in Set.Ioc 0 (1 : ℝ≥0), (3 / 8 : ℝ) * u₁' s ω ∂nnvolume) +
          (∫ s in Set.Ioc 0 (1 : ℝ≥0), (5 / 8 : ℝ) * (u₁' s ω - 1 / 2) ^ 2 ∂nnvolume) := by
        have ha1 := integral_add (hint_c.add hint_u) (hint_sub_sq.const_mul (5 / 8 : ℝ))
        have ha2 := integral_add hint_c hint_u
        dsimp only [Pi.add_apply] at ha1 ha2
        refine (setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_).trans
          (ha1.trans (congrArg (· + _) ha2))
        have hXadj2 : lpAdjustedEthReserve 2 u₀ t ω = 2 := by simp [lpAdjustedEthReserve_def, u₀]
        have hpool2 : meanFieldPoolEthReserve A1 2 1 (cpmmPoolValue 4) u₀ price
            (fun t ω ↦ jointLawControlMarginal (jl t ω)) t ω = 2 := by
          rw [meanFieldPoolEthReserve_def, hXadj2, hH0 t ω, add_zero]
        rw [hmean t ω, hH0 t ω, hXadj2, hpool2,
          lvr_const_one_eq_half, traderTrueRunningPayoff_def, ammPriceDrift_def,
          lpPriceKernel_def, ammSlippage_def, ammMidPriceFactor_def]
        dsimp only [u₀]; ring
      rw [hsplit, setIntegral_Ioc_zero_one_const, integral_const_mul, integral_const_mul]
      simp only [l, baseTraderEth_def, one_mul]; ring
    have hint_W : Integrable (fun ω : Ω5 ↦ -(3 / 8 : ℝ) * multiWienerCoord (κ := Fin 5) 1 1 ω) P5 :=
      ((isFilteredPreBrownianReal_multiWienerCoord 1).integrable_eval 1).const_mul _
    have hEW : (∫ ω, -(3 / 8 : ℝ) * multiWienerCoord (κ := Fin 5) 1 1 ω ∂P5) = 0 := by
      rw [integral_const_mul, (isFilteredPreBrownianReal_multiWienerCoord 1).integral_eval 1,
        mul_zero]
    change ∫ ω, _ ∂P5 = _
    rw [integral_add_four_eq_const_add P5 (-(17 / 32 : ℝ)) hrunner
      ((integrable_sq_integral_Ioc_sub (P := P5) hu₁' (IsAdmissibleControl.const aHalf.2)).const_mul
        (5 / 8 : ℝ))
      hint_W (integrable_zero _ _ _) (integrable_zero _ _ _) hEW
      (integral_zero (G := ℝ) (μ := P5)) (integral_zero (G := ℝ) (μ := P5)),
      integral_const_mul]
  have hopt : IsRepAgentTrueOptimal P5 ℱ5 1 4 2 (1 / 2) 1 (cpmmPoolValue 4) A1 (fun _ ↦ 1) 1
      (multiWienerCoord 1) u₀ price (fun t ω ↦ jointLawControlMarginal (jl t ω)) l uHalf := by
    refine ⟨IsAdmissibleControl.const aHalf.2, fun u₁' hu₁' ↦ ?_⟩
    rw [hcost_eq uHalf (IsAdmissibleControl.const aHalf.2), hcost_eq u₁' hu₁']
    have hz : (5 / 8 : ℝ) * ∫ ω,
        (∫ s in Set.Ioc 0 (1 : ℝ≥0), (uHalf s ω - 1 / 2) ^ 2 ∂nnvolume) ∂P5 = 0 := by
      simp [uHalf]
    rw [hz, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (integral_nonneg_of_ae
      (.of_forall fun ω ↦ setIntegral_nonneg measurableSet_Ioc fun s _ ↦ sq_nonneg _)))
  refine ⟨hX, hU, ⟨hopt, fun t ↦ ?_⟩, lvr_const_one_pos, hq, hnd⟩
  filter_upwards [hjl t] with ω hω
  rw [hω, condJointProb_toMeasure,
    Measure.map_map (measurable_id.prodMap measurable_subtype_coe) ((hX t).prodMk (hU t))]
  rfl

/-- **Witness 6: Printed Problem 1 + Problem 2 consistency witness on `MultiWienerSpace (Fin 5)`**
with `σ = 1 ≠ 0`, `σ₁ = 1 ≠ 0`, `u₁(s) = (1/2) * exp(-3 s)`, and `price(s) = exp(-6 s)`. The
conditional joint law `jointLaw` agrees `P`-a.e. with `condJointLaw P ℱ₀ a₀ X₁ U₁ hX hU` at every
`t ≥ 0`. -/
theorem exists_repAgentOptimal_and_fixedPoint_multiWienerSpace :
    let Ω := MultiWienerSpace (Fin 5)
    let P := multiWienerMeasure (Fin 5)
    let ℱ := multiWienerFiltration (Fin 5)
    let ℱ₀ := wienerMajorFiltration
    let A : Set ℝ := Set.Icc (-1 : ℝ) 1
    let a₀ : A := ⟨0, by norm_num, by norm_num⟩
    let u₀ : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 0
    let price : ℝ≥0 → Ω → ℝ := fun s _ ↦ Real.exp (-6 * (s : ℝ))
    let l : ℝ → ℝ := fun x ↦ (-(3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.exp (-3)) * x
    let u₁ : ℝ≥0 → Ω → ℝ := fun s _ ↦ (1 / 2 : ℝ) * Real.exp (-3 * (s : ℝ))
    let X₁_real : ℝ≥0 → Ω → ℝ := baseTraderEth (fun _ ↦ 1) u₁ 1 (multiWienerCoord 1)
    let X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ realToEuclidOne (X₁_real t ω)
    let U₁ : ℝ≥0 → Ω → A := fun s _ ↦ ⟨u₁ s (fun _ _ ↦ 0), by
      dsimp only [u₁]
      have hp : 0 ≤ (1 / 2 : ℝ) * Real.exp (-3 * (s : ℝ)) := by positivity
      have hl : (1 / 2 : ℝ) * Real.exp (-3 * (s : ℝ)) ≤ 1 := by
        linarith [Real.exp_le_one_iff.mpr (by linarith [s.coe_nonneg] : -3 * (s : ℝ) ≤ 0)]
      exact ⟨by linarith, hl⟩⟩
    ∃ (hX : ∀ t, Measurable (X₁ t)) (hU : ∀ t, Measurable (U₁ t))
      (jointLaw : ℝ≥0 → Ω → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1) × A)),
      (∀ t, ∀ᵐ ω ∂P, jointLaw t ω = condJointLaw P ℱ₀ a₀ X₁ U₁ hX hU t ω) ∧
      IsMeanFieldConsistency P ℱ ℱ₀ 1 4 2 (1 / 2) 1 (cpmmPoolValue 4) A
        (fun _ ↦ 1) 1 (multiWienerCoord 1) u₀ price l u₁ jointLaw ∧
        (∀ ω, 0 < lvrProcess 1 (cpmmPoolValue 4) price 1 ω) ∧
        ∀ᵐ ω ∂P, ∀ y : EuclideanSpace ℝ (Fin 1),
          ((jointLawStateMarginal (jointLaw 1 ω) :
            ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1))) ≠ Measure.dirac y := by
  dsimp only
  let ℱ₀ := wienerMajorFiltration
  let a₀ : A1 := ⟨0, by norm_num, by norm_num⟩
  let u₀ : ℝ≥0 → Ω5 → ℝ := fun _ _ ↦ 0
  let price : ℝ≥0 → Ω5 → ℝ := fun s _ ↦ Real.exp (-6 * (s : ℝ))
  let l : ℝ → ℝ := fun x ↦ (-(3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.exp (-3)) * x
  let u₁ : ℝ≥0 → Ω5 → ℝ := fun s _ ↦ (1 / 2 : ℝ) * Real.exp (-3 * (s : ℝ))
  let u₁_det : ℝ≥0 → A1 := fun s ↦ ⟨u₁ s (fun _ _ ↦ 0), exp_neg_three_half_mem s⟩
  let X₁ : ℝ≥0 → Ω5 → EuclideanSpace ℝ (Fin 1) :=
    fun t ω ↦ realToEuclidOne (baseTraderEth (fun _ ↦ 1) u₁ 1 (multiWienerCoord 1) t ω)
  let U₁ : ℝ≥0 → Ω5 → A1 := fun s _ ↦ u₁_det s
  have hX_meas : ∀ t, Measurable (X₁ t) := witness_baseTraderEth_measurable u₁ (fun _ _ ↦ rfl)
  have hU_meas : ∀ t, Measurable (U₁ t) := fun _ ↦ measurable_const
  have hXL2 : ∀ t, MemLp (X₁ t) 2 P5 := witness_baseTraderEth_memLp u₁ (fun _ _ ↦ rfl)
  classical
  let jointLaw : ℝ≥0 → Ω5 → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1) × A1) := fun t ω ↦
    if h : HasFiniteMoment 2
        ((condJointProb P5 ℱ₀ X₁ U₁ hX_meas hU_meas t ω :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin 1) × A1)) :
          Measure (EuclideanSpace ℝ (Fin 1) × A1)) then
      WassersteinSpace.mk (condJointProb P5 ℱ₀ X₁ U₁ hX_meas hU_meas t ω) h
    else
      WassersteinSpace.mk (diracProba (0, u₁_det t))
        (hasFiniteMoment_diracProba 2 (0, u₁_det t))
  have hae_fin : ∀ t, ∀ᵐ ω ∂P5, HasFiniteMoment 2
      ((condJointProb P5 ℱ₀ X₁ U₁ hX_meas hU_meas t ω :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 1) × A1)) :
        Measure (EuclideanSpace ℝ (Fin 1) × A1)) := fun t ↦
    ae_hasFiniteMoment_condJointProb P5 ℱ₀ a₀ (Metric.isBounded_Icc (-1 : ℝ) 1)
      X₁ U₁ hX_meas hU_meas hXL2 t
  have hjl_eq_cond : ∀ t, ∀ᵐ ω ∂P5,
      jointLaw t ω = condJointLaw P5 ℱ₀ a₀ X₁ U₁ hX_meas hU_meas t ω := fun t ↦ by
    filter_upwards [hae_fin t] with ω hmom
    have hmom' : HasFiniteMoment 2
        ((condJointProb P5 ℱ₀ X₁ U₁ hX_meas hU_meas t ω :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin 1) × A1)) :
          Measure (EuclideanSpace ℝ (Fin 1) × A1)) := hmom
    refine WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
    have h1 : (jointLaw t ω : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1) × A1)) =
        condJointProb P5 ℱ₀ X₁ U₁ hX_meas hU_meas t ω := by
      change (if h' : _ then _ else _ : WassersteinSpace 2 _).toProbabilityMeasure = _
      rw [dite_eq_left hmom', WassersteinSpace.coe_mk]
    rw [h1, condJointLaw_of_hasFiniteMoment P5 ℱ₀ a₀ X₁ U₁ hX_meas hU_meas t ω hmom']
  have hq_all : ∀ t ω, jointLawControlMarginal (jointLaw t ω) = diracProba (u₁_det t) := by
    intro t ω; refine ProbabilityMeasure.toMeasure_injective ?_
    change (((WassersteinSpace.map Prod.snd (fun _ ↦ measurable_edist_right) measurable_snd
      LipschitzWith.prod_snd (jointLaw t ω) : ProbabilityMeasure A1) : Measure A1)) =
      (diracProba (u₁_det t) : Measure A1)
    rw [WassersteinSpace.coe_map, ProbabilityMeasure.toMeasure_map]
    by_cases h : HasFiniteMoment 2
        ((condJointProb P5 ℱ₀ X₁ U₁ hX_meas hU_meas t ω :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin 1) × A1)) :
          Measure (EuclideanSpace ℝ (Fin 1) × A1))
    · have heq : (jointLaw t ω : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1) × A1)) =
          condJointProb P5 ℱ₀ X₁ U₁ hX_meas hU_meas t ω := by
        change (if h' : _ then _ else _ : WassersteinSpace 2 _).toProbabilityMeasure = _
        rw [dite_eq_left h, WassersteinSpace.coe_mk]
      rw [heq, condJointProb_toMeasure,
        Measure.map_map measurable_snd ((hX_meas t).prodMk (hU_meas t))]
      change (condExpKernel P5 (ℱ₀ t) ω).map (fun _ ↦ u₁_det t) = Measure.dirac (u₁_det t)
      rw [Measure.map_const, measure_univ, one_smul]
    · have heq : (jointLaw t ω : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1) × A1)) =
          diracProba (0, u₁_det t) := by
        change (if h' : _ then _ else _ : WassersteinSpace 2 _).toProbabilityMeasure = _
        rw [dite_eq_right (fun hm ↦ absurd hm h), WassersteinSpace.coe_mk]
      rw [heq]
      change (Measure.dirac (0, u₁_det t)).map Prod.snd = Measure.dirac (u₁_det t)
      rw [Measure.map_dirac' measurable_snd]
  have hlvr_pos : ∀ ω, 0 < lvrProcess 1 (cpmmPoolValue 4) price 1 ω := fun _ ↦ by
    have hlvr_eq : ∀ s ω', lvrIntensity 1 (cpmmPoolValue 4) (price s ω') =
        (1 / 2 : ℝ) * Real.exp (-3 * (s : ℝ)) := fun s _ ↦ by
      rw [lvrIntensity_cpmmPoolValue (by norm_num) (Real.exp_pos _)]
      have h4 : (4 : ℝ) * Real.exp (-6 * (s : ℝ)) = (2 * Real.exp (-3 * (s : ℝ))) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      change (1 ^ 2 / 4 : ℝ) * Real.sqrt (4 * Real.exp (-6 * (s : ℝ))) = _
      rw [h4, Real.sqrt_sq (by positivity)]; ring
    rw [lvrProcess_apply]
    simp_rw [hlvr_eq, integral_const_mul, integral_Ioc_exp_neg_three 0 1 zero_le_one]
    have hlt : Real.exp (-3) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    simp only [NNReal.coe_zero, mul_zero, Real.exp_zero, NNReal.coe_one, mul_one]; linarith
  have hw_cont : Continuous (fun s : ℝ≥0 ↦ (1 / 2 : ℝ) * Real.exp (-3 * (s : ℝ))) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
  have hu₁_adm : IsAdmissibleControl ℱ5 A1 u₁ :=
    ⟨isStronglyProgressive_timeFn ℱ5 hw_cont, fun s _ ↦ (u₁_det s).2⟩
  have hopt : IsRepAgentOptimal P5 ℱ5 1 4 2 (1 / 2) 1 (cpmmPoolValue 4) A1 (fun _ ↦ 1) 1
      (multiWienerCoord 1) u₀ price (fun t ω ↦ jointLawControlMarginal (jointLaw t ω)) l u₁ := by
    refine ⟨hu₁_adm, fun u₁' hu₁' ↦ ?_⟩
    rw [repAgent_printedCost_eq_quad jointLaw hq_all u₁ hu₁_adm,
      repAgent_printedCost_eq_quad jointLaw hq_all u₁' hu₁']
    have hz : (1 / 8 : ℝ) * ∫ ω,
        (∫ s in Set.Ioc 0 (1 : ℝ≥0), (u₁ s ω - u₁ s ω) ^ 2 ∂nnvolume) ∂P5 = 0 := by simp
    rw [hz, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (integral_nonneg_of_ae
      (.of_forall fun ω ↦ setIntegral_nonneg measurableSet_Ioc fun s _ ↦ sq_nonneg _)))
  have hcons : IsMeanFieldConsistency P5 ℱ5 ℱ₀ 1 4 2 (1 / 2) 1 (cpmmPoolValue 4) A1
      (fun _ ↦ 1) 1 (multiWienerCoord 1) u₀ price l u₁ jointLaw := by
    refine ⟨hopt, fun t ↦ ?_⟩
    filter_upwards [hae_fin t] with ω hmom
    have hmom' : HasFiniteMoment 2
        ((condJointProb P5 ℱ₀ X₁ U₁ hX_meas hU_meas t ω :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin 1) × A1)) :
          Measure (EuclideanSpace ℝ (Fin 1) × A1)) := hmom
    have h1 : (jointLaw t ω : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1) × A1)) =
        condJointProb P5 ℱ₀ X₁ U₁ hX_meas hU_meas t ω := by
      change (if h' : _ then _ else _ : WassersteinSpace 2 _).toProbabilityMeasure = _
      rw [dite_eq_left hmom', WassersteinSpace.coe_mk]
    rw [h1, condJointProb_toMeasure,
      Measure.map_map (measurable_id.prodMap measurable_subtype_coe)
        ((hX_meas t).prodMk (hU_meas t))]
    rfl
  have hnot_dirac : ∀ᵐ ω ∂P5, ∀ y : EuclideanSpace ℝ (Fin 1),
      ((jointLawStateMarginal (jointLaw 1 ω) :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1))) ≠ Measure.dirac y := by
    filter_upwards [hjl_eq_cond 1,
      jointLawStateMarginal_condJointLaw_ae_eq P5 ℱ₀ a₀ (Metric.isBounded_Icc (-1 : ℝ) 1)
        X₁ U₁ hX_meas hU_meas hXL2 1,
      ae_nonDirac_condExpKernel_drift_add_W1 (fun s ↦ (1 / 2 : ℝ) * Real.exp (-3 * (s : ℝ)))]
      with ω hjl hmarg hndω y hdir
    exact hndω y (hmarg.symm.trans (by rw [← hjl]; exact hdir))
  exact ⟨hX_meas, hU_meas, jointLaw, hjl_eq_cond, hcons, hlvr_pos, hnot_dirac⟩

end Papers.arxiv_2603_17539

end
end
