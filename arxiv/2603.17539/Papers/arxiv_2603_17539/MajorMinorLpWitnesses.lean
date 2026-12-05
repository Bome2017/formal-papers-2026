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

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Process.TimeIntegral

/-!
# Dominating Liquidity Provider Optimality Witnesses on `MultiWienerSpace (Fin 5)`

Constructs genuinely non-degenerate intended-domain witnesses on `MultiWienerSpace (Fin 5)` for
Section 5 (`MFG_with_Dominating_Player.tex`) of Agustín Muñoz González, *Complex Markets and
Mean Field Games: Beyond Basic Models* (`arXiv:2603.17539v1`), covering repaired and printed
Problem 3 (dominating liquidity provider global optimality under fixed mean field).

## Main declarations

* `Papers.«arxiv-2603.17539».exists_lpMajorTrueOptimal_fixedMeanField_multiWienerSpace`: repaired
  Problem 3 fixed-mean-field global optimality witness (`σ = σX = σ₁ = 1 ≠ 0`).
* `Papers.«arxiv-2603.17539».exists_lpMajorOptimal_fixedMeanField_multiWienerSpace`: printed
  Problem 3 fixed-mean-field global optimality witness (`σ = σX = σ₁ = 1 ≠ 0`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2603_17539

/-! ### 1. Private Helpers for Dominating LP Witnesses -/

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

private lemma isStronglyProgressive_wienerMajor_to_multi {f : ℝ≥0 → Ω5 → ℝ}
    (hf : IsStronglyProgressive wienerMajorFiltration f) : IsStronglyProgressive ℱ5 f :=
  fun s ↦ (hf s).mono (MeasurableSpace.prod_mono le_rfl (wienerMajorFiltration_le_multi s))

private lemma isStronglyProgressive_div {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {f g : ℝ≥0 → Ω → ℝ}
    (hf : IsStronglyProgressive ℱ f) (hg : IsStronglyProgressive ℱ g) :
    IsStronglyProgressive ℱ (fun t ω ↦ f t ω / g t ω) := fun T ↦
  ((hf T).measurable.div (hg T).measurable).stronglyMeasurable

private lemma abs_inv_pow_le {x : ℝ} (hx : 1 ≤ 2 + x) (n : ℕ) (a : ℝ) :
    |a / (2 + x) ^ n| ≤ |a| := by
  have h0 : 0 ≤ 2 + x := by linarith
  rw [abs_div, abs_of_nonneg (pow_nonneg h0 n)]
  exact div_le_self (abs_nonneg a) (one_le_pow₀ hx)

private lemma hasDerivAt_const_div_add_two (c x : ℝ) (hx : 2 + x ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ c / (2 + s)) (-c / (2 + x) ^ 2) x := by
  have ha : HasDerivAt (fun s : ℝ ↦ 2 + s) 1 x := by
    simpa using (hasDerivAt_id x).const_add 2
  refine ((hasDerivAt_const x c).fun_div ha hx).congr_deriv ?_
  simp only [zero_mul, zero_sub, mul_one]

private lemma hasDerivAt_const_div_add_two_sq (c x : ℝ) (hx : 2 + x ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ c / (2 + s) ^ 2) (-2 * c / (2 + x) ^ 3) x := by
  have ha : HasDerivAt (fun s : ℝ ↦ 2 + s) 1 x := by
    simpa using (hasDerivAt_id x).const_add 2
  refine ((hasDerivAt_const x c).fun_div (ha.fun_pow 2) (pow_ne_zero 2 hx)).congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one, mul_one, zero_mul, zero_sub]
  field_simp [hx]; ring

private lemma integrableOn_inv_cubed_sub_sq {S : ℝ≥0 → Ω5 → ℝ}
    (hS_prog : IsStronglyProgressive wienerMajorFiltration S)
    (hS_bdd : ∀ t ∈ Set.Ioc 0 (1 : ℝ≥0), ∀ ω, |S t ω| ≤ 1) (a b : ℝ) (ω : Ω5) :
    IntegrableOn (fun t ↦ a / (2 + S t ω) ^ 3 - b / (2 + S t ω) ^ 2)
      (Set.Ioc 0 (1 : ℝ≥0)) nnvolume := by
  have h2S := (isStronglyProgressive_const wienerMajorFiltration (2 : ℝ)).add hS_prog
  exact integrableOn_Ioc_of_progressive_bounded
    ((isStronglyProgressive_div (isStronglyProgressive_const _ a)
        (isStronglyProgressive_pow h2S 3)).sub
      (isStronglyProgressive_div (isStronglyProgressive_const _ b)
        (isStronglyProgressive_pow h2S 2)))
    (|a| + |b|)
    (fun t ht ω' ↦ by
      have h1 : 1 ≤ 2 + S t ω' := by linarith [(abs_le.mp (hS_bdd t ht ω')).1]
      exact (abs_sub _ _).trans (add_le_add (abs_inv_pow_le h1 3 a) (abs_inv_pow_le h1 2 b))) ω

private lemma integral_Ioc_deriv_comp_admissible
    {u₀ : ℝ≥0 → Ω5 → ℝ} (hu₀ : IsAdmissibleControl wienerMajorFiltration A1 u₀)
    {Φ Φ' : ℝ → ℝ} (hΦ_cd : ContDiffOn ℝ 1 Φ A1)
    (hΦ_d : ∀ x ∈ A1, HasDerivAt Φ (Φ' x) x) (ω : Ω5) :
    (∫ t in Set.Ioc 0 (1 : ℝ≥0),
      Φ' (∫ s in Set.Ioc 0 t, u₀ s ω ∂nnvolume) * u₀ t ω ∂nnvolume) =
      Φ (∫ s in Set.Ioc 0 (1 : ℝ≥0), u₀ s ω ∂nnvolume) - Φ 0 := by
  let uω : ℝ → ℝ := fun r ↦ u₀ r.toNNReal ω
  let S : ℝ → ℝ := fun x ↦ ∫ r in (0 : ℝ)..x, uω r
  have hint : IntervalIntegrable uω volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    let m1 : MeasurableSpace Ω5 := wienerMajorFiltration 1
    have hconst : @Measurable ℝ Ω5 inferInstance m1 (fun _ ↦ ω) := measurable_const
    have hclamp : Measurable (fun r : ℝ ↦
        (⟨min r.toNNReal 1, min_le_right _ 1⟩ : Set.Iic (1 : ℝ≥0))) :=
      (measurable_real_toNNReal.min measurable_const).subtype_mk
    have hae : AEStronglyMeasurable uω (volume.restrict (Set.Ioc 0 1)) :=
      ((hu₀.1 1).comp_measurable (hclamp.prodMk hconst)).aestronglyMeasurable.congr
        ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ by
          dsimp only [Function.comp_apply, uω]
          rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr (by simpa using hr.2))])
    exact (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono' hae
      ((ae_restrict_mem measurableSet_Ioc).mono fun r _ ↦ by
        rw [Real.norm_eq_abs, abs_le]; exact hu₀.2 r.toNNReal ω)
  have hS_ac : AbsolutelyContinuousOnInterval S 0 1 :=
    hint.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hS_bounds : ∀ x ∈ Set.uIcc (0 : ℝ) 1, S x ∈ A1 := fun x hx ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hint_x : IntervalIntegrable uω volume 0 x := hint.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hx.1]
      exact fun y hy ↦ ⟨hy.1, hy.2.trans hx.2⟩)
    refine abs_le.mp (by
      rw [← Real.norm_eq_abs]
      calc ‖∫ r in (0 : ℝ)..x, uω r‖
          ≤ ∫ r in (0 : ℝ)..x, ‖uω r‖ := intervalIntegral.norm_integral_le_integral_norm hx.1
        _ ≤ ∫ _ in (0 : ℝ)..x, (1 : ℝ) := intervalIntegral.integral_mono_on hx.1 hint_x.norm
            intervalIntegrable_const fun r _ ↦ by
              rw [Real.norm_eq_abs, abs_le]; exact hu₀.2 r.toNNReal ω
        _ = x := by simp
        _ ≤ 1 := hx.2)
  have hΦ_cd' : ContDiffOn ℝ 1 Φ (Set.uIcc (-1 : ℝ) 1) := by
    rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  obtain ⟨K, hK⟩ := hΦ_cd'.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have hK' : LipschitzOnWith K Φ A1 := by
    rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hK
  have hftc := (hK'.comp_absolutelyContinuousOnInterval hS_bounds hS_ac).integral_deriv_eq_sub
  have hderiv : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 → deriv (Φ ∘ S) x = Φ' (S x) * uω x := by
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hint] with x hx_int hx_mem
    have hx_icc : x ∈ Set.uIcc (0 : ℝ) 1 := Set.uIoc_subset_uIcc (by
      rwa [Set.uIoc_of_le zero_le_one])
    exact ((hΦ_d (S x) (hS_bounds x hx_icc)).comp x (hx_int hx_icc 0 (by simp))).deriv
  have hI1 : (∫ t in Set.Ioc 0 (1 : ℝ≥0),
      Φ' (∫ s in Set.Ioc 0 t, u₀ s ω ∂nnvolume) * u₀ t ω ∂nnvolume) =
      ∫ x in (0 : ℝ)..(1 : ℝ), deriv (Φ ∘ S) x := by
    rw [integral_Ioc_nnvolume_eq_intervalIntegral]
    refine intervalIntegral.integral_congr_ae (hderiv.mono fun x hx hx_mem ↦ ?_)
    rw [hx hx_mem]
    rw [Set.uIoc_of_le (show (0 : ℝ) ≤ (1 : ℝ≥0) by norm_num)] at hx_mem
    have hSx : S x = ∫ s in Set.Ioc 0 x.toNNReal, u₀ s ω ∂nnvolume := by
      dsimp only [S]; rw [integral_Ioc_nnvolume_eq_intervalIntegral,
        Real.coe_toNNReal x hx_mem.1.le]
    rw [hSx]
  have hS1 : S 1 = ∫ s in Set.Ioc 0 (1 : ℝ≥0), u₀ s ω ∂nnvolume := by
    dsimp only [S, uω]; rw [integral_Ioc_nnvolume_eq_intervalIntegral]; norm_num
  rw [hI1, hftc, Function.comp_apply, Function.comp_apply, show S 0 = 0 by simp [S], hS1]

private lemma integral_mul_wienerCoord_eq_zero_of_wienerMajor
    {f : ℝ≥0 → Ω5 → ℝ} (hf_prog : IsStronglyProgressive wienerMajorFiltration f) (t : ℝ≥0) :
    (∫ ω, multiWienerCoord (κ := Fin 5) 2 t ω * f t ω ∂P5) = 0 := by
  let W2 := multiWienerCoord (κ := Fin 5) 2 t
  have hW2_meas : Measurable[MeasurableSpace.comap (fun ω : Ω5 ↦ ω 2)
      inferInstance] W2 := (measurable_gluedWienerProcess t).comp (comap_measurable _)
  have hf_meas : Measurable[⨆ s : ℝ≥0, wienerMajorFiltration s] (f t) :=
    ((hf_prog.stronglyAdapted t).mono (le_iSup wienerMajorFiltration t)).measurable
  have hind : IndepFun W2 (f t) P5 := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left
      (indep_of_indep_of_le_right (indep_comap_coord_zero_le 2 (by decide) inferInstance le_rfl)
        (hf_meas.comap_le.trans (iSup_le fun s ↦
          MeasurableSpace.comap_mono (singleWienerFiltration.le s))))
      hW2_meas.comap_le
  have hW2_amb : Measurable W2 := hW2_meas.mono (measurable_pi_apply (2 : Fin 5)).comap_le le_rfl
  have hf_amb : Measurable (f t) :=
    hf_meas.mono (iSup_le fun s ↦ (wienerMajorFiltration_le_multi s).trans (ℱ5.le s)) le_rfl
  rw [hind.integral_fun_mul_eq_mul_integral
      hW2_amb.aestronglyMeasurable hf_amb.aestronglyMeasurable,
    (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 5) 2).integral_eval t, zero_mul]

private lemma lpMajor_W2_orthogonality
    {u₀' : ℝ≥0 → Ω5 → ℝ} (hu₀' : IsAdmissibleControl wienerMajorFiltration A1 u₀') (b : ℝ) :
    let S : ℝ≥0 → Ω5 → ℝ := fun t ω ↦ ∫ s in Set.Ioc 0 t, u₀' s ω ∂nnvolume
    let coeff : ℝ≥0 → Ω5 → ℝ := fun t ω ↦ -8 * u₀' t ω / (2 + S t ω) ^ 3 - b / (2 + S t ω) ^ 3
    IsStronglyProgressive wienerMajorFiltration S ∧
    (∀ t ∈ Set.Ioc 0 (1 : ℝ≥0), ∀ ω, |S t ω| ≤ 1) ∧
    (∀ ω, IntegrableOn (fun t ↦ multiWienerCoord (κ := Fin 5) 2 t ω * coeff t ω)
      (Set.Ioc 0 (1 : ℝ≥0)) nnvolume) ∧
    (Integrable (fun ω ↦ ∫ t in Set.Ioc 0 (1 : ℝ≥0),
      multiWienerCoord (κ := Fin 5) 2 t ω * coeff t ω ∂nnvolume) P5 ∧
      (∫ ω, (∫ t in Set.Ioc 0 (1 : ℝ≥0),
        multiWienerCoord (κ := Fin 5) 2 t ω * coeff t ω ∂nnvolume) ∂P5) = 0) ∧
    (Integrable (fun ω ↦ multiWienerCoord (κ := Fin 5) 2 1 ω) P5 ∧
      (∫ ω, multiWienerCoord (κ := Fin 5) 2 1 ω ∂P5) = 0) ∧
    (Integrable (fun ω ↦ S 1 ω * multiWienerCoord (κ := Fin 5) 2 1 ω) P5 ∧
      (∫ ω, S 1 ω * multiWienerCoord (κ := Fin 5) 2 1 ω ∂P5) = 0) ∧
    (Integrable (fun ω ↦ multiWienerCoord (κ := Fin 5) 2 1 ω ^ 2) P5 ∧
      (∫ ω, multiWienerCoord (κ := Fin 5) 2 1 ω ^ 2 ∂P5) = 1) := by
  dsimp only
  let ℱ₀ := wienerMajorFiltration
  let S : ℝ≥0 → Ω5 → ℝ := fun t ω ↦ ∫ s in Set.Ioc 0 t, u₀' s ω ∂nnvolume
  let coeff : ℝ≥0 → Ω5 → ℝ := fun t ω ↦ -8 * u₀' t ω / (2 + S t ω) ^ 3 - b / (2 + S t ω) ^ 3
  have hS_prog : IsStronglyProgressive ℱ₀ S := hu₀'.1.integral_Ioc nnvolume 0
  have hS_bdd : ∀ t ∈ Set.Ioc 0 (1 : ℝ≥0), ∀ ω, |S t ω| ≤ 1 :=
    fun t ht ω ↦ abs_integral_Ioc_le_one hu₀' ht ω
  have h2S_p := (isStronglyProgressive_const ℱ₀ (2 : ℝ)).add hS_prog
  have hcoeff_prog : IsStronglyProgressive ℱ₀ coeff :=
    (isStronglyProgressive_div ((isStronglyProgressive_const ℱ₀ (-8 : ℝ)).mul hu₀'.1)
      (isStronglyProgressive_pow h2S_p 3)).sub
      (isStronglyProgressive_div (isStronglyProgressive_const ℱ₀ b)
        (isStronglyProgressive_pow h2S_p 3))
  have hcoeff_bdd : ∀ t ∈ Set.Ioc 0 (1 : ℝ≥0), ∀ ω, |coeff t ω| ≤ 8 + |b| := fun t ht ω ↦ by
    have h2S : 1 ≤ 2 + S t ω := by linarith [(abs_le.mp (hS_bdd t ht ω)).1]
    have h8 : |-8 * u₀' t ω / (2 + S t ω) ^ 3| ≤ 8 := by
      calc |-8 * u₀' t ω / (2 + S t ω) ^ 3|
          ≤ |-8 * u₀' t ω| := abs_inv_pow_le h2S 3 (-8 * u₀' t ω)
        _ = 8 * |u₀' t ω| := by rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
        _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr (hu₀'.2 t ω)) (by norm_num)
        _ = 8 := mul_one 8
    exact (abs_sub _ _).trans (add_le_add h8 (abs_inv_pow_le h2S 3 b))
  have hW2_p := (isStronglyPredictable_multiWienerCoord (κ := Fin 5) 2).isStronglyProgressive
  have hcross_on : ∀ ω, IntegrableOn (fun t ↦ multiWienerCoord (κ := Fin 5) 2 t ω * coeff t ω)
      (Set.Ioc 0 (1 : ℝ≥0)) nnvolume := fun ω ↦ by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).exists_bound_of_continuousOn
      (continuous_multiWienerCoord (κ := Fin 5) 2 ω).continuousOn
    let m1 : MeasurableSpace Ω5 := ℱ5 1
    have hconst : @Measurable ℝ≥0 Ω5 inferInstance m1 (fun _ ↦ ω) := measurable_const
    have hclamp : Measurable (fun s : ℝ≥0 ↦ (⟨min s 1, min_le_right s 1⟩ : Set.Iic (1 : ℝ≥0))) :=
      (measurable_id.min measurable_const).subtype_mk
    have hae : AEStronglyMeasurable
        (fun t : ℝ≥0 ↦ multiWienerCoord (κ := Fin 5) 2 t ω * coeff t ω)
        (nnvolume.restrict (Set.Ioc 0 1)) :=
      (((hW2_p.mul (isStronglyProgressive_wienerMajor_to_multi hcoeff_prog)) 1).comp_measurable
        (hclamp.prodMk hconst)).aestronglyMeasurable.congr
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by simp [min_eq_left ht.2])
    exact (integrableOn_const (C := max M 0 * (8 + |b|)) (hs := by simp)).mono' hae
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
        have hW := (hM t ⟨zero_le, ht.2⟩).trans (le_max_left M 0)
        rw [Real.norm_eq_abs] at hW ⊢; rw [abs_mul]
        exact mul_le_mul hW (hcoeff_bdd t ht ω) (abs_nonneg _) (le_max_right M 0))
  have hW2_2 := (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 5)
    2).toIsPreBrownianReal.memLp_eval 1 (p := (2 : ℝ≥0∞)) (by simp)
  have hSW2_int : Integrable (fun ω ↦ S 1 ω * multiWienerCoord (κ := Fin 5) 2 1 ω) P5 :=
    (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 5) 2).integrable_eval 1 |>.norm.mono'
      (((stronglyMeasurable_integral_Ioc_progressive hu₀'.1 1).mul
        ((measurable_gluedWienerProcess 1).comp
          (measurable_pi_apply 2)).stronglyMeasurable).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (hS_bdd 1 ⟨zero_lt_one, le_rfl⟩ ω))
  have hSW2_zero : (∫ ω, S 1 ω * multiWienerCoord (κ := Fin 5) 2 1 ω ∂P5) = 0 := by
    rw [show (fun ω ↦ S 1 ω * multiWienerCoord (κ := Fin 5) 2 1 ω) =
        fun ω ↦ multiWienerCoord (κ := Fin 5) 2 1 ω * S 1 ω from funext fun _ ↦ mul_comm _ _]
    exact integral_mul_wienerCoord_eq_zero_of_wienerMajor hS_prog 1
  refine ⟨hS_prog, hS_bdd, hcross_on,
    integral_Ioc_mul_wienerCoord_eq_zero_gen (k₀ := 2)
      (isStronglyProgressive_wienerMajor_to_multi hcoeff_prog) hcoeff_bdd
      (fun t _ ↦ integral_mul_wienerCoord_eq_zero_of_wienerMajor hcoeff_prog t),
    ⟨(isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 5) 2).integrable_eval 1,
      (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 5) 2).integral_eval 1⟩,
    ⟨hSW2_int, hSW2_zero⟩,
    ⟨hW2_2.integrable_sq, by
      have hvar := integral_pow_two_mul_sub_multiWienerCoord (κ := Fin 5) 2 zero_le_one 1
      simpa [multiWienerCoord_zero] using hvar⟩⟩

/-! ### 2. Dominating LP Global Optimality Witness Theorems -/

/-- **Witness 7: Repaired Problem 3 fixed-mean-field global optimality witness on
`MultiWienerSpace (Fin 5)`** with `σ = 1 ≠ 0`, `σX = 1 ≠ 0`, `σ₁ = 1 ≠ 0`, `h₀(x, μ) = 2 x²`,
`u₀ ≡ 0`, and genuinely 3D independent `wienerLpBrownian`. -/
theorem exists_lpMajorTrueOptimal_fixedMeanField_multiWienerSpace :
    let Ω := MultiWienerSpace (Fin 5)
    let P := multiWienerMeasure (Fin 5)
    let ℱ := multiWienerFiltration (Fin 5)
    let ℱ₀ := wienerMajorFiltration
    let A : Set ℝ := Set.Icc (-1 : ℝ) 1
    let a₁ : A := ⟨1 / 2, by norm_num, by norm_num⟩
    let u₁ : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1 / 2
    let X₁_real : ℝ≥0 → Ω → ℝ := baseTraderEth (fun _ ↦ 1) u₁ 1 (multiWienerCoord 1)
    let X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ realToEuclidOne (X₁_real t ω)
    let U₁ : ℝ≥0 → Ω → A := fun _ _ ↦ a₁
    let h₀ : ℝ → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) → ℝ := fun x _ ↦ 2 * x ^ 2
    let u₀ : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 0
    ∃ (hX : ∀ t, Measurable (X₁ t)) (hU : ∀ t, Measurable (U₁ t)),
      let jointLaw := condJointLaw P ℱ₀ a₁ X₁ U₁ hX hU
      IsFilteredIndepPreBrownian ℱ wienerLpBrownian P ∧
        (∀ ω : Ω, 0 < lvrProcess 1 (cpmmPoolValue 4) (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) 1 ω) ∧
        IsMajorPlayerTrueOptimalFixed P ℱ₀ 1 4 2 (1 / 2) 1 (cpmmPoolValue 4) A A
          (fun _ ↦ 0) 1 wienerLpBrownian (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) h₀ u₀ jointLaw := by
  dsimp only
  let ℱ₀ := wienerMajorFiltration
  let price : ℝ≥0 → Ω5 → ℝ := fun _ _ ↦ 1
  let h₀ : ℝ → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) → ℝ := fun x _ ↦ 2 * x ^ 2
  let u₀ : ℝ≥0 → Ω5 → ℝ := fun _ _ ↦ 0
  have hX : ∀ t : ℝ≥0, Measurable (XHalf t) :=
    witness_baseTraderEth_measurable uHalf (fun _ _ ↦ rfl)
  have hU : ∀ _t : ℝ≥0, Measurable (UHalf _t) := fun _ ↦ measurable_const
  let jl := condJointLaw P5 ℱ₀ aHalf XHalf UHalf hX hU
  obtain ⟨-, -, hmean, hH0, -⟩ := w_jointLaw_facts
  let Φ : ℝ → ℝ := fun s ↦ -2 * s ^ 2 / (2 + s) ^ 2
  let Φ' : ℝ → ℝ := fun s ↦ -8 * s / (2 + s) ^ 3
  have hΦ_cd : ContDiffOn ℝ 1 Φ A1 :=
    ((contDiffOn_const (c := (-2 : ℝ))).mul (contDiffOn_id.pow 2)).fun_div
      ((contDiffOn_const.add contDiffOn_id).pow 2) fun s hs ↦ pow_ne_zero 2 (by linarith [hs.1])
  have hΦ_d : ∀ x ∈ A1, HasDerivAt Φ (Φ' x) x := fun x hx ↦ by
    have hx0 : 2 + x ≠ 0 := by linarith [hx.1]
    refine (((hasDerivAt_const x (-2 : ℝ)).mul ((hasDerivAt_id x).pow 2)).fun_div
      (((hasDerivAt_id x).const_add 2).pow 2) (pow_ne_zero 2 hx0)).congr_deriv ?_
    dsimp only [Φ']
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq, Nat.add_one_sub_one, pow_one, mul_one,
      zero_mul, zero_add]
    field_simp [hx0]; ring
  have hcost_ge (u₀' : ℝ≥0 → Ω5 → ℝ) (hu₀' : IsAdmissibleControl ℱ₀ A1 u₀') :
      (3 / 2 : ℝ) ≤ lpTrueMajorCost P5 1 4 2 (1 / 2) 1 (cpmmPoolValue 4) A1
        (fun _ ↦ 0) 1 wienerLpBrownian price h₀ u₀' jl ∧
      (u₀' = u₀ → lpTrueMajorCost P5 1 4 2 (1 / 2) 1 (cpmmPoolValue 4) A1
        (fun _ ↦ 0) 1 wienerLpBrownian price h₀ u₀' jl = 3 / 2) := by
    let S : ℝ≥0 → Ω5 → ℝ := fun t ω ↦ ∫ s in Set.Ioc 0 t, u₀' s ω ∂nnvolume
    obtain ⟨hS_prog, hS_bdd, hcross_on, hcross_int, -, hSW2, hW2sq⟩ :=
      lpMajor_W2_orthogonality hu₀' 0
    have hS1_bdd : ∀ ω, |S 1 ω| ≤ 1 := fun ω ↦ hS_bdd 1 ⟨zero_lt_one, le_rfl⟩ ω
    have h2S_p := (isStronglyProgressive_const ℱ₀ (2 : ℝ)).add hS_prog
    have hrunner (ω : Ω5) : (∫ t in Set.Ioc 0 (1 : ℝ≥0),
        lpTrueRunningPayoff 4 (1 / 2)
          (lpEthProcess (fun _ ↦ 0) u₀' 1 wienerLpBrownian t ω)
          (lpAdjustedEthReserve 2 u₀' t ω) (u₀' t ω)
          (meanFieldReserveImpact A1 1 (cpmmPoolValue 4) price
            (fun t ω ↦ jointLawControlMarginal (jl t ω)) t ω)
          (controlMean A1 (jointLawControlMarginal (jl t ω)))
          (lvrIntensity 1 (cpmmPoolValue 4) (price t ω)) ∂nnvolume) +
        h₀ (lpEthProcess (fun _ ↦ 0) u₀' 1 wienerLpBrownian 1 ω)
          (jointLawStateMarginal (jl 1 ω)) =
        (3 / 2 : ℝ) + (2 * (S 1 ω) ^ 2 + Φ (S 1 ω)) +
          4 * (S 1 ω * multiWienerCoord (κ := Fin 5) 2 1 ω) +
          (2 * multiWienerCoord (κ := Fin 5) 2 1 ω ^ 2 - 2) +
          ∫ t in Set.Ioc 0 (1 : ℝ≥0), multiWienerCoord (κ := Fin 5) 2 t ω *
            (-8 * u₀' t ω / (2 + S t ω) ^ 3 - 0 / (2 + S t ω) ^ 3) ∂nnvolume := by
      have hftc := integral_Ioc_deriv_comp_admissible hu₀' hΦ_cd hΦ_d ω
      have hPhi0 : Φ 0 = 0 := by norm_num [Φ]
      rw [hPhi0, sub_zero] at hftc
      have hint_1 : IntegrableOn (fun t ↦ Φ' (S t ω) * u₀' t ω) (Set.Ioc 0 (1 : ℝ≥0)) nnvolume :=
        integrableOn_Ioc_of_progressive_bounded
          ((isStronglyProgressive_div ((isStronglyProgressive_const ℱ₀ (-8 : ℝ)).mul hS_prog)
            (isStronglyProgressive_pow h2S_p 3)).mul hu₀'.1) 8
          (fun t ht ω' ↦ by
            have h2S : 1 ≤ 2 + S t ω' := by linarith [(abs_le.mp (hS_bdd t ht ω')).1]
            have h8 : |-8 * S t ω' / (2 + S t ω') ^ 3| ≤ 8 := by
              calc |-8 * S t ω' / (2 + S t ω') ^ 3|
                  ≤ |-8 * S t ω'| := abs_inv_pow_le h2S 3 (-8 * S t ω')
                _ = 8 * |S t ω'| := by rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
                _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left (hS_bdd t ht ω') (by norm_num)
                _ = 8 := mul_one 8
            rw [abs_mul]
            exact (mul_le_mul h8 (abs_le.mpr (hu₀'.2 t ω')) (abs_nonneg _)
              (by norm_num)).trans (by norm_num)) ω
      have hint_2 : IntegrableOn (fun _ : ℝ≥0 ↦ -(1 / 2 : ℝ)) (Set.Ioc 0 (1 : ℝ≥0)) nnvolume :=
        integrableOn_const (hs := by simp)
      have hsplit : (∫ t in Set.Ioc 0 (1 : ℝ≥0),
          lpTrueRunningPayoff 4 (1 / 2)
            (lpEthProcess (fun _ ↦ 0) u₀' 1 wienerLpBrownian t ω)
            (lpAdjustedEthReserve 2 u₀' t ω) (u₀' t ω)
            (meanFieldReserveImpact A1 1 (cpmmPoolValue 4) price
              (fun t ω ↦ jointLawControlMarginal (jl t ω)) t ω)
            (controlMean A1 (jointLawControlMarginal (jl t ω)))
            (lvrIntensity 1 (cpmmPoolValue 4) (price t ω)) ∂nnvolume) =
          (∫ t in Set.Ioc 0 (1 : ℝ≥0), Φ' (S t ω) * u₀' t ω ∂nnvolume) +
          (∫ _ in Set.Ioc 0 (1 : ℝ≥0), -(1 / 2 : ℝ) ∂nnvolume) +
          (∫ t in Set.Ioc 0 (1 : ℝ≥0), multiWienerCoord (κ := Fin 5) 2 t ω *
            (-8 * u₀' t ω / (2 + S t ω) ^ 3 - 0 / (2 + S t ω) ^ 3) ∂nnvolume) := by
        have ha1 := integral_add (hint_1.add hint_2) (hcross_on ω)
        have ha2 := integral_add hint_1 hint_2
        dsimp only [Pi.add_apply] at ha1 ha2
        refine (setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_).trans
          (ha1.trans (congrArg (· + _) ha2))
        have hXadj : lpAdjustedEthReserve 2 u₀' t ω = 2 + S t ω := by rw [lpAdjustedEthReserve_def]
        have hx0 : lpEthProcess (fun _ ↦ 0) u₀' 1 wienerLpBrownian t ω =
            S t ω + multiWienerCoord (κ := Fin 5) 2 t ω := by
          rw [lpEthProcess_def]; change 0 + S t ω + 1 * multiWienerCoord 2 t ω = _; ring
        change lpTrueRunningPayoff 4 (1 / 2)
            (lpEthProcess (fun _ ↦ 0) u₀' 1 wienerLpBrownian t ω)
            (lpAdjustedEthReserve 2 u₀' t ω) (u₀' t ω)
            (meanFieldReserveImpact A1 1 (cpmmPoolValue 4) price
              (fun t ω ↦ jointLawControlMarginal (jl t ω)) t ω)
            (controlMean A1 (jointLawControlMarginal (jl t ω)))
            (lvrIntensity 1 (cpmmPoolValue 4) (price t ω)) =
          Φ' (S t ω) * u₀' t ω + -(1 / 2 : ℝ) +
            multiWienerCoord (κ := Fin 5) 2 t ω *
              (-8 * u₀' t ω / (2 + S t ω) ^ 3 - 0 / (2 + S t ω) ^ 3)
        rw [lpTrueRunningPayoff_def, ammPriceDrift_def, hmean t ω, hH0 t ω, hXadj, hx0,
          lvr_const_one_eq_half]
        dsimp only [Φ']
        have hne : 2 + S t ω ≠ 0 := by linarith [(abs_le.mp (hS_bdd t ht ω)).1]
        have hzero : (0 : ℝ) / (2 + S t ω) ^ 3 = 0 := zero_div _
        rw [hzero, sub_zero]
        field_simp [hne]; ring
      rw [hsplit, hftc, setIntegral_Ioc_zero_one_const]
      dsimp only [h₀]; rw [lpEthProcess_def]
      have hzero : ∀ t, (0 : ℝ) / (2 + S t ω) ^ 3 = 0 := fun _ ↦ zero_div _
      simp_rw [hzero, sub_zero]
      change Φ (S 1 ω) + -(1 / 2 : ℝ) +
          (∫ t in Set.Ioc 0 (1 : ℝ≥0), multiWienerCoord (κ := Fin 5) 2 t ω *
            (-8 * u₀' t ω / (2 + S t ω) ^ 3) ∂nnvolume) +
          2 * (0 + S 1 ω + 1 * multiWienerCoord (κ := Fin 5) 2 1 ω) ^ 2 = _
      ring_nf
    have hmain_int : Integrable (fun ω ↦ 2 * (S 1 ω) ^ 2 + Φ (S 1 ω)) P5 := by
      have hS1_m := stronglyMeasurable_integral_Ioc_progressive hu₀'.1 1
      refine (integrable_const (4 : ℝ)).mono'
        (((stronglyMeasurable_const.mul (hS1_m.pow 2)).add
          (((stronglyMeasurable_const.mul (hS1_m.pow 2)).div
            ((stronglyMeasurable_const.add hS1_m).pow 2)))).aestronglyMeasurable)
        (.of_forall fun ω ↦ ?_)
      have h2S : 1 ≤ 2 + S 1 ω := by linarith [(abs_le.mp (hS1_bdd ω)).1]
      have hsq : (S 1 ω) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hS1_bdd ω)]
      have hΦ_abs : |Φ (S 1 ω)| ≤ 2 := by
        dsimp only [Φ]
        have h2 := abs_inv_pow_le h2S 2 (-2 * (S 1 ω) ^ 2)
        have hnn : 0 ≤ 2 * (S 1 ω) ^ 2 := by positivity
        rw [neg_mul, abs_neg, abs_of_nonneg hnn] at h2
        rw [neg_mul]; exact h2.trans (by linarith)
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (sq_nonneg _)]
        linarith)
    have hmain_nn : 0 ≤ ∫ ω, (2 * (S 1 ω) ^ 2 + Φ (S 1 ω)) ∂P5 :=
      integral_nonneg_of_ae (.of_forall fun ω ↦ by
        have h2S : 1 ≤ (2 + S 1 ω) ^ 2 := one_le_pow₀ (by linarith [(abs_le.mp (hS1_bdd ω)).1])
        have hnn : 0 ≤ 2 * (S 1 ω) ^ 2 := by positivity
        have hle := div_le_self hnn h2S
        have hphi : Φ (S 1 ω) = -(2 * (S 1 ω) ^ 2 / (2 + S 1 ω) ^ 2) := by
          dsimp only [Φ]; ring
        have hsum : (fun ω' ↦ 2 * (S 1 ω') ^ 2 + Φ (S 1 ω')) ω =
            2 * (S 1 ω) ^ 2 + Φ (S 1 ω) := rfl
        rw [hsum, hphi]
        exact sub_nonneg.mpr hle)
    have hW2_sq_int := (hW2sq.1.const_mul (2 : ℝ)).sub (integrable_const (2 : ℝ))
    have hEW2_sq : (∫ ω, (2 * multiWienerCoord (κ := Fin 5) 2 1 ω ^ 2 - 2) ∂P5) = 0 := by
      rw [integral_sub (hW2sq.1.const_mul 2) (integrable_const 2), integral_const_mul, hW2sq.2,
        integral_const, probReal_univ, smul_eq_mul]
      ring
    have hcost_formula : lpTrueMajorCost P5 1 4 2 (1 / 2) 1 (cpmmPoolValue 4) A1
        (fun _ ↦ 0) 1 wienerLpBrownian price h₀ u₀' jl =
        (3 / 2 : ℝ) + ∫ ω, (2 * (S 1 ω) ^ 2 + Φ (S 1 ω)) ∂P5 := by
      change ∫ ω, _ ∂P5 = _
      exact integral_add_four_eq_const_add P5 (3 / 2 : ℝ) hrunner hmain_int
        (hSW2.1.const_mul (4 : ℝ)) hW2_sq_int hcross_int.1
        (by rw [integral_const_mul, hSW2.2, mul_zero]) hEW2_sq hcross_int.2
    refine ⟨by rw [hcost_formula]; linarith, fun hu₀_eq ↦ ?_⟩
    rw [hcost_formula, show (fun ω ↦ 2 * (S 1 ω) ^ 2 + Φ (S 1 ω)) = fun _ ↦ 0 from
      funext fun ω ↦ by simp [S, hu₀_eq, u₀, Φ]]
    simp
  refine ⟨hX, hU, isFilteredIndepPreBrownian_wienerLpBrownian,
    lvr_const_one_pos, IsAdmissibleControl.const ⟨by norm_num, by norm_num⟩, fun u₀' hu₀' ↦ ?_⟩
  change lpTrueMajorCost P5 1 4 2 (1 / 2) 1 (cpmmPoolValue 4) A1
      (fun _ ↦ 0) 1 wienerLpBrownian price h₀ u₀ jl ≤
    lpTrueMajorCost P5 1 4 2 (1 / 2) 1 (cpmmPoolValue 4) A1
      (fun _ ↦ 0) 1 wienerLpBrownian price h₀ u₀' jl
  rw [(hcost_ge u₀ (IsAdmissibleControl.const ⟨by norm_num, by norm_num⟩)).2 rfl]
  exact (hcost_ge u₀' hu₀').1

/-- **Witness 8: Printed Problem 3 fixed-mean-field global optimality witness on
`MultiWienerSpace (Fin 5)`** with `σ = 1 ≠ 0`, `σX = 1 ≠ 0`, `σ₁ = 1 ≠ 0`, `h₀(x, μ) = 72 x`,
`u₀ ≡ -1`, and genuinely 3D independent `wienerLpBrownian`. -/
theorem exists_lpMajorOptimal_fixedMeanField_multiWienerSpace :
    let Ω := MultiWienerSpace (Fin 5)
    let P := multiWienerMeasure (Fin 5)
    let ℱ := multiWienerFiltration (Fin 5)
    let ℱ₀ := wienerMajorFiltration
    let A : Set ℝ := Set.Icc (-1 : ℝ) 1
    let a₁ : A := ⟨1 / 2, by norm_num, by norm_num⟩
    let u₁ : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1 / 2
    let X₁_real : ℝ≥0 → Ω → ℝ := baseTraderEth (fun _ ↦ 1) u₁ 1 (multiWienerCoord 1)
    let X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ realToEuclidOne (X₁_real t ω)
    let U₁ : ℝ≥0 → Ω → A := fun _ _ ↦ a₁
    let h₀ : ℝ → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) → ℝ := fun x _ ↦ 72 * x
    let u₀ : ℝ≥0 → Ω → ℝ := fun _ _ ↦ -1
    ∃ (hX : ∀ t, Measurable (X₁ t)) (hU : ∀ t, Measurable (U₁ t)),
      let jointLaw := condJointLaw P ℱ₀ a₁ X₁ U₁ hX hU
      IsFilteredIndepPreBrownian ℱ wienerLpBrownian P ∧
        (∀ ω : Ω, 0 < lvrProcess 1 (cpmmPoolValue 4) (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) 1 ω) ∧
        IsMajorPlayerOptimalFixed P ℱ₀ 1 4 2 (1 / 2) 1 (cpmmPoolValue 4) A A
          (fun _ ↦ 10) 1 wienerLpBrownian (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) h₀ u₀ jointLaw := by
  dsimp only
  let ℱ₀ := wienerMajorFiltration
  let price : ℝ≥0 → Ω5 → ℝ := fun _ _ ↦ 1
  let h₀ : ℝ → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) → ℝ := fun x _ ↦ 72 * x
  let u₀ : ℝ≥0 → Ω5 → ℝ := fun _ _ ↦ -1
  have hX : ∀ t : ℝ≥0, Measurable (XHalf t) :=
    witness_baseTraderEth_measurable uHalf (fun _ _ ↦ rfl)
  have hU : ∀ _t : ℝ≥0, Measurable (UHalf _t) := fun _ ↦ measurable_const
  let jl := condJointLaw P5 ℱ₀ aHalf XHalf UHalf hX hU
  obtain ⟨-, -, hmean, hH0, -⟩ := w_jointLaw_facts
  let G : ℝ → ℝ := fun s ↦ 32 / (2 + s) ^ 2 + 8 / (2 + s)
  let G' : ℝ → ℝ := fun s ↦ -64 / (2 + s) ^ 3 - 8 / (2 + s) ^ 2
  have hG_cd : ContDiffOn ℝ 1 G A1 := by
    have hne : ∀ s ∈ A1, (2 + s : ℝ) ≠ 0 := fun s hs ↦ by linarith [hs.1]
    have hadd : ContDiffOn ℝ 1 (fun s : ℝ ↦ 2 + s) A1 := contDiffOn_const.add contDiffOn_id
    exact ((contDiffOn_const (c := (32 : ℝ))).fun_div (hadd.pow 2)
      fun s hs ↦ pow_ne_zero 2 (hne s hs)).add ((contDiffOn_const (c := (8 : ℝ))).fun_div hadd hne)
  have hG_d : ∀ x ∈ A1, HasDerivAt G (G' x) x := fun x hx ↦ by
    have hx0 : 2 + x ≠ 0 := by linarith [hx.1]
    refine ((hasDerivAt_const_div_add_two_sq 32 x hx0).add
      (hasDerivAt_const_div_add_two 8 x hx0)).congr_deriv ?_
    dsimp only [G']; field_simp [hx0]; ring
  have hcost_eval (u₀' : ℝ≥0 → Ω5 → ℝ) (hu₀' : IsAdmissibleControl ℱ₀ A1 u₀') :
      Integrable (fun ω ↦ 72 * (∫ s in Set.Ioc 0 (1 : ℝ≥0), u₀' s ω ∂nnvolume) +
          G (∫ s in Set.Ioc 0 (1 : ℝ≥0), u₀' s ω ∂nnvolume) +
          ∫ t in Set.Ioc 0 (1 : ℝ≥0),
            (-24 / (2 + ∫ s in Set.Ioc 0 t, u₀' s ω ∂nnvolume) ^ 3 -
              3 / (2 + ∫ s in Set.Ioc 0 t, u₀' s ω ∂nnvolume) ^ 2) ∂nnvolume) P5 ∧
      lpMajorCost P5 1 4 2 (1 / 2) 1 (cpmmPoolValue 4) A1
        (fun _ ↦ 10) 1 wienerLpBrownian price h₀ u₀' jl =
        708 + ∫ ω, (72 * (∫ s in Set.Ioc 0 (1 : ℝ≥0), u₀' s ω ∂nnvolume) +
          G (∫ s in Set.Ioc 0 (1 : ℝ≥0), u₀' s ω ∂nnvolume) +
          ∫ t in Set.Ioc 0 (1 : ℝ≥0),
            (-24 / (2 + ∫ s in Set.Ioc 0 t, u₀' s ω ∂nnvolume) ^ 3 -
              3 / (2 + ∫ s in Set.Ioc 0 t, u₀' s ω ∂nnvolume) ^ 2) ∂nnvolume) ∂P5 := by
    let S : ℝ≥0 → Ω5 → ℝ := fun t ω ↦ ∫ s in Set.Ioc 0 t, u₀' s ω ∂nnvolume
    obtain ⟨hS_prog, hS_bdd, hcross_on, hcross_int, hW2, -, -⟩ :=
      lpMajor_W2_orthogonality hu₀' 3
    have hS1_bdd : ∀ ω, |S 1 ω| ≤ 1 := fun ω ↦ hS_bdd 1 ⟨zero_lt_one, le_rfl⟩ ω
    have h2S_p := (isStronglyProgressive_const ℱ₀ (2 : ℝ)).add hS_prog
    have hrunner (ω : Ω5) : (∫ t in Set.Ioc 0 (1 : ℝ≥0),
        lpPrintedRunningPayoff 4 (1 / 2)
          (lpEthProcess (fun _ ↦ 10) u₀' 1 wienerLpBrownian t ω)
          (lpAdjustedEthReserve 2 u₀' t ω) (u₀' t ω)
          (meanFieldReserveImpact A1 1 (cpmmPoolValue 4) price
            (fun t ω ↦ jointLawControlMarginal (jl t ω)) t ω)
          (controlMean A1 (jointLawControlMarginal (jl t ω))) ∂nnvolume) +
        h₀ (lpEthProcess (fun _ ↦ 10) u₀' 1 wienerLpBrownian 1 ω)
          (jointLawStateMarginal (jl 1 ω)) =
        708 + (72 * S 1 ω + G (S 1 ω) +
          ∫ t in Set.Ioc 0 (1 : ℝ≥0),
            (-24 / (2 + S t ω) ^ 3 - 3 / (2 + S t ω) ^ 2) ∂nnvolume) +
          72 * multiWienerCoord (κ := Fin 5) 2 1 ω + 0 +
          ∫ t in Set.Ioc 0 (1 : ℝ≥0), multiWienerCoord (κ := Fin 5) 2 t ω *
            (-8 * u₀' t ω / (2 + S t ω) ^ 3 - 3 / (2 + S t ω) ^ 3) ∂nnvolume := by
      have hftc := integral_Ioc_deriv_comp_admissible hu₀' hG_cd hG_d ω
      rw [show G 0 = 12 by norm_num [G]] at hftc
      have hint_1 : IntegrableOn (fun t ↦ G' (S t ω) * u₀' t ω) (Set.Ioc 0 (1 : ℝ≥0)) nnvolume :=
        integrableOn_Ioc_of_progressive_bounded
          (((isStronglyProgressive_div (isStronglyProgressive_const ℱ₀ (-64 : ℝ))
              (isStronglyProgressive_pow h2S_p 3)).sub
            (isStronglyProgressive_div (isStronglyProgressive_const ℱ₀ (8 : ℝ))
              (isStronglyProgressive_pow h2S_p 2))).mul hu₀'.1) 72
          (fun t ht ω' ↦ by
            have h2S : 1 ≤ 2 + S t ω' := by linarith [(abs_le.mp (hS_bdd t ht ω')).1]
            have h1 : |-64 / (2 + S t ω') ^ 3| ≤ 64 := by
              have h := abs_inv_pow_le h2S 3 (-64); norm_num at h; exact h
            have h2 : |8 / (2 + S t ω') ^ 2| ≤ 8 := by
              have h := abs_inv_pow_le h2S 2 8; norm_num at h; exact h
            rw [abs_mul]
            exact (mul_le_mul ((abs_sub _ _).trans (add_le_add h1 h2))
              (abs_le.mpr (hu₀'.2 t ω')) (abs_nonneg _) (by norm_num)).trans (by norm_num)) ω
      have hint_2 := integrableOn_inv_cubed_sub_sq hS_prog hS_bdd (-24) 3 ω
      have hsplit : (∫ t in Set.Ioc 0 (1 : ℝ≥0), lpPrintedRunningPayoff 4 (1 / 2)
          (lpEthProcess (fun _ ↦ 10) u₀' 1 wienerLpBrownian t ω)
          (lpAdjustedEthReserve 2 u₀' t ω) (u₀' t ω)
          (meanFieldReserveImpact A1 1 (cpmmPoolValue 4) price
            (fun t ω ↦ jointLawControlMarginal (jl t ω)) t ω)
          (controlMean A1 (jointLawControlMarginal (jl t ω))) ∂nnvolume) =
          (∫ t in Set.Ioc 0 (1 : ℝ≥0), G' (S t ω) * u₀' t ω ∂nnvolume) +
          (∫ t in Set.Ioc 0 (1 : ℝ≥0),
            (-24 / (2 + S t ω) ^ 3 - 3 / (2 + S t ω) ^ 2) ∂nnvolume) +
          (∫ t in Set.Ioc 0 (1 : ℝ≥0), multiWienerCoord (κ := Fin 5) 2 t ω *
            (-8 * u₀' t ω / (2 + S t ω) ^ 3 - 3 / (2 + S t ω) ^ 3) ∂nnvolume) := by
        refine setIntegral_Ioc_add3 hint_1 hint_2 (hcross_on ω) fun t ht ↦ ?_
        have hXadj : lpAdjustedEthReserve 2 u₀' t ω = 2 + S t ω := by rw [lpAdjustedEthReserve_def]
        have hx0 : lpEthProcess (fun _ ↦ 10) u₀' 1 wienerLpBrownian t ω =
            10 + S t ω + multiWienerCoord (κ := Fin 5) 2 t ω := by
          rw [lpEthProcess_def]; change 10 + S t ω + 1 * multiWienerCoord 2 t ω = _; ring
        rw [lpPrintedRunningPayoff_def, lpPriceKernel_def, hmean t ω, hH0 t ω, hXadj, hx0]
        dsimp only [G']
        have hne : 2 + S t ω ≠ 0 := by linarith [(abs_le.mp (hS_bdd t ht ω)).1]
        field_simp [hne]; ring
      rw [hsplit, hftc]
      dsimp only [h₀]; rw [lpEthProcess_def]
      set I₁ := ∫ t in Set.Ioc 0 (1 : ℝ≥0),
        (-24 / (2 + S t ω) ^ 3 - 3 / (2 + S t ω) ^ 2) ∂nnvolume
      set I₂ := ∫ t in Set.Ioc 0 (1 : ℝ≥0), multiWienerCoord (κ := Fin 5) 2 t ω *
        (-8 * u₀' t ω / (2 + S t ω) ^ 3 - 3 / (2 + S t ω) ^ 3) ∂nnvolume
      change (G (S 1 ω) - 12) + I₁ + I₂ +
          72 * (10 + S 1 ω + 1 * multiWienerCoord (κ := Fin 5) 2 1 ω) =
        708 + (72 * S 1 ω + G (S 1 ω) + I₁) +
          72 * multiWienerCoord (κ := Fin 5) 2 1 ω + 0 + I₂
      ring
    have hmain_int : Integrable (fun ω ↦ 72 * S 1 ω + G (S 1 ω) +
        ∫ t in Set.Ioc 0 (1 : ℝ≥0), (-24 / (2 + S t ω) ^ 3 - 3 / (2 + S t ω) ^ 2) ∂nnvolume)
        P5 := by
      have hS1_m := stronglyMeasurable_integral_Ioc_progressive hu₀'.1 1
      have hI_m := stronglyMeasurable_integral_Ioc_progressive
        ((isStronglyProgressive_div (isStronglyProgressive_const ℱ₀ (-24 : ℝ))
            (isStronglyProgressive_pow h2S_p 3)).sub
          (isStronglyProgressive_div (isStronglyProgressive_const ℱ₀ (3 : ℝ))
            (isStronglyProgressive_pow h2S_p 2))) 1
      have hG_m' : StronglyMeasurable (fun ω ↦ 32 / (2 + S 1 ω) ^ 2 + 8 / (2 + S 1 ω)) :=
        (stronglyMeasurable_const.div ((stronglyMeasurable_const.add hS1_m).pow 2)).add
          (stronglyMeasurable_const.div (stronglyMeasurable_const.add hS1_m))
      refine (integrable_const (140 : ℝ)).mono' (((stronglyMeasurable_const.mul hS1_m).add
        hG_m').add hI_m).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      have h2S1 : 1 ≤ 2 + S 1 ω := by linarith [(abs_le.mp (hS1_bdd ω)).1]
      have hG_le : |G (S 1 ω)| ≤ 40 := (abs_add_le _ _).trans (by
        have h1 := abs_inv_pow_le h2S1 2 32
        have h2 := abs_inv_pow_le h2S1 1 8
        simp only [pow_one] at h2; norm_num at h1 h2; linarith)
      have hI_le : |∫ t in Set.Ioc 0 (1 : ℝ≥0),
          (-24 / (2 + S t ω) ^ 3 - 3 / (2 + S t ω) ^ 2) ∂nnvolume| ≤ 27 := by
        calc |∫ t in Set.Ioc 0 (1 : ℝ≥0),
              (-24 / (2 + S t ω) ^ 3 - 3 / (2 + S t ω) ^ 2) ∂nnvolume|
            ≤ ∫ t in Set.Ioc 0 (1 : ℝ≥0),
                |-24 / (2 + S t ω) ^ 3 - 3 / (2 + S t ω) ^ 2| ∂nnvolume :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ in Set.Ioc 0 (1 : ℝ≥0), (27 : ℝ) ∂nnvolume :=
              setIntegral_mono_on (integrableOn_inv_cubed_sub_sq hS_prog hS_bdd (-24) 3 ω).abs
                (integrableOn_const (hs := by simp)) measurableSet_Ioc fun t ht ↦ by
                  have h2S : 1 ≤ 2 + S t ω := by linarith [(abs_le.mp (hS_bdd t ht ω)).1]
                  have h1 := abs_inv_pow_le h2S 3 (-24)
                  have h2 := abs_inv_pow_le h2S 2 3
                  norm_num at h1 h2; exact (abs_sub _ _).trans (by linarith)
          _ = 27 := setIntegral_Ioc_zero_one_const 27
      have h72 : |72 * S 1 ω| ≤ 72 := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith [hS1_bdd ω]
      rw [Real.norm_eq_abs]
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
    refine ⟨hmain_int, ?_⟩
    change ∫ ω, _ ∂P5 = _
    exact integral_add_four_eq_const_add P5 (708 : ℝ) hrunner hmain_int
      (hW2.1.const_mul (72 : ℝ)) (integrable_zero _ _ _) hcross_int.1
      (by rw [integral_const_mul, hW2.2, mul_zero])
      (integral_zero (G := ℝ) (μ := P5)) hcross_int.2
  have hu₀_adm : IsAdmissibleControl ℱ₀ A1 u₀ :=
    IsAdmissibleControl.const ⟨by norm_num, by norm_num⟩
  refine ⟨hX, hU, isFilteredIndepPreBrownian_wienerLpBrownian,
    lvr_const_one_pos, hu₀_adm, fun u₀' hu₀' ↦ ?_⟩
  change lpMajorCost P5 1 4 2 (1 / 2) 1 (cpmmPoolValue 4) A1
      (fun _ ↦ 10) 1 wienerLpBrownian price h₀ u₀ jl ≤
    lpMajorCost P5 1 4 2 (1 / 2) 1 (cpmmPoolValue 4) A1
      (fun _ ↦ 10) 1 wienerLpBrownian price h₀ u₀' jl
  obtain ⟨h0_int, h0_eq⟩ := hcost_eval u₀ hu₀_adm
  obtain ⟨h'_int, h'_eq⟩ := hcost_eval u₀' hu₀'
  rw [h0_eq, h'_eq]
  have hint_mono : (∫ ω, (72 * (∫ s in Set.Ioc 0 (1 : ℝ≥0), u₀ s ω ∂nnvolume) +
      G (∫ s in Set.Ioc 0 (1 : ℝ≥0), u₀ s ω ∂nnvolume) +
      ∫ t in Set.Ioc 0 (1 : ℝ≥0),
        (-24 / (2 + ∫ s in Set.Ioc 0 t, u₀ s ω ∂nnvolume) ^ 3 -
          3 / (2 + ∫ s in Set.Ioc 0 t, u₀ s ω ∂nnvolume) ^ 2) ∂nnvolume) ∂P5) ≤
      ∫ ω, (72 * (∫ s in Set.Ioc 0 (1 : ℝ≥0), u₀' s ω ∂nnvolume) +
      G (∫ s in Set.Ioc 0 (1 : ℝ≥0), u₀' s ω ∂nnvolume) +
      ∫ t in Set.Ioc 0 (1 : ℝ≥0),
        (-24 / (2 + ∫ s in Set.Ioc 0 t, u₀' s ω ∂nnvolume) ^ 3 -
          3 / (2 + ∫ s in Set.Ioc 0 t, u₀' s ω ∂nnvolume) ^ 2) ∂nnvolume) ∂P5 := by
    refine integral_mono h0_int h'_int fun ω ↦ ?_
    let S' : ℝ≥0 → ℝ := fun t ↦ ∫ s in Set.Ioc 0 t, u₀' s ω ∂nnvolume
    have hS'_mono : ∀ t ∈ Set.Ioc 0 (1 : ℝ≥0), -(t : ℝ) ≤ S' t := fun t ht ↦ by
      have h1 := (hu₀'.integrableOn_Ioc (Metric.isBounded_Icc (-1 : ℝ) 1) 1 ω).mono_set
        (Set.Ioc_subset_Ioc_right ht.2)
      simpa [Measure.real_def, nnvolume_Ioc] using
        setIntegral_mono_on (integrableOn_const (hs := by simp)) h1 measurableSet_Ioc fun s _ ↦
          (hu₀'.2 s ω).1
    have hS1'_bounds : -1 ≤ S' 1 ∧ S' 1 ≤ 1 := by
      have h1 := hu₀'.integrableOn_Ioc (Metric.isBounded_Icc (-1 : ℝ) 1) 1 ω
      refine ⟨by simpa using hS'_mono 1 ⟨zero_lt_one, le_rfl⟩, ?_⟩
      calc S' 1 ≤ ∫ _ in Set.Ioc 0 (1 : ℝ≥0), (1 : ℝ) ∂nnvolume :=
            setIntegral_mono_on h1 (integrableOn_const (hs := by simp)) measurableSet_Ioc fun s _ ↦
              (hu₀'.2 s ω).2
        _ = 1 := setIntegral_Ioc_zero_one_const 1
    have hS_term_le : 72 * (-1 : ℝ) + G (-1) ≤ 72 * S' 1 + G (S' 1) := by
      have h2S : 0 < 2 + S' 1 := by linarith [hS1'_bounds.1]
      have hdiff_factor : (72 * S' 1 + G (S' 1)) - (72 * (-1 : ℝ) + G (-1)) =
          (S' 1 + 1) ^ 2 * (72 * S' 1 + 176) / (2 + S' 1) ^ 2 := by
        have hne : 2 + S' 1 ≠ 0 := h2S.ne'
        dsimp only [G]; field_simp [hne]; ring
      linarith [show 0 ≤ (72 * S' 1 + G (S' 1)) - (72 * (-1 : ℝ) + G (-1)) from
        hdiff_factor ▸ div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hS1'_bounds.1]))
          (sq_nonneg _)]
    have hu0_S1 : (∫ s in Set.Ioc 0 (1 : ℝ≥0), u₀ s ω ∂nnvolume) = -1 := by
      simp [u₀, Measure.real_def, nnvolume_Ioc]
    have hI_le : (∫ t in Set.Ioc 0 (1 : ℝ≥0),
        (-24 / (2 + ∫ s in Set.Ioc 0 t, u₀ s ω ∂nnvolume) ^ 3 -
          3 / (2 + ∫ s in Set.Ioc 0 t, u₀ s ω ∂nnvolume) ^ 2) ∂nnvolume) ≤
        ∫ t in Set.Ioc 0 (1 : ℝ≥0), (-24 / (2 + S' t) ^ 3 - 3 / (2 + S' t) ^ 2) ∂nnvolume := by
      refine setIntegral_mono_on
        (integrableOn_inv_cubed_sub_sq (hu₀_adm.1.integral_Ioc nnvolume 0)
          (fun t ht ω' ↦ abs_integral_Ioc_le_one hu₀_adm ht ω') (-24) 3 ω)
        (integrableOn_inv_cubed_sub_sq (hu₀'.1.integral_Ioc nnvolume 0)
          (fun t ht ω' ↦ abs_integral_Ioc_le_one hu₀' ht ω') (-24) 3 ω)
        measurableSet_Ioc fun t ht ↦ ?_
      have hu0_t : (∫ s in Set.Ioc 0 t, u₀ s ω ∂nnvolume) = -(t : ℝ) := by
        simp [u₀, Measure.real_def, nnvolume_Ioc]
      have hmono := hS'_mono t ht
      have ht1 : (t : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr ht.2
      have hpos_l : 0 < 2 - (t : ℝ) := by linarith
      have hle_base : 2 - (t : ℝ) ≤ 2 + S' t := by linarith
      have h3 : 24 / (2 + S' t) ^ 3 ≤ 24 / (2 - (t : ℝ)) ^ 3 :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos hpos_l 3)
          (pow_le_pow_left₀ hpos_l.le hle_base 3)
      have h2 : 3 / (2 + S' t) ^ 2 ≤ 3 / (2 - (t : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hpos_l)
          (pow_le_pow_left₀ hpos_l.le hle_base 2)
      have hsub : (2 : ℝ) + -(t : ℝ) = 2 - (t : ℝ) := (sub_eq_add_neg 2 (t : ℝ)).symm
      rw [hu0_t, hsub]
      have h3n : -24 / (2 - (t : ℝ)) ^ 3 ≤ -24 / (2 + S' t) ^ 3 := by
        simpa [neg_div] using neg_le_neg h3
      have h2n : -3 / (2 - (t : ℝ)) ^ 2 ≤ -3 / (2 + S' t) ^ 2 := by
        simpa [neg_div] using neg_le_neg h2
      linarith
    rw [hu0_S1]; exact add_le_add hS_term_le hI_le
  linarith [hint_mono]

end Papers.arxiv_2603_17539

end
end
