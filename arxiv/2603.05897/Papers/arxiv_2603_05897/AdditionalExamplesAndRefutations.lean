module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Zamolodtchikov, "A Minimax Theory of
   Nonparametric Regression Under Covariate Shift", arXiv:2603.05897v1,
   https://arxiv.org/abs/2603.05897. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05897.DistributionFamilies
public import Papers.arxiv_2603_05897.TransferFunction

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additional Examples, Heuristic Decompositions, and Source Refutations (`arXiv:2603.05897v1`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
additional sound claims, boundary analyses, and genuine-carrier counterexamples with sharp repairs
from Sections 2, 3.2, 3.3, and 4.1 of Petr Zamolodtchikov's preprint *A Minimax Theory of
Nonparametric Regression Under Covariate Shift* (`arXiv:2603.05897v1`).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_05897

private lemma rpow_inv_rpow_self {x y : ℝ} (hx : 0 ≤ x) : (x⁻¹) ^ y = x ^ (-y) := by
  rw [Real.inv_rpow hx, ← Real.rpow_neg hx]

private lemma setLIntegral_closedBall_coord0 (f : ℝ → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    (∫⁻ y in Metric.closedBall x r, f (y 0) ∂volume) =
      ∫⁻ t in Set.Icc (x 0 - r) (x 0 + r), f t ∂volume := by
  rw [closedBall_coord0_preimage x r]
  exact volume_preserving_coord0Equiv.setLIntegral_comp_preimage_emb
    coord0Equiv.measurableEmbedding f (Set.Icc (x 0 - r) (x 0 + r))

private lemma ae_nonneg_coord0_withDensity (g : ℝ → ℝ) :
    ∀ᵐ x ∂(volume.withDensity fun y : EuclideanSpace ℝ (Fin 1) ↦
      ENNReal.ofReal (if 0 ≤ y 0 then g (y 0) else 0)), 0 ≤ x 0 := by
  have hRc : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | ¬ 0 ≤ x 0} :=
    (measurableSet_le measurable_const coord0Equiv.measurable).compl
  rw [ae_iff, withDensity_apply _ hRc]
  refine setLIntegral_eq_zero hRc fun x hx ↦ ?_; have hx0 : ¬ 0 ≤ x 0 := hx; dsimp only; simp [hx0]

private lemma lintegral_withDensity_coord0_Ioi {g : ℝ → ℝ} (hg_meas : Measurable g)
    (f : ℝ → ℝ≥0∞) (hf_meas : Measurable f) :
    (∫⁻ x : EuclideanSpace ℝ (Fin 1), f (coord0Equiv x)
      ∂(volume.withDensity fun y ↦ ENNReal.ofReal (if 0 ≤ y 0 then g (y 0) else 0))) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t) * f t ∂volume := by
  have hR : MeasurableSet {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} :=
    measurableSet_le measurable_const coord0Equiv.measurable
  have hgm : Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦
      ENNReal.ofReal (if 0 ≤ y 0 then g (y 0) else 0)) := ENNReal.measurable_ofReal.comp
    (Measurable.ite hR (hg_meas.comp coord0Equiv.measurable) measurable_const)
  have hfc : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (coord0Equiv x)) :=
    hf_meas.comp coord0Equiv.measurable
  rw [lintegral_withDensity_eq_lintegral_mul volume hgm hfc]
  have hcoord : (∫⁻ y : EuclideanSpace ℝ (Fin 1),
      ENNReal.ofReal (if 0 ≤ y 0 then g (y 0) else 0) * f (coord0Equiv y) ∂volume) =
      ∫⁻ t : ℝ, ENNReal.ofReal (if 0 ≤ t then g t else 0) * f t ∂volume :=
    lintegral_coord0 (fun t : ℝ ↦ ENNReal.ofReal (if 0 ≤ t then g t else 0) * f t)
  have hind : (fun t : ℝ ↦ ENNReal.ofReal (if 0 ≤ t then g t else 0) * f t) =
      (Set.Ici (0 : ℝ)).indicator (fun t ↦ ENNReal.ofReal (g t) * f t) := by
    ext t; by_cases ht : 0 ≤ t
    · rw [Set.indicator_of_mem ht, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    · rw [Set.indicator_of_notMem ht, ite_eq_right_iff.mpr fun h ↦ absurd h ht]; simp
  dsimp only [Pi.mul_apply]
  rw [hcoord, hind, lintegral_indicator measurableSet_Ici,
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]

/-! ### 1. Prediction loss identity (`main.tex:395–398`) -/

/-- Expected squared prediction loss of `f_hat` under `(Q, P_ε, f_star)`. -/
@[expose] noncomputable def predictionLoss {d : ℕ} (Q : Measure (EuclideanSpace ℝ (Fin d)))
    (P_ε : Measure ℝ) (f_star f_hat : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ z, (f_hat z.1 - z.2) ^ 2 ∂(regressionLaw Q P_ε f_star)

/-- Definitional unfolding of `predictionLoss`. -/
lemma predictionLoss_def {d : ℕ} (Q : Measure (EuclideanSpace ℝ (Fin d)))
    (P_ε : Measure ℝ) (f_star f_hat : EuclideanSpace ℝ (Fin d) → ℝ) :
    predictionLoss Q P_ε f_star f_hat =
      ∫ z, (f_hat z.1 - z.2) ^ 2 ∂(regressionLaw Q P_ε f_star) := rfl

private lemma predictionLoss_eq_integral_prod {d : ℕ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))}
    {P_ε : Measure ℝ} [IsProbabilityMeasure P_ε] {f_star g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_star : AEStronglyMeasurable f_star Q) (hg : AEStronglyMeasurable g Q) :
    predictionLoss Q P_ε f_star g =
      ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, ((g p.1 - f_star p.1) - p.2) ^ 2 ∂(Q.prod P_ε) := by
  let φ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun p ↦ (p.1, f_star p.1 + p.2)
  have hφ : AEMeasurable φ (Q.prod P_ε) := measurable_fst.aemeasurable.prodMk
    ((hf_star.aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).add measurable_snd.aemeasurable)
  have hmap_fst : (regressionLaw Q P_ε f_star).map Prod.fst = Q := by
    rw [regressionLaw_def, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hφ]
    change (Q.prod P_ε).map Prod.fst = Q; rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsm : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (g z.1 - z.2) ^ 2)
      (regressionLaw Q P_ε f_star) :=
    ((hg.comp_quasiMeasurePreserving
      ⟨measurable_fst.aemeasurable, by rw [hmap_fst]⟩).sub
        measurable_snd.aestronglyMeasurable).pow 2
  rw [predictionLoss_def, regressionLaw_def, integral_map hφ hsm]
  exact integral_congr_ae (.of_forall fun p ↦ by dsimp [φ]; ring)

/-- Excess prediction loss identity (`main.tex:395–398`). -/
theorem predictionLoss_sub_eq_l2 {d : ℕ} {Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure Q] {P_ε : Measure ℝ} {α ν : ℝ} (hε : IsSubExpNoise α ν P_ε)
    {f_star f_hat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_star : MemLp f_star 2 Q) (hf_hat : MemLp f_hat 2 Q) :
    predictionLoss Q P_ε f_star f_hat - predictionLoss Q P_ε f_star f_star =
      ∫ x, (f_hat x - f_star x) ^ 2 ∂Q := by
  have : IsProbabilityMeasure P_ε := hε.isProbabilityMeasure
  rw [predictionLoss_eq_integral_prod hf_star.aestronglyMeasurable hf_hat.aestronglyMeasurable,
    predictionLoss_eq_integral_prod hf_star.aestronglyMeasurable hf_star.aestronglyMeasurable]
  let Δ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f_hat x - f_star x
  have hΔ_lp : MemLp Δ 2 Q := hf_hat.sub hf_star
  have hfst_lp := hΔ_lp.comp_measurePreserving (measurePreserving_fst (μ := Q) (ν := P_ε))
  have hsnd_lp := (hε.memLp 2).comp_measurePreserving (measurePreserving_snd (μ := Q) (ν := P_ε))
  have hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (Δ p.1 - p.2) ^ 2)
      (Q.prod P_ε) := (hfst_lp.sub hsnd_lp).integrable_sq
  have hint2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (0 - p.2) ^ 2)
      (Q.prod P_ε) := by simpa using hsnd_lp.integrable_sq
  have hint_sq : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ Δ p.1 ^ 2 * 1)
      (Q.prod P_ε) := by simpa using hfst_lp.integrable_sq
  have hint_cross : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (2 * Δ p.1) * p.2)
      (Q.prod P_ε) := ((hΔ_lp.integrable one_le_two).const_mul 2).mul_prod hε.integrable
  rw [show (∫ p : EuclideanSpace ℝ (Fin d) × ℝ, (f_hat p.1 - f_star p.1 - p.2) ^ 2
      ∂(Q.prod P_ε)) = ∫ p, (Δ p.1 - p.2) ^ 2 ∂(Q.prod P_ε) from rfl,
    show (∫ p : EuclideanSpace ℝ (Fin d) × ℝ, (f_star p.1 - f_star p.1 - p.2) ^ 2
      ∂(Q.prod P_ε)) = ∫ p, (0 - p.2) ^ 2 ∂(Q.prod P_ε) by simp [sub_self],
    ← integral_sub hint1 hint2, show (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (Δ p.1 - p.2) ^ 2 - (0 - p.2) ^ 2) = fun p ↦ Δ p.1 ^ 2 * 1 - (2 * Δ p.1) * p.2 by
      ext p; ring, integral_sub hint_sq hint_cross,
    integral_prod_mul (fun x ↦ Δ x ^ 2) (fun _ : ℝ ↦ (1 : ℝ)),
    integral_prod_mul (fun x ↦ 2 * Δ x) (fun e : ℝ ↦ e), hε.integral_eq_zero]
  simp [measureReal_def]; rfl

/-! ### 2. Non-membership examples (`main.tex:428, 608`) -/

private lemma gaussian_map_coord0_eq_withDensity :
    (ProbabilityTheory.gaussianReal 0 1).map coord0Equiv.symm =
      volume.withDensity (fun y : EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 (y 0))) := by
  ext s hs; rw [Measure.map_apply coord0Equiv.symm.measurable hs,
    ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ (coord0Equiv.symm.measurable hs), withDensity_apply _ hs]
  refine Eq.trans (setLIntegral_congr_fun (coord0Equiv.symm.measurable hs) fun t _ ↦ ?_)
    (volume_preserving_coord0Equiv.symm.setLIntegral_comp_preimage_emb
      coord0Equiv.symm.measurableEmbedding (fun y : EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 (y 0))) s)
  simp only [ProbabilityTheory.gaussianPDF_def]
  change ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 t) =
    ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 (coord0Equiv (coord0Equiv.symm t)))
  rw [coord0Equiv.apply_symm_apply]

/-- A 1D standard Gaussian distribution does not belong to `InLocalMassClass D θ` for any
`D, θ : ℝ` (`main.tex:428`). -/
theorem not_inLocalMassClass_gaussian :
    let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (ProbabilityTheory.gaussianReal 0 1).map coord0Equiv.symm
    ∀ D θ : ℝ, ¬ InLocalMassClass D θ P := by
  intro P D θ hP; have hθ : 0 < θ := hP.theta_pos
  let g : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1
  have hg_pos : ∀ t : ℝ, 0 < g t := fun t ↦ ProbabilityTheory.gaussianPDFReal_pos 0 1 t one_ne_zero
  have hg_cont : Continuous g := by unfold g ProbabilityTheory.gaussianPDFReal; fun_prop
  have hP_with : P = volume.withDensity (fun y ↦ ENNReal.ofReal (g (y 0))) :=
    gaussian_map_coord0_eq_withDensity
  have hsupp : P.support = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ (Measure.mem_support_iff_forall x).mpr fun U hU ↦ ?_
    rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ, hsub⟩
    let r : ℝ := δ / 2; have hr : 0 < r := half_pos hδ
    have hmin : ∀ t ∈ Set.Icc (x 0 - r) (x 0 + r), g (|x 0| + r) ≤ g t := fun t ht ↦ by
      have hsq : t ^ 2 ≤ (|x 0| + r) ^ 2 := by
        nlinarith [ht.1, ht.2, neg_abs_le (x 0), le_abs_self (x 0)]
      dsimp [g]; simp only [ProbabilityTheory.gaussianPDFReal_def, sub_zero, NNReal.coe_one,
        mul_one]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    have hlow : ENNReal.ofReal (g (|x 0| + r)) * ENNReal.ofReal (2 * r) ≤
        P (Metric.closedBall x r) := by
      rw [hP_with, withDensity_apply _ measurableSet_closedBall,
        setLIntegral_closedBall_coord0 (fun t ↦ ENNReal.ofReal (g t)) x r]
      calc ENNReal.ofReal (g (|x 0| + r)) * ENNReal.ofReal (2 * r)
          = ∫⁻ _ in Set.Icc (x 0 - r) (x 0 + r), ENNReal.ofReal (g (|x 0| + r)) ∂volume := by
            rw [setLIntegral_const, Real.volume_Icc]; congr 2; ring
        _ ≤ ∫⁻ t in Set.Icc (x 0 - r) (x 0 + r), ENNReal.ofReal (g t) ∂volume :=
            setLIntegral_mono' measurableSet_Icc fun t ht ↦ ENNReal.ofReal_le_ofReal (hmin t ht)
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hg_pos _)).ne'
      (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      (hlow.trans (measure_mono ((Metric.closedBall_subset_ball (half_lt_self hδ)).trans hsub)))
  have hae : (fun y ↦ ENNReal.ofReal (localDensity hP y)) =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (g (y 0)) := by
    have h1 := Measure.rnDeriv_withDensity₀ volume
      (ENNReal.measurable_ofReal.comp (measurable_localDensity hP)).aemeasurable
    have h2 := Measure.rnDeriv_withDensity₀ volume
      (ENNReal.measurable_ofReal.comp (hg_cont.measurable.comp coord0Equiv.measurable)).aemeasurable
    dsimp only [Function.comp_def] at h1 h2
    have hP_with' : P = volume.withDensity (fun y ↦ ENNReal.ofReal (g (coord0Equiv y))) := hP_with
    rw [← withDensity_localDensity hP] at h1; rw [← hP_with'] at h2; exact h1.symm.trans h2
  let R : ℝ := max 2 (2 * Real.log (2 * θ + 1) + 1)
  have hR2 : 2 ≤ R := le_max_left _ _; have hRlog : 2 * Real.log (2 * θ + 1) + 1 ≤ R :=
    le_max_right _ _
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Set.Ioo R (R + 1)}
  have hS_vol : volume S = 1 := by
    change volume (coord0Equiv ⁻¹' Set.Ioo R (R + 1)) = 1
    rw [volume_preserving_coord0Equiv.measure_preimage measurableSet_Ioo.nullMeasurableSet,
      Real.volume_Ioo]; norm_num
  obtain ⟨x, hxS, hxe⟩ : ∃ x ∈ S, ENNReal.ofReal (localDensity hP x) =
      ENNReal.ofReal (g (x 0)) := by
    by_contra hno; push Not at hno
    exact absurd (measure_mono_null (fun x hx ↦ hno x hx) (ae_iff.mp hae))
      (by rw [hS_vol]; norm_num)
  have hx0_gt : R < x 0 := hxS.1
  have hpx_eq : localDensity hP x = g (x 0) :=
    (ENNReal.ofReal_eq_ofReal_iff (localDensity_nonneg hP x) (hg_pos (x 0)).le).mp hxe
  have hball := localMass_upper hP (hsupp ▸ Set.mem_univ x) (r := 1) ⟨zero_lt_one, le_rfl⟩
  rw [pow_one, mul_one, hpx_eq] at hball
  have hlow_g : ∀ t ∈ Set.Icc (x 0 - 1) (x 0 - 1 / 2),
      Real.exp (x 0 / 2 - 1 / 8) * g (x 0) ≤ g t := fun t ht ↦ by
    have ht_nonneg : 0 ≤ t := by linarith [ht.1]
    have ht_sq : t ^ 2 ≤ (x 0 - 1 / 2) ^ 2 := by nlinarith [ht.2]
    dsimp [g]; simp only [ProbabilityTheory.gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hmass_low : ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (x 0 / 2 - 1 / 8) * g (x 0)) ≤
      P (Metric.closedBall x 1) := by
    rw [hP_with, withDensity_apply _ measurableSet_closedBall,
      setLIntegral_closedBall_coord0 (fun t ↦ ENNReal.ofReal (g t)) x 1]
    have hnn1 : 0 ≤ Real.exp (x 0 / 2 - 1 / 8) * g (x 0) :=
      mul_nonneg (Real.exp_pos _).le (hg_pos (x 0)).le
    calc ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (x 0 / 2 - 1 / 8) * g (x 0))
        = ∫⁻ _ in Set.Icc (x 0 - 1) (x 0 - 1 / 2),
            ENNReal.ofReal (Real.exp (x 0 / 2 - 1 / 8) * g (x 0)) ∂volume := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hnn1]; congr 1; ring
      _ ≤ ∫⁻ t in Set.Icc (x 0 - 1) (x 0 - 1 / 2), ENNReal.ofReal (g t) ∂volume :=
          setLIntegral_mono' measurableSet_Icc fun t ht ↦ ENNReal.ofReal_le_ofReal (hlow_g t ht)
      _ ≤ ∫⁻ t in Set.Icc (x 0 - 1) (x 0 + 1), ENNReal.ofReal (g t) ∂volume :=
          lintegral_mono_set (Set.Icc_subset_Icc le_rfl (by linarith))
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hreal_low : (1 / 2 : ℝ) * Real.exp (x 0 / 2 - 1 / 8) * g (x 0) ≤
      P.real (Metric.closedBall x 1) := by
    rw [MeasureTheory.measureReal_def,
      ← ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hg_pos (x 0)).le)]
    exact ENNReal.toReal_mono (measure_ne_top P _) hmass_low
  have hexp_bound : Real.exp (x 0 / 2 - 1 / 8) ≤ 2 * θ := by
    linarith [le_of_mul_le_mul_right (hreal_low.trans hball) (hg_pos (x 0))]
  have hlt_exp : 2 * θ + 1 < Real.exp (x 0 / 2 - 1 / 8) :=
    (Real.exp_log (by linarith : 0 < 2 * θ + 1)).symm ▸ Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- For `1 < a`, the 1D power-law distribution with density `a * x ^ (a - 1)` on `[0, 1]`
vanishes at `0` and therefore does not belong to `InLocalMassClass D θ` for any `D, θ : ℝ`
(`main.tex:428, 608`). -/
theorem not_inLocalMassClass_powerLawUnit {a : ℝ} (ha : 1 < a) :
    let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.withDensity fun x : EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (if 0 ≤ x 0 ∧ x 0 ≤ 1 then a * (x 0) ^ (a - 1) else 0)
    ∀ D θ : ℝ, ¬ InLocalMassClass D θ P := by
  intro P D θ hP; have hθ : 0 < θ := hP.theta_pos; have ha₀ : 0 < a := zero_lt_one.trans ha
  have hball_eq : ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r) = ENNReal.ofReal (r ^ a) := by
    intro r hr; rw [withDensity_apply _ measurableSet_closedBall, setLIntegral_closedBall_coord0
      (fun t ↦ ENNReal.ofReal (if 0 ≤ t ∧ t ≤ 1 then a * t ^ (a - 1) else 0)) 0 r]
    simp only [PiLp.zero_apply, zero_sub, zero_add]
    have hsub_eq : Set.Icc (-r) r ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) r := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Icc]
      exact ⟨fun ⟨⟨_, htr⟩, ⟨ht0, _⟩⟩ ↦ ⟨ht0, htr⟩,
        fun ⟨ht0, htr⟩ ↦ ⟨⟨by linarith [hr.1], htr⟩, ⟨ht0, htr.trans hr.2⟩⟩⟩
    have h1 : (∫⁻ t in Set.Icc (-r) r,
        ENNReal.ofReal (if 0 ≤ t ∧ t ≤ 1 then a * t ^ (a - 1) else 0) ∂volume) =
        ∫⁻ t in Set.Icc (-r) r,
          (Set.Icc (0 : ℝ) 1).indicator (fun u ↦ ENNReal.ofReal (a * u ^ (a - 1))) t ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
      by_cases ht : 0 ≤ t ∧ t ≤ 1
      · rw [Set.indicator_of_mem ht, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      · rw [Set.indicator_of_notMem ht, ite_eq_right_iff.mpr fun h ↦ absurd h ht,
        ENNReal.ofReal_zero]
    have hint : IntegrableOn (fun t : ℝ ↦ a * t ^ (a - 1)) (Set.Ioc (0 : ℝ) r) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)).1.const_mul a
    have heval : ∫ t in Set.Ioc (0 : ℝ) r, a * t ^ (a - 1) = r ^ a := by
      rw [← intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < a - 1)), show a - 1 + 1 = a by ring,
        Real.zero_rpow ha₀.ne', sub_zero, mul_div_cancel₀ _ ha₀.ne']
    rw [h1, setLIntegral_indicator (t := Set.Icc (-r) r)
      (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (fun u : ℝ ↦ ENNReal.ofReal (a * u ^ (a - 1))),
      Set.inter_comm, hsub_eq, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem
        measurableSet_Ioc fun t ht ↦ mul_nonneg ha₀.le (Real.rpow_nonneg ht.1.le _)), heval]
  have h0_supp : (0 : EuclideanSpace ℝ (Fin 1)) ∈ P.support := by
    rw [Measure.mem_support_iff_forall]; intro U hU; rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ,
      hsub⟩
    let r : ℝ := min (δ / 2) 1; have hr_pos : 0 < r := lt_min (half_pos hδ) zero_lt_one
    refine lt_of_lt_of_le ?_ (measure_mono ((Metric.closedBall_subset_ball
      ((min_le_left (δ / 2) 1).trans_lt (half_lt_self hδ))).trans hsub))
    rw [hball_eq r ⟨hr_pos, min_le_right _ _⟩]
    exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr_pos a)
  let K : ℝ := θ⁻¹ * localDensity hP 0
  have hK_pos : 0 < K := mul_pos (inv_pos.mpr hθ) (localDensity_pos_of_mem_support hP h0_supp)
  have ha1 : 0 < a - 1 := sub_pos.mpr ha; let r : ℝ := min 1 ((K / 2) ^ (a - 1)⁻¹)
  have hr_pos : 0 < r := lt_min zero_lt_one (Real.rpow_pos_of_pos (half_pos hK_pos) _)
  have hlow := localMass_lower hP h0_supp ⟨hr_pos, min_le_left _ _⟩
  rw [pow_one, MeasureTheory.measureReal_def, hball_eq r ⟨hr_pos, min_le_left _ _⟩,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr_pos.le a)] at hlow
  have hKr : K ≤ r ^ (a - 1) := le_of_mul_le_mul_right (calc K * r ≤ r ^ a := hlow
    _ = r ^ ((a - 1) + 1) := by ring_nf
    _ = r ^ (a - 1) * r := by rw [Real.rpow_add hr_pos, Real.rpow_one]) hr_pos
  have hr_pow : r ^ (a - 1) ≤ K / 2 :=
    (Real.rpow_le_rpow hr_pos.le (min_le_right _ _) ha1.le).trans_eq
    (by rw [← Real.rpow_mul (half_pos hK_pos).le, inv_mul_cancel₀ ha1.ne', Real.rpow_one])
  linarith

/-! ### 3. Rényi non-sharpness example (`main.tex:711`) -/

private lemma renyiDiv_ofReal_lt_top_of_hellinger_lt_top {α : Type*} [MeasurableSpace α]
    (Q P : Measure α) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {r : ℝ} (hr : 1 < r) (hhell : InformationTheory.hellingerIntegral r Q P < ⊤) :
    InformationTheory.renyiDiv (ENNReal.ofReal r) Q P < ⊤ := by
  rw [InformationTheory.renyiDiv_ofReal (zero_lt_one.trans hr) hr.ne' Q P]
  have hlog_nn : 0 ≤ ENNReal.log (InformationTheory.hellingerIntegral r Q P) :=
    ENNReal.zero_le_log_iff.mpr (InformationTheory.one_le_hellingerIntegral hr)
  have hlog_coe : ENNReal.log (InformationTheory.hellingerIntegral r Q P) =
      ((ENNReal.log (InformationTheory.hellingerIntegral r Q P)).toReal : EReal) :=
    (EReal.coe_toReal (ENNReal.log_lt_top_iff.mpr hhell).ne
      (ne_bot_of_le_ne_bot EReal.zero_ne_bot hlog_nn)).symm
  rw [hlog_coe, ← EReal.coe_mul, EReal.real_coe_toENNReal]; exact ENNReal.ofReal_lt_top

private lemma integrableOn_Ioi_one_add_rpow_mul_exp_neg {r c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ (1 + t) ^ r * Real.exp (-c * t)) (Set.Ioi 0) := by
  let k : ℕ := Nat.ceil r; have hc2 : 0 < c / 2 := half_pos hc
  let C : ℝ := (c / 2)⁻¹ ^ k * (Nat.factorial k : ℝ) * Real.exp (c / 2)
  refine ((exp_neg_integrableOn_Ioi 0 hc2).const_mul C).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
  have hrpow : (1 + t) ^ r ≤ (1 + t) ^ k :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil r)).trans_eq
      (Real.rpow_natCast (1 + t) k)
  have hfac := Real.pow_div_factorial_le_exp ((c / 2) * (1 + t)) (by positivity) k
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hfac
  have h1t_exp : (1 + t) ^ k ≤ C * Real.exp ((c / 2) * t) := by
    calc (1 + t) ^ k = (c / 2)⁻¹ ^ k * (((c / 2) * (1 + t)) ^ k) := by
          rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc2.ne', one_pow, one_mul]
      _ ≤ (c / 2)⁻¹ ^ k * (Real.exp ((c / 2) * (1 + t)) * (Nat.factorial k : ℝ)) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = C * Real.exp ((c / 2) * t) := by
          rw [show (c / 2) * (1 + t) = c / 2 + (c / 2) * t by ring, Real.exp_add]; dsimp [C]; ring
  rw [Real.norm_of_nonneg (by positivity)]
  calc (1 + t) ^ r * Real.exp (-c * t) ≤ (1 + t) ^ k * Real.exp (-c * t) :=
        mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le
    _ ≤ (C * Real.exp ((c / 2) * t)) * Real.exp (-c * t) :=
        mul_le_mul_of_nonneg_right h1t_exp (Real.exp_pos _).le
    _ = C * Real.exp (-(c / 2) * t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma hellingerIntegral_coord0_Ici {p q : ℝ → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_pos : ∀ t, 0 ≤ t → 0 < p t) (hq_pos : ∀ t, 0 ≤ t → 0 < q t) {α : ℝ} (hα : 1 < α) :
    let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.withDensity (fun x ↦ ENNReal.ofReal (if 0 ≤ x 0 then p (x 0) else 0))
    let Q : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.withDensity (fun x ↦ ENNReal.ofReal (if 0 ≤ x 0 then q (x 0) else 0))
    IsProbabilityMeasure P → IsProbabilityMeasure Q →
    InformationTheory.hellingerIntegral α Q P =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p t * (q t / p t) ^ α) ∂volume := by
  intro P Q _ _
  let fP : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (if 0 ≤ x 0 then p (x 0) else 0)
  let fR : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (if 0 ≤ x 0 then q (x 0) / p (x 0) else 0)
  have hR_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} :=
    measurableSet_le measurable_const coord0Equiv.measurable
  have hfP_meas : Measurable fP := ENNReal.measurable_ofReal.comp
    (Measurable.ite hR_meas (hp_meas.comp coord0Equiv.measurable) measurable_const)
  have hfR_meas : Measurable fR := ENNReal.measurable_ofReal.comp
    (Measurable.ite hR_meas ((hq_meas.div hp_meas).comp coord0Equiv.measurable) measurable_const)
  have hQ_eq : Q = P.withDensity fR := by
    change volume.withDensity (fun x ↦ ENNReal.ofReal (if 0 ≤ x 0 then q (x 0) else 0)) =
      (volume.withDensity fP).withDensity fR
    rw [← withDensity_mul volume hfP_meas hfR_meas]; congr 1; ext x
    dsimp only [Pi.mul_apply, fP, fR]; by_cases hx : 0 ≤ x 0
    · simp only [hx, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (hp_pos (x 0) hx).le, mul_div_cancel₀ _ (hp_pos (x 0) hx).ne']
    · simp [hx]
  rw [InformationTheory.hellingerIntegral_of_one_lt_of_ac hα
    (hQ_eq ▸ withDensity_absolutelyContinuous P fR)]
  have hcongr : ∫⁻ x, Q.rnDeriv P x ^ α ∂P =
      ∫⁻ x, ENNReal.ofReal (q (coord0Equiv x) / p (coord0Equiv x)) ^ α ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hQ_eq ▸ Measure.rnDeriv_withDensity P hfR_meas,
      ae_nonneg_coord0_withDensity p] with x hx hx0
    rw [hx]; simp [fR, hx0, coord0Equiv_apply]
  have hf_meas : Measurable fun t : ℝ ↦ ENNReal.ofReal (q t / p t) ^ α :=
    (ENNReal.measurable_ofReal.comp (hq_meas.div hp_meas)).pow_const α
  rw [hcongr, lintegral_withDensity_coord0_Ioi hp_meas _ hf_meas]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
  rw [ENNReal.ofReal_rpow_of_pos (div_pos (hq_pos t ht0) (hp_pos t ht0)),
    ← ENNReal.ofReal_mul (hp_pos t ht0).le]

/-- Non-sharpness of the Rényi divergence lower bound (`main.tex:711`). -/
theorem renyi_non_sharpness_pareto_exp {a : ℝ} (ha : 0 < a) :
    let P := paretoMeasure a 1; let Q := expMeasure 1
    integrabilityIndex P Q = ⊤ ∧
      (∀ α : ℝ, 1 < α → InformationTheory.renyiDiv (ENNReal.ofReal α) Q P < ⊤) ∧
      integrabilityIndex P P = ENNReal.ofReal (a / (a + 1)) := by
  intro P Q; have hP_prob := isProbabilityMeasure_paretoMeasure ha zero_lt_one
  have hQ_prob := isProbabilityMeasure_expMeasure zero_lt_one
  let p : ℝ → ℝ := fun t ↦ (a / 1) * (1 + t / 1) ^ (-(a + 1))
  let q : ℝ → ℝ := fun t ↦ 1 * Real.exp (-1 * t)
  refine ⟨?_, fun α hα ↦ ?_, integrabilityIndex_paretoMeasure_self ha zero_lt_one⟩
  · rw [eq_top_iff]; refine le_of_forall_lt fun b hb ↦ ?_
    rcases ENNReal.lt_iff_exists_coe.mp hb with ⟨c, rfl, _⟩
    refine lt_integrabilityIndex_iff.mpr ⟨c + 1, ?_, ENNReal.coe_lt_coe.mpr (lt_add_one c)⟩
    let γ : ℝ := ((c + 1 : ℝ≥0) : ℝ)
    have hT_eq : transferFn P Q γ = ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (a ^ (-γ) * ((1 + t) ^ (γ * (a + 1)) * Real.exp (-1 * t))) ∂volume := by
      dsimp [P, Q]; rw [paretoMeasure_def, expMeasure_def]
      simp only [paretoDensity_def, expDensity_def]
      rw [transferFn_coord0_Ioi (c := 0) (p := p) (q := q) (by fun_prop) (by fun_prop)
        (fun t ht ↦ by dsimp [p]; positivity) (fun t _ ↦ by dsimp [q]; positivity) γ]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le; congr 1; dsimp [p, q]
      rw [div_one, div_one, mul_inv, Real.mul_rpow (by positivity) (by positivity),
        rpow_inv_rpow_self ha.le, rpow_inv_rpow_self (by positivity),
        ← Real.rpow_mul (by positivity), show -(a + 1) * -γ = γ * (a + 1) by ring]; ring
    have hint := (integrableOn_Ioi_one_add_rpow_mul_exp_neg
      (r := γ * (a + 1)) (c := 1) zero_lt_one).const_mul (a ^ (-γ))
    rw [hT_eq, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ mul_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg (by linarith [ht.out]) _) (Real.exp_pos _).le))]
    exact ENNReal.ofReal_lt_top
  · have hhell_eq : InformationTheory.hellingerIntegral α Q P = ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (a ^ (1 - α) * ((1 + t) ^ ((α - 1) * (a + 1)) * Real.exp (-α * t)))
          ∂volume := by
      have h1 := hellingerIntegral_coord0_Ici (p := p) (q := q) (by fun_prop) (by fun_prop)
        (fun t ht ↦ by dsimp [p]; positivity) (fun t _ ↦ by dsimp [q]; positivity) hα
        hP_prob hQ_prob
      have hPQ_unfold : InformationTheory.hellingerIntegral α Q P =
          InformationTheory.hellingerIntegral α
            (volume.withDensity fun x : EuclideanSpace ℝ (Fin 1) ↦
              ENNReal.ofReal (if 0 ≤ x 0 then q (x 0) else 0))
            (volume.withDensity fun x : EuclideanSpace ℝ (Fin 1) ↦
              ENNReal.ofReal (if 0 ≤ x 0 then p (x 0) else 0)) := by
        dsimp [P, Q]; rw [paretoMeasure_def, expMeasure_def]
        simp [paretoDensity_def, expDensity_def, p, q]
      rw [hPQ_unfold, h1]; refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le; have h1t : 0 < 1 + t := by linarith
      congr 1; dsimp [p, q]
      rw [div_one, div_one, one_mul, div_eq_mul_inv,
        Real.mul_rpow (Real.exp_pos _).le (inv_nonneg.mpr (by positivity)),
        rpow_inv_rpow_self (by positivity), ← Real.exp_mul,
        Real.mul_rpow ha.le (Real.rpow_nonneg h1t.le _), ← Real.rpow_mul h1t.le,
        show -1 * t * α = -α * t by ring, show -(a + 1) * -α = α * (a + 1) by ring]
      have hpow_a : a * a ^ (-α) = a ^ (1 - α) := by
        nth_rw 1 [← Real.rpow_one a]; rw [← Real.rpow_add ha, sub_eq_add_neg]
      have hpow_t : (1 + t) ^ (-(a + 1)) * (1 + t) ^ (α * (a + 1)) =
          (1 + t) ^ ((α - 1) * (a + 1)) := by rw [← Real.rpow_add h1t]; congr 1; ring
      calc a * (1 + t) ^ (-(a + 1)) * (Real.exp (-α * t) * (a ^ (-α) * (1 + t) ^ (α * (a + 1))))
          = (a * a ^ (-α)) *
              (((1 + t) ^ (-(a + 1)) * (1 + t) ^ (α * (a + 1))) * Real.exp (-α * t)) := by ring
        _ = a ^ (1 - α) * ((1 + t) ^ ((α - 1) * (a + 1)) * Real.exp (-α * t)) := by
            rw [hpow_a, hpow_t]
    have hint := (integrableOn_Ioi_one_add_rpow_mul_exp_neg
      (r := (α - 1) * (a + 1)) (c := α) (zero_lt_one.trans hα)).const_mul (a ^ (1 - α))
    refine renyiDiv_ofReal_lt_top_of_hellinger_lt_top Q P hα ?_
    rw [hhell_eq, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ mul_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg (by linarith [ht.out]) _) (Real.exp_pos _).le))]
    exact ENNReal.ofReal_lt_top

/-! ### 4. Heuristic three-term integral decomposition (`main.tex:584–590`,
  `\label{eq.three.terms}`) -/

/-- Heuristic three-term integral decomposition (`main.tex:584–590`, `\label{eq.three.terms}`). -/
theorem eq_three_terms_integral {d : ℕ} {Q : Measure (EuclideanSpace ℝ (Fin d))}
    {p q err : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q) (herr_int : Integrable err Q)
    {rBeta τ n m lam : ℝ} (hτ : 1 < τ) (hm : 0 < m) (hq_nn : ∀ x, 0 ≤ q x)
    (h_neg : ∀ x ∈ {x | n * p x < τ⁻¹ * m * q x}, err x ≤ (m * q x) ^ (-rBeta))
    (h_pos : ∀ x ∈ {x | τ * m * q x < n * p x}, err x ≤ (n * p x) ^ (-rBeta))
    (h_tau : ∀ x ∈ {x | τ⁻¹ * m * q x ≤ n * p x ∧ n * p x ≤ τ * m * q x},
      err x ≤ (n * p x) ^ (-lam * rBeta) * (m * q x) ^ (-(1 - lam) * rBeta))
    (hint_neg : IntegrableOn (fun x ↦ (m * q x) ^ (-rBeta)) {x | n * p x < τ⁻¹ * m * q x} Q)
    (hint_pos : IntegrableOn (fun x ↦ (n * p x) ^ (-rBeta)) {x | τ * m * q x < n * p x} Q)
    (hint_tau : IntegrableOn
      (fun x ↦ (n * p x) ^ (-lam * rBeta) * (m * q x) ^ (-(1 - lam) * rBeta))
      {x | τ⁻¹ * m * q x ≤ n * p x ∧ n * p x ≤ τ * m * q x} Q) :
    ∫ x, err x ∂Q ≤ (∫ x in {x | n * p x < τ⁻¹ * m * q x}, (m * q x) ^ (-rBeta) ∂Q) +
      (∫ x in {x | τ * m * q x < n * p x}, (n * p x) ^ (-rBeta) ∂Q) +
      (∫ x in {x | τ⁻¹ * m * q x ≤ n * p x ∧ n * p x ≤ τ * m * q x},
        (n * p x) ^ (-lam * rBeta) * (m * q x) ^ (-(1 - lam) * rBeta) ∂Q) := by
  let E_neg : Set (EuclideanSpace ℝ (Fin d)) := {x | n * p x < τ⁻¹ * m * q x}
  let E_pos : Set (EuclideanSpace ℝ (Fin d)) := {x | τ * m * q x < n * p x}
  let E_tau : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | τ⁻¹ * m * q x ≤ n * p x ∧ n * p x ≤ τ * m * q x}
  have hE_neg : MeasurableSet E_neg :=
    measurableSet_lt (measurable_const.mul hp_meas) (measurable_const.mul hq_meas)
  have hE_pos : MeasurableSet E_pos :=
    measurableSet_lt (measurable_const.mul hq_meas) (measurable_const.mul hp_meas)
  have hE_tau : MeasurableSet E_tau :=
    (measurableSet_le (measurable_const.mul hq_meas) (measurable_const.mul hp_meas)).inter
      (measurableSet_le (measurable_const.mul hp_meas) (measurable_const.mul hq_meas))
  have hτ_inv : τ⁻¹ ≤ τ := (inv_le_one_of_one_le₀ hτ.le).trans hτ.le
  have hdisj_np : Disjoint E_neg E_pos := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have h1 : n * p x < τ⁻¹ * m * q x := hx1; have h2 : τ * m * q x < n * p x := hx2
    have h3 : τ⁻¹ * (m * q x) ≤ τ * (m * q x) :=
      mul_le_mul_of_nonneg_right hτ_inv (mul_nonneg hm.le (hq_nn x)); linarith
  have hdisj_nt : Disjoint E_neg E_tau :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_le_of_gt h1) h2.1
  have hdisj_pt : Disjoint E_pos E_tau :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_le_of_gt h1) h2.2
  have hunion : E_neg ∪ E_pos ∪ E_tau = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, E_neg, E_pos, E_tau]
    rcases lt_or_ge (n * p x) (τ⁻¹ * m * q x) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_or_ge (τ * m * q x) (n * p x) with h2 | h2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨h1, h2⟩
  rw [← setIntegral_univ, ← hunion,
    setIntegral_union (Disjoint.union_left hdisj_nt hdisj_pt) hE_tau
      herr_int.integrableOn herr_int.integrableOn,
    setIntegral_union hdisj_np hE_pos herr_int.integrableOn herr_int.integrableOn]
  exact add_le_add (add_le_add (setIntegral_mono_on herr_int.integrableOn hint_neg hE_neg h_neg)
      (setIntegral_mono_on herr_int.integrableOn hint_pos hE_pos h_pos))
    (setIntegral_mono_on herr_int.integrableOn hint_tau hE_tau h_tau)

/-! ### 5. Universal Hölder constraint and fixed-index emptiness (`main.tex:490`) -/

/-- Universal Hölder bound on transfer functions. -/
theorem transferFn_self_lt_top_of_transferFn_lt_top {d : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : HasLebesgueDensity d P) (hQ : HasLebesgueDensity d Q)
    {γ : ℝ} (hγ : 0 ≤ γ) (hfin : transferFn P Q γ < ⊤) :
    transferFn Q Q (γ / (1 + γ)) < ⊤ := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  rcases hγ.eq_or_lt with rfl | hγ_pos; · simp
  obtain ⟨p, hp_meas, _, hp_eq⟩ := exists_density_of_hasLebesgueDensity hP
  obtain ⟨q, hq_meas, hq_nn, hq_eq⟩ := exists_density_of_hasLebesgueDensity hQ
  let a : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (p x)
  let b : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (q x)
  have ha_meas : Measurable a := ENNReal.measurable_ofReal.comp hp_meas
  have hb_meas : Measurable b := ENNReal.measurable_ofReal.comp hq_meas
  have hPQ_eq : transferFn P Q γ = ∫⁻ x, b x * (a x)⁻¹ ^ γ ∂volume :=
    transferFn_eq_lintegral_withDensity_ofReal hp_meas hp_eq hq_meas hq_eq γ
  have hQQ_eq : transferFn Q Q (γ / (1 + γ)) = ∫⁻ x, b x * (b x)⁻¹ ^ (γ / (1 + γ)) ∂volume :=
    transferFn_eq_lintegral_withDensity_ofReal hq_meas hq_eq hq_meas hq_eq (γ / (1 + γ))
  have hae_fin : ∀ᵐ x ∂volume, b x * (a x)⁻¹ ^ γ < ⊤ :=
    ae_lt_top (hb_meas.mul (ha_meas.inv.pow_const γ)) (hPQ_eq ▸ hfin.ne)
  let u : ℝ := 1 + γ; let v : ℝ := (1 + γ) / γ
  have huv : u.HolderConjugate v := Real.holderConjugate_iff.mpr ⟨by dsimp [u]; linarith, by
    have hu1 : u - 1 ≠ 0 := by dsimp [u]; linarith
    dsimp [u, v]; field_simp⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ (b x * (a x)⁻¹ ^ γ) ^ (1 / (1 + γ))
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ (a x) ^ (γ / (1 + γ))
  have hf_meas : Measurable f := (hb_meas.mul (ha_meas.inv.pow_const γ)).pow_const (1 / (1 + γ))
  have hg_meas : Measurable g := ha_meas.pow_const (γ / (1 + γ))
  have hae_le : (fun x ↦ b x * (b x)⁻¹ ^ (γ / (1 + γ))) ≤ᵐ[volume] fun x ↦ f x * g x := by
    filter_upwards [hae_fin] with x hx_fin
    rcases (hq_nn x).eq_or_lt with hqx0 | hqx_pos
    · have hbx0 : b x = 0 := by simp [b, ← hqx0]
      simp [hbx0]
    · have hbx_pos : 0 < b x := ENNReal.ofReal_pos.mpr hqx_pos
      have hax_pos : 0 < a x := by
        by_contra! hnot; exact hx_fin.ne (by
          rw [nonpos_iff_eq_zero.mp hnot, ENNReal.inv_zero,
            ENNReal.top_rpow_of_pos hγ_pos, ENNReal.mul_top hbx_pos.ne'])
      have h1g_pos : 0 < 1 + γ := by positivity
      have hlhs : b x * (b x)⁻¹ ^ (γ / (1 + γ)) = b x ^ (1 / (1 + γ)) := by
        rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg]; nth_rw 1 [← ENNReal.rpow_one (b x)]
        rw [← ENNReal.rpow_add _ _ hbx_pos.ne' ENNReal.ofReal_ne_top]
        congr 1; field_simp [h1g_pos.ne']; ring
      have hrhs : f x * g x = b x ^ (1 / (1 + γ)) := by
        dsimp [f, g]; rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.inv_rpow,
          ← ENNReal.rpow_neg, ← ENNReal.rpow_mul, mul_assoc,
          ← ENNReal.rpow_add _ _ hax_pos.ne' ENNReal.ofReal_ne_top,
          show -γ * (1 / (1 + γ)) + γ / (1 + γ) = 0 by field_simp [h1g_pos.ne']; ring,
          ENNReal.rpow_zero, mul_one]
      rw [hlhs, hrhs]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume huv hf_meas.aemeasurable
    hg_meas.aemeasurable
  have hf_int : ∫⁻ x, f x ^ u ∂volume = transferFn P Q γ := by
    rw [hPQ_eq]; exact lintegral_congr fun x ↦ by
      dsimp [f, u]; rw [← ENNReal.rpow_mul, one_div_mul_cancel (by positivity), ENNReal.rpow_one]
  have hg_int : ∫⁻ x, g x ^ v ∂volume = 1 := by
    have hpow : (fun x ↦ g x ^ v) = a := by
      ext x; dsimp [g, v]; rw [← ENNReal.rpow_mul, show (γ / (1 + γ)) * ((1 + γ) / γ) = 1 by
        field_simp [hγ_pos.ne', show 1 + γ ≠ 0 by positivity], ENNReal.rpow_one]
    rw [hpow, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hp_eq, measure_univ]
  rw [hQQ_eq]; refine (lintegral_mono_ae hae_le).trans_lt (hholder.trans_lt ?_)
  rw [hf_int, hg_int, ENNReal.one_rpow, mul_one]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne

/-- Universal inequality relating cross- and self-integrability indices. -/
theorem integrabilityIndex_le_self_div_one_sub {d : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : HasLebesgueDensity d P) (hQ : HasLebesgueDensity d Q)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hle : integrabilityIndex Q Q ≤ ENNReal.ofReal s) :
    integrabilityIndex P Q ≤ ENNReal.ofReal (s / (1 - s)) := by
  rw [integrabilityIndex_def]; refine iSup_le fun γ ↦ iSup_le fun hfin ↦ ?_
  by_contra! hlt; have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hlt_real : s / (1 - s) < (γ : ℝ) := by
    by_contra! hle'; rw [← ENNReal.ofReal_coe_nnreal] at hlt
    exact hlt.not_ge (ENNReal.ofReal_le_ofReal hle')
  have hself_fin := transferFn_self_lt_top_of_transferFn_lt_top hP hQ γ.coe_nonneg hfin
  let γ' : ℝ≥0 := ⟨(γ : ℝ) / (1 + (γ : ℝ)), by positivity⟩
  have hγ'_le : (γ' : ℝ≥0∞) ≤ integrabilityIndex Q Q := by
    rw [integrabilityIndex_def]
    exact le_iSup₂ (f := fun (g : ℝ≥0) (_ : transferFn Q Q (g : ℝ) < ⊤) ↦ (g : ℝ≥0∞)) γ' hself_fin
  have hγ'_le_s : (γ' : ℝ) ≤ s := by
    have h1 := hγ'_le.trans hle; rw [← ENNReal.ofReal_coe_nnreal] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hs0.le).mp h1
  have hcross : (γ : ℝ) ≤ s * (1 + (γ : ℝ)) := (div_le_iff₀ (by positivity)).mp hγ'_le_s
  exact hlt_real.not_ge ((le_div_iff₀ h1s).mpr (by linarith))

/-- Emptiness of fixed-index source-target classes when `γ > s / (1 - s)` (`main.tex:490`). -/
theorem fixedIndicesClass_empty_of_gt (d : ℕ) {γ s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hgt : s / (1 - s) < γ) :
    ¬ ∃ P Q : Measure (EuclideanSpace ℝ (Fin d)),
      HasLebesgueDensity d P ∧ HasLebesgueDensity d Q ∧
      integrabilityIndex P Q = ENNReal.ofReal γ ∧ integrabilityIndex Q Q = ENNReal.ofReal s := by
  rintro ⟨P, Q, hP, hQ, hPQ, hQQ⟩
  have hle := integrabilityIndex_le_self_div_one_sub hP hQ hs0 hs1 hQQ.le; rw [hPQ] at hle
  exact hgt.not_ge ((ENNReal.ofReal_le_ofReal_iff (div_nonneg hs0.le (sub_pos.mpr hs1).le)).mp hle)

/-! ### 6. Section 3.2.2 subcritical wedge boundary and reference line `(M)` (`main.tex:544`) -/

/-- Counterexample refuting `s * log m = r_β * log n` as the subcritical wedge boundary
(`main.tex:544`). -/
theorem counterexample_subcritical_wedge_boundary :
    let rBeta : ℝ := 1 / 2; let s : ℝ := 1; let γ : ℝ := 2; let n : ℝ := 16; let m : ℝ := 8
    rBeta < s ∧ s < γ ∧ rBeta * Real.log n < s * Real.log m ∧
      (n : ℝ) ^ (-min γ rBeta) < (m : ℝ) ^ (-min s rBeta) := by
  intro rBeta s γ n m; refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hn16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hm8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    dsimp [rBeta, s, n, m]; rw [hn16, hm8]; linarith
  · rw [show -min γ rBeta = (-1 / 2 : ℝ) by norm_num,
      show -min s rBeta = (-1 / 2 : ℝ) by norm_num]
    exact Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by norm_num)

/-- Sharp repair for the subcritical wedge boundary in `A(+, +)`. -/
theorem subcritical_wedge_boundary_iff {rBeta γ s n m : ℝ}
    (hr : 0 < rBeta) (hγ : rBeta < γ) (hs : rBeta < s) (hn : 0 < n) (hm : 0 < m) :
    (n ^ (-min γ rBeta) ≤ m ^ (-min s rBeta) ↔ Real.log m ≤ Real.log n) ∧
      (n ^ (-min γ rBeta) = m ^ (-min s rBeta) ↔ Real.log m = Real.log n) := by
  rw [min_eq_right hγ.le, min_eq_right hs.le]; constructor
  · rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hm _),
      Real.log_rpow hn, Real.log_rpow hm]; constructor <;> intro h <;> nlinarith
  · rw [← Real.log_injOn_pos.eq_iff (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hm _),
      Real.log_rpow hn, Real.log_rpow hm]; constructor <;> intro h <;> nlinarith

/-- Counterexample refuting factor balance along `(M): r_β * log m = γ * log n` (`main.tex:544`). -/
theorem counterexample_referenceLineM_not_balanced :
    let s : ℝ := 1 / 3; let rBeta : ℝ := 2 / 3; let γ : ℝ := 1; let n : ℝ := 4; let m : ℝ := 8
    s < rBeta ∧ rBeta < γ ∧ rBeta * Real.log m = γ * Real.log n ∧
      (n : ℝ) ^ (-γ * (rBeta - s) / (γ - s)) ≠ (m : ℝ) ^ (-s * (γ - rBeta) / (γ - s)) := by
  intro s rBeta γ n m; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hm8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · dsimp [rBeta, γ, n, m]; rw [hm8, hn4]; ring
  · intro heq; have hlog_eq := congrArg Real.log heq
    rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog_eq
    dsimp [s, rBeta, γ, n, m] at hlog_eq; rw [hn4, hm8] at hlog_eq; linarith

/-- Sharp repair for the balance condition between the source and target accelerated factors. -/
theorem accel_factors_eq_iff {s rBeta γ n m : ℝ}
    (hs : 0 < s) (hsr : s < rBeta) (hrγ : rBeta < γ) (hn : 1 < n) (hm : 1 < m) :
    n ^ (-γ * (rBeta - s) / (γ - s)) = m ^ (-s * (γ - rBeta) / (γ - s)) ↔
      s * (γ - rBeta) * Real.log m = γ * (rBeta - s) * Real.log n := by
  have hn_pos : 0 < n := zero_lt_one.trans hn; have hm_pos : 0 < m := zero_lt_one.trans hm
  have hgs_ne : γ - s ≠ 0 := by linarith [hs.trans hsr]
  rw [← Real.log_injOn_pos.eq_iff (Real.rpow_pos_of_pos hn_pos _)
    (Real.rpow_pos_of_pos hm_pos _), Real.log_rpow hn_pos, Real.log_rpow hm_pos]; constructor
  · intro h; have hmul := congrArg (fun t ↦ (-(γ - s)) * t) h
    have h1 : (-(γ - s)) * ((-γ * (rBeta - s) / (γ - s)) * Real.log n) =
        γ * (rBeta - s) * Real.log n := by field_simp [hgs_ne]
    have h2 : (-(γ - s)) * ((-s * (γ - rBeta) / (γ - s)) * Real.log m) =
        s * (γ - rBeta) * Real.log m := by field_simp [hgs_ne]
    linarith
  · intro h; rw [show (-γ * (rBeta - s) / (γ - s)) * Real.log n =
        -(γ * (rBeta - s) * Real.log n) / (γ - s) by ring,
      show (-s * (γ - rBeta) / (γ - s)) * Real.log m =
        -(s * (γ - rBeta) * Real.log m) / (γ - s) by ring, h]

/-! ### 7. Section 4.1 Tsallis/Rényi counterexamples and sharp repair (`main.tex:696, 701, 711`) -/

private lemma exp_one_div_exp_three_halves_sq (t : ℝ) :
    ((1 * Real.exp (-1 * t)) / ((3 / 2 : ℝ) * Real.exp (-(3 / 2) * t))) ^ (2 : ℝ) =
      (4 / 9 : ℝ) * Real.exp t := by
  rw [Real.rpow_two, div_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (-1 * t) = -2 * t by ring,
    show ((2 : ℕ) : ℝ) * (-(3 / 2) * t) = -3 * t by ring,
    show 1 ^ 2 * Real.exp (-2 * t) / ((3 / 2 : ℝ) ^ 2 * Real.exp (-3 * t)) =
      (4 / 9 : ℝ) * (Real.exp (-2 * t) / Real.exp (-3 * t)) by ring, ← Real.exp_sub]
  congr 2; ring

/-- Formal counterexamples to the three printed Tsallis/Rényi identities in Section 4.1
(`main.tex:696, 701, 711`). -/
theorem counterexample_tsallis_renyi_identities :
    let Q₁ := expMeasure 1; let P₃ := expMeasure (3 / 2); let α₂ : ℝ := 2; let α₃ : ℝ := 3
    ((α₂ - 1)⁻¹ * (1 - ∫ x, expDensity 1 x ^ α₂ * expDensity 1 x ^ (1 - α₂)) ≠
        (α₂ - 1)⁻¹ * ∫ x, (expDensity 1 x / expDensity 1 x) ^ α₂ ∂Q₁) ∧
      (InformationTheory.renyiDiv (ENNReal.ofReal α₃) Q₁ Q₁ = 0 ∧
        ENNReal.ofReal ((α₃ - 1)⁻¹ * Real.log ((α₃ - 1) * (1 - 0))) ≠ 0) ∧
      (InformationTheory.renyiDiv (ENNReal.ofReal α₂) Q₁ P₃ < ⊤ ∧
        ∫⁻ x, ENNReal.ofReal (expDensity 1 x / expDensity (3 / 2) x) ^ (2 : ℝ) ∂Q₁ = ⊤) := by
  intro Q₁ P₃ α₂ α₃
  have hQ₁_prob := isProbabilityMeasure_expMeasure zero_lt_one
  have hP₃_prob := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 3 / 2)
  let q : ℝ → ℝ := fun t ↦ 1 * Real.exp (-1 * t)
  let p : ℝ → ℝ := fun t ↦ (3 / 2 : ℝ) * Real.exp (-(3 / 2) * t)
  have hQ_eq : Q₁ = volume.withDensity fun y : EuclideanSpace ℝ (Fin 1) ↦
      ENNReal.ofReal (if 0 ≤ y 0 then q (y 0) else 0) := by
    dsimp [Q₁]; rw [expMeasure_def]; simp [expDensity_def, q]
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hfn_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        expDensity 1 x ^ α₂ * expDensity 1 x ^ (1 - α₂)) = expDensity 1 := by
      ext x; by_cases hx : 0 ≤ x 0
      · have hpos : 0 < expDensity 1 x := by
          rw [expDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]; positivity
        rw [← Real.rpow_add hpos, show α₂ + (1 - α₂) = 1 by ring, Real.rpow_one]
      · simp [expDensity_def, hx, α₂]
    have hq_meas : Measurable (expDensity 1) :=
      Measurable.ite (measurableSet_le measurable_const coord0Equiv.measurable)
        (measurable_const.mul (coord0Equiv.measurable.const_mul (-1)).exp) measurable_const
    have hq_nn : ∀ x, 0 ≤ expDensity 1 x := fun x ↦ by rw [expDensity_def]; split_ifs <;> positivity
    have hlint_one : ∫⁻ x, ENNReal.ofReal (expDensity 1 x) ∂volume = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← expMeasure_def]
      exact measure_univ
    have hq_int : Integrable (expDensity 1) volume := ⟨hq_meas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm]; simp_rw [Real.eNorm_of_nonneg (hq_nn _)]
      exact hlint_one ▸ ENNReal.one_lt_top⟩
    have hint_one : ∫ x, expDensity 1 x = 1 :=
      (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hq_nn) zero_le_one).mp (by
        rw [ofReal_integral_eq_lintegral_ofReal hq_int (.of_forall hq_nn), hlint_one,
          ENNReal.ofReal_one])
    have hAe_one : (fun x ↦ (expDensity 1 x / expDensity 1 x) ^ α₂) =ᵐ[Q₁] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hQ_eq ▸ ae_nonneg_coord0_withDensity q] with x hx
      have hpos : 0 < expDensity 1 x := by
        rw [expDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]; positivity
      rw [div_self hpos.ne', Real.one_rpow]
    have hrhs_one : ∫ x, (expDensity 1 x / expDensity 1 x) ^ α₂ ∂Q₁ = 1 := by
      rw [integral_congr_ae hAe_one, integral_const, smul_eq_mul, mul_one]
      simp [MeasureTheory.measureReal_def]
    rw [hfn_eq, hint_one, hrhs_one]; norm_num [α₂]
  · exact InformationTheory.renyiDiv_self (ENNReal.ofReal α₃) Q₁
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    exact (ENNReal.ofReal_pos.mpr (by dsimp [α₃]; norm_num; positivity)).ne'
  · have hhell_eq : InformationTheory.hellingerIntegral 2 Q₁ P₃ = ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((2 / 3 : ℝ) * Real.exp (-(1 / 2) * t)) ∂volume := by
      have h1 := hellingerIntegral_coord0_Ici (p := p) (q := q) (by fun_prop) (by fun_prop)
        (fun t _ ↦ by dsimp [p]; positivity) (fun t _ ↦ by dsimp [q]; positivity)
        (by norm_num : (1 : ℝ) < 2) hP₃_prob hQ₁_prob
      have hPQ_unfold : InformationTheory.hellingerIntegral 2 Q₁ P₃ =
          InformationTheory.hellingerIntegral 2
            (volume.withDensity fun x : EuclideanSpace ℝ (Fin 1) ↦
              ENNReal.ofReal (if 0 ≤ x 0 then q (x 0) else 0))
            (volume.withDensity fun x : EuclideanSpace ℝ (Fin 1) ↦
              ENNReal.ofReal (if 0 ≤ x 0 then p (x 0) else 0)) := by
        dsimp [Q₁, P₃]; rw [expMeasure_def, expMeasure_def]; simp [expDensity_def, p, q]
      rw [hPQ_unfold, h1]; refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      congr 1; dsimp [p, q]; rw [exp_one_div_exp_three_halves_sq, show (3 / 2 : ℝ) *
        Real.exp (-(3 / 2) * t) * ((4 / 9 : ℝ) * Real.exp t) = (2 / 3 : ℝ) *
        (Real.exp (-(3 / 2) * t) * Real.exp t) by ring, ← Real.exp_add]; congr 2; ring
    refine renyiDiv_ofReal_lt_top_of_hellinger_lt_top Q₁ P₃ (by norm_num) ?_
    rw [hhell_eq, ← ofReal_integral_eq_lintegral_ofReal
      ((exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (2 / 3))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  · have hf_meas : Measurable fun t : ℝ ↦ ENNReal.ofReal (q t / p t) ^ (2 : ℝ) :=
      (ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable q).div (by fun_prop))).pow_const 2
    have hcongr : (∫⁻ x : EuclideanSpace ℝ (Fin 1),
        ENNReal.ofReal (expDensity 1 x / expDensity (3 / 2) x) ^ (2 : ℝ) ∂Q₁) =
        ∫⁻ x : EuclideanSpace ℝ (Fin 1),
          ENNReal.ofReal (q (coord0Equiv x) / p (coord0Equiv x)) ^ (2 : ℝ)
          ∂(volume.withDensity fun y ↦ ENNReal.ofReal (if 0 ≤ y 0 then q (y 0) else 0)) := by
      rw [hQ_eq]; refine lintegral_congr_ae ?_
      filter_upwards [ae_nonneg_coord0_withDensity q] with x hx
      simp [expDensity_def, p, q, hx, coord0Equiv_apply]
    rw [hcongr, lintegral_withDensity_coord0_Ioi (by fun_prop) _ hf_meas]
    have hconst : (∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (q t) * ENNReal.ofReal (q t / p t) ^ (2 : ℝ) ∂volume) =
        ∫⁻ _ in Set.Ioi (0 : ℝ), ENNReal.ofReal (4 / 9 : ℝ) ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have hq_pos : 0 < q t := by dsimp [q]; positivity
      have hp_pos : 0 < p t := by dsimp [p]; positivity
      rw [ENNReal.ofReal_rpow_of_pos (div_pos hq_pos hp_pos), ← ENNReal.ofReal_mul hq_pos.le]
      congr 1; dsimp [p, q]; rw [exp_one_div_exp_three_halves_sq, show 1 * Real.exp (-1 * t) *
        ((4 / 9 : ℝ) * Real.exp t) = (4 / 9 : ℝ) * (Real.exp (-1 * t) * Real.exp t) by ring,
        ← Real.exp_add, show -1 * t + t = 0 by ring, Real.exp_zero, mul_one]
    rw [hconst, setLIntegral_const, Real.volume_Ioi]
    exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne'

/-- Sharp $L^{\alpha - 1}(Q)$ finiteness characterization for Rényi divergence (`1 < α`,
`Q ≪ P`). -/
theorem renyiDiv_lt_top_iff_density_ratio_sub_one {d : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : HasLebesgueDensity d P) (hQ : HasLebesgueDensity d Q)
    (hQP : Q ≪ P) {α : ℝ} (hα : 1 < α) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) Q P < ⊤ ↔
      ∫⁻ x, (Q.rnDeriv P x) ^ (α - 1) ∂Q < ⊤ := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  have hα₀ : 0 < α := zero_lt_one.trans hα; have hα_sub : 0 < α - 1 := sub_pos.mpr hα
  have hdecomp : Q.HaveLebesgueDecomposition P :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite Q P
  have hlint_eq : ∫⁻ x, (Q.rnDeriv P x) ^ (α - 1) ∂Q =
      InformationTheory.hellingerIntegral α Q P := by
    rw [InformationTheory.hellingerIntegral_of_one_lt_of_ac hα hQP,
      ← @MeasureTheory.lintegral_rnDeriv_mul _ _ Q P hdecomp hQP _
        ((Measure.measurable_rnDeriv Q P).pow_const (α - 1)).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rcases eq_or_ne (Q.rnDeriv P x) 0 with hx0 | hx0
    · rw [hx0, ENNReal.zero_rpow_of_pos hα_sub, ENNReal.zero_rpow_of_pos hα₀, mul_zero]
    · rcases eq_or_ne (Q.rnDeriv P x) ⊤ with hxtop | hxtop
      · rw [hxtop, ENNReal.top_rpow_of_pos hα_sub, ENNReal.top_rpow_of_pos hα₀, ENNReal.top_mul_top]
      · nth_rw 1 [← ENNReal.rpow_one (Q.rnDeriv P x)]
        rw [← ENNReal.rpow_add _ _ hx0 hxtop, add_sub_cancel]
  rw [hlint_eq]; constructor
  · intro hdiv; by_contra! hnot
    rw [InformationTheory.renyiDiv_ofReal hα₀ hα.ne' Q P, top_le_iff.mp hnot, ENNReal.log_top,
      EReal.coe_mul_top_of_pos (inv_pos.mpr hα_sub)] at hdiv; simp at hdiv
  · exact renyiDiv_ofReal_lt_top_of_hellinger_lt_top Q P hα

/-! ### 8. Unbounded-support density in `ℳ` with `γ*(P, P) = ∞` (`main.tex:689`) -/

/-- Counterexample refuting `γ*(P, P) < 1` for unbounded-support densities in `ℳ` without the
local mass regularity condition (`main.tex:689`). -/
theorem counterexample_unbounded_density_index_top :
    let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.withDensity fun x : EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal
          ((⋃ k : ℕ, Set.Icc (k : ℝ) (k + (1 / 2 : ℝ) ^ (k + 1))).indicator (fun _ ↦ 1) (x 0))
    HasLebesgueDensity 1 P ∧ ¬ Bornology.IsBounded P.support ∧ integrabilityIndex P P = ⊤ := by
  intro P
  let J : ℕ → Set ℝ := fun k ↦ Set.Icc (k : ℝ) (k + (1 / 2 : ℝ) ^ (k + 1))
  let I : Set ℝ := ⋃ k : ℕ, J k; let S : Set (EuclideanSpace ℝ (Fin 1)) := coord0Equiv ⁻¹' I
  let p : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ I.indicator (fun _ ↦ 1) (x 0)
  have hJ_meas : ∀ k, MeasurableSet (J k) := fun _ ↦ measurableSet_Icc
  have hI_meas : MeasurableSet I := MeasurableSet.iUnion hJ_meas
  have hS_meas : MeasurableSet S := hI_meas.preimage coord0Equiv.measurable
  have hp_meas : Measurable p := measurable_const.indicator hI_meas |>.comp coord0Equiv.measurable
  have hhalf_pow : ∀ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / 2 := fun m ↦ by
    rw [pow_succ]; nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := m)]
  have hJ_disj : Pairwise (Function.onFun Disjoint J) := fun j k hjk ↦
    Set.disjoint_left.mpr fun t htj htk ↦ by
      rcases lt_or_gt_of_ne hjk with hlt | hlt
      · have h1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
        linarith [htj.2, htk.1, hhalf_pow j]
      · have h1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        linarith [htk.2, htj.1, hhalf_pow k]
  have hvol_I : volume I = 1 := by
    rw [measure_iUnion hJ_disj hJ_meas]
    have hterm : ∀ k : ℕ, volume (J k) = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := fun k ↦ by
      dsimp [J]; rw [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_pow (by positivity),
        show ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ by simp]
    simp_rw [hterm, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    rw [show (1 - (2⁻¹ : ℝ≥0∞)) = 2⁻¹ by norm_num]; exact ENNReal.mul_inv_cancel (by simp) (by simp)
  have hvol_S : volume S = 1 :=
    (volume_preserving_coord0Equiv.measure_preimage hI_meas.nullMeasurableSet).trans hvol_I
  have hP_restrict : P = volume.restrict S := by
    have hfn : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (p x)) = S.indicator 1 := by
      ext x; by_cases hx : x ∈ S
      · have hx' : x 0 ∈ I := by simpa [S, coord0Equiv_apply] using hx
        simp [p, hx, hx']
      · have hx' : x 0 ∉ I := by simpa [S, coord0Equiv_apply] using hx
        simp [p, hx, hx']
    change volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) = volume.restrict S
    rw [hfn, withDensity_indicator_one hS_meas]
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by rw [hP_restrict, Measure.restrict_apply_univ, hvol_S]⟩
  have hk_supp : ∀ k : ℕ, coord0Equiv.symm (k : ℝ) ∈ P.support := by
    intro k; let x := coord0Equiv.symm (k : ℝ); rw [Measure.mem_support_iff_forall]; intro U hU
    rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ, hsub⟩
    let r : ℝ := min (δ / 2) ((1 / 2 : ℝ) ^ (k + 1))
    have hr_pos : 0 < r := lt_min (half_pos hδ) (by positivity)
    let A : Set (EuclideanSpace ℝ (Fin 1)) := coord0Equiv ⁻¹' Set.Icc (k : ℝ) (k + r)
    have hx0 : x 0 = k := coord0Equiv.apply_symm_apply k
    have hA_sub : A ⊆ Metric.closedBall x r ∩ S := fun y hy ↦ by
      have hy_icc : (k : ℝ) ≤ y 0 ∧ y 0 ≤ k + r := hy
      have hball : y ∈ Metric.closedBall x r := by
        rw [closedBall_coord0_preimage, Set.mem_preimage, coord0Equiv_apply]
        exact ⟨by linarith [hy_icc.1], by linarith [hy_icc.2]⟩
      have hr_le : r ≤ (1 / 2 : ℝ) ^ (k + 1) := min_le_right _ _
      exact ⟨hball, Set.mem_iUnion.mpr ⟨k, ⟨hy_icc.1, hy_icc.2.trans (by linarith)⟩⟩⟩
    have hPA_pos : 0 < P A := by
      rw [hP_restrict, Measure.restrict_apply (measurableSet_Icc.preimage coord0Equiv.measurable),
        Set.inter_eq_left.mpr (hA_sub.trans Set.inter_subset_right),
        volume_preserving_coord0Equiv.measure_preimage measurableSet_Icc.nullMeasurableSet,
        Real.volume_Icc, add_sub_cancel_left]; exact ENNReal.ofReal_pos.mpr hr_pos
    exact hPA_pos.trans_le (measure_mono ((hA_sub.trans Set.inter_subset_left).trans
      ((Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hδ))).trans hsub)))
  have hunb : ¬ Bornology.IsBounded P.support := by
    intro hbd; obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
    obtain ⟨k, hk⟩ := exists_nat_gt R; have hmem := hR (hk_supp k)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hcoord : |(coord0Equiv.symm (k : ℝ)) 0| ≤ ‖coord0Equiv.symm (k : ℝ)‖ :=
      PiLp.norm_apply_le (coord0Equiv.symm (k : ℝ)) 0
    have hx0 : (coord0Equiv.symm (k : ℝ)) 0 = k := coord0Equiv.apply_symm_apply k
    rw [hx0, abs_of_nonneg (Nat.cast_nonneg k)] at hcoord; linarith
  have hind : integrabilityIndex P P = ⊤ := by
    rw [eq_top_iff]; refine le_of_forall_lt fun b hb ↦ ?_
    rcases ENNReal.lt_iff_exists_coe.mp hb with ⟨c, rfl, _⟩
    refine lt_integrabilityIndex_iff.mpr ⟨c + 1, ?_, ENNReal.coe_lt_coe.mpr (lt_add_one c)⟩
    have hP_eq : P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) := rfl
    have hT : transferFn P P ((c + 1 : ℝ≥0) : ℝ) = 1 := by
      rw [transferFn_eq_lintegral_withDensity_ofReal hp_meas hP_eq hp_meas hP_eq]
      have hint : (fun x ↦ ENNReal.ofReal (p x) *
          (ENNReal.ofReal (p x))⁻¹ ^ ((c + 1 : ℝ≥0) : ℝ)) = S.indicator 1 := by
        ext x; by_cases hx : x ∈ S
        · have hx' : x 0 ∈ I := by simpa [S, coord0Equiv_apply] using hx
          simp [p, hx, hx']
        · have hx' : x 0 ∉ I := by simpa [S, coord0Equiv_apply] using hx
          simp [p, hx, hx']
      rw [hint, lintegral_indicator hS_meas]; simpa using hvol_S
    exact hT.symm ▸ ENNReal.one_lt_top
  exact ⟨⟨hP_prob, withDensity_absolutelyContinuous _ _⟩, hunb, hind⟩

end Papers.arxiv_2603_05897
