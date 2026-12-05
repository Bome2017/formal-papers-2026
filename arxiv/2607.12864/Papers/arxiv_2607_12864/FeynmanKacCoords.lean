module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Luiz de Oliveira Madeira, Marcel
   Ortgiese, Sarah Penington, "Can deleterious mutations surf deterministic population waves?",
   arXiv:2607.12864, https://arxiv.org/abs/2607.12864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12864.FeynmanKac
public import Papers.arxiv_2607_12864.WellPosedness

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial Muller's Ratchet: Coordinatewise Feynman–Kac Formula and Positivity of $u_0$

Coordinatewise Feynman–Kac representations for $u_0$ and $u_k$ ($k \ge 1$) of
`continuousMildSolution`, strict positivity $u_0(T, x) > 0$ on $(0, \infty) \times \mathbb{R}$,
initial-condition bounds, and integral-influx comparison bounds (`arXiv:2607.12864`).

## Main declarations

* `feynman_kac_u_zero`, `feynman_kac_u_zero_init`, `feynman_kac_u_pos`: coordinatewise
  Feynman–Kac representations for $u_0$ and $u_k$ ($k \ge 1$).
* `continuousMildSolution_zero_pos`: strict positivity $u_0(T, x) > 0$ on
  $(0, \infty) \times \mathbb{R}$.
* `feynman_kac_mutant_init_le`, `fkInit_le_piHat_mul`, `fkMutantInflux`,
  `fkSource_bounds_of_coord`: initial and source-influx bounds for inductive proportion estimates.
* `integrableOn_netGrowth_fkPot`, `integrable_bdd_exp_netGrowth`: reusable path-integrability
  helpers for the wild-type Feynman–Kac representation.

## Source correspondence

* `main.tex` (`arXiv:2607.12864`):
  * `\label{Paper02_feynman_kac_representation_lemma_each_u_k}`,
    `\label{Paper02_feynman_kac_no_mutations}`, `\label{Paper02_feynman_kac_with_mutations}`,
    `\label{Paper02_remark_difference_between_feynman_kac_representation_u_0_u_k}`,
    `\label{Paper02_feynman_kac_no_mutations_from_begining}`: `feynman_kac_u_zero`,
    `feynman_kac_u_zero_init`, `feynman_kac_u_pos`, `continuousMildSolution_zero_pos`.
  * `\label{Paper02_first_step_control_proportion_density_one_mutation_PTW}`,
    `\label{Paper02_intermediate_step_upper_bound_prevalence_mutations_iii}`:
    `feynman_kac_mutant_init_le`, `fkInit_le_piHat_mul`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_12864

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology lp Polynomial

private abbrev fkPot (m : ℝ) (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (f : ℝ → ℓ¹(ℕ, ℝ)) (k : ℕ) (t x : ℝ) : ℝ :=
  s k * (1 - μ) * qPos.eval ‖continuousMildSolution m s qPos qNeg μ f t x‖ -
    qNeg.eval ‖continuousMildSolution m s qPos qNeg μ f t x‖

private def fkSrc (m : ℝ) (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (f : ℝ → ℓ¹(ℕ, ℝ)) (k : ℕ) (t x : ℝ) : ℝ :=
  if 1 ≤ k then s (k - 1) * μ * continuousMildSolution m s qPos qNeg μ f t x (k - 1) *
    qPos.eval ‖continuousMildSolution m s qPos qNeg μ f t x‖ else 0

private lemma contOn_fk {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) (k : ℕ) :
    ContinuousOn (Function.uncurry (fkPot m s qPos qNeg μ f k)) (Ioi (0 : ℝ) ×ˢ univ) ∧
      ContinuousOn (Function.uncurry (fkSrc m s qPos qNeg μ f k)) (Ioi (0 : ℝ) ×ˢ univ) := by
  have hc := (continuousMildSolution_contDiff_norm hm hs hq hμ hf).continuousOn
  have hqp := qPos.continuous.comp_continuousOn hc
  refine ⟨(continuousOn_const.mul hqp).sub (qNeg.continuous.comp_continuousOn hc), ?_⟩
  by_cases hk : 1 ≤ k
  · exact ((continuousOn_const (c := s (k - 1) * μ).mul
      (continuousMildSolution_contDiff_coord hm hs hq hμ hf (k - 1)).continuousOn).mul hqp).congr
      fun ⟨_, _⟩ _ ↦ by simp [fkSrc, hk]
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun ⟨_, _⟩ _ ↦ by simp [fkSrc, hk]

private lemma bdd_fk {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) (k : ℕ)
    {T : ℝ} (hT : 0 < T) :
    ∃ M ≥ 0, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ,
      |fkPot m s qPos qNeg μ f k t x| ≤ M ∧ |fkSrc m s qPos qNeg μ f k t x| ≤ M := by
  obtain ⟨M₀, hM₀, hu_bdd⟩ := continuousMildSolution_norm_bdd_on_Ioc hm hs hq hμ hf hT
  obtain ⟨Bp, hBp⟩ := (isCompact_Icc (a := 0) (b := M₀)).exists_bound_of_continuousOn
    qPos.continuous.continuousOn
  obtain ⟨Bn, hBn⟩ := (isCompact_Icc (a := 0) (b := M₀)).exists_bound_of_continuousOn
    qNeg.continuous.continuousOn
  let Mp := max Bp 0; let Mn := max Bn 0; let M := Mp + Mn + M₀ * Mp
  have hMp_nn : 0 ≤ Mp := le_max_right _ _
  have hMn_nn : 0 ≤ Mn := le_max_right _ _
  refine ⟨M, by dsimp [M]; positivity, fun t ht x ↦ ?_⟩
  let u := continuousMildSolution m s qPos qNeg μ f t x; have hu_le := hu_bdd t ht x
  have hqp : |qPos.eval ‖u‖| ≤ Mp :=
    (Real.norm_eq_abs _ ▸ hBp ‖u‖ ⟨norm_nonneg u, hu_le⟩).trans (le_max_left _ _)
  have hqn : |qNeg.eval ‖u‖| ≤ Mn :=
    (Real.norm_eq_abs _ ▸ hBn ‖u‖ ⟨norm_nonneg u, hu_le⟩).trans (le_max_left _ _)
  have h1m : |1 - μ| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hμ.2)]; linarith [hμ.1]
  have hμa : |μ| ≤ 1 := by rw [abs_of_nonneg hμ.1]; exact hμ.2
  refine ⟨?_, ?_⟩
  · have h1 : |s k * (1 - μ) * qPos.eval ‖u‖| ≤ Mp := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul (hs.abs_le_one k) h1m (abs_nonneg _) zero_le_one) hqp
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hM₀Mp : 0 ≤ M₀ * Mp := mul_nonneg hM₀ hMp_nn
    exact (abs_sub _ _).trans ((add_le_add h1 hqn).trans (by dsimp [M]; linarith))
  · dsimp [fkSrc]; split_ifs with hk
    · have hprev : |u (k - 1)| ≤ M₀ := (abs_apply_le_norm_lp_one u (k - 1)).trans hu_le
      rw [abs_mul, abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul (mul_le_mul (hs.abs_le_one _) hμa (abs_nonneg _) zero_le_one)
        hprev (abs_nonneg _) (by positivity)) hqp (abs_nonneg _) (by positivity)).trans
        (by dsimp [M]; linarith)
    · rw [abs_zero]; dsimp [M]; positivity

private lemma meas_bc_prod :
    Measurable (fun p : ℝ × C(ℝ≥0, ℝ) ↦ brownianCoord p.1 p.2) :=
  (continuous_eval.comp (continuous_snd.prodMk
    (continuous_real_toNNReal.comp continuous_fst))).measurable

private lemma meas_exp_fkPot {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) (k : ℕ)
    {T t : ℝ} (htT : t ≤ T) :
    Measurable (fun ω : C(ℝ≥0, ℝ) ↦ exp (∫ τ in Icc (0 : ℝ) t,
      fkPot m s qPos qNeg μ f k (T - τ) (brownianCoord τ ω))) := by
  let U : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ
  have hG_m := measurable_indicator_of_continuousOn_isOpen (isOpen_Ioi.prod isOpen_univ)
    (contOn_fk hm hs hq hμ hf k).1
  let FG : C(ℝ≥0, ℝ) → ℝ → ℝ := fun ω τ ↦
    U.indicator (Function.uncurry (fkPot m s qPos qNeg μ f k)) (T - τ, brownianCoord τ ω)
  have hFG_m : Measurable (Function.uncurry FG) := hG_m.comp ((measurable_const.sub
    measurable_snd).prodMk (meas_bc_prod.comp (measurable_snd.prodMk measurable_fst)))
  have heq : (fun ω : C(ℝ≥0, ℝ) ↦ exp (∫ τ in Icc (0 : ℝ) t,
      fkPot m s qPos qNeg μ f k (T - τ) (brownianCoord τ ω))) =
      fun ω ↦ exp (∫ τ in Icc (0 : ℝ) t, FG ω τ) := by
    ext ω; congr 1; rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
    exact setIntegral_congr_fun measurableSet_Ico fun τ hτ ↦ by
      dsimp [FG]
      rw [indicator_of_mem (⟨mem_Ioi.mpr (sub_pos.mpr (hτ.2.trans_le htT)), trivial⟩ : _ ∈ U)]
      rfl
  exact heq ▸ (measurable_setIntegral_Icc measurable_const measurable_const hFG_m).exp

private lemma abs_setInt_fkPot_le {m s qPos qNeg μ f} (k : ℕ) {T t M : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (hM_nn : 0 ≤ M)
    (hM : ∀ S ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, |fkPot m s qPos qNeg μ f k S x| ≤ M)
    (ω : C(ℝ≥0, ℝ)) :
    |∫ τ in Icc (0 : ℝ) t, fkPot m s qPos qNeg μ f k (T - τ) (brownianCoord τ ω)| ≤ M * T := by
  rw [← Measure.restrict_congr_set Ico_ae_eq_Icc, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := M) measure_Ico_lt_top fun τ hτ ↦ by
    rw [Real.norm_eq_abs]
    exact hM (T - τ) ⟨sub_pos.mpr (hτ.2.trans_le ht.2), sub_le_self T hτ.1⟩ _).trans ?_
  rw [Real.volume_real_Ico_of_le ht.1, sub_zero]; exact mul_le_mul_of_nonneg_left ht.2 hM_nn

private lemma integrable_bdd_exp_fkPot {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) (k : ℕ)
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Ico (0 : ℝ) T) (x : ℝ)
    {g : ℝ → ℝ} (hg_c : Continuous g) {C : ℝ} (hC : 0 ≤ C) (hg_bdd : ∀ y, |g y| ≤ C) :
    Integrable (fun ω : C(ℝ≥0, ℝ) ↦ g (brownianCoord t ω) * exp (∫ τ in Icc (0 : ℝ) t,
      fkPot m s qPos qNeg μ f k (T - τ) (brownianCoord τ ω))) (brownianMeasure m x) := by
  obtain ⟨M, hM_nn, hM⟩ := bdd_fk hm hs hq hμ hf k hT
  have hm_bt : Measurable (brownianCoord t) :=
    meas_bc_prod.comp (measurable_const.prodMk measurable_id)
  refine (integrable_const (C * exp (M * T))).mono'
    ((hg_c.measurable.comp hm_bt).mul
      (meas_exp_fkPot hm hs hq hμ hf k ht.2.le)).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul (hg_bdd _) (exp_le_exp.mpr ((le_abs_self _).trans
    (abs_setInt_fkPot_le k ⟨ht.1, ht.2.le⟩ hM_nn (fun S hS y ↦ (hM S hS y).1) ω)))
    (exp_pos _).le hC

private lemma integrable_fkInit {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) (j k : ℕ)
    {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    Integrable (fun ω : C(ℝ≥0, ℝ) ↦ f (brownianCoord T ω) j * exp (∫ t in Icc (0 : ℝ) T,
      fkPot m s qPos qNeg μ f k (T - t) (brownianCoord t ω))) (brownianMeasure m x) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · refine (integrable_const (f x j)).congr ((brownianCoord_zero_ae m x).mono fun ω hω ↦ ?_)
    change f x j = f (brownianCoord 0 ω) j * exp (∫ t in Icc (0 : ℝ) 0, _)
    rw [hω, Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul,
      integral_zero_measure, exp_zero, mul_one]
  · obtain ⟨M, hM_nn, hM⟩ := bdd_fk hm hs hq hμ hf k hT_pos
    have hqmp := quasiMeasurePreserving_brownianCoord hm hT_pos x
    have hfj : AEStronglyMeasurable (fun y : ℝ ↦ f y j) volume :=
      ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 j).continuous.comp_stronglyMeasurable
        hf.stronglyMeasurable).aestronglyMeasurable
    refine (integrable_const ((eLpNorm f ⊤ volume).toReal * exp (M * T))).mono'
      ((hfj.comp_quasiMeasurePreserving hqmp).mul
        (meas_exp_fkPot hm hs hq hμ hf k le_rfl).aestronglyMeasurable)
      ((hqmp.ae ((ae_norm_le_eLpNorm_toReal hf.memLp_top).mono fun y hy ↦
        (abs_apply_le_norm_lp_one (f y) j).trans hy)).mono fun ω hω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul hω (exp_le_exp.mpr ((le_abs_self _).trans (abs_setInt_fkPot_le k
      ⟨hT_pos.le, le_rfl⟩ hM_nn (fun S hS y ↦ (hM S hS y).1) ω))) (exp_pos _).le
      ENNReal.toReal_nonneg

private lemma integrable_fkSrcProd {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) (k : ℕ)
    {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    Integrable (Function.uncurry fun (t : ℝ) (ω : C(ℝ≥0, ℝ)) ↦
      fkSrc m s qPos qNeg μ f k (T - t) (brownianCoord t ω) *
        exp (∫ τ in Icc (0 : ℝ) t, fkPot m s qPos qNeg μ f k (T - τ) (brownianCoord τ ω)))
      ((volume.restrict (Icc (0 : ℝ) T)).prod (brownianMeasure m x)) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp [Measure.zero_prod]
  · obtain ⟨M, hM_nn, hM⟩ := bdd_fk hm hs hq hμ hf k hT_pos
    obtain ⟨hG_c, hH_c⟩ := contOn_fk hm hs hq hμ hf k
    let U : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ
    have hG_m := measurable_indicator_of_continuousOn_isOpen (isOpen_Ioi.prod isOpen_univ) hG_c
    have hH_m := measurable_indicator_of_continuousOn_isOpen (isOpen_Ioi.prod isOpen_univ) hH_c
    let FG : (ℝ × C(ℝ≥0, ℝ)) → ℝ → ℝ := fun p τ ↦
      U.indicator (Function.uncurry (fkPot m s qPos qNeg μ f k)) (T - τ, brownianCoord τ p.2)
    let surr : ℝ × C(ℝ≥0, ℝ) → ℝ := fun p ↦ U.indicator (Function.uncurry
      (fkSrc m s qPos qNeg μ f k)) (T - p.1, brownianCoord p.1 p.2) *
      exp (∫ τ in Icc (0 : ℝ) p.1, FG p τ)
    have hFG_m : Measurable (Function.uncurry FG) := hG_m.comp ((measurable_const.sub
      measurable_snd).prodMk (meas_bc_prod.comp (measurable_snd.prodMk measurable_fst.snd)))
    have hsurr_m : Measurable surr :=
      (hH_m.comp ((measurable_const.sub measurable_fst).prodMk meas_bc_prod)).mul
        (measurable_setIntegral_Icc measurable_const measurable_fst hFG_m).exp
    have : Fact (volume (Icc (0 : ℝ) T) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    have : IsFiniteMeasure ((volume.restrict (Icc (0 : ℝ) T)).prod (brownianMeasure m x)) :=
      inferInstance
    have hae_Ico : ∀ᵐ p : ℝ × C(ℝ≥0, ℝ)
        ∂((volume.restrict (Icc (0 : ℝ) T)).prod (brownianMeasure m x)), p.1 ∈ Ico (0 : ℝ) T := by
      rw [← Measure.restrict_congr_set Ico_ae_eq_Icc,
        ← Measure.restrict_univ (μ := brownianMeasure m x), Measure.prod_restrict]
      exact (ae_restrict_mem (measurableSet_Ico.prod .univ)).mono fun _ hp ↦ hp.1
    refine (integrable_const (M * exp (M * T))).mono'
      (hsurr_m.aestronglyMeasurable.congr (hae_Ico.mono fun p hp ↦ ?_))
      (hae_Ico.mono fun ⟨t, ω⟩ hp ↦ ?_)
    · dsimp [surr]
      rw [indicator_of_mem (⟨mem_Ioi.mpr (sub_pos.mpr hp.2), trivial⟩ : _ ∈ U),
        Function.uncurry_apply_pair]
      congr 2; exact setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ by
        dsimp [FG]; rw [indicator_of_mem
          (⟨mem_Ioi.mpr (sub_pos.mpr (hτ.2.trans_lt hp.2)), trivial⟩ : _ ∈ U)]; rfl
    · rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul (hM (T - t) ⟨sub_pos.mpr hp.2, sub_le_self T hp.1⟩ _).2
        (exp_le_exp.mpr ((le_abs_self _).trans (abs_setInt_fkPot_le k ⟨hp.1, hp.2.le⟩
          hM_nn (fun S hS y ↦ (hM S hS y).1) ω))) (exp_pos _).le hM_nn

private lemma feynman_kac_coord {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) (k : ℕ)
    {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc (0 : ℝ) T) (x : ℝ) :
    continuousMildSolution m s qPos qNeg μ f T x k =
      ∫ ω, (continuousMildSolution m s qPos qNeg μ f (T - t) (brownianCoord t ω) k *
          exp (∫ τ in Icc (0 : ℝ) t, fkPot m s qPos qNeg μ f k (T - τ) (brownianCoord τ ω)) +
        ∫ τ in Icc (0 : ℝ) t, fkSrc m s qPos qNeg μ f k (T - τ) (brownianCoord τ ω) *
          exp (∫ θ in Icc (0 : ℝ) τ, fkPot m s qPos qNeg μ f k (T - θ) (brownianCoord θ ω)))
        ∂brownianMeasure m x := by
  obtain ⟨hG_c, hH_c⟩ := contOn_fk hm hs hq hμ hf k; obtain ⟨N, hN, hc⟩ := hf.ae_continuous
  have hfk_m : AEStronglyMeasurable (fun y : ℝ ↦ f y k) volume :=
    ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).continuous.comp_stronglyMeasurable
      hf.stronglyMeasurable).aestronglyMeasurable
  refine feynman_kac_formula hm hG_c hH_c
    (fun S hS ↦ by obtain ⟨M, _, hM⟩ := bdd_fk hm hs hq hμ hf k hS; exact ⟨M, hM⟩)
    (memLp_top_of_bound hfk_m (eLpNorm f ⊤ volume).toReal
      ((ae_norm_le_eLpNorm_toReal hf.memLp_top).mono fun y hy ↦ by
        rw [Real.norm_eq_abs]; exact (abs_apply_le_norm_lp_one (f y) k).trans hy))
    ⟨N, hN, fun y hy ↦ (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).continuous.continuousAt.comp (hc y hy)⟩
    (continuousMildSolution_contDiff_coord hm hs hq hμ hf k)
    (fun S hS ↦ by
      obtain ⟨M, _, hM⟩ := continuousMildSolution_norm_bdd_on_Ioc hm hs hq hμ hf hS
      exact ⟨M, fun τ hτ y ↦ (abs_apply_le_norm_lp_one _ k).trans (hM τ hτ y)⟩) (fun τ hτ y ↦ ?_)
    (funext fun y ↦ congrArg (· k) (continuousMildSolution_zero hm hs hq hμ hf y))
    (fun y hy ↦ continuousMildSolution_tendsto_init_coord hm hs hq hμ hf hy) hT ht x
  rw [continuousMildSolution_pde_coord hm hs hq hμ hf k hτ y, reactionTerm_apply hs,
    reactionTermCoord_def]
  dsimp only [fkPot, fkSrc]; split_ifs <;> ring

/-- Feynman–Kac representation over any intermediate horizon $t \in [0, T]$ for $u_0(T, x)$. -/
theorem feynman_kac_u_zero {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc (0 : ℝ) T) (x : ℝ) :
    continuousMildSolution m s qPos qNeg μ f T x 0 =
      ∫ ω, continuousMildSolution m s qPos qNeg μ f (T - t) (brownianCoord t ω) 0 *
        exp (∫ τ in Icc (0 : ℝ) t,
          ((1 - μ) * qPos.eval ‖continuousMildSolution m s qPos qNeg μ f (T - τ)
              (brownianCoord τ ω)‖ -
            qNeg.eval ‖continuousMildSolution m s qPos qNeg μ f (T - τ) (brownianCoord τ ω)‖))
        ∂brownianMeasure m x := by
  rw [feynman_kac_coord hm hs hq hμ hf 0 hT ht x]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [fkPot, fkSrc, hs.zero_eq])

/-- Full-horizon Feynman–Kac representation from $t = 0$ to $T$ for $u_0(T, x)$. -/
theorem feynman_kac_u_zero_init {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    continuousMildSolution m s qPos qNeg μ f T x 0 =
      ∫ ω, f (brownianCoord T ω) 0 *
        exp (∫ τ in Icc (0 : ℝ) T,
          ((1 - μ) * qPos.eval ‖continuousMildSolution m s qPos qNeg μ f (T - τ)
              (brownianCoord τ ω)‖ -
            qNeg.eval ‖continuousMildSolution m s qPos qNeg μ f (T - τ) (brownianCoord τ ω)‖))
        ∂brownianMeasure m x := by
  rw [feynman_kac_u_zero hm hs hq hμ hf hT ⟨hT, le_rfl⟩ x]
  refine integral_congr_ae (.of_forall fun _ ↦ congrArg₂ (· * ·) ?_ rfl)
  rw [sub_self, continuousMildSolution_zero hm hs hq hμ hf]

/-- Full-horizon Feynman–Kac representation for the $k$-th mutant subpopulation $u_k(T, x)$. -/
theorem feynman_kac_u_pos {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    continuousMildSolution m s qPos qNeg μ f T x k =
      (∫ ω, f (brownianCoord T ω) k *
        exp (∫ t in Icc (0 : ℝ) T,
          (s k * (1 - μ) *
              qPos.eval ‖continuousMildSolution m s qPos qNeg μ f (T - t) (brownianCoord t ω)‖ -
            qNeg.eval ‖continuousMildSolution m s qPos qNeg μ f (T - t) (brownianCoord t ω)‖))
        ∂brownianMeasure m x) +
      ∫ ω, (∫ t in Icc (0 : ℝ) T,
        (s (k - 1) * μ *
            continuousMildSolution m s qPos qNeg μ f (T - t) (brownianCoord t ω) (k - 1) *
            qPos.eval ‖continuousMildSolution m s qPos qNeg μ f (T - t) (brownianCoord t ω)‖) *
          exp (∫ τ in Icc (0 : ℝ) t,
            (s k * (1 - μ) *
                qPos.eval ‖continuousMildSolution m s qPos qNeg μ f (T - τ)
                  (brownianCoord τ ω)‖ -
              qNeg.eval ‖continuousMildSolution m s qPos qNeg μ f (T - τ) (brownianCoord τ ω)‖)))
        ∂brownianMeasure m x := by
  have hint2 : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ ∫ t in Icc (0 : ℝ) T,
      fkSrc m s qPos qNeg μ f k (T - t) (brownianCoord t ω) *
        exp (∫ τ in Icc (0 : ℝ) t, fkPot m s qPos qNeg μ f k (T - τ) (brownianCoord τ ω)))
      (brownianMeasure m x) :=
    (integrable_fkSrcProd hm hs hq hμ hf k hT x).integral_prod_right.congr (.of_forall fun _ ↦ rfl)
  refine (feynman_kac_coord hm hs hq hμ hf k hT ⟨hT, le_rfl⟩ x).trans ?_
  refine (integral_congr_ae (g := fun ω : C(ℝ≥0, ℝ) ↦
      f (brownianCoord T ω) k * exp (∫ t in Icc (0 : ℝ) T,
          fkPot m s qPos qNeg μ f k (T - t) (brownianCoord t ω)) +
        ∫ t in Icc (0 : ℝ) T, fkSrc m s qPos qNeg μ f k (T - t) (brownianCoord t ω) *
          exp (∫ τ in Icc (0 : ℝ) t, fkPot m s qPos qNeg μ f k (T - τ) (brownianCoord τ ω)))
    (.of_forall fun _ ↦ congrArg₂ (· + ·) (congrArg₂ (· * ·) ?_ rfl) rfl)).trans ?_
  · rw [sub_self, continuousMildSolution_zero hm hs hq hμ hf]
  · refine (integral_add (integrable_fkInit hm hs hq hμ hf k k hT x) hint2).trans
      (congrArg₂ (· + ·) rfl (integral_congr_ae (.of_forall fun _ ↦
        setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ congrArg₂ (· * ·) ?_ rfl)))
    dsimp only [fkSrc]; exact ite_eq_left_iff.mpr (absurd hk)

private lemma integrableOn_fkPot_path {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) (k : ℕ)
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc (0 : ℝ) T) (ω : C(ℝ≥0, ℝ)) :
    IntegrableOn (fun τ ↦ fkPot m s qPos qNeg μ f k (T - τ) (brownianCoord τ ω))
      (Icc (0 : ℝ) t) volume := by
  obtain ⟨M, _, hM⟩ := bdd_fk hm hs hq hμ hf k hT
  have hcomp : ContinuousOn (Function.uncurry (fkPot m s qPos qNeg μ f k) ∘
      fun τ : ℝ ↦ (T - τ, ω τ.toNNReal)) (Ico (0 : ℝ) t) :=
    (contOn_fk hm hs hq hμ hf k).1.comp (by fun_prop)
      fun τ hτ ↦ ⟨mem_Ioi.mpr (sub_pos.mpr (hτ.2.trans_le ht.2)), trivial⟩
  have hIco : IntegrableOn (fun τ ↦ fkPot m s qPos qNeg μ f k (T - τ) (brownianCoord τ ω))
      (Ico (0 : ℝ) t) volume :=
    (integrableOn_const (C := M) measure_Ico_lt_top.ne).mono'
      ((hcomp.congr fun _ _ ↦ rfl).aestronglyMeasurable measurableSet_Ico)
      ((ae_restrict_mem measurableSet_Ico).mono fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        exact (hM (T - τ) ⟨sub_pos.mpr (hτ.2.trans_le ht.2), sub_le_self T hτ.1⟩ _).1)
  exact hIco.congr_set_ae Ico_ae_eq_Icc.symm

/-- Pathwise integrability of the net growth potential along `[0, t]` (`0 ≤ t ≤ T`) for $u_0$. -/
theorem integrableOn_netGrowth_fkPot {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc (0 : ℝ) T) (ω : C(ℝ≥0, ℝ)) :
    IntegrableOn (fun τ ↦ netGrowthRate qPos qNeg μ
      ‖continuousMildSolution m s qPos qNeg μ f (T - τ) (brownianCoord τ ω)‖)
      (Icc (0 : ℝ) t) volume := by
  refine (integrableOn_fkPot_path hm hs hq hμ hf 0 hT ht ω).congr_fun
    (fun τ _ ↦ by dsimp only [fkPot]; rw [hs.zero_eq, one_mul, netGrowthRate_apply])
    measurableSet_Icc

/-- Integrability of a bounded function of `brownianCoord t ω` weighted by the $u_0$ Feynman–Kac
exponential factor on `[0, t]` (`t ∈ [0, T)`). -/
theorem integrable_bdd_exp_netGrowth {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Ico (0 : ℝ) T) (x : ℝ)
    {g : ℝ → ℝ} (hg_c : Continuous g) {C : ℝ} (hC : 0 ≤ C) (hg_bdd : ∀ y, |g y| ≤ C) :
    Integrable (fun ω : C(ℝ≥0, ℝ) ↦ g (brownianCoord t ω) * exp (∫ τ in Icc (0 : ℝ) t,
      netGrowthRate qPos qNeg μ
        ‖continuousMildSolution m s qPos qNeg μ f (T - τ) (brownianCoord τ ω)‖))
      (brownianMeasure m x) := by
  refine (integrable_bdd_exp_fkPot hm hs hq hμ hf 0 hT ht x hg_c hC hg_bdd).congr
    (.of_forall fun ω ↦ congrArg (g (brownianCoord t ω) * exp ·)
      (setIntegral_congr_fun measurableSet_Icc fun τ _ ↦ by
        dsimp only [fkPot]; rw [hs.zero_eq, one_mul, netGrowthRate_apply]))

private lemma exp_fkPot_bounds {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) {f : ℝ → ℓ¹(ℕ, ℝ)}
    (hf : IsControlledInitialProfile f) (k : ℕ) {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc (0 : ℝ) T)
    (ω : C(ℝ≥0, ℝ)) :
    exp (-t * (birthMax qPos * (1 - s k) * (1 - μ))) *
        exp (∫ τ in Icc (0 : ℝ) t, fkPot m s qPos qNeg μ f 0 (T - τ) (brownianCoord τ ω)) ≤
      exp (∫ τ in Icc (0 : ℝ) t, fkPot m s qPos qNeg μ f k (T - τ) (brownianCoord τ ω)) ∧
    exp (∫ τ in Icc (0 : ℝ) t, fkPot m s qPos qNeg μ f k (T - τ) (brownianCoord τ ω)) ≤
      exp (-t * (birthMin qPos * (1 - s k) * (1 - μ))) *
        exp (∫ τ in Icc (0 : ℝ) t, fkPot m s qPos qNeg μ f 0 (T - τ) (brownianCoord τ ω)) := by
  have hs := hmono.fitness; have hμ : μ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmono.mu_mem
  let aMax := birthMax qPos * (1 - s k) * (1 - μ); let aMin := birthMin qPos * (1 - s k) * (1 - μ)
  have hint0 := integrableOn_fkPot_path hm hs hmono.poly hμ hf.initial 0 hT ht ω
  have hintk := integrableOn_fkPot_path hm hs hmono.poly hμ hf.initial k hT ht ω
  have hc_max : IntegrableOn (fun _ : ℝ ↦ aMax) (Icc (0 : ℝ) t) volume :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hc_min : IntegrableOn (fun _ : ℝ ↦ aMin) (Icc (0 : ℝ) t) volume :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hae : ∀ᵐ τ : ℝ ∂volume.restrict (Icc (0 : ℝ) t),
      fkPot m s qPos qNeg μ f 0 (T - τ) (brownianCoord τ ω) - aMax ≤
        fkPot m s qPos qNeg μ f k (T - τ) (brownianCoord τ ω) ∧
      fkPot m s qPos qNeg μ f k (T - τ) (brownianCoord τ ω) ≤
        fkPot m s qPos qNeg μ f 0 (T - τ) (brownianCoord τ ω) - aMin := by
    rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
    refine (ae_restrict_mem measurableSet_Ico).mono fun τ hτ ↦ ?_
    have hmem : ‖continuousMildSolution m s qPos qNeg μ f (T - τ) (brownianCoord τ ω)‖ ∈
        Icc (0 : ℝ) 1 := ⟨norm_nonneg _,
      continuousMildSolution_norm_le_one hm hmono hf (sub_pos.mpr (hτ.2.trans_le ht.2)) _⟩
    have hc_nn := mul_nonneg (sub_nonneg.mpr (hs.le_one k)) (sub_nonneg.mpr hμ.2)
    have hm1 := mul_le_mul_of_nonneg_right (eval_le_birthMax qPos hmem) hc_nn
    have hm2 := mul_le_mul_of_nonneg_right (birthMin_le_eval qPos hmem) hc_nn
    dsimp only [fkPot, aMax, aMin]; rw [hs.zero_eq]; exact ⟨by linarith, by linarith⟩
  have hi1 := integral_mono_ae (hint0.sub hc_max) hintk (hae.mono fun _ h ↦ h.1)
  have hi2 := integral_mono_ae hintk (hint0.sub hc_min) (hae.mono fun _ h ↦ h.2)
  simp only [Pi.sub_apply] at hi1 hi2
  rw [integral_sub hint0 hc_max, setIntegral_const, Real.volume_real_Icc_of_le ht.1, sub_zero,
    smul_eq_mul] at hi1
  rw [integral_sub hint0 hc_min, setIntegral_const, Real.volume_real_Icc_of_le ht.1, sub_zero,
    smul_eq_mul] at hi2
  rw [← exp_add, ← exp_add]; exact ⟨exp_le_exp.mpr (by linarith), exp_le_exp.mpr (by linarith)⟩

/-- Strict positivity $u_0(T, x) > 0$ everywhere on $(0, \infty) \times \mathbb{R}$. -/
theorem continuousMildSolution_zero_pos {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    0 < continuousMildSolution m s qPos qNeg μ f T x 0 := by
  have hs := hmono.fitness; have hq := hmono.poly
  have hμ : μ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmono.mu_mem
  have hfi := hf.initial; let hmin := netGrowthMin qPos qNeg μ
  have hf0_meas : AEStronglyMeasurable (fun y : ℝ ↦ f y 0) volume :=
    ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0).continuous.comp_stronglyMeasurable
      hfi.stronglyMeasurable).aestronglyMeasurable
  have hf0_bdd : ∀ᵐ y : ℝ ∂volume, |f y 0| ≤ (eLpNorm f ⊤ volume).toReal :=
    (ae_norm_le_eLpNorm_toReal hfi.memLp_top).mono fun y hy ↦
      (abs_apply_le_norm_lp_one (f y) 0).trans hy
  have hqmp := quasiMeasurePreserving_brownianCoord hm hT x
  have hint_f0 : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ f (brownianCoord T ω) 0)
      (brownianMeasure m x) :=
    (integrable_const (eLpNorm f ⊤ volume).toReal).mono'
      (hf0_meas.comp_quasiMeasurePreserving hqmp)
      ((hqmp.ae hf0_bdd).mono fun _ hω ↦ by rwa [Real.norm_eq_abs])
  have hpath_ge (ω : C(ℝ≥0, ℝ)) : exp (T * hmin) * f (brownianCoord T ω) 0 ≤
      f (brownianCoord T ω) 0 * exp (∫ τ in Icc (0 : ℝ) T,
        fkPot m s qPos qNeg μ f 0 (T - τ) (brownianCoord τ ω)) := by
    have hae_ge : ∀ᵐ τ : ℝ ∂volume.restrict (Icc (0 : ℝ) T),
        hmin ≤ fkPot m s qPos qNeg μ f 0 (T - τ) (brownianCoord τ ω) := by
      rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
      refine (ae_restrict_mem measurableSet_Ico).mono fun τ hτ ↦ ?_
      have hu_mem : ‖continuousMildSolution m s qPos qNeg μ f (T - τ) (brownianCoord τ ω)‖ ∈
          Icc (0 : ℝ) 1 :=
        ⟨norm_nonneg _, continuousMildSolution_norm_le_one hm hmono hf (sub_pos.mpr hτ.2) _⟩
      dsimp [hmin, fkPot]; rw [hs.zero_eq, one_mul, netGrowthMin_def]
      have hc_ng : Continuous (netGrowthRate qPos qNeg μ) := by
        rw [funext (netGrowthRate_def qPos qNeg μ)]
        exact (continuous_const.mul qPos.continuous).sub qNeg.continuous
      exact csInf_le (isCompact_Icc.image hc_ng).bddBelow ⟨_, hu_mem, rfl⟩
    have hint_ge := integral_mono_ae (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      (integrableOn_fkPot_path hm hs hq hμ hfi 0 hT ⟨hT.le, le_rfl⟩ ω) hae_ge
    rw [setIntegral_const, Real.volume_real_Icc_of_le hT.le, sub_zero, smul_eq_mul] at hint_ge
    rw [mul_comm (exp (T * hmin))]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hint_ge) (hfi.nonneg _ 0)
  have hu_ge : exp (T * hmin) * (∫ y : ℝ, gaussianKernel m T (x - y) * f y 0) ≤
      continuousMildSolution m s qPos qNeg μ f T x 0 := by
    have hfk0 : continuousMildSolution m s qPos qNeg μ f T x 0 = ∫ ω, f (brownianCoord T ω) 0 *
        exp (∫ τ in Icc (0 : ℝ) T, fkPot m s qPos qNeg μ f 0 (T - τ) (brownianCoord τ ω))
        ∂brownianMeasure m x := (feynman_kac_u_zero_init hm hs hq hμ hfi hT.le x).trans
      (integral_congr_ae (.of_forall fun _ ↦ by simp [fkPot, hs.zero_eq]))
    rw [hfk0, ← heatSemigroupReal_of_pos hT,
      ← integral_brownianCoord_eq_heatSemigroupReal hm hT.le x hf0_meas, ← integral_const_mul]
    exact integral_mono_ae (hint_f0.const_mul _)
      (integrable_fkInit hm hs hq hμ hfi 0 0 hT.le x) (.of_forall hpath_ge)
  have hint_pos : 0 < ∫ y : ℝ, gaussianKernel m T (x - y) * f y 0 := by
    rw [integral_pos_iff_support_of_nonneg
      (fun y ↦ mul_nonneg (gaussianKernel_nonneg m T (x - y)) (hfi.nonneg y 0))
      (integrable_gaussianKernel_mul hm hT hf0_meas hf0_bdd x)]
    have hsupp : Function.support (fun y : ℝ ↦ gaussianKernel m T (x - y) * f y 0) =
        {y : ℝ | 0 < f y 0} := by
      ext y; rw [Function.mem_support, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ lt_of_le_of_ne (hfi.nonneg y 0) (right_ne_zero_of_mul h).symm,
        fun h ↦ mul_ne_zero (gaussianKernel_pos hm hT (x - y)).ne' h.ne'⟩
    exact hsupp ▸ hf.pos_wild_type
  exact (mul_pos (exp_pos _) hint_pos).trans_le hu_ge

/-- Upper bound on the Feynman–Kac expectation of $f_0(W(T))$ weighted by the $k$-th mutant
growth potential in terms of $\exp(-T \mathfrak{Q}_{\min} (1 - s_k) (1 - \mu)) u_0(T, x)$. -/
theorem feynman_kac_mutant_init_le {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f)
    (k : ℕ) {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    (∫ ω, f (brownianCoord T ω) 0 *
        exp (∫ t in Icc (0 : ℝ) T,
          (s k * (1 - μ) *
              qPos.eval ‖continuousMildSolution m s qPos qNeg μ f (T - t) (brownianCoord t ω)‖ -
            qNeg.eval ‖continuousMildSolution m s qPos qNeg μ f (T - t) (brownianCoord t ω)‖))
        ∂brownianMeasure m x) ≤
      exp (-T * birthMin qPos * (1 - s k) * (1 - μ)) *
        continuousMildSolution m s qPos qNeg μ f T x 0 := by
  have hs := hmono.fitness; have hq := hmono.poly
  have hμ : μ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmono.mu_mem; have hfi := hf.initial
  rcases hT.eq_or_lt with rfl | hT_pos
  · have hae : (fun ω : C(ℝ≥0, ℝ) ↦ f (brownianCoord 0 ω) 0 * exp (∫ t in Icc (0 : ℝ) 0,
        fkPot m s qPos qNeg μ f k (0 - t) (brownianCoord t ω))) =ᵐ[brownianMeasure m x]
        fun _ ↦ f x 0 := (brownianCoord_zero_ae m x).mono fun ω hω ↦ by
      dsimp only; rw [hω, Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul,
        integral_zero_measure, exp_zero, mul_one]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul,
      continuousMildSolution_zero hm hs hq hμ hfi]; simp
  · have hfk0 : continuousMildSolution m s qPos qNeg μ f T x 0 = ∫ ω, f (brownianCoord T ω) 0 *
        exp (∫ t in Icc (0 : ℝ) T, fkPot m s qPos qNeg μ f 0 (T - t) (brownianCoord t ω))
        ∂brownianMeasure m x := (feynman_kac_u_zero_init hm hs hq hμ hfi hT_pos.le x).trans
      (integral_congr_ae (.of_forall fun _ ↦ by simp [fkPot, hs.zero_eq]))
    rw [show -T * birthMin qPos * (1 - s k) * (1 - μ) =
        -T * (birthMin qPos * (1 - s k) * (1 - μ)) by ring, hfk0, ← integral_const_mul]
    refine integral_mono_ae (integrable_fkInit hm hs hq hμ hfi 0 k hT_pos.le x)
      ((integrable_fkInit hm hs hq hμ hfi 0 0 hT_pos.le x).const_mul _) (.of_forall fun ω ↦ ?_)
    exact (mul_le_mul_of_nonneg_left
      (exp_fkPot_bounds hm hmono hf k hT_pos ⟨hT_pos.le, le_rfl⟩ ω).2
      (hfi.nonneg (brownianCoord T ω) 0)).trans_eq (mul_left_comm _ _ _)

/-- Initial-contribution bound when `f y k ≤ piHat k * f y 0` a.e. (`k ≥ 1`). -/
theorem fkInit_le_piHat_mul {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f)
    {piHat : ℓ¹(ℕ, ℝ)} (hpi : IsNonnegSeq piHat)
    (hratio : ∀ j : ℕ, 1 ≤ j → ∀ᵐ y ∂volume, f y j ≤ piHat j * f y 0)
    {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    (∫ ω, f (brownianCoord T ω) k * exp (∫ t in Icc (0 : ℝ) T,
        (s k * (1 - μ) *
            qPos.eval ‖continuousMildSolution m s qPos qNeg μ f (T - t) (brownianCoord t ω)‖ -
          qNeg.eval ‖continuousMildSolution m s qPos qNeg μ f (T - t) (brownianCoord t ω)‖))
        ∂brownianMeasure m x) ≤
      piHat k * exp (-T * birthMin qPos * (1 - s k) * (1 - μ)) *
        continuousMildSolution m s qPos qNeg μ f T x 0 := by
  have hs := hmono.fitness; have hq := hmono.poly
  have hμ : μ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmono.mu_mem; have hfi := hf.initial
  have hae : (fun ω : C(ℝ≥0, ℝ) ↦ f (brownianCoord T ω) k * exp (∫ t in Icc (0 : ℝ) T,
        fkPot m s qPos qNeg μ f k (T - t) (brownianCoord t ω))) ≤ᵐ[brownianMeasure m x]
      fun ω ↦ piHat k * (f (brownianCoord T ω) 0 * exp (∫ t in Icc (0 : ℝ) T,
        fkPot m s qPos qNeg μ f k (T - t) (brownianCoord t ω))) :=
    ((quasiMeasurePreserving_brownianCoord hm hT x).ae (hratio k hk)).mono fun ω hω ↦
      (mul_le_mul_of_nonneg_right hω (exp_pos _).le).trans_eq (mul_assoc _ _ _)
  refine (integral_mono_ae (integrable_fkInit hm hs hq hμ hfi k k hT.le x)
    ((integrable_fkInit hm hs hq hμ hfi 0 k hT.le x).const_mul (piHat k)) hae).trans ?_
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (feynman_kac_mutant_init_le hm hmono hf k hT.le x) (hpi k)

/-- Mutational source influx integral in the Feynman–Kac representation of $u_{k+1}(T, x)$. -/
@[expose] def fkMutantInflux (m : ℝ) (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (f : ℝ → ℓ¹(ℕ, ℝ)) (k : ℕ) (T x : ℝ) : ℝ :=
  ∫ ω, (∫ t in Icc (0 : ℝ) T,
    (s k * μ * continuousMildSolution m s qPos qNeg μ f (T - t) (brownianCoord t ω) k *
        qPos.eval ‖continuousMildSolution m s qPos qNeg μ f (T - t) (brownianCoord t ω)‖) *
      exp (∫ τ in Icc (0 : ℝ) t,
        (s (k + 1) * (1 - μ) *
            qPos.eval ‖continuousMildSolution m s qPos qNeg μ f (T - τ) (brownianCoord τ ω)‖ -
          qNeg.eval ‖continuousMildSolution m s qPos qNeg μ f (T - τ) (brownianCoord τ ω)‖)))
    ∂brownianMeasure m x

lemma fkMutantInflux_def (m : ℝ) (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (f : ℝ → ℓ¹(ℕ, ℝ)) (k : ℕ) (T x : ℝ) :
    fkMutantInflux m s qPos qNeg μ f k T x =
      ∫ ω, (∫ t in Icc (0 : ℝ) T,
        (s k * μ * continuousMildSolution m s qPos qNeg μ f (T - t) (brownianCoord t ω) k *
            qPos.eval ‖continuousMildSolution m s qPos qNeg μ f (T - t) (brownianCoord t ω)‖) *
          exp (∫ τ in Icc (0 : ℝ) t,
            (s (k + 1) * (1 - μ) * qPos.eval
                ‖continuousMildSolution m s qPos qNeg μ f (T - τ) (brownianCoord τ ω)‖ -
              qNeg.eval
                ‖continuousMildSolution m s qPos qNeg μ f (T - τ) (brownianCoord τ ω)‖)))
        ∂brownianMeasure m x := rfl

/-- Two-sided comparison bounds on `fkMutantInflux` from uniform lower/upper coordinate-ratio
estimates $W_1(S) u_0(S, y) \le u_k(S, y) \le W_2(S) u_0(S, y)$. -/
theorem fkSource_bounds_of_coord {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f)
    (k : ℕ) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    (∀ {W₁ : ℝ → ℝ}, Continuous W₁ →
      (∀ S > 0, ∀ y : ℝ, W₁ S * continuousMildSolution m s qPos qNeg μ f S y 0 ≤
        continuousMildSolution m s qPos qNeg μ f S y k) →
      (∫ t in Icc (0 : ℝ) T, s k * μ * birthMin qPos * W₁ (T - t) *
          exp (-t * (birthMax qPos * (1 - s (k + 1)) * (1 - μ)))) *
        continuousMildSolution m s qPos qNeg μ f T x 0 ≤
        fkMutantInflux m s qPos qNeg μ f k T x) ∧
    (∀ {W₂ : ℝ → ℝ}, Continuous W₂ → (∀ S > 0, 0 ≤ W₂ S) →
      (∀ S > 0, ∀ y : ℝ, continuousMildSolution m s qPos qNeg μ f S y k ≤
        W₂ S * continuousMildSolution m s qPos qNeg μ f S y 0) →
      fkMutantInflux m s qPos qNeg μ f k T x ≤
        (∫ t in Icc (0 : ℝ) T, s k * μ * birthMax qPos * W₂ (T - t) *
          exp (-t * (birthMin qPos * (1 - s (k + 1)) * (1 - μ)))) *
        continuousMildSolution m s qPos qNeg μ f T x 0) := by
  have hs := hmono.fitness; have hq := hmono.poly
  have hμ : μ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmono.mu_mem; have hfi := hf.initial
  have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  let u := continuousMildSolution m s qPos qNeg μ f
  have hswap : fkMutantInflux m s qPos qNeg μ f k T x = ∫ t in Icc (0 : ℝ) T, ∫ ω,
      fkSrc m s qPos qNeg μ f (k + 1) (T - t) (brownianCoord t ω) * exp (∫ τ in Icc (0 : ℝ) t,
        fkPot m s qPos qNeg μ f (k + 1) (T - τ) (brownianCoord τ ω)) ∂brownianMeasure m x := by
    have h1 : fkMutantInflux m s qPos qNeg μ f k T x = ∫ ω, (∫ t in Icc (0 : ℝ) T,
        fkSrc m s qPos qNeg μ f (k + 1) (T - t) (brownianCoord t ω) * exp (∫ τ in Icc (0 : ℝ) t,
          fkPot m s qPos qNeg μ f (k + 1) (T - τ) (brownianCoord τ ω))) ∂brownianMeasure m x :=
      integral_congr_ae (.of_forall fun _ ↦ setIntegral_congr_fun measurableSet_Icc
        fun _ _ ↦ congrArg₂ (· * ·) (by simp [fkSrc]) rfl)
    rw [h1, ← integral_integral_swap (integrable_fkSrcProd hm hs hq hμ hfi (k + 1) hT.le x)]
  let aMax := birthMax qPos * (1 - s (k + 1)) * (1 - μ)
  let aMin := birthMin qPos * (1 - s (k + 1)) * (1 - μ)
  have hint_mid := (integrable_fkSrcProd hm hs hq hμ hfi (k + 1) hT.le x).integral_prod_left
  have hae_Ico : ∀ᵐ t : ℝ ∂volume.restrict (Icc (0 : ℝ) T), t ∈ Ico (0 : ℝ) T := by
    rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ico
  obtain ⟨Mu, hMu_nn, hMu⟩ := continuousMildSolution_norm_bdd_on_Ioc hm hs hq hμ hfi hT
  obtain ⟨Mk, hMk_nn, hMk⟩ := bdd_fk hm hs hq hμ hfi (k + 1) hT
  have hslice_aux {t : ℝ} (ht : t ∈ Ico (0 : ℝ) T) :
      u T x 0 = (∫ ω, u (T - t) (brownianCoord t ω) 0 * exp (∫ τ in Icc (0 : ℝ) t,
          fkPot m s qPos qNeg μ f 0 (T - τ) (brownianCoord τ ω)) ∂brownianMeasure m x) ∧
      Integrable (fun ω : C(ℝ≥0, ℝ) ↦ u (T - t) (brownianCoord t ω) 0 * exp (∫ τ in Icc (0 : ℝ) t,
        fkPot m s qPos qNeg μ f 0 (T - τ) (brownianCoord τ ω))) (brownianMeasure m x) ∧
      Integrable (fun ω : C(ℝ≥0, ℝ) ↦ fkSrc m s qPos qNeg μ f (k + 1) (T - t)
        (brownianCoord t ω) * exp (∫ τ in Icc (0 : ℝ) t, fkPot m s qPos qNeg μ f (k + 1)
          (T - τ) (brownianCoord τ ω))) (brownianMeasure m x) := by
    have hTt : 0 < T - t := sub_pos.mpr ht.2
    have hcu0 := ((continuousMildSolution_contDiff_coord hm hs hq hμ hfi 0).contDiff_space _
      hTt).continuous
    refine ⟨(feynman_kac_u_zero hm hs hq hμ hfi hT.le ⟨ht.1, ht.2.le⟩ x).trans
      (integral_congr_ae (.of_forall fun _ ↦ congrArg₂ (· * ·) rfl (congrArg exp
        (setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by
          dsimp only [fkPot]; rw [hs.zero_eq, one_mul])))),
      integrable_bdd_exp_fkPot hm hs hq hμ hfi 0 hT ht x hcu0 hMu_nn
        (fun y ↦ (abs_apply_le_norm_lp_one _ 0).trans (hMu (T - t) ⟨hTt, sub_le_self T ht.1⟩ y)),
      integrable_bdd_exp_fkPot hm hs hq hμ hfi (k + 1) hT ht x
        ((contOn_fk hm hs hq hμ hfi (k + 1)).2.comp_continuous (continuous_const.prodMk
          continuous_id) fun _ ↦ ⟨mem_Ioi.mpr hTt, trivial⟩)
        hMk_nn (fun y ↦ (hMk (T - t) ⟨hTt, sub_le_self T ht.1⟩ y).2)⟩
  have hsk_nn : 0 ≤ s k * μ := mul_nonneg (hs.nonneg k) hμ.1
  rw [hswap]
  refine ⟨fun {W₁} hW₁_c hlow ↦ ?_, fun {W₂} hW₂_c hW₂_nn hup ↦ ?_⟩
  · have hc_low : Continuous (fun t : ℝ ↦ (s k * μ * birthMin qPos * W₁ (T - t) *
        exp (-t * aMax)) * u T x 0) := by fun_prop
    rw [← integral_mul_const]
    refine integral_mono_ae hc_low.integrableOn_Icc hint_mid (hae_Ico.mono fun t ht ↦ ?_)
    obtain ⟨hu0_eq, hint_u0, hint_src⟩ := hslice_aux ht; have hTt : 0 < T - t := sub_pos.mpr ht.2
    dsimp only; rw [hu0_eq, ← integral_const_mul]
    refine integral_mono_ae (hint_u0.const_mul _) hint_src (.of_forall fun ω ↦ ?_)
    let y := brownianCoord t ω
    have hu_mem : ‖u (T - t) y‖ ∈ Icc (0 : ℝ) 1 :=
      ⟨norm_nonneg _, continuousMildSolution_norm_le_one hm hmono hf hTt y⟩
    have hq_ge := birthMin_le_eval qPos hu_mem
    have huk_nn := continuousMildSolution_nonneg hm hs hq hμ hfi hTt.le y k
    have hpot := (exp_fkPot_bounds hm hmono hf (k + 1) hT ⟨ht.1, ht.2.le⟩ ω).1
    dsimp only [fkSrc]; rw [ite_eq_left_iff.mpr (absurd hk1), Nat.add_sub_cancel]
    refine (?_ : _ = ((s k * μ) * (W₁ (T - t) * u (T - t) y 0) * birthMin qPos) *
      (exp (-t * aMax) * exp (∫ τ in Icc (0 : ℝ) t,
        fkPot m s qPos qNeg μ f 0 (T - τ) (brownianCoord τ ω)))).trans_le
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hlow (T - t) hTt y) hsk_nn) hq_ge
        hmono.birthMin_pos.le (mul_nonneg hsk_nn huk_nn)) hpot (by positivity)
        (mul_nonneg (mul_nonneg hsk_nn huk_nn) (hmono.birthMin_pos.le.trans hq_ge)))
    ring
  · have hc_up : Continuous (fun t : ℝ ↦ (s k * μ * birthMax qPos * W₂ (T - t) *
        exp (-t * aMin)) * u T x 0) := by fun_prop
    rw [← integral_mul_const]
    refine integral_mono_ae hint_mid hc_up.integrableOn_Icc (hae_Ico.mono fun t ht ↦ ?_)
    obtain ⟨hu0_eq, hint_u0, hint_src⟩ := hslice_aux ht; have hTt : 0 < T - t := sub_pos.mpr ht.2
    dsimp only; rw [hu0_eq, ← integral_const_mul]
    refine integral_mono_ae hint_src (hint_u0.const_mul _) (.of_forall fun ω ↦ ?_)
    let y := brownianCoord t ω
    have hu_mem : ‖u (T - t) y‖ ∈ Icc (0 : ℝ) 1 :=
      ⟨norm_nonneg _, continuousMildSolution_norm_le_one hm hmono hf hTt y⟩
    have hq_le := eval_le_birthMax qPos hu_mem
    have hqp_nn := (hmono.birthMin_pos.trans_le (birthMin_le_eval qPos hu_mem)).le
    have hu0_nn := continuousMildSolution_nonneg hm hs hq hμ hfi hTt.le y 0
    have hpot := (exp_fkPot_bounds hm hmono hf (k + 1) hT ⟨ht.1, ht.2.le⟩ ω).2
    dsimp only [fkSrc]; rw [ite_eq_left_iff.mpr (absurd hk1), Nat.add_sub_cancel]
    exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hup (T - t) hTt y) hsk_nn) hq_le
      hqp_nn (mul_nonneg hsk_nn (mul_nonneg (hW₂_nn (T - t) hTt) hu0_nn))) hpot (exp_pos _).le
      (mul_nonneg (mul_nonneg hsk_nn (mul_nonneg (hW₂_nn (T - t) hTt) hu0_nn))
        hmono.birthMax_pos.le)).trans_eq (by ring)

end Papers.arxiv_2607_12864
