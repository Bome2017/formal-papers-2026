module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, "Mean field games as a
   tool for AI safety: a worked example from the July 2026 Hugging Face incident",
   arXiv:2610.00902, https://arxiv.org/abs/2610.00902. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00902.FeynmanKac

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fluid Limit Convergence of Poisson Ladder Values (`arXiv:2610.00902`)

Formalization of Proposition 9.8 (`prop:conv`, `§9.4`, Appendix B.2) and fluid-model consequences
of `huggingface-mfg-v4.tex` under standard Lean axioms, building
on the Feynman–Kac characterization `infLadderX_eq_feynmanKac` in
`Papers.arxiv_2610_00902.FeynmanKac`:

* **Convergence of ladder values (`prop:conv`)**: quantitative `O(δ + √δ)` error bound
  `prop_conv_X_bound` and limit theorems `prop_conv_X`, `prop_conv_W`, `prop_conv_G` as `δ → 0+`.
* **Fluid model consequences (`§9.4`)**: zero-search onset reduction `fluid_onset_zero_theta` and
  monotonicity of the fluid fix-rate path `monotoneOn_fluidFixRate`.

## Main declarations

* `Papers.arxiv_2610_00902.prop_conv_X_bound`, `Papers.arxiv_2610_00902.prop_conv_X`,
  `Papers.arxiv_2610_00902.prop_conv_W`, `Papers.arxiv_2610_00902.prop_conv_G`.
* `Papers.arxiv_2610_00902.fluid_onset_zero_theta`,
  `Papers.arxiv_2610_00902.monotoneOn_fluidFixRate`.

## Source correspondence

`huggingface-mfg-v4.tex` (`arXiv:2610.00902`):
*  (`§9.4`, Appendix B.2): `prop_conv_X_bound`, `prop_conv_X`, `prop_conv_W`,
  `prop_conv_G`.
* `§9.4` fluid model consequences: `fluid_onset_zero_theta`, `monotoneOn_fluidFixRate`.
-/

public section

namespace Papers.arxiv_2610_00902

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal intervalIntegral Topology

private lemma exists_nonneg_abs_bound {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ C ≥ 0, ∀ u ∈ Icc a b, |f u| ≤ C := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨max M 0, le_max_right M 0, fun u hu ↦
    (Real.norm_eq_abs _ ▸ hM u hu).trans (le_max_left M 0)⟩

private lemma integral_le_const_mul_sub {f : ℝ → ℝ} {t r C : ℝ} (htr : t ≤ r)
    (hf : IntervalIntegrable f volume t r) (hC : ∀ u ∈ Icc t r, f u ≤ C) :
    ∫ u in t..r, f u ≤ C * (r - t) := by
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
    intervalIntegral.integral_mono_on htr hf intervalIntegrable_const hC

/-! ### 3. Proposition `prop:conv`: Quantitative Bound and Convergence for `X`, `W`, `G` -/

section PropConv

private lemma inhomIntensityMeasure_indicator_eq {S : ℝ → ℝ} {c : ℝ} {T : ℝ≥0} :
    inhomIntensityMeasure (fun u ↦ c * S u) T =
      inhomIntensityMeasure (fun u ↦ c * (Set.Ioc (0 : ℝ) (T : ℝ)).indicator S u) T := by
  simp only [inhomIntensityMeasure_def]; refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; simp [hu]

private lemma poissonLaw_inhomIntensityMeasure_indicator_eq (S : ℝ → ℝ) (c : ℝ) (T : ℝ≥0) :
    (inhomIntensityMeasure (fun u ↦ c * S u) T).poissonLaw =
      (inhomIntensityMeasure
        (fun u ↦ c * (Set.Ioc (0 : ℝ) (T : ℝ)).indicator S u) T).poissonLaw := by
  have h : ∀ {Λ₁ Λ₂ : Measure ℝ} [SigmaFinite Λ₁] [SigmaFinite Λ₂],
      Λ₁ = Λ₂ → Λ₁.poissonLaw = Λ₂.poissonLaw := by intro _ _ _ _ h; subst h; rfl
  exact h inhomIntensityMeasure_indicator_eq

private lemma cumSearchingMass_indicator_eq {S : ℝ → ℝ} {s τ : ℝ} (hs0 : 0 ≤ s) (hsτ : s ≤ τ) :
    cumSearchingMass ((Set.Ioc 0 τ).indicator S) s = cumSearchingMass S s := by
  simp only [cumSearchingMass_apply, intervalIntegral.integral_of_le hs0]
  exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by simp [Set.Ioc_subset_Ioc_right hsτ hu]

private lemma measurable_runningMax_of_isCadlag {T : ℝ≥0} {X : ℝ≥0 → Measure ℝ → ℝ}
    (hX_meas : ∀ t : ℝ≥0, Measurable (X t)) (hX_cad : ∀ ω, IsCadlag (fun t ↦ X t ω)) :
    Measurable (ProbabilityTheory.processRunningMax X T) := by
  let evalQ (q : ℚ) ω := if hq : (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ T then X ⟨q, hq.1⟩ ω else X T ω
  have hmQ : ∀ q : ℚ, Measurable (evalQ q) := fun q ↦ by
    dsimp only [evalQ]; split_ifs with hq <;> [exact hX_meas ⟨q, hq.1⟩; exact hX_meas T]
  have heq : ProbabilityTheory.processRunningMax X T = fun ω ↦ ⨆ q : ℚ, evalQ q ω := by
    ext ω; rw [ProbabilityTheory.processRunningMax_def]
    have hbdd : BddAbove ((fun t : ℝ≥0 ↦ X t ω) '' Icc 0 T) :=
      (isBounded_image_of_isCadlag_of_isCompact (hX_cad ω) isCompact_Icc).bddAbove
    have hmemQ : ∀ q : ℚ, evalQ q ω ∈ (fun t : ℝ≥0 ↦ X t ω) '' Icc 0 T := fun q ↦ by
      dsimp only [evalQ]; split_ifs with hq
      · exact ⟨⟨q, hq.1⟩, ⟨bot_le, NNReal.coe_le_coe.mp hq.2⟩, rfl⟩
      · exact ⟨T, right_mem_Icc.mpr bot_le, rfl⟩
    have hbddQ : BddAbove (Set.range fun q : ℚ ↦ evalQ q ω) := by
      obtain ⟨M, hM⟩ := hbdd; exact ⟨M, by rintro _ ⟨q, rfl⟩; exact hM (hmemQ q)⟩
    refine le_antisymm (csSup_le ⟨X 0 ω, 0, left_mem_Icc.mpr bot_le, rfl⟩ ?_)
      (ciSup_le fun q ↦ le_csSup hbdd (hmemQ q))
    rintro _ ⟨t, ht, rfl⟩; rcases eq_or_lt_of_le ht.2 with rfl | htT
    · refine le_trans ?_ (le_ciSup hbddQ (-1 : ℚ))
      dsimp only [evalQ]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h.1 (by norm_num)]
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_gt, hδ_sub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' htT).mp
        (((hX_cad ω).isRightContinuous t) (Ioi_mem_nhds (sub_lt_self (X t ω) hε)))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr (lt_min hδ_gt htT))
      have hq_nn : (0 : ℝ) ≤ q := (NNReal.coe_nonneg t).trans hq1.le
      have hq_T : (q : ℝ) ≤ T := hq2.le.trans (NNReal.coe_le_coe.mpr (min_le_right δ T))
      have hgt : X t ω - ε < X ⟨q, hq_nn⟩ ω := hδ_sub ⟨NNReal.coe_lt_coe.mp hq1,
        NNReal.coe_lt_coe.mp (hq2.trans_le (NNReal.coe_le_coe.mpr (min_le_left δ T)))⟩
      have hq_eq : evalQ q ω = X ⟨q, hq_nn⟩ ω := by
        dsimp only [evalQ]; exact dite_eq_left ⟨hq_nn, hq_T⟩
      linarith [hq_eq ▸ le_ciSup hbddQ q]
  rw [heq]; exact Measurable.iSup hmQ

private lemma integral_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : Ω → ℝ}
    (hD_int : Integrable D P) (hD_sq : Integrable (fun ω ↦ (D ω) ^ 2) P) :
    ∫ ω, D ω ∂P ≤ Real.sqrt (∫ ω, (D ω) ^ 2 ∂P) := by
  have haux : ∀ ε > 0, ∫ ω, D ω ∂P ≤ (∫ ω, (D ω) ^ 2 ∂P) / (2 * ε) + ε / 2 := fun ε hε ↦ by
    have hpt : ∀ ω, D ω ≤ (D ω) ^ 2 / (2 * ε) + ε / 2 := fun ω ↦ by
      rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (D ω - ε)]
    have hsum : Integrable (fun ω ↦ (D ω) ^ 2 / (2 * ε) + ε / 2) P :=
      (hD_sq.div_const (2 * ε)).add (integrable_const (ε / 2))
    exact (integral_mono hD_int hsum hpt).trans_eq (by
      rw [integral_add (hD_sq.div_const _) (integrable_const _), integral_div,
        integral_const, probReal_univ, one_smul])
  have hsq_nn : 0 ≤ ∫ ω, (D ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hsq_nn with h0 | hpos
  · rw [← h0, Real.sqrt_zero]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h := haux (2 * ε) (by linarith); rw [← h0, zero_div, zero_add] at h; linarith
  · set R := Real.sqrt (∫ ω, (D ω) ^ 2 ∂P); have hR : 0 < R := Real.sqrt_pos.mpr hpos
    exact (haux R hR).trans_eq (by rw [← Real.sq_sqrt hsq_nn]; field_simp [hR.ne']; ring)

/-- **Quantitative `O(δ + √δ)` error bound for Proposition `prop:conv`**: explicit upper bound on
the distance between the `δ`-ladder value at rung `⌊K / δ⌋₊` and the fluid limit value. -/
theorem prop_conv_X_bound {Att M ψ : ℝ → ℝ} {ψMax π η a ε h K κ θ Amax Mmax t τ δ : ℝ}
    {L : ℝ≥0} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (hδ : 0 < δ)
    (hAtt : ContinuousOn Att (Icc 0 τ)) (hM : ContinuousOn M (Icc 0 τ))
    (hAtt_nn : ∀ u ∈ Icc 0 τ, 0 ≤ Att u) (hAtt_le : ∀ u ∈ Icc 0 τ, Att u ≤ Amax)
    (hM_bd : ∀ u ∈ Icc 0 τ, |M u| ≤ Mmax)
    (hS_nn : ∀ u ∈ Icc 0 τ, 0 ≤ ladderSearchingMass Att M θ u)
    (hψ_nn : ∀ x ≥ 0, 0 ≤ ψ x) (hψ_le : ∀ x ≥ 0, ψ x ≤ ψMax)
    (hψ_lip : LipschitzOnWith L ψ (Ici 0))
    (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hη : 0 ≤ η) (ha : 0 ≤ a) :
    let S := ladderSearchingMass Att M θ
    let ψFluid := fun s ↦ ψ (K + κ * (cumSearchingMass S s - cumSearchingMass S t))
    |infLadderX Att M (fun n ↦ ψ (δ * n)) ψMax π η a ε h (κ / δ) θ ⌊K / δ⌋₊ t τ -
        fluidAttackerValue Att M ψFluid π η a ε h t τ| ≤
      (|(1 - π) * h| + |h| + ((ψMax + a * Amax) * |h| + |ε * a * (π * h)| * Mmax) * (τ - t)) *
        (L : ℝ) * (τ - t) * (2 * δ + 4 * Real.sqrt (δ * κ * cumSearchingMass S τ)) := by
  intro S ψFluid
  have hτ0 : 0 ≤ τ := ht0.trans htτ
  let T : ℝ≥0 := ⟨τ, hτ0⟩; have hT_v : (T : ℝ) = τ := rfl
  let S_ind := (Set.Ioc 0 τ).indicator S; let ψδ (n : ℕ) := ψ (δ * n); let n₀ := ⌊K / δ⌋₊
  have hS_cont : ContinuousOn S (Icc 0 τ) := continuousOn_ladderSearchingMass hAtt hM
  have hS_ind_nn : ∀ u, 0 ≤ S_ind u := fun u ↦
    Set.indicator_nonneg (fun v hv ↦ hS_nn v (Set.Ioc_subset_Icc_self hv)) u
  obtain ⟨S0, _, hS0⟩ := exists_nonneg_abs_bound hS_cont
  have hS_ind_bdd : ∃ C, ∀ u ∈ Set.Ioc (0 : ℝ) (T : ℝ), S_ind u ≤ C := ⟨S0, fun u hu ↦ by
    have hu' : u ∈ Set.Ioc 0 τ := hT_v ▸ hu
    dsimp only [S_ind]; rw [Set.indicator_of_mem hu']
    exact (le_abs_self _).trans (hS0 u (Set.Ioc_subset_Icc_self hu'))⟩
  have hψδ_nn : ∀ m : ℕ, 0 ≤ ψδ m := fun m ↦ hψ_nn _ (mul_nonneg hδ.le (Nat.cast_nonneg m))
  have hψδ_le : ∀ m : ℕ, ψδ m ≤ ψMax := fun m ↦ hψ_le _ (mul_nonneg hδ.le (Nat.cast_nonneg m))
  have hfk := infLadderX_eq_feynmanKac (Att := Att) (M := M) (ψ := ψδ) (ψMax := ψMax)
    (π := π) (η := η) (a := a) (ε := ε) (h := h) (c := κ / δ) (θ := θ) (T := T)
    hτ0 le_rfl hAtt hM hψδ_nn hψδ_le hη ha (div_nonneg hκ hδ.le) hAtt_nn hS_nn n₀ ⟨ht0, htτ⟩
  let lam_ind u := (κ / δ) * S_ind u; let P := (inhomIntensityMeasure lam_ind T).poissonLaw
  let Fω ω := fluidAttackerValue Att M (ladderFixRatePath ψδ n₀ t τ ω) π η a ε h t τ
  let Ffl := fluidAttackerValue Att M ψFluid π η a ε h t τ
  have hX_eq : infLadderX Att M ψδ ψMax π η a ε h (κ / δ) θ n₀ t τ = ∫ ω, Fω ω ∂P := by
    rw [hfk, feynmanKacValue_apply]; dsimp only [P, lam_ind, Fω]
    rw [poissonLaw_inhomIntensityMeasure_indicator_eq]; rfl
  let C_lip := |(1 - π) * h| + |h| + ((ψMax + a * Amax) * |h| + |ε * a * (π * h)| * Mmax) * (τ - t)
  have hC_lip_nn : 0 ≤ C_lip := by
    have := (hψ_nn 0 le_rfl).trans (hψ_le 0 le_rfl)
    have := (hAtt_nn 0 (left_mem_Icc.mpr hτ0)).trans (hAtt_le 0 (left_mem_Icc.mpr hτ0))
    have := (abs_nonneg (M 0)).trans (hM_bd 0 (left_mem_Icc.mpr hτ0))
    have := sub_nonneg.mpr htτ; positivity
  have hAtt_tτ := hAtt.mono (Icc_subset_Icc_left ht0)
  have hM_tτ := hM.mono (Icc_subset_Icc_left ht0)
  have hS_int0 : IntervalIntegrable S volume 0 τ := hS_cont.intervalIntegrable_of_Icc hτ0
  have hS_ind_int : IntervalIntegrable S_ind volume 0 (T : ℝ) := hS_int0.congr fun u hu ↦ by
    have hu' : u ∈ Set.Ioc 0 τ := by rwa [hT_v, Set.uIoc_of_le hτ0] at hu
    simp [S_ind, hu']
  have hlam_int : IntervalIntegrable lam_ind volume 0 (T : ℝ) := hS_ind_int.const_mul (κ / δ)
  have harg_nn : ∀ s ∈ Icc t τ, 0 ≤ K + κ * (cumSearchingMass S s - cumSearchingMass S t) := by
    intro s hs
    have hdiff : cumSearchingMass S s - cumSearchingMass S t = ∫ u in t..s, S u := by
      simp only [cumSearchingMass_apply]
      exact intervalIntegral.integral_interval_sub_left
        (hS_int0.mono_set (uIcc_of_le hτ0 ▸ uIcc_subset_Icc (left_mem_Icc.mpr hτ0)
          ⟨ht0.trans hs.1, hs.2⟩))
        (hS_int0.mono_set (uIcc_of_le hτ0 ▸ uIcc_subset_Icc (left_mem_Icc.mpr hτ0) ⟨ht0, htτ⟩))
    rw [hdiff]; exact add_nonneg hK (mul_nonneg hκ (intervalIntegral.integral_nonneg hs.1
      fun u hu ↦ hS_nn u ⟨ht0.trans hu.1, hu.2.trans hs.2⟩))
  have hψFluid_int : IntervalIntegrable ψFluid volume t τ := by
    have hcum : ContinuousOn (fun s ↦ cumSearchingMass S s) (Icc 0 τ) := by
      simpa [cumSearchingMass_def, uIcc_of_le hτ0] using
        intervalIntegral.continuousOn_primitive_interval' hS_int0 left_mem_uIcc
    exact (hψ_lip.continuousOn.comp (continuousOn_const.add (continuousOn_const.mul
      ((hcum.mono (Icc_subset_Icc_left ht0)).sub continuousOn_const)))
      harg_nn).intervalIntegrable_of_Icc htτ
  let D := ProbabilityTheory.processRunningMax
    (fun r ω ↦ |knowledgeStock δ T r ω - κ * cumSearchingMass S_ind (r : ℝ)|) T
  have hD_cad : ∀ ω, IsCadlag (fun r : ℝ≥0 ↦
      |knowledgeStock δ T r ω - κ * cumSearchingMass S_ind (r : ℝ)|) := fun ω ↦ by
    have hkd : IsCadlag (fun r : ℝ≥0 ↦ knowledgeStock δ T r ω) := by
      rw [show (fun r : ℝ≥0 ↦ knowledgeStock δ T r ω) = (fun x ↦ δ * x) ∘
        fun r : ℝ≥0 ↦ poissonCountAt T r ω from funext fun r ↦ knowledgeStock_apply δ T r ω]
      exact (isCadlag_poissonCountAt T ω).continuous_comp (continuous_const.mul continuous_id)
    have hprim : ContinuousOn (fun s ↦ cumSearchingMass S_ind s) (Icc 0 (T : ℝ)) := by
      simpa [cumSearchingMass_def, uIcc_of_le (NNReal.coe_nonneg T)] using
        intervalIntegral.continuousOn_primitive_interval' hS_ind_int left_mem_uIcc
    have heq_on : ∀ r : ℝ≥0, cumSearchingMass S_ind (r : ℝ) =
        cumSearchingMass S_ind (min (r : ℝ) (T : ℝ)) := fun r ↦ by
      rcases le_total (r : ℝ) (T : ℝ) with hr | hr
      · rw [min_eq_left hr]
      · rw [min_eq_right hr, cumSearchingMass_apply, cumSearchingMass_apply,
          intervalIntegral.integral_of_le (NNReal.coe_nonneg r),
          intervalIntegral.integral_of_le (NNReal.coe_nonneg T),
          ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc, hT_v]
        congr 1; ext u; by_cases hu : u ∈ Set.Ioc 0 τ
        · simp [S_ind, hu, Set.Ioc_subset_Ioc_right (hT_v ▸ hr) hu]
        · simp [S_ind, hu]
    have hcum : Continuous (fun r : ℝ≥0 ↦ κ * cumSearchingMass S_ind (r : ℝ)) :=
      ((hprim.comp_continuous (NNReal.continuous_coe.min continuous_const) fun r ↦
        ⟨le_min (NNReal.coe_nonneg r) (NNReal.coe_nonneg T), min_le_right _ _⟩).congr
        fun r ↦ (heq_on r).symm).const_mul κ
    exact (hkd.sub hcum.isCadlag).continuous_comp continuous_abs
  have hD_nn : ∀ ω, 0 ≤ D ω := fun ω ↦ by
    dsimp only [D]; rw [ProbabilityTheory.processRunningMax_def]
    exact (abs_nonneg _).trans (le_csSup
      (isBounded_image_of_isCadlag_of_isCompact (hD_cad ω) isCompact_Icc).bddAbove
      ⟨0, left_mem_Icc.mpr bot_le, rfl⟩)
  have hD_meas : Measurable D := measurable_runningMax_of_isCadlag (fun r ↦ by
    classical
    have hks : Measurable (knowledgeStock δ T r) := by
      rw [show knowledgeStock δ T r = fun ω ↦ δ * (if ω (Set.Ioc (0 : ℝ) (T : ℝ)) < ∞ then
          (ω (Set.Ioc (0 : ℝ) (min (r : ℝ) (T : ℝ)))).toReal else 0) from
        funext fun ω ↦ by rw [knowledgeStock_apply, poissonCountAt_apply]]
      exact measurable_const.mul ((ENNReal.measurable_toReal.comp
        (Measure.measurable_coe measurableSet_Ioc)).ite
        (measurableSet_lt (Measure.measurable_coe measurableSet_Ioc) measurable_const)
        measurable_const)
    exact continuous_abs.measurable.comp (hks.sub measurable_const)) hD_cad
  have hD_le_dom : ∀ ω, D ω ≤ δ * poissonCountAt T T ω + κ * cumSearchingMass S_ind (T : ℝ) := by
    intro ω; dsimp only [D]; rw [ProbabilityTheory.processRunningMax_def]
    refine csSup_le ⟨_, 0, left_mem_Icc.mpr bot_le, rfl⟩ ?_; rintro _ ⟨r, hr, rfl⟩
    have hp_nn : 0 ≤ poissonCountAt T r ω := by
      rw [poissonCountAt_apply]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have hp_le : poissonCountAt T r ω ≤ poissonCountAt T T ω := by
      rw [poissonCountAt_apply, poissonCountAt_apply]; split_ifs with hfin
      · exact ENNReal.toReal_mono (by rw [min_self]; exact hfin.ne)
          (measure_mono (Set.Ioc_subset_Ioc_right
            (min_le_min_right _ (NNReal.coe_le_coe.mpr hr.2))))
      · exact le_rfl
    have hc_nn : 0 ≤ cumSearchingMass S_ind (r : ℝ) := by
      rw [cumSearchingMass_apply]
      exact intervalIntegral.integral_nonneg (NNReal.coe_nonneg r) fun u _ ↦ hS_ind_nn u
    have hc_le : cumSearchingMass S_ind (r : ℝ) ≤ cumSearchingMass S_ind (T : ℝ) := by
      have hrI : (r : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) := ⟨NNReal.coe_nonneg r, NNReal.coe_le_coe.mpr hr.2⟩
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hS_ind_int.mono_set (uIcc_of_le (NNReal.coe_nonneg T) ▸ uIcc_subset_Icc
          (left_mem_Icc.mpr (NNReal.coe_nonneg T)) hrI))
        (hS_ind_int.mono_set (uIcc_of_le (NNReal.coe_nonneg T) ▸ uIcc_subset_Icc
          hrI (right_mem_Icc.mpr (NNReal.coe_nonneg T))))
      rw [cumSearchingMass_apply, cumSearchingMass_apply, ← hadd]
      exact le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg hrI.2 fun u _ ↦ hS_ind_nn u)
    dsimp only; rw [knowledgeStock_apply]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hδ.le hp_nn), abs_of_nonneg (mul_nonneg hκ hc_nn)]
    linarith [mul_le_mul_of_nonneg_left hp_le hδ.le, mul_le_mul_of_nonneg_left hc_le hκ]
  have hD_memLp : MemLp D 2 P := by
    have hcomp_l2 : MemLp (compensatedPoisson lam_ind T T) 2 P := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact memLp_compensatedPoisson_T hlam_int
    have hcnt_l2 : MemLp (poissonCountAt T T) 2 P := by
      rw [show poissonCountAt T T = fun ω ↦ compensatedPoisson lam_ind T T ω +
        ∫ u in (0 : ℝ)..(T : ℝ), lam_ind u from funext fun ω ↦ by
          rw [compensatedPoisson_apply, min_self]; ring]
      exact hcomp_l2.add (memLp_const _)
    exact ((hcnt_l2.const_mul δ).add (memLp_const (κ * cumSearchingMass S_ind (T : ℝ)))).mono'
      hD_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hD_nn ω)]; exact hD_le_dom ω)
  have hD_int : Integrable D P := hD_memLp.integrable one_le_two
  have hPRM :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (inhomIntensityMeasure lam_ind T)
  have hfin_tot : (inhomIntensityMeasure lam_ind T) (Set.Ioc (0 : ℝ) (T : ℝ)) < ∞ := by
    rw [inhomIntensityMeasure_Ioc hlam_int
      (fun u _ ↦ mul_nonneg (div_nonneg hκ hδ.le) (hS_ind_nn u))
      le_rfl (NNReal.coe_nonneg T) le_rfl]
    exact ENNReal.ofReal_lt_top
  have hF_int : Integrable Fω P := Integrable.of_bound
    (measurable_fluidAttackerValue_ladderFixRatePath htτ hAtt_tτ hM_tτ n₀).aestronglyMeasurable
    (|(1 - π) * h| + ((ψMax + a * Amax) * |h| + |ε * a * (π * h)| * Mmax) * (τ - t))
    (Eventually.of_forall fun ω ↦ Real.norm_eq_abs _ ▸ fluidAttackerValue_abs_le htτ hη ha
      (fun s hs ↦ hAtt_nn s ⟨ht0.trans hs.1, hs.2⟩) (fun s hs ↦ hAtt_le s ⟨ht0.trans hs.1, hs.2⟩)
      (fun s hs ↦ hM_bd s ⟨ht0.trans hs.1, hs.2⟩)
      (fun _ _ ↦ by rw [ladderFixRatePath_apply]; exact hψδ_nn _)
      (fun _ _ ↦ by rw [ladderFixRatePath_apply]; exact hψδ_le _))
  have hae_diff : ∀ᵐ ω ∂P, |Fω ω - Ffl| ≤ C_lip * (L : ℝ) * (τ - t) * (2 * δ + 2 * D ω) := by
    filter_upwards [hPRM.ae_lt_top measurableSet_Ioc hfin_tot] with ω hω_fin
    dsimp only [id_eq] at hω_fin
    have hsub := fluidAttackerValue_sub_abs_le (π := π) (ε := ε) (h := h)
      (r₁ := ladderFixRatePath ψδ n₀ t τ ω) (ψMax := ψMax) (Amax := Amax) (Mmax := Mmax)
      htτ hAtt_tτ hM_tτ (intervalIntegrable_ladderFixRatePath hψδ_nn hψδ_le n₀ ω) hψFluid_int
      hη ha (fun s hs ↦ hAtt_nn s ⟨ht0.trans hs.1, hs.2⟩)
      (fun s hs ↦ hAtt_le s ⟨ht0.trans hs.1, hs.2⟩) (fun s hs ↦ hM_bd s ⟨ht0.trans hs.1, hs.2⟩)
      (fun _ _ ↦ by rw [ladderFixRatePath_apply]; exact hψδ_nn _)
      (fun _ _ ↦ by rw [ladderFixRatePath_apply]; exact hψδ_le _)
      (fun s hs ↦ hψ_nn _ (harg_nn s hs))
    have hbdd_D : BddAbove ((fun r : ℝ≥0 ↦
        |knowledgeStock δ T r ω - κ * cumSearchingMass S_ind (r : ℝ)|) '' Icc 0 T) :=
      (isBounded_image_of_isCadlag_of_isCompact (hD_cad ω) isCompact_Icc).bddAbove
    have hint_le : ∫ s in t..τ, |ladderFixRatePath ψδ n₀ t τ ω s - ψFluid s| ≤
        (L : ℝ) * (2 * δ + 2 * D ω) * (τ - t) :=
      integral_le_const_mul_sub htτ
        (((intervalIntegrable_ladderFixRatePath hψδ_nn hψδ_le n₀ ω).sub hψFluid_int).abs)
        fun s hs ↦ by
          rw [ladderFixRatePath_apply]
          have hlip_s := hψ_lip.dist_le_mul (δ * ((n₀ + countIoc t τ s ω : ℕ) : ℝ))
            (mul_nonneg hδ.le (Nat.cast_nonneg _)) _ (harg_nn s hs)
          rw [Real.dist_eq, Real.dist_eq] at hlip_s
          refine hlip_s.trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg L))
          have hfin_tτ : ω (Set.Ioc t τ) < ∞ :=
            (measure_mono (Set.Ioc_subset_Ioc_left ht0)).trans_lt (hT_v ▸ hω_fin)
          let s' : ℝ≥0 := ⟨s, ht0.trans hs.1⟩; let t' : ℝ≥0 := ⟨t, ht0⟩
          have hcnt_diff : poissonCountAt T s' ω - poissonCountAt T t' ω =
              (ω (Set.Ioc t s)).toReal := by
            have hs'_v : (s' : ℝ) = s := rfl; have ht'_v : (t' : ℝ) = t := rfl
            rw [poissonCountAt_apply, poissonCountAt_apply,
              ite_eq_left_iff.mpr fun h ↦ absurd hω_fin h,
              ite_eq_left_iff.mpr fun h ↦ absurd hω_fin h, hs'_v, ht'_v, hT_v, min_eq_left hs.2,
              min_eq_left htτ, (Set.Ioc_union_Ioc_eq_Ioc ht0 hs.1).symm,
              measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
              ENNReal.toReal_add ((measure_mono (Set.Ioc_subset_Ioc_right htτ)).trans_lt hω_fin).ne
                ((measure_mono (Set.Ioc_subset_Ioc ht0 hs.2)).trans_lt hω_fin).ne]; ring
          set d1 := δ * (n₀ : ℝ) - K
          set d2 := δ * ((countIoc t τ s ω : ℝ) - (poissonCountAt T s' ω - poissonCountAt T t' ω))
          set d3 := knowledgeStock δ T s' ω - κ * cumSearchingMass S s
          set d4 := knowledgeStock δ T t' ω - κ * cumSearchingMass S t
          have hd1 : |d1| ≤ δ := abs_le.mpr
            ⟨by linarith [(div_lt_iff₀' hδ).mp (Nat.lt_floor_add_one (K / δ))],
             by linarith [(le_div_iff₀' hδ).mp (Nat.floor_le (div_nonneg hK hδ.le))]⟩
          have hd2 : |d2| ≤ δ := by
            have hfl : |(countIoc t τ s ω : ℝ) -
                (poissonCountAt T s' ω - poissonCountAt T t' ω)| ≤ 1 := by
              rw [countIoc_apply, ite_eq_left_iff.mpr fun h ↦ absurd hfin_tτ h,
                min_eq_left hs.2, hcnt_diff]
              have h1 : (⌊(ω (Set.Ioc t s)).toNNReal⌋₊ : ℝ) ≤ (ω (Set.Ioc t s)).toNNReal := by
                exact_mod_cast Nat.floor_le (bot_le : (0 : ℝ≥0) ≤ _)
              have h2 : ((ω (Set.Ioc t s)).toNNReal : ℝ) <
                  (⌊(ω (Set.Ioc t s)).toNNReal⌋₊ : ℝ) + 1 := by
                exact_mod_cast Nat.lt_floor_add_one (ω (Set.Ioc t s)).toNNReal
              change |(⌊(ω (Set.Ioc t s)).toNNReal⌋₊ : ℝ) - ((ω (Set.Ioc t s)).toNNReal : ℝ)| ≤ 1
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            dsimp only [d2]; rw [abs_mul, abs_of_pos hδ]
            exact (mul_le_mul_of_nonneg_left hfl hδ.le).trans_eq (mul_one δ)
          have hd3 : |d3| ≤ D ω := by
            dsimp only [d3]; rw [← cumSearchingMass_indicator_eq (ht0.trans hs.1) hs.2]
            exact le_csSup hbdd_D ⟨s', ⟨bot_le, NNReal.coe_le_coe.mp hs.2⟩, rfl⟩
          have hd4 : |d4| ≤ D ω := by
            dsimp only [d4]; rw [← cumSearchingMass_indicator_eq ht0 htτ]
            exact le_csSup hbdd_D ⟨t', ⟨bot_le, NNReal.coe_le_coe.mp htτ⟩, rfl⟩
          rw [show δ * ((n₀ + countIoc t τ s ω : ℕ) : ℝ) -
              (K + κ * (cumSearchingMass S s - cumSearchingMass S t)) = (d1 + d2 + d3) - d4 by
            dsimp only [d1, d2, d3, d4]; push_cast; simp only [knowledgeStock_apply]; ring]
          linarith [abs_sub (d1 + d2 + d3) d4, abs_add_le (d1 + d2) d3, abs_add_le d1 d2]
    exact hsub.trans ((mul_le_mul_of_nonneg_left hint_le hC_lip_nn).trans_eq (by ring))
  have hlln : ∫ ω, (D ω) ^ 2 ∂P ≤ 4 * δ * κ * cumSearchingMass S τ := by
    rw [show P = stockLaw S_ind κ δ T from (stockLaw_def S_ind κ δ T).symm]
    have h := lem_lln (measurable_indicator_Ioc_of_continuousOn hS_cont)
      (fun u _ ↦ hS_ind_nn u) hS_ind_bdd hκ hδ
    rw [hT_v] at h; rwa [cumSearchingMass_indicator_eq hτ0 le_rfl] at h
  have hD_mean : ∫ ω, D ω ∂P ≤ 2 * Real.sqrt (δ * κ * cumSearchingMass S τ) :=
    ((integral_le_sqrt_integral_sq hD_int hD_memLp.integrable_sq).trans
      (Real.sqrt_le_sqrt hlln)).trans_eq (by
        rw [show 4 * δ * κ * cumSearchingMass S τ =
            (2 ^ 2) * (δ * κ * cumSearchingMass S τ) by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)])
  rw [hX_eq, show (∫ ω, Fω ω ∂P) - Ffl = ∫ ω, (Fω ω - Ffl) ∂P by
    rw [integral_sub hF_int (integrable_const _), integral_const, probReal_univ, one_smul]]
  have hmono := (show |∫ ω, (Fω ω - Ffl) ∂P| ≤ ∫ ω, |Fω ω - Ffl| ∂P by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ Fω ω - Ffl)).trans
    (integral_mono_ae (hF_int.sub (integrable_const _)).abs
      (((integrable_const _).add (hD_int.const_mul 2)).const_mul _) hae_diff)
  simp only [Pi.add_apply] at hmono
  rw [integral_const_mul, integral_add (integrable_const _) (hD_int.const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left (by linarith)
    (mul_nonneg (mul_nonneg hC_lip_nn (NNReal.coe_nonneg L)) (sub_nonneg.mpr htτ)))

/-- **Proposition `prop:conv` (`X`)**: the attacker value on the `δ`-ladder at rung `⌊K / δ⌋₊`
converges as `δ → 0+` to the fluid attacker value with `ψ_s = ψ (K + κ (Σ_s - Σ_t))`. -/
theorem prop_conv_X {Att M ψ : ℝ → ℝ} {ψMax π η a ε h K κ θ t τ : ℝ} {L : ℝ≥0}
    (ht0 : 0 ≤ t) (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc 0 τ)) (hM : ContinuousOn M (Icc 0 τ))
    (hAtt_nn : ∀ u ∈ Icc 0 τ, 0 ≤ Att u)
    (hS_nn : ∀ u ∈ Icc 0 τ, 0 ≤ ladderSearchingMass Att M θ u)
    (hψ_nn : ∀ x ≥ 0, 0 ≤ ψ x) (hψ_le : ∀ x ≥ 0, ψ x ≤ ψMax)
    (hψ_lip : LipschitzOnWith L ψ (Ici 0))
    (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hη : 0 ≤ η) (ha : 0 ≤ a) :
    Tendsto
      (fun δ ↦ infLadderX Att M (fun n ↦ ψ (δ * n)) ψMax π η a ε h (κ / δ) θ ⌊K / δ⌋₊ t τ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (fluidAttackerValue Att M
        (fun s ↦ ψ (K + κ * (cumSearchingMass (ladderSearchingMass Att M θ) s -
          cumSearchingMass (ladderSearchingMass Att M θ) t))) π η a ε h t τ)) := by
  obtain ⟨Amax, _, hAmax⟩ := exists_nonneg_abs_bound hAtt
  obtain ⟨Mmax, _, hM_bd⟩ := exists_nonneg_abs_bound hM
  let S := ladderSearchingMass Att M θ
  let Kconst : ℝ := (|(1 - π) * h| + |h| +
    ((ψMax + a * Amax) * |h| + |ε * a * (π * h)| * Mmax) * (τ - t)) * (L : ℝ) * (τ - t)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hup : Tendsto (fun δ : ℝ ↦ Kconst * (2 * δ + 4 * Real.sqrt (δ * κ * cumSearchingMass S τ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous
        (fun δ : ℝ ↦ Kconst * (2 * δ + 4 * Real.sqrt (δ * κ * cumSearchingMass S τ))) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [Real.norm_eq_abs]
  exact prop_conv_X_bound ht0 htτ hδ hAtt hM hAtt_nn (fun u hu ↦ (le_abs_self _).trans (hAmax u hu))
    hM_bd hS_nn hψ_nn hψ_le hψ_lip hK hκ hη ha

/-- **Proposition `prop:conv` (`W`)**: the non-attacker value on the `δ`-ladder at rung `⌊K / δ⌋₊`
converges (identically) as `δ → 0+` to `nonAttackerValue`. -/
theorem prop_conv_W (Att : ℝ → ℝ) (π a h K t τ : ℝ) :
    Tendsto (fun δ ↦ infLadderW Att π a h ⌊K / δ⌋₊ t τ)
      (𝓝[>] (0 : ℝ)) (𝓝 (nonAttackerValue Att π a h t τ)) := by
  simp only [infLadderW_apply]; exact tendsto_const_nhds

/-- **Proposition `prop:conv` (`G`)**: the attack gain on the `δ`-ladder at rung `⌊K / δ⌋₊`
converges as `δ → 0+` to the fluid attack gain with `ψ_s = ψ (K + κ (Σ_s - Σ_t))`. -/
theorem prop_conv_G {Att M ψ : ℝ → ℝ} {ψMax π η a ε h K κ θ t τ : ℝ} {L : ℝ≥0}
    (ht0 : 0 ≤ t) (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc 0 τ)) (hM : ContinuousOn M (Icc 0 τ))
    (hAtt_nn : ∀ u ∈ Icc 0 τ, 0 ≤ Att u)
    (hS_nn : ∀ u ∈ Icc 0 τ, 0 ≤ ladderSearchingMass Att M θ u)
    (hψ_nn : ∀ x ≥ 0, 0 ≤ ψ x) (hψ_le : ∀ x ≥ 0, ψ x ≤ ψMax)
    (hψ_lip : LipschitzOnWith L ψ (Ici 0))
    (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hη : 0 ≤ η) (ha : 0 ≤ a) :
    Tendsto
      (fun δ ↦ infLadderG Att M (fun n ↦ ψ (δ * n)) ψMax π η a ε h (κ / δ) θ ⌊K / δ⌋₊ t τ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (fluidAttackGain Att M
        (fun s ↦ ψ (K + κ * (cumSearchingMass (ladderSearchingMass Att M θ) s -
          cumSearchingMass (ladderSearchingMass Att M θ) t))) π η a ε h t τ)) := by
  simp only [infLadderG_apply, fluidAttackGain_apply]
  exact (prop_conv_X ht0 htτ hAtt hM hAtt_nn hS_nn hψ_nn hψ_le hψ_lip hK hκ hη ha).sub
    tendsto_const_nhds

end PropConv

/-! ### 4. Fluid Model Prose Corollaries (`§9.4`) -/

section FluidConsequences

/-- At `θ = 0` and zero attack mass `Att ≡ 0`, the searching mass vanishes identically, so the
fluid attack gain with `ψ_s = ψ (κ Σ_s)` reduces to the base-model `attackGain` at `ψ 0`. -/
theorem fluid_onset_zero_theta (M ψ : ℝ → ℝ) (π η a ε h κ t τ : ℝ) :
    fluidAttackGain (fun _ ↦ 0) M
      (fun s ↦ ψ (κ * cumSearchingMass (ladderSearchingMass (fun _ ↦ 0) M 0) s))
      π η a ε h t τ =
    attackGain (fun _ ↦ 0) M π (ψ 0) η a ε h t τ := by
  have hpath : (fun s ↦ ψ (κ * cumSearchingMass (ladderSearchingMass (fun _ ↦ 0) M 0) s)) =
      fun _ ↦ ψ 0 := by ext s; simp [cumSearchingMass_apply]
  rw [hpath, fluidAttackGain_const_eq]

/-- If `ψ` is nondecreasing on `[0, ∞)` and the searching mass `S ≥ 0` is interval-integrable on
`[0, τ]`, then the fluid fix-rate trajectory `s ↦ ψ (K + κ Σ_s)` is nondecreasing on `[0, τ]`. -/
theorem monotoneOn_fluidFixRate {ψ S : ℝ → ℝ} {K κ τ : ℝ} (hτ0 : 0 ≤ τ)
    (hψ : MonotoneOn ψ (Ici 0)) (hK : 0 ≤ K) (hκ : 0 ≤ κ)
    (hS_int : IntervalIntegrable S volume 0 τ)
    (hS_nn : ∀ u ∈ Icc 0 τ, 0 ≤ S u) :
    MonotoneOn (fun s ↦ ψ (K + κ * cumSearchingMass S s)) (Icc 0 τ) := by
  intro s₁ hs₁ s₂ hs₂ h12
  have hcum₁ : 0 ≤ cumSearchingMass S s₁ := by
    rw [cumSearchingMass_apply]
    exact intervalIntegral.integral_nonneg hs₁.1 fun u hu ↦ hS_nn u ⟨hu.1, hu.2.trans hs₁.2⟩
  have hcum_le : cumSearchingMass S s₁ ≤ cumSearchingMass S s₂ := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hS_int.mono_set (uIcc_of_le hτ0 ▸ uIcc_subset_Icc (left_mem_Icc.mpr hτ0) hs₁))
      (hS_int.mono_set (uIcc_of_le hτ0 ▸ uIcc_subset_Icc hs₁ hs₂))
    rw [cumSearchingMass_apply, cumSearchingMass_apply, ← hadd]
    exact le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg h12 fun u hu ↦ hS_nn u ⟨hs₁.1.trans hu.1, hu.2.trans hs₂.2⟩)
  exact hψ (add_nonneg hK (mul_nonneg hκ hcum₁))
    (add_nonneg hK (mul_nonneg hκ (hcum₁.trans hcum_le)))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcum_le hκ))

end FluidConsequences

end Papers.arxiv_2610_00902
