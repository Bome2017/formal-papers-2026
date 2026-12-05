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

public import Papers.arxiv_2610_00902.Defs
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.Monotone
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.MaximalInequality.L2
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Knowledge Stock LLN, Time-Varying Fluid Model, and Hill Profile (`arXiv:2610.00902`)

Formalization of `§9.4` (`sec:fluid`) and Appendix B.2 (`app:ladder`) of
`huggingface-mfg-v4.tex` under standard Lean axioms:

* **Inhomogeneous Poisson counting process and `lem:lln`**: intensity measure
  `inhomIntensityMeasure`, càdlàg counting process `poissonCountAt`, compensated martingale
  `compensatedPoisson` on the canonical Poisson random measure law `Measure.poissonLaw`,
  continuous-time Doob `L²` maximal estimate via dyadic monotone convergence from
  `MeasureTheory.Submartingale.integral_sq_partialSups_le`, and the `L²` law of large numbers
  `lem_lln` / `tendsto_lem_lln_zero` for `knowledgeStock`.
* **Time-varying fluid model (Eq. (9.4), Appendix B.2)**: `fluidLambda`, `fluidBracket`,
  `fluidAttackerValue`, `fluidAttackGain`, ODE characterization and uniqueness, the telescoping
  representation `fluidAttackGain_eq_rep`, the bracket bound `fluidAttackGain_le_integral_bracket`,
  and the threshold guarantee `fluidAttackGain_nonpos_of_le_piStarStar`.
* **Hill fix-rate profile (`§9.4`)**: `hillFixRate`, boundary and range bounds, monotonicity, and
  explicit Lipschitz regularity on `[0, ∞)`.

## Main declarations

* `Papers.arxiv_2610_00902.cumSearchingMass`, `Papers.arxiv_2610_00902.inhomIntensityMeasure`,
  `Papers.arxiv_2610_00902.poissonCountAt`, `Papers.arxiv_2610_00902.compensatedPoisson`,
  `Papers.arxiv_2610_00902.countingFiltration`,
  `Papers.arxiv_2610_00902.martingale_compensatedPoisson`,
  `Papers.arxiv_2610_00902.doob_l2_compensatedPoisson`,
  `Papers.arxiv_2610_00902.knowledgeStock`, `Papers.arxiv_2610_00902.stockLaw`,
  `Papers.arxiv_2610_00902.lem_lln`, `Papers.arxiv_2610_00902.tendsto_lem_lln_zero`.
* `Papers.arxiv_2610_00902.fluidLambda`, `Papers.arxiv_2610_00902.fluidBracket`,
  `Papers.arxiv_2610_00902.fluidAttackerValue`, `Papers.arxiv_2610_00902.fluidAttackGain`,
  `Papers.arxiv_2610_00902.hasDerivWithinAt_fluidAttackerValue`,
  `Papers.arxiv_2610_00902.eq_fluidAttackerValue_of_ode`,
  `Papers.arxiv_2610_00902.fluidAttackGain_eq_rep`,
  `Papers.arxiv_2610_00902.fluidAttackGain_le_integral_bracket`,
  `Papers.arxiv_2610_00902.fluidAttackGain_nonpos_of_le_piStarStar`.
* `Papers.arxiv_2610_00902.hillFixRate`, `Papers.arxiv_2610_00902.hillFixRate_mem_Icc`,
  `Papers.arxiv_2610_00902.monotoneOn_hillFixRate`,
  `Papers.arxiv_2610_00902.lipschitzOnWith_hillFixRate`.

## Source correspondence

`huggingface-mfg-v4.tex` (`arXiv:2610.00902`):
*  (`§9.4`, Appendix B.2): `lem_lln`, `tendsto_lem_lln_zero`.
*  (`§9.4`, Appendix B.2): `fluidLambda`, `fluidBracket`, `fluidAttackerValue`,
  `fluidAttackGain`, `fluidAttackGain_eq_rep`, `fluidAttackGain_le_integral_bracket`,
  `fluidAttackGain_nonpos_of_le_piStarStar`.
* `§9.4` Hill profile: `hillFixRate`, `hillFixRate_zero`, `hillFixRate_one`,
  `hillFixRate_mem_Icc`, `monotoneOn_hillFixRate`, `lipschitzOnWith_hillFixRate`.
-/

public section

namespace Papers.arxiv_2610_00902

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal intervalIntegral Topology

/-! ### 1. Inhomogeneous Poisson Counting Process and Law of Large Numbers (`lem:lln`) -/

section StockLLN

/-- Cumulative searching mass `\Sigma_t = \int_0^t S_u\,du`. -/
noncomputable def cumSearchingMass (S : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, S u

/-- Unfolding identity for `cumSearchingMass`. -/
theorem cumSearchingMass_def (S : ℝ → ℝ) :
    cumSearchingMass S = fun t ↦ ∫ u in (0 : ℝ)..t, S u := by rfl

/-- Pointwise unfolding lemma for `cumSearchingMass`. -/
theorem cumSearchingMass_apply (S : ℝ → ℝ) (t : ℝ) :
    cumSearchingMass S t = ∫ u in (0 : ℝ)..t, S u := by rfl

@[simp, grind =] theorem cumSearchingMass_zero (S : ℝ → ℝ) : cumSearchingMass S 0 = 0 := by
  rw [cumSearchingMass_apply, intervalIntegral.integral_same]

/-- Inhomogeneous intensity measure on `(0, T]` with Lebesgue density `lam`. -/
noncomputable def inhomIntensityMeasure (lam : ℝ → ℝ) (T : ℝ≥0) : Measure ℝ :=
  (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))).withDensity (fun s ↦ ENNReal.ofReal (lam s))

/-- Unfolding identity for `inhomIntensityMeasure`. -/
theorem inhomIntensityMeasure_def (lam : ℝ → ℝ) (T : ℝ≥0) :
    inhomIntensityMeasure lam T =
      (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))).withDensity
        (fun s ↦ ENNReal.ofReal (lam s)) := by rfl

/-- `inhomIntensityMeasure lam T` is always `SigmaFinite`. -/
instance instSigmaFiniteInhomIntensityMeasure (lam : ℝ → ℝ) (T : ℝ≥0) :
    SigmaFinite (inhomIntensityMeasure lam T) := by
  rw [inhomIntensityMeasure_def]
  exact SigmaFinite.withDensity_ofReal _

/-- For any interval-integrable intensity `lam` on `[0, T]`, `inhomIntensityMeasure lam T` is a
finite measure. -/
theorem isFiniteMeasure_inhomIntensityMeasure {lam : ℝ → ℝ} {T : ℝ≥0}
    (hlam : IntervalIntegrable lam volume 0 (T : ℝ)) :
    IsFiniteMeasure (inhomIntensityMeasure lam T) := by
  refine ⟨?_⟩
  rw [inhomIntensityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg T)).mp hlam
  exact (lintegral_mono fun s ↦ by
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt hint.2

/-- Measure of a subinterval `(s, t] ⊆ (0, T]` under `inhomIntensityMeasure lam T`. -/
theorem inhomIntensityMeasure_Ioc {lam : ℝ → ℝ} {T : ℝ≥0} {s t : ℝ}
    (hlam : IntervalIntegrable lam volume 0 (T : ℝ))
    (hlam_nn : ∀ u ∈ Set.Ioc (0 : ℝ) (T : ℝ), 0 ≤ lam u)
    (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ (T : ℝ)) :
    (inhomIntensityMeasure lam T) (Set.Ioc s t) = ENNReal.ofReal (∫ u in s..t, lam u) := by
  have hsub : Set.Ioc s t ⊆ Set.Ioc (0 : ℝ) (T : ℝ) := Set.Ioc_subset_Ioc hs0 htT
  rw [inhomIntensityMeasure_def, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
  have hint_st :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg T)).mp hlam).mono_set hsub
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioc s t)] lam :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu ↦ hlam_nn u (hsub hu))
  rw [intervalIntegral.integral_of_le hst, ofReal_integral_eq_lintegral_ofReal hint_st hnn_ae]

private lemma inhomIntensityMeasure_Ioc_toNNReal {lam : ℝ → ℝ} {T : ℝ≥0} {s t : ℝ}
    (hlam : IntervalIntegrable lam volume 0 (T : ℝ))
    (hlam_nn : ∀ u ∈ Set.Ioc (0 : ℝ) (T : ℝ), 0 ≤ lam u)
    (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ (T : ℝ)) :
    (((inhomIntensityMeasure lam T) (Set.Ioc s t)).toNNReal : ℝ) = ∫ u in s..t, lam u := by
  have hnn : 0 ≤ ∫ u in s..t, lam u := by
    rw [intervalIntegral.integral_of_le hst]
    exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦
      hlam_nn u (Set.Ioc_subset_Ioc hs0 htT hu)
  change ((inhomIntensityMeasure lam T) (Set.Ioc s t)).toReal = _
  rw [inhomIntensityMeasure_Ioc hlam hlam_nn hs0 hst htT, ENNReal.toReal_ofReal hnn]

/-- Counting process `n_t(ω)` on `Measure ℝ`, totalized to `0` on the null event
`ω (Ioc 0 T) = ∞` so every sample path is càdlàg. -/
noncomputable def poissonCountAt (T : ℝ≥0) (t : ℝ≥0) (ω : Measure ℝ) : ℝ :=
  if ω (Set.Ioc (0 : ℝ) (T : ℝ)) < ∞ then
    (ω (Set.Ioc (0 : ℝ) (min (t : ℝ) (T : ℝ)))).toReal
  else 0

/-- Unfolding identity for `poissonCountAt`. -/
theorem poissonCountAt_def (T : ℝ≥0) :
    poissonCountAt T = fun t ω ↦
      if ω (Set.Ioc (0 : ℝ) (T : ℝ)) < ∞ then
        (ω (Set.Ioc (0 : ℝ) (min (t : ℝ) (T : ℝ)))).toReal
      else 0 := by rfl

/-- Pointwise unfolding lemma for `poissonCountAt`. -/
theorem poissonCountAt_apply (T : ℝ≥0) (t : ℝ≥0) (ω : Measure ℝ) :
    poissonCountAt T t ω =
      if ω (Set.Ioc (0 : ℝ) (T : ℝ)) < ∞ then
        (ω (Set.Ioc (0 : ℝ) (min (t : ℝ) (T : ℝ)))).toReal
      else 0 := by rfl

@[simp, grind =] theorem poissonCountAt_zero (T : ℝ≥0) (ω : Measure ℝ) :
    poissonCountAt T 0 ω = 0 := by
  simp [poissonCountAt_apply]

private lemma measurable_poissonCountAt (T t : ℝ≥0) : Measurable (poissonCountAt T t) := by
  classical
  have hfin : MeasurableSet {ω : Measure ℝ | ω (Set.Ioc (0 : ℝ) (T : ℝ)) < ∞} :=
    measurableSet_lt (Measure.measurable_coe measurableSet_Ioc) measurable_const
  have hmeas : Measurable fun ω : Measure ℝ ↦
      if ω (Set.Ioc (0 : ℝ) (T : ℝ)) < ∞ then
        (ω (Set.Ioc (0 : ℝ) (min (t : ℝ) (T : ℝ)))).toReal
      else 0 :=
    (ENNReal.measurable_toReal.comp (Measure.measurable_coe measurableSet_Ioc)).ite hfin
      measurable_const
  convert hmeas using 1
  ext ω
  rw [poissonCountAt_apply]

private lemma monotone_poissonCountAt (T : ℝ≥0) (ω : Measure ℝ) :
    Monotone (fun t : ℝ≥0 ↦ poissonCountAt T t ω) := by
  intro s t hst
  dsimp only
  rw [poissonCountAt_apply, poissonCountAt_apply]
  split_ifs with hfin
  · have hsub : Set.Ioc (0 : ℝ) (min (s : ℝ) (T : ℝ)) ⊆ Set.Ioc (0 : ℝ) (min (t : ℝ) (T : ℝ)) :=
      Set.Ioc_subset_Ioc_right (min_le_min_right (T : ℝ) (NNReal.coe_le_coe.mpr hst))
    have hlt : ω (Set.Ioc (0 : ℝ) (min (t : ℝ) (T : ℝ))) < ∞ :=
      (measure_mono (Set.Ioc_subset_Ioc_right (min_le_right _ _))).trans_lt hfin
    exact ENNReal.toReal_mono hlt.ne (measure_mono hsub)
  · exact le_rfl

/-- Every sample path `t ↦ poissonCountAt T t ω` is càdlàg on `ℝ≥0`. -/
theorem isCadlag_poissonCountAt (T : ℝ≥0) (ω : Measure ℝ) :
    IsCadlag (fun t : ℝ≥0 ↦ poissonCountAt T t ω) := by
  have hmono := monotone_poissonCountAt T ω
  refine ⟨fun t ↦ ?_, fun t ↦ ⟨sSup ((fun s : ℝ≥0 ↦ poissonCountAt T s ω) '' Iio t),
    hmono.tendsto_nhdsLT t⟩⟩
  rw [ContinuousWithinAt]
  by_cases hfin : ω (Set.Ioc (0 : ℝ) (T : ℝ)) < ∞
  · have hlim := hmono.tendsto_nhdsGT t
    suffices hsInf : sInf ((fun s : ℝ≥0 ↦ poissonCountAt T s ω) '' Ioi t) = poissonCountAt T t ω by
      rwa [hsInf] at hlim
    refine le_antisymm ?_ (le_csInf ⟨poissonCountAt T (t + 1) ω, t + 1, lt_add_one t, rfl⟩
      fun _ ⟨_, hs, h⟩ ↦ h ▸ hmono hs.le)
    let A : ℕ → Set ℝ := fun n ↦ Set.Ioc (0 : ℝ) (min ((t : ℝ) + ((n : ℝ) + 1)⁻¹) (T : ℝ))
    have hA_anti : Antitone A := fun m n hmn ↦ Set.Ioc_subset_Ioc_right <|
      min_le_min_right (T : ℝ) <| add_le_add_right (inv_anti₀ (by positivity) (by gcongr)) (t : ℝ)
    have hA_fin : ∃ n, ω (A n) ≠ ∞ :=
      ⟨0, ((measure_mono (Set.Ioc_subset_Ioc_right (min_le_right _ _))).trans_lt hfin).ne⟩
    have hA_inter : ⋂ n, A n = Set.Ioc (0 : ℝ) (min (t : ℝ) (T : ℝ)) := by
      ext x
      simp only [Set.mem_iInter, A, Set.mem_Ioc, le_min_iff]
      refine ⟨fun hx ↦ ⟨(hx 0).1, le_of_forall_pos_le_add fun ε hε ↦ ?_, (hx 0).2.2⟩,
        fun hx n ↦ ⟨hx.1, by linarith [hx.2.1, show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity],
          hx.2.2⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      linarith [(hx n).2.1, show ((n : ℝ) + 1)⁻¹ < ε by simpa [one_div] using hn]
    have hmeas_tend : Tendsto (fun n ↦ ω (A n)) atTop
        (𝓝 (ω (Set.Ioc (0 : ℝ) (min (t : ℝ) (T : ℝ))))) := by
      rw [← hA_inter]
      exact tendsto_measure_iInter_atTop
        (fun _ ↦ measurableSet_Ioc.nullMeasurableSet) hA_anti hA_fin
    have hlt_t : ω (Set.Ioc (0 : ℝ) (min (t : ℝ) (T : ℝ))) ≠ ∞ :=
      ((measure_mono (Set.Ioc_subset_Ioc_right (min_le_right _ _))).trans_lt hfin).ne
    have hreal_tend : Tendsto (fun n ↦ (ω (A n)).toReal) atTop (𝓝 (poissonCountAt T t ω)) := by
      simp only [poissonCountAt_apply, hfin, ↓reduceIte]
      exact (ENNReal.continuousAt_toReal hlt_t).tendsto.comp hmeas_tend
    refine ge_of_tendsto hreal_tend (Eventually.of_forall fun n ↦ ?_)
    let s_n : ℝ≥0 := t + ⟨((n : ℝ) + 1)⁻¹, by positivity⟩
    have hs_gt : t < s_n := by
      change (t : ℝ) < (t : ℝ) + ((n : ℝ) + 1)⁻¹
      linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
    have hval : poissonCountAt T s_n ω = (ω (A n)).toReal := by
      simp only [poissonCountAt_apply, hfin, ↓reduceIte]; rfl
    rw [← hval]
    exact csInf_le (hmono.map_bddBelow bddBelow_Ioi) ⟨s_n, hs_gt, rfl⟩
  · simp only [poissonCountAt_apply, hfin, ↓reduceIte]
    exact tendsto_const_nhds

/-- Under the canonical Poisson law with integrable intensity `lam`, `poissonCountAt T t` agrees
almost surely with `(ω (Ioc 0 t)).toReal` for all `t ≤ T`. -/
theorem poissonCountAt_ae_eq {lam : ℝ → ℝ} {T t : ℝ≥0}
    (hlam : IntervalIntegrable lam volume 0 (T : ℝ)) (htT : t ≤ T) :
    ∀ᵐ ω ∂(inhomIntensityMeasure lam T).poissonLaw,
      poissonCountAt T t ω = (ω (Set.Ioc (0 : ℝ) (t : ℝ))).toReal := by
  have : IsFiniteMeasure (inhomIntensityMeasure lam T) := isFiniteMeasure_inhomIntensityMeasure hlam
  have hPRM := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (inhomIntensityMeasure lam T)
  have hlt : (inhomIntensityMeasure lam T) (Set.Ioc (0 : ℝ) (T : ℝ)) < ∞ :=
    measure_lt_top (inhomIntensityMeasure lam T) _
  filter_upwards [hPRM.ae_lt_top measurableSet_Ioc hlt] with ω hω
  dsimp only [id_eq] at hω
  simp only [poissonCountAt_apply, hω, ↓reduceIte, min_eq_left (NNReal.coe_le_coe.mpr htT)]

/-- Compensated counting process `m_t(ω) = n_t(ω) - \int_0^{t \wedge T} \lambda_u\,du`. -/
noncomputable def compensatedPoisson (lam : ℝ → ℝ) (T : ℝ≥0) (t : ℝ≥0) (ω : Measure ℝ) : ℝ :=
  poissonCountAt T t ω - ∫ u in (0 : ℝ)..(min (t : ℝ) (T : ℝ)), lam u

/-- Unfolding identity for `compensatedPoisson`. -/
theorem compensatedPoisson_def (lam : ℝ → ℝ) (T : ℝ≥0) :
    compensatedPoisson lam T = fun t ω ↦
      poissonCountAt T t ω - ∫ u in (0 : ℝ)..(min (t : ℝ) (T : ℝ)), lam u := by rfl

/-- Pointwise unfolding lemma for `compensatedPoisson`. -/
theorem compensatedPoisson_apply (lam : ℝ → ℝ) (T : ℝ≥0) (t : ℝ≥0) (ω : Measure ℝ) :
    compensatedPoisson lam T t ω =
      poissonCountAt T t ω - ∫ u in (0 : ℝ)..(min (t : ℝ) (T : ℝ)), lam u := by rfl

@[simp, grind =] theorem compensatedPoisson_zero (lam : ℝ → ℝ) (T : ℝ≥0) (ω : Measure ℝ) :
    compensatedPoisson lam T 0 ω = 0 := by
  simp [compensatedPoisson_apply]

/-- Every sample path of `compensatedPoisson lam T` is càdlàg on `ℝ≥0`. -/
theorem isCadlag_compensatedPoisson {lam : ℝ → ℝ} {T : ℝ≥0}
    (hlam : IntervalIntegrable lam volume 0 (T : ℝ)) (ω : Measure ℝ) :
    IsCadlag (fun t : ℝ≥0 ↦ compensatedPoisson lam T t ω) := by
  have hprim : ContinuousOn (fun r ↦ ∫ u in (0 : ℝ)..r, lam u) (Set.Icc (0 : ℝ) (T : ℝ)) := by
    simpa [uIcc_of_le (NNReal.coe_nonneg T)] using
      intervalIntegral.continuousOn_primitive_interval' hlam left_mem_uIcc
  have hcomp : Continuous (fun t : ℝ≥0 ↦ ∫ u in (0 : ℝ)..(min (t : ℝ) (T : ℝ)), lam u) :=
    hprim.comp_continuous (NNReal.continuous_coe.min continuous_const)
      fun t ↦ ⟨le_min (NNReal.coe_nonneg t) (NNReal.coe_nonneg T), min_le_right _ _⟩
  exact (isCadlag_poissonCountAt T ω).sub hcomp.isCadlag

/-- Natural filtration on `Measure ℝ` generated by `{poissonCountAt T s | s ≤ t}`. -/
noncomputable def countingFiltration (T : ℝ≥0) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Measure ℝ)) where
  seq t := ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (poissonCountAt T s) inferInstance
  mono' _ _ hst := iSup₂_mono' fun s hs ↦ ⟨s, hs.trans hst, le_rfl⟩
  le' _ := iSup₂_le fun s _ ↦ (measurable_poissonCountAt T s).comap_le

private lemma measurable_restrict_set {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (fun ω : Measure ℝ ↦ ω.restrict s) :=
  Measure.measurable_measure.mpr fun t ht ↦ by
    simp only [Measure.restrict_apply ht]
    exact Measure.measurable_coe (ht.inter hs)

private lemma hasLaw_eval_toReal {lam : ℝ → ℝ} {T : ℝ≥0} {A : Set ℝ}
    (hlam : IntervalIntegrable lam volume 0 (T : ℝ)) (hA : MeasurableSet A) :
    HasLaw (fun ω : Measure ℝ ↦ (ω A).toReal)
      ((poissonMeasure ((inhomIntensityMeasure lam T) A).toNNReal).map (Nat.cast : ℕ → ℝ))
      (inhomIntensityMeasure lam T).poissonLaw := by
  let Λ := inhomIntensityMeasure lam T
  have : IsFiniteMeasure Λ := isFiniteMeasure_inhomIntensityMeasure hlam
  have hPRM := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  have hfin : Λ A < ∞ := measure_lt_top Λ A
  have hmeas : Measurable fun ω : Measure ℝ ↦ (ω A).toReal :=
    ENNReal.measurable_toReal.comp (Measure.measurable_coe hA)
  have hae : (fun ω : Measure ℝ ↦ (ω A).toReal) =ᵐ[Λ.poissonLaw]
      fun ω : Measure ℝ ↦ ((⌊(ω A).toNNReal⌋₊ : ℕ) : ℝ) := by
    filter_upwards [hPRM.ae_natCast_natFloor_eq hA hfin] with ω hω
    dsimp only [id_eq] at hω
    conv_lhs => rw [← hω]
    exact ENNReal.toReal_natCast _
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [Measure.map_congr hae]
  have hfloor : HasLaw (fun ω : Measure ℝ ↦ ⌊(ω A).toNNReal⌋₊)
      (poissonMeasure (Λ A).toNNReal) Λ.poissonLaw := by
    simpa only [id_eq] using hPRM.hasLaw_natFloor hA hfin
  have hfloor_meas : Measurable fun ω : Measure ℝ ↦ ⌊(ω A).toNNReal⌋₊ :=
    (Nat.measurable_floor.comp ENNReal.measurable_toNNReal).comp (Measure.measurable_coe hA)
  change Λ.poissonLaw.map ((Nat.cast : ℕ → ℝ) ∘ fun ω : Measure ℝ ↦ ⌊(ω A).toNNReal⌋₊) = _
  rw [← Measure.map_map Measurable.of_discrete hfloor_meas, hfloor.map_eq]

private lemma memLp_eval_toReal {lam : ℝ → ℝ} {T : ℝ≥0} {A : Set ℝ}
    (hlam : IntervalIntegrable lam volume 0 (T : ℝ)) (hA : MeasurableSet A) :
    MemLp (fun ω : Measure ℝ ↦ (ω A).toReal) 2 (inhomIntensityMeasure lam T).poissonLaw := by
  have hlaw := hasLaw_eval_toReal hlam hA
  have hmeas : Measurable fun ω : Measure ℝ ↦ (ω A).toReal :=
    ENNReal.measurable_toReal.comp (Measure.measurable_coe hA)
  have hbase : MemLp id (2 : ℝ≥0)
      ((poissonMeasure ((inhomIntensityMeasure lam T) A).toNNReal).map (Nat.cast : ℕ → ℝ)) :=
    TauCeti.Probability.memLp_id_map_cast_poissonMeasure _ 2
  rw [← hlaw.map_eq, show ((2 : ℝ≥0) : ℝ≥0∞) = 2 by norm_num] at hbase
  exact (memLp_map_measure_iff hbase.aestronglyMeasurable hmeas.aemeasurable).mp hbase

private lemma exists_restrict_measurable_ae_eq {T s : ℝ≥0} {B : Set (Measure ℝ)}
    (hB : MeasurableSet[countingFiltration T s] B) :
    ∃ U' : Set (Measure ℝ), MeasurableSet U' ∧
      B ∩ {ω : Measure ℝ | ω (Set.Ioc (0 : ℝ) (T : ℝ)) < ∞} =
        ((fun ω : Measure ℝ ↦ ω.restrict (Set.Ioc (0 : ℝ) (min (s : ℝ) (T : ℝ)))) ⁻¹' U') ∩
          {ω : Measure ℝ | ω (Set.Ioc (0 : ℝ) (T : ℝ)) < ∞} := by
  let s' : ℝ := min (s : ℝ) (T : ℝ)
  let E : Set (Measure ℝ) := {ω : Measure ℝ | ω (Set.Ioc (0 : ℝ) (T : ℝ)) < ∞}
  let rest : Measure ℝ → Measure ℝ := fun ω ↦ ω.restrict (Set.Ioc (0 : ℝ) s')
  have hφ_meas : ∀ r : ℝ≥0,
      Measurable fun ν : Measure ℝ ↦ (ν (Set.Ioc (0 : ℝ) (min (r : ℝ) (T : ℝ)))).toReal :=
    fun _ ↦ ENNReal.measurable_toReal.comp (Measure.measurable_coe measurableSet_Ioc)
  have hle : countingFiltration T s ≤
      { MeasurableSet' := fun A ↦ ∃ U', MeasurableSet U' ∧ A ∩ E = (rest ⁻¹' U') ∩ E
        measurableSet_empty := ⟨∅, MeasurableSet.empty, by simp⟩
        measurableSet_compl := fun A ⟨U', hU', heq⟩ ↦ ⟨U'ᶜ, hU'.compl, by
          ext ω
          have hiff : ω ∈ A ∩ E ↔ ω ∈ (rest ⁻¹' U') ∩ E := by rw [heq]
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage] at hiff ⊢
          tauto⟩
        measurableSet_iUnion := fun f hf ↦ by
          choose g hg heq using hf
          refine ⟨⋃ n, g n, MeasurableSet.iUnion hg, ?_⟩
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage]
          refine ⟨fun ⟨⟨n, hfn⟩, hωE⟩ ↦ ⟨⟨n, ((Set.ext_iff.mp (heq n) ω).mp ⟨hfn, hωE⟩).1⟩, hωE⟩,
            fun ⟨⟨n, hgn⟩, hωE⟩ ↦ ⟨⟨n, ((Set.ext_iff.mp (heq n) ω).mpr ⟨hgn, hωE⟩).1⟩, hωE⟩⟩ } := by
    refine iSup₂_le fun r hr ↦ ?_
    rintro _ ⟨U, hU, rfl⟩
    refine ⟨(fun ν : Measure ℝ ↦ (ν (Set.Ioc (0 : ℝ) (min (r : ℝ) (T : ℝ)))).toReal) ⁻¹' U,
      hφ_meas r hU, ?_⟩
    have hsub : Set.Ioc (0 : ℝ) (min (r : ℝ) (T : ℝ)) ⊆ Set.Ioc (0 : ℝ) s' :=
      Set.Ioc_subset_Ioc_right (min_le_min_right (T : ℝ) (NNReal.coe_le_coe.mpr hr))
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, E, rest,
      Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
    · have h2' : ω (Set.Ioc (0 : ℝ) (T : ℝ)) < ∞ := h2
      simpa only [poissonCountAt_apply, h2', ↓reduceIte] using h1
    · have h2' : ω (Set.Ioc (0 : ℝ) (T : ℝ)) < ∞ := h2
      simpa only [poissonCountAt_apply, h2', ↓reduceIte]
  exact hle B hB

/-- The compensated inhomogeneous Poisson process `compensatedPoisson lam T` is a martingale with
respect to `countingFiltration T` under `(inhomIntensityMeasure lam T).poissonLaw`. -/
theorem martingale_compensatedPoisson {lam : ℝ → ℝ} {T : ℝ≥0}
    (hlam : IntervalIntegrable lam volume 0 (T : ℝ))
    (hlam_nn : ∀ u ∈ Set.Ioc (0 : ℝ) (T : ℝ), 0 ≤ lam u) :
    Martingale (compensatedPoisson lam T) (countingFiltration T)
      (inhomIntensityMeasure lam T).poissonLaw := by
  let Λ : Measure ℝ := inhomIntensityMeasure lam T
  let P : Measure (Measure ℝ) := Λ.poissonLaw
  have : IsFiniteMeasure Λ := isFiniteMeasure_inhomIntensityMeasure hlam
  have hPRM := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  have hE_ae : ∀ᵐ ω ∂P, ω (Set.Ioc (0 : ℝ) (T : ℝ)) < ∞ := by
    simpa only [id_eq] using hPRM.ae_lt_top measurableSet_Ioc (measure_lt_top Λ _)
  have hadapt : StronglyAdapted (countingFiltration T) (compensatedPoisson lam T) := fun t ↦ by
    have hm : Measurable[countingFiltration T t] (poissonCountAt T t) :=
      (comap_measurable (poissonCountAt T t)).mono
        (le_iSup₂ (f := fun r (_ : r ≤ t) ↦
          MeasurableSpace.comap (poissonCountAt T r) inferInstance) t le_rfl) le_rfl
    exact (hm.sub measurable_const).stronglyMeasurable
  have hint : ∀ t : ℝ≥0, Integrable (compensatedPoisson lam T t) P := fun t ↦ by
    have hraw := (memLp_eval_toReal hlam
      (A := Set.Ioc (0 : ℝ) (min (t : ℝ) (T : ℝ))) measurableSet_Ioc).integrable one_le_two
    have hae : poissonCountAt T t =ᵐ[P]
        fun ω : Measure ℝ ↦ (ω (Set.Ioc (0 : ℝ) (min (t : ℝ) (T : ℝ)))).toReal := by
      filter_upwards [hE_ae] with ω hω
      simp only [poissonCountAt_apply, hω, ↓reduceIte]
    exact (hraw.congr hae.symm).sub (integrable_const _)
  refine ⟨hadapt, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((countingFiltration T).le s) (hint t)
    (fun _ _ _ ↦ (hint s).integrableOn) (fun B hB _ ↦ ?_)
    (hadapt s).aestronglyMeasurable).symm
  let s' : ℝ := min (s : ℝ) (T : ℝ)
  let t' : ℝ := min (t : ℝ) (T : ℝ)
  have hs0 : 0 ≤ s' := le_min (NNReal.coe_nonneg s) (NNReal.coe_nonneg T)
  have hst' : s' ≤ t' := min_le_min_right (T : ℝ) (NNReal.coe_le_coe.mpr hst)
  have htT' : t' ≤ (T : ℝ) := min_le_right _ _
  let Δ : Measure ℝ → ℝ := fun ω ↦ (ω (Set.Ioc s' t')).toReal - ∫ u in s'..t', lam u
  have hΔ_int : Integrable Δ P :=
    ((memLp_eval_toReal hlam measurableSet_Ioc).integrable one_le_two).sub (integrable_const _)
  have hdiff_ae :
      (fun ω ↦ compensatedPoisson lam T t ω - compensatedPoisson lam T s ω) =ᵐ[P] Δ := by
    filter_upwards [hE_ae] with ω hω
    simp only [compensatedPoisson_apply, poissonCountAt_apply, hω, ↓reduceIte, Δ]
    have hfin1 : ω (Set.Ioc (0 : ℝ) s') ≠ ∞ :=
      ((measure_mono (Set.Ioc_subset_Ioc_right (min_le_right _ _))).trans_lt hω).ne
    have hfin2 : ω (Set.Ioc s' t') ≠ ∞ :=
      ((measure_mono (Set.Ioc_subset_Ioc hs0 htT')).trans_lt hω).ne
    have hmeas_add : (ω (Set.Ioc (0 : ℝ) t')).toReal =
        (ω (Set.Ioc (0 : ℝ) s')).toReal + (ω (Set.Ioc s' t')).toReal := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc hs0 hst',
        measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
        ENNReal.toReal_add hfin1 hfin2]
    have hlam1 : IntervalIntegrable lam volume 0 s' :=
      hlam.mono_set (uIcc_of_le (NNReal.coe_nonneg T) ▸
        Set.uIcc_subset_Icc (left_mem_Icc.mpr (NNReal.coe_nonneg T)) ⟨hs0, min_le_right _ _⟩)
    have hlam2 : IntervalIntegrable lam volume s' t' :=
      hlam.mono_set (uIcc_of_le (NNReal.coe_nonneg T) ▸
        Set.uIcc_subset_Icc ⟨hs0, min_le_right _ _⟩ ⟨hs0.trans hst', htT'⟩)
    have hint_add := intervalIntegral.integral_add_adjacent_intervals hlam1 hlam2
    linarith
  have hΔ_mean : ∫ ω, Δ ω ∂P = 0 := by
    have hI := TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure
      (hasLaw_eval_toReal hlam (A := Set.Ioc s' t') measurableSet_Ioc)
    rw [integral_sub ((memLp_eval_toReal hlam measurableSet_Ioc).integrable one_le_two)
      (integrable_const _), integral_const, smul_eq_mul, probReal_univ, one_mul, hI,
      inhomIntensityMeasure_Ioc_toNNReal hlam hlam_nn hs0 hst' htT', sub_self]
  obtain ⟨U', hU', hBE⟩ := exists_restrict_measurable_ae_eq hB
  let B'set : Set (Measure ℝ) := (fun ω : Measure ℝ ↦ ω.restrict (Set.Ioc (0 : ℝ) s')) ⁻¹' U'
  have hBB'_ae : B =ᵐ[P] B'set := by
    filter_upwards [hE_ae] with ω hω
    have h := Set.ext_iff.mp hBE ω
    simp only [Set.mem_inter_iff] at h
    exact ⟨fun h1 ↦ (h.mp ⟨h1, hω⟩).1, fun h1 ↦ (h.mpr ⟨h1, hω⟩).1⟩
  have hB'_meas : MeasurableSet B'set := hU'.preimage (measurable_restrict_set measurableSet_Ioc)
  have hind_ind : IndepFun (B'set.indicator (fun _ ↦ (1 : ℝ))) Δ P := by
    have hφ : Measurable (U'.indicator (fun _ : Measure ℝ ↦ (1 : ℝ))) :=
      measurable_const.indicator hU'
    have hψ : Measurable (fun ν : Measure ℝ ↦ (ν (Set.Ioc s' t')).toReal - ∫ u in s'..t', lam u) :=
      (ENNReal.measurable_toReal.comp (Measure.measurable_coe measurableSet_Ioc)).sub
        measurable_const
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) s') (Set.Ioc s' t') := Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hind := (hPRM.indepFun_restrict (s := Set.Ioc (0 : ℝ) s') (t := Set.Ioc s' t')
      measurableSet_Ioc measurableSet_Ioc hdisj).comp hφ hψ
    have hcomp1 : (U'.indicator (fun _ ↦ (1 : ℝ))) ∘
        (fun ω : Measure ℝ ↦ ω.restrict (Set.Ioc (0 : ℝ) s')) =
        B'set.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases h : ω.restrict (Set.Ioc (0 : ℝ) s') ∈ U' <;> simp [B'set, h]
    have hcomp2 : (fun ν : Measure ℝ ↦ (ν (Set.Ioc s' t')).toReal - ∫ u in s'..t', lam u) ∘
        (fun ω : Measure ℝ ↦ ω.restrict (Set.Ioc s' t')) = Δ := by
      ext ω; simp [Δ]
    simpa only [id_eq, hcomp1, hcomp2] using hind
  have hzero : ∫ ω in B, (compensatedPoisson lam T t ω - compensatedPoisson lam T s ω) ∂P = 0 := by
    calc
      ∫ ω in B, (compensatedPoisson lam T t ω - compensatedPoisson lam T s ω) ∂P
          = ∫ ω in B, Δ ω ∂P :=
            setIntegral_congr_ae ((countingFiltration T).le s B hB) (hdiff_ae.mono fun _ h _ ↦ h)
      _ = ∫ ω in B'set, Δ ω ∂P := setIntegral_congr_set hBB'_ae
      _ = ∫ ω, B'set.indicator (fun _ ↦ (1 : ℝ)) ω * Δ ω ∂P := by
            rw [← integral_indicator hB'_meas]
            refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
            by_cases hω : ω ∈ B'set <;> simp [hω]
      _ = (∫ ω, B'set.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) * ∫ ω, Δ ω ∂P :=
            hind_ind.integral_fun_mul_eq_mul_integral
              (measurable_const.indicator hB'_meas).aestronglyMeasurable
              hΔ_int.aestronglyMeasurable
      _ = 0 := by rw [hΔ_mean, mul_zero]
  have hsub : ∫ ω in B, (compensatedPoisson lam T t ω - compensatedPoisson lam T s ω) ∂P =
      (∫ ω in B, compensatedPoisson lam T t ω ∂P) - ∫ ω in B, compensatedPoisson lam T s ω ∂P :=
    integral_sub (hint t).integrableOn (hint s).integrableOn
  linarith

/-- The absolute value of `compensatedPoisson lam T` is a nonnegative submartingale. -/
theorem submartingale_abs_compensatedPoisson {lam : ℝ → ℝ} {T : ℝ≥0}
    (hlam : IntervalIntegrable lam volume 0 (T : ℝ))
    (hlam_nn : ∀ u ∈ Set.Ioc (0 : ℝ) (T : ℝ), 0 ≤ lam u) :
    Submartingale (fun t ω ↦ |compensatedPoisson lam T t ω|) (countingFiltration T)
      (inhomIntensityMeasure lam T).poissonLaw := by
  simpa only [Real.norm_eq_abs] using (martingale_compensatedPoisson hlam hlam_nn).norm

/-- At terminal time `T`, `compensatedPoisson lam T T` lies in `L²`. -/
theorem memLp_compensatedPoisson_T {lam : ℝ → ℝ} {T : ℝ≥0}
    (hlam : IntervalIntegrable lam volume 0 (T : ℝ)) :
    MemLp (compensatedPoisson lam T T) (ENNReal.ofReal 2)
      (inhomIntensityMeasure lam T).poissonLaw := by
  rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]
  have hae : compensatedPoisson lam T T =ᵐ[(inhomIntensityMeasure lam T).poissonLaw]
      fun ω : Measure ℝ ↦
        (ω (Set.Ioc (0 : ℝ) (T : ℝ))).toReal - ∫ u in (0 : ℝ)..(T : ℝ), lam u := by
    filter_upwards [poissonCountAt_ae_eq hlam le_rfl] with ω hω
    rw [compensatedPoisson_apply, hω, min_self]
  exact ((memLp_eval_toReal hlam measurableSet_Ioc).sub (memLp_const _)).ae_eq hae.symm

/-- Exact second moment of the compensated Poisson process at time `T`:
`\E[m_T^2] = \int_0^T \lambda_u\,du`. -/
theorem integral_sq_compensatedPoisson_T {lam : ℝ → ℝ} {T : ℝ≥0}
    (hlam : IntervalIntegrable lam volume 0 (T : ℝ))
    (hlam_nn : ∀ u ∈ Set.Ioc (0 : ℝ) (T : ℝ), 0 ≤ lam u) :
    ∫ ω, (compensatedPoisson lam T T ω) ^ 2 ∂(inhomIntensityMeasure lam T).poissonLaw =
      ∫ u in (0 : ℝ)..(T : ℝ), lam u := by
  let P := (inhomIntensityMeasure lam T).poissonLaw
  have hlaw := hasLaw_eval_toReal hlam (A := Set.Ioc (0 : ℝ) (T : ℝ)) measurableSet_Ioc
  have hmean := TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hlaw
  have hvar := TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure hlaw
  have htoReal :=
    inhomIntensityMeasure_Ioc_toNNReal hlam hlam_nn le_rfl (NNReal.coe_nonneg T) le_rfl
  have hmean' : ∫ ω, (ω (Set.Ioc (0 : ℝ) (T : ℝ))).toReal ∂P =
      ∫ u in (0 : ℝ)..(T : ℝ), lam u := hmean.trans htoReal
  have hX_meas : AEMeasurable (fun ω : Measure ℝ ↦ (ω (Set.Ioc (0 : ℝ) (T : ℝ))).toReal) P :=
    (ENNReal.measurable_toReal.comp (Measure.measurable_coe measurableSet_Ioc)).aemeasurable
  have hae : (fun ω ↦ (compensatedPoisson lam T T ω) ^ 2) =ᵐ[P]
      fun ω ↦ ((ω (Set.Ioc (0 : ℝ) (T : ℝ))).toReal - ∫ u in (0 : ℝ)..(T : ℝ), lam u) ^ 2 := by
    filter_upwards [poissonCountAt_ae_eq hlam le_rfl] with ω hω
    rw [compensatedPoisson_apply, hω, min_self]
  rw [integral_congr_ae hae]
  conv_lhs => rw [← hmean']
  rw [← variance_eq_integral hX_meas, hvar, htoReal]

private noncomputable def dyadicGrid (T : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  ((min k (2 ^ n) : ℕ) : ℝ≥0) * T / (2 ^ n : ℝ≥0)

private lemma dyadicGrid_mono (T : ℝ≥0) (n : ℕ) : Monotone (dyadicGrid T n) := fun _ _ hjk ↦
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_min_right _ hjk)) bot_le) bot_le

private lemma dyadicGrid_le (T : ℝ≥0) (n k : ℕ) : dyadicGrid T n k ≤ T := by
  simp only [dyadicGrid]
  rw [div_le_iff₀ (by positivity : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n)]
  have hmin : ((min k (2 ^ n) : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ n := by
    exact_mod_cast Nat.min_le_right k (2 ^ n)
  simpa [mul_comm] using mul_le_mul_of_nonneg_right hmin (bot_le : (0 : ℝ≥0) ≤ T)

private lemma dyadicGrid_end (T : ℝ≥0) (n : ℕ) : dyadicGrid T n (2 ^ n) = T := by
  simp only [dyadicGrid, min_self, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_left₀ T (by positivity)

private lemma dyadicGrid_double (T : ℝ≥0) (n k : ℕ) :
    dyadicGrid T (n + 1) (2 * k) = dyadicGrid T n k := by
  simp only [dyadicGrid, pow_succ', Nat.mul_min_mul_left, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ≥0) ≠ 0)]

private lemma dyadicGrid_sup_eq_runningMax {f : ℝ≥0 → ℝ} (T : ℝ≥0) (hf : IsCadlag f) :
    Monotone (fun n ↦ partialSups (fun k ↦ f (dyadicGrid T n k)) (2 ^ n)) ∧
      (⨆ n, partialSups (fun k ↦ f (dyadicGrid T n k)) (2 ^ n)) =
        ProbabilityTheory.processRunningMax (fun t _ ↦ f t) T () := by
  have hmono : Monotone (fun n ↦ partialSups (fun k ↦ f (dyadicGrid T n k)) (2 ^ n)) :=
    monotone_nat_of_le_succ fun n ↦ partialSups_le _ (2 ^ n) _ fun k hk ↦ by
      rw [← dyadicGrid_double T n k]
      exact le_partialSups_of_le (fun j ↦ f (dyadicGrid T (n + 1) j)) (by rw [pow_succ']; omega)
  have hbdd_f : BddAbove (f '' Set.Icc (0 : ℝ≥0) T) :=
    (isBounded_image_of_isCadlag_of_isCompact hf isCompact_Icc).bddAbove
  have hle : ∀ n, partialSups (fun k ↦ f (dyadicGrid T n k)) (2 ^ n) ≤
      ProbabilityTheory.processRunningMax (fun t _ ↦ f t) T () := fun n ↦ by
    rw [ProbabilityTheory.processRunningMax_def]
    exact partialSups_le _ (2 ^ n) _ fun k _ ↦
      le_csSup hbdd_f ⟨dyadicGrid T n k, ⟨bot_le, dyadicGrid_le T n k⟩, rfl⟩
  have hbdd_M : BddAbove (Set.range fun n ↦ partialSups (fun k ↦ f (dyadicGrid T n k)) (2 ^ n)) :=
    ⟨_, by rintro _ ⟨n, rfl⟩; exact hle n⟩
  refine ⟨hmono, le_antisymm (ciSup_le hle) ?_⟩
  rw [ProbabilityTheory.processRunningMax_def]
  refine csSup_le ⟨f 0, 0, left_mem_Icc.mpr bot_le, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rcases eq_or_lt_of_le ht.2 with rfl | htT
  · refine le_trans ?_ (le_ciSup hbdd_M 0)
    have hT : f t = f (dyadicGrid t 0 (2 ^ 0)) := by rw [dyadicGrid_end]
    rw [hT]
    exact le_partialSups_of_le (fun k ↦ f (dyadicGrid t 0 k)) le_rfl
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_gt, hδ_sub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' htT).mp
      ((hf.isRightContinuous t) (Ioi_mem_nhds (sub_lt_self (f t) hε)))
    have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (bot_le.trans_lt htT)
    let m : ℝ≥0 := min δ T
    have htm : (t : ℝ) < (m : ℝ) := NNReal.coe_lt_coe.mpr (lt_min hδ_gt htT)
    have htend0 : Tendsto (fun n : ℕ ↦ (T : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa [one_div, div_eq_mul_inv] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul (T : ℝ))
    obtain ⟨n, hn⟩ := (htend0.eventually (gt_mem_nhds (sub_pos.mpr htm))).exists
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    let k : ℕ := Nat.floor ((t : ℝ) * (2 : ℝ) ^ n / (T : ℝ)) + 1
    have hk_gt : (t : ℝ) < (k : ℝ) * (T : ℝ) / (2 : ℝ) ^ n := by
      rw [lt_div_iff₀ h2n]
      exact (div_lt_iff₀ hT_pos).mp (by dsimp only [k]; push_cast; exact Nat.lt_floor_add_one _)
    have hk_lt : (k : ℝ) * (T : ℝ) / (2 : ℝ) ^ n < (m : ℝ) := by
      have h1 : ((k - 1 : ℕ) : ℝ) * (T : ℝ) / (2 : ℝ) ^ n ≤ (t : ℝ) := by
        rw [div_le_iff₀ h2n]
        exact (le_div_iff₀ hT_pos).mp (by dsimp only [k]; exact Nat.floor_le (by positivity))
      have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by dsimp only [k]; push_cast; ring
      rw [hk_cast, add_mul, one_mul, add_div]; linarith
    have hk_le : k ≤ 2 ^ n := by
      have h1 : (k : ℝ) * (T : ℝ) / (2 : ℝ) ^ n < (T : ℝ) :=
        hk_lt.trans_le (NNReal.coe_le_coe.mpr (min_le_right δ T))
      exact_mod_cast (by nlinarith [(div_lt_iff₀ h2n).mp h1] : (k : ℝ) < (2 : ℝ) ^ n).le
    have hval : (dyadicGrid T n k : ℝ) = (k : ℝ) * (T : ℝ) / (2 : ℝ) ^ n := by
      simp only [dyadicGrid, Nat.min_eq_left hk_le]; push_cast; ring
    have hgt : f t - ε < f (dyadicGrid T n k) := hδ_sub ⟨NNReal.coe_lt_coe.mp (hval ▸ hk_gt),
      NNReal.coe_lt_coe.mp (hval ▸ hk_lt.trans_le (NNReal.coe_le_coe.mpr (min_le_left δ T)))⟩
    have hle_sup := (le_partialSups_of_le (fun i ↦ f (dyadicGrid T n i)) hk_le).trans
      (le_ciSup hbdd_M n)
    linarith

private lemma integral_sq_processRunningMax_le_four_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {S : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hS : Submartingale S ℱ P) (hS_nn : ∀ t ω, 0 ≤ S t ω)
    (hS_cad : ∀ ω, IsCadlag (S · ω)) (hST_l2 : MemLp (S T) 2 P) :
    ∫ ω, (ProbabilityTheory.processRunningMax S T ω) ^ 2 ∂P ≤ 4 * ∫ ω, (S T ω) ^ 2 ∂P := by
  let M : ℕ → Ω → ℝ := fun n ↦ partialSups (fun k ↦ S (dyadicGrid T n k)) (2 ^ n)
  have hM_eval : ∀ n ω, M n ω = partialSups (fun k ↦ S (dyadicGrid T n k) ω) (2 ^ n) :=
    fun n ω ↦ Pi.partialSups_apply _ _ _
  have hM_mono : ∀ ω, Monotone (fun n ↦ M n ω) := fun ω ↦ by
    simpa only [hM_eval] using (dyadicGrid_sup_eq_runningMax T (hS_cad ω)).1
  have hM_sup : ∀ ω, (⨆ n, M n ω) = ProbabilityTheory.processRunningMax S T ω := fun ω ↦ by
    simpa only [hM_eval, ProbabilityTheory.processRunningMax_def] using
      (dyadicGrid_sup_eq_runningMax T (hS_cad ω)).2
  have hM_nn : ∀ n ω, 0 ≤ M n ω := fun n ω ↦ by
    rw [hM_eval]
    exact (hS_nn (dyadicGrid T n 0) ω).trans
      (le_partialSups_of_le (fun k ↦ S (dyadicGrid T n k) ω) (Nat.zero_le (2 ^ n)))
  have hM_meas : ∀ n, Measurable (M n) := fun n ↦ by
    dsimp only [M]
    rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (p := fun g : Ω → ℝ ↦ Measurable g)
      (fun _ hf _ hg ↦ hf.sup hg) fun j _ ↦
        ((hS.stronglyAdapted (dyadicGrid T n j)).mono (ℱ.le _)).measurable
  have hR_meas : Measurable (ProbabilityTheory.processRunningMax S T) := by
    have heq : ProbabilityTheory.processRunningMax S T = fun ω ↦ ⨆ n, M n ω :=
      funext fun ω ↦ (hM_sup ω).symm
    exact heq ▸ Measurable.iSup hM_meas
  have hM_sq_lint : ∀ n,
      ∫⁻ ω, ENNReal.ofReal ((M n ω) ^ 2) ∂P ≤ ENNReal.ofReal (4 * ∫ ω, (S T ω) ^ 2 ∂P) := by
    intro n
    let 𝒢 : Filtration ℕ mΩ :=
      ⟨fun k ↦ ℱ (dyadicGrid T n k), fun _ _ hjk ↦ ℱ.mono (dyadicGrid_mono T n hjk),
        fun k ↦ ℱ.le (dyadicGrid T n k)⟩
    have hsub : Submartingale (fun k ω ↦ S (dyadicGrid T n k) ω) 𝒢 P :=
      ⟨fun k ↦ hS.stronglyAdapted (dyadicGrid T n k),
        fun _ _ hjk ↦ hS.ae_le_condExp (dyadicGrid_mono T n hjk),
        fun k ↦ hS.integrable (dyadicGrid T n k)⟩
    have h2n_l2 : MemLp (fun ω ↦ S (dyadicGrid T n (2 ^ n)) ω) 2 P := by
      simpa only [dyadicGrid_end] using hST_l2
    have hdoob : ∫ ω, (M n ω) ^ 2 ∂P ≤ 4 * ∫ ω, (S T ω) ^ 2 ∂P := by
      simpa only [M, dyadicGrid_end] using
        hsub.integral_sq_partialSups_le (fun k ↦ Eventually.of_forall (hS_nn _)) (2 ^ n) h2n_l2
    have hM_l2 : Integrable (fun ω ↦ (M n ω) ^ 2) P := by
      have hmem : MemLp (M n) 2 P := by
        dsimp only [M]
        rw [partialSups_apply]
        exact Finset.sup'_induction _ _ (p := fun g : Ω → ℝ ↦ MemLp g 2 P)
          (fun _ hf _ hg ↦ hf.sup hg) fun j hj ↦
            hsub.memLp_of_le (Finset.mem_Iic.mp hj) (Eventually.of_forall (hS_nn _))
              (by norm_num) h2n_l2
      exact hmem.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hM_l2 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hdoob
  have hmono_en : ∀ ω, Monotone (fun n ↦ ENNReal.ofReal ((M n ω) ^ 2)) := fun ω m n hmn ↦
    ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith [hM_nn m ω, hM_mono ω hmn]) (hM_mono ω hmn))
  have hsup_lint : ∀ ω, ENNReal.ofReal ((ProbabilityTheory.processRunningMax S T ω) ^ 2) =
      ⨆ n, ENNReal.ofReal ((M n ω) ^ 2) := fun ω ↦ by
    have hbdd_f : BddAbove ((fun t ↦ S t ω) '' Set.Icc 0 T) :=
      (isBounded_image_of_isCadlag_of_isCompact (hS_cad ω) isCompact_Icc).bddAbove
    have hbdd_M : BddAbove (Set.range fun n ↦ M n ω) := ⟨ProbabilityTheory.processRunningMax S T ω,
      by rintro _ ⟨n, rfl⟩; dsimp only; rw [hM_eval, ProbabilityTheory.processRunningMax_def]; exact
        partialSups_le _ (2 ^ n) _ fun j _ ↦
          le_csSup hbdd_f ⟨dyadicGrid T n j, ⟨bot_le, dyadicGrid_le T n j⟩, rfl⟩⟩
    have h1 : Tendsto (fun n ↦ M n ω) atTop (𝓝 (ProbabilityTheory.processRunningMax S T ω)) := by
      rw [← hM_sup ω]; exact tendsto_atTop_ciSup (hM_mono ω) hbdd_M
    exact tendsto_nhds_unique
      ((ENNReal.continuous_ofReal.comp (continuous_pow 2)).tendsto _ |>.comp h1)
      (tendsto_atTop_iSup (hmono_en ω))
  have hlint_le : ∫⁻ ω, ENNReal.ofReal ((ProbabilityTheory.processRunningMax S T ω) ^ 2) ∂P ≤
      ENNReal.ofReal (4 * ∫ ω, (S T ω) ^ 2 ∂P) := by
    simp_rw [hsup_lint]
    have hm_en : ∀ n, Measurable (fun ω ↦ ENNReal.ofReal ((M n ω) ^ 2)) := fun n ↦
      ENNReal.measurable_ofReal.comp ((hM_meas n).pow_const 2)
    rw [lintegral_iSup hm_en (fun _ _ hmn ω ↦ hmono_en ω hmn)]
    exact iSup_le hM_sq_lint
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hR_meas.pow_const 2).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)))

/-- Continuous-time Doob `L²` maximal inequality for the compensated inhomogeneous Poisson process
via dyadic monotone convergence from `MeasureTheory.Submartingale.integral_sq_partialSups_le`. -/
theorem doob_l2_compensatedPoisson {lam : ℝ → ℝ} {T : ℝ≥0}
    (hlam : IntervalIntegrable lam volume 0 (T : ℝ))
    (hlam_nn : ∀ u ∈ Set.Ioc (0 : ℝ) (T : ℝ), 0 ≤ lam u) :
    ∫ ω, (ProbabilityTheory.processRunningMax
        (fun t ω ↦ |compensatedPoisson lam T t ω|) T ω) ^ 2
        ∂(inhomIntensityMeasure lam T).poissonLaw ≤
      4 * ∫ u in (0 : ℝ)..(T : ℝ), lam u := by
  let P := (inhomIntensityMeasure lam T).poissonLaw
  let S : ℝ≥0 → Measure ℝ → ℝ := fun t ω ↦ |compensatedPoisson lam T t ω|
  have hST_l2 : MemLp (S T) 2 P :=
    (show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num) ▸ (memLp_compensatedPoisson_T hlam).norm
  calc
    ∫ ω, (ProbabilityTheory.processRunningMax S T ω) ^ 2 ∂P
        ≤ 4 * ∫ ω, (S T ω) ^ 2 ∂P :=
          integral_sq_processRunningMax_le_four_mul
            (submartingale_abs_compensatedPoisson hlam hlam_nn) (fun _ _ ↦ abs_nonneg _)
            (fun ω ↦ (isCadlag_compensatedPoisson hlam ω).continuous_comp continuous_abs) hST_l2
    _ = 4 * ∫ ω, (compensatedPoisson lam T T ω) ^ 2 ∂P := by
          congr 1; exact integral_congr_ae (Eventually.of_forall fun _ ↦ sq_abs _)
    _ = 4 * ∫ u in (0 : ℝ)..(T : ℝ), lam u := by rw [integral_sq_compensatedPoisson_T hlam hlam_nn]

/-- Scaled knowledge stock `K^\delta_t = \delta n_t` on the `\delta`-ladder. -/
noncomputable def knowledgeStock (δ : ℝ) (T : ℝ≥0) (t : ℝ≥0) (ω : Measure ℝ) : ℝ :=
  δ * poissonCountAt T t ω

/-- Unfolding identity for `knowledgeStock`. -/
theorem knowledgeStock_def (δ : ℝ) (T : ℝ≥0) :
    knowledgeStock δ T = fun t ω ↦ δ * poissonCountAt T t ω := by rfl

/-- Pointwise unfolding lemma for `knowledgeStock`. -/
theorem knowledgeStock_apply (δ : ℝ) (T : ℝ≥0) (t : ℝ≥0) (ω : Measure ℝ) :
    knowledgeStock δ T t ω = δ * poissonCountAt T t ω := by rfl

@[simp, grind =] theorem knowledgeStock_zero (δ : ℝ) (T : ℝ≥0) (ω : Measure ℝ) :
    knowledgeStock δ T 0 ω = 0 := by
  rw [knowledgeStock_apply, poissonCountAt_zero, mul_zero]

/-- Canonical Poisson random measure law for the `\delta`-ladder counting process with intensity
`\lambda_u = (\kappa / \delta) S_u`. -/
noncomputable def stockLaw (S : ℝ → ℝ) (κ δ : ℝ) (T : ℝ≥0) : Measure (Measure ℝ) :=
  (inhomIntensityMeasure (fun u ↦ (κ / δ) * S u) T).poissonLaw

/-- Unfolding identity for `stockLaw`. -/
theorem stockLaw_def (S : ℝ → ℝ) (κ δ : ℝ) (T : ℝ≥0) :
    stockLaw S κ δ T = (inhomIntensityMeasure (fun u ↦ (κ / δ) * S u) T).poissonLaw := by rfl

private lemma intervalIntegrable_of_bounded_nonneg {S : ℝ → ℝ} {T : ℝ≥0}
    (hS_meas : Measurable S) (hS_nn : ∀ u ∈ Set.Ioc (0 : ℝ) (T : ℝ), 0 ≤ S u)
    (hS_bdd : ∃ C, ∀ u ∈ Set.Ioc (0 : ℝ) (T : ℝ), S u ≤ C) :
    IntervalIntegrable S volume 0 (T : ℝ) := by
  obtain ⟨C, hC⟩ := hS_bdd
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg T)]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hS_meas.aestronglyMeasurable (max C 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (hS_nn u hu)]
  exact (hC u hu).trans (le_max_left C 0)

/-- Law of large numbers for the knowledge stock: for a bounded measurable searching mass path
`S ≥ 0`, `κ ≥ 0`, `δ > 0`, and horizon `T : ℝ≥0`,
`\E[\sup_{t \le T} |K^\delta_t - \kappa \Sigma_t|^2] \le 4 \delta \kappa \Sigma_T`. -/
theorem lem_lln {S : ℝ → ℝ} {κ δ : ℝ} {T : ℝ≥0}
    (hS_meas : Measurable S)
    (hS_nn : ∀ u ∈ Set.Ioc (0 : ℝ) (T : ℝ), 0 ≤ S u)
    (hS_bdd : ∃ C, ∀ u ∈ Set.Ioc (0 : ℝ) (T : ℝ), S u ≤ C)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) :
    ∫ ω, (ProbabilityTheory.processRunningMax
        (fun t ω ↦ |knowledgeStock δ T t ω - κ * cumSearchingMass S (t : ℝ)|) T ω) ^ 2
        ∂(stockLaw S κ δ T) ≤
      4 * δ * κ * cumSearchingMass S (T : ℝ) := by
  let lam : ℝ → ℝ := fun u ↦ (κ / δ) * S u
  have hS_int := intervalIntegrable_of_bounded_nonneg hS_meas hS_nn hS_bdd
  have hlam_int : IntervalIntegrable lam volume 0 (T : ℝ) := hS_int.const_mul (κ / δ)
  have hlam_nn : ∀ u ∈ Set.Ioc (0 : ℝ) (T : ℝ), 0 ≤ lam u := fun u hu ↦
    mul_nonneg (div_nonneg hκ hδ.le) (hS_nn u hu)
  have hdoob := doob_l2_compensatedPoisson hlam_int hlam_nn
  have hmax_eq : ∀ ω, ProbabilityTheory.processRunningMax
      (fun t ω ↦ |knowledgeStock δ T t ω - κ * cumSearchingMass S (t : ℝ)|) T ω =
      δ * ProbabilityTheory.processRunningMax (fun t ω ↦ |compensatedPoisson lam T t ω|) T ω := by
    intro ω
    rw [ProbabilityTheory.processRunningMax_def, ProbabilityTheory.processRunningMax_def]
    have hcad : IsCadlag (fun t : ℝ≥0 ↦ |compensatedPoisson lam T t ω|) :=
      (isCadlag_compensatedPoisson hlam_int ω).continuous_comp continuous_abs
    have hbdd : BddAbove ((fun t : ℝ≥0 ↦ |compensatedPoisson lam T t ω|) '' Set.Icc 0 T) :=
      (isBounded_image_of_isCadlag_of_isCompact hcad isCompact_Icc).bddAbove
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
        |knowledgeStock δ T t ω - κ * cumSearchingMass S (t : ℝ)| =
          δ * |compensatedPoisson lam T t ω| := fun t ht ↦ by
      rw [knowledgeStock_apply, cumSearchingMass_apply, compensatedPoisson_apply,
        min_eq_left (NNReal.coe_le_coe.mpr ht.2), intervalIntegral.integral_const_mul]
      calc
        |δ * poissonCountAt T t ω - κ * ∫ u in (0 : ℝ)..(t : ℝ), S u|
            = |δ * (poissonCountAt T t ω - (κ / δ) * ∫ u in (0 : ℝ)..(t : ℝ), S u)| := by
              congr 1; have hδne : δ ≠ 0 := hδ.ne'; field_simp [hδne]
        _ = |δ| * |poissonCountAt T t ω - (κ / δ) * ∫ u in (0 : ℝ)..(t : ℝ), S u| := abs_mul _ _
        _ = δ * |poissonCountAt T t ω - (κ / δ) * ∫ u in (0 : ℝ)..(t : ℝ), S u| := by
              rw [abs_of_pos hδ]
    apply le_antisymm
    · refine csSup_le ⟨_, 0, left_mem_Icc.mpr bot_le, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [hpt t ht]
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨t, ht, rfl⟩) hδ.le
    · rw [← le_div_iff₀' hδ]
      refine csSup_le ⟨_, 0, left_mem_Icc.mpr bot_le, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [le_div_iff₀' hδ, ← hpt t ht]
      have hbdd' : BddAbove
          ((fun t : ℝ≥0 ↦ |knowledgeStock δ T t ω - κ * cumSearchingMass S (t : ℝ)|) ''
            Set.Icc 0 T) := by
        obtain ⟨M, hM⟩ := hbdd
        refine ⟨δ * M, ?_⟩
        rintro _ ⟨r, hr, rfl⟩
        dsimp only
        rw [hpt r hr]
        exact mul_le_mul_of_nonneg_left (hM ⟨r, hr, rfl⟩) hδ.le
      exact le_csSup hbdd' ⟨t, ht, rfl⟩
  rw [stockLaw_def]
  have hint_eq : ∫ ω, (ProbabilityTheory.processRunningMax
        (fun t ω ↦ |knowledgeStock δ T t ω - κ * cumSearchingMass S (t : ℝ)|) T ω) ^ 2
        ∂(inhomIntensityMeasure lam T).poissonLaw =
      δ ^ 2 * ∫ ω, (ProbabilityTheory.processRunningMax
        (fun t ω ↦ |compensatedPoisson lam T t ω|) T ω) ^ 2
        ∂(inhomIntensityMeasure lam T).poissonLaw := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [hmax_eq ω, mul_pow]
  rw [hint_eq]
  calc
    δ ^ 2 * ∫ ω, (ProbabilityTheory.processRunningMax
          (fun t ω ↦ |compensatedPoisson lam T t ω|) T ω) ^ 2
          ∂(inhomIntensityMeasure lam T).poissonLaw
        ≤ δ ^ 2 * (4 * ∫ u in (0 : ℝ)..(T : ℝ), lam u) :=
          mul_le_mul_of_nonneg_left hdoob (sq_nonneg δ)
    _ = δ ^ 2 * (4 * ((κ / δ) * cumSearchingMass S (T : ℝ))) := by
          rw [cumSearchingMass_apply, intervalIntegral.integral_const_mul]
    _ = 4 * δ * κ * cumSearchingMass S (T : ℝ) := by
          have hδne : δ ≠ 0 := hδ.ne'; field_simp [hδne]

/-- As `δ → 0+`, the `L²` supremum error in `lem_lln` converges to `0`. -/
theorem tendsto_lem_lln_zero {S : ℝ → ℝ} {κ : ℝ} {T : ℝ≥0}
    (hS_meas : Measurable S)
    (hS_nn : ∀ u ∈ Set.Ioc (0 : ℝ) (T : ℝ), 0 ≤ S u)
    (hS_bdd : ∃ C, ∀ u ∈ Set.Ioc (0 : ℝ) (T : ℝ), S u ≤ C)
    (hκ : 0 ≤ κ) :
    Tendsto
      (fun δ : ℝ ↦ ∫ ω, (ProbabilityTheory.processRunningMax
          (fun t ω ↦ |knowledgeStock δ T t ω - κ * cumSearchingMass S (t : ℝ)|) T ω) ^ 2
          ∂(stockLaw S κ δ T))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hupper : Tendsto (fun δ : ℝ ↦ 4 * δ * κ * cumSearchingMass S (T : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ ↦ 4 * δ * κ * cumSearchingMass S (T : ℝ)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact lem_lln hS_meas hS_nn hS_bdd hκ hδ

end StockLLN

/-! ### 2. Time-Varying Fluid Model (Eq. (9.4), Appendix B.2) -/

section FluidModel

/-- Cumulative fix-plus-removal hazard `\Lambda_{t, s} = \int_t^s (\psi_u + \eta)\,du`. -/
noncomputable def fluidLambda (ψ : ℝ → ℝ) (η t s : ℝ) : ℝ :=
  ∫ u in t..s, (ψ u + η)

/-- Unfolding identity for `fluidLambda`. -/
theorem fluidLambda_def (ψ : ℝ → ℝ) (η : ℝ) :
    fluidLambda ψ η = fun t s ↦ ∫ u in t..s, (ψ u + η) := by rfl

/-- Pointwise unfolding lemma for `fluidLambda`. -/
theorem fluidLambda_apply (ψ : ℝ → ℝ) (η t s : ℝ) :
    fluidLambda ψ η t s = ∫ u in t..s, (ψ u + η) := by rfl

@[simp, grind =] theorem fluidLambda_self (ψ : ℝ → ℝ) (η t : ℝ) :
    fluidLambda ψ η t t = 0 := by
  rw [fluidLambda_apply, intervalIntegral.integral_same]

/-- For a constant fix rate `ψ ≡ ψ₀`, `fluidLambda` reduces to `(ψ₀ + η) * (s - t)`. -/
theorem fluidLambda_const (ψ₀ η t s : ℝ) :
    fluidLambda (fun _ ↦ ψ₀) η t s = (ψ₀ + η) * (s - t) := by
  rw [fluidLambda_apply, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Time-varying attack-gain bracket
`B_s = \pi h (\psi_s + \varepsilon a M_s) - (1 - \pi)\eta h`. -/
def fluidBracket (ψ : ℝ → ℝ) (π η a ε h : ℝ) (M : ℝ → ℝ) (s : ℝ) : ℝ :=
  π * h * (ψ s + ε * a * M s) - (1 - π) * η * h

/-- Unfolding identity for `fluidBracket`. -/
theorem fluidBracket_def (ψ : ℝ → ℝ) (π η a ε h : ℝ) (M : ℝ → ℝ) :
    fluidBracket ψ π η a ε h M = fun s ↦ π * h * (ψ s + ε * a * M s) - (1 - π) * η * h := by rfl

/-- Pointwise unfolding lemma for `fluidBracket`. -/
theorem fluidBracket_apply (ψ : ℝ → ℝ) (π η a ε h : ℝ) (M : ℝ → ℝ) (s : ℝ) :
    fluidBracket ψ π η a ε h M s = π * h * (ψ s + ε * a * M s) - (1 - π) * η * h := by rfl

/-- Factored form of `fluidBracket`. -/
theorem fluidBracket_eq_factor (ψ : ℝ → ℝ) (π η a ε h : ℝ) (M : ℝ → ℝ) (s : ℝ) :
    fluidBracket ψ π η a ε h M s = h * (π * (ψ s + η + ε * a * M s) - η) := by
  rw [fluidBracket_apply]; ring

/-- Time-varying attacker continuation value `X_0(t, \tau)` in the fluid model
(Eq. (9.4)). -/
noncomputable def fluidAttackerValue (Att M ψ : ℝ → ℝ) (π η a ε h t τ : ℝ) : ℝ :=
  (1 - π) * h * Real.exp (-(fluidLambda ψ η t τ + phiInterval Att a t τ)) +
    ∫ s in t..τ,
      Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s)) *
        ((ψ s + a * Att s) * h + ε * a * socialValue π h M s)

/-- Unfolding identity for `fluidAttackerValue`. -/
theorem fluidAttackerValue_def (Att M ψ : ℝ → ℝ) (π η a ε h : ℝ) :
    fluidAttackerValue Att M ψ π η a ε h = fun t τ ↦
      (1 - π) * h * Real.exp (-(fluidLambda ψ η t τ + phiInterval Att a t τ)) +
        ∫ s in t..τ,
          Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s)) *
            ((ψ s + a * Att s) * h + ε * a * socialValue π h M s) := by rfl

/-- Pointwise unfolding lemma for `fluidAttackerValue`. -/
theorem fluidAttackerValue_apply (Att M ψ : ℝ → ℝ) (π η a ε h t τ : ℝ) :
    fluidAttackerValue Att M ψ π η a ε h t τ =
      (1 - π) * h * Real.exp (-(fluidLambda ψ η t τ + phiInterval Att a t τ)) +
        ∫ s in t..τ,
          Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s)) *
            ((ψ s + a * Att s) * h + ε * a * socialValue π h M s) := by rfl

@[simp, grind =] theorem fluidAttackerValue_self (Att M ψ : ℝ → ℝ) (π η a ε h τ : ℝ) :
    fluidAttackerValue Att M ψ π η a ε h τ τ = (1 - π) * h := by
  simp [fluidAttackerValue_apply]

/-- For a constant fix rate `ψ ≡ ψ₀`, `fluidAttackerValue` agrees with `attackerValue`. -/
theorem fluidAttackerValue_const_eq (Att M : ℝ → ℝ) (ψ₀ π η a ε h t τ : ℝ) :
    fluidAttackerValue Att M (fun _ ↦ ψ₀) π η a ε h t τ =
      attackerValue Att M π ψ₀ η a ε h t τ := by
  simp only [fluidAttackerValue_apply, attackerValue_apply, fluidLambda_const]

/-- Time-varying attack gain `G(t, \tau) = X_0(t, \tau) - W_0(t, \tau)` in the fluid model. -/
noncomputable def fluidAttackGain (Att M ψ : ℝ → ℝ) (π η a ε h t τ : ℝ) : ℝ :=
  fluidAttackerValue Att M ψ π η a ε h t τ - nonAttackerValue Att π a h t τ

/-- Unfolding identity for `fluidAttackGain`. -/
theorem fluidAttackGain_def (Att M ψ : ℝ → ℝ) (π η a ε h : ℝ) :
    fluidAttackGain Att M ψ π η a ε h = fun t τ ↦
      fluidAttackerValue Att M ψ π η a ε h t τ - nonAttackerValue Att π a h t τ := by rfl

/-- Pointwise unfolding lemma for `fluidAttackGain`. -/
theorem fluidAttackGain_apply (Att M ψ : ℝ → ℝ) (π η a ε h t τ : ℝ) :
    fluidAttackGain Att M ψ π η a ε h t τ =
      fluidAttackerValue Att M ψ π η a ε h t τ - nonAttackerValue Att π a h t τ := by rfl

@[simp, grind =] theorem fluidAttackGain_self (Att M ψ : ℝ → ℝ) (π η a ε h τ : ℝ) :
    fluidAttackGain Att M ψ π η a ε h τ τ = 0 := by
  rw [fluidAttackGain_apply, fluidAttackerValue_self, nonAttackerValue_self, sub_self]

/-- For a constant fix rate `ψ ≡ ψ₀`, `fluidAttackGain` agrees with `attackGain`. -/
theorem fluidAttackGain_const_eq (Att M : ℝ → ℝ) (ψ₀ π η a ε h t τ : ℝ) :
    fluidAttackGain Att M (fun _ ↦ ψ₀) π η a ε h t τ =
      attackGain Att M π ψ₀ η a ε h t τ := by
  rw [fluidAttackGain_apply, attackGain_apply, fluidAttackerValue_const_eq]

private lemma integral_hasDerivWithinAt_Icc' {f : ℝ → ℝ} {t₀ τ t : ℝ} (ht₀τ : t₀ ≤ τ)
    (hf : ContinuousOn f (Set.Icc t₀ τ)) (ht : t ∈ Set.Icc t₀ τ) :
    HasDerivWithinAt (fun r ↦ ∫ u in t₀..r, f u) (f t) (Set.Icc t₀ τ) t := by
  have : Fact (t ∈ Set.Icc t₀ τ) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.intervalIntegrable_of_Icc ht₀τ).mono_set
      (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr ht₀τ) ht))
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

private lemma fluidAttackerValue_factor_eqOn {Att M ψ : ℝ → ℝ} {π η a ε h t₀ τ : ℝ}
    (ht₀τ : t₀ ≤ τ) (hAtt : IntervalIntegrable Att volume t₀ τ)
    (hM : IntervalIntegrable M volume t₀ τ) (hψ : IntervalIntegrable ψ volume t₀ τ) :
    let H : ℝ → ℝ := fun r ↦ ∫ u in t₀..r, (ψ u + η + a * Att u)
    let q : ℝ → ℝ := fun s ↦
      Real.exp (-H s) * ((ψ s + a * Att s) * h + ε * a * socialValue π h M s)
    EqOn (fun r ↦ fluidAttackerValue Att M ψ π η a ε h r τ)
      (fun r ↦ Real.exp (H r) * ((1 - π) * h * Real.exp (-H τ) +
        ((∫ s in t₀..τ, q s) - ∫ s in t₀..r, q s))) (Set.Icc t₀ τ) := by
  intro H q r hr
  dsimp only
  have hL_int : IntervalIntegrable (fun u ↦ ψ u + η) volume t₀ τ := hψ.add intervalIntegrable_const
  have hg_int : IntervalIntegrable (fun u ↦ a * Att u) volume t₀ τ := hAtt.const_mul a
  have hH_int : IntervalIntegrable (fun u ↦ ψ u + η + a * Att u) volume t₀ τ := hL_int.add hg_int
  have hH_cont : ContinuousOn H (Set.Icc t₀ τ) := by
    simpa [H, uIcc_of_le ht₀τ] using
      intervalIntegral.continuousOn_primitive_interval' hH_int left_mem_uIcc
  have hH_sub : ∀ s ∈ Set.Icc t₀ τ, fluidLambda ψ η r s + phiInterval Att a r s = H s - H r := by
    intro s hs
    have h1 := hH_int.mono_set (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr ht₀τ) hr)
    have h2 := hH_int.mono_set (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr ht₀τ) hs)
    rw [fluidLambda_apply, phiInterval_apply,
      ← intervalIntegral.integral_add
        (hL_int.mono_set (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc hr hs))
        (hg_int.mono_set (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc hr hs))]
    simpa [H] using (intervalIntegral.integral_interval_sub_left h2 h1).symm
  have hexp_sub : ∀ s ∈ Set.Icc t₀ τ,
      Real.exp (-(fluidLambda ψ η r s + phiInterval Att a r s)) =
        Real.exp (H r) * Real.exp (-H s) := fun s hs ↦ by
    rw [hH_sub s hs, ← Real.exp_add]; congr 1; ring
  have hint : (∫ s in r..τ, Real.exp (-(fluidLambda ψ η r s + phiInterval Att a r s)) *
        ((ψ s + a * Att s) * h + ε * a * socialValue π h M s)) =
      Real.exp (H r) * ∫ s in r..τ, q s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [hexp_sub s ((uIcc_subset_Icc hr (right_mem_Icc.mpr ht₀τ)) hs)]
    simp only [q]; ring
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (-H s)) (Set.Icc t₀ τ) :=
    Real.continuous_exp.comp_continuousOn hH_cont.neg
  have hq_int : IntervalIntegrable q volume t₀ τ := by
    have hrhs : IntervalIntegrable
        (fun s ↦ (ψ s + a * Att s) * h + ε * a * socialValue π h M s) volume t₀ τ :=
      ((hψ.add (hAtt.const_mul a)).mul_const h).add
        (by simpa [socialValue_apply, mul_assoc] using hM.const_mul (ε * a * (π * h)))
    simpa [q, uIcc_of_le ht₀τ] using
      hrhs.continuousOn_mul (by simpa [uIcc_of_le ht₀τ] using hexp_cont)
  rw [fluidAttackerValue_apply, hexp_sub τ (right_mem_Icc.mpr ht₀τ), hint,
    (intervalIntegral.integral_interval_sub_left hq_int
      (hq_int.mono_set (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr ht₀τ) hr))).symm]
  ring

/-- Continuity of `fluidAttackerValue Att M ψ π η a ε h · τ` on `[t₀, τ]`. -/
theorem continuousOn_fluidAttackerValue {Att M ψ : ℝ → ℝ} {π η a ε h t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : IntervalIntegrable Att volume t₀ τ) (hM : IntervalIntegrable M volume t₀ τ)
    (hψ : IntervalIntegrable ψ volume t₀ τ) :
    ContinuousOn (fun t ↦ fluidAttackerValue Att M ψ π η a ε h t τ) (Set.Icc t₀ τ) := by
  let H : ℝ → ℝ := fun r ↦ ∫ u in t₀..r, (ψ u + η + a * Att u)
  let q : ℝ → ℝ := fun s ↦
    Real.exp (-H s) * ((ψ s + a * Att s) * h + ε * a * socialValue π h M s)
  have hH_cont : ContinuousOn H (Set.Icc t₀ τ) := by
    simpa [H, uIcc_of_le ht₀τ] using intervalIntegral.continuousOn_primitive_interval'
      ((hψ.add intervalIntegrable_const).add (hAtt.const_mul a)) left_mem_uIcc
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (-H s)) (Set.Icc t₀ τ) :=
    Real.continuous_exp.comp_continuousOn hH_cont.neg
  have hq_int : IntervalIntegrable q volume t₀ τ := by
    have hrhs : IntervalIntegrable
        (fun s ↦ (ψ s + a * Att s) * h + ε * a * socialValue π h M s) volume t₀ τ :=
      ((hψ.add (hAtt.const_mul a)).mul_const h).add
        (by simpa [socialValue_apply, mul_assoc] using hM.const_mul (ε * a * (π * h)))
    simpa [q, uIcc_of_le ht₀τ] using
      hrhs.continuousOn_mul (by simpa [uIcc_of_le ht₀τ] using hexp_cont)
  have hQ_cont : ContinuousOn (fun r ↦ ∫ s in t₀..r, q s) (Set.Icc t₀ τ) := by
    simpa [uIcc_of_le ht₀τ] using
      intervalIntegral.continuousOn_primitive_interval' hq_int left_mem_uIcc
  exact ((Real.continuous_exp.comp_continuousOn hH_cont).mul
    (continuousOn_const.add (continuousOn_const.sub hQ_cont))).congr
    (fluidAttackerValue_factor_eqOn ht₀τ hAtt hM hψ)

/-- Along continuous paths `Att`, `M`, `ψ` on `[t₀, τ]`, `fluidAttackerValue` solves the fluid
attacker ODE within `[t₀, τ]`. -/
theorem hasDerivWithinAt_fluidAttackerValue {Att M ψ : ℝ → ℝ} {π η a ε h t₀ τ t : ℝ}
    (ht₀τ : t₀ ≤ τ) (hAtt : ContinuousOn Att (Set.Icc t₀ τ)) (hM : ContinuousOn M (Set.Icc t₀ τ))
    (hψ : ContinuousOn ψ (Set.Icc t₀ τ)) (ht : t ∈ Set.Icc t₀ τ) :
    HasDerivWithinAt (fun r ↦ fluidAttackerValue Att M ψ π η a ε h r τ)
      ((ψ t + a * Att t + η) * fluidAttackerValue Att M ψ π η a ε h t τ -
        (ψ t + a * Att t) * h - ε * a * socialValue π h M t) (Set.Icc t₀ τ) t := by
  let H : ℝ → ℝ := fun r ↦ ∫ u in t₀..r, (ψ u + η + a * Att u)
  let q : ℝ → ℝ := fun s ↦
    Real.exp (-H s) * ((ψ s + a * Att s) * h + ε * a * socialValue π h M s)
  have hH_fn_cont : ContinuousOn (fun u ↦ ψ u + η + a * Att u) (Set.Icc t₀ τ) :=
    (hψ.add continuousOn_const).add (continuousOn_const.mul hAtt)
  have hH_cont : ContinuousOn H (Set.Icc t₀ τ) := by
    simpa [H, uIcc_of_le ht₀τ] using intervalIntegral.continuousOn_primitive_interval'
      (hH_fn_cont.intervalIntegrable_of_Icc (μ := volume) ht₀τ) left_mem_uIcc
  have hM_term : ContinuousOn (fun s ↦ ε * a * socialValue π h M s) (Set.Icc t₀ τ) := by
    have hM' : ContinuousOn (fun s ↦ (ε * a * (π * h)) * M s) (Set.Icc t₀ τ) :=
      continuousOn_const.mul hM
    exact hM'.congr fun s _ ↦ by simp only [socialValue_apply]; ring
  have hq_cont : ContinuousOn q (Set.Icc t₀ τ) :=
    (Real.continuous_exp.comp_continuousOn hH_cont.neg).mul
      (((hψ.add (continuousOn_const.mul hAtt)).mul continuousOn_const).add hM_term)
  have heq := fluidAttackerValue_factor_eqOn (π := π) (η := η) (a := a) (ε := ε) (h := h) ht₀τ
    (hAtt.intervalIntegrable_of_Icc (μ := volume) ht₀τ)
    (hM.intervalIntegrable_of_Icc (μ := volume) ht₀τ)
    (hψ.intervalIntegrable_of_Icc (μ := volume) ht₀τ)
  have hd_E : HasDerivWithinAt (fun r ↦ Real.exp (H r))
      (Real.exp (H t) * (ψ t + η + a * Att t)) (Set.Icc t₀ τ) t := by
    simpa [mul_comm] using (integral_hasDerivWithinAt_Icc' ht₀τ hH_fn_cont ht).exp
  have hd_inner : HasDerivWithinAt
      (fun r ↦ (1 - π) * h * Real.exp (-H τ) + ((∫ s in t₀..τ, q s) - ∫ s in t₀..r, q s))
      (-q t) (Set.Icc t₀ τ) t := by
    simpa using ((integral_hasDerivWithinAt_Icc' ht₀τ hq_cont ht).const_sub
      (∫ s in t₀..τ, q s)).const_add ((1 - π) * h * Real.exp (-H τ))
  refine ((hd_E.mul hd_inner).congr_of_eventuallyEq_of_mem
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq) ht).congr_deriv ?_
  have hcancel : Real.exp (H t) * Real.exp (-H t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hX_val : fluidAttackerValue Att M ψ π η a ε h t τ =
      Real.exp (H t) * ((1 - π) * h * Real.exp (-H τ) +
        ((∫ s in t₀..τ, q s) - ∫ s in t₀..t, q s)) := heq ht
  rw [hX_val]
  simp only [q]
  have hEq : Real.exp (H t) * -(Real.exp (-H t) *
      ((ψ t + a * Att t) * h + ε * a * socialValue π h M t)) =
      -((ψ t + a * Att t) * h + ε * a * socialValue π h M t) := by
    calc
      _ = -(Real.exp (H t) * Real.exp (-H t) *
            ((ψ t + a * Att t) * h + ε * a * socialValue π h M t)) := by ring
      _ = _ := by rw [hcancel, one_mul]
  rw [hEq]; ring

/-- Uniqueness for the fluid attacker value ODE on `[t₀, τ]`. -/
theorem eq_fluidAttackerValue_of_ode {Att M ψ X : ℝ → ℝ} {π η a ε h t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Set.Icc t₀ τ)) (hM : ContinuousOn M (Set.Icc t₀ τ))
    (hψ : ContinuousOn ψ (Set.Icc t₀ τ)) (hX_cont : ContinuousOn X (Set.Icc t₀ τ))
    (hX_term : X τ = (1 - π) * h)
    (hX_ode : ∀ t ∈ Set.Ioo t₀ τ,
      HasDerivAt X ((ψ t + a * Att t + η) * X t - (ψ t + a * Att t) * h -
        ε * a * socialValue π h M t) t) :
    EqOn X (fun t ↦ fluidAttackerValue Att M ψ π η a ε h t τ) (Set.Icc t₀ τ) := by
  let D : ℝ → ℝ := fun t ↦ X t - fluidAttackerValue Att M ψ π η a ε h t τ
  let c : ℝ → ℝ := fun t ↦ ψ t + a * Att t + η
  have hD_cont : ContinuousOn D (Set.Icc t₀ τ) :=
    hX_cont.sub (continuousOn_fluidAttackerValue ht₀τ
      (hAtt.intervalIntegrable_of_Icc (μ := volume) ht₀τ)
      (hM.intervalIntegrable_of_Icc (μ := volume) ht₀τ)
      (hψ.intervalIntegrable_of_Icc (μ := volume) ht₀τ))
  have hc_cont : ContinuousOn c (Set.Icc t₀ τ) :=
    (hψ.add (continuousOn_const.mul hAtt)).add continuousOn_const
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
  let L : ℝ := max C 0
  let E : ℝ → ℝ := fun s ↦ (D (t₀ + τ - s)) ^ 2
  have hmap : MapsTo (fun s : ℝ ↦ t₀ + τ - s) (Set.Icc t₀ τ) (Set.Icc t₀ τ) :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hE_cont : ContinuousOn E (Set.Icc t₀ τ) :=
    (hD_cont.comp ((continuous_const.sub continuous_id).continuousOn) hmap).pow 2
  have hD_deriv : ∀ t ∈ Set.Ioo t₀ τ, HasDerivAt D (c t * D t) t := fun t ht ↦ by
    have hV := (hasDerivWithinAt_fluidAttackerValue (π := π) (η := η) (a := a) (ε := ε) (h := h)
      ht₀τ hAtt hM hψ (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    refine ((hX_ode t ht).sub hV).congr_deriv ?_; simp only [D, c]; ring
  have hE_hd : ∀ s ∈ Set.Ioo t₀ τ,
      HasDerivAt E (2 * (-c (t₀ + τ - s)) * E s) s := fun s hs ↦ by
    have hs_rev : t₀ + τ - s ∈ Set.Ioo t₀ τ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hd : HasDerivAt (fun x ↦ D (t₀ + τ - x)) (c (t₀ + τ - s) * D (t₀ + τ - s) * -1) s :=
      (hD_deriv _ hs_rev).comp s ((hasDerivAt_id' s).const_sub (t₀ + τ))
    refine (hd.pow 2).congr_deriv ?_; simp only [E]; ring
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul (C := 2 * L)
    hE_cont (fun s hs ↦ (hE_hd s hs).differentiableAt) (by simp [E, D, hX_term])
    (fun _ _ ↦ sq_nonneg _) fun s hs ↦ by
      have hs_rev : t₀ + τ - s ∈ Set.Ioo t₀ τ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [(hE_hd s hs).deriv]
      have hC_s : |c (t₀ + τ - s)| ≤ C := by
        simpa only [Real.norm_eq_abs] using hC (t₀ + τ - s) (Ioo_subset_Icc_self hs_rev)
      have hneg : -c (t₀ + τ - s) ≤ L := (neg_le_abs _).trans (hC_s.trans (le_max_left C 0))
      have hEnn : 0 ≤ E s := sq_nonneg _
      nlinarith
  intro t ht
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by simpa [E] using hE_zero (hmap ht)))

private lemma integral_exp_neg_primitive {f : ℝ → ℝ} {t τ : ℝ} (htτ : t ≤ τ)
    (hf : ContinuousOn f (Set.Icc t τ)) :
    ∫ s in t..τ, Real.exp (-(∫ u in t..s, f u)) * f s = 1 - Real.exp (-(∫ u in t..τ, f u)) := by
  let F : ℝ → ℝ := fun s ↦ -Real.exp (-(∫ u in t..s, f u))
  have hprim_cont : ContinuousOn (fun s ↦ ∫ u in t..s, f u) (Set.Icc t τ) := by
    simpa [uIcc_of_le htτ] using intervalIntegral.continuousOn_primitive_interval'
      (hf.intervalIntegrable_of_Icc (μ := volume) htτ) left_mem_uIcc
  have hF_cont : ContinuousOn F (Set.Icc t τ) :=
    (Real.continuous_exp.comp_continuousOn hprim_cont.neg).neg
  have hF_deriv : ∀ s ∈ Set.Ioo t τ, HasDerivAt F (Real.exp (-(∫ u in t..s, f u)) * f s) s :=
    fun s hs ↦ by
      have hd := (integral_hasDerivWithinAt_Icc' htτ hf (Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)
      refine hd.neg.exp.neg.congr_deriv ?_; simp only [Pi.neg_apply]; ring
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-(∫ u in t..s, f u)) * f s) volume t τ :=
    ((Real.continuous_exp.comp_continuousOn hprim_cont.neg).mul hf).intervalIntegrable_of_Icc htτ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htτ hF_cont hF_deriv hint
  rw [hftc]
  simp only [F, intervalIntegral.integral_same, neg_zero, Real.exp_zero]
  ring

/-- Time-varying attack-gain representation:
`G(t, \tau) = \pi h e^{-\Phi(t, \tau)} (1 - e^{-\Lambda_{t,\tau}}) +
\int_t^\tau e^{-(\Lambda_{t,s} + \Phi(t,s))} (\varepsilon a \Pi_s - \eta h)\,ds`. -/
theorem fluidAttackGain_eq_rep {Att M ψ : ℝ → ℝ} {π η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Set.Icc t τ)) (hM : ContinuousOn M (Set.Icc t τ))
    (hψ : ContinuousOn ψ (Set.Icc t τ)) :
    fluidAttackGain Att M ψ π η a ε h t τ =
      π * h * Real.exp (-phiInterval Att a t τ) * (1 - Real.exp (-fluidLambda ψ η t τ)) +
        ∫ s in t..τ,
          Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s)) *
            (ε * a * socialValue π h M s - η * h) := by
  let f : ℝ → ℝ := fun u ↦ ψ u + η + a * Att u
  have hf_cont : ContinuousOn f (Set.Icc t τ) :=
    (hψ.add continuousOn_const).add (continuousOn_const.mul hAtt)
  have hL_cont : ContinuousOn (fun u ↦ ψ u + η) (Set.Icc t τ) := hψ.add continuousOn_const
  have hg_cont : ContinuousOn (fun u ↦ a * Att u) (Set.Icc t τ) := continuousOn_const.mul hAtt
  have hL_int : IntervalIntegrable (fun u ↦ ψ u + η) volume t τ :=
    hL_cont.intervalIntegrable_of_Icc htτ
  have hg_int : IntervalIntegrable (fun u ↦ a * Att u) volume t τ :=
    hg_cont.intervalIntegrable_of_Icc htτ
  have hH_eq : ∀ s ∈ Set.Icc t τ,
      fluidLambda ψ η t s + phiInterval Att a t s = ∫ u in t..s, f u := fun s hs ↦ by
    rw [fluidLambda_apply, phiInterval_apply,
      ← intervalIntegral.integral_add
        (hL_int.mono_set (uIcc_of_le htτ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr htτ) hs))
        (hg_int.mono_set (uIcc_of_le htτ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr htτ) hs))]
  have hprim_cont : ContinuousOn (fun s ↦ ∫ u in t..s, f u) (Set.Icc t τ) := by
    simpa [uIcc_of_le htτ] using intervalIntegral.continuousOn_primitive_interval'
      (hf_cont.intervalIntegrable_of_Icc (μ := volume) htτ) left_mem_uIcc
  have hexp_cont : ContinuousOn
      (fun s ↦ Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s))) (Set.Icc t τ) :=
    (Real.continuous_exp.comp_continuousOn hprim_cont.neg).congr fun s hs ↦ by
      rw [hH_eq s hs]; rfl
  have hint1 : IntervalIntegrable
      (fun s ↦ Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s)) * (f s * h)) volume t τ :=
    (hexp_cont.mul (hf_cont.mul continuousOn_const)).intervalIntegrable_of_Icc htτ
  have hM_term : ContinuousOn (fun s ↦ ε * a * socialValue π h M s - η * h) (Set.Icc t τ) :=
    ((continuousOn_const.mul hM).congr fun s _ ↦ by
      change ε * a * socialValue π h M s = (ε * a * (π * h)) * M s
      simp only [socialValue_apply]; ring).sub continuousOn_const
  have hint2 : IntervalIntegrable
      (fun s ↦ Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s)) *
        (ε * a * socialValue π h M s - η * h)) volume t τ :=
    (hexp_cont.mul hM_term).intervalIntegrable_of_Icc htτ
  have hsplit :
      (∫ s in t..τ, Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s)) *
        ((ψ s + a * Att s) * h + ε * a * socialValue π h M s)) =
      (∫ s in t..τ, Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s)) * (f s * h)) +
        ∫ s in t..τ, Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s)) *
          (ε * a * socialValue π h M s - η * h) := by
    rw [← intervalIntegral.integral_add hint1 hint2]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp only [f]; ring
  have htele :
      (∫ s in t..τ, Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s)) * (f s * h)) =
        h * (1 - Real.exp (-(fluidLambda ψ η t τ + phiInterval Att a t τ))) := by
    have hcongr : (∫ s in t..τ, Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s)) *
        (f s * h)) = h * ∫ s in t..τ, Real.exp (-(∫ u in t..s, f u)) * f s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [hH_eq s (uIcc_of_le htτ ▸ hs)]; ring
    rw [hcongr, integral_exp_neg_primitive htτ hf_cont, ← hH_eq τ (right_mem_Icc.mpr htτ)]
  rw [fluidAttackGain_apply, fluidAttackerValue_apply, nonAttackerValue_apply, hsplit, htele]
  have hexp_split : Real.exp (-(fluidLambda ψ η t τ + phiInterval Att a t τ)) =
      Real.exp (-phiInterval Att a t τ) * Real.exp (-fluidLambda ψ η t τ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split]; ring

/-- Time-varying attack-gain bracket bound:
`G(t, \tau) \le \int_t^\tau e^{-(\Lambda_{t,s} + \Phi(t,s))} B_s\,ds`. -/
theorem fluidAttackGain_le_integral_bracket {Att M ψ : ℝ → ℝ} {π η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Set.Icc t τ)) (hM : ContinuousOn M (Set.Icc t τ))
    (hψ : ContinuousOn ψ (Set.Icc t τ))
    (hπ : 0 ≤ π) (hh : 0 ≤ h) (hη : 0 ≤ η) (ha : 0 ≤ a)
    (hAtt_nn : ∀ u ∈ Set.Icc t τ, 0 ≤ Att u) (hψ_nn : ∀ s ∈ Set.Icc t τ, 0 ≤ ψ s) :
    fluidAttackGain Att M ψ π η a ε h t τ ≤
      ∫ s in t..τ,
        Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s)) *
          fluidBracket ψ π η a ε h M s := by
  rw [fluidAttackGain_eq_rep htτ hAtt hM hψ]
  have hL_cont : ContinuousOn (fun u ↦ ψ u + η) (Set.Icc t τ) := hψ.add continuousOn_const
  have hAtt_int := hAtt.intervalIntegrable_of_Icc (μ := volume) htτ
  have hprimL : ContinuousOn (fun s ↦ fluidLambda ψ η t s) (Set.Icc t τ) := by
    simpa [fluidLambda_def, uIcc_of_le htτ] using intervalIntegral.continuousOn_primitive_interval'
      (hL_cont.intervalIntegrable_of_Icc (μ := volume) htτ) left_mem_uIcc
  have hprimP : ContinuousOn (fun s ↦ phiInterval Att a t s) (Set.Icc t τ) := by
    simpa [phiInterval_def, uIcc_of_le htτ] using
      intervalIntegral.continuousOn_primitive_interval' (hAtt_int.const_mul a) left_mem_uIcc
  have hexp_both : ContinuousOn
      (fun s ↦ Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s))) (Set.Icc t τ) :=
    Real.continuous_exp.comp_continuousOn (hprimL.add hprimP).neg
  have hfirst_eq :
      π * h * Real.exp (-phiInterval Att a t τ) * (1 - Real.exp (-fluidLambda ψ η t τ)) =
        ∫ s in t..τ, π * h * Real.exp (-phiInterval Att a t τ) *
          Real.exp (-fluidLambda ψ η t s) * (ψ s + η) := by
    rw [fluidLambda_apply, ← integral_exp_neg_primitive htτ hL_cont,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [fluidLambda_apply]; ring
  have hint_lhs : IntervalIntegrable
      (fun s ↦ π * h * Real.exp (-phiInterval Att a t τ) *
        Real.exp (-fluidLambda ψ η t s) * (ψ s + η)) volume t τ :=
    ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hprimL.neg)).mul
      hL_cont).intervalIntegrable_of_Icc htτ
  have hint_rhs : IntervalIntegrable
      (fun s ↦ Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s)) *
        (π * h * (ψ s + η))) volume t τ :=
    (hexp_both.mul (continuousOn_const.mul hL_cont)).intervalIntegrable_of_Icc htτ
  have hM_term : ContinuousOn (fun s ↦ ε * a * socialValue π h M s - η * h) (Set.Icc t τ) :=
    ((continuousOn_const.mul hM).congr fun s _ ↦ by
      change ε * a * socialValue π h M s = (ε * a * (π * h)) * M s
      simp only [socialValue_apply]; ring).sub continuousOn_const
  have hint_tail : IntervalIntegrable
      (fun s ↦ Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s)) *
        (ε * a * socialValue π h M s - η * h)) volume t τ :=
    (hexp_both.mul hM_term).intervalIntegrable_of_Icc htτ
  have hfirst_le :
      ∫ s in t..τ, π * h * Real.exp (-phiInterval Att a t τ) *
          Real.exp (-fluidLambda ψ η t s) * (ψ s + η) ≤
        ∫ s in t..τ,
          Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s)) * (π * h * (ψ s + η)) := by
    refine intervalIntegral.integral_mono_on htτ hint_lhs hint_rhs fun s hs ↦ ?_
    have hphi_le : phiInterval Att a t s ≤ phiInterval Att a t τ :=
      phiInterval_mono ha
        (hAtt_int.mono_set (uIcc_of_le htτ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr htτ) hs))
        hAtt_int (fun u hu ↦ hAtt_nn u ⟨hs.1.trans hu.1, hu.2⟩) hs.2
    have hprod_nn : 0 ≤ π * h * (ψ s + η) * Real.exp (-fluidLambda ψ η t s) :=
      mul_nonneg (mul_nonneg (mul_nonneg hπ hh) (add_nonneg (hψ_nn s hs) hη))
        (Real.exp_pos _).le
    have hexp_comb : Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s)) =
        Real.exp (-fluidLambda ψ η t s) * Real.exp (-phiInterval Att a t s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_comb]
    have hstep := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hphi_le)) hprod_nn
    linarith
  have hsum_eq :
      (∫ s in t..τ, Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s)) *
          (π * h * (ψ s + η))) +
        ∫ s in t..τ, Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s)) *
          (ε * a * socialValue π h M s - η * h) =
        ∫ s in t..τ, Real.exp (-(fluidLambda ψ η t s + phiInterval Att a t s)) *
          fluidBracket ψ π η a ε h M s := by
    rw [← intervalIntegral.integral_add hint_rhs hint_tail]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [fluidBracket_apply, socialValue_apply]; ring
  rw [hfirst_eq]; linarith

/-- Guarantee at `piStarStar ψMax η a ε Mbar`: whenever `ψ s ≤ ψMax` and
`M s ≤ Mbar` on `[t, τ]`, belief `π ≤ piStarStar ψMax η a ε Mbar` forces `fluidAttackGain ≤ 0`. -/
theorem fluidAttackGain_nonpos_of_le_piStarStar {Att M ψ : ℝ → ℝ}
    {π η a ε h ψMax Mbar t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Set.Icc t τ)) (hM : ContinuousOn M (Set.Icc t τ))
    (hψ : ContinuousOn ψ (Set.Icc t τ))
    (hπ0 : 0 ≤ π) (hh : 0 ≤ h) (hη : 0 ≤ η) (ha : 0 ≤ a) (hε : 0 ≤ ε) (hMbar : 0 ≤ Mbar)
    (hAtt_nn : ∀ u ∈ Set.Icc t τ, 0 ≤ Att u) (hψ_nn : ∀ s ∈ Set.Icc t τ, 0 ≤ ψ s)
    (hψ_le : ∀ s ∈ Set.Icc t τ, ψ s ≤ ψMax) (hM_le : ∀ s ∈ Set.Icc t τ, M s ≤ Mbar)
    (hπ_le : π ≤ piStarStar ψMax η a ε Mbar) :
    fluidAttackGain Att M ψ π η a ε h t τ ≤ 0 := by
  refine (fluidAttackGain_le_integral_bracket htτ hAtt hM hψ hπ0 hh hη ha hAtt_nn hψ_nn).trans ?_
  have hψMax_nn : 0 ≤ ψMax :=
    (hψ_nn t (left_mem_Icc.mpr htτ)).trans (hψ_le t (left_mem_Icc.mpr htτ))
  have hden_nn : 0 ≤ ψMax + η + ε * a * Mbar := by
    linarith [mul_nonneg (mul_nonneg hε ha) hMbar]
  refine neg_nonneg.mp ?_
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_nonneg htτ fun s hs ↦ neg_nonneg.mpr ?_
  refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
  rw [fluidBracket_eq_factor]
  refine mul_nonpos_of_nonneg_of_nonpos hh ?_
  have hsum_le : ψ s + η + ε * a * M s ≤ ψMax + η + ε * a * Mbar := by
    linarith [hψ_le s hs, mul_le_mul_of_nonneg_left (hM_le s hs) (mul_nonneg hε ha)]
  rcases eq_or_lt_of_le hden_nn with hden0 | hden_pos
  · rw [piStarStar_apply, ← hden0, div_zero] at hπ_le
    rw [le_antisymm hπ_le hπ0, zero_mul]; linarith
  · rw [piStarStar_apply, le_div_iff₀ hden_pos] at hπ_le
    linarith [(mul_le_mul_of_nonneg_left hsum_le hπ0).trans hπ_le]

end FluidModel

/-! ### 3. Hill Fix-Rate Profile (`§9.4`) -/

section HillProfile

/-- Hill fix-rate profile `\psi(K) = \psi_0 + (\psi_{\max} - \psi_0) K^m / (1 + K^m)`. -/
noncomputable def hillFixRate (ψ₀ ψMax : ℝ) (m : ℕ) (K : ℝ) : ℝ :=
  ψ₀ + (ψMax - ψ₀) * (K ^ m / (1 + K ^ m))

/-- Unfolding identity for `hillFixRate`. -/
theorem hillFixRate_def (ψ₀ ψMax : ℝ) (m : ℕ) :
    hillFixRate ψ₀ ψMax m = fun K ↦ ψ₀ + (ψMax - ψ₀) * (K ^ m / (1 + K ^ m)) := by rfl

/-- Pointwise unfolding lemma for `hillFixRate`. -/
theorem hillFixRate_apply (ψ₀ ψMax : ℝ) (m : ℕ) (K : ℝ) :
    hillFixRate ψ₀ ψMax m K = ψ₀ + (ψMax - ψ₀) * (K ^ m / (1 + K ^ m)) := by rfl

/-- At `K = 0` with `1 ≤ m`, the Hill profile takes the baseline value `ψ₀`. -/
@[simp, grind =] theorem hillFixRate_zero (ψ₀ ψMax : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    hillFixRate ψ₀ ψMax m 0 = ψ₀ := by
  rw [hillFixRate_apply, zero_pow (by omega : m ≠ 0), zero_div, mul_zero, add_zero]

/-- At `K = 1` (half-way stock `\Sigma = 1/\kappa`), the Hill profile equals `(ψ₀ + ψMax) / 2`. -/
@[simp, grind =] theorem hillFixRate_one (ψ₀ ψMax : ℝ) (m : ℕ) :
    hillFixRate ψ₀ ψMax m 1 = (ψ₀ + ψMax) / 2 := by
  rw [hillFixRate_apply, one_pow]; ring

/-- For `K ≥ 0` and `ψ₀ ≤ ψMax`, the Hill profile takes values in `[ψ₀, ψMax]`. -/
theorem hillFixRate_mem_Icc {ψ₀ ψMax K : ℝ} {m : ℕ} (hψ : ψ₀ ≤ ψMax) (hK : 0 ≤ K) :
    hillFixRate ψ₀ ψMax m K ∈ Set.Icc ψ₀ ψMax := by
  rw [hillFixRate_apply]
  have hKm : 0 ≤ K ^ m := pow_nonneg hK m
  have hden : 0 < 1 + K ^ m := by linarith
  have hfrac_le : K ^ m / (1 + K ^ m) ≤ 1 := (div_le_one hden).mpr (by linarith)
  have h1 := mul_nonneg (sub_nonneg.mpr hψ) (div_nonneg hKm hden.le)
  have h2 := mul_le_mul_of_nonneg_left hfrac_le (sub_nonneg.mpr hψ)
  exact ⟨by linarith, by linarith⟩

/-- For `ψ₀ ≤ ψMax`, the Hill profile `hillFixRate ψ₀ ψMax m` is nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_hillFixRate {ψ₀ ψMax : ℝ} {m : ℕ} (hψ : ψ₀ ≤ ψMax) :
    MonotoneOn (hillFixRate ψ₀ ψMax m) (Set.Ici (0 : ℝ)) := by
  intro K₁ hK₁ K₂ hK₂ h12
  rw [hillFixRate_apply, hillFixRate_apply]
  have hpow : K₁ ^ m ≤ K₂ ^ m := pow_le_pow_left₀ hK₁ h12 m
  have hfrac : K₁ ^ m / (1 + K₁ ^ m) ≤ K₂ ^ m / (1 + K₂ ^ m) := by
    rw [div_le_div_iff₀ (by linarith [pow_nonneg hK₁ m]) (by linarith [pow_nonneg hK₂ m])]
    nlinarith
  linarith [mul_le_mul_of_nonneg_left hfrac (sub_nonneg.mpr hψ)]

/-- For `ψ₀ ≤ ψMax`, the Hill profile `hillFixRate ψ₀ ψMax m` is Lipschitz on `[0, ∞)` with
explicit Lipschitz constant `m * (ψMax - ψ₀)`. -/
theorem lipschitzOnWith_hillFixRate {ψ₀ ψMax : ℝ} {m : ℕ} (hψ : ψ₀ ≤ ψMax) :
    LipschitzOnWith ⟨(m : ℝ) * (ψMax - ψ₀), mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hψ)⟩
      (hillFixRate ψ₀ ψMax m) (Set.Ici (0 : ℝ)) := by
  have hderiv : ∀ K ∈ Set.Ici (0 : ℝ),
      HasDerivAt (hillFixRate ψ₀ ψMax m)
        ((ψMax - ψ₀) * ((m : ℝ) * K ^ (m - 1) / (1 + K ^ m) ^ 2)) K := fun K hK ↦ by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ m) ((m : ℝ) * K ^ (m - 1)) K := hasDerivAt_pow m K
    have hfrac : HasDerivAt (fun x : ℝ ↦ x ^ m / (1 + x ^ m))
        (((m : ℝ) * K ^ (m - 1) * (1 + K ^ m) - K ^ m * ((m : ℝ) * K ^ (m - 1))) /
          (1 + K ^ m) ^ 2) K := hpow.div (hpow.const_add 1) (by linarith [pow_nonneg hK m])
    have hfull : HasDerivAt (hillFixRate ψ₀ ψMax m)
        ((ψMax - ψ₀) *
          (((m : ℝ) * K ^ (m - 1) * (1 + K ^ m) - K ^ m * ((m : ℝ) * K ^ (m - 1))) /
            (1 + K ^ m) ^ 2)) K := by
      simpa only [hillFixRate_def] using (hfrac.const_mul (ψMax - ψ₀)).const_add ψ₀
    refine hfull.congr_deriv ?_; ring
  refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_deriv_le
    (fun K hK ↦ (hderiv K hK).differentiableAt) fun K hK ↦ ?_
  rw [(hderiv K hK).deriv]
  change ‖(ψMax - ψ₀) * ((m : ℝ) * K ^ (m - 1) / (1 + K ^ m) ^ 2)‖ ≤ (m : ℝ) * (ψMax - ψ₀)
  have hK_nn : 0 ≤ K := hK
  have hKm_nn : 0 ≤ K ^ m := pow_nonneg hK_nn m
  have hden_pos : 0 < (1 + K ^ m) ^ 2 := sq_pos_of_pos (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hψ)
    (div_nonneg (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hK_nn (m - 1))) hden_pos.le))]
  have hpow_le : K ^ (m - 1) ≤ (1 + K ^ m) ^ 2 := by
    have h1 : 1 + K ^ m ≤ (1 + K ^ m) ^ 2 := by nlinarith
    rcases le_total K 1 with hK1 | hK1
    · linarith [pow_le_one₀ hK_nn hK1 (n := m - 1)]
    · linarith [pow_le_pow_right₀ hK1 (Nat.sub_le m 1)]
  have h1 : (m : ℝ) * K ^ (m - 1) / (1 + K ^ m) ^ 2 ≤ (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left ((div_le_one hden_pos).mpr hpow_le) (Nat.cast_nonneg m)
    linarith [show (m : ℝ) * (K ^ (m - 1) / (1 + K ^ m) ^ 2) =
      (m : ℝ) * K ^ (m - 1) / (1 + K ^ m) ^ 2 by ring]
  linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hψ)]

end HillProfile

end Papers.arxiv_2610_00902
