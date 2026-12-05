module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Yuxuan Wang, Bowen Yang, Peijie
   Zhou, Lei Zhang, "Beyond Continuity: Simulation-free Reconstruction of Discrete Branching
   Dynamics from Single-cell Snapshots", arXiv:2605.00545 (v1),
   https://arxiv.org/abs/2605.00545v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.WassersteinFisherRao.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Static WFR–OET Semi-Coupling Equivalence and Lebesgue Completion

Formalizes the static Wasserstein–Fisher–Rao (WFR) semi-coupling formulation, its equivalence with
optimal entropy-transport (OET), and the Lebesgue-completed semi-coupling reconstruction of
`arXiv:2605.00545v1` (Section 3.2 and Appendix B.3) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_00545.truncCos`, `Papers.arxiv_2605_00545.cos_min_zero_eq_one`,
  `Papers.arxiv_2605_00545.staticWfrFunctional`, `Papers.arxiv_2605_00545.staticWfrSqValue`,
  `Papers.arxiv_2605_00545.oetCostKernel`, `Papers.arxiv_2605_00545.oetFunctional`,
  `Papers.arxiv_2605_00545.oetValue`:
  truncated cosine kernel $\overline{\cos}(u) = \cos(\min(u, \pi/2))$, static WFR semi-coupling
  functional on `MeasureTheory.IsSemiCoupling`, and OET functional using
  `InformationTheory.klDiv`.
- `Papers.arxiv_2605_00545.oetRescaledFst`, `Papers.arxiv_2605_00545.oetRescaledSnd`,
  `Papers.arxiv_2605_00545.oetCompletedFst`, `Papers.arxiv_2605_00545.oetCompletedSnd`,
  `Papers.arxiv_2605_00545.ofReal_staticWfrSqValue_eq_oetValue`,
  `Papers.arxiv_2605_00545.staticWfrFunctional_oetCompleted_eq_staticWfrSqValue`,
  `Papers.arxiv_2605_00545.staticWfrFunctional_oetRescaled_eq_staticWfrSqValue`,
  `Papers.arxiv_2605_00545.oetRescaled_not_isSemiCoupling_far_lebesgue`:
  static WFR ↔ OET equivalence, Lebesgue-completed semi-coupling reconstruction, exact recovery of
  the uncompleted rescaling under marginal absolute continuity, and cut-locus counterexample on
  Lebesgue-density measures on `ℝ`.

## Source correspondence

Read against `camera_ready.tex` (`arXiv:2605.00545v1`):
- Section 3.2 Eq. `\label{static WFR}` (lines 281–289), Appendix B.3 Eq. `\label{supp:static WFR}`
  & Eq. `\label{OET}` & Theorem B.1 `\label{thm:semi-coupling}` (lines 1108–1128): `truncCos`,
  `cos_min_zero_eq_one`, `staticWfrFunctional`, `staticWfrSqValue`, `oetCostKernel`,
  `oetFunctional`, `oetValue`, `oetFunctional_le_ofReal_staticWfrFunctional`,
  `isSemiCoupling_oetCompleted`, `ofReal_staticWfrFunctional_oetCompleted_le`,
  `ofReal_staticWfrSqValue_eq_oetValue`,
  `staticWfrFunctional_oetCompleted_eq_staticWfrSqValue`,
  `staticWfrFunctional_oetRescaled_eq_staticWfrSqValue`,
  `oetRescaled_not_isSemiCoupling_far_lebesgue`.

## Formalization Notes

- Appendix B.3 line 1116 prints $\overline{\cos}(x) = \cos(\min\{x, 0\})$ (which equals `1` for
  all $x \ge 0$, see `cos_min_zero_eq_one`) instead of Section 3.2 line 288's
  $\overline{\cos}(x) = \cos(\min\{x, \pi / 2\})$.
- Appendix B.3 Theorem B.1 (`\label{thm:semi-coupling}`, line 1127) states the uncompleted
  rescaling $\gamma_0 = (\mathrm{d}\mu_0/\mathrm{d}\pi_{0\#}\gamma)\,\gamma$,
  $\gamma_1 = (\mathrm{d}\mu_1/\mathrm{d}\pi_{1\#}\gamma)\,\gamma$ without adding the singular
  parts when $\mu_0 \not\ll \pi_{0\#}\gamma$ or $\mu_1 \not\ll \pi_{1\#}\gamma$; see
  `oetRescaled_not_isSemiCoupling_far_lebesgue` and the Lebesgue-completed reconstruction
  `isSemiCoupling_oetCompleted` / `staticWfrFunctional_oetCompleted_eq_staticWfrSqValue`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_00545

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Truncated cosine kernel -/

section TruncCos

/-- Truncated cosine kernel $\overline{\cos}(u) = \cos(\min(u, \pi / 2))$ used in the static WFR
and OET formulations. -/
def truncCos (u : ℝ) : ℝ :=
  Real.cos (min u (Real.pi / 2))

/-- Definitional unfolding of `truncCos`. -/
theorem truncCos_def (u : ℝ) : truncCos u = Real.cos (min u (Real.pi / 2)) :=
  rfl

/-- `truncCos` equals `1` at `0`. -/
@[simp]
theorem truncCos_zero : truncCos 0 = 1 := by
  rw [truncCos_def, min_eq_left (by positivity : (0 : ℝ) ≤ Real.pi / 2), Real.cos_zero]

/-- For `0 ≤ u`, `truncCos u` is nonnegative. -/
theorem truncCos_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ truncCos u := by
  rw [truncCos_def]
  have hlo : -(Real.pi / 2) ≤ min u (Real.pi / 2) :=
    le_min (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  exact Real.cos_nonneg_of_mem_Icc ⟨hlo, min_le_right _ _⟩

/-- Upper bound `truncCos u ≤ 1`. -/
theorem truncCos_le_one (u : ℝ) : truncCos u ≤ 1 :=
  Real.cos_le_one _

/-- For `0 ≤ u`, `truncCos u = 0` iff `π / 2 ≤ u`. -/
theorem truncCos_eq_zero_iff {u : ℝ} (hu : 0 ≤ u) : truncCos u = 0 ↔ Real.pi / 2 ≤ u := by
  rw [truncCos_def]
  constructor
  · intro hcos
    by_contra hlt
    push Not at hlt
    rw [min_eq_left hlt.le] at hcos
    have hpos : 0 < Real.cos u :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    linarith
  · intro hge
    rw [min_eq_right hge, Real.cos_pi_div_two]

/-- For `0 ≤ u`, `0 < truncCos u` iff `u < π / 2`. -/
theorem truncCos_pos_iff {u : ℝ} (hu : 0 ≤ u) : 0 < truncCos u ↔ u < Real.pi / 2 := by
  constructor
  · intro hpos
    by_contra hge
    push Not at hge
    have h0 := (truncCos_eq_zero_iff hu).mpr hge
    linarith
  · intro hlt
    rw [truncCos_def, min_eq_left hlt.le]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩

/-- Continuity of `truncCos`. -/
theorem continuous_truncCos : Continuous truncCos :=
  Real.continuous_cos.comp (continuous_id.min continuous_const)

/-- For `0 ≤ u`, $\cos(\min(u, \pi)) \le \overline{\cos}(u)$, with equality on $[0, \pi / 2]$. -/
theorem cos_min_pi_le_truncCos {u : ℝ} (hu : 0 ≤ u) :
    Real.cos (min u Real.pi) ≤ truncCos u := by
  rw [truncCos_def]
  rcases le_or_gt u (Real.pi / 2) with hle | hgt
  · rw [min_eq_left (hle.trans (by linarith [Real.pi_pos])), min_eq_left hle]
  · rw [min_eq_right hgt.le, Real.cos_pi_div_two]
    have hmem : min u Real.pi ∈ Icc (Real.pi / 2) Real.pi :=
      ⟨le_min hgt.le (by linarith [Real.pi_pos]), min_le_right _ _⟩
    have hanti := Real.strictAntiOn_cos.antitoneOn
      (Icc_subset_Icc_left (by positivity : (0 : ℝ) ≤ Real.pi / 2)
        (left_mem_Icc.mpr (by linarith [Real.pi_pos])))
      (Icc_subset_Icc_left (by positivity : (0 : ℝ) ≤ Real.pi / 2) hmem) hmem.1
    rwa [Real.cos_pi_div_two] at hanti

/-- Clerical-typo witness: replacing $\pi / 2$ by `0` in `Real.cos (min x 0)` collapses the
truncated cosine to `1` for every `x ≥ 0` (annihilating the transport cost `-2 log (truncCos)`). -/
theorem cos_min_zero_eq_one {x : ℝ} (hx : 0 ≤ x) : Real.cos (min x 0) = 1 := by
  rw [min_eq_right hx, Real.cos_zero]

end TruncCos

/-! ### 2. Measure-theoretic OET rescaling and Lebesgue completion -/

section PureMeasure

variable {X : Type*} [MeasurableSpace X]

/-- Uncompleted first semi-coupling component from an OET plan `γ`:
$\gamma_0 = (\mathrm{d}\mu_0 / \mathrm{d}\pi_{0\#}\gamma)\,\gamma$. -/
def oetRescaledFst (μ₀ : Measure X) (γ : Measure (X × X)) : Measure (X × X) :=
  γ.withDensity (fun z ↦ μ₀.rnDeriv (γ.map Prod.fst) z.1)

/-- Uncompleted second semi-coupling component from an OET plan `γ`:
$\gamma_1 = (\mathrm{d}\mu_1 / \mathrm{d}\pi_{1\#}\gamma)\,\gamma$. -/
def oetRescaledSnd (μ₁ : Measure X) (γ : Measure (X × X)) : Measure (X × X) :=
  γ.withDensity (fun z ↦ μ₁.rnDeriv (γ.map Prod.snd) z.2)

/-- Lebesgue-completed first semi-coupling component from an OET plan `γ`, adding the diagonal
pushforward of the singular part $\mu_0^{\perp}(\pi_{0\#}\gamma)$. -/
def oetCompletedFst (μ₀ : Measure X) (γ : Measure (X × X)) : Measure (X × X) :=
  oetRescaledFst μ₀ γ + (μ₀.singularPart (γ.map Prod.fst)).map (fun x ↦ (x, x))

/-- Lebesgue-completed second semi-coupling component from an OET plan `γ`, adding the diagonal
pushforward of the singular part $\mu_1^{\perp}(\pi_{1\#}\gamma)$. -/
def oetCompletedSnd (μ₁ : Measure X) (γ : Measure (X × X)) : Measure (X × X) :=
  oetRescaledSnd μ₁ γ + (μ₁.singularPart (γ.map Prod.snd)).map (fun y ↦ (y, y))

/-- Definitional unfolding of `oetRescaledFst`. -/
theorem oetRescaledFst_def (μ₀ : Measure X) (γ : Measure (X × X)) :
    oetRescaledFst μ₀ γ = γ.withDensity (fun z ↦ μ₀.rnDeriv (γ.map Prod.fst) z.1) :=
  rfl

/-- Definitional unfolding of `oetRescaledSnd`. -/
theorem oetRescaledSnd_def (μ₁ : Measure X) (γ : Measure (X × X)) :
    oetRescaledSnd μ₁ γ = γ.withDensity (fun z ↦ μ₁.rnDeriv (γ.map Prod.snd) z.2) :=
  rfl

/-- Definitional unfolding of `oetCompletedFst`. -/
theorem oetCompletedFst_def (μ₀ : Measure X) (γ : Measure (X × X)) :
    oetCompletedFst μ₀ γ =
      oetRescaledFst μ₀ γ + (μ₀.singularPart (γ.map Prod.fst)).map (fun x ↦ (x, x)) :=
  rfl

/-- Definitional unfolding of `oetCompletedSnd`. -/
theorem oetCompletedSnd_def (μ₁ : Measure X) (γ : Measure (X × X)) :
    oetCompletedSnd μ₁ γ =
      oetRescaledSnd μ₁ γ + (μ₁.singularPart (γ.map Prod.snd)).map (fun y ↦ (y, y)) :=
  rfl

private lemma ae_rnDeriv_lt_top_of_ne_zero' {μ ν σ : Measure (X × X)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure σ] (hνσ : ν ≪ σ) :
    ∀ᵐ z ∂σ, ν.rnDeriv σ z ≠ 0 → μ.rnDeriv ν z < ∞ := by
  have hzero : ν {z | ¬ μ.rnDeriv ν z < ∞} = 0 := by
    simpa [ae_iff] using Measure.rnDeriv_lt_top μ ν
  have hms : MeasurableSet {z | ¬ μ.rnDeriv ν z < ∞} :=
    (Measure.measurable_rnDeriv μ ν measurableSet_Iio).compl
  have hwd : ∫⁻ z in {z | ¬ μ.rnDeriv ν z < ∞}, ν.rnDeriv σ z ∂σ = 0 := by
    rw [← withDensity_apply _ hms, Measure.withDensity_rnDeriv_eq ν σ hνσ, hzero]
  rw [setLIntegral_eq_zero_iff' hms (Measure.measurable_rnDeriv ν σ).aemeasurable] at hwd
  filter_upwards [hwd] with z hz hne
  by_contra hnot
  exact hne (hz hnot)

private lemma integral_toReal_rnDeriv_le' (μ σ : Measure (X × X)) [IsFiniteMeasure μ] :
    ∫ z, (μ.rnDeriv σ z).toReal ∂σ ≤ μ.real univ := by
  have h := Measure.withDensity_rnDeriv_le μ σ univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have htoReal := ENNReal.toReal_mono (measure_ne_top μ univ) h
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (Measure.measurable_rnDeriv μ σ).ennreal_toReal.aestronglyMeasurable]
  have heq : ∫⁻ z, ENNReal.ofReal (μ.rnDeriv σ z).toReal ∂σ = ∫⁻ z, μ.rnDeriv σ z ∂σ := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top μ σ] with z hz
    exact ENNReal.ofReal_toReal hz.ne
  rw [heq]
  exact htoReal

private lemma map_withDensity_comp {Y : Type*} [MeasurableSpace Y]
    {γ : Measure (X × X)} {f : X × X → Y} (hf : Measurable f)
    {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (γ.withDensity (fun z ↦ g (f z))).map f = (γ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hs.preimage hf), withDensity_apply _ hs,
    setLIntegral_map hs hg hf]

/-- **Lebesgue-completed reconstruction is always a valid semi-coupling**: for any finite measures
`μ₀, μ₁` on `X` and any finite plan `γ` on `X × X`, `(oetCompletedFst μ₀ γ, oetCompletedSnd μ₁ γ)`
satisfies `MeasureTheory.IsSemiCoupling`. -/
theorem isSemiCoupling_oetCompleted (μ₀ μ₁ : Measure X) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (γ : Measure (X × X)) [IsFiniteMeasure γ] :
    MeasureTheory.IsSemiCoupling (oetCompletedFst μ₀ γ) (oetCompletedSnd μ₁ γ) μ₀ μ₁ := by
  have hdiag : Measurable fun x : X ↦ (x, x) := measurable_id.prodMk measurable_id
  have : IsFiniteMeasure (γ.map Prod.fst) := Measure.isFiniteMeasure_map γ Prod.fst
  have : IsFiniteMeasure (γ.map Prod.snd) := Measure.isFiniteMeasure_map γ Prod.snd
  refine ⟨?_, ?_⟩
  · rw [oetCompletedFst_def, Measure.map_add _ _ measurable_fst, oetRescaledFst_def,
      map_withDensity_comp measurable_fst (Measure.measurable_rnDeriv _ _),
      Measure.map_map measurable_fst hdiag, show Prod.fst ∘ (fun x : X ↦ (x, x)) = id from rfl,
      Measure.map_id, add_comm]
    exact (μ₀.haveLebesgueDecomposition_add (γ.map Prod.fst)).symm
  · rw [oetCompletedSnd_def, Measure.map_add _ _ measurable_snd, oetRescaledSnd_def,
      map_withDensity_comp measurable_snd (Measure.measurable_rnDeriv _ _),
      Measure.map_map measurable_snd hdiag, show Prod.snd ∘ (fun x : X ↦ (x, x)) = id from rfl,
      Measure.map_id, add_comm]
    exact (μ₁.haveLebesgueDecomposition_add (γ.map Prod.snd)).symm

/-- When `μ₀ ≪ γ.map Prod.fst`, the Lebesgue-completed first component coincides with the
uncompleted rescaling `oetRescaledFst μ₀ γ`. -/
theorem oetCompletedFst_eq_oetRescaledFst {μ₀ : Measure X} [IsFiniteMeasure μ₀]
    {γ : Measure (X × X)} [IsFiniteMeasure γ] (h : μ₀ ≪ γ.map Prod.fst) :
    oetCompletedFst μ₀ γ = oetRescaledFst μ₀ γ := by
  have : IsFiniteMeasure (γ.map Prod.fst) := Measure.isFiniteMeasure_map γ Prod.fst
  rw [oetCompletedFst_def, (Measure.singularPart_eq_zero μ₀ (γ.map Prod.fst)).mpr h,
    Measure.map_zero, add_zero]

/-- When `μ₁ ≪ γ.map Prod.snd`, the Lebesgue-completed second component coincides with the
uncompleted rescaling `oetRescaledSnd μ₁ γ`. -/
theorem oetCompletedSnd_eq_oetRescaledSnd {μ₁ : Measure X} [IsFiniteMeasure μ₁]
    {γ : Measure (X × X)} [IsFiniteMeasure γ] (h : μ₁ ≪ γ.map Prod.snd) :
    oetCompletedSnd μ₁ γ = oetRescaledSnd μ₁ γ := by
  have : IsFiniteMeasure (γ.map Prod.snd) := Measure.isFiniteMeasure_map γ Prod.snd
  rw [oetCompletedSnd_def, (Measure.singularPart_eq_zero μ₁ (γ.map Prod.snd)).mpr h,
    Measure.map_zero, add_zero]

private lemma klDiv_withDensity_eq_lintegral {σ γ : Measure (X × X)}
    [IsFiniteMeasure σ] [IsFiniteMeasure γ]
    {w : X × X → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ z, 0 ≤ w z)
    (hγσ : γ ≪ σ) (hdom : ∀ᵐ z ∂σ, γ.rnDeriv σ z = 0 → w z = 0) :
    let η := σ.withDensity (fun z ↦ ENNReal.ofReal (w z))
    IsFiniteMeasure η →
    InformationTheory.klDiv η γ =
      ∫⁻ z, (if (γ.rnDeriv σ z).toReal = 0 then 0 else
        ENNReal.ofReal ((γ.rnDeriv σ z).toReal *
          InformationTheory.klFun (w z / (γ.rnDeriv σ z).toReal))) ∂σ := by
  intro η hη_fin
  have hη_ac : η ≪ γ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hγs ↦ ?_
    rw [withDensity_apply _ hs]
    have h0 : ∫⁻ z in s, γ.rnDeriv σ z ∂σ = 0 := by
      rw [← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq γ σ hγσ, hγs]
    have hae0 : ∀ᵐ z ∂(σ.restrict s), γ.rnDeriv σ z = 0 :=
      (lintegral_eq_zero_iff' (Measure.measurable_rnDeriv γ σ).aemeasurable).mp h0
    have hdom_s : ∀ᵐ z ∂(σ.restrict s), γ.rnDeriv σ z = 0 → w z = 0 :=
      ae_restrict_of_ae hdom
    refine (lintegral_eq_zero_iff' hw_meas.ennreal_ofReal.aemeasurable).mpr ?_
    filter_upwards [hae0, hdom_s] with z hz1 hz2
    simp [hz2 hz1]
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hη_ac]
  have hlt : ∀ᵐ z ∂σ, γ.rnDeriv σ z < ∞ := Measure.rnDeriv_lt_top γ σ
  have hrad_η : η.rnDeriv σ =ᵐ[σ] fun z ↦ ENNReal.ofReal (w z) :=
    Measure.rnDeriv_withDensity σ hw_meas.ennreal_ofReal
  have hchain : η.rnDeriv σ =ᵐ[σ] fun z ↦ η.rnDeriv γ z * γ.rnDeriv σ z :=
    (Measure.rnDeriv_mul_rnDeriv (κ := σ) hη_ac).symm
  have hrew : ∫⁻ z, ENNReal.ofReal (InformationTheory.klFun (η.rnDeriv γ z).toReal) ∂γ =
      ∫⁻ z, γ.rnDeriv σ z *
        ENNReal.ofReal (InformationTheory.klFun (η.rnDeriv γ z).toReal) ∂σ := by
    have h := lintegral_withDensity_eq_lintegral_mul₀ (μ := σ)
      (Measure.measurable_rnDeriv γ σ).aemeasurable
      ((InformationTheory.measurable_klFun.comp
        (Measure.measurable_rnDeriv η γ).ennreal_toReal).ennreal_ofReal).aemeasurable
    rw [Measure.withDensity_rnDeriv_eq γ σ hγσ] at h
    exact h.trans (lintegral_congr fun _ ↦ rfl)
  rw [hrew]
  refine lintegral_congr_ae ?_
  filter_upwards [hlt, hrad_η, hchain, hdom] with z htop hησ hch hd
  by_cases hγ0 : γ.rnDeriv σ z = 0
  · simp [hγ0]
  · have hpos_real : (γ.rnDeriv σ z).toReal ≠ 0 :=
      (ENNReal.toReal_pos hγ0 htop.ne).ne'
    have hquot : (η.rnDeriv γ z).toReal = w z / (γ.rnDeriv σ z).toReal := by
      have hmul_eq : η.rnDeriv γ z * γ.rnDeriv σ z = ENNReal.ofReal (w z) :=
        hch.symm.trans hησ
      have htr := congrArg ENNReal.toReal hmul_eq
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw_nn z)] at htr
      exact (eq_div_iff hpos_real).mpr htr
    rw [ite_eq_right_iff.mpr fun h ↦ (hpos_real h).elim, hquot,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop.ne]

end PureMeasure

/-! ### 3. OET transport cost kernel and static WFR / OET functionals -/

section PseudoMetricOnly

variable {X : Type*} [PseudoMetricSpace X]

/-- OET transport cost kernel $c_\delta(x, y) = -2 \ln \overline{\cos}(d(x, y) / (2\delta))$ when
$\overline{\cos}(d(x, y) / (2\delta)) > 0$, and $+\infty$ beyond the cut locus
$d(x, y) \ge \pi \delta$. -/
def oetCostKernel (δ : ℝ) (z : X × X) : ℝ≥0∞ :=
  if 0 < truncCos (dist z.1 z.2 / (2 * δ)) then
    ENNReal.ofReal (-2 * Real.log (truncCos (dist z.1 z.2 / (2 * δ))))
  else ∞

/-- Definitional unfolding of `oetCostKernel`. -/
theorem oetCostKernel_def (δ : ℝ) (z : X × X) :
    oetCostKernel δ z =
      if 0 < truncCos (dist z.1 z.2 / (2 * δ)) then
        ENNReal.ofReal (-2 * Real.log (truncCos (dist z.1 z.2 / (2 * δ))))
      else ∞ :=
  rfl

end PseudoMetricOnly

section MetricMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Static WFR semi-coupling functional evaluated with respect to an explicit reference measure
`σ` on `X × X`:
$2\delta^2 \bigl(\gamma_0(X^2) + \gamma_1(X^2) - 2 \int
\sqrt{\frac{\mathrm{d}\gamma_0}{\mathrm{d}\sigma}\frac{\mathrm{d}\gamma_1}{\mathrm{d}\sigma}}\,
\overline{\cos}(d(x,y)/(2\delta))\,\mathrm{d}\sigma\bigr)$. -/
def staticWfrFunctionalWith (δ : ℝ) (γ₀ γ₁ σ : Measure (X × X)) : ℝ :=
  2 * δ ^ 2 * (γ₀.real univ + γ₁.real univ -
    2 * ∫ z, Real.sqrt ((γ₀.rnDeriv σ z).toReal * (γ₁.rnDeriv σ z).toReal) *
      truncCos (dist z.1 z.2 / (2 * δ)) ∂σ)

/-- Definitional unfolding of `staticWfrFunctionalWith`. -/
theorem staticWfrFunctionalWith_def (δ : ℝ) (γ₀ γ₁ σ : Measure (X × X)) :
    staticWfrFunctionalWith δ γ₀ γ₁ σ =
      2 * δ ^ 2 * (γ₀.real univ + γ₁.real univ -
        2 * ∫ z, Real.sqrt ((γ₀.rnDeriv σ z).toReal * (γ₁.rnDeriv σ z).toReal) *
          truncCos (dist z.1 z.2 / (2 * δ)) ∂σ) :=
  rfl

/-- Canonical static WFR semi-coupling functional evaluated against the canonical dominating
measure `γ₀ + γ₁`. -/
def staticWfrFunctional (δ : ℝ) (γ₀ γ₁ : Measure (X × X)) : ℝ :=
  staticWfrFunctionalWith δ γ₀ γ₁ (γ₀ + γ₁)

/-- Definitional unfolding of `staticWfrFunctional`. -/
theorem staticWfrFunctional_def (δ : ℝ) (γ₀ γ₁ : Measure (X × X)) :
    staticWfrFunctional δ γ₀ γ₁ = staticWfrFunctionalWith δ γ₀ γ₁ (γ₀ + γ₁) :=
  rfl

/-- Static WFR squared value: infimum of `staticWfrFunctional δ γ₀ γ₁` over all semi-couplings
`MeasureTheory.IsSemiCoupling γ₀ γ₁ μ₀ μ₁`. -/
def staticWfrSqValue (δ : ℝ) (μ₀ μ₁ : Measure X) : ℝ :=
  sInf {r : ℝ | ∃ γ₀ γ₁, MeasureTheory.IsSemiCoupling γ₀ γ₁ μ₀ μ₁ ∧
    staticWfrFunctional δ γ₀ γ₁ = r}

/-- Definitional unfolding of `staticWfrSqValue`. -/
theorem staticWfrSqValue_def (δ : ℝ) (μ₀ μ₁ : Measure X) :
    staticWfrSqValue δ μ₀ μ₁ =
      sInf {r : ℝ | ∃ γ₀ γ₁, MeasureTheory.IsSemiCoupling γ₀ γ₁ μ₀ μ₁ ∧
        staticWfrFunctional δ γ₀ γ₁ = r} :=
  rfl

/-- Optimal entropy-transport (OET) objective functional on `γ : Measure (X × X)` between
marginals `μ₀, μ₁ : Measure X`:
$2\delta^2 \bigl(\int c_\delta\,\mathrm{d}\gamma + \mathrm{KL}(\pi_{0\#}\gamma \| \mu_0) +
\mathrm{KL}(\pi_{1\#}\gamma \| \mu_1)\bigr)$. -/
def oetFunctional (δ : ℝ) (μ₀ μ₁ : Measure X) (γ : Measure (X × X)) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * δ ^ 2) *
    ((∫⁻ z, oetCostKernel δ z ∂γ) +
      InformationTheory.klDiv (γ.map Prod.fst) μ₀ +
      InformationTheory.klDiv (γ.map Prod.snd) μ₁)

/-- Definitional unfolding of `oetFunctional`. -/
theorem oetFunctional_def (δ : ℝ) (μ₀ μ₁ : Measure X) (γ : Measure (X × X)) :
    oetFunctional δ μ₀ μ₁ γ =
      ENNReal.ofReal (2 * δ ^ 2) *
        ((∫⁻ z, oetCostKernel δ z ∂γ) +
          InformationTheory.klDiv (γ.map Prod.fst) μ₀ +
          InformationTheory.klDiv (γ.map Prod.snd) μ₁) :=
  rfl

/-- Optimal entropy-transport (OET) infimal value over all finite nonnegative plans
$\gamma \in \mathcal{M}_+(X^2)$. -/
def oetValue (δ : ℝ) (μ₀ μ₁ : Measure X) : ℝ≥0∞ :=
  ⨅ (γ : Measure (X × X)) (_ : IsFiniteMeasure γ), oetFunctional δ μ₀ μ₁ γ

/-- Definitional unfolding of `oetValue`. -/
theorem oetValue_def (δ : ℝ) (μ₀ μ₁ : Measure X) :
    oetValue δ μ₀ μ₁ =
      ⨅ (γ : Measure (X × X)) (_ : IsFiniteMeasure γ), oetFunctional δ μ₀ μ₁ γ :=
  rfl

/-- Joint measurability of `truncCos (dist z.1 z.2 / (2 * δ))` on `X × X`. -/
theorem measurable_truncCos_dist [OpensMeasurableSpace (X × X)] (δ : ℝ) :
    Measurable fun z : X × X ↦ truncCos (dist z.1 z.2 / (2 * δ)) :=
  (continuous_truncCos.comp (continuous_dist.div_const (2 * δ))).measurable

/-- Joint measurability of `oetCostKernel δ` on `X × X`. -/
theorem measurable_oetCostKernel [OpensMeasurableSpace (X × X)] (δ : ℝ) :
    Measurable (oetCostKernel (X := X) δ) := by
  have hc : Measurable fun z : X × X ↦ truncCos (dist z.1 z.2 / (2 * δ)) :=
    measurable_truncCos_dist δ
  have hset : MeasurableSet {z : X × X | 0 < truncCos (dist z.1 z.2 / (2 * δ))} :=
    measurableSet_lt measurable_const hc
  refine Measurable.ite hset ?_ measurable_const
  exact ((hc.log).const_mul (-2)).ennreal_ofReal

/-- **Dominating-measure invariance** of `staticWfrFunctionalWith`: for any finite dominating
measure `σ` with `γ₀ ≪ σ` and `γ₁ ≪ σ`, `staticWfrFunctionalWith δ γ₀ γ₁ σ` coincides with
`staticWfrFunctional δ γ₀ γ₁`. -/
theorem staticWfrFunctionalWith_eq (δ : ℝ) {γ₀ γ₁ σ : Measure (X × X)}
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] [IsFiniteMeasure σ]
    (h₀ : γ₀ ≪ σ) (h₁ : γ₁ ≪ σ) :
    staticWfrFunctionalWith δ γ₀ γ₁ σ = staticWfrFunctional δ γ₀ γ₁ := by
  rw [staticWfrFunctional_def, staticWfrFunctionalWith_def, staticWfrFunctionalWith_def]
  congr 2
  congr 1
  set τ : Measure (X × X) := γ₀ + γ₁
  have hτσ : τ ≪ σ := h₀.add_left h₁
  have hγ₀τ : γ₀ ≪ τ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hγ₁τ : γ₁ ≪ τ := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hchain₀ : γ₀.rnDeriv σ =ᵐ[σ] fun z ↦ γ₀.rnDeriv τ z * τ.rnDeriv σ z :=
    (Measure.rnDeriv_mul_rnDeriv (κ := σ) hγ₀τ).symm
  have hchain₁ : γ₁.rnDeriv σ =ᵐ[σ] fun z ↦ γ₁.rnDeriv τ z * τ.rnDeriv σ z :=
    (Measure.rnDeriv_mul_rnDeriv (κ := σ) hγ₁τ).symm
  have hlt_τ : ∀ᵐ z ∂σ, τ.rnDeriv σ z < ∞ := Measure.rnDeriv_lt_top τ σ
  have hlt₀ := ae_rnDeriv_lt_top_of_ne_zero' (μ := γ₀) hτσ
  have hlt₁ := ae_rnDeriv_lt_top_of_ne_zero' (μ := γ₁) hτσ
  have hrew : ∫ z, Real.sqrt ((γ₀.rnDeriv τ z).toReal * (γ₁.rnDeriv τ z).toReal) *
      truncCos (dist z.1 z.2 / (2 * δ)) ∂τ =
      ∫ z, (τ.rnDeriv σ z).toReal *
        (Real.sqrt ((γ₀.rnDeriv τ z).toReal * (γ₁.rnDeriv τ z).toReal) *
          truncCos (dist z.1 z.2 / (2 * δ))) ∂σ := by
    have h := integral_withDensity_eq_integral_toReal_smul
      (Measure.measurable_rnDeriv τ σ) hlt_τ
      (fun z ↦ Real.sqrt ((γ₀.rnDeriv τ z).toReal * (γ₁.rnDeriv τ z).toReal) *
        truncCos (dist z.1 z.2 / (2 * δ)))
    rwa [Measure.withDensity_rnDeriv_eq τ σ hτσ] at h
  rw [hrew]
  refine integral_congr_ae ?_
  filter_upwards [hchain₀, hchain₁, hlt_τ, hlt₀, hlt₁] with z hz₀ hz₁ htop _ _
  by_cases hτ0 : τ.rnDeriv σ z = 0
  · simp [hz₀, hz₁, hτ0]
  · rw [hz₀, hz₁, ENNReal.toReal_mul, ENNReal.toReal_mul]
    set a := (γ₀.rnDeriv τ z).toReal
    set b := (γ₁.rnDeriv τ z).toReal
    set t := (τ.rnDeriv σ z).toReal
    have ht : 0 ≤ t := ENNReal.toReal_nonneg
    have hmul : a * t * (b * t) = t ^ 2 * (a * b) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
    ring

/-- Integrability of the static WFR Hellinger–cosine cross integrand for finite `γ₀, γ₁`. -/
theorem integrable_staticWfrCross [OpensMeasurableSpace (X × X)] (δ : ℝ)
    (γ₀ γ₁ σ : Measure (X × X)) [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] :
    Integrable (fun z ↦ Real.sqrt ((γ₀.rnDeriv σ z).toReal * (γ₁.rnDeriv σ z).toReal) *
      truncCos (dist z.1 z.2 / (2 * δ))) σ := by
  have hmeas : AEStronglyMeasurable
      (fun z ↦ Real.sqrt ((γ₀.rnDeriv σ z).toReal * (γ₁.rnDeriv σ z).toReal) *
        truncCos (dist z.1 z.2 / (2 * δ))) σ :=
    ((((Measure.measurable_rnDeriv γ₀ σ).ennreal_toReal.mul
      (Measure.measurable_rnDeriv γ₁ σ).ennreal_toReal).sqrt).mul
      (measurable_truncCos_dist δ)).aestronglyMeasurable
  have hdom : Integrable (fun z ↦ ((γ₀.rnDeriv σ z).toReal + (γ₁.rnDeriv σ z).toReal) / 2) σ :=
    (Measure.integrable_toReal_rnDeriv.add Measure.integrable_toReal_rnDeriv).div_const 2
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  set a := (γ₀.rnDeriv σ z).toReal
  set b := (γ₁.rnDeriv σ z).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul ha]
  have h1 : Real.sqrt a * Real.sqrt b * |truncCos (dist z.1 z.2 / (2 * δ))| ≤
      Real.sqrt a * Real.sqrt b :=
    mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have h2 : Real.sqrt a * Real.sqrt b ≤ (a + b) / 2 := by
    have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  exact h1.trans h2

/-- Nonnegativity of `staticWfrFunctionalWith` for finite measures. -/
theorem staticWfrFunctionalWith_nonneg (δ : ℝ) (γ₀ γ₁ σ : Measure (X × X))
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] :
    0 ≤ staticWfrFunctionalWith δ γ₀ γ₁ σ := by
  rw [staticWfrFunctionalWith_def]
  refine mul_nonneg (by positivity) ?_
  by_cases hint : Integrable
      (fun z ↦ Real.sqrt ((γ₀.rnDeriv σ z).toReal * (γ₁.rnDeriv σ z).toReal) *
        truncCos (dist z.1 z.2 / (2 * δ))) σ
  · have hdom : Integrable (fun z ↦ ((γ₀.rnDeriv σ z).toReal + (γ₁.rnDeriv σ z).toReal) / 2) σ :=
      (Measure.integrable_toReal_rnDeriv.add Measure.integrable_toReal_rnDeriv).div_const 2
    have hle_int : ∫ z, Real.sqrt ((γ₀.rnDeriv σ z).toReal * (γ₁.rnDeriv σ z).toReal) *
        truncCos (dist z.1 z.2 / (2 * δ)) ∂σ ≤
        ∫ z, ((γ₀.rnDeriv σ z).toReal + (γ₁.rnDeriv σ z).toReal) / 2 ∂σ := by
      refine integral_mono hint hdom fun z ↦ ?_
      set a := (γ₀.rnDeriv σ z).toReal
      set b := (γ₁.rnDeriv σ z).toReal
      have ha : 0 ≤ a := ENNReal.toReal_nonneg
      have hb : 0 ≤ b := ENNReal.toReal_nonneg
      rw [Real.sqrt_mul ha]
      have hk : truncCos (dist z.1 z.2 / (2 * δ)) ≤ 1 := truncCos_le_one _
      have hmul : 0 ≤ Real.sqrt a * Real.sqrt b := by positivity
      have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
      have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
      nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
    have hle₀ := integral_toReal_rnDeriv_le' γ₀ σ
    have hle₁ := integral_toReal_rnDeriv_le' γ₁ σ
    have hdiv_add : ∫ z, ((γ₀.rnDeriv σ z).toReal + (γ₁.rnDeriv σ z).toReal) / 2 ∂σ =
        ((∫ z, (γ₀.rnDeriv σ z).toReal ∂σ) + ∫ z, (γ₁.rnDeriv σ z).toReal ∂σ) / 2 := by
      rw [integral_div, integral_add (f := fun z ↦ (γ₀.rnDeriv σ z).toReal)
        (g := fun z ↦ (γ₁.rnDeriv σ z).toReal) Measure.integrable_toReal_rnDeriv
        Measure.integrable_toReal_rnDeriv]
    linarith
  · rw [integral_undef hint, mul_zero, sub_zero]
    exact add_nonneg measureReal_nonneg measureReal_nonneg

/-- Nonnegativity of `staticWfrFunctional` for finite measures. -/
theorem staticWfrFunctional_nonneg (δ : ℝ) (γ₀ γ₁ : Measure (X × X))
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] :
    0 ≤ staticWfrFunctional δ γ₀ γ₁ :=
  staticWfrFunctionalWith_nonneg δ γ₀ γ₁ (γ₀ + γ₁)

/-- The set of static WFR functional values over semi-couplings is nonempty. -/
theorem staticWfrFunctional_set_nonempty (δ : ℝ) (μ₀ μ₁ : Measure X) :
    {r : ℝ | ∃ γ₀ γ₁, MeasureTheory.IsSemiCoupling γ₀ γ₁ μ₀ μ₁ ∧
      staticWfrFunctional δ γ₀ γ₁ = r}.Nonempty :=
  ⟨staticWfrFunctional δ (μ₀.map fun x ↦ (x, x)) (μ₁.map fun x ↦ (x, x)),
    _, _, MeasureTheory.isSemiCoupling_diag μ₀ μ₁, rfl⟩

/-- For finite measures `μ₀, μ₁`, the set of static WFR functional values over semi-couplings is
bounded below by `0`. -/
theorem staticWfrFunctional_set_bddBelow (δ : ℝ) (μ₀ μ₁ : Measure X)
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] :
    BddBelow {r : ℝ | ∃ γ₀ γ₁, MeasureTheory.IsSemiCoupling γ₀ γ₁ μ₀ μ₁ ∧
      staticWfrFunctional δ γ₀ γ₁ = r} := by
  refine ⟨0, ?_⟩
  rintro r ⟨γ₀, γ₁, hsc, rfl⟩
  have := hsc.isFiniteMeasure_fst
  have := hsc.isFiniteMeasure_snd
  exact staticWfrFunctional_nonneg δ γ₀ γ₁

/-- Nonnegativity of `staticWfrSqValue` for finite measures. -/
theorem staticWfrSqValue_nonneg (δ : ℝ) (μ₀ μ₁ : Measure X)
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] :
    0 ≤ staticWfrSqValue δ μ₀ μ₁ := by
  rw [staticWfrSqValue_def]
  refine Real.sInf_nonneg ?_
  rintro r ⟨γ₀, γ₁, hsc, rfl⟩
  have := hsc.isFiniteMeasure_fst
  have := hsc.isFiniteMeasure_snd
  exact staticWfrFunctional_nonneg δ γ₀ γ₁

/-- Pointwise algebraic identity relating the OET transport-plus-KL integrand at the geometric-mean
weight `w = √(a * b) * c` to the static WFR integrand `a + b - 2 * w`. -/
theorem pointwise_oet_eq_staticWfr {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let w := Real.sqrt (a * b) * c
    (if 0 < c then ENNReal.ofReal (-2 * Real.log c) else ∞) * ENNReal.ofReal w +
      (if a = 0 then 0 else ENNReal.ofReal (a * InformationTheory.klFun (w / a))) +
      (if b = 0 then 0 else ENNReal.ofReal (b * InformationTheory.klFun (w / b))) =
      ENNReal.ofReal (a + b - 2 * w) := by
  intro w
  have hw0 : 0 ≤ w := mul_nonneg (Real.sqrt_nonneg _) hc0
  by_cases hw : w = 0
  · have hterm1 : (if 0 < c then ENNReal.ofReal (-2 * Real.log c) else ∞) *
        ENNReal.ofReal w = 0 := by
      simp [hw]
    have hterm2 : (if a = 0 then 0 else ENNReal.ofReal (a * InformationTheory.klFun (w / a))) =
        ENNReal.ofReal a := by
      by_cases ha0 : a = 0
      · simp [ha0]
      · simp [ha0, hw, InformationTheory.klFun_zero]
    have hterm3 : (if b = 0 then 0 else ENNReal.ofReal (b * InformationTheory.klFun (w / b))) =
        ENNReal.ofReal b := by
      by_cases hb0 : b = 0
      · simp [hb0]
      · simp [hb0, hw, InformationTheory.klFun_zero]
    rw [hterm1, hterm2, hterm3, zero_add, ← ENNReal.ofReal_add ha hb, hw]
    ring_nf
  · have hw_pos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hw)
    have hc_pos : 0 < c := by
      by_contra h
      push Not at h
      have hc0' : c = 0 := le_antisymm h hc0
      simp [w, hc0'] at hw
    have ha_pos : 0 < a := by
      by_contra h
      push Not at h
      have ha0 : a = 0 := le_antisymm h ha
      simp [w, ha0] at hw
    have hb_pos : 0 < b := by
      by_contra h
      push Not at h
      have hb0 : b = 0 := le_antisymm h hb
      simp [w, hb0] at hw
    have hlogc_nonpos : Real.log c ≤ 0 := Real.log_nonpos hc0 hc1
    have hterm1_nn : 0 ≤ -2 * Real.log c := by linarith
    have hterm2_nn : 0 ≤ a * InformationTheory.klFun (w / a) :=
      mul_nonneg ha (InformationTheory.klFun_nonneg (div_nonneg hw0 ha))
    have hterm3_nn : 0 ≤ b * InformationTheory.klFun (w / b) :=
      mul_nonneg hb (InformationTheory.klFun_nonneg (div_nonneg hw0 hb))
    rw [ite_eq_left_iff.mpr fun h ↦ (h hc_pos).elim,
      ite_eq_right_iff.mpr fun h ↦ (ha_pos.ne' h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hb_pos.ne' h).elim,
      ← ENNReal.ofReal_mul hterm1_nn,
      ← ENNReal.ofReal_add (mul_nonneg hterm1_nn hw0) hterm2_nn,
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hterm1_nn hw0) hterm2_nn) hterm3_nn]
    congr 1
    have hlog_sq : Real.log (w / a) + Real.log (w / b) = 2 * Real.log c := by
      rw [← Real.log_mul (div_pos hw_pos ha_pos).ne' (div_pos hw_pos hb_pos).ne']
      have hprod : (w / a) * (w / b) = c ^ 2 := by
        have hsq : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha hb)
        dsimp only [w]
        field_simp [ha_pos.ne', hb_pos.ne']
        nlinarith [hsq]
      rw [hprod, Real.log_pow]
      ring
    simp only [InformationTheory.klFun_apply]
    have hmul_a : a * (w / a * Real.log (w / a) + 1 - w / a) =
        w * Real.log (w / a) + a - w := by
      field_simp [ha_pos.ne']
    have hmul_b : b * (w / b * Real.log (w / b) + 1 - w / b) =
        w * Real.log (w / b) + b - w := by
      field_simp [hb_pos.ne']
    rw [hmul_a, hmul_b]
    linarith [show w * Real.log (w / a) + w * Real.log (w / b) = w * (2 * Real.log c) by
      rw [← mul_add, hlog_sq]]

/-- **Semi-coupling → OET upper bound**: for finite measures `μ₀, μ₁`, `0 < δ`, and any
semi-coupling `IsSemiCoupling γ₀ γ₁ μ₀ μ₁`, the induced plan
$\gamma = \sqrt{\frac{\mathrm{d}\gamma_0}{\mathrm{d}(\gamma_0+\gamma_1)}
\frac{\mathrm{d}\gamma_1}{\mathrm{d}(\gamma_0+\gamma_1)}}\,\overline{\cos}(d/(2\delta))\,
(\gamma_0+\gamma_1)$ satisfies
`oetFunctional δ μ₀ μ₁ γ ≤ ENNReal.ofReal (staticWfrFunctional δ γ₀ γ₁)`. -/
theorem oetFunctional_le_ofReal_staticWfrFunctional [OpensMeasurableSpace (X × X)]
    {δ : ℝ} (hδ : 0 < δ) {μ₀ μ₁ : Measure X} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    {γ₀ γ₁ : Measure (X × X)} (hsc : MeasureTheory.IsSemiCoupling γ₀ γ₁ μ₀ μ₁) :
    let σ := γ₀ + γ₁
    let γ := σ.withDensity (fun z ↦ ENNReal.ofReal
      (Real.sqrt ((γ₀.rnDeriv σ z).toReal * (γ₁.rnDeriv σ z).toReal) *
        truncCos (dist z.1 z.2 / (2 * δ))))
    oetFunctional δ μ₀ μ₁ γ ≤ ENNReal.ofReal (staticWfrFunctional δ γ₀ γ₁) := by
  have : IsFiniteMeasure γ₀ := hsc.isFiniteMeasure_fst
  have : IsFiniteMeasure γ₁ := hsc.isFiniteMeasure_snd
  intro σ γ
  set w : X × X → ℝ := fun z ↦
    Real.sqrt ((γ₀.rnDeriv σ z).toReal * (γ₁.rnDeriv σ z).toReal) *
      truncCos (dist z.1 z.2 / (2 * δ))
  have hw_meas : Measurable w :=
    ((((Measure.measurable_rnDeriv γ₀ σ).ennreal_toReal.mul
      (Measure.measurable_rnDeriv γ₁ σ).ennreal_toReal).sqrt).mul
      (measurable_truncCos_dist δ))
  have hc_nn : ∀ z : X × X, 0 ≤ truncCos (dist z.1 z.2 / (2 * δ)) := fun z ↦
    truncCos_nonneg (div_nonneg dist_nonneg (by positivity))
  have hw_nn : ∀ z, 0 ≤ w z := fun z ↦ mul_nonneg (Real.sqrt_nonneg _) (hc_nn z)
  have hγ_fin : IsFiniteMeasure γ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : Integrable w σ := integrable_staticWfrCross δ γ₀ γ₁ σ
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hw_nn)]
    exact ENNReal.ofReal_lt_top
  have hdp₀ : InformationTheory.klDiv (γ.map Prod.fst) μ₀ ≤ InformationTheory.klDiv γ γ₀ := by
    rw [← hsc.1]
    exact InformationTheory.klDiv_map_le γ γ₀ measurable_fst
  have hdp₁ : InformationTheory.klDiv (γ.map Prod.snd) μ₁ ≤ InformationTheory.klDiv γ γ₁ := by
    rw [← hsc.2]
    exact InformationTheory.klDiv_map_le γ γ₁ measurable_snd
  have hγ₀σ : γ₀ ≪ σ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hγ₁σ : γ₁ ≪ σ := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hkl₀ := klDiv_withDensity_eq_lintegral hw_meas hw_nn hγ₀σ
    (Filter.Eventually.of_forall fun z hz ↦ by simp [w, hz]) hγ_fin
  have hkl₁ := klDiv_withDensity_eq_lintegral hw_meas hw_nn hγ₁σ
    (Filter.Eventually.of_forall fun z hz ↦ by simp [w, hz]) hγ_fin
  have hcost : ∫⁻ z, oetCostKernel δ z ∂γ =
      ∫⁻ z, oetCostKernel δ z * ENNReal.ofReal (w z) ∂σ := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw_meas.ennreal_ofReal.aemeasurable
      (measurable_oetCostKernel δ).aemeasurable]
    exact lintegral_congr fun _ ↦ mul_comm _ _
  have hsum_eq : (∫⁻ z, oetCostKernel δ z ∂γ) + InformationTheory.klDiv γ γ₀ +
      InformationTheory.klDiv γ γ₁ =
      ∫⁻ z, ENNReal.ofReal ((γ₀.rnDeriv σ z).toReal + (γ₁.rnDeriv σ z).toReal - 2 * w z) ∂σ := by
    rw [hcost, hkl₀, hkl₁]
    set f₁ : X × X → ℝ≥0∞ := fun z ↦ oetCostKernel δ z * ENNReal.ofReal (w z)
    set f₂ : X × X → ℝ≥0∞ := fun z ↦ if (γ₀.rnDeriv σ z).toReal = 0 then (0 : ℝ≥0∞) else
      ENNReal.ofReal ((γ₀.rnDeriv σ z).toReal *
        InformationTheory.klFun (w z / (γ₀.rnDeriv σ z).toReal))
    set f₃ : X × X → ℝ≥0∞ := fun z ↦ if (γ₁.rnDeriv σ z).toReal = 0 then (0 : ℝ≥0∞) else
      ENNReal.ofReal ((γ₁.rnDeriv σ z).toReal *
        InformationTheory.klFun (w z / (γ₁.rnDeriv σ z).toReal))
    have hm1 : Measurable f₁ := (measurable_oetCostKernel δ).mul hw_meas.ennreal_ofReal
    have hm2 : Measurable f₂ := by
      have hset : MeasurableSet {z : X × X | (γ₀.rnDeriv σ z).toReal = 0} :=
        measurableSet_eq_fun (Measure.measurable_rnDeriv γ₀ σ).ennreal_toReal measurable_const
      refine Measurable.ite hset measurable_const ?_
      exact (((Measure.measurable_rnDeriv γ₀ σ).ennreal_toReal).mul
        (InformationTheory.measurable_klFun.comp
          (hw_meas.div (Measure.measurable_rnDeriv γ₀ σ).ennreal_toReal))).ennreal_ofReal
    calc (∫⁻ z, f₁ z ∂σ) + (∫⁻ z, f₂ z ∂σ) + ∫⁻ z, f₃ z ∂σ
        = (∫⁻ z, (f₁ z + f₂ z) ∂σ) + ∫⁻ z, f₃ z ∂σ := by
            rw [← lintegral_add_left hm1 f₂]
      _ = ∫⁻ z, (f₁ z + f₂ z + f₃ z) ∂σ := by
            rw [← lintegral_add_left (f := fun z ↦ f₁ z + f₂ z) (hm1.add hm2) f₃]
      _ = ∫⁻ z, ENNReal.ofReal
            ((γ₀.rnDeriv σ z).toReal + (γ₁.rnDeriv σ z).toReal - 2 * w z) ∂σ := by
            refine lintegral_congr fun z ↦ ?_
            exact pointwise_oet_eq_staticWfr ENNReal.toReal_nonneg ENNReal.toReal_nonneg
              (hc_nn z) (truncCos_le_one _)
  have hint₀ : Integrable (fun z ↦ (γ₀.rnDeriv σ z).toReal) σ := Measure.integrable_toReal_rnDeriv
  have hint₁ : Integrable (fun z ↦ (γ₁.rnDeriv σ z).toReal) σ := Measure.integrable_toReal_rnDeriv
  have hint_w : Integrable w σ := integrable_staticWfrCross δ γ₀ γ₁ σ
  have hint_full : Integrable (fun z ↦ (γ₀.rnDeriv σ z).toReal + (γ₁.rnDeriv σ z).toReal -
      2 * w z) σ := (hint₀.add hint₁).sub (hint_w.const_mul 2)
  have hnn_full : ∀ z, 0 ≤ (γ₀.rnDeriv σ z).toReal + (γ₁.rnDeriv σ z).toReal - 2 * w z :=
    fun z ↦ by
      set a := (γ₀.rnDeriv σ z).toReal
      set b := (γ₁.rnDeriv σ z).toReal
      have ha : 0 ≤ a := ENNReal.toReal_nonneg
      have hb : 0 ≤ b := ENNReal.toReal_nonneg
      have hk : truncCos (dist z.1 z.2 / (2 * δ)) ≤ 1 := truncCos_le_one _
      have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
      have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
      have hw_eq : w z = Real.sqrt a * Real.sqrt b * truncCos (dist z.1 z.2 / (2 * δ)) := by
        dsimp only [w, a, b]
        rw [Real.sqrt_mul ha]
      rw [hw_eq]
      have hmul : 0 ≤ Real.sqrt a * Real.sqrt b := by positivity
      nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  have hint_eq : ∫ z, ((γ₀.rnDeriv σ z).toReal + (γ₁.rnDeriv σ z).toReal - 2 * w z) ∂σ =
      γ₀.real univ + γ₁.real univ - 2 * ∫ z, w z ∂σ := by
    have h0 : ∫ z, (γ₀.rnDeriv σ z).toReal ∂σ = γ₀.real univ := by
      simpa [Measure.real] using Measure.integral_toReal_rnDeriv hγ₀σ
    have h1 : ∫ z, (γ₁.rnDeriv σ z).toReal ∂σ = γ₁.real univ := by
      simpa [Measure.real] using Measure.integral_toReal_rnDeriv hγ₁σ
    rw [integral_sub (f := fun z ↦ (γ₀.rnDeriv σ z).toReal + (γ₁.rnDeriv σ z).toReal)
      (g := fun z ↦ 2 * w z) (hint₀.add hint₁) (hint_w.const_mul 2),
      integral_add (f := fun z ↦ (γ₀.rnDeriv σ z).toReal)
      (g := fun z ↦ (γ₁.rnDeriv σ z).toReal) hint₀ hint₁,
      integral_const_mul, h0, h1]
  calc oetFunctional δ μ₀ μ₁ γ
      ≤ ENNReal.ofReal (2 * δ ^ 2) *
          ((∫⁻ z, oetCostKernel δ z ∂γ) + InformationTheory.klDiv γ γ₀ +
            InformationTheory.klDiv γ γ₁) := by
        rw [oetFunctional_def]
        gcongr
    _ = ENNReal.ofReal (2 * δ ^ 2) *
          ENNReal.ofReal (γ₀.real univ + γ₁.real univ - 2 * ∫ z, w z ∂σ) := by
        rw [hsum_eq, ← ofReal_integral_eq_lintegral_ofReal hint_full
          (Filter.Eventually.of_forall hnn_full), hint_eq]
    _ = ENNReal.ofReal (staticWfrFunctional δ γ₀ γ₁) := by
        rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * δ ^ 2),
          staticWfrFunctional_def, staticWfrFunctionalWith_def]

private lemma one_sub_sqrt_mul_le_neg_log {u v c : ℝ} (hu : 0 < u) (hv : 0 < v) (hc : 0 < c) :
    2 - 2 * (Real.sqrt (u * v) * c) ≤ -2 * Real.log c - Real.log u - Real.log v := by
  have hp : 0 < Real.sqrt (u * v) * c := mul_pos (Real.sqrt_pos.mpr (mul_pos hu hv)) hc
  have hlog : Real.log (Real.sqrt (u * v) * c) =
      (Real.log u + Real.log v) / 2 + Real.log c := by
    rw [Real.log_mul (Real.sqrt_pos.mpr (mul_pos hu hv)).ne' hc.ne',
      Real.log_sqrt (mul_pos hu hv).le, Real.log_mul hu.ne' hv.ne']
  have hle := Real.log_le_sub_one_of_pos hp
  linarith [hlog]

private lemma integral_oetCross_le_staticWfrCross [OpensMeasurableSpace (X × X)]
    {δ : ℝ} (hδ : 0 < δ) (μ₀ μ₁ : Measure X) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (γ : Measure (X × X)) [IsFiniteMeasure γ] :
    let γ₀ := oetCompletedFst μ₀ γ
    let γ₁ := oetCompletedSnd μ₁ γ
    let σ := γ + γ₀ + γ₁
    ∫ z, Real.sqrt ((μ₀.rnDeriv (γ.map Prod.fst) z.1).toReal *
        (μ₁.rnDeriv (γ.map Prod.snd) z.2).toReal) *
        truncCos (dist z.1 z.2 / (2 * δ)) ∂γ ≤
      ∫ z, Real.sqrt ((γ₀.rnDeriv σ z).toReal * (γ₁.rnDeriv σ z).toReal) *
        truncCos (dist z.1 z.2 / (2 * δ)) ∂σ := by
  intro γ₀ γ₁ σ
  have : IsFiniteMeasure (γ.map Prod.fst) := Measure.isFiniteMeasure_map γ Prod.fst
  have : IsFiniteMeasure (γ.map Prod.snd) := Measure.isFiniteMeasure_map γ Prod.snd
  have hsc := isSemiCoupling_oetCompleted μ₀ μ₁ γ
  have : IsFiniteMeasure γ₀ := hsc.isFiniteMeasure_fst
  have : IsFiniteMeasure γ₁ := hsc.isFiniteMeasure_snd
  have hγσ : γ ≪ σ :=
    ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)).absolutelyContinuous
  have hf₀_meas : Measurable fun z : X × X ↦ μ₀.rnDeriv (γ.map Prod.fst) z.1 :=
    (Measure.measurable_rnDeriv _ _).comp measurable_fst
  have hf₁_meas : Measurable fun z : X × X ↦ μ₁.rnDeriv (γ.map Prod.snd) z.2 :=
    (Measure.measurable_rnDeriv _ _).comp measurable_snd
  have hres₀_fin : IsFiniteMeasure (oetRescaledFst μ₀ γ) :=
    isFiniteMeasure_of_le γ₀ (Measure.le_add_right le_rfl)
  have hres₁_fin : IsFiniteMeasure (oetRescaledSnd μ₁ γ) :=
    isFiniteMeasure_of_le γ₁ (Measure.le_add_right le_rfl)
  have hsing₀_fin : IsFiniteMeasure ((μ₀.singularPart (γ.map Prod.fst)).map (fun x ↦ (x, x))) :=
    isFiniteMeasure_of_le γ₀ (Measure.le_add_left le_rfl)
  have hsing₁_fin : IsFiniteMeasure ((μ₁.singularPart (γ.map Prod.snd)).map (fun y ↦ (y, y))) :=
    isFiniteMeasure_of_le γ₁ (Measure.le_add_left le_rfl)
  have hrn_res₀ : (oetRescaledFst μ₀ γ).rnDeriv σ ≤ᵐ[σ] γ₀.rnDeriv σ := by
    have hadd := Measure.rnDeriv_add' (oetRescaledFst μ₀ γ)
      ((μ₀.singularPart (γ.map Prod.fst)).map (fun x ↦ (x, x))) σ
    filter_upwards [hadd] with z hz
    rw [show γ₀ = oetRescaledFst μ₀ γ +
      (μ₀.singularPart (γ.map Prod.fst)).map (fun x ↦ (x, x)) from rfl, hz]
    exact le_self_add
  have hrn_res₁ : (oetRescaledSnd μ₁ γ).rnDeriv σ ≤ᵐ[σ] γ₁.rnDeriv σ := by
    have hadd := Measure.rnDeriv_add' (oetRescaledSnd μ₁ γ)
      ((μ₁.singularPart (γ.map Prod.snd)).map (fun y ↦ (y, y))) σ
    filter_upwards [hadd] with z hz
    rw [show γ₁ = oetRescaledSnd μ₁ γ +
      (μ₁.singularPart (γ.map Prod.snd)).map (fun y ↦ (y, y)) from rfl, hz]
    exact le_self_add
  have hrn_wd₀ : (oetRescaledFst μ₀ γ).rnDeriv σ =ᵐ[σ]
      fun z ↦ μ₀.rnDeriv (γ.map Prod.fst) z.1 * γ.rnDeriv σ z := by
    simpa [oetRescaledFst_def] using
      Measure.rnDeriv_withDensity_left_of_absolutelyContinuous hγσ hf₀_meas.aemeasurable
  have hrn_wd₁ : (oetRescaledSnd μ₁ γ).rnDeriv σ =ᵐ[σ]
      fun z ↦ μ₁.rnDeriv (γ.map Prod.snd) z.2 * γ.rnDeriv σ z := by
    simpa [oetRescaledSnd_def] using
      Measure.rnDeriv_withDensity_left_of_absolutelyContinuous hγσ hf₁_meas.aemeasurable
  have hint_rhs := integrable_staticWfrCross δ γ₀ γ₁ σ
  have hlt_γ := Measure.rnDeriv_lt_top γ σ
  have hlt_γ₀ := Measure.rnDeriv_lt_top γ₀ σ
  have hlt_γ₁ := Measure.rnDeriv_lt_top γ₁ σ
  have hrew_lhs : ∫ z, Real.sqrt ((μ₀.rnDeriv (γ.map Prod.fst) z.1).toReal *
        (μ₁.rnDeriv (γ.map Prod.snd) z.2).toReal) *
        truncCos (dist z.1 z.2 / (2 * δ)) ∂γ =
      ∫ z, (γ.rnDeriv σ z).toReal *
        (Real.sqrt ((μ₀.rnDeriv (γ.map Prod.fst) z.1).toReal *
          (μ₁.rnDeriv (γ.map Prod.snd) z.2).toReal) *
          truncCos (dist z.1 z.2 / (2 * δ))) ∂σ := by
    have h := integral_withDensity_eq_integral_toReal_smul
      (Measure.measurable_rnDeriv γ σ) hlt_γ
      (fun z ↦ Real.sqrt ((μ₀.rnDeriv (γ.map Prod.fst) z.1).toReal *
        (μ₁.rnDeriv (γ.map Prod.snd) z.2).toReal) *
        truncCos (dist z.1 z.2 / (2 * δ)))
    rwa [Measure.withDensity_rnDeriv_eq γ σ hγσ] at h
  rw [hrew_lhs]
  have hae_le : (fun z ↦ (γ.rnDeriv σ z).toReal *
      (Real.sqrt ((μ₀.rnDeriv (γ.map Prod.fst) z.1).toReal *
        (μ₁.rnDeriv (γ.map Prod.snd) z.2).toReal) *
        truncCos (dist z.1 z.2 / (2 * δ)))) ≤ᵐ[σ]
      fun z ↦ Real.sqrt ((γ₀.rnDeriv σ z).toReal * (γ₁.rnDeriv σ z).toReal) *
        truncCos (dist z.1 z.2 / (2 * δ)) := by
    filter_upwards [hrn_res₀, hrn_res₁, hrn_wd₀, hrn_wd₁, hlt_γ, hlt_γ₀, hlt_γ₁] with
      z hle0 hle1 hwd0 hwd1 _ ht0 ht1
    have hhc : 0 ≤ truncCos (dist z.1 z.2 / (2 * δ)) :=
      truncCos_nonneg (div_nonneg dist_nonneg (by positivity))
    have h0 : (μ₀.rnDeriv (γ.map Prod.fst) z.1).toReal * (γ.rnDeriv σ z).toReal ≤
        (γ₀.rnDeriv σ z).toReal := by
      rw [← ENNReal.toReal_mul, ← hwd0]
      exact ENNReal.toReal_mono ht0.ne hle0
    have h1 : (μ₁.rnDeriv (γ.map Prod.snd) z.2).toReal * (γ.rnDeriv σ z).toReal ≤
        (γ₁.rnDeriv σ z).toReal := by
      rw [← ENNReal.toReal_mul, ← hwd1]
      exact ENNReal.toReal_mono ht1.ne hle1
    have hmul_sq : (γ.rnDeriv σ z).toReal *
        Real.sqrt ((μ₀.rnDeriv (γ.map Prod.fst) z.1).toReal *
          (μ₁.rnDeriv (γ.map Prod.snd) z.2).toReal) ≤
        Real.sqrt ((γ₀.rnDeriv σ z).toReal * (γ₁.rnDeriv σ z).toReal) := by
      have ht : 0 ≤ (γ.rnDeriv σ z).toReal := ENNReal.toReal_nonneg
      rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have hprod : (γ.rnDeriv σ z).toReal ^ 2 *
          ((μ₀.rnDeriv (γ.map Prod.fst) z.1).toReal *
            (μ₁.rnDeriv (γ.map Prod.snd) z.2).toReal) =
          ((μ₀.rnDeriv (γ.map Prod.fst) z.1).toReal * (γ.rnDeriv σ z).toReal) *
          ((μ₁.rnDeriv (γ.map Prod.snd) z.2).toReal * (γ.rnDeriv σ z).toReal) := by ring
      rw [hprod]
      exact mul_le_mul h0 h1 (mul_nonneg ENNReal.toReal_nonneg ht) ENNReal.toReal_nonneg
    calc (γ.rnDeriv σ z).toReal *
          (Real.sqrt ((μ₀.rnDeriv (γ.map Prod.fst) z.1).toReal *
            (μ₁.rnDeriv (γ.map Prod.snd) z.2).toReal) *
            truncCos (dist z.1 z.2 / (2 * δ)))
        = ((γ.rnDeriv σ z).toReal *
            Real.sqrt ((μ₀.rnDeriv (γ.map Prod.fst) z.1).toReal *
              (μ₁.rnDeriv (γ.map Prod.snd) z.2).toReal)) *
            truncCos (dist z.1 z.2 / (2 * δ)) := by ring
      _ ≤ Real.sqrt ((γ₀.rnDeriv σ z).toReal * (γ₁.rnDeriv σ z).toReal) *
            truncCos (dist z.1 z.2 / (2 * δ)) :=
          mul_le_mul_of_nonneg_right hmul_sq hhc
  have hint_lhs : Integrable (fun z ↦ (γ.rnDeriv σ z).toReal *
      (Real.sqrt ((μ₀.rnDeriv (γ.map Prod.fst) z.1).toReal *
        (μ₁.rnDeriv (γ.map Prod.snd) z.2).toReal) *
        truncCos (dist z.1 z.2 / (2 * δ)))) σ := by
    refine hint_rhs.mono' ?_ ?_
    · exact ((Measure.measurable_rnDeriv γ σ).ennreal_toReal.mul
        (((hf₀_meas.ennreal_toReal.mul hf₁_meas.ennreal_toReal).sqrt).mul
          (measurable_truncCos_dist δ))).aestronglyMeasurable
    · filter_upwards [hae_le] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
        (mul_nonneg (Real.sqrt_nonneg _)
          (truncCos_nonneg (div_nonneg dist_nonneg (by positivity)))))]
      exact hz
  exact integral_mono_ae hint_lhs hint_rhs hae_le

private lemma integrable_oetCross_rnDeriv [OpensMeasurableSpace (X × X)] (δ : ℝ)
    (μ₀ μ₁ : Measure X) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (γ : Measure (X × X)) :
    Integrable (fun z : X × X ↦
      Real.sqrt ((μ₀.rnDeriv (γ.map Prod.fst) z.1).toReal *
        (μ₁.rnDeriv (γ.map Prod.snd) z.2).toReal) *
        truncCos (dist z.1 z.2 / (2 * δ))) γ := by
  have hf₀_meas : Measurable fun z : X × X ↦ μ₀.rnDeriv (γ.map Prod.fst) z.1 :=
    (Measure.measurable_rnDeriv _ _).comp measurable_fst
  have hf₁_meas : Measurable fun z : X × X ↦ μ₁.rnDeriv (γ.map Prod.snd) z.2 :=
    (Measure.measurable_rnDeriv _ _).comp measurable_snd
  have hint_f0 : Integrable (fun z : X × X ↦ (μ₀.rnDeriv (γ.map Prod.fst) z.1).toReal) γ :=
    (integrable_map_measure
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable
      measurable_fst.aemeasurable).mp Measure.integrable_toReal_rnDeriv
  have hint_f1 : Integrable (fun z : X × X ↦ (μ₁.rnDeriv (γ.map Prod.snd) z.2).toReal) γ :=
    (integrable_map_measure
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable
      measurable_snd.aemeasurable).mp Measure.integrable_toReal_rnDeriv
  refine ((hint_f0.add hint_f1).div_const 2).mono'
    (((hf₀_meas.ennreal_toReal.mul hf₁_meas.ennreal_toReal).sqrt).mul
      (measurable_truncCos_dist δ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  set a := (μ₀.rnDeriv (γ.map Prod.fst) z.1).toReal
  set b := (μ₁.rnDeriv (γ.map Prod.snd) z.2).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul ha]
  have h1 : Real.sqrt a * Real.sqrt b * |truncCos (dist z.1 z.2 / (2 * δ))| ≤
      Real.sqrt a * Real.sqrt b :=
    mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have h2 : Real.sqrt a * Real.sqrt b ≤ (a + b) / 2 := by
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  exact h1.trans h2

private lemma integral_two_sub_two_mul {Y : Type*} [MeasurableSpace Y]
    {γ : Measure Y} [IsFiniteMeasure γ] {s : Y → ℝ} (hs : Integrable s γ) :
    ∫ z, (2 - 2 * s z) ∂γ = 2 * γ.real univ - 2 * ∫ z, s z ∂γ := by
  have h2s : Integrable (fun z ↦ 2 * s z) γ := hs.const_mul 2
  rw [integral_sub (integrable_const (2 : ℝ)) h2s, integral_const, smul_eq_mul,
    integral_const_mul, mul_comm (γ.real univ) 2]

private lemma integral_add₃_map {Y : Type*} [MeasurableSpace Y] {γ : Measure (Y × Y)}
    {f : Y × Y → ℝ} {g₀ g₁ : Y → ℝ}
    (hf : Integrable f γ)
    (hg₀ : AEStronglyMeasurable g₀ (γ.map Prod.fst)) (hg₀i : Integrable g₀ (γ.map Prod.fst))
    (hg₁ : AEStronglyMeasurable g₁ (γ.map Prod.snd)) (hg₁i : Integrable g₁ (γ.map Prod.snd)) :
    ∫ z, (f z + g₀ z.1 + g₁ z.2) ∂γ =
      (∫ z, f z ∂γ) + (∫ x, g₀ x ∂(γ.map Prod.fst)) + (∫ y, g₁ y ∂(γ.map Prod.snd)) := by
  have h0 : Integrable (fun z : Y × Y ↦ g₀ z.1) γ :=
    (integrable_map_measure hg₀ measurable_fst.aemeasurable).mp hg₀i
  have h1 : Integrable (fun z : Y × Y ↦ g₁ z.2) γ :=
    (integrable_map_measure hg₁ measurable_snd.aemeasurable).mp hg₁i
  have hfg₀ : Integrable (fun z : Y × Y ↦ f z + g₀ z.1) γ := hf.add h0
  rw [integral_add hfg₀ h1, integral_add hf h0,
    ← integral_map measurable_fst.aemeasurable hg₀,
    ← integral_map measurable_snd.aemeasurable hg₁]

private lemma ae_llr_comp_eq_neg_log {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {γ : Measure Y} {μ : Measure Z} [IsFiniteMeasure γ] [IsFiniteMeasure μ]
    {p : Y → Z} (hp : Measurable p) (hac : γ.map p ≪ μ) :
    ∀ᵐ z ∂γ, llr (γ.map p) μ (p z) = -Real.log (μ.rnDeriv (γ.map p) (p z)).toReal := by
  have : IsFiniteMeasure (γ.map p) := Measure.isFiniteMeasure_map γ p
  have h1 : ∀ᵐ x ∂(γ.map p), llr (γ.map p) μ x = -Real.log (μ.rnDeriv (γ.map p) x).toReal := by
    filter_upwards [neg_llr hac] with x hx
    rw [Pi.neg_apply, congrFun (llr_def μ (γ.map p)) x] at hx
    linarith
  exact ae_of_ae_map
    (p := fun x ↦ llr (γ.map p) μ x = -Real.log (μ.rnDeriv (γ.map p) x).toReal)
    hp.aemeasurable h1

private lemma ae_rnDeriv_toReal_comp_pos {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {γ : Measure Y} {μ : Measure Z} [IsFiniteMeasure γ] [IsFiniteMeasure μ]
    {p : Y → Z} (hp : Measurable p) (hac : γ.map p ≪ μ) :
    ∀ᵐ z ∂γ, 0 < (μ.rnDeriv (γ.map p) (p z)).toReal := by
  have : IsFiniteMeasure (γ.map p) := Measure.isFiniteMeasure_map γ p
  have h1 : ∀ᵐ x ∂(γ.map p), 0 < (μ.rnDeriv (γ.map p) x).toReal := by
    filter_upwards [Measure.rnDeriv_pos' hac, Measure.rnDeriv_lt_top μ (γ.map p)] with x hx1 hx2
    exact ENNReal.toReal_pos hx1.ne' hx2.ne
  exact ae_of_ae_map (p := fun x ↦ 0 < (μ.rnDeriv (γ.map p) x).toReal) hp.aemeasurable h1

private lemma integral_two_sub_oetCross_le_llr [OpensMeasurableSpace (X × X)]
    {δ : ℝ} {μ₀ μ₁ : Measure X} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    {γ : Measure (X × X)} [IsFiniteMeasure γ]
    (hac₀ : γ.map Prod.fst ≪ μ₀) (hint₀ : Integrable (llr (γ.map Prod.fst) μ₀) (γ.map Prod.fst))
    (hac₁ : γ.map Prod.snd ≪ μ₁) (hint₁ : Integrable (llr (γ.map Prod.snd) μ₁) (γ.map Prod.snd))
    (hcos_pos_ae : ∀ᵐ z ∂γ, 0 < truncCos (dist z.1 z.2 / (2 * δ)))
    (hcost_int : Integrable (fun z ↦ -2 * Real.log (truncCos (dist z.1 z.2 / (2 * δ)))) γ) :
    2 * γ.real univ - 2 * ∫ z, Real.sqrt ((μ₀.rnDeriv (γ.map Prod.fst) z.1).toReal *
        (μ₁.rnDeriv (γ.map Prod.snd) z.2).toReal) *
        truncCos (dist z.1 z.2 / (2 * δ)) ∂γ ≤
      (∫ z, -2 * Real.log (truncCos (dist z.1 z.2 / (2 * δ))) ∂γ) +
        (∫ x, llr (γ.map Prod.fst) μ₀ x ∂(γ.map Prod.fst)) +
        (∫ y, llr (γ.map Prod.snd) μ₁ y ∂(γ.map Prod.snd)) := by
  have hf₀_pos_ae := ae_rnDeriv_toReal_comp_pos measurable_fst hac₀
  have hf₁_pos_ae := ae_rnDeriv_toReal_comp_pos measurable_snd hac₁
  have hllr0_int : Integrable (fun z : X × X ↦ llr (γ.map Prod.fst) μ₀ z.1) γ :=
    (integrable_map_measure (stronglyMeasurable_llr _ _).aestronglyMeasurable
      measurable_fst.aemeasurable).mp hint₀
  have hllr1_int : Integrable (fun z : X × X ↦ llr (γ.map Prod.snd) μ₁ z.2) γ :=
    (integrable_map_measure (stronglyMeasurable_llr _ _).aestronglyMeasurable
      measurable_snd.aemeasurable).mp hint₁
  have hllr0_eq := ae_llr_comp_eq_neg_log measurable_fst hac₀
  have hllr1_eq := ae_llr_comp_eq_neg_log measurable_snd hac₁
  have hsqrt_int := integrable_oetCross_rnDeriv δ μ₀ μ₁ γ
  have hlhs_int : Integrable (fun z ↦ 2 - 2 *
      (Real.sqrt ((μ₀.rnDeriv (γ.map Prod.fst) z.1).toReal *
        (μ₁.rnDeriv (γ.map Prod.snd) z.2).toReal) *
        truncCos (dist z.1 z.2 / (2 * δ)))) γ :=
    (integrable_const (2 : ℝ)).sub (hsqrt_int.const_mul 2)
  have hrhs_int : Integrable (fun z ↦ -2 * Real.log (truncCos (dist z.1 z.2 / (2 * δ))) +
      llr (γ.map Prod.fst) μ₀ z.1 + llr (γ.map Prod.snd) μ₁ z.2) γ :=
    (Integrable.add hcost_int hllr0_int).add hllr1_int
  have hmain_int : ∫ z, (2 - 2 * (Real.sqrt ((μ₀.rnDeriv (γ.map Prod.fst) z.1).toReal *
        (μ₁.rnDeriv (γ.map Prod.snd) z.2).toReal) *
        truncCos (dist z.1 z.2 / (2 * δ)))) ∂γ ≤
      ∫ z, (-2 * Real.log (truncCos (dist z.1 z.2 / (2 * δ))) +
        llr (γ.map Prod.fst) μ₀ z.1 + llr (γ.map Prod.snd) μ₁ z.2) ∂γ := by
    refine integral_mono_ae hlhs_int hrhs_int ?_
    filter_upwards [hf₀_pos_ae, hf₁_pos_ae, hcos_pos_ae, hllr0_eq, hllr1_eq] with
      z h0 h1 hc hl0 hl1
    rw [hl0, hl1]
    linarith [one_sub_sqrt_mul_le_neg_log h0 h1 hc]
  rw [integral_two_sub_two_mul hsqrt_int,
    integral_add₃_map hcost_int
      (stronglyMeasurable_llr _ _).aestronglyMeasurable hint₀
      (stronglyMeasurable_llr _ _).aestronglyMeasurable hint₁] at hmain_int
  exact hmain_int

/-- **OET → Semi-coupling lower bound**: for finite `μ₀, μ₁`, `0 < δ`, and any finite plan
`γ : Measure (X × X)`,
`ENNReal.ofReal (staticWfrFunctional δ (oetCompletedFst μ₀ γ) (oetCompletedSnd μ₁ γ)) ≤
  oetFunctional δ μ₀ μ₁ γ`. -/
theorem ofReal_staticWfrFunctional_oetCompleted_le [OpensMeasurableSpace (X × X)]
    {δ : ℝ} (hδ : 0 < δ) (μ₀ μ₁ : Measure X) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (γ : Measure (X × X)) [IsFiniteMeasure γ] :
    ENNReal.ofReal (staticWfrFunctional δ (oetCompletedFst μ₀ γ) (oetCompletedSnd μ₁ γ)) ≤
      oetFunctional δ μ₀ μ₁ γ := by
  by_cases htop_oet : oetFunctional δ μ₀ μ₁ γ = ∞
  · rw [htop_oet]; exact le_top
  have h2δ_pos : 0 < 2 * δ ^ 2 := by positivity
  have h2δ_ne0 : ENNReal.ofReal (2 * δ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr h2δ_pos).ne'
  rw [oetFunctional_def] at htop_oet
  have hsum_ne_top : (∫⁻ z, oetCostKernel δ z ∂γ) +
      InformationTheory.klDiv (γ.map Prod.fst) μ₀ +
      InformationTheory.klDiv (γ.map Prod.snd) μ₁ ≠ ∞ := by
    intro h
    rw [h, ENNReal.mul_top h2δ_ne0] at htop_oet
    exact htop_oet rfl
  have hcost_ne_top : ∫⁻ z, oetCostKernel δ z ∂γ ≠ ∞ :=
    ne_top_of_le_ne_top hsum_ne_top (le_self_add.trans le_self_add)
  have hkl0_ne_top : InformationTheory.klDiv (γ.map Prod.fst) μ₀ ≠ ∞ :=
    ne_top_of_le_ne_top hsum_ne_top (le_add_self.trans le_self_add)
  have hkl1_ne_top : InformationTheory.klDiv (γ.map Prod.snd) μ₁ ≠ ∞ :=
    ne_top_of_le_ne_top hsum_ne_top le_add_self
  have ⟨hac₀, hint₀⟩ := InformationTheory.klDiv_ne_top_iff.mp hkl0_ne_top
  have ⟨hac₁, hint₁⟩ := InformationTheory.klDiv_ne_top_iff.mp hkl1_ne_top
  have : IsFiniteMeasure (γ.map Prod.fst) := Measure.isFiniteMeasure_map γ Prod.fst
  have : IsFiniteMeasure (γ.map Prod.snd) := Measure.isFiniteMeasure_map γ Prod.snd
  set γ₀ := oetCompletedFst μ₀ γ
  set γ₁ := oetCompletedSnd μ₁ γ
  have hsc := isSemiCoupling_oetCompleted μ₀ μ₁ γ
  have : IsFiniteMeasure γ₀ := hsc.isFiniteMeasure_fst
  have : IsFiniteMeasure γ₁ := hsc.isFiniteMeasure_snd
  set σ : Measure (X × X) := γ + γ₀ + γ₁
  have hγ₀σ : γ₀ ≪ σ :=
    ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)).absolutelyContinuous
  have hγ₁σ : γ₁ ≪ σ := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hcos_pos_ae : ∀ᵐ z ∂γ, 0 < truncCos (dist z.1 z.2 / (2 * δ)) := by
    have hlt := ae_lt_top (measurable_oetCostKernel δ) hcost_ne_top
    filter_upwards [hlt] with z hz
    rw [oetCostKernel_def] at hz
    by_contra hnot
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim] at hz
    exact lt_irrefl ∞ hz
  have hcost_nn_ae : ∀ᵐ z ∂γ, (0 : ℝ) ≤ -2 * Real.log (truncCos (dist z.1 z.2 / (2 * δ))) := by
    filter_upwards [hcos_pos_ae] with z hz
    have hlog : Real.log (truncCos (dist z.1 z.2 / (2 * δ))) ≤ 0 :=
      Real.log_nonpos hz.le (truncCos_le_one _)
    linarith
  have hcost_int : Integrable (fun z ↦ -2 * Real.log (truncCos (dist z.1 z.2 / (2 * δ)))) γ := by
    have hmeas : AEStronglyMeasurable
        (fun z : X × X ↦ -2 * Real.log (truncCos (dist z.1 z.2 / (2 * δ)))) γ :=
      (((measurable_truncCos_dist δ).log).const_mul (-2)).aestronglyMeasurable
    refine (lintegral_ofReal_ne_top_iff_integrable hmeas hcost_nn_ae).mp ?_
    have heq : ∫⁻ z, ENNReal.ofReal (-2 * Real.log (truncCos (dist z.1 z.2 / (2 * δ)))) ∂γ =
        ∫⁻ z, oetCostKernel δ z ∂γ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hcos_pos_ae] with z hz
      rw [oetCostKernel_def, ite_eq_left_iff.mpr fun h ↦ (h hz).elim]
    rwa [heq]
  have hcost_real : ∫⁻ z, oetCostKernel δ z ∂γ =
      ENNReal.ofReal (∫ z, -2 * Real.log (truncCos (dist z.1 z.2 / (2 * δ))) ∂γ) := by
    have heq : ∫⁻ z, oetCostKernel δ z ∂γ =
        ∫⁻ z, ENNReal.ofReal (-2 * Real.log (truncCos (dist z.1 z.2 / (2 * δ)))) ∂γ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hcos_pos_ae] with z hz
      rw [oetCostKernel_def, ite_eq_left_iff.mpr fun h ↦ (h hz).elim]
    rw [heq, ofReal_integral_eq_lintegral_ofReal hcost_int hcost_nn_ae]
  have hcross_le := integral_oetCross_le_staticWfrCross hδ μ₀ μ₁ γ
  have hmain_int := integral_two_sub_oetCross_le_llr hac₀ hint₀ hac₁ hint₁ hcos_pos_ae hcost_int
  have hreal_fst : (γ.map Prod.fst).real univ = γ.real univ := by
    simp [Measure.real, Measure.map_apply measurable_fst MeasurableSet.univ]
  have hreal_snd : (γ.map Prod.snd).real univ = γ.real univ := by
    simp [Measure.real, Measure.map_apply measurable_snd MeasurableSet.univ]
  have hreal_γ₀ : γ₀.real univ = μ₀.real univ := by
    rw [← hsc.1, Measure.real, Measure.real, Measure.map_apply measurable_fst MeasurableSet.univ,
      preimage_univ]
  have hreal_γ₁ : γ₁.real univ = μ₁.real univ := by
    rw [← hsc.2, Measure.real, Measure.real, Measure.map_apply measurable_snd MeasurableSet.univ,
      preimage_univ]
  have hcost_int_nn : 0 ≤ ∫ z, -2 * Real.log (truncCos (dist z.1 z.2 / (2 * δ))) ∂γ :=
    integral_nonneg_of_ae hcost_nn_ae
  have hkl0_nn : 0 ≤ ∫ x, llr (γ.map Prod.fst) μ₀ x ∂(γ.map Prod.fst) +
      μ₀.real univ - (γ.map Prod.fst).real univ :=
    InformationTheory.integral_llr_add_sub_measure_univ_nonneg hac₀ hint₀
  have hkl1_nn : 0 ≤ ∫ y, llr (γ.map Prod.snd) μ₁ y ∂(γ.map Prod.snd) +
      μ₁.real univ - (γ.map Prod.snd).real univ :=
    InformationTheory.integral_llr_add_sub_measure_univ_nonneg hac₁ hint₁
  rw [oetFunctional_def, hcost_real,
    InformationTheory.klDiv_of_ac_of_integrable hac₀ hint₀,
    InformationTheory.klDiv_of_ac_of_integrable hac₁ hint₁,
    ← ENNReal.ofReal_add hcost_int_nn hkl0_nn,
    ← ENNReal.ofReal_add (add_nonneg hcost_int_nn hkl0_nn) hkl1_nn,
    ← ENNReal.ofReal_mul h2δ_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← staticWfrFunctionalWith_eq δ hγ₀σ hγ₁σ, staticWfrFunctionalWith_def]
  refine mul_le_mul_of_nonneg_left ?_ h2δ_pos.le
  linarith [hcross_le, hmain_int, hreal_fst, hreal_snd, hreal_γ₀, hreal_γ₁]

/-- **Static WFR ↔ OET Value Equivalence**: for any finite measures `μ₀, μ₁` on `X` and `0 < δ`,
`ENNReal.ofReal (staticWfrSqValue δ μ₀ μ₁) = oetValue δ μ₀ μ₁`. -/
theorem ofReal_staticWfrSqValue_eq_oetValue [OpensMeasurableSpace (X × X)]
    {δ : ℝ} (hδ : 0 < δ) (μ₀ μ₁ : Measure X) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] :
    ENNReal.ofReal (staticWfrSqValue δ μ₀ μ₁) = oetValue δ μ₀ μ₁ := by
  rw [oetValue_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun γ _ ↦ ?_
    have hsc := isSemiCoupling_oetCompleted μ₀ μ₁ γ
    have hle_val : staticWfrSqValue δ μ₀ μ₁ ≤
        staticWfrFunctional δ (oetCompletedFst μ₀ γ) (oetCompletedSnd μ₁ γ) :=
      csInf_le (staticWfrFunctional_set_bddBelow δ μ₀ μ₁) ⟨_, _, hsc, rfl⟩
    exact (ENNReal.ofReal_le_ofReal hle_val).trans
      (ofReal_staticWfrFunctional_oetCompleted_le hδ μ₀ μ₁ γ)
  · have hle_all : ∀ r ∈ {r : ℝ | ∃ γ₀ γ₁, MeasureTheory.IsSemiCoupling γ₀ γ₁ μ₀ μ₁ ∧
        staticWfrFunctional δ γ₀ γ₁ = r},
        (⨅ (γ : Measure (X × X)) (_ : IsFiniteMeasure γ), oetFunctional δ μ₀ μ₁ γ) ≤
          ENNReal.ofReal r := by
      rintro r ⟨γ₀, γ₁, hsc, rfl⟩
      have : IsFiniteMeasure γ₀ := hsc.isFiniteMeasure_fst
      have : IsFiniteMeasure γ₁ := hsc.isFiniteMeasure_snd
      set σ := γ₀ + γ₁
      set γ := σ.withDensity (fun z ↦ ENNReal.ofReal
        (Real.sqrt ((γ₀.rnDeriv σ z).toReal * (γ₁.rnDeriv σ z).toReal) *
          truncCos (dist z.1 z.2 / (2 * δ))))
      have hγ_fin : IsFiniteMeasure γ := by
        refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        have hint := integrable_staticWfrCross δ γ₀ γ₁ σ
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun z ↦ mul_nonneg (Real.sqrt_nonneg _)
            (truncCos_nonneg (div_nonneg dist_nonneg (by positivity))))]
        exact ENNReal.ofReal_lt_top
      exact (iInf₂_le γ hγ_fin).trans (oetFunctional_le_ofReal_staticWfrFunctional hδ hsc)
    have hinf_ne_top :
        (⨅ (γ : Measure (X × X)) (_ : IsFiniteMeasure γ), oetFunctional δ μ₀ μ₁ γ) ≠ ∞ := by
      obtain ⟨r, hr⟩ := staticWfrFunctional_set_nonempty δ μ₀ μ₁
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle_all r hr)
    rw [← ENNReal.ofReal_toReal hinf_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [staticWfrSqValue_def]
    refine le_csInf (staticWfrFunctional_set_nonempty δ μ₀ μ₁) fun r hr ↦ ?_
    have hle := hle_all r hr
    have hr0 : 0 ≤ r := by
      rcases hr with ⟨γ₀, γ₁, hsc, rfl⟩
      have := hsc.isFiniteMeasure_fst
      have := hsc.isFiniteMeasure_snd
      exact staticWfrFunctional_nonneg δ γ₀ γ₁
    exact (ENNReal.ofReal_le_ofReal_iff hr0).mp (by rwa [ENNReal.ofReal_toReal hinf_ne_top])

/-- **Lebesgue-completed OET optimality**: for any finite OET minimizer `γ`, the
Lebesgue-completed pair `(oetCompletedFst μ₀ γ, oetCompletedSnd μ₁ γ)` is a valid semi-coupling
minimizing `staticWfrFunctional δ`. -/
theorem staticWfrFunctional_oetCompleted_eq_staticWfrSqValue [OpensMeasurableSpace (X × X)]
    {δ : ℝ} (hδ : 0 < δ) {μ₀ μ₁ : Measure X} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    {γ : Measure (X × X)} [IsFiniteMeasure γ]
    (hmin : oetFunctional δ μ₀ μ₁ γ = oetValue δ μ₀ μ₁) :
    MeasureTheory.IsSemiCoupling (oetCompletedFst μ₀ γ) (oetCompletedSnd μ₁ γ) μ₀ μ₁ ∧
      staticWfrFunctional δ (oetCompletedFst μ₀ γ) (oetCompletedSnd μ₁ γ) =
        staticWfrSqValue δ μ₀ μ₁ := by
  have hsc := isSemiCoupling_oetCompleted μ₀ μ₁ γ
  refine ⟨hsc, le_antisymm ?_
    (csInf_le (staticWfrFunctional_set_bddBelow δ μ₀ μ₁) ⟨_, _, hsc, rfl⟩)⟩
  have hle := ofReal_staticWfrFunctional_oetCompleted_le hδ μ₀ μ₁ γ
  rw [hmin, ← ofReal_staticWfrSqValue_eq_oetValue hδ μ₀ μ₁] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (staticWfrSqValue_nonneg δ μ₀ μ₁)).mp hle

/-- **Uncompleted OET rescaling under marginal absolute continuity**: when a finite OET minimizer
`γ` satisfies `μ₀ ≪ γ.map Prod.fst` and `μ₁ ≪ γ.map Prod.snd`, the uncompleted rescaled pair
`(oetRescaledFst μ₀ γ, oetRescaledSnd μ₁ γ)` is a valid semi-coupling minimizing
`staticWfrFunctional δ`. -/
theorem staticWfrFunctional_oetRescaled_eq_staticWfrSqValue [OpensMeasurableSpace (X × X)]
    {δ : ℝ} (hδ : 0 < δ) {μ₀ μ₁ : Measure X} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    {γ : Measure (X × X)} [IsFiniteMeasure γ]
    (hmin : oetFunctional δ μ₀ μ₁ γ = oetValue δ μ₀ μ₁)
    (hac₀ : μ₀ ≪ γ.map Prod.fst) (hac₁ : μ₁ ≪ γ.map Prod.snd) :
    MeasureTheory.IsSemiCoupling (oetRescaledFst μ₀ γ) (oetRescaledSnd μ₁ γ) μ₀ μ₁ ∧
      staticWfrFunctional δ (oetRescaledFst μ₀ γ) (oetRescaledSnd μ₁ γ) =
        staticWfrSqValue δ μ₀ μ₁ := by
  rw [← oetCompletedFst_eq_oetRescaledFst hac₀, ← oetCompletedSnd_eq_oetRescaledSnd hac₁]
  exact staticWfrFunctional_oetCompleted_eq_staticWfrSqValue hδ hmin

end MetricMeasure

/-! ### 4. Cut-locus counterexample to uncompleted OET rescaling on `ℝ` -/

/-- **Cut-locus counterexample to uncompleted OET rescaling on Lebesgue-density measures on `ℝ`**:
for `δ = 1`, `μ₀ = volume.restrict (Icc (0 : ℝ) 1)`, and `μ₁ = volume.restrict (Icc (5 : ℝ) 6)`
(both finite, nonzero, and absolutely continuous with respect to Lebesgue measure), the zero plan
`γ = 0` is the unique finite minimizer of `oetFunctional 1 μ₀ μ₁`, while the uncompleted rescaling
`oetRescaledFst μ₀ 0 = 0` fails `MeasureTheory.IsSemiCoupling` (whereas the Lebesgue-completed pair
`(oetCompletedFst μ₀ 0, oetCompletedSnd μ₁ 0)` is an optimal semi-coupling). -/
theorem oetRescaled_not_isSemiCoupling_far_lebesgue :
    let μ₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let μ₁ : Measure ℝ := volume.restrict (Icc (5 : ℝ) 6)
    μ₀ ≪ volume ∧ μ₁ ≪ volume ∧ μ₀ ≠ 0 ∧ μ₁ ≠ 0 ∧
      (∀ (γ : Measure (ℝ × ℝ)), IsFiniteMeasure γ →
        (oetFunctional 1 μ₀ μ₁ γ = oetValue 1 μ₀ μ₁ ↔ γ = 0)) ∧
      ¬ MeasureTheory.IsSemiCoupling (oetRescaledFst μ₀ 0) (oetRescaledSnd μ₁ 0) μ₀ μ₁ ∧
      (MeasureTheory.IsSemiCoupling (oetCompletedFst μ₀ 0) (oetCompletedSnd μ₁ 0) μ₀ μ₁ ∧
        staticWfrFunctional 1 (oetCompletedFst μ₀ 0) (oetCompletedSnd μ₁ 0) =
          staticWfrSqValue 1 μ₀ μ₁) := by
  intro μ₀ μ₁
  have hm0 : μ₀ univ = 1 := by
    simp [μ₀, Real.volume_Icc]
  have hm1 : μ₁ univ = 1 := by
    rw [show μ₁ univ = volume (Icc (5 : ℝ) 6) by simp [μ₁], Real.volume_Icc]
    norm_num
  have hfin0 : IsFiniteMeasure μ₀ := ⟨by rw [hm0]; exact ENNReal.one_lt_top⟩
  have hfin1 : IsFiniteMeasure μ₁ := ⟨by rw [hm1]; exact ENNReal.one_lt_top⟩
  have hac0 : μ₀ ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hac1 : μ₁ ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hne0 : μ₀ ≠ 0 := fun h ↦ by
    have hu := congrArg (fun m : Measure ℝ ↦ m univ) h
    simp [hm0] at hu
  have hne1 : μ₁ ≠ 0 := fun h ↦ by
    have hu := congrArg (fun m : Measure ℝ ↦ m univ) h
    simp [hm1] at hu
  have hgt_zero : ∀ (γ : Measure (ℝ × ℝ)), IsFiniteMeasure γ → γ ≠ 0 →
      oetFunctional 1 μ₀ μ₁ γ = ∞ := fun γ _ hγ ↦ by
    rw [oetFunctional_def]
    by_cases h0 : γ.map Prod.fst ≪ μ₀
    swap
    · rw [InformationTheory.klDiv_of_not_ac h0, add_top, top_add,
        ENNReal.mul_top (by norm_num)]
    by_cases h1 : γ.map Prod.snd ≪ μ₁
    swap
    · rw [InformationTheory.klDiv_of_not_ac h1, add_top, ENNReal.mul_top (by norm_num)]
    set R : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (5 : ℝ) 6
    have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
    have hcompl0 : γ Rᶜ = 0 := by
      have hsub : Rᶜ ⊆ (Prod.fst ⁻¹' (Icc (0 : ℝ) 1)ᶜ) ∪ (Prod.snd ⁻¹' (Icc (5 : ℝ) 6)ᶜ) := by
        intro z hz
        simp only [R, mem_compl_iff, mem_prod, not_and_or] at hz
        exact hz
      have hfst0 : γ (Prod.fst ⁻¹' (Icc (0 : ℝ) 1)ᶜ) = 0 := by
        rw [← Measure.map_apply measurable_fst measurableSet_Icc.compl]
        exact h0 (by simp [μ₀, Measure.restrict_apply measurableSet_Icc.compl])
      have hsnd0 : γ (Prod.snd ⁻¹' (Icc (5 : ℝ) 6)ᶜ) = 0 := by
        rw [← Measure.map_apply measurable_snd measurableSet_Icc.compl]
        exact h1 (by simp [μ₁, Measure.restrict_apply measurableSet_Icc.compl])
      exact measure_mono_null hsub (measure_union_null hfst0 hsnd0)
    have hR_pos : 0 < γ R := by
      have huniv : γ univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hγ
      have hsplit : γ univ = γ R + γ Rᶜ := by
        rw [← measure_union disjoint_compl_right hR_meas.compl, union_compl_self]
      rw [hcompl0, add_zero] at hsplit
      exact pos_iff_ne_zero.mpr (hsplit ▸ huniv)
    have hcost_top : ∫⁻ z, oetCostKernel (1 : ℝ) z ∂γ = ∞ := by
      have hge : ∫⁻ _ in R, (∞ : ℝ≥0∞) ∂γ ≤ ∫⁻ z, oetCostKernel (1 : ℝ) z ∂γ := by
        calc ∫⁻ _ in R, (∞ : ℝ≥0∞) ∂γ
            = ∫⁻ z in R, oetCostKernel (1 : ℝ) z ∂γ := by
              refine setLIntegral_congr_fun hR_meas fun z hz ↦ ?_
              rw [oetCostKernel_def]
              have hdist : (4 : ℝ) ≤ dist z.1 z.2 := by
                rw [Real.dist_eq, abs_of_nonpos (by linarith [hz.1.2, hz.2.1])]
                linarith [hz.1.2, hz.2.1]
              have hpi : Real.pi / 2 ≤ dist z.1 z.2 / (2 * 1) := by
                linarith [Real.pi_le_four]
              have hnot : ¬ 0 < truncCos (dist z.1 z.2 / (2 * 1)) := by
                rw [truncCos_pos_iff (div_nonneg dist_nonneg (by norm_num))]
                linarith
              rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
          _ ≤ ∫⁻ z, oetCostKernel (1 : ℝ) z ∂γ := setLIntegral_le_lintegral R _
      rw [setLIntegral_const, ENNReal.top_mul hR_pos.ne'] at hge
      exact top_unique hge
    rw [hcost_top, top_add, top_add, ENNReal.mul_top (by norm_num)]
  have hval_zero : oetFunctional 1 μ₀ μ₁ 0 = ENNReal.ofReal 4 := by
    rw [oetFunctional_def, lintegral_zero_measure, Measure.map_zero, Measure.map_zero,
      InformationTheory.klDiv_zero_left, InformationTheory.klDiv_zero_left, zero_add, hm0, hm1]
    norm_num
  have hinf_eq : oetValue 1 μ₀ μ₁ = ENNReal.ofReal 4 := by
    rw [oetValue_def]
    refine le_antisymm
      (hval_zero ▸ iInf₂_le (0 : Measure (ℝ × ℝ))
        (inferInstance : IsFiniteMeasure (0 : Measure (ℝ × ℝ))))
      (le_iInf₂ fun η hη_fin ↦ ?_)
    by_cases hη : η = 0
    · rw [hη, hval_zero]
    · rw [hgt_zero η hη_fin hη]; exact le_top
  have huniq : ∀ (γ : Measure (ℝ × ℝ)), IsFiniteMeasure γ →
      (oetFunctional 1 μ₀ μ₁ γ = oetValue 1 μ₀ μ₁ ↔ γ = 0) := by
    intro γ hγ_fin
    rw [hinf_eq]
    constructor
    · intro h
      by_contra hne
      rw [hgt_zero γ hγ_fin hne] at h
      exact ENNReal.ofReal_ne_top h.symm
    · rintro rfl
      exact hval_zero
  have hnot_sc :
      ¬ MeasureTheory.IsSemiCoupling (oetRescaledFst μ₀ 0) (oetRescaledSnd μ₁ 0) μ₀ μ₁ := by
    intro hsc
    have h0 : oetRescaledFst μ₀ 0 = 0 := by simp [oetRescaledFst_def]
    have h1 := hsc.1
    rw [h0, Measure.map_zero] at h1
    exact hne0 h1.symm
  have hcomp_opt := staticWfrFunctional_oetCompleted_eq_staticWfrSqValue
    (δ := 1) (by norm_num) ((huniq 0 inferInstance).mpr rfl)
  exact ⟨hac0, hac1, hne0, hne1, huniq, hnot_sc, hcomp_opt⟩

end Papers.arxiv_2605_00545
