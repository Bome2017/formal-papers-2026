module

public import Papers.arxiv_2604_14061.OptimalTransport
public import Papers.arxiv_2604_14061.RateDistortion
public import Papers.arxiv_2604_14061.RationalMeasure
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
import PaperLib.MeasureTheory.OptimalTransport.QuantizationCoupling
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# 2-Wasserstein Approximation, Continuity, and Empirical Sequence Coupling

2-Wasserstein approximation, continuity, and empirical coupling results for Jingbo Liu,
*Two-Sided Bounds for Entropic Optimal Transport via a Rate-Distortion Integral*
(`arXiv:2604.14061v1`, `CC0 1.0`): rational `W₂`-approximation, `W₂`-continuity of
`infoConstrainedOT`, integrability and `W₂`-continuity of the rate-distortion integral, and
`[Lemma 3]{liu2025simple}` empirical sequence coupling.

## Main declarations

* `Papers.«arxiv-2604.14061».exists_isRationalMeasure_wassersteinEDist_two_le`,
  `Papers.«arxiv-2604.14061».exists_isRationalMeasure_wassersteinEDist_two_lt`,
  `Papers.«arxiv-2604.14061».exists_isRationalMeasure_coupling_dist_sq_le`
* `Papers.«arxiv-2604.14061».infoConstrainedOT_comm`,
  `Papers.«arxiv-2604.14061».le_infoConstrainedOT_add_of_isCoupling_left`,
  `Papers.«arxiv-2604.14061».abs_infoConstrainedOT_sub_le_of_isCoupling_left`,
  `Papers.«arxiv-2604.14061».abs_infoConstrainedOT_sub_le_of_isCoupling_right`
* `Papers.«arxiv-2604.14061».integrableOn_sqrt_min_selfRateDistortion`,
  `Papers.«arxiv-2604.14061».selfRateDistortion_le_shift_of_isCoupling`,
  `Papers.«arxiv-2604.14061».abs_setIntegral_sqrt_min_selfRateDistortion_sub_le`
* `Papers.«arxiv-2604.14061».exists_eventually_isCoupling_uniformTypeClassMeasure_pi`

## Source correspondence

* `ISIT2026.tex`:
  - Section III (`\label{sec_main}`, line 310) & IV-A (lines 503–526): rational `W₂`
    approximation, `infoConstrainedOT` continuity, rate-distortion integrability & `W₂`-Lipschitz.
  - Section IV-A (lines 537–541, `[Lemma 3]{liu2025simple}`):
    `exists_eventually_isCoupling_uniformTypeClassMeasure_pi`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_14061

section Helpers

private lemma nonempty_of_isProb {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra h
  have h1 := measure_univ (μ := μ)
  rw [univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), measure_empty] at h1
  exact zero_ne_one h1

private lemma integral_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : Measurable f) (hmap : μ.map f = ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  subst hmap; exact (integral_map hf.aemeasurable hg).symm

private lemma integrable_comp_of_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : Measurable f) (hmap : μ.map f = ν)
    {g : β → ℝ} (hg : Integrable g ν) : Integrable (fun x ↦ g (f x)) μ := by
  subst hmap; exact hg.comp_measurable hf

private lemma lintegral_edist_sq_eq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {m : Measure (E × E)} (hint : Integrable (fun p : E × E ↦ dist p.1 p.2 ^ 2) m) :
    ∫⁻ p : E × E, edist p.1 p.2 ^ (2 : ℝ) ∂m =
      ENNReal.ofReal (∫ p : E × E, dist p.1 p.2 ^ 2 ∂m) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun p ↦ by rw [edist_dist, ENNReal.rpow_two, ENNReal.ofReal_pow dist_nonneg]

private lemma eLpNorm_edist_le_of_sq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {m : Measure (E × E)} {r : ℝ} (hr : 0 ≤ r)
    (hint : Integrable (fun p : E × E ↦ dist p.1 p.2 ^ 2) m)
    (hle : ∫ p : E × E, dist p.1 p.2 ^ 2 ∂m ≤ r ^ 2) :
    eLpNorm (fun p : E × E ↦ edist p.1 p.2) 2 m ≤ ENNReal.ofReal r := by
  have hp : eLpNorm (fun p : E × E ↦ edist p.1 p.2) 2 m ^ (2 : ℝ) ≤ ENNReal.ofReal r ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by simp,
      TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
        measurable_edist.aemeasurable,
      ENNReal.toReal_ofNat, lintegral_edist_sq_eq hint, ENNReal.rpow_two, ← ENNReal.ofReal_pow hr 2]
    exact ENNReal.ofReal_le_ofReal hle
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 hp

private lemma integral_dist_sq_le_of_eLpNorm {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {m : Measure (E × E)}
    {r : ℝ} (hr : 0 ≤ r) (hint : Integrable (fun p : E × E ↦ dist p.1 p.2 ^ 2) m)
    (heLp : eLpNorm (fun p : E × E ↦ edist p.1 p.2) 2 m ≤ ENNReal.ofReal r) :
    ∫ p : E × E, dist p.1 p.2 ^ 2 ∂m ≤ r ^ 2 := by
  have he := ENNReal.rpow_le_rpow heLp (by norm_num : (0 : ℝ) ≤ (2 : ℝ≥0∞).toReal)
  rw [TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
      measurable_edist.aemeasurable,
    ENNReal.toReal_ofNat, lintegral_edist_sq_eq hint, ENNReal.rpow_two, ← ENNReal.ofReal_pow hr,
    ENNReal.ofReal_le_ofReal_iff (sq_nonneg r)] at he
  exact he

private lemma integral_dist_sq_map_swap {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ ν : Measure E} {π : Measure (E × E)}
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    (hν : Integrable (fun z : E ↦ ‖z‖ ^ 2) ν) :
    ∫ p : E × E, dist p.1 p.2 ^ 2 ∂(π.map Prod.swap) = ∫ p : E × E, dist p.1 p.2 ^ 2 ∂π := by
  have hint := integrable_dist_sq_of_isCoupling (TauCeti.isCoupling_map_swap_iff.2 hπ) hν hμ
  rw [integral_map measurable_swap.aemeasurable hint.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [dist_comm])

end Helpers

/-! ### 1. Rational $W_2$-Approximation -/

section RationalApproximation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Rational $W_2$-approximation (Wasserstein form)**: `μ` is within `ε > 0` in `W₂` of a
rational distribution `ν`. -/
theorem exists_isRationalMeasure_wassersteinEDist_two_le
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : Measure E, IsRationalMeasure ν ∧
      TauCeti.wassersteinEDist 2 μ ν ≤ ENNReal.ofReal ε := by
  classical
  have hε3 : 0 < ε / 3 := by positivity
  have hμ_mom : TauCeti.HasFiniteMoment 2 μ := by
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero
      ENNReal.ofNat_ne_top 0 μ]
    have heq : (fun y : E ↦ edist (0 : E) y ^ (2 : ℝ≥0∞).toReal) =
        fun y ↦ ENNReal.ofReal (‖y‖ ^ 2) := funext fun y ↦ by
      rw [ENNReal.toReal_ofNat, edist_dist, dist_zero_left, ENNReal.rpow_two,
        ENNReal.ofReal_pow (norm_nonneg y)]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hμ (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  obtain ⟨R, hR, hlt⟩ := MeasureTheory.exists_ballTruncMeasure_wassersteinEDist_two_sq_lt
    hμ_mom (sq_pos_of_pos hε3)
  let μ₁ := MeasureTheory.ballTruncMeasure μ R
  have _ := MeasureTheory.isProbabilityMeasure_ballTruncMeasure μ R
  have hW₁ : TauCeti.wassersteinEDist 2 μ μ₁ ≤ ENNReal.ofReal (ε / 3) := by
    have hne := (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ_mom).mp (MeasureTheory.hasFiniteMoment_ballTruncMeasure μ 2 R)
    have hle : (TauCeti.wassersteinEDist 2 μ μ₁).toReal ≤ ε / 3 := by
      by_contra hnot; linarith [sq_lt_sq' (by linarith) (not_le.mp hnot)]
    exact (ENNReal.ofReal_toReal hne).symm ▸ ENNReal.ofReal_le_ofReal hle
  obtain ⟨S, -, hS_cov⟩ := (isCompact_closedBall (0 : E) R).elim_nhds_subcover
    (fun x ↦ Metric.ball x (ε / 3)) (fun x _ ↦ Metric.ball_mem_nhds x hε3)
  let S' := insert (0 : E) S; let e := S'.equivFin.symm; let c := fun i ↦ (e i).1
  let B := fun i ↦ Metric.ball (c i) (ε / 3)
  let Q := fun i ↦ B i \ ⋃ (j : Fin S'.card) (_ : j < i), B j
  have hQ_meas : ∀ i, MeasurableSet (Q i) := fun i ↦ measurableSet_ball.diff
    (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_ball)
  have hQ_disj : Pairwise (Disjoint on Q) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with h | h <;> refine Set.disjoint_left.mpr fun x h1 h2 ↦ ?_
    exacts [h2.2 (Set.mem_iUnion₂.mpr ⟨i, h, h1.1⟩), h1.2 (Set.mem_iUnion₂.mpr ⟨j, h, h2.1⟩)]
  have hQ_cover : μ₁ (⋃ i, Q i)ᶜ = 0 := by
    refine measure_mono_null (fun x (hx : x ∉ ⋃ i, Q i) ↦ ?_)
      (MeasureTheory.ballTruncMeasure_compl_ball_eq_zero μ hR)
    by_contra hnot
    obtain ⟨y, hyS, hxy⟩ := Set.mem_iUnion₂.mp
      (hS_cov (Metric.ball_subset_closedBall (by simpa using hnot)))
    let hits := Finset.univ.filter fun j : Fin S'.card ↦ x ∈ B j
    let iy := e.symm ⟨y, Finset.mem_insert_of_mem hyS⟩
    let i₀ := hits.min' ⟨iy, Finset.mem_filter.mpr ⟨Finset.mem_univ iy, by simpa [B, c, iy]⟩⟩
    refine hx (Set.mem_iUnion.mpr ⟨i₀, (Finset.mem_filter.mp (Finset.min'_mem hits _)).2, ?_⟩)
    intro hm; obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hm
    exact hj.not_ge (Finset.min'_le hits j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩))
  let μ₂ := MeasureTheory.quantizedMeasure μ₁ Q c
  have _ := MeasureTheory.isProbabilityMeasure_quantizedMeasure hQ_meas hQ_disj hQ_cover c
  have hW₂ := MeasureTheory.wassersteinEDist_quantizedMeasure_le 2 hQ_meas hQ_disj hQ_cover
    fun _ _ hx ↦ (Metric.mem_ball.mp hx.1).le
  obtain ⟨N, hN_pos, y, -, hW₃⟩ := MeasureTheory.exists_uniformProbMeasure_wassersteinEDist_le
    measurable_edist two_ne_zero ENNReal.ofNat_ne_top c
    (MeasureTheory.isWeightVec_quantizedWeights hQ_meas hQ_disj hQ_cover)
    (ENNReal.ofReal_pos.mpr hε3).ne'
  rw [← MeasureTheory.quantizedMeasure_eq_finiteProbMeasure μ₁ Q c] at hW₃
  refine ⟨MeasureTheory.uniformProbMeasure y,
    isRationalMeasure_iff.mpr ⟨N, isIntMultipleMeasure_uniformProbMeasure hN_pos y⟩, ?_⟩
  have htri := ((TauCeti.wassersteinEDist_triangle measurable_edist (by norm_num) μ μ₁ μ₂).trans
    (add_le_add hW₁ hW₂) |> fun h ↦
      (TauCeti.wassersteinEDist_triangle measurable_edist (by norm_num) μ μ₂
        (MeasureTheory.uniformProbMeasure y)).trans (add_le_add h hW₃))
  refine htri.trans_eq ?_
  rw [← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add (by positivity) hε3.le]
  congr 1; ring

/-- **Strict rational $W_2$-approximation**: `μ` is strictly within `ε > 0` in `W₂` of a
rational distribution `ν`. -/
theorem exists_isRationalMeasure_wassersteinEDist_two_lt
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : Measure E, IsRationalMeasure ν ∧
      TauCeti.wassersteinEDist 2 μ ν < ENNReal.ofReal ε := by
  obtain ⟨ν, hν, hle⟩ := exists_isRationalMeasure_wassersteinEDist_two_le hμ (half_pos hε)
  exact ⟨ν, hν, hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))⟩

/-- **Rational $W_2$-approximation (coupling form)**: `μ` admits a rational distribution `ν` and a
coupling `π` with `∫ p, dist p.1 p.2 ^ 2 ∂π ≤ ε ^ 2`. -/
theorem exists_isRationalMeasure_coupling_dist_sq_le
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ν : Measure E) (π : Measure (E × E)),
      IsRationalMeasure ν ∧ TauCeti.IsCoupling π μ ν ∧
        Integrable (fun p : E × E ↦ dist p.1 p.2 ^ 2) π ∧
        ∫ p : E × E, dist p.1 p.2 ^ 2 ∂π ≤ ε ^ 2 := by
  obtain ⟨ν, hν_rat, hW⟩ := exists_isRationalMeasure_wassersteinEDist_two_le hμ hε
  have _ := hν_rat.isProbabilityMeasure
  obtain ⟨π, hπ, hπ_eq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    two_ne_zero ENNReal.ofNat_ne_top μ ν ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩
  have hint := integrable_dist_sq_of_isCoupling hπ hμ (hν_rat.integrable _)
  exact ⟨ν, π, hν_rat, hπ, hint, integral_dist_sq_le_of_eLpNorm hε.le hint (hπ_eq ▸ hW)⟩

end RationalApproximation

/-! ### 2. $W_2$-Continuity of Information-Constrained Optimal Transport -/

section InfoConstrainedOTContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Symmetry of `infoConstrainedOT` in its two marginal measures. -/
theorem infoConstrainedOT_comm {γ μ : Measure E} [IsProbabilityMeasure γ]
    [IsProbabilityMeasure μ] (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ)
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) (R : ℝ) :
    infoConstrainedOT γ μ R = infoConstrainedOT μ γ R := by
  have key : ∀ (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β],
      Integrable (fun y : E ↦ ‖y‖ ^ 2) α → Integrable (fun z : E ↦ ‖z‖ ^ 2) β →
        infoConstrainedOT α β R ≤ infoConstrainedOT β α R := fun α β _ _ hα hβ ↦ by
    rw [infoConstrainedOT_def]
    refine csSup_le (Set.Nonempty.image _ ⟨α.prod β, prod_mem_admissibleInfoCouplings α β R⟩) ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    rw [mem_admissibleInfoCouplings_iff] at hρ
    have _ := hρ.1.isProbabilityMeasure
    have hρ' := TauCeti.isCoupling_map_swap_iff.2 hρ.1
    have heq : ∫ p : E × E, ⟪p.1, p.2⟫ ∂ρ = ∫ p : E × E, ⟪p.1, p.2⟫ ∂(ρ.map Prod.swap) := by
      rw [integral_map measurable_swap.aemeasurable
        (integrable_inner_of_isCoupling hρ' hβ hα).aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun p ↦ (real_inner_comm p.1 p.2).symm)
    simpa [heq] using le_infoConstrainedOT_of_mem (mem_admissibleInfoCouplings_iff.mpr
      ⟨hρ', (InformationTheory.mutualInfo_swap ρ).le.trans hρ.2⟩) hβ hα
  exact le_antisymm (key γ μ hγ hμ) (key μ γ hμ hγ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_integral_inner_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {Θ : Measure Ω} {f g : Ω → E} (hf2 : Integrable (fun w ↦ ‖f w‖ ^ 2) Θ)
    (hg2 : Integrable (fun w ↦ ‖g w‖ ^ 2) Θ) (hfg : Integrable (fun w ↦ ⟪f w, g w⟫) Θ) :
    |∫ w, ⟪f w, g w⟫ ∂Θ| ≤
      Real.sqrt (∫ w, ‖f w‖ ^ 2 ∂Θ) * Real.sqrt (∫ w, ‖g w‖ ^ 2 ∂Θ) := by
  have hfm : AEStronglyMeasurable (fun w ↦ ‖f w‖) Θ :=
    ((by fun_prop : Continuous Real.sqrt).comp_aestronglyMeasurable
      hf2.aestronglyMeasurable).congr (ae_of_all _ fun w ↦ Real.sqrt_sq (norm_nonneg _))
  have hgm : AEStronglyMeasurable (fun w ↦ ‖g w‖) Θ :=
    ((by fun_prop : Continuous Real.sqrt).comp_aestronglyMeasurable
      hg2.aestronglyMeasurable).congr (ae_of_all _ fun w ↦ Real.sqrt_sq (norm_nonneg _))
  have hfL2 : MemLp (fun w ↦ ‖f w‖) 2 Θ :=
    (memLp_two_iff_integrable_sq_norm hfm).2 (by simpa using hf2)
  have hgL2 : MemLp (fun w ↦ ‖g w‖) 2 Θ :=
    (memLp_two_iff_integrable_sq_norm hgm).2 (by simpa using hg2)
  have hmul_int : Integrable (fun w ↦ ‖f w‖ * ‖g w‖) Θ := by
    refine ((hf2.add hg2).div_const 2).mono' (hfm.mul hgm) (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have : 0 ≤ (‖f w‖ - ‖g w‖) ^ 2 := sq_nonneg _
    dsimp only [Pi.div_apply, Pi.add_apply]; linarith
  have h1 : |∫ w, ⟪f w, g w⟫ ∂Θ| ≤ ∫ w, ‖f w‖ * ‖g w‖ ∂Θ :=
    (abs_integral_le_integral_abs).trans <|
      integral_mono hfg.abs hmul_int fun w ↦ abs_real_inner_le_norm (f w) (g w)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hfL2 hgL2
  have hF : 0 ≤ ∫ w, ‖f w‖ ^ 2 ∂Θ := integral_nonneg fun _ ↦ sq_nonneg _
  have hG : 0 ≤ ∫ w, ‖g w‖ ^ 2 ∂Θ := integral_nonneg fun _ ↦ sq_nonneg _
  calc |∫ w, ⟪f w, g w⟫ ∂Θ| ≤ ∫ w, ‖f w‖ * ‖g w‖ ∂Θ := h1
    _ ≤ Real.sqrt ((∫ w, ‖f w‖ * ‖g w‖ ∂Θ) ^ 2) :=
        (Real.sqrt_sq (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm.le
    _ ≤ Real.sqrt ((∫ w, ‖f w‖ ^ 2 ∂Θ) * ∫ w, ‖g w‖ ^ 2 ∂Θ) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (∫ w, ‖f w‖ ^ 2 ∂Θ) * Real.sqrt (∫ w, ‖g w‖ ^ 2 ∂Θ) := Real.sqrt_mul hF _

/-- **Left $W_2$-perturbation bound for `infoConstrainedOT`**. -/
theorem le_infoConstrainedOT_add_of_isCoupling_left
    {γ γ' μ : Measure E} [IsProbabilityMeasure γ] [IsProbabilityMeasure γ']
    [IsProbabilityMeasure μ] (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ)
    (hγ' : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ')
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {π : Measure (E × E)} (hπ : TauCeti.IsCoupling π γ γ')
    {ε : ℝ} (hε : 0 ≤ ε) (hdist : ∫ p : E × E, dist p.1 p.2 ^ 2 ∂π ≤ ε ^ 2) (R : ℝ) :
    infoConstrainedOT γ' μ R - ε * Real.sqrt (∫ z : E, ‖z‖ ^ 2 ∂μ) ≤
      infoConstrainedOT γ μ R := by
  have _ := nonempty_of_isProb γ'; have _ := hπ.isProbabilityMeasure
  let πs := π.map Prod.swap
  have hπs : TauCeti.IsCoupling πs γ' γ := TauCeti.isCoupling_map_swap_iff.2 hπ
  have _ := hπs.isProbabilityMeasure
  let κ : Kernel E E := πs.condKernel
  have hdis : γ' ⊗ₘ κ = πs := by simpa [hπs.fst_eq] using Measure.disintegrate πs κ
  have hκ_comp : κ ∘ₘ γ' = γ := by rw [← Measure.snd_compProd, hdis, hπs.snd_eq]
  suffices h : infoConstrainedOT γ' μ R ≤
      infoConstrainedOT γ μ R + ε * Real.sqrt (∫ z : E, ‖z‖ ^ 2 ∂μ) by linarith
  rw [infoConstrainedOT_def]
  refine csSup_le (Set.Nonempty.image _ ⟨γ'.prod μ, prod_mem_admissibleInfoCouplings γ' μ R⟩) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  rw [mem_admissibleInfoCouplings_iff] at hQ
  have _ := hQ.1.isProbabilityMeasure
  let σ := Q.map Prod.swap
  have hσ : TauCeti.IsCoupling σ μ γ' := TauCeti.isCoupling_map_swap_iff.2 hQ.1
  have _ := hσ.isProbabilityMeasure
  let e_assoc : (E × E) × E → E × E × E := fun p ↦ (p.1.1, p.1.2, p.2)
  have he_assoc : Measurable e_assoc :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  let Θ : Measure (E × E × E) := (σ ⊗ₘ (κ.comap Prod.snd measurable_snd)).map e_assoc
  have hΘ_apply : ∀ {A : Set (E × E × E)}, MeasurableSet A →
      Θ A = ∫⁻ w : E × E, κ w.2 {y | (w.1, w.2, y) ∈ A} ∂σ := fun {A} hA ↦ by
    rw [Measure.map_apply he_assoc hA, Measure.compProd_apply (hA.preimage he_assoc)]
    refine lintegral_congr fun w ↦ ?_
    rw [Kernel.comap_apply]
    rfl
  have hΘ_zy' : Θ.map (Prod.map id Prod.fst) = σ := by
    rw [Measure.map_map (measurable_id.prodMap measurable_fst) he_assoc]
    exact Measure.fst_compProd σ (κ.comap Prod.snd measurable_snd)
  have hΘ_y'y : Θ.snd = πs := by
    ext s hs
    rw [Measure.snd_apply hs, hΘ_apply (measurable_snd hs)]
    have hm : Measurable (fun y' : E ↦ κ y' (Prod.mk y' ⁻¹' s)) :=
      Kernel.measurable_kernel_prodMk_left hs
    have hcomp : (fun w : E × E ↦ κ w.2 {y | (w.1, w.2, y) ∈ Prod.snd ⁻¹' s}) =
        fun w : E × E ↦ κ w.2 (Prod.mk w.2 ⁻¹' s) := rfl
    rw [hcomp, ← lintegral_map hm measurable_snd, ← Measure.snd, hσ.snd_eq,
      ← Measure.compProd_apply hs, hdis]
  let ρ : Measure (E × E) := (κ ∥ₖ Kernel.id) ∘ₘ Q
  have hΘ_yz : Θ.map (fun q : E × E × E ↦ (q.2.2, q.1)) = ρ := by
    ext s hs
    have hf : Measurable (fun q : E × E × E ↦ (q.2.2, q.1)) :=
      (measurable_snd.comp measurable_snd).prodMk measurable_fst
    rw [Measure.map_apply hf hs, hΘ_apply (hs.preimage hf),
      Measure.bind_apply hs (Kernel.aemeasurable _)]
    have hm : Measurable (fun w : E × E ↦ κ w.2 {y | (y, w.1) ∈ s}) :=
      Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.snd measurable_snd)
        (hs.preimage (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
    have hswap : ∫⁻ w : E × E, κ w.2 {y | (y, w.1) ∈ s} ∂σ =
        ∫⁻ p : E × E, κ p.1 {y | (y, p.2) ∈ s} ∂Q := by
      dsimp only [σ]; rw [lintegral_map hm measurable_swap]; rfl
    have hrhs : ∀ p : E × E, (κ ∥ₖ Kernel.id) p s = κ p.1 {y | (y, p.2) ∈ s} := fun p ↦ by
      rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.prod_apply hs]
      refine (lintegral_congr fun y ↦ ?_).trans (lintegral_indicator_one
        (measurable_prodMk_right hs))
      rw [Measure.dirac_apply' _ (measurable_prodMk_left hs)]; rfl
    simpa [hswap] using lintegral_congr fun p ↦ (hrhs p).symm
  have hΘ_z : Θ.map Prod.fst = μ := by
    rw [show (Prod.fst : E × E × E → E) = Prod.fst ∘ Prod.map id Prod.fst from rfl,
      ← Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst), hΘ_zy',
      ← Measure.fst, hσ.fst_eq]
  have hρ_coupl : TauCeti.IsCoupling ρ γ μ := ⟨by
    rw [← hΘ_yz, Measure.fst, Measure.map_map measurable_fst (by fun_prop),
      show (Prod.fst ∘ fun q : E × E × E ↦ (q.2.2, q.1)) = Prod.snd ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_snd measurable_snd]
    change Θ.snd.snd = γ; rw [hΘ_y'y, hπs.snd_eq],
    by rw [← hΘ_yz, Measure.snd, Measure.map_map measurable_snd (by fun_prop)]; exact hΘ_z⟩
  have hρ_mi : InformationTheory.mutualInfo ρ ≤ ENNReal.ofReal R := by
    refine le_trans ?_ hQ.2
    rw [InformationTheory.mutualInfo_def, InformationTheory.mutualInfo_def,
      hρ_coupl.fst_eq, hρ_coupl.snd_eq, hQ.1.fst_eq, hQ.1.snd_eq,
      show γ.prod μ = (κ ∥ₖ Kernel.id) ∘ₘ (γ'.prod μ) by rw [← Measure.prod_comp_left, hκ_comp]]
    exact InformationTheory.klDiv_comp_right_le Q (γ'.prod μ) (κ ∥ₖ Kernel.id)
  have hΘ_zy'_swap : Θ.map (fun q : E × E × E ↦ (q.2.1, q.1)) = Q := by
    rw [show (fun q : E × E × E ↦ (q.2.1, q.1)) = Prod.swap ∘ Prod.map id Prod.fst from rfl,
      ← Measure.map_map measurable_swap (measurable_id.prodMap measurable_fst), hΘ_zy']
    dsimp only [σ]; rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq]
    exact Measure.map_id
  have hΘ_yy' : Θ.map (fun q : E × E × E ↦ (q.2.2, q.2.1)) = π := by
    rw [show (fun q : E × E × E ↦ (q.2.2, q.2.1)) = Prod.swap ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_swap measurable_snd, ← Measure.snd, hΘ_y'y]
    dsimp only [πs]; rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq]
    exact Measure.map_id
  have hmy'z : Measurable (fun q : E × E × E ↦ (q.2.1, q.1)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  have hmyz : Measurable (fun q : E × E × E ↦ (q.2.2, q.1)) :=
    (measurable_snd.comp measurable_snd).prodMk measurable_fst
  have hmyy' : Measurable (fun q : E × E × E ↦ (q.2.2, q.2.1)) :=
    (measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)
  have hint_Q := integrable_inner_of_isCoupling hQ.1 hγ' hμ
  have hint_ρ := integrable_inner_of_isCoupling hρ_coupl hγ hμ
  have hint_π := integrable_dist_sq_of_isCoupling hπ hγ hγ'
  have hint_y'z : Integrable (fun q : E × E × E ↦ ⟪q.2.1, q.1⟫) Θ :=
    integrable_comp_of_map_eq hmy'z hΘ_zy'_swap hint_Q
  have hint_yz : Integrable (fun q : E × E × E ↦ ⟪q.2.2, q.1⟫) Θ :=
    integrable_comp_of_map_eq hmyz hΘ_yz hint_ρ
  have hint_diff : Integrable (fun q : E × E × E ↦ ‖q.2.1 - q.2.2‖ ^ 2) Θ := by
    simpa only [dist_comm, dist_eq_norm] using integrable_comp_of_map_eq hmyy' hΘ_yy' hint_π
  have hcs := abs_integral_inner_le_sqrt_mul_sqrt hint_diff
    (integrable_comp_of_map_eq measurable_fst hΘ_z hμ)
    ((hint_y'z.sub hint_yz).congr (ae_of_all _ fun q ↦ by simp only [Pi.sub_apply, inner_sub_left]))
  have heq_diff : ∫ q : E × E × E, ‖q.2.1 - q.2.2‖ ^ 2 ∂Θ = ∫ p : E × E, dist p.1 p.2 ^ 2 ∂π := by
    simpa only [dist_comm, dist_eq_norm] using
      integral_map_eq hmyy' hΘ_yy' hint_π.aestronglyMeasurable
  have heq_z : ∫ q : E × E × E, ‖q.1‖ ^ 2 ∂Θ = ∫ z : E, ‖z‖ ^ 2 ∂μ :=
    integral_map_eq measurable_fst hΘ_z hμ.aestronglyMeasurable
  rw [heq_diff, heq_z] at hcs
  have hdiff_id : (∫ p : E × E, ⟪p.1, p.2⟫ ∂Q) - (∫ p : E × E, ⟪p.1, p.2⟫ ∂ρ) =
      ∫ q : E × E × E, ⟪q.2.1 - q.2.2, q.1⟫ ∂Θ := by
    rw [← integral_map_eq hmy'z hΘ_zy'_swap hint_Q.aestronglyMeasurable,
      ← integral_map_eq hmyz hΘ_yz hint_ρ.aestronglyMeasurable, ← integral_sub hint_y'z hint_yz]
    exact integral_congr_ae (ae_of_all _ fun q ↦ (inner_sub_left q.2.1 q.2.2 q.1).symm)
  have hbound : (∫ p : E × E, ⟪p.1, p.2⟫ ∂Q) - (∫ p : E × E, ⟪p.1, p.2⟫ ∂ρ) ≤
      ε * Real.sqrt (∫ z : E, ‖z‖ ^ 2 ∂μ) :=
    hdiff_id ▸ (le_abs_self _).trans (hcs.trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.mpr ⟨hε, hdist⟩) (Real.sqrt_nonneg _)))
  have hρ_le := le_infoConstrainedOT_of_mem
    (mem_admissibleInfoCouplings_iff.mpr ⟨hρ_coupl, hρ_mi⟩) hγ hμ
  linarith

/-- **Two-sided left $W_2$-continuity bound for `infoConstrainedOT`**. -/
theorem abs_infoConstrainedOT_sub_le_of_isCoupling_left
    {γ γ' μ : Measure E} [IsProbabilityMeasure γ] [IsProbabilityMeasure γ']
    [IsProbabilityMeasure μ] (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ)
    (hγ' : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ')
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {π : Measure (E × E)} (hπ : TauCeti.IsCoupling π γ γ')
    {ε : ℝ} (hε : 0 ≤ ε) (hdist : ∫ p : E × E, dist p.1 p.2 ^ 2 ∂π ≤ ε ^ 2) (R : ℝ) :
    |infoConstrainedOT γ μ R - infoConstrainedOT γ' μ R| ≤
      ε * Real.sqrt (∫ z : E, ‖z‖ ^ 2 ∂μ) := by
  have h1 := le_infoConstrainedOT_add_of_isCoupling_left hγ hγ' hμ hπ hε hdist R
  have h2 := le_infoConstrainedOT_add_of_isCoupling_left hγ' hγ hμ
    (TauCeti.isCoupling_map_swap_iff.2 hπ) hε
    (by rw [integral_dist_sq_map_swap hπ hγ hγ']; exact hdist) R
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Two-sided right $W_2$-continuity bound for `infoConstrainedOT`**. -/
theorem abs_infoConstrainedOT_sub_le_of_isCoupling_right
    {γ μ μ' : Measure E} [IsProbabilityMeasure γ] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ)
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    (hμ' : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ')
    {π : Measure (E × E)} (hπ : TauCeti.IsCoupling π μ μ')
    {ε : ℝ} (hε : 0 ≤ ε) (hdist : ∫ p : E × E, dist p.1 p.2 ^ 2 ∂π ≤ ε ^ 2) (R : ℝ) :
    |infoConstrainedOT γ μ R - infoConstrainedOT γ μ' R| ≤
      ε * Real.sqrt (∫ y : E, ‖y‖ ^ 2 ∂γ) := by
  rw [infoConstrainedOT_comm hγ hμ R, infoConstrainedOT_comm hγ hμ' R]
  exact abs_infoConstrainedOT_sub_le_of_isCoupling_left hμ hμ' hγ hπ hε hdist R

end InfoConstrainedOTContinuity

/-! ### 3. Integrability and $W_2$-Continuity of the Rate-Distortion Integral -/

section RateDistortionContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Integrability of the rate-distortion integrand** on `(0, ∞)`. -/
theorem integrableOn_sqrt_min_selfRateDistortion
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    (R : ℝ) :
    IntegrableOn (fun σ : ℝ ↦ Real.sqrt (min R (selfRateDistortion μ σ))) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun σ ↦ Real.sqrt (min R (selfRateDistortion μ σ))
  let g : ℝ → ℝ := fun σ ↦ if 0 < σ then f σ else Real.sqrt (max R 0)
  have hg_anti : Antitone g := fun σ₁ σ₂ hσ ↦ by
    by_cases h1 : 0 < σ₁ <;> by_cases h2 : 0 < σ₂
    · simp only [g, h1, h2, ↓reduceIte]
      exact Real.sqrt_le_sqrt (min_le_min_left R (selfRateDistortion_antitoneOn_Ioi hμ h1 h2 hσ))
    · exact False.elim (h2 (lt_of_lt_of_le h1 hσ))
    · simp only [g, h1, h2, ↓reduceIte]
      exact Real.sqrt_le_sqrt ((min_le_left R _).trans (le_max_left R 0))
    · simp only [g, h1, h2, ↓reduceIte, le_rfl]
  have hIoc : IntegrableOn f (Set.Ioc 0 (2 * Real.sqrt (∫ z : E, ‖z‖ ^ 2 ∂μ))) := by
    have hf_Ioc : AEStronglyMeasurable f
        (volume.restrict (Set.Ioc 0 (2 * Real.sqrt (∫ z : E, ‖z‖ ^ 2 ∂μ)))) :=
      hg_anti.measurable.aestronglyMeasurable.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ; simp [g, hσ.1])
    refine (integrableOn_const (C := Real.sqrt (max R 0))
      (hs := measure_Ioc_lt_top.ne)).mono' hf_Ioc (ae_of_all _ fun σ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((min_le_left R _).trans (le_max_left R 0))
  have hIoi : IntegrableOn f (Set.Ioi (2 * Real.sqrt (∫ z : E, ‖z‖ ^ 2 ∂μ))) :=
    integrableOn_zero.congr_fun (fun σ (hσ : _ < σ) ↦ by
      dsimp only [f]; rw [selfRateDistortion_eq_zero_of_ge hμ hσ.le]
      exact (Real.sqrt_eq_zero_of_nonpos (min_le_right R 0)).symm) measurableSet_Ioi
  refine (hIoc.union hIoi).mono_set fun σ (hσ : 0 < σ) ↦ ?_
  rcases le_or_gt σ (2 * Real.sqrt (∫ z : E, ‖z‖ ^ 2 ∂μ)) with hle | hgt
  exacts [Or.inl ⟨hσ, hle⟩, Or.inr hgt]

/-- **Shifted rate-distortion stability under $W_2$-couplings**. -/
theorem selfRateDistortion_le_shift_of_isCoupling
    {μ ν : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) (hν : Integrable (fun z : E ↦ ‖z‖ ^ 2) ν)
    {π : Measure (E × E)} (hπ : TauCeti.IsCoupling π μ ν)
    {ε : ℝ} (hε : 0 ≤ ε) (hdist : ∫ p : E × E, dist p.1 p.2 ^ 2 ∂π ≤ ε ^ 2)
    {σ : ℝ} (hσ : 0 < σ) :
    selfRateDistortion ν (σ + 2 * ε) ≤ selfRateDistortion μ σ := by
  have _ := nonempty_of_isProb μ; have _ := hπ.isProbabilityMeasure
  rw [selfRateDistortion_def, selfRateDistortion_def]
  refine ENNReal.toReal_mono (ennrealSelfRateDistortion_ne_top_of_pos hμ hσ) ?_
  let κ : Kernel E E := π.condKernel
  have hdis : μ ⊗ₘ κ = π := by simpa [hπ.fst_eq] using Measure.disintegrate π κ
  have hκ_comp : κ ∘ₘ μ = ν := by rw [← Measure.snd_compProd, hdis, hπ.snd_eq]
  rw [ennrealSelfRateDistortion_def, ennrealSelfRateDistortion_def]
  refine le_iInf₂ fun ρ hρ ↦ ?_
  rw [mem_selfCouplingsWithin_iff] at hρ
  have _ := hρ.1.isProbabilityMeasure
  let ρ' : Measure (E × E) := (κ ∥ₖ κ) ∘ₘ ρ
  have hρ'_coupl : TauCeti.IsCoupling ρ' ν ν := ⟨by
    ext s hs
    rw [Measure.fst_apply hs, Measure.bind_apply (measurable_fst hs) (Kernel.aemeasurable _)]
    simp_rw [show ∀ p : E × E, (κ ∥ₖ κ) p (Prod.fst ⁻¹' s) = κ p.1 s from fun p ↦ by
      rw [← Set.prod_univ, Kernel.parallelComp_apply, Measure.prod_prod, measure_univ, mul_one]]
    rw [← hκ_comp, Measure.bind_apply hs κ.aemeasurable, ← hρ.1.fst_eq, Measure.fst,
      lintegral_map (Kernel.measurable_coe _ hs) measurable_fst], by
    ext s hs
    rw [Measure.snd_apply hs, Measure.bind_apply (measurable_snd hs) (Kernel.aemeasurable _)]
    simp_rw [show ∀ p : E × E, (κ ∥ₖ κ) p (Prod.snd ⁻¹' s) = κ p.2 s from fun p ↦ by
      rw [← Set.univ_prod, Kernel.parallelComp_apply, Measure.prod_prod, measure_univ, one_mul]]
    rw [← hκ_comp, Measure.bind_apply hs κ.aemeasurable, ← hρ.1.snd_eq, Measure.snd,
      lintegral_map (Kernel.measurable_coe _ hs) measurable_snd]⟩
  have hρ'_mi : InformationTheory.mutualInfo ρ' ≤ InformationTheory.mutualInfo ρ := by
    rw [InformationTheory.mutualInfo_def, InformationTheory.mutualInfo_def,
      hρ'_coupl.fst_eq, hρ'_coupl.snd_eq, hρ.1.fst_eq, hρ.1.snd_eq,
      show ν.prod ν = (κ ∥ₖ κ) ∘ₘ (μ.prod μ) by
        rw [← hκ_comp, Measure.prod_comp_right, Measure.prod_comp_left, Measure.comp_assoc,
          Kernel.parallelComp_comp_parallelComp, Kernel.comp_id, Kernel.id_comp]]
    exact InformationTheory.klDiv_comp_right_le ρ (μ.prod μ) (κ ∥ₖ κ)
  have hint_ρ' := integrable_dist_sq_of_isCoupling hρ'_coupl hν hν
  let Θ : Measure ((E × E) × (E × E)) := ρ ⊗ₘ (κ ∥ₖ κ)
  have hΘ_1 : Θ.map (fun w : (E × E) × (E × E) ↦ (w.1.1, w.2.1)) = π := by
    ext s hs
    have hf : Measurable (fun w : (E × E) × (E × E) ↦ (w.1.1, w.2.1)) := by fun_prop
    rw [Measure.map_apply hf hs, Measure.compProd_apply (hs.preimage hf), ← hdis,
      Measure.compProd_apply hs]
    change ∫⁻ p : E × E, (κ ∥ₖ κ) p {q | (p.1, q.1) ∈ s} ∂ρ = _
    simp_rw [show ∀ p : E × E, (κ ∥ₖ κ) p {q | (p.1, q.1) ∈ s} =
        κ p.1 (Prod.mk p.1 ⁻¹' s) from fun p ↦ by
      rw [Kernel.parallelComp_apply, show {q : E × E | (p.1, q.1) ∈ s} =
        (Prod.mk p.1 ⁻¹' s) ×ˢ Set.univ by ext ⟨_, _⟩; simp,
        Measure.prod_prod, measure_univ, mul_one]]
    rw [← hρ.1.fst_eq, Measure.fst,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_fst]
  have hΘ_2 : Θ.map (fun w : (E × E) × (E × E) ↦ (w.1.2, w.2.2)) = π := by
    ext s hs
    have hf : Measurable (fun w : (E × E) × (E × E) ↦ (w.1.2, w.2.2)) := by fun_prop
    rw [Measure.map_apply hf hs, Measure.compProd_apply (hs.preimage hf), ← hdis,
      Measure.compProd_apply hs]
    change ∫⁻ p : E × E, (κ ∥ₖ κ) p {q | (p.2, q.2) ∈ s} ∂ρ = _
    simp_rw [show ∀ p : E × E, (κ ∥ₖ κ) p {q | (p.2, q.2) ∈ s} =
        κ p.2 (Prod.mk p.2 ⁻¹' s) from fun p ↦ by
      rw [Kernel.parallelComp_apply, show {q : E × E | (p.2, q.2) ∈ s} =
        Set.univ ×ˢ (Prod.mk p.2 ⁻¹' s) by ext ⟨_, _⟩; simp,
        Measure.prod_prod, measure_univ, one_mul]]
    rw [← hρ.1.snd_eq, Measure.snd,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]
  have heLp_π := eLpNorm_edist_le_of_sq hε (integrable_dist_sq_of_isCoupling hπ hμ hν) hdist
  have heLp_ρ := eLpNorm_edist_le_of_sq hσ.le hρ.2.1 hρ.2.2
  have heLp_ρ' : eLpNorm (fun p : E × E ↦ edist p.1 p.2) 2 ρ' ≤ ENNReal.ofReal (σ + 2 * ε) := by
    rw [← eLpNorm_comp_measurePreserving (f := (Prod.snd : (E × E) × (E × E) → E × E))
      (g := fun p : E × E ↦ edist p.1 p.2) measurable_edist.aestronglyMeasurable
      ⟨measurable_snd, Measure.snd_compProd ρ (κ ∥ₖ κ)⟩]
    have htri1 : eLpNorm (fun w : (E × E) × (E × E) ↦ edist w.2.1 w.2.2) 2 Θ ≤
        eLpNorm ((fun w ↦ edist w.1.1 w.2.1) +
          ((fun w ↦ edist w.1.1 w.1.2) + fun w ↦ edist w.1.2 w.2.2)) 2 Θ :=
      eLpNorm_mono_eNorm (measurable_edist.comp measurable_snd).aestronglyMeasurable fun w ↦ by
        simpa only [eNorm_eq_self, Pi.add_apply, edist_comm w.2.1 w.1.1] using
          (edist_triangle w.2.1 w.1.1 w.2.2).trans
            (add_le_add le_rfl (edist_triangle w.1.1 w.1.2 w.2.2))
    refine (htri1.trans ((eLpNorm_add_le (by norm_num)).trans
      (add_le_add le_rfl (eLpNorm_add_le (by norm_num))))).trans ?_
    have h1 := (eLpNorm_comp_measurePreserving (f := fun w : (E × E) × (E × E) ↦ (w.1.1, w.2.1))
      (g := fun p : E × E ↦ edist p.1 p.2)
      measurable_edist.aestronglyMeasurable ⟨by fun_prop, hΘ_1⟩).le.trans heLp_π
    have hmid := (eLpNorm_comp_measurePreserving (f := (Prod.fst : (E × E) × (E × E) → E × E))
      (g := fun p : E × E ↦ edist p.1 p.2) measurable_edist.aestronglyMeasurable
      ⟨measurable_fst, Measure.fst_compProd ρ (κ ∥ₖ κ)⟩).le.trans heLp_ρ
    have h2 := (eLpNorm_comp_measurePreserving (f := fun w : (E × E) × (E × E) ↦ (w.1.2, w.2.2))
      (g := fun p : E × E ↦ edist p.1 p.2)
      measurable_edist.aestronglyMeasurable ⟨by fun_prop, hΘ_2⟩).le.trans heLp_π
    calc eLpNorm (fun w ↦ edist w.1.1 w.2.1) 2 Θ +
          (eLpNorm (fun w ↦ edist w.1.1 w.1.2) 2 Θ + eLpNorm (fun w ↦ edist w.1.2 w.2.2) 2 Θ)
        ≤ ENNReal.ofReal ε + (ENNReal.ofReal σ + ENNReal.ofReal ε) :=
          add_le_add h1 (add_le_add hmid h2)
      _ = ENNReal.ofReal (σ + 2 * ε) := by
          rw [← ENNReal.ofReal_add hσ.le hε, ← ENNReal.ofReal_add hε (by positivity)]
          congr 1; ring
  exact (iInf₂_le ρ' (mem_selfCouplingsWithin_iff.mpr ⟨hρ'_coupl, hint_ρ',
    integral_dist_sq_le_of_eLpNorm (by positivity) hint_ρ' heLp_ρ'⟩)).trans hρ'_mi

/-- **Lipschitz continuity of the rate-distortion integral in $W_2$**. -/
theorem abs_setIntegral_sqrt_min_selfRateDistortion_sub_le
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) (hν : Integrable (fun z : E ↦ ‖z‖ ^ 2) ν)
    {π : Measure (E × E)} (hπ : TauCeti.IsCoupling π μ ν)
    {ε : ℝ} (hε : 0 ≤ ε) (hdist : ∫ p : E × E, dist p.1 p.2 ^ 2 ∂π ≤ ε ^ 2) (R : ℝ) :
    |(∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ))) -
        ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion ν σ))| ≤
      2 * ε * Real.sqrt (max R 0) := by
  have one_side : ∀ (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β],
      Integrable (fun z : E ↦ ‖z‖ ^ 2) α → Integrable (fun z : E ↦ ‖z‖ ^ 2) β →
      ∀ {ϖ : Measure (E × E)}, TauCeti.IsCoupling ϖ α β →
      (∫ p : E × E, dist p.1 p.2 ^ 2 ∂ϖ ≤ ε ^ 2) →
      (∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion β σ))) -
        (∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion α σ))) ≤
        2 * ε * Real.sqrt (max R 0) := fun α β _ _ hα hβ ϖ hϖ hϖ_dist ↦ by
    let fα : ℝ → ℝ := fun σ ↦ Real.sqrt (min R (selfRateDistortion α σ))
    let fβ : ℝ → ℝ := fun σ ↦ Real.sqrt (min R (selfRateDistortion β σ))
    have hint_α := integrableOn_sqrt_min_selfRateDistortion hα R
    have hint_β := integrableOn_sqrt_min_selfRateDistortion hβ R
    have hint_Ioc : IntegrableOn fβ (Set.Ioc 0 (2 * ε)) := hint_β.mono_set (fun _ h ↦ h.1)
    have hint_Ioi : IntegrableOn fβ (Set.Ioi (2 * ε)) :=
      hint_β.mono_set (fun _ h ↦ lt_of_le_of_lt (by linarith) h)
    have hunion : ∫ τ in Set.Ioi 0, fβ τ =
        (∫ τ in Set.Ioc 0 (2 * ε), fβ τ) + ∫ τ in Set.Ioi (2 * ε), fβ τ := by
      rw [(Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ 2 * ε)).symm]
      exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Ioc hint_Ioi
    have h_head : ∫ τ in Set.Ioc 0 (2 * ε), fβ τ ≤ 2 * ε * Real.sqrt (max R 0) :=
      (setIntegral_mono_on hint_Ioc (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun _ _ ↦ Real.sqrt_le_sqrt ((min_le_left R _).trans (le_max_left R 0))
      ).trans_eq (by rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), sub_zero,
        smul_eq_mul])
    have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (2 * ε)
    have hemb := (MeasurableEquiv.addRight (2 * ε)).measurableEmbedding
    have hpre : (fun σ : ℝ ↦ σ + 2 * ε) ⁻¹' Set.Ioi (2 * ε) = Set.Ioi 0 := by ext σ; simp
    have hint_shift : IntegrableOn (fun σ ↦ fβ (σ + 2 * ε)) (Set.Ioi 0) := by
      rw [← hpre]; exact (hmp.integrableOn_comp_preimage hemb).mpr hint_Ioi
    have h_tail : ∫ τ in Set.Ioi (2 * ε), fβ τ ≤ ∫ σ in Set.Ioi 0, fα σ := by
      rw [← hmp.setIntegral_preimage_emb hemb fβ (Set.Ioi (2 * ε)), hpre]
      exact setIntegral_mono_on hint_shift hint_α measurableSet_Ioi fun σ (hσ : 0 < σ) ↦
        Real.sqrt_le_sqrt (min_le_min_left R
          (selfRateDistortion_le_shift_of_isCoupling hα hβ hϖ hε hϖ_dist hσ))
    linarith
  have h1 := one_side μ ν hμ hν hπ hdist
  have h2 := one_side ν μ hν hμ (TauCeti.isCoupling_map_swap_iff.2 hπ)
    (by rw [integral_dist_sq_map_swap hπ hμ hν]; exact hdist)
  exact abs_sub_le_iff.mpr ⟨h2, h1⟩

end RateDistortionContinuity

/-! ### 4. Empirical Sequence Coupling (`[Lemma 3]{liu2025simple}`) -/

section EmpiricalSequenceCoupling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
private lemma sum_empCount_of_subset [DecidableEq E] {N : ℕ} (x : Fin N → E)
    {S : Finset E} (hx : ∀ i, x i ∈ S) : ∑ a ∈ S, empCount x a = N := by
  simp only [empCount_def]
  rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun i h1 h2 ↦
    hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)),
    show S.biUnion (fun a ↦ Finset.univ.filter fun i ↦ x i = a) = Finset.univ by
      ext i; simp [hx i], Finset.card_univ, Fintype.card_fin]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
private lemma exists_perm_match_counts [DecidableEq E] {N : ℕ} (x y : Fin N → E)
    (S : Finset E) :
    ∃ τ : Equiv.Perm (Fin N),
      (Finset.univ.filter fun i : Fin N ↦ x i ≠ y (τ i)).card ≤
        N - ∑ a ∈ S, min (empCount x a) (empCount y a) := by
  let A : S → Finset (Fin N) := fun a ↦ Finset.univ.filter fun i : Fin N ↦ x i = a.1
  let B : S → Finset (Fin N) := fun a ↦ Finset.univ.filter fun i : Fin N ↦ y i = a.1
  let k : S → ℕ := fun a ↦ min (A a).card (B a).card
  let F : (Σ a : S, Fin (k a)) → Fin N :=
    fun p ↦ (A p.1).orderEmbOfFin rfl (p.2.castLE (min_le_left _ _))
  let G : (Σ a : S, Fin (k a)) → Fin N :=
    fun p ↦ (B p.1).orderEmbOfFin rfl (p.2.castLE (min_le_right _ _))
  have hFx : ∀ p, x (F p) = p.1.1 := fun p ↦
    (Finset.mem_filter.mp ((A p.1).orderEmbOfFin_mem rfl _)).2
  have hGy : ∀ p, y (G p) = p.1.1 := fun p ↦
    (Finset.mem_filter.mp ((B p.1).orderEmbOfFin_mem rfl _)).2
  have hF : Injective F := by
    rintro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ h
    have ha : a₁ = a₂ := Subtype.ext ((hFx ⟨a₁, j₁⟩).symm.trans (h ▸ hFx ⟨a₂, j₂⟩))
    subst ha
    exact congrArg (Sigma.mk a₁)
      (Fin.ext (by simpa using congrArg Fin.val (((A a₁).orderEmbOfFin rfl).injective h)))
  have hG : Injective G := by
    rintro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ h
    have ha : a₁ = a₂ := Subtype.ext ((hGy ⟨a₁, j₁⟩).symm.trans (h ▸ hGy ⟨a₂, j₂⟩))
    subst ha
    exact congrArg (Sigma.mk a₁)
      (Fin.ext (by simpa using congrArg Fin.val (((B a₁).orderEmbOfFin rfl).injective h)))
  let I : Finset (Fin N) := Finset.univ.image F
  let J : Finset (Fin N) := Finset.univ.image G
  have hI_card : I.card = ∑ a ∈ S, min (empCount x a) (empCount y a) := by
    rw [Finset.card_image_of_injective _ hF, Finset.card_univ, Fintype.card_sigma]
    simp only [Fintype.card_fin, k, A, B, ← empCount_def]
    exact Finset.sum_coe_sort S fun a ↦ min (empCount x a) (empCount y a)
  have hIJ : I.card = J.card := by
    rw [Finset.card_image_of_injective _ hF, Finset.card_image_of_injective _ hG]
  have hIcJc : Iᶜ.card = Jᶜ.card := by simp [Finset.card_compl, hIJ]
  let mkEquiv (fn : (Σ a : S, Fin (k a)) → Fin N) (hfn : Injective fn) :
      (Σ a : S, Fin (k a)) ≃ ↥(Finset.univ.image fn) :=
    { toFun p := ⟨fn p, Finset.mem_image_of_mem fn (Finset.mem_univ p)⟩
      invFun i := Classical.choose (Finset.mem_image.mp i.2)
      left_inv p := hfn (Classical.choose_spec
        (Finset.mem_image.mp (Finset.mem_image_of_mem fn (Finset.mem_univ p)))).2
      right_inv i := Subtype.ext (Classical.choose_spec (Finset.mem_image.mp i.2)).2 }
  let eF := mkEquiv F hF; let eG := mkEquiv G hG
  let eC : {i : Fin N // i ∉ I} ≃ {j : Fin N // j ∉ J} :=
    (Equiv.subtypeEquivRight (by simp)).trans
      ((Finset.equivOfCardEq hIcJc).trans (Equiv.subtypeEquivRight (by simp)))
  let τ : Equiv.Perm (Fin N) :=
    (Equiv.sumCompl (· ∈ I)).symm.trans ((Equiv.sumCongr (eF.symm.trans eG) eC).trans
      (Equiv.sumCompl (· ∈ J)))
  have hτ : ∀ p, τ (F p) = G p := fun p ↦ by
    have hpI : F p ∈ I := Finset.mem_image_of_mem F (Finset.mem_univ p)
    have hsI : (Equiv.sumCompl (· ∈ I)).symm (F p) = Sum.inl ⟨F p, hpI⟩ :=
      (Equiv.sumCompl _).symm_apply_eq.mpr rfl
    change (Equiv.sumCompl (· ∈ J)) ((Equiv.sumCongr (eF.symm.trans eG) eC)
      ((Equiv.sumCompl (· ∈ I)).symm (F p))) = G p
    rw [hsI, Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply,
      show (⟨F p, hpI⟩ : ↥I) = eF p from rfl, eF.symm_apply_apply]; rfl
  refine ⟨τ, (Finset.card_le_card fun i hi ↦ ?_).trans
    (by rw [Finset.card_compl, Fintype.card_fin, hI_card])⟩
  rw [Finset.mem_compl]; intro hiI; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hiI
  exact (Finset.mem_filter.mp hi).2 ((hFx p).trans ((hGy p).symm.trans (by rw [hτ p])))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma uniformProbMeasure_singleton_real [DecidableEq E] {N : ℕ} (hN : 0 < N)
    (x : Fin N → E) (a : E) :
    (MeasureTheory.uniformProbMeasure x).real {a} = (empCount x a : ℝ) / (N : ℝ) := by
  have hm : MeasureTheory.uniformProbMeasure x {a} =
      ENNReal.ofReal ((empCount x a : ℝ) / (N : ℝ)) := by
    rw [MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass, Fintype.card_fin,
      show (∑ i : Fin N, ENNReal.ofReal ((N : ℝ)⁻¹) * ({a} : Set E).indicator 1 (x i)) =
        ENNReal.ofReal ((N : ℝ)⁻¹) * (empCount x a : ℝ≥0∞) from by
        rw [← Finset.mul_sum, empCount_def, Finset.card_filter]
        congr 1; simp [Set.indicator_apply],
      div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  rw [measureReal_def, hm, ENNReal.toReal_ofReal (by positivity)]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma map_perm_eq_uniformTypeClassMeasure {γ_bar : Measure E} {N : ℕ}
    (hN : IsIntMultipleMeasure N γ_bar) {y₀ : Fin N → E}
    (hy₀ : y₀ ∈ measureTypeClassFinset N γ_bar) :
    let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
    (MeasureTheory.uniformProbMeasure (id : Equiv.Perm (Fin N) → Equiv.Perm (Fin N))).map
        (fun τ : Equiv.Perm (Fin N) ↦ fun i : Fin N ↦ y₀ (τ i)) =
      uniformTypeClassMeasure N γ_bar := by
  classical
  let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
  let ι := Equiv.Perm (Fin N); let φ : ι → (Fin N → E) := fun τ i ↦ y₀ (τ i)
  let C := measureTypeClassFinset N γ_bar
  have hy₀_eq := (mem_measureTypeClassFinset_iff hN).mp hy₀
  have hφ_mem : ∀ τ : ι, φ τ ∈ C := fun τ ↦ (mem_measureTypeClassFinset_iff hN).mpr (by
    rw [← hy₀_eq]; ext A _; simp only [MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    exact Equiv.sum_comp τ fun i ↦
      ENNReal.ofReal ((Fintype.card (Fin N) : ℝ)⁻¹) * A.indicator 1 (y₀ i))
  have hfib_eq : ∀ z ∈ C, ∃ σ₀ : ι, φ σ₀ = z := fun z hz ↦ by
    have hz_eq := (mem_measureTypeClassFinset_iff hN).mp hz
    have hcnt : ∀ a : E, empCount y₀ a = empCount z a := fun a ↦ by
      have hsing := congrArg (fun m : Measure E ↦ m.real {a}) (hy₀_eq.trans hz_eq.symm)
      rw [uniformProbMeasure_singleton_real hN.pos, uniformProbMeasure_singleton_real hN.pos]
        at hsing
      exact Nat.cast_injective ((div_left_inj₀ (Nat.cast_pos.mpr hN.pos).ne').mp hsing)
    obtain ⟨σ₀, hσ₀⟩ := exists_perm_match_counts y₀ z (Finset.univ.image y₀)
    have hle0 : (Finset.univ.filter fun i ↦ y₀ i ≠ z (σ₀ i)).card = 0 := by
      refine Nat.eq_zero_of_le_zero (hσ₀.trans ?_)
      have hsum := sum_empCount_of_subset y₀
        fun i ↦ Finset.mem_image_of_mem y₀ (Finset.mem_univ i)
      simp_rw [← hcnt, min_self]; rw [hsum, Nat.sub_self]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hle0
    exact ⟨σ₀⁻¹, funext fun i ↦
      (not_not.mp (hle0 (Finset.mem_univ (σ₀⁻¹ i)))).trans (congrArg z (σ₀.apply_symm_apply i))⟩
  let F : (Fin N → E) → Finset ι := fun z ↦ Finset.univ.filter fun τ : ι ↦ φ τ = z
  have hF_card : ∀ z ∈ C, (F z).card = (F y₀).card := fun z hz ↦ by
    obtain ⟨σ₀, rfl⟩ := hfib_eq z hz
    refine Finset.card_bij (fun τ _ ↦ τ * σ₀⁻¹) (fun τ hτ ↦ ?_)
      (fun _ _ _ _ h ↦ mul_right_cancel h)
      (fun τ hτ ↦ ⟨τ * σ₀, ?_, by simp⟩) <;> rw [Finset.mem_filter] at hτ ⊢
    · exact ⟨Finset.mem_univ _, funext fun i ↦
        (congrFun hτ.2 (σ₀⁻¹ i)).trans (congrArg y₀ (σ₀.apply_symm_apply i))⟩
    · exact ⟨Finset.mem_univ _, funext fun i ↦ congrFun hτ.2 (σ₀ i)⟩
  have hFy₀_pos : 0 < (F y₀).card :=
    Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hι_card : Fintype.card ι = C.card * (F y₀).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := φ) (t := C)
      (fun τ _ ↦ hφ_mem τ), Finset.sum_congr rfl fun z hz ↦ hF_card z hz,
      Finset.sum_const, smul_eq_mul]
  ext A hA
  rw [Measure.map_apply Measurable.of_discrete hA, MeasureTheory.uniformProbMeasure_def,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass, uniformTypeClassMeasure_def,
    MeasureTheory.uniformProbMeasure_def, MeasureTheory.finiteProbMeasure_apply _ _ hA,
    Finset.sum_coe_sort C (fun z ↦ ENNReal.ofReal ((Fintype.card C : ℝ)⁻¹) * A.indicator 1 z),
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (fun τ _ ↦ hφ_mem τ)]
  have hfib_sum : (∑ z ∈ C, ∑ τ ∈ Finset.univ with φ τ = z,
      (φ ⁻¹' A).indicator (1 : ι → ℝ≥0∞) (id τ)) =
      ((F y₀).card : ℝ≥0∞) * ∑ z ∈ C, A.indicator 1 z := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hcon : ∀ τ ∈ F z, (φ ⁻¹' A).indicator (1 : ι → ℝ≥0∞) (id τ) = A.indicator 1 z :=
      fun τ hτ ↦ by simp only [Set.indicator_apply, Set.mem_preimage, id_eq, Pi.one_apply,
        (Finset.mem_filter.mp hτ).2]
    change (∑ τ ∈ F z, (φ ⁻¹' A).indicator 1 (id τ)) = _
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, hF_card z hz]
  change ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹) *
      (∑ z ∈ C, ∑ τ ∈ Finset.univ with φ τ = z, (φ ⁻¹' A).indicator 1 (id τ)) = _
  have hscalar : ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹) * ((F y₀).card : ℝ≥0∞) =
      ENNReal.ofReal ((Fintype.card C : ℝ)⁻¹) := by
    rw [hι_card, Nat.cast_mul, mul_inv, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_natCast, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hFy₀_pos.ne'), ENNReal.ofReal_one, mul_one,
      Fintype.card_coe]
  rw [hfib_sum, ← mul_assoc, hscalar]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma empWeight_sub_measurable_bound [MeasurableSingletonClass E] [DecidableEq E]
    {γ_bar : Measure E} [IsProbabilityMeasure γ_bar] {N : ℕ} (hN : 0 < N) (a : E) :
    Measurable (fun w : Fin N → E × E ↦ empWeight (fun k ↦ (w k).1) a - γ_bar.real {a}) ∧
      ∀ w : Fin N → E × E, |empWeight (fun k ↦ (w k).1) a - γ_bar.real {a}| ≤ 1 := by
  have heq : (fun w : Fin N → E × E ↦ empWeight (fun k ↦ (w k).1) a - γ_bar.real {a}) =
      fun w ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, ({a} : Set E).indicator (fun _ ↦ (1 : ℝ)) (w k).1 -
        γ_bar.real {a} := funext fun w ↦ by
    rw [empWeight_def, empCount_def, div_eq_inv_mul, Finset.card_filter]
    congr 2; simp [Set.indicator_apply]
  refine ⟨heq ▸ (((Finset.measurable_sum Finset.univ fun k _ ↦
    (measurable_const.indicator (measurableSet_singleton a)).comp
      (measurable_fst.comp (measurable_pi_apply k))).const_mul _).sub measurable_const), fun w ↦ ?_⟩
  have he0 : 0 ≤ empWeight (fun k ↦ (w k).1) a := empWeight_nonneg _ _
  have he1 : empWeight (fun k ↦ (w k).1) a ≤ 1 := by
    rw [empWeight_def, div_le_one (Nat.cast_pos.mpr hN)]
    exact_mod_cast empCount_le (fun k ↦ (w k).1) a
  have hp0 : 0 ≤ γ_bar.real {a} := measureReal_nonneg
  have hp1 : γ_bar.real {a} ≤ 1 := measureReal_le_one
  rw [abs_le]; constructor <;> linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma integrable_abs_empWeight_sub [MeasurableSingletonClass E] [DecidableEq E]
    {γ_bar : Measure E} [IsProbabilityMeasure γ_bar] {π₀ : Measure (E × E)}
    [IsProbabilityMeasure π₀] {N : ℕ} (hN : 0 < N) (a : E) :
    Integrable (fun w : Fin N → E × E ↦ |empWeight (fun k ↦ (w k).1) a - γ_bar.real {a}|)
      (Measure.pi fun _ : Fin N ↦ π₀) :=
  have ⟨hm, hb⟩ := empWeight_sub_measurable_bound (γ_bar := γ_bar) hN a
  Integrable.of_bound (continuous_abs.measurable.comp hm).aestronglyMeasurable 1
    (ae_of_all _ fun w ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hb w)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma integral_abs_empWeight_sub_le [MeasurableSingletonClass E] [DecidableEq E]
    {γ_bar : Measure E} {π₀ : Measure (E × E)} [IsProbabilityMeasure π₀]
    (hπ₀_fst : π₀.fst = γ_bar) {N : ℕ} (hN : 0 < N) (a : E) :
    ∫ w : Fin N → E × E, |empWeight (fun k ↦ (w k).1) a - γ_bar.real {a}|
      ∂(Measure.pi fun _ : Fin N ↦ π₀) ≤ (Real.sqrt N)⁻¹ := by
  let P_W := Measure.pi fun _ : Fin N ↦ π₀
  have _ : IsProbabilityMeasure γ_bar :=
    hπ₀_fst ▸ (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  let X₀ : E × E → ℝ := fun p ↦ ({a} : Set E).indicator (fun _ ↦ (1 : ℝ)) p.1 - γ_bar.real {a}
  have hX₀ : Measurable X₀ :=
    ((measurable_const.indicator (measurableSet_singleton a)).comp measurable_fst).sub
      measurable_const
  let X : Fin N → (Fin N → E × E) → ℝ := fun k w ↦ X₀ (w k)
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ hX₀.comp (measurable_pi_apply k)
  have hX_bound : ∀ k w, |X k w| ≤ 1 := fun k w ↦ by
    have h0 : 0 ≤ ({a} : Set E).indicator (fun _ ↦ (1 : ℝ)) (w k).1 :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h1 : ({a} : Set E).indicator (fun _ ↦ (1 : ℝ)) (w k).1 ≤ 1 := by
      by_cases h : (w k).1 = a <;> simp [h]
    have hp0 : 0 ≤ γ_bar.real {a} := measureReal_nonneg
    have hp1 : γ_bar.real {a} ≤ 1 := measureReal_le_one
    rw [abs_le]; constructor <;> dsimp only [X, X₀] <;> linarith
  have hX_mean : ∀ k, ∫ w, X k w ∂P_W = 0 := fun k ↦ by
    rw [integral_map_eq (measurable_pi_apply k)
      (measurePreserving_eval (fun _ : Fin N ↦ π₀) k).map_eq hX₀.aestronglyMeasurable]
    have hint1 : Integrable (fun p : E × E ↦ ({a} : Set E).indicator (fun _ ↦ (1 : ℝ)) p.1) π₀ :=
      Integrable.of_bound (((measurable_const.indicator (measurableSet_singleton a)).comp
        measurable_fst).aestronglyMeasurable) 1 (ae_of_all _ fun p ↦ by
          by_cases h : p.1 = a <;> simp [h])
    have h1 : ∫ p : E × E, ({a} : Set E).indicator (fun _ ↦ (1 : ℝ)) p.1 ∂π₀ =
        γ_bar.real {a} := by
      rw [← hπ₀_fst, Measure.fst, ← integral_map measurable_fst.aemeasurable
        (measurable_const.indicator (measurableSet_singleton a)).aestronglyMeasurable]
      exact integral_indicator_one (measurableSet_singleton a)
    rw [integral_sub hint1 (integrable_const _), h1, integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  have h_indep : iIndepFun X P_W := ProbabilityTheory.iIndepFun_pi fun _ ↦ hX₀.aemeasurable
  let g : (Fin N → E × E) → ℝ := fun w ↦ empWeight (fun k ↦ (w k).1) a - γ_bar.real {a}
  have hg_eq : ∀ w, g w = (N : ℝ)⁻¹ * ∑ k : Fin N, X k w := fun w ↦ by
    simp only [g, X, X₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub, empWeight_def, empCount_def, div_eq_inv_mul,
      Finset.card_filter]
    congr 1
    · congr 1; simp [Set.indicator_apply]
    · rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
  obtain ⟨hg_meas, hg_bound⟩ := empWeight_sub_measurable_bound (γ_bar := γ_bar) hN a
  have hg_int : Integrable (fun w ↦ |g w|) P_W := integrable_abs_empWeight_sub hN a
  have hg2_int : Integrable (fun w ↦ g w ^ 2) P_W :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun w ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]; exact hg_bound w)
  have hX_mul_int : ∀ k₁ k₂, Integrable (fun w ↦ X k₁ w * X k₂ w) P_W := fun k₁ k₂ ↦
    Integrable.of_bound ((hX_meas k₁).mul (hX_meas k₂)).aestronglyMeasurable 1
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hX_bound k₁ w) (hX_bound k₂ w) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1))
  have hsq_sum : ∫ w, (∑ k : Fin N, X k w) ^ 2 ∂P_W ≤ (N : ℝ) := by
    rw [show (fun w ↦ (∑ k : Fin N, X k w) ^ 2) =
        fun w ↦ ∑ k₁ : Fin N, ∑ k₂ : Fin N, X k₁ w * X k₂ w from
      funext fun w ↦ by rw [sq, Finset.sum_mul_sum],
      integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hX_mul_int k₁ k₂]
    calc ∑ k₁ : Fin N, ∫ w, ∑ k₂ : Fin N, X k₁ w * X k₂ w ∂P_W
        = ∑ k₁ : Fin N, ∑ k₂ : Fin N, ∫ w, X k₁ w * X k₂ w ∂P_W :=
          Finset.sum_congr rfl fun k₁ _ ↦ integral_finsetSum _ fun k₂ _ ↦ hX_mul_int k₁ k₂
      _ = ∑ k₁ : Fin N, ∫ w, X k₁ w * X k₁ w ∂P_W := by
          refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_eq_single k₁ (fun k₂ _ hne ↦ ?_)
            (fun h ↦ False.elim (h (Finset.mem_univ _)))
          rw [(h_indep.indepFun hne.symm).integral_fun_mul_eq_mul_integral
            (hX_meas k₁).aestronglyMeasurable (hX_meas k₂).aestronglyMeasurable,
            hX_mean k₁, zero_mul]
      _ ≤ ∑ _k₁ : Fin N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k₁ _ ↦ ?_
          calc ∫ w, X k₁ w * X k₁ w ∂P_W ≤ ∫ _w, (1 : ℝ) ∂P_W :=
                integral_mono (hX_mul_int k₁ k₁) (integrable_const _) fun w ↦ by
                  have hb := abs_le.mp (hX_bound k₁ w); nlinarith
            _ = 1 := by simp
      _ = (N : ℝ) := by simp
  have hg2_le : ∫ w, g w ^ 2 ∂P_W ≤ (N : ℝ)⁻¹ := by
    rw [show (fun w ↦ g w ^ 2) = fun w ↦ (N : ℝ)⁻¹ ^ 2 * (∑ k : Fin N, X k w) ^ 2 from
      funext fun w ↦ by rw [hg_eq, mul_pow], integral_const_mul]
    calc (N : ℝ)⁻¹ ^ 2 * ∫ w, (∑ k : Fin N, X k w) ^ 2 ∂P_W
        ≤ (N : ℝ)⁻¹ ^ 2 * (N : ℝ) := mul_le_mul_of_nonneg_left hsq_sum (sq_nonneg _)
      _ = (N : ℝ)⁻¹ := by have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; field_simp [hN0]
  have hg_L2 : MemLp (fun w ↦ |g w|) 2 P_W :=
    (memLp_two_iff_integrable_sq_norm
      (continuous_abs.measurable.comp hg_meas).aestronglyMeasurable).2
      (hg2_int.congr (ae_of_all _ fun w ↦ by simp [g]))
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hg_L2 (memLp_const (1 : ℝ))
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul, sq_abs] at hcs
  have hr_nonneg : 0 ≤ ∫ w, |g w| ∂P_W := integral_nonneg fun _ ↦ abs_nonneg _
  calc ∫ w, |g w| ∂P_W = Real.sqrt ((∫ w, |g w| ∂P_W) ^ 2) := (Real.sqrt_sq hr_nonneg).symm
    _ ≤ Real.sqrt ((N : ℝ)⁻¹) := Real.sqrt_le_sqrt (hcs.trans hg2_le)
    _ = (Real.sqrt N)⁻¹ := Real.sqrt_inv N

private lemma measurable_eval_perm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {N : ℕ} (F : Equiv.Perm (Fin N) → α → β) (hF : ∀ τ, Measurable (F τ)) :
    let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
    Measurable (fun p : α × Equiv.Perm (Fin N) ↦ F p.2 p.1) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
  refine fun s hs ↦ ?_
  have hpre : (fun p : α × Equiv.Perm (Fin N) ↦ F p.2 p.1) ⁻¹' s =
      ⋃ τ : Equiv.Perm (Fin N), (F τ ⁻¹' s) ×ˢ {τ} := by ext ⟨w, τ⟩; simp [Set.mem_iUnion]
  rw [hpre]; exact MeasurableSet.iUnion fun τ ↦ (hF τ hs).prod (MeasurableSet.singleton τ)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma exists_measurable_perm_match_counts [MeasurableSingletonClass E] [DecidableEq E]
    {N : ℕ} (y₀ : Fin N → E) (S : Finset E) (hy₀_S : ∀ i : Fin N, y₀ i ∈ S) :
    let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
    ∃ σ₀ : (Fin N → E) → Equiv.Perm (Fin N), Measurable σ₀ ∧
      ∀ x : Fin N → E, (Finset.univ.filter fun i : Fin N ↦ y₀ i ≠ x (σ₀ x i)).card ≤
        N - ∑ a ∈ S, min (empCount y₀ a) (empCount x a) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
  let _ : MeasurableSpace (S → Finset (Fin N)) := ⊤
  let ι := Equiv.Perm (Fin N)
  let B : (Fin N → E) → S → Finset (Fin N) := fun x a ↦ Finset.univ.filter fun i ↦ x i = a.1
  have hB_meas : Measurable B := by
    let ind : (Fin N → E) → (Fin N → S → Bool) := fun x i a ↦ if x i = a.1 then true else false
    have hind : Measurable ind := Measurable.of_eval fun i ↦ Measurable.of_eval fun a : S ↦
      Measurable.ite (p := fun x : Fin N → E ↦ x i ∈ ({a.1} : Set E))
        ((measurable_pi_apply i) (measurableSet_singleton a.1)) measurable_const measurable_const
    let B' : (Fin N → S → Bool) → S → Finset (Fin N) :=
      fun p a ↦ Finset.univ.filter fun i ↦ p i a = true
    rw [show B = B' ∘ ind from funext fun x ↦ funext fun a ↦ by ext i; simp [B, B', ind]]
    exact Measurable.of_discrete.comp hind
  let hgood (F : S → Finset (Fin N)) (τ : ι) : Prop :=
    (Finset.univ.filter fun i : Fin N ↦ τ i ∉ F ⟨y₀ i, hy₀_S i⟩).card ≤
      N - ∑ a : S, min (empCount y₀ a.1) (F a).card
  let sel : (S → Finset (Fin N)) → ι := fun F ↦
    if h : ∃ τ : ι, hgood F τ then Classical.choose h else 1
  refine ⟨sel ∘ B, Measurable.of_discrete.comp hB_meas, fun x ↦ ?_⟩
  obtain ⟨τ₀, hτ₀⟩ := exists_perm_match_counts y₀ x S
  have hsum_eq : ∑ a : S, min (empCount y₀ a.1) (B x a).card =
      ∑ a ∈ S, min (empCount y₀ a) (empCount x a) := by
    simp only [B, empCount_def]
    exact Finset.sum_coe_sort S fun a ↦
      min (Finset.univ.filter fun i ↦ y₀ i = a).card (Finset.univ.filter fun i ↦ x i = a).card
  have hfilt_eq : ∀ τ : ι, (Finset.univ.filter fun i : Fin N ↦ τ i ∉ B x ⟨y₀ i, hy₀_S i⟩) =
      Finset.univ.filter fun i : Fin N ↦ y₀ i ≠ x (τ i) := fun τ ↦ by ext i; simp [B, eq_comm]
  have hex : ∃ τ : ι, hgood (B x) τ :=
    ⟨τ₀, by dsimp only [hgood]; rw [hfilt_eq, hsum_eq]; exact hτ₀⟩
  have hspec := Classical.choose_spec hex
  have hsel : sel (B x) = Classical.choose hex := dite_eq_left_of_eq_true (eq_true hex)
  dsimp only [Function.comp_apply, hgood] at hspec ⊢
  rw [← hfilt_eq (sel (B x)), ← hsum_eq, hsel]; exact hspec

private lemma map_mul_left_unifPerm {N : ℕ} (σ₀ : Equiv.Perm (Fin N)) :
    let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
    (MeasureTheory.uniformProbMeasure (id : Equiv.Perm (Fin N) → Equiv.Perm (Fin N))).map
        (fun τ ↦ σ₀ * τ) =
      MeasureTheory.uniformProbMeasure (id : Equiv.Perm (Fin N) → Equiv.Perm (Fin N)) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
  ext S_ι hS_ι
  rw [Measure.map_apply Measurable.of_discrete hS_ι, MeasureTheory.uniformProbMeasure_def,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
  exact Equiv.sum_comp (Equiv.mulLeft σ₀) fun τ ↦
    ENNReal.ofReal ((Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹) * S_ι.indicator 1 τ

/-- **`[Lemma 3]{liu2025simple}` Empirical sequence coupling**: for any rational `γ_bar` and
coupling `π₀` of `γ_bar` and `γ` with `∫ dist² ∂π₀ ≤ ε²`, for sufficiently large `N` with
`IsIntMultipleMeasure N γ_bar` there exists a coupling `ρ_N` of `uniformTypeClassMeasure N γ_bar`
and `γ^{\otimes N}` with normalized expected squared distance `≤ ε² + δ`. -/
theorem exists_eventually_isCoupling_uniformTypeClassMeasure_pi
    {γ γ_bar : Measure E} [IsProbabilityMeasure γ]
    (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ) (hγ_bar : IsRationalMeasure γ_bar)
    {π₀ : Measure (E × E)} (hπ₀ : TauCeti.IsCoupling π₀ γ_bar γ)
    {ε : ℝ} (hε : 0 ≤ ε) (hdist : ∫ p : E × E, dist p.1 p.2 ^ 2 ∂π₀ ≤ ε ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      IsIntMultipleMeasure N γ_bar →
        ∃ ρ_N : Measure ((Fin N → E) × (Fin N → E)),
          TauCeti.IsCoupling ρ_N (uniformTypeClassMeasure N γ_bar)
            (Measure.pi fun _ : Fin N ↦ γ) ∧
          Integrable (fun q : (Fin N → E) × (Fin N → E) ↦
            (N : ℝ)⁻¹ * ∑ i : Fin N, dist (q.1 i) (q.2 i) ^ 2) ρ_N ∧
          (∫ q : (Fin N → E) × (Fin N → E),
            (N : ℝ)⁻¹ * ∑ i : Fin N, dist (q.1 i) (q.2 i) ^ 2 ∂ρ_N) ≤ ε ^ 2 + δ := by
  classical
  have _ := hγ_bar.isProbabilityMeasure; have _ := hπ₀.isProbabilityMeasure
  obtain ⟨N₀, hN₀⟩ := isRationalMeasure_iff.mp hγ_bar
  let S : Finset E := hN₀.finite_atoms.toFinset
  have hS_compl : γ_bar (S : Set E)ᶜ = 0 :=
    hN₀.compl_eq_zero_of_atoms_subset fun z hz ↦ hN₀.finite_atoms.mem_toFinset.mpr hz
  have hS_ne : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hS_compl
  let D_S : ℝ := S.sup' hS_ne fun a ↦ S.sup' hS_ne fun b ↦ dist a b ^ 2
  have hD_le : ∀ a ∈ S, ∀ b ∈ S, dist a b ^ 2 ≤ D_S := fun a ha b hb ↦
    (Finset.le_sup' (fun b ↦ dist a b ^ 2) hb).trans
      (Finset.le_sup' (fun a ↦ S.sup' hS_ne fun b ↦ dist a b ^ 2) ha)
  have hD_nonneg : 0 ≤ D_S := by
    obtain ⟨a₀, ha₀⟩ := hS_ne; exact (sq_nonneg _).trans (hD_le a₀ ha₀ a₀ ha₀)
  let η : ℝ := max 1 (2 * ε ^ 2 / δ)
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hη_eps : (1 + η⁻¹) * ε ^ 2 ≤ ε ^ 2 + δ / 2 := by
    rw [add_mul, one_mul, add_le_add_iff_left]
    by_cases hε0 : ε = 0
    · rw [hε0, zero_pow two_ne_zero, mul_zero]; positivity
    · have hε2 : 0 < ε ^ 2 := sq_pos_of_pos (lt_of_le_of_ne hε (Ne.symm hε0))
      calc η⁻¹ * ε ^ 2 ≤ (2 * ε ^ 2 / δ)⁻¹ * ε ^ 2 :=
            mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (le_max_right 1 _)) hε2.le
        _ = δ / 2 := by field_simp [hε2.ne', hδ.ne']
  rw [Filter.eventually_atTop]
  refine ⟨Nat.ceil ((2 * (1 + η) * D_S * (S.card : ℝ) / δ) ^ 2) + 1, fun N hN_ge hN ↦ ?_⟩
  have hN_pos : 0 < N := hN.pos
  obtain ⟨y₀, hy₀⟩ := measureTypeClassFinset_nonempty hN
  have hy₀_eq : MeasureTheory.uniformProbMeasure y₀ = γ_bar :=
    (mem_measureTypeClassFinset_iff hN).mp hy₀
  have hy₀_S : ∀ i : Fin N, y₀ i ∈ S := fun i ↦ by
    by_contra hnot
    have hm0 : γ_bar {y₀ i} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hnot) hS_compl
    have hs := uniformProbMeasure_singleton_real hN_pos y₀ (y₀ i)
    rw [hy₀_eq, measureReal_def, hm0, ENNReal.toReal_zero] at hs
    have hcnt : 0 < empCount y₀ (y₀ i) := by
      rw [empCount_def]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    have hpos : (0 : ℝ) < (empCount y₀ (y₀ i) : ℝ) / (N : ℝ) := by positivity
    linarith
  let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
  let ι := Equiv.Perm (Fin N)
  let P_W : Measure (Fin N → E × E) := Measure.pi fun _ : Fin N ↦ π₀
  let unifP : Measure ι := MeasureTheory.uniformProbMeasure (id : ι → ι)
  have _ : IsProbabilityMeasure unifP :=
    MeasureTheory.isProbabilityMeasure_uniformProbMeasure (id : ι → ι)
  let P_N : Measure ((Fin N → E × E) × ι) := P_W.prod unifP
  let u : (Fin N → E × E) → (Fin N → E) := fun w i ↦ (w i).1
  let y : (Fin N → E × E) → (Fin N → E) := fun w i ↦ (w i).2
  obtain ⟨σ₀, hσ₀_meas, hσ₀_bound⟩ := exists_measurable_perm_match_counts y₀ S hy₀_S
  let σ : (Fin N → E × E) → ι := σ₀ ∘ u
  have hu_meas : Measurable u :=
    Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hy_meas : Measurable y :=
    Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hσ_meas : Measurable σ := hσ₀_meas.comp hu_meas
  let Φ : (Fin N → E × E) × ι → (Fin N → E) × (Fin N → E) :=
    fun p ↦ (fun i ↦ y₀ (((σ p.1).symm * p.2) i), fun i ↦ (p.1 (p.2 i)).2)
  have hΦ_meas : Measurable Φ := Measurable.prodMk
    ((Measurable.of_discrete (f := fun π : ι ↦ fun i : Fin N ↦ y₀ (π i))).comp
      (Measurable.comp (Measurable.of_discrete (f := fun q : ι × ι ↦ q.1.symm * q.2))
        ((hσ_meas.comp measurable_fst).prodMk measurable_snd)))
    (measurable_eval_perm (fun τ (w : Fin N → E × E) (i : Fin N) ↦ (w (τ i)).2)
      (fun τ ↦ Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply (τ i))))
  let ρ_N : Measure ((Fin N → E) × (Fin N → E)) := P_N.map Φ
  have hρ_fst : ρ_N.fst = uniformTypeClassMeasure N γ_bar := by
    ext A hA
    rw [Measure.fst_apply hA, Measure.map_apply hΦ_meas (measurable_fst hA),
      Measure.prod_apply (hΦ_meas (measurable_fst hA))]
    have hlin : ∀ w : Fin N → E × E,
        unifP (Prod.mk w ⁻¹' (Φ ⁻¹' (Prod.fst ⁻¹' A))) =
          uniformTypeClassMeasure N γ_bar A := fun w ↦ by
      rw [← map_perm_eq_uniformTypeClassMeasure hN hy₀,
        Measure.map_apply Measurable.of_discrete hA, ← map_mul_left_unifPerm (σ w).symm,
        Measure.map_apply Measurable.of_discrete (Measurable.of_discrete hA)]
      rfl
    simp_rw [hlin, lintegral_const, measure_univ, mul_one]
  have hρ_snd : ρ_N.snd = Measure.pi fun _ : Fin N ↦ γ := by
    ext B_set hB_set
    rw [Measure.snd_apply hB_set, Measure.map_apply hΦ_meas (measurable_snd hB_set),
      Measure.prod_apply_symm (hΦ_meas (measurable_snd hB_set))]
    have hpi_y : P_W.map y = Measure.pi fun _ : Fin N ↦ γ := by
      have hmap := Measure.pi_map_pi (μ := fun _ : Fin N ↦ π₀) (f := fun _ ↦ (Prod.snd : E × E → E))
        (fun _ ↦ measurable_snd.aemeasurable)
      change P_W.map y = Measure.pi fun _ : Fin N ↦ π₀.snd at hmap
      rwa [hπ₀.snd_eq] at hmap
    have hlin : ∀ τ : ι, P_W ((fun w ↦ (w, τ)) ⁻¹' (Φ ⁻¹' (Prod.snd ⁻¹' B_set))) =
        (Measure.pi fun _ : Fin N ↦ γ) B_set := fun τ ↦ by
      have h_yt : Measurable (fun w : Fin N → E × E ↦ fun i : Fin N ↦ (w (τ i)).2) :=
        Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply (τ i))
      have hcomp : P_W.map (fun w ↦ fun i : Fin N ↦ (w (τ i)).2) =
          Measure.pi fun _ : Fin N ↦ γ := by
        rw [show (fun w : Fin N → E × E ↦ fun i : Fin N ↦ (w (τ i)).2) =
            (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ E) τ).symm ∘ y from rfl,
          ← Measure.map_map (MeasurableEquiv.piCongrLeft _ τ).symm.measurable hy_meas,
          hpi_y, (measurePreserving_piCongrLeft (fun _ : Fin N ↦ γ) τ).symm.map_eq]
      rw [← hcomp, Measure.map_apply h_yt hB_set]; rfl
    simp_rw [hlin]; rw [lintegral_const, measure_univ, mul_one]
  have hρ_coupl : TauCeti.IsCoupling ρ_N (uniformTypeClassMeasure N γ_bar)
      (Measure.pi fun _ : Fin N ↦ γ) := ⟨hρ_fst, hρ_snd⟩
  have hdist_int : Integrable (fun q : (Fin N → E) × (Fin N → E) ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, dist (q.1 i) (q.2 i) ^ 2) ρ_N := by
    refine (integrable_finsetSum _ fun i _ ↦ ?_).const_mul _
    have h1 : Integrable (fun q : (Fin N → E) × (Fin N → E) ↦ ‖q.1 i‖ ^ 2) ρ_N := by
      have hi : Integrable (fun x : Fin N → E ↦ ‖x i‖ ^ 2) (uniformTypeClassMeasure N γ_bar) := by
        rw [uniformTypeClassMeasure_def, MeasureTheory.uniformProbMeasure_def]
        exact MeasureTheory.integrable_finiteProbMeasure _ _ _
      exact hρ_coupl.integrable_comp_fst hi
    have h2 : Integrable (fun q : (Fin N → E) × (Fin N → E) ↦ ‖q.2 i‖ ^ 2) ρ_N := by
      have hi : Integrable (fun z : Fin N → E ↦ ‖z i‖ ^ 2) (Measure.pi fun _ : Fin N ↦ γ) :=
        integrable_comp_of_map_eq (measurable_pi_apply i)
          (measurePreserving_eval (fun _ : Fin N ↦ γ) i).map_eq hγ
      exact hρ_coupl.integrable_comp_snd hi
    refine ((h1.const_mul 2).add (h2.const_mul 2)).mono' ((((continuous_apply i).comp
      continuous_fst).dist ((continuous_apply i).comp continuous_snd)).pow 2).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _), dist_eq_norm]
    have hle : ‖q.1 i - q.2 i‖ ^ 2 ≤ (‖q.1 i‖ + ‖q.2 i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    linarith [sq_nonneg (‖q.1 i‖ - ‖q.2 i‖)]
  refine ⟨ρ_N, hρ_coupl, hdist_int, ?_⟩
  have hm_main : Measurable (fun w ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, dist (y₀ j) (y w (σ w j)) ^ 2) :=
    (measurable_eval_perm (fun τ (w : Fin N → E × E) ↦
        (N : ℝ)⁻¹ * ∑ j : Fin N, dist (y₀ j) (y w (τ j)) ^ 2)
      (fun τ ↦ (Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_const.dist (measurable_snd.comp (measurable_pi_apply (τ j)))).pow_const
          2)).const_mul _)).comp (measurable_id.prodMk hσ_meas)
  have hint_comp : ∫ q : (Fin N → E) × (Fin N → E),
      (N : ℝ)⁻¹ * ∑ i : Fin N, dist (q.1 i) (q.2 i) ^ 2 ∂ρ_N =
      ∫ w : Fin N → E × E, (N : ℝ)⁻¹ * ∑ j : Fin N, dist (y₀ j) (y w (σ w j)) ^ 2 ∂P_W := by
    rw [integral_map hΦ_meas.aemeasurable hdist_int.aestronglyMeasurable]
    have hreidx : ∀ p : (Fin N → E × E) × ι,
        (N : ℝ)⁻¹ * ∑ i : Fin N, dist ((Φ p).1 i) ((Φ p).2 i) ^ 2 =
          (N : ℝ)⁻¹ * ∑ j : Fin N, dist (y₀ j) (y p.1 (σ p.1 j)) ^ 2 := fun ⟨w, τ⟩ ↦ by
      dsimp only [Φ, y]; congr 1
      calc ∑ i : Fin N, dist (y₀ (((σ w).symm * τ) i)) ((w (τ i)).2) ^ 2
          = ∑ k : Fin N, dist (y₀ ((σ w).symm k)) ((w k).2) ^ 2 :=
            Equiv.sum_comp τ fun k ↦ dist (y₀ ((σ w).symm k)) ((w k).2) ^ 2
        _ = ∑ j : Fin N, dist (y₀ ((σ w).symm (σ w j))) ((w (σ w j)).2) ^ 2 :=
            (Equiv.sum_comp (σ w) fun k ↦ dist (y₀ ((σ w).symm k)) ((w k).2) ^ 2).symm
        _ = ∑ j : Fin N, dist (y₀ j) ((w (σ w j)).2) ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [(σ w).symm_apply_apply]
    simp_rw [hreidx]
    rw [← (Measure.fst_prod : P_N.fst = P_W), Measure.fst,
      ← integral_map measurable_fst.aemeasurable hm_main.aestronglyMeasurable]
  rw [hint_comp]
  let f₁ : (Fin N → E × E) → ℝ := fun w ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, dist (y₀ j) (u w (σ w j)) ^ 2
  let f₂ : (Fin N → E × E) → ℝ := fun w ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, dist (w k).1 (w k).2 ^ 2
  let g₁ : (Fin N → E × E) → ℝ := fun w ↦ D_S * ∑ a ∈ S, |empWeight (u w) a - γ_bar.real {a}|
  have hf₁_meas : Measurable f₁ :=
    (measurable_eval_perm (fun τ (w : Fin N → E × E) ↦
        (N : ℝ)⁻¹ * ∑ j : Fin N, dist (y₀ j) (u w (τ j)) ^ 2)
      (fun τ ↦ (Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_const.dist (measurable_fst.comp (measurable_pi_apply (τ j)))).pow_const
          2)).const_mul _)).comp (measurable_id.prodMk hσ_meas)
  have hPW_S : ∀ᵐ w ∂P_W, ∀ k : Fin N, (w k).1 ∈ S := ae_all_iff.mpr fun k ↦ by
    have hm_k : Measurable (fun w : Fin N → E × E ↦ (w k).1) :=
      measurable_fst.comp (measurable_pi_apply k)
    have hm : P_W.map (fun w : Fin N → E × E ↦ (w k).1) = γ_bar := by
      rw [show (fun w : Fin N → E × E ↦ (w k).1) = Prod.fst ∘ Function.eval k from rfl,
        ← Measure.map_map measurable_fst (measurable_pi_apply k),
        (measurePreserving_eval (fun _ : Fin N ↦ π₀) k).map_eq, ← Measure.fst, hπ₀.fst_eq]
    have hsc := hS_compl
    rw [← hm, Measure.map_apply hm_k S.measurableSet.compl] at hsc
    rw [ae_iff]; exact hsc
  have hf₁_ae_le : ∀ᵐ w ∂P_W, f₁ w ≤ g₁ w := by
    filter_upwards [hPW_S] with w hwS
    have hsum_σ : ∑ j : Fin N, dist (y₀ j) (u w (σ w j)) ^ 2 ≤
        D_S * ∑ a ∈ S, |(empCount (u w) a : ℝ) - (empCount y₀ a : ℝ)| := by
      calc ∑ j : Fin N, dist (y₀ j) (u w (σ w j)) ^ 2
          ≤ ∑ j : Fin N, (if y₀ j ≠ u w (σ w j) then D_S else (0 : ℝ)) :=
            Finset.sum_le_sum fun j _ ↦ by
              by_cases heq : y₀ j = u w (σ w j)
              · simp [heq]
              · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte]
                exact hD_le (y₀ j) (hy₀_S j) (u w (σ w j)) (hwS (σ w j))
        _ = D_S * ((Finset.univ.filter fun j : Fin N ↦ y₀ j ≠ u w (σ w j)).card : ℝ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ D_S * ((N - ∑ a ∈ S, min (empCount y₀ a) (empCount (u w) a) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hσ₀_bound (u w))) hD_nonneg
        _ = D_S * ∑ a ∈ S, ((empCount y₀ a - min (empCount y₀ a) (empCount (u w) a) : ℕ) : ℝ) := by
            congr 1
            have hN_sum := sum_empCount_of_subset y₀ hy₀_S
            have hN_cast : (N : ℝ) = ∑ a ∈ S, (empCount y₀ a : ℝ) := by exact_mod_cast hN_sum.symm
            rw [Nat.cast_sub ((Finset.sum_le_sum fun _ _ ↦ min_le_left _ _).trans hN_sum.le),
              hN_cast, Nat.cast_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun a _ ↦ by rw [Nat.cast_sub (min_le_left _ _)]
        _ ≤ D_S * ∑ a ∈ S, |(empCount (u w) a : ℝ) - (empCount y₀ a : ℝ)| := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) hD_nonneg
            rw [Nat.cast_sub (min_le_left _ _), Nat.cast_min]
            rcases le_or_gt (empCount y₀ a) (empCount (u w) a) with h | h
            · have h' : (empCount y₀ a : ℝ) ≤ (empCount (u w) a : ℝ) := Nat.cast_le.mpr h
              rw [min_eq_left h', sub_self]; exact abs_nonneg _
            · have h' : (empCount (u w) a : ℝ) < (empCount y₀ a : ℝ) := Nat.cast_lt.mpr h
              rw [min_eq_right h'.le, abs_of_neg (sub_neg.mpr h')]; linarith
    refine (mul_le_mul_of_nonneg_left hsum_σ (by positivity)).trans_eq ?_
    rw [mul_left_comm, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hy₀_a : γ_bar.real {a} = (empCount y₀ a : ℝ) / (N : ℝ) := by
      rw [← hy₀_eq, uniformProbMeasure_singleton_real hN_pos]
    rw [hy₀_a, empWeight_def, ← sub_div, abs_div, Nat.abs_cast, div_eq_inv_mul]
  have hf₁_int : Integrable f₁ P_W :=
    Integrable.of_bound hf₁_meas.aestronglyMeasurable D_S (by
      filter_upwards [hPW_S] with w hwS
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      calc f₁ w ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, D_S :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
              hD_le (y₀ j) (hy₀_S j) (u w (σ w j)) (hwS (σ w j))) (by positivity)
        _ = D_S := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN_pos.ne'), one_mul])
  have hint_π₀ := integrable_dist_sq_of_isCoupling hπ₀ (hN.integrable _) hγ
  have hf₂_int : Integrable f₂ P_W := (integrable_finsetSum _ fun k _ ↦
    integrable_comp_of_map_eq (measurable_pi_apply k)
      (measurePreserving_eval (fun _ : Fin N ↦ π₀) k).map_eq hint_π₀).const_mul _
  have hg₁_int : Integrable g₁ P_W :=
    (integrable_finsetSum _ fun a _ ↦ integrable_abs_empWeight_sub hN_pos a).const_mul _
  have hpoint : ∀ w, (N : ℝ)⁻¹ * ∑ j : Fin N, dist (y₀ j) (y w (σ w j)) ^ 2 ≤
      (1 + η) * f₁ w + (1 + η⁻¹) * f₂ w := fun w ↦ by
    have hquad : ∀ a b : ℝ, (a + b) ^ 2 ≤ (1 + η) * a ^ 2 + (1 + η⁻¹) * b ^ 2 := fun a b ↦ by
      have hdiv : 0 ≤ (η * a - b) ^ 2 / η := div_nonneg (sq_nonneg _) hη_pos.le
      rw [show (η * a - b) ^ 2 / η = η * a ^ 2 - 2 * a * b + η⁻¹ * b ^ 2 by
        field_simp [hη_pos.ne']; ring] at hdiv
      linarith [show (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 by ring]
    calc (N : ℝ)⁻¹ * ∑ j : Fin N, dist (y₀ j) (y w (σ w j)) ^ 2
        ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ((1 + η) * dist (y₀ j) (u w (σ w j)) ^ 2 +
            (1 + η⁻¹) * dist (w (σ w j)).1 (w (σ w j)).2 ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            (pow_le_pow_left₀ dist_nonneg
              (dist_triangle (y₀ j) (u w (σ w j)) (y w (σ w j))) 2).trans (hquad _ _))
            (by positivity)
      _ = (1 + η) * f₁ w + (1 + η⁻¹) * f₂ w := by
          simp only [f₁, f₂, Finset.sum_add_distrib, ← Finset.mul_sum,
            Equiv.sum_comp (σ w) fun k ↦ dist (w k).1 (w k).2 ^ 2]; ring
  have hf₁_le_int : ∫ w, f₁ w ∂P_W ≤ D_S * (S.card : ℝ) * (Real.sqrt N)⁻¹ := by
    calc ∫ w, f₁ w ∂P_W ≤ ∫ w, g₁ w ∂P_W := integral_mono_ae hf₁_int hg₁_int hf₁_ae_le
      _ = D_S * ∑ a ∈ S, ∫ w, |empWeight (u w) a - γ_bar.real {a}| ∂P_W := by
          dsimp only [g₁]
          rw [integral_const_mul,
            integral_finsetSum _ fun a _ ↦ integrable_abs_empWeight_sub hN_pos a]
      _ ≤ D_S * ∑ _a ∈ S, (Real.sqrt N)⁻¹ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦
          integral_abs_empWeight_sub_le hπ₀.fst_eq hN_pos a) hD_nonneg
      _ = D_S * (S.card : ℝ) * (Real.sqrt N)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hf₂_le_int : ∫ w, f₂ w ∂P_W ≤ ε ^ 2 := by
    dsimp only [f₂]
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
      integrable_comp_of_map_eq (measurable_pi_apply k)
        (measurePreserving_eval (fun _ : Fin N ↦ π₀) k).map_eq hint_π₀]
    have hterm : ∀ k : Fin N, ∫ w, dist (w k).1 (w k).2 ^ 2 ∂P_W =
        ∫ p : E × E, dist p.1 p.2 ^ 2 ∂π₀ := fun k ↦
      integral_map_eq (measurable_pi_apply k)
        (measurePreserving_eval (fun _ : Fin N ↦ π₀) k).map_eq hint_π₀.aestronglyMeasurable
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN_pos.ne'), one_mul]
    exact hdist
  have hsqrt_N : (1 + η) * (D_S * (S.card : ℝ) * (Real.sqrt N)⁻¹) ≤ δ / 2 := by
    have hsqrt_ge : 2 * (1 + η) * D_S * (S.card : ℝ) / δ ≤ Real.sqrt N := by
      have hnn : 0 ≤ 2 * (1 + η) * D_S * (S.card : ℝ) / δ := by positivity
      calc 2 * (1 + η) * D_S * (S.card : ℝ) / δ
          = Real.sqrt ((2 * (1 + η) * D_S * (S.card : ℝ) / δ) ^ 2) := (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt N := Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega)))
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN_pos)
    rw [← mul_assoc, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hsqrt_pos]
    linarith [(div_le_iff₀ hδ).mp hsqrt_ge]
  have hint_main : Integrable (fun w ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, dist (y₀ j) (y w (σ w j)) ^ 2)
      P_W :=
    ((hf₁_int.const_mul (1 + η)).add (hf₂_int.const_mul (1 + η⁻¹))).mono'
      hm_main.aestronglyMeasurable (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        exact hpoint w)
  calc ∫ w, (N : ℝ)⁻¹ * ∑ j : Fin N, dist (y₀ j) (y w (σ w j)) ^ 2 ∂P_W
      ≤ ∫ w, ((1 + η) * f₁ w + (1 + η⁻¹) * f₂ w) ∂P_W :=
        integral_mono hint_main ((hf₁_int.const_mul (1 + η)).add (hf₂_int.const_mul (1 + η⁻¹)))
          hpoint
    _ = (1 + η) * (∫ w, f₁ w ∂P_W) + (1 + η⁻¹) * (∫ w, f₂ w ∂P_W) := by
        rw [integral_add (hf₁_int.const_mul _) (hf₂_int.const_mul _),
          integral_const_mul (1 + η) f₁, integral_const_mul (1 + η⁻¹) f₂]
    _ ≤ (1 + η) * (D_S * (S.card : ℝ) * (Real.sqrt N)⁻¹) + (1 + η⁻¹) * ε ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hf₁_le_int (by positivity))
          (mul_le_mul_of_nonneg_left hf₂_le_int (by positivity))
    _ ≤ δ / 2 + (ε ^ 2 + δ / 2) := add_le_add hsqrt_N hη_eps
    _ = ε ^ 2 + δ := by ring

end EmpiricalSequenceCoupling

end Papers.arxiv_2604_14061

end
