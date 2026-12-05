module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "On the
   integro-differential equation arising in the ruin problem for annuity payment models",
   arXiv:2601.01447v1, https://arxiv.org/abs/2601.01447v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01447.ReserveModel
public import Papers.arxiv_2601_01447.SurvivalCandidate
public import TauCeti.Probability.Process.HittingTime

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Process.StochasticInterval

/-!
# Shifted Jump-Free Reserve Diffusion and Exit Time

Formalization of the continuous jump-free capital reserve diffusion starting from an arbitrary
post-jump epoch $(s_0, x_0)$, its continuous Itô SDE realization, and its first passage time
$\tau^{s_0, x_0}$ into $(-\infty, 0]$ (Section 3, Lemma 4, lines 366–371) for Platon Promyslov's
*"On the integro-differential equation arising in the ruin problem for annuity payment models"*
(`arXiv:2601.01447`).

## Main declarations

* `Papers.«arxiv-2601.01447».shiftedReserveHat`: jump-free reserve process $Y^{s_0, x_0}_r$
  starting from $x_0$ at time $s_0 \ge 0$.
* `Papers.«arxiv-2601.01447».shiftedReserveHat_isItoProcess`: continuous Itô SDE realization of
  $Y^{s_0, x_0}$.
* `Papers.«arxiv-2601.01447».stoppedDiffRuinTime`: first passage time $\tau^{s_0, x_0}$ of
  $Y^{s_0, x_0}$ into $(-\infty, 0]$ after time $s_0$.
* `Papers.«arxiv-2601.01447».survivalCandidate_stoppedProcess_eq_ite`: indicator representation of
  $G(Y^{s_0, x_0}_{r \wedge \tau^{s_0, x_0}})$ using $G(0) = 0$.

## Source correspondence

* Section 3 (Lemma 4, lines 366–371): `shiftedReserveHat`, `shiftedReserveHat_isItoProcess`,
  `stoppedDiffRuinTime`, `survivalCandidate_stoppedProcess_eq_ite`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_01447

/-! ### 1. Shifted Jump-Free Reserve Process $Y^{s_0, x_0}$ -/

section ShiftedDiff
variable {Ω : Type*}

/-- Jump-free capital reserve process $Y^{s_0, x_0}_r$ starting at time $s_0 \ge 0$ with
capital $x_0$, frozen at $x_0$ for $r \le s_0$. -/
def shiftedReserveHat (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (s₀ : ℝ≥0) (x₀ : ℝ)
    (r : ℝ≥0) (ω : Ω) : ℝ :=
  if r ≤ s₀ then x₀
  else (discountBase p W r ω / discountBase p W s₀ ω) *
    (x₀ - p.c * ∫ v in Ioc s₀ r, (discountBase p W v ω / discountBase p W s₀ ω)⁻¹ ∂nnvolume)

theorem shiftedReserveHat_of_le (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) {s₀ r : ℝ≥0}
    (x₀ : ℝ) (hrs : r ≤ s₀) (ω : Ω) :
    shiftedReserveHat p W s₀ x₀ r ω = x₀ := by
  simp [shiftedReserveHat, hrs]

theorem shiftedReserveHat_of_ge (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) {s₀ r : ℝ≥0}
    (x₀ : ℝ) (hsr : s₀ ≤ r) (ω : Ω) :
    shiftedReserveHat p W s₀ x₀ r ω =
      (discountBase p W r ω / discountBase p W s₀ ω) *
        (x₀ - p.c * ∫ v in Ioc s₀ r,
          (discountBase p W v ω / discountBase p W s₀ ω)⁻¹ ∂nnvolume) := by
  rcases eq_or_lt_of_le hsr with rfl | hgt
  · simp [shiftedReserveHat]
  · simp [shiftedReserveHat, not_le.mpr hgt]

theorem shiftedReserveHat_zero_left (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (u : ℝ)
    (r : ℝ≥0) {ω : Ω} (h0 : W 0 ω = 0) :
    shiftedReserveHat p W 0 u r ω = reserveHat p W u r ω := by
  rw [shiftedReserveHat_of_ge p W u zero_le ω, reserveHat_apply, discountBase_zero p h0]
  simp

theorem continuous_shiftedReserveHat (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ} (s₀ : ℝ≥0) (x₀ : ℝ)
    {ω : Ω} (hW : Continuous (fun t ↦ W t ω)) :
    Continuous (fun r ↦ shiftedReserveHat p W s₀ x₀ r ω) := by
  let Zs₀ : ℝ := discountBase p W s₀ ω
  have hZs₀_ne : Zs₀ ≠ 0 := discountBase_ne_zero p W s₀ ω
  have h1 : ContinuousOn (fun r ↦ shiftedReserveHat p W s₀ x₀ r ω) (Iic s₀) :=
    continuousOn_const.congr fun r hr ↦ shiftedReserveHat_of_le p W x₀ hr ω
  have h2 : ContinuousOn (fun r ↦ shiftedReserveHat p W s₀ x₀ r ω) (Ici s₀) := by
    let g : ℝ≥0 → ℝ := fun v ↦ if s₀ < v then (discountBase p W v ω)⁻¹ else 0
    have hg_int : ∀ T : ℝ≥0, IntegrableOn g (Ioc 0 T) nnvolume := fun T ↦
      Integrable.mono' (integrableOn_inv_discountBase p hW T)
        (Measurable.ite (measurableSet_Ioi (a := s₀))
          ((continuous_discountBase p hW).inv₀ (discountBase_ne_zero p W · ω)).measurable
          measurable_const).aestronglyMeasurable
        (.of_forall fun v ↦ by
          dsimp only [g]
          split_ifs
          · rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (discountBase_nonneg p W v ω))]
          · rw [norm_zero]; exact inv_nonneg.mpr (discountBase_nonneg p W v ω))
    have hcont_rhs : Continuous (fun r : ℝ≥0 ↦
        discountBase p W r ω * (x₀ / Zs₀ - p.c * ∫ v in Ioc 0 r, g v ∂nnvolume)) :=
      (continuous_discountBase p hW).mul (continuous_const.sub (continuous_const.mul
        (continuous_integral_Ioc_of_forall_integrable hg_int)))
    refine hcont_rhs.continuousOn.congr fun r (hr : s₀ ≤ r) ↦ ?_
    dsimp only
    rw [shiftedReserveHat_of_ge p W x₀ hr ω]
    have hsplit : (∫ v in Ioc 0 r, g v ∂nnvolume) =
        (∫ v in Ioc 0 s₀, g v ∂nnvolume) + ∫ v in Ioc s₀ r, g v ∂nnvolume :=
      integral_Ioc_split_nnreal hr (hg_int r)
    have hzero : (∫ v in Ioc 0 s₀, g v ∂nnvolume) = 0 :=
      MeasureTheory.integral_eq_zero_of_ae
        (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ by simp [g, not_lt.mpr hv.2])
    have hpos : (∫ v in Ioc s₀ r, g v ∂nnvolume) =
        ∫ v in Ioc s₀ r, (discountBase p W v ω)⁻¹ ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by simp [g, hv.1]
    have hdiv : (∫ v in Ioc s₀ r, (discountBase p W v ω / Zs₀)⁻¹ ∂nnvolume) =
        Zs₀ * ∫ v in Ioc s₀ r, (discountBase p W v ω)⁻¹ ∂nnvolume := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
      field_simp [hZs₀_ne, discountBase_ne_zero p W v ω]
    rw [hsplit, hzero, zero_add, hpos, hdiv]
    dsimp only [Zs₀]
    field_simp [hZs₀_ne]
  rw [← continuousOn_univ, ← Iic_union_Ici (a := s₀)]
  exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici

theorem adapted_shiftedReserveHat [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ} (hW : Adapted ℱ W) (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    (s₀ : ℝ≥0) (x₀ : ℝ) :
    Adapted ℱ (shiftedReserveHat p W s₀ x₀) := by
  intro r
  by_cases hrs : r ≤ s₀
  · have hfun : shiftedReserveHat p W s₀ x₀ r = fun _ ↦ x₀ := by
      ext ω; exact shiftedReserveHat_of_le p W x₀ hrs ω
    rw [hfun]; exact measurable_const
  · push Not at hrs
    have hfun : shiftedReserveHat p W s₀ x₀ r = fun ω ↦
        (discountBase p W r ω / discountBase p W s₀ ω) *
          (x₀ - p.c * ∫ v in Ioc s₀ r,
            (discountBase p W v ω / discountBase p W s₀ ω)⁻¹ ∂nnvolume) := by
      ext ω; exact shiftedReserveHat_of_ge p W x₀ hrs.le ω
    rw [hfun]
    have hZr : Measurable[ℱ r] (discountBase p W r) := adapted_discountBase p hW r
    have hZs₀ : Measurable[ℱ r] (discountBase p W s₀) :=
      (adapted_discountBase p hW s₀).mono (ℱ.mono hrs.le) le_rfl
    have hpred_inv : IsStronglyPredictable ℱ (fun v ω ↦ (discountBase p W v ω)⁻¹) :=
      isStronglyPredictable_inv_discountBase p hW hc
    have hint_meas : Measurable[ℱ r]
        (fun ω ↦ ∫ v in Ioc 0 r, (discountBase p W v ω)⁻¹ ∂nnvolume) :=
      (isStronglyPredictable_integral_Ioc hpred_inv).stronglyAdapted r |>.measurable
    have hint_s₀_meas : Measurable[ℱ r]
        (fun ω ↦ ∫ v in Ioc 0 s₀, (discountBase p W v ω)⁻¹ ∂nnvolume) :=
      ((isStronglyPredictable_integral_Ioc hpred_inv).stronglyAdapted s₀ |>.measurable).mono
        (ℱ.mono hrs.le) le_rfl
    have hrew : (fun ω ↦ (discountBase p W r ω / discountBase p W s₀ ω) *
        (x₀ - p.c * ∫ v in Ioc s₀ r,
          (discountBase p W v ω / discountBase p W s₀ ω)⁻¹ ∂nnvolume)) =
        fun ω ↦ (discountBase p W r ω / discountBase p W s₀ ω) *
          (x₀ - p.c * discountBase p W s₀ ω *
            ((∫ v in Ioc 0 r, (discountBase p W v ω)⁻¹ ∂nnvolume) -
              ∫ v in Ioc 0 s₀, (discountBase p W v ω)⁻¹ ∂nnvolume)) := by
      ext ω
      have hZs₀_ne := discountBase_ne_zero p W s₀ ω
      have hsp := integral_Ioc_split_nnreal hrs.le (integrableOn_inv_discountBase p (hc ω) r)
      have hdiv : (∫ v in Ioc s₀ r, (discountBase p W v ω / discountBase p W s₀ ω)⁻¹ ∂nnvolume) =
          discountBase p W s₀ ω * ∫ v in Ioc s₀ r, (discountBase p W v ω)⁻¹ ∂nnvolume := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
        field_simp [hZs₀_ne, discountBase_ne_zero p W v ω]
      rw [hdiv, hsp]
      ring
    rw [hrew]
    fun_prop

theorem stronglyAdapted_shiftedReserveHat [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ}
    (hW : Adapted ℱ W) (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (s₀ : ℝ≥0) (x₀ : ℝ) :
    StronglyAdapted ℱ (shiftedReserveHat p W s₀ x₀) :=
  fun r ↦ (adapted_shiftedReserveHat p hW hc s₀ x₀ r).stronglyMeasurable

theorem isStronglyPredictable_shiftedReserveHat [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ}
    (hW : Adapted ℱ W) (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (s₀ : ℝ≥0) (x₀ : ℝ) :
    IsStronglyPredictable ℱ (shiftedReserveHat p W s₀ x₀) :=
  (stronglyAdapted_shiftedReserveHat p hW hc s₀ x₀).isStronglyPredictable_of_continuous
    fun ω ↦ continuous_shiftedReserveHat p s₀ x₀ (hc ω)

/-! ### 2. Continuous Itô SDE Realization of $Y^{s_0, x_0}$ -/

section ShiftedIto
variable [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma locallyBrownianIntegrable_of_ae_bdd' {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H)
    (hbdd : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ r ∈ Ioc 0 T, |H r ω| ≤ C) :
    LocallyBrownianIntegrable ℱ P H := by
  refine ⟨hH, ?_⟩
  filter_upwards [hbdd] with ω hω T
  obtain ⟨C, hC⟩ := hω T
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hmeas : AEStronglyMeasurable (fun r ↦ H r ω) (nnvolume.restrict (Ioc 0 T)) :=
    ((hH.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  exact MemLp.of_bound hmeas (max C 0) ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ by
    rw [Real.norm_eq_abs]; exact (hC r hr).trans (le_max_left _ _))

private lemma isStronglyPredictable_ite_gt_const (s₀ : ℝ≥0) {C : Ω → ℝ}
    (hC : StronglyMeasurable[ℱ s₀] C) :
    IsStronglyPredictable ℱ (fun r ω ↦ if s₀ < r then C ω else 0) := by
  let σ : Ω → WithTop ℝ≥0 := fun _ ↦ (s₀ : WithTop ℝ≥0)
  have hσ : IsStoppingTime ℱ σ := isStoppingTime_const ℱ s₀
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  refine Measurable.stronglyMeasurable fun S hS ↦ ?_
  have hA : MeasurableSet[hσ.measurableSpace] (C ⁻¹' S) := by
    rw [hσ.measurableSet]
    refine ⟨(le_iSup (fun t ↦ (ℱ t : MeasurableSpace Ω)) s₀) _ (hC.measurable hS), fun t ↦ ?_⟩
    by_cases hst : s₀ ≤ t
    · have heq : C ⁻¹' S ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)} = C ⁻¹' S := by
        ext ω; simp only [mem_inter_iff, mem_ofPred_eq, σ, WithTop.coe_le_coe,
          and_iff_left_iff_imp]; exact fun _ ↦ hst
      rw [heq]; exact (ℱ.mono hst) _ (hC.measurable hS)
    · have heq : C ⁻¹' S ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)} = ∅ := by
        ext ω; simp only [mem_inter_iff, mem_ofPred_eq, σ, WithTop.coe_le_coe,
          mem_empty_iff_false, iff_false, not_and]; exact fun _ ↦ hst
      rw [heq]; exact @MeasurableSet.empty Ω (ℱ t)
  have hpos := IsStoppingTime.measurableSet_predictable_lt_inter hσ hA
  by_cases h0 : (0 : ℝ) ∈ S
  · have hpre : Function.uncurry (fun r ω ↦ if s₀ < r then C ω else 0) ⁻¹' S =
        {p : ℝ≥0 × Ω | σ p.2 < p.1 ∧ p.2 ∈ C ⁻¹' S} ∪ {p : ℝ≥0 × Ω | σ p.2 < p.1}ᶜ := by
      ext ⟨r, ω⟩
      simp only [mem_preimage, Function.uncurry, mem_union, mem_compl_iff, mem_ofPred_eq, σ,
        WithTop.coe_lt_coe]
      split_ifs <;> tauto
    rw [hpre]; exact hpos.union (IsStoppingTime.measurableSet_predictable_lt hσ).compl
  · have hpre : Function.uncurry (fun r ω ↦ if s₀ < r then C ω else 0) ⁻¹' S =
        {p : ℝ≥0 × Ω | σ p.2 < p.1 ∧ p.2 ∈ C ⁻¹' S} := by
      ext ⟨r, ω⟩
      simp only [mem_preimage, Function.uncurry, mem_ofPred_eq, σ, WithTop.coe_lt_coe]
      split_ifs <;> tauto
    rw [hpre]; exact hpos

private lemma isStronglyPredictable_ite_gt_const_mul (s₀ : ℝ≥0) {C : Ω → ℝ}
    (hC : StronglyMeasurable[ℱ s₀] C) {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (fun r ω ↦ if s₀ < r then C ω * H r ω else 0) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have h1 : StronglyMeasurable (Function.uncurry fun r ω ↦ if s₀ < r then C ω else 0) :=
    isStronglyPredictable_ite_gt_const s₀ hC
  have h2 : StronglyMeasurable (Function.uncurry H) := hH
  have heq : (Function.uncurry fun r ω ↦ if s₀ < r then C ω * H r ω else 0) =
      (Function.uncurry fun r ω ↦ if s₀ < r then C ω else 0) * Function.uncurry H := by
    ext ⟨r, ω⟩; dsimp [Function.uncurry, Pi.mul_apply]; split_ifs <;> simp
  change StronglyMeasurable (Function.uncurry fun r ω ↦ if s₀ < r then C ω * H r ω else 0)
  rw [heq]; exact h1.mul h2

private lemma itoIntegral_ite_gt_bdd_mul_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (s₀ : ℝ≥0) {C : Ω → ℝ}
    (hC : StronglyMeasurable[ℱ s₀] C) {M : ℝ} (hM : 0 ≤ M) (hC_bdd : ∀ ω, |C ω| ≤ M)
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    hW.itoIntegral (fun r ω ↦ if s₀ < r then C ω * H r ω else 0) ≡ᵐ[P]
      fun r ω ↦ C ω * (hW.itoIntegral H r ω - hW.itoIntegral H (min r s₀) ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let HC : ℝ≥0 → Ω → ℝ := fun r ω ↦ if s₀ < r then C ω * H r ω else 0
  have hHC_pred : IsStronglyPredictable ℱ HC :=
    isStronglyPredictable_ite_gt_const_mul s₀ hC hH.isStronglyPredictable
  have hHC_bi : BrownianIntegrable ℱ P HC := by
    refine ⟨hHC_pred, fun T ↦ ((hH.memLp T).const_mul M).mono
      (hHC_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
    dsimp [Function.uncurry, HC]
    split_ifs
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hC_bdd _) (abs_nonneg _)
    · rw [abs_zero]; exact mul_nonneg hM (abs_nonneg _)
  have hcr : ∀ᵐ ω ∂P,
      Continuous (fun r ↦ C ω * (hW.itoIntegral H r ω - hW.itoIntegral H (min r s₀) ω)) :=
    (hW.ae_continuous_itoIntegral hc hH).mono fun ω hω ↦
      continuous_const.mul (hω.sub (hω.comp (continuous_id.min continuous_const)))
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_itoIntegral hc hHC_bi) hcr]
  intro t
  obtain ⟨n₀, τ₀, a₀, C₀, -, hτ₀, ha₀, hb₀, herr₀⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  have ha₀₂ (m j : ℕ) (hj : j < n₀ m) : MemLp (a₀ m j) 2 P :=
    MemLp.of_bound ((ha₀ m j hj).mono (ℱ.le _)).aestronglyMeasurable (C₀ m)
      (.of_forall (hb₀ m j hj))
  let τ₁ (m j : ℕ) : ℝ≥0 := max (τ₀ m j) s₀
  let a₁ (m j : ℕ) (ω : Ω) : ℝ := C ω * a₀ m j ω
  have hτ₁ (m : ℕ) : MonotoneOn (τ₁ m) (Iic (n₀ m)) :=
    fun _ hi _ hj hij ↦ max_le_max_right s₀ ((hτ₀ m).monotoneOn hi hj hij)
  have ha₁ (m j : ℕ) (hj : j < n₀ m) : StronglyMeasurable[ℱ (τ₁ m j)] (a₁ m j) :=
    (hC.mono (ℱ.mono (le_max_right _ _))).mul ((ha₀ m j hj).mono (ℱ.mono (le_max_left _ _)))
  have ha₁₂ (m j : ℕ) (hj : j < n₀ m) : MemLp (a₁ m j) 2 P :=
    ((ha₀₂ m j hj).const_mul M).mono ((ha₁ m j hj).mono (ℱ.le _)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        simp only [a₁]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (hC_bdd ω) (abs_nonneg _))
  have hhold₁ (m : ℕ) (u : ℝ≥0) (ω : Ω) : simpleHolding (τ₁ m) (n₀ m) (a₁ m) u ω =
      if s₀ < u then C ω * simpleHolding (τ₀ m) (n₀ m) (a₀ m) u ω else 0 := by
    simp only [simpleHolding_def, τ₁, a₁]
    by_cases hus : s₀ < u
    · rw [ite_eq_left hus, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hm : u ∈ Ioc (max (τ₀ m j) s₀) (max (τ₀ m (j + 1)) s₀) ↔
          u ∈ Ioc (τ₀ m j) (τ₀ m (j + 1)) := by
        simp only [mem_Ioc, max_lt_iff, le_max_iff]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2.resolve_right hus.not_ge⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hus⟩, Or.inl h2⟩⟩
      by_cases hj : u ∈ Ioc (τ₀ m j) (τ₀ m (j + 1))
      · rw [indicator_of_mem (hm.mpr hj), indicator_of_mem hj]
      · rw [indicator_of_notMem (mt hm.mp hj), indicator_of_notMem hj, mul_zero]
    · rw [ite_eq_right hus]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      exact indicator_of_notMem
        (fun h : u ∈ Ioc _ _ ↦ hus (lt_of_le_of_lt (le_max_right _ _) h.1)) _
  have hgains₁ (m : ℕ) (ω : Ω) : simpleGains (τ₁ m) (n₀ m) (a₁ m) W t ω =
      C ω * (simpleGains (τ₀ m) (n₀ m) (a₀ m) W t ω -
        simpleGains (τ₀ m) (n₀ m) (a₀ m) W (min t s₀) ω) := by
    simp only [simpleGains_def, a₁, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hstep := (hτ₀ m).monotoneOn (Finset.mem_range.mp hj).le
      (Finset.mem_range.mp hj) (Nat.le_succ j)
    dsimp [τ₁]
    rcases le_total t s₀ with hts | hst
    · rw [min_eq_left hts, min_eq_right (hts.trans (le_max_right _ _)),
        min_eq_right (hts.trans (le_max_right _ _))]; ring
    · rw [min_eq_right hst]
      rcases le_total (τ₀ m (j + 1)) s₀ with h1 | h1
      · rw [max_eq_right h1, max_eq_right (hstep.trans h1), min_eq_left h1,
          min_eq_left (hstep.trans h1), min_eq_left (h1.trans hst),
          min_eq_left ((hstep.trans h1).trans hst)]; ring
      · rcases le_total (τ₀ m j) s₀ with h2 | h2
        · rw [max_eq_left h1, max_eq_right h2, min_eq_right h1, min_eq_left h2, min_eq_left hst,
            min_eq_left (h2.trans hst)]; ring
        · rw [max_eq_left h1, max_eq_left h2, min_eq_right h1, min_eq_right h2]; ring
  have hM_norm : ‖M‖ₑ = ENNReal.ofReal M := by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM]
  have herr₁ : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τ₁ m) (n₀ m) (a₁ m) p.1 p.2 - HC p.1 p.2) 2
        ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul (herr₀ t) (Or.inr (ENNReal.ofReal_ne_top (r := M))))
      (fun _ ↦ zero_le) fun m ↦ ?_
    have hsh_meas {τ' : ℕ → ℝ≥0} {a' : ℕ → Ω → ℝ}
        (ha' : ∀ j < n₀ m, StronglyMeasurable[ℱ (τ' j)] (a' j)) :
        Measurable (fun p : ℝ≥0 × Ω ↦ simpleHolding τ' (n₀ m) a' p.1 p.2) := by
      have heq : (fun p : ℝ≥0 × Ω ↦ simpleHolding τ' (n₀ m) a' p.1 p.2) =
          fun p ↦ ∑ j ∈ Finset.range (n₀ m),
            if τ' j < p.1 ∧ p.1 ≤ τ' (j + 1) then a' j p.2 else 0 := by
        ext ⟨u, ω⟩; simp [simpleHolding_def, indicator, mem_Ioc]
      rw [heq]
      refine Finset.measurable_sum _ fun j hj ↦ Measurable.ite
        ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_le measurable_fst measurable_const))
        (((ha' j (Finset.mem_range.mp hj)).mono (ℱ.le _)).measurable.comp measurable_snd)
        measurable_const
    have hf₀_meas : AEStronglyMeasurable
        (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ₀ m) (n₀ m) (a₀ m) p.1 p.2 - H p.1 p.2)
        ((timeMeasure t).prod P) :=
      ((hsh_meas (ha₀ m)).sub
        (hH.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable).aestronglyMeasurable
    refine (eLpNorm_mono_real
      (g := fun p ↦ M * ‖simpleHolding (τ₀ m) (n₀ m) (a₀ m) p.1 p.2 - H p.1 p.2‖)
      ((hsh_meas (ha₁ m)).sub (hHC_pred.mono ℱ.predictable_le_prod).measurable).aestronglyMeasurable
      (fun p ↦ ?_)).trans
      (by
        change eLpNorm (M • fun p ↦ ‖simpleHolding (τ₀ m) (n₀ m) (a₀ m) p.1 p.2 - H p.1 p.2‖)
          2 ((timeMeasure t).prod P) ≤ _
        rw [eLpNorm_const_smul, eLpNorm_norm, hM_norm]; exact hf₀_meas)
    dsimp only [Pi.sub_apply, Function.uncurry]
    rw [hhold₁ m p.1 p.2]; dsimp only [HC]
    split_ifs
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (hC_bdd _) (abs_nonneg _)
    · rw [sub_self, norm_zero]; exact mul_nonneg hM (norm_nonneg _)
  have hm_rhs : MemLp (fun ω ↦ C ω * (hW.itoIntegral H t ω - hW.itoIntegral H (min t s₀) ω)) 2 P :=
    (((hW.memLp_itoIntegral hc hH t).sub (hW.memLp_itoIntegral hc hH (min t s₀))).const_mul M).mono
      ((hC.mono (ℱ.le s₀)).aestronglyMeasurable.mul
        ((hW.memLp_itoIntegral hc hH t).sub
          (hW.memLp_itoIntegral hc hH (min t s₀))).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (hC_bdd ω) (abs_nonneg _))
  have hsg_mem (m : ℕ) : MemLp (simpleGains (τ₁ m) (n₀ m) (a₁ m) W t) 2 P := by
    let a₁' (j : ℕ) (ω : Ω) : ℝ := if τ₁ m j ≤ t then a₁ m j ω else 0
    have ha₁'_sm (j : ℕ) (hj : j < n₀ m) : StronglyMeasurable[ℱ (min (τ₁ m j) t)] (a₁' j) := by
      by_cases hjt : τ₁ m j ≤ t
      · have heq : a₁' j = a₁ m j := funext fun ω ↦ ite_eq_left hjt
        rw [heq, min_eq_left hjt]; exact ha₁ m j hj
      · have heq : a₁' j = fun _ ↦ 0 := funext fun ω ↦ ite_eq_right hjt
        rw [heq]; exact stronglyMeasurable_const
    have ha₁'_mem (j : ℕ) (hj : j < n₀ m) : MemLp (a₁' j) 2 P := by
      by_cases hjt : τ₁ m j ≤ t
      · have heq : a₁' j = a₁ m j := funext fun ω ↦ ite_eq_left hjt
        rw [heq]; exact ha₁₂ m j hj
      · have heq : a₁' j = fun _ ↦ 0 := funext fun ω ↦ ite_eq_right hjt
        rw [heq]; exact MemLp.zero
    have heq_sg : simpleGains (τ₁ m) (n₀ m) (a₁ m) W t =
        fun ω ↦ ∑ j ∈ Finset.range (n₀ m),
          a₁' j ω * (W (min (τ₁ m (j + 1)) t) ω - W (min (τ₁ m j) t) ω) := by
      ext ω; simp only [simpleGains_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      dsimp only [a₁']
      by_cases hjt : τ₁ m j ≤ t
      · rw [ite_eq_left hjt]
      · have hlt : t < τ₁ m j := lt_of_not_ge hjt
        have hstep := hτ₁ m (Set.mem_Iic.mpr (Finset.mem_range.mp hj).le)
          (Set.mem_Iic.mpr (Finset.mem_range.mp hj)) (Nat.le_succ j)
        rw [ite_eq_right hjt, min_eq_right hlt.le, min_eq_right (hlt.le.trans hstep), sub_self,
          mul_zero, zero_mul]
    rw [heq_sg]
    exact hW.memLp_sum_mul_sub (τ := fun j ↦ min (τ₁ m j) t)
      (fun _ hi _ hj hij ↦ min_le_min_right t (hτ₁ m hi hj hij))
      ha₁'_sm ha₁'_mem
  have ht₂ : Tendsto (fun m ↦ eLpNorm
      (simpleGains (τ₁ m) (n₀ m) (a₁ m) W t - fun ω ↦
        C ω * (hW.itoIntegral H t ω - hW.itoIntegral H (min t s₀) ω)) 2 P) atTop (𝓝 0) := by
    have hA := (hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains t
      n₀ τ₀ a₀ (fun m ↦ (hτ₀ m).monotoneOn) ha₀ ha₀₂ (herr₀ t)
    have hB_lim := (hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains (min t s₀)
      n₀ τ₀ a₀ (fun m ↦ (hτ₀ m).monotoneOn) ha₀ ha₀₂ (herr₀ (min t s₀))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero, mul_zero] using
        ENNReal.Tendsto.const_mul (hA.add hB_lim) (Or.inr (ENNReal.ofReal_ne_top (r := M))))
      (fun _ ↦ zero_le) fun m ↦ ?_
    refine (eLpNorm_mono_ae
      ((hsg_mem m).sub hm_rhs).aestronglyMeasurable
      (g := M • ((simpleGains (τ₀ m) (n₀ m) (a₀ m) W t - hW.itoIntegral H t) -
        (simpleGains (τ₀ m) (n₀ m) (a₀ m) W (min t s₀) - hW.itoIntegral H (min t s₀))))
      (ae_of_all _ fun ω ↦ ?_)).trans
      (by rw [eLpNorm_const_smul, hM_norm]
          exact mul_le_mul_of_nonneg_left (eLpNorm_sub_le one_le_two) zero_le)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hgains₁ m ω]
    have hfac : C ω * (simpleGains (τ₀ m) (n₀ m) (a₀ m) W t ω -
          simpleGains (τ₀ m) (n₀ m) (a₀ m) W (min t s₀) ω) -
        C ω * (hW.itoIntegral H t ω - hW.itoIntegral H (min t s₀) ω) =
        C ω * ((simpleGains (τ₀ m) (n₀ m) (a₀ m) W t ω - hW.itoIntegral H t ω) -
          (simpleGains (τ₀ m) (n₀ m) (a₀ m) W (min t s₀) ω - hW.itoIntegral H (min t s₀) ω)) := by
      ring
    rw [hfac, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hC_bdd ω) (abs_nonneg _)
  exact ae_eq_of_tendsto_eLpNorm_two
    hsg_mem
    (hW.memLp_itoIntegral hc hHC_bi t) hm_rhs
    ((hW.isBrownianItoIntegral_itoIntegral hc hHC_bi).tendsto_simpleGains t
      n₀ τ₁ a₁ hτ₁ ha₁ ha₁₂ herr₁) ht₂

private lemma localItoIntegral_ite_gt_mul_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (s₀ : ℝ≥0) {C : Ω → ℝ}
    (hC : StronglyMeasurable[ℱ s₀] C) {H : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P H) :
    hW.localItoIntegral (fun r ω ↦ if s₀ < r then C ω * H r ω else 0) ≡ᵐ[P]
      fun r ω ↦ C ω * (hW.localItoIntegral H r ω - hW.localItoIntegral H (min r s₀) ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let HC : ℝ≥0 → Ω → ℝ := fun r ω ↦ if s₀ < r then C ω * H r ω else 0
  have hHC_pred : IsStronglyPredictable ℱ HC :=
    isStronglyPredictable_ite_gt_const_mul s₀ hC hH.isStronglyPredictable
  have hHC_loc : LocallyBrownianIntegrable ℱ P HC := by
    refine ⟨hHC_pred, ?_⟩
    filter_upwards [hH.ae_memLp] with ω hm T
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have hm' : MemLp (fun r ↦ H r ω) 2 (nnvolume.restrict (Ioc 0 T)) := by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hm T
    refine (hm'.const_mul |C ω|).mono
      (((hHC_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun r _ ↦ by
        dsimp only [HC]
        split_ifs
        · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_abs]
        · rw [norm_zero]; positivity)
  have hcr : ∀ᵐ ω ∂P, Continuous (fun r ↦
      C ω * (hW.localItoIntegral H r ω - hW.localItoIntegral H (min r s₀) ω)) :=
    (hW.ae_continuous_localItoIntegral hc hH).mono fun ω hω ↦
      continuous_const.mul (hω.sub (hω.comp (continuous_id.min continuous_const)))
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_localItoIntegral hc hHC_loc) hcr]
  intro t
  obtain ⟨τ, hτ_loc, _, _, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  have hτ_stop (k : ℕ) := hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH
    (hτ_loc.isStoppingTime k) (hτ_bi k)
  let Cn (n : ℕ) (ω : Ω) : ℝ := {ω' | |C ω'| ≤ (n : ℝ)}.indicator C ω
  have hCn_sm (n : ℕ) : StronglyMeasurable[ℱ s₀] (Cn n) :=
    hC.indicator (measurableSet_le hC.norm.measurable measurable_const)
  have hCn_bdd (n : ℕ) (ω : Ω) : |Cn n ω| ≤ n := by
    dsimp only [Cn]
    by_cases h : |C ω| ≤ (n : ℝ)
    · rwa [indicator_of_mem h]
    · rw [indicator_of_notMem h, abs_zero]; positivity
  let Hn (n k : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ :=
    if s₀ < r then Cn n ω * (if (r : WithTop ℝ≥0) ≤ τ k ω then H r ω else 0) else 0
  have hHn_bi (n k : ℕ) : BrownianIntegrable ℱ P (Hn n k) := by
    have hpred : IsStronglyPredictable ℱ (Hn n k) :=
      isStronglyPredictable_ite_gt_const_mul s₀ (hCn_sm n) (hτ_bi k).isStronglyPredictable
    refine ⟨hpred, fun T ↦ (((hτ_bi k).memLp T).const_mul n).mono
      (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
    simp only [Function.uncurry, Hn]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    split_ifs
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hCn_bdd n _) (abs_nonneg _)
    · rw [mul_zero, abs_zero, mul_zero]
    · rw [abs_zero]; exact mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (abs_nonneg _)
    · rw [abs_zero, mul_zero]
  filter_upwards [hτ_loc.tendsto_top,
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦
      hW.localItoIntegral_eq_itoIntegral_on_event_ae hc hHC_loc (hHn_bi n k) t,
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦
      (itoIntegral_ite_gt_bdd_mul_indist hW hc s₀ (hCn_sm n) (Nat.cast_nonneg n)
        (hCn_bdd n) (hτ_bi k)).ae_eq_eval t,
    ae_all_iff.mpr fun k ↦ (hτ_stop k).ae_eq_eval t,
    ae_all_iff.mpr fun k ↦ (hτ_stop k).ae_eq_eval (min t s₀)]
    with ω hτ_top hev hbdd hst1 hst2
  obtain ⟨k, hk⟩ := (hτ_top.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  obtain ⟨n, hn⟩ := exists_nat_ge |C ω|
  have hCn_eq : Cn n ω = C ω := indicator_of_mem hn _
  have heq_on : ∀ r ∈ Ioc 0 t, HC r ω = Hn n k r ω := fun r hr ↦ by
    have hr_le : (r : WithTop ℝ≥0) ≤ τ k ω :=
      (WithTop.coe_le_coe.mpr hr.2).trans hk.le
    dsimp only [HC, Hn]
    split_ifs
    · rw [hCn_eq]
    · rfl
  have hs1 := hst1 k
  have hs2 := hst2 k
  rw [stoppedProcess_eq_of_le hk.le] at hs1
  rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr (min_le_left t s₀)).trans hk.le)] at hs2
  rw [hev n k heq_on, hbdd n k, hCn_eq, hs1, hs2]

/-- `shiftedReserveHat p m.W s₀ x₀` is a continuous Itô process on $\mathbb{R}_{\ge 0}$ with drift
$\mathbf{1}_{\{s_0 < r\}} (p.\mathrm{drift} \cdot Y^{s_0, x_0}_r - p.c)$ and diffusion
$\mathbf{1}_{\{s_0 < r\}} p.\mathrm{vol} \cdot Y^{s_0, x_0}_r$. -/
theorem shiftedReserveHat_isItoProcess {p : AnnuityParams} {ν : Measure ℝ}
    {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m) (s₀ : ℝ≥0) (x₀ : ℝ) :
    IsItoProcess m.ℱ m.W m.P (shiftedReserveHat p m.W s₀ x₀)
      (fun r ω ↦ if s₀ < r then p.drift * shiftedReserveHat p m.W s₀ x₀ r ω - p.c else 0)
      (fun r ω ↦ if s₀ < r then p.vol * shiftedReserveHat p m.W s₀ x₀ r ω else 0) := by
  have := hm.isProbabilityMeasure
  have hc : ∀ᵐ ω ∂m.P, Continuous (fun t ↦ m.W t ω) := .of_forall hm.continuous_W
  have hIoi_pred : MeasurableSet[m.ℱ.predictable] {q : ℝ≥0 × Ω | s₀ < q.1} := by
    rw [show {q : ℝ≥0 × Ω | s₀ < q.1} = Ioi s₀ ×ˢ univ by ext q; simp]
    exact measurableSet_predictable_Ioi_prod MeasurableSet.univ
  have hY_pred := isStronglyPredictable_shiftedReserveHat p
    hm.isFilteredPreBrownian.adapted hm.continuous_W s₀ x₀
  have hμ_pred : IsStronglyPredictable m.ℱ
      (fun r ω ↦ if s₀ < r then p.drift * shiftedReserveHat p m.W s₀ x₀ r ω - p.c else 0) :=
    ((hY_pred.const_mul p.drift).sub stronglyMeasurable_const).ite hIoi_pred
      stronglyMeasurable_const
  have hσ_pred : IsStronglyPredictable m.ℱ
      (fun r ω ↦ if s₀ < r then p.vol * shiftedReserveHat p m.W s₀ x₀ r ω else 0) :=
    (hY_pred.const_mul p.vol).ite hIoi_pred stronglyMeasurable_const
  have hσ_loc : LocallyBrownianIntegrable m.ℱ m.P
      (fun r ω ↦ if s₀ < r then p.vol * shiftedReserveHat p m.W s₀ x₀ r ω else 0) := by
    refine locallyBrownianIntegrable_of_ae_bdd' hσ_pred ?_
    filter_upwards [hc] with ω hWω T
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      (continuous_shiftedReserveHat p s₀ x₀ hWω).continuousOn
    refine ⟨|p.vol| * max M 0, fun r hr ↦ ?_⟩
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hM r (Ioc_subset_Icc_self hr)).trans (le_max_left _ _))
        (abs_nonneg _)
    · rw [abs_zero]
      exact mul_nonneg (abs_nonneg _) (le_max_right _ _)
  refine ⟨hm.isFilteredPreBrownian, hc, hY_pred,
    .of_forall fun ω ↦ continuous_shiftedReserveHat p s₀ x₀ (hm.continuous_W ω),
    hμ_pred, .of_forall fun ω T ↦ ?_, hσ_loc, ?_⟩
  · have hcont_Y := continuous_shiftedReserveHat p s₀ x₀ (hm.continuous_W ω)
    have hcont_base : Continuous (fun r : ℝ≥0 ↦
        p.drift * shiftedReserveHat p m.W s₀ x₀ r ω - p.c) :=
      (continuous_const.mul hcont_Y).sub continuous_const
    have hint_base : IntegrableOn
        (fun r ↦ p.drift * shiftedReserveHat p m.W s₀ x₀ r ω - p.c) (Ioc 0 T) nnvolume :=
      hcont_base.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine Integrable.mono' hint_base.norm
      (((hμ_pred.mono m.ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (.of_forall fun r ↦ ?_)
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  · have hZ := discountBase_isItoProcess hm
    have hH := reserveHat_isItoProcess hm 0
    let C : Ω → ℝ := fun ω ↦ (x₀ - reserveHat p m.W 0 s₀ ω) / discountBase p m.W s₀ ω
    have hC_sm : StronglyMeasurable[m.ℱ s₀] C :=
      (stronglyMeasurable_const.sub
        (stronglyAdapted_reserveHat p hm.isFilteredPreBrownian.adapted hm.continuous_W 0 s₀)).div
        (adapted_discountBase p hm.isFilteredPreBrownian.adapted s₀).stronglyMeasurable
    have hZ_cut := localItoIntegral_ite_gt_mul_indist hm.isFilteredPreBrownian hc s₀ hC_sm
      hZ.locallyBrownianIntegrable_diff
    have hH_cut := localItoIntegral_ite_gt_mul_indist hm.isFilteredPreBrownian hc s₀
      (stronglyMeasurable_const : StronglyMeasurable[m.ℱ s₀] (fun _ : Ω ↦ (1 : ℝ)))
      hH.locallyBrownianIntegrable_diff
    have hH_cut' : hm.isFilteredPreBrownian.localItoIntegral
        (fun r ω ↦ if s₀ < r then p.vol * reserveHat p m.W 0 r ω else 0) ≡ᵐ[m.P]
        fun r ω ↦ hm.isFilteredPreBrownian.localItoIntegral
          (fun t ω ↦ p.vol * reserveHat p m.W 0 t ω) r ω -
            hm.isFilteredPreBrownian.localItoIntegral
              (fun t ω ↦ p.vol * reserveHat p m.W 0 t ω) (min r s₀) ω := by
      simpa only [one_mul] using hH_cut
    have hY_lin : ∀ (r : ℝ≥0) (ω : Ω), s₀ ≤ r →
        shiftedReserveHat p m.W s₀ x₀ r ω =
          C ω * discountBase p m.W r ω + reserveHat p m.W 0 r ω := by
      intro r ω hsr
      have hZs₀_ne := discountBase_ne_zero p m.W s₀ ω
      rw [shiftedReserveHat_of_ge p m.W x₀ hsr ω]
      simp only [C, reserveHat_apply]
      rw [integral_Ioc_split_nnreal hsr (integrableOn_inv_discountBase p (hm.continuous_W ω) r)]
      have hdiv :
          (∫ v in Ioc s₀ r, (discountBase p m.W v ω / discountBase p m.W s₀ ω)⁻¹ ∂nnvolume) =
          discountBase p m.W s₀ ω * ∫ v in Ioc s₀ r, (discountBase p m.W v ω)⁻¹ ∂nnvolume := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
        field_simp [hZs₀_ne, discountBase_ne_zero p m.W v ω]
      rw [hdiv]
      field_simp [hZs₀_ne]
      ring
    have hterm1_loc : LocallyBrownianIntegrable m.ℱ m.P
        (fun r ω ↦ if s₀ < r then C ω * (p.vol * discountBase p m.W r ω) else 0) := by
      refine locallyBrownianIntegrable_of_ae_bdd'
        (isStronglyPredictable_ite_gt_const_mul s₀ hC_sm
          hZ.locallyBrownianIntegrable_diff.isStronglyPredictable) ?_
      filter_upwards [hc] with ω hWω T
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
        (continuous_discountBase p hWω).continuousOn
      refine ⟨|C ω| * |p.vol| * max M 0, fun r hr ↦ ?_⟩
      split_ifs
      · rw [abs_mul, abs_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((hM r (Ioc_subset_Icc_self hr)).trans (le_max_left _ _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      · rw [abs_zero]
        exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_max_right _ _)
    have hterm2_loc : LocallyBrownianIntegrable m.ℱ m.P
        (fun r ω ↦ if s₀ < r then p.vol * reserveHat p m.W 0 r ω else 0) := by
      refine locallyBrownianIntegrable_of_ae_bdd'
        (hH.locallyBrownianIntegrable_diff.isStronglyPredictable.ite
          hIoi_pred stronglyMeasurable_const) ?_
      filter_upwards [hc] with ω hWω T
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
        (continuous_reserveHat p 0 hWω).continuousOn
      refine ⟨|p.vol| * max M 0, fun r hr ↦ ?_⟩
      split_ifs
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((hM r (Ioc_subset_Icc_self hr)).trans (le_max_left _ _)) (abs_nonneg _)
      · rw [abs_zero]; positivity
    have hsum_cut := hm.isFilteredPreBrownian.localItoIntegral_add_indist hc hterm1_loc hterm2_loc
    have hcongr_cut : hm.isFilteredPreBrownian.localItoIntegral
        (fun r ω ↦ if s₀ < r then p.vol * shiftedReserveHat p m.W s₀ x₀ r ω else 0) ≡ᵐ[m.P]
        hm.isFilteredPreBrownian.localItoIntegral
          ((fun r ω ↦ if s₀ < r then C ω * (p.vol * discountBase p m.W r ω) else 0) +
           fun r ω ↦ if s₀ < r then p.vol * reserveHat p m.W 0 r ω else 0) := by
      refine hm.isFilteredPreBrownian.localItoIntegral_congr_indist hc hσ_loc
        (hterm1_loc.isStronglyPredictable.add hterm2_loc.isStronglyPredictable)
        fun T ↦ .of_forall fun ω ↦ .of_forall fun r ↦ ?_
      simp only [Pi.add_apply]
      by_cases hsr : s₀ < r
      · rw [ite_eq_left hsr, ite_eq_left hsr, ite_eq_left hsr, hY_lin r ω hsr.le]; ring
      · rw [ite_eq_right hsr, ite_eq_right hsr, ite_eq_right hsr, add_zero]
    filter_upwards [hZ.eq_indist, hH.eq_indist, hZ.ae_integrableOn_drift, hH.ae_integrableOn_drift,
      hcongr_cut, hsum_cut, hZ_cut, hH_cut']
      with ω hZeq hHeq hZint hHint hcc hsc hZc hHc r
    rw [shiftedReserveHat_of_le p m.W x₀ zero_le ω]
    have hito_r : hm.isFilteredPreBrownian.localItoIntegral
        (fun v ω' ↦ if s₀ < v then p.vol * shiftedReserveHat p m.W s₀ x₀ v ω' else 0) r ω =
        C ω * (hm.isFilteredPreBrownian.localItoIntegral
          (fun v ω' ↦ p.vol * discountBase p m.W v ω') r ω -
          hm.isFilteredPreBrownian.localItoIntegral
          (fun v ω' ↦ p.vol * discountBase p m.W v ω') (min r s₀) ω) +
        (hm.isFilteredPreBrownian.localItoIntegral
          (fun v ω' ↦ p.vol * reserveHat p m.W 0 v ω') r ω -
          hm.isFilteredPreBrownian.localItoIntegral
          (fun v ω' ↦ p.vol * reserveHat p m.W 0 v ω') (min r s₀) ω) := by
      have h1 := hcc r; have h2 := hsc r; have h3 := hZc r; have h4 := hHc r
      simp only [Pi.add_apply] at h2
      rw [h1, h2, h3, h4]
    by_cases hrs : r ≤ s₀
    · rw [shiftedReserveHat_of_le p m.W x₀ hrs ω, hito_r, min_eq_left hrs]
      have hdrift_0 : (∫ v in Ioc 0 r,
          (if s₀ < v then p.drift * shiftedReserveHat p m.W s₀ x₀ v ω - p.c else 0)
            ∂nnvolume) = 0 :=
        MeasureTheory.integral_eq_zero_of_ae
          (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ by
            simp [not_lt.mpr (hv.2.trans hrs)])
      rw [hdrift_0]; ring
    · push Not at hrs
      rw [hY_lin r ω hrs.le, hito_r, min_eq_right hrs.le]
      have hZs₀_ne := discountBase_ne_zero p m.W s₀ ω
      have hCx : C ω * discountBase p m.W s₀ ω + reserveHat p m.W 0 s₀ ω = x₀ := by
        dsimp only [C]; field_simp [hZs₀_ne]; ring
      have hZr := hZeq r; have hZs := hZeq s₀
      have hHr := hHeq r; have hHs := hHeq s₀
      have hZsp := integral_Ioc_split_nnreal hrs.le (hZint r)
      have hHsp := integral_Ioc_split_nnreal hrs.le (hHint r)
      have hdrift_split : (∫ v in Ioc 0 r,
          (if s₀ < v then p.drift * shiftedReserveHat p m.W s₀ x₀ v ω - p.c else 0) ∂nnvolume) =
          C ω * (∫ v in Ioc s₀ r, p.drift * discountBase p m.W v ω ∂nnvolume) +
            (∫ v in Ioc s₀ r, (p.drift * reserveHat p m.W 0 v ω - p.c) ∂nnvolume) := by
        rw [integral_Ioc_split_nnreal hrs.le (by
          have hcont_Y := continuous_shiftedReserveHat p s₀ x₀ (hm.continuous_W ω)
          have hcont_base : Continuous (fun v : ℝ≥0 ↦
              p.drift * shiftedReserveHat p m.W s₀ x₀ v ω - p.c) :=
            (continuous_const.mul hcont_Y).sub continuous_const
          exact Integrable.mono'
            (hcont_base.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).norm
            (((hμ_pred.mono m.ℱ.predictable_le_prod).measurable.comp
              (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
            (.of_forall fun v ↦ by
              split_ifs
              · exact le_rfl
              · rw [norm_zero]; exact norm_nonneg _)),
          MeasureTheory.integral_eq_zero_of_ae
            (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ by simp [not_lt.mpr hv.2]),
          zero_add, ← integral_const_mul,
          ← integral_add (((hZint r).mono_set (Ioc_subset_Ioc_left zero_le)).const_mul (C ω))
            ((hHint r).mono_set (Ioc_subset_Ioc_left zero_le))]
        refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
        rw [ite_eq_left hv.1, hY_lin v ω hv.1.le]; ring
      have hZ_diff : discountBase p m.W r ω - discountBase p m.W s₀ ω =
          (∫ v in Ioc s₀ r, p.drift * discountBase p m.W v ω ∂nnvolume) +
            (hm.isFilteredPreBrownian.localItoIntegral
              (fun v ω' ↦ p.vol * discountBase p m.W v ω') r ω -
             hm.isFilteredPreBrownian.localItoIntegral
              (fun v ω' ↦ p.vol * discountBase p m.W v ω') s₀ ω) := by
        linarith
      have hH_diff : reserveHat p m.W 0 r ω - reserveHat p m.W 0 s₀ ω =
          (∫ v in Ioc s₀ r, (p.drift * reserveHat p m.W 0 v ω - p.c) ∂nnvolume) +
            (hm.isFilteredPreBrownian.localItoIntegral
              (fun v ω' ↦ p.vol * reserveHat p m.W 0 v ω') r ω -
             hm.isFilteredPreBrownian.localItoIntegral
              (fun v ω' ↦ p.vol * reserveHat p m.W 0 v ω') s₀ ω) := by
        linarith
      calc C ω * discountBase p m.W r ω + reserveHat p m.W 0 r ω
          = (C ω * discountBase p m.W s₀ ω + reserveHat p m.W 0 s₀ ω) +
              C ω * (discountBase p m.W r ω - discountBase p m.W s₀ ω) +
              (reserveHat p m.W 0 r ω - reserveHat p m.W 0 s₀ ω) := by ring
        _ = _ := by rw [hCx, hZ_diff, hH_diff, hdrift_split]; ring

end ShiftedIto

/-! ### 3. Exit Time $\tau^{s_0, x_0}$ -/

/-- First passage time $\tau^{s_0, x_0}$ of $Y^{s_0, x_0}$ into $(-\infty, 0]$ after $s_0$. -/
def stoppedDiffRuinTime (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (s₀ : ℝ≥0) (x₀ : ℝ) :
    Ω → WithTop ℝ≥0 :=
  hittingAfter (shiftedReserveHat p W s₀ x₀) (Iic 0) s₀

theorem isStoppingTime_stoppedDiffRuinTime [MeasurableSpace Ω] {p : AnnuityParams}
    {ν : Measure ℝ} {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    (s₀ : ℝ≥0) (x₀ : ℝ) :
    IsStoppingTime m.ℱ (stoppedDiffRuinTime p m.W s₀ x₀) :=
  (adapted_shiftedReserveHat p hm.isFilteredPreBrownian.adapted
    hm.continuous_W s₀ x₀).isStoppingTime_hittingAfter_of_isClosed
    (fun ω ↦ continuous_shiftedReserveHat p s₀ x₀ (hm.continuous_W ω)) isClosed_Iic s₀

theorem stoppedDiffRuinTime_ge (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (s₀ : ℝ≥0) (x₀ : ℝ)
    (ω : Ω) :
    (s₀ : WithTop ℝ≥0) ≤ stoppedDiffRuinTime p W s₀ x₀ ω := by
  simp only [stoppedDiffRuinTime, hittingAfter_def]
  split_ifs with h
  · exact WithTop.coe_le_coe.mpr (le_csInf h fun _ hu ↦ hu.1)
  · exact le_top

theorem stoppedDiffRuinTime_eq_of_nonpos (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (s₀ : ℝ≥0)
    {x₀ : ℝ} (hx₀ : x₀ ≤ 0) (ω : Ω) :
    stoppedDiffRuinTime p W s₀ x₀ ω = s₀ :=
  le_antisymm
    (hittingAfter_le_of_mem le_rfl (by simp [shiftedReserveHat_of_le p W x₀ le_rfl ω, hx₀]))
    (stoppedDiffRuinTime_ge p W s₀ x₀ ω)

theorem shiftedReserveHat_pos_of_lt_stoppedDiffRuinTime (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ)
    (s₀ : ℝ≥0) (x₀ : ℝ) {r : ℝ≥0} {ω : Ω} (hsr : s₀ ≤ r)
    (hlt : (r : WithTop ℝ≥0) < stoppedDiffRuinTime p W s₀ x₀ ω) :
    0 < shiftedReserveHat p W s₀ x₀ r ω := by
  by_contra hle
  push Not at hle
  exact hlt.not_ge (hittingAfter_le_of_mem hsr hle)

theorem shiftedReserveHat_eq_zero_of_stoppedDiffRuinTime_eq (p : AnnuityParams)
    {W : ℝ≥0 → Ω → ℝ} (s₀ : ℝ≥0) {x₀ : ℝ} (hx₀ : 0 < x₀) {u : ℝ≥0} {ω : Ω}
    (hW : Continuous (fun t ↦ W t ω)) (hu : stoppedDiffRuinTime p W s₀ x₀ ω = u) :
    shiftedReserveHat p W s₀ x₀ u ω = 0 := by
  obtain ⟨v, hv_eq, hsv, hv_mem⟩ := isClosed_Iic.exists_hittingAfter_eq
    (continuous_shiftedReserveHat p s₀ x₀ hW)
    (by dsimp only [stoppedDiffRuinTime] at hu; rw [hu]; exact WithTop.coe_ne_top)
  have hvu : v = u := WithTop.coe_injective (hv_eq.symm.trans hu)
  subst hvu
  have hs₀_val : shiftedReserveHat p W s₀ x₀ s₀ ω = x₀ := shiftedReserveHat_of_le p W x₀ le_rfl ω
  have h0_mem :
      (0 : ℝ) ∈ Icc (shiftedReserveHat p W s₀ x₀ v ω) (shiftedReserveHat p W s₀ x₀ s₀ ω) :=
    ⟨hv_mem, by linarith⟩
  obtain ⟨w, hw_mem, hw_zero⟩ := intermediate_value_Icc' hsv
    (continuous_shiftedReserveHat p s₀ x₀ hW).continuousOn h0_mem
  have hle_w : stoppedDiffRuinTime p W s₀ x₀ ω ≤ (w : WithTop ℝ≥0) :=
    hittingAfter_le_of_mem hw_mem.1 (by simp [hw_zero])
  rw [hu, WithTop.coe_le_coe] at hle_w
  have hwu : w = v := le_antisymm hw_mem.2 hle_w
  rwa [← hwu]

theorem survivalCandidate_stoppedProcess_eq_ite {p : AnnuityParams}
    (hp : IsValidAnnuityParams p) {ν : Measure ℝ} (hν : IsValidJumpMeasure ν)
    (hγ : 1 < p.gamma) {u₀ : ℝ} (hu₀ : p.mu * ∫ y, y ∂ν < u₀)
    {W : ℝ≥0 → Ω → ℝ} (s₀ : ℝ≥0) {x₀ : ℝ} (hx₀ : 0 < x₀) (r : ℝ≥0) {ω : Ω}
    (hW : Continuous (fun t ↦ W t ω)) :
    survivalCandidate p hp hν hγ hu₀
        (stoppedProcess (shiftedReserveHat p W s₀ x₀) (stoppedDiffRuinTime p W s₀ x₀) r ω) =
      if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p W s₀ x₀ ω then
        survivalCandidate p hp hν hγ hu₀ (shiftedReserveHat p W s₀ x₀ r ω)
      else 0 := by
  by_cases hlt : (r : WithTop ℝ≥0) < stoppedDiffRuinTime p W s₀ x₀ ω
  · rw [ite_eq_left hlt, stoppedProcess_eq_of_le hlt.le]
  · rw [ite_eq_right hlt]
    have hle : stoppedDiffRuinTime p W s₀ x₀ ω ≤ (r : WithTop ℝ≥0) := le_of_not_gt hlt
    cases hτ : stoppedDiffRuinTime p W s₀ x₀ ω with
    | top => exact absurd (hτ ▸ hle) (not_le_of_gt (WithTop.coe_lt_top r))
    | coe u =>
      rw [stoppedProcess_eq_of_ge (hτ ▸ hle)]
      have huntop : (stoppedDiffRuinTime p W s₀ x₀ ω).untopA = u := by rw [hτ]; rfl
      rw [huntop, shiftedReserveHat_eq_zero_of_stoppedDiffRuinTime_eq p s₀ hx₀ hW hτ]
      exact survivalCandidate_zero hp hν hγ hu₀

end ShiftedDiff

end Papers.arxiv_2601_01447

end
