module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar,
   "Classifier-Based Nonparametric Sequential Hypothesis Testing", arXiv:2603.20135 (v1),
   https://arxiv.org/abs/2603.20135v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.EssSup
public import Papers.arxiv_2603_20135.TrainingDefs

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Lorden Post-Change Detection Delay, Information Lower Bound, and Minimax Optimality

Totalization-safe Lorden worst-case conditional post-change detection delay, the classifier-stream
Lorden information lower bound under average run length (ARL) control, the quadratic-margin KL
sufficiency criterion, and Proposition 4.3 from Section 4.2 of Chia-Yu Hsu and Shubhanshu Shekhar,
*Classifier-Based Nonparametric Sequential Hypothesis Testing* (`arXiv:2603.20135v1`), proved under
standard Lean axioms.

## Main declarations

* Section 4.2 (Lorden detection delay): `postChangeDelay`, `truncatedPostChangeDelay`,
  `condPostChangeDelay`, `lordenDetectionDelay`, `essSup_condPostChangeDelay_eq_iSup`,
  `condPostChangeDelay_ae_eq_ofReal_condExp`, `essSup_condPostChangeDelay_eq_of_integrable`.
* Section 4.2 (Lorden ARL information lower bound): `classifierFiltration_eq_comap`,
  `classifierFiltration_id`, `lordenDetectionDelay_ge_of_arl`,
  `eventually_lordenDetectionDelay_ge_log_div_klDiv`.
* Section 4.2, Proposition 4.3: `toReal_klDiv_confusionMeasure_le_toReal_chiSqDiv`,
  `lordenDetectionDelay_ge_of_arl_of_klDiv_le_sq_gap`,
  `eventually_lordenDetectionDelay_ge_log_div_sq_gap`, `lordenOptimalityTuple`,
  `instIsProbabilityMeasureLordenOptimalityTuple`, `isSeparableClassifier_lordenOptimalityTuple`,
  `lordenOptimalityTuple_mem_distinguishableSet`, `confusionNullGap_lordenOptimalityTuple_one`,
  `klDiv_lordenOptimalityTuple_ne_top`, `toReal_klDiv_lordenOptimalityTuple_pos`,
  `toReal_klDiv_lordenOptimalityTuple_le_sq_gap`, `proposition_4_3_lorden_optimality`.

## Source correspondence

* Section 4.2, Lorden detection delay display, ARL information lower
  bound display, and Proposition 4.3: all main declarations above.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_20135

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Part 1: Totalization-safe Lorden post-change conditional detection delay -/

section PostChangeDelay
variable {𝒳 : Type*}

/-- Extended-nonnegative post-change delay $(\tau(X) - T)^+$, equal to `⊤` when $\tau(X) = \top$. -/
noncomputable def postChangeDelay (τ : (ℕ → 𝒳) → WithTop ℕ) (T : ℕ) (X : ℕ → 𝒳) : ℝ≥0∞ :=
  match τ X with | ⊤ => ⊤ | (n : ℕ) => ((n - T : ℕ) : ℝ≥0∞)
theorem postChangeDelay_def (τ : (ℕ → 𝒳) → WithTop ℕ) (T : ℕ) (X : ℕ → 𝒳) :
    postChangeDelay τ T X = match τ X with | ⊤ => ⊤ | (n : ℕ) => ((n - T : ℕ) : ℝ≥0∞) := rfl
/-- When $\tau(X) = \top$, `postChangeDelay τ T X = ⊤`. -/
theorem postChangeDelay_of_eq_top {τ : (ℕ → 𝒳) → WithTop ℕ} {T : ℕ} {X : ℕ → 𝒳} (h : τ X = ⊤) :
    postChangeDelay τ T X = ⊤ := by simp [postChangeDelay_def, h]
/-- When $\tau(X) = n$, `postChangeDelay τ T X = ((n - T : ℕ) : ℝ≥0∞)`. -/
theorem postChangeDelay_of_eq_coe {τ : (ℕ → 𝒳) → WithTop ℕ} {T n : ℕ} {X : ℕ → 𝒳}
    (h : τ X = (n : ℕ)) : postChangeDelay τ T X = ((n - T : ℕ) : ℝ≥0∞) := by
  simp [postChangeDelay_def, h]
@[simp, grind =] theorem postChangeDelay_top (T : ℕ) (X : ℕ → 𝒳) : postChangeDelay ⊤ T X = ⊤ := rfl
@[simp] theorem postChangeDelay_const_coe (n T : ℕ) (X : ℕ → 𝒳) :
    postChangeDelay (fun _ ↦ (n : WithTop ℕ)) T X = ((n - T : ℕ) : ℝ≥0∞) := rfl
@[simp, grind =] theorem postChangeDelay_eq_top_iff {τ : (ℕ → 𝒳) → WithTop ℕ} {T : ℕ} {X : ℕ → 𝒳} :
    postChangeDelay τ T X = ⊤ ↔ τ X = ⊤ := by cases h : τ X <;> simp [postChangeDelay_def, h]
@[simp, grind =] theorem postChangeDelay_eq_zero_iff {τ : (ℕ → 𝒳) → WithTop ℕ} {T : ℕ}
    {X : ℕ → 𝒳} : postChangeDelay τ T X = 0 ↔ τ X ≤ (T : WithTop ℕ) := by
  cases h : τ X with
  | top => simp [postChangeDelay_def, h]
  | coe n =>
    simp only [postChangeDelay_def, h, Nat.cast_eq_zero, Nat.sub_eq_zero_iff_le]
    exact WithTop.coe_le_coe.symm
/-- Pre-change stopping ($\tau(X) \le T$) yields zero post-change delay. -/
theorem postChangeDelay_eq_zero_of_le {τ : (ℕ → 𝒳) → WithTop ℕ} {T : ℕ} {X : ℕ → 𝒳}
    (h : τ X ≤ (T : WithTop ℕ)) : postChangeDelay τ T X = 0 := postChangeDelay_eq_zero_iff.mpr h

/-- Real-valued $M$-truncated post-change delay $\min((\tau(X) - T)^+, M)$. -/
noncomputable def truncatedPostChangeDelay (τ : (ℕ → 𝒳) → WithTop ℕ) (T M : ℕ) (X : ℕ → 𝒳) : ℝ :=
  (min (postChangeDelay τ T X) (M : ℝ≥0∞)).toReal
theorem truncatedPostChangeDelay_def (τ : (ℕ → 𝒳) → WithTop ℕ) (T M : ℕ) (X : ℕ → 𝒳) :
    truncatedPostChangeDelay τ T M X = (min (postChangeDelay τ T X) (M : ℝ≥0∞)).toReal := rfl
/-- `truncatedPostChangeDelay` is everywhere nonnegative. -/
theorem truncatedPostChangeDelay_nonneg (τ : (ℕ → 𝒳) → WithTop ℕ) (T M : ℕ) (X : ℕ → 𝒳) :
    0 ≤ truncatedPostChangeDelay τ T M X := ENNReal.toReal_nonneg
/-- `truncatedPostChangeDelay τ T M X` never exceeds `M`. -/
theorem truncatedPostChangeDelay_le (τ : (ℕ → 𝒳) → WithTop ℕ) (T M : ℕ) (X : ℕ → 𝒳) :
    truncatedPostChangeDelay τ T M X ≤ M :=
  (ENNReal.toReal_mono (ENNReal.natCast_ne_top M) (min_le_right _ _)).trans_eq
    (ENNReal.toReal_natCast M)
/-- `truncatedPostChangeDelay τ T M X` is monotone in `M`. -/
theorem monotone_truncatedPostChangeDelay (τ : (ℕ → 𝒳) → WithTop ℕ) (T : ℕ) (X : ℕ → 𝒳) :
    Monotone (fun M : ℕ ↦ truncatedPostChangeDelay τ T M X) := fun _ M₂ h ↦
  ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M₂) (min_le_right _ _))
    (min_le_min_left _ (Nat.cast_le.mpr h))
/-- The supremum over $M \in \mathbb{N}$ of `ENNReal.ofReal (truncatedPostChangeDelay ...)`
recovers `postChangeDelay`, including when $\tau(X) = \top$. -/
theorem iSup_ofReal_truncatedPostChangeDelay (τ : (ℕ → 𝒳) → WithTop ℕ) (T : ℕ) (X : ℕ → 𝒳) :
    (⨆ M : ℕ, ENNReal.ofReal (truncatedPostChangeDelay τ T M X)) = postChangeDelay τ T X := by
  have hof (M : ℕ) : ENNReal.ofReal (truncatedPostChangeDelay τ T M X) =
      min (postChangeDelay τ T X) (M : ℝ≥0∞) :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_right _ _))
  simp_rw [hof]; cases h : τ X with
  | top => simp [postChangeDelay_of_eq_top h, ENNReal.iSup_natCast]
  | coe n =>
    rw [postChangeDelay_of_eq_coe h]
    exact le_antisymm (iSup_le fun _ ↦ min_le_left _ _) (le_iSup_of_le (n - T) (by simp))

/-- On a finite measure space, `truncatedPostChangeDelay τ T M` is integrable for measurable `τ`. -/
theorem integrable_truncatedPostChangeDelay [MeasurableSpace 𝒳] {μ : Measure (ℕ → 𝒳)}
    [IsFiniteMeasure μ] {τ : (ℕ → 𝒳) → WithTop ℕ} (hτ : Measurable τ) (T M : ℕ) :
    Integrable (truncatedPostChangeDelay τ T M) μ := by
  let f : WithTop ℕ → ℝ := fun t ↦
    (min (match t with | ⊤ => ⊤ | (n : ℕ) => ((n - T : ℕ) : ℝ≥0∞)) (M : ℝ≥0∞)).toReal
  refine Integrable.of_bound ((measurable_of_countable f).comp hτ).aestronglyMeasurable M
    (ae_of_all _ fun X ↦ ?_)
  rw [Real.norm_of_nonneg (truncatedPostChangeDelay_nonneg τ T M X)]
  exact truncatedPostChangeDelay_le τ T M X

/-- Monotone-truncation conditional post-change detection delay
$\sup_{M \in \mathbb{N}} \mathbb{E}_\mu[\min((\tau - T)^+, M) \mid m]$. -/
noncomputable def condPostChangeDelay [MeasurableSpace 𝒳] (μ : Measure (ℕ → 𝒳))
    (m : MeasurableSpace (ℕ → 𝒳)) (τ : (ℕ → 𝒳) → WithTop ℕ) (T : ℕ) (X : ℕ → 𝒳) : ℝ≥0∞ :=
  ⨆ M : ℕ, ENNReal.ofReal ((μ[truncatedPostChangeDelay τ T M | m]) X)
theorem condPostChangeDelay_def [MeasurableSpace 𝒳] (μ : Measure (ℕ → 𝒳))
    (m : MeasurableSpace (ℕ → 𝒳)) (τ : (ℕ → 𝒳) → WithTop ℕ) (T : ℕ) (X : ℕ → 𝒳) :
    condPostChangeDelay μ m τ T X =
      ⨆ M : ℕ, ENNReal.ofReal ((μ[truncatedPostChangeDelay τ T M | m]) X) := rfl

/-- Lorden worst-case conditional post-change detection delay under `changePointMeasure P T θ`. -/
noncomputable def lordenDetectionDelay [MeasurableSpace 𝒳] {L : ℕ} (P : Fin (L + 1) → Measure 𝒳)
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → 𝒳))) (θ : Fin (L + 1))
    (τ : (ℕ → 𝒳) → WithTop ℕ) : ℝ≥0∞ :=
  ⨆ T : ℕ, essSup (condPostChangeDelay (changePointMeasure P T θ) (ℱ T) τ T)
    (changePointMeasure P T θ)
theorem lordenDetectionDelay_def [MeasurableSpace 𝒳] {L : ℕ} (P : Fin (L + 1) → Measure 𝒳)
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → 𝒳))) (θ : Fin (L + 1))
    (τ : (ℕ → 𝒳) → WithTop ℕ) : lordenDetectionDelay P ℱ θ τ =
      ⨆ T : ℕ, essSup (condPostChangeDelay (changePointMeasure P T θ) (ℱ T) τ T)
        (changePointMeasure P T θ) := rfl

private lemma essSup_iSup_nat {Ω : Type*} {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (u : ℕ → Ω → ℝ≥0∞) : essSup (fun ω ↦ ⨆ M : ℕ, u M ω) μ = ⨆ M : ℕ, essSup (u M) μ := by
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup_le fun M ↦
    essSup_mono_ae (ae_of_all _ fun ω ↦ le_iSup (fun k ↦ u k ω) M))
  refine (ae_all_iff.mpr fun M ↦ (ENNReal.ae_le_essSup (u M)).mono fun _ hω ↦
    hω.trans (le_iSup (fun k ↦ essSup (u k) μ) M)).mono fun _ hω ↦ iSup_le hω

/-- `essSup` of `condPostChangeDelay` commutes with the countable truncation `iSup` over `ℕ`. -/
theorem essSup_condPostChangeDelay_eq_iSup [MeasurableSpace 𝒳] (μ : Measure (ℕ → 𝒳))
    (m : MeasurableSpace (ℕ → 𝒳)) (τ : (ℕ → 𝒳) → WithTop ℕ) (T : ℕ) :
    essSup (condPostChangeDelay μ m τ T) μ =
      ⨆ M : ℕ, essSup (fun X ↦ ENNReal.ofReal ((μ[truncatedPostChangeDelay τ T M | m]) X)) μ :=
  essSup_iSup_nat μ _

private lemma iSup_ofReal_condExp_ae_eq {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [@IsFiniteMeasure Ω m₀ μ] {fs : ℕ → Ω → ℝ} {f : Ω → ℝ} (hfs_int : ∀ M, Integrable (fs M) μ)
    (hf_int : Integrable f μ) (hfs_nn : ∀ M ω, 0 ≤ fs M ω)
    (hfs_mono : ∀ M ω, fs M ω ≤ fs (M + 1) ω) (hfs_le : ∀ᵐ ω ∂μ, ∀ M, fs M ω ≤ f ω)
    (hfs_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun M ↦ fs M ω) atTop (𝓝 (f ω))) :
    (fun ω ↦ ⨆ M : ℕ, ENNReal.ofReal ((μ[fs M | m]) ω)) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal ((μ[f | m]) ω) := by
  by_cases hm : m ≤ m₀; swap
  · exact ae_of_all _ fun ω ↦ by simp_rw [condExp_of_not_le hm]; simp
  have : SigmaFinite (μ.trim hm) := @IsFiniteMeasure.toSigmaFinite _ _ _ (isFiniteMeasure_trim hm)
  let u : ℕ → Ω → ℝ≥0∞ := fun M ω ↦ ENNReal.ofReal ((μ[fs M | m]) ω)
  let v : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal ((μ[f | m]) ω)
  have hu_meas : ∀ M, AEMeasurable (u M) μ := fun _ ↦
    ENNReal.measurable_ofReal.comp_aemeasurable integrable_condExp.aemeasurable
  have hv_meas : AEMeasurable v μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable integrable_condExp.aemeasurable
  have hu_mono : ∀ᵐ ω ∂μ, Monotone (fun M ↦ u M ω) :=
    (ae_all_iff.mpr fun M ↦ condExp_mono (hfs_int M) (hfs_int (M + 1))
      (ae_of_all _ (hfs_mono M))).mono fun _ hω ↦
        monotone_nat_of_le_succ fun M ↦ ENNReal.ofReal_le_ofReal (hω M)
  have hU_le_v : (fun ω ↦ ⨆ M, u M ω) ≤ᵐ[μ] v :=
    (ae_all_iff.mpr fun M ↦ condExp_mono (hfs_int M) hf_int
      (hfs_le.mono fun _ h ↦ h M)).mono fun _ hω ↦ iSup_le fun M ↦ ENNReal.ofReal_le_ofReal (hω M)
  have hlint_u (M : ℕ) : ∫⁻ ω, u M ω ∂μ = ENNReal.ofReal (∫ ω, fs M ω ∂μ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp
      (condExp_nonneg (ae_of_all _ (hfs_nn M))), integral_condExp hm]
  have hlint_v : ∫⁻ ω, v ω ∂μ = ENNReal.ofReal (∫ ω, f ω ∂μ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp
      (condExp_nonneg (hfs_le.mono fun ω h ↦ (hfs_nn 0 ω).trans (h 0))), integral_condExp hm]
  have htend : Tendsto (fun M ↦ ∫ ω, fs M ω ∂μ) atTop (𝓝 (∫ ω, f ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence f (fun M ↦ (hfs_int M).aestronglyMeasurable) hf_int
      (fun M ↦ hfs_le.mono fun ω h ↦ by rw [Real.norm_of_nonneg (hfs_nn M ω)]; exact h M)
      hfs_tendsto
  have hlint_eq : (∫⁻ ω, ⨆ M, u M ω ∂μ) = ∫⁻ ω, v ω ∂μ := by
    rw [lintegral_iSup' hu_meas hu_mono]
    refine tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hab ↦
      lintegral_mono_ae (hu_mono.mono fun _ hω ↦ hω hab)) ?_
    simp_rw [hlint_u, hlint_v]; exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend
  exact ae_eq_of_ae_le_of_lintegral_le hU_le_v (hlint_eq ▸ hlint_v ▸ ENNReal.ofReal_ne_top)
    hv_meas hlint_eq.ge

/-- Under $\tau < \top$ a.e. and integrability of `(postChangeDelay τ T ·).toReal`,
`condPostChangeDelay` agrees a.e. with `ENNReal.ofReal` of the real conditional expectation. -/
theorem condPostChangeDelay_ae_eq_ofReal_condExp [MeasurableSpace 𝒳] {μ : Measure (ℕ → 𝒳)}
    [IsFiniteMeasure μ] {τ : (ℕ → 𝒳) → WithTop ℕ} {T : ℕ} (hτ : Measurable τ)
    (hfin : ∀ᵐ X ∂μ, τ X < ⊤) (hint : Integrable (fun X ↦ (postChangeDelay τ T X).toReal) μ)
    {m : MeasurableSpace (ℕ → 𝒳)} : condPostChangeDelay μ m τ T =ᵐ[μ]
      fun X ↦ ENNReal.ofReal ((μ[fun Y ↦ (postChangeDelay τ T Y).toReal | m]) X) := by
  refine iSup_ofReal_condExp_ae_eq (m := m) (m₀ := MeasurableSpace.pi)
    (integrable_truncatedPostChangeDelay hτ T) hint (truncatedPostChangeDelay_nonneg τ T)
    (fun M X ↦ monotone_truncatedPostChangeDelay τ T X (Nat.le_succ M)) ?_ ?_
  · filter_upwards [hfin] with X hX M; lift τ X to ℕ using hX.ne with n hn
    exact ENNReal.toReal_mono (by simp [← hn]) (min_le_left _ _)
  · filter_upwards [hfin] with X hX; lift τ X to ℕ using hX.ne with n hn
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (n - T)] with M hM
    rw [truncatedPostChangeDelay_def, postChangeDelay_of_eq_coe hn.symm,
      min_eq_left (Nat.cast_le.mpr hM)]

/-- Under $\tau < \top$ a.e. and integrability of `(postChangeDelay τ T ·).toReal`, `essSup` of
`condPostChangeDelay` equals `essSup` of the real conditional expectation lifted to `ℝ≥0∞`. -/
theorem essSup_condPostChangeDelay_eq_of_integrable [MeasurableSpace 𝒳] {μ : Measure (ℕ → 𝒳)}
    [IsFiniteMeasure μ] {τ : (ℕ → 𝒳) → WithTop ℕ} {T : ℕ} (hτ : Measurable τ)
    (hfin : ∀ᵐ X ∂μ, τ X < ⊤) (hint : Integrable (fun X ↦ (postChangeDelay τ T X).toReal) μ)
    {m : MeasurableSpace (ℕ → 𝒳)} : essSup (condPostChangeDelay μ m τ T) μ =
      essSup (fun X ↦ ENNReal.ofReal ((μ[fun Y ↦ (postChangeDelay τ T Y).toReal | m]) X)) μ :=
  essSup_congr_ae (condPostChangeDelay_ae_eq_ofReal_condExp hτ hfin hint)

end PostChangeDelay

/-! ### Part 2: Lorden information lower bound for classifier-based stopping times -/

section LordenLowerBound
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}

/-- `classifierFiltration g hg n` is the pullback along `X ↦ fun i : Fin n ↦ g (X i)`. -/
theorem classifierFiltration_eq_comap {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (n : ℕ) :
    classifierFiltration g hg n =
      MeasurableSpace.comap (fun (X : ℕ → 𝒳) (i : Fin n) ↦ g (X i)) inferInstance := by
  rw [classifierFiltration_def, prefixFiltration_def, MeasurableSpace.comap_process_pi]
  exact le_antisymm (iSup₂_le fun k hk ↦ le_iSup_of_le (⟨k, hk⟩ : Fin n) le_rfl)
    (iSup_le fun (k : Fin n) ↦ le_iSup₂_of_le (k : ℕ) k.2 le_rfl)

/-- On raw label streams `ℕ → Fin (L + 1)`, `classifierFiltration id measurable_id` equals
`onlineFiltration (Fin (L + 1))`. -/
@[simp, grind =] theorem classifierFiltration_id :
    classifierFiltration (id : Fin (L + 1) → Fin (L + 1)) measurable_id =
      onlineFiltration (Fin (L + 1)) := rfl

private lemma sum_range_mul_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N K : ℕ) :
    ∑ n ∈ Finset.range (N * K), f n =
      ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range K, f (m * K + j) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma exists_block_false_alarm_le {μ : Measure (ℕ → 𝒳)} [IsProbabilityMeasure μ]
    {τ : (ℕ → 𝒳) → WithTop ℕ} (hτ : Measurable τ) {α : ℝ} (hα : 0 < α) {K : ℕ} (hK : 1 ≤ K)
    (hKα : 2 * (K : ℝ) * α < 1) (harl : ENNReal.ofReal (1 / α) ≤ ∫⁻ X, ENat.toENNReal (τ X) ∂μ) :
    ∃ m : ℕ, 0 < μ.real {X | ((m * K : ℕ) : WithTop ℕ) < τ X} ∧
      μ.real {X | ((m * K : ℕ) : WithTop ℕ) < τ X ∧ τ X ≤ (((m + 1) * K : ℕ) : WithTop ℕ)} ≤
        2 * (K : ℝ) * α * μ.real {X | ((m * K : ℕ) : WithTop ℕ) < τ X} := by
  by_contra! hcontra
  let A (m : ℕ) : Set (ℕ → 𝒳) := {X | ((m * K : ℕ) : WithTop ℕ) < τ X}
  have hA_meas (m : ℕ) : MeasurableSet (A m) :=
    (measurableSet_Ioi : MeasurableSet (Set.Ioi ((m * K : ℕ) : WithTop ℕ))).preimage hτ
  let r : ℝ := 1 - 2 * (K : ℝ) * α
  have hr_nn : 0 ≤ r := by linarith
  have hstep (m : ℕ) : μ.real (A (m + 1)) ≤ r * μ.real (A m) := by
    have hsub : A (m + 1) ⊆ A m := fun _ hX ↦
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.mul_le_mul_right K (Nat.le_succ m))) hX
    rcases (measureReal_nonneg (μ := μ) (s := A m)).eq_or_lt with h0 | hpos
    · exact (measureReal_mono hsub).trans (by rw [← h0]; simp)
    · have hlt := hcontra m hpos
      have hd : {X | ((m * K : ℕ) : WithTop ℕ) < τ X ∧
          τ X ≤ (((m + 1) * K : ℕ) : WithTop ℕ)} = A m \ A (m + 1) := by ext X; simp [A]
      rw [hd, measureReal_sdiff hsub (hA_meas (m + 1))] at hlt; dsimp only [r]; linarith
  have hpow (m : ℕ) : μ.real (A m) ≤ r ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      exact (hstep m).trans ((mul_le_mul_of_nonneg_left ih hr_nn).trans_eq (pow_succ' r m).symm)
  have hsum_le (N : ℕ) : ∑ n ∈ Finset.range N, μ {X | (n : WithTop ℕ) < τ X} ≤
      ENNReal.ofReal (1 / (2 * α)) := by
    calc ∑ n ∈ Finset.range N, μ {X | (n : WithTop ℕ) < τ X}
        ≤ ∑ n ∈ Finset.range (N * K), μ {X | (n : WithTop ℕ) < τ X} :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_mul_of_pos_right N (by omega)))
      _ = ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range K, μ {X | ((m * K + j : ℕ) : WithTop ℕ) < τ X} :=
          sum_range_mul_eq _ N K
      _ ≤ ∑ m ∈ Finset.range N, ∑ _j ∈ Finset.range K, ENNReal.ofReal (r ^ m) :=
          Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun _ _ ↦
            (measure_mono fun _ hX ↦ lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.le_add_right _ _))
              hX).trans ((ENNReal.ofReal_toReal (measure_ne_top μ (A m))).symm.trans_le
                (ENNReal.ofReal_le_ofReal (hpow m)))
      _ = ENNReal.ofReal ((K : ℝ) * ∑ m ∈ Finset.range N, r ^ m) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
            ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ pow_nonneg hr_nn m), Finset.mul_sum]
      _ ≤ ENNReal.ofReal (1 / (2 * α)) := by
          refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).mpr ?_)
          have := geom_sum_mul_neg r N; dsimp [r] at this
          linarith [pow_nonneg hr_nn N, show (K : ℝ) * (∑ m ∈ Finset.range N, r ^ m) * (2 * α) =
            (2 * (K : ℝ) * α) * ∑ m ∈ Finset.range N, r ^ m by ring]
  have htsum := (lintegral_toENNReal_eq_tsum_measure_gt μ hτ).trans_le
    (ENNReal.tsum_le_of_sum_range_le hsum_le)
  have hbad := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (harl.trans htsum)
  have hlt : 1 / (2 * α) < 1 / α := by rw [div_lt_div_iff₀ (by positivity) hα]; linarith
  linarith

private lemma map_changePointMeasure_prefixWindow (P : Fin (L + 1) → Measure 𝒳)
    [∀ m, IsProbabilityMeasure (P m)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g)
    (T K : ℕ) (θ : Fin (L + 1)) :
    (changePointMeasure P T θ).map
        (fun X : ℕ → 𝒳 ↦ (fun i : Fin T ↦ g (X i), fun j : Fin K ↦ g (X (T + j)))) =
      (Measure.pi fun _ : Fin T ↦ confusionMeasure P g 0).prod
        (Measure.pi fun _ : Fin K ↦ confusionMeasure P g θ) := by
  let emb : Fin T ⊕ Fin K → ℕ := Sum.elim (fun i ↦ (i : ℕ)) (fun j ↦ T + (j : ℕ))
  have hemb : Function.Injective emb := by
    rintro (i | j) (i' | j') h <;> simp only [emb, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  let f1 : (ℕ → 𝒳) → (Fin T ⊕ Fin K → 𝒳) := fun X s ↦ X (emb s)
  let f2 : (Fin T ⊕ Fin K → 𝒳) → (Fin T ⊕ Fin K → Fin (L + 1)) := fun u s ↦ g (u s)
  let f3 := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin T ⊕ Fin K ↦ Fin (L + 1))
  have hf1 : Measurable f1 := Measurable.of_eval fun s ↦ measurable_pi_apply (emb s)
  have hf2 : Measurable f2 := Measurable.of_eval fun s ↦ hg.comp (measurable_pi_apply s)
  have : ∀ s : ℕ, IsProbabilityMeasure (if (s : WithTop ℕ) < (T : WithTop ℕ) then P 0 else P θ) :=
    fun _ ↦ by split_ifs <;> infer_instance
  rw [show (fun X : ℕ → 𝒳 ↦ (fun i : Fin T ↦ g (X i), fun j : Fin K ↦ g (X (T + j)))) =
      f3 ∘ f2 ∘ f1 from rfl, ← Measure.map_map f3.measurable (hf2.comp hf1),
    ← Measure.map_map hf2 hf1, changePointMeasure_def,
    Measure.map_infinitePi_infinitePi_of_inj hemb, Measure.infinitePi_eq_pi,
    Measure.pi_map_pi fun _ ↦ hg.aemeasurable, (measurePreserving_sumPiEquivProdPi _).map_eq]
  congr 1 <;> (congr 1; ext i)
  · simp [show ((emb (.inl i) : ℕ) : WithTop ℕ) < (T : WithTop ℕ) from
      WithTop.coe_lt_coe.mpr i.2, confusionMeasure_def]
  · simp [show ¬ (((emb (.inr i) : ℕ) : WithTop ℕ) < (T : WithTop ℕ)) from
      not_lt_of_ge (WithTop.coe_le_coe.mpr (Nat.le_add_right T i)), confusionMeasure_def]

private lemma block_binaryKL_and_delay_le (P : Fin (L + 1) → Measure 𝒳)
    [∀ m, IsProbabilityMeasure (P m)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (θ : Fin (L + 1))
    {τ : (ℕ → 𝒳) → WithTop ℕ} (hτ : IsStoppingTime (classifierFiltration g hg) τ)
    (hW_top : lordenDetectionDelay P (classifierFiltration g hg) θ τ ≠ ⊤) (T K : ℕ)
    (hA_pos : 0 < (onlineMeasure P 0).real {X | (T : WithTop ℕ) < τ X}) :
    ∃ p q : unitInterval,
      (q : ℝ) = (onlineMeasure P 0).real
          {X | (T : WithTop ℕ) < τ X ∧ τ X ≤ ((T + K : ℕ) : WithTop ℕ)} /
        (onlineMeasure P 0).real {X | (T : WithTop ℕ) < τ X} ∧
      binaryKL p q ≤ (K : ℝ≥0∞) * klDiv (confusionMeasure P g θ) (confusionMeasure P g 0) ∧
      (K : ℝ) * (1 - (p : ℝ)) ≤
        (lordenDetectionDelay P (classifierFiltration g hg) θ τ).toReal := by
  let A : Set (ℕ → 𝒳) := {X | (T : WithTop ℕ) < τ X}
  let B : Set (ℕ → 𝒳) := {X | (T : WithTop ℕ) < τ X ∧ τ X ≤ ((T + K : ℕ) : WithTop ℕ)}
  have hBA : B ⊆ A := fun _ (hX : _ ∧ _) ↦ hX.1
  have hmA : MeasurableSet[classifierFiltration g hg T] A := hτ.measurableSet_gt T
  have hmB : MeasurableSet[classifierFiltration g hg (T + K)] B :=
    ((classifierFiltration g hg).mono (Nat.le_add_right T K) _ hmA).inter
      (hτ.measurableSet_le (T + K))
  have hA_meas : MeasurableSet A := (classifierFiltration g hg).le T _ hmA
  have hB_meas : MeasurableSet B := (classifierFiltration g hg).le (T + K) _ hmB
  rcases (classifierFiltration_eq_comap hg T ▸ hmA) with ⟨A₀, hA₀_meas, hA₀_pre⟩
  rcases (classifierFiltration_eq_comap hg (T + K) ▸ hmB) with ⟨C₀, hC₀_meas, hC₀_pre⟩
  let pairMap : (ℕ → 𝒳) → (Fin T → Fin (L + 1)) × (Fin K → Fin (L + 1)) :=
    fun X ↦ (fun i ↦ g (X i), fun j ↦ g (X (T + j)))
  have hpair_meas : Measurable pairMap := Measurable.prodMk
    (Measurable.of_eval fun i ↦ hg.comp (measurable_pi_apply (i : ℕ)))
    (Measurable.of_eval fun j ↦ hg.comp (measurable_pi_apply (T + (j : ℕ))))
  let stitch : (Fin T → Fin (L + 1)) × (Fin K → Fin (L + 1)) → (Fin (T + K) → Fin (L + 1)) :=
    fun p i ↦ if hi : (i : ℕ) < T then p.1 ⟨i, hi⟩ else p.2 ⟨(i : ℕ) - T, by omega⟩
  have hstitch_comp : (fun (X : ℕ → 𝒳) (i : Fin (T + K)) ↦ g (X i)) = stitch ∘ pairMap := by
    funext X i; dsimp [stitch, pairMap]; split_ifs with hi
    · rfl
    · exact congrArg (fun k ↦ g (X k)) (Nat.add_sub_of_le (not_lt.mp hi)).symm
  let B₀ : Set ((Fin T → Fin (L + 1)) × (Fin K → Fin (L + 1))) :=
    (stitch ⁻¹' C₀) ∩ (A₀ ×ˢ Set.univ)
  have hB₀_meas : MeasurableSet B₀ :=
    (Measurable.of_discrete hC₀_meas).inter (hA₀_meas.prod MeasurableSet.univ)
  have hA_pre : pairMap ⁻¹' (A₀ ×ˢ Set.univ) = A := by rw [← hA₀_pre]; ext X; simp [pairMap]
  have hB_pre : pairMap ⁻¹' B₀ = B := by
    rw [Set.preimage_inter, ← Set.preimage_comp, ← hstitch_comp, hC₀_pre, hA_pre,
      Set.inter_eq_left.mpr hBA]
  let πT : Measure (Fin T → Fin (L + 1)) := Measure.pi fun _ : Fin T ↦ confusionMeasure P g 0
  have hcp0 : changePointMeasure P T 0 = onlineMeasure P 0 := by
    simp [changePointMeasure_def, onlineMeasure_def]
  have hπT_A (ϑ : Fin (L + 1)) : πT A₀ = changePointMeasure P T ϑ A := by
    have h := congrArg (fun ρ ↦ ρ (A₀ ×ˢ Set.univ)) (map_changePointMeasure_prefixWindow P hg T K ϑ)
    rw [Measure.map_apply hpair_meas (hA₀_meas.prod MeasurableSet.univ), hA_pre,
      Measure.prod_prod, measure_univ, mul_one] at h; exact h.symm
  have hπT_0 : πT A₀ = onlineMeasure P 0 A := (hπT_A 0).trans (by rw [hcp0])
  have hAT_real : (changePointMeasure P T θ).real A = (onlineMeasure P 0).real A := by
    simp only [measureReal_def, ← hπT_A θ, ← hπT_0]
  have hπT_ne0 : πT A₀ ≠ 0 := by
    rw [hπT_0]; intro h0; have hA_pos' : 0 < (onlineMeasure P 0 A).toReal := hA_pos
    rw [h0] at hA_pos'; simp at hA_pos'
  let μA : Measure (Fin T → Fin (L + 1)) := (πT A₀)⁻¹ • πT.restrict A₀
  have : IsProbabilityMeasure μA :=
    ⟨by simp [μA, ENNReal.inv_mul_cancel hπT_ne0 (measure_ne_top πT A₀)]⟩
  let Q (ϑ : Fin (L + 1)) := μA.prod (Measure.pi fun _ : Fin K ↦ confusionMeasure P g ϑ)
  have hQ_B₀ (ϑ : Fin (L + 1)) :
      (Q ϑ).real B₀ = (changePointMeasure P T ϑ).real B / (onlineMeasure P 0).real A := by
    have hm : Q ϑ B₀ = (πT A₀)⁻¹ * changePointMeasure P T ϑ B := by
      dsimp [Q, μA]; rw [Measure.prod_smul_left, Measure.restrict_prod_eq_prod_univ, smul_apply,
        smul_eq_mul, Measure.restrict_apply hB₀_meas, Set.inter_eq_left.mpr Set.inter_subset_right,
        ← map_changePointMeasure_prefixWindow P hg T K ϑ, Measure.map_apply hpair_meas hB₀_meas,
        hB_pre]
    rw [measureReal_def, hm, ENNReal.toReal_mul, ENNReal.toReal_inv, hπT_0, ← measureReal_def,
      ← measureReal_def, inv_mul_eq_div]
  have hkl_Q : klDiv (Q θ) (Q 0) =
      (K : ℝ≥0∞) * klDiv (confusionMeasure P g θ) (confusionMeasure P g 0) := by
    dsimp [Q]; rw [TauCeti.klDiv_prod_prod, klDiv_self, zero_add, klDiv_pi_const, Fintype.card_fin]
  refine ⟨⟨(Q θ).real B₀, by simp⟩, ⟨(Q 0).real B₀, by simp⟩, (hQ_B₀ 0).trans (by rw [hcp0]),
    hkl_Q ▸ binaryKL_measureReal_le_klDiv (Q θ) (Q 0) hB₀_meas, ?_⟩
  let μT := changePointMeasure P T θ
  let W := (lordenDetectionDelay P (classifierFiltration g hg) θ τ).toReal
  have hce_le_W : ∀ᵐ X ∂μT,
      (μT[truncatedPostChangeDelay τ T K | classifierFiltration g hg T]) X ≤ W := by
    refine (ENNReal.ae_le_essSup (condPostChangeDelay μT (classifierFiltration g hg T) τ T)
      (μ := μT)).mono fun _ hX ↦ (ENNReal.ofReal_le_iff_le_toReal hW_top).mp
        ((le_iSup _ K).trans (hX.trans (le_iSup (fun t : ℕ ↦ essSup (condPostChangeDelay
          (changePointMeasure P t θ) (classifierFiltration g hg t) τ t)
          (changePointMeasure P t θ)) T)))
  have htrunc_int : Integrable (truncatedPostChangeDelay τ T K) μT :=
    integrable_truncatedPostChangeDelay hτ.measurable' T K
  have hset_int : (K : ℝ) * μT.real (A \ B) ≤ W * μT.real A := by
    calc (K : ℝ) * μT.real (A \ B) = ∫ X in A, (A \ B).indicator (fun _ ↦ (K : ℝ)) X ∂μT := by
          rw [setIntegral_indicator (hA_meas.diff hB_meas),
            Set.inter_eq_right.mpr Set.sdiff_subset, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ X in A, truncatedPostChangeDelay τ T K X ∂μT := by
          refine setIntegral_mono_on
            (((integrable_const (K : ℝ)).indicator (hA_meas.diff hB_meas)).integrableOn)
            htrunc_int.integrableOn hA_meas fun X _ ↦ ?_
          by_cases hX : X ∈ A \ B
          · simp only [hX, Set.indicator_of_mem]
            have hgt : ((T + K : ℕ) : WithTop ℕ) < τ X := not_le.mp fun hle ↦ hX.2 ⟨hX.1, hle⟩
            cases hτX : τ X with
            | top => simp [truncatedPostChangeDelay_def, postChangeDelay_of_eq_top hτX]
            | coe n =>
              rw [hτX] at hgt; have hn : T + K < n := WithTop.coe_lt_coe.mp hgt
              rw [truncatedPostChangeDelay_def, postChangeDelay_of_eq_coe hτX,
                min_eq_right (Nat.cast_le.mpr (by omega : K ≤ n - T)), ENNReal.toReal_natCast]
          · simpa [hX] using truncatedPostChangeDelay_nonneg τ T K X
      _ = ∫ X in A, (μT[truncatedPostChangeDelay τ T K | classifierFiltration g hg T]) X ∂μT :=
          (setIntegral_condExp ((classifierFiltration g hg).le T) htrunc_int hmA).symm
      _ ≤ ∫ _X in A, W ∂μT := setIntegral_mono_ae integrable_condExp.integrableOn
            (integrableOn_const (measure_ne_top μT A)) hce_le_W
      _ = W * μT.real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [measureReal_sdiff hBA hB_meas] at hset_int
  have hAT_pos : 0 < μT.real A := hAT_real.symm ▸ hA_pos
  have hp_eq : μT.real B = (Q θ).real B₀ * μT.real A := by
    rw [hQ_B₀ θ, ← hAT_real]; exact (div_mul_cancel₀ _ hAT_pos.ne').symm
  rw [hp_eq] at hset_int; dsimp only; exact le_of_mul_le_mul_right (by linarith) hAT_pos

private lemma mul_log_ge_neg_one {x : ℝ} (hx : 0 < x) : -1 ≤ x * Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx); rw [Real.log_inv] at h
  have hmul := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub, mul_inv_cancel₀ hx.ne', mul_one] at hmul; linarith

/-- **Non-asymptotic Lorden information lower bound**: when $\mathbb{E}_\infty[\tau] \ge 1 / \alpha$
and $\frac{1}{6} \log(1 / \alpha) \ge \max(3, 2 D, \log(4 / D))$, the Lorden delay is at least
$\frac{1}{24} \log(1 / \alpha) / D(\mathbf{p}_\theta \Vert \mathbf{p}_0)$. -/
theorem lordenDetectionDelay_ge_of_arl (P : Fin (L + 1) → Measure 𝒳)
    [∀ m, IsProbabilityMeasure (P m)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (θ : Fin (L + 1))
    (hkl_fin : klDiv (confusionMeasure P g θ) (confusionMeasure P g 0) ≠ ⊤)
    (hkl_pos : 0 < (klDiv (confusionMeasure P g θ) (confusionMeasure P g 0)).toReal) {α : ℝ}
    (hα : 0 < α)
    (hα_small : max (max 3 (2 * (klDiv (confusionMeasure P g θ) (confusionMeasure P g 0)).toReal))
      (Real.log (4 / (klDiv (confusionMeasure P g θ) (confusionMeasure P g 0)).toReal)) ≤
        (1 / 6) * Real.log (1 / α))
    {τ : (ℕ → 𝒳) → WithTop ℕ} (hτ : IsStoppingTime (classifierFiltration g hg) τ)
    (harl : ENNReal.ofReal (1 / α) ≤ ∫⁻ X, ENat.toENNReal (τ X) ∂(changePointMeasure P ⊤ θ)) :
    ENNReal.ofReal ((1 / 24) *
        (Real.log (1 / α) / (klDiv (confusionMeasure P g θ) (confusionMeasure P g 0)).toReal)) ≤
      lordenDetectionDelay P (classifierFiltration g hg) θ τ := by
  by_cases hW_top : lordenDetectionDelay P (classifierFiltration g hg) θ τ = ⊤
  · rw [hW_top]; exact le_top
  set D := (klDiv (confusionMeasure P g θ) (confusionMeasure P g 0)).toReal
  set W := (lordenDetectionDelay P (classifierFiltration g hg) θ τ).toReal
  set u := (1 / 6) * Real.log (1 / α)
  have hu3 : 3 ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hα_small)
  have huD : 2 * D ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hα_small)
  have hu_exp : 4 / D ≤ Real.exp u :=
    (Real.exp_log (div_pos (by norm_num : (0 : ℝ) < 4) hkl_pos)) ▸
      Real.exp_le_exp.mpr ((le_max_right _ _).trans hα_small)
  let K : ℕ := ⌊u / D⌋₊
  have huD_div : (2 : ℝ) ≤ u / D := (le_div_iff₀ hkl_pos).mpr huD
  have hK1 : 1 ≤ K := Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have hK_le : (K : ℝ) ≤ u / D := Nat.floor_le (by positivity)
  have hKD : (K : ℝ) * D ≤ u := (le_div_iff₀ hkl_pos).mp hK_le
  have hK_ge : u / (2 * D) ≤ (K : ℝ) := by
    linarith [Nat.sub_one_lt_floor (u / D), huD_div, show u / (2 * D) = (u / D) / 2 by ring]
  have h4K : 4 * (K : ℝ) ≤ Real.exp (2 * u) := by
    calc 4 * (K : ℝ) ≤ 4 * (u / D) := by linarith
      _ = (4 / D) * u := by ring
      _ ≤ Real.exp u * Real.exp u := mul_le_mul hu_exp (by linarith [Real.add_one_le_exp u])
          (by positivity) (Real.exp_pos u).le
      _ = Real.exp (2 * u) := by rw [← Real.exp_add]; ring_nf
  have hα_eq : α = Real.exp (-6 * u) := by
    have h1 : 1 / α = Real.exp (6 * u) := by
      rw [show 6 * u = Real.log (1 / α) by dsimp [u]; ring, Real.exp_log (one_div_pos.mpr hα)]
    rw [show α = (1 / α)⁻¹ by field_simp, h1, ← Real.exp_neg]; ring_nf
  have h4Kα_le : 4 * (K : ℝ) * α ≤ Real.exp (-4 * u) := by
    rw [hα_eq]; exact (mul_le_mul_of_nonneg_right h4K (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; ring_nf)
  have h4Kα_lt1 : 4 * (K : ℝ) * α < 1 :=
    h4Kα_le.trans_lt (by simpa using Real.exp_lt_exp.mpr (show -4 * u < 0 by linarith))
  have h2Kα_lt1 : 2 * (K : ℝ) * α < 1 := by linarith [show 0 < 2 * (K : ℝ) * α by positivity]
  rw [changePointMeasure_top] at harl
  obtain ⟨m, hA_pos, hB_le⟩ := exists_block_false_alarm_le hτ.measurable' hα hK1 h2Kα_lt1 harl
  rw [Nat.succ_mul] at hB_le
  obtain ⟨p, q, hq_val, hbin_le, h1p_le⟩ :=
    block_binaryKL_and_delay_le P hg θ hτ hW_top (m * K) K hA_pos
  have hK2_le_W : (K : ℝ) / 2 ≤ W := by
    by_contra! hW_lt
    have hp_gt : 1 / 2 < (p : ℝ) := by nlinarith
    have hq_le : (q : ℝ) ≤ 2 * (K : ℝ) * α := hq_val ▸ (div_le_iff₀ hA_pos).mpr hB_le
    have hq_lt1 : (q : ℝ) < 1 := hq_le.trans_lt h2Kα_lt1
    have hKD_ne_top : (K : ℝ≥0∞) * klDiv (confusionMeasure P g θ) (confusionMeasure P g 0) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) hkl_fin
    rcases (unitInterval.nonneg q).eq_or_lt with hq0 | hq_pos
    · have hp_nz : p ≠ 0 := fun h ↦ by have : (p : ℝ) = 0 := congrArg Subtype.val h; linarith
      rw [show q = 0 from Subtype.ext hq0.symm, binaryKL_zero_right,
        ite_eq_right_iff.mpr fun h ↦ (hp_nz h).elim, top_le_iff] at hbin_le
      exact hKD_ne_top hbin_le
    · rw [binaryKL_of_pos_of_lt_one p hq_pos hq_lt1] at hbin_le
      have hreal_le := (ENNReal.ofReal_le_iff_le_toReal hKD_ne_top).mp hbin_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal_le
      have hdiv_ge : Real.exp (4 * u) ≤ (p : ℝ) / q := by
        calc Real.exp (4 * u) = 1 / Real.exp (-4 * u) := by rw [one_div, ← Real.exp_neg]; ring_nf
          _ ≤ 1 / (4 * (K : ℝ) * α) := one_div_le_one_div_of_le (by positivity) h4Kα_le
          _ = (1 / 2) / (2 * (K : ℝ) * α) := by ring
          _ ≤ (p : ℝ) / q := div_le_div₀ (by positivity) hp_gt.le hq_pos hq_le
      have hlog_ge : 4 * u ≤ Real.log ((p : ℝ) / q) :=
        (Real.log_exp (4 * u)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hdiv_ge)
      have hterm1 : 2 * u ≤ (p : ℝ) * Real.log ((p : ℝ) / q) := by nlinarith
      have hterm2 : -1 ≤ (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) := by
        rcases (unitInterval.le_one p).eq_or_lt with hp1 | hp_lt1
        · simp [hp1]
        · have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt1
          have hge : 1 - (p : ℝ) ≤ (1 - (p : ℝ)) / (1 - q) :=
            (le_div_iff₀ (sub_pos.mpr hq_lt1)).mpr (by nlinarith)
          exact (mul_log_ge_neg_one h1p_pos).trans
            (mul_le_mul_of_nonneg_left (Real.log_le_log h1p_pos hge) h1p_pos.le)
      linarith
  have htarget : (1 / 24) * (Real.log (1 / α) / D) ≤ W :=
    (show (1 / 24) * (Real.log (1 / α) / D) = (u / (2 * D)) / 2 by dsimp [u]; ring).trans_le
      (by linarith)
  exact (ENNReal.ofReal_le_ofReal htarget).trans_eq (ENNReal.ofReal_toReal hW_top)

/-- **Asymptotic Lorden information lower bound**: for any family `τ` of
`classifierFiltration g hg`-stopping times with ARL $\ge 1 / \alpha$ on $(0, 1)$, the Lorden delay
is eventually at least $c \cdot \log(1 / \alpha) / D(\mathbf{p}_\theta \Vert \mathbf{p}_0)$. -/
theorem eventually_lordenDetectionDelay_ge_log_div_klDiv (P : Fin (L + 1) → Measure 𝒳)
    [∀ m, IsProbabilityMeasure (P m)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (θ : Fin (L + 1))
    (hkl_fin : klDiv (confusionMeasure P g θ) (confusionMeasure P g 0) ≠ ⊤)
    (hkl_pos : 0 < (klDiv (confusionMeasure P g θ) (confusionMeasure P g 0)).toReal)
    {τ : ℝ → (ℕ → 𝒳) → WithTop ℕ}
    (hτ : ∀ α ∈ Set.Ioo (0 : ℝ) 1, IsStoppingTime (classifierFiltration g hg) (τ α))
    (harl : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 / α) ≤ ∫⁻ X, ENat.toENNReal (τ α X) ∂(changePointMeasure P ⊤ θ)) :
    ∃ c > (0 : ℝ), ∀ᶠ α in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (c *
          (Real.log (1 / α) / (klDiv (confusionMeasure P g θ) (confusionMeasure P g 0)).toReal)) ≤
        lordenDetectionDelay P (classifierFiltration g hg) θ (τ α) := by
  set D := (klDiv (confusionMeasure P g θ) (confusionMeasure P g 0)).toReal
  let M : ℝ := max (max 3 (2 * D)) (Real.log (4 / D))
  refine ⟨1 / 24, by norm_num, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
    (Real.exp_pos (-6 * M)))] with α hα
  have hα01 : α ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hα.1, hα.2.trans_le ((min_le_left _ _).trans (by norm_num))⟩
  have hinv_gt : Real.exp (6 * M) < 1 / α := by
    rw [lt_one_div (Real.exp_pos _) hα.1, one_div, ← Real.exp_neg, show -(6 * M) = -6 * M by ring]
    exact hα.2.trans_le (min_le_right _ _)
  have hlog_gt : 6 * M < Real.log (1 / α) :=
    (Real.log_exp (6 * M)).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hinv_gt)
  exact lordenDetectionDelay_ge_of_arl P hg θ hkl_fin hkl_pos hα.1
    (by dsimp [M] at hlog_gt; linarith) (hτ α hα01) (harl α hα01)

end LordenLowerBound

/-! ### Part 3: Quadratic-margin KL sufficiency and concrete binary optimality instance -/

section OptimalityInSomeCases
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}

/-- Finite `chiSqDiv` upper bounds
`(klDiv (confusionMeasure P g θ) (confusionMeasure P g 0)).toReal`. -/
theorem toReal_klDiv_confusionMeasure_le_toReal_chiSqDiv (P : Fin (L + 1) → Measure 𝒳)
    (g : 𝒳 → Fin (L + 1)) {θ : Fin (L + 1)} [IsProbabilityMeasure (P 0)]
    [IsProbabilityMeasure (P θ)]
    (hchi : chiSqDiv (confusionMeasure P g θ) (confusionMeasure P g 0) ≠ ⊤) :
    (klDiv (confusionMeasure P g θ) (confusionMeasure P g 0)).toReal ≤
      (chiSqDiv (confusionMeasure P g θ) (confusionMeasure P g 0)).toReal :=
  ENNReal.toReal_mono hchi (klDiv_le_chiSqDiv _ _)

/-- **Non-asymptotic $\Delta_\theta^2$ Lorden delay lower bound** under
$D(\mathbf{p}_\theta \Vert \mathbf{p}_0) \le \Delta_\theta^2$. -/
theorem lordenDetectionDelay_ge_of_arl_of_klDiv_le_sq_gap (P : Fin (L + 1) → Measure 𝒳)
    [∀ m, IsProbabilityMeasure (P m)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (θ : Fin (L + 1))
    (hkl_fin : klDiv (confusionMeasure P g θ) (confusionMeasure P g 0) ≠ ⊤)
    (hkl_pos : 0 < (klDiv (confusionMeasure P g θ) (confusionMeasure P g 0)).toReal)
    (hkl_le : (klDiv (confusionMeasure P g θ) (confusionMeasure P g 0)).toReal ≤
      confusionNullGap P g θ ^ 2) {α : ℝ} (hα : 0 < α)
    (hα_small : max (max 3 (2 * (klDiv (confusionMeasure P g θ) (confusionMeasure P g 0)).toReal))
      (Real.log (4 / (klDiv (confusionMeasure P g θ) (confusionMeasure P g 0)).toReal)) ≤
        (1 / 6) * Real.log (1 / α))
    {τ : (ℕ → 𝒳) → WithTop ℕ} (hτ : IsStoppingTime (classifierFiltration g hg) τ)
    (harl : ENNReal.ofReal (1 / α) ≤ ∫⁻ X, ENat.toENNReal (τ X) ∂(changePointMeasure P ⊤ θ)) :
    ENNReal.ofReal ((1 / 24) * (Real.log (1 / α) / confusionNullGap P g θ ^ 2)) ≤
      lordenDetectionDelay P (classifierFiltration g hg) θ τ := by
  have hlog_nn : 0 ≤ Real.log (1 / α) := by
    linarith [(le_max_left _ _).trans ((le_max_left _ _).trans hα_small)]
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hlog_nn hkl_pos hkl_le) (by norm_num))).trans
    (lordenDetectionDelay_ge_of_arl P hg θ hkl_fin hkl_pos hα hα_small hτ harl)

/-- **Asymptotic $\Delta_\theta^2$ Lorden delay lower bound** under
$0 < D(\mathbf{p}_\theta \Vert \mathbf{p}_0) \le \Delta_\theta^2$. -/
theorem eventually_lordenDetectionDelay_ge_log_div_sq_gap (P : Fin (L + 1) → Measure 𝒳)
    [∀ m, IsProbabilityMeasure (P m)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (θ : Fin (L + 1))
    (hkl_fin : klDiv (confusionMeasure P g θ) (confusionMeasure P g 0) ≠ ⊤)
    (hkl_pos : 0 < (klDiv (confusionMeasure P g θ) (confusionMeasure P g 0)).toReal)
    (hkl_le : (klDiv (confusionMeasure P g θ) (confusionMeasure P g 0)).toReal ≤
      confusionNullGap P g θ ^ 2) {τ : ℝ → (ℕ → 𝒳) → WithTop ℕ}
    (hτ : ∀ α ∈ Set.Ioo (0 : ℝ) 1, IsStoppingTime (classifierFiltration g hg) (τ α))
    (harl : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 / α) ≤ ∫⁻ X, ENat.toENNReal (τ α X) ∂(changePointMeasure P ⊤ θ)) :
    ∃ c > (0 : ℝ), ∀ᶠ α in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (c * (Real.log (1 / α) / confusionNullGap P g θ ^ 2)) ≤
        lordenDetectionDelay P (classifierFiltration g hg) θ (τ α) := by
  obtain ⟨c, hc, hev⟩ :=
    eventually_lordenDetectionDelay_ge_log_div_klDiv P hg θ hkl_fin hkl_pos hτ harl
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with α hα hα01
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (Real.log_nonneg ((one_le_div hα01.1).mpr hα01.2.le)) hkl_pos hkl_le) hc.le)).trans hα

/-- Concrete binary ($L = 1$) distribution tuple on `Fin 2` with
$\mathbf{p}_0 = [1 - e^{-1}, e^{-1}]$ and $\mathbf{p}_1 = [1 / 10, 9 / 10]$. -/
noncomputable def lordenOptimalityTuple : Fin 2 → Measure (Fin 2)
  | 0 => ENNReal.ofReal (1 - Real.exp (-1)) • Measure.dirac 0 +
      ENNReal.ofReal (Real.exp (-1)) • Measure.dirac 1
  | 1 => ENNReal.ofReal (1 / 10 : ℝ) • Measure.dirac 0 +
      ENNReal.ofReal (9 / 10 : ℝ) • Measure.dirac 1
theorem lordenOptimalityTuple_zero :
    lordenOptimalityTuple 0 = ENNReal.ofReal (1 - Real.exp (-1)) • Measure.dirac 0 +
      ENNReal.ofReal (Real.exp (-1)) • Measure.dirac 1 := rfl
theorem lordenOptimalityTuple_one :
    lordenOptimalityTuple 1 = ENNReal.ofReal (1 / 10 : ℝ) • Measure.dirac 0 +
      ENNReal.ofReal (9 / 10 : ℝ) • Measure.dirac 1 := rfl

private lemma exp_neg_one_lt_two_fifths : Real.exp (-1) < 2 / 5 := by
  have he : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  rw [Real.exp_neg]; exact (inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by simpa using he)

/-- Both components of `lordenOptimalityTuple` are probability measures on `Fin 2`. -/
instance instIsProbabilityMeasureLordenOptimalityTuple (θ : Fin 2) :
    IsProbabilityMeasure (lordenOptimalityTuple θ) := by
  constructor; have h1 : Real.exp (-1) ≤ 1 := exp_neg_one_lt_two_fifths.le.trans (by norm_num)
  fin_cases θ
  · simp only [Fin.zero_eta, lordenOptimalityTuple_zero, add_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr h1) (Real.exp_pos _).le,
      sub_add_cancel, ENNReal.ofReal_one]
  · simp only [Fin.mk_one, lordenOptimalityTuple_one, add_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one]; rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

@[simp] private lemma confusionMeasure_lordenOptimalityTuple_id (θ : Fin 2) :
    confusionMeasure lordenOptimalityTuple id θ = lordenOptimalityTuple θ := by
  rw [confusionMeasure_def, Measure.map_id]
private lemma lordenOptimalityTuple_real_zero_zero :
    (lordenOptimalityTuple 0).real {0} = 1 - Real.exp (-1) := by
  have h1 : 0 ≤ 1 - Real.exp (-1) :=
    sub_nonneg.mpr (exp_neg_one_lt_two_fifths.le.trans (by norm_num))
  simp [lordenOptimalityTuple_zero, measureReal_def, h1]
private lemma lordenOptimalityTuple_real_zero_one :
    (lordenOptimalityTuple 0).real {1} = Real.exp (-1) := by
  simp [lordenOptimalityTuple_zero, measureReal_def, (Real.exp_pos (-1)).le]
private lemma lordenOptimalityTuple_real_one_zero :
    (lordenOptimalityTuple 1).real {0} = 1 / 10 := by
  simp [lordenOptimalityTuple_one, measureReal_def]
private lemma lordenOptimalityTuple_real_one_one :
    (lordenOptimalityTuple 1).real {1} = 9 / 10 := by
  simp [lordenOptimalityTuple_one, measureReal_def]; norm_num

/-- The identity classifier `id : Fin 2 → Fin 2` is separable for `lordenOptimalityTuple`. -/
theorem isSeparableClassifier_lordenOptimalityTuple :
    IsSeparableClassifier lordenOptimalityTuple id := by
  rw [isSeparableClassifier_iff]; intro (θ : Fin 2) (m : Fin 2) hm
  rw [← confusionMeasure_real_singleton (L := 1) _ measurable_id,
    ← confusionMeasure_real_singleton (L := 1) _ measurable_id,
    confusionMeasure_lordenOptimalityTuple_id]
  fin_cases θ <;> fin_cases m
  · exact (hm rfl).elim
  · change (lordenOptimalityTuple 0).real {1} < (lordenOptimalityTuple 0).real {0}
    rw [lordenOptimalityTuple_real_zero_one, lordenOptimalityTuple_real_zero_zero]
    linarith [exp_neg_one_lt_two_fifths]
  · change (lordenOptimalityTuple 1).real {0} < (lordenOptimalityTuple 1).real {1}
    rw [lordenOptimalityTuple_real_one_zero, lordenOptimalityTuple_real_one_one]; norm_num
  · exact (hm rfl).elim

/-- `lordenOptimalityTuple` belongs to `distinguishableSet {id}`. -/
theorem lordenOptimalityTuple_mem_distinguishableSet :
    lordenOptimalityTuple ∈ distinguishableSet {(id : Fin 2 → Fin 2)} :=
  ⟨instIsProbabilityMeasureLordenOptimalityTuple, id, Set.mem_singleton id, measurable_id,
    isSeparableClassifier_lordenOptimalityTuple⟩

/-- The post-change separability margin $\Delta_1$ of `lordenOptimalityTuple` equals $4 / 5$. -/
@[simp, grind =] theorem confusionNullGap_lordenOptimalityTuple_one :
    confusionNullGap lordenOptimalityTuple id 1 = 4 / 5 := by
  rw [confusionNullGap_def, ← confusionMeasure_real_singleton _ measurable_id,
    ← confusionMeasure_real_singleton _ measurable_id, confusionMeasure_lordenOptimalityTuple_id,
    lordenOptimalityTuple_real_one_one, lordenOptimalityTuple_real_one_zero]; norm_num

private lemma klDiv_lordenOptimalityTuple_eq :
    klDiv (lordenOptimalityTuple 1) (lordenOptimalityTuple 0) =
      ENNReal.ofReal ((1 / 10 : ℝ) * Real.log ((1 / 10 : ℝ) / (1 - Real.exp (-1))) +
        (9 / 10 : ℝ) * Real.log ((9 / 10 : ℝ) / Real.exp (-1))) := by
  have hν : ∀ x : Fin 2, lordenOptimalityTuple 0 {x} ≠ 0 := fun x h0 ↦ by
    fin_cases x
    · rw [Fin.zero_eta] at h0
      have hr := lordenOptimalityTuple_real_zero_zero
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hr
      linarith [exp_neg_one_lt_two_fifths]
    · rw [Fin.mk_one] at h0
      have hr := lordenOptimalityTuple_real_zero_one
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hr
      linarith [Real.exp_pos (-1)]
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν, Fin.sum_univ_two, probReal_univ, probReal_univ,
    add_sub_cancel_right, lordenOptimalityTuple_real_zero_zero, lordenOptimalityTuple_real_zero_one,
    lordenOptimalityTuple_real_one_zero, lordenOptimalityTuple_real_one_one]

/-- The relative entropy `klDiv (lordenOptimalityTuple 1) (lordenOptimalityTuple 0)` is finite. -/
theorem klDiv_lordenOptimalityTuple_ne_top :
    klDiv (lordenOptimalityTuple 1) (lordenOptimalityTuple 0) ≠ ⊤ := by
  rw [klDiv_lordenOptimalityTuple_eq]; exact ENNReal.ofReal_ne_top
/-- `(klDiv (lordenOptimalityTuple 1) (lordenOptimalityTuple 0)).toReal` is strictly positive. -/
theorem toReal_klDiv_lordenOptimalityTuple_pos :
    0 < (klDiv (lordenOptimalityTuple 1) (lordenOptimalityTuple 0)).toReal := by
  refine ENNReal.toReal_pos ?_ klDiv_lordenOptimalityTuple_ne_top
  rw [ne_eq, klDiv_eq_zero_iff]
  exact isSeparableClassifier_lordenOptimalityTuple.measure_ne (by decide)

/-- For `lordenOptimalityTuple`, $D(\mathbf{p}_1 \Vert \mathbf{p}_0) \le \Delta_1^2 = (4 / 5)^2$. -/
theorem toReal_klDiv_lordenOptimalityTuple_le_sq_gap :
    (klDiv (lordenOptimalityTuple 1) (lordenOptimalityTuple 0)).toReal ≤
      confusionNullGap lordenOptimalityTuple id 1 ^ 2 := by
  rw [klDiv_lordenOptimalityTuple_eq, confusionNullGap_lordenOptimalityTuple_one]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal ?_)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  have h1e_gt : (3 / 5 : ℝ) < 1 - Real.exp (-1) := by linarith [exp_neg_one_lt_two_fifths]
  have hratio_lt : (1 / 10 : ℝ) / (1 - Real.exp (-1)) < 1 / 6 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hexp7 : Real.exp 7 < (6 : ℝ) ^ 4 := by
    have he_lt : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc Real.exp 7 = Real.exp ((7 : ℕ) * 1) := by norm_num
      _ = Real.exp 1 ^ 7 := Real.exp_nat_mul 1 7
      _ < (2.72 : ℝ) ^ 7 := pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
      _ < (6 : ℝ) ^ 4 := by norm_num
  have hlog6_gt : (7 / 4 : ℝ) < Real.log 6 := by
    have h := Real.log_lt_log (Real.exp_pos 7) hexp7
    rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at h; linarith
  have hlog_first : Real.log ((1 / 10 : ℝ) / (1 - Real.exp (-1))) < -7 / 4 :=
    (Real.log_lt_log (div_pos (by norm_num) (by linarith)) hratio_lt).trans
      (by rw [one_div, Real.log_inv]; linarith)
  have hlog_second : Real.log ((9 / 10 : ℝ) / Real.exp (-1)) ≤ 9 / 10 := by
    rw [Real.exp_neg, div_inv_eq_mul, Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
  linarith

/-- **Asymptotic Lorden optimality on `lordenOptimalityTuple`**: on `lordenOptimalityTuple`, every
family `τ` of `onlineFiltration (Fin 2)`-stopping times with ARL
$\mathbb{E}_\infty[\tau_\alpha] \ge 1 / \alpha$ on $(0, 1)$ satisfies
`lordenDetectionDelay ≥ c * (log (1 / α) / Δ_1^2)` as $\alpha \to 0^+$. -/
theorem proposition_4_3_lorden_optimality {τ : ℝ → (ℕ → Fin 2) → WithTop ℕ}
    (hτ : ∀ α ∈ Set.Ioo (0 : ℝ) 1, IsStoppingTime (onlineFiltration (Fin 2)) (τ α))
    (harl : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / α) ≤
        ∫⁻ X, ENat.toENNReal (τ α X) ∂(changePointMeasure lordenOptimalityTuple ⊤ 1)) :
    ∃ c > (0 : ℝ), ∀ᶠ α in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (c * (Real.log (1 / α) / confusionNullGap lordenOptimalityTuple id 1 ^ 2)) ≤
        lordenDetectionDelay lordenOptimalityTuple (onlineFiltration (Fin 2)) 1 (τ α) := by
  simpa only [← classifierFiltration_id] using
    eventually_lordenDetectionDelay_ge_log_div_sq_gap lordenOptimalityTuple measurable_id 1
      (by simpa using klDiv_lordenOptimalityTuple_ne_top)
      (by simpa using toReal_klDiv_lordenOptimalityTuple_pos)
      (by simpa using toReal_klDiv_lordenOptimalityTuple_le_sq_gap)
      (by simpa only [classifierFiltration_id] using hτ) harl

end OptimalityInSomeCases

end Papers.arxiv_2603_20135
