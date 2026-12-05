module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selim Gatti, "Assessing model calibration
   with boosting trees", arXiv:2606.08084v2, https://arxiv.org/abs/2606.08084. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08084.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Strong Calibration Property

Equivalent characterizations, integrability and $L^2$ orthogonality properties, and law
invariance for strong model calibration from Section 2.1–2.2 of Selim Gatti, *Assessing model
calibration with boosting trees* (`arXiv:2606.08084v2`, 2026).

## Main results

* `Papers.arxiv_2606_08084.trueCondMean_ae_eq_condExp`: identification of `trueCondMean` with
  `P[Y | m𝓧.comap X]`.
* `Papers.arxiv_2606_08084.isCalibrated_iff_ae_eq_trueCondMean`,
  `Papers.arxiv_2606_08084.isCalibrated_iff_ae_eq_map_trueCondMean`: a.e. and pushforward-a.e.
  equivalence between `μhat` being strongly calibrated and `μhat = trueCondMean P X Y`.
* `Papers.arxiv_2606_08084.IsCalibrated.integrable_comp`,
  `Papers.arxiv_2606_08084.IsCalibrated.memLp_comp`: `L^1` and `L^2` regularity of `μhat ∘ X`.
* `Papers.arxiv_2606_08084.isCalibrated_iff_setIntegral`,
  `Papers.arxiv_2606_08084.isCalibrated_iff_setIntegral_preimage`,
  `Papers.arxiv_2606_08084.isCalibrated_iff_integral_indicator_mul`: set-integral and
  indicator-product characterizations of strong calibration (Eq. `(2.1)`).
* `Papers.arxiv_2606_08084.integral_sub_mul_eq_zero_of_isCalibrated`,
  `Papers.arxiv_2606_08084.isCalibrated_iff_integral_mul_of_integrable`,
  `Papers.arxiv_2606_08084.isCalibrated_iff_integral_mul_integrable`: `L^1` test-function
  characterizations of strong calibration (Proposition 2.2).
* `Papers.arxiv_2606_08084.isCalibrated_iff_integral_mul_unguarded`,
  `Papers.arxiv_2606_08084.isCalibrated_iff_integral_mul`,
  `Papers.arxiv_2606_08084.sq_integral_sub_eq_add_of_isCalibrated`,
  `Papers.arxiv_2606_08084.sq_integral_sub_le_of_isCalibrated`: `L^2` test-function variants,
  Pythagorean orthogonal projection identity, and `L^2` risk minimization (Remark following
  Proposition 2.2).
* `Papers.arxiv_2606_08084.isCalibrated_iff_of_map_eq`: law invariance of strong calibration.

## Source correspondence

* Section 2.1 (`Manuscript.tex:207-210`): `trueCondMean_ae_eq_condExp`,
  `isCalibrated_trueCondMean`.
* Definition 2.1 (`\label{def calibration}`, `Manuscript.tex:221-227`):
  `isCalibrated_iff_ae_eq_trueCondMean`, `isCalibrated_iff_ae_eq_map_trueCondMean`.
* Eq. `(2.1)` (`\label{cond exp calibration}`, `Manuscript.tex:229-232`):
  `isCalibrated_iff_setIntegral`, `isCalibrated_iff_setIntegral_preimage`,
  `isCalibrated_iff_integral_indicator_mul`.
* Proposition 2.2 (`\label{prop equiv cal}`, `Manuscript.tex:234-242` and Appendix A,
  `Manuscript.tex:1901-1937`): `integral_sub_mul_eq_zero_of_isCalibrated`,
  `isCalibrated_iff_integral_mul_of_integrable`, `isCalibrated_iff_integral_mul_integrable`.
* Remark (`Manuscript.tex:243-245`): `IsCalibrated.memLp_comp`,
  `isCalibrated_iff_integral_mul_unguarded`, `isCalibrated_iff_integral_mul`,
  `sq_integral_sub_eq_add_of_isCalibrated`, `sq_integral_sub_le_of_isCalibrated`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2606_08084

private noncomputable def truncFun {𝓧 : Type*} (f : 𝓧 → ℝ) (n : ℕ) (x : 𝓧) : ℝ :=
  if |f x| ≤ (n : ℝ) then f x else 0

private lemma measurable_truncFun {𝓧 : Type*} [MeasurableSpace 𝓧] {f : 𝓧 → ℝ}
    (hf : Measurable f) (n : ℕ) : Measurable (truncFun f n) := by
  classical
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hf) measurable_const)
    hf measurable_const

private lemma abs_truncFun_le {𝓧 : Type*} (f : 𝓧 → ℝ) (n : ℕ) (x : 𝓧) :
    |truncFun f n x| ≤ (n : ℝ) := by
  dsimp [truncFun]
  split_ifs with h
  · exact h
  · simp

private lemma tendsto_truncFun {𝓧 : Type*} (f : 𝓧 → ℝ) (x : 𝓧) :
    Tendsto (fun n ↦ truncFun f n x) atTop (𝓝 (f x)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |f x|
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : |f x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  simp [truncFun, hle]

section CalibrationEquivalences

variable {Ω 𝓧 : Type*} [mΩ : MeasurableSpace Ω] [m𝓧 : MeasurableSpace 𝓧]
  {P : Measure Ω} {X : Ω → 𝓧} {Y : Ω → ℝ} {μhat : 𝓧 → ℝ}

/-- For measurable `X` and integrable `Y` under a finite measure `P`, the true conditional mean
`trueCondMean P X Y (X ω)` agrees `P`-almost surely with `P[Y | m𝓧.comap X]`. -/
theorem trueCondMean_ae_eq_condExp [IsFiniteMeasure P] (hX : Measurable X) (hY : Integrable Y P) :
    (fun ω ↦ trueCondMean P X Y (X ω)) =ᵐ[P] P[Y | m𝓧.comap X] := by
  have h := condExp_ae_eq_integral_condDistrib' (μ := P) hX hY
  refine EventuallyEq.trans ?_ h.symm
  exact Eventually.of_forall fun ω ↦ trueCondMean_apply P X Y (X ω)

/-- Under a finite measure `P`, for measurable `X` and integrable `Y`, the true conditional mean
`trueCondMean P X Y` is calibrated for `(Y, X)` under `P`. -/
theorem isCalibrated_trueCondMean [IsFiniteMeasure P] (hX : Measurable X) (hY : Integrable Y P) :
    IsCalibrated P X Y (trueCondMean P X Y) :=
  isCalibrated_iff.mpr
    ⟨inferInstance, hX, hY, measurable_trueCondMean P X Y, trueCondMean_ae_eq_condExp hX hY⟩

/-- Calibration of `μhat` is equivalent to measurability of `μhat` together with `P`-almost sure
equality `μhat (X ω) = trueCondMean P X Y (X ω)`. -/
theorem isCalibrated_iff_ae_eq_trueCondMean [IsFiniteMeasure P] (hX : Measurable X)
    (hY : Integrable Y P) :
    IsCalibrated P X Y μhat ↔
      Measurable μhat ∧ (fun ω ↦ μhat (X ω)) =ᵐ[P] fun ω ↦ trueCondMean P X Y (X ω) := by
  have h := trueCondMean_ae_eq_condExp (P := P) hX hY
  exact ⟨fun hcal ↦ ⟨hcal.measurable, hcal.ae_eq_condExp.trans h.symm⟩,
    fun ⟨hμ, hae⟩ ↦ isCalibrated_iff.mpr ⟨inferInstance, hX, hY, hμ, hae.trans h⟩⟩

/-- Calibration of `μhat` is equivalent to measurability of `μhat` together with
`(P.map X)`-almost everywhere equality `μhat =ᵐ[P.map X] trueCondMean P X Y`. -/
theorem isCalibrated_iff_ae_eq_map_trueCondMean [IsFiniteMeasure P] (hX : Measurable X)
    (hY : Integrable Y P) :
    IsCalibrated P X Y μhat ↔ Measurable μhat ∧ μhat =ᵐ[P.map X] trueCondMean P X Y := by
  rw [isCalibrated_iff_ae_eq_trueCondMean hX hY]
  refine and_congr_right fun hμ ↦ ?_
  have hset : MeasurableSet {x : 𝓧 | μhat x = trueCondMean P X Y x} :=
    measurableSet_eq_fun hμ (measurable_trueCondMean P X Y)
  change (∀ᵐ ω ∂P, μhat (X ω) = trueCondMean P X Y (X ω)) ↔
    ∀ᵐ x ∂P.map X, μhat x = trueCondMean P X Y x
  rw [ae_map_iff hX.aemeasurable hset]

/-- Any calibrated regression function satisfies `Integrable (μhat ∘ X) P`. -/
theorem IsCalibrated.integrable_comp (h : IsCalibrated P X Y μhat) :
    Integrable (μhat ∘ X) P :=
  integrable_condExp.congr h.ae_eq_condExp.symm

/-- If `Y ∈ L²(P)` and `μhat` is calibrated for `(Y, X)` under `P`, then `μhat ∘ X ∈ L²(P)`. -/
theorem IsCalibrated.memLp_comp (hY : MemLp Y 2 P) (h : IsCalibrated P X Y μhat) :
    MemLp (μhat ∘ X) 2 P := by
  have := h.isFiniteMeasure
  have hae := hY.condExpL2_ae_eq_condExp' (𝕜 := ℝ) h.measurable_X.comap_le h.integrable_Y
  exact ((Lp.memLp _).ae_eq hae).ae_eq h.ae_eq_condExp.symm

/-- Measure-theoretic set-integral characterization of calibration: `μhat` is calibrated iff it is
measurable, `μhat ∘ X` is integrable, and `∫ ω in S, Y ω ∂P = ∫ ω in S, μhat (X ω) ∂P` for all
`σ(X)`-measurable sets `S`. -/
theorem isCalibrated_iff_setIntegral [IsFiniteMeasure P] (hX : Measurable X) (hY : Integrable Y P) :
    IsCalibrated P X Y μhat ↔
      Measurable μhat ∧ Integrable (μhat ∘ X) P ∧
        ∀ S : Set Ω, MeasurableSet[m𝓧.comap X] S →
          ∫ ω in S, Y ω ∂P = ∫ ω in S, μhat (X ω) ∂P := by
  constructor
  · intro hcal
    refine ⟨hcal.measurable, hcal.integrable_comp, fun S hS ↦ ?_⟩
    rw [← setIntegral_condExp hX.comap_le hY hS]
    exact setIntegral_congr_ae (hX.comap_le S hS) (hcal.ae_eq_condExp.symm.mono fun ω hω _ ↦ hω)
  · rintro ⟨hμ, hint, hS⟩
    refine isCalibrated_iff.mpr ⟨inferInstance, hX, hY, hμ, ?_⟩
    refine ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hY
      (fun S _ _ ↦ hint.integrableOn) (fun S hSm _ ↦ (hS S hSm).symm) ?_
    exact (hμ.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable.aestronglyMeasurable

/-- Preimage set-integral characterization of calibration: `μhat` is calibrated iff it is
measurable, `μhat ∘ X` is integrable, and `∫ ω in X ⁻¹' A, Y ω ∂P = ∫ ω in X ⁻¹' A, μhat (X ω) ∂P`
for every measurable `A : Set 𝓧`. -/
theorem isCalibrated_iff_setIntegral_preimage [IsFiniteMeasure P] (hX : Measurable X)
    (hY : Integrable Y P) :
    IsCalibrated P X Y μhat ↔
      Measurable μhat ∧ Integrable (μhat ∘ X) P ∧
        ∀ A : Set 𝓧, MeasurableSet A →
          ∫ ω in X ⁻¹' A, Y ω ∂P = ∫ ω in X ⁻¹' A, μhat (X ω) ∂P := by
  rw [isCalibrated_iff_setIntegral hX hY]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h A hA
    exact h (X ⁻¹' A) ⟨A, hA, rfl⟩
  · rintro h S ⟨A, hA, rfl⟩
    exact h A hA

/-- Indicator-product characterization of calibration: `𝔼[Y * 𝟙_S] = 𝔼[μhat(X) * 𝟙_S]` for all
`σ(X)`-measurable sets `S`. -/
theorem isCalibrated_iff_integral_indicator_mul [IsFiniteMeasure P] (hX : Measurable X)
    (hY : Integrable Y P) :
    IsCalibrated P X Y μhat ↔
      Measurable μhat ∧ Integrable (μhat ∘ X) P ∧
        ∀ S : Set Ω, MeasurableSet[m𝓧.comap X] S →
          ∫ ω, Y ω * S.indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
            ∫ ω, μhat (X ω) * S.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
  rw [isCalibrated_iff_setIntegral hX hY]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun S hS ↦ ?_
  have hSm : MeasurableSet S := hX.comap_le S hS
  have hind₁ : (fun ω ↦ Y ω * S.indicator (fun _ ↦ (1 : ℝ)) ω) = S.indicator Y := by
    ext ω; by_cases hω : ω ∈ S <;> simp [hω]
  have hind₂ : (fun ω ↦ μhat (X ω) * S.indicator (fun _ ↦ (1 : ℝ)) ω) =
      S.indicator (μhat ∘ X) := by
    ext ω; by_cases hω : ω ∈ S <;> simp [hω]
  rw [hind₁, hind₂, integral_indicator hSm, integral_indicator hSm]
  rfl

/-- Orthogonality of calibrated residuals against any measurable `g(X)` for which the product
`(Y - μhat(X)) * g(X)` is integrable (without requiring `g ∘ X ∈ L²(P)`). -/
theorem integral_sub_mul_eq_zero_of_isCalibrated [IsFiniteMeasure P] (hX : Measurable X)
    (hY : Integrable Y P) (hcal : IsCalibrated P X Y μhat) {g : 𝓧 → ℝ} (hg : Measurable g)
    (hint : Integrable (fun ω ↦ (Y ω - μhat (X ω)) * g (X ω)) P) :
    ∫ ω, (Y ω - μhat (X ω)) * g (X ω) ∂P = 0 := by
  let g_n := truncFun g
  have hgn_meas : ∀ n, Measurable (g_n n) := fun n ↦ measurable_truncFun hg n
  have hgnX_sm : ∀ n, StronglyMeasurable[m𝓧.comap X] (fun ω ↦ g_n n (X ω)) := fun n ↦
    ((hgn_meas n).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hgnX_bdd : ∀ n ω, ‖g_n n (X ω)‖ ≤ (n : ℝ) := fun n ω ↦ by
    simpa [Real.norm_eq_abs] using abs_truncFun_le g n (X ω)
  have hgnX_int_Y : ∀ n, Integrable (fun ω ↦ g_n n (X ω) * Y ω) P := fun n ↦
    hY.bdd_mul ((hgnX_sm n).mono hX.comap_le).aestronglyMeasurable
      (Eventually.of_forall (hgnX_bdd n))
  have hgnX_int_μ : ∀ n, Integrable (fun ω ↦ g_n n (X ω) * μhat (X ω)) P := fun n ↦
    hcal.integrable_comp.bdd_mul ((hgnX_sm n).mono hX.comap_le).aestronglyMeasurable
      (Eventually.of_forall (hgnX_bdd n))
  have hF_zero : ∀ n, ∫ ω, (Y ω - μhat (X ω)) * g_n n (X ω) ∂P = 0 := by
    intro n
    have hp : P[(fun ω ↦ g_n n (X ω) * Y ω) | m𝓧.comap X] =ᵐ[P]
        fun ω ↦ g_n n (X ω) * P[Y | m𝓧.comap X] ω :=
      condExp_mul_of_stronglyMeasurable_left (hgnX_sm n) (hgnX_int_Y n) hY
    have hEY : ∫ ω, g_n n (X ω) * Y ω ∂P = ∫ ω, g_n n (X ω) * μhat (X ω) ∂P := by
      calc
        ∫ ω, g_n n (X ω) * Y ω ∂P
            = ∫ ω, P[(fun ω' ↦ g_n n (X ω') * Y ω') | m𝓧.comap X] ω ∂P :=
              (integral_condExp hX.comap_le).symm
        _ = ∫ ω, g_n n (X ω) * P[Y | m𝓧.comap X] ω ∂P := integral_congr_ae hp
        _ = ∫ ω, g_n n (X ω) * μhat (X ω) ∂P := by
              refine integral_congr_ae ?_
              filter_upwards [hcal.ae_eq_condExp] with ω hω
              rw [hω]
    have hsplit : (fun ω ↦ (Y ω - μhat (X ω)) * g_n n (X ω)) =
        fun ω ↦ g_n n (X ω) * Y ω - g_n n (X ω) * μhat (X ω) := by
      ext ω; ring
    rw [hsplit, integral_sub (hgnX_int_Y n) (hgnX_int_μ n), hEY, sub_self]
  have hF_tendsto : Tendsto (fun n ↦ ∫ ω, (Y ω - μhat (X ω)) * g_n n (X ω) ∂P) atTop
      (𝓝 (∫ ω, (Y ω - μhat (X ω)) * g (X ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ ‖(Y ω - μhat (X ω)) * g (X ω)‖) ?_ hint.norm ?_ ?_
    · intro n
      have h_eq : (fun ω ↦ (Y ω - μhat (X ω)) * g_n n (X ω)) =
          fun ω ↦ g_n n (X ω) * Y ω - g_n n (X ω) * μhat (X ω) := by
        ext ω; ring
      rw [h_eq]
      exact ((hgnX_int_Y n).sub (hgnX_int_μ n)).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun ω ↦ ?_
      dsimp [g_n, truncFun]
      split_ifs
      · exact le_rfl
      · rw [mul_zero, abs_zero]; exact abs_nonneg _
    · filter_upwards with ω
      exact (continuous_const.mul continuous_id).tendsto _ |>.comp (tendsto_truncFun g (X ω))
  simp_rw [hF_zero] at hF_tendsto
  exact tendsto_nhds_unique hF_tendsto tendsto_const_nhds

/-- `L¹` test-function characterization of strong calibration: assuming `Y, μhat(X) ∈ L¹(P)` and
`μhat` is measurable, `μhat` is strongly calibrated for `(Y, X)` iff
`𝔼[(Y - μhat(X)) * g(X)] = 0` for all measurable `g` such that `(Y - μhat(X)) * g(X) ∈ L¹(P)`. -/
theorem isCalibrated_iff_integral_mul_of_integrable [IsFiniteMeasure P] (hX : Measurable X)
    (hY : Integrable Y P) (hμ : Measurable μhat) (hμ_int : Integrable (μhat ∘ X) P) :
    IsCalibrated P X Y μhat ↔
      ∀ g : 𝓧 → ℝ, Measurable g → Integrable (fun ω ↦ (Y ω - μhat (X ω)) * g (X ω)) P →
        ∫ ω, (Y ω - μhat (X ω)) * g (X ω) ∂P = 0 := by
  constructor
  · intro hcal g hg hint
    exact integral_sub_mul_eq_zero_of_isCalibrated hX hY hcal hg hint
  · intro htest
    rw [isCalibrated_iff_setIntegral_preimage hX hY]
    refine ⟨hμ, hμ_int, fun A hA ↦ ?_⟩
    let gA : 𝓧 → ℝ := A.indicator (fun _ ↦ 1)
    have hgA : Measurable gA := measurable_const.indicator hA
    have hind_eq : (fun ω ↦ (Y ω - μhat (X ω)) * gA (X ω)) =
        (X ⁻¹' A).indicator (fun ω ↦ Y ω - μhat (X ω)) := by
      ext ω
      dsimp [gA]
      by_cases hω : X ω ∈ A <;> simp [hω]
    have hint : Integrable (fun ω ↦ (Y ω - μhat (X ω)) * gA (X ω)) P := by
      rw [hind_eq]
      exact (hY.sub hμ_int).indicator (hX hA)
    have h_zero := htest gA hgA hint
    have hμX_int : Integrable (fun ω ↦ μhat (X ω)) P := hμ_int
    rw [hind_eq, integral_indicator (hX hA), integral_sub hY.integrableOn
      hμX_int.integrableOn, sub_eq_zero] at h_zero
    exact h_zero

/-- Bundled `L¹` test-function characterization of strong calibration: assuming `Y ∈ L¹(P)`,
`μhat` is strongly calibrated for `(Y, X)` iff `μhat` is measurable, `μhat(X) ∈ L¹(P)`, and
`𝔼[(Y - μhat(X)) * g(X)] = 0` for all measurable `g` such that `(Y - μhat(X)) * g(X) ∈ L¹(P)`. -/
theorem isCalibrated_iff_integral_mul_integrable [IsFiniteMeasure P] (hX : Measurable X)
    (hY : Integrable Y P) :
    IsCalibrated P X Y μhat ↔
      Measurable μhat ∧ Integrable (μhat ∘ X) P ∧
        ∀ g : 𝓧 → ℝ, Measurable g → Integrable (fun ω ↦ (Y ω - μhat (X ω)) * g (X ω)) P →
          ∫ ω, (Y ω - μhat (X ω)) * g (X ω) ∂P = 0 := by
  constructor
  · intro hcal
    refine ⟨hcal.measurable, hcal.integrable_comp, ?_⟩
    exact (isCalibrated_iff_integral_mul_of_integrable hX hY hcal.measurable
      hcal.integrable_comp).mp hcal
  · rintro ⟨hμ, hμ_int, htest⟩
    exact (isCalibrated_iff_integral_mul_of_integrable hX hY hμ hμ_int).mpr htest

/-- Unguarded `L²` test-function characterization of strong calibration: when `Y ∈ L²(P)`, `μhat`
is strongly calibrated iff `μhat` is measurable and `𝔼[(Y - μhat(X)) * g(X)] = 0` for all
measurable `g` with `g ∘ X ∈ L²(P)` (without assuming integrability of `(Y - μhat(X)) * g(X)` or
`μhat ∘ X ∈ L²(P)`). -/
theorem isCalibrated_iff_integral_mul_unguarded [IsFiniteMeasure P] (hX : Measurable X)
    (hY : MemLp Y 2 P) :
    IsCalibrated P X Y μhat ↔
      Measurable μhat ∧
        ∀ g : 𝓧 → ℝ, Measurable g → MemLp (g ∘ X) 2 P →
          ∫ ω, (Y ω - μhat (X ω)) * g (X ω) ∂P = 0 := by
  have hY_int : Integrable Y P := hY.integrable one_le_two
  constructor
  · intro hcal
    refine ⟨hcal.measurable, fun g hg hg_mem ↦ ?_⟩
    have hsub : MemLp (fun ω ↦ Y ω - μhat (X ω)) 2 P := hY.sub (hcal.memLp_comp hY)
    have hint : Integrable (fun ω ↦ (Y ω - μhat (X ω)) * g (X ω)) P :=
      hsub.integrable_mul hg_mem
    exact integral_sub_mul_eq_zero_of_isCalibrated hX hY_int hcal hg hint
  · rintro ⟨hμ, htest⟩
    let μ_n := truncFun μhat
    have hμn_meas : ∀ n, Measurable (μ_n n) := fun n ↦ measurable_truncFun hμ n
    have hμnX_bdd : ∀ n ω, ‖μ_n n (X ω)‖ ≤ (n : ℝ) := fun n ω ↦ by
      simpa [Real.norm_eq_abs] using abs_truncFun_le μhat n (X ω)
    have hμnX_mem : ∀ n, MemLp (fun ω ↦ μ_n n (X ω)) 2 P := fun n ↦
      MemLp.of_bound ((hμn_meas n).comp hX).aestronglyMeasurable (n : ℝ)
        (Eventually.of_forall (hμnX_bdd n))
    have h_int_sq_le : ∀ n, ∫ ω, μ_n n (X ω) ^ 2 ∂P ≤ ∫ ω, Y ω ^ 2 ∂P := by
      intro n
      have h_eq : (fun ω ↦ (Y ω - μ_n n (X ω)) * μ_n n (X ω)) =
          fun ω ↦ (Y ω - μhat (X ω)) * μ_n n (X ω) := by
        ext ω
        dsimp [μ_n, truncFun]
        split_ifs <;> ring
      have h_zero : ∫ ω, (Y ω - μ_n n (X ω)) * μ_n n (X ω) ∂P = 0 := by
        rw [h_eq]
        exact htest (μ_n n) (hμn_meas n) (hμnX_mem n)
      have hYμn : Integrable (fun ω ↦ Y ω * μ_n n (X ω)) P :=
        hY.integrable_mul (hμnX_mem n)
      have hμn_sq : Integrable (fun ω ↦ μ_n n (X ω) ^ 2) P :=
        (hμnX_mem n).integrable_sq
      have hY_sq : Integrable (fun ω ↦ Y ω ^ 2) P := hY.integrable_sq
      have h_split : (fun ω ↦ (Y ω - μ_n n (X ω)) * μ_n n (X ω)) =
          fun ω ↦ Y ω * μ_n n (X ω) - μ_n n (X ω) ^ 2 := by
        ext ω; ring
      rw [h_split, integral_sub hYμn hμn_sq, sub_eq_zero] at h_zero
      have h_amgm : ∫ ω, Y ω * μ_n n (X ω) ∂P ≤
          ∫ ω, (Y ω ^ 2 + μ_n n (X ω) ^ 2) / 2 ∂P := by
        refine integral_mono hYμn ((hY_sq.add hμn_sq).div_const 2) fun ω ↦ ?_
        nlinarith [sq_nonneg (Y ω - μ_n n (X ω))]
      rw [integral_div, integral_add hY_sq hμn_sq, ← h_zero] at h_amgm
      linarith
    have h_lint : ∫⁻ ω, ENNReal.ofReal (μhat (X ω) ^ 2) ∂P ≤
        ENNReal.ofReal (∫ ω, Y ω ^ 2 ∂P) := by
      have hF_meas : ∀ n, AEMeasurable (fun ω ↦ ENNReal.ofReal (μ_n n (X ω) ^ 2)) P := fun n ↦
        (((hμn_meas n).comp hX).pow_const 2).ennreal_ofReal.aemeasurable
      have hF_mono : ∀ᵐ ω ∂P, Monotone fun n ↦ ENNReal.ofReal (μ_n n (X ω) ^ 2) := by
        refine Eventually.of_forall fun ω m n hmn ↦ ENNReal.ofReal_le_ofReal ?_
        dsimp [μ_n, truncFun]
        split_ifs with hm hn hn
        · exact le_rfl
        · exfalso; exact hn (hm.trans (Nat.cast_le.mpr hmn))
        · rw [zero_pow two_ne_zero]; exact sq_nonneg _
        · exact le_rfl
      have hF_tendsto : ∀ᵐ ω ∂P,
          Tendsto (fun n ↦ ENNReal.ofReal (μ_n n (X ω) ^ 2)) atTop
            (𝓝 (ENNReal.ofReal (μhat (X ω) ^ 2))) := by
        refine Eventually.of_forall fun ω ↦ ?_
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        exact (continuous_pow 2).continuousAt.tendsto.comp (tendsto_truncFun μhat (X ω))
      have h_lim := lintegral_tendsto_of_tendsto_of_monotone hF_meas hF_mono hF_tendsto
      refine le_of_tendsto h_lim (Eventually.of_forall fun n ↦ ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal (hμnX_mem n).integrable_sq
        (Eventually.of_forall fun ω ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (h_int_sq_le n)
    have h_sq_int : Integrable (fun ω ↦ μhat (X ω) ^ 2) P := by
      refine ⟨((hμ.comp hX).pow_const 2).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      calc
        ∫⁻ ω, ‖μhat (X ω) ^ 2‖ₑ ∂P
            = ∫⁻ ω, ENNReal.ofReal (μhat (X ω) ^ 2) ∂P := by
              refine lintegral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
              dsimp only
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
        _ ≤ ENNReal.ofReal (∫ ω, Y ω ^ 2 ∂P) := h_lint
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hμX_mem : MemLp (μhat ∘ X) 2 P :=
      (memLp_two_iff_integrable_sq (hμ.comp hX).aestronglyMeasurable).mpr h_sq_int
    have hμX_int : Integrable (fun ω ↦ μhat (X ω)) P := hμX_mem.integrable one_le_two
    rw [isCalibrated_iff_setIntegral_preimage hX hY_int]
    refine ⟨hμ, hμX_int, fun A hA ↦ ?_⟩
    let gA : 𝓧 → ℝ := A.indicator (fun _ ↦ 1)
    have hgA : Measurable gA := measurable_const.indicator hA
    have hgA_bdd : ∀ ω, ‖gA (X ω)‖ ≤ (1 : ℝ) := fun ω ↦ by
      dsimp [gA]
      by_cases hω : X ω ∈ A <;> simp [hω]
    have hgA_mem : MemLp (gA ∘ X) 2 P :=
      MemLp.of_bound (hgA.comp hX).aestronglyMeasurable 1 (Eventually.of_forall hgA_bdd)
    have h_zero := htest gA hgA hgA_mem
    have hind_eq : (fun ω ↦ (Y ω - μhat (X ω)) * gA (X ω)) =
        (X ⁻¹' A).indicator (fun ω ↦ Y ω - μhat (X ω)) := by
      ext ω
      dsimp [gA]
      by_cases hω : X ω ∈ A <;> simp [hω]
    rw [hind_eq, integral_indicator (hX hA), integral_sub hY_int.integrableOn
      hμX_int.integrableOn, sub_eq_zero] at h_zero
    exact h_zero

/-- `L²` test-function characterization of strong calibration: when `Y ∈ L²(P)`, `μhat` is strongly
calibrated iff `μhat` is measurable and for all measurable `g` with `g ∘ X ∈ L²(P)`,
`(Y - μhat(X)) * g(X)` is integrable and `𝔼[(Y - μhat(X)) * g(X)] = 0`. -/
theorem isCalibrated_iff_integral_mul [IsFiniteMeasure P] (hX : Measurable X) (hY : MemLp Y 2 P) :
    IsCalibrated P X Y μhat ↔
      Measurable μhat ∧
        ∀ g : 𝓧 → ℝ, Measurable g → MemLp (g ∘ X) 2 P →
          Integrable (fun ω ↦ (Y ω - μhat (X ω)) * g (X ω)) P ∧
            ∫ ω, (Y ω - μhat (X ω)) * g (X ω) ∂P = 0 := by
  have hY_int : Integrable Y P := hY.integrable one_le_two
  constructor
  · intro hcal
    refine ⟨hcal.measurable, fun g hg hg_mem ↦ ?_⟩
    have hsub : MemLp (fun ω ↦ Y ω - μhat (X ω)) 2 P := hY.sub (hcal.memLp_comp hY)
    have hint : Integrable (fun ω ↦ (Y ω - μhat (X ω)) * g (X ω)) P :=
      hsub.integrable_mul hg_mem
    exact ⟨hint, integral_sub_mul_eq_zero_of_isCalibrated hX hY_int hcal hg hint⟩
  · rintro ⟨hμ, htest⟩
    exact (isCalibrated_iff_integral_mul_unguarded hX hY).mpr
      ⟨hμ, fun g hg hg_mem ↦ (htest g hg hg_mem).2⟩

/-- `L²` Pythagorean orthogonality identity for strongly calibrated regression functions:
`𝔼[(Y - g(X))^2] = 𝔼[(Y - μhat(X))^2] + 𝔼[(μhat(X) - g(X))^2]`. -/
theorem sq_integral_sub_eq_add_of_isCalibrated [IsFiniteMeasure P] (hX : Measurable X)
    (hY : MemLp Y 2 P) (hcal : IsCalibrated P X Y μhat) {g : 𝓧 → ℝ} (hg : Measurable g)
    (hg_mem : MemLp (g ∘ X) 2 P) :
    ∫ ω, (Y ω - g (X ω)) ^ 2 ∂P =
      ∫ ω, (Y ω - μhat (X ω)) ^ 2 ∂P + ∫ ω, (μhat (X ω) - g (X ω)) ^ 2 ∂P := by
  have hμ_mem : MemLp (μhat ∘ X) 2 P := hcal.memLp_comp hY
  have h1 : Integrable (fun ω ↦ (Y ω - μhat (X ω)) ^ 2) P := (hY.sub hμ_mem).integrable_sq
  have h2 : Integrable (fun ω ↦ (μhat (X ω) - g (X ω)) ^ 2) P :=
    (hμ_mem.sub hg_mem).integrable_sq
  have hcross : Integrable (fun ω ↦ (Y ω - μhat (X ω)) * (μhat (X ω) - g (X ω))) P :=
    (hY.sub hμ_mem).integrable_mul (hμ_mem.sub hg_mem)
  have hcross_int : ∫ ω, (Y ω - μhat (X ω)) * (μhat (X ω) - g (X ω)) ∂P = 0 :=
    integral_sub_mul_eq_zero_of_isCalibrated hX (hY.integrable one_le_two) hcal
      (hcal.measurable.sub hg) hcross
  have hexp : (fun ω ↦ (Y ω - g (X ω)) ^ 2) =
      fun ω ↦ ((Y ω - μhat (X ω)) ^ 2 + (μhat (X ω) - g (X ω)) ^ 2) +
        2 * ((Y ω - μhat (X ω)) * (μhat (X ω) - g (X ω))) := by
    ext ω; ring
  have h12 : Integrable (fun ω ↦ (Y ω - μhat (X ω)) ^ 2 + (μhat (X ω) - g (X ω)) ^ 2) P :=
    h1.add h2
  have h2c : Integrable (fun ω ↦ 2 * ((Y ω - μhat (X ω)) * (μhat (X ω) - g (X ω)))) P :=
    hcross.const_mul 2
  rw [hexp, integral_add h12 h2c, integral_add h1 h2,
    integral_const_mul, hcross_int, mul_zero, add_zero]

/-- `L²` risk minimization by calibrated regression functions: for every measurable `g` with
`g ∘ X ∈ L²(P)`, `𝔼[(Y - μhat(X))^2] ≤ 𝔼[(Y - g(X))^2]`. -/
theorem sq_integral_sub_le_of_isCalibrated [IsFiniteMeasure P] (hX : Measurable X)
    (hY : MemLp Y 2 P) (hcal : IsCalibrated P X Y μhat) {g : 𝓧 → ℝ} (hg : Measurable g)
    (hg_mem : MemLp (g ∘ X) 2 P) :
    ∫ ω, (Y ω - μhat (X ω)) ^ 2 ∂P ≤ ∫ ω, (Y ω - g (X ω)) ^ 2 ∂P := by
  rw [sq_integral_sub_eq_add_of_isCalibrated hX hY hcal hg hg_mem]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

end CalibrationEquivalences

section LawInvariance

variable {Ω₁ Ω₂ 𝓧 : Type*} [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
  [m𝓧 : MeasurableSpace 𝓧] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
  {X₁ : Ω₁ → 𝓧} {X₂ : Ω₂ → 𝓧} {Y₁ : Ω₁ → ℝ} {Y₂ : Ω₂ → ℝ} {μhat : 𝓧 → ℝ}

/-- Calibration depends only on the joint law of `(Y, X)`: if `(Y₁, X₁)` under `P₁` and
`(Y₂, X₂)` under `P₂` have equal pushforward laws, then `μhat` is calibrated for `(Y₁, X₁)` under
`P₁` iff it is calibrated for `(Y₂, X₂)` under `P₂`. -/
theorem isCalibrated_iff_of_map_eq [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hY₁ : Integrable Y₁ P₁)
    (hY₂ : AEMeasurable Y₂ P₂)
    (hmap : P₁.map (fun ω ↦ (Y₁ ω, X₁ ω)) = P₂.map (fun ω ↦ (Y₂ ω, X₂ ω))) :
    IsCalibrated P₁ X₁ Y₁ μhat ↔ IsCalibrated P₂ X₂ Y₂ μhat := by
  have hΦ₁ : AEMeasurable (fun ω ↦ (Y₁ ω, X₁ ω)) P₁ := hY₁.aemeasurable.prodMk hX₁.aemeasurable
  have hΦ₂ : AEMeasurable (fun ω ↦ (Y₂ ω, X₂ ω)) P₂ := hY₂.prodMk hX₂.aemeasurable
  have hmapX : P₁.map X₁ = P₂.map X₂ := by
    calc
      P₁.map X₁ = P₁.map (Prod.snd ∘ fun ω ↦ (Y₁ ω, X₁ ω)) := rfl
      _ = (P₁.map (fun ω ↦ (Y₁ ω, X₁ ω))).map Prod.snd :=
            (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hΦ₁).symm
      _ = (P₂.map (fun ω ↦ (Y₂ ω, X₂ ω))).map Prod.snd := by rw [hmap]
      _ = P₂.map X₂ :=
            AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hΦ₂
  have hmapY : P₁.map Y₁ = P₂.map Y₂ := by
    calc
      P₁.map Y₁ = P₁.map (Prod.fst ∘ fun ω ↦ (Y₁ ω, X₁ ω)) := rfl
      _ = (P₁.map (fun ω ↦ (Y₁ ω, X₁ ω))).map Prod.fst :=
            (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hΦ₁).symm
      _ = (P₂.map (fun ω ↦ (Y₂ ω, X₂ ω))).map Prod.fst := by rw [hmap]
      _ = P₂.map Y₂ :=
            AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hΦ₂
  have hY₂_int : Integrable Y₂ P₂ := by
    have hid₁ : Integrable id (P₁.map Y₁) :=
      (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable hY₁.aemeasurable).mpr hY₁
    rw [hmapY] at hid₁
    exact (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable hY₂).mp hid₁
  rw [isCalibrated_iff_setIntegral_preimage hX₁ hY₁,
    isCalibrated_iff_setIntegral_preimage hX₂ hY₂_int]
  refine and_congr_right fun hμ ↦ and_congr ?_ ?_
  · rw [← integrable_map_measure hμ.aestronglyMeasurable hX₁.aemeasurable, hmapX,
      integrable_map_measure hμ.aestronglyMeasurable hX₂.aemeasurable]
  · refine forall₂_congr fun A hA ↦ ?_
    let sA : Set (ℝ × 𝓧) := Set.univ ×ˢ A
    have hset_ind : MeasurableSet sA := MeasurableSet.univ.prod hA
    have hf₁_sm : AEStronglyMeasurable (sA.indicator Prod.fst)
        (P₁.map (fun ω ↦ (Y₁ ω, X₁ ω))) :=
      (measurable_fst.indicator hset_ind).stronglyMeasurable.aestronglyMeasurable
    have hf₂_sm : AEStronglyMeasurable (sA.indicator Prod.fst)
        (P₂.map (fun ω ↦ (Y₂ ω, X₂ ω))) := by
      rwa [← hmap]
    have hY_eq : ∫ ω in X₁ ⁻¹' A, Y₁ ω ∂P₁ = ∫ ω in X₂ ⁻¹' A, Y₂ ω ∂P₂ := by
      have hind₁ : (X₁ ⁻¹' A).indicator Y₁ =
          fun ω ↦ sA.indicator Prod.fst (Y₁ ω, X₁ ω) := by
        ext ω; by_cases hω : X₁ ω ∈ A <;> simp [sA, hω]
      have hind₂ : (X₂ ⁻¹' A).indicator Y₂ =
          fun ω ↦ sA.indicator Prod.fst (Y₂ ω, X₂ ω) := by
        ext ω; by_cases hω : X₂ ω ∈ A <;> simp [sA, hω]
      rw [← integral_indicator (hX₁ hA), ← integral_indicator (hX₂ hA), hind₁, hind₂,
        ← integral_map hΦ₁ hf₁_sm, ← integral_map hΦ₂ hf₂_sm, hmap]
    have hμ_eq : ∫ ω in X₁ ⁻¹' A, μhat (X₁ ω) ∂P₁ = ∫ ω in X₂ ⁻¹' A, μhat (X₂ ω) ∂P₂ := by
      have hind₁ : (X₁ ⁻¹' A).indicator (fun ω ↦ μhat (X₁ ω)) =
          fun ω ↦ A.indicator μhat (X₁ ω) := by
        ext ω; by_cases hω : X₁ ω ∈ A <;> simp [hω]
      have hind₂ : (X₂ ⁻¹' A).indicator (fun ω ↦ μhat (X₂ ω)) =
          fun ω ↦ A.indicator μhat (X₂ ω) := by
        ext ω; by_cases hω : X₂ ω ∈ A <;> simp [hω]
      have hμA_sm : AEStronglyMeasurable (A.indicator μhat) (P₁.map X₁) :=
        (hμ.indicator hA).stronglyMeasurable.aestronglyMeasurable
      have hμA_sm₂ : AEStronglyMeasurable (A.indicator μhat) (P₂.map X₂) := by rwa [← hmapX]
      rw [← integral_indicator (hX₁ hA), ← integral_indicator (hX₂ hA), hind₁, hind₂,
        ← integral_map hX₁.aemeasurable hμA_sm, ← integral_map hX₂.aemeasurable hμA_sm₂, hmapX]
    rw [hY_eq, hμ_eq]

end LawInvariance

end Papers.arxiv_2606_08084
