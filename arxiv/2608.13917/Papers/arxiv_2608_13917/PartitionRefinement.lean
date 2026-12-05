module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lazarev, "A Structural
   Characterization of Entropy Functionals", arXiv:2608.13917 (v1),
   https://arxiv.org/abs/2608.13917v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2608_13917.Admissibility
public import Papers.arxiv_2608_13917.Definitions
public import Papers.arxiv_2608_13917.FDivergenceAndProcessing
public import Papers.arxiv_2608_13917.Postulates

import PaperLib.Analysis.QuasiArithmeticMean.Measure
import PaperLib.Analysis.QuasiArithmeticMean.Interval
import PaperLib.InformationTheory.FDivergence.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Martingale.Convergence

/-!
# Partition Refinement and Lévy's Upward Theorem for Entropy Functionals

Formalizes the partition-refinement monotonicity and filtration convergence remarks of Section 5
(`Entropy bounds from refining partitions`) of Daniel Lazarev, *"A Structural Characterization of
Entropy Functionals"* (`arXiv:2608.13917v1`): coarsening a reference-measure pair via conditional
expectation increases admissible `genGEntropy` monotonically up to `genGEntropy g ν ν` and
converges to `genGEntropy g μ ν` along a generating filtration.

## Main declarations

* `Papers.arxiv_2608_13917.coarseDensityRatio`,
  `Papers.arxiv_2608_13917.coarseDensityRatio_def`,
  `Papers.arxiv_2608_13917.coarseMeasure`, `Papers.arxiv_2608_13917.coarseMeasure_def`,
  `Papers.arxiv_2608_13917.coarseMeasure_apply_eq`,
  `Papers.arxiv_2608_13917.coarseMeasure_real_apply_eq`,
  `Papers.arxiv_2608_13917.coarseMeasure_isFinite`,
  `Papers.arxiv_2608_13917.coarseMeasure_neZero`,
  `Papers.arxiv_2608_13917.coarseDensityRatio_cell_eq`,
  `Papers.arxiv_2608_13917.normRnDeriv_coarseMeasure`,
  `Papers.arxiv_2608_13917.coarseMeasure_bot`,
  `Papers.arxiv_2608_13917.genGEntropy_coarseMeasure_bot_eq`,
  `Papers.arxiv_2608_13917.genGEntropy_coarse_mono`,
  `Papers.arxiv_2608_13917.tendsto_coarseDensityRatio_ae`,
  `Papers.arxiv_2608_13917.tendsto_coarseDensityRatio_l1`,
  `Papers.arxiv_2608_13917.antitone_genGEntropy_coarseMeasure`,
  `Papers.arxiv_2608_13917.tendsto_genGEntropy_coarseMeasure`.

## Source correspondence

Read against `stat-ent-char.tex` (`arXiv:2608.13917v1`, Section 5):
`Entropy bounds from refining partitions` (`L2598-2695`).

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_13917

/-! ### 1. Coarse Normalized Density Ratio and Coarsened Measure -/

private lemma pas_pos {X : Type*} {m₀ : MeasurableSpace X} (μ : @Measure X m₀)
    [NeZero μ] [IsFiniteMeasure μ] : 0 < @Measure.real X m₀ μ Set.univ :=
  ENNReal.toReal_pos (NeZero.ne (μ Set.univ)) (measure_ne_top μ _)

/-- Coarse normalized Radon–Nikodym density `r_P := E_ν[r | m]` for a sub-`σ`-algebra `m`. -/
noncomputable def coarseDensityRatio {X : Type*} {m₀ : MeasurableSpace X}
    (m : MeasurableSpace X) (μ ν : @Measure X m₀) (x : X) : ℝ :=
  ν[@normRnDeriv X m₀ μ ν | m] x

/-- Definitional expansion of `coarseDensityRatio`. -/
theorem coarseDensityRatio_def {X : Type*} {m₀ : MeasurableSpace X}
    (m : MeasurableSpace X) (μ ν : @Measure X m₀) (x : X) :
    coarseDensityRatio m μ ν x = ν[@normRnDeriv X m₀ μ ν | m] x := by rfl

/-- Coarsened measure `μ_P` satisfying `dμ_P / dν = μ(X) * r_P`. -/
noncomputable def coarseMeasure {X : Type*} {m₀ : MeasurableSpace X}
    (m : MeasurableSpace X) (μ ν : @Measure X m₀) : @Measure X m₀ :=
  @Measure.withDensity X m₀ ν
    (fun x ↦ ENNReal.ofReal (@Measure.real X m₀ μ Set.univ * coarseDensityRatio m μ ν x))

/-- Definitional expansion of `coarseMeasure`. -/
theorem coarseMeasure_def {X : Type*} {m₀ : MeasurableSpace X}
    (m : MeasurableSpace X) (μ ν : @Measure X m₀) :
    coarseMeasure m μ ν = @Measure.withDensity X m₀ ν
      (fun x ↦ ENNReal.ofReal (@Measure.real X m₀ μ Set.univ * coarseDensityRatio m μ ν x)) := by
  rfl

section CoarseHelpers

private lemma pas_normRnDeriv_nonneg {X : Type*} {m₀ : MeasurableSpace X}
    (μ ν : @Measure X m₀) (x : X) : 0 ≤ @normRnDeriv X m₀ μ ν x := by
  rw [@normRnDeriv_def X m₀]
  exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

private lemma pas_integrable_normRnDeriv {X : Type*} {m₀ : MeasurableSpace X}
    (μ ν : @Measure X m₀) [IsFiniteMeasure μ] : Integrable (@normRnDeriv X m₀ μ ν) ν := by
  rw [show @normRnDeriv X m₀ μ ν = fun x ↦ (@Measure.real X m₀ μ Set.univ)⁻¹ *
    (μ.rnDeriv ν x).toReal from funext (@normRnDeriv_def X m₀ μ ν)]
  exact (@Measure.integrable_toReal_rnDeriv X m₀ μ ν _).const_mul _

private lemma pas_setIntegral_normRnDeriv {X : Type*} {m₀ : MeasurableSpace X}
    {μ ν : @Measure X m₀} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (A : Set X) :
    ∫ x in A, @normRnDeriv X m₀ μ ν x ∂ν =
      @Measure.real X m₀ μ A / @Measure.real X m₀ μ Set.univ := by
  have hnn : 0 ≤ᵐ[ν.restrict A] fun x ↦ (μ.rnDeriv ν x).toReal :=
    Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  have h_rn : ∫ x in A, (μ.rnDeriv ν x).toReal ∂ν = @Measure.real X m₀ μ A := by
    have h_of := ofReal_integral_eq_lintegral_ofReal Measure.integrable_toReal_rnDeriv.restrict hnn
    rw [lintegral_congr_ae (ae_restrict_of_ae (Measure.rnDeriv_lt_top μ ν |>.mono fun _ hx ↦
      ENNReal.ofReal_toReal hx.ne)), Measure.setLIntegral_rnDeriv hμν A] at h_of
    have h_eq := congrArg ENNReal.toReal h_of
    rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)] at h_eq
  simp_rw [@normRnDeriv_def X m₀, integral_const_mul, h_rn, div_eq_inv_mul]

private lemma pas_integral_normRnDeriv_univ {X : Type*} {m₀ : MeasurableSpace X}
    {μ ν : @Measure X m₀} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    ∫ x, @normRnDeriv X m₀ μ ν x ∂ν = 1 := by
  have h := pas_setIntegral_normRnDeriv hμν Set.univ
  rwa [Measure.restrict_univ, div_self (pas_pos μ).ne'] at h

private lemma pas_coarseDensityRatio_nonneg {X : Type*} {m₀ m : MeasurableSpace X}
    (μ ν : @Measure X m₀) : 0 ≤ᵐ[ν] coarseDensityRatio m μ ν :=
  condExp_nonneg (Eventually.of_forall (pas_normRnDeriv_nonneg μ ν))

private lemma pas_isProb_smul_inv {X : Type*} {m₀ : MeasurableSpace X}
    (ν : @Measure X m₀) [NeZero ν] [IsFiniteMeasure ν] :
    IsProbabilityMeasure (ENNReal.ofReal (@Measure.real X m₀ ν Set.univ)⁻¹ • ν) :=
  ⟨by rw [smul_apply, smul_eq_mul, ← ofReal_measureReal,
    ← ENNReal.ofReal_mul (inv_pos.mpr (pas_pos ν)).le, inv_mul_cancel₀ (pas_pos ν).ne',
    ENNReal.ofReal_one]⟩

private lemma pas_coarseDensityRatio_self {X : Type*} {m₀ : MeasurableSpace X}
    (μ ν : @Measure X m₀) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    coarseDensityRatio m₀ μ ν = @normRnDeriv X m₀ μ ν := by
  ext x; rw [coarseDensityRatio_def, condExp_of_stronglyMeasurable le_rfl
    (measurable_normRnDeriv μ ν).stronglyMeasurable (pas_integrable_normRnDeriv μ ν)]

end CoarseHelpers

/-- On any `m`-measurable set `A`, `coarseMeasure m μ ν A = μ A` whenever `μ ≪ ν` and
`m ≤ m₀`. -/
theorem coarseMeasure_apply_eq {X : Type*} {m₀ m : MeasurableSpace X}
    (hm : m ≤ m₀) {μ ν : @Measure X m₀} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) {A : Set X} (hA : MeasurableSet[m] A) :
    coarseMeasure m μ ν A = μ A := by
  have hint : Integrable (fun x ↦ @Measure.real X m₀ μ Set.univ * coarseDensityRatio m μ ν x)
      (ν.restrict A) := (integrable_condExp.const_mul _).restrict
  have hnn : 0 ≤ᵐ[ν.restrict A]
      fun x ↦ @Measure.real X m₀ μ Set.univ * coarseDensityRatio m μ ν x :=
    ae_restrict_of_ae ((pas_coarseDensityRatio_nonneg μ ν).mono fun _ hx ↦
      mul_nonneg ENNReal.toReal_nonneg hx)
  have h_eq : ∫ x in A, @Measure.real X m₀ μ Set.univ * coarseDensityRatio m μ ν x ∂ν =
      @Measure.real X m₀ μ A := by
    rw [integral_const_mul]; simp_rw [@coarseDensityRatio_def X m₀ m μ ν]
    rw [setIntegral_condExp hm (pas_integrable_normRnDeriv μ ν) hA,
      pas_setIntegral_normRnDeriv hμν A, mul_div_cancel₀ _ (pas_pos μ).ne']
  rw [coarseMeasure_def, @withDensity_apply X m₀ ν _ A (hm A hA),
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, h_eq, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top μ A)]

/-- Real-mass version of `coarseMeasure_apply_eq`. -/
theorem coarseMeasure_real_apply_eq {X : Type*} {m₀ m : MeasurableSpace X}
    (hm : m ≤ m₀) {μ ν : @Measure X m₀} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) {A : Set X} (hA : MeasurableSet[m] A) :
    @Measure.real X m₀ (coarseMeasure m μ ν) A = @Measure.real X m₀ μ A := by
  rw [measureReal_def, coarseMeasure_apply_eq hm hμν hA, measureReal_def]

/-- `coarseMeasure m μ ν` is finite when `μ` and `ν` are nonzero finite with `μ ≪ ν`. -/
theorem coarseMeasure_isFinite {X : Type*} {m₀ m : MeasurableSpace X}
    (hm : m ≤ m₀) {μ ν : @Measure X m₀} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) : IsFiniteMeasure (coarseMeasure m μ ν) :=
  ⟨by rw [coarseMeasure_apply_eq hm hμν MeasurableSet.univ]; exact measure_lt_top μ Set.univ⟩

/-- `coarseMeasure m μ ν` is nonzero when `μ` and `ν` are nonzero finite with `μ ≪ ν`. -/
theorem coarseMeasure_neZero {X : Type*} {m₀ m : MeasurableSpace X}
    (hm : m ≤ m₀) {μ ν : @Measure X m₀} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) : NeZero (coarseMeasure m μ ν) := ⟨fun h ↦ by
  have h0 : coarseMeasure m μ ν Set.univ = 0 := by rw [h]; rfl
  rw [coarseMeasure_apply_eq hm hμν MeasurableSet.univ] at h0; exact NeZero.ne (μ Set.univ) h0⟩

/-- Cell identity: on an `m`-measurable set `A` with `0 < ν A` where `coarseDensityRatio m μ ν`
equals `c`, `c = μ(A) / (μ(X) * ν(A))` and `(coarseMeasure m μ ν)(A) = μ(A)`. -/
theorem coarseDensityRatio_cell_eq {X : Type*} {m₀ m : MeasurableSpace X}
    (hm : m ≤ m₀) {μ ν : @Measure X m₀} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) {A : Set X} (hA : MeasurableSet[m] A) (hνA : 0 < ν A) {c : ℝ}
    (hc : ∀ x ∈ A, coarseDensityRatio m μ ν x = c) :
    c = @Measure.real X m₀ μ A / (@Measure.real X m₀ μ Set.univ * @Measure.real X m₀ ν A) ∧
      @Measure.real X m₀ (coarseMeasure m μ ν) A = @Measure.real X m₀ μ A := by
  have hν_pos := ENNReal.toReal_pos hνA.ne' (measure_ne_top ν A)
  have h_set : ∫ x in A, coarseDensityRatio m μ ν x ∂ν = c * @Measure.real X m₀ ν A := by
    rw [integral_congr_ae (ae_restrict_of_forall_mem (hm A hA) hc), setIntegral_const,
      smul_eq_mul, mul_comm]
  have h_ce : ∫ x in A, coarseDensityRatio m μ ν x ∂ν =
      @Measure.real X m₀ μ A / @Measure.real X m₀ μ Set.univ := by
    simp_rw [@coarseDensityRatio_def X m₀ m μ ν]
    rw [setIntegral_condExp hm (pas_integrable_normRnDeriv μ ν) hA,
      pas_setIntegral_normRnDeriv hμν A]
  refine ⟨eq_div_of_mul_eq (mul_ne_zero (pas_pos μ).ne' hν_pos.ne') ?_,
    coarseMeasure_real_apply_eq hm hμν hA⟩
  rw [h_set, eq_div_iff (pas_pos μ).ne'] at h_ce; linarith

/-- `coarseMeasure m μ ν ≪ ν`, has mass `μ.real Set.univ`, and its normalized RN derivative
equals `coarseDensityRatio m μ ν` `ν`-a.e. -/
theorem normRnDeriv_coarseMeasure {X : Type*} {m₀ m : MeasurableSpace X}
    (hm : m ≤ m₀) {μ ν : @Measure X m₀} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) :
    coarseMeasure m μ ν ≪ ν ∧
      @Measure.real X m₀ (coarseMeasure m μ ν) Set.univ = @Measure.real X m₀ μ Set.univ ∧
      (fun x ↦ @normRnDeriv X m₀ (coarseMeasure m μ ν) ν x) =ᵐ[ν]
        coarseDensityRatio m μ ν := by
  have h_univ := coarseMeasure_real_apply_eq hm hμν MeasurableSet.univ
  have hrn : (coarseMeasure m μ ν).rnDeriv ν =ᵐ[ν]
      fun x ↦ ENNReal.ofReal (@Measure.real X m₀ μ Set.univ * coarseDensityRatio m μ ν x) :=
    coarseMeasure_def m μ ν ▸ Measure.rnDeriv_withDensity ν (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (stronglyMeasurable_condExp.measurable.mono hm le_rfl)))
  refine ⟨withDensity_absolutelyContinuous _ _, h_univ, ?_⟩
  filter_upwards [hrn, pas_coarseDensityRatio_nonneg μ ν] with x hx hnn
  rw [@normRnDeriv_def X m₀, h_univ, hx, ENNReal.toReal_ofReal (mul_nonneg (pas_pos μ).le hnn),
    ← mul_assoc, inv_mul_cancel₀ (pas_pos μ).ne', one_mul]

/-- Coarsening to `⊥` produces `(μ(X) / ν(X)) • ν`. -/
theorem coarseMeasure_bot {X : Type*} {m₀ : MeasurableSpace X}
    {μ ν : @Measure X m₀} [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) :
    coarseMeasure ⊥ μ ν =
      ENNReal.ofReal (@Measure.real X m₀ μ Set.univ / @Measure.real X m₀ ν Set.univ) • ν := by
  have h_bot (x : X) : coarseDensityRatio ⊥ μ ν x = (@Measure.real X m₀ ν Set.univ)⁻¹ := by
    rw [coarseDensityRatio_def, condExp_bot', pas_integral_normRnDeriv_univ hμν,
      smul_eq_mul, mul_one]
  rw [coarseMeasure_def]; simp_rw [h_bot, ← div_eq_mul_inv]; exact @withDensity_const X m₀ ν _

/-- For strictly monotone `g`, the `⊥`-coarsened entropy equals `genGEntropy g ν ν`. -/
theorem genGEntropy_coarseMeasure_bot_eq {X : Type*} {m₀ : MeasurableSpace X}
    {g : ℝ → ℝ} (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    {μ ν : @Measure X m₀} [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) :
    @genGEntropy g X m₀ (coarseMeasure ⊥ μ ν) ν =
      @genGEntropy g X m₀ ν ν := by
  rw [coarseMeasure_bot hμν, @genGEntropy_eq_genGHEntropy g X m₀,
    @genGEntropy_eq_genGHEntropy g X m₀,
    @genGHEntropy_smul_self g _ hg_mono X m₀ ν _ _ _ (div_pos (pas_pos μ) (pas_pos ν)),
    @genGHEntropy_self g _ hg_mono X m₀ ν _ _]

/-! ### 2. `f`-Divergence Bridge, Partition Monotonicity, and Filtration Convergence -/

section CoarseFDivBridge

private noncomputable def phiGen (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then generatorSign g * (t * g t) else 0

private lemma phiGen_of_pos (g : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    phiGen g t = generatorSign g * (t * g t) := ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma phiGen_of_nonpos (g : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) : phiGen g t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

private lemma pas_generatorSign_sq (g : ℝ → ℝ) : generatorSign g * generatorSign g = 1 := by
  rw [generatorSign_def]; split_ifs <;> norm_num

private lemma pas_phiGen_mul_eq {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    t * g t = generatorSign g * phiGen g t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [zero_mul, phiGen_of_nonpos g le_rfl, mul_zero]
  · rw [phiGen_of_pos g hpos, ← mul_assoc, pas_generatorSign_sq, one_mul]

private noncomputable def psiScaled (g : ℝ → ℝ) (M a t : ℝ) : ℝ :=
  M * phiGen g (t / M) - generatorSign g * g (1 / M) - a * (t - 1)

private lemma pas_convexOn_scaled_divGen {g : ℝ → ℝ}
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (hg_adm : AdmissibleGen g) {M : ℝ} (hM : 0 < M) :
    generatorSign (fun t ↦ g (t / M)) = generatorSign g ∧
      ConvexOn ℝ (Set.Ioi 0) (divGenOfEntropyGen (fun t ↦ g (t / M))) := by
  have hsign : generatorSign (fun t ↦ g (t / M)) = generatorSign g := by
    rcases hg_mono with hm | ha
    · rw [generatorSign_of_strictMonoOn fun _ hx _ hy hxy ↦
        hm (div_pos hx hM) (div_pos hy hM) (div_lt_div_of_pos_right hxy hM),
        generatorSign_of_strictMonoOn hm]
    · rw [generatorSign_of_strictAntiOn fun _ hx _ hy hxy ↦
        ha (div_pos hx hM) (div_pos hy hM) (div_lt_div_of_pos_right hxy hM),
        generatorSign_of_strictAntiOn ha]
  have hF := ((admissibleGen_iff_strictConvexOn_divGen hg_mono).mp hg_adm).convexOn
  refine ⟨hsign, ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ ?_⟩⟩
  have hcvx := hF.2 (div_pos hx hM) (div_pos hy hM) hu hv huv
  simp only [smul_eq_mul, divGenOfEntropyGen_def] at hcvx ⊢
  rw [show u * (x / M) + v * (y / M) = (u * x + v * y) / M by ring] at hcvx
  rw [hsign]; have hm1 := mul_le_mul_of_nonneg_left hcvx hM.le
  have hid (t : ℝ) : generatorSign g * (t * g (t / M) - g (1 / M)) =
      M * (generatorSign g * (t / M * g (t / M) - g 1)) +
        generatorSign g * (M * g 1 - g (1 / M)) := by field_simp [hM.ne']; ring
  rw [hid, hid, hid]; linear_combination hm1 - generatorSign g * (M * g 1 - g (1 / M)) * huv

private lemma pas_fDivIntegrand_scaled_props {g : ℝ → ℝ}
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (hg_adm : AdmissibleGen g) {M : ℝ} (hM : 0 < M) :
    let F := divGenOfEntropyGen (fun t ↦ g (t / M)); let a := fDivSubgrad F
    (∀ {t : ℝ}, 0 < t → fDivIntegrand F t = ENNReal.ofReal (psiScaled g M a t)) ∧
      (∀ {t : ℝ}, 0 ≤ t → 0 ≤ psiScaled g M a t) ∧
      fDivIntegrand F 0 ≤ ENNReal.ofReal (psiScaled g M a 0) ∧
      (Tendsto (fun t ↦ t * g t) (𝓝[>] 0) (𝓝 0) →
        fDivIntegrand F 0 = ENNReal.ofReal (psiScaled g M a 0)) := by
  intro F a; obtain ⟨hsign, hF_cvx⟩ := pas_convexOn_scaled_divGen hg_mono hg_adm hM
  have hF1 : F 1 = 0 := by simp [F, divGenOfEntropyGen_def]
  have hF_eq {s : ℝ} (hs : 0 < s) : F s - a * (s - 1) = psiScaled g M a s := by
    dsimp only [F]; rw [psiScaled, divGenOfEntropyGen_def, hsign, phiGen_of_pos g (div_pos hs hM)]
    field_simp [hM.ne']
  have h_ub {u : ℝ} (hu : 0 < u) (huM : u ≤ M) :
      psiScaled g M a u ≤ psiScaled g M a 0 + u * (generatorSign g * g 1 - a) := by
    have h1 : generatorSign g * g (u / M) ≤ generatorSign g * g 1 := by
      rcases hg_mono with hm | ha
      · simp only [generatorSign_of_strictMonoOn hm, one_mul]
        exact hm.monotoneOn (div_pos hu hM) zero_lt_one ((div_le_one hM).mpr huM)
      · simp only [generatorSign_of_strictAntiOn ha, neg_one_mul, neg_le_neg_iff]
        exact ha.antitoneOn (div_pos hu hM) zero_lt_one ((div_le_one hM).mpr huM)
    have h2 : M * phiGen g (u / M) ≤ u * (generatorSign g * g 1) := by
      rw [phiGen_of_pos g (div_pos hu hM),
        show M * (generatorSign g * (u / M * g (u / M))) = u * (generatorSign g * g (u / M)) by
          field_simp [hM.ne']]
      exact mul_le_mul_of_nonneg_left h1 hu.le
    rw [psiScaled, psiScaled, zero_div, phiGen_of_nonpos g le_rfl]; linarith
  have hΨ_pos {t : ℝ} (ht : 0 < t) := hF_eq ht ▸ sub_nonneg.mpr (fDivSubgrad_spec hF_cvx hF1 ht)
  have h_lin : Tendsto (fun u : ℝ ↦ psiScaled g M a 0 + u * (generatorSign g * g 1 - a))
      (𝓝[>] 0) (𝓝 (psiScaled g M a 0)) := by
    simpa using ((by fun_prop : Continuous fun u : ℝ ↦ psiScaled g M a 0 +
      u * (generatorSign g * g 1 - a)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hΨ_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ psiScaled g M a t := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact ge_of_tendsto h_lin (eventually_of_mem (Ioo_mem_nhdsGT hM) fun u hu ↦
        (hΨ_pos hu.1).trans (h_ub hu.1 hu.2.le))
    · exact hΨ_pos ht_pos
  have h_pt {t : ℝ} (ht : 0 < t) : fDivIntegrand F t = ENNReal.ofReal (psiScaled g M a t) := by
    rw [fDivIntegrand_def, fDivShifted_of_pos F a ht, hF_eq ht]
  have h_cont0 : Tendsto (fDivIntegrand F) (𝓝[>] 0) (𝓝 (fDivIntegrand F 0)) := by
    rw [show fDivIntegrand F = fDivShifted F (fDivSubgrad F) from funext (fDivIntegrand_def F)]
    exact ((continuousOn_fDivShifted hF_cvx hF1 fun _ ht ↦ fDivSubgrad_spec hF_cvx hF1 ht) 0
      (by simp)).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  refine ⟨h_pt, hΨ_nn, le_of_tendsto_of_tendsto h_cont0
    ((ENNReal.continuous_ofReal.tendsto _).comp h_lin) (eventually_of_mem (Ioo_mem_nhdsGT hM)
      fun u hu ↦ (h_pt hu.1).le.trans (ENNReal.ofReal_le_ofReal (h_ub hu.1 hu.2.le))), fun h0 ↦ ?_⟩
  have hdiv : Tendsto (fun s : ℝ ↦ s / M) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((continuous_id.div_const M).tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_of_mem self_mem_nhdsWithin fun _ hs ↦ div_pos hs hM)
  have hΨ_t : Tendsto (psiScaled g M a) (𝓝[>] 0) (𝓝 (psiScaled g M a 0)) := by
    have heq : M * (generatorSign g * 0) - generatorSign g * g (1 / M) - a * (0 - 1) =
        psiScaled g M a 0 := by rw [psiScaled, zero_div, phiGen_of_nonpos g le_rfl]; ring
    have h_l : Tendsto (fun s : ℝ ↦ a * (s - 1)) (𝓝[>] 0) (𝓝 (a * (0 - 1))) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ a * (s - 1)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact (heq ▸ ((((h0.comp hdiv).const_mul (generatorSign g)).const_mul M).sub_const
      (generatorSign g * g (1 / M))).sub h_l).congr' (eventually_of_mem self_mem_nhdsWithin
        fun s hs ↦ by
          dsimp only [Function.comp_def]; rw [psiScaled, phiGen_of_pos g (div_pos hs hM)])
  exact tendsto_nhds_unique h_cont0 ((ENNReal.continuous_ofReal.tendsto _).comp hΨ_t |>.congr'
    (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (h_pt hs).symm))

private lemma pas_condExp_smul_measure {X : Type*} {m m₀ : MeasurableSpace X} (hm : m ≤ m₀)
    (ν : @Measure X m₀) [IsFiniteMeasure ν] {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ⊤)
    {f : X → ℝ} (hf : Integrable f ν) : (c • ν)[f | m] =ᵐ[ν] ν[f | m] := by
  have hfin := Measure.smul_finite ν hc_top
  exact (Measure.absolutelyContinuous_smul hc0) (ae_eq_condExp_of_forall_setIntegral_eq hm
    (hf.smul_measure hc_top) (fun _ _ _ ↦ (integrable_condExp.smul_measure hc_top).integrableOn)
    (fun s hs _ ↦ by rw [Measure.restrict_smul, integral_smul_measure, integral_smul_measure,
      setIntegral_condExp hm hf hs]) stronglyMeasurable_condExp.aestronglyMeasurable).symm

private lemma pas_fDiv_trim_eq_coarse {X : Type*} {m m₀ : MeasurableSpace X} (hm : m ≤ m₀)
    {μ ν : @Measure X m₀} [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) {F : ℝ → ℝ} (hF_cvx : ConvexOn ℝ (Set.Ioi 0) F) :
    let μ₀ := ENNReal.ofReal (@Measure.real X m₀ μ Set.univ)⁻¹ • μ
    let ν₀ := ENNReal.ofReal (@Measure.real X m₀ ν Set.univ)⁻¹ • ν
    IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure ν₀ ∧ μ₀ ≪ ν₀ ∧
      @fDiv X m F (μ₀.trim hm) (ν₀.trim hm) =
        ∫⁻ x, fDivIntegrand F (@Measure.real X m₀ ν Set.univ * coarseDensityRatio m μ ν x) ∂ν₀ := by
  intro μ₀ ν₀
  have hc₂0 : ENNReal.ofReal (@Measure.real X m₀ ν Set.univ)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pas_pos ν))).ne'
  have hμ₀ := pas_isProb_smul_inv μ; have hν₀ := pas_isProb_smul_inv ν
  have hμ₀ν₀ : μ₀ ≪ ν₀ :=
    (Measure.smul_absolutelyContinuous.trans hμν).trans (Measure.absolutelyContinuous_smul hc₂0)
  have hrn_eq : (fun x ↦ (μ₀.rnDeriv ν₀ x).toReal) =ᵐ[ν]
      fun x ↦ @Measure.real X m₀ ν Set.univ * @normRnDeriv X m₀ μ ν x := by
    have h1' := (Measure.absolutelyContinuous_smul hc₂0) (Measure.rnDeriv_smul_left_of_ne_top μ ν₀
      (r := ENNReal.ofReal (@Measure.real X m₀ μ Set.univ)⁻¹) ENNReal.ofReal_ne_top)
    filter_upwards [h1', Measure.rnDeriv_smul_right_of_ne_top' μ ν hc₂0 ENNReal.ofReal_ne_top]
      with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.mpr (pas_pos μ)).le, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (inv_pos.mpr (pas_pos ν)).le, inv_inv, @normRnDeriv_def X m₀]; ring
  have hce_eq : ν₀[fun x ↦ (μ₀.rnDeriv ν₀ x).toReal | m] =ᵐ[ν₀]
      fun x ↦ @Measure.real X m₀ ν Set.univ * coarseDensityRatio m μ ν x := by
    refine Measure.smul_absolutelyContinuous ?_
    filter_upwards [pas_condExp_smul_measure hm ν hc₂0 ENNReal.ofReal_ne_top
      (((pas_integrable_normRnDeriv μ ν).const_mul _).congr hrn_eq.symm),
      condExp_congr_ae hrn_eq, condExp_smul (@Measure.real X m₀ ν Set.univ)
      (@normRnDeriv X m₀ μ ν) m (μ := ν)] with x hx1 hx2 hx3
    have hx3' : ν[fun x ↦ @Measure.real X m₀ ν Set.univ * @normRnDeriv X m₀ μ ν x | m] x =
        @Measure.real X m₀ ν Set.univ * ν[@normRnDeriv X m₀ μ ν | m] x := hx3
    rw [hx1, hx2, hx3', coarseDensityRatio_def]
  refine ⟨hμ₀, hν₀, hμ₀ν₀, ?_⟩
  rw [@fDiv_of_ac X m F (μ₀.trim hm) (ν₀.trim hm) (hμ₀ν₀.trim hm)]
  have h_congr1 : (fun x ↦ fDivIntegrand F ((μ₀.trim hm).rnDeriv (ν₀.trim hm) x).toReal) =ᵐ[
      ν₀.trim hm] fun x ↦ fDivIntegrand F (ν₀[fun x ↦ (μ₀.rnDeriv ν₀ x).toReal | m] x) :=
    (toReal_rnDeriv_trim hm hμ₀ν₀).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
  have hmeas : Measurable[m]
      (fun x ↦ fDivIntegrand F (ν₀[fun x ↦ (μ₀.rnDeriv ν₀ x).toReal | m] x)) :=
    (measurable_fDivIntegrand hF_cvx).comp stronglyMeasurable_condExp.measurable
  rw [lintegral_congr_ae h_congr1, lintegral_trim hm hmeas]
  exact lintegral_congr_ae (hce_eq.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])

private lemma pas_integral_Psi_eq {X : Type*} {m₀ : MeasurableSpace X}
    {ν : @Measure X m₀} [NeZero ν] [IsFiniteMeasure ν] {g : ℝ → ℝ} (a : ℝ)
    {S : X → ℝ} (hS : Integrable S ν) (hS1 : ∫ x, S x ∂ν = 1)
    (hphi : Integrable (fun x ↦ phiGen g (S x)) ν) :
    Integrable (fun x ↦ psiScaled g (@Measure.real X m₀ ν Set.univ) a
        (@Measure.real X m₀ ν Set.univ * S x))
        (ENNReal.ofReal (@Measure.real X m₀ ν Set.univ)⁻¹ • ν) ∧
      ∫ x, psiScaled g (@Measure.real X m₀ ν Set.univ) a
          (@Measure.real X m₀ ν Set.univ * S x)
          ∂(ENNReal.ofReal (@Measure.real X m₀ ν Set.univ)⁻¹ • ν) =
        ∫ x, phiGen g (S x) ∂ν - generatorSign g * g (1 / @Measure.real X m₀ ν Set.univ) := by
  let M := @Measure.real X m₀ ν Set.univ; let ν₀ := ENNReal.ofReal M⁻¹ • ν
  have hM : 0 < M := pas_pos ν; have h_nu0 := pas_isProb_smul_inv ν
  have hS_ν₀ : Integrable S ν₀ := hS.smul_measure ENNReal.ofReal_ne_top
  have hc_int : Integrable (fun _ : X ↦ generatorSign g * g (1 / M)) ν₀ := integrable_const _
  have hs_int : Integrable (fun x ↦ a * (M * S x - 1)) ν₀ :=
    ((hS_ν₀.const_mul M).sub (integrable_const 1)).const_mul a
  have h_lin_int : Integrable (fun x ↦ generatorSign g * g (1 / M) + a * (M * S x - 1)) ν₀ :=
    hc_int.add hs_int
  have h_mphi_int : Integrable (fun x ↦ M * phiGen g (S x)) ν₀ :=
    (hphi.const_mul M).smul_measure ENNReal.ofReal_ne_top
  have heq : (fun x ↦ psiScaled g M a (M * S x)) =
      fun x ↦ M * phiGen g (S x) - (generatorSign g * g (1 / M) + a * (M * S x - 1)) :=
    funext fun x ↦ by rw [psiScaled, mul_div_cancel_left₀ _ hM.ne']; ring
  have hS0 : ∫ x, S x ∂ν₀ = M⁻¹ := by
    simp only [ν₀, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (inv_pos.mpr hM).le,
      hS1, mul_one]
  have h_lin_val : ∫ x, (generatorSign g * g (1 / M) + a * (M * S x - 1)) ∂ν₀ =
      generatorSign g * g (1 / M) := by
    rw [integral_add hc_int hs_int, integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_const_mul, integral_sub (hS_ν₀.const_mul M) (integrable_const 1),
      integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul, hS0,
      mul_inv_cancel₀ hM.ne', sub_self, mul_zero, add_zero]
  refine ⟨(h_mphi_int.sub h_lin_int).congr (Eventually.of_forall fun x ↦ congrFun heq.symm x), ?_⟩
  rw [heq, integral_sub (f := fun x ↦ M * phiGen g (S x))
    (g := fun x ↦ generatorSign g * g (1 / M) + a * (M * S x - 1)) h_mphi_int h_lin_int,
    integral_const_mul, h_lin_val]
  simp only [ν₀, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (inv_pos.mpr hM).le]
  rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]

private lemma pas_integrable_phiGen_of_dom {X : Type*} {m₀ : MeasurableSpace X}
    {μ ν : @Measure X m₀} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) {g : ℝ → ℝ} (hdom : @NaturalGHDomain g X m₀ μ ν) :
    Integrable (fun x ↦ phiGen g (@normRnDeriv X m₀ μ ν x)) ν ∧
      ∫ x, phiGen g (@normRnDeriv X m₀ μ ν x) ∂ν =
        generatorSign g * ((@Measure.real X m₀ μ Set.univ)⁻¹ *
          ∫ x, g (@normRnDeriv X m₀ μ ν x) ∂μ) := by
  have h_mu_eq : ∫ x, g (@normRnDeriv X m₀ μ ν x) ∂μ =
      ∫ x, (μ.rnDeriv ν x).toReal * g (@normRnDeriv X m₀ μ ν x) ∂ν := by
    simpa only [smul_eq_mul] using (integral_rnDeriv_smul (E := ℝ) hμν).symm
  have h_rn_int := (integrable_rnDeriv_smul_iff (E := ℝ) hμν).mpr
    ((@naturalGHDomain_def g X m₀ μ ν).mp hdom)
  have h_phi_eq : (fun x ↦ phiGen g (@normRnDeriv X m₀ μ ν x)) =
      fun x ↦ generatorSign g * ((@Measure.real X m₀ μ Set.univ)⁻¹ *
        ((μ.rnDeriv ν x).toReal * g (@normRnDeriv X m₀ μ ν x))) := by
    ext x; rw [← one_mul (phiGen g _), ← pas_generatorSign_sq g, mul_assoc,
      ← pas_phiGen_mul_eq (pas_normRnDeriv_nonneg μ ν x), @normRnDeriv_def X m₀]; ring
  exact ⟨h_phi_eq ▸ (h_rn_int.const_mul _).const_mul _,
    by rw [h_phi_eq, integral_const_mul, integral_const_mul, h_mu_eq]⟩

private lemma pas_integrable_coarseMeasure_of_phiGen {X : Type*} {m₀ m : MeasurableSpace X}
    (hm : m ≤ m₀) {μ ν : @Measure X m₀} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) {g : ℝ → ℝ}
    (hphi_int : Integrable (fun x ↦ phiGen g (coarseDensityRatio m μ ν x)) ν) :
    @NaturalGHDomain g X m₀ (coarseMeasure m μ ν) ν := by
  have hfin_c := coarseMeasure_isFinite hm hμν; have hne_c := coarseMeasure_neZero hm hμν
  obtain ⟨h_ac_c, h_univ_c, hrn_c⟩ := normRnDeriv_coarseMeasure hm hμν
  have h_mul_int : Integrable
      (fun x ↦ coarseDensityRatio m μ ν x * g (coarseDensityRatio m μ ν x)) ν :=
    (hphi_int.const_mul (generatorSign g)).congr
      ((pas_coarseDensityRatio_nonneg μ ν).mono fun _ hx ↦ (pas_phiGen_mul_eq hx).symm)
  have h_rn_int : Integrable (fun x ↦ ((coarseMeasure m μ ν).rnDeriv ν x).toReal *
      g (@normRnDeriv X m₀ (coarseMeasure m μ ν) ν x)) ν := by
    refine (h_mul_int.const_mul (@Measure.real X m₀ μ Set.univ)).congr ?_
    filter_upwards [hrn_c] with x hx
    rw [@normRnDeriv_def X m₀, h_univ_c] at hx ⊢
    have hx' : ((coarseMeasure m μ ν).rnDeriv ν x).toReal =
        @Measure.real X m₀ μ Set.univ * coarseDensityRatio m μ ν x := by
      rw [← hx]; field_simp [(pas_pos μ).ne']
    rw [hx, hx', mul_assoc]
  rw [@naturalGHDomain_def g X m₀]
  exact (@integrable_rnDeriv_smul_iff X m₀ (coarseMeasure m μ ν) ν ℝ _ _ _ _ _ h_ac_c).mp
    (by simpa only [smul_eq_mul] using h_rn_int)

private lemma pas_coarse_step {X : Type*} {m₁ m₂ m₀ : MeasurableSpace X}
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) {μ ν : @Measure X m₀}
    [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (hg_adm : AdmissibleGen g)
    (hphi₂ : Integrable (fun x ↦ phiGen g (coarseDensityRatio m₂ μ ν x)) ν) :
    Integrable (fun x ↦ phiGen g (coarseDensityRatio m₁ μ ν x)) ν ∧
      ∫ x, phiGen g (coarseDensityRatio m₁ μ ν x) ∂ν ≤
        ∫ x, phiGen g (coarseDensityRatio m₂ μ ν x) ∂ν := by
  let M := @Measure.real X m₀ ν Set.univ; have hM : 0 < M := pas_pos ν
  let F := divGenOfEntropyGen (fun t ↦ g (t / M)); let a := fDivSubgrad F
  obtain ⟨_, hF_cvx⟩ := pas_convexOn_scaled_divGen hg_mono hg_adm hM
  obtain ⟨h_pt_eq, hΨ_nn, h_zero_le, _⟩ := pas_fDivIntegrand_scaled_props hg_mono hg_adm hM
  have hm₁ := hm₁₂.trans hm₂
  obtain ⟨hμ₀, hν₀, _, hfdiv₁⟩ := pas_fDiv_trim_eq_coarse hm₁ hμν hF_cvx
  obtain ⟨_, _, _, hfdiv₂⟩ := pas_fDiv_trim_eq_coarse hm₂ hμν hF_cvx
  let μ₀ := ENNReal.ofReal (@Measure.real X m₀ μ Set.univ)⁻¹ • μ; let ν₀ := ENNReal.ofReal M⁻¹ • ν
  let S₁ := coarseDensityRatio m₁ μ ν; let S₂ := coarseDensityRatio m₂ μ ν
  let Ψ₁ : X → ℝ := fun x ↦ psiScaled g M a (M * S₁ x)
  let Ψ₂ : X → ℝ := fun x ↦ psiScaled g M a (M * S₂ x)
  have h_trim_le :
      ∫⁻ x, fDivIntegrand F (M * S₁ x) ∂ν₀ ≤ ∫⁻ x, fDivIntegrand F (M * S₂ x) ∂ν₀ := by
    rw [← hfdiv₁, ← hfdiv₂, ← trim_trim (μ := μ₀) (hm₁₂ := hm₁₂) (hm₂ := hm₂),
      ← trim_trim (μ := ν₀) (hm₁₂ := hm₁₂) (hm₂ := hm₂)]
    exact @fDiv_trim_le X m₁ m₂ F hF_cvx (by simp [F, divGenOfEntropyGen_def])
      (μ₀.trim hm₂) (ν₀.trim hm₂)
      ⟨by rw [trim_measurableSet_eq hm₂ (@MeasurableSet.univ _ m₂), measure_univ]⟩
      ⟨by rw [trim_measurableSet_eq hm₂ (@MeasurableSet.univ _ m₂), measure_univ]⟩ hm₁₂
  have hS₁_sm : StronglyMeasurable[m₁] S₁ := stronglyMeasurable_condExp
  have hS₁_nn : 0 ≤ᵐ[ν₀] S₁ := Measure.smul_absolutelyContinuous (pas_coarseDensityRatio_nonneg μ ν)
  have hS₂_nn : 0 ≤ᵐ[ν₀] S₂ := Measure.smul_absolutelyContinuous (pas_coarseDensityRatio_nonneg μ ν)
  have h_int_R := pas_integral_normRnDeriv_univ hμν
  obtain ⟨hΨ₂_int, hΨ₂_eq⟩ := pas_integral_Psi_eq a integrable_condExp
    ((integral_condExp hm₂).trans h_int_R) hphi₂
  change Integrable Ψ₂ ν₀ at hΨ₂_int; change ∫ x, Ψ₂ x ∂ν₀ = _ at hΨ₂_eq
  let A₀ : Set X := {x | S₁ x = 0}
  have hA₀_m₁ : MeasurableSet[m₁] A₀ := hS₁_sm.measurable (measurableSet_singleton 0)
  have hA₀ : MeasurableSet A₀ := hm₁ _ hA₀_m₁
  have hS₂_A0 : S₂ =ᵐ[ν₀.restrict A₀] 0 := by
    have h_int0 : ∫ x in A₀, S₂ x ∂ν = 0 := by
      rw [show ∫ x in A₀, S₂ x ∂ν = ∫ x in A₀, ν[S₂ | m₁] x ∂ν from
        (setIntegral_condExp hm₁ integrable_condExp hA₀_m₁).symm]
      exact (integral_congr_ae ((condExp_condExp_of_le hm₁₂ hm₂).restrict.trans
        (ae_restrict_of_forall_mem hA₀ fun _ hx ↦ hx))).trans (by simp)
    rw [Measure.restrict_smul]
    exact Measure.smul_absolutelyContinuous ((integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_ae (pas_coarseDensityRatio_nonneg μ ν))
      integrable_condExp.restrict).mp h_int0)
  have hA0_eq : ∫⁻ x in A₀, fDivIntegrand F (M * S₁ x) ∂ν₀ =
      ∫⁻ x in A₀, fDivIntegrand F (M * S₂ x) ∂ν₀ :=
    lintegral_congr_ae ((ae_restrict_mem hA₀).mp (hS₂_A0.mono fun x hx2 hxA ↦ by
      have hx1 : S₁ x = 0 := hxA; have hx2' : S₂ x = 0 := hx2; dsimp only; rw [hx1, hx2']))
  have hA0_lt : ∫⁻ x in A₀, fDivIntegrand F (M * S₁ x) ∂ν₀ ≠ ⊤ := by
    have hle : ∫⁻ x in A₀, fDivIntegrand F (M * S₁ x) ∂ν₀ ≤
        ∫⁻ _ in A₀, ENNReal.ofReal (psiScaled g M a 0) ∂ν₀ :=
      lintegral_mono_ae (ae_restrict_of_forall_mem hA₀ fun x hx ↦ by
        have hx1 : S₁ x = 0 := hx; rw [hx1, mul_zero]; exact h_zero_le)
    rw [setLIntegral_const] at hle
    exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))).ne
  rw [← lintegral_add_compl _ hA₀, ← lintegral_add_compl (fun x ↦ fDivIntegrand F (M * S₂ x)) hA₀,
    hA0_eq, ENNReal.add_le_add_iff_left (hA0_eq ▸ hA0_lt)] at h_trim_le
  have h_compl_lhs : ∫⁻ x in A₀ᶜ, fDivIntegrand F (M * S₁ x) ∂ν₀ =
      ∫⁻ x in A₀ᶜ, ENNReal.ofReal (Ψ₁ x) ∂ν₀ := lintegral_congr_ae (by
    filter_upwards [ae_restrict_mem hA₀.compl, ae_restrict_of_ae hS₁_nn] with x hx_c hx_nn
    exact h_pt_eq (mul_pos hM (lt_of_le_of_ne hx_nn (Ne.symm hx_c))))
  have h_compl_rhs : ∫⁻ x in A₀ᶜ, fDivIntegrand F (M * S₂ x) ∂ν₀ ≤
      ENNReal.ofReal (∫ x in A₀ᶜ, Ψ₂ x ∂ν₀) := by
    rw [ofReal_integral_eq_lintegral_ofReal hΨ₂_int.restrict
      (ae_restrict_of_ae (hS₂_nn.mono fun _ hx ↦ hΨ_nn (mul_nonneg hM.le hx)))]
    refine lintegral_mono_ae (ae_restrict_of_ae (hS₂_nn.mono fun x hx ↦ ?_))
    rcases eq_or_lt_of_le (show 0 ≤ S₂ x from hx) with hx0 | hxpos
    · dsimp only [Ψ₂]; rw [← hx0, mul_zero]; exact h_zero_le
    · exact (h_pt_eq (mul_pos hM hxpos)).le
  have h_compl_le := h_compl_lhs.symm.trans_le (h_trim_le.trans h_compl_rhs)
  have hΨ_meas : Measurable (psiScaled g M a) :=
    ((measurable_const.mul (((continuousOn_const.mul (continuousOn_id.mul
      hg_cont)).measurable_piecewise continuousOn_const measurableSet_Ioi).comp
      (measurable_id.div_const M))).sub measurable_const).sub
      (measurable_const.mul (measurable_id.sub measurable_const))
  have hΨ₁_compl_int : Integrable Ψ₁ (ν₀.restrict A₀ᶜ) := by
    refine ⟨(hΨ_meas.comp (measurable_const.mul
      (hS₁_sm.measurable.mono hm₁ le_rfl))).aestronglyMeasurable.restrict, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr_ae (g := fun x ↦ ENNReal.ofReal (Ψ₁ x))
      (ae_restrict_of_ae (hS₁_nn.mono fun x hx ↦ by
        dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hΨ_nn (mul_nonneg hM.le hx))]))]
    exact h_compl_le.trans_lt ENNReal.ofReal_lt_top
  have hΨ₁_A0 : Ψ₁ =ᵐ[ν₀.restrict A₀] Ψ₂ := (ae_restrict_mem hA₀).mp (hS₂_A0.mono fun x hx2 hxA ↦ by
    have hx1 : S₁ x = 0 := hxA; have hx2' : S₂ x = 0 := hx2; dsimp only [Ψ₁, Ψ₂]; rw [hx1, hx2'])
  have hΨ₁_int : Integrable Ψ₁ ν₀ :=
    ((integrable_indicator_iff hA₀).mpr (hΨ₂_int.restrict.congr hΨ₁_A0.symm) |>.add
      ((integrable_indicator_iff hA₀.compl).mpr hΨ₁_compl_int)).congr
      (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A₀ <;> simp [hx])
  have h_tot_real : ∫ x, Ψ₁ x ∂ν₀ ≤ ∫ x, Ψ₂ x ∂ν₀ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hΨ₁_compl_int
      (ae_restrict_of_ae (hS₁_nn.mono fun _ hx ↦ hΨ_nn (mul_nonneg hM.le hx)))] at h_compl_le
    rw [← integral_add_compl hA₀ hΨ₁_int, ← integral_add_compl hA₀ hΨ₂_int,
      integral_congr_ae hΨ₁_A0]
    exact add_le_add_right ((ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae
      (ae_restrict_of_ae (hS₂_nn.mono fun _ hx ↦ hΨ_nn (mul_nonneg hM.le hx))))).mp h_compl_le) _
  have h_lin_1 : Integrable (fun x ↦ generatorSign g * g (1 / M) + a * (M * S₁ x - 1)) ν₀ :=
    (integrable_const _).add (((integrable_condExp.const_mul M).sub
      (integrable_const 1)).const_mul a |>.smul_measure ENNReal.ofReal_ne_top)
  have h_phi1_ν : Integrable (fun x ↦ phiGen g (S₁ x)) ν := by
    have hM_int : Integrable (fun x ↦ M * phiGen g (S₁ x)) ν₀ :=
      (hΨ₁_int.add h_lin_1).congr (Eventually.of_forall fun x ↦ by
        dsimp only [Pi.add_apply, Ψ₁, psiScaled]; rw [mul_div_cancel_left₀ _ hM.ne']; ring)
    rw [← show (ENNReal.ofReal M) • ν₀ = ν by dsimp only [ν₀]; rw [smul_smul,
      ← ENNReal.ofReal_mul hM.le, mul_inv_cancel₀ hM.ne', ENNReal.ofReal_one, one_smul]]
    exact ((hM_int.const_mul M⁻¹).congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul])).smul_measure
      ENNReal.ofReal_ne_top
  obtain ⟨_, hΨ₁_eq⟩ := pas_integral_Psi_eq a integrable_condExp
    ((integral_condExp hm₁).trans h_int_R) h_phi1_ν
  change ∫ x, Ψ₁ x ∂ν₀ = _ at hΨ₁_eq
  rw [hΨ₁_eq, hΨ₂_eq, sub_le_sub_iff_right] at h_tot_real; exact ⟨h_phi1_ν, h_tot_real⟩

private lemma pas_genGEntropy_eq_phiGen {X : Type*} {m₀ : MeasurableSpace X} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    {μ ν : @Measure X m₀} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (hdom : @NaturalGHDomain g X m₀ μ ν) :
    let I := generatorSign g * ∫ x, phiGen g (@normRnDeriv X m₀ μ ν x) ∂ν
    I ∈ g '' Set.Ioi 0 ∧
      @genGEntropy g X m₀ μ ν = -Real.log (Real.invOnSet g (Set.Ioi 0) I) := by
  intro I
  have hI_eq : I = (@Measure.real X m₀ μ Set.univ)⁻¹ * ∫ x, g (@normRnDeriv X m₀ μ ν x) ∂μ := by
    dsimp only [I]; rw [(pas_integrable_phiGen_of_dom hμν hdom).2, ← mul_assoc,
      pas_generatorSign_sq, one_mul]
  exact ⟨hI_eq ▸ integral_div_measure_mem_image (convex_Ioi 0) hg_cont
    (ae_normRnDeriv_pos hμν) ((@naturalGHDomain_def g X m₀ μ ν).mp hdom),
    by rw [@genGEntropy_def g X m₀, @quasiArithmeticMean_def X m₀, hI_eq]⟩

private lemma pas_genGEntropy_coarse_eq_phiGen {X : Type*} {m m₀ : MeasurableSpace X}
    (hm : m ≤ m₀) {μ ν : @Measure X m₀} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hphi : Integrable (fun x ↦ phiGen g (coarseDensityRatio m μ ν x)) ν) :
    let I := generatorSign g * ∫ x, phiGen g (coarseDensityRatio m μ ν x) ∂ν
    I ∈ g '' Set.Ioi 0 ∧
      @genGEntropy g X m₀ (coarseMeasure m μ ν) ν = -Real.log (Real.invOnSet g (Set.Ioi 0) I) := by
  have hfin := coarseMeasure_isFinite hm hμν; have hne := coarseMeasure_neZero hm hμν
  obtain ⟨h_ac, _, hrn⟩ := normRnDeriv_coarseMeasure hm hμν
  have hp := pas_genGEntropy_eq_phiGen hg_cont h_ac
    (pas_integrable_coarseMeasure_of_phiGen hm hμν hphi)
  rwa [integral_congr_ae (hrn.mono fun _ hx ↦ congrArg (phiGen g) hx)] at hp

private lemma pas_genGEntropy_le_of_I {g : ℝ → ℝ}
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    {P₁ P₂ H₁ H₂ : ℝ}
    (h₁ : generatorSign g * P₁ ∈ g '' Set.Ioi 0 ∧
      H₁ = -Real.log (Real.invOnSet g (Set.Ioi 0) (generatorSign g * P₁)))
    (h₂ : generatorSign g * P₂ ∈ g '' Set.Ioi 0 ∧
      H₂ = -Real.log (Real.invOnSet g (Set.Ioi 0) (generatorSign g * P₂)))
    (hle : P₂ ≤ P₁) : H₁ ≤ H₂ := by
  rw [h₁.2, h₂.2]; apply neg_le_neg (Real.log_le_log (Real.invOnSet_mem_of_mem_image h₂.1) ?_)
  rcases hg_mono with hm | ha
  · simp only [generatorSign_of_strictMonoOn hm, one_mul] at h₁ h₂ ⊢
    exact (Real.strictMonoOn_invOnSet hm).monotoneOn h₂.1 h₁.1 hle
  · simp only [generatorSign_of_strictAntiOn ha, neg_one_mul] at h₁ h₂ ⊢
    exact (Real.strictAntiOn_invOnSet ha).antitoneOn h₁.1 h₂.1 (by linarith)

end CoarseFDivBridge

/-- **Partition-refinement monotonicity**: for `mP ≤ mQ ≤ m₀`, nonzero finite `μ ≪ ν`, and an
admissible generator `g` on `NaturalGHDomain g μ ν`, coarsening increases `genGEntropy g`
monotonically up to `genGEntropy g ν ν`. -/
theorem genGEntropy_coarse_mono {X : Type*} {mP mQ m₀ : MeasurableSpace X}
    (hmP : mP ≤ mQ) (hmQ : mQ ≤ m₀) {μ ν : @Measure X m₀}
    [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (hg_adm : AdmissibleGen g) (hdom : @NaturalGHDomain g X m₀ μ ν) :
    @genGEntropy g X m₀ μ ν ≤ @genGEntropy g X m₀ (coarseMeasure mQ μ ν) ν ∧
      @genGEntropy g X m₀ (coarseMeasure mQ μ ν) ν ≤
        @genGEntropy g X m₀ (coarseMeasure mP μ ν) ν ∧
      @genGEntropy g X m₀ (coarseMeasure mP μ ν) ν ≤ @genGEntropy g X m₀ ν ν := by
  have h_self := pas_coarseDensityRatio_self μ ν
  obtain ⟨hphiQ, hle_Q⟩ := pas_coarse_step hmQ le_rfl hμν hg_cont hg_mono hg_adm
    (h_self ▸ (pas_integrable_phiGen_of_dom hμν hdom).1)
  obtain ⟨hphiP, hle_PQ⟩ := pas_coarse_step hmP hmQ hμν hg_cont hg_mono hg_adm hphiQ
  obtain ⟨hphiB, hle_PB⟩ := pas_coarse_step (bot_le : (⊥ : MeasurableSpace X) ≤ mP)
    (hmP.trans hmQ) hμν hg_cont hg_mono hg_adm hphiP
  have hEμ := pas_genGEntropy_eq_phiGen hg_cont hμν hdom
  have hEQ := pas_genGEntropy_coarse_eq_phiGen hmQ hμν hg_cont hphiQ
  have hEP := pas_genGEntropy_coarse_eq_phiGen (hmP.trans hmQ) hμν hg_cont hphiP
  have hEB := pas_genGEntropy_coarse_eq_phiGen (bot_le : (⊥ : MeasurableSpace X) ≤ m₀)
    hμν hg_cont hphiB
  refine ⟨pas_genGEntropy_le_of_I hg_mono hEμ hEQ (h_self ▸ hle_Q),
    pas_genGEntropy_le_of_I hg_mono hEQ hEP hle_PQ, ?_⟩
  rw [← genGEntropy_coarseMeasure_bot_eq hg_mono hμν]
  exact pas_genGEntropy_le_of_I hg_mono hEP hEB hle_PB

/-- **Lévy's upward theorem for coarse densities**: when `normRnDeriv μ ν` is measurable with
respect to `⨆ n, ℱ n`, `coarseDensityRatio (ℱ n) μ ν → normRnDeriv μ ν` `ν`-a.e. -/
theorem tendsto_coarseDensityRatio_ae {X : Type*} {m₀ : MeasurableSpace X}
    (ℱ : Filtration ℕ m₀) {μ ν : @Measure X m₀} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsm : Measurable[⨆ n, ℱ n] (@normRnDeriv X m₀ μ ν)) :
    ∀ᵐ x ∂ν, Tendsto (fun n ↦ coarseDensityRatio (ℱ n) μ ν x) atTop
      (𝓝 (@normRnDeriv X m₀ μ ν x)) := by
  have h_self : ν[@normRnDeriv X m₀ μ ν | ⨆ n, ℱ n] = @normRnDeriv X m₀ μ ν :=
    condExp_of_stronglyMeasurable (iSup_le ℱ.le) hsm.stronglyMeasurable
      (pas_integrable_normRnDeriv μ ν)
  filter_upwards [tendsto_ae_condExp (μ := ν) (ℱ := ℱ) (@normRnDeriv X m₀ μ ν)] with x hx
  simp_rw [@coarseDensityRatio_def X m₀]; rwa [h_self] at hx

/-- **Lévy's upward theorem in `L¹(ν)` for coarse densities**: when `normRnDeriv μ ν` is
measurable with respect to `⨆ n, ℱ n`, `coarseDensityRatio (ℱ n) μ ν → normRnDeriv μ ν` in
`L¹(ν)` (`L2678-2684`). -/
theorem tendsto_coarseDensityRatio_l1 {X : Type*} {m₀ : MeasurableSpace X}
    (ℱ : Filtration ℕ m₀) {μ ν : @Measure X m₀} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsm : Measurable[⨆ n, ℱ n] (@normRnDeriv X m₀ μ ν)) :
    Tendsto
      (fun n ↦ eLpNorm (fun x ↦ coarseDensityRatio (ℱ n) μ ν x - @normRnDeriv X m₀ μ ν x) 1 ν)
      atTop (𝓝 0) := by
  have h_eq : ∀ n, (fun x ↦ coarseDensityRatio (ℱ n) μ ν x - @normRnDeriv X m₀ μ ν x) =
      ν[@normRnDeriv X m₀ μ ν | ℱ n] - @normRnDeriv X m₀ μ ν := fun n ↦ by
    ext x; simp only [Pi.sub_apply, @coarseDensityRatio_def X m₀]
  simp_rw [h_eq]
  exact (pas_integrable_normRnDeriv μ ν).tendsto_eLpNorm_condExp hsm.stronglyMeasurable

/-- Along an increasing filtration `ℱ`, the coarsened entropy
`n ↦ genGEntropy g (coarseMeasure (ℱ n) μ ν) ν` is antitone (nonincreasing) (`L2687-2689`). -/
theorem antitone_genGEntropy_coarseMeasure {X : Type*} {m₀ : MeasurableSpace X}
    (ℱ : Filtration ℕ m₀) {μ ν : @Measure X m₀}
    [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (hg_adm : AdmissibleGen g) (hdom : @NaturalGHDomain g X m₀ μ ν) :
    Antitone (fun n ↦ @genGEntropy g X m₀ (coarseMeasure (ℱ n) μ ν) ν) :=
  antitone_nat_of_succ_le fun n ↦
    (genGEntropy_coarse_mono (ℱ.mono (Nat.le_succ n)) (ℱ.le (n + 1)) hμν
      hg_cont hg_mono hg_adm hdom).2.1

/-- **Filtration convergence of coarsened entropies**: when `ℱ` generates `normRnDeriv μ ν`, `g` is
admissible on `NaturalGHDomain g μ ν`, and either `ν ≪ μ` or `t * g t → 0` as `t ↓ 0`,
`genGEntropy g (coarseMeasure (ℱ n) μ ν) ν → genGEntropy g μ ν`. -/
theorem tendsto_genGEntropy_coarseMeasure {X : Type*} {m₀ : MeasurableSpace X}
    (ℱ : Filtration ℕ m₀) {μ ν : @Measure X m₀}
    [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hsm : Measurable[⨆ n, ℱ n] (@normRnDeriv X m₀ μ ν))
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (hg_adm : AdmissibleGen g) (hdom : @NaturalGHDomain g X m₀ μ ν)
    (h_reg : ν ≪ μ ∨ Tendsto (fun t ↦ t * g t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun n ↦ @genGEntropy g X m₀ (coarseMeasure (ℱ n) μ ν) ν) atTop
      (𝓝 (@genGEntropy g X m₀ μ ν)) := by
  let M := @Measure.real X m₀ ν Set.univ; have hM : 0 < M := pas_pos ν
  let F := divGenOfEntropyGen (fun t ↦ g (t / M)); let a := fDivSubgrad F
  obtain ⟨_, hF_cvx⟩ := pas_convexOn_scaled_divGen hg_mono hg_adm hM
  obtain ⟨h_pt_eq, hΨ_nn, _, h_zero_eq⟩ := pas_fDivIntegrand_scaled_props hg_mono hg_adm hM
  have hm_sup : (⨆ n, ℱ n) ≤ m₀ := iSup_le ℱ.le
  obtain ⟨hμ₀, hν₀, hμ₀ν₀, hfdiv_sup⟩ := pas_fDiv_trim_eq_coarse hm_sup hμν hF_cvx
  let μ₀ := ENNReal.ofReal (@Measure.real X m₀ μ Set.univ)⁻¹ • μ; let ν₀ := ENNReal.ofReal M⁻¹ • ν
  have h_tend_fdiv := tendsto_fDiv_trim_iSup hF_cvx (by simp [divGenOfEntropyGen_def]) hμ₀ν₀ ℱ
  have h_sup_eq : coarseDensityRatio (⨆ n, ℱ n) μ ν = @normRnDeriv X m₀ μ ν := by
    ext x; rw [coarseDensityRatio_def, condExp_of_stronglyMeasurable hm_sup hsm.stronglyMeasurable
      (pas_integrable_normRnDeriv μ ν)]
  obtain ⟨hphiR_int, _⟩ := pas_integrable_phiGen_of_dom hμν hdom
  have h_phi_n (n : ℕ) := (pas_coarse_step (ℱ.le n) le_rfl hμν hg_cont hg_mono hg_adm
    (pas_coarseDensityRatio_self μ ν ▸ hphiR_int)).1
  have h_ae_fdiv {m : MeasurableSpace X} (hm : m ≤ m₀) :
      (fun x ↦ fDivIntegrand F (M * coarseDensityRatio m μ ν x)) =ᵐ[ν₀]
        fun x ↦ ENNReal.ofReal (psiScaled g M a (M * coarseDensityRatio m μ ν x)) := by
    rcases h_reg with hνμ | h0
    · have hR_pos : ∀ᵐ x ∂ν, 0 < @normRnDeriv X m₀ μ ν x := by
        filter_upwards [hνμ (Measure.rnDeriv_pos hμν), Measure.rnDeriv_lt_top μ ν] with x h0 ht
        rw [@normRnDeriv_def X m₀]
        exact mul_pos (inv_pos.mpr (pas_pos μ)) (ENNReal.toReal_pos h0.ne' ht.ne)
      have hS_pos : ∀ᵐ x ∂ν, 0 < coarseDensityRatio m μ ν x := by
        let A₀ : Set X := {x | coarseDensityRatio m μ ν x = 0}
        have hA₀_m : MeasurableSet[m] A₀ :=
          stronglyMeasurable_condExp.measurable (measurableSet_singleton 0)
        have h_int0 : ∫ x in A₀, @normRnDeriv X m₀ μ ν x ∂ν = 0 := by
          rw [← setIntegral_condExp hm (pas_integrable_normRnDeriv μ ν) hA₀_m]
          exact (integral_congr_ae (ae_restrict_of_forall_mem (hm _ hA₀_m) fun _ hx ↦ hx)).trans
            (by simp)
        have hR0 := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae (Eventually.of_forall
          (pas_normRnDeriv_nonneg μ ν))) (pas_integrable_normRnDeriv μ ν).restrict).mp h_int0
        filter_upwards [(ae_restrict_iff' (hm _ hA₀_m)).mp hR0, hR_pos,
          pas_coarseDensityRatio_nonneg μ ν] with x h0 hpos hnn
        exact lt_of_le_of_ne hnn fun hS0 ↦ hpos.ne' (h0 hS0.symm)
      exact Measure.smul_absolutelyContinuous (hS_pos.mono fun _ hx ↦ h_pt_eq (mul_pos hM hx))
    · filter_upwards [Measure.smul_absolutelyContinuous (pas_coarseDensityRatio_nonneg μ ν)]
        with x hx
      rcases eq_or_lt_of_le hx with hx0 | hxpos
      · have hx0' : (0 : ℝ) = coarseDensityRatio m μ ν x := hx0
        rw [← hx0', mul_zero]; exact h_zero_eq h0
      · exact h_pt_eq (mul_pos hM hxpos)
  have h_int_R := pas_integral_normRnDeriv_univ hμν
  have h_trim_val {m : MeasurableSpace X} (hm : m ≤ m₀) {S : X → ℝ}
      (hS_eq : coarseDensityRatio m μ ν = S) (hS_int : Integrable S ν) (hS1 : ∫ x, S x ∂ν = 1)
      (hS_nn : 0 ≤ᵐ[ν] S) (hphi : Integrable (fun x ↦ phiGen g (S x)) ν) :
      @fDiv X m F (μ₀.trim hm) (ν₀.trim hm) =
        ENNReal.ofReal (∫ x, psiScaled g M a (M * S x) ∂ν₀) ∧
      (ENNReal.ofReal (∫ x, psiScaled g M a (M * S x) ∂ν₀)).toReal =
        ∫ x, phiGen g (S x) ∂ν - generatorSign g * g (1 / M) := by
    have hΨ := pas_integral_Psi_eq (g := g) a hS_int hS1 hphi
    have h_enn : @fDiv X m F (μ₀.trim hm) (ν₀.trim hm) =
        ENNReal.ofReal (∫ x, psiScaled g M a (M * S x) ∂ν₀) := by
      rw [(pas_fDiv_trim_eq_coarse hm hμν hF_cvx).2.2.2, lintegral_congr_ae (h_ae_fdiv hm)]
      simp only [hS_eq]
      exact (ofReal_integral_eq_lintegral_ofReal hΨ.1 (Measure.smul_absolutelyContinuous
        (hS_nn.mono fun _ hx ↦ hΨ_nn (mul_nonneg hM.le hx)))).symm
    refine ⟨h_enn, ?_⟩
    rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae (Measure.smul_absolutelyContinuous
      (hS_nn.mono fun _ hx ↦ hΨ_nn (mul_nonneg hM.le hx))))]
    exact hΨ.2
  have h_n (n : ℕ) := h_trim_val (ℱ.le n) rfl integrable_condExp
    ((integral_condExp (ℱ.le n)).trans h_int_R) (pas_coarseDensityRatio_nonneg μ ν) (h_phi_n n)
  have h_sup := h_trim_val hm_sup h_sup_eq (pas_integrable_normRnDeriv μ ν) h_int_R
    (Eventually.of_forall (pas_normRnDeriv_nonneg μ ν)) hphiR_int
  have h_tend_Ψ := (ENNReal.tendsto_toReal (h_sup.1 ▸ ENNReal.ofReal_ne_top)).comp h_tend_fdiv
  have h_tend_phi : Tendsto (fun n ↦ ∫ x, phiGen g (coarseDensityRatio (ℱ n) μ ν x) ∂ν) atTop
      (𝓝 (∫ x, phiGen g (@normRnDeriv X m₀ μ ν x) ∂ν)) := by
    have h1 (n : ℕ) : (@fDiv X (ℱ n) F (μ₀.trim (ℱ.le n)) (ν₀.trim (ℱ.le n))).toReal =
        ∫ x, phiGen g (coarseDensityRatio (ℱ n) μ ν x) ∂ν - generatorSign g * g (1 / M) := by
      rw [(h_n n).1, (h_n n).2]
    have h2 : (@fDiv X (⨆ n, ℱ n) F (μ₀.trim hm_sup) (ν₀.trim hm_sup)).toReal =
        ∫ x, phiGen g (@normRnDeriv X m₀ μ ν x) ∂ν - generatorSign g * g (1 / M) := by
      rw [h_sup.1, h_sup.2]
    have h_tend' : Tendsto
        (fun n ↦ ∫ x, phiGen g (coarseDensityRatio (ℱ n) μ ν x) ∂ν -
          generatorSign g * g (1 / M))
        atTop (𝓝 (∫ x, phiGen g (@normRnDeriv X m₀ μ ν x) ∂ν - generatorSign g * g (1 / M))) := by
      rw [← h2]
      exact h_tend_Ψ.congr fun n ↦ h1 n
    simpa only [sub_add_cancel] using h_tend'.add
      (tendsto_const_nhds (x := generatorSign g * g (1 / M)))
  obtain ⟨hR_mem, hR_ent⟩ := pas_genGEntropy_eq_phiGen hg_cont hμν hdom
  have hn_props (n : ℕ) :=
    pas_genGEntropy_coarse_eq_phiGen (ℱ.le n) hμν hg_cont (h_phi_n n)
  have h_tend_inv := ((Real.continuousOn_invOnSet (convex_Ioi 0) hg_cont hg_mono) _
    hR_mem).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (h_tend_phi.const_mul (generatorSign g)) (Eventually.of_forall fun n ↦ (hn_props n).1))
  rw [hR_ent]; exact ((Real.continuousAt_log
    (Real.invOnSet_mem_of_mem_image hR_mem).ne').tendsto.comp h_tend_inv).neg.congr
      fun n ↦ (hn_props n).2.symm

end Papers.arxiv_2608_13917
