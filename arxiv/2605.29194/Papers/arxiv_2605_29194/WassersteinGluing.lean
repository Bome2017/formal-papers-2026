module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Berman, Tobias Blickhan, Benjamin
   Peherstorfer, "Stochastic Lifting for Generating Trajectories of Stochastic Physical
   Systems", arXiv:2605.29194 (v1), https://arxiv.org/abs/2605.29194. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_29194.Defs

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.CondDistrib
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Hilbert-Space Empirical Wasserstein-2 Gluing and Pushforward Inequalities

Finite-second-moment guards, 2-Wasserstein symmetry and triangle inequalities, Appendix Lemma
A.2 on Lipschitz pushforwards, conditional-distribution coupling
gluing in finite-dimensional real inner product spaces, and sharp empirical `W₂²` bounds across
equal and unequal sample sizes `M, M̃` for `arXiv:2605.29194v1`.

## Main declarations

* `Papers.arxiv_2605_29194.wassersteinEDist_two_ne_top`,
  `Papers.arxiv_2605_29194.hasFiniteMoment_sampleEmpiricalMeasure`,
  `Papers.arxiv_2605_29194.hasFiniteMoment_pairedInputLaw`: finite-second-moment guards.
* `Papers.arxiv_2605_29194.wasserstein2Dist_symm`,
  `Papers.arxiv_2605_29194.wasserstein2Sq_symm`,
  `Papers.arxiv_2605_29194.wasserstein2Dist_triangle`,
  `Papers.arxiv_2605_29194.wasserstein2Sq_le_two_mul_add`: real `W₂` symmetry and triangle bounds.
* `Papers.arxiv_2605_29194.wasserstein2Dist_map_le_mul`,
  `Papers.arxiv_2605_29194.wasserstein2Sq_map_le_mul`: Appendix Lemma A.2.
* `Papers.arxiv_2605_29194.sum_mul_wasserstein2Sq_le`,
  `Papers.arxiv_2605_29194.integral_wasserstein2Sq_empirical_eq_size_le`,
  `Papers.arxiv_2605_29194.wasserstein2Sq_uniform_average_le`,
  `Papers.arxiv_2605_29194.integral_wasserstein2Sq_empirical_prod_le`: Hilbert-space optimal
  coupling gluing and sharp factor-`2` (and `min(M, M̃) = 1` factor-`1`) empirical `W₂²` bounds.

## Source correspondence

* `main.tex` (`arXiv:2605.29194v1`):
  lines 646–672 and lines 731–740.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_29194

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### Finite-second-moment guards, coupling integrals, symmetry, and triangle inequalities -/

/-- Two probability measures with finite second moments lie at finite extended 2-Wasserstein
distance, preventing `⊤.toReal = 0` junk values in `wasserstein2Dist` and `wasserstein2Sq`. -/
theorem wassersteinEDist_two_ne_top {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) : TauCeti.wassersteinEDist 2 μ ν ≠ ⊤ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    continuous_edist.measurable hμ).mp hν

/-- Every finite-sample empirical probability measure on a pseudometric space has finite second
moment. -/
theorem hasFiniteMoment_sampleEmpiricalMeasure {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {N : ℕ} [NeZero N] (x : Fin N → X) :
    TauCeti.HasFiniteMoment 2 (sampleEmpiricalMeasure x) := by
  let s : Set X := closure (Set.range x)
  have hs_meas : MeasurableSet sᶜ := isClosed_closure.measurableSet.compl
  refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (x 0)
    (Set.finite_range x).isBounded.closure ?_
  rw [ae_iff]; change (sampleEmpiricalMeasure x) sᶜ = 0
  rw [sampleEmpiricalMeasure_eq_sum_dirac]; simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hxi : x i ∉ sᶜ := fun h ↦ h (subset_closure (Set.mem_range_self i))
  simp [Measure.dirac_apply' (x i) hs_meas, Set.indicator_of_notMem hxi]

/-- If both state marginal `ρ` and label law `ν` have finite second moments, then their paired
input law `pairedInputLaw ρ ν` on `LiftedSpace n d` has finite second moment. -/
theorem hasFiniteMoment_pairedInputLaw {n d : ℕ} {ρ : Measure (StateSpace n)}
    {ν : Measure (LabelSpace d)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    TauCeti.HasFiniteMoment 2 (pairedInputLaw ρ ν) := by
  have hρ_sq := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hρ.memLp_id
  have hν_sq := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hν.memLp_id
  have hprod_sq :
      Integrable (fun p : StateSpace n × LabelSpace d ↦ ‖mkLifted p.1 p.2‖ ^ 2) (ρ.prod ν) := by
    have heq : (fun p : StateSpace n × LabelSpace d ↦ ‖mkLifted p.1 p.2‖ ^ 2) =
        fun p ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
      ext p; rw [norm_sq_lifted, fstLifted_mkLifted, sndLifted_mkLifted]
    rw [heq]; exact (TauCeti.isCoupling_prod ρ ν).integrable_add_split hρ_sq hν_sq
  have hlifted_sq : Integrable (fun z : LiftedSpace n d ↦ ‖z‖ ^ 2) (pairedInputLaw ρ ν) := by
    rw [pairedInputLaw_def]
    exact (integrable_map_measure (by fun_prop)
      measurable_uncurry_mkLifted.aemeasurable).mpr hprod_sq
  have hmem_id := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr hlifted_sq
  exact TauCeti.hasFiniteMoment_def.mpr ⟨0,
    (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable aestronglyMeasurable_id
      (.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])).mpr hmem_id⟩

/-- Real-valued 2-Wasserstein distance is symmetric. -/
theorem wasserstein2Dist_symm {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ ν : Measure X) :
    wasserstein2Dist μ ν = wasserstein2Dist ν μ := by
  rw [wasserstein2Dist_def, wasserstein2Dist_def,
    TauCeti.wassersteinEDist_comm continuous_edist.measurable]

/-- Squared real-valued 2-Wasserstein distance is symmetric. -/
theorem wasserstein2Sq_symm {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ ν : Measure X) :
    wasserstein2Sq μ ν = wasserstein2Sq ν μ := by
  rw [wasserstein2Sq_def, wasserstein2Sq_def, wasserstein2Dist_symm]

/-- Triangle inequality for `wasserstein2Dist` on Polish Borel spaces under finite moments. -/
theorem wasserstein2Dist_triangle {X : Type*} [PseudoMetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ ν ρ : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) (hρ : TauCeti.HasFiniteMoment 2 ρ) :
    wasserstein2Dist μ ρ ≤ wasserstein2Dist μ ν + wasserstein2Dist ν ρ := by
  have h₁ := wassersteinEDist_two_ne_top hμ hν
  have h₂ := wassersteinEDist_two_ne_top hν hρ
  rw [wasserstein2Dist_def, wasserstein2Dist_def, wasserstein2Dist_def, ← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩)
    (TauCeti.wassersteinEDist_triangle continuous_edist.measurable one_le_two μ ν ρ)

/-- Squared triangle inequality `W₂(μ, ρ)² ≤ 2 W₂(μ, ν)² + 2 W₂(ν, ρ)²` under finite moments. -/
theorem wasserstein2Sq_le_two_mul_add {X : Type*} [PseudoMetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ ν ρ : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) (hρ : TauCeti.HasFiniteMoment 2 ρ) :
    wasserstein2Sq μ ρ ≤ 2 * wasserstein2Sq μ ν + 2 * wasserstein2Sq ν ρ := by
  have htri := wasserstein2Dist_triangle hμ hν hρ
  rw [wasserstein2Sq_def, wasserstein2Sq_def, wasserstein2Sq_def]
  nlinarith [wasserstein2Dist_nonneg μ ρ, sq_nonneg (wasserstein2Dist μ ν - wasserstein2Dist ν ρ)]

/-- Any coupling `π ∈ Γ(μ, ν)` with integrable squared distance bounds `wasserstein2Sq μ ν`. -/
theorem wasserstein2Sq_le_integral_of_isCoupling {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ ν : Measure X}
    {π : Measure (X × X)} (hπ : TauCeti.IsCoupling π μ ν)
    (hint : Integrable (fun z : X × X ↦ dist z.1 z.2 ^ 2) π) :
    wasserstein2Sq μ ν ≤ ∫ z, dist z.1 z.2 ^ 2 ∂π := by
  have hrpow := TauCeti.wassersteinEDist_rpow_le_lintegral continuous_edist.measurable
    two_ne_zero ENNReal.ofNat_ne_top hπ
  have htoReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hlint : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π = ENNReal.ofReal (∫ z, dist z.1 z.2 ^ 2 ∂π) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun z ↦ by
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two]
  rw [htoReal, hlint] at hrpow
  have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrpow
  rwa [← ENNReal.toReal_rpow, Real.rpow_two,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _), ← wasserstein2Dist_def,
    ← wasserstein2Sq_def] at hmono

private theorem integrable_dist_sq_of_isCoupling {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    {π : Measure (X × X)} (hπ : TauCeti.IsCoupling π μ ν) :
    Integrable (fun z : X × X ↦ dist z.1 z.2 ^ 2) π := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.mp hμ
  have hmem := (TauCeti.memLp_edist_iff_hasFiniteMoment_of_isCoupling continuous_edist.measurable
    hπ hx₀).mpr hν
  exact (hmem.congr_eNorm continuous_dist.aestronglyMeasurable
    (.of_forall fun z ↦ by simp [edist_dist, Real.eNorm_eq_ofReal dist_nonneg])).integrable_sq

/-- Attainment of `wasserstein2Sq` by an optimal coupling on Polish Borel spaces. -/
theorem exists_isCoupling_integral_eq_wasserstein2Sq {X : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    ∃ γ : Measure (X × X), TauCeti.IsCoupling γ μ ν ∧
      Integrable (fun z : X × X ↦ dist z.1 z.2 ^ 2) γ ∧
      ∫ z, dist z.1 z.2 ^ 2 ∂γ = wasserstein2Sq μ ν := by
  obtain ⟨γ, hγ, heq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist (p := 2)
    two_ne_zero ENNReal.ofNat_ne_top μ ν ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩
  have hint := integrable_dist_sq_of_isCoupling hμ hν hγ
  refine ⟨γ, hγ, hint, ?_⟩
  have hrpow : eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 γ ^ (2 : ℝ) =
      ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ := by
    simpa using TauCeti.eLpNorm_rpow_eq_lintegral (p := (2 : ℝ≥0∞)) two_ne_zero
      ENNReal.ofNat_ne_top continuous_edist.measurable.aemeasurable
  have hlint : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ = ENNReal.ofReal (∫ z, dist z.1 z.2 ^ 2 ∂γ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun z ↦ by
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two]
  rw [heq, hlint] at hrpow
  have htoReal := congrArg ENNReal.toReal hrpow.symm
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _), ← ENNReal.toReal_rpow,
    Real.rpow_two, ← wasserstein2Dist_def, ← wasserstein2Sq_def] at htoReal

/-! ### Appendix Lemma A.2: Lipschitz pushforward contraction in `W₂` -/

/-- Pushforward Lipschitz contraction in 2-Wasserstein distance: pushing forward two probability
measures with finite second moments through a `K`-Lipschitz map stretches `W₂` by at most `K`.
-/
theorem wasserstein2Dist_map_le_mul {X Y : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [PseudoMetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {F : X → Y} {K : ℝ≥0} (hLip : LipschitzWith K F)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    wasserstein2Dist (μ.map F) (ν.map F) ≤ (K : ℝ) * wasserstein2Dist μ ν := by
  have hmono := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (wassersteinEDist_two_ne_top hμ hν))
    (TauCeti.wassersteinEDist_map_le_mul (p := 2) continuous_edist.measurable
      hLip.continuous.measurable hLip μ ν)
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ← wasserstein2Dist_def, ← wasserstein2Dist_def]
    at hmono

/-- Squared pushforward Lipschitz contraction in 2-Wasserstein distance:
`W₂(F_# μ, F_# ν)² ≤ K² W₂(μ, ν)²` for `K`-Lipschitz `F` and finite-second-moment laws. -/
theorem wasserstein2Sq_map_le_mul {X Y : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [PseudoMetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {F : X → Y} {K : ℝ≥0} (hLip : LipschitzWith K F)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    wasserstein2Sq (μ.map F) (ν.map F) ≤ (K : ℝ) ^ 2 * wasserstein2Sq μ ν := by
  rw [wasserstein2Sq_def, wasserstein2Sq_def, ← mul_pow]
  exact pow_le_pow_left₀ (wasserstein2Dist_nonneg _ _) (wasserstein2Dist_map_le_mul hLip hμ hν) 2

/-! ### Empirical coupling bounds, Lipschitz continuity, and integrability of empirical `W₂²` -/

/-- Empirical measure of a constant sample equals the Dirac measure at that point. -/
theorem sampleEmpiricalMeasure_const {α : Type*} [MeasurableSpace α] {N : ℕ} [NeZero N] (x₀ : α) :
    sampleEmpiricalMeasure (fun _ : Fin N ↦ x₀) = Measure.dirac x₀ := by
  ext s hs
  simp [sampleEmpiricalMeasure_eq_sum_dirac, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ENNReal.natCast_ne_top N)]

/-- Coordinatewise coupling bound `W₂(x̂, ŷ)² ≤ N⁻¹ ∑_i d(x_i, y_i)²` for `N`-sample empiricals. -/
theorem wasserstein2Sq_sampleEmpiricalMeasure_le_avg {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {N : ℕ} [NeZero N]
    (x y : Fin N → X) :
    wasserstein2Sq (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y) ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (y i) ^ 2 := by
  let xy : Fin N → X × X := fun i ↦ (x i, y i)
  have hcoup : TauCeti.IsCoupling (sampleEmpiricalMeasure xy) (sampleEmpiricalMeasure x)
      (sampleEmpiricalMeasure y) :=
    ⟨by rw [Measure.fst, map_sampleEmpiricalMeasure measurable_fst]; rfl,
     by rw [Measure.snd, map_sampleEmpiricalMeasure measurable_snd]; rfl⟩
  refine (wasserstein2Sq_le_integral_of_isCoupling hcoup (integrable_dist_sq_of_isCoupling
    (hasFiniteMoment_sampleEmpiricalMeasure x) (hasFiniteMoment_sampleEmpiricalMeasure y)
    hcoup)).trans_eq ?_
  rw [sampleEmpiricalMeasure_def, TauCeti.Probability.integral_empiricalMeasureOfFintype
    (f := fun z : X × X ↦ dist z.1 z.2 ^ 2)
    ((continuous_fst.dist continuous_snd).pow 2).stronglyMeasurable]
  simp [xy, Fintype.card_fin, smul_eq_mul]

/-- The empirical map `x ↦ sampleEmpiricalMeasure x` is `1`-Lipschitz in `wasserstein2Dist`. -/
theorem wasserstein2Dist_sampleEmpiricalMeasure_le_dist {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {N : ℕ} [NeZero N]
    (x y : Fin N → X) :
    wasserstein2Dist (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y) ≤ dist x y := by
  have hsq : wasserstein2Sq (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y) ≤
      dist x y ^ 2 := by
    calc wasserstein2Sq (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y)
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (y i) ^ 2 :=
          wasserstein2Sq_sampleEmpiricalMeasure_le_avg x y
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, dist x y ^ 2 := by gcongr with i; exact dist_le_pi_dist x y i
      _ = dist x y ^ 2 := by
          have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
          simp [Finset.sum_const, Fintype.card_fin, inv_mul_cancel_left₀ hN]
  rw [wasserstein2Sq_def] at hsq
  nlinarith [wasserstein2Dist_nonneg (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y),
    (dist_nonneg : 0 ≤ dist x y)]

/-- Continuity of `x ↦ wasserstein2Dist μ (sampleEmpiricalMeasure x)` on `Fin N → X`. -/
theorem continuous_wasserstein2Dist_sampleEmpiricalMeasure_right {X : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (N : ℕ) [NeZero N] :
    Continuous (fun x : Fin N → X ↦ wasserstein2Dist μ (sampleEmpiricalMeasure x)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  have hx := hasFiniteMoment_sampleEmpiricalMeasure x
  have hy := hasFiniteMoment_sampleEmpiricalMeasure y
  have h₁ := wasserstein2Dist_triangle hμ hy hx
  have h₂ := wasserstein2Dist_triangle hμ hx hy
  have hxy := wasserstein2Dist_sampleEmpiricalMeasure_le_dist x y
  rw [wasserstein2Dist_symm (sampleEmpiricalMeasure y) (sampleEmpiricalMeasure x)] at h₁
  exact ⟨by linarith, by linarith⟩

/-- Continuity of `x ↦ wasserstein2Sq μ (sampleEmpiricalMeasure x)` on `Fin N → X`. -/
theorem continuous_wasserstein2Sq_sampleEmpiricalMeasure_right {X : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (N : ℕ) [NeZero N] :
    Continuous (fun x : Fin N → X ↦ wasserstein2Sq μ (sampleEmpiricalMeasure x)) := by
  simp_rw [wasserstein2Sq_def]
  exact (continuous_wasserstein2Dist_sampleEmpiricalMeasure_right μ hμ N).pow 2

/-- Joint continuity of `(x, y) ↦ wasserstein2Dist (sampleEmpiricalMeasure x)
(sampleEmpiricalMeasure y)` on `(Fin M → X) × (Fin N → X)`. -/
theorem continuous_wasserstein2Dist_sampleEmpiricalMeasure_prod {X : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (M N : ℕ) [NeZero M] [NeZero N] :
    Continuous (fun p : (Fin M → X) × (Fin N → X) ↦
      wasserstein2Dist (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure p.2)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q ↦ ?_).continuous
  rw [NNReal.coe_ofNat, Real.dist_eq, abs_le]
  have hp1 := hasFiniteMoment_sampleEmpiricalMeasure p.1
  have hp2 := hasFiniteMoment_sampleEmpiricalMeasure p.2
  have hq1 := hasFiniteMoment_sampleEmpiricalMeasure q.1
  have hq2 := hasFiniteMoment_sampleEmpiricalMeasure q.2
  have hdx : wasserstein2Dist (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure q.1) ≤
      dist p q := (wasserstein2Dist_sampleEmpiricalMeasure_le_dist p.1 q.1).trans
    (by rw [Prod.dist_eq]; exact le_max_left _ _)
  have hdy : wasserstein2Dist (sampleEmpiricalMeasure p.2) (sampleEmpiricalMeasure q.2) ≤
      dist p q := (wasserstein2Dist_sampleEmpiricalMeasure_le_dist p.2 q.2).trans
    (by rw [Prod.dist_eq]; exact le_max_right _ _)
  have h₁ := (wasserstein2Dist_triangle hp1 hq1 hp2).trans
    (add_le_add le_rfl (wasserstein2Dist_triangle hq1 hq2 hp2))
  have h₂ := (wasserstein2Dist_triangle hq1 hp1 hq2).trans
    (add_le_add le_rfl (wasserstein2Dist_triangle hp1 hp2 hq2))
  rw [wasserstein2Dist_symm (sampleEmpiricalMeasure q.2) (sampleEmpiricalMeasure p.2)] at h₁
  rw [wasserstein2Dist_symm (sampleEmpiricalMeasure q.1) (sampleEmpiricalMeasure p.1)] at h₂
  exact ⟨by linarith, by linarith⟩

/-- Joint continuity of `(x, y) ↦ wasserstein2Sq (sampleEmpiricalMeasure x)
(sampleEmpiricalMeasure y)` on `(Fin M → X) × (Fin N → X)`. -/
theorem continuous_wasserstein2Sq_sampleEmpiricalMeasure_prod {X : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (M N : ℕ) [NeZero M] [NeZero N] :
    Continuous (fun p : (Fin M → X) × (Fin N → X) ↦
      wasserstein2Sq (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure p.2)) := by
  simp_rw [wasserstein2Sq_def]
  exact (continuous_wasserstein2Dist_sampleEmpiricalMeasure_prod M N).pow 2

/-- Pointwise quadratic growth bound on `wasserstein2Sq μ (sampleEmpiricalMeasure x)`. -/
theorem wasserstein2Sq_sampleEmpiricalMeasure_right_le {X : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) {N : ℕ} [NeZero N] (x₀ : X) (x : Fin N → X) :
    wasserstein2Sq μ (sampleEmpiricalMeasure x) ≤
      2 * wasserstein2Sq μ (Measure.dirac x₀) + 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, dist x₀ (x i) ^ 2) :=
  by
    have htri := wasserstein2Sq_le_two_mul_add hμ (TauCeti.hasFiniteMoment_dirac 2 x₀)
      (hasFiniteMoment_sampleEmpiricalMeasure x)
    have havg : wasserstein2Sq (Measure.dirac x₀) (sampleEmpiricalMeasure x) ≤
        (N : ℝ)⁻¹ * ∑ i : Fin N, dist x₀ (x i) ^ 2 := by
      rw [← sampleEmpiricalMeasure_const (N := N) x₀]
      exact wasserstein2Sq_sampleEmpiricalMeasure_le_avg (fun _ ↦ x₀) x
    linarith

/-- Pointwise quadratic growth bound on `wasserstein2Sq (sampleEmpiricalMeasure x)
(sampleEmpiricalMeasure y)` relative to a basepoint `x₀`. -/
theorem wasserstein2Sq_sampleEmpiricalMeasure_prod_le {X : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {M N : ℕ} [NeZero M] [NeZero N] (x₀ : X)
    (x : Fin M → X) (y : Fin N → X) :
    wasserstein2Sq (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y) ≤
      2 * ((M : ℝ)⁻¹ * ∑ i : Fin M, dist x₀ (x i) ^ 2) +
        2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, dist x₀ (y j) ^ 2) := by
  have htri := wasserstein2Sq_le_two_mul_add (hasFiniteMoment_sampleEmpiricalMeasure x)
    (TauCeti.hasFiniteMoment_dirac 2 x₀) (hasFiniteMoment_sampleEmpiricalMeasure y)
  have hx : wasserstein2Sq (sampleEmpiricalMeasure x) (Measure.dirac x₀) ≤
      (M : ℝ)⁻¹ * ∑ i : Fin M, dist x₀ (x i) ^ 2 := by
    rw [wasserstein2Sq_symm, ← sampleEmpiricalMeasure_const (N := M) x₀]
    exact wasserstein2Sq_sampleEmpiricalMeasure_le_avg (fun _ ↦ x₀) x
  have hy : wasserstein2Sq (Measure.dirac x₀) (sampleEmpiricalMeasure y) ≤
      (N : ℝ)⁻¹ * ∑ j : Fin N, dist x₀ (y j) ^ 2 := by
    rw [← sampleEmpiricalMeasure_const (N := N) x₀]
    exact wasserstein2Sq_sampleEmpiricalMeasure_le_avg (fun _ ↦ x₀) y
  linarith

/-- Integrability of `x ↦ wasserstein2Sq μ (sampleEmpiricalMeasure x)` under `Measure.pi`. -/
theorem integrable_wasserstein2Sq_sampleEmpiricalMeasure_pi {X : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (N : ℕ) [NeZero N] :
    Integrable (fun x : Fin N → X ↦ wasserstein2Sq μ (sampleEmpiricalMeasure x))
      (Measure.pi fun _ : Fin N ↦ μ) := by
  obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.mp hμ
  have hx₀_sq : Integrable (fun y : X ↦ dist x₀ y ^ 2) μ := by
    simpa [dist_comm] using (memLp_dist_iff_memLp_edist.mpr hx₀).integrable_sq
  have hdom : Integrable (fun x : Fin N → X ↦ 2 * wasserstein2Sq μ (Measure.dirac x₀) +
      2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, dist x₀ (x i) ^ 2)) (Measure.pi fun _ : Fin N ↦ μ) :=
    (integrable_const _).add (Integrable.const_mul (Integrable.const_mul
      (integrable_finsetSum _ fun i _ ↦
        (MeasureTheory.measurePreserving_eval _ i).hasLaw.integrable_comp hx₀_sq) _) 2)
  refine hdom.mono' (continuous_wasserstein2Sq_sampleEmpiricalMeasure_right μ hμ
    N).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (wasserstein2Sq_nonneg _ _)]
  exact wasserstein2Sq_sampleEmpiricalMeasure_right_le hμ x₀ x

/-- Integrability of `(x, y) ↦ wasserstein2Sq (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y)`
under `(Measure.pi fun _ : Fin M ↦ μ).prod (Measure.pi fun _ : Fin N ↦ μ)`. -/
theorem integrable_wasserstein2Sq_sampleEmpiricalMeasure_pi_prod {X : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (M N : ℕ) [NeZero M] [NeZero N] :
    Integrable (fun p : (Fin M → X) × (Fin N → X) ↦
      wasserstein2Sq (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure p.2))
      ((Measure.pi fun _ : Fin M ↦ μ).prod (Measure.pi fun _ : Fin N ↦ μ)) := by
  obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.mp hμ
  have hx₀_sq : Integrable (fun y : X ↦ dist x₀ y ^ 2) μ := by
    simpa [dist_comm] using (memLp_dist_iff_memLp_edist.mpr hx₀).integrable_sq
  let μM := Measure.pi fun _ : Fin M ↦ μ
  let μN := Measure.pi fun _ : Fin N ↦ μ
  have hM : Integrable (fun x : Fin M → X ↦ 2 * ((M : ℝ)⁻¹ * ∑ i : Fin M, dist x₀ (x i) ^ 2)) μM :=
    Integrable.const_mul (Integrable.const_mul (integrable_finsetSum _ fun i _ ↦
      (MeasureTheory.measurePreserving_eval _ i).hasLaw.integrable_comp hx₀_sq) _) 2
  have hN : Integrable (fun y : Fin N → X ↦ 2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, dist x₀ (y j) ^ 2)) μN :=
    Integrable.const_mul (Integrable.const_mul (integrable_finsetSum _ fun j _ ↦
      (MeasureTheory.measurePreserving_eval _ j).hasLaw.integrable_comp hx₀_sq) _) 2
  refine ((TauCeti.isCoupling_prod μM μN).integrable_add_split hM hN).mono'
    (continuous_wasserstein2Sq_sampleEmpiricalMeasure_prod M N).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (wasserstein2Sq_nonneg _ _)]
  exact wasserstein2Sq_sampleEmpiricalMeasure_prod_le x₀ p.1 p.2

/-! ### Step A: Gluing optimal couplings in finite-dimensional Hilbert spaces -/

section HilbertGluing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def chosenOptCoupling (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) : Measure (E × E) :=
  (exists_isCoupling_integral_eq_wasserstein2Sq hμ hν).choose

private theorem chosenOptCoupling_spec {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    TauCeti.IsCoupling (chosenOptCoupling μ ν hμ hν) μ ν ∧
      Integrable (fun z : E × E ↦ dist z.1 z.2 ^ 2) (chosenOptCoupling μ ν hμ hν) ∧
      ∫ z, dist z.1 z.2 ^ 2 ∂(chosenOptCoupling μ ν hμ hν) = wasserstein2Sq μ ν :=
  (exists_isCoupling_integral_eq_wasserstein2Sq hμ hν).choose_spec

private noncomputable def chosenOptKernel (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) : Kernel E E :=
  have : IsProbabilityMeasure (chosenOptCoupling μ ν hμ hν) :=
    (chosenOptCoupling_spec hμ hν).1.isProbabilityMeasure
  condDistrib Prod.snd Prod.fst (chosenOptCoupling μ ν hμ hν)

private instance isMarkovKernel_chosenOptKernel (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) : IsMarkovKernel (chosenOptKernel μ ν hμ hν) := by
  dsimp [chosenOptKernel]; infer_instance

private theorem compProd_chosenOptKernel {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    μ ⊗ₘ chosenOptKernel μ ν hμ hν = chosenOptCoupling μ ν hμ hν := by
  let γ := chosenOptCoupling μ ν hμ hν
  have hγ := (chosenOptCoupling_spec hμ hν).1
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hcp := compProd_map_condDistrib (μ := γ) measurable_fst.aemeasurable
    measurable_snd.aemeasurable
  have hfst : γ.map Prod.fst = μ := hγ.fst_eq
  have hid : γ.map (fun a : E × E ↦ (a.1, a.2)) = γ := by simp
  rwa [hfst, hid] at hcp

private theorem bind_chosenOptKernel {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) : chosenOptKernel μ ν hμ hν ∘ₘ μ = ν := by
  rw [← Measure.snd_compProd μ (chosenOptKernel μ ν hμ hν), compProd_chosenOptKernel hμ hν]
  exact (chosenOptCoupling_spec hμ hν).1.snd_eq

private noncomputable def barycentricDisp (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) (z : E) : E :=
  ∫ y, (y - z) ∂(chosenOptKernel μ ν hμ hν z)

private theorem memLp_barycentricDisp {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) : MemLp (barycentricDisp μ ν hμ hν) 2 μ := by
  let κ := chosenOptKernel μ ν hμ hν
  have hγ := chosenOptCoupling_spec hμ hν
  have : IsProbabilityMeasure (chosenOptCoupling μ ν hμ hν) := hγ.1.isProbabilityMeasure
  have hsm : StronglyMeasurable (barycentricDisp μ ν hμ hν) :=
    (continuous_snd.sub continuous_fst).stronglyMeasurable.integral_condDistrib
  have hint_sq_γ : Integrable (fun p : E × E ↦ ‖p.2 - p.1‖ ^ 2) (chosenOptCoupling μ ν hμ hν) := by
    simpa [dist_eq_norm, norm_sub_rev] using hγ.2.1
  rw [← compProd_chosenOptKernel hμ hν] at hint_sq_γ
  have hκ_sq := (Measure.integrable_compProd_iff (by fun_prop)).mp hint_sq_γ
  have hnorm_le : ∀ᵐ z ∂μ, ‖barycentricDisp μ ν hμ hν z‖ ^ 2 ≤ ∫ y, ‖y - z‖ ^ 2 ∂κ z := by
    filter_upwards [hκ_sq.1] with z hz_sq
    have : IsProbabilityMeasure (κ z) := IsMarkovKernel.isProbabilityMeasure z
    let m : ℝ := ∫ y, ‖y - z‖ ∂κ z
    have hz_norm : Integrable (fun y : E ↦ ‖y - z‖) (κ z) :=
      (((memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hz_sq).integrable one_le_two).norm
    have hnb : ‖barycentricDisp μ ν hμ hν z‖ ≤ m := norm_integral_le_integral_norm _
    have hvar : 0 ≤ ∫ y, (‖y - z‖ - m) ^ 2 ∂κ z := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ y, (‖y - z‖ - m) ^ 2 ∂κ z = (∫ y, ‖y - z‖ ^ 2 ∂κ z) - m ^ 2 := by
      have heq : (fun y : E ↦ (‖y - z‖ - m) ^ 2) =
          fun y ↦ ‖y - z‖ ^ 2 - 2 * m * ‖y - z‖ + m ^ 2 := by ext y; ring
      rw [heq, integral_add (f := fun y : E ↦ ‖y - z‖ ^ 2 - 2 * m * ‖y - z‖)
        (hz_sq.sub (hz_norm.const_mul (2 * m))) (integrable_const _),
        integral_sub (f := fun y : E ↦ ‖y - z‖ ^ 2) hz_sq (hz_norm.const_mul (2 * m)),
        integral_const_mul, integral_const]
      simp [m, probReal_univ]; ring
    rw [hexp] at hvar
    nlinarith [hnb, norm_nonneg (barycentricDisp μ ν hμ hν z),
      (integral_nonneg fun _ ↦ norm_nonneg _ : 0 ≤ m)]
  have hdom : Integrable (fun z : E ↦ ∫ y, ‖y - z‖ ^ 2 ∂κ z) μ :=
    hκ_sq.2.congr (.of_forall fun _ ↦
      integral_congr_ae (.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)))
  refine (memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable).mpr
    (hdom.mono' (hsm.norm.pow 2).aestronglyMeasurable ?_)
  filter_upwards [hnorm_le] with z hz; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hz

private noncomputable def barycentricLp (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) : Lp E 2 μ :=
  (memLp_barycentricDisp hμ hν).toLp (barycentricDisp μ ν hμ hν)

private theorem isCoupling_glued_prod {μ ν₁ ν₂ : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν₁ : TauCeti.HasFiniteMoment 2 ν₁) (hν₂ : TauCeti.HasFiniteMoment 2 ν₂) :
    TauCeti.IsCoupling ((chosenOptKernel μ ν₁ hμ hν₁ ×ₖ chosenOptKernel μ ν₂ hμ hν₂) ∘ₘ μ)
      ν₁ ν₂ := by
  refine ⟨?_, ?_⟩
  · ext s hs
    have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set E) := by ext p; simp
    rw [Measure.fst_apply hs, Measure.bind_apply (measurable_fst hs) (Kernel.aemeasurable _)]
    simp_rw [hpre, Kernel.prod_apply_prod, measure_univ, mul_one]
    rw [← Measure.bind_apply hs (Kernel.aemeasurable _)]
    exact congrArg (· s) (bind_chosenOptKernel hμ hν₁)
  · ext s hs
    have hpre : Prod.snd ⁻¹' s = (Set.univ : Set E) ×ˢ s := by ext p; simp
    rw [Measure.snd_apply hs, Measure.bind_apply (measurable_snd hs) (Kernel.aemeasurable _)]
    simp_rw [hpre, Kernel.prod_apply_prod, measure_univ, one_mul]
    rw [← Measure.bind_apply hs (Kernel.aemeasurable _)]
    exact congrArg (· s) (bind_chosenOptKernel hμ hν₂)

private theorem wasserstein2Sq_le_add_sub_two_inner_barycentricLp {μ ν₁ ν₂ : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν₁ : TauCeti.HasFiniteMoment 2 ν₁)
    (hν₂ : TauCeti.HasFiniteMoment 2 ν₂) :
    wasserstein2Sq ν₁ ν₂ ≤ wasserstein2Sq μ ν₁ + wasserstein2Sq μ ν₂ -
      2 * ⟪barycentricLp μ ν₁ hμ hν₁, barycentricLp μ ν₂ hμ hν₂⟫_ℝ := by
  let κ₁ := chosenOptKernel μ ν₁ hμ hν₁
  let κ₂ := chosenOptKernel μ ν₂ hμ hν₂
  have hπ := isCoupling_glued_prod hμ hν₁ hν₂
  have hint_π := integrable_dist_sq_of_isCoupling hν₁ hν₂ hπ
  have hW_le := wasserstein2Sq_le_integral_of_isCoupling hπ hint_π
  have hbind : ∫ q, dist q.1 q.2 ^ 2 ∂((κ₁ ×ₖ κ₂) ∘ₘ μ) =
      ∫ z, (∫ q, dist q.1 q.2 ^ 2 ∂(κ₁ ×ₖ κ₂) z) ∂μ :=
    Measure.integral_bind (Kernel.measurable _).aemeasurable hint_π
  have hγ₁ := chosenOptCoupling_spec hμ hν₁
  have hγ₂ := chosenOptCoupling_spec hμ hν₂
  have hint_γ₁ : Integrable (fun p : E × E ↦ ‖p.2 - p.1‖ ^ 2) (μ ⊗ₘ κ₁) := by
    rw [compProd_chosenOptKernel hμ hν₁]; simpa [dist_eq_norm, norm_sub_rev] using hγ₁.2.1
  have hint_γ₂ : Integrable (fun p : E × E ↦ ‖p.2 - p.1‖ ^ 2) (μ ⊗ₘ κ₂) := by
    rw [compProd_chosenOptKernel hμ hν₂]; simpa [dist_eq_norm, norm_sub_rev] using hγ₂.2.1
  have hκ₁_iff := (Measure.integrable_compProd_iff (by fun_prop)).mp hint_γ₁
  have hκ₂_iff := (Measure.integrable_compProd_iff (by fun_prop)).mp hint_γ₂
  have hinner_eval : ∀ᵐ z ∂μ, ∫ q, dist q.1 q.2 ^ 2 ∂(κ₁ ×ₖ κ₂) z =
      ((∫ y, ‖y - z‖ ^ 2 ∂κ₁ z) + (∫ y, ‖y - z‖ ^ 2 ∂κ₂ z)) -
        2 * ⟪barycentricDisp μ ν₁ hμ hν₁ z, barycentricDisp μ ν₂ hμ hν₂ z⟫_ℝ := by
    filter_upwards [hκ₁_iff.1, hκ₂_iff.1] with z hz₁_sq hz₂_sq
    have : IsProbabilityMeasure (κ₁ z) := IsMarkovKernel.isProbabilityMeasure z
    have : IsProbabilityMeasure (κ₂ z) := IsMarkovKernel.isProbabilityMeasure z
    have hz₁_sub := ((memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hz₁_sq).integrable
      one_le_two
    have hz₂_sub := ((memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hz₂_sq).integrable
      one_le_two
    rw [Kernel.prod_apply]
    have hcoup_z := TauCeti.isCoupling_prod (κ₁ z) (κ₂ z)
    have ht1 := hcoup_z.integrable_comp_fst hz₁_sq
    have ht2 := hcoup_z.integrable_comp_snd hz₂_sq
    have ht_in : Integrable (fun q : E × E ↦ ⟪q.1 - z, q.2 - z⟫_ℝ) ((κ₁ z).prod (κ₂ z)) := by
      refine (ht1.add ht2).mono' (by fun_prop) (.of_forall fun q ↦ ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs]
      nlinarith [abs_real_inner_le_norm (q.1 - z) (q.2 - z), sq_nonneg (‖q.1 - z‖ - ‖q.2 - z‖)]
    have hexp : (fun q : E × E ↦ dist q.1 q.2 ^ 2) =
        fun q ↦ (‖q.1 - z‖ ^ 2 + ‖q.2 - z‖ ^ 2) - 2 * ⟪q.1 - z, q.2 - z⟫_ℝ := by
      ext q; have hsub : q.1 - q.2 = (q.1 - z) - (q.2 - z) := by abel
      rw [dist_eq_norm, hsub, norm_sub_sq_real]; ring
    rw [hexp, integral_sub (f := fun q : E × E ↦ ‖q.1 - z‖ ^ 2 + ‖q.2 - z‖ ^ 2) (ht1.add ht2)
      (ht_in.const_mul 2), integral_add (f := fun q : E × E ↦ ‖q.1 - z‖ ^ 2) ht1 ht2,
      integral_const_mul, hcoup_z.integral_comp_fst hz₁_sq.aestronglyMeasurable,
      hcoup_z.integral_comp_snd hz₂_sq.aestronglyMeasurable, MeasureTheory.integral_prod _ ht_in]
    have hstep : ∀ y₁ : E, ∫ y₂, ⟪y₁ - z, y₂ - z⟫_ℝ ∂κ₂ z =
        ⟪barycentricDisp μ ν₂ hμ hν₂ z, y₁ - z⟫_ℝ := fun y₁ ↦ by
      rw [integral_inner hz₂_sub (y₁ - z), real_inner_comm]; rfl
    simp_rw [hstep]
    rw [integral_inner hz₁_sub (barycentricDisp μ ν₂ hμ hν₂ z), real_inner_comm]; rfl
  have hint_f1 : Integrable (fun z : E ↦ ∫ y, ‖y - z‖ ^ 2 ∂κ₁ z) μ :=
    hκ₁_iff.2.congr (.of_forall fun _ ↦
      integral_congr_ae (.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)))
  have hint_f2 : Integrable (fun z : E ↦ ∫ y, ‖y - z‖ ^ 2 ∂κ₂ z) μ :=
    hκ₂_iff.2.congr (.of_forall fun _ ↦
      integral_congr_ae (.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)))
  let u₁ := barycentricLp μ ν₁ hμ hν₁
  let u₂ := barycentricLp μ ν₂ hμ hν₂
  have hint_in :
      Integrable (fun z : E ↦ ⟪barycentricDisp μ ν₁ hμ hν₁ z, barycentricDisp μ ν₂ hμ hν₂ z⟫_ℝ)
        μ := by
    refine (L2.integrable_inner u₁ u₂).congr ?_
    filter_upwards [(memLp_barycentricDisp hμ hν₁).coeFn_toLp,
      (memLp_barycentricDisp hμ hν₂).coeFn_toLp] with z hz₁ hz₂
    dsimp only [u₁, u₂, barycentricLp]; rw [hz₁, hz₂]
  have hsum_int : ∫ z, (∫ q, dist q.1 q.2 ^ 2 ∂(κ₁ ×ₖ κ₂) z) ∂μ =
      (∫ z, (∫ y, ‖y - z‖ ^ 2 ∂κ₁ z) ∂μ) + (∫ z, (∫ y, ‖y - z‖ ^ 2 ∂κ₂ z) ∂μ) - 2 * ⟪u₁, u₂⟫_ℝ :=
    by
      rw [integral_congr_ae hinner_eval,
        integral_sub (f := fun z : E ↦ (∫ y, ‖y - z‖ ^ 2 ∂κ₁ z) + ∫ y, ‖y - z‖ ^ 2 ∂κ₂ z)
          (hint_f1.add hint_f2) (hint_in.const_mul 2),
        integral_add (f := fun z : E ↦ ∫ y, ‖y - z‖ ^ 2 ∂κ₁ z) hint_f1 hint_f2, integral_const_mul]
      congr 2; rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(memLp_barycentricDisp hμ hν₁).coeFn_toLp,
        (memLp_barycentricDisp hμ hν₂).coeFn_toLp] with z hz₁ hz₂
      dsimp only [u₁, u₂, barycentricLp]; rw [hz₁, hz₂]
  have hw1 : ∫ z, (∫ y, ‖y - z‖ ^ 2 ∂κ₁ z) ∂μ = wasserstein2Sq μ ν₁ := by
    rw [← Measure.integral_compProd hint_γ₁, compProd_chosenOptKernel hμ hν₁, ← hγ₁.2.2]
    exact integral_congr_ae (.of_forall fun p ↦ by simp [dist_eq_norm, norm_sub_rev])
  have hw2 : ∫ z, (∫ y, ‖y - z‖ ^ 2 ∂κ₂ z) ∂μ = wasserstein2Sq μ ν₂ := by
    rw [← Measure.integral_compProd hint_γ₂, compProd_chosenOptKernel hμ hν₂, ← hγ₂.2.2]
    exact integral_congr_ae (.of_forall fun p ↦ by simp [dist_eq_norm, norm_sub_rev])
  linarith [hW_le, hbind, hsum_int, hw1, hw2]

/-- **Hilbert-space weighted coupling gluing inequality.** For any finite family of finite-moment
probability measures `{ν_q}_{q ∈ s}` in a finite-dimensional real inner product space `E` and
probability weights `p_q ≥ 0` summing to `1`, gluing optimal couplings along `μ` yields
`∑_{q, r} p_q p_r W₂(ν_q, ν_r)² ≤ 2 ∑_q p_q W₂(μ, ν_q)²`. -/
theorem sum_mul_wasserstein2Sq_le {ι : Type*} (s : Finset ι) {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) (ν : ι → Measure E)
    [∀ q, IsProbabilityMeasure (ν q)] (hν : ∀ q, TauCeti.HasFiniteMoment 2 (ν q)) (p : ι → ℝ)
    (hp_nonneg : ∀ q ∈ s, 0 ≤ p q) (hp_sum : ∑ q ∈ s, p q = 1) :
    ∑ q ∈ s, ∑ r ∈ s, p q * p r * wasserstein2Sq (ν q) (ν r) ≤
      2 * ∑ q ∈ s, p q * wasserstein2Sq μ (ν q) := by
  let u : ι → Lp E 2 μ := fun q ↦ barycentricLp μ (ν q) hμ (hν q)
  have hpair : ∑ q ∈ s, ∑ r ∈ s, p q * p r * wasserstein2Sq (ν q) (ν r) ≤
      ∑ q ∈ s, ∑ r ∈ s,
        p q * p r * (wasserstein2Sq μ (ν q) + wasserstein2Sq μ (ν r) - 2 * ⟪u q, u r⟫_ℝ) :=
    Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun r hr ↦
      mul_le_mul_of_nonneg_left (wasserstein2Sq_le_add_sub_two_inner_barycentricLp hμ (hν q)
        (hν r)) (mul_nonneg (hp_nonneg q hq) (hp_nonneg r hr))
  have h1 : ∑ q ∈ s, ∑ r ∈ s, p q * p r * wasserstein2Sq μ (ν q) =
      ∑ q ∈ s, p q * wasserstein2Sq μ (ν q) := by
    calc ∑ q ∈ s, ∑ r ∈ s, p q * p r * wasserstein2Sq μ (ν q)
        = ∑ q ∈ s, (p q * wasserstein2Sq μ (ν q)) * (∑ r ∈ s, p r) :=
          Finset.sum_congr rfl fun q _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ q ∈ s, p q * wasserstein2Sq μ (ν q) := by simp [hp_sum]
  have h2 : ∑ q ∈ s, ∑ r ∈ s, p q * p r * wasserstein2Sq μ (ν r) =
      ∑ r ∈ s, p r * wasserstein2Sq μ (ν r) := by
    rw [Finset.sum_comm]
    calc ∑ r ∈ s, ∑ q ∈ s, p q * p r * wasserstein2Sq μ (ν r)
        = ∑ r ∈ s, (p r * wasserstein2Sq μ (ν r)) * (∑ q ∈ s, p q) :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
      _ = ∑ r ∈ s, p r * wasserstein2Sq μ (ν r) := by simp [hp_sum]
  have hinner_nonneg : 0 ≤ ∑ q ∈ s, ∑ r ∈ s, p q * p r * ⟪u q, u r⟫_ℝ := by
    have heq : ∑ q ∈ s, ∑ r ∈ s, p q * p r * ⟪u q, u r⟫_ℝ =
        ⟪∑ q ∈ s, p q • u q, ∑ r ∈ s, p r • u r⟫_ℝ := by
      rw [sum_inner]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [inner_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [heq]; exact real_inner_self_nonneg
  have hsplit : ∑ q ∈ s, ∑ r ∈ s,
      p q * p r * (wasserstein2Sq μ (ν q) + wasserstein2Sq μ (ν r) - 2 * ⟪u q, u r⟫_ℝ) =
      (∑ q ∈ s, ∑ r ∈ s, p q * p r * wasserstein2Sq μ (ν q)) +
        (∑ q ∈ s, ∑ r ∈ s, p q * p r * wasserstein2Sq μ (ν r)) -
        2 * (∑ q ∈ s, ∑ r ∈ s, p q * p r * ⟪u q, u r⟫_ℝ) := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [hpair, h1, h2, hinner_nonneg]

end HilbertGluing

/-! ### Step B: Equal-sample-size i.i.d. empirical `W₂²` bound -/

private theorem young_sq_le {u v η : ℝ} (hη : 0 < η) :
    (u + v) ^ 2 ≤ (1 + η) * u ^ 2 + (1 + η⁻¹) * v ^ 2 := by
  have hmul : 0 ≤ η * ((1 + η) * u ^ 2 + (1 + η⁻¹) * v ^ 2 - (u + v) ^ 2) := by
    calc 0 ≤ (η * u - v) ^ 2 := sq_nonneg _
      _ = η * ((1 + η) * u ^ 2 + (1 + η⁻¹) * v ^ 2 - (u + v) ^ 2) := by field_simp [hη.ne']; ring
  linarith [nonneg_of_mul_nonneg_right hmul hη]

/-- **Equal-sample-size empirical `W₂²` bound (`K = K`).** In a finite-dimensional real inner
product space `E`, for `K` i.i.d. draws `x, y ~ μ^⊗K`,
`𝔼[W₂(x̂_K, ŷ_K)²] ≤ 2 𝔼[W₂(μ, x̂_K)²]`. -/
theorem integral_wasserstein2Sq_empirical_eq_size_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : ℕ} [NeZero K] {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    ∫ p : (Fin K → E) × (Fin K → E),
        wasserstein2Sq (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure p.2)
          ∂((Measure.pi fun _ : Fin K ↦ μ).prod (Measure.pi fun _ : Fin K ↦ μ)) ≤
      2 * ∫ x : Fin K → E, wasserstein2Sq μ (sampleEmpiricalMeasure x)
        ∂(Measure.pi fun _ : Fin K ↦ μ) := by
  let μK : Measure (Fin K → E) := Measure.pi fun _ : Fin K ↦ μ
  let LHS : ℝ := ∫ p : (Fin K → E) × (Fin K → E),
    wasserstein2Sq (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure p.2) ∂(μK.prod μK)
  let RHS : ℝ := ∫ x : Fin K → E, wasserstein2Sq μ (sampleEmpiricalMeasure x) ∂μK
  have hRHS_nonneg : 0 ≤ RHS := integral_nonneg fun _ ↦ wasserstein2Sq_nonneg _ _
  let S : (Fin K → E) → ℝ := fun x ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, ‖x i‖ ^ 2
  have hS_nonneg : ∀ x, 0 ≤ S x := fun _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hS_int : Integrable S μK := Integrable.const_mul (integrable_finsetSum _ fun i _ ↦
    (MeasureTheory.measurePreserving_eval _ i).hasLaw.integrable_comp
      ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hμ.memLp_id)) _
  have h_eta : ∀ η : ℝ, 0 < η → LHS ≤ 2 * (1 + η) ^ 2 * RHS := by
    classical
    intro η hη; refine le_of_forall_pos_le_add fun γ_err hγ_err ↦ ?_
    let C_coeff : ℝ := 2 * (1 + η) * (1 + η⁻¹) + 4 * (1 + η⁻¹)
    have hC_pos : 0 < C_coeff := by positivity
    let ε : ℝ := γ_err / (2 * C_coeff)
    have hε_pos : 0 < ε := div_pos hγ_err (by positivity)
    have htend :
        Tendsto (fun n : ℕ ↦ ∫ x, (Metric.closedBall (0 : Fin K → E) (n : ℝ))ᶜ.indicator S x ∂μK)
          atTop (𝓝 (∫ _ : Fin K → E, (0 : ℝ) ∂μK)) := by
      refine tendsto_integral_of_dominated_convergence S
        (fun _ ↦ hS_int.aestronglyMeasurable.indicator isClosed_closedBall.measurableSet.compl)
        hS_int (fun _ ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
      · rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun y _ ↦ hS_nonneg y) x)]
        exact Set.indicator_le_self' (fun y _ ↦ hS_nonneg y) x
      · obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖x‖
        refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
        have hx_mem : x ∈ Metric.closedBall (0 : Fin K → E) (n : ℝ) := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hN₀.le.trans (Nat.cast_le.mpr hn)
        exact Set.indicator_of_notMem (not_notMem.mpr hx_mem) S
    rw [integral_zero] at htend
    obtain ⟨nR, hnR⟩ := Metric.tendsto_atTop.mp htend ε hε_pos
    let R : ℝ := (nR : ℝ)
    let Cset : Set (Fin K → E) := Metric.closedBall (0 : Fin K → E) R
    let Tset : Set (Fin K → E) := Csetᶜ
    have hT_int_lt : ∫ x, Tset.indicator S x ∂μK < ε := by
      have h := hnR nR le_rfl
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (integral_nonneg fun x ↦ Set.indicator_nonneg (fun y _ ↦ hS_nonneg y) x)]
        at h
    let δ : ℝ := √ε
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hε_pos
    have hδ_sq : δ ^ 2 = ε := Real.sq_sqrt hε_pos.le
    obtain ⟨centers, hcover⟩ := (isCompact_closedBall (0 : Fin K → E) R).elim_finite_subcover
      (fun x : Fin K → E ↦ Metric.ball x (δ / 2)) (fun _ ↦ isOpen_ball)
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hδ_pos)⟩)
    let m : ℕ := centers.card
    let c : Fin m → (Fin K → E) := fun k ↦ (centers.equivFin.symm k).val
    have hcover_fin : Cset ⊆ ⋃ k : Fin m, Metric.ball (c k) (δ / 2) := fun x hx ↦ by
      obtain ⟨z, hz_mem, hxz⟩ := Set.mem_iUnion₂.mp (hcover hx)
      exact Set.mem_iUnion.mpr ⟨centers.equivFin ⟨z, hz_mem⟩, by simpa [c] using hxz⟩
    let B : Fin m → Set (Fin K → E) := fun k ↦ (Cset ∩ Metric.ball (c k) (δ / 2)) \
      ⋃ j ∈ Finset.univ.filter (· < k), Metric.ball (c j) (δ / 2)
    let A : Option (Fin m) → Set (Fin K → E) := fun q ↦ q.elim Tset B
    let a : Option (Fin m) → (Fin K → E) := fun q ↦
      q.elim 0 (fun k ↦ if h : (B k).Nonempty then h.some else 0)
    have hA_meas : ∀ q, MeasurableSet (A q) := by
      rintro (_ | k)
      · exact isClosed_closedBall.measurableSet.compl
      · exact (isClosed_closedBall.measurableSet.inter isOpen_ball.measurableSet).diff
          (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ isOpen_ball.measurableSet)
    have hA_disj :
        Set.Pairwise (↑(Finset.univ : Finset (Option (Fin m)))) (Function.onFun Disjoint A) := by
      rintro (_ | k₁) _ (_ | k₂) _ hne <;> rw [Function.onFun, Set.disjoint_left] <;>
        intro x hx₁ hx₂
      · exact hne rfl
      · exact hx₁ hx₂.1.1
      · exact hx₂ hx₁.1.1
      · rcases lt_or_gt_of_ne (fun h : k₁ = k₂ ↦ hne (congrArg some h)) with hlt | hgt
        · exact hx₂.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) hx₁.1.2)
        · exact hx₁.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩) hx₂.1.2)
    have hA_cover : ⋃ q ∈ (Finset.univ : Finset (Option (Fin m))), A q = Set.univ := by
      ext x; simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hxC : x ∈ Cset
      · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcover_fin hxC)
        let hits := Finset.univ.filter fun j : Fin m ↦ x ∈ Metric.ball (c j) (δ / 2)
        have hne : hits.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxk⟩⟩
        refine ⟨some (hits.min' hne), ⟨hxC, (Finset.mem_filter.mp (hits.min'_mem hne)).2⟩, ?_⟩
        intro hx_prev; obtain ⟨j, hj_lt, hxj⟩ := Set.mem_iUnion₂.mp hx_prev
        exact not_lt_of_ge (hits.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩))
          (Finset.mem_filter.mp hj_lt).2
      · exact ⟨none, hxC⟩
    let p_wt : Option (Fin m) → ℝ := fun q ↦ μK.real (A q)
    have hp_nonneg : ∀ q ∈ (Finset.univ : Finset (Option (Fin m))), 0 ≤ p_wt q :=
      fun _ _ ↦ measureReal_nonneg
    have hp_sum : ∑ q : Option (Fin m), p_wt q = 1 := by
      dsimp [p_wt]
      rw [← measureReal_biUnion_finset hA_disj (fun q _ ↦ hA_meas q), hA_cover, probReal_univ]
    have hA_ind_eq : ∀ {f : Option (Fin m) → (Fin K → E) → ℝ} {q : Option (Fin m)}
        {x : Fin K → E}, x ∈ A q → (∑ r : Option (Fin m), (A r).indicator (f r) x) = f q x := by
      intro f q x hxq; rw [Finset.sum_eq_single q]
      · exact Set.indicator_of_mem hxq _
      · intro r _ hrq; exact Set.indicator_of_notMem
          (Set.disjoint_left.mp (hA_disj (Finset.mem_univ q) (Finset.mem_univ r) hrq.symm) hxq) _
      · intro habs; exact False.elim (habs (Finset.mem_univ q))
    let e_fn : (Fin K → E) → ℝ := fun x ↦ ∑ q : Option (Fin m), (A q).indicator
      (fun y ↦ wasserstein2Dist (sampleEmpiricalMeasure y) (sampleEmpiricalMeasure (a q))) x
    have he_meas : AEStronglyMeasurable e_fn μK := Finset.aestronglyMeasurable_fun_sum _ fun q _ ↦
      by
        have hcont : Continuous (fun y : Fin K → E ↦
            wasserstein2Dist (sampleEmpiricalMeasure y) (sampleEmpiricalMeasure (a q))) := by
          simpa [wasserstein2Dist_symm] using
            continuous_wasserstein2Dist_sampleEmpiricalMeasure_right (sampleEmpiricalMeasure (a q))
              (hasFiniteMoment_sampleEmpiricalMeasure (a q)) K
        exact hcont.aestronglyMeasurable.indicator (hA_meas q)
    have he_sq_le : ∀ x : Fin K → E, e_fn x ^ 2 ≤ δ ^ 2 + Tset.indicator S x := fun x ↦ by
      obtain ⟨q, _, hxq⟩ := Set.mem_iUnion₂.mp (hA_cover ▸ Set.mem_univ x)
      dsimp only [e_fn]; rw [hA_ind_eq hxq]
      cases q with
      | none =>
        rw [Set.indicator_of_mem (show x ∈ Tset from hxq)]
        have hle_S :
            wasserstein2Sq (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure (0 : Fin K → E)) ≤
              S x := by
          simpa [S, dist_zero_right] using wasserstein2Sq_sampleEmpiricalMeasure_le_avg x 0
        rw [wasserstein2Sq_def] at hle_S
        change wasserstein2Dist (sampleEmpiricalMeasure x)
          (sampleEmpiricalMeasure (0 : Fin K → E)) ^ 2 ≤ _
        linarith [sq_nonneg δ]
      | some k =>
        have hne_Bk : (B k).Nonempty := ⟨x, hxq⟩
        have ha_mem : a (some k) ∈ B k := by
          simp only [a, Option.elim_some, hne_Bk, ↓reduceDIte]; exact hne_Bk.some_mem
        have hdist_le : dist x (a (some k)) ≤ δ := by
          linarith [Metric.mem_ball.mp hxq.1.2, Metric.mem_ball.mp ha_mem.1.2,
            dist_triangle_right x (a (some k)) (c k)]
        have hw_sq := pow_le_pow_left₀ (wasserstein2Dist_nonneg _ _)
          ((wasserstein2Dist_sampleEmpiricalMeasure_le_dist x (a (some k))).trans hdist_le) 2
        linarith [Set.indicator_nonneg (s := Tset) (fun y _ ↦ hS_nonneg y) x]
    have he_sq_int : Integrable (fun x : Fin K → E ↦ e_fn x ^ 2) μK :=
      ((integrable_const _).add (hS_int.indicator isClosed_closedBall.measurableSet.compl)).mono'
        (he_meas.pow 2) (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact he_sq_le x)
    have hint_e_lt : ∫ x, e_fn x ^ 2 ∂μK < 2 * ε := by
      have hT_ind_int : Integrable (Tset.indicator S) μK :=
        hS_int.indicator isClosed_closedBall.measurableSet.compl
      have hle_int := integral_mono_ae he_sq_int ((integrable_const (δ ^ 2)).add hT_ind_int)
        (.of_forall he_sq_le)
      dsimp only [Pi.add_apply] at hle_int
      rw [integral_add (μ := μK) (integrable_const _) hT_ind_int, integral_const] at hle_int
      simp only [probReal_univ, one_smul] at hle_int; linarith [hδ_sq, hT_int_lt]
    let disc_pair : (Fin K → E) × (Fin K → E) → ℝ := fun p ↦
      ∑ q : Option (Fin m), ∑ r : Option (Fin m), (A q ×ˢ A r).indicator
        (fun _ ↦ wasserstein2Sq (sampleEmpiricalMeasure (a q)) (sampleEmpiricalMeasure (a r))) p
    let disc_single : (Fin K → E) → ℝ := fun x ↦ ∑ q : Option (Fin m),
      (A q).indicator (fun _ ↦ wasserstein2Sq μ (sampleEmpiricalMeasure (a q))) x
    have hdisc_pair_int : Integrable disc_pair (μK.prod μK) :=
      integrable_finsetSum _ fun q _ ↦ integrable_finsetSum _ fun r _ ↦
        (integrable_const _).indicator ((hA_meas q).prod (hA_meas r))
    have hdisc_single_int : Integrable disc_single μK :=
      integrable_finsetSum _ fun q _ ↦ (integrable_const _).indicator (hA_meas q)
    have hdisc_pair_eq : ∫ p, disc_pair p ∂(μK.prod μK) =
        ∑ q : Option (Fin m), ∑ r : Option (Fin m), p_wt q * p_wt r *
          wasserstein2Sq (sampleEmpiricalMeasure (a q)) (sampleEmpiricalMeasure (a r)) := by
      dsimp [disc_pair]
      rw [integral_finsetSum _ fun q _ ↦ integrable_finsetSum _ fun r _ ↦
        (integrable_const _).indicator ((hA_meas q).prod (hA_meas r))]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [integral_finsetSum _ fun r _ ↦
        (integrable_const _).indicator ((hA_meas q).prod (hA_meas r))]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_indicator_const _ ((hA_meas q).prod (hA_meas r))]
      simp [p_wt, Measure.real, Measure.prod_prod, ENNReal.toReal_mul, smul_eq_mul, mul_assoc]
    have hdisc_single_eq : ∫ x, disc_single x ∂μK =
        ∑ q : Option (Fin m), p_wt q * wasserstein2Sq μ (sampleEmpiricalMeasure (a q)) := by
      dsimp [disc_single]
      rw [integral_finsetSum _ fun q _ ↦ (integrable_const _).indicator (hA_meas q)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [integral_indicator_const _ (hA_meas q)]; simp [p_wt, smul_eq_mul]
    have hLHS_pt : ∀ p : (Fin K → E) × (Fin K → E),
        wasserstein2Sq (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure p.2) ≤
          (1 + η) * disc_pair p + 2 * (1 + η⁻¹) * (e_fn p.1 ^ 2 + e_fn p.2 ^ 2) := fun p ↦ by
      obtain ⟨q, _, hpq⟩ := Set.mem_iUnion₂.mp (hA_cover ▸ Set.mem_univ p.1)
      obtain ⟨r, _, hpr⟩ := Set.mem_iUnion₂.mp (hA_cover ▸ Set.mem_univ p.2)
      have hdp : disc_pair p =
          wasserstein2Sq (sampleEmpiricalMeasure (a q)) (sampleEmpiricalMeasure (a r)) := by
        dsimp [disc_pair]; rw [Finset.sum_eq_single q, Finset.sum_eq_single r]
        · exact Set.indicator_of_mem (Set.mem_prod.mpr ⟨hpq, hpr⟩) _
        · intro r' _ hrr'; exact Set.indicator_of_notMem (fun h ↦ Set.disjoint_left.mp
            (hA_disj (Finset.mem_univ r) (Finset.mem_univ r') hrr'.symm) hpr
            (Set.mem_prod.mp h).2) _
        · intro habs; exact False.elim (habs (Finset.mem_univ r))
        · intro q' _ hqq'; exact Finset.sum_eq_zero fun r' _ ↦ Set.indicator_of_notMem (fun h ↦
            Set.disjoint_left.mp (hA_disj (Finset.mem_univ q) (Finset.mem_univ q') hqq'.symm) hpq
              (Set.mem_prod.mp h).1) _
        · intro habs; exact False.elim (habs (Finset.mem_univ q))
      dsimp only [e_fn]; rw [hdp, hA_ind_eq hpq, hA_ind_eq hpr]
      let u := wasserstein2Dist (sampleEmpiricalMeasure (a q)) (sampleEmpiricalMeasure (a r))
      let v1 := wasserstein2Dist (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure (a q))
      let v2 := wasserstein2Dist (sampleEmpiricalMeasure p.2) (sampleEmpiricalMeasure (a r))
      have h₁ := wasserstein2Dist_triangle (hasFiniteMoment_sampleEmpiricalMeasure p.1)
        (hasFiniteMoment_sampleEmpiricalMeasure (a q)) (hasFiniteMoment_sampleEmpiricalMeasure p.2)
      have h₂ := wasserstein2Dist_triangle (hasFiniteMoment_sampleEmpiricalMeasure (a q))
        (hasFiniteMoment_sampleEmpiricalMeasure (a r)) (hasFiniteMoment_sampleEmpiricalMeasure p.2)
      rw [wasserstein2Dist_symm (sampleEmpiricalMeasure (a r)) (sampleEmpiricalMeasure p.2)] at h₂
      have htri : wasserstein2Dist (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure p.2) ≤
          u + (v1 + v2) := by dsimp [u, v1, v2]; linarith
      have hsq1 : wasserstein2Sq (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure p.2) ≤
          (u + (v1 + v2)) ^ 2 := by
        rw [wasserstein2Sq_def]; exact pow_le_pow_left₀ (wasserstein2Dist_nonneg _ _) htri 2
      have hyoung := young_sq_le (u := u) (v := v1 + v2) hη
      have hv : (v1 + v2) ^ 2 ≤ 2 * (v1 ^ 2 + v2 ^ 2) := by nlinarith [sq_nonneg (v1 - v2)]
      have hmul2 := mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ 1 + η⁻¹)
      rw [wasserstein2Sq_def, wasserstein2Sq_def] at *; dsimp [u, v1, v2] at *; linarith
    have hRHS_pt : ∀ x : Fin K → E, disc_single x ≤
        (1 + η) * wasserstein2Sq μ (sampleEmpiricalMeasure x) + (1 + η⁻¹) * e_fn x ^ 2 := fun x ↦ by
      obtain ⟨q, _, hxq⟩ := Set.mem_iUnion₂.mp (hA_cover ▸ Set.mem_univ x)
      dsimp only [disc_single, e_fn]; rw [hA_ind_eq hxq, hA_ind_eq hxq]
      have htri := wasserstein2Dist_triangle hμ (hasFiniteMoment_sampleEmpiricalMeasure x)
        (hasFiniteMoment_sampleEmpiricalMeasure (a q))
      have hsq1 : wasserstein2Sq μ (sampleEmpiricalMeasure (a q)) ≤
          (wasserstein2Dist μ (sampleEmpiricalMeasure x) +
            wasserstein2Dist (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure (a q))) ^ 2 := by
        rw [wasserstein2Sq_def]; exact pow_le_pow_left₀ (wasserstein2Dist_nonneg _ _) htri 2
      have hyoung := young_sq_le (u := wasserstein2Dist μ (sampleEmpiricalMeasure x))
        (v := wasserstein2Dist (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure (a q))) hη
      rw [wasserstein2Sq_def, wasserstein2Sq_def] at *; linarith
    have hcoup_K := TauCeti.isCoupling_prod μK μK
    have he1 := hcoup_K.integrable_comp_fst he_sq_int
    have he2 := hcoup_K.integrable_comp_snd he_sq_int
    have he12 : Integrable (fun p : (Fin K → E) × (Fin K → E) ↦ e_fn p.1 ^ 2 + e_fn p.2 ^ 2)
        (μK.prod μK) := he1.add he2
    have hLHS_int_le : LHS ≤ (1 + η) * ∫ p, disc_pair p ∂(μK.prod μK) +
        4 * (1 + η⁻¹) * ∫ x, e_fn x ^ 2 ∂μK := by
      have hint_lhs : Integrable (fun p : (Fin K → E) × (Fin K → E) ↦
          wasserstein2Sq (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure p.2))
          (μK.prod μK) := integrable_wasserstein2Sq_sampleEmpiricalMeasure_pi_prod hμ K K
      have hle1 := integral_mono_ae hint_lhs
        ((hdisc_pair_int.const_mul (1 + η)).add (he12.const_mul (2 * (1 + η⁻¹))))
        (.of_forall hLHS_pt)
      dsimp only [Pi.add_apply] at hle1
      rw [integral_add (μ := μK.prod μK) (hdisc_pair_int.const_mul _) (he12.const_mul _),
        integral_const_mul, integral_const_mul, integral_add (μ := μK.prod μK) he1 he2,
        hcoup_K.integral_comp_fst he_sq_int.aestronglyMeasurable,
        hcoup_K.integral_comp_snd he_sq_int.aestronglyMeasurable] at hle1
      dsimp [LHS]; linarith
    have hRHS_int_le : ∫ x, disc_single x ∂μK ≤
        (1 + η) * RHS + (1 + η⁻¹) * ∫ x, e_fn x ^ 2 ∂μK := by
      have hint_rhs : Integrable (fun x : Fin K → E ↦ wasserstein2Sq μ (sampleEmpiricalMeasure x))
          μK := integrable_wasserstein2Sq_sampleEmpiricalMeasure_pi hμ K
      have hle2 := integral_mono_ae hdisc_single_int
        ((hint_rhs.const_mul (1 + η)).add (he_sq_int.const_mul (1 + η⁻¹))) (.of_forall hRHS_pt)
      dsimp only [Pi.add_apply] at hle2
      rwa [integral_add (μ := μK) (hint_rhs.const_mul _) (he_sq_int.const_mul _),
        integral_const_mul, integral_const_mul] at hle2
    have hglue := sum_mul_wasserstein2Sq_le (Finset.univ : Finset (Option (Fin m))) hμ
      (fun q ↦ sampleEmpiricalMeasure (a q))
      (fun q ↦ hasFiniteMoment_sampleEmpiricalMeasure (a q)) p_wt hp_nonneg hp_sum
    rw [← hdisc_pair_eq, ← hdisc_single_eq] at hglue
    have hcomb : LHS ≤ 2 * (1 + η) ^ 2 * RHS + C_coeff * ∫ x, e_fn x ^ 2 ∂μK := by
      dsimp [C_coeff]; nlinarith [hLHS_int_le, hRHS_int_le, hglue, hη]
    have heq_γ : C_coeff * (2 * ε) = γ_err := by dsimp [ε]; field_simp [hC_pos.ne']
    linarith [mul_lt_mul_of_pos_left hint_e_lt hC_pos]
  refine le_of_forall_pos_le_add fun δ₀ hδ₀ ↦ ?_
  by_cases hRHS0 : RHS = 0
  · have h1 := h_eta 1 zero_lt_one; rw [hRHS0, mul_zero] at h1; linarith
  · have hRHS_pos : 0 < RHS := lt_of_le_of_ne hRHS_nonneg (Ne.symm hRHS0)
    let η := min 1 (δ₀ / (6 * RHS))
    have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hδ₀ (by positivity))
    have h1 := h_eta η hη_pos
    have h6 : 6 * RHS * η ≤ δ₀ := by
      have := mul_le_mul_of_nonneg_left (min_le_right 1 (δ₀ / (6 * RHS)))
        (by positivity : 0 ≤ 6 * RHS)
      have hdiv : 6 * RHS * (δ₀ / (6 * RHS)) = δ₀ := by field_simp [hRHS_pos.ne']
      linarith
    have hη2 : η ^ 2 ≤ η := by nlinarith [hη_pos, min_le_left 1 (δ₀ / (6 * RHS))]
    have hmul_η : RHS * η ^ 2 ≤ RHS * η := mul_le_mul_of_nonneg_left hη2 hRHS_pos.le
    have hring : 2 * (1 + η) ^ 2 * RHS = 2 * RHS + 4 * RHS * η + 2 * (RHS * η ^ 2) := by ring
    linarith

/-- At sample size `K = 1`, `𝔼[W₂(x̂_1, ŷ_1)²] = 𝔼[W₂(μ, x̂_1)²]` with factor `1` instead of `2`. -/
theorem integral_wasserstein2Sq_empirical_one_eq {X : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    ∫ p : (Fin 1 → X) × (Fin 1 → X),
        wasserstein2Sq (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure p.2)
          ∂((Measure.pi fun _ : Fin 1 ↦ μ).prod (Measure.pi fun _ : Fin 1 ↦ μ)) =
      ∫ x : Fin 1 → X, wasserstein2Sq μ (sampleEmpiricalMeasure x)
        ∂(Measure.pi fun _ : Fin 1 ↦ μ) := by
  let μ1 : Measure (Fin 1 → X) := Measure.pi fun _ : Fin 1 ↦ μ
  have hemp_one : ∀ z : Fin 1 → X, sampleEmpiricalMeasure z = Measure.dirac (z 0) := fun z ↦ by
    rw [sampleEmpiricalMeasure_eq_sum_dirac, Fin.sum_univ_one]; simp
  have hLHS_pt : ∀ p : (Fin 1 → X) × (Fin 1 → X),
      wasserstein2Sq (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure p.2) =
        dist (p.1 0) (p.2 0) ^ 2 := fun p ↦ by
    rw [hemp_one p.1, hemp_one p.2, wasserstein2Sq_def, wasserstein2Dist_def,
      TauCeti.wassersteinEDist_dirac_dirac two_ne_zero, edist_dist,
      ENNReal.toReal_ofReal dist_nonneg]
  have hRHS_pt : ∀ x : Fin 1 → X,
      wasserstein2Sq μ (sampleEmpiricalMeasure x) = ∫ u, dist u (x 0) ^ 2 ∂μ := fun x ↦ by
    have hint_u := (memLp_dist_iff_memLp_edist.mpr
      (hμ.memLp (x := x 0) measurable_edist_right.aestronglyMeasurable)).integrable_sq
    rw [hemp_one x, wasserstein2Sq_def, wasserstein2Dist_def,
      TauCeti.wassersteinEDist_dirac_right continuous_edist.measurable 2 μ (x 0)]
    have he1 := TauCeti.eLpNorm_rpow_eq_lintegral (p := (2 : ℝ≥0∞)) (μ := μ)
      (f := fun u : X ↦ edist u (x 0)) two_ne_zero ENNReal.ofNat_ne_top
      (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable.aemeasurable
    simp only [ENNReal.toReal_ofNat] at he1
    have hrpow : eLpNorm (fun u : X ↦ edist u (x 0)) 2 μ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ u, dist u (x 0) ^ 2 ∂μ) := by
      rw [he1, ofReal_integral_eq_lintegral_ofReal hint_u (.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun u ↦ by
        rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two]
    have htr := congrArg ENNReal.toReal hrpow
    rwa [← ENNReal.toReal_rpow, Real.rpow_two,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at htr
  have hmp0 : MeasurePreserving (fun x : Fin 1 → X ↦ x 0) μ1 μ :=
    MeasureTheory.measurePreserving_eval _ 0
  have hint_prod_μ := integrable_dist_sq_of_isCoupling hμ hμ (TauCeti.isCoupling_prod μ μ)
  have hcont_rhs : Continuous (fun y : X ↦ ∫ u, dist u y ^ 2 ∂μ) := by
    have heq : (fun y : X ↦ ∫ u, dist u y ^ 2 ∂μ) =
        fun y ↦ wasserstein2Sq μ (sampleEmpiricalMeasure (fun _ : Fin 1 ↦ y)) := by
      ext y; exact (hRHS_pt (fun _ ↦ y)).symm
    rw [heq]; exact (continuous_wasserstein2Sq_sampleEmpiricalMeasure_right μ hμ 1).comp
      (continuous_pi fun _ ↦ continuous_id)
  have hLHS : ∫ p : (Fin 1 → X) × (Fin 1 → X),
      wasserstein2Sq (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure p.2) ∂(μ1.prod μ1) =
        ∫ q : X × X, dist q.1 q.2 ^ 2 ∂(μ.prod μ) := by
    simp_rw [hLHS_pt]
    exact ((hmp0.prod hmp0).hasLaw).integral_comp (continuous_dist.pow 2).aestronglyMeasurable
  have hRHS : ∫ x : Fin 1 → X, wasserstein2Sq μ (sampleEmpiricalMeasure x) ∂μ1 =
      ∫ q : X × X, dist q.1 q.2 ^ 2 ∂(μ.prod μ) := by
    simp_rw [hRHS_pt]
    have hcomp := hmp0.hasLaw.integral_comp hcont_rhs.aestronglyMeasurable
    dsimp [Function.comp_def] at hcomp
    rw [hcomp, MeasureTheory.integral_prod_symm _ hint_prod_μ]
  rw [hLHS, hRHS]

/-! ### Step C: Convexity of `W₂²` and unequal sample sizes `M, M̃` -/

/-- Convexity of `wasserstein2Sq` in the first argument under uniform finite mixtures
`S⁻¹ ∑_{s=1}^S ν_s`. -/
theorem wasserstein2Sq_uniform_average_le {X : Type*} [PseudoMetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {S : ℕ} [NeZero S] (ν : Fin S → Measure X)
    [∀ s, IsProbabilityMeasure (ν s)] (hν : ∀ s, TauCeti.HasFiniteMoment 2 (ν s))
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] (hμ₀ : TauCeti.HasFiniteMoment 2 μ₀) :
    wasserstein2Sq (∑ s : Fin S, ((S : ℝ≥0∞)⁻¹ • ν s)) μ₀ ≤
      (S : ℝ)⁻¹ * ∑ s : Fin S, wasserstein2Sq (ν s) μ₀ := by
  let γ : Fin S → Measure (X × X) := fun s ↦
    (exists_isCoupling_integral_eq_wasserstein2Sq (hν s) hμ₀).choose
  have hγ : ∀ s, TauCeti.IsCoupling (γ s) (ν s) μ₀ ∧
      Integrable (fun z : X × X ↦ dist z.1 z.2 ^ 2) (γ s) ∧
      ∫ z, dist z.1 z.2 ^ 2 ∂(γ s) = wasserstein2Sq (ν s) μ₀ :=
    fun s ↦ (exists_isCoupling_integral_eq_wasserstein2Sq (hν s) hμ₀).choose_spec
  let barNu : Measure X := ∑ s : Fin S, ((S : ℝ≥0∞)⁻¹ • ν s)
  let barGamma : Measure (X × X) := ∑ s : Fin S, ((S : ℝ≥0∞)⁻¹ • γ s)
  have hcoup : TauCeti.IsCoupling barGamma barNu μ₀ := by
    refine ⟨?_, ?_⟩
    · ext t ht; rw [Measure.fst_apply ht]; dsimp [barGamma, barNu]
      simp only [sum_apply, smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [← Measure.fst_apply ht, (hγ s).1.fst_eq]
    · ext t ht; rw [Measure.snd_apply ht]; dsimp [barGamma]
      simp only [sum_apply, smul_apply, smul_eq_mul]
      have hsnd_s : ∀ s : Fin S, (γ s) (Prod.snd ⁻¹' t) = μ₀ t := fun s ↦ by
        rw [← Measure.snd_apply ht, (hγ s).1.snd_eq]
      simp [hsnd_s, Finset.sum_const, Fintype.card_fin, ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne S)) (ENNReal.natCast_ne_top S)]
  have hrpow := TauCeti.wassersteinEDist_rpow_le_lintegral continuous_edist.measurable
    two_ne_zero ENNReal.ofNat_ne_top hcoup
  have htoReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hlint : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂barGamma =
      ENNReal.ofReal ((S : ℝ)⁻¹ * ∑ s : Fin S, wasserstein2Sq (ν s) μ₀) := by
    dsimp [barGamma]; rw [lintegral_finsetSum_measure]
    have hterm : ∀ s : Fin S, ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂((S : ℝ≥0∞)⁻¹ • γ s) =
        ENNReal.ofReal ((S : ℝ)⁻¹ * wasserstein2Sq (ν s) μ₀) := fun s ↦ by
      rw [lintegral_smul_measure]
      have hl_s : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ s = ENNReal.ofReal (wasserstein2Sq (ν s) μ₀) :=
        by
          rw [← (hγ s).2.2,
            ofReal_integral_eq_lintegral_ofReal (hγ s).2.1 (.of_forall fun _ ↦ sq_nonneg _)]
          exact lintegral_congr fun z ↦ by
            rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two]
      rw [hl_s, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg S))]
      congr 1
      rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (NeZero.pos S)), ENNReal.ofReal_natCast]
    simp_rw [hterm]
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun s _ ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg S)) (wasserstein2Sq_nonneg _ _)]
  rw [htoReal, hlint] at hrpow
  have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrpow
  rwa [← ENNReal.toReal_rpow, Real.rpow_two, ENNReal.toReal_ofReal (mul_nonneg
    (inv_nonneg.mpr (Nat.cast_nonneg S)) (Finset.sum_nonneg fun _ _ ↦ wasserstein2Sq_nonneg _ _)),
    ← wasserstein2Dist_def, ← wasserstein2Sq_def] at hmono

private def cyclicSubsampleIdx {M N : ℕ} [NeZero N] (s : Fin N) (i : Fin M) : Fin N :=
  s + Fin.ofNat N i.val

private theorem cyclicSubsampleIdx_injective {M N : ℕ} [NeZero N] (hMN : M ≤ N) (s : Fin N) :
    Function.Injective (cyclicSubsampleIdx (M := M) s) := by
  intro i₁ i₂ heq
  have hval : (s.val + i₁.val) % N = (s.val + i₂.val) % N := by
    simpa [cyclicSubsampleIdx, Fin.add_def, Fin.val_ofNat, Nat.add_mod_mod] using
      congrArg Fin.val heq
  have hi₁ : i₁.val < N := lt_of_lt_of_le i₁.isLt hMN
  have hi₂ : i₂.val < N := lt_of_lt_of_le i₂.isLt hMN
  have hs : s.val < N := s.isLt
  by_cases h1 : s.val + i₁.val < N <;> by_cases h2 : s.val + i₂.val < N
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; exact Fin.ext (by omega)
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (not_lt.mp h2),
      Nat.mod_eq_of_lt (by omega)] at hval; omega
  · rw [Nat.mod_eq_sub_mod (not_lt.mp h1), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt h2] at hval; omega
  · rw [Nat.mod_eq_sub_mod (not_lt.mp h1), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (not_lt.mp h2), Nat.mod_eq_of_lt (by omega)] at hval
    exact Fin.ext (by omega)

private theorem sampleEmpiricalMeasure_eq_cyclic_average {α : Type*} [MeasurableSpace α]
    {M N : ℕ} [NeZero M] [NeZero N] (y : Fin N → α) :
    sampleEmpiricalMeasure y = ∑ s : Fin N,
      ((N : ℝ≥0∞)⁻¹ • sampleEmpiricalMeasure (fun i : Fin M ↦ y (cyclicSubsampleIdx s i))) := by
  ext B hB
  simp only [sum_apply, smul_apply, smul_eq_mul]
  simp_rw [sampleEmpiricalMeasure_eq_sum_dirac, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin M,
      (∑ x : Fin N, (N : ℝ≥0∞)⁻¹ * ((M : ℝ≥0∞)⁻¹ * Measure.dirac (y (cyclicSubsampleIdx x i)) B)) =
        (M : ℝ≥0∞)⁻¹ * ∑ j : Fin N, (N : ℝ≥0∞)⁻¹ * Measure.dirac (y j) B := fun i ↦ by
    have hbij : (∑ x : Fin N, Measure.dirac (y (cyclicSubsampleIdx x i)) B) =
        ∑ j : Fin N, Measure.dirac (y j) B := by
      simpa [cyclicSubsampleIdx] using Equiv.sum_comp (Equiv.addRight (Fin.ofNat N i.val))
        (fun j : Fin N ↦ Measure.dirac (y j) B)
    calc ∑ x : Fin N, (N : ℝ≥0∞)⁻¹ * ((M : ℝ≥0∞)⁻¹ * Measure.dirac (y (cyclicSubsampleIdx x i)) B)
        = ((M : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹) *
            ∑ x : Fin N, Measure.dirac (y (cyclicSubsampleIdx x i)) B := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (M : ℝ≥0∞)⁻¹ * ∑ j : Fin N, (N : ℝ≥0∞)⁻¹ * Measure.dirac (y j) B := by
          rw [hbij, mul_assoc, Finset.mul_sum]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne M)) (ENNReal.natCast_ne_top M), one_mul]

/-- Cyclic-subsampling reduction of `𝔼[W₂(x̂_M, ŷ_N)²]` to `𝔼[W₂(x̂_M, ŷ'_M)²]` whenever `M ≤ N`
on any Polish Borel space. -/
theorem integral_wasserstein2Sq_empirical_le_of_le {X : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ≤ N) {μ : Measure X} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    ∫ p : (Fin M → X) × (Fin N → X),
        wasserstein2Sq (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure p.2)
          ∂((Measure.pi fun _ : Fin M ↦ μ).prod (Measure.pi fun _ : Fin N ↦ μ)) ≤
      ∫ q : (Fin M → X) × (Fin M → X),
        wasserstein2Sq (sampleEmpiricalMeasure q.1) (sampleEmpiricalMeasure q.2)
          ∂((Measure.pi fun _ : Fin M ↦ μ).prod (Measure.pi fun _ : Fin M ↦ μ)) := by
  let μM : Measure (Fin M → X) := Measure.pi fun _ : Fin M ↦ μ
  let μN : Measure (Fin N → X) := Measure.pi fun _ : Fin N ↦ μ
  let emb : Fin N → (Fin M ↪ Fin N) := fun s ↦
    ⟨cyclicSubsampleIdx s, cyclicSubsampleIdx_injective hMN s⟩
  have hmp : ∀ s : Fin N,
      MeasurePreserving (fun p : (Fin M → X) × (Fin N → X) ↦ (p.1, fun i : Fin M ↦ p.2 (emb s i)))
        (μM.prod μN) (μM.prod μM) := fun s ↦
    (MeasurePreserving.id μM).prod
      (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin N ↦ μ) (emb s))
  have hpt : ∀ p : (Fin M → X) × (Fin N → X),
      wasserstein2Sq (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure p.2) ≤
        (N : ℝ)⁻¹ * ∑ s : Fin N,
          wasserstein2Sq (sampleEmpiricalMeasure (fun i : Fin M ↦ p.2 (emb s i)))
            (sampleEmpiricalMeasure p.1) := fun p ↦ by
    rw [wasserstein2Sq_symm (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure p.2),
      sampleEmpiricalMeasure_eq_cyclic_average (M := M) p.2]
    exact wasserstein2Sq_uniform_average_le
      (fun s ↦ sampleEmpiricalMeasure (fun i : Fin M ↦ p.2 (emb s i)))
      (fun _ ↦ hasFiniteMoment_sampleEmpiricalMeasure _) (sampleEmpiricalMeasure p.1)
      (hasFiniteMoment_sampleEmpiricalMeasure p.1)
  have hint_MM := integrable_wasserstein2Sq_sampleEmpiricalMeasure_pi_prod hμ M M
  have hint_rhs_s : ∀ s : Fin N, Integrable (fun p : (Fin M → X) × (Fin N → X) ↦
      wasserstein2Sq (sampleEmpiricalMeasure p.1)
        (sampleEmpiricalMeasure (fun i : Fin M ↦ p.2 (emb s i)))) (μM.prod μN) :=
    fun s ↦ (hmp s).hasLaw.integrable_comp hint_MM
  have hint_rhs : Integrable (fun p : (Fin M → X) × (Fin N → X) ↦ (N : ℝ)⁻¹ * ∑ s : Fin N,
      wasserstein2Sq (sampleEmpiricalMeasure (fun i : Fin M ↦ p.2 (emb s i)))
        (sampleEmpiricalMeasure p.1)) (μM.prod μN) :=
    Integrable.const_mul (integrable_finsetSum _ fun s _ ↦ by
      simpa [wasserstein2Sq_symm] using hint_rhs_s s) _
  calc ∫ p, wasserstein2Sq (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure p.2) ∂(μM.prod μN)
      ≤ ∫ p, ((N : ℝ)⁻¹ * ∑ s : Fin N,
          wasserstein2Sq (sampleEmpiricalMeasure (fun i : Fin M ↦ p.2 (emb s i)))
            (sampleEmpiricalMeasure p.1)) ∂(μM.prod μN) :=
        integral_mono_ae (integrable_wasserstein2Sq_sampleEmpiricalMeasure_pi_prod hμ M N)
          hint_rhs (.of_forall hpt)
    _ = (N : ℝ)⁻¹ * ∑ s : Fin N, ∫ p, wasserstein2Sq (sampleEmpiricalMeasure p.1)
          (sampleEmpiricalMeasure (fun i : Fin M ↦ p.2 (emb s i))) ∂(μM.prod μN) := by
        rw [integral_const_mul, integral_finsetSum]
        · exact congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦
            integral_congr_ae (.of_forall fun _ ↦ wasserstein2Sq_symm _ _))
        · intro s _; simpa [wasserstein2Sq_symm] using hint_rhs_s s
    _ = (N : ℝ)⁻¹ * ∑ _s : Fin N, ∫ q, wasserstein2Sq (sampleEmpiricalMeasure q.1)
          (sampleEmpiricalMeasure q.2) ∂(μM.prod μM) :=
        congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun s _ ↦ (hmp s).hasLaw.integral_comp
          (continuous_wasserstein2Sq_sampleEmpiricalMeasure_prod M M).aestronglyMeasurable)
    _ = ∫ q, wasserstein2Sq (sampleEmpiricalMeasure q.1) (sampleEmpiricalMeasure q.2)
          ∂(μM.prod μM) := by
        have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
        simp [Finset.sum_const, Fintype.card_fin, inv_mul_cancel_left₀ hN]

private theorem integral_wasserstein2Sq_empirical_prod_swap {X : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {M N : ℕ} [NeZero M] [NeZero N]
    {μ : Measure X} [IsProbabilityMeasure μ] :
    ∫ p : (Fin M → X) × (Fin N → X),
        wasserstein2Sq (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure p.2)
          ∂((Measure.pi fun _ : Fin M ↦ μ).prod (Measure.pi fun _ : Fin N ↦ μ)) =
      ∫ q : (Fin N → X) × (Fin M → X),
        wasserstein2Sq (sampleEmpiricalMeasure q.1) (sampleEmpiricalMeasure q.2)
          ∂((Measure.pi fun _ : Fin N ↦ μ).prod (Measure.pi fun _ : Fin M ↦ μ)) := by
  rw [← Measure.measurePreserving_swap.hasLaw.integral_comp
    (continuous_wasserstein2Sq_sampleEmpiricalMeasure_prod N M).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun _ ↦ wasserstein2Sq_symm _ _)

private theorem integral_wasserstein2Sq_empirical_congr_equiv {X : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {K L : ℕ} [NeZero K] [NeZero L]
    (e : Fin K ≃ Fin L) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    ∫ z : Fin K → X, wasserstein2Sq μ (sampleEmpiricalMeasure z) ∂(Measure.pi fun _ : Fin K ↦ μ) =
      ∫ x : Fin L → X, wasserstein2Sq μ (sampleEmpiricalMeasure x)
        ∂(Measure.pi fun _ : Fin L ↦ μ) := by
  have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin L ↦ μ) e.toEmbedding
  rw [← hmp.hasLaw.integral_comp
    (continuous_wasserstein2Sq_sampleEmpiricalMeasure_right μ hμ _).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun x ↦ congrArg (wasserstein2Sq μ) ?_)
  simp only [sampleEmpiricalMeasure_def]
  exact congrArg ProbabilityMeasure.toMeasure
    (TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv e x)

/-- **Unequal-sample-size empirical `W₂²` bound (`M, M̃`) in Hilbert space.**
In any finite-dimensional real inner product space `E`,
`𝔼[W₂(x̂_M, ŷ_{M̃})²] ≤ 2 𝔼[W₂(μ, ẑ_{min(M, M̃)})²]`. -/
theorem integral_wasserstein2Sq_empirical_prod_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M N : ℕ} [NeZero M] [NeZero N] {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    have : NeZero (min M N) := ⟨Nat.ne_of_gt (lt_min (NeZero.pos M) (NeZero.pos N))⟩
    ∫ p : (Fin M → E) × (Fin N → E),
        wasserstein2Sq (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure p.2)
          ∂((Measure.pi fun _ : Fin M ↦ μ).prod (Measure.pi fun _ : Fin N ↦ μ)) ≤
      2 * ∫ z : Fin (min M N) → E, wasserstein2Sq μ (sampleEmpiricalMeasure z)
        ∂(Measure.pi fun _ : Fin (min M N) ↦ μ) := by
  intro _
  rcases le_total M N with hMN | hNM
  · rw [integral_wasserstein2Sq_empirical_congr_equiv (finCongr (min_eq_left hMN)) hμ]
    exact (integral_wasserstein2Sq_empirical_le_of_le hMN hμ).trans
      (integral_wasserstein2Sq_empirical_eq_size_le hμ)
  · rw [integral_wasserstein2Sq_empirical_congr_equiv (finCongr (min_eq_right hNM)) hμ,
      integral_wasserstein2Sq_empirical_prod_swap]
    exact (integral_wasserstein2Sq_empirical_le_of_le hNM hμ).trans
      (integral_wasserstein2Sq_empirical_eq_size_le hμ)

/-- Sharp `min(M, N) = 1` empirical `W₂²` bound with factor `1` instead of `2`. -/
theorem integral_wasserstein2Sq_empirical_prod_le_of_min_eq_one {X : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {M N : ℕ} [NeZero M] [NeZero N]
    (h1 : min M N = 1) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    ∫ p : (Fin M → X) × (Fin N → X),
        wasserstein2Sq (sampleEmpiricalMeasure p.1) (sampleEmpiricalMeasure p.2)
          ∂((Measure.pi fun _ : Fin M ↦ μ).prod (Measure.pi fun _ : Fin N ↦ μ)) ≤
      ∫ z : Fin 1 → X, wasserstein2Sq μ (sampleEmpiricalMeasure z)
        ∂(Measure.pi fun _ : Fin 1 ↦ μ) := by
  have hor : M = 1 ∨ N = 1 := by omega
  rcases hor with rfl | rfl
  · exact (integral_wasserstein2Sq_empirical_le_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
      hμ).trans_eq (integral_wasserstein2Sq_empirical_one_eq hμ)
  · rw [integral_wasserstein2Sq_empirical_prod_swap]
    exact (integral_wasserstein2Sq_empirical_le_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))
      hμ).trans_eq (integral_wasserstein2Sq_empirical_one_eq hμ)

end Papers.arxiv_2605_29194
