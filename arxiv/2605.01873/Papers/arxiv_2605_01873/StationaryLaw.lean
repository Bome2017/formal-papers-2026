module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov,
   "Threshold Decomposition of Vorticity Stretching and Palinstrophy",
   arXiv:2605.01873 (arXiv:2605.01873v3), https://arxiv.org/abs/2605.01873v3.
   Original paper copyright (c) 2026 Rishad Shahmurov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

import PaperLib.MeasureTheory.Measure.VagueCompactness
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Regular
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Topology.Metrizable.Basic

/-!
# Stationary Markov Renormalization Law and Temporal Concentration Atom

Formalizes the decorated renormalization state space, stationary Markov compactification theorem
for closed transition relations on compact state chambers, irrational circle rotation benchmark
demonstrating atomless invariant laws without exact state recurrence, and temporal concentration
atom criterion under shrinking closed intervals for `arXiv:2605.01873v3`.

## Main declarations

- **Ambient threshold phase space and weak-* Radon measures**:
  `ThresholdPhaseSpace`,
  `RadonMeasure`,
  `tendsto_radonMeasure_iff`,
  `continuous_integral_radonMeasure`,
  `exists_countable_separating_radonMeasure`,
  `limsup_radonMeasure_isCompact_le`,
  `isClosed_setOf_radonMeasure_ge`,
  `RadonMeasure.dirac`,
  `continuous_radonMeasure_dirac`.
- **Pressure modulo functions of time and concrete decorated state space**:
  `PressureTimeRel`,
  `pressureTimeSetoid`,
  `PressureModTime`,
  `mkPressureClass`,
  `renormPressMap`,
  `renormPressClass`,
  `renormPressClass_renormPressClass`,
  `rescalePressClass`,
  `pressureModTimeHomeo`,
  `exists_countable_separating_pressureModTime`,
  `DecoratedState`,
  `DecoratedState.vel`,
  `DecoratedState.pressClass`,
  `DecoratedState.mu`,
  `metrizableSpace_of_isCompact_decoratedState`,
  `standardBorelSpace_of_isCompact_decoratedState`.
- **Stationary Markov law from a closed transition relation**:
  `exists_stationary_markov_law_of_compact_chamber`,
  `exists_stationary_markov_law_decoratedState`.
- **Atomless stationary benchmark via irrational circle rotation**:
  `circleRotation`,
  `circleRotationKernel`,
  `circleRotationGraph`,
  `irrational_circleRotation_stationary_atomless`.
- **Temporal concentration atom under shrinking closed intervals**:
  `tendsto_finiteMeasure_Icc_iff_forall_continuousMap`,
  `measure_singleton_ge_of_shrinking_sets`,
  `measure_singleton_ge_of_shrinking_closed_intervals`.

## Source correspondence

- `\label{thm:stationary-law}` —
  `exists_stationary_markov_law_decoratedState`,
  `exists_stationary_markov_law_of_compact_chamber`,
  `isClosed_setOf_radonMeasure_ge`,
  `metrizableSpace_of_isCompact_decoratedState`,
  `standardBorelSpace_of_isCompact_decoratedState`.
- `\label{rem:atomless-stationary}` —
  `circleRotation`,
  `circleRotationKernel`,
  `circleRotationGraph`,
  `irrational_circleRotation_stationary_atomless`.
- `\label{rem:transition-parameters}` —
  `exists_stationary_markov_law_of_compact_chamber` (general compact
  metrizable chamber formulation accommodating arbitrary state or transition marks).
- `\label{prop:time-atom}` —
  `tendsto_finiteMeasure_Icc_iff_forall_continuousMap`,
  `measure_singleton_ge_of_shrinking_sets`,
  `measure_singleton_ge_of_shrinking_closed_intervals`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology MeasureTheory IncompressibleNavierStokes
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported ProbabilityTheory

namespace Papers.arxiv_2605_01873

/-! ### 1. Ambient threshold phase space and weak-* Radon measure space -/

/-- Ambient threshold phase space $\mathbb{R}^3 \times \mathbb{R} \times (0, \infty)$ of triples
$(y, s, \beta)$ consisting of spatial position, time, and positive threshold amplitude. -/
abbrev ThresholdPhaseSpace : Type := Vec3 × ℝ × Set.Ioi (0 : ℝ)

/-- Local compactness of `ThresholdPhaseSpace`, inherited from $\mathbb{R}^3 \times \mathbb{R}$
and the open positive half-line $(0, \infty) \subset \mathbb{R}$. -/
instance instLocallyCompactSpaceThresholdPhaseSpace : LocallyCompactSpace ThresholdPhaseSpace := by
  have : LocallyCompactSpace (Set.Ioi (0 : ℝ)) :=
    isOpen_Ioi.isOpenEmbedding_subtypeVal.locallyCompactSpace
  infer_instance

/-- Nonnegative Radon measure on a topological measurable space `X`, bundled as a locally finite,
outer- and inner-regular Borel measure equipped with the weak-* (vague) topology against
compactly supported continuous functions `C_c(X, ℝ)`. -/
@[ext]
structure RadonMeasure (X : Type*) [TopologicalSpace X] [MeasurableSpace X] where
  /-- Underlying nonnegative measure on `X`. -/
  toMeasure : Measure X
  /-- Local finiteness of `toMeasure` on neighborhoods of every point. -/
  isLocallyFinite : IsLocallyFiniteMeasure toMeasure
  /-- Outer regularity and compact-set inner regularity of `toMeasure`. -/
  isRegular : toMeasure.Regular

section RadonMeasureBasic

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Local finiteness typeclass projection for a `RadonMeasure`. -/
instance instIsLocallyFiniteMeasureRadonMeasure (μ : RadonMeasure X) :
    IsLocallyFiniteMeasure μ.toMeasure :=
  μ.isLocallyFinite

/-- Regularity typeclass projection for a `RadonMeasure`. -/
instance instRegularRadonMeasure (μ : RadonMeasure X) : μ.toMeasure.Regular :=
  μ.isRegular

@[simp]
lemma RadonMeasure.toMeasure_mk (μ : Measure X) (hlf : IsLocallyFiniteMeasure μ)
    (hreg : μ.Regular) : (RadonMeasure.mk μ hlf hreg).toMeasure = μ :=
  rfl

/-- Injectivity of the underlying-measure projection `RadonMeasure.toMeasure`. -/
theorem RadonMeasure.toMeasure_injective :
    Function.Injective (RadonMeasure.toMeasure (X := X)) := fun _ _ ↦ RadonMeasure.ext

/-- The zero Radon measure on `X`. -/
instance instZeroRadonMeasure : Zero (RadonMeasure X) where
  zero := ⟨0, inferInstance, inferInstance⟩

@[simp]
lemma RadonMeasure.toMeasure_zero : (0 : RadonMeasure X).toMeasure = 0 := rfl

instance instInhabitedRadonMeasure : Inhabited (RadonMeasure X) where
  default := 0

/-- Weak-* (vague) topology on `RadonMeasure X`, induced by integration against all compactly
supported continuous functions `f : C_c(X, ℝ)`. -/
instance instTopologicalSpaceRadonMeasure : TopologicalSpace (RadonMeasure X) :=
  TopologicalSpace.induced
    (fun (μ : RadonMeasure X) (f : C_c(X, ℝ)) ↦ ∫ x, f x ∂μ.toMeasure) Pi.topologicalSpace

/-- Borel measurable space on `RadonMeasure X` generated by its weak-* topology. -/
instance instMeasurableSpaceRadonMeasure : MeasurableSpace (RadonMeasure X) :=
  borel (RadonMeasure X)

/-- `RadonMeasure X` carries the Borel $\sigma$-algebra of its weak-* topology. -/
instance instBorelSpaceRadonMeasure : BorelSpace (RadonMeasure X) := ⟨rfl⟩

/-- Weak-* convergence in `RadonMeasure X` is equivalent to convergence of integrals against every
compactly supported continuous test function `f : C_c(X, ℝ)`. -/
@[simp, grind =]
theorem tendsto_radonMeasure_iff {ι : Type*} {l : Filter ι} {μs : ι → RadonMeasure X}
    {μ : RadonMeasure X} :
    Tendsto μs l (𝓝 μ) ↔
      ∀ f : C_c(X, ℝ),
        Tendsto (fun i ↦ ∫ x, f x ∂(μs i).toMeasure) l (𝓝 (∫ x, f x ∂μ.toMeasure)) := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  rfl

/-- Continuity of the pairing `μ ↦ ∫ x, f x ∂μ.toMeasure` on `RadonMeasure X` for each
`f : C_c(X, ℝ)`. -/
theorem continuous_integral_radonMeasure (f : C_c(X, ℝ)) :
    Continuous (fun μ : RadonMeasure X ↦ ∫ x, f x ∂μ.toMeasure) :=
  (continuous_apply f).comp
    (continuous_induced_dom
      (f := fun (μ : RadonMeasure X) (g : C_c(X, ℝ)) ↦ ∫ x, g x ∂μ.toMeasure))

end RadonMeasureBasic

section RadonMeasureLocallyCompact

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Two Radon measures on a locally compact Hausdorff Borel space `X` coincide whenever their
integrals agree on all compactly supported continuous functions `C_c(X, ℝ)`. -/
theorem RadonMeasure.ext_of_forall_integral_eq {μ₁ μ₂ : RadonMeasure X}
    (h : ∀ f : C_c(X, ℝ), ∫ x, f x ∂μ₁.toMeasure = ∫ x, f x ∂μ₂.toMeasure) :
    μ₁ = μ₂ := by
  ext s hs
  have hK : ∀ K : Set X, IsCompact K → μ₁.toMeasure K = μ₂.toMeasure K := fun K hK ↦ by
    rw [hK.measure_eq_biInf_integral_hasCompactSupport μ₁.toMeasure,
      hK.measure_eq_biInf_integral_hasCompactSupport μ₂.toMeasure]
    refine iInf_congr fun f ↦ iInf_congr fun hf_cont ↦ iInf_congr fun hf_comp ↦ ?_
    let g : C_c(X, ℝ) := ⟨⟨f, hf_cont⟩, hf_comp⟩
    have hg : ∫ x, f x ∂μ₁.toMeasure = ∫ x, f x ∂μ₂.toMeasure := h g
    simp_rw [hg]
  have hU : ∀ U : Set X, IsOpen U → μ₁.toMeasure U = μ₂.toMeasure U := fun U hU ↦ by
    rw [hU.measure_eq_iSup_isCompact μ₁.toMeasure, hU.measure_eq_iSup_isCompact μ₂.toMeasure]
    exact iSup_congr fun K ↦ iSup_congr fun _ ↦ iSup_congr fun hKc ↦ hK K hKc
  rw [s.measure_eq_iInf_isOpen μ₁.toMeasure, s.measure_eq_iInf_isOpen μ₂.toMeasure]
  exact iInf_congr fun U ↦ iInf_congr fun _ ↦ iInf_congr fun hUo ↦ hU U hUo

/-- Hausdorff separation of the weak-* topology on `RadonMeasure X` for any locally compact
Hausdorff Borel space `X`. -/
instance instT2SpaceRadonMeasure : T2Space (RadonMeasure X) := by
  let evalMap : RadonMeasure X → (C_c(X, ℝ) → ℝ) :=
    fun μ f ↦ ∫ x, f x ∂μ.toMeasure
  have hemb : Topology.IsEmbedding evalMap :=
    ⟨⟨rfl⟩, fun _ _ h ↦ RadonMeasure.ext_of_forall_integral_eq (congr_fun h)⟩
  exact hemb.t2Space

/-- Upper semicontinuity of compact-set mass under weak-* convergence of Radon measures: if
`μs` tends weak-* to `μ` and `K` is compact, then
`limsup_i (μs i).toMeasure K ≤ μ.toMeasure K`. -/
theorem limsup_radonMeasure_isCompact_le {ι : Type*} {l : Filter ι}
    {μs : ι → RadonMeasure X} {μ : RadonMeasure X} (hlim : Tendsto μs l (𝓝 μ))
    {K : Set X} (hK : IsCompact K) :
    (l.limsup fun i ↦ (μs i).toMeasure K) ≤ μ.toMeasure K := by
  rcases l.eq_or_neBot with rfl | hne
  · simp only [limsup_bot, bot_le]
  rw [hK.measure_eq_biInf_integral_hasCompactSupport μ.toMeasure]
  simp only [le_iInf_iff]
  intro f hf_cont hf_comp hfK hf_nn
  let g : C_c(X, ℝ) := ⟨⟨f, hf_cont⟩, hf_comp⟩
  have hbound : ∀ i, (μs i).toMeasure K ≤ ENNReal.ofReal (∫ x, g x ∂(μs i).toMeasure) := fun i ↦ by
    refine g.integrable.measure_le_integral (Eventually.of_forall hf_nn) fun x hx ↦ ?_
    simp [g, hfK hx]
  have htend : Tendsto (fun i ↦ ENNReal.ofReal (∫ x, g x ∂(μs i).toMeasure)) l
      (𝓝 (ENNReal.ofReal (∫ x, g x ∂μ.toMeasure))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_radonMeasure_iff.mp hlim g)
  calc (l.limsup fun i ↦ (μs i).toMeasure K)
      ≤ l.limsup fun i ↦ ENNReal.ofReal (∫ x, g x ∂(μs i).toMeasure) :=
        limsup_le_limsup (Eventually.of_forall hbound)
    _ = ENNReal.ofReal (∫ x, f x ∂μ.toMeasure) := htend.limsup_eq

/-- Weak-* closedness of active threshold-mass chambers: for any compact set `Kstar : Set X` and
any threshold `qstar : ℝ`, `{ μ : RadonMeasure X | ENNReal.ofReal qstar ≤ μ.toMeasure Kstar }`
is closed in the weak-* topology on `RadonMeasure X`. -/
theorem isClosed_setOf_radonMeasure_ge {Kstar : Set X} (hKstar : IsCompact Kstar) (qstar : ℝ) :
    IsClosed { μ : RadonMeasure X | ENNReal.ofReal qstar ≤ μ.toMeasure Kstar } := by
  have heq : { μ : RadonMeasure X | ENNReal.ofReal qstar ≤ μ.toMeasure Kstar } =
      ⋂ (f : C_c(X, ℝ)) (_ : EqOn (f : X → ℝ) 1 Kstar) (_ : 0 ≤ (f : X → ℝ)),
        { μ : RadonMeasure X | ENNReal.ofReal qstar ≤ ENNReal.ofReal (∫ x, f x ∂μ.toMeasure) } := by
    ext μ
    rw [Set.mem_ofPred_eq, hKstar.measure_eq_biInf_integral_hasCompactSupport μ.toMeasure]
    simp only [le_iInf_iff, mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h f hf1 hf0 ↦ h f f.continuous f.hasCompactSupport hf1 hf0,
      fun h f hf_cont hf_comp hf1 hf0 ↦ h ⟨⟨f, hf_cont⟩, hf_comp⟩ hf1 hf0⟩
  rw [heq]
  exact isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_Ici.preimage (ENNReal.continuous_ofReal.comp (continuous_integral_radonMeasure f))

end RadonMeasureLocallyCompact

section RadonMeasureSecondCountable

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- Existence of a countable continuous point-separating evaluation map
`RadonMeasure X → (ℕ → ℝ)` on any locally compact, second-countable Hausdorff Borel space `X`. -/
theorem exists_countable_separating_radonMeasure :
    ∃ Φ : RadonMeasure X → (ℕ → ℝ), Continuous Φ ∧ Function.Injective Φ := by
  obtain ⟨D, hD⟩ := MeasureTheory.exists_countable_dense_compactlySupported (α := X)
  refine ⟨fun μ k ↦ ∫ x, D k x ∂μ.toMeasure,
    continuous_pi fun k ↦ continuous_integral_radonMeasure (D k), fun μ₁ μ₂ h₁₂ ↦ ?_⟩
  refine RadonMeasure.ext_of_forall_integral_eq fun f ↦ ?_
  obtain ⟨K, hK, hfK, happrox⟩ := hD f
  have hK_int : ∀ (μ : RadonMeasure X) (g : C_c(X, ℝ)),
      tsupport (g : X → ℝ) ⊆ K →
      ∫ x, (f x - g x) ∂μ.toMeasure = ∫ x in K, (f x - g x) ∂μ.toMeasure := fun μ g hgK ↦ by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxK ↦ ?_
    have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxK (hfK h)
    have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxK (hgK h)
    rw [hfx, hgx, sub_self]
  have hdiff_zero : |(∫ x, f x ∂μ₁.toMeasure) - (∫ x, f x ∂μ₂.toMeasure)| ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    let C : ℝ := μ₁.toMeasure.real K + μ₂.toMeasure.real K + 1
    have hC_pos : 0 < C := by
      dsimp only [C]
      positivity
    let ε : ℝ := δ / C
    have hε_pos : 0 < ε := div_pos hδ hC_pos
    obtain ⟨k, hDk_supp, hDk_le⟩ := happrox ε hε_pos
    have hbound_one : ∀ μ : RadonMeasure X,
        |(∫ x, f x ∂μ.toMeasure) - (∫ x, D k x ∂μ.toMeasure)| ≤ ε * μ.toMeasure.real K := by
      intro μ
      have hfinK : Fact (μ.toMeasure K < ⊤) := ⟨hK.measure_lt_top⟩
      rw [← integral_sub f.integrable (D k).integrable, hK_int μ (D k) hDk_supp,
        ← Real.norm_eq_abs]
      calc ‖∫ x in K, (f x - D k x) ∂μ.toMeasure‖
          ≤ ε * (μ.toMeasure.restrict K).real univ := by
            refine norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ ?_)
            rw [Real.norm_eq_abs]
            exact hDk_le x
        _ = ε * μ.toMeasure.real K := by
            rw [measureReal_restrict_apply_univ]
    have hDk_eq : ∫ x, D k x ∂μ₁.toMeasure = ∫ x, D k x ∂μ₂.toMeasure := congr_fun h₁₂ k
    calc |(∫ x, f x ∂μ₁.toMeasure) - (∫ x, f x ∂μ₂.toMeasure)|
        = |((∫ x, f x ∂μ₁.toMeasure) - (∫ x, D k x ∂μ₁.toMeasure)) -
            ((∫ x, f x ∂μ₂.toMeasure) - (∫ x, D k x ∂μ₂.toMeasure))| := by
          rw [hDk_eq]; ring_nf
      _ ≤ |(∫ x, f x ∂μ₁.toMeasure) - (∫ x, D k x ∂μ₁.toMeasure)| +
            |(∫ x, f x ∂μ₂.toMeasure) - (∫ x, D k x ∂μ₂.toMeasure)| := abs_sub _ _
      _ ≤ ε * μ₁.toMeasure.real K + ε * μ₂.toMeasure.real K :=
          add_le_add (hbound_one μ₁) (hbound_one μ₂)
      _ ≤ ε * C := by
          dsimp only [C]
          nlinarith [hε_pos]
      _ = δ := div_mul_cancel₀ δ hC_pos.ne'
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hdiff_zero (abs_nonneg _)))

end RadonMeasureSecondCountable

section RadonMeasureDirac

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- Regularity of the Dirac measure `Measure.dirac x` on a Hausdorff Borel space. -/
theorem regular_dirac (x : X) : (Measure.dirac x).Regular := by
  have : (Measure.dirac x).OuterRegular :=
    ⟨fun A hA r hr ↦ by
      by_cases hx : x ∈ A
      · rw [Measure.dirac_apply' _ hA, indicator_of_mem hx, Pi.one_apply] at hr
        exact ⟨univ, subset_univ A, isOpen_univ, by simpa using hr⟩
      · have hc : Measure.dirac x {x}ᶜ = 0 := by
          rw [Measure.dirac_apply' _ isOpen_compl_singleton.measurableSet,
            indicator_of_notMem (by simp)]
        exact ⟨{x}ᶜ, fun y hy hyeq ↦ hx (hyeq ▸ hy), isOpen_compl_singleton,
          hc.trans_lt (zero_le.trans_lt hr)⟩⟩
  refine ⟨fun U hU r hr ↦ ?_⟩
  by_cases hx : x ∈ U
  · refine ⟨{x}, singleton_subset_iff.mpr hx, isCompact_singleton, ?_⟩
    rw [Measure.dirac_apply' _ hU.measurableSet, indicator_of_mem hx, Pi.one_apply] at hr
    simpa using hr
  · have h0 : Measure.dirac x U = 0 := by
      rw [Measure.dirac_apply' _ hU.measurableSet, indicator_of_notMem hx]
    rw [h0] at hr
    exact (not_lt_zero hr).elim

/-- Dirac point-mass Radon measure `δ_x` on `X`. -/
def RadonMeasure.dirac (x : X) : RadonMeasure X where
  toMeasure := Measure.dirac x
  isLocallyFinite := inferInstance
  isRegular := regular_dirac x

lemma RadonMeasure.dirac_def (x : X) :
    RadonMeasure.dirac x = ⟨Measure.dirac x, inferInstance, regular_dirac x⟩ :=
  rfl

@[simp, grind =]
lemma RadonMeasure.toMeasure_dirac (x : X) :
    (RadonMeasure.dirac x).toMeasure = Measure.dirac x :=
  rfl

/-- Continuity of the Dirac embedding `x ↦ RadonMeasure.dirac x` into the weak-* topology. -/
theorem continuous_radonMeasure_dirac : Continuous (RadonMeasure.dirac : X → RadonMeasure X) := by
  rw [continuous_induced_rng, continuous_pi_iff]
  intro f
  change Continuous fun x : X ↦ ∫ y, f y ∂Measure.dirac x
  have heq : (fun x : X ↦ ∫ y, f y ∂Measure.dirac x) = fun x ↦ f x := by
    ext x
    exact integral_dirac (fun y ↦ f y) x
  rw [heq]
  exact f.continuous

end RadonMeasureDirac

/-! ### 2. Pressure modulo functions of time and concrete decorated state space -/

/-- Equivalence relation on continuous space-time pressure fields identifying `P₁` and `P₂` when
their difference depends only on the time coordinate `s`. -/
def PressureTimeRel (P₁ P₂ : C(Spacetime3, ℝ)) : Prop :=
  ∀ s : ℝ, ∃ c : ℝ, ∀ x : Vec3, P₁ (x, s) - P₂ (x, s) = c

lemma pressureTimeRel_def (P₁ P₂ : C(Spacetime3, ℝ)) :
    PressureTimeRel P₁ P₂ = (∀ s : ℝ, ∃ c : ℝ, ∀ x : Vec3, P₁ (x, s) - P₂ (x, s) = c) :=
  rfl

@[simp, grind =]
lemma pressureTimeRel_iff {P₁ P₂ : C(Spacetime3, ℝ)} :
    PressureTimeRel P₁ P₂ ↔ ∀ s : ℝ, ∃ c : ℝ, ∀ x : Vec3, P₁ (x, s) - P₂ (x, s) = c :=
  Iff.rfl

/-- Spatial-invariance characterization of `PressureTimeRel`: `P₁` and `P₂` differ by a function
of time if and only if `P₁(x, s) - P₂(x, s) = P₁(y, s) - P₂(y, s)` for all `x, y, s`. -/
theorem pressureTimeRel_iff_forall_sub_eq {P₁ P₂ : C(Spacetime3, ℝ)} :
    PressureTimeRel P₁ P₂ ↔
      ∀ (x y : Vec3) (s : ℝ), P₁ (x, s) - P₂ (x, s) = P₁ (y, s) - P₂ (y, s) := by
  refine ⟨fun h x y s ↦ ?_, fun h s ↦ ⟨P₁ (0, s) - P₂ (0, s), fun x ↦ h x 0 s⟩⟩
  obtain ⟨c, hc⟩ := h s
  rw [hc x, hc y]

/-- Equivalence of `PressureTimeRel`. -/
theorem equivalence_pressureTimeRel : Equivalence PressureTimeRel where
  refl P _ := ⟨0, fun x ↦ sub_self (P (x, _))⟩
  symm h s := by
    obtain ⟨c, hc⟩ := h s
    exact ⟨-c, fun x ↦ by linear_combination -(hc x)⟩
  trans h₁₂ h₂₃ s := by
    obtain ⟨c₁, hc₁⟩ := h₁₂ s
    obtain ⟨c₂, hc₂⟩ := h₂₃ s
    exact ⟨c₁ + c₂, fun x ↦ by linear_combination hc₁ x + hc₂ x⟩

/-- Setoid on `C(Spacetime3, ℝ)` identifying continuous pressures modulo functions of time. -/
instance pressureTimeSetoid : Setoid C(Spacetime3, ℝ) where
  r := PressureTimeRel
  iseqv := equivalence_pressureTimeRel

lemma pressureTimeSetoid_def :
    pressureTimeSetoid = ⟨PressureTimeRel, equivalence_pressureTimeRel⟩ :=
  rfl

@[simp, grind =]
lemma pressureTimeSetoid_equiv_iff {P₁ P₂ : C(Spacetime3, ℝ)} :
    P₁ ≈ P₂ ↔ ∀ s : ℝ, ∃ c : ℝ, ∀ x : Vec3, P₁ (x, s) - P₂ (x, s) = c :=
  Iff.rfl

/-- Quotient space of continuous space-time pressures modulo functions of time, equipped with the
quotient topology inherited from the compact-open topology on `C(Spacetime3, ℝ)`. -/
def PressureModTime : Type := Quotient pressureTimeSetoid

/-- Quotient topology on `PressureModTime`. -/
instance instTopologicalSpacePressureModTime : TopologicalSpace PressureModTime :=
  inferInstanceAs (TopologicalSpace (Quotient pressureTimeSetoid))

/-- Borel measurable space on `PressureModTime` generated by its quotient topology. -/
instance instMeasurableSpacePressureModTime : MeasurableSpace PressureModTime :=
  borel PressureModTime

/-- `PressureModTime` carries the Borel $\sigma$-algebra of its quotient topology. -/
instance instBorelSpacePressureModTime : BorelSpace PressureModTime := ⟨rfl⟩

/-- Quotient projection `P ↦ [P]` from continuous space-time pressure fields to
`PressureModTime`. -/
def mkPressureClass (P : C(Spacetime3, ℝ)) : PressureModTime :=
  Quotient.mk pressureTimeSetoid P

lemma mkPressureClass_def (P : C(Spacetime3, ℝ)) :
    mkPressureClass P = Quotient.mk pressureTimeSetoid P :=
  rfl

/-- Continuity of the quotient projection `mkPressureClass`. -/
theorem continuous_mkPressureClass : Continuous mkPressureClass :=
  continuous_quot_mk

/-- Surjectivity of `mkPressureClass`. -/
theorem mkPressureClass_surjective : Function.Surjective mkPressureClass :=
  Quotient.mk_surjective

@[simp, grind =]
theorem mkPressureClass_eq_iff {P₁ P₂ : C(Spacetime3, ℝ)} :
    mkPressureClass P₁ = mkPressureClass P₂ ↔
      ∀ s : ℝ, ∃ c : ℝ, ∀ x : Vec3, P₁ (x, s) - P₂ (x, s) = c :=
  Quotient.eq

/-- Zero pressure class `[0]` in `PressureModTime`. -/
instance instZeroPressureModTime : Zero PressureModTime where
  zero := mkPressureClass 0

@[simp]
lemma mkPressureClass_zero : mkPressureClass 0 = 0 := rfl

instance instInhabitedPressureModTime : Inhabited PressureModTime where
  default := 0

/-- Real scalar multiplication `c • [P] = [c • P]` on `PressureModTime`. -/
instance instSMulRealPressureModTime : SMul ℝ PressureModTime where
  smul c := Quotient.map' (fun P : C(Spacetime3, ℝ) ↦ c • P) fun P₁ P₂ h s ↦ by
    obtain ⟨d, hd⟩ := h s
    exact ⟨c * d, fun x ↦ by
      change c * P₁ (x, s) - c * P₂ (x, s) = c * d
      linear_combination c * hd x⟩

@[simp, grind =]
lemma smul_mkPressureClass (c : ℝ) (P : C(Spacetime3, ℝ)) :
    c • mkPressureClass P = mkPressureClass (c • P) :=
  rfl

/-- Continuous affine-parabolic coordinate map `z ↦ translateSpacetime z₀ (parabolicPointScale λ z)`
on space-time. -/
def parabolicAffineCM (lam : ℝ) (z₀ : Spacetime3) : C(Spacetime3, Spacetime3) :=
  ⟨fun z ↦ translateSpacetime z₀ (parabolicPointScale lam z), by
    have heq : (fun z : Spacetime3 ↦ translateSpacetime z₀ (parabolicPointScale lam z)) =
        fun z : Spacetime3 ↦ (lam • z.1 + z₀.1, lam ^ 2 * z.2 + z₀.2) := by
      ext z <;> simp
    rw [heq]
    fun_prop⟩

@[simp, grind =]
lemma parabolicAffineCM_apply (lam : ℝ) (z₀ z : Spacetime3) :
    parabolicAffineCM lam z₀ z = translateSpacetime z₀ (parabolicPointScale lam z) :=
  rfl

/-- Affine-parabolic pressure renormalization `(y, s) ↦ λ² P(x₀ + λ y, t₀ + λ² s)` on continuous
space-time pressure fields. -/
def renormPressMap (lam : ℝ) (z₀ : Spacetime3) (P : C(Spacetime3, ℝ)) : C(Spacetime3, ℝ) :=
  (lam ^ 2) • P.comp (parabolicAffineCM lam z₀)

lemma renormPressMap_def (lam : ℝ) (z₀ : Spacetime3) (P : C(Spacetime3, ℝ)) :
    renormPressMap lam z₀ P = (lam ^ 2) • P.comp (parabolicAffineCM lam z₀) :=
  rfl

@[simp, grind =]
lemma renormPressMap_apply (lam : ℝ) (z₀ : Spacetime3) (P : C(Spacetime3, ℝ)) (z : Spacetime3) :
    renormPressMap lam z₀ P z =
      lam ^ 2 * P (translateSpacetime z₀ (parabolicPointScale lam z)) := by
  simp [renormPressMap, smul_eq_mul]

/-- Compatibility of `renormPressMap` with equivalence modulo functions of time. -/
theorem renormPressMap_equiv {lam : ℝ} {z₀ : Spacetime3} {P₁ P₂ : C(Spacetime3, ℝ)}
    (h : P₁ ≈ P₂) : renormPressMap lam z₀ P₁ ≈ renormPressMap lam z₀ P₂ := by
  intro s
  obtain ⟨c, hc⟩ := h (lam ^ 2 * s + z₀.2)
  refine ⟨lam ^ 2 * c, fun y ↦ ?_⟩
  rw [renormPressMap_apply, renormPressMap_apply]
  have hpt : translateSpacetime z₀ (parabolicPointScale lam (y, s)) =
      (lam • y + z₀.1, lam ^ 2 * s + z₀.2) := by
    ext <;> simp
  rw [hpt]
  linear_combination lam ^ 2 * hc (lam • y + z₀.1)

/-- Well-definedness of affine-parabolic pressure renormalization on `PressureModTime`. -/
def renormPressClass (lam : ℝ) (z₀ : Spacetime3) : PressureModTime → PressureModTime :=
  Quotient.map' (renormPressMap lam z₀) fun _ _ ↦ renormPressMap_equiv

lemma renormPressClass_def (lam : ℝ) (z₀ : Spacetime3) (q : PressureModTime) :
    renormPressClass lam z₀ q =
      Quotient.map' (renormPressMap lam z₀) (fun _ _ ↦ renormPressMap_equiv) q :=
  rfl

@[simp, grind =]
lemma renormPressClass_mkPressureClass (lam : ℝ) (z₀ : Spacetime3) (P : C(Spacetime3, ℝ)) :
    renormPressClass lam z₀ (mkPressureClass P) = mkPressureClass (renormPressMap lam z₀ P) :=
  rfl

/-- Origin-centered parabolic rescaling `[P] ↦ [P_λ]` with `P_λ(x, t) = λ² P(λ x, λ² t)` on
`PressureModTime`, descending `IncompressibleNavierStokes.rescalePress` modulo functions of time. -/
def rescalePressClass (lam : ℝ) : PressureModTime → PressureModTime :=
  renormPressClass lam 0

lemma rescalePressClass_def (lam : ℝ) : rescalePressClass lam = renormPressClass lam 0 := rfl

@[simp, grind =]
lemma rescalePressClass_mkPressureClass (lam : ℝ) (P : C(Spacetime3, ℝ)) :
    rescalePressClass lam (mkPressureClass P) = mkPressureClass (renormPressMap lam 0 P) :=
  rfl

/-- Agreement of `renormPressMap lam 0 P` with `IncompressibleNavierStokes.rescalePress lam P`. -/
@[simp, grind =]
theorem coe_renormPressMap_zero (lam : ℝ) (P : C(Spacetime3, ℝ)) :
    (renormPressMap lam 0 P : Spacetime3 → ℝ) = rescalePress lam P := by
  ext z
  simp [renormPressMap_apply, rescalePress_apply]

@[simp, grind =]
theorem rescalePressClass_one (q : PressureModTime) : rescalePressClass 1 q = q := by
  refine Quotient.inductionOn q fun P ↦ ?_
  change rescalePressClass 1 (mkPressureClass P) = mkPressureClass P
  rw [rescalePressClass_mkPressureClass]
  congr 1
  ext z
  simp [renormPressMap_apply]

/-- Semigroup law for parabolic rescaling on `PressureModTime`. -/
theorem rescalePressClass_rescalePressClass (mu lam : ℝ) (q : PressureModTime) :
    rescalePressClass mu (rescalePressClass lam q) = rescalePressClass (lam * mu) q := by
  refine Quotient.inductionOn q fun P ↦ ?_
  change rescalePressClass mu (rescalePressClass lam (mkPressureClass P)) =
    rescalePressClass (lam * mu) (mkPressureClass P)
  rw [rescalePressClass_mkPressureClass, rescalePressClass_mkPressureClass,
    rescalePressClass_mkPressureClass]
  congr 1
  ext z
  simp only [renormPressMap_apply, translateSpacetime_zero,
    parabolicPointScale_parabolicPointScale]
  rw [mul_comm mu lam]
  ring

/-- Full affine-parabolic renormalization cocycle on `PressureModTime`: composing renormalization
by `(lam₁, z₀)` followed by `(lam₂, w)` equals renormalization by `(lam₁ * lam₂)` centered at
`translateSpacetime z₀ (parabolicPointScale lam₁ w)`. -/
theorem renormPressClass_renormPressClass (lam₂ : ℝ) (w : Spacetime3) (lam₁ : ℝ) (z₀ : Spacetime3)
    (q : PressureModTime) :
    renormPressClass lam₂ w (renormPressClass lam₁ z₀ q) =
      renormPressClass (lam₁ * lam₂) (translateSpacetime z₀ (parabolicPointScale lam₁ w)) q := by
  refine Quotient.inductionOn q fun P ↦ ?_
  change renormPressClass lam₂ w (renormPressClass lam₁ z₀ (mkPressureClass P)) =
    renormPressClass (lam₁ * lam₂)
      (translateSpacetime z₀ (parabolicPointScale lam₁ w)) (mkPressureClass P)
  rw [renormPressClass_mkPressureClass, renormPressClass_mkPressureClass,
    renormPressClass_mkPressureClass]
  congr 1
  ext ⟨y, s⟩
  simp only [renormPressMap_apply]
  have hcoord : translateSpacetime z₀
      (parabolicPointScale lam₁ (translateSpacetime w (parabolicPointScale lam₂ (y, s)))) =
      translateSpacetime (translateSpacetime z₀ (parabolicPointScale lam₁ w))
        (parabolicPointScale (lam₁ * lam₂) (y, s)) := by
    ext i
    · simp only [fst_translateSpacetime, fst_parabolicPointScale, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    · simp only [snd_translateSpacetime, snd_parabolicPointScale]
      ring
  rw [hcoord]
  ring

/-- Canonical gauge-fixing map `P ↦ ((x, s) ↦ P(x, s) - P(0, s))` subtracting the value along the
spatial origin line `x = 0`. -/
def normalizePressAtOrigin (P : C(Spacetime3, ℝ)) : C(Spacetime3, ℝ) :=
  P - P.comp ⟨fun z : Spacetime3 ↦ (0, z.2), continuous_const.prodMk continuous_snd⟩

lemma normalizePressAtOrigin_def (P : C(Spacetime3, ℝ)) :
    normalizePressAtOrigin P =
      P - P.comp ⟨fun z : Spacetime3 ↦ (0, z.2), continuous_const.prodMk continuous_snd⟩ :=
  rfl

@[simp, grind =]
lemma normalizePressAtOrigin_apply (P : C(Spacetime3, ℝ)) (z : Spacetime3) :
    normalizePressAtOrigin P z = P z - P (0, z.2) :=
  rfl

lemma normalizePressAtOrigin_zero_left (P : C(Spacetime3, ℝ)) (s : ℝ) :
    normalizePressAtOrigin P (0, s) = 0 :=
  sub_self (P (0, s))

/-- Continuity of `normalizePressAtOrigin` in the compact-open topology on `C(Spacetime3, ℝ)`. -/
theorem continuous_normalizePressAtOrigin : Continuous normalizePressAtOrigin :=
  continuous_id.sub
    (ContinuousMap.continuous_precomp
      ⟨fun z : Spacetime3 ↦ (0, z.2), continuous_const.prodMk continuous_snd⟩)

/-- Canonical homeomorphism identifying `PressureModTime` with the closed subspace of continuous
space-time pressure fields vanishing along the spatial origin `x = 0` at every time `s`. -/
def pressureModTimeHomeo :
    PressureModTime ≃ₜ { P : C(Spacetime3, ℝ) // ∀ s : ℝ, P (0, s) = 0 } where
  toFun := Quotient.lift
    (fun P : C(Spacetime3, ℝ) ↦ ⟨normalizePressAtOrigin P, normalizePressAtOrigin_zero_left P⟩)
    fun P₁ P₂ h ↦ by
      ext ⟨x, s⟩
      simp only [normalizePressAtOrigin_apply]
      have hsub := pressureTimeRel_iff_forall_sub_eq.mp h x 0 s
      linarith
  invFun Q := mkPressureClass Q.1
  left_inv q := Quotient.inductionOn q fun P ↦ by
    change mkPressureClass (normalizePressAtOrigin P) = mkPressureClass P
    rw [mkPressureClass_eq_iff]
    intro s
    exact ⟨-P (0, s), fun x ↦ by simp [normalizePressAtOrigin_apply]⟩
  right_inv Q := Subtype.ext <| ContinuousMap.ext fun ⟨x, s⟩ ↦ by
    change normalizePressAtOrigin Q.1 (x, s) = Q.1 (x, s)
    rw [normalizePressAtOrigin_apply, Q.2 s, sub_zero]
  continuous_toFun := continuous_quot_lift _
    (continuous_normalizePressAtOrigin.subtype_mk normalizePressAtOrigin_zero_left)
  continuous_invFun := continuous_mkPressureClass.comp continuous_subtype_val

@[simp, grind =]
lemma pressureModTimeHomeo_mkPressureClass_coe (P : C(Spacetime3, ℝ)) :
    (pressureModTimeHomeo (mkPressureClass P)).1 = normalizePressAtOrigin P :=
  rfl

@[simp, grind =]
lemma pressureModTimeHomeo_symm_apply (Q : { P : C(Spacetime3, ℝ) // ∀ s : ℝ, P (0, s) = 0 }) :
    pressureModTimeHomeo.symm Q = mkPressureClass Q.1 :=
  rfl

/-- Hausdorff separation of `PressureModTime`, transported across `pressureModTimeHomeo`. -/
instance instT2SpacePressureModTime : T2Space PressureModTime :=
  pressureModTimeHomeo.isEmbedding.t2Space

/-- Second countability of `PressureModTime`, inherited from `C(Spacetime3, ℝ)` via
`pressureModTimeHomeo`. -/
instance instSecondCountableTopologyPressureModTime : SecondCountableTopology PressureModTime :=
  (Topology.IsEmbedding.subtypeVal.comp pressureModTimeHomeo.isEmbedding).secondCountableTopology

/-- Continuity of `renormPressClass lam z₀` on `PressureModTime`. -/
theorem continuous_renormPressClass (lam : ℝ) (z₀ : Spacetime3) :
    Continuous (renormPressClass lam z₀) := by
  have hmap : Continuous (renormPressMap lam z₀) := by
    change Continuous fun P : C(Spacetime3, ℝ) ↦ (lam ^ 2) • P.comp (parabolicAffineCM lam z₀)
    exact (continuous_const (y := lam ^ 2)).smul
      (ContinuousMap.continuous_precomp (parabolicAffineCM lam z₀))
  exact Continuous.quotient_map' hmap _

/-- Continuity of `rescalePressClass lam` on `PressureModTime`. -/
theorem continuous_rescalePressClass (lam : ℝ) : Continuous (rescalePressClass lam) :=
  continuous_renormPressClass lam 0

/-- Countable continuous point-separating map `PressureModTime → (ℕ → ℝ)` obtained by evaluating
the origin-normalized pressure representative along a countable dense sequence in space-time. -/
theorem exists_countable_separating_pressureModTime :
    ∃ Ψ : PressureModTime → (ℕ → ℝ), Continuous Ψ ∧ Function.Injective Ψ := by
  obtain ⟨zSeq, hz_dense⟩ := TopologicalSpace.exists_dense_seq Spacetime3
  refine ⟨fun q k ↦ (pressureModTimeHomeo q).1 (zSeq k),
    continuous_pi fun k ↦
      (continuous_eval_const (zSeq k)).comp
        (continuous_subtype_val.comp pressureModTimeHomeo.continuous),
    fun q₁ q₂ h ↦ ?_⟩
  apply pressureModTimeHomeo.injective
  apply Subtype.ext
  apply ContinuousMap.ext
  have heq : ((pressureModTimeHomeo q₁).1 : Spacetime3 → ℝ) =
      ((pressureModTimeHomeo q₂).1 : Spacetime3 → ℝ) :=
    hz_dense.equalizer (pressureModTimeHomeo q₁).1.continuous
      (pressureModTimeHomeo q₂).1.continuous (funext fun k ↦ congr_fun h k)
  exact congr_fun heq

/-- Countable continuous point-separating map on continuous space-time velocity fields
`C(Spacetime3, Vec3) → (ℕ → ℝ)`. -/
private theorem exists_countable_separating_velocity :
    ∃ Ξ : C(Spacetime3, Vec3) → (ℕ → ℝ), Continuous Ξ ∧ Function.Injective Ξ := by
  obtain ⟨zSeq, hz_dense⟩ := TopologicalSpace.exists_dense_seq Spacetime3
  let idxFin : ℕ → Fin 3 := fun n ↦ ⟨n % 3, Nat.mod_lt n (by positivity)⟩
  refine ⟨fun U n ↦ U (zSeq (n / 3)) (idxFin n),
    continuous_pi fun n ↦
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) (idxFin n)).comp
        (continuous_eval_const (zSeq (n / 3))),
    fun U₁ U₂ h ↦ ?_⟩
  apply ContinuousMap.ext
  have h_on_dense : ∀ m : ℕ, U₁ (zSeq m) = U₂ (zSeq m) := fun m ↦ by
    ext i
    have hi : i.1 < 3 := i.2
    have hdiv : (3 * m + i.1) / 3 = m := by omega
    have hmod : idxFin (3 * m + i.1) = i := by
      ext
      dsimp only [idxFin]
      omega
    have hval := congr_fun h (3 * m + i.1)
    dsimp only at hval
    rwa [hdiv, hmod] at hval
  have heq : (U₁ : Spacetime3 → Vec3) = (U₂ : Spacetime3 → Vec3) :=
    hz_dense.equalizer U₁.continuous U₂.continuous (funext h_on_dense)
  exact congr_fun heq

/-- Concrete decorated renormalization state $(U, [P], \mu)$ consisting of a continuous rescaled
velocity field on $\mathbb{R}^3 \times \mathbb{R}$, a continuous rescaled pressure class modulo
functions of time, and a nonnegative Radon threshold measure equipped with the weak-* topology. -/
abbrev DecoratedState : Type :=
  C(Spacetime3, Vec3) × PressureModTime × RadonMeasure ThresholdPhaseSpace

/-- Rescaled velocity component `U` of a decorated state `(U, [P], μ)`. -/
def DecoratedState.vel (S : DecoratedState) : C(Spacetime3, Vec3) := S.1

/-- Rescaled pressure class `[P]` of a decorated state `(U, [P], μ)`. -/
def DecoratedState.pressClass (S : DecoratedState) : PressureModTime := S.2.1

/-- Threshold Radon measure component `μ` of a decorated state `(U, [P], μ)`. -/
def DecoratedState.mu (S : DecoratedState) : RadonMeasure ThresholdPhaseSpace := S.2.2

lemma DecoratedState.vel_def (S : DecoratedState) : DecoratedState.vel S = S.1 := rfl

lemma DecoratedState.pressClass_def (S : DecoratedState) : DecoratedState.pressClass S = S.2.1 :=
  rfl

lemma DecoratedState.mu_def (S : DecoratedState) : DecoratedState.mu S = S.2.2 := rfl

@[simp, grind =]
lemma DecoratedState.vel_mk (U : C(Spacetime3, Vec3)) (q : PressureModTime)
    (μ : RadonMeasure ThresholdPhaseSpace) :
    DecoratedState.vel (U, q, μ) = U :=
  rfl

@[simp, grind =]
lemma DecoratedState.pressClass_mk (U : C(Spacetime3, Vec3)) (q : PressureModTime)
    (μ : RadonMeasure ThresholdPhaseSpace) :
    DecoratedState.pressClass (U, q, μ) = q :=
  rfl

@[simp, grind =]
lemma DecoratedState.mu_mk (U : C(Spacetime3, Vec3)) (q : PressureModTime)
    (μ : RadonMeasure ThresholdPhaseSpace) :
    DecoratedState.mu (U, q, μ) = μ :=
  rfl

/-- Extensionality of decorated states via their three coordinate projections. -/
theorem DecoratedState.ext {S₁ S₂ : DecoratedState}
    (hvel : DecoratedState.vel S₁ = DecoratedState.vel S₂)
    (hpress : DecoratedState.pressClass S₁ = DecoratedState.pressClass S₂)
    (hmu : DecoratedState.mu S₁ = DecoratedState.mu S₂) : S₁ = S₂ :=
  Prod.ext hvel (Prod.ext hpress hmu)

/-- Continuity of `DecoratedState.vel`. -/
theorem continuous_decoratedState_vel : Continuous DecoratedState.vel := continuous_fst

/-- Continuity of `DecoratedState.pressClass`. -/
theorem continuous_decoratedState_pressClass : Continuous DecoratedState.pressClass :=
  continuous_fst.comp continuous_snd

/-- Continuity of `DecoratedState.mu`. -/
theorem continuous_decoratedState_mu : Continuous DecoratedState.mu :=
  continuous_snd.comp continuous_snd

/-- Countable continuous point-separating map from `DecoratedState` into the Polish product
`(ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)`. -/
theorem exists_countable_separating_decoratedState :
    ∃ Θ : DecoratedState → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ),
      Continuous Θ ∧ Function.Injective Θ := by
  obtain ⟨Ξ, hΞ_cont, hΞ_inj⟩ := exists_countable_separating_velocity
  obtain ⟨Ψ, hΨ_cont, hΨ_inj⟩ := exists_countable_separating_pressureModTime
  obtain ⟨Φ, hΦ_cont, hΦ_inj⟩ := exists_countable_separating_radonMeasure (X := ThresholdPhaseSpace)
  refine ⟨fun S ↦ (Ξ (DecoratedState.vel S), Ψ (DecoratedState.pressClass S),
      Φ (DecoratedState.mu S)),
    (hΞ_cont.comp continuous_decoratedState_vel).prodMk
      ((hΨ_cont.comp continuous_decoratedState_pressClass).prodMk
        (hΦ_cont.comp continuous_decoratedState_mu)),
    fun S₁ S₂ h ↦ ?_⟩
  rcases Prod.mk.inj h with ⟨h1, h23⟩
  rcases Prod.mk.inj h23 with ⟨h2, h3⟩
  exact DecoratedState.ext (hΞ_inj h1) (hΨ_inj h2) (hΦ_inj h3)

/-- Closed Polish embedding of any compact subset `K : Set DecoratedState` into
`(ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)`. -/
private theorem exists_isClosedEmbedding_of_isCompact_decoratedState
    {K : Set DecoratedState} (hK : IsCompact K) :
    ∃ F : K → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ), Topology.IsClosedEmbedding F := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨Θ, hΘ_cont, hΘ_inj⟩ := exists_countable_separating_decoratedState
  exact ⟨fun s ↦ Θ s.1, (hΘ_cont.comp continuous_subtype_val).isClosedEmbedding
    (hΘ_inj.comp Subtype.val_injective)⟩

/-- Every compact subset `K : Set DecoratedState` is metrizable in the subspace topology. -/
theorem metrizableSpace_of_isCompact_decoratedState
    {K : Set DecoratedState} (hK : IsCompact K) :
    TopologicalSpace.MetrizableSpace K := by
  obtain ⟨_, hF⟩ := exists_isClosedEmbedding_of_isCompact_decoratedState hK
  exact hF.isEmbedding.metrizableSpace

/-- Every compact subset `K : Set DecoratedState` is a Polish space and hence a standard Borel
space with respect to its subspace Borel $\sigma$-algebra. -/
theorem standardBorelSpace_of_isCompact_decoratedState
    {K : Set DecoratedState} (hK : IsCompact K) :
    StandardBorelSpace K := by
  obtain ⟨_, hF⟩ := exists_isClosedEmbedding_of_isCompact_decoratedState hK
  have : PolishSpace K := hF.polishSpace
  infer_instance

/-! ### 3. Stationary Markov law from a closed transition relation -/

/-- Empirical probability measure of a finite initial segment of a sequence. -/
private def empiricalProbMeasure {Ω : Type*} [MeasurableSpace Ω]
    (x : ℕ → Ω) (n : ℕ) : ProbabilityMeasure Ω :=
  ⟨(((n : ℝ≥0∞) + 1)⁻¹) • ∑ j ∈ Finset.range (n + 1), Measure.dirac (x j), by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, _root_.sum_apply]
    have hsum : (∑ j ∈ Finset.range (n + 1), Measure.dirac (x j) univ) = (n : ℝ≥0∞) + 1 := by
      simp
    rw [hsum]
    exact ENNReal.inv_mul_cancel (by simp) (by finiteness)⟩

private lemma empiricalProbMeasure_apply_eq_one {Ω : Type*}
    [MeasurableSpace Ω] {x : ℕ → Ω} {A : Set Ω} (hA : MeasurableSet A) (hx : ∀ j, x j ∈ A)
    (n : ℕ) : (empiricalProbMeasure x n : Measure Ω) A = 1 := by
  change ((((n : ℝ≥0∞) + 1)⁻¹) • ∑ j ∈ Finset.range (n + 1), Measure.dirac (x j)) A = 1
  rw [smul_apply, smul_eq_mul, _root_.sum_apply]
  have hsum : (∑ j ∈ Finset.range (n + 1), Measure.dirac (x j) A) = (n : ℝ≥0∞) + 1 := by
    have hterm : ∀ j, Measure.dirac (x j) A = 1 := fun j ↦ by
      rw [Measure.dirac_apply' _ hA, indicator_of_mem (hx j), Pi.one_apply]
    simp [hterm]
  rw [hsum]
  exact ENNReal.inv_mul_cancel (by simp) (by finiteness)

private lemma integral_empiricalProbMeasure {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (x : ℕ → Ω) (n : ℕ) (g : Ω →ᵇ ℝ) :
    ∫ ω, g ω ∂(empiricalProbMeasure x n : Measure Ω) =
      (((n : ℝ) + 1)⁻¹) * ∑ j ∈ Finset.range (n + 1), g (x j) := by
  change ∫ ω, g ω ∂((((n : ℝ≥0∞) + 1)⁻¹) • ∑ j ∈ Finset.range (n + 1), Measure.dirac (x j)) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_natCast, ENNReal.toReal_one, smul_eq_mul,
    integral_finsetSum_measure (fun j _ ↦ g.integrable (μ := Measure.dirac (x j)))]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact integral_dirac (fun ω ↦ g ω) (x j)

/-- **Krylov–Bogoliubov Stationary Markov Compactification on a Compact Metrizable Chamber**:
let `K` be a compact metrizable Borel space (possibly incorporating arbitrary additional state or
transition marks), `S : ℕ → K` a state sequence, `T ⊆ K × K` a closed relation containing every
successive pair `(S j, S (j + 1))`, and `Cstar ⊆ K` a closed set containing every `S j`. Then
there exist a Borel probability measure `ρ` on `K` and a Markov kernel `P` on `K` such that
`ρ.bind P = ρ`, the transition coupling `ρ ⊗ₘ P` gives full mass `1` to `T`, and `ρ` gives full
mass `1` to `Cstar`. -/
theorem exists_stationary_markov_law_of_compact_chamber
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    [MeasurableSpace K] [BorelSpace K]
    (S : ℕ → K) {T : Set (K × K)} (hT_closed : IsClosed T)
    (hT_mem : ∀ j : ℕ, (S j, S (j + 1)) ∈ T)
    {Cstar : Set K} (hC_closed : IsClosed Cstar) (hC_mem : ∀ j : ℕ, S j ∈ Cstar) :
    ∃ (ρ : Measure K) (P : ProbabilityTheory.Kernel K K),
      IsProbabilityMeasure ρ ∧ ProbabilityTheory.IsMarkovKernel P ∧
      ρ.bind P = ρ ∧
      (ρ ⊗ₘ P) T = 1 ∧ (ρ ⊗ₘ P) Tᶜ = 0 ∧
      ρ Cstar = 1 ∧ ρ Cstarᶜ = 0 := by
  let _ : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  have : Nonempty K := ⟨S 0⟩
  have : PolishSpace K := inferInstance
  have : StandardBorelSpace K := inferInstance
  let edge : ℕ → K × K := fun j ↦ (S j, S (j + 1))
  let πEmp : ℕ → ProbabilityMeasure (K × K) := empiricalProbMeasure edge
  obtain ⟨πLim, -, φ, hφ_mono, hπ_lim⟩ :=
    isCompact_univ.tendsto_subseq (fun n ↦ mem_univ (πEmp n))
  let πMeas : Measure (K × K) := (πLim : Measure (K × K))
  have hπ_T : πMeas T = 1 := by
    have hle : 1 ≤ πMeas T := by
      have h1 : ∀ n, (πEmp (φ n) : Measure (K × K)) T = 1 := fun n ↦
        empiricalProbMeasure_apply_eq_one hT_closed.measurableSet hT_mem (φ n)
      calc (1 : ℝ≥0∞)
          = atTop.limsup (fun _ : ℕ ↦ (1 : ℝ≥0∞)) := (limsup_const (1 : ℝ≥0∞)).symm
        _ = atTop.limsup (fun n ↦ (πEmp (φ n) : Measure (K × K)) T) := by simp_rw [h1]
        _ ≤ πMeas T := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hπ_lim hT_closed
    exact le_antisymm prob_le_one hle
  let ρ₁ : ProbabilityMeasure K := πLim.map Prod.fst
  let ρ₂ : ProbabilityMeasure K := πLim.map Prod.snd
  have hρ₁_emp : ∀ n, (πEmp n).map Prod.fst = empiricalProbMeasure S n := fun n ↦
    Subtype.ext <| Measure.ext fun s hs ↦ by
      change ((πEmp n : Measure (K × K)).map Prod.fst) s = _
      rw [Measure.map_apply measurable_fst hs]
      change ((((n : ℝ≥0∞) + 1)⁻¹) • ∑ j ∈ Finset.range (n + 1),
          Measure.dirac (S j, S (j + 1))) (Prod.fst ⁻¹' s) =
        ((((n : ℝ≥0∞) + 1)⁻¹) • ∑ j ∈ Finset.range (n + 1), Measure.dirac (S j)) s
      simp only [smul_apply, smul_eq_mul, _root_.sum_apply,
        Measure.dirac_apply' _ (measurable_fst hs), Measure.dirac_apply' _ hs]
      rfl
  have hρ₂_emp : ∀ n, (πEmp n).map Prod.snd =
      empiricalProbMeasure (fun j ↦ S (j + 1)) n := fun n ↦
    Subtype.ext <| Measure.ext fun s hs ↦ by
      change ((πEmp n : Measure (K × K)).map Prod.snd) s = _
      rw [Measure.map_apply measurable_snd hs]
      change ((((n : ℝ≥0∞) + 1)⁻¹) • ∑ j ∈ Finset.range (n + 1),
          Measure.dirac (S j, S (j + 1))) (Prod.snd ⁻¹' s) =
        ((((n : ℝ≥0∞) + 1)⁻¹) • ∑ j ∈ Finset.range (n + 1), Measure.dirac (S (j + 1))) s
      simp only [smul_apply, smul_eq_mul, _root_.sum_apply,
        Measure.dirac_apply' _ (measurable_snd hs), Measure.dirac_apply' _ hs]
      rfl
  have hρ₁_lim : Tendsto (fun n ↦ empiricalProbMeasure S (φ n)) atTop (𝓝 ρ₁) := by
    have h1 := ((ProbabilityMeasure.continuous_map continuous_fst).tendsto πLim).comp hπ_lim
    exact h1.congr fun n ↦ hρ₁_emp (φ n)
  have hρ₂_lim : Tendsto (fun n ↦ empiricalProbMeasure (fun j ↦ S (j + 1)) (φ n))
      atTop (𝓝 ρ₂) := by
    have h2 := ((ProbabilityMeasure.continuous_map continuous_snd).tendsto πLim).comp hπ_lim
    exact h2.congr fun n ↦ hρ₂_emp (φ n)
  have hρ_eq : (ρ₁ : Measure K) = (ρ₂ : Measure K) := by
    have hfin := FiniteMeasure.ext_of_forall_integral_eq
      (μ := ρ₁.toFiniteMeasure) (ν := ρ₂.toFiniteMeasure) fun g ↦ ?_
    · exact congr_arg FiniteMeasure.toMeasure hfin
    · have h_diff_lim : Tendsto (fun n ↦
          (∫ x, g x ∂(empiricalProbMeasure (fun j ↦ S (j + 1)) (φ n) : Measure K)) -
            (∫ x, g x ∂(empiricalProbMeasure S (φ n) : Measure K))) atTop
          (𝓝 ((∫ x, g x ∂(ρ₂ : Measure K)) - (∫ x, g x ∂(ρ₁ : Measure K)))) :=
        ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hρ₂_lim g).sub
          (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hρ₁_lim g))
      have h_tele : ∀ N : ℕ,
          (∫ x, g x ∂(empiricalProbMeasure (fun j ↦ S (j + 1)) N : Measure K)) -
            (∫ x, g x ∂(empiricalProbMeasure S N : Measure K)) =
            (g (S (N + 1)) - g (S 0)) / ((N : ℝ) + 1) := fun N ↦ by
        rw [integral_empiricalProbMeasure, integral_empiricalProbMeasure, ← mul_sub,
          ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun j ↦ g (S j)) (N + 1),
          div_eq_inv_mul]
      have h_zero : Tendsto (fun N : ℕ ↦ (g (S (N + 1)) - g (S 0)) / ((N : ℝ) + 1))
          atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun N ↦ ?_)
          (by simpa [div_eq_mul_inv] using
            (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * ‖g‖)))
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
        have h1 : |g (S (N + 1)) - g (S 0)| ≤ 2 * ‖g‖ := by
          have ha : |g (S (N + 1))| ≤ ‖g‖ := by
            simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (S (N + 1))
          have hb : |g (S 0)| ≤ ‖g‖ := by
            simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (S 0)
          calc |g (S (N + 1)) - g (S 0)|
              ≤ |g (S (N + 1))| + |g (S 0)| := abs_sub _ _
            _ ≤ 2 * ‖g‖ := by linarith
        exact div_le_div_of_nonneg_right h1 (by positivity)
      have h_zero_sub : Tendsto (fun n ↦
          (∫ x, g x ∂(empiricalProbMeasure (fun j ↦ S (j + 1)) (φ n) : Measure K)) -
            (∫ x, g x ∂(empiricalProbMeasure S (φ n) : Measure K))) atTop (𝓝 0) := by
        simp_rw [h_tele]
        exact h_zero.comp hφ_mono.tendsto_atTop
      have heq0 := tendsto_nhds_unique h_diff_lim h_zero_sub
      change ∫ x, g x ∂(ρ₁ : Measure K) = ∫ x, g x ∂(ρ₂ : Measure K)
      linarith
  let ρ : Measure K := πMeas.fst
  have hρ_eq_ρ₁ : ρ = (ρ₁ : Measure K) := rfl
  have hρ_prob : IsProbabilityMeasure ρ := by
    rw [hρ_eq_ρ₁]
    infer_instance
  let P : ProbabilityTheory.Kernel K K := πMeas.condKernel
  have hP_markov : ProbabilityTheory.IsMarkovKernel P := inferInstance
  have hdisint : ρ ⊗ₘ P = πMeas := πMeas.disintegrate πMeas.condKernel
  have hstat : ρ.bind P = ρ := by
    calc ρ.bind P
        = (ρ ⊗ₘ P).snd := (Measure.snd_compProd ρ P).symm
      _ = πMeas.snd := by rw [hdisint]
      _ = (ρ₂ : Measure K) := rfl
      _ = (ρ₁ : Measure K) := hρ_eq.symm
      _ = ρ := rfl
  have hC : ρ Cstar = 1 := by
    rw [hρ_eq_ρ₁]
    have hle : 1 ≤ (ρ₁ : Measure K) Cstar := by
      have h1 : ∀ n, (empiricalProbMeasure S (φ n) : Measure K) Cstar = 1 := fun n ↦
        empiricalProbMeasure_apply_eq_one hC_closed.measurableSet hC_mem (φ n)
      calc (1 : ℝ≥0∞)
          = atTop.limsup (fun _ : ℕ ↦ (1 : ℝ≥0∞)) := (limsup_const (1 : ℝ≥0∞)).symm
        _ = atTop.limsup (fun n ↦ (empiricalProbMeasure S (φ n) : Measure K) Cstar) := by
            simp_rw [h1]
        _ ≤ (ρ₁ : Measure K) Cstar :=
            ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ₁_lim hC_closed
    exact le_antisymm prob_le_one hle
  have hTC : (ρ ⊗ₘ P) T = 1 := by rw [hdisint, hπ_T]
  have hTC_compl : (ρ ⊗ₘ P) Tᶜ = 0 :=
    (prob_compl_eq_zero_iff hT_closed.measurableSet).mpr hTC
  have hC_compl : ρ Cstarᶜ = 0 :=
    (prob_compl_eq_zero_iff hC_closed.measurableSet).mpr hC
  exact ⟨ρ, P, hρ_prob, hP_markov, hstat, hTC, hTC_compl, hC, hC_compl⟩

/-- **Stationary Active Markov Renormalization Law on Concrete Decorated States**:
given a sequence `S : ℕ → DecoratedState` lying inside a compact state chamber
`K : Set DecoratedState`, a closed transition relation `T : Set (K × K)` satisfied by every
consecutive pair `(S j, S (j + 1))`, and a uniform positive threshold-mass lower bound
`ENNReal.ofReal qstar ≤ (DecoratedState.mu (S j)).toMeasure Kstar` (`0 < qstar`) on a compact
reference chamber `Kstar : Set ThresholdPhaseSpace`, there exist a Borel probability measure `ρ`
on `K` and a Markov kernel `P` on `K` such that `ρ.bind P = ρ`, `(ρ ⊗ₘ P) T = 1`, and `ρ`
concentrates with probability `1` on active states retaining threshold mass at least `qstar`
(and hence strictly positive mass) on `Kstar`. -/
theorem exists_stationary_markov_law_decoratedState
    (S : ℕ → DecoratedState) {K : Set DecoratedState} (hK : IsCompact K)
    (hS_mem : ∀ j : ℕ, S j ∈ K)
    {T : Set (K × K)} (hT_closed : IsClosed T)
    (hT_mem : ∀ j : ℕ, ((⟨S j, hS_mem j⟩ : K), (⟨S (j + 1), hS_mem (j + 1)⟩ : K)) ∈ T)
    {Kstar : Set ThresholdPhaseSpace} (hKstar : IsCompact Kstar)
    {qstar : ℝ} (hqstar : 0 < qstar)
    (hmass : ∀ j : ℕ, ENNReal.ofReal qstar ≤ (DecoratedState.mu (S j)).toMeasure Kstar) :
    ∃ (ρ : Measure K) (P : ProbabilityTheory.Kernel K K),
      IsProbabilityMeasure ρ ∧ ProbabilityTheory.IsMarkovKernel P ∧
      ρ.bind P = ρ ∧
      (ρ ⊗ₘ P) T = 1 ∧ (ρ ⊗ₘ P) Tᶜ = 0 ∧
      ρ { s : K | ENNReal.ofReal qstar ≤ (DecoratedState.mu s.1).toMeasure Kstar } = 1 ∧
      ρ { s : K | qstar ≤ (DecoratedState.mu s.1).toMeasure.real Kstar } = 1 ∧
      ρ { s : K | 0 < (DecoratedState.mu s.1).toMeasure Kstar } = 1 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : TopologicalSpace.MetrizableSpace K := metrizableSpace_of_isCompact_decoratedState hK
  let Cstar : Set K := { s : K | ENNReal.ofReal qstar ≤ (DecoratedState.mu s.1).toMeasure Kstar }
  have hC_closed : IsClosed Cstar :=
    (isClosed_setOf_radonMeasure_ge hKstar qstar).preimage
      (continuous_decoratedState_mu.comp continuous_subtype_val)
  obtain ⟨ρ, P, hρ_prob, hP_markov, hstat, hT1, hT0, hC1, _⟩ :=
    exists_stationary_markov_law_of_compact_chamber
      (fun j ↦ (⟨S j, hS_mem j⟩ : K)) hT_closed hT_mem hC_closed hmass
  have hC_real : Cstar = { s : K | qstar ≤ (DecoratedState.mu s.1).toMeasure.real Kstar } := by
    ext s
    simp only [Cstar, Set.mem_ofPred_eq, Measure.real]
    rw [ENNReal.ofReal_le_iff_le_toReal hKstar.measure_lt_top.ne]
  have hC_pos_sub : Cstar ⊆ { s : K | 0 < (DecoratedState.mu s.1).toMeasure Kstar } := fun s hs ↦
    (ENNReal.ofReal_pos.mpr hqstar).trans_le hs
  have hpos1 : ρ { s : K | 0 < (DecoratedState.mu s.1).toMeasure Kstar } = 1 :=
    le_antisymm prob_le_one (hC1 ▸ measure_mono hC_pos_sub)
  refine ⟨ρ, P, hρ_prob, hP_markov, hstat, hT1, hT0, hC1, ?_, hpos1⟩
  rwa [← hC_real]

/-- Non-vacuity check on `DecoratedState`: a constant active decorated state carrying a Dirac
threshold measure at `(0, 0, 1)` satisfies all hypotheses of
`exists_stationary_markov_law_decoratedState` with `qstar = 1`. -/
theorem exists_active_stationary_witness_decoratedState :
    let z₀ : ThresholdPhaseSpace := (0, 0, ⟨1, zero_lt_one⟩)
    let S₀ : DecoratedState := (0, 0, RadonMeasure.dirac z₀)
    let K : Set DecoratedState := {S₀}
    ∃ (ρ : Measure K) (P : ProbabilityTheory.Kernel K K),
      IsProbabilityMeasure ρ ∧ ProbabilityTheory.IsMarkovKernel P ∧
      ρ.bind P = ρ ∧
      ρ { s : K | 1 ≤ (DecoratedState.mu s.1).toMeasure.real {z₀} } = 1 := by
  intro z₀ S₀ K
  obtain ⟨ρ, P, hρ, hP, hstat, -, -, -, hreal, -⟩ :=
    exists_stationary_markov_law_decoratedState (fun _ ↦ S₀) isCompact_singleton
      (fun _ ↦ mem_singleton S₀) (T := univ) isClosed_univ (fun _ ↦ mem_univ _)
      (Kstar := {z₀}) isCompact_singleton zero_lt_one (fun _ ↦ by simp [S₀, z₀])
  exact ⟨ρ, P, hρ, hP, hstat, hreal⟩

/-! ### 4. Atomless stationary benchmark: irrational circle rotation -/

/-- Translation `x ↦ x + [α]` on the unit additive circle `AddCircle (1 : ℝ)`. -/
def circleRotation (α : ℝ) (x : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) :=
  x + (α : AddCircle (1 : ℝ))

lemma circleRotation_def (α : ℝ) (x : AddCircle (1 : ℝ)) :
    circleRotation α x = x + (α : AddCircle (1 : ℝ)) :=
  rfl

@[simp, grind =]
lemma circleRotation_apply (α : ℝ) (x : AddCircle (1 : ℝ)) :
    circleRotation α x = x + (α : AddCircle (1 : ℝ)) :=
  rfl

/-- Continuity of `circleRotation α` on `AddCircle (1 : ℝ)`. -/
theorem continuous_circleRotation (α : ℝ) : Continuous (circleRotation α) := by
  unfold circleRotation
  fun_prop

@[simp, grind =]
lemma iterate_circleRotation (α : ℝ) (n : ℕ) (x : AddCircle (1 : ℝ)) :
    (circleRotation α)^[n] x = x + n • (α : AddCircle (1 : ℝ)) := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, circleRotation_apply, succ_nsmul', add_assoc]

/-- Deterministic Markov transition kernel induced by `circleRotation α` on `AddCircle (1 : ℝ)`. -/
def circleRotationKernel (α : ℝ) :
    ProbabilityTheory.Kernel (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ)) :=
  ProbabilityTheory.Kernel.deterministic (circleRotation α)
    (continuous_circleRotation α).measurable

lemma circleRotationKernel_def (α : ℝ) :
    circleRotationKernel α =
      ProbabilityTheory.Kernel.deterministic (circleRotation α)
        (continuous_circleRotation α).measurable :=
  rfl

@[simp, grind =]
lemma circleRotationKernel_apply (α : ℝ) (x : AddCircle (1 : ℝ)) :
    circleRotationKernel α x = Measure.dirac (circleRotation α x) := by
  rw [circleRotationKernel_def, ProbabilityTheory.Kernel.deterministic_apply]

/-- Closed graph `{(x, y) ∈ (AddCircle 1)² | y = x + [α]}` of `circleRotation α`. -/
def circleRotationGraph (α : ℝ) : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
  { p | p.2 = circleRotation α p.1 }

lemma circleRotationGraph_def (α : ℝ) :
    circleRotationGraph α = { p | p.2 = circleRotation α p.1 } :=
  rfl

@[simp, grind =]
lemma mem_circleRotationGraph_iff {α : ℝ} {p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)} :
    p ∈ circleRotationGraph α ↔ p.2 = p.1 + (α : AddCircle (1 : ℝ)) :=
  Iff.rfl

/-- Closedness of `circleRotationGraph α` in `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`. -/
theorem isClosed_circleRotationGraph (α : ℝ) : IsClosed (circleRotationGraph α) :=
  isClosed_eq continuous_snd ((continuous_circleRotation α).comp continuous_fst)

/-- **Atomless Stationary Benchmark (Irrational Circle Rotation)**:
for any irrational `α : ℝ`, Haar Lebesgue measure `volume` on the compact metrizable group
`AddCircle (1 : ℝ)` is a probability measure preserved by the deterministic Markov kernel
`circleRotationKernel α`, the transition coupling `volume ⊗ₘ circleRotationKernel α` gives full
mass `1` to the closed graph `circleRotationGraph α`, `volume` has no atoms
(`NullSingletonClass`, i.e. `∀ x, volume {x} = 0`), and no state is periodic
(`∀ n > 0, ∀ x, x + n • [α] ≠ x`). -/
theorem irrational_circleRotation_stationary_atomless {α : ℝ} (hα : Irrational α) :
    let ρ : Measure (AddCircle (1 : ℝ)) := volume
    IsProbabilityMeasure ρ ∧
      ProbabilityTheory.IsMarkovKernel (circleRotationKernel α) ∧
      IsClosed (circleRotationGraph α) ∧
      ρ.bind (circleRotationKernel α) = ρ ∧
      (ρ ⊗ₘ circleRotationKernel α) (circleRotationGraph α) = 1 ∧
      NullSingletonClass ρ ∧
      (∀ x : AddCircle (1 : ℝ), ρ {x} = 0) ∧
      (∀ (n : ℕ), 0 < n → ∀ x : AddCircle (1 : ℝ),
        x + n • (α : AddCircle (1 : ℝ)) ≠ x) := by
  intro ρ
  have hprob : IsProbabilityMeasure ρ := ⟨UnitAddCircle.measure_univ⟩
  have hmarkov : ProbabilityTheory.IsMarkovKernel (circleRotationKernel α) := by
    rw [circleRotationKernel_def]
    infer_instance
  have hclosed : IsClosed (circleRotationGraph α) := isClosed_circleRotationGraph α
  have hstat : ρ.bind (circleRotationKernel α) = ρ := by
    rw [circleRotationKernel_def, Measure.deterministic_comp_eq_map]
    exact map_add_right_eq_self volume (α : AddCircle (1 : ℝ))
  have hgraph : (ρ ⊗ₘ circleRotationKernel α) (circleRotationGraph α) = 1 := by
    rw [Measure.compProd_apply hclosed.measurableSet]
    have h1 : ∀ x : AddCircle (1 : ℝ),
        circleRotationKernel α x (Prod.mk x ⁻¹' circleRotationGraph α) = 1 := fun x ↦ by
      rw [circleRotationKernel_apply,
        Measure.dirac_apply' _ (measurable_prodMk_left hclosed.measurableSet)]
      have hmem : (x, circleRotation α x) ∈ circleRotationGraph α := rfl
      exact indicator_of_mem hmem 1
    simp_rw [h1]
    simp [ρ]
  have hsingleton : ∀ x : AddCircle (1 : ℝ), ρ {x} = 0 := fun x ↦ by
    rw [← Metric.closedBall_zero (x := x)]
    simp [ρ]
  have hnoatoms : NullSingletonClass ρ := ⟨hsingleton⟩
  have hnoper : ∀ (n : ℕ), 0 < n → ∀ x : AddCircle (1 : ℝ),
      x + n • (α : AddCircle (1 : ℝ)) ≠ x := by
    intro n hn x hper
    have hnsmul : n • (α : AddCircle (1 : ℝ)) = 0 := add_eq_left.mp hper
    rw [← AddCircle.coe_nsmul] at hnsmul
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hnsmul
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    let q : ℚ := (m : ℚ) / (n : ℚ)
    have hrat : (q : ℝ) = α := by
      dsimp only [q]
      push_cast
      rw [div_eq_iff hn_ne]
      simpa [zsmul_eq_mul, nsmul_eq_mul, mul_comm] using hm
    exact hα ⟨q, hrat⟩
  exact ⟨hprob, hmarkov, hclosed, hstat, hgraph, hnoatoms, hsingleton, hnoper⟩

/-! ### 5. Temporal concentration atom under shrinking closed intervals -/

/-- On a compact time interval `Set.Icc a b`, weak-* convergence in `FiniteMeasure (Set.Icc a b)`
is equivalent to convergence of integrals against all continuous functions `C(Set.Icc a b, ℝ)`. -/
theorem tendsto_finiteMeasure_Icc_iff_forall_continuousMap {a b : ℝ}
    {η : ℕ → FiniteMeasure (Set.Icc a b)} {ηLim : FiniteMeasure (Set.Icc a b)} :
    Tendsto η atTop (𝓝 ηLim) ↔
      ∀ f : C(Set.Icc a b, ℝ),
        Tendsto (fun n ↦ ∫ s, f s ∂(η n : Measure (Set.Icc a b))) atTop
          (𝓝 (∫ s, f s ∂(ηLim : Measure (Set.Icc a b)))) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  exact ⟨fun h f ↦ h (BoundedContinuousFunction.mkOfCompact f), fun h g ↦ h g.toContinuousMap⟩

/-- **Temporal Concentration Atom Criterion (General Shrinking Sets)**:
if nonnegative finite Borel measures `η n` on `Set.Icc a b` converge weak-* to `ηLim`, sets
`J n ⊆ Set.Icc a b` shrink into every closed `δ`-neighborhood of `sStar` as `n → ∞`, and
`ENNReal.ofReal qstar ≤ (η n : Measure (Set.Icc a b)) (J n)` for all `n` with `0 < qstar`, then
the limiting measure `ηLim` has an atom at `sStar` of mass at least `qstar`. -/
theorem measure_singleton_ge_of_shrinking_sets {a b : ℝ}
    {η : ℕ → FiniteMeasure (Set.Icc a b)} {ηLim : FiniteMeasure (Set.Icc a b)}
    (hη : Tendsto η atTop (𝓝 ηLim)) (sStar : Set.Icc a b)
    {J : ℕ → Set (Set.Icc a b)}
    (hshrink : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      J n ⊆ { s : Set.Icc a b | |(s : ℝ) - (sStar : ℝ)| ≤ δ })
    {qstar : ℝ} (hqstar : 0 < qstar)
    (hmass : ∀ n : ℕ, ENNReal.ofReal qstar ≤ (η n : Measure (Set.Icc a b)) (J n)) :
    ENNReal.ofReal qstar ≤ (ηLim : Measure (Set.Icc a b)) {sStar} ∧
      qstar ≤ (ηLim : Measure (Set.Icc a b)).real {sStar} ∧
      0 < (ηLim : Measure (Set.Icc a b)) {sStar} := by
  let F : ℝ → Set (Set.Icc a b) := fun δ ↦ { s : Set.Icc a b | |(s : ℝ) - (sStar : ℝ)| ≤ δ }
  have hF_closed : ∀ δ : ℝ, IsClosed (F δ) := fun δ ↦
    isClosed_Iic.preimage (continuous_abs.comp (continuous_subtype_val.sub continuous_const))
  have hF_ge : ∀ δ : ℝ, 0 < δ →
      ENNReal.ofReal qstar ≤ (ηLim : Measure (Set.Icc a b)) (F δ) := fun δ hδ ↦ by
    have hev : ∀ᶠ n in atTop, ENNReal.ofReal qstar ≤ (η n : Measure (Set.Icc a b)) (F δ) :=
      (hshrink δ hδ).mono fun n hn ↦ (hmass n).trans (measure_mono hn)
    calc ENNReal.ofReal qstar
        = atTop.limsup (fun _ : ℕ ↦ ENNReal.ofReal qstar) := (limsup_const _).symm
      _ ≤ atTop.limsup (fun n ↦ (η n : Measure (Set.Icc a b)) (F δ)) := limsup_le_limsup hev
      _ ≤ (ηLim : Measure (Set.Icc a b)) (F δ) :=
          FiniteMeasure.limsup_measure_closed_le_of_tendsto hη (hF_closed δ)
  let G : ℕ → Set (Set.Icc a b) := fun k ↦ F (((k : ℝ) + 1)⁻¹)
  have hG_anti : Antitone G := fun k₁ k₂ hk s hs ↦ by
    have hinv : ((k₂ : ℝ) + 1)⁻¹ ≤ ((k₁ : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    exact hs.trans hinv
  have hG_inter : (⋂ k : ℕ, G k) = {sStar} := by
    ext s
    simp only [mem_iInter, mem_singleton_iff, G, F, Set.mem_ofPred_eq]
    refine ⟨fun hall ↦ ?_, fun h ↦ by
      subst h
      intro k
      simp only [sub_self, abs_zero, inv_nonneg]
      positivity⟩
    have hlim_inv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hle0 : |(s : ℝ) - (sStar : ℝ)| ≤ 0 :=
      ge_of_tendsto' hlim_inv fun k ↦ by simpa only [one_div] using hall k
    have habs0 : |(s : ℝ) - (sStar : ℝ)| = 0 := le_antisymm hle0 (abs_nonneg _)
    exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp habs0))
  have hmeas_tendsto : Tendsto (fun k : ℕ ↦ (ηLim : Measure (Set.Icc a b)) (G k)) atTop
      (𝓝 ((ηLim : Measure (Set.Icc a b)) {sStar})) := by
    rw [← hG_inter]
    exact tendsto_measure_iInter_atTop
      (fun k ↦ (hF_closed (((k : ℝ) + 1)⁻¹)).measurableSet.nullMeasurableSet)
      hG_anti ⟨0, measure_ne_top _ _⟩
  have hge_ennreal : ENNReal.ofReal qstar ≤ (ηLim : Measure (Set.Icc a b)) {sStar} :=
    ge_of_tendsto' hmeas_tendsto fun k ↦ hF_ge (((k : ℝ) + 1)⁻¹) (by positivity)
  have hge_real : qstar ≤ (ηLim : Measure (Set.Icc a b)).real {sStar} :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hge_ennreal
  have hpos : 0 < (ηLim : Measure (Set.Icc a b)) {sStar} :=
    (ENNReal.ofReal_pos.mpr hqstar).trans_le hge_ennreal
  exact ⟨hge_ennreal, hge_real, hpos⟩

/-- **Temporal Concentration Atom Criterion for Shrinking Closed Intervals**:
if nonnegative finite Borel measures `η n` on `Set.Icc a b` converge weak-* to `ηLim`, closed
subintervals `Set.Icc (l n) (r n)` have endpoints converging to `sStar`, and
`ENNReal.ofReal qstar ≤ (η n : Measure (Set.Icc a b)) (Set.Icc (l n) (r n))` for all `n` with
`0 < qstar`, then `ENNReal.ofReal qstar ≤ (ηLim : Measure (Set.Icc a b)) {sStar}` and
`qstar ≤ (ηLim : Measure (Set.Icc a b)).real {sStar}`. -/
theorem measure_singleton_ge_of_shrinking_closed_intervals {a b : ℝ}
    {η : ℕ → FiniteMeasure (Set.Icc a b)} {ηLim : FiniteMeasure (Set.Icc a b)}
    (hη : Tendsto η atTop (𝓝 ηLim)) (sStar : Set.Icc a b)
    {l r : ℕ → Set.Icc a b} (hl : Tendsto l atTop (𝓝 sStar)) (hr : Tendsto r atTop (𝓝 sStar))
    {qstar : ℝ} (hqstar : 0 < qstar)
    (hmass : ∀ n : ℕ,
      ENNReal.ofReal qstar ≤ (η n : Measure (Set.Icc a b)) (Set.Icc (l n) (r n))) :
    ENNReal.ofReal qstar ≤ (ηLim : Measure (Set.Icc a b)) {sStar} ∧
      qstar ≤ (ηLim : Measure (Set.Icc a b)).real {sStar} ∧
      0 < (ηLim : Measure (Set.Icc a b)) {sStar} := by
  refine measure_singleton_ge_of_shrinking_sets hη sStar (fun δ hδ ↦ ?_) hqstar hmass
  have hl' : ∀ᶠ n in atTop, |(l n : ℝ) - (sStar : ℝ)| < δ := by
    simpa [Subtype.dist_eq, Real.dist_eq] using
      Metric.tendsto_atTop.mp hl δ hδ |> eventually_atTop.mpr
  have hr' : ∀ᶠ n in atTop, |(r n : ℝ) - (sStar : ℝ)| < δ := by
    simpa [Subtype.dist_eq, Real.dist_eq] using
      Metric.tendsto_atTop.mp hr δ hδ |> eventually_atTop.mpr
  filter_upwards [hl', hr'] with n hln hrn s hs
  rcases hs with ⟨hls, hsr⟩
  have h1 : (l n : ℝ) ≤ (s : ℝ) := hls
  have h2 : (s : ℝ) ≤ (r n : ℝ) := hsr
  rw [Set.mem_ofPred_eq, abs_le]
  rw [abs_lt] at hln hrn
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2605_01873

end
