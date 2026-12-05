module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Jakubowski, "The Riesz representation
   in submetric spaces and its probabilistic aspects", arXiv:2610.35661,
   https://arxiv.org/abs/2610.35661. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Sequences
public import Papers.arxiv_2610_35661.RieszRepresentation
public import Papers.arxiv_2610_35661.SkorokhodParametrization
public import Papers.arxiv_2610_35661.Submetric

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Topology.Metrizable.Basic

/-!
# The Coupling Sequential Topology on Tight Probability Measures

This module formalizes Section 4 (lines 602–645) of Adam Jakubowski, *"The Riesz representation
in submetric spaces and its probabilistic aspects"* (`arXiv:2610.35661`), constructing the
sequential topology `τ(⇉)` on the space `P(X, τ)` of `τ`-tight Borel probability measures on a
submetric space `(X, τ)` under standard Lean axioms.

## Main declarations

* `TightProbMeasure`: the space `P(X, τ)` of `τ`-tight probability measures on `(X, borel X)`,
  with conversions `TightProbMeasure.toProbabilityMeasure`, `TightProbMeasure.ofMeasure`,
  `TightProbMeasure.ofProbabilityMeasure`, and integral uniqueness
  (`TightProbMeasure.eq_of_forall_integral_eq`).
* `ConvergesViaCoupling`: convergence `μ_n ⇉ μ_∞` via an almost surely in compacts convergent
  coupling on some probability space, with lifting lemmas (`convergesViaCoupling_of_unitInterval`,
  `convergesViaCoupling_of_coupling`), weak integral convergence
  (`convergesViaCoupling_imp_tendsto_integral`), uniform tightness
  (`convergesViaCoupling_imp_uniformly_tauTight`), and the Fréchet `L`-convergence axioms
  (`convergesViaCoupling_const`, `convergesViaCoupling_subseq`, `convergesViaCoupling_unique`).
* `couplingSequentialTopology`: the sequential topology `τ(⇉)` induced by `ConvergesViaCoupling`,
  together with `isOpen_couplingSequentialTopology_iff`,
  `isClosed_couplingSequentialTopology_iff`, `convergesViaCoupling_imp_tendsto`, and
  `sequentialSpace_couplingSequentialTopology`.
* `trimMeasure`, `prohorovMetricOfCompatible`, `prohorov_dist_eq_sInf_isClosed`,
  `tendsto_prohorov_of_convergesViaCoupling`, `couplingSequentialTopology_le_prohorov`,
  `isSubmetricSpace_couplingSequentialTopology`, and `t2Space_couplingSequentialTopology`:
  the compatible Prohorov metric on `P(X, τ)` for any `τ`-continuous metric `d`, proving that
  `(P(X, τ), τ(⇉))` is a Hausdorff submetric space.
* `tendsto_couplingSequentialTopology_iff`: Kisyński's characterization of convergence in `τ(⇉)`
  via a posteriori subsequential convergence (`\ref{rem:rec}`).
* `le_of_isCompact_iff_of_sequential_t2` and
  `couplingSequentialTopology_finest_preserving_compacts`: `τ(⇉)` is the finest topology on
  `P(X, τ)` preserving the family of `τ(⇉)`-compact sets.

## Source correspondence

* Section 4, lines 602–605: `convergesViaCoupling_imp_tendsto_integral`.
* Section 4, Definition L620–623: `ConvergesViaCoupling`.
* Section 4, lines 625–631: `convergesViaCoupling_const`, `convergesViaCoupling_subseq`,
  `convergesViaCoupling_unique`, `couplingSequentialTopology`, `prohorovMetricOfCompatible`,
  `prohorov_dist_eq_sInf_isClosed`, `isSubmetricSpace_couplingSequentialTopology`.
* Section 4, Remark `\ref{rem:rec}`: `tendsto_couplingSequentialTopology_iff`.
* Section 4, Remark L641–644: `le_of_isCompact_iff_of_sequential_t2`,
  `couplingSequentialTopology_finest_preserving_compacts`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_35661

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal Topology unitInterval

noncomputable section

universe u v

/-! ### Tight Borel probability measures `P(X, τ)` -/

/-- The space `P(X, τ)` of `τ`-tight Borel probability measures on `(X, τ)`. -/
@[ext]
structure TightProbMeasure (X : Type*) [TopologicalSpace X] where
  /-- Underlying Borel probability measure on `(X, borel X)`. -/
  toMeasure : @MeasureTheory.Measure X (borel X)
  /-- Proof that `toMeasure` is a probability measure on `(X, borel X)`. -/
  isProbabilityMeasure' : @MeasureTheory.IsProbabilityMeasure X (borel X) toMeasure
  /-- Proof that `toMeasure` is `τ`-tight. -/
  isTight' : @IsTightMeasureSet X (borel X) inferInstance {toMeasure}

namespace TightProbMeasure

section Basic

variable {X : Type*} [TopologicalSpace X]

/-- Every `TightProbMeasure` is a probability measure on `(X, borel X)`. -/
theorem isProbabilityMeasure (μ : TightProbMeasure X) :
    @MeasureTheory.IsProbabilityMeasure X (borel X) μ.toMeasure :=
  μ.isProbabilityMeasure'

/-- Every `TightProbMeasure` is `τ`-tight. -/
theorem isTight (μ : TightProbMeasure X) :
    @IsTightMeasureSet X (borel X) inferInstance {μ.toMeasure} :=
  μ.isTight'

/-- Coercion of a `TightProbMeasure X` to a Mathlib `ProbabilityMeasure X` on `(X, borel X)`. -/
def toProbabilityMeasure (μ : TightProbMeasure X) :
    @MeasureTheory.ProbabilityMeasure X (borel X) :=
  ⟨μ.toMeasure, μ.isProbabilityMeasure⟩

/-- Defining property of `toProbabilityMeasure`. -/
@[simp]
theorem toProbabilityMeasure_coe (μ : TightProbMeasure X) :
    (μ.toProbabilityMeasure : @MeasureTheory.Measure X (borel X)) = μ.toMeasure := by
  unfold toProbabilityMeasure; rfl

/-- `toProbabilityMeasure` is injective on `TightProbMeasure X`. -/
theorem toProbabilityMeasure_injective :
    Function.Injective (toProbabilityMeasure (X := X)) := by
  intro μ ν h; ext1
  exact congrArg (fun ρ : @MeasureTheory.ProbabilityMeasure X (borel X) ↦
    (ρ : @MeasureTheory.Measure X (borel X))) h

omit [TopologicalSpace X] in
private lemma measure_cast_apply {m₁ m₂ : MeasurableSpace X} (h : m₁ = m₂)
    (μ : @MeasureTheory.Measure X m₁) (s : Set X) : (h ▸ μ) s = μ s := by
  subst h; rfl

private lemma ofMeasure_aux {m₁ m₂ : MeasurableSpace X} (h : m₁ = m₂)
    (μ : @MeasureTheory.Measure X m₁) (hprob : @MeasureTheory.IsProbabilityMeasure X m₁ μ)
    (htight : @IsTightMeasureSet X m₁ _ {μ}) :
    @MeasureTheory.IsProbabilityMeasure X m₂ (h ▸ μ) ∧
      @IsTightMeasureSet X m₂ _ {h ▸ μ} := by
  subst h; exact ⟨hprob, htight⟩

/-- Construct a `TightProbMeasure X` from a `τ`-tight Borel probability measure on any
`BorelSpace X`. -/
def ofMeasure {m : MeasurableSpace X} [hb : BorelSpace X]
    (μ : MeasureTheory.Measure X) (hprob : MeasureTheory.IsProbabilityMeasure μ)
    (htight : IsTightMeasureSet {μ}) : TightProbMeasure X :=
  let haux := ofMeasure_aux hb.measurable_eq μ hprob htight
  ⟨hb.measurable_eq ▸ μ, haux.1, haux.2⟩

/-- Set-evaluation compatibility for `TightProbMeasure.ofMeasure`. -/
@[simp]
theorem ofMeasure_toMeasure_apply {m : MeasurableSpace X} [hb : BorelSpace X]
    (μ : MeasureTheory.Measure X) (hprob : MeasureTheory.IsProbabilityMeasure μ)
    (htight : IsTightMeasureSet {μ}) (s : Set X) :
    (ofMeasure μ hprob htight).toMeasure s = μ s := by
  unfold ofMeasure
  exact measure_cast_apply hb.measurable_eq μ s

/-- Construct a `TightProbMeasure X` from a `τ`-tight `ProbabilityMeasure X` on any
`BorelSpace X`. -/
def ofProbabilityMeasure {m : MeasurableSpace X} [hb : BorelSpace X]
    (μ : MeasureTheory.ProbabilityMeasure X)
    (htight : IsTightMeasureSet {(μ : MeasureTheory.Measure X)}) : TightProbMeasure X :=
  ofMeasure (μ : MeasureTheory.Measure X) μ.prop htight

/-- Set-evaluation compatibility for `TightProbMeasure.ofProbabilityMeasure`. -/
@[simp]
theorem ofProbabilityMeasure_toMeasure_apply {m : MeasurableSpace X} [hb : BorelSpace X]
    (μ : MeasureTheory.ProbabilityMeasure X)
    (htight : IsTightMeasureSet {(μ : MeasureTheory.Measure X)}) (s : Set X) :
    (ofProbabilityMeasure μ htight).toMeasure s = (μ : MeasureTheory.Measure X) s :=
  ofMeasure_toMeasure_apply (μ : MeasureTheory.Measure X) μ.prop htight s

/-- Uniqueness of a `TightProbMeasure` from integrals against bounded continuous functions on a
submetric space. -/
theorem eq_of_forall_integral_eq (hsub : IsSubmetricSpace X) {μ ν : TightProbMeasure X}
    (hint : ∀ f : X →ᵇ ℝ,
      @MeasureTheory.integral X ℝ _ _ (borel X) μ.toMeasure (fun x ↦ f x) =
        @MeasureTheory.integral X ℝ _ _ (borel X) ν.toMeasure (fun x ↦ f x)) :
    μ = ν := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have _ := μ.isProbabilityMeasure
  have _ := ν.isProbabilityMeasure
  ext1
  exact measure_eq_of_isTight_forall_integral_eq hsub μ.toMeasure ν.toMeasure μ.isTight hint

end Basic

end TightProbMeasure

/-! ### Convergence via coupling (Definition L620–623) -/

/-- **Definition L620–623**: a sequence `μ : ℕ → TightProbMeasure X` **converges via coupling**
to `μ_inf : TightProbMeasure X` (`μ_n ⇉ μ_∞`) if on some probability space `(Ω, P)` there exists a
coupling `(Y_n, Y_∞)` with `Y_n ~ μ_n`, `Y_∞ ~ μ_∞`, and `Y_n → Y_∞` almost surely in compacts. -/
def ConvergesViaCoupling {X : Type u} [TopologicalSpace X]
    (μ : ℕ → TightProbMeasure X) (μ_inf : TightProbMeasure X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (ℙ : Measure Ω) (_ : IsProbabilityMeasure ℙ)
    (Y : ℕ → Ω → X) (Y_inf : Ω → X),
      (∀ n, @Measurable Ω X _ (borel X) (Y n)) ∧
      @Measurable Ω X _ (borel X) Y_inf ∧
      (∀ n, @Measure.map Ω X _ (borel X) (Y n) ℙ = (μ n).toMeasure) ∧
      @Measure.map Ω X _ (borel X) Y_inf ℙ = μ_inf.toMeasure ∧
      TendstoAEInCompacts ℙ Y Y_inf

/-- Characterization of `ConvergesViaCoupling`. -/
@[simp]
theorem convergesViaCoupling_iff {X : Type u} [TopologicalSpace X]
    (μ : ℕ → TightProbMeasure X) (μ_inf : TightProbMeasure X) :
    ConvergesViaCoupling μ μ_inf ↔
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (ℙ : Measure Ω) (_ : IsProbabilityMeasure ℙ)
        (Y : ℕ → Ω → X) (Y_inf : Ω → X),
          (∀ n, @Measurable Ω X _ (borel X) (Y n)) ∧
          @Measurable Ω X _ (borel X) Y_inf ∧
          (∀ n, @Measure.map Ω X _ (borel X) (Y n) ℙ = (μ n).toMeasure) ∧
          @Measure.map Ω X _ (borel X) Y_inf ℙ = μ_inf.toMeasure ∧
          TendstoAEInCompacts ℙ Y Y_inf :=
  Iff.rfl

/-- Lift a coupling on `(unitInterval, volume)` to `ConvergesViaCoupling` at universe `u`. -/
theorem convergesViaCoupling_of_unitInterval {X : Type u} [TopologicalSpace X]
    {μ : ℕ → TightProbMeasure X} {μ_inf : TightProbMeasure X}
    (Y : ℕ → unitInterval → X) (Y_inf : unitInterval → X)
    (hY : ∀ n, @Measurable unitInterval X _ (borel X) (Y n))
    (hY_inf : @Measurable unitInterval X _ (borel X) Y_inf)
    (hmap : ∀ n, @Measure.map unitInterval X _ (borel X) (Y n)
      (volume : Measure unitInterval) = (μ n).toMeasure)
    (hmap_inf : @Measure.map unitInterval X _ (borel X) Y_inf
      (volume : Measure unitInterval) = μ_inf.toMeasure)
    (hconv : TendstoAEInCompacts (volume : Measure unitInterval) Y Y_inf) :
    ConvergesViaCoupling μ μ_inf := by
  let Ω : Type u := ULift.{u, 0} unitInterval
  let mΩ : MeasurableSpace Ω := MeasurableSpace.comap ULift.down inferInstance
  let _ : MeasurableSpace Ω := mΩ
  have hdown_meas : Measurable (ULift.down : Ω → unitInterval) :=
    measurable_iff_comap_le.mpr le_rfl
  have hup_meas : Measurable (ULift.up : unitInterval → Ω) := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_comp]
    have hcomp : (ULift.down : Ω → unitInterval) ∘ (ULift.up : unitInterval → Ω) = id := rfl
    rw [hcomp, MeasurableSpace.comap_id]
  let ℙ : Measure Ω := (volume : Measure unitInterval).map ULift.up
  have hℙ_prob : IsProbabilityMeasure ℙ :=
    (Measure.isProbabilityMeasure_map_iff hup_meas.aemeasurable).mpr inferInstance
  let Y' : ℕ → Ω → X := fun n ω ↦ Y n (ULift.down ω)
  let Y'_inf : Ω → X := fun ω ↦ Y_inf (ULift.down ω)
  have hY' : ∀ n, @Measurable Ω X mΩ (borel X) (Y' n) := fun n ↦ (hY n).comp hdown_meas
  have hY'_inf : @Measurable Ω X mΩ (borel X) Y'_inf := hY_inf.comp hdown_meas
  have hmap' : ∀ n, @Measure.map Ω X mΩ (borel X) (Y' n) ℙ = (μ n).toMeasure := fun n ↦ by
    let _ : MeasurableSpace X := borel X
    rw [@Measure.map_map unitInterval Ω X inferInstance mΩ (borel X)
      (volume : Measure unitInterval) (Y' n) ULift.up (hY' n) hup_meas]
    exact hmap n
  have hmap'_inf : @Measure.map Ω X mΩ (borel X) Y'_inf ℙ = μ_inf.toMeasure := by
    let _ : MeasurableSpace X := borel X
    rw [@Measure.map_map unitInterval Ω X inferInstance mΩ (borel X)
      (volume : Measure unitInterval) Y'_inf ULift.up hY'_inf hup_meas]
    exact hmap_inf
  have hae' : ∀ᵐ ω' ∂ℙ, Tendsto (fun n ↦ Y' n ω') atTop (𝓝 (Y'_inf ω')) := by
    rw [ae_iff]
    let B₀ : Set unitInterval :=
      {ω : unitInterval | ¬ Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_inf ω))}
    obtain ⟨N, hBN, hN_meas, hN_null⟩ :=
      exists_measurable_superset_of_null (ae_iff.mp hconv.ae_tendsto :
        (volume : Measure unitInterval) B₀ = 0)
    refine measure_mono_null
      (s := {ω' : Ω | ¬ Tendsto (fun n ↦ Y' n ω') atTop (𝓝 (Y'_inf ω'))})
      (t := ULift.down ⁻¹' N) (fun ω' hω' ↦ hBN hω') ?_
    rw [Measure.map_apply hup_meas (hdown_meas hN_meas)]
    exact hN_null
  have htight' : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ENNReal.ofReal (1 - ε) < ℙ {ω' : Ω | ∀ n : ℕ, Y' n ω' ∈ K} := by
    intro ε hε
    obtain ⟨K, hKc, hK_vol⟩ := hconv.strong_tightness hε
    refine ⟨K, hKc, ?_⟩
    let A : Set unitInterval := {ω : unitInterval | ∀ n : ℕ, Y n ω ∈ K}
    obtain ⟨t, hst, ht_meas, hts_eq⟩ := exists_measurable_superset ℙ (ULift.down ⁻¹' A)
    have hvol_le : (volume : Measure unitInterval) A ≤ ℙ (ULift.down ⁻¹' A) := calc
      (volume : Measure unitInterval) A ≤ (volume : Measure unitInterval) (ULift.up ⁻¹' t) :=
        measure_mono fun ω hω ↦ hst hω
      _ = ℙ t := (Measure.map_apply hup_meas ht_meas).symm
      _ = ℙ (ULift.down ⁻¹' A) := hts_eq
    exact hK_vol.trans_le hvol_le
  exact (convergesViaCoupling_iff μ μ_inf).mpr ⟨Ω, mΩ, ℙ, hℙ_prob, Y', Y'_inf, hY', hY'_inf,
    hmap', hmap'_inf, (tendstoAEInCompacts_iff ℙ Y' Y'_inf).mpr ⟨hae', htight'⟩⟩

/-! ### Private metric and topological helpers (instance-isolated) -/

private lemma isCompact_of_le_metric {X : Type*} {τ : TopologicalSpace X}
    (d : MetricSpace X) (hd_le : τ ≤ d.toUniformSpace.toTopologicalSpace)
    {K : Set X} (hK : @IsCompact X τ K) :
    @IsCompact X d.toUniformSpace.toTopologicalSpace K := by
  have hcont : @Continuous X X τ d.toUniformSpace.toTopologicalSpace id :=
    (@continuous_id_iff_le X τ d.toUniformSpace.toTopologicalSpace).mpr hd_le
  simpa using @IsCompact.image X X τ d.toUniformSpace.toTopologicalSpace K id hK hcont

private lemma isClosed_of_isCompact_metric {X : Type*} (d : MetricSpace X)
    {K : Set X} (hK : @IsCompact X d.toUniformSpace.toTopologicalSpace K) :
    @IsClosed X d.toUniformSpace.toTopologicalSpace K := by
  let _ : MetricSpace X := d; exact hK.isClosed

private lemma measurableSet_of_isClosed_metric {X : Type*} (d : MetricSpace X)
    {A : Set X} (hA : @IsClosed X d.toUniformSpace.toTopologicalSpace A) :
    @MeasurableSet X (@borel X d.toUniformSpace.toTopologicalSpace) A := by
  let _ : MetricSpace X := d; let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩; exact hA.measurableSet

private lemma isOpen_ball_metric {X : Type*} (d : MetricSpace X) (z : X) (r : ℝ) :
    @IsOpen X d.toUniformSpace.toTopologicalSpace (@Metric.ball X d.toPseudoMetricSpace z r) := by
  let _ : MetricSpace X := d; exact Metric.isOpen_ball

private lemma measurableSet_thickening_metric {X : Type*} (d : MetricSpace X) (ε : ℝ)
    (A : Set X) :
    @MeasurableSet X (@borel X d.toUniformSpace.toTopologicalSpace)
      (@Metric.thickening X d.toPseudoMetricSpace.toPseudoEMetricSpace ε A) := by
  let _ : MetricSpace X := d; let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩; exact Metric.isOpen_thickening.measurableSet

private lemma totallyBounded_of_isCompact_metric {X : Type*} (d : MetricSpace X)
    {K : Set X} (hK : @IsCompact X d.toUniformSpace.toTopologicalSpace K) {r : ℝ} (hr : 0 < r) :
    ∃ t : Set X, t.Finite ∧ K ⊆ ⋃ z ∈ t, @Metric.ball X d.toPseudoMetricSpace z r := by
  let _ : MetricSpace X := d; exact (Metric.totallyBounded_iff.mp hK.totallyBounded) r hr

private lemma continuous_metric_dist_pt {X : Type*} (d : MetricSpace X) (y : X) :
    @Continuous X ℝ d.toUniformSpace.toTopologicalSpace inferInstance
      (fun x : X ↦ @dist X d.toPseudoMetricSpace.toDist x y) := by
  let _ : MetricSpace X := d; exact continuous_dist.comp (continuous_id.prodMk continuous_const)

private lemma continuous_dist_pt_of_le {X : Type*} {τ : TopologicalSpace X}
    (d : MetricSpace X) (hd_le : τ ≤ d.toUniformSpace.toTopologicalSpace) (y : X) :
    @Continuous X ℝ τ inferInstance (fun x : X ↦ @dist X d.toPseudoMetricSpace.toDist x y) :=
  @Continuous.mk X ℝ τ inferInstance _ fun s hs ↦
    hd_le _ (@Continuous.isOpen_preimage X ℝ d.toUniformSpace.toTopologicalSpace inferInstance
      _ (continuous_metric_dist_pt d y) s hs)

private lemma exists_dense_seq_in_metric_compact {X : Type*} (d : MetricSpace X)
    {K : Set X} (hK : @IsCompact X d.toUniformSpace.toTopologicalSpace K) (hKne : K.Nonempty) :
    ∃ u : ℕ → X, (∀ j, u j ∈ K) ∧
      ∀ x ∈ K, ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, @dist X d.toPseudoMetricSpace.toDist x (u j) < ε := by
  let _ : MetricSpace X := d
  have _ : TopologicalSpace.SeparableSpace K := hK.isSeparable.separableSpace
  have _ : Nonempty K := hKne.to_subtype
  obtain ⟨v, hv⟩ := TopologicalSpace.exists_dense_seq K
  refine ⟨fun j ↦ (v j).1, fun j ↦ (v j).2, fun x hx ε hε ↦ ?_⟩
  exact (Metric.denseRange_iff.1 hv) ⟨x, hx⟩ ε hε

private lemma measurableSet_tendsto_real {Ω : Type*} [MeasurableSpace Ω]
    (g : ℕ → Ω → ℝ) (g_inf : Ω → ℝ) (hg : ∀ n, Measurable (g n)) (hg_inf : Measurable g_inf) :
    MeasurableSet {ω : Ω | Tendsto (fun n ↦ g n ω) atTop (𝓝 (g_inf ω))} := by
  have heq : {ω : Ω | Tendsto (fun n ↦ g n ω) atTop (𝓝 (g_inf ω))} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ (n : ℕ) (_ : N ≤ n),
        {ω : Ω | |g n ω - g_inf ω| < 1 / ((k : ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.tendsto_atTop,
      Real.dist_eq]
    refine ⟨fun h k ↦ h _ (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn ↦ (hN n hn).trans hk⟩
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦
      measurableSet_lt (continuous_abs.measurable.comp ((hg n).sub hg_inf)) measurable_const

private lemma tendsto_metric_of_dist_zero {X : Type*} (d : MetricSpace X)
    {v : ℕ → X} {p : X}
    (hdist : Tendsto (fun n ↦ @dist X d.toPseudoMetricSpace.toDist (v n) p) atTop (𝓝 0)) :
    Filter.map v atTop ≤ @nhds X d.toUniformSpace.toTopologicalSpace p := by
  let _ : MetricSpace X := d; exact tendsto_iff_dist_tendsto_zero.mpr hdist

private lemma eq_of_nhds_neBot_metric {X : Type*} (d : MetricSpace X) {q p : X}
    (h : NeBot (@nhds X d.toUniformSpace.toTopologicalSpace q ⊓
      @nhds X d.toUniformSpace.toTopologicalSpace p)) : q = p := by
  let _ : MetricSpace X := d; exact eq_of_nhds_neBot h

private lemma tendsto_of_tendsto_dist_in_compact {X : Type*} [τ : TopologicalSpace X]
    (d : MetricSpace X) (hd_le : τ ≤ d.toUniformSpace.toTopologicalSpace)
    {K : Set X} (hK : @IsCompact X τ K) {u : ℕ → X} {p : X}
    (hu : ∀ n, u n ∈ K)
    (hdist : Tendsto (fun n ↦ @dist X d.toPseudoMetricSpace.toDist (u n) p) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 p) := by
  rw [tendsto_nhds]
  intro U hU hpU
  by_contra hnot
  obtain ⟨φ, hφ_mono, hφ_nmem⟩ := extraction_of_frequently_atTop (Filter.not_eventually.mp hnot)
  let F : Filter X := Filter.map (u ∘ φ) atTop
  have hF_le_K : F ≤ 𝓟 K :=
    Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k ↦
      hu (φ k)))
  obtain ⟨q, -, hq⟩ := hK hF_le_K
  have hF_le_Uc : F ≤ 𝓟 Uᶜ :=
    Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall hφ_nmem))
  have hq_Uc : q ∈ Uᶜ :=
    hU.isClosed_compl.closure_eq ▸ mem_closure_iff_clusterPt.mpr (hq.mono hF_le_Uc)
  have hF_le_d : F ≤ @nhds X d.toUniformSpace.toTopologicalSpace p :=
    tendsto_metric_of_dist_zero d (hdist.comp hφ_mono.tendsto_atTop)
  have hq_ne : NeBot (@nhds X d.toUniformSpace.toTopologicalSpace q ⊓
      @nhds X d.toUniformSpace.toTopologicalSpace p) :=
    Filter.NeBot.mono hq (inf_le_inf (nhds_mono hd_le) hF_le_d)
  have hqp : q = p := eq_of_nhds_neBot_metric d hq_ne
  exact hq_Uc (hqp ▸ hpU)

/-- Lift a coupling on ANY probability space `(Ω : Type v)` in a submetric space `(X, τ)` to
`ConvergesViaCoupling` at universe `u` via the canonical pushforward to `(ℕ → X) × X`. -/
theorem convergesViaCoupling_of_coupling {X : Type u} [τ : TopologicalSpace X]
    (hsub : IsSubmetricSpace X) {μ : ℕ → TightProbMeasure X} {μ_inf : TightProbMeasure X}
    {Ω : Type v} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (Y : ℕ → Ω → X) (Y_inf : Ω → X)
    (hY : ∀ n, @Measurable Ω X _ (borel X) (Y n))
    (hY_inf : @Measurable Ω X _ (borel X) Y_inf)
    (hmap : ∀ n, @Measure.map Ω X _ (borel X) (Y n) ℙ = (μ n).toMeasure)
    (hmap_inf : @Measure.map Ω X _ (borel X) Y_inf ℙ = μ_inf.toMeasure)
    (hconv : TendstoAEInCompacts ℙ Y Y_inf) :
    ConvergesViaCoupling μ μ_inf := by
  have ht2 : T2Space X := hsub.t2Space
  obtain ⟨d, hd_le⟩ := isSubmetricSpace_iff.mp hsub
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let Ω' : Type u := (ℕ → X) × X
  let mΩ' : MeasurableSpace Ω' := MeasurableSpace.pi.prod (borel X)
  let _ : MeasurableSpace Ω' := mΩ'
  let Φ : Ω → Ω' := fun ω ↦ (fun n ↦ Y n ω, Y_inf ω)
  have hΦ_meas : Measurable Φ := (measurable_pi_iff.mpr hY).prodMk hY_inf
  let ℙ' : Measure Ω' := ℙ.map Φ
  have hℙ'_prob : IsProbabilityMeasure ℙ' :=
    (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).mpr inferInstance
  let Y' : ℕ → Ω' → X := fun n p ↦ p.1 n
  let Y'_inf : Ω' → X := fun p ↦ p.2
  have hY' : ∀ n, Measurable (Y' n) := fun n ↦ (measurable_pi_apply n).comp measurable_fst
  have hY'_inf : Measurable Y'_inf := measurable_snd
  have hmap' : ∀ n, ℙ'.map (Y' n) = (μ n).toMeasure := fun n ↦ by
    rw [Measure.map_map (hY' n) hΦ_meas]; exact hmap n
  have hmap'_inf : ℙ'.map Y'_inf = μ_inf.toMeasure := by
    rw [Measure.map_map hY'_inf hΦ_meas]; exact hmap_inf
  have htight' : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ENNReal.ofReal (1 - ε) < ℙ' {p : Ω' | ∀ n : ℕ, Y' n p ∈ K} := by
    intro ε hε
    obtain ⟨K, hKc, hK_prob⟩ := hconv.strong_tightness hε
    refine ⟨K, hKc, ?_⟩
    have hE_meas : MeasurableSet {p : Ω' | ∀ n : ℕ, Y' n p ∈ K} := by
      rw [show {p : Ω' | ∀ n : ℕ, Y' n p ∈ K} = ⋂ n : ℕ, Y' n ⁻¹' K by ext p; simp]
      exact MeasurableSet.iInter fun n ↦ (hY' n) hKc.isClosed.measurableSet
    rw [Measure.map_apply hΦ_meas hE_meas]; exact hK_prob
  have hex_K : ∀ m : ℕ, ∃ K : Set X, IsCompact K ∧ K.Nonempty ∧
      ENNReal.ofReal (1 - 1 / ((m : ℝ) + 2)) < ℙ {ω : Ω | ∀ n : ℕ, Y n ω ∈ K} := by
    intro m
    obtain ⟨K, hKc, hK_prob⟩ := hconv.strong_tightness (ε := 1 / ((m : ℝ) + 2)) (by positivity)
    refine ⟨K, hKc, ?_, hK_prob⟩
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty; subst hempty
    have hsub0 : {ω : Ω | ∀ n : ℕ, Y n ω ∈ (∅ : Set X)} = ∅ := by ext ω; simp
    rw [hsub0, measure_empty] at hK_prob
    have hm : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    exact hK_prob.not_ge (ENNReal.ofReal_pos.mpr (by linarith)).le
  choose K hKc hKne hK_prob using hex_K
  have hex_z : ∀ m : ℕ, ∃ z : ℕ → X, (∀ j, z j ∈ K m) ∧
      ∀ x ∈ K m, ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, @dist X d.toPseudoMetricSpace.toDist x (z j) < ε :=
    fun m ↦ exists_dense_seq_in_metric_compact d (isCompact_of_le_metric d hd_le (hKc m)) (hKne m)
  choose z _ hz_dense using hex_z
  let A : ℕ → Set Ω' := fun m ↦
    {p : Ω' | (∀ n : ℕ, p.1 n ∈ K m) ∧ p.2 ∈ K m ∧
      ∀ j : ℕ, Tendsto (fun n ↦ @dist X d.toPseudoMetricSpace.toDist (p.1 n) (z m j)) atTop
        (𝓝 (@dist X d.toPseudoMetricSpace.toDist p.2 (z m j)))}
  have hA_meas : ∀ m : ℕ, MeasurableSet (A m) := fun m ↦ by
    have hKm_meas : MeasurableSet (K m) := (hKc m).isClosed.measurableSet
    have h1 : MeasurableSet {p : Ω' | ∀ n : ℕ, p.1 n ∈ K m} := by
      rw [show {p : Ω' | ∀ n : ℕ, p.1 n ∈ K m} = ⋂ n : ℕ, Y' n ⁻¹' K m by ext p; simp [Y']]
      exact MeasurableSet.iInter fun n ↦ (hY' n) hKm_meas
    have h2 : MeasurableSet {p : Ω' | p.2 ∈ K m} := hY'_inf hKm_meas
    have h3 : MeasurableSet {p : Ω' | ∀ j : ℕ,
        Tendsto (fun n ↦ @dist X d.toPseudoMetricSpace.toDist (p.1 n) (z m j)) atTop
          (𝓝 (@dist X d.toPseudoMetricSpace.toDist p.2 (z m j)))} := by
      rw [show {p : Ω' | ∀ j : ℕ,
          Tendsto (fun n ↦ @dist X d.toPseudoMetricSpace.toDist (p.1 n) (z m j)) atTop
            (𝓝 (@dist X d.toPseudoMetricSpace.toDist p.2 (z m j)))} =
          ⋂ j : ℕ, {p : Ω' |
            Tendsto (fun n ↦ @dist X d.toPseudoMetricSpace.toDist (p.1 n) (z m j)) atTop
              (𝓝 (@dist X d.toPseudoMetricSpace.toDist p.2 (z m j)))} by ext p; simp]
      refine MeasurableSet.iInter fun j ↦ ?_
      have hd_meas : Measurable (fun x : X ↦ @dist X d.toPseudoMetricSpace.toDist x (z m j)) :=
        (continuous_dist_pt_of_le d hd_le (z m j)).measurable
      exact measurableSet_tendsto_real
        (fun n p ↦ @dist X d.toPseudoMetricSpace.toDist (Y' n p) (z m j))
        (fun p ↦ @dist X d.toPseudoMetricSpace.toDist (Y'_inf p) (z m j))
        (fun n ↦ hd_meas.comp (hY' n)) (hd_meas.comp hY'_inf)
    have hA_eq : A m = {p : Ω' | ∀ n : ℕ, p.1 n ∈ K m} ∩
        ({p : Ω' | p.2 ∈ K m} ∩ {p : Ω' | ∀ j : ℕ,
          Tendsto (fun n ↦ @dist X d.toPseudoMetricSpace.toDist (p.1 n) (z m j)) atTop
            (𝓝 (@dist X d.toPseudoMetricSpace.toDist p.2 (z m j)))}) := rfl
    rw [hA_eq]
    exact h1.inter (h2.inter h3)
  have hA_sub : ∀ m : ℕ, A m ⊆ {p : Ω' | Tendsto (fun n ↦ Y' n p) atTop (𝓝 (Y'_inf p))} := by
    intro m p ⟨hp1, hp2, hpd⟩
    have hdist0 : Tendsto (fun n ↦ @dist X d.toPseudoMetricSpace.toDist (p.1 n) p.2) atTop
        (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨j, hj⟩ := hz_dense m p.2 hp2 (ε / 3) (by positivity)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hpd j) (ε / 3) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      have htri : @dist X d.toPseudoMetricSpace.toDist (p.1 n) p.2 ≤
          @dist X d.toPseudoMetricSpace.toDist (p.1 n) (z m j) +
            @dist X d.toPseudoMetricSpace.toDist (z m j) p.2 :=
        @dist_triangle X d.toPseudoMetricSpace (p.1 n) (z m j) p.2
      have h1 : @dist X d.toPseudoMetricSpace.toDist (p.1 n) (z m j) -
          @dist X d.toPseudoMetricSpace.toDist p.2 (z m j) < ε / 3 :=
        (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN n hn)
      have hcomm1 : @dist X d.toPseudoMetricSpace.toDist (z m j) p.2 =
          @dist X d.toPseudoMetricSpace.toDist p.2 (z m j) :=
        @dist_comm X d.toPseudoMetricSpace _ _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (@dist_nonneg X d.toPseudoMetricSpace _ _)]
      linarith
    exact tendsto_of_tendsto_dist_in_compact d hd_le (hKc m) hp1 hdist0
  have hA_measure_ge : ∀ m : ℕ, ENNReal.ofReal (1 - 1 / ((m : ℝ) + 2)) < ℙ' (A m) := by
    intro m
    have hsub_ev : {ω : Ω | ∀ n : ℕ, Y n ω ∈ K m} ⊆
        (Φ ⁻¹' A m) ∪ {ω : Ω | ¬ Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_inf ω))} := by
      intro ω hω
      by_cases hlim : Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_inf ω))
      · exact Or.inl ⟨hω, (hKc m).isClosed.mem_of_tendsto hlim (Eventually.of_forall hω), fun j ↦
          (continuous_dist_pt_of_le d hd_le (z m j)).continuousAt.tendsto.comp hlim⟩
      · exact Or.inr hlim
    have hnull : ℙ {ω : Ω | ¬ Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_inf ω))} = 0 :=
      ae_iff.mp hconv.ae_tendsto
    have hle : ℙ {ω : Ω | ∀ n : ℕ, Y n ω ∈ K m} ≤ ℙ (Φ ⁻¹' A m) :=
      (measure_mono hsub_ev).trans ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero]))
    rw [Measure.map_apply hΦ_meas (hA_meas m)]
    exact (hK_prob m).trans_le hle
  have hUnion_one : ℙ' (⋃ m : ℕ, A m) = 1 := by
    refine le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) ?_
    have hlim : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 - 1 / ((m : ℝ) + 2))) atTop (𝓝 1) := by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.tendsto_ofReal ?_
      have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by
          dsimp; push_cast; ring
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    exact le_of_tendsto' hlim fun m ↦
      (hA_measure_ge m).le.trans (measure_mono (subset_iUnion A m))
  have hae' : ∀ᵐ p ∂ℙ', Tendsto (fun n ↦ Y' n p) atTop (𝓝 (Y'_inf p)) := by
    have hcompl0 : ℙ' (⋃ m : ℕ, A m)ᶜ = 0 := by
      rw [measure_compl (MeasurableSet.iUnion hA_meas) (measure_ne_top ℙ' _),
        measure_univ, hUnion_one, tsub_self]
    have hae_mem : ∀ᵐ p ∂ℙ', p ∈ ⋃ m : ℕ, A m := by
      rw [ae_iff, show {p : Ω' | p ∉ ⋃ m : ℕ, A m} = (⋃ m : ℕ, A m)ᶜ from rfl]
      exact hcompl0
    filter_upwards [hae_mem] with p ⟨_, ⟨m, rfl⟩, hp⟩
    exact hA_sub m hp
  exact (convergesViaCoupling_iff μ μ_inf).mpr ⟨Ω', mΩ', ℙ', hℙ'_prob, Y', Y'_inf, hY', hY'_inf,
    hmap', hmap'_inf, (tendstoAEInCompacts_iff ℙ' Y' Y'_inf).mpr ⟨hae', htight'⟩⟩

/-- **Lines 602–605**: convergence via coupling implies weak convergence of integrals against
every bounded continuous function `f : X →ᵇ ℝ`. -/
theorem convergesViaCoupling_imp_tendsto_integral {X : Type u} [TopologicalSpace X]
    {μ : ℕ → TightProbMeasure X} {μ_inf : TightProbMeasure X}
    (hconv : ConvergesViaCoupling μ μ_inf) (f : X →ᵇ ℝ) :
    Tendsto
      (fun n ↦ @MeasureTheory.integral X ℝ _ _ (borel X) (μ n).toMeasure (fun x ↦ f x))
      atTop
      (𝓝 (@MeasureTheory.integral X ℝ _ _ (borel X) μ_inf.toMeasure (fun x ↦ f x))) := by
  obtain ⟨Ω, mΩ, ℙ, hℙ, Y, Y_inf, hY, hY_inf, hmap, hmap_inf, hconv_ae⟩ :=
    (convergesViaCoupling_iff μ μ_inf).mp hconv
  let _ : MeasurableSpace Ω := mΩ; let _ : IsProbabilityMeasure ℙ := hℙ
  let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
  have hf_map : ∀ n, ∫ x, f x ∂(μ n).toMeasure = ∫ ω, f (Y n ω) ∂ℙ := fun n ↦ by
    have hf_asm : AEStronglyMeasurable (fun x ↦ f x) (Measure.map (Y n) ℙ) :=
      f.continuous.aestronglyMeasurable
    rw [← hmap n, MeasureTheory.integral_map (hY n).aemeasurable hf_asm]
  have hf_map_inf : ∫ x, f x ∂μ_inf.toMeasure = ∫ ω, f (Y_inf ω) ∂ℙ := by
    have hf_asm : AEStronglyMeasurable (fun x ↦ f x) (Measure.map Y_inf ℙ) :=
      f.continuous.aestronglyMeasurable
    rw [← hmap_inf, MeasureTheory.integral_map hY_inf.aemeasurable hf_asm]
  simp_rw [hf_map, hf_map_inf]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (f.continuous.measurable.comp (hY n)).aestronglyMeasurable)
    (MeasureTheory.integrable_const ‖f‖)
    (fun n ↦ Filter.Eventually.of_forall fun ω ↦ f.norm_coe_le_norm (Y n ω)) ?_
  filter_upwards [hconv_ae.ae_tendsto] with ω hω
  exact f.continuous.continuousAt.tendsto.comp hω

/-- In a Hausdorff space, convergence via coupling implies uniform `τ`-tightness of `{μ n}`. -/
theorem convergesViaCoupling_imp_uniformly_tauTight_of_t2Space {X : Type u} [TopologicalSpace X]
    [T2Space X] {μ : ℕ → TightProbMeasure X} {μ_inf : TightProbMeasure X}
    (hconv : ConvergesViaCoupling μ μ_inf) :
    @IsTightMeasureSet X (borel X) _ (Set.range fun n ↦ (μ n).toMeasure) := by
  obtain ⟨Ω, mΩ, ℙ, hℙ, Y, _, hY, _, hmap, _, hconv_ae⟩ :=
    (convergesViaCoupling_iff μ μ_inf).mp hconv
  let _ : MeasurableSpace Ω := mΩ; let _ : IsProbabilityMeasure ℙ := hℙ
  let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
  have htight := isTightMeasureSet_range_map_of_isStronglyTight hY hconv_ae.isStronglyTight
  simpa [hmap] using htight

/-- Convergence via coupling on a submetric space implies uniform `τ`-tightness of `{μ n}`. -/
theorem convergesViaCoupling_imp_uniformly_tauTight {X : Type u} [TopologicalSpace X]
    (hsub : IsSubmetricSpace X) {μ : ℕ → TightProbMeasure X} {μ_inf : TightProbMeasure X}
    (hconv : ConvergesViaCoupling μ μ_inf) :
    @IsTightMeasureSet X (borel X) _ (Set.range fun n ↦ (μ n).toMeasure) := by
  have _ : T2Space X := hsub.t2Space
  exact convergesViaCoupling_imp_uniformly_tauTight_of_t2Space hconv

/-- Fréchet axiom (L1) for `ConvergesViaCoupling`: every constant sequence converges via coupling
to its value. -/
theorem convergesViaCoupling_const {X : Type u} [TopologicalSpace X] (μ : TightProbMeasure X) :
    ConvergesViaCoupling (fun _ ↦ μ) μ := by
  let _ : MeasurableSpace X := borel X
  have _ : IsProbabilityMeasure μ.toMeasure := μ.isProbabilityMeasure
  refine (convergesViaCoupling_iff (fun _ ↦ μ) μ).mpr
    ⟨X, borel X, μ.toMeasure, μ.isProbabilityMeasure, fun _ ↦ id, id,
      fun _ ↦ measurable_id, measurable_id, fun _ ↦ Measure.map_id, Measure.map_id, ?_⟩
  refine (tendstoAEInCompacts_iff μ.toMeasure (fun _ ↦ id) id).mpr
    ⟨Filter.Eventually.of_forall fun _ ↦ tendsto_const_nhds, fun ε hε ↦ ?_⟩
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt_eps : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨K, hKc, hK_compl⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      μ.isTight (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos)
  refine ⟨K, hKc, ?_⟩
  rw [show {x : X | ∀ _ : ℕ, id x ∈ K} = K by ext x; simp]
  have huniv : (1 : ℝ≥0∞) ≤ μ.toMeasure K + μ.toMeasure Kᶜ := by
    rw [← measure_univ (μ := μ.toMeasure)]
    exact (measure_mono (Set.union_compl_self K).symm.subset).trans (measure_union_le K Kᶜ)
  have hsub_le : 1 - ENNReal.ofReal δ ≤ μ.toMeasure K :=
    (tsub_le_tsub_left (hK_compl μ.toMeasure rfl) 1).trans (tsub_le_iff_right.mpr huniv)
  have hlt : ENNReal.ofReal (1 - ε) < 1 - ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hδ_pos.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  exact hlt.trans_le hsub_le

/-- Fréchet axiom (L2) for `ConvergesViaCoupling`: stability under subsequences (and any `φ` with
`Tendsto φ atTop atTop`). -/
theorem convergesViaCoupling_subseq {X : Type u} [TopologicalSpace X]
    {μ : ℕ → TightProbMeasure X} {μ_inf : TightProbMeasure X} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hconv : ConvergesViaCoupling μ μ_inf) :
    ConvergesViaCoupling (μ ∘ φ) μ_inf := by
  obtain ⟨Ω, mΩ, ℙ, hℙ, Y, Y_inf, hY, hY_inf, hmap, hmap_inf, hconv_ae⟩ :=
    (convergesViaCoupling_iff μ μ_inf).mp hconv
  refine (convergesViaCoupling_iff (μ ∘ φ) μ_inf).mpr
    ⟨Ω, mΩ, ℙ, hℙ, fun k ↦ Y (φ k), Y_inf, fun k ↦ hY (φ k), hY_inf,
      fun k ↦ hmap (φ k), hmap_inf, ?_⟩
  refine (tendstoAEInCompacts_iff ℙ (fun k ↦ Y (φ k)) Y_inf).mpr ⟨?_, fun ε hε ↦ ?_⟩
  · filter_upwards [hconv_ae.ae_tendsto] with ω hω
    exact hω.comp hφ
  · obtain ⟨K, hKc, hK_prob⟩ := hconv_ae.strong_tightness hε
    exact ⟨K, hKc, hK_prob.trans_le (measure_mono fun ω hω k ↦ hω (φ k))⟩

/-- Fréchet axiom (L3) for `ConvergesViaCoupling`: uniqueness of coupling limits on a submetric
space. -/
theorem convergesViaCoupling_unique {X : Type u} [TopologicalSpace X]
    (hsub : IsSubmetricSpace X) {μ : ℕ → TightProbMeasure X}
    {μ₁ μ₂ : TightProbMeasure X} (h₁ : ConvergesViaCoupling μ μ₁)
    (h₂ : ConvergesViaCoupling μ μ₂) :
    μ₁ = μ₂ :=
  TightProbMeasure.eq_of_forall_integral_eq hsub fun f ↦
    tendsto_nhds_unique
      (convergesViaCoupling_imp_tendsto_integral h₁ f)
      (convergesViaCoupling_imp_tendsto_integral h₂ f)

/-! ### Sequential topology `τ(⇉)` (lines 625–631) -/

/-- **Section 4 (`τ(⇉)`)**: the sequential topology on `TightProbMeasure X` induced by
`ConvergesViaCoupling`: `U` is open iff whenever `s n ⇉ μ` with `μ ∈ U`, eventually `s n ∈ U`. -/
@[instance_reducible]
def couplingSequentialTopology (X : Type u) [TopologicalSpace X] :
    TopologicalSpace (TightProbMeasure X) where
  IsOpen U :=
    ∀ (s : ℕ → TightProbMeasure X) (μ : TightProbMeasure X),
      μ ∈ U → ConvergesViaCoupling s μ → ∀ᶠ n in atTop, s n ∈ U
  isOpen_univ _ _ _ _ := Filter.Eventually.of_forall fun _ ↦ trivial
  isOpen_inter U V hU hV s μ hμ hconv := (hU s μ hμ.1 hconv).and (hV s μ hμ.2 hconv)
  isOpen_sUnion S hS s μ hμ hconv := by
    obtain ⟨U, hUS, hμU⟩ := hμ
    exact (hS U hUS s μ hμU hconv).mono fun _ hn ↦ ⟨U, hUS, hn⟩

/-- Open-set characterization of `couplingSequentialTopology X`. -/
@[simp]
theorem isOpen_couplingSequentialTopology_iff {X : Type u} [TopologicalSpace X]
    {U : Set (TightProbMeasure X)} :
    @IsOpen (TightProbMeasure X) (couplingSequentialTopology X) U ↔
      ∀ (s : ℕ → TightProbMeasure X) (μ : TightProbMeasure X),
        μ ∈ U → ConvergesViaCoupling s μ → ∀ᶠ n in atTop, s n ∈ U :=
  Iff.rfl

/-- Closed-set characterization of `couplingSequentialTopology X`. -/
theorem isClosed_couplingSequentialTopology_iff {X : Type u} [TopologicalSpace X]
    {F : Set (TightProbMeasure X)} :
    @IsClosed (TightProbMeasure X) (couplingSequentialTopology X) F ↔
      ∀ (s : ℕ → TightProbMeasure X) (μ : TightProbMeasure X),
        (∀ n, s n ∈ F) → ConvergesViaCoupling s μ → μ ∈ F := by
  let _ : TopologicalSpace (TightProbMeasure X) := couplingSequentialTopology X
  rw [← isOpen_compl_iff, isOpen_couplingSequentialTopology_iff]
  constructor
  · intro hopen s μ hsF hconv; by_contra hμF
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hopen s μ hμF hconv)
    exact hN N le_rfl (hsF N)
  · intro hclosed s μ hμF hconv; by_contra hnot
    have hfreq : ∃ᶠ n in atTop, s n ∈ F := by
      simpa only [Filter.not_eventually, Set.mem_compl_iff, not_not] using hnot
    obtain ⟨φ, hφ_mono, hφ_mem⟩ := extraction_of_frequently_atTop hfreq
    exact hμF (hclosed (s ∘ φ) μ hφ_mem (convergesViaCoupling_subseq hφ_mono.tendsto_atTop hconv))

/-- Every sequence converging via coupling converges topologically in
`couplingSequentialTopology X`. -/
theorem convergesViaCoupling_imp_tendsto {X : Type u} [TopologicalSpace X]
    {s : ℕ → TightProbMeasure X} {μ : TightProbMeasure X}
    (hconv : ConvergesViaCoupling s μ) :
    Tendsto s atTop (@nhds (TightProbMeasure X) (couplingSequentialTopology X) μ) := by
  let _ : TopologicalSpace (TightProbMeasure X) := couplingSequentialTopology X
  rw [tendsto_nhds]
  intro U hU hμU
  exact (isOpen_couplingSequentialTopology_iff.mp hU) s μ hμU hconv

/-- `(TightProbMeasure X, couplingSequentialTopology X)` is a `SequentialSpace`. -/
theorem sequentialSpace_couplingSequentialTopology (X : Type u) [TopologicalSpace X] :
    @SequentialSpace (TightProbMeasure X) (couplingSequentialTopology X) := by
  let _ : TopologicalSpace (TightProbMeasure X) := couplingSequentialTopology X
  refine ⟨fun F hF ↦ ?_⟩
  rw [isClosed_couplingSequentialTopology_iff]
  intro s μ hsF hconv
  exact hF hsF (convergesViaCoupling_imp_tendsto hconv)

/-! ### Prohorov metric and submetricity of `τ(⇉)` (lines 626–631) -/

/-- Restriction (trimming) of a `TightProbMeasure X` to the Borel `σ`-algebra `borel τ_d` of a
`τ`-continuous metric `d` on `(X, τ)`. -/
def trimMeasure {X : Type*} [τ : TopologicalSpace X] (d : MetricSpace X)
    (hd_le : τ ≤ d.toUniformSpace.toTopologicalSpace) (μ : TightProbMeasure X) :
    @MeasureTheory.ProbabilityMeasure X (@borel X d.toUniformSpace.toTopologicalSpace) :=
  let m_d : MeasurableSpace X := @borel X d.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace X := borel X
  have hle : m_d ≤ borel X := borel_anti hd_le
  ⟨μ.toMeasure.trim hle, by
    let _ : MeasurableSpace X := m_d
    refine ⟨?_⟩
    rw [MeasureTheory.trim_measurableSet_eq hle MeasurableSet.univ]
    let _ : MeasurableSpace X := borel X; have _ := μ.isProbabilityMeasure
    exact MeasureTheory.measure_univ⟩

/-- Evaluation of `trimMeasure` on `borel τ_d`-measurable sets. -/
@[simp]
theorem trimMeasure_coe_apply {X : Type*} [τ : TopologicalSpace X] (d : MetricSpace X)
    (hd_le : τ ≤ d.toUniformSpace.toTopologicalSpace) (μ : TightProbMeasure X)
    {s : Set X} (hs : @MeasurableSet X (@borel X d.toUniformSpace.toTopologicalSpace) s) :
    (@MeasureTheory.ProbabilityMeasure.toMeasure X
      (@borel X d.toUniformSpace.toTopologicalSpace) (trimMeasure d hd_le μ)) s =
      μ.toMeasure s := by
  unfold trimMeasure
  exact MeasureTheory.trim_measurableSet_eq (borel_anti hd_le) hs

/-- Injectivity of `trimMeasure d hd_le` on `TightProbMeasure X` when `(X, τ)` is submetric. -/
theorem trimMeasure_injective {X : Type*} [τ : TopologicalSpace X] (hsub : IsSubmetricSpace X)
    (d : MetricSpace X) (hd_le : τ ≤ d.toUniformSpace.toTopologicalSpace) :
    Function.Injective (trimMeasure d hd_le) := by
  intro μ ν h
  let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
  have _ : IsFiniteMeasure μ.toMeasure := by have _ := μ.isProbabilityMeasure; infer_instance
  have _ : IsFiniteMeasure ν.toMeasure := by have _ := ν.isProbabilityMeasure; infer_instance
  have hrad_μ := innerRegular_of_isTight hsub μ.toMeasure μ.isTight
  have hrad_ν := innerRegular_of_isTight hsub ν.toMeasure ν.isTight
  have hagree : ∀ K : Set X, IsCompact K → μ.toMeasure K = ν.toMeasure K := by
    intro K hK
    have hK_meas_d := measurableSet_of_isClosed_metric d
      (isClosed_of_isCompact_metric d (isCompact_of_le_metric d hd_le hK))
    rw [← trimMeasure_coe_apply d hd_le μ hK_meas_d,
      ← trimMeasure_coe_apply d hd_le ν hK_meas_d, h]
  ext1
  exact MeasureTheory.Measure.ext fun B hB ↦
    hrad_μ.innerRegular.eq_of_innerRegularWRT_of_forall_eq hrad_ν.innerRegular hagree hB

@[instance_reducible]
private noncomputable def levyProkhorovMetricOnProb {X : Type*} (d : MetricSpace X) :
    MetricSpace (MeasureTheory.LevyProkhorov
      (@MeasureTheory.ProbabilityMeasure X (@borel X d.toUniformSpace.toTopologicalSpace))) := by
  let _ : MetricSpace X := d; let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  exact MeasureTheory.LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure

/-- Explicit Lévy–Prokhorov metric on `TightProbMeasure X` induced by a `τ`-continuous
compatible metric `d`. Kept as an explicit `def` (never a global `instance`) because it depends
on `d`. -/
@[instance_reducible]
def prohorovMetricOfCompatible {X : Type*} [τ : TopologicalSpace X] (hsub : IsSubmetricSpace X)
    (d : MetricSpace X) (hd_le : τ ≤ d.toUniformSpace.toTopologicalSpace) :
    MetricSpace (TightProbMeasure X) :=
  @MetricSpace.induced (TightProbMeasure X)
    (MeasureTheory.LevyProkhorov
      (@MeasureTheory.ProbabilityMeasure X (@borel X d.toUniformSpace.toTopologicalSpace)))
    (fun μ ↦ MeasureTheory.LevyProkhorov.ofMeasure (trimMeasure d hd_le μ))
    (fun _ _ h ↦ trimMeasure_injective hsub d hd_le
      (congrArg MeasureTheory.LevyProkhorov.toMeasure h))
    (levyProkhorovMetricOnProb d)

private lemma levyProkhorov_dist_metric_def {X : Type*} (d : MetricSpace X)
    (p q : @MeasureTheory.ProbabilityMeasure X (@borel X d.toUniformSpace.toTopologicalSpace)) :
    @dist (MeasureTheory.LevyProkhorov
      (@MeasureTheory.ProbabilityMeasure X (@borel X d.toUniformSpace.toTopologicalSpace)))
      (levyProkhorovMetricOnProb d).toPseudoMetricSpace.toDist
      (MeasureTheory.LevyProkhorov.ofMeasure p) (MeasureTheory.LevyProkhorov.ofMeasure q) =
      @MeasureTheory.levyProkhorovDist X (@borel X d.toUniformSpace.toTopologicalSpace)
        d.toPseudoMetricSpace.toPseudoEMetricSpace
        (@MeasureTheory.ProbabilityMeasure.toMeasure X
          (@borel X d.toUniformSpace.toTopologicalSpace) p)
        (@MeasureTheory.ProbabilityMeasure.toMeasure X
          (@borel X d.toUniformSpace.toTopologicalSpace) q) := by
  let _ : MetricSpace X := d; let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  unfold levyProkhorovMetricOnProb
  exact MeasureTheory.LevyProkhorov.dist_probabilityMeasure_def _ _

/-- Distance formula for `prohorovMetricOfCompatible`. -/
theorem prohorovMetricOfCompatible_dist {X : Type*} [τ : TopologicalSpace X]
    (hsub : IsSubmetricSpace X) (d : MetricSpace X)
    (hd_le : τ ≤ d.toUniformSpace.toTopologicalSpace) (μ ν : TightProbMeasure X) :
    @dist (TightProbMeasure X)
      (prohorovMetricOfCompatible hsub d hd_le).toPseudoMetricSpace.toDist μ ν =
      @MeasureTheory.levyProkhorovDist X (@borel X d.toUniformSpace.toTopologicalSpace)
        d.toPseudoMetricSpace.toPseudoEMetricSpace
        (@MeasureTheory.ProbabilityMeasure.toMeasure X
          (@borel X d.toUniformSpace.toTopologicalSpace) (trimMeasure d hd_le μ))
        (@MeasureTheory.ProbabilityMeasure.toMeasure X
          (@borel X d.toUniformSpace.toTopologicalSpace) (trimMeasure d hd_le ν)) := by
  unfold prohorovMetricOfCompatible
  exact levyProkhorov_dist_metric_def d (trimMeasure d hd_le μ) (trimMeasure d hd_le ν)

private lemma levyProkhorovDist_le_of_forall_metric {X : Type*} (d : MetricSpace X)
    (μ ν : @MeasureTheory.ProbabilityMeasure X (@borel X d.toUniformSpace.toTopologicalSpace))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ ε' B, δ < ε' → @MeasurableSet X (@borel X d.toUniformSpace.toTopologicalSpace) B →
      (@MeasureTheory.ProbabilityMeasure.toMeasure X
        (@borel X d.toUniformSpace.toTopologicalSpace) μ) B ≤
        (@MeasureTheory.ProbabilityMeasure.toMeasure X
          (@borel X d.toUniformSpace.toTopologicalSpace) ν)
          (@Metric.thickening X d.toPseudoMetricSpace.toPseudoEMetricSpace ε' B) +
          ENNReal.ofReal ε') :
    @MeasureTheory.levyProkhorovDist X (@borel X d.toUniformSpace.toTopologicalSpace)
      d.toPseudoMetricSpace.toPseudoEMetricSpace
      (@MeasureTheory.ProbabilityMeasure.toMeasure X
        (@borel X d.toUniformSpace.toTopologicalSpace) μ)
      (@MeasureTheory.ProbabilityMeasure.toMeasure X
        (@borel X d.toUniformSpace.toTopologicalSpace) ν) ≤ δ := by
  let _ : MetricSpace X := d; let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  exact MeasureTheory.levyProkhorovDist_le_of_forall_le μ.toMeasure ν.toMeasure hδ h

private lemma measure_le_of_levyProkhorovDist_lt_metric {X : Type*} (d : MetricSpace X)
    (μ ν : @MeasureTheory.ProbabilityMeasure X (@borel X d.toUniformSpace.toTopologicalSpace))
    {ε : ℝ} (hε : 0 < ε)
    (hlt : @MeasureTheory.levyProkhorovDist X (@borel X d.toUniformSpace.toTopologicalSpace)
      d.toPseudoMetricSpace.toPseudoEMetricSpace
      (@MeasureTheory.ProbabilityMeasure.toMeasure X
        (@borel X d.toUniformSpace.toTopologicalSpace) μ)
      (@MeasureTheory.ProbabilityMeasure.toMeasure X
        (@borel X d.toUniformSpace.toTopologicalSpace) ν) < ε)
    {A : Set X} (hA : @MeasurableSet X (@borel X d.toUniformSpace.toTopologicalSpace) A) :
    (@MeasureTheory.ProbabilityMeasure.toMeasure X
      (@borel X d.toUniformSpace.toTopologicalSpace) μ) A ≤
      (@MeasureTheory.ProbabilityMeasure.toMeasure X
        (@borel X d.toUniformSpace.toTopologicalSpace) ν)
        (@Metric.thickening X d.toPseudoMetricSpace.toPseudoEMetricSpace ε A) +
        ENNReal.ofReal ε ∧
    (@MeasureTheory.ProbabilityMeasure.toMeasure X
      (@borel X d.toUniformSpace.toTopologicalSpace) ν) A ≤
      (@MeasureTheory.ProbabilityMeasure.toMeasure X
        (@borel X d.toUniformSpace.toTopologicalSpace) μ)
        (@Metric.thickening X d.toPseudoMetricSpace.toPseudoEMetricSpace ε A) +
        ENNReal.ofReal ε := by
  let _ : MetricSpace X := d; let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have hne_top := MeasureTheory.levyProkhorovEDist_ne_top μ.toMeasure ν.toMeasure
  have hlt_edist :
      MeasureTheory.levyProkhorovEDist μ.toMeasure ν.toMeasure < ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal hne_top]; exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hlt
  have hleft := MeasureTheory.left_measure_le_of_levyProkhorovEDist_lt hlt_edist hA
  have hright := MeasureTheory.right_measure_le_of_levyProkhorovEDist_lt hlt_edist hA
  rw [ENNReal.toReal_ofReal hε.le] at hleft hright
  exact ⟨hleft, hright⟩

private lemma thickening_subset_of_subset_le {X : Type*} (d : MetricSpace X)
    {K B : Set X} {ε ε' : ℝ} (hKB : K ⊆ B) (hε : ε ≤ ε') :
    @Metric.thickening X d.toPseudoMetricSpace.toPseudoEMetricSpace ε K ⊆
      @Metric.thickening X d.toPseudoMetricSpace.toPseudoEMetricSpace ε' B := by
  let _ : MetricSpace X := d
  exact (Metric.thickening_subset_of_subset ε hKB).trans (Metric.thickening_mono hε B)

private lemma mem_thickening_of_dist_lt {X : Type*} (d : MetricSpace X) {ε : ℝ} {B : Set X}
    {x y : X} (hy : y ∈ B) (hdist : @dist X d.toPseudoMetricSpace.toDist x y < ε) :
    x ∈ @Metric.thickening X d.toPseudoMetricSpace.toPseudoEMetricSpace ε B := by
  let _ : MetricSpace X := d; exact Metric.mem_thickening_iff.mpr ⟨y, hy, hdist⟩

private lemma levyProkhorovDist_trim_le_of_isClosed {X : Type*} [τ : TopologicalSpace X]
    (hsub : IsSubmetricSpace X) (d : MetricSpace X)
    (hd_le : τ ≤ d.toUniformSpace.toTopologicalSpace) (μ ν : TightProbMeasure X)
    {ε : ℝ} (hε : 0 < ε)
    (hclosed : ∀ A : Set X, @IsClosed X d.toUniformSpace.toTopologicalSpace A →
      μ.toMeasure A ≤
        ν.toMeasure (@Metric.thickening X d.toPseudoMetricSpace.toPseudoEMetricSpace ε A) +
          ENNReal.ofReal ε) :
    @MeasureTheory.levyProkhorovDist X (@borel X d.toUniformSpace.toTopologicalSpace)
      d.toPseudoMetricSpace.toPseudoEMetricSpace
      (@MeasureTheory.ProbabilityMeasure.toMeasure X
        (@borel X d.toUniformSpace.toTopologicalSpace) (trimMeasure d hd_le μ))
      (@MeasureTheory.ProbabilityMeasure.toMeasure X
        (@borel X d.toUniformSpace.toTopologicalSpace) (trimMeasure d hd_le ν)) ≤ ε := by
  let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
  have _ : IsFiniteMeasure μ.toMeasure := by have _ := μ.isProbabilityMeasure; infer_instance
  have hrad_μ := innerRegular_of_isTight hsub μ.toMeasure μ.isTight
  refine levyProkhorovDist_le_of_forall_metric d (trimMeasure d hd_le μ)
    (trimMeasure d hd_le ν) hε.le fun ε' B hε' hB ↦ ?_
  rw [trimMeasure_coe_apply d hd_le μ hB,
    trimMeasure_coe_apply d hd_le ν (measurableSet_thickening_metric d ε' B)]
  let η : ℝ≥0∞ := ENNReal.ofReal (ε' - ε)
  have hη_pos : 0 < η := ENNReal.ofReal_pos.mpr (sub_pos.mpr hε')
  by_cases hμB : μ.toMeasure B ≤ η
  · exact hμB.trans ((ENNReal.ofReal_le_ofReal (by linarith)).trans le_add_self)
  · push Not at hμB
    have hsub_lt : μ.toMeasure B - η < μ.toMeasure B :=
      ENNReal.sub_lt_self (measure_ne_top μ.toMeasure B)
        (ne_of_gt (lt_trans hη_pos hμB)) hη_pos.ne'
    obtain ⟨K, hKB, hKc_tau, hK_lt⟩ :=
      hrad_μ.innerRegular (borel_anti hd_le B hB) (μ.toMeasure B - η) hsub_lt
    have hK_closed_d := isClosed_of_isCompact_metric d (isCompact_of_le_metric d hd_le hKc_tau)
    have hadd_ofReal : ENNReal.ofReal ε + ENNReal.ofReal (ε' - ε) = ENNReal.ofReal ε' := by
      rw [← ENNReal.ofReal_add hε.le (sub_nonneg.mpr hε'.le), add_sub_cancel]
    calc
      μ.toMeasure B ≤ μ.toMeasure K + η := tsub_le_iff_right.mp hK_lt.le
      _ ≤ (ν.toMeasure (@Metric.thickening X d.toPseudoMetricSpace.toPseudoEMetricSpace ε K) +
          ENNReal.ofReal ε) + η := add_le_add (hclosed K hK_closed_d) le_rfl
      _ = ν.toMeasure (@Metric.thickening X d.toPseudoMetricSpace.toPseudoEMetricSpace ε K) +
          ENNReal.ofReal ε' := by rw [add_assoc, hadd_ofReal]
      _ ≤ ν.toMeasure (@Metric.thickening X d.toPseudoMetricSpace.toPseudoEMetricSpace ε' B) +
          ENNReal.ofReal ε' :=
        add_le_add (measure_mono (thickening_subset_of_subset_le d hKB hε'.le)) le_rfl

/-- **Equation L628**: the Prohorov distance `prohorovMetricOfCompatible` coincides with the
infimum over `ε > 0` satisfying `μ(A) ≤ ν(A^ε) + ε` and `ν(A) ≤ μ(A^ε) + ε` for all
`d`-closed sets `A`. -/
theorem prohorov_dist_eq_sInf_isClosed {X : Type*} [τ : TopologicalSpace X]
    (hsub : IsSubmetricSpace X) (d : MetricSpace X)
    (hd_le : τ ≤ d.toUniformSpace.toTopologicalSpace) (μ ν : TightProbMeasure X) :
    @dist (TightProbMeasure X)
      (prohorovMetricOfCompatible hsub d hd_le).toPseudoMetricSpace.toDist μ ν =
      sInf {ε : ℝ | 0 < ε ∧ ∀ A : Set X,
        @IsClosed X d.toUniformSpace.toTopologicalSpace A →
          μ.toMeasure A ≤
            ν.toMeasure (@Metric.thickening X d.toPseudoMetricSpace.toPseudoEMetricSpace ε A) +
              ENNReal.ofReal ε ∧
          ν.toMeasure A ≤
            μ.toMeasure (@Metric.thickening X d.toPseudoMetricSpace.toPseudoEMetricSpace ε A) +
              ENNReal.ofReal ε} := by
  rw [prohorovMetricOfCompatible_dist]
  let S : Set ℝ := {ε : ℝ | 0 < ε ∧ ∀ A : Set X,
    @IsClosed X d.toUniformSpace.toTopologicalSpace A →
      μ.toMeasure A ≤
        ν.toMeasure (@Metric.thickening X d.toPseudoMetricSpace.toPseudoEMetricSpace ε A) +
          ENNReal.ofReal ε ∧
      ν.toMeasure A ≤
        μ.toMeasure (@Metric.thickening X d.toPseudoMetricSpace.toPseudoEMetricSpace ε A) +
          ENNReal.ofReal ε}
  have hS_ne : S.Nonempty := by
    refine ⟨1, zero_lt_one, fun A _ ↦ ⟨?_, ?_⟩⟩
    · let _ : MeasurableSpace X := borel X; have _ := μ.isProbabilityMeasure
      exact (prob_le_one.trans_eq ENNReal.ofReal_one.symm).trans le_add_self
    · let _ : MeasurableSpace X := borel X; have _ := ν.isProbabilityMeasure
      exact (prob_le_one.trans_eq ENNReal.ofReal_one.symm).trans le_add_self
  have hS_bdd : BddBelow S := ⟨0, fun _ hε ↦ hε.1.le⟩
  let r : ℝ := @MeasureTheory.levyProkhorovDist X (@borel X d.toUniformSpace.toTopologicalSpace)
    d.toPseudoMetricSpace.toPseudoEMetricSpace
    (@MeasureTheory.ProbabilityMeasure.toMeasure X
      (@borel X d.toUniformSpace.toTopologicalSpace) (trimMeasure d hd_le μ))
    (@MeasureTheory.ProbabilityMeasure.toMeasure X
      (@borel X d.toUniformSpace.toTopologicalSpace) (trimMeasure d hd_le ν))
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne fun ε ⟨hε_pos, hε_mem⟩ ↦ ?_
    exact levyProkhorovDist_trim_le_of_isClosed hsub d hd_le μ ν hε_pos fun A hA ↦ (hε_mem A hA).1
  · refine le_of_forall_pos_le_add fun δ hδ ↦ csInf_le hS_bdd ?_
    have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
    have hε_pos : 0 < r + δ := by linarith
    refine ⟨hε_pos, fun A hA ↦ ?_⟩
    have hA_mble := measurableSet_of_isClosed_metric d hA
    have hthick_mble := measurableSet_thickening_metric d (r + δ) A
    obtain ⟨hleft, hright⟩ :=
      measure_le_of_levyProkhorovDist_lt_metric d (trimMeasure d hd_le μ)
        (trimMeasure d hd_le ν) hε_pos (lt_add_of_pos_right r hδ) hA_mble
    rw [trimMeasure_coe_apply d hd_le μ hA_mble,
      trimMeasure_coe_apply d hd_le ν hthick_mble] at hleft
    rw [trimMeasure_coe_apply d hd_le ν hA_mble,
      trimMeasure_coe_apply d hd_le μ hthick_mble] at hright
    exact ⟨hleft, hright⟩

/-- Coupling convergence implies convergence to `0` in any compatible Prohorov metric
`prohorovMetricOfCompatible hsub d hd_le`. -/
theorem tendsto_prohorov_of_convergesViaCoupling {X : Type u} [τ : TopologicalSpace X]
    (hsub : IsSubmetricSpace X) (d : MetricSpace X)
    (hd_le : τ ≤ d.toUniformSpace.toTopologicalSpace)
    {s : ℕ → TightProbMeasure X} {μ : TightProbMeasure X}
    (hconv : ConvergesViaCoupling s μ) :
    Tendsto
      (fun n ↦ @dist (TightProbMeasure X)
        (prohorovMetricOfCompatible hsub d hd_le).toPseudoMetricSpace.toDist (s n) μ)
      atTop (𝓝 0) := by
  have ht2 : T2Space X := hsub.t2Space
  obtain ⟨Ω, mΩ, ℙ, hℙ, Y, Y_inf, hY, hY_inf, hmap, hmap_inf, hconv_ae⟩ :=
    (convergesViaCoupling_iff s μ).mp hconv
  let _ : MeasurableSpace Ω := mΩ; let _ : IsProbabilityMeasure ℙ := hℙ
  rw [Metric.tendsto_atTop]
  intro ε hε
  simp_rw [Real.dist_eq, sub_zero]
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt_eps : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨K, hKc, hK_prob⟩ := hconv_ae.strong_tightness (ε := δ / 2) (by positivity)
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    totallyBounded_of_isCompact_metric d (isCompact_of_le_metric d hd_le hKc)
      (by positivity : 0 < δ / 3)
  let ballTau : X → ℝ → Set X := fun z r ↦ @Metric.ball X d.toPseudoMetricSpace z r
  have hball_meas : ∀ z r, MeasurableSet[borel X] (ballTau z r) := fun z r ↦ by
    let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
    exact (hd_le _ (isOpen_ball_metric d z r)).measurableSet
  let G : ℕ → Set Ω := fun n ↦
    ⋃ z ∈ t, (Y_inf ⁻¹' ballTau z (δ / 3)) ∩ (Y n ⁻¹' ballTau z (2 * δ / 3))
  have hG_meas : ∀ n : ℕ, MeasurableSet (G n) := fun n ↦
    MeasurableSet.biUnion ht_fin.countable fun z _ ↦
      ((hY_inf (hball_meas z (δ / 3))).inter ((hY n) (hball_meas z (2 * δ / 3))))
  have hG_dist : ∀ n : ℕ, ∀ ω ∈ G n,
      @dist X d.toPseudoMetricSpace.toDist (Y n ω) (Y_inf ω) < δ := by
    intro n ω hω
    obtain ⟨z, _, hz_inf, hz_n⟩ := Set.mem_iUnion₂.mp hω
    have h1 : @dist X d.toPseudoMetricSpace.toDist (Y n ω) z < 2 * δ / 3 :=
      (@Metric.mem_ball X d.toPseudoMetricSpace).mp hz_n
    have h2 : @dist X d.toPseudoMetricSpace.toDist z (Y_inf ω) < δ / 3 := by
      rw [@dist_comm X d.toPseudoMetricSpace z (Y_inf ω)]
      exact (@Metric.mem_ball X d.toPseudoMetricSpace).mp hz_inf
    have htri := @dist_triangle X d.toPseudoMetricSpace (Y n ω) z (Y_inf ω)
    linarith
  let F : ℕ → Set Ω := fun m ↦ ⋂ (k : ℕ) (_ : m ≤ k), G k
  have hF_mono : Monotone F := fun m₁ m₂ hm ω hω ↦
    Set.mem_iInter.mpr fun k ↦ Set.mem_iInter.mpr fun hk ↦
      Set.mem_iInter.mp (Set.mem_iInter.mp hω k) (hm.trans hk)
  have hYinf_K_prob : ENNReal.ofReal (1 - δ / 2) < ℙ (Y_inf ⁻¹' K) := by
    have hsub_ev : {ω : Ω | ∀ n : ℕ, Y n ω ∈ K} ⊆
        (Y_inf ⁻¹' K) ∪ {ω : Ω | ¬ Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_inf ω))} := by
      intro ω hω
      by_cases hlim : Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_inf ω))
      · exact Or.inl (hKc.isClosed.mem_of_tendsto hlim (Eventually.of_forall hω))
      · exact Or.inr hlim
    have hnull : ℙ {ω : Ω | ¬ Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_inf ω))} = 0 :=
      ae_iff.mp hconv_ae.ae_tendsto
    exact hK_prob.trans_le
      ((measure_mono hsub_ev).trans ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero])))
  have hsub_union :
      (Y_inf ⁻¹' K) ∩ {ω : Ω | Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_inf ω))} ⊆ ⋃ m : ℕ, F m := by
    intro ω ⟨hωK, hω_lim⟩
    obtain ⟨z, hzt, hz_inf⟩ := Set.mem_iUnion₂.mp (ht_cov hωK)
    have hlim_d : Tendsto (fun n ↦ @dist X d.toPseudoMetricSpace.toDist (Y n ω) (Y_inf ω)) atTop
        (𝓝 (@dist X d.toPseudoMetricSpace.toDist (Y_inf ω) (Y_inf ω))) :=
      (continuous_dist_pt_of_le d hd_le (Y_inf ω)).continuousAt.tendsto.comp hω_lim
    rw [@dist_self X d.toPseudoMetricSpace (Y_inf ω)] at hlim_d
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_d (Iio_mem_nhds (by positivity : 0 < δ / 3)))
    refine Set.mem_iUnion.mpr ⟨N, Set.mem_iInter.mpr fun k ↦ Set.mem_iInter.mpr fun hk ↦ ?_⟩
    refine Set.mem_iUnion₂.mpr ⟨z, hzt, hz_inf, ?_⟩
    have h1 : @dist X d.toPseudoMetricSpace.toDist (Y k ω) (Y_inf ω) < δ / 3 := hN k hk
    have h2 : @dist X d.toPseudoMetricSpace.toDist (Y_inf ω) z < δ / 3 :=
      (@Metric.mem_ball X d.toPseudoMetricSpace).mp hz_inf
    have htri := @dist_triangle X d.toPseudoMetricSpace (Y k ω) (Y_inf ω) z
    exact (@Metric.mem_ball X d.toPseudoMetricSpace).mpr (by linarith)
  have hUnion_gt : ENNReal.ofReal (1 - δ / 2) < ⨆ m : ℕ, ℙ (F m) := by
    rw [← hF_mono.measure_iUnion]
    have hsub_K : Y_inf ⁻¹' K ⊆
        (⋃ m : ℕ, F m) ∪ {ω : Ω | ¬ Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_inf ω))} := by
      intro ω hωK
      by_cases hlim : Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_inf ω))
      · exact Or.inl (hsub_union ⟨hωK, hlim⟩)
      · exact Or.inr hlim
    have hnull : ℙ {ω : Ω | ¬ Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_inf ω))} = 0 :=
      ae_iff.mp hconv_ae.ae_tendsto
    exact hYinf_K_prob.trans_le
      ((measure_mono hsub_K).trans ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero])))
  obtain ⟨N, hN_gt⟩ := lt_iSup_iff.mp hUnion_gt
  refine ⟨N, fun n hn ↦ ?_⟩
  have hGn_gt : ENNReal.ofReal (1 - δ / 2) < ℙ (G n) :=
    hN_gt.trans_le (measure_mono fun ω hω ↦ Set.mem_iInter.mp (Set.mem_iInter.mp hω n) hn)
  have hGn_compl : ℙ (G n)ᶜ ≤ ENNReal.ofReal δ := by
    rw [measure_compl (hG_meas n) (measure_ne_top ℙ _), measure_univ]
    have h1_sub : 1 - ENNReal.ofReal (1 - δ / 2) = ENNReal.ofReal (δ / 2) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith)]
      congr 1; ring
    refine (tsub_le_tsub_left hGn_gt.le 1).trans ?_
    rw [h1_sub]; exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [abs_of_nonneg (@dist_nonneg (TightProbMeasure X)
      (prohorovMetricOfCompatible hsub d hd_le).toPseudoMetricSpace _ _),
    prohorovMetricOfCompatible_dist]
  refine lt_of_le_of_lt ?_ hδ_lt_eps
  refine levyProkhorovDist_le_of_forall_metric d (trimMeasure d hd_le (s n))
    (trimMeasure d hd_le μ) hδ_pos.le fun ε' B hε' hB ↦ ?_
  have hthick_mble_d := measurableSet_thickening_metric d ε' B
  rw [trimMeasure_coe_apply d hd_le (s n) hB,
    trimMeasure_coe_apply d hd_le μ hthick_mble_d, ← hmap n, ← hmap_inf]
  rw [@Measure.map_apply Ω X mΩ (borel X) ℙ (Y n) (hY n) B (borel_anti hd_le B hB),
    @Measure.map_apply Ω X mΩ (borel X) ℙ Y_inf hY_inf
      (@Metric.thickening X d.toPseudoMetricSpace.toPseudoEMetricSpace ε' B)
      (borel_anti hd_le _ hthick_mble_d)]
  have hsub_B : Y n ⁻¹' B ⊆
      (Y_inf ⁻¹' @Metric.thickening X d.toPseudoMetricSpace.toPseudoEMetricSpace ε' B) ∪
        (G n)ᶜ := by
    intro ω hωB
    by_cases hωG : ω ∈ G n
    · refine Or.inl (mem_thickening_of_dist_lt d hωB ?_)
      rw [@dist_comm X d.toPseudoMetricSpace (Y_inf ω) (Y n ω)]
      exact (hG_dist n ω hωG).trans hε'
    · exact Or.inr hωG
  refine (measure_mono hsub_B).trans ((measure_union_le _ _).trans ?_)
  exact add_le_add le_rfl (hGn_compl.trans (ENNReal.ofReal_le_ofReal hε'.le))

private lemma tendsto_of_dist_tendsto_zero_metric {P : Type*} (m : MetricSpace P)
    {s : ℕ → P} {μ : P}
    (h : Tendsto (fun n ↦ @dist P m.toPseudoMetricSpace.toDist (s n) μ) atTop (𝓝 0)) :
    Tendsto s atTop (@nhds P m.toUniformSpace.toTopologicalSpace μ) := by
  let _ : MetricSpace P := m; exact tendsto_iff_dist_tendsto_zero.mpr h

/-- `couplingSequentialTopology X` is finer than the topology of any compatible Prohorov metric
`prohorovMetricOfCompatible hsub d hd_le`. -/
theorem couplingSequentialTopology_le_prohorov {X : Type u} [τ : TopologicalSpace X]
    (hsub : IsSubmetricSpace X) (d : MetricSpace X)
    (hd_le : τ ≤ d.toUniformSpace.toTopologicalSpace) :
    couplingSequentialTopology X ≤
      (prohorovMetricOfCompatible hsub d hd_le).toUniformSpace.toTopologicalSpace := by
  rw [TopologicalSpace.le_def]
  intro U hU
  rw [isOpen_couplingSequentialTopology_iff]
  intro s μ hμU hconv
  have htend := tendsto_of_dist_tendsto_zero_metric (prohorovMetricOfCompatible hsub d hd_le)
    (tendsto_prohorov_of_convergesViaCoupling hsub d hd_le hconv)
  exact htend ((@IsOpen.mem_nhds (TightProbMeasure X)
    (prohorovMetricOfCompatible hsub d hd_le).toUniformSpace.toTopologicalSpace μ U hU hμU))

/-- **Section 4**: if `(X, τ)` is a submetric space, then `(TightProbMeasure X, τ(⇉))` is also a
submetric space. -/
theorem isSubmetricSpace_couplingSequentialTopology {X : Type u} [τ : TopologicalSpace X]
    (hsub : IsSubmetricSpace X) :
    @IsSubmetricSpace (TightProbMeasure X) (couplingSequentialTopology X) := by
  obtain ⟨d, hd_le⟩ := isSubmetricSpace_iff.mp hsub
  exact (@isSubmetricSpace_iff (TightProbMeasure X) (couplingSequentialTopology X)).mpr
    ⟨prohorovMetricOfCompatible hsub d hd_le,
      couplingSequentialTopology_le_prohorov hsub d hd_le⟩

/-- If `(X, τ)` is a submetric space, then `(TightProbMeasure X, τ(⇉))` is Hausdorff
(`T2Space`). -/
theorem t2Space_couplingSequentialTopology {X : Type u} [TopologicalSpace X]
    (hsub : IsSubmetricSpace X) :
    @T2Space (TightProbMeasure X) (couplingSequentialTopology X) :=
  @IsSubmetricSpace.t2Space (TightProbMeasure X) (couplingSequentialTopology X)
    (isSubmetricSpace_couplingSequentialTopology hsub)

/-! ### Kisyński's theorem (Remark `\ref{rem:rec}`) -/

private lemma exists_strictMono_comp_of_unbounded {k : ℕ → ℕ}
    (hunbdd : ∀ M : ℕ, ∃ m : ℕ, M < k m) :
    ∃ α : ℕ → ℕ, StrictMono α ∧ StrictMono (k ∘ α) := by
  have hstep : ∀ _n m₀ : ℕ, ∃ m : ℕ, m₀ < m ∧ k m₀ < k m := by
    intro _ m₀
    let M : ℕ := max m₀ (Finset.sup (Finset.range (m₀ + 1)) k)
    obtain ⟨m, hm⟩ := hunbdd M
    refine ⟨m, ?_, ?_⟩
    · by_contra! hle
      have hle_sup : k m ≤ Finset.sup (Finset.range (m₀ + 1)) k :=
        Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      exact hm.not_ge (hle_sup.trans (le_max_right _ _))
    · have hle_sup : k m₀ ≤ Finset.sup (Finset.range (m₀ + 1)) k :=
        Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self m₀))
      exact (hle_sup.trans (le_max_right _ _)).trans_lt hm
  let α : ℕ → ℕ := Nat.rec 0 fun n prev ↦ (hstep n prev).choose
  exact ⟨α, strictMono_nat_of_lt_succ fun n ↦ (hstep n (α n)).choose_spec.1,
    strictMono_nat_of_lt_succ fun n ↦ (hstep n (α n)).choose_spec.2⟩

/-- **Remark `\ref{rem:rec}`** (Kantorovich–Vulich–Pinsker–Kisyński theorem): in a submetric
space, `s n → μ₀` in `τ(⇉)` if and only if every subsequence of `s` admits a further subsequence
converging via coupling to `μ₀`. -/
theorem tendsto_couplingSequentialTopology_iff {X : Type u} [τ : TopologicalSpace X]
    (hsub : IsSubmetricSpace X) (s : ℕ → TightProbMeasure X) (μ₀ : TightProbMeasure X) :
    Tendsto s atTop (@nhds (TightProbMeasure X) (couplingSequentialTopology X) μ₀) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ConvergesViaCoupling (s ∘ φ ∘ ψ) μ₀ := by
  let _ : TopologicalSpace (TightProbMeasure X) := couplingSequentialTopology X
  have _ : T2Space (TightProbMeasure X) := t2Space_couplingSequentialTopology hsub
  constructor
  · intro htend φ hφ
    let r : ℕ → TightProbMeasure X := s ∘ φ
    have hr_tend : Tendsto r atTop (𝓝 μ₀) := htend.comp hφ.tendsto_atTop
    by_cases hfreq : ∃ᶠ k in atTop, r k = μ₀
    · obtain ⟨ψ, hψ_mono, hψ_eq⟩ := extraction_of_frequently_atTop hfreq
      refine ⟨ψ, hψ_mono, ?_⟩
      rw [show (s ∘ φ ∘ ψ) = fun _ ↦ μ₀ from funext hψ_eq]
      exact convergesViaCoupling_const μ₀
    · rw [Filter.not_frequently, eventually_atTop] at hfreq
      obtain ⟨K₀, hK₀⟩ := hfreq
      let r' : ℕ → TightProbMeasure X := fun k ↦ r (K₀ + k)
      have hr'_ne : ∀ k : ℕ, r' k ≠ μ₀ := fun k ↦ hK₀ (K₀ + k) (Nat.le_add_right K₀ k)
      have hr'_tend : Tendsto r' atTop (𝓝 μ₀) :=
        hr_tend.comp ((tendsto_add_atTop_nat K₀).congr fun k ↦ Nat.add_comm k K₀)
      by_contra hnone
      have hno_any : ∀ (ν : TightProbMeasure X) (ψ : ℕ → ℕ),
          StrictMono ψ → ¬ ConvergesViaCoupling (r' ∘ ψ) ν := by
        intro ν ψ hψ hconv_ν
        have hν_eq : ν = μ₀ := tendsto_nhds_unique
          (convergesViaCoupling_imp_tendsto hconv_ν) (hr'_tend.comp hψ.tendsto_atTop)
        subst hν_eq
        exact hnone ⟨fun n ↦ K₀ + ψ n, fun _ _ hab ↦ Nat.add_lt_add_left (hψ hab) K₀, hconv_ν⟩
      have hclosed : IsClosed (Set.range r') := by
        rw [isClosed_couplingSequentialTopology_iff]
        intro u ν hu hconv_u
        choose k hk using hu
        by_cases hbdd : ∃ M : ℕ, ∀ m : ℕ, k m ≤ M
        · obtain ⟨M, hM⟩ := hbdd
          let kFin : ℕ → Fin (M + 1) := fun m ↦ ⟨k m, Nat.lt_succ_of_le (hM m)⟩
          obtain ⟨y, hy_inf⟩ := Finite.exists_infinite_fiber kFin
          have hy_set_inf : (kFin ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hy_inf
          have hfreq_k : ∃ᶠ m in atTop, k m = y.1 := Filter.frequently_atTop.mpr fun N ↦ by
            obtain ⟨m, hm_mem, hm_gt⟩ := hy_set_inf.exists_gt N
            exact ⟨m, hm_gt.le, congrArg Fin.val hm_mem⟩
          obtain ⟨α, hα_mono, hα_eq⟩ := extraction_of_frequently_atTop hfreq_k
          have hconv_sub := convergesViaCoupling_subseq hα_mono.tendsto_atTop hconv_u
          rw [show u ∘ α = fun _ ↦ r' y.1 from funext fun m ↦ by
            change u (α m) = r' y.1; rw [← hk (α m), hα_eq m]] at hconv_sub
          exact ⟨y.1, (convergesViaCoupling_unique hsub hconv_sub
            (convergesViaCoupling_const (r' y.1))).symm⟩
        · push Not at hbdd
          obtain ⟨α, hα_mono, hκα_mono⟩ := exists_strictMono_comp_of_unbounded hbdd
          have hconv_sub := convergesViaCoupling_subseq hα_mono.tendsto_atTop hconv_u
          rw [show u ∘ α = r' ∘ (k ∘ α) from funext fun m ↦ (hk (α m)).symm] at hconv_sub
          exact False.elim (hno_any ν (k ∘ α) hκα_mono hconv_sub)
      have hμ₀_not : μ₀ ∉ Set.range r' := fun ⟨k, hk⟩ ↦ hr'_ne k hk
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hr'_tend (hclosed.isOpen_compl.mem_nhds hμ₀_not))
      exact hN N le_rfl ⟨N, rfl⟩
  · intro hsubseq
    rw [tendsto_nhds]
    intro U hU hμU
    by_contra hnot
    have hfreq : ∃ᶠ n in atTop, s n ∉ U := Filter.not_eventually.mp hnot
    obtain ⟨φ, hφ_mono, hφ_nmem⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨ψ, -, hconv⟩ := hsubseq φ hφ_mono
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp ((convergesViaCoupling_imp_tendsto hconv) (hU.mem_nhds hμU))
    exact hφ_nmem (ψ N) (hN N le_rfl)

/-- Direct Prohorov compactness in `couplingSequentialTopology X`: every sequence in a uniformly
`τ`-tight family of `TightProbMeasure`s on a submetric space has a subsequence converging via
coupling to a `TightProbMeasure X` (hence converging in `τ(⇉)`). -/
theorem exists_subseq_convergesViaCoupling_of_uniformly_tauTight {X : Type u}
    [TopologicalSpace X] (hsub : IsSubmetricSpace X) (s : ℕ → TightProbMeasure X)
    (htight : @IsTightMeasureSet X (borel X) _ (Set.range fun n ↦ (s n).toMeasure)) :
    ∃ (φ : ℕ → ℕ) (μ_inf : TightProbMeasure X),
      StrictMono φ ∧ ConvergesViaCoupling (s ∘ φ) μ_inf := by
  have ht2 : T2Space X := hsub.t2Space
  let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨φ, Y, Y_inf, hφ, hY, hY_inf, hmap, hconv⟩ :=
    exists_subseq_ae_skorokhod_of_uniformly_tauTight hsub
      (fun n ↦ (s n).toMeasure) (fun n ↦ (s n).isProbabilityMeasure) htight id
  let μ₀ : Measure X := (volume : Measure unitInterval).map Y_inf
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff hY_inf.aemeasurable).mpr inferInstance
  have hμ₀_tight : IsTightMeasureSet {μ₀} := by
    rw [isTightMeasureSet_singleton_iff_ofReal]
    intro ε hε
    obtain ⟨K, hKc, hK_prob⟩ := hconv.strong_tightness hε
    refine ⟨K, hKc, ?_⟩
    rw [Measure.map_apply hY_inf hKc.isClosed.measurableSet.compl]
    have hsub_ev : {ω : unitInterval | ∀ k : ℕ, Y k ω ∈ K} ⊆
        (Y_inf ⁻¹' K) ∪ {ω : unitInterval | ¬ Tendsto (fun k ↦ Y k ω) atTop (𝓝 (Y_inf ω))} := by
      intro ω hω
      by_cases hlim : Tendsto (fun k ↦ Y k ω) atTop (𝓝 (Y_inf ω))
      · exact Or.inl (hKc.isClosed.mem_of_tendsto hlim (Eventually.of_forall hω))
      · exact Or.inr hlim
    have hnull : (volume : Measure unitInterval)
        {ω : unitInterval | ¬ Tendsto (fun k ↦ Y k ω) atTop (𝓝 (Y_inf ω))} = 0 :=
      ae_iff.mp hconv.ae_tendsto
    have hK_le : ENNReal.ofReal (1 - ε) < (volume : Measure unitInterval) (Y_inf ⁻¹' K) :=
      hK_prob.trans_le ((measure_mono hsub_ev).trans
        ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero])))
    change (volume : Measure unitInterval) (Y_inf ⁻¹' K)ᶜ ≤ ENNReal.ofReal ε
    rw [measure_compl (hY_inf hKc.isClosed.measurableSet) (measure_ne_top _ _), measure_univ]
    refine (tsub_le_tsub_left hK_le.le 1).trans ?_
    by_cases hε1 : 1 ≤ ε
    · rw [ENNReal.ofReal_eq_zero.mpr (by linarith), tsub_zero, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hε1
    · push Not at hε1
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith : 0 ≤ 1 - ε)]
      ring_nf; exact le_rfl
  let μ_inf : TightProbMeasure X := TightProbMeasure.ofMeasure μ₀ hμ₀_prob hμ₀_tight
  have hmap_inf : @Measure.map unitInterval X _ (borel X) Y_inf
      (volume : Measure unitInterval) = μ_inf.toMeasure := by
    ext A _; exact (TightProbMeasure.ofMeasure_toMeasure_apply μ₀ hμ₀_prob hμ₀_tight A).symm
  exact ⟨φ, μ_inf, hφ, convergesViaCoupling_of_unitInterval Y Y_inf hY hY_inf hmap hmap_inf hconv⟩

/-! ### Finest topology preserving compact sets (Remark L641–644) -/

private lemma isClosed_compl_of_top {P : Type*} (τ' : TopologicalSpace P) {U : Set P}
    (hU : @IsOpen P τ' U) : @IsClosed P τ' Uᶜ := by
  let _ : TopologicalSpace P := τ'; exact isClosed_compl_iff.mpr hU

private lemma isCompact_inter_right_of_top {P : Type*} (τ' : TopologicalSpace P) {K F : Set P}
    (hK : @IsCompact P τ' K) (hF : @IsClosed P τ' F) : @IsCompact P τ' (K ∩ F) := by
  let _ : TopologicalSpace P := τ'; exact hK.inter_right hF

private lemma isCompact_insert_range_of_top {P : Type*} (τ : TopologicalSpace P)
    {x : ℕ → P} {l : P} (hl : Tendsto x atTop (@nhds P τ l)) :
    @IsCompact P τ (insert l (Set.range x)) := by
  let _ : TopologicalSpace P := τ; exact hl.isCompact_insert_range

private lemma mem_range_of_tendsto_of_isCompact_t2 {P : Type*} (τ : TopologicalSpace P)
    [@T2Space P τ] {x : ℕ → P} {l : P} (hrange : @IsCompact P τ (Set.range x))
    (hl : Tendsto x atTop (@nhds P τ l)) : l ∈ Set.range x := by
  let _ : TopologicalSpace P := τ
  exact hrange.isClosed.mem_of_tendsto hl (Filter.Eventually.of_forall Set.mem_range_self)

/-- Any `T2Space` `SequentialSpace` topology `τ` is finer than any topology `τ'` having the exact
same family of compact sets. -/
theorem le_of_isCompact_iff_of_sequential_t2 {P : Type*} [τ : TopologicalSpace P]
    [@SequentialSpace P τ] [@T2Space P τ] (τ' : TopologicalSpace P)
    (hcomp : ∀ K : Set P, @IsCompact P τ K ↔ @IsCompact P τ' K) :
    τ ≤ τ' := by
  rw [TopologicalSpace.le_def]
  intro U hU
  rw [← @isClosed_compl_iff P τ]
  refine @IsSeqClosed.isClosed P τ _ Uᶜ fun x l hxF hl ↦ ?_
  by_contra hlF
  have hF_closed' := isClosed_compl_of_top τ' hU
  have hK₀_tau' := (hcomp _).mp (isCompact_insert_range_of_top τ hl)
  have hinter_eq : insert l (Set.range x) ∩ Uᶜ = Set.range x := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_range]
    refine ⟨?_, fun ⟨n, hn⟩ ↦ ⟨Or.inr ⟨n, hn⟩, hn ▸ hxF n⟩⟩
    rintro ⟨rfl | hrx, hyF⟩
    · exact False.elim (hlF hyF)
    · exact hrx
  have hrange_tau' : @IsCompact P τ' (Set.range x) := by
    rw [← hinter_eq]; exact isCompact_inter_right_of_top τ' hK₀_tau' hF_closed'
  obtain ⟨n, rfl⟩ := mem_range_of_tendsto_of_isCompact_t2 τ ((hcomp _).mpr hrange_tau') hl
  exact hlF (hxF n)

/-- **Remark L641–644**: on a submetric space `(X, τ)`, `couplingSequentialTopology X` is the
finest topology on `TightProbMeasure X` preserving the family of `τ(⇉)`-compact sets. -/
theorem couplingSequentialTopology_finest_preserving_compacts {X : Type u} [TopologicalSpace X]
    (hsub : IsSubmetricSpace X) (τ' : TopologicalSpace (TightProbMeasure X))
    (hcomp : ∀ K : Set (TightProbMeasure X),
      @IsCompact (TightProbMeasure X) (couplingSequentialTopology X) K ↔
        @IsCompact (TightProbMeasure X) τ' K) :
    couplingSequentialTopology X ≤ τ' := by
  have _ : @SequentialSpace (TightProbMeasure X) (couplingSequentialTopology X) :=
    sequentialSpace_couplingSequentialTopology X
  have _ : @T2Space (TightProbMeasure X) (couplingSequentialTopology X) :=
    t2Space_couplingSequentialTopology hsub
  exact @le_of_isCompact_iff_of_sequential_t2 (TightProbMeasure X)
    (couplingSequentialTopology X) _ _ τ' hcomp

end

end

end Papers.arxiv_2610_35661
