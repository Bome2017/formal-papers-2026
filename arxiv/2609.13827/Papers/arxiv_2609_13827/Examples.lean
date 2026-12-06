module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad ja'afari kalvan, Ehsan Shahoseini,
   "One-Point Metrizable Coarsenings: Gauges and Local Metric Preservation", arXiv:2609.13827,
   https://arxiv.org/abs/2609.13827v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2609_13827.Basic
public import Papers.arxiv_2609_13827.Gauges
public import Papers.arxiv_2609_13827.HausdorffMetric
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Metrizable.Basic
import Papers.arxiv_2609_13827.Preservation
import Papers.arxiv_2609_13827.TracesAndStrictness

/-!
# Bounded Continuous Function Algebras and Non-Archimedean Local Field Examples

This module formalizes the two applications and examples from Section 5 of the source paper:

1. **Bounded continuous functions (`Proposition 5.1`)**: For a strict one-point localized
   metrizable coarsening `σ` of `τ` at `a` represented by a continuous gauge `s ∈ 𝒢_a(τ)`,
   pullback along `id : (X, τ) → (X, σ)` embeds `C_b(X, σ)` isometrically as a proper closed
   unital subalgebra of `C_b(X, τ)` consisting precisely of those `f ∈ C_b(X, τ)` satisfying
   `∀ ε > 0, ∃ η > 0, ∀ x, s x < η → |f x - f a| < ε`. Along a closed-discrete witness
   `D = {x_n : n ∈ ℕ}`, the evaluation functionals satisfy `ev_{x_n} → ev_a` weak-* in
   `C_b(X, σ)^*` with `‖ev_{x_n} - ev_a‖ = 2`, whereas `ev_{x_n}` fails to converge weak-* to
   `ev_a` in `C_b(X, τ)^*`.
2. **Non-Archimedean local fields (`Example 5.2`)**: For a non-Archimedean local field `K` with
   residue cardinality `q`, uniformizer `π`, and normalized ultrametric `d(x, y) = |x - y|`,
   the sequence `x_n = π^{-(n+1)}` with weights `λ_n = q^{-(n+1)}` produces a complete metric
   `p ≤ d` inducing a strict localized metrizable coarsening `σ` of `τ_K` with `x_n → 0` in
   `(K, p)`, local metric agreement away from `0`, Polishness of `(K, σ)`, Borel equality
   `borel σ = borel τ_K`, and `f(x_n) → f(0)` for all `f ∈ C_b(K, σ)`, specialized concretely
   to `ℚ_[ℓ]`.

Note: Group-topology rigidity (`Remark 5.3`) is formalized in
`Papers.arxiv_2609_13827.Preservation`.

## Main declarations

* `Papers.arxiv_2609_13827.bcfCoarseningAlgHom`,
  `Papers.arxiv_2609_13827.bcfCoarseningSubalgebra`: isometric pullback embedding of `C_b(X, σ)`
  into `C_b(X, τ)` as a closed unital subalgebra.
* `Papers.arxiv_2609_13827.mem_range_bcfCoarseningAlgHom_iff`: sublevel oscillation
  characterization of `C_b(X, σ)` inside `C_b(X, τ)`.
* `Papers.arxiv_2609_13827.range_bcfCoarseningAlgHom_ne_univ`: properness of `C_b(X, σ)` in
  `C_b(X, τ)` when `σ` is strict.
* `Papers.arxiv_2609_13827.bcfEval`, `Papers.arxiv_2609_13827.norm_bcfEval_eq_one`,
  `Papers.arxiv_2609_13827.tendsto_bcfEval_weakDual_coarsening`,
  `Papers.arxiv_2609_13827.norm_bcfEval_sub_eq_two`,
  `Papers.arxiv_2609_13827.not_tendsto_bcfEval_weakDual_orig`: weak-* convergence and norm-`2`
  separation of point evaluations.
* `Papers.arxiv_2609_13827.localFieldNorm`, `Papers.arxiv_2609_13827.localFieldMetric`,
  `Papers.arxiv_2609_13827.localFieldCoarseningMetric`,
  `Papers.arxiv_2609_13827.localField_example_main`: strict localized metrizable coarsening
  on a non-Archimedean local field `K` via `x_n = π^{-(n+1)}`.
* `Papers.arxiv_2609_13827.padic_localfield_coarsening_witness`: concrete specialization to
  `ℚ_[ℓ]` with `π = ℓ` and `q = ℓ`.

## Source correspondence

* Proposition 5.1 and Equation (5.1) (Section 5.1):
  `Papers.arxiv_2609_13827.bcfCoarseningAlgHom`,
  `Papers.arxiv_2609_13827.bcfCoarseningAlgHom_isometry`,
  `Papers.arxiv_2609_13827.isClosed_range_bcfCoarseningAlgHom`,
  `Papers.arxiv_2609_13827.mem_range_bcfCoarseningAlgHom_iff`,
  `Papers.arxiv_2609_13827.range_bcfCoarseningAlgHom_ne_univ`,
  `Papers.arxiv_2609_13827.bcfEval`, `Papers.arxiv_2609_13827.norm_bcfEval_eq_one`,
  `Papers.arxiv_2609_13827.tendsto_bcfEval_weakDual_coarsening`,
  `Papers.arxiv_2609_13827.norm_bcfEval_sub_eq_two`,
  `Papers.arxiv_2609_13827.not_tendsto_bcfEval_weakDual_orig`,
  `Papers.arxiv_2609_13827.boundedContinuousFunction_coarsening_summary`.
* Example 5.2 (Section 5.2):
  `Papers.arxiv_2609_13827.localFieldResCard`, `Papers.arxiv_2609_13827.localFieldIntVal`,
  `Papers.arxiv_2609_13827.localFieldNorm`, `Papers.arxiv_2609_13827.localFieldMetric`,
  `Papers.arxiv_2609_13827.localFieldSeq`, `Papers.arxiv_2609_13827.localFieldWeight`,
  `Papers.arxiv_2609_13827.localField_existenceInfFn_apply`,
  `Papers.arxiv_2609_13827.localField_existenceGauge_apply`,
  `Papers.arxiv_2609_13827.localField_existenceMetric_dist_zero`,
  `Papers.arxiv_2609_13827.localField_example_main`,
  `Papers.arxiv_2609_13827.padic_localfield_coarsening_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_13827

open Filter Set Topology TopologicalSpace ValuativeRel
open scoped NNReal

/-! ### Bounded Continuous Functions (`Proposition 5.1`) -/

/-- Pointwise evaluation `f x` of `f : @BoundedContinuousFunction X ℝ ν _` in a specified
topology `ν` on `X`. -/
@[expose, nolint defsWithUnderscore]
def bcfApply {X : Type*} (ν : TopologicalSpace X)
    (f : @BoundedContinuousFunction X ℝ ν _) (x : X) : ℝ :=
  let : TopologicalSpace X := ν
  f x

@[simp]
theorem bcfApply_eq {X : Type*} [ν : TopologicalSpace X]
    (f : BoundedContinuousFunction X ℝ) (x : X) :
    bcfApply ν f x = f x :=
  rfl

private theorem bcf_continuous {X : Type*} (ν : TopologicalSpace X)
    (f : @BoundedContinuousFunction X ℝ ν _) :
    @Continuous X ℝ ν _ (bcfApply ν f) := by
  let : TopologicalSpace X := ν
  exact f.continuous

private theorem bcf_map_bounded {X : Type*} (ν : TopologicalSpace X)
    (f : @BoundedContinuousFunction X ℝ ν _) :
    ∃ C, ∀ x y, dist (bcfApply ν f x) (bcfApply ν f y) ≤ C := by
  let : TopologicalSpace X := ν
  exact f.map_bounded'

private theorem bcf_ext {X : Type*} (ν : TopologicalSpace X)
    {f g : @BoundedContinuousFunction X ℝ ν _}
    (h : ∀ x, bcfApply ν f x = bcfApply ν g x) : f = g := by
  let : TopologicalSpace X := ν
  exact BoundedContinuousFunction.ext h

private theorem norm_bcfConst_one_le {X : Type*} (ν : TopologicalSpace X) :
    @norm (@BoundedContinuousFunction X ℝ ν _) _
      (let : TopologicalSpace X := ν; BoundedContinuousFunction.const X (1 : ℝ)) ≤ 1 := by
  let : TopologicalSpace X := ν
  simpa using (BoundedContinuousFunction.norm_const_le (α := X) (1 : ℝ))

private theorem continuousAt_iff_nhds_real {X : Type*} (ν : TopologicalSpace X)
    (f : X → ℝ) (a : X) :
    @ContinuousAt X ℝ ν _ f a ↔
      ∀ ε > 0, ∀ᶠ x in @nhds X ν a, dist (f x) (f a) < ε := by
  let : TopologicalSpace X := ν
  exact Metric.tendsto_nhds

private theorem continuous_div_dist_aux {X : Type*} (q : MetricSpace X) (a y : X)
    (hpos : ∀ z : X, 0 < @dist X q.toDist z a + @dist X q.toDist z y) :
    @Continuous X ℝ q.toUniformSpace.toTopologicalSpace _
      (fun z ↦ (@dist X q.toDist z a - @dist X q.toDist z y) /
        (@dist X q.toDist z a + @dist X q.toDist z y)) := by
  let : MetricSpace X := q
  exact Continuous.div ((continuous_id.dist continuous_const).sub
      (continuous_id.dist continuous_const))
    ((continuous_id.dist continuous_const).add
      (continuous_id.dist continuous_const))
    fun z ↦ (hpos z).ne'

/-- Pullback unital `ℝ`-algebra homomorphism `C_b(X, σ) →ₐ[ℝ] C_b(X, τ)` induced by the
continuous identity `(X, τ) → (X, σ)` when `σ` is coarser than `τ` (`τ ≤ σ` in Mathlib's
reverse-inclusion order on `TopologicalSpace X`). -/
@[expose, nolint defsWithUnderscore]
def bcfCoarseningAlgHom {X : Type*} {τ σ : TopologicalSpace X} (hσ : τ ≤ σ) :
    (@BoundedContinuousFunction X ℝ σ _) →ₐ[ℝ] (@BoundedContinuousFunction X ℝ τ _) where
  toFun f :=
    let : TopologicalSpace X := τ
    ⟨⟨bcfApply σ f,
      @Continuous.comp X X ℝ τ σ _ (g := bcfApply σ f) (f := id)
        (let : TopologicalSpace X := σ; f.continuous) (continuous_id_of_le hσ)⟩,
      (let : TopologicalSpace X := σ; f.map_bounded')⟩
  map_one' := by
    let : TopologicalSpace X := τ
    exact BoundedContinuousFunction.ext fun _ ↦ rfl
  map_mul' _ _ := by
    let : TopologicalSpace X := τ
    exact BoundedContinuousFunction.ext fun _ ↦ rfl
  map_zero' := by
    let : TopologicalSpace X := τ
    exact BoundedContinuousFunction.ext fun _ ↦ rfl
  map_add' _ _ := by
    let : TopologicalSpace X := τ
    exact BoundedContinuousFunction.ext fun _ ↦ rfl
  commutes' _ := by
    let : TopologicalSpace X := τ
    exact BoundedContinuousFunction.ext fun _ ↦ rfl

/-- Function-level unfolding of `bcfCoarseningAlgHom`. -/
lemma bcfCoarseningAlgHom_def {X : Type*} {τ σ : TopologicalSpace X} (hσ : τ ≤ σ)
    (f : @BoundedContinuousFunction X ℝ σ _) :
    bcfApply τ (bcfCoarseningAlgHom hσ f) = bcfApply σ f :=
  rfl

/-- Pointwise evaluation of `bcfCoarseningAlgHom`. -/
theorem bcfCoarseningAlgHom_apply {X : Type*} {τ σ : TopologicalSpace X} (hσ : τ ≤ σ)
    (f : @BoundedContinuousFunction X ℝ σ _) (x : X) :
    bcfApply τ (bcfCoarseningAlgHom hσ f) x = bcfApply σ f x :=
  rfl

/-- Pointwise coercion evaluation of `bcfCoarseningAlgHom`. -/
@[simp]
theorem bcfCoarseningAlgHom_coe_apply {X : Type*} [τ : TopologicalSpace X]
    {σ : TopologicalSpace X} (hσ : τ ≤ σ)
    (f : @BoundedContinuousFunction X ℝ σ _) (x : X) :
    (bcfCoarseningAlgHom hσ f) x = bcfApply σ f x :=
  rfl

/-- Unital `ℝ`-subalgebra of `@BoundedContinuousFunction X ℝ τ _` consisting of functions
continuous with respect to a coarser topology `σ` (`τ ≤ σ`). -/
@[nolint defsWithUnderscore]
noncomputable def bcfCoarseningSubalgebra {X : Type*} {τ σ : TopologicalSpace X} (hσ : τ ≤ σ) :
    Subalgebra ℝ (@BoundedContinuousFunction X ℝ τ _) :=
  (bcfCoarseningAlgHom hσ).range

/-- Membership characterization for `bcfCoarseningSubalgebra`. -/
theorem mem_bcfCoarseningSubalgebra_iff {X : Type*} {τ σ : TopologicalSpace X} (hσ : τ ≤ σ)
    (f : @BoundedContinuousFunction X ℝ τ _) :
    f ∈ bcfCoarseningSubalgebra hσ ↔ f ∈ Set.range (bcfCoarseningAlgHom hσ) :=
  Iff.rfl

/-- The pullback algebra homomorphism `C_b(X, σ) →ₐ[ℝ] C_b(X, τ)` is an isometry for the
supremum norm. -/
theorem bcfCoarseningAlgHom_isometry {X : Type*} {τ σ : TopologicalSpace X} (hσ : τ ≤ σ) :
    Isometry (bcfCoarseningAlgHom hσ) := by
  refine Isometry.of_dist_eq fun f g ↦ ?_
  rw [@BoundedContinuousFunction.dist_eq X ℝ τ _, @BoundedContinuousFunction.dist_eq X ℝ σ _]
  simp only [← bcfApply_eq, bcfCoarseningAlgHom_apply]

/-- The pullback algebra homomorphism `C_b(X, σ) →ₐ[ℝ] C_b(X, τ)` is injective. -/
theorem bcfCoarseningAlgHom_injective {X : Type*} {τ σ : TopologicalSpace X} (hσ : τ ≤ σ) :
    Function.Injective (bcfCoarseningAlgHom hσ) :=
  (bcfCoarseningAlgHom_isometry hσ).injective

/-- The image of `C_b(X, σ)` in `C_b(X, τ)` is closed in the supremum norm topology. -/
theorem isClosed_range_bcfCoarseningAlgHom {X : Type*} {τ σ : TopologicalSpace X} (hσ : τ ≤ σ) :
    IsClosed (Set.range (bcfCoarseningAlgHom hσ)) :=
  (bcfCoarseningAlgHom_isometry hσ).isClosedEmbedding.isClosed_range

/-- The unital subalgebra `bcfCoarseningSubalgebra hσ` is closed in `C_b(X, τ)`. -/
theorem isClosed_bcfCoarseningSubalgebra {X : Type*} {τ σ : TopologicalSpace X} (hσ : τ ≤ σ) :
    IsClosed (bcfCoarseningSubalgebra hσ : Set (@BoundedContinuousFunction X ℝ τ _)) :=
  isClosed_range_bcfCoarseningAlgHom hσ

/-- Characterization of `C_b(X, σ)` inside `C_b(X, τ)` via sublevel oscillation at `a`
(`Proposition 5.1`): when `s ∈ 𝒢_a(τ)` represents `σ`, a function
`f ∈ C_b(X, τ)` lies in the range of `C_b(X, σ)` if and only if for every `ε > 0` there exists
`η > 0` such that `s x < η → |f x - f a| < ε`. -/
theorem mem_range_bcfCoarseningAlgHom_iff {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a)
    {σ : LocalizedMetrizableCoarsening τ a} (hσ : gaugeTop hd hd1 s = σ.top)
    (f : @BoundedContinuousFunction X ℝ τ _) :
    f ∈ Set.range (bcfCoarseningAlgHom σ.isLocalized.le) ↔
      ∀ ε > 0, ∃ η > 0, ∀ x : X, s x < η → |f x - f a| < ε := by
  constructor
  · rintro ⟨g, rfl⟩ ε hε
    have hcont_a : @ContinuousAt X ℝ σ.top _ (bcfApply σ.top g) a :=
      @Continuous.continuousAt X ℝ σ.top _ (bcfApply σ.top g) a (bcf_continuous σ.top g)
    have hnhds : {x : X | |bcfApply σ.top g x - bcfApply σ.top g a| < ε} ∈ @nhds X σ.top a := by
      have hball : Metric.ball (bcfApply σ.top g a) ε ∈ 𝓝 (bcfApply σ.top g a) :=
        Metric.ball_mem_nhds _ hε
      have hpre : ((bcfApply σ.top g) ⁻¹' Metric.ball (bcfApply σ.top g a) ε) ∈ @nhds X σ.top a :=
        hcont_a hball
      convert hpre using 1
      ext x
      simp [Metric.mem_ball, Real.dist_eq]
    have hnhds' : {x : X | |bcfApply σ.top g x - bcfApply σ.top g a| < ε} ∈
        @nhds X (gaugeTop hd hd1 s) a := hσ.symm ▸ hnhds
    rw [gaugeTop_mem_nhds_self_iff hd hd1 s] at hnhds'
    rcases hnhds' with ⟨η, hη, hsub⟩
    exact ⟨η, hη, fun x hx ↦ hsub hx⟩
  · intro hosc
    have hcont_sigma : @Continuous X ℝ σ.top _ (bcfApply τ f) := by
      rw [@continuous_iff_continuousAt X ℝ σ.top _]
      intro z
      rcases eq_or_ne z a with hza_eq | hza
      · subst hza_eq
        rw [continuousAt_iff_nhds_real σ.top]
        intro ε hε
        rcases hosc ε hε with ⟨η, hη, hsub⟩
        have hnhds : {x : X | s x < η} ∈ @nhds X σ.top z := by
          rw [← hσ, gaugeTop_mem_nhds_self_iff hd hd1 s]
          exact ⟨η, hη, Subset.rfl⟩
        exact Filter.eventually_of_mem hnhds fun x hx ↦ by
          simpa [bcfApply_eq, Real.dist_eq] using hsub x hx
      · have hcont_tau : @ContinuousAt X ℝ τ _ (bcfApply τ f) z :=
          @Continuous.continuousAt X ℝ τ _ (bcfApply τ f) z (bcf_continuous τ f)
        change Tendsto (bcfApply τ f) (@nhds X σ.top z) (𝓝 (bcfApply τ f z))
        rw [σ.isLocalized.nhds_eq_of_ne hza]
        exact hcont_tau
    refine ⟨(let : TopologicalSpace X := σ.top;
      ⟨⟨bcfApply τ f, hcont_sigma⟩, bcf_map_bounded τ f⟩), ?_⟩
    exact bcf_ext τ fun _ ↦ rfl

/-- Given a sequence `(x_n)` in `X \ {a}` with `τ`-closed range converging to `a` in `σ`, the
separation function `r(z) = d(z, a) / (d(z, a) + d(z, range x))` lies in `C_b(X, τ)` with
`r(a) = 0` and `r(x_n) = 1`, hence outside the range of `C_b(X, σ)`. -/
theorem exists_bcf_notMem_range_of_tendsto {X : Type*} [τ : TopologicalSpace X]
    [MetrizableSpace X] {a : X} (σ : LocalizedMetrizableCoarsening τ a) {x : ℕ → X}
    (hx_ne : ∀ n, x n ≠ a) (hx_closed : IsClosed[τ] (Set.range x))
    (hx_tendsto : Tendsto x atTop (@nhds X σ.top a)) :
    ∃ r : @BoundedContinuousFunction X ℝ τ _,
      r a = 0 ∧ (∀ n, r (x n) = 1) ∧ r ∉ Set.range (bcfCoarseningAlgHom σ.isLocalized.le) := by
  let d : MetricSpace X := metrizableSpaceMetric X
  let : MetricSpace X := d
  have hne : (Set.range x).Nonempty := ⟨x 0, 0, rfl⟩
  have hdenom_pos : ∀ z : X, 0 < dist z a + Metric.infDist z (Set.range x) := by
    intro z
    rcases eq_or_ne z a with hza_eq | hza
    · subst hza_eq
      have ha_not : z ∉ Set.range x := by
        rintro ⟨n, hn⟩
        exact hx_ne n hn
      have hx_closed_d : IsClosed[d.toUniformSpace.toTopologicalSpace] (Set.range x) := by
        convert hx_closed
      have ha_not_cl : z ∉ closure[d.toUniformSpace.toTopologicalSpace] (Set.range x) := by
        rwa [hx_closed_d.closure_eq]
      have hinf_pos : 0 < Metric.infDist z (Set.range x) :=
        (@Metric.infDist_pos_iff_notMem_closure X d.toPseudoMetricSpace (Set.range x) z hne).mp
          ha_not_cl
      linarith [dist_nonneg (x := z) (y := z)]
    · linarith [dist_pos.mpr hza, Metric.infDist_nonneg (x := z) (s := Set.range x)]
  let rFun : X → ℝ := fun z ↦ dist z a / (dist z a + Metric.infDist z (Set.range x))
  have hr_cont : Continuous rFun := by
    refine Continuous.div (continuous_id.dist continuous_const)
      ((continuous_id.dist continuous_const).add (Metric.continuous_infDist_pt (Set.range x)))
      fun z ↦ (hdenom_pos z).ne'
  have hr_bound : ∀ z : X, ‖rFun z‖ ≤ 1 := by
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg dist_nonneg (hdenom_pos z).le)]
    exact div_le_one_of_le₀ (le_add_of_nonneg_right Metric.infDist_nonneg) (hdenom_pos z).le
  let r : @BoundedContinuousFunction X ℝ τ _ :=
    BoundedContinuousFunction.ofNormedAddCommGroup rFun hr_cont 1 hr_bound
  have hra : r a = 0 := by
    simp [r, rFun]
  have hrx : ∀ n, r (x n) = 1 := by
    intro n
    have hinf : Metric.infDist (x n) (Set.range x) = 0 :=
      Metric.infDist_zero_of_mem ⟨n, rfl⟩
    have hda : dist (x n) a ≠ 0 := dist_ne_zero.mpr (hx_ne n)
    simp [r, rFun, hinf, hda]
  refine ⟨r, hra, hrx, ?_⟩
  rintro ⟨g, hg⟩
  have hcont_g : Tendsto (bcfApply σ.top g) (@nhds X σ.top a) (𝓝 (bcfApply σ.top g a)) :=
    @Continuous.continuousAt X ℝ σ.top _ (bcfApply σ.top g) a (bcf_continuous σ.top g)
  have hlim : Tendsto (fun n ↦ bcfApply σ.top g (x n)) atTop (𝓝 (bcfApply σ.top g a)) :=
    hcont_g.comp hx_tendsto
  have hlim_r : Tendsto (fun n ↦ r (x n)) atTop (𝓝 (r a)) := by
    have heq : ∀ z, r z = bcfApply σ.top g z := fun z ↦ by
      change bcfApply τ r z = bcfApply σ.top g z
      rw [← hg, bcfCoarseningAlgHom_apply]
    simpa only [heq] using hlim
  simp only [hrx, hra] at hlim_r
  have hconst1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hconst1 hlim_r)

/-- When `σ` is a strict localized metrizable coarsening of `τ` at `a`, `C_b(X, σ)` is a proper
subalgebra of `C_b(X, τ)` (`Proposition 5.1`). -/
theorem range_bcfCoarseningAlgHom_ne_univ {X : Type*} [τ : TopologicalSpace X]
    [MetrizableSpace X] {a : X} (σ : LocalizedMetrizableCoarsening τ a)
    (hstrict : IsStrictLocalizedMetrizableCoarsening τ a σ.top) :
    Set.range (bcfCoarseningAlgHom σ.isLocalized.le) ≠ Set.univ := by
  obtain ⟨x, -, hx_ne, hx_closed, -, hx_tendsto⟩ :=
    (isStrictLocalizedMetrizableCoarsening_iff_exists_seq_tendsto σ).mp hstrict
  obtain ⟨r, -, -, hr_notMem⟩ :=
    exists_bcf_notMem_range_of_tendsto σ hx_ne hx_closed hx_tendsto
  intro huniv
  have hmem : r ∈ Set.range (bcfCoarseningAlgHom σ.isLocalized.le) := by
    rw [huniv]
    trivial
  exact hr_notMem hmem

/-- Continuous linear point-evaluation functional `ev_y(f) = f(y)` in `StrongDual ℝ C_b(X, ν)`. -/
@[expose, nolint defsWithUnderscore]
def bcfEval {X : Type*} {ν : TopologicalSpace X} (y : X) :
    StrongDual ℝ (@BoundedContinuousFunction X ℝ ν _) :=
  let : TopologicalSpace X := ν
  BoundedContinuousFunction.evalCLM ℝ y

/-- Function-level unfolding of `bcfEval`. -/
lemma bcfEval_def {X : Type*} {ν : TopologicalSpace X} (y : X) :
    (bcfEval (ν := ν) y : @BoundedContinuousFunction X ℝ ν _ → ℝ) = fun f ↦ bcfApply ν f y :=
  rfl

/-- Pointwise evaluation of `bcfEval`. -/
@[simp, grind =]
theorem bcfEval_apply {X : Type*} {ν : TopologicalSpace X} (y : X)
    (f : @BoundedContinuousFunction X ℝ ν _) :
    bcfEval (ν := ν) y f = bcfApply ν f y :=
  rfl

/-- Every point-evaluation functional on `C_b(X, ν)` has operator norm at most `1`. -/
theorem norm_bcfEval_le_one {X : Type*} {ν : TopologicalSpace X} (y : X) :
    ‖bcfEval (ν := ν) y‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, bcfEval_apply]
  let : TopologicalSpace X := ν
  exact BoundedContinuousFunction.norm_coe_le_norm f y

/-- Every point-evaluation functional on `C_b(X, ν)` has operator norm equal to `1`. -/
theorem norm_bcfEval_eq_one {X : Type*} {ν : TopologicalSpace X} (y : X) :
    ‖bcfEval (ν := ν) y‖ = 1 := by
  refine le_antisymm (norm_bcfEval_le_one y) ?_
  let oneFn : @BoundedContinuousFunction X ℝ ν _ :=
    let : TopologicalSpace X := ν
    BoundedContinuousFunction.const X (1 : ℝ)
  have hone_norm : ‖oneFn‖ ≤ 1 := norm_bcfConst_one_le ν
  have h1 : ‖bcfEval (ν := ν) y oneFn‖ ≤ ‖bcfEval (ν := ν) y‖ * ‖oneFn‖ :=
    (bcfEval (ν := ν) y).le_opNorm oneFn
  have heval : bcfEval (ν := ν) y oneFn = (1 : ℝ) := rfl
  rw [heval, Real.norm_eq_abs, abs_one] at h1
  nlinarith [norm_nonneg (bcfEval (ν := ν) y)]

/-- Along any sequence `x_n → a` in `σ`, the point evaluations `ev_{x_n}` converge weak-* to
`ev_a` in `WeakDual ℝ C_b(X, σ)` (`Proposition 5.1`). -/
theorem tendsto_bcfEval_weakDual_coarsening {X : Type*} {τ : TopologicalSpace X} {a : X}
    (σ : LocalizedMetrizableCoarsening τ a) {x : ℕ → X}
    (hx_tendsto : Tendsto x atTop (@nhds X σ.top a)) :
    Tendsto (fun n ↦ StrongDual.toWeakDual (bcfEval (ν := σ.top) (x n))) atTop
      (𝓝 (StrongDual.toWeakDual (bcfEval (ν := σ.top) a))) := by
  let : TopologicalSpace X := σ.top
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
  intro f
  have hcont_f : Tendsto (bcfApply σ.top f) (@nhds X σ.top a) (𝓝 (bcfApply σ.top f a)) :=
    @Continuous.continuousAt X ℝ σ.top _ (bcfApply σ.top f) a (bcf_continuous σ.top f)
  exact hcont_f.comp hx_tendsto

/-- For every `y ≠ a`, the difference of point evaluations `ev_y - ev_a` in `StrongDual ℝ C_b(X, σ)`
has operator norm equal to `2` (`Proposition 5.1`). -/
theorem norm_bcfEval_sub_eq_two {X : Type*} {τ : TopologicalSpace X} {a : X}
    (σ : LocalizedMetrizableCoarsening τ a) {y : X} (hy : y ≠ a) :
    ‖bcfEval (ν := σ.top) y - bcfEval (ν := σ.top) a‖ = 2 := by
  refine le_antisymm ?_ ?_
  · calc
      ‖bcfEval (ν := σ.top) y - bcfEval (ν := σ.top) a‖ ≤
          ‖bcfEval (ν := σ.top) y‖ + ‖bcfEval (ν := σ.top) a‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_bcfEval_le_one y) (norm_bcfEval_le_one a)
      _ = 2 := by norm_num
  · have hmet : @MetrizableSpace X σ.top := σ.metrizableSpace
    let q : MetricSpace X := @metrizableSpaceMetric X σ.top hmet
    have hdenom_pos : ∀ z : X, 0 < @dist X q.toDist z a + @dist X q.toDist z y := by
      intro z
      rcases eq_or_ne z a with hza_eq | hza
      · subst hza_eq
        linarith [@dist_nonneg X q.toPseudoMetricSpace z z,
          (@dist_pos X q z y).mpr hy.symm]
      · linarith [(@dist_pos X q z a).mpr hza,
          @dist_nonneg X q.toPseudoMetricSpace z y]
    let uFun : X → ℝ := fun z ↦
      (@dist X q.toDist z a - @dist X q.toDist z y) /
        (@dist X q.toDist z a + @dist X q.toDist z y)
    have hu_cont : @Continuous X ℝ σ.top _ uFun :=
      continuous_div_dist_aux q a y hdenom_pos
    have hu_bound : ∀ z : X, ‖uFun z‖ ≤ 1 := by
      intro z
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hdenom_pos z)]
      refine div_le_one_of_le₀ ?_ (hdenom_pos z).le
      rw [abs_sub_le_iff]
      constructor <;>
        linarith [@dist_nonneg X q.toPseudoMetricSpace z a,
          @dist_nonneg X q.toPseudoMetricSpace z y]
    let u : @BoundedContinuousFunction X ℝ σ.top _ :=
      @BoundedContinuousFunction.ofNormedAddCommGroup X ℝ σ.top _ uFun hu_cont 1 hu_bound
    have hu_norm : ‖u‖ ≤ 1 := by
      simpa [u] using @BoundedContinuousFunction.norm_ofNormedAddCommGroup_le X ℝ σ.top _
        uFun hu_cont 1 zero_le_one hu_bound
    have huy : bcfApply σ.top u y = 1 := by
      have hya : @dist X q.toDist y a ≠ 0 := (@dist_ne_zero X q y a).mpr hy
      simp [u, bcfApply, uFun, hya]
    have hua : bcfApply σ.top u a = -1 := by
      have hay : @dist X q.toDist a y ≠ 0 := (@dist_ne_zero X q a y).mpr hy.symm
      simp [u, bcfApply, uFun, hay]
    have hop : ‖(bcfEval (ν := σ.top) y - bcfEval (ν := σ.top) a) u‖ ≤
        ‖bcfEval (ν := σ.top) y - bcfEval (ν := σ.top) a‖ * ‖u‖ :=
      (bcfEval (ν := σ.top) y - bcfEval (ν := σ.top) a).le_opNorm u
    have heval : (bcfEval (ν := σ.top) y - bcfEval (ν := σ.top) a) u = 2 := by
      simp only [sub_apply, bcfEval_apply, huy, hua]
      norm_num
    rw [heval, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hop
    nlinarith [norm_nonneg (bcfEval (ν := σ.top) y - bcfEval (ν := σ.top) a)]

/-- Along any sequence `(x_n)` in `X \ {a}` with `τ`-closed range converging to `a` in `σ`, the
point evaluations `ev_{x_n}` do not converge weak-* to `ev_a` in `WeakDual ℝ C_b(X, τ)`
(`Proposition 5.1`). -/
theorem not_tendsto_bcfEval_weakDual_orig {X : Type*} [τ : TopologicalSpace X]
    [MetrizableSpace X] {a : X} (σ : LocalizedMetrizableCoarsening τ a) {x : ℕ → X}
    (hx_ne : ∀ n, x n ≠ a) (hx_closed : IsClosed[τ] (Set.range x))
    (hx_tendsto : Tendsto x atTop (@nhds X σ.top a)) :
    ¬ Tendsto (fun n ↦ StrongDual.toWeakDual (bcfEval (ν := τ) (x n))) atTop
        (𝓝 (StrongDual.toWeakDual (bcfEval (ν := τ) a))) := by
  obtain ⟨r, hra, hrx, -⟩ :=
    exists_bcf_notMem_range_of_tendsto σ hx_ne hx_closed hx_tendsto
  intro hconv
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing] at hconv
  have hlim : Tendsto (fun n ↦ r (x n)) atTop (𝓝 (r a)) := hconv r
  simp only [hrx, hra] at hlim
  have hconst1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hconst1 hlim)

/-- Bundled statement of `Proposition 5.1`. -/
theorem boundedContinuousFunction_coarsening_summary {X : Type*} [τ : TopologicalSpace X]
    [MetrizableSpace X] {a : X} {d : MetricSpace X}
    (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a)
    {σ : LocalizedMetrizableCoarsening τ a} (hσ : gaugeTop hd hd1 s = σ.top)
    (hstrict : IsStrictLocalizedMetrizableCoarsening τ a σ.top) :
    Isometry (bcfCoarseningAlgHom σ.isLocalized.le) ∧
      IsClosed (Set.range (bcfCoarseningAlgHom σ.isLocalized.le)) ∧
      Set.range (bcfCoarseningAlgHom σ.isLocalized.le) ≠ Set.univ ∧
      (∀ f : @BoundedContinuousFunction X ℝ τ _,
        f ∈ Set.range (bcfCoarseningAlgHom σ.isLocalized.le) ↔
          ∀ ε > 0, ∃ η > 0, ∀ x : X, s x < η → |f x - f a| < ε) ∧
      ∃ x : ℕ → X, Function.Injective x ∧ (∀ n, x n ≠ a) ∧
        IsClosed[τ] (Set.range x) ∧ @DiscreteTopology (Set.range x) (τ.induced (↑)) ∧
        Tendsto (fun n ↦ StrongDual.toWeakDual (bcfEval (ν := σ.top) (x n))) atTop
          (𝓝 (StrongDual.toWeakDual (bcfEval (ν := σ.top) a))) ∧
        (∀ n, ‖bcfEval (ν := σ.top) (x n) - bcfEval (ν := σ.top) a‖ = 2) ∧
        ¬ Tendsto (fun n ↦ StrongDual.toWeakDual (bcfEval (ν := τ) (x n))) atTop
            (𝓝 (StrongDual.toWeakDual (bcfEval (ν := τ) a))) := by
  obtain ⟨x, hx_inj, hx_ne, hx_closed, hx_disc, hx_tendsto⟩ :=
    (isStrictLocalizedMetrizableCoarsening_iff_exists_seq_tendsto σ).mp hstrict
  refine ⟨bcfCoarseningAlgHom_isometry σ.isLocalized.le,
    isClosed_range_bcfCoarseningAlgHom σ.isLocalized.le,
    range_bcfCoarseningAlgHom_ne_univ σ hstrict,
    mem_range_bcfCoarseningAlgHom_iff hd hd1 s hσ,
    x, hx_inj, hx_ne, hx_closed, hx_disc,
    tendsto_bcfEval_weakDual_coarsening σ hx_tendsto,
    fun n ↦ norm_bcfEval_sub_eq_two σ (hx_ne n),
    not_tendsto_bcfEval_weakDual_orig σ hx_ne hx_closed hx_tendsto⟩

/-! ### Non-Archimedean Local Field (`Example 5.2`) -/

/-- Residue field cardinality `q = #𝓀[K]` of a non-Archimedean local field `K`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def localFieldResCard (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : ℕ :=
  Nat.card 𝓀[K]

/-- Unfolding of `localFieldResCard`. -/
lemma localFieldResCard_def (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    localFieldResCard K = Nat.card 𝓀[K] :=
  rfl

/-- The residue field cardinality `q = #𝓀[K]` of a non-Archimedean local field satisfies `1 < q`. -/
theorem one_lt_localFieldResCard (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    1 < localFieldResCard K := by
  change 1 < Nat.card 𝓀[K]
  exact Finite.one_lt_card

/-- Over `ℝ`, the residue field cardinality satisfies `(1 : ℝ) < (localFieldResCard K : ℝ)`. -/
theorem one_lt_localFieldResCard_real (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    (1 : ℝ) < (localFieldResCard K : ℝ) := by
  exact_mod_cast one_lt_localFieldResCard K

/-- Normalized integer-valued discrete valuation `v : K → ℤ` (with `v(0) = 0` and `v(π) = 1` for
any uniformizer `π`). -/
@[nolint defsWithUnderscore]
noncomputable def localFieldIntVal {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : K) : ℤ :=
  let := Classical.decEq K
  if hx : x = 0 then 0 else (TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd

@[simp]
theorem localFieldIntVal_zero {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    localFieldIntVal (0 : K) = 0 := by
  classical
  exact dite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

@[simp]
theorem localFieldIntVal_coe {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : Kˣ) :
    localFieldIntVal (x : K) = (TauCeti.normalizedValuation K x).toAdd := by
  classical
  simp [localFieldIntVal]

/-- On `Kˣ`, `localFieldIntVal` agrees with `-WithZero.log` composed with
`IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K`. -/
theorem localFieldIntVal_eq_neg_log {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : Kˣ) :
    localFieldIntVal (x : K) =
      -WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
        (ValuativeRel.valuation K (x : K))) := by
  rw [localFieldIntVal_coe, TauCeti.toAdd_normalizedValuation_eq_neg_log]

/-- A uniformizer `ϖ : Kˣ` satisfies `localFieldIntVal (ϖ : K) = 1`. -/
theorem localFieldIntVal_uniformizer {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ϖ : Kˣ)
    (hϖ : TauCeti.IsUniformizer (K := K) ϖ) :
    localFieldIntVal (ϖ : K) = 1 := by
  rw [localFieldIntVal_coe, (TauCeti.isUniformizer_def ϖ).mp hϖ, toAdd_ofAdd]

/-- For a uniformizer `ϖ : Kˣ` and `k : ℤ`, `localFieldIntVal ((ϖ : K) ^ k) = k`. -/
theorem localFieldIntVal_zpow_uniformizer {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ϖ : Kˣ)
    (hϖ : TauCeti.IsUniformizer (K := K) ϖ) (k : ℤ) :
    localFieldIntVal ((ϖ : K) ^ k) = k := by
  have hcoe : ((ϖ : K) ^ k) = ((ϖ ^ k : Kˣ) : K) := by simp
  rw [hcoe, localFieldIntVal_coe,
    TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one ((TauCeti.isUniformizer_def ϖ).mp hϖ) k,
    toAdd_ofAdd]

/-- Normalized non-Archimedean absolute value `|x| = q^{-v(x)}` (`|0| = 0`) on a non-Archimedean
local field `K`. -/
@[nolint defsWithUnderscore]
noncomputable def localFieldNorm {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : K) : ℝ :=
  let := Classical.decEq K
  if x = 0 then 0 else (localFieldResCard K : ℝ) ^ (-localFieldIntVal x)

@[simp]
theorem localFieldNorm_zero {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    localFieldNorm (0 : K) = 0 := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

theorem localFieldNorm_of_ne_zero {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {x : K} (hx : x ≠ 0) :
    localFieldNorm x = (localFieldResCard K : ℝ) ^ (-localFieldIntVal x) := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)

/-- `localFieldNorm x` coincides with the real coercion of `TauCeti.normalizedAbsoluteValue K x`. -/
theorem localFieldNorm_eq_normalizedAbsoluteValue {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : K) :
    localFieldNorm x = (TauCeti.normalizedAbsoluteValue K x : ℝ) := by
  classical
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [localFieldNorm_of_ne_zero hx,
      TauCeti.normalizedAbsoluteValue_apply_ne_zero x hx]
    simp [localFieldIntVal, hx, localFieldResCard]

theorem localFieldNorm_nonneg {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : K) :
    0 ≤ localFieldNorm x := by
  rw [localFieldNorm_eq_normalizedAbsoluteValue]
  exact_mod_cast (TauCeti.normalizedAbsoluteValue K x).coe_nonneg

@[simp]
theorem localFieldNorm_eq_zero {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : K) :
    localFieldNorm x = 0 ↔ x = 0 := by
  rw [localFieldNorm_eq_normalizedAbsoluteValue]
  exact ⟨fun h ↦ (AbsoluteValue.eq_zero _).mp (by exact_mod_cast h), fun h ↦ by simp [h]⟩

@[simp]
theorem localFieldNorm_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    localFieldNorm (1 : K) = 1 := by
  rw [localFieldNorm_eq_normalizedAbsoluteValue, map_one]
  exact_mod_cast rfl

theorem localFieldNorm_mul {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x y : K) :
    localFieldNorm (x * y) = localFieldNorm x * localFieldNorm y := by
  rw [localFieldNorm_eq_normalizedAbsoluteValue, map_mul,
    localFieldNorm_eq_normalizedAbsoluteValue, localFieldNorm_eq_normalizedAbsoluteValue]
  exact_mod_cast rfl

@[simp]
theorem localFieldNorm_neg {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : K) :
    localFieldNorm (-x) = localFieldNorm x := by
  have hsq : localFieldNorm (-1 : K) * localFieldNorm (-1 : K) = 1 := by
    rw [← localFieldNorm_mul, neg_one_mul, neg_neg, localFieldNorm_one]
  have hneg1 : localFieldNorm (-1 : K) = 1 := by
    nlinarith [localFieldNorm_nonneg (-1 : K)]
  rw [← neg_one_mul, localFieldNorm_mul, hneg1, one_mul]

theorem localFieldNorm_zpow {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : K) (k : ℤ) :
    localFieldNorm (x ^ k) = localFieldNorm x ^ k := by
  rw [localFieldNorm_eq_normalizedAbsoluteValue, map_zpow₀,
    localFieldNorm_eq_normalizedAbsoluteValue]
  exact_mod_cast rfl

/-- Ultrametric inequality `|x + y| ≤ max |x| |y|` for `localFieldNorm`. -/
theorem localFieldNorm_add_le_max {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x y : K) :
    localFieldNorm (x + y) ≤ max (localFieldNorm x) (localFieldNorm y) := by
  simp only [localFieldNorm_eq_normalizedAbsoluteValue]
  exact_mod_cast TauCeti.isNonarchimedean_normalizedAbsoluteValue x y

/-- Triangle inequality `|x + y| ≤ |x| + |y|` for `localFieldNorm`. -/
theorem localFieldNorm_add_le {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x y : K) :
    localFieldNorm (x + y) ≤ localFieldNorm x + localFieldNorm y :=
  (localFieldNorm_add_le_max x y).trans
    (max_le (le_add_of_nonneg_right (localFieldNorm_nonneg y))
      (le_add_of_nonneg_left (localFieldNorm_nonneg x)))

/-- Ultrametric isosceles principle: if `|y| < |x|`, then `|x - y| = |x|`. -/
theorem localFieldNorm_sub_eq_left {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {x y : K}
    (hlt : localFieldNorm y < localFieldNorm x) :
    localFieldNorm (x - y) = localFieldNorm x := by
  refine le_antisymm ?_ ?_
  · rw [sub_eq_add_neg]
    calc
      localFieldNorm (x + -y) ≤ max (localFieldNorm x) (localFieldNorm (-y)) :=
        localFieldNorm_add_le_max x (-y)
      _ = max (localFieldNorm x) (localFieldNorm y) := by rw [localFieldNorm_neg]
      _ = localFieldNorm x := max_eq_left hlt.le
  · have hx_eq : x = (x - y) + y := by ring
    have hle : localFieldNorm x ≤ max (localFieldNorm (x - y)) (localFieldNorm y) := by
      conv_lhs => rw [hx_eq]
      exact localFieldNorm_add_le_max (x - y) y
    rcases le_max_iff.mp hle with h1 | h2
    · exact h1
    · exact False.elim (not_lt_of_ge h2 hlt)

/-- For a uniformizer `ϖ : Kˣ` and `k : ℤ`, `|ϖ ^ k| = q ^ (-k)`. -/
theorem localFieldNorm_zpow_uniformizer {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ϖ : Kˣ)
    (hϖ : TauCeti.IsUniformizer (K := K) ϖ) (k : ℤ) :
    localFieldNorm ((ϖ : K) ^ k) = (localFieldResCard K : ℝ) ^ (-k) := by
  have hne : ((ϖ : K) ^ k) ≠ 0 := zpow_ne_zero k ϖ.ne_zero
  rw [localFieldNorm_of_ne_zero hne, localFieldIntVal_zpow_uniformizer ϖ hϖ k]

/-- Complete ultrametric `d(x, y) = |x - y|` on a non-Archimedean local field `K`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
noncomputable def localFieldMetric (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : MetricSpace K where
  dist x y := localFieldNorm (x - y)
  dist_self x := by simp
  dist_comm x y := by rw [← neg_sub y x, localFieldNorm_neg]
  dist_triangle x y z := by
    have hsub : x - z = (x - y) + (y - z) := by ring
    rw [hsub]
    exact localFieldNorm_add_le (x - y) (y - z)
  eq_of_dist_eq_zero {x y} h := sub_eq_zero.mp ((localFieldNorm_eq_zero (x - y)).mp h)
  edist_dist x y := by rw [ENNReal.ofReal_eq_coe_nnreal (localFieldNorm_nonneg (x - y))]

/-- Distance formula for `localFieldMetric`. -/
theorem localFieldMetric_dist_eq {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x y : K) :
    @dist K (localFieldMetric K).toDist x y = localFieldNorm (x - y) :=
  rfl

/-- `localFieldMetric` induces the given non-Archimedean local field topology on `K`. -/
theorem localFieldMetric_top_eq (K : Type*) [Field K] [ValuativeRel K]
    [τ : TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    (localFieldMetric K).toUniformSpace.toTopologicalSpace = τ := by
  refine TopologicalSpace.ext_iff_nhds.mpr fun x ↦ Filter.ext fun U ↦ ?_
  rw [@Metric.mem_nhds_iff K (localFieldMetric K).toPseudoMetricSpace,
    (IsValuativeTopology.hasBasis_nhds x).mem_iff]
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := K)
  have hq : (1 : ℝ) < (localFieldResCard K : ℝ) := one_lt_localFieldResCard_real K
  have hq_inv_lt : ((localFieldResCard K : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  constructor
  · rintro ⟨ε, hε, hball⟩
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hq_inv_lt
    let u : Kˣ := ϖ ^ (k : ℤ)
    have hu_val : ValuativeRel.valuation K (u : K) ≠ 0 := by simp
    let γ : (ValuativeRel.ValueGroupWithZero K)ˣ := Units.mk0 _ hu_val
    refine ⟨γ, trivial, fun z hz ↦ hball ?_⟩
    rw [@Metric.mem_ball K (localFieldMetric K).toPseudoMetricSpace,
      localFieldMetric_dist_eq, localFieldNorm_eq_normalizedAbsoluteValue]
    have hlt_abs : TauCeti.normalizedAbsoluteValue K (z - x) <
        TauCeti.normalizedAbsoluteValue K (u : K) :=
      (TauCeti.normalizedAbsoluteValue_lt_normalizedAbsoluteValue_iff (z - x) (u : K)).mpr hz
    have hlt_real : (TauCeti.normalizedAbsoluteValue K (z - x) : ℝ) <
        localFieldNorm (u : K) := by
      rw [localFieldNorm_eq_normalizedAbsoluteValue]
      exact_mod_cast hlt_abs
    have hu_norm : localFieldNorm (u : K) = ((localFieldResCard K : ℝ))⁻¹ ^ k := by
      have hcoe : (u : K) = (ϖ : K) ^ (k : ℤ) := by simp [u]
      rw [hcoe, localFieldNorm_zpow_uniformizer ϖ hϖ (k : ℤ), zpow_neg, zpow_natCast, inv_pow]
    exact hlt_real.trans (hu_norm ▸ hk)
  · rintro ⟨γ, -, hsub⟩
    obtain ⟨u, hu⟩ :=
      ValuativeRel.valuation_surjective (K := K) (γ : ValuativeRel.ValueGroupWithZero K)
    have hu_ne : u ≠ 0 := by
      intro hu0
      subst hu0
      simp at hu
      exact Units.ne_zero γ hu.symm
    have hε : 0 < localFieldNorm u := by
      rw [localFieldNorm_eq_normalizedAbsoluteValue]
      exact_mod_cast (TauCeti.normalizedAbsoluteValue K).pos hu_ne
    refine ⟨localFieldNorm u, hε, fun z hz ↦ hsub ?_⟩
    rw [@Metric.mem_ball K (localFieldMetric K).toPseudoMetricSpace,
      localFieldMetric_dist_eq, localFieldNorm_eq_normalizedAbsoluteValue,
      localFieldNorm_eq_normalizedAbsoluteValue] at hz
    have hlt_abs : TauCeti.normalizedAbsoluteValue K (z - x) <
        TauCeti.normalizedAbsoluteValue K u := by
      exact_mod_cast hz
    have hlt_val : ValuativeRel.valuation K (z - x) < ValuativeRel.valuation K u :=
      (TauCeti.normalizedAbsoluteValue_lt_normalizedAbsoluteValue_iff (z - x) u).mp hlt_abs
    rwa [hu] at hlt_val

private theorem localField_mem_closedBall_of_norm_le {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ϖ : Kˣ)
    (hϖ : TauCeti.IsUniformizer (K := K) ϖ) (x : K) :
    ∃ k : ℕ, ValuativeRel.valuation K x ≤ ValuativeRel.valuation K ((ϖ : K) ^ (-(k : ℤ))) := by
  by_cases hx : x = 0
  · subst hx
    exact ⟨0, by simp⟩
  · let k : ℕ := Int.toNat (-localFieldIntVal x)
    refine ⟨k, ?_⟩
    rw [← TauCeti.normalizedAbsoluteValue_le_normalizedAbsoluteValue_iff]
    have hle_real : localFieldNorm x ≤ localFieldNorm ((ϖ : K) ^ (-(k : ℤ))) := by
      rw [localFieldNorm_of_ne_zero hx, localFieldNorm_zpow_uniformizer ϖ hϖ (-(k : ℤ)), neg_neg]
      exact zpow_le_zpow_right₀ (one_lt_localFieldResCard_real K).le
        (Int.self_le_toNat (-localFieldIntVal x))
    rw [localFieldNorm_eq_normalizedAbsoluteValue, localFieldNorm_eq_normalizedAbsoluteValue]
      at hle_real
    exact_mod_cast hle_real

/-- `localFieldMetric` is complete on any non-Archimedean local field `K`. -/
theorem localFieldMetric_completeSpace (K : Type*) [Field K] [ValuativeRel K]
    [τ : TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    @CompleteSpace K (localFieldMetric K).toUniformSpace := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := K)
  let : MetricSpace K := localFieldMetric K
  refine Metric.complete_of_cauchySeq_tendsto fun y hy ↦ ?_
  obtain ⟨R, hR⟩ := hy.isBounded_range.subset_closedBall 0
  let k : ℕ := Int.toNat (⌈Real.log R / Real.log (localFieldResCard K : ℝ)⌉ + 1)
  have hq : (1 : ℝ) < (localFieldResCard K : ℝ) := one_lt_localFieldResCard_real K
  have hlogq : 0 < Real.log (localFieldResCard K : ℝ) := Real.log_pos hq
  have hR_le : R ≤ (localFieldResCard K : ℝ) ^ (k : ℤ) := by
    by_cases hR0 : R ≤ 0
    · exact hR0.trans (by positivity)
    · push Not at hR0
      have hdiv : Real.log R / Real.log (localFieldResCard K : ℝ) ≤ (k : ℤ) := by
        have h1 : Real.log R / Real.log (localFieldResCard K : ℝ) ≤
            ⌈Real.log R / Real.log (localFieldResCard K : ℝ)⌉ := Int.le_ceil _
        have h2 : ⌈Real.log R / Real.log (localFieldResCard K : ℝ)⌉ + 1 ≤ (k : ℤ) :=
          Int.self_le_toNat _
        have h2' : (⌈Real.log R / Real.log (localFieldResCard K : ℝ)⌉ : ℝ) + 1 ≤ (k : ℤ) := by
          exact_mod_cast h2
        linarith
      rw [div_le_iff₀ hlogq, ← Real.log_zpow] at hdiv
      exact (Real.log_le_log_iff hR0 (zpow_pos (by positivity) (k : ℤ))).mp hdiv
  let B : Set K :=
    {x : K | ValuativeRel.valuation K x ≤ ValuativeRel.valuation K ((ϖ : K) ^ (-(k : ℤ)))}
  have hy_mem : ∀ n : ℕ, y n ∈ B := by
    intro n
    have hn : y n ∈ Metric.closedBall (0 : K) R := hR ⟨n, rfl⟩
    rw [Metric.mem_closedBall, localFieldMetric_dist_eq, sub_zero] at hn
    change ValuativeRel.valuation K (y n) ≤ ValuativeRel.valuation K ((ϖ : K) ^ (-(k : ℤ)))
    rw [← TauCeti.normalizedAbsoluteValue_le_normalizedAbsoluteValue_iff]
    have hle_real : localFieldNorm (y n) ≤ localFieldNorm ((ϖ : K) ^ (-(k : ℤ))) := by
      rw [localFieldNorm_zpow_uniformizer ϖ hϖ (-(k : ℤ)), neg_neg]
      exact hn.trans hR_le
    rw [localFieldNorm_eq_normalizedAbsoluteValue, localFieldNorm_eq_normalizedAbsoluteValue]
      at hle_real
    exact_mod_cast hle_real
  have hB_tau : @IsCompact K τ B :=
    IsNonarchimedeanLocalField.isCompact_closedBall K
      (ValuativeRel.valuation K ((ϖ : K) ^ (-(k : ℤ))))
  have hfc : @FirstCountableTopology K τ := by
    rw [← localFieldMetric_top_eq K]
    let : MetricSpace K := localFieldMetric K
    infer_instance
  obtain ⟨z, -, φ, hφ, hz⟩ := hB_tau.tendsto_subseq hy_mem
  rw [← localFieldMetric_top_eq K] at hz
  exact ⟨z, tendsto_nhds_of_cauchySeq_of_subseq hy hφ.tendsto_atTop hz⟩

/-- Every non-Archimedean local field `K` is second-countable. -/
theorem localField_secondCountableTopology (K : Type*) [Field K] [ValuativeRel K]
    [τ : TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    SecondCountableTopology K := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := K)
  let B : ℕ → Set K := fun k ↦
    {x : K | ValuativeRel.valuation K x ≤ ValuativeRel.valuation K ((ϖ : K) ^ (-(k : ℤ)))}
  have hB_sep : ∀ k : ℕ, IsSeparable (B k) := by
    intro k
    have hcomp : IsCompact (B k) :=
      IsNonarchimedeanLocalField.isCompact_closedBall K
        (ValuativeRel.valuation K ((ϖ : K) ^ (-(k : ℤ))))
    have hpmet : PseudoMetrizableSpace K := by
      rw [← localFieldMetric_top_eq K]
      let : MetricSpace K := localFieldMetric K
      infer_instance
    exact hcomp.isSeparable
  have huniv : (Set.univ : Set K) = ⋃ k : ℕ, B k := by
    ext x
    simp only [mem_univ, mem_iUnion, true_iff, B, mem_ofPred_eq]
    exact localField_mem_closedBall_of_norm_le ϖ hϖ x
  have hsep_univ : IsSeparable (Set.univ : Set K) := by
    rw [huniv]
    exact isSeparable_iUnion.mpr hB_sep
  have hpmet : PseudoMetrizableSpace K := by
    rw [← localFieldMetric_top_eq K]
    let : MetricSpace K := localFieldMetric K
    infer_instance
  have hsc_univ : @SecondCountableTopology (Set.univ : Set K) (τ.induced (↑)) :=
    @TopologicalSpace.IsSeparable.secondCountableTopology K τ _ (Set.univ : Set K) hsep_univ
  exact @Homeomorph.secondCountableTopology K (Set.univ : Set K) τ (τ.induced (↑)) hsc_univ
    (Homeomorph.Set.univ K).symm

/-- Every non-Archimedean local field `K` is a Polish space. -/
theorem localField_polishSpace (K : Type*) [Field K] [ValuativeRel K]
    [τ : TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    PolishSpace K := by
  have hsc : SecondCountableTopology K := localField_secondCountableTopology K
  have hcm : IsCompletelyMetrizableSpace K := by
    rw [← localFieldMetric_top_eq K]
    let : MetricSpace K := localFieldMetric K
    have : CompleteSpace K := localFieldMetric_completeSpace K
    infer_instance
  infer_instance

/-- The sequence `x_n = π^{-(n + 1)}` in a non-Archimedean local field `K` (`Example 5.2`). -/
@[nolint defsWithUnderscore]
def localFieldSeq {K : Type*} [Field K] (ϖ : Kˣ) (n : ℕ) : K :=
  (ϖ : K) ^ (-(n + 1 : ℤ))

/-- The weight sequence `λ_n = q^{-(n + 1)}` in `Example 5.2`. -/
@[nolint defsWithUnderscore]
noncomputable def localFieldWeight (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℕ) : ℝ :=
  (localFieldResCard K : ℝ) ^ (-(n + 1 : ℤ))

/-- Algebraic identity `π^{-(m+1)} - π^{-(n+1)} = π^{-(m+1)} (1 - π^{m-n})` for `n < m`. -/
theorem localFieldSeq_sub_eq_of_lt {K : Type*} [Field K] (ϖ : Kˣ) {m n : ℕ} (hmn : n < m) :
    localFieldSeq ϖ m - localFieldSeq ϖ n =
      localFieldSeq ϖ m * (1 - (ϖ : K) ^ ((m - n : ℕ) : ℤ)) := by
  simp only [localFieldSeq]
  rw [mul_sub, mul_one, ← zpow_add₀ ϖ.ne_zero]
  congr 2
  omega

/-- For `n < m`, `|x_m - x_n| = q^{m + 1}` (`Example 5.2`). -/
theorem localFieldNorm_localFieldSeq_sub_of_lt {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ϖ : Kˣ)
    (hϖ : TauCeti.IsUniformizer (K := K) ϖ) {m n : ℕ} (hmn : n < m) :
    localFieldNorm (localFieldSeq ϖ m - localFieldSeq ϖ n) =
      (localFieldResCard K : ℝ) ^ (m + 1 : ℤ) := by
  rw [localFieldSeq_sub_eq_of_lt ϖ hmn, localFieldNorm_mul]
  have hunit : localFieldNorm (1 - (ϖ : K) ^ ((m - n : ℕ) : ℤ)) = 1 := by
    rw [← localFieldNorm_one (K := K)]
    refine localFieldNorm_sub_eq_left ?_
    rw [localFieldNorm_one, localFieldNorm_zpow_uniformizer ϖ hϖ ((m - n : ℕ) : ℤ)]
    refine zpow_lt_one_of_neg₀ (one_lt_localFieldResCard_real K) ?_
    omega
  rw [hunit, mul_one, localFieldSeq, localFieldNorm_zpow_uniformizer ϖ hϖ (-(m + 1 : ℤ)), neg_neg]

/-- Distinct terms of `localFieldSeq ϖ` are separated by at least `q = localFieldResCard K`. -/
theorem localFieldResCard_le_dist_localFieldSeq {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ϖ : Kˣ)
    (hϖ : TauCeti.IsUniformizer (K := K) ϖ) {m n : ℕ} (hmn : m ≠ n) :
    (localFieldResCard K : ℝ) ≤
      @dist K (localFieldMetric K).toDist (localFieldSeq ϖ m) (localFieldSeq ϖ n) := by
  have hq : (1 : ℝ) ≤ (localFieldResCard K : ℝ) := (one_lt_localFieldResCard_real K).le
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [@dist_comm K (localFieldMetric K).toPseudoMetricSpace, localFieldMetric_dist_eq,
      localFieldNorm_localFieldSeq_sub_of_lt ϖ hϖ hlt]
    simpa using zpow_le_zpow_right₀ hq (by omega : (1 : ℤ) ≤ n + 1)
  · exact False.elim (hmn rfl)
  · rw [localFieldMetric_dist_eq, localFieldNorm_localFieldSeq_sub_of_lt ϖ hϖ hgt]
    simpa using zpow_le_zpow_right₀ hq (by omega : (1 : ℤ) ≤ m + 1)

/-- The sequence `n ↦ π^{-(n + 1)}` is injective. -/
theorem localFieldSeq_injective {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ϖ : Kˣ)
    (hϖ : TauCeti.IsUniformizer (K := K) ϖ) :
    Function.Injective (localFieldSeq ϖ) := by
  intro m n hmn
  by_contra hne
  have hle := localFieldResCard_le_dist_localFieldSeq ϖ hϖ hne
  rw [hmn, @dist_self K (localFieldMetric K).toPseudoMetricSpace] at hle
  linarith [one_lt_localFieldResCard_real K]

/-- Every term `π^{-(n + 1)}` is nonzero. -/
theorem localFieldSeq_ne_zero {K : Type*} [Field K] (ϖ : Kˣ) (n : ℕ) :
    localFieldSeq ϖ n ≠ 0 :=
  zpow_ne_zero _ ϖ.ne_zero

private theorem isClosed_of_uniformlySeparated_range {K : Type*} (m : MetricSpace K)
    {seq : ℕ → K} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ @dist K m.toDist (seq i) (seq j)) :
    @IsClosed K m.toUniformSpace.toTopologicalSpace (Set.range seq) := by
  let : MetricSpace K := m
  refine IsSeqClosed.isClosed fun u l hu hlim ↦ ?_
  have hex : ∀ n, ∃ k, seq k = u n := hu
  choose idx hidx using hex
  have hcauchy : CauchySeq u := hlim.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy δ hδ
  have hconst : ∀ k ≥ N, u k = u N := by
    intro k hk
    by_contra hne
    have hidx_ne : idx k ≠ idx N := fun h ↦ hne (by rw [← hidx k, ← hidx N, h])
    have hge := hsep (idx k) (idx N) hidx_ne
    rw [hidx k, hidx N] at hge
    exact not_lt_of_ge hge (hN k hk N le_rfl)
  have hlim' : Tendsto u atTop (𝓝 (u N)) :=
    tendsto_atTop_of_eventually_const hconst
  rw [tendsto_nhds_unique hlim hlim']
  exact hu N

private theorem discreteTopology_of_uniformlySeparated_range {K : Type*} (m : MetricSpace K)
    {seq : ℕ → K} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ @dist K m.toDist (seq i) (seq j)) :
    @DiscreteTopology (Set.range seq)
      (m.toUniformSpace.toTopologicalSpace.induced (↑)) := by
  let : MetricSpace K := m
  refine discreteTopology_iff_isOpen_singleton.mpr fun ⟨y, n, hyn⟩ ↦ ?_
  have hball : Metric.ball (⟨y, n, hyn⟩ : Set.range seq) δ = {⟨y, n, hyn⟩} := by
    ext ⟨z, k, hzk⟩
    simp only [Metric.mem_ball, Subtype.dist_eq, mem_singleton_iff, Subtype.ext_iff]
    constructor
    · intro hlt
      by_contra hzy
      have hkn : k ≠ n := fun h ↦ hzy (by rw [← hzk, ← hyn, h])
      have hge := hsep k n hkn
      rw [hzk, hyn] at hge
      exact not_lt_of_ge hge hlt
    · intro h
      subst h
      simpa using hδ
  rw [← hball]
  exact Metric.isOpen_ball

/-- The range `D = {π^{-(n + 1)} : n ∈ ℕ}` is closed in `K`. -/
theorem localFieldSeq_isClosed_range {K : Type*} [Field K] [ValuativeRel K]
    [τ : TopologicalSpace K] [IsNonarchimedeanLocalField K] (ϖ : Kˣ)
    (hϖ : TauCeti.IsUniformizer (K := K) ϖ) :
    IsClosed[τ] (Set.range (localFieldSeq ϖ)) := by
  rw [← localFieldMetric_top_eq K]
  have hq_pos : (0 : ℝ) < (localFieldResCard K : ℝ) := by
    linarith [one_lt_localFieldResCard_real K]
  exact isClosed_of_uniformlySeparated_range (localFieldMetric K) hq_pos
    fun _ _ hmn ↦ localFieldResCard_le_dist_localFieldSeq ϖ hϖ hmn

/-- The range `D = {π^{-(n + 1)} : n ∈ ℕ}` carries the discrete subspace topology. -/
theorem localFieldSeq_discreteTopology {K : Type*} [Field K] [ValuativeRel K]
    [τ : TopologicalSpace K] [IsNonarchimedeanLocalField K] (ϖ : Kˣ)
    (hϖ : TauCeti.IsUniformizer (K := K) ϖ) :
    @DiscreteTopology (Set.range (localFieldSeq ϖ)) (τ.induced (↑)) := by
  rw [← localFieldMetric_top_eq K]
  have hq_pos : (0 : ℝ) < (localFieldResCard K : ℝ) := by
    linarith [one_lt_localFieldResCard_real K]
  exact discreteTopology_of_uniformlySeparated_range (localFieldMetric K) hq_pos
    fun _ _ hmn ↦ localFieldResCard_le_dist_localFieldSeq ϖ hϖ hmn

theorem localFieldWeight_pos {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℕ) :
    0 < localFieldWeight K n := by
  have hq_pos : (0 : ℝ) < (localFieldResCard K : ℝ) := by
    linarith [one_lt_localFieldResCard_real K]
  exact zpow_pos hq_pos _

theorem localFieldWeight_tendsto_zero {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    Tendsto (localFieldWeight K) atTop (𝓝 0) := by
  have hq : (1 : ℝ) < (localFieldResCard K : ℝ) := one_lt_localFieldResCard_real K
  have hinv_nn : 0 ≤ ((localFieldResCard K : ℝ))⁻¹ := inv_nonneg.mpr (by positivity)
  have hinv_lt : ((localFieldResCard K : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have heq : localFieldWeight K = fun n : ℕ ↦ ((localFieldResCard K : ℝ))⁻¹ ^ (n + 1) := by
    ext n
    rw [localFieldWeight, zpow_neg, ← inv_zpow]
    norm_cast
  rw [heq]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt).comp (tendsto_add_atTop_nat 1)

/-- Exact evaluation `h(x_n) = q^{-(n + 1)}` in Equation (1.2) (`Example 5.2`). -/
theorem localField_existenceInfFn_apply {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ϖ : Kˣ)
    (hϖ : TauCeti.IsUniformizer (K := K) ϖ) (n : ℕ) :
    @existenceInfFn K (localFieldMetric K).toPseudoMetricSpace (localFieldSeq ϖ)
      (localFieldWeight K) (localFieldSeq ϖ n) = (localFieldResCard K : ℝ) ^ (-(n + 1 : ℤ)) := by
  let : MetricSpace K := localFieldMetric K
  refine le_antisymm ?_ ?_
  · exact existenceInfFn_le_self (localFieldSeq ϖ) (localFieldWeight K) localFieldWeight_pos n
  · rw [existenceInfFn_apply]
    refine le_ciInf fun m ↦ ?_
    by_cases hmn : m = n
    · subst hmn
      simp [localFieldWeight]
    · have hq1 : (1 : ℝ) ≤ (localFieldResCard K : ℝ) := (one_lt_localFieldResCard_real K).le
      have hpow_le : (localFieldResCard K : ℝ) ^ (-(n + 1 : ℤ)) ≤ (localFieldResCard K : ℝ) := by
        simpa using zpow_le_zpow_right₀ hq1 (by omega : -(n + 1 : ℤ) ≤ 1)
      have hdist := localFieldResCard_le_dist_localFieldSeq ϖ hϖ (Ne.symm hmn)
      linarith [(localFieldWeight_pos (K := K) m).le]

/-- Exact evaluation `g(x_n) = q^{-(n + 1)}` in Equation (1.2) (`Example 5.2`). -/
theorem localField_existenceGauge_apply {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ϖ : Kˣ)
    (hϖ : TauCeti.IsUniformizer (K := K) ϖ) (n : ℕ) :
    @existenceGauge K (localFieldMetric K).toPseudoMetricSpace 0 (localFieldSeq ϖ)
      (localFieldWeight K) (localFieldSeq ϖ n) = (localFieldResCard K : ℝ) ^ (-(n + 1 : ℤ)) := by
  rw [@existenceGauge_apply K (localFieldMetric K).toPseudoMetricSpace,
    localField_existenceInfFn_apply ϖ hϖ n]
  refine min_eq_right ?_
  rw [localFieldMetric_dist_eq, sub_zero, localFieldSeq,
    localFieldNorm_zpow_uniformizer ϖ hϖ (-(n + 1 : ℤ)), neg_neg]
  exact zpow_le_zpow_right₀ (one_lt_localFieldResCard_real K).le (by omega)

/-- Closedness of `Set.range (localFieldSeq ϖ)` in `localFieldMetric K`. -/
theorem localFieldSeq_isClosed_metric {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ϖ : Kˣ)
    (hϖ : TauCeti.IsUniformizer (K := K) ϖ) :
    @IsClosed K (localFieldMetric K).toUniformSpace.toTopologicalSpace
      (Set.range (localFieldSeq ϖ)) := by
  rw [localFieldMetric_top_eq K]
  exact localFieldSeq_isClosed_range ϖ hϖ

/-- Discreteness of `Set.range (localFieldSeq ϖ)` in `localFieldMetric K`. -/
theorem localFieldSeq_discrete_metric {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ϖ : Kˣ)
    (hϖ : TauCeti.IsUniformizer (K := K) ϖ) :
    @DiscreteTopology (Set.range (localFieldSeq ϖ))
      ((localFieldMetric K).toUniformSpace.toTopologicalSpace.induced (↑)) := by
  rw [localFieldMetric_top_eq K]
  exact localFieldSeq_discreteTopology ϖ hϖ

/-- The localized Hausdorff metric `p` constructed from `x_n = π^{-(n + 1)}` and
`λ_n = q^{-(n + 1)}` on a non-Archimedean local field `K` (`Example 5.2`). -/
@[expose, instance_reducible, nolint defsWithUnderscore]
noncomputable def localFieldCoarseningMetric (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ϖ : Kˣ)
    (hϖ : TauCeti.IsUniformizer (K := K) ϖ) : MetricSpace K :=
  @existenceMetric K (localFieldMetric K) 0 (localFieldSeq ϖ)
    (localFieldSeq_injective ϖ hϖ) (localFieldSeq_ne_zero ϖ)
    (localFieldSeq_isClosed_metric ϖ hϖ) (localFieldSeq_discrete_metric ϖ hϖ)
    (localFieldWeight K) localFieldWeight_pos

/-- Exact distance `p(0, π^{-(n + 1)}) = q^{-(n + 1)}` in `localFieldCoarseningMetric`
(`Example 5.2`). -/
theorem localField_existenceMetric_dist_zero {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ϖ : Kˣ)
    (hϖ : TauCeti.IsUniformizer (K := K) ϖ) (n : ℕ) :
    @dist K (localFieldCoarseningMetric K ϖ hϖ).toDist 0 (localFieldSeq ϖ n) =
      (localFieldResCard K : ℝ) ^ (-(n + 1 : ℤ)) := by
  rw [localFieldCoarseningMetric,
    @hausdorffGaugeMetric_dist_center K (localFieldMetric K) 0
      (@existenceGauge K (localFieldMetric K).toPseudoMetricSpace 0 (localFieldSeq ϖ)
        (localFieldWeight K))]
  exact localField_existenceGauge_apply ϖ hϖ n

/-- Bundled strict one-point localized metrizable coarsening `σ` of `τ_K` at `0` induced by
`localFieldCoarseningMetric` (`Example 5.2`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def localFieldCoarsening (K : Type*) [Field K] [ValuativeRel K]
    [τ : TopologicalSpace K] [IsNonarchimedeanLocalField K] (ϖ : Kˣ)
    (hϖ : TauCeti.IsUniformizer (K := K) ϖ) : LocalizedMetrizableCoarsening τ 0 where
  top := (localFieldCoarseningMetric K ϖ hϖ).toUniformSpace.toTopologicalSpace
  isLocalized := by
    have hspec := @existenceMetric_spec K (localFieldMetric K) 0 (localFieldSeq ϖ)
      (localFieldSeq_injective ϖ hϖ) (localFieldSeq_ne_zero ϖ)
      (localFieldSeq_isClosed_metric ϖ hϖ) (localFieldSeq_discrete_metric ϖ hϖ)
      (localFieldWeight K) localFieldWeight_pos localFieldWeight_tendsto_zero
    have htop : (localFieldMetric K).toUniformSpace.toTopologicalSpace = τ :=
      localFieldMetric_top_eq K
    rcases hspec with ⟨-, hstrict, -⟩
    rw [htop] at hstrict
    exact hstrict.1

/-- Complete formalization of `Example 5.2`: on any non-Archimedean local
field `K` with uniformizer `ϖ`, the metric `p = localFieldCoarseningMetric K ϖ hϖ` satisfies
`p ≤ d`, is complete, induces a strict localized metrizable coarsening `σ` of `τ_K` with
`π^{-(n + 1)} → 0` in `(K, p)`, agrees with `|y - z|` locally near every `x ≠ 0`, makes `(K, σ)`
Polish with `borel σ = borel τ_K`, and satisfies `f(π^{-(n + 1)}) → f(0)` for every
`f ∈ C_b(K, σ)`. -/
theorem localField_example_main (K : Type*) [Field K] [ValuativeRel K]
    [τ : TopologicalSpace K] [IsNonarchimedeanLocalField K] (ϖ : Kˣ)
    (hϖ : TauCeti.IsUniformizer (K := K) ϖ) :
    let p : MetricSpace K := localFieldCoarseningMetric K ϖ hϖ
    let lc : LocalizedMetrizableCoarsening τ 0 := localFieldCoarsening K ϖ hϖ
    (∀ y z : K, @dist K p.toDist y z ≤ localFieldNorm (y - z)) ∧
      @CompleteSpace K p.toUniformSpace ∧
      IsStrictLocalizedMetrizableCoarsening τ 0 lc.top ∧
      (∀ n, @dist K p.toDist 0 (localFieldSeq ϖ n) = (localFieldResCard K : ℝ) ^ (-(n + 1 : ℤ))) ∧
      Tendsto (localFieldSeq ϖ) atTop (@nhds K lc.top 0) ∧
      (∀ x ≠ (0 : K), ∃ U : Set K, IsOpen[τ] U ∧ IsOpen[lc.top] U ∧ x ∈ U ∧
        ∀ y ∈ U, ∀ z ∈ U, @dist K p.toDist y z = localFieldNorm (y - z)) ∧
      @PolishSpace K lc.top ∧
      @borel K lc.top = @borel K τ ∧
      ∀ f : @BoundedContinuousFunction K ℝ lc.top _,
        Tendsto (fun n ↦ f (localFieldSeq ϖ n)) atTop (𝓝 (f 0)) := by
  intro p lc
  have hspec := @existenceMetric_spec K (localFieldMetric K) 0 (localFieldSeq ϖ)
    (localFieldSeq_injective ϖ hϖ) (localFieldSeq_ne_zero ϖ)
    (localFieldSeq_isClosed_metric ϖ hϖ) (localFieldSeq_discrete_metric ϖ hϖ)
    (localFieldWeight K) localFieldWeight_pos localFieldWeight_tendsto_zero
  have htop : (localFieldMetric K).toUniformSpace.toTopologicalSpace = τ :=
    localFieldMetric_top_eq K
  have hstrict : IsStrictLocalizedMetrizableCoarsening τ 0 lc.top := by
    have hs := hspec.2.1
    rw [htop] at hs
    exact hs
  have hlocal : ∀ x ≠ (0 : K), ∃ U : Set K, IsOpen[τ] U ∧ IsOpen[lc.top] U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U, @dist K p.toDist y z = localFieldNorm (y - z) := by
    have hl := hspec.2.2.1
    rw [htop] at hl
    exact hl
  have hagree : τ.induced ((↑) : ({(0 : K)}ᶜ : Set K) → K) =
      lc.top.induced ((↑) : ({(0 : K)}ᶜ : Set K) → K) :=
    hstrict.1.induced_compl_eq.symm
  have hpolish_tau : @PolishSpace K τ := localField_polishSpace K
  have hmet_tau : @MetrizableSpace K τ := inferInstance
  have hmet_sigma : @MetrizableSpace K lc.top := hstrict.1.metrizableSpace
  have hpolish_sigma : @PolishSpace K lc.top :=
    (@polishSpace_iff_of_induced_compl_singleton_eq K τ lc.top hmet_tau hmet_sigma 0 hagree).mp
      hpolish_tau
  have hborel : @borel K lc.top = @borel K τ :=
    (@borel_eq_of_induced_compl_singleton_eq K τ lc.top hmet_tau hmet_sigma 0 hagree).symm
  refine ⟨hspec.1, hspec.2.2.2.2 (localFieldMetric_completeSpace K), hstrict,
    localField_existenceMetric_dist_zero ϖ hϖ, hspec.2.2.2.1.2, hlocal,
    hpolish_sigma, hborel, ?_⟩
  intro f
  have hcont_f : Tendsto (bcfApply lc.top f) (@nhds K lc.top 0) (𝓝 (bcfApply lc.top f 0)) :=
    @Continuous.continuousAt K ℝ lc.top _ (bcfApply lc.top f) 0 (bcf_continuous lc.top f)
  exact hcont_f.comp hspec.2.2.2.1.2

/-- Concrete specialization of `Example 5.2` to `ℚ_[ℓ]` for a prime `ℓ`, taking `π = ℓ` and
`q = ℓ`. -/
theorem padic_localfield_coarsening_witness (ℓ : ℕ) [Fact ℓ.Prime] :
    let hℓ : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
    let ϖ : ℚ_[ℓ]ˣ := Units.mk0 (ℓ : ℚ_[ℓ]) hℓ
    let hϖ : TauCeti.IsUniformizer (K := ℚ_[ℓ]) ϖ :=
      TauCeti.Padic.isUniformizer_natCast_self ℓ
    let lc : LocalizedMetrizableCoarsening (inferInstance : TopologicalSpace ℚ_[ℓ]) 0 :=
      localFieldCoarsening ℚ_[ℓ] ϖ hϖ
    let p : MetricSpace ℚ_[ℓ] := localFieldCoarseningMetric ℚ_[ℓ] ϖ hϖ
    localFieldResCard ℚ_[ℓ] = ℓ ∧
      (∀ y z : ℚ_[ℓ], @dist ℚ_[ℓ] p.toDist y z ≤ ‖y - z‖) ∧
      @CompleteSpace ℚ_[ℓ] p.toUniformSpace ∧
      IsStrictLocalizedMetrizableCoarsening (inferInstance : TopologicalSpace ℚ_[ℓ]) 0 lc.top ∧
      (∀ n : ℕ, @dist ℚ_[ℓ] p.toDist 0 ((ℓ : ℚ_[ℓ]) ^ (-(n + 1 : ℤ))) =
        (ℓ : ℝ) ^ (-(n + 1 : ℤ))) ∧
      Tendsto (fun n : ℕ ↦ (ℓ : ℚ_[ℓ]) ^ (-(n + 1 : ℤ))) atTop (@nhds ℚ_[ℓ] lc.top 0) ∧
      @PolishSpace ℚ_[ℓ] lc.top ∧
      @borel ℚ_[ℓ] lc.top = @borel ℚ_[ℓ] (inferInstance : TopologicalSpace ℚ_[ℓ]) := by
  intro hℓ ϖ hϖ lc p
  have hcard : localFieldResCard ℚ_[ℓ] = ℓ := by
    change Nat.card 𝓀[ℚ_[ℓ]] = ℓ
    exact Padic.natCard_residueField ℓ
  have hnorm_eq : ∀ w : ℚ_[ℓ], localFieldNorm w = ‖w‖ := by
    intro w
    have h1 : (TauCeti.normalizedAbsoluteValue ℚ_[ℓ] w : ℝ≥0) = ‖w‖₊ :=
      Padic.normalizedAbsoluteValue_eq_nnnorm ℓ w
    have h2 :
        NNReal.toReal (TauCeti.normalizedAbsoluteValue ℚ_[ℓ] w : ℝ≥0) = NNReal.toReal ‖w‖₊ :=
      congrArg NNReal.toReal h1
    rw [localFieldNorm_eq_normalizedAbsoluteValue, ← coe_nnNorm]
    exact h2
  obtain ⟨hle, hcomp, hstrict, hdist0, htendsto, -, hpolish, hborel, -⟩ :=
    localField_example_main ℚ_[ℓ] ϖ hϖ
  refine ⟨hcard, fun y z ↦ ?_, hcomp, hstrict, fun n ↦ ?_, ?_, hpolish, hborel⟩
  · simpa only [hnorm_eq] using hle y z
  · have hd := hdist0 n
    simpa only [localFieldSeq, ϖ, Units.val_mk0, hcard] using hd
  · convert htendsto using 2
    simp [localFieldSeq, ϖ]

end Papers.arxiv_2609_13827
